script_name('TaxiDriver')
script_version('1.0')
local taxi = {enabled=false, phase='off'}
local pilot = {}

local function clearJob()
    taxi.manualUntil=nil
    taxi.boardWaitAt,taxi.boardMove=nil,nil
    taxi.phase = taxi.enabled and 'search' or 'off'
    taxi.target, taxi.nextTarget, taxi.pickup, taxi.key = nil,nil,nil,nil
    taxi.markerLostAt,taxi.recoverAt,taxi.pickupGap = nil,nil,nil
    taxi.untilTime = 0
    taxi.waitingForPickupMarker=nil
    taxi.atDropoff=false
    pilot.halt()
end

local function isPickupPoint(target)
    if not target or not taxi.pickup then return false end
    local a,b=taxi.pickup.position,target.position
    return (a.x-b.x)^2+(a.y-b.y)^2+(a.z-b.z)^2<=9
end

local function jobMarker(key, target)
    if not taxi.enabled or taxi.phase == 'search' then return end
    if not target then
        local finishingPickup=taxi.phase=='pickup' and taxi.pickupGap and taxi.pickupGap<=18
        if taxi.key == key and not finishingPickup then
            taxi.target=nil
            if taxi.phase=='pickup' then taxi.markerLostAt=getGameTimer() end
            if taxi.phase=='ride' then taxi.recoverAt=getGameTimer()+500 end
        end
        if taxi.nextTarget and taxi.nextTarget.key == key then taxi.nextTarget=nil end
        return
    end
    if taxi.phase == 'accepted' then
        taxi.waitingForPickupMarker=nil
        taxi.pickup, taxi.target, taxi.key, taxi.phase = target,target,key,'pickup'
    elseif taxi.phase == 'pickup' and taxi.markerLostAt then
        taxi.pickup,taxi.target,taxi.key,taxi.markerLostAt = target,target,key,nil
    elseif taxi.phase == 'pickup' or taxi.phase == 'boarding' then
        local a,b = taxi.pickup.position,target.position
        if (a.x-b.x)^2+(a.y-b.y)^2+(a.z-b.z)^2 > 9 then
            taxi.nextTarget = {key=key,target=target}
        else
            taxi.target,taxi.key = target,key
        end
    elseif taxi.phase == 'ride' then
        if not isPickupPoint(target) then taxi.target,taxi.key=target,key end
    end
end

local function boarded()
    if taxi.phase ~= 'boarding' then return end
    taxi.boardWaitAt,taxi.boardMove=nil,nil
    taxi.cardSeen=nil
    local n=taxi.nextTarget
    taxi.phase,taxi.target,taxi.key,taxi.nextTarget='ride',n and n.target,n and n.key,nil
    taxi.recoverAt=not taxi.target and getGameTimer() or nil
    pilot.halt()
    print('[Taxi] Passenger boarded, destination '..(taxi.target and 'received' or 'pending'))
end

do
local imgui = require 'mimgui'
local events = require 'samp.events'
local keys = require('game.keys').vehicle
local new = imgui.new
local showLines = new.bool(true)
local showRays = new.bool(false)
local boost = new.bool(false)
local source = new.int(0)
local iconId = new.int(0)
local cruiseKmh = new.int(400)
local active, owned = false, false
local checkpoint, race, icons = nil, nil, {}
local status, plan, nextScan, nextBoost = 'Off', {}, 0, 0
local priorCurve = 0
local steering, lastControl = 0, nil
local lateralSamples, heightSamples = {0, -1, 1}, {-0.32, 0.16, 0.65}
local rail
local road, route, routeTarget, routeIndex
local sectorSize = 128
local indexedRoad, roadSectors
local boundarySectors, boundaryFile = {}, nil
local airborneAt, landingAt, airBraked
local turnSide, brakingForStop
pilot.impacts, pilot.saveImpacts = {}, true
local collisionCells, collisionFile, lastSample, nextImpact = {}, nil, nil, 0
local steerDirection, nextSteerChange = 0, 0
local roadLoadFailed = false

local function point(x, y, z)
    return {x = x, y = y, z = z}
end

local function clamp(value, low, high)
    return math.max(low, math.min(high, value))
end

local function collisionKey(x, y, z)
    return ('%d %d %d'):format(math.floor(x / 8), math.floor(y / 8), math.floor(z / 5))
end

local function loadCollisions(root)
    collisionFile = root .. '/moonloader/Autopilot-collisions.dat'
    local file = io.open(collisionFile, 'r')
    if not file then return end
    for line in file:lines() do
        local x,y,z=line:match('^impact ([^ ]+) ([^ ]+) ([^ ]+)$')
        x,y,z=tonumber(x),tonumber(y),tonumber(z)
        local key
        if x and y and z then
            key=collisionKey(x,y,z)
            pilot.impacts[#pilot.impacts+1]=point(x,y,z)
        elseif line:match('^%-?%d+ %-?%d+ %-?%d+$') then
            key=line
            x,y,z=line:match('^(%-?%d+) (%-?%d+) (%-?%d+)$')
            pilot.impacts[#pilot.impacts+1]=point(x*8+4,y*8+4,z*5+2.5)
        end
        if key then collisionCells[key]=math.min(5,(collisionCells[key] or 0)+1) end
    end
    file:close()
end

local function rememberCollision(x, y, z)
    if not pilot.saveImpacts then return end
    local key = collisionKey(x, y, z)
    local count = collisionCells[key] or 0
    if count >= 5 then return end
    collisionCells[key] = count + 1
    pilot.impacts[#pilot.impacts+1]=point(x,y,z)
    local file = collisionFile and io.open(collisionFile, 'a')
    if file then
        file:write(('impact %.3f %.3f %.3f\n'):format(x,y,z))
        file:close()
    end
end

local function u16(data, i)
    local low, high = data:byte(i, i + 1)
    return low + high * 256
end

local function u32(data, i)
    return u16(data, i) + u16(data, i + 2) * 65536
end

local function coordinate(data, i)
    local value = u16(data, i)
    return (value >= 32768 and value - 65536 or value) / 8
end

local function readRoadArchive(file)
    local header = file:read(8)
    assert(header and #header == 8 and header:sub(1, 4) == 'VER2')
    local count = u32(header, 5)
    assert(count <= 200000)
    local directory = file:read(count * 32)
    assert(directory and #directory == count * 32)
    local graph = {}
    for i = 1, #directory, 32 do
        local name = directory:sub(i + 8, i + 31):match('^[^%z]*'):lower()
        local area = tonumber(name:match('^nodes(%d+)%.dat$'))
        if area and area < 64 then
            file:seek('set', u32(directory, i) * 2048)
            local data = file:read(u16(directory, i + 4) * 2048)
            assert(data and #data >= 20)
            local total, vehicles, navigation, links = u32(data, 1), u32(data, 5), u32(data, 13), u32(data, 17)
            local linkStart = 21 + total * 28 + navigation * 14
            assert(vehicles <= total and linkStart + links * 4 - 1 <= #data)
            for n = 0, vehicles - 1 do
                local offset = 21 + n * 28
                local flags = data:byte(offset + 24)
                local linkCount, first = flags % 16, u16(data, offset + 16)
                if flags < 128 and linkCount > 0 and first + linkCount <= links then
                    local node = point(coordinate(data, offset + 8), coordinate(data, offset + 10),
                        coordinate(data, offset + 12))
                    local traffic = math.floor(flags / 16) % 4
                    local highway = math.floor(data:byte(offset + 25) / 32) % 2 == 1
                    node.roadCost = highway and 1 or ({1.7, 2.25, 3.25, 4})[traffic + 1]
                    node.links = {}
                    for j = first, first + linkCount - 1 do
                        local entry = linkStart + j * 4
                        node.links[#node.links + 1] = u16(data, entry) * 65536 + u16(data, entry + 2)
                    end
                    graph[area * 65536 + u16(data, offset + 20)] = node
                end
            end
        end
    end
    assert(next(graph))
    return graph
end

local function loadRoad()
    if road or roadLoadFailed then return end
    local root = getGameDirectory()
    local file = io.open(root .. '/models/gta3.img', 'rb')
    if file then
        local ok, graph = pcall(readRoadArchive, file)
        file:close()
        if ok then road = graph end
    end
    roadLoadFailed = not road
end

local function nodeDistance(a, b)
    return math.sqrt((a.x - b.x)^2 + (a.y - b.y)^2 + (a.z - b.z)^2)
end

local function roadSector(x, y)
    return math.floor(x / sectorSize), math.floor(y / sectorSize)
end

local function roadSectorKey(x, y)
    return x .. ':' .. y
end

local function loadBoundaries(root)
    boundaryFile = root .. '/moonloader/Autopilot-boundaries.dat'
    local file = io.open(boundaryFile, 'r')
    if not file then return end
    for line in file:lines() do
        local sectorKey, key, left, right = line:match('^([%d:%-]+)|([%d :%-]+)|([%d.]+)|([%d.]+)$')
        left, right = tonumber(left), tonumber(right)
        if left and right and left >= 1.5 and left <= 7 and right >= 1.5 and right <= 7 then
            local sector = boundarySectors[sectorKey] or {}
            sector[key] = {left = left, right = right}
            boundarySectors[sectorKey] = sector
        end
    end
    file:close()
end

local function indexRoad()
    if indexedRoad == road then return end
    indexedRoad, roadSectors = road, {}
    for id, node in pairs(road) do
        local sx, sy = roadSector(node.x, node.y)
        local key = roadSectorKey(sx, sy)
        local sector = roadSectors[key] or {}
        sector[#sector + 1] = id
        roadSectors[key] = sector
    end
end

local function nearestRoad(p, heightWeight)
    indexRoad()
    local best, score
    local function check(id)
        local node = road[id]
        local candidate = (node.x - p.x)^2 + (node.y - p.y)^2 + heightWeight * (node.z - p.z)^2
        if not score or candidate < score or (candidate == score and id < best) then best, score = id, candidate end
    end
    local x, y = roadSector(p.x, p.y)
    for sx = x - 1, x + 1 do
        for sy = y - 1, y + 1 do
            local sector = roadSectors[roadSectorKey(sx, sy)]
            if sector then for _, id in ipairs(sector) do check(id) end end
        end
    end
    if not score or score >= sectorSize^2 then
        for id in pairs(road) do check(id) end
    end
    return best
end

local function localBoundary(x, y, z, roadX, roadY, lateral)
    local centerX, centerY = x - lateral * roadY, y + lateral * roadX
    local sx, sy = roadSector(centerX, centerY)
    local sectorKey = roadSectorKey(sx, sy)
    local key = collisionKey(centerX, centerY, z) .. ':' .. math.floor((math.atan2(roadY, roadX) + math.pi) * 4)
    local sector = boundarySectors[sectorKey] or {}
    boundarySectors[sectorKey] = sector
    if sector[key] then return sector[key] end
    local boundary = {left = 7, right = 7}
    local rayZ = z + 0.38
    for _, side in ipairs({-1, 1}) do
        local field = side < 0 and 'left' or 'right'
        for distance = 2, 7 do
            if processLineOfSight(centerX, centerY, rayZ,
                centerX + roadY * side * distance, centerY - roadX * side * distance, rayZ,
                true, false, false, false, true, false, false, false) then
                boundary[field] = distance - 0.5
                break
            end
        end
    end
    sector[key] = boundary
    if boundaryFile and (boundary.left < 7 or boundary.right < 7) then
        local file = io.open(boundaryFile, 'a')
        if file then
            file:write(('%s|%s|%.1f|%.1f\n'):format(sectorKey, key, boundary.left, boundary.right))
            file:close()
        end
    end
    return boundary
end

local function makeRoute(start, finish, heightWeight, _, _, firstId, approachFrom)
    local first, goal = firstId or nearestRoad(start, 6), nearestRoad(finish, heightWeight)
    local open, cost = {}, {[0] = 0}
    local areaKeyRange = 64 * 65536
    local function push(record)
        local i = #open + 1
        while i > 1 do
            local p = math.floor(i / 2)
            if open[p].score <= record.score then break end
            open[i], i = open[p], p
        end
        open[i] = record
    end
    local function pop()
        local top, tail = open[1], table.remove(open)
        if #open == 0 then return top end
        local i = 1
        while i * 2 <= #open do
            local child = i * 2
            if open[child + 1] and open[child + 1].score < open[child].score then child = child + 1 end
            if tail.score <= open[child].score then break end
            open[i], i = open[child], child
        end
        open[i] = tail
        return top
    end
    push({id = first, key = 0, cost = 0, score = 0})
    while #open > 0 do
        local current = pop()
        if current.cost == cost[current.key] then
            if current.id == goal then
                local path, seen, routeCost = {}, {}, current.cost
                while current do
                    local index = seen[current.id]
                    if index then
                        for i = #path, index + 1, -1 do seen[path[i].id], path[i] = nil, nil end
                    else
                        path[#path + 1] = {id = current.id}
                        seen[current.id] = #path
                    end
                    current = current.parent
                end
                for i = 1, #path do path[i] = road[path[i].id] end
                return path,routeCost
            end
            local node = road[current.id]
            for _, id in ipairs(node.links) do
                local neighbor = road[id]
                if neighbor and id ~= first and (current.parent or id ~= approachFrom) and (not current.parent or id ~= current.parent.id) then
                    local candidate = current.cost + nodeDistance(node,neighbor)
                    local key = 1 + current.id * areaKeyRange + id
                    if not cost[key] or candidate < cost[key] then
                        cost[key] = candidate
                        push({id = id, key = key, parent = current, cost = candidate,
                            score = candidate + nodeDistance(neighbor, road[goal])})
                    end
                end
            end
        end
    end
end

local function mergeStraightSegments(path)
    local result = {}
    local first = 1
    while first <= #path do
        result[#result + 1] = path[first]
        if first == #path then break end
        local last = first + 1
        for candidate = last + 1, math.min(first + 12, #path) do
            local a, b = path[first], path[candidate]
            local dx, dy = b.x - a.x, b.y - a.y
            local length2 = dx * dx + dy * dy
            if length2 < 0.01 then break end
            local valid, previous = true, 0
            for i = first + 1, candidate - 1 do
                local p = path[i]
                local ox, oy = p.x - a.x, p.y - a.y
                local along = (ox * dx + oy * dy) / length2
                local lateral = (ox * dy - oy * dx)^2 / length2
                local altitude = a.z + along * (b.z - a.z)
                if along <= previous or along >= 1 or lateral > 0.75^2 or math.abs(p.z - altitude) > 0.8 then
                    valid = false
                    break
                end
                previous = along
            end
            if not valid then break end
            last = candidate
        end
        first = last
    end
    return result
end

local function roadAim(carPosition, target, forwardX, forwardY)
    if not road then return nil end
    local p = target.position
    local heightWeight = (not taxi.enabled and source[0] == 0) and 0 or 4
    if not routeTarget or (routeTarget.x - p.x)^2 + (routeTarget.y - p.y)^2
        + heightWeight * (routeTarget.z - p.z)^2 > 4 then
        routeTarget = point(p.x, p.y, p.z)
        local path = makeRoute(carPosition, p, heightWeight, forwardX, forwardY)
        route = path and mergeStraightSegments(path)
        routeIndex = route and #route or 0
    end
    if not route then return nil end
    while routeIndex > 0 do
        local current, following = route[routeIndex], route[routeIndex - 1]
        local dx, dy = current.x - carPosition.x, current.y - carPosition.y
        local previous = route[routeIndex + 1]
        local passed = previous and (dx * (current.x - previous.x) + dy * (current.y - previous.y)) <= 0
        if not previous and following then
            passed = dx * (following.x - current.x) + dy * (following.y - current.y) <= 0
        end
        local canAdvance = dx * dx + dy * dy <= 9
        if following and passed and dx * dx + dy * dy <= 324 then canAdvance = true end
        if not canAdvance or math.abs(current.z - carPosition.z) > 3.5 then break end
        routeIndex = routeIndex - 1
    end
    return route[routeIndex] or p
end

local function segmentAim(carPosition, node, speed)
    if not route or routeIndex < 1 then return node end
    local previous = route[routeIndex + 1]
    if not previous then return node end
    local dx, dy = node.x - previous.x, node.y - previous.y
    local length = math.sqrt(dx * dx + dy * dy)
    if length < 0.01 then return node end
    local along = ((carPosition.x - previous.x) * dx + (carPosition.y - previous.y) * dy) / length
    local lateral = ((carPosition.x - previous.x) * dy - (carPosition.y - previous.y) * dx) / length
    local look = clamp(15 + speed * 0.8, 15, 50)
    local following = route[routeIndex - 1]
    local continuation = 0
    if following then
        local nx, ny = following.x - node.x, following.y - node.y
        local bend = math.abs(math.atan2(dx * ny - dy * nx, dx * nx + dy * ny))
        if bend < 0.22 then continuation = math.min(look, math.sqrt(nx * nx + ny * ny)) end
        local remaining = length - along
        local outgoingLength = math.sqrt(nx * nx + ny * ny)
        if bend >= 0.22 and remaining < 14 and outgoingLength > 0.01 then
            local preview = math.min(outgoingLength, 10, math.max(0, 14 - remaining))
            local fraction = preview / outgoingLength
            return point(node.x + nx * fraction, node.y + ny * fraction,
                node.z + (following.z - node.z) * fraction)
        end
    end
    local offset = clamp(along + look, 0, length + continuation)
    local fraction = offset / length
    return point(previous.x + fraction * dx, previous.y + fraction * dy,
        previous.z + math.min(fraction, 1) * (node.z - previous.z)), dx / length, dy / length, lateral
end

local function upcomingTurn(x, y)
    if not route or routeIndex < 2 then return nil end
    local previous = route[routeIndex + 1]
    if not previous then return nil end
    local distance = 0
    local accumulated, bendStart = 0, nil
    for index = routeIndex, 2, -1 do
        local node, following = route[index], route[index - 1]
        local dx, dy = node.x - previous.x, node.y - previous.y
        local nx, ny = following.x - node.x, following.y - node.y
        local length = math.sqrt(dx * dx + dy * dy)
        if length > 0.1 then
            local remaining = length
            if index == routeIndex then
                remaining = clamp(((node.x - x) * dx + (node.y - y) * dy) / length, 0, length)
            end
            distance = distance + remaining
            if distance > 100 then return nil end
            local turn = math.atan2(dx * ny - dy * nx, dx * nx + dy * ny)
            if bendStart and distance - bendStart > 35 then accumulated, bendStart = 0, nil end
            if math.abs(turn) >= math.rad(5) then
                if not bendStart or accumulated * turn < 0 then accumulated, bendStart = 0, distance end
                accumulated = accumulated + turn
                if math.abs(accumulated) >= math.rad(17) then return bendStart, math.abs(accumulated) end
            end
        end
        previous = node
    end
end

function events.onSetCheckpoint(position, radius)
    checkpoint = {position = position, radius = clamp(radius, 1.5, 8), label = 'Серверный чекпоинт'}
    jobMarker('checkpoint', checkpoint)
end

function events.onDisableCheckpoint()
    checkpoint = nil
    jobMarker('checkpoint', nil)
end

function events.onSetRaceCheckpoint(_, position, _, radius)
    race = {position = position, radius = clamp(radius, 1.5, 8), label = 'Гоночный чекпоинт'}
    jobMarker('race', race)
end

function events.onDisableRaceCheckpoint()
    race = nil
    jobMarker('race', nil)
end

function events.onSetMapIcon(id, position, kind)
    icons[id] = {position = position, radius = 4, label = ('Значок №%d (тип %d)'):format(id, kind)}
    if source[0]==2 and id==iconId[0] then jobMarker('icon'..id,icons[id]) end
end

function events.onRemoveMapIcon(id)
    icons[id] = nil
    if source[0]==2 and id==iconId[0] then jobMarker('icon'..id,nil) end
end

local function writeControls(steer, gas, handbrake, nitro)
    setGameKeyState(keys.GOLEFT_GORIGHT, math.floor(steer * 127))
    setGameKeyState(keys.ACCELERATE, gas and 255 or 0)
    setGameKeyState(keys.BRAKE, 0) -- GTA uses the foot brake as reverse at rest.
    setGameKeyState(keys.HANDBRAKE, handbrake and 255 or 0)
    if nitro or owned == 'nitro' then
        setGameKeyState(keys.FIREWEAPON, nitro and 255 or 0)
    end
    owned = nitro and 'nitro' or true
end

local hornUntil,nextHorn=0,0
local function endHorn()
    if hornUntil>0 then
        setGameKeyState(keys.HORN,0)
        setVirtualKeyDown(0x48,false)
        hornUntil=0
    end
end

local function soundHorn(now)
    if now<nextHorn or not isGameWindowForeground or not isGameWindowForeground() then return end
    setGameKeyState(keys.HORN,255)
    setVirtualKeyDown(0x48,true)
    hornUntil,nextHorn=now+180,now+3500
end
pilot.soundHorn=soundHorn

local function release()
    endHorn()
    rail = nil
    if owned then
        writeControls(0, false, false, false)
        owned = false
    end
    steering, lastControl = 0, nil
    steerDirection, nextSteerChange = 0, 0
end

local function stop(reason)
    release()
    active, status, plan, priorCurve, nextScan = false, reason, {}, 0, 0
    route, routeTarget, routeIndex = nil, nil, nil
    airborneAt, landingAt, airBraked = nil, nil, nil
    turnSide, brakingForStop = nil, nil
    lastSample, nextImpact = nil, 0
end

function events.onGamemodeRestart()
    if taxi.enabled then taxi.enabled=false; taxi.resetCatch=true; clearJob() end
    checkpoint, race, icons = nil, nil, {}
    stop('Game mode restarted')
end

pilot.poleRayOffsets={0,-0.5,0.5,-1,1}
pilot.poleCollision=true

local function probe(from, to, rays, halfWidth, checkCars)
    local dx, dy = to.x - from.x, to.y - from.y
    local length = math.sqrt(dx * dx + dy * dy)
    if length < 0.001 then return false end
    local blocked = false
    for _, side in ipairs(pilot.poleCollision and pilot.poleRayOffsets or lateralSamples) do
        local ox, oy = dy / length * side * halfWidth, -dx / length * side * halfWidth
        local az,bz=from.z,to.z
        local floorA,floorB
        if getGroundZFor3dCoord then
            floorA=getGroundZFor3dCoord(from.x+ox,from.y+oy,az+0.7)
            floorB=getGroundZFor3dCoord(to.x+ox,to.y+oy,bz+0.7)
            if floorA and math.abs(az-floorA)<1.6 then az=math.max(az,floorA+0.62) end
            if floorB and math.abs(bz-floorB)<1.6 then bz=math.max(bz,floorB+0.62) end
        end
        local lowHit,upperHit=false,false
        local function cast(height,cars,people)
            local a=point(from.x+ox,from.y+oy,az+height)
            local b=point(to.x+ox,to.y+oy,bz+height)
            local hit=processLineOfSight(a.x,a.y,a.z,b.x,b.y,b.z,true,
                cars and not (pilot.hideVehicles and setCarCollision),
                people and not (pilot.hidePeople and setCharCollision),true,true,false,false,false)
            if showRays[0] then rays[#rays+1]={a,b,hit} end
            return hit
        end
        if pilot.poleCollision then lowHit=cast(-0.42,false,false) end
        for _,height in ipairs(heightSamples) do
            local hit=cast(height,checkCars~=false,true)
            if height<0 then lowHit=lowHit or hit else upperHit=upperHit or hit end
        end
        local ramp=false
        if lowHit and not upperHit and floorA and floorB then
            local rise=floorB-floorA
            if rise>=0.08 and rise<=0.65*length+0.15 then
                local mid=getGroundZFor3dCoord((from.x+to.x)/2+ox,(from.y+to.y)/2+oy,math.max(az,bz)+0.7)
                ramp=mid and mid>=floorA-0.15 and mid<=floorB+0.15
                    and mid-floorA<=0.65*length/2+0.15 and floorB-mid<=0.65*length/2+0.15
            end
        end
        blocked=blocked or upperHit or (lowHit and not ramp)
    end
    return blocked
end

local nextGateProbe=0
local function checkGateAhead(car,now)
    if now<nextGateProbe or now<nextHorn then return end
    nextGateProbe=now+350
    local x,y,z=getOffsetFromCarInWorldCoords(car,0,2.8,0)
    local bx,by=getOffsetFromCarInWorldCoords(car,0,8,0)
    local ground=getGroundZFor3dCoord(x,y,z+1)
    local ahead=getGroundZFor3dCoord(bx,by,z+2)
    if ground and ahead and math.abs(ahead-ground)<2 and
        probe(point(x,y,ground+0.7),point(bx,by,ahead+0.7),{},1,true) then
        soundHorn(now)
    end
end

local function waterAt(x, y, pavement)
    if not getWaterHeightAtCoords then return false end
    local height, value = getWaterHeightAtCoords(x, y, true)
    if height == true then height = value end
    return type(height) == 'number' and height > -100
        and height >= pavement - 0.35
end

local function scan(origin, fx, fy, grade, curvature, horizon, rays, halfWidth, clearance)
    local function at(distance)
        local angle = curvature * distance
        local forward, right = distance, 0
        if curvature ~= 0 then
            forward, right = math.sin(angle) / curvature, (1 - math.cos(angle)) / curvature
        end
        return point(origin.x + fx * forward + fy * right,
            origin.y + fy * forward - fx * right, origin.z + grade * forward)
    end

    local clear = 0
    local path = {origin}
    local previous = origin
    local remaining = horizon
    local drop, water = false, false
    while remaining > 0 do
        local step = math.min(remaining, clear < 6 and 1.5 or 5)
        local distance = clear + step
        local nextPoint = at(distance)
        local pavement = nextPoint.z - (clearance or 0.6)
        if clearance then
            local altitude = getGroundZFor3dCoord(nextPoint.x, nextPoint.y, math.max(nextPoint.z, previous.z) + 1.2)
            if altitude then
                local surfaceHeight = altitude + clearance
                if math.abs(surfaceHeight - previous.z) <= 0.55 * step + 0.15 then
                    nextPoint.z = surfaceHeight
                    pavement = altitude
                end
            end
            if distance <= 60 then
                local floor = previous.z - clearance - (0.45 * step + 0.6)
                if not altitude or altitude < floor then drop = true end
                local heading = curvature * distance
                local rightX = fy * math.cos(heading) - fx * math.sin(heading)
                local rightY = -fx * math.cos(heading) - fy * math.sin(heading)
                for _, side in ipairs({-1, 1}) do
                    local offset = side * halfWidth * 0.8
                    local wheelGround = getGroundZFor3dCoord(nextPoint.x + rightX * offset,
                        nextPoint.y + rightY * offset, nextPoint.z + 0.5)
                    if not wheelGround or (altitude and wheelGround < altitude - 1.15) then drop = true end
                    if waterAt(nextPoint.x + rightX * offset, nextPoint.y + rightY * offset,
                        wheelGround or pavement) then water = true end
                end
            end
        end
        if distance <= 85 and waterAt(nextPoint.x, nextPoint.y, pavement) then water = true end
        if drop or water then break end
        if probe(previous, nextPoint, rays, halfWidth) then break end
        path[#path + 1] = nextPoint
        clear, previous, remaining = distance, nextPoint, remaining - step
    end
    return clear, path, drop or water, water
end

local function replan(car, target, speed, distance, roadPoint, entryEnd)
    local x, y, z = getCarCoordinates(car)
    local position, roadX, roadY, lateral = target.position
    if roadPoint then position, roadX, roadY, lateral = segmentAim(point(x, y, z), roadPoint, speed) end
    local nose, halfWidth = 2.8, 1.05
    if getModelDimensions and getCarModel then
        local minX, _, _, maxX, maxY = getModelDimensions(getCarModel(car))
        if maxY and maxY > 0 then
            nose = maxY + 0.08
            halfWidth = clamp((maxX - minX) * 0.5 + 0.28, 0.8, 2.2)
        end
    end
    local sx, sy = getOffsetFromCarInWorldCoords(car, 0, nose, 0)
    local sz = z + 0.12
    local clearance
    if getGroundZFor3dCoord then
        local ground = getGroundZFor3dCoord(x, y, z + 0.1)
        local height = ground and z - ground
        if height and height >= 0.15 and height <= 2.1 then
            clearance = math.max(0.43, height + 0.12)
            local frontGround = getGroundZFor3dCoord(sx, sy, sz + 1.1)
            if frontGround and math.abs(frontGround - ground) <= nose * 0.55 then
                sz = frontGround + clearance
            end
        end
    end
    local ax, ay, az = getOffsetFromCarInWorldCoords(car, 0, 1, 0)
    local horizontal = math.sqrt((ax - x)^2 + (ay - y)^2)
    if horizontal < 0.01 then return {target = target.label, distance = distance, limit = 0} end
    local fx, fy = (ax - x) / horizontal, (ay - y) / horizontal
    local dx, dy = position.x - x, position.y - y
    local lengthToAim = math.sqrt(dx * dx + dy * dy)
    local grade = 0
    local forwardToAim = dx * fx + dy * fy
    if roadPoint and lengthToAim > 7 and forwardToAim > lengthToAim * 0.65 then
        grade = clamp((roadPoint.z - (z-(clearance or 0.6))) / lengthToAim, -0.45, 0.45)
    end
    local angle = math.atan2(dx * fy - dy * fx, forwardToAim)
    local turnDistance, turnAngle = upcomingTurn(x, y)
    local horizon = clamp(speed * 0.8 + speed * speed / 11 + 12, 18, 180)
    if taxi.enabled and taxi.phase=='pickup' and target==taxi.target and math.abs(z-target.position.z)<=3 then
        horizon=math.min(horizon,math.max(0,distance-2.5-nose))
    end
    if entryEnd then
        local remaining = math.sqrt((entryEnd.x-x)^2+(entryEnd.y-y)^2)
        horizon = math.min(horizon, remaining)
    end
    local rays = {}
    local origin = point(sx, sy, sz)
    local correction = clamp(angle / clamp(speed * 0.75 + 13, 13, 38), -0.11, 0.11)
    local committingTurn = turnDistance and turnDistance < 14 and math.abs(angle) > 0.14
    local sharpTurn = committingTurn and turnAngle >= math.rad(45)
    local cornerSteer = committingTurn or (routeIndex == 1 and distance < 23)
    if cornerSteer then
        local divisor = sharpTurn and 1.25 or (committingTurn and 3.2 or 9)
        correction = clamp(angle / divisor, -0.11, 0.11)
    end
    local deadband = priorCurve == 0 and 0.075 or 0.04
    if math.abs(angle) < deadband then correction = 0 end
    local boundary
    if roadX and math.abs(lateral) < 5 then boundary = localBoundary(x, y, z, roadX, roadY, lateral) end
    if roadX and not cornerSteer then
        local heading = math.atan2(roadX * fy - roadY * fx, roadX * fx + roadY * fy)
        if math.abs(heading) < 1.25 then
            local low, high = -0.45, 0.45
            if boundary then
                low = math.max(low, -boundary.left + halfWidth + 0.45)
                high = math.min(high, boundary.right - halfWidth - 0.45)
                if low > high then low, high = 0, 0 end
            end
            local crossTrack = lateral - clamp(lateral, low, high)
            local look = clamp(12 + speed * 0.45, 12, 34)
            if math.abs(heading) <= 0.035 and crossTrack == 0 then
                correction = 0
            else
                correction = clamp((heading * 1.25 - math.atan(crossTrack * 2.1 / look)) / (look * 0.8), -0.11, 0.11)
            end
        end
    end
    if math.abs(angle) > 2.1 then
        turnSide = turnSide or (angle < 0 and -1 or 1)
        correction = turnSide * 0.11
    elseif math.abs(angle) < 1.3 then
        turnSide = nil
    end
    local curve = correction
    local scanLength = curve == 0 and horizon or math.min(horizon, 1.8 / math.abs(curve))
    local clear, path, drop, water = scan(origin, fx, fy, grade, curve, scanLength, rays, halfWidth, clearance)
    local blocked = clear < scanLength - 0.01
    local limit = math.huge
    if turnDistance and turnDistance <= 20 then
        limit = clamp(43 - turnAngle * 11, 14, 40)
    end
    if blocked then
        local margin = water and 12 or (drop and 3 or 2)
        limit = math.min(limit, math.sqrt(15 * math.max(0, clear - margin)))
    end
    local turn = turnSide and math.abs(angle) > 2.1 and math.abs(curve) >= 0.05 and clear >= 8
    local mode = 'Driving'
    if blocked then
        mode = water and 'Water ahead' or (drop and 'Road edge' or 'Blocked')
    elseif turn then
        mode = 'Turning around'
    end
    priorCurve = curve
    local result = {target = target.label, distance = distance, angle = angle, rays = rays,
        front = clear, drop = drop, blocked = blocked, limit = limit, clear = clear, path = path, mode = mode}
    result.turnDistance, result.turnAngle = turnDistance, turnAngle
    result.boundary = boundary
    result.steer = clamp(curve * 10, -1, 1)
    result.quickSteering = turn or committingTurn
    result.sharpSteering = sharpTurn or turn
    result.recenter = roadX and math.abs(lateral) > 0.6
    result.nitro = curve == 0 and math.abs(angle) < 0.09 and clear >= 55
        and clear >= horizon - 0.01 and distance > clear + 20
        and (not turnDistance or turnDistance > horizon)
    return result
end

local function drawLine(a, b, color, width)
    local okA, x1, y1 = convert3DCoordsToScreenEx(a.x, a.y, a.z)
    local okB, x2, y2 = convert3DCoordsToScreenEx(b.x, b.y, b.z)
    if okA and okB then renderDrawLine(x1, y1, x2, y2, width, color) end
end

local function drawPlan()
    if showLines[0] and route then
        for i = routeIndex, math.max(2, routeIndex - 25), -1 do
            local a, b = route[i], route[i - 1]
            drawLine(point(a.x, a.y, a.z + 0.35), point(b.x, b.y, b.z + 0.35), 0xCC74AEFF, 2)
        end
    end
    if showLines[0] and plan.path then
        for i = 2, #plan.path do drawLine(plan.path[i - 1], plan.path[i], 0xFF58E0B3, 3) end
    end
    if showRays[0] and plan.rays then
        for _, ray in ipairs(plan.rays) do
            drawLine(ray[1], ray[2], ray[3] and 0xDDF45050 or 0x8869A9FF, 1)
        end
    end
end

local function recoverAirborne(car, now, speed)
    if isCarInAirProper and isCarInAirProper(car) then
        airborneAt, landingAt = airborneAt or now, nil
        if not airBraked and (now - airborneAt < 220 or speed <= 11) then return false end
        if not airBraked then
            airBraked = true
        end
        status = 'Airborne'
    elseif airBraked then
        landingAt = landingAt or now
        if now - landingAt >= 160 then
            airborneAt, landingAt, airBraked, nextScan = nil, nil, nil, 0
            return false
        end
        status = 'Landing'
    else
        airborneAt = nil
        return false
    end
    writeControls(0, false, false, false)
    steering, lastControl = 0, nil
    return true
end

local function sampleCollision(car, now, speed, x, y, z)
    local health = getCarHealth and getCarHealth(car)
    local previous = lastSample
    lastSample = {car = car, time = now, health = health, speed = speed}
    if not previous or previous.car ~= car or now - previous.time > 200 or now < nextImpact then return end
    local speedLoss = previous.speed - speed
    local damage = health and previous.health and previous.health - health or 0
    local impact = (damage >= 5 and speedLoss >= 0.6)
        or (speedLoss >= 5 and plan.front and plan.front < 8 and not brakingForStop)
    if impact then
        rememberCollision(x, y, z)
        nextImpact = now + 1500
        nextScan = 0
    end
end

-- The router stores the destination first. Normals use the actual direction of travel.
local function rightLanePath(path)
    if #path < 2 then return path end
    local lane = {}
    local function direction(a, b)
        local dx, dy = b.x - a.x, b.y - a.y
        local length = math.sqrt(dx * dx + dy * dy)
        if length < 0.001 then return 0, 0 end
        return dx / length, dy / length
    end
    for i, p in ipairs(path) do
        local ix, iy = direction(path[i + 1] or p, p)
        local ox, oy = direction(p, path[i - 1] or p)
        if i == 1 then ox, oy = ix, iy end
        if i == #path then ix, iy = ox, oy end
        local scale = 1.65 / math.max(0.8, 1 + ix * ox + iy * oy)
        lane[i] = point(p.x + (iy + oy) * scale, p.y - (ix + ox) * scale, p.z)
    end
    local function mix(a, b, t)
        return point(a.x + (b.x-a.x)*t, a.y + (b.y-a.y)*t, a.z + (b.z-a.z)*t)
    end
    local smooth = {lane[1]}
    for i = 2, #lane - 1 do
        local p, a, b = lane[i], lane[i-1], lane[i+1]
        local la, lb = nodeDistance(p,a), nodeDistance(p,b)
        local trim = math.min(7, la * 0.3, lb * 0.3)
        if trim > 0.3 then
            local enter, leave = mix(p,a,trim/la), mix(p,b,trim/lb)
            smooth[#smooth+1] = enter
            for j = 1, 6 do
                local t = j/6
                smooth[#smooth+1] = mix(mix(enter,p,t),mix(p,leave,t),t)
            end
        else
            smooth[#smooth+1] = p
        end
    end
    smooth[#smooth+1] = lane[#lane]
    return smooth
end

local function directApproach(start, destination, clearance, halfWidth, checkHeight)
    local dx, dy = destination.x-start.x, destination.y-start.y
    local length = math.sqrt(dx*dx + dy*dy)
    if length < 0.01 or not getGroundZFor3dCoord then return nil end
    local count = math.ceil(length/3)
    local path, previous = {[count+1]=start}, start
    for i=1,count do
        local t = i/count
        local x,y = start.x+dx*t,start.y+dy*t
        local ground = getGroundZFor3dCoord(x,y,previous.z+2.5)
        if not ground or math.abs(ground-previous.z) > 0.45*(length/count)+0.25 then return nil end
        for _,side in ipairs(lateralSamples) do
            local px,py = x+dy/length*side*halfWidth,y-dx/length*side*halfWidth
            local floor = getGroundZFor3dCoord(px,py,ground+1.5)
            if not floor or math.abs(floor-ground)>0.8 or waterAt(px,py,floor) then return nil end
            if not processLineOfSight(px,py,floor+1,px,py,floor-0.6,true,false,false,true,true,false,false,false) then return nil end
        end
        if probe(point(previous.x,previous.y,previous.z+clearance),point(x,y,ground+clearance),
            {},halfWidth,(i-1)*length/count>3.5) then return nil end
        previous = point(x,y,ground)
        path[count-i+1] = previous
    end
    if checkHeight and math.abs(previous.z+clearance-destination.z)>3 then return nil end
    return path
end

local function laneSteering(path,index,along)
    local a,b = path[index+1],path[index]
    if not a or not b then return 0 end
    local function corner(first,middle,last)
        if not first or not last then return 0 end
        local ax,ay = middle.x-first.x,middle.y-first.y
        local bx,by = last.x-middle.x,last.y-middle.y
        return math.atan2(ay*bx-ax*by,ax*bx+ay*by)
    end
    local before = corner(path[index+2],a,b)*clamp(1-along/4,0,1)
    local after = corner(a,b,path[index-1])*clamp(1-(nodeDistance(a,b)-along)/4,0,1)
    return clamp((before+after)*2,-1,1)
end

local function joinRoad(path, start, clearance, width)
    -- The road is stored backwards. Sample neighbouring entrances by distance
    -- along it so a blocked projection does not stall the whole pickup.
    local first = path[#path]
    local nextPoint = path[#path-1]
    local dx,dy = nextPoint.x-first.x,nextPoint.y-first.y
    local length = math.sqrt(dx*dx+dy*dy)
    local projection = length > 0 and clamp(((start.x-first.x)*dx+(start.y-first.y)*dy)/length,0,length) or 0
    local function locate(distance)
        for i=#path-1,1,-1 do
            local a,b = path[i+1],path[i]
            local lx,ly = b.x-a.x,b.y-a.y
            local span = math.sqrt(lx*lx+ly*ly)
            if span>0.001 and distance<=span then
                local t = distance/span
                return point(a.x+t*lx,a.y+t*ly,a.z+t*(b.z-a.z)),i+(t<1 and 1 or 0)
            end
            distance=distance-span
        end
    end
    local approach,entry,cut
    for _,offset in ipairs({0,6,-6,12,-12,24,-24,36,-36}) do
        if projection+offset>=0 then
            entry,cut = locate(projection+offset)
            if entry then
                local dist = math.sqrt((entry.x-start.x)^2+(entry.y-start.y)^2)
                if dist<0.01 and math.abs(start.z-entry.z)<=2 then
                    entry=start
                    break
                end
                approach=directApproach(start,entry,clearance,width,false)
                if approach and math.abs(approach[1].z-entry.z)<=2 then
                    entry=approach[1]
                    break
                end
            end
            entry,approach=nil,nil
        end
    end
    if not entry then return nil end
    for i=#path,cut+1,-1 do path[i]=nil end
    path[cut]=entry
    local roadIndex = #path-1
    if approach then
        for i=2,#approach do path[#path+1] = approach[i] end
    end
    return roadIndex
end

local function alignForDeparture(car,dt)
    local a,b=route[routeIndex+1],route[routeIndex]
    local x,y,z=getCarCoordinates(car)
    local fx,fy=getOffsetFromCarInWorldCoords(car,0,1,0)
    local heading=math.atan2(x-fx,fy-y)
    local goal=math.atan2(a.x-b.x,b.y-a.y)
    local delta=(goal-heading+math.pi)%(2*math.pi)-math.pi
    local start=point(x,y,z-rail.clearance)
    if math.abs(delta)<math.rad(9) then
        local join=routeIndex
        for i=routeIndex,1,-1 do
            join=i
            if nodeDistance(start,route[i])>=8 then break end
        end
        local path=directApproach(start,route[join],rail.clearance,1.25,false)
        if path then
            for i=#route,join,-1 do route[i]=nil end
            for _,q in ipairs(path) do route[#route+1]=q end
            routeIndex=#route-1
            rail.joinIndex=nil
            rail.along,rail.speed=0,0
            plan,nextScan={},0
            return true
        end
    end

    local turn=clamp(delta,-0.75*dt,0.75*dt)
    local speed=math.min(2.5,math.max(0.65,nodeDistance(start,b)*0.3))
    local function advance(direction)
        local angle=heading+turn/2
        local xx=x-math.sin(angle)*speed*dt*direction
        local yy=y+math.cos(angle)*speed*dt*direction
        local floor=getGroundZFor3dCoord(xx,yy,z+1.5)
        if not floor or math.abs(floor-start.z)>0.65 or waterAt(xx,yy,floor) then return false end
        local nextPos=point(xx,yy,floor+rail.clearance)
        if probe(point(x,y,z),nextPos,{},1.25,true) then return false end
        setCarCoordinatesNoOffset(car,xx,yy,nextPos.z)
        setCarHeading(car,math.deg(heading+turn)%360)
        setCarForwardSpeed(car,speed*direction)
        writeControls(clamp(-delta*direction*2,-1,1),direction>0,direction<0,false)
        return true
    end
    if dt>0 and (advance(1) or advance(-1)) then return false end
    setCarForwardSpeed(car,0)
    writeControls(0,false,true,false)
    return false
end

-- Rank actual road segments, including roads whose nodes lie beyond the nearest node.
local function nearbyEntrances(start)
    indexRoad()
    local candidates, seen = {}, {}
    local sx,sy=roadSector(start.x,start.y)
    for ix=sx-1,sx+1 do
        for iy=sy-1,sy+1 do
            for _,id in ipairs(roadSectors[roadSectorKey(ix,iy)] or {}) do
                local a=road[id]
                for _,other in ipairs(a.links) do
                    local b=road[other]
                    local key=math.min(id,other)..':'..math.max(id,other)
                    if b and not seen[key] then
                        seen[key]=true
                        local dx,dy=b.x-a.x,b.y-a.y
                        local length=math.sqrt(dx*dx+dy*dy)
                        if length>1 then
                            local along=clamp(((start.x-a.x)*dx+(start.y-a.y)*dy)/length,0,length)
                            for _,offset in ipairs({0,-8,8,-20,20}) do
                                local t=(along+offset)/length
                                if t>=0 and t<=1 then
                                    local q=point(a.x+t*dx,a.y+t*dy,a.z+t*(b.z-a.z))
                                    candidates[#candidates+1]={p=q,d=nodeDistance(start,q),from=id,to=other}
                                end
                            end
                        end
                    end
                end
            end
        end
    end
    table.sort(candidates,function(a,b) return a.d<b.d end)
    return candidates
end

-- Both legs use the same ground, water and obstacle checks as a straight entry.
local function bentEntry(start, goal, clearance, width, offset)
    local dx,dy=goal.x-start.x,goal.y-start.y
    local length=math.sqrt(dx*dx+dy*dy)
    if length<2 then return end
    local mid=point((start.x+goal.x)/2-dy/length*offset,
        (start.y+goal.y)/2+dx/length*offset,(start.z+goal.z)/2)
    local first=directApproach(start,mid,clearance,width,false)
    if not first then return end
    local second=directApproach(first[1],goal,clearance,width,false)
    if not second then return end
    for i=2,#first do second[#second+1]=first[i] end
    return second
end

-- Rejoin the current route beyond the obstacle, keeping its remaining nodes.
local function bypassObstacle(start,width)
    -- Sample along the road so the offset follows bends in a long divider.
    local function station(distance)
        local a=start
        for i=routeIndex,1,-1 do
            local b=route[i]
            local length=nodeDistance(a,b)
            if length>=distance and length>0 then
                local t=distance/length
                return point(a.x+(b.x-a.x)*t,a.y+(b.y-a.y)*t,a.z+(b.z-a.z)*t),i
            end
            distance,a=distance-length,b
        end
        return route[1],1
    end
    local function install(path,i,goal)
        local keep=nodeDistance(goal,route[i])<0.01 and i-1 or i
        for j=#route,keep+1,-1 do route[j]=nil end
        for _,q in ipairs(path) do route[#route+1]=q end
        routeIndex=#route-1
        rail.along,rail.speed,rail.align,rail.alignHeading=0,0,true,nil
        rail.joinIndex=nil
        plan,nextScan={},0
        return true
    end
    for _,offset in ipairs({width*2,-width*2,width*3.5,-width*3.5}) do
        local previous,base=start,start
        local driven={start}
        for distance=4,100,8 do
            local center=station(distance)
            local dx,dy=center.x-base.x,center.y-base.y
            local length=math.sqrt(dx*dx+dy*dy)
            if length<0.1 then break end
            local side=point(center.x+dy/length*offset,center.y-dx/length*offset,center.z)
            local leg=directApproach(previous,side,rail.clearance,width,false)
            if not leg then break end
            for j=#leg-1,1,-1 do driven[#driven+1]=leg[j] end
            previous,base=leg[1],center
            local goal,i=station(distance+10)
            local merge=distance>=12 and directApproach(previous,goal,rail.clearance,width,false)
            if merge and math.abs(merge[1].z-goal.z)<1.5 then
                for j=#driven-1,1,-1 do merge[#merge+1]=driven[j] end
                return install(merge,i,goal)
            end
        end
    end
    local previous=start
    local ahead=16
    for i=routeIndex,1,-1 do
        local b=route[i]
        local length=nodeDistance(previous,b)
        if length>=ahead or i==1 then
            if length<0.01 then return end
            local t=math.min(1,ahead/length)
            local goal=point(previous.x+(b.x-previous.x)*t,previous.y+(b.y-previous.y)*t,
                previous.z+(b.z-previous.z)*t)
            if nodeDistance(start,goal)<7 then return end
            for _,offset in ipairs({width*2.5,-width*2.5,width*4,-width*4,width*7,-width*7}) do
                local path=bentEntry(start,goal,rail.clearance,width,offset)
                if path and math.abs(path[1].z-goal.z)<1.5 then
                    return install(path,i,goal)
                end
            end
            return
        end
        previous,ahead=b,ahead-length
    end
end

local function prepareDeparture(now)
    local entry=taxi.departure
    if entry.target then return entry.target end
    if now<(entry.retry or 0) then return end
    local car=storeCarCharIsInNoSave(PLAYER_PED)
    local x,y,z=getCarCoordinates(car)
    local ground=getGroundZFor3dCoord(x,y,z+0.5)
    if not ground then entry.retry=now+400; return end
    local start=point(x,y,ground)
    if not entry.candidates or nodeDistance(start,entry.start)>1 then
        entry.start,entry.index,entry.attempt=start,1,0
        entry.candidates=nearbyEntrances(start)
    end
    local width=1.25
    if getModelDimensions and getCarModel then
        local left,_,_,right=getModelDimensions(getCarModel(car))
        if right and left then width=math.max(0.75,(right-left)/2+0.25) end
    end
    for _=1,2 do
        -- Try nearby straight entries first, then go around a local obstruction.
        local offset
        if entry.index>4 or not entry.candidates[entry.index] then
            local n=math.min(4,#entry.candidates)
            if entry.attempt<n*4 then
                local attempt=entry.attempt
                entry.attempt=attempt+1
                offset=({6,-6,12,-12})[math.floor(attempt/n)+1]
                entry.detourIndex=attempt%n+1
            end
        end
        local candidate=entry.candidates[offset and entry.detourIndex or entry.index]
        if not candidate then
            entry.candidates,entry.retry=nil,now+1000
            return
        end
        if not offset then entry.index=entry.index+1 end
        if candidate.d<=2 then taxi.roadEntry=candidate; taxi.departure=nil; return end
        local clearance=clamp(z-ground,0.3,1.6)
        local approach
        if offset then approach=bentEntry(start,candidate.p,clearance,width,offset)
        else approach=directApproach(start,candidate.p,clearance,width,false) end
        if approach and math.abs(approach[1].z-candidate.p.z)<=2 then
            entry.segment=candidate
            entry.target={position=approach[1],radius=1,label='Выезд на дорогу',approach=approach}
            print(('[Taxi] Road entry chosen: %.1f m, %s'):format(candidate.d,offset and 'detour' or 'straight'))
            return entry.target
        end
    end
end

local function routeFromEntry(entry,start,finish)
    local best,bestCost
    local function consider(from,to)
        local a,b=road[from],road[to]
        local dx,dy=b.x-a.x,b.y-a.y
        local span=dx*dx+dy*dy
        if span>0 then
            local t=((finish.x-a.x)*dx+(finish.y-a.y)*dy)/span
            local along=((start.x-a.x)*dx+(start.y-a.y)*dy)/span
            local q=point(a.x+t*dx,a.y+t*dy,a.z+t*(b.z-a.z))
            if t>=0 and t<=1 and t>along and nodeDistance(q,finish)<=4 then
                local cost=nodeDistance(start,q)
                if not bestCost or cost<bestCost then best,bestCost={q,start},cost end
                return
            end
        end
        local path,cost=makeRoute(b,finish,4,b.x-a.x,b.y-a.y,to,from)
        if not path then return end
        cost=cost+nodeDistance(start,b)+nodeDistance(path[1],finish)
        if bestCost and cost>=bestCost then return end
        if nodeDistance(start,b)>0.2 then path[#path+1]=start end
        best,bestCost=path,cost
    end
    consider(entry.from,entry.to)
    for _,id in ipairs(road[entry.to].links) do
        if id==entry.from then consider(entry.to,entry.from); break end
    end
    if not best or #best<2 then return end
    local lane=rightLanePath(best)
    lane[#lane]=start
    return lane
end

local function pickupOffLane(path,p)
    for i=2,#path do
        local a,b=path[i-1],path[i]
        local dx,dy=b.x-a.x,b.y-a.y
        local sq=dx*dx+dy*dy
        local t=sq>0 and clamp(((p.x-a.x)*dx+(p.y-a.y)*dy)/sq,0,1) or 0
        if (p.x-a.x-t*dx)^2+(p.y-a.y-t*dy)^2<=3^2 and
            math.abs(p.z-a.z-t*(b.z-a.z))<=3 then return false end
    end
    return true
end

local function pickupApproach(start,p,clearance,width,searchAround,shortDetour)
    local dx,dy=start.x-p.x,start.y-p.y
    local length=math.sqrt(dx*dx+dy*dy)
    if length<0.01 then return end
    local stop=point(p.x+2.5*dx/length,p.y+2.5*dy/length,p.z)
    local path
    if not shortDetour then
        path=directApproach(start,stop,clearance,width,true)
        if path then return path end
    end
    local offsets=shortDetour and {2.5,-2.5,4,-4,6,-6} or {6,-6,12,-12}
    for _,side in ipairs(offsets) do
        path=bentEntry(start,stop,clearance,width,side)
        if path and math.abs(path[1].z+clearance-p.z)<=3 then return path end
    end
    if not searchAround then return end
    -- Try another direction of approach when a wall blocks the usual stopping point.
    for _,radius in ipairs({8,16,24}) do
        local heading=math.atan2(dy,dx)
        for _,offset in ipairs({0.79,-0.79,1.57,-1.57,2.36,-2.36,3.14}) do
            local angle=heading+offset
            local fx,fy=math.cos(angle),math.sin(angle)
            local opening=point(p.x+radius*fx,p.y+radius*fy,p.z)
            local first=directApproach(start,opening,clearance,width,false)
            if first then
                local finish=point(p.x+2.5*fx,p.y+2.5*fy,p.z)
                local last=directApproach(first[1],finish,clearance,width,true)
                if last then
                    for i=2,#first do last[#last+1]=first[i] end
                    return last
                end
            end
        end
    end
end

local function holdForPassenger(car, reason)
    if rail then rail.speed=0 end
    setCarForwardSpeed(car,0)
    writeControls(0,false,true,false)
    status=reason
end

local function drive(now, departureTarget)
    if not isCharInAnyCar(PLAYER_PED) then return stop('Sit in the driver seat') end
    local car = storeCarCharIsInNoSave(PLAYER_PED)
    if getDriverOfCar(car) ~= PLAYER_PED then return stop('Sit in the driver seat') end
    local target = departureTarget or taxi.target
    if not target then
        release()
        plan, routeTarget, status = {}, nil, 'Waiting for target'
        return
    end
    local p = target.position
    local x, y, z = getCarCoordinates(car)
    local picking=taxi.enabled and taxi.phase=='pickup' and not departureTarget
    local gap
    if picking and math.abs(z-p.z)<=3 then
        gap=math.sqrt((x-p.x)^2+(y-p.y)^2)
        taxi.pickupGap=gap
        if gap<=2.6 then
            holdForPassenger(car,'Target reached')
            return
        end
    elseif picking then
        taxi.pickupGap=nil
    end
    local speed = math.abs(getCarSpeed(car))
    if taxi.enabled and rail and rail.departure and nodeDistance(rail.departure,point(x,y,z))>=5 then
        print(('[Taxi] Moved 5 m towards %s, distance to target %.0f m'):format(taxi.phase,nodeDistance(point(x,y,z),p)))
        rail.departure=nil
    end
    sampleCollision(car, now, speed, x, y, z)
    if not rail or rail.car ~= car or not routeTarget or
        (p.x - routeTarget.x)^2 + (p.y - routeTarget.y)^2 > 4 or
        ((taxi.enabled or source[0] ~= 0) and math.abs(p.z - routeTarget.z) > 1) then
        local fx, fy = getOffsetFromCarInWorldCoords(car, 0, 1, 0)
        local ground = getGroundZFor3dCoord and getGroundZFor3dCoord(x,y,z+0.4)
        local clearance = clamp(ground and z-ground or 0.6,0.3,1.6)
        local start=point(x,y,z-clearance)
        local onRoad=not departureTarget and taxi.enabled and taxi.roadEntry
        local lane
        if onRoad and nodeDistance(onRoad.p,start)<5 then
            lane=routeFromEntry(onRoad,start,p)
        end
        local path=departureTarget and departureTarget.approach or lane
        if not path then
            local nodes=road and makeRoute(start,p,(not taxi.enabled and source[0]==0) and 0 or 4,fx-x,fy-y)
            path=nodes and rightLanePath(nodes) or {start}
        end
        route,routeIndex,routeTarget=path,#path-1,point(p.x,p.y,p.z)
        rail={car=car,along=0,time=now,speed=speed,clearance=clearance}
        if lane then
            print(('[Taxi] Turning onto passenger route: %.0f m to marker'):format(nodeDistance(start,p)))
        end
        rail.offLane=picking and pickupOffLane(path,p)
        plan = {}
        rail.entryPending = not lane and not departureTarget and routeIndex > 0
        rail.align = (lane ~= nil or departureTarget ~= nil) and routeIndex > 0
        if taxi.enabled then rail.departure=point(x,y,z) end
        nextScan = 0
    end
    if picking and not rail.finalPickup and (routeIndex==0 or (rail.offLane and gap and gap<=35))
        and now>=(rail.pickupRetry or 0) then
        rail.pickupRetry=now+650
        local width=1.25
        if getModelDimensions and getCarModel then
            local left,_,_,right=getModelDimensions(getCarModel(car))
            if left and right then width=math.max(0.75,(right-left)/2+0.25) end
        end
        local approach=pickupApproach(point(x,y,z-rail.clearance),p,rail.clearance,width,routeIndex==0)
        rail.seekingPickup=not approach
        if not approach and routeIndex==0 and gap and gap<=60 and (rail.pickupScouts or 0)<4 then
            local start=point(x,y,z-rail.clearance)
            local heading=math.atan2(p.y-y,p.x-x)
            rail.scouted=rail.scouted or {}
            rail.scouted[collisionKey(x,y,z)]=true
            for _,offset in ipairs({0,0.65,-0.65,1.25,-1.25,1.85,-1.85}) do
                local angle=heading+offset
                local q=point(x+9*math.cos(angle),y+9*math.sin(angle),start.z)
                local key=collisionKey(q.x,q.y,q.z)
                local candidate=not rail.scouted[key] and directApproach(start,q,rail.clearance,width,false)
                if candidate then
                    rail.scouted[key]=true
                    rail.pickupScouts=(rail.pickupScouts or 0)+1
                    rail.entryPending,rail.offLane,rail.align=false,true,true
                    route,routeIndex=candidate,#candidate-1
                    rail.along,rail.speed,rail.time=0,0,now
                    plan,nextScan={},0
                    break
                end
            end
        end
        if approach then
            route,routeIndex=approach,#approach-1
            rail.entryPending,rail.finalPickup,rail.align=false,true,true
            rail.joinIndex,rail.alignHeading=nil,nil
            rail.along,rail.speed,rail.time=0,0,now
            plan,nextScan={},0
            setCarForwardSpeed(car,0)
            print(('[Taxi] Leaving road for pickup, %.1f m to passenger'):format(nodeDistance(point(x,y,z),p)))
        end
    end
    if rail.entryPending then
        if now >= (rail.retry or 0) then
            local width = 1.25
            if getModelDimensions and getCarModel then
                local left,_,_,right = getModelDimensions(getCarModel(car))
                if left and right then width = math.max(0.75,(right-left)*0.5+0.25) end
            end
            local index = joinRoad(route,point(x,y,z-rail.clearance),rail.clearance,width)
            if index then
                rail.entryPending,rail.joinIndex,rail.align = false,index,true
                routeIndex,rail.time,rail.speed = #route-1,now,0
            else
                rail.retry = now+1000
            end
        end
        if rail.entryPending then
            checkGateAhead(car,now)
            status = 'No clear entry'
            setCarForwardSpeed(car,0)
            writeControls(0,false,true,false)
            return
        end
    end
    if routeIndex == 0 then
        local horizontal = math.sqrt((x-p.x)^2+(y-p.y)^2)
        if horizontal > (picking and 2.6 or target.radius) or ((picking or source[0] ~= 0) and math.abs(z-p.z)>3) then
            if not picking and now >= (rail.retry or 0) then
                local width = 1.25
                if getModelDimensions and getCarModel then
                    local left,_,_,right = getModelDimensions(getCarModel(car))
                    if left and right then width = math.max(0.75,(right-left)*0.5+0.25) end
                end
                local approach = directApproach(point(x,y,z-rail.clearance),p,rail.clearance,width,source[0]~=0)
                rail.retry = now+1000
                if approach then
                    route,routeIndex,rail.along,nextScan = approach,#approach-1,0,0
                    rail.time,rail.speed,plan = now,0,{}
                    return
                end
            end
            if not gap or gap>12 then checkGateAhead(car,now) end
            rail.finalPickup=false
            status = 'No clear approach'
            rail.speed = 0
            setCarForwardSpeed(car,0)
            writeControls(0,false,true,false)
            return
        end
        writeControls(0,false,true,false)
        setCarForwardSpeed(car,0)
        status = 'Target reached'
        if not taxi.enabled and source[0] ~= 1 then stop(status) end
        return
    end
    local dt = clamp((now-rail.time)/1000,0,0.1)
    rail.time = now
    if rail.align then
        status = 'Aligning'
        rail.align = not alignForDeparture(car,dt)
        if not rail.align then rail.alignHeading=nil end
        return
    end
    -- Position updates can clear the physics velocity. Integrate route speed independently.
    local cruise = (target.boardMove or rail.shortPickupDetour) and 3 or ((rail.finalPickup or rail.seekingPickup) and 8 or cruiseKmh[0] / 3.6)
    if gap then cruise=math.min(cruise,math.sqrt(20*math.max(0,gap-2.5))) end
    local previousSpeed = rail.speed
    rail.speed = math.min(cruise, rail.speed + 12 * dt, plan.limit or math.huge)
    local remaining = math.min(rail.speed, (previousSpeed + rail.speed) * 0.5) * dt
    if now < nextScan and plan.blocked then remaining = math.min(remaining, math.max(0, (plan.clear or 0)-2)) end
    if gap then remaining=math.min(remaining,gap-2.5) end
    while routeIndex > 0 do
        local a,b = route[routeIndex+1],route[routeIndex]
        local length = nodeDistance(a,b)
        local step = math.min(remaining, math.max(0,length-rail.along))
        rail.along, remaining = rail.along+step, remaining-step
        local t = length > 0 and rail.along/length or 1
        x,y,z = a.x+(b.x-a.x)*t,a.y+(b.y-a.y)*t,a.z+(b.z-a.z)*t
        if length > 0.01 then
            setCarHeading(car, math.deg(math.atan2(a.x-b.x,b.y-a.y)) % 360)
        end
        if t < 0.999999 then break end
        routeIndex,rail.along,nextScan = routeIndex-1,0,0
        if routeIndex == rail.joinIndex and routeIndex > 0 then
            rail.align,rail.joinIndex,rail.speed = true,nil,0
            plan = {}
            break
        end
    end
    -- Query the deck around the interpolated road-node elevation, including on bridges.
    local surface = getGroundZFor3dCoord and getGroundZFor3dCoord(x,y,z+2.5)
    if surface and math.abs(surface-z)<=2.5 then z=surface end
    setCarCoordinatesNoOffset(car,x,y,z+rail.clearance)
    if rail.align then setCarForwardSpeed(car,0); return end
    if routeIndex == 0 then setCarForwardSpeed(car,0); return end
    if now >= nextScan then
        local entryEnd=departureTarget and departureTarget.position
            or (rail.joinIndex and routeIndex>rail.joinIndex and route[rail.joinIndex+1])
        plan = replan(car,target,rail.speed,math.sqrt((p.x-x)^2+(p.y-y)^2),route[routeIndex],entryEnd)
        nextScan = now + 70
        if plan.blocked and not plan.drop and plan.clear<=14 then
            rail.blockedSince=rail.blockedSince or now
            if not gap or gap>12 then soundHorn(now) end
            if now-rail.blockedSince>=(gap and gap<=12 and 350 or 1200) and now>=(rail.nextBypass or 0) then
                rail.nextBypass=now+1200
                local width=1.25
                if getModelDimensions and getCarModel then
                    local left,_,_,right=getModelDimensions(getCarModel(car))
                    if left and right then width=math.max(0.75,(right-left)/2+0.25) end
                end
                local detour
                if picking and gap and gap<=12 then
                    detour=pickupApproach(point(x,y,z-rail.clearance),p,rail.clearance,width,true,true)
                end
                if detour then
                    route,routeIndex=detour,#detour-1
                    rail.shortPickupDetour=true
                    rail.entryPending,rail.finalPickup,rail.align=false,true,true
                    rail.joinIndex,rail.alignHeading=nil,nil
                    rail.along,rail.speed,rail.time=0,0,now
                    rail.blockedSince=nil
                    plan,nextScan={},0
                    setCarForwardSpeed(car,0)
                    return
                end
                if (not gap or gap>12) and bypassObstacle(point(x,y,z),width) then
                    rail.blockedSince=nil
                    setCarForwardSpeed(car,0)
                    return
                end
            end
        else
            rail.blockedSince=nil
        end
    end
    local movingSpeed = math.min(rail.speed, plan.limit)
    rail.speed = movingSpeed
    setCarForwardSpeed(car,movingSpeed)
    local gas = plan.limit > 0 and speed <= plan.limit
    local nitro = boost[0] and plan.nitro and gas and now >= nextBoost
    if nitro then nextBoost = now + 2200 end
    writeControls(laneSteering(route,routeIndex,rail.along),gas,plan.limit == 0,nitro)
    status, plan.speed = plan.mode or 'Driving',movingSpeed
    drawPlan()
end

local statusText = {
    ['Manual control'] = 'Ручное управление',
    ['Dialog open'] = 'Ждём закрытия диалога', ['Game input paused'] = 'Пауза или открыт чат',
    Aligning = 'Разворот по направлению движения',
    ['No clear entry'] = 'Прямой выезд на дорогу перекрыт',
    ['No clear approach'] = 'Прямой подъезд к метке перекрыт или ещё не загружен',
    Off = 'Выключен', Starting = 'Запуск', Driving = 'Движение к цели',
    Blocked = 'Жду освобождения маршрута',
    ['Road edge'] = 'Край дороги или перепад высоты',
    ['Water ahead'] = 'Вода впереди',
    Stopped = 'Остановка', Disconnected = 'Нет соединения',
    ['Waiting for passenger']='Ожидаем посадку, тормоз удерживается',
    ['Turning around'] = 'Разворот', ['Target reached'] = 'Цель достигнута',
    ['Waiting for target'] = 'Ожидание метки', ['Waiting for spawn'] = 'Ожидание входа в игру',
    ['Sit in the driver seat'] = 'Сядь за руль', ['Game mode restarted'] = 'Режим сервера перезапущен',
    Airborne = 'В воздухе, газ отпущен', Landing = 'Жду устойчивого приземления',
    ['No road data'] = 'Нет дорожных данных GTA',
    ['No road route'] = 'Дорожный маршрут не найден',
}

if imgui.OnInitialize then
    imgui.OnInitialize(function()
        local io = imgui.GetIO()
        local path = getFolderPath(0x14) .. '\\segoeui.ttf'
        if not doesFileExist(path) then path = getFolderPath(0x14) .. '\\arial.ttf' end
        if doesFileExist(path) then
            io.FontDefault = io.Fonts:AddFontFromFileTTF(path, 16, nil, io.Fonts:GetGlyphRangesCyrillic())
        end
        local style = imgui.GetStyle()
        style.WindowPadding = imgui.ImVec2(16, 13)
        style.ItemSpacing = imgui.ImVec2(8, 7)
        style.WindowRounding = 9
        style.FrameRounding = 5
    end)
end

local function accent(text, warning)
    if imgui.TextColored and imgui.ImVec4 then
        local color = warning and imgui.ImVec4(1, 0.58, 0.37, 1) or imgui.ImVec4(1.00, 0.80, 0.22, 1)
        imgui.TextColored(color, text)
    else
        imgui.Text(text)
    end
end

function pilot.drawSettings(save)
    imgui.Checkbox('Дорога и траектория',showLines)
    imgui.Checkbox('Лучевые датчики',showRays)
    pilot.narrowRaysOption=pilot.narrowRaysOption or imgui.new.bool(true)
    pilot.narrowRaysOption[0]=pilot.poleCollision
    if imgui.Checkbox('Дополнительные лучи в узких местах',pilot.narrowRaysOption) then
        pilot.poleCollision=pilot.narrowRaysOption[0]
        save()
    end
    accent('Управление')
    imgui.Checkbox('Использовать установленное нитро', boost)
    imgui.SliderInt('Цель, км/ч', cruiseKmh, 350, 400)
    imgui.Text('Места ударов сохраняются')
    pilot.impactCheckbox=pilot.impactCheckbox or imgui.new.bool(pilot.saveImpacts)
    pilot.impactCheckbox[0]=pilot.saveImpacts
    if imgui.Checkbox('Записывать места ударов',pilot.impactCheckbox) then
        pilot.saveImpacts=pilot.impactCheckbox[0]
    end
    if imgui.CollapsingHeader('Последние удары###TXMImpacts') then
        local count=#pilot.impacts
        if count==0 then imgui.TextUnformatted('Записей пока нет') end
        for i=count,math.max(1,count-19),-1 do
            local hit=pilot.impacts[i]
            imgui.Text(('Удар %d - X %.1f  Y %.1f  Z %.1f'):format(i,hit.x,hit.y,hit.z))
        end
    end
    imgui.Separator()
end

function pilot.statusLabel()
    if taxi.phase=='pickup' and not taxi.target then return 'Ждём обновления метки подачи' end
    return statusText[status] or status
end

function pilot.drawDebug()
    accent(statusText[status] or status)
    if route then imgui.Text(('Осталось участков маршрута: %d'):format(routeIndex or 0)) end
    imgui.Checkbox('Дорога и траектория', showLines)
    imgui.SameLine()
    imgui.Checkbox('Лучевые датчики', showRays)
    if plan.target then
        imgui.Text(('%s · %.0f м до цели'):format(plan.target, plan.distance or 0))
        imgui.Text(('%.0f км/ч · прямо свободно %.1f м'):format((plan.speed or 0) * 3.6, plan.front or 0))
        imgui.Text(('По траектории %.1f м · угол %.0f°'):format(plan.clear or 0, math.deg(plan.angle or 0)))
        if plan.turnDistance then
            imgui.Text(('Поворот %.0f° через %.0f м'):format(math.deg(plan.turnAngle), plan.turnDistance))
        end
        if plan.boundary then
            imgui.Text(('Границы от оси · слева %.1f м · справа %.1f м'):format(plan.boundary.left, plan.boundary.right))
        end
    end

end

function pilot.preferences()
    return { cruiseKmh=cruiseKmh[0], boost=boost[0], source=source[0], iconId=iconId[0],
        showLines=showLines[0], showRays=showRays[0], saveImpacts=pilot.saveImpacts, poleCollision=pilot.poleCollision, passThroughPoles=pilot.passThroughPoles or false,
        hidePeople=pilot.hidePeople or false, hideVehicles=pilot.hideVehicles or false }
end
function pilot.restore(m, boolean)
    local function integer(value, fallback, low, high)
        return math.max(low, math.min(high, math.floor(tonumber(value) or fallback)))
    end
    cruiseKmh[0] = integer(m.cruiseKmh, 400, 350, 400)
    source[0] = integer(m.source, 0, 0, 2)
    iconId[0] = integer(m.iconId, 0, 0, 255)
    boost[0] = boolean(m.boost, false)
    showLines[0] = boolean(m.showLines, true)
    showRays[0] = boolean(m.showRays, false)
    pilot.saveImpacts=boolean(m.saveImpacts,true)
    pilot.poleCollision=boolean(m.poleCollision,true)
    pilot.passThroughPoles=boolean(m.passThroughPoles,false)
    pilot.hidePeople=boolean(m.hidePeople,false)
    pilot.hideVehicles=boolean(m.hideVehicles,false)
end

function pilot.halt() stop('Off') end
function pilot.resumeDestination()
    if checkpoint and not isPickupPoint(checkpoint) then return 'checkpoint',checkpoint end
    if race and not isPickupPoint(race) then return 'race',race end
    if source[0]==2 and icons[iconId[0]] and not isPickupPoint(icons[iconId[0]]) then return 'icon'..iconId[0],icons[iconId[0]] end
    local ok,key,target=pcall(function()
        local api=require('SA-MP API')
        if not api.GetIsAvailable() then return end
        if api.Version~='0_3_7-R1' and api.Version~='0_3_DL-R1' then return end
        local game=api.Get().pMisc
        if game==nil then return end
        local function current(pos)
            return {position=point(pos[0],pos[1],pos[2]),radius=4,label='Метка высадки'}
        end
        if game.bCheckpointsEnabled==1 then
            local target=current(game.fCheckpointPos)
            if not isPickupPoint(target) then return 'checkpoint',target end
        end
        if game.bRaceCheckpointsEnabled==1 then
            local target=current(game.fRaceCheckpointPos)
            if not isPickupPoint(target) then return 'race',target end
        end
    end)
    if ok and not isPickupPoint(target) then return key,target end
end

function pilot.ready()
    return isSampAvailable() and sampIsLocalPlayerSpawned() and isCharInAnyCar(PLAYER_PED)
        and getDriverOfCar(storeCarCharIsInNoSave(PLAYER_PED)) == PLAYER_PED
end

function pilot.updateCarProtection(disable)
    if not setCarProofs then return end
    local car
    if pilot.carProtection and not disable and pilot.ready() then
        car=storeCarCharIsInNoSave(PLAYER_PED)
    end
    if car==pilot.protectedCar then
        if car then setCarProofs(car,true,true,true,true,true) end
        return
    end
    local previous=pilot.protectedCar
    pilot.protectedCar=nil
    if previous and doesVehicleExist and doesVehicleExist(previous) then
        setCarProofs(previous,false,false,false,false,false)
    end
    if car then
        setCarProofs(car,true,true,true,true,true)
        pilot.protectedCar=car
    end
end
pilot.passThroughModels={
    [1214]=true, [1215]=true, [1223]=true, [1226]=true, [1231]=true, [1232]=true, [1290]=true,
    [1294]=true, [1297]=true, [1298]=true, [1306]=true, [1307]=true, [1308]=true, [1319]=true,
    [3244]=true, [3447]=true, [3459]=true, [3460]=true, [3463]=true, [3472]=true, [3853]=true,
    [3854]=true, [3875]=true, [11811]=true, [12487]=true, [14836]=true, [16062]=true, [16101]=true,
    [16448]=true, [18435]=true, [18436]=true, [18437]=true, [18438]=true, [18439]=true, [19121]=true,
    [19122]=true, [19123]=true, [19124]=true, [19125]=true, [19126]=true, [19127]=true, [22502]=true,
    [23179]=true, [23478]=true, [23479]=true, [23480]=true, [24244]=true
}
pilot.polesWithoutCollision={}
function pilot.updatePoleCollision(disable)
    if not getAllObjects or not getObjectModel or not doesObjectExist
        or not getObjectCoordinates or not setObjectCollision then return end
    local eligible=not disable and pilot.passThroughPoles and pilot.ready()
    local now=eligible and getGameTimer() or 0
    local tracked=pilot.polesWithoutCollision
    if eligible and now<(pilot.nextPoleUpdate or 0) then return end
    pilot.nextPoleUpdate=eligible and now+100 or 0
    local x,y,z
    if eligible then x,y,z=getCarCoordinates(storeCarCharIsInNoSave(PLAYER_PED)) end
    local nearby={}
    if eligible then
        for _,object in ipairs(getAllObjects()) do
            if doesObjectExist(object) then
                local model=getObjectModel(object)
                if pilot.passThroughModels[model] then
                    local ok,ox,oy,oz=getObjectCoordinates(object)
                    if ok and (x-ox)^2+(y-oy)^2+(z-oz)^2<=65^2 then
                        nearby[object]=model
                        if tracked[object]~=model then
                            setObjectCollision(object,false)
                            tracked[object]=model
                        end
                    end
                end
            end
        end
    end
    for object,model in pairs(tracked) do
        if nearby[object]~=model then
            if doesObjectExist(object) and getObjectModel(object)==model then
                setObjectCollision(object,true)
            end
            tracked[object]=nil
        end
    end
end

pilot.hiddenPeople={}
pilot.hiddenVehicles={}
function pilot.rememberVisibleCar()
    if not doesCharExist(PLAYER_PED) or not isCharInAnyCar(PLAYER_PED) then return end
    local car=storeCarCharIsInNoSave(PLAYER_PED)
    if car==pilot.visibleCar then return end
    pilot.visibleCar,pilot.visibleCarId=car,nil
    if sampGetVehicleIdByCarHandle then
        local ok,id=sampGetVehicleIdByCarHandle(car)
        if ok then pilot.visibleCarId=id end
    end
    pilot.nextRenderingUpdate=0
end

function pilot.updateRendering(restore)
    local hidePeople=not restore and pilot.hidePeople
    local hideVehicles=not restore and pilot.hideVehicles
    local visibleCar=pilot.visibleCar
    if not restore then
        pilot.rememberVisibleCar()
        visibleCar=pilot.visibleCar
        if pilot.visibleCarId and sampGetCarHandleBySampVehicleId then
            local ok,handle=sampGetCarHandleBySampVehicleId(pilot.visibleCarId)
            if ok then visibleCar=handle end
        end
    end
    local function update(hidden, enabled, except, all, exists, visible, collision)
        if not exists or not visible then return end
        for handle in pairs(hidden) do
            if not exists(handle) then
                hidden[handle]=nil
            elseif not enabled or handle==except then
                visible(handle,true)
                if collision then collision(handle,true) end
                hidden[handle]=nil
            end
        end
        if not enabled or not all then return end
        for _,handle in ipairs(all()) do
            if handle~=except and not hidden[handle] and exists(handle) then
                visible(handle,false)
                if collision then collision(handle,false) end
                hidden[handle]=true
            end
        end
    end
    update(pilot.hiddenPeople,hidePeople,PLAYER_PED,getAllChars,doesCharExist,setCharVisible,setCharCollision)
    update(pilot.hiddenVehicles,hideVehicles,visibleCar,getAllVehicles,doesVehicleExist,setCarVisible,setCarCollision)
end

function pilot.init()
    loadRoad()
    loadCollisions(getGameDirectory())
    loadBoundaries(getGameDirectory())
end
function pilot.manualControl(now)
    if not taxi.enabled then return false end
    if isKeyDown and (isKeyDown(0x57) or isKeyDown(0x41) or isKeyDown(0x53) or isKeyDown(0x44)
        or isKeyDown(0x26) or isKeyDown(0x25) or isKeyDown(0x28) or isKeyDown(0x27) or isKeyDown(0x20)) then
        if not taxi.manualUntil then
            stop('Manual control')
            taxi.boardWaitAt,taxi.boardMove=nil,nil
            taxi.roadEntry=nil
            taxi.departure=taxi.departure and {} or nil
        end
        taxi.manualUntil=now+3000
    end
    if not taxi.manualUntil then return false end
    if now<taxi.manualUntil then
        status='Manual control'
        return true
    end
    taxi.manualUntil=nil
    return false
end

function pilot.waitForBoarding(now,car)
    if taxi.boardMove then
        drive(now,taxi.boardMove)
        if status~='Target reached' and now<taxi.boardMove.deadline then return end
        taxi.boardMove=nil
        taxi.boardWaitAt=now
        pilot.halt()
    end
    taxi.boardWaitAt=taxi.boardWaitAt or now
    if now-taxi.boardWaitAt>=2000 then
        taxi.boardWaitAt=now
        local x,y,z=getCarCoordinates(car)
        local gx,gy=getOffsetFromCarInWorldCoords(car,0,5,0)
        local ground=getGroundZFor3dCoord and getGroundZFor3dCoord(x,y,z+1)
        if ground then
            local clearance=clamp(z-ground,0.3,1.6)
            local path=directApproach(point(x,y,ground),point(gx,gy,ground),clearance,1.3,false)
            if path then
                taxi.boardMove={position=path[1],radius=1,label='Подъезд к пассажиру',
                    approach=path,boardMove=true,deadline=now+8000}
                pilot.halt()
                return
            end
        end
    end
    holdForPassenger(car,'Waiting for passenger')
end

function pilot.tick()
    if hornUntil>0 and getGameTimer()>=hornUntil then endHorn() end
    if not pilot.ready() then
        if taxi.enabled then taxi.enabled=false; clearJob() elseif active then pilot.halt() end
        return
    end
    if taxi.enabled and taxi.phase=='accepted' and taxi.waitingForPickupMarker and getGameTimer()>=taxi.waitingForPickupMarker then
        taxi.waitingForPickupMarker=getGameTimer()+1000
        local key,target=pilot.resumeDestination()
        if target then jobMarker(key,target) end
    end
    if taxi.enabled and ((taxi.phase=='accepted' and not taxi.waitingForPickupMarker and getGameTimer()>taxi.untilTime)
        or (taxi.phase=='pickup' and taxi.markerLostAt and getGameTimer()-taxi.markerLostAt>15000)) then
        clearJob()
    end
    local inputPaused=isGamePaused() or sampIsDialogActive() or sampIsChatInputActive()
    if not inputPaused and pilot.manualControl(getGameTimer()) then return end
    if not inputPaused and taxi.enabled and taxi.phase=='boarding' and not taxi.manualUntil then
        pilot.waitForBoarding(getGameTimer(),storeCarCharIsInNoSave(PLAYER_PED))
        return
    end
    if inputPaused then
        if taxi.enabled and taxi.departure then taxi.departure={} end
        release()
        status = sampIsDialogActive() and 'Dialog open' or 'Game input paused'
        return
    end
    if taxi.enabled then
        if taxi.phase=='pickup' and not taxi.target and taxi.markerLostAt and taxi.pickup then
            local car=storeCarCharIsInNoSave(PLAYER_PED)
            local x,y,z=getCarCoordinates(car)
            local p=taxi.pickup.position
            if (x-p.x)^2+(y-p.y)^2<=25^2 and math.abs(z-p.z)<=3 then
                taxi.phase='boarding'
                taxi.boardWaitAt=taxi.markerLostAt
                pilot.waitForBoarding(getGameTimer(),car)
                return
            end
        end
        if taxi.phase=='ride' and taxi.recoverAt then
            if not taxi.target and getGameTimer()>=taxi.recoverAt then
                taxi.key,taxi.target=pilot.resumeDestination()
                taxi.recoverAt=getGameTimer()+1000
            end
            if taxi.target then taxi.recoverAt=nil end
        end
        if taxi.phase=='ride' and not taxi.target then
            if active then pilot.halt() end
            holdForPassenger(storeCarCharIsInNoSave(PLAYER_PED),'Waiting for target')
            return
        end
        if taxi.departure and road then
            local exit=prepareDeparture(getGameTimer())
            if exit then
                active=true
                drive(getGameTimer(),exit)
                local entry=taxi.departure
                if status=='Target reached' then
                    print(('[Taxi] Reached road, marker: %s'):format(taxi.target and taxi.target.label or 'waiting'))
                    taxi.roadEntry=entry.segment
                    taxi.departure=nil
                    pilot.halt()
                elseif plan.limit==0 and rail and not rail.align then
                    entry.blockedAt=entry.blockedAt or getGameTimer()
                    if getGameTimer()-entry.blockedAt>=2200 then
                        print('[Taxi] Entry blocked while driving, checking next entrance')
                        entry.target,entry.blockedAt=nil,nil
                        pilot.halt()
                    end
                else
                    entry.blockedAt=nil
                end
                return
            elseif taxi.departure then
                checkGateAhead(storeCarCharIsInNoSave(PLAYER_PED),getGameTimer())
                status='No clear entry'
                return
            end
        end
        if (taxi.phase=='pickup' or taxi.phase=='ride') and taxi.target then
            active=true
            drive(getGameTimer())
            taxi.atDropoff=taxi.phase=='ride' and status=='Target reached'
            if status=='Target reached' and taxi.phase=='pickup' then
                taxi.phase='boarding'
                taxi.boardWaitAt=getGameTimer()
                holdForPassenger(storeCarCharIsInNoSave(PLAYER_PED),'Waiting for passenger')
                print(('[Taxi] Holding at pickup: %.1f m'):format(taxi.pickupGap or 0))
            end
        else
            if active then pilot.halt() end
        end
    end
end
end

-- TXM - Bot 1.0
-- Помощник таксиста для Arizona RP (PC, MoonLoader).
--
--   * Ловля заказов: берёт ближайший по расстоянию до клиента, без спама запросами (чтобы не кикало).
--   * Табло на экране: сумма таксометра x множитель оплаты = сколько реально накатано.
--   * Статистика за сегодня: поездки, сумма, темп в млн/час (moonloader\TaxTariff_log.csv).
--   * Меню на mimgui: /txm
--
-- Нужны: MoonLoader, SAMP.Lua (samp.events), mimgui и game.keys.
--
-- Команды:
--   /txm    меню
--   /txmo   включить или остановить таксобота
--
-- Как это работает: таксометр Arizona - это события event.customizedCounter.*, оплата приходит как
-- event.player.addMoney и сообщение "[Такси] Клиент оплатил". Оплата = сумма таксометра x множитель;
-- множитель постоянен внутри сессии, поэтому берётся из прошлой поездки (для первой можно задать в меню).
-- Автопилот ведёт машину по маршруту заказа. Настройки: moonloader\config\TXM.ini.

-- Taxi order module
script_author('Chapse')

script_description('Помощник таксиста Arizona RP: ловля заказов, табло с суммой поездки, статистика')

local SCRIPT_VERSION = '1.0'
local telegramLabel = '@TXM_BT'

local okEv,  sampev = pcall(require, 'samp.events')
local okGui, imgui  = pcall(require, 'mimgui')
local okMem, memory = pcall(require, 'memory')
local okIni, inicfg = pcall(require, 'inicfg')

local CFG = {
    -- ловля заказов
    collectMs    = 100,    -- после первого заказа из списка ждём столько мс, пока придут остальные
    minInterval  = 800,    -- минимум мс между двумя pickOrderWorker (не опускать ниже 500 - кикает)
    maxPicks     = 5,      -- страховка от флуда: не больше стольких отправок...
    pickWindowMs = 10000,  -- ...за такое время
    skipIfActive = true,   -- в списке есть заказ с active ~= 0 (заказ уже взят): ничего не берём
    maxDist      = 2500,   -- не берём заказы дальше стольки метров (0 = без ограничения)
    autoDialog   = true,   -- подтверждать диалог после своего пика
    dialogMs     = 2000,   -- ...но только в течение этого времени
    dumpLen      = 1500,
    -- тариф
    tariffSampleMs = 300,  -- как часто мерить координаты во время поездки
    maxJump        = 200,  -- скачок координат больше стольки метров за один замер = телепорт, не считаем
    minTripDist    = 30,   -- прирост налички засчитываем как оплату, только если проехали хотя бы столько
    payWaitMs      = 1500, -- ждём второй сигнал оплаты (чат/наличка) столько мс
    moneyPollMs    = 200,  -- как часто читать наличку
    tariffLogFile  = 'TaxTariff_log.csv',
    levelsLogFile  = 'TaxTariff_levels.csv',  -- уровень таксиста -> тариф за км
    eventsLogFile  = 'TaxOrd_events.txt',     -- сырые события такси/работы (чтобы найти формат)
    eventLogLimit  = 25,   -- сколько раз писать в лог события с одним и тем же именем
    eventLen       = 600,  -- сколько символов события писать в лог
    evMaxNames     = 40,   -- максимум разных имён событий в логе
    -- табло на экране (всё это настраивается в меню, вкладка "Табло")
    tariffKm  = 0,         -- цена за км
    overlay   = false,     -- показывать табло на экране
    ovX       = -1,        -- позиция табло (-1 = выбрать автоматически)
    ovY       = -1,
    autoBoard = true,      -- считать от посадки пассажира: дорога до клиента в счёт не идёт
    -- запись событий игры во время поездок (чтобы найти данные таксометра)
    tripCapture      = false,  -- писать события игры во время поездок в TaxOrd_trip_events.txt (отладка)
    debugEvents      = false,  -- писать события такси/работы в TaxOrd_events.txt (отладка)
    tripCaptureLimit = 6,      -- сколько поездок за запуск игры записывать
    tripCaptureFile  = 'TaxOrd_trip_events.txt',
    tripEvMax        = 60,     -- максимум разных имён событий за одну поездку
    -- таксометр: поле "Сумма за поездку" скрипт находит сам (сохраняется в ini)
    meterFreshMs     = 15000,  -- показание таксометра считается свежим столько мс
    meterKeysMax     = 400,    -- максимум отслеживаемых числовых полей за поездку
}

-- ===== состояние =====
local active     = false
local dumpMode   = nil   -- nil | 'filter' | 'all'
local pending    = nil   -- { fireAt, hasNew, hasActive, hasFar, orders = { [id] = { dist, sig } } }
local known      = {}    -- подписи заказов из последнего полного списка
local cur        = nil   -- подписи заказов списка, который приходит прямо сейчас
local tried      = {}    -- подписи заказов, которые мы уже пытались взять
local lastPickAt = -1e9
local pickLog    = {}
local confirmation, enterReleaseAt
local lastPick   = nil   -- { id, dist, time } - для меню

local tariffOn    = true
local trip        = nil  -- { at, lastAt, x, y, z, dist } - текущая поездка
local pendingPay  = nil  -- { t0, paid, comm, cash } - оплата, которую ещё дособираем
local lastBonus   = nil  -- последний увиденный бонус таксиста, проц
local bonusChange = nil  -- { from, to, at }
local tariffStats = {}   -- [бонус] = { trips, dist, net }
local recentTrips = {}
local moneyRead, moneySrc, moneyNow, lastMoneyPoll = nil, nil, nil, 0
local recentMsgs  = {}
local diag        = { chat = 0, bonus = 0, pay = 0, cash = 0, lastCash = nil, err = nil }
local driver      = nil  -- { level, exp, expMax, tariff, at } - из окна "Начало работы"
local levelHist   = {}   -- [уровень] = { tariff, time, bonus }
local evStats, evCount = {}, 0   -- [имя события] = { n } - какие события такси/работы приходили
local lastTrip    = nil  -- последняя завершённая поездка (для табло)
local lastSample  = 0
local tripHist    = {}   -- последние поездки с известной дистанцией: { dist, net, bonus }
local dayTrips = {} -- indexed by the day the passenger boarded
local tripEv, tripEvCount, capturedTrips = {}, 0, 0   -- события игры за текущую поездку
local meterTrack, meterKeys, meterSeen, meterCand = {}, 0, {}, {}   -- поиск поля таксометра
-- Таксометр Arizona (по дампу): сумма за поездку приходит строкой раз в секунду в
-- event.customizedCounter.initializeCounter, поэтому поле известно заранее. Поиск по оплате - запасной путь.
local DEFAULT_METER = { event = 'event.customizedCounter.initializeCounter', path = '.1' }
local meterField = { event = DEFAULT_METER.event, path = DEFAULT_METER.path }
local meterNow, meterAt, meterPeak = nil, 0, 0   -- текущее и максимальное за поездку значение суммы
local meterVisible, counterType = false, nil     -- таксометр на экране? тип счётчика ("taxi")
local cefMoney = false                           -- наличка приходит событиями event.player.updateMoney / addMoney
pilot.telegram={flags='ISCK', nextUpdate=0}
local onCashIncrease, markRideStart, markRideEnd -- определяются ниже, но нужны обработчикам CEF выше по файлу

-- ===== утилиты =====
local function nowMs() return os.clock() * 1000 end

local function AFKMessage(text)
    sampAddChatMessage('[TXM] ' .. tostring(text), 0xFFD43B)
end

function pilot.resourcePath(name)
    return getWorkingDirectory() .. '/resource/' .. name
end

function pilot.installResources()
    local root=getWorkingDirectory()
    local folder=root .. '/resource'
    if not doesDirectoryExist(folder) then createDirectory(folder) end
    local config=io.open(root .. '/config/TXM-Resources-GitHub.txt','r')
    local base
    if config then
        base=config:read('*l')
        config:close()
        if not base or not base:match('^https://raw%.githubusercontent%.com/[%w%._/%-]+/$') then base=nil end
    end
    base=base or 'https://raw.githubusercontent.com/anyka0910-coder/txm-resources/main/'
    local sources={
        ['TXM-background.png']=base..'TXM-background.png',
        ['TXM-taxi.png']=base..'TXM-taxi.png',
    }
    for name,url in pairs(sources) do
        local destination=pilot.resourcePath(name)
        if not doesFileExist(destination) then
            local old=io.open(root..'/'..name,'rb')
            if old then
                local data=old:read('*a')
                old:close()
                local file=io.open(destination,'wb')
                if file then file:write(data); file:close() end
            elseif url then
                local pending=destination..'.download'
                downloadUrlToFile(url,pending,function(_,status)
                    if status~=6 then return end -- STATUS_ENDDOWNLOADDATA
                    local file=io.open(pending,'rb')
                    if not file then return end
                    local signature=file:read(8)
                    file:close()
                    if signature=='\137PNG\r\n\26\n' then os.rename(pending,destination) end
                    os.remove(pending)
                end)
            end
        end
    end
end

local function fmtInt(n)                                  -- 1245106 -> "1 245 106"
    n = math.floor((tonumber(n) or 0) + 0.5)
    local s = tostring(n)
    local neg = s:sub(1, 1) == '-'
    if neg then s = s:sub(2) end
    s = s:reverse():gsub('(%d%d%d)', '%1 '):reverse()
    s = s:gsub('^ ', '')
    return (neg and '-' or '') .. s
end

local function fmtMln(n)                                  -- 3613694 -> "3.61 млн"
    local m = (tonumber(n) or 0) / 1e6
    return string.format(m >= 10 and '%.1f млн' or '%.2f млн', m)
end

local function durStr(sec)                                -- 252 -> "4:12"
    if not sec then return '?' end
    return string.format('%d:%02d', math.floor(sec / 60), math.floor(sec % 60))
end

local function parseTime(str)                             -- "2026-10-03 12:00:00" -> секунды с 1970
    local y, mo, d, h, mi, sc = tostring(str):match('^(%d+)-(%d+)-(%d+) (%d+):(%d+):(%d+)')
    if not y then return nil end
    return os.time({ year = tonumber(y), month = tonumber(mo), day = tonumber(d),
        hour = tonumber(h), min = tonumber(mi), sec = tonumber(sc) })
end

-- текст из игры приходит в CP1251, а наши шаблоны в UTF-8
local function cp1251ToUtf8(s)
    return (s:gsub('[\128-\255]', function(c)
        local b = c:byte()
        local cp
        if b >= 0xC0 then cp = 0x0410 + (b - 0xC0)        -- А..я
        elseif b == 0xA8 then cp = 0x0401                 -- Ё
        elseif b == 0xB8 then cp = 0x0451                 -- ё
        else return '?' end                               -- значки шрифта Arizona и прочее
        return string.char(0xC0 + math.floor(cp / 64), 0x80 + cp % 64)
    end))
end

local function sendcef(str)
    local bs = raknetNewBitStream()
    raknetBitStreamWriteInt8(bs, 220)
    raknetBitStreamWriteInt8(bs, 18)
    raknetBitStreamWriteInt16(bs, #str)
    raknetBitStreamWriteString(bs, str)
    raknetBitStreamWriteInt32(bs, 0)
    raknetSendBitStream(bs)
    raknetDeleteBitStream(bs)
end

local function appendLine(fileName, line)
    local f = io.open(getWorkingDirectory() .. '\\' .. fileName, 'a')
    if f then
        f:write(os.date('%H:%M:%S '), line, '\n')
        f:close()
    end
end

local function dump(line) appendLine('TaxOrd_dump.txt', line) end

local function csvAppend(fileName, header, row)      -- шапка пишется один раз, при создании файла
    local path = getWorkingDirectory() .. '\\' .. fileName
    local exists = false
    local fr = io.open(path, 'r')
    if fr then exists = true; fr:close() end
    local f = io.open(path, 'a')
    if not f then return end
    if not exists then f:write(header, '\n') end
    f:write(row, '\n')
    f:close()
end

local function parseMoney(str)                        -- "1.245.106" -> 1245106 (точки - разделители тысяч)
    return tonumber((str:gsub('%.', '')))
end

-- ===== настройки (moonloader\config\TXM.ini) =====
local INI_FILE = 'TXM.ini'
local ini = nil

local function toBool(v, default)
    if v == nil then return default end
    if type(v) == 'string' then return v == 'true' end
    return v and true or false
end

local options = {
    {'Заказы', 'collectMs', 'Сбор предложений, мс', 1},
    {'Заказы', 'maxPicks', 'Лимит запросов за период', 1},
    {'Заказы', 'pickWindowMs', 'Период подсчёта запросов, мс', 1},
    {'Заказы', 'dialogMs', 'Ожидание подтверждения, мс', 1},
    {'Поездка', 'tariffKm', 'Базовый тариф за км', 0},
    {'Поездка', 'tariffSampleMs', 'Интервал замера пути, мс', 1},
    {'Поездка', 'maxJump', 'Порог скачка координат, м', 1},
    {'Поездка', 'minTripDist', 'Минимальный путь до оплаты, м', 0},
    {'Поездка', 'payWaitMs', 'Ожидание оплаты, мс', 1},
    {'Поездка', 'moneyPollMs', 'Интервал проверки наличных, мс', 1},
    {'Поездка', 'meterFreshMs', 'Срок актуальности показания, мс', 1},
    {'Журнал', 'dumpLen', 'Длина записи дампа, байт', 1},
    {'Журнал', 'eventLogLimit', 'Записей на тип события', 1},
    {'Журнал', 'eventLen', 'Длина записи события, байт', 1},
    {'Журнал', 'evMaxNames', 'Типов событий в журнале', 1},
    {'Журнал', 'tripCaptureLimit', 'Записываемых поездок', 1},
    {'Журнал', 'tripEvMax', 'Типов событий за поездку', 1},
    {'Журнал', 'meterKeysMax', 'Полей для поиска таксометра', 1},
}

local function iniLoad()
    if not okIni then return end
    local ok, res = pcall(inicfg.load, { main = {
        maxDist = CFG.maxDist, minInterval = CFG.minInterval, skipIfActive = CFG.skipIfActive,
        autoDialog = CFG.autoDialog, tariff = tariffOn,
        tariffKm = CFG.tariffKm, overlay = CFG.overlay, ovLocked = false, ovX = CFG.ovX, ovY = CFG.ovY,
        autoBoard = CFG.autoBoard, carProtection = false,
    }, pilot = pilot.preferences() }, INI_FILE)
    if not ok or type(res) ~= 'table' or type(res.main) ~= 'table' then return end
    pilot.restore(res.pilot or {}, toBool)
    ini = res
    local m = res.main
    for _, opt in ipairs(options) do
        local key = opt[2]
        CFG[key] = math.max(opt[4], math.floor(tonumber(m[key]) or CFG[key]))
    end
    CFG.tripCapture = toBool(m.tripCapture, CFG.tripCapture)
    CFG.debugEvents = toBool(m.debugEvents, CFG.debugEvents)
    CFG.maxDist      = tonumber(m.maxDist) or CFG.maxDist
    CFG.minInterval  = math.max(500, tonumber(m.minInterval) or CFG.minInterval)
    CFG.skipIfActive = toBool(m.skipIfActive, CFG.skipIfActive)
    CFG.autoDialog   = toBool(m.autoDialog, CFG.autoDialog)
    tariffOn         = toBool(m.tariff, tariffOn)
    lastBonus        = tonumber(m.lastChatBonus) or lastBonus
    CFG.overlay      = toBool(m.overlay, CFG.overlay)
    CFG.ovLocked     = toBool(m.ovLocked,false)
    pilot.carProtection = toBool(m.carProtection,false)
    CFG.ovX          = tonumber(m.ovX) or CFG.ovX
    CFG.ovY          = tonumber(m.ovY) or CFG.ovY
    CFG.autoBoard    = toBool(m.autoBoard, CFG.autoBoard)
end

local function iniSave()
    if not okIni or not ini then return end
    ini.pilot = pilot.preferences()
    local m = ini.main
    m.maxDist, m.minInterval = CFG.maxDist, CFG.minInterval
    m.skipIfActive, m.autoDialog = CFG.skipIfActive, CFG.autoDialog
    m.tariff = tariffOn
    m.tariffKm, m.overlay, m.lastChatBonus = CFG.tariffKm, CFG.overlay, lastBonus
    m.ovLocked=CFG.ovLocked or false
    m.carProtection=pilot.carProtection or false
    m.ovX, m.ovY, m.autoBoard = CFG.ovX, CFG.ovY, CFG.autoBoard
    for _, opt in ipairs(options) do m[opt[2]] = CFG[opt[2]] end
    m.tripCapture, m.debugEvents = CFG.tripCapture, CFG.debugEvents
    pcall(inicfg.save, ini, INI_FILE)
end

-- ===== чтение входящего CEF-пакета (220 / тип 17) =====
local function readCef(bs)
    raknetBitStreamIgnoreBits(bs, 8)                  -- id пакета
    local kind = raknetBitStreamReadInt8(bs)
    if kind ~= 17 then return nil, kind end
    raknetBitStreamIgnoreBits(bs, 32)
    local len = raknetBitStreamReadInt16(bs)
    local enc = raknetBitStreamReadInt8(bs)
    if enc ~= 0 then
        return raknetBitStreamDecodeString(bs, len + enc)
    end
    return raknetBitStreamReadString(bs, len)
end

-- ===== разбор событий со списком заказов =====
local function extractPayload(str)
    return str:match('`(.*)`') or str:match(",%s*'(.*)'%s*%)")
end

local function looksRelevant(str)                     -- только для дампа
    local low = str:lower()
    return low:find('order', 1, true) or low:find('taxi', 1, true) or low:find('driver', 1, true)
end

-- ===== уровень таксиста и тариф за км (окно "Начало работы") =====
-- Точный формат события пока неизвестен, поэтому пробуем два варианта: JSON с полями
-- (tariff / level / exp ...) и готовый текст "Ваш тариф за км: $16282 ... Ваш уровень: 22 ... Ваш опыт: 21/88".
local function stripTags(s)
    return (s:gsub('<[^>]*>', ''):gsub('{%x%x%x%x%x%x}', ''))
end

-- собирает все числа из JSON вместе с путём к ним; "21/88" разбивает на два числа
local function flatten(node, path, out, depth)
    if depth > 6 then return end
    local t = type(node)
    if t == 'table' then
        for k, v in pairs(node) do
            flatten(v, path .. '.' .. tostring(k):lower(), out, depth + 1)
        end
    elseif t == 'number' then
        out[#out + 1] = { key = path, val = node }
    elseif t == 'string' then
        local a, b = node:match('^%s*(%d+)%s*/%s*(%d+)%s*$')
        if a then
            out[#out + 1] = { key = path .. '#cur', val = tonumber(a) }
            out[#out + 1] = { key = path .. '#max', val = tonumber(b) }
        else
            local n = node:match('^%s*%$?%s*(%d+)%s*$')
            if n then out[#out + 1] = { key = path, val = tonumber(n) } end
        end
    end
end

local function pickKey(list, words, exclude)
    for _, w in ipairs(words) do
        for _, it in ipairs(list) do
            if it.key:find(w, 1, true) then
                local bad = false
                for _, x in ipairs(exclude or {}) do
                    if it.key:find(x, 1, true) then bad = true end
                end
                if not bad then return it.val end
            end
        end
    end
end

local function pickExp(list)
    local cur, max
    for _, it in ipairs(list) do
        local k = it.key
        if k:find('exp', 1, true) then
            if k:find('max', 1, true) or k:find('need', 1, true) or k:find('next', 1, true)
                or k:find('total', 1, true) then
                max = max or it.val
            else
                cur = cur or it.val
            end
        end
    end
    return cur, max
end

local function infoFromJson(payload, strong)
    local ok, data = pcall(decodeJson, payload)
    if not ok or type(data) ~= 'table' then return nil end
    local list = {}
    flatten(data, '', list, 0)
    local exp, expMax = pickExp(list)
    -- "price"/"cost" верим только в событиях с taxi/driver в названии, иначе схватим чужую работу
    local words = strong and { 'tariff', 'tarif', 'priceperkm', 'pricekm', 'kmprice', 'price', 'cost' }
        or { 'tariff', 'tarif' }
    return {
        tariff = pickKey(list, words),
        level  = pickKey(list, { 'level', 'lvl' }, { 'exp' }),
        exp = exp, expMax = expMax,
    }
end

local function infoFromText(u)
    u = stripTags(u)
    local tar = u:match('тариф за км:[^%d]*([%d%.]+)')
    local lvl = u:match('уровень:[^%d]*(%d+)')
    local e1, e2 = u:match('опыт:[^%d]*(%d+)%s*/%s*(%d+)')
    if not (tar and lvl) then return nil end
    return { tariff = parseMoney(tar), level = tonumber(lvl), exp = tonumber(e1), expMax = tonumber(e2) }
end

local function parseDriverInfo(payload, strong)
    local u = cp1251ToUtf8(payload)
    local lp = u:lower()
    if not (lp:find('level', 1, true) or lp:find('lvl', 1, true) or u:find('уровень', 1, true)) then return nil end
    if not strong and not (lp:find('tarif', 1, true) or u:find('тариф', 1, true)) then return nil end
    local info = infoFromJson(payload, strong)
    if not (info and info.tariff and info.level) then info = infoFromText(u) end
    if info and info.tariff and info.level and info.tariff >= 100 and info.level >= 1 and info.level <= 500 then
        return info
    end
end

local function onDriverInfo(info)
    local prev = driver
    info.at = os.date('%H:%M:%S')
    driver = info
    if prev and prev.level and info.level > prev.level then
        AFKMessage(('taxi level up: %d -> %d, tariff/km %d'):format(prev.level, info.level, info.tariff), 0x00FFFF)
    end
    local h = levelHist[info.level]
    if not h or h.tariff ~= info.tariff then           -- пишем только новый уровень или сменившийся тариф
        levelHist[info.level] = { tariff = info.tariff, time = os.date('%Y-%m-%d %H:%M:%S'), bonus = lastBonus }
        csvAppend(CFG.levelsLogFile, 'time,level,exp,exp_max,tariff_km,bonus', table.concat({
            os.date('%Y-%m-%d %H:%M:%S'), info.level, info.exp or '', info.expMax or '', info.tariff, lastBonus or '',
        }, ','))
    end
end

local function loadLevels()
    local f = io.open(getWorkingDirectory() .. '\\' .. CFG.levelsLogFile, 'r')
    if not f then return end
    for line in f:lines() do
        local c = {}
        for v in (line .. ','):gmatch('([^,]*),') do c[#c + 1] = v end
        local lvl, tar = tonumber(c[2]), tonumber(c[5])
        if lvl and tar then
            levelHist[lvl] = { tariff = tar, time = c[1], bonus = tonumber(c[6]) }
            if not driver or lvl >= driver.level then
                driver = { level = lvl, tariff = tar, exp = tonumber(c[3]), expMax = tonumber(c[4]), at = 'saved' }
            end
        end
    end
    f:close()
end

local EVENT_WORDS = { 'driver', 'taxi', 'work', 'job', 'tarif', 'meter' }

local function isTaxiEvent(low, str)
    for _, w in ipairs(EVENT_WORDS) do
        if low:find(w, 1, true) then return true end
    end
    local head = str:sub(1, 600):lower()
    return head:find('tarif', 1, true) ~= nil or head:find('taxi', 1, true) ~= nil
end

-- любое событие такси/работы, кроме списка заказов: пишем в лог и пробуем вытащить уровень и тариф
local function onDriverEvent(name, low, str)
    if not CFG.debugEvents then return end            -- по умолчанию лишних файлов не пишем
    if not isTaxiEvent(low, str) then return end
    local e = evStats[name]
    if not e then
        if evCount >= CFG.evMaxNames then return end
        e = { n = 0 }
        evStats[name] = e
        evCount = evCount + 1
    end
    e.n = e.n + 1
    local payload = extractPayload(str) or ''
    if e.n <= CFG.eventLogLimit then
        appendLine(CFG.eventsLogFile, name .. ' ' .. cp1251ToUtf8(payload:sub(1, CFG.eventLen)))
    end
    local strong = low:find('driver', 1, true) or low:find('taxi', 1, true)
        or low:find('tarif', 1, true) or low:find('meter', 1, true)
    local info = parseDriverInfo(payload, strong)
    if info then onDriverInfo(info) end
end

-- ===== запись всех событий игры за поездку: по ним ищем данные таксометра =====
local function resetCapture()
    tripEv, tripEvCount, meterTrack, meterKeys, meterPeak = {}, 0, {}, 0, 0
end

local function captureTripEvent(name, str)
    if not CFG.tripCapture or capturedTrips >= CFG.tripCaptureLimit then return end
    local e = tripEv[name]
    if not e then
        if tripEvCount >= CFG.tripEvMax then return end
        e = { n = 0, first = str:sub(1, 320) }
        tripEv[name] = e
        tripEvCount = tripEvCount + 1
    end
    e.n = e.n + 1
    if e.n > 1 then e.last = str:sub(1, 320) end       -- первое и последнее значение видно, как оно менялось
end

local function writeTripCapture(rec)
    if not next(tripEv) then return end
    capturedTrips = capturedTrips + 1
    local f = io.open(getWorkingDirectory() .. '\\' .. CFG.tripCaptureFile, 'a')
    if f then
        f:write(('=== %s dist=%s paid=%s net=%s bonus=%s tariff=%s ===\n'):format(rec.time,
            rec.dist and string.format('%.0f', rec.dist) or '?', tostring(rec.paid), tostring(rec.net),
            tostring(rec.bonus), tostring(rec.tariff)))
        local names = {}
        for n in pairs(tripEv) do names[#names + 1] = n end
        table.sort(names)
        for _, n in ipairs(names) do
            local e = tripEv[n]
            f:write(n, ' x', e.n, '\n  first: ', cp1251ToUtf8(e.first or ''), '\n')
            if e.last then f:write('  last:  ', cp1251ToUtf8(e.last), '\n') end
        end
        -- числовые поля из событий: у поля "Сумма за поездку" net/max будет примерно равно бонусу
        local keys = {}
        for k, m in pairs(meterTrack) do
            if m.max > 0 and m.n >= 2 then keys[#keys + 1] = k end
        end
        table.sort(keys, function(x, y) return meterTrack[x].n > meterTrack[y].n end)
        f:write('numeric fields (min..max, updates, net/max):\n')
        for i = 1, math.min(#keys, 80) do
            local m = meterTrack[keys[i]]
            f:write(('  %s %s  %s..%s  n=%d  x%.3f\n'):format(m.ev, cp1251ToUtf8(m.path), tostring(m.min),
                tostring(m.max), m.n, (rec.net or 0) / m.max))
        end
        f:close()
    end
    resetCapture()
end

-- ===== таксометр: числа из событий игры =====
-- "578 320", "2.972.583", "$578320", "Сумма: 578 320 $", "5.2" -> числа; "05:44" -> 5 и 44
local function numTokens(str)
    local out, pos = {}, 1
    while #out < 4 do
        local a1, b1 = str:find('%d+', pos)
        if not a1 then break end
        local e, digits = b1, str:sub(a1, b1)
        while true do                                  -- тысячные группы: " 320", ".320", ",320"
            local g1, g2 = str:find('^[ %.,]%d%d%d', e + 1)
            if g1 and not str:find('^%d', g2 + 1) then
                digits = digits .. str:sub(g1 + 1, g2)
                e = g2
            else
                break
            end
        end
        local val = tonumber(digits)
        local d1, d2 = str:find('^[%.,]%d+', e + 1)    -- дробная часть "5.2"
        if d1 and not digits:find('^0%d') then
            val = val + tonumber('0.' .. str:sub(d1 + 1, d2))
            e = d2
        end
        out[#out + 1] = val
        pos = e + 1
    end
    return out
end

-- все числа события вместе с путём к ним (путь одинаков от события к событию)
local function flattenNums(node, path, out, depth)
    if depth > 6 or #out > 400 then return end
    local t = type(node)
    if t == 'table' then
        for k, v in pairs(node) do
            flattenNums(v, path .. '.' .. tostring(k):lower(), out, depth + 1)
        end
    elseif t == 'number' then
        out[#out + 1] = { key = path, val = node }
    elseif t == 'string' and #node <= 160 then
        local toks = numTokens(node)
        if #toks == 1 then
            out[#out + 1] = { key = path, val = toks[1] }
        else
            for i, v in ipairs(toks) do out[#out + 1] = { key = path .. '#' .. i, val = v } end
        end
    end
end

-- пока поле таксометра не найдено: запоминаем минимум и максимум каждого числа каждого события за поездку
local function trackMeterEvent(name, str)
    local t = nowMs()
    if t - (meterSeen[name] or -1e9) < 250 then return end      -- одно и то же событие чаще 4 раз/с не разбираем
    meterSeen[name] = t
    local payload = extractPayload(str)
    if not payload or #payload > 2500 then return end
    local ok, data = pcall(decodeJson, payload)
    if not ok or type(data) ~= 'table' then return end
    local list = {}
    flattenNums(data, '', list, 0)
    for _, it in ipairs(list) do
        local key = name .. '|' .. it.key
        local m = meterTrack[key]
        if not m and meterKeys < CFG.meterKeysMax then
            m = { ev = name, path = it.key, max = it.val, min = it.val, n = 0 }
            meterTrack[key] = m
            meterKeys = meterKeys + 1
        end
        if m then
            m.n = m.n + 1
            if it.val > m.max then m.max = it.val end
            if it.val < m.min then m.min = it.val end
        end
    end
end

-- поле найдено: читаем текущую сумму таксометра из каждого такого события
local function readMeter(str)
    -- стандартное поле: другие работы тоже используют customizedCounter, поэтому нужен тип "taxi"
    if meterField.event == DEFAULT_METER.event and counterType ~= 'taxi' then return end
    local payload = extractPayload(str)
    if not payload or #payload > 4000 then return end
    local ok, data = pcall(decodeJson, payload)
    if not ok or type(data) ~= 'table' then return end
    local list = {}
    flattenNums(data, '', list, 0)
    for _, it in ipairs(list) do
        if it.key == meterField.path then
            meterNow, meterAt = it.val, nowMs()
            if it.val > meterPeak then meterPeak = it.val end
            return
        end
    end
end

-- ===== события Arizona про деньги и таксометр (по дампу) =====
local function firstNumber(str)
    local payload = extractPayload(str)
    return payload and tonumber(payload:match('%-?%d+')) or nil
end

-- event.player.addMoney [3613694] - получили деньги; event.player.updateMoney [328027412] - наличка стала такой
local function onMoneyEvent(str, isAdd)
    local v = firstNumber(str)
    if not v then return end
    if isAdd then
        if v > 0 then onCashIncrease(v) end
    else
        cefMoney, moneyNow, moneySrc = true, v, 'cef'
    end
end

-- event.arizonahud.updateCustomizedCounterVisibility [true/false] - счётчик показан/скрыт.
-- Сразу после true приходит event.customizedCounter.initializeType ["taxi"] (так таксометр отличаем от других работ).
local function onCounterVisibility(str)
    local v = (extractPayload(str) or ''):match('%[%s*(%a+)')
    if v == 'true' then
        meterVisible, counterType = true, nil
    elseif v == 'false' then
        meterVisible = false
        if counterType == 'taxi' then markRideEnd() end
    end
end

local function onCounterType(str)
    counterType = (extractPayload(str) or ''):match('"([%w_]+)"')
    if counterType == 'taxi' then
        markRideStart()
    end
end

-- initializeClearOrders: старый список стал прошлым, начинается новый
local function onClear()
    if cur then known = cur end
    for sig in pairs(tried) do
        if not known[sig] then tried[sig] = nil end   -- заказа больше нет в списке
    end
    cur = {}
    if pending then pending.orders = {} end           -- пул будет пересобран, а флаг hasNew остаётся
end

-- initializeOrders: один заказ (или несколько) нового списка
local function orderDistance(value)
    if type(value) == 'number' then return value >= 0 and value or nil end
    if type(value) ~= 'string' then return nil end
    local n, unit = value:gsub('{%x+}', ''):gsub('%s+', ''):gsub(',', '.'):match('^(%d+%.?%d*)(.*)$')
    n = tonumber(n)
    if not n then return nil end
    if unit == '' or unit == 'm' or unit == 'м' or cp1251ToUtf8(unit) == 'м' then return n end
    if unit == 'km' or unit == 'км' or cp1251ToUtf8(unit) == 'км' then return n*1000 end
end

local function onOrders(list)
    while type(list)=='table' and not list.id and (list.orders or
        (type(list[1])=='table' and not list[1].id and #list==1)) do
        list = list.orders or list[1]
    end
    if type(list) ~= 'table' then return end
    if taxi.enabled and taxi.phase~='search' and taxi.phase~='checkout' and
        not (taxi.phase=='ride' and taxi.atDropoff) then return end
    if list.id then list = { list } end
    if taxi.enabled and not taxi.listSeen then print("[Taxi] Received order list: " .. #list) end
    taxi.listSeen = true
    local t = nowMs()
    for _, o in ipairs(list) do
        local id = type(o)=='table' and tonumber(o.id)
        local dist = id and orderDistance(o.distance)
        if id and dist then
            local sig = id .. ':' .. tostring(o.name)
            cur = cur or {}
            cur[sig] = true
            if not pending then
                pending = { fireAt = t + CFG.collectMs, hasNew = false, hasActive = false, hasFar = false, orders = {} }
            end
            local a = o.active
            if a == true or (tonumber(a) or 0) ~= 0 then
                pending.hasActive = true              -- заказ уже активен, его не берём
            elseif CFG.maxDist and CFG.maxDist > 0 and dist > CFG.maxDist then
                if not known[sig] then                -- новый, но слишком далеко - не берём
                    pending.hasFar = true
                    if dumpMode then dump('  skip (too far): id=' .. id .. ' dist=' .. dist) end
                end
            else
                pending.orders[id] = { dist = dist, sig = sig }
                if not known[sig] then pending.hasNew = true end
            end
        end
    end
end

local function containsPrompt(text, phrase)
    local function matches(value)
        return value:gsub('{%x+}', ''):gsub('<[^>]*>', ''):gsub('%s+', ' '):find(phrase, 1, true) ~= nil
    end
    return matches(text) or matches(cp1251ToUtf8(text))
end

do
    local cursor,nextScan=0,0
    local function hornPrompt(s)
        return type(s)=='string' and containsPrompt(s,'Посигнальте') and containsPrompt(s,'транспорте')
    end
    function pilot.checkHornPrompt()
        if not taxi.enabled or taxi.manualUntil or not pilot.ready() then return end
        local now=getGameTimer()
        if now<nextScan or isGamePaused() or sampIsDialogActive() or sampIsChatInputActive() then return end
        nextScan=now+35
        local cx,cy,cz=getCharCoordinates(PLAYER_PED)
        local first=cursor
        cursor=(cursor+128)%2304
        for id=first,first+127 do
            if id<2048 and sampIs3dTextDefined and sampIs3dTextDefined(id) then
                local s,_,x,y,z,range=sampGet3dTextInfoById(id)
                if x and (cx-x)^2+(cy-y)^2+(cz-z)^2<=math.min(16,range or 16)^2 and hornPrompt(s) then
                    pilot.soundHorn(now)
                    return
                end
            end
            if sampTextdrawIsExists and sampTextdrawIsExists(id) and hornPrompt(sampTextdrawGetString(id)) then
                pilot.soundHorn(now)
                return
            end
        end
    end
end

function pilot.resumePickupCard()
    if taxi.phase~='search' and taxi.phase~='accepted' then return end
    pending,confirmation=nil,nil
    taxi.phase='accepted'
    taxi.departure=taxi.departure or {}
    taxi.waitingForPickupMarker=getGameTimer()+1000
    local key,target=pilot.resumeDestination()
    if target then jobMarker(key,target) end
end

local function waitingForConfirmation()
    return active and CFG.autoDialog and confirmation and getGameTimer() <= confirmation.deadline
        and (not taxi.enabled or taxi.phase == 'accepted' or taxi.phase == 'pickup')
end

if okEv then
    local manualDialog
    function sampev.onShowDialog(id, style, title, firstButton, secondButton, body)
        manualDialog=nil
        local waiting=waitingForConfirmation()
        if waiting then confirmation.nativeId, confirmation.cefAt = nil, nil end
        local first = firstButton or ''
        local prompt = containsPrompt(body or '', 'принять этот вызов')
        local caption = containsPrompt(title or '', 'Подтверждение') or containsPrompt(title or '', 'ПОДТВЕРЖДЕНИЕ')
        local taxiDetails = containsPrompt(body or '', 'Класс авто') or containsPrompt(body or '', 'Пункт назначения')
        if prompt or (caption and taxiDetails and
            (containsPrompt(first, 'Принять') or containsPrompt(first, 'ПРИНЯТЬ'))) then
            if waiting then
                confirmation.nativeId = id
                return false
            end
            manualDialog=id
        end
    end
    function sampev.onSendDialogResponse(id,button)
        if manualDialog and id==manualDialog then
            manualDialog=nil
            if button==1 then
                taxi.cardSeen=getGameTimer()
                if taxi.enabled then pilot.resumePickupCard() end
            end
        end
        if confirmation and confirmation.nativeId == id then confirmation = nil end
    end
end

local function onCef(str)
    if dumpMode == 'all' or (dumpMode and looksRelevant(str)) then
        dump(cp1251ToUtf8(str:sub(1, CFG.dumpLen)))      -- в UTF-8, чтобы русский текст читался в файле
    end

    local name = str:match("executeEvent%(%s*['\"]([^'\"]+)['\"]")
    if not name then return end
    local low = name:lower()
    local card=containsPrompt(str,'Ваш заказ') and containsPrompt(str,'Я на месте')
        and containsPrompt(str,'Отказаться')
    if card or low:find('arizonadriver',1,true) then
        local personal=low:match('%.%w*myorder$') or low:match('%.%w*currentorder$')
            or low:match('%.%w*activeorder$')
        if personal then
            local ok,data=pcall(decodeJson,extractPayload(str) or '')
            if ok and type(data)=='table' then
                local order=data[1] or data
                if type(order)=='table' then order=order.currentOrder or order.activeOrder or order.order or order end
                card=card or (type(order)=='table' and (tonumber(order.id)~=nil or type(order.name)=='string'))
                if not card then
                    taxi.cardSeen=nil
                    if taxi.waitingForPickupMarker then clearJob() end
                end
            end
        end
        if card then
            taxi.cardSeen=getGameTimer()
            if taxi.enabled then pilot.resumePickupCard() end
            return
        end
    end
    if not active and not dumpMode and not tariffOn then return end
    if waitingForConfirmation() then
        if containsPrompt(str, 'принять этот вызов') then
            confirmation.cefAt = confirmation.cefAt or (getGameTimer() + 120)
            confirmation.cefEvent = name
        elseif name == confirmation.cefEvent or (low:find('dialog', 1, true) and (low:find('hide',1,true) or low:find('close',1,true))) then
            confirmation.cefAt = nil
        end
    end

    local isOrderList = low:find('initializeorders', 1, true) or low:find('initializeclearorders', 1, true)
    if (trip or pendingPay) and not isOrderList then
        captureTripEvent(name, str)
        if not meterField then trackMeterEvent(name, str) end
    end
    if meterField and name == meterField.event then readMeter(str) end

    if low:find('initializeclearorders', 1, true) then
        if active then onClear() end
    elseif low:find('initializeorders', 1, true) then
        if not active then return end
        local payload = extractPayload(str)
        if not payload then return end
        local ok, data = pcall(decodeJson, payload)
        if ok and type(data) == 'table' then
            onOrders(data)
        end
    elseif tariffOn and low == 'event.player.addmoney' then
        onMoneyEvent(str, true)
    elseif tariffOn and low == 'event.player.updatemoney' then
        onMoneyEvent(str, false)
    elseif tariffOn and low == 'event.arizonahud.updatecustomizedcountervisibility' then
        onCounterVisibility(str)
    elseif tariffOn and low == 'event.customizedcounter.initializetype' then
        onCounterType(str)
    elseif tariffOn then
        onDriverEvent(name, low, str)
    end
end

function onReceivePacket(id, bs)
    if id ~= 220 then return end
    local original = raknetBitStreamGetReadOffset(bs)
    raknetBitStreamSetReadOffset(bs, 0)
    local ok, str, kind = pcall(readCef, bs)
    raknetBitStreamSetReadOffset(bs, original)               -- вернуть пакет игре нетронутым
    if not ok then return end
    if str then
        local ok2, err = pcall(onCef, str)
        if not ok2 and dumpMode then dump('  ERROR: ' .. tostring(err)) end
    elseif dumpMode == 'all' then
        dump('220 subtype ' .. tostring(kind))
    end
end

-- ===== наличка (вирты) =====
-- Пробуем по очереди несколько способов прочитать деньги игрока, берём первый, что вернул число.
local function initMoney()
    local cands = {
        { 'storeScore',     function() return storeScore(PLAYER_HANDLE) end },
        { 'getPlayerMoney', function() return getPlayerMoney(PLAYER_HANDLE) end },
        { 'memory',         function() return memory.getint32(0xB7CE50, false) end },
    }
    for _, c in ipairs(cands) do
        local ok, v = pcall(c[2])
        if ok and type(v) == 'number' then
            moneyRead, moneySrc = c[2], c[1]
            return
        end
    end
end

-- ===== учёт тарифа =====
local function csvPath() return getWorkingDirectory() .. '\\' .. CFG.tariffLogFile end

-- то, что вводится в меню, важнее того, что скрипт сам увидел в игре
local function effTariff()
    if (CFG.tariffKm or 0) > 0 then return CFG.tariffKm end
    return driver and driver.tariff or nil
end

local function effBonus()
    return lastBonus
end

local function fareFor(distM)                          -- тариф x км x (1 + бонус)
    local t = effTariff()
    if not t or not distM then return nil end
    return t * (distM / 1000) * (1 + (effBonus() or 0) / 100)
end

-- Реальная ставка за метр по последним оплатам (медиана 5 последних поездок), пересчитанная на текущий бонус.
-- Не зависит от того, по какой формуле платит сервер: важно только, что оплата растёт вместе с дистанцией.
local function calibratedRate()
    local vals = {}
    for i = #tripHist, 1, -1 do
        local h = tripHist[i]
        if h.dist and h.dist > 0 then vals[#vals + 1] = h.net / (h.dist * (1 + (h.bonus or 0) / 100)) end
        if #vals >= 5 then break end
    end
    if #vals == 0 then return nil end
    table.sort(vals)
    local b = effBonus()
    if b == nil then                                   -- бонус пока неизвестен: берём тот, что был в прошлых поездках
        local last = tripHist[#tripHist]
        b = last and last.bonus or 0
    end
    return vals[math.floor((#vals + 1) / 2)] * (1 + b / 100), #vals
end

local function liveFare(distM)                         -- по оплатам, а пока их нет - по формуле тарифа
    local rate = calibratedRate()
    if rate then return rate * distM, true end
    return fareFor(distM), false
end

-- Множитель "оплата / сумма на таксометре". По дампу он постоянен внутри сессии (5.47, 5.51, 6.68 ...), но
-- Берём множитель из последней подтверждённой оплаты, а до неё используем бонус из чата.
local function meterK()
    for i = #tripHist, 1, -1 do
        local h = tripHist[i]
        if h.meter and h.meter > 0 then return h.net / h.meter, 'по прошлой поездке' end
    end
    local b = effBonus()
    if b then return 1 + b / 100, 'по бонусу' end
    return nil
end

-- таксометр сейчас на экране и свежие данные идут
local function meterLive()
    return meterField and (meterField.event ~= DEFAULT_METER.event or (counterType == 'taxi' and meterVisible))
        and meterNow ~= nil and (nowMs() - meterAt) < CFG.meterFreshMs
end

-- Сколько накатано: сумма таксометра x множитель. final=true: берём максимум суммы за поездку
-- (таксометр мог уже погаснуть). Нет данных таксометра - nil, ничего не придумываем.
local function currentFare(final)
    if not meterField then return nil end
    local k = meterK()
    local v = final and meterPeak or (meterLive() and meterNow or nil)
    if k and v and v > 0 then return v * k, 'по таксометру' end
    return nil
end

-- После поездки ищем в числах из событий такое, что max x (1 + бонус) совпадает с реальной оплатой.
-- Запасной путь, если множитель другой: поле, у которого оплата/max повторяется от поездки к поездке.
local function learnMeter(rec)
    if meterField or not rec.net or rec.net <= 0 then return end
    local b = rec.bonus
    local best
    local function consider(m, ratio, via)
        local hint = m.ev:lower()
        local score = (via == 'bonus' and 10 or 0)
            + ((hint:find('taxi', 1, true) or hint:find('meter', 1, true) or hint:find('driver', 1, true)) and 2 or 0)
            + math.min(m.n, 20) / 20
        if not best or score > best.score then best = { m = m, ratio = ratio, score = score } end
    end
    for key, m in pairs(meterTrack) do
        if m.max > m.min and m.n >= 2 then
            local ratio = rec.net / m.max
            if b and math.abs(ratio / (1 + b / 100) - 1) <= 0.03 then
                consider(m, ratio, 'bonus')
            elseif math.abs(ratio - 1) <= 0.01 then
                consider(m, ratio, 'same')
            end
            if m.n >= 3 then
                local prev = meterCand[key]
                if prev and ratio >= 1 and math.abs(ratio / prev - 1) <= 0.03 then consider(m, ratio, 'repeat') end
                meterCand[key] = ratio
            end
        end
    end
    if best then
        meterField = { event = best.m.ev, path = best.m.path }
        rec.meter = best.m.max
        AFKMessage(('taximeter field found: %s %s (x%.2f)'):format(best.m.ev, best.m.path, best.ratio), 0x00FF00)
        iniSave()
    else
        AFKMessage('taximeter: no field matches this payment yet (see TaxOrd_trip_events.txt)', 0xFF8800)
    end
end

-- есть ли пассажир в нашей машине: true / false, nil = не в машине или функции недоступны
local function passengerPresent()
    if not taxi.enabled and not CFG.autoBoard then return nil end
    local ok, res = pcall(function()
        if not isCharInAnyCar(PLAYER_PED) then return nil end
        local car = storeCarCharIsInNoSave(PLAYER_PED)
        local n = getMaximumNumberOfPassengers(car)
        for seat = 0, n - 1 do
            if not isCarPassengerSeatFree(car, seat) then return true end
        end
        return false
    end)
    if ok then return res end
    return nil
end

local function startTrip(manual)
    if not tariffOn and not manual then return end
    local ok, x, y, z = pcall(getCharCoordinates, PLAYER_PED)
    if not ok then return end
    trip = { at = nowMs(), x = x, y = y, z = z, dist = 0, rode = false, pass = false, absent = 0, ended = false }
    resetCapture()
end

-- таксометр показал "taxi": клиент сел, поездка началась (надёжнее, чем искать пассажира в машине)
function markRideStart()
    if taxi.enabled then
        boarded()
        if taxi.phase~='ride' then return end
        if trip and trip.byCef and not trip.ended then return end
    end
    if not tariffOn then return end
    if not trip then startTrip(true) end
    if not trip then return end
    local ok, x, y, z = pcall(getCharCoordinates, PLAYER_PED)
    trip.started=trip.started or os.time()
    trip.dist, trip.rode, trip.pass, trip.ended, trip.absent, trip.byCef = 0, true, true, false, 0, true
    if ok then trip.x, trip.y, trip.z = x, y, z end
    meterNow, meterPeak = nil, 0
end

function markRideEnd()
    if taxi.phase=='ride' then
        taxi.phase,taxi.target,taxi.untilTime='checkout',nil,getGameTimer()+3000
        pilot.halt()
    end
                                    -- таксометр погас: клиент довезён, ждём оплату
    -- сообщение о конце прошлой поездки может прийти уже после того, как мы взяли следующий заказ
    if trip and trip.rode then trip.ended = true end
end

-- вызывается из step() каждые ~10 мс, реально считает раз в tariffSampleMs.
-- Пока пассажир не сел, считаем от нашего пика; как только сел - дорога до клиента сбрасывается,
-- считаем только поездку с пассажиром. Если функции пассажира недоступны - остаётся счёт от пика.
local function sampleTrip()
    local t = nowMs()
    if t - lastSample < CFG.tariffSampleMs then return end
    lastSample = t
    if not tariffOn and not trip then return end
    local ok, x, y, z = pcall(getCharCoordinates, PLAYER_PED)
    if not ok then return end

    local pass = passengerPresent()
    if taxi.enabled and taxi.phase~='boarding' and taxi.phase~='ride' then
        pass=nil
    elseif pass==true and taxi.phase=='boarding' then
        boarded()
    end
    if trip and trip.byCef then pass = nil end         -- поездку ведёт таксометр, функции пассажира не нужны
    if pass == true and not trip and tariffOn then     -- сели без нашего пика (взяли заказ руками): поездка с посадки
        trip = { at = t, started=os.time(), x = x, y = y, z = z, dist = 0, rode = true, pass = true, absent = 0, ended = false }
        resetCapture()
        return
    end
    if not trip then return end

    if pass == true then
        trip.absent = 0
        trip.started=trip.started or os.time()
        if not trip.rode then                          -- первая посадка: дорога до клиента не в счёт
            trip.dist, trip.rode, trip.x, trip.y, trip.z = 0, true, x, y, z
        end
        trip.pass, trip.ended = true, false
    elseif pass == false then
        trip.absent = trip.absent + 1
        if trip.rode and trip.absent >= 3 then         -- 3 замера подряд без пассажира: поездка закончилась
            trip.pass, trip.ended = false, true
            if taxi.phase == 'ride' then markRideEnd() end
        end
    end

    local dx, dy, dz = x - trip.x, y - trip.y, z - trip.z
    local d = math.sqrt(dx * dx + dy * dy + dz * dz)
    if not trip.ended and d < CFG.maxJump then trip.dist = trip.dist + d end   -- скачок = телепорт, не считаем
    trip.x, trip.y, trip.z = x, y, z
end

local function addStat(rec)
    if rec.dist and rec.dist > 0 and rec.net and rec.net > 0 then
        local key = rec.bonus or -1
        local s = tariffStats[key] or { trips = 0, dist = 0, net = 0 }
        s.trips, s.dist, s.net = s.trips + 1, s.dist + rec.dist, s.net + rec.net
        tariffStats[key] = s
    end
    if rec.net and rec.net > 0 and ((rec.dist and rec.dist > 0) or (rec.meter and rec.meter > 0)) then
        tripHist[#tripHist + 1] = { dist = rec.dist, net = rec.net, bonus = rec.bonus, meter = rec.meter }
        if #tripHist > 10 then table.remove(tripHist, 1) end
    end
    if rec.net and rec.net>0 and (rec.started or rec.ts) then
        local day=os.date('%Y-%m-%d',rec.started or rec.ts)
        dayTrips[day]=dayTrips[day] or {}
        dayTrips[day][#dayTrips[day]+1]=rec
    end
end

function pilot.statsPath()
    return getWorkingDirectory() .. '/config/TXM-Statistics.js'
end

local function writeLog(rec)
    local file=io.open(pilot.statsPath(),'ab')
    if not file then return false end
    if file:seek('end')==0 then file:write('const TXM_TRIPS = [];\n') end
    local ok=file:write('TXM_TRIPS.push(',encodeJson(rec),');\n')
    local closed=file:close()
    return ok~=nil and closed~=nil
end

local function loadStats()
    local js=io.open(pilot.statsPath(),'rb')
    if js then
        for line in js:lines() do
            local object=line:match('^TXM_TRIPS%.push%((.+)%);%s*$')
            if object then
                local ok,rec=pcall(decodeJson,object)
                if ok and type(rec)=='table' and type(rec.net)=='number' and type(rec.ts)=='number' then
                    addStat(rec)
                end
            end
        end
        js:close()
        return
    end
    local f = io.open(csvPath(), 'r')
    if not f then
        local empty=io.open(pilot.statsPath(),'wb')
        if empty then empty:write('const TXM_TRIPS = [];\n'); empty:close() end
        return
    end
    for line in f:lines() do
        local cols = {}
        for v in (line .. ','):gmatch('([^,]*),') do cols[#cols + 1] = v end
        local dist, bonus = tonumber(cols[2]), tonumber(cols[3])
        local net = tonumber(cols[6])
        if #cols < 6 then                                 -- старый формат без колонки net
            local paid = tonumber(cols[4])
            if paid then net = paid - (tonumber(cols[5]) or 0) end
        end
        local meter = tonumber(cols[11])
        local ts=tonumber(cols[12]) or parseTime(cols[1])
        local confirmed=cols[8]=='chat' or cols[8]=='chat+cash' or (#cols<8 and tonumber(cols[4]))
        if net and net>0 and ts and confirmed then
            local rec={dist=dist,bonus=bonus,net=net,meter=meter,time=cols[1],ts=ts,dur=tonumber(cols[13])}
            writeLog(rec)
            addStat(rec)
        end
    end
    f:close()
    local js=io.open(pilot.statsPath(),'ab')
    if js then
        if js:seek('end')==0 then js:write('const TXM_TRIPS = [];\n') end
        js:close()
    end
end

local function resetStats()
    local path=pilot.statsPath()
    local f=io.open(path,'rb')
    if f then
        f:close()
        if not os.rename(path,path..'.'..os.date('%Y%m%d_%H%M%S')..'.bak') then return end
    end
    f=io.open(path,'wb')
    if f then f:write('const TXM_TRIPS = [];\n'); f:close() end
    tariffStats,recentTrips,tripHist,dayTrips={},{},{},{}
    AFKMessage('stats reset (old log renamed to .bak)', 0xFF8800)
end

-- собрали оплату (чат и/или наличка): пишем в лог и копим статистику
local function finalizePay()
    local p = pendingPay
    if not p or not p.paid then return end
    if taxi.phase=='checkout' then clearJob(); known,cur={},nil end
    pendingPay = nil
    local rec = {
        time = os.date('%Y-%m-%d %H:%M:%S'), dist = trip and trip.dist or nil, bonus = effBonus(),
        paid = p.paid, comm = p.comm, started=trip and trip.started or nil, ts = os.time(),
        dur = trip and (nowMs() - trip.at) / 1000 or nil,            -- от взятия заказа до оплаты
    }
    rec.net = p.paid - (p.comm or 0)
    rec.src = 'chat'
    rec.tariff = effTariff()
    rec.level = driver and driver.level or nil
    local shown = currentFare(true)                    -- то, что показывало табло в конце поездки
    if shown then rec.expected = shown end
    local wasKnown = meterField ~= nil
    learnMeter(rec)                                    -- ищем поле таксометра по реальной оплате
    if wasKnown and meterPeak > 0 then rec.meter = meterPeak end
    lastTrip = rec
    writeTripCapture(rec)
    meterPeak = 0
    trip = nil

    writeLog(rec)
    addStat(rec)
    recentTrips[#recentTrips + 1] = rec
    if #recentTrips > 8 then table.remove(recentTrips, 1) end
    AFKMessage(('trip: %s m, +%d, net %d (%s)'):format(
        rec.dist and string.format('%.0f', rec.dist) or '?', rec.bonus or 0, rec.net or 0, rec.src), 0x00FFFF)
end

local function onPaymentChat(paid, comm)
    if not paid or paid<=0 then return end
    if taxi.phase=='ride' or taxi.phase=='checkout' then clearJob(); known,cur={},nil end
    diag.pay = diag.pay + 1
    pendingPay = pendingPay or { t0 = nowMs() }
    pendingPay.paid, pendingPay.comm = paid, comm
end

function onCashIncrease(delta)
    diag.cash = diag.cash + 1
    diag.lastCash = { delta = delta, at = os.date('%H:%M:%S') }

end

local function pollMoney()
    if not tariffOn or not moneyRead or cefMoney then return end   -- наличка уже приходит событиями игры
    local t = nowMs()
    if t - lastMoneyPoll < CFG.moneyPollMs then return end
    lastMoneyPoll = t
    local ok, m = pcall(moneyRead)
    if not ok or type(m) ~= 'number' then return end
    if moneyNow and m > moneyNow then onCashIncrease(m - moneyNow) end
    moneyNow = m
end

local function tickPay()
    local p = pendingPay
    if not p then return end
    if (p.paid and p.cash) or nowMs() - p.t0 >= CFG.payWaitMs then finalizePay() end
end

local function setBonus(pct)
    diag.bonus = diag.bonus + 1
    if lastBonus and pct ~= lastBonus then
        bonusChange = { from = lastBonus, to = pct, at = os.date('%H:%M:%S') }
        AFKMessage(('taxi bonus changed: +%d -> +%d'):format(lastBonus, pct), 0x00FFFF)
    end
    lastBonus = pct
    iniSave()
end

local function pushMsg(text)
    local s = text:sub(1, 110):gsub('[\192-\255]$', '')   -- не рвём двухбайтовую букву
    recentMsgs[#recentMsgs + 1] = os.date('%H:%M:%S ') .. s
    if #recentMsgs > 10 then table.remove(recentMsgs, 1) end
end

-- сообщение из чата (уже в CP1251 как пришло от сервера)
local function handleChat(rawText)
    diag.chat = diag.chat + 1
    local text = rawText:find('Такси',1,true) or rawText:find('таксиста',1,true)
    text = text and rawText or cp1251ToUtf8(rawText)
    text = text:gsub('{%x%x%x%x%x%x%x%x}', ''):gsub('{%x%x%x%x%x%x}', '')   -- цветовые теги
    local pct = text:match('бонус Таксиста:%s*%+?(%d+)')
        or text:match('бонус таксиста:%s*%+?(%d+)')
    if pct then
        setBonus(tonumber(pct))
        return
    end
    if not tariffOn or not text:find('Такси',1,true) then return end
    pushMsg(text)

    local paid, comm = text:match('Клиент[^:]-оплатил:%s*[^%d]-([%d%.]+)%s*%(комиссия:%s*[^%d]-([%d%.]+)%)')
    if not paid then
        paid = text:match('Клиент оплатил:%s*[^%d]-([%d%.]+)')
        comm = '0'
    end
    if paid then onPaymentChat(parseMoney(paid), parseMoney(comm) or 0) end
end

if okEv then
    function sampev.onServerMessage(color, text)      -- возвращаем nil: сообщение показывается как обычно
        if text:lower():find('server closed the connection',1,true) then pilot.telegram.kicked=true end
        local ok, err = pcall(handleChat, text)
        if not ok then diag.err = tostring(err) end
    end
end

-- ===== выбор ближайшего заказа и отправка =====
local function tryPick(p)
    if taxi.enabled and (taxi.phase ~= 'search' or not pilot.ready()) then return end
    if not taxi.enabled and not p.hasNew then return end                   -- в списке нет ничего нового

    if not taxi.enabled and CFG.skipIfActive and p.hasActive then
        AFKMessage('skip: list has an active order', 0xFF8800)
        return
    end

    local t = nowMs()
    if t - lastPickAt < CFG.minInterval then          -- рано, отложим
        p.fireAt = lastPickAt + CFG.minInterval
        pending = p
        return
    end

    local recent = {}
    for _, ts in ipairs(pickLog) do
        if t - ts < CFG.pickWindowMs then recent[#recent + 1] = ts end
    end
    pickLog = recent
    if #pickLog >= CFG.maxPicks then
        AFKMessage('Limit reached, waiting', 0xFF8800)
        return
    end

    local best
    for id, o in pairs(p.orders) do
        local retry = tried[o.sig]
        if (not retry or (type(retry)=='number' and t>=retry)) and (not best or o.dist < best.dist or (o.dist == best.dist and id < best.id)) then
            best = { id = id, dist = o.dist, sig = o.sig }
        end
    end
    if not best then return end

    tried[best.sig] = taxi.enabled and (t+15000) or true
    lastPickAt = t
    pickLog[#pickLog + 1] = t
    if taxi.enabled then
        taxi.phase='accepted'
        taxi.untilTime=getGameTimer()+15000
        taxi.pickupGap=nil
        if not taxi.departure then taxi.departure={} end
    end
    confirmation = CFG.autoDialog and {
        deadline = taxi.enabled and taxi.untilTime or getGameTimer() + CFG.dialogMs
    } or nil
    if taxi.enabled then print(('[Taxi] Requested order #%d at %.0f m'):format(best.id,best.dist)) end
    sendcef('pickOrderWorker|' .. best.id)
    startTrip()
    lastPick = { id = best.id, dist = best.dist, time = os.date('%H:%M:%S') }
    AFKMessage(('pick #%d (%.0f m)'):format(best.id, best.dist), 0xFFFF00)
    if dumpMode then dump('>>> SENT pickOrderWorker|' .. best.id .. ' (' .. best.dist .. ' m)') end
end

local function releaseConfirmKey()
    if enterReleaseAt then
        setVirtualKeyDown(0x0D, false)
        enterReleaseAt = nil
    end
end

local function handleDialog()
    if enterReleaseAt and getGameTimer() >= enterReleaseAt then releaseConfirmKey() end
    if not waitingForConfirmation() then confirmation = nil; return end
    if confirmation.nativeId then
        local id = confirmation.nativeId
        confirmation = nil
        sampSendDialogResponse(id, 1, 0, '')
        print('[Taxi] Accepted taxi dialog #' .. id)
        return
    end
    if isGamePaused() or sampIsChatInputActive() then return end
    if isSampfuncsConsoleActive and isSampfuncsConsoleActive() then return end
    if sampIsDialogActive() then
        local id = sampGetCurrentDialogId()
        local matches = confirmation.nativeId == id
        if not matches and sampGetDialogText then
            matches = containsPrompt(sampGetDialogText() or '', 'принять этот вызов')
        end
        if matches then
            confirmation = nil
            sampCloseCurrentDialogWithButton(1)
        end
    elseif confirmation.cefAt and getGameTimer() >= confirmation.cefAt and isGameWindowForeground() then
        confirmation = nil
        setVirtualKeyDown(0x0D, true)
        enterReleaseAt = getGameTimer() + 60
    end
end

-- ===== переключатели (общие для команд и меню) =====
local function setActive(v)
    if not v and taxi.enabled then taxi.enabled=false; clearJob() end
    confirmation = nil
    releaseConfirmKey()
    active = v and true or false
    pending, cur, known, tried = nil, nil, {}, {}     -- при включении начинаем с чистого листа
    AFKMessage(active and 'ON' or 'OFF', active and 0x00FF00 or 0xFF0000)
end

local function setTariff(v)
    tariffOn = v and true or false
    trip, pendingPay, moneyNow = nil, nil, nil
    AFKMessage(tariffOn and 'tariff logging ON' or 'tariff logging OFF', tariffOn and 0x00FF00 or 0xFF0000)
end

local function setDump(mode)
    dumpMode = mode
    AFKMessage(mode and ('dump ON (' .. mode .. ') -> moonloader\\TaxOrd_dump.txt') or 'dump OFF',
        mode and 0x00FF00 or 0xFF0000)
end

-- ===== строки статистики (для чата и меню) =====
local function statKeys()
    local keys = {}
    for b in pairs(tariffStats) do keys[#keys + 1] = b end
    table.sort(keys)
    return keys
end

local function statLines(ascii)
    local out = {}
    for _, b in ipairs(statKeys()) do
        local s = tariffStats[b]
        local rate = s.dist > 0 and s.net / s.dist or 0
        if ascii then
            out[#out + 1] = string.format('%s: %d trips, %.0f m, %.0f/km',
                b >= 0 and ('+' .. b) or '?', s.trips, s.dist, rate * 1000)
        else
            local base = b >= 0 and (' (база ~' .. fmtInt(rate / (1 + b / 100) * 1000) .. ')') or ''
            out[#out + 1] = string.format('%s: %d поезд., %s м, %s за км%s',
                b >= 0 and ('+' .. b .. ' проц') or 'бонус неизвестен', s.trips, fmtInt(s.dist),
                fmtInt(rate * 1000), base)
        end
    end
    return out
end

local function tripLine(r)
    local s = string.format('%s  %s  %s мин', r.time:sub(12), fmtInt(r.net or 0), durStr(r.dur))
    if r.expected and r.expected > 0 and r.net then
        s = s .. string.format('  (к табло x%.2f)', r.net / r.expected)
    end
    return s
end

-- Итоги за сегодня. Темп считаем по рабочему времени: первая поездка идёт сколько длилась, дальше берём
-- промежутки между оплатами, но не больше 5 минут (дольше - значит, был перерыв).
local BREAK_S = 300
local function shiftSummary()
    local today = os.date('%Y-%m-%d')
    local list=dayTrips[today]
    if not list or #list==0 then return nil end
    local total, active = 0, 0
    for i, r in ipairs(list) do
        total = total + r.net
        if i == 1 then
            active = active + (r.dur or 0)
        else
            local gap = (r.ts or 0) - (list[i - 1].ts or 0)
            active = active + math.min(math.max(gap, 0), BREAK_S)
        end
    end
    local n = #list
    return { n = n, total = total, avg = total / n, activeMin = active / 60,
        perHour = active >= 60 and total * 3600 / active or nil }
end

-- ===== табло: строки для экрана и для предпросмотра в меню =====
local function ensureOvPos()
    if (CFG.ovX or -1) >= 0 and (CFG.ovY or -1) >= 0 then return end
    local sw, sh = getScreenResolution()
    CFG.ovX, CFG.ovY = math.max(0, sw - 360), math.floor(sh * 0.25)
end

function pilot.telegram.file(name)
    return getWorkingDirectory() .. '/config/TXM-Telegram-' .. name .. '.txt'
end
function pilot.telegram.read(name)
    local file=io.open(pilot.telegram.file(name),'rb')
    if not file then return '' end
    local value=file:read('*a')
    file:close()
    return value
end
function pilot.telegram.write(name,value,mode)
    local file=io.open(pilot.telegram.file(name),mode or 'wb')
    if not file then return false end
    local ok=file:write(value)
    file:close()
    return ok~=nil
end
function pilot.telegram.shell(target,args)
    local ffi=require('ffi')
    ffi.cdef[[intptr_t __stdcall ShellExecuteA(void*, const char*, const char*, const char*, const char*, int);]]
    return tonumber(ffi.load('shell32').ShellExecuteA(nil,'open',target,args,nil,1))>32
end
function pilot.telegram.init()
    local tg=pilot.telegram
    local ffi=require('ffi')
    ffi.cdef[[
        unsigned long __stdcall GetCurrentProcessId(void);
        long __stdcall BCryptGenRandom(void*, unsigned char*, unsigned long, unsigned long);
    ]]
    tg.pid=tostring(tonumber(ffi.load('kernel32').GetCurrentProcessId()))
    os.rename(tg.file('settings'),tg.file('lua-settings'))
    local previous=tg.read('lua-session')
    tg.crashed=previous~='' and previous~=tg.pid and previous~=tg.read('normal-exit')
    tg.write('lua-session',tg.pid)
    os.remove(tg.file('normal-exit'))
    tg.queue={}
    local effil=require('effil')
    tg.request=effil.thread(function(token,method,payload)
        local ffi=require('ffi')
        ffi.cdef[[
            void* __stdcall WinHttpOpen(const wchar_t*,unsigned long,const wchar_t*,const wchar_t*,unsigned long);
            int __stdcall WinHttpSetTimeouts(void*,int,int,int,int);
            void* __stdcall WinHttpConnect(void*,const wchar_t*,unsigned short,unsigned long);
            void* __stdcall WinHttpOpenRequest(void*,const wchar_t*,const wchar_t*,const wchar_t*,const wchar_t*,const wchar_t**,unsigned long);
            int __stdcall WinHttpSendRequest(void*,const wchar_t*,unsigned long,const void*,unsigned long,unsigned long,uintptr_t);
            int __stdcall WinHttpReceiveResponse(void*,void*);
            int __stdcall WinHttpReadData(void*,void*,unsigned long,unsigned long*);
            int __stdcall WinHttpCloseHandle(void*);
            int __stdcall WinHttpSetOption(void*,unsigned long,void*,unsigned long);
        ]]
        local http=ffi.load('winhttp')
        local function wide(value)
            local result=ffi.new('wchar_t[?]',#value+1)
            for i=1,#value do result[i-1]=value:byte(i) end
            return result
        end
        local session,connection,request
        local ok,result=pcall(function()
            session=http.WinHttpOpen(wide('TXM Telegram'),0,nil,nil,0)
            if session==nil then return end
            http.WinHttpSetTimeouts(session,5000,5000,5000,9000)
            connection=http.WinHttpConnect(session,wide('api.telegram.org'),443,0)
            if connection==nil then return end
            request=http.WinHttpOpenRequest(connection,wide('POST'),wide('/bot'..token..'/'..method),nil,nil,nil,0x800000)
            if request==nil then return end
            local noRedirect=ffi.new('unsigned long[1]',0)
            if http.WinHttpSetOption(request,88,noRedirect,4)==0 then return end
            local hdr='Content-Type: application/json; charset=utf-8'
            if http.WinHttpSendRequest(request,wide(hdr),#hdr,payload,#payload,#payload,0)==0
                or http.WinHttpReceiveResponse(request,nil)==0 then return end
            local block,size,pieces,total=ffi.new('char[8192]'),ffi.new('unsigned long[1]'),{},0
            repeat
                if http.WinHttpReadData(request,block,8192,size)==0 then return end
                total=total+tonumber(size[0])
                if total>1024*1024 then return end
                pieces[#pieces+1]=ffi.string(block,size[0])
            until size[0]==0
            return table.concat(pieces)
        end)
        if request~=nil then http.WinHttpCloseHandle(request) end
        if connection~=nil then http.WinHttpCloseHandle(connection) end
        if session~=nil then http.WinHttpCloseHandle(session) end
        if ok then return result end
    end)
    tg.setToken()
end

function pilot.telegram.setToken()
    local tg=pilot.telegram
    local token,flags=tg.read('lua-settings'):match('^(%d+:[%w_%-]+)\r?\n([^\r\n]*)')
    if not token then return end
    tg.flags=flags
    if tg.token==token then return end
    local ffi=require('ffi')
    local bytes=ffi.new('unsigned char[12]')
    if ffi.load('bcrypt').BCryptGenRandom(nil,bytes,12,2)~=0 then return end
    local pair={}
    for i=0,11 do pair[#pair+1]=('%02x'):format(bytes[i]) end
    tg.token,tg.pair=token,table.concat(pair)
    tg.owner,tg.identity,tg.offset,tg.queue=nil,nil,0,{}
    tg.retryAt=0
    tg.acceptAfter=os.time()
end

if okEv then
    sampev.onConnectionClosed=function() pilot.telegram.kicked=true end
    sampev.onConnectionRequestAccepted=function() pilot.telegram.kicked=false end
end

-- ===== меню (mimgui) =====
local function checkTaxiSeats()
    if taxi.phase~='checking' then return end
    local seated=passengerPresent()
    if (meterVisible and counterType=='taxi') or seated or (seated==nil and trip and trip.rode and not trip.ended) then
        taxi.cardSeen=nil
        taxi.phase='ride'
        taxi.key,taxi.target=pilot.resumeDestination()
        taxi.recoverAt=not taxi.target and getGameTimer()+1000 or nil
        if not trip then startTrip(true) end
        if trip then
            trip.rode,trip.pass=true,true
            trip.started=trip.started or os.time()
        end
        print('[Taxi] Passenger aboard, '..(taxi.target and 'resuming ride' or 'holding until dropoff marker'))
    elseif seated==false then
        taxi.phase='search'
        if taxi.cardSeen and getGameTimer()-taxi.cardSeen<=15000 then
            taxi.cardSeen=nil
            pilot.resumePickupCard()
            return
        end
        taxi.listSeen=false
        sampSendChat('/phone')
        print('[Taxi] Empty car, waiting for order list')
    end
end

local function toggleTaxiBot()
    if not taxi.enabled and not pilot.ready() then AFKMessage('\209\255\228\252\032\231\224\032\240\243\235\252\032\242\224\234\241\232'); return end
    taxi.enabled=not taxi.enabled
    clearJob()
    setActive(taxi.enabled)
    if taxi.enabled then
        if not tariffOn then setTariff(true) end
        taxi.roadEntry=nil
        taxi.phase,taxi.departure='checking',{}
        checkTaxiSeats()
    end
end

local phaseText = {
    checking='Проверяем пассажирские места', off='Выключен', search='Поиск заказа', accepted='Ждём метку подачи',
    pickup='Едем за пассажиром', boarding='Ждём посадку',
    ride='Везём пассажира', checkout='Ждём расчёт',
}
local GUI = nil
function pilot.openTab(tab)
    if GUI then GUI.tab, GUI.open[0] = tab, true end
end

if okGui then
    local new = imgui.new
    GUI = {
        open = new.bool(false), tab = 1,
        dlg = new.bool(false),
        maxDist = new.int(0), interval = new.int(0),
    }

    local backgroundTexture
    local fontBig = nil            -- крупный шрифт для главных цифр; если не загрузился - рисуем обычным

    -- палитра: жёлтый акцент (цвет такси), зелёный/красный для состояний, серый для подсказок
    local C = {
        accent = imgui.ImVec4(1.00, 0.78, 0.15, 1.00),
        muted  = imgui.ImVec4(0.86, 0.83, 0.71, 1.00),
        white  = imgui.ImVec4(0.93, 0.93, 0.95, 1.00),
        dark   = imgui.ImVec4(0.08, 0.08, 0.10, 1.00),
        tabOn  = imgui.ImVec4(0.95, 0.72, 0.12, 1.00),
        tabOffH = imgui.ImVec4(0.42, 0.31, 0.06, 1.00),
        danger = imgui.ImVec4(0.50, 0.17, 0.17, 1.00),
        dangerH = imgui.ImVec4(0.64, 0.23, 0.23, 1.00),
    }

    local function T(s) imgui.TextUnformatted(tostring(s)) end
    local function TC(col, s) imgui.TextColored(col, (tostring(s):gsub('%%', '%%%%'))) end
    local function hint(s) TC(C.muted, s) end
    local function section(title)
        imgui.Spacing()
        TC(C.accent, title)
        imgui.Separator()
    end

    -- главные цифры крупным шрифтом
    local function big(col, s)
        if fontBig and pcall(imgui.PushFont, fontBig) then
            TC(col, s)
            imgui.PopFont()
        else
            TC(col, s)
        end
    end

    -- полоска прогресса с подписью; если виджета нет - просто текст
    local function bar(frac, text)
        frac = math.min(1, math.max(0, frac))
        if not pcall(imgui.ProgressBar, frac, imgui.ImVec2(-1, 21), (tostring(text):gsub('%%', ''))) then T(text) end
    end

    -- кнопка своего цвета; текст по умолчанию белый
    local function colorBtn(label, w, h, normal, hover, textCol)
        imgui.PushStyleColor(imgui.Col.Button, normal)
        imgui.PushStyleColor(imgui.Col.ButtonHovered, hover or normal)
        imgui.PushStyleColor(imgui.Col.ButtonActive, hover or normal)
        if textCol then imgui.PushStyleColor(imgui.Col.Text, textCol) end
        local pressed = imgui.Button(label, imgui.ImVec2(w, h))
        imgui.PopStyleColor(textCol and 4 or 3)
        return pressed
    end

    -- строка из колонок: тексты и их позиции по X от левого края окна (первая колонка - там, где курсор)
    local function actionText()
        if not taxi.enabled then return 'Бот остановлен' end
        if taxi.phase=='search' then
            return taxi.listSeen and 'Выбираем ближайший заказ' or 'Ждём список заказов'
        end
        return phaseText[taxi.phase] or 'Проверяем заказ'
    end

    local function playback(x,y,pause,color)
        local d,v=imgui.GetWindowDrawList(),imgui.ImVec2
        if pause then
            d:AddRectFilled(v(x,y),v(x+3,y+11),color)
            d:AddRectFilled(v(x+6,y),v(x+9,y+11),color)
        else
            d:AddTriangleFilled(v(x,y),v(x+10,y+5.5),v(x,y+11),color)
        end
    end

    -- ---------- Заказы ----------
    local optionValue, autoBoard = new.int(0), new.bool(true)
    local function advanced(group)
        if not imgui.CollapsingHeader('Дополнительно###advanced' .. group) then return end
        imgui.PushItemWidth(110)
        for _, opt in ipairs(options) do
            if opt[1] == group then
                optionValue[0] = CFG[opt[2]]
                if imgui.InputInt(opt[3], optionValue, 1, 10) then
                    CFG[opt[2]] = math.max(opt[4], optionValue[0])
                end
            end
        end
        imgui.PopItemWidth()
    end

    local function drawOrders()
        section('КАКИЕ ЗАКАЗЫ БРАТЬ')
        imgui.PushItemWidth(230)
        GUI.maxDist[0] = CFG.maxDist or 0
        if imgui.SliderInt('Дистанция до клиента, м', GUI.maxDist, 0, 6000) then CFG.maxDist = GUI.maxDist[0] end
        imgui.PopItemWidth()
        hint('0 = без ограничения. Заказы дальше этой дистанции не берутся.')

        section('ЗАЩИТА ОТ КИКА')
        imgui.PushItemWidth(230)
        GUI.interval[0] = CFG.minInterval
        if imgui.SliderInt('Пауза между заказами, мс', GUI.interval, 500, 3000) then CFG.minInterval = GUI.interval[0] end
        imgui.PopItemWidth()
        hint('Не опускай ниже 800: за частые запросы сервер кикает.')
        GUI.dlg[0] = CFG.autoDialog
        if imgui.Checkbox('Подтверждать диалог после заказа', GUI.dlg) then CFG.autoDialog = GUI.dlg[0] end

        advanced('Заказы')
        section('СОСТОЯНИЕ')
        local n, t = 0, nowMs()
        for _, ts in ipairs(pickLog) do
            if t - ts < CFG.pickWindowMs then n = n + 1 end
        end
        bar(n / CFG.maxPicks, ('Заказов за %g с: '):format(CFG.pickWindowMs / 1000) .. n .. ' из ' .. CFG.maxPicks)
        hint(lastPick and ('Последний заказ: #' .. lastPick.id .. ', ' .. fmtInt(lastPick.dist) .. ' м, ' .. lastPick.time)
            or 'Заказов пока не брали.')
    end

    -- ---------- Статистика ----------
    local function drawStats()
        section('СЕГОДНЯ')
        local sh = shiftSummary()
        if sh then
            big(C.accent, fmtMln(sh.total))
            T(sh.n .. ' поездок  ·  в среднем ' .. fmtMln(sh.avg) .. ' за поездку')
            hint(sh.perHour and ('Темп ~' .. fmtMln(sh.perHour) .. ' в час, рабочее время ' .. fmtInt(sh.activeMin) .. ' мин')
                or 'Темп: пока мало данных')
        else
            big(C.muted, 'Пока пусто')
            hint('Поездок сегодня ещё не было.')
        end

        if meterLive() then
            T('Текущий таксометр: ' .. fmtInt(meterNow))
            if currentFare() then T('С учётом бонусов: ' .. fmtInt(currentFare())) end
        end
        section('УЧЁТ ПОЕЗДОК')
        if imgui.Button(tariffOn and 'Приостановить учёт' or 'Включить учёт') then setTariff(not tariffOn) end
        autoBoard[0] = CFG.autoBoard
        if imgui.Checkbox('Начинать учёт при посадке пассажира', autoBoard) then CFG.autoBoard = autoBoard[0] end

        section('БОНУС И МНОЖИТЕЛЬ')
        local multiplier,source=meterK()
        T(lastBonus and ('Бонус из чата: +%d%%'):format(lastBonus) or 'Бонус: ждём сообщение сервера')
        T(multiplier and ('Множитель: ×%.3f (%s)'):format(multiplier,source) or 'Множитель: ждём данные поездки')

        section('ЖУРНАЛ ПО ДНЯМ')
        local today=os.date('%Y-%m-%d')
        local selected=GUI.statsDay or today
        if imgui.BeginCombo('Дата',selected) then
            local dates={today}
            for day in pairs(dayTrips) do if day~=today then dates[#dates+1]=day end end
            table.sort(dates,function(a,b) return a>b end)
            for _,day in ipairs(dates) do
                if imgui.Selectable(day,day==selected) then GUI.statsDay=day; selected=day end
            end
            imgui.EndCombo()
        end
        local list=dayTrips[selected] or {}
        if #list==0 then hint('За этот день поездок нет.') end
        for i=#list,1,-1 do
            local r=list[i]
            local start=r.started and os.date('%H:%M:%S',r.started) or 'Начало неизвестно'
            T(start..'   ·   '..fmtInt(r.net))
        end
        imgui.Spacing()
        if colorBtn('Сбросить статистику', 0, 28, C.danger, C.dangerH) then resetStats() end
    end

    local function drawSettings()
        section('АВТОМОБИЛЬ')
        GUI.carProtection=GUI.carProtection or new.bool(false)
        GUI.carProtection[0]=pilot.carProtection or false
        if imgui.Checkbox('ГМ автомобиля',GUI.carProtection) then
            pilot.carProtection=GUI.carProtection[0]
            pilot.updateCarProtection()
            iniSave()
        end
        GUI.passThroughPoles=GUI.passThroughPoles or new.bool(false)
        GUI.passThroughPoles[0]=pilot.passThroughPoles or false
        if imgui.Checkbox('Проезжать сквозь столбы',GUI.passThroughPoles) then
            pilot.passThroughPoles=GUI.passThroughPoles[0]
            pilot.updatePoleCollision()
            iniSave()
        end

        section('ПРОРИСОВКА')
        GUI.hidePeople=GUI.hidePeople or new.bool(false)
        GUI.hideVehicles=GUI.hideVehicles or new.bool(false)
        GUI.hidePeople[0]=pilot.hidePeople or false
        GUI.hideVehicles[0]=pilot.hideVehicles or false
        local peopleChanged=imgui.Checkbox('Удалить людей',GUI.hidePeople)
        local vehiclesChanged=imgui.Checkbox('Удалить машины',GUI.hideVehicles)
        if peopleChanged or vehiclesChanged then
            pilot.hidePeople,pilot.hideVehicles=GUI.hidePeople[0],GUI.hideVehicles[0]
            pilot.updateRendering()
            iniSave()
        end

        section('ТАБЛО НА ЭКРАНЕ')
        imgui.PushStyleVarVec2(imgui.StyleVar.ButtonTextAlign,imgui.ImVec2(0,0.5))
        local overlayPressed=imgui.Button(CFG.overlay and 'Скрыть табло' or 'Показать табло',imgui.ImVec2(160,28))
        imgui.PopStyleVar()
        if overlayPressed then
            CFG.overlay = not CFG.overlay
        end
        if imgui.Button(CFG.ovLocked and 'Разблокировать табло' or 'Зафиксировать табло') then
            CFG.ovLocked=not CFG.ovLocked
            iniSave()
        end
        if not CFG.ovLocked then hint('Перетащи табло левой кнопкой, пока меню открыто.') end

        section('TELEGRAM')
        if imgui.Button('@BotFather') then pilot.telegram.shell('https://t.me/BotFather') end
        hint('О вылете сообщим при следующем запуске игры.')
        local ffi=require('ffi')
        if not pilot.telegram.tokenInput then
            local token,flags=pilot.telegram.read('lua-settings'):match('^([^\n]+)\n([^\n]*)')
            pilot.telegram.tokenInput=ffi.new('char[160]',token or '')
            pilot.telegram.flags=flags or pilot.telegram.flags
            pilot.telegram.options={
                {'I','Бот стоит',new.bool(false)}, {'S','Скорость до 10 км/ч',new.bool(false)},
                {'C','Вылет игры',new.bool(false)}, {'K','Сервер закрыл соединение',new.bool(false)},
            }
        end
        imgui.PushItemWidth(240)
        imgui.InputText('Токен бота',pilot.telegram.tokenInput,160,imgui.InputTextFlags.Password)
        imgui.PopItemWidth()
        local flags={}
        for _,option in ipairs(pilot.telegram.options) do
            option[3][0]=pilot.telegram.flags:find(option[1],1,true)~=nil
            imgui.Checkbox(option[2],option[3])
            if option[3][0] then flags[#flags+1]=option[1] end
        end
        local selected=table.concat(flags)
        if selected~=pilot.telegram.flags then
            pilot.telegram.flags=selected
            local saved=pilot.telegram.read('lua-settings'):match('^([^\n]+)')
            if saved then pilot.telegram.write('lua-settings',saved..'\n'..selected..'\n') end
        end
        if imgui.Button('Проверить Telegram') then
            local token=ffi.string(pilot.telegram.tokenInput):match('^%s*(%d+:[%w_%-]+)%s*$')
            if not token then pilot.telegram.notice='Введи токен от BotFather'
            elseif not pilot.telegram.request or not pilot.telegram.write('lua-settings',token..'\n'..pilot.telegram.flags..'\n') then
                pilot.telegram.notice='Не удалось подключить Telegram'
            else
                pilot.telegram.notice=nil
                pilot.telegram.setToken()
                pilot.telegram.check=true
                pilot.telegram.write('result','Проверяем подключение…')
            end
        end
        local tg=pilot.telegram
        local username=tg.identity and tg.identity.username
        if username and username:match('^[%w_]+$') and tg.pair then
            local url='https://t.me/'..username
            if not tg.owner then url=url..'?start='..tg.pair end
            if imgui.Button(tg.owner and 'Открыть бота в Telegram' or 'Привязать чат в Telegram') then
                tg.shell(url)
            end
            if not tg.owner then
                if imgui.Button('Копировать команду привязки') then imgui.SetClipboardText('/start '..tg.pair) end
                hint('Открой личный чат и нажми Start в Telegram.')
            end
        end
        imgui.TextWrapped(pilot.telegram.notice or pilot.telegram.read('result'))
        imgui.Spacing()
        hint('Настройки сохраняются, когда закрываешь меню.')
    end

    local panels={
        [2]={'Заказы',-1,drawOrders}, [3]={'Статистика',-1,drawStats},
        [4]={'Настройки',1,drawSettings}, [5]={'Автопилот',1,function() pilot.drawSettings(iniSave) end}
    }
    local logo,smallFont
    local visible,progress=nil,0
    local function centered(s,font,y,col)
        if font then imgui.PushFont(font) end
        imgui.SetCursorPos(imgui.ImVec2((imgui.GetWindowWidth()-imgui.CalcTextSize(s).x)/2,y))
        TC(col,s)
        if font then imgui.PopFont() end
    end

    local anchorX,anchorY
    local function openChannel()
        local ffi=require('ffi')
        ffi.cdef[[intptr_t __stdcall ShellExecuteA(void*, const char*, const char*, const char*, const char*, int);]]
        local result=ffi.load('shell32').ShellExecuteA(nil,'open','https://t.me/TXM_bt',nil,nil,1)
        if tonumber(result)<=32 then AFKMessage('Telegram: https://t.me/TXM_bt') end
    end

    local function channelLink(width)
        if smallFont then imgui.PushFont(smallFont) end
        local size=imgui.CalcTextSize(telegramLabel)
        imgui.SetCursorPos(imgui.ImVec2((width-size.x)/2,48))
        local pos=imgui.GetCursorScreenPos()
        local clicked=imgui.InvisibleButton('##telegram',size)
        local hover=imgui.IsItemHovered()
        local draw=imgui.GetWindowDrawList()
        if hover then
            imgui.SetMouseCursor(imgui.MouseCursor.Hand)
            draw:AddText(imgui.ImVec2(pos.x+1,pos.y+1),imgui.U32(1,0.78,0.12,0.55),telegramLabel)
            draw:AddLine(imgui.ImVec2(pos.x,pos.y+size.y),imgui.ImVec2(pos.x+size.x,pos.y+size.y),imgui.GetColorU32Vec4(C.accent),1)
        end
        draw:AddText(pos,imgui.GetColorU32Vec4(hover and C.white or C.accent),telegramLabel)
        if smallFont then imgui.PopFont() end
        if clicked then openChannel() end
    end

    local function drawBackground()
        if not backgroundTexture and doesFileExist(pilot.resourcePath('TXM-background.png')) then
            backgroundTexture=imgui.CreateTextureFromFile(pilot.resourcePath('TXM-background.png'))
        end
        if not backgroundTexture then return end
        local v,draw=imgui.ImVec2,imgui.GetWindowDrawList()
        local pos,size=imgui.GetWindowPos(),imgui.GetWindowSize()
        local left,top=pos.x+2,pos.y+2
        local right,bottom=pos.x+size.x-2,pos.y+size.y-2
        local w,h=right-left,bottom-top
        local u,vv=0.79*math.min(1,w/h),0.79*math.min(1,h/w)
        local phase=(imgui.GetTime()%5)/5
        -- One stripe period along the diagonal. Blend matching stripe phases across the loop.
        local diagonalStep=0.098
        local function layer(offset,alpha)
            draw:AddImage(backgroundTexture,v(left,top),v(right,bottom),
                v((1-u)/2+offset,(1-vv)/2+offset),
                v((1+u)/2+offset,(1+vv)/2+offset),
                imgui.U32(1,1,1,alpha))
        end
        draw:PushClipRect(v(left,top),v(right,bottom),false)
        layer(-diagonalStep*phase,1)
        layer(diagonalStep*(1-phase),phase)
        draw:AddRectFilled(v(left,top),v(right,bottom),imgui.U32(0.06,0.06,0.065,0.77))
        draw:PopClipRect()
    end

    local scrollStates={}
    local function drawerContent(id,panel,width,height)
        local v,draw=imgui.ImVec2,imgui.GetWindowDrawList()
        local state=scrollStates[id]
        if not state then
            state={scroll=0,max=0,direction=1,angle=math.pi/2,passenger=0.76}
            scrollStates[id]=state
        end
        local pos=imgui.GetWindowPos()
        local trackX,top,travel=pos.x+width-22,pos.y+63,height-90
        local wanted
        if state.max>0 then
            imgui.SetCursorScreenPos(v(trackX-18,top-12))
            imgui.InvisibleButton('##taxiTrack',v(36,travel+24))
            local io=imgui.GetIO()
            if imgui.IsItemActive() then
                local fraction=math.max(0,math.min(1,(io.MousePos.y-top)/travel))
                if imgui.IsItemActivated() then
                    state.grip=math.abs(fraction-state.scroll)<=12/travel and fraction-state.scroll or 0
                end
                wanted=math.max(0,math.min(1,fraction-(state.grip or 0)))*state.max
            elseif imgui.IsItemHovered() and io.MouseWheel~=0 then
                wanted=math.max(0,math.min(state.max,state.scroll*state.max-io.MouseWheel*52))
            end
        end
        imgui.SetCursorPos(v(12,43))
        imgui.PushStyleColor(imgui.Col.ChildBg,imgui.ImVec4(0,0,0,0))
        imgui.BeginChild('##content',v(width-54,height-54),false,imgui.WindowFlags.NoScrollbar)
        if wanted then imgui.SetScrollY(wanted) end
        imgui.PushTextWrapPos(width-64)
        local ok,err=pcall(panel[3])
        imgui.PopTextWrapPos()
        state.max=imgui.GetScrollMaxY()
        local fraction=state.max>0 and math.min(1,(wanted or imgui.GetScrollY())/state.max) or 0
        imgui.EndChild()
        imgui.PopStyleColor()
        if not ok then diag.err=tostring(err) end
        local previous=state.scroll
        state.scroll=fraction
        if state.max<=0 then return end
        local now=imgui.GetTime()
        if fraction~=previous then
            local direction=fraction>previous and 1 or -1
            if direction~=state.direction then
                state.direction,state.turnFrom,state.turnAt=direction,state.angle,now
                state.turnTo=direction==-1 and -math.pi/2
                    or (state.angle>-math.pi/2 and math.pi/2 or -3*math.pi/2)
            end
        end
        if state.turnAt then
            local t=math.min(1,(now-state.turnAt)/0.15)
            state.angle=state.turnFrom+(state.turnTo-state.turnFrom)*t
            if t==1 then
                state.angle=state.direction*math.pi/2
                state.turnAt=nil
            end
        end
        local y=top+travel*fraction
        if state.caught and now>=state.caught+10 then
            state.passenger=fraction<0.5 and 0.60+math.random()*0.32 or 0.08+math.random()*0.32
            state.spawned,state.caught=now,nil
        end
        local personY=top+travel*state.passenger
        if not state.caught and (not state.spawned or now-state.spawned>=1)
            and fraction~=previous and state.passenger>=math.min(previous,fraction)-8/travel
            and state.passenger<=math.max(previous,fraction)+8/travel then state.caught=now end
        local alpha=state.caught and math.max(0,1-(now-state.caught)/0.12)
            or (state.spawned and math.min(1,now-state.spawned) or 1)
        draw:AddRectFilled(v(trackX-17,top-11),v(trackX+17,top+travel+11),imgui.U32(0.16,0.17,0.18,1),8)
        for _,side in ipairs({-1,1}) do
            local edge=trackX+side*15
            draw:AddLine(v(edge,top),v(edge,top+travel),imgui.U32(0.85,0.86,0.85,1),1)
        end
        for dash=top,top+travel,14 do
            draw:AddLine(v(trackX,dash),v(trackX,math.min(dash+7,top+travel)),imgui.U32(0.95,0.8,0.38,1),1)
        end
        if alpha>0 then
            local ink=imgui.U32(1,0.97,0.83,alpha)
            draw:AddCircleFilled(v(trackX,personY-5),3,ink)
            draw:AddLine(v(trackX,personY),v(trackX,personY+4),ink,4)
            for _,side in ipairs({-1,1}) do
                draw:AddLine(v(trackX,personY),v(trackX+side*4,personY+3),ink,2)
                draw:AddLine(v(trackX,personY+4),v(trackX+side*3,personY+9),ink,2)
            end
        end
        if logo then
            local sn,cs=math.sin(state.angle),math.cos(state.angle)
            local carX,carY=trackX-8*sn,y+8*cs
            local function corner(dx,dy)
                return v(carX+dx*cs-dy*sn,carY+dx*sn+dy*cs)
            end
            -- The taxi artwork faces left in its original orientation.
            draw:AddImageQuad(logo,corner(8,8),corner(-8,8),corner(-8,-8),corner(8,-8))
        end
    end

    local function dashboard(width)
        local v=imgui.ImVec2
        drawBackground()
        if fontBig then imgui.PushFont(fontBig) end
        local title=imgui.CalcTextSize('TXM - Bot')
        local titleX=(width-title.x)/2
        imgui.SetCursorPos(v(titleX,27-title.y/2))
        TC(C.white,'TXM - Bot')
        if fontBig then imgui.PopFont() end
        if not logo and doesFileExist(pilot.resourcePath('TXM-taxi.png')) then
            logo=imgui.CreateTextureFromFile(pilot.resourcePath('TXM-taxi.png'))
        end
        if logo then
            imgui.SetCursorPos(v(titleX-41,16.5))
            imgui.Image(logo,v(34,21),v(0,0.33),v(1,0.95))
        end
        imgui.SetCursorPos(v(1,1))
        imgui.InvisibleButton('##moveHeader',v(width-46,45))
        local dragging=imgui.IsItemActive()
        channelLink(width)
        centered('Версия '..SCRIPT_VERSION,smallFont,65,C.white)
        imgui.SetCursorPos(v(width-39,10))
        local closePos=imgui.GetCursorScreenPos()
        if colorBtn('##close',26,24,C.dark,C.tabOffH,C.white) then GUI.open[0]=false end
        local closeX,closeY=closePos.x+13,closePos.y+12
        local draw=imgui.GetWindowDrawList()
        local ink=imgui.GetColorU32Vec4(C.white)
        draw:AddLine(v(closeX-3,closeY-3),v(closeX+3,closeY+3),ink,1.5)
        draw:AddLine(v(closeX+3,closeY-3),v(closeX-3,closeY+3),ink,1.5)
        imgui.SetCursorPos(v(14,91))
        local pos=imgui.GetCursorScreenPos()
        local w=width-28
        local label=taxi.enabled and 'Остановить бота' or 'Запустить бота'
        if colorBtn(label..'###TXMToggle',w,36,C.dark,C.tabOffH,C.white) then toggleTaxiBot() end
        playback(pos.x+14,pos.y+12,taxi.enabled,imgui.GetColorU32Vec4(C.accent))
        local driving=taxi.enabled and (taxi.phase=='pickup' or taxi.phase=='ride')
        centered(actionText(),nil,135,C.white)
        if driving then centered(pilot.statusLabel(),smallFont,154,C.accent) end
        local col=(w-8)/2
        for row,pair in ipairs({{2,4},{3,5}}) do
            for side,id in ipairs(pair) do
                imgui.SetCursorPos(v(14+(side-1)*(col+8),180+(row-1)*35))
                local selected=GUI.tab==id
                if colorBtn(panels[id][1],col,29,selected and C.accent or C.dark,C.tabOn,selected and C.dark or C.white) then
                    GUI.tab=selected and 1 or id
                end
            end
        end
        return dragging
    end

    local function drawWindow()
        local sw,sh=getScreenResolution()
        local w,h=math.min(340,sw-16),264
        local dw=math.min(492,sw-w-20)
        local requested=panels[GUI.tab] and GUI.tab or nil
        local delta=math.min(1,imgui.GetIO().DeltaTime*7)
        if visible and visible~=requested then
            progress=math.max(0,progress-delta)
            if progress==0 then visible=nil end
        elseif requested then
            visible=requested
            progress=math.min(1,progress+delta)
        end
        local ease=progress*progress*(3-2*progress)
        local panel=panels[visible]
        local side=panel and panel[2] or 0
        local width=math.max(32,dw*ease)
        local left=side==-1 and width+14 or 8
        local right=sw-w-(side==1 and width+14 or 8)
        local x=math.max(left,math.min(right,anchorX or (sw-w)/2))
        local y=math.max(8,math.min(sh-h-8,anchorY or (sh-h)/2))
        local flags=imgui.WindowFlags.NoResize+imgui.WindowFlags.NoTitleBar+imgui.WindowFlags.NoMove+imgui.WindowFlags.NoSavedSettings
        if not GUI.open[0] and GUI.closeAt then
            local elapsed=imgui.GetTime()-GUI.closeAt
            if elapsed>=0.24 then
                GUI.openAt,GUI.closeAt=nil,nil
                visible,progress=nil,0
                return
            end
            local vertical=math.min(1,elapsed/0.15)
            local horizontal=math.max(0,math.min(1,(elapsed-0.15)/0.09))
            local revealW=32+(w-32)*(1-horizontal^2)
            local revealH=32+(h-32)*(1-vertical^2)
            imgui.SetNextWindowPos(imgui.ImVec2(x+(w-revealW)/2,y-24*(elapsed/0.24)^2),imgui.Cond.Always)
            imgui.SetNextWindowSize(imgui.ImVec2(revealW,revealH),imgui.Cond.Always)
            imgui.Begin('TXM - Bot###TXMMain',nil,flags+imgui.WindowFlags.NoInputs+imgui.WindowFlags.NoScrollbar)
            drawBackground()
            imgui.End()
            return
        end
        if GUI.openAt then
            local elapsed=imgui.GetTime()-GUI.openAt
            if elapsed<0.24 then
                local horizontal=math.min(1,elapsed/0.09)
                local vertical=math.max(0,math.min(1,(elapsed-0.09)/0.15))
                local revealW=32+(w-32)*horizontal*(2-horizontal)
                local revealH=32+(h-32)*vertical*(2-vertical)
                imgui.SetNextWindowPos(imgui.ImVec2(x+(w-revealW)/2,y+h-revealH),imgui.Cond.Always)
                imgui.SetNextWindowSize(imgui.ImVec2(revealW,revealH),imgui.Cond.Always)
                imgui.Begin('TXM - Bot###TXMMain',nil,flags+imgui.WindowFlags.NoInputs+imgui.WindowFlags.NoScrollbar)
                drawBackground()
                imgui.End()
                return
            end
        end
        imgui.SetNextWindowPos(imgui.ImVec2(x,y),imgui.Cond.Always)
        imgui.SetNextWindowSize(imgui.ImVec2(w,h),imgui.Cond.Always)
        imgui.Begin('TXM - Bot###TXMMain',GUI.open,flags+imgui.WindowFlags.NoScrollbar+imgui.WindowFlags.NoScrollWithMouse)
        local ok,err=pcall(dashboard,w)
        imgui.End()
        if ok and err then
            local d=imgui.GetIO().MouseDelta
            anchorX=math.max(left,math.min(right,x+d.x))
            anchorY=math.max(8,math.min(sh-h-8,y+d.y))
        elseif not ok then diag.err=tostring(err) end
        if not panel or ease==0 or not GUI.open[0] then return end
        local height=math.min(480,sh-16)
        imgui.SetNextWindowPos(imgui.ImVec2(side<0 and x-width-6 or x+w+6,math.min(y,sh-height-8)),imgui.Cond.Always)
        imgui.SetNextWindowSize(imgui.ImVec2(width,height),imgui.Cond.Always)
        imgui.Begin(panel[1]..'###TXMDrawer'..visible,nil,flags+imgui.WindowFlags.NoScrollbar+imgui.WindowFlags.NoScrollWithMouse)
        drawBackground()
        if progress==1 then
            big(C.accent,panel[1])
            drawerContent(visible,panel,width,height)
        end
        imgui.End()
    end

    -- тёмная тема с жёлтым акцентом; каждое значение ставится отдельно, чтобы нехватка одного не ломала остальные
    local function applyTheme()
        local style = imgui.GetStyle()
        local colors = style.Colors
        local function sv(k, v) pcall(function() style[k] = v end) end
        local function col(name, r, g, b, a) pcall(function() colors[imgui.Col[name]] = imgui.ImVec4(r, g, b, a) end) end
        sv('WindowPadding', imgui.ImVec2(14, 12)); sv('FramePadding', imgui.ImVec2(8, 5))
        sv('ItemSpacing', imgui.ImVec2(8, 6)); sv('ItemInnerSpacing', imgui.ImVec2(6, 4))
        for _,k in ipairs({'WindowRounding','ChildRounding','FrameRounding','PopupRounding','GrabRounding','ScrollbarRounding'}) do sv(k,0) end
        sv('FrameRounding',6); sv('GrabRounding',5)
        sv('WindowBorderSize',2); sv('PopupBorderSize',1); sv('FrameBorderSize',1)
        for _,name in ipairs({'WindowBg','ChildBg','PopupBg'}) do col(name,0.27,0.20,0.035,1) end
        for _,name in ipairs({'Border','CheckMark','SliderGrab','PlotHistogram'}) do col(name,1,0.76,0.12,1) end
        for _,name in ipairs({'Button','FrameBg','Header','ScrollbarBg'}) do col(name,0.14,0.11,0.035,1) end
        for _,name in ipairs({'ButtonHovered','FrameBgHovered','HeaderHovered','ScrollbarGrab'}) do col(name,0.43,0.31,0.055,1) end
        for _,name in ipairs({'ButtonActive','FrameBgActive','HeaderActive','ScrollbarGrabActive'}) do col(name,0.52,0.36,0.045,1) end
        col('Separator',0.85,0.63,0.12,0.78)
        col('Text',0.99,0.98,0.92,1)
        col('BorderShadow',0,0,0,0)
    end

    imgui.OnInitialize(function()
        imgui.GetIO().IniFilename = nil
        pcall(applyTheme)
        -- Taxi graphic: Twemoji (Twitter and contributors), CC BY 4.0.
        -- https://github.com/twitter/twemoji/blob/v14.0.2/assets/72x72/1f695.png
        if doesFileExist(pilot.resourcePath('TXM-taxi.png')) then
            logo=imgui.CreateTextureFromFile(pilot.resourcePath('TXM-taxi.png'))
        end
        pcall(function()                               -- шрифт с кириллицей, иначе русский текст будет "???"
            local fonts = imgui.GetIO().Fonts
            local custom=getWorkingDirectory() .. '/ShoptronicSP Basic.otf'
            if doesFileExist(custom) then
                local ffi=require('ffi')
                local symbolFont=getFolderPath(0x14) .. '/GOTHICB.TTF'
                if not doesFileExist(symbolFont) then symbolFont=getFolderPath(0x14) .. '/seguisb.ttf' end
                if not doesFileExist(symbolFont) then symbolFont=getFolderPath(0x14) .. '/arialbd.ttf' end
                local ranges=fonts:GetGlyphRangesCyrillic()
                local symbolsAvailable=doesFileExist(symbolFont)
                if symbolsAvailable then
                    GUI.textRanges=ffi.new('ImWchar[15]',{
                        0x20,0x20,0x41,0x5A,0x61,0x7A,0xC0,0xFF,
                        0x400,0x52F,0x2DE0,0x2DFF,0xA640,0xA69F,0})
                    GUI.symbolRanges=ffi.new('ImWchar[13]',{
                        0x21,0x40,0x5B,0x60,0x7B,0x7E,0xA0,0xBF,
                        0x2000,0x206F,0x2116,0x2116,0})
                    ranges=GUI.textRanges
                end
                local function loadFace(size)
                    local face=fonts:AddFontFromFileTTF(custom,size,nil,ranges)
                    if face~=nil and symbolsAvailable then
                        local config=imgui.ImFontConfig()
                        config.MergeMode=true
                        fonts:AddFontFromFileTTF(symbolFont,size,config,GUI.symbolRanges)
                    end
                    return face
                end
                local normal=loadFace(16)
                if normal ~= nil then
                    imgui.GetIO().FontDefault=normal
                    smallFont=loadFace(12)
                    fontBig=loadFace(25)
                    return
                end
            end
            local dir = getFolderPath(0x14) .. '\\'
            for _, name in ipairs({ 'seguisb.ttf', 'segoeuib.ttf', 'arialbd.ttf' }) do
                if doesFileExist(dir .. name) then
                    imgui.GetIO().FontDefault=fonts:AddFontFromFileTTF(dir .. name, 16, nil, fonts:GetGlyphRangesCyrillic())
                    smallFont=fonts:AddFontFromFileTTF(dir .. name, 12, nil, fonts:GetGlyphRangesCyrillic())
                    local bold = doesFileExist(dir .. 'segoeuib.ttf') and 'segoeuib.ttf' or name
                    pcall(function()                   -- второй, крупный шрифт для главных цифр
                        fontBig = fonts:AddFontFromFileTTF(dir .. bold, 24, nil, fonts:GetGlyphRangesCyrillic())
                    end)
                    return
                end
            end
        end)
    end)

    imgui.OnFrame(function()
        return GUI.open[0] or GUI.openAt~=nil
    end, function()
        local now=imgui.GetTime()
        if GUI.open[0] then
            if GUI.closeAt then GUI.openAt=nil end
            GUI.closeAt=nil
            if not GUI.openAt then GUI.openAt=now end
        elseif not GUI.closeAt then
            GUI.closeAt=now
        end
        drawWindow()
    end)

    -- табло поверх игры: без курсора и без ввода, поэтому управлять машиной не мешает
    local function drawOverlay()
        pcall(ensureOvPos)
        local action=actionText()
        local detail=taxi.enabled and (taxi.phase=='ride' or taxi.phase=='pickup') and pilot.statusLabel() or nil
        local sh=shiftSummary()
        local earnings='Заработано сегодня: '..fmtInt(sh and sh.total or 0)
        local orders='Заказов выполнено: '..(sh and sh.n or 0)
        local style=imgui.GetStyle()
        local width=math.max(imgui.CalcTextSize(action).x+20,imgui.CalcTextSize(detail or '').x,
            imgui.CalcTextSize(earnings).x,imgui.CalcTextSize(orders).x)+2*style.WindowPadding.x
        local lines=detail and 4 or 3
        local height=lines*imgui.GetTextLineHeight()+(lines-1)*style.ItemSpacing.y+2*style.WindowPadding.y
        local manual=taxi.manualUntil and math.max(0,math.min(1,(taxi.manualUntil-getGameTimer())/3000)) or 0
        if manual>0 then height=height+6 end
        local size=imgui.ImVec2(math.ceil(width),math.ceil(height))
        local sw,screenH=getScreenResolution()
        local maxX,maxY=math.max(0,sw-size.x),math.max(0,screenH-size.y)
        CFG.ovX=math.max(0,math.min(maxX,CFG.ovX))
        CFG.ovY=math.max(0,math.min(maxY,CFG.ovY))
        imgui.SetNextWindowPos(imgui.ImVec2(CFG.ovX, CFG.ovY), imgui.Cond.Always)
        imgui.SetNextWindowSize(size,imgui.Cond.Always)
        local flags = imgui.WindowFlags.NoDecoration + imgui.WindowFlags.NoSavedSettings + imgui.WindowFlags.NoMove
        local movable=GUI.open[0] and not CFG.ovLocked
        if not movable then flags=flags+imgui.WindowFlags.NoInputs end
        imgui.Begin('TaxHUD', nil, flags)
        local ok, err = pcall(function()
            local pos=imgui.GetCursorScreenPos()
            playback(pos.x,pos.y+3,not taxi.enabled,imgui.GetColorU32Vec4(C.accent))
            imgui.SetCursorPosX(imgui.GetCursorPosX()+20)
            TC(C.white,action)
            if detail then hint(detail) end
            TC(C.accent,earnings)
            T(orders)
            if manual>0 then
                local origin=imgui.GetWindowPos()
                local left=origin.x+style.WindowPadding.x
                local track=size.x-2*style.WindowPadding.x
                local bottom=origin.y+size.y-7
                local draw=imgui.GetWindowDrawList()
                draw:AddRectFilled(imgui.ImVec2(left,bottom-3),imgui.ImVec2(left+track,bottom),imgui.GetColorU32Vec4(C.dark))
                draw:AddRectFilled(imgui.ImVec2(left,bottom-3),imgui.ImVec2(left+track*manual,bottom),imgui.GetColorU32Vec4(C.accent))
            end
            if movable then
                imgui.SetCursorPos(imgui.ImVec2(2,2))
                imgui.InvisibleButton('##moveHUD',imgui.ImVec2(size.x-4,size.y-4))
                if imgui.IsItemActive() then
                    local delta=imgui.GetIO().MouseDelta
                    CFG.ovX=math.max(0,math.min(maxX,CFG.ovX+delta.x))
                    CFG.ovY=math.max(0,math.min(maxY,CFG.ovY+delta.y))
                elseif imgui.IsItemDeactivated() then
                    iniSave()
                end
            end
        end)
        if not ok then diag.err = tostring(err) end
        imgui.End()
    end
    local ovFrame = imgui.OnFrame(function() return CFG.overlay and not isGamePaused() end, drawOverlay)
    ovFrame.HideCursor = true
end

-- ===== главный цикл =====
local guiWasOpen = false

function pilot.telegram.send(message,unpairedChat)
    local tg=pilot.telegram
    local chat=tonumber(unpairedChat or tg.owner)
    if not chat or #tg.queue>=24 then return false end
    local payload={chat_id=chat,text=message}
    if not unpairedChat then
        payload.reply_markup={resize_keyboard=true,is_persistent=true,keyboard={
            {{text='Состояние'},{text='Статистика'}},
            {{text='Последние 50 действий'}},
            {{text='Запустить'},{text='Остановить'}},
        }}
    end
    tg.queue[#tg.queue+1]=payload
    return true
end

function pilot.telegram.receive(update)
    local tg=pilot.telegram
    local msg=update.message
    if not msg or not msg.chat or msg.chat.type~='private' then return end
    local chat=tostring(msg.chat.id)
    local text=type(msg.text)=='string' and msg.text:match('^%s*(.-)%s*$') or ''
    local startCode=text:match('^/start%s+([%w_%-]+)$')
    if not tg.owner and startCode and startCode==tg.pair then
        tg.owner=chat
        tg.write('owner',tostring(tg.identity.id)..'\n'..chat)
        tg.send('TXM подключён.')
    elseif not tg.owner and text=='/start' then
        local now=os.time()
        if now>=(tg.nextPairHint or 0) then
            tg.nextPairHint=now+5
            tg.send('Открой /txm → Настройки → Telegram и нажми «Привязать чат в Telegram».',chat)
        end
    elseif chat~=tg.owner then
        return
    elseif text=='/start' or startCode or text=='Состояние' then
        tg.send(tg.status or 'Инициализация TXM')
    elseif text=='Статистика' then
        tg.send(tg.stats or 'Статистики пока нет.')
    elseif text=='Последние 50 действий' then
        local lines={}
        for line in tg.read('actions'):gmatch('[^\r\n]+') do lines[#lines+1]=line end
        if #lines==0 then tg.send('Действий пока нет.') end
        for i=math.max(1,#lines-49),#lines,15 do
            tg.send(table.concat(lines,'\n',i,math.min(i+14,#lines)))
        end
    elseif text=='Запустить' or text=='Остановить' then
        if type(msg.date)=='number' and msg.date<tg.acceptAfter then return end
        local start=text=='Запустить'
        if start and (tg.kicked or not pilot.ready()) then
            tg.send('Сядь за руль в игре, чтобы запустить TXM.')
        else
            if taxi.enabled~=start then toggleTaxiBot() end
            tg.send(taxi.enabled and 'TXM запущен.' or 'TXM остановлен.')
        end
    end
end

function pilot.telegram.poll(now)
    local tg=pilot.telegram
    if tg.job then
        local state=tg.job:status()
        if state=='running' or state=='paused' then return end
        local ok,raw=pcall(tg.job.get,tg.job)
        tg.job=nil
        if tg.requestToken~=tg.token then return end
        local decoded,result=pcall(decodeJson,ok and raw or '')
        if not decoded or type(result)~='table' or not result.ok then
            local code=type(result)=='table' and tonumber(result.error_code)
            local reason=code==409 and 'Другой процесс или webhook уже получает сообщения бота.'
                or code==403 and 'Открой личный чат с ботом и проверь, что он не заблокирован.'
                or 'Проверь токен и подключение к интернету.'
            tg.write('result','Telegram: '..tg.method..(code and ' ('..code..')' or '')..'. '..reason)
            tg.retryAt=now+4000
            if tg.method=='sendMessage' then table.remove(tg.queue,1) end
            return
        end
        if tg.method=='getMe' then
            tg.identity=result.result
            local id,owner=tg.read('owner'):match('^(%d+)\r?\n(%d+)')
            if id==tostring(tg.identity.id) and owner then tg.owner=owner end
            if tg.check then tg.send('Проверка TXM: Telegram подключён.') end
            tg.check=false
        elseif tg.method=='getUpdates' then
            for _,update in ipairs(result.result) do
                tg.offset=math.max(tg.offset,update.update_id+1)
                tg.receive(update)
            end
        else
            table.remove(tg.queue,1)
        end
        if tg.identity then
            local suffix=tg.owner and 'Подключён' or '/start '..tg.pair
            tg.write('result','@'..tg.identity.username..' | '..suffix)
        end
    end
    if now<(tg.retryAt or 0) then return end
    local method,payload
    if not tg.identity or tg.check then
        method,payload='getMe',{}
    elseif #tg.queue>0 then
        method,payload='sendMessage',tg.queue[1]
    else
        method,payload='getUpdates',{offset=tg.offset,timeout=3,allowed_updates={'message'}}
    end
    tg.method,tg.requestToken=method,tg.token
    tg.job=tg.request(tg.token,method,method=='getMe' and '{}' or encodeJson(payload))
end

function pilot.telegram.update()
    local tg=pilot.telegram
    local now=getGameTimer()
    if not tg.token or not tg.request or now<tg.nextUpdate then return end
    tg.nextUpdate=now+1000
    local event=pilot.telegram.kicked and 'kick' or 'normal'
    if event=='normal' and taxi.enabled and (taxi.phase=='pickup' or taxi.phase=='ride') and pilot.ready() then
        local speed=math.abs(getCarSpeed(storeCarCharIsInNoSave(PLAYER_PED)))*3.6
        if speed<0.7 then event='idle' elseif speed<=10 then event='slow' end
    end
    if event~=pilot.telegram.pendingEvent then pilot.telegram.pendingEvent,pilot.telegram.eventSince=event,now end
    local reportEvent=(event=='idle' or event=='slow') and now-pilot.telegram.eventSince<12000 and 'normal' or event
    local status=pilot.telegram.kicked and 'Сервер закрыл соединение' or phaseText[taxi.phase]
    local sh=shiftSummary()
    local earnings='Заработано сегодня: '..fmtInt(sh and sh.total or 0)
    local orders='Выполнено заказов: '..(sh and sh.n or 0)
    tg.status,tg.stats=status,earnings..'\n'..orders
    local alerts={idle={'I','TXM: машина стоит.'},slow={'S','TXM: скорость до 10 км/ч.'},kick={'K','TXM: сервер закрыл соединение.'}}
    if tg.crashed and tg.flags:find('C',1,true) and tg.send('TXM: предыдущая игровая сессия завершилась неожиданно.') then
        tg.crashed=false
    end
    if reportEvent~=tg.reported then
        local alert=alerts[reportEvent]
        if not alert or not tg.flags:find(alert[1],1,true) or tg.send(alert[2]) then tg.reported=reportEvent end
    end
    tg.poll(now)
    local action=status..' | '..reportEvent..' | '..orders
    if action~=pilot.telegram.lastAction then
        pilot.telegram.lastAction=action
        if not pilot.telegram.actions then
            pilot.telegram.actions={}
            for line in pilot.telegram.read('actions'):gmatch('[^\r\n]+') do
                pilot.telegram.actions[#pilot.telegram.actions+1]=line
            end
        end
        pilot.telegram.actions[#pilot.telegram.actions+1]=os.date('%H:%M:%S')..' '..status..' | '..orders
            ..(reportEvent=='idle' and ' | Машина стоит' or reportEvent=='slow' and ' | Скорость до 10 км/ч' or '')
        if #pilot.telegram.actions>50 then table.remove(pilot.telegram.actions,1) end
        pilot.telegram.write('actions',table.concat(pilot.telegram.actions,'\n'))
    end
end

local function step()
    if taxi.enabled and taxi.phase=='checking' then checkTaxiSeats() end
    if taxi.resetCatch then taxi.resetCatch=nil; setActive(false) end
    if taxi.phase=='checkout' and getGameTimer()>=taxi.untilTime then
        clearJob()
        known,cur={},nil
    end
    sampleTrip()
    pollMoney()
    tickPay()
    if GUI then                                        -- закрыли меню - сохраняем настройки
        local isOpen = GUI.open[0]
        if guiWasOpen and not isOpen then iniSave() end
        guiWasOpen = isOpen
    end
    handleDialog()
    if not active then return end
    if pending and (not taxi.enabled or (taxi.phase=='search' and not pendingPay)) and nowMs() >= pending.fireAt then
        local p = pending
        pending = nil
        tryPick(p)
    end
end

function onScriptTerminate(scr, quitGame)
    if scr == thisScript() then
        if quitGame and pilot.telegram.pid then pilot.telegram.write('normal-exit',pilot.telegram.pid) end
        releaseConfirmKey()
        pilot.updateCarProtection(true)
        pilot.updatePoleCollision(true)
        pilot.updateRendering(true)
        pilot.halt()
        iniSave()
    end
end

function main()
    while not isSampAvailable() do wait(200) end

    pilot.init()
    local resourcesOk,resourcesError=pcall(pilot.installResources)
    if not resourcesOk then print('[TXM] Resources: '..tostring(resourcesError)) end
    local telegramOk,telegramError=pcall(pilot.telegram.init)
    if not telegramOk then print('[TXM] Telegram initialization failed: '..tostring(telegramError)) end
    sampRegisterChatCommand('txmo', toggleTaxiBot)
    iniLoad()
    initMoney()
    loadStats()
    loadLevels()

    sampRegisterChatCommand('txm', function()
        if GUI then
            GUI.open[0] = not GUI.open[0]
            if GUI.open[0] then GUI.tab=1 end
        else
            AFKMessage('mimgui not found: put it into moonloader\\lib', 0xFF8800)
        end
    end)
    AFKMessage('/txm \151 \236\229\237\254, /txmo \151 \231\224\239\243\241\234 \232 \238\241\242\224\237\238\226\234\224')

    local function tick()
        local enabled=taxi.enabled
        pilot.updatePoleCollision()
        pilot.rememberVisibleCar()
        if pilot.hidePeople or pilot.hideVehicles or next(pilot.hiddenPeople) or next(pilot.hiddenVehicles) then
            local now=getGameTimer()
            if now>=(pilot.nextRenderingUpdate or 0) then
                pilot.nextRenderingUpdate=now+200
                pilot.updateRendering()
            end
        end
        pilot.tick()
        pilot.updateCarProtection()
        pilot.checkHornPrompt()
        if enabled and not taxi.enabled then setActive(false) end
        step()
        local ok=pcall(pilot.telegram.update)
        if not ok then
            pilot.telegram.nextUpdate=getGameTimer()+4000
            pilot.telegram.write('result','Ошибка модуля Telegram. Проверь подключение.')
        end
    end
    while true do
        wait(10)
        local ok,trace=xpcall(tick,debug.traceback)
        if not ok then
            print('[TXM] Update failed: '..trace)
            error(trace,0)
        end
    end
end
