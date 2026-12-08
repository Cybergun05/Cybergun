// Atyş arenasy v3 - diňe Node.js, goşmaça paket gerek däl
const http = require('http'), fs = require('fs'), path = require('path'), os = require('os');
const PORT = process.env.PORT || 3000, R = 18, SPEED = 7, BSPEED = 22, DMG = 25, RESPAWN = 3, MAXBOTS = 6, BR = 140;
const AUTO_MS = 12000, SHIELD_MS = 8000;
let roundLen = 180, botSeq = 0, ci = 0;
const COLORS = ['#e8643c','#3cc2e8','#8be83c','#e83cb8','#e8d03c','#9a6cf0','#3ce8a4'];
// Kartalar: obst = diwarlar, crates = döwülýän gutular, pads = tizlendiriji, types = çykýan zatlar (a awtomat, h aptecka, s galkan, b bomba)
const MAPS = [
  { W: 2000, H: 1200, types: 'ahg',
    obst: [[400,250,40,300],[1560,650,40,300],[900,150,200,40],[900,1010,200,40],[300,800,260,40],[1440,360,260,40],[900,540,200,120],[150,400,100,100],[1750,700,100,100],[620,420,40,200],[1340,580,40,200]],
    crates: [[1100,300],[1160,300],[700,900],[760,900],[1250,850],[1250,910],[1750,300],[200,900],[1000,800],[800,350]],
    pads: [[1000,60,100,40],[1000,1100,100,40]] },
  { W: 2400, H: 1400, types: 'ahsr',
    obst: [[1100,600,200,200],[200,200,120,120],[2080,200,120,120],[200,1080,120,120],[2080,1080,120,120],[600,300,40,350],[1760,750,40,350],[800,200,300,40],[1300,1160,300,40],[400,900,300,40],[1700,460,300,40],[1500,650,80,80],[820,700,80,80]],
    crates: [[1000,400],[1060,400],[1350,950],[1410,950],[500,600],[1900,560],[1900,950],[300,700]],
    pads: [[1100,100,120,40],[1100,1260,120,40],[100,650,40,120]] },
  { W: 2800, H: 1600, types: 'ahsbgr',
    obst: [[1200,700,150,40],[1450,700,150,40],[1200,860,150,40],[1450,860,150,40],[1200,700,40,200],[1560,700,40,200],[300,300,40,400],[2460,900,40,400],[600,1200,400,40],[1800,300,400,40],[700,500,40,300],[2060,800,40,300],[200,1300,120,120],[2480,200,120,120],[1300,300,100,100],[1300,1200,100,100],[450,850,100,100],[2250,600,100,100]],
    crates: [[1000,300],[1800,1100],[1000,1000],[2000,400],[600,700],[800,1100],[2300,1100],[1600,500]],
    pads: [[1250,200,120,40],[1250,1360,120,40],[100,800,40,120],[2660,700,40,120]] }
];
MAPS.push(
 { W:2400,H:1200,bases:[[300,450,260,300],[1840,450,260,300]],
  obst:[[250,400,360,30],[250,770,360,30],[250,400,30,400],[580,400,30,160],[580,640,30,160],[1790,400,360,30],[1790,770,360,30],[2120,400,30,400],[1790,400,30,160],[1790,640,30,160],[900,200,60,60],[1440,200,60,60],[900,940,60,60],[1440,940,60,60],[700,560,40,80],[1660,560,40,80]],
  z:[[1100,0,200,500,'w'],[1100,700,200,500,'w'],[280,430,300,340,'r'],[1820,430,300,340,'b']],
  crates:[[1000,300],[1350,300],[1000,850],[1350,850]],pads:[] },
 { W:2200,H:1300,
  obst:[[200,120,140,140],[880,120,220,100],[1320,120,140,140],[1760,120,140,140],[580,280,140,140],[1560,320,140,140],[200,500,220,100],[740,500,100,200],[1760,500,100,240],[580,700,140,140],[1640,720,140,140],[260,920,140,140],[1000,960,140,140],[1320,920,220,100],[1760,980,140,140]],
  crates:[[900,500],[1100,600],[500,500],[1400,500],[900,800]],pads:[] },
 { W:2200,H:1300,
  obst:[[300,200,120,120],[1780,200,120,120],[300,980,120,120],[1780,980,120,120],[1040,590,120,120]],
  z:[[350,600,600,100,'i'],[1300,300,500,100,'i'],[1300,900,500,100,'i']],
  crates:[[800,300],[1400,650],[800,950]],pads:[] },
 { W:2400,H:1400,
  obst:[[950,180,50,200],[640,640,50,130],[1700,640,50,130],[1240,1000,50,200]],
  z:[[170,120,420,300,'g'],[1500,170,500,260,'g'],[900,520,480,320,'g'],[250,900,420,280,'g'],[1700,880,480,280,'g']],
  crates:[[1100,200],[400,640],[2000,700]],pads:[] },
 { W:2200,H:1300,
  obst:[[880,150,440,40],[880,1110,440,40],[620,400,40,500],[1540,400,40,500],[1000,560,200,180]],
  tp:[[200,150,'A'],[2000,1150,'A'],[2000,150,'B'],[200,1150,'B']],
  crates:[[1100,300],[700,650],[1450,650]],pads:[] }
);
let M = MAPS[0], mapIdx = 0, crates = [];
let mode = 'tour', teamOn = false, tw = [0, 0], freeMap = 0, tourMaps = [0, 1, 2], round = 0, rw = null;
const clients = new Map(), players = {};
let lastCj = '', tick = 0, bullets = [], bombs = [], booms = [], pickups = [], nextPickup = 0;
let phase = 'lobby', phaseEnd = 0, winner = null;
const rnd = (a, b) => a + Math.random() * (b - a);
const hitOne = (a, x, y, r) => a.some(([rx, ry, rw, rh]) => Math.hypot(x - Math.max(rx, Math.min(x, rx + rw)), y - Math.max(ry, Math.min(y, ry + rh))) < r);
const hitRect = (x, y, r) => hitOne(M.obst, x, y, r) || hitOne(crates, x, y, r);
const hitCrate = (x, y, r) => crates.findIndex(([rx, ry, rw, rh]) => Math.hypot(x - Math.max(rx, Math.min(x, rx + rw)), y - Math.max(ry, Math.min(y, ry + rh))) < r);
const zoneAt = (x, y) => { for (const [zx, zy, w, h, t] of M.z || []) if (x > zx && x < zx + w && y > zy && y < zy + h) return t; return ''; };
const freeSpot = (r) => { let x, y; do { x = rnd(80, M.W - 80); y = rnd(80, M.H - 80); } while (hitRect(x, y, r)); return [x, y]; };
const spawn = p => { const b = teamOn && M.bases && M.bases[p.team || 0]; if (b) [p.x, p.y] = [rnd(b[0], b[0] + b[2]), rnd(b[1], b[1] + b[3])]; else [p.x, p.y] = freeSpot(R + 14); p.hp = 100; p.dead = false; };
const resetP = p => { p.kills = 0; p.deaths = 0; p.streak = 0; p.autoUntil = 0; p.shieldUntil = 0; p.boostUntil = 0; p.bomb = 0; p.weapon = 'p'; p.fire = false; spawn(p); };
const mapMsg = () => 'event: map\ndata: ' + JSON.stringify({ obst: M.obst, pads: M.pads, z: M.z || [], tp: M.tp || [] }) + '\n\n';
const sendMap = () => { const m = mapMsg(); for (const r of clients.values()) r.write(m); };
const hostId = () => { const h = Object.values(players).find(p => !p.bot); return h ? h.id : null; };
const isHost = id => !!id && id === hostId();
const clear = (x1, y1, x2, y2) => { const n = Math.ceil(Math.hypot(x2 - x1, y2 - y1) / 20); for (let i = 1; i < n; i++) { const t = i / n; if (hitRect(x1 + (x2 - x1) * t, y1 + (y2 - y1) * t, 3)) return false; } return true; };
const TC = ['#ef4444', '#3b82f6'], TN = ['🔴 Gyzyl topar', '🔵 Gök topar'];
const col = p => teamOn ? TC[p.team || 0] : p.color;
const mate = (p, ownerId) => teamOn && players[ownerId] && players[ownerId].team === p.team;
const pickTeam = () => { const c = [0, 0]; for (const q of Object.values(players)) if (q.team !== undefined) c[q.team]++; return c[0] <= c[1] ? 0 : 1; };
const teamScores = () => { const t = [0, 0]; for (const p of Object.values(players)) t[p.team || 0] += p.kills; return t; };
function toLobby() {
  phase = 'lobby'; round = 0; M = MAPS[0]; mapIdx = 0; crates = []; bullets = []; bombs = []; booms = []; pickups = [];
  for (const p of Object.values(players)) resetP(p);
  sendMap();
}
const send = (ev, d) => { const m = 'event: ' + ev + '\ndata: ' + JSON.stringify(d) + '\n\n'; for (const r of clients.values()) r.write(m); };
const goal = () => { const G = teamOn ? [30, 30, 40] : [15, 20, 25]; return mode === 'tour' ? G[Math.max(1, round) - 1] : 0; };
const bots = () => Object.values(players).filter(p => p.bot);

function prep(i) {
  mapIdx = i; M = MAPS[i]; crates = M.crates.map(c => [c[0], c[1], 50, 50, 3]);
  bullets = []; bombs = []; booms = []; pickups = []; winner = null; rw = null;
  if (teamOn) Object.values(players).forEach((p, i) => { p.team = i % 2; });
  for (const p of Object.values(players)) resetP(p);
  phase = 'cd'; phaseEnd = Date.now() + 3000; sendMap();
}
function tourWinner() {
  if (teamOn) return tw[0] === tw[1] ? null : TN[tw[0] > tw[1] ? 0 : 1];
  const ps = Object.values(players), mx = Math.max(0, ...ps.map(p => p.wins || 0));
  if (!mx) return null;
  const top = ps.filter(p => (p.wins || 0) === mx);
  if (top.length === 1) return top[0].name;
  return top.some(p => p.name === rw) ? rw : null;
}
// w: oýunçy (adaty), topar indeksi 0/1 (topar režimi) ýa-da null (deňlik)
function endRound(w) {
  if (phase !== 'play') return;
  bullets = []; bombs = [];
  for (const p of Object.values(players)) p.fire = false;
  const name = (w === null || w === undefined) ? null : teamOn ? TN[w] : w.name;
  if (mode === 'tour') {
    if (name) { if (teamOn) tw[w]++; else w.wins++; }
    rw = name;
    if (round < 3) { phase = 'rend'; phaseEnd = Date.now() + 5000; } else { winner = tourWinner(); phase = 'break'; }
  } else { winner = name; phase = 'break'; }
}
function hurt(p, dmg, killerId, now) {
  if (phase !== 'play' || p.dead || now < (p.shieldUntil || 0)) return;
  p.hp -= dmg;
  if (p.hp > 0) return;
  p.dead = true; p.weapon = 'p'; p.autoUntil = 0; p.bomb = 0; p.shieldUntil = 0; p.streak = 0; p.deaths++; p.respawnAt = now + RESPAWN * 1000;
  const k = players[killerId];
  send('kill', { killer: k ? k.name : '?', victim: p.name, kc: k ? col(k) : '#fff', vc: col(p) });
  if (k && k !== p) {
    k.kills++; k.streak = (k.streak || 0) + 1;
    if ([3, 5, 7, 10, 15].includes(k.streak)) send('streak', { name: k.name, n: k.streak, c: col(k) });
    if (phase === 'play' && goal()) {
      if (teamOn) { const t = k.team || 0; if (teamScores()[t] >= goal()) endRound(t); }
      else if (k.kills >= goal()) endRound(k);
    }
  }
}
function throwBomb(p) {
  if (!p.bomb || p.dead || phase !== 'play') return;
  p.bomb = 0; const a = Math.atan2(p.ay, p.ax);
  bombs.push({ x: p.x, y: p.y, vx: Math.cos(a) * 14, vy: Math.sin(a) * 14, o: p.id, life: 26 });
}
function boom(b, now) {
  booms.push({ x: b.x, y: b.y, t: 12 });
  for (const p of Object.values(players)) if (p.id !== b.o && !p.dead && !mate(p, b.o) && Math.hypot(p.x - b.x, p.y - b.y) < BR + R) hurt(p, 60, b.o, now);
  for (let i = crates.length - 1; i >= 0; i--) if (Math.hypot(crates[i][0] + 25 - b.x, crates[i][1] + 25 - b.y) < BR + 30) crates.splice(i, 1);
}
function addBot() {
  if (bots().length >= MAXBOTS) return;
  const id = 'bot' + (++botSeq);
  players[id] = { id, bot: true, name: 'Bot ' + botSeq, color: COLORS[ci++ % COLORS.length], kills: 0, deaths: 0, wins: 0, streak: 0, mx: 0, my: 0, ax: 1, ay: 0, fire: false, cd: 0, respawnAt: 0, t: 0, wx: 0, wy: 0 };
  players[id].team = pickTeam();
  spawn(players[id]);
}

const HTML_FILES = [path.join(__dirname, path.basename(__filename, '.js') + '.html'), path.join(__dirname, 'index.html'), path.join(__dirname, 'public', 'index.html')];
const readHtml = () => { for (const f of HTML_FILES) if (fs.existsSync(f)) return fs.readFileSync(f); return 'HTML faýl tapylmady'; };
const server = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x'), q = u.searchParams, id = q.get('id');
  if (u.pathname === '/') {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
    return res.end(readHtml());
  }
  if (u.pathname === '/events') {
    const nid = Math.random().toString(36).slice(2, 8);
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
    clients.set(nid, res);
    res.write('event: id\ndata: "' + nid + '"\n\n');
    res.write(mapMsg());
    res.write('event: maps\ndata: ' + JSON.stringify(MAPS.map(m => ({ W: m.W, H: m.H, obst: m.obst, z: m.z || [], tp: m.tp || [] }))) + '\n\n');
    req.on('close', () => { delete players[nid]; clients.delete(nid); });
    return;
  }
  if (u.pathname === '/join' && clients.has(id)) {
    const name = (q.get('name') || '').trim().slice(0, 14) || 'Oýunçy';
    if (!players[id]) { players[id] = { id, color: COLORS[ci++ % COLORS.length], kills: 0, deaths: 0, wins: 0, streak: 0, mx: 0, my: 0, ax: 1, ay: 0, fire: false, cd: 0, respawnAt: 0 }; players[id].team = pickTeam(); spawn(players[id]); }
    players[id].name = name;
    if (/^[0-9a-f]{6}$/i.test(q.get('c') || '')) players[id].color = '#' + q.get('c');
    players[id].sk = Math.max(0, Math.min(3, +q.get('k') || 0));
  }
  if (u.pathname === '/bot' && isHost(id)) { if (q.get('cmd') === 'add') addBot(); else { const b = bots(); if (b.length) delete players[b[b.length - 1].id]; } }
  if (u.pathname === '/time' && isHost(id)) { const v = +q.get('s'); if (phase === 'lobby' && [60, 120, 180, 300, 600].includes(v)) roundLen = v; }
  if (u.pathname === '/mode' && phase === 'lobby' && isHost(id)) mode = q.get('m') === 'free' ? 'free' : 'tour';
  if (u.pathname === '/team' && phase === 'lobby' && isHost(id)) teamOn = !teamOn;
  if (u.pathname === '/map' && phase === 'lobby' && isHost(id) && MAPS[+q.get('i')]) { const sl = +q.get('slot'); if (mode === 'tour' && [0, 1, 2].includes(sl)) tourMaps[sl] = +q.get('i'); else freeMap = +q.get('i'); }
  if (u.pathname === '/bomb' && players[id]) throwBomb(players[id]);
  if (u.pathname === '/start' && (phase === 'lobby' || phase === 'break') && isHost(id)) {
    if (mode === 'tour') { round = 1; tw = [0, 0]; for (const p of Object.values(players)) p.wins = 0; prep(tourMaps[0]); } else { round = 0; prep(freeMap); }
  }
  if (u.pathname === '/lobby' && isHost(id)) toLobby();
  if (u.pathname === '/rename' && players[id]) players[id].name = (q.get('name') || '').trim().slice(0, 14) || players[id].name;
  if (u.pathname === '/chat' && players[id]) { const p = players[id], i = +q.get('m'), t = Date.now(); if ([0, 1, 2, 3].includes(i) && t - (p.chatAt || 0) > 1000) { p.chatIdx = i; p.chatUntil = t + 3000; p.chatAt = t; } }
  if (u.pathname === '/leave') delete players[id];
  if (u.pathname === '/input' && players[id]) {
    const p = players[id], n = k => Math.max(-1, Math.min(1, +q.get(k) || 0));
    p.mx = n('mx'); p.my = n('my');
    if (n('ax') || n('ay')) { p.ax = n('ax'); p.ay = n('ay'); }
    p.fire = q.get('f') === '1';
  }
  res.writeHead(204); res.end();
});

setInterval(() => {
  const now = Date.now();
  if (phase !== 'lobby' && !Object.values(players).some(p => !p.bot)) toLobby();
  booms = booms.filter(b => --b.t > 0);
  if (phase === 'cd' && now >= phaseEnd) { phase = 'play'; phaseEnd = mode !== 'tour' ? now + roundLen * 1000 : 0; nextPickup = now + 3000; }
  else if (phase === 'rend' && now >= phaseEnd) { round++; prep(tourMaps[round - 1]); }
  if (phase === 'play' && mode !== 'tour' && now >= phaseEnd) {
    if (teamOn) {
      const ts = teamScores();
      endRound(ts[0] === ts[1] ? null : ts[0] > ts[1] ? 0 : 1);
    } else {
      const a = Object.values(players).sort((x, y) => y.kills - x.kills || x.deaths - y.deaths);
      const tie = a.length > 1 && a[0].kills === a[1].kills && a[0].deaths === a[1].deaths;
      endRound(a[0] && a[0].kills > 0 && !tie ? a[0] : null);
    }
  }
  if (phase === 'play') {
    const types = 'aaaahhhssbbgr', maxP = 6, gap = 6000;
    if (now >= nextPickup && pickups.length < maxP) { const [x, y] = freeSpot(30); pickups.push({ x, y, t: types[Math.floor(Math.random() * types.length)] }); nextPickup = now + gap; }
    for (const p of Object.values(players)) {
      if (p.dead) { if (now >= p.respawnAt) { spawn(p); p.shieldUntil = now + 2000; } continue; }
      if (p.bot) {
        if (p.nc > 0) p.nc--; if (--p.t <= 0) { p.t = rnd(12, 35); const a = rnd(0, 7); p.wx = Math.cos(a); p.wy = Math.sin(a); }
        let best = null, bd = 1e9;
        for (const o of Object.values(players)) if (o !== p && !o.dead && !mate(o, p.id)) { const d = Math.hypot(o.x - p.x, o.y - p.y); if (d < bd) { bd = d; best = o; } }
        p.mx = p.wx * 0.6; p.my = p.wy * 0.6;
        if (best) {
          const see = clear(p.x, p.y, best.x, best.y);
          p.ax = best.x - p.x + rnd(-30, 30); p.ay = best.y - p.y + rnd(-30, 30);
          p.fire = see && bd < 600 && Math.random() < 0.35;
          if (see && p.bomb && bd < 330 && bd > 120 && Math.random() < 0.06) throwBomb(p);
          if (bd > 220 && !(p.nc > 0)) { p.mx = (best.x - p.x) / bd * 0.7; p.my = (best.y - p.y) / bd * 0.7; }
        } else p.fire = false;
      }
      if (M.pads.some(([x, y, w, h]) => p.x > x && p.x < x + w && p.y > y && p.y < y + h)) p.boostUntil = now + 2500;
      const sp = now < (p.boostUntil || 0) ? SPEED * 1.7 : SPEED;
      const l = Math.hypot(p.mx, p.my), s = sp / Math.max(1, l), zt = zoneAt(p.x, p.y);
      let dx = p.mx * s, dy = p.my * s;
      if (zt === 'i') { p.vx = (p.vx || 0) * .94 + dx * .06; p.vy = (p.vy || 0) * .94 + dy * .06; dx = p.vx; dy = p.vy; }
      else { p.vx = dx; p.vy = dy; if (zt === 'w') { dx *= .55; dy *= .55; } }
      if (Math.abs(dx) + Math.abs(dy) > .01) { const nx = Math.max(R, Math.min(M.W - R, p.x + dx)), ny = Math.max(R, Math.min(M.H - R, p.y + dy)); let bl = false; if (!hitRect(nx, p.y, R)) p.x = nx; else { bl = true; p.vx = 0; } if (!hitRect(p.x, ny, R)) p.y = ny; else { bl = true; p.vy = 0; } if (bl && p.bot) { p.t = 25; p.nc = 25; const a = Math.atan2(p.my, p.mx) + (Math.random() < .5 ? 1 : -1) * Math.PI / 2; p.wx = Math.cos(a); p.wy = Math.sin(a); } }
      for (const t of M.tp || []) if (now > (p.tpAt || 0) && Math.hypot(p.x - t[0], p.y - t[1]) < 40) { const o = M.tp.find(u => u !== t && u[2] === t[2]); if (o) { p.x = o[0]; p.y = o[1]; p.tpAt = now + 1500; } break; }
      for (let i = pickups.length - 1; i >= 0; i--) if (Math.hypot(pickups[i].x - p.x, pickups[i].y - p.y) < R + 18) {
        const t = pickups[i].t; pickups.splice(i, 1);
        if (t === 'a') p.autoUntil = now + AUTO_MS; else if (t === 'h') p.hp = Math.min(100, p.hp + 50); else if (t === 's') p.shieldUntil = now + SHIELD_MS; else if (t === 'b') p.bomb = 1; else if (t === 'g') p.weapon = 'g'; else if (t === 'r') p.weapon = 'r';
      }
      if (p.cd > 0) p.cd--;
      if (p.fire && p.cd === 0) {
        const auto = now < (p.autoUntil || 0), w = auto ? 'p' : (p.weapon || 'p'), base = Math.atan2(p.ay, p.ax);
        const shoot = (a, sp, dmg, life) => bullets.push({ x: p.x, y: p.y, vx: Math.cos(a) * sp, vy: Math.sin(a) * sp, o: p.id, c: col(p), life, d: dmg });
        if (w === 'g') { for (let i = -2; i <= 2; i++) shoot(base + i * 0.12 + rnd(-0.03, 0.03), BSPEED * 0.9, 12, 16); p.cd = 30; }
        else if (w === 'r') { shoot(base, 34, 70, 42); p.cd = 40; }
        else { shoot(base + (auto ? rnd(-0.06, 0.06) : 0), BSPEED, DMG, 36); p.cd = auto ? 3 : (p.bot ? 14 : 8); }
      }
    }
    bullets = bullets.filter(b => {
      b.x += b.vx; b.y += b.vy; b.life--;
      if (b.life <= 0 || b.x < 0 || b.y < 0 || b.x > M.W || b.y > M.H || hitOne(M.obst, b.x, b.y, 3)) return false;
      const c = hitCrate(b.x, b.y, 3);
      if (c >= 0) { if (--crates[c][4] <= 0) crates.splice(c, 1); return false; }
      for (const p of Object.values(players)) {
        if (p.id === b.o || p.dead || mate(p, b.o) || Math.hypot(p.x - b.x, p.y - b.y) > R + 4) continue;
        hurt(p, b.d || DMG, b.o, now);
        return false;
      }
      return true;
    });
    bombs = bombs.filter(b => {
      b.x += b.vx; b.y += b.vy; b.life--;
      let ex = b.life <= 0 || b.x < 0 || b.y < 0 || b.x > M.W || b.y > M.H || hitRect(b.x, b.y, 6);
      if (!ex) for (const p of Object.values(players)) if (p.id !== b.o && !p.dead && !mate(p, b.o) && Math.hypot(p.x - b.x, p.y - b.y) < R + 8) { ex = true; break; }
      if (ex) { boom(b, now); return false; }
      return true;
    });
    if (phase !== 'play') { bullets = []; bombs = []; }
  }
  ++tick;
  const left = phase === 'cd' ? Math.ceil((phaseEnd - now) / 1000) : (phase === 'play' && mode !== 'tour') ? Math.max(0, Math.ceil((phaseEnd - now) / 1000)) : phase === 'lobby' ? roundLen : 0;
  const cj = JSON.stringify(crates), sendCr = cj !== lastCj || tick % 30 === 0; lastCj = cj;
  const data = JSON.stringify({ phase, mode, round, goal: goal(), map: mapIdx, sel: freeMap, tm: tourMaps, rw, left, len: roundLen, bots: bots().length, winner, host: hostId(), team: teamOn, tw, ts: teamOn ? teamScores() : null, W: M.W, H: M.H,
    crates: sendCr ? crates : undefined, pickups: pickups.map(k => [Math.round(k.x), Math.round(k.y), k.t]),
    players: Object.values(players).map(p => ({ id: p.id, name: p.name, bot: p.bot ? 1 : 0, color: col(p), x: Math.round(p.x), y: Math.round(p.y), hp: p.hp, dead: p.dead, au: Math.max(0, Math.ceil(((p.autoUntil || 0) - now) / 1000)), sh: Math.max(0, Math.ceil(((p.shieldUntil || 0) - now) / 1000)), bm: p.bomb ? 1 : 0, bo: now < (p.boostUntil || 0) ? 1 : 0, kills: p.kills, deaths: p.deaths, wins: p.wins || 0, sk: p.sk || 0, wp: p.weapon || 'p', ch: now < (p.chatUntil || 0) ? p.chatIdx : -1, a: +Math.atan2(p.ay, p.ax).toFixed(2) })),
    bullets: bullets.map(b => [Math.round(b.x), Math.round(b.y), b.c, b.d >= 50 ? 1 : b.d < DMG ? 2 : 0]), bombs: bombs.map(b => [Math.round(b.x), Math.round(b.y)]), booms: booms.map(b => [Math.round(b.x), Math.round(b.y), b.t]) });
  for (const r of clients.values()) r.write('data: ' + data + '\n\n');
}, 33);

server.listen(PORT, '0.0.0.0', () => {
  console.log('Serwer işleýär! Brauzerde şu salgyny aç:');
  console.log(' Şu telefonda: http://localhost:' + PORT);
  try {
    for (const l of Object.values(os.networkInterfaces())) for (const i of l) if (i.family === 'IPv4' && !i.internal) console.log(' Başgalar üçin: http://' + i.address + ':' + PORT);
  } catch (e) { console.log(' Wi-Fi IP-ni görmek üçin Termux-da şuny ýaz: ifconfig  (ýa-da: ip addr)'); }
});
