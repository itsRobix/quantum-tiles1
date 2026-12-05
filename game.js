/* =====================  2-qubit simulator  =====================
   State: 4 complex amplitudes indexed by b = 2*q1 + q0, so index 0..3 = |00>,|01>,|10>,|11> in q1 q0 order
   (same labelling as IBM Quantum Composer / Qiskit). */
const Sim = (() => {
  const S = Math.SQRT1_2;
  // single-qubit gates as 2x2 real matrices (all our gates are real)
  const G = { X: [[0,1],[1,0]], H: [[S,S],[S,-S]], Z: [[1,0],[0,-1]] };   // Z flips the sign (phase) of |1>

  function apply1(state, m, q, control = null) {
    const out = state.map(a => ({ re: a.re, im: a.im }));
    const bit = 1 << q;
    for (let i = 0; i < 4; i++) {
      if (i & bit) continue;                       // visit each pair once, i has q=0
      if (control !== null && !(i & (1 << control))) continue; // controlled: control bit must be 1
      const j = i | bit;
      const a = state[i], b = state[j];
      out[i] = { re: m[0][0]*a.re + m[0][1]*b.re, im: m[0][0]*a.im + m[0][1]*b.im };
      out[j] = { re: m[1][0]*a.re + m[1][1]*b.re, im: m[1][0]*a.im + m[1][1]*b.im };
    }
    return out;
  }

  // circuit: array of columns; column = {q0:'X'|'H'|'Z'|null, q1:...} or {type:'CNOT'|'CH', target:0|1}
  function run(circuit) {
    let st = [{re:1,im:0},{re:0,im:0},{re:0,im:0},{re:0,im:0}];
    for (const col of circuit) {
      if (!col) continue;
      if (col.type) {
        const m = col.type === 'CNOT' ? G.X : G.H;
        st = apply1(st, m, col.target, 1 - col.target);
      } else {
        if (col.q0) st = apply1(st, G[col.q0], 0);
        if (col.q1) st = apply1(st, G[col.q1], 1);
      }
    }
    return st;
  }
  const probs = st => st.map(a => a.re*a.re + a.im*a.im);

  function sample(p, shots = 100) {
    const counts = [0,0,0,0];
    for (let s = 0; s < shots; s++) {
      let r = Math.random(), acc = 0, k = 3;
      for (let i = 0; i < 4; i++) { acc += p[i]; if (r < acc) { k = i; break; } }
      counts[k]++;
    }
    return counts;
  }
  return { run, probs, sample };
})();
const LABELS = ['00','01','10','11'];
const EPS = 1e-6;
const pct = v => (Math.round(v * 1000) / 10) + '%';

/* =====================  Levels  =====================
   chord = list of [laneIndex, requiredProbability] that fall together */
const L = (s) => LABELS.indexOf(s);
const LEVELS = [
  { gates: { X: 1 },
    waves: [ [[L('01'),1]], [[L('10'),1]], [[L('00'),1]] ] },
  { gates: { H: 1 },
    waves: [ [[L('00'),.5],[L('01'),.5]], [[L('00'),.5],[L('10'),.5]], [[L('00'),1]] ] },
  { gates: { H: 1, X: 1 },
    waves: [ [[L('10'),.5],[L('11'),.5]], [[L('01'),.5],[L('11'),.5]], [[L('10'),1]], [[L('00'),.5],[L('01'),.5]] ] },
  { gates: { H: 1, X: 1, CNOT: 1 },
    waves: [ [[L('11'),1]], [[L('00'),.5],[L('11'),.5]], [[L('01'),.5],[L('10'),.5]] ] },
  { gates: { H: 1, X: 1, CH: 1 },
    waves: [ [[L('01'),.5],[L('11'),.5]], [[L('00'),.5],[L('01'),.25],[L('11'),.25]], [[L('00'),.5],[L('10'),.25],[L('11'),.25]] ] },
  // Level 6: Z only changes the sign (phase), so on its own it never moves a %. Between two H gates it
  // makes the two halves interfere: H Z H = X, so 01 at 100% is reachable without an X gate.
  { gates: { H: 2, Z: 1 },
    waves: [ [[L('00'),.5],[L('01'),.5]], [[L('01'),1]], [[L('00'),.5],[L('10'),.5]], [[L('10'),1]] ] },
  // Level 7: Z together with CNOT and controlled-H
  { gates: { H: 2, Z: 1, CNOT: 1, CH: 1 },
    waves: [ [[L('00'),.5],[L('11'),.5]], [[L('11'),1]], [[L('01'),.5],[L('11'),.5]], [[L('10'),.5],[L('11'),.5]], [[L('00'),.5],[L('10'),.25],[L('11'),.25]] ] },
  { infinite: true, gates: { X: 9, H: 9, Z: 9, CNOT: 9, CH: 9 }, waves: [] },
];

/* =====================  Game state  ===================== */
let SLOTS = 10;          // recalculated by fitSlots() so the slots fill the whole wire
const remPx = () => parseFloat(getComputedStyle(document.documentElement).fontSize);
// Notes are judged when they touch the top of the accept zone
function hitY() { return $('zone').offsetTop; }
function laneW() { return $('board').clientWidth / 4; }
let levelIdx = 0, circuit = Array(SLOTS).fill(null), selected = null;
let notes = [], waveQueue = [], score = 0, running = false, lastT = 0;
let fallTime = 7, gap = 1.2, nextSpawnIn = 0, playedInLevel = 0, waveNum = 0;
let fastDrop = false;
let autoStart = false, startRequested = false;   // manual round start unless auto-start is on
const failCount = {};                            // fails per level, for the help button
let lastFailedChord = null, resetTimer = null;

const $ = id => document.getElementById(id);
const board = $('board');

function level() { return LEVELS[levelIdx]; }
const levelName = (i = levelIdx) => t(LEVELS[i].infinite ? 'level_inf' : 'level' + (i + 1));

/* =====================  Language  =====================
   texts live in lang.js (window.I18N); t('key', {var}) fills in {var} placeholders */
let LANG = 'en';
try { LANG = localStorage.getItem('qpt-lang') || ((navigator.language || '').startsWith('lv') ? 'lv' : 'en'); } catch (e) {}
if (!I18N[LANG]) LANG = 'en';
function t(key, vars = {}) {
  const s = I18N[LANG][key] ?? I18N.en[key] ?? key;
  return typeof s === 'string' ? s.replace(/\{(\w+)\}/g, (m, k) => vars[k] ?? m) : s;
}
let overlayRender = null, helpShown = null;

// light / dark theme: Bootstrap's data-bs-theme on <html>, saved in localStorage (index.html applies it on load)
function theme() { return document.documentElement.getAttribute('data-bs-theme') === 'light' ? 'light' : 'dark'; }
function showThemeBtn() {
  const light = theme() === 'light';
  $('themeBtn').textContent = light ? '☾' : '☀';
  $('themeBtn').title = t(light ? 'theme_to_dark' : 'theme_to_light');
  $('themeBtn').setAttribute('aria-label', $('themeBtn').title);
}
function toggleTheme() {
  const next = theme() === 'light' ? 'dark' : 'light';
  document.documentElement.setAttribute('data-bs-theme', next);
  try { localStorage.setItem('qt-theme', next); } catch (e) {}
  showThemeBtn();
}
function applyLang() {
  document.documentElement.lang = LANG;
  showThemeBtn();
  document.querySelectorAll('[data-i18n]').forEach(el => { el.textContent = t(el.dataset.i18n); });
  document.querySelectorAll('[data-i18n-title]').forEach(el => { el.title = t(el.dataset.i18nTitle); el.setAttribute('aria-label', el.title); });
  $('themeBtn').onclick = () => { toggleTheme(); $('themeBtn').blur(); };
document.querySelectorAll('#langToggle [data-lang]').forEach(b => {
    const on = b.dataset.lang === LANG;
    b.classList.toggle('btn-solid', on); b.classList.toggle('btn-outline', !on);
    b.classList.toggle('theme-info', on); b.classList.toggle('theme-secondary', !on);
    b.setAttribute('aria-pressed', on);
  });
}
function setLang(l) {
  if (!I18N[l]) return;
  LANG = l;
  try { localStorage.setItem('qpt-lang', l); } catch (e) {}
  applyLang();
  renderLevels(); renderPalette(); renderGateInfo(); renderHistory();
  if (helpShown !== null) showHelp(helpShown);
  if (overlayRender) overlayRender();
  if (tourOpen()) showTourStep();
}

function startLevel(i) {
  levelIdx = i; circuit = Array(SLOTS).fill(null); selected = null;
  notes.forEach(n => n.el.remove()); notes = [];
  const lv = level();
  waveQueue = lv.infinite ? [] : lv.waves.map(w => w.slice());
  if (lv.infinite) score = 0;
  showScore();
  // seconds a note takes to reach the line: slower from level 3 on, where the circuits get harder
  infRounds = 0; infOverlap = false;
  fallTime = lv.infinite ? infFallTime() : i < 2 ? 9 : 12; gap = 1.2; nextSpawnIn = 1.0; waveNum = 0; playedInLevel = 0;
  startRequested = false; clearTimeout(resetTimer);
  renderMeasure(null);
  renderLevels(); renderPalette(); renderCircuit(); updateProbs(); renderHelp(); renderGateInfo(); fitBoard();
  running = true; hideOverlay();
}

/* =====================  Infinite mode  =====================
   Gets harder the longer you survive. Every passed round counts; the stage sets
   - which chords can come: the hand-made waves of levels 1-7 (lanes shuffled) mixed with random circuits,
     which get longer and bring in CNOT, Z and controlled-H,
   - how often a second chord starts falling before the first one has reached the line,
   and every round makes the notes fall a little faster. */
let infRounds = 0, infOverlap = false;
const infStage = (r = infRounds) => r < 4 ? 0 : r < 9 ? 1 : r < 15 ? 2 : Math.min(5, 3 + Math.floor((r - 15) / 8));
const INF_STAGES = [
  // levels: hand-made waves from levels 1..n; gates: what random circuits may use; ops: [min,max] gates;
  // overlap: chance of two chords at once; ch: chance of forcing a controlled-H; minGates: fewest gates the chord may need
  { levels: 3, gates: ['X', 'H'],                    ops: [1, 2], overlap: 0,  ch: 0,  minGates: 1 },
  { levels: 5, gates: ['X', 'H', 'Z', 'CNOT', 'CH'], ops: [1, 3], overlap: 0,  ch: .3, minGates: 1 },
  { levels: 7, gates: ['X', 'H', 'Z', 'CNOT', 'CH'], ops: [2, 4], overlap: .3, ch: .5, minGates: 2 },
  { levels: 7, gates: ['X', 'H', 'Z', 'CNOT', 'CH'], ops: [2, 5], overlap: .5, ch: .6, minGates: 2 },
  { levels: 7, gates: ['X', 'H', 'Z', 'CNOT', 'CH'], ops: [3, 5], overlap: .65, ch: .6, minGates: 3 },
  { levels: 7, gates: ['X', 'H', 'Z', 'CNOT', 'CH'], ops: [3, 5], overlap: .8, ch: .7, minGates: 3 },
];
const infFallTime = () => Math.max(4.5, 12 * Math.pow(0.96, infRounds));   // 12 s at the start, ~8 s after 10 rounds, 4.5 s at the floor
const pick = a => a[Math.floor(Math.random() * a.length)];

function randomOp(gates) {
  const gt = pick(gates);
  if (gt === 'CNOT' || gt === 'CH') return { type: gt, target: Math.random() < .5 ? 0 : 1 };
  return Math.random() < .5 ? { q0: gt, q1: null } : { q0: null, q1: gt };
}

function randomChord() {
  const st = INF_STAGES[infStage()];
  for (let tries = 0; tries < 20; tries++) {
    let chord;
    if (Math.random() < (infStage() < 2 ? .5 : .35)) {
      // a wave from one of the levels, with its lanes shuffled by flipping q0 and/or q1 (still solvable: X gates are unlimited here)
      const lvWaves = LEVELS.slice(0, st.levels).flatMap(l => l.waves);
      const mask = Math.floor(Math.random() * 4);
      chord = pick(lvWaves).map(([lane, req]) => [lane ^ mask, req]);
    } else {
      // a random circuit; its probabilities become the chord, so it can always be built
      const n = st.ops[0] + Math.floor(Math.random() * (st.ops[1] - st.ops[0] + 1));
      const c = [];
      for (let k = 0; k < n; k++) c.push(randomOp(st.gates));
      if (Math.random() < st.ch && !c.some(o => o.type === 'CH')) {
        // controlled-H only does something when its control is 1, so put an H or X on the control first
        const target = Math.random() < .5 ? 0 : 1;
        c.push(target === 0 ? { q0: null, q1: pick(['H', 'X']) } : { q0: pick(['H', 'X']), q1: null }, { type: 'CH', target });
      }
      const p = Sim.probs(Sim.run(c));
      chord = [];
      p.forEach((v, i) => { if (v > EPS) chord.push([i, Math.round(v * 1e6) / 1e6]); });
      // sometimes leave a lane out, so not every lane is filled
      if (chord.length > 1 && Math.random() < .3) chord.splice(Math.floor(Math.random() * chord.length), 1);
    }
    // later stages skip easy chords: the shortest circuit for it must have at least st.minGates gates
    const best = solve(chord, LEVELS[LEVELS.length - 1].gates);
    if (!best || best.length < st.minGates) continue;
    return chord;
  }
  return [[L('11'), 1]];
}

function spawnChord(chord) {
  waveNum++;
  for (const [lane, req] of chord) {
    const el = document.createElement('div');
    el.className = 'note ' + (req >= .99 ? 'note-full' : req >= .49 ? 'note-half' : 'note-low');
    el.style.height = (2.5 + req * 4.4) + 'rem';         // rem, so notes scale with the page
    el.style.left = `calc(${lane} * var(--lane-w) + 0.625rem)`;
    el.textContent = pct(req);
    board.appendChild(el);
    const h = el.offsetHeight;
    notes.push({ lane, req, y: -h, h, el, done: false, wave: waveNum });
  }
}

function tick(ts) {
  const dt = Math.min(.05, (ts - lastT) / 1000 || 0); lastT = ts;
  if (running) step(dt);
  requestAnimationFrame(tick);
}

function step(dt) {
  const lv = level();
  const HIT_Y = hitY();
  const active = notes.filter(n => !n.done);
  // spawn the next chord only once the board is clear (pauses between notes)
  if (active.length === 0) {
    fastDrop = false;
    if (!lv.infinite && waveQueue.length === 0) { levelComplete(); return; }
    if (!autoStart) {
      // manual mode: wait for the Start round button
      $('startBtn').disabled = false;
      $('countdown').textContent = '';
      if (!startRequested) return;
      startRequested = false; nextSpawnIn = 0;
    }
    nextSpawnIn -= dt;
    $('countdown').classList.remove('timer');
    if (autoStart) $('countdown').textContent = nextSpawnIn > 0 ? t('next_note', { s: nextSpawnIn.toFixed(1) }) : '';
    if (nextSpawnIn <= 0) {
      spawnChord(lv.infinite ? randomChord() : waveQueue.shift());
      if (lv.infinite) infOverlap = Math.random() < INF_STAGES[infStage()].overlap;
      nextSpawnIn = gap;
      $('startBtn').disabled = true;
    }
  } else {
    const first = active[0];
    // infinite mode, later stages: a second chord starts while the first one is halfway down
    if (lv.infinite && infOverlap && new Set(active.map(n => n.wave)).size === 1 && first.y + first.h >= HIT_Y * .5) {
      infOverlap = false;
      spawnChord(randomChord());
    }
    const secs = Math.max(0, (HIT_Y - (first.y + first.h)) / (HIT_Y / fallTime));
    // just the seconds until the first note reaches the line, in blue
    $('countdown').textContent = fastDrop ? '' : t('line_in', { s: secs.toFixed(1) });
    $('countdown').classList.add('timer');
  }
  const speed = (HIT_Y / fallTime) * (fastDrop ? 6 : 1);
  const p = currentProbs();
  let crossedWave = null;
  for (const n of active) {
    n.y += speed * dt;
    n.el.style.top = n.y + 'px';
    const ok = p[n.lane] + EPS >= n.req;
    n.el.classList.toggle('ok', ok); n.el.classList.toggle('warn', !ok);
    if (n.y + n.h >= HIT_Y) crossedWave = n.wave;
  }
  if (crossedWave !== null) judgeWave(crossedWave, p, HIT_Y);
}

function judgeWave(w, p, HIT_Y) {
  const chord = notes.filter(n => n.wave === w && !n.done);
  const failed = chord.filter(n => p[n.lane] + EPS < n.req);
  chord.forEach(n => {
    n.done = true;
    n.el.style.top = (HIT_Y - n.h + 12) + 'px'; // settle the note into the zone
    flashZone(n.lane, !failed.includes(n));
  });
  if (failed.length) {
    failed.forEach(n => n.el.classList.add('miss'));
    chord.filter(n => !failed.includes(n)).forEach(n => n.el.classList.add('hit'));
    sfxFail();
    running = false;
    const f = failed[0];
    failCount[levelIdx] = (failCount[levelIdx] || 0) + 1;
    lastFailedChord = chord.map(n => [n.lane, n.req]);
    logRound(chord, p, null, false);
    const msg = t('fail_msg', { lane: LABELS[f.lane], need: pct(f.req), got: pct(p[f.lane]) });
    // no popup: flash the screen, then reset the level and the composer automatically
    flashScreen(level().infinite ? t('game_over', { score }) : t('try_again'), msg);
    resetTimer = setTimeout(() => startLevel(levelIdx), 900);
  } else {
    chord.forEach(n => n.el.classList.add('hit'));
    score += chord.length; playedInLevel += chord.length;
    showScore();
    chord.forEach((n, i) => setTimeout(() => playNote(n.lane), i * 90));
    logRound(chord, p, showMeasurement(p), true);
    if (level().infinite) {
      const before = infStage();
      infRounds++;
      fallTime = infFallTime(); gap = Math.max(.6, gap - .03);
      if (infStage() > before) flashHint(t('inf_stage', { n: infStage() + 1 }));
    }
  }
  setTimeout(() => { chord.forEach(n => n.el.remove()); notes = notes.filter(n => !chord.includes(n)); }, 700);
}

function levelComplete() {
  running = false;
  const last = levelIdx >= LEVELS.length - 2;
  overlayRender = () => showOverlay(t('complete', { name: levelName() }), t('played', { n: playedInLevel }),
    last ? [[t('infinite'), () => startLevel(LEVELS.length - 1), true], [t('replay'), () => startLevel(levelIdx)]]
         : [[t('next_level'), () => startLevel(levelIdx + 1), true], [t('replay'), () => startLevel(levelIdx)]]);
  overlayRender();
  sfxWin();
}

/* =====================  Probabilities and measurement  ===================== */
function currentProbs() { return Sim.probs(Sim.run(circuit)); }

function updateProbs() {
  const p = currentProbs();
  $('zone').innerHTML = p.map((v, i) => `<div class="zone-cell"><span class="fs-2xl fw-bold">${pct(v)}</span><span class="zone-label font-monospace">|${LABELS[i]}⟩</span></div>`).join('');
  document.querySelectorAll('.lane-fill').forEach((el, i) => el.style.height = (p[i] * 100) + '%');
}

function showMeasurement(p) {
  const counts = Sim.sample(p, 100);
  renderMeasure(counts, p);
  $('measure').classList.remove('stale');
  return counts;
}

/* =====================  History  =====================
   every judged chord: the circuit that was used, the notes, the theoretical % and (if passed) the 100 shots */
// saved in the browser (localStorage), so history and best score survive a reload
const STORE_KEY = 'qt-save-v1', LOG_MAX = 100;
function loadSave() {
  try { const d = JSON.parse(localStorage.getItem(STORE_KEY)); if (d && Array.isArray(d.log)) return d; } catch (e) {}
  return { best: 0, log: [] };
}
const save = loadSave();
const playLog = save.log;
function persist() { try { localStorage.setItem(STORE_KEY, JSON.stringify({ best: save.best, log: playLog })); } catch (e) {} }
function showScore() {
  if (score > save.best) { save.best = score; persist(); }
  $('score').textContent = score; $('best').textContent = save.best;
}
function logRound(chord, p, counts, ok) {
  playLog.unshift({ level: levelIdx, circ: clone(circuit.filter(Boolean)), notes: chord.map(n => [n.lane, n.req]), p: p.slice(), counts, ok, time: Date.now() });
  if (playLog.length > LOG_MAX) playLog.length = LOG_MAX;
  persist(); renderHistory();
}
function clearHistory() { playLog.length = 0; persist(); renderHistory(); }
function renderHistory() {
  if (!playLog.length) { $('history').innerHTML = `<p class="small fg-3 mb-0">${t('hist_empty')}</p>`; return; }
  $('history').innerHTML = `<div class="d-flex flex-row align-items-center justify-content-between mb-2">
      <span class="small fg-3">${t('hist_saved', { n: playLog.length })}</span>
      <button type="button" class="btn btn-text theme-secondary btn-sm" onclick="clearHistory()">${t('hist_clear')}</button>
    </div><div class="info-grid">` + playLog.map(h => `
    <div class="card bg-body info-card hist-card ${h.ok ? 'hist-ok' : 'hist-bad'}">
      <div class="card-body py-2">
        <div class="info-head justify-content-between">
          <span class="fw-semibold">${LEVELS[h.level] ? levelName(h.level) : ''}</span>
          <span class="badge ${h.ok ? 'theme-success' : 'theme-danger'}">${h.ok ? '✓ ' + t('hist_ok') : '✗ ' + t('hist_fail')}</span>
        </div>
        ${h.time ? `<div class="small fg-3">${new Date(h.time).toLocaleString(LANG === 'lv' ? 'lv-LV' : 'en-GB', { day: 'numeric', month: 'short', hour: '2-digit', minute: '2-digit' })}</div>` : ''}
        <div class="info-text fg-3 mb-2">${t('hist_notes')}: ${h.notes.map(([l, r]) => `<b>${LABELS[l]}</b> ${pct(r)}`).join(', ')}</div>
        <div class="hist-circ mb-2">${h.circ.length ? miniCircuit(h.circ, false) : `<div class="mini-circ hist-empty">${t('hist_no_gates')}</div>`}</div>
        <div class="info-ex d-flex flex-row align-items-end gap-3">
          <div class="text-center"><div class="mb-lbl">${t('meas_theory')}</div>${miniBars(h.p)}</div>
          ${h.counts ? `<div class="text-center"><div class="mb-lbl">${t('meas_shots')}</div>${miniBars(h.counts.map(v => v / 100))}</div>` : ''}
        </div>
      </div>
    </div>`).join('') + '</div>';
}

function renderMeasure(counts, p) {
  const c = counts || [0, 0, 0, 0];
  $('measure').classList.toggle('stale', !counts);
  $('measure').innerHTML = c.map((v, i) => `
    <div class="mcell">
      ${p && p[i] > EPS ? `<div class="mtheory" style="bottom:${1.625 + p[i] * 3.125}rem" title="${t('meas_theory')} ${pct(p[i])}"></div>` : ''}
      <div class="mbar" style="height:${v / 100 * 3.125}rem"></div>
      <div class="small font-monospace">${counts ? v + '%' : '–'}</div>
    </div>`).join('');
}

function flashZone(lane, ok) {
  const cell = $('zone').children[lane];
  if (!cell) return;
  cell.classList.remove('flash-ok', 'flash-bad'); void cell.offsetWidth;
  cell.classList.add(ok ? 'flash-ok' : 'flash-bad');
}
function circuitText() {
  const r0 = [], r1 = [];
  for (const col of circuit) {
    if (!col) continue;
    if (col.type) {
      const sym = col.type === 'CNOT' ? '⊕' : 'H';
      r0.push(col.target === 0 ? sym : '●'); r1.push(col.target === 1 ? sym : '●');
    } else { r0.push(col.q0 || '─'); r1.push(col.q1 || '─'); }
  }
  if (!r0.length) return 'an empty circuit';
  return `q0 ─${r0.join('─')}─  q1 ─${r1.join('─')}─`;
}

/* =====================  Circuit editor  ===================== */
function used() { return usedIn(circuit); }
function remaining(g) { return (level().gates[g] || 0) - used()[g]; }

// IBM Composer style icon for a gate (palette and drag ghost)
function iconHTML(g) {
  switch (g) {
    case 'X': return '<div class="g-plus"></div>';
    case 'H': return '<div class="g-sq">H</div>';
    case 'Z': return '<div class="g-sq g-z">Z</div>';
    case 'CNOT': return '<div class="g-ctrl-icon"><span class="g-dot c-CNOT"></span><span class="g-stem c-CNOT"></span><div class="g-plus sm"></div></div>';
    case 'CH': return '<div class="g-ctrl-icon"><span class="g-dot c-CH"></span><span class="g-stem c-CH"></span><div class="g-sq sm">H</div></div>';
  }
}

// info cards under the composer: each example is drawn as a mini circuit plus
// the lane probabilities before → after the gate (states written q1 q0, like the lanes)
const GATE_INFO = {
  X: {
       ex: [ { pre: [], op: { q0: 'X', q1: null } }, { pre: [], op: { q0: null, q1: 'X' } } ] },
  H: {
       ex: [ { pre: [], op: { q0: 'H', q1: null } }, { pre: [], op: { q0: null, q1: 'H' } } ] },
  // Z alone changes no %, so the second example is H Z H: the halves interfere and only 01 is left
  Z: { ex: [ { pre: [{ q0: 'H', q1: null }], op: { q0: 'Z', q1: null } }, { pre: [{ q0: 'H', q1: null }, { q0: 'Z', q1: null }], op: { q0: 'H', q1: null } } ] },
  CNOT: {
          ex: [ { pre: [{ q0: 'X', q1: null }], op: { type: 'CNOT', target: 1 } }, { pre: [{ q0: 'H', q1: null }], op: { type: 'CNOT', target: 1 } } ] },
  CH: {
        ex: [ { pre: [{ q0: 'X', q1: null }], op: { type: 'CH', target: 1 } }, { pre: [{ q0: 'H', q1: null }], op: { type: 'CH', target: 1 } } ] },
};

function miniGate(col, row) {
  if (col.type) {
    if (col.target === row) return col.type === 'CNOT' ? '<div class="g-plus xs"></div>' : '<div class="g-sq xs">H</div>';
    return `<span class="g-dot xs c-${col.type}"></span>`;
  }
  const g = col['q' + row];
  if (!g) return '';
  return g === 'X' ? '<div class="g-plus xs"></div>' : `<div class="g-sq xs ${g === 'Z' ? 'g-z' : ''}">${g}</div>`;
}

function miniCircuit(cols, markLast = true) {
  const last = markLast ? cols.length - 1 : -2;
  const row = r => `<div class="mini-wire"><span class="mini-label">q${r}</span>${cols.map((c, i) =>
    `<div class="mini-cell ${i === last || last === -2 ? 'new' : 'old'}">${miniGate(c, r)}${c.type ? `<span class="mini-vline c-${c.type} ${r === 0 ? 'down' : 'up'}"></span>` : ''}</div>`).join('')}</div>`;
  return `<div class="mini-circ">${row(0)}${row(1)}</div>`;
}

function miniBars(p) {
  return `<div class="mini-bars">${p.map((v, i) => `
    <div class="mb">
      <span class="mb-pct">${v > EPS ? Math.round(v * 100) : ''}</span>
      <div class="mb-bar ${v > EPS ? '' : 'zero'}" style="height:${Math.max(.15, v * 3.3)}rem"></div>
      <span class="mb-lbl">${LABELS[i]}</span>
    </div>`).join('')}</div>`;
}

const METER_SVG = '<svg viewBox="0 0 32 32" width="30" height="30" class="meter-svg"><path d="M5 23 A11 11 0 0 1 27 23" fill="none" stroke="currentColor" stroke-width="2.2"/><line x1="16" y1="23" x2="23" y2="11" stroke="currentColor" stroke-width="2.2"/><text x="24" y="9" font-size="8" font-style="italic" fill="currentColor">z</text></svg>';

// the info card about measuring into the classical register c
function measurementCard() {
  const p = Sim.probs(Sim.run([{ q0: 'H', q1: null }]));
  const shots = Sim.sample(p, 100).map(v => v / 100);
  return `<div class="card bg-body info-card">
      <div class="card-body py-2">
        <div>
          <div class="info-head"><div class="title-icon"><div class="meas-icon">${METER_SVG}</div></div><span class="fw-semibold">${t('meas_title')}</span></div>
          <div class="info-text fg-3 mb-1">${t('meas_p1')}</div>
          <div class="info-text fg-3 mb-2">${t('meas_p2')}</div>
          <div class="info-ex d-flex flex-row align-items-end gap-2">
            ${miniCircuit([{ q0: 'H', q1: null }])}
            <div class="text-center"><div class="mb-lbl">${t('meas_theory')}</div>${miniBars(p)}</div>
            <span class="info-arrow">→</span>
            <div class="text-center"><div class="mb-lbl">${t('meas_shots')}</div>${miniBars(shots)}</div>
          </div>
        </div>
      </div>
  </div>`;
}

function renderGateInfo() {
  $('gateInfo').innerHTML = '<div class="info-grid">' + Object.keys(GATE_INFO).filter(g => level().gates[g]).map(g => {
    const i = GATE_INFO[g];
    const examples = i.ex.map(x => {
      const before = Sim.probs(Sim.run(x.pre)), after = Sim.probs(Sim.run([...x.pre, x.op]));
      return `<div class="info-ex d-flex flex-row align-items-end gap-2">
        ${miniCircuit([...x.pre, x.op])}
        ${miniBars(before)}<span class="info-arrow">→</span>${miniBars(after)}
      </div>`;
    }).join('');
    return `<div class="card bg-body info-card">
        <div class="card-body py-2">
          <div>
            <div class="info-head"><div class="title-icon">${iconHTML(g)}</div><span class="fw-semibold">${t('gi_' + g + '_name')}</span></div>
            <div class="info-text fg-3 mb-2">${t('gi_' + g + '_text')}</div>
            <div class="d-flex flex-column gap-2">${examples}</div>
          </div>
        </div>
    </div>`;
  }).join('') + measurementCard() + '</div>';
  requestAnimationFrame(fitExamples);
}

function renderPalette() {
  const all = ['X', 'H', 'Z', 'CNOT', 'CH'].map(g => [g, t('pal_' + g)]);
  $('palette').innerHTML = '';
  for (const [g, name] of all) {
    if (!level().gates[g]) continue;
    const inf = level().infinite;
    const left = inf ? Infinity : remaining(g);
    // stack: one card per gate left (max 3 drawn), top card is the one you drag
    const behind = Math.min(left, 3) - 1;
    let layers = '';
    for (let k = behind; k >= 1; k--) layers += `<div class="stack-layer layer-${k}">${iconHTML(g)}</div>`;
    const d = document.createElement('div');
    d.className = 'pal d-flex flex-column align-items-center gap-1' + (selected === g ? ' sel' : '') + (left <= 0 ? ' off' : '');
    d.dataset.gate = g;
    d.innerHTML = `
      <div class="stack position-relative">
        ${layers}
        <div class="stack-top ${left <= 0 ? 'empty' : ''}">${iconHTML(g)}</div>
        <span class="count badge rounded-pill position-absolute top-0 start-100 translate-middle ${left > 0 ? 'theme-info' : 'theme-secondary'}">${inf ? '∞' : left}</span>
      </div>
      <small class="fg-3">${name}</small>`;
    d.title = inf ? name : t('gates_left', { name, n: left });
    // drag from the palette onto a slot; a plain click still selects (click-a-slot fallback)
    d.onpointerdown = e => { if (left > 0) startDrag(e, g, null); };
    $('palette').appendChild(d);
  }
}

function isControlled(g) { return g === 'CNOT' || g === 'CH'; }

// what gate sits at (col,row), if any
function gateAt(col, row) {
  const cur = circuit[col];
  if (!cur) return null;
  if (cur.type) return cur.type;
  return cur['q' + row] || null;
}

// the chain is always packed to the left: no empty columns in the middle
function compact(c = circuit) {
  const cols = c.filter(col => col && (col.type || col.q0 || col.q1));
  while (cols.length < SLOTS) cols.push(null);
  return cols;
}
function chainLength() { return circuit.filter(Boolean).length; }
function clone(c) { return JSON.parse(JSON.stringify(c)); }
function newColumn(g, row, targetRow = row) { return isControlled(g) ? { type: g, target: targetRow } : { q0: row === 0 ? g : null, q1: row === 1 ? g : null }; }

function usedIn(c) {
  const u = { X: 0, H: 0, Z: 0, CNOT: 0, CH: 0 };
  for (const col of c) {
    if (!col) continue;
    if (col.type) u[col.type]++; else { if (col.q0) u[col.q0]++; if (col.q1) u[col.q1]++; }
  }
  return u;
}

function removeAt(col, row) {
  const cur = circuit[col];
  if (!cur) return;
  if (cur.type) circuit[col] = null;
  else cur['q' + row] = null;
  circuit = compact();
}

/* Where would a drop land?  { kind: 'insert' | 'replace' | 'fill' | 'append', col, row }
   - near the edge between two gates  -> insert there, gates on the right shift one slot right
   - on top of a gate                 -> replace it
   - on an empty spot inside the chain -> fill it (parallel gate in that column)
   - anywhere else on the wire        -> append at the end of the chain */
function dropTarget(e) {
  const el = document.elementFromPoint(e.clientX, e.clientY);
  if (!el || !el.closest('#circuit')) return null;
  const r0 = $('row0').getBoundingClientRect(), r1 = $('row1').getBoundingClientRect();
  const mid = y => (y.top + y.bottom) / 2;
  const row = Math.abs(e.clientY - mid(r0)) <= Math.abs(e.clientY - mid(r1)) ? 0 : 1;
  const slots = [...$('row' + row).children];
  const n = chainLength();
  const x = e.clientX;
  if (n === 0) return { kind: 'append', col: 0, row };
  for (let c = 0; c < n; c++) {
    const rc = slots[c].getBoundingClientRect();
    if (x < rc.left) return { kind: 'insert', col: c, row };           // in the gap left of slot c
    if (x <= rc.right) {
      const rel = (x - rc.left) / rc.width;
      if (rel < .22) return { kind: 'insert', col: c, row };
      if (rel > .78 && c + 1 < n) return { kind: 'insert', col: c + 1, row };
      if (rel > .78) return { kind: 'append', col: n, row };
      if (gateAt(c, row)) return { kind: 'replace', col: c, row };
      return { kind: 'fill', col: c, row };
    }
  }
  return { kind: 'append', col: n, row };
}

// build the circuit that results from dropping gate g at target t; returns null + hint if not allowed
function applyDrop(base, g, tg) {
  let c = clone(base);
  const n = c.filter(Boolean).length;
  if (tg.kind === 'fill' && (isControlled(g) || (c[tg.col] && c[tg.col].type))) tg = { ...tg, kind: 'insert' };
  if (tg.kind === 'insert' || tg.kind === 'append') {
    if (n >= SLOTS) { flashHint(t('circuit_full')); return null; }
    c.splice(tg.kind === 'append' ? n : tg.col, 0, newColumn(g, tg.row, tg.targetRow ?? tg.row));
    c = c.slice(0, SLOTS);
  } else if (tg.kind === 'replace') {
    const cur = c[tg.col];
    if (isControlled(g) || cur.type) c[tg.col] = newColumn(g, tg.row, tg.targetRow ?? tg.row);
    else cur['q' + tg.row] = g;
  } else { // fill
    if (!c[tg.col]) c[tg.col] = { q0: null, q1: null };
    c[tg.col]['q' + tg.row] = g;
  }
  c = compact(c);
  const u = usedIn(c), budget = level().gates;
  if (Object.keys(u).some(k => u[k] > (budget[k] || 0))) { flashHint(t('no_gates_left', { g })); return null; }
  return c;
}

// click on a slot: remove what is there, or put the selected gate there (keyboard / click fallback)
function placeAt(col, row) {
  if (gateAt(col, row)) { removeAt(col, row); return changed(); }
  if (!selected) return flashHint(t('drag_first'));
  const tg = col < chainLength() ? { kind: 'fill', col, row } : { kind: 'append', col, row };
  const c = applyDrop(circuit, selected, tg);
  if (c) { circuit = c; if (remaining(selected) <= 0) selected = null; changed(); }
}

/* ---------- drag & drop (pointer events: works with mouse and touch) ---------- */
let drag = null;

function startDrag(e, gate, from) {
  e.preventDefault();
  const ghost = document.createElement('div');
  ghost.className = 'drag-ghost';
  ghost.innerHTML = iconHTML(gate);
  document.body.appendChild(ghost);
  drag = { gate, from, ghost, x0: e.clientX, y0: e.clientY, moved: false, lifted: false, saved: null };
  moveGhost(e);
  document.addEventListener('pointermove', onDragMove);
  document.addEventListener('pointerup', onDragEnd, { once: true });
}

function moveGhost(e) {
  drag.ghost.style.left = e.clientX + 'px';
  drag.ghost.style.top = e.clientY + 'px';
}

function clearDropMarks() {
  document.querySelectorAll('.slot.drop-target, .slot.drop-replace').forEach(s => s.classList.remove('drop-target', 'drop-replace'));
  document.querySelectorAll('.insert-marker').forEach(m => m.remove());
}

function showDropMark(tg) {
  clearDropMarks();
  if (!tg) return;
  const slots = [...$('row' + tg.row).children];
  if (tg.kind === 'insert') {
    const m = document.createElement('div');
    m.className = 'insert-marker';
    const slot = slots[tg.col];
    m.style.left = (slot.offsetLeft - 4) + 'px';
    $('row' + tg.row).appendChild(m);
  } else if (slots[tg.col]) {
    slots[tg.col].classList.add(tg.kind === 'replace' ? 'drop-replace' : 'drop-target');
  }
}

function onDragMove(e) {
  if (!drag) return;
  if (!drag.moved && Math.hypot(e.clientX - drag.x0, e.clientY - drag.y0) > 5) {
    drag.moved = true;
    if (drag.from) {
      // lift the placed gate out of the chain, so the drop targets reflect the circuit without it
      drag.saved = clone(circuit);
      const col = circuit[drag.from.col];
      // for CNOT / controlled-H remember whether the target or the control dot was grabbed
      drag.grabbedControl = !!(col && col.type && col.target !== drag.from.row);
      removeAt(drag.from.col, drag.from.row);
      renderCircuit(); renderPalette(); updateProbs();
      drag.lifted = true;
    }
  }
  drag.ghost.classList.toggle('visible', drag.moved);
  moveGhost(e);
  if (drag.moved) showDropMark(dropTarget(e));
}

function onDragEnd(e) {
  document.removeEventListener('pointermove', onDragMove);
  if (!drag) return;
  const { gate, from, ghost, moved, saved, grabbedControl } = drag;
  ghost.remove();
  clearDropMarks();
  drag = null;

  if (!moved) { // a plain click
    if (from) { removeAt(from.col, from.row); changed(); }
    else { selected = selected === gate ? null : gate; renderPalette(); }
    return;
  }
  const tg = dropTarget(e);
  if (!tg) { changed(); return; }              // dropped outside the circuit: a lifted gate is deleted
  // the part of a controlled gate you hold lands on the wire you drop it on
  const c = applyDrop(circuit, gate, grabbedControl ? { ...tg, targetRow: 1 - tg.row } : tg);
  if (c) circuit = c;
  else if (saved) circuit = saved;            // not allowed: put the moved gate back
  changed();
}

function changed() { renderCircuit(); renderPalette(); updateProbs(); sfxClick(); }

function renderCircuit() {
  for (const row of [0, 1]) {
    const r = $('row' + row); r.innerHTML = '';
    for (let c = 0; c < SLOTS; c++) {
      const s = document.createElement('div'); s.className = 'slot';
      const col = circuit[c];
      if (col && col.type) {
        if (col.target === row) {
          s.innerHTML = col.type === 'CNOT' ? '<div class="g-plus"></div>' : '<div class="g-sq">H</div>';
        } else {
          s.innerHTML = `<span class="g-dot c-${col.type}"></span>`;
        }
        const v = document.createElement('div');
        v.className = `vline c-${col.type} ${row === 0 ? 'down' : 'up'}`;
        s.appendChild(v);
      } else if (col && col['q' + row]) {
        const g = col['q' + row];
        s.innerHTML = iconHTML(g);
      }
      s.dataset.col = c; s.dataset.row = row;
      const g = gateAt(c, row);
      // placed gates can be dragged to another slot, or dragged off the circuit to delete them
      s.onpointerdown = e => { if (g) startDrag(e, g, { col: c, row }); };
      s.onclick = () => { if (!g) placeAt(c, row); };
      r.appendChild(s);
    }
  }
}

let hintTimer;
// short message over the circuit (there is no permanent tip area any more)
function flashHint(msg) {
  const h = $('hint'); h.textContent = msg; h.classList.add('show');
  clearTimeout(hintTimer); hintTimer = setTimeout(() => h.classList.remove('show'), 1800);
}

function renderLevels() {
  const sel = $('levelSelect');
  sel.innerHTML = LEVELS.map((lv, i) => `<option value="${i}" ${i === levelIdx ? 'selected' : ''}>${levelName(i)}</option>`).join('');
  sel.onchange = () => { startLevel(+sel.value); sel.blur(); };
}
/* =====================  Overlay  ===================== */
function showOverlay(title, html, buttons) {
  $('ovTitle').textContent = title; $('ovText').innerHTML = html;
  $('ovBtns').innerHTML = '';
  for (const [label, fn, primary] of buttons) {
    const b = document.createElement('button'); b.textContent = label;
    b.className = primary ? 'btn btn-solid theme-info fw-bold' : 'btn btn-outline theme-secondary';
    b.onclick = fn; $('ovBtns').appendChild(b);
  }
  $('overlay').classList.add('show');
}
function hideOverlay() { overlayRender = null; $('overlay').classList.remove('show'); }

function flashScreen(title, sub) {
  $('flashText').innerHTML = `<div class="flash-title">${title}</div><div class="flash-sub">${sub}</div>`;
  const f = $('flash');
  f.classList.remove('go'); void f.offsetWidth; f.classList.add('go');
}

/* =====================  Help after 3 fails  ===================== */
const OPS = [
  { g: 'Z', c: { q0: 'Z', q1: null }, k: 'op_Z_q0' }, { g: 'Z', c: { q0: null, q1: 'Z' }, k: 'op_Z_q1' },
  { g: 'X', c: { q0: 'X', q1: null }, k: 'op_X_q0' }, { g: 'X', c: { q0: null, q1: 'X' }, k: 'op_X_q1' },
  { g: 'H', c: { q0: 'H', q1: null }, k: 'op_H_q0' }, { g: 'H', c: { q0: null, q1: 'H' }, k: 'op_H_q1' },
  { g: 'CNOT', c: { type: 'CNOT', target: 1 }, k: 'op_CNOT_t1' },
  { g: 'CNOT', c: { type: 'CNOT', target: 0 }, k: 'op_CNOT_t0' },
  { g: 'CH', c: { type: 'CH', target: 1 }, k: 'op_CH_t1' },
  { g: 'CH', c: { type: 'CH', target: 0 }, k: 'op_CH_t0' },
];

// shortest gate sequence (within the level's budget) that satisfies every note of the chord
function solve(chord, budget) {
  let frontier = [{ seq: [], used: {} }];
  for (let depth = 0; depth <= 5; depth++) {
    for (const { seq } of frontier) {
      const p = Sim.probs(Sim.run(seq.map(o => o.c)));
      if (chord.every(([l, r]) => p[l] + EPS >= r)) return seq;
    }
    const next = [];
    for (const { seq, used } of frontier) for (const o of OPS) {
      if ((used[o.g] || 0) >= (budget[o.g] || 0)) continue;
      next.push({ seq: [...seq, o], used: { ...used, [o.g]: (used[o.g] || 0) + 1 } });
    }
    frontier = next;
  }
  return null;
}

function renderHelp() {
  const show = !level().infinite && (failCount[levelIdx] || 0) >= 3 && lastFailedChord;
  $('helpArea').classList.toggle('d-none', !show);
  $('helpCard').classList.add('d-none'); $('answerBtn').classList.add('d-none');
  helpShown = null;
}

function showHelp(full) {
  const seq = solve(lastFailedChord, level().gates);
  helpShown = full;
  const notesTxt = lastFailedChord.map(([l, r]) => t('note_at', { lane: LABELS[l], p: pct(r) })).join(', ');
  let html = `<div class="fg-3 mb-1">${t('for_notes', { notes: notesTxt })}</div>`;
  if (!seq) html += t('no_solution');
  else if (seq.length === 0) html += t('no_gates_needed');
  else if (full || levelIdx < 3) {
    // easy levels get the answer straight away
    html += t('place_order') + '<ol class="mb-0">' + seq.map(o => `<li>${t(o.k)}</li>`).join('') + '</ol>';
    $('answerBtn').classList.add('d-none');
  } else {
    // harder levels: first say which gates go on which qubits, the order is up to the player
    const parts = seq.map(o => t(o.k)).sort();
    html += t('need_gates', { n: seq.length, list: `<b>${parts.join('</b>, <b>')}</b>` });
    $('answerBtn').classList.remove('d-none');
  }
  $('helpText').innerHTML = html;
  $('helpCard').classList.remove('d-none');
}

/* =====================  Sound (Web Audio piano-ish tones)  ===================== */
let ac;
function audio() { if (!ac) ac = new (window.AudioContext || window.webkitAudioContext)(); return ac; }
const LANE_FREQ = [261.63, 329.63, 392.0, 523.25]; // C E G C
function tone(freq, dur = .6, vol = .25, type = 'triangle') {
  try {
    const a = audio(), o = a.createOscillator(), g = a.createGain(), o2 = a.createOscillator();
    o.type = type; o.frequency.value = freq; o2.type = 'sine'; o2.frequency.value = freq * 2;
    g.gain.setValueAtTime(0, a.currentTime);
    g.gain.linearRampToValueAtTime(vol, a.currentTime + .01);
    g.gain.exponentialRampToValueAtTime(.001, a.currentTime + dur);
    o.connect(g); o2.connect(g); g.connect(a.destination);
    o.start(); o2.start(); o.stop(a.currentTime + dur); o2.stop(a.currentTime + dur);
  } catch (e) {}
}
function playNote(lane) { tone(LANE_FREQ[lane]); }
function sfxClick() { tone(880, .06, .05, 'square'); }
function sfxFail() { tone(110, .5, .3, 'sawtooth'); tone(103, .5, .2, 'sawtooth'); }
function sfxWin() { [0,1,2,3].forEach(i => setTimeout(() => tone(LANE_FREQ[i] * 2, .4, .2), i * 110)); }

/* =====================  Input and boot  ===================== */
document.addEventListener('keydown', e => {
  if (tourOpen() || e.target.tagName === 'SELECT' || e.target.tagName === 'INPUT') return;
  if (e.code === 'Space') { e.preventDefault(); if (notes.some(n => !n.done)) fastDrop = true; }
  if (e.code === 'Enter') { e.preventDefault(); requestStart(); }
  const map = { KeyX: 'X', KeyH: 'H', KeyZ: 'Z', KeyC: 'CNOT', KeyV: 'CH' };
  if (map[e.code] && level().gates[map[e.code]] && remaining(map[e.code]) > 0) { selected = map[e.code]; renderPalette(); }
});
$('clearBtn').onclick = () => { circuit = Array(SLOTS).fill(null); changed(); };
function requestStart() { if (running && !notes.some(n => !n.done)) { startRequested = true; audio(); } }
$('startBtn').onclick = requestStart;
$('autoStart').onchange = e => { autoStart = e.target.checked; $('startBtn').classList.toggle('d-none', autoStart); if (autoStart) $('countdown').textContent = ''; };
// Gate info and History share the area under the composer: one open at a time
function togglePanel(btnId, panelId) {
  const open = $(panelId).classList.contains('d-none');
  for (const [b, p] of [['infoBtn', 'gateInfo'], ['histBtn', 'history']]) {
    const on = open && p === panelId;
    $(p).classList.toggle('d-none', !on);
    $(b).setAttribute('aria-pressed', on);
    $(b).classList.toggle('btn-solid', on); $(b).classList.toggle('btn-outline', !on);
  }
}
$('infoBtn').onclick = () => { togglePanel('infoBtn', 'gateInfo'); fitExamples(); };

// an example row (mini circuit + bars) wider than its card is scaled down just enough to fit,
// so long examples like H Z H never spill out; rows that fit stay at full size
function fitExamples() {
  document.querySelectorAll('#gateInfo .info-ex, #history .info-ex').forEach(ex => {
    ex.style.zoom = '';
    const box = ex.parentElement.clientWidth;
    if (box > 0 && ex.scrollWidth > box) ex.style.zoom = Math.max(.7, box / ex.scrollWidth).toFixed(3);
  });
}
window.addEventListener('resize', fitExamples);
$('histBtn').onclick = () => { togglePanel('histBtn', 'history'); fitExamples(); };
$('helpBtn').onclick = () => showHelp(false);
$('answerBtn').onclick = () => showHelp(true);
$('dropBtn').onclick = () => { if (notes.some(n => !n.done)) fastDrop = true; };

// let the game column fill exactly the window height below the navbar
function fitBoard() {
  const root = document.documentElement;
  root.style.setProperty('--nav-h', document.querySelector('nav').offsetHeight + 'px');
  // phones: the note area takes whatever height is left once the navbar and the composer down to the Start round button are on screen
  if (matchMedia('(max-width: 820px) and (orientation: portrait), (max-width: 576px)').matches) {
    const nav = document.querySelector('nav').getBoundingClientRect().height;
    const card = document.querySelector('.composer .card').getBoundingClientRect().top;
    const start = $('controls').getBoundingClientRect().bottom;
    const board = $('board').getBoundingClientRect();
    const above = board.top + scrollY - nav;          // space between navbar and board
    const between = card - board.bottom;              // space between board and composer
    const composer = start - card + remPx() * .6;     // composer card down to the buttons, plus a little air
    const h = innerHeight - nav - above - between - composer;
    root.style.setProperty('--board-h', Math.max(15 * remPx(), Math.floor(h)) + 'px');
  } else root.style.removeProperty('--board-h');
}
fitBoard(); window.addEventListener('resize', fitBoard);

// as many square slots as fit on the composer's wire (never fewer than the gates already placed)
function fitSlots() {
  const w = $('row0').clientWidth;
  const slotW = 3.25 * remPx(), gap = .5 * remPx();   // .slot width and Bootstrap gap-2
  const fit = Math.max(4, Math.floor((w + gap) / (slotW + gap)));
  const n = circuit.filter(Boolean).length;
  SLOTS = Math.max(fit, n);
  circuit = circuit.filter(Boolean);
  while (circuit.length < SLOTS) circuit.push(null);
}
fitSlots();
window.addEventListener('resize', () => { fitSlots(); renderCircuit(); notes.forEach(n => { n.h = n.el.offsetHeight; }); });

$('themeBtn').onclick = () => { toggleTheme(); $('themeBtn').blur(); };
// phones: the Gate info / History buttons sit under the composer instead of in its header
const PHONE = matchMedia('(max-width: 820px) and (orientation: portrait), (max-width: 576px)');
function placePanelBtns() {
  const btns = $('panelBtns'), home = PHONE.matches ? $('panelBtnsPhone') : document.querySelector('.composer-help').parentElement;
  if (btns.parentElement !== home) home.appendChild(btns);
}
placePanelBtns(); PHONE.addEventListener('change', placePanelBtns);
// phones: level, language and theme live in a bar that the ☰ button opens and closes
function setMenu(open) { document.querySelector('nav').classList.toggle('menu-open', open); $('menuBtn').setAttribute('aria-expanded', open); fitBoard(); }
$('menuBtn').onclick = () => { setMenu(!document.querySelector('nav').classList.contains('menu-open')); $('menuBtn').blur(); };
$('levelSelect').addEventListener('change', () => setMenu(false));
$('tourBtn').addEventListener('click', () => setMenu(false));
document.querySelectorAll('#langToggle [data-lang]').forEach(b => { b.onclick = () => { setLang(b.dataset.lang); b.blur(); }; });
applyLang();
renderHistory();
startLevel(0);
/* =====================  Walkthrough  ===================== */
// the texts for each step are in lang.js (I18N[lang].tour), in the same order
const TOUR = [null, '#board', '#zone', '#measure', '#palette', '#circuit', '#controls', '#infoBtn', '#histBtn', '#navRight'];
let tourIdx = -1;

function startTour() { tourIdx = 0; $('tour').classList.remove('d-none'); showTourStep(); }
function endTour() { if (tourIdx === TOUR.length - 1) setMenu(false); tourIdx = -1; $('tour').classList.add('d-none'); audio(); }
function tourOpen() { return tourIdx >= 0; }

function showTourStep() {
  const [title, text] = t('tour')[tourIdx];
  $('tourHero').classList.toggle('d-none', tourIdx !== 0);
  $('tourStep').textContent = `${tourIdx + 1} / ${TOUR.length}`;
  $('tourTitle').textContent = title;
  $('tourText').innerHTML = text;   // tour texts are ours (lang.js) and may contain <b>
  $('tourBack').disabled = tourIdx === 0;
  $('tourNext').textContent = t(tourIdx === TOUR.length - 1 ? 'tour_play' : 'tour_next');
  positionTour(true);
}

function positionTour(scroll) {
  if (!tourOpen()) return;
  const sel = TOUR[tourIdx], spot = $('tourSpot'), card = $('tourCard');
  const W = innerWidth, Hh = innerHeight, pad = 6, gap = 14;
  const cw = card.offsetWidth, ch = card.offsetHeight;
  let el = sel && document.querySelector(sel);
  // phones: the navbar settings sit behind ☰, so the last step opens that bar and highlights the whole navbar
  if (el && !el.getClientRects().length) { if (scroll) setMenu(true); el = document.querySelector('nav'); }
  if (!el) { // centred welcome card, no highlight
    if (scroll) window.scrollTo({ top: 0, behavior: 'instant' });
    Object.assign(spot.style, { left: W / 2 + 'px', top: Hh / 2 + 'px', width: '0px', height: '0px' });
    Object.assign(card.style, { left: (W - cw) / 2 + 'px', top: (Hh - ch) / 2 + 'px' });
    return;
  }
  let r = el.getBoundingClientRect();
  // phones: the page scrolls, and the card can't sit beside the highlight; scroll so the highlight and the card below it are both in view
  if (scroll && W - r.width < cw + gap) {
    const need = Math.min(r.height + ch + gap + pad * 2, Hh);
    const want = Math.max(pad + 8, (Hh - need) / 2);
    window.scrollBy({ top: r.top - want, behavior: 'instant' });
    r = el.getBoundingClientRect();
  }
  const box = { left: r.left - pad, top: r.top - pad, width: r.width + pad * 2, height: r.height + pad * 2 };
  Object.assign(spot.style, { left: box.left + 'px', top: box.top + 'px', width: box.width + 'px', height: box.height + 'px' });
  // put the card on the side with the most room: right, left, below, above
  let x, y;
  if (W - (box.left + box.width) >= cw + gap) { x = box.left + box.width + gap; y = box.top; }
  else if (box.left >= cw + gap) { x = box.left - cw - gap; y = box.top; }
  else if (Hh - (box.top + box.height) >= ch + gap) { x = box.left; y = box.top + box.height + gap; }
  else { x = box.left; y = box.top - ch - gap; }
  x = Math.min(Math.max(8, x), W - cw - 8); y = Math.min(Math.max(8, y), Hh - ch - 8);
  Object.assign(card.style, { left: x + 'px', top: y + 'px' });
}

$('tourNext').onclick = () => { if (tourIdx >= TOUR.length - 1) endTour(); else { tourIdx++; showTourStep(); } };
$('tourBack').onclick = () => { if (tourIdx > 0) { tourIdx--; showTourStep(); } };
$('tourSkip').onclick = endTour;
$('tourBtn').onclick = startTour;
document.addEventListener('keydown', e => {
  if (!tourOpen()) return;
  if (e.key === 'ArrowRight' || e.key === 'Enter') { e.preventDefault(); $('tourNext').click(); }
  else if (e.key === 'ArrowLeft') { e.preventDefault(); $('tourBack').click(); }
  else if (e.key === 'Escape') endTour();
}, true);
window.addEventListener('resize', () => positionTour());
window.addEventListener('scroll', () => positionTour(), { passive: true });
startTour();   // the walkthrough opens on load
requestAnimationFrame(tick);

// expose for tests
window.__qpt = { Sim, LEVELS, LABELS };
