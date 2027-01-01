window.__errshow = m => { try { const d = document.createElement('div'); d.style.cssText = 'position:fixed;left:8px;right:8px;bottom:8px;z-index:9999;background:#300;color:#fff;font:13px sans-serif;padding:10px;border-radius:8px'; d.textContent = '⚠ ' + m; document.body.appendChild(d) } catch {} };
window.addEventListener('error', e => window.__errshow((e.message || 'ошибка') + ' @' + (e.lineno || '')));
window.addEventListener('unhandledrejection', e => window.__errshow('promise: ' + ((e.reason && (e.reason.message || e.reason)) || '')));
'use strict';
/* Адвент-календарь. Всё личное хранится зашифрованным (AES-GCM).
   config.json — соли и «обёрнутые» ключи; data.enc — основное; data18.enc — 18+; media/*.bin — зашифрованные фото/видео. */
const $ = (s, r = document) => r.querySelector(s);
const E = (tag, attrs = {}, ...kids) => {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') e.className = v;
    else if (k === 'style') e.style.cssText = v;
    else if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (k === 'html') e.innerHTML = v;
    else if (v !== false && v != null) e.setAttribute(k, v === true ? '' : v);
  }
  for (const k of kids.flat()) if (k != null && k !== false) e.append(k.nodeType ? k : document.createTextNode(k));
  return e;
};
const app = $('#app');
const enc = new TextEncoder(), dec = new TextDecoder();
const LS = {
  get(k, d) { try { return JSON.parse(localStorage.getItem('adv_' + k)) ?? d } catch { return d } },
  set(k, v) { try { localStorage.setItem('adv_' + k, JSON.stringify(v)) } catch {} },
};
function toast(t, ms = 2600) { const el = $('#toast'); el.textContent = t; el.classList.add('on'); clearTimeout(toast.t); toast.t = setTimeout(() => el.classList.remove('on'), ms) }
const b64 = { to: u => btoa(String.fromCharCode(...new Uint8Array(u))), from: s => Uint8Array.from(atob(s), c => c.charCodeAt(0)) };
const rnd = n => crypto.getRandomValues(new Uint8Array(n));
const rid = () => Array.from(rnd(16), b => b.toString(16).padStart(2, '0')).join('');

/* ---------- файлы: с сайта (fetch) или из папки на компьютере (редактор) ---------- */
const IO = {
  dir: null, remote: false, pending: new Map(), removed: new Set(), sha: new Map(),
  async handle(path, create) {
    let h = IO.dir; const parts = path.split('/');
    for (const p of parts.slice(0, -1)) h = await h.getDirectoryHandle(p, { create });
    return h.getFileHandle(parts.at(-1), { create });
  },
  async get(path) {
    if (IO.pending.has(path)) { const v = IO.pending.get(path); return v.arrayBuffer ? v.arrayBuffer() : (typeof v === 'string' ? enc.encode(v) : v).buffer.slice(0) }
    if (IO.dir) return (await (await IO.handle(path)).getFile()).arrayBuffer();
    const r = await fetch(path, { cache: 'no-store' });
    if (!r.ok) throw new Error('нет файла ' + path);
    return r.arrayBuffer();
  },
  async file(path) { if (IO.pending.has(path)) return IO.pending.get(path); return (await IO.handle(path)).getFile() },
  async put(path, data) {
    if (IO.remote) { IO.pending.set(path, data instanceof Uint8Array ? new Blob([data]) : data); IO.sha.delete(path); IO.removed.delete(path); return }
    const w = await (await IO.handle(path, true)).createWritable();
    if (data && data.stream) await data.stream().pipeTo(w); else { await w.write(data); await w.close() }
  },
  async del(path) {
    if (IO.remote) { IO.pending.delete(path); IO.removed.add(path); return }
    try { let h = IO.dir; const parts = path.split('/'); for (const p of parts.slice(0, -1)) h = await h.getDirectoryHandle(p); await h.removeEntry(parts.at(-1)) } catch {}
  },
};

/* ---------- SHA-1 по кусочкам (для больших видео на телефоне) ---------- */
function sha1Init() { return { h: [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0], buf: new Uint8Array(64), bl: 0, len: 0, w: new Uint32Array(80) } }
function sha1Block(s, b, o) {
  const w = s.w; for (let i = 0; i < 16; i++) w[i] = (b[o + 4 * i] << 24) | (b[o + 4 * i + 1] << 16) | (b[o + 4 * i + 2] << 8) | b[o + 4 * i + 3];
  for (let i = 16; i < 80; i++) { const x = w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]; w[i] = (x << 1) | (x >>> 31) }
  let [a, bb, c, d, e] = s.h;
  for (let i = 0; i < 80; i++) {
    const f = i < 20 ? (bb & c) | (~bb & d) : i < 40 ? bb ^ c ^ d : i < 60 ? (bb & c) | (bb & d) | (c & d) : bb ^ c ^ d;
    const k = i < 20 ? 0x5A827999 : i < 40 ? 0x6ED9EBA1 : i < 60 ? 0x8F1BBCDC : 0xCA62C1D6;
    const t = (((a << 5) | (a >>> 27)) + f + e + k + w[i]) | 0; e = d; d = c; c = (bb << 30) | (bb >>> 2); bb = a; a = t;
  }
  s.h[0] = (s.h[0] + a) | 0; s.h[1] = (s.h[1] + bb) | 0; s.h[2] = (s.h[2] + c) | 0; s.h[3] = (s.h[3] + d) | 0; s.h[4] = (s.h[4] + e) | 0;
}
function sha1Update(s, d) {
  let i = 0; s.len += d.length;
  if (s.bl) { while (s.bl < 64 && i < d.length) s.buf[s.bl++] = d[i++]; if (s.bl === 64) { sha1Block(s, s.buf, 0); s.bl = 0 } }
  for (; i + 64 <= d.length; i += 64) sha1Block(s, d, i);
  while (i < d.length) s.buf[s.bl++] = d[i++];
}
function sha1Final(s) {
  const bits = s.len * 8; const pad = new Uint8Array(((s.bl < 56 ? 56 : 120) - s.bl) + 8); pad[0] = 0x80;
  const hi = Math.floor(bits / 2 ** 32), lo = bits >>> 0, n = pad.length;
  pad[n - 8] = hi >>> 24; pad[n - 7] = hi >>> 16; pad[n - 6] = hi >>> 8; pad[n - 5] = hi; pad[n - 4] = lo >>> 24; pad[n - 3] = lo >>> 16; pad[n - 2] = lo >>> 8; pad[n - 1] = lo;
  sha1Update(s, pad); return s.h.map(x => (x >>> 0).toString(16).padStart(8, '0')).join('');
}
async function sha1Of(v) {
  const s = sha1Init();
  if (v instanceof Blob) { for (let o = 0; o < v.size; o += 8 << 20) sha1Update(s, new Uint8Array(await v.slice(o, o + (8 << 20)).arrayBuffer())) }
  else sha1Update(s, typeof v === 'string' ? enc.encode(v) : v);
  return sha1Final(s);
}

/* ---------- публикация на GitHub Pages прямо из браузера (телефон) ---------- */
const GH = {
  token: () => LS.get('ghtoken', ''),
  repo() {
    const owner = location.host.split('.')[0]; const seg = location.pathname.split('/').filter(Boolean)[0];
    return LS.get('ghrepo', '') || (owner + '/' + (seg && !/\.\w+$/.test(seg) ? seg : owner + '.github.io'));
  },
  async api(path, opts = {}) {
    const url = path.startsWith('https://') ? path : 'https://api.github.com' + path;
    const r = await fetch(url, { ...opts, headers: { Authorization: 'Bearer ' + GH.token(), Accept: 'application/vnd.github+json', ...(opts.headers || {}) } });
    if (!r.ok) throw new Error('GitHub ' + r.status + ': ' + (await r.text()).slice(0, 200));
    const t = await r.text(); return t ? JSON.parse(t) : null;
  },
  async check() { await GH.api('/repos/' + GH.repo()) },
  async b64(v) {
    const buf = v instanceof Blob ? new Uint8Array(await v.arrayBuffer()) : (typeof v === 'string' ? enc.encode(v) : new Uint8Array(v.buffer ? v.buffer.slice(v.byteOffset || 0, (v.byteOffset || 0) + v.byteLength) : v));
    let out = ''; for (let i = 0; i < buf.length; i += 0x8000) out += String.fromCharCode.apply(null, buf.subarray(i, i + 0x8000));
    return btoa(out);
  },
  b64blob(v) {
    const blob = v instanceof Blob ? v : new Blob([typeof v === 'string' ? enc.encode(v) : v]);
    return new Promise((ok, no) => { const r = new FileReader(); r.onload = () => { const s = r.result; ok(s.slice(s.indexOf(',') + 1)) }; r.onerror = () => no(r.error || new Error('не удалось прочитать файл')); r.readAsDataURL(blob) });
  },
  async blob(v) {
    const R = '/repos/' + GH.repo();
    let b64 = await GH.b64blob(v);
    const body = new Blob(['{"encoding":"base64","content":"', b64, '"}'], { type: 'application/json' }); b64 = null;
    return (await GH.api(R + '/git/blobs', { method: 'POST', body })).sha;
  },
  async bigUpload(file, log) {  // видео > 95 МБ — как файл релиза (до 2 ГБ)
    const R = '/repos/' + GH.repo();
    let rel; try { rel = await GH.api(R + '/releases/tags/media') } catch { rel = await GH.api(R + '/releases', { method: 'POST', body: JSON.stringify({ tag_name: 'media', name: 'media' }) }) }
    log('Загружаю большое видео… не закрывай страницу');
    const name = rid() + ((file.name.match(/\.\w+$/) || ['.mp4'])[0].toLowerCase());
    const a = await GH.api(`https://uploads.github.com${R}/releases/${rel.id}/assets?name=${name}`, { method: 'POST', headers: { 'Content-Type': 'application/octet-stream' }, body: file });
    return a.browser_download_url;
  },
  async publish(log) {
    const R = '/repos/' + GH.repo();
    log('Подключаюсь…');
    const ref = await GH.api(R + '/git/ref/heads/main'); const head = await GH.api(R + '/git/commits/' + ref.object.sha);
    const tree = []; let k = 0;
    const snap = [...IO.pending], gone = [...IO.removed];
    for (const [p, v] of snap) {
      log(`Загружаю ${++k}/${snap.length}${(v.size || v.length || 0) > 20e6 ? ' (большой файл, подожди…)' : ''}`);
      let sha = IO.sha.get(p); if (!sha) { sha = await GH.blob(v); IO.sha.set(p, sha) }
      tree.push({ path: p, mode: '100644', type: 'blob', sha });
    }
    for (const p of gone) tree.push({ path: p, mode: '100644', type: 'blob', sha: null });
    log('Публикую…');
    const t = await GH.api(R + '/git/trees', { method: 'POST', body: JSON.stringify({ base_tree: head.tree.sha, tree }) });
    const c = await GH.api(R + '/git/commits', { method: 'POST', body: JSON.stringify({ message: 'update', tree: t.sha, parents: [head.sha] }) });
    await GH.api(R + '/git/refs/heads/main', { method: 'PATCH', body: JSON.stringify({ sha: c.sha }) });
    for (let i = 0; i < 20; i++) {
      await new Promise(r => setTimeout(r, 4000));
      try { const b = await GH.api(R + '/pages/builds/latest'); if (b.commit === c.sha && b.status === 'built') break; if (b.commit === c.sha && b.status === 'errored') throw new Error('ошибка сборки'); } catch (e) { if (/сборки/.test(e.message)) throw e }
      log('Сайт обновляется… (до минуты)');
    }
    for (const [p, v] of snap) if (IO.pending.get(p) === v) { IO.pending.delete(p); IO.sha.delete(p) } for (const p of gone) IO.removed.delete(p);
  },
};
const NF = GH;

/* ---------- криптография ---------- */
const norm = p => p.normalize('NFC').trim().toLowerCase().replace(/ё/g, 'е');
async function kek(pass, salt) {
  const base = await crypto.subtle.importKey('raw', enc.encode(norm(pass)), 'PBKDF2', false, ['deriveKey']);
  return crypto.subtle.deriveKey({ name: 'PBKDF2', salt, iterations: 250000, hash: 'SHA-256' }, base, { name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']);
}
async function seal(key, bytes) {
  const iv = rnd(12); const ct = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, key, bytes));
  const out = new Uint8Array(12 + ct.length); out.set(iv); out.set(ct, 12); return out;
}
async function open(key, buf) {
  const u = new Uint8Array(buf);
  return crypto.subtle.decrypt({ name: 'AES-GCM', iv: u.slice(0, 12) }, key, u.slice(12));
}
const importDek = raw => crypto.subtle.importKey('raw', raw, 'AES-GCM', true, ['encrypt', 'decrypt']);
async function unwrap(pass, salt, wrapped) {
  const k = await kek(pass, b64.from(salt));
  return importDek(await open(k, b64.from(wrapped)));
}
async function wrap(pass, dek) {
  const salt = rnd(16); const k = await kek(pass, salt);
  const raw = await crypto.subtle.exportKey('raw', dek);
  return { salt: b64.to(salt), key: b64.to(await seal(k, raw)) };
}

/* ---------- состояние ---------- */
const S = { cfg: null, dek: null, dek18: null, data: null, d18: null, preview: false, urls: new Map() };

async function mediaURL(m, adult) {
  if (!m || !m.f) return null;
  const ck = m.f; if (S.urls.has(ck)) return S.urls.get(ck);
  let url;
  if (m.raw) url = (IO.dir || IO.pending.has(m.f)) ? URL.createObjectURL(await IO.file(m.f)) : m.f;
  else {
    const key = adult ? S.dek18 : S.dek;
    const buf = await open(key, await IO.get(m.f));
    url = URL.createObjectURL(new Blob([buf], { type: m.mime || (m.k === 'vid' ? 'video/mp4' : 'image/jpeg') }));
  }
  S.urls.set(ck, url); return url;
}
function mediaEl(m, adult, opts = {}) {
  const isV = m.k === 'vid';
  const el = isV ? E('video', { playsinline: true, controls: opts.controls !== false, preload: 'metadata', ...(opts.auto ? { autoplay: true, muted: true, loop: true } : {}) }) : E('img', { alt: '' });
  if (isV && opts.auto) el.muted = true;
  mediaURL(m, adult).then(u => { if (u) el.src = u }).catch(() => { el.replaceWith(E('div', { class: 'cap' }, '⚠ не удалось открыть файл')) });
  return el;
}

/* ---------- даты ---------- */
function dayDate(n) { const [y, m, d] = S.data.settings.start.split('-').map(Number); return new Date(y, m - 1, d + n - 1) }
const MONTHS = ['января', 'февраля', 'марта', 'апреля', 'мая', 'июня', 'июля', 'августа', 'сентября', 'октября', 'ноября', 'декабря'];
const fmt = dt => dt.getDate() + ' ' + MONTHS[dt.getMonth()];
function dayState(n) {
  const d = S.data.days[n - 1];
  if (S.preview) return 'open';
  if (d.soon) return 'soon';
  if (S.data.settings.lockByDate && new Date() < dayDate(n)) return 'locked';
  return 'open';
}

/* ---------- лепестки ---------- */
let petalTimer;
function petals(on) {
  clearInterval(petalTimer); document.querySelectorAll('.petal').forEach(p => p.remove());
  if (!on) return;
  petalTimer = setInterval(() => {
    if (document.querySelectorAll('.petal').length > 14) return;
    const p = E('div', { class: 'petal', style: `left:${Math.random() * 100}vw;animation-duration:${7 + Math.random() * 6}s;transform:scale(${.6 + Math.random() * .7})` });
    document.body.append(p); p.addEventListener('animationend', () => p.remove());
  }, 900);
}

/* ================= ВХОД ================= */
async function boot() {
  const q = new URLSearchParams(location.search);
  if (q.has('edit')) return Editor.start();
  try { if (!window.crypto || !crypto.subtle) { app.append(E('div', { class: 'center' }, 'Открой ссылку через https:// (защищённое соединение)')); return }
    S.cfg = JSON.parse(dec.decode(await IO.get('config.json'))) } catch { app.append(E('div', { class: 'center' }, 'Не найден config.json')); return }
  showLogin();
}
function bg(url, shade) { return `background-image:${shade ? shade + ',' : ''}url(${url})` }

function showLogin() {
  petals(false); app.className = ''; app.innerHTML = '';
  const t = S.cfg.public || {};
  const inp = E('input', { class: 'pw', type: 'password', placeholder: 'пароль', autocomplete: 'current-password' });
  const btn = E('button', { class: 'btn' }, 'Сломать печать');
  const go = async () => {
    btn.disabled = true; btn.textContent = 'Открываю…';
    try {
      S.dek = await unwrap(inp.value, S.cfg.salt, S.cfg.key);
      S.data = JSON.parse(dec.decode(await open(S.dek, await IO.get('data.enc'))));
      LS.set('pw', inp.value);
      afterLogin();
    } catch (e) { console.error(e); btn.disabled = false; btn.textContent = 'Сломать печать'; toast('Неверный пароль 💔'); inp.select() }
  };
  btn.onclick = go; inp.onkeydown = e => { if (e.key === 'Enter') go() };
  app.append(E('div', { class: 'full', style: bg('assets/c15.jpg', 'radial-gradient(ellipse at center,rgba(42,5,12,.55),rgba(42,5,12,.25) 70%)') },
    E('div', { class: 'center rise' }, E('div', { class: 'frame' },
      E('div', { class: 'seal', style: 'width:56px;height:56px;font-size:29px;margin-bottom:12px' }, (t.initial || 'Д')),
      E('div', { class: 'h1' }, t.title || 'Для тебя'),
      E('div', { class: 'sub' }, t.subtitle || ''),
      E('p', { class: 'script', style: 'font-size:19px;margin:16px 0 12px;color:#f3d9d0' }, t.loginHint || 'Введи пароль'),
      inp, btn))));
  const saved = LS.get('pw'); if (saved) { inp.value = saved; }
  // рамка формы закрывает нарисованную рамку на фоне (c15: 1080×1800, рамка 285,350–795,1210)
  const fit = () => {
    const box = app.querySelector('.full'), fr = app.querySelector('.frame'); if (!box || !fr) return;
    const W = box.clientWidth, H = box.clientHeight, k = Math.max(W / 1080, H / 1800), oy = (H - 1800 * k) / 2;
    const top = oy + 350 * k - 18, bot = oy + 1210 * k + 18;
    fr.parentElement.style.cssText = `margin:0;padding:${Math.max(16, top)}px 16px 24px`;
    fr.style.minHeight = Math.max(0, bot - Math.max(16, top)) + 'px';
  };
  fit(); window.onresize = fit;
}
if (/[?&](me|edit)\b/.test(location.search)) LS.set('me', true);  // это телефон Ангелины — о её визитах не сообщаем
async function ping(title, message) {
  try {
    if (LS.get('me') || !S.data || !S.data.settings.ntfy) return;
    const st = S.data.settings; const msg = { topic: st.ntfy, title, message, priority: 3 };
    if (st.email) msg.email = st.email;
    let r = await fetch('https://ntfy.sh/', { method: 'POST', body: JSON.stringify(msg) });
    if (!r.ok && msg.email) { delete msg.email; await fetch('https://ntfy.sh/', { method: 'POST', body: JSON.stringify(msg) }) }
  } catch {}
}
function afterLogin() {
  try { if (!sessionStorage.getItem('adv_pinged')) { sessionStorage.setItem('adv_pinged', '1'); ping('🎄 Денис открыл календарь', 'Он только что вошёл в календарь (' + new Date().toLocaleString('ru-RU', { timeZone: 'Europe/Moscow' }) + ' мск)') } } catch {}
  if (!LS.get('storySeen') && S.data.story && S.data.story.slides.length) Story.play(true); else showGrid();
}

/* ================= 18+ ================= */
async function unlock18(pass) {
  S.dek18 = await unwrap(pass, S.cfg.salt18, S.cfg.key18);
  S.d18 = JSON.parse(dec.decode(await open(S.dek18, await IO.get('data18.enc'))));
  LS.set('pw18', pass);
}
async function tryAuto18() { const p = LS.get('pw18'); if (p && !S.d18) { try { await unlock18(p) } catch { LS.set('pw18', null) } } return !!S.d18 }
function gate18(onOk, onCancel, bgUrl) {
  app.innerHTML = ''; petals(false); window.scrollTo(0, 0);
  const inp = E('input', { class: 'pw', type: 'password', placeholder: 'второй пароль', style: 'border-color:#c8283c' });
  const btn = E('button', { class: 'btn red' }, 'Сломать печать');
  const go = async () => { btn.disabled = true; try { await unlock18(inp.value); onOk() } catch { btn.disabled = false; toast('Не тот пароль 😈') } };
  btn.onclick = go; inp.onkeydown = e => { if (e.key === 'Enter') go() };
  app.append(E('div', { class: 'full', style: bg(bgUrl || 'assets/c21.jpg', 'linear-gradient(180deg,rgba(0,0,0,.1) 30%,rgba(0,0,0,.92) 60%)') + ';background-color:#000' },
    E('div', { class: 'bar' }, E('button', { class: 'pill', onclick: onCancel }, '← назад'), E('span', { class: 'pill hot' }, '18+')),
    E('div', { class: 'center rise', style: 'margin-top:auto;margin-bottom:84px' },
      E('div', { class: 'h1' }, 'Мой господин'),
      E('div', { class: 'sub', style: 'color:#d48a95' }, 'это только для тебя одного'),
      E('p', { class: 'script', style: 'font-size:20px;margin:16px 0 12px;color:#f0c9c9' }, 'Убедись, что рядом никого нет, и введи второй пароль'),
      inp, btn)));
}

/* ================= СЛАЙД-ШОУ ================= */
const Story = {
  async play(first) {
    petals(false);
    const st = S.data.story; await tryAuto18();
    // собрать слайды: интро, фото, финал
    const slides = [{ kind: 'intro' }];
    for (const s of st.slides) {
      if (s.adult) {
        if (!S.d18 && s.filled) slides.push({ kind: 'lock', s });
        else if (S.d18) { const a = S.d18.story[s.id]; if (a && (a.media.length || S.preview)) slides.push({ kind: 'photo', s: { ...s, ...a }, adult: true }) }
      } else if (s.media.length || S.preview) slides.push({ kind: 'photo', s });
    }
    slides.push({ kind: 'outro' });
    let i = 0, timer, music;
    const wrapEl = E('div', { class: 'story' }); document.body.append(wrapEl);
    if (st.music && st.music.f) {
      music = E('audio', { loop: true }); mediaURL(st.music, false).then(u => { music.src = u; music.play().catch(() => {}) });
    }
    const done = () => { clearTimeout(timer); if (music) music.pause(); wrapEl.querySelectorAll('audio,video').forEach(x => { try { x.pause() } catch {} }); wrapEl.remove(); LS.set('storySeen', true); showGrid() };
    const prog = E('div', { class: 'prog' }, slides.map(() => E('i', {}, E('b'))));
    const show = () => {
      clearTimeout(timer);
      wrapEl.querySelectorAll('audio,video').forEach(x => { try { x.pause() } catch {} });
      [...wrapEl.querySelectorAll('.media,.txt,.center,.full,.snd')].forEach(e => e.remove());
      [...prog.children].forEach((p, k) => { p.className = k < i ? 'done' : ''; p.firstChild.style.transition = 'none'; p.firstChild.style.width = k < i ? '100%' : '0' });
      const sl = slides[i];
      if (sl.kind === 'intro' || sl.kind === 'outro') {
        const isI = sl.kind === 'intro';
        wrapEl.append(E('div', { class: 'full', style: bg('assets/c16.jpg', 'linear-gradient(rgba(42,5,12,.82),rgba(42,5,12,.9))') + ';position:absolute;inset:0' },
          E('div', { class: 'center' },
            E('p', { class: 'it gold rise', style: 'font-size:20px' }, isI ? st.intro : ''),
            E('div', { class: 'h1 rise', style: 'animation-delay:.6s;font-size:36px;margin:14px 0 26px' }, isI ? st.intro2 : st.outro),
            E('button', { class: 'btn rise', style: 'animation-delay:1.3s;position:relative;z-index:6', onclick: e => { e.stopPropagation(); isI ? next() : done() } }, isI ? 'Вспомнить →' : st.outroBtn),
            isI && !first ? null : null)));
        return;
      }
      if (sl.kind === 'lock') {
        wrapEl.append(E('div', { class: 'full', style: bg('assets/c21.jpg', 'linear-gradient(rgba(0,0,0,.3),rgba(0,0,0,.9))') + ';position:absolute;inset:0' },
          E('div', { class: 'center' },
            E('div', { class: 'h1', style: 'font-size:34px' }, 'Это воспоминание — 18+ 😈'),
            E('p', { class: 'it', style: 'color:#d48a95;margin:10px 0 18px;font-size:18px' }, 'Введи второй пароль, чтобы увидеть'),
            E('button', { class: 'btn red', style: 'position:relative;z-index:6', onclick: e => { e.stopPropagation(); askPw() } }, 'Ввести пароль'),
            E('button', { class: 'btn ghost', style: 'position:relative;z-index:6', onclick: e => { e.stopPropagation(); next() } }, 'Пропустить'))));
        return;
      }
      const s = sl.s; const ms = s.media || [];
      const mBox = E('div', { class: 'media fade' + (ms.length > 1 ? ' multi' : '') });
      if (!ms.length) mBox.append(E('div', { class: 'cap' }, '[пустой слот — добавь фото в редакторе]'));
      const am = ms.find(m => m.k === 'aud'); let av = null, sndBtn = null;
      if (am) {
        mBox.style.cssText = bg(s.bg || 'assets/c16.jpg', 'linear-gradient(rgba(42,5,12,.45),rgba(42,5,12,.88))') + ';background-size:cover;background-position:center';
        av = E('audio', { preload: 'auto' });
        const pb = E('button', { class: 'btn', style: 'position:relative;z-index:6;min-width:170px', onclick: e => { e.stopPropagation(); if (av.paused) av.play().catch(() => {}); else av.pause() } }, '▶ Слушать');
        av.onplay = () => pb.textContent = '❚❚ Пауза'; av.onpause = () => pb.textContent = '▶ Слушать';
        mBox.append(E('div', { class: 'center', style: 'margin-bottom:30vh' }, E('div', { style: 'font-size:60px;margin-bottom:16px' }, '🎧'), pb), av);
        mediaURL(am, sl.adult).then(u => { av.src = u; av.play().catch(() => {}) });
      } else ms.forEach(m => { const el = mediaEl(m, sl.adult, { controls: false, auto: true }); mBox.append(el); if (m.k === 'vid' && !av) av = el });
      if (av && av.tagName === 'VIDEO') {
        av.loop = false;
        sndBtn = E('button', { class: 'snd', onclick: e => { e.stopPropagation(); av.muted = !av.muted; sndBtn.textContent = av.muted ? '🔇' : '🔊'; if (!av.muted) av.play().catch(() => {}) } }, '🔇');
      }
      wrapEl.append(mBox, E('div', { class: 'txt' }, s.date ? E('div', { class: 'date rise' }, s.date) : null, E('div', { class: 'c rise', style: 'animation-delay:.3s' }, s.cap || '')));
      if (sndBtn) wrapEl.append(sndBtn);
      // авто-переход: по длине текста; видео и аудио — по длительности
      const base = 6000 + Math.min(14000, (s.cap || '').length * 55);
      const bar = prog.children[i].firstChild;
      if (av) {
        const me = i; av.classList.add('cur');
        const go = () => { if (i !== me || !isFinite(av.duration)) return; bar.style.transition = 'none'; bar.style.width = (100 * av.currentTime / av.duration) + '%' };
        av.ontimeupdate = go; av.onended = () => { if (i === me) next() };
        timer = setTimeout(() => { if (i === me && (av.paused && av.currentTime === 0)) { /* не стартовало — ждём нажатия */ } }, 100);
      } else {
        requestAnimationFrame(() => { bar.style.transition = `width ${base}ms linear`; bar.style.width = '100%' });
        timer = setTimeout(next, base);
      }
    };
    const askPw = () => {
      const p = prompt('Второй пароль 😈'); if (!p) return;
      unlock18(p).then(() => { wrapEl.remove(); if (music) music.pause(); Story.play(first) }).catch(() => toast('Не тот пароль'));
    };
    const next = () => { if (i < slides.length - 1) { i++; show() } else done() };
    const prev = () => { if (i > 0) { i--; show() } };
    wrapEl.append(prog,
      E('div', { class: 'tapL', onclick: prev }), E('div', { class: 'tapR', onclick: next }),
      E('button', { class: 'close', title: 'Пропустить', onclick: done }, '✕'));
    show();
  },
};

/* ================= СЕТКА ================= */
function showGrid() {
  app.className = ''; app.innerHTML = ''; window.scrollTo(0, 0); petals(true);
  const st = S.data.settings; const opened = LS.get('opened', []);
  const g = E('div', { class: 'grid' });
  S.data.days.forEach((d, k) => {
    const n = k + 1, state = dayState(n), o = opened.includes(n) && state === 'open';
    const env = E('div', { class: 'env' + (d.adult ? ' lace' : '') + (o ? ' open' : '') + (state !== 'open' ? ' locked' : '') },
      o ? E('div', { class: 'note' }, n) : null, E('div', { class: 'seal' + (d.adult ? ' blk' : '') }, state === 'open' ? n : '🔒'));
    const lbl = state === 'soon' ? 'скоро ✨' : (d.adult ? '18+ · ' : '') + fmt(dayDate(n));
    g.append(E('div', { onclick: () => openDay(n) }, env, E('div', { class: 'lbl' }, lbl)));
  });
  const n = S.data.days.filter((d, k) => opened.includes(k + 1)).length;
  app.append(E('div', { class: 'full', style: bg('assets/c16.jpg', 'linear-gradient(180deg,rgba(42,5,12,.92),rgba(42,5,12,.8) 40%,rgba(42,5,12,.9))') + ';background-attachment:fixed' },
    E('div', { class: 'bar' },
      E('button', { class: 'pill', onclick: () => Story.play(false) }, '▶ наш год'),
      E('span', { class: 'pill' }, `вскрыто ${n} из 31`)),
    E('div', { style: 'padding:4px 18px 14px' },
      E('div', { class: 'h1 rise' }, st.gridTitle || ''),
      E('div', { class: 'sub' }, (st.gridSub || '') + ' · одно письмо в день')),
    g,
    S.preview ? E('div', { style: 'padding:0 16px 30px' }, E('button', { class: 'btn ghost', onclick: () => Editor.back() }, '← вернуться в редактор')) : null));
}

/* ================= ДЕНЬ ================= */
async function openDay(n) {
  const d = S.data.days[n - 1]; const state = dayState(n);
  if (state === 'soon') return toast('Это окошко ещё готовится ✨ Скоро!');
  if (state === 'locked') return toast(`Терпение 😉 Это письмо откроется ${fmt(dayDate(n))}`);
  { const seen = LS.get('dpinged', []); if (!seen.includes(n)) { LS.set('dpinged', [...seen, n]); ping('✨ Денис открыл окошко ' + n, '«' + d.title + '»') } }
  petals(false); app.innerHTML = ''; window.scrollTo(0, 0);
  const coverUrl = d.coverMedia ? null : 'assets/' + d.cover;
  const cov = E('div', { class: 'full', style: (coverUrl ? bg(coverUrl, d.adult ? 'linear-gradient(180deg,rgba(0,0,0,.15) 30%,rgba(0,0,0,.9) 70%)' : 'linear-gradient(180deg,rgba(42,5,12,.25),rgba(42,5,12,.15) 40%,rgba(42,5,12,.92) 75%)') : '') + ';background-color:#000' },
    E('div', { class: 'bar' }, E('button', { class: 'pill', onclick: showGrid }, '← все письма'), E('span', { class: 'pill' + (d.adult ? ' hot' : '') }, `письмо ${n}` + (d.adult ? ' · 18+' : ''))),
    E('div', { class: 'center', style: 'margin-top:auto;margin-bottom:84px' },
      E('div', { class: 'seal' + (d.adult ? ' blk' : '') + ' rise', style: 'width:54px;height:54px;font-size:26px;margin-bottom:14px' }, n),
      E('div', { class: 'h1 rise', style: 'animation-delay:.2s' }, d.title),
      E('div', { class: 'sub rise', style: 'animation-delay:.5s;font-size:19px;line-height:1.35' }, d.phrase || ''),
      E('button', { class: 'btn rise' + (d.adult ? ' red' : ''), style: 'animation-delay:.9s;margin-top:22px', onclick: () => go() }, 'Открыть письмо')));
  if (d.coverMedia) mediaURL(d.coverMedia, false).then(u => { const im = new Image(); im.onload = () => { const h = Math.min(100, cov.clientWidth * im.naturalHeight / im.naturalWidth / (cov.clientHeight || 1) * 100); Object.assign(cov.style, { backgroundImage: `linear-gradient(180deg,rgba(0,0,0,0) ${Math.max(0, h - 18)}%,#000 ${h}%),url(${u})`, backgroundSize: '100% 100%,100% auto', backgroundPosition: 'top', backgroundRepeat: 'no-repeat' }) }; im.src = u });
  app.append(cov);
  const go = async () => {
    const op = LS.get('opened', []); if (!op.includes(n)) { op.push(n); LS.set('opened', op) }
    if (d.adult) { await tryAuto18(); if (!S.d18) return gate18(() => renderDay(n), () => openDay(n), coverUrl); }
    renderDay(n);
  };
}
function renderDay(n) {
  const d = S.data.days[n - 1]; app.innerHTML = ''; window.scrollTo(0, 0);
  const blocks = d.adult ? ((S.d18.days[n] || {}).blocks || []) : d.blocks;
  const page = E('div', { class: 'page' });
  blocks.forEach((b, k) => { try { page.append(Blocks[b.t](b, { n, k, adult: d.adult })) } catch (e) { console.error(e) } });
  page.append(E('button', { class: 'btn ghost', style: 'margin-top:28px', onclick: showGrid }, '← ко всем письмам'));
  app.append(E('div', { style: d.adult ? 'background:#0b0306;min-height:100vh' : 'min-height:100vh;background:radial-gradient(ellipse at top,#6b1426,#2a050c 60%)' },
    E('div', { class: 'bar' }, E('button', { class: 'pill', onclick: showGrid }, '← все письма'), E('span', { class: 'pill' + (d.adult ? ' hot' : '') }, `письмо ${n}`)),
    E('div', { style: 'padding:6px 16px 0' }, E('div', { class: 'h1 rise', style: 'font-size:36px' }, d.title)),
    page));
}

/* ---------- блоки ---------- */
const Blocks = {
  text(b) { return E('div', { class: 'paper rise' }, E('div', { class: 'letter' }, b.v)) },
  link(b) {
    if (!b.url) return E('div', {}, S.preview ? E('div', { class: 'cap', style: 'opacity:.6' }, '[ссылка не добавлена]') : null);
    return E('div', { class: 'rise', style: 'text-align:center;margin:18px 0' }, b.label ? E('p', { class: 'cap' }, b.label) : null,
      E('a', { class: 'btn red', href: b.url, target: '_blank', rel: 'noopener', style: 'text-decoration:none' }, b.btn || 'Смотреть 🔥'));
  },
  gallery(b) {
    return E('div', {}, b.items.map(([src, t], j) => E('div', { class: 'rise', style: 'margin:26px 0' },
      E('img', { src: 'assets/' + src, loading: 'lazy', style: 'width:100%;border-radius:10px;box-shadow:0 8px 26px rgba(0,0,0,.55);display:block' }),
      E('p', { class: 'cap', style: 'font-size:23px;line-height:1.3;margin-top:14px' }, t))));
  },
  deck(b) {
    if (!document.getElementById('dkcss')) document.head.append(E('style', { id: 'dkcss' }, `
.dk{position:relative;border-radius:18px;overflow:hidden;aspect-ratio:1080/1920;box-shadow:0 10px 40px rgba(0,0,0,.5);margin:6px 0 10px;background:#140306}
.dks{position:absolute;inset:0;background-size:100% 100%;animation:dkin .6s cubic-bezier(.2,.8,.2,1)}
@keyframes dkin{from{opacity:0;transform:scale(1.04)}to{opacity:1;transform:none}}
.dkbox{position:absolute;display:flex;flex-direction:column;justify-content:center;text-align:center;animation:qup .7s .15s both cubic-bezier(.2,.8,.2,1)}
@keyframes qup{from{opacity:0;transform:translateY(30px) scale(.97)}to{opacity:1;transform:none}}
.dkttl{font-family:Marck,cursive;font-size:30px;color:#1a1a1a;margin-bottom:14px;line-height:1.2}
.dktxt{font-size:19px;line-height:1.45;color:#2a2a2a;white-space:pre-line}
.dkph{position:absolute;left:0;right:0;top:0;height:72%;background-size:cover;background-position:center top}
.dkph:after{content:'';position:absolute;inset:0;background:linear-gradient(180deg,transparent 60%,#140306)}
.dknav{display:flex;align-items:center;gap:10px;margin:0 0 16px}.dknav button{border-radius:999px;padding:11px 18px;font:inherit;font-size:17px;border:1px solid rgba(227,192,122,.6);background:transparent;color:#f3dcae}
.dknav button.go{flex:1;background:linear-gradient(135deg,#a3202f,#c23a47);border-color:transparent;color:#fff}
.dkdots{display:flex;justify-content:center;gap:5px;margin:-4px 0 14px}.dkdots i{width:6px;height:6px;border-radius:50%;background:rgba(255,255,255,.25)}.dkdots i.on{background:#e3c07a}`));
    const box = E('div'), dk = E('div', { class: 'dk' }), nav = E('div', { class: 'dknav' }), dots = E('div', { class: 'dkdots' });
    box.append(dk, nav, dots);
    const show = j => {
      const sl = b.slides[j]; dk.innerHTML = '';
      const L = sl.box || [14, 12, 72, 76];
      const bx = E('div', { class: 'dkbox', style: `left:${L[0]}%;top:${L[1]}%;width:${L[2]}%;height:${L[3]}%` });
      if (sl.photo) { dk.append(E('div', { class: 'dks', style: 'background:#140306' }, E('div', { class: 'dkph', style: `background-image:url(assets/${sl.photo})` }))); }
      else dk.append(E('div', { class: 'dks', style: `background-image:url(assets/${sl.bg})` }));
      if (sl.ttl) bx.append(E('div', { class: 'dkttl', style: sl.ttlStyle || '' }, sl.ttl));
      if (sl.txt) bx.append(E('div', { class: 'dktxt', style: sl.txtStyle || '' }, sl.txt));
      dk.append(bx);
      nav.innerHTML = ''; const back = E('button', { onclick: () => show(j - 1) }, '←'); if (!j) back.style.visibility = 'hidden';
      const last = j === b.slides.length - 1;
      nav.append(back, E('button', { class: 'go', onclick: () => last ? box.nextElementSibling && box.nextElementSibling.scrollIntoView({ behavior: 'smooth' }) : show(j + 1) }, last ? (b.end || 'Выбрал? 😈') : (sl.btn || 'Дальше →')));
      dots.innerHTML = ''; b.slides.forEach((_, k) => dots.append(E('i', { class: k === j ? 'on' : '' })));
    };
    show(0); return box;
  },
  image(b) { return E('img', { src: b.src, style: 'width:100%;border-radius:8px;margin:14px 0;box-shadow:0 6px 20px rgba(0,0,0,.5)' }) },
  media(b, c) {
    const ms = b.media || []; const box = E('div');
    if (!ms.length) { if (S.preview) box.append(E('div', { class: 'cap', style: 'opacity:.6' }, `[${b.slots || 1} пустых слота — добавь в редакторе]`)); return box }
    if (b.one && ms.length > 1) {
      if (!document.getElementById('crcss')) document.head.append(E('style', { id: 'crcss' }, `.crs{display:flex;overflow-x:auto;scroll-snap-type:x mandatory;gap:0;margin:14px 0 6px;scrollbar-width:none;-webkit-overflow-scrolling:touch}.crs::-webkit-scrollbar{display:none}.crs>div{flex:0 0 100%;scroll-snap-align:center;display:flex;align-items:center;justify-content:center}.crs img,.crs video{max-width:100%;max-height:72vh;border-radius:8px;display:block;box-shadow:0 6px 20px rgba(0,0,0,.5);background:#000}.crn{display:flex;align-items:center;justify-content:center;gap:18px;margin:4px 0 10px}.crn button{background:none;border:1px solid rgba(255,255,255,.35);color:inherit;border-radius:50%;width:44px;height:44px;font-size:20px}.crn button:disabled{opacity:.25}.crn span{min-width:64px;text-align:center;opacity:.8;font-size:15px}`));
      const sc = E('div', { class: 'crs' }, ms.map(m => E('div', {}, mediaEl(m, c.adult))));
      const cnt = E('span'), pv = E('button', { onclick: () => go(-1) }, '←'), nx = E('button', { onclick: () => go(1) }, '→');
      const cur = () => Math.round(sc.scrollLeft / (sc.clientWidth || 1));
      const upd = () => { const j = cur(); cnt.textContent = (j + 1) + ' / ' + ms.length; pv.disabled = j === 0; nx.disabled = j === ms.length - 1 };
      const go = d => { sc.querySelectorAll('video').forEach(v => v.pause()); sc.scrollTo({ left: (cur() + d) * sc.clientWidth, behavior: 'smooth' }) };
      sc.addEventListener('scroll', () => { clearTimeout(sc._t); sc._t = setTimeout(upd, 60) }); upd();
      box.append(sc, E('div', { class: 'crn' }, pv, cnt, nx)); if (b.cap) box.append(E('div', { class: 'cap' }, b.cap));
      return box;
    }
    const g = E('div', { class: 'mgrid n' + Math.min(ms.length, 4) });
    ms.forEach(m => g.append(mediaEl(m, c.adult)));
    box.append(g); if (b.cap) box.append(E('div', { class: 'cap' }, b.cap));
    return box;
  },
  list(b) { return E('div', { class: 'paper list' }, b.items.map(t => E('p', {}, t))) },
  cards(b, c) {
    const items = b.items; let idx = 0, shown = [];
    const num = E('div', { class: 'num' }), txt = E('div', { class: 'txt' }), ttl = E('div', { class: 'ttl' }, b.title || '');
    const card = E('div', { class: 'paper card' }, num, ttl, txt);
    const btn = E('button', { class: 'btn' });
    let revealed = false;
    const render = () => {
      const raw = items[idx]; num.textContent = `карточка ${idx + 1} из ${items.length}`;
      if (b.mode === 'flip') {
        const [q, a] = raw.split(/\n\n— ответ:\s*/);
        txt.textContent = revealed ? (q + '\n\n' + (a ? '— ' + a : '')) : q;
        btn.textContent = revealed ? 'Следующий вопрос →' : 'Показать ответ';
      } else { txt.textContent = raw; btn.textContent = b.mode === 'random' ? 'Вытянуть ещё' : b.mode === 'wheel' ? 'Крутить колесо 🎡' : 'Дальше →' }
    };
    const flipTo = (f) => { card.classList.add('flip'); setTimeout(() => { f(); render(); card.classList.remove('flip') }, 300) };
    btn.onclick = () => {
      if (b.mode === 'flip') { if (!revealed) { revealed = true; render(); return } revealed = false; flipTo(() => idx = (idx + 1) % items.length); return }
      if (b.mode === 'random' || b.mode === 'wheel') {
        if (shown.length >= items.length) shown = [];
        let j; do { j = Math.floor(Math.random() * items.length) } while ((shown.includes(j) || j === idx) && items.length > 1 && shown.length < items.length - 1);
        shown.push(j);
        if (b.mode === 'wheel') {
          let spins = 0; btn.disabled = true;
          const iv = setInterval(() => { idx = Math.floor(Math.random() * items.length); render(); if (++spins > 14) { clearInterval(iv); idx = j; render(); btn.disabled = false; card.classList.add('rise') } }, 90);
          return;
        }
        flipTo(() => idx = j); return;
      }
      flipTo(() => idx = (idx + 1) % items.length);
    };
    if (b.mode === 'wheel') { txt.textContent = '🎡'; num.textContent = ''; btn.textContent = 'Крутить колесо 🎡' } else render();
    return E('div', {}, card, btn);
  },
  coupons(b, c) {
    const key = `coupons_${c.n}_${c.k}`; const used = LS.get(key, []);
    return E('div', {}, b.items.map(([t, d], j) => {
      const cp = E('div', { class: 'coupon rise', style: `animation-delay:${j * .08}s` }, E('div', { class: 'k' }, 'КУПОН · БЕССРОЧНЫЙ'), E('div', { class: 't' }, t), E('div', { class: 'd' }, d));
      const mark = () => cp.append(E('div', { class: 'stamp' }, 'ПОГАШЕН'));
      if (used.includes(j)) mark(); else cp.append(E('button', { onclick: e => { if (!confirm(`Использовать купон «${t}»?`)) return; e.target.remove(); mark(); used.push(j); LS.set(key, used); toast('Купон активирован! Покажи его мне 😘') } }, 'Использовать'));
      return cp;
    }));
  },
  dice(b) {
    const cols = [b.a, b.b, b.c].filter(x => x && x.length);
    const ds = cols.map(() => E('div', { class: 'die' }, '?'));
    const roll = () => ds.forEach((d, k) => { d.classList.remove('roll'); void d.offsetWidth; d.classList.add('roll'); setTimeout(() => d.textContent = cols[k][Math.floor(Math.random() * cols[k].length)], 250) });
    return E('div', { class: 'rise' }, E('div', { class: 'dice' }, ds), E('button', { class: 'btn red', onclick: roll }, 'Бросить кубики 🎲'));
  },
  scratch(b) {
    const inner = E('div', { class: 'paper', style: 'margin:0;min-height:220px' }, E('div', { class: 'letter', style: 'text-align:center' }, b.v));
    const cv = E('canvas'); const box = E('div', { class: 'scratch' }, inner, cv);
    requestAnimationFrame(() => {
      const r = box.getBoundingClientRect(); cv.width = r.width; cv.height = r.height; const x = cv.getContext('2d');
      const gr = x.createLinearGradient(0, 0, r.width, r.height); gr.addColorStop(0, '#b9925a'); gr.addColorStop(.5, '#e3c07a'); gr.addColorStop(1, '#a07840');
      x.fillStyle = gr; x.fillRect(0, 0, r.width, r.height); x.fillStyle = '#5a1520'; x.font = '26px Marck, cursive'; x.textAlign = 'center'; x.fillText('Сотри меня пальцем ✨', r.width / 2, r.height / 2);
      x.globalCompositeOperation = 'destination-out'; let down = false;
      const p = e => { const q = cv.getBoundingClientRect(); x.beginPath(); x.arc(e.clientX - q.left, e.clientY - q.top, 24, 0, 7); x.fill() };
      cv.onpointerdown = e => { down = true; p(e) }; cv.onpointermove = e => down && p(e); window.addEventListener('pointerup', () => down = false);
    });
    return box;
  },
  sealed(b) {
    const until = new Date(b.until + 'T00:00:00');
    if (!S.preview && new Date() < until) return E('div', { class: 'paper', style: 'text-align:center' },
      E('div', { class: 'seal', style: 'width:70px;height:70px;font-size:34px' }, '♥'),
      E('p', { class: 'letter', style: 'margin-top:14px;text-align:center' }, `Это письмо запечатано до ${until.getDate()} ${MONTHS[until.getMonth()]} ${until.getFullYear()} года.\n\nПотерпи 😉`));
    return Blocks.text(b);
  },
  questions(b, c) {
    const key = `ans_${c.n}`; const saved = LS.get(key, {});
    const box = E('div');
    if (b.intro) box.append(E('p', { class: 'it gold', style: 'font-size:18px;text-align:center;margin:8px 0' }, b.intro));
    if (!document.getElementById('qcss')) document.head.append(E('style', { id: 'qcss' }, `
.qdeck{position:relative;border-radius:18px;overflow:hidden;aspect-ratio:1080/1920;box-shadow:0 10px 40px rgba(0,0,0,.5);margin:6px 0 14px;background:#f3e8d6}
.qbg{position:absolute;inset:0;background-size:100% 100%;background-position:center}
.qcard{position:absolute;inset:0;z-index:1;display:flex;flex-direction:column;justify-content:center;padding:22% 11% 9%}
.qin{animation:qup .6s cubic-bezier(.2,.8,.2,1)}
@keyframes qup{from{opacity:0;transform:translateY(30px) scale(.97)}to{opacity:1;transform:none}}
.qnum{font-family:Marck,cursive;color:#8a1c2b;font-size:24px;text-align:center;margin-bottom:10px}
.qtxt{color:#3a0b14;font-size:22px;line-height:1.35;text-align:center;margin:0 0 16px}
.qin textarea{width:100%;box-sizing:border-box;min-height:110px;border-radius:12px;border:1px solid rgba(138,28,43,.45);background:rgba(255,255,255,.75);padding:10px 12px;font:inherit;font-size:17px;color:#3a0b14}
.qnav{display:flex;gap:10px;margin-top:14px}.qnav button{flex:1;border-radius:999px;padding:12px 0;font:inherit;font-size:17px;border:1px solid rgba(138,28,43,.55);background:transparent;color:#8a1c2b}
.qnav button.go{background:linear-gradient(135deg,#8a1c2b,#b02f3d);border-color:transparent;color:#fff}
.qdots{display:flex;justify-content:center;gap:5px;margin-top:12px}.qdots i{width:6px;height:6px;border-radius:50%;background:rgba(138,28,43,.25)}.qdots i.on{background:#8a1c2b}`));
    const BGS = ['qbg.jpg'];
    const off = (c.n * 3) % BGS.length;
    const tas = b.items.map((q, j) => { const t = E('textarea', { placeholder: 'твой ответ…' }); t.value = saved[j] || ''; t.oninput = () => { saved[j] = t.value; LS.set(key, saved) }; return t });
    const deck = E('div', { class: 'qdeck' }); const bgA = E('div', { class: 'qbg' }); const bgB = E('div', { class: 'qbg', style: 'opacity:0' }); const card = E('div', { class: 'qcard' });
    deck.append(bgA, bgB, card); box.append(deck);
    let cur = -1, flip = false;
    const btn = E('button', { class: 'btn' }, 'Отправить ответы 💌');
    const show = j => {
      const url = `url(assets/${BGS[(off + j) % BGS.length]})`;
      if (cur < 0) bgA.style.backgroundImage = url; else { const [on, offEl] = flip ? [bgA, bgB] : [bgB, bgA]; on.style.backgroundImage = url; on.style.opacity = 1; offEl.style.opacity = 0; flip = !flip }
      cur = j; card.innerHTML = ''; const last = j === b.items.length - 1;
      const back = E('button', { onclick: () => show(j - 1) }, '←'); if (j === 0) back.style.visibility = 'hidden';
      const nx = last ? btn : E('button', { class: 'go', onclick: () => show(j + 1) }, 'Дальше →');
      if (last) { btn.className = 'go'; btn.style.cssText = 'flex:2' }
      card.append(E('div', { class: 'qin' }, E('div', { class: 'qnum' }, `Вопрос ${j + 1} из ${b.items.length}`), E('p', { class: 'qtxt' }, b.items[j]), tas[j],
        E('div', { class: 'qnav' }, back, nx), E('div', { class: 'qdots' }, b.items.map((_, k) => E('i', { class: k === j ? 'on' : '' })))));
    };
    show(0);
    btn.onclick = async () => {
      if (!tas.some(t => t.value.trim())) return toast('Напиши хотя бы один ответ 🙂');
      const text = `💌 Письмо ${c.n}: ${S.data.days[c.n - 1].title}\n\n` + b.items.map((q, j) => `${j + 1}. ${q}\n→ ${tas[j].value.trim() || '—'}`).join('\n\n');
      if (S.preview) return toast('В режиме просмотра ответы не отправляются');
      btn.disabled = true; btn.textContent = 'Отправляю…';
      try {
        const st = S.data.settings; const msg = { topic: st.ntfy, title: '💌 Ответы: ' + S.data.days[c.n - 1].title, message: text, priority: 4 };
        if (st.email) msg.email = st.email;
        let r = await fetch('https://ntfy.sh/', { method: 'POST', body: JSON.stringify(msg) });
        if (!r.ok && msg.email) { delete msg.email; r = await fetch('https://ntfy.sh/', { method: 'POST', body: JSON.stringify(msg) }) }
        if (!r.ok) throw 0; LS.set(key + '_sent', true); btn.textContent = 'Отправлено ❤️'; toast('Ответы улетели ко мне 💌 Спасибо!');
      } catch { btn.disabled = false; btn.textContent = 'Отправить ответы 💌'; toast('Нет интернета? Попробуй ещё раз') }
    };
    return box;
  },
};

/* ================= РЕДАКТОР ================= */
const COVERS = ['c4.jpg', 'c9.jpg', 'c14.jpg', 'c15.jpg', 'c16.jpg', 'c21.jpg', 'c36.jpg', 'roleplay_cover.jpg', ...Array.from({ length: 38 }, (_, i) => `r${i + 1}.jpg`), ...Array.from({ length: 12 }, (_, i) => `m${i + 1}.jpg`)];
const BT = { text: 'Текст / письмо', media: 'Фото / видео', cards: 'Карточки', list: 'Список', coupons: 'Купоны', questions: 'Вопросы с ответами', dice: 'Кубики', scratch: 'Стереть пальцем', sealed: 'Письмо до даты', gallery: 'Картинки с фразами', image: 'Картинка' };
const Editor = {
  tab: 'story', day: 1, dirty: false,
  start() {
    app.className = 'edw'; app.innerHTML = '';
    const pc = 'showDirectoryPicker' in window;
    const p1 = E('input', { type: 'password', placeholder: 'основной пароль' }), p2 = E('input', { type: 'password', placeholder: 'пароль 18+' });
    const tk = E('input', { type: 'password', placeholder: 'код доступа GitHub (ghp_…)' }); tk.value = NF.token();
    const enter = async (mode) => {
      const stop = this.busy('Открываю…');
      try {
        if (mode === 'pc') { IO.dir = await window.showDirectoryPicker({ mode: 'readwrite' }) }
        else { if (!tk.value.trim()) throw new Error('Вставь код доступа GitHub'); LS.set('ghtoken', tk.value.trim()); IO.remote = true; await GH.check() }
        S.cfg = JSON.parse(dec.decode(await IO.get('config.json')));
        S.dek = await unwrap(p1.value, S.cfg.salt, S.cfg.key);
        S.data = JSON.parse(dec.decode(await open(S.dek, await IO.get('data.enc'))));
        await unlock18(p2.value);
        stop(); S.preview = true; Editor.render();
      } catch (e) { stop(); console.error(e); alert('Не получилось: проверь пароли' + (mode === 'pc' ? ' и папку (в ней есть config.json)' : ' и код GitHub') + '.\n\n' + e.message) }
    };
    const remoteOk = location.protocol === 'https:';
    app.append(E('div', { class: 'ed' }, E('div', { class: 'top' }, E('b', {}, '✏️ Редактор календаря')),
      E('div', { class: 'box' },
        E('h2', {}, 'Вход в редактор'),
        E('label', {}, 'Основной пароль'), p1, E('label', {}, 'Пароль 18+'), p2,
        remoteOk ? E('div', {}, E('label', {}, 'Код доступа GitHub (один раз, запомнится на этом телефоне)'), tk,
          E('button', { style: 'margin-top:14px;width:100%;padding:12px', onclick: () => enter('remote') }, '📱 Войти и редактировать')) : null,
        pc ? E('div', { style: 'margin-top:18px' }, E('div', { class: 'hint' }, 'Или на компьютере — работать с папкой календаря:'),
          E('button', { class: 'l', style: 'margin-top:6px', onclick: () => enter('pc') }, '📂 Выбрать папку и войти')) : null,
        E('div', { class: 'hint', style: 'margin-top:14px' }, 'Код доступа: github.com → Settings → Developer settings → Personal access tokens → Tokens (classic) → Generate new token (галочка repo).'))));
  },
  back() { app.className = 'edw'; petals(false); Editor.render() },
  busy(t) { const b = E('div', { class: 'busy' }, t); document.body.append(b); return () => b.remove() },
  async addFiles(files, adult, list) {
    const stop = this.busy('Добавляю файлы…');
    try {
      for (const f of files) {
        const isV = f.type.startsWith('video') || /\.(mov|mp4|m4v|webm)$/i.test(f.name);
        const isA = f.type.startsWith('audio');
        let entry;
        if (isV && f.size > 70e6 && IO.remote) {
          const url = await GH.bigUpload(f, t => { const m = document.querySelector('.busy'); if (m) m.textContent = t });
          entry = { f: url, k: 'vid', raw: true, mime: f.type || 'video/mp4' };
        } else if (isV && f.size > 95e6) {
          const ext = (f.name.match(/\.\w+$/) || ['.mp4'])[0].toLowerCase();
          const path = `media/${rid()}${rid()}${ext}`; await IO.put(path, f);
          entry = { f: path, k: 'vid', raw: true, mime: f.type || 'video/mp4' };
        } else {
          const path = `media/${rid()}.bin`;
          { let bytes = new Uint8Array(await f.arrayBuffer()); const sealed = await seal(adult ? S.dek18 : S.dek, bytes); bytes = null; await IO.put(path, sealed) }
          if (IO.remote) { const m = document.querySelector('.busy'); if (m) m.textContent = `Загружаю файл ${[...files].indexOf(f) + 1}/${files.length}${f.size > 20e6 ? ' (большой, подожди…)' : ''}`; IO.sha.set(path, await GH.blob(IO.pending.get(path))) }
          entry = { f: path, k: isV ? 'vid' : isA ? 'aud' : 'img', mime: f.type || (isV ? 'video/mp4' : 'image/jpeg') };
        }
        list.push(entry);
      }
      this.dirty = true;
    } catch (e) { alert('Ошибка: ' + e.message) } finally { stop() }
    this.render();
    if (IO.remote && this.dirty) await this.save();  // сразу сохраняем, чтобы ничего не потерялось
  },
  save() { const run = () => this._save(); this._q = (this._q || Promise.resolve()).then(run, run); return this._q },
  async _save() {
    const stop = this.busy('Сохраняю и шифрую…');
    try {
      // отметки для слайдов 18+ (есть ли в них что-то)
      for (const s of S.data.story.slides) if (s.adult) { const a = S.d18.story[s.id]; s.filled = !!(a && a.media.length) }
      await IO.put('data.enc', await seal(S.dek, enc.encode(JSON.stringify(S.data))));
      await IO.put('data18.enc', await seal(S.dek18, enc.encode(JSON.stringify(S.d18))));
      if (IO.remote) { const msg = document.querySelector('.busy'); await NF.publish(t => { if (msg) msg.textContent = t }); this.dirty = false; stop(); alert('Опубликовано ✓ Денис уже видит изменения.'); this.render(); return }
      this.dirty = false; stop(); alert('Сохранено ✓');
    } catch (e) { stop(); alert('Ошибка сохранения: ' + e.message) }
  },
  async changePw(which, np) {
    if (!np || np.length < 3) return alert('Пароль слишком короткий');
    const w = await wrap(np, which ? S.dek18 : S.dek);
    if (which) { S.cfg.salt18 = w.salt; S.cfg.key18 = w.key } else { S.cfg.salt = w.salt; S.cfg.key = w.key }
    await IO.put('config.json', JSON.stringify(S.cfg, null, 1)); this.dirty = true; alert(IO.remote ? 'Пароль изменён ✓ Нажми «Опубликовать», чтобы он заработал.' : 'Пароль изменён ✓');
  },
  thumbs(list, adult) {
    return E('div', { class: 'thumbs' }, list.map((m, j) => {
      const el = m.k === 'aud' ? E('div', {}, '🎵 аудио') : mediaEl(m, adult, { controls: false });
      if (el.tagName === 'VIDEO') el.muted = true;
      return E('div', { class: 'th' }, el,
        E('button', { class: 'x', onclick: () => { if (confirm('Удалить файл?')) { IO.del(m.f); list.splice(j, 1); this.dirty = true; this.render() } } }, '✕'),
        E('div', { class: 'mv' }, E('button', { onclick: () => { if (j) { [list[j - 1], list[j]] = [list[j], list[j - 1]]; this.dirty = true; this.render() } } }, '◀'), E('button', { onclick: () => { if (j < list.length - 1) { [list[j + 1], list[j]] = [list[j], list[j + 1]]; this.dirty = true; this.render() } } }, '▶')));
    }));
  },
  picker(list, adult, slots) {
    const inp = E('input', { type: 'file', multiple: true, accept: 'image/*,video/*', style: 'display:none', onchange: e => this.addFiles([...e.target.files], adult, list) });
    const free = Math.max(0, (slots || 0) - list.length);
    return E('div', {}, this.thumbs(list, adult), E('div', { class: 'thumbs' },
      Array.from({ length: Math.max(1, free) }, () => E('div', { class: 'th slot', onclick: () => inp.click() }, '+ фото / видео')), inp),
      E('div', { class: 'hint' }, (adult ? '🔒 18+: ' : '') + 'Можно выбрать несколько файлов сразу. Видео больше 60 МБ сохраняются в исходном качестве без сжатия.'));
  },
  ta(obj, key, ph, rows) { const t = E('textarea', { placeholder: ph || '', rows: rows || 3 }); t.value = obj[key] || ''; t.oninput = () => { obj[key] = t.value; this.dirty = true }; return t },
  inp(obj, key, ph) { const t = E('input', { type: 'text', placeholder: ph || '' }); t.value = obj[key] || ''; t.oninput = () => { obj[key] = t.value; this.dirty = true }; return t },
  lines(obj, key, sep) { // массив строк ↔ textarea
    const t = E('textarea', { rows: 8 }); const S_ = sep || '\n';
    t.value = (obj[key] || []).map(x => Array.isArray(x) ? x.join(' | ') : x).join(S_);
    t.oninput = () => { let a = t.value.split(S_).map(s => s.trim()).filter(Boolean); if (key === 'items' && obj.t === 'coupons') a = a.map(s => s.split('|').map(z => z.trim())); obj[key] = a; this.dirty = true };
    return t;
  },
  render() {
    const sy = window.scrollY; app.innerHTML = '';
    const tabs = [['story', '🎞 Слайд-шоу'], ['days', '📅 Окошки'], ['set', '⚙️ Настройки']];
    const top = E('div', { class: 'top' }, E('b', {}, '✏️ Редактор'),
      tabs.map(([k, t]) => E('button', { class: this.tab === k ? 'on' : 'l', onclick: () => { this.tab = k; this.render() } }, t)),
      E('button', { class: 'l', onclick: () => { Story.play(false) } }, '👁 Слайд-шоу'),
      E('button', { class: 'l', onclick: () => { app.className = ''; showGrid() } }, '👁 Календарь'),
      E('button', { onclick: () => this.save() }, IO.remote ? '🚀 Опубликовать' : '💾 Сохранить'));
    const root = E('div', { class: 'ed' }, top);
    if (this.tab === 'story') root.append(...this.vStory());
    if (this.tab === 'days') root.append(...this.vDays());
    if (this.tab === 'set') root.append(...this.vSet());
    app.append(root); window.scrollTo(0, sy);
  },
  vStory() {
    const st = S.data.story; const out = [];
    out.push(E('div', { class: 'box' }, E('h2', {}, 'Начало и конец слайд-шоу'),
      E('label', {}, 'Первая строка'), this.inp(st, 'intro'), E('label', {}, 'Главная надпись'), this.ta(st, 'intro2'),
      E('label', {}, 'Финальная надпись'), this.ta(st, 'outro'), E('label', {}, 'Кнопка в конце'), this.inp(st, 'outroBtn'),
      E('label', {}, 'Музыка на фоне (необязательно, mp3)'),
      st.music && st.music.f ? E('div', { class: 'row' }, '🎵 добавлена ', E('button', { class: 'l', onclick: () => { st.music = null; this.dirty = true; this.render() } }, 'убрать')) :
        E('input', { type: 'file', accept: 'audio/*', onchange: async e => { const tmp = []; await this.addFiles([...e.target.files], false, tmp); st.music = tmp[0]; this.render() } })));
    st.slides.forEach((s, j) => {
      const a = s.adult ? (S.d18.story[s.id] = S.d18.story[s.id] || { media: [], cap: '' }) : s;
      out.push(E('div', { class: 'box' },
        E('div', { class: 'row' }, E('b', { style: 'margin-right:auto' }, `Слайд ${j + 1}`, s.adult ? E('span', { class: 'adult' }, ' · 18+') : ''),
          E('button', { class: 'l', onclick: () => { if (j) { [st.slides[j - 1], st.slides[j]] = [st.slides[j], st.slides[j - 1]]; this.dirty = true; this.render() } } }, '↑'),
          E('button', { class: 'l', onclick: () => { if (j < st.slides.length - 1) { [st.slides[j + 1], st.slides[j]] = [st.slides[j], st.slides[j + 1]]; this.dirty = true; this.render() } } }, '↓'),
          E('button', { class: 'l', onclick: () => { if (confirm('Удалить слайд?')) { st.slides.splice(j, 1); this.dirty = true; this.render() } } }, 'удалить')),
        E('label', {}, 'Дата / заголовок (необязательно)'), this.inp(s, 'date', 'например: 25 января'),
        E('label', {}, 'Подпись'), this.ta(a, 'cap', '', 4),
        E('label', {}, 'Фото / видео'), this.picker(a.media, s.adult, s.slots)));
    });
    out.push(E('div', { class: 'box row' },
      E('button', { onclick: () => { st.slides.push({ id: rid(), media: [], cap: '', slots: 1 }); this.dirty = true; this.render() } }, '+ слайд'),
      E('button', { onclick: () => { const id = rid(); st.slides.push({ id, adult: true, slots: 1, media: [] }); S.d18.story[id] = { media: [], cap: '' }; this.dirty = true; this.render() } }, '+ слайд 18+')));
    return out;
  },
  vDays() {
    const out = [];
    out.push(E('div', { class: 'days' }, S.data.days.map((d, k) => E('button', { class: this.day === k + 1 ? 'on' : 'l', title: d.title, onclick: () => { this.day = k + 1; this.render() } }, (k + 1) + (d.soon ? '·' : '')))));
    const n = this.day, d = S.data.days[n - 1];
    if (d.adult && !S.d18.days[n]) S.d18.days[n] = { blocks: [] };
    const blocks = d.adult ? S.d18.days[n].blocks : d.blocks;
    const sw = (key, label, after) => { const c = E('input', { type: 'checkbox' }); c.checked = !!d[key]; c.onchange = () => { d[key] = c.checked; after && after(c.checked); this.dirty = true; this.render() }; return E('label', { class: 'row', style: 'color:#2a1a1c;font-size:15px' }, c, label) };
    out.push(E('div', { class: 'box' }, E('h2', {}, `Окошко ${n} — ${fmt(dayDate(n))}`),
      sw('soon', '«Скоро ✨» — окошко закрыто, открыть нельзя'),
      sw('adult', '18+ (под вторым паролем)', on => {
        if (on) { S.d18.days[n] = { blocks: d.blocks || [] }; d.blocks = [] } else { d.blocks = (S.d18.days[n] || {}).blocks || []; delete S.d18.days[n] }
        // медиа в блоках зашифрованы другим ключом — предупредить
        if (blocks.some(b => (b.media || []).length)) alert('Внимание: уже добавленные в это окошко фото/видео нужно будет загрузить заново (они зашифрованы другим паролем).');
      }),
      E('label', {}, 'Название'), this.inp(d, 'title'), E('label', {}, 'Фраза на обложке'), this.ta(d, 'phrase', '', 2),
      E('label', {}, 'Картинка обложки'),
      E('div', { class: 'covers' }, COVERS.map(c => E('img', { src: 'assets/' + c, loading: 'lazy', class: d.cover === c && !d.coverMedia ? 'sel' : '', onclick: () => { d.cover = c; d.coverMedia = null; this.dirty = true; this.render() } }))),
      E('div', { class: 'row' }, 'или своя: ', E('input', { type: 'file', accept: 'image/*', onchange: async e => { const t = []; await this.addFiles([...e.target.files], false, t); d.coverMedia = t[0]; this.render() } }), d.coverMedia ? '✓ своя обложка' : '')));
    const bx = E('div', { class: 'box' }, E('h2', {}, 'Содержимое'));
    blocks.forEach((b, j) => {
      const body = E('div');
      const mv = (dd) => { const t = j + dd; if (t < 0 || t >= blocks.length) return; [blocks[t], blocks[j]] = [blocks[j], blocks[t]]; this.dirty = true; this.render() };
      if (b.t === 'text' || b.t === 'scratch') body.append(this.ta(b, 'v', '', 8));
      if (b.t === 'sealed') body.append(E('label', {}, 'Открыть не раньше'), (() => { const i = E('input', { type: 'date' }); i.value = b.until; i.onchange = () => { b.until = i.value; this.dirty = true }; return i })(), E('label', {}, 'Текст'), this.ta(b, 'v', '', 8));
      if (b.t === 'media') body.append(E('label', {}, 'Подпись (необязательно)'), this.inp(b, 'cap'), (() => { const c = E('input', { type: 'checkbox' }); c.checked = !!b.one; c.onchange = () => { b.one = c.checked; this.dirty = true }; return E('label', { class: 'row', style: 'color:#2a1a1c;font-size:15px' }, c, 'Показывать по одной (листать)') })(), E('label', {}, 'Файлы'), this.picker(b.media, d.adult, b.slots));
      if (b.t === 'cards') {
        const sel = E('select', { onchange: () => { b.mode = sel.value; this.dirty = true } }, [['next', 'по порядку'], ['random', 'случайная карточка'], ['flip', 'вопрос → ответ'], ['wheel', 'колесо']].map(([v, t]) => E('option', { value: v, selected: b.mode === v }, t)));
        body.append(E('label', {}, 'Заголовок'), this.inp(b, 'title'), E('label', {}, 'Режим'), sel, E('label', {}, 'Карточки (каждая карточка отделяется строкой ---' + (b.mode === 'flip' ? '; ответ пиши после пустой строки и «— ответ:»' : '') + ')'), this.lines(b, 'items', '\n---\n'));
      }
      if (b.t === 'list' || b.t === 'questions') body.append(E('label', {}, b.t === 'list' ? 'Строки (каждая с новой строки)' : 'Вопросы (каждый с новой строки). Ответы придут тебе на почту и в ntfy.'), this.lines(b, 'items'));
      if (b.t === 'coupons') body.append(E('label', {}, 'Купоны: «Название | описание», каждый с новой строки'), this.lines(b, 'items'));
      if (b.t === 'dice') body.append(E('label', {}, 'Кубик 1'), this.lines(b, 'a'), E('label', {}, 'Кубик 2'), this.lines(b, 'b'), E('label', {}, 'Кубик 3 (можно пусто)'), this.lines(b, 'c'));
      if (b.t === 'gallery') body.append(E('label', {}, 'Картинки с фразами: «файл | фраза», каждая с новой строки (файлы из папки assets)'), (() => { const t = E('textarea', { rows: 10 }); t.value = b.items.map(x => x.join(' | ')).join('\n'); t.oninput = () => { b.items = t.value.split('\n').map(s => s.trim()).filter(Boolean).map(s => { const i = s.indexOf('|'); return [s.slice(0, i).trim(), s.slice(i + 1).trim()] }); this.dirty = true }; return t })());
      if (b.t === 'image') body.append(E('img', { src: b.src, style: 'max-width:200px' }));
      bx.append(E('div', { class: 'blk' }, E('div', { class: 'bh' }, E('b', {}, BT[b.t] || b.t),
        E('button', { class: 'l', onclick: () => mv(-1) }, '↑'), E('button', { class: 'l', onclick: () => mv(1) }, '↓'),
        E('button', { class: 'l', onclick: () => { if (confirm('Удалить блок?')) { blocks.splice(j, 1); this.dirty = true; this.render() } } }, 'удалить')), body));
    });
    const sel = E('select', {}, Object.entries(BT).filter(([k]) => k !== 'image').map(([k, t]) => E('option', { value: k }, t)));
    bx.append(E('div', { class: 'row', style: 'margin-top:10px' }, sel, E('button', { onclick: () => {
      const t = sel.value; const nb = { t };
      if (t === 'text' || t === 'scratch') nb.v = ''; if (t === 'sealed') { nb.v = ''; nb.until = '2027-12-31' }
      if (t === 'media') { nb.media = []; nb.slots = 4; nb.cap = '' } if (t === 'cards') { nb.items = []; nb.mode = 'next'; nb.title = '' }
      if (['list', 'questions', 'coupons'].includes(t)) nb.items = []; if (t === 'dice') { nb.a = []; nb.b = []; nb.c = [] }
      blocks.push(nb); this.dirty = true; this.render();
    } }, '+ добавить блок')));
    out.push(bx);
    return out;
  },
  vSet() {
    const st = S.data.settings; const pub = S.cfg.public;
    const np1 = E('input', { type: 'text', placeholder: 'новый основной пароль' }), np2 = E('input', { type: 'text', placeholder: 'новый пароль 18+' });
    const lock = E('input', { type: 'checkbox' }); lock.checked = st.lockByDate; lock.onchange = () => { st.lockByDate = lock.checked; this.dirty = true };
    const sd = E('input', { type: 'date' }); sd.value = st.start; sd.onchange = () => { st.start = sd.value; this.dirty = true };
    return [E('div', { class: 'box' }, E('h2', {}, 'Даты'),
      E('label', { class: 'row', style: 'color:#2a1a1c;font-size:15px' }, lock, 'Окошки открываются строго по датам'),
      E('label', {}, 'Дата первого окошка'), sd,
      E('label', {}, 'Заголовок над окошками'), this.inp(st, 'gridTitle'), E('label', {}, 'Подзаголовок'), this.inp(st, 'gridSub')),
    E('div', { class: 'box' }, E('h2', {}, 'Экран входа'),
      E('div', { class: 'hint' }, 'Эти надписи видны до ввода пароля.'),
      E('label', {}, 'Заголовок'), this.inp(pub, 'title'), E('label', {}, 'Подзаголовок'), this.inp(pub, 'subtitle'),
      E('label', {}, 'Подсказка над паролем'), this.inp(pub, 'loginHint'), E('label', {}, 'Буква на печати'), this.inp(pub, 'initial'),
      E('button', { style: 'margin-top:10px', onclick: async () => { await IO.put('config.json', JSON.stringify(S.cfg, null, 1)); this.dirty = true; alert(IO.remote ? 'Готово ✓ Нажми «Опубликовать».' : 'Сохранено ✓') } }, 'Сохранить экран входа')),
    E('div', { class: 'box' }, E('h2', {}, 'Пароли'),
      E('label', {}, 'Основной'), E('div', { class: 'row' }, np1, E('button', { onclick: () => this.changePw(0, np1.value) }, 'Сменить')),
      E('label', {}, '18+'), E('div', { class: 'row' }, np2, E('button', { onclick: () => this.changePw(1, np2.value) }, 'Сменить')),
      E('div', { class: 'hint' }, 'Регистр букв не важен, «ё» = «е».'))];
  },
};
window.addEventListener('beforeunload', e => { if (Editor.dirty) { e.preventDefault(); e.returnValue = '' } });
boot();
