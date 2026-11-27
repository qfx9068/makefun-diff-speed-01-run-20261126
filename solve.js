// A faster exact reimplementation of makefun-diff 1.0.0 (same patch, byte for byte).
//
// Speed comes from: integer line ids (one Map pass over split lines, the trailing-newline
// flag folded into the id), a typed-array Myers search whose backtrack replays the same
// deletion-preferred tie-break from per-depth V snapshots, and patch assembly that only
// materialises the lines the hunks actually print.
const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0, DELETE = 1, INSERT = 2;
const NEG = -1e9;

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const partsA = input.old.split('\n');
  const partsB = input.new.split('\n');
  const aEndsNL = partsA[partsA.length - 1] === '';
  const bEndsNL = partsB[partsB.length - 1] === '';
  const n = aEndsNL ? partsA.length - 1 : partsA.length;
  const m = bEndsNL ? partsB.length - 1 : partsB.length;
  const idsA = new Int32Array(n);
  const idsB = new Int32Array(m);
  const map = new Map();
  let nextId = 0;
  for (let i = 0; i < n; i++) {
    const c = partsA[i];
    let b = map.get(c);
    if (b === undefined) { b = nextId++; map.set(c, b); }
    idsA[i] = (i < n - 1 || aEndsNL) ? b * 2 + 1 : b * 2;
  }
  for (let i = 0; i < m; i++) {
    const c = partsB[i];
    let b = map.get(c);
    if (b === undefined) { b = nextId++; map.set(c, b); }
    idsB[i] = (i < m - 1 || bEndsNL) ? b * 2 + 1 : b * 2;
  }

  let prefix = 0;
  const pn = n < m ? n : m;
  while (prefix < pn && idsA[prefix] === idsB[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && idsA[n - 1 - suffix] === idsB[m - 1 - suffix]) suffix++;
  const N = n - suffix - prefix;
  const M = m - suffix - prefix;

  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last && last[0] === kind) last[1] += count; else runs.push([kind, count]);
  };
  if (prefix > 0) pushRun(KEEP, prefix);
  if (N === 0) {
    if (M > 0) pushRun(INSERT, M);
  } else if (M === 0) {
    pushRun(DELETE, N);
  } else {
    const A = idsA.subarray(prefix, prefix + N);
    const B = idsB.subarray(prefix, prefix + M);
    for (const r of myers(A, N, B, M)) pushRun(r[0], r[1]);
  }
  if (suffix > 0) pushRun(KEEP, suffix);

  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (const [kind, count] of runs) {
    if (kind === KEEP) { o += count; p += count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) { c = { o, p, dels: 0, ins: 0 }; changes.push(c); }
    if (kind === DELETE) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', partsA, n, aEndsNL, at));
      for (let i = 0; i < c.dels; i++) out.push(written('-', partsA, n, aEndsNL, c.o + i));
      for (let i = 0; i < c.ins; i++) out.push(written('+', partsB, m, bEndsNL, c.p + i));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', partsA, n, aEndsNL, at));
  }
  return out.join('');
}

function written(op, parts, cnt, endsNL, idx) {
  const hasNL = idx < cnt - 1 || endsNL;
  const content = parts[idx];
  return hasNL ? op + content + '\n' : op + content + '\n%\n';
}

// Myers's greedy search, exactly the reference's rule: furthest x per diagonal, a deletion
// and an insertion that reach the same x resolve to the deletion, no edge pruning.
function myers(A, N, B, M) {
  const maxD = N + M;
  const offset = maxD;
  const V = new Int32Array(2 * maxD + 1);
  V.fill(NEG);
  const trace = [];
  const kf = N - M;
  let foundD = -1;
  {
    let x = 0;
    while (x < N && x < M && A[x] === B[x]) x++;
    V[offset] = x;
    trace.push(V.slice(offset, offset + 1));
    if (kf === 0 && x >= N) foundD = 0;
  }
  for (let d = 1; foundD < 0; d++) {
    for (let k = -d; k <= d; k += 2) {
      const idx = offset + k;
      let byDel = NEG, byIns = NEG;
      if (k !== -d) {
        const xp = V[idx - 1];
        if (xp >= 0 && xp < N) byDel = xp + 1;
      }
      if (k !== d) {
        const xp = V[idx + 1];
        if (xp >= 0 && xp - k - 1 < M) byIns = xp;
      }
      const x0 = byDel >= byIns ? byDel : byIns;
      if (x0 < 0) { V[idx] = NEG; continue; }
      let x = x0;
      let y = x - k;
      while (x < N && y < M && A[x] === B[y]) { x++; y++; }
      V[idx] = x;
      if (k === kf && x >= N) { foundD = d; break; }
    }
    trace.push(V.slice(offset - d, offset + d + 1));
  }
  const segKind = [];
  const segCount = [];
  let x = N, y = M;
  for (let d = foundD; d >= 1; d--) {
    const k = x - y;
    const prev = trace[d - 1];
    const base = d - 1;
    let byDel = NEG, byIns = NEG;
    if (k !== -d) {
      const xp = prev[k - 1 + base];
      if (xp >= 0 && xp < N) byDel = xp + 1;
    }
    if (k !== d) {
      const xp = prev[k + 1 + base];
      if (xp >= 0 && xp - k - 1 < M) byIns = xp;
    }
    const chooseDel = byDel >= byIns;
    const prevK = chooseDel ? k - 1 : k + 1;
    const prevX = prev[prevK + base];
    const xMove = chooseDel ? prevX + 1 : prevX;
    const snake = x - xMove;
    if (snake > 0) { segKind.push(KEEP); segCount.push(snake); }
    segKind.push(chooseDel ? DELETE : INSERT); segCount.push(1);
    x = prevX;
    y = prevX - prevK;
  }
  if (x > 0) { segKind.push(KEEP); segCount.push(x); }
  const runs = [];
  for (let i = segKind.length - 1; i >= 0; i--) {
    const kind = segKind[i], count = segCount[i];
    const last = runs[runs.length - 1];
    if (last && last[0] === kind) last[1] += count; else runs.push([kind, count]);
  }
  return runs;
}
