#!/usr/bin/env python3
"""Generate a Lean proof of "one NOT gate saves nothing" for an 8-vertex graph, following the
gate-elimination + exhaustive-core method of L-meta-14082.

Input: a JSON spec with
  unit      : "L-meta-NNNN"
  skeleton  : path of the skeleton file written by pnp.sh (the statement is copied from it)
  edges     : [[u,v],...]           (as in the statement)
  removals  : [p1, p2, ...]         (vertices set to 0, in order)
  c4        : the core bound: the core graph has no circuit of c4-1 gates over the 4
              zero-preserving ops (so the search runs for s < c4)
  witness   : [[op, a, b], ...]     monotone witness, op in {"and","or"}; output = last wire
The bound proved is |removals| + c4 + 1 gates for any circuit with a NOT; the witness must have
at most that many gates.
"""
import json, sys, os, re
spec = json.load(open(sys.argv[1]))
out = sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
T = open(os.path.join(here, 'template_14082.lean')).read().split('\n')
unit = spec['unit']; NS = unit.replace('-', '_')
E = [tuple(e) for e in spec['edges']]
R = spec['removals']; c4 = spec['c4']; W = spec['witness']
r = len(R)
bound = r + c4 + 1
assert len(W) <= bound, (len(W), bound)

def F(x, removed):  # edge function on assignment bitmask x with removed vertices forced 0
    x &= ~sum(1 << p for p in removed)
    return any((x >> u) & 1 and (x >> v) & 1 for u, v in E)

core = [v for v in range(8) if v not in R]
coreE = [(u, v) for u, v in E if u not in R and v not in R]
assert coreE, "core has no edge"
# rows: every nonzero subset of the core vertices
rows = []
for m in range(1, 1 << len(core)):
    x = sum(1 << core[i] for i in range(len(core)) if (m >> i) & 1)
    rows.append(x)
L = len(rows)
BOUND = 1 << L
def enc(fn):
    return sum((1 << j) for j, x in enumerate(rows) if fn(x))
tgt = enc(lambda x: F(x, R))
atoms = [enc(lambda x, v=v: (x >> v) & 1 == 1) for v in core]
assert len(set(atoms)) == len(atoms)

# ---------- part A: lines 1..390 of the template, parameterised
A = '\n'.join(T[0:390])
A = A.replace('L_meta_14082', NS)
A = A.replace('(1024 : ℕ)', '(%d : ℕ)' % BOUND).replace('< 1024', '< %d' % BOUND)
A = A.replace('(n := 10)', '(n := %d)' % L).replace('[656]', '[%d]' % tgt)
assert '1024' not in A and '656' not in A
# determinism pruning: PAIRS lists row pairs on which the target differs; a state that cannot tell
# such a pair apart cannot reach the target (TRN_det).
PAIRS = [(j, k) for j in range(L) for k in range(j + 1, L) if ((tgt >> j) & 1) != ((tgt >> k) & 1)]
MSK = (1 << L) - 1
DS = []
for d in range(1, L):
    need = sum(1 << j for j in range(L - d) if ((tgt >> j) & 1) != ((tgt >> (j + d)) & 1))
    if need: DS.append((d, need))
A = A.replace("""def search : ℕ → List ℕ → Bool
  | 0, ws => decide (ws = [%d])
  | s + 1, ws =>
    decide (ws.length ≤ s + 2) &&
      ws.dedup.any""" % tgt, """def MSK : ℕ := %d

def DS : List (ℕ × ℕ) := [%s]

def agreeN (d : ℕ) : List ℕ → ℕ
  | [] => MSK
  | w :: t => agreeN d t &&& (MSK ^^^ (w ^^^ (w >>> d)))

def detB (ws : List ℕ) : Bool := DS.all fun p => agreeN p.1 ws &&& p.2 == 0

lemma agreeN_perm (d : ℕ) {xs zs : List ℕ} (hp : xs.Perm zs) : agreeN d xs = agreeN d zs := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [agreeN, ih]
  | swap x y l =>
    simp only [agreeN]
    rw [Nat.land_assoc, Nat.land_assoc, Nat.land_comm (MSK ^^^ (x ^^^ x >>> d))]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma detB_perm {xs zs : List ℕ} (hp : xs.Perm zs) (h : detB xs = true) : detB zs = true := by
  simp only [detB, List.all_eq_true] at h ⊢
  intro p hp'
  rw [← agreeN_perm p.1 hp]
  exact h p hp'

lemma agree_bit (d : ℕ) : ∀ (ws : List ℕ) (j : ℕ), MSK.testBit j = true →
    (agreeN d ws).testBit j = true → ∀ w ∈ ws, w.testBit j = w.testBit (j + d)
  | [], _, _, _, w, hw => by simp at hw
  | w :: t, j, hm, h, v, hv => by
    rw [agreeN, Nat.testBit_and, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hv with rfl | hv
    · have h2 := h.2
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftRight, hm] at h2
      rw [Nat.add_comm j d]
      revert h2
      cases v.testBit j <;> cases v.testBit (d + j) <;> simp
    · exact agree_bit d t j hm h.1 v hv

def search : ℕ → List ℕ → Bool
  | 0, ws => decide (ws = [%d])
  | s + 1, ws =>
    detB ws && (decide (ws.length ≤ s + 2) &&
      ws.dedup.any""" % (MSK, ', '.join('(%d, %d)' % p for p in DS), tgt))
A = A.replace("""              search s (List.replicate (u + 1) g ++ (ws.erase a).erase b)
""", """              search s (List.replicate (u + 1) g ++ (ws.erase a).erase b))
""")
A = A.replace("""    search (s + 1) ws = true ↔ ws.length ≤ s + 2 ∧""", """    search (s + 1) ws = true ↔ detB ws = true ∧ ws.length ≤ s + 2 ∧""")
A = A.replace("""  constructor
  · rintro ⟨h1, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  · rintro ⟨h1, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, a, ha, b, hb, hab, k, ?_, h3⟩""", """  constructor
  · rintro ⟨h0, h1, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h0, h1, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  · rintro ⟨h0, h1, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h0, h1, a, ha, b, hb, hab, k, ?_, h3⟩""")
A = A.replace("""    obtain ⟨h1, a, ha, b, hb, hab, k, hk, h3, h4, h5, u, hu, h6⟩ := h
    refine ⟨hp.length_eq ▸ h1, a,""", """    obtain ⟨h0, h1, a, ha, b, hb, hab, k, hk, h3, h4, h5, u, hu, h6⟩ := h
    refine ⟨detB_perm hp h0, hp.length_eq ▸ h1, a,""")
A = A.replace("""lemma run_search {s : ℕ}""", """lemma TRN_det {s : ℕ} {ws : List ℕ} (h : NR s ws) (j k : ℕ)
    (hw : ∀ w ∈ ws, w.testBit j = w.testBit k) : (%d : ℕ).testBit j = (%d : ℕ).testBit k := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w.testBit j = w.testBit k) →
    ∀ y ∈ [(%d : ℕ)], y.testBit j = y.testBit k) h (fun h => h) ?_ ?_ hw _ (by simp)
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k' u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, gN_testBit, hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

set_option maxRecDepth 100000 in
lemma need_ok : ∀ p ∈ DS, ∀ j < %d, p.2.testBit j = true →
    MSK.testBit j = true ∧ (%d : ℕ).testBit j ≠ (%d : ℕ).testBit (j + p.1) := by decide +kernel

set_option maxRecDepth 100000 in
lemma need_lt : ∀ p ∈ DS, p.2 < 2 ^ %d := by decide +kernel

lemma det_of_run {s : ℕ} {ws : List ℕ} (h : NR s ws) : detB ws = true := by
  simp only [detB, List.all_eq_true, beq_iff_eq]
  intro p hp
  by_contra hne
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have hjL : j < %d := by
    by_contra hge
    push_neg at hge
    have := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (need_lt p hp) (Nat.pow_le_pow_right (by norm_num) hge))
    rw [this] at hj
    exact Bool.false_ne_true hj.2
  obtain ⟨hm, hne2⟩ := need_ok p hp j hjL hj.2
  exact hne2 (TRN_det h j (j + p.1) (agree_bit p.1 ws j hm hj.1))

lemma run_search {s : ℕ}""" % (tgt, tgt, tgt, L, tgt, tgt, L, L))
A = A.replace("""    refine ⟨by have := TR.len hrun; simpa using this, ?_⟩""", """    refine ⟨det_of_run hrun, by have := TR.len hrun; simpa using this, ?_⟩""")
for key in ['def DS', 'detB ws && (', 'search (s + 1) ws = true ↔ detB', 'rintro ⟨h0, h1', 'detB_perm hp h0', 'lemma TRN_det', 'det_of_run hrun']:
    assert key in A, key

# ---------- mk / searchS
c = len(core)
ms = ' '.join('m%d' % i for i in range(c))
mk = 'def mk (%s : ℕ) : List ℕ :=\n  ' % ms + ' ++ '.join('List.replicate m%d %d' % (i, a) for i, a in enumerate(atoms)) + '\n'
disj = lambda w: ' ∨ '.join('%s = %d' % (w, a) for a in atoms)
cnts = ' '.join('(ws.count %d)' % a for a in atoms)
mkp = ['', 'lemma mk_perm (ws : List ℕ) (h : ∀ w ∈ ws, %s) :' % disj('w'),
       '    ws.Perm (mk %s) := by' % cnts,
       '  rw [List.perm_iff_count]', '  intro a',
       '  simp only [mk, List.count_append, List.count_replicate]']
for i, a in enumerate(atoms):
    mkp += ['  by_cases h%d : a = %d' % (i, a), '  · subst h%d; simp' % i]
mkp += ['  have : a ∉ ws := fun hm => by rcases h a hm with %s <;> contradiction' % ' | '.join(['h'] * c),
        '  simp [List.count_eq_zero_of_not_mem this, %s]' % ', '.join('Ne.symm h%d' % i for i in range(c)), '']
# searchS split on the first two atom counts so each kernel check stays small
assert c >= 2
rest = ' '.join('(List.range (s + 2)).any fun m%d =>' % i for i in range(2, c))
sS = ['def sP (s m0 m1 : ℕ) : Bool :=', '  ' + rest + ('\n      ' if rest else '') + 'search s (mk %s)' % ms, '',
      'def searchS (s : ℕ) : Bool :=',
      '  (List.range (s + 2)).any fun m0 => (List.range (s + 2)).any fun m1 => sP s m0 m1', '']
rs = ['lemma run_searchS {s : ℕ} {ws : List ℕ} (h : NR s ws)',
      '    (hw : ∀ w ∈ ws, %s) : searchS s = true := by' % disj('w'),
      '  have hp := mk_perm ws hw', '  have hl := TR.len h', '  rw [hp.length_eq] at hl',
      '  simp only [mk, List.length_append, List.length_replicate, List.length_singleton] at hl',
      '  have hs := search_perm s _ _ hp (run_search h)',
      '  simp only [searchS, sP, List.any_eq_true, List.mem_range]',
      '  exact ⟨' + ', '.join('ws.count %d, by omega' % a for a in atoms) + ', hs⟩', '']
for sv in range(c4):
    names = []
    for m0 in range(sv + 2):
        for m1 in range(sv + 2):
            nm = 'sP_%d_%d_%d' % (sv, m0, m1); names.append(nm)
            rs += ['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                   'lemma %s : sP %d %d %d = false := by decide +kernel' % (nm, sv, m0, m1), '']
    rs += ['lemma searchS_%d : searchS %d = false := by' % (sv, sv),
           '  unfold searchS', '  rw [List.any_eq_false]', '  intro m0 h0', '  rw [List.mem_range] at h0',
           '  rw [Bool.not_eq_true, List.any_eq_false]', '  intro m1 h1', '  rw [List.mem_range] at h1',
           '  interval_cases m0 <;> interval_cases m1 <;>',
           '    simp only [%s, Bool.false_eq_true, not_false_eq_true]' % ', '.join(names), '']
rs += ['lemma searchS_false (s : ℕ) (hs : s < %d) : searchS s = false := by' % c4,
       '  interval_cases s',
       '  ' + '\n  '.join('· exact searchS_%d' % sv for sv in range(c4)), '']
MID = mk + '\n'.join(mkp) + '\n'.join(sS) + '\n'.join(rs)

# ---------- part B: generic lines 431..843
B = '\n'.join(T[430:843])

# ---------- tail
def bexp():
    return ' || '.join('(x %d && x %d)' % (u, v) for u, v in E)
tail = ['def graph (x : Fin 8 → Bool) : Bool :=', '  ' + bexp(), '']
prev = 'graph'
for i, p in enumerate(R):
    tail += ['def graph%d : BF := rst %d %s' % (i + 1, p, prev), '']
    prev = 'graph%d' % (i + 1)
tail += ['def assignment (a : ℕ) (i : Fin 8) : Bool := a.testBit i.val', '']
def erased(k):
    s = 'Finset.univ'
    for p in R[:k]:
        s = '(%s.erase %d)' % (s, p) if True else s
    return s
def erased_plain(k):
    s = 'Finset.univ'
    for j, p in enumerate(R[:k]):
        s = ('(' + s + ')' if j > 0 else s) + '.erase %d' % p
    return s
tail += ['def coreVars : Finset (Fin 8) := ' + erased_plain(r), '']
tail += ['def rows : List (Fin 8 → Bool) :=', '  [' + ', '.join('assignment %d' % x for x in rows) + ']', '']
d = ' ∨ '.join('enc (var i) rows = %d' % a for a in atoms)
d2 = ' ∨ '.join('w = %d' % a for a in atoms)
tail += ['set_option maxRecDepth 12000 in', 'set_option maxHeartbeats 0 in',
 'lemma core_lower : ¬ UC gF (fun _ => True) %d (sourceVars coreVars) %s := by' % (c4 - 1, prev),
 '  intro hu',
 '  have hF : enc %s rows = %d := by decide +kernel' % (prev, tgt),
 '  have hv : ∀ i ∈ coreVars, %s := by decide +kernel' % d,
 '  have hu2 : UC gN (fun _ => True) %d' % (c4 - 1),
 '      (fun w => %s) (enc %s rows) :=' % (d2, prev),
 '    UC_map (fun w => enc w rows) (fun k a b => enc_gF k a b rows) %d _ _ %s' % (c4 - 1, prev),
 '      (by rintro w ⟨i, hi, rfl⟩; exact hv i hi) hu',
 '  rw [hF] at hu2',
 '  obtain ⟨t\', ht, ws, hws, hr⟩ := normalize gN 0 (fun _ => True) (fun t => t < %d) gN_lt' % BOUND,
 '    gN_zero_left gN_zero_right gN_self %d _ %d' % (c4 - 1, tgt),
 '    (by rintro w (%s) <;> norm_num) (by decide) hu2' % ' | '.join(['rfl'] * c),
 '  have h1 := run_searchS hr fun w hw => (hws w hw).1',
 '  have h3 := searchS_false t\' (by omega)',
 '  rw [h1] at h3',
 '  exact Bool.noConfusion h3', '']
# keep-alive assignment: an edge of the core
ku, kv = coreE[0]; keep = (1 << ku) | (1 << kv)
assert F(keep, R)
tail += ['lemma lower_with_not (gates : List Gate) (o : ℕ) (legal : GOK gates)',
 '    (hnot : ∃ g ∈ gates, g.op = GateOp.not)',
 '    (comp : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = graph x) :',
 '    %d ≤ gates.length := by' % bound,
 '  have hg : (wiresF gates (List.ofFn var)).getD o zF = graph := by',
 '    funext x', '    rw [← comp x, ← getD_map_x, ← wires_eq]',
 '    simp only [Circuit.eval, Circuit.wires, List.map_ofFn]', '    rfl',
 '  have start := trans_binary gates (List.ofFn var) (sourceVars Finset.univ) legal (by',
 '    intro w hw', '    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw',
 '    exact Or.inr ⟨i, Finset.mem_univ i, ori_zp rfl⟩) o',
 '  rw [hg, ori_zp (by decide : graph (fun _ => false) = false)] at start',
 '  rcases start with e | base',
 '  · have c := congrFun e (assignment %d)' % keep,
 '    exact False.elim ((by decide : graph (assignment %d) ≠ false) c)' % keep]
prevF = 'graph'; prevS = 'countBinary gates'; prevH = 'base'
for i, p in enumerate(R):
    # dependence witness: edge p-q with q not yet removed
    q = next(v for (a, b) in E for v in ((b,) if a == p else (a,) if b == p else ()) if v not in R[:i])
    dep = (1 << p) | (1 << q)
    assert F(dep, R[:i]) and not F(dep, R[:i + 1])
    t = 't%d' % (i + 1)
    vs = erased_plain(i)
    vs = '(%s)' % vs if i > 0 else '(Finset.univ : Finset (Fin 8))'
    tail += ['  obtain ⟨%s, pay%d, h%d⟩ := remove_var %s %d %s' % (t, i + 1, i + 1, prevF, p, vs),
             '    (%s) ⟨assignment %d, by decide⟩ (by' % (prevS, dep),
             '      intro h', '      have c := congrFun h (assignment %d)' % keep,
             '      exact (by decide : rst %d %s (assignment %d) ≠ false) c) %s' % (p, prevF, keep, prevH)]
    nxt = 'graph%d' % (i + 1)
    target_set = 'coreVars' if i == r - 1 else '(%s)' % erased_plain(i + 1)
    tail += ['  change UC gF (fun _ => True) %s (sourceVars %s) %s at h%d' % (t, target_set, nxt, i + 1)]
    prevF = nxt; prevS = t; prevH = 'h%d' % (i + 1)
tail += ['  have extra := countBinary_lt gates hnot', '  by_contra! small',
         '  exact core_lower (UC_le (by omega) %s)' % prevH, '']
# witness
gl = ', '.join('⟨.%s, [%d, %d]⟩' % (o, a, b) for o, a, b in W)
nW = len(W); outw = 8 + nW - 1
tail += ['def witness : List Gate :=', '  [' + gl + ']', '',
 'lemma witnessBasis : ∀ g ∈ witness,', '    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by',
 '  intro g hg', '  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg',
 '  rcases hg with %s <;> simp' % ' | '.join(['rfl'] * nW), '',
 'set_option maxRecDepth 12000 in', 'set_option maxHeartbeats 0 in',
 'lemma witnessCorrect : ∀ x : Fin 8 → Bool,',
 '    Circuit.eval ⟨witness, %d⟩ (List.ofFn x) = graph x := by' % outw, '  decide +kernel', '']
# statement from skeleton
sk = open(spec['skeleton']).read()
m = re.search(r'theorem (PEqualNP\.Outside\.%s) : (.*) := by\s*\n\s*sorry' % NS, sk, re.S)
stmt = m.group(2)
if stmt.startswith('(') and stmt.endswith(')'):
    inner = stmt[1:-1]
else:
    inner = stmt
# the decide-expression of the edge function, cut from the statement
dm = re.search(r'= (decide \(∃ i < .*?\))\) →', inner, re.S)
dex = dm.group(1)
tail += ['set_option maxRecDepth 12000 in', 'set_option maxHeartbeats 0 in',
 'lemma graph_correct : ∀ x : Fin 8 → Bool, graph x = %s := by' % dex, '  decide +kernel', '',
 'end PEqualNP.Outside.%s' % NS, '',
 'open PEqualNP.Outside.%s PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity' % NS, '',
 'theorem PEqualNP.Outside.%s : %s := by' % (NS, stmt),
 '  intro gates o legal _oneNot computes',
 '  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not',
 '  · have comp : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = graph x :=',
 '      fun x => (computes x).trans (graph_correct x).symm',
 '    have large := lower_with_not gates o legal hnot comp',
 '    have hw : witness.length = %d := rfl' % nW,
 '    exact ⟨witness, %d, witnessBasis, by omega, fun x => (witnessCorrect x).trans (graph_correct x)⟩' % outw,
 '  · refine ⟨gates, o, ?_, le_rfl, computes⟩', '    intro g hg',
 '    obtain ⟨ops, hlen⟩ := legal g hg', '    refine ⟨?_, hlen⟩', '    rcases ops with h | h | h',
 '    · exact Or.inl h', '    · exact Or.inr h', '    · exact False.elim (hnot ⟨g, hg, h⟩)', '']
open(out, 'w').write(A + '\n' + MID + '\n' + B + '\n' + '\n'.join(tail))
print('wrote', out, 'bound', bound, 'rows', L, 'atoms', atoms, 'target', tgt)
