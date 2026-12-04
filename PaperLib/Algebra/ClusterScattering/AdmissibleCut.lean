module

public import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion
public import Mathlib.Data.Sym.Sym2

/-!
# Admissible Cuts, Chordless Directed Paths, and Sign-Flip Uniqueness of Companions

This module develops the undirected-edge, chordless-path, admissible-cut, and
$\mathbb{F}_2$-coboundary uniqueness theory for admissible quasi-Cartan companions of
skew-symmetrizable cluster exchange matrices, building on
`PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion`:

1. **Undirected diagram edges and chordless directed paths**: defines undirected exchange-diagram
   edges (`HasDiagramEdge`), chordless directed paths (`IsChordlessDirectedPath`), and positive
   companion edge counts along paths (`companionPathPosCount`), together with skew-symmetrizability
   simplifications and short-path bounds.
2. **Positive companion cuts and Seven's admissible cuts**: defines the positive-entry edge set
   `companionPosCut`, cyclic edge-cut counts `cycleCutCount`, and Seven's admissible cut predicate
   `IsAdmissibleCut` (requiring cut count $1$ on every oriented chordless cycle and even cut count
   on every non-oriented chordless cycle), relating `IsAdmissibleCut` for `companionPosCut` to
   `IsAdmissibleQuasiCartanCompanion`.
3. **Barot–Geiss–Zelevinsky / Seven $\mathbb{F}_2$-coboundary uniqueness**: proves by strong
   induction on closed-walk length and chord splitting that any two admissible quasi-Cartan
   companions of $(B, d)$ differ by a simultaneous row-and-column sign flip $D_\sigma A D_\sigma$
   (`exists_companionTupleSignFlip_eq_of_isAdmissible`), and for finite index sets by a finite
   sequence of vertex sign flips (`exists_companionSignFlipSeq_eq_of_isAdmissible`).
4. **Nontrivial positive and negative witnesses**: exhibits a chordless directed path and
   admissible cut on the cyclic $A_3$ exchange matrix (`isChordlessDirectedPath_cyclicA3_pair`,
   `isAdmissibleCut_companionPosCut_cyclicA3`), a non-chordless directed path on cyclic $A_3$
   (`not_isChordlessDirectedPath_cyclicA3_triple`), and proves that Seven's rank-$4$ tournament
   admits no admissible cut (`not_isAdmissibleCut_sevenTournamentMatrix`).

## Main declarations

- `TauCeti.HasDiagramEdge`, `Matrix.IsSkewSymmetrizer.hasDiagramEdge_iff`,
  `TauCeti.IsChordlessDirectedPath`, `TauCeti.companionPathPosCount`,
  `TauCeti.companionPathPosCount_le_one_of_length_le_two`: undirected diagram edges, chordless
  directed paths, and path positive-entry counts.
- `TauCeti.companionPosCut`, `TauCeti.IsQuasiCartanCompanion.s_mem_companionPosCut_iff`,
  `TauCeti.cycleCutCount`, `TauCeti.cycleCutCount_companionPosCut_eq`, `TauCeti.IsAdmissibleCut`,
  `TauCeti.isAdmissibleCut_companionPosCut_iff`,
  `TauCeti.IsAdmissibleCut.isAdmissibleQuasiCartanCompanion_of_companionPosCut`: positive companion
  cuts and Seven's admissible cuts.
- `TauCeti.exists_companionTupleSignFlip_eq_of_isAdmissible`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_iff_exists_companionTupleSignFlip`,
  `TauCeti.companionSignFlipSeq_nodup_eq_companionTupleSignFlip`,
  `TauCeti.exists_companionSignFlipSeq_eq_of_isAdmissible`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_iff_exists_companionSignFlipSeq`:
  $\mathbb{F}_2$-coboundary uniqueness of admissible quasi-Cartan companions up to simultaneous
  and iterated vertex sign flips.
- `TauCeti.isChordlessDirectedPath_cyclicA3_pair`,
  `TauCeti.not_isChordlessDirectedPath_cyclicA3_triple`,
  `TauCeti.isAdmissibleCut_companionPosCut_cyclicA3`,
  `TauCeti.not_isAdmissibleCut_sevenTournamentMatrix`: nontrivial positive and obstruction
  witnesses on `Fin 3` and `Fin 4`.
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Undirected Diagram Edges and Chordless Directed Paths -/

section DiagramEdgesAndPaths

/-- The underlying undirected exchange diagram of a square integer matrix $B$ has an **edge**
between distinct vertices $u$ and $v$ when at least one of $B_{u,v}$ or $B_{v,u}$ is nonzero. -/
def HasDiagramEdge {I : Type*} (B : Matrix I I ℤ) (u v : I) : Prop :=
  u ≠ v ∧ (B u v ≠ 0 ∨ B v u ≠ 0)

theorem hasDiagramEdge_def {I : Type*} (B : Matrix I I ℤ) (u v : I) :
    HasDiagramEdge B u v = (u ≠ v ∧ (B u v ≠ 0 ∨ B v u ≠ 0)) := rfl

@[simp, grind =]
theorem hasDiagramEdge_iff {I : Type*} (B : Matrix I I ℤ) (u v : I) :
    HasDiagramEdge B u v ↔ u ≠ v ∧ (B u v ≠ 0 ∨ B v u ≠ 0) := Iff.rfl

/-- Undirected diagram adjacency is symmetric. -/
theorem HasDiagramEdge.symm {I : Type*} {B : Matrix I I ℤ} {u v : I}
    (h : HasDiagramEdge B u v) : HasDiagramEdge B v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Commutativity of undirected diagram adjacency `HasDiagramEdge B`. -/
theorem hasDiagramEdge_comm {I : Type*} (B : Matrix I I ℤ) (u v : I) :
    HasDiagramEdge B u v ↔ HasDiagramEdge B v u :=
  ⟨HasDiagramEdge.symm, HasDiagramEdge.symm⟩

/-- Adjacent vertices in the undirected exchange diagram are distinct. -/
theorem HasDiagramEdge.ne {I : Type*} {B : Matrix I I ℤ} {u v : I}
    (h : HasDiagramEdge B u v) : u ≠ v :=
  h.1

/-- No vertex is adjacent to itself in the undirected exchange diagram. -/
theorem not_hasDiagramEdge_self {I : Type*} (B : Matrix I I ℤ) (u : I) :
    ¬ HasDiagramEdge B u u :=
  fun h ↦ h.1 rfl

/-- Decidability of `HasDiagramEdge` when the index type has decidable equality. -/
instance instDecidableHasDiagramEdge {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (u v : I) :
    Decidable (HasDiagramEdge B u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ (B u v ≠ 0 ∨ B v u ≠ 0)))

/-- For a skew-symmetrizable matrix $B$, two vertices are joined by an undirected diagram edge if
and only if the corresponding entry $B_{u,v}$ is nonzero. -/
theorem _root_.Matrix.IsSkewSymmetrizer.hasDiagramEdge_iff {I : Type*} {B : Matrix I I ℤ}
    {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) {u v : I} :
    HasDiagramEdge B u v ↔ B u v ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hne ↦ ⟨fun h ↦ hne (h ▸ hB.apply_self u), Or.inl hne⟩⟩
  rcases h.2 with huv | hvu
  · exact huv
  · exact mt hB.apply_eq_zero_iff.mp hvu

/-- A nonempty vertex list $p$ without repeated vertices is a **chordless directed path** in the
directed diagram $\Gamma(B)$ if every consecutive pair forms a directed arrow $p_r \to p_{r+1}$ and
no two non-consecutive vertices $p_r, p_s$ ($r + 2 \le s$) are joined by an undirected diagram
edge. -/
def IsChordlessDirectedPath {I : Type*} (B : Matrix I I ℤ) (p : List I) : Prop :=
  p ≠ [] ∧ p.Nodup ∧
    (∀ (r : ℕ) (hr : r + 1 < p.length), HasDiagramArrow B p[r] p[r + 1]) ∧
    (∀ (r s : ℕ) (hs : s < p.length) (hrs : r + 2 ≤ s), ¬ HasDiagramEdge B p[r] p[s])

theorem isChordlessDirectedPath_def {I : Type*} (B : Matrix I I ℤ) (p : List I) :
    IsChordlessDirectedPath B p = (p ≠ [] ∧ p.Nodup ∧
      (∀ (r : ℕ) (hr : r + 1 < p.length), HasDiagramArrow B p[r] p[r + 1]) ∧
      (∀ (r s : ℕ) (hs : s < p.length) (hrs : r + 2 ≤ s), ¬ HasDiagramEdge B p[r] p[s])) := rfl

/-- Equivalence unfolding `IsChordlessDirectedPath B p`. -/
@[grind =]
theorem isChordlessDirectedPath_iff {I : Type*} (B : Matrix I I ℤ) (p : List I) :
    IsChordlessDirectedPath B p ↔ p ≠ [] ∧ p.Nodup ∧
      (∀ (r : ℕ) (hr : r + 1 < p.length), HasDiagramArrow B p[r] p[r + 1]) ∧
      (∀ (r s : ℕ) (hs : s < p.length) (hrs : r + 2 ≤ s), ¬ HasDiagramEdge B p[r] p[s]) := Iff.rfl

/-- Every singleton vertex list is a chordless directed path. -/
theorem isChordlessDirectedPath_singleton {I : Type*} (B : Matrix I I ℤ) (u : I) :
    IsChordlessDirectedPath B [u] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton u, fun _ hr ↦ by simp at hr,
    fun _ _ hs hrs ↦ by simp at hs; omega⟩

/-- A two-vertex list $[u, v]$ is a chordless directed path if and only if $u \ne v$ and
$u \to v$ is a directed arrow in $\Gamma(B)$. -/
theorem isChordlessDirectedPath_pair_iff {I : Type*} (B : Matrix I I ℤ) (u v : I) :
    IsChordlessDirectedPath B [u, v] ↔ u ≠ v ∧ HasDiagramArrow B u v := by
  rw [isChordlessDirectedPath_iff]
  constructor
  · rintro ⟨-, hnd, harrow, -⟩
    exact ⟨(List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr, harrow 0 (by simp)⟩
  · rintro ⟨huv, harrow⟩
    refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [huv], List.nodup_singleton v⟩,
      fun r hr ↦ ?_, fun r s hs hrs ↦ by simp at hs; omega⟩
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    exact harrow

/-- The number of consecutive directed steps along a vertex path $p$ on which a matrix $A$ has a
strictly positive entry. -/
def companionPathPosCount {I : Type*} (A : Matrix I I ℤ) (p : List I) : ℕ :=
  (p.zip p.tail).countP fun e ↦ decide (0 < A e.1 e.2)

theorem companionPathPosCount_def {I : Type*} (A : Matrix I I ℤ) (p : List I) :
    companionPathPosCount A p = (p.zip p.tail).countP fun e ↦ decide (0 < A e.1 e.2) := rfl

@[simp]
theorem companionPathPosCount_nil {I : Type*} (A : Matrix I I ℤ) :
    companionPathPosCount A [] = 0 := rfl

@[simp]
theorem companionPathPosCount_singleton {I : Type*} (A : Matrix I I ℤ) (u : I) :
    companionPathPosCount A [u] = 0 := rfl

@[simp]
theorem companionPathPosCount_cons_cons {I : Type*} (A : Matrix I I ℤ) (u v : I) (tl : List I) :
    companionPathPosCount A (u :: v :: tl) =
      companionPathPosCount A (v :: tl) + if 0 < A u v then 1 else 0 := by
  by_cases h : 0 < A u v <;> simp [companionPathPosCount_def, h]

/-- Any path of length at most $2$ has at most one consecutive edge with positive companion
entry. -/
theorem companionPathPosCount_le_one_of_length_le_two {I : Type*} (A : Matrix I I ℤ)
    {p : List I} (hp : p.length ≤ 2) : companionPathPosCount A p ≤ 1 := by
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w, tl⟩⟩⟩
  · simp
  · simp
  · simp only [companionPathPosCount_cons_cons, companionPathPosCount_singleton, zero_add]
    split_ifs <;> omega
  · simp at hp

end DiagramEdgesAndPaths

/-! ### 2. Positive Companion Cuts and Seven's Admissible Cuts -/

section AdmissibleCuts

/-- The **positive companion cut** of a quasi-Cartan companion $A$ of $B$: the set of undirected
diagram edges $\{u, v\}$ on which $A_{u,v} > 0$ or $A_{v,u} > 0$. -/
def companionPosCut {I : Type*} (B A : Matrix I I ℤ) : Set (Sym2 I) :=
  {e | ∃ u v : I, e = s(u, v) ∧ HasDiagramEdge B u v ∧ (0 < A u v ∨ 0 < A v u)}

theorem companionPosCut_def {I : Type*} (B A : Matrix I I ℤ) :
    companionPosCut B A =
      {e | ∃ u v : I, e = s(u, v) ∧ HasDiagramEdge B u v ∧ (0 < A u v ∨ 0 < A v u)} := rfl

/-- Membership characterization for `companionPosCut B A` on unordered pairs `Sym2 I`. -/
theorem mem_companionPosCut_iff {I : Type*} (B A : Matrix I I ℤ) (e : Sym2 I) :
    e ∈ companionPosCut B A ↔
      ∃ u v : I, e = s(u, v) ∧ HasDiagramEdge B u v ∧ (0 < A u v ∨ 0 < A v u) := Iff.rfl

/-- Membership characterization for `s(u, v) ∈ companionPosCut B A` for arbitrary integer
matrices `B` and `A`. -/
theorem s_mem_companionPosCut_iff {I : Type*} (B A : Matrix I I ℤ) (u v : I) :
    s(u, v) ∈ companionPosCut B A ↔ HasDiagramEdge B u v ∧ (0 < A u v ∨ 0 < A v u) := by
  rw [mem_companionPosCut_iff]
  refine ⟨?_, fun ⟨hedge, hpos⟩ ↦ ⟨u, v, rfl, hedge, hpos⟩⟩
  rintro ⟨a, b, hab, hedge, hpos⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hedge, hpos⟩
  · exact ⟨hedge.symm, hpos.symm⟩

/-- For a quasi-Cartan companion $A$ of $(B, d)$, an unordered pair $\{u, v\}$ lies in
`companionPosCut B A` if and only if $\{u, v\}$ is a diagram edge and $0 < A_{u,v}$. -/
theorem IsQuasiCartanCompanion.s_mem_companionPosCut_iff {I : Type*} {B A : Matrix I I ℤ}
    {d : I → ℤ} (h : IsQuasiCartanCompanion B A d) (u v : I) :
    s(u, v) ∈ companionPosCut B A ↔ HasDiagramEdge B u v ∧ 0 < A u v := by
  rw [TauCeti.s_mem_companionPosCut_iff, h.apply_pos_iff (i := v) (j := u), or_self]

/-- The number of consecutive cyclic edges along a vertex list $c$ that belong to an edge set
$C \subseteq \mathrm{Sym}^2(I)$. -/
noncomputable def cycleCutCount {I : Type*} (C : Set (Sym2 I)) (c : List I) : ℕ :=
  (c.zip (c.rotate 1)).countP fun p ↦ @decide (s(p.1, p.2) ∈ C) (Classical.propDecidable _)

theorem cycleCutCount_def {I : Type*} (C : Set (Sym2 I)) (c : List I) :
    cycleCutCount C c =
      (c.zip (c.rotate 1)).countP fun p ↦ @decide (s(p.1, p.2) ∈ C) (Classical.propDecidable _) :=
  rfl

private theorem mem_zip_rotate_one_ne_and_edge {I : Type*} {B : Matrix I I ℤ} {w : List I}
    (hw : IsChordlessCycle B w) {u v : I} (he : (u, v) ∈ w.zip (w.rotate 1)) :
    u ≠ v ∧ HasDiagramEdge B u v := by
  obtain ⟨hlen, hnd, hchord⟩ := (isChordlessCycle_iff B w).mp hw
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
  have hidx' : idx < w.length := by
    simpa only [List.length_zip, List.length_rotate, min_self] using hidx
  rw [List.getElem_zip] at hget; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hget
  have huv : w[idx] ≠ (w.rotate 1)[idx]'(by simp [hidx']) := by
    rw [List.getElem_rotate]; intro hsame
    have hmod : idx = (idx + 1) % w.length :=
      (hnd.getElem_inj_iff (hi := hidx') (hj := Nat.mod_lt _ (by omega))).mp hsame
    rcases Nat.lt_or_ge (idx + 1) w.length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [show idx + 1 = w.length by omega, Nat.mod_self] at hmod; omega
  have hBne : B w[idx] ((w.rotate 1)[idx]'(by simp [hidx'])) ≠ 0 :=
    (hchord _ (List.getElem_mem hidx') _
      (List.mem_rotate.mp (List.getElem_mem (by simp [hidx']))) huv).mpr (Or.inl he)
  exact ⟨huv, huv, Or.inl hBne⟩

/-- Along any chordless cycle $c$ of $B$, the cut count of `companionPosCut B A` equals the
positive companion edge count `companionCyclePosCount A c`. -/
theorem cycleCutCount_companionPosCut_eq {I : Type*} {B A : Matrix I I ℤ} {d : I → ℤ}
    (h : IsQuasiCartanCompanion B A d) {c : List I} (hc : IsChordlessCycle B c) :
    cycleCutCount (companionPosCut B A) c = companionCyclePosCount A c := by
  rw [cycleCutCount_def, companionCyclePosCount_def]
  refine List.countP_congr fun ⟨u, v⟩ he ↦ ?_
  have hedge : HasDiagramEdge B u v := (mem_zip_rotate_one_ne_and_edge hc he).2
  by_cases hpos : 0 < A u v
  · simp [(h.s_mem_companionPosCut_iff u v).mpr ⟨hedge, hpos⟩, hpos]
  · simp [show s(u, v) ∉ companionPosCut B A from fun hm ↦
      hpos ((h.s_mem_companionPosCut_iff u v).mp hm).2, hpos]

/-- **Seven's admissible cut** of a square integer matrix $B$: a set $C \subseteq \mathrm{Sym}^2(I)$
of undirected diagram edges meeting every oriented chordless cycle in exactly one edge and every
non-oriented chordless cycle in an even number of edges. -/
@[mk_iff]
structure IsAdmissibleCut {I : Type*} (B : Matrix I I ℤ) (C : Set (Sym2 I)) : Prop where
  /-- Every element of $C$ is an undirected diagram edge of $B$. -/
  subset_edges : ∀ e ∈ C, ∃ u v : I, e = s(u, v) ∧ HasDiagramEdge B u v
  /-- Every oriented chordless cycle of $B$ contains exactly one edge from $C$. -/
  eq_one_of_isOrientedChordlessCycle :
    ∀ {c : List I}, IsOrientedChordlessCycle B c → cycleCutCount C c = 1
  /-- Every non-oriented chordless cycle of $B$ contains an even number of edges from $C$. -/
  even_of_isNonOrientedChordlessCycle :
    ∀ {c : List I}, IsNonOrientedChordlessCycle B c → Even (cycleCutCount C c)

/-- For a quasi-Cartan companion $A$ of $(B, d)$, its positive edge set `companionPosCut B A` is
an admissible cut if and only if $A$ has exactly one positive edge on every oriented chordless
cycle and an even number of positive edges on every non-oriented chordless cycle. -/
theorem isAdmissibleCut_companionPosCut_iff {I : Type*} {B A : Matrix I I ℤ} {d : I → ℤ}
    (h : IsQuasiCartanCompanion B A d) :
    IsAdmissibleCut B (companionPosCut B A) ↔
      (∀ c : List I, IsOrientedChordlessCycle B c → companionCyclePosCount A c = 1) ∧
      (∀ c : List I, IsNonOrientedChordlessCycle B c → Even (companionCyclePosCount A c)) := by
  rw [isAdmissibleCut_iff]
  refine ⟨fun ⟨_, hor, hnor⟩ ↦
      ⟨fun c hc ↦ (cycleCutCount_companionPosCut_eq h
          ((isOrientedChordlessCycle_iff B c).mp hc).1).symm.trans (hor hc),
        fun c hc ↦ (cycleCutCount_companionPosCut_eq h
          ((isNonOrientedChordlessCycle_iff B c).mp hc).1) ▸ hnor hc⟩,
    fun ⟨hor, hnor⟩ ↦ ⟨fun e he ↦ ?_,
      fun {c} hc ↦ (cycleCutCount_companionPosCut_eq h
        ((isOrientedChordlessCycle_iff B c).mp hc).1).trans (hor c hc),
      fun {c} hc ↦ (cycleCutCount_companionPosCut_eq h
        ((isNonOrientedChordlessCycle_iff B c).mp hc).1).symm ▸ hnor c hc⟩⟩
  obtain ⟨u, v, rfl, hedge, -⟩ := (mem_companionPosCut_iff B A e).mp he
  exact ⟨u, v, rfl, hedge⟩

/-- Any quasi-Cartan companion whose positive edge set is an admissible cut is an admissible
quasi-Cartan companion. -/
theorem IsAdmissibleCut.isAdmissibleQuasiCartanCompanion_of_companionPosCut {I : Type*}
    {B A : Matrix I I ℤ} {d : I → ℤ} (h : IsQuasiCartanCompanion B A d)
    (hcut : IsAdmissibleCut B (companionPosCut B A)) :
    IsAdmissibleQuasiCartanCompanion B A d := by
  obtain ⟨hor, hnor⟩ := (isAdmissibleCut_companionPosCut_iff h).mp hcut
  exact ⟨h, fun hc ↦ by rw [hor _ hc]; exact odd_one, fun hc ↦ hnor _ hc⟩

end AdmissibleCuts

/-! ### 3. $\mathbb{F}_2$-Coboundary Uniqueness of Admissible Quasi-Cartan Companions -/

section SignFlipUniqueness

private def listXor {α : Type*} (f : α → Bool) (l : List α) : Bool :=
  l.foldr (fun x acc ↦ xor (f x) acc) false

private theorem listXor_nil {α : Type*} (f : α → Bool) : listXor f [] = false := rfl

private theorem listXor_cons {α : Type*} (f : α → Bool) (a : α) (l : List α) :
    listXor f (a :: l) = xor (f a) (listXor f l) := rfl

private theorem listXor_append {α : Type*} (f : α → Bool) (l₁ l₂ : List α) :
    listXor f (l₁ ++ l₂) = xor (listXor f l₁) (listXor f l₂) := by
  induction l₁ with
  | nil => simp [listXor_nil]
  | cons a tl ih => simp [listXor_cons, ih]

private theorem listXor_perm {α : Type*} (f : α → Bool) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    listXor f l₁ = listXor f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listXor_cons, ih]
  | swap x y l => simp [listXor_cons, Bool.xor_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem listXor_eq_decide_odd_countP {α : Type*} (f : α → Bool) (l : List α) :
    listXor f l = decide (Odd (l.countP f)) := by
  induction l with
  | nil => simp [listXor_nil]
  | cons a tl ih =>
    rw [listXor_cons, ih, List.countP_cons]
    by_cases hodd : Odd (tl.countP f)
    · obtain ⟨k, hk⟩ := hodd; cases f a; · simp [hk]
      · simp [hk, Nat.odd_iff]; omega
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd; cases f a; · simp [hk, Nat.odd_iff]
      · simp [hk, Nat.odd_iff]; omega

private theorem listXor_xor {α : Type*} (f g : α → Bool) (l : List α) :
    listXor (fun x ↦ xor (f x) (g x)) l = xor (listXor f l) (listXor g l) := by
  induction l with
  | nil => simp [listXor_nil]
  | cons a tl ih =>
    simp only [listXor_cons, ih]
    cases f a <;> cases g a <;> cases listXor f tl <;> cases listXor g tl <;> rfl

private def zipRotate {I : Type*} (w : List I) : List (I × I) := w.zip (w.rotate 1)

private theorem length_zipRotate {I : Type*} (w : List I) : (zipRotate w).length = w.length := by
  simp [zipRotate]

private theorem getElem_zipRotate {I : Type*} (w : List I) {i : ℕ} (hi : i < w.length) :
    (zipRotate w)[i]'(by rw [length_zipRotate]; exact hi) =
      (w[i], w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))) := by
  simp [zipRotate, List.getElem_zip, List.getElem_rotate]

private theorem zipRotate_rotate {I : Type*} (w : List I) (k : ℕ) :
    zipRotate (w.rotate k) = (zipRotate w).rotate k := by
  refine List.ext_getElem (by simp [length_zipRotate]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < w.length := by simpa [length_zipRotate] using hi₁
  have hlen_pos : 0 < w.length := by omega
  have h1 : (zipRotate (w.rotate k))[i]'hi₁ =
      ((w.rotate k)[i]'(by simp [hi]),
        (w.rotate k)[(i + 1) % (w.rotate k).length]'(Nat.mod_lt _ (by simp [hlen_pos]))) :=
    getElem_zipRotate (w.rotate k) (by simp [hi])
  have h2 : ((zipRotate w).rotate k)[i]'hi₂ =
      (zipRotate w)[(i + k) % w.length]'(by
        rw [length_zipRotate]; exact Nat.mod_lt _ hlen_pos) := by
    simp [List.getElem_rotate, length_zipRotate]
  rw [h1, h2, getElem_zipRotate w (Nat.mod_lt _ hlen_pos)]
  simp only [List.getElem_rotate, List.length_rotate, Prod.mk.injEq, true_and]
  congr 1; rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

private theorem zipRotate_split_eq {I : Type*} (w : List I) {m : ℕ}
    (hm0 : 0 < m) (hm : m < w.length) (heq : w[0]'(by omega) = w[m]'hm) :
    zipRotate w = zipRotate (w.take m) ++ zipRotate (w.drop m) := by
  have hlt1 : (w.take m).length = m := List.length_take_of_le (by omega)
  have hlt2 : (w.drop m).length = w.length - m := List.length_drop
  refine List.ext_getElem (by simp [length_zipRotate, hlt1, hlt2]; omega) fun i hi₁ hi₂ ↦ ?_
  have hi : i < w.length := by rwa [length_zipRotate] at hi₁
  rw [getElem_zipRotate w hi]
  by_cases him : i < m
  · rw [List.getElem_append_left (by rw [length_zipRotate, hlt1]; exact him),
      getElem_zipRotate (w.take m) (by rw [hlt1]; exact him)]
    simp only [List.getElem_take, hlt1, Prod.mk.injEq, true_and]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt him) with hlt | heqm
    · congr 1; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    · have h1 : (i + 1) % w.length = m := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (i + 1) % m = 0 := by rw [show i + 1 = m by omega, Nat.mod_self]
      simp only [h1, h2]; exact heq.symm
  · rw [List.getElem_append_right (by rw [length_zipRotate, hlt1]; omega)]
    have hidx : i - (zipRotate (w.take m)).length = i - m := by rw [length_zipRotate, hlt1]
    have hsub : i - m < (w.drop m).length := by rw [hlt2]; omega
    have hrhs : (zipRotate (w.drop m))[i - (zipRotate (w.take m)).length]'(by
        rw [hidx, length_zipRotate]; exact hsub) =
        (w[m + (i - m)]'(by omega), w[m + (i - m + 1) % (w.length - m)]'(by
          have := Nat.mod_lt (i - m + 1) (by omega : 0 < w.length - m); omega)) := by
      simp only [hidx, getElem_zipRotate (w.drop m) hsub, List.getElem_drop, hlt2]
    rw [hrhs, Prod.mk.injEq]
    refine ⟨by congr 1; omega, ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | hlast
    · congr 1; rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
    · have h1 : (i + 1) % w.length = 0 := by rw [show i + 1 = w.length by omega, Nat.mod_self]
      have h2 : m + (i - m + 1) % (w.length - m) = m := by
        rw [show i - m + 1 = w.length - m by omega, Nat.mod_self, Nat.add_zero]
      simp only [h1, h2]; exact heq

private theorem zipRotate_chord_left {I : Type*} (w : List I) {m : ℕ} (hm : m < w.length) :
    zipRotate (w.take (m + 1)) = (zipRotate w).take m ++ [(w[m]'hm, w[0]'(by omega))] := by
  have hlt : (w.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
  have htz : ((zipRotate w).take m).length = m := by
    rw [List.length_take, length_zipRotate]; omega
  refine List.ext_getElem (by simp [length_zipRotate, hlt, htz]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < m + 1 := by rwa [length_zipRotate, hlt] at hi₁
  rw [getElem_zipRotate (w.take (m + 1)) (by rw [hlt]; exact hi)]
  by_cases him : i < m
  · rw [List.getElem_append_left (by rw [htz]; exact him)]
    simp only [List.getElem_take, hlt]; rw [getElem_zipRotate w (by omega)]
    simp only [Prod.mk.injEq, true_and]
    congr 1; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have himeq : i = m := by omega
    subst himeq; rw [List.getElem_append_right (by rw [htz])]
    simp only [htz, Nat.sub_self, List.getElem_singleton, List.getElem_take, hlt, Nat.mod_self]

private theorem zipRotate_chord_right {I : Type*} (w : List I) {m : ℕ}
    (hm0 : 0 < m) (hm : m < w.length) :
    zipRotate (w.drop m ++ [w[0]'(by omega)]) =
      (zipRotate w).drop m ++ [(w[0]'(by omega), w[m]'hm)] := by
  set w₂ := w.drop m ++ [w[0]'(by omega)]
  have hlen2 : w₂.length = w.length - m + 1 := by simp [w₂]
  have hdz : ((zipRotate w).drop m).length = w.length - m := by
    rw [List.length_drop, length_zipRotate]
  refine List.ext_getElem (by simp [length_zipRotate, hlen2, hdz]) fun j hj₁ hj₂ ↦ ?_
  have hj : j < w.length - m + 1 := by rwa [length_zipRotate, hlen2] at hj₁
  rw [getElem_zipRotate w₂ (by rw [hlen2]; exact hj)]
  by_cases hjm : j < w.length - m
  · rw [List.getElem_append_left (as := (zipRotate w).drop m) (by rw [hdz]; exact hjm),
      List.getElem_drop, getElem_zipRotate w (by omega)]
    have hj_drop : j < (w.drop m).length := by simp; omega
    have hfst : w₂[j]'(by rw [hlen2]; exact hj) = w[m + j]'(by omega) := by
      simp [w₂, List.getElem_append_left hj_drop]
    rw [hfst]; refine Prod.ext rfl ?_
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hjm) with hlt | hlast
    · have hj1 : j + 1 < (w.drop m).length := by simp; omega
      have hmod1 : (j + 1) % w₂.length = j + 1 := by rw [hlen2, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (m + j + 1) % w.length = m + j + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1, hmod2, w₂, List.getElem_append_left hj1, List.getElem_drop]; congr 1
    · have hj1 : (w.drop m).length ≤ j + 1 := by simp; omega
      have hmod1 : (j + 1) % w₂.length = j + 1 := by rw [hlen2, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (m + j + 1) % w.length = 0 := by
        rw [show m + j + 1 = w.length by omega, Nat.mod_self]
      simp only [hmod1, hmod2, w₂, List.getElem_append_right hj1, List.length_drop]
      simp [show j + 1 - (w.length - m) = 0 by omega]
  · have hjeq : j = w.length - m := by omega
    subst hjeq
    rw [List.getElem_append_right (as := (zipRotate w).drop m) (by rw [hdz])]
    have hge : (w.drop m).length ≤ w.length - m := by simp
    have hlt0 : 0 < (w.drop m).length := by simp; omega
    have hmod : (w.length - m + 1) % w₂.length = 0 := by rw [hlen2, Nat.mod_self]
    simp only [hdz, Nat.sub_self, List.getElem_singleton, hmod, Prod.mk.injEq]
    exact ⟨by simp [w₂, List.getElem_append_right hge],
      by simp [w₂, List.getElem_append_left hlt0]⟩

private def IsClosedWalk {I : Type*} (B : Matrix I I ℤ) (w : List I) : Prop :=
  ∀ e ∈ zipRotate w, HasDiagramEdge B e.1 e.2

private theorem isClosedWalk_rotate {I : Type*} {B : Matrix I I ℤ} {w : List I}
    (hw : IsClosedWalk B w) (k : ℕ) : IsClosedWalk B (w.rotate k) := fun e he ↦
  hw e (List.mem_rotate.mp (zipRotate_rotate w k ▸ he))

private theorem listXor_zipRotate_rotate {I : Type*} (f : I × I → Bool) (w : List I) (k : ℕ) :
    listXor f (zipRotate (w.rotate k)) = listXor f (zipRotate w) := by
  rw [zipRotate_rotate]; exact listXor_perm f (List.rotate_perm _ _)

private theorem closedWalk_xor_false {I : Type*} {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) (δ : I → I → Bool)
    (hδ_symm : ∀ u v : I, δ u v = δ v u)
    (hδ_chordless : ∀ w : List I, IsChordlessCycle B w →
      listXor (fun e : I × I ↦ δ e.1 e.2) (zipRotate w) = false) :
    ∀ w : List I, IsClosedWalk B w →
      listXor (fun e : I × I ↦ δ e.1 e.2) (zipRotate w) = false := by
  classical
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hwalk
    match n with
    | 0 => have hw0 : w = [] := List.eq_nil_of_length_eq_zero hn; subst hw0; rfl
    | 1 =>
      rcases w with _ | ⟨u, _ | _⟩ <;> simp at hn
      exact absurd (hwalk (u, u) (by simp [zipRotate])) (not_hasDiagramEdge_self B u)
    | 2 =>
      rcases w with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hn
      simp [zipRotate, listXor_cons, listXor_nil, hδ_symm v u]
    | k + 3 =>
      by_cases hnd : w.Nodup
      · by_cases hcc : IsChordlessCycle B w
        · exact hδ_chordless w hcc
        · rw [isChordlessCycle_iff] at hcc; push Not at hcc
          obtain ⟨u, hu, v, hv, huv, hiff⟩ := hcc (by omega) hnd
          rcases hiff with ⟨hBne, hnot1, hnot2⟩ | ⟨hB0, hmem | hmem⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
            set w' := w.rotate i
            have hlen' : w'.length = k + 3 := by simp [w', hn]
            have hwalk' : IsClosedWalk B w' := isClosedWalk_rotate hwalk i
            have hw'0 : w'[0]'(by omega) = w[i]'hi := by
              simp [w', List.getElem_rotate, Nat.mod_eq_of_lt hi]
            have hv' : v ∈ w' := List.mem_rotate.mpr hv
            obtain ⟨m, hm, hvm⟩ := List.mem_iff_getElem.mp hv'
            have hm0 : m ≠ 0 := by rintro rfl; exact huv (hw'0.symm.trans hvm)
            have hm1 : m ≠ 1 := by
              rintro rfl
              have hget := getElem_zipRotate w' (i := 0) (by omega)
              have hmod : (0 + 1) % w'.length = 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod] at hget
              have hmem : (w'[0]'(by omega), w'[1]'hm) ∈ zipRotate w' :=
                hget ▸ List.getElem_mem (by rw [length_zipRotate]; omega)
              rw [hw'0, hvm, zipRotate_rotate] at hmem
              exact hnot1 (List.mem_rotate.mp hmem)
            have hmlast : m ≠ w'.length - 1 := by
              intro hlast
              have hget := getElem_zipRotate w' (i := w'.length - 1) (by omega)
              have hmod : (w'.length - 1 + 1) % w'.length = 0 := by
                rw [show w'.length - 1 + 1 = w'.length by omega, Nat.mod_self]
              simp only [hmod] at hget
              have hmem : (w'[w'.length - 1]'(by omega), w'[0]'(by omega)) ∈ zipRotate w' :=
                hget ▸ List.getElem_mem (by rw [length_zipRotate]; omega)
              have hvlast : w'[w'.length - 1]'(by omega) = v := by simpa only [← hlast] using hvm
              rw [hw'0, hvlast, zipRotate_rotate] at hmem
              exact hnot2 (List.mem_rotate.mp hmem)
            have hchord : HasDiagramEdge B (w'[0]'(by omega)) (w'[m]'hm) := by
              rw [hw'0, hvm]; exact hB.hasDiagramEdge_iff.mpr hBne
            set w₁ := w'.take (m + 1)
            set w₂ := w'.drop m ++ [w'[0]'(by omega)]
            have hwalk₁ : IsClosedWalk B w₁ := fun e he ↦ by
              rw [zipRotate_chord_left w' hm, List.mem_append, List.mem_singleton] at he
              rcases he with htake | rfl
              · exact hwalk' e (List.mem_of_mem_take htake)
              · exact hchord.symm
            have hwalk₂ : IsClosedWalk B w₂ := fun e he ↦ by
              rw [zipRotate_chord_right w' (by omega) hm, List.mem_append, List.mem_singleton] at he
              rcases he with hdrop | rfl
              · exact hwalk' e (List.mem_of_mem_drop hdrop)
              · exact hchord
            have hxor₁ := ih w₁.length (by simp [w₁, hlen']; omega) w₁ rfl hwalk₁
            have hxor₂ := ih w₂.length (by simp [w₂, hlen']; omega) w₂ rfl hwalk₂
            rw [zipRotate_chord_left w' hm, listXor_append, listXor_cons, listXor_nil,
              Bool.xor_false] at hxor₁
            rw [zipRotate_chord_right w' (by omega) hm, listXor_append, listXor_cons, listXor_nil,
              Bool.xor_false] at hxor₂
            rw [← listXor_zipRotate_rotate _ w i, ← List.take_append_drop m (zipRotate w'),
              listXor_append]
            have hcomb : xor (xor (listXor (fun e : I × I ↦ δ e.1 e.2) ((zipRotate w').take m))
                  (δ (w'[m]'hm) (w'[0]'(by omega))))
                (xor (listXor (fun e : I × I ↦ δ e.1 e.2) ((zipRotate w').drop m))
                  (δ (w'[0]'(by omega)) (w'[m]'hm))) = false := by rw [hxor₁, hxor₂]; rfl
            rw [hδ_symm (w'[m]'hm)] at hcomb
            generalize listXor (fun e : I × I ↦ δ e.1 e.2) ((zipRotate w').take m) = a at hcomb ⊢
            generalize listXor (fun e : I × I ↦ δ e.1 e.2) ((zipRotate w').drop m) = b at hcomb ⊢
            generalize δ (w'[0]'(by omega)) (w'[m]'hm) = x at hcomb
            cases a <;> cases b <;> cases x <;> simp_all
          · exact absurd hB0 (hB.hasDiagramEdge_iff.mp (hwalk _ hmem))
          · exact absurd hB0 (hB.hasDiagramEdge_iff.mp (hwalk _ hmem).symm)
      · simp only [List.nodup_iff_injective_getElem, Function.Injective, not_forall] at hnd
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
        have hij : i ≠ j := fun h ↦ hne (Fin.ext h)
        wlog hlt : i < j generalizing i j
        · exact this j hj i hi heq.symm (Ne.symm hne) hij.symm (by omega)
        set w' := w.rotate i
        have hlen' : w'.length = k + 3 := by simp [w', hn]
        have hwalk' : IsClosedWalk B w' := isClosedWalk_rotate hwalk i
        set m := j - i
        have hw'eq : w'[0]'(by omega) = w'[m]'(by omega) := by
          simp only [w', m, List.getElem_rotate, Nat.zero_add,
            show j - i + i = j by omega, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
          exact heq
        have hsplit := zipRotate_split_eq w' (by omega) (by omega) hw'eq
        have hwalk₁ : IsClosedWalk B (w'.take m) := fun e he ↦
          hwalk' e (hsplit.symm ▸ List.mem_append_left _ he)
        have hwalk₂ : IsClosedWalk B (w'.drop m) := fun e he ↦
          hwalk' e (hsplit.symm ▸ List.mem_append_right _ he)
        have hxor₁ := ih (w'.take m).length (by simp [hlen']; omega) (w'.take m) rfl hwalk₁
        have hxor₂ := ih (w'.drop m).length (by simp [hlen']; omega) (w'.drop m) rfl hwalk₂
        rw [← listXor_zipRotate_rotate _ w i, hsplit, listXor_append, hxor₁, hxor₂]; rfl

private inductive WalkParity {I : Type*} (B : Matrix I I ℤ) (δ : I → I → Bool) :
    I → I → Bool → Prop
  | refl (u : I) : WalkParity B δ u u false
  | step {u v w : I} {b : Bool} :
      WalkParity B δ u v b → HasDiagramEdge B v w → WalkParity B δ u w (xor b (δ v w))

private theorem walkParity_trans {I : Type*} {B : Matrix I I ℤ} {δ : I → I → Bool}
    {u v w : I} {b₁ b₂ : Bool} (h₁ : WalkParity B δ u v b₁) (h₂ : WalkParity B δ v w b₂) :
    WalkParity B δ u w (xor b₁ b₂) := by
  induction h₂ with
  | refl => simpa using h₁
  | step _ hedge ih => rw [← Bool.xor_assoc]; exact ih.step hedge

private theorem walkParity_symm {I : Type*} {B : Matrix I I ℤ} {δ : I → I → Bool}
    (hδ_symm : ∀ u v : I, δ u v = δ v u)
    {u v : I} {b : Bool} (h : WalkParity B δ u v b) : WalkParity B δ v u b := by
  induction h with
  | refl => exact WalkParity.refl _
  | @step v' w' b' _ hedge ih =>
    have h1 : WalkParity B δ w' v' (δ w' v') := by
      simpa using (WalkParity.refl w').step hedge.symm
    rw [Bool.xor_comm, hδ_symm v' w']
    exact walkParity_trans h1 ih

private theorem zip_tail_append_singleton {I : Type*} (w : List I) (hne : w ≠ []) (v : I) :
    (w ++ [v]).zip (w ++ [v]).tail =
      w.zip w.tail ++
        [(w[w.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega), v)] := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, tl, rfl⟩
  induction tl generalizing a with
  | nil => simp
  | cons b tl' ih =>
    simpa [List.cons_append] using congrArg (List.cons (a, b)) (ih b (List.cons_ne_nil _ _))

private theorem walkParity_to_closedWalk {I : Type*} {B : Matrix I I ℤ} {δ : I → I → Bool}
    {u v : I} {b : Bool} (h : WalkParity B δ u v b) :
    (u = v ∧ b = false) ∨
      ∃ w : List I, ∃ hne : w ≠ [], w[0]'(List.length_pos_of_ne_nil hne) = u ∧
        (∀ (r : ℕ) (hr : r + 1 < w.length), HasDiagramEdge B w[r] w[r + 1]) ∧
        HasDiagramEdge B (w[w.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) v ∧
        xor (listXor (fun e : I × I ↦ δ e.1 e.2) (w.zip w.tail))
          (δ (w[w.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) v) = b := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @step v' x b' _ hedge ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨w, hne, hw0, hstep, hlast, hxor⟩
    · exact ⟨[u], List.cons_ne_nil _ _, rfl, fun _ hr ↦ by simp at hr, hedge, by simp [listXor_nil]⟩
    · refine ⟨w ++ [v'], List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _),
        by rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]; exact hw0, ?_, ?_, ?_⟩
      · intro r hr
        have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hne
        have hr' : r + 1 < w.length + 1 := by simpa using hr
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr') with hlt | hlast_r
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hstep r hlt
        · have hreq : r = w.length - 1 := by omega
          subst hreq; rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simpa [show w.length - 1 + 1 - w.length = 0 by omega] using hlast
      · rw [List.getElem_append_right (by simp)]
        simpa [show (w ++ [v']).length - 1 - w.length = 0 by simp] using hedge
      · rw [zip_tail_append_singleton w hne v', listXor_append, listXor_cons, listXor_nil,
          Bool.xor_false, List.getElem_append_right (by simp)]
        simp only [show (w ++ [v']).length - 1 - w.length = 0 by simp, List.getElem_singleton]
        rw [hxor]

private theorem zipRotate_eq_zip_tail_append {I : Type*} {w : List I} (hne : w ≠ []) :
    zipRotate w =
      w.zip w.tail ++
        [(w[w.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega),
          w[0]'(List.length_pos_of_ne_nil hne))] := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have hlen_zt : (w.zip w.tail).length = w.length - 1 := by
    rw [List.length_zip, List.length_tail]; omega
  refine List.ext_getElem (by simp [length_zipRotate, hlen_zt]; omega) fun i hi₁ hi₂ ↦ ?_
  have hi : i < w.length := by rwa [length_zipRotate] at hi₁
  rw [getElem_zipRotate w hi]
  by_cases hil : i < w.length - 1
  · rw [List.getElem_append_left (by rw [hlen_zt]; exact hil), List.getElem_zip, List.getElem_tail]
    simp only [Prod.mk.injEq, true_and]; congr 1; exact Nat.mod_eq_of_lt (by omega)
  · have hieq : i = w.length - 1 := by omega
    subst hieq; rw [List.getElem_append_right (by rw [hlen_zt])]
    simp only [hlen_zt, Nat.sub_self, List.getElem_singleton,
      show w.length - 1 + 1 = w.length by omega, Nat.mod_self]

private theorem walkParity_self_eq_false {I : Type*} {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) (δ : I → I → Bool)
    (hδ_symm : ∀ u v : I, δ u v = δ v u)
    (hδ_chordless : ∀ w : List I, IsChordlessCycle B w →
      listXor (fun e : I × I ↦ δ e.1 e.2) (zipRotate w) = false)
    {u : I} {b : Bool} (h : WalkParity B δ u u b) : b = false := by
  rcases walkParity_to_closedWalk h with ⟨-, rfl⟩ | ⟨w, hne, hw0, hstep, hlast, hxor⟩
  · rfl
  · have hwalk : IsClosedWalk B w := fun e he ↦ by
      rw [zipRotate_eq_zip_tail_append hne, List.mem_append, List.mem_singleton] at he
      rcases he with hzt | rfl
      · obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hzt
        have hr' : r + 1 < w.length := by rw [List.length_zip, List.length_tail] at hr; omega
        rw [List.getElem_zip, List.getElem_tail] at hget; exact hget ▸ hstep r hr'
      · rw [hw0]; exact hlast
    have hzero := closedWalk_xor_false hB δ hδ_symm hδ_chordless w hwalk
    rw [zipRotate_eq_zip_tail_append hne, listXor_append, listXor_cons, listXor_nil,
      Bool.xor_false, hw0, hxor] at hzero
    exact hzero

private theorem exists_edge_potential {I : Type*} {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) (δ : I → I → Bool)
    (hδ_symm : ∀ u v : I, δ u v = δ v u)
    (hδ_chordless : ∀ w : List I, IsChordlessCycle B w →
      listXor (fun e : I × I ↦ δ e.1 e.2) (zipRotate w) = false) :
    ∃ s : I → Bool, ∀ u v : I, HasDiagramEdge B u v → xor (s u) (s v) = δ u v := by
  classical
  let setoid : Setoid I :=
    { r := Relation.ReflTransGen (HasDiagramEdge B)
      iseqv := ⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hedge ih => exact Relation.ReflTransGen.head hedge.symm ih,
        Relation.ReflTransGen.trans⟩ }
  have hex_wp : ∀ u v : I, setoid.r u v → ∃ b : Bool, WalkParity B δ u v b := fun u v huv ↦ by
    induction huv with
    | refl => exact ⟨false, WalkParity.refl u⟩
    | tail _ hedge ih => obtain ⟨b, hb⟩ := ih; exact ⟨xor b (δ _ _), hb.step hedge⟩
  have huniq : ∀ {u v : I} {b₁ b₂ : Bool},
      WalkParity B δ u v b₁ → WalkParity B δ u v b₂ → b₁ = b₂ := fun {u v b₁ b₂} h₁ h₂ ↦ by
    have hfalse := walkParity_self_eq_false hB δ hδ_symm hδ_chordless
      (walkParity_trans h₁ (walkParity_symm hδ_symm h₂))
    cases b₁ <;> cases b₂ <;> simp_all
  let rep : I → I := fun u ↦ @Quotient.out I setoid (@Quotient.mk' I setoid u)
  have hrep_rel : ∀ u : I, setoid.r (rep u) u := fun u ↦
    @Quotient.exact I setoid (rep u) u (@Quotient.out_eq I setoid (@Quotient.mk' I setoid u))
  let s : I → Bool := fun u ↦ Classical.choose (hex_wp (rep u) u (hrep_rel u))
  have hs : ∀ u : I, WalkParity B δ (rep u) u (s u) := fun u ↦
    Classical.choose_spec (hex_wp (rep u) u (hrep_rel u))
  refine ⟨s, fun u v huv ↦ ?_⟩
  have hrep_eq : rep u = rep v :=
    congrArg (@Quotient.out I setoid)
      (@Quotient.sound I setoid u v (Relation.ReflTransGen.single huv))
  have heq : xor (s u) (δ u v) = s v := huniq ((hs u).step huv) (hrep_eq ▸ hs v)
  cases hsu : s u <;> cases hsv : s v <;> cases hd : δ u v <;> simp_all

/-- **Barot–Geiss–Zelevinsky / Seven uniqueness theorem (simultaneous sign-flip form)**: any two
admissible quasi-Cartan companions of the same skew-symmetrizable matrix $(B, d)$ are related by a
simultaneous row-and-column sign flip $D_\sigma A D_\sigma$ for some sign tuple
$\sigma \in \{+1, -1\}^I$. -/
theorem exists_companionTupleSignFlip_eq_of_isAdmissible {I : Type*} {B A A' : Matrix I I ℤ}
    {d : I → ℤ} (hA : IsAdmissibleQuasiCartanCompanion B A d)
    (hA' : IsAdmissibleQuasiCartanCompanion B A' d) :
    ∃ σ : I → ℤ, (∀ i : I, σ i = 1 ∨ σ i = -1) ∧ companionTupleSignFlip σ A = A' := by
  let δ : I → I → Bool := fun u v ↦ xor (decide (0 < A u v)) (decide (0 < A' u v))
  have hδ_symm : ∀ u v : I, δ u v = δ v u := fun u v ↦ by
    simp only [δ, hA.isQuasiCartanCompanion.apply_pos_iff (i := u) (j := v),
      hA'.isQuasiCartanCompanion.apply_pos_iff (i := u) (j := v)]
  have hδ_chordless : ∀ w : List I, IsChordlessCycle B w →
      listXor (fun e : I × I ↦ δ e.1 e.2) (zipRotate w) = false := fun w hw ↦ by
    rw [listXor_xor, listXor_eq_decide_odd_countP, listXor_eq_decide_odd_countP]
    change xor (decide (Odd (companionCyclePosCount A w)))
      (decide (Odd (companionCyclePosCount A' w))) = false
    by_cases hor : IsOrientedChordlessCycle B w
    · simp [hA.odd_of_isOrientedChordlessCycle hor, hA'.odd_of_isOrientedChordlessCycle hor]
    · have hnor : IsNonOrientedChordlessCycle B w :=
        (isNonOrientedChordlessCycle_iff B w).mpr ⟨hw, hor⟩
      simp [Nat.not_odd_iff_even.mpr (hA.even_of_isNonOrientedChordlessCycle hnor),
        Nat.not_odd_iff_even.mpr (hA'.even_of_isNonOrientedChordlessCycle hnor)]
  obtain ⟨s, hs⟩ :=
    exists_edge_potential hA.isQuasiCartanCompanion.isSkewSymmetrizer δ hδ_symm hδ_chordless
  refine ⟨fun i ↦ if s i then -1 else 1, fun i ↦ by cases s i <;> simp, ?_⟩
  ext i j; simp only [companionTupleSignFlip_apply]
  obtain rfl | hij := eq_or_ne i j
  · rw [hA.isQuasiCartanCompanion.diag i, hA'.isQuasiCartanCompanion.diag i]
    cases s i <;> norm_num
  · have habs : |A i j| = |A' i j| :=
      (hA.isQuasiCartanCompanion.abs_offDiag i j hij).trans
        (hA'.isQuasiCartanCompanion.abs_offDiag i j hij).symm
    by_cases hB0 : B i j = 0
    · have hA0 : A i j = 0 := abs_eq_zero.mp <| by
        rw [hA.isQuasiCartanCompanion.abs_offDiag i j hij, hB0, abs_zero]
      have hA'0 : A' i j = 0 := abs_eq_zero.mp <| by
        rw [hA'.isQuasiCartanCompanion.abs_offDiag i j hij, hB0, abs_zero]
      rw [hA0, hA'0, mul_zero]
    · have hxor := hs i j (hA.isQuasiCartanCompanion.isSkewSymmetrizer.hasDiagramEdge_iff.mpr hB0)
      have hAne : A i j ≠ 0 := fun h0 ↦ hB0 <| abs_eq_zero.mp <| by
        rw [← hA.isQuasiCartanCompanion.abs_offDiag i j hij, h0, abs_zero]
      rcases abs_eq_abs.mp habs.symm with heq | heq
      · have hss : s i = s j := by
          have : xor (s i) (s j) = false := by simpa [δ, heq] using hxor
          cases hsi : s i <;> cases hsj : s j <;> simp_all
        rw [hss, heq]; cases s j <;> simp
      · have hpos : decide (0 < A' i j) = !decide (0 < A i j) := by
          rw [heq]; rcases lt_or_gt_of_ne hAne with h | h <;> simp [h, h.not_gt]
        have hss : s i = !s j := by
          have : xor (s i) (s j) = true := by
            rw [hxor]; dsimp only [δ]; rw [hpos]; cases decide (0 < A i j) <;> rfl
          cases hsi : s i <;> cases hsj : s j <;> simp_all
        rw [hss, heq]; cases s j <;> simp

/-- Given one admissible quasi-Cartan companion $A$ of $(B, d)$, another matrix $A'$ is an
admissible quasi-Cartan companion of $(B, d)$ if and only if $A' = D_\sigma A D_\sigma$ for some
sign tuple $\sigma \in \{+1, -1\}^I$. -/
theorem isAdmissibleQuasiCartanCompanion_iff_exists_companionTupleSignFlip {I : Type*}
    {B A A' : Matrix I I ℤ} {d : I → ℤ} (hA : IsAdmissibleQuasiCartanCompanion B A d) :
    IsAdmissibleQuasiCartanCompanion B A' d ↔
      ∃ σ : I → ℤ, (∀ i : I, σ i = 1 ∨ σ i = -1) ∧ companionTupleSignFlip σ A = A' :=
  ⟨exists_companionTupleSignFlip_eq_of_isAdmissible hA,
    fun ⟨_, hσ, heq⟩ ↦ heq ▸ hA.companionTupleSignFlip hσ⟩

private theorem companionSignFlip_eq_companionTupleSignFlip {I : Type*} [DecidableEq I]
    (A : Matrix I I ℤ) (k : I) :
    companionSignFlip A k = companionTupleSignFlip (fun i ↦ if i = k then -1 else 1) A := by
  ext i j; simp only [companionSignFlip_apply, companionTupleSignFlip_apply]
  obtain rfl | hij := eq_or_ne i j
  · by_cases hik : i = k <;> simp [hik]
  · simp only [hij, ite_false]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · simp [hik, hjk]
    · simp [hik, hjk]
    · simp [hik, hjk]

private theorem companionTupleSignFlip_comp {I : Type*} (τ σ : I → ℤ) (A : Matrix I I ℤ) :
    companionTupleSignFlip τ (companionTupleSignFlip σ A) =
      companionTupleSignFlip (fun i ↦ τ i * σ i) A := by
  ext i j; simp only [companionTupleSignFlip_apply]; ring

/-- Applying a duplicate-free sequence of vertex sign flips `ks` coincides with the simultaneous
tuple sign flip sending vertices in `ks` to $-1$ and all other vertices to $+1$. -/
theorem companionSignFlipSeq_nodup_eq_companionTupleSignFlip {I : Type*} [DecidableEq I]
    (A : Matrix I I ℤ) {ks : List I} (hnd : ks.Nodup) :
    companionSignFlipSeq A ks = companionTupleSignFlip (fun i ↦ if i ∈ ks then -1 else 1) A := by
  induction ks generalizing A with
  | nil => ext i j; simp [companionSignFlipSeq_nil, companionTupleSignFlip_apply]
  | cons k tl ih =>
    obtain ⟨hk_not_mem, htl_nd⟩ := List.nodup_cons.mp hnd
    rw [companionSignFlipSeq_cons, ih (companionSignFlip A k) htl_nd,
      companionSignFlip_eq_companionTupleSignFlip, companionTupleSignFlip_comp]
    congr 1; funext i
    by_cases hik : i = k
    · subst hik; simp [hk_not_mem]
    · by_cases hitl : i ∈ tl <;> simp [hik, hitl]

/-- **Barot–Geiss–Zelevinsky / Seven uniqueness theorem (finite vertex sign-flip form)**: on a
finite index set, any two admissible quasi-Cartan companions of $(B, d)$ are connected by a
duplicate-free finite sequence of vertex sign flips. -/
theorem exists_companionSignFlipSeq_eq_of_isAdmissible {I : Type*} [Finite I] [DecidableEq I]
    {B A A' : Matrix I I ℤ} {d : I → ℤ} (hA : IsAdmissibleQuasiCartanCompanion B A d)
    (hA' : IsAdmissibleQuasiCartanCompanion B A' d) :
    ∃ ks : List I, ks.Nodup ∧ companionSignFlipSeq A ks = A' := by
  obtain ⟨σ, hσ, hfl⟩ := exists_companionTupleSignFlip_eq_of_isAdmissible hA hA'
  let _ : Fintype I := Fintype.ofFinite I
  let ks : List I := (Finset.univ.filter fun i : I ↦ σ i = -1).toList
  refine ⟨ks, Finset.nodup_toList _, ?_⟩
  rw [companionSignFlipSeq_nodup_eq_companionTupleSignFlip A (Finset.nodup_toList _)]
  have hfun : (fun i : I ↦ if i ∈ ks then (-1 : ℤ) else 1) = σ := by
    funext i; simp only [ks, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hσ i with hi | hi <;> simp [hi]
  rw [hfun, hfl]

/-- On a finite index set, given one admissible quasi-Cartan companion $A$ of $(B, d)$, another
matrix $A'$ is an admissible quasi-Cartan companion of $(B, d)$ if and only if $A'$ is obtained
from $A$ by a finite sequence of vertex sign flips. -/
theorem isAdmissibleQuasiCartanCompanion_iff_exists_companionSignFlipSeq {I : Type*} [Finite I]
    [DecidableEq I] {B A A' : Matrix I I ℤ} {d : I → ℤ}
    (hA : IsAdmissibleQuasiCartanCompanion B A d) :
    IsAdmissibleQuasiCartanCompanion B A' d ↔ ∃ ks : List I, companionSignFlipSeq A ks = A' :=
  ⟨fun hA' ↦ let ⟨ks, _, hks⟩ := exists_companionSignFlipSeq_eq_of_isAdmissible hA hA'; ⟨ks, hks⟩,
    fun ⟨_, heq⟩ ↦ heq ▸ hA.companionSignFlipSeq _⟩

end SignFlipUniqueness

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3` (cyclic $A_3$): $[0, 1]$ is a chordless directed path of
$B_{\mathrm{cyc}}$ along which `cyclicA3Companion` has zero positive entries. -/
theorem isChordlessDirectedPath_cyclicA3_pair :
    IsChordlessDirectedPath cyclicA3ExchangeMatrix [0, 1] ∧
      companionPathPosCount cyclicA3Companion [0, 1] = 0 :=
  ⟨(isChordlessDirectedPath_pair_iff cyclicA3ExchangeMatrix 0 1).mpr ⟨by decide, by decide⟩,
    by decide⟩

/-- Negative witness on `Fin 3` (cyclic $A_3$): the directed path $[0, 1, 2]$ is not chordless
because $\{0, 2\}$ is a diagram edge of $B_{\mathrm{cyc}}$. -/
theorem not_isChordlessDirectedPath_cyclicA3_triple :
    ¬ IsChordlessDirectedPath cyclicA3ExchangeMatrix [0, 1, 2] := by
  intro h
  exact ((isChordlessDirectedPath_iff _ _).mp h).2.2.2 0 2 (by simp) (by omega) (by decide)

/-- Positive witness on `Fin 3` (cyclic $A_3$): the positive edge set of `cyclicA3Companion` is
an admissible cut of `cyclicA3ExchangeMatrix`. -/
theorem isAdmissibleCut_companionPosCut_cyclicA3 :
    IsAdmissibleCut cyclicA3ExchangeMatrix
      (companionPosCut cyclicA3ExchangeMatrix cyclicA3Companion) := by
  rw [isAdmissibleCut_companionPosCut_iff
    isAdmissibleQuasiCartanCompanion_cyclicA3Companion.isQuasiCartanCompanion]
  refine ⟨fun c hor ↦ ?_, fun c hnor ↦
    isAdmissibleQuasiCartanCompanion_cyclicA3Companion.even_of_isNonOrientedChordlessCycle hnor⟩
  have hc := ((isOrientedChordlessCycle_iff cyclicA3ExchangeMatrix c).mp hor).1
  rw [isChordlessCycle_iff] at hc
  have hlen : c.length = 3 := le_antisymm (by simpa using hc.2.1.length_le_card) hc.1
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
  have hnd : ([x, y, z] : List (Fin 3)).Nodup := hc.2.1
  clear hor hc
  revert x y z hnd
  decide

/-- Negative obstruction witness on `Fin 4`: Seven's rank-$4$ tournament exchange matrix admits no
admissible cut $C \subseteq \mathrm{Sym}^2(\mathrm{Fin}\, 4)$. -/
theorem not_isAdmissibleCut_sevenTournamentMatrix (C : Set (Sym2 (Fin 4))) :
    ¬ IsAdmissibleCut sevenTournamentMatrix C := by
  intro hC
  have h1 := hC.eq_one_of_isOrientedChordlessCycle (c := [0, 1, 2]) (by decide)
  have hev2 := hC.even_of_isNonOrientedChordlessCycle (c := [0, 1, 3]) (by decide)
  have hev0 := hC.even_of_isNonOrientedChordlessCycle (c := [1, 2, 3]) (by decide)
  have hev1 := hC.even_of_isNonOrientedChordlessCycle (c := [2, 0, 3]) (by decide)
  simp only [cycleCutCount_def, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
    Nat.even_iff] at h1 hev2 hev0 hev1
  rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 0)] at hev2
  rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 1)] at hev0
  rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 2)] at hev1
  omega

end Witnesses

end TauCeti
