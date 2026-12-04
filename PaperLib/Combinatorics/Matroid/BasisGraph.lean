module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Matroid Basis Graphs, Maurer Conditions, and Meshed Geometry

This module develops the basis-exchange graph `Matroid.basisGraph` on `{B : Set α // M.IsBase B}`
for an arbitrary matroid `M : Matroid α`, establishing its metric geometry, isomorphism and
duality invariance, connectedness under `RankFinite`, Maurer's positioning `(PC)` and interval
`(IC)` conditions (square / pyramid / octahedron), Chepoi's weak quadrangle condition `(QC⁻)`,
and canonical finite matroid witnesses realizing all three interval models.

## Main declarations

- **Basis graph and symmetry**: `Matroid.basisGraph`, `Matroid.basisGraph_def`,
  `Matroid.basisGraph_adj_iff`, `Matroid.basisGraph_adj_iff_left`,
  `Matroid.basisGraph_adj_iff_right`, `Matroid.basisGraph_adj_iff_exists_insert_sdiff`,
  `Matroid.basisGraph_adj_insert_sdiff`, `Matroid.basisGraph_adj_iff_ncard`,
  `Matroid.Iso.basisGraphIso`, `Matroid.dualBasisGraphIso`.
- **Metric and connectedness**: `Matroid.encard_sdiff_le_length_walk_basisGraph`,
  `Matroid.exists_walk_basisGraph_length_eq`, `Matroid.basisGraph_reachable_iff_finite_sdiff`,
  `Matroid.basisGraph_edist_eq`, `Matroid.basisGraph_dist_eq`,
  `Matroid.exists_path_basisGraph_length_eq`, `Matroid.connected_basisGraph`.
- **Interval models and Maurer / Chepoi conditions**: `Matroid.pyramidGraph`,
  `Matroid.octahedronGraph`, `Matroid.basisGraph_edist_positioning`,
  `Matroid.basisGraph_positioning`, `Matroid.exists_square_in_geodesicInterval`,
  `Matroid.basisGraph_induce_geodesicInterval_iso`, `Matroid.basisGraph_geodesicInterval_ncard_mem`,
  `Matroid.basisGraph_interval_condition`, `Matroid.basisGraph_edist_weak_quadrangle`,
  `Matroid.basisGraph_weak_quadrangle`.
- **Witnesses**: `Matroid.twoBlockPartition_basisGraphIso`,
  `Matroid.pyramidTransversal_basisGraphIso`, `Matroid.unif_two_four_basisGraphIso`,
  `Matroid.unif_one_three_basisGraphIso`, `Matroid.basisGraph_positioning_chord_counterexample`.
-/

@[expose] public section

namespace Matroid

open Set Function
open PaperLib.SimpleGraph (geodesicInterval mem_geodesicInterval_iff_dist)

/-! ### 1. Definition, Adjacency API, and Symmetry -/

section BasisGraphDef

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The **basis graph** (basis-exchange graph) of a matroid `M : Matroid α`, on the vertex type
`{B : Set α // M.IsBase B}`, where two bases are adjacent iff each differs from the other by a
single element (`(B₁.1 \ B₂.1).encard = 1 ∧ (B₂.1 \ B₁.1).encard = 1`). -/
def basisGraph (M : Matroid α) : SimpleGraph {B : Set α // M.IsBase B} where
  Adj B₁ B₂ := (B₁.1 \ B₂.1).encard = 1 ∧ (B₂.1 \ B₁.1).encard = 1
  symm := ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩
  loopless := ⟨fun B h ↦ by simp at h⟩

/-- Unfolded definition of `Matroid.basisGraph`. -/
theorem basisGraph_def (M : Matroid α) :
    M.basisGraph = SimpleGraph.mk (fun B₁ B₂ ↦
      (B₁.1 \ B₂.1).encard = 1 ∧ (B₂.1 \ B₁.1).encard = 1) := rfl

/-- Adjacency characterization in `Matroid.basisGraph`. -/
@[simp, grind =]
theorem basisGraph_adj_iff (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.Adj B₁ B₂ ↔ (B₁.1 \ B₂.1).encard = 1 ∧ (B₂.1 \ B₁.1).encard = 1 :=
  Iff.rfl

/-- Single-sided left adjacency characterization in `Matroid.basisGraph` via
`IsBase.encard_sdiff_eq`. -/
theorem basisGraph_adj_iff_left (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.Adj B₁ B₂ ↔ (B₁.1 \ B₂.1).encard = 1 :=
  ⟨And.left, fun h ↦ ⟨h, (B₁.2.encard_sdiff_eq B₂.2).symm.trans h⟩⟩

/-- Single-sided right adjacency characterization in `Matroid.basisGraph` via
`IsBase.encard_sdiff_eq`. -/
theorem basisGraph_adj_iff_right (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.Adj B₁ B₂ ↔ (B₂.1 \ B₁.1).encard = 1 :=
  ⟨And.right, fun h ↦ ⟨(B₁.2.encard_sdiff_eq B₂.2).trans h, h⟩⟩

/-- Two bases `B₁` and `B₂` are adjacent in `M.basisGraph` iff `B₂` is obtained from `B₁` by
removing a single element `i ∈ B₁ \ B₂` and inserting a single element `j ∈ B₂ \ B₁`. -/
theorem basisGraph_adj_iff_exists_insert_sdiff (M : Matroid α)
    (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.Adj B₁ B₂ ↔
      ∃ i ∈ B₁.1 \ B₂.1, ∃ j ∈ B₂.1 \ B₁.1, B₂.1 = insert j (B₁.1 \ {i}) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨i, hi⟩ := encard_eq_one.mp h₁; obtain ⟨j, hj⟩ := encard_eq_one.mp h₂
    have hi1 : i ∈ B₁.1 \ B₂.1 := hi ▸ mem_singleton i
    have hj1 : j ∈ B₂.1 \ B₁.1 := hj ▸ mem_singleton j
    refine ⟨i, hi1, j, hj1, by
      ext x; by_cases hxi : x = i
      · subst hxi; simp [hi1.2, show x ≠ j from fun h ↦ hi1.2 (h ▸ hj1.1)]
      · by_cases hxj : x = j
        · subst hxj; simp [hj1.1]
        · have hx1 : x ∉ B₁.1 \ B₂.1 := fun h ↦ hxi (mem_singleton_iff.mp (hi ▸ h))
          have hx2 : x ∉ B₂.1 \ B₁.1 := fun h ↦ hxj (mem_singleton_iff.mp (hj ▸ h))
          simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, hxj, hxi, false_or,
            not_false_eq_true, and_true]
          exact ⟨fun hx ↦ by_contra fun hx' ↦ hx2 ⟨hx, hx'⟩,
            fun hx ↦ by_contra fun hx' ↦ hx1 ⟨hx, hx'⟩⟩⟩
  · rintro ⟨i, hi, j, hj, hB₂⟩
    refine ⟨encard_eq_one.mpr ⟨i, ?_⟩, encard_eq_one.mpr ⟨j, ?_⟩⟩
    · ext x; simp only [hB₂, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx1, hnot⟩ ↦ by_contra fun hxi ↦ hnot (Or.inr ⟨hx1, hxi⟩),
        by rintro rfl; exact ⟨hi.1, fun h ↦ h.elim (fun hij ↦ hi.2 (hij ▸ hj.1)) (·.2 rfl)⟩⟩
    · ext x; simp only [hB₂, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hx1⟩ ↦ hx.elim id fun h ↦ (hx1 h.1).elim,
        by rintro rfl; exact ⟨Or.inl rfl, hj.2⟩⟩

/-- Convenient adjacency constructor when `B₂ = insert j (B₁ \ {i})` is a base with `i ∈ B₁` and
`j ∉ B₁`. -/
theorem basisGraph_adj_insert_sdiff {M : Matroid α} {B₁ : {B : Set α // M.IsBase B}}
    {i j : α} (hi : i ∈ B₁.1) (hj : j ∉ B₁.1) (hB₂ : M.IsBase (insert j (B₁.1 \ {i}))) :
    M.basisGraph.Adj B₁ ⟨insert j (B₁.1 \ {i}), hB₂⟩ :=
  (basisGraph_adj_iff_exists_insert_sdiff M B₁ ⟨insert j (B₁.1 \ {i}), hB₂⟩).mpr
    ⟨i, ⟨hi, fun h ↦ h.elim (fun hij ↦ hj (hij ▸ hi)) (·.2 rfl)⟩, j, ⟨mem_insert j _, hj⟩, rfl⟩

/-- Natural-number cardinality characterization of adjacency in `Matroid.basisGraph` (valid
unconditionally because `ncard = 1` forces finiteness). -/
theorem basisGraph_adj_iff_ncard (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.Adj B₁ B₂ ↔ (B₁.1 \ B₂.1).ncard = 1 ∧ (B₂.1 \ B₁.1).ncard = 1 := by
  simp only [basisGraph_adj_iff, encard_eq_one, ncard_eq_one]

/-- Single-sided natural-number characterization of adjacency in `Matroid.basisGraph`. -/
theorem basisGraph_adj_iff_ncard_left (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.Adj B₁ B₂ ↔ (B₁.1 \ B₂.1).ncard = 1 := by
  simp only [basisGraph_adj_iff_left, encard_eq_one, ncard_eq_one]

/-- A matroid isomorphism `e : M.Iso N` induces a graph isomorphism
`M.basisGraph ≃g N.basisGraph`. -/
def Iso.basisGraphIso (e : M.Iso N) : M.basisGraph ≃g N.basisGraph where
  toFun B := ⟨e.image B.1, (e.isBase_image_iff B.2.subset_ground).mpr B.2⟩
  invFun B := ⟨e.symm.image B.1, (e.symm.isBase_image_iff B.2.subset_ground).mpr B.2⟩
  left_inv B := Subtype.ext (e.symm_image_image B.2.subset_ground)
  right_inv B := Subtype.ext (e.image_symm_image B.2.subset_ground)
  map_rel_iff' {B₁ B₂} := by
    simp only [Equiv.coe_fn_mk, basisGraph_adj_iff]
    rw [← e.image_sdiff, ← e.image_sdiff, e.encard_image (sdiff_subset.trans B₁.2.subset_ground),
      e.encard_image (sdiff_subset.trans B₂.2.subset_ground)]

@[simp] theorem Iso.basisGraphIso_apply (e : M.Iso N) (B : {B : Set α // M.IsBase B}) :
    (e.basisGraphIso B).1 = e.image B.1 := rfl

@[simp] theorem Iso.basisGraphIso_symm (e : M.Iso N) :
    e.basisGraphIso.symm = e.symm.basisGraphIso := rfl

@[simp] theorem Iso.basisGraphIso_refl (M : Matroid α) :
    (Iso.refl M).basisGraphIso = SimpleGraph.Iso.refl :=
  RelIso.ext fun B ↦ Subtype.ext (Iso.refl_image B.2.subset_ground)

theorem Iso.basisGraphIso_trans {γ : Type*} {P : Matroid γ} (e₁ : M.Iso N) (e₂ : N.Iso P) :
    (e₁.trans e₂).basisGraphIso = e₁.basisGraphIso.trans e₂.basisGraphIso :=
  RelIso.ext fun B ↦ Subtype.ext (Iso.trans_image e₁ e₂ B.1)

/-- Matroid duality induces a graph isomorphism `M✶.basisGraph ≃g M.basisGraph` via ground-set
complementation `B ↦ M.E \ B`. -/
def dualBasisGraphIso (M : Matroid α) : M✶.basisGraph ≃g M.basisGraph where
  toFun B := ⟨M.E \ B.1, B.2.compl_isBase_of_dual⟩
  invFun B := ⟨M.E \ B.1, B.2.compl_isBase_dual⟩
  left_inv B := Subtype.ext (sdiff_sdiff_eq_self (B.2.subset_ground.trans (by simp)))
  right_inv B := Subtype.ext (sdiff_sdiff_eq_self B.2.subset_ground)
  map_rel_iff' {B₁ B₂} := by
    have hb₁ : B₁.1 ⊆ M.E := B₁.2.subset_ground; have hb₂ : B₂.1 ⊆ M.E := B₂.2.subset_ground
    have h₁ : (M.E \ B₁.1) \ (M.E \ B₂.1) = B₂.1 \ B₁.1 := by tauto_set
    have h₂ : (M.E \ B₂.1) \ (M.E \ B₁.1) = B₁.1 \ B₂.1 := by tauto_set
    simp only [Equiv.coe_fn_mk, basisGraph_adj_iff, h₁, h₂, and_comm]

end BasisGraphDef

/-! ### 2. Distance and Connectedness -/

section DistanceAndConnectedness

variable {α : Type*} {M : Matroid α}

/-- Every walk between bases `B₁` and `B₂` in `M.basisGraph` has length at least
`(B₁.1 \ B₂.1).encard`. -/
theorem encard_sdiff_le_length_walk_basisGraph {B₁ B₂ : {B : Set α // M.IsBase B}}
    (p : M.basisGraph.Walk B₁ B₂) : (B₁.1 \ B₂.1).encard ≤ (p.length : ℕ∞) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hsub : a.1 \ c.1 ⊆ (a.1 \ b.1) ∪ (b.1 \ c.1) := by tauto_set
    calc (a.1 \ c.1).encard
        ≤ ((a.1 \ b.1) ∪ (b.1 \ c.1)).encard := encard_le_encard hsub
      _ ≤ (a.1 \ b.1).encard + (b.1 \ c.1).encard := encard_union_le _ _
      _ ≤ 1 + (q.length : ℕ∞) := add_le_add hab.1.le ih
      _ = ((q.length + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

private lemma exists_walk_basisGraph_of_ncard_eq {M : Matroid α} :
    ∀ (k : ℕ) (B₁ B₂ : {B : Set α // M.IsBase B}),
      (B₁.1 \ B₂.1).Finite → (B₁.1 \ B₂.1).ncard = k →
      ∃ p : M.basisGraph.Walk B₁ B₂, p.length = k
  | 0, B₁, B₂, hfin, hk => by
    have hEq : B₁ = B₂ := Subtype.ext
      (B₁.2.eq_of_subset_indep B₂.2.indep (sdiff_eq_empty.mp ((ncard_eq_zero hfin).mp hk)))
    subst hEq; exact ⟨.nil, rfl⟩
  | k + 1, B₁, B₂, hfin, hk => by
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (by omega : (B₁.1 \ B₂.1).ncard ≠ 0)
    obtain ⟨y, hy, hB', -⟩ := B₁.2.symmetric_exchange B₂.2 hx
    have hsdiff : insert y (B₁.1 \ {x}) \ B₂.1 = (B₁.1 \ B₂.1) \ {x} := by
      ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hz, hz2⟩ ↦ ⟨⟨hz.elim (fun h ↦ (hz2 (h ▸ hy.1)).elim) (·.1), hz2⟩,
        hz.elim (fun h _ ↦ hz2 (h ▸ hy.1)) (·.2)⟩, fun ⟨⟨hz1, hz2⟩, hzx⟩ ↦ ⟨Or.inr ⟨hz1, hzx⟩, hz2⟩⟩
    obtain ⟨q, hq⟩ := exists_walk_basisGraph_of_ncard_eq k ⟨_, hB'⟩ B₂
      (by rw [hsdiff]; exact hfin.sdiff)
      (by rw [hsdiff, ncard_sdiff_singleton_of_mem hx, hk]; simp)
    exact ⟨.cons (basisGraph_adj_insert_sdiff hx.1 hy.2 hB') q, by simp [hq]⟩

/-- Whenever `B₁.1 \ B₂.1` is finite, there exists a walk in `M.basisGraph` from `B₁` to `B₂` of
exact length `(B₁.1 \ B₂.1).ncard`. -/
theorem exists_walk_basisGraph_length_eq {B₁ B₂ : {B : Set α // M.IsBase B}}
    (hfin : (B₁.1 \ B₂.1).Finite) :
    ∃ p : M.basisGraph.Walk B₁ B₂, p.length = (B₁.1 \ B₂.1).ncard :=
  exists_walk_basisGraph_of_ncard_eq (B₁.1 \ B₂.1).ncard B₁ B₂ hfin rfl

/-- Two bases `B₁` and `B₂` lie in the same connected component of `M.basisGraph` iff
`B₁.1 \ B₂.1` is finite. -/
theorem basisGraph_reachable_iff_finite_sdiff {B₁ B₂ : {B : Set α // M.IsBase B}} :
    M.basisGraph.Reachable B₁ B₂ ↔ (B₁.1 \ B₂.1).Finite :=
  ⟨fun ⟨p⟩ ↦ finite_of_encard_le_coe ((encard_sdiff_le_length_walk_basisGraph p).trans_eq rfl),
   fun hfin ↦ let ⟨p, _⟩ := exists_walk_basisGraph_length_eq hfin; ⟨p⟩⟩

/-- Exact extended shortest-path distance formula in `Matroid.basisGraph`, holding unconditionally
for arbitrary matroids. -/
@[simp, grind =]
theorem basisGraph_edist_eq (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.edist B₁ B₂ = (B₁.1 \ B₂.1).encard := by
  by_cases hfin : (B₁.1 \ B₂.1).Finite
  · refine le_antisymm ?_ (le_iInf fun p ↦ encard_sdiff_le_length_walk_basisGraph p)
    obtain ⟨p, hp⟩ := exists_walk_basisGraph_length_eq hfin
    exact (M.basisGraph.edist_le p).trans_eq (by rw [hp, hfin.cast_ncard_eq])
  · rw [M.basisGraph.edist_eq_top_of_not_reachable
      (mt basisGraph_reachable_iff_finite_sdiff.mp hfin), Infinite.encard_eq hfin]

/-- Exact natural-number shortest-path distance formula in `Matroid.basisGraph` (holding
unconditionally since both sides vanish when `B₁.1 \ B₂.1` is infinite). -/
@[simp, grind =]
theorem basisGraph_dist_eq (M : Matroid α) (B₁ B₂ : {B : Set α // M.IsBase B}) :
    M.basisGraph.dist B₁ B₂ = (B₁.1 \ B₂.1).ncard := by
  rw [SimpleGraph.dist, basisGraph_edist_eq, ncard_def]

/-- Whenever `B₁.1 \ B₂.1` is finite, there exists a simple path in `M.basisGraph` from `B₁` to
`B₂` of exact length `(B₁.1 \ B₂.1).ncard`. -/
theorem exists_path_basisGraph_length_eq {B₁ B₂ : {B : Set α // M.IsBase B}}
    (hfin : (B₁.1 \ B₂.1).Finite) :
    ∃ p : M.basisGraph.Walk B₁ B₂, p.IsPath ∧ p.length = (B₁.1 \ B₂.1).ncard := by
  obtain ⟨p, hp⟩ := exists_walk_basisGraph_length_eq hfin
  exact ⟨p, p.isPath_of_length_eq_dist (by rw [hp, basisGraph_dist_eq]), hp⟩

/-- Every matroid of finite rank has a connected basis graph. -/
theorem connected_basisGraph (M : Matroid α) [RankFinite M] : M.basisGraph.Connected :=
  ⟨fun B₁ _ ↦ basisGraph_reachable_iff_finite_sdiff.mpr B₁.2.finite.sdiff⟩

end DistanceAndConnectedness

/-! ### 3. Interval Graph Models and Two-Distance Basis Structure -/

section IntervalModelsAndSquare

/-- The **4-wheel / square pyramid graph** on `Fin 5`: vertices `0, 1, 2, 3` form an induced
4-cycle `0 ~ 1 ~ 2 ~ 3 ~ 0` (`0 ≁ 2`, `1 ≁ 3`) and apex `4` is adjacent to all four base
vertices. -/
def pyramidGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 4 ∨ j = 4 ∨ (i.val + j.val) % 2 = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with rfl | rfl | hm <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl;
      exact Or.inr (Or.inr (by rw [add_comm]; exact hm))]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolded definition of `Matroid.pyramidGraph`. -/
theorem pyramidGraph_def : pyramidGraph = {
    Adj := fun i j ↦ i ≠ j ∧ (i = 4 ∨ j = 4 ∨ (i.val + j.val) % 2 = 1)
    symm := pyramidGraph.symm, loopless := pyramidGraph.loopless } := rfl

/-- Decidable adjacency for `Matroid.pyramidGraph`. -/
instance instDecidableRelPyramidGraphAdj : DecidableRel pyramidGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 4 ∨ j = 4 ∨ (i.val + j.val) % 2 = 1)))

/-- Adjacency characterization in `Matroid.pyramidGraph`. -/
@[simp, grind =] theorem pyramidGraph_adj (i j : Fin 5) :
    pyramidGraph.Adj i j ↔ i ≠ j ∧ (i = 4 ∨ j = 4 ∨ (i.val + j.val) % 2 = 1) := Iff.rfl

/-- The apex `4` of `pyramidGraph` has degree `4`. -/
theorem pyramidGraph_degree_four : pyramidGraph.degree 4 = 4 := by decide

/-- Every square-base vertex of `pyramidGraph` has degree `3`. -/
theorem pyramidGraph_degree_base (i : Fin 4) : pyramidGraph.degree i.castSucc = 3 := by
  revert i; decide

/-- `pyramidGraph` has `8` edges. -/
theorem pyramidGraph_card_edgeFinset : pyramidGraph.edgeFinset.card = 8 := by decide

/-- `pyramidGraph` is connected. -/
theorem connected_pyramidGraph : pyramidGraph.Connected :=
  SimpleGraph.Connected.of_isUniversal (v := 4) fun _ hw ↦ ⟨hw, Or.inl rfl⟩

/-- The **octahedron graph** $K_{2,2,2}$ on `Fin 6`, with opposite non-edges `(0, 2)`,
`(1, 3)`, and `(4, 5)` and all other distinct pairs adjacent. In particular, `{0, 1, 2, 3}`
induces `cycleGraph 4` and `{0, 1, 2, 3, 4}` induces `pyramidGraph`. -/
def octahedronGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ¬ (i.val < 4 ∧ j.val < 4 ∧ (i.val + j.val) % 2 = 0) ∧
    ¬ (4 ≤ i.val ∧ 4 ≤ j.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
    fun h1 ↦ h.2.1 ⟨h1.2.1, h1.1, by rw [add_comm]; exact h1.2.2⟩, fun h2 ↦ h.2.2 ⟨h2.2, h2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolded definition of `Matroid.octahedronGraph`. -/
theorem octahedronGraph_def : octahedronGraph = {
    Adj := fun i j ↦ i ≠ j ∧ ¬ (i.val < 4 ∧ j.val < 4 ∧ (i.val + j.val) % 2 = 0) ∧
      ¬ (4 ≤ i.val ∧ 4 ≤ j.val)
    symm := octahedronGraph.symm, loopless := octahedronGraph.loopless } := rfl

/-- Decidable adjacency for `Matroid.octahedronGraph`. -/
instance instDecidableRelOctahedronGraphAdj : DecidableRel octahedronGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧
    ¬ (i.val < 4 ∧ j.val < 4 ∧ (i.val + j.val) % 2 = 0) ∧ ¬ (4 ≤ i.val ∧ 4 ≤ j.val)))

/-- Adjacency characterization in `Matroid.octahedronGraph`. -/
@[simp, grind =] theorem octahedronGraph_adj (i j : Fin 6) : octahedronGraph.Adj i j ↔
    i ≠ j ∧ ¬ (i.val < 4 ∧ j.val < 4 ∧ (i.val + j.val) % 2 = 0) ∧ ¬ (4 ≤ i.val ∧ 4 ≤ j.val) :=
  Iff.rfl

/-- `octahedronGraph` is `4`-regular. -/
theorem octahedronGraph_isRegularOfDegree : octahedronGraph.IsRegularOfDegree 4 := by
  intro v; revert v; decide

/-- `octahedronGraph` has `12` edges. -/
theorem octahedronGraph_card_edgeFinset : octahedronGraph.edgeFinset.card = 12 := by decide

/-- `octahedronGraph` is connected. -/
theorem connected_octahedronGraph : octahedronGraph.Connected := by
  have h0 : ∀ w : Fin 6, octahedronGraph.Reachable 0 w := fun w ↦ by
    fin_cases w <;> first | exact .rfl | exact (by decide : octahedronGraph.Adj 0 _).reachable |
      exact (by decide : octahedronGraph.Adj 0 1).reachable.trans
        (by decide : octahedronGraph.Adj 1 2).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private def candSet {α : Type*} (B₁ B₂ : Set α) (x₁ x₂ y₁ y₂ : α) : Fin 6 → Set α
  | 0 => B₁ | 1 => insert y₁ (B₁ \ {x₁}) | 2 => B₂
  | 3 => insert y₂ (B₁ \ {x₂}) | 4 => insert y₂ (B₁ \ {x₁}) | 5 => insert y₁ (B₁ \ {x₂})

private def candMask : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 3} | 3 => {0, 3} | 4 => {1, 3} | 5 => {0, 2}

private def candSlot {α : Type*} (x₁ x₂ y₁ y₂ : α) : Fin 4 → α
  | 0 => x₁ | 1 => x₂ | 2 => y₁ | 3 => y₂

private lemma candSlot_inj {α : Type*} {B₁ B₂ : Set α} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂}) :
    Injective (candSlot x₁ x₂ y₁ y₂) := by
  have hx1 : x₁ ∈ B₁ \ B₂ := h1 ▸ mem_insert _ _
  have hx2 : x₂ ∈ B₁ \ B₂ := h1 ▸ mem_insert_of_mem _ rfl
  have hy1 : y₁ ∈ B₂ \ B₁ := h2 ▸ mem_insert _ _
  have hy2 : y₂ ∈ B₂ \ B₁ := h2 ▸ mem_insert_of_mem _ rfl
  have hxy11 : x₁ ≠ y₁ := fun h ↦ hx1.2 (h ▸ hy1.1)
  have hxy12 : x₁ ≠ y₂ := fun h ↦ hx1.2 (h ▸ hy2.1)
  have hxy21 : x₂ ≠ y₁ := fun h ↦ hx2.2 (h ▸ hy1.1)
  have hxy22 : x₂ ≠ y₂ := fun h ↦ hx2.2 (h ▸ hy2.1)
  intro a b hab; fin_cases a <;> fin_cases b <;>
    simp_all [candSlot, hx12.symm, hy12.symm, hxy11.symm, hxy12.symm, hxy21.symm, hxy22.symm]

private lemma candSlot_mem_candSet_iff {α : Type*} {B₁ B₂ : Set α} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂})
    (i : Fin 6) (k : Fin 4) :
    candSlot x₁ x₂ y₁ y₂ k ∈ candSet B₁ B₂ x₁ x₂ y₁ y₂ i ↔ k ∈ candMask i := by
  have hx1 : x₁ ∈ B₁ \ B₂ := h1 ▸ mem_insert _ _
  have hx2 : x₂ ∈ B₁ \ B₂ := h1 ▸ mem_insert_of_mem _ rfl
  have hy1 : y₁ ∈ B₂ \ B₁ := h2 ▸ mem_insert _ _
  have hy2 : y₂ ∈ B₂ \ B₁ := h2 ▸ mem_insert_of_mem _ rfl
  have hinj := candSlot_inj hx12 hy12 h1 h2
  have h02 : x₁ ≠ y₁ := hinj.ne (by decide : (0 : Fin 4) ≠ 2)
  have h03 : x₁ ≠ y₂ := hinj.ne (by decide : (0 : Fin 4) ≠ 3)
  have h12 : x₂ ≠ y₁ := hinj.ne (by decide : (1 : Fin 4) ≠ 2)
  have h13 : x₂ ≠ y₂ := hinj.ne (by decide : (1 : Fin 4) ≠ 3)
  fin_cases i <;> fin_cases k <;>
    simp [candSlot, candSet, candMask, hx1.1, hx1.2, hx2.1, hx2.2, hy1.1, hy1.2, hy2.1, hy2.2,
      hx12, hx12.symm, h02, h02.symm, h03, h03.symm, h12, h12.symm, h13, h13.symm, hy12, hy12.symm]

private lemma mem_candSet_outside_iff {α : Type*} {B₁ B₂ : Set α} {x₁ x₂ y₁ y₂ z : α}
    (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂})
    (hz : z ∉ range (candSlot x₁ x₂ y₁ y₂)) (i : Fin 6) :
    z ∈ candSet B₁ B₂ x₁ x₂ y₁ y₂ i ↔ z ∈ B₁ := by
  have hz0 : z ≠ x₁ := fun h ↦ hz ⟨0, h.symm⟩; have hz1 : z ≠ x₂ := fun h ↦ hz ⟨1, h.symm⟩
  have hz2 : z ≠ y₁ := fun h ↦ hz ⟨2, h.symm⟩; have hz3 : z ≠ y₂ := fun h ↦ hz ⟨3, h.symm⟩
  have hB12 : z ∈ B₁ ↔ z ∈ B₂ :=
    ⟨fun a ↦ by_contra fun b ↦ ((h1 ▸ ⟨a, b⟩ : z ∈ ({x₁, x₂} : Set α))).elim hz0 hz1,
     fun a ↦ by_contra fun b ↦ ((h2 ▸ ⟨a, b⟩ : z ∈ ({y₁, y₂} : Set α))).elim hz2 hz3⟩
  fin_cases i <;> simp [candSet, hz0, hz1, hz2, hz3, hB12]

private lemma candSet_sdiff_encard {α : Type*} {B₁ B₂ : Set α} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂)
    (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂}) (i j : Fin 6) :
    (candSet B₁ B₂ x₁ x₂ y₁ y₂ i \ candSet B₁ B₂ x₁ x₂ y₁ y₂ j).encard =
      ((candMask i \ candMask j).card : ℕ∞) := by
  have hinj := candSlot_inj hx12 hy12 h1 h2
  have heq : candSet B₁ B₂ x₁ x₂ y₁ y₂ i \ candSet B₁ B₂ x₁ x₂ y₁ y₂ j =
      candSlot x₁ x₂ y₁ y₂ '' ((candMask i \ candMask j : Finset (Fin 4)) : Set (Fin 4)) := by
    ext z; by_cases hz : z ∈ range (candSlot x₁ x₂ y₁ y₂)
    · obtain ⟨k, rfl⟩ := hz
      simp [hinj.mem_set_image, candSlot_mem_candSet_iff hx12 hy12 h1 h2]
    · simp only [mem_sdiff, mem_candSet_outside_iff h1 h2 hz, and_not_self, mem_image,
        Finset.mem_coe, Finset.mem_sdiff, false_iff, not_exists, not_and]
      rintro k - rfl; exact hz ⟨k, rfl⟩
  rw [heq, hinj.encard_image, encard_coe_eq_coe_finsetCard]

private lemma candSet_sdiff_encard_one_iff {α : Type*} {B₁ B₂ : Set α} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂)
    (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂}) (i j : Fin 6) :
    ((candSet B₁ B₂ x₁ x₂ y₁ y₂ i \ candSet B₁ B₂ x₁ x₂ y₁ y₂ j).encard = 1 ∧
      (candSet B₁ B₂ x₁ x₂ y₁ y₂ j \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i).encard = 1) ↔
      octahedronGraph.Adj i j := by
  rw [candSet_sdiff_encard hx12 hy12 h1 h2, candSet_sdiff_encard hx12 hy12 h1 h2]
  norm_cast; revert i j; decide

private lemma candSet_injective {α : Type*} {B₁ B₂ : Set α} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂}) :
    Injective (candSet B₁ B₂ x₁ x₂ y₁ y₂) := fun i j hij ↦ by
  have hc1 := candSet_sdiff_encard hx12 hy12 h1 h2 i j
  have hc2 := candSet_sdiff_encard hx12 hy12 h1 h2 j i
  rw [hij, sdiff_self, encard_empty] at hc1 hc2
  exact (by decide : ∀ a b : Fin 6, (candMask a \ candMask b).card = 0 →
    (candMask b \ candMask a).card = 0 → a = b) i j
    (by exact_mod_cast hc1.symm) (by exact_mod_cast hc2.symm)

private lemma exists_sdiff_eq_two_of_edist_eq_two {α : Type*} {M : Matroid α}
    {u v : {B : Set α // M.IsBase B}} (huv : M.basisGraph.edist u v = 2) :
    ∃ x₁ x₂ y₁ y₂ : α, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ u.1 \ v.1 = {x₁, x₂} ∧ v.1 \ u.1 = {y₁, y₂} := by
  have hu : (u.1 \ v.1).encard = 2 := by rw [← basisGraph_edist_eq M u v, huv]
  obtain ⟨x₁, x₂, hx12, h1⟩ := encard_eq_two.mp hu
  obtain ⟨y₁, y₂, hy12, h2⟩ := encard_eq_two.mp ((u.2.encard_sdiff_eq v.2).symm.trans hu)
  exact ⟨x₁, x₂, y₁, y₂, hx12, hy12, h1, h2⟩

private lemma commonNeighbor_mem_candSet {α : Type*} {M : Matroid α}
    {u v w : {B : Set α // M.IsBase B}} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (h1 : u.1 \ v.1 = {x₁, x₂}) (h2 : v.1 \ u.1 = {y₁, y₂})
    (huw : M.basisGraph.Adj u w) (hwv : M.basisGraph.Adj w v) :
    w.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ 1 ∨ w.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ 3 ∨
      w.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ 4 ∨ w.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ 5 := by
  obtain ⟨a, -, b, -, hw⟩ := (basisGraph_adj_iff_exists_insert_sdiff M u w).mp huw
  have hx1 : x₁ ∈ u.1 \ v.1 := h1 ▸ mem_insert _ _
  have hx2 : x₂ ∈ u.1 \ v.1 := h1 ▸ mem_insert_of_mem _ rfl
  have hy1 : y₁ ∈ v.1 \ u.1 := h2 ▸ mem_insert _ _
  have hy2 : y₂ ∈ v.1 \ u.1 := h2 ▸ mem_insert_of_mem _ rfl
  have ha_mem : a = x₁ ∨ a = x₂ := by
    by_contra hnot; rw [not_or] at hnot
    have hsub : ({x₁, x₂} : Set α) ⊆ w.1 \ v.1 := by
      rintro z (rfl | rfl)
      · exact ⟨hw ▸ Or.inr ⟨hx1.1, fun h ↦ hnot.1 (mem_singleton_iff.mp h).symm⟩, hx1.2⟩
      · exact ⟨hw ▸ Or.inr ⟨hx2.1, fun h ↦ hnot.2 (mem_singleton_iff.mp h).symm⟩, hx2.2⟩
    exact absurd ((encard_pair hx12).symm.trans_le ((encard_le_encard hsub).trans_eq hwv.1))
      (by decide)
  have hb_mem : b = y₁ ∨ b = y₂ := by
    by_contra hnot; rw [not_or] at hnot
    have hsub : ({y₁, y₂} : Set α) ⊆ v.1 \ w.1 := by
      rintro z (rfl | rfl)
      · exact ⟨hy1.1, by rw [hw]; rintro (h | h) <;> [exact hnot.1 h.symm; exact hy1.2 h.1]⟩
      · exact ⟨hy2.1, by rw [hw]; rintro (h | h) <;> [exact hnot.2 h.symm; exact hy2.2 h.1]⟩
    exact absurd ((encard_pair hy12).symm.trans_le ((encard_le_encard hsub).trans_eq hwv.2))
      (by decide)
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl <;> simp [candSet, hw]

private lemma exists_square_candSet_of_edist_eq_two {α : Type*} {M : Matroid α}
    {u v : {B : Set α // M.IsBase B}} (huv : M.basisGraph.edist u v = 2) :
    ∃ x₁ x₂ y₁ y₂ : α, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ u.1 \ v.1 = {x₁, x₂} ∧ v.1 \ u.1 = {y₁, y₂} ∧
      M.IsBase (candSet u.1 v.1 x₁ x₂ y₁ y₂ 1) ∧
      M.IsBase (candSet u.1 v.1 x₁ x₂ y₁ y₂ 3) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx12, hy12, h1, h2⟩ := exists_sdiff_eq_two_of_edist_eq_two huv
  obtain ⟨y, hy, hB1, hB2⟩ := u.2.symmetric_exchange v.2 (h1 ▸ mem_insert _ _ : x₁ ∈ u.1 \ v.1)
  have heq (a₁ a₂ b₁ b₂ : α) (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
      (ha : u.1 \ v.1 = {a₁, a₂}) (hb : v.1 \ u.1 = {b₁, b₂}) :
      insert a₁ (v.1 \ {b₁}) = candSet u.1 v.1 a₁ a₂ b₁ b₂ 3 := by
    have hinj := candSlot_inj ha12 hb12 ha hb
    have hca := candSlot_mem_candSet_iff ha12 hb12 ha hb 3
    have ha1 : a₁ ∈ u.1 \ v.1 := ha ▸ mem_insert _ _
    have ha2 : a₂ ∈ u.1 \ v.1 := ha ▸ mem_insert_of_mem _ rfl
    have hb1' : b₁ ∈ v.1 \ u.1 := hb ▸ mem_insert _ _
    have hb2' : b₂ ∈ v.1 \ u.1 := hb ▸ mem_insert_of_mem _ rfl
    have h02 : a₁ ≠ b₁ := hinj.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 : a₁ ≠ b₂ := hinj.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 : a₂ ≠ b₁ := hinj.ne (by decide : (1 : Fin 4) ≠ 2)
    ext z; by_cases hz : z ∈ range (candSlot a₁ a₂ b₁ b₂)
    · obtain ⟨k, rfl⟩ := hz; rw [hca k]
      fin_cases k <;> simp [candSlot, candMask, ha1.2, ha2.2, hb1'.1, hb2'.1,
        ha12.symm, h02, h02.symm, h03.symm, h12, hb12.symm]
    · rw [mem_candSet_outside_iff ha hb hz 3]
      have hz0 : z ≠ a₁ := fun h ↦ hz ⟨0, h.symm⟩; have hz1 : z ≠ a₂ := fun h ↦ hz ⟨1, h.symm⟩
      have hz2 : z ≠ b₁ := fun h ↦ hz ⟨2, h.symm⟩; have hz3 : z ≠ b₂ := fun h ↦ hz ⟨3, h.symm⟩
      have hB12 : z ∈ u.1 ↔ z ∈ v.1 :=
        ⟨fun a ↦ by_contra fun b ↦ ((ha ▸ ⟨a, b⟩ : z ∈ ({a₁, a₂} : Set α))).elim hz0 hz1,
         fun a ↦ by_contra fun b ↦ ((hb ▸ ⟨a, b⟩ : z ∈ ({b₁, b₂} : Set α))).elim hz2 hz3⟩
      simp [hz0, hz2, hB12]
  rcases (h2 ▸ hy : y ∈ ({y₁, y₂} : Set α)) with rfl | rfl
  · exact ⟨x₁, x₂, y, y₂, hx12, hy12, h1, h2, hB1, (heq x₁ x₂ y y₂ hx12 hy12 h1 h2) ▸ hB2⟩
  · have h2' : v.1 \ u.1 = {y, y₁} := by rw [h2, pair_comm]
    exact ⟨x₁, x₂, y, y₁, hx12, hy12.symm, h1, h2', hB1,
      (heq x₁ x₂ y y₁ hx12 hy12.symm h1 h2') ▸ hB2⟩

end IntervalModelsAndSquare

/-! ### 4. Maurer Positioning, Interval Conditions, and Chepoi Weak Quadrangle Condition -/

section MaurerConditions

variable {α : Type*} {M : Matroid α}

private lemma exists_candSet_one_of_commonNeighbor {α : Type*} {M : Matroid α}
    {v₁ v₂ v₃ : {B : Set α // M.IsBase B}} {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (h1 : v₁.1 \ v₃.1 = {x₁, x₂}) (h2 : v₃.1 \ v₁.1 = {y₁, y₂})
    (h12 : M.basisGraph.Adj v₁ v₂) (h23 : M.basisGraph.Adj v₂ v₃) :
    ∃ a₁ a₂ b₁ b₂ : α, a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      v₁.1 \ v₃.1 = {a₁, a₂} ∧ v₃.1 \ v₁.1 = {b₁, b₂} ∧
      v₂.1 = candSet v₁.1 v₃.1 a₁ a₂ b₁ b₂ 1 := by
  rcases commonNeighbor_mem_candSet hx12 hy12 h1 h2 h12 h23 with hv | hv | hv | hv
  · exact ⟨x₁, x₂, y₁, y₂, hx12, hy12, h1, h2, hv⟩
  · exact ⟨x₂, x₁, y₂, y₁, hx12.symm, hy12.symm, by rw [h1, pair_comm], by rw [h2, pair_comm], hv⟩
  · exact ⟨x₁, x₂, y₂, y₁, hx12, hy12.symm, h1, by rw [h2, pair_comm], hv⟩
  · exact ⟨x₂, x₁, y₁, y₂, hx12.symm, hy12, by rw [h1, pair_comm], h2, hv⟩

private lemma candSet_sdiff_encard_add {α : Type*} (U B₁ B₂ : Set α) {x₁ x₂ y₁ y₂ : α}
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (h1 : B₁ \ B₂ = {x₁, x₂}) (h2 : B₂ \ B₁ = {y₁, y₂}) :
    (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ 0).encard + (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ 2).encard =
      (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ 1).encard + (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ 3).encard := by
  let S : Set α := range (candSlot x₁ x₂ y₁ y₂)
  have hsplit (i : Fin 6) : (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i).encard =
      ((U \ B₁) \ S).encard + ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i) ∩ S).encard := by
    have hout : (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i) \ S = (U \ B₁) \ S := by
      ext z; simp only [mem_sdiff]
      exact ⟨fun ⟨⟨hzU, hzc⟩, hzS⟩ ↦ ⟨⟨hzU, mt (mem_candSet_outside_iff h1 h2 hzS i).mpr hzc⟩, hzS⟩,
        fun ⟨⟨hzU, hzB⟩, hzS⟩ ↦ ⟨⟨hzU, mt (mem_candSet_outside_iff h1 h2 hzS i).mp hzB⟩, hzS⟩⟩
    rw [← encard_sdiff_add_encard_inter (U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i) S, hout]
  have hpair (i j : Fin 6) (hdisj : Disjoint (candMask i) (candMask j))
      (hcov : candMask i ∪ candMask j = Finset.univ) :
      ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i) ∩ S).encard +
        ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ j) ∩ S).encard = (U ∩ S).encard := by
    have hdis : Disjoint ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i) ∩ S)
        ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ j) ∩ S) := by
      rw [disjoint_left]; rintro z ⟨⟨_, hni⟩, k, rfl⟩ ⟨⟨_, hnj⟩, -⟩
      exact (Finset.mem_union.mp (hcov ▸ Finset.mem_univ k)).elim
        (fun h ↦ hni ((candSlot_mem_candSet_iff hx12 hy12 h1 h2 i k).mpr h))
        (fun h ↦ hnj ((candSlot_mem_candSet_iff hx12 hy12 h1 h2 j k).mpr h))
    have hunion : ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ i) ∩ S) ∪
        ((U \ candSet B₁ B₂ x₁ x₂ y₁ y₂ j) ∩ S) = U ∩ S := by
      ext z; simp only [mem_union, mem_inter_iff, mem_sdiff]
      refine ⟨fun h ↦ h.elim (fun a ↦ ⟨a.1.1, a.2⟩) (fun b ↦ ⟨b.1.1, b.2⟩), ?_⟩
      rintro ⟨hzU, k, rfl⟩; by_cases hki : k ∈ candMask i
      · exact Or.inr ⟨⟨hzU, mt (candSlot_mem_candSet_iff hx12 hy12 h1 h2 j k).mp
          (Finset.disjoint_left.mp hdisj hki)⟩, ⟨k, rfl⟩⟩
      · exact Or.inl ⟨⟨hzU, mt (candSlot_mem_candSet_iff hx12 hy12 h1 h2 i k).mp hki⟩, ⟨k, rfl⟩⟩
    rw [← encard_union_eq hdis, hunion]
  have hre (a b c : ℕ∞) : (a + b) + (a + c) = a + a + (b + c) := by
    rw [add_assoc, ← add_assoc b a c, add_comm b a, add_assoc a b c, ← add_assoc]
  rw [hsplit 0, hsplit 2, hsplit 1, hsplit 3, hre, hre,
    hpair 0 2 (by decide) (by decide), hpair 1 3 (by decide) (by decide)]

private lemma edist_eq_two_of_square {α : Type*} {M : Matroid α}
    {v₁ v₂ v₃ : {B : Set α // M.IsBase B}} (h12 : M.basisGraph.Adj v₁ v₂)
    (h23 : M.basisGraph.Adj v₂ v₃) (hne13 : v₁ ≠ v₃) (hna13 : ¬ M.basisGraph.Adj v₁ v₃) :
    M.basisGraph.edist v₁ v₃ = 2 := by
  have hle : M.basisGraph.edist v₁ v₃ ≤ 2 := (SimpleGraph.Walk.cons h12 (.cons h23 .nil)).edist_le
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hle)
  rw [← hk] at hle ⊢
  have hk0 : k ≠ 0 := fun h ↦ hne13 (SimpleGraph.edist_eq_zero_iff.mp (by rw [← hk, h]; rfl))
  have hk1 : k ≠ 1 := fun h ↦ hna13 (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [← hk, h]; rfl))
  have hkle : k ≤ 2 := by exact_mod_cast hle
  rw [show k = 2 by omega]; rfl

/-- **Maurer's Positioning Condition `(PC)`** in extended distance `edist`: for every induced
4-cycle `v₁ ~ v₂ ~ v₃ ~ v₄ ~ v₁` (`v₁ ≠ v₃`, `v₂ ≠ v₄`, `v₁ ≁ v₃`, `v₂ ≁ v₄`) in `M.basisGraph`
and any base `u`, `edist u v₁ + edist u v₃ = edist u v₂ + edist u v₄`. -/
theorem basisGraph_edist_positioning (v₁ v₂ v₃ v₄ u : {B : Set α // M.IsBase B})
    (h12 : M.basisGraph.Adj v₁ v₂) (h23 : M.basisGraph.Adj v₂ v₃)
    (h34 : M.basisGraph.Adj v₃ v₄) (h41 : M.basisGraph.Adj v₄ v₁)
    (hne13 : v₁ ≠ v₃) (hne24 : v₂ ≠ v₄)
    (hna13 : ¬ M.basisGraph.Adj v₁ v₃) (hna24 : ¬ M.basisGraph.Adj v₂ v₄) :
    M.basisGraph.edist u v₁ + M.basisGraph.edist u v₃ =
      M.basisGraph.edist u v₂ + M.basisGraph.edist u v₄ := by
  obtain ⟨x₁, x₂, y₁, y₂, hx12, hy12, h1, h2⟩ :=
    exists_sdiff_eq_two_of_edist_eq_two (edist_eq_two_of_square h12 h23 hne13 hna13)
  obtain ⟨a₁, a₂, b₁, b₂, ha12, hb12, h1', h2', hv2⟩ :=
    exists_candSet_one_of_commonNeighbor hx12 hy12 h1 h2 h12 h23
  have hv4 : v₄.1 = candSet v₁.1 v₃.1 a₁ a₂ b₁ b₂ 3 := by
    rcases commonNeighbor_mem_candSet ha12 hb12 h1' h2' h41.symm h34.symm with h | h | h | h
    · exact absurd (Subtype.ext (h.trans hv2.symm)) hne24.symm
    · exact h
    · exact absurd ((candSet_sdiff_encard_one_iff ha12 hb12 h1' h2' 1 4).mpr (by decide))
        (by rw [← hv2, ← h]; exact hna24)
    · exact absurd ((candSet_sdiff_encard_one_iff ha12 hb12 h1' h2' 1 5).mpr (by decide))
        (by rw [← hv2, ← h]; exact hna24)
  simp only [basisGraph_edist_eq]
  change (u.1 \ candSet v₁.1 v₃.1 a₁ a₂ b₁ b₂ 0).encard + (u.1 \ v₃.1).encard =
    (u.1 \ v₂.1).encard + (u.1 \ v₄.1).encard
  rw [show v₃.1 = candSet v₁.1 v₃.1 a₁ a₂ b₁ b₂ 2 from rfl, hv2, hv4]
  exact candSet_sdiff_encard_add u.1 v₁.1 v₃.1 ha12 hb12 h1' h2'

/-- **Maurer's Positioning Condition `(PC)`** in natural-number distance `dist`: for every induced
4-cycle `v₁ ~ v₂ ~ v₃ ~ v₄ ~ v₁` in `M.basisGraph` and any base `u`,
`dist u v₁ + dist u v₃ = dist u v₂ + dist u v₄`. -/
theorem basisGraph_positioning (v₁ v₂ v₃ v₄ u : {B : Set α // M.IsBase B})
    (h12 : M.basisGraph.Adj v₁ v₂) (h23 : M.basisGraph.Adj v₂ v₃)
    (h34 : M.basisGraph.Adj v₃ v₄) (h41 : M.basisGraph.Adj v₄ v₁)
    (hne13 : v₁ ≠ v₃) (hne24 : v₂ ≠ v₄)
    (hna13 : ¬ M.basisGraph.Adj v₁ v₃) (hna24 : ¬ M.basisGraph.Adj v₂ v₄) :
    M.basisGraph.dist u v₁ + M.basisGraph.dist u v₃ =
      M.basisGraph.dist u v₂ + M.basisGraph.dist u v₄ := by
  by_cases hr : M.basisGraph.Reachable u v₁
  · have hr2 := hr.trans h12.reachable; have hr3 := hr2.trans h23.reachable
    have hr4 := hr.trans h41.symm.reachable
    have hed := basisGraph_edist_positioning v₁ v₂ v₃ v₄ u h12 h23 h34 h41 hne13 hne24 hna13 hna24
    rw [← hr.coe_dist_eq_edist, ← hr2.coe_dist_eq_edist,
      ← hr3.coe_dist_eq_edist, ← hr4.coe_dist_eq_edist, ← Nat.cast_add, ← Nat.cast_add] at hed
    exact Nat.cast_injective hed
  · have hnr2 : ¬ M.basisGraph.Reachable u v₂ := fun h ↦ hr (h.trans h12.symm.reachable)
    have hnr3 : ¬ M.basisGraph.Reachable u v₃ := fun h ↦ hnr2 (h.trans h23.symm.reachable)
    have hnr4 : ¬ M.basisGraph.Reachable u v₄ := fun h ↦ hr (h.trans h41.reachable)
    simp only [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hnr2,
      SimpleGraph.dist_eq_zero_of_not_reachable hnr3,
      SimpleGraph.dist_eq_zero_of_not_reachable hnr4]

private lemma mem_geodesicInterval_two_iff {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.edist u v = 2) :
    w ∈ geodesicInterval G u v ↔ w = u ∨ w = v ∨ (G.Adj u w ∧ G.Adj w v) := by
  have hr : G.Reachable u v := SimpleGraph.reachable_of_edist_ne_top (by rw [huv]; simp)
  have hd : G.dist u v = 2 := by rw [SimpleGraph.dist, huv]; rfl
  rw [mem_geodesicInterval_iff_dist, hd]
  refine ⟨fun ⟨huw, hwv, hsum⟩ ↦ ?_, ?_⟩
  · have hsplit : G.dist u w = 0 ∨ G.dist u w = 1 ∨ G.dist u w = 2 := by omega
    rcases hsplit with h0 | h1 | _
    · exact Or.inl (huw.dist_eq_zero_iff.mp h0).symm
    · exact Or.inr (Or.inr ⟨SimpleGraph.dist_eq_one_iff_adj.mp h1,
        SimpleGraph.dist_eq_one_iff_adj.mp (by omega)⟩)
    · exact Or.inr (Or.inl (hwv.dist_eq_zero_iff.mp (by omega)))
  · rintro (rfl | rfl | ⟨huw, hwv⟩)
    · exact ⟨.rfl, hr, by simp [hd]⟩
    · exact ⟨hr, .rfl, by simp [hd]⟩
    · exact ⟨huw.reachable, hwv.reachable, by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw, SimpleGraph.dist_eq_one_iff_adj.mpr hwv]⟩

/-- Any two bases `u, v` at distance `2` in `M.basisGraph` lie opposite each other in an induced
4-cycle inside `PaperLib.SimpleGraph.geodesicInterval M.basisGraph u v`. -/
theorem exists_square_in_geodesicInterval {u v : {B : Set α // M.IsBase B}}
    (huv : M.basisGraph.edist u v = 2) :
    ∃ a b : {B : Set α // M.IsBase B},
      a ∈ geodesicInterval M.basisGraph u v ∧ b ∈ geodesicInterval M.basisGraph u v ∧
      M.basisGraph.Adj u a ∧ M.basisGraph.Adj a v ∧
      M.basisGraph.Adj v b ∧ M.basisGraph.Adj b u ∧ a ≠ b ∧ ¬ M.basisGraph.Adj a b := by
  obtain ⟨x₁, x₂, y₁, y₂, hx12, hy12, h1, h2, hB1, hB3⟩ :=
    exists_square_candSet_of_edist_eq_two huv
  let a : {B : Set α // M.IsBase B} := ⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ 1, hB1⟩
  let b : {B : Set α // M.IsBase B} := ⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ 3, hB3⟩
  have hadj (i j : Fin 6) (hi : M.IsBase (candSet u.1 v.1 x₁ x₂ y₁ y₂ i))
      (hj : M.IsBase (candSet u.1 v.1 x₁ x₂ y₁ y₂ j)) (hij : octahedronGraph.Adj i j) :
      M.basisGraph.Adj ⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ i, hi⟩
        ⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ j, hj⟩ :=
    (candSet_sdiff_encard_one_iff hx12 hy12 h1 h2 i j).mpr hij
  have hua := hadj 0 1 u.2 hB1 (by decide); have hav := hadj 1 2 hB1 v.2 (by decide)
  have hvb := hadj 2 3 v.2 hB3 (by decide); have hbu := hadj 3 0 hB3 u.2 (by decide)
  exact ⟨a, b, (mem_geodesicInterval_two_iff huv).mpr (Or.inr (Or.inr ⟨hua, hav⟩)),
    (mem_geodesicInterval_two_iff huv).mpr (Or.inr (Or.inr ⟨hbu.symm, hvb.symm⟩)),
    hua, hav, hvb, hbu,
    fun h ↦ absurd (candSet_injective hx12 hy12 h1 h2 (a₁ := 1) (a₂ := 3) (congrArg Subtype.val h))
      (by decide),
    fun h ↦ absurd ((candSet_sdiff_encard_one_iff hx12 hy12 h1 h2 1 3).mp h) (by decide)⟩

/-- Natural-number distance version of `exists_square_in_geodesicInterval`. -/
theorem exists_square_in_geodesicInterval_of_dist {u v : {B : Set α // M.IsBase B}}
    (huv : M.basisGraph.dist u v = 2) :
    ∃ a b : {B : Set α // M.IsBase B},
      a ∈ geodesicInterval M.basisGraph u v ∧ b ∈ geodesicInterval M.basisGraph u v ∧
      M.basisGraph.Adj u a ∧ M.basisGraph.Adj a v ∧
      M.basisGraph.Adj v b ∧ M.basisGraph.Adj b u ∧ a ≠ b ∧ ¬ M.basisGraph.Adj a b :=
  exists_square_in_geodesicInterval ((ENat.toNat_eq_iff (by decide)).mp huv)

private noncomputable def inducedCandIso {α : Type*} {M : Matroid α}
    {u v : {B : Set α // M.IsBase B}} {m : ℕ} {G : SimpleGraph (Fin m)}
    {x₁ x₂ y₁ y₂ : α} (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂)
    (h1 : u.1 \ v.1 = {x₁, x₂}) (h2 : v.1 \ u.1 = {y₁, y₂})
    (ι : Fin m → Fin 6) (hι_inj : Injective ι)
    (hι_adj : ∀ a b, octahedronGraph.Adj (ι a) (ι b) ↔ G.Adj a b)
    (hι_base : ∀ a, M.IsBase (candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι a)))
    (hι_mem : ∀ a, ⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι a), hι_base a⟩ ∈
      geodesicInterval M.basisGraph u v)
    (hι_cov : ∀ w ∈ geodesicInterval M.basisGraph u v,
      ∃ a, w.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι a)) :
    M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g G := by
  classical
  let toF : ↑(geodesicInterval M.basisGraph u v) → Fin m :=
    fun w ↦ Classical.choose (hι_cov w.1 w.2)
  refine {
    toFun := toF, invFun := fun a ↦ ⟨⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι a), hι_base a⟩, hι_mem a⟩
    left_inv := fun w ↦ Subtype.ext (Subtype.ext (Classical.choose_spec (hι_cov w.1 w.2)).symm)
    right_inv := fun a ↦ hι_inj (candSet_injective hx12 hy12 h1 h2
      (Classical.choose_spec (hι_cov ⟨candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι a), hι_base a⟩
        (hι_mem a))).symm)
    map_rel_iff' := fun {w₁ w₂} ↦ by
      have hw1 : w₁.1.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι (toF w₁)) :=
        Classical.choose_spec (hι_cov w₁.1 w₁.2)
      have hw2 : w₂.1.1 = candSet u.1 v.1 x₁ x₂ y₁ y₂ (ι (toF w₂)) :=
        Classical.choose_spec (hι_cov w₂.1 w₂.2)
      change G.Adj (toF w₁) (toF w₂) ↔ M.basisGraph.Adj w₁.1 w₂.1
      rw [← hι_adj, ← candSet_sdiff_encard_one_iff hx12 hy12 h1 h2, ← hw1, ← hw2]; rfl }

private lemma ncard_of_induce_iso {V : Type*} {G : SimpleGraph V} {I : Set V}
    {m : ℕ} {H : SimpleGraph (Fin m)} (e : G.induce I ≃g H) : I.ncard = m := by
  have : Finite I := Finite.of_equiv _ e.symm.toEquiv
  rw [← _root_.Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]

/-- **Maurer's Interval Graph Classification**: whenever `M.basisGraph.edist u v = 2`, the
induced subgraph on `PaperLib.SimpleGraph.geodesicInterval M.basisGraph u v` is isomorphic to
`cycleGraph 4` (square), `pyramidGraph` (4-wheel), or `octahedronGraph` ($K_{2,2,2}$) via an
isomorphism mapping `0 ↦ u` and `2 ↦ v`. -/
theorem basisGraph_induce_geodesicInterval_iso {u v : {B : Set α // M.IsBase B}}
    (huv : M.basisGraph.edist u v = 2) :
    (∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g
        SimpleGraph.cycleGraph 4, (e.symm 0).1 = u ∧ (e.symm 2).1 = v) ∨
    (∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g pyramidGraph,
      (e.symm 0).1 = u ∧ (e.symm 2).1 = v) ∨
    (∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g octahedronGraph,
      (e.symm 0).1 = u ∧ (e.symm 2).1 = v) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx12, hy12, h1, h2, hB1, hB3⟩ :=
    exists_square_candSet_of_edist_eq_two huv
  let f := candSet u.1 v.1 x₁ x₂ y₁ y₂
  have hmem_cand : ∀ (i : Fin 6) (hi : M.IsBase (f i)),
      ⟨f i, hi⟩ ∈ geodesicInterval M.basisGraph u v := fun i hi ↦ by
    rw [mem_geodesicInterval_two_iff huv]
    have hadj (a b : Fin 6) (ha : M.IsBase (f a)) (hb : M.IsBase (f b))
        (hab : octahedronGraph.Adj a b) : M.basisGraph.Adj ⟨f a, ha⟩ ⟨f b, hb⟩ :=
      (candSet_sdiff_encard_one_iff hx12 hy12 h1 h2 a b).mpr hab
    fin_cases i
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Or.inr ⟨hadj 0 1 u.2 hi (by decide), hadj 1 2 hi v.2 (by decide)⟩)
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inr (Or.inr ⟨hadj 0 3 u.2 hi (by decide), hadj 3 2 hi v.2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hadj 0 4 u.2 hi (by decide), hadj 4 2 hi v.2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hadj 0 5 u.2 hi (by decide), hadj 5 2 hi v.2 (by decide)⟩)
  have hpin : ∀ {m : ℕ} {G : SimpleGraph (Fin m)} (i0 i2 : Fin m) (ι : Fin m → Fin 6)
      (hι0 : ι i0 = 0) (hι2 : ι i2 = 2) (hι_inj : Injective ι)
      (hι_adj : ∀ a b, octahedronGraph.Adj (ι a) (ι b) ↔ G.Adj a b)
      (hι_base : ∀ a, M.IsBase (f (ι a)))
      (hι_cov : ∀ w ∈ geodesicInterval M.basisGraph u v, ∃ a, w.1 = f (ι a)),
      ∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g G,
        (e.symm i0).1 = u ∧ (e.symm i2).1 = v := fun i0 i2 ι hι0 hι2 hι_inj hι_adj hι_base hι_cov ↦
    ⟨inducedCandIso hx12 hy12 h1 h2 ι hι_inj hι_adj hι_base
      (fun a ↦ hmem_cand (ι a) (hι_base a)) hι_cov,
      Subtype.ext (by change f (ι i0) = u.1; rw [hι0]; rfl),
      Subtype.ext (by change f (ι i2) = v.1; rw [hι2]; rfl)⟩
  have hcov : ∀ w ∈ geodesicInterval M.basisGraph u v,
      w.1 = f 0 ∨ w.1 = f 1 ∨ w.1 = f 2 ∨ w.1 = f 3 ∨ w.1 = f 4 ∨ w.1 = f 5 := fun w hw ↦ by
    rcases (mem_geodesicInterval_two_iff huv).mp hw with rfl | rfl | ⟨huw, hwv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases commonNeighbor_mem_candSet hx12 hy12 h1 h2 huw hwv with h | h | h | h <;>
        [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inl h)));
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))));
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]
  by_cases h4 : M.IsBase (f 4) <;> by_cases h5 : M.IsBase (f 5)
  · exact Or.inr (Or.inr (hpin 0 2 id rfl rfl injective_id (fun _ _ ↦ Iff.rfl)
      (fun a ↦ by fin_cases a <;> [exact u.2; exact hB1; exact v.2; exact hB3; exact h4; exact h5])
      fun w hw ↦ by rcases hcov w hw with h | h | h | h | h | h <;>
        [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩; exact ⟨4, h⟩; exact ⟨5, h⟩]))
  · exact Or.inr (Or.inl (hpin 0 2 Fin.castSucc rfl rfl (Fin.castSucc_injective 5) (by decide)
      (fun a ↦ by fin_cases a <;> [exact u.2; exact hB1; exact v.2; exact hB3; exact h4])
      fun w hw ↦ by rcases hcov w hw with h | h | h | h | h | h <;>
        [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩; exact ⟨4, h⟩;
          exact absurd (h ▸ w.2) h5]))
  · let ι : Fin 5 → Fin 6 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5
    exact Or.inr (Or.inl (hpin 0 2 ι rfl rfl (by decide) (by decide)
      (fun a ↦ by fin_cases a <;> [exact u.2; exact hB1; exact v.2; exact hB3; exact h5])
      fun w hw ↦ by rcases hcov w hw with h | h | h | h | h | h <;>
        [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩; exact absurd (h ▸ w.2) h4;
          exact ⟨4, h⟩]))
  · exact Or.inl (hpin 0 2 (Fin.castAdd 2) rfl rfl (Fin.castAdd_injective 4 2) (by decide)
      (fun a ↦ by fin_cases a <;> [exact u.2; exact hB1; exact v.2; exact hB3])
      fun w hw ↦ by rcases hcov w hw with h | h | h | h | h | h <;>
        [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩;
          exact absurd (h ▸ w.2) h4; exact absurd (h ▸ w.2) h5])

/-- Every geodesic interval between bases at distance `2` has cardinality `4`, `5`, or `6`. -/
theorem basisGraph_geodesicInterval_ncard_mem {u v : {B : Set α // M.IsBase B}}
    (huv : M.basisGraph.dist u v = 2) :
    (geodesicInterval M.basisGraph u v).ncard ∈ ({4, 5, 6} : Set ℕ) := by
  rcases basisGraph_induce_geodesicInterval_iso ((ENat.toNat_eq_iff (by decide)).mp huv) with
    ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩
  · exact Or.inl (ncard_of_induce_iso e)
  · exact Or.inr (Or.inl (ncard_of_induce_iso e))
  · exact Or.inr (Or.inr (ncard_of_induce_iso e))

/-- **Maurer's Interval Condition `(IC)`**: whenever `M.basisGraph.dist u v = 2`, the geodesic
interval `I = PaperLib.SimpleGraph.geodesicInterval M.basisGraph u v` contains an induced square
`u ~ a ~ v ~ b ~ u`, and `M.basisGraph.induce I` is a `4`-vertex square (`cycleGraph 4`), a
`5`-vertex pyramid (`pyramidGraph`), or a `6`-vertex octahedron (`octahedronGraph`) with `(u, v)`
opposite. -/
theorem basisGraph_interval_condition {u v : {B : Set α // M.IsBase B}}
    (huv : M.basisGraph.dist u v = 2) :
    (∃ a b : {B : Set α // M.IsBase B},
      a ∈ geodesicInterval M.basisGraph u v ∧ b ∈ geodesicInterval M.basisGraph u v ∧
      M.basisGraph.Adj u a ∧ M.basisGraph.Adj a v ∧
      M.basisGraph.Adj v b ∧ M.basisGraph.Adj b u ∧ a ≠ b ∧ ¬ M.basisGraph.Adj a b) ∧
    (((geodesicInterval M.basisGraph u v).ncard = 4 ∧
      ∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g SimpleGraph.cycleGraph 4,
        (e.symm 0).1 = u ∧ (e.symm 2).1 = v) ∨
     ((geodesicInterval M.basisGraph u v).ncard = 5 ∧
      ∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g pyramidGraph,
        (e.symm 0).1 = u ∧ (e.symm 2).1 = v) ∨
     ((geodesicInterval M.basisGraph u v).ncard = 6 ∧
      ∃ e : M.basisGraph.induce (geodesicInterval M.basisGraph u v) ≃g octahedronGraph,
        (e.symm 0).1 = u ∧ (e.symm 2).1 = v)) := by
  have hed : M.basisGraph.edist u v = 2 := (ENat.toNat_eq_iff (by decide)).mp huv
  refine ⟨exists_square_in_geodesicInterval hed, ?_⟩
  rcases basisGraph_induce_geodesicInterval_iso hed with
    ⟨e, heu, hev⟩ | ⟨e, heu, hev⟩ | ⟨e, heu, hev⟩
  · exact Or.inl ⟨ncard_of_induce_iso e, e, heu, hev⟩
  · exact Or.inr (Or.inl ⟨ncard_of_induce_iso e, e, heu, hev⟩)
  · exact Or.inr (Or.inr ⟨ncard_of_induce_iso e, e, heu, hev⟩)

/-- **Chepoi's Weak Quadrangle Condition `(QC⁻)`** in extended distance `edist`: for every
triple of bases `u, v, w` with `edist v w = 2`, there exists a common neighbor `x` of `v` and `w`
satisfying `2 * edist u x ≤ edist u v + edist u w`. -/
theorem basisGraph_edist_weak_quadrangle (u v w : {B : Set α // M.IsBase B})
    (hvw : M.basisGraph.edist v w = 2) :
    ∃ x : {B : Set α // M.IsBase B},
      M.basisGraph.Adj x v ∧ M.basisGraph.Adj x w ∧
      2 * M.basisGraph.edist u x ≤ M.basisGraph.edist u v + M.basisGraph.edist u w := by
  obtain ⟨a, b, -, -, hva, haw, hwb, hbv, hab, hnab⟩ := exists_square_in_geodesicInterval hvw
  have hne : v ≠ w := fun h ↦ absurd (SimpleGraph.edist_eq_zero_iff.mpr h ▸ hvw) (by decide)
  have hna : ¬ M.basisGraph.Adj v w :=
    fun h ↦ absurd (SimpleGraph.edist_eq_one_iff_adj.mpr h ▸ hvw) (by decide)
  have hpc := basisGraph_edist_positioning v a w b u hva haw hwb hbv hne hab hna hnab
  rcases le_total (M.basisGraph.edist u a) (M.basisGraph.edist u b) with hle | hle
  · exact ⟨a, hva.symm, haw, by rw [two_mul, hpc]; exact add_le_add le_rfl hle⟩
  · exact ⟨b, hbv, hwb.symm, by rw [two_mul, hpc]; exact add_le_add hle le_rfl⟩

/-- **Chepoi's Weak Quadrangle Condition `(QC⁻)`** in natural-number distance `dist`: for every
triple of bases `u, v, w` with `dist v w = 2`, there exists a common neighbor `x` of `v` and `w`
satisfying `2 * dist u x ≤ dist u v + dist u w`. -/
theorem basisGraph_weak_quadrangle (u v w : {B : Set α // M.IsBase B})
    (hvw : M.basisGraph.dist v w = 2) :
    ∃ x : {B : Set α // M.IsBase B},
      M.basisGraph.Adj x v ∧ M.basisGraph.Adj x w ∧
      2 * M.basisGraph.dist u x ≤ M.basisGraph.dist u v + M.basisGraph.dist u w := by
  obtain ⟨x, hxv, hxw, hle⟩ :=
    basisGraph_edist_weak_quadrangle u v w ((ENat.toNat_eq_iff (by decide)).mp hvw)
  refine ⟨x, hxv, hxw, ?_⟩
  by_cases hr : M.basisGraph.Reachable u v
  · have hrw := hr.trans (hxv.symm.reachable.trans hxw.reachable)
    have hrx := hr.trans hxv.symm.reachable
    rw [← hrx.coe_dist_eq_edist, ← hr.coe_dist_eq_edist, ← hrw.coe_dist_eq_edist] at hle
    exact_mod_cast hle
  · have hnrw : ¬ M.basisGraph.Reachable u w :=
      fun h ↦ hr (h.trans (hxw.symm.reachable.trans hxv.reachable))
    have hnrx : ¬ M.basisGraph.Reachable u x := fun h ↦ hr (h.trans hxv.reachable)
    simp only [SimpleGraph.dist_eq_zero_of_not_reachable hnrx,
      SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hnrw, mul_zero, add_zero, le_refl]

end MaurerConditions

/-! ### 5. Finite Matroid Basis Graph Witnesses -/

section Witnesses

private noncomputable def finBasisGraphIso {α : Type*} [DecidableEq α]
    {M : Matroid α} {m : ℕ} {H : SimpleGraph (Fin m)} (b : Fin m → Finset α)
    (hb_base : ∀ i, M.IsBase (b i : Set α)) (hb_inj : Injective b)
    (hb_cov : ∀ B, M.IsBase B → ∃ i, (b i : Set α) = B)
    (hb_adj : ∀ i j, ((b i \ b j).card = 1 ∧ (b j \ b i).card = 1) ↔ H.Adj i j) :
    M.basisGraph ≃g H := by
  classical
  let toF : {B : Set α // M.IsBase B} → Fin m := fun B ↦ Classical.choose (hb_cov B.1 B.2)
  refine {
    toFun := toF, invFun := fun i ↦ ⟨(b i : Set α), hb_base i⟩
    left_inv := fun B ↦ Subtype.ext (Classical.choose_spec (hb_cov B.1 B.2))
    right_inv := fun i ↦ hb_inj (Finset.coe_injective
      (Classical.choose_spec (hb_cov (b i : Set α) (hb_base i))))
    map_rel_iff' := fun {B₁ B₂} ↦ by
      have h1 : (b (toF B₁) : Set α) = B₁.1 := Classical.choose_spec (hb_cov B₁.1 B₁.2)
      have h2 : (b (toF B₂) : Set α) = B₂.1 := Classical.choose_spec (hb_cov B₂.1 B₂.2)
      change H.Adj (toF B₁) (toF B₂) ↔ M.basisGraph.Adj B₁ B₂
      rw [← hb_adj, basisGraph_adj_iff, ← h1, ← h2]
      simp only [← Finset.coe_sdiff, encard_coe_eq_coe_finsetCard]; norm_cast }

/-- The direct sum $U_{1,2} \oplus U_{1,2}$ realized as a partition matroid on `Fin 4`, whose
basis graph is isomorphic to `cycleGraph 4`. -/
def twoBlockPartitionMatroid : Matroid (Fin 4) :=
  partitionMatroid Set.univ (fun b : Bool ↦ bif b then {0, 1} else {2, 3}) (fun _ ↦ 1) (by
    intro a b hab; cases a <;> cases b <;> try exact absurd rfl hab
    all_goals exact disjoint_left.mpr fun x _ _ ↦ by fin_cases x <;> simp_all)

private def twoBlockBases : Fin 4 → Finset (Fin 4)
  | 0 => {0, 2} | 1 => {1, 2} | 2 => {1, 3} | 3 => {0, 3}

/-- The basis graph of `twoBlockPartitionMatroid` ($U_{1,2} \oplus U_{1,2}$) is isomorphic to
`cycleGraph 4` (realizing the 4-vertex square interval). -/
theorem twoBlockPartition_basisGraphIso :
    Nonempty (twoBlockPartitionMatroid.basisGraph ≃g SimpleGraph.cycleGraph 4) := by
  have hcov : (Set.univ : Set (Fin 4)) ⊆ ⋃ b : Bool, bif b then {0, 1} else {2, 3} :=
    fun x _ ↦ by fin_cases x <;> [exact mem_iUnion.mpr ⟨true, Or.inl rfl⟩;
      exact mem_iUnion.mpr ⟨true, Or.inr rfl⟩; exact mem_iUnion.mpr ⟨false, Or.inl rfl⟩;
      exact mem_iUnion.mpr ⟨false, Or.inr rfl⟩]
  have hind : ∀ I : Set (Fin 4), twoBlockPartitionMatroid.Indep I ↔
      (I ∩ {0, 1}).encard ≤ 1 ∧ (I ∩ {2, 3}).encard ≤ 1 := fun I ↦ by
    rw [twoBlockPartitionMatroid, partitionMatroid_indep_iff_of_subset hcov, Bool.forall_bool]
    simp only [Bool.cond_false, Bool.cond_true, subset_univ, true_and, and_comm, Nat.cast_one]
  have hnot01 : ∀ I, twoBlockPartitionMatroid.Indep I → ¬ ((0 : Fin 4) ∈ I ∧ (1 : Fin 4) ∈ I) :=
    fun I hI ⟨h0, h1⟩ ↦ absurd ((encard_pair (by decide : (0 : Fin 4) ≠ 1)).symm.trans_le
      ((encard_le_encard (by rintro z (rfl | rfl) <;> simp [h0, h1])).trans ((hind I).mp hI).1))
      (by decide)
  have hnot23 : ∀ I, twoBlockPartitionMatroid.Indep I → ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) :=
    fun I hI ⟨h2, h3⟩ ↦ absurd ((encard_pair (by decide : (2 : Fin 4) ≠ 3)).symm.trans_le
      ((encard_le_encard (by rintro z (rfl | rfl) <;> simp [h2, h3])).trans ((hind I).mp hI).2))
      (by decide)
  have hcard_le (s t : Finset (Fin 4)) (h : (s ∩ t).card ≤ 1) :
      ((s : Set (Fin 4)) ∩ (t : Set (Fin 4))).encard ≤ 1 := by
    rw [← Finset.coe_inter, encard_coe_eq_coe_finsetCard]; exact_mod_cast h
  have hbase : ∀ i : Fin 4, twoBlockPartitionMatroid.IsBase (twoBlockBases i : Set (Fin 4)) :=
    fun i ↦ isBase_iff_maximal_indep.mpr ⟨(hind _).mpr
      ⟨by simpa using hcard_le (twoBlockBases i) {0, 1} (by revert i; decide),
       by simpa using hcard_le (twoBlockBases i) {2, 3} (by revert i; decide)⟩,
      fun J hJ hsub x hxJ ↦ by
        have h01' := hnot01 J hJ; have h23' := hnot23 J hJ
        have hs (k : Fin 4) (hk : k ∈ twoBlockBases i) : k ∈ J := hsub hk
        fin_cases i
        · have := hs 0 (by decide); have := hs 2 (by decide)
          fin_cases x <;> simp_all [twoBlockBases]
        · have := hs 1 (by decide); have := hs 2 (by decide)
          fin_cases x <;> simp_all [twoBlockBases]
        · have := hs 1 (by decide); have := hs 3 (by decide)
          fin_cases x <;> simp_all [twoBlockBases]
        · have := hs 0 (by decide); have := hs 3 (by decide)
          fin_cases x <;> simp_all [twoBlockBases]⟩
  refine ⟨finBasisGraphIso twoBlockBases hbase (by decide) (fun B hB ↦ ?_) (by decide)⟩
  have hins (x : Fin 4) (hx : x ∉ B) (he : (insert x B ∩ {0, 1}).encard ≤ 1 ∧
      (insert x B ∩ {2, 3}).encard ≤ 1) : False :=
    absurd ((hind _).mpr he) (hB.insert_dep ⟨mem_univ _, hx⟩).not_indep
  have h01 : (0 : Fin 4) ∈ B ∨ (1 : Fin 4) ∈ B := by
    by_contra hnot; rw [not_or] at hnot
    exact hins 0 hnot.1 ⟨by
      have : insert (0 : Fin 4) B ∩ {0, 1} = {0} := by ext z; fin_cases z <;> simp [hnot.1, hnot.2]
      rw [this, encard_singleton], by
      have : insert (0 : Fin 4) B ∩ {2, 3} = B ∩ {2, 3} := by ext z; fin_cases z <;> simp
      rw [this]; exact ((hind B).mp hB.indep).2⟩
  have h23 : (2 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B := by
    by_contra hnot; rw [not_or] at hnot
    exact hins 2 hnot.1 ⟨by
      have : insert (2 : Fin 4) B ∩ {0, 1} = B ∩ {0, 1} := by ext z; fin_cases z <;> simp
      rw [this]; exact ((hind B).mp hB.indep).1, by
      have : insert (2 : Fin 4) B ∩ {2, 3} = {2} := by ext z; fin_cases z <;> simp [hnot.1, hnot.2]
      rw [this, encard_singleton]⟩
  have h01' := hnot01 B hB.indep; have h23' := hnot23 B hB.indep
  rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3 <;>
    [exact ⟨0, by ext z; fin_cases z <;> simp_all [twoBlockBases]⟩;
     exact ⟨3, by ext z; fin_cases z <;> simp_all [twoBlockBases]⟩;
     exact ⟨1, by ext z; fin_cases z <;> simp_all [twoBlockBases]⟩;
     exact ⟨2, by ext z; fin_cases z <;> simp_all [twoBlockBases]⟩]

/-- The 5-base rank-2 transversal matroid on `Fin 4` omitting `{0, 1}`, whose basis graph is
isomorphic to `pyramidGraph`. -/
def pyramidTransversalMatroid : Matroid (Fin 4) :=
  transversalMatroid Set.univ (fun b : Bool ↦ bif b then Set.univ else {2, 3})

private def pyramidBases : Fin 5 → Finset (Fin 4)
  | 0 => {0, 2} | 1 => {1, 2} | 2 => {1, 3} | 3 => {0, 3} | 4 => {2, 3}

/-- The basis graph of `pyramidTransversalMatroid` is isomorphic to `pyramidGraph` (realizing
the 5-vertex square pyramid interval). -/
theorem pyramidTransversal_basisGraphIso :
    Nonempty (pyramidTransversalMatroid.basisGraph ≃g pyramidGraph) := by
  have hind : ∀ I : Set (Fin 4), pyramidTransversalMatroid.Indep I ↔
      I.encard ≤ 2 ∧ I ≠ {0, 1} := fun I ↦ by
    rw [pyramidTransversalMatroid, transversalMatroid_indep_iff, and_iff_right (subset_univ I)]
    refine ⟨fun hpt ↦ ⟨hpt.encard_le.trans (by simp), ?_⟩, fun ⟨hle, hne⟩ ↦ ?_⟩
    · rintro rfl; obtain ⟨f, hfinj, hfmem⟩ := hpt
      have hf0 : f ⟨0, Or.inl rfl⟩ = true := by
        cases h : f ⟨0, Or.inl rfl⟩ <;> [simpa [h] using hfmem ⟨0, Or.inl rfl⟩; rfl]
      have hf1 : f ⟨1, Or.inr rfl⟩ = true := by
        cases h : f ⟨1, Or.inr rfl⟩ <;> [simpa [h] using hfmem ⟨1, Or.inr rfl⟩; rfl]
      exact absurd (hfinj (hf0.trans hf1.symm)) (by decide)
    · by_cases h23 : (2 : Fin 4) ∈ I ∨ (3 : Fin 4) ∈ I
      · obtain ⟨y, hyI, hy23⟩ : ∃ y ∈ I, y ∈ ({2, 3} : Set (Fin 4)) :=
          h23.elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
        refine ⟨fun x ↦ if x.1 = y then false else true, fun a b hab ↦ ?_, fun x ↦ ?_⟩
        · by_cases ha : a.1 = y <;> by_cases hb : b.1 = y <;> simp [ha, hb] at hab
          · exact Subtype.ext (ha.trans hb.symm)
          · by_contra hne_ab
            have hinj : Injective (fun k : Fin 3 ↦ ![y, a.1, b.1] k) := fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;>
                simp_all [Ne.symm ha, Ne.symm hb, fun h ↦ hne_ab (Subtype.ext h)]
            have hcard3 : (range ![y, a.1, b.1]).encard = 3 := by
              rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
            exact absurd ((hcard3 ▸ encard_le_encard (show range ![y, a.1, b.1] ⊆ I by
              rintro z ⟨k, rfl⟩; fin_cases k <;> [exact hyI; exact a.2; exact b.2])).trans hle)
              (by decide)
        · by_cases hx : x.1 = y <;> [simpa [hx] using hy23; simp [hx]]
      · rw [not_or] at h23
        have hIsub : I.Subsingleton := encard_le_one_iff_subsingleton.mp (by
          by_contra! hgt
          obtain ⟨a, b, hab, rfl⟩ := encard_eq_two.mp (le_antisymm hle (Order.add_one_le_of_lt hgt))
          fin_cases a <;> fin_cases b <;>
            first
            | exact absurd rfl hab | exact absurd rfl hne
            | exact absurd (pair_comm 1 0) hne | simp_all)
        exact ⟨fun _ ↦ true, fun a b _ ↦ Subtype.ext (hIsub a.2 b.2), fun _ ↦ trivial⟩
  have hbase : ∀ B : Set (Fin 4),
      pyramidTransversalMatroid.IsBase B ↔ B.encard = 2 ∧ B ≠ {0, 1} := fun B ↦ by
    refine ⟨fun hB ↦ ?_, fun ⟨hc, hne⟩ ↦ isBase_iff_maximal_indep.mpr
      ⟨(hind B).mpr ⟨hc.le, hne⟩, fun J hJ hBJ x hxJ ↦
        ((toFinite B).eq_of_subset_of_encard_le hBJ (((hind J).mp hJ).1.trans_eq hc.symm)) ▸ hxJ⟩⟩
    obtain ⟨hle, hne⟩ := (hind B).mp hB.indep
    refine ⟨le_antisymm hle ?_, hne⟩; by_contra! hlt
    have hins (x : Fin 4) (hx : x ∉ B) (hx23 : x = 2 ∨ x = 3) : False :=
      absurd ((hind _).mpr ⟨(encard_insert_of_notMem hx).trans_le (Order.add_one_le_of_lt hlt),
        fun heq ↦ by have : x ∈ ({0, 1} : Set (Fin 4)) := heq ▸ mem_insert x B
                     rcases hx23 with rfl | rfl <;> simp at this⟩)
        (hB.insert_dep ⟨mem_univ _, hx⟩).not_indep
    by_cases h2 : (2 : Fin 4) ∈ B
    · by_cases h3 : (3 : Fin 4) ∈ B
      · exact absurd ((encard_pair (by decide : (2 : Fin 4) ≠ 3)).symm.trans_le
          (encard_le_encard (by rintro z (rfl | rfl) <;> assumption)) |>.trans_lt hlt) (by decide)
      · exact hins 3 h3 (Or.inr rfl)
    · exact hins 2 h2 (Or.inl rfl)
  refine ⟨finBasisGraphIso pyramidBases (fun i ↦ (hbase _).mpr ?_) (by decide) ?_ (by decide)⟩
  · fin_cases i <;> constructor <;>
      simp [pyramidBases, encard_pair, Set.ext_iff, Fin.forall_fin_succ]
  · intro B hB
    obtain ⟨hc, hne⟩ := (hbase B).mp hB
    obtain ⟨a, b, hab, rfl⟩ := encard_eq_two.mp hc
    have hcov : ∀ a b : Fin 4, a ≠ b → ({a, b} : Finset (Fin 4)) ≠ {0, 1} →
        ∃ i : Fin 5, pyramidBases i = {a, b} := by decide
    obtain ⟨i, hi⟩ := hcov a b hab (fun heq ↦ hne (by
      simpa [Finset.coe_pair] using (congrArg (fun s : Finset (Fin 4) ↦ (s : Set (Fin 4))) heq)))
    exact ⟨i, by rw [hi]; simp⟩

private def octahedronBases : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 3} | 3 => {0, 3} | 4 => {1, 3} | 5 => {0, 2}

/-- The basis graph of `unif 2 4` ($U_{2,4}$) is isomorphic to `octahedronGraph` ($K_{2,2,2}$,
realizing the 6-vertex octahedron interval). -/
theorem unif_two_four_basisGraphIso :
    Nonempty ((unif 2 4).basisGraph ≃g octahedronGraph) := by
  have hle : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 4)).encard := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  refine ⟨finBasisGraphIso octahedronBases (fun i ↦ ?_) (by decide) (fun B hB ↦ ?_) (by decide)⟩
  · rw [unif_def, unifOn_isBase_iff_of_le hle]; refine ⟨subset_univ _, ?_⟩
    fin_cases i <;> simp [octahedronBases, encard_pair]
  · rw [unif_def, unifOn_isBase_iff_of_le hle] at hB
    obtain ⟨a, b, hab, rfl⟩ := encard_eq_two.mp hB.2
    have hcov : ∀ a b : Fin 4, a ≠ b → ∃ i : Fin 6, octahedronBases i = {a, b} := by decide
    obtain ⟨i, hi⟩ := hcov a b hab
    exact ⟨i, by rw [hi]; simp⟩

private def triangleBases : Fin 3 → Finset (Fin 3) | i => {i}

/-- The basis graph of `unif 1 3` ($U_{1,3}$) is isomorphic to the complete graph $K_3$ on
`Fin 3`. -/
theorem unif_one_three_basisGraphIso :
    Nonempty ((unif 1 3).basisGraph ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hle : (1 : ℕ∞) ≤ (Set.univ : Set (Fin 3)).encard := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  refine ⟨finBasisGraphIso triangleBases (fun i ↦ ?_) (by decide) (fun B hB ↦ ?_) (by decide)⟩
  · rw [unif_def, unifOn_isBase_iff_of_le hle]; exact ⟨subset_univ _, by simp [triangleBases]⟩
  · rw [unif_def, unifOn_isBase_iff_of_le hle] at hB
    obtain ⟨i, hi⟩ := encard_eq_one.mp hB.2; exact ⟨i, by simp [triangleBases, hi]⟩

/-- Sharpness witness for `(PC)`: on `(unif 2 4).basisGraph`, dropping the no-chord hypothesis
`¬ Adj v₁ v₃` violates Maurer's positioning identity (`dist u v₁ + dist u v₃ = 3 ≠ 2`). -/
theorem basisGraph_positioning_chord_counterexample :
    ∃ v₁ v₂ v₃ v₄ u : {B : Set (Fin 4) // (unif 2 4).IsBase B},
      (unif 2 4).basisGraph.Adj v₁ v₂ ∧ (unif 2 4).basisGraph.Adj v₂ v₃ ∧
      (unif 2 4).basisGraph.Adj v₃ v₄ ∧ (unif 2 4).basisGraph.Adj v₄ v₁ ∧
      v₁ ≠ v₃ ∧ v₂ ≠ v₄ ∧ (unif 2 4).basisGraph.Adj v₁ v₃ ∧
      ¬ (unif 2 4).basisGraph.Adj v₂ v₄ ∧
      (unif 2 4).basisGraph.dist u v₁ + (unif 2 4).basisGraph.dist u v₃ ≠
        (unif 2 4).basisGraph.dist u v₂ + (unif 2 4).basisGraph.dist u v₄ := by
  have hb (s : Finset (Fin 4)) (hs : s.card = 2) : (unif 2 4).IsBase (s : Set (Fin 4)) := by
    rw [unif_def, unifOn_isBase_iff_of_le (by
      rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide)]
    exact ⟨subset_univ _, by rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast hs⟩
  refine ⟨⟨({0, 1} : Finset (Fin 4)), hb _ (by decide)⟩,
    ⟨({0, 3} : Finset (Fin 4)), hb _ (by decide)⟩, ⟨({0, 2} : Finset (Fin 4)), hb _ (by decide)⟩,
    ⟨({1, 2} : Finset (Fin 4)), hb _ (by decide)⟩, ⟨({1, 3} : Finset (Fin 4)), hb _ (by decide)⟩,
    ?_⟩
  simp only [basisGraph_adj_iff, basisGraph_dist_eq, ne_eq, Subtype.mk.injEq,
    Finset.coe_inj, ← Finset.coe_sdiff, encard_coe_eq_coe_finsetCard, ncard_coe_finset]
  decide

end Witnesses

end Matroid
