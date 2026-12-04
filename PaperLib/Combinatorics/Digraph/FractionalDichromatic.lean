module

public import PaperLib.Combinatorics.Digraph.LocalBoundedness

import PaperLib.Optimization.IntegerProgramming.Farkas
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl

/-!
# Fractional Dichromatic Number, Linear-Programming Duality, and Tournament Bounds

This module develops `Digraph.fractionalChromaticNumber` and
`Digraph.fractionalFeedbackCliqueNumber` of finite directed graphs, LP strong duality and tight
optimal colorings, and tournament bounds:

1. **Acyclic subsets, weights, and fractional colorings**: `Digraph.acyclicSets`,
   `Digraph.IsSupportedOnAcyclicSets`, `Digraph.vertexCoverWeight`, `Digraph.totalAcyclicWeight`,
   `Digraph.arcCoverage`, `Digraph.IsFractionalAcyclicColoring`,
   `Digraph.IsTightFractionalAcyclicColoring`, `Digraph.fractionalChromaticNumber`,
   `Digraph.IsFractionalFeedbackClique`, and `Digraph.fractionalFeedbackCliqueNumber`.
2. **Weak/strong LP duality and tight optimal colorings**: weak duality
   (`IsFractionalFeedbackClique.sum_le_totalAcyclicWeight`,
   `fractionalFeedbackCliqueNumber_le_fractionalChromaticNumber`), strong duality and attainment
   (`fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber`,
   `exists_isFractionalFeedbackClique_eq_fractionalChromaticNumber`,
   `exists_isFractionalAcyclicColoring_eq_fractionalChromaticNumber`), tight optimal colorings
   (`exists_tight_isFractionalAcyclicColoring_le`,
   `exists_tight_isFractionalAcyclicColoring_eq_fractionalChromaticNumber`), invariance
   (`Iso.fractionalChromaticNumber_eq`), and monotonicity (`fractionalChromaticNumber_mono`,
   `fractionalChromaticNumber_induce_le`).
3. **Tournament bounds and witnesses**: acyclicity below `3 / 2`
   (`IsTournament.isAcyclic_of_fractionalChromaticNumber_lt_three_halves`), SCC reduction
   (`fractionalChromaticNumber_le_of_forall_scc`,
   `IsTournament.fractionalChromaticNumber_le_of_forall_scc`), fractional out-domination `≤ 2`
   (`IsTournament.exists_fractionalOutDominating_sum_le_two`), `2t` and `25t` bounds
   (`IsTournament.fractionalChromaticNumber_le_two_mul_of_isOutBounded`,
   `IsTournament.fractionalChromaticNumber_le_twenty_five_mul_of_isArcBounded`), and witnesses
   (`fractionalChromaticNumber_cycTournamentFinThree`, `Fin 1` `t = 0` sharpness).

### Boundary regimes (`\label{rem:digraph_fractional_dichromatic_boundaries}`)
If `D` has a self-loop `(v, v)`, `v` lies in no acyclic set (`fractionalChromaticNumber` defaults
to `0 = sInf ∅` and feedback cliques are unbounded), so strong duality, lower bounds, tight
colorings, and monotonicity require `D.IsLoopless`. On empty `V`, `χ_f = 0`; on nonempty `V`,
`1 ≤ t` is required in the `2t` and `25t` bounds (`Fin 1` is `0`-out/arc-bounded with `χ_f = 1`).

## Main declarations

- `Digraph.acyclicSets`, `Digraph.IsSupportedOnAcyclicSets`, `Digraph.vertexCoverWeight`,
  `Digraph.totalAcyclicWeight`, `Digraph.arcCoverage`, `Digraph.IsFractionalAcyclicColoring`,
  `Digraph.IsTightFractionalAcyclicColoring`, `Digraph.fractionalChromaticNumber`,
  `Digraph.IsFractionalFeedbackClique`, `Digraph.fractionalFeedbackCliqueNumber`,
  `Digraph.IsFractionalFeedbackClique.sum_le_totalAcyclicWeight`,
  `Digraph.fractionalFeedbackCliqueNumber_le_fractionalChromaticNumber`,
  `Digraph.fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber`,
  `Digraph.exists_isFractionalFeedbackClique_eq_fractionalChromaticNumber`,
  `Digraph.exists_isFractionalAcyclicColoring_eq_fractionalChromaticNumber`,
  `Digraph.exists_tight_isFractionalAcyclicColoring_le`,
  `Digraph.exists_tight_isFractionalAcyclicColoring_eq_fractionalChromaticNumber`,
  `Digraph.Iso.fractionalChromaticNumber_eq`, `Digraph.fractionalChromaticNumber_mono`,
  `Digraph.fractionalChromaticNumber_induce_le`,
  `Digraph.IsTournament.isAcyclic_of_fractionalChromaticNumber_lt_three_halves`,
  `Digraph.fractionalChromaticNumber_le_of_forall_scc`,
  `Digraph.IsTournament.fractionalChromaticNumber_le_of_forall_scc`,
  `Digraph.IsTournament.exists_fractionalOutDominating_sum_le_two`,
  `Digraph.IsTournament.fractionalChromaticNumber_le_two_mul_of_isOutBounded`,
  `Digraph.IsTournament.fractionalChromaticNumber_le_twenty_five_mul_of_isArcBounded`,
  `Digraph.fractionalChromaticNumber_cycTournamentFinThree`,
  `Digraph.exists_fin_one_fractionalChromaticNumber_t_zero_sharpness`
-/

@[expose] public section

open scoped Matrix
open Finset Function Relation

namespace Digraph

/-! ### 1. Acyclic Sets, Weights, Coverage, and Fractional Acyclic Colorings -/

section CoreGeneral
variable {V : Type*}

/-- A weight function `z : Finset V → ℝ` is supported on acyclic sets of `D` if `z S = 0`
whenever `D.induce (S : Set V)` is not acyclic. -/
def IsSupportedOnAcyclicSets (D : Digraph V) (z : Finset V → ℝ) : Prop :=
  ∀ S : Finset V, ¬ (D.induce (S : Set V)).IsAcyclic → z S = 0
lemma isSupportedOnAcyclicSets_def (D : Digraph V) (z : Finset V → ℝ) :
    D.IsSupportedOnAcyclicSets z =
      ∀ S : Finset V, ¬ (D.induce (S : Set V)).IsAcyclic → z S = 0 := rfl
@[grind =] theorem isSupportedOnAcyclicSets_iff {D : Digraph V} {z : Finset V → ℝ} :
    D.IsSupportedOnAcyclicSets z ↔
      ∀ S : Finset V, ¬ (D.induce (S : Set V)).IsAcyclic → z S = 0 := .rfl
@[simp] theorem isSupportedOnAcyclicSets_reverse_iff {D : Digraph V} {z : Finset V → ℝ} :
    D.reverse.IsSupportedOnAcyclicSets z ↔ D.IsSupportedOnAcyclicSets z := by
  simp only [isSupportedOnAcyclicSets_iff, ← reverse_induce, isAcyclic_reverse_iff]
theorem IsSupportedOnAcyclicSets.anti {D₁ D₂ : Digraph V} {z : Finset V → ℝ} (hle : D₁ ≤ D₂)
    (hz : D₂.IsSupportedOnAcyclicSets z) : D₁.IsSupportedOnAcyclicSets z := fun S hnot ↦
  hz S fun h2 ↦ hnot (h2.anti fun _ _ hxy ↦ induce_adj.mpr (hle (induce_adj.mp hxy)))

/-- Every induced subdigraph on at most two vertices in an oriented digraph is acyclic. -/
theorem IsOriented.isAcyclic_induce_of_card_le_two {D : Digraph V} (hD : D.IsOriented)
    {S : Finset V} (hcard : S.card ≤ 2) : (D.induce (S : Set V)).IsAcyclic := by
  classical
  have hstep : ∀ {x y : (S : Set V)}, TransGen (D.induce (S : Set V)).Adj x y →
      x ≠ y ∧ D.Adj x.1 y.1 := by
    intro x y hxy; induction hxy with
    | @single y hxy =>
      have hadj : D.Adj x.1 y.1 := induce_adj.mp hxy
      exact ⟨fun h ↦ hD.isLoopless.not_adj_self x.1 (by rw [← h] at hadj; exact hadj), hadj⟩
    | @tail w y _ hwy ih =>
      obtain ⟨hxw, hxw_adj⟩ := ih; have hwy_adj : D.Adj w.1 y.1 := induce_adj.mp hwy
      have hwy_ne : w ≠ y := fun h ↦
        hD.isLoopless.not_adj_self w.1 (by rw [← h] at hwy_adj; exact hwy_adj)
      have hyx : y = x := by
        by_contra hyx_ne
        have hsub : ({x.1, w.1, y.1} : Finset V) ⊆ S := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Subtype.coe_prop _
        have h3 : ({x.1, w.1, y.1} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hwy_ne]
          · simp [hxw, Ne.symm hyx_ne]
        have := (Finset.card_le_card hsub).trans hcard; omega
      rw [hyx] at hwy_adj; exact (hD.not_adj_symm hxw_adj hwy_adj).elim
  intro x hx; exact (hstep hx).1 rfl
/-- The canonical singleton weight function assigning weight `1` to singleton finsets and `0` to
all other finsets. -/
def singletonAcyclicWeight : Finset V → ℝ := fun S ↦ if S.card = 1 then 1 else 0
lemma singletonAcyclicWeight_def (S : Finset V) :
    singletonAcyclicWeight S = if S.card = 1 then 1 else 0 := rfl
@[simp] theorem singletonAcyclicWeight_singleton (v : V) :
    singletonAcyclicWeight ({v} : Finset V) = 1 := by simp [singletonAcyclicWeight]
theorem singletonAcyclicWeight_nonneg (S : Finset V) : 0 ≤ singletonAcyclicWeight S := by
  dsimp [singletonAcyclicWeight]; split_ifs <;> norm_num
end CoreGeneral
section Core
variable {V W : Type*} [Fintype V]
/-- The finset of all vertex subsets `S : Finset V` inducing an acyclic subdigraph of `D`. -/
noncomputable def acyclicSets (D : Digraph V) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | (D.induce (S : Set V)).IsAcyclic}).toFinset
lemma acyclicSets_def (D : Digraph V) :
    D.acyclicSets = (Set.toFinite {S : Finset V | (D.induce (S : Set V)).IsAcyclic}).toFinset := rfl
@[simp, grind =] theorem mem_acyclicSets_iff {D : Digraph V} {S : Finset V} :
    S ∈ D.acyclicSets ↔ (D.induce (S : Set V)).IsAcyclic := by simp [acyclicSets]
theorem empty_mem_acyclicSets (D : Digraph V) : (∅ : Finset V) ∈ D.acyclicSets := by
  rw [mem_acyclicSets_iff]; intro ⟨x, hx⟩ _; simp at hx
theorem IsLoopless.singleton_mem_acyclicSets {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    ({v} : Finset V) ∈ D.acyclicSets := by
  rw [mem_acyclicSets_iff]; intro ⟨x, hx⟩ hxx
  obtain ⟨⟨y, hy⟩, hxy, -⟩ := TransGen.head'_iff.mp hxx
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  have hadj : D.Adj x y := induce_adj.mp hxy; rw [hx, hy] at hadj; exact hD.not_adj_self v hadj
theorem mem_acyclicSets_of_subset {D : Digraph V} {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂)
    (h₂ : S₂ ∈ D.acyclicSets) : S₁ ∈ D.acyclicSets := by
  rw [mem_acyclicSets_iff] at h₂ ⊢
  let φ : (D.induce (S₁ : Set V)).Hom (D.induce (S₂ : Set V)) :=
    ⟨fun x ↦ ⟨x.1, hS x.2⟩, fun {x y} hxy ↦
      induce_adj.mpr (show D.Adj x.1 y.1 from induce_adj.mp hxy)⟩
  exact φ.isAcyclic_of_codomain h₂
@[simp] theorem acyclicSets_reverse (D : Digraph V) : D.reverse.acyclicSets = D.acyclicSets := by
  ext S; simp [mem_acyclicSets_iff, ← reverse_induce, isAcyclic_reverse_iff]
theorem acyclicSets_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) : D₂.acyclicSets ⊆ D₁.acyclicSets :=
  fun _ hS ↦ mem_acyclicSets_iff.mpr
    ((mem_acyclicSets_iff.mp hS).anti fun _ _ hxy ↦ induce_adj.mpr (hle (induce_adj.mp hxy)))
theorem IsTournament.mem_acyclicSets_iff_isTrans {D : Digraph V} (hD : D.IsTournament)
    {S : Finset V} : S ∈ D.acyclicSets ↔ IsTrans (S : Set V) (D.induce (S : Set V)).Adj := by
  rw [mem_acyclicSets_iff, (hD.induce _).isTrans_iff_isAcyclic]

private lemma mem_acyclicSets_of_subset_induce_fiber {D : Digraph V} {k : ℕ} {S : Set V}
    {c : S → Fin k} (hc : (D.induce S).IsAcyclicColoring c) {T : Finset V} {i : Fin k}
    (hT : ∀ w ∈ T, ∃ hw : w ∈ S, c ⟨w, hw⟩ = i) : T ∈ D.acyclicSets := by
  rw [mem_acyclicSets_iff]
  let φ : (D.induce (T : Set V)).Hom ((D.induce S).induce (c ⁻¹' {i})) :=
    ⟨fun x ↦ ⟨⟨x.1, (hT x.1 x.2).choose⟩, (hT x.1 x.2).choose_spec⟩, fun hxy ↦ by
      have h0 : D.Adj _ _ := induce_adj.mp hxy; exact induce_adj.mpr (induce_adj.mpr h0)⟩
  exact φ.isAcyclic_of_codomain (hc i)
/-- Total weight assigned by `z` to acyclic vertex sets containing `v`. -/
noncomputable def vertexCoverWeight (D : Digraph V) (z : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ (Set.toFinite {S : Finset V | (D.induce (S : Set V)).IsAcyclic ∧ v ∈ S}).toFinset, z S
lemma vertexCoverWeight_def (D : Digraph V) (z : Finset V → ℝ) (v : V) : D.vertexCoverWeight z v =
    ∑ S ∈ (Set.toFinite {S : Finset V | (D.induce (S : Set V)).IsAcyclic ∧ v ∈ S}).toFinset, z S :=
  rfl
/-- Total weight of `z` summed over all acyclic vertex sets `D.acyclicSets`. -/
noncomputable def totalAcyclicWeight (D : Digraph V) (z : Finset V → ℝ) : ℝ :=
  ∑ S ∈ D.acyclicSets, z S
lemma totalAcyclicWeight_def (D : Digraph V) (z : Finset V → ℝ) :
    D.totalAcyclicWeight z = ∑ S ∈ D.acyclicSets, z S := rfl
/-- Total weight assigned by `z` to acyclic vertex sets containing both `a` and `b`. -/
noncomputable def arcCoverage (D : Digraph V) (z : Finset V → ℝ) (a b : V) : ℝ := ∑ S ∈
  (Set.toFinite {S : Finset V | (D.induce (S : Set V)).IsAcyclic ∧ a ∈ S ∧ b ∈ S}).toFinset, z S
lemma arcCoverage_def (D : Digraph V) (z : Finset V → ℝ) (a b : V) : D.arcCoverage z a b = ∑ S ∈
    (Set.toFinite {S : Finset V | (D.induce (S : Set V)).IsAcyclic ∧ a ∈ S ∧ b ∈ S}).toFinset,
      z S := rfl
theorem vertexCoverWeight_eq_sum_acyclicSets_ite [DecidableEq V] (D : Digraph V)
    (z : Finset V → ℝ) (v : V) :
    D.vertexCoverWeight z v = ∑ S ∈ D.acyclicSets, if v ∈ S then z S else 0 := by
  rw [vertexCoverWeight_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp [mem_acyclicSets_iff]) fun _ _ ↦ rfl
theorem arcCoverage_eq_sum_acyclicSets_ite [DecidableEq V] (D : Digraph V)
    (z : Finset V → ℝ) (a b : V) :
    D.arcCoverage z a b = ∑ S ∈ D.acyclicSets, if a ∈ S ∧ b ∈ S then z S else 0 := by
  rw [arcCoverage_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp [mem_acyclicSets_iff]) fun _ _ ↦ rfl
theorem vertexCoverWeight_nonneg {D : Digraph V} {z : Finset V → ℝ}
    (hz : ∀ S ∈ D.acyclicSets, 0 ≤ z S) (v : V) : 0 ≤ D.vertexCoverWeight z v :=
  Finset.sum_nonneg fun _ hS ↦ hz _ (mem_acyclicSets_iff.mpr ((Set.Finite.mem_toFinset _).mp hS).1)
theorem vertexCoverWeight_congr {D : Digraph V} {z₁ z₂ : Finset V → ℝ}
    (h : ∀ S ∈ D.acyclicSets, z₁ S = z₂ S) (v : V) :
    D.vertexCoverWeight z₁ v = D.vertexCoverWeight z₂ v := Finset.sum_congr rfl fun _ hS ↦
  h _ (mem_acyclicSets_iff.mpr ((Set.Finite.mem_toFinset _).mp hS).1)
theorem totalAcyclicWeight_nonneg {D : Digraph V} {z : Finset V → ℝ}
    (hz : ∀ S ∈ D.acyclicSets, 0 ≤ z S) : 0 ≤ D.totalAcyclicWeight z := Finset.sum_nonneg hz
theorem totalAcyclicWeight_congr {D : Digraph V} {z₁ z₂ : Finset V → ℝ}
    (h : ∀ S ∈ D.acyclicSets, z₁ S = z₂ S) : D.totalAcyclicWeight z₁ = D.totalAcyclicWeight z₂ :=
  Finset.sum_congr rfl h
theorem totalAcyclicWeight_eq_sum_of_supported {D : Digraph V} {z : Finset V → ℝ}
    (hz : D.IsSupportedOnAcyclicSets z) : D.totalAcyclicWeight z = ∑ S : Finset V, z S :=
  Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦
    hz S fun hacyc ↦ hnot (mem_acyclicSets_iff.mpr hacyc)
theorem vertexCoverWeight_le_totalAcyclicWeight {D : Digraph V} {z : Finset V → ℝ}
    (hz : ∀ S ∈ D.acyclicSets, 0 ≤ z S) (v : V) :
    D.vertexCoverWeight z v ≤ D.totalAcyclicWeight z := Finset.sum_le_sum_of_subset_of_nonneg
  (fun _ hS ↦ mem_acyclicSets_iff.mpr ((Set.Finite.mem_toFinset _).mp hS).1) fun _ hS _ ↦ hz _ hS
@[simp] theorem vertexCoverWeight_reverse (D : Digraph V) (z : Finset V → ℝ) (v : V) :
    D.reverse.vertexCoverWeight z v = D.vertexCoverWeight z v := by
  classical simp only [vertexCoverWeight_eq_sum_acyclicSets_ite, acyclicSets_reverse]
@[simp] theorem totalAcyclicWeight_reverse (D : Digraph V) (z : Finset V → ℝ) :
    D.reverse.totalAcyclicWeight z = D.totalAcyclicWeight z := by
  simp only [totalAcyclicWeight_def, acyclicSets_reverse]
@[simp] theorem arcCoverage_self (D : Digraph V) (z : Finset V → ℝ) (a : V) :
    D.arcCoverage z a a = D.vertexCoverWeight z a := by
  simp only [arcCoverage_def, vertexCoverWeight_def, and_self]
theorem arcCoverage_comm (D : Digraph V) (z : Finset V → ℝ) (a b : V) :
    D.arcCoverage z a b = D.arcCoverage z b a := by
  simp only [arcCoverage_def, and_comm (a := a ∈ _)]
theorem arcCoverage_nonneg {D : Digraph V} {z : Finset V → ℝ}
    (hz : ∀ S ∈ D.acyclicSets, 0 ≤ z S) (a b : V) : 0 ≤ D.arcCoverage z a b :=
  Finset.sum_nonneg fun _ hS ↦ hz _ (mem_acyclicSets_iff.mpr ((Set.Finite.mem_toFinset _).mp hS).1)
theorem arcCoverage_congr {D : Digraph V} {z₁ z₂ : Finset V → ℝ}
    (h : ∀ S ∈ D.acyclicSets, z₁ S = z₂ S) (a b : V) :
    D.arcCoverage z₁ a b = D.arcCoverage z₂ a b := Finset.sum_congr rfl fun _ hS ↦
  h _ (mem_acyclicSets_iff.mpr ((Set.Finite.mem_toFinset _).mp hS).1)
theorem arcCoverage_le_vertexCoverWeight_left {D : Digraph V} {z : Finset V → ℝ}
    (hz : ∀ S ∈ D.acyclicSets, 0 ≤ z S) (a b : V) :
    D.arcCoverage z a b ≤ D.vertexCoverWeight z a :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
    have h := (Set.Finite.mem_toFinset _).mp hS; exact (Set.Finite.mem_toFinset _).mpr ⟨h.1, h.2.1⟩)
    fun _ hS _ ↦ hz _ (mem_acyclicSets_iff.mpr ((Set.Finite.mem_toFinset _).mp hS).1)
theorem arcCoverage_le_vertexCoverWeight_right {D : Digraph V} {z : Finset V → ℝ}
    (hz : ∀ S ∈ D.acyclicSets, 0 ≤ z S) (a b : V) :
    D.arcCoverage z a b ≤ D.vertexCoverWeight z b := by
  rw [arcCoverage_comm]; exact arcCoverage_le_vertexCoverWeight_left hz b a
@[simp] theorem arcCoverage_reverse (D : Digraph V) (z : Finset V → ℝ) (a b : V) :
    D.reverse.arcCoverage z a b = D.arcCoverage z a b := by
  classical simp only [arcCoverage_eq_sum_acyclicSets_ite, acyclicSets_reverse]

/-- A weight function `z : Finset V → ℝ` is a fractional acyclic coloring of `D` if `z` is
nonnegative on `D.acyclicSets` and every vertex receives total cover weight at least `1`. -/
def IsFractionalAcyclicColoring (D : Digraph V) (z : Finset V → ℝ) : Prop :=
  (∀ S ∈ D.acyclicSets, 0 ≤ z S) ∧ ∀ v : V, 1 ≤ D.vertexCoverWeight z v
lemma isFractionalAcyclicColoring_def (D : Digraph V) (z : Finset V → ℝ) :
    D.IsFractionalAcyclicColoring z =
      ((∀ S ∈ D.acyclicSets, 0 ≤ z S) ∧ ∀ v : V, 1 ≤ D.vertexCoverWeight z v) := rfl
@[grind =] theorem isFractionalAcyclicColoring_iff {D : Digraph V} {z : Finset V → ℝ} :
    D.IsFractionalAcyclicColoring z ↔
      (∀ S ∈ D.acyclicSets, 0 ≤ z S) ∧ ∀ v : V, 1 ≤ D.vertexCoverWeight z v := .rfl
theorem IsFractionalAcyclicColoring.nonneg {D : Digraph V} {z : Finset V → ℝ}
    (hz : D.IsFractionalAcyclicColoring z) {S : Finset V} (hS : S ∈ D.acyclicSets) : 0 ≤ z S :=
  hz.1 S hS
theorem IsFractionalAcyclicColoring.one_le_vertexCoverWeight {D : Digraph V} {z : Finset V → ℝ}
    (hz : D.IsFractionalAcyclicColoring z) (v : V) : 1 ≤ D.vertexCoverWeight z v := hz.2 v
theorem IsFractionalAcyclicColoring.totalAcyclicWeight_nonneg {D : Digraph V} {z : Finset V → ℝ}
    (hz : D.IsFractionalAcyclicColoring z) : 0 ≤ D.totalAcyclicWeight z :=
  Digraph.totalAcyclicWeight_nonneg hz.1
@[simp] theorem isFractionalAcyclicColoring_reverse_iff {D : Digraph V} {z : Finset V → ℝ} :
    D.reverse.IsFractionalAcyclicColoring z ↔ D.IsFractionalAcyclicColoring z := by
  simp only [isFractionalAcyclicColoring_iff, acyclicSets_reverse, vertexCoverWeight_reverse]
/-- A fractional acyclic coloring `z` is tight if `0 ≤ z` everywhere, `z` is supported on
`D.acyclicSets`, and every vertex receives cover weight equal to `1`. -/
def IsTightFractionalAcyclicColoring (D : Digraph V) (z : Finset V → ℝ) : Prop :=
  (∀ S : Finset V, 0 ≤ z S) ∧ D.IsSupportedOnAcyclicSets z ∧ ∀ v : V, D.vertexCoverWeight z v = 1
lemma isTightFractionalAcyclicColoring_def (D : Digraph V) (z : Finset V → ℝ) :
    D.IsTightFractionalAcyclicColoring z = ((∀ S : Finset V, 0 ≤ z S) ∧
      D.IsSupportedOnAcyclicSets z ∧ ∀ v : V, D.vertexCoverWeight z v = 1) := rfl
@[grind =] theorem isTightFractionalAcyclicColoring_iff {D : Digraph V} {z : Finset V → ℝ} :
    D.IsTightFractionalAcyclicColoring z ↔ ((∀ S : Finset V, 0 ≤ z S) ∧
      D.IsSupportedOnAcyclicSets z ∧ ∀ v : V, D.vertexCoverWeight z v = 1) := .rfl
theorem IsTightFractionalAcyclicColoring.isFractionalAcyclicColoring {D : Digraph V}
    {z : Finset V → ℝ} (hz : D.IsTightFractionalAcyclicColoring z) :
    D.IsFractionalAcyclicColoring z := ⟨fun _ _ ↦ hz.1 _, fun v ↦ (hz.2.2 v).ge⟩
@[simp] theorem isTightFractionalAcyclicColoring_reverse_iff {D : Digraph V} {z : Finset V → ℝ} :
    D.reverse.IsTightFractionalAcyclicColoring z ↔ D.IsTightFractionalAcyclicColoring z := by
  simp only [isTightFractionalAcyclicColoring_iff, isSupportedOnAcyclicSets_reverse_iff,
    vertexCoverWeight_reverse]
/-- The fractional dichromatic (chromatic) number of a finite digraph `D`: infimum of total
weights over all fractional acyclic colorings of `D`. -/
noncomputable def fractionalChromaticNumber (D : Digraph V) : ℝ :=
  sInf {w : ℝ | ∃ z : Finset V → ℝ, D.IsFractionalAcyclicColoring z ∧ D.totalAcyclicWeight z = w}
lemma fractionalChromaticNumber_def (D : Digraph V) : D.fractionalChromaticNumber =
    sInf {w : ℝ | ∃ z : Finset V → ℝ,
      D.IsFractionalAcyclicColoring z ∧ D.totalAcyclicWeight z = w} := rfl
@[simp] theorem fractionalChromaticNumber_reverse (D : Digraph V) :
    D.reverse.fractionalChromaticNumber = D.fractionalChromaticNumber := by
  simp only [fractionalChromaticNumber_def, isFractionalAcyclicColoring_reverse_iff,
    totalAcyclicWeight_reverse]

omit [Fintype V] in
theorem isSupportedOnAcyclicSets_singletonAcyclicWeight {D : Digraph V} (hD : D.IsLoopless) :
    D.IsSupportedOnAcyclicSets singletonAcyclicWeight := fun S hS ↦ by
  have hne : S.card ≠ 1 := fun hc ↦ by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact hS fun ⟨x, hx⟩ hxx ↦ by
      obtain ⟨⟨y, hy⟩, hxy, -⟩ := TransGen.head'_iff.mp hxx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      have hadj : D.Adj x y := induce_adj.mp hxy; rw [hx, hy] at hadj; exact hD.not_adj_self v hadj
  simp [singletonAcyclicWeight, hne]
theorem vertexCoverWeight_singletonAcyclicWeight {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.vertexCoverWeight singletonAcyclicWeight v = 1 := by
  rw [vertexCoverWeight_def, Finset.sum_eq_single ({v} : Finset V)]
  · exact singletonAcyclicWeight_singleton v
  · intro S hS hne
    have h := (Set.Finite.mem_toFinset _).mp hS
    have hcard : S.card ≠ 1 := fun hc ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc; exact hne (by rw [Finset.mem_singleton.mp h.2])
    simp [singletonAcyclicWeight, hcard]
  · intro hnot; exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr
      ⟨mem_acyclicSets_iff.mp (hD.singleton_mem_acyclicSets v), by simp⟩))
theorem isTightFractionalAcyclicColoring_singletonAcyclicWeight {D : Digraph V}
    (hD : D.IsLoopless) : D.IsTightFractionalAcyclicColoring singletonAcyclicWeight :=
  ⟨singletonAcyclicWeight_nonneg, isSupportedOnAcyclicSets_singletonAcyclicWeight hD,
    vertexCoverWeight_singletonAcyclicWeight hD⟩
theorem isFractionalAcyclicColoring_singletonAcyclicWeight {D : Digraph V} (hD : D.IsLoopless) :
    D.IsFractionalAcyclicColoring singletonAcyclicWeight :=
  (isTightFractionalAcyclicColoring_singletonAcyclicWeight hD).isFractionalAcyclicColoring
theorem totalAcyclicWeight_singletonAcyclicWeight {D : Digraph V} (hD : D.IsLoopless) :
    D.totalAcyclicWeight singletonAcyclicWeight = (Fintype.card V : ℝ) := by
  classical
  have him : (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) ⊆ D.acyclicSets := fun S hS ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS; exact hD.singleton_mem_acyclicSets v
  rw [totalAcyclicWeight_def, ← Finset.sum_subset him]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]; simp
  · intro S _ hnot
    have hcard : S.card ≠ 1 := fun hc ↦ by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact hnot (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    simp [singletonAcyclicWeight, hcard]

theorem le_fractionalChromaticNumber_of_forall {D : Digraph V} (hD : D.IsLoopless) {c : ℝ}
    (h : ∀ z : Finset V → ℝ, D.IsFractionalAcyclicColoring z → c ≤ D.totalAcyclicWeight z) :
    c ≤ D.fractionalChromaticNumber :=
  le_csInf ⟨D.totalAcyclicWeight singletonAcyclicWeight, singletonAcyclicWeight,
    isFractionalAcyclicColoring_singletonAcyclicWeight hD, rfl⟩
    (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
theorem fractionalChromaticNumber_nonneg (D : Digraph V) : 0 ≤ D.fractionalChromaticNumber :=
  Real.sInf_nonneg (by rintro _ ⟨_, hz, rfl⟩; exact hz.totalAcyclicWeight_nonneg)
theorem fractionalChromaticNumber_le_totalAcyclicWeight {D : Digraph V} {z : Finset V → ℝ}
    (hz : D.IsFractionalAcyclicColoring z) : D.fractionalChromaticNumber ≤ D.totalAcyclicWeight z :=
  csInf_le ⟨0, by rintro _ ⟨_, hz', rfl⟩; exact hz'.totalAcyclicWeight_nonneg⟩ ⟨z, hz, rfl⟩
theorem fractionalChromaticNumber_le_card {D : Digraph V} (hD : D.IsLoopless) :
    D.fractionalChromaticNumber ≤ (Fintype.card V : ℝ) :=
  (fractionalChromaticNumber_le_totalAcyclicWeight
    (isFractionalAcyclicColoring_singletonAcyclicWeight hD)).trans_eq
    (totalAcyclicWeight_singletonAcyclicWeight hD)
@[simp] theorem fractionalChromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.fractionalChromaticNumber = 0 :=
  le_antisymm (by simpa using fractionalChromaticNumber_le_card (D := D) fun v ↦ isEmptyElim v)
    D.fractionalChromaticNumber_nonneg
theorem fractionalChromaticNumber_le_of_acyclicColorable {D : Digraph V} {k : ℕ}
    (hk : D.AcyclicColorable k) : D.fractionalChromaticNumber ≤ (k : ℝ) := by
  classical
  obtain ⟨c, hc⟩ := hk
  let S : Fin k → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  have hS_acyc : ∀ i : Fin k, S i ∈ D.acyclicSets := fun i ↦ by
    rw [mem_acyclicSets_iff]
    exact Digraph.Hom.isAcyclic_of_codomain
      (⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2⟩,
        fun {x y} hxy ↦ induce_adj.mpr (show D.Adj x.1 y.1 from induce_adj.mp hxy)⟩ :
        (D.induce (S i : Set V)).Hom (D.induce (c ⁻¹' {i}))) (hc i)
  let z : Finset V → ℝ := fun T ↦ ∑ i : Fin k, if T = S i then 1 else 0
  have hz : D.IsFractionalAcyclicColoring z := by
    refine ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num, fun v ↦ ?_⟩
    rw [vertexCoverWeight_eq_sum_acyclicSets_ite,
      Finset.sum_congr rfl fun T _ ↦ show (if v ∈ T then z T else 0) =
        ∑ i : Fin k, if v ∈ T ∧ T = S i then (1 : ℝ) else 0 by by_cases hv : v ∈ T <;> simp [z, hv],
      Finset.sum_comm]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin k ↦
      ∑ T ∈ D.acyclicSets, if v ∈ T ∧ T = S i then (1 : ℝ) else 0)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (c v)))
    rw [Finset.sum_eq_single (S (c v)) (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (hS_acyc (c v)) h)]
    simp [S]
  have htot : D.totalAcyclicWeight z ≤ (k : ℝ) := by
    rw [totalAcyclicWeight_def, show ∑ T ∈ D.acyclicSets, z T =
        ∑ i : Fin k, ∑ T ∈ D.acyclicSets, if T = S i then (1 : ℝ) else 0 from Finset.sum_comm,
      Finset.sum_congr rfl fun i _ ↦ show (∑ T ∈ D.acyclicSets, if T = S i then (1 : ℝ) else 0) = 1
        by rw [Finset.sum_eq_single (S i) (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (hS_acyc i) h)]
           simp]; simp
  exact (fractionalChromaticNumber_le_totalAcyclicWeight hz).trans htot
theorem fractionalChromaticNumber_le_chromaticNumber {D : Digraph V} (hD : D.IsLoopless) :
    D.fractionalChromaticNumber ≤ (D.chromaticNumber : ℝ) :=
  fractionalChromaticNumber_le_of_acyclicColorable
    ((chromaticNumber_le_iff_acyclicColorable hD).mp le_rfl)
theorem IsLoopless.one_le_fractionalChromaticNumber [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) : 1 ≤ D.fractionalChromaticNumber := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact le_fractionalChromaticNumber_of_forall hD fun z hz ↦
    (hz.one_le_vertexCoverWeight v).trans (vertexCoverWeight_le_totalAcyclicWeight hz.1 v)
theorem IsAcyclic.fractionalChromaticNumber_eq_one [Nonempty V] {D : Digraph V}
    (hD : D.IsAcyclic) : D.fractionalChromaticNumber = 1 :=
  le_antisymm (by
    simpa using fractionalChromaticNumber_le_of_acyclicColorable (acyclicColorable_one_iff.mpr hD))
    hD.isLoopless.one_le_fractionalChromaticNumber

/-- A vertex weight function `μ : V → ℝ` is a fractional feedback clique of `D` if `μ ≥ 0` and
`∑ v ∈ S, μ v ≤ 1` for every acyclic vertex set `S ∈ D.acyclicSets`. -/
def IsFractionalFeedbackClique (D : Digraph V) (μ : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ μ v) ∧ ∀ S ∈ D.acyclicSets, ∑ v ∈ S, μ v ≤ 1
lemma isFractionalFeedbackClique_def (D : Digraph V) (μ : V → ℝ) :
    D.IsFractionalFeedbackClique μ =
      ((∀ v : V, 0 ≤ μ v) ∧ ∀ S ∈ D.acyclicSets, ∑ v ∈ S, μ v ≤ 1) := rfl
@[grind =] theorem isFractionalFeedbackClique_iff {D : Digraph V} {μ : V → ℝ} :
    D.IsFractionalFeedbackClique μ ↔
      (∀ v : V, 0 ≤ μ v) ∧ ∀ S ∈ D.acyclicSets, ∑ v ∈ S, μ v ≤ 1 := .rfl
theorem IsFractionalFeedbackClique.nonneg {D : Digraph V} {μ : V → ℝ}
    (hμ : D.IsFractionalFeedbackClique μ) (v : V) : 0 ≤ μ v := hμ.1 v
theorem IsFractionalFeedbackClique.sum_le_one {D : Digraph V} {μ : V → ℝ}
    (hμ : D.IsFractionalFeedbackClique μ) {S : Finset V} (hS : S ∈ D.acyclicSets) :
    ∑ v ∈ S, μ v ≤ 1 := hμ.2 S hS
theorem IsFractionalFeedbackClique.apply_le_one {D : Digraph V} (hD : D.IsLoopless) {μ : V → ℝ}
    (hμ : D.IsFractionalFeedbackClique μ) (v : V) : μ v ≤ 1 := by
  simpa using hμ.sum_le_one (hD.singleton_mem_acyclicSets v)
theorem zero_isFractionalFeedbackClique (D : Digraph V) : D.IsFractionalFeedbackClique 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩
@[simp] theorem isFractionalFeedbackClique_reverse_iff {D : Digraph V} {μ : V → ℝ} :
    D.reverse.IsFractionalFeedbackClique μ ↔ D.IsFractionalFeedbackClique μ := by
  simp only [isFractionalFeedbackClique_iff, acyclicSets_reverse]

/-- The fractional feedback clique number of a finite digraph `D`: supremum of `∑ v, μ v` over
all fractional feedback cliques `μ` of `D`. -/
noncomputable def fractionalFeedbackCliqueNumber (D : Digraph V) : ℝ :=
  sSup {w : ℝ | ∃ μ : V → ℝ, D.IsFractionalFeedbackClique μ ∧ ∑ v : V, μ v = w}
lemma fractionalFeedbackCliqueNumber_def (D : Digraph V) : D.fractionalFeedbackCliqueNumber =
    sSup {w : ℝ | ∃ μ : V → ℝ, D.IsFractionalFeedbackClique μ ∧ ∑ v : V, μ v = w} := rfl
@[simp] theorem fractionalFeedbackCliqueNumber_reverse (D : Digraph V) :
    D.reverse.fractionalFeedbackCliqueNumber = D.fractionalFeedbackCliqueNumber := by
  simp only [fractionalFeedbackCliqueNumber_def, isFractionalFeedbackClique_reverse_iff]
private lemma bddAbove_fractionalFeedbackClique_weights {D : Digraph V} (hD : D.IsLoopless) :
    BddAbove {w : ℝ | ∃ μ : V → ℝ, D.IsFractionalFeedbackClique μ ∧ ∑ v : V, μ v = w} :=
  ⟨(Fintype.card V : ℝ), by
    rintro _ ⟨μ, hμ, rfl⟩
    calc ∑ v : V, μ v ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hμ.apply_le_one hD v
      _ = (Fintype.card V : ℝ) := by simp⟩
theorem le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique {D : Digraph V}
    (hD : D.IsLoopless) {μ : V → ℝ} (hμ : D.IsFractionalFeedbackClique μ) :
    ∑ v : V, μ v ≤ D.fractionalFeedbackCliqueNumber :=
  le_csSup (bddAbove_fractionalFeedbackClique_weights hD) ⟨μ, hμ, rfl⟩
theorem fractionalFeedbackCliqueNumber_le_of_forall {D : Digraph V} {c : ℝ}
    (h : ∀ μ : V → ℝ, D.IsFractionalFeedbackClique μ → ∑ v : V, μ v ≤ c) :
    D.fractionalFeedbackCliqueNumber ≤ c := csSup_le
  ⟨0, 0, D.zero_isFractionalFeedbackClique, by simp⟩ (by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ)
theorem fractionalFeedbackCliqueNumber_nonneg {D : Digraph V} (hD : D.IsLoopless) :
    0 ≤ D.fractionalFeedbackCliqueNumber := by
  simpa using le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD
    D.zero_isFractionalFeedbackClique
end Core
/-! ### 2. Weak and Strong LP Duality, Tight Optimal Colorings, and Functoriality -/
section DualityAndTightness
variable {V : Type*} [Fintype V]
/-- **Weak LP duality**: the total weight of any fractional feedback clique is at most the total
weight of any fractional acyclic coloring. -/
theorem IsFractionalFeedbackClique.sum_le_totalAcyclicWeight {D : Digraph V} {μ : V → ℝ}
    {z : Finset V → ℝ} (hμ : D.IsFractionalFeedbackClique μ)
    (hz : D.IsFractionalAcyclicColoring z) : ∑ v : V, μ v ≤ D.totalAcyclicWeight z := by
  classical
  have hswap : ∑ v : V, μ v * D.vertexCoverWeight z v =
      ∑ S ∈ D.acyclicSets, (∑ v ∈ S, μ v) * z S := calc
    ∑ v : V, μ v * D.vertexCoverWeight z v
        = ∑ v : V, ∑ S ∈ D.acyclicSets, μ v * (if v ∈ S then z S else 0) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [vertexCoverWeight_eq_sum_acyclicSets_ite, Finset.mul_sum]
    _ = ∑ S ∈ D.acyclicSets, ∑ v : V, μ v * (if v ∈ S then z S else 0) := Finset.sum_comm
    _ = ∑ S ∈ D.acyclicSets, (∑ v ∈ S, μ v) * z S := Finset.sum_congr rfl fun S _ ↦ by
          rw [Finset.sum_mul]; trans ∑ v : V, if v ∈ S then μ v * z S else 0
          · exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
          · simp [Finset.sum_ite_mem]
  calc ∑ v : V, μ v ≤ ∑ v : V, μ v * D.vertexCoverWeight z v := Finset.sum_le_sum fun v _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hz.one_le_vertexCoverWeight v) (hμ.nonneg v)
    _ = ∑ S ∈ D.acyclicSets, (∑ v ∈ S, μ v) * z S := hswap
    _ ≤ ∑ S ∈ D.acyclicSets, z S := Finset.sum_le_sum fun S hS ↦ by
        simpa using mul_le_mul_of_nonneg_right (hμ.sum_le_one hS) (hz.nonneg hS)
    _ = D.totalAcyclicWeight z := (D.totalAcyclicWeight_def z).symm
/-- Weak LP duality between fractional feedback clique number and fractional dichromatic number. -/
theorem fractionalFeedbackCliqueNumber_le_fractionalChromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) : D.fractionalFeedbackCliqueNumber ≤ D.fractionalChromaticNumber :=
  le_fractionalChromaticNumber_of_forall hD fun _ hz ↦
    fractionalFeedbackCliqueNumber_le_of_forall fun _ hμ ↦ hμ.sum_le_totalAcyclicWeight hz
private noncomputable def feedbackCliquePolytopeMatrix (D : Digraph V) :
    Matrix (V ⊕ D.acyclicSets) V ℤ := by
  classical exact Matrix.of fun r u ↦
    Sum.elim (fun v ↦ if u = v then -1 else 0) (fun S ↦ if u ∈ S.1 then 1 else 0) r
private def feedbackCliquePolytopeRhs (D : Digraph V) : V ⊕ D.acyclicSets → ℤ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
private lemma mem_feedbackCliquePolytope_iff (D : Digraph V) (μ : V → ℝ) :
    μ ∈ (D.feedbackCliquePolytopeMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦ (D.feedbackCliquePolytopeRhs r : ℝ)) ↔ D.IsFractionalFeedbackClique μ := by
  classical
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, isFractionalFeedbackClique_iff]
  simp only [Sum.forall, Subtype.forall, Matrix.mulVec, dotProduct, Matrix.map_apply,
    feedbackCliquePolytopeMatrix, feedbackCliquePolytopeRhs, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, Int.cast_zero, Int.cast_one]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall₂_congr fun S _ ↦ ?_)
  · simp [Int.cast_ite]
  · simp [Finset.sum_ite_mem]
private lemma exists_extreme_optimal_fractionalFeedbackClique {D : Digraph V} (hD : D.IsLoopless) :
    ∃ μ : V → ℝ, D.IsFractionalFeedbackClique μ ∧
      ∀ μ' : V → ℝ, D.IsFractionalFeedbackClique μ' → ∑ v : V, μ' v ≤ ∑ v : V, μ v := by
  let P : Set (V → ℝ) := (D.feedbackCliquePolytopeMatrix.map
    (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun r ↦ (D.feedbackCliquePolytopeRhs r : ℝ))
  have hP_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt V) P :=
    isRationalPolyhedron_int_halfspacePolyhedron
      D.feedbackCliquePolytopeMatrix D.feedbackCliquePolytopeRhs
  have hP_ne : P.Nonempty :=
    ⟨0, (mem_feedbackCliquePolytope_iff D 0).mpr D.zero_isFractionalFeedbackClique⟩
  have hP_bdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V → ℝ)]; refine ⟨1, fun μ hμ ↦ ?_⟩
    have hfc := (mem_feedbackCliquePolytope_iff D μ).mp hμ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v; rw [Real.norm_eq_abs, abs_of_nonneg (hfc.nonneg v)]; exact hfc.apply_le_one hD v
  obtain ⟨μ, hμ_ext, -, hμ_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hP_rat hP_bdd hP_ne (fun _ : V ↦ 1)
  exact ⟨μ, (mem_feedbackCliquePolytope_iff D μ).mp hμ_ext.1, fun μ' hμ' ↦ by
    simpa [dotProduct] using hμ_max ((mem_feedbackCliquePolytope_iff D μ').mpr hμ')⟩
private lemma exists_isFractionalAcyclicColoring_totalWeight_le_of_max_clique {D : Digraph V}
    (hD : D.IsLoopless) {c : ℝ}
    (hmax : ∀ μ : V → ℝ, D.IsFractionalFeedbackClique μ → ∑ v : V, μ v ≤ c) :
    ∃ z : Finset V → ℝ, D.IsFractionalAcyclicColoring z ∧ D.totalAcyclicWeight z ≤ c := by
  classical
  let A : Matrix (V ⊕ Unit) D.acyclicSets ℝ := Matrix.of fun r S ↦
    Sum.elim (fun v ↦ if v ∈ S.1 then (-1 : ℝ) else 0) (fun _ ↦ 1) r
  let b : V ⊕ Unit → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ c)
  have hdual : ∀ y : V ⊕ Unit → ℝ, 0 ≤ y → 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y := fun y hy0 hAy ↦ by
    let u : V → ℝ := fun v ↦ y (Sum.inl v); let t : ℝ := y (Sum.inr ())
    have hu0 : ∀ v : V, 0 ≤ u v := fun v ↦ hy0 (Sum.inl v)
    have hS_le : ∀ S ∈ D.acyclicSets, ∑ v ∈ S, u v ≤ t := fun S hS ↦ by
      have h := hAy ⟨S, hS⟩
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        one_mul, ite_mul, neg_mul, zero_mul, Pi.zero_apply] at h
      rw [show (∑ v : V, if v ∈ S then -u v else 0) = -∑ v ∈ S, u v by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_neg_distrib]] at h; linarith
    rw [show b ⬝ᵥ y = c * t - ∑ v : V, u v by
      simp [b, u, t, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_comm], sub_nonneg]
    rcases eq_or_lt_of_le (hy0 (Sum.inr ())) with ht_zero | ht_pos
    · have ht0 : t = 0 := ht_zero.symm
      have hu_zero : ∀ v : V, u v = 0 := fun v ↦ by
        have hv := hS_le {v} (hD.singleton_mem_acyclicSets v)
        simp only [Finset.sum_singleton, ht0] at hv; exact le_antisymm hv (hu0 v)
      simp [hu_zero, ht0]
    · let μ : V → ℝ := fun v ↦ t⁻¹ * u v
      have hμ : D.IsFractionalFeedbackClique μ :=
        ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hu0 v), fun S hS ↦ by
          rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hS_le S hS)
            (inv_nonneg.mpr ht_pos.le)).trans_eq (inv_mul_cancel₀ ht_pos.ne')⟩
      have hle := hmax μ hμ
      rw [show ∑ v : V, μ v = t⁻¹ * ∑ v : V, u v from (Finset.mul_sum ..).symm] at hle
      have hmul := mul_le_mul_of_nonneg_left hle ht_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm] at hmul
  obtain ⟨x, hx0, hAx⟩ := (A.exists_nonneg_mulVec_le_iff b).mpr hdual
  let z : Finset V → ℝ := fun S ↦ if hS : S ∈ D.acyclicSets then x ⟨S, hS⟩ else 0
  have hz_apply (S : D.acyclicSets) : z S.1 = x S := dite_eq_left_of_eq_true (eq_true S.2)
  have hz_tot : D.totalAcyclicWeight z = ∑ S : D.acyclicSets, x S := by
    rw [totalAcyclicWeight_def, ← Finset.sum_coe_sort D.acyclicSets]
    exact Finset.sum_congr rfl fun S _ ↦ hz_apply S
  have hz_vw : ∀ v : V, 1 ≤ D.vertexCoverWeight z v := fun v ↦ by
    have hv := hAx (Sum.inl v)
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, ite_mul, neg_mul,
      one_mul, zero_mul] at hv
    rw [vertexCoverWeight_eq_sum_acyclicSets_ite, ← Finset.sum_coe_sort D.acyclicSets]
    rw [show (∑ S : D.acyclicSets, if v ∈ S.1 then -x S else 0) =
      -∑ S : D.acyclicSets, if v ∈ S.1 then z S.1 else 0 by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hmem : v ∈ S.1 <;> simp [hmem, hz_apply S]]
      at hv; linarith
  exact ⟨z, ⟨fun S hS ↦ (hz_apply ⟨S, hS⟩).symm ▸ hx0 ⟨S, hS⟩, hz_vw⟩,
    by have ht := hAx (Sum.inr ()); simpa [A, b, Matrix.mulVec, dotProduct, hz_tot] using ht⟩
/-- **Strong LP duality**: for every finite loopless digraph `D`, the fractional feedback clique
number equals the fractional dichromatic number. -/
theorem fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) : D.fractionalFeedbackCliqueNumber = D.fractionalChromaticNumber := by
  obtain ⟨μ, hμ, hμ_max⟩ := exists_extreme_optimal_fractionalFeedbackClique hD
  obtain ⟨z, hz, hz_le⟩ := exists_isFractionalAcyclicColoring_totalWeight_le_of_max_clique hD hμ_max
  linarith [fractionalFeedbackCliqueNumber_le_fractionalChromaticNumber hD,
    (fractionalChromaticNumber_le_totalAcyclicWeight hz).trans hz_le,
    le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD hμ]
/-- Every finite loopless digraph admits an optimal fractional feedback clique attaining
`D.fractionalChromaticNumber`. -/
theorem exists_isFractionalFeedbackClique_eq_fractionalChromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ μ : V → ℝ, D.IsFractionalFeedbackClique μ ∧ ∑ v : V, μ v = D.fractionalChromaticNumber := by
  obtain ⟨μ, hμ, hμ_max⟩ := exists_extreme_optimal_fractionalFeedbackClique hD
  rw [← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber hD]
  exact ⟨μ, hμ, le_antisymm (le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD hμ)
    (fractionalFeedbackCliqueNumber_le_of_forall hμ_max)⟩
/-- Every finite loopless digraph admits an optimal fractional acyclic coloring attaining
`D.fractionalChromaticNumber`. -/
theorem exists_isFractionalAcyclicColoring_eq_fractionalChromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) : ∃ z : Finset V → ℝ, D.IsFractionalAcyclicColoring z ∧
      D.totalAcyclicWeight z = D.fractionalChromaticNumber := by
  obtain ⟨z, hz, hz_le⟩ := exists_isFractionalAcyclicColoring_totalWeight_le_of_max_clique hD
    (c := D.fractionalChromaticNumber) fun μ hμ ↦ by
      rw [← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber hD]
      exact le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD hμ
  exact ⟨z, hz, le_antisymm hz_le (fractionalChromaticNumber_le_totalAcyclicWeight hz)⟩
private lemma sum_insert_eq_sum_filter [DecidableEq V] {D : Digraph V} {z : Finset V → ℝ}
    (hz_supp : D.IsSupportedOnAcyclicSets z) (v₀ : V) (A B : Finset (Finset V))
    (hA : ∀ T ∈ A, T ∈ D.acyclicSets ∧ v₀ ∉ T) (hB : ∀ S ∈ B, S ∈ D.acyclicSets ∧ v₀ ∈ S)
    (hAB : ∀ T ∈ A, insert v₀ T ∈ D.acyclicSets → insert v₀ T ∈ B)
    (hBA : ∀ S ∈ B, S.erase v₀ ∈ A) : ∑ T ∈ A, z (insert v₀ T) = ∑ S ∈ B, z S := by
  classical
  let A₁ : Finset (Finset V) := A.filter fun T ↦ insert v₀ T ∈ D.acyclicSets
  have hsub : A₁ ⊆ A := Finset.filter_subset _ A
  have hzero : ∑ T ∈ A, z (insert v₀ T) = ∑ T ∈ A₁, z (insert v₀ T) := by
    rw [← Finset.sum_subset hsub]; intro T hTA hnot
    exact hz_supp _ (mem_acyclicSets_iff.not.mp fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hTA, hm⟩))
  rw [hzero]
  refine Finset.sum_bij (fun T _ ↦ insert v₀ T)
    (fun T hT ↦ hAB T (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hv₁ := (hA T₁ (Finset.mem_filter.mp hT₁).1).2
    have hv₂ := (hA T₂ (Finset.mem_filter.mp hT₂).1).2
    simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using
      congrArg (fun S : Finset V ↦ S.erase v₀) hEq
  · intro S hS; have hS' := hB S hS
    refine ⟨S.erase v₀, Finset.mem_filter.mpr ⟨hBA S hS, ?_⟩, Finset.insert_erase hS'.2⟩
    rw [Finset.insert_erase hS'.2]; exact hS'.1

private lemma trim_vertex_excess {D : Digraph V} (hD : D.IsLoopless) {z : Finset V → ℝ}
    (hz0 : ∀ S : Finset V, 0 ≤ z S) (hz_supp : D.IsSupportedOnAcyclicSets z) {v₀ : V}
    (hv₀ : 1 < D.vertexCoverWeight z v₀) :
    ∃ z' : Finset V → ℝ, (∀ S : Finset V, 0 ≤ z' S) ∧ D.IsSupportedOnAcyclicSets z' ∧
      D.vertexCoverWeight z' v₀ = 1 ∧
      (∀ u : V, u ≠ v₀ → D.vertexCoverWeight z' u = D.vertexCoverWeight z u) ∧
      D.totalAcyclicWeight z' ≤ D.totalAcyclicWeight z := by
  classical
  let W₀ : ℝ := D.vertexCoverWeight z v₀; have hW₀_pos : 0 < W₀ := by linarith
  let α : ℝ := 1 / W₀; have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := (div_lt_one hW₀_pos).mpr hv₀
  have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_lt.le
  let z' : Finset V → ℝ := fun T ↦ if T ∈ D.acyclicSets then
    (if v₀ ∈ T then α * z T else if T = ∅ then 0 else z T + (1 - α) * z (insert v₀ T)) else 0
  have hz'0 : ∀ T : Finset V, 0 ≤ z' T := fun T ↦ by
    dsimp [z']; split_ifs; exacts [mul_nonneg hα_pos.le (hz0 T), le_rfl,
      add_nonneg (hz0 T) (mul_nonneg h1α_nonneg (hz0 _)), le_rfl]
  have hz'_supp : D.IsSupportedOnAcyclicSets z' := fun T hnot ↦ by
    have hnot' : T ∉ D.acyclicSets := by simpa [mem_acyclicSets_iff] using hnot
    dsimp [z']; split_ifs; rfl
  have hz'_in : ∀ {T : Finset V}, T ∈ D.acyclicSets → v₀ ∈ T → z' T = α * z T := fun _ _ ↦ by
    dsimp [z']; split_ifs; rfl
  have hz'_out : ∀ {T : Finset V}, T ∈ D.acyclicSets → v₀ ∉ T → T ≠ ∅ →
      z' T = z T + (1 - α) * z (insert v₀ T) := fun _ _ _ ↦ by dsimp [z']; split_ifs; rfl
  have hz'_v₀ : D.vertexCoverWeight z' v₀ = 1 := by
    rw [vertexCoverWeight_eq_sum_acyclicSets_ite, show (∑ T ∈ D.acyclicSets,
        if v₀ ∈ T then z' T else 0) = α * ∑ T ∈ D.acyclicSets, if v₀ ∈ T then z T else 0 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      by_cases hvT : v₀ ∈ T <;> simp [hvT, hz'_in, hT], ← vertexCoverWeight_eq_sum_acyclicSets_ite]
    exact one_div_mul_cancel hW₀_pos.ne'
  have hz'_other : ∀ u : V, u ≠ v₀ → D.vertexCoverWeight z' u = D.vertexCoverWeight z u := by
    intro u huv
    let A := D.acyclicSets.filter fun T ↦ v₀ ∉ T ∧ u ∈ T
    let B := D.acyclicSets.filter fun T ↦ v₀ ∈ T ∧ u ∈ T
    have hsplit : ∀ f : Finset V → ℝ,
        D.vertexCoverWeight f u = ∑ T ∈ A, f T + ∑ S ∈ B, f S := fun f ↦ by
      rw [vertexCoverWeight_eq_sum_acyclicSets_ite, ← Finset.sum_filter,
        show D.acyclicSets.filter (fun T ↦ u ∈ T) = A ∪ B by
          ext T; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto,
        Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.1 h₂.1)]
    have hA_bij : ∑ T ∈ A, z (insert v₀ T) = ∑ S ∈ B, z S := sum_insert_eq_sum_filter hz_supp v₀ A B
      (fun T hT ↦ let h := Finset.mem_filter.mp hT; ⟨h.1, h.2.1⟩)
      (fun S hS ↦ let h := Finset.mem_filter.mp hS; ⟨h.1, h.2.1⟩)
      (fun T hT hins ↦ Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_filter.mp hT).2.2⟩)
      (fun S hS ↦ let h := Finset.mem_filter.mp hS
        Finset.mem_filter.mpr ⟨mem_acyclicSets_of_subset (Finset.erase_subset _ _) h.1,
          Finset.notMem_erase _ _, Finset.mem_erase.mpr ⟨huv, h.2.2⟩⟩)
    rw [hsplit z', hsplit z, show ∑ T ∈ A, z' T = ∑ T ∈ A, z T + (1 - α) * ∑ S ∈ B, z S by
        rw [Finset.sum_congr rfl fun T hT ↦
            let h := Finset.mem_filter.mp hT; hz'_out h.1 h.2.1 (Finset.ne_empty_of_mem h.2.2),
          Finset.sum_add_distrib, ← Finset.mul_sum, hA_bij],
      show ∑ S ∈ B, z' S = α * ∑ S ∈ B, z S by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS ↦
          let h := Finset.mem_filter.mp hS; hz'_in h.1 h.2.1]; ring
  have hz'_tot : D.totalAcyclicWeight z' ≤ D.totalAcyclicWeight z := by
    let A₀ := D.acyclicSets.filter fun T ↦ v₀ ∉ T ∧ T ≠ ∅
    let B₀ := D.acyclicSets.filter fun T ↦ v₀ ∈ T; let B₁ := B₀.filter fun T ↦ T ≠ {v₀}
    have hA₀_bij : ∑ T ∈ A₀, z (insert v₀ T) = ∑ S ∈ B₁, z S :=
      sum_insert_eq_sum_filter hz_supp v₀ A₀ B₁
        (fun T hT ↦ let h := Finset.mem_filter.mp hT; ⟨h.1, h.2.1⟩)
        (fun S hS ↦ let h := Finset.mem_filter.mp (Finset.mem_filter.mp hS).1; ⟨h.1, h.2⟩)
        (fun T hT hins ↦ by
          have h := Finset.mem_filter.mp hT
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self _ _⟩,
            fun heq ↦ h.2.2 ?_⟩
          have h0 := congrArg (fun S : Finset V ↦ S.erase v₀) heq
          simpa [Finset.erase_insert h.2.1] using h0)
        (fun S hS ↦ by
          have h := Finset.mem_filter.mp hS; have hB := Finset.mem_filter.mp h.1
          refine Finset.mem_filter.mpr ⟨mem_acyclicSets_of_subset (Finset.erase_subset _ _) hB.1,
            Finset.notMem_erase _ _, fun heq ↦ h.2 ?_⟩
          have hS_eq := Finset.insert_erase hB.2; rw [heq] at hS_eq; exact hS_eq.symm)
    have htot_split : ∀ f : Finset V → ℝ,
        D.totalAcyclicWeight f = f ∅ + ∑ T ∈ A₀, f T + ∑ S ∈ B₀, f S := fun f ↦ by
      rw [totalAcyclicWeight_def]
      have hunion : insert (∅ : Finset V) (A₀ ∪ B₀) = D.acyclicSets := by
        ext T; simp only [Finset.mem_insert, Finset.mem_union, A₀, B₀, Finset.mem_filter]
        refine ⟨?_, fun hT ↦ ?_⟩
        · rintro (rfl | ⟨hT, _⟩ | ⟨hT, _⟩); exacts [D.empty_mem_acyclicSets, hT, hT]
        · exact if hv : v₀ ∈ T then .inr (.inr ⟨hT, hv⟩)
            else if he : T = ∅ then .inl he else .inr (.inl ⟨hT, hv, he⟩)
      rw [← hunion, Finset.sum_insert (by simp [A₀, B₀]),
        Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.1 h₂)]; ring
    have hB₀_split : ∀ f : Finset V → ℝ, ∑ S ∈ B₀, f S = f {v₀} + ∑ S ∈ B₁, f S := fun f ↦ by
      have hsing : ({v₀} : Finset V) ∈ B₀ :=
        Finset.mem_filter.mpr ⟨hD.singleton_mem_acyclicSets v₀, Finset.mem_singleton_self v₀⟩
      rw [← Finset.add_sum_erase B₀ f hsing]
      exact congrArg _ (Finset.sum_congr (by ext S; simp [B₁, Finset.mem_erase, and_comm])
        fun _ _ ↦ rfl)
    rw [htot_split z', htot_split z, hB₀_split z', hB₀_split z,
      show z' ∅ = 0 by
        have h1 := D.empty_mem_acyclicSets; have h2 := Finset.notMem_empty v₀
        dsimp [z']; split_ifs; rfl,
      show ∑ T ∈ A₀, z' T = ∑ T ∈ A₀, z T + (1 - α) * ∑ S ∈ B₁, z S by
        rw [Finset.sum_congr rfl fun T hT ↦
            let h := Finset.mem_filter.mp hT; hz'_out h.1 h.2.1 h.2.2,
          Finset.sum_add_distrib, ← Finset.mul_sum, hA₀_bij],
      hz'_in (hD.singleton_mem_acyclicSets v₀) (Finset.mem_singleton_self v₀),
      show ∑ S ∈ B₁, z' S = α * ∑ S ∈ B₁, z S by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS ↦
          let h := Finset.mem_filter.mp (Finset.mem_filter.mp hS).1; hz'_in h.1 h.2]
    linarith [mul_le_of_le_one_left (hz0 {v₀}) hα_lt.le, hz0 ∅]
  exact ⟨z', hz'0, hz'_supp, hz'_v₀, hz'_other, hz'_tot⟩

/-- **Tight optimal solution theorem (upper bound form)**: every fractional acyclic coloring `z` of
a finite loopless digraph `D` can be trimmed to a tight fractional acyclic coloring `z'` of no
greater total weight. -/
theorem exists_tight_isFractionalAcyclicColoring_le {D : Digraph V} (hD : D.IsLoopless)
    {z : Finset V → ℝ} (hz : D.IsFractionalAcyclicColoring z) :
    ∃ z' : Finset V → ℝ, D.IsTightFractionalAcyclicColoring z' ∧
      D.totalAcyclicWeight z' ≤ D.totalAcyclicWeight z := by
  classical
  let z₀ : Finset V → ℝ := fun S ↦ if _ : S ∈ D.acyclicSets then z S else 0
  suffices hmain : ∀ n : ℕ, ∀ w : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ w S) → D.IsSupportedOnAcyclicSets w →
      (∀ v : V, 1 ≤ D.vertexCoverWeight w v) →
      (Finset.univ.filter fun v : V ↦ 1 < D.vertexCoverWeight w v).card = n →
      ∃ z' : Finset V → ℝ, D.IsTightFractionalAcyclicColoring z' ∧
        D.totalAcyclicWeight z' ≤ D.totalAcyclicWeight w by
    obtain ⟨z', hz', hle⟩ := hmain _ z₀
      (fun S ↦ by dsimp [z₀]; split_ifs with hS; exacts [hz.nonneg hS, le_rfl])
      (fun S hn ↦ by
        dsimp [z₀]; exact dite_eq_right_iff.mpr fun h ↦ absurd (mem_acyclicSets_iff.mp h) hn)
      (fun v ↦ (vertexCoverWeight_congr (fun _ hS ↦ dite_eq_left_iff.mpr fun hn ↦ absurd hS hn)
        v).symm ▸ hz.one_le_vertexCoverWeight v) rfl
    exact ⟨z', hz', hle.trans_eq (totalAcyclicWeight_congr fun S hS ↦
      dite_eq_left_iff.mpr fun hn ↦ absurd hS hn)⟩
  intro n; induction n with
  | zero =>
    intro w hw0 hwsup hwcov hcard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    exact ⟨w, ⟨hw0, hwsup, fun v ↦ le_antisymm (not_lt.mp (hcard (Finset.mem_univ v))) (hwcov v)⟩,
      le_rfl⟩
  | succ m ih =>
    intro w hw0 hwsup hwcov hcard
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 <
      (Finset.univ.filter fun v : V ↦ 1 < D.vertexCoverWeight w v).card)
    obtain ⟨w₁, hw₁_0, hw₁_sup, hw₁_v₀, hw₁_other, hw₁_tot⟩ :=
      trim_vertex_excess hD hw0 hwsup (Finset.mem_filter.mp hv₀).2
    have hfilt_eq : (Finset.univ.filter fun v : V ↦ 1 < D.vertexCoverWeight w₁ v) =
        (Finset.univ.filter fun v : V ↦ 1 < D.vertexCoverWeight w v).erase v₀ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      rcases eq_or_ne v v₀ with rfl | hne_v
      · simp [hw₁_v₀]
      · simp [hne_v, hw₁_other v hne_v]
    obtain ⟨z', hz', hle⟩ := ih w₁ hw₁_0 hw₁_sup
      (fun v ↦ by rcases eq_or_ne v v₀ with rfl | h; exacts [hw₁_v₀.ge, hw₁_other v h ▸ hwcov v])
      (by rw [hfilt_eq, Finset.card_erase_of_mem hv₀, hcard]; omega)
    exact ⟨z', hz', hle.trans hw₁_tot⟩
/-- **Tight optimal solution theorem (attainment form)**: every finite loopless digraph `D` admits
an optimal tight fractional acyclic coloring attaining `D.fractionalChromaticNumber`. -/
theorem exists_tight_isFractionalAcyclicColoring_eq_fractionalChromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) : ∃ z : Finset V → ℝ, D.IsTightFractionalAcyclicColoring z ∧
      D.totalAcyclicWeight z = D.fractionalChromaticNumber := by
  obtain ⟨z₀, hz₀, htot₀⟩ := exists_isFractionalAcyclicColoring_eq_fractionalChromaticNumber hD
  obtain ⟨z, hz, hle⟩ := exists_tight_isFractionalAcyclicColoring_le hD hz₀
  exact ⟨z, hz, le_antisymm (hle.trans_eq htot₀)
    (fractionalChromaticNumber_le_totalAcyclicWeight hz.isFractionalAcyclicColoring)⟩
private lemma iso_acyclicSets_map {A B : Type*} [Fintype A] [Fintype B] {G₁ : Digraph A}
    {G₂ : Digraph B} (ψ : G₁.Iso G₂) {S : Finset B} :
    S.map ψ.symm.toEquiv.toEmbedding ∈ G₁.acyclicSets ↔ S ∈ G₂.acyclicSets := by
  rw [mem_acyclicSets_iff, mem_acyclicSets_iff]
  have himg : ψ.symm '' (S : Set B) = ((S.map ψ.symm.toEquiv.toEmbedding : Finset A) : Set A) := by
    ext x; simp
  exact (Iso.induce (D := G₂) (E := G₁) ψ.symm himg).isAcyclic_iff.symm
private lemma iso_feedbackClique_weight_subset {A B : Type*} [Fintype A] [Fintype B]
    {G₁ : Digraph A} {G₂ : Digraph B} (ψ : G₁.Iso G₂) :
    {w : ℝ | ∃ μ : A → ℝ, G₁.IsFractionalFeedbackClique μ ∧ ∑ v : A, μ v = w} ⊆
      {w : ℝ | ∃ μ : B → ℝ, G₂.IsFractionalFeedbackClique μ ∧ ∑ u : B, μ u = w} := by
  rintro w ⟨μ, hμ, rfl⟩
  refine ⟨fun u ↦ μ (ψ.symm u), ⟨fun u ↦ hμ.nonneg (ψ.symm u), fun S hS ↦ ?_⟩,
    Equiv.sum_comp ψ.symm.toEquiv μ⟩
  rw [show ∑ u ∈ S, μ (ψ.symm u) = ∑ v ∈ S.map ψ.symm.toEquiv.toEmbedding, μ v by
    simp [Finset.sum_map]]
  exact hμ.sum_le_one ((iso_acyclicSets_map ψ).mpr hS)
theorem Iso.fractionalFeedbackCliqueNumber_eq {W : Type*} [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    D.fractionalFeedbackCliqueNumber = E.fractionalFeedbackCliqueNumber :=
  congrArg sSup (Set.Subset.antisymm (iso_feedbackClique_weight_subset φ)
    (iso_feedbackClique_weight_subset φ.symm))
private lemma iso_fractionalAcyclicColoring_weight_subset {A B : Type*} [Fintype A] [Fintype B]
    {G₁ : Digraph A} {G₂ : Digraph B} (ψ : G₁.Iso G₂) :
    {w : ℝ | ∃ z : Finset A → ℝ, G₁.IsFractionalAcyclicColoring z ∧ G₁.totalAcyclicWeight z = w} ⊆
      {w : ℝ | ∃ z : Finset B → ℝ, G₂.IsFractionalAcyclicColoring z ∧
        G₂.totalAcyclicWeight z = w} := by
  classical
  rintro w ⟨z, hz, rfl⟩
  let z₂ : Finset B → ℝ := fun S ↦ z (S.map ψ.symm.toEquiv.toEmbedding)
  have hmap_bij : ∀ f : Finset A → ℝ,
      ∑ S ∈ G₂.acyclicSets, f (S.map ψ.symm.toEquiv.toEmbedding) = ∑ T ∈ G₁.acyclicSets, f T :=
    fun f ↦ Finset.sum_bij (fun S _ ↦ S.map ψ.symm.toEquiv.toEmbedding)
      (fun _ hS ↦ (iso_acyclicSets_map ψ).mpr hS) (fun _ _ _ _ h ↦ Finset.map_injective _ h)
      (fun T hT ↦ by
        have hTT : (T.map ψ.toEquiv.toEmbedding).map ψ.symm.toEquiv.toEmbedding = T := by
          ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv]
          exact ⟨fun ⟨_, ⟨a, ha, ha'⟩, ha''⟩ ↦ by simpa [← ha'', ← ha'] using ha,
            fun hv ↦ ⟨ψ v, ⟨v, hv, rfl⟩, ψ.symm_apply_apply v⟩⟩
        exact ⟨T.map ψ.toEquiv.toEmbedding, (iso_acyclicSets_map ψ).mp (hTT.symm ▸ hT), hTT⟩)
      (fun _ _ ↦ rfl)
  refine ⟨z₂, ⟨fun _ hS ↦ hz.nonneg ((iso_acyclicSets_map ψ).mpr hS), fun u ↦ ?_⟩, ?_⟩
  · rw [vertexCoverWeight_eq_sum_acyclicSets_ite]
    have h1 : ∀ S ∈ G₂.acyclicSets, (if u ∈ S then z₂ S else 0) =
        (if ψ.symm u ∈ S.map ψ.symm.toEquiv.toEmbedding then
          z (S.map ψ.symm.toEquiv.toEmbedding) else 0) := fun S _ ↦ by
      have hmem : u ∈ S ↔ ψ.symm u ∈ S.map ψ.symm.toEquiv.toEmbedding :=
        ⟨fun hu ↦ Finset.mem_map.mpr ⟨u, hu, rfl⟩, fun hm ↦ by
          obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp hm; exact (ψ.symm.injective hweq) ▸ hw⟩
      simp [z₂, hmem]
    rw [Finset.sum_congr rfl h1, hmap_bij fun T ↦ if ψ.symm u ∈ T then z T else 0,
      ← vertexCoverWeight_eq_sum_acyclicSets_ite]
    exact hz.one_le_vertexCoverWeight (ψ.symm u)
  · rw [totalAcyclicWeight_def, totalAcyclicWeight_def]; exact hmap_bij z
theorem Iso.fractionalChromaticNumber_eq {W : Type*} [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) : D.fractionalChromaticNumber = E.fractionalChromaticNumber :=
  congrArg sInf (Set.Subset.antisymm (iso_fractionalAcyclicColoring_weight_subset φ)
    (iso_fractionalAcyclicColoring_weight_subset φ.symm))
/-- Spanning subdigraph monotonicity: adding arcs to a finite loopless digraph cannot decrease its
fractional dichromatic number. -/
theorem fractionalChromaticNumber_mono {D₁ D₂ : Digraph V} (hD₂ : D₂.IsLoopless) (hle : D₁ ≤ D₂) :
    D₁.fractionalChromaticNumber ≤ D₂.fractionalChromaticNumber := by
  have hD₁ : D₁.IsLoopless := hD₂.anti hle
  rw [← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber hD₁,
    ← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber hD₂]
  exact fractionalFeedbackCliqueNumber_le_of_forall fun μ hμ ↦
    le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD₂
      ⟨hμ.nonneg, fun _ hS ↦ hμ.sum_le_one (acyclicSets_anti hle hS)⟩
/-- **Induced subdigraph monotonicity**: for any finite loopless digraph `D` and `s : Set V`,
`(D.induce s).fractionalChromaticNumber ≤ D.fractionalChromaticNumber`. -/
theorem fractionalChromaticNumber_induce_le {D : Digraph V} (hD : D.IsLoopless) (s : Set V)
    [Fintype s] : (D.induce s).fractionalChromaticNumber ≤ D.fractionalChromaticNumber := by
  classical
  rw [← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber (hD.induce s),
    ← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber hD]
  refine fractionalFeedbackCliqueNumber_le_of_forall fun μ hμ ↦ ?_
  let μ' : V → ℝ := fun v ↦ if hv : v ∈ s then μ ⟨v, hv⟩ else 0
  have hsum_set (S : Finset V) :
      ∑ v ∈ S, μ' v = ∑ x ∈ Finset.univ.filter (fun x : s ↦ x.1 ∈ S), μ x := by
    have hsub : ∑ v ∈ S, μ' v = ∑ v ∈ S.filter (· ∈ s), μ' v := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ ↦ by dsimp [μ']; split_ifs <;> rfl
    have hmap : (Finset.univ.filter fun x : s ↦ x.1 ∈ S).map
        ⟨Subtype.val, Subtype.val_injective⟩ = S.filter (· ∈ s) := by
      ext v; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, hw, hwS, hwv⟩ ↦ hwv ▸ ⟨hwS, hw⟩, fun ⟨hvS, hvs⟩ ↦ ⟨v, hvs, hvS, rfl⟩⟩
    rw [hsub, ← hmap, Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by simp [μ', x.2]
  have hμ' : D.IsFractionalFeedbackClique μ' := by
    refine ⟨fun v ↦ by dsimp [μ']; split_ifs with hv; exacts [hμ.nonneg ⟨v, hv⟩, le_rfl],
      fun S hS ↦ ?_⟩
    let T : Finset s := Finset.univ.filter fun x : s ↦ x.1 ∈ S
    have hT : T ∈ (D.induce s).acyclicSets := by
      rw [mem_acyclicSets_iff] at hS ⊢
      let φ : ((D.induce s).induce (T : Set s)).Hom (D.induce (S : Set V)) :=
        ⟨fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2⟩,
          fun hxy ↦ by
            have h0 : D.Adj _ _ := induce_adj.mp (induce_adj.mp hxy); exact induce_adj.mpr h0⟩
      exact φ.isAcyclic_of_codomain hS
    rw [hsum_set S]; exact hμ.sum_le_one hT
  exact (by simpa using hsum_set Finset.univ : ∑ v : V, μ' v = ∑ x : s, μ x) ▸
    le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD hμ'

end DualityAndTightness

/-! ### 3. Tournament Theorems and Sharpness Witnesses -/

section WeightedAux

private lemma exists_weighted_ge_of_sum_le {V : Type*} {S : Finset V} {p f : V → ℝ} {c : ℝ}
    (hp0 : ∀ x ∈ S, 0 ≤ p x) (hsum : 0 < ∑ x ∈ S, p x)
    (hle : (∑ x ∈ S, p x) * c ≤ ∑ x ∈ S, p x * f x) : ∃ x ∈ S, c ≤ f x := by
  by_contra hno; push Not at hno
  obtain ⟨x₀, hx₀, hpx₀⟩ : ∃ x ∈ S, 0 < p x := by
    by_contra hz; push Not at hz
    have := Finset.sum_eq_zero fun x hx ↦ le_antisymm (hz x hx) (hp0 x hx); linarith
  have hlt := Finset.sum_lt_sum (fun x hx ↦ mul_le_mul_of_nonneg_left (hno x hx).le (hp0 x hx))
    ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hno x₀ hx₀) hpx₀⟩
  rw [← Finset.sum_mul] at hlt; linarith
end WeightedAux
section TournamentBounds
variable {V : Type*} [Fintype V]
/-- **Acyclicity below `3 / 2`**: every finite tournament `D` with
`D.fractionalChromaticNumber < 3 / 2` is acyclic. -/
theorem IsTournament.isAcyclic_of_fractionalChromaticNumber_lt_three_halves {D : Digraph V}
    (hD : D.IsTournament) (h : D.fractionalChromaticNumber < 3 / 2) : D.IsAcyclic := by
  classical
  by_contra hnot
  obtain ⟨_, u, v, w, huv, hvw, huw, -, h1, h2, h3⟩ :=
    not_not.mp ((hD.isAcyclic_iff_not_exists_isCyclicTriangle).not.mp hnot)
  let C : Finset V := {u, v, w}
  have hC_card : C.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  let μ : V → ℝ := fun x ↦ if x ∈ C then 1 / 2 else 0
  have hμ : D.IsFractionalFeedbackClique μ := ⟨fun x ↦ by dsimp [μ]; split_ifs <;> norm_num,
    fun S hS ↦ by
      have hnot_sub : ¬ C ⊆ S := fun hsub ↦ by
        rw [mem_acyclicSets_iff] at hS
        let u' : (S : Set V) := ⟨u, hsub (by simp [C])⟩
        let v' : (S : Set V) := ⟨v, hsub (by simp [C])⟩
        let w' : (S : Set V) := ⟨w, hsub (by simp [C])⟩
        exact hS u' (((TransGen.single (induce_adj.mpr h1 : (D.induce (S : Set V)).Adj u' v')).tail
          (induce_adj.mpr h2 : (D.induce (S : Set V)).Adj v' w')).tail
          (induce_adj.mpr h3 : (D.induce (S : Set V)).Adj w' u'))
      have hlt_card : (S ∩ C).card < 3 := hC_card ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_right, fun hEq ↦ hnot_sub (hEq ▸ Finset.inter_subset_left)⟩)
      have hle_two : ((S ∩ C).card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hlt_card
      calc ∑ x ∈ S, μ x = ∑ x ∈ S, if x ∈ C then (1 / 2 : ℝ) else 0 := rfl
        _ = ∑ x ∈ S ∩ C, (1 / 2 : ℝ) := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        _ = ((S ∩ C).card : ℝ) * (1 / 2) := by simp
        _ ≤ 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num⟩
  have hsum : ∑ x : V, μ x = 3 / 2 := calc
    ∑ x : V, μ x = ∑ x : V, if x ∈ C then (1 / 2 : ℝ) else 0 := rfl
    _ = ∑ x ∈ C, (1 / 2 : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = 3 / 2 := by simp [hC_card]; norm_num
  linarith [(le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique hD.isLoopless hμ).trans
    (fractionalFeedbackCliqueNumber_le_fractionalChromaticNumber hD.isLoopless)]

/-- **General SCC fractional reduction**: on a nonempty finite loopless digraph `D`, if every
strongly connected component induces a subdigraph with fractional dichromatic number at most `M`,
then `D.fractionalChromaticNumber ≤ M`. -/
theorem fractionalChromaticNumber_le_of_forall_scc [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) {M : ℝ}
    (hM : ∀ C : D.SCC, let _ := Fintype.ofFinite C.carrier
      (D.induce C.carrier).fractionalChromaticNumber ≤ M) :
    D.fractionalChromaticNumber ≤ M := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨v⟩ := ‹Nonempty V›; let _ := Fintype.ofFinite (D.toSCC v).carrier
    exact (fractionalChromaticNumber_nonneg _).trans (hM (D.toSCC v))
  rw [← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber hD]
  refine fractionalFeedbackCliqueNumber_le_of_forall fun μ hμ ↦ ?_
  have hex_max : ∀ C : D.SCC, let _ := Fintype.ofFinite C.carrier
      ∃ S ∈ (D.induce C.carrier).acyclicSets, ∀ T ∈ (D.induce C.carrier).acyclicSets,
        ∑ x ∈ T, μ x.1 ≤ ∑ x ∈ S, μ x.1 := fun C ↦ by
    let _ := Fintype.ofFinite C.carrier
    exact Finset.exists_max_image (D.induce C.carrier).acyclicSets (fun T ↦ ∑ x ∈ T, μ x.1)
      ⟨∅, empty_mem_acyclicSets _⟩
  let S_C : ∀ C : D.SCC, Finset C.carrier := fun C ↦ (hex_max C).choose
  have hS_C_mem : ∀ C : D.SCC, let _ := Fintype.ofFinite C.carrier
      S_C C ∈ (D.induce C.carrier).acyclicSets := fun C ↦ (hex_max C).choose_spec.1
  have hS_C_max : ∀ C : D.SCC, let _ := Fintype.ofFinite C.carrier
      ∀ T ∈ (D.induce C.carrier).acyclicSets, ∑ x ∈ T, μ x.1 ≤ ∑ x ∈ S_C C, μ x.1 :=
    fun C ↦ (hex_max C).choose_spec.2
  let α : D.SCC → ℝ := fun C ↦ ∑ x ∈ S_C C, μ x.1
  have hα_nonneg : ∀ C : D.SCC, 0 ≤ α C := fun C ↦ Finset.sum_nonneg fun x _ ↦ hμ.nonneg x.1
  have hC_sum_le : ∀ C : D.SCC, ∑ x ∈ C.finset, μ x ≤ α C * M := fun C ↦ by
    let _ := Fintype.ofFinite C.carrier
    have hsum_eq : ∑ x ∈ C.finset, μ x = ∑ x : C.carrier, μ x.1 := by
      let e : C.finset ≃ C.carrier := Equiv.subtypeEquivRight fun _ ↦ SCC.mem_finset
      rw [← Finset.sum_coe_sort C.finset μ]
      convert Fintype.sum_equiv e (fun x ↦ μ x.1) (fun x ↦ μ x.1) (fun _ ↦ rfl)
    rw [hsum_eq]; rcases (hα_nonneg C).eq_or_lt with h0 | hpos
    · have hzero : ∀ x : C.carrier, μ x.1 = 0 := fun x ↦ by
        have hx_le := hS_C_max C {x} ((hD.induce C.carrier).singleton_mem_acyclicSets x)
        simp only [Finset.sum_singleton] at hx_le
        exact le_antisymm (hx_le.trans (by simp [α, ← h0])) (hμ.nonneg x.1)
      simp [← h0, hzero]
    · let μ_C : C.carrier → ℝ := fun x ↦ (α C)⁻¹ * μ x.1
      have hμ_C : (D.induce C.carrier).IsFractionalFeedbackClique μ_C :=
        ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hμ.nonneg x.1), fun T hT ↦ by
          rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hS_C_max C T hT)
            (inv_nonneg.mpr hpos.le)).trans_eq (inv_mul_cancel₀ hpos.ne')⟩
      have hle_M : ∑ x : C.carrier, μ_C x ≤ M := by
        have hMC : (D.induce C.carrier).fractionalChromaticNumber ≤ M := hM C
        rw [← fractionalFeedbackCliqueNumber_eq_fractionalChromaticNumber (hD.induce C.carrier)]
          at hMC
        exact (le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique
          (hD.induce C.carrier) hμ_C).trans hMC
      have hmul := mul_le_mul_of_nonneg_left hle_M hpos.le
      rwa [show α C * ∑ x : C.carrier, μ_C x = ∑ x : C.carrier, μ x.1 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
          dsimp [μ_C]; field_simp [hpos.ne']] at hmul
  let S_all := Finset.univ.biUnion fun C : D.SCC ↦ (S_C C).map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_all_acyc : S_all ∈ D.acyclicSets := by
    rw [mem_acyclicSets_iff]; intro x hx
    let C : D.SCC := D.toSCC x.1; let _ := Fintype.ofFinite C.carrier
    have mem_SC : ∀ {w : (S_all : Set V)} (hwC : w.1 ∈ C.carrier),
        (⟨w.1, hwC⟩ : C.carrier) ∈ S_C C := fun {w} hwC ↦ by
      obtain ⟨C', _, hm⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp w.2)
      obtain ⟨w', hw', hw'_eq⟩ := Finset.mem_map.mp hm; have hw'_val : w'.1 = w.1 := hw'_eq
      have hCC' : C' = C :=
        (SCC.mem_carrier.mp w'.2).symm.trans (SCC.mem_carrier.mp (hw'_val ▸ hwC))
      subst hCC'; exact (Subtype.ext hw'_val : w' = ⟨w.1, hwC⟩) ▸ hw'
    have hlift : ∀ {y z : (S_all : Set V)}, TransGen (D.induce (S_all : Set V)).Adj y z →
        ReflTransGen D.Adj x.1 y.1 → ReflTransGen D.Adj z.1 x.1 →
        ∃ (hyC : y.1 ∈ C.carrier) (hzC : z.1 ∈ C.carrier),
          TransGen ((D.induce C.carrier).induce (S_C C : Set C.carrier)).Adj
            ⟨⟨y.1, hyC⟩, mem_SC hyC⟩ ⟨⟨z.1, hzC⟩, mem_SC hzC⟩ := fun hyz ↦ by
      induction hyz with
      | @single z hyz =>
        intro hxy hzx; have hyzD : D.Adj _ z.1 := induce_adj.mp hyz
        exact ⟨SCC.mem_carrier_of_reflTransGen_between rfl rfl hxy (.head hyzD hzx),
          SCC.mem_carrier_of_reflTransGen_between rfl rfl (hxy.tail hyzD) hzx,
          .single (induce_adj.mpr (induce_adj.mpr hyzD))⟩
      | @tail w z _ hwz ih =>
        intro hxy hzx; have hwzD : D.Adj w.1 z.1 := induce_adj.mp hwz
        obtain ⟨hyC, hwC, hpath⟩ := ih hxy (.head hwzD hzx)
        exact ⟨hyC, SCC.mem_carrier_of_reflTransGen_between rfl rfl
          ((SCC.reflTransGen_of_mem_carrier rfl hwC).tail hwzD) hzx,
          hpath.tail (induce_adj.mpr (induce_adj.mpr hwzD))⟩
    obtain ⟨hxC, _, hxx⟩ := hlift hx .refl .refl
    exact (mem_acyclicSets_iff.mp (hS_C_mem C)) ⟨⟨x.1, hxC⟩, mem_SC hxC⟩ hxx
  have hα_sum_le : ∑ C : D.SCC, α C ≤ 1 := by
    have hdisj : ((Finset.univ : Finset D.SCC) : Set D.SCC).PairwiseDisjoint
        fun C : D.SCC ↦ (S_C C).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro C₁ _ C₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
      obtain ⟨x₁, _, hx₁⟩ := Finset.mem_map.mp hv₁; obtain ⟨x₂, _, hx₂⟩ := Finset.mem_map.mp hv₂
      have heq : x₂.1 = x₁.1 := hx₂.trans hx₁.symm
      exact hne ((SCC.mem_carrier.mp x₁.2).symm.trans (heq ▸ SCC.mem_carrier.mp x₂.2))
    calc ∑ C : D.SCC, α C
        = ∑ C : D.SCC, ∑ v ∈ (S_C C).map ⟨Subtype.val, Subtype.val_injective⟩, μ v :=
          Finset.sum_congr rfl fun C _ ↦ by simp [α, Finset.sum_map]
      _ = ∑ v ∈ S_all, μ v := (Finset.sum_biUnion hdisj).symm
      _ ≤ 1 := hμ.sum_le_one hS_all_acyc
  calc ∑ v : V, μ v
      = ∑ v ∈ (Finset.univ : Finset D.SCC).biUnion SCC.finset, μ v := by rw [SCC.biUnion_finset]
    _ = ∑ C : D.SCC, ∑ v ∈ C.finset, μ v :=
        Finset.sum_biUnion fun _ _ _ _ hne ↦ SCC.disjoint_finset_of_ne hne
    _ ≤ ∑ C : D.SCC, α C * M := Finset.sum_le_sum fun C _ ↦ hC_sum_le C
    _ = (∑ C : D.SCC, α C) * M := (Finset.sum_mul ..).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hα_sum_le hM_nonneg
    _ = M := one_mul M

/-- **Tournament SCC fractional reduction**: if `Nonempty V` and every SCC of a tournament `D` has
fractional dichromatic number at most `M`, then `D.fractionalChromaticNumber ≤ M`. -/
theorem IsTournament.fractionalChromaticNumber_le_of_forall_scc [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) {M : ℝ}
    (hM : ∀ C : D.SCC, let _ := Fintype.ofFinite C.carrier
      (D.induce C.carrier).fractionalChromaticNumber ≤ M) :
    D.fractionalChromaticNumber ≤ M :=
  _root_.Digraph.fractionalChromaticNumber_le_of_forall_scc hD.isLoopless hM

/-- The finite in-neighborhood `D.inNeighborSet u` as a `Finset V`. -/
noncomputable def inNeighborFinset (D : Digraph V) (u : V) : Finset V :=
  (Set.toFinite (D.inNeighborSet u)).toFinset
@[simp, grind =] theorem mem_inNeighborFinset_iff {D : Digraph V} {u v : V} :
    v ∈ D.inNeighborFinset u ↔ D.Adj v u := by simp [inNeighborFinset]

/-- The finite out-neighborhood `D.outNeighborSet u` as a `Finset V`. -/
noncomputable def outNeighborFinset (D : Digraph V) (u : V) : Finset V :=
  (Set.toFinite (D.outNeighborSet u)).toFinset
@[simp, grind =] theorem mem_outNeighborFinset_iff {D : Digraph V} {u w : V} :
    w ∈ D.outNeighborFinset u ↔ D.Adj u w := by simp [outNeighborFinset]

private lemma tournament_sum_mul_outNeighbor_eq {D : Digraph V} (hD : D.IsTournament)
    (y : V → ℝ) :
    2 * ∑ v : V, y v * ∑ u ∈ D.outNeighborFinset v, y u =
      (∑ v : V, y v) ^ 2 - ∑ v : V, y v ^ 2 := by
  classical
  have h1 : ∑ v : V, y v * ∑ u ∈ D.outNeighborFinset v, y u =
      ∑ v : V, ∑ u : V, (if D.Adj v u then y v * y u else 0) := Finset.sum_congr rfl fun v _ ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]; exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
  have h2 : ∑ v : V, ∑ u : V, (if D.Adj u v then y v * y u else 0) =
      ∑ v : V, ∑ u : V, (if D.Adj v u then y v * y u else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hpair : ∀ v u : V, (if D.Adj v u then y v * y u else 0) +
      (if D.Adj u v then y v * y u else 0) = if v = u then 0 else y v * y u := fun v u ↦ by
    by_cases hvu : v = u
    · subst hvu; simp [hD.isLoopless.not_adj_self v]
    · by_cases hadj : D.Adj v u
      · simp [hvu, hadj, hD.isOriented.not_adj_symm hadj]
      · simp [hvu, hadj, (hD.adj_iff_not_adj hvu).not.mp hadj]
  calc 2 * ∑ v : V, y v * ∑ u ∈ D.outNeighborFinset v, y u
      = ∑ v : V, ∑ u : V, (if D.Adj v u then y v * y u else 0) +
          ∑ v : V, ∑ u : V, (if D.Adj u v then y v * y u else 0) := by rw [h1, h2, two_mul]
    _ = ∑ v : V, ∑ u : V, (if v = u then 0 else y v * y u) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ hpair v u
    _ = ∑ v : V, ∑ u : V, y v * y u - ∑ v : V, ∑ u : V, (if v = u then y v * y u else 0) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = (∑ v : V, y v) ^ 2 - ∑ v : V, y v ^ 2 := by
          rw [sq, Fintype.sum_mul_sum]; congr 1; exact Finset.sum_congr rfl fun v _ ↦ by simp [sq]

/-- **Fractional out-domination bound (`≤ 2`)**: every finite tournament `D` admits a nonnegative
weight function `d : V → ℝ` of total weight at most `2` satisfying
`1 ≤ d u + ∑ v ∈ D.inNeighborFinset u, d v` for every vertex `u`. -/
theorem IsTournament.exists_fractionalOutDominating_sum_le_two {D : Digraph V}
    (hD : D.IsTournament) : ∃ d : V → ℝ, (∀ v : V, 0 ≤ d v) ∧ ∑ v : V, d v ≤ 2 ∧
      ∀ u : V, 1 ≤ d u + ∑ v ∈ D.inNeighborFinset u, d v := by
  classical
  let A : Matrix (V ⊕ Unit) V ℝ := Matrix.of fun r v ↦
    Sum.elim (fun u ↦ if v = u ∨ D.Adj v u then (-1 : ℝ) else 0) (fun _ ↦ 1) r
  let b : V ⊕ Unit → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 2)
  have hdual : ∀ y : V ⊕ Unit → ℝ, 0 ≤ y → 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y := fun y hy0 hAy ↦ by
    let w : V → ℝ := fun u ↦ y (Sum.inl u); let t : ℝ := y (Sum.inr ())
    have hw0 : ∀ u : V, 0 ≤ w u := fun u ↦ hy0 (Sum.inl u)
    have hv_le : ∀ v : V, w v + ∑ u ∈ D.outNeighborFinset v, w u ≤ t := fun v ↦ by
      have h := hAy v
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        one_mul, ite_mul, neg_mul, zero_mul, Pi.zero_apply] at h
      have hsum : (∑ u : V, if v = u ∨ D.Adj v u then -w u else 0) =
          -(w v + ∑ u ∈ D.outNeighborFinset v, w u) := by
        rw [show (∑ u : V, if v = u ∨ D.Adj v u then -w u else 0) =
          -(∑ u : V, if u = v ∨ D.Adj v u then w u else 0) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by
              by_cases h1 : v = u <;> by_cases h2 : D.Adj v u <;> simp [h1, h2, eq_comm],
          neg_inj, ← Finset.sum_filter, show Finset.univ.filter (fun u : V ↦ u = v ∨ D.Adj v u) =
            insert v (D.outNeighborFinset v) by ext u; simp,
          Finset.sum_insert (by simp [hD.isLoopless.not_adj_self v])]
      rw [hsum] at h; linarith
    rw [show b ⬝ᵥ y = 2 * t - ∑ u : V, w u by
      simp [b, w, t, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_comm], sub_nonneg]
    have hquad_lo : (∑ v : V, w v) ^ 2 ≤
        2 * ∑ v : V, w v * (w v + ∑ u ∈ D.outNeighborFinset v, w u) := by
      have hid := tournament_sum_mul_outNeighbor_eq hD w
      have hsq : 0 ≤ ∑ v : V, w v ^ 2 := Finset.sum_nonneg fun v _ ↦ sq_nonneg _
      rw [show ∑ v : V, w v * (w v + ∑ u ∈ D.outNeighborFinset v, w u) =
        ∑ v : V, w v ^ 2 + ∑ v : V, w v * ∑ u ∈ D.outNeighborFinset v, w u by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; linarith
    have hquad_hi : 2 * ∑ v : V, w v * (w v + ∑ u ∈ D.outNeighborFinset v, w u) ≤
        2 * t * ∑ v : V, w v := by
      have hle : ∑ v : V, w v * (w v + ∑ u ∈ D.outNeighborFinset v, w u) ≤ ∑ v : V, w v * t :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hv_le v) (hw0 v)
      rw [← Finset.sum_mul] at hle; linarith
    rcases (Finset.sum_nonneg fun v _ ↦ hw0 v).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by norm_num) (hy0 (Sum.inr ()))
    · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad_lo.trans hquad_hi) hpos
  obtain ⟨d, hd0, hAd⟩ := (A.exists_nonneg_mulVec_le_iff b).mpr hdual
  refine ⟨d, hd0, by simpa [A, b, Matrix.mulVec, dotProduct] using hAd (Sum.inr ()), fun u ↦ ?_⟩
  have hu := hAd (Sum.inl u)
  simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl] at hu
  have hsum : (∑ v : V, (if v = u ∨ D.Adj v u then (-1 : ℝ) else 0) * d v) =
      -(d u + ∑ v ∈ D.inNeighborFinset u, d v) := by
    rw [Finset.sum_congr rfl fun v _ ↦ show
        (if v = u ∨ D.Adj v u then (-1 : ℝ) else 0) * d v =
          -(if v = u ∨ D.Adj v u then d v else 0) by split_ifs <;> ring,
      Finset.sum_neg_distrib, neg_inj, ← Finset.sum_filter,
      show Finset.univ.filter (fun v : V ↦ v = u ∨ D.Adj v u) = insert u (D.inNeighborFinset u) by
        ext v; simp, Finset.sum_insert (by simp [hD.isLoopless.not_adj_self u])]
  rw [hsum] at hu; linarith

/-- Filter-notation variant of `IsTournament.exists_fractionalOutDominating_sum_le_two` when
`[DecidableRel D.Adj]` is available. -/
theorem IsTournament.exists_fractionalOutDominating_sum_le_two_filter {D : Digraph V}
    (hD : D.IsTournament) [DecidableRel D.Adj] :
    ∃ d : V → ℝ, (∀ v : V, 0 ≤ d v) ∧ ∑ v : V, d v ≤ 2 ∧
      ∀ u : V, 1 ≤ d u + ∑ v with D.Adj v u, d v := by
  obtain ⟨d, hd0, hsum, hcov⟩ := hD.exists_fractionalOutDominating_sum_le_two
  refine ⟨d, hd0, hsum, fun u ↦ ?_⟩
  have heq : Finset.univ.filter (fun v ↦ D.Adj v u) = D.inNeighborFinset u := by ext v; simp
  simpa [heq] using hcov u

/-- **`2t` bound for `t`-out-bounded tournaments**: for `1 ≤ t`, every finite `t`-out-bounded
tournament `D` satisfies `D.fractionalChromaticNumber ≤ 2 * (t : ℝ)`. -/
theorem IsTournament.fractionalChromaticNumber_le_two_mul_of_isOutBounded {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (ht : 1 ≤ t) (hb : D.IsOutBounded t) :
    D.fractionalChromaticNumber ≤ 2 * (t : ℝ) := by
  classical
  obtain ⟨d, hd0, hd_sum, hd_cov⟩ := hD.exists_fractionalOutDominating_sum_le_two
  have hcol_ins : ∀ v : V, (D.induce (insert v (D.outNeighborSet v))).AcyclicColorable t :=
    fun v ↦ hD.acyclicColorable_insert_source ht Set.Subset.rfl (hb v)
  let col : ∀ v : V, ↥(insert v (D.outNeighborSet v)) → Fin t := fun v ↦ (hcol_ins v).choose
  have hcol : ∀ v : V, (D.induce (insert v (D.outNeighborSet v))).IsAcyclicColoring (col v) :=
    fun v ↦ (hcol_ins v).choose_spec
  let S : V → Fin t → Finset V := fun v i ↦
    Finset.univ.filter fun u : V ↦ ∃ hu : u ∈ insert v (D.outNeighborSet v), col v ⟨u, hu⟩ = i
  have hS_acyc : ∀ (v : V) (i : Fin t), S v i ∈ D.acyclicSets := fun v i ↦
    mem_acyclicSets_of_subset_induce_fiber (hcol v) fun _ hu ↦ (Finset.mem_filter.mp hu).2
  let z : Finset V → ℝ := fun T ↦ ∑ v : V, ∑ i : Fin t, if T = S v i then d v else 0
  have hz : D.IsFractionalAcyclicColoring z := by
    refine ⟨fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun _ _ ↦
      by split_ifs; exacts [hd0 v, le_rfl], fun u ↦ ?_⟩
    rw [vertexCoverWeight_eq_sum_acyclicSets_ite,
      Finset.sum_congr rfl fun T _ ↦ show (if u ∈ T then z T else 0) =
        ∑ v : V, ∑ i : Fin t, if u ∈ T ∧ T = S v i then d v else 0 by
          by_cases hu : u ∈ T <;> simp [z, hu],
      Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hv_term : ∀ v : V, (∑ i : Fin t, ∑ T ∈ D.acyclicSets,
        if u ∈ T ∧ T = S v i then d v else 0) = if u = v ∨ D.Adj v u then d v else 0 := fun v ↦ by
      by_cases huv : u = v ∨ D.Adj v u
      · have hu_mem : u ∈ insert v (D.outNeighborSet v) :=
          huv.elim (fun h ↦ h ▸ Set.mem_insert _ _) .inr
        let i₀ := col v ⟨u, hu_mem⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h), Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single (S v i₀) (fun _ _ h ↦ by simp [h])
            (fun h ↦ absurd (hS_acyc v i₀) h)]
          have huS : u ∈ S v i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_mem, rfl⟩
          simp [huS]
        · exact fun i _ hne ↦ Finset.sum_eq_zero fun T _ ↦ by
            split_ifs with hc
            · exfalso; have hmem := (Finset.mem_filter.mp (hc.2 ▸ hc.1)).2
              exact hne (by rw [← hmem.choose_spec, (Subtype.ext rfl :
                (⟨u, hmem.choose⟩ : ↥(insert v (D.outNeighborSet v))) = ⟨u, hu_mem⟩)])
            · rfl
        · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          split_ifs with hc
          · exact False.elim (huv (Finset.mem_filter.mp (hc.2 ▸ hc.1)).2.choose)
          · rfl
    rw [Finset.sum_congr rfl fun v _ ↦ hv_term v, ← Finset.sum_filter,
      show Finset.univ.filter (fun v : V ↦ u = v ∨ D.Adj v u) = insert u (D.inNeighborFinset u) by
        ext v; simp [eq_comm], Finset.sum_insert (by simp [hD.isLoopless.not_adj_self u])]
    exact hd_cov u
  have htot : D.totalAcyclicWeight z ≤ 2 * (t : ℝ) := by
    rw [totalAcyclicWeight_def, show (∑ T ∈ D.acyclicSets, z T) = ∑ v : V, ∑ i : Fin t,
      ∑ T ∈ D.acyclicSets, if T = S v i then d v else 0 by
      dsimp [z]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    calc ∑ v : V, ∑ i : Fin t, ∑ T ∈ D.acyclicSets, (if T = S v i then d v else 0)
        = ∑ v : V, ∑ _i : Fin t, d v := Finset.sum_congr rfl fun v _ ↦
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_eq_single (S v i) (fun _ _ h ↦ by simp [h])
                (fun h ↦ absurd (hS_acyc v i) h)]; simp
      _ = (t : ℝ) * ∑ v : V, d v := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rw [← Finset.mul_sum]
      _ ≤ (t : ℝ) * 2 := mul_le_mul_of_nonneg_left hd_sum (Nat.cast_nonneg t)
      _ = 2 * (t : ℝ) := mul_comm _ _
  exact (fractionalChromaticNumber_le_totalAcyclicWeight hz).trans htot

/-- **`25t` bound for strongly connected `t`-arc-bounded tournaments**: for `1 ≤ t`, every finite
strongly connected `t`-arc-bounded tournament satisfies
`D.fractionalChromaticNumber ≤ 25 * (t : ℝ)`. -/
theorem
    IsTournament.fractionalChromaticNumber_le_twenty_five_mul_of_isArcBounded_of_isStronglyConnected
    {D : Digraph V} (hD : D.IsTournament) {t : ℕ} (ht : 1 ≤ t) (hb : D.IsArcBounded t)
    (hsc : D.IsStronglyConnected) : D.fractionalChromaticNumber ≤ 25 * (t : ℝ) := by
  classical
  by_contra hlt
  let W : ℝ := D.fractionalChromaticNumber; have ht_pos : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hW_gt : 25 * (t : ℝ) < W := lt_of_not_ge hlt
  have hW_pos : 25 < W := by linarith
  have hW_ne : W ≠ 0 := by linarith
  obtain ⟨μ, hμ, hμ_sum⟩ :=
    exists_isFractionalFeedbackClique_eq_fractionalChromaticNumber hD.isLoopless
  let p : V → ℝ := fun x ↦ μ x / W
  have hp0 : ∀ x : V, 0 ≤ p x := fun x ↦ div_nonneg (hμ.nonneg x) (by linarith)
  have hp_sum : ∑ x : V, p x = 1 := by rw [← Finset.sum_div, hμ_sum, div_self hW_ne]
  have hp_set : ∀ S ∈ D.acyclicSets, ∑ x ∈ S, p x ≤ 1 / W := fun S hS ↦ by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hμ.sum_le_one hS) (by linarith)
  have hp_pt : ∀ x : V, p x ≤ 1 / W := fun x ↦ by
    simpa using hp_set {x} (hD.isLoopless.singleton_mem_acyclicSets x)
  have hp_sq : ∑ x : V, p x ^ 2 ≤ 1 / W := by
    rw [show ∑ x : V, p x ^ 2 = ∑ x : V, p x * p x from Finset.sum_congr rfl fun x _ ↦ sq (p x)]
    exact (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hp_pt x) (hp0 x)).trans_eq
      (by rw [← Finset.sum_mul, hp_sum, one_mul])
  have havg_v : (∑ v : V, p v) * ((1 - 1 / W) / 2) ≤
      ∑ v : V, p v * ∑ w ∈ D.outNeighborFinset v, p w := by
    have hid := tournament_sum_mul_outNeighbor_eq hD p; rw [hp_sum, one_pow] at hid
    rw [hp_sum]; linarith
  obtain ⟨v, -, hv⟩ := exists_weighted_ge_of_sum_le (fun v _ ↦ hp0 v) (by linarith) havg_v
  let A : Finset V := D.outNeighborFinset v; let a : ℝ := ∑ w ∈ A, p w
  have ha_pos : 0 < a := by
    have h1W : 1 / W < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hA_sq : ∑ u ∈ A, p u ^ 2 ≤ a / W := by
    rw [show ∑ u ∈ A, p u ^ 2 = ∑ u ∈ A, p u * p u from Finset.sum_congr rfl fun u _ ↦ sq (p u)]
    exact (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hp_pt u) (hp0 u)).trans_eq
      (by rw [← Finset.sum_mul]; ring)
  have hA_ident : 2 * ∑ u ∈ A, p u * ∑ w ∈ A.filter (fun w ↦ D.Adj w u), p w =
      a ^ 2 - ∑ u ∈ A, p u ^ 2 := by
    have hid := tournament_sum_mul_outNeighbor_eq
      (isTournament_reverse_iff.mpr (hD.induce (A : Set V))) (fun x : A ↦ p x.1)
    have hlhs : ∑ x : A, p x.1 *
          ∑ y ∈ (D.induce (A : Set V)).reverse.outNeighborFinset x, p y.1 =
        ∑ u ∈ A, p u * ∑ w ∈ A.filter (fun w ↦ D.Adj w u), p w := by
      refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_coe.mp x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, Finset.mem_coe.mpr hw⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ ?_
      congr 1; refine Finset.sum_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp y.2,
          by simpa [mem_outNeighborFinset_iff, reverse_adj, induce_adj] using hy⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ let h := Finset.mem_filter.mp hu
          ⟨⟨u, Finset.mem_coe.mpr h.1⟩,
            by simp [mem_outNeighborFinset_iff, reverse_adj, induce_adj, h.2], rfl⟩) fun _ _ ↦ rfl
    have hsumA : ∑ x : (A : Set V), p x.1 = a := Finset.sum_coe_sort A p
    have hsumA2 : ∑ x : (A : Set V), p x.1 ^ 2 = ∑ u ∈ A, p u ^ 2 :=
      Finset.sum_coe_sort A (fun u ↦ p u ^ 2)
    rw [← hlhs, ← hsumA, ← hsumA2]; exact hid
  have havg_u : (∑ u ∈ A, p u) * ((a - 1 / W) / 2) ≤
      ∑ u ∈ A, p u * ∑ w ∈ A.filter (fun w ↦ D.Adj w u), p w := by
    have hsum_a : ∑ u ∈ A, p u = a := rfl
    rw [hsum_a, show a * ((a - 1 / W) / 2) = (a ^ 2 - a / W) / 2 by ring]; linarith
  obtain ⟨u, huA, hu⟩ := exists_weighted_ge_of_sum_le (fun u _ ↦ hp0 u) ha_pos havg_u
  have hvu : D.Adj v u := mem_outNeighborFinset_iff.mp huA
  obtain ⟨c, hc⟩ :=
    IsTournament.IsArcBounded.acyclicColorable_betweenIn_of_isStronglyConnected hD hb hsc hvu
  let B : Finset V := A.filter fun w ↦ D.Adj w u
  have hB_mem : ∀ w ∈ B, w ∈ D.betweenIn v u := fun w hw ↦
    ⟨mem_outNeighborFinset_iff.mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  let S_k : Fin (5 * t) → Finset V := fun i ↦
    B.filter fun w ↦ ∃ hw : w ∈ D.betweenIn v u, c ⟨w, hw⟩ = i
  have hS_k_acyc : ∀ i : Fin (5 * t), S_k i ∈ D.acyclicSets := fun i ↦
    mem_acyclicSets_of_subset_induce_fiber hc fun _ hw ↦ (Finset.mem_filter.mp hw).2
  have hB_le : ∑ w ∈ B, p w ≤ (5 * t : ℝ) / W := calc
    ∑ w ∈ B, p w ≤ ∑ w ∈ B, ∑ i : Fin (5 * t), if w ∈ S_k i then p w else 0 :=
      Finset.sum_le_sum fun w hw ↦ by
        have hwS : w ∈ S_k (c ⟨w, hB_mem w hw⟩) := Finset.mem_filter.mpr ⟨hw, hB_mem w hw, rfl⟩
        exact (by split_ifs; exact le_rfl :
          p w ≤ if w ∈ S_k (c ⟨w, hB_mem w hw⟩) then p w else 0).trans (Finset.single_le_sum
          (f := fun i : Fin (5 * t) ↦ if w ∈ S_k i then p w else 0)
          (fun i _ ↦ by split_ifs; exacts [hp0 w, le_rfl]) (Finset.mem_univ _))
    _ = ∑ i : Fin (5 * t), ∑ w ∈ B, if w ∈ S_k i then p w else 0 := Finset.sum_comm
    _ = ∑ i : Fin (5 * t), ∑ w ∈ S_k i, p w := Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext w; simp [S_k]) fun _ _ ↦ rfl
    _ ≤ ∑ _i : Fin (5 * t), (1 / W) := Finset.sum_le_sum fun i _ ↦ hp_set (S_k i) (hS_k_acyc i)
    _ = (5 * t : ℝ) / W := by simp [div_eq_mul_inv]
  have ha_ge : (1 - 1 / W) / 2 ≤ a := hv
  have hcombined : (1 - 3 / W) / 4 ≤ (5 * t : ℝ) / W :=
    ((((by ring : (1 - 3 / W) / 4 = ((1 - 1 / W) / 2 - 1 / W) / 2).le.trans
      (by linarith [ha_ge] : ((1 - 1 / W) / 2 - 1 / W) / 2 ≤ (a - 1 / W) / 2)).trans hu).trans
      hB_le)
  have hmul := mul_le_mul_of_nonneg_left hcombined (by linarith : 0 ≤ W)
  rw [show W * ((1 - 3 / W) / 4) = (W - 3) / 4 by field_simp [hW_ne],
    mul_div_cancel₀ _ hW_ne] at hmul; linarith

/-- **`25t` bound for `t`-arc-bounded tournaments**: for `1 ≤ t`, every finite `t`-arc-bounded
tournament `D` satisfies `D.fractionalChromaticNumber ≤ 25 * (t : ℝ)`. -/
theorem IsTournament.fractionalChromaticNumber_le_twenty_five_mul_of_isArcBounded {D : Digraph V}
    (hD : D.IsTournament) {t : ℕ} (ht : 1 ≤ t) (hb : D.IsArcBounded t) :
    D.fractionalChromaticNumber ≤ 25 * (t : ℝ) := by
  by_cases hne : Nonempty V
  · refine hD.fractionalChromaticNumber_le_of_forall_scc fun C ↦ ?_
    let _ := Fintype.ofFinite C.carrier; have hC := hD.induce C.carrier
    exact hC.fractionalChromaticNumber_le_twenty_five_mul_of_isArcBounded_of_isStronglyConnected
      ht (hb.induce C.carrier) (isStronglyConnected_induce_scc C)
  · rw [not_nonempty_iff] at hne; rw [fractionalChromaticNumber_of_isEmpty]; positivity

/-! ### 4. Concrete Witnesses and Sharpness -/
/-- The cyclic `3`-tournament `cycTournamentFinThree` has fractional dichromatic number `3 / 2`,
and is not acyclic (showing `< 3 / 2` in
`IsTournament.isAcyclic_of_fractionalChromaticNumber_lt_three_halves` is sharp). -/
theorem fractionalChromaticNumber_cycTournamentFinThree :
    cycTournamentFinThree.fractionalChromaticNumber = 3 / 2 ∧
      ¬ cycTournamentFinThree.IsAcyclic := by
  classical
  have hnot_acyc : ¬ cycTournamentFinThree.IsAcyclic :=
    (isTournament_cycTournamentFinThree.isTrans_iff_isAcyclic).not.mp
      not_isTrans_cycTournamentFinThree
  let p₀ : Finset (Fin 3) := {0, 1}; let p₁ : Finset (Fin 3) := {1, 2}
  let p₂ : Finset (Fin 3) := {2, 0}
  have hp_mem : ∀ S : Finset (Fin 3), S.card = 2 → S ∈ cycTournamentFinThree.acyclicSets :=
    fun S hc ↦ mem_acyclicSets_iff.mpr
      (isTournament_cycTournamentFinThree.isOriented.isAcyclic_induce_of_card_le_two hc.le)
  have hcard_le_two : ∀ S ∈ cycTournamentFinThree.acyclicSets, S.card ≤ 2 := fun S hS ↦ by
    by_contra hgt; have hc3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by have := S.card_le_univ; omega)
    rw [hS_univ, mem_acyclicSets_iff] at hS
    exact hnot_acyc (Digraph.Hom.isAcyclic_of_codomain
      (⟨fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩, fun hxy ↦ induce_adj.mpr hxy⟩ :
        cycTournamentFinThree.Hom
          (cycTournamentFinThree.induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)))) hS)
  have hlb : 3 / 2 ≤ cycTournamentFinThree.fractionalChromaticNumber := by
    let μ : Fin 3 → ℝ := fun _ ↦ 1 / 2
    have hμ : cycTournamentFinThree.IsFractionalFeedbackClique μ :=
      ⟨fun _ ↦ by norm_num, fun S hS ↦ by
        have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le_two S hS
        simp only [μ, Finset.sum_const, nsmul_eq_mul]; linarith⟩
    exact (by norm_num [μ, Fin.sum_univ_three] : ∑ v : Fin 3, μ v = 3 / 2) ▸
      (le_fractionalFeedbackCliqueNumber_of_isFractionalFeedbackClique
        isTournament_cycTournamentFinThree.isLoopless hμ).trans
        (fractionalFeedbackCliqueNumber_le_fractionalChromaticNumber
          isTournament_cycTournamentFinThree.isLoopless)
  have hub : cycTournamentFinThree.fractionalChromaticNumber ≤ 3 / 2 := by
    let z : Finset (Fin 3) → ℝ := fun S ↦ if S = p₀ ∨ S = p₁ ∨ S = p₂ then 1 / 2 else 0
    have hp0 := hp_mem p₀ (by decide); have hp1 := hp_mem p₁ (by decide)
    have hp2 := hp_mem p₂ (by decide)
    have hsub3 : ({p₀, p₁, p₂} : Finset (Finset (Fin 3))) ⊆ cycTournamentFinThree.acyclicSets :=
      fun _ hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ h ▸ hp0)
        (fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ h' ▸ hp1)
          (fun h'' ↦ (Finset.mem_singleton.mp h'') ▸ hp2))
    have hz : cycTournamentFinThree.IsFractionalAcyclicColoring z := by
      refine ⟨fun S _ ↦ by dsimp [z]; split_ifs <;> norm_num, fun v ↦ ?_⟩
      rw [vertexCoverWeight_eq_sum_acyclicSets_ite]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3
        (f := fun S ↦ if v ∈ S then z S else 0) (fun _ _ _ ↦ by dsimp [z]; split_ifs <;> norm_num)
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
      fin_cases v <;> norm_num [z, p₀, p₁, p₂] at hle ⊢ <;> linarith
    have htot : cycTournamentFinThree.totalAcyclicWeight z = 3 / 2 := by
      rw [totalAcyclicWeight_def, ← Finset.sum_subset hsub3]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [z]
      · intro S _ hnot; simp [z, (by simpa [Finset.mem_insert, Finset.mem_singleton] using hnot :
          ¬ (S = p₀ ∨ S = p₁ ∨ S = p₂))]
    exact (fractionalChromaticNumber_le_totalAcyclicWeight hz).trans_eq htot
  exact ⟨le_antisymm hub hlb, hnot_acyc⟩
/-- Sharpness witness on `Fin 1`: `T := ofLinearOrder (Fin 1)` is `0`-out-bounded and
`0`-arc-bounded with `T.fractionalChromaticNumber = 1`, showing `1 ≤ t` cannot be omitted in the
`2t` and `25t` fractional dichromatic bounds. -/
theorem exists_fin_one_fractionalChromaticNumber_t_zero_sharpness :
    ∃ T : Digraph (Fin 1), T.IsTournament ∧ T.IsOutBounded 0 ∧ T.IsArcBounded 0 ∧
      T.fractionalChromaticNumber = 1 ∧ ¬ T.fractionalChromaticNumber ≤ 2 * (0 : ℝ) ∧
      ¬ T.fractionalChromaticNumber ≤ 25 * (0 : ℝ) := by
  let T : Digraph (Fin 1) := ofLinearOrder inferInstance
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have hout0 : T.IsOutBounded 0 := fun v ↦ acyclicColorable_zero_iff.mpr
    ⟨fun ⟨w, hw⟩ ↦ hT.isLoopless.not_adj_self v (Subsingleton.elim v w ▸ hw)⟩
  have hchi : T.fractionalChromaticNumber = 1 :=
    (hT.isTrans_iff_isAcyclic.mp (isTrans_ofLinearOrder _)).fractionalChromaticNumber_eq_one
  exact ⟨T, hT, hout0, hout0.isArcBounded, hchi, by linarith, by linarith⟩
end TournamentBounds
end Digraph
