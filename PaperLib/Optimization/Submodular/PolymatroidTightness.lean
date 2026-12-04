/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Order.Lattice.Submodular
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polymatroid Tight-Set Uncrossing and Monotone Submodular Tightening

Under standard Lean axioms, this module formalizes fundamental structural properties of nonnegative
submodular set functions and singleton-weighted polymatroid constraints
`∑ v ∈ U, x v * f {v} ≤ f U` (`Edmonds 1970`; `Schrijver 2003`, Chapter 44):

1. **Finite-union subadditivity and cover averaging**: for any nonnegative submodular set function
   `f : Finset V → K` (`TauCeti.IsSubmodular f`) and nonempty finite index set `I`,
   `f (I.biUnion A) ≤ ∑ i ∈ I, f (A i)` (valid even without `f ∅ = 0`), yielding a pigeonhole
   maximizer `∃ i ∈ I, f S ≤ I.card • f (A i)` whenever `f` is monotone and `S ⊆ I.biUnion A`.
2. **Tight-set lattice uncrossing**: for any vector `x` satisfying `∑ v ∈ U, x v * f {v} ≤ f U`
   across subsets `U ⊆ S₀`, the family of tight subsets (`∑ v ∈ U, x v * f {v} = f U`) is closed
   under binary union, binary intersection, and nonempty finite unions.
3. **Lower-bounded tight polymatroid vector existence**: for any nonnegative monotone submodular
   `f : Finset V → ℝ`, nonempty `S₀ : Finset V`, and lower bound `0 ≤ δ` with `δ * S₀.card ≤ 1`,
   coordinatewise greedy tightening produces `x : V → ℝ` supported on `S₀` with `δ ≤ x v ≤ 1` on
   `S₀`, `∑ v ∈ U, x v * f {v} ≤ f U` for all `U : Finset V`, and exact tightness
   `∑ v ∈ S₀, x v * f {v} = f S₀` on `S₀`.

## Main definitions

* `PaperLib.Submodular.IsWeightedPolymatroidOn`: singleton-weighted polymatroid inequality
  `∀ U ⊆ S₀, ∑ v ∈ U, x v * f {v} ≤ f U`.
* `PaperLib.Submodular.IsTightSubmodularSet`: tightness predicate `∑ v ∈ U, x v * f {v} = f U`.

## Main results

* `PaperLib.Submodular.isSubmodular_iff_cslib`: equivalence between `TauCeti.IsSubmodular` on
  `Finset V` and `Cslib.Algorithms.Lean.Submodular.IsSubmodular`.
* `PaperLib.Submodular.map_union_le_add_of_nonneg`,
  `PaperLib.Submodular.map_biUnion_le_sum_of_nonempty`,
  `PaperLib.Submodular.exists_mem_card_nsmul_ge_of_subset_biUnion`,
  `PaperLib.Submodular.exists_mem_div_card_le_of_subset_biUnion`: finite-union subadditivity and
  cover maximization.
* `PaperLib.Submodular.isTightSubmodularSet_union_and_inter`,
  `PaperLib.Submodular.isTightSubmodularSet_biUnion`: closure of tight sets under union and
  intersection.
* `PaperLib.Submodular.exists_tight_weightedPolymatroid_vec`: existence of a `[δ, 1]`-bounded
  vector on `S₀` tight at `S₀` and satisfying global singleton-weighted polymatroid inequalities.

## References

* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in *Combinatorial Structures
  and Their Applications* (Calgary, 1969), Gordon and Breach, 1970, 69–87.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Volume B, Springer, 2003,
  Chapter 44, ISBN 978-3-540-44389-6.

## Tags

submodular function, polymatroid, uncrossing, tight sets, subadditivity
-/

public section

namespace PaperLib.Submodular

section Subadditivity

variable {V ι K : Type*}

/-- On `Finset V`, `TauCeti.IsSubmodular` and `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
coincide. -/
theorem isSubmodular_iff_cslib [DecidableEq V] [AddCommMonoid K] [Preorder K]
    {f : Finset V → K} :
    TauCeti.IsSubmodular f ↔ Cslib.Algorithms.Lean.Submodular.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  rfl

/-- Every nonnegative submodular set function is subadditive on binary unions (without requiring
`f ∅ = 0`). -/
theorem map_union_le_add_of_nonneg [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {f : Finset V → K} (hf : TauCeti.IsSubmodular f)
    (hnonneg : ∀ A, 0 ≤ f A) (A B : Finset V) :
    f (A ∪ B) ≤ f A + f B := by
  have hsub : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := hf.apply A B
  exact (le_add_of_nonneg_right (hnonneg (A ∩ B))).trans hsub

/-- Nonempty finite-union subadditivity for nonnegative submodular functions (without requiring
`f ∅ = 0`). -/
theorem map_biUnion_le_sum_of_nonempty [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {f : Finset V → K} (hf : TauCeti.IsSubmodular f)
    (hnonneg : ∀ A, 0 ≤ f A) {I : Finset ι} (hI : I.Nonempty) (A : ι → Finset V) :
    f (I.biUnion A) ≤ ∑ i ∈ I, f (A i) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert hi]
    exact (map_union_le_add_of_nonneg hf hnonneg (A i) (s.biUnion A)).trans
      (add_le_add le_rfl ih)

/-- Adding elements `B` to any set `A` increases a nonnegative submodular function `f` by at most
`∑ v ∈ B, f {v}` (valid even when `B = ∅` and `f ∅ > 0`). -/
theorem map_union_le_add_sum_singletons [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {f : Finset V → K} (hf : TauCeti.IsSubmodular f)
    (hnonneg : ∀ S, 0 ≤ f S) (A B : Finset V) :
    f (A ∪ B) ≤ f A + ∑ v ∈ B, f {v} := by
  induction B using Finset.cons_induction with
  | empty => simp
  | cons v B' hv ih =>
    rw [Finset.cons_eq_insert, Finset.sum_insert hv]
    have hunion : A ∪ insert v B' = (A ∪ B') ∪ {v} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    calc
      f (A ∪ insert v B') = f ((A ∪ B') ∪ {v}) := congrArg f hunion
      _ ≤ f (A ∪ B') + f {v} := map_union_le_add_of_nonneg hf hnonneg (A ∪ B') {v}
      _ ≤ (f A + ∑ x ∈ B', f {x}) + f {v} := add_le_add ih le_rfl
      _ = f A + (f {v} + ∑ x ∈ B', f {x}) := by
        rw [add_assoc, add_comm (∑ x ∈ B', f {x}) (f {v})]

/-- **Submodular Cover Averaging**: if `S` is covered by a nonempty family `(A i)_{i ∈ I}` and `f`
is monotone, nonnegative, and submodular, some member `A i` (`i ∈ I`) satisfies
`f S ≤ I.card • f (A i)`. -/
theorem exists_mem_card_nsmul_ge_of_subset_biUnion [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedAddMonoid K] {f : Finset V → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) (hnonneg : ∀ T, 0 ≤ f T) {I : Finset ι} (hI : I.Nonempty)
    (A : ι → Finset V) {S : Finset V} (hS : S ⊆ I.biUnion A) :
    ∃ i ∈ I, f S ≤ I.card • f (A i) := by
  obtain ⟨i₀, hi₀, hmax⟩ := I.exists_max_image (fun i ↦ f (A i)) hI
  refine ⟨i₀, hi₀, ?_⟩
  calc
    f S ≤ f (I.biUnion A) := hmono hS
    _ ≤ ∑ i ∈ I, f (A i) := map_biUnion_le_sum_of_nonempty hf hnonneg hI A
    _ ≤ ∑ _i ∈ I, f (A i₀) := Finset.sum_le_sum fun i hi ↦ hmax i hi
    _ = I.card • f (A i₀) := Finset.sum_const (f (A i₀))

/-- Real-valued division form of submodular cover averaging: some `i ∈ I` satisfies
`f S / I.card ≤ f (A i)`. -/
theorem exists_mem_div_card_le_of_subset_biUnion [DecidableEq V] {f : Finset V → ℝ}
    (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) (hnonneg : ∀ T, 0 ≤ f T)
    {I : Finset ι} (hI : I.Nonempty) (A : ι → Finset V) {S : Finset V} (hS : S ⊆ I.biUnion A) :
    ∃ i ∈ I, f S / (I.card : ℝ) ≤ f (A i) := by
  obtain ⟨i, hi, hle⟩ :=
    exists_mem_card_nsmul_ge_of_subset_biUnion hf hmono hnonneg hI A hS
  have hpos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  refine ⟨i, hi, (div_le_iff₀ hpos).mpr ?_⟩
  simpa only [nsmul_eq_mul, mul_comm (I.card : ℝ)] using hle

end Subadditivity

section PolymatroidUncrossing

variable {V K : Type*}

/-- Singleton-weighted polymatroid constraint on subsets of `S₀`:
`∑ v ∈ U, x v * f {v} ≤ f U` for all `U ⊆ S₀`. -/
def IsWeightedPolymatroidOn [CommSemiring K] [Preorder K] (f : Finset V → K) (S₀ : Finset V)
    (x : V → K) : Prop :=
  ∀ ⦃U : Finset V⦄, U ⊆ S₀ → ∑ v ∈ U, x v * f {v} ≤ f U

theorem isWeightedPolymatroidOn_iff [CommSemiring K] [Preorder K] {f : Finset V → K}
    {S₀ : Finset V} {x : V → K} :
    IsWeightedPolymatroidOn f S₀ x ↔ ∀ ⦃U : Finset V⦄, U ⊆ S₀ → ∑ v ∈ U, x v * f {v} ≤ f U :=
  Iff.rfl

/-- A subset `U` is tight for `x` with respect to `f` when `∑ v ∈ U, x v * f {v} = f U`. -/
def IsTightSubmodularSet [CommSemiring K] (f : Finset V → K) (x : V → K) (U : Finset V) : Prop :=
  ∑ v ∈ U, x v * f {v} = f U

theorem isTightSubmodularSet_iff [CommSemiring K] {f : Finset V → K} {x : V → K}
    {U : Finset V} :
    IsTightSubmodularSet f x U ↔ ∑ v ∈ U, x v * f {v} = f U := Iff.rfl

/-- **Tight-Set Lattice Uncrossing** (`Edmonds 1970`): if `x` satisfies the singleton-weighted
polymatroid inequalities on `S₀` for a submodular function `f`, and `U₁, U₂ ⊆ S₀` are both tight,
then both `U₁ ∪ U₂` and `U₁ ∩ U₂` are tight. -/
theorem isTightSubmodularSet_union_and_inter [DecidableEq V] [CommRing K] [PartialOrder K]
    [IsOrderedRing K] {f : Finset V → K} (hf : TauCeti.IsSubmodular f) {S₀ : Finset V}
    {x : V → K} (hx : IsWeightedPolymatroidOn f S₀ x) {U₁ U₂ : Finset V}
    (hU₁ : U₁ ⊆ S₀) (hU₂ : U₂ ⊆ S₀)
    (ht₁ : IsTightSubmodularSet f x U₁) (ht₂ : IsTightSubmodularSet f x U₂) :
    IsTightSubmodularSet f x (U₁ ∪ U₂) ∧ IsTightSubmodularSet f x (U₁ ∩ U₂) := by
  have hsum :
      (∑ v ∈ U₁ ∪ U₂, x v * f {v}) + ∑ v ∈ U₁ ∩ U₂, x v * f {v} =
        (∑ v ∈ U₁, x v * f {v}) + ∑ v ∈ U₂, x v * f {v} :=
    Finset.sum_union_inter
  have hle_u : ∑ v ∈ U₁ ∪ U₂, x v * f {v} ≤ f (U₁ ∪ U₂) :=
    hx (Finset.union_subset hU₁ hU₂)
  have hle_i : ∑ v ∈ U₁ ∩ U₂, x v * f {v} ≤ f (U₁ ∩ U₂) :=
    hx (Finset.inter_subset_left.trans hU₁)
  have hsub : f (U₁ ∪ U₂) + f (U₁ ∩ U₂) ≤ f U₁ + f U₂ := hf.apply U₁ U₂
  rw [← ht₁, ← ht₂, ← hsum] at hsub
  have hd_u : 0 ≤ f (U₁ ∪ U₂) - ∑ v ∈ U₁ ∪ U₂, x v * f {v} := sub_nonneg.mpr hle_u
  have hd_i : 0 ≤ f (U₁ ∩ U₂) - ∑ v ∈ U₁ ∩ U₂, x v * f {v} := sub_nonneg.mpr hle_i
  have hd_sum :
      (f (U₁ ∪ U₂) - ∑ v ∈ U₁ ∪ U₂, x v * f {v}) +
        (f (U₁ ∩ U₂) - ∑ v ∈ U₁ ∩ U₂, x v * f {v}) ≤ 0 := by
    have hrew :
        (f (U₁ ∪ U₂) - ∑ v ∈ U₁ ∪ U₂, x v * f {v}) +
          (f (U₁ ∩ U₂) - ∑ v ∈ U₁ ∩ U₂, x v * f {v}) =
        (f (U₁ ∪ U₂) + f (U₁ ∩ U₂)) -
          ((∑ v ∈ U₁ ∪ U₂, x v * f {v}) + ∑ v ∈ U₁ ∩ U₂, x v * f {v}) := by ring
    rw [hrew]
    exact sub_nonpos.mpr hsub
  have hzero_u : f (U₁ ∪ U₂) - ∑ v ∈ U₁ ∪ U₂, x v * f {v} = 0 :=
    le_antisymm ((le_add_of_nonneg_right hd_i).trans hd_sum) hd_u
  have hzero_i : f (U₁ ∩ U₂) - ∑ v ∈ U₁ ∩ U₂, x v * f {v} = 0 :=
    le_antisymm ((le_add_of_nonneg_left hd_u).trans hd_sum) hd_i
  exact ⟨(sub_eq_zero.mp hzero_u).symm, (sub_eq_zero.mp hzero_i).symm⟩

/-- Nonempty finite unions of tight subsets of `S₀` remain tight. -/
theorem isTightSubmodularSet_biUnion {ι : Type*} [DecidableEq V] [CommRing K] [PartialOrder K]
    [IsOrderedRing K] {f : Finset V → K} (hf : TauCeti.IsSubmodular f) {S₀ : Finset V}
    {x : V → K} (hx : IsWeightedPolymatroidOn f S₀ x) {I : Finset ι} (hI : I.Nonempty)
    {U : ι → Finset V} (hU : ∀ i ∈ I, U i ⊆ S₀)
    (ht : ∀ i ∈ I, IsTightSubmodularSet f x (U i)) :
    IsTightSubmodularSet f x (I.biUnion U) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using ht i (Finset.mem_singleton_self i)
  | cons i s hi _ ih =>
    rw [Finset.cons_eq_insert] at hU ht ⊢
    rw [Finset.biUnion_insert]
    have hi_mem : i ∈ insert i s := Finset.mem_insert_self i s
    have hs_sub : ∀ j ∈ s, U j ⊆ S₀ := fun j hj ↦ hU j (Finset.mem_insert_of_mem hj)
    have hs_tight : ∀ j ∈ s, IsTightSubmodularSet f x (U j) :=
      fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    exact (isTightSubmodularSet_union_and_inter hf hx (hU i hi_mem)
      (Finset.biUnion_subset.mpr hs_sub) (ht i hi_mem) (ih hs_sub hs_tight)).1

end PolymatroidUncrossing

section TighteningExistence

variable {V : Type*}

private lemma step_tighten_single {f : Finset V → ℝ}
    (hnonneg : ∀ A, 0 ≤ f A) {S₀ : Finset V} {x : V → ℝ}
    (hx_poly : IsWeightedPolymatroidOn f S₀ x)
    (hx_le : ∀ u ∈ S₀, x u ≤ 1) {v : V} (hv : v ∈ S₀) :
    ∃ x' : V → ℝ,
      (∀ u, u ≠ v → x' u = x u) ∧
      x v ≤ x' v ∧
      x' v ≤ 1 ∧
      IsWeightedPolymatroidOn f S₀ x' ∧
      (x' v = 1 ∨ ∃ U ⊆ S₀, v ∈ U ∧ IsTightSubmodularSet f x' U) := by
  classical
  by_cases hfv : f {v} ≤ 0
  · have hfv0 : f {v} = 0 := le_antisymm hfv (hnonneg {v})
    let x' : V → ℝ := Function.update x v 1
    refine ⟨x', fun u hu ↦ Function.update_of_ne hu 1 x, by simpa [x'] using hx_le v hv,
      by simp [x'], ?_, Or.inl (by simp [x'])⟩
    intro U hU
    have hsum_eq : ∑ u ∈ U, x' u * f {u} = ∑ u ∈ U, x u * f {u} := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases huv : u = v
      · subst huv
        simp [hfv0]
      · simp [x', Function.update_of_ne huv]
    rw [hsum_eq]
    exact hx_poly hU
  · push Not at hfv
    let 𝒰 : Finset (Finset V) := S₀.powerset.filter fun U ↦ v ∈ U
    have hv_mem : ({v} : Finset V) ∈ 𝒰 := by
      simp [𝒰, Finset.singleton_subset_iff, hv]
    have h𝒰 : 𝒰.Nonempty := ⟨{v}, hv_mem⟩
    let slack : Finset V → ℝ := fun U ↦ (f U - ∑ u ∈ U, x u * f {u}) / f {v}
    obtain ⟨U₀, hU₀, hmin⟩ := 𝒰.exists_min_image slack h𝒰
    let Δ : ℝ := min (1 - x v) (slack U₀)
    have hU₀_sub : U₀ ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₀).1
    have hslack_nonneg : 0 ≤ slack U₀ :=
      div_nonneg (sub_nonneg.mpr (hx_poly hU₀_sub)) hfv.le
    have hΔ_nonneg : 0 ≤ Δ := le_min (sub_nonneg.mpr (hx_le v hv)) hslack_nonneg
    let x' : V → ℝ := Function.update x v (x v + Δ)
    have hx'v : x' v = x v + Δ := Function.update_self v (x v + Δ) x
    have hsum_upd : ∀ U : Finset V, v ∈ U →
        ∑ u ∈ U, x' u * f {u} = (∑ u ∈ U, x u * f {u}) + Δ * f {v} := by
      intro U hvU
      rw [← Finset.add_sum_erase _ _ hvU, ← Finset.add_sum_erase _ _ hvU, hx'v]
      have herase : ∑ u ∈ U.erase v, x' u * f {u} = ∑ u ∈ U.erase v, x u * f {u} :=
        Finset.sum_congr rfl fun u hu ↦ by
          dsimp only [x']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      rw [herase]
      ring
    refine ⟨x', fun u hu ↦ Function.update_of_ne hu _ x, by linarith [hx'v, hΔ_nonneg],
      by linarith [hx'v, min_le_left (1 - x v) (slack U₀)], ?_, ?_⟩
    · intro U hU
      by_cases hvU : v ∈ U
      · have hU_mem : U ∈ 𝒰 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU, hvU⟩
        have hΔ_le : Δ ≤ slack U := (min_le_right _ _).trans (hmin U hU_mem)
        have hmul : Δ * f {v} ≤ f U - ∑ u ∈ U, x u * f {u} :=
          (le_div_iff₀ hfv).mp hΔ_le
        rw [hsum_upd U hvU]
        linarith
      · have hno : ∑ u ∈ U, x' u * f {u} = ∑ u ∈ U, x u * f {u} :=
          Finset.sum_congr rfl fun u hu ↦ by
            have huv : u ≠ v := by
              rintro rfl
              exact hvU hu
            dsimp only [x']
            rw [Function.update_of_ne huv]
        rw [hno]
        exact hx_poly hU
    · rcases min_cases (1 - x v) (slack U₀) with ⟨hΔ_eq, _⟩ | ⟨hΔ_eq, _⟩
      · left
        linarith [hx'v, hΔ_eq]
      · right
        have hvU₀ : v ∈ U₀ := (Finset.mem_filter.mp hU₀).2
        refine ⟨U₀, hU₀_sub, hvU₀, ?_⟩
        rw [IsTightSubmodularSet, hsum_upd U₀ hvU₀]
        dsimp only [Δ]
        rw [hΔ_eq]
        dsimp only [slack]
        rw [div_mul_cancel₀ _ hfv.ne']
        ring

private lemma greedy_tighten_subset {f : Finset V → ℝ}
    (hnonneg : ∀ A, 0 ≤ f A) {S₀ : Finset V} {x₀ : V → ℝ}
    (hx₀_poly : IsWeightedPolymatroidOn f S₀ x₀)
    (hx₀_le : ∀ u ∈ S₀, x₀ u ≤ 1) :
    ∀ W : Finset V, W ⊆ S₀ →
      ∃ x : V → ℝ,
        (∀ u ∉ W, x u = x₀ u) ∧
        (∀ u, x₀ u ≤ x u) ∧
        (∀ u ∈ S₀, x u ≤ 1) ∧
        IsWeightedPolymatroidOn f S₀ x ∧
        ∀ v ∈ W, x v = 1 ∨ ∃ U ⊆ S₀, v ∈ U ∧ IsTightSubmodularSet f x U := by
  classical
  intro W
  induction W using Finset.cons_induction with
  | empty =>
    intro _
    exact ⟨x₀, fun _ _ ↦ rfl, fun _ ↦ le_rfl, hx₀_le, hx₀_poly, by simp⟩
  | cons w W' hw ih =>
    intro hW
    rw [Finset.cons_eq_insert] at hW ⊢
    have hwS₀ : w ∈ S₀ := hW (Finset.mem_insert_self w W')
    have hW'S₀ : W' ⊆ S₀ := (Finset.subset_insert w W').trans hW
    obtain ⟨x₁, hx₁_out, hx₁_ge, hx₁_le, hx₁_poly, hx₁_sat⟩ := ih hW'S₀
    obtain ⟨x₂, hx₂_out, hx₂_ge_w, hx₂_le_w, hx₂_poly, hx₂_w⟩ :=
      step_tighten_single hnonneg hx₁_poly hx₁_le hwS₀
    have hx₂_ge_x₁ : ∀ u, x₁ u ≤ x₂ u := fun u ↦ by
      by_cases hu : u = w
      · exact hu ▸ hx₂_ge_w
      · rw [hx₂_out u hu]
    refine ⟨x₂, ?_, fun u ↦ (hx₁_ge u).trans (hx₂_ge_x₁ u), ?_, hx₂_poly, ?_⟩
    · intro u hu
      have huw : u ≠ w := fun h ↦ hu (h ▸ Finset.mem_insert_self w W')
      have huW' : u ∉ W' := fun h ↦ hu (Finset.mem_insert_of_mem h)
      rw [hx₂_out u huw, hx₁_out u huW']
    · intro u hu
      by_cases huw : u = w
      · exact huw ▸ hx₂_le_w
      · rw [hx₂_out u huw]
        exact hx₁_le u hu
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvW'
      · exact hx₂_w
      · have hv_ne : v ≠ w := fun h ↦ hw (h ▸ hvW')
        rcases hx₁_sat v hvW' with hv1 | ⟨U, hUS₀, hvU, htU⟩
        · left
          rw [hx₂_out v hv_ne, hv1]
        · right
          refine ⟨U, hUS₀, hvU, ?_⟩
          have hge : ∑ u ∈ U, x₁ u * f {u} ≤ ∑ u ∈ U, x₂ u * f {u} :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hx₂_ge_x₁ u) (hnonneg {u})
          exact le_antisymm (hx₂_poly hUS₀) (htU.symm.le.trans hge)

/-- **Polymatroid Tight Vector Existence**: given a nonnegative, monotone, submodular function
`f : Finset V → ℝ`, a nonempty finite set `S₀ : Finset V`, and a lower bound `0 ≤ δ` with
`δ * S₀.card ≤ 1`, there exists `x : V → ℝ` supported on `S₀` with `δ ≤ x v ≤ 1` for all `v ∈ S₀`,
`∑ v ∈ U, x v * f {v} ≤ f U` for all `U : Finset V`, and `∑ v ∈ S₀, x v * f {v} = f S₀`. -/
theorem exists_tight_weightedPolymatroid_vec [DecidableEq V] {f : Finset V → ℝ}
    (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) (hnonneg : ∀ A, 0 ≤ f A)
    {S₀ : Finset V} (hS₀ : S₀.Nonempty) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ * (S₀.card : ℝ) ≤ 1) :
    ∃ x : V → ℝ,
      (∀ v ∉ S₀, x v = 0) ∧
      (∀ v ∈ S₀, δ ≤ x v ∧ x v ≤ 1) ∧
      (∀ U : Finset V, ∑ v ∈ U, x v * f {v} ≤ f U) ∧
      ∑ v ∈ S₀, x v * f {v} = f S₀ := by
  let x₀ : V → ℝ := fun v ↦ if v ∈ S₀ then δ else 0
  have hδ_le1 : δ ≤ 1 := by
    have hc1 : (1 : ℝ) ≤ S₀.card := by exact_mod_cast hS₀.card_pos
    nlinarith
  have hx₀_poly : IsWeightedPolymatroidOn f S₀ x₀ := by
    intro U hU
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp [hnonneg ∅]
    · have hUcard : (U.card : ℝ) ≤ S₀.card := by exact_mod_cast Finset.card_le_card hU
      have hδU : δ * (U.card : ℝ) ≤ 1 := by nlinarith
      calc
        ∑ v ∈ U, x₀ v * f {v} = ∑ v ∈ U, δ * f {v} :=
          Finset.sum_congr rfl fun v hv ↦ by simp [x₀, hU hv]
        _ ≤ ∑ _v ∈ U, δ * f U := Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (hmono (Finset.singleton_subset_iff.mpr hv)) hδ0
        _ = (δ * (U.card : ℝ)) * f U := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ 1 * f U := mul_le_mul_of_nonneg_right hδU (hnonneg U)
        _ = f U := one_mul (f U)
  have hx₀_le : ∀ u ∈ S₀, x₀ u ≤ 1 := fun u hu ↦ by simpa [x₀, hu] using hδ_le1
  obtain ⟨x, hx_out, hx_ge, hx_le, hx_poly, hx_sat⟩ :=
    greedy_tighten_subset hnonneg hx₀_poly hx₀_le S₀ Finset.Subset.rfl
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hx_out v hv]
    simp [x₀, hv]
  · intro v hv
    exact ⟨by simpa [x₀, hv] using hx_ge v, hx_le v hv⟩
  · intro U
    have hzero : ∑ v ∈ U, x v * f {v} = ∑ v ∈ U ∩ S₀, x v * f {v} := by
      have hpart : (U ∩ S₀) ∪ (U \ S₀) = U := by
        ext a
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (U ∩ S₀) (U \ S₀) :=
        Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
      conv_lhs => rw [← hpart]
      rw [Finset.sum_union hdisj]
      have hdiff0 : ∑ v ∈ U \ S₀, x v * f {v} = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hvnot : v ∉ S₀ := (Finset.mem_sdiff.mp hv).2
          rw [hx_out v hvnot]
          simp [x₀, hvnot]
      linarith
    rw [hzero]
    exact (hx_poly Finset.inter_subset_right).trans (hmono Finset.inter_subset_left)
  · let 𝒯 : Finset (Finset V) :=
      S₀.powerset.filter fun U ↦ ∑ u ∈ U, x u * f {u} = f U
    rcases 𝒯.eq_empty_or_nonempty with h𝒯_empty | h𝒯_ne
    · have hall1 : ∀ v ∈ S₀, x v = 1 := by
        intro v hv
        rcases hx_sat v hv with hv1 | ⟨U, hUS₀, _, htU⟩
        · exact hv1
        · exfalso
          have hmem : U ∈ 𝒯 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS₀, htU⟩
          rw [h𝒯_empty] at hmem
          exact Finset.notMem_empty U hmem
      have hsum1 : ∑ v ∈ S₀, x v * f {v} = ∑ v ∈ S₀, f {v} :=
        Finset.sum_congr rfl fun v hv ↦ by simp [hall1 v hv]
      have hge : f S₀ ≤ ∑ v ∈ S₀, f {v} := by
        have hbi : S₀.biUnion (fun v ↦ ({v} : Finset V)) = S₀ := by
          ext v
          simp
        simpa [hbi] using map_biUnion_le_sum_of_nonempty hf hnonneg hS₀ (fun v ↦ ({v} : Finset V))
      exact le_antisymm (hx_poly Finset.Subset.rfl) (hsum1 ▸ hge)
    · let S₁ : Finset V := 𝒯.biUnion id
      have hS₁_sub : S₁ ⊆ S₀ :=
        Finset.biUnion_subset.mpr fun U hU ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hS₁_tight : IsTightSubmodularSet f x S₁ :=
        isTightSubmodularSet_biUnion hf hx_poly h𝒯_ne
          (fun U hU ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
          (fun U hU ↦ (Finset.mem_filter.mp hU).2)
      let S₂ : Finset V := S₀ \ S₁
      have hall_S₂ : ∀ v ∈ S₂, x v = 1 := by
        intro v hv
        obtain ⟨hvS₀, hvnotS₁⟩ := Finset.mem_sdiff.mp hv
        rcases hx_sat v hvS₀ with hv1 | ⟨U, hUS₀, hvU, htU⟩
        · exact hv1
        · exfalso
          have hU𝒯 : U ∈ 𝒯 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS₀, htU⟩
          exact hvnotS₁ (Finset.mem_biUnion.mpr ⟨U, hU𝒯, hvU⟩)
      have hpart : S₁ ∪ S₂ = S₀ := Finset.union_sdiff_of_subset hS₁_sub
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
      have hsum_split :
          ∑ v ∈ S₀, x v * f {v} = f S₁ + ∑ v ∈ S₂, f {v} := by
        rw [← hpart, Finset.sum_union hdisj, hS₁_tight]
        congr 1
        exact Finset.sum_congr rfl fun v hv ↦ by simp [hall_S₂ v hv]
      have hge : f S₀ ≤ ∑ v ∈ S₀, x v * f {v} := by
        rw [hsum_split, ← hpart]
        exact map_union_le_add_sum_singletons hf hnonneg S₁ S₂
      exact le_antisymm (hx_poly Finset.Subset.rfl) hge

/-- Non-degenerate sanity check on a strictly submodular truncated-cardinality function over
`Fin 3`: `f S = min S.card 2` has `f {0} + f {1} + f {2} = 3 > 2 = f univ` and admits a
`[1/3, 1]`-bounded tight vector. -/
private theorem truncated_card_tight_nonempty :
    let f : Finset (Fin 3) → ℝ := fun S ↦ min (S.card : ℝ) 2
    ∃ x : Fin 3 → ℝ,
      (∀ v, (1 : ℝ) / 3 ≤ x v ∧ x v ≤ 1) ∧
      (∀ U : Finset (Fin 3), ∑ v ∈ U, x v * f {v} ≤ f U) ∧
      ∑ v : Fin 3, x v * f {v} = 2 := by
  let f : Finset (Fin 3) → ℝ := fun S ↦ min (S.card : ℝ) 2
  have hf_cs : Cslib.Algorithms.Lean.Submodular.IsSubmodular f := by
    have hcard : Cslib.Algorithms.Lean.Submodular.IsSubmodular
        (fun S : Finset (Fin 3) ↦ (S.card : ℝ)) := by
      intro A B
      dsimp only
      exact_mod_cast (Finset.card_union_add_card_inter A B).le
    have hmono_card : Monotone (fun S : Finset (Fin 3) ↦ (S.card : ℝ)) := by
      intro A B hAB
      dsimp only
      exact_mod_cast Finset.card_le_card hAB
    exact hcard.min_const hmono_card 2
  have hf : TauCeti.IsSubmodular f := isSubmodular_iff_cslib.mpr hf_cs
  have hmono : Monotone f :=
    fun _ _ hAB ↦ min_le_min_right 2 (by exact_mod_cast Finset.card_le_card hAB)
  have hnonneg : ∀ A, 0 ≤ f A := fun A ↦ le_min (Nat.cast_nonneg _) (by norm_num)
  obtain ⟨x, _, hx_bd, hx_poly, hx_tight⟩ :=
    exists_tight_weightedPolymatroid_vec hf hmono hnonneg
      (S₀ := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty (δ := (1 : ℝ) / 3)
      (by norm_num) (by norm_num)
  have hfuniv : f Finset.univ = 2 := by
    simp only [f, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hfuniv] at hx_tight
  exact ⟨x, fun v ↦ hx_bd v (Finset.mem_univ v), hx_poly, hx_tight⟩

end TighteningExistence

end PaperLib.Submodular
