/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.MeasureTheory.Group.GeometryOfNumbers.SuccessiveMinima

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Unit-width norm shells and lattice-point counts

For a real normed space `E` and `r : ℝ`, the *unit-width norm shell* of inner radius `r` is the
annular set `ZLattice.normShell E r = {x : E | ‖x‖ ∈ Set.Ico r (r + 1)}`, i.e. the difference
`Metric.ball 0 (r + 1) \ Metric.ball 0 r`. As `m` ranges over `ℕ`, the shells
`ZLattice.normShell E m` partition `E`.

This file develops the topological, convex-geometric, measure-theoretic, and lattice-point
counting properties of unit-width norm shells:

* Every shell is bounded and Borel measurable, has compact closure in a proper space, and meets
  every translate `ξ +ᵥ Γ` of a discrete `ℤ`-submodule `Γ` in a finite set.
* Every affine line `t ↦ x + t • y` intersects `ZLattice.normShell E r` in a union of at most two
  convex subsets (intervals/segments).
* For an additive Haar measure `μ` on a finite-dimensional real normed space `E` of positive
  dimension `n`, `μ.real (ZLattice.normShell E r) = ((r + 1) ^ n - r ^ n) * μ.real (ball 0 1)`;
  on `Fin N → ℝ` with Lebesgue measure this is `(2 * (r + 1)) ^ N - (2 * r) ^ N`, whose
  difference from `2 ^ N * N * r ^ (N - 1)` is `O(r ^ (N - 2))` for `N ≥ 2`.
* Given a bounded fundamental domain `V ⊆ closedBall 0 R` of a full `ℤ`-lattice `Γ`, packing and
  covering translates of `V` yield coset-uniform upper and lower bounds for ball counts, explicit
  error bounds `|#(normShell E r ∩ (ξ +ᵥ Γ)) - μ.real (normShell E r) / covolume Γ μ|` and
  `#(normShell E r ∩ (ξ +ᵥ Γ)) = O(r ^ (n - 1))`, and explicit versions with `R` expressed via
  the successive minima of `Γ` (including Euclidean successive minima on `Fin N → ℝ`).

## Main declarations

* `ZLattice.normShell`: the unit-width norm shell `{x : E | ‖x‖ ∈ Set.Ico r (r + 1)}`.
* `ZLattice.normShell_def`, `ZLattice.mem_normShell`, `ZLattice.normShell_eq_sdiff`:
  characterizations of `ZLattice.normShell`.
* `ZLattice.isBounded_normShell`, `ZLattice.isCompact_closure_normShell`,
  `ZLattice.measurableSet_normShell`: boundedness, precompactness, and measurability.
* `ZLattice.finite_inter_normShell`, `ZLattice.finite_normShell_inter_vadd`: finiteness of
  discrete lattice points and coset points in a norm shell.
* `ZLattice.pairwiseDisjoint_normShell_nat`, `ZLattice.iUnion_normShell_nat`: partition of `E`
  into unit-width norm shells indexed by `ℕ`.
* `ZLattice.exists_convex_union_line_preimage_normShell`,
  `ZLattice.exists_convex_union_line_inter_normShell`: every line meets a norm shell in at most
  two convex pieces.
* `ZLattice.measureReal_ball_zero_eq`, `ZLattice.measureReal_normShell_eq`,
  `ZLattice.volume_real_ball_pi`, `ZLattice.volume_real_normShell_pi`,
  `ZLattice.isBigO_volume_real_normShell_pi_sub`: Haar and Lebesgue volumes of balls and shells.
* `ZLattice.ncard_ball_inter_vadd_mul_covolume_le`,
  `ZLattice.measureReal_ball_le_ncard_ball_inter_vadd_mul_covolume`,
  `ZLattice.abs_ncard_normShell_inter_vadd_sub_le`,
  `ZLattice.ncard_normShell_inter_vadd_le`: fundamental-domain lattice-point bounds.
* `ZLattice.exists_abs_ncard_normShell_inter_vadd_sub_le`,
  `ZLattice.exists_ncard_normShell_inter_vadd_le`,
  `ZLattice.exists_ncard_normShell_inter_vadd_le_of_nonneg`,
  `ZLattice.isBigO_ncard_inter_normShell`,
  `ZLattice.isBigO_ncard_inter_normShell_sub_div_covolume`: coset-uniform existence and `O(r^{n-1})`
  bounds.
* `ZLattice.abs_ncard_normShell_inter_vadd_sub_le_successiveMin`,
  `ZLattice.ncard_normShell_inter_vadd_le_successiveMin`,
  `ZLattice.abs_ncard_normShell_pi_inter_vadd_sub_le_euclideanSuccessiveMin`,
  `ZLattice.ncard_normShell_pi_inter_vadd_le_euclideanSuccessiveMin`: explicit bounds in terms of
  successive minima.
-/

public section

open Asymptotics Bornology Filter Function MeasureTheory Metric Module Set
open scoped ENNReal Pointwise Topology

namespace ZLattice

/-! ### Unit-width norm shells and basic topological and measure API -/

/-- The unit-width norm shell of inner radius `r` in a seminormed additive commutative group `E`:
the set of points `x : E` with `r ≤ ‖x‖ < r + 1`. -/
def normShell (E : Type*) [SeminormedAddCommGroup E] (r : ℝ) : Set E :=
  {x : E | ‖x‖ ∈ Set.Ico r (r + 1)}

/-- Definitional unfolding of `ZLattice.normShell`. -/
theorem normShell_def (E : Type*) [SeminormedAddCommGroup E] (r : ℝ) :
    normShell E r = {x : E | ‖x‖ ∈ Set.Ico r (r + 1)} :=
  (rfl)

/-- Membership characterization for `ZLattice.normShell`. -/
@[simp, grind =]
theorem mem_normShell {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} {x : E} :
    x ∈ normShell E r ↔ r ≤ ‖x‖ ∧ ‖x‖ < r + 1 :=
  (Iff.rfl)

/-- A unit-width norm shell is the difference of two open balls centered at the origin. -/
theorem normShell_eq_sdiff (E : Type*) [SeminormedAddCommGroup E] (r : ℝ) :
    normShell E r = Metric.ball (0 : E) (r + 1) \ Metric.ball (0 : E) r := by
  ext x
  simp only [mem_normShell, Set.mem_sdiff, mem_ball_zero_iff, not_lt, and_comm]

/-- Every unit-width norm shell is bounded. -/
theorem isBounded_normShell {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    Bornology.IsBounded (normShell E r) := by
  rw [normShell_eq_sdiff]
  exact Metric.isBounded_ball.subset Set.sdiff_subset

/-- In a proper space, the closure of every unit-width norm shell is compact. -/
theorem isCompact_closure_normShell {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    (r : ℝ) : IsCompact (closure (normShell E r)) :=
  (isBounded_normShell r).isCompact_closure

/-- Every unit-width norm shell is Borel measurable. -/
theorem measurableSet_normShell {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (r : ℝ) : MeasurableSet (normShell E r) := by
  rw [normShell_eq_sdiff]
  exact measurableSet_ball.diff measurableSet_ball

/-- A discrete `ℤ`-submodule of a proper normed additive group meets any unit-width norm shell in
a finite set. -/
theorem finite_inter_normShell {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] (r : ℝ) :
    ((Γ : Set E) ∩ normShell E r).Finite := by
  rw [Set.inter_comm]
  exact Γ.toAddSubgroup.finite_inter (isBounded_normShell r)

/-- Any translate `ξ +ᵥ Γ` of a discrete `ℤ`-submodule of a proper normed additive group meets a
unit-width norm shell in a finite set. -/
theorem finite_normShell_inter_vadd {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] (ξ : E) (r : ℝ) :
    (normShell E r ∩ (ξ +ᵥ (Γ : Set E))).Finite := by
  have hfin : (Metric.closedBall (0 : E) (r + 1 + ‖ξ‖) ∩ (Γ : Set E)).Finite :=
    Γ.toAddSubgroup.finite_inter Metric.isBounded_closedBall
  refine Set.Finite.of_finite_image (f := fun x : E ↦ x - ξ) (hfin.subset ?_)
    (sub_left_injective (b := ξ)).injOn
  rintro _ ⟨x, ⟨hxShell, hxVadd⟩, rfl⟩
  rw [mem_vadd_set] at hxVadd
  obtain ⟨g, hgΓ, rfl⟩ := hxVadd
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by linarith [(mem_normShell.1 hxShell).2])
  · simpa [vadd_eq_add] using hgΓ

/-- Unit-width norm shells indexed by natural numbers are pairwise disjoint. -/
theorem pairwiseDisjoint_normShell_nat (E : Type*) [SeminormedAddCommGroup E] :
    Pairwise (Disjoint on fun m : ℕ ↦ normShell E (m : ℝ)) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun x hxm hxn ↦ ?_
  rw [mem_normShell] at hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-- The unit-width norm shells indexed by natural numbers cover the entire space. -/
theorem iUnion_normShell_nat (E : Type*) [SeminormedAddCommGroup E] :
    ⋃ m : ℕ, normShell E (m : ℝ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_normShell, Set.mem_univ, iff_true]
  exact ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one ‖x‖⟩

/-! ### Line-section convexity -/

/-- The set difference of two convex subsets of `ℝ` is a union of at most two convex subsets. -/
private theorem exists_convex_union_sdiff_real {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B) :
    ∃ I₁ I₂ : Set ℝ, Convex ℝ I₁ ∧ Convex ℝ I₂ ∧ A \ B = I₁ ∪ I₂ := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · exact ⟨A, ∅, hA, convex_empty, by simp⟩
  · refine ⟨(A \ B) ∩ Set.Iio b₀, (A \ B) ∩ Set.Ioi b₀, ?_, ?_, ?_⟩
    · refine Set.OrdConnected.convex ⟨fun s hs u hu t ht ↦ ?_⟩
      refine ⟨⟨hA.ordConnected.out hs.1.1 hu.1.1 ht, fun htB ↦ hu.1.2 ?_⟩,
        lt_of_le_of_lt ht.2 hu.2⟩
      exact hB.ordConnected.out htB hb₀ ⟨ht.2, hu.2.le⟩
    · refine Set.OrdConnected.convex ⟨fun s hs u hu t ht ↦ ?_⟩
      refine ⟨⟨hA.ordConnected.out hs.1.1 hu.1.1 ht, fun htB ↦ hs.1.2 ?_⟩,
        lt_of_lt_of_le hs.2 ht.1⟩
      exact hB.ordConnected.out hb₀ htB ⟨hs.2.le, ht.1⟩
    · ext t
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · rintro ⟨htA, htB⟩
        rcases lt_or_gt_of_ne (fun (h : t = b₀) ↦ htB (h ▸ hb₀)) with hlt | hgt
        · exact Or.inl ⟨⟨htA, htB⟩, hlt⟩
        · exact Or.inr ⟨⟨htA, htB⟩, hgt⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h

/-- Sublevel sets of the norm along an affine line are convex subsets of `ℝ`. -/
private theorem convex_setOf_norm_add_smul_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (c : ℝ) :
    Convex ℝ {t : ℝ | ‖x + t • y‖ < c} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht₁ ht₂ ⊢
  have heq : x + (a * t₁ + b * t₂) • y = a • (x + t₁ • y) + b • (x + t₂ • y) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab, one_smul,
      ← add_smul]
  rw [heq]
  calc ‖a • (x + t₁ • y) + b • (x + t₂ • y)‖
      ≤ ‖a • (x + t₁ • y)‖ + ‖b • (x + t₂ • y)‖ := norm_add_le _ _
    _ = a * ‖x + t₁ • y‖ + b * ‖x + t₂ • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * c + b * c := by
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using ht₂
        · rcases hb.eq_or_lt with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1
            simpa using ht₁
          · exact add_lt_add (mul_lt_mul_of_pos_left ht₁ ha') (mul_lt_mul_of_pos_left ht₂ hb')
    _ = c := by rw [← add_mul, hab, one_mul]

/-- The preimage of a unit-width norm shell along any affine line `t ↦ x + t • y` is a union of
at most two convex subsets of `ℝ`. -/
theorem exists_convex_union_line_preimage_normShell {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (r : ℝ) :
    ∃ I₁ I₂ : Set ℝ, Convex ℝ I₁ ∧ Convex ℝ I₂ ∧
      {t : ℝ | x + t • y ∈ normShell E r} = I₁ ∪ I₂ := by
  have hEq : {t : ℝ | x + t • y ∈ normShell E r} =
      {t : ℝ | ‖x + t • y‖ < r + 1} \ {t : ℝ | ‖x + t • y‖ < r} := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_normShell, Set.mem_sdiff, not_lt, and_comm]
  rw [hEq]
  exact exists_convex_union_sdiff_real
    (convex_setOf_norm_add_smul_lt x y (r + 1)) (convex_setOf_norm_add_smul_lt x y r)

/-- The image of a convex subset of `ℝ` under an affine line map `t ↦ x + t • y` is convex. -/
private theorem convex_image_add_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ ((fun t : ℝ ↦ x + t • y) '' I) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, hI ht₁ ht₂ ha hb hab, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab, one_smul,
    ← add_smul]

/-- The intersection of any affine line with a unit-width norm shell is a union of at most two
convex subsets. -/
theorem exists_convex_union_line_inter_normShell {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (r : ℝ) :
    ∃ S₁ S₂ : Set E, Convex ℝ S₁ ∧ Convex ℝ S₂ ∧
      (Set.range (fun t : ℝ ↦ x + t • y)) ∩ normShell E r = S₁ ∪ S₂ := by
  obtain ⟨I₁, I₂, hI₁, hI₂, hEq⟩ := exists_convex_union_line_preimage_normShell x y r
  refine ⟨(fun t : ℝ ↦ x + t • y) '' I₁, (fun t : ℝ ↦ x + t • y) '' I₂,
    convex_image_add_smul x y hI₁, convex_image_add_smul x y hI₂, ?_⟩
  rw [← Set.image_union, ← hEq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, rfl⟩, hz⟩
    exact ⟨t, hz, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, ht⟩

/-! ### Haar measure of balls and shells, and Lebesgue volume on `Fin N → ℝ` -/

/-- The real Haar measure of an open ball of radius `s ≥ 0` in a finite-dimensional real normed
space of positive dimension scales as `s ^ finrank ℝ E`. -/
theorem measureReal_ball_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) {s : ℝ} (hs : 0 ≤ s) :
    μ.real (Metric.ball (0 : E) s) = s ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  rw [measureReal_def, Measure.addHaar_ball μ (0 : E) hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs _), measureReal_def]

/-- The real Haar measure of a unit-width norm shell of inner radius `r ≥ 0` in a
finite-dimensional real normed space of positive dimension. -/
theorem measureReal_normShell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    μ.real (normShell E r) =
      ((r + 1) ^ Module.finrank ℝ E - r ^ Module.finrank ℝ E) *
        μ.real (Metric.ball (0 : E) 1) := by
  rw [normShell_eq_sdiff,
    measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
      measure_ball_lt_top.ne,
    measureReal_ball_zero_eq μ hE (by linarith : 0 ≤ r + 1),
    measureReal_ball_zero_eq μ hE hr]
  ring

/-- The real Lebesgue volume of an open `ℓ∞`-ball of radius `s ≥ 0` in `Fin N → ℝ` (`N > 0`) is
`(2 * s) ^ N`. -/
theorem volume_real_ball_pi {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.ball (0 : Fin N → ℝ) s) = (2 * s) ^ N := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [hN.ne']
  · rw [measureReal_def, Real.volume_pi_ball (0 : Fin N → ℝ) hs', Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]

/-- The real Lebesgue volume of a unit-width `ℓ∞`-norm shell of inner radius `r ≥ 0` in
`Fin N → ℝ` (`N > 0`) is `(2 * (r + 1)) ^ N - (2 * r) ^ N`. -/
theorem volume_real_normShell_pi {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (normShell (Fin N → ℝ) r) = (2 * (r + 1)) ^ N - (2 * r) ^ N := by
  rw [normShell_eq_sdiff,
    measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
      measure_ball_lt_top.ne,
    volume_real_ball_pi hN (by linarith : 0 ≤ r + 1), volume_real_ball_pi hN hr]

/-- For `N ≥ 2`, the real Lebesgue volume of the unit-width `ℓ∞`-norm shell of inner radius `r` in
`Fin N → ℝ` agrees with its leading term `2 ^ N * N * r ^ (N - 1)` up to `O(r ^ (N - 2))` as
`r → ∞`. -/
theorem isBigO_volume_real_normShell_pi_sub {N : ℕ} (hN : 2 ≤ N) :
    (fun r : ℝ ↦ volume.real (normShell (Fin N → ℝ) r) - (2 : ℝ) ^ N * N * r ^ (N - 1))
      =O[Filter.atTop] fun r : ℝ ↦ r ^ (N - 2) := by
  have hNpos : 0 < N := by omega
  refine IsBigO.of_bound ((2 : ℝ) ^ N * ∑ k ∈ Finset.range (N - 1), (N.choose k : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [volume_real_normShell_pi hNpos hr0, mul_pow, mul_pow]
  have hbinom : (r + 1) ^ N =
      (∑ k ∈ Finset.range (N - 1), (N.choose k : ℝ) * r ^ k) +
        (N : ℝ) * r ^ (N - 1) + r ^ N := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
    have hN1 : N = (N - 1) + 1 := by omega
    conv_lhs =>
      arg 1
      rw [hN1, Finset.sum_range_succ]
    rw [← hN1]
    have hch : N.choose (N - 1) = N := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
      simp [Nat.choose_succ_self_right]
    rw [hch]
    have hsum : ∑ x ∈ Finset.range (N - 1), r ^ x * (1 : ℝ) ^ (N - x) * (N.choose x : ℝ) =
        ∑ k ∈ Finset.range (N - 1), (N.choose k : ℝ) * r ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    rw [hsum]
    simp [mul_comm]
  have hdiff : (2 : ℝ) ^ N * (r + 1) ^ N - (2 : ℝ) ^ N * r ^ N -
      (2 : ℝ) ^ N * (N : ℝ) * r ^ (N - 1) =
      (2 : ℝ) ^ N * ∑ k ∈ Finset.range (N - 1), (N.choose k : ℝ) * r ^ k := by
    rw [hbinom]
    ring
  rw [hdiff, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ by positivity)),
    Real.norm_of_nonneg (pow_nonneg hr0 _), mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
  have hk' : k ≤ N - 2 := by
    have hlt : k < N - 1 := Finset.mem_range.1 hk
    omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hk') (Nat.cast_nonneg _)

/-! ### Fundamental-domain ball and shell lattice-point bounds -/

/-- Elementary power-difference bound: for `0 ≤ a ≤ b` and `n > 0`,
`b ^ n - a ^ n ≤ n * (b - a) * b ^ (n - 1)`. -/
private theorem pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    b ^ n - a ^ n ≤ (n : ℝ) * (b - a) * b ^ (n - 1) := by
  rw [← geom_sum₂_mul b a n]
  have hb : 0 ≤ b := ha.trans hab
  have hsum : ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) ≤ (n : ℝ) * b ^ (n - 1) := by
    calc ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)
        ≤ ∑ _i ∈ Finset.range n, b ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ n - 1 := by
            have hlt : i < n := Finset.mem_range.1 hi
            omega
          calc b ^ i * a ^ (n - 1 - i)
              ≤ b ^ i * b ^ (n - 1 - i) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb _)
            _ = b ^ (i + (n - 1 - i)) := (pow_add b i (n - 1 - i)).symm
            _ = b ^ (n - 1) := by rw [Nat.add_sub_of_le hi']
      _ = (n : ℝ) * b ^ (n - 1) := by simp
  calc (∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)) * (b - a)
      ≤ (n : ℝ) * b ^ (n - 1) * (b - a) :=
        mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 hab)
    _ = (n : ℝ) * (b - a) * b ^ (n - 1) := by ring

/-- Any translate `ξ +ᵥ Γ` of a discrete `ℤ`-submodule of a proper normed additive group meets an
open ball in a finite set. -/
private theorem finite_ball_inter_vadd {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] (ξ : E) (s : ℝ) :
    (Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).Finite := by
  have hfin : (Metric.closedBall (0 : E) (s + ‖ξ‖) ∩ (Γ : Set E)).Finite :=
    Γ.toAddSubgroup.finite_inter Metric.isBounded_closedBall
  refine Set.Finite.of_finite_image (f := fun x : E ↦ x - ξ) (hfin.subset ?_)
    (sub_left_injective (b := ξ)).injOn
  rintro _ ⟨x, ⟨hxBall, hxVadd⟩, rfl⟩
  rw [mem_vadd_set] at hxVadd
  obtain ⟨g, hgΓ, rfl⟩ := hxVadd
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by linarith [mem_ball_zero_iff.1 hxBall])
  · simpa [vadd_eq_add] using hgΓ

/-- Upper bound on the number of coset points `(ξ +ᵥ Γ)` in an open ball of radius `s` via
disjoint packing of translates of a bounded fundamental domain `V ⊆ closedBall 0 R`. -/
theorem ncard_ball_inter_vadd_mul_covolume_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Set E} (hV : MeasureTheory.IsAddFundamentalDomain Γ V μ)
    {R : ℝ} (hVR : V ⊆ Metric.closedBall (0 : E) R) (ξ : E) (s : ℝ) :
    ((Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ ≤
      μ.real (Metric.ball (0 : E) (s + R)) := by
  classical
  have hSfin : (Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).Finite :=
    finite_ball_inter_vadd Γ ξ s
  set T : Finset E := hSfin.toFinset
  have hVfin : μ V ≠ ∞ := (measure_mono hVR).trans_lt measure_closedBall_lt_top |>.ne
  have hdisj : Set.Pairwise (T : Set E) (AEDisjoint μ on fun y : E ↦ y +ᵥ V) := by
    intro y₁ hy₁ y₂ hy₂ hne
    have hy₁' : y₁ ∈ ξ +ᵥ (Γ : Set E) := ((hSfin.mem_toFinset).1 hy₁).2
    have hy₂' : y₂ ∈ ξ +ᵥ (Γ : Set E) := ((hSfin.mem_toFinset).1 hy₂).2
    rw [mem_vadd_set] at hy₁' hy₂'
    obtain ⟨g₁, hg₁, rfl⟩ := hy₁'
    obtain ⟨g₂, hg₂, rfl⟩ := hy₂'
    have hgne : (⟨g₁, hg₁⟩ : Γ) ≠ ⟨g₂, hg₂⟩ := by
      intro h
      have hval : g₁ = g₂ := congrArg Subtype.val h
      exact hne (by rw [hval])
    change μ (((ξ +ᵥ g₁) +ᵥ V) ∩ ((ξ +ᵥ g₂) +ᵥ V)) = 0
    have hrew : ((ξ +ᵥ g₁) +ᵥ V) ∩ ((ξ +ᵥ g₂) +ᵥ V) =
        ξ +ᵥ (((⟨g₁, hg₁⟩ : Γ) +ᵥ V) ∩ ((⟨g₂, hg₂⟩ : Γ) +ᵥ V)) := by
      ext z
      simp only [Set.mem_inter_iff, mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨⟨v₁, hv₁, hz₁⟩, ⟨v₂, hv₂, hz₂⟩⟩
        refine ⟨g₁ + v₁, ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, ?_⟩⟩, ?_⟩
        · have h1 : ξ + g₁ + v₁ = ξ + g₂ + v₂ := hz₁.trans hz₂.symm
          have h2 : g₁ + v₁ = g₂ + v₂ := by
            have := congrArg (fun w ↦ w - ξ) h1
            simpa [add_assoc] using this
          exact h2.symm
        · rw [← hz₁, add_assoc]
      · rintro ⟨w, ⟨⟨v₁, hv₁, hw₁⟩, ⟨v₂, hv₂, hw₂⟩⟩, rfl⟩
        change g₁ + v₁ = w at hw₁
        change g₂ + v₂ = w at hw₂
        exact ⟨⟨v₁, hv₁, by rw [add_assoc, hw₁]⟩, ⟨v₂, hv₂, by rw [add_assoc, hw₂]⟩⟩
    rw [hrew, measure_vadd]
    exact hV.aedisjoint hgne
  have hmeas : ∀ y ∈ T, NullMeasurableSet (y +ᵥ V) μ := fun y _ ↦
    hV.nullMeasurableSet.vadd y
  have hfin : ∀ y ∈ T, μ (y +ᵥ V) ≠ ∞ := fun y _ ↦ by
    rw [measure_vadd]
    exact hVfin
  have hsub : (⋃ y ∈ T, y +ᵥ V) ⊆ Metric.ball (0 : E) (s + R) := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨y, hyT, hzV⟩ := hz
    have hyBall : y ∈ Metric.ball (0 : E) s := ((hSfin.mem_toFinset).1 hyT).1
    rw [mem_vadd_set] at hzV
    obtain ⟨v, hvV, rfl⟩ := hzV
    rw [mem_ball_zero_iff] at hyBall ⊢
    have hvR : ‖v‖ ≤ R := mem_closedBall_zero_iff.1 (hVR hvV)
    calc ‖y +ᵥ v‖ = ‖y + v‖ := rfl
      _ ≤ ‖y‖ + ‖v‖ := norm_add_le y v
      _ < s + R := by linarith
  have hcard : (Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).ncard = T.card :=
    Set.ncard_eq_toFinset_card _ hSfin
  rw [hcard, covolume_eq_measure_fundamentalDomain Γ μ hV]
  calc (T.card : ℝ) * μ.real V
      = ∑ _y ∈ T, μ.real V := by simp
    _ = ∑ y ∈ T, μ.real (y +ᵥ V) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [measureReal_def, measureReal_def, measure_vadd]
    _ = μ.real (⋃ y ∈ T, y +ᵥ V) := (measureReal_biUnion_finset₀ hdisj hmeas hfin).symm
    _ ≤ μ.real (Metric.ball (0 : E) (s + R)) :=
        measureReal_mono hsub measure_ball_lt_top.ne

/-- Lower bound on the number of coset points `(ξ +ᵥ Γ)` in an open ball of radius `s` via
covering the shrunken ball `ball 0 (max (s - R) 0)` by translates of `V ⊆ closedBall 0 R`. -/
theorem measureReal_ball_le_ncard_ball_inter_vadd_mul_covolume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Set E} (hV : MeasureTheory.IsAddFundamentalDomain Γ V μ)
    {R : ℝ} (hVR : V ⊆ Metric.closedBall (0 : E) R) (ξ : E) (s : ℝ) :
    μ.real (Metric.ball (0 : E) (max (s - R) 0)) ≤
      ((Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ := by
  classical
  rcases le_or_gt s R with hsR | hRs
  · have hmax : max (s - R) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, Metric.ball_zero, measureReal_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (covolume_pos Γ μ).le
  · have hmax : max (s - R) 0 = s - R := max_eq_left (by linarith)
    rw [hmax]
    have hSfin : (Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).Finite :=
      finite_ball_inter_vadd Γ ξ s
    set T : Finset E := hSfin.toFinset
    have hVfin : μ V ≠ ∞ := (measure_mono hVR).trans_lt measure_closedBall_lt_top |>.ne
    have hUnionFin : μ (⋃ y ∈ T, y +ᵥ V) ≠ ∞ := by
      refine ((measure_biUnion_finset_le T fun y ↦ y +ᵥ V).trans_lt ?_).ne
      exact ENNReal.sum_lt_top.2 fun y _ ↦ by
        rw [measure_vadd]
        exact hVfin.lt_top
    have hae : (Metric.ball (0 : E) (s - R) : Set E) ≤ᵐ[μ] ⋃ y ∈ T, y +ᵥ V := by
      have hcov : ∀ᵐ x ∂μ, ∃ g : Γ, g +ᵥ (x - ξ) ∈ V :=
        (measurePreserving_sub_right μ ξ).quasiMeasurePreserving.ae hV.ae_covers
      filter_upwards [hcov] with x ⟨g, hgV⟩ hxBall
      rw [Set.mem_iUnion₂]
      refine ⟨ξ + (-g : Γ), ?_, ?_⟩
      · rw [hSfin.mem_toFinset]
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff] at hxBall ⊢
          have hvR : ‖g +ᵥ (x - ξ)‖ ≤ R := mem_closedBall_zero_iff.1 (hVR hgV)
          have hsub : ξ + ((-g : Γ) : E) = x - (g +ᵥ (x - ξ)) := by
            change ξ + -(g : E) = x - ((g : E) + (x - ξ))
            abel
          rw [hsub]
          calc ‖x - (g +ᵥ (x - ξ))‖ ≤ ‖x‖ + ‖g +ᵥ (x - ξ)‖ := norm_sub_le _ _
            _ < (s - R) + R := add_lt_add_of_lt_of_le hxBall hvR
            _ = s := sub_add_cancel s R
        · exact mem_vadd_set.2 ⟨((-g : Γ) : E), (-g).2, rfl⟩
      · refine mem_vadd_set.2 ⟨g +ᵥ (x - ξ), hgV, ?_⟩
        change (ξ + -(g : E)) + ((g : E) + (x - ξ)) = x
        abel
    have hcard : (Metric.ball (0 : E) s ∩ (ξ +ᵥ (Γ : Set E))).ncard = T.card :=
      Set.ncard_eq_toFinset_card _ hSfin
    rw [hcard, covolume_eq_measure_fundamentalDomain Γ μ hV]
    calc μ.real (Metric.ball (0 : E) (s - R))
        ≤ μ.real (⋃ y ∈ T, y +ᵥ V) := ENNReal.toReal_mono hUnionFin (measure_mono_ae hae)
      _ ≤ ∑ y ∈ T, μ.real (y +ᵥ V) := measureReal_biUnion_finset_le T fun y ↦ y +ᵥ V
      _ = ∑ _y ∈ T, μ.real V := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [measureReal_def, measureReal_def, measure_vadd]
      _ = (T.card : ℝ) * μ.real V := by simp

/-- Explicit coset-uniform error bound for the number of points of `ξ +ᵥ Γ` in a unit-width norm
shell `normShell E r` (`r ≥ 0`), in terms of the radius `R` of a bounded fundamental domain. -/
theorem abs_ncard_normShell_inter_vadd_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E)
    {V : Set E} (hV : MeasureTheory.IsAddFundamentalDomain Γ V μ)
    {R : ℝ} (hR : 0 ≤ R) (hVR : V ⊆ Metric.closedBall (0 : E) R)
    (ξ : E) {r : ℝ} (hr : 0 ≤ r) :
    |((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) -
        μ.real (normShell E r) / covolume Γ μ| ≤
      2 * μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * R *
        (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := by
  have hc : 0 < covolume Γ μ := covolume_pos Γ μ
  have hω : 0 ≤ μ.real (Metric.ball (0 : E) 1) := measureReal_nonneg
  have hr1 : 0 ≤ r + 1 := by linarith
  have hshell_eq :
      normShell E r ∩ (ξ +ᵥ (Γ : Set E)) =
        (Metric.ball (0 : E) (r + 1) ∩ (ξ +ᵥ (Γ : Set E))) \
          (Metric.ball (0 : E) r ∩ (ξ +ᵥ (Γ : Set E))) := by
    rw [normShell_eq_sdiff]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsub : Metric.ball (0 : E) r ∩ (ξ +ᵥ (Γ : Set E)) ⊆
      Metric.ball (0 : E) (r + 1) ∩ (ξ +ᵥ (Γ : Set E)) :=
    Set.inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith))
  have hcard_add :
      (normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard +
        (Metric.ball (0 : E) r ∩ (ξ +ᵥ (Γ : Set E))).ncard =
        (Metric.ball (0 : E) (r + 1) ∩ (ξ +ᵥ (Γ : Set E))).ncard := by
    rw [hshell_eq]
    exact Set.ncard_sdiff_add_ncard_of_subset hsub (finite_ball_inter_vadd Γ ξ (r + 1))
  have hcard_real :
      ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ =
        ((Metric.ball (0 : E) (r + 1) ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ -
          ((Metric.ball (0 : E) r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ := by
    have hcast :
        ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) +
          ((Metric.ball (0 : E) r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) =
          ((Metric.ball (0 : E) (r + 1) ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) := by
      exact_mod_cast hcard_add
    linarith [congrArg (· * covolume Γ μ) hcast]
  have hU1 := ncard_ball_inter_vadd_mul_covolume_le Γ μ hV hVR ξ (r + 1)
  have hL1 := measureReal_ball_le_ncard_ball_inter_vadd_mul_covolume Γ μ hV hVR ξ (r + 1)
  have hU0 := ncard_ball_inter_vadd_mul_covolume_le Γ μ hV hVR ξ r
  have hL0 := measureReal_ball_le_ncard_ball_inter_vadd_mul_covolume Γ μ hV hVR ξ r
  rw [measureReal_ball_zero_eq μ hE (by linarith)] at hU1 hU0
  rw [measureReal_ball_zero_eq μ hE (le_max_right _ _)] at hL1 hL0
  have hShellVol := measureReal_normShell_eq μ hE hr
  set n := Module.finrank ℝ E
  set ω := μ.real (Metric.ball (0 : E) 1)
  have h1 : (r + 1 + R) ^ n - (r + 1) ^ n ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
    have h := pow_sub_pow_le hr1 (by linarith : r + 1 ≤ r + 1 + R) hE
    simpa [add_sub_cancel_left] using h
  have h2 : r ^ n - (max (r - R) 0) ^ n ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
    have hle : max (r - R) 0 ≤ r := max_le (by linarith) hr
    have hdiff : r - max (r - R) 0 ≤ R := by linarith [le_max_left (r - R) 0]
    calc r ^ n - (max (r - R) 0) ^ n
        ≤ (n : ℝ) * (r - max (r - R) 0) * r ^ (n - 1) :=
          pow_sub_pow_le (le_max_right _ _) hle hE
      _ ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
            (pow_le_pow_left₀ hr (by linarith) _) (pow_nonneg hr _) (by positivity)
  have h3 : (r + 1) ^ n - (max (r + 1 - R) 0) ^ n ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
    have hle : max (r + 1 - R) 0 ≤ r + 1 := max_le (by linarith) hr1
    have hdiff : r + 1 - max (r + 1 - R) 0 ≤ R := by linarith [le_max_left (r + 1 - R) 0]
    calc (r + 1) ^ n - (max (r + 1 - R) 0) ^ n
        ≤ (n : ℝ) * (r + 1 - max (r + 1 - R) 0) * (r + 1) ^ (n - 1) :=
          pow_sub_pow_le (le_max_right _ _) hle hE
      _ ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
            (pow_le_pow_left₀ hr1 (by linarith) _) (pow_nonneg hr1 _) (by positivity)
  have h4 : (r + R) ^ n - r ^ n ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
    calc (r + R) ^ n - r ^ n
        ≤ (n : ℝ) * (r + R - r) * (r + R) ^ (n - 1) :=
          pow_sub_pow_le hr (by linarith : r ≤ r + R) hE
      _ = (n : ℝ) * R * (r + R) ^ (n - 1) := by ring
      _ ≤ (n : ℝ) * R * (r + 1 + R) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
  have habs_mul :
      |((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ -
          μ.real (normShell E r)| ≤
        2 * ω * (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
    rw [abs_le]
    constructor
    · have hlow :
          μ.real (normShell E r) -
            ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ ≤
            (((r + 1) ^ n - (max (r + 1 - R) 0) ^ n) + ((r + R) ^ n - r ^ n)) * ω := by
        nlinarith [hcard_real, hL1, hU0, hShellVol]
      have hsum34 :
          (((r + 1) ^ n - (max (r + 1 - R) 0) ^ n) + ((r + R) ^ n - r ^ n)) * ω ≤
            2 * ω * (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
        nlinarith [h3, h4, hω]
      linarith
    · have hhigh :
          ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ -
            μ.real (normShell E r) ≤
            (((r + 1 + R) ^ n - (r + 1) ^ n) + (r ^ n - (max (r - R) 0) ^ n)) * ω := by
        nlinarith [hcard_real, hU1, hL0, hShellVol]
      have hsum12 :
          (((r + 1 + R) ^ n - (r + 1) ^ n) + (r ^ n - (max (r - R) 0) ^ n)) * ω ≤
            2 * ω * (n : ℝ) * R * (r + 1 + R) ^ (n - 1) := by
        nlinarith [h1, h2, hω]
      linarith
  have hrew :
      ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) - μ.real (normShell E r) / covolume Γ μ =
        (((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) * covolume Γ μ -
          μ.real (normShell E r)) / covolume Γ μ := by
    rw [sub_div, mul_div_cancel_right₀ _ hc.ne']
  rw [hrew, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right habs_mul hc.le

/-- Explicit coset-uniform upper bound on the number of points of `ξ +ᵥ Γ` in a unit-width norm
shell `normShell E r` (`r ≥ 0`), in terms of the radius `R` of a bounded fundamental domain. -/
theorem ncard_normShell_inter_vadd_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E)
    {V : Set E} (hV : MeasureTheory.IsAddFundamentalDomain Γ V μ)
    {R : ℝ} (hR : 0 ≤ R) (hVR : V ⊆ Metric.closedBall (0 : E) R)
    (ξ : E) {r : ℝ} (hr : 0 ≤ r) :
    ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) ≤
      μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * (2 * R + 1) *
        (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := by
  have hc : 0 < covolume Γ μ := covolume_pos Γ μ
  have herr := (abs_le.1 (abs_ncard_normShell_inter_vadd_sub_le Γ μ hE hV hR hVR ξ hr)).2
  have hvol : μ.real (normShell E r) ≤
      μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) *
        (r + 1 + R) ^ (Module.finrank ℝ E - 1) := by
    rw [measureReal_normShell_eq μ hE hr]
    have hpow : (r + 1) ^ Module.finrank ℝ E - r ^ Module.finrank ℝ E ≤
        (Module.finrank ℝ E : ℝ) * (r + 1 + R) ^ (Module.finrank ℝ E - 1) := by
      calc (r + 1) ^ Module.finrank ℝ E - r ^ Module.finrank ℝ E
          ≤ (Module.finrank ℝ E : ℝ) * (r + 1 - r) * (r + 1) ^ (Module.finrank ℝ E - 1) :=
            pow_sub_pow_le hr (by linarith) hE
        _ = (Module.finrank ℝ E : ℝ) * (r + 1) ^ (Module.finrank ℝ E - 1) := by ring
        _ ≤ (Module.finrank ℝ E : ℝ) * (r + 1 + R) ^ (Module.finrank ℝ E - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg _)
    calc ((r + 1) ^ Module.finrank ℝ E - r ^ Module.finrank ℝ E) *
            μ.real (Metric.ball (0 : E) 1)
        ≤ (Module.finrank ℝ E : ℝ) * (r + 1 + R) ^ (Module.finrank ℝ E - 1) *
            μ.real (Metric.ball (0 : E) 1) :=
          mul_le_mul_of_nonneg_right hpow measureReal_nonneg
      _ = μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) *
            (r + 1 + R) ^ (Module.finrank ℝ E - 1) := by ring
  have hdiv := div_le_div_of_nonneg_right hvol hc.le
  calc ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ)
      ≤ μ.real (normShell E r) / covolume Γ μ +
          2 * μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * R *
            (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := by linarith
    _ ≤ μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) *
          (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ +
          2 * μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * R *
            (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := add_le_add hdiv le_rfl
    _ = μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * (2 * R + 1) *
          (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := by ring

/-! ### Existence bounds, asymptotic `O(r^{N-1})` bounds, and successive-minima bounds -/

/-- The standard fundamental domain of a `ℤ`-basis `b` of `Γ` lies in the closed ball of radius
`∑ i, ‖(b i : E)‖`. -/
private theorem fundamentalDomain_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {ι : Type*} [Fintype ι] (b : Basis ι ℤ Γ) :
    ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Γ) ⊆
      Metric.closedBall (0 : E) (∑ i : ι, ‖(b i : E)‖) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hfr : ZSpan.fract (b.ofZLatticeBasis ℝ Γ) x = x := ZSpan.fract_eq_self.2 hx
  calc ‖x‖ = ‖ZSpan.fract (b.ofZLatticeBasis ℝ Γ) x‖ := by rw [hfr]
    _ ≤ ∑ i : ι, ‖(b.ofZLatticeBasis ℝ Γ) i‖ := ZSpan.norm_fract_le _ x
    _ = ∑ i : ι, ‖(b i : E)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Basis.ofZLatticeBasis_apply]

/-- Every full `ℤ`-lattice in a finite-dimensional real normed space admits a bounded fundamental
domain. -/
private theorem exists_isAddFundamentalDomain_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (μ : Measure E) :
    ∃ V : Set E, ∃ R : ℝ, MeasureTheory.IsAddFundamentalDomain Γ V μ ∧ 0 ≤ R ∧
      V ⊆ Metric.closedBall (0 : E) R := by
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let b := Module.Free.chooseBasis ℤ Γ
  exact ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Γ), ∑ i, ‖(b i : E)‖,
    ZLattice.isAddFundamentalDomain b μ,
    Finset.sum_nonneg fun i _ ↦ norm_nonneg _,
    fundamentalDomain_subset_closedBall Γ b⟩

/-- Helper to convert a bound `≤ M * (r + 1 + R) ^ k` into `≤ (M * (2 + R) ^ k) * r ^ k` for
`r ≥ 1`. -/
private theorem mul_add_one_add_pow_le_mul_pow {M R r : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hr : 1 ≤ r)
    (k : ℕ) : M * (r + 1 + R) ^ k ≤ (M * (2 + R) ^ k) * r ^ k := by
  have hpow : (r + 1 + R) ^ k ≤ (2 + R) ^ k * r ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) k
  calc M * (r + 1 + R) ^ k ≤ M * ((2 + R) ^ k * r ^ k) := mul_le_mul_of_nonneg_left hpow hM
    _ = (M * (2 + R) ^ k) * r ^ k := by ring

/-- Coset-uniform existence of an `O(r ^ (finrank ℝ E - 1))` error bound for unit-width norm shell
lattice counts for `r ≥ 1`. -/
theorem exists_abs_ncard_normShell_inter_vadd_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) :
    ∃ A ≥ 0, ∀ (ξ : E) (r : ℝ), 1 ≤ r →
      |((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) -
          μ.real (normShell E r) / covolume Γ μ| ≤
        A * r ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨V, R, hV, hR, hVR⟩ := exists_isAddFundamentalDomain_subset_closedBall Γ μ
  set M := 2 * μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * R / covolume Γ μ
  have hM : 0 ≤ M := by
    have : 0 < covolume Γ μ := covolume_pos Γ μ
    have : 0 ≤ μ.real (Metric.ball (0 : E) 1) := measureReal_nonneg
    positivity
  refine ⟨M * (2 + R) ^ (Module.finrank ℝ E - 1), by positivity, fun ξ r hr ↦ ?_⟩
  have h1 := abs_ncard_normShell_inter_vadd_sub_le Γ μ hE hV hR hVR ξ (zero_le_one.trans hr)
  rw [← div_mul_eq_mul_div₀] at h1
  exact h1.trans (mul_add_one_add_pow_le_mul_pow hM hR hr _)

/-- Coset-uniform existence of an `O(r ^ (finrank ℝ E - 1))` upper bound for unit-width norm shell
lattice counts for `r ≥ 1`. -/
theorem exists_ncard_normShell_inter_vadd_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) :
    ∃ C ≥ 0, ∀ (ξ : E) (r : ℝ), 1 ≤ r →
      ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) ≤
        C * r ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨V, R, hV, hR, hVR⟩ := exists_isAddFundamentalDomain_subset_closedBall Γ μ
  set M := μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * (2 * R + 1) / covolume Γ μ
  have hM : 0 ≤ M := by
    have : 0 < covolume Γ μ := covolume_pos Γ μ
    have : 0 ≤ μ.real (Metric.ball (0 : E) 1) := measureReal_nonneg
    positivity
  refine ⟨M * (2 + R) ^ (Module.finrank ℝ E - 1), by positivity, fun ξ r hr ↦ ?_⟩
  have h1 := ncard_normShell_inter_vadd_le Γ μ hE hV hR hVR ξ (zero_le_one.trans hr)
  rw [← div_mul_eq_mul_div₀] at h1
  exact h1.trans (mul_add_one_add_pow_le_mul_pow hM hR hr _)

/-- Coset-uniform existence of an `O((r + 1) ^ (finrank ℝ E - 1))` upper bound for unit-width norm
shell lattice counts valid for all `r ≥ 0`. -/
theorem exists_ncard_normShell_inter_vadd_le_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) :
    ∃ C ≥ 0, ∀ (ξ : E) (r : ℝ), 0 ≤ r →
      ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) ≤
        C * (r + 1) ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨V, R, hV, hR, hVR⟩ := exists_isAddFundamentalDomain_subset_closedBall Γ μ
  set M := μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * (2 * R + 1) / covolume Γ μ
  have hM : 0 ≤ M := by
    have : 0 < covolume Γ μ := covolume_pos Γ μ
    have : 0 ≤ μ.real (Metric.ball (0 : E) 1) := measureReal_nonneg
    positivity
  refine ⟨M * (1 + R) ^ (Module.finrank ℝ E - 1), by positivity, fun ξ r hr ↦ ?_⟩
  have h1 := ncard_normShell_inter_vadd_le Γ μ hE hV hR hVR ξ hr
  rw [← div_mul_eq_mul_div₀] at h1
  have hpow : (r + 1 + R) ^ (Module.finrank ℝ E - 1) ≤
      (1 + R) ^ (Module.finrank ℝ E - 1) * (r + 1) ^ (Module.finrank ℝ E - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  calc ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ)
      ≤ M * (r + 1 + R) ^ (Module.finrank ℝ E - 1) := h1
    _ ≤ M * ((1 + R) ^ (Module.finrank ℝ E - 1) * (r + 1) ^ (Module.finrank ℝ E - 1)) :=
        mul_le_mul_of_nonneg_left hpow hM
    _ = (M * (1 + R) ^ (Module.finrank ℝ E - 1)) * (r + 1) ^ (Module.finrank ℝ E - 1) := by ring

/-- The number of lattice points of `Γ` in `normShell E r` is `O(r ^ (finrank ℝ E - 1))` as
`r → ∞`. -/
theorem isBigO_ncard_inter_normShell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) :
    (fun r : ℝ ↦ (((Γ : Set E) ∩ normShell E r).ncard : ℝ))
      =O[Filter.atTop] fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨C, -, hC⟩ := exists_ncard_normShell_inter_vadd_le Γ μ hE
  refine IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hset : (Γ : Set E) ∩ normShell E r = normShell E r ∩ ((0 : E) +ᵥ (Γ : Set E)) := by
    rw [zero_vadd, Set.inter_comm]
  rw [hset, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hr0 _)]
  exact hC 0 r hr

/-- The discrepancy between the lattice-point count in `normShell E r` and
`μ.real (normShell E r) / covolume Γ μ` is `O(r ^ (finrank ℝ E - 1))` as `r → ∞`. -/
theorem isBigO_ncard_inter_normShell_sub_div_covolume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) :
    (fun r : ℝ ↦ (((Γ : Set E) ∩ normShell E r).ncard : ℝ) -
        μ.real (normShell E r) / covolume Γ μ)
      =O[Filter.atTop] fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨A, -, hA⟩ := exists_abs_ncard_normShell_inter_vadd_sub_le Γ μ hE
  refine IsBigO.of_bound A ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hset : (Γ : Set E) ∩ normShell E r = normShell E r ∩ ((0 : E) +ᵥ (Γ : Set E)) := by
    rw [zero_vadd, Set.inter_comm]
  rw [hset, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hr0 _)]
  exact hA 0 r hr

/-- A full lattice admits a fundamental domain contained in the closed ball whose radius is the
weighted sum of the successive minima with respect to the unit closed ball. -/
private theorem exists_fundamentalDomain_subset_closedBall_successiveMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (μ : Measure E) :
    ∃ V : Set E, MeasureTheory.IsAddFundamentalDomain Γ V μ ∧
      V ⊆ Metric.closedBall (0 : E)
        (∑ i : Fin (Module.finrank ℝ E),
          max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
            (MeasureTheory.successiveMin Γ (Metric.closedBall (0 : E) 1) i : ℝ)) := by
  let K : ConvexBody E :=
    ⟨Metric.closedBall (0 : E) 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
      ⟨0, by simp⟩⟩
  have hK0 : (0 : E) ∈ interior (K : Set E) :=
    mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have hsymm : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by
    change -x ∈ Metric.closedBall (0 : E) 1
    rw [mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.1 hx
  obtain ⟨b, hb⟩ := exists_basis_mem_smul_successiveMin Γ hK0 hsymm
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Γ),
    ZLattice.isAddFundamentalDomain b μ,
    (fundamentalDomain_subset_closedBall Γ b).trans (Metric.closedBall_subset_closedBall ?_)⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hKcoe : (K : Set E) = Metric.closedBall (0 : E) 1 := rfl
  have hbi := hb i
  rw [← MeasureTheory.coe_successiveMin Γ K i, hKcoe] at hbi
  rcases Set.mem_smul_set.1 hbi with ⟨u, huK, hbu⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 huK
  have hcoeff : 0 ≤ max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
      (MeasureTheory.successiveMin Γ (Metric.closedBall (0 : E) 1) i : ℝ) :=
    mul_nonneg (le_max_of_le_left zero_le_one) (NNReal.coe_nonneg _)
  rw [← hbu, norm_smul, Real.norm_of_nonneg hcoeff]
  calc (max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
        (MeasureTheory.successiveMin Γ (Metric.closedBall (0 : E) 1) i : ℝ)) * ‖u‖
      ≤ (max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
          (MeasureTheory.successiveMin Γ (Metric.closedBall (0 : E) 1) i : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hu1 hcoeff
    _ = _ := mul_one _

/-- Explicit coset-uniform error bound for unit-width norm shell lattice counts in terms of the
successive minima of `Γ` with respect to the unit closed ball of `E`. -/
theorem abs_ncard_normShell_inter_vadd_sub_le_successiveMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E)
    (ξ : E) {r : ℝ} (hr : 0 ≤ r) :
    let R := ∑ i : Fin (Module.finrank ℝ E),
      max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
        (MeasureTheory.successiveMin Γ (Metric.closedBall (0 : E) 1) i : ℝ)
    |((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) -
        μ.real (normShell E r) / covolume Γ μ| ≤
      2 * μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * R *
        (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := by
  intro R
  obtain ⟨V, hV, hVR⟩ := exists_fundamentalDomain_subset_closedBall_successiveMin Γ μ
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_max_of_le_left zero_le_one) (NNReal.coe_nonneg _)
  exact abs_ncard_normShell_inter_vadd_sub_le Γ μ hE hV hR hVR ξ hr

/-- Explicit coset-uniform upper bound for unit-width norm shell lattice counts in terms of the
successive minima of `Γ` with respect to the unit closed ball of `E`. -/
theorem ncard_normShell_inter_vadd_le_successiveMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E)
    (ξ : E) {r : ℝ} (hr : 0 ≤ r) :
    let R := ∑ i : Fin (Module.finrank ℝ E),
      max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
        (MeasureTheory.successiveMin Γ (Metric.closedBall (0 : E) 1) i : ℝ)
    ((normShell E r ∩ (ξ +ᵥ (Γ : Set E))).ncard : ℝ) ≤
      μ.real (Metric.ball (0 : E) 1) * (Module.finrank ℝ E : ℝ) * (2 * R + 1) *
        (r + 1 + R) ^ (Module.finrank ℝ E - 1) / covolume Γ μ := by
  intro R
  obtain ⟨V, hV, hVR⟩ := exists_fundamentalDomain_subset_closedBall_successiveMin Γ μ
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_max_of_le_left zero_le_one) (NNReal.coe_nonneg _)
  exact ncard_normShell_inter_vadd_le Γ μ hE hV hR hVR ξ hr

/-- A full lattice in `Fin N → ℝ` admits a fundamental domain contained in the `ℓ∞`-closed ball
whose radius is the weighted sum of its Euclidean successive minima. -/
private theorem exists_fundamentalDomain_pi_subset_closedBall_euclideanSuccessiveMin {N : ℕ}
    (Γ : Submodule ℤ (Fin N → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ V : Set (Fin N → ℝ), MeasureTheory.IsAddFundamentalDomain Γ V volume ∧
      V ⊆ Metric.closedBall (0 : Fin N → ℝ)
        (∑ i : Fin N, max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
          (MeasureTheory.successiveMin
            (ZLattice.comap ℝ Γ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) i : ℝ)) := by
  let e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)
  let Γ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin N)) :=
    ZLattice.comap ℝ Γ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap
  have : DiscreteTopology Γ₂ :=
    inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ Γ e.toLinearMap))
  have : IsZLattice ℝ Γ₂ :=
    inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ Γ e.toLinearMap))
  let K₂ : ConvexBody (EuclideanSpace ℝ (Fin N)) :=
    ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, convex_closedBall 0 1,
      isCompact_closedBall 0 1, ⟨0, by simp⟩⟩
  have hK₂ : (0 : EuclideanSpace ℝ (Fin N)) ∈ interior (K₂ : Set (EuclideanSpace ℝ (Fin N))) :=
    mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have hsymm₂ : ∀ x ∈ K₂, -x ∈ K₂ := fun x hx ↦ by
    change -x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
    rw [mem_closedBall_zero_iff, norm_neg]
    exact mem_closedBall_zero_iff.1 hx
  obtain ⟨b₂, hb₂⟩ := exists_basis_mem_smul_successiveMin Γ₂ hK₂ hsymm₂
  let finEq : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) ≃ Fin N :=
    finCongr finrank_euclideanSpace_fin
  let b : Basis (Fin N) ℤ Γ :=
    (b₂.map (ZLattice.comap_equiv ℝ Γ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ))).symm).reindex finEq
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Γ),
    ZLattice.isAddFundamentalDomain b volume,
    (fundamentalDomain_subset_closedBall Γ b).trans (Metric.closedBall_subset_closedBall ?_)⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) := finEq.symm i
  have hji : (j : ℕ) = (i : ℕ) := rfl
  have hbi_eq : (b i : Fin N → ℝ) = WithLp.ofLp (b₂ j : EuclideanSpace ℝ (Fin N)) := by
    have h1 : ZLattice.comap_equiv ℝ Γ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)) (b i) = b₂ j := by
      simp [b, j, Basis.reindex_apply, Basis.map_apply]
    have h2 := congrArg
      (fun x : Γ₂ ↦ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)) (x : EuclideanSpace ℝ (Fin N))) h1
    simpa [ZLattice.comap_equiv_apply] using h2
  have hnorm_le : ‖(b i : Fin N → ℝ)‖ ≤ ‖(b₂ j : EuclideanSpace ℝ (Fin N))‖ := by
    rw [hbi_eq]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
    exact PiLp.norm_apply_le (b₂ j : EuclideanSpace ℝ (Fin N)) k
  have hK₂coe : (K₂ : Set (EuclideanSpace ℝ (Fin N))) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := rfl
  have hbj := hb₂ j
  rw [← MeasureTheory.coe_successiveMin Γ₂ K₂ j, hji, hK₂coe] at hbj
  rcases Set.mem_smul_set.1 hbj with ⟨u, huK, hbu⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 huK
  have hcoeff : 0 ≤ max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
      (MeasureTheory.successiveMin Γ₂
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) i : ℝ) :=
    mul_nonneg (le_max_of_le_left zero_le_one) (NNReal.coe_nonneg _)
  calc ‖(b i : Fin N → ℝ)‖
      ≤ ‖(b₂ j : EuclideanSpace ℝ (Fin N))‖ := hnorm_le
    _ = (max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
          (MeasureTheory.successiveMin Γ₂
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) i : ℝ)) * ‖u‖ := by
        rw [← hbu, norm_smul, Real.norm_of_nonneg hcoeff]
    _ ≤ (max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
          (MeasureTheory.successiveMin Γ₂
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) i : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hu1 hcoeff
    _ = _ := mul_one _

/-- Explicit coset-uniform error bound for unit-width `ℓ∞`-norm shell lattice counts in
`Fin N → ℝ` (`N > 0`) in terms of the Euclidean successive minima of `Γ`. -/
theorem abs_ncard_normShell_pi_inter_vadd_sub_le_euclideanSuccessiveMin {N : ℕ} (hN : 0 < N)
    (Γ : Submodule ℤ (Fin N → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (ξ : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let R := ∑ i : Fin N, max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
      (MeasureTheory.successiveMin
        (ZLattice.comap ℝ Γ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) i : ℝ)
    |((normShell (Fin N → ℝ) r ∩ (ξ +ᵥ (Γ : Set (Fin N → ℝ)))).ncard : ℝ) -
        volume.real (normShell (Fin N → ℝ) r) / covolume Γ volume| ≤
      2 * (2 : ℝ) ^ N * (N : ℝ) * R * (r + 1 + R) ^ (N - 1) / covolume Γ volume := by
  intro R
  obtain ⟨V, hV, hVR⟩ :=
    exists_fundamentalDomain_pi_subset_closedBall_euclideanSuccessiveMin Γ
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_max_of_le_left zero_le_one) (NNReal.coe_nonneg _)
  have hE : 0 < Module.finrank ℝ (Fin N → ℝ) := by simpa [Module.finrank_fin_fun] using hN
  have hbound := abs_ncard_normShell_inter_vadd_sub_le Γ volume hE hV hR hVR ξ hr
  simpa [Module.finrank_fin_fun, volume_real_ball_pi hN zero_le_one] using hbound

/-- Explicit coset-uniform upper bound for unit-width `ℓ∞`-norm shell lattice counts in
`Fin N → ℝ` (`N > 0`) in terms of the Euclidean successive minima of `Γ`. -/
theorem ncard_normShell_pi_inter_vadd_le_euclideanSuccessiveMin {N : ℕ} (hN : 0 < N)
    (Γ : Submodule ℤ (Fin N → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (ξ : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let R := ∑ i : Fin N, max (1 : ℝ) ((((i : ℕ) : ℝ) + 1) / 2) *
      (MeasureTheory.successiveMin
        (ZLattice.comap ℝ Γ (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) i : ℝ)
    ((normShell (Fin N → ℝ) r ∩ (ξ +ᵥ (Γ : Set (Fin N → ℝ)))).ncard : ℝ) ≤
      (2 : ℝ) ^ N * (N : ℝ) * (2 * R + 1) * (r + 1 + R) ^ (N - 1) / covolume Γ volume := by
  intro R
  obtain ⟨V, hV, hVR⟩ :=
    exists_fundamentalDomain_pi_subset_closedBall_euclideanSuccessiveMin Γ
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_max_of_le_left zero_le_one) (NNReal.coe_nonneg _)
  have hE : 0 < Module.finrank ℝ (Fin N → ℝ) := by simpa [Module.finrank_fin_fun] using hN
  have hbound := ncard_normShell_inter_vadd_le Γ volume hE hV hR hVR ξ hr
  simpa [Module.finrank_fin_fun, volume_real_ball_pi hN zero_le_one] using hbound

end ZLattice
