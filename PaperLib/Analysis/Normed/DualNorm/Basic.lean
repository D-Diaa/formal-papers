/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Analysis.Variational.InfimalConvolution

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Dual Norms on Finite-Dimensional Real Inner Product Spaces

Vector-space norm predicates (`PaperLib.NormedSpace.IsNormFun`), unit balls
(`PaperLib.NormedSpace.normUnitBall`), dual norms (`PaperLib.NormedSpace.dualNorm`), Fenchel
conjugates of positively homogeneous norm functionals, and norm biduality
(`PaperLib.NormedSpace.IsNormFun.dualNorm_dualNorm`) on finite-dimensional real inner product
spaces.

## Main definitions

* `PaperLib.NormedSpace.normUnitBall`: the closed unit ball `{x : E | p x ≤ 1}` of `p : E → ℝ`.
* `PaperLib.NormedSpace.IsNormFun`: predicate characterizing norms on a real vector space.
* `PaperLib.NormedSpace.dualNorm`: the dual norm `x ↦ sSup {⟪x, y⟫_ℝ | p y ≤ 1}` on a real inner
  product space.

## Main results

* `PaperLib.NormedSpace.IsNormFun.exists_le_mul_norm_of_finiteDimensional`,
  `PaperLib.NormedSpace.IsNormFun.exists_pos_mul_norm_le_of_finiteDimensional`,
  `PaperLib.NormedSpace.IsNormFun.isCompact_normUnitBall`: finite-dimensional norm equivalence and
  compactness of unit balls.
* `PaperLib.NormedSpace.IsNormFun.isGreatest_dualNorm`,
  `PaperLib.NormedSpace.IsNormFun.isNormFun_dualNorm`,
  `PaperLib.NormedSpace.IsNormFun.isDualNormPair_dualNorm`,
  `PaperLib.NormedSpace.dualNorm_norm`: attainment, norm properties, and self-duality of the
  Euclidean norm.
* `PaperLib.NormedSpace.IsNormFun.fenchelConjugate_innerₗ_coe_mul_norm`,
  `PaperLib.NormedSpace.IsNormFun.fenchelConjugate_innerₗ_erealIndicator_normUnitBall`,
  `PaperLib.NormedSpace.IsNormFun.dualNorm_dualNorm`,
  `PaperLib.NormedSpace.IsNormFun.normUnitBall_dualNorm_dualNorm`: Fenchel conjugates and norm
  biduality.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, Springer, 1985,
  `doi:10.1007/978-1-4757-3828-5`.
-/

public section

noncomputable section

open Convex Set
open scoped NNReal Pointwise InnerProductSpace RealInnerProductSpace

namespace PaperLib.NormedSpace

/-! ### 1. Pure norm predicates and unit balls -/

section NormUnitBallBasic

variable {E : Type*}

/-- The closed unit ball `{x : E | p x ≤ 1}` associated to a functional `p : E → ℝ`. -/
@[expose] def normUnitBall (p : E → ℝ) : Set E := {x | p x ≤ 1}

/-- Definitional expansion of `PaperLib.NormedSpace.normUnitBall`. -/
theorem normUnitBall_def (p : E → ℝ) : normUnitBall p = {x | p x ≤ 1} := by rfl

/-- Membership characterization for `PaperLib.NormedSpace.normUnitBall`. -/
@[simp, grind =] theorem mem_normUnitBall_iff {p : E → ℝ} {x : E} :
    x ∈ normUnitBall p ↔ p x ≤ 1 := Iff.rfl

end NormUnitBallBasic

section IsNormFunBasic

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- Predicate asserting that `p : E → ℝ` is a norm on the real vector space `E`: nonnegative,
definite (`p x = 0 ↔ x = 0`), absolutely homogeneous (`p (c • x) = |c| * p x`), and subadditive
(`p (x + y) ≤ p x + p y`). -/
@[expose] def IsNormFun (p : E → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, p x = 0 ↔ x = 0) ∧
    (∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) ∧ (∀ x y, p (x + y) ≤ p x + p y)

/-- Definitional expansion of `PaperLib.NormedSpace.IsNormFun`. -/
theorem isNormFun_def (p : E → ℝ) :
    IsNormFun p =
      ((∀ x, 0 ≤ p x) ∧ (∀ x, p x = 0 ↔ x = 0) ∧
        (∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) ∧ (∀ x y, p (x + y) ≤ p x + p y)) := by rfl

/-- Characterization of `PaperLib.NormedSpace.IsNormFun`. -/
@[grind =] theorem isNormFun_iff {p : E → ℝ} :
    IsNormFun p ↔
      (∀ x, 0 ≤ p x) ∧ (∀ x, p x = 0 ↔ x = 0) ∧
        (∀ (c : ℝ) (x : E), p (c • x) = |c| * p x) ∧ (∀ x y, p (x + y) ≤ p x + p y) := Iff.rfl

namespace IsNormFun

variable {p q : E → ℝ}

/-- Nonnegativity of `p` under `IsNormFun p`. -/
theorem nonneg (hp : IsNormFun p) (x : E) : 0 ≤ p x := hp.1 x

/-- Definiteness `p x = 0 ↔ x = 0`. -/
theorem eq_zero_iff (hp : IsNormFun p) (x : E) : p x = 0 ↔ x = 0 := hp.2.1 x

/-- Every norm vanishes at `0`. -/
theorem map_zero (hp : IsNormFun p) : p 0 = 0 := (hp.eq_zero_iff 0).mpr rfl

/-- Positivity characterization `0 < p x ↔ x ≠ 0`. -/
theorem pos_iff (hp : IsNormFun p) (x : E) : 0 < p x ↔ x ≠ 0 :=
  ⟨fun hpos hx ↦ (hx ▸ hpos).ne' hp.map_zero,
    fun hne ↦ lt_of_le_of_ne (hp.nonneg x) (Ne.symm (mt (hp.eq_zero_iff x).mp hne))⟩

/-- Strict positivity `0 < p x` whenever `x ≠ 0`. -/
theorem pos_of_ne_zero (hp : IsNormFun p) {x : E} (hx : x ≠ 0) : 0 < p x :=
  (hp.pos_iff x).mpr hx

/-- Absolute homogeneity `p (c • x) = |c| * p x`. -/
theorem smul (hp : IsNormFun p) (c : ℝ) (x : E) : p (c • x) = |c| * p x := hp.2.2.1 c x

/-- Symmetry `p (-x) = p x`. -/
theorem neg (hp : IsNormFun p) (x : E) : p (-x) = p x := by
  rw [← neg_one_smul ℝ x, hp.smul, abs_neg, abs_one, one_mul]

/-- Reverse difference symmetry `p (x - y) = p (y - x)`. -/
theorem sub_rev (hp : IsNormFun p) (x y : E) : p (x - y) = p (y - x) := by
  rw [← neg_sub y x, hp.neg]

/-- Triangle inequality `p (x + y) ≤ p x + p y`. -/
theorem add_le (hp : IsNormFun p) (x y : E) : p (x + y) ≤ p x + p y := hp.2.2.2 x y

/-- Difference triangle inequality `p (x - y) ≤ p x + p y`. -/
theorem sub_le (hp : IsNormFun p) (x y : E) : p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg]; simpa only [hp.neg] using hp.add_le x (-y)

/-- Reverse triangle inequality `|p x - p y| ≤ p (x - y)`. -/
theorem abs_sub_le (hp : IsNormFun p) (x y : E) : |p x - p y| ≤ p (x - y) := by
  have h1 : p x ≤ p (x - y) + p y := by
    simpa only [sub_add_cancel] using hp.add_le (x - y) y
  have h2 : p y ≤ p (y - x) + p x := by
    simpa only [sub_add_cancel] using hp.add_le (y - x) x
  rw [hp.sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite subadditivity `p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i)`. -/
theorem sum_le {ι : Type*} (hp : IsNormFun p) (s : Finset ι) (g : ι → E) :
    p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i) :=
  Finset.le_sum_of_subadditive p hp.map_zero.le hp.add_le s g

/-- Global convexity on `Set.univ` of any norm `p`. -/
theorem convexOn (hp : IsNormFun p) : ConvexOn ℝ univ p := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simpa only [smul_eq_mul, hp.smul, abs_of_nonneg ha, abs_of_nonneg hb] using
    hp.add_le (a • x) (b • y)

/-- Any `IsNormFun p` is a convex positively homogeneous gauge (`Convex.IsGauge`). -/
theorem isGauge (hp : IsNormFun p) : IsGauge p :=
  ⟨hp.convexOn, hp.nonneg, fun x _ ht ↦ by rw [hp.smul, abs_of_nonneg ht]⟩

/-- Zero belongs to `normUnitBall p`. -/
theorem zero_mem_normUnitBall (hp : IsNormFun p) : (0 : E) ∈ normUnitBall p := by
  rw [mem_normUnitBall_iff, hp.map_zero]; exact zero_le_one

/-- `normUnitBall p` is nonempty. -/
theorem normUnitBall_nonempty (hp : IsNormFun p) : (normUnitBall p).Nonempty :=
  ⟨0, hp.zero_mem_normUnitBall⟩

/-- `normUnitBall p` is convex. -/
theorem convex_normUnitBall (hp : IsNormFun p) : Convex ℝ (normUnitBall p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_normUnitBall_iff] at hx hy ⊢
  calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := hp.add_le (a • x) (b • y)
    _ = a * p x + b * p y := by rw [hp.smul, hp.smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- Symmetry of `normUnitBall p` under negation. -/
theorem neg_mem_normUnitBall_iff (hp : IsNormFun p) {x : E} :
    -x ∈ normUnitBall p ↔ x ∈ normUnitBall p := by
  simp only [mem_normUnitBall_iff, hp.neg]

/-- Normalizing a nonzero vector produces an element of `normUnitBall p`. -/
theorem smul_inv_mem_normUnitBall (hp : IsNormFun p) {x : E} (hx : x ≠ 0) :
    (p x)⁻¹ • x ∈ normUnitBall p := by
  rw [mem_normUnitBall_iff, hp.smul, abs_of_nonneg (inv_nonneg.mpr (hp.nonneg x)),
    inv_mul_cancel₀ (hp.pos_of_ne_zero hx).ne']

/-- Scaling by a strictly positive constant preserves `IsNormFun`. -/
theorem const_mul (hp : IsNormFun p) {c : ℝ} (hc : 0 < c) :
    IsNormFun (fun x ↦ c * p x) := by
  refine ⟨fun x ↦ mul_nonneg hc.le (hp.nonneg x), fun x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hp.eq_zero_iff]
  · simp only [hp.smul]; ring
  · dsimp only; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hp.add_le x y) hc.le

/-- Pointwise sum of two norms is a norm. -/
theorem add (hp : IsNormFun p) (hq : IsNormFun q) : IsNormFun (fun x ↦ p x + q x) := by
  refine ⟨fun x ↦ add_nonneg (hp.nonneg x) (hq.nonneg x), fun x ↦ ?_, fun c x ↦ ?_,
    fun x y ↦ ?_⟩
  · rw [add_eq_zero_iff_of_nonneg (hp.nonneg x) (hq.nonneg x), hp.eq_zero_iff, hq.eq_zero_iff,
      and_self]
  · simp only [hp.smul, hq.smul]; ring
  · dsimp only; linarith [hp.add_le x y, hq.add_le x y]

/-- Pointwise maximum of two norms is a norm. -/
theorem sup (hp : IsNormFun p) (hq : IsNormFun q) : IsNormFun (fun x ↦ max (p x) (q x)) := by
  refine ⟨fun x ↦ le_max_of_le_left (hp.nonneg x), fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
  · constructor
    · intro h
      have hle : p x ≤ 0 := (le_max_left _ _).trans h.le
      exact (hp.eq_zero_iff x).mp (le_antisymm hle (hp.nonneg x))
    · rintro rfl; simp [hp.map_zero, hq.map_zero]
  · simp only [hp.smul, hq.smul, mul_max_of_nonneg _ _ (abs_nonneg c)]
  · exact max_le ((hp.add_le x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hq.add_le x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Nonnegative finite linear combination of norms is a norm when at least one coefficient is
strictly positive. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {α : ι → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsNormFun (f i)) (hα : ∀ i ∈ s, 0 ≤ α i) (hpos : ∃ i ∈ s, 0 < α i) :
    IsNormFun (fun x ↦ ∑ i ∈ s, α i * f i x) := by
  obtain ⟨i₀, hi₀s, hi₀pos⟩ := hpos
  refine ⟨fun x ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hα i hi) ((hf i hi).nonneg x),
    fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by
      subst hx
      exact Finset.sum_eq_zero fun i hi ↦ by rw [(hf i hi).map_zero, mul_zero]⟩,
    fun c x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      mul_nonneg (hα i hi) ((hf i hi).nonneg x)).mp hx i₀ hi₀s
    exact ((hf i₀ hi₀s).eq_zero_iff x).mp ((mul_eq_zero.mp hterm).resolve_left hi₀pos.ne')
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(hf i hi).smul]; ring
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((hf i hi).add_le x y) (hα i hi)

/-- Pulling back a norm along an injective linear map yields a norm. -/
theorem comp_linearMap (hp : IsNormFun p) {T : E' →ₗ[ℝ] E} (hT : Function.Injective T) :
    IsNormFun (p ∘ T) :=
  ⟨fun x ↦ hp.nonneg (T x), fun x ↦ ⟨fun hx ↦ hT (by simpa using (hp.eq_zero_iff _).mp hx),
    fun hx ↦ by simp [hx, hp.map_zero]⟩,
    fun c x ↦ by simp only [Function.comp_apply, map_smul, hp.smul],
    fun x y ↦ by simp only [Function.comp_apply, map_add]; exact hp.add_le (T x) (T y)⟩

end IsNormFun

end IsNormFunBasic

/-! ### 2. Finite-dimensional norm equivalence, compactness, and dual norms -/

section FiniteDimensionalDual

variable {E : Type*} [NormedAddCommGroup E]

section NormedSpaceOnly

variable [NormedSpace ℝ E]

/-- The ambient norm on a real normed space satisfies `PaperLib.NormedSpace.IsNormFun`. -/
theorem isNormFun_norm : IsNormFun (norm : E → ℝ) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, fun c x ↦ by rw [norm_smul, Real.norm_eq_abs], norm_add_le⟩

variable [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, every `IsNormFun p` satisfies `p x ≤ C * ‖x‖`. -/
theorem IsNormFun.exists_le_mul_norm_of_finiteDimensional {p : E → ℝ} (hp : IsNormFun p) :
    ∃ C : ℝ≥0, ∀ x : E, p x ≤ (C : ℝ) * ‖x‖ :=
  hp.isGauge.exists_le_mul_norm_of_finiteDimensional

/-- On a finite-dimensional real normed space, every `IsNormFun p` is globally Lipschitz. -/
theorem IsNormFun.lipschitzWith_of_finiteDimensional {p : E → ℝ} (hp : IsNormFun p) :
    ∃ K : ℝ≥0, LipschitzWith K p :=
  hp.isGauge.lipschitzWith_of_finiteDimensional

/-- On a finite-dimensional real normed space, every `IsNormFun p` is continuous. -/
theorem IsNormFun.continuous_of_finiteDimensional {p : E → ℝ} (hp : IsNormFun p) : Continuous p :=
  hp.isGauge.continuous_of_finiteDimensional

/-- On a finite-dimensional real normed space, every `IsNormFun p` satisfies `c * ‖x‖ ≤ p x` for
some `c > 0`. -/
theorem IsNormFun.exists_pos_mul_norm_le_of_finiteDimensional {p : E → ℝ} (hp : IsNormFun p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ p x := by
  by_cases hnt : Nontrivial E
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hsp_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    obtain ⟨u, hu_sp, hu_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hsp_ne
      hp.continuous_of_finiteDimensional.continuousOn
    have hu_ne : u ≠ 0 := by
      intro h0
      simp only [h0, Metric.mem_sphere, dist_self] at hu_sp
      norm_num at hu_sp
    refine ⟨p u, hp.pos_of_ne_zero hu_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [hp.map_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      have hmin : p u ≤ p (‖x‖⁻¹ • x) := hu_min hunit
      rw [hp.smul, abs_of_nonneg (inv_nonneg.mpr hnx.le)] at hmin
      calc p u * ‖x‖ ≤ (‖x‖⁻¹ * p x) * ‖x‖ := mul_le_mul_of_nonneg_right hmin hnx.le
        _ = p x := by rw [mul_right_comm, inv_mul_cancel₀ hnx.ne', one_mul]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, zero_lt_one, fun x ↦ by rw [Subsingleton.elim x 0, norm_zero, mul_zero, hp.map_zero]⟩

/-- The unit ball `normUnitBall p` of any `IsNormFun p` on a finite-dimensional real normed space
is closed. -/
theorem IsNormFun.isClosed_normUnitBall {p : E → ℝ} (hp : IsNormFun p) :
    IsClosed (normUnitBall p) :=
  isClosed_le hp.continuous_of_finiteDimensional continuous_const

/-- The unit ball `normUnitBall p` of any `IsNormFun p` on a finite-dimensional real normed space
is bounded. -/
theorem IsNormFun.isBounded_normUnitBall {p : E → ℝ} (hp : IsNormFun p) :
    Bornology.IsBounded (normUnitBall p) := by
  obtain ⟨c, hc, hle⟩ := hp.exists_pos_mul_norm_le_of_finiteDimensional
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := c⁻¹)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx1 : p x ≤ 1 := mem_normUnitBall_iff.mp hx
  have hcx : c * ‖x‖ ≤ 1 := (hle x).trans hx1
  calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hcx (inv_pos.mpr hc).le
    _ = c⁻¹ := mul_one _

/-- The unit ball `normUnitBall p` of any `IsNormFun p` on a finite-dimensional real normed space
is compact. -/
theorem IsNormFun.isCompact_normUnitBall {p : E → ℝ} (hp : IsNormFun p) :
    IsCompact (normUnitBall p) :=
  Metric.isCompact_of_isClosed_isBounded hp.isClosed_normUnitBall hp.isBounded_normUnitBall

end NormedSpaceOnly

section InnerProductDual

variable [InnerProductSpace ℝ E]

/-- The dual norm of `p : E → ℝ` with respect to the inner product `⟪·, ·⟫_ℝ`:
`dualNorm p x = sSup {⟪x, y⟫_ℝ | p y ≤ 1}`. -/
@[expose] def dualNorm (p : E → ℝ) (x : E) : ℝ :=
  sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' normUnitBall p)

/-- Definitional expansion of `PaperLib.NormedSpace.dualNorm`. -/
theorem dualNorm_def (p : E → ℝ) (x : E) :
    dualNorm p x = sSup ((fun y ↦ ⟪x, y⟫_ℝ) '' normUnitBall p) := by rfl

/-- The dual norm vanishes unconditionally at `0`. -/
@[simp] theorem dualNorm_zero (p : E → ℝ) : dualNorm p 0 = 0 := by
  rw [dualNorm_def]
  set S := (fun y : E ↦ ⟪(0 : E), y⟫_ℝ) '' normUnitBall p
  by_cases hne : S.Nonempty
  · have him : S ⊆ {0} := by rintro _ ⟨y, _, rfl⟩; simp
    obtain ⟨r, hr⟩ := hne
    have h0 : r = 0 := Set.mem_singleton_iff.mp (him hr)
    exact le_antisymm (csSup_le ⟨r, hr⟩ fun _ hx ↦ (him hx).le)
      (le_csSup ⟨0, fun _ hx ↦ (him hx).le⟩ (h0 ▸ hr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

variable [FiniteDimensional ℝ E]

/-- Attainment of the dual norm on the unit ball of any `IsNormFun p`. -/
theorem IsNormFun.isGreatest_dualNorm {p : E → ℝ} (hp : IsNormFun p) (x : E) :
    IsGreatest ((fun y ↦ ⟪x, y⟫_ℝ) '' normUnitBall p) (dualNorm p x) := by
  have hcomp : IsCompact ((fun y ↦ ⟪x, y⟫_ℝ) '' normUnitBall p) :=
    hp.isCompact_normUnitBall.image (continuous_const.inner continuous_id)
  have hne : ((fun y ↦ ⟪x, y⟫_ℝ) '' normUnitBall p).Nonempty :=
    ⟨0, 0, hp.zero_mem_normUnitBall, inner_zero_right x⟩
  exact ⟨hcomp.sSup_mem hne, fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Every `x : E` admits a unit-ball element `y ∈ normUnitBall p` attaining
`⟪x, y⟫_ℝ = dualNorm p x`. -/
theorem IsNormFun.exists_mem_normUnitBall_inner_eq_dualNorm {p : E → ℝ} (hp : IsNormFun p)
    (x : E) : ∃ y ∈ normUnitBall p, ⟪x, y⟫_ℝ = dualNorm p x :=
  let ⟨y, hy, heq⟩ := (hp.isGreatest_dualNorm x).1
  ⟨y, hy, heq⟩

/-- Every `y ∈ normUnitBall p` satisfies `⟪x, y⟫_ℝ ≤ dualNorm p x`. -/
theorem IsNormFun.le_dualNorm_of_mem_normUnitBall {p : E → ℝ} (hp : IsNormFun p) (x : E)
    {y : E} (hy : y ∈ normUnitBall p) : ⟪x, y⟫_ℝ ≤ dualNorm p x :=
  (hp.isGreatest_dualNorm x).2 ⟨y, hy, rfl⟩

/-- Characterization of `dualNorm p x ≤ r` via unit-ball pairing bounds. -/
theorem IsNormFun.dualNorm_le_iff {p : E → ℝ} (hp : IsNormFun p) {x : E} {r : ℝ} :
    dualNorm p x ≤ r ↔ ∀ y ∈ normUnitBall p, ⟪x, y⟫_ℝ ≤ r := by
  refine ⟨fun h y hy ↦ (hp.le_dualNorm_of_mem_normUnitBall x hy).trans h, fun h ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm x
  rw [← heq]; exact h y hy

/-- Nonnegativity of `dualNorm p`. -/
theorem IsNormFun.dualNorm_nonneg {p : E → ℝ} (hp : IsNormFun p) (x : E) : 0 ≤ dualNorm p x := by
  simpa only [inner_zero_right] using
    hp.le_dualNorm_of_mem_normUnitBall x hp.zero_mem_normUnitBall

/-- Generalized Cauchy–Schwarz / Hölder inequality: `⟪x, y⟫_ℝ ≤ dualNorm p x * p y`. -/
theorem IsNormFun.inner_le_dualNorm_mul {p : E → ℝ} (hp : IsNormFun p) (x y : E) :
    ⟪x, y⟫_ℝ ≤ dualNorm p x * p y := by
  by_cases hy : y = 0
  · subst hy; simp [hp.map_zero]
  have hpy := hp.pos_of_ne_zero hy
  have hle := hp.le_dualNorm_of_mem_normUnitBall x (hp.smul_inv_mem_normUnitBall hy)
  rw [inner_smul_right, inv_mul_le_iff₀ hpy, mul_comm] at hle
  exact hle

/-- Absolute generalized Cauchy–Schwarz inequality: `|⟪x, y⟫_ℝ| ≤ dualNorm p x * p y`. -/
theorem IsNormFun.abs_inner_le_dualNorm_mul {p : E → ℝ} (hp : IsNormFun p) (x y : E) :
    |⟪x, y⟫_ℝ| ≤ dualNorm p x * p y :=
  abs_le.mpr ⟨by
    have h := hp.inner_le_dualNorm_mul x (-y)
    rw [inner_neg_right, hp.neg] at h
    linarith, hp.inner_le_dualNorm_mul x y⟩

/-- Scaling homogeneity of `dualNorm p`: `dualNorm p (c • x) = |c| * dualNorm p x`. -/
theorem IsNormFun.dualNorm_smul {p : E → ℝ} (hp : IsNormFun p) (c : ℝ) (x : E) :
    dualNorm p (c • x) = |c| * dualNorm p x := by
  by_cases hc : c = 0
  · subst hc; simp
  obtain ⟨y₁, hy₁, heq₁⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm (c • x)
  obtain ⟨y₂, hy₂, heq₂⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm x
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine le_antisymm ?_ ?_
  · let y₃ : E := (if 0 ≤ c then (1 : ℝ) else -1) • y₁
    have hy₃ : y₃ ∈ normUnitBall p := by
      rcases le_or_gt 0 c with hc0 | hc0
      · simpa [y₃, hc0] using hy₁
      · simpa [y₃, not_le.mpr hc0, hp.neg_mem_normUnitBall_iff] using hy₁
    have hle := hp.le_dualNorm_of_mem_normUnitBall x hy₃
    have hinner : ⟪c • x, y₁⟫_ℝ = |c| * ⟪x, y₃⟫_ℝ := by
      rcases le_or_gt 0 c with hc0 | hc0
      · simp [y₃, hc0, inner_smul_left, abs_of_nonneg hc0]
      · simp [y₃, not_le.mpr hc0, inner_smul_left, abs_of_neg hc0]
    rw [← heq₁, hinner]
    exact mul_le_mul_of_nonneg_left hle hc_pos.le
  · let y₃ : E := (if 0 ≤ c then (1 : ℝ) else -1) • y₂
    have hy₃ : y₃ ∈ normUnitBall p := by
      rcases le_or_gt 0 c with hc0 | hc0
      · simpa [y₃, hc0] using hy₂
      · simpa [y₃, not_le.mpr hc0, hp.neg_mem_normUnitBall_iff] using hy₂
    have hle := hp.le_dualNorm_of_mem_normUnitBall (c • x) hy₃
    have hinner : ⟪c • x, y₃⟫_ℝ = |c| * ⟪x, y₂⟫_ℝ := by
      rcases le_or_gt 0 c with hc0 | hc0
      · simp [y₃, hc0, inner_smul_left, abs_of_nonneg hc0]
      · simp [y₃, not_le.mpr hc0, inner_smul_left, abs_of_neg hc0]
    rwa [← heq₂, ← hinner]

/-- Subadditivity of `dualNorm p`. -/
theorem IsNormFun.dualNorm_add_le {p : E → ℝ} (hp : IsNormFun p) (x y : E) :
    dualNorm p (x + y) ≤ dualNorm p x + dualNorm p y :=
  hp.dualNorm_le_iff.mpr fun z hz ↦ by
    rw [inner_add_left]
    exact add_le_add (hp.le_dualNorm_of_mem_normUnitBall x hz)
      (hp.le_dualNorm_of_mem_normUnitBall y hz)

/-- For any `IsNormFun p`, `dualNorm p` is also a norm (`IsNormFun (dualNorm p)`). -/
theorem IsNormFun.isNormFun_dualNorm {p : E → ℝ} (hp : IsNormFun p) : IsNormFun (dualNorm p) := by
  refine ⟨hp.dualNorm_nonneg, fun x ↦ ⟨fun hx0 ↦ ?_, fun hx ↦ hx ▸ dualNorm_zero p⟩,
    hp.dualNorm_smul, hp.dualNorm_add_le⟩
  obtain ⟨C, hC⟩ := hp.exists_le_mul_norm_of_finiteDimensional
  have hCpos : 0 < (C : ℝ) + 1 := by positivity
  by_contra hx
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : E := (((C : ℝ) + 1) * ‖x‖)⁻¹ • x
  have hy : y ∈ normUnitBall p := by
    rw [mem_normUnitBall_iff]
    refine (hC y).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
      show (C : ℝ) * (((((C : ℝ) + 1) * ‖x‖)⁻¹) * ‖x‖) = (C : ℝ) / ((C : ℝ) + 1) by
        field_simp [hCpos.ne', hnx.ne']]
    exact (div_le_one hCpos).mpr (by linarith)
  have hinner : 0 < ⟪x, y⟫_ℝ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (mul_pos hCpos hnx)) (sq_pos_of_pos hnx)
  linarith [hp.le_dualNorm_of_mem_normUnitBall x hy]

/-- Definiteness `dualNorm p x = 0 ↔ x = 0`. -/
theorem IsNormFun.dualNorm_eq_zero_iff {p : E → ℝ} (hp : IsNormFun p) {x : E} :
    dualNorm p x = 0 ↔ x = 0 :=
  hp.isNormFun_dualNorm.eq_zero_iff x

/-- Negation invariance of `dualNorm p`. -/
theorem IsNormFun.dualNorm_neg {p : E → ℝ} (hp : IsNormFun p) (x : E) :
    dualNorm p (-x) = dualNorm p x :=
  hp.isNormFun_dualNorm.neg x

/-- Continuity of `dualNorm p`. -/
theorem IsNormFun.continuous_dualNorm {p : E → ℝ} (hp : IsNormFun p) :
    Continuous (dualNorm p) :=
  hp.isNormFun_dualNorm.continuous_of_finiteDimensional

/-- Scaling of `dualNorm` under positive scalar multiplication of the primal norm:
`dualNorm (fun x ↦ c * p x) y = c⁻¹ * dualNorm p y` for `0 < c`. -/
theorem IsNormFun.dualNorm_const_mul {p : E → ℝ} (hp : IsNormFun p) {c : ℝ} (hc : 0 < c) (y : E) :
    dualNorm (fun x ↦ c * p x) y = c⁻¹ * dualNorm p y := by
  have hball : normUnitBall (fun x ↦ c * p x) = c⁻¹ • normUnitBall p := by
    ext x
    simp only [mem_normUnitBall_iff, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'),
      inv_inv, hp.smul, abs_of_pos hc]
  rw [dualNorm_def, dualNorm_def, hball]
  have him : (fun z ↦ ⟪y, z⟫_ℝ) '' (c⁻¹ • normUnitBall p) =
      (fun r ↦ c⁻¹ * r) '' ((fun z ↦ ⟪y, z⟫_ℝ) '' normUnitBall p) := by
    ext r; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟪y, z⟫_ℝ, ⟨z, hz, rfl⟩, (real_inner_smul_right y z c⁻¹).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨c⁻¹ • z, ⟨z, hz, rfl⟩, real_inner_smul_right y z c⁻¹⟩
  rw [him]
  obtain ⟨y₀, hy₀, heq⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm y
  refine IsGreatest.csSup_eq ⟨⟨⟪y, y₀⟫_ℝ, ⟨y₀, hy₀, rfl⟩, by rw [heq, dualNorm_def]⟩, ?_⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact mul_le_mul_of_nonneg_left (hp.le_dualNorm_of_mem_normUnitBall y hz) (inv_pos.mpr hc).le

/-- Antitonicity of `dualNorm`: larger primal norms have smaller dual norms. -/
theorem IsNormFun.dualNorm_anti {p q : E → ℝ} (hp : IsNormFun p) (hq : IsNormFun q)
    (hpq : ∀ x, p x ≤ q x) (y : E) : dualNorm q y ≤ dualNorm p y :=
  hq.dualNorm_le_iff.mpr fun z hz ↦
    hp.le_dualNorm_of_mem_normUnitBall y ((hpq z).trans hz)

/-- The Euclidean norm `norm` on a finite-dimensional real inner product space is self-dual. -/
@[simp] theorem dualNorm_norm (x : E) : dualNorm (norm : E → ℝ) x = ‖x‖ := by
  have hp : IsNormFun (norm : E → ℝ) := isNormFun_norm
  refine le_antisymm ?_ ?_
  · refine hp.dualNorm_le_iff.mpr fun y hy ↦ ?_
    exact (real_inner_le_norm x y).trans (mul_le_of_le_one_right (norm_nonneg x) hy)
  · by_cases hx : x = 0
    · subst hx; simp
    · have hy : ‖x‖⁻¹ • x ∈ normUnitBall (norm : E → ℝ) := hp.smul_inv_mem_normUnitBall hx
      have hle := hp.le_dualNorm_of_mem_normUnitBall x hy
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul] at hle
      exact hle

/-! ### 3. Fenchel conjugates and norm biduality -/

/-- **Fenchel conjugate of a nonnegative multiple of a norm**: for any `t ≥ 0`, the conjugate of
`x ↦ t * p x` is the extended-real indicator of the scaled dual ball `t • normUnitBall (dualNorm p)`
(reducing to `erealIndicator {0}` at `t = 0`). -/
theorem IsNormFun.fenchelConjugate_innerₗ_coe_mul_norm {p : E → ℝ} (hp : IsNormFun p)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ ((t * p x : ℝ) : EReal)) =
      TauCeti.erealIndicator (t • normUnitBall (dualNorm p)) := by
  ext y
  rw [TauCeti.fenchelConjugate_apply]
  have hzero_le : (0 : EReal) ≤
      ⨆ x : E, (innerₗ E x y : EReal) - ((t * p x : ℝ) : EReal) :=
    le_iSup_of_le 0 (by simp [hp.map_zero])
  have hnb : (⨆ x : E, (innerₗ E x y : EReal) - ((t * p x : ℝ) : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hzero_le
  by_cases hy : y ∈ t • normUnitBall (dualNorm p)
  · rw [TauCeti.erealIndicator_of_mem hy]
    refine le_antisymm (iSup_le fun x ↦ ?_) hzero_le
    rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      sub_nonpos]
    rcases hy with ⟨u, hu, rfl⟩
    rw [inner_smul_right, real_inner_comm]
    calc t * ⟪u, x⟫_ℝ ≤ t * (dualNorm p u * p x) :=
          mul_le_mul_of_nonneg_left (hp.inner_le_dualNorm_mul u x) ht
      _ ≤ t * (1 * p x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mem_normUnitBall_iff.mp hu) (hp.nonneg x)) ht
      _ = t * p x := by rw [one_mul]
  · rw [TauCeti.erealIndicator_of_notMem hy]
    by_contra hnt
    set S_er : EReal := ⨆ x : E, (innerₗ E x y : EReal) - ((t * p x : ℝ) : EReal)
    set S : ℝ := S_er.toReal
    have hS : (S : EReal) = S_er := EReal.coe_toReal hnt hnb
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hy0 : y ≠ 0 := by
        intro h0; subst h0
        rw [Set.zero_smul_set hp.isNormFun_dualNorm.normUnitBall_nonempty] at hy
        exact hy rfl
      have hny : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
      let r : ℝ := (max S 0 + 1) / ‖y‖ ^ 2
      have hle : ((⟪r • y, y⟫_ℝ - 0 * p (r • y) : ℝ) : EReal) ≤ (S : EReal) := by
        rw [hS]
        exact le_iSup (fun x ↦ (innerₗ E x y : EReal) - ((0 * p x : ℝ) : EReal)) (r • y)
      rw [EReal.coe_le_coe_iff, zero_mul, sub_zero, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, show r * ‖y‖ ^ 2 = max S 0 + 1 by
          simp only [r]; field_simp [hny.ne']] at hle
      linarith [le_max_left S 0]
    · have hgt : t < dualNorm p y := by
        by_contra hle; push Not at hle
        refine hy ⟨t⁻¹ • y, ?_, smul_inv_smul₀ ht_pos.ne' y⟩
        rw [mem_normUnitBall_iff, hp.dualNorm_smul, abs_of_pos (inv_pos.mpr ht_pos),
          inv_mul_le_iff₀ ht_pos, mul_one]
        exact hle
      obtain ⟨x₀, hx₀, heq⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm y
      set δ : ℝ := dualNorm p y - t
      have hδ : 0 < δ := sub_pos.mpr hgt
      let r : ℝ := (max S 0 + 1) / δ
      have hr : 0 < r := div_pos (by positivity) hδ
      have hle : ((⟪r • x₀, y⟫_ℝ - t * p (r • x₀) : ℝ) : EReal) ≤ (S : EReal) := by
        rw [hS]
        exact le_iSup (fun x ↦ (innerₗ E x y : EReal) - ((t * p x : ℝ) : EReal)) (r • x₀)
      rw [EReal.coe_le_coe_iff, inner_smul_left, RCLike.conj_to_real, real_inner_comm, heq,
        hp.smul, abs_of_pos hr] at hle
      have hsub : t * (r * p x₀) ≤ t * r :=
        calc t * (r * p x₀) = (t * r) * p x₀ := by ring
          _ ≤ (t * r) * 1 :=
              mul_le_mul_of_nonneg_left (mem_normUnitBall_iff.mp hx₀) (mul_nonneg ht_pos.le hr.le)
          _ = t * r := mul_one _
      have hdelta : r * dualNorm p y - t * r = max S 0 + 1 := by
        rw [mul_comm t r, ← mul_sub, show dualNorm p y - t = δ from rfl]
        simp only [r]; field_simp [hδ.ne']
      linarith [le_max_left S 0]

/-- The Fenchel conjugate of a norm `p` is the indicator of its dual unit ball. -/
theorem IsNormFun.fenchelConjugate_innerₗ_coe_norm {p : E → ℝ} (hp : IsNormFun p) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (p x : EReal)) =
      TauCeti.erealIndicator (normUnitBall (dualNorm p)) := by
  simpa only [one_mul, one_smul] using hp.fenchelConjugate_innerₗ_coe_mul_norm zero_le_one

/-- The Fenchel conjugate of the indicator of `normUnitBall p` is `dualNorm p`. -/
theorem IsNormFun.fenchelConjugate_innerₗ_erealIndicator_normUnitBall {p : E → ℝ}
    (hp : IsNormFun p) (x : E) :
    TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator (normUnitBall p)) x =
      (dualNorm p x : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  obtain ⟨y₀, hy₀, heq⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm x
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · by_cases hy : y ∈ normUnitBall p
    · rw [TauCeti.erealIndicator_of_mem hy, sub_zero, innerₗ_apply_apply, real_inner_comm,
        EReal.coe_le_coe_iff]
      exact hp.le_dualNorm_of_mem_normUnitBall x hy
    · rw [TauCeti.erealIndicator_of_notMem hy, EReal.sub_top]; exact bot_le
  · refine le_iSup_of_le y₀ ?_
    rw [TauCeti.erealIndicator_of_mem hy₀, sub_zero, innerₗ_apply_apply, real_inner_comm,
      heq]

/-- **Norm biduality theorem**: on any finite-dimensional real inner product space, every norm
equals the dual of its dual norm: `dualNorm (dualNorm p) x = p x`. -/
theorem IsNormFun.dualNorm_dualNorm {p : E → ℝ} (hp : IsNormFun p) (x : E) :
    dualNorm (dualNorm p) x = p x := by
  let f : E → EReal := fun z ↦ (p z : EReal)
  have hf_conv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    have hconv := hp.convexOn.2 (mem_univ q₁.1) (mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hq₁ ha)
      (mul_le_mul_of_nonneg_left hq₂ hb))
  have hf_lsc : LowerSemicontinuous f :=
    (EReal.continuous_coe_iff.mpr hp.continuous_of_finiteDimensional).lowerSemicontinuous
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf_conv hf_lsc (fun _ ↦ EReal.coe_ne_bot _)) x
  rw [show TauCeti.fenchelConjugate (innerₗ E) f =
      TauCeti.erealIndicator (normUnitBall (dualNorm p)) from
    hp.fenchelConjugate_innerₗ_coe_norm,
    hp.isNormFun_dualNorm.fenchelConjugate_innerₗ_erealIndicator_normUnitBall x] at hbiconj
  exact EReal.coe_eq_coe_iff.mp hbiconj

/-- Unit ball biduality: `normUnitBall (dualNorm (dualNorm p)) = normUnitBall p`. -/
theorem IsNormFun.normUnitBall_dualNorm_dualNorm {p : E → ℝ} (hp : IsNormFun p) :
    normUnitBall (dualNorm (dualNorm p)) = normUnitBall p := by
  ext x; simp [hp.dualNorm_dualNorm]

/-- A norm `p` and its dual `dualNorm p` form a `TauCeti.IsDualNormPair`. -/
theorem IsNormFun.isDualNormPair_dualNorm {p : E → ℝ} (hp : IsNormFun p) :
    TauCeti.IsDualNormPair p (dualNorm p) :=
  (TauCeti.IsDualNormPair.of_exists_dual_eq hp.dualNorm_nonneg hp.nonneg
    hp.dualNorm_smul hp.smul hp.inner_le_dualNorm_mul
    (fun x ↦ hp.exists_mem_normUnitBall_inner_eq_dualNorm x)
    (fun x ↦ by
      obtain ⟨y, hy, heq⟩ := hp.isNormFun_dualNorm.exists_mem_normUnitBall_inner_eq_dualNorm x
      exact ⟨y, hy, by rw [real_inner_comm, heq, hp.dualNorm_dualNorm]⟩)).symm

end InnerProductDual

end FiniteDimensionalDual

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` separation and sharpness witnesses -/

section Witnesses

/-- Positive and negative dual-norm witnesses on `EuclideanSpace ℝ (Fin 2)`:
for the $\ell_1$ norm `p x = |x 0| + |x 1|`, `IsNormFun p`, its dual norm equals
`max |x 0| |x 1|`, biduality recovers `p`, `p ≠ dualNorm p` at `(1, 1)`, and `0` fails
`IsNormFun`. -/
theorem exists_dualNorm_witness_euclidean_fin_two :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
    IsNormFun p ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), dualNorm p x = max |x 0| |x 1|) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), dualNorm (dualNorm p) x = p x) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), p x ≠ dualNorm p x) ∧
      ¬ IsNormFun (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := by
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
  have hp : IsNormFun p := by
    refine ⟨fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _), fun x ↦ ⟨fun hx ↦ ?_, ?_⟩,
      fun c x ↦ ?_, fun x y ↦ ?_⟩
    · have hx0 : |x 0| = 0 := le_antisymm (by linarith [abs_nonneg (x 1)]) (abs_nonneg _)
      have hx1 : |x 1| = 0 := le_antisymm (by linarith [abs_nonneg (x 0)]) (abs_nonneg _)
      ext i; fin_cases i
      · exact abs_eq_zero.mp hx0
      · exact abs_eq_zero.mp hx1
    · rintro rfl; simp [p]
    · simp only [p, PiLp.smul_apply, smul_eq_mul, abs_mul]; ring
    · simp only [p, PiLp.add_apply]
      linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]
  have hdual : ∀ x : EuclideanSpace ℝ (Fin 2), dualNorm p x = max |x 0| |x 1| := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine hp.dualNorm_le_iff.mpr fun y hy ↦ ?_
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm (y _)]
      have hy1 : |y 0| + |y 1| ≤ 1 := hy
      calc x 0 * y 0 + x 1 * y 1 ≤ |x 0| * |y 0| + |x 1| * |y 1| :=
            add_le_add ((le_abs_self _).trans_eq (abs_mul _ _))
              ((le_abs_self _).trans_eq (abs_mul _ _))
        _ ≤ max |x 0| |x 1| * |y 0| + max |x 0| |x 1| * |y 1| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
        _ = max |x 0| |x 1| * (|y 0| + |y 1|) := by ring
        _ ≤ max |x 0| |x 1| * 1 := mul_le_mul_of_nonneg_left hy1 (le_max_of_le_left (abs_nonneg _))
        _ = max |x 0| |x 1| := mul_one _
    · refine max_le ?_ ?_
      · let y₀ : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![if 0 ≤ x 0 then (1 : ℝ) else -1, 0]
        have hy₀ : y₀ ∈ normUnitBall p := by
          rw [mem_normUnitBall_iff]; dsimp only [p, y₀]
          split_ifs <;> norm_num
        have hle := hp.le_dualNorm_of_mem_normUnitBall x hy₀
        have hdot : ⟪x, y₀⟫_ℝ = |x 0| := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, y₀, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_mul, add_zero]
          split_ifs with hx0
          · rw [one_mul, abs_of_nonneg hx0]
          · rw [neg_one_mul, abs_of_neg (not_le.mp hx0)]
        rwa [← hdot]
      · let y₁ : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![0, if 0 ≤ x 1 then (1 : ℝ) else -1]
        have hy₁ : y₁ ∈ normUnitBall p := by
          rw [mem_normUnitBall_iff]; dsimp only [p, y₁]
          split_ifs <;> norm_num
        have hle := hp.le_dualNorm_of_mem_normUnitBall x hy₁
        have hdot : ⟪x, y₁⟫_ℝ = |x 1| := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, y₁, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_mul, zero_add]
          split_ifs with hx1
          · rw [one_mul, abs_of_nonneg hx1]
          · rw [neg_one_mul, abs_of_neg (not_le.mp hx1)]
        rwa [← hdot]
  refine ⟨hp, hdual, hp.dualNorm_dualNorm, ⟨WithLp.toLp 2 ![1, 1], ?_⟩, fun h0 ↦ ?_⟩
  · rw [hdual]; simp
  · have hzero := (h0.eq_zero_iff (WithLp.toLp 2 ![(1 : ℝ), 0])).mp rfl
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp at h1

end Witnesses

end PaperLib.NormedSpace

end
