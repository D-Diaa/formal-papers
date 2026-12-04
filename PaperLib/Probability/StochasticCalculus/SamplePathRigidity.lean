/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# Sample-Path Rigidity of Brownian Motion against Finite-Variation Processes

This module establishes classical sample-path rigidity theorems showing that standard real
Brownian motion cannot locally mimic finite-variation behavior, together with almost-sure
nowhere-bounded-variation of Brownian paths. All results are proved unconditionally under
standard Lean axioms:

1. **Nowhere bounded variation
   (`PaperLib.ProbabilityTheory.IsBrownianReal.ae_forall_not_boundedVariationOn_Icc`)**:
   almost every path of a standard real Brownian motion fails to have bounded variation on every
   nondegenerate compact interval `[a, b] ⊆ [0, ∞)`.
2. **Space-time `C^{1,1}` finite-variation rigidity
   (`PaperLib.ProbabilityTheory.IsBrownianReal.spatial_const_of_locallyBoundedVariationOn`)**:
   if `f : ℝ → ℝ → ℝ` is of class `C^{1,1}` in space and time (`IsSpaceTimeC11 f`, which strictly
   weakens the classical `C^{2,1}` hypothesis) and `t ↦ f (B t ω) t` has locally bounded variation
   on `[0, ∞)` almost surely, then `f(x, t)` depends on `t` alone for `t ≥ 0` (`∂_x f ≡ 0` on
   `ℝ × [0, ∞)`).
3. **Zero-measure coincidence with finite-variation processes
   (`PaperLib.ProbabilityTheory.IsBrownianReal.ae_volume_eq_finite_variation_zero`)**:
   for any standard real Brownian motion `B` and any process `A` with almost surely locally
   bounded-variation paths on `[0, ∞)` (no adaptedness or path continuity of `A` is needed), the
   coincidence set `{s ≥ 0 | B s ω = A s ω}` has one-dimensional Lebesgue measure zero almost
   surely.

## Main definitions

* `PaperLib.ProbabilityTheory.IsSpaceTimeC11`: jointly continuous first-order space-time `C^{1,1}`
  regularity for `f : ℝ → ℝ → ℝ`.

## Main results

* `PaperLib.ProbabilityTheory.isSpaceTimeC11_iff`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.differentiable_space`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.continuous_space`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.continuous_deriv_space`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.differentiable_time`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.continuous_time`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.continuous_deriv_time`,
  `PaperLib.ProbabilityTheory.IsSpaceTimeC11.of_contDiff_two`,
  `PaperLib.ProbabilityTheory.isSpaceTimeC11_sq_add`,
  `PaperLib.ProbabilityTheory.not_isSpaceTimeC11_abs`:
  characterization, projection API, `C²` sufficiency, and separation examples for `IsSpaceTimeC11`.
* `PaperLib.ProbabilityTheory.IsBrownianReal.ae_not_boundedVariationOn_Icc`,
  `PaperLib.ProbabilityTheory.IsBrownianReal.ae_forall_not_boundedVariationOn_Icc`:
  almost-sure unbounded variation of Brownian paths on fixed and simultaneously on all
  nondegenerate compact intervals `[a, b] ⊆ [0, ∞)`.
* `PaperLib.ProbabilityTheory.IsBrownianReal.deriv_spatial_eq_zero_of_locallyBoundedVariationOn`,
  `PaperLib.ProbabilityTheory.IsBrownianReal.spatial_const_of_locallyBoundedVariationOn`,
  `PaperLib.ProbabilityTheory.IsBrownianReal.spatial_const_of_contDiff_locallyBoundedVariationOn`:
  vanishing of the spatial derivative and spatial constancy of `C^{1,1}` (and `C²`) functions
  mapping Brownian motion to locally bounded-variation paths.
* `PaperLib.ProbabilityTheory.IsBrownianReal.ae_volume_eq_finite_variation_zero`:
  almost-sure Lebesgue nullity of the coincidence time set of Brownian motion with any process
  whose sample paths have locally bounded variation.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Stochastic
  Modelling and Applied Probability 21, Springer, Berlin, 2005,
  doi:10.1007/978-3-662-10061-5.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd edition, Graduate
  Texts in Mathematics 113, Springer, New York, 1998, doi:10.1007/978-1-4612-0949-2.
* H. Föllmer, *Calcul d'Itô sans probabilités*, in *Séminaire de Probabilités XV*,
  Lecture Notes in Mathematics 850, Springer-Verlag, Berlin, 1981, pp. 143–150,
  doi:10.1007/bfb0088364.
* K. Itô, *On a Formula Concerning Stochastic Differentials*, *Nagoya Mathematical Journal* 3
  (1951), 55–65, doi:10.1017/s0027763000012216.

## Tags

Brownian motion, bounded variation, quadratic variation, sample path rigidity, finite variation
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory Set Finset
open scoped ENNReal NNReal Topology
open _root_.ProbabilityTheory

/-! ### Space-time `C^{1,1}` regularity -/

section SpaceTimeC11

/-- Space-time `C^{1,1}` regularity for a function `f(x, t)` of space `x : ℝ` and time `t : ℝ`:
both first partial derivatives `∂_x f(x, t)` and `∂_t f(x, t)` exist everywhere and are jointly
continuous on `ℝ × ℝ`. Every classical `C^{2,1}` or `C²(ℝ × ℝ)` function satisfies this
predicate. -/
def IsSpaceTimeC11 (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, Differentiable ℝ (fun x ↦ f x t)) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f x p.2) p.1) ∧
    (∀ x, Differentiable ℝ (fun t ↦ f x t)) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f p.1 t) p.2)

/-- Definitional `↔` characterization of `IsSpaceTimeC11`. -/
theorem isSpaceTimeC11_iff {f : ℝ → ℝ → ℝ} :
    IsSpaceTimeC11 f ↔
      (∀ t, Differentiable ℝ (fun x ↦ f x t)) ∧
        Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f x p.2) p.1) ∧
        (∀ x, Differentiable ℝ (fun t ↦ f x t)) ∧
        Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f p.1 t) p.2) := by
  rfl

/-- Every spatial slice `x ↦ f x t` of a space-time `C^{1,1}` function is differentiable on `ℝ`. -/
theorem IsSpaceTimeC11.differentiable_space {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f) (t : ℝ) :
    Differentiable ℝ (fun x ↦ f x t) :=
  hf.1 t

/-- Every spatial slice `x ↦ f x t` of a space-time `C^{1,1}` function is continuous on `ℝ`. -/
theorem IsSpaceTimeC11.continuous_space {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f) (t : ℝ) :
    Continuous (fun x ↦ f x t) :=
  (hf.differentiable_space t).continuous

/-- The spatial partial derivative `(x, t) ↦ ∂_x f(x, t)` of a space-time `C^{1,1}` function is
jointly continuous on `ℝ × ℝ`. -/
theorem IsSpaceTimeC11.continuous_deriv_space {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f x p.2) p.1) :=
  hf.2.1

/-- Every time slice `t ↦ f x t` of a space-time `C^{1,1}` function is differentiable on `ℝ`. -/
theorem IsSpaceTimeC11.differentiable_time {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f) (x : ℝ) :
    Differentiable ℝ (fun t ↦ f x t) :=
  hf.2.2.1 x

/-- Every time slice `t ↦ f x t` of a space-time `C^{1,1}` function is continuous on `ℝ`. -/
theorem IsSpaceTimeC11.continuous_time {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f) (x : ℝ) :
    Continuous (fun t ↦ f x t) :=
  (hf.differentiable_time x).continuous

/-- The temporal partial derivative `(x, t) ↦ ∂_t f(x, t)` of a space-time `C^{1,1}` function is
jointly continuous on `ℝ × ℝ`. -/
theorem IsSpaceTimeC11.continuous_deriv_time {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f p.1 t) p.2) :=
  hf.2.2.2

/-- Every jointly `C²` function `Function.uncurry f : ℝ × ℝ → ℝ` is space-time `C^{1,1}`. -/
theorem IsSpaceTimeC11.of_contDiff_two {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) : IsSpaceTimeC11 f := by
  have hf1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (by norm_num)
  have hdx : ∀ t, Differentiable ℝ (fun x ↦ f x t) := fun t ↦
    (hf1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
  have hdt : ∀ x, Differentiable ℝ (fun t ↦ f x t) := fun x ↦
    (hf1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have hdx_eq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f x p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨x, t⟩
    exact (HasFDerivAt.comp_hasDerivAt x
      ((hf1.differentiable one_ne_zero).differentiableAt (x := (x, t))).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))).deriv
  have hdt_eq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f p.1 t) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨x, t⟩
    exact (HasFDerivAt.comp_hasDerivAt t
      ((hf1.differentiable one_ne_zero).differentiableAt (x := (x, t))).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
  refine ⟨hdx, ?_, hdt, ?_⟩
  · rw [hdx_eq]
    exact ((hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  · rw [hdt_eq]
    exact ((hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- **Positive example for `IsSpaceTimeC11`**: `(x, t) ↦ x ^ 2 + t` is space-time `C^{1,1}` on the
nontrivial space `ℝ`. -/
theorem isSpaceTimeC11_sq_add :
    Nontrivial ℝ ∧ IsSpaceTimeC11 (fun x t : ℝ ↦ x ^ 2 + t) := by
  refine ⟨inferInstance, IsSpaceTimeC11.of_contDiff_two ?_⟩
  change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2)
  exact (contDiff_fst.pow 2).add contDiff_snd

/-- **Negative example for `IsSpaceTimeC11`**: `(x, t) ↦ |x|` fails `IsSpaceTimeC11` because
`x ↦ |x|` is not differentiable at `0`. -/
theorem not_isSpaceTimeC11_abs : ¬ IsSpaceTimeC11 (fun x _ : ℝ ↦ |x|) := by
  intro h
  have hd : HasDerivAt (fun x : ℝ ↦ |x|) (deriv (fun x : ℝ ↦ |x|) 0) 0 :=
    (h.differentiable_space 0 0).hasDerivAt
  have hpos : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Ioi 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).congr (fun x hx ↦ abs_of_pos hx) (by simp)
  have hneg : HasDerivWithinAt (fun x : ℝ ↦ |x|) (-1) (Iio 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Iio 0)).neg.congr (fun x hx ↦ abs_of_neg hx) (by simp)
  have h1 : deriv (fun x : ℝ ↦ |x|) 0 = 1 :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hpos.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have h2 : deriv (fun x : ℝ ↦ |x|) 0 = -1 :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
      (hneg.derivWithin (uniqueDiffWithinAt_Iio 0))
  linarith

end SpaceTimeC11

/-! ### Nowhere bounded variation of Brownian sample paths -/

section NowhereBoundedVariation

/-- For any fixed nondegenerate interval `[a, b]` (`a < b`), almost every sample path of a standard
real Brownian motion fails to have bounded variation on `[a, b]`. -/
theorem IsBrownianReal.ae_not_boundedVariationOn_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ ω ∂P, ¬ BoundedVariationOn (fun t : ℝ ↦ B t.toNNReal ω) (Icc (a : ℝ) (b : ℝ)) := by
  let g (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 :=
    a + (i : ℝ≥0) * ((b - a) / (2 ^ m : ℝ≥0))
  have hg_mono (m : ℕ) : Monotone (g m) := fun i j hij ↦ by
    dsimp only [g]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) a
  have hg_zero (m : ℕ) : g m 0 = a := by simp [g]
  have hg_last (m : ℕ) : g m (Fin.last (2 ^ m)) = b := by
    have h2 : (2 ^ m : ℝ≥0) ≠ 0 := by positivity
    dsimp only [g]
    rw [Fin.val_last, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2,
      add_tsub_cancel_of_le hab.le]
  have hg_mesh (m : ℕ) (i : Fin (2 ^ m)) :
      (g m i.succ : ℝ) - g m i.castSucc ≤ ((b : ℝ) - a) / (2 ^ m : ℝ) := by
    have hstep : (g m i.succ : ℝ) - g m i.castSucc = ((b : ℝ) - a) / (2 ^ m : ℝ) := by
      simp only [g, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
        NNReal.coe_sub hab.le, NNReal.coe_pow, NNReal.coe_ofNat, Fin.val_succ, Fin.val_castSucc,
        Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    exact hstep.le
  have hδ : Tendsto (fun m : ℕ ↦ ((b : ℝ) - a) / (2 ^ m : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_div, mul_zero, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
        ((b : ℝ) - a)
  have hqv_meas := hB.toIsPreBrownianReal.tendstoInMeasure_quadraticSum
    hg_mono hg_zero hg_last hg_mesh hδ
  obtain ⟨φ, hφ, hae_qv⟩ := hqv_meas.exists_seq_tendsto_ae
  filter_upwards [hB.cont, hae_qv] with ω hcont hqv hbv
  have hX_cont : ContinuousOn (fun t : ℝ ↦ B t.toNNReal ω) (Icc (a : ℝ) (b : ℝ)) :=
    (hcont.comp continuous_real_toNNReal).continuousOn
  have hcov_zero := tendsto_covariationSum_self_of_boundedVariationOn hX_cont hbv
    (l := atTop) (τ := fun m i ↦ (g (φ m) i : ℝ))
    (fun m _ _ hij ↦ NNReal.coe_le_coe.mpr (hg_mono (φ m) hij))
    (fun m ↦ by simp [hg_zero (φ m)])
    (fun m ↦ by simp [hg_last (φ m)])
    (fun m i ↦ hg_mesh (φ m) i)
    (hδ.comp hφ.tendsto_atTop)
  have hcov_eq (m : ℕ) :
      covariationSum (fun t : ℝ ↦ B t.toNNReal ω) (fun t : ℝ ↦ B t.toNNReal ω)
        (fun i ↦ (g (φ m) i : ℝ)) =
      TauCeti.Probability.quadraticSum B (g (φ m)) ω := by
    rw [covariationSum_self, TauCeti.Probability.quadraticSum_def]
    simp only [Real.toNNReal_coe]
  simp_rw [hcov_eq] at hcov_zero
  have heq : ((b : ℝ) - a) = 0 := tendsto_nhds_unique hqv hcov_zero
  have hpos : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  linarith

/-- **Almost-sure nowhere bounded variation**: almost every path of a standard real Brownian motion
fails to have bounded variation on EVERY nondegenerate compact interval `[a, b] ⊆ [0, ∞)`. -/
theorem IsBrownianReal.ae_forall_not_boundedVariationOn_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b →
      ¬ BoundedVariationOn (fun t : ℝ ↦ B t.toNNReal ω) (Icc (a : ℝ) (b : ℝ)) := by
  have hrat : ∀ᵐ ω ∂P, ∀ q r : ℚ, (0 : ℝ) ≤ q → (q : ℝ) < r →
      ¬ BoundedVariationOn (fun t : ℝ ↦ B t.toNNReal ω) (Icc (q : ℝ) (r : ℝ)) := by
    refine ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun r ↦ ?_
    by_cases hcond : (0 : ℝ) ≤ q ∧ (q : ℝ) < r
    · have hlt : (⟨(q : ℝ), hcond.1⟩ : ℝ≥0) < ⟨(r : ℝ), hcond.1.trans hcond.2.le⟩ :=
        NNReal.coe_lt_coe.mp hcond.2
      exact (IsBrownianReal.ae_not_boundedVariationOn_Icc hB hlt).mono fun ω hω _ _ ↦ hω
    · exact .of_forall fun _ hq hqr ↦ absurd ⟨hq, hqr⟩ hcond
  filter_upwards [hrat] with ω hω a b hab hbv
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hab)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
  exact hω q r (a.coe_nonneg.trans hq1.le) hr1 (hbv.mono (Icc_subset_Icc hq1.le hr2.le))

end NowhereBoundedVariation

/-! ### Space-time `C^{1,1}` finite-variation rigidity of Brownian motion -/

section FiniteVariationRigidity

private lemma exists_deriv_mul_sub_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x y : ℝ) :
    ∃ ξ ∈ uIcc x y, g y - g x = deriv g ξ * (y - x) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn
      hg.differentiableOn
    exact ⟨ξ, uIoo_subset_uIcc_self (by simpa [uIoo_of_lt hlt] using hξ),
      by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩
  · exact ⟨x, left_mem_uIcc, by simp⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hgt hg.continuous.continuousOn
      hg.differentiableOn
    refine ⟨ξ, uIoo_subset_uIcc_self (by simpa [uIoo_of_gt hgt] using hξ), ?_⟩
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hmul : deriv g ξ * (x - y) = g x - g y := by rw [hslope, div_mul_cancel₀ _ hne]
    linarith

private lemma c11_step_bound {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f)
    {x₀ t₀ δ c M : ℝ}
    (h_dx : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc t₀ (t₀ + δ),
      c ≤ |deriv (fun y ↦ f y t) x|)
    (h_dt : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc t₀ (t₀ + δ),
      |deriv (fun s ↦ f x s) t| ≤ M)
    {x₁ x₂ t₁ t₂ : ℝ}
    (hx₁ : x₁ ∈ Icc (x₀ - δ) (x₀ + δ)) (hx₂ : x₂ ∈ Icc (x₀ - δ) (x₀ + δ))
    (ht₁ : t₁ ∈ Icc t₀ (t₀ + δ)) (ht₂ : t₂ ∈ Icc t₀ (t₀ + δ)) (ht_le : t₁ ≤ t₂) :
    c * |x₂ - x₁| ≤ |f x₂ t₂ - f x₁ t₁| + M * (t₂ - t₁) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_mul_sub_real (hf.differentiable_space t₂) x₁ x₂
  have hξ_Icc : ξ ∈ Icc (x₀ - δ) (x₀ + δ) := uIcc_subset_Icc hx₁ hx₂ hξ_mem
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_mul_sub_real (hf.differentiable_time x₁) t₁ t₂
  have hη_Icc : η ∈ Icc t₀ (t₀ + δ) := uIcc_subset_Icc ht₁ ht₂ hη_mem
  have h1 : c * |x₂ - x₁| ≤ |f x₂ t₂ - f x₁ t₂| := by
    rw [hξ_eq, abs_mul]
    exact mul_le_mul_of_nonneg_right (h_dx ξ hξ_Icc t₂ ht₂) (abs_nonneg _)
  have h2 : |f x₁ t₂ - f x₁ t₁| ≤ M * (t₂ - t₁) := by
    rw [hη_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht_le)]
    exact mul_le_mul_of_nonneg_right (h_dt x₁ hx₁ η hη_Icc) (sub_nonneg.mpr ht_le)
  have h3 : |f x₂ t₂ - f x₁ t₂| ≤ |f x₂ t₂ - f x₁ t₁| + |f x₁ t₂ - f x₁ t₁| := by
    have : f x₂ t₂ - f x₁ t₂ = (f x₂ t₂ - f x₁ t₁) - (f x₁ t₂ - f x₁ t₁) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

private lemma boundedVariationOn_of_comp_locallyBoundedVariationOn
    {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f)
    {x₀ t₀ δ τ c M : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (hτδ : τ ≤ δ) (hc : 0 < c)
    (h_dx : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc t₀ (t₀ + δ),
      c ≤ |deriv (fun y ↦ f y t) x|)
    (h_dt : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc t₀ (t₀ + δ),
      |deriv (fun s ↦ f x s) t| ≤ M)
    {b : ℝ → ℝ}
    (hb_mem : ∀ s ∈ Icc t₀ (t₀ + τ), b s ∈ Icc (x₀ - δ) (x₀ + δ))
    (hX_bv : LocallyBoundedVariationOn (fun t ↦ f (b t) t) (Ici 0)) :
    BoundedVariationOn b (Icc t₀ (t₀ + τ)) := by
  let X : ℝ → ℝ := fun t ↦ f (b t) t
  have hIcc_sub : Icc t₀ (t₀ + τ) ⊆ Ici 0 ∩ Icc t₀ (t₀ + τ) :=
    fun _ hs ↦ ⟨ht₀.trans hs.1, hs⟩
  have h_bv : BoundedVariationOn X (Icc t₀ (t₀ + τ)) :=
    (hX_bv t₀ (t₀ + τ) ht₀ (add_nonneg ht₀ hτ.le)).mono hIcc_sub
  let V : ℝ := (eVariationOn X (Icc t₀ (t₀ + τ))).toReal
  have hbound : eVariationOn b (Icc t₀ (t₀ + τ)) ≤ ENNReal.ofReal ((V + M * τ) / c) := by
    rw [eVariationOn]
    refine iSup_le fun ⟨m, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
    have h_var_sum : ∑ i ∈ range m, |X (u (i + 1)) - X (u i)| ≤ V := by
      have h_edist := eVariationOn.sum_le (f := X) (n := m) hu_mono hu_mem
      have h_ofReal : ENNReal.ofReal (∑ i ∈ range m, |X (u (i + 1)) - X (u i)|) ≤
          eVariationOn X (Icc t₀ (t₀ + τ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        refine (le_of_eq (sum_congr rfl fun i _ ↦ ?_)).trans h_edist
        rw [edist_dist, Real.dist_eq]
      have h_toReal := ENNReal.toReal_mono h_bv h_ofReal
      rwa [ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ abs_nonneg _)] at h_toReal
    have h_step : ∀ i ∈ range m,
        c * |b (u (i + 1)) - b (u i)| ≤ |X (u (i + 1)) - X (u i)| + M * (u (i + 1) - u i) := by
      intro i _
      have ht_sub : Icc t₀ (t₀ + τ) ⊆ Icc t₀ (t₀ + δ) := Icc_subset_Icc le_rfl (by linarith)
      exact c11_step_bound hf h_dx h_dt (hb_mem _ (hu_mem i)) (hb_mem _ (hu_mem (i + 1)))
        (ht_sub (hu_mem i)) (ht_sub (hu_mem (i + 1))) (hu_mono (Nat.le_succ i))
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans
      (h_dt x₀ ⟨by linarith, by linarith⟩ t₀ ⟨le_rfl, by linarith⟩)
    have h_sum_step : c * (∑ i ∈ range m, |b (u (i + 1)) - b (u i)|) ≤ V + M * τ := by
      rw [mul_sum]
      calc ∑ i ∈ range m, c * |b (u (i + 1)) - b (u i)|
        _ ≤ ∑ i ∈ range m, (|X (u (i + 1)) - X (u i)| + M * (u (i + 1) - u i)) :=
          sum_le_sum h_step
        _ = (∑ i ∈ range m, |X (u (i + 1)) - X (u i)|) +
            M * (∑ i ∈ range m, (u (i + 1) - u i)) := by
          rw [sum_add_distrib, ← mul_sum]
        _ = (∑ i ∈ range m, |X (u (i + 1)) - X (u i)|) + M * (u m - u 0) := by
          rw [sum_range_sub u m]
        _ ≤ V + M * τ := by
          have hum : u m - u 0 ≤ τ := by linarith [(hu_mem m).2, (hu_mem 0).1]
          nlinarith
    have h_real : ∑ i ∈ range m, |b (u (i + 1)) - b (u i)| ≤ (V + M * τ) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    calc ∑ i ∈ range m, edist (b (u (i + 1))) (b (u i))
      _ = ENNReal.ofReal (∑ i ∈ range m, |b (u (i + 1)) - b (u i)|) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        exact sum_congr rfl fun i _ ↦ by rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal ((V + M * τ) / c) := ENNReal.ofReal_le_ofReal h_real
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound

private lemma exists_box_bounds_of_deriv_ne_zero {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f)
    {x₀ t₀ : ℝ} (hne : deriv (fun y ↦ f y t₀) x₀ ≠ 0) :
    ∃ (δ c M : ℝ), 0 < δ ∧ 0 < c ∧ 0 ≤ M ∧
      (∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc t₀ (t₀ + δ),
        c ≤ |deriv (fun y ↦ f y t) x|) ∧
      (∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ∀ t ∈ Icc t₀ (t₀ + δ),
        |deriv (fun s ↦ f x s) t| ≤ M) := by
  let c : ℝ := |deriv (fun y ↦ f y t₀) x₀| / 2
  have hc : 0 < c := div_pos (abs_pos.mpr hne) zero_lt_two
  let M : ℝ := |deriv (fun s ↦ f x₀ s) t₀| + 1
  have hM : 0 ≤ M := by positivity
  have h_ev_dx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), c < |deriv (fun x ↦ f x p.2) p.1| := by
    have hmem : c < |deriv (fun y ↦ f y t₀) x₀| := by dsimp only [c]; linarith [abs_pos.mpr hne]
    exact hf.continuous_deriv_space.abs.continuousAt.eventually (isOpen_Ioi.mem_nhds hmem)
  have h_ev_dt : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), |deriv (fun t ↦ f p.1 t) p.2| < M := by
    have hmem : |deriv (fun s ↦ f x₀ s) t₀| < M := by dsimp only [M]; linarith
    exact (hf.continuous_deriv_time.abs.continuousAt (x := (x₀, t₀))).eventually
      (isOpen_Iio.mem_nhds hmem)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h_ev_dx.and h_ev_dt)
  have hbox {x t : ℝ} (hx : x ∈ Icc (x₀ - r / 2) (x₀ + r / 2))
      (ht : t ∈ Icc t₀ (t₀ + r / 2)) : dist (x, t) (x₀, t₀) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_lt_iff, abs_sub_lt_iff]
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  exact ⟨r / 2, c, M, half_pos hr_pos, hc, hM,
    fun _ hx _ ht ↦ (hr (hbox hx ht)).1.le,
    fun _ hx _ ht ↦ (hr (hbox hx ht)).2.le⟩

/-- **Spatial derivative vanishing under locally bounded variation**: if `B` is a standard real
Brownian motion, `f` is space-time `C^{1,1}`, and `t ↦ f (B t.toNNReal ω) t` has locally bounded
variation on `[0, ∞)` almost surely, then `∂_x f(x, t) = 0` for all `t ≥ 0` and `x : ℝ`. -/
theorem IsBrownianReal.deriv_spatial_eq_zero_of_locallyBoundedVariationOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f)
    (hX : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t : ℝ ↦ f (B t.toNNReal ω) t) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    deriv (fun y ↦ f y t) x = 0 := by
  have hpos : ∀ {t₀ : ℝ}, 0 < t₀ → ∀ x₀ : ℝ, deriv (fun y ↦ f y t₀) x₀ = 0 := by
    intro t₀ ht₀ x₀
    by_contra hne
    obtain ⟨δ, c, M, hδ, hc, _, h_dx, h_dt⟩ := exists_box_bounds_of_deriv_ne_zero hf hne
    let t₀' : ℝ≥0 := ⟨t₀, ht₀.le⟩
    have h_not_Ioo : ∀ᵐ ω ∂P, B t₀' ω ∉ Ioo (x₀ - δ) (x₀ + δ) := by
      filter_upwards [hB.cont, hX, IsBrownianReal.ae_forall_not_boundedVariationOn_Icc hB] with
        ω hcont hbv hnbv hmem
      have hB_cont : Continuous (fun s : ℝ ↦ B s.toNNReal ω) :=
        hcont.comp continuous_real_toNNReal
      have hmem' : (fun s : ℝ ↦ B s.toNNReal ω) t₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := by
        have ht0 : t₀.toNNReal = t₀' := NNReal.eq (Real.coe_toNNReal t₀ ht₀.le)
        simpa [ht0] using hmem
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
        (hB_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds hmem'))
      let τ : ℝ := min δ (r / 2)
      have hτ_pos : 0 < τ := lt_min hδ (half_pos hr_pos)
      have hτ_le_δ : τ ≤ δ := min_le_left _ _
      have hb_trap : ∀ s ∈ Icc t₀ (t₀ + τ), B s.toNNReal ω ∈ Icc (x₀ - δ) (x₀ + δ) := by
        intro s hs
        have hdist : dist s t₀ < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2, min_le_right δ (r / 2)]
        exact Ioo_subset_Icc_self (hr hdist)
      have hbv_B : BoundedVariationOn (fun s : ℝ ↦ B s.toNNReal ω) (Icc t₀ (t₀ + τ)) :=
        boundedVariationOn_of_comp_locallyBoundedVariationOn hf ht₀.le hτ_pos hτ_le_δ hc
          h_dx h_dt hb_trap hbv
      let b' : ℝ≥0 := ⟨t₀ + τ, add_nonneg ht₀.le hτ_pos.le⟩
      have hlt : t₀' < b' := by
        rw [← NNReal.coe_lt_coe]
        change t₀ < t₀ + τ
        linarith
      exact hnbv t₀' b' hlt hbv_B
    have h_meas_zero : P {ω | B t₀' ω ∈ Ioo (x₀ - δ) (x₀ + δ)} = 0 := by
      simpa only [Set.compl_ofPred, not_not] using ae_iff.mp h_not_Ioo
    have hlaw := hB.hasLaw_eval t₀'
    have h_gauss_zero : gaussianReal 0 t₀' (Ioo (x₀ - δ) (x₀ + δ)) = 0 := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioo]
      exact h_meas_zero
    have ht₀'_ne : t₀' ≠ 0 := by
      intro h0
      have : t₀ = 0 := congrArg NNReal.toReal h0
      linarith
    have hvol_zero : volume (Ioo (x₀ - δ) (x₀ + δ)) = 0 :=
      gaussianReal_absolutelyContinuous' 0 ht₀'_ne h_gauss_zero
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol_zero
    linarith
  by_contra hne
  obtain ⟨δ, c, _, hδ, hc, _, h_dx, _⟩ := exists_box_bounds_of_deriv_ne_zero hf hne
  have hzero := hpos (by linarith : 0 < t + δ) x
  have hge := h_dx x ⟨by linarith, by linarith⟩ (t + δ) ⟨by linarith, le_rfl⟩
  rw [hzero, abs_zero] at hge
  linarith

/-- **Klebaner space-time finite-variation rigidity of Brownian motion**: if `B` is a standard real
Brownian motion, `f : ℝ → ℝ → ℝ` is space-time `C^{1,1}` (in particular, `C^{2,1}` or `C²`), and
`t ↦ f (B t.toNNReal ω) t` has locally bounded variation on `[0, ∞)` almost surely, then `f(x, t)`
is a function of `t` alone for all `t ≥ 0`. -/
theorem IsBrownianReal.spatial_const_of_locallyBoundedVariationOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {f : ℝ → ℝ → ℝ} (hf : IsSpaceTimeC11 f)
    (hX : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t : ℝ ↦ f (B t.toNNReal ω) t) (Ici 0)) :
    ∃ g : ℝ → ℝ, ∀ t ≥ 0, ∀ x : ℝ, f x t = g t := by
  refine ⟨fun t ↦ f 0 t, fun t ht x ↦ ?_⟩
  obtain ⟨ξ, _, hmvt⟩ := exists_deriv_mul_sub_real (hf.differentiable_space t) 0 x
  rw [IsBrownianReal.deriv_spatial_eq_zero_of_locallyBoundedVariationOn hB hf hX ht ξ,
    zero_mul] at hmvt
  linarith

/-- Jointly `C²(ℝ × ℝ)` specialization of `spatial_const_of_locallyBoundedVariationOn`. -/
theorem IsBrownianReal.spatial_const_of_contDiff_locallyBoundedVariationOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hX : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t : ℝ ↦ f (B t.toNNReal ω) t) (Ici 0)) :
    ∃ g : ℝ → ℝ, ∀ t ≥ 0, ∀ x : ℝ, f x t = g t :=
  IsBrownianReal.spatial_const_of_locallyBoundedVariationOn hB
    (IsSpaceTimeC11.of_contDiff_two hf) hX

end FiniteVariationRigidity

/-! ### Zero-measure coincidence of Brownian motion with finite-variation processes -/

section FiniteVariationCoincidence

private lemma locallyBoundedVariationOn_comp_toNNReal {g : ℝ≥0 → ℝ}
    (hg : LocallyBoundedVariationOn g univ) :
    LocallyBoundedVariationOn (fun s : ℝ ↦ g s.toNNReal) univ := by
  intro a b _ _
  have hle : eVariationOn (fun s : ℝ ↦ g s.toNNReal) (Icc a b) ≤
      eVariationOn g (Icc a.toNNReal b.toNNReal) := by
    rw [eVariationOn]
    refine iSup_le fun ⟨m, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
    have hu'_mono : Monotone (fun i ↦ (u i).toNNReal) :=
      fun _ _ hij ↦ Real.toNNReal_mono (hu_mono hij)
    have hu'_mem : ∀ i, (u i).toNNReal ∈ Icc a.toNNReal b.toNNReal :=
      fun i ↦ ⟨Real.toNNReal_mono (hu_mem i).1, Real.toNNReal_mono (hu_mem i).2⟩
    exact eVariationOn.sum_le (f := g) (n := m) hu'_mono hu'_mem
  have hfin : BoundedVariationOn g (Icc a.toNNReal b.toNNReal) := by
    simpa only [univ_inter] using hg a.toNNReal b.toNNReal (mem_univ _) (mem_univ _)
  exact ne_top_of_le_ne_top hfin (by simpa only [univ_inter] using hle)

private lemma exists_lip_bound_of_differentiableAt {g : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) :
    ∃ M N : ℕ, ∀ t : ℝ, |t - s| ≤ 1 / (N + 1 : ℝ) → |g t - g s| ≤ (M : ℝ) * |t - s| := by
  have hlim : Tendsto (fun t ↦ (g t - g s) / (t - s)) (𝓝[≠] s) (𝓝 (deriv g s)) :=
    hg.hasDerivAt.tendsto_slope.congr fun t ↦ slope_def_field g s t
  obtain ⟨M, hM⟩ := exists_nat_ge (|deriv g s| + 1)
  have hball : ∀ᶠ t in 𝓝[≠] s, |(g t - g s) / (t - s)| < (M : ℝ) := by
    filter_upwards [(continuous_abs.continuousAt.tendsto.comp hlim).eventually
      (Iio_mem_nhds (lt_of_lt_of_le (lt_add_one _) hM))] with t ht
    exact ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδ_pos, hδ⟩ := hball
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hinv_lt : 1 / ((N : ℝ) + 1) < δ := by
    have h1 : 1 / δ < (N : ℝ) + 1 := hN.trans (lt_add_one _)
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  refine ⟨M, N, fun t ht ↦ ?_⟩
  rcases eq_or_ne t s with rfl | hne
  · simp
  · have hlt : |t - s| < δ := ht.trans_lt hinv_lt
    have hq := hδ (by simpa [Real.dist_eq] using hlt) hne
    rw [abs_div] at hq
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp hq.le

private lemma ennreal_sq_sum_le (n : ℕ) (a : ℕ → ℝ≥0∞) :
    (∑ i ∈ range n, a i) ^ 2 ≤ (n : ℝ≥0∞) * ∑ i ∈ range n, a i ^ 2 := by
  by_cases htop : ∃ i ∈ range n, a i = ⊤
  · obtain ⟨i₀, hi₀, ha₀⟩ := htop
    have h_ne : n ≠ 0 := fun h0 ↦ by simp [h0] at hi₀
    have hsum_top : ∑ i ∈ range n, a i ^ 2 = ⊤ :=
      top_unique (le_trans (by simp [ha₀]) (single_le_sum (fun _ _ ↦ zero_le) hi₀))
    rw [hsum_top, ENNReal.mul_top (Nat.cast_ne_zero.mpr h_ne)]
    exact le_top
  · push Not at htop
    have h_eq : ∀ i ∈ range n, a i = ENNReal.ofReal (a i).toReal :=
      fun i hi ↦ (ENNReal.ofReal_toReal (htop i hi)).symm
    have hsum_eq : ∑ i ∈ range n, a i = ENNReal.ofReal (∑ i ∈ range n, (a i).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      exact sum_congr rfl h_eq
    have hsq_eq : ∑ i ∈ range n, a i ^ 2 =
        ENNReal.ofReal (∑ i ∈ range n, (a i).toReal ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i hi)]
    rw [hsum_eq, hsq_eq, ← ENNReal.ofReal_pow (sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun _ ↦ (1 : ℝ)) (fun i ↦ (a i).toReal)
    simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using hcs

private lemma volume_prod_diag_eq_zero :
    (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hm]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr (.of_forall fun x ↦ ?_)
  have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y; simp [eq_comm]
  simp [hpre]

private lemma volume_sq_le_prod_of_subgrid (T K : ℕ) (hK : 0 < K) {S : Set ℝ}
    (hS : S ⊆ Ico (0 : ℝ) (T : ℝ)) :
    (volume S) ^ 2 ≤ ((K * T : ℕ) : ℝ≥0∞) *
      (volume.prod volume)
        {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ |p.2 - p.1| ≤ 1 / (K : ℝ)} := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let I : ℕ → Set ℝ := fun j ↦ Ico ((j : ℝ) / K) (((j + 1 : ℕ) : ℝ) / K)
  have hS_cov : S ⊆ ⋃ j ∈ range (K * T), (I j ∩ S) := by
    intro x hx
    have hxT := hS hx
    have hxK_nn : 0 ≤ x * K := mul_nonneg hxT.1 hK_pos.le
    let j := Nat.floor (x * K)
    have hj_lt : j < K * T := by
      rw [Nat.floor_lt hxK_nn]; push_cast; nlinarith [hxT.2]
    refine mem_biUnion (mem_range.mpr hj_lt) ⟨⟨?_, ?_⟩, hx⟩
    · rw [div_le_iff₀ hK_pos]; exact Nat.floor_le hxK_nn
    · rw [lt_div_iff₀ hK_pos]; push_cast; exact Nat.lt_floor_add_one (x * K)
  have h_vol_le : volume S ≤ ∑ j ∈ range (K * T), volume (I j ∩ S) :=
    (measure_mono hS_cov).trans (measure_biUnion_finset_le _ _)
  have h_sq_le : (volume S) ^ 2 ≤ ((K * T : ℕ) : ℝ≥0∞) *
      ∑ j ∈ range (K * T), (volume (I j ∩ S)) ^ 2 :=
    (pow_le_pow_left' h_vol_le 2).trans (ennreal_sq_sum_le (K * T) fun j ↦ volume (I j ∩ S))
  let ν : Measure (ℝ × ℝ) := (volume.prod volume).restrict (S ×ˢ S)
  let B : ℕ → Set (ℝ × ℝ) := fun j ↦ I j ×ˢ I j
  have hB_meas (j : ℕ) : MeasurableSet (B j) := measurableSet_Ico.prod measurableSet_Ico
  have hB_disj : PairwiseDisjoint (↑(range (K * T)) : Set ℕ) B := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : ((i + 1 : ℕ) : ℝ) / K ≤ (j : ℝ) / K := by gcongr; exact_mod_cast hlt
      exact absurd (hx1.2.trans_le (h1.trans hx2.1)) (lt_irrefl x)
    · have h1 : ((j + 1 : ℕ) : ℝ) / K ≤ (i : ℝ) / K := by gcongr; exact_mod_cast hgt
      exact absurd (hx2.2.trans_le (h1.trans hx1.1)) (lt_irrefl x)
  have h_sum_eq : ∑ j ∈ Finset.range (K * T), (volume (I j ∩ S)) ^ 2 =
      (volume.prod volume) ((⋃ j ∈ Finset.range (K * T), B j) ∩ (S ×ˢ S)) := by
    have h_term (j : ℕ) : (volume (I j ∩ S)) ^ 2 = ν (B j) := by
      rw [sq, ← Measure.prod_prod, Measure.restrict_apply (hB_meas j)]
      congr 1; ext ⟨x, y⟩; simp only [B, mem_inter_iff, mem_prod]; tauto
    simp_rw [h_term]
    rw [← measure_biUnion_finset hB_disj (fun j _ ↦ hB_meas j)]
    exact Measure.restrict_apply (Finset.measurableSet_biUnion _ fun j _ ↦ hB_meas j)
  have h_sub_diag : ((⋃ j ∈ range (K * T), B j) ∩ (S ×ˢ S)) ⊆
      {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ |p.2 - p.1| ≤ 1 / (K : ℝ)} ∪
      {p : ℝ × ℝ | p.1 = p.2} := by
    rintro ⟨x, y⟩ ⟨hB_mem, hxS, hyS⟩
    by_cases hxy : x = y
    · exact Or.inr hxy
    · refine Or.inl ⟨hxS, hyS, hxy, ?_⟩
      obtain ⟨j, _, hxI, hyI⟩ := mem_iUnion₂.mp hB_mem
      have hlen : (((j + 1 : ℕ) : ℝ) / K) - (j : ℝ) / K = 1 / K := by push_cast; ring
      exact abs_le.mpr ⟨by linarith [hxI.2, hyI.1, hlen], by linarith [hyI.2, hxI.1, hlen]⟩
  have h_prod_le : (volume.prod volume) ((⋃ j ∈ Finset.range (K * T), B j) ∩ (S ×ˢ S)) ≤
      (volume.prod volume)
        {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ |p.2 - p.1| ≤ 1 / (K : ℝ)} := by
    calc (volume.prod volume) ((⋃ j ∈ Finset.range (K * T), B j) ∩ (S ×ˢ S))
      _ ≤ (volume.prod volume)
          ({p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ |p.2 - p.1| ≤ 1 / (K : ℝ)} ∪
            {p : ℝ × ℝ | p.1 = p.2}) := measure_mono h_sub_diag
      _ ≤ _ + (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} := measure_union_le _ _
      _ = _ := by rw [volume_prod_diag_eq_zero, add_zero]
  exact h_sq_le.trans (by rw [h_sum_eq]; exact mul_le_mul_right h_prod_le _)

private def stripSet (T K : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) (T : ℝ) ∧ p.2 ∈ Ico (0 : ℝ) (T : ℝ) ∧
    p.1 ≠ p.2 ∧ |p.2 - p.1| ≤ 1 / (K : ℝ)}

private lemma measurableSet_stripSet (T K : ℕ) : MeasurableSet (stripSet T K) :=
  (measurableSet_Ico.preimage measurable_fst).inter
    ((measurableSet_Ico.preimage measurable_snd).inter
      ((measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
        (measurableSet_le (measurable_snd.sub measurable_fst).norm measurable_const)))

private lemma volume_prod_stripSet_le (T K : ℕ) :
    (volume.prod volume) (stripSet T K) ≤ ENNReal.ofReal (2 * (T : ℝ) / (K : ℝ)) := by
  rw [Measure.prod_apply (measurableSet_stripSet T K)]
  calc ∫⁻ s, volume (Prod.mk s ⁻¹' stripSet T K) ∂volume
    _ ≤ ∫⁻ s in Ico (0 : ℝ) (T : ℝ), ENNReal.ofReal (2 / (K : ℝ)) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Ico (0 : ℝ) (T : ℝ)
      · rw [indicator_of_mem hs]
        have hsub : Prod.mk s ⁻¹' stripSet T K ⊆ Icc (s - 1 / (K : ℝ)) (s + 1 / (K : ℝ)) := by
          intro t ht
          have hdiff := abs_le.mp ht.2.2.2
          exact ⟨by linarith, by linarith⟩
        refine (measure_mono hsub).trans ?_
        rw [Real.volume_Icc]
        exact le_of_eq (by congr 1; ring)
      · rw [indicator_of_notMem hs]
        have hempty : Prod.mk s ⁻¹' stripSet T K = ∅ := by
          ext t; simp only [Set.mem_preimage, stripSet, mem_empty_iff_false, iff_false]
          exact fun h ↦ hs h.1
        rw [hempty, measure_empty]
    _ = ENNReal.ofReal (2 / (K : ℝ)) * volume (Ico (0 : ℝ) (T : ℝ)) := setLIntegral_const _ _
    _ = ENNReal.ofReal (2 * (T : ℝ) / (K : ℝ)) := by
      rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

private lemma gaussianReal_Icc_le (v : ℝ≥0) (hv : v ≠ 0) (r : ℝ) :
    gaussianReal 0 v (Icc (-r) r) ≤ ENNReal.ofReal (2 * r / Real.sqrt v) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  rw [gaussianReal_apply 0 hv]
  have hpdf_le (x : ℝ) : gaussianPDF 0 v x ≤ ENNReal.ofReal ((Real.sqrt v)⁻¹) := by
    rw [gaussianPDF_def, gaussianPDFReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hsqrt : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ (Real.sqrt v)⁻¹ :=
      inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three, hv_pos]))
    calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
      _ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 := by gcongr
      _ ≤ (Real.sqrt v)⁻¹ := by simpa using hsqrt
  calc ∫⁻ x in Icc (-r) r, gaussianPDF 0 v x
    _ ≤ ∫⁻ _ in Icc (-r) r, ENNReal.ofReal ((Real.sqrt v)⁻¹) := lintegral_mono hpdf_le
    _ = ENNReal.ofReal ((Real.sqrt v)⁻¹) * ENNReal.ofReal (2 * r) := by
      rw [setLIntegral_const, Real.volume_Icc, show r - -r = 2 * r by ring]
    _ = ENNReal.ofReal (2 * r / Real.sqrt v) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

private lemma measurable_comp_nat_prod {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} {g : ℝ≥0 → ℕ} (hf : ∀ k, Measurable (f k)) (hg : Measurable g) :
    Measurable (fun p : ℝ≥0 × Ω ↦ f (g p.1) p.2) :=
  (measurable_from_prod_countable_right (f := fun r : ℕ × Ω ↦ f r.1 r.2) hf).comp
    ((hg.comp measurable_fst).prodMk measurable_snd)

private lemma exists_jointlyMeasurable_indist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ B' : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry B') ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B' t ω = B t ω := by
  let q (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 ^ n : ℝ≥0)
  let B₀ (n k : ℕ) : Ω → ℝ := (hB.aemeasurable (q n k)).mk (B (q n k))
  have hB₀_meas (n k : ℕ) : Measurable (B₀ n k) := (hB.aemeasurable (q n k)).measurable_mk
  have hB₀_ae (n k : ℕ) : B₀ n k =ᵐ[P] B (q n k) := (hB.aemeasurable (q n k)).ae_eq_mk.symm
  let idx (n : ℕ) (t : ℝ≥0) : ℕ := Nat.floor ((t : ℝ) * (2 ^ n : ℝ))
  have hidx_meas (n : ℕ) : Measurable (idx n) := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : idx n ⁻¹' {k} =
        {t : ℝ≥0 | (k : ℝ) ≤ (t : ℝ) * (2 ^ n : ℝ) ∧ (t : ℝ) * (2 ^ n : ℝ) < (k : ℝ) + 1} := by
      ext t
      simp only [Set.mem_preimage, mem_singleton_iff, idx, mem_ofPred_eq]
      exact Nat.floor_eq_iff (by positivity)
    rw [hpre]
    have hm : Measurable (fun t : ℝ≥0 ↦ (t : ℝ) * (2 ^ n : ℝ)) :=
      NNReal.continuous_coe.measurable.mul_const _
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  let approx (n : ℕ) (p : ℝ≥0 × Ω) : ℝ := B₀ n (idx n p.1) p.2
  have happrox_meas (n : ℕ) : Measurable (approx n) :=
    measurable_comp_nat_prod (hB₀_meas n) (hidx_meas n)
  let B' (t : ℝ≥0) (ω : Ω) : ℝ :=
    (limsup (fun n : ℕ ↦ (approx n (t, ω) : EReal)) atTop).toReal
  have hB'_meas : Measurable (Function.uncurry B') := by
    have hls : Measurable (fun p : ℝ≥0 × Ω ↦
        limsup (fun n : ℕ ↦ (approx n p : EReal)) atTop) :=
      Measurable.limsup fun n ↦ continuous_coe_real_ereal.measurable.comp (happrox_meas n)
    exact hls.ereal_toReal
  have hq_lim (t : ℝ≥0) : Tendsto (fun n : ℕ ↦ q n (idx n t)) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hlo (n : ℕ) : (t : ℝ) - (1 / 2 : ℝ) ^ n ≤ ((q n (idx n t) : ℝ≥0) : ℝ) := by
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hlt := Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)
      simp only [q, idx, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
      linarith
    have hhi (n : ℕ) : ((q n (idx n t) : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      simp only [q, idx, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      exact (div_le_iff₀ h2).mpr (Nat.floor_le (by positivity))
    have hpow : Tendsto (fun n : ℕ ↦ (t : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds hlo hhi
  refine ⟨B', hB'_meas, ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ n k : ℕ, B₀ n k ω = B (q n k) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hB₀_ae n k
  filter_upwards [hB.cont, hae_all] with ω hcont hall t
  have hlim_real : Tendsto (fun n : ℕ ↦ approx n (t, ω)) atTop (𝓝 (B t ω)) := by
    have hrew : (fun n : ℕ ↦ approx n (t, ω)) = fun n : ℕ ↦ B (q n (idx n t)) ω :=
      funext fun n ↦ hall n (idx n t)
    rw [hrew]
    exact (hcont.tendsto t).comp (hq_lim t)
  have hlim_ereal : Tendsto (fun n : ℕ ↦ (approx n (t, ω) : EReal)) atTop (𝓝 (B t ω : EReal)) :=
    (continuous_coe_real_ereal.tendsto (B t ω)).comp hlim_real
  simp [B', hlim_ereal.limsup_eq]

private lemma ae_liminf_badPairs_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B B' : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB'_meas : Measurable (Function.uncurry B'))
    (hB'_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B' t ω = B t ω) (T M : ℕ) :
    ∀ᵐ ω ∂P, liminf (fun K : ℕ ↦ ((K * T : ℕ) : ℝ≥0∞) *
      (volume.prod volume) (Prod.mk ω ⁻¹' {q : Ω × (ℝ × ℝ) | q.2 ∈ stripSet T K ∧
        |B' q.2.2.toNNReal q.1 - B' q.2.1.toNNReal q.1| ≤ (M : ℝ) * |q.2.2 - q.2.1|}))
      atTop = 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let bad (K : ℕ) : Set (Ω × (ℝ × ℝ)) :=
    {q : Ω × (ℝ × ℝ) | q.2 ∈ stripSet T K ∧
      |B' q.2.2.toNNReal q.1 - B' q.2.1.toNNReal q.1| ≤ (M : ℝ) * |q.2.2 - q.2.1|}
  have hbad_meas (K : ℕ) : MeasurableSet (bad K) := by
    have h1 : Measurable (fun q : Ω × (ℝ × ℝ) ↦ B' q.2.1.toNNReal q.1) :=
      hB'_meas.comp ((measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd)).prodMk
        measurable_fst)
    have h2 : Measurable (fun q : Ω × (ℝ × ℝ) ↦ B' q.2.2.toNNReal q.1) :=
      hB'_meas.comp ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_snd)).prodMk
        measurable_fst)
    have hdiff : Measurable (fun q : Ω × (ℝ × ℝ) ↦ (M : ℝ) * |q.2.2 - q.2.1|) :=
      measurable_const.mul
        ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)).norm
    exact ((measurableSet_stripSet T K).preimage measurable_snd).inter
      (measurableSet_le (h2.sub h1).norm hdiff)
  have hprob_lt (K : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s < t)
      (hdiff : t - s ≤ 1 / (K : ℝ)) :
      P {ω | |B' t.toNNReal ω - B' s.toNNReal ω| ≤ (M : ℝ) * (t - s)} ≤
        ENNReal.ofReal (2 * (M : ℝ) * Real.sqrt (1 / (K : ℝ))) := by
    let s' := s.toNNReal
    let t' := t.toNNReal
    have hst' : s' < t' := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]; exact hst
    have hv_ne : t' - s' ≠ 0 := (tsub_pos_iff_lt.mpr hst').ne'
    have hv_coe : ((t' - s' : ℝ≥0) : ℝ) = t - s := by
      rw [NNReal.coe_sub hst'.le, Real.coe_toNNReal t ht, Real.coe_toNNReal s hs]
    have hlaw : HasLaw (fun ω ↦ B' t' ω - B' s' ω) (gaussianReal 0 (t' - s')) P :=
      (hB.toIsPreBrownianReal.hasLaw_sub_of_le hst'.le).congr
        (hB'_ae.mono fun ω hω ↦ by simp [hω t', hω s'])
    let r : ℝ := (M : ℝ) * (t - s)
    have hset : {ω | |B' t' ω - B' s' ω| ≤ r} = (fun ω ↦ B' t' ω - B' s' ω) ⁻¹' Icc (-r) r := by
      ext ω; simp [abs_le]
    rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc, hlaw.map_eq]
    refine (gaussianReal_Icc_le (t' - s') hv_ne r).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hv_coe]
    have h_eq : 2 * ((M : ℝ) * (t - s)) / Real.sqrt (t - s) =
        2 * (M : ℝ) * Real.sqrt (t - s) := by
      rw [show 2 * ((M : ℝ) * (t - s)) / Real.sqrt (t - s) =
          2 * (M : ℝ) * ((t - s) / Real.sqrt (t - s)) by ring, Real.div_sqrt]
    rw [h_eq]; gcongr
  have hlint_le (K : ℕ) : ∫⁻ ω, (volume.prod volume) (Prod.mk ω ⁻¹' bad K) ∂P ≤
      ENNReal.ofReal (4 * (M : ℝ) * (T : ℝ) / (K : ℝ) * Real.sqrt (1 / (K : ℝ))) := by
    rw [← Measure.prod_apply (hbad_meas K), Measure.prod_apply_symm (hbad_meas K)]
    calc ∫⁻ p, P ((fun ω ↦ (ω, p)) ⁻¹' bad K) ∂(volume.prod volume)
      _ ≤ ∫⁻ p in stripSet T K, ENNReal.ofReal (2 * (M : ℝ) * Real.sqrt (1 / (K : ℝ)))
          ∂(volume.prod volume) := by
        rw [← lintegral_indicator (measurableSet_stripSet T K)]
        refine lintegral_mono fun p ↦ ?_
        by_cases hp : p ∈ stripSet T K
        · rw [indicator_of_mem hp]
          have hpre : (fun ω ↦ (ω, p)) ⁻¹' bad K =
              {ω | |B' p.2.toNNReal ω - B' p.1.toNNReal ω| ≤ (M : ℝ) * |p.2 - p.1|} := by
            ext ω; simp [bad, hp]
          rw [hpre]
          rcases lt_or_gt_of_ne hp.2.2.1 with hlt | hgt
          · have habs : |p.2 - p.1| = p.2 - p.1 := abs_of_pos (sub_pos.mpr hlt)
            rw [habs]
            exact hprob_lt K hp.1.1 hp.2.1.1 hlt (habs ▸ hp.2.2.2)
          · have habs : |p.2 - p.1| = p.1 - p.2 := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
            have hswap : {ω | |B' p.2.toNNReal ω - B' p.1.toNNReal ω| ≤ (M : ℝ) * |p.2 - p.1|} =
                {ω | |B' p.1.toNNReal ω - B' p.2.toNNReal ω| ≤ (M : ℝ) * (p.1 - p.2)} := by
              ext ω; simp [abs_sub_comm, habs]
            rw [hswap]
            exact hprob_lt K hp.2.1.1 hp.1.1 hgt (habs ▸ hp.2.2.2)
        · rw [indicator_of_notMem hp]
          have hpre : (fun ω ↦ (ω, p)) ⁻¹' bad K = ∅ := by ext ω; simp [bad, hp]
          rw [hpre, measure_empty]
      _ = ENNReal.ofReal (2 * (M : ℝ) * Real.sqrt (1 / (K : ℝ))) *
          (volume.prod volume) (stripSet T K) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * (M : ℝ) * Real.sqrt (1 / (K : ℝ))) *
          ENNReal.ofReal (2 * (T : ℝ) / (K : ℝ)) := by gcongr; exact volume_prod_stripSet_le T K
      _ = ENNReal.ofReal (4 * (M : ℝ) * (T : ℝ) / (K : ℝ) * Real.sqrt (1 / (K : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  let f (K : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ((K * T : ℕ) : ℝ≥0∞) * (volume.prod volume) (Prod.mk ω ⁻¹' bad K)
  have hf_meas (K : ℕ) : Measurable (f K) :=
    measurable_const.mul (measurable_measure_prodMk_left (hbad_meas K))
  refine (lintegral_eq_zero_iff (Measurable.liminf hf_meas)).mp
    (nonpos_iff_eq_zero.mp ((lintegral_liminf_le hf_meas).trans ?_))
  let g (K : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (4 * (M : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (1 / (K : ℝ)))
  have h_ev : ∀ᶠ K in atTop, ∫⁻ ω, f K ω ∂P ≤ g K := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    dsimp only [f, g]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left (hbad_meas K))]
    calc ((K * T : ℕ) : ℝ≥0∞) * ∫⁻ ω, (volume.prod volume) (Prod.mk ω ⁻¹' bad K) ∂P
      _ ≤ ENNReal.ofReal ((K * T : ℕ) : ℝ) *
          ENNReal.ofReal (4 * (M : ℝ) * (T : ℝ) / (K : ℝ) * Real.sqrt (1 / (K : ℝ))) := by
        rw [ENNReal.ofReal_natCast]; gcongr; exact hlint_le K
      _ = ENNReal.ofReal (4 * (M : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (1 / (K : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; field_simp [hK_ne]
  have h_tendsto : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ 4 * (M : ℝ) * (T : ℝ) ^ 2 * Real.sqrt (1 / (K : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat 1)).const_mul
          (4 * (M : ℝ) * (T : ℝ) ^ 2)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  exact (liminf_le_liminf h_ev).trans_eq h_tendsto.liminf_eq

/-- **Protter finite-variation coincidence rigidity**: for any standard real Brownian motion `B` and
any process `A : ℝ≥0 → Ω → ℝ` whose sample paths almost surely have locally bounded variation on
`[0, ∞)` (with no adaptedness or continuity required on `A`), the coincidence set
`{s ≥ 0 | B s ω = A s ω}` has Lebesgue measure zero almost surely. -/
theorem IsBrownianReal.ae_volume_eq_finite_variation_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B A : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hA : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ A t ω) univ) :
    ∀ᵐ ω ∂P, volume {s : ℝ | ∃ hs : 0 ≤ s, B ⟨s, hs⟩ ω = A ⟨s, hs⟩ ω} = 0 := by
  -- Step 1: Pass to a jointly measurable modification `B'` and invoke the a.s. liminf bound.
  obtain ⟨B', hB'_meas, hB'_ae⟩ := exists_jointlyMeasurable_indist hB
  have h_liminf : ∀ᵐ ω ∂P, ∀ T M : ℕ, liminf (fun K : ℕ ↦ ((K * T : ℕ) : ℝ≥0∞) *
      (volume.prod volume) (Prod.mk ω ⁻¹' {q : Ω × (ℝ × ℝ) | q.2 ∈ stripSet T K ∧
        |B' q.2.2.toNNReal q.1 - B' q.2.1.toNNReal q.1| ≤ (M : ℝ) * |q.2.2 - q.2.1|}))
      atTop = 0 :=
    ae_all_iff.mpr fun T ↦ ae_all_iff.mpr fun M ↦
      ae_liminf_badPairs_eq_zero hB hB'_meas hB'_ae T M
  filter_upwards [h_liminf, hA, hB'_ae] with ω hω hAω hB'ω
  -- Step 2: Decompose the coincidence set into non-differentiability points of `A` and
  -- countably many local-Lipschitz slices `S T M N`.
  let A_ext (s : ℝ) : ℝ := A s.toNNReal ω
  let E : Set ℝ := {s : ℝ | ∃ hs : 0 ≤ s, B ⟨s, hs⟩ ω = A ⟨s, hs⟩ ω}
  let Diff : Set ℝ := {s : ℝ | DifferentiableAt ℝ A_ext s}
  have hDiff_null : volume Diffᶜ = 0 :=
    ae_iff.mp (locallyBoundedVariationOn_comp_toNNReal hAω).ae_differentiableAt
  let S (T M N : ℕ) : Set ℝ :=
    {s : ℝ | s ∈ Ico (0 : ℝ) (T : ℝ) ∧ B' s.toNNReal ω = A_ext s ∧
      ∀ t : ℝ, |t - s| ≤ 1 / (N + 1 : ℝ) → |A_ext t - A_ext s| ≤ (M : ℝ) * |t - s|}
  have hE_sub : E ⊆ Diffᶜ ∪ ⋃ T : ℕ, ⋃ M : ℕ, ⋃ N : ℕ, S T M N := by
    intro s ⟨hs, hBA⟩
    by_cases hD : s ∈ Diff
    · right
      obtain ⟨M, N, hMN⟩ := exists_lip_bound_of_differentiableAt hD
      obtain ⟨T, hT⟩ := exists_nat_gt s
      refine mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨M, mem_iUnion.mpr ⟨N, ⟨hs, hT⟩, ?_, hMN⟩⟩⟩
      have h_nn : s.toNNReal = ⟨s, hs⟩ := NNReal.eq (Real.coe_toNNReal s hs)
      dsimp only [A_ext]
      rw [h_nn, hB'ω ⟨s, hs⟩, hBA]
    · exact Or.inl hD
  -- Step 3: Show each slice `S T M N` is Lebesgue null via the subgrid `L²` inequality.
  have hS_null (T M N : ℕ) : volume (S T M N) = 0 := by
    have h_ev : ∀ᶠ K : ℕ in atTop, (volume (S T M N)) ^ 2 ≤
        ((K * T : ℕ) : ℝ≥0∞) * (volume.prod volume)
          (Prod.mk ω ⁻¹' {q : Ω × (ℝ × ℝ) | q.2 ∈ stripSet T K ∧
            |B' q.2.2.toNNReal q.1 - B' q.2.1.toNNReal q.1| ≤ (M : ℝ) * |q.2.2 - q.2.1|}) := by
      filter_upwards [eventually_ge_atTop (N + 1)] with K hK
      refine (volume_sq_le_prod_of_subgrid T K (by omega)
        (fun (s : ℝ) (hs : s ∈ S T M N) ↦ hs.1)).trans ?_
      gcongr
      rintro ⟨s, t⟩ ⟨hsS, htS, hst, hdiff⟩
      refine ⟨⟨hsS.1, htS.1, hst, hdiff⟩, ?_⟩
      dsimp only
      rw [htS.2.1, hsS.2.1]
      refine hsS.2.2 t (hdiff.trans ?_)
      gcongr; exact_mod_cast hK
    have h_sq_zero : (volume (S T M N)) ^ 2 = 0 :=
      nonpos_iff_eq_zero.mp
        (by simpa only [liminf_const] using (liminf_le_liminf h_ev).trans_eq (hω T M))
    exact eq_zero_of_pow_eq_zero h_sq_zero
  exact measure_mono_null hE_sub (measure_union_null hDiff_null
    (measure_iUnion_null fun T ↦ measure_iUnion_null fun M ↦
      measure_iUnion_null fun N ↦ hS_null T M N))

end FiniteVariationCoincidence

/-! ### Wiener-space sanity example -/

section Witness

example :
    (∀ᵐ ω ∂stdWienerInfinitePi, ∀ a b : ℝ≥0, a < b →
      ¬ BoundedVariationOn (fun t : ℝ ↦ gluedWienerProcess t.toNNReal ω) (Icc (a : ℝ) (b : ℝ))) ∧
    (∀ᵐ ω ∂stdWienerInfinitePi,
      volume {s : ℝ | ∃ hs : 0 ≤ s, gluedWienerProcess ⟨s, hs⟩ ω = s} = 0) ∧
    (∀ f : ℝ → ℝ → ℝ, IsSpaceTimeC11 f →
      (∀ᵐ ω ∂stdWienerInfinitePi,
        LocallyBoundedVariationOn (fun t : ℝ ↦ f (gluedWienerProcess t.toNNReal ω) t) (Ici 0)) →
      ∃ g : ℝ → ℝ, ∀ t ≥ 0, ∀ x : ℝ, f x t = g t) := by
  have hB := isBrownianReal_gluedWienerProcess
  refine ⟨IsBrownianReal.ae_forall_not_boundedVariationOn_Icc hB, ?_,
    fun _ hf hX ↦ IsBrownianReal.spatial_const_of_locallyBoundedVariationOn hB hf hX⟩
  have hA : ∀ᵐ _ ∂stdWienerInfinitePi,
      LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ (t : ℝ)) univ := .of_forall fun _ a b _ _ ↦ by
    have hle : eVariationOn (fun t : ℝ≥0 ↦ (t : ℝ)) (univ ∩ Icc a b) ≤
        ENNReal.ofReal ((b : ℝ) - a) := by
      rw [eVariationOn]
      refine iSup_le fun ⟨m, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
      have hterm (i : ℕ) : edist ((u (i + 1) : ℝ≥0) : ℝ) ((u i : ℝ≥0) : ℝ) =
          ENNReal.ofReal (((u (i + 1) : ℝ≥0) : ℝ) - ((u i : ℝ≥0) : ℝ)) := by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu_mono (Nat.le_succ i))))]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu_mono (Nat.le_succ i))),
        sum_range_sub (fun i ↦ ((u i : ℝ≥0) : ℝ)) m]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [NNReal.coe_le_coe.mpr (hu_mem m).2.2, NNReal.coe_le_coe.mpr (hu_mem 0).2.1])
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact IsBrownianReal.ae_volume_eq_finite_variation_zero hB hA

end Witness

end PaperLib.ProbabilityTheory

end
