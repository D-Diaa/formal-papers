/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Probability.StochasticCalculus.WeightedWienerIncrement.Basic

import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments, Hilbert-Space Lifts, and Quadrature Error for Weighted Wiener Increments

Exact `L²` and `L^{2q}` moment identities, filtration measurability, independence, orthogonality,
and product-expectation factorization for finite-dimensional cylindrical Brownian increments,
orthonormal Hilbert-space `L²` identities and `L^{2q}` upper bounds, and exact `L²` left-rectangle
quadrature error formulas with sharp `1 / 3` bounds, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

All declarations below live in `PaperLib.ProbabilityTheory`:

* Scalar moments:
  `IsPreBrownianReal.integral_pow_two_mul_wienerIncrement`,
  `IsPreBrownianReal.integral_sq_wienerIncrement`,
  `IsPreBrownianReal.integral_pow_two_mul_weightedWienerIncrement`,
  `IsPreBrownianReal.integral_sq_weightedWienerIncrement`,
  `IsPreBrownianReal.integral_pow_two_mul_weightedWienerIncrement_le`,
  `IsPreBrownianReal.integral_pow_two_mul_approxWeightedWienerIncrement`,
  `IsPreBrownianReal.integral_sq_approxWeightedWienerIncrement`,
  `IsPreBrownianReal.integral_pow_two_mul_approxWeightedWienerIncrement_le`
* Cylindrical expectations:
  `integral_wienerIncrement_finiteDimWiener_eq_zero`,
  `integral_approxWeightedWienerIncrement_finiteDimWiener_eq_zero`,
  `integral_weightedWienerIncrement_finiteDimWiener_eq_zero`
* Cylindrical filtration measurability, orthogonality, independence, and factorization:
  `IsCylindricalPreBrownian.stronglyMeasurable_wienerIncrement_finiteDim`,
  `IsCylindricalPreBrownian.stronglyMeasurable_approxWeighted_finiteDim`,
  `IsCylindricalPreBrownian.stronglyMeasurable_weightedWiener_finiteDim`,
  `IsCylindricalPreBrownian.integral_inner_wienerIncrement_finiteDim_eq_zero`,
  `IsCylindricalPreBrownian.integral_inner_approxWeighted_finiteDim_eq_zero`,
  `IsCylindricalPreBrownian.integral_inner_weightedWiener_finiteDim_eq_zero`,
  `IsCylindricalPreBrownian.indep_wienerIncrement_finiteDim`,
  `IsCylindricalPreBrownian.indep_approxWeighted_finiteDim`,
  `IsCylindricalPreBrownian.indep_weightedWiener_finiteDim`,
  `IsCylindricalPreBrownian.integral_mul_norm_pow_wiener_finiteDim`,
  `IsCylindricalPreBrownian.integral_mul_norm_pow_approxWeighted_finiteDim`,
  `IsCylindricalPreBrownian.integral_mul_norm_pow_weightedWiener_finiteDim`
* Orthonormal Hilbert-space `L²` and `L^{2q}` bounds:
  `integral_norm_sq_wienerIncrement_finiteDimWiener`,
  `integral_norm_sq_weightedWienerIncrement_finiteDimWiener`,
  `integral_norm_sq_approxWeightedWienerIncrement_finiteDimWiener`,
  `integral_norm_pow_two_mul_wienerIncrement_finiteDimWiener_le`,
  `integral_norm_pow_two_mul_weightedWienerIncrement_finiteDimWiener_le`,
  `integral_norm_pow_two_mul_approxWeightedWienerIncrement_finiteDimWiener_le`
* Quadrature error:
  `IsPreBrownianReal.integral_sq_weightedWienerIncrement_sub_approx`,
  `IsPreBrownianReal.integral_sq_weightedWienerIncrement_sub_approx_le`,
  `integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDimWiener`,
  `integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDimWiener_le`,
  `integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDim_le_pow_five`

## References

* P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Applications of Mathematics 23, Springer, Berlin, 1992,
  DOI `10.1007/978-3-662-12616-5`.
* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
  Encyclopedia of Mathematics and its Applications 152, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781107295513`.
* R. E. A. C. Paley, N. Wiener, and A. Zygmund, *Notes on random functions*,
  Mathematische Zeitschrift **37** (1933), no. 1, 647–668, DOI `10.1007/bf01474606`.
* K. Itô, *Multiple Wiener Integral*, Journal of the Mathematical Society of Japan **3** (1951),
  no. 1, 157–169, DOI `10.2969/jmsj/00310157`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exact scalar $L^2$ and $L^{2q}$ moments and sharp upper bounds -/

section ScalarMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma integral_pow_two_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hlaw : HasLaw X (gaussianReal 0 v.toNNReal) P) (q : ℕ) :
    ∫ ω, X ω ^ (2 * q) ∂P = ((2 * q - 1 : ℕ)‼ : ℝ) * v ^ q := by
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ (2 * q)) (by fun_prop)
  have hg := integral_sub_pow_two_mul_gaussianReal 0 v.toNNReal q
  simp only [sub_zero, Function.comp_def] at hcomp hg
  rw [hcomp, hg, Real.coe_toNNReal v hv, mul_comm]

namespace IsPreBrownianReal

/-- Exact `L^{2q}` moment of `wienerIncrement B s t` (`s ≤ t`): `= (2q - 1)‼ · (t - s)^q`. -/
theorem integral_pow_two_mul_wienerIncrement (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) (q : ℕ) :
    ∫ ω, (wienerIncrement B s t ω) ^ (2 * q) ∂P =
      ((2 * q - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - s) ^ q := by
  refine integral_pow_two_mul_of_hasLaw_gaussianReal
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) ?_ q
  rw [← NNReal.coe_sub hst, Real.toNNReal_coe]
  exact hB.hasLaw_wienerIncrement hst

/-- Exact second moment of `wienerIncrement B s t` (`s ≤ t`): `E[(B t - B s)²] = t - s`. -/
theorem integral_sq_wienerIncrement (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (wienerIncrement B s t ω) ^ 2 ∂P = (t : ℝ) - s := by
  simpa using integral_pow_two_mul_wienerIncrement hB hst 1

/-- Exact `L^{2q}` moment of `weightedWienerIncrement B s t` (`= (2q - 1)‼ · ((t - s)³ / 3)^q`). -/
theorem integral_pow_two_mul_weightedWienerIncrement (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) (q : ℕ) :
    ∫ ω, (weightedWienerIncrement B s t ω) ^ (2 * q) ∂P =
      ((2 * q - 1 : ℕ)‼ : ℝ) * (((t : ℝ) - s) ^ 3 / 3) ^ q :=
  have : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  integral_pow_two_mul_of_hasLaw_gaussianReal (by positivity)
    (hB.hasLaw_weightedWienerIncrement hc hst) q

/-- Exact second moment of `weightedWienerIncrement B s t` (`s ≤ t`): `= (t - s)³ / 3`. -/
theorem integral_sq_weightedWienerIncrement (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (weightedWienerIncrement B s t ω) ^ 2 ∂P = ((t : ℝ) - s) ^ 3 / 3 := by
  simpa using integral_pow_two_mul_weightedWienerIncrement hB hc hst 1

/-- Upper bound `E[(weightedWienerIncrement B s t)^{2q}] ≤ (2q - 1)‼ · (t - s)^{3q}`. -/
theorem integral_pow_two_mul_weightedWienerIncrement_le (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) (q : ℕ) :
    ∫ ω, (weightedWienerIncrement B s t ω) ^ (2 * q) ∂P ≤
      ((2 * q - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - s) ^ (3 * q) := by
  rw [integral_pow_two_mul_weightedWienerIncrement hB hc hst q, pow_mul]
  have : 0 ≤ ((t : ℝ) - s) ^ 3 := pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) 3
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) q)
    (Nat.cast_nonneg _)

/-- Exact `L^{2q}` moment of `approxWeightedWienerIncrement B s t m` (`s ≤ t`, `m ≠ 0`). -/
theorem integral_pow_two_mul_approxWeightedWienerIncrement (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) (q : ℕ) :
    ∫ ω, (approxWeightedWienerIncrement B s t m ω) ^ (2 * q) ∂P =
      ((2 * q - 1 : ℕ)‼ : ℝ) *
        (((t : ℝ) - s) ^ 3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2)) ^ q :=
  have : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  integral_pow_two_mul_of_hasLaw_gaussianReal (by positivity)
    (hB.hasLaw_approxWeightedWienerIncrement hst hm) q

/-- Exact second moment of `approxWeightedWienerIncrement B s t m` (`s ≤ t`, `m ≠ 0`). -/
theorem integral_sq_approxWeightedWienerIncrement (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    ∫ ω, (approxWeightedWienerIncrement B s t m ω) ^ 2 ∂P =
      ((t : ℝ) - s) ^ 3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2) := by
  simpa using integral_pow_two_mul_approxWeightedWienerIncrement hB hst hm 1

/-- Sharp `L^{2q}` moment upper bound for `approxWeightedWienerIncrement B s t m` (`m ≠ 0`),
attained at `m = 1`. -/
theorem integral_pow_two_mul_approxWeightedWienerIncrement_le (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) (q : ℕ) :
    ∫ ω, (approxWeightedWienerIncrement B s t m ω) ^ (2 * q) ∂P ≤
      ((2 * q - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - s) ^ (3 * q) := by
  rw [integral_pow_two_mul_approxWeightedWienerIncrement hB hst hm q, pow_mul]
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hm_sq : ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ 6 * (m : ℝ) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith [pow_nonneg hts 3, hm_sq])) q)
    (Nat.cast_nonneg _)

end IsPreBrownianReal

end ScalarMoments

/-! ### 2. Finite-dimensional Hilbert-space filtration independence and orthogonality -/

section FiniteDimFilteredAndOrthogonality

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
  {β : Fin M → ℝ≥0 → Ω → ℝ} {e : Fin M → H}

private lemma stronglyMeasurable_finset_sum_smul {m : MeasurableSpace Ω}
    (c : Fin M → Ω → ℝ) (hc : ∀ j : Fin M, StronglyMeasurable[m] (c j)) (e : Fin M → H) :
    StronglyMeasurable[m] (fun ω ↦ ∑ j : Fin M, c j ω • e j) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hc j).smul stronglyMeasurable_const

private lemma integral_sum_smul_eq_zero [CompleteSpace H] {Y : Ω → H} {c : Fin M → Ω → ℝ}
    (hae : Y =ᵐ[P] fun ω ↦ ∑ j : Fin M, c j ω • e j) (hint : ∀ j : Fin M, Integrable (c j) P)
    (hz : ∀ j : Fin M, ∫ ω, c j ω ∂P = 0) : ∫ ω, Y ω ∂P = 0 := by
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ (f := fun (j : Fin M) ω ↦ c j ω • e j)
    fun j _ ↦ (hint j).smul_const (e j)]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_smul_const, hz j, zero_smul]

private lemma stronglyMeasurable_iSup_comap_wiener_finiteDim
    (e : Fin M → H) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[⨆ u ∈ Set.Icc s t,
        MeasurableSpace.comap (fun ω (j : Fin M) ↦ β j u ω - β j s ω) inferInstance]
      (wienerIncrement (finiteDimWiener β e) s t) := by
  rw [show wienerIncrement (finiteDimWiener β e) s t =
      fun ω ↦ ∑ j : Fin M, (β j t ω - β j s ω) • e j from
    funext (wienerIncrement_finiteDimWiener β e s t)]
  exact stronglyMeasurable_finset_sum_smul _ (fun j ↦
    ((measurable_pi_apply j).comp
      (comap_measurable (fun ω (k : Fin M) ↦ β k t ω - β k s ω))).stronglyMeasurable.mono
      (le_iSup₂_of_le t ⟨hst, le_rfl⟩ le_rfl)) e

private lemma stronglyMeasurable_iSup_comap_approxWeighted_finiteDim
    (e : Fin M → H) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    StronglyMeasurable[⨆ u ∈ Set.Icc s t,
        MeasurableSpace.comap (fun ω (j : Fin M) ↦ β j u ω - β j s ω) inferInstance]
      (approxWeightedWienerIncrement (finiteDimWiener β e) s t m) := by
  rw [show approxWeightedWienerIncrement (finiteDimWiener β e) s t m =
      fun ω ↦ ∑ j : Fin M, approxWeightedWienerIncrement (β j) s t m ω • e j from
    funext (approxWeightedWienerIncrement_finiteDimWiener β e s t m)]
  exact stronglyMeasurable_finset_sum_smul _
    (fun j ↦ stronglyMeasurable_iSup_comap_approxWeightedWienerIncrement β hst hm j) e

private lemma stronglyMeasurable_iSup_comap_weightedWiener_finiteDim [CompleteSpace H]
    (e : Fin M → H) (hc : ∀ j : Fin M, ∀ ω, Continuous (fun r ↦ β j r ω))
    {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[⨆ u ∈ Set.Icc s t,
        MeasurableSpace.comap (fun ω (j : Fin M) ↦ β j u ω - β j s ω) inferInstance]
      (weightedWienerIncrement (finiteDimWiener β e) s t) :=
  stronglyMeasurable_of_tendsto atTop
    (fun n ↦ stronglyMeasurable_iSup_comap_approxWeighted_finiteDim e hst (Nat.succ_ne_zero n))
    (tendsto_pi_nhds.mpr fun ω ↦
      tendsto_approxWeightedWienerIncrement hst (continuous_finiteDimWiener fun j ↦ hc j ω))

private lemma memLp_inner_const_right {X : Ω → H} (hX : MemLp X 2 P) (v : H) :
    MemLp (fun ω ↦ ⟪X ω, v⟫_ℝ) 2 P := by
  refine (hX.norm.const_mul ‖v‖).mono
    (hX.aestronglyMeasurable.inner aestronglyMeasurable_const) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg _)), mul_comm]
  exact abs_real_inner_le_norm (X ω) v

private lemma integral_inner_sum_smul_eq_zero {X Y : Ω → H} {c : Fin M → Ω → ℝ}
    (hY : ∀ ω, Y ω = ∑ j : Fin M, c j ω • e j) (hX₂ : MemLp X 2 P)
    (hc₂ : ∀ j : Fin M, MemLp (c j) 2 P)
    (horth : ∀ j : Fin M, ∫ ω, ⟪X ω, e j⟫_ℝ * c j ω ∂P = 0) : ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P = 0 := by
  simp_rw [fun ω ↦ show ⟪X ω, Y ω⟫_ℝ = ∑ j : Fin M, ⟪X ω, e j⟫_ℝ * c j ω by
    simp only [hY ω, inner_sum, real_inner_smul_right, mul_comm]]
  rw [integral_finsetSum Finset.univ (f := fun (j : Fin M) ω ↦ ⟪X ω, e j⟫_ℝ * c j ω)
    fun j _ ↦ (memLp_inner_const_right hX₂ (e j)).integrable_mul (hc₂ j)]
  exact Finset.sum_eq_zero fun j _ ↦ horth j

private lemma integral_mul_pow_of_stronglyMeasurable_iSup_comap
    [IsProbabilityMeasure P] (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (p : ℕ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[⨆ u ∈ Set.Icc s t,
      MeasurableSpace.comap (fun ω (j : Fin M) ↦ β j u ω - β j s ω) inferInstance] g)
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * g ω ^ p ∂P = (∫ ω, f ω ∂P) * ∫ ω, g ω ^ p ∂P := by
  have hgp := (continuous_pow p).stronglyMeasurable.comp_measurable hg.measurable
  exact ((IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le (hβ.indep_iSup_comap_sub s t).symm hf.measurable.comap_le
      hgp.measurable.comap_le)).integral_fun_mul_eq_mul_integral
    (hf.mono (ℱ.le s)).aestronglyMeasurable
    (hgp.mono ((hβ.iSup_comap_sub_le s t).trans (ℱ.le t))).aestronglyMeasurable

/-- `wienerIncrement (finiteDimWiener β e) s t` has zero expectation. -/
theorem integral_wienerIncrement_finiteDimWiener_eq_zero [CompleteSpace H]
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (e : Fin M → H) (s t : ℝ≥0) :
    ∫ ω, wienerIncrement (finiteDimWiener β e) s t ω ∂P = 0 :=
  integral_sum_smul_eq_zero (.of_forall (wienerIncrement_finiteDimWiener β e s t))
    (fun j ↦ ((hβ j).integrable_eval t).sub ((hβ j).integrable_eval s))
    fun j ↦ (hβ j).integral_wienerIncrement_eq_zero s t

/-- For `m ≠ 0`, `approxWeightedWienerIncrement (finiteDimWiener β e) s t m` has zero mean. -/
theorem integral_approxWeightedWienerIncrement_finiteDimWiener_eq_zero [CompleteSpace H]
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (e : Fin M → H)
    (s t : ℝ≥0) {m : ℕ} (hm : m ≠ 0) :
    ∫ ω, approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω ∂P = 0 := by
  rcases eq_or_ne M 0 with rfl | hM; · simp
  have := ((hβ ⟨0, Nat.pos_of_ne_zero hM⟩).hasLaw_eval 0).isProbabilityMeasure
  exact integral_sum_smul_eq_zero
    (.of_forall (approxWeightedWienerIncrement_finiteDimWiener β e s t m))
    (fun j ↦ ((hβ j).memLp_approxWeightedWienerIncrement s t m (p := 2)
      (by simp)).integrable one_le_two)
    fun j ↦ (hβ j).integral_approxWeightedWienerIncrement_eq_zero s t hm

/-- For continuous coordinate paths and `s ≤ t`, `weightedWienerIncrement W s t` has zero mean. -/
theorem integral_weightedWienerIncrement_finiteDimWiener_eq_zero [CompleteSpace H]
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (e : Fin M → H)
    (hc : ∀ j : Fin M, ∀ᵐ ω ∂P, Continuous (fun r ↦ β j r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, weightedWienerIncrement (finiteDimWiener β e) s t ω ∂P = 0 := by
  rcases eq_or_ne M 0 with rfl | hM; · simp [weightedWienerIncrement_apply, finiteDimWiener_apply]
  have := ((hβ ⟨0, Nat.pos_of_ne_zero hM⟩).hasLaw_eval 0).isProbabilityMeasure
  exact integral_sum_smul_eq_zero
    (by filter_upwards [ae_all_iff.mpr hc] with ω hω
        exact weightedWienerIncrement_finiteDimWiener e hω)
    (fun j ↦ ((hβ j).memLp_weightedWienerIncrement (hc j) hst (p := 2)
      (by simp)).integrable one_le_two)
    fun j ↦ (hβ j).integral_weightedWienerIncrement_eq_zero (hc j) hst

namespace IsCylindricalPreBrownian

variable (e : Fin M → H)

/-- For `s ≤ t`, `wienerIncrement (finiteDimWiener β e) s t` is `ℱ t`-strongly measurable. -/
theorem stronglyMeasurable_wienerIncrement_finiteDim
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[ℱ t] (wienerIncrement (finiteDimWiener β e) s t) := by
  rw [show wienerIncrement (finiteDimWiener β e) s t =
      fun ω ↦ ∑ j : Fin M, wienerIncrement (β j) s t ω • e j from
    funext (wienerIncrement_finiteDimWiener β e s t)]
  exact stronglyMeasurable_finset_sum_smul _
    (fun j ↦ (hβ.isFilteredPreBrownianReal j).stronglyMeasurable_wienerIncrement hst) e

/-- For `s ≤ t`, `approxWeightedWienerIncrement W s t m` is `ℱ t`-strongly measurable. -/
theorem stronglyMeasurable_approxWeighted_finiteDim
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    StronglyMeasurable[ℱ t] (approxWeightedWienerIncrement (finiteDimWiener β e) s t m) := by
  rw [show approxWeightedWienerIncrement (finiteDimWiener β e) s t m =
      fun ω ↦ ∑ j : Fin M, approxWeightedWienerIncrement (β j) s t m ω • e j from
    funext (approxWeightedWienerIncrement_finiteDimWiener β e s t m)]
  exact stronglyMeasurable_finset_sum_smul _
    (fun j ↦ (hβ.isFilteredPreBrownianReal j).stronglyMeasurable_approxWeighted hst m) e

/-- For `s ≤ t` and continuous `β`, `weightedWienerIncrement W s t` is `ℱ t`-strongly measurable. -/
theorem stronglyMeasurable_weightedWiener_finiteDim [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P)
    (hc : ∀ j : Fin M, ∀ ω, Continuous (fun r ↦ β j r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[ℱ t] (weightedWienerIncrement (finiteDimWiener β e) s t) := by
  rw [show weightedWienerIncrement (finiteDimWiener β e) s t =
      fun ω ↦ ∑ j : Fin M, weightedWienerIncrement (β j) s t ω • e j from
    funext fun ω ↦ weightedWienerIncrement_finiteDimWiener e fun j ↦ hc j ω]
  exact stronglyMeasurable_finset_sum_smul _
    (fun j ↦ (hβ.isFilteredPreBrownianReal j).stronglyMeasurable_weightedWienerIncrement
      (hc j) hst) e

/-- An `ℱ s`-measurable `L²` vector `X` is orthogonal to `wienerIncrement W s t` (`s ≤ t`). -/
theorem integral_inner_wienerIncrement_finiteDim_eq_zero
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) {X : Ω → H}
    (hX : StronglyMeasurable[ℱ s] X) (hX₂ : MemLp X 2 P) :
    ∫ ω, ⟪X ω, wienerIncrement (finiteDimWiener β e) s t ω⟫_ℝ ∂P = 0 :=
  integral_inner_sum_smul_eq_zero (wienerIncrement_finiteDimWiener β e s t) hX₂
    (fun j ↦ ((hβ.isPreBrownianReal j).memLp_eval t (by simp)).sub
      ((hβ.isPreBrownianReal j).memLp_eval s (by simp)))
    fun j ↦ (hβ.isFilteredPreBrownianReal j).integral_mul_wienerIncrement_eq_zero hst
      (hX.inner stronglyMeasurable_const)

/-- An `ℱ s`-measurable `L²` vector `X` is orthogonal to `approxWeightedWienerIncrement W s t m`. -/
theorem integral_inner_approxWeighted_finiteDim_eq_zero
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0)
    {X : Ω → H} (hX : StronglyMeasurable[ℱ s] X) (hX₂ : MemLp X 2 P) :
    ∫ ω, ⟪X ω, approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω⟫_ℝ ∂P = 0 :=
  integral_inner_sum_smul_eq_zero (approxWeightedWienerIncrement_finiteDimWiener β e s t m) hX₂
    (fun j ↦ (hβ.isPreBrownianReal j).memLp_approxWeightedWienerIncrement s t m (by simp))
    fun j ↦ (hβ.isFilteredPreBrownianReal j).integral_mul_approxWeighted_eq_zero hst hm
      (hX.inner stronglyMeasurable_const)

/-- An `ℱ s`-measurable `L²` vector `X` is orthogonal to `weightedWienerIncrement W s t`. -/
theorem integral_inner_weightedWiener_finiteDim_eq_zero [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P)
    (hc : ∀ j : Fin M, ∀ ω, Continuous (fun r ↦ β j r ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {X : Ω → H} (hX : StronglyMeasurable[ℱ s] X) (hX₂ : MemLp X 2 P) :
    ∫ ω, ⟪X ω, weightedWienerIncrement (finiteDimWiener β e) s t ω⟫_ℝ ∂P = 0 :=
  integral_inner_sum_smul_eq_zero
    (fun ω ↦ weightedWienerIncrement_finiteDimWiener (s := s) (t := t) e fun j ↦ hc j ω) hX₂
    (fun j ↦ (hβ.isPreBrownianReal j).memLp_weightedWienerIncrement (.of_forall (hc j)) hst
      (by simp))
    fun j ↦ (hβ.isFilteredPreBrownianReal j).integral_mul_weightedWiener_eq_zero (hc j) hst
      (hX.inner stronglyMeasurable_const)

section CylindricalProb

variable [IsProbabilityMeasure P]

/-- For `s ≤ t`, `wienerIncrement (finiteDimWiener β e) s t` is independent of `ℱ s`. -/
theorem indep_wienerIncrement_finiteDim [MeasurableSpace H] [BorelSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (wienerIncrement (finiteDimWiener β e) s t) inferInstance)
      (ℱ s) P :=
  indep_of_indep_of_le_left (hβ.indep_iSup_comap_sub s t)
    (stronglyMeasurable_iSup_comap_wiener_finiteDim (β := β) e hst).measurable.comap_le

/-- For `s ≤ t` and `m ≠ 0`, `approxWeightedWienerIncrement W s t m` is independent of `ℱ s`. -/
theorem indep_approxWeighted_finiteDim [MeasurableSpace H] [BorelSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    Indep (MeasurableSpace.comap
      (approxWeightedWienerIncrement (finiteDimWiener β e) s t m) inferInstance) (ℱ s) P :=
  indep_of_indep_of_le_left (hβ.indep_iSup_comap_sub s t)
    (stronglyMeasurable_iSup_comap_approxWeighted_finiteDim (β := β) e hst hm).measurable.comap_le

/-- For `s ≤ t` and continuous paths, `weightedWienerIncrement W s t` is independent of `ℱ s`. -/
theorem indep_weightedWiener_finiteDim
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] (hβ : IsCylindricalPreBrownian ℱ β P)
    (hc : ∀ j : Fin M, ∀ ω, Continuous (fun r ↦ β j r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (weightedWienerIncrement (finiteDimWiener β e) s t) inferInstance) (ℱ s) P :=
  indep_of_indep_of_le_left (hβ.indep_iSup_comap_sub s t)
    (stronglyMeasurable_iSup_comap_weightedWiener_finiteDim (β := β) e hc hst).measurable.comap_le

/-- Product-expectation factorization of `f` against `‖wienerIncrement W s t ω‖ ^ p`. -/
theorem integral_mul_norm_pow_wiener_finiteDim
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) (p : ℕ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * ‖wienerIncrement (finiteDimWiener β e) s t ω‖ ^ p ∂P =
      (∫ ω, f ω ∂P) * ∫ ω, ‖wienerIncrement (finiteDimWiener β e) s t ω‖ ^ p ∂P :=
  integral_mul_pow_of_stronglyMeasurable_iSup_comap hβ p
    (stronglyMeasurable_iSup_comap_wiener_finiteDim (β := β) e hst).norm hf

/-- Product factorization of `f` against `‖approxWeightedWienerIncrement W s t m ω‖ ^ p`. -/
theorem integral_mul_norm_pow_approxWeighted_finiteDim
    (hβ : IsCylindricalPreBrownian ℱ β P) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) (p : ℕ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * ‖approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ p ∂P =
      (∫ ω, f ω ∂P) * ∫ ω, ‖approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ p ∂P :=
  integral_mul_pow_of_stronglyMeasurable_iSup_comap hβ p
    (stronglyMeasurable_iSup_comap_approxWeighted_finiteDim (β := β) e hst hm).norm hf

/-- Product-expectation factorization of `f` against `‖weightedWienerIncrement W s t ω‖ ^ p`. -/
theorem integral_mul_norm_pow_weightedWiener_finiteDim [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) (hc : ∀ j : Fin M, ∀ ω, Continuous (fun r ↦ β j r ω))
    {s t : ℝ≥0} (hst : s ≤ t) (p : ℕ) {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * ‖weightedWienerIncrement (finiteDimWiener β e) s t ω‖ ^ p ∂P =
      (∫ ω, f ω ∂P) * ∫ ω, ‖weightedWienerIncrement (finiteDimWiener β e) s t ω‖ ^ p ∂P :=
  integral_mul_pow_of_stronglyMeasurable_iSup_comap hβ p
    (stronglyMeasurable_iSup_comap_weightedWiener_finiteDim (β := β) e hc hst).norm hf

end CylindricalProb
end IsCylindricalPreBrownian
end FiniteDimFilteredAndOrthogonality

/-! ### 3. Orthonormal Hilbert-space $L^2$ identities and $L^{2q}$ moment bounds -/

section FiniteDimMoments

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
  {β : Fin M → ℝ≥0 → Ω → ℝ} {e : Fin M → H}

private lemma orthonormal_sq_norm_sum_smul (he : Orthonormal ℝ e) (c : Fin M → ℝ) :
    ‖∑ j : Fin M, c j • e j‖ ^ 2 = ∑ j : Fin M, c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, he.inner_sum c c Finset.univ]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [starRingEnd_apply, star_trivial, sq]

private lemma sum_sq_pow_le {q : ℕ} (hq : 1 ≤ q) (hM : 1 ≤ M) (c : Fin M → ℝ) :
    (∑ j : Fin M, c j ^ 2) ^ q ≤ (M : ℝ) ^ (q - 1) * ∑ j : Fin M, c j ^ (2 * q) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj := (convexOn_pow q).map_sum_le (t := Finset.univ) (w := fun _ : Fin M ↦ (1 : ℝ) / M)
    (p := fun j : Fin M ↦ c j ^ 2) (fun _ _ ↦ by positivity) (by simp [hM_pos.ne'])
    (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
  have hj' : (1 / (M : ℝ)) ^ q * (∑ j : Fin M, c j ^ 2) ^ q ≤
      (1 / (M : ℝ)) * ∑ j : Fin M, c j ^ (2 * q) := by
    simpa only [smul_eq_mul, ← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm 2 q] using hj
  have hmul := mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ (M : ℝ) ^ q)
  cases q with
  | zero => omega
  | succ k =>
    simpa only [Nat.add_sub_cancel, show (M : ℝ) ^ (k + 1) * ((1 / (M : ℝ)) ^ (k + 1) *
        (∑ j : Fin M, c j ^ 2) ^ (k + 1)) = (∑ j : Fin M, c j ^ 2) ^ (k + 1) by
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel hM_pos.ne', one_pow, one_mul],
      show (M : ℝ) ^ (k + 1) * ((1 / (M : ℝ)) * ∑ j : Fin M, c j ^ (2 * (k + 1))) =
        (M : ℝ) ^ k * ∑ j : Fin M, c j ^ (2 * (k + 1)) by
      rw [pow_succ, ← mul_assoc, mul_assoc ((M : ℝ) ^ k),
        mul_one_div_cancel hM_pos.ne', mul_one]] using hmul

private lemma memLp_smul_const_vec {p : ℝ≥0∞} {f : Ω → ℝ} (hf : MemLp f p P) (v : H) :
    MemLp (fun ω ↦ f ω • v) p P := by
  refine (hf.norm.const_mul ‖v‖).mono
    (hf.aestronglyMeasurable.smul aestronglyMeasurable_const) (.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg v) (abs_nonneg _)), mul_comm]

private lemma integral_norm_pow_two_mul_finiteDim_le [IsProbabilityMeasure P]
    (he : Orthonormal ℝ e) {q : ℕ} {Y : Ω → H} {c : Fin M → Ω → ℝ}
    (hae : Y =ᵐ[P] fun ω ↦ ∑ j : Fin M, c j ω • e j)
    (hc_lp : ∀ j : Fin M, MemLp (c j) (2 * q : ℕ) P) {C : ℝ} (hC0 : q = 0 → 1 ≤ C)
    (hc_int : ∀ j : Fin M, ∫ ω, (c j ω) ^ (2 * q) ∂P ≤ C) :
    ∫ ω, ‖Y ω‖ ^ (2 * q) ∂P ≤ (M : ℝ) ^ q * C := by
  cases q with
  | zero => simpa using hC0 rfl
  | succ k =>
    rcases eq_or_ne M 0 with rfl | hM
    · rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by filter_upwards [hae] with ω hω; simp [hω]),
        integral_zero]
      simp [zero_pow (Nat.succ_ne_zero k)]
    have hmem_lhs : Integrable (fun ω ↦ ‖Y ω‖ ^ (2 * (k + 1))) P :=
      (((memLp_finsetSum Finset.univ (f := fun (j : Fin M) ω ↦ c j ω • e j)
        fun j _ ↦ memLp_smul_const_vec (hc_lp j) (e j)).ae_eq
          (.of_forall fun _ ↦ by simp)).ae_eq hae.symm).integrable_norm_pow (by positivity)
    have hmem_term (j : Fin M) : Integrable (fun ω ↦ (c j ω) ^ (2 * (k + 1))) P :=
      ((hc_lp j).integrable_norm_pow (by positivity)).congr
        (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, pow_mul, sq_abs])
    calc ∫ ω, ‖Y ω‖ ^ (2 * (k + 1)) ∂P
        ≤ ∫ ω, (M : ℝ) ^ k * ∑ j : Fin M, (c j ω) ^ (2 * (k + 1)) ∂P :=
          integral_mono_ae hmem_lhs ((integrable_finsetSum Finset.univ
            (f := fun (j : Fin M) ω ↦ (c j ω) ^ (2 * (k + 1)))
            fun j _ ↦ hmem_term j).const_mul _) (by
              filter_upwards [hae] with ω hω
              rw [hω, pow_mul, orthonormal_sq_norm_sum_smul he]
              simpa using sum_sq_pow_le (Nat.succ_pos k) (Nat.one_le_iff_ne_zero.mpr hM) _)
      _ = (M : ℝ) ^ k * ∑ j : Fin M, ∫ ω, (c j ω) ^ (2 * (k + 1)) ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ
            (f := fun (j : Fin M) ω ↦ (c j ω) ^ (2 * (k + 1))) fun j _ ↦ hmem_term j]
      _ ≤ (M : ℝ) ^ k * ∑ _ : Fin M, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hc_int j) (by positivity)
      _ = (M : ℝ) ^ (k + 1) * C := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ]; ring

private lemma integral_norm_sq_sum_smul (he : Orthonormal ℝ e) {Y : Ω → H} {c : Fin M → Ω → ℝ}
    (hae : Y =ᵐ[P] fun ω ↦ ∑ j : Fin M, c j ω • e j) (hc_lp : ∀ j : Fin M, MemLp (c j) 2 P)
    {C : ℝ} (hc_int : ∀ j : Fin M, ∫ ω, (c j ω) ^ 2 ∂P = C) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂P = (M : ℝ) * C := by
  rw [integral_congr_ae (g := fun ω ↦ ∑ j : Fin M, (c j ω) ^ 2)
      (by filter_upwards [hae] with ω hω; rw [hω, orthonormal_sq_norm_sum_smul he]),
    integral_finsetSum Finset.univ
      (f := fun (j : Fin M) ω ↦ (c j ω) ^ 2) fun j _ ↦ (hc_lp j).integrable_sq]
  simp_rw [hc_int, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

section OrthonormalMoments

/-- Exact squared `L²` norm `E[‖W t - W s‖²] = M · (t - s)` (`s ≤ t`). -/
theorem integral_norm_sq_wienerIncrement_finiteDimWiener
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖wienerIncrement (finiteDimWiener β e) s t ω‖ ^ 2 ∂P = (M : ℝ) * ((t : ℝ) - s) :=
  integral_norm_sq_sum_smul he (.of_forall (wienerIncrement_finiteDimWiener β e s t))
    (fun j ↦ ((hβ j).memLp_eval t (by simp)).sub ((hβ j).memLp_eval s (by simp)))
    fun j ↦ IsPreBrownianReal.integral_sq_wienerIncrement (hβ j) hst

/-- Exact squared `L²` norm `E[‖weightedWienerIncrement W s t‖²] = (M / 3) · (t - s)³`. -/
theorem integral_norm_sq_weightedWienerIncrement_finiteDimWiener [CompleteSpace H]
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    (hc : ∀ j : Fin M, ∀ᵐ ω ∂P, Continuous (fun r ↦ β j r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖weightedWienerIncrement (finiteDimWiener β e) s t ω‖ ^ 2 ∂P =
      (M : ℝ) / 3 * ((t : ℝ) - s) ^ 3 := by
  rw [integral_norm_sq_sum_smul he (by filter_upwards [ae_all_iff.mpr hc] with ω hω
                                       exact weightedWienerIncrement_finiteDimWiener e hω)
    (fun j ↦ (hβ j).memLp_weightedWienerIncrement (hc j) hst (by simp))
    fun j ↦ IsPreBrownianReal.integral_sq_weightedWienerIncrement (hβ j) (hc j) hst]; ring

/-- Exact squared `L²` norm of `approxWeightedWienerIncrement W s t m` (`s ≤ t`, `m ≠ 0`). -/
theorem integral_norm_sq_approxWeightedWienerIncrement_finiteDimWiener
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    ∫ ω, ‖approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ 2 ∂P =
      (M : ℝ) * ((t : ℝ) - s) ^ 3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2) := by
  rw [integral_norm_sq_sum_smul he
    (.of_forall (approxWeightedWienerIncrement_finiteDimWiener β e s t m))
    (fun j ↦ (hβ j).memLp_approxWeightedWienerIncrement s t m (by simp))
    fun j ↦ IsPreBrownianReal.integral_sq_approxWeightedWienerIncrement (hβ j) hst hm]; ring

/-- `L^{2q}` norm bound `E[‖W t - W s‖^{2q}] ≤ M^q · (2q - 1)‼ · (t - s)^q`. -/
theorem integral_norm_pow_two_mul_wienerIncrement_finiteDimWiener_le [IsProbabilityMeasure P]
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    {s t : ℝ≥0} (hst : s ≤ t) (q : ℕ) :
    ∫ ω, ‖wienerIncrement (finiteDimWiener β e) s t ω‖ ^ (2 * q) ∂P ≤
      (M : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - s) ^ q := by
  simpa only [mul_assoc] using integral_norm_pow_two_mul_finiteDim_le he
    (.of_forall (wienerIncrement_finiteDimWiener β e s t))
    (fun j ↦ ((hβ j).memLp_eval t (ENNReal.natCast_ne_top (2 * q))).sub
      ((hβ j).memLp_eval s (ENNReal.natCast_ne_top (2 * q))))
    (by rintro rfl; simp)
    (fun j ↦ (IsPreBrownianReal.integral_pow_two_mul_wienerIncrement (hβ j) hst q).le)

/-- `L^{2q}` norm bound for `weightedWienerIncrement W s t` (`s ≤ t`). -/
theorem integral_norm_pow_two_mul_weightedWienerIncrement_finiteDimWiener_le
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    (hc : ∀ j : Fin M, ∀ᵐ ω ∂P, Continuous (fun r ↦ β j r ω)) {s t : ℝ≥0} (hst : s ≤ t) (q : ℕ) :
    ∫ ω, ‖weightedWienerIncrement (finiteDimWiener β e) s t ω‖ ^ (2 * q) ∂P ≤
      (M : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - s) ^ (3 * q) := by
  simpa only [mul_assoc] using integral_norm_pow_two_mul_finiteDim_le he
    (by filter_upwards [ae_all_iff.mpr hc] with ω hω
        exact weightedWienerIncrement_finiteDimWiener e hω)
    (fun j ↦ (hβ j).memLp_weightedWienerIncrement (hc j) hst (ENNReal.natCast_ne_top (2 * q)))
    (by rintro rfl; simp)
    (fun j ↦ IsPreBrownianReal.integral_pow_two_mul_weightedWienerIncrement_le (hβ j) (hc j) hst q)

/-- `L^{2q}` norm bound for `approxWeightedWienerIncrement W s t m` (`s ≤ t`, `m ≠ 0`). -/
theorem integral_norm_pow_two_mul_approxWeightedWienerIncrement_finiteDimWiener_le
    [IsProbabilityMeasure P] (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) (q : ℕ) :
    ∫ ω, ‖approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ (2 * q) ∂P ≤
      (M : ℝ) ^ q * ((2 * q - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - s) ^ (3 * q) := by
  simpa only [mul_assoc] using integral_norm_pow_two_mul_finiteDim_le he
    (.of_forall (approxWeightedWienerIncrement_finiteDimWiener β e s t m))
    (fun j ↦ (hβ j).memLp_approxWeightedWienerIncrement s t m (ENNReal.natCast_ne_top (2 * q)))
    (by rintro rfl; simp)
    (fun j ↦ IsPreBrownianReal.integral_pow_two_mul_approxWeightedWienerIncrement_le
      (hβ j) hst hm q)

end OrthonormalMoments

/-! ### 4. Quadrature approximation error -/

private lemma div_three_mul_sq_le_div_three {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    a / (3 * (m : ℝ) ^ 2) ≤ a / (3 * (m : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left ha (by positivity) (by nlinarith)

/-- **Exact squared `L²` quadrature error** `= (t - s)³ / (3 m²)` (`s ≤ t`, `1 ≤ m`). -/
theorem IsPreBrownianReal.integral_sq_weightedWienerIncrement_sub_approx
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω))
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, (weightedWienerIncrement B s t ω - approxWeightedWienerIncrement B s t m ω) ^ 2 ∂P =
      ((t : ℝ) - s) ^ 3 / (3 * (m : ℝ) ^ 2) := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let τ (ℓ : ℕ) : ℝ≥0 := s + (ℓ : ℝ≥0) * ((t - s) / m)
  have hτ_mono : Monotone τ := fun _ _ hij ↦ by dsimp [τ]; gcongr
  have hτm : τ m = t := by
    dsimp [τ]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm0), add_tsub_cancel_of_le hst]
  let errL2 : Lp ℝ 2 P := ∑ ℓ ∈ Finset.range m, hB.leftRiemannError (τ ℓ) (τ (ℓ + 1))
  let sumL2 : Lp ℝ 2 P := ∑ ℓ ∈ Finset.range m, ((τ (ℓ + 1) : ℝ) - τ ℓ) • hB.toL2 (τ ℓ)
  let intL2 : Lp ℝ 2 P := ∫ u in (s : ℝ)..(t : ℝ), hB.toL2 u.toNNReal
  have herr_eq : errL2 = sumL2 - intL2 := by
    dsimp only [errL2, sumL2, intL2]
    rw [hB.sum_leftRiemannError_eq τ m, show τ 0 = s by simp [τ], hτm]
  have hstep (ℓ : ℕ) : (τ (ℓ + 1) : ℝ) - τ ℓ = ((t : ℝ) - s) / m := by
    simp only [τ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_sub hst]; push_cast; ring
  have hae_diff :
      (fun ω ↦ weightedWienerIncrement B s t ω - approxWeightedWienerIncrement B s t m ω) =ᵐ[P]
        ⇑errL2 := by
    have hterm_coe (ℓ : ℕ) :
        ⇑(((τ (ℓ + 1) : ℝ) - τ ℓ) • hB.toL2 (τ ℓ)) =ᵐ[P]
          fun ω ↦ (((t : ℝ) - s) / m) * B (τ ℓ) ω := by
      filter_upwards [Lp.coeFn_smul ((τ (ℓ + 1) : ℝ) - τ ℓ) (hB.toL2 (τ ℓ)),
        hB.coeFn_toL2 (τ ℓ)] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, hstep ℓ, h2]
    have hsum_coe : ⇑sumL2 =ᵐ[P] fun ω ↦ (((t : ℝ) - s) / m) * ∑ ℓ : Fin m, B (τ ℓ) ω := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range m)
        (fun ℓ ↦ ((τ (ℓ + 1) : ℝ) - τ ℓ) • hB.toL2 (τ ℓ)), ae_all_iff.mpr hterm_coe] with ω hs ht
      rw [hs, Finset.sum_apply]; simp_rw [ht, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    filter_upwards [hB.weightedWienerIncrement_ae_eq_toL2_sub_intervalIntegral hcB s t,
      Lp.coeFn_sub (((t : ℝ) - s) • hB.toL2 t) intL2, Lp.coeFn_smul ((t : ℝ) - s) (hB.toL2 t),
      hB.coeFn_toL2 t, Lp.coeFn_sub sumL2 intL2, hsum_coe] with ω hw hsub1 hsm hBt hsub2 hsum
    rw [hw, hsub1, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hBt,
      show ⇑errL2 ω = ⇑(sumL2 - intL2) ω by rw [herr_eq], hsub2, Pi.sub_apply, hsum,
      approxWeightedWienerIncrement_apply, smul_eq_mul, smul_eq_mul,
      show ∑ ℓ : Fin m, B (τ ℓ) ω = ∑ ℓ : Fin m, B (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω from rfl]
    ring
  rw [← show ‖errL2‖ ^ 2 = ((t : ℝ) - s) ^ 3 / (3 * (m : ℝ) ^ 2) by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    dsimp only [errL2]; rw [hB.norm_sum_leftRiemannError_sq (hτ_mono.monotoneOn _)]
    simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hae_diff] with ω hω; rw [← hω, RCLike.inner_apply, conj_trivial, pow_two]

/-- **Sharp mean-square quadrature error upper bound** `≤ (t - s)³ / (3 m)` (`1 ≤ m`),
attained at `m = 1`. -/
theorem IsPreBrownianReal.integral_sq_weightedWienerIncrement_sub_approx_le
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω))
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, (weightedWienerIncrement B s t ω - approxWeightedWienerIncrement B s t m ω) ^ 2 ∂P ≤
      ((t : ℝ) - s) ^ 3 / (3 * (m : ℝ)) := by
  rw [IsPreBrownianReal.integral_sq_weightedWienerIncrement_sub_approx hB hcB hst hm]
  exact div_three_mul_sq_le_div_three
    (pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) 3) hm

section FiniteDimQuadrature

variable [CompleteSpace H]

/-- Exact squared `L²` quadrature error `= M · (t - s)³ / (3 m²)` for `finiteDimWiener β e`. -/
theorem integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDimWiener
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    (hc : ∀ j : Fin M, ∀ᵐ ω ∂P, Continuous (fun r ↦ β j r ω))
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖weightedWienerIncrement (finiteDimWiener β e) s t ω -
        approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ 2 ∂P =
      (M : ℝ) * ((t : ℝ) - s) ^ 3 / (3 * (m : ℝ) ^ 2) := by
  rw [integral_norm_sq_sum_smul he
    (c := fun j ω ↦ weightedWienerIncrement (β j) s t ω -
      approxWeightedWienerIncrement (β j) s t m ω)
    (by filter_upwards [ae_all_iff.mpr hc] with ω hω
        rw [weightedWienerIncrement_finiteDimWiener e hω,
          approxWeightedWienerIncrement_finiteDimWiener, ← Finset.sum_sub_distrib]
        simp_rw [← sub_smul])
    (fun j ↦ ((hβ j).memLp_weightedWienerIncrement (hc j) hst (by simp)).sub
      ((hβ j).memLp_approxWeightedWienerIncrement s t m (by simp)))
    fun j ↦ IsPreBrownianReal.integral_sq_weightedWienerIncrement_sub_approx
      (hβ j) (hc j) hst hm]; ring

/-- **Sharp finite-dimensional mean-square quadrature error upper bound**
`≤ M · (t - s)³ / (3 m)` (`1 ≤ m`), attained at `m = 1`. -/
theorem integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDimWiener_le
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    (hc : ∀ j : Fin M, ∀ᵐ ω ∂P, Continuous (fun r ↦ β j r ω))
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖weightedWienerIncrement (finiteDimWiener β e) s t ω -
        approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ 2 ∂P ≤
      (M : ℝ) * ((t : ℝ) - s) ^ 3 / (3 * (m : ℝ)) := by
  rw [integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDimWiener hβ he hc hst hm]
  have : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  exact div_three_mul_sq_le_div_three (by positivity) hm

/-- **Sharp order-`(t - s)⁵` specialization**: when `1 ≤ m (t - s)`, squared quadrature error
is at most `(M / 3) (t - s)⁵`, attained whenever `m (t - s) = 1`. -/
theorem integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDim_le_pow_five
    (hβ : ∀ j : Fin M, IsPreBrownianReal (β j) P) (he : Orthonormal ℝ e)
    (hc : ∀ j : Fin M, ∀ᵐ ω ∂P, Continuous (fun r ↦ β j r ω))
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hmh : (1 : ℝ) ≤ (m : ℝ) * ((t : ℝ) - s)) :
    ∫ ω, ‖weightedWienerIncrement (finiteDimWiener β e) s t ω -
        approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω‖ ^ 2 ∂P ≤
      (M : ℝ) / 3 * ((t : ℝ) - s) ^ 5 := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    simp [hmz] at hmh
    linarith
  have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hsq_le : (1 : ℝ) ≤ (m : ℝ) ^ 2 * ((t : ℝ) - s) ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ ((m : ℝ) * ((t : ℝ) - s)) ^ 2 := pow_le_pow_left₀ zero_le_one hmh 2
      _ = (m : ℝ) ^ 2 * ((t : ℝ) - s) ^ 2 := by ring
  rw [integral_norm_sq_weightedWienerIncrement_sub_approx_finiteDimWiener hβ he hc hst hm,
    div_le_iff₀ (by positivity)]
  calc (M : ℝ) * ((t : ℝ) - s) ^ 3
      = (M : ℝ) * ((t : ℝ) - s) ^ 3 * 1 := by ring
    _ ≤ (M : ℝ) * ((t : ℝ) - s) ^ 3 * ((m : ℝ) ^ 2 * ((t : ℝ) - s) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (M : ℝ) / 3 * ((t : ℝ) - s) ^ 5 * (3 * (m : ℝ) ^ 2) := by ring

end FiniteDimQuadrature
end FiniteDimMoments

end PaperLib.ProbabilityTheory
end
