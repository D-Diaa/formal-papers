module

public import PaperLib.Analysis.VeryWeakSolution.Basic
public import TauCeti.Analysis.Distribution.Regularization
public import TauCeti.Analysis.Distribution.Support

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Very Weak Solutions: Regularization Scales, Scaled Mollifiers, and Proposition 2.1

Reusable Layer 3 foundations for Colombeau-style regularization by scaled mollifiers, including:
regularization scales and the shifted logarithmic scale `(1 + |log ε|)⁻¹`; derivative and support
scaling for `ψ_ω`; and Proposition 2.1(i)–(iii) covering regularization of compactly supported
distributions, smooth compactly supported functions, and high-order vanishing-moment approximation
with the first-moment sharpness counterexample.

## Main declarations

* Regularization scales: `VeryWeakSolution.IsRegularizationScale`,
  `VeryWeakSolution.logRegScale`, `VeryWeakSolution.isRegularizationScale_logRegScale`,
  `VeryWeakSolution.IsRegularizationScale.isModerateNet_inv`,
  `VeryWeakSolution.isLogModerateOneAddNet_inv_logRegScale`.
* Scaled mollifiers: `VeryWeakSolution.scaledMollifier`, `VeryWeakSolution.mollifyAtScale`,
  `VeryWeakSolution.tsupport_scaledMollifier_subset`, `VeryWeakSolution.integral_scaledMollifier`,
  `VeryWeakSolution.iteratedFDeriv_scaledMollifier`,
  `VeryWeakSolution.coordinateDeriv_scaledMollifier`.
* Distributional & smooth regularization: `VeryWeakSolution.scaledMollifierTestFunction`,
  `VeryWeakSolution.distributionMollify`,
  `VeryWeakSolution.norm_iteratedFDeriv_distributionMollify_le`,
  `VeryWeakSolution.isModerateSmoothNet_distributionMollify`,
  `VeryWeakSolution.isModerateSmoothNet_mollifyAtScale_of_contDiff`,
  `VeryWeakSolution.HasVanishingMoments`,
  `VeryWeakSolution.norm_iteratedFDeriv_mollifyAtScale_sub_le`,
  `VeryWeakSolution.isNegligibleSmoothNet_mollifyAtScale_sub`, and
  `VeryWeakSolution.exists_not_mollifyAtScale_sq_bound_of_nonzero_first_moment`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ContDiff Topology Convolution Pointwise Distributions

namespace VeryWeakSolution

/-! ### 1. Regularization Scales and the Logarithmic Scale -/

section RegularizationScale

/-- A function `σ : ℝ → ℝ` is a regularization scale if it is positive on `(0, 1]`, tends to `0`
as `ε → 0⁺`, and satisfies a polynomial lower bound `c * ε ^ a ≤ σ ε` on `(0, 1]`. -/
def IsRegularizationScale (σ : ℝ → ℝ) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, 0 < σ ε) ∧ Tendsto σ (𝓝[>] 0) (𝓝 0) ∧
    ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, c * ε ^ a ≤ σ ε

theorem isRegularizationScale_def (σ : ℝ → ℝ) :
    IsRegularizationScale σ =
      ((∀ ε ∈ Ioc (0 : ℝ) 1, 0 < σ ε) ∧ Tendsto σ (𝓝[>] 0) (𝓝 0) ∧
        ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, c * ε ^ a ≤ σ ε) := rfl

@[simp, grind =]
theorem isRegularizationScale_iff {σ : ℝ → ℝ} :
    IsRegularizationScale σ ↔
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 < σ ε) ∧ Tendsto σ (𝓝[>] 0) (𝓝 0) ∧
        ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, c * ε ^ a ≤ σ ε := Iff.rfl

theorem IsRegularizationScale.pos {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : 0 < σ ε := hσ.1 ε hε

theorem IsRegularizationScale.ne_zero {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : σ ε ≠ 0 := (hσ.pos hε).ne'

theorem IsRegularizationScale.tendsto_zero {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) :
    Tendsto σ (𝓝[>] 0) (𝓝 0) := hσ.2.1

theorem IsRegularizationScale.exists_rpow_le {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) :
    ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, c * ε ^ a ≤ σ ε := hσ.2.2

/-- The reciprocal net `ε ↦ (σ ε)⁻¹` of a regularization scale is moderate. -/
theorem IsRegularizationScale.isModerateNet_inv {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) :
    IsModerateNet (fun ε ↦ (σ ε)⁻¹) := by
  obtain ⟨c, hc, a, _, hbd⟩ := hσ.exists_rpow_le
  refine isModerateNet_iff.mpr ⟨Nat.ceil a, c⁻¹, inv_pos.mpr hc, fun ε hε ↦ ?_⟩
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hσ.pos hε).le)]
  calc (σ ε)⁻¹ ≤ (c * ε ^ a)⁻¹ := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hε.1 a)) (hbd ε hε)
    _ = c⁻¹ * ε ^ (-a) := by rw [mul_inv, Real.rpow_neg hε.1.le, mul_comm]
    _ ≤ c⁻¹ * ε ^ (-(Nat.ceil a : ℤ)) := by
        rw [← Real.rpow_intCast ε (-(Nat.ceil a : ℤ))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2
          (by push_cast; linarith [Nat.le_ceil a])) (inv_nonneg.mpr hc.le)

/-- Negative integer powers `ε ↦ (σ ε) ^ (-(k : ℤ))` of a regularization scale form a moderate
net. -/
theorem IsRegularizationScale.isModerateNet_zpow_neg {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ)
    (k : ℕ) : IsModerateNet (fun ε ↦ (σ ε) ^ (-(k : ℤ))) := by
  induction k with
  | zero => simpa using isModerateNet_const (1 : ℝ)
  | succ k ih =>
      have heq : (fun ε ↦ (σ ε) ^ (-((k + 1 : ℕ) : ℤ))) =
          (fun ε ↦ (σ ε)⁻¹) * (fun ε ↦ (σ ε) ^ (-(k : ℤ))) := by
        ext ε; simp only [Pi.mul_apply, zpow_neg, zpow_natCast, pow_succ', mul_inv]
      rw [heq]; exact hσ.isModerateNet_inv.mul ih

/-- The identity function `id` is a regularization scale. -/
theorem isRegularizationScale_id : IsRegularizationScale id :=
  ⟨fun _ hε ↦ hε.1, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, 1, one_pos, 1, one_pos,
    fun _ _ ↦ by simp⟩

/-- Positive power scales `ε ↦ ε ^ a` (`a > 0`) are regularization scales. -/
theorem isRegularizationScale_rpow {a : ℝ} (ha : 0 < a) :
    IsRegularizationScale (fun ε ↦ ε ^ a) :=
  ⟨fun _ hε ↦ Real.rpow_pos_of_pos hε.1 a,
    ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by rw [Real.zero_rpow ha.ne']),
    1, one_pos, a, ha, fun _ _ ↦ by simp⟩

/-- The shifted logarithmic regularization scale `(1 + |Real.log ε|)⁻¹`, which avoids division by
zero at `ε = 1`. -/
def logRegScale (ε : ℝ) : ℝ := (1 + |Real.log ε|)⁻¹

theorem logRegScale_def (ε : ℝ) : logRegScale ε = (1 + |Real.log ε|)⁻¹ := rfl

@[simp, grind =]
theorem logRegScale_apply (ε : ℝ) : logRegScale ε = (1 + |Real.log ε|)⁻¹ := rfl

theorem logRegScale_pos (ε : ℝ) : 0 < logRegScale ε := by
  rw [logRegScale_apply]; exact inv_pos.mpr (by linarith [abs_nonneg (Real.log ε)])

theorem logRegScale_le_one (ε : ℝ) : logRegScale ε ≤ 1 := by
  rw [logRegScale_apply]; exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg (Real.log ε)])

theorem logRegScale_inv (ε : ℝ) : (logRegScale ε)⁻¹ = 1 + |Real.log ε| := by
  rw [logRegScale_apply, inv_inv]

/-- `(logRegScale ε)⁻¹` is shifted-logarithmically moderate on `(0, 1]`. -/
theorem isLogModerateOneAddNet_inv_logRegScale :
    IsLogModerateOneAddNet (fun ε ↦ (logRegScale ε)⁻¹) :=
  isLogModerateOneAddNet_iff.mpr ⟨1, one_pos, fun ε _ ↦ by
    rw [logRegScale_inv, Real.norm_of_nonneg (by positivity), one_mul]⟩

/-- On `(0, 1/2]`, `(logRegScale ε)⁻¹` is bounded by a constant multiple of `|Real.log ε|`. -/
theorem inv_logRegScale_le_mul_abs_log {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    (logRegScale ε)⁻¹ ≤ (1 + (Real.log 2)⁻¹) * |Real.log ε| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log ε ≤ Real.log (1 / 2) := Real.log_le_log hε.1 hε.2
  have habs : Real.log 2 ≤ |Real.log ε| := by
    rw [abs_of_nonpos (Real.log_nonpos hε.1.le (hε.2.trans (by norm_num)))]
    rw [one_div, Real.log_inv] at hle; linarith
  have h1 : 1 ≤ (Real.log 2)⁻¹ * |Real.log ε| := by
    calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ (Real.log 2)⁻¹ * |Real.log ε| := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hlog2).le
  rw [logRegScale_inv]; nlinarith

/-- `logRegScale` is a regularization scale. -/
theorem isRegularizationScale_logRegScale : IsRegularizationScale logRegScale := by
  refine ⟨fun ε _ ↦ logRegScale_pos ε, ?_, 1, one_pos, 1, one_pos, fun ε hε ↦ ?_⟩
  · have hlog : Tendsto (fun ε : ℝ ↦ |Real.log ε|) (𝓝[>] 0) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h1 : Tendsto (fun ε : ℝ ↦ 1 + |Real.log ε|) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.add_atTop hlog
    exact tendsto_inv_atTop_zero.comp h1
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hε.1)
    rw [Real.log_inv] at h1
    have hle : 1 + |Real.log ε| ≤ ε⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hε.1.le hε.2)]; linarith
    simpa [logRegScale_apply] using inv_anti₀ (by linarith [abs_nonneg (Real.log ε)]) hle

end RegularizationScale

/-! ### 2. Scaled Mollifiers and Convolution at Scale -/

section ScaledMollifier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rescaled mollifier `ψ_r(x) = r ^ (-dim E) • ψ (r⁻¹ • x)` on a finite-dimensional real normed
space `E`. -/
def scaledMollifier (ψ : E → F) (r : ℝ) (x : E) : F :=
  r ^ (-(Module.finrank ℝ E : ℤ)) • ψ (r⁻¹ • x)

theorem scaledMollifier_def (ψ : E → F) (r : ℝ) (x : E) :
    scaledMollifier ψ r x = r ^ (-(Module.finrank ℝ E : ℤ)) • ψ (r⁻¹ • x) := rfl

@[simp, grind =]
theorem scaledMollifier_apply (ψ : E → F) (r : ℝ) (x : E) :
    scaledMollifier ψ r x = r ^ (-(Module.finrank ℝ E : ℤ)) • ψ (r⁻¹ • x) := rfl

@[simp]
theorem scaledMollifier_one (ψ : E → F) : scaledMollifier ψ 1 = ψ := by
  ext x; simp

@[simp]
theorem scaledMollifier_zero_left (r : ℝ) : scaledMollifier (0 : E → F) r = 0 := by
  ext x; simp

theorem scaledMollifier_nonneg {ψ : E → ℝ} (hψ : ∀ x, 0 ≤ ψ x) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    0 ≤ scaledMollifier ψ r x := by
  rw [scaledMollifier_apply, smul_eq_mul]
  exact mul_nonneg (zpow_nonneg hr _) (hψ _)

/-- Smoothness passes to `scaledMollifier ψ r`. -/
theorem _root_.ContDiff.scaledMollifier {m : WithTop ℕ∞} {ψ : E → F} (hψ : ContDiff ℝ m ψ)
    (r : ℝ) : ContDiff ℝ m (scaledMollifier ψ r) :=
  contDiff_const.smul (hψ.comp (contDiff_const.smul contDiff_id))

/-- Topological support of a scaled mollifier is contained in the `r`-dilation of `tsupport ψ`. -/
theorem tsupport_scaledMollifier_subset (ψ : E → F) {r : ℝ} (hr : r ≠ 0) :
    tsupport (scaledMollifier ψ r) ⊆ r • tsupport ψ := by
  have hsub : Function.support (scaledMollifier ψ r) ⊆ r • tsupport ψ := fun x hx ↦ by
    refine ⟨r⁻¹ • x, subset_tsupport ψ fun h0 ↦ hx ?_, smul_inv_smul₀ hr x⟩
    simp [scaledMollifier_apply, h0]
  have hcl : IsClosed (r • tsupport ψ) := by
    have heq : (r • tsupport ψ : Set E) = (fun y : E ↦ r • y) '' tsupport ψ := rfl
    rw [heq]
    exact (Homeomorph.smulOfNeZero r hr).isClosed_image.mpr (isClosed_tsupport ψ)
  exact closure_minimal hsub hcl

/-- Compact support passes to `scaledMollifier ψ r` for `r ≠ 0`. -/
theorem _root_.HasCompactSupport.scaledMollifier {ψ : E → F} (hψ : HasCompactSupport ψ) {r : ℝ}
    (hr : r ≠ 0) : HasCompactSupport (scaledMollifier ψ r) :=
  (hψ.isCompact.image (continuous_const_smul r)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_scaledMollifier_subset ψ hr)

/-- Scaling formula for `iteratedFDeriv` of `scaledMollifier ψ r`. -/
theorem iteratedFDeriv_scaledMollifier {k : ℕ} {ψ : E → F} (hψ : ContDiff ℝ k ψ) (r : ℝ) (x : E) :
    iteratedFDeriv ℝ k (scaledMollifier ψ r) x =
      r ^ (-((Module.finrank ℝ E + k : ℕ) : ℤ)) • iteratedFDeriv ℝ k ψ (r⁻¹ • x) := by
  have h1 : scaledMollifier ψ r =
      fun z ↦ r ^ (-(Module.finrank ℝ E : ℤ)) • ψ (r⁻¹ • z) := rfl
  have h2 : ContDiff ℝ k (fun z ↦ ψ (r⁻¹ • z)) := hψ.comp (contDiff_const.smul contDiff_id)
  rw [h1, iteratedFDeriv_const_smul_apply' (f := fun z ↦ ψ (r⁻¹ • z)) h2.contDiffAt,
    iteratedFDeriv_comp_const_smul r⁻¹ hψ, smul_smul]
  rcases eq_or_ne r 0 with rfl | hr
  · rcases k with _ | k
    · simp
    · simp only [inv_zero, zpow_neg, zpow_natCast, Nat.cast_add, Nat.cast_one, neg_add_rev]
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_zpow _ (by omega), zero_smul]
  · congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hr]; congr 1; push_cast; ring

/-- Scaling formula for `coordinateDeriv` of `scaledMollifier ψ r` on `ℝⁿ`. -/
theorem coordinateDeriv_scaledMollifier {n : ℕ} (α : List (Fin n)) {ψ : CoordinateSpace n → F}
    (hψ : ContDiff ℝ α.length ψ) (r : ℝ) (x : CoordinateSpace n) :
    coordinateDeriv α (scaledMollifier ψ r) x =
      r ^ (-((n + α.length : ℕ) : ℤ)) • coordinateDeriv α ψ (r⁻¹ • x) := by
  rw [coordinateDeriv_eq_iteratedFDeriv α (hψ.scaledMollifier r),
    coordinateDeriv_eq_iteratedFDeriv α hψ, iteratedFDeriv_scaledMollifier hψ r x,
    finrank_euclideanSpace_fin]
  rfl

section IntegralAndConvolution

variable [MeasureSpace E]

/-- Mollification of `f : E → F` by a kernel `ψ : E → ℝ` at scale `r`. -/
def mollifyAtScale (ψ : E → ℝ) (r : ℝ) (f : E → F) : E → F :=
  scaledMollifier ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem mollifyAtScale_def (ψ : E → ℝ) (r : ℝ) (f : E → F) :
    mollifyAtScale ψ r f = scaledMollifier ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := rfl

@[simp, grind =]
theorem mollifyAtScale_apply (ψ : E → ℝ) (r : ℝ) (f : E → F) (x : E) :
    mollifyAtScale ψ r f x = ∫ y, scaledMollifier ψ r y • f (x - y) := rfl

/-- Support containment for `mollifyAtScale ψ r f` when both factors have compact support. -/
theorem tsupport_mollifyAtScale_subset {ψ : E → ℝ} {f : E → F} (hψ : HasCompactSupport ψ)
    (hf : HasCompactSupport f) {r : ℝ} (hr : r ≠ 0) :
    tsupport (mollifyAtScale ψ r f) ⊆ r • tsupport ψ + tsupport f := by
  refine closure_minimal ((support_convolution_subset _).trans ?_) ?_
  · exact add_subset_add ((subset_tsupport _).trans (tsupport_scaledMollifier_subset ψ hr))
      (subset_tsupport f)
  · exact ((hψ.isCompact.image (continuous_const_smul r)).add hf.isCompact).isClosed

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Integrability passes to `scaledMollifier ψ r` for `r ≠ 0`. -/
theorem integrable_scaledMollifier {ψ : E → F} (hψ : Integrable ψ volume) {r : ℝ} (hr : r ≠ 0) :
    Integrable (scaledMollifier ψ r) volume :=
  ((hψ.comp_smul (inv_ne_zero hr)).smul _).congr (.of_forall fun _ ↦ rfl)

/-- Scaling leaves the integral of a mollifier invariant for `r > 0`. -/
theorem integral_scaledMollifier (ψ : E → F) {r : ℝ} (hr : 0 < r) :
    ∫ x, scaledMollifier ψ r x = ∫ x, ψ x := by
  simp only [scaledMollifier_apply]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume ψ hr.le, smul_smul,
    zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

/-- Scaling leaves the `L^1` norm `∫ ‖ψ_r‖` invariant for `r > 0`. -/
theorem integral_norm_scaledMollifier (ψ : E → F) {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖scaledMollifier ψ r x‖ = ∫ x, ‖ψ x‖ := by
  have heq : (fun x ↦ ‖scaledMollifier ψ r x‖) = scaledMollifier (fun x ↦ ‖ψ x‖) r := by
    ext x
    rw [scaledMollifier_apply, scaledMollifier_apply, norm_smul, smul_eq_mul,
      Real.norm_of_nonneg (zpow_nonneg hr.le _)]
  rw [heq, integral_scaledMollifier (fun x ↦ ‖ψ x‖) hr]

/-- Change-of-variables representation `(ψ_r ⋆ f)(x) = ∫ y, ψ(y) • f(x - r • y)` for `r > 0`. -/
theorem mollifyAtScale_eq_integral_scale (ψ : E → ℝ) {r : ℝ} (hr : 0 < r) (f : E → F) (x : E) :
    mollifyAtScale ψ r f x = ∫ y, ψ y • f (x - r • y) := by
  have h1 : (fun y ↦ scaledMollifier ψ r y • f (x - y)) =
      fun y ↦ r ^ (-(Module.finrank ℝ E : ℤ)) • (ψ (r⁻¹ • y) • f (x - y)) := by
    ext y; rw [scaledMollifier_apply, smul_eq_mul, mul_smul]
  rw [mollifyAtScale_apply, h1, integral_smul]
  have h2 := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y ↦ ψ y • f (x - r • y)) hr.le
  have h3 : (fun y ↦ ψ (r⁻¹ • y) • f (x - r • (r⁻¹ • y))) =
      fun y ↦ ψ (r⁻¹ • y) • f (x - y) := by
    ext y; rw [smul_inv_smul₀ hr.ne']
  rw [h3] at h2
  rw [h2, smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

end IntegralAndConvolution

end ScaledMollifier

/-! ### 3. Regularization of Compactly Supported Distributions (Proposition 2.1(i)) -/

section DistributionRegularization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Package a smooth compactly supported scalar function `ψ` scaled by `r ≠ 0` as a global test
function on `E`. -/
def scaledMollifierTestFunction {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {r : ℝ} (hr : r ≠ 0) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨scaledMollifier ψ r, hψ.scaledMollifier r, hψc.scaledMollifier hr, fun _ _ ↦ trivial⟩

@[simp]
theorem scaledMollifierTestFunction_apply {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {r : ℝ} (hr : r ≠ 0) (x : E) :
    scaledMollifierTestFunction hψ hψc hr x = scaledMollifier ψ r x := rfl

/-- Regularization `u * ψ_r` of a distribution `u : 𝓓'(⊤, F)` by a smooth compactly supported
mollifier `ψ` at scale `r`, defined via `u.translatePairing` of the reflected kernel. -/
def distributionMollify (u : 𝓓'((⊤ : Opens E), F)) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (r : ℝ) (x : E) : F :=
  if hr : r = 0 then 0
  else u.translatePairing (scaledMollifierTestFunction (ψ := fun y ↦ ψ (-y))
    (hψ.comp contDiff_neg) (hψc.comp_homeomorph (Homeomorph.neg E)) hr) x

theorem distributionMollify_def (u : 𝓓'((⊤ : Opens E), F)) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (r : ℝ) (x : E) :
    distributionMollify u ψ hψ hψc r x =
      if hr : r = 0 then 0
      else u.translatePairing (scaledMollifierTestFunction (ψ := fun y ↦ ψ (-y))
        (hψ.comp contDiff_neg) (hψc.comp_homeomorph (Homeomorph.neg E)) hr) x := rfl

@[simp]
theorem distributionMollify_zero (u : 𝓓'((⊤ : Opens E), F)) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) : distributionMollify u ψ hψ hψc 0 = 0 := by
  ext x; simp [distributionMollify_def]

theorem distributionMollify_apply_of_ne_zero (u : 𝓓'((⊤ : Opens E), F)) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {r : ℝ} (hr : r ≠ 0) (x : E) :
    distributionMollify u ψ hψ hψc r x =
      u.translatePairing (scaledMollifierTestFunction (ψ := fun y ↦ ψ (-y))
        (hψ.comp contDiff_neg) (hψc.comp_homeomorph (Homeomorph.neg E)) hr) x := by
  simp [distributionMollify_def, hr]

/-- Regularization of a distribution by a smooth compactly supported mollifier is `C^∞`. -/
theorem contDiff_distributionMollify (u : 𝓓'((⊤ : Opens E), F)) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (r : ℝ) :
    ContDiff ℝ ∞ (distributionMollify u ψ hψ hψc r) := by
  by_cases hr : r = 0
  · subst hr; rw [distributionMollify_zero]; exact contDiff_const
  · rw [show distributionMollify u ψ hψ hψc r = u.translatePairing
        (scaledMollifierTestFunction (ψ := fun y ↦ ψ (-y)) (hψ.comp contDiff_neg)
          (hψc.comp_homeomorph (Homeomorph.neg E)) hr) from
      funext fun x ↦ distributionMollify_apply_of_ne_zero u ψ hψ hψc hr x]
    rw [← contDiffOn_univ]
    exact (u.contDiffOn_translatePairing _).mono fun x _ y _ ↦ trivial

private def translateTop (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) : 𝓓((⊤ : Opens E), ℝ) :=
  TauCeti.translateTestFunction (Omega := (⊤ : Opens E)) (h := x) (fun _ _ ↦ trivial) φ

private lemma translateTop_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (x y : E) :
    translateTop φ x y = φ (y - x) :=
  TauCeti.translateTestFunction_apply (Omega := (⊤ : Opens E)) (h := x) (fun _ _ ↦ trivial) φ y

/-- Support of `distributionMollify u ψ` lies in `dsupport u + r • tsupport ψ` when `dsupport u`
is compact. -/
theorem tsupport_distributionMollify_subset [FiniteDimensional ℝ E]
    {u : 𝓓'((⊤ : Opens E), F)} (hu : IsCompact (Distribution.dsupport u)) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {r : ℝ} (hr : r ≠ 0) :
    tsupport (distributionMollify u ψ hψ hψc r) ⊆ Distribution.dsupport u + r • tsupport ψ := by
  let ρ : 𝓓((⊤ : Opens E), ℝ) :=
    scaledMollifierTestFunction (ψ := fun y ↦ ψ (-y)) (hψ.comp contDiff_neg)
      (hψc.comp_homeomorph (Homeomorph.neg E)) hr
  refine closure_minimal (fun x hx ↦ ?_)
    ((hu.add (hψc.isCompact.image (continuous_const_smul r))).isClosed)
  by_contra hnot
  apply hx
  rw [distributionMollify_apply_of_ne_zero u ψ hψ hψc hr]
  rw [Distribution.translatePairing_eq u (ρ := ρ) (φ := translateTop ρ x) (translateTop_apply ρ x)]
  refine Distribution.map_eq_zero_of_disjoint_dsupport u (Set.disjoint_left.mpr fun y hy hdu ↦ ?_)
  have hy' : y - x ∈ tsupport (ρ : E → ℝ) := by
    rwa [show (translateTop ρ x : E → ℝ) = fun z ↦ ρ (z - x) from funext (translateTop_apply ρ x),
      TauCeti.tsupport_comp_sub_right] at hy
  have hy'' := tsupport_scaledMollifier_subset (fun z ↦ ψ (-z)) hr hy'
  obtain ⟨z, hz, hzx⟩ := hy''
  have hzneg : -z ∈ tsupport ψ := by
    rw [show (fun w : E ↦ ψ (-w)) = ψ ∘ Homeomorph.neg E from rfl, tsupport_comp_eq_preimage] at hz
    exact hz
  refine hnot ⟨y, hdu, r • (-z), ⟨-z, hzneg, rfl⟩, ?_⟩
  dsimp only at hzx ⊢
  rw [smul_neg, hzx]; abel

private def iteratedFDerivEvalTestFunction (ρ : 𝓓((⊤ : Opens E), ℝ)) (k : ℕ)
    (v : Fin k → E) : 𝓓((⊤ : Opens E), ℝ) where
  toFun y := iteratedFDeriv ℝ k ρ y v
  contDiff' := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ v).contDiff.comp
    (ρ.contDiff.iteratedFDeriv_right (by simp))
  hasCompactSupport' := (ρ.hasCompactSupport.iteratedFDeriv k).comp_left
    (g := fun A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ ↦ A v) rfl
  tsupport_subset' _ _ := trivial

private lemma iteratedFDeriv_translatePairing_apply (T : 𝓓'((⊤ : Opens E), F))
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (k : ℕ) (x : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (T.translatePairing ρ) x v =
      (-1 : ℝ) ^ k • T.translatePairing (iteratedFDerivEvalTestFunction ρ k v) x := by
  induction k generalizing x with
  | zero =>
      simp only [iteratedFDeriv_zero_apply, pow_zero, one_smul]
      exact congrArg (fun φ ↦ T.translatePairing φ x)
        (by ext y; simp [iteratedFDerivEvalTestFunction])
  | succ k ih =>
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (T.translatePairing ρ)) x :=
        ((contDiffOn_univ.mp ((T.contDiffOn_translatePairing ρ).mono
          fun _ _ _ _ ↦ trivial)).differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) x
      rw [iteratedFDeriv_succ_apply_left,
        ← fderiv_continuousMultilinear_apply_const_apply hdiff (Fin.tail v)]
      have hfun : (fun z ↦ iteratedFDeriv ℝ k (T.translatePairing ρ) z (Fin.tail v)) =
          (-1 : ℝ) ^ k • T.translatePairing (iteratedFDerivEvalTestFunction ρ k (Fin.tail v)) :=
        funext fun z ↦ ih z (Fin.tail v)
      rw [hfun, fderiv_const_smul (T.differentiableAt_translatePairing _ fun _ _ ↦ trivial),
        smul_apply, T.fderiv_translatePairing_apply _ (fun _ _ ↦ trivial) (v 0)]
      let φ := iteratedFDerivEvalTestFunction ρ k (Fin.tail v)
      let φx : 𝓓((⊤ : Opens E), ℝ) := translateTop φ x
      rw [Distribution.translatePairing_eq (LineDeriv.lineDerivOp (v 0) T) (ρ := φ) (φ := φx)
        (translateTop_apply φ x), Distribution.lineDerivOp_apply_apply]
      have hφx : T (LineDeriv.lineDerivOp (v 0) φx) =
          T.translatePairing (iteratedFDerivEvalTestFunction ρ (k + 1) v) x := by
        symm
        refine Distribution.translatePairing_eq T fun y ↦ ?_
        rw [TestFunction.lineDerivOp_apply_eq_fderiv,
          show (φx : E → ℝ) = fun z ↦ φ (z - x) from funext (translateTop_apply φ x),
          fderiv_comp_sub (f := (φ : E → ℝ)) x]
        have hφd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (ρ : E → ℝ)) (y - x) :=
          (ρ.contDiff.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (y - x)
        symm
        change iteratedFDeriv ℝ (k + 1) (ρ : E → ℝ) (y - x) v =
          fderiv ℝ (fun z ↦ iteratedFDeriv ℝ k (ρ : E → ℝ) z (Fin.tail v)) (y - x) (v 0)
        rw [fderiv_continuousMultilinear_apply_const_apply hφd, iteratedFDeriv_succ_apply_left]
      rw [map_neg, hφx, pow_succ, mul_smul, neg_one_smul, smul_neg]

private lemma exists_norm_translatePairing_le_of_isCompact_dsupport [FiniteDimensional ℝ E]
    {u : 𝓓'((⊤ : Opens E), F)} (hu : IsCompact (Distribution.dsupport u)) :
    ∃ (N₀ : ℕ) (C₁ : ℝ), 0 < C₁ ∧ ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) {M : ℝ}, 0 ≤ M →
      (∀ m ≤ N₀, ∀ z, ‖iteratedFDeriv ℝ m φ z‖ ≤ M) → ‖u.translatePairing φ x‖ ≤ C₁ * M := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤)
    hu (subset_univ _)
  let K : Compacts E := ⟨tsupport χ, χ.hasCompactSupport.isCompact⟩
  obtain ⟨N₀, C₀, hC₀, huK⟩ := u.exists_norm_apply_le (K := K) (subset_univ _)
  have hχ_bd : ∀ j ≤ N₀, ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ y : E, ‖iteratedFDeriv ℝ j (χ : E → ℝ) y‖ ≤ Mχ := by
    intro j _
    obtain ⟨y₀, hy₀⟩ := (χ.contDiff.continuous_iteratedFDeriv
      (by simp)).norm.exists_forall_ge_of_hasCompactSupport
        (χ.hasCompactSupport.iteratedFDeriv j).norm
    exact ⟨‖iteratedFDeriv ℝ j (χ : E → ℝ) y₀‖, norm_nonneg _, hy₀⟩
  choose Mχ hMχ0 hMχ using hχ_bd
  let B : ℝ := ∑ j ∈ Finset.range (N₀ + 1), if hj : j ≤ N₀ then Mχ j hj else 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hMχ0 j _; exact le_rfl]
  let S : ℝ := (N₀ + 1 : ℝ) * (2 ^ N₀ : ℝ) * B + 1
  have hS : 0 < S := by positivity
  refine ⟨N₀, C₀ * S + 1, by positivity, fun φ x {M} hM hφM ↦ ?_⟩
  let φx : 𝓓((⊤ : Opens E), ℝ) := translateTop φ x
  let η : 𝓓((⊤ : Opens E), ℝ) := TestFunction.smulLeftCLM χ.contDiff φx
  have hu_eq : u φx = u η := by
    refine Distribution.map_eq_map_of_eventuallyEq u ?_
    filter_upwards [hχ] with y hy
    simp [η, TestFunction.smulLeftCLM_apply, hy]
  have hη_supp : tsupport (η : E → ℝ) ⊆ K :=
    (TestFunction.tsupport_smulLeftCLM_subset χ.contDiff φx).trans inter_subset_left
  have hη_bd : ∀ i ≤ N₀, ∀ y : E, ‖iteratedFDeriv ℝ i (η : E → ℝ) y‖ ≤ S * M := by
    intro i hi y
    have hη_eq : (η : E → ℝ) = fun z ↦ χ z • φ (z - x) := by
      ext z; simp [η, TestFunction.smulLeftCLM_apply, φx, translateTop_apply]
    rw [hη_eq]
    refine (norm_iteratedFDeriv_smul_le (χ.contDiff.of_le (by simp))
      ((φ.contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by simp)) y le_rfl).trans ?_
    calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (χ : E → ℝ) y‖ *
            ‖iteratedFDeriv ℝ (i - j) (fun z ↦ φ (z - x)) y‖
        ≤ ∑ j ∈ Finset.range (i + 1), (2 ^ N₀ : ℝ) * B * M := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ N₀ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi
            have hch : (i.choose j : ℝ) ≤ (2 ^ N₀ : ℝ) := by
              have hc : i.choose j ≤ 2 ^ i := Nat.choose_le_two_pow i j
              have hp : 2 ^ i ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by norm_num) hi
              exact_mod_cast hc.trans hp
            have hχ_le : ‖iteratedFDeriv ℝ j (χ : E → ℝ) y‖ ≤ B := by
              refine (hMχ j hj_le y).trans ?_
              have hmem : j ∈ Finset.range (N₀ + 1) :=
                Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
              have hval : (if hj : j ≤ N₀ then Mχ j hj else 0) = Mχ j hj_le := by simp [hj_le]
              rw [← hval]
              exact Finset.single_le_sum (f := fun k ↦ if hk : k ≤ N₀ then Mχ k hk else 0)
                (fun k _ ↦ by split_ifs <;> [exact hMχ0 k _; exact le_rfl]) hmem
            have hφ_le : ‖iteratedFDeriv ℝ (i - j) (fun z ↦ φ (z - x)) y‖ ≤ M := by
              rw [iteratedFDeriv_comp_sub]
              exact hφM (i - j) ((Nat.sub_le i j).trans hi) (y - x)
            gcongr
      _ = (i + 1 : ℝ) * (2 ^ N₀ : ℝ) * B * M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ S * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM
            have hi' : (i + 1 : ℝ) ≤ N₀ + 1 := by exact_mod_cast Nat.succ_le_succ hi
            nlinarith [show (0 : ℝ) ≤ (2 ^ N₀ : ℝ) * B by positivity]
  rw [Distribution.translatePairing_eq u (ρ := φ) (φ := φx) (translateTop_apply φ x), hu_eq]
  refine (huK η hη_supp (S * M) (by positivity) hη_bd).trans ?_
  nlinarith [mul_nonneg hC₀ hS.le]

private lemma norm_iteratedFDeriv_iteratedFDeriv_aux {E' : Type u_1} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F' : Type max u_1 u_2} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E' → F') (m k : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (m + k) f x‖ := by
  induction k generalizing F' f x with
  | zero =>
      rw [add_zero, iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E' F').symm.norm_iteratedFDeriv_comp_left f x m
  | succ k ih =>
      rw [show iteratedFDeriv ℝ (k + 1) f =
          (continuousMultilinearCurryRightEquiv' ℝ k E' F').symm ∘
            iteratedFDeriv ℝ k (fderiv ℝ f) from
          funext fun _ ↦ iteratedFDeriv_succ_eq_comp_right,
        (continuousMultilinearCurryRightEquiv' ℝ k E' F').symm.norm_iteratedFDeriv_comp_left,
        ih (fderiv ℝ f) x, show m + (k + 1) = (m + k) + 1 by omega, norm_iteratedFDeriv_fderiv]

private lemma norm_iteratedFDeriv_iteratedFDeriv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E' → F') (m k : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (m + k) f x‖ := by
  cases k with
  | zero =>
      rw [add_zero, iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E' F').symm.norm_iteratedFDeriv_comp_left f x m
  | succ k =>
      rw [show iteratedFDeriv ℝ (k + 1) f =
          (continuousMultilinearCurryRightEquiv' ℝ k E' F').symm ∘
            iteratedFDeriv ℝ k (fderiv ℝ f) from
          funext fun _ ↦ iteratedFDeriv_succ_eq_comp_right,
        (continuousMultilinearCurryRightEquiv' ℝ k E' F').symm.norm_iteratedFDeriv_comp_left,
        norm_iteratedFDeriv_iteratedFDeriv_aux (fderiv ℝ f) m k x,
        show m + (k + 1) = (m + k) + 1 by omega, norm_iteratedFDeriv_fderiv]

/-- **Proposition 2.1(i) (general normed space):** For a compactly supported distribution `u` and
bounded scale `r ≤ M`, `‖D^k (u * ψ_r)(x)‖ ≤ c * r ^ (-(N + k))` with `N` independent of `k`
and `x`. -/
theorem norm_iteratedFDeriv_distributionMollify_le [FiniteDimensional ℝ E]
    {u : 𝓓'((⊤ : Opens E), F)} (hu : IsCompact (Distribution.dsupport u)) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ N : ℕ, ∀ (k : ℕ) {M : ℝ}, 0 < M → ∃ c > 0, ∀ {r : ℝ}, 0 < r → r ≤ M → ∀ x : E,
      ‖iteratedFDeriv ℝ k (distributionMollify u ψ hψ hψc r) x‖ ≤ c * r ^ (-((N + k : ℕ) : ℤ)) := by
  obtain ⟨N₀, C₁, hC₁, hT⟩ := exists_norm_translatePairing_le_of_isCompact_dsupport hu
  refine ⟨Module.finrank ℝ E + N₀, fun k {M} hM ↦ ?_⟩
  let ψ' : E → ℝ := fun y ↦ ψ (-y)
  have hψ' : ContDiff ℝ ∞ ψ' := hψ.comp contDiff_neg
  have hψ'c : HasCompactSupport ψ' := hψc.comp_homeomorph (Homeomorph.neg E)
  have hψ'_bd : ∀ m ≤ N₀, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : E, ‖iteratedFDeriv ℝ (m + k) ψ' z‖ ≤ B := by
    intro m _
    obtain ⟨z₀, hz₀⟩ := (hψ'.continuous_iteratedFDeriv
      (by simp)).norm.exists_forall_ge_of_hasCompactSupport (hψ'c.iteratedFDeriv (m + k)).norm
    exact ⟨‖iteratedFDeriv ℝ (m + k) ψ' z₀‖, norm_nonneg _, hz₀⟩
  choose B hB0 hB using hψ'_bd
  let Bmax : ℝ := ∑ m ∈ Finset.range (N₀ + 1), if hm : m ≤ N₀ then B m hm else 0
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun m _ ↦ by
    split_ifs <;> [exact hB0 m _; exact le_rfl]
  let c₀ : ℝ := C₁ * (Bmax + 1) * max M 1 ^ N₀
  refine ⟨c₀, by positivity, fun {r} hr0 hrM x ↦ ?_⟩
  have hr_ne : r ≠ 0 := hr0.ne'
  rw [show distributionMollify u ψ hψ hψc r = u.translatePairing
      (scaledMollifierTestFunction hψ' hψ'c hr_ne) from
    funext fun y ↦ distributionMollify_apply_of_ne_zero u ψ hψ hψc hr_ne y]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_translatePairing_apply, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  let ρ := scaledMollifierTestFunction hψ' hψ'c hr_ne
  let L : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ v
  have hL : ‖L‖ ≤ ∏ j, ‖v j‖ := ContinuousLinearMap.opNorm_le_bound L
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun A ↦ by
      simpa [L, mul_comm] using A.le_opNorm v
  let Mbd : ℝ := (Bmax + 1) * max M 1 ^ N₀ * (∏ j, ‖v j‖) *
    r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ))
  have hMbd_nonneg : 0 ≤ Mbd := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by positivity) _))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (zpow_nonneg hr0.le _)
  have hφ_bd : ∀ m ≤ N₀, ∀ z : E,
      ‖iteratedFDeriv ℝ m (iteratedFDerivEvalTestFunction ρ k v : E → ℝ) z‖ ≤ Mbd := by
    intro m hm z
    have hfun : (iteratedFDerivEvalTestFunction ρ k v : E → ℝ) =
        L ∘ iteratedFDeriv ℝ k (ρ : E → ℝ) := funext fun _ ↦ rfl
    rw [hfun]
    have hcomp := L.norm_iteratedFDeriv_comp_left
      ((ρ.contDiff.iteratedFDeriv_right (by simp)).contDiffAt)
      (by simp : (m : WithTop ℕ∞) ≤ ∞) (x := z)
    rw [norm_iteratedFDeriv_iteratedFDeriv] at hcomp
    refine hcomp.trans ?_
    have hscale : ‖iteratedFDeriv ℝ (m + k) (ρ : E → ℝ) z‖ ≤
        (Bmax + 1) * max M 1 ^ N₀ * r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ)) := by
      have hρ_eq : (ρ : E → ℝ) = scaledMollifier ψ' r := rfl
      rw [hρ_eq, iteratedFDeriv_scaledMollifier (hψ'.of_le (by simp)) r z, norm_smul,
        Real.norm_of_nonneg (zpow_nonneg hr0.le _)]
      have hB_le : ‖iteratedFDeriv ℝ (m + k) ψ' (r⁻¹ • z)‖ ≤ Bmax + 1 := by
        have hmem : m ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
        have hval : (if h : m ≤ N₀ then B m h else 0) = B m hm := by simp [hm]
        have h1 : B m hm ≤ Bmax := by
          rw [← hval]
          exact Finset.single_le_sum (f := fun j ↦ if hj : j ≤ N₀ then B j hj else 0)
            (fun j _ ↦ by split_ifs <;> [exact hB0 j _; exact le_rfl]) hmem
        exact (hB m hm (r⁻¹ • z)).trans (by linarith)
      have hzpow : r ^ (-((Module.finrank ℝ E + (m + k) : ℕ) : ℤ)) ≤
          max M 1 ^ N₀ * r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ)) := by
        have hsplit : r ^ (-((Module.finrank ℝ E + (m + k) : ℕ) : ℤ)) =
            r ^ (N₀ - m) * r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ)) := by
          rw [← zpow_natCast r (N₀ - m), ← zpow_add₀ hr_ne]
          congr 1; omega
        rw [hsplit]
        refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hr0.le _)
        calc r ^ (N₀ - m) ≤ (max M 1) ^ (N₀ - m) :=
              pow_le_pow_left₀ hr0.le (hrM.trans (le_max_left M 1)) _
          _ ≤ (max M 1) ^ N₀ := pow_le_pow_right₀ (le_max_right M 1) (Nat.sub_le N₀ m)
      calc r ^ (-((Module.finrank ℝ E + (m + k) : ℕ) : ℤ)) *
            ‖iteratedFDeriv ℝ (m + k) ψ' (r⁻¹ • z)‖
          ≤ (max M 1 ^ N₀ * r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ))) * (Bmax + 1) :=
              mul_le_mul hzpow hB_le (norm_nonneg _) (by positivity)
        _ = (Bmax + 1) * max M 1 ^ N₀ * r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ)) := by
            ring
    calc ‖L‖ * ‖iteratedFDeriv ℝ (m + k) (ρ : E → ℝ) z‖
        ≤ (∏ j, ‖v j‖) * ((Bmax + 1) * max M 1 ^ N₀ *
            r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ))) :=
            mul_le_mul hL hscale (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = Mbd := by simp [Mbd]; ring
  calc ‖u.translatePairing (iteratedFDerivEvalTestFunction ρ k v) x‖
      ≤ C₁ * Mbd := hT (iteratedFDerivEvalTestFunction ρ k v) x hMbd_nonneg hφ_bd
    _ = c₀ * r ^ (-(((Module.finrank ℝ E + N₀) + k : ℕ) : ℤ)) * ∏ i, ‖v i‖ := by
        simp only [Mbd, c₀]; ring

/-- **Proposition 2.1(i) on `ℝⁿ`:** Coordinate-derivative bound
`‖∂^α (u * ψ_{σ(ε)})(x)‖ ≤ c * σ(ε)^(-(N + |α|))` for a compactly supported distribution `u`
and bounded regularization scale `σ`. -/
theorem norm_coordinateDeriv_distributionMollify_le {n : ℕ}
    {u : 𝓓'((⊤ : Opens (CoordinateSpace n)), F)} (hu : IsCompact (Distribution.dsupport u))
    (ψ : CoordinateSpace n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) {M : ℝ}
    (hM : ∀ ε ∈ Ioc (0 : ℝ) 1, σ ε ≤ M) :
    ∃ N : ℕ, ∀ α : List (Fin n), ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : CoordinateSpace n,
      ‖coordinateDeriv α (distributionMollify u ψ hψ hψc (σ ε)) x‖ ≤
        c * (σ ε) ^ (-((N + α.length : ℕ) : ℤ)) := by
  obtain ⟨N, hN⟩ := norm_iteratedFDeriv_distributionMollify_le hu ψ hψ hψc
  have hMpos : 0 < M := lt_of_lt_of_le (hσ.pos ⟨one_pos, le_rfl⟩) (hM 1 ⟨one_pos, le_rfl⟩)
  refine ⟨N, fun α ↦ ?_⟩
  obtain ⟨c, hc, hbd⟩ := hN α.length hMpos
  refine ⟨c, hc, fun ε hε x ↦ ?_⟩
  exact (norm_coordinateDeriv_le α
    ((contDiff_distributionMollify u ψ hψ hψc (σ ε)).of_le (by simp)) x).trans
    (hbd (hσ.pos hε) (hM ε hε) x)

/-- Regularization of a compactly supported distribution along any regularization scale `σ`
is `C^∞`-moderate (without requiring an upper bound on `σ`). -/
theorem isModerateSmoothNet_distributionMollify [FiniteDimensional ℝ E]
    {u : 𝓓'((⊤ : Opens E), F)} (hu : IsCompact (Distribution.dsupport u)) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {σ : ℝ → ℝ}
    (hσ : IsRegularizationScale σ) :
    IsModerateSmoothNet (fun ε ↦ distributionMollify u ψ hψ hψc (σ ε)) := by
  obtain ⟨N₀, C₁, hC₁, hT⟩ := exists_norm_translatePairing_le_of_isCompact_dsupport hu
  refine isModerateSmoothNet_iff.mpr
    ⟨fun ε _ ↦ contDiff_distributionMollify u ψ hψ hψc (σ ε), fun _ _ k ↦ ?_⟩
  let ψ' : E → ℝ := fun y ↦ ψ (-y)
  have hψ' : ContDiff ℝ ∞ ψ' := hψ.comp contDiff_neg
  have hψ'c : HasCompactSupport ψ' := hψc.comp_homeomorph (Homeomorph.neg E)
  have hψ'_bd : ∀ m ≤ N₀, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : E, ‖iteratedFDeriv ℝ (m + k) ψ' z‖ ≤ B := by
    intro m _
    obtain ⟨z₀, hz₀⟩ := (hψ'.continuous_iteratedFDeriv
      (by simp)).norm.exists_forall_ge_of_hasCompactSupport (hψ'c.iteratedFDeriv (m + k)).norm
    exact ⟨‖iteratedFDeriv ℝ (m + k) ψ' z₀‖, norm_nonneg _, hz₀⟩
  choose B hB0 hB using hψ'_bd
  let Bmax : ℝ := ∑ m ∈ Finset.range (N₀ + 1), if hm : m ≤ N₀ then B m hm else 0
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun m _ ↦ by
    split_ifs <;> [exact hB0 m _; exact le_rfl]
  let d := Module.finrank ℝ E
  let sumPowers : ℝ → ℝ :=
    ∑ m ∈ Finset.range (N₀ + 1), fun ε ↦ (σ ε) ^ (-((d + m + k : ℕ) : ℤ))
  have hsum_mod : IsModerateNet sumPowers :=
    IsModerateNet.sum (Finset.range (N₀ + 1)) fun m _ ↦ hσ.isModerateNet_zpow_neg (d + m + k)
  obtain ⟨N, c, hc, hsum_bd⟩ := isModerateNet_iff.mp hsum_mod
  refine ⟨N, C₁ * (Bmax + 1) * c + 1, by positivity, fun ε hε x _ ↦ ?_⟩
  have hr0 : 0 < σ ε := hσ.pos hε
  have hr_ne : σ ε ≠ 0 := hr0.ne'
  rw [show distributionMollify u ψ hψ hψc (σ ε) = u.translatePairing
      (scaledMollifierTestFunction hψ' hψ'c hr_ne) from
    funext fun y ↦ distributionMollify_apply_of_ne_zero u ψ hψ hψc hr_ne y]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by positivity) (zpow_nonneg hε.1.le _)) fun v ↦ ?_
  rw [iteratedFDeriv_translatePairing_apply, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  let ρ := scaledMollifierTestFunction hψ' hψ'c hr_ne
  let L : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ v
  have hL : ‖L‖ ≤ ∏ j, ‖v j‖ := ContinuousLinearMap.opNorm_le_bound L
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun A ↦ by
      simpa [L, mul_comm] using A.le_opNorm v
  let Mbd : ℝ := (Bmax + 1) * sumPowers ε * (∏ j, ‖v j‖)
  have hsum_nonneg : 0 ≤ sumPowers ε := by
    dsimp only [sumPowers]
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun m _ ↦ zpow_nonneg hr0.le _
  have hMbd_nonneg : 0 ≤ Mbd := mul_nonneg (mul_nonneg (by linarith) hsum_nonneg)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hφ_bd : ∀ m ≤ N₀, ∀ z : E,
      ‖iteratedFDeriv ℝ m (iteratedFDerivEvalTestFunction ρ k v : E → ℝ) z‖ ≤ Mbd := by
    intro m hm z
    have hfun : (iteratedFDerivEvalTestFunction ρ k v : E → ℝ) =
        L ∘ iteratedFDeriv ℝ k (ρ : E → ℝ) := funext fun _ ↦ rfl
    rw [hfun]
    have hcomp := L.norm_iteratedFDeriv_comp_left
      ((ρ.contDiff.iteratedFDeriv_right (by simp)).contDiffAt)
      (by simp : (m : WithTop ℕ∞) ≤ ∞) (x := z)
    rw [norm_iteratedFDeriv_iteratedFDeriv] at hcomp
    refine hcomp.trans ?_
    have hρ_eq : (ρ : E → ℝ) = scaledMollifier ψ' (σ ε) := rfl
    rw [hρ_eq, iteratedFDeriv_scaledMollifier (hψ'.of_le (by simp)) (σ ε) z, norm_smul,
      Real.norm_of_nonneg (zpow_nonneg hr0.le _)]
    have hm_mem : m ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hB_le : ‖iteratedFDeriv ℝ (m + k) ψ' ((σ ε)⁻¹ • z)‖ ≤ Bmax + 1 := by
      have hval : (if h : m ≤ N₀ then B m h else 0) = B m hm := by simp [hm]
      have h1 : B m hm ≤ Bmax := by
        rw [← hval]
        exact Finset.single_le_sum (f := fun j ↦ if hj : j ≤ N₀ then B j hj else 0)
          (fun j _ ↦ by split_ifs <;> [exact hB0 j _; exact le_rfl]) hm_mem
      exact (hB m hm ((σ ε)⁻¹ • z)).trans (by linarith)
    have hp_le : (σ ε) ^ (-((d + (m + k) : ℕ) : ℤ)) ≤ sumPowers ε := by
      dsimp only [sumPowers]
      rw [Finset.sum_apply, show d + (m + k) = d + m + k by omega]
      exact Finset.single_le_sum (f := fun j ↦ (σ ε) ^ (-((d + j + k : ℕ) : ℤ)))
        (fun j _ ↦ zpow_nonneg hr0.le _) hm_mem
    have hscale : (σ ε) ^ (-((d + (m + k) : ℕ) : ℤ)) *
        ‖iteratedFDeriv ℝ (m + k) ψ' ((σ ε)⁻¹ • z)‖ ≤ (Bmax + 1) * sumPowers ε := by
      calc (σ ε) ^ (-((d + (m + k) : ℕ) : ℤ)) * ‖iteratedFDeriv ℝ (m + k) ψ' ((σ ε)⁻¹ • z)‖
          ≤ sumPowers ε * (Bmax + 1) := mul_le_mul hp_le hB_le (norm_nonneg _) hsum_nonneg
        _ = (Bmax + 1) * sumPowers ε := by ring
    calc ‖L‖ * ((σ ε) ^ (-((d + (m + k) : ℕ) : ℤ)) *
          ‖iteratedFDeriv ℝ (m + k) ψ' ((σ ε)⁻¹ • z)‖)
        ≤ (∏ j, ‖v j‖) * ((Bmax + 1) * sumPowers ε) :=
            mul_le_mul hL hscale (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = Mbd := by simp [Mbd]; ring
  have hsum_norm : sumPowers ε ≤ c * ε ^ (-(N : ℤ)) := by
    simpa [Real.norm_of_nonneg hsum_nonneg] using hsum_bd ε hε
  calc ‖u.translatePairing (iteratedFDerivEvalTestFunction ρ k v) x‖
      ≤ C₁ * Mbd := hT (iteratedFDerivEvalTestFunction ρ k v) x hMbd_nonneg hφ_bd
    _ = C₁ * (Bmax + 1) * sumPowers ε * (∏ i, ‖v i‖) := by simp [Mbd]; ring
    _ ≤ ((C₁ * (Bmax + 1) * c + 1) * ε ^ (-(N : ℤ))) * (∏ i, ‖v i‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        calc C₁ * (Bmax + 1) * sumPowers ε
            ≤ C₁ * (Bmax + 1) * (c * ε ^ (-(N : ℤ))) :=
                mul_le_mul_of_nonneg_left hsum_norm (by positivity)
          _ = C₁ * (Bmax + 1) * c * ε ^ (-(N : ℤ)) := by ring
          _ ≤ (C₁ * (Bmax + 1) * c + 1) * ε ^ (-(N : ℤ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hε.1.le _)

end DistributionRegularization

/-! ### 4. Smooth Compactly Supported Mollification & Moment Approximation (Prop 2.1(ii)–(iii)) -/

section SmoothMollificationAndMoments

section VanishingMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Vanishing moments of all positive orders `1 ≤ k` for a kernel `ψ : E → ℝ`:
for every `k ≥ 1` and every continuous `k`-multilinear form `B : E [×k]→L[ℝ] ℝ`,
`∫ y, ψ y * B (fun _ ↦ y) = 0`. -/
def HasVanishingMoments (ψ : E → ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ,
    ∫ y, ψ y * B (fun _ ↦ y) = 0

theorem hasVanishingMoments_def (ψ : E → ℝ) :
    HasVanishingMoments ψ =
      ∀ (k : ℕ), 1 ≤ k → ∀ B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ,
        ∫ y, ψ y * B (fun _ ↦ y) = 0 := rfl

@[simp, grind =]
theorem hasVanishingMoments_iff {ψ : E → ℝ} :
    HasVanishingMoments ψ ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ,
        ∫ y, ψ y * B (fun _ ↦ y) = 0 := Iff.rfl

/-- Coordinate monomial vanishing moments of all orders `|α| ≥ 1` on `ℝⁿ` imply
`HasVanishingMoments`. -/
theorem hasVanishingMoments_of_coordinate {n : ℕ} {ψ : CoordinateSpace n → ℝ}
    (hψ : Integrable ψ volume)
    (hψ_int : ∀ k : ℕ, Integrable (fun y : CoordinateSpace n ↦ ‖y‖ ^ k * ‖ψ y‖) volume)
    (hmom : ∀ α : List (Fin n), α ≠ [] →
      ∫ y : CoordinateSpace n, (α.map fun j ↦ y j).prod * ψ y = 0) :
    HasVanishingMoments ψ := by
  rw [hasVanishingMoments_iff]
  intro k hk B
  have hB : ∀ y : CoordinateSpace n,
      B (fun _ ↦ y) = ∑ r : Fin k → Fin n, (∏ i : Fin k, y (r i)) *
        B (fun i ↦ EuclideanSpace.single (r i) 1) := by
    intro y
    have hy : (fun _ : Fin k ↦ y) =
        fun _ ↦ ∑ j : Fin n, y j • EuclideanSpace.single j (1 : ℝ) :=
      funext fun _ ↦ by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y).symm
    conv_lhs => rw [hy]
    rw [B.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [B.map_smul_univ, smul_eq_mul]
  simp_rw [hB, Finset.mul_sum]
  have hint : ∀ r : Fin k → Fin n, Integrable (fun y : CoordinateSpace n ↦
      ψ y * ((∏ i : Fin k, y (r i)) * B (fun i ↦ EuclideanSpace.single (r i) 1))) volume := by
    intro r
    refine ((hψ_int k).mul_const |B (fun i ↦ EuclideanSpace.single (r i) 1)|).mono' ?_ ?_
    · have hcont : Continuous fun y : CoordinateSpace n ↦
          (∏ i : Fin k, y (r i)) * B (fun i ↦ EuclideanSpace.single (r i) 1) := by fun_prop
      exact hψ.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine .of_forall fun y ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hprod : |∏ i : Fin k, y (r i)| ≤ ‖y‖ ^ k := by
        rw [Finset.abs_prod]
        calc ∏ i : Fin k, |y (r i)| ≤ ∏ _i : Fin k, ‖y‖ := by
              gcongr with i; exact PiLp.norm_apply_le y (r i)
          _ = ‖y‖ ^ k := by simp
      calc |ψ y| * (|∏ i : Fin k, y (r i)| * |B (fun i ↦ EuclideanSpace.single (r i) 1)|)
          ≤ |ψ y| * (‖y‖ ^ k * |B (fun i ↦ EuclideanSpace.single (r i) 1)|) := by
              gcongr
        _ = ‖y‖ ^ k * ‖ψ y‖ * |B (fun i ↦ EuclideanSpace.single (r i) 1)| := by
              rw [Real.norm_eq_abs]; ring
  rw [integral_finsetSum _ fun r _ ↦ hint r]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hterm : (fun y : CoordinateSpace n ↦
      ψ y * ((∏ i : Fin k, y (r i)) * B (fun i ↦ EuclideanSpace.single (r i) 1))) =
      fun y ↦ B (fun i ↦ EuclideanSpace.single (r i) 1) *
        (((List.ofFn r).map fun j ↦ y j).prod * ψ y) := by
    ext y
    have hprod : ((List.ofFn r).map fun j ↦ y j).prod = ∏ i : Fin k, y (r i) := by
      simp [List.prod_ofFn]
    rw [hprod]; ring
  rw [hterm, integral_const_mul, hmom (List.ofFn r) (by simp [Nat.ne_of_gt hk]), mul_zero]

end VanishingMoments

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [OpensMeasurableSpace E]

private lemma integrable_norm_pow_mul_norm_of_hasCompactSupport {ψ : E → ℝ}
    (hψ : Integrable ψ volume) (hψc : HasCompactSupport ψ) (k : ℕ) :
    Integrable (fun y : E ↦ ‖y‖ ^ k * ‖ψ y‖) volume := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  refine (hψ.norm.const_mul (max R 0 ^ k)).mono' ?_ (.of_forall fun y ↦ ?_)
  · exact (continuous_norm.pow k).aestronglyMeasurable.mul hψ.norm.aestronglyMeasurable
  · by_cases hy : ψ y = 0
    · simp [hy]
    · have hyR : ‖y‖ ≤ max R 0 :=
        (mem_closedBall_zero_iff.mp (hR (subset_tsupport ψ hy))).trans (le_max_left R 0)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) k) (norm_nonneg _))]
      gcongr

end Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_mollifyAtScale_right {ψ : E → ℝ} (hψ : Integrable ψ volume)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {r : ℝ} (hr : r ≠ 0)
    (k : ℕ) :
    iteratedFDeriv ℝ k (mollifyAtScale ψ r f) =
      scaledMollifier ψ r ⋆[
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F F).comp
          (ContinuousLinearMap.lsmul ℝ ℝ), volume] iteratedFDeriv ℝ k f :=
  hfc.iteratedFDeriv_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_scaledMollifier hψ hr).locallyIntegrable hf (by simp)

/-- **Proposition 2.1(ii):** Mollifying a `C^∞_c` function `f` by an integrable kernel `ψ` yields
uniformly bounded derivatives of all orders for all `r > 0`. -/
theorem norm_iteratedFDeriv_mollifyAtScale_le {ψ : E → ℝ} (hψ : Integrable ψ volume)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (k : ℕ) :
    ∃ c > 0, ∀ {r : ℝ}, 0 < r → ∀ x : E,
      ‖iteratedFDeriv ℝ k (mollifyAtScale ψ r f) x‖ ≤ c := by
  obtain ⟨x₀, hx₀⟩ := (hf.continuous_iteratedFDeriv
    (by simp)).norm.exists_forall_ge_of_hasCompactSupport (hfc.iteratedFDeriv k).norm
  let M : ℝ := ‖iteratedFDeriv ℝ k f x₀‖
  have hM : 0 ≤ M := norm_nonneg _
  refine ⟨(∫ y, ‖ψ y‖) * M + 1, by positivity, fun {r} hr x ↦ ?_⟩
  rw [iteratedFDeriv_mollifyAtScale_right hψ hf hfc hr.ne' k, convolution_def]
  have hint : Integrable (fun y ↦ ‖scaledMollifier ψ r y‖ * M) volume :=
    (integrable_scaledMollifier hψ hr.ne').norm.mul_const M
  refine (norm_integral_le_of_norm_le hint (.of_forall fun y ↦ ?_)).trans ?_
  · simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    refine ((ContinuousLinearMap.compContinuousMultilinearMap (ContinuousLinearMap.lsmul ℝ ℝ
      (scaledMollifier ψ r y)) (iteratedFDeriv ℝ k f (x - y))).opNorm_le_bound
      (mul_nonneg (norm_nonneg _) hM) fun m ↦ ?_)
    calc ‖scaledMollifier ψ r y • iteratedFDeriv ℝ k f (x - y) m‖
        = ‖scaledMollifier ψ r y‖ * ‖iteratedFDeriv ℝ k f (x - y) m‖ := norm_smul _ _
      _ ≤ ‖scaledMollifier ψ r y‖ * (‖iteratedFDeriv ℝ k f (x - y)‖ * ∏ i, ‖m i‖) :=
          mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ k f (x - y)).le_opNorm m) (norm_nonneg _)
      _ ≤ ‖scaledMollifier ψ r y‖ * (M * ∏ i, ‖m i‖) := by
          gcongr; exact hx₀ (x - y)
      _ = (‖scaledMollifier ψ r y‖ * M) * ∏ i, ‖m i‖ := by ring
  · rw [integral_mul_const, integral_norm_scaledMollifier ψ hr]; linarith

/-- Mollification of a `C^∞_c` function along any positive scale net is `C^∞`-moderate. -/
theorem isModerateSmoothNet_mollifyAtScale_of_contDiff {ψ : E → ℝ} (hψ : Integrable ψ volume)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {σ : ℝ → ℝ}
    (hσ : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < σ ε) :
    IsModerateSmoothNet (fun ε ↦ mollifyAtScale ψ (σ ε) f) := by
  refine isModerateSmoothNet_iff.mpr ⟨fun ε hε ↦ ?_, fun _ _ k ↦ ?_⟩
  · exact hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_scaledMollifier hψ (hσ ε hε).ne').locallyIntegrable hf
  · obtain ⟨c, hc, hbd⟩ := norm_iteratedFDeriv_mollifyAtScale_le hψ hf hfc k
    exact ⟨0, c, hc, fun ε hε x _ ↦ by simpa using hbd (hσ ε hε) x⟩

/-- Coordinate-derivative uniform bound for mollifications of `C^∞_c` functions on `ℝⁿ`. -/
theorem norm_coordinateDeriv_mollifyAtScale_le {n : ℕ} {ψ : CoordinateSpace n → ℝ}
    (hψ : Integrable ψ volume) {f : CoordinateSpace n → F} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (α : List (Fin n)) :
    ∃ c > 0, ∀ {r : ℝ}, 0 < r → ∀ x : CoordinateSpace n,
      ‖coordinateDeriv α (mollifyAtScale ψ r f) x‖ ≤ c := by
  obtain ⟨c, hc, hbd⟩ := norm_iteratedFDeriv_mollifyAtScale_le hψ hf hfc α.length
  refine ⟨c, hc, fun {r} hr x ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (mollifyAtScale ψ r f) :=
    hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_scaledMollifier hψ hr.ne').locallyIntegrable hf
  exact (norm_coordinateDeriv_le α (hsm.of_le (by simp)) x).trans (hbd hr x)

variable [CompleteSpace F]

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma integral_smul_multilinear_eq_zero_of_hasVanishingMoments {ψ : E → ℝ}
    (hψ : Integrable ψ volume) (hψc : HasCompactSupport ψ) (hmom : HasVanishingMoments ψ)
    {k : ℕ} (hk : 1 ≤ k) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) G) :
    ∫ y, ψ y • B (fun _ ↦ y) = 0 := by
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr fun ℓ ↦ ?_
  have hint : Integrable (fun y ↦ ψ y • B (fun _ ↦ y)) volume := by
    have hB : Continuous fun y : E ↦ B (fun _ ↦ y) :=
      B.cont.comp (continuous_pi fun _ ↦ continuous_id)
    refine ((integrable_norm_pow_mul_norm_of_hasCompactSupport hψ hψc k).const_mul ‖B‖).mono'
      (hψ.aestronglyMeasurable.smul hB.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |ψ y| * ‖B (fun _ ↦ y)‖ ≤ |ψ y| * (‖B‖ * ∏ _i : Fin k, ‖y‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) (abs_nonneg _)
      _ = ‖B‖ * (‖y‖ ^ k * ‖ψ y‖) := by simp [Real.norm_eq_abs]; ring
  rw [← ℓ.integral_comp_comm hint]
  convert hmom k hk (ℓ.compContinuousMultilinearMap B) using 2
  simp [smul_eq_mul]

/-- **Proposition 2.1(iii) (general normed space):** If `f` is `C^∞_c` and `ψ` is integrable with
compact support, `∫ ψ = 1`, and vanishing moments of all orders `≥ 1`, then for all `k, q : ℕ`,
`‖D^k (f * ψ_r - f)(x)‖ ≤ c * r ^ q` uniformly in `x` for all `r > 0`. -/
theorem norm_iteratedFDeriv_mollifyAtScale_sub_le {ψ : E → ℝ} (hψ : Integrable ψ volume)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ y, ψ y = 1) (hmom : HasVanishingMoments ψ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (k q : ℕ) :
    ∃ c > 0, ∀ {r : ℝ}, 0 < r → ∀ x : E,
      ‖iteratedFDeriv ℝ k (mollifyAtScale ψ r f - f) x‖ ≤ c * r ^ q := by
  let g := iteratedFDeriv ℝ k f
  have hg : ContDiff ℝ ∞ g := hf.iteratedFDeriv_right (by simp)
  have hgc : HasCompactSupport g := hfc.iteratedFDeriv k
  have hderiv_eq : ∀ {r : ℝ} (hr : 0 < r) (x : E),
      iteratedFDeriv ℝ k (mollifyAtScale ψ r f - f) x =
        ∫ y, ψ y • (g (x - r • y) - g x) := by
    intro r hr x
    have hsm : ContDiff ℝ ∞ (mollifyAtScale ψ r f) :=
      hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_scaledMollifier hψ hr.ne').locallyIntegrable hf
    rw [iteratedFDeriv_sub_apply (hsm.of_le (by simp)).contDiffAt
      (hf.of_le (by simp)).contDiffAt, iteratedFDeriv_mollifyAtScale_right hψ hf hfc hr.ne' k]
    have hconv_eq : (scaledMollifier ψ r ⋆[
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F F).comp
          (ContinuousLinearMap.lsmul ℝ ℝ), volume] g) x = mollifyAtScale ψ r g x := by
      simp only [convolution_def, mollifyAtScale_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      ext m; rfl
    rw [hconv_eq, mollifyAtScale_eq_integral_scale ψ hr g x]
    have hsub : g x = ∫ y, ψ y • g x := by rw [integral_smul_const, hψ1, one_smul]
    obtain ⟨z₀, hz₀⟩ := hg.continuous.norm.exists_forall_ge_of_hasCompactSupport hgc.norm
    have hint1 : Integrable (fun y ↦ ψ y • g (x - r • y)) volume := by
      have hcont : Continuous fun y : E ↦ g (x - r • y) :=
        hg.continuous.comp (continuous_const.sub (continuous_const_smul r))
      refine (hψ.norm.mul_const ‖g z₀‖).mono'
        (hψ.aestronglyMeasurable.smul hcont.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hz₀ _) (abs_nonneg _)
    have hint2 : Integrable (fun y ↦ ψ y • g x) volume := hψ.smul_const (g x)
    conv_lhs => rhs; rw [show iteratedFDeriv ℝ k f x = ∫ y, ψ y • g x from hsub]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (.of_forall fun y ↦ (smul_sub _ _ _).symm)
  rcases q with _ | m
  · obtain ⟨z₀, hz₀⟩ := hg.continuous.norm.exists_forall_ge_of_hasCompactSupport hgc.norm
    let M₀ : ℝ := ‖g z₀‖
    refine ⟨(2 * M₀) * (∫ y, ‖ψ y‖) + 1, by positivity, fun {r} hr x ↦ ?_⟩
    rw [hderiv_eq hr x, pow_zero, mul_one]
    have hint : Integrable (fun y ↦ ‖ψ y‖ * (2 * M₀)) volume := hψ.norm.mul_const (2 * M₀)
    refine (norm_integral_le_of_norm_le hint (.of_forall fun y ↦ ?_)).trans ?_
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      linarith [hz₀ (x - r • y), hz₀ x]
    · rw [integral_mul_const]; linarith
  · have hg_m : ContDiff ℝ ∞ (iteratedFDeriv ℝ (m + 1) g) :=
      hg.iteratedFDeriv_right (by simp)
    have hgc_m : HasCompactSupport (iteratedFDeriv ℝ (m + 1) g) := hgc.iteratedFDeriv (m + 1)
    obtain ⟨z₀, hz₀⟩ := hg_m.continuous.norm.exists_forall_ge_of_hasCompactSupport hgc_m.norm
    let M₁ : ℝ := ‖iteratedFDeriv ℝ (m + 1) g z₀‖
    have hM₁ : 0 ≤ M₁ := norm_nonneg _
    have hint_pow : Integrable (fun y : E ↦ ‖y‖ ^ (m + 1) * ‖ψ y‖) volume :=
      integrable_norm_pow_mul_norm_of_hasCompactSupport hψ hψc (m + 1)
    let J : ℝ := ∫ y : E, ‖y‖ ^ (m + 1) * ‖ψ y‖
    have hJ : 0 ≤ J :=
      integral_nonneg fun y ↦ mul_nonneg (pow_nonneg (norm_nonneg y) _) (norm_nonneg _)
    refine ⟨(m.factorial : ℝ)⁻¹ * M₁ * J + 1, by positivity, fun {r} hr x ↦ ?_⟩
    rw [hderiv_eq hr x]
    let B := fun (j : ℕ) (y : E) ↦
      ((j + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (j + 1) g x (fun _ ↦ -(r • y))
    let R := fun y : E ↦ (m.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (x + t • (-(r • y))) (fun _ ↦ -(r • y))
    have htaylor : ∀ y : E, g (x - r • y) - g x = (∑ j ∈ Finset.range m, B j y) + R y := by
      intro y
      have hT := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := x) (y := -(r • y))
        (n := m) fun t _ ↦ (hg.of_le (by simp)).contDiffAt
      rw [show x - r • y = x + -(r • y) from sub_eq_add_neg x (r • y), hT, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul]
      abel
    have hT_int : ∀ j : ℕ, Integrable (fun y ↦ ψ y • B j y) volume := fun j ↦ by
      have hB : Continuous fun y : E ↦ B j y := by
        dsimp only [B]
        fun_prop
      have hint_j := integrable_norm_pow_mul_norm_of_hasCompactSupport hψ hψc (j + 1)
      refine (hint_j.const_mul
          (((j + 1).factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (j + 1) g x‖ * r ^ (j + 1))).mono'
        (hψ.aestronglyMeasurable.smul hB.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      simp only [B, norm_smul, Real.norm_eq_abs]
      have hnorm : ‖iteratedFDeriv ℝ (j + 1) g x (fun _ ↦ -(r • y))‖ ≤
          ‖iteratedFDeriv ℝ (j + 1) g x‖ * (r * ‖y‖) ^ (j + 1) := by
        refine ((iteratedFDeriv ℝ (j + 1) g x).le_opNorm _).trans_eq ?_
        simp only [norm_neg, norm_smul, Real.norm_of_nonneg hr.le, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      calc |ψ y| * (|((j + 1).factorial : ℝ)⁻¹| * ‖iteratedFDeriv ℝ (j + 1) g x (fun _ ↦ -(r • y))‖)
          ≤ |ψ y| * (((j + 1).factorial : ℝ)⁻¹ *
              (‖iteratedFDeriv ℝ (j + 1) g x‖ * (r * ‖y‖) ^ (j + 1))) := by
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j + 1).factorial : ℝ)⁻¹)]; gcongr
        _ = ((j + 1).factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ (j + 1) g x‖ * r ^ (j + 1) *
              (‖y‖ ^ (j + 1) * ‖ψ y‖) := by
            rw [mul_pow, Real.norm_eq_abs]; ring
    have hT_zero : ∀ j : ℕ, ∫ y, ψ y • B j y = 0 := fun j ↦ by
      have hBw : ∀ y : E, ψ y • B j y =
          (((j + 1).factorial : ℝ)⁻¹ * (-r) ^ (j + 1)) •
            (ψ y • iteratedFDeriv ℝ (j + 1) g x (fun _ ↦ y)) := fun y ↦ by
        simp only [B]
        have hsm : (fun _ : Fin (j + 1) ↦ -(r • y)) = fun _ ↦ (-r) • y := by
          ext; rw [neg_smul]
        rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, smul_smul, smul_smul, smul_comm, smul_smul]
        congr 1; ring
      simp_rw [hBw, integral_smul]
      rw [integral_smul_multilinear_eq_zero_of_hasVanishingMoments hψ hψc hmom (Nat.succ_pos j),
        smul_zero]
    obtain ⟨z₁, hz₁⟩ := hg.continuous.norm.exists_forall_ge_of_hasCompactSupport hgc.norm
    have hdiff_int : Integrable (fun y ↦ ψ y • (g (x - r • y) - g x)) volume := by
      refine (hψ.norm.mul_const (2 * ‖g z₁‖)).mono'
        (hψ.aestronglyMeasurable.smul
          ((hg.continuous.comp (continuous_const.sub (continuous_const_smul r))).sub
            continuous_const).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith [hz₁ (x - r • y), hz₁ x])) (abs_nonneg _)
    have hsum_int : Integrable (fun y ↦ ∑ j ∈ Finset.range m, ψ y • B j y) volume := by
      simpa only [← Finset.sum_apply] using
        integrable_finsetSum (Finset.range m) (f := fun j y ↦ ψ y • B j y) fun j _ ↦ hT_int j
    have hR_eq : (fun y ↦ ψ y • R y) =
        (fun y ↦ ψ y • (g (x - r • y) - g x)) - (fun y ↦ ∑ j ∈ Finset.range m, ψ y • B j y) := by
      ext y; simp [htaylor y, smul_add, Finset.smul_sum]
    have hR_int : Integrable (fun y ↦ ψ y • R y) volume := hR_eq ▸ hdiff_int.sub hsum_int
    have hint_eq : (∫ y, ψ y • (g (x - r • y) - g x)) = ∫ y, ψ y • R y := by
      have heq1 : (fun y ↦ ψ y • (g (x - r • y) - g x)) =
          (fun y ↦ (∑ j ∈ Finset.range m, ψ y • B j y) + ψ y • R y) := by
        ext y; simp [htaylor y, smul_add, Finset.smul_sum]
      rw [heq1, integral_add hsum_int hR_int]
      have hsum_zero : (∫ y, ∑ j ∈ Finset.range m, ψ y • B j y) = 0 := by
        simpa only [← Finset.sum_apply] using
          (integral_finsetSum (Finset.range m) (f := fun j y ↦ ψ y • B j y)
            fun j _ ↦ hT_int j).trans (Finset.sum_eq_zero fun j _ ↦ hT_zero j)
      rw [hsum_zero, zero_add]
    rw [hint_eq]
    have hbd_int : Integrable (fun y ↦ ((m.factorial : ℝ)⁻¹ * M₁ * r ^ (m + 1)) *
        (‖y‖ ^ (m + 1) * ‖ψ y‖)) volume := hint_pow.const_mul _
    refine (norm_integral_le_of_norm_le hbd_int (.of_forall fun y ↦ ?_)).trans ?_
    · rw [norm_smul, Real.norm_eq_abs]
      have hR_bd : ‖R y‖ ≤ (m.factorial : ℝ)⁻¹ * (M₁ * (r * ‖y‖) ^ (m + 1)) := by
        dsimp only [R]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := M₁ * (r * ‖y‖) ^ (m + 1))
          (f := fun t ↦ (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (x + t • (-(r • y)))
            (fun _ ↦ -(r • y)))
          fun t ht ↦ by
            rw [Set.uIoc_of_le zero_le_one] at ht
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
            have h1t : (1 - t) ^ m ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
            have hderiv_le : ‖iteratedFDeriv ℝ (m + 1) g (x + t • (-(r • y))) (fun _ ↦ -(r • y))‖ ≤
                M₁ * (r * ‖y‖) ^ (m + 1) := by
              refine ((iteratedFDeriv ℝ (m + 1) g (x + t • (-(r • y)))).le_opNorm _).trans ?_
              simp only [norm_neg, norm_smul, Real.norm_of_nonneg hr.le, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul_of_nonneg_right (hz₀ _) (pow_nonneg (by positivity) _)
            calc (1 - t) ^ m *
                  ‖iteratedFDeriv ℝ (m + 1) g (x + t • (-(r • y))) (fun _ ↦ -(r • y))‖
                ≤ 1 * (M₁ * (r * ‖y‖) ^ (m + 1)) :=
                  mul_le_mul h1t hderiv_le (norm_nonneg _) zero_le_one
              _ = M₁ * (r * ‖y‖) ^ (m + 1) := one_mul _
        simpa using hI
      calc |ψ y| * ‖R y‖
          ≤ |ψ y| * ((m.factorial : ℝ)⁻¹ * (M₁ * (r * ‖y‖) ^ (m + 1))) :=
            mul_le_mul_of_nonneg_left hR_bd (abs_nonneg _)
        _ = (m.factorial : ℝ)⁻¹ * M₁ * r ^ (m + 1) * (‖y‖ ^ (m + 1) * ‖ψ y‖) := by
            rw [mul_pow, Real.norm_eq_abs]; ring
    · rw [integral_const_mul]
      calc (m.factorial : ℝ)⁻¹ * M₁ * r ^ (m + 1) * J
          = ((m.factorial : ℝ)⁻¹ * M₁ * J) * r ^ (m + 1) := by ring
        _ ≤ ((m.factorial : ℝ)⁻¹ * M₁ * J + 1) * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.le _)

/-- **Proposition 2.1(iii) on `ℝⁿ`:** Coordinate-derivative error bound
`‖∂^α (f * ψ_r - f)(x)‖ ≤ c * r ^ q`. -/
theorem norm_coordinateDeriv_mollifyAtScale_sub_le {n : ℕ} {ψ : CoordinateSpace n → ℝ}
    (hψ : Integrable ψ volume) (hψc : HasCompactSupport ψ) (hψ1 : ∫ y, ψ y = 1)
    (hmom : HasVanishingMoments ψ) {f : CoordinateSpace n → F} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (α : List (Fin n)) (q : ℕ) :
    ∃ c > 0, ∀ {r : ℝ}, 0 < r → ∀ x : CoordinateSpace n,
      ‖coordinateDeriv α (mollifyAtScale ψ r f - f) x‖ ≤ c * r ^ q := by
  obtain ⟨c, hc, hbd⟩ :=
    norm_iteratedFDeriv_mollifyAtScale_sub_le hψ hψc hψ1 hmom hf hfc α.length q
  refine ⟨c, hc, fun {r} hr x ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (mollifyAtScale ψ r f - f) :=
    (hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_scaledMollifier hψ hr.ne').locallyIntegrable hf).sub hf
  exact (norm_coordinateDeriv_le α (hsm.of_le (by simp)) x).trans (hbd hr x)

/-- High-order moment approximation along a polynomially decaying scale (`σ ε ≤ c * ε ^ b`)
yields `C^∞`-negligibility of `f * ψ_{σ(ε)} - f`. -/
theorem isNegligibleSmoothNet_mollifyAtScale_sub {ψ : E → ℝ} (hψ : Integrable ψ volume)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ y, ψ y = 1) (hmom : HasVanishingMoments ψ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {σ : ℝ → ℝ}
    (hσ_pos : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < σ ε)
    (hσ_le : ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, σ ε ≤ c * ε ^ b) :
    IsNegligibleSmoothNet (fun ε ↦ mollifyAtScale ψ (σ ε) f - f) := by
  obtain ⟨cσ, hcσ, b, hb, hbd_σ⟩ := hσ_le
  refine isNegligibleSmoothNet_iff.mpr ⟨fun ε hε ↦ ?_, fun _ _ k q ↦ ?_⟩
  · exact (hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_scaledMollifier hψ (hσ_pos ε hε).ne').locallyIntegrable hf).sub hf
  · let m : ℕ := Nat.ceil ((q : ℝ) / b)
    obtain ⟨c, hc, hbd⟩ := norm_iteratedFDeriv_mollifyAtScale_sub_le hψ hψc hψ1 hmom hf hfc k m
    refine ⟨c * cσ ^ m, by positivity, fun ε hε x _ ↦ ?_⟩
    have hm_le : (q : ℝ) ≤ (m : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    have hpow : (σ ε) ^ m ≤ cσ ^ m * ε ^ q := by
      calc (σ ε) ^ m ≤ (cσ * ε ^ b) ^ m :=
            pow_le_pow_left₀ (hσ_pos ε hε).le (hbd_σ ε hε) m
        _ = cσ ^ m * (ε ^ b) ^ m := mul_pow _ _ _
        _ = cσ ^ m * ε ^ (b * (m : ℝ)) := by
            rw [← Real.rpow_natCast (ε ^ b) m, ← Real.rpow_mul hε.1.le]
        _ ≤ cσ ^ m * ε ^ (q : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith))
              (pow_nonneg hcσ.le m)
        _ = cσ ^ m * ε ^ q := by rw [Real.rpow_natCast]
    calc ‖iteratedFDeriv ℝ k (mollifyAtScale ψ (σ ε) f - f) x‖
        ≤ c * (σ ε) ^ m := hbd (hσ_pos ε hε) x
      _ ≤ c * (cσ ^ m * ε ^ q) := mul_le_mul_of_nonneg_left hpow hc.le
      _ = c * cσ ^ m * ε ^ q := by ring

/-- **Sharpness witness for the vanishing-moments condition:**
requiring only `|\alpha| > 1` is insufficient, since a nonzero first moment (`|\alpha| = 1`)
leaves an `\Omega(r)` error that fails `O(r^2)`. -/
theorem exists_not_mollifyAtScale_sq_bound_of_nonzero_first_moment :
    ∃ (ψ f : CoordinateSpace 1 → ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ y, ψ y = 1) ∧ (∫ y, y 0 * ψ y ≠ 0) ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ c > 0, ∃ r ∈ Ioc (0 : ℝ) 1, c * r ^ 2 < ‖mollifyAtScale ψ r f 0 - f 0‖ := by
  let c₀ : CoordinateSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let bψ : ContDiffBump c₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hbψ_int : Integrable (bψ : CoordinateSpace 1 → ℝ) volume :=
    bψ.continuous.integrable_of_hasCompactSupport bψ.hasCompactSupport
  let I : ℝ := ∫ y, bψ y
  have hI_pos : 0 < I := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ bψ.nonneg (x := y)) hbψ_int, bψ.support_eq]
    exact Metric.measure_ball_pos volume c₀ (by norm_num)
  let ψ : CoordinateSpace 1 → ℝ := fun y ↦ I⁻¹ * bψ y
  have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_const.mul bψ.contDiff
  have hψ_supp : HasCompactSupport ψ := bψ.hasCompactSupport.mul_left
  have hψ_int : Integrable ψ volume := hbψ_int.const_mul I⁻¹
  have hψ_1 : ∫ y, ψ y = 1 := by
    rw [integral_const_mul]; exact inv_mul_cancel₀ hI_pos.ne'
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y ↦ mul_nonneg (inv_pos.mpr hI_pos).le bψ.nonneg
  have hψ_loc : ∀ y : CoordinateSpace 1, ψ y ≠ 0 → 1 / 2 < y 0 ∧ ‖y‖ < 3 / 2 := by
    intro y hy
    have hby : bψ y ≠ 0 := fun h0 ↦ hy (by simp [ψ, h0])
    have hy_ball : y ∈ Metric.ball c₀ (1 / 2) := by rwa [← bψ.support_eq]
    have hdist : ‖y - c₀‖ < 1 / 2 := by simpa [dist_eq_norm] using hy_ball
    have hc0_norm : ‖c₀‖ = 1 := by simp [c₀]
    have hy_coord : |y 0 - 1| ≤ ‖y - c₀‖ := by
      have hc0_0 : c₀ 0 = 1 := by simp [c₀]
      simpa [hc0_0] using PiLp.norm_apply_le (y - c₀) 0
    have hy0 : 1 / 2 < y 0 := by linarith [abs_sub_lt_iff.mp (hy_coord.trans_lt hdist)]
    have hyn : ‖y‖ < 3 / 2 := by
      calc ‖y‖ = ‖(y - c₀) + c₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ < 1 / 2 + 1 := by linarith
        _ = 3 / 2 := by norm_num
    exact ⟨hy0, hyn⟩
  have hmom_int : Integrable (fun y : CoordinateSpace 1 ↦ y 0 * ψ y) volume := by
    refine (hψ_int.norm.const_mul (3 / 2)).mono'
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.aestronglyMeasurable.mul
        hψ_int.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    by_cases hy : ψ y = 0
    · simp [hy]
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((PiLp.norm_apply_le y 0).trans (hψ_loc y hy).2.le) (norm_nonneg _)
  have hmom_ge : 1 / 2 ≤ ∫ y : CoordinateSpace 1, y 0 * ψ y := by
    have heq : (1 / 2 : ℝ) = ∫ y : CoordinateSpace 1, (1 / 2) * ψ y := by
      rw [integral_const_mul, hψ_1, mul_one]
    rw [heq]
    refine integral_mono (hψ_int.const_mul (1 / 2)) hmom_int fun y ↦ ?_
    by_cases hy : ψ y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (hψ_loc y hy).1.le (hψ_nonneg y)
  let bf : ContDiffBump (0 : CoordinateSpace 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : CoordinateSpace 1 → ℝ := fun y ↦ y 0 * bf y
  have hf_sm : ContDiff ℝ ∞ f :=
    (EuclideanSpace.proj (0 : Fin 1)).contDiff.mul bf.contDiff
  have hf_supp : HasCompactSupport f := bf.hasCompactSupport.mul_left
  refine ⟨ψ, f, hψ_sm, hψ_supp, hψ_1, (by linarith : (∫ y, y 0 * ψ y) ≠ 0), hf_sm, hf_supp,
    fun c hc ↦ ?_⟩
  let r : ℝ := min (1 / 2) (1 / (4 * c))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le1 : r ≤ 1 := hr_half.trans (by norm_num)
  refine ⟨r, ⟨hr_pos, hr_le1⟩, ?_⟩
  have hcalc : mollifyAtScale ψ r f 0 - f 0 = -r * ∫ y : CoordinateSpace 1, y 0 * ψ y := by
    rw [mollifyAtScale_eq_integral_scale ψ hr_pos f 0]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero]
    have hintegrand : (fun y : CoordinateSpace 1 ↦ ψ y • f (0 - r • y)) =
        fun y ↦ (-r) * (y 0 * ψ y) := by
      ext y
      by_cases hy : ψ y = 0
      · simp [hy]
      · have hnorm : ‖-(r • y)‖ ≤ 1 := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le]
          calc r * ‖y‖ ≤ (1 / 2) * (3 / 2) :=
                mul_le_mul hr_half (hψ_loc y hy).2.le (norm_nonneg _) (by norm_num)
            _ ≤ 1 := by norm_num
        have hbf : bf (-(r • y)) = 1 := bf.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
        simp only [f, zero_sub, hbf, mul_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    rw [hintegrand, integral_const_mul]
  rw [hcalc, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos,
    Real.norm_of_nonneg (by linarith)]
  have hcr : c * r ≤ 1 / 4 := by
    calc c * r ≤ c * (1 / (4 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = 1 / 4 := by field_simp [hc.ne']
  calc c * r ^ 2 = (c * r) * r := by ring
    _ ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right hcr hr_pos.le
    _ < r * (1 / 2) := by linarith
    _ ≤ r * ∫ y : CoordinateSpace 1, y 0 * ψ y := mul_le_mul_of_nonneg_left hmom_ge hr_pos.le

end SmoothMollificationAndMoments

end VeryWeakSolution
