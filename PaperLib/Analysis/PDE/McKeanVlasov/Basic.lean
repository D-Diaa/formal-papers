module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Periodic McKean–Vlasov Consistency Operators and Stationary PDE Equivalence

This module develops periodic calculus, periodic convolution, the Gibbs–Boltzmann consistency
operator, stationary PDE equivalence, and orthonormal cosine spectral theory on the 1D torus
`AddCircle L` (`L > 0`).

## Main declarations

* **Torus differentiation and periodic integration by parts**:
  `PaperLib.McKeanVlasov.torusLift`, `PaperLib.McKeanVlasov.torusLift_def`,
  `PaperLib.McKeanVlasov.torusLift_apply`, `PaperLib.McKeanVlasov.periodic_torusLift`,
  `PaperLib.McKeanVlasov.continuous_iff_continuous_torusLift`,
  `PaperLib.McKeanVlasov.torusDeriv`, `PaperLib.McKeanVlasov.torusDeriv_coe_eq`,
  `PaperLib.McKeanVlasov.torusLift_torusDeriv`, `PaperLib.McKeanVlasov.hasDerivAt_torusLift`,
  `PaperLib.McKeanVlasov.torusDeriv_const`, `PaperLib.McKeanVlasov.torusDeriv_add`,
  `PaperLib.McKeanVlasov.torusDeriv_smul`, `PaperLib.McKeanVlasov.torusDeriv_mul`,
  `PaperLib.McKeanVlasov.torusDeriv_log`, `PaperLib.McKeanVlasov.integral_mul_torusDeriv_eq_neg`.
* **Periodic convolution**:
  `PaperLib.McKeanVlasov.periodicConv`, `PaperLib.McKeanVlasov.periodicConv_def`,
  `PaperLib.McKeanVlasov.periodicConv_comm`, `PaperLib.McKeanVlasov.periodicConv_const_right`,
  `PaperLib.McKeanVlasov.integral_periodicConv`, `PaperLib.McKeanVlasov.abs_periodicConv_le`,
  `PaperLib.McKeanVlasov.torusDeriv_periodicConv_right`,
  `PaperLib.McKeanVlasov.contDiff_torusLift_periodicConv`.
* **McKean–Vlasov consistency operator and stationary PDE equivalence**:
  `PaperLib.McKeanVlasov.partitionFun`, `PaperLib.McKeanVlasov.partitionFun_def`,
  `PaperLib.McKeanVlasov.consistencyMap`, `PaperLib.McKeanVlasov.consistencyMap_def`,
  `PaperLib.McKeanVlasov.partitionFun_pos`, `PaperLib.McKeanVlasov.consistencyMap_pos`,
  `PaperLib.McKeanVlasov.integral_consistencyMap_eq_one`,
  `PaperLib.McKeanVlasov.consistencyMap_const`,
  `PaperLib.McKeanVlasov.contDiff_torusLift_consistencyMap`,
  `PaperLib.McKeanVlasov.IsStationaryMcKeanVlasov`,
  `PaperLib.McKeanVlasov.isStationaryMcKeanVlasov_def`,
  `PaperLib.McKeanVlasov.isStationaryMcKeanVlasov_iff`,
  `PaperLib.McKeanVlasov.isStationaryMcKeanVlasov_iff_consistencyMap_eq`.
* **Orthonormal cosine modes and convolution eigenvalues**:
  `PaperLib.McKeanVlasov.torusCosMode`, `PaperLib.McKeanVlasov.torusCosMode_zero`,
  `PaperLib.McKeanVlasov.torusCosMode_coe_succ`,
  `PaperLib.McKeanVlasov.torusCosMode_coe_of_ne_zero`,
  `PaperLib.McKeanVlasov.torusCosMode_neg`, `PaperLib.McKeanVlasov.contDiff_torusLift_torusCosMode`,
  `PaperLib.McKeanVlasov.cosFourierCoeff`, `PaperLib.McKeanVlasov.cosFourierCoeff_def`,
  `PaperLib.McKeanVlasov.integral_torusCosMode_eq_zero`,
  `PaperLib.McKeanVlasov.integral_torusCosMode_mul_eq_ite`,
  `PaperLib.McKeanVlasov.periodicConv_torusCosMode_right`.
* **Non-vacuity and unit-mass sharpness witnesses**:
  `PaperLib.McKeanVlasov.isStationaryMcKeanVlasov_pi_const`,
  `PaperLib.McKeanVlasov.consistencyMap_pi_two_inv_ne`,
  `PaperLib.McKeanVlasov.periodicConv_neg_torusCosMode_pi_one`.

## Source correspondence

Self-contained mathematical development of the 1D periodic McKean–Vlasov consistency operator,
stationary Fokker–Planck PDE equivalence, and cosine spectral theory on `AddCircle L`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff ENNReal

namespace PaperLib.McKeanVlasov

/-! ### 1. Torus Lift, Differentiation, and Periodic Integration by Parts -/

section TorusCalculus

/-- Lift a function on `AddCircle L` to an `L`-periodic function on `ℝ`. -/
@[expose] def torusLift (L : ℝ) (f : AddCircle L → ℝ) (x : ℝ) : ℝ :=
  f (x : AddCircle L)

/-- Definitional unfolding of `torusLift`. -/
theorem torusLift_def (L : ℝ) (f : AddCircle L → ℝ) (x : ℝ) :
    torusLift L f x = f (x : AddCircle L) :=
  by rfl

/-- Evaluation of `torusLift L f` at `x : ℝ`. -/
@[simp]
theorem torusLift_apply (L : ℝ) (f : AddCircle L → ℝ) (x : ℝ) :
    torusLift L f x = f (x : AddCircle L) :=
  by rfl

/-- The lift of any function on `AddCircle L` is `L`-periodic on `ℝ`. -/
theorem periodic_torusLift (L : ℝ) (f : AddCircle L → ℝ) :
    Function.Periodic (torusLift L f) L := fun x ↦ by
  rw [torusLift_apply, AddCircle.coe_add_period, torusLift_apply]

/-- Continuity on `AddCircle L` is equivalent to continuity of the lifted map on `ℝ`. -/
theorem continuous_iff_continuous_torusLift {L : ℝ} {f : AddCircle L → ℝ} :
    Continuous f ↔ Continuous (torusLift L f) :=
  continuous_coinduced_dom

/-- Derivative of a function on `AddCircle L`, descended from `deriv (torusLift L f)`. -/
def torusDeriv (L : ℝ) (f : AddCircle L → ℝ) : AddCircle L → ℝ :=
  (Function.Periodic.deriv (periodic_torusLift L f)).lift

/-- Evaluation of `torusDeriv L f` on a real representative `x : ℝ`. -/
@[simp]
theorem torusDeriv_coe_eq (L : ℝ) (f : AddCircle L → ℝ) (x : ℝ) :
    torusDeriv L f (x : AddCircle L) = deriv (torusLift L f) x :=
  by rfl

/-- Lifting `torusDeriv L f` recovers the real derivative `deriv (torusLift L f)`. -/
theorem torusLift_torusDeriv (L : ℝ) (f : AddCircle L → ℝ) :
    torusLift L (torusDeriv L f) = deriv (torusLift L f) :=
  by rfl

/-- Pointwise `HasDerivAt` for `torusLift L f` expressed via `torusDeriv L f`. -/
theorem hasDerivAt_torusLift {L : ℝ} {f : AddCircle L → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ (torusLift L f) x) :
    HasDerivAt (torusLift L f) (torusDeriv L f (x : AddCircle L)) x := by
  rw [torusDeriv_coe_eq]
  exact hf.hasDerivAt

/-- The torus derivative of a constant function vanishes identically. -/
@[simp]
theorem torusDeriv_const (L c : ℝ) : torusDeriv L (fun _ : AddCircle L ↦ c) = 0 := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [torusDeriv_coe_eq]
    change deriv (fun _ : ℝ ↦ c) x = 0
    simp

/-- Linearity of `torusDeriv` under addition of differentiable torus functions. -/
theorem torusDeriv_add {L : ℝ} {f g : AddCircle L → ℝ}
    (hf : Differentiable ℝ (torusLift L f)) (hg : Differentiable ℝ (torusLift L g)) :
    torusDeriv L (f + g) = torusDeriv L f + torusDeriv L g := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simp only [Pi.add_apply, torusDeriv_coe_eq]
    exact deriv_add (hf x) (hg x)

/-- Scalar multiplication commutes with `torusDeriv`. -/
theorem torusDeriv_smul (L c : ℝ) (f : AddCircle L → ℝ) :
    torusDeriv L (c • f) = c • torusDeriv L f := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simp only [Pi.smul_apply, smul_eq_mul, torusDeriv_coe_eq]
    exact deriv_const_mul_field c

/-- Product rule for `torusDeriv` on differentiable torus functions. -/
theorem torusDeriv_mul {L : ℝ} {f g : AddCircle L → ℝ}
    (hf : Differentiable ℝ (torusLift L f)) (hg : Differentiable ℝ (torusLift L g)) :
    torusDeriv L (f * g) = torusDeriv L f * g + f * torusDeriv L g := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simp only [Pi.mul_apply, Pi.add_apply, torusDeriv_coe_eq]
    exact deriv_mul (hf x) (hg x)

/-- Logarithmic derivative rule for positive `C^1` functions on `AddCircle L`. -/
theorem torusDeriv_log {L : ℝ} {f : AddCircle L → ℝ} (hf : ContDiff ℝ 1 (torusLift L f))
    (hpos : ∀ x, 0 < f x) :
    torusDeriv L (fun y ↦ Real.log (f y)) = fun x ↦ torusDeriv L f x / f x := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [torusDeriv_coe_eq, torusDeriv_coe_eq]
    exact ((hf.differentiable one_ne_zero x).hasDerivAt.log (hpos _).ne').deriv

private lemma intervalIntegral_torusLift {L : ℝ} [Fact (0 < L)] (f : AddCircle L → ℝ) :
    ∫ x in (0 : ℝ)..L, torusLift L f x = ∫ x : AddCircle L, f x := by
  have h := AddCircle.intervalIntegral_preimage L 0 f
  rw [zero_add] at h
  exact h

/-- Periodic integration by parts on `AddCircle L` for `C^1` functions. -/
theorem integral_mul_torusDeriv_eq_neg {L : ℝ} [Fact (0 < L)] {f g : AddCircle L → ℝ}
    (hf : ContDiff ℝ 1 (torusLift L f)) (hg : ContDiff ℝ 1 (torusLift L g)) :
    ∫ x : AddCircle L, f x * torusDeriv L g x =
      -∫ x : AddCircle L, torusDeriv L f x * g x := by
  rw [← intervalIntegral_torusLift (fun x ↦ f x * torusDeriv L g x),
    ← intervalIntegral_torusLift (fun x ↦ torusDeriv L f x * g x)]
  have hderiv_f : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (torusLift L f) (torusLift L (torusDeriv L f) x) x :=
    fun x _ ↦ hasDerivAt_torusLift (hf.differentiable one_ne_zero x)
  have hderiv_g : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (torusLift L g) (torusLift L (torusDeriv L g) x) x :=
    fun x _ ↦ hasDerivAt_torusLift (hg.differentiable one_ne_zero x)
  have hint_f : IntervalIntegrable (torusLift L (torusDeriv L f)) volume 0 L :=
    (hf.continuous_deriv le_rfl).intervalIntegrable 0 L
  have hint_g : IntervalIntegrable (torusLift L (torusDeriv L g)) volume 0 L :=
    (hg.continuous_deriv le_rfl).intervalIntegrable 0 L
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hderiv_f hderiv_g hint_f hint_g
  have hper_f : torusLift L f L = torusLift L f 0 := by
    simpa only [zero_add] using periodic_torusLift L f 0
  have hper_g : torusLift L g L = torusLift L g 0 := by
    simpa only [zero_add] using periodic_torusLift L g 0
  change ∫ x in (0 : ℝ)..L, torusLift L f x * torusLift L (torusDeriv L g) x =
    -∫ x in (0 : ℝ)..L, torusLift L (torusDeriv L f) x * torusLift L g x
  rw [hibp, hper_f, hper_g, sub_self, zero_sub]

end TorusCalculus

/-! ### 2. Periodic Convolution on `AddCircle L` -/

section PeriodicConvolution

/-- Periodic convolution `(W * u)(x) = ∫ y, W (x - y) * u y` on `AddCircle L`. -/
def periodicConv (L : ℝ) [Fact (0 < L)] (W u : AddCircle L → ℝ) (x : AddCircle L) : ℝ :=
  ∫ y : AddCircle L, W (x - y) * u y

/-- Definitional unfolding of `periodicConv`. -/
theorem periodicConv_def (L : ℝ) [Fact (0 < L)] (W u : AddCircle L → ℝ) (x : AddCircle L) :
    periodicConv L W u x = ∫ y : AddCircle L, W (x - y) * u y :=
  by rfl

private lemma periodicConv_eq_convolution (L : ℝ) [Fact (0 < L)] (W u : AddCircle L → ℝ) :
    periodicConv L W u = convolution W u (mul ℝ ℝ) volume := by
  ext x
  rw [periodicConv_def, convolution_mul_swap]

/-- Commutativity of periodic convolution on `AddCircle L`. -/
theorem periodicConv_comm {L : ℝ} [Fact (0 < L)] (W u : AddCircle L → ℝ) :
    periodicConv L W u = periodicConv L u W := by
  ext x
  simp only [periodicConv_def]
  rw [← integral_sub_left_eq_self (fun y ↦ W (x - y) * u y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, mul_comm]

/-- Periodic convolution with a constant function on the right. -/
theorem periodicConv_const_right {L : ℝ} [Fact (0 < L)] (W : AddCircle L → ℝ) (c : ℝ)
    (x : AddCircle L) :
    periodicConv L W (fun _ ↦ c) x = c * ∫ y : AddCircle L, W y := by
  simp only [periodicConv_def, integral_mul_const]
  rw [integral_sub_left_eq_self W volume x, mul_comm]

/-- Fubini identity for the integral of a periodic convolution on `AddCircle L`. -/
theorem integral_periodicConv {L : ℝ} [Fact (0 < L)] {W u : AddCircle L → ℝ}
    (hW : Integrable W) (hu : Integrable u) :
    ∫ x : AddCircle L, periodicConv L W u x =
      (∫ x : AddCircle L, W x) * (∫ y : AddCircle L, u y) := by
  rw [periodicConv_eq_convolution, integral_convolution (mul ℝ ℝ) hW hu]
  rfl

/-- Pointwise `L^∞`–`L^1` bound for periodic convolution on `AddCircle L`. -/
theorem abs_periodicConv_le {L : ℝ} [Fact (0 < L)] {W u : AddCircle L → ℝ} {M : ℝ}
    (hM : ∀ y, |W y| ≤ M) (hu : Integrable u) (x : AddCircle L) :
    |periodicConv L W u x| ≤ M * ∫ y : AddCircle L, |u y| := by
  have hM0 : 0 ≤ M := (abs_nonneg (W 0)).trans (hM 0)
  by_cases hint : Integrable (fun y : AddCircle L ↦ W (x - y) * u y)
  · calc |periodicConv L W u x|
        = ‖∫ y : AddCircle L, W (x - y) * u y‖ := by rw [periodicConv_def, Real.norm_eq_abs]
      _ ≤ ∫ y : AddCircle L, ‖W (x - y) * u y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : AddCircle L, M * |u y| := by
          refine integral_mono hint.norm (hu.abs.const_mul M) fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM (x - y)) (abs_nonneg (u y))
      _ = M * ∫ y : AddCircle L, |u y| := integral_const_mul M _
  · rw [periodicConv_def, integral_undef hint, abs_zero]
    exact mul_nonneg hM0 (integral_nonneg fun y ↦ abs_nonneg (u y))

private lemma exists_bound_of_continuous_periodic {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hfc : Continuous f) (hfp : Function.Periodic f L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfc.continuousOn : ContinuousOn f (Icc 0 L))
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  have : Fact (0 < L) := ⟨hL⟩
  obtain ⟨y, hy, hyx⟩ := AddCircle.eq_coe_Ico (p := L) (x : AddCircle L)
  have hyIcc : y ∈ Icc (0 : ℝ) L := Ico_subset_Icc_self hy
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hyx
  obtain ⟨k, hk⟩ := hyx
  have hxy : x = y + (-k) • L := by
    rw [neg_smul, zsmul_eq_mul]
    rw [zsmul_eq_mul] at hk
    linarith
  have hfx : f x = f y := by rw [hxy]; exact hfp.zsmul (-k) y
  rw [hfx]
  exact le_trans (by simpa [Real.norm_eq_abs] using hM y hyIcc) (le_max_left M 0)

private lemma hasDerivAt_torusLift_periodicConv {L : ℝ} [Fact (0 < L)]
    {W u : AddCircle L → ℝ} (hW : Integrable W) (hu : ContDiff ℝ 1 (torusLift L u))
    (x₀ : ℝ) :
    HasDerivAt (torusLift L (periodicConv L W u))
      (torusLift L (periodicConv L W (torusDeriv L u)) x₀) x₀ := by
  let τ : AddCircle L → ℝ := fun y ↦ (AddCircle.measurableEquivIoc L 0 y : ℝ)
  have hτ_meas : Measurable τ :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L 0).measurable
  have hτ_coe : ∀ y : AddCircle L, (τ y : AddCircle L) = y :=
    fun y ↦ AddCircle.coe_equivIoc (p := L) (a := 0)
  have hconv_eq : ∀ (v : AddCircle L → ℝ) (x : ℝ),
      torusLift L (periodicConv L W v) x = ∫ y : AddCircle L, torusLift L v (x - τ y) * W y := by
    intro v x
    rw [torusLift_apply, periodicConv_comm W v, periodicConv_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsub : (x : AddCircle L) - y = ((x - τ y : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_sub, hτ_coe y]
    rw [hsub, torusLift_apply]
  let F : ℝ → AddCircle L → ℝ := fun x y ↦ torusLift L u (x - τ y) * W y
  let F' : ℝ → AddCircle L → ℝ := fun x y ↦ deriv (torusLift L u) (x - τ y) * W y
  obtain ⟨M₀, -, hM₀⟩ := exists_bound_of_continuous_periodic Fact.out
    hu.continuous (periodic_torusLift L u)
  obtain ⟨M₁, -, hM₁⟩ := exists_bound_of_continuous_periodic Fact.out
    (hu.continuous_deriv le_rfl) (Function.Periodic.deriv (periodic_torusLift L u))
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) volume := fun x ↦
    (hu.continuous.measurable.comp (measurable_const.sub hτ_meas)).aestronglyMeasurable.mul
      hW.aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    refine (hW.norm.const_mul M₀).mono' (hF_meas x₀) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM₀ (x₀ - τ y)) (norm_nonneg (W y))
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((hu.continuous_deriv le_rfl).measurable.comp
      (measurable_const.sub hτ_meas)).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(volume : Measure (AddCircle L)),
      ∀ x ∈ Icc (x₀ - 1) (x₀ + 1), ‖F' x y‖ ≤ M₁ * ‖W y‖ := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM₁ (x - τ y)) (norm_nonneg (W y))
  have h_diff : ∀ᵐ y ∂(volume : Measure (AddCircle L)),
      ∀ x ∈ Icc (x₀ - 1) (x₀ + 1), HasDerivAt (F · y) (F' x y) x := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    have hsub : HasDerivAt (fun t : ℝ ↦ t - τ y) 1 x := (hasDerivAt_id x).sub_const (τ y)
    have h1 : HasDerivAt (fun t : ℝ ↦ torusLift L u (t - τ y))
        (deriv (torusLift L u) (x - τ y) * 1) x := by
      simpa only [Function.comp_def] using
        (hu.differentiable one_ne_zero (x - τ y)).hasDerivAt.comp x hsub
    simpa only [mul_one, F, F'] using h1.mul_const (W y)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hW.norm.const_mul M₁) h_diff).2
  have hF_fun : (fun x ↦ ∫ y : AddCircle L, F x y) = torusLift L (periodicConv L W u) :=
    funext fun x ↦ (hconv_eq u x).symm
  have hF'_val : ∫ y : AddCircle L, F' x₀ y =
      torusLift L (periodicConv L W (torusDeriv L u)) x₀ := by
    rw [hconv_eq (torusDeriv L u) x₀]
    rfl
  rwa [hF_fun, hF'_val] at hmain

/-- Differentiation under the integral sign for periodic convolution with a `C^1` function. -/
theorem torusDeriv_periodicConv_right {L : ℝ} [Fact (0 < L)] {W u : AddCircle L → ℝ}
    (hW : Integrable W) (hu : ContDiff ℝ 1 (torusLift L u)) :
    torusDeriv L (periodicConv L W u) = periodicConv L W (torusDeriv L u) := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [torusDeriv_coe_eq]
    exact (hasDerivAt_torusLift_periodicConv hW hu x).deriv

private lemma contDiff_nat_torusLift_periodicConv {L : ℝ} [Fact (0 < L)] :
    ∀ (n : ℕ) {W u : AddCircle L → ℝ},
      Integrable W → ContDiff ℝ n (torusLift L u) →
        ContDiff ℝ n (torusLift L (periodicConv L W u))
  | 0, W, u, hW, hu => by
    rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiff_zero] at hu ⊢
    let τ : AddCircle L → ℝ := fun y ↦ (AddCircle.measurableEquivIoc L 0 y : ℝ)
    have hτ_meas : Measurable τ :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L 0).measurable
    have hτ_coe : ∀ y : AddCircle L, (τ y : AddCircle L) = y :=
      fun y ↦ AddCircle.coe_equivIoc (p := L) (a := 0)
    have hconv_eq : ∀ x : ℝ,
        torusLift L (periodicConv L W u) x = ∫ y : AddCircle L, torusLift L u (x - τ y) * W y := by
      intro x
      rw [torusLift_apply, periodicConv_comm W u, periodicConv_def]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hsub : (x : AddCircle L) - y = ((x - τ y : ℝ) : AddCircle L) := by
        rw [AddCircle.coe_sub, hτ_coe y]
      rw [hsub, torusLift_apply]
    obtain ⟨M, -, hM⟩ := exists_bound_of_continuous_periodic Fact.out hu (periodic_torusLift L u)
    rw [continuous_iff_continuousAt]
    intro x₀
    have hfun : torusLift L (periodicConv L W u) =
        fun x : ℝ ↦ ∫ y : AddCircle L, torusLift L u (x - τ y) * W y :=
      funext hconv_eq
    rw [hfun]
    refine continuousAt_of_dominated ?_ ?_ (hW.norm.const_mul M) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      exact (hu.measurable.comp (measurable_const.sub hτ_meas)).aestronglyMeasurable.mul
        hW.aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM (x - τ y)) (norm_nonneg (W y))
    · refine Eventually.of_forall fun y ↦ ?_
      exact (hu.comp (continuous_id.sub continuous_const)).mul continuous_const |>.continuousAt
  | n + 1, W, u, hW, hu => by
    have hu1 : ContDiff ℝ 1 (torusLift L u) := hu.of_le (by exact_mod_cast Nat.succ_pos n)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl] at hu ⊢
    have hsucc := contDiff_succ_iff_deriv.mp hu
    have hderiv_cd : ContDiff ℝ n (torusLift L (torusDeriv L u)) := hsucc.2.2
    have ih := contDiff_nat_torusLift_periodicConv n hW hderiv_cd
    refine contDiff_succ_iff_deriv.mpr ⟨?_, ?_, ?_⟩
    · exact fun x ↦ (hasDerivAt_torusLift_periodicConv hW hu1 x).differentiableAt
    · intro h
      exact absurd h (by simp)
    · have hdeq : deriv (torusLift L (periodicConv L W u)) =
          torusLift L (periodicConv L W (torusDeriv L u)) :=
        funext fun x ↦ (hasDerivAt_torusLift_periodicConv hW hu1 x).deriv
      rwa [hdeq]

/-- Regularity preservation under periodic convolution with an integrable kernel. -/
theorem contDiff_torusLift_periodicConv {L : ℝ} [Fact (0 < L)] {W u : AddCircle L → ℝ}
    {n : ℕ∞} (hW : Integrable W) (hu : ContDiff ℝ n (torusLift L u)) :
    ContDiff ℝ n (torusLift L (periodicConv L W u)) := by
  induction n using ENat.recTopCoe with
  | top =>
    rw [contDiff_infty] at hu ⊢
    exact fun m ↦ contDiff_nat_torusLift_periodicConv m hW (hu m)
  | coe m =>
    exact contDiff_nat_torusLift_periodicConv m hW hu

end PeriodicConvolution

/-! ### 3. McKean–Vlasov Consistency Operator and Stationary PDE Equivalence -/

section ConsistencyOperator

/-- Normalization partition function `Z(u) = ∫ y, exp(-σ⁻¹ κ (W * u)(y))` on `AddCircle L`. -/
def partitionFun (L : ℝ) [Fact (0 < L)] (σ κ : ℝ) (W u : AddCircle L → ℝ) : ℝ :=
  ∫ y : AddCircle L, Real.exp (-σ⁻¹ * κ * periodicConv L W u y)

/-- Definitional unfolding of `partitionFun`. -/
theorem partitionFun_def (L : ℝ) [Fact (0 < L)] (σ κ : ℝ) (W u : AddCircle L → ℝ) :
    partitionFun L σ κ W u = ∫ y : AddCircle L, Real.exp (-σ⁻¹ * κ * periodicConv L W u y) :=
  by rfl

/-- Gibbs–Boltzmann consistency operator `T(u)(x) = exp(-σ⁻¹ κ (W * u)(x)) / Z(u)`. -/
def consistencyMap (L : ℝ) [Fact (0 < L)] (σ κ : ℝ) (W u : AddCircle L → ℝ)
    (x : AddCircle L) : ℝ :=
  Real.exp (-σ⁻¹ * κ * periodicConv L W u x) / partitionFun L σ κ W u

/-- Definitional unfolding of `consistencyMap`. -/
theorem consistencyMap_def (L : ℝ) [Fact (0 < L)] (σ κ : ℝ) (W u : AddCircle L → ℝ)
    (x : AddCircle L) :
    consistencyMap L σ κ W u x =
      Real.exp (-σ⁻¹ * κ * periodicConv L W u x) / partitionFun L σ κ W u :=
  by rfl

private lemma continuous_periodicConv_of_continuous_right {L : ℝ} [Fact (0 < L)]
    {W u : AddCircle L → ℝ} (hW : Integrable W) (hu : Continuous u) :
    Continuous (periodicConv L W u) := by
  rw [continuous_iff_continuous_torusLift]
  have hu0 : ContDiff ℝ (0 : ℕ) (torusLift L u) :=
    contDiff_zero.mpr (continuous_iff_continuous_torusLift.mp hu)
  exact (contDiff_nat_torusLift_periodicConv 0 hW hu0).continuous

private lemma integrable_of_continuous_torus {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Positivity of the partition function when `W` is integrable and `u` is continuous. -/
theorem partitionFun_pos {L : ℝ} [Fact (0 < L)] (σ κ : ℝ) {W u : AddCircle L → ℝ}
    (hW : Integrable W) (hu : Continuous u) :
    0 < partitionFun L σ κ W u := by
  have hconv : Continuous (periodicConv L W u) :=
    continuous_periodicConv_of_continuous_right hW hu
  have hexp_cont : Continuous (fun y : AddCircle L ↦ Real.exp (-σ⁻¹ * κ * periodicConv L W u y)) :=
    Real.continuous_exp.comp (continuous_const.mul hconv)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hconv.continuousOn
  let B : ℝ := |-σ⁻¹ * κ| * M
  have hlow : ∀ y : AddCircle L, Real.exp (-B) ≤ Real.exp (-σ⁻¹ * κ * periodicConv L W u y) := by
    intro y
    refine Real.exp_le_exp.mpr ?_
    have hy : |-σ⁻¹ * κ * periodicConv L W u y| ≤ B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM y (mem_univ y))
        (abs_nonneg _)
    exact (abs_le.mp hy).1
  have hint_const : Integrable (fun _ : AddCircle L ↦ Real.exp (-B)) :=
    integrable_const (Real.exp (-B))
  have hint_exp : Integrable (fun y : AddCircle L ↦ Real.exp (-σ⁻¹ * κ * periodicConv L W u y)) :=
    integrable_of_continuous_torus hexp_cont
  have hle : ∫ _ : AddCircle L, Real.exp (-B) ≤ partitionFun L σ κ W u := by
    rw [partitionFun_def]
    exact integral_mono hint_const hint_exp hlow
  have hconst_pos : 0 < ∫ _ : AddCircle L, Real.exp (-B) := by
    rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    exact mul_pos Fact.out (Real.exp_pos (-B))
  exact hconst_pos.trans_le hle

/-- Pointwise positivity of the consistency map for integrable `W` and continuous `u`. -/
theorem consistencyMap_pos {L : ℝ} [Fact (0 < L)] (σ κ : ℝ) {W u : AddCircle L → ℝ}
    (hW : Integrable W) (hu : Continuous u) (x : AddCircle L) :
    0 < consistencyMap L σ κ W u x :=
  div_pos (Real.exp_pos _) (partitionFun_pos σ κ hW hu)

/-- Unit-mass conservation of the consistency map on `AddCircle L`. -/
theorem integral_consistencyMap_eq_one {L : ℝ} [Fact (0 < L)] (σ κ : ℝ)
    {W u : AddCircle L → ℝ} (hW : Integrable W) (hu : Continuous u) :
    ∫ x : AddCircle L, consistencyMap L σ κ W u x = 1 := by
  have hpos : 0 < partitionFun L σ κ W u := partitionFun_pos σ κ hW hu
  simp only [consistencyMap_def, integral_div, ← partitionFun_def]
  exact div_self hpos.ne'

/-- The uniform density `x ↦ L⁻¹` is a fixed point of the consistency map. -/
theorem consistencyMap_const {L : ℝ} [Fact (0 < L)] (σ κ : ℝ) (W : AddCircle L → ℝ) :
    consistencyMap L σ κ W (fun _ ↦ L⁻¹) = fun _ ↦ L⁻¹ := by
  ext x
  let c₀ : ℝ := -σ⁻¹ * κ * (L⁻¹ * ∫ y : AddCircle L, W y)
  have hconv : ∀ z : AddCircle L,
      -σ⁻¹ * κ * periodicConv L W (fun _ ↦ L⁻¹) z = c₀ := fun z ↦ by
    rw [periodicConv_const_right]
  have hZ : partitionFun L σ κ W (fun _ ↦ L⁻¹) = L * Real.exp c₀ := by
    rw [partitionFun_def]
    simp_rw [hconv]
    rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
  rw [consistencyMap_def, hconv x, hZ]
  have hexp_ne : Real.exp c₀ ≠ 0 := Real.exp_ne_zero c₀
  have hL_ne : L ≠ 0 := (Fact.out : 0 < L).ne'
  field_simp

/-- Smoothness preservation of the consistency map on `AddCircle L`. -/
theorem contDiff_torusLift_consistencyMap {L : ℝ} [Fact (0 < L)] (σ κ : ℝ)
    {W u : AddCircle L → ℝ} {n : ℕ∞} (hW : Integrable W) (hu : ContDiff ℝ n (torusLift L u)) :
    ContDiff ℝ n (torusLift L (consistencyMap L σ κ W u)) := by
  have hconv : ContDiff ℝ n (torusLift L (periodicConv L W u)) :=
    contDiff_torusLift_periodicConv hW hu
  have hexp : ContDiff ℝ n (fun x : ℝ ↦ Real.exp (-σ⁻¹ * κ * torusLift L (periodicConv L W u) x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul hconv)
  have heq : torusLift L (consistencyMap L σ κ W u) =
      fun x : ℝ ↦ Real.exp (-σ⁻¹ * κ * torusLift L (periodicConv L W u) x) /
        partitionFun L σ κ W u := by
    ext x
    rfl
  rw [heq]
  exact hexp.div_const (partitionFun L σ κ W u)

/-- Stationary 1D periodic McKean–Vlasov PDE:
`∂_x (u · ∂_x (σ log u + κ (W * u))) = 0` on `AddCircle L`. -/
@[expose] def IsStationaryMcKeanVlasov (L : ℝ) [Fact (0 < L)] (σ κ : ℝ)
    (W u : AddCircle L → ℝ) : Prop :=
  ∀ x : AddCircle L,
    torusDeriv L
      (fun z ↦ u z * torusDeriv L (fun y ↦ σ * Real.log (u y) + κ * periodicConv L W u y) z)
      x = 0

/-- Definitional unfolding of `IsStationaryMcKeanVlasov`. -/
theorem isStationaryMcKeanVlasov_def (L : ℝ) [Fact (0 < L)] (σ κ : ℝ) (W u : AddCircle L → ℝ) :
    IsStationaryMcKeanVlasov L σ κ W u ↔
      ∀ x : AddCircle L,
        torusDeriv L
          (fun z ↦ u z * torusDeriv L (fun y ↦ σ * Real.log (u y) + κ * periodicConv L W u y) z)
          x = 0 :=
  Iff.rfl

/-- Conservative flux-divergence equivalence for positive `C^1` densities:
`∂_x (σ ∂_x u + κ u ∂_x (W * u)) = 0`. -/
theorem isStationaryMcKeanVlasov_iff {L : ℝ} [Fact (0 < L)] {σ κ : ℝ} {W u : AddCircle L → ℝ}
    (hW : Integrable W) (hu : ContDiff ℝ 1 (torusLift L u)) (hpos : ∀ x, 0 < u x) :
    IsStationaryMcKeanVlasov L σ κ W u ↔
      ∀ x : AddCircle L,
        torusDeriv L (fun z ↦ σ * torusDeriv L u z + κ * u z * torusDeriv L (periodicConv L W u) z)
          x = 0 := by
  have hlog_cd : ContDiff ℝ 1 (torusLift L (fun y ↦ Real.log (u y))) :=
    hu.log fun x ↦ (hpos (x : AddCircle L)).ne'
  have hconv_cd : ContDiff ℝ 1 (torusLift L (periodicConv L W u)) :=
    contDiff_torusLift_periodicConv hW hu
  have h1 : Differentiable ℝ (torusLift L (fun y ↦ σ * Real.log (u y))) :=
    (contDiff_const.mul hlog_cd).differentiable one_ne_zero
  have h2 : Differentiable ℝ (torusLift L (fun y ↦ κ * periodicConv L W u y)) :=
    (contDiff_const.mul hconv_cd).differentiable one_ne_zero
  have hinner : torusDeriv L (fun y ↦ σ * Real.log (u y) + κ * periodicConv L W u y) =
      fun z ↦ σ * (torusDeriv L u z / u z) + κ * torusDeriv L (periodicConv L W u) z := by
    change torusDeriv L ((fun y ↦ σ * Real.log (u y)) + (fun y ↦ κ * periodicConv L W u y)) = _
    rw [torusDeriv_add h1 h2]
    ext z
    have hs1 : torusDeriv L (fun y ↦ σ * Real.log (u y)) z = σ * (torusDeriv L u z / u z) := by
      change torusDeriv L (σ • fun y ↦ Real.log (u y)) z = _
      rw [torusDeriv_smul, Pi.smul_apply, smul_eq_mul, torusDeriv_log hu hpos]
    have hs2 : torusDeriv L (fun y ↦ κ * periodicConv L W u y) z =
        κ * torusDeriv L (periodicConv L W u) z := by
      change torusDeriv L (κ • periodicConv L W u) z = _
      rw [torusDeriv_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.add_apply, hs1, hs2]
  have hflux_eq : (fun z ↦
      u z * torusDeriv L (fun y ↦ σ * Real.log (u y) + κ * periodicConv L W u y) z) =
      (fun z ↦ σ * torusDeriv L u z + κ * u z * torusDeriv L (periodicConv L W u) z) := by
    ext z
    rw [hinner]
    have huz : u z ≠ 0 := (hpos z).ne'
    field_simp
  simp only [IsStationaryMcKeanVlasov, hflux_eq]

/-- Exact two-way equivalence between stationary McKean–Vlasov PDE solutions and fixed points
of the Gibbs–Boltzmann consistency operator for positive `C^2` unit-mass densities. -/
theorem isStationaryMcKeanVlasov_iff_consistencyMap_eq {L : ℝ} [Fact (0 < L)] {σ κ : ℝ}
    (hσ : 0 < σ) {W u : AddCircle L → ℝ} (hW : Integrable W)
    (hu : ContDiff ℝ 2 (torusLift L u)) (hpos : ∀ x, 0 < u x)
    (hmass : ∫ x : AddCircle L, u x = 1) :
    IsStationaryMcKeanVlasov L σ κ W u ↔ consistencyMap L σ κ W u = u := by
  have hu1 : ContDiff ℝ 1 (torusLift L u) := hu.of_le one_le_two
  have hu_cont : Continuous u := continuous_iff_continuous_torusLift.mpr hu.continuous
  constructor
  · intro hpde
    let g : AddCircle L → ℝ := fun y ↦ σ * Real.log (u y) + κ * periodicConv L W u y
    let flux : AddCircle L → ℝ := fun z ↦ u z * torusDeriv L g z
    have hlog2 : ContDiff ℝ 2 (torusLift L (fun y ↦ Real.log (u y))) :=
      hu.log fun x ↦ (hpos (x : AddCircle L)).ne'
    have hconv2 : ContDiff ℝ 2 (torusLift L (periodicConv L W u)) :=
      contDiff_torusLift_periodicConv hW hu
    have hg2 : ContDiff ℝ 2 (torusLift L g) :=
      (contDiff_const.mul hlog2).add (contDiff_const.mul hconv2)
    have hg1 : ContDiff ℝ 1 (torusLift L g) := hg2.of_le one_le_two
    have hdg1 : ContDiff ℝ 1 (torusLift L (torusDeriv L g)) := by
      have hg2' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (torusLift L g) := hg2
      exact (contDiff_succ_iff_deriv.mp hg2').2.2
    have hflux1 : ContDiff ℝ 1 (torusLift L flux) := hu1.mul hdg1
    have hibp := integral_mul_torusDeriv_eq_neg hg1 hflux1
    have hlhs : ∫ x : AddCircle L, g x * torusDeriv L flux x = 0 := by
      have hzero : (fun x : AddCircle L ↦ g x * torusDeriv L flux x) = fun _ ↦ 0 := by
        ext x
        rw [hpde x, mul_zero]
      rw [hzero, integral_zero]
    have hrhs : ∫ x : AddCircle L, u x * (torusDeriv L g x) ^ 2 = 0 := by
      have hid : (fun x : AddCircle L ↦ torusDeriv L g x * flux x) =
          fun x : AddCircle L ↦ u x * (torusDeriv L g x) ^ 2 := by
        ext x
        dsimp only [flux]
        ring
      rw [hlhs, hid] at hibp
      linarith
    have hcont_sq : Continuous (fun x : AddCircle L ↦ u x * (torusDeriv L g x) ^ 2) := by
      rw [continuous_iff_continuous_torusLift]
      exact (hu1.mul (hdg1.pow 2)).continuous
    have hae_zero : (fun x : AddCircle L ↦ u x * (torusDeriv L g x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x ↦ mul_nonneg (hpos x).le (sq_nonneg _))
        (integrable_of_continuous_torus hcont_sq)).mp hrhs
    have hpt_zero : ∀ x : AddCircle L, u x * (torusDeriv L g x) ^ 2 = 0 :=
      fun x ↦ congr_fun ((hcont_sq.ae_eq_iff_eq volume continuous_zero).mp hae_zero) x
    have hdg_zero : ∀ x : AddCircle L, torusDeriv L g x = 0 := by
      intro x
      rcases mul_eq_zero.mp (hpt_zero x) with hux | hsq
      · exact absurd hux (hpos x).ne'
      · exact sq_eq_zero_iff.mp hsq
    have hlift_const : ∀ t₁ t₂ : ℝ, torusLift L g t₁ = torusLift L g t₂ := by
      apply is_const_of_deriv_eq_zero (hg1.differentiable one_ne_zero)
      intro t
      rw [← torusDeriv_coe_eq]
      exact hdg_zero (t : AddCircle L)
    let c₀ : ℝ := g 0
    have hg_const : ∀ x : AddCircle L, g x = c₀ := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H t =>
        change torusLift L g t = torusLift L g 0
        exact hlift_const t 0
    have hu_form : ∀ x : AddCircle L,
        u x = Real.exp (c₀ / σ) * Real.exp (-σ⁻¹ * κ * periodicConv L W u x) := by
      intro x
      have hgx : σ * Real.log (u x) + κ * periodicConv L W u x = c₀ := hg_const x
      have hlog_eq : Real.log (u x) = c₀ / σ + (-σ⁻¹ * κ * periodicConv L W u x) := by
        have hσ_ne : σ ≠ 0 := hσ.ne'
        field_simp
        linarith
      calc u x = Real.exp (Real.log (u x)) := (Real.exp_log (hpos x)).symm
        _ = Real.exp (c₀ / σ + (-σ⁻¹ * κ * periodicConv L W u x)) := by rw [hlog_eq]
        _ = Real.exp (c₀ / σ) * Real.exp (-σ⁻¹ * κ * periodicConv L W u x) := Real.exp_add _ _
    have hZ_eq : Real.exp (c₀ / σ) = (partitionFun L σ κ W u)⁻¹ := by
      have hint_u : ∫ x : AddCircle L, u x =
          Real.exp (c₀ / σ) * partitionFun L σ κ W u := by
        simp_rw [hu_form, integral_const_mul, partitionFun_def]
      rw [hmass] at hint_u
      exact eq_inv_of_mul_eq_one_left hint_u.symm
    ext x
    rw [consistencyMap_def, hu_form x, hZ_eq, div_eq_inv_mul]
  · intro hfix
    have hZ_pos : 0 < partitionFun L σ κ W u := partitionFun_pos σ κ hW hu_cont
    have hconst_fn : (fun y : AddCircle L ↦ σ * Real.log (u y) + κ * periodicConv L W u y) =
        fun _ ↦ -(σ * Real.log (partitionFun L σ κ W u)) := by
      ext y
      have huy : u y = Real.exp (-σ⁻¹ * κ * periodicConv L W u y) / partitionFun L σ κ W u := by
        simpa only [consistencyMap_def] using (congr_fun hfix y).symm
      rw [huy, Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp
      ring
    intro x
    simp_rw [hconst_fn, torusDeriv_const, Pi.zero_apply, mul_zero]
    change torusDeriv L (fun _ : AddCircle L ↦ (0 : ℝ)) x = 0
    rw [torusDeriv_const, Pi.zero_apply]

end ConsistencyOperator

/-! ### 4. Orthonormal Cosine Modes and Convolution Eigenvalues -/

section CosineModes

/-- Orthonormal cosine mode on `AddCircle L` of frequency `k : ℕ`. -/
def torusCosMode (L : ℝ) (k : ℕ) : AddCircle L → ℝ :=
  Function.Periodic.lift
    (f := fun x : ℝ ↦ if k = 0 then Real.sqrt (1 / L)
      else Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * x / L))
    fun x ↦ by
      dsimp only
      split_ifs with hk
      · rfl
      · rcases eq_or_ne L 0 with rfl | hL
        · simp
        · have harg : 2 * Real.pi * k * (x + L) / L =
              2 * Real.pi * k * x / L + (k : ℝ) * (2 * Real.pi) := by
            field_simp
          rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Zero-frequency cosine mode `torusCosMode L 0` is the constant `√(1 / L)`. -/
@[simp]
theorem torusCosMode_zero (L : ℝ) (x : AddCircle L) :
    torusCosMode L 0 x = Real.sqrt (1 / L) := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simp [torusCosMode]

/-- Evaluation of positive-frequency cosine mode `torusCosMode L (k + 1)` on `x : ℝ`. -/
@[simp]
theorem torusCosMode_coe_succ (L : ℝ) (k : ℕ) (x : ℝ) :
    torusCosMode L (k + 1) (x : AddCircle L) =
      Real.sqrt (2 / L) * Real.cos (2 * Real.pi * (k + 1 : ℕ) * x / L) := by
  simp [torusCosMode]

/-- Evaluation of `torusCosMode L k` on a real representative for nonzero `k`. -/
theorem torusCosMode_coe_of_ne_zero {L : ℝ} {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    torusCosMode L k (x : AddCircle L) =
      Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * x / L) := by
  simp [torusCosMode, hk]

/-- Evenness of `torusCosMode L k` under negation on `AddCircle L`. -/
@[simp]
theorem torusCosMode_neg (L : ℝ) (k : ℕ) (x : AddCircle L) :
    torusCosMode L k (-x) = torusCosMode L k x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_neg]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [torusCosMode_coe_of_ne_zero hk, torusCosMode_coe_of_ne_zero hk]
      congr 1
      have harg : 2 * Real.pi * k * (-x) / L = -(2 * Real.pi * k * x / L) := by ring
      rw [harg, Real.cos_neg]

/-- Smoothness of the lifted cosine modes on `ℝ` for every smoothness order `n : ℕ∞ω`. -/
theorem contDiff_torusLift_torusCosMode (L : ℝ) (k : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (torusLift L (torusCosMode L k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hconst : torusLift L (torusCosMode L 0) = fun _ : ℝ ↦ Real.sqrt (1 / L) := by
      ext x
      simp
    rw [hconst]
    exact contDiff_const
  · have hfn : torusLift L (torusCosMode L k) =
        fun x : ℝ ↦ Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * x / L) := by
      ext x
      rw [torusLift_apply, torusCosMode_coe_of_ne_zero hk]
    rw [hfn]
    exact contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L))

/-- Cosine Fourier coefficient `∫ x, W x * torusCosMode L k x` on `AddCircle L`. -/
def cosFourierCoeff (L : ℝ) [Fact (0 < L)] (W : AddCircle L → ℝ) (k : ℕ) : ℝ :=
  ∫ x : AddCircle L, W x * torusCosMode L k x

/-- Definitional unfolding of `cosFourierCoeff`. -/
theorem cosFourierCoeff_def (L : ℝ) [Fact (0 < L)] (W : AddCircle L → ℝ) (k : ℕ) :
    cosFourierCoeff L W k = ∫ x : AddCircle L, W x * torusCosMode L k x :=
  by rfl

private lemma intervalIntegral_cos_two_pi_int_mul_div {L : ℝ} (hL : 0 < L) (n : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * (n : ℝ) * x / L) = if n = 0 then L else 0 := by
  split_ifs with hn
  · simp [hn]
  · have hc : 2 * Real.pi * (n : ℝ) / L ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_) hL.ne'
      exact Int.cast_ne_zero.mpr hn
    have hrew : (fun x : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * x / L)) =
        fun x : ℝ ↦ Real.cos ((2 * Real.pi * (n : ℝ) / L) * x) := by
      ext x
      rw [mul_div_right_comm]
    rw [hrew, intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
    have hmulL : (2 * Real.pi * (n : ℝ) / L) * L = 0 + n • (2 * Real.pi) := by
      have hLne : L ≠ 0 := hL.ne'
      rw [zero_add, zsmul_eq_mul]
      field_simp
    rw [mul_zero, Real.sin_zero, sub_zero, hmulL, Real.sin_periodic.zsmul n 0, Real.sin_zero,
      smul_zero]

/-- Mean-zero property of positive-frequency cosine modes on `AddCircle L`. -/
theorem integral_torusCosMode_eq_zero {L : ℝ} [Fact (0 < L)] {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : AddCircle L, torusCosMode L k x = 0 := by
  have hk_ne : k ≠ 0 := by omega
  rw [← intervalIntegral_torusLift]
  have hlift : torusLift L (torusCosMode L k) =
      fun x : ℝ ↦ Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ((k : ℤ) : ℝ) * x / L) := by
    ext x
    rw [torusLift_apply, torusCosMode_coe_of_ne_zero hk_ne, Int.cast_natCast]
  rw [hlift, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_two_pi_int_mul_div Fact.out (k : ℤ)]
  have hkz : (k : ℤ) ≠ 0 := by omega
  split_ifs with h
  · exact absurd h hkz
  · exact mul_zero _

/-- $L^2(\mathrm{AddCircle}\ L)$ orthonormality of the cosine modes `torusCosMode L`. -/
theorem integral_torusCosMode_mul_eq_ite {L : ℝ} [Fact (0 < L)] (m k : ℕ) :
    ∫ x : AddCircle L, torusCosMode L m x * torusCosMode L k x = if m = k then 1 else 0 := by
  have hL : 0 < L := Fact.out
  rcases eq_or_ne m 0 with rfl | hm <;> rcases eq_or_ne k 0 with rfl | hk
  · simp only [torusCosMode_zero, ↓reduceIte]
    have hsq : Real.sqrt (1 / L) * Real.sqrt (1 / L) = 1 / L :=
      Real.mul_self_sqrt (by positivity)
    simp_rw [hsq, integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal hL.le]
    exact mul_one_div_cancel hL.ne'
  · have h0k : (0 : ℕ) ≠ k := hk.symm
    simp only [torusCosMode_zero, h0k, ↓reduceIte, integral_const_mul,
      integral_torusCosMode_eq_zero (Nat.pos_of_ne_zero hk), mul_zero]
  · simp only [torusCosMode_zero, hm, ↓reduceIte, integral_mul_const,
      integral_torusCosMode_eq_zero (Nat.pos_of_ne_zero hm), zero_mul]
  · rw [← intervalIntegral_torusLift]
    have hprod : torusLift L (fun x ↦ torusCosMode L m x * torusCosMode L k x) =
        fun x : ℝ ↦ (2 / L) *
          ((Real.cos (2 * Real.pi * ((m - k : ℤ) : ℝ) * x / L) +
            Real.cos (2 * Real.pi * ((m + k : ℤ) : ℝ) * x / L)) / 2) := by
      ext x
      rw [torusLift_apply, torusCosMode_coe_of_ne_zero hm, torusCosMode_coe_of_ne_zero hk]
      have hsqrt : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      have hcos : Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * k * x / L) =
          (Real.cos (2 * Real.pi * ((m - k : ℤ) : ℝ) * x / L) +
            Real.cos (2 * Real.pi * ((m + k : ℤ) : ℝ) * x / L)) / 2 := by
        have h2 := Real.two_mul_cos_mul_cos
          (2 * Real.pi * m * x / L) (2 * Real.pi * k * x / L)
        have hsub : 2 * Real.pi * m * x / L - 2 * Real.pi * k * x / L =
            2 * Real.pi * ((m - k : ℤ) : ℝ) * x / L := by
          push_cast
          ring
        have hadd : 2 * Real.pi * m * x / L + 2 * Real.pi * k * x / L =
            2 * Real.pi * ((m + k : ℤ) : ℝ) * x / L := by
          push_cast
          ring
        rw [hsub, hadd] at h2
        linarith
      calc (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * m * x / L)) *
            (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * x / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
              (Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * k * x / L)) := by ring
        _ = (2 / L) * ((Real.cos (2 * Real.pi * ((m - k : ℤ) : ℝ) * x / L) +
              Real.cos (2 * Real.pi * ((m + k : ℤ) : ℝ) * x / L)) / 2) := by rw [hsqrt, hcos]
    rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((m - k : ℤ) : ℝ) * x / L))
        volume 0 L := (by fun_prop : Continuous _).intervalIntegrable 0 L
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((m + k : ℤ) : ℝ) * x / L))
        volume 0 L := (by fun_prop : Continuous _).intervalIntegrable 0 L
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral_cos_two_pi_int_mul_div hL (m - k : ℤ),
      intervalIntegral_cos_two_pi_int_mul_div hL (m + k : ℤ)]
    have hsum_ne : (m : ℤ) + (k : ℤ) ≠ 0 := by omega
    simp only [hsum_ne, ↓reduceIte, add_zero]
    by_cases hmk : m = k
    · subst hmk
      have hL_ne : L ≠ 0 := hL.ne'
      simp only [sub_self, ↓reduceIte]
      field_simp
    · have hsub_ne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hmk, hsub_ne]

private lemma periodic_rawSinMode (L : ℝ) (k : ℕ) :
    Function.Periodic (fun x : ℝ ↦ Real.sqrt (2 / L) * Real.sin (2 * Real.pi * k * x / L)) L := by
  intro x
  dsimp only
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have harg : 2 * Real.pi * k * (x + L) / L =
        2 * Real.pi * k * x / L + (k : ℝ) * (2 * Real.pi) := by
      field_simp
    rw [harg, Real.sin_add_nat_mul_two_pi]

private def torusSinMode (L : ℝ) (k : ℕ) : AddCircle L → ℝ :=
  (periodic_rawSinMode L k).lift

private lemma torusSinMode_coe (L : ℝ) (k : ℕ) (x : ℝ) :
    torusSinMode L k (x : AddCircle L) =
      Real.sqrt (2 / L) * Real.sin (2 * Real.pi * k * x / L) :=
  by rfl

private lemma torusSinMode_neg (L : ℝ) (k : ℕ) (x : AddCircle L) :
    torusSinMode L k (-x) = -torusSinMode L k x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_neg, torusSinMode_coe, torusSinMode_coe]
    have harg : 2 * Real.pi * k * (-x) / L = -(2 * Real.pi * k * x / L) := by ring
    rw [harg, Real.sin_neg]
    ring

private lemma continuous_torusSinMode (L : ℝ) (k : ℕ) :
    Continuous (torusSinMode L k) := by
  rw [continuous_coinduced_dom]
  change Continuous fun x : ℝ ↦ Real.sqrt (2 / L) * Real.sin (2 * Real.pi * k * x / L)
  fun_prop

private lemma integral_mul_torusSinMode_eq_zero {L : ℝ} [Fact (0 < L)]
    {W : AddCircle L → ℝ} (hWeven : ∀ x, W (-x) = W x) (k : ℕ) :
    ∫ y : AddCircle L, W y * torusSinMode L k y = 0 := by
  have hodd : ∫ y : AddCircle L, W y * torusSinMode L k y =
      -∫ y : AddCircle L, W y * torusSinMode L k y := by
    calc ∫ y : AddCircle L, W y * torusSinMode L k y
        = ∫ y : AddCircle L, W (-y) * torusSinMode L k (-y) :=
          (integral_neg_eq_self (fun y ↦ W y * torusSinMode L k y) volume).symm
      _ = ∫ y : AddCircle L, -(W y * torusSinMode L k y) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [hWeven y, torusSinMode_neg]
          ring
      _ = -∫ y : AddCircle L, W y * torusSinMode L k y := integral_neg _
  linarith

private lemma torusCosMode_sub_eq {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    (x y : AddCircle L) :
    torusCosMode L k (x - y) =
      Real.sqrt (L / 2) * torusCosMode L k x * torusCosMode L k y +
        Real.sqrt (L / 2) * torusSinMode L k x * torusSinMode L k y := by
  have hk_ne : k ≠ 0 := by omega
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      rw [← AddCircle.coe_sub, torusCosMode_coe_of_ne_zero hk_ne,
        torusCosMode_coe_of_ne_zero hk_ne, torusCosMode_coe_of_ne_zero hk_ne,
        torusSinMode_coe, torusSinMode_coe]
      have harg : 2 * Real.pi * k * (x - y) / L =
          2 * Real.pi * k * x / L - 2 * Real.pi * k * y / L := by ring
      rw [harg, Real.cos_sub]
      have hsqrt_prod : Real.sqrt (L / 2) * Real.sqrt (2 / L) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hmul : (L / 2) * (2 / L) = 1 := by
          have hL_ne : L ≠ 0 := hL.ne'
          field_simp
        rw [hmul, Real.sqrt_one]
      set s := Real.sqrt (2 / L)
      set t := Real.sqrt (L / 2)
      set cx := Real.cos (2 * Real.pi * k * x / L)
      set cy := Real.cos (2 * Real.pi * k * y / L)
      set sx := Real.sin (2 * Real.pi * k * x / L)
      set sy := Real.sin (2 * Real.pi * k * y / L)
      calc s * (cx * cy + sx * sy)
          = (t * s) * (s * cx * cy + s * sx * sy) := by rw [hsqrt_prod]; ring
        _ = t * (s * cx) * (s * cy) + t * (s * sx) * (s * sy) := by ring

/-- Spectral eigenvalue identity for periodic convolution with an even integrable kernel against a
positive-frequency cosine mode on `AddCircle L`. -/
theorem periodicConv_torusCosMode_right {L : ℝ} [Fact (0 < L)] {W : AddCircle L → ℝ}
    (hW : Integrable W) (hWeven : ∀ x, W (-x) = W x) {k : ℕ} (hk : 1 ≤ k)
    (x : AddCircle L) :
    periodicConv L W (torusCosMode L k) x =
      Real.sqrt (L / 2) * cosFourierCoeff L W k * torusCosMode L k x := by
  have hcos_cont : Continuous (torusCosMode L k) :=
    continuous_iff_continuous_torusLift.mpr (contDiff_torusLift_torusCosMode L k 0).continuous
  have hsin_cont : Continuous (torusSinMode L k) := continuous_torusSinMode L k
  obtain ⟨Mc, hMc⟩ := isCompact_univ.exists_bound_of_continuousOn hcos_cont.continuousOn
  obtain ⟨Ms, hMs⟩ := isCompact_univ.exists_bound_of_continuousOn hsin_cont.continuousOn
  have hint_cos : Integrable (fun y : AddCircle L ↦ W y * torusCosMode L k y) := by
    refine (hW.norm.mul_const Mc).mono'
      (hW.aestronglyMeasurable.mul hcos_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using hMc y (mem_univ y)) (norm_nonneg (W y))
  have hint_sin : Integrable (fun y : AddCircle L ↦ W y * torusSinMode L k y) := by
    refine (hW.norm.mul_const Ms).mono'
      (hW.aestronglyMeasurable.mul hsin_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using hMs y (mem_univ y)) (norm_nonneg (W y))
  rw [periodicConv_comm W (torusCosMode L k), periodicConv_def]
  have hsplit : (fun y : AddCircle L ↦ torusCosMode L k (x - y) * W y) =
      (fun y : AddCircle L ↦
        (Real.sqrt (L / 2) * torusCosMode L k x) * (W y * torusCosMode L k y) +
        (Real.sqrt (L / 2) * torusSinMode L k x) * (W y * torusSinMode L k y)) := by
    ext y
    rw [torusCosMode_sub_eq Fact.out hk x y]
    ring
  rw [hsplit,
    integral_add (hint_cos.const_mul _) (hint_sin.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_mul_torusSinMode_eq_zero hWeven k, mul_zero, add_zero, ← cosFourierCoeff_def]
  ring

end CosineModes

/-! ### 5. Non-Vacuity and Unit-Mass Sharpness Witnesses on `AddCircle π` -/

section Witnesses

private lemma integrable_neg_torusCosMode_pi_one :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    Integrable (-torusCosMode Real.pi 1) := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hcos_cont : Continuous (torusCosMode Real.pi 1) :=
    continuous_iff_continuous_torusLift.mpr
      (contDiff_torusLift_torusCosMode Real.pi 1 0).continuous
  exact integrable_of_continuous_torus hcos_cont.neg

/-- Non-vacuity witness on `AddCircle π`: the uniform unit-mass density `x ↦ π⁻¹` is a
stationary McKean–Vlasov solution for interaction `W = -torusCosMode π 1` and all `κ : ℝ`. -/
theorem isStationaryMcKeanVlasov_pi_const (κ : ℝ) :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    IsStationaryMcKeanVlasov Real.pi 1 κ (-torusCosMode Real.pi 1) (fun _ ↦ Real.pi⁻¹) := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  dsimp only
  have hu_cd : ContDiff ℝ 2 (torusLift Real.pi (fun _ : AddCircle Real.pi ↦ Real.pi⁻¹)) :=
    contDiff_const
  have hu_pos : ∀ x : AddCircle Real.pi, 0 < (fun _ : AddCircle Real.pi ↦ Real.pi⁻¹) x :=
    fun _ ↦ inv_pos.mpr Real.pi_pos
  have hu_mass : ∫ _ : AddCircle Real.pi, Real.pi⁻¹ = 1 := by
    rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    exact mul_inv_cancel₀ Real.pi_ne_zero
  exact (isStationaryMcKeanVlasov_iff_consistencyMap_eq zero_lt_one
    integrable_neg_torusCosMode_pi_one hu_cd hu_pos hu_mass).mpr
    (consistencyMap_const 1 κ (-torusCosMode Real.pi 1))

/-- Unit-mass sharpness witness on `AddCircle π`: scaling the uniform density by `2` breaks
the fixed-point equation of `consistencyMap` for all `κ : ℝ`. -/
theorem consistencyMap_pi_two_inv_ne (κ : ℝ) :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    consistencyMap Real.pi 1 κ (-torusCosMode Real.pi 1) (fun _ ↦ 2 * Real.pi⁻¹) ≠
      fun _ ↦ 2 * Real.pi⁻¹ := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  dsimp only
  intro hfix
  have hint := congr_arg (fun f : AddCircle Real.pi → ℝ ↦ ∫ x : AddCircle Real.pi, f x) hfix
  rw [integral_consistencyMap_eq_one 1 κ integrable_neg_torusCosMode_pi_one continuous_const,
    integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hint
  have htwo : (1 : ℝ) = 2 := by
    calc (1 : ℝ) = Real.pi * (2 * Real.pi⁻¹) := hint
      _ = 2 := by field_simp [Real.pi_ne_zero]
  norm_num at htwo

/-- Spectral eigenvalue witness on `AddCircle π`: convolving `-torusCosMode π 1` with
`torusCosMode π 1` yields `-√(π / 2) * torusCosMode π 1`. -/
theorem periodicConv_neg_torusCosMode_pi_one (x : AddCircle Real.pi) :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    periodicConv Real.pi (-torusCosMode Real.pi 1) (torusCosMode Real.pi 1) x =
      -Real.sqrt (Real.pi / 2) * torusCosMode Real.pi 1 x := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  dsimp only
  have hW_even : ∀ y : AddCircle Real.pi,
      (-torusCosMode Real.pi 1) (-y) = (-torusCosMode Real.pi 1) y := by
    intro y
    simp
  rw [periodicConv_torusCosMode_right integrable_neg_torusCosMode_pi_one hW_even le_rfl x]
  have hcoeff : cosFourierCoeff Real.pi (-torusCosMode Real.pi 1) 1 = -1 := by
    rw [cosFourierCoeff_def]
    have hneg_mul : (fun y : AddCircle Real.pi ↦
        (-torusCosMode Real.pi 1) y * torusCosMode Real.pi 1 y) =
        fun y : AddCircle Real.pi ↦ -(torusCosMode Real.pi 1 y * torusCosMode Real.pi 1 y) := by
      ext y
      simp
    rw [hneg_mul, integral_neg, integral_torusCosMode_mul_eq_ite 1 1]
    simp
  rw [hcoeff]
  ring

end Witnesses

end PaperLib.McKeanVlasov

end
