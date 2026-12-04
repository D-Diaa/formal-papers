module

public import PaperLib.Analysis.Sobolev.WeightedSpace.DualNorm
public import PaperLib.Probability.Diffusion.VPOUHarmonicity
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Formulation, Integration by Parts, and Dual-Norm Estimates for the VP-OU Generator

Develops the reverse-time marginal probability measure `ProbabilityTheory.vpouRevMarginalMeasure`,
polynomial-growth $L^p$ integrability, the weak space–time bilinear form
`ProbabilityTheory.vpouWeakFormH1` on `WeightedSobolev.WeightedH1` (and its pointwise counterpart
`ProbabilityTheory.vpouWeakForm` and time-integrated form
`ProbabilityTheory.vpouSpaceTimeWeakForm`), integration by parts against
`WeightedSobolev.WeightedH1` test functions via smooth cutoffs and the weak Leibniz rule, weak
and weak harmonicity of Doob's $h$-function `ProbabilityTheory.vpouDoobH`. All results are proved
under standard Lean axioms.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian MeasureTheory
  RealInnerProductSpace Topology

/-! ### Reverse marginal measure and polynomial-growth integrability -/

section PolyHelpers

private lemma hasPolynomialGrowth_of_bound {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x : E, ‖f x‖ ≤ C) :
    HasPolynomialGrowth f :=
  ⟨C, 0, hC, fun x ↦ (hb x).trans (by rw [pow_zero]; linarith)⟩

private lemma hasPolynomialGrowth_inner {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f₁ f₂ : E → F}
    (h₁ : HasPolynomialGrowth f₁) (h₂ : HasPolynomialGrowth f₂) :
    HasPolynomialGrowth (fun x ↦ ⟪f₁ x, f₂ x⟫_ℝ) :=
  ((hasPolynomialGrowth_norm_iff f₁).mpr h₁ |>.mul
    ((hasPolynomialGrowth_norm_iff f₂).mpr h₂)).of_le fun x ↦ abs_real_inner_le_norm (f₁ x) (f₂ x)

private lemma hasPolynomialGrowth_norm_pow {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} (hf : HasPolynomialGrowth f) (n : ℕ) :
    HasPolynomialGrowth (fun x : E ↦ ‖f x‖ ^ n) := by
  obtain ⟨C, k, hC, hb⟩ := hf
  refine ⟨(2 * C) ^ n, k * n, by positivity, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  have hpow : (1 + ‖x‖ ^ k) ^ n ≤ 2 ^ n * (1 + ‖x‖ ^ (k * n)) := by
    rcases le_total (‖x‖ ^ k) 1 with hx | hx
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) (k * n)]))
    · have h2 : (2 * ‖x‖ ^ k) ^ n = 2 ^ n * ‖x‖ ^ (k * n) := by rw [mul_pow, pow_mul]
      exact ((pow_le_pow_left₀ (by positivity) (by linarith) n).trans_eq h2).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact ((pow_le_pow_left₀ (norm_nonneg _) (hb x) n).trans_eq (mul_pow C _ n)).trans
    ((mul_le_mul_of_nonneg_left hpow (pow_nonneg hC n)).trans_eq (by ring))

end PolyHelpers

section RevMarginalMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

/-- Reverse-time marginal VP-OU probability measure `ρ_t(dx) = p_{T - t}(dx)` at horizon `T`. -/
def vpouRevMarginalMeasure (p₀ : Measure E) (T t : ℝ) : Measure E :=
  vpouMarginalMeasure p₀ (T - t)

/-- Defining formula for `vpouRevMarginalMeasure`. -/
theorem vpouRevMarginalMeasure_def (p₀ : Measure E) (T : ℝ) :
    vpouRevMarginalMeasure (E := E) p₀ T = fun t ↦ vpouMarginalMeasure p₀ (T - t) := by rfl

/-- Pointwise evaluation of `vpouRevMarginalMeasure`. -/
theorem vpouRevMarginalMeasure_apply (p₀ : Measure E) (T t : ℝ) :
    vpouRevMarginalMeasure p₀ T t = vpouMarginalMeasure p₀ (T - t) := by rfl

/-- Representation of `vpouRevMarginalMeasure` as `MeasureTheory.weightedLebesgue`. -/
theorem vpouRevMarginalMeasure_eq_weightedLebesgue (p₀ : Measure E) (T t : ℝ) :
    vpouRevMarginalMeasure p₀ T t =
      MeasureTheory.weightedLebesgue (vpouRevMarginalDensity p₀ T t) := by
  rw [vpouRevMarginalMeasure_apply, vpouMarginalMeasure_def, vpouRevMarginalDensity_def]

/-- The reverse-time marginal VP-OU measure is a probability measure for `t < T`. -/
theorem isProbabilityMeasure_vpouRevMarginalMeasure {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {T t : ℝ} (ht : t < T) : IsProbabilityMeasure (vpouRevMarginalMeasure p₀ T t) :=
  vpouRevMarginalMeasure_apply p₀ T t ▸ isProbabilityMeasure_vpouMarginalMeasure (sub_pos.mpr ht)

/-- Every polynomial moment `x ↦ ‖x‖ ^ m` is integrable under `vpouRevMarginalMeasure p₀ T t`. -/
theorem integrable_norm_pow_vpouRevMarginalMeasure {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (m : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ m) (vpouRevMarginalMeasure p₀ T t) :=
  vpouRevMarginalMeasure_apply p₀ T t ▸
    integrable_norm_pow_vpouMarginalMeasure (sub_pos.mpr ht) hsupp m

/-- Any `AEStronglyMeasurable` map of polynomial growth is integrable under `ρ_t`. -/
theorem integrable_of_hasPolynomialGrowth_vpouRevMarginalMeasure {F : Type*} [NormedAddCommGroup F]
    {p₀ : Measure E} [IsProbabilityMeasure p₀] {R T t : ℝ} (ht : t < T)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_meas : AEStronglyMeasurable f (vpouRevMarginalMeasure p₀ T t))
    (hf_poly : HasPolynomialGrowth f) : Integrable f (vpouRevMarginalMeasure p₀ T t) := by
  obtain ⟨C, k, hC, hb⟩ := hf_poly
  have h0 : Integrable (fun _ : E ↦ (1 : ℝ)) (vpouRevMarginalMeasure p₀ T t) := by
    simpa using integrable_norm_pow_vpouRevMarginalMeasure ht hsupp 0
  exact ((h0.add (integrable_norm_pow_vpouRevMarginalMeasure ht hsupp k)).const_mul C).mono'
    hf_meas (Eventually.of_forall hb)

private lemma memLp_nat_of_hasPolynomialGrowth_vpouRevMarginalMeasure
    {F : Type*} [NormedAddCommGroup F] {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_meas : AEStronglyMeasurable f (vpouRevMarginalMeasure p₀ T t))
    (hf_poly : HasPolynomialGrowth f) {n : ℕ} (hn : n ≠ 0) :
    MemLp f n (vpouRevMarginalMeasure p₀ T t) := by
  have hint := integrable_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    (hf_meas.norm.pow n) (hasPolynomialGrowth_norm_pow hf_poly n)
  rw [MemLp]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := (n : ℝ≥0∞))
    (by exact_mod_cast hn) (ENNReal.natCast_ne_top n) hf_meas]
  have hcongr : (fun x : E ↦ ‖f x‖ₑ ^ (n : ℝ≥0∞).toReal) = fun x : E ↦ ‖‖f x‖ ^ n‖ₑ :=
    funext fun x ↦ by
      rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast,
        Real.eNorm_eq_ofReal (pow_nonneg (norm_nonneg _) n),
        ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _) n]
  exact hcongr ▸ hint.hasFiniteIntegral

/-- Any `AEStronglyMeasurable` map of polynomial growth belongs to `L²(ρ_t)`. -/
theorem memLp_two_of_hasPolynomialGrowth_vpouRevMarginalMeasure {F : Type*} [NormedAddCommGroup F]
    {p₀ : Measure E} [IsProbabilityMeasure p₀] {R T t : ℝ} (ht : t < T)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_meas : AEStronglyMeasurable f (vpouRevMarginalMeasure p₀ T t))
    (hf_poly : HasPolynomialGrowth f) : MemLp f 2 (vpouRevMarginalMeasure p₀ T t) :=
  memLp_nat_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp hf_meas hf_poly (by norm_num)

/-- Any `AEStronglyMeasurable` map of polynomial growth belongs to `L⁴(ρ_t)`. -/
theorem memLp_four_of_hasPolynomialGrowth_vpouRevMarginalMeasure {F : Type*} [NormedAddCommGroup F]
    {p₀ : Measure E} [IsProbabilityMeasure p₀] {R T t : ℝ} (ht : t < T)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_meas : AEStronglyMeasurable f (vpouRevMarginalMeasure p₀ T t))
    (hf_poly : HasPolynomialGrowth f) : MemLp f 4 (vpouRevMarginalMeasure p₀ T t) :=
  memLp_nat_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp hf_meas hf_poly (by norm_num)

/-- Any continuous map of polynomial growth is integrable under `ρ_t`. -/
theorem integrable_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
    {F : Type*} [NormedAddCommGroup F] {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_cont : Continuous f) (hf_poly : HasPolynomialGrowth f) :
    Integrable f (vpouRevMarginalMeasure p₀ T t) :=
  integrable_of_hasPolynomialGrowth_vpouRevMarginalMeasure
    ht hsupp hf_cont.aestronglyMeasurable hf_poly

/-- Any continuous map of polynomial growth belongs to `L²(ρ_t)`. -/
theorem memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
    {F : Type*} [NormedAddCommGroup F] {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_cont : Continuous f) (hf_poly : HasPolynomialGrowth f) :
    MemLp f 2 (vpouRevMarginalMeasure p₀ T t) :=
  memLp_two_of_hasPolynomialGrowth_vpouRevMarginalMeasure
    ht hsupp hf_cont.aestronglyMeasurable hf_poly

/-- Any continuous map of polynomial growth belongs to `L⁴(ρ_t)`. -/
theorem memLp_four_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
    {F : Type*} [NormedAddCommGroup F] {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {f : E → F}
    (hf_cont : Continuous f) (hf_poly : HasPolynomialGrowth f) :
    MemLp f 4 (vpouRevMarginalMeasure p₀ T t) :=
  memLp_four_of_hasPolynomialGrowth_vpouRevMarginalMeasure
    ht hsupp hf_cont.aestronglyMeasurable hf_poly

private lemma hasPolynomialGrowth_vpouScore {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    HasPolynomialGrowth (vpouScore p₀ T t) := by
  have hv : 0 < vpouVar (T - t) := vpouVar_pos (sub_pos.mpr ht)
  refine ⟨(vpouVar (T - t))⁻¹ * max 1 R, 1, by positivity, fun x ↦ ?_⟩
  have hle1 : ‖x‖ ≤ max 1 R * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 R)
  have hle2 : R ≤ max 1 R := le_max_right 1 R
  calc ‖vpouScore p₀ T t x‖
      ≤ (vpouVar (T - t))⁻¹ * (‖x‖ + R) := norm_vpouScore_le ht hsupp x
    _ ≤ (vpouVar (T - t))⁻¹ * (max 1 R + max 1 R * ‖x‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hv.le)
    _ = (vpouVar (T - t))⁻¹ * max 1 R * (1 + ‖x‖ ^ 1) := by rw [pow_one]; ring

/-- Polynomial growth of the reverse score-drift field `x ↦ x + ∇ log ρ_t(x)`. -/
theorem hasPolynomialGrowth_id_add_vpouScore {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    HasPolynomialGrowth (fun x : E ↦ x + vpouScore p₀ T t x) :=
  HasPolynomialGrowth.add ⟨1, 1, zero_le_one, fun x ↦ by rw [pow_one, one_mul]; linarith⟩
    (hasPolynomialGrowth_vpouScore ht hsupp)

end RevMarginalMeasure

/-! ### Weak bilinear forms on `WeightedH1` and `E → ℝ` -/

section WeakFormDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

/-- Weak space–time bilinear form associated with the backward VP-OU operator on `WeightedH1`. -/
def vpouWeakFormH1 (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) : ℝ :=
  ∫ x, (deriv (fun s ↦ h s x) t * WeightedSobolev.WeightedH1.value ψ x +
    ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * WeightedSobolev.WeightedH1.value ψ x -
    ⟪∇ (h t) x, WeightedSobolev.WeightedH1.gradient ψ x⟫_ℝ) ∂(vpouRevMarginalMeasure p₀ T t)

/-- Defining formula for `vpouWeakFormH1`. -/
theorem vpouWeakFormH1_def (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ) :
    vpouWeakFormH1 p₀ T t h = fun ψ ↦
      ∫ x, (deriv (fun s ↦ h s x) t * WeightedSobolev.WeightedH1.value ψ x +
        ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * WeightedSobolev.WeightedH1.value ψ x -
        ⟪∇ (h t) x, WeightedSobolev.WeightedH1.gradient ψ x⟫_ℝ)
        ∂(vpouRevMarginalMeasure p₀ T t) := by rfl

/-- Pointwise evaluation of `vpouWeakFormH1`. -/
@[simp] theorem vpouWeakFormH1_apply (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    vpouWeakFormH1 p₀ T t h ψ =
      ∫ x, (deriv (fun s ↦ h s x) t * WeightedSobolev.WeightedH1.value ψ x +
        ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * WeightedSobolev.WeightedH1.value ψ x -
        ⟪∇ (h t) x, WeightedSobolev.WeightedH1.gradient ψ x⟫_ℝ)
        ∂(vpouRevMarginalMeasure p₀ T t) := by rfl

/-- Negation equivariance of `vpouWeakFormH1` in the test function `ψ`. -/
theorem vpouWeakFormH1_neg (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    vpouWeakFormH1 p₀ T t h (-ψ) = -vpouWeakFormH1 p₀ T t h ψ := by
  rw [vpouWeakFormH1_apply, vpouWeakFormH1_apply, ← integral_neg]
  have hval : ⇑(WeightedH1.value (-ψ)) =ᵐ[vpouRevMarginalMeasure p₀ T t]
      -⇑(WeightedH1.value ψ) := by
    rw [WeightedH1.value_neg, vpouRevMarginalMeasure_eq_weightedLebesgue]
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_neg (WeightedH1.value ψ)
  have hgrad : ⇑(WeightedH1.gradient (-ψ)) =ᵐ[vpouRevMarginalMeasure p₀ T t]
      -⇑(WeightedH1.gradient ψ) := by
    rw [WeightedH1.gradient_neg, vpouRevMarginalMeasure_eq_weightedLebesgue]
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_neg (WeightedH1.gradient ψ)
  refine integral_congr_ae ?_; filter_upwards [hval, hgrad] with x hx1 hx2
  simp only [hx1, hx2, Pi.neg_apply, inner_neg_right]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_sub_apply_local {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    ∇ (f₁ - f₂) x = ∇ f₁ x - ∇ f₂ x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, fderiv_sub h₁ h₂, map_sub, toDual_gradient, toDual_gradient]

/-- Subtraction linearity of `vpouWeakFormH1` in the first argument `h`. -/
theorem vpouWeakFormH1_sub_left {p₀ : Measure E} {T t : ℝ} {h₁ h₂ : ℝ → E → ℝ}
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤)
    (ht₁ : ∀ x, DifferentiableAt ℝ (fun s ↦ h₁ s x) t)
    (ht₂ : ∀ x, DifferentiableAt ℝ (fun s ↦ h₂ s x) t)
    (hx₁ : ∀ x, DifferentiableAt ℝ (h₁ t) x) (hx₂ : ∀ x, DifferentiableAt ℝ (h₂ t) x)
    (hint₁ : Integrable (fun x ↦ deriv (fun s ↦ h₁ s x) t * WeightedH1.value ψ x +
      ⟪x + vpouScore p₀ T t x, ∇ (h₁ t) x⟫_ℝ * WeightedH1.value ψ x -
      ⟪∇ (h₁ t) x, WeightedH1.gradient ψ x⟫_ℝ) (vpouRevMarginalMeasure p₀ T t))
    (hint₂ : Integrable (fun x ↦ deriv (fun s ↦ h₂ s x) t * WeightedH1.value ψ x +
      ⟪x + vpouScore p₀ T t x, ∇ (h₂ t) x⟫_ℝ * WeightedH1.value ψ x -
      ⟪∇ (h₂ t) x, WeightedH1.gradient ψ x⟫_ℝ) (vpouRevMarginalMeasure p₀ T t)) :
    vpouWeakFormH1 p₀ T t (h₁ - h₂) ψ =
      vpouWeakFormH1 p₀ T t h₁ ψ - vpouWeakFormH1 p₀ T t h₂ ψ := by
  rw [vpouWeakFormH1_apply, vpouWeakFormH1_apply, vpouWeakFormH1_apply, ← integral_sub hint₁ hint₂]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hdt : deriv (fun s ↦ (h₁ - h₂) s x) t =
      deriv (fun s ↦ h₁ s x) t - deriv (fun s ↦ h₂ s x) t := deriv_sub (ht₁ x) (ht₂ x)
  have hgr : ∇ ((h₁ - h₂) t) x = ∇ (h₁ t) x - ∇ (h₂ t) x :=
    gradient_sub_apply_local (hx₁ x) (hx₂ x)
  rw [hdt, hgr, inner_sub_right, inner_sub_left]; ring

/-- Pointwise weak bilinear form associated with the backward VP-OU operator for `ψ : E → ℝ`. -/
def vpouWeakForm (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ) (ψ : E → ℝ) : ℝ :=
  ∫ x, (deriv (fun s ↦ h s x) t * ψ x +
    ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * ψ x -
    ⟪∇ (h t) x, ∇ ψ x⟫_ℝ) ∂(vpouRevMarginalMeasure p₀ T t)

/-- Defining formula for `vpouWeakForm`. -/
theorem vpouWeakForm_def (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ) :
    vpouWeakForm p₀ T t h = fun ψ ↦
      ∫ x, (deriv (fun s ↦ h s x) t * ψ x +
        ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * ψ x -
        ⟪∇ (h t) x, ∇ ψ x⟫_ℝ) ∂(vpouRevMarginalMeasure p₀ T t) := by rfl

/-- Pointwise evaluation of `vpouWeakForm`. -/
@[simp] theorem vpouWeakForm_apply (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ) (ψ : E → ℝ) :
    vpouWeakForm p₀ T t h ψ =
      ∫ x, (deriv (fun s ↦ h s x) t * ψ x +
        ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * ψ x -
        ⟪∇ (h t) x, ∇ ψ x⟫_ℝ) ∂(vpouRevMarginalMeasure p₀ T t) := by rfl

/-- Compatibility of `vpouWeakFormH1` and `vpouWeakForm` under `WeightedH1.ofContDiffMemLp`. -/
theorem vpouWeakFormH1_ofContDiffMemLp (p₀ : Measure E) (T t : ℝ) (h : ℝ → E → ℝ)
    (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (weightedLebesgue (vpouRevMarginalDensity p₀ T t)))
    (hgmem : MemLp (∇ ψ) 2 (weightedLebesgue (vpouRevMarginalDensity p₀ T t))) :
    vpouWeakFormH1 p₀ T t h (WeightedSobolev.WeightedH1.ofContDiffMemLp
      (vpouRevMarginalDensity p₀ T t) ψ hψ hmem hgmem) = vpouWeakForm p₀ T t h ψ := by
  rw [vpouWeakFormH1_apply, vpouWeakForm_apply, vpouRevMarginalMeasure_eq_weightedLebesgue]
  have hval := WeightedH1.value_ofContDiffMemLp_ae (vpouRevMarginalDensity p₀ T t) ψ hψ hmem hgmem
  have hgrad :=
    WeightedH1.gradient_ofContDiffMemLp_ae (vpouRevMarginalDensity p₀ T t) ψ hψ hmem hgmem
  refine integral_congr_ae ?_; filter_upwards [hval, hgrad] with x hx1 hx2; rw [hx1, hx2]

/-- Time-integrated space–time weak bilinear form on a time set `I` with respect to `ν`. -/
def vpouSpaceTimeWeakForm (ν : Measure ℝ) (I : Set ℝ) (p₀ : Measure E) (T : ℝ)
    (h ψ : ℝ → E → ℝ) : ℝ :=
  ∫ t in I, vpouWeakForm p₀ T t h (ψ t) ∂ν

/-- Defining formula for `vpouSpaceTimeWeakForm`. -/
theorem vpouSpaceTimeWeakForm_def (ν : Measure ℝ) (I : Set ℝ) (p₀ : Measure E) (T : ℝ) :
    vpouSpaceTimeWeakForm ν I p₀ T = fun h ψ ↦
      ∫ t in I, vpouWeakForm p₀ T t h (ψ t) ∂ν := by rfl

/-- Pointwise evaluation of `vpouSpaceTimeWeakForm`. -/
@[simp] theorem vpouSpaceTimeWeakForm_apply (ν : Measure ℝ) (I : Set ℝ) (p₀ : Measure E)
    (T : ℝ) (h ψ : ℝ → E → ℝ) :
    vpouSpaceTimeWeakForm ν I p₀ T h ψ = ∫ t in I, vpouWeakForm p₀ T t h (ψ t) ∂ν := by rfl

end WeakFormDefs

/-! ### Integration by parts and equivalence of strong and weak operators -/

section IntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

private lemma memLp_value_vpouRevMarginalMeasure (p₀ : Measure E) (T t : ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    MemLp (WeightedH1.value ψ) 2 (vpouRevMarginalMeasure p₀ T t) := by
  rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.value ψ)

private lemma memLp_gradient_vpouRevMarginalMeasure (p₀ : Measure E) (T t : ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    MemLp (WeightedH1.gradient ψ) 2 (vpouRevMarginalMeasure p₀ T t) := by
  rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient ψ)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_inner_of_memLp_two {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_mul_inner_const_of_memLp_two {μ : Measure E} {F : E → ℝ} {g : E → E}
    (hFm : AEStronglyMeasurable F μ) (hF : MemLp F 2 μ) (hg : MemLp g 2 μ) (v : E) :
    Integrable (fun x ↦ F x * ⟪g x, v⟫_ℝ) μ := by
  refine ((hF.norm.integrable_mul hg.norm).mul_const ‖v‖).mono'
    (hFm.mul (hg.aestronglyMeasurable.inner aestronglyMeasurable_const))
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (g x) v) (abs_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_one_gradient_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (∇ f) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
    (hf.fderiv_right (by norm_num))

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma hasPolynomialGrowth_inner_const_fderiv {g : E → E} (hg : ContDiff ℝ 1 g)
    (hg_hess : HasPolynomialGrowth (fderiv ℝ g)) (v : E) :
    HasPolynomialGrowth (fun x ↦ fderiv ℝ (fun y ↦ ⟪g y, v⟫_ℝ) x v) := by
  obtain ⟨C, k, hC, hb⟩ := hg_hess
  refine ⟨C * ‖v‖ * ‖v‖, k, by positivity, fun x ↦ ?_⟩
  have hcomp : fderiv ℝ (fun y ↦ ⟪g y, v⟫_ℝ) x = (innerSLFlip ℝ v).comp (fderiv ℝ g x) :=
    ((innerSLFlip ℝ v).hasFDerivAt.comp x (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  dsimp only; rw [hcomp, ContinuousLinearMap.comp_apply, innerSLFlip_apply_apply, Real.norm_eq_abs]
  calc |⟪fderiv ℝ g x v, v⟫_ℝ|
      ≤ ‖fderiv ℝ g x v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ g x‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ g x).le_opNorm v) (norm_nonneg _)
    _ ≤ (C * (1 + ‖x‖ ^ k) * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
          (norm_nonneg _)
    _ = C * ‖v‖ * ‖v‖ * (1 + ‖x‖ ^ k) := by ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasPolynomialGrowth_laplacian_of_contDiff_two {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_hess : HasPolynomialGrowth (fderiv ℝ (∇ f))) :
    HasPolynomialGrowth (Δ f) := by
  obtain ⟨C, k, hC, hb⟩ := hf_hess
  refine ⟨(Module.finrank ℝ E : ℝ) * C, k, by positivity, fun x ↦ ?_⟩
  have hnorm_eq : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖fderiv ℝ (∇ f) x‖ := by
    have heq : fderiv ℝ f = (InnerProductSpace.toDual ℝ E).toContinuousLinearMap ∘ ∇ f := by
      ext y v; simp
    have hd := (contDiff_one_gradient_of_contDiff_two hf).differentiable one_ne_zero x
    have hcomp : fderiv ℝ (fderiv ℝ f) x =
        (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp (fderiv ℝ (∇ f) x) := by
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp))
  exact (TauCeti.norm_laplacian_le f x).trans
    ((mul_le_mul_of_nonneg_left (hnorm_eq.trans (hb x)) (Nat.cast_nonneg _)).trans_eq (by ring))

private lemma vpou_dir_coeff_memLp {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    {h_t : E → ℝ} (hh_C2 : ContDiff ℝ 2 h_t)
    (hh_grad_poly : HasPolynomialGrowth (∇ h_t))
    (hh_hess_poly : HasPolynomialGrowth (fderiv ℝ (∇ h_t))) (v : E) :
    ContDiff ℝ 1 (fun x ↦ ⟪∇ h_t x, v⟫_ℝ) ∧
    MemLp (fun x ↦ ⟪∇ h_t x, v⟫_ℝ) 2 (vpouRevMarginalMeasure p₀ T t) ∧
    MemLp (fun x ↦ fderiv ℝ (fun y ↦ ⟪∇ h_t y, v⟫_ℝ) x v +
      ⟪vpouScore p₀ T t x, v⟫_ℝ * ⟪∇ h_t x, v⟫_ℝ) 2 (vpouRevMarginalMeasure p₀ T t) := by
  have hgrad_C1 := contDiff_one_gradient_of_contDiff_two hh_C2
  have hF_C1 : ContDiff ℝ 1 (fun x ↦ ⟪∇ h_t x, v⟫_ℝ) := (innerSLFlip ℝ v).contDiff.comp hgrad_C1
  have hF_poly : HasPolynomialGrowth (fun x ↦ ⟪∇ h_t x, v⟫_ℝ) :=
    hasPolynomialGrowth_inner hh_grad_poly (hasPolynomialGrowth_const v)
  have hB_poly := (hasPolynomialGrowth_inner_const_fderiv hgrad_C1 hh_hess_poly v).add
    ((hasPolynomialGrowth_inner (hasPolynomialGrowth_vpouScore ht hsupp)
      (hasPolynomialGrowth_const v)).mul hF_poly)
  have hB_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ ⟪∇ h_t y, v⟫_ℝ) x v +
      ⟪vpouScore p₀ T t x, v⟫_ℝ * ⟪∇ h_t x, v⟫_ℝ) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hF_C1.continuous_fderiv one_ne_zero)).add
      (((continuous_vpouScore ht hsupp).inner continuous_const).mul hF_C1.continuous)
  exact ⟨hF_C1,
    memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
      ht hsupp hF_C1.continuous hF_poly,
    memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
      ht hsupp hB_cont hB_poly⟩

private lemma vpou_line_ibp_dir {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    {h_t : E → ℝ} (hh_C2 : ContDiff ℝ 2 h_t)
    (hh_grad_poly : HasPolynomialGrowth (∇ h_t))
    (hh_hess_poly : HasPolynomialGrowth (fderiv ℝ (∇ h_t)))
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) (v : E) :
    ∫ x, (⟪∇ h_t x, v⟫_ℝ * ⟪WeightedH1.gradient ψ x, v⟫_ℝ +
      (fderiv ℝ (fun y ↦ ⟪∇ h_t y, v⟫_ℝ) x v +
        ⟪vpouScore p₀ T t x, v⟫_ℝ * ⟪∇ h_t x, v⟫_ℝ) * WeightedH1.value ψ x)
      ∂(vpouRevMarginalMeasure p₀ T t) = 0 := by
  let ρ := vpouRevMarginalDensity p₀ T t
  let μ := vpouRevMarginalMeasure p₀ T t
  let u := ⇑(WeightedH1.value ψ)
  let g := ⇑(WeightedH1.gradient ψ)
  have hρ_cont := continuous_vpouRevMarginalDensity ht hsupp
  have hρ_meas : AEMeasurable ρ volume := hρ_cont.measurable.aemeasurable
  have hρ_nonneg : ∀ᵐ x ∂volume, 0 ≤ ρ x := Eventually.of_forall (vpouRevMarginalDensity_nonneg ht)
  obtain ⟨hF_C1, hF_mem2, hB_mem2⟩ :=
    vpou_dir_coeff_memLp ht hsupp hh_C2 hh_grad_poly hh_hess_poly v
  let F : E → ℝ := fun x ↦ ⟪∇ h_t x, v⟫_ℝ
  let G : E → ℝ := fun x ↦ F x * ρ x
  let B : E → ℝ := fun x ↦ fderiv ℝ F x v + ⟪vpouScore p₀ T t x, v⟫_ℝ * F x
  have hρ_C1 : ContDiff ℝ 1 ρ :=
    (contDiff_two_vpouRevMarginalDensity_space ht hsupp).of_le (by norm_num)
  have hu_mem2 := memLp_value_vpouRevMarginalMeasure p₀ T t ψ
  have hg_mem2 := memLp_gradient_vpouRevMarginalMeasure p₀ T t ψ
  have hfderivG_eq : ∀ x, fderiv ℝ G x v = B x * ρ x := fun x ↦ by
    have hmul : fderiv ℝ (fun y ↦ F y * ρ y) x = F x • fderiv ℝ ρ x + ρ x • fderiv ℝ F x :=
      ((hF_C1.differentiable one_ne_zero x).hasFDerivAt.mul
        (hρ_C1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hρ_v : fderiv ℝ ρ x v = ρ x * ⟪vpouScore p₀ T t x, v⟫_ℝ := by
      rw [← inner_gradient_left, gradient_vpouRevMarginalDensity_eq_smul_vpouScore ht x,
        real_inner_smul_left]
    change fderiv ℝ (fun y ↦ F y * ρ y) x v = B x * ρ x
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hρ_v]
    dsimp only [B]; ring
  have hline : HasWeakLineDerivOn volume (⊤ : Opens E) (fun x ↦ G x • u x)
      (fun x ↦ G x • innerSL ℝ (g x) v + fderiv ℝ G x v • u x) v :=
    ((ψ.hasWeakFDerivOn hρ_meas (Eventually.of_forall
      (vpouRevMarginalDensity_pos ht))).hasWeakLineDerivOn v).contDiffOn_smul_of_ne_zero
      (n := 1) (hF_C1.mul hρ_C1).contDiffOn (by norm_num)
  obtain ⟨C_cut, hC_cut, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  let r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  choose η η' hη_cd hη_rng hη_one hη_zero hη_fderiv hη_bound using
    fun k : ℕ ↦ hcut 0 (r k) (by positivity)
  let φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    { toFun := η k, contDiff' := hη_cd k ⊤,
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (2 * r k)) fun x hx ↦ by
          by_contra hmem; rw [Metric.mem_closedBall, not_le] at hmem; exact hx (hη_zero k x hmem),
      tsupport_subset' := Set.subset_univ _ }
  have hibp : ∀ k : ℕ, ∫ x, η' k x v * (F x * u x * ρ x) =
      -∫ x, η k x * ((F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x) := fun k ↦ by
    have h0 := hline.integral_lineDeriv_smul_eq_neg_integral_smul (φ k)
    have hlhs : ∫ x, lineDeriv ℝ (φ k : E → ℝ) x v • (G x • u x) =
        ∫ x, η' k x v * (F x * u x * ρ x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        have hld : lineDeriv ℝ (φ k : E → ℝ) x v = η' k x v := by
          change lineDeriv ℝ (η k) x v = η' k x v
          rw [(hη_fderiv k x).differentiableAt.lineDeriv_eq_fderiv, (hη_fderiv k x).fderiv]
        simp only [smul_eq_mul, hld, G]; ring)
    have hrhs : ∫ x, (φ k : E → ℝ) x • (G x • innerSL ℝ (g x) v + fderiv ℝ G x v • u x) =
        ∫ x, η k x * ((F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        have hcoe : (φ k : E → ℝ) x = η k x := rfl
        simp only [hcoe, smul_eq_mul, innerSL_apply_apply, hfderivG_eq x, G]; ring)
    rwa [hlhs, hrhs] at h0
  have hFu_vol : Integrable (fun x ↦ |F x * u x| * ρ x) volume :=
    ((integrable_weightedLebesgue_iff hρ_cont.aestronglyMeasurable hρ_nonneg).mp
      (vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸
        hF_mem2.integrable_mul hu_mem2).norm).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hH_vol : Integrable (fun x ↦ (F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x) volume :=
    ((integrable_weightedLebesgue_iff hρ_cont.aestronglyMeasurable hρ_nonneg).mp
      (vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸
        ((integrable_mul_inner_const_of_memLp_two
          hF_C1.continuous.aestronglyMeasurable hF_mem2 hg_mem2 v).add
          (hB_mem2.integrable_mul hu_mem2)))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hu_vol : AEStronglyMeasurable u volume := by
    have hu_w : AEStronglyMeasurable u (weightedLebesgue ρ) :=
      vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hu_mem2.aestronglyMeasurable
    rw [weightedLebesgue_def] at hu_w
    exact hu_w.mono_ac (withDensity_absolutelyContinuous' hρ_meas.ennreal_ofReal
      (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (vpouRevMarginalDensity_pos ht x)).ne'))
  have h_lhs_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, η' k x v * (F x * u x * ρ x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : E, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ η' k x v * (F x * u x * ρ x)) (fun x ↦ C_cut * ‖v‖ * (|F x * u x| * ρ x))
      (fun k ↦ (((((hη_cd k 1).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
          (hη_fderiv k x).fderiv)).mul
        ((hF_C1.continuous.aestronglyMeasurable.mul hu_vol).mul hρ_cont.aestronglyMeasurable)))
      (hFu_vol.const_mul (C_cut * ‖v‖)) (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have hr1 : (r k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [r]; linarith)
      have h1 : ‖η' k x v‖ ≤ C_cut * ‖v‖ := ((η' k x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hη_bound k x).trans (mul_le_of_le_one_right hC_cut hr1))
          (norm_nonneg _))
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (vpouRevMarginalDensity_nonneg ht x), abs_mul]
      exact mul_le_mul_of_nonneg_right h1
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (vpouRevMarginalDensity_nonneg ht x))
    · obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      have hlt : ‖x‖ < r k := by have hKk : (K : ℝ) ≤ k := Nat.cast_le.mpr hk; dsimp [r]; linarith
      have hball : x ∈ Metric.ball (0 : E) (r k) := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have hev : η k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
        exact hη_one k y (Metric.ball_subset_closedBall hy)
      have hη'0 : η' k x = 0 := by rw [← (hη_fderiv k x).fderiv, hev.fderiv_eq, fderiv_const_apply]
      simp [hη'0]
  have h_rhs_tendsto : Tendsto
      (fun k : ℕ ↦ -∫ x, η k x * ((F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x))
      atTop (𝓝 (-∫ x, (F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ η k x * ((F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x))
      (fun x ↦ ‖(F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x‖)
      (fun k ↦ (hη_cd k 0).continuous.aestronglyMeasurable.mul hH_vol.aestronglyMeasurable)
      hH_vol.norm (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_))
    · rw [norm_mul, Real.norm_of_nonneg (hη_rng k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη_rng k x).2
    · obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      have hle : x ∈ Metric.closedBall (0 : E) (r k) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hKk : (K : ℝ) ≤ k := Nat.cast_le.mpr hk; dsimp [r]; linarith
      rw [hη_one k x hle, one_mul]
  rw [show (fun k : ℕ ↦ ∫ x, η' k x v * (F x * u x * ρ x)) = _ from funext hibp] at h_lhs_tendsto
  have hlim := tendsto_nhds_unique h_rhs_tendsto h_lhs_tendsto
  have hint_eq : ∫ x, (F x * ⟪g x, v⟫_ℝ + B x * u x) ∂μ =
      ∫ x, (F x * ⟪g x, v⟫_ℝ + B x * u x) * ρ x := by
    dsimp only [μ]; rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
    exact integral_weightedLebesgue_real hρ_meas hρ_nonneg _
  have hgoal : ∫ x, (F x * ⟪g x, v⟫_ℝ + B x * u x) ∂μ = 0 := by rw [hint_eq]; linarith
  exact hgoal

/-- Integration by parts for the Laplacian against a `WeightedH1` test function under `ρ_t`. -/
theorem vpou_integral_laplacian_mul_eq_neg_gradient_H1 {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    {h_t : E → ℝ} (hh_C2 : ContDiff ℝ 2 h_t) (hh_grad_poly : HasPolynomialGrowth (∇ h_t))
    (hh_hess_poly : HasPolynomialGrowth (fderiv ℝ (∇ h_t)))
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    ∫ x, Δ h_t x * WeightedH1.value ψ x ∂(vpouRevMarginalMeasure p₀ T t) =
      -(∫ x, ⟪∇ h_t x, WeightedH1.gradient ψ x⟫_ℝ ∂(vpouRevMarginalMeasure p₀ T t)) -
        ∫ x, ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ * WeightedH1.value ψ x
          ∂(vpouRevMarginalMeasure p₀ T t) := by
  let μ := vpouRevMarginalMeasure p₀ T t
  let u := ⇑(WeightedH1.value ψ)
  let g := ⇑(WeightedH1.gradient ψ)
  let b := stdOrthonormalBasis ℝ E
  have hgrad_C1 := contDiff_one_gradient_of_contDiff_two hh_C2
  have hu_mem2 := memLp_value_vpouRevMarginalMeasure p₀ T t ψ
  have hg_mem2 := memLp_gradient_vpouRevMarginalMeasure p₀ T t ψ
  have hint_lap : Integrable (fun x ↦ Δ h_t x * u x) μ :=
    (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      (_root_.ContDiff.continuous_laplacian hh_C2)
      (hasPolynomialGrowth_laplacian_of_contDiff_two hh_C2 hh_hess_poly)).integrable_mul hu_mem2
  have hint_grad : Integrable (fun x ↦ ⟪∇ h_t x, g x⟫_ℝ) μ :=
    integrable_inner_of_memLp_two
      (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
      ht hsupp hgrad_C1.continuous hh_grad_poly) hg_mem2
  have hint_score : Integrable (fun x ↦ ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ * u x) μ :=
    (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      ((continuous_vpouScore ht hsupp).inner hgrad_C1.continuous)
      (hasPolynomialGrowth_inner (hasPolynomialGrowth_vpouScore ht hsupp)
        hh_grad_poly)).integrable_mul hu_mem2
  have hdir_int : ∀ i, Integrable (fun x ↦ ⟪∇ h_t x, b i⟫_ℝ * ⟪g x, b i⟫_ℝ +
      (fderiv ℝ (fun y ↦ ⟪∇ h_t y, b i⟫_ℝ) x (b i) +
        ⟪vpouScore p₀ T t x, b i⟫_ℝ * ⟪∇ h_t x, b i⟫_ℝ) * u x) μ := fun i ↦ by
    obtain ⟨hF_C1, hF_mem2, hB_mem2⟩ :=
      vpou_dir_coeff_memLp ht hsupp hh_C2 hh_grad_poly hh_hess_poly (b i)
    exact (integrable_mul_inner_const_of_memLp_two
      hF_C1.continuous.aestronglyMeasurable hF_mem2 hg_mem2 (b i)).add
      (hB_mem2.integrable_mul hu_mem2)
  have hsum_zero : ∫ x, ∑ i, (⟪∇ h_t x, b i⟫_ℝ * ⟪g x, b i⟫_ℝ +
      (fderiv ℝ (fun y ↦ ⟪∇ h_t y, b i⟫_ℝ) x (b i) +
        ⟪vpouScore p₀ T t x, b i⟫_ℝ * ⟪∇ h_t x, b i⟫_ℝ) * u x) ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hdir_int i]
    exact Finset.sum_eq_zero fun i _ ↦
      vpou_line_ibp_dir ht hsupp hh_C2 hh_grad_poly hh_hess_poly ψ (b i)
  have hpt_sum : ∀ x, ∑ i, (⟪∇ h_t x, b i⟫_ℝ * ⟪g x, b i⟫_ℝ +
      (fderiv ℝ (fun y ↦ ⟪∇ h_t y, b i⟫_ℝ) x (b i) +
        ⟪vpouScore p₀ T t x, b i⟫_ℝ * ⟪∇ h_t x, b i⟫_ℝ) * u x) =
      ⟪∇ h_t x, g x⟫_ℝ + (Δ h_t x + ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ) * u x := fun x ↦ by
    have h1 : ∑ i, ⟪∇ h_t x, b i⟫_ℝ * ⟪g x, b i⟫_ℝ = ⟪∇ h_t x, g x⟫_ℝ := by
      simpa only [real_inner_comm (b _) (g x)] using b.sum_inner_mul_inner (∇ h_t x) (g x)
    have h2 : ∑ i, fderiv ℝ (fun y ↦ ⟪∇ h_t y, b i⟫_ℝ) x (b i) = Δ h_t x := by
      have hf : ∀ i, (fun y ↦ ⟪∇ h_t y, b i⟫_ℝ) = fun y ↦ fderiv ℝ h_t y (b i) :=
        fun _ ↦ funext fun _ ↦ inner_gradient_left
      simp_rw [hf]
      exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hh_C2.fderiv_right (by norm_num)).differentiable one_ne_zero x)).symm
    have h3 : ∑ i, ⟪vpouScore p₀ T t x, b i⟫_ℝ * ⟪∇ h_t x, b i⟫_ℝ =
        ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ := by
      simpa only [real_inner_comm (b _) (∇ h_t x)] using
        b.sum_inner_mul_inner (vpouScore p₀ T t x) (∇ h_t x)
    rw [Finset.sum_add_distrib, h1, ← Finset.sum_mul, Finset.sum_add_distrib, h2, h3]
  simp_rw [hpt_sum] at hsum_zero
  have hint_add : Integrable (fun x ↦ (Δ h_t x + ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ) * u x) μ :=
    (hint_lap.add hint_score).congr (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply]; ring)
  rw [integral_add (f := fun x ↦ ⟪∇ h_t x, g x⟫_ℝ)
    (g := fun x ↦ (Δ h_t x +
      ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ) * u x) hint_grad hint_add] at hsum_zero
  have hint_split : ∫ x, (Δ h_t x + ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ) * u x ∂μ =
      (∫ x, Δ h_t x * u x ∂μ) + ∫ x, ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ * u x ∂μ := by
    rw [← integral_add (f := fun x ↦ Δ h_t x * u x)
      (g := fun x ↦ ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ * u x) hint_lap hint_score]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [hint_split] at hsum_zero
  change ∫ x, Δ h_t x * u x ∂μ = -(∫ x, ⟪∇ h_t x, g x⟫_ℝ ∂μ) -
    ∫ x, ⟪vpouScore p₀ T t x, ∇ h_t x⟫_ℝ * u x ∂μ
  linarith

/-- Equivalence between the strong space–time operator pairing and `vpouWeakFormH1`. -/
theorem vpou_strong_eq_weakFormH1 {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {h : ℝ → E → ℝ}
    (hh_C2 : ContDiff ℝ 2 (h t))
    (hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ h s x) t)
      (vpouRevMarginalMeasure p₀ T t))
    (hdt_poly : HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ h s x) t))
    (hh_grad_poly : HasPolynomialGrowth (∇ (h t)))
    (hh_hess_poly : HasPolynomialGrowth (fderiv ℝ (∇ (h t))))
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    ∫ x, vpouSpaceTimeOp p₀ T h t x * WeightedH1.value ψ x ∂(vpouRevMarginalMeasure p₀ T t) =
      vpouWeakFormH1 p₀ T t h ψ := by
  let μ := vpouRevMarginalMeasure p₀ T t
  let u := ⇑(WeightedH1.value ψ)
  let g := ⇑(WeightedH1.gradient ψ)
  have hgrad_C1 := contDiff_one_gradient_of_contDiff_two hh_C2
  have hu_mem2 := memLp_value_vpouRevMarginalMeasure p₀ T t ψ
  have hg_mem2 := memLp_gradient_vpouRevMarginalMeasure p₀ T t ψ
  have hint1 : Integrable (fun x ↦ deriv (fun s ↦ h s x) t * u x) μ :=
    (memLp_two_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      hdt_meas hdt_poly).integrable_mul
      hu_mem2
  have hint2 : Integrable (fun x ↦ ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x) μ :=
    (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      ((continuous_id.add (continuous_vpouScore ht hsupp)).inner hgrad_C1.continuous)
      (hasPolynomialGrowth_inner (hasPolynomialGrowth_id_add_vpouScore ht hsupp)
        hh_grad_poly)).integrable_mul hu_mem2
  have hint3 : Integrable (fun x ↦ ⟪vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x) μ :=
    (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      ((continuous_vpouScore ht hsupp).inner hgrad_C1.continuous)
      (hasPolynomialGrowth_inner (hasPolynomialGrowth_vpouScore ht hsupp)
        hh_grad_poly)).integrable_mul hu_mem2
  have hint4 : Integrable (fun x ↦ Δ (h t) x * u x) μ :=
    (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      (_root_.ContDiff.continuous_laplacian hh_C2)
      (hasPolynomialGrowth_laplacian_of_contDiff_two hh_C2 hh_hess_poly)).integrable_mul hu_mem2
  have hint_grad : Integrable (fun x ↦ ⟪∇ (h t) x, g x⟫_ℝ) μ :=
    integrable_inner_of_memLp_two
      (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
      ht hsupp hgrad_C1.continuous hh_grad_poly) hg_mem2
  have hsplit_lhs : ∫ x, vpouSpaceTimeOp p₀ T h t x * u x ∂μ =
      (∫ x, deriv (fun s ↦ h s x) t * u x ∂μ) +
        (∫ x, ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x ∂μ) +
        (∫ x, ⟪vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x ∂μ) + (∫ x, Δ (h t) x * u x ∂μ) := by
    have hpt : ∀ x, vpouSpaceTimeOp p₀ T h t x * u x =
        deriv (fun s ↦ h s x) t * u x + ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x +
        ⟪vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x + Δ (h t) x * u x := fun x ↦ by
      rw [vpouSpaceTimeOp_apply, vpouRevDrift_apply,
        show x + (2 : ℝ) • vpouScore p₀ T t x = (x + vpouScore p₀ T t x) + vpouScore p₀ T t x
          by rw [two_smul, add_assoc], inner_add_left]; ring
    simp_rw [hpt]
    rw [integral_add
        (f := fun x ↦ deriv (fun s ↦ h s x) t * u x +
          ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x + ⟪vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x)
        (g := fun x ↦ Δ (h t) x * u x) ((hint1.add hint2).add hint3) hint4,
      integral_add
        (f := fun x ↦ deriv (fun s ↦ h s x) t * u x + ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x)
        (g := fun x ↦ ⟪vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x) (hint1.add hint2) hint3,
      integral_add (f := fun x ↦ deriv (fun s ↦ h s x) t * u x)
        (g := fun x ↦ ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x) hint1 hint2]
  have hibp := vpou_integral_laplacian_mul_eq_neg_gradient_H1
    ht hsupp hh_C2 hh_grad_poly hh_hess_poly ψ
  have hsplit_rhs : vpouWeakFormH1 p₀ T t h ψ =
      (∫ x, deriv (fun s ↦ h s x) t * u x ∂μ) +
        (∫ x, ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x ∂μ) -
        (∫ x, ⟪∇ (h t) x, g x⟫_ℝ ∂μ) := by
    rw [vpouWeakFormH1_apply]
    change ∫ x, (deriv (fun s ↦ h s x) t * u x +
        ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x - ⟪∇ (h t) x, g x⟫_ℝ) ∂μ = _
    rw [integral_sub
        (f := fun x ↦ deriv (fun s ↦ h s x) t * u x + ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x)
        (g := fun x ↦ ⟪∇ (h t) x, g x⟫_ℝ) (hint1.add hint2) hint_grad,
      integral_add (f := fun x ↦ deriv (fun s ↦ h s x) t * u x)
        (g := fun x ↦ ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * u x) hint1 hint2]
  change ∫ x, vpouSpaceTimeOp p₀ T h t x * u x ∂μ = vpouWeakFormH1 p₀ T t h ψ
  rw [hsplit_lhs, hibp, hsplit_rhs]; ring

/-- Equivalence between the strong space–time operator pairing and `vpouWeakForm` on `H¹(ρ_t)`. -/
theorem vpou_strong_eq_weakForm {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) {h : ℝ → E → ℝ}
    (hh_C2 : ContDiff ℝ 2 (h t))
    (hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ h s x) t)
      (vpouRevMarginalMeasure p₀ T t))
    (hdt_poly : HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ h s x) t))
    (hh_grad_poly : HasPolynomialGrowth (∇ (h t)))
    (hh_hess_poly : HasPolynomialGrowth (fderiv ℝ (∇ (h t))))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (vpouRevMarginalMeasure p₀ T t))
    (hgmem : MemLp (∇ ψ) 2 (vpouRevMarginalMeasure p₀ T t)) :
    ∫ x, vpouSpaceTimeOp p₀ T h t x * ψ x ∂(vpouRevMarginalMeasure p₀ T t) =
      vpouWeakForm p₀ T t h ψ := by
  have hmem_w : MemLp ψ 2 (weightedLebesgue (vpouRevMarginalDensity p₀ T t)) :=
    vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hmem
  have hgmem_w : MemLp (∇ ψ) 2 (weightedLebesgue (vpouRevMarginalDensity p₀ T t)) :=
    vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hgmem
  set ψ_H1 := WeightedH1.ofContDiffMemLp (vpouRevMarginalDensity p₀ T t) ψ hψ hmem_w hgmem_w
  rw [← vpouWeakFormH1_ofContDiffMemLp p₀ T t h ψ hψ hmem_w hgmem_w,
    ← vpou_strong_eq_weakFormH1 ht hsupp hh_C2 hdt_meas hdt_poly
      hh_grad_poly hh_hess_poly ψ_H1, vpouRevMarginalMeasure_eq_weightedLebesgue]
  have hval :=
    WeightedH1.value_ofContDiffMemLp_ae (vpouRevMarginalDensity p₀ T t) ψ hψ hmem_w hgmem_w
  refine integral_congr_ae ?_; filter_upwards [hval] with x hx; rw [hx]

end IntegrationByParts

/-! ### Weak harmonicity of Doob's $h$-function -/

section DoobHWeakHarmonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma nonneg_of_ae_norm_le_local {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R : ℝ} (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) : 0 ≤ R := by
  obtain ⟨x₀, hx₀⟩ := hsupp.exists; exact (norm_nonneg x₀).trans hx₀

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma continuous_vpouTransitionDensity_prod {τ : ℝ} :
    Continuous (fun p : E × E ↦ vpouTransitionDensity τ p.1 p.2) := by
  rw [show (fun p : E × E ↦ vpouTransitionDensity τ p.1 p.2) =
      (TauCeti.heatKernel (vpouVar τ / 2)) ∘ (fun p : E × E ↦ p.2 - vpouMeanCoeff τ • p.1)
    from funext fun p ↦ vpouTransitionDensity_apply τ p.1 p.2]
  exact (TauCeti.contDiff_heatKernel (k := ⊤) (vpouVar τ / 2)).continuous.comp
    (continuous_snd.sub (continuous_const.smul continuous_fst))

private lemma integrable_mul_vpouTransitionDensity_smul {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    Integrable (fun x₀ : E ↦ (w x₀ * vpouTransitionDensity τ x₀ x) • x₀) p₀ := by
  have hR := nonneg_of_ae_norm_le_local hsupp
  have hc : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) :=
    continuous_vpouTransitionDensity_prod.comp (continuous_id.prodMk continuous_const)
  have h1 : 0 ≤ B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    mul_nonneg hB (Real.rpow_nonneg (mul_nonneg (by positivity) (vpouVar_nonneg hτ.le)) _)
  refine Integrable.of_bound
    ((hw_meas.mul hc.aestronglyMeasurable).smul continuous_id.aestronglyMeasurable)
    (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * R) ?_
  filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
  exact mul_le_mul (mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ x)
    (vpouTransitionDensity_nonneg hτ x₀ x) hB) hx₀ (norm_nonneg _) h1

private lemma integrable_mul_vpouTransitionDensity_inner_smul {p₀ : Measure E}
    [IsProbabilityMeasure p₀] {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x u : E) :
    Integrable (fun x₀ : E ↦ (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀) p₀ := by
  have hR := nonneg_of_ae_norm_le_local hsupp
  have hc : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) :=
    continuous_vpouTransitionDensity_prod.comp (continuous_id.prodMk continuous_const)
  have hiu_meas : AEStronglyMeasurable (fun x₀ : E ↦ ⟪x₀, u⟫_ℝ) p₀ :=
    (continuous_id.inner (continuous_const : Continuous fun _ : E ↦ u)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun x₀ : E ↦ (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀) p₀ :=
    ((hw_meas.mul (hc.aestronglyMeasurable.mul hiu_meas)).smul
      continuous_id.aestronglyMeasurable).congr
      (Eventually.of_forall fun x₀ ↦ by simp [mul_assoc])
  have h1 : 0 ≤ B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    mul_nonneg hB (Real.rpow_nonneg (mul_nonneg (by positivity) (vpouVar_nonneg hτ.le)) _)
  refine Integrable.of_bound hmeas
    (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (R * ‖u‖) * R) ?_
  filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
  have hiu := (abs_real_inner_le_norm x₀ u).trans (mul_le_mul_of_nonneg_right hx₀ (norm_nonneg u))
  exact mul_le_mul (mul_le_mul (mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ x)
    (vpouTransitionDensity_nonneg hτ x₀ x) hB) hiu (abs_nonneg _) h1)
    hx₀ (norm_nonneg _) (mul_nonneg h1 (mul_nonneg hR (norm_nonneg u)))

private lemma fderiv_integral_momentVec_apply {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    HasFDerivAt (fun y : E ↦ ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ y) • x₀ ∂p₀)
      (∫ x₀, w x₀ • ((innerSL ℝ ((-(vpouVar τ)⁻¹ * vpouTransitionDensity τ x₀ x) •
        (x - vpouMeanCoeff τ • x₀))).smulRight x₀) ∂p₀) x ∧
    ∀ u : E, fderiv ℝ (fun y : E ↦ ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ y) • x₀ ∂p₀) x u =
      (-(vpouVar τ)⁻¹ * ⟪x, u⟫_ℝ) • (∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀) +
      (vpouMeanCoeff τ / vpouVar τ) •
        ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀ := by
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  have hcont_p := continuous_vpouTransitionDensity_prod (E := E) (τ := τ)
  let D_clm : E × E → E →L[ℝ] E := fun p ↦
    (innerSL ℝ ((-(vpouVar τ)⁻¹ * vpouTransitionDensity τ p.1 p.2) •
      (p.2 - vpouMeanCoeff τ • p.1))).smulRight p.1
  have hcont_D : Continuous D_clm :=
    (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
      (((innerSL ℝ).continuous.comp ((continuous_const.mul hcont_p).smul
        (continuous_snd.sub (continuous_const.smul continuous_fst)))).prodMk continuous_fst)
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
      hcont_D.continuousOn
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ y) • x₀) p₀ :=
    Eventually.of_forall fun y ↦
      (hw_meas.mul (hcont_p.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).smul
        continuous_id.aestronglyMeasurable
  have hF_int := integrable_mul_vpouTransitionDensity_smul hτ hB hsupp hw_meas hw_bdd x
  have hF'_meas : AEStronglyMeasurable (fun x₀ ↦ w x₀ • D_clm (x₀, x)) p₀ :=
    hw_meas.smul (hcont_D.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x₀ ∂p₀, ∀ y ∈ Metric.ball x 1, ‖w x₀ • D_clm (x₀, y)‖ ≤ B * max M 0 := by
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx y hy
    rw [norm_smul, Real.norm_eq_abs]
    have hmem : (x₀, y) ∈ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall x 1 :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀,
        Metric.ball_subset_closedBall hy⟩
    exact mul_le_mul hwx ((hM (x₀, y) hmem).trans (le_max_left M 0)) (norm_nonneg _) hB
  have h_diff : ∀ᵐ x₀ ∂p₀, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun z ↦ (w x₀ * vpouTransitionDensity τ x₀ z) • x₀)
        (w x₀ • D_clm (x₀, y)) y := by
    refine Eventually.of_forall fun x₀ y _ ↦ ?_
    rw [show (fun z ↦ (w x₀ * vpouTransitionDensity τ x₀ z) • x₀) =
      fun z ↦ w x₀ • (vpouTransitionDensity τ x₀ z • x₀) from funext fun _ ↦ mul_smul _ _ _]
    refine (((hasFDerivAt_vpouTransitionDensity_space hτ x₀ y).smul_const x₀).const_smul
      (w x₀)).congr_fderiv ?_
    ext u; simp only [D_clm, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff
  refine ⟨hfd, fun u ↦ ?_⟩
  have hint_d : Integrable (fun x₀ ↦ w x₀ • D_clm (x₀, x)) p₀ := by
    refine Integrable.of_bound hF'_meas (B * max M 0) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [norm_smul, Real.norm_eq_abs]
    have hmem : (x₀, x) ∈ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall x 1 :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀,
        Metric.mem_closedBall_self zero_le_one⟩
    exact mul_le_mul hwx ((hM (x₀, x) hmem).trans (le_max_left M 0)) (norm_nonneg _) hB
  have hint_wpxx := integrable_mul_vpouTransitionDensity_inner_smul hτ hB hsupp hw_meas hw_bdd x u
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hint_d]
  have hpt : (fun x₀ ↦ (w x₀ • D_clm (x₀, x)) u) = fun x₀ ↦
      (-(vpouVar τ)⁻¹ * ⟪x, u⟫_ℝ) • ((w x₀ * vpouTransitionDensity τ x₀ x) • x₀) +
      (vpouMeanCoeff τ / vpouVar τ) •
        ((w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀) := funext fun x₀ ↦ by
    simp only [D_clm, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_left, real_inner_smul_left]; module
  rw [hpt, integral_add
    (f := fun x₀ ↦ (-(vpouVar τ)⁻¹ * ⟪x, u⟫_ℝ) • ((w x₀ * vpouTransitionDensity τ x₀ x) • x₀))
    (g := fun x₀ ↦ (vpouMeanCoeff τ / vpouVar τ) •
      ((w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀))
    (hF_int.smul _) (hint_wpxx.smul _), integral_smul, integral_smul]

private lemma gradient_vpouWeightedDensity_eq {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B τ : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (hw_meas : AEStronglyMeasurable w p₀)
    (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (y : E) :
    ∇ (vpouWeightedDensity p₀ w τ) y = -(vpouVar τ)⁻¹ • (vpouWeightedDensity p₀ w τ y • y -
      vpouMeanCoeff τ • ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ y) • x₀ ∂p₀) := by
  have hc : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ y) :=
    continuous_vpouTransitionDensity_prod.comp (continuous_id.prodMk continuous_const)
  have hint_wp : Integrable (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ y) p₀ := by
    refine Integrable.of_bound (hw_meas.mul hc.aestronglyMeasurable)
      (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
    filter_upwards [hw_bdd] with x₀ hwx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ y)]
    exact mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ y)
      (vpouTransitionDensity_nonneg hτ x₀ y) hB
  have hint_wpx := integrable_mul_vpouTransitionDensity_smul hτ hB hsupp hw_meas hw_bdd y
  rw [gradient_vpouWeightedDensity hτ hsupp hw_meas hw_bdd y]
  have hpt : (fun x₀ ↦ w x₀ • ∇ (fun z : E ↦ vpouTransitionDensity τ x₀ z) y) =
      fun x₀ ↦ -(vpouVar τ)⁻¹ • ((w x₀ * vpouTransitionDensity τ x₀ y) • y -
        vpouMeanCoeff τ • ((w x₀ * vpouTransitionDensity τ x₀ y) • x₀)) := by
    ext x₀; rw [gradient_vpouTransitionDensity hτ x₀ y]; simp only [smul_sub, smul_smul]
    congr 2 <;> ring
  rw [hpt, integral_smul, integral_sub
    (f := fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ y) • y)
    (g := fun x₀ ↦ vpouMeanCoeff τ • ((w x₀ * vpouTransitionDensity τ x₀ y) • x₀))
    (hint_wp.smul_const y) (hint_wpx.smul _),
    integral_smul_const, integral_smul, ← vpouWeightedDensity_apply]

private lemma gradient_vpouRevMarginalDensity_eq {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (y : E) :
    ∇ (vpouRevMarginalDensity p₀ T t) y = -(vpouVar (T - t))⁻¹ •
      (vpouRevMarginalDensity p₀ T t y • y -
        vpouMeanCoeff (T - t) • ∫ x₀, vpouTransitionDensity (T - t) x₀ y • x₀ ∂p₀) := by
  have hscore := gradient_vpouRevMarginalDensity_eq_smul_vpouScore (p₀ := p₀) ht y
  rw [vpouScore_eq_tweedie ht hsupp y,
    smul_comm (vpouRevMarginalDensity p₀ T t y) (-(vpouVar (T - t))⁻¹), smul_sub,
    smul_comm (vpouRevMarginalDensity p₀ T t y) (vpouMeanCoeff (T - t)), smul_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ (vpouRevMarginalDensity_pos ht y).ne', mul_one] at hscore
  exact hscore

/-- Uniform operator-norm bound `‖D(∇ h^*(t, ·))(x)‖ ≤ 6 B R^2 / v(T - t)^2` for Doob's
$h$-function when `t < T`. -/
theorem norm_fderiv_gradient_vpouDoobH_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    ‖fderiv ℝ (∇ (vpouDoobH p₀ w T t)) x‖ ≤ 6 * B * R ^ 2 / vpouVar (T - t) ^ 2 := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  set v : ℝ := vpouVar τ
  have hv : 0 < v := vpouVar_pos hτ
  set m : ℝ := vpouMeanCoeff τ
  have hm0 : 0 ≤ m := vpouMeanCoeff_nonneg τ
  have hm1 : m ≤ 1 := vpouMeanCoeff_le_one hτ.le
  have hR := nonneg_of_ae_norm_le_local hsupp
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  set D := vpouRevMarginalDensity p₀ T t
  set N := vpouWeightedDensity p₀ w τ
  set h_t := vpouDoobH p₀ w T t
  have hD_pos : 0 < D x := vpouRevMarginalDensity_pos ht x
  have hN_eq : N = fun y : E ↦ h_t y * D y := funext fun y ↦ by
    dsimp only [h_t, N, D]
    rw [vpouDoobH_of_lt p₀ w ht y, div_mul_cancel₀ _ (vpouRevMarginalDensity_pos ht y).ne']
  have hh_C2 := contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd
  have hD_C2 := contDiff_two_vpouRevMarginalDensity_space ht hsupp
  have hcont_p : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) :=
    continuous_vpouTransitionDensity_prod.comp (continuous_id.prodMk continuous_const)
  have hint_p : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ :=
    Integrable.of_bound hcont_p.aestronglyMeasurable
      ((2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      (Eventually.of_forall fun x₀ ↦ by
        rw [Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
        exact vpouTransitionDensity_le hτ x₀ x)
  have hint_px : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x • x₀) p₀ := by
    simpa using integrable_mul_vpouTransitionDensity_smul (w := fun _ ↦ (1 : ℝ))
      hτ zero_le_one hsupp aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) x
  let S₁_fn : (E → ℝ) → E → E := fun w' y ↦ ∫ x₀, (w' x₀ * vpouTransitionDensity τ x₀ y) • x₀ ∂p₀
  have hgrad_prod : ∀ y : E, D y • ∇ h_t y =
    (m / v) • (S₁_fn w y - h_t y • S₁_fn (fun _ ↦ 1) y) := fun y ↦ by
    have hgrad_N : ∇ N y = h_t y • ∇ D y + D y • ∇ h_t y := by
      have hmul : fderiv ℝ (fun z ↦ h_t z * D z) y =
          h_t y • fderiv ℝ D y + D y • fderiv ℝ h_t y :=
        ((hh_C2.differentiable (by norm_num) y).hasFDerivAt.mul
          (hD_C2.differentiable (by norm_num) y).hasFDerivAt).fderiv
      exact (InnerProductSpace.toDual ℝ E).injective <| by
        rw [toDual_gradient, hN_eq, hmul, map_add, map_smul, map_smul, toDual_gradient,
          toDual_gradient]
    have hD_grad : ∇ D y = -(v⁻¹) • (D y • y - m • S₁_fn (fun _ ↦ 1) y) := by
      simpa [S₁_fn, D, τ, v, m] using gradient_vpouRevMarginalDensity_eq ht hsupp y
    have hN_grad := gradient_vpouWeightedDensity_eq hτ hB hsupp hw_meas hw_bdd y
    have hN_y : vpouWeightedDensity p₀ w τ y = h_t y * D y := congrFun hN_eq y
    rw [eq_sub_of_add_eq' hgrad_N.symm, hN_grad, hD_grad, hN_y]; module
  obtain ⟨hS1w_deriv, hfd_S1w⟩ := fderiv_integral_momentVec_apply hτ hsupp hw_meas hw_bdd x
  obtain ⟨hS11_deriv, hfd_S11⟩ := fderiv_integral_momentVec_apply (w := fun _ ↦ (1 : ℝ)) (B := 1)
    hτ hsupp aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) x
  have h_lhs_deriv := (hD_C2.differentiable (by norm_num) x).hasFDerivAt.smul
    ((contDiff_one_gradient_of_contDiff_two hh_C2).differentiable one_ne_zero x).hasFDerivAt
  have h_rhs_deriv :=
    (hS1w_deriv.sub ((hh_C2.differentiable (by norm_num) x).hasFDerivAt.smul hS11_deriv)).const_smul
      (m / v)
  rw [show (D • ∇ h_t) = fun y ↦ (m / v) • (S₁_fn w y - h_t y • S₁_fn (fun _ ↦ 1) y)
    from funext hgrad_prod] at h_lhs_deriv
  have hfderiv_eq := h_lhs_deriv.unique h_rhs_deriv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hint_pxx := integrable_mul_vpouTransitionDensity_inner_smul (w := fun _ ↦ (1 : ℝ))
    hτ zero_le_one hsupp aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) x u
  have hint_wpxx := integrable_mul_vpouTransitionDensity_inner_smul hτ hB hsupp hw_meas hw_bdd x u
  set S₁ : E := S₁_fn (fun _ ↦ 1) x
  have hS1_def : S₁ = ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀ := by simp [S₁, S₁_fn]
  have hfd_D : fderiv ℝ D x u = -(v⁻¹) * (D x * ⟪x, u⟫_ℝ - m * ⟪S₁, u⟫_ℝ) := by
    rw [← inner_gradient_left, gradient_vpouRevMarginalDensity_eq ht hsupp x, ← hS1_def,
      real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have h_eq_u := DFunLike.congr_fun hfderiv_eq u
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply] at h_eq_u
  have hS2_sub : ∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀ =
      (∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀) -
        h_t x • ∫ x₀, (vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀ := by
    have hint_pxx' : Integrable (fun x₀ ↦ (vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀) p₀ := by
      simpa only [one_mul] using hint_pxx
    rw [← integral_smul, ← integral_sub
      (f := fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀)
      (g := fun x₀ ↦ h_t x • ((vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀))
      hint_wpxx (hint_pxx'.smul (h_t x))]
    refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only; rw [sub_mul, sub_mul, sub_smul, smul_smul]; congr 1; congr 1; ring
  have h_cancel_x : (m / v) • ((-(v⁻¹) * ⟪x, u⟫_ℝ) • (S₁_fn w x - h_t x • S₁)) =
      (-(v⁻¹) * ⟪x, u⟫_ℝ) • (D x • ∇ h_t x) := by
    have hgp := hgrad_prod x; dsimp only [S₁] at hgp ⊢
    rw [smul_comm (m / v) (-(v⁻¹) * ⟪x, u⟫_ℝ), hgp]
  have hvec_id : D x • fderiv ℝ (∇ h_t) x u =
      (m ^ 2 / v ^ 2) • ∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀ -
        (m / v) • (⟪∇ h_t x, u⟫_ℝ • S₁ + ⟪S₁, u⟫_ℝ • ∇ h_t x) := by
    have h1 : D x • fderiv ℝ (∇ h_t) x u = (m / v) • (fderiv ℝ (S₁_fn w) x u -
        (h_t x • fderiv ℝ (S₁_fn (fun _ ↦ 1)) x u + (fderiv ℝ h_t x u) • S₁)) -
        (fderiv ℝ D x u) • ∇ h_t x := by
      rw [← hS1w_deriv.fderiv, ← hS11_deriv.fderiv] at h_eq_u
      dsimp only [D, h_t, S₁_fn] at h_eq_u ⊢; rw [← h_eq_u]; module
    rw [h1]; dsimp only [S₁_fn]
    rw [hfd_S1w u, hfd_S11 u]; simp_rw [one_mul]; rw [← hS1_def, hfd_D, ← inner_gradient_left]
    have hsplit : (m / v) • ((-(v⁻¹) * ⟪x, u⟫_ℝ) • S₁_fn w x +
        (m / v) • ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀ -
        (h_t x • ((-(v⁻¹) * ⟪x, u⟫_ℝ) • S₁ +
          (m / v) • ∫ x₀, (vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀) +
          ⟪∇ h_t x, u⟫_ℝ • S₁)) =
        (m / v) • ((-(v⁻¹) * ⟪x, u⟫_ℝ) • (S₁_fn w x - h_t x • S₁)) +
        (m ^ 2 / v ^ 2) • ((∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀) -
          h_t x • ∫ x₀, (vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀) -
        (m / v) • (⟪∇ h_t x, u⟫_ℝ • S₁) := by module
    dsimp only [S₁_fn] at hsplit; rw [hsplit, h_cancel_x, ← hS2_sub]; module
  have hh_bd := abs_vpouDoobH_le ht hw_meas hw_bdd x
  have hS1_bd : ‖S₁‖ ≤ R * D x := by
    rw [hS1_def]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_px.norm (hint_p.const_mul R)
      (by filter_upwards [hsupp] with x₀ hx₀
          rw [norm_smul, Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x), mul_comm]
          exact mul_le_mul_of_nonneg_right hx₀ (vpouTransitionDensity_nonneg hτ x₀ x))).trans_eq ?_)
    rw [integral_const_mul, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  have hS2_bd : ‖∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀‖ ≤
      2 * B * R ^ 2 * ‖u‖ * D x := by
    have hint_diff : Integrable (fun x₀ ↦
        ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀) p₀ :=
      (hint_wpxx.sub (hint_pxx.smul (h_t x))).congr (Eventually.of_forall fun x₀ ↦ by
        dsimp only [Pi.sub_apply, Pi.smul_apply]
        rw [sub_mul, sub_mul, sub_smul, smul_smul]; congr 1; congr 1; ring)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_diff.norm (hint_p.const_mul (2 * B * R ^ 2 * ‖u‖))
      (by filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
          have htd := vpouTransitionDensity_nonneg hτ x₀ x
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg htd]
          have hsub_bd : |w x₀ - h_t x| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
          have hiu := (abs_real_inner_le_norm x₀ u).trans
            (mul_le_mul_of_nonneg_right hx₀ (norm_nonneg u))
          exact (mul_le_mul (mul_le_mul (mul_le_mul hsub_bd le_rfl htd (by positivity))
            hiu (abs_nonneg _) (by positivity)) hx₀ (norm_nonneg _) (by positivity)).trans_eq
            (by ring))).trans_eq ?_)
    rw [integral_const_mul, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  have hgrad_bd := norm_gradient_vpouDoobH_le ht hsupp hw_meas hw_bdd x
  have hm2 : m ^ 2 ≤ 1 := by nlinarith
  have hterm1 : ‖(m ^ 2 / v ^ 2) •
      ∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x * ⟪x₀, u⟫_ℝ) • x₀ ∂p₀‖ ≤
      (2 * B * R ^ 2 / v ^ 2) * ‖u‖ * D x := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (div_le_div_of_nonneg_right hm2 (sq_nonneg v)) hS2_bd
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : ‖(m / v) • (⟪∇ h_t x, u⟫_ℝ • S₁ + ⟪S₁, u⟫_ℝ • ∇ h_t x)‖ ≤
      (4 * B * R ^ 2 / v ^ 2) * ‖u‖ * D x := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum_bd : ‖⟪∇ h_t x, u⟫_ℝ • S₁ + ⟪S₁, u⟫_ℝ • ∇ h_t x‖ ≤ 2 * (‖∇ h_t x‖ * ‖S₁‖ * ‖u‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (∇ h_t x) u) (norm_nonneg S₁)
      have h2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm S₁ u) (norm_nonneg (∇ h_t x))
      linarith
    exact (mul_le_mul (div_le_div_of_nonneg_right hm1 hv.le)
      (hsum_bd.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul hgrad_bd hS1_bd (norm_nonneg _) (by positivity))
          (norm_nonneg u)) zero_le_two)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hD_hess_bd : ‖fderiv ℝ (∇ h_t) x u‖ * D x ≤ (6 * B * R ^ 2 / v ^ 2) * ‖u‖ * D x := by
    conv_lhs => rw [mul_comm, ← Real.norm_of_nonneg hD_pos.le, ← norm_smul, hvec_id]
    exact ((norm_sub_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
  exact le_of_mul_le_mul_right hD_hess_bd hD_pos

/-- Polynomial growth (indeed uniform boundedness) of `fderiv ℝ (∇ (vpouDoobH p₀ w T t))`. -/
theorem hasPolynomialGrowth_fderiv_gradient_vpouDoobH {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    HasPolynomialGrowth (fderiv ℝ (∇ (vpouDoobH p₀ w T t))) := by
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  exact hasPolynomialGrowth_of_bound (by positivity)
    (norm_fderiv_gradient_vpouDoobH_le ht hsupp hw_meas hw_bdd)

/-- Polynomial growth (indeed uniform boundedness) of `∇ (vpouDoobH p₀ w T t)`. -/
theorem hasPolynomialGrowth_gradient_vpouDoobH {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    HasPolynomialGrowth (∇ (vpouDoobH p₀ w T t)) := by
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  have hR := nonneg_of_ae_norm_le_local hsupp
  have hv := (vpouVar_pos (sub_pos.mpr ht)).le
  exact hasPolynomialGrowth_of_bound (by positivity)
    (norm_gradient_vpouDoobH_le ht hsupp hw_meas hw_bdd)

/-- `AEStronglyMeasurable` property of `x ↦ ∂_t h^*(t, x)` under `ρ_t`. -/
theorem aestronglyMeasurable_deriv_vpouDoobH {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ vpouDoobH p₀ w T s x) t)
      (vpouRevMarginalMeasure p₀ T t) := by
  have hh_C2 := contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd
  have hcont : Continuous (fun x ↦ deriv (fun s ↦ vpouDoobH p₀ w T s x) t) := by
    rw [show (fun x ↦ deriv (fun s ↦ vpouDoobH p₀ w T s x) t) =
        fun x ↦ -⟪vpouRevDrift p₀ T t x, ∇ (vpouDoobH p₀ w T t) x⟫_ℝ - Δ (vpouDoobH p₀ w T t) x
      from funext fun x ↦ (hasDerivAt_vpouDoobH_time ht hsupp hw_meas hw_bdd x).deriv]
    exact ((continuous_vpouRevDrift ht hsupp).inner
      (contDiff_one_gradient_of_contDiff_two hh_C2).continuous).neg.sub
      (_root_.ContDiff.continuous_laplacian hh_C2)
  exact hcont.aestronglyMeasurable

/-- Polynomial growth (at most linear) of `x ↦ ∂_t h^*(t, x)`. -/
theorem hasPolynomialGrowth_deriv_vpouDoobH {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ vpouDoobH p₀ w T s x) t) := by
  set v := vpouVar (T - t)
  have hv : 0 < v := vpouVar_pos (sub_pos.mpr ht)
  have hR := nonneg_of_ae_norm_le_local hsupp
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  set A₁ := (1 + 2 * v⁻¹) * (2 * B * R / v)
  set A₀ := 2 * v⁻¹ * R * (2 * B * R / v) + 6 * B * R ^ 2 / v ^ 2
  refine ⟨max A₁ A₀, 1, by positivity, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, pow_one]
  refine (abs_deriv_vpouDoobH_time_le ht hsupp hw_meas hw_bdd x).trans ?_
  rw [show (‖x‖ + 2 * v⁻¹ * (‖x‖ + R)) * (2 * B * R / v) + 6 * B * R ^ 2 / v ^ 2 =
    A₁ * ‖x‖ + A₀ by dsimp only [A₁, A₀]; ring]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left A₁ A₀) (norm_nonneg x)
  have h2 := le_max_right A₁ A₀
  linarith

/-- Doob's $h$-function satisfies the weak backward VP-OU equation `B_t(h^*, ψ) = 0`. -/
theorem vpouWeakFormH1_vpouDoobH_eq_zero {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    vpouWeakFormH1 p₀ T t (vpouDoobH p₀ w T) ψ = 0 := by
  rw [← vpou_strong_eq_weakFormH1 ht hsupp
    (contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd)
    (aestronglyMeasurable_deriv_vpouDoobH ht hsupp hw_meas hw_bdd)
    (hasPolynomialGrowth_deriv_vpouDoobH ht hsupp hw_meas hw_bdd)
    (hasPolynomialGrowth_gradient_vpouDoobH ht hsupp hw_meas hw_bdd)
    (hasPolynomialGrowth_fderiv_gradient_vpouDoobH ht hsupp hw_meas hw_bdd) ψ]
  simp_rw [vpouSpaceTimeOp_vpouDoobH_eq_zero ht hsupp hw_meas hw_bdd, zero_mul, integral_zero]

/-- Doob's $h$-function satisfies `vpouWeakForm p₀ T t (vpouDoobH p₀ w T) ψ = 0` on `H¹(ρ_t)`. -/
theorem vpouWeakForm_vpouDoobH_eq_zero {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (vpouRevMarginalMeasure p₀ T t))
    (hgmem : MemLp (∇ ψ) 2 (vpouRevMarginalMeasure p₀ T t)) :
    vpouWeakForm p₀ T t (vpouDoobH p₀ w T) ψ = 0 := by
  rw [← vpouWeakFormH1_ofContDiffMemLp p₀ T t (vpouDoobH p₀ w T) ψ hψ
    (vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hmem)
    (vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hgmem)]
  exact vpouWeakFormH1_vpouDoobH_eq_zero ht hsupp hw_meas hw_bdd _

/-- The weighted `H⁻¹(ρ_t)` dual norm of `vpouWeakFormH1 p₀ T t (vpouDoobH p₀ w T)` vanishes. -/
theorem weightedH1DualNorm_vpouWeakFormH1_vpouDoobH {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    WeightedSobolev.weightedH1DualNorm (vpouRevMarginalDensity p₀ T t)
      (vpouWeakFormH1 p₀ T t (vpouDoobH p₀ w T)) = 0 := by
  rw [show vpouWeakFormH1 p₀ T t (vpouDoobH p₀ w T) = 0
      from funext (vpouWeakFormH1_vpouDoobH_eq_zero ht hsupp hw_meas hw_bdd),
    WeightedSobolev.weightedH1DualNorm_zero]

end DoobHWeakHarmonicity


end ProbabilityTheory
