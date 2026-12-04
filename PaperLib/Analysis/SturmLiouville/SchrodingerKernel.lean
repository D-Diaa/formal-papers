module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Helmholtz Green's Kernel and Sharp Schrödinger Energy Lower Bounds

Exact $L^t(\mathbb{R})$ calculus of the 1D free Helmholtz / Yukawa Green's kernel
$K_\kappa(x) = (2\kappa)^{-1} e^{-\kappa |x|}$, the Birman–Schwinger Young–Hölder bilinear
convolution inequality for $K_\kappa$, regularity and integration-by-parts theory of the Helmholtz
integral solution $u = K_\kappa * h$ on $\mathbb{R}$, and sharp Thirring–Davies lower bounds for
1D Schrödinger quadratic forms $\int_{\mathbb{R}} (|f'|^2 + q |f|^2)$ with $q \in L^s(\mathbb{R})$.

## Main declarations

- `MeasureTheory.helmholtzKernel1D`, `MeasureTheory.integral_exp_neg_mul_abs`,
  `MeasureTheory.lintegral_exp_neg_mul_abs`, `MeasureTheory.eLpNorm_exp_neg_mul_abs`,
  `MeasureTheory.eLpNorm_exp_neg_mul_abs_top`, `MeasureTheory.memLp_exp_neg_mul_abs`,
  `MeasureTheory.eLpNorm_helmholtzKernel1D`, `MeasureTheory.eLpNorm_helmholtzKernel1D_top`,
  `MeasureTheory.memLp_helmholtzKernel1D`.
- `MeasureTheory.lintegral_mul_lconvolution_helmholtzKernel1D_le`.
- `MeasureTheory.helmholtzSolve1D`, `MeasureTheory.helmholtzSolveDeriv1D`,
  `MeasureTheory.hasDerivAt_helmholtzSolve1D`,
  `MeasureTheory.locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D`,
  `MeasureTheory.ae_hasDerivAt_helmholtzSolveDeriv1D`, `MeasureTheory.memLp_helmholtzSolve1D`,
  `MeasureTheory.memLp_helmholtzSolveDeriv1D`, `MeasureTheory.integral_norm_sq_helmholtzSolve1D`,
  `MeasureTheory.integral_conj_mul_eq_helmholtzForm`,
  `MeasureTheory.eq_helmholtzSolve1D_of_second_deriv`, `MeasureTheory.helmholtzSolve1D_young_bound`.
- `MeasureTheory.lintegral_mul_norm_sq_le_energy`,
  `MeasureTheory.integrable_abs_mul_norm_sq_of_memLp`,
  `MeasureTheory.integral_abs_mul_norm_sq_le_energy`.
- `MeasureTheory.schrodinger_energy_lower_bound_of_one_lt`,
  `MeasureTheory.schrodinger_energy_lower_bound_one`,
  `MeasureTheory.schrodinger_energy_lower_bound_top`.
-/

public section

noncomputable section

open Set Filter Topology Real
open scoped ENNReal NNReal Convolution

namespace MeasureTheory

/-! ### 1. The 1D Helmholtz / Yukawa Green's kernel -/

section HelmholtzKernel

/-- The one-dimensional free Helmholtz / Yukawa Green's kernel
$K_\kappa(x) = (2\kappa)^{-1} e^{-\kappa |x|}$. -/
def helmholtzKernel1D (κ x : ℝ) : ℝ := (2 * κ)⁻¹ * Real.exp (-κ * |x|)

/-- Definitional unfolding of `helmholtzKernel1D`. -/
theorem helmholtzKernel1D_def (κ x : ℝ) :
    helmholtzKernel1D κ x = (2 * κ)⁻¹ * Real.exp (-κ * |x|) := by rfl

/-- Nonnegativity of `helmholtzKernel1D κ x` for `0 ≤ κ`. -/
theorem helmholtzKernel1D_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) : 0 ≤ helmholtzKernel1D κ x :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.exp_pos _).le

/-- Strict positivity of `helmholtzKernel1D κ x` for `0 < κ`. -/
theorem helmholtzKernel1D_pos {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : 0 < helmholtzKernel1D κ x :=
  mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)

/-- Evenness of `helmholtzKernel1D κ`. -/
@[simp] theorem helmholtzKernel1D_neg (κ x : ℝ) :
    helmholtzKernel1D κ (-x) = helmholtzKernel1D κ x := by simp [helmholtzKernel1D_def]

/-- Continuity of `helmholtzKernel1D κ`. -/
theorem continuous_helmholtzKernel1D (κ : ℝ) : Continuous (helmholtzKernel1D κ) := by
  unfold helmholtzKernel1D; fun_prop

/-- Strong a.e. measurability of `helmholtzKernel1D κ`. -/
theorem aestronglyMeasurable_helmholtzKernel1D (κ : ℝ) :
    AEStronglyMeasurable (helmholtzKernel1D κ) volume :=
  (continuous_helmholtzKernel1D κ).aestronglyMeasurable

/-- Exact Lebesgue integral of $x \mapsto e^{-\kappa |x|}$ on $\mathbb{R}$ for $\kappa > 0$. -/
theorem integral_exp_neg_mul_abs {κ : ℝ} (hκ : 0 < κ) : ∫ x : ℝ, Real.exp (-κ * |x|) = 2 / κ := by
  rw [integral_comp_abs (f := fun t : ℝ ↦ Real.exp (-κ * t)),
    integral_exp_mul_Ioi (a := -κ) (by linarith) 0]; simp only [mul_zero, Real.exp_zero]; field_simp

/-- Exact lower Lebesgue integral of $x \mapsto \mathrm{ofReal}(e^{-\kappa |x|})$ on $\mathbb{R}$
for $\kappa > 0$. -/
theorem lintegral_exp_neg_mul_abs {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-κ * |x|)) = ENNReal.ofReal (2 / κ) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-κ * |x|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_Iic hκ 0).congr_fun (fun x hx ↦ by
        dsimp only; rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (a := -κ) (by linarith) 0).congr_fun (fun x hx ↦ by
        dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_mul_abs hκ]

/-- Exact finite-exponent $L^t(\mathbb{R})$ seminorm of $x \mapsto e^{-\kappa |x|}$ for
$\kappa > 0$ and $1 \le t < \infty$. -/
theorem eLpNorm_exp_neg_mul_abs {κ : ℝ} (hκ : 0 < κ) {t : ℝ≥0∞} (ht1 : 1 ≤ t) (ht_top : t ≠ ⊤) :
    eLpNorm (fun x : ℝ ↦ Real.exp (-κ * |x|)) t volume =
      ENNReal.ofReal ((2 / (t.toReal * κ)) ^ (1 / t.toReal)) := by
  have htr_pos : 0 < t.toReal :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono ht_top ht1)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le ht1).ne' ht_top
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-κ * |x|)).aestronglyMeasurable,
    show (∫⁻ x : ℝ, ‖Real.exp (-κ * |x|)‖ₑ ^ t.toReal) =
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(t.toReal * κ) * |x|)) from lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
          ← Real.exp_mul]; congr 2; ring,
    lintegral_exp_neg_mul_abs (mul_pos htr_pos hκ),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

/-- Exact $L^\infty(\mathbb{R})$ seminorm of $x \mapsto e^{-\kappa |x|}$ for $\kappa > 0$. -/
theorem eLpNorm_exp_neg_mul_abs_top {κ : ℝ} (hκ : 0 < κ) :
    eLpNorm (fun x : ℝ ↦ Real.exp (-κ * |x|)) ⊤ volume = 1 := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-κ * |x|)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-κ * |x|)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))) ?_
  by_contra! hlt
  have hne : eLpNormEssSup (fun x : ℝ ↦ Real.exp (-κ * |x|)) volume ≠ ⊤ :=
    lt_top_iff_ne_top.mp (hlt.trans ENNReal.one_lt_top)
  set c : ℝ := (eLpNormEssSup (fun x : ℝ ↦ Real.exp (-κ * |x|)) volume).toReal
  have hc_lt : c < 1 := (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mpr hlt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-κ * |x|)).continuousAt (x := (0 : ℝ))
      ).preimage_mem_nhds (Ioi_mem_nhds (by simpa using hc_lt))
  have hzero : volume {x : ℝ | c < Real.exp (-κ * |x|)} = 0 := by
    rw [show {x : ℝ | c < Real.exp (-κ * |x|)} = {x : ℝ | ¬ Real.exp (-κ * |x|) ≤ c} by
      ext x; simp [not_le]]
    exact ae_iff.mp <| (ae_le_eLpNormEssSup (f := fun x : ℝ ↦ Real.exp (-κ * |x|))
      (μ := volume)).mono fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_toReal hne] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  exact ((show 0 < volume (Metric.ball (0 : ℝ) δ) by
    rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)).trans_le
    (measure_mono hδ_sub)).ne' hzero

/-- Membership of $x \mapsto e^{-\kappa |x|}$ in $L^t(\mathbb{R})$ for every $\kappa > 0$ and
$t \in [1, \infty]$. -/
theorem memLp_exp_neg_mul_abs {κ : ℝ} (hκ : 0 < κ) {t : ℝ≥0∞} (ht1 : 1 ≤ t) :
    MemLp (fun x : ℝ ↦ Real.exp (-κ * |x|)) t volume := by
  have _ : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-κ * |x|)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-κ * |x|)).aestronglyMeasurable
  rw [memLp_iff]; rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [eLpNorm_exp_neg_mul_abs_top hκ]; exact ENNReal.one_lt_top
  · rw [eLpNorm_exp_neg_mul_abs hκ ht1 ht_top]; exact ENNReal.ofReal_lt_top

/-- Exact finite-exponent $L^t(\mathbb{R})$ seminorm of `helmholtzKernel1D κ` for $\kappa > 0$ and
$1 \le t < \infty$. -/
theorem eLpNorm_helmholtzKernel1D {κ : ℝ} (hκ : 0 < κ) {t : ℝ≥0∞} (ht1 : 1 ≤ t) (ht_top : t ≠ ⊤) :
    eLpNorm (helmholtzKernel1D κ) t volume =
      ENNReal.ofReal ((2 * κ)⁻¹ * (2 / (t.toReal * κ)) ^ (1 / t.toReal)) := by
  rw [show helmholtzKernel1D κ = (2 * κ)⁻¹ • (fun x : ℝ ↦ Real.exp (-κ * |x|)) from
      funext fun _ ↦ rfl, eLpNorm_const_smul, eLpNorm_exp_neg_mul_abs hκ ht1 ht_top,
    Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- Exact $L^\infty(\mathbb{R})$ seminorm of `helmholtzKernel1D κ` for $\kappa > 0$. -/
theorem eLpNorm_helmholtzKernel1D_top {κ : ℝ} (hκ : 0 < κ) :
    eLpNorm (helmholtzKernel1D κ) ⊤ volume = ENNReal.ofReal (2 * κ)⁻¹ := by
  rw [show helmholtzKernel1D κ = (2 * κ)⁻¹ • (fun x : ℝ ↦ Real.exp (-κ * |x|)) from
      funext fun _ ↦ rfl, eLpNorm_const_smul, eLpNorm_exp_neg_mul_abs_top hκ, mul_one,
    Real.eNorm_eq_ofReal (by positivity)]

/-- Membership of `helmholtzKernel1D κ` in $L^t(\mathbb{R})$ for every $\kappa > 0$ and
$t \in [1, \infty]$. -/
theorem memLp_helmholtzKernel1D {κ : ℝ} (hκ : 0 < κ) {t : ℝ≥0∞} (ht1 : 1 ≤ t) :
    MemLp (helmholtzKernel1D κ) t volume := by
  have _ := aestronglyMeasurable_helmholtzKernel1D κ
  rw [memLp_iff]; rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [eLpNorm_helmholtzKernel1D_top hκ]; exact ENNReal.ofReal_lt_top
  · rw [eLpNorm_helmholtzKernel1D hκ ht1 ht_top]; exact ENNReal.ofReal_lt_top

end HelmholtzKernel

/-! ### 2. Birman–Schwinger Young–Hölder bilinear convolution inequality -/

section BirmanSchwingerConvolution

private lemma eLpNorm_ofReal_helmholtzKernel1D {κ : ℝ} (hκ : 0 < κ) (t : ℝ≥0∞) :
    eLpNorm (fun y : ℝ ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) t volume =
      eLpNorm (helmholtzKernel1D κ) t volume := by
  rw [show (fun y : ℝ ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) = fun y ↦ ‖helmholtzKernel1D κ y‖ₑ
      from funext fun y ↦ (Real.eNorm_eq_ofReal (helmholtzKernel1D_nonneg hκ.le y)).symm,
    eLpNorm_eNorm _ (aestronglyMeasurable_helmholtzKernel1D κ)]
private lemma ennreal_rpow_half_mul_self (a b : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) = a * b := by
  rw [show (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) =
      (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * (b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) by ring,
    ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]; norm_num
private lemma lintegral_mul_lconvolution_helmholtzKernel1D_one {κ : ℝ} (hκ : 0 < κ)
    {w ψ : ℝ → ℝ≥0∞} (hw : AEMeasurable w volume) (hψ : AEMeasurable ψ volume) :
    ∫⁻ x, w x ^ (1 / 2 : ℝ) * ψ x *
        ((fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) ⋆ₗ[volume]
          (fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y)) x ≤
      eLpNorm (helmholtzKernel1D κ) ⊤ volume * eLpNorm w 1 volume * ∫⁻ x, ψ x ^ (2 : ℝ) := by
  set K : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)
  set g : ℝ → ℝ≥0∞ := fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y
  rw [eLpNorm_helmholtzKernel1D_top hκ, eLpNorm_one_eq_lintegral_eNorm hw.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hconv_le : ∀ x : ℝ, (K ⋆ₗ[volume] g) x ≤ ENNReal.ofReal (2 * κ)⁻¹ * ∫⁻ y, g y := fun x ↦ by
    rw [lconvolution_def]
    calc ∫⁻ y, K y * g (-y + x) ≤ ∫⁻ y, ENNReal.ofReal (2 * κ)⁻¹ * g (-y + x) :=
          lintegral_mono fun y ↦ by
            gcongr; refine ENNReal.ofReal_le_ofReal ?_; rw [helmholtzKernel1D_def]
            have : Real.exp (-κ * |y|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])
            nlinarith [inv_pos.mpr (by positivity : 0 < 2 * κ)]
      _ = ENNReal.ofReal (2 * κ)⁻¹ * ∫⁻ y, g y := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            show ∫⁻ y, g (-y + x) = ∫⁻ y, g (x - y) from lintegral_congr fun y ↦ by ring_nf,
            lintegral_sub_left_eq_self]
  have hcs : ∫⁻ x, g x ≤ (∫⁻ x, w x) ^ (1 / 2 : ℝ) * (∫⁻ x, ψ x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa only [g, Pi.mul_apply, ← ENNReal.rpow_mul,
      one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (hw.pow_const (1 / 2 : ℝ)) hψ
  calc ∫⁻ x, g x * (K ⋆ₗ[volume] g) x
      ≤ ENNReal.ofReal (2 * κ)⁻¹ * ((∫⁻ x, g x) * ∫⁻ y, g y) :=
        (lintegral_mono fun x ↦ mul_le_mul_right (hconv_le x) _).trans_eq <| by
          rw [show (∫⁻ x, g x * (ENNReal.ofReal (2 * κ)⁻¹ * ∫⁻ y, g y)) =
            (∫⁻ x, g x) * (ENNReal.ofReal (2 * κ)⁻¹ * ∫⁻ y, g y) from
              lintegral_mul_const'' _ ((hw.pow_const (1 / 2 : ℝ)).mul hψ)]; ring
    _ ≤ ENNReal.ofReal (2 * κ)⁻¹ * (∫⁻ x, w x) * ∫⁻ x, ψ x ^ (2 : ℝ) :=
        (mul_le_mul_right (mul_le_mul' hcs hcs) _).trans_eq
          (by rw [ennreal_rpow_half_mul_self, mul_assoc])

private lemma lintegral_mul_lconvolution_helmholtzKernel1D_top {κ : ℝ} (hκ : 0 < κ)
    {w ψ : ℝ → ℝ≥0∞} (hw : AEMeasurable w volume) (hψ : AEMeasurable ψ volume) :
    ∫⁻ x, w x ^ (1 / 2 : ℝ) * ψ x *
        ((fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) ⋆ₗ[volume]
          (fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y)) x ≤
      eLpNorm (helmholtzKernel1D κ) 1 volume * eLpNorm w ⊤ volume * ∫⁻ x, ψ x ^ (2 : ℝ) := by
  set K : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)
  set g : ℝ → ℝ≥0∞ := fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y
  have hK_meas : AEMeasurable K volume :=
    (ENNReal.continuous_ofReal.comp (continuous_helmholtzKernel1D κ)).aemeasurable
  rw [eLpNorm_exponent_top hw.aestronglyMeasurable]
  set W : ℝ≥0∞ := eLpNormEssSup w volume
  have hg_ae : ∀ᵐ y ∂volume, g y ≤ W ^ (1 / 2 : ℝ) * ψ y :=
    (ae_le_eLpNormEssSup (f := w) (μ := volume)).mono fun y hy ↦ by
      dsimp only [g]; gcongr; simpa [W] using hy
  have hconv_ae : ∀ x : ℝ, (K ⋆ₗ[volume] g) x ≤ W ^ (1 / 2 : ℝ) * (K ⋆ₗ[volume] ψ) x := fun x ↦ by
    rw [lconvolution_def, lconvolution_def, ← lintegral_const_mul'' (W ^ (1 / 2 : ℝ))
      (f := fun y ↦ K y * ψ (-y + x)) (hK_meas.mul (by
        rw [show (fun y ↦ ψ (-y + x)) = fun y ↦ ψ (x - y) by ext y; ring_nf]
        exact hψ.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))]
    refine lintegral_mono_ae <| ((Measure.measurePreserving_sub_left volume x
      ).quasiMeasurePreserving.ae hg_ae).mono fun y hy ↦ ?_
    have hy' : g (-y + x) ≤ W ^ (1 / 2 : ℝ) * ψ (-y + x) := by simpa [neg_add_eq_sub] using hy
    exact (mul_le_mul_right hy' _).trans_eq (by ring)
  have hstep : ∫⁻ x, ψ x * (K ⋆ₗ[volume] ψ) x ≤
      eLpNorm (helmholtzKernel1D κ) 1 volume * ∫⁻ x, ψ x ^ (2 : ℝ) := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hψ
      (aemeasurable_lconvolution hK_meas hψ)
    have hyoung : ∫⁻ x, (K ⋆ₗ[volume] ψ) x ^ (2 : ℝ) ≤ (∫⁻ y, K y) ^ 2 * ∫⁻ x, ψ x ^ (2 : ℝ) := by
      simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using
        lintegral_lconvolution_sq_le hK_meas hψ
    have hK1 : ∫⁻ y, K y = eLpNorm (helmholtzKernel1D κ) 1 volume := by
      rw [← eLpNorm_ofReal_helmholtzKernel1D hκ 1,
        eLpNorm_one_eq_lintegral_eNorm hK_meas.aestronglyMeasurable]; simp [K]
    exact (hcs.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hyoung (by positivity)) _)).trans_eq <|
      by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one, hK1]
  calc ∫⁻ x, g x * (K ⋆ₗ[volume] g) x
      ≤ ∫⁻ x, (W ^ (1 / 2 : ℝ) * ψ x) * (W ^ (1 / 2 : ℝ) * (K ⋆ₗ[volume] ψ) x) :=
        lintegral_mono_ae (hg_ae.mono fun x hx ↦ mul_le_mul' hx (hconv_ae x))
    _ = W * ∫⁻ x, ψ x * (K ⋆ₗ[volume] ψ) x := by
        rw [← lintegral_const_mul'' (f := fun x ↦ ψ x * (K ⋆ₗ[volume] ψ) x) _
          (hψ.mul (aemeasurable_lconvolution hK_meas hψ))]
        exact lintegral_congr fun x ↦ by
          rw [show (W ^ (1 / 2 : ℝ) * ψ x) * (W ^ (1 / 2 : ℝ) * (K ⋆ₗ[volume] ψ) x) =
            (W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ)) * (ψ x * (K ⋆ₗ[volume] ψ) x) by ring,
            ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]; norm_num
    _ ≤ eLpNorm (helmholtzKernel1D κ) 1 volume * W * ∫⁻ x, ψ x ^ (2 : ℝ) :=
        (mul_le_mul_right hstep _).trans_eq (by ring)

private lemma lintegral_mul_lconvolution_helmholtzKernel1D_of_one_lt {κ : ℝ} (hκ : 0 < κ)
    {s : ℝ≥0∞} (hs1_lt : 1 < s) (hs_top : s ≠ ⊤) {w ψ : ℝ → ℝ≥0∞}
    (hw : AEMeasurable w volume) (hψ : AEMeasurable ψ volume) :
    ∫⁻ x, w x ^ (1 / 2 : ℝ) * ψ x *
        ((fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) ⋆ₗ[volume]
          (fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y)) x ≤
      eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm w s volume *
        ∫⁻ x, ψ x ^ (2 : ℝ) := by
  set K : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)
  set g : ℝ → ℝ≥0∞ := fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y
  have hK_meas : AEMeasurable K volume :=
    (ENNReal.continuous_ofReal.comp (continuous_helmholtzKernel1D κ)).aemeasurable
  have hg_meas : AEMeasurable g volume := (hw.pow_const (1 / 2 : ℝ)).mul hψ
  have hKg_meas : AEMeasurable (K ⋆ₗ[volume] g) volume := aemeasurable_lconvolution hK_meas hg_meas
  set σ : ℝ := s.toReal
  have hsr_gt : 1 < σ := by
    simpa [σ] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs_top).mpr hs1_lt
  have hsr_pos : 0 < σ := zero_lt_one.trans hsr_gt
  have hs_eq : s = ENNReal.ofReal σ := (ENNReal.ofReal_toReal hs_top).symm
  set t_r : ℝ := σ / (σ - 1); set r_r : ℝ := 2 * σ / (σ + 1); set r'_r : ℝ := 2 * σ / (σ - 1)
  have ht_r_gt1 : 1 < t_r := by dsimp only [t_r]; rw [one_lt_div (by linarith)]; linarith
  have hr_r_gt1 : 1 < r_r := by dsimp only [r_r]; rw [one_lt_div (by linarith)]; linarith
  have hr'_r_gt1 : 1 < r'_r := by dsimp only [r'_r]; rw [one_lt_div (by linarith)]; linarith
  set t : ℝ≥0∞ := ENNReal.ofReal t_r; set r : ℝ≥0∞ := ENNReal.ofReal r_r
  set r' : ℝ≥0∞ := ENNReal.ofReal r'_r
  have ht_eq : (1 - s⁻¹)⁻¹ = t := by
    rw [hs_eq, ← ENNReal.ofReal_inv_of_pos hsr_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by linarith [inv_lt_one_of_one_lt₀ hsr_gt])]
    dsimp only [t, t_r]; congr 1; field_simp
  have h2sr_triple : ENNReal.HolderTriple (2 * s) 2 r := ⟨by
    dsimp only [r]
    rw [show 2 * s = ENNReal.ofReal (2 * σ) by
        rw [hs_eq, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_mul zero_le_two],
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * σ),
      ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < r_r),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [r_r]; field_simp; ring⟩
  have hstep1 : ∫⁻ x, g x * (K ⋆ₗ[volume] g) x ≤
      eLpNorm g r volume * eLpNorm (K ⋆ₗ[volume] g) r' volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [(by linarith : 0 < r_r)])
        ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [(by linarith : 0 < r'_r)])
        ENNReal.ofReal_ne_top hKg_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.toReal_ofReal (by linarith : 0 ≤ r_r),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ r'_r)]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume
      (Real.holderConjugate_iff.mpr ⟨hr_r_gt1, by dsimp only [r_r, r'_r]; field_simp; ring⟩)
      hg_meas hKg_meas
  have hstep2 : eLpNorm (K ⋆ₗ[volume] g) r' volume ≤ eLpNorm K t volume * eLpNorm g r volume :=
    eLpNorm_lconvolution_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ht_r_gt1.le)
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr_r_gt1.le) (by
        dsimp only [t, r, r']
        rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < t_r),
          ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < r_r),
          ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < r'_r), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1; dsimp only [t_r, r_r, r'_r]; field_simp; ring) hK_meas hg_meas
  have hstep3 : eLpNorm g r volume ≤
      eLpNorm w s volume ^ (1 / 2 : ℝ) * (∫⁻ x, ψ x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hhol := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := 2 * s) (q := 2) (r := r) (· * ·) 1
      (fun ha hb ↦ (ha.aemeasurable.mul hb.aemeasurable).aestronglyMeasurable)
      (hw.pow_const (1 / 2 : ℝ)).aestronglyMeasurable hψ.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp)
    rw [one_mul, show eLpNorm (fun y ↦ w y ^ (1 / 2 : ℝ)) (2 * s) volume =
        eLpNorm w s volume ^ (1 / 2 : ℝ) by
      rw [show (fun y ↦ w y ^ (1 / 2 : ℝ)) = fun y ↦ ‖w y‖ₑ ^ (1 / 2 : ℝ) by ext y; simp,
        eLpNorm_eNorm_rpow w hw.aestronglyMeasurable (by positivity)]
      congr 2; rw [mul_assoc, mul_comm s, ← mul_assoc,
        show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 1 by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; norm_num, one_mul],
      show eLpNorm ψ 2 volume = (∫⁻ x, ψ x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hψ.aestronglyMeasurable]; simp] at hhol
    exact hhol
  rw [ht_eq, ← eLpNorm_ofReal_helmholtzKernel1D hκ t]
  calc ∫⁻ x, g x * (K ⋆ₗ[volume] g) x ≤ eLpNorm K t volume * (eLpNorm g r volume *
        eLpNorm g r volume) := (hstep1.trans (mul_le_mul_right hstep2 _)).trans_eq (by ring)
    _ ≤ eLpNorm K t volume * eLpNorm w s volume * ∫⁻ x, ψ x ^ (2 : ℝ) :=
        (mul_le_mul_right (mul_le_mul' hstep3 hstep3) _).trans_eq
          (by rw [ennreal_rpow_half_mul_self, mul_assoc])

/-- The **Birman–Schwinger Young–Hölder bilinear convolution inequality** for the 1D Helmholtz
Green's kernel $K_\kappa$. For every $\kappa > 0$, $s \in [1, \infty]$, and a.e. measurable
$w, \psi \colon \mathbb{R} \to [0, \infty]$, with conjugate exponent $t = (1 - s^{-1})^{-1}$,
$$
  \int_{\mathbb{R}} w(x)^{1/2} \psi(x) \bigl(K_\kappa * (w^{1/2}\psi)\bigr)(x)\,\mathrm{d}x
  \le \|K_\kappa\|_{L^t(\mathbb{R})} \|w\|_{L^s(\mathbb{R})}
    \int_{\mathbb{R}} \psi(x)^2\,\mathrm{d}x.
$$ -/
theorem lintegral_mul_lconvolution_helmholtzKernel1D_le {κ : ℝ} (hκ : 0 < κ) {s : ℝ≥0∞}
    (hs : 1 ≤ s) {w ψ : ℝ → ℝ≥0∞} (hw : AEMeasurable w volume) (hψ : AEMeasurable ψ volume) :
    ∫⁻ x, w x ^ (1 / 2 : ℝ) * ψ x *
        ((fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) ⋆ₗ[volume]
          (fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y)) x ≤
      eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm w s volume *
        ∫⁻ x, ψ x ^ (2 : ℝ) := by
  rcases eq_or_ne s 1 with rfl | hs_ne1
  · simpa using lintegral_mul_lconvolution_helmholtzKernel1D_one hκ hw hψ
  · rcases eq_or_ne s ⊤ with rfl | hs_top
    · simpa using lintegral_mul_lconvolution_helmholtzKernel1D_top hκ hw hψ
    · exact lintegral_mul_lconvolution_helmholtzKernel1D_of_one_lt hκ
        (lt_of_le_of_ne hs hs_ne1.symm) hs_top hw hψ

end BirmanSchwingerConvolution

/-! ### 3. Helmholtz integral solution and integration by parts -/

section HelmholtzSolve

/-- The 1D Helmholtz resolvent integral operator
$(R_{\kappa^2} h)(x) = \int_{\mathbb{R}} K_\kappa(x - y) h(y)\,\mathrm{d}y$. -/
def helmholtzSolve1D (κ : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, ((helmholtzKernel1D κ (x - y) : ℝ) : ℂ) * h y

/-- The explicit first derivative of `helmholtzSolve1D κ h`:
$$
  (R_{\kappa^2} h)'(x) = \frac{1}{2}\Bigl(
    -e^{-\kappa x} \int_{-\infty}^x e^{\kappa y} h(y)\,\mathrm{d}y
    + e^{\kappa x} \int_x^\infty e^{-\kappa y} h(y)\,\mathrm{d}y
  \Bigr).
$$ -/
def helmholtzSolveDeriv1D (κ : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (-(Complex.exp (-((κ * x : ℝ) : ℂ)) *
      (∫ y in Iic x, Complex.exp ((κ * y : ℝ) : ℂ) * h y)) +
    Complex.exp ((κ * x : ℝ) : ℂ) *
      (∫ y in Ioi x, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y))

private lemma re_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private lemma integrable_norm_sq_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
private lemma integrable_conj_mul_of_memLp_two {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x ↦ starRingEnd ℂ (f x) * g x) volume :=
  memLp_one_iff_integrable.mp ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf).mul hg)
private lemma hasDerivAt_cexp_real_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((c * t : ℝ) : ℂ))
      (Complex.exp ((c * x : ℝ) : ℂ) * (c : ℂ)) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0).cexp
private lemma contDiff_cexp_real_mul (c : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp ((c * t : ℝ) : ℂ)) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_cexp_real_mul c x).differentiableAt, by
    rw [show deriv (fun t : ℝ ↦ Complex.exp ((c * t : ℝ) : ℂ)) =
        fun x ↦ Complex.exp ((c * x : ℝ) : ℂ) * (c : ℂ) from
      funext fun x ↦ (hasDerivAt_cexp_real_mul c x).deriv]; fun_prop⟩

/-- **Young's inequality for the 1D Helmholtz resolvent operator**: for $\kappa \in \mathbb{R}$ and
$1 \le t, t' \le \infty$ with $t^{-1} + t'^{-1} = 1 + 2^{-1}$,
$$
  \|R_{\kappa^2} g\|_{L^2(\mathbb{R})}
  \le \|K_\kappa\|_{L^t(\mathbb{R})} \|g\|_{L^{t'}(\mathbb{R})}.
$$ -/
theorem helmholtzSolve1D_young_bound {κ : ℝ} {t t' : ℝ≥0∞}
    (ht : 1 ≤ t) (ht' : 1 ≤ t') (htt' : t⁻¹ + t'⁻¹ = 1 + (2 : ℝ≥0∞)⁻¹)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (helmholtzSolve1D κ g) 2 volume ≤
      eLpNorm (helmholtzKernel1D κ) t volume * eLpNorm g t' volume := by
  rw [show helmholtzSolve1D κ g =
      (helmholtzKernel1D κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g from funext fun x ↦ by
    rw [convolution_def]
    dsimp only [helmholtzSolve1D, ContinuousLinearMap.lsmul_apply, Complex.real_smul]
    simpa only [sub_sub_cancel] using integral_sub_left_eq_self
      (fun y : ℝ ↦ ((helmholtzKernel1D κ y : ℝ) : ℂ) * g (x - y)) volume x]
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  exact (eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ) ht ht' htt'
    (aestronglyMeasurable_helmholtzKernel1D κ) hg).trans <|
    (mul_le_mul_left (mul_le_mul_left hL _) _).trans_eq (by rw [one_mul])

private lemma intervalIntegrable_of_locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
private lemma memLp_two_of_bdd_compact {R : ℝ} {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) : MemLp h 2 volume := by
  obtain ⟨M, hM⟩ := hbdd
  have h_ind : MemLp ((Icc (-R) R).indicator fun _ : ℝ ↦ (max M 0 : ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (max M 0)
      (Or.inr measure_Icc_lt_top.ne)
  refine h_ind.mono' hm (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx]; exact (hM x).trans (le_max_left M 0)
  · rw [hsupp x hx, norm_zero, indicator_of_notMem hx]
private lemma memLp_two_cexp_Iic {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    MemLp (fun y : ℝ ↦ Complex.exp ((κ * y : ℝ) : ℂ)) 2 (volume.restrict (Iic x)) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous _).aestronglyMeasurable]
  exact (integrableOn_exp_mul_Iic (by positivity : 0 < 2 * κ) x).congr_fun (fun y _ ↦ by
    dsimp only; rw [← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; push_cast; ring)
    measurableSet_Iic
private lemma memLp_two_cexp_Ioi {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    MemLp (fun y : ℝ ↦ Complex.exp (-((κ * y : ℝ) : ℂ))) 2 (volume.restrict (Ioi x)) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous _).aestronglyMeasurable]
  exact (integrableOn_exp_mul_Ioi (a := -(2 * κ)) (by linarith) x).congr_fun (fun y _ ↦ by
    dsimp only; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; push_cast; ring)
    measurableSet_Ioi
private lemma helmholtzSolve1D_eq_split {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hh : MemLp h 2 volume) (x : ℝ) :
    helmholtzSolve1D κ h x = ((2 * κ : ℝ) : ℂ)⁻¹ *
      (Complex.exp (-((κ * x : ℝ) : ℂ)) * (∫ y in Iic x, Complex.exp ((κ * y : ℝ) : ℂ) * h y) +
        Complex.exp ((κ * x : ℝ) : ℂ) *
          (∫ y in Ioi x, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y)) := by
  have hint_all : Integrable (fun y : ℝ ↦ ((helmholtzKernel1D κ (x - y) : ℝ) : ℂ) * h y) volume :=
    memLp_one_iff_integrable.mp ((Complex.ofRealCLM.comp_memLp'
      ((memLp_helmholtzKernel1D hκ one_le_two).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x))).mul hh)
  rw [helmholtzSolve1D, ← integral_add_compl (measurableSet_Iic (a := x)) hint_all, compl_Iic,
    mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
    rw [helmholtzKernel1D_def, abs_of_nonneg (sub_nonneg.mpr hy), Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_exp, show Complex.exp (((-κ * (x - y) : ℝ) : ℂ)) =
        Complex.exp (-((κ * x : ℝ) : ℂ)) * Complex.exp ((κ * y : ℝ) : ℂ) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  · rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [helmholtzKernel1D_def, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy)), Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_exp, show Complex.exp (((-κ * -(x - y) : ℝ) : ℂ)) =
        Complex.exp ((κ * x : ℝ) : ℂ) * Complex.exp (-((κ * y : ℝ) : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
private lemma integrableOn_cexp_mul_Iic {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ} (hh : MemLp h 2 volume)
    (x : ℝ) : IntegrableOn (fun y ↦ Complex.exp ((κ * y : ℝ) : ℂ) * h y) (Iic x) volume :=
  memLp_one_iff_integrable.mp ((memLp_two_cexp_Iic hκ x).mul (hh.restrict (Iic x)))
private lemma integrableOn_cexp_mul_Ioi {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ} (hh : MemLp h 2 volume)
    (x : ℝ) : IntegrableOn (fun y ↦ Complex.exp (-((κ * y : ℝ) : ℂ)) * h y) (Ioi x) volume :=
  memLp_one_iff_integrable.mp ((memLp_two_cexp_Ioi hκ x).mul (hh.restrict (Ioi x)))
private lemma ac_Iic_exp_mul {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ} (hh : MemLp h 2 volume) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ y in Iic t, Complex.exp ((κ * y : ℝ) : ℂ) * h y)
      a b := by
  refine ((LipschitzWith.const (∫ y in Iic a, Complex.exp ((κ * y : ℝ) : ℂ) * h y)
    ).lipschitzOnWith.absolutelyContinuousOnInterval.add ((intervalIntegrable_of_locallyIntegrable
      (LocallyIntegrable.continuous_mul (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp ((κ * y : ℝ) : ℂ)) (hh.locallyIntegrable one_le_two)) a b
      ).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t _ ↦ ?_
  dsimp only [Pi.add_apply]; rw [← intervalIntegral.integral_Iic_sub_Iic
    (integrableOn_cexp_mul_Iic hκ hh a) (integrableOn_cexp_mul_Iic hκ hh t)]; ring
private lemma ac_Ioi_exp_mul {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ} (hh : MemLp h 2 volume) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ y in Ioi t, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y)
      a b := by
  refine ((LipschitzWith.const (∫ y in Ioi a, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y)
    ).lipschitzOnWith.absolutelyContinuousOnInterval.sub ((intervalIntegrable_of_locallyIntegrable
      (LocallyIntegrable.continuous_mul (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (-((κ * y : ℝ) : ℂ))) (hh.locallyIntegrable one_le_two)) a b
      ).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t _ ↦ ?_
  dsimp only [Pi.sub_apply]; rw [← intervalIntegral.integral_Ioi_sub_Ioi'
    (integrableOn_cexp_mul_Ioi hκ hh a) (integrableOn_cexp_mul_Ioi hκ hh t)]; ring
private lemma ae_hasDerivAt_Iic_Ioi_exp_mul {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hh : MemLp h 2 volume) :
    ∀ᵐ x ∂volume, HasDerivAt (fun t ↦ ∫ y in Iic t, Complex.exp ((κ * y : ℝ) : ℂ) * h y)
        (Complex.exp ((κ * x : ℝ) : ℂ) * h x) x ∧
      HasDerivAt (fun t ↦ ∫ y in Ioi t, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y)
        (-(Complex.exp (-((κ * x : ℝ) : ℂ)) * h x)) x := by
  have hloc := hh.locallyIntegrable one_le_two
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (LocallyIntegrable.continuous_mul
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp ((κ * y : ℝ) : ℂ)) hloc),
    LocallyIntegrable.ae_hasDerivAt_integral (LocallyIntegrable.continuous_mul
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-((κ * y : ℝ) : ℂ))) hloc)]
    with x hxA hxB
  exact ⟨by
    rw [show (fun t ↦ ∫ y in Iic t, Complex.exp ((κ * y : ℝ) : ℂ) * h y) =
      fun t ↦ (∫ y in Iic (0 : ℝ), Complex.exp ((κ * y : ℝ) : ℂ) * h y) +
        ∫ y in (0 : ℝ)..t, Complex.exp ((κ * y : ℝ) : ℂ) * h y from funext fun t ↦ by
      rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_cexp_mul_Iic hκ hh 0)
        (integrableOn_cexp_mul_Iic hκ hh t)]; ring]
    simpa only [zero_add] using (hxA 0).const_add _, by
    rw [show (fun t ↦ ∫ y in Ioi t, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y) =
      fun t ↦ (∫ y in Ioi (0 : ℝ), Complex.exp (-((κ * y : ℝ) : ℂ)) * h y) -
        ∫ y in (0 : ℝ)..t, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y from funext fun t ↦ by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_cexp_mul_Ioi hκ hh 0)
        (integrableOn_cexp_mul_Ioi hκ hh t)]; ring]
    simpa only [zero_sub] using (hxB 0).const_sub _⟩
private lemma ae_differentiableAt_of_locallyAC {k : ℝ → ℂ}
    (hk_ac : LocallyAbsolutelyContinuousOn k univ) : ∀ᵐ x ∂volume, DifferentiableAt ℝ k x := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ by
    have h := (hk_ac.absolutelyContinuousOnInterval (-(n : ℝ)) n
      ).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rwa [uIcc_of_le (by linarith : -(n : ℝ) ≤ n)] at h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact hx n ⟨by linarith [abs_le.mp hn], by linarith [abs_le.mp hn]⟩

private theorem locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D_of_memLp {κ : ℝ} (hκ : 0 < κ)
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    LocallyAbsolutelyContinuousOn (helmholtzSolveDeriv1D κ h) univ := by
  rw [locallyAbsolutelyContinuousOn_iff]; intro a b _ _
  have he1 : ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (-((κ * t : ℝ) : ℂ))) := by
    simpa only [neg_mul, Complex.ofReal_neg] using contDiff_cexp_real_mul (-κ)
  exact (((he1.contDiffOn.absolutelyContinuousOnInterval.smul (ac_Iic_exp_mul hκ hh a b)).neg).add
    ((contDiff_cexp_real_mul κ).contDiffOn.absolutelyContinuousOnInterval.smul
      (ac_Ioi_exp_mul hκ hh a b))).const_smul (2 : ℂ)⁻¹

/-- Local absolute continuity of `helmholtzSolveDeriv1D κ h` on $\mathbb{R}$. -/
theorem locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D {κ R : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) :
    LocallyAbsolutelyContinuousOn (helmholtzSolveDeriv1D κ h) univ :=
  locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D_of_memLp hκ
    (memLp_two_of_bdd_compact hm hbdd hsupp)

private lemma cexp_neg_mul_cancel (κ x : ℝ) (z : ℂ) :
    Complex.exp (-((κ * x : ℝ) : ℂ)) * (Complex.exp ((κ * x : ℝ) : ℂ) * z) = z ∧
    Complex.exp ((κ * x : ℝ) : ℂ) * -(Complex.exp (-((κ * x : ℝ) : ℂ)) * z) = -z :=
  ⟨by rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul],
   by rw [mul_neg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]⟩

private theorem hasDerivAt_helmholtzSolve1D_of_memLp {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hh : MemLp h 2 volume) (x : ℝ) :
    HasDerivAt (helmholtzSolve1D κ h) (helmholtzSolveDeriv1D κ h x) x := by
  have hu_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (helmholtzSolve1D κ h) a b := fun a b ↦ by
    have he1 : ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (-((κ * t : ℝ) : ℂ))) := by
      simpa only [neg_mul, Complex.ofReal_neg] using contDiff_cexp_real_mul (-κ)
    rw [show helmholtzSolve1D κ h = fun t ↦ ((2 * κ : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-((κ * t : ℝ) : ℂ)) * (∫ y in Iic t, Complex.exp ((κ * y : ℝ) : ℂ) * h y) +
          Complex.exp ((κ * t : ℝ) : ℂ) * (∫ y in Ioi t, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y))
      from funext (helmholtzSolve1D_eq_split hκ hh)]
    exact ((he1.contDiffOn.absolutelyContinuousOnInterval.smul (ac_Iic_exp_mul hκ hh a b)).add
      ((contDiff_cexp_real_mul κ).contDiffOn.absolutelyContinuousOnInterval.smul
        (ac_Ioi_exp_mul hκ hh a b))).const_smul ((2 * κ : ℝ) : ℂ)⁻¹
  have hu_ae : ∀ᵐ t ∂volume, HasDerivAt (helmholtzSolve1D κ h) (helmholtzSolveDeriv1D κ h t) t := by
    filter_upwards [ae_hasDerivAt_Iic_Ioi_exp_mul hκ hh] with t ⟨hA, hB⟩
    have he1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((κ * s : ℝ) : ℂ)))
        (Complex.exp (-((κ * t : ℝ) : ℂ)) * (-(κ : ℂ))) t := by
      simpa only [neg_mul, Complex.ofReal_neg] using hasDerivAt_cexp_real_mul (-κ) t
    have hcomb := ((he1.mul hA).add ((hasDerivAt_cexp_real_mul κ t).mul hB)).const_mul
      ((2 * κ : ℝ) : ℂ)⁻¹
    rw [show helmholtzSolve1D κ h = fun s ↦ ((2 * κ : ℝ) : ℂ)⁻¹ *
        (((fun r ↦ Complex.exp (-((κ * r : ℝ) : ℂ))) *
            fun r ↦ ∫ y in Iic r, Complex.exp ((κ * y : ℝ) : ℂ) * h y) s +
          ((fun r ↦ Complex.exp ((κ * r : ℝ) : ℂ)) *
            fun r ↦ ∫ y in Ioi r, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y) s) from
      funext (helmholtzSolve1D_eq_split hκ hh)]
    convert hcomb using 1
    dsimp only [helmholtzSolveDeriv1D]
    rw [(cexp_neg_mul_cancel κ t (h t)).1, (cexp_neg_mul_cancel κ t (h t)).2]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hκ.ne']; ring
  have hcont : Continuous (helmholtzSolveDeriv1D κ h) := continuousOn_univ.mp
    ((locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D_of_memLp hκ hh).continuousOn isOpen_univ)
  rw [show helmholtzSolve1D κ h = fun t ↦ helmholtzSolve1D κ h 0 +
      ∫ s in (0 : ℝ)..t, helmholtzSolveDeriv1D κ h s from funext fun t ↦ by
        linear_combination -((hu_ac 0 t).integral_eq_sub_of_ae_hasDerivAt
          (hu_ae.mono fun _ hs _ ↦ hs))]
  simpa only [zero_add] using (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x) (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
    hcont.continuousAt).const_add (helmholtzSolve1D κ h 0)

/-- **First derivative of `helmholtzSolve1D κ h`** for bounded compactly supported $h$. -/
theorem hasDerivAt_helmholtzSolve1D {κ R : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) (x : ℝ) :
    HasDerivAt (helmholtzSolve1D κ h) (helmholtzSolveDeriv1D κ h x) x :=
  hasDerivAt_helmholtzSolve1D_of_memLp hκ (memLp_two_of_bdd_compact hm hbdd hsupp) x

private theorem ae_hasDerivAt_helmholtzSolveDeriv1D_of_memLp {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hh : MemLp h 2 volume) :
    ∀ᵐ x ∂volume, HasDerivAt (helmholtzSolveDeriv1D κ h)
      (((κ ^ 2 : ℝ) : ℂ) * helmholtzSolve1D κ h x - h x) x := by
  filter_upwards [ae_hasDerivAt_Iic_Ioi_exp_mul hκ hh] with x ⟨hA, hB⟩
  have he1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((κ * s : ℝ) : ℂ)))
      (Complex.exp (-((κ * x : ℝ) : ℂ)) * (-(κ : ℂ))) x := by
    simpa only [neg_mul, Complex.ofReal_neg] using hasDerivAt_cexp_real_mul (-κ) x
  have hcomb := (((he1.mul hA).neg).add ((hasDerivAt_cexp_real_mul κ x).mul hB)).const_mul
    (2 : ℂ)⁻¹
  rw [show helmholtzSolveDeriv1D κ h = fun t ↦ (2 : ℂ)⁻¹ *
      (-((fun r ↦ Complex.exp (-((κ * r : ℝ) : ℂ))) *
          fun r ↦ ∫ y in Iic r, Complex.exp ((κ * y : ℝ) : ℂ) * h y) t +
        ((fun r ↦ Complex.exp ((κ * r : ℝ) : ℂ)) *
          fun r ↦ ∫ y in Ioi r, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y) t) from rfl]
  convert hcomb using 1
  rw [helmholtzSolve1D_eq_split hκ hh x, (cexp_neg_mul_cancel κ x (h x)).1,
    (cexp_neg_mul_cancel κ x (h x)).2]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hκ.ne']; ring

/-- Almost-everywhere second derivative of `helmholtzSolve1D κ h`:
$(R_{\kappa^2} h)''(x) = \kappa^2 (R_{\kappa^2} h)(x) - h(x)$ for a.e. $x \in \mathbb{R}$. -/
theorem ae_hasDerivAt_helmholtzSolveDeriv1D {κ R : ℝ} (hκ : 0 < κ) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) :
    ∀ᵐ x ∂volume, HasDerivAt (helmholtzSolveDeriv1D κ h)
      (((κ ^ 2 : ℝ) : ℂ) * helmholtzSolve1D κ h x - h x) x :=
  ae_hasDerivAt_helmholtzSolveDeriv1D_of_memLp hκ (memLp_two_of_bdd_compact hm hbdd hsupp)

private lemma exists_exp_bounds_helmholtzSolve1D {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖helmholtzSolve1D κ h x‖ ≤ κ⁻¹ * C * Real.exp (-κ * |x|) ∧
      ‖helmholtzSolveDeriv1D κ h x‖ ≤ C * Real.exp (-κ * |x|) := by
  have hh2 := memLp_two_of_bdd_compact hm hbdd hsupp
  obtain ⟨M, hM⟩ := hbdd; set M₀ : ℝ := max M 0; have hM0 : 0 ≤ M₀ := le_max_right M 0
  refine ⟨2 * R * M₀ * Real.exp (κ * R), by positivity, fun x ↦ ?_⟩
  have hhalf : ∀ (S : Set ℝ) (σ : ℝ), MeasurableSet S → (∀ y ∈ S, σ * (y - x) = -|x - y|) →
      ‖Complex.exp (-((σ * κ * x : ℝ) : ℂ)) *
          ∫ y in S, Complex.exp ((σ * κ * y : ℝ) : ℂ) * h y‖ ≤
        2 * R * M₀ * Real.exp (κ * R) * Real.exp (-κ * |x|) := fun S σ hS hsign ↦ by
    rw [← integral_const_mul, show ∫ y in S, Complex.exp (-((σ * κ * x : ℝ) : ℂ)) *
        (Complex.exp ((σ * κ * y : ℝ) : ℂ) * h y) =
      ∫ y in S ∩ Icc (-R) R, Complex.exp (-((σ * κ * x : ℝ) : ℂ)) *
        (Complex.exp ((σ * κ * y : ℝ) : ℂ) * h y) by
      rw [← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun hS fun y _ ↦ ?_
      by_cases hy : y ∈ Icc (-R) R
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hsupp y hy, mul_zero, mul_zero]]
    have hsub : S ∩ Icc (-R) R ⊆ Icc (-R) R := inter_subset_right
    have hbound : ∀ y ∈ S ∩ Icc (-R) R,
        ‖Complex.exp (-((σ * κ * x : ℝ) : ℂ)) * (Complex.exp ((σ * κ * y : ℝ) : ℂ) * h y)‖ ≤
          M₀ * Real.exp (κ * R) * Real.exp (-κ * |x|) := fun y hy ↦ by
      rw [← mul_assoc, show Complex.exp (-((σ * κ * x : ℝ) : ℂ)) *
            Complex.exp ((σ * κ * y : ℝ) : ℂ) = Complex.exp (((-κ * |x - y| : ℝ) : ℂ)) by
          rw [← Complex.exp_add]; congr 1
          exact_mod_cast (by calc -(σ * κ * x) + σ * κ * y = κ * (σ * (y - x)) := by ring
            _ = κ * (-|x - y|) := by rw [hsign y hy.1]
            _ = -κ * |x - y| := by ring : -(σ * κ * x) + σ * κ * y = -κ * |x - y|),
        norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have habs : |x| - R ≤ |x - y| := by linarith [abs_sub_abs_le_abs_sub x y, abs_le.mpr hy.2]
      exact (mul_le_mul (show Real.exp (-κ * |x - y|) ≤ Real.exp (κ * R) * Real.exp (-κ * |x|) by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith))
        ((hM y).trans (le_max_left M 0)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hvol : (volume (S ∩ Icc (-R) R)).toReal ≤ 2 * R := by
      have hle := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume)).ne (measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    exact (norm_setIntegral_le_of_norm_le_const ((measure_mono hsub).trans_lt measure_Icc_lt_top)
      hbound).trans <| (mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq (by ring)
  have hA : ‖Complex.exp (-((κ * x : ℝ) : ℂ)) * ∫ y in Iic x, Complex.exp ((κ * y : ℝ) : ℂ) * h y‖ ≤
      2 * R * M₀ * Real.exp (κ * R) * Real.exp (-κ * |x|) := by
    simpa only [one_mul] using hhalf (Iic x) 1 measurableSet_Iic fun y hy ↦ by
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hy)]; ring
  have hB : ‖Complex.exp ((κ * x : ℝ) : ℂ) * ∫ y in Ioi x, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y‖ ≤
      2 * R * M₀ * Real.exp (κ * R) * Real.exp (-κ * |x|) := by
    have h := hhalf (Ioi x) (-1) measurableSet_Ioi fun y hy ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy))]; ring
    have he1 : -(((-1 : ℝ) * κ * x : ℝ) : ℂ) = ((κ * x : ℝ) : ℂ) := by push_cast; ring
    have he2 : ∀ y : ℝ, (((-1 : ℝ) * κ * y : ℝ) : ℂ) = -((κ * y : ℝ) : ℂ) := fun _ ↦ by
      push_cast; ring
    simpa only [he1, he2, neg_neg] using h
  refine ⟨?_, ?_⟩
  · rw [helmholtzSolve1D_eq_split hκ hh2 x, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB))
      (by positivity)).trans_eq (by rw [mul_inv]; ring)
  · rw [helmholtzSolveDeriv1D, norm_mul, norm_inv, Complex.norm_ofNat]
    have htri := ((norm_add_le (-(Complex.exp (-((κ * x : ℝ) : ℂ)) *
      ∫ y in Iic x, Complex.exp ((κ * y : ℝ) : ℂ) * h y))
      (Complex.exp ((κ * x : ℝ) : ℂ) * ∫ y in Ioi x, Complex.exp (-((κ * y : ℝ) : ℂ)) * h y)
      ).trans_eq (by rw [norm_neg])).trans (add_le_add hA hB)
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)

/-- $L^2(\mathbb{R})$ membership of `helmholtzSolve1D κ h` for bounded compactly supported $h$. -/
theorem memLp_helmholtzSolve1D {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) : MemLp (helmholtzSolve1D κ h) 2 volume := by
  obtain ⟨C, _, hC⟩ := exists_exp_bounds_helmholtzSolve1D hκ hR hm hbdd hsupp
  exact ((memLp_exp_neg_mul_abs hκ one_le_two).const_mul (κ⁻¹ * C)).mono'
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_helmholtzSolve1D hκ hm hbdd hsupp x).continuousAt).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (hC x).1)

/-- $L^2(\mathbb{R})$ membership of `helmholtzSolveDeriv1D κ h` for bounded compactly supported
$h$. -/
theorem memLp_helmholtzSolveDeriv1D {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) : MemLp (helmholtzSolveDeriv1D κ h) 2 volume := by
  obtain ⟨C, _, hC⟩ := exists_exp_bounds_helmholtzSolve1D hκ hR hm hbdd hsupp
  exact ((memLp_exp_neg_mul_abs hκ one_le_two).const_mul C).mono'
    (continuousOn_univ.mp ((locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D hκ hm hbdd hsupp
      ).continuousOn isOpen_univ)).aestronglyMeasurable (Eventually.of_forall fun x ↦ (hC x).2)

private lemma exists_bound_of_memLp_two_deriv {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) : ∃ B : ℝ, ∀ x : ℝ, ‖f x‖ ≤ B := by
  have h_prod : Integrable (fun t : ℝ ↦ ‖deriv f t‖ * ‖f t‖) volume :=
    memLp_one_iff_integrable.mp (hfd2.norm.mul (r := 1) hf2.norm)
  refine ⟨Real.sqrt (‖f 0‖ ^ 2 + 2 * ∫ t : ℝ, ‖deriv f t‖ * ‖f t‖), fun x ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (f x))]; refine Real.sqrt_le_sqrt ?_
  have hfac := hf_ac.absolutelyContinuousOnInterval 0 x
  have hconj : AbsolutelyContinuousOnInterval (fun t ↦ starRingEnd ℂ (f t)) 0 x :=
    Complex.conjLIE.isometry.lipschitzWith.comp_absolutelyContinuousOnInterval hfac
  have hff' : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → HasDerivAt f (deriv f t) t :=
    (ae_differentiableAt_of_locallyAC hf_ac).mono fun _ ht _ ↦ ht.hasDerivAt
  have hcf' : ∀ᵐ t ∂volume, t ∈ uIoc 0 x →
      HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ (deriv f t)) t :=
    hff'.mono fun t ht hmem ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (ht hmem)
  have hle : ‖f x‖ ^ 2 - ‖f 0‖ ^ 2 ≤ 2 * ∫ t : ℝ, ‖deriv f t‖ * ‖f t‖ := by
    rw [show ‖f x‖ ^ 2 - ‖f 0‖ ^ 2 = (∫ t in (0 : ℝ)..x,
        (starRingEnd ℂ (f t) * deriv f t + starRingEnd ℂ (deriv f t) * f t)).re by
      rw [intervalIntegral.integral_add
          ((hfac.intervalIntegrable_of_ae_hasDerivAt hff').continuousOn_mul hconj.continuousOn)
          ((hconj.intervalIntegrable_of_ae_hasDerivAt hcf').mul_continuousOn hfac.continuousOn),
        hconj.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hfac hcf' hff',
        sub_add_cancel, Complex.sub_re, re_conj_mul_self, re_conj_mul_self]]
    calc _ ≤ |∫ t in (0 : ℝ)..x, 2 * (‖deriv f t‖ * ‖f t‖)| :=
          (Complex.re_le_norm _).trans <| intervalIntegral.norm_integral_le_abs_of_norm_le
            (Eventually.of_forall fun _ ↦ (norm_add_le _ _).trans_eq
              (by simp only [norm_mul, RCLike.norm_conj]; ring))
            (h_prod.const_mul 2).intervalIntegrable
      _ ≤ 2 * ∫ t : ℝ, ‖deriv f t‖ * ‖f t‖ := by
          have hnn : ∀ t : ℝ, 0 ≤ 2 * (‖deriv f t‖ * ‖f t‖) := fun _ ↦ by positivity
          rw [← integral_const_mul, intervalIntegral.abs_intervalIntegral_eq,
            abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc fun t _ ↦ hnn t)]
          exact setIntegral_le_integral (h_prod.const_mul 2) (Eventually.of_forall hnn)
  linarith

/-- **Global integration by parts for the Helmholtz form**: for $h$ bounded and compactly
supported and any $f \in H^1(\mathbb{R})$,
$$
  \int_{\mathbb{R}} \overline{f(x)} h(x)\,\mathrm{d}x
  = \int_{\mathbb{R}} \bigl(\overline{f'(x)} (R_{\kappa^2} h)'(x)
      + \kappa^2 \overline{f(x)} (R_{\kappa^2} h)(x)\bigr)\,\mathrm{d}x.
$$ -/
theorem integral_conj_mul_eq_helmholtzForm {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0)
    {f : ℝ → ℂ} (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    ∫ x, starRingEnd ℂ (f x) * h x =
      ∫ x, (starRingEnd ℂ (deriv f x) * helmholtzSolveDeriv1D κ h x +
        ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * helmholtzSolve1D κ h x) := by
  have hu2 := memLp_helmholtzSolve1D hκ hR hm hbdd hsupp
  have hud2 := memLp_helmholtzSolveDeriv1D hκ hR hm hbdd hsupp
  have hud_ac := locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D hκ hm hbdd hsupp
  have hud_deriv := ae_hasDerivAt_helmholtzSolveDeriv1D hκ hm hbdd hsupp
  have hint_lhs := integrable_conj_mul_of_memLp_two hf2 (memLp_two_of_bdd_compact hm hbdd hsupp)
  have hint_rhs1 := integrable_conj_mul_of_memLp_two hfd2 hud2
  have hint_rhs2 : Integrable
      (fun x ↦ ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * helmholtzSolve1D κ h x) volume := by
    simpa only [mul_assoc] using (integrable_conj_mul_of_memLp_two hf2 hu2).const_mul
      ((κ ^ 2 : ℝ) : ℂ)
  have h_ibp : ∀ M : ℝ, ∫ x in (-M)..M, starRingEnd ℂ (f x) * h x =
      (∫ x in (-M)..M, (starRingEnd ℂ (deriv f x) * helmholtzSolveDeriv1D κ h x +
        ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * helmholtzSolve1D κ h x)) -
      (starRingEnd ℂ (f M) * helmholtzSolveDeriv1D κ h M -
        starRingEnd ℂ (f (-M)) * helmholtzSolveDeriv1D κ h (-M)) := fun M ↦ by
    have hcfac : AbsolutelyContinuousOnInterval (fun t ↦ starRingEnd ℂ (f t)) (-M) M :=
      Complex.conjLIE.isometry.lipschitzWith.comp_absolutelyContinuousOnInterval
        (hf_ac.absolutelyContinuousOnInterval (-M) M)
    have hcf' : ∀ᵐ t ∂volume, t ∈ uIoc (-M) M →
        HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ (deriv f t)) t :=
      (ae_differentiableAt_of_locallyAC hf_ac).mono fun t ht _ ↦
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
    have hpart := hcfac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hud_ac.absolutelyContinuousOnInterval (-M) M) hcf' (hud_deriv.mono fun _ ht _ ↦ ht)
    rw [show ∫ t in (-M)..M, starRingEnd ℂ (f t) *
          (((κ ^ 2 : ℝ) : ℂ) * helmholtzSolve1D κ h t - h t) =
        (∫ t in (-M)..M, ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f t) * helmholtzSolve1D κ h t) -
          ∫ t in (-M)..M, starRingEnd ℂ (f t) * h t by
      rw [← intervalIntegral.integral_sub hint_rhs2.intervalIntegrable hint_lhs.intervalIntegrable]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hpart
    rw [intervalIntegral.integral_add hint_rhs1.intervalIntegrable hint_rhs2.intervalIntegrable]
    linear_combination -hpart
  obtain ⟨Bf, hBf⟩ := exists_bound_of_memLp_two_deriv hf_ac hf2 hfd2
  obtain ⟨Cw, hCw0, hCw⟩ := exists_exp_bounds_helmholtzSolve1D hκ hR hm hbdd hsupp
  have hbd_zero : Tendsto (fun M : ℝ ↦
      starRingEnd ℂ (f M) * helmholtzSolveDeriv1D κ h M -
        starRingEnd ℂ (f (-M)) * helmholtzSolveDeriv1D κ h (-M)) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun M : ℝ ↦ 2 * max Bf 0 * Cw * Real.exp (-κ * M)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ ↦ Real.exp (-κ * M)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
      simpa only [mul_zero] using h1.const_mul (2 * max Bf 0 * Cw)
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with M hM
    have hside : ∀ s : ℝ, |s| = M → ‖starRingEnd ℂ (f s) * helmholtzSolveDeriv1D κ h s‖ ≤
        max Bf 0 * Cw * Real.exp (-κ * M) := fun s hs ↦ by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_mul ((hBf s).trans (le_max_left Bf 0)) (hCw s).2 (norm_nonneg _)
        (le_max_right Bf 0)).trans_eq (by rw [hs]; ring)
    exact (norm_sub_le _ _).trans <| (add_le_add (hside M (abs_of_nonneg hM))
      (hside (-M) (by rw [abs_neg, abs_of_nonneg hM]))).trans_eq (by ring)
  have hlhs := intervalIntegral_tendsto_integral hint_lhs tendsto_neg_atTop_atBot tendsto_id
  have hrhs := (intervalIntegral_tendsto_integral (hint_rhs1.add hint_rhs2)
    tendsto_neg_atTop_atBot tendsto_id).sub hbd_zero
  rw [sub_zero] at hrhs
  exact tendsto_nhds_unique hlhs (hrhs.congr fun M ↦ (h_ibp M).symm)

/-- **Energy identity for the Helmholtz resolvent solution**: for bounded compactly supported $h$,
$$
  \int_{\mathbb{R}} \bigl(|(R_{\kappa^2} h)'(x)|^2 + \kappa^2 |(R_{\kappa^2} h)(x)|^2\bigr)\,
    \mathrm{d}x
  = \mathrm{Re} \int_{\mathbb{R}} \overline{(R_{\kappa^2} h)(x)} h(x)\,\mathrm{d}x.
$$ -/
theorem integral_norm_sq_helmholtzSolve1D {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M)
    (hsupp : ∀ x, x ∉ Icc (-R) R → h x = 0) :
    ∫ x, (‖helmholtzSolveDeriv1D κ h x‖ ^ 2 + κ ^ 2 * ‖helmholtzSolve1D κ h x‖ ^ 2) =
      (∫ x, starRingEnd ℂ (helmholtzSolve1D κ h x) * h x).re := by
  have hu_deriv := hasDerivAt_helmholtzSolve1D hκ hm hbdd hsupp
  have hu_deq : deriv (helmholtzSolve1D κ h) = helmholtzSolveDeriv1D κ h :=
    funext fun x ↦ (hu_deriv x).deriv
  have hu_ac : LocallyAbsolutelyContinuousOn (helmholtzSolve1D κ h) univ := by
    rw [locallyAbsolutelyContinuousOn_iff]; intro a b _ _
    exact (contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hu_deriv x).differentiableAt,
      hu_deq ▸ continuousOn_univ.mp ((locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D
        hκ hm hbdd hsupp).continuousOn isOpen_univ)⟩).contDiffOn.absolutelyContinuousOnInterval
  have hu2 := memLp_helmholtzSolve1D hκ hR hm hbdd hsupp
  have hud2 := memLp_helmholtzSolveDeriv1D hκ hR hm hbdd hsupp
  rw [integral_conj_mul_eq_helmholtzForm hκ hR hm hbdd hsupp hu_ac hu2 (hu_deq ▸ hud2), hu_deq]
  have hsum : Integrable (fun x ↦ starRingEnd ℂ (helmholtzSolveDeriv1D κ h x) *
      helmholtzSolveDeriv1D κ h x + ((κ ^ 2 : ℝ) : ℂ) *
      starRingEnd ℂ (helmholtzSolve1D κ h x) * helmholtzSolve1D κ h x) volume :=
    (integrable_conj_mul_of_memLp_two hud2 hud2).add (by
      simpa only [mul_assoc] using (integrable_conj_mul_of_memLp_two hu2 hu2).const_mul
        ((κ ^ 2 : ℝ) : ℂ))
  rw [← RCLike.re_to_complex, ← integral_re hsum]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [RCLike.re_to_complex, Complex.add_re, re_conj_mul_self, mul_assoc,
      Complex.re_ofReal_mul])

/-- **Uniqueness of $L^2(\mathbb{R})$ solutions to the 1D Helmholtz equation**: if $f, f' \in
AC_{\mathrm{loc}}(\mathbb{R})$, $f \in L^2(\mathbb{R})$, $g \in L^2(\mathbb{R})$,
$f' = \mathrm{deriv}\, f$ a.e., and $-f'' + \kappa^2 f = g$ a.e., then
$f(x) = (R_{\kappa^2} g)(x)$ for every $x \in \mathbb{R}$. -/
theorem eq_helmholtzSolve1D_of_second_deriv {κ : ℝ} (hκ : 0 < κ) {f f' g : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ)
    (hf'_ac : LocallyAbsolutelyContinuousOn f' univ)
    (hff' : deriv f =ᵐ[volume] f') (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume)
    (hode : (fun x ↦ -deriv f' x + ((κ ^ 2 : ℝ) : ℂ) * f x) =ᵐ[volume] g) :
    ∀ x : ℝ, f x = helmholtzSolve1D κ g x := by
  set u : ℝ → ℂ := helmholtzSolve1D κ g; set u' : ℝ → ℂ := helmholtzSolveDeriv1D κ g
  set d : ℝ → ℂ := fun x ↦ f x - u x; set d' : ℝ → ℂ := fun x ↦ f' x - u' x
  have hu_deriv := hasDerivAt_helmholtzSolve1D_of_memLp hκ hg2
  have hu'_ac := locallyAbsolutelyContinuousOn_helmholtzSolveDeriv1D_of_memLp hκ hg2
  have hd_ac : ∀ a b, AbsolutelyContinuousOnInterval d a b := fun a b ↦
    (hf_ac.absolutelyContinuousOnInterval a b).sub <| by
      exact (contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hu_deriv x).differentiableAt, by
        rw [show deriv u = u' from funext fun x ↦ (hu_deriv x).deriv]
        exact continuousOn_univ.mp (hu'_ac.continuousOn isOpen_univ)⟩
        ).contDiffOn.absolutelyContinuousOnInterval
  have hd'_ac : ∀ a b, AbsolutelyContinuousOnInterval d' a b := fun a b ↦
    (hf'_ac.absolutelyContinuousOnInterval a b).sub (hu'_ac.absolutelyContinuousOnInterval a b)
  have hd_ae : ∀ᵐ x ∂volume, HasDerivAt d (d' x) x := by
    filter_upwards [ae_differentiableAt_of_locallyAC hf_ac, hff'] with x hxf hxf'
    exact (hxf' ▸ hxf.hasDerivAt).sub (hu_deriv x)
  have hd'_ae : ∀ᵐ x ∂volume, HasDerivAt d' (((κ ^ 2 : ℝ) : ℂ) * d x) x := by
    filter_upwards [ae_differentiableAt_of_locallyAC hf'_ac, hode,
      ae_hasDerivAt_helmholtzSolveDeriv1D_of_memLp hκ hg2] with x hxf' hode_x hu'_x
    convert hxf'.hasDerivAt.sub hu'_x using 1; dsimp only [d]; linear_combination hode_x
  have hw_const : ∀ σ : ℝ, σ ^ 2 = κ ^ 2 → ∀ x : ℝ,
      Complex.exp ((σ * x : ℝ) : ℂ) * (d' x - (σ : ℂ) * d x) = d' 0 - (σ : ℂ) * d 0 := by
    intro σ hσ x
    set w : ℝ → ℂ := fun t ↦ Complex.exp ((σ * t : ℝ) : ℂ) * (d' t - (σ : ℂ) * d t)
    have hw_ac : AbsolutelyContinuousOnInterval w 0 x :=
      ((contDiff_cexp_real_mul σ).contDiffOn.absolutelyContinuousOnInterval).smul
        ((hd'_ac 0 x).sub ((hd_ac 0 x).const_smul (σ : ℂ)))
    have hftc := hw_ac.integral_eq_sub_of_ae_hasDerivAt (V := fun _ ↦ 0) (by
      filter_upwards [hd_ae, hd'_ae] with t hdt hd't _
      have hcomb := (hasDerivAt_cexp_real_mul σ t).mul (hd't.sub (hdt.const_mul (σ : ℂ)))
      rw [show w = (fun s ↦ Complex.exp ((σ * s : ℝ) : ℂ)) * (d' - fun y ↦ (σ : ℂ) * d y) from rfl]
      convert hcomb using 1
      have hσc : ((κ ^ 2 : ℝ) : ℂ) = (σ : ℂ) ^ 2 := by exact_mod_cast hσ.symm
      simp only [Pi.sub_apply, hσc]; ring)
    rw [intervalIntegral.integral_zero] at hftc; simpa [w] using sub_eq_zero.mp hftc.symm
  set c₁ : ℂ := ((2 * κ : ℝ) : ℂ)⁻¹ * (d' 0 + (κ : ℂ) * d 0)
  set c₂ : ℂ := -((2 * κ : ℝ) : ℂ)⁻¹ * (d' 0 - (κ : ℂ) * d 0)
  have hd_formula : ∀ x : ℝ,
      d x = c₁ * Complex.exp ((κ * x : ℝ) : ℂ) + c₂ * Complex.exp (-((κ * x : ℝ) : ℂ)) := fun x ↦ by
    have h1 := hw_const (-κ) (neg_sq κ) x; have h2 := hw_const κ rfl x
    simp only [neg_mul, Complex.ofReal_neg, sub_neg_eq_add] at h1
    have h1' : d' x + (κ : ℂ) * d x = Complex.exp ((κ * x : ℝ) : ℂ) * (d' 0 + (κ : ℂ) * d 0) := by
      rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    have h2' : d' x - (κ : ℂ) * d x =
        Complex.exp (-((κ * x : ℝ) : ℂ)) * (d' 0 - (κ : ℂ) * d 0) := by
      rw [← h2, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hdiv := congrArg (((2 * κ : ℝ) : ℂ)⁻¹ * ·) (show ((2 * κ : ℝ) : ℂ) * d x =
        Complex.exp ((κ * x : ℝ) : ℂ) * (d' 0 + (κ : ℂ) * d 0) -
        Complex.exp (-((κ * x : ℝ) : ℂ)) * (d' 0 - (κ : ℂ) * d 0) by
      rw [show ((2 * κ : ℝ) : ℂ) = (2 : ℂ) * (κ : ℂ) by push_cast; ring]
      linear_combination h1' - h2')
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul] at hdiv
    rw [hdiv]; dsimp only [c₁, c₂]; ring
  have hd2 : MemLp d 2 volume := hf2.sub <| by
    have _ : AEStronglyMeasurable u volume :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hu_deriv x).continuousAt).aestronglyMeasurable
    rw [memLp_iff]; exact (helmholtzSolve1D_young_bound le_rfl one_le_two (by simp)
      hg2.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (memLp_helmholtzKernel1D hκ le_rfl).eLpNorm_lt_top hg2.eLpNorm_lt_top)
  have hnot_int : ∀ (C : ℝ) (S : Set ℝ), 0 < C → volume S = ⊤ →
      ¬ IntegrableOn (fun _ : ℝ ↦ C) S volume := fun C S hC hS hint ↦
    (((integrableOn_const_iff (C := C) (s := S) (μ := volume)).mp hint).resolve_left (by
      rw [← ofReal_norm, Real.norm_of_nonneg hC.le]; exact (ENNReal.ofReal_pos.mpr hC).ne')).ne hS
  have hc₁ : c₁ = 0 := by
    by_contra hc1_ne; have hpos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc1_ne
    have h1 : MemLp (fun x ↦ c₁ * Complex.exp ((κ * x : ℝ) : ℂ)) 2 (volume.restrict (Ioi 0)) :=
      ((hd2.restrict (Ioi 0)).sub ((memLp_two_cexp_Ioi hκ 0).const_mul c₂)).ae_eq
        (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hd_formula x]; ring)
    refine hnot_int (‖c₁‖ ^ 2) (Ioi 0) (by positivity) (Real.volume_Ioi (a := (0 : ℝ))) <|
      ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).mono'
        measurable_const.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hn : ‖c₁ * Complex.exp ((κ * x : ℝ) : ℂ)‖ = ‖c₁‖ * Real.exp (κ * x) := by
      rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx0 : 0 < x := hx; have hge1 : 1 ≤ Real.exp (κ * x) := Real.one_le_exp (by positivity)
    rw [Real.norm_of_nonneg (by positivity), hn, mul_pow]
    nlinarith [sq_nonneg (Real.exp (κ * x) - 1), sq_nonneg ‖c₁‖]
  have hc₂ : c₂ = 0 := by
    by_contra hc2_ne; have hpos : 0 < ‖c₂‖ := norm_pos_iff.mpr hc2_ne
    refine hnot_int (‖c₂‖ ^ 2) (Iic 0) (by positivity) (Real.volume_Iic (a := (0 : ℝ))) <|
      ((integrable_norm_sq_of_memLp_two hd2).integrableOn (s := Iic 0)).mono'
        measurable_const.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hnd : ‖d x‖ = ‖c₂‖ * Real.exp (-(κ * x)) := by
      rw [hd_formula x, hc₁, zero_mul, zero_add, norm_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx0 : x ≤ 0 := hx; have hge1 : 1 ≤ Real.exp (-(κ * x)) := Real.one_le_exp (by nlinarith)
    rw [Real.norm_of_nonneg (by positivity), hnd, mul_pow]
    nlinarith [sq_nonneg (Real.exp (-(κ * x)) - 1), sq_nonneg ‖c₂‖]
  intro x; exact sub_eq_zero.mp (show d x = 0 by rw [hd_formula x, hc₁, hc₂]; simp)

end HelmholtzSolve

/-! ### 4. Birman–Schwinger potential form bound and Thirring–Davies energy lower bounds -/

section ThirringDavies

private lemma sq_re_helmholtzForm_le (κ : ℝ) {f f' g g' : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hf' : MemLp f' 2 volume) (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume) :
    ((∫ x, (starRingEnd ℂ (f' x) * g' x +
        ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x)).re) ^ 2 ≤
      (∫ x, (‖f' x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2)) * (∫ x, (‖g' x‖ ^ 2 + κ ^ 2 * ‖g x‖ ^ 2)) := by
  set I : ℝ := (∫ x, (starRingEnd ℂ (f' x) * g' x +
      ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x)).re
  set E : ℝ := ∫ x, (‖f' x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2)
  set Eu : ℝ := ∫ x, (‖g' x‖ ^ 2 + κ ^ 2 * ‖g x‖ ^ 2)
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ by positivity
  have hEu_nn : 0 ≤ Eu := integral_nonneg fun _ ↦ by positivity
  have hrhs : Integrable (fun x ↦ starRingEnd ℂ (f' x) * g' x +
      ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x) volume :=
    (integrable_conj_mul_of_memLp_two hf' hg').add (by
      simpa only [mul_assoc] using (integrable_conj_mul_of_memLp_two hf hg).const_mul
        ((κ ^ 2 : ℝ) : ℂ))
  have hA : Integrable (fun x ↦ ‖f' x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) volume :=
    (integrable_norm_sq_of_memLp_two hf').add ((integrable_norm_sq_of_memLp_two hf).const_mul _)
  have hB : Integrable (fun x ↦ ‖g' x‖ ^ 2 + κ ^ 2 * ‖g x‖ ^ 2) volume :=
    (integrable_norm_sq_of_memLp_two hg').add ((integrable_norm_sq_of_memLp_two hg).const_mul _)
  have hre : Integrable (fun x ↦ (starRingEnd ℂ (f' x) * g' x +
      ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x).re) volume := hrhs.re
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * E - 2 * t * I + Eu := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (‖(t : ℂ) * f' x - g' x‖ ^ 2 + κ ^ 2 * ‖(t : ℂ) * f x - g x‖ ^ 2) :=
      integral_nonneg fun _ ↦ by positivity
    have hexp : ∀ a b : ℂ, ‖(t : ℂ) * a - b‖ ^ 2 =
        t ^ 2 * ‖a‖ ^ 2 - 2 * t * (starRingEnd ℂ a * b).re + ‖b‖ ^ 2 := fun a b ↦ by
      rw [← re_conj_mul_self, map_sub, map_mul, Complex.conj_ofReal, show
        ((t : ℂ) * starRingEnd ℂ a - starRingEnd ℂ b) * ((t : ℂ) * a - b) =
          ((t ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ a * a) - ((t : ℂ) * (starRingEnd ℂ a * b) +
            (t : ℂ) * (starRingEnd ℂ b * a)) + starRingEnd ℂ b * b by push_cast; ring,
        Complex.add_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, show (starRingEnd ℂ b * a).re =
          (starRingEnd ℂ a * b).re by rw [← Complex.conj_re (starRingEnd ℂ b * a), map_mul,
            RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm],
        re_conj_mul_self, re_conj_mul_self]; ring
    have hsub : Integrable (fun x ↦ t ^ 2 * (‖f' x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) -
        2 * t * (starRingEnd ℂ (f' x) * g' x +
          ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x).re) volume :=
      (hA.const_mul (t ^ 2)).sub (hre.const_mul (2 * t))
    rw [show (fun x ↦ ‖(t : ℂ) * f' x - g' x‖ ^ 2 + κ ^ 2 * ‖(t : ℂ) * f x - g x‖ ^ 2) =
        fun x ↦ (t ^ 2 * (‖f' x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) - 2 * t * (starRingEnd ℂ (f' x) * g' x +
          ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x).re) +
          (‖g' x‖ ^ 2 + κ ^ 2 * ‖g x‖ ^ 2) from funext fun x ↦ by
        rw [hexp, hexp, Complex.add_re, mul_assoc ((κ ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]; ring,
      integral_add hsub hB, integral_sub (hA.const_mul (t ^ 2)) (hre.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, show ∫ x, (starRingEnd ℂ (f' x) * g' x +
        ((κ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (f x) * g x).re = I by
        dsimp only [I]; rw [← RCLike.re_to_complex, ← integral_re hrhs]; rfl] at hnn
    exact hnn
  by_cases hE0 : E = 0
  · by_cases hI0 : I = 0
    · rw [hI0, zero_pow two_ne_zero]; exact mul_nonneg hE_nn hEu_nn
    · have hbad := hquad ((Eu + 1) / (2 * I))
      rw [hE0, mul_zero, zero_sub, show 2 * ((Eu + 1) / (2 * I)) * I = Eu + 1 by field_simp [hI0]]
        at hbad; linarith
  · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    have hmin := hquad (I / E)
    rw [show (I / E) ^ 2 * E - 2 * (I / E) * I + Eu = Eu - I ^ 2 / E by
      field_simp [hE_pos.ne']; ring] at hmin
    have hmul := (div_le_iff₀ hE_pos).mp (by linarith : I ^ 2 / E ≤ Eu); linarith

private lemma integral_mul_norm_sq_le_energy_of_bdd_compact {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {q₀ : ℝ → ℝ} (hq_meas : AEStronglyMeasurable q₀ volume)
    (hq_nn : ∀ x, 0 ≤ q₀ x) (hq_bdd : ∃ M : ℝ, ∀ x, q₀ x ≤ M)
    (hq_supp : ∀ x, x ∉ Icc (-R) R → q₀ x = 0)
    {f : ℝ → ℂ} (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    ENNReal.ofReal (∫ x, q₀ x * ‖f x‖ ^ 2) ≤
      eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm q₀ s volume *
        ENNReal.ofReal (∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := hq_bdd; obtain ⟨Bf, hBf⟩ := exists_bound_of_memLp_two_deriv hf_ac hf2 hfd2
  set h : ℝ → ℂ := fun x ↦ (q₀ x : ℂ) * f x
  have hh_meas : AEStronglyMeasurable h volume :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hq_meas).mul hf2.aestronglyMeasurable
  have hh_bdd : ∃ Mh : ℝ, ∀ x, ‖h x‖ ≤ Mh := ⟨max M 0 * max Bf 0, fun x ↦ by
    dsimp only [h]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq_nn x)]
    exact mul_le_mul ((hM x).trans (le_max_left M 0)) ((hBf x).trans (le_max_left Bf 0))
      (norm_nonneg _) (le_max_right M 0)⟩
  have hh_supp : ∀ x, x ∉ Icc (-R) R → h x = 0 := fun x hx ↦ by
    dsimp only [h]; rw [hq_supp x hx, Complex.ofReal_zero, zero_mul]
  set I : ℝ := ∫ x, q₀ x * ‖f x‖ ^ 2; set E : ℝ := ∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2)
  set Eu : ℝ := ∫ x, (‖helmholtzSolveDeriv1D κ h x‖ ^ 2 + κ ^ 2 * ‖helmholtzSolve1D κ h x‖ ^ 2)
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ by positivity
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hq_nn x) (sq_nonneg _)
  have hf_sq := integrable_norm_sq_of_memLp_two hf2
  have hI_int : Integrable (fun x ↦ q₀ x * ‖f x‖ ^ 2) volume :=
    (hf_sq.const_mul (max M 0)).mono' (hq_meas.mul hf_sq.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hq_nn x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (sq_nonneg _))
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, ENNReal.ofReal_zero]; exact bot_le
  have hu2 := memLp_helmholtzSolve1D hκ hR hh_meas hh_bdd hh_supp
  have hI_sq_le : I ^ 2 ≤ E * Eu := by
    rw [show I = (∫ x, starRingEnd ℂ (f x) * h x).re by
        rw [← RCLike.re_to_complex, ← integral_re (integrable_conj_mul_of_memLp_two hf2
          (memLp_two_of_bdd_compact hh_meas hh_bdd hh_supp))]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [h]; rw [RCLike.re_to_complex, ← mul_assoc, mul_comm (starRingEnd ℂ (f x)),
            mul_assoc, Complex.re_ofReal_mul, re_conj_mul_self]),
      integral_conj_mul_eq_helmholtzForm hκ hR hh_meas hh_bdd hh_supp hf_ac hf2 hfd2]
    exact sq_re_helmholtzForm_le κ hf2 hfd2 hu2
      (memLp_helmholtzSolveDeriv1D hκ hR hh_meas hh_bdd hh_supp)
  set w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q₀ x)
  set ψ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.sqrt (q₀ x) * ‖f x‖)
  have hwh : ∀ x : ℝ, w x ^ (1 / 2 : ℝ) * ψ x = ‖h x‖ₑ := fun x ↦ by
    dsimp only [w, ψ, h]
    rw [ENNReal.ofReal_rpow_of_nonneg (hq_nn x) (by positivity), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc, Real.mul_self_sqrt (hq_nn x),
      ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq_nn x)]
  have hEu_le : ENNReal.ofReal Eu ≤ eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume *
      eLpNorm q₀ s volume * ENNReal.ofReal I := by
    have huh := integrable_conj_mul_of_memLp_two hu2
      (memLp_two_of_bdd_compact hh_meas hh_bdd hh_supp)
    have hneq : (fun x ↦ ‖h x‖ * ‖helmholtzSolve1D κ h x‖) =
        fun x ↦ ‖starRingEnd ℂ (helmholtzSolve1D κ h x) * h x‖ := funext fun x ↦ by
      rw [← RCLike.norm_conj (helmholtzSolve1D κ h x), mul_comm, ← norm_mul]
    have hEu_lint : ENNReal.ofReal Eu ≤ ∫⁻ x, ‖h x‖ₑ * ‖helmholtzSolve1D κ h x‖ₑ :=
      (ENNReal.ofReal_le_ofReal (by
        rw [show Eu = (∫ x, starRingEnd ℂ (helmholtzSolve1D κ h x) * h x).re from
            integral_norm_sq_helmholtzSolve1D hκ hR hh_meas hh_bdd hh_supp,
          ← RCLike.re_to_complex, ← integral_re huh]
        exact integral_mono huh.re (hneq ▸ huh.norm) fun x ↦ (Complex.re_le_norm _).trans_eq (by
          rw [← RCLike.norm_conj (helmholtzSolve1D κ h x), mul_comm, ← norm_mul]))).trans_eq <|
        (ofReal_integral_eq_lintegral_ofReal (hneq ▸ huh.norm)
          (Eventually.of_forall fun _ ↦ by positivity)).trans <| lintegral_congr fun x ↦ by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hu_pt : ∀ x : ℝ, ‖helmholtzSolve1D κ h x‖ₑ ≤
        ((fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) ⋆ₗ[volume]
          (fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y)) x := fun x ↦ by
      rw [helmholtzSolve1D, lconvolution_def]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq <| by
        rw [lintegral_congr fun y ↦ by
          rw [← ofReal_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (helmholtzKernel1D_nonneg hκ.le _),
            ENNReal.ofReal_mul (helmholtzKernel1D_nonneg hκ.le _), ofReal_norm],
          show ∫⁻ y, ENNReal.ofReal (helmholtzKernel1D κ (x - y)) * ‖h y‖ₑ =
            ∫⁻ y, ENNReal.ofReal (helmholtzKernel1D κ y) * ‖h (x - y)‖ₑ by
            simpa only [sub_sub_cancel] using lintegral_sub_left_eq_self
              (fun y : ℝ ↦ ENNReal.ofReal (helmholtzKernel1D κ y) * ‖h (x - y)‖ₑ) x]
        exact lintegral_congr fun y ↦ by rw [hwh, neg_add_eq_sub]
    calc ENNReal.ofReal Eu ≤ ∫⁻ x, w x ^ (1 / 2 : ℝ) * ψ x *
            ((fun y ↦ ENNReal.ofReal (helmholtzKernel1D κ y)) ⋆ₗ[volume]
              (fun y ↦ w y ^ (1 / 2 : ℝ) * ψ y)) x :=
          hEu_lint.trans (lintegral_mono fun x ↦ by rw [hwh]; gcongr; exact hu_pt x)
      _ ≤ eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm w s volume *
            ∫⁻ x, ψ x ^ (2 : ℝ) := lintegral_mul_lconvolution_helmholtzKernel1D_le hκ hs
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hq_meas).aemeasurable
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
            ((Real.continuous_sqrt.comp_aestronglyMeasurable hq_meas).mul
              hf2.aestronglyMeasurable.norm)).aemeasurable
      _ = eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm q₀ s volume *
            ENNReal.ofReal I := by
          have hw_eq : w = fun x ↦ ‖q₀ x‖ₑ := funext fun x ↦ (Real.eNorm_eq_ofReal (hq_nn x)).symm
          rw [hw_eq, eLpNorm_eNorm _ hq_meas, show ∫⁻ x, ψ x ^ (2 : ℝ) = ENNReal.ofReal I by
            rw [ofReal_integral_eq_lintegral_ofReal hI_int
              (Eventually.of_forall fun x ↦ mul_nonneg (hq_nn x) (sq_nonneg _))]
            exact lintegral_congr fun x ↦ by
              dsimp only [ψ]; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
                Real.rpow_two, mul_pow, Real.sq_sqrt (hq_nn x)]]
  set C : ℝ≥0∞ := eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm q₀ s volume *
      ENNReal.ofReal E
  have hmul : ENNReal.ofReal I * ENNReal.ofReal I ≤ C * ENNReal.ofReal I :=
    (show ENNReal.ofReal I * ENNReal.ofReal I ≤ ENNReal.ofReal E * ENNReal.ofReal Eu by
      rw [← ENNReal.ofReal_mul hI_nn, ← sq, ← ENNReal.ofReal_mul hE_nn]
      exact ENNReal.ofReal_le_ofReal hI_sq_le).trans <|
      (mul_le_mul_right hEu_le _).trans_eq (by dsimp only [C]; ring)
  have hI0 : ENNReal.ofReal I ≠ 0 := (ENNReal.ofReal_pos.mpr hI_pos).ne'
  calc ENNReal.ofReal I = (ENNReal.ofReal I * ENNReal.ofReal I) * (ENNReal.ofReal I)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hI0 ENNReal.ofReal_ne_top, mul_one]
    _ ≤ (C * ENNReal.ofReal I) * (ENNReal.ofReal I)⁻¹ := by gcongr
    _ = C := by rw [mul_assoc, ENNReal.mul_inv_cancel hI0 ENNReal.ofReal_ne_top, mul_one]

/-- **Sharp 1D Birman–Schwinger potential form bound** in `ℝ≥0∞`: for $\kappa > 0$,
$s \in [1, \infty]$, $q \in L^s(\mathbb{R})$, and $f \in H^1(\mathbb{R})$,
$$
  \int_{\mathbb{R}} |q(x)| |f(x)|^2\,\mathrm{d}x
  \le \|K_\kappa\|_{L^t(\mathbb{R})} \|q\|_{L^s(\mathbb{R})}
    \int_{\mathbb{R}} \bigl(|f'(x)|^2 + \kappa^2 |f(x)|^2\bigr)\,\mathrm{d}x,
$$
where $t = (1 - s^{-1})^{-1}$. -/
theorem lintegral_mul_norm_sq_le_energy {κ : ℝ} (hκ : 0 < κ) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {q : ℝ → ℝ} (hq : MemLp q s volume) {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    ∫⁻ x, ‖q x‖ₑ * ‖f x‖ₑ ^ 2 ≤
      eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume * eLpNorm q s volume *
        ENNReal.ofReal (∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2)) := by
  let qn : ℕ → ℝ → ℝ := fun n x ↦
    (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator (fun y ↦ min |q y| ((n + 1 : ℕ) : ℝ)) x
  have hqn_nn : ∀ n x, 0 ≤ qn n x := fun _ x ↦
    indicator_nonneg (fun _ _ ↦ le_min (abs_nonneg _) (Nat.cast_nonneg _)) x
  have hqn_le_nat : ∀ n x, qn n x ≤ ((n + 1 : ℕ) : ℝ) := fun n x ↦ by
    dsimp only [qn]; by_cases hx : x ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
    · rw [indicator_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_notMem hx]; exact Nat.cast_nonneg _
  have hqn_meas : ∀ n, AEStronglyMeasurable (qn n) volume := fun n ↦
    (continuous_min.comp_aestronglyMeasurable ((hq.aestronglyMeasurable.norm.congr
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)).prodMk
      aestronglyMeasurable_const)).indicator measurableSet_Icc
  refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
    (f := fun n x ↦ ENNReal.ofReal (qn n x) * ‖f x‖ₑ ^ 2)
    (fun n ↦ (ENNReal.continuous_ofReal.comp_aestronglyMeasurable (hqn_meas n)).aemeasurable.mul
      (hf2.aestronglyMeasurable.eNorm.pow_const 2))
    (Eventually.of_forall fun x m n hmn ↦ by
      dsimp only; gcongr; dsimp only [qn]
      by_cases hm : x ∈ Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)
      · have hle : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hmn 1
        have hn : x ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) :=
          ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [indicator_of_mem hm, indicator_of_mem hn]; exact min_le_min le_rfl hle
      · rw [indicator_of_notMem hm]
        exact indicator_nonneg (fun _ _ ↦ le_min (abs_nonneg _) (Nat.cast_nonneg _)) x)
    (Eventually.of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (max |x| |q x|)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hnR : max |x| |q x| < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
        linarith
      dsimp only [qn]
      rw [indicator_of_mem (abs_le.mp ((le_max_left _ _).trans hnR.le)),
        min_eq_left ((le_max_right _ _).trans hnR.le), ← Real.eNorm_eq_ofReal (abs_nonneg _),
        show ‖|q x|‖ₑ = ‖q x‖ₑ by simp [← ofReal_norm]])) (Eventually.of_forall fun n ↦ ?_)
  have hqn_eLp : eLpNorm (qn n) s volume ≤ eLpNorm q s volume :=
    eLpNorm_mono_ae (hqn_meas n) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hqn_nn n x), Real.norm_eq_abs]; dsimp only [qn]
      by_cases hx : x ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
      · rw [indicator_of_mem hx]; exact min_le_left _ _
      · rw [indicator_of_notMem hx]; exact abs_nonneg _)
  have hf_sq := integrable_norm_sq_of_memLp_two hf2
  have hI_int : Integrable (fun x ↦ qn n x * ‖f x‖ ^ 2) volume :=
    (hf_sq.const_mul ((n + 1 : ℕ) : ℝ)).mono' ((hqn_meas n).mul hf_sq.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hqn_nn n x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hqn_le_nat n x) (sq_nonneg _))
  rw [show ∫⁻ x, ENNReal.ofReal (qn n x) * ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, qn n x * ‖f x‖ ^ 2) by
    rw [ofReal_integral_eq_lintegral_ofReal hI_int
      (Eventually.of_forall fun x ↦ mul_nonneg (hqn_nn n x) (sq_nonneg _))]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_mul (hqn_nn n x), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
  exact (integral_mul_norm_sq_le_energy_of_bdd_compact hκ (by positivity : (0 : ℝ) < (n + 1 : ℕ))
    hs (hqn_meas n) (hqn_nn n) ⟨((n + 1 : ℕ) : ℝ), hqn_le_nat n⟩
    (fun x hx ↦ indicator_of_notMem hx _) hf_ac hf2 hfd2).trans (by gcongr)

/-- Integrability of $|q| |f|^2$ for $q \in L^s(\mathbb{R})$ ($s \in [1, \infty]$) and
$f \in H^1(\mathbb{R})$. -/
theorem integrable_abs_mul_norm_sq_of_memLp {s : ℝ≥0∞} (hs : 1 ≤ s) {q : ℝ → ℝ}
    (hq : MemLp q s volume) {f : ℝ → ℂ} (hf_ac : LocallyAbsolutelyContinuousOn f univ)
    (hf2 : MemLp f 2 volume) (hfd2 : MemLp (deriv f) 2 volume) :
    Integrable (fun x ↦ |q x| * ‖f x‖ ^ 2) volume := by
  refine ⟨(hq.aestronglyMeasurable.norm.congr (Eventually.of_forall fun _ ↦
      Real.norm_eq_abs _)).mul (integrable_norm_sq_of_memLp_two hf2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show ∫⁻ x, ‖|q x| * ‖f x‖ ^ 2‖ₑ = ∫⁻ x, ‖q x‖ₑ * ‖f x‖ₑ ^ 2 from
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← Real.eNorm_eq_ofReal (abs_nonneg _)]
      simp [← ofReal_norm]]
  have hK_lt := (memLp_helmholtzKernel1D zero_lt_one
    (ENNReal.one_le_inv.mpr (tsub_le_self : 1 - s⁻¹ ≤ 1))).eLpNorm_lt_top
  exact (lintegral_mul_norm_sq_le_energy zero_lt_one hs hq hf_ac hf2 hfd2).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK_lt hq.eLpNorm_lt_top) ENNReal.ofReal_lt_top)

/-- **Real-valued Birman–Schwinger potential form bound**: for $\kappa > 0$, $s \in [1, \infty]$,
$q \in L^s(\mathbb{R})$, and $f \in H^1(\mathbb{R})$,
$$
  \int_{\mathbb{R}} |q(x)| |f(x)|^2\,\mathrm{d}x
  \le \|K_\kappa\|_{L^t(\mathbb{R})} \|q\|_{L^s(\mathbb{R})}
    \int_{\mathbb{R}} \bigl(|f'(x)|^2 + \kappa^2 |f(x)|^2\bigr)\,\mathrm{d}x.
$$ -/
theorem integral_abs_mul_norm_sq_le_energy {κ : ℝ} (hκ : 0 < κ) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {q : ℝ → ℝ} (hq : MemLp q s volume) {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    ∫ x, |q x| * ‖f x‖ ^ 2 ≤
      (eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume).toReal * (eLpNorm q s volume).toReal *
        ∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) := by
  have hE_nn : 0 ≤ ∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) :=
    integral_nonneg fun _ ↦ by positivity
  have hbound := lintegral_mul_norm_sq_le_energy hκ hs hq hf_ac hf2 hfd2
  have hlhs : ENNReal.ofReal (∫ x, |q x| * ‖f x‖ ^ 2) = ∫⁻ x, ‖q x‖ₑ * ‖f x‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_mul_norm_sq_of_memLp hs hq hf_ac hf2
      hfd2) (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ← Real.eNorm_eq_ofReal (abs_nonneg _)]; simp [← ofReal_norm]
  rw [← hlhs, ← ENNReal.ofReal_toReal (memLp_helmholtzKernel1D hκ
      (ENNReal.one_le_inv.mpr tsub_le_self)).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hq.eLpNorm_ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hE_nn)).mp hbound

private lemma schrodinger_lower_bound_of_birmanSchwinger {κ : ℝ} (hκ : 0 < κ) {s : ℝ≥0∞}
    (hs : 1 ≤ s) {q : ℝ → ℝ} (hq : MemLp q s volume) {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume)
    (h1 : (eLpNorm (helmholtzKernel1D κ) (1 - s⁻¹)⁻¹ volume).toReal *
      (eLpNorm q s volume).toReal ≤ 1) :
    -(κ ^ 2) * ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, (‖deriv f x‖ ^ 2 + q x * ‖f x‖ ^ 2) := by
  have hf_sq := integrable_norm_sq_of_memLp_two hf2
  have hfd_sq := integrable_norm_sq_of_memLp_two hfd2
  have hqabs := integrable_abs_mul_norm_sq_of_memLp hs hq hf_ac hf2 hfd2
  have hqf : Integrable (fun x ↦ q x * ‖f x‖ ^ 2) volume :=
    hqabs.mono' (hq.aestronglyMeasurable.mul hf_sq.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)])
  have hE_nn : 0 ≤ ∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) :=
    integral_nonneg fun _ ↦ by positivity
  have hle : ∫ x, |q x| * ‖f x‖ ^ 2 ≤ ∫ x, (‖deriv f x‖ ^ 2 + κ ^ 2 * ‖f x‖ ^ 2) :=
    (integral_abs_mul_norm_sq_le_energy hκ hs hq hf_ac hf2 hfd2).trans (by nlinarith)
  have hneg : -(∫ x, |q x| * ‖f x‖ ^ 2) ≤ ∫ x, q x * ‖f x‖ ^ 2 := by
    rw [← integral_neg]; exact integral_mono hqabs.neg hqf fun x ↦ by
      have : -|q x| ≤ q x := neg_abs_le (q x); nlinarith [sq_nonneg ‖f x‖]
  rw [integral_add hfd_sq (hf_sq.const_mul _), integral_const_mul] at hle
  rw [integral_add hfd_sq hqf]; linarith

/-- **Sharp Thirring–Davies 1D Schrödinger energy lower bound** for $s \in (1, \infty)$:
$$
  -2^{-\frac{2}{2s-1}} \Bigl(\frac{s-1}{s}\Bigr)^{\frac{2(s-1)}{2s-1}}
    \|q\|_{L^s(\mathbb{R})}^{\frac{2s}{2s-1}} \int_{\mathbb{R}} |f(x)|^2\,\mathrm{d}x
  \le \int_{\mathbb{R}} \bigl(|f'(x)|^2 + q(x) |f(x)|^2\bigr)\,\mathrm{d}x.
$$ -/
theorem schrodinger_energy_lower_bound_of_one_lt {s : ℝ} (hs : 1 < s) {q : ℝ → ℝ}
    (hq : MemLp q (ENNReal.ofReal s) volume) {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    -2 ^ (-(2 / (2 * s - 1))) * ((s - 1) / s) ^ (2 * (s - 1) / (2 * s - 1)) *
        (eLpNorm q (ENNReal.ofReal s) volume).toReal ^ (2 * s / (2 * s - 1)) *
        ∫ x, ‖f x‖ ^ 2 ≤
      ∫ x, (‖deriv f x‖ ^ 2 + q x * ‖f x‖ ^ 2) := by
  have hs_pos : 0 < s := by linarith
  have h2s1_pos : 0 < 2 * s - 1 := by linarith
  have hs1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le
  set Q : ℝ := (eLpNorm q (ENNReal.ofReal s) volume).toReal
  have hQ_nn : 0 ≤ Q := ENNReal.toReal_nonneg
  rcases hQ_nn.eq_or_lt with hQ0 | hQ_pos
  · have hq0 : q =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (p := ENNReal.ofReal s) (by simp [hs_pos])).mp <| by
        rw [← ENNReal.ofReal_toReal hq.eLpNorm_ne_top,
          show (eLpNorm q (ENNReal.ofReal s) volume).toReal = 0 from hQ0.symm, ENNReal.ofReal_zero]
    rw [show Q ^ (2 * s / (2 * s - 1)) = 0 by rw [← hQ0, Real.zero_rpow (by positivity)],
      mul_zero, zero_mul]
    refine integral_nonneg_of_ae (hq0.mono fun x hx ↦ ?_)
    dsimp only; simp only [Pi.zero_apply] at hx; rw [hx, zero_mul, add_zero]; positivity
  · set κ : ℝ := 2 ^ (-(1 / (2 * s - 1))) * ((s - 1) / s) ^ ((s - 1) / (2 * s - 1)) *
        Q ^ (s / (2 * s - 1))
    have hκ_pos : 0 < κ := by positivity
    set t_r : ℝ := s / (s - 1)
    have ht_r_gt1 : 1 < t_r := by dsimp only [t_r]; rw [one_lt_div (by linarith)]; linarith
    have hK_val : (eLpNorm (helmholtzKernel1D κ) (1 - (ENNReal.ofReal s)⁻¹)⁻¹ volume).toReal * Q =
        1 := by
      rw [show (1 - (ENNReal.ofReal s)⁻¹)⁻¹ = ENNReal.ofReal t_r by
          rw [← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub _ (by positivity),
            ← ENNReal.ofReal_inv_of_pos (by linarith [inv_lt_one_of_one_lt₀ hs])]
          dsimp only [t_r]; congr 1; field_simp,
        eLpNorm_helmholtzKernel1D hκ_pos (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
          ht_r_gt1.le) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ t_r),
        show 1 / t_r = (s - 1) / s by dsimp only [t_r]; field_simp,
        show 2 / (t_r * κ) = 2 * ((s - 1) / s) * κ⁻¹ by dsimp only [t_r]; field_simp,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by positivity),
        Real.inv_rpow hκ_pos.le, mul_inv]
      have hne : 2 * s - 1 ≠ 0 := h2s1_pos.ne'
      have hκ_pow : κ ^ (-(2 * s - 1) / s) =
          2 ^ (1 / s) * ((s - 1) / s) ^ (-((s - 1) / s)) * Q⁻¹ := by
        dsimp only [κ]
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hQ_pos.le,
          show -(1 / (2 * s - 1)) * (-(2 * s - 1) / s) = 1 / s by field_simp [hne],
          show (s - 1) / (2 * s - 1) * (-(2 * s - 1) / s) = -((s - 1) / s) by
            rw [show (s - 1) / (2 * s - 1) * (-(2 * s - 1) / s) =
              -((s - 1) / s) * ((2 * s - 1) / (2 * s - 1)) by ring, div_self hne, mul_one],
          show s / (2 * s - 1) * (-(2 * s - 1) / s) = -1 by
            rw [show s / (2 * s - 1) * (-(2 * s - 1) / s) =
              -(s / s) * ((2 * s - 1) / (2 * s - 1)) by ring, div_self hs_pos.ne', div_self hne]
            ring, Real.rpow_neg_one]
      have hκ_comb : κ⁻¹ * (κ ^ ((s - 1) / s))⁻¹ = κ ^ (-(2 * s - 1) / s) := by
        rw [← Real.rpow_neg_one κ, ← Real.rpow_neg hκ_pos.le, ← Real.rpow_add hκ_pos]
        congr 1; field_simp; ring
      rw [show (2 : ℝ)⁻¹ * κ⁻¹ * ((2 : ℝ) ^ ((s - 1) / s) * ((s - 1) / s) ^ ((s - 1) / s) *
            (κ ^ ((s - 1) / s))⁻¹) * Q = (2 : ℝ)⁻¹ * (2 : ℝ) ^ ((s - 1) / s) *
            ((s - 1) / s) ^ ((s - 1) / s) * (κ⁻¹ * (κ ^ ((s - 1) / s))⁻¹) * Q by ring,
          hκ_comb, hκ_pow,
          show (2 : ℝ)⁻¹ * (2 : ℝ) ^ ((s - 1) / s) * ((s - 1) / s) ^ ((s - 1) / s) *
            (2 ^ (1 / s) * ((s - 1) / s) ^ (-((s - 1) / s)) * Q⁻¹) * Q =
            ((2 : ℝ)⁻¹ * (2 : ℝ) ^ ((s - 1) / s) * (2 : ℝ) ^ (1 / s)) *
            (((s - 1) / s) ^ ((s - 1) / s) * ((s - 1) / s) ^ (-((s - 1) / s))) *
            (Q⁻¹ * Q) by ring,
          show (2 : ℝ)⁻¹ * (2 : ℝ) ^ ((s - 1) / s) * (2 : ℝ) ^ (1 / s) = 1 by
            rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
              show (-1 : ℝ) + (s - 1) / s + 1 / s = 0 by field_simp; ring, Real.rpow_zero],
          ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
          inv_mul_cancel₀ hQ_pos.ne']; ring
    have hmain := schrodinger_lower_bound_of_birmanSchwinger hκ_pos hs1 hq hf_ac hf2 hfd2 hK_val.le
    rw [show κ ^ 2 = 2 ^ (-(2 / (2 * s - 1))) * ((s - 1) / s) ^ (2 * (s - 1) / (2 * s - 1)) *
        Q ^ (2 * s / (2 * s - 1)) by
      dsimp only [κ]
      rw [← Real.rpow_natCast, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hQ_pos.le]; push_cast
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg _ (by ring)))
        (congrArg _ (by ring))] at hmain
    simpa only [neg_mul] using hmain

/-- **Sharp Thirring–Davies 1D Schrödinger energy lower bound** for $q \in L^1(\mathbb{R})$:
$-\frac{1}{4}\|q\|_{L^1(\mathbb{R})}^2 \int |f|^2 \le \int (|f'|^2 + q|f|^2)$. -/
theorem schrodinger_energy_lower_bound_one {q : ℝ → ℝ} (hq : MemLp q 1 volume) {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    -(1 / 4) * (eLpNorm q 1 volume).toReal ^ 2 * ∫ x, ‖f x‖ ^ 2 ≤
      ∫ x, (‖deriv f x‖ ^ 2 + q x * ‖f x‖ ^ 2) := by
  set Q : ℝ := (eLpNorm q 1 volume).toReal; have hQ_nn : 0 ≤ Q := ENNReal.toReal_nonneg
  rcases hQ_nn.eq_or_lt with hQ0 | hQ_pos
  · have hq0 : q =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff one_ne_zero).mp <| by
      rw [← ENNReal.ofReal_toReal hq.eLpNorm_ne_top,
        show (eLpNorm q 1 volume).toReal = 0 from hQ0.symm, ENNReal.ofReal_zero]
    rw [← hQ0]; simp only [sq, mul_zero, zero_mul]
    refine integral_nonneg_of_ae (hq0.mono fun x hx ↦ ?_)
    dsimp only; simp only [Pi.zero_apply] at hx; rw [hx, zero_mul, add_zero]; positivity
  · set κ : ℝ := Q / 2; have hκ_pos : 0 < κ := by positivity
    have hK_val : (eLpNorm (helmholtzKernel1D κ) (1 - (1 : ℝ≥0∞)⁻¹)⁻¹ volume).toReal * Q = 1 := by
      rw [show ((1 : ℝ≥0∞) - (1 : ℝ≥0∞)⁻¹)⁻¹ = ⊤ by simp, eLpNorm_helmholtzKernel1D_top hκ_pos,
        ENNReal.toReal_ofReal (by positivity)]; dsimp only [κ]; field_simp [hQ_pos.ne']
    have hmain := schrodinger_lower_bound_of_birmanSchwinger hκ_pos le_rfl hq hf_ac hf2 hfd2
      hK_val.le
    rwa [show -(κ ^ 2) = -(1 / 4) * Q ^ 2 by dsimp only [κ]; ring] at hmain

/-- **Sharp 1D Schrödinger energy lower bound** for $q \in L^\infty(\mathbb{R})$:
$-\|q\|_{L^\infty(\mathbb{R})} \int |f|^2 \le \int (|f'|^2 + q|f|^2)$. -/
theorem schrodinger_energy_lower_bound_top {q : ℝ → ℝ} (hq : MemLp q ⊤ volume) {f : ℝ → ℂ}
    (hf_ac : LocallyAbsolutelyContinuousOn f univ) (hf2 : MemLp f 2 volume)
    (hfd2 : MemLp (deriv f) 2 volume) :
    -(eLpNorm q ⊤ volume).toReal * ∫ x, ‖f x‖ ^ 2 ≤
      ∫ x, (‖deriv f x‖ ^ 2 + q x * ‖f x‖ ^ 2) := by
  have _ := hf_ac; have hf_sq := integrable_norm_sq_of_memLp_two hf2
  have hq_ae : ∀ᵐ x ∂volume, |q x| ≤ (eLpNorm q ⊤ volume).toReal := by
    have hae := ae_le_eLpNormEssSup (f := q) (μ := volume)
    rw [← eLpNorm_exponent_top hq.aestronglyMeasurable] at hae
    exact hae.mono fun x hx ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_toReal hq.eLpNorm_ne_top] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  have hqf : Integrable (fun x ↦ q x * ‖f x‖ ^ 2) volume :=
    (hf_sq.const_mul (eLpNorm q ⊤ volume).toReal).mono'
      (hq.aestronglyMeasurable.mul hf_sq.aestronglyMeasurable) (hq_ae.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono_ae (hf_sq.const_mul _) ((integrable_norm_sq_of_memLp_two hfd2).add hqf)
    (hq_ae.mono fun x hx ↦ ?_)
  have hq_ge : -(eLpNorm q ⊤ volume).toReal ≤ q x := by linarith [(abs_le.mp hx).1]
  nlinarith [sq_nonneg ‖deriv f x‖, sq_nonneg ‖f x‖]

end ThirringDavies
end MeasureTheory
