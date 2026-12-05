module

public import PaperLib.Analysis.FractionalEvolution.HelmholtzKernel
public import Mathlib.Basic.Real.Sign

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Camassa–Holm Helmholtz Kernel and Resolvent Calculus

Whole-line Green's kernel `g(x) = \tfrac{1}{2} e^{-|x|}` and derivative kernel
`\partial_x g(x) = -\tfrac{1}{2}\mathrm{sgn}(x) e^{-|x|}` for `\Lambda^2 = 1 - \partial_x^2` on
`\mathbb{R}`, convolution operators `\Lambda^{-2}` and `\partial_x \Lambda^{-2}`, half-line
splittings, `L^1`/`L^2`/`L^p`/`L^\infty` bounds, decay at `\pm\infty`, `C^1` calculus, positivity
rigidity, and explicit exponential profiles.

## Main declarations

* `CamassaHolm.helmholtzGreen`, `CamassaHolm.helmholtzDerivKernel`, `CamassaHolm.helmholtzInv`,
  `CamassaHolm.helmholtzDerivInv`: 1D Helmholtz kernels, resolvents, and half-line splittings.
* `CamassaHolm.eLpNorm_helmholtzInv_le`, `CamassaHolm.integral_sq_helmholtzInv_le`,
  `CamassaHolm.hasDerivAt_helmholtzDerivInv`, `CamassaHolm.helmholtzInv_eq_zero_iff`,
  `CamassaHolm.helmholtzInv_exp_neg_mul_abs`: `L^p`/`L^\infty` bounds, `C^1` inversion calculus,
  positivity rigidity, and exponential evaluations.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

namespace CamassaHolm

/-- The whole-line Green's kernel `g(x) = exp (-|x|) / 2` for `(1 - ∂ₓ²)⁻¹` on `ℝ`. -/
def helmholtzGreen (x : ℝ) : ℝ := Real.exp (-|x|) / 2

theorem helmholtzGreen_def (x : ℝ) : helmholtzGreen x = Real.exp (-|x|) / 2 := by rfl

@[simp] theorem helmholtzGreen_zero : helmholtzGreen 0 = 1 / 2 := by simp [helmholtzGreen_def]

@[simp] theorem helmholtzGreen_neg (x : ℝ) : helmholtzGreen (-x) = helmholtzGreen x := by
  simp [helmholtzGreen_def]

theorem helmholtzGreen_pos (x : ℝ) : 0 < helmholtzGreen x := by
  rw [helmholtzGreen_def]; positivity

theorem helmholtzGreen_nonneg (x : ℝ) : 0 ≤ helmholtzGreen x := (helmholtzGreen_pos x).le

theorem helmholtzGreen_le_half (x : ℝ) : helmholtzGreen x ≤ 1 / 2 := by
  rw [helmholtzGreen_def]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))]

theorem continuous_helmholtzGreen : Continuous helmholtzGreen := by
  rw [funext helmholtzGreen_def]; fun_prop

theorem integrable_helmholtzGreen : Integrable helmholtzGreen volume :=
  ((TauCeti.integrable_exp_neg_mul_abs one_pos).div_const 2).congr
    (.of_forall fun x ↦ by simp [helmholtzGreen_def])

theorem integral_helmholtzGreen : ∫ x : ℝ, helmholtzGreen x = 1 := by
  have heq : (∫ x : ℝ, helmholtzGreen x) = (∫ x : ℝ, Real.exp (-(1 * |x|))) / 2 := by
    rw [← integral_div]; exact integral_congr_ae (.of_forall fun x ↦ by simp [helmholtzGreen_def])
  rw [heq, TauCeti.integral_exp_neg_mul_abs one_pos]; norm_num

theorem integral_abs_helmholtzGreen : ∫ x : ℝ, |helmholtzGreen x| = 1 := by
  rw [integral_congr_ae (.of_forall fun x ↦ abs_of_nonneg (helmholtzGreen_nonneg x)),
    integral_helmholtzGreen]

theorem helmholtzGreen_sub_eq_lineHelmholtzKernel (x y : ℝ) :
    helmholtzGreen (x - y) = FractionalEvolution.lineHelmholtzKernel 1 x y := by
  rw [helmholtzGreen_def, FractionalEvolution.lineHelmholtzKernel_def, Real.sqrt_one,
    neg_one_mul, mul_one]

/-- Spatial derivative kernel `∂ₓg(x) = -sgn(x) * exp (-|x|) / 2` of `helmholtzGreen`. -/
def helmholtzDerivKernel (x : ℝ) : ℝ := -(Real.sign x) * Real.exp (-|x|) / 2

theorem helmholtzDerivKernel_def (x : ℝ) :
    helmholtzDerivKernel x = -(Real.sign x) * Real.exp (-|x|) / 2 := by rfl

@[simp] theorem helmholtzDerivKernel_zero : helmholtzDerivKernel 0 = 0 := by
  simp [helmholtzDerivKernel_def]

@[simp] theorem helmholtzDerivKernel_neg (x : ℝ) :
    helmholtzDerivKernel (-x) = -helmholtzDerivKernel x := by
  rw [helmholtzDerivKernel_def, helmholtzDerivKernel_def, Real.sign_neg, abs_neg]; ring

theorem helmholtzDerivKernel_of_pos {x : ℝ} (hx : 0 < x) :
    helmholtzDerivKernel x = -Real.exp (-x) / 2 := by
  rw [helmholtzDerivKernel_def, Real.sign_of_pos hx, abs_of_pos hx]; ring

theorem helmholtzDerivKernel_of_neg {x : ℝ} (hx : x < 0) :
    helmholtzDerivKernel x = Real.exp x / 2 := by
  rw [helmholtzDerivKernel_def, Real.sign_of_neg hx, abs_of_neg hx]; simp only [neg_neg]; ring

theorem abs_helmholtzDerivKernel_eq_helmholtzGreen {x : ℝ} (hx : x ≠ 0) :
    |helmholtzDerivKernel x| = helmholtzGreen x := by
  rw [helmholtzDerivKernel_def, helmholtzGreen_def]
  rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs <;>
    · rw [hs, abs_div, abs_mul]; simp [abs_of_pos (Real.exp_pos _)]

theorem abs_helmholtzDerivKernel_le_helmholtzGreen (x : ℝ) :
    |helmholtzDerivKernel x| ≤ helmholtzGreen x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  exact (abs_helmholtzDerivKernel_eq_helmholtzGreen hx).le

private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign; exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma measurable_helmholtzDerivKernel : Measurable helmholtzDerivKernel := by
  rw [funext helmholtzDerivKernel_def]
  exact (measurable_real_sign.neg.mul
    (Real.continuous_exp.comp continuous_abs.neg).measurable).div_const 2

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

theorem integrable_helmholtzDerivKernel : Integrable helmholtzDerivKernel volume :=
  integrable_helmholtzGreen.mono' measurable_helmholtzDerivKernel.aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_helmholtzDerivKernel_le_helmholtzGreen x)

theorem integral_helmholtzDerivKernel : ∫ x : ℝ, helmholtzDerivKernel x = 0 := by
  have hodd : ∫ x : ℝ, helmholtzDerivKernel (-x) = -(∫ x : ℝ, helmholtzDerivKernel x) := by
    simp_rw [helmholtzDerivKernel_neg, integral_neg]
  rw [integral_neg_eq_self helmholtzDerivKernel volume] at hodd; linarith

theorem integral_abs_helmholtzDerivKernel : ∫ x : ℝ, |helmholtzDerivKernel x| = 1 := by
  rw [integral_congr_ae (ae_ne_zero_real.mono fun _ hx ↦
    abs_helmholtzDerivKernel_eq_helmholtzGreen hx), integral_helmholtzGreen]

/-- The 1D Helmholtz resolvent operator `Λ⁻² f(x) = ∫ y, helmholtzGreen (x - y) * f y`. -/
def helmholtzInv (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, helmholtzGreen (x - y) * f y

theorem helmholtzInv_def (f : ℝ → ℝ) (x : ℝ) :
    helmholtzInv f x = ∫ y : ℝ, helmholtzGreen (x - y) * f y := by rfl

@[simp] theorem helmholtzInv_zero (x : ℝ) : helmholtzInv (fun _ ↦ 0) x = 0 := by
  simp [helmholtzInv_def]

theorem helmholtzInv_eq_lineHelmholtzResolvent (f : ℝ → ℝ) (x : ℝ) :
    helmholtzInv f x = FractionalEvolution.lineHelmholtzResolvent 1 f x := by
  rw [helmholtzInv_def, FractionalEvolution.lineHelmholtzResolvent_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [helmholtzGreen_sub_eq_lineHelmholtzKernel])

/-- Differentiated 1D Helmholtz resolvent `∂ₓΛ⁻² f(x)` via `helmholtzDerivKernel`. -/
def helmholtzDerivInv (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, helmholtzDerivKernel (x - y) * f y

theorem helmholtzDerivInv_def (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivInv f x = ∫ y : ℝ, helmholtzDerivKernel (x - y) * f y := by rfl

@[simp] theorem helmholtzDerivInv_zero (x : ℝ) : helmholtzDerivInv (fun _ ↦ 0) x = 0 := by
  simp [helmholtzDerivInv_def]

private lemma integrable_kernel_mul_l1 {K f : ℝ → ℝ} (hKm : AEStronglyMeasurable K volume)
    (hKb : ∀ z, |K z| ≤ helmholtzGreen z) (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ K (x - y) * f y) volume := by
  refine (hf.norm.const_mul (1 / 2)).mono' ((hKm.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
    hf.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hKb _).trans (helmholtzGreen_le_half _)) (abs_nonneg _)

private lemma integrable_kernel_mul_bdd {K f : ℝ → ℝ} (hKm : AEStronglyMeasurable K volume)
    (hKb : ∀ z, |K z| ≤ helmholtzGreen z) {M : ℝ} (hfm : AEStronglyMeasurable f volume)
    (hfb : ∀ y, |f y| ≤ M) (x : ℝ) : Integrable (fun y : ℝ ↦ K (x - y) * f y) volume := by
  refine ((integrable_helmholtzGreen.comp_sub_left x).mul_const M).mono'
    ((hKm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul hfm)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hKb _) (hfb y) (abs_nonneg _) (helmholtzGreen_nonneg _)

private lemma kernel_conv_smul (K : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (∫ y : ℝ, K (x - y) * (c * f y)) = c * ∫ y : ℝ, K (x - y) * f y := by
  rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y ↦ by ring)

private lemma kernel_conv_comp_sub (K f : ℝ → ℝ) (a x : ℝ) :
    (∫ y : ℝ, K (x - y) * f (y - a)) = ∫ y : ℝ, K (x - a - y) * f y := by
  rw [← integral_sub_right_eq_self (fun z : ℝ ↦ K (x - a - z) * f z) a]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [show x - a - (y - a) = x - y by ring])

theorem helmholtzInv_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    helmholtzInv (fun y ↦ c * f y) x = c * helmholtzInv f x := by
  rw [helmholtzInv_def, helmholtzInv_def]; exact kernel_conv_smul helmholtzGreen c f x

theorem helmholtzInv_neg (f : ℝ → ℝ) (x : ℝ) :
    helmholtzInv (fun y ↦ -f y) x = -helmholtzInv f x := by simpa using helmholtzInv_smul (-1) f x

theorem helmholtzInv_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    helmholtzInv (fun y ↦ f (-y)) x = helmholtzInv f (-x) := by
  rw [helmholtzInv_def,
    ← integral_neg_eq_self (fun y : ℝ ↦ helmholtzGreen (x - y) * f (-y)) volume, helmholtzInv_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [neg_neg, show x - -y = -((-x) - y) by ring, helmholtzGreen_neg])

theorem helmholtzInv_comp_sub (f : ℝ → ℝ) (a x : ℝ) :
    helmholtzInv (fun y ↦ f (y - a)) x = helmholtzInv f (x - a) := by
  rw [helmholtzInv_def, helmholtzInv_def]; exact kernel_conv_comp_sub helmholtzGreen f a x

theorem helmholtzDerivInv_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivInv (fun y ↦ c * f y) x = c * helmholtzDerivInv f x := by
  rw [helmholtzDerivInv_def, helmholtzDerivInv_def]
  exact kernel_conv_smul helmholtzDerivKernel c f x

theorem helmholtzDerivInv_neg (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivInv (fun y ↦ -f y) x = -helmholtzDerivInv f x := by
  simpa using helmholtzDerivInv_smul (-1) f x

theorem helmholtzDerivInv_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    helmholtzDerivInv (fun y ↦ f (-y)) x = -helmholtzDerivInv f (-x) := by
  rw [helmholtzDerivInv_def,
    ← integral_neg_eq_self (fun y : ℝ ↦ helmholtzDerivKernel (x - y) * f (-y)) volume,
    helmholtzDerivInv_def, ← integral_neg]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only
    rw [neg_neg, show x - -y = -((-x) - y) by ring, helmholtzDerivKernel_neg, neg_mul])

theorem helmholtzDerivInv_comp_sub (f : ℝ → ℝ) (a x : ℝ) :
    helmholtzDerivInv (fun y ↦ f (y - a)) x = helmholtzDerivInv f (x - a) := by
  rw [helmholtzDerivInv_def, helmholtzDerivInv_def]
  exact kernel_conv_comp_sub helmholtzDerivKernel f a x

theorem integrable_helmholtzGreen_mul {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ helmholtzGreen (x - y) * f y) volume :=
  integrable_kernel_mul_l1 continuous_helmholtzGreen.aestronglyMeasurable
    (fun z ↦ (abs_of_nonneg (helmholtzGreen_nonneg z)).le) hf x

theorem integrable_helmholtzDerivKernel_mul {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ helmholtzDerivKernel (x - y) * f y) volume :=
  integrable_kernel_mul_l1 measurable_helmholtzDerivKernel.aestronglyMeasurable
    abs_helmholtzDerivKernel_le_helmholtzGreen hf x

theorem integrable_helmholtzGreen_mul_of_bdd {M : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ helmholtzGreen (x - y) * f y) volume :=
  integrable_kernel_mul_bdd continuous_helmholtzGreen.aestronglyMeasurable
    (fun z ↦ (abs_of_nonneg (helmholtzGreen_nonneg z)).le) hf_meas hf_bdd x

theorem integrable_helmholtzDerivKernel_mul_of_bdd {M : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ helmholtzDerivKernel (x - y) * f y) volume :=
  integrable_kernel_mul_bdd measurable_helmholtzDerivKernel.aestronglyMeasurable
    abs_helmholtzDerivKernel_le_helmholtzGreen hf_meas hf_bdd x

private lemma kernel_conv_add {K f g : ℝ → ℝ} (x : ℝ)
    (hf : Integrable (fun y ↦ K (x - y) * f y) volume)
    (hg : Integrable (fun y ↦ K (x - y) * g y) volume) :
    (∫ y : ℝ, K (x - y) * (f y + g y)) =
      (∫ y : ℝ, K (x - y) * f y) + ∫ y : ℝ, K (x - y) * g y := by
  rw [← integral_add hf hg]; exact integral_congr_ae (.of_forall fun y ↦ mul_add _ _ _)

theorem helmholtzInv_add {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (x : ℝ) : helmholtzInv (fun y ↦ f y + g y) x = helmholtzInv f x + helmholtzInv g x := by
  rw [helmholtzInv_def, helmholtzInv_def, helmholtzInv_def]
  exact kernel_conv_add x (integrable_helmholtzGreen_mul hf x)
    (integrable_helmholtzGreen_mul hg x)

theorem helmholtzInv_sub {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (x : ℝ) : helmholtzInv (fun y ↦ f y - g y) x = helmholtzInv f x - helmholtzInv g x := by
  simpa only [sub_eq_add_neg, helmholtzInv_neg] using
    helmholtzInv_add (g := fun y ↦ -g y) hf hg.neg x

theorem helmholtzDerivInv_add {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (x : ℝ) :
    helmholtzDerivInv (fun y ↦ f y + g y) x = helmholtzDerivInv f x + helmholtzDerivInv g x := by
  rw [helmholtzDerivInv_def, helmholtzDerivInv_def, helmholtzDerivInv_def]
  exact kernel_conv_add x (integrable_helmholtzDerivKernel_mul hf x)
    (integrable_helmholtzDerivKernel_mul hg x)

theorem helmholtzDerivInv_sub {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (x : ℝ) :
    helmholtzDerivInv (fun y ↦ f y - g y) x = helmholtzDerivInv f x - helmholtzDerivInv g x := by
  simpa only [sub_eq_add_neg, helmholtzDerivInv_neg] using
    helmholtzDerivInv_add (g := fun y ↦ -g y) hf hg.neg x

theorem integrableOn_exp_mul_Iic {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp y * f y) (Iic x) volume := by
  refine (hf.norm.const_mul (Real.exp x)).integrableOn.mono'
    ((Real.continuous_exp.aestronglyMeasurable.mul hf.aestronglyMeasurable).restrict)
    (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (abs_nonneg _)

theorem integrableOn_exp_neg_mul_Ici {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * f y) (Ici x) volume := by
  refine (hf.norm.const_mul (Real.exp (-x))).integrableOn.mono'
    (((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).restrict)
    (ae_restrict_of_forall_mem measurableSet_Ici fun y (hy : x ≤ y) ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-y)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hy)) (abs_nonneg _)

theorem integrableOn_exp_neg_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * f y) (Ioi x) volume :=
  (integrableOn_exp_neg_mul_Ici hf x).mono_set Ioi_subset_Ici_self

/-- Split half-line integral representations of `helmholtzInv` and `helmholtzDerivInv`. -/
theorem helmholtzInv_eq_split {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    helmholtzInv f x = Real.exp (-x) / 2 * (∫ y in Iic x, Real.exp y * f y) +
      Real.exp x / 2 * (∫ y in Ioi x, Real.exp (-y) * f y) := by
  have hint := integrable_helmholtzGreen_mul hf x
  rw [helmholtzInv_def, ← intervalIntegral.integral_Iic_add_Ioi
    (hint.integrableOn (s := Iic x)) (hint.integrableOn (s := Ioi x))]
  congr 1 <;> rw [← integral_const_mul]
  · exact setIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ x) ↦ by
      rw [helmholtzGreen_def, abs_of_nonneg (sub_nonneg.mpr hy),
        show -(x - y) = -x + y by ring, Real.exp_add]; ring
  · exact setIntegral_congr_fun measurableSet_Ioi fun y (hy : x < y) ↦ by
      rw [helmholtzGreen_def, abs_of_neg (sub_neg.mpr hy),
        show - -(x - y) = x + -y by ring, Real.exp_add]; ring

theorem helmholtzInv_eq_split_Ici {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    helmholtzInv f x = Real.exp (-x) / 2 * (∫ y in Iic x, Real.exp y * f y) +
      Real.exp x / 2 * (∫ y in Ici x, Real.exp (-y) * f y) := by
  rw [helmholtzInv_eq_split hf x, integral_Ici_eq_integral_Ioi]

theorem helmholtzDerivInv_eq_split {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    helmholtzDerivInv f x = -(Real.exp (-x) / 2) * (∫ y in Iic x, Real.exp y * f y) +
      Real.exp x / 2 * (∫ y in Ioi x, Real.exp (-y) * f y) := by
  have hint := integrable_helmholtzDerivKernel_mul hf x
  rw [helmholtzDerivInv_def, ← intervalIntegral.integral_Iic_add_Ioi
    (hint.integrableOn (s := Iic x)) (hint.integrableOn (s := Ioi x))]
  congr 1
  · rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iio fun y (hy : y < x) ↦ by
      rw [helmholtzDerivKernel_of_pos (sub_pos.mpr hy),
        show -(x - y) = -x + y by ring, Real.exp_add]; ring
  · rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y (hy : x < y) ↦ by
      rw [helmholtzDerivKernel_of_neg (sub_neg.mpr hy), show x - y = x + -y by ring,
        Real.exp_add]; ring

theorem helmholtzDerivInv_eq_split_Ici {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    helmholtzDerivInv f x = -(Real.exp (-x) / 2) * (∫ y in Iic x, Real.exp y * f y) +
      Real.exp x / 2 * (∫ y in Ici x, Real.exp (-y) * f y) := by
  rw [helmholtzDerivInv_eq_split hf x, integral_Ici_eq_integral_Ioi]

private lemma abs_kernel_conv_le {K f : ℝ → ℝ} (hKm : AEStronglyMeasurable K volume)
    (hKb : ∀ z, |K z| ≤ helmholtzGreen z) (hf : Integrable f volume) (x : ℝ) :
    |∫ y : ℝ, K (x - y) * f y| ≤ helmholtzInv (fun y ↦ |f y|) x := by
  rw [helmholtzInv_def]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_kernel_mul_l1 hKm hKb hf x).abs (integrable_helmholtzGreen_mul hf.abs x)
    fun y ↦ ?_)
  dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKb _) (abs_nonneg _)

theorem abs_helmholtzInv_le_helmholtzInv_abs {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |helmholtzInv f x| ≤ helmholtzInv (fun y ↦ |f y|) x := by
  rw [helmholtzInv_def]; exact abs_kernel_conv_le continuous_helmholtzGreen.aestronglyMeasurable
    (fun z ↦ (abs_of_nonneg (helmholtzGreen_nonneg z)).le) hf x

theorem abs_helmholtzDerivInv_le_helmholtzInv_abs {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |helmholtzDerivInv f x| ≤ helmholtzInv (fun y ↦ |f y|) x := by
  rw [helmholtzDerivInv_def]; exact abs_kernel_conv_le
    measurable_helmholtzDerivKernel.aestronglyMeasurable
    abs_helmholtzDerivKernel_le_helmholtzGreen hf x

/-- Uniform `L¹ → L∞` and `L∞ → L∞` bounds for `helmholtzInv` and `helmholtzDerivInv`. -/
theorem abs_helmholtzInv_le_half_integral_abs {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |helmholtzInv f x| ≤ (∫ y : ℝ, |f y|) / 2 := by
  refine (abs_helmholtzInv_le_helmholtzInv_abs hf x).trans ?_
  rw [helmholtzInv_def, ← integral_div]
  exact integral_mono (integrable_helmholtzGreen_mul hf.abs x) (hf.abs.div_const 2) fun y ↦ by
    dsimp only; linarith [mul_le_mul_of_nonneg_right (helmholtzGreen_le_half (x - y))
      (abs_nonneg (f y))]

theorem abs_helmholtzDerivInv_le_half_integral_abs {f : ℝ → ℝ} (hf : Integrable f volume)
    (x : ℝ) : |helmholtzDerivInv f x| ≤ (∫ y : ℝ, |f y|) / 2 := by
  refine (abs_helmholtzDerivInv_le_helmholtzInv_abs hf x).trans
    ((le_abs_self _).trans ((abs_helmholtzInv_le_half_integral_abs hf.abs x).trans_eq ?_))
  congr 1; exact integral_congr_ae (.of_forall fun y ↦ abs_abs (f y))

theorem abs_helmholtzInv_le_of_bdd {M : ℝ} {f : ℝ → ℝ} (hf : ∀ y, |f y| ≤ M) (x : ℝ) :
    |helmholtzInv f x| ≤ M := by
  rw [helmholtzInv_eq_lineHelmholtzResolvent]
  simpa only [inv_one, one_mul] using
    FractionalEvolution.abs_lineHelmholtzResolvent_le one_pos hf x

theorem abs_helmholtzDerivInv_le_of_bdd {M : ℝ} {f : ℝ → ℝ} (hf : ∀ y, |f y| ≤ M) (x : ℝ) :
    |helmholtzDerivInv f x| ≤ M := by
  rw [helmholtzDerivInv_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_helmholtzGreen.comp_sub_left x).mul_const M)
    (.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_helmholtzDerivKernel_le_helmholtzGreen _) (hf y) (abs_nonneg _)
      (helmholtzGreen_nonneg _)
  · rw [integral_mul_const, integral_sub_left_eq_self helmholtzGreen volume x,
      integral_helmholtzGreen, one_mul]

private lemma integrable_prod_helmholtzGreen_mul {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ helmholtzGreen (p.1 - p.2) * f p.2) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ helmholtzGreen (p.2 - p.1) * f p.1)
      (volume.prod volume) :=
    ((continuous_helmholtzGreen.comp
      (continuous_snd.sub continuous_fst)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_fst)
  refine ((integrable_prod_iff hmeas).mpr ⟨.of_forall fun y ↦
    (integrable_helmholtzGreen.comp_sub_right y).mul_const (f y), ?_⟩).swap
  refine hf.abs.congr (.of_forall fun y ↦ ?_)
  have heq : (∫ x : ℝ, ‖helmholtzGreen (x - y) * f y‖) =
      ∫ x : ℝ, helmholtzGreen (x - y) * |f y| := integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzGreen_nonneg _)])
  dsimp only; rw [eq_comm, heq, integral_mul_const, integral_sub_right_eq_self helmholtzGreen y,
    integral_helmholtzGreen, one_mul]

private lemma integrable_prod_helmholtzDerivKernel_mul {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ helmholtzDerivKernel (p.1 - p.2) * f p.2)
      (volume.prod volume) := by
  refine (integrable_prod_helmholtzGreen_mul hf.abs).mono' (((measurable_helmholtzDerivKernel.comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
    (hf.aestronglyMeasurable.comp_snd)) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_helmholtzDerivKernel_le_helmholtzGreen _) (abs_nonneg _)

/-- `L¹` boundedness, total mass preservation, and zero mean of `helmholtzInv` and
`helmholtzDerivInv`. -/
theorem integrable_helmholtzInv {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (helmholtzInv f) volume :=
  (integrable_prod_helmholtzGreen_mul hf).integral_prod_left

theorem integral_helmholtzInv {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, helmholtzInv f x = ∫ y : ℝ, f y := by
  simp_rw [helmholtzInv_def]; rw [integral_integral_swap (integrable_prod_helmholtzGreen_mul hf)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [integral_mul_const, integral_sub_right_eq_self helmholtzGreen y,
      integral_helmholtzGreen, one_mul])

theorem integral_abs_helmholtzInv_le {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, |helmholtzInv f x| ≤ ∫ y : ℝ, |f y| :=
  (integral_mono (integrable_helmholtzInv hf).abs (integrable_helmholtzInv hf.abs)
    (abs_helmholtzInv_le_helmholtzInv_abs hf)).trans_eq (integral_helmholtzInv hf.abs)

theorem integrable_helmholtzDerivInv {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (helmholtzDerivInv f) volume :=
  (integrable_prod_helmholtzDerivKernel_mul hf).integral_prod_left

theorem integral_abs_helmholtzDerivInv_le {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, |helmholtzDerivInv f x| ≤ ∫ y : ℝ, |f y| :=
  (integral_mono (integrable_helmholtzDerivInv hf).abs (integrable_helmholtzInv hf.abs)
    (abs_helmholtzDerivInv_le_helmholtzInv_abs hf)).trans_eq (integral_helmholtzInv hf.abs)

theorem integral_helmholtzDerivInv_eq_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, helmholtzDerivInv f x = 0 := by
  simp_rw [helmholtzDerivInv_def]
  rw [integral_integral_swap (integrable_prod_helmholtzDerivKernel_mul hf)]
  have hzero : ∀ y : ℝ, (∫ x : ℝ, helmholtzDerivKernel (x - y) * f y) = 0 := fun y ↦ by
    rw [integral_mul_const, integral_sub_right_eq_self helmholtzDerivKernel y,
      integral_helmholtzDerivKernel, zero_mul]
  simp_rw [hzero, integral_zero]

private lemma kernel_conv_eq (k f : ℝ → ℝ) :
    (fun x ↦ ∫ y : ℝ, k (x - y) * f y) = k ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f :=
  funext fun x ↦ by
    rw [convolution_def]; simpa only [ContinuousLinearMap.mul_apply', sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y : ℝ ↦ k (x - y) * f y) volume x).symm

private lemma lintegral_enorm_helmholtzGreen : ∫⁻ x : ℝ, ‖helmholtzGreen x‖ₑ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal integrable_helmholtzGreen
    (.of_forall helmholtzGreen_nonneg)
  rw [integral_helmholtzGreen, ENNReal.ofReal_one] at h
  exact (lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (helmholtzGreen_nonneg x)]).trans h.symm

private lemma eLpNorm_conv_le_one {k f : ℝ → ℝ} (hk_meas : AEStronglyMeasurable k volume)
    (hk_one : ∫⁻ x : ℝ, ‖k x‖ₑ = 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p volume ≤ eLpNorm f p volume := by
  have hle := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hk_meas hf hp
  rwa [ContinuousLinearMap.opENorm_mul, eLpNorm_one_eq_lintegral_eNorm hk_meas, hk_one,
    one_mul, one_mul] at hle

theorem aestronglyMeasurable_helmholtzInv {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (helmholtzInv f) volume := by
  rw [funext (helmholtzInv_def f), kernel_conv_eq]
  exact continuous_helmholtzGreen.aestronglyMeasurable.convolution _ hf

theorem aestronglyMeasurable_helmholtzDerivInv {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (helmholtzDerivInv f) volume := by
  rw [funext (helmholtzDerivInv_def f), kernel_conv_eq]
  exact measurable_helmholtzDerivKernel.aestronglyMeasurable.convolution _ hf

/-- Young `Lᵖ` (`1 ≤ p ≤ ∞`) and `L²` contraction bounds for `helmholtzInv` and
`helmholtzDerivInv`. -/
theorem eLpNorm_helmholtzInv_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (helmholtzInv f) p volume ≤ eLpNorm f p volume := by
  rw [funext (helmholtzInv_def f), kernel_conv_eq]
  exact eLpNorm_conv_le_one continuous_helmholtzGreen.aestronglyMeasurable
    lintegral_enorm_helmholtzGreen hp hf

theorem memLp_helmholtzInv {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : MemLp f p volume) :
    MemLp (helmholtzInv f) p volume :=
  (eLpNorm_helmholtzInv_le hp hf.aestronglyMeasurable).trans_lt hf

theorem eLpNorm_helmholtzDerivInv_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (helmholtzDerivInv f) p volume ≤ eLpNorm f p volume := by
  have hk_one : ∫⁻ x : ℝ, ‖helmholtzDerivKernel x‖ₑ = 1 :=
    (lintegral_congr_ae (ae_ne_zero_real.mono fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_helmholtzDerivKernel_eq_helmholtzGreen hx,
        abs_of_nonneg (helmholtzGreen_nonneg x)])).trans lintegral_enorm_helmholtzGreen
  rw [funext (helmholtzDerivInv_def f), kernel_conv_eq]
  exact eLpNorm_conv_le_one measurable_helmholtzDerivKernel.aestronglyMeasurable hk_one hp hf

theorem memLp_helmholtzDerivInv {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : MemLp f p volume) :
    MemLp (helmholtzDerivInv f) p volume :=
  (eLpNorm_helmholtzDerivInv_le hp hf.aestronglyMeasurable).trans_lt hf

private lemma integral_sq_le_of_eLpNorm_two_le {g f : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hf : MemLp f 2 volume) (hle : eLpNorm g 2 volume ≤ eLpNorm f 2 volume) :
    ∫ x : ℝ, (g x) ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 := by
  have hsq : ∀ {u : ℝ → ℝ}, MemLp u 2 volume →
      ENNReal.ofReal (∫ x : ℝ, (u x) ^ 2) = eLpNorm u 2 volume ^ 2 := fun {u} hu ↦ by
    have hlt := ofReal_integral_eq_lintegral_ofReal hu.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      ENNReal.rpow_one, hlt]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _), hsq hg, hsq hf]
  exact pow_le_pow_left' hle 2

theorem integral_sq_helmholtzInv_le {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ∫ x : ℝ, (helmholtzInv f x) ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 :=
  integral_sq_le_of_eLpNorm_two_le (memLp_helmholtzInv one_le_two hf) hf
    (eLpNorm_helmholtzInv_le one_le_two hf.aestronglyMeasurable)

theorem integral_sq_helmholtzDerivInv_le {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ∫ x : ℝ, (helmholtzDerivInv f x) ^ 2 ≤ ∫ x : ℝ, (f x) ^ 2 :=
  integral_sq_le_of_eLpNorm_two_le (memLp_helmholtzDerivInv one_le_two hf) hf
    (eLpNorm_helmholtzDerivInv_le one_le_two hf.aestronglyMeasurable)

/-- Vanishing at `±∞` of `helmholtzInv f` and `helmholtzDerivInv f` for `f ∈ L¹(ℝ)`. -/
theorem tendsto_helmholtzInv_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (helmholtzInv f) atTop (𝓝 0) := by
  rw [funext (helmholtzInv_def f), show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) from by simp]
  refine tendsto_integral_filter_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ))
    (fun y : ℝ ↦ |f y|)
    (.of_forall fun x ↦ (integrable_helmholtzGreen_mul hf x).aestronglyMeasurable)
    (.of_forall fun x ↦ .of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzGreen_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((helmholtzGreen_le_half _).trans (by norm_num)))
    hf.abs (.of_forall fun y ↦ ?_)
  have htop : Tendsto (fun x : ℝ ↦ |x - y|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)
  have hlim : Tendsto (fun x : ℝ ↦ helmholtzGreen (x - y)) atTop (𝓝 0) := by
    rw [show (fun x : ℝ ↦ helmholtzGreen (x - y)) = fun x ↦ Real.exp (-|x - y|) / 2 from
      funext fun x ↦ helmholtzGreen_def (x - y)]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)).div_const 2
  simpa using hlim.mul_const (f y)

theorem tendsto_helmholtzInv_atBot {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (helmholtzInv f) atBot (𝓝 0) := by
  rw [show helmholtzInv f = fun x : ℝ ↦ helmholtzInv (fun y ↦ f (-y)) (-x) from
    funext fun x ↦ by rw [helmholtzInv_comp_neg, neg_neg]]
  exact (tendsto_helmholtzInv_atTop hf.comp_neg).comp tendsto_neg_atBot_atTop

theorem tendsto_helmholtzDerivInv_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (helmholtzDerivInv f) atTop (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_helmholtzDerivInv_le_helmholtzInv_abs hf x)
    (tendsto_helmholtzInv_atTop hf.abs)

theorem tendsto_helmholtzDerivInv_atBot {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (helmholtzDerivInv f) atBot (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_helmholtzDerivInv_le_helmholtzInv_abs hf x)
    (tendsto_helmholtzInv_atBot hf.abs)

private lemma hasDerivAt_split_combo {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume)
    (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (Real.exp (-t) / 2) * (∫ y in Iic t, Real.exp y * f y) +
        Real.exp t / 2 * (∫ y in Ioi t, Real.exp (-y) * f y))
      (-(c * (Real.exp (-x) / 2)) * (∫ y in Iic x, Real.exp y * f y) +
        Real.exp x / 2 * (∫ y in Ioi x, Real.exp (-y) * f y) + (c - 1) / 2 * f x) x := by
  have hd_left : HasDerivAt (fun t : ℝ ↦ ∫ y in Iic t, Real.exp y * f y)
      (Real.exp x * f x) x := by
    let g : ℝ → ℝ := fun y ↦ Real.exp y * f y
    have hgc : Continuous g := Real.continuous_exp.mul hcont
    rw [show (fun t : ℝ ↦ ∫ y in Iic t, g y) =
        fun t : ℝ ↦ (∫ y in Iic 0, g y) + ∫ y in (0 : ℝ)..t, g y from funext fun t ↦ by
      linarith [intervalIntegral.integral_Iic_sub_Iic (integrableOn_exp_mul_Iic hf 0)
        (integrableOn_exp_mul_Iic hf t)]]
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 x)
      (hgc.stronglyMeasurableAtFilter volume (𝓝 x)) hgc.continuousAt).const_add _
  have hd_right : HasDerivAt (fun t : ℝ ↦ ∫ y in Ioi t, Real.exp (-y) * f y)
      (-(Real.exp (-x) * f x)) x := by
    let g : ℝ → ℝ := fun y ↦ Real.exp (-y) * f y
    have hgc : Continuous g := (Real.continuous_exp.comp continuous_neg).mul hcont
    rw [show (fun t : ℝ ↦ ∫ y in Ioi t, g y) =
        fun t : ℝ ↦ (∫ y in Ioi 0, g y) - ∫ y in (0 : ℝ)..t, g y from funext fun t ↦ by
      linarith [intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_exp_neg_mul_Ioi hf 0)
        (integrableOn_exp_neg_mul_Ioi hf t)]]
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 x)
      (hgc.stronglyMeasurableAtFilter volume (𝓝 x)) hgc.continuousAt).const_sub _
  have he₁ : HasDerivAt (fun t : ℝ ↦ c * (Real.exp (-t) / 2)) (-(c * (Real.exp (-x) / 2))) x :=
    ((((hasDerivAt_id x).neg.exp).div_const 2).const_mul c).congr_deriv
      (by dsimp only [id, Pi.neg_apply]; ring)
  have he₂ : HasDerivAt (fun t : ℝ ↦ Real.exp t / 2) (Real.exp x / 2) x :=
    (Real.hasDerivAt_exp x).div_const 2
  refine ((he₁.mul hd_left).add (he₂.mul hd_right)).congr_deriv ?_
  have hc : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (c - 1) / 2 * f x * hc

/-- Classical `C¹` differentiation and inversion identities for `helmholtzInv` and
`helmholtzDerivInv`. -/
theorem hasDerivAt_helmholtzInv {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume)
    (x : ℝ) : HasDerivAt (helmholtzInv f) (helmholtzDerivInv f x) x := by
  have hd := hasDerivAt_split_combo hcont hf 1 x
  simp only [one_mul, sub_self, zero_div, zero_mul, add_zero] at hd
  simpa only [← helmholtzInv_eq_split hf, ← helmholtzDerivInv_eq_split hf] using hd

theorem hasDerivAt_helmholtzDerivInv {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume)
    (x : ℝ) : HasDerivAt (helmholtzDerivInv f) (helmholtzInv f x - f x) x := by
  have hd := hasDerivAt_split_combo hcont hf (-1) x
  have hfn : (fun t : ℝ ↦ helmholtzDerivInv f t) = fun t ↦
      (-1) * (Real.exp (-t) / 2) * (∫ y in Iic t, Real.exp y * f y) +
        Real.exp t / 2 * (∫ y in Ioi t, Real.exp (-y) * f y) := funext fun t ↦ by
    rw [helmholtzDerivInv_eq_split hf t]; ring
  rw [← hfn] at hd; exact hd.congr_deriv (by rw [helmholtzInv_eq_split hf x]; ring)

theorem deriv_helmholtzInv {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume) (x : ℝ) :
    deriv (helmholtzInv f) x = helmholtzDerivInv f x :=
  (hasDerivAt_helmholtzInv hcont hf x).deriv

theorem deriv_helmholtzDerivInv {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume)
    (x : ℝ) : deriv (helmholtzDerivInv f) x = helmholtzInv f x - f x :=
  (hasDerivAt_helmholtzDerivInv hcont hf x).deriv

theorem contDiff_one_helmholtzInv {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume) :
    ContDiff ℝ 1 (helmholtzInv f) := by
  rw [contDiff_one_iff_deriv, funext (deriv_helmholtzInv hcont hf)]
  exact ⟨fun x ↦ (hasDerivAt_helmholtzInv hcont hf x).differentiableAt,
    (show Differentiable ℝ (helmholtzDerivInv f) from
      fun x ↦ (hasDerivAt_helmholtzDerivInv hcont hf x).differentiableAt).continuous⟩

theorem contDiff_one_helmholtzDerivInv {f : ℝ → ℝ} (hcont : Continuous f)
    (hf : Integrable f volume) : ContDiff ℝ 1 (helmholtzDerivInv f) := by
  rw [contDiff_one_iff_deriv, funext (deriv_helmholtzDerivInv hcont hf)]
  exact ⟨fun x ↦ (hasDerivAt_helmholtzDerivInv hcont hf x).differentiableAt,
    ((show Differentiable ℝ (helmholtzInv f) from
      fun x ↦ (hasDerivAt_helmholtzInv hcont hf x).differentiableAt).continuous).sub hcont⟩

/-- Positivity preservation and strict positivity rigidity of `helmholtzInv`. -/
theorem helmholtzInv_nonneg {f : ℝ → ℝ} (hnn : ∀ y, 0 ≤ f y) (x : ℝ) : 0 ≤ helmholtzInv f x := by
  rw [helmholtzInv_def]
  exact integral_nonneg fun y ↦ mul_nonneg (helmholtzGreen_nonneg _) (hnn y)

theorem helmholtzInv_eq_zero_iff {f : ℝ → ℝ} (hcont : Continuous f) (hf : Integrable f volume)
    (hnn : ∀ y, 0 ≤ f y) (x : ℝ) : helmholtzInv f x = 0 ↔ ∀ y, f y = 0 := by
  refine ⟨fun hzero y ↦ ?_, fun hall ↦ by rw [funext hall, helmholtzInv_zero]⟩
  have hae : (fun z : ℝ ↦ helmholtzGreen (x - z) * f z) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ mul_nonneg (helmholtzGreen_nonneg _) (hnn z))
      (integrable_helmholtzGreen_mul hf x)).mp hzero
  have hg_cont : Continuous (fun z : ℝ ↦ helmholtzGreen (x - z) * f z) :=
    (continuous_helmholtzGreen.comp (continuous_const.sub continuous_id)).mul hcont
  have hy := congr_fun ((Continuous.ae_eq_iff_eq volume hg_cont continuous_const).mp hae) y
  exact (mul_eq_zero.mp hy).resolve_left (helmholtzGreen_pos (x - y)).ne'

private lemma intervalIntegral_exp_const_mul {a x : ℝ} (ha : a ≠ 0) :
    (∫ y in (0 : ℝ)..x, Real.exp (a * y)) = (Real.exp (a * x) - 1) / a := by
  have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun u : ℝ ↦ Real.exp (a * u) / a) (Real.exp (a * t)) t :=
    fun t _ ↦ ((((hasDerivAt_id t).const_mul a).exp).div_const a).congr_deriv
      (by dsimp only [id]; field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Explicit evaluations of `helmholtzInv` and `helmholtzDerivInv` on `y ↦ exp (-k * |y|)` for
`k > 1`. -/
theorem helmholtzInv_exp_neg_mul_abs {k : ℝ} (hk : 1 < k) (x : ℝ) :
    helmholtzInv (fun y ↦ Real.exp (-k * |y|)) x =
      (k * Real.exp (-|x|) - Real.exp (-k * |x|)) / (k ^ 2 - 1) := by
  wlog hx : 0 ≤ x generalizing x
  · have hsym := helmholtzInv_comp_neg (fun y ↦ Real.exp (-k * |y|)) x
    simp only [abs_neg] at hsym; rw [hsym, this (-x) (by linarith), abs_neg]
  have hf_int : Integrable (fun y : ℝ ↦ Real.exp (-k * |y|)) volume := by
    simpa only [neg_mul] using TauCeti.integrable_exp_neg_mul_abs (by linarith : 0 < k)
  rw [helmholtzInv_eq_split hf_int x, abs_of_nonneg hx]
  have hIic : (∫ y in Iic x, Real.exp y * Real.exp (-k * |y|)) =
      1 / (k + 1) + (1 - Real.exp ((1 - k) * x)) / (k - 1) := by
    rw [show (∫ y in Iic x, Real.exp y * Real.exp (-k * |y|)) =
        (∫ y in Iic (0 : ℝ), Real.exp y * Real.exp (-k * |y|)) +
          ∫ y in (0 : ℝ)..x, Real.exp y * Real.exp (-k * |y|) by
      linarith [intervalIntegral.integral_Iic_sub_Iic
        (integrableOn_exp_mul_Iic hf_int 0) (integrableOn_exp_mul_Iic hf_int x)]]
    congr 1
    · have hc : EqOn (fun y : ℝ ↦ Real.exp y * Real.exp (-k * |y|))
          (fun y : ℝ ↦ Real.exp ((k + 1) * y)) (Iic 0) := fun y (hy : y ≤ 0) ↦ by
        dsimp only; rw [abs_of_nonpos hy, ← Real.exp_add]; congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Iic hc,
        integral_exp_mul_Iic (by linarith : 0 < k + 1) 0, mul_zero, Real.exp_zero]
    · have hc : EqOn (fun y : ℝ ↦ Real.exp y * Real.exp (-k * |y|))
          (fun y : ℝ ↦ Real.exp ((1 - k) * y)) (uIcc 0 x) := fun y hy ↦ by
        rw [uIcc_of_le hx] at hy
        dsimp only; rw [abs_of_nonneg hy.1, ← Real.exp_add]; congr 1; ring
      rw [intervalIntegral.integral_congr hc, intervalIntegral_exp_const_mul (by linarith)]
      field_simp [(by linarith : 1 - k ≠ 0), (by linarith : k - 1 ≠ 0)]; ring
  have hIoi : (∫ y in Ioi x, Real.exp (-y) * Real.exp (-k * |y|)) =
      Real.exp (-(k + 1) * x) / (k + 1) := by
    have hc : EqOn (fun y : ℝ ↦ Real.exp (-y) * Real.exp (-k * |y|))
        (fun y : ℝ ↦ Real.exp (-(k + 1) * y)) (Ioi x) := fun y (hy : x < y) ↦ by
      dsimp only; rw [abs_of_pos (lt_of_le_of_lt hx hy), ← Real.exp_add]; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc,
      integral_exp_mul_Ioi (by linarith : -(k + 1) < 0) x]
    field_simp [(by linarith : k + 1 ≠ 0)]
  rw [hIic, hIoi, show Real.exp ((1 - k) * x) = Real.exp x * Real.exp (-k * x) from by
      rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-(k + 1) * x) = Real.exp (-x) * Real.exp (-k * x) from by
      rw [← Real.exp_add]; congr 1; ring]
  have hex : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set Ek := Real.exp (-k * x)
  have hk2 : k ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [(by linarith : k - 1 ≠ 0), (by linarith : k + 1 ≠ 0), hk2]
  linear_combination -2 * (k ^ 2 - 1) * Ek * hex

theorem helmholtzDerivInv_exp_neg_mul_abs {k : ℝ} (hk : 1 < k) (x : ℝ) :
    helmholtzDerivInv (fun y ↦ Real.exp (-k * |y|)) x =
      k * (-(Real.sign x) * Real.exp (-|x|) + Real.sign x * Real.exp (-k * |x|)) /
        (k ^ 2 - 1) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (-k * |y|)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f volume := by
    simpa only [f, neg_mul] using TauCeti.integrable_exp_neg_mul_abs (by linarith : 0 < k)
  have hpos_case : ∀ z : ℝ, 0 < z →
      helmholtzDerivInv f z = k * (-Real.exp (-z) + Real.exp (-k * z)) / (k ^ 2 - 1) := by
    intro z hz
    rw [← deriv_helmholtzInv hf_cont hf_int z]
    have hev : helmholtzInv f =ᶠ[𝓝 z]
        fun t : ℝ ↦ (k * Real.exp (-t) - Real.exp (-k * t)) / (k ^ 2 - 1) := by
      filter_upwards [Ioi_mem_nhds hz] with t (ht : 0 < t)
      rw [helmholtzInv_exp_neg_mul_abs hk t, abs_of_pos ht]
    rw [hev.deriv_eq]
    have hd₁ : HasDerivAt (fun t : ℝ ↦ k * Real.exp (-t)) (k * (-Real.exp (-z))) z :=
      (((hasDerivAt_id z).neg.exp).const_mul k).congr_deriv
        (by dsimp only [id, Pi.neg_apply]; ring)
    have hd₂ : HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t)) (Real.exp (-k * z) * (-k)) z :=
      (((hasDerivAt_id z).const_mul (-k)).exp).congr_deriv (by dsimp only [id]; ring)
    exact (((hd₁.sub hd₂).div_const (k ^ 2 - 1)).congr_deriv (by ring)).deriv
  have heven : (fun y : ℝ ↦ f (-y)) = f := by ext y; simp [f]
  obtain hneg | rfl | hpos := lt_trichotomy x 0
  · have hodd := helmholtzDerivInv_comp_neg f x; rw [heven] at hodd
    rw [hodd, hpos_case (-x) (neg_pos.mpr hneg), Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · have hodd := helmholtzDerivInv_comp_neg f 0; rw [heven, neg_zero] at hodd
    rw [(by linarith : helmholtzDerivInv f 0 = 0), Real.sign_zero]; ring
  · rw [hpos_case x hpos, Real.sign_of_pos hpos, abs_of_pos hpos]; ring

end CamassaHolm
