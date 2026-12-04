module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import PaperLib.Analysis.Complex.PolyaLaguerre.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Bilateral Laplace Inversion for Pólya–Laguerre Infinite Products

Defines the inversion kernel `PaperLib.Real.polyaLaguerreKernel` and antiderivative
`PaperLib.Real.polyaLaguerreAntiDeriv`, establishes vertical-strip contour shifting, and proves
nonnegativity, `(-∞, 0]` support, continuity, exponential decay, and bilateral Laplace inversion.

## Main definitions

- `PaperLib.Real.polyaLaguerreKernel`, `PaperLib.Real.polyaLaguerreExpKernel`,
  `PaperLib.Real.polyaLaguerreExpSqKernel`, `PaperLib.Real.polyaLaguerrePartialKernel`,
  `PaperLib.Real.polyaLaguerreAntiDeriv`.

## Main results

- `PaperLib.Real.polyaLaguerreKernel_def`, `PaperLib.Real.ofReal_polyaLaguerreKernel_eq`,
  `PaperLib.Real.polyaLaguerreKernel_eq_shifted`,
  `PaperLib.Real.ofReal_polyaLaguerreKernel_eq_shifted`: Bromwich representation and contour shift.
- `PaperLib.Real.polyaLaguerreExpKernel_def`, `PaperLib.Real.polyaLaguerreExpSqKernel_def`,
  `PaperLib.Real.polyaLaguerrePartialKernel_zero`, `PaperLib.Real.polyaLaguerrePartialKernel_one`,
  `PaperLib.Real.polyaLaguerrePartialKernel_succ_succ`,
  `PaperLib.Real.integrable_polyaLaguerreExpKernel`,
  `PaperLib.Real.abs_polyaLaguerreExpKernel_le`,
  `PaperLib.Real.fourier_polyaLaguerreExpKernel`,
  `PaperLib.Real.convolution_polyaLaguerreExpKernel_eq`,
  `PaperLib.Real.continuous_polyaLaguerreExpSqKernel`,
  `PaperLib.Real.norm_polyaLaguerreExpSqKernel_le`,
  `PaperLib.Real.integrable_polyaLaguerreExpSqKernel`,
  `PaperLib.Real.fourier_polyaLaguerreExpSqKernel`,
  `PaperLib.Real.continuous_polyaLaguerrePartialKernel`,
  `PaperLib.Real.integrable_polyaLaguerrePartialKernel`,
  `PaperLib.Real.polyaLaguerrePartialKernel_nonneg`,
  `PaperLib.Real.polyaLaguerrePartialKernel_eq_zero_of_nonneg`,
  `PaperLib.Real.fourier_polyaLaguerrePartialKernel`,
  `PaperLib.Real.polyaLaguerrePartialKernel_eq_bromwich`: partial convolution kernels and Fourier
  identities.
- `PaperLib.Real.tendsto_polyaLaguerrePartialKernel`, `PaperLib.Real.polyaLaguerreKernel_nonneg`,
  `PaperLib.Real.polyaLaguerreKernel_eq_zero_of_nonneg`,
  `PaperLib.Real.continuous_polyaLaguerreKernel`, `PaperLib.Real.polyaLaguerreKernel_le_exp`,
  `PaperLib.Real.integral_exp_neg_mul_polyaLaguerreKernel_eq_inv`,
  `PaperLib.Real.integral_polyaLaguerreKernel_eq_one`: kernel properties and Laplace inversion.
- `PaperLib.Real.polyaLaguerreAntiDeriv_def`,
  `PaperLib.Real.polyaLaguerreAntiDeriv_eq_zero_of_nonneg`,
  `PaperLib.Real.polyaLaguerreAntiDeriv_eq_integral_zero`,
  `PaperLib.Real.polyaLaguerreAntiDeriv_nonpos`, `PaperLib.Real.hasDerivAt_polyaLaguerreAntiDeriv`,
  `PaperLib.Real.continuous_polyaLaguerreAntiDeriv`,
  `PaperLib.Real.abs_polyaLaguerreAntiDeriv_le_one`,
  `PaperLib.Real.polyaLaguerreAntiDeriv_eq_shifted_neg_one`,
  `PaperLib.Real.integral_exp_neg_mul_polyaLaguerreAntiDeriv_eq_inv`,
  `PaperLib.Real.polyaLaguerreKernel_neg_root_pos`: antiderivative theory and negative-root witness.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer, 1974, doi:10.1007/978-3-642-65690-3.
* B. Ya. Levin, *Distribution of Zeros of Entire Functions*, AMS, 1964, doi:10.1090/mmono/005.
* I. J. Schoenberg, "On Polya frequency functions", *Journal d'Analyse Mathématique* 1 (1951),
  331–374, doi:10.1007/bf02790092.
* H. B. Curry and I. J. Schoenberg, "On Pólya frequency functions IV: The fundamental spline
  functions and their limits", *Journal d'Analyse Mathématique* 17 (1966), 71–107,
  doi:10.1007/bf02788653.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Convolution FourierTransform Interval

namespace PaperLib.Real

open _root_.Complex
open PaperLib.Complex

/-- The Pólya–Laguerre bilateral Laplace inversion kernel
`(2 * π)⁻¹ * (∫ y : ℝ, Complex.exp (I * t * y) / polyaLaguerreSqProd a (I * y)).re`. -/
noncomputable def polyaLaguerreKernel (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
      polyaLaguerreSqProd a (Complex.I * (y : ℂ))).re

/-- Definitional unfolding of `PaperLib.Real.polyaLaguerreKernel`. -/
theorem polyaLaguerreKernel_def (a : ℕ → ℝ) (t : ℝ) :
    polyaLaguerreKernel a t =
      (2 * Real.pi)⁻¹ *
        (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a (Complex.I * (y : ℂ))).re := by rfl

section Helpers

private lemma re_I_mul_two_pi (η : ℝ) :
    (Complex.I * (2 * Real.pi * (η : ℂ))).re = 0 := by
  rw [Complex.mul_re]; simp

private lemma re_two_pi_I_mul (η : ℝ) :
    (2 * Real.pi * Complex.I * (η : ℂ)).re = 0 := by
  rw [Complex.mul_re, Complex.mul_re]; simp

private lemma integrable_inv_one_add_two_pi_sq :
    Integrable (fun η : ℝ ↦ (1 + (2 * Real.pi * η) ^ 2)⁻¹) := by
  simpa using integrable_inv_one_add_sq.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private lemma integrable_Iio_of_zero_on_Ici {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h1 : IntegrableOn f (Iio 0)) (h2 : ∀ t ≥ 0, f t = 0) :
    Integrable f := by
  have hci : IntegrableOn f (Ici 0) :=
    integrableOn_zero.congr_fun (fun t ht ↦ (h2 t (mem_Ici.mp ht)).symm) measurableSet_Ici
  exact integrableOn_univ.mp ((Iio_union_Ici (a := (0 : ℝ))) ▸ h1.union hci)

private lemma integrableOn_Iic_of_Iio {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : IntegrableOn f (Iio 0)) : IntegrableOn f (Iic 0) :=
  (Iio_union_right (a := (0 : ℝ))) ▸ h.union (integrableOn_singleton (x := 0) (hx := by simp))

private lemma integrable_mul_comp_sub {f g : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ f s * g (t - s)) := by
  have hqmp := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving
  refine (hf.norm.mul_const M).mono'
    (hf.aestronglyMeasurable.mul (hg_meas.comp_quasiMeasurePreserving hqmp))
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hgM (t - s)) (abs_nonneg _)

private lemma ofReal_convolution {f g : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (t : ℝ) :
    ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) t : ℂ) =
      ((fun x ↦ (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ (g x : ℂ))) t := by
  rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
    (Complex.ofRealCLM.integral_comp_comm (integrable_mul_comp_sub hf hg_meas hgM t)).symm

private lemma fourier_ofReal_convolution {f g : ℝ → ℝ} (hf : Integrable f) (hg_int : Integrable g)
    {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) t : ℂ)) η =
      𝓕 (fun t : ℝ ↦ (f t : ℂ)) η * 𝓕 (fun t : ℝ ↦ (g t : ℂ)) η := by
  have hconv : (fun t : ℝ ↦ ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) t : ℂ)) =
      (fun t : ℝ ↦ (f t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t : ℝ ↦ (g t : ℂ)) :=
    funext (ofReal_convolution hf hg_int.aestronglyMeasurable hgM)
  have hfm := Real.fourier_mul_convolution_eq (R := ℂ) hf.ofReal hg_int.ofReal η
  have heq : 𝓕 (fun t : ℝ ↦ ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) t : ℂ)) η =
      𝓕 ((fun t : ℝ ↦ (f t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t : ℝ ↦ (g t : ℂ))) η :=
    congrFun (congrArg 𝓕 hconv) η
  exact heq.trans hfm

private lemma fourierInv_eq_bromwich (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_int : Integrable f) (g : ℂ → ℂ) (ξ : ℝ)
    (hf_four : ∀ η : ℝ, 𝓕 f η = g ((ξ : ℂ) + Complex.I * (2 * Real.pi * (η : ℂ))))
    (hF_int : Integrable (𝓕 f)) (t : ℝ) :
    f t = (2 * Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
        g ((ξ : ℂ) + Complex.I * (y : ℂ)) := by
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hF_int
  have ht_eq := congrFun hinv t
  rw [Real.fourierInv_eq'] at ht_eq
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul, hf_four] at ht_eq
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * g ((ξ : ℂ) + Complex.I * (y : ℂ)))
    (2 * Real.pi)
  have hintegrand : (fun η : ℝ ↦ Complex.exp (↑(2 * Real.pi * (t * η)) * Complex.I) *
        g ((ξ : ℂ) + Complex.I * (2 * Real.pi * (η : ℂ)))) =
      fun η : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((2 * Real.pi * η : ℝ) : ℂ)) *
        g ((ξ : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
    ext η; congr 2 <;> [push_cast; push_cast] <;> ring
  rw [← ht_eq, hintegrand, hscale, abs_of_pos (inv_pos.mpr Real.two_pi_pos),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma exists_nat_min_of_summable_inv {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    ∃ j₀ : ℕ, ∀ j : ℕ, a j₀ ≤ a j := by
  have ha0_inv : 0 < (a 0)⁻¹ := inv_pos.mpr (ha 0)
  obtain ⟨J, hJ⟩ := (hsum.tendsto_atTop_zero.eventually_le_const ha0_inv).exists_forall_of_atTop
  have hge0 : ∀ j ≥ J, a 0 ≤ a j := fun j hj ↦ (inv_le_inv₀ (ha j) (ha 0)).mp (hJ j hj)
  have hne : (Finset.range (J + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩
  obtain ⟨j₀, _, hj₀⟩ := (Finset.range (J + 1)).exists_min_image a hne
  refine ⟨j₀, fun j ↦ ?_⟩
  by_cases hj : j < J + 1
  · exact hj₀ j (Finset.mem_range.mpr hj)
  · exact (hj₀ 0 (Finset.mem_range.mpr (Nat.succ_pos J))).trans (hge0 j (by omega))

private lemma integrable_inv_of_norm_ge {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hg_cont : Continuous g) (hg_ne : ∀ η : ℝ, g η ≠ 0)
    (hg_ge : ∀ η : ℝ, c * (1 + (2 * Real.pi * η) ^ 2) ≤ ‖g η‖) :
    Integrable (fun η : ℝ ↦ (g η)⁻¹) := by
  refine (integrable_inv_one_add_two_pi_sq.const_mul c⁻¹).mono'
    (hg_cont.inv₀ hg_ne).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
  rw [norm_inv]
  exact (inv_anti₀ (by positivity) (hg_ge η)).trans_eq (mul_inv c _)

private lemma re_integral_cexp_mul_ofReal_Iio {f : ℝ → ℝ} {x : ℝ}
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (x * t) * f t) (Iio 0)) :
    (∫ t in Set.Iio (0 : ℝ), Complex.exp ((x : ℂ) * (t : ℂ)) * (f t : ℂ)).re =
      ∫ t in Set.Iio (0 : ℝ), Real.exp (x * t) * f t := by
  have hc : IntegrableOn (fun t : ℝ ↦ Complex.exp ((x : ℂ) * (t : ℂ)) * (f t : ℂ)) (Iio 0) :=
    hf_int.ofReal.congr_fun (fun t _ ↦ by simp [Complex.ofReal_mul, Complex.ofReal_exp])
      measurableSet_Iio
  simpa [← Complex.ofReal_exp, ← Complex.ofReal_mul] using
    (Complex.reCLM.integral_comp_comm hc).symm

private lemma norm_cexp_I_mul_div_le {t y c : ℝ} (hc : 0 < c) {w : ℂ}
    (hw : c * (1 + y ^ 2) ≤ ‖w‖) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) / w‖ ≤ c⁻¹ * (1 + y ^ 2)⁻¹ := by
  have hnum : ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [norm_div, hnum, one_div]
  exact (inv_anti₀ (by positivity) hw).trans_eq (mul_inv c _)

end Helpers

section ContourAndDecay

private lemma integrable_cexp_div_polyaLaguerreSqProd {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) (t : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
      polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))) := by
  obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqProd_norm_ge_vertical ha hsum hξ
  have hcont : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
      polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))) := by
    refine Continuous.div (by fun_prop)
      ((continuous_polyaLaguerreSqProd ha hsum).comp (by fun_prop)) fun y ↦ ?_
    refine polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum fun j ↦ ?_
    simpa using hξ j
  refine (integrable_inv_one_add_sq.const_mul c⁻¹).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ norm_cexp_I_mul_div_le hc (hlb y))

private lemma integral_cexp_div_polyaLaguerreSqProd_im {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) (t : ℝ) :
    (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
      polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).im = 0 := by
  let g : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
    polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))
  have hint := integrable_cexp_div_polyaLaguerreSqProd ha hsum hξ t
  change (∫ y : ℝ, g y).im = 0
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  have hneg : ∀ y : ℝ, g (-y) = starRingEnd ℂ (g y) := fun y ↦ by
    dsimp [g]
    have h1 : Complex.I * (t : ℂ) * ((-y : ℝ) : ℂ) =
        starRingEnd ℂ (Complex.I * (t : ℂ) * (y : ℂ)) := by apply Complex.ext <;> simp
    have h2 : (ξ : ℂ) + Complex.I * ((-y : ℝ) : ℂ) =
        starRingEnd ℂ ((ξ : ℂ) + Complex.I * (y : ℂ)) := by apply Complex.ext <;> simp
    rw [h1, h2, Complex.exp_conj, polyaLaguerreSqProd_conj, map_div₀]
  have him_neg : ∀ y : ℝ, Complex.imCLM (g (-y)) = -Complex.imCLM (g y) := fun y ↦ by
    rw [hneg y, Complex.imCLM_apply, Complex.imCLM_apply, Complex.conj_im]
  have hself := integral_neg_eq_self (fun y : ℝ ↦ Complex.imCLM (g y)) volume
  have hswap : ∫ y : ℝ, Complex.imCLM (g (-y)) = -∫ y : ℝ, Complex.imCLM (g y) := by
    simp_rw [him_neg, integral_neg]
  linarith

/-- Complex form of `PaperLib.Real.polyaLaguerreKernel` (its defining Bromwich integral is real). -/
theorem ofReal_polyaLaguerreKernel_eq {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    (polyaLaguerreKernel a t : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a (Complex.I * (y : ℂ)) := by
  have him := integral_cexp_div_polyaLaguerreSqProd_im ha hsum (ξ := 0) ha t
  simp only [Complex.ofReal_zero, zero_add] at him
  rw [polyaLaguerreKernel_def]
  apply Complex.ext
  · simp [Complex.ofReal_mul]
  · simp [Complex.ofReal_mul, him]

/-- **Contour shift identity**: for any `ξ : ℝ` strictly to the left of all roots `a j`,
`polyaLaguerreKernel a t` equals `(2 * π)⁻¹ * exp (ξ * t)` times the real part of the Bromwich
integral along `Re z = ξ`. -/
theorem polyaLaguerreKernel_eq_shifted {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) (t : ℝ) :
    polyaLaguerreKernel a t =
      (2 * Real.pi)⁻¹ * Real.exp (ξ * t) *
        (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).re := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp ((t : ℂ) * z) / polyaLaguerreSqProd a z
  set b : ℝ := max 0 ξ
  have hb : ∀ j : ℕ, b < a j := fun j ↦ max_lt (ha j) (hξ j)
  obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqProd_norm_ge_of_re_le ha hsum hb
  have hdiff_F : DifferentiableOn ℂ F {z : ℂ | ∀ j, z.re < a j} := by
    intro z hz
    exact (DifferentiableAt.div (by fun_prop)
      ((differentiable_polyaLaguerreSqProd ha hsum) z)
      (polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum hz)).differentiableWithinAt
  have hrect : ∀ R : ℝ,
      (∫ x : ℝ in (0 : ℝ)..ξ, F (x + (-R : ℝ) * Complex.I)) -
        (∫ x : ℝ in (0 : ℝ)..ξ, F (x + (R : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R)..R, F (ξ + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R)..R, F ((0 : ℝ) + y * Complex.I)) = 0 := fun R ↦ by
    have hzre : ((0 : ℝ) + (-R : ℝ) * Complex.I).re = 0 := by simp
    have hzim : ((0 : ℝ) + (-R : ℝ) * Complex.I).im = -R := by simp
    have hwre : ((ξ : ℂ) + (R : ℝ) * Complex.I).re = ξ := by simp
    have hwim : ((ξ : ℂ) + (R : ℝ) * Complex.I).im = R := by simp
    have hsub : [[((0 : ℝ) + (-R : ℝ) * Complex.I).re, ((ξ : ℂ) + (R : ℝ) * Complex.I).re]] ×ℂ
        [[((0 : ℝ) + (-R : ℝ) * Complex.I).im, ((ξ : ℂ) + (R : ℝ) * Complex.I).im]] ⊆
        {z : ℂ | ∀ j, z.re < a j} := by
      intro z hz j
      rw [Complex.mem_reProdIm, hzre, hwre] at hz; have hre : z.re ≤ b := by
        rcases le_total 0 ξ with h | h
        · rw [uIcc_of_le h] at hz; exact hz.1.2.trans (le_max_right 0 ξ)
        · rw [uIcc_of_ge h] at hz; exact hz.1.2.trans (le_max_left 0 ξ)
      exact hre.trans_lt (hb j)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((0 : ℝ) + (-R : ℝ) * Complex.I) ((ξ : ℂ) + (R : ℝ) * Complex.I) (hdiff_F.mono hsub)
    rw [hzre, hzim, hwre, hwim] at h
    simpa only [Complex.ofReal_neg] using h
  have hF_bd : ∀ x ∈ [[(0 : ℝ), ξ]], ∀ y : ℝ,
      ‖F (x + y * Complex.I)‖ ≤ Real.exp (|t| * |ξ|) / (c * (1 + y ^ 2)) := fun x hx y ↦ by
    have hx_le_b : (x + y * Complex.I : ℂ).re ≤ b := by
      simpa using show x ≤ b by
        rcases le_total 0 ξ with h | h
        · rw [uIcc_of_le h] at hx; exact hx.2.trans (le_max_right 0 ξ)
        · rw [uIcc_of_ge h] at hx; exact hx.2.trans (le_max_left 0 ξ)
    have hx_abs : |x| ≤ |ξ| := by
      rcases le_total 0 ξ with h | h
      · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
      · rw [uIcc_of_ge h] at hx; rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]
    have hnum : ‖Complex.exp ((t : ℂ) * (x + y * Complex.I))‖ ≤ Real.exp (|t| * |ξ|) := by
      rw [Complex.norm_exp, show ((t : ℂ) * (x + y * Complex.I)).re = t * x by simp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; gcongr))
    have hden : c * (1 + y ^ 2) ≤ ‖polyaLaguerreSqProd a (x + y * Complex.I)‖ := by
      simpa using hlb (x + y * Complex.I) hx_le_b
    dsimp [F]; rw [norm_div]
    exact div_le_div₀ (Real.exp_nonneg _) hnum (by positivity) hden
  have hhoriz_lim : ∀ s : ℝ → ℝ, (∀ R, s R = R ∨ s R = -R) →
      Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..ξ, F (x + s R * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have hpow : Tendsto (fun R : ℝ ↦ c * (1 + R ^ 2)) atTop atTop :=
      (tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero)).const_mul_atTop hc
    have hdom : Tendsto (fun R : ℝ ↦ (Real.exp (|t| * |ξ|) / (c * (1 + R ^ 2))) * |ξ - 0|)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hpow).mul_const |ξ - 0|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hdom)
    intro R
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_).trans_eq (by
      rw [sub_zero])
    have hsq : (s R) ^ 2 = R ^ 2 := by rcases hs R with h | h <;> rw [h]; ring
    simpa [hsq] using hF_bd x (uIoc_subset_uIcc hx) (s R)
  have hF_ξ_eq : (fun y : ℝ ↦ F ((ξ : ℂ) + y * Complex.I)) = fun y : ℝ ↦
      (Real.exp (ξ * t) : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
        polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))) := by
    ext y; dsimp [F]; rw [Complex.ofReal_exp, mul_div_assoc', ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; rw [mul_comm (y : ℂ) Complex.I]
  have hF_0_eq : (fun y : ℝ ↦ F (((0 : ℝ) : ℂ) + y * Complex.I)) = fun y : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
        polyaLaguerreSqProd a (Complex.I * (y : ℂ)) := by
    ext y; dsimp [F]; congr 2
    · simp; ring
    · simp [mul_comm]
  have hint_ξ : Integrable (fun y : ℝ ↦ F ((ξ : ℂ) + y * Complex.I)) := by
    rw [hF_ξ_eq]; exact (integrable_cexp_div_polyaLaguerreSqProd ha hsum hξ t).const_mul _
  have hint_0 : Integrable (fun y : ℝ ↦ F (((0 : ℝ) : ℂ) + y * Complex.I)) := by
    rw [hF_0_eq]; simpa using integrable_cexp_div_polyaLaguerreSqProd ha hsum (ξ := 0) ha t
  have hrect_lim : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop
      (𝓝 ((0 : ℂ) - 0 + Complex.I • (∫ y : ℝ, F ((ξ : ℂ) + y * Complex.I)) -
        Complex.I • (∫ y : ℝ, F (((0 : ℝ) : ℂ) + y * Complex.I)))) :=
    (((hhoriz_lim (fun R ↦ -R) fun R ↦ Or.inr rfl).sub
      (hhoriz_lim (fun R ↦ R) fun R ↦ Or.inl rfl)).add
      ((intervalIntegral_tendsto_integral hint_ξ tendsto_neg_atTop_atBot tendsto_id).const_smul
        Complex.I)).sub
      ((intervalIntegral_tendsto_integral hint_0 tendsto_neg_atTop_atBot tendsto_id).const_smul
        Complex.I) |>.congr hrect
  have hlim_zero := tendsto_nhds_unique hrect_lim (tendsto_const_nhds (x := (0 : ℂ)))
  have hI_eq : ∫ y : ℝ, F (((0 : ℝ) : ℂ) + y * Complex.I) =
      ∫ y : ℝ, F ((ξ : ℂ) + y * Complex.I) :=
    (smul_right_injective ℂ Complex.I_ne_zero (by linear_combination hlim_zero)).symm
  rw [hF_0_eq, hF_ξ_eq, integral_const_mul] at hI_eq
  rw [polyaLaguerreKernel_def, hI_eq, Complex.re_ofReal_mul]
  ring

/-- Complex form of `PaperLib.Real.polyaLaguerreKernel_eq_shifted`. -/
theorem ofReal_polyaLaguerreKernel_eq_shifted {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) (t : ℝ) :
    (polyaLaguerreKernel a t : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * (Real.exp (ξ * t) : ℂ) *
        ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ)) := by
  have hsh := polyaLaguerreKernel_eq_shifted ha hsum hξ t
  have him := integral_cexp_div_polyaLaguerreSqProd_im ha hsum hξ t
  have hpi : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hre_rhs : ((2 * Real.pi : ℂ)⁻¹ * (Real.exp (ξ * t) : ℂ) *
      ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
        polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).re =
      (2 * Real.pi)⁻¹ * Real.exp (ξ * t) *
        (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).re := by
    rw [hpi, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have him_rhs : ((2 * Real.pi : ℂ)⁻¹ * (Real.exp (ξ * t) : ℂ) *
      ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
        polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).im = 0 := by
    rw [hpi, ← Complex.ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact Complex.ext (hsh.trans hre_rhs.symm) ((Complex.ofReal_im _).trans him_rhs.symm)

/-- Exponential decay of `PaperLib.Real.polyaLaguerreKernel` along every vertical rate
`ξ < inf_j a j`: `polyaLaguerreKernel a t ≤ c * Real.exp (ξ * t)` for all `t : ℝ`. -/
theorem polyaLaguerreKernel_le_exp {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {ξ : ℝ} (hξ : ∀ j, ξ < a j) :
    ∃ c > 0, ∀ t : ℝ, polyaLaguerreKernel a t ≤ c * Real.exp (ξ * t) := by
  obtain ⟨c₀, hc₀, hlb⟩ := polyaLaguerreSqProd_norm_ge_vertical ha hsum hξ
  refine ⟨(2 * c₀)⁻¹, by positivity, fun t ↦ ?_⟩
  rw [polyaLaguerreKernel_eq_shifted ha hsum hξ t]
  have hint := integrable_cexp_div_polyaLaguerreSqProd ha hsum hξ t
  have hre_le :
      (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
        polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).re ≤ Real.pi / c₀ := by
    calc (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
            polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).re
        ≤ ‖∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
            polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))‖ :=
          Complex.re_le_norm _
      _ ≤ ∫ y : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
            polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, c₀⁻¹ * (1 + y ^ 2)⁻¹ :=
          integral_mono hint.norm (integrable_inv_one_add_sq.const_mul c₀⁻¹)
            fun y ↦ norm_cexp_I_mul_div_le hc₀ (hlb y)
      _ = Real.pi / c₀ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  calc (2 * Real.pi)⁻¹ * Real.exp (ξ * t) *
        (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a ((ξ : ℂ) + Complex.I * (y : ℂ))).re
      ≤ (2 * Real.pi)⁻¹ * Real.exp (ξ * t) * (Real.pi / c₀) := by gcongr
    _ = (2 * c₀)⁻¹ * Real.exp (ξ * t) := by field_simp [Real.pi_ne_zero, hc₀.ne']

end ContourAndDecay

section PartialKernels

/-- The elementary one-sided exponential density `φ_r(t) = if t < 0 then r * exp (r * t) else 0`. -/
noncomputable def polyaLaguerreExpKernel (r t : ℝ) : ℝ :=
  if t < 0 then r * Real.exp (r * t) else 0

/-- Definitional unfolding of `PaperLib.Real.polyaLaguerreExpKernel`. -/
theorem polyaLaguerreExpKernel_def (r t : ℝ) :
    polyaLaguerreExpKernel r t = if t < 0 then r * Real.exp (r * t) else 0 := by rfl

/-- The squared elementary convolution density
`(φ_r ⋆ φ_r)(t) = if t < 0 then (-t) * r ^ 2 * exp (r * t) else 0`. -/
noncomputable def polyaLaguerreExpSqKernel (r t : ℝ) : ℝ :=
  if t < 0 then (-t) * r ^ 2 * Real.exp (r * t) else 0

/-- Definitional unfolding of `PaperLib.Real.polyaLaguerreExpSqKernel`. -/
theorem polyaLaguerreExpSqKernel_def (r t : ℝ) :
    polyaLaguerreExpSqKernel r t = if t < 0 then (-t) * r ^ 2 * Real.exp (r * t) else 0 := by rfl

/-- Finite convolution kernel corresponding to the partial product `polyaLaguerreSqPartial N a`:
for `N = 0` it is `0`, for `N = 1` it is `polyaLaguerreExpSqKernel (a 0)`, and for `N = n + 2` it
is the convolution with `polyaLaguerreExpSqKernel (a (n + 1))`. -/
@[expose] noncomputable def polyaLaguerrePartialKernel : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | 1, a, t => polyaLaguerreExpSqKernel (a 0) t
  | n + 2, a, t =>
      (polyaLaguerrePartialKernel (n + 1) a ⋆[ContinuousLinearMap.mul ℝ ℝ]
        polyaLaguerreExpSqKernel (a (n + 1))) t

/-- Base case `N = 0`: `polyaLaguerrePartialKernel 0 a t = 0`. -/
@[simp, grind =]
theorem polyaLaguerrePartialKernel_zero (a : ℕ → ℝ) (t : ℝ) :
    polyaLaguerrePartialKernel 0 a t = 0 := by rfl

/-- Base case `N = 1`: `polyaLaguerrePartialKernel 1 a t = polyaLaguerreExpSqKernel (a 0) t`. -/
@[simp, grind =]
theorem polyaLaguerrePartialKernel_one (a : ℕ → ℝ) (t : ℝ) :
    polyaLaguerrePartialKernel 1 a t = polyaLaguerreExpSqKernel (a 0) t := by rfl

/-- Inductive step for `PaperLib.Real.polyaLaguerrePartialKernel`. -/
theorem polyaLaguerrePartialKernel_succ_succ (n : ℕ) (a : ℕ → ℝ) :
    polyaLaguerrePartialKernel (n + 2) a =
      polyaLaguerrePartialKernel (n + 1) a ⋆[ContinuousLinearMap.mul ℝ ℝ]
        polyaLaguerreExpSqKernel (a (n + 1)) := by rfl

/-- For `r > 0`, the causal exponential kernel `polyaLaguerreExpKernel r` is integrable on `ℝ`. -/
theorem integrable_polyaLaguerreExpKernel {r : ℝ} (hr : 0 < r) :
    Integrable (polyaLaguerreExpKernel r) := by
  have hcont : IntegrableOn (fun t : ℝ ↦ r * Real.exp (r * t)) (Iio 0) :=
    ((integrableOn_exp_mul_Iic hr 0).mono_set Iio_subset_Iic_self).const_mul r
  refine ((integrable_indicator_iff measurableSet_Iio).mpr hcont).congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t < 0 <;> simp [polyaLaguerreExpKernel_def, ht]

/-- Pointwise bound `|polyaLaguerreExpKernel r t| ≤ r` for `r > 0`. -/
theorem abs_polyaLaguerreExpKernel_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |polyaLaguerreExpKernel r t| ≤ r := by
  by_cases ht : t < 0
  · simp only [polyaLaguerreExpKernel_def, ht, ite_true, abs_mul, abs_of_pos hr,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by nlinarith))
  · simp [polyaLaguerreExpKernel_def, ht, hr.le]

/-- Fourier transform of `polyaLaguerreExpKernel r` for `r > 0`. -/
theorem fourier_polyaLaguerreExpKernel {r : ℝ} (hr : 0 < r) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ (polyaLaguerreExpKernel r t : ℂ)) η =
      (1 - 2 * Real.pi * Complex.I * (η : ℂ) / (r : ℂ))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) •
      (polyaLaguerreExpKernel r t : ℂ)) =
      (Iio 0).indicator (fun t : ℝ ↦ (r : ℂ) *
        Complex.exp (((r : ℂ) - 2 * Real.pi * (η : ℂ) * Complex.I) * (t : ℂ))) := by
    ext t
    by_cases ht : t < 0
    · simp only [polyaLaguerreExpKernel_def, ht, ite_true, mem_Iio, indicator_of_mem,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_left_comm _ (r : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp [polyaLaguerreExpKernel_def, ht]
  rw [hind, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_const_mul]
  have hre : 0 < ((r : ℂ) - 2 * Real.pi * (η : ℂ) * Complex.I).re := by simp [hr]
  rw [integral_exp_mul_complex_Iic hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hden_ne : (r : ℂ) - 2 * Real.pi * (η : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  field_simp [hr_ne, hden_ne]

/-- Self-convolution identity `φ_r ⋆ φ_r = ψ_r`. -/
theorem convolution_polyaLaguerreExpKernel_eq (r t : ℝ) :
    (polyaLaguerreExpKernel r ⋆[ContinuousLinearMap.mul ℝ ℝ] polyaLaguerreExpKernel r) t =
      polyaLaguerreExpSqKernel r t := by
  rw [MeasureTheory.convolution_def]; simp only [ContinuousLinearMap.mul_apply']
  by_cases ht : t < 0
  · have hind : (fun s : ℝ ↦ polyaLaguerreExpKernel r s * polyaLaguerreExpKernel r (t - s)) =
        (Ioo t 0).indicator (fun _ ↦ r ^ 2 * Real.exp (r * t)) := by
      ext s
      by_cases hs0 : s < 0 <;> by_cases hts : t - s < 0
      · have hmem : s ∈ Ioo t 0 := ⟨by linarith, hs0⟩
        simp only [polyaLaguerreExpKernel_def, hs0, hts, ite_true, indicator_of_mem hmem]
        calc r * Real.exp (r * s) * (r * Real.exp (r * (t - s)))
            = r ^ 2 * (Real.exp (r * s) * Real.exp (r * (t - s))) := by ring
          _ = r ^ 2 * Real.exp (r * t) := by rw [← Real.exp_add]; congr 2; ring
      · have hnot : s ∉ Ioo t 0 := fun h ↦ hts (by linarith [h.1])
        simp [polyaLaguerreExpKernel_def, hs0, hts, hnot]
      · have hnot : s ∉ Ioo t 0 := fun h ↦ hs0 h.2
        simp [polyaLaguerreExpKernel_def, hs0, hts, hnot]
      · have hnot : s ∉ Ioo t 0 := fun h ↦ hs0 h.2
        simp [polyaLaguerreExpKernel_def, hs0, hts, hnot]
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le ht.le, zero_sub]
    simp only [polyaLaguerreExpSqKernel_def, ht, ite_true]
    ring
  · have hzero : (fun s : ℝ ↦ polyaLaguerreExpKernel r s * polyaLaguerreExpKernel r (t - s)) =
        0 := by
      ext s
      by_cases hs : s < 0
      · simp [polyaLaguerreExpKernel_def, hs, show ¬ t - s < 0 by linarith]
      · simp [polyaLaguerreExpKernel_def, hs]
    rw [hzero]
    simp [polyaLaguerreExpSqKernel_def, ht]

/-- Continuity of `polyaLaguerreExpSqKernel r` on `ℝ`. -/
@[fun_prop]
theorem continuous_polyaLaguerreExpSqKernel (r : ℝ) :
    Continuous (polyaLaguerreExpSqKernel r) := by
  have heq : polyaLaguerreExpSqKernel r = fun t : ℝ ↦ max (-t) 0 * r ^ 2 * Real.exp (r * t) := by
    ext t
    by_cases ht : t < 0
    · simp [polyaLaguerreExpSqKernel_def, ht, max_eq_left (by linarith : 0 ≤ -t)]
    · simp [polyaLaguerreExpSqKernel_def, ht, max_eq_right (by linarith : -t ≤ 0)]
  rw [heq]
  fun_prop

/-- Uniform supremum bound `‖polyaLaguerreExpSqKernel r t‖ ≤ 2 * r` for `r > 0`. -/
theorem norm_polyaLaguerreExpSqKernel_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖polyaLaguerreExpSqKernel r t‖ ≤ 2 * r := by
  by_cases ht : t < 0
  · simp only [polyaLaguerreExpSqKernel_def, ht, ite_true, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ -t), abs_of_nonneg (sq_nonneg r),
      abs_of_pos (Real.exp_pos _)]
    set u : ℝ := -r * t
    have hu : 0 < u := by dsimp [u]; nlinarith
    have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have hexp : Real.exp (r * t) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    rw [hexp, Real.exp_neg]
    calc (-t) * r ^ 2 * ((Real.exp (u / 2))⁻¹ * (Real.exp (u / 2))⁻¹)
        = r * u * ((Real.exp (u / 2))⁻¹ * (Real.exp (u / 2))⁻¹) := by dsimp [u]; ring
      _ ≤ r * (2 * Real.exp (u / 2)) * ((Real.exp (u / 2))⁻¹ * (Real.exp (u / 2))⁻¹) := by
          gcongr; linarith
      _ = 2 * r * (Real.exp (u / 2))⁻¹ := by field_simp [(Real.exp_pos _).ne']
      _ ≤ 2 * r * 1 := by gcongr; exact inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
      _ = 2 * r := mul_one _
  · rw [polyaLaguerreExpSqKernel_def, ite_eq_right ht, norm_zero]
    positivity

/-- Integrability of `polyaLaguerreExpSqKernel r` on `ℝ` for `r > 0`. -/
theorem integrable_polyaLaguerreExpSqKernel {r : ℝ} (hr : 0 < r) :
    Integrable (polyaLaguerreExpSqKernel r) :=
  ((integrable_polyaLaguerreExpKernel hr).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) (integrable_polyaLaguerreExpKernel hr)).congr
    (ae_of_all _ (convolution_polyaLaguerreExpKernel_eq r))

/-- Fourier transform of `polyaLaguerreExpSqKernel r` for `r > 0`. -/
theorem fourier_polyaLaguerreExpSqKernel {r : ℝ} (hr : 0 < r) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ (polyaLaguerreExpSqKernel r t : ℂ)) η =
      ((1 - 2 * Real.pi * Complex.I * (η : ℂ) / (r : ℂ)) ^ 2)⁻¹ := by
  have heq : (fun t : ℝ ↦ (polyaLaguerreExpSqKernel r t : ℂ)) =
      fun t : ℝ ↦ ((polyaLaguerreExpKernel r ⋆[ContinuousLinearMap.mul ℝ ℝ]
        polyaLaguerreExpKernel r) t : ℂ) :=
    funext fun t ↦ by rw [convolution_polyaLaguerreExpKernel_eq r t]
  rw [heq, fourier_ofReal_convolution (integrable_polyaLaguerreExpKernel hr)
    (integrable_polyaLaguerreExpKernel hr) (abs_polyaLaguerreExpKernel_le hr),
    fourier_polyaLaguerreExpKernel hr η, ← inv_pow, sq]

private lemma polyaLaguerrePartialKernel_props {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (n : ℕ) :
    Continuous (polyaLaguerrePartialKernel (n + 1) a) ∧
      Integrable (polyaLaguerrePartialKernel (n + 1) a) ∧
      (∀ t, 0 ≤ polyaLaguerrePartialKernel (n + 1) a t) ∧
      (∀ t ≥ 0, polyaLaguerrePartialKernel (n + 1) a t = 0) ∧
      (∀ η : ℝ, 𝓕 (fun t : ℝ ↦ (polyaLaguerrePartialKernel (n + 1) a t : ℂ)) η =
        (polyaLaguerreSqPartial (n + 1) a (2 * Real.pi * Complex.I * (η : ℂ)))⁻¹) := by
  induction n with
  | zero =>
    refine ⟨continuous_polyaLaguerreExpSqKernel (a 0), integrable_polyaLaguerreExpSqKernel (ha 0),
      fun t ↦ ?_, fun t ht ↦ ?_, fun η ↦ ?_⟩
    · by_cases h : t < 0
      · simp only [polyaLaguerrePartialKernel, polyaLaguerreExpSqKernel_def, h, ite_true]
        have h1 : 0 ≤ -t := by linarith
        positivity
      · simp [polyaLaguerrePartialKernel, polyaLaguerreExpSqKernel_def, h]
    · simp [polyaLaguerrePartialKernel, polyaLaguerreExpSqKernel_def, not_lt.mpr ht]
    · rw [zero_add, polyaLaguerreSqPartial_one]
      exact fourier_polyaLaguerreExpSqKernel (ha 0) η
  | succ n ih =>
    rcases ih with ⟨_, hint, hnonneg, hsupp, hfour⟩
    have hψ_cont := continuous_polyaLaguerreExpSqKernel (a (n + 1))
    have hψ_int := integrable_polyaLaguerreExpSqKernel (ha (n + 1))
    have hψ_bd : ∀ t, |polyaLaguerreExpSqKernel (a (n + 1)) t| ≤ 2 * a (n + 1) := fun t ↦
      (Real.norm_eq_abs _).symm.trans_le (norm_polyaLaguerreExpSqKernel_le (ha (n + 1)) t)
    have hψ_bdd : BddAbove (range fun t ↦ ‖polyaLaguerreExpSqKernel (a (n + 1)) t‖) :=
      ⟨2 * a (n + 1), by rintro _ ⟨t, rfl⟩; exact norm_polyaLaguerreExpSqKernel_le (ha (n + 1)) t⟩
    rw [show n + 1 + 1 = n + 2 by rfl, polyaLaguerrePartialKernel_succ_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hψ_bdd.continuous_convolution_right_of_integrable
        (ContinuousLinearMap.mul ℝ ℝ) hint hψ_cont
    · exact hint.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hψ_int
    · intro t
      rw [MeasureTheory.convolution_def]
      refine integral_nonneg fun s ↦ mul_nonneg (hnonneg s) ?_
      by_cases h : t - s < 0
      · simp only [polyaLaguerreExpSqKernel_def, h, ite_true]
        have h1 : 0 ≤ -(t - s) := by linarith
        positivity
      · simp [polyaLaguerreExpSqKernel_def, h]
    · intro t ht
      rw [MeasureTheory.convolution_def]
      have hzero : (fun s : ℝ ↦
          (ContinuousLinearMap.mul ℝ ℝ) (polyaLaguerrePartialKernel (n + 1) a s)
            (polyaLaguerreExpSqKernel (a (n + 1)) (t - s))) = 0 := by
        ext s
        simp only [ContinuousLinearMap.mul_apply', Pi.zero_apply]
        by_cases hs : s < 0
        · simp [polyaLaguerreExpSqKernel_def, show ¬ t - s < 0 by linarith]
        · rw [hsupp s (not_lt.mp hs), zero_mul]
      rw [hzero]; simp
    · intro η
      rw [fourier_ofReal_convolution hint hψ_int hψ_bd η, hfour η,
        fourier_polyaLaguerreExpSqKernel (ha (n + 1)) η, ← mul_inv]
      conv_rhs => rw [show n + 2 = (n + 1) + 1 by rfl, polyaLaguerreSqPartial_succ]

/-- Continuity of `polyaLaguerrePartialKernel (n + 1) a` when `∀ j, 0 < a j`. -/
@[fun_prop]
theorem continuous_polyaLaguerrePartialKernel {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (n : ℕ) :
    Continuous (polyaLaguerrePartialKernel (n + 1) a) :=
  (polyaLaguerrePartialKernel_props ha n).1

/-- Integrability of `polyaLaguerrePartialKernel (n + 1) a` when `∀ j, 0 < a j`. -/
theorem integrable_polyaLaguerrePartialKernel {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (n : ℕ) :
    Integrable (polyaLaguerrePartialKernel (n + 1) a) :=
  (polyaLaguerrePartialKernel_props ha n).2.1

/-- Nonnegativity of `polyaLaguerrePartialKernel (n + 1) a` when `∀ j, 0 < a j`. -/
theorem polyaLaguerrePartialKernel_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (n : ℕ) (t : ℝ) :
    0 ≤ polyaLaguerrePartialKernel (n + 1) a t :=
  (polyaLaguerrePartialKernel_props ha n).2.2.1 t

/-- Vanishing of `polyaLaguerrePartialKernel (n + 1) a` on `[0, ∞)` when `∀ j, 0 < a j`. -/
theorem polyaLaguerrePartialKernel_eq_zero_of_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    polyaLaguerrePartialKernel (n + 1) a t = 0 :=
  (polyaLaguerrePartialKernel_props ha n).2.2.2.1 t ht

/-- Fourier transform of `polyaLaguerrePartialKernel (n + 1) a`:
`𝓕 K_{a, n+1} η = (polyaLaguerreSqPartial (n + 1) a (2 * π * I * η))⁻¹`. -/
theorem fourier_polyaLaguerrePartialKernel {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (n : ℕ) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ (polyaLaguerrePartialKernel (n + 1) a t : ℂ)) η =
      (polyaLaguerreSqPartial (n + 1) a (2 * Real.pi * Complex.I * (η : ℂ)))⁻¹ :=
  (polyaLaguerrePartialKernel_props ha n).2.2.2.2 η

/-- Bromwich integral representation of `polyaLaguerrePartialKernel (n + 1) a`. -/
theorem polyaLaguerrePartialKernel_eq_bromwich {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (n : ℕ) (t : ℝ) :
    (polyaLaguerrePartialKernel (n + 1) a t : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqPartial (n + 1) a (Complex.I * (y : ℂ)) := by
  obtain ⟨hcont, hint, _, _, hfour⟩ := polyaLaguerrePartialKernel_props ha n
  obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqPartial_norm_ge_vertical ha hsum (ξ := 0) ha
  have hF_int : Integrable (𝓕 (fun u : ℝ ↦ (polyaLaguerrePartialKernel (n + 1) a u : ℂ))) := by
    rw [show 𝓕 (fun u : ℝ ↦ (polyaLaguerrePartialKernel (n + 1) a u : ℂ)) =
        fun η : ℝ ↦ (polyaLaguerreSqPartial (n + 1) a (2 * Real.pi * Complex.I * η))⁻¹ from
      funext hfour]
    refine integrable_inv_of_norm_ge hc
      ((continuous_polyaLaguerreSqPartial (n + 1) a).comp (by fun_prop))
      (fun η ↦ polyaLaguerreSqPartial_ne_zero_of_re_lt ha
        (fun j ↦ by rw [re_two_pi_I_mul]; exact ha j) (n + 1)) fun η ↦ ?_
    have hbound := hlb (n + 1) (Nat.succ_pos n) (2 * Real.pi * η)
    have hpt : ((0 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (η : ℂ) := by push_cast; ring
    rwa [hpt] at hbound
  have hbr := fourierInv_eq_bromwich (fun u : ℝ ↦ (polyaLaguerrePartialKernel (n + 1) a u : ℂ))
    (Complex.continuous_ofReal.comp hcont) hint.ofReal
    (fun z ↦ (polyaLaguerreSqPartial (n + 1) a z)⁻¹) 0
    (fun η ↦ by
      rw [hfour η, Complex.ofReal_zero, zero_add, mul_comm Complex.I, mul_assoc]
      congr 2; ring)
    hF_int t
  simpa only [Complex.ofReal_zero, zero_add, div_eq_mul_inv] using hbr

/-- Pointwise convergence of the partial convolution kernels `polyaLaguerrePartialKernel (n + 1) a`
to `polyaLaguerreKernel a`. -/
theorem tendsto_polyaLaguerrePartialKernel {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ polyaLaguerrePartialKernel (n + 1) a t) atTop
      (𝓝 (polyaLaguerreKernel a t)) := by
  obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqPartial_norm_ge_vertical ha hsum (ξ := 0) ha
  let F : ℕ → ℝ → ℂ := fun n y ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
    polyaLaguerreSqPartial (n + 1) a (Complex.I * (y : ℂ))
  let F₀ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
    polyaLaguerreSqProd a (Complex.I * (y : ℂ))
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    ((by fun_prop : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))).div
      ((continuous_polyaLaguerreSqPartial (n + 1) a).comp (by fun_prop)) fun y ↦
        polyaLaguerreSqPartial_ne_zero_of_re_lt ha (fun j ↦ by simp [ha j]) (n + 1)
      ).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ y : ℝ, ‖F n y‖ ≤ c⁻¹ * (1 + y ^ 2)⁻¹ := fun n ↦
    ae_of_all _ fun y ↦ norm_cexp_I_mul_div_le hc (by simpa using hlb (n + 1) (Nat.succ_pos n) y)
  have hlim : ∀ᵐ y : ℝ, Tendsto (fun n : ℕ ↦ F n y) atTop (𝓝 (F₀ y)) := ae_of_all _ fun y ↦ by
    have hprod := (tendsto_polyaLaguerreSqPartial ha hsum (Complex.I * y)).comp
      (tendsto_add_atTop_nat 1)
    have hnz : polyaLaguerreSqProd a (Complex.I * y) ≠ 0 :=
      polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum fun j ↦ by simp [ha j]
    exact tendsto_const_nhds.div hprod hnz
  have hint_lim := tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ c⁻¹ * (1 + y ^ 2)⁻¹)
    hmeas (integrable_inv_one_add_sq.const_mul c⁻¹) hbound hlim
  have hre_lim := (Complex.continuous_re.continuousAt.tendsto.comp hint_lim).const_mul
    (2 * Real.pi)⁻¹
  refine hre_lim.congr' (Eventually.of_forall fun n ↦ ?_)
  have hbr := congrArg Complex.re (polyaLaguerrePartialKernel_eq_bromwich ha hsum n t)
  have hpi_eq : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_re, hpi_eq, Complex.re_ofReal_mul] at hbr
  exact hbr.symm

end PartialKernels

section PropertiesAndLaplace

/-- `PaperLib.Real.polyaLaguerreKernel` is everywhere nonnegative when `∀ j, 0 < a j` and
`Summable (fun j ↦ (a j)⁻¹)`. -/
theorem polyaLaguerreKernel_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    0 ≤ polyaLaguerreKernel a t :=
  ge_of_tendsto (tendsto_polyaLaguerrePartialKernel ha hsum t)
    (Eventually.of_forall fun n ↦ (polyaLaguerrePartialKernel_props ha n).2.2.1 t)

/-- `PaperLib.Real.polyaLaguerreKernel` vanishes on `[0, ∞)` when `∀ j, 0 < a j` and
`Summable (fun j ↦ (a j)⁻¹)`. -/
theorem polyaLaguerreKernel_eq_zero_of_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {t : ℝ} (ht : 0 ≤ t) :
    polyaLaguerreKernel a t = 0 :=
  tendsto_nhds_unique (tendsto_polyaLaguerrePartialKernel ha hsum t)
    (tendsto_const_nhds.congr fun n ↦ ((polyaLaguerrePartialKernel_props ha n).2.2.2.1 t ht).symm)

/-- `PaperLib.Real.polyaLaguerreKernel` is continuous on `ℝ` when `∀ j, 0 < a j` and
`Summable (fun j ↦ (a j)⁻¹)`. -/
@[fun_prop]
theorem continuous_polyaLaguerreKernel {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    Continuous (polyaLaguerreKernel a) := by
  obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqProd_norm_ge_vertical ha hsum (ξ := 0) ha
  rw [continuous_iff_continuousAt]
  intro t₀
  let F : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
    polyaLaguerreSqProd a (Complex.I * (y : ℂ))
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦ by
      simpa using
        (integrable_cexp_div_polyaLaguerreSqProd ha hsum (ξ := 0) ha t).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ y : ℝ, ‖F t y‖ ≤ c⁻¹ * (1 + y ^ 2)⁻¹ :=
    Eventually.of_forall fun t ↦
      ae_of_all _ fun y ↦ norm_cexp_I_mul_div_le hc (by simpa using hlb y)
  have hlim : ∀ᵐ y : ℝ, Tendsto (fun t : ℝ ↦ F t y) (𝓝 t₀) (𝓝 (F t₀ y)) := ae_of_all _ fun y ↦
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))).div_const
      _).continuousAt.tendsto
  have hint := tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ ↦ c⁻¹ * (1 + y ^ 2)⁻¹) hmeas hbound (integrable_inv_one_add_sq.const_mul c⁻¹) hlim
  exact (Complex.continuous_re.continuousAt.tendsto.comp hint).const_mul (2 * Real.pi)⁻¹

private lemma integrableOn_polyaLaguerreKernel_Iio {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    IntegrableOn (polyaLaguerreKernel a) (Iio 0) := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_min_of_summable_inv ha hsum
  obtain ⟨c₁, _, hdecay⟩ := polyaLaguerreKernel_le_exp ha hsum (ξ := a j₀ / 2)
    (fun j ↦ by linarith [ha j₀, hj₀ j])
  refine ((integrableOn_exp_mul_Iic (half_pos (ha j₀)) 0).mono_set
    Iio_subset_Iic_self |>.const_mul c₁).mono'
    (continuous_polyaLaguerreKernel ha hsum).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Iio fun t _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (polyaLaguerreKernel_nonneg ha hsum t)]
  exact hdecay t

private lemma integrable_polyaLaguerreKernel {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    Integrable (polyaLaguerreKernel a) :=
  integrable_Iio_of_zero_on_Ici (integrableOn_polyaLaguerreKernel_Iio ha hsum)
    (fun _ ht ↦ polyaLaguerreKernel_eq_zero_of_nonneg ha hsum ht)

/-- **Bilateral Laplace inversion for `PaperLib.Real.polyaLaguerreKernel`**: for every `z : ℂ` with
`∀ j, z.re < a j`,
`∫ t in Set.Iio 0, Complex.exp (-z * t) * polyaLaguerreKernel a t =`
`(polyaLaguerreSqProd a z)⁻¹`. -/
theorem integral_exp_neg_mul_polyaLaguerreKernel_eq_inv {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {z : ℂ} (hz : ∀ j, z.re < a j) :
    ∫ t in Set.Iio (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (polyaLaguerreKernel a t : ℂ) =
      (polyaLaguerreSqProd a z)⁻¹ := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_min_of_summable_inv ha hsum
  set σ : ℝ := z.re
  set u : ℝ := z.im
  set ξ : ℝ := (σ + a j₀) / 2
  have hξ_gt : σ < ξ := by dsimp [ξ]; linarith [hz j₀]
  have hξ_lt : ∀ j : ℕ, ξ < a j := fun j ↦
    (show ξ < a j₀ by dsimp [ξ]; linarith [hz j₀]).trans_le (hj₀ j)
  have hσ_lt : ∀ j : ℕ, σ < a j := fun j ↦ hz j
  let G : ℝ → ℂ := fun η ↦
    (polyaLaguerreSqProd a ((σ : ℂ) + Complex.I * (2 * Real.pi * (η : ℂ))))⁻¹
  have hG_cont : Continuous G := by
    refine Continuous.inv₀
      ((continuous_polyaLaguerreSqProd ha hsum).comp (by fun_prop)) fun η ↦ ?_
    refine polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum fun j ↦ ?_
    simpa [re_I_mul_two_pi] using hσ_lt j
  have hG_int : Integrable G := by
    obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqProd_norm_ge_vertical ha hsum hσ_lt
    refine integrable_inv_of_norm_ge hc
      ((continuous_polyaLaguerreSqProd ha hsum).comp (by fun_prop))
      (fun η ↦ polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum fun j ↦ by
        simpa [re_I_mul_two_pi] using hσ_lt j) fun η ↦ ?_
    have hpt : (σ : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) =
        (σ : ℂ) + Complex.I * (2 * Real.pi * (η : ℂ)) := by push_cast; rfl
    simpa [hpt] using hlb (2 * Real.pi * η)
  let h : ℝ → ℂ := fun t ↦ ((Real.exp (-σ * t) * polyaLaguerreKernel a t : ℝ) : ℂ)
  have hinvG : 𝓕⁻ G = h := by
    ext t
    rw [Real.fourierInv_eq']
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul, G]
    have hscale := Measure.integral_comp_mul_left (fun y : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          polyaLaguerreSqProd a ((σ : ℂ) + Complex.I * (y : ℂ))) (2 * Real.pi)
    have hintegrand : (fun η : ℝ ↦ Complex.exp (↑(2 * Real.pi * (t * η)) * Complex.I) *
          (polyaLaguerreSqProd a ((σ : ℂ) + Complex.I * (2 * Real.pi * (η : ℂ))))⁻¹) =
        fun η : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((2 * Real.pi * η : ℝ) : ℂ)) /
          polyaLaguerreSqProd a ((σ : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
      ext η; rw [div_eq_mul_inv]; congr 2 <;> [push_cast; push_cast] <;> ring
    rw [hintegrand, hscale, abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul]
    have hsh := ofReal_polyaLaguerreKernel_eq_shifted ha hsum hσ_lt t
    have hexp_mul : (Real.exp (-σ * t) : ℂ) * (Real.exp (σ * t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -σ * t + σ * t = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    have hpi_eq : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
    dsimp [h]
    rw [Complex.ofReal_mul, hsh, hpi_eq]
    linear_combination -((2 * Real.pi : ℂ)⁻¹ *
      (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
        polyaLaguerreSqProd a ((σ : ℂ) + Complex.I * (y : ℂ))) * hexp_mul)
  have hh_int : Integrable h := by
    obtain ⟨cξ, _, hdecay⟩ := polyaLaguerreKernel_le_exp ha hsum hξ_lt
    have hcont_h : Continuous h := by
      have := continuous_polyaLaguerreKernel ha hsum
      fun_prop
    have h_Iio : IntegrableOn h (Iio 0) := by
      refine (((integrableOn_exp_mul_Iic (sub_pos.mpr hξ_gt) 0).mono_set
        Iio_subset_Iic_self).const_mul cξ).ofReal.mono' hcont_h.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Iio fun t _ ↦ ?_)
      dsimp [h]
      rw [Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (polyaLaguerreKernel_nonneg ha hsum t))]
      calc Real.exp (-σ * t) * polyaLaguerreKernel a t
          ≤ Real.exp (-σ * t) * (cξ * Real.exp (ξ * t)) :=
            mul_le_mul_of_nonneg_left (hdecay t) (Real.exp_pos _).le
        _ = cξ * Real.exp ((ξ - σ) * t) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    exact integrable_Iio_of_zero_on_Ici h_Iio fun t ht ↦ by
      simp [h, polyaLaguerreKernel_eq_zero_of_nonneg ha hsum ht]
  have hFG_int : Integrable (𝓕 G) := by
    have heq : 𝓕 G = fun η ↦ h (-η) := by
      ext η; rw [← neg_neg η, ← Real.fourierInv_eq_fourier_neg, hinvG, neg_neg]
    rw [heq]
    exact hh_int.comp_neg
  have hfourier := hG_cont.fourier_fourierInv_eq hG_int hFG_int
  rw [hinvG] at hfourier
  have heval := congrFun hfourier (u / (2 * Real.pi))
  have hLHS : 𝓕 h (u / (2 * Real.pi)) =
      ∫ t in Set.Iio (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (polyaLaguerreKernel a t : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * (u / (2 * Real.pi))) * Complex.I) • h t) =
        (Iio 0).indicator (fun t : ℝ ↦
          Complex.exp (-z * (t : ℂ)) * (polyaLaguerreKernel a t : ℂ)) := by
      ext t
      by_cases ht : t < 0
      · simp only [mem_Iio, ht, indicator_of_mem, smul_eq_mul, h, Complex.ofReal_mul,
          Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
        congr 2
        have hz_eq : z = (σ : ℂ) + Complex.I * (u : ℂ) := by apply Complex.ext <;> simp [σ, u]
        rw [hz_eq]; push_cast; field_simp [Real.pi_ne_zero]; ring
      · simp only [mem_Iio, ht, not_false_eq_true, indicator_of_notMem, smul_eq_mul, h]
        rw [polyaLaguerreKernel_eq_zero_of_nonneg ha hsum (not_lt.mp ht), mul_zero,
          Complex.ofReal_zero, mul_zero]
    rw [hsplit, integral_indicator measurableSet_Iio]
  have hRHS : G (u / (2 * Real.pi)) = (polyaLaguerreSqProd a z)⁻¹ := by
    dsimp [G]
    have hz_eq : (σ : ℂ) + Complex.I * (2 * Real.pi * ((u / (2 * Real.pi) : ℝ) : ℂ)) = z := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.ext (by simp [σ]) (by simp [u])
    rw [hz_eq]
  rw [← hLHS, heval, hRHS]

end PropertiesAndLaplace

section Antiderivative

/-- The order-one-zero antiderivative of `PaperLib.Real.polyaLaguerreKernel`, defined by
`if t < 0 then - ∫ u in t..0, polyaLaguerreKernel a u else 0`. -/
noncomputable def polyaLaguerreAntiDeriv (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then -∫ u in t..0, polyaLaguerreKernel a u else 0

/-- Definitional unfolding of `PaperLib.Real.polyaLaguerreAntiDeriv`. -/
theorem polyaLaguerreAntiDeriv_def (a : ℕ → ℝ) (t : ℝ) :
    polyaLaguerreAntiDeriv a t =
      if t < 0 then -∫ u in t..0, polyaLaguerreKernel a u else 0 := by rfl

@[simp]
theorem polyaLaguerreAntiDeriv_eq_zero_of_nonneg (a : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    polyaLaguerreAntiDeriv a t = 0 := by
  simp [polyaLaguerreAntiDeriv_def, not_lt.mpr ht]

/-- Uniform representation `polyaLaguerreAntiDeriv a t = ∫ u in 0..t, polyaLaguerreKernel a u`
on all of `ℝ` when `∀ j, 0 < a j` and `Summable (fun j ↦ (a j)⁻¹)`. -/
theorem polyaLaguerreAntiDeriv_eq_integral_zero {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    polyaLaguerreAntiDeriv a t = ∫ u in (0 : ℝ)..t, polyaLaguerreKernel a u := by
  by_cases ht : t < 0
  · rw [polyaLaguerreAntiDeriv_def]
    simp only [ht, ite_true]
    rw [intervalIntegral.integral_symm 0 t, neg_neg]
  · have hnn : 0 ≤ t := not_lt.mp ht
    rw [polyaLaguerreAntiDeriv_eq_zero_of_nonneg a hnn, intervalIntegral.integral_of_le hnn]
    have hcongr : EqOn (polyaLaguerreKernel a) 0 (Ioc 0 t) := fun u hu ↦
      polyaLaguerreKernel_eq_zero_of_nonneg ha hsum hu.1.le
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    simp

/-- `PaperLib.Real.polyaLaguerreAntiDeriv` is everywhere nonpositive when `∀ j, 0 < a j` and
`Summable (fun j ↦ (a j)⁻¹)`. -/
theorem polyaLaguerreAntiDeriv_nonpos {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    polyaLaguerreAntiDeriv a t ≤ 0 := by
  by_cases ht : t < 0
  · rw [polyaLaguerreAntiDeriv_def]
    simp only [ht, ite_true, neg_nonpos]
    exact intervalIntegral.integral_nonneg ht.le fun u _ ↦ polyaLaguerreKernel_nonneg ha hsum u
  · rw [polyaLaguerreAntiDeriv_eq_zero_of_nonneg a (not_lt.mp ht)]

/-- `PaperLib.Real.polyaLaguerreAntiDeriv` has derivative `PaperLib.Real.polyaLaguerreKernel a t`
everywhere on `ℝ`. -/
theorem hasDerivAt_polyaLaguerreAntiDeriv {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    HasDerivAt (polyaLaguerreAntiDeriv a) (polyaLaguerreKernel a t) t := by
  have hcont := continuous_polyaLaguerreKernel ha hsum
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  exact hderiv.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ polyaLaguerreAntiDeriv_eq_integral_zero ha hsum u)

/-- `PaperLib.Real.polyaLaguerreAntiDeriv` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_polyaLaguerreAntiDeriv {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    Continuous (polyaLaguerreAntiDeriv a) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_polyaLaguerreAntiDeriv ha hsum t).continuousAt

/-- Total mass of `PaperLib.Real.polyaLaguerreKernel`:
`∫ t in Set.Iio 0, polyaLaguerreKernel a t = 1`. -/
theorem integral_polyaLaguerreKernel_eq_one {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) :
    ∫ t in Set.Iio (0 : ℝ), polyaLaguerreKernel a t = 1 := by
  have h := integral_exp_neg_mul_polyaLaguerreKernel_eq_inv ha hsum (z := 0)
    (fun j ↦ by simpa using ha j)
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul, polyaLaguerreSqProd_zero,
    inv_one] at h
  have hre := congrArg Complex.re h
  have hint_c : IntegrableOn (fun t : ℝ ↦ (polyaLaguerreKernel a t : ℂ)) (Iio 0) :=
    (integrableOn_polyaLaguerreKernel_Iio ha hsum).ofReal
  have hcom := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcom
  exact hcom.trans (by simpa using hre)

/-- Uniform bound `|polyaLaguerreAntiDeriv a t| ≤ 1`. -/
theorem abs_polyaLaguerreAntiDeriv_le_one {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    |polyaLaguerreAntiDeriv a t| ≤ 1 := by
  rw [abs_of_nonpos (polyaLaguerreAntiDeriv_nonpos ha hsum t)]
  by_cases ht : t < 0
  · rw [polyaLaguerreAntiDeriv_def]
    simp only [ht, ite_true, neg_neg, intervalIntegral.integral_of_le ht.le]
    calc ∫ u in Ioc t 0, polyaLaguerreKernel a u
        ≤ ∫ u in Iic 0, polyaLaguerreKernel a u :=
          setIntegral_mono_set
            (integrableOn_Iic_of_Iio (integrableOn_polyaLaguerreKernel_Iio ha hsum))
            (ae_of_all _ fun u ↦ polyaLaguerreKernel_nonneg ha hsum u) (.of_forall fun _ hu ↦ hu.2)
      _ = ∫ u in Iio 0, polyaLaguerreKernel a u := integral_Iic_eq_integral_Iio
      _ = 1 := integral_polyaLaguerreKernel_eq_one ha hsum
  · rw [polyaLaguerreAntiDeriv_eq_zero_of_nonneg a (not_lt.mp ht), neg_zero]
    exact zero_le_one

/-- **Laplace transform of `PaperLib.Real.polyaLaguerreAntiDeriv`**: for every `z : ℂ` with
`z.re < 0`, `∫ t in Set.Iio 0, Complex.exp (-z * t) * polyaLaguerreAntiDeriv a t =
(z * polyaLaguerreSqProd a z)⁻¹`. -/
theorem integral_exp_neg_mul_polyaLaguerreAntiDeriv_eq_inv {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) {z : ℂ} (hz : z.re < 0) :
    ∫ t in Set.Iio (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (polyaLaguerreAntiDeriv a t : ℂ) =
      (z * polyaLaguerreSqProd a z)⁻¹ := by
  have hz_ne : z ≠ 0 := fun h0 ↦ hz.ne (by simp [h0])
  let u : ℝ → ℂ := fun t ↦ (polyaLaguerreAntiDeriv a t : ℂ)
  let u' : ℝ → ℂ := fun t ↦ (polyaLaguerreKernel a t : ℂ)
  let v : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ))
  let v' : ℝ → ℂ := fun t ↦ -z * Complex.exp (-z * (t : ℂ))
  have huv' : IntegrableOn (u * v') (Iic 0) := by
    have hcont : Continuous (u * v') := by
      have := continuous_polyaLaguerreAntiDeriv ha hsum; fun_prop
    refine ((integrableOn_exp_mul_Iic (neg_pos.mpr hz) 0).const_mul ‖z‖).mono'
      hcont.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Iic fun t _ ↦ ?_)
    simp only [Pi.mul_apply, u, v', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    calc |polyaLaguerreAntiDeriv a t| * (‖z‖ * Real.exp (-z.re * t))
        ≤ 1 * (‖z‖ * Real.exp (-z.re * t)) :=
          mul_le_mul_of_nonneg_right (abs_polyaLaguerreAntiDeriv_le_one ha hsum t) (by positivity)
      _ = ‖z‖ * Real.exp (-z.re * t) := one_mul _
  have hu'v : IntegrableOn (u' * v) (Iic 0) := by
    obtain ⟨c, _, hdecay⟩ := polyaLaguerreKernel_le_exp ha hsum (ξ := 0) ha
    have hcont : Continuous (u' * v) := by
      have := continuous_polyaLaguerreKernel ha hsum; fun_prop
    refine ((integrableOn_exp_mul_Iic (neg_pos.mpr hz) 0).const_mul c).mono'
      hcont.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Iic fun t _ ↦ ?_)
    simp only [Pi.mul_apply, u', v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal,
      abs_of_nonneg (polyaLaguerreKernel_nonneg ha hsum t)]
    simpa using mul_le_mul_of_nonneg_right (hdecay t) (Real.exp_pos _).le
  have hzero : Tendsto (u * v) (𝓝[<] 0) (𝓝 0) := by
    have hcont : Continuous (u * v) := by
      have := continuous_polyaLaguerreAntiDeriv ha hsum; fun_prop
    exact (by simp [u] : (u * v) 0 = 0) ▸ hcont.continuousAt.continuousWithinAt
  have hbot : Tendsto (u * v) atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (neg_pos.mpr hz))))
    simp only [Pi.mul_apply, u, v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    simpa using mul_le_mul_of_nonneg_right (abs_polyaLaguerreAntiDeriv_le_one ha hsum t)
      (Real.exp_pos _).le
  have hibp := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul
    (fun t _ ↦ (hasDerivAt_polyaLaguerreAntiDeriv ha hsum t).ofReal_comp)
    (fun t _ ↦ by
      simpa [v, v', mul_comm (Complex.exp _)] using
        ((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp)
    huv' hu'v hzero hbot
  have hlhs : ∫ t in Iic (0 : ℝ), u t * v' t = (-z) * ∫ t in Set.Iio (0 : ℝ),
      Complex.exp (-z * (t : ℂ)) * (polyaLaguerreAntiDeriv a t : ℂ) := by
    rw [integral_Iic_eq_integral_Iio, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iio fun t _ ↦ by dsimp [u, v']; ring
  have hrhs : ∫ t in Iic (0 : ℝ), u' t * v t = (polyaLaguerreSqProd a z)⁻¹ := by
    rw [integral_Iic_eq_integral_Iio, ← integral_exp_neg_mul_polyaLaguerreKernel_eq_inv ha hsum
      (fun j ↦ hz.trans (ha j))]
    exact setIntegral_congr_fun measurableSet_Iio fun t _ ↦ by dsimp [u', v]; ring
  rw [sub_self, zero_sub, hlhs, hrhs] at hibp
  have hmul := congrArg ((-z)⁻¹ * ·) hibp
  rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hz_ne), one_mul] at hmul
  rw [hmul, mul_inv]; ring

/-- Shifted Bromwich contour formula at `ξ = -1` for `PaperLib.Real.polyaLaguerreAntiDeriv`. -/
theorem polyaLaguerreAntiDeriv_eq_shifted_neg_one {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    polyaLaguerreAntiDeriv a t =
      (2 * Real.pi)⁻¹ * Real.exp (-t) *
        (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) /
          ((-1 + Complex.I * (y : ℂ)) *
            polyaLaguerreSqProd a (-1 + Complex.I * (y : ℂ)))).re := by
  let h₁ : ℝ → ℂ := fun u ↦ ((Real.exp u * polyaLaguerreAntiDeriv a u : ℝ) : ℂ)
  have hh₁_cont : Continuous h₁ := by
    have := continuous_polyaLaguerreAntiDeriv ha hsum; fun_prop
  have hh₁_int : Integrable h₁ := by
    refine integrable_Iio_of_zero_on_Ici (((integrableOn_exp_mul_Iic one_pos 0).mono_set
      Iio_subset_Iic_self).ofReal.mono' hh₁_cont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Iio fun u _ ↦ ?_)) fun u hu ↦ by
        simp [h₁, polyaLaguerreAntiDeriv_eq_zero_of_nonneg a hu]
    simp only [h₁, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u),
      one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos u).le (abs_polyaLaguerreAntiDeriv_le_one ha hsum u)
  have hfour_eq : ∀ η : ℝ, 𝓕 h₁ η =
      ((-1 + Complex.I * (2 * Real.pi * (η : ℂ))) *
        polyaLaguerreSqProd a (-1 + Complex.I * (2 * Real.pi * (η : ℂ))))⁻¹ := fun η ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    let z : ℂ := -1 + Complex.I * (2 * Real.pi * (η : ℂ))
    have hsplit : (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * η) * Complex.I) • h₁ u) =
        (Iio 0).indicator (fun u : ℝ ↦
          Complex.exp (-z * (u : ℂ)) * (polyaLaguerreAntiDeriv a u : ℂ)) := by
      ext u; by_cases hu : u < 0
      · simp only [mem_Iio, hu, indicator_of_mem, smul_eq_mul, h₁, Complex.ofReal_mul,
          Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
        congr 2; dsimp [z]; push_cast; ring
      · simp only [mem_Iio, hu, not_false_eq_true, indicator_of_notMem, smul_eq_mul, h₁]
        rw [polyaLaguerreAntiDeriv_eq_zero_of_nonneg a (not_lt.mp hu), mul_zero,
          Complex.ofReal_zero, mul_zero]
    rw [hsplit, integral_indicator measurableSet_Iio]
    exact integral_exp_neg_mul_polyaLaguerreAntiDeriv_eq_inv ha hsum (by simp [z])
  have hF_int : Integrable (𝓕 h₁) := by
    obtain ⟨c, hc, hlb⟩ := polyaLaguerreSqProd_norm_ge_vertical ha hsum
      (ξ := -1) (fun j ↦ by linarith [ha j])
    rw [show 𝓕 h₁ = fun η : ℝ ↦ ((-1 + Complex.I * (2 * Real.pi * (η : ℂ))) *
        polyaLaguerreSqProd a (-1 + Complex.I * (2 * Real.pi * (η : ℂ))))⁻¹ from
      funext hfour_eq]
    refine integrable_inv_of_norm_ge hc
      ((by fun_prop : Continuous fun η : ℝ ↦ -1 + Complex.I * (2 * Real.pi * (η : ℂ))).mul
        ((continuous_polyaLaguerreSqProd ha hsum).comp (by fun_prop)))
      (fun η ↦ mul_ne_zero (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
        (polyaLaguerreSqProd_ne_zero_of_re_lt ha hsum fun j ↦ by
          simp only [Complex.add_re, Complex.neg_re, Complex.one_re, re_I_mul_two_pi, add_zero]
          linarith [ha j])) fun η ↦ ?_
    have hge := hlb (2 * Real.pi * η)
    rw [show ((-1 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) =
        -1 + Complex.I * (2 * Real.pi * (η : ℂ)) by push_cast; rfl] at hge
    have hlin : (1 : ℝ) ≤ ‖-1 + Complex.I * (2 * Real.pi * (η : ℂ))‖ := by
      have hre : (-1 + Complex.I * (2 * Real.pi * (η : ℂ))).re = -1 := by simp
      calc (1 : ℝ) = |(-1 + Complex.I * (2 * Real.pi * (η : ℂ))).re| := by rw [hre]; norm_num
        _ ≤ ‖-1 + Complex.I * (2 * Real.pi * (η : ℂ))‖ := Complex.abs_re_le_norm _
    rw [norm_mul]
    exact (le_mul_of_one_le_left (by positivity) hlin).trans
      (mul_le_mul_of_nonneg_left hge (norm_nonneg _))
  have hre_eq := congrArg Complex.re (fourierInv_eq_bromwich h₁ hh₁_cont hh₁_int
    (fun z ↦ (z * polyaLaguerreSqProd a z)⁻¹) (-1)
    (fun η ↦ by simpa using hfour_eq η) hF_int t)
  have hpi_eq : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [h₁, Complex.ofReal_re, hpi_eq, Complex.re_ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_one, ← div_eq_mul_inv] at hre_eq
  calc polyaLaguerreAntiDeriv a t
      = Real.exp (-t) * (Real.exp t * polyaLaguerreAntiDeriv a t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = _ := by rw [hre_eq]; ring

end Antiderivative

section Witnesses

private lemma summable_inv_sq_succ' : Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
  exact h.congr fun j ↦ by simp

/-- Positive witness for `a j = (j + 1) ^ 2`: the kernel is nonnegative, vanishes on `[0, ∞)`,
is continuous, and its bilateral Laplace transform at `-1` evaluates to `(π / sinh π) ^ 2`. -/
private theorem polyaLaguerreKernel_sq_succ_witness :
    (∀ t, 0 ≤ polyaLaguerreKernel (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) t) ∧
      (∀ t ≥ 0, polyaLaguerreKernel (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) t = 0) ∧
      Continuous (polyaLaguerreKernel (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2)) ∧
      ∫ t in Set.Iio (0 : ℝ),
        Real.exp t * polyaLaguerreKernel (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) t =
        (Real.pi / Real.sinh Real.pi) ^ 2 := by
  let a : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) ^ 2
  have ha : ∀ j : ℕ, 0 < a j := fun j ↦ by dsimp [a]; positivity
  refine ⟨polyaLaguerreKernel_nonneg ha summable_inv_sq_succ',
    fun t ht ↦ polyaLaguerreKernel_eq_zero_of_nonneg ha summable_inv_sq_succ' ht,
    continuous_polyaLaguerreKernel ha summable_inv_sq_succ', ?_⟩
  have hlap := integral_exp_neg_mul_polyaLaguerreKernel_eq_inv ha summable_inv_sq_succ' (z := -1)
    (fun j ↦ by simp only [Complex.neg_re, Complex.one_re]; linarith [ha j])
  have hprod : polyaLaguerreSqProd a (-1) = ((Real.sinh Real.pi / Real.pi) ^ 2 : ℝ) := by
    have hs := polyaLaguerreSqProd_sq_succ_eq_sin_div (w := Complex.I) Complex.I_ne_zero
    rw [Complex.I_sq] at hs
    change polyaLaguerreSqProd a (-1) = _
    rw [hs, Complex.sin_mul_I]
    have hdiv : (Complex.sinh (Real.pi : ℂ) * Complex.I) / ((Real.pi : ℂ) * Complex.I) =
        ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) := by
      rw [mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_sinh]
      push_cast; rfl
    rw [hdiv]; push_cast; rfl
  rw [hprod] at hlap
  have hre := congrArg Complex.re hlap
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ Real.exp t * polyaLaguerreKernel a t) (Iio 0) := by
    obtain ⟨c, _, hdecay⟩ := polyaLaguerreKernel_le_exp ha summable_inv_sq_succ' (ξ := 0) ha
    have hcont : Continuous (fun t : ℝ ↦ Real.exp t * polyaLaguerreKernel a t) := by
      have hkc := continuous_polyaLaguerreKernel ha summable_inv_sq_succ'; fun_prop
    refine ((integrableOn_exp_mul_Iic one_pos 0).mono_set Iio_subset_Iic_self |>.const_mul c
      ).mono' hcont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Iio fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (polyaLaguerreKernel_nonneg ha summable_inv_sq_succ' t))]
    have ht0 := hdecay t
    simp only [zero_mul, Real.exp_zero, mul_one] at ht0
    simpa [mul_comm c] using mul_le_mul_of_nonneg_left ht0 (Real.exp_pos t).le
  have hLHS : (∫ t in Set.Iio (0 : ℝ),
      Complex.exp (-(-1 : ℂ) * (t : ℂ)) * (polyaLaguerreKernel a t : ℂ)).re =
      ∫ t in Set.Iio (0 : ℝ), Real.exp t * polyaLaguerreKernel a t := by
    simpa using re_integral_cexp_mul_ofReal_Iio (x := 1) (by simpa using hint_Iio)
  rw [← hLHS, hre]
  rw [← Complex.ofReal_inv, Complex.ofReal_re, div_pow, inv_div, ← div_pow]

private noncomputable def negRootTail (j : ℕ) : ℝ :=
  (((j : ℝ) + 1) + 1) ^ 2

private lemma pos_negRootTail (j : ℕ) : 0 < negRootTail j := by
  dsimp [negRootTail]; positivity

private lemma summable_inv_negRootTail : Summable (fun j : ℕ ↦ (negRootTail j)⁻¹) :=
  (summable_inv_sq_succ'.comp_injective Nat.succ_injective).congr fun j ↦ by
    dsimp [negRootTail]; push_cast; rfl

private noncomputable def posExpSq (s : ℝ) : ℝ :=
  if 0 < s then s * Real.exp (-s) else 0

private lemma continuous_posExpSq : Continuous posExpSq := by
  have heq : posExpSq = fun s : ℝ ↦ max s 0 * Real.exp (-s) := by
    ext s; by_cases hs : 0 < s
    · simp [posExpSq, hs, max_eq_left hs.le]
    · simp [posExpSq, hs, max_eq_right (not_lt.mp hs)]
  rw [heq]; fun_prop

private lemma integrable_posExpSq : Integrable posExpSq :=
  (integrable_polyaLaguerreExpSqKernel one_pos).comp_neg.congr (ae_of_all _ fun s ↦ by
    by_cases hs : 0 < s <;> simp [posExpSq, polyaLaguerreExpSqKernel_def, hs])

private lemma neg_root_prod_factor (z : ℂ) :
    polyaLaguerreSqProd (fun j : ℕ ↦ if j = 0 then -1 else ((j : ℝ) + 1) ^ 2) z =
      (1 + z) ^ 2 * polyaLaguerreSqProd negRootTail z := by
  let a : ℕ → ℝ := fun j ↦ if j = 0 then -1 else ((j : ℝ) + 1) ^ 2
  have ha_eq_b : ∀ j : ℕ, a (j + 1) = negRootTail j := fun j ↦ by
    dsimp [a, negRootTail]; push_cast; rfl
  have hsum_a : Summable (fun j : ℕ ↦ ‖(1 - z / (a j : ℂ)) ^ 2 - 1‖) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_polyaLaguerreSqFactor_sub_one pos_negRootTail
      summable_inv_negRootTail z).congr fun j ↦ by rw [ha_eq_b j]
  have hm_a : Multipliable (fun j : ℕ ↦ (1 - z / (a j : ℂ)) ^ 2) := by
    simpa only [add_sub_cancel] using _root_.multipliable_one_add_of_summable
      (f := fun j ↦ (1 - z / (a j : ℂ)) ^ 2 - 1) hsum_a
  have ht_lhs : Tendsto (fun N : ℕ ↦ polyaLaguerreSqPartial (N + 1) a z) atTop
      (𝓝 (polyaLaguerreSqProd a z)) := by
    simpa only [Function.comp_def, polyaLaguerreSqPartial_def,
      polyaLaguerreSqProd_def] using
      hm_a.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have ht_rhs : Tendsto (fun N : ℕ ↦ (1 + z) ^ 2 * polyaLaguerreSqPartial N negRootTail z)
      atTop (𝓝 ((1 + z) ^ 2 * polyaLaguerreSqProd negRootTail z)) :=
    (tendsto_polyaLaguerreSqPartial pos_negRootTail summable_inv_negRootTail z).const_mul _
  have hpart_eq : ∀ N : ℕ, polyaLaguerreSqPartial (N + 1) a z =
      (1 + z) ^ 2 * polyaLaguerreSqPartial N negRootTail z := fun N ↦ by
    rw [polyaLaguerreSqPartial_def, Finset.prod_range_succ',
      polyaLaguerreSqPartial_def, mul_comm]
    congr 1
    · simp [a, div_neg, sub_neg_eq_add]
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [ha_eq_b j]
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun N ↦ (hpart_eq N).symm)

private lemma negRootTail_kernel_abs_le :
    ∃ c_bd : ℝ, ∀ u : ℝ, |polyaLaguerreKernel negRootTail u| ≤ c_bd := by
  obtain ⟨c_bd, _, hKb_decay⟩ :=
    polyaLaguerreKernel_le_exp pos_negRootTail summable_inv_negRootTail (ξ := 0) pos_negRootTail
  refine ⟨c_bd, fun u ↦ ?_⟩
  rw [abs_of_nonneg (polyaLaguerreKernel_nonneg pos_negRootTail summable_inv_negRootTail u)]
  simpa only [zero_mul, Real.exp_zero, mul_one] using hKb_decay u

private lemma neg_root_kernel_eq_conv (t : ℝ) :
    (posExpSq ⋆[ContinuousLinearMap.mul ℝ ℝ] polyaLaguerreKernel negRootTail) t =
      polyaLaguerreKernel (fun j : ℕ ↦ if j = 0 then -1 else ((j : ℝ) + 1) ^ 2) t := by
  let a : ℕ → ℝ := fun j ↦ if j = 0 then -1 else ((j : ℝ) + 1) ^ 2
  have hφ_bdd : BddAbove (range fun s ↦ ‖posExpSq s‖) := ⟨2, by
    rintro _ ⟨s, rfl⟩
    have hle := norm_polyaLaguerreExpSqKernel_le one_pos (-s)
    have heq : posExpSq s = polyaLaguerreExpSqKernel 1 (-s) := by
      by_cases hs : 0 < s <;> simp [posExpSq, polyaLaguerreExpSqKernel_def, hs]
    dsimp only; rw [heq]; linarith⟩
  have hφ_four : ∀ η : ℝ, 𝓕 (fun s : ℝ ↦ (posExpSq s : ℂ)) η =
      ((1 + 2 * Real.pi * Complex.I * (η : ℂ)) ^ 2)⁻¹ := fun η ↦ by
    have hneg : (fun s : ℝ ↦ (posExpSq s : ℂ)) =
        fun s : ℝ ↦ (polyaLaguerreExpSqKernel 1 (-s) : ℂ) := funext fun s ↦ by
      by_cases hs : 0 < s <;> simp [posExpSq, polyaLaguerreExpSqKernel_def, hs]
    rw [hneg, Real.fourier_real_eq_integral_exp_smul]
    have hswap := integral_neg_eq_self (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * η) *
      Complex.I) • (polyaLaguerreExpSqKernel 1 (-s) : ℂ)) volume
    have h1 : ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * η) * Complex.I) •
          (polyaLaguerreExpSqKernel 1 (-s) : ℂ) =
        𝓕 (fun s : ℝ ↦ (polyaLaguerreExpSqKernel 1 s : ℂ)) (-η) := by
      rw [← hswap, Real.fourier_real_eq_integral_exp_smul]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by simp only [neg_neg, neg_mul, mul_neg])
    rw [h1, fourier_polyaLaguerreExpSqKernel one_pos (-η)]
    congr 2; push_cast; ring
  let Kb : ℝ → ℝ := polyaLaguerreKernel negRootTail
  have hKb_int : Integrable Kb :=
    integrable_polyaLaguerreKernel pos_negRootTail summable_inv_negRootTail
  have hKb_four : ∀ η : ℝ, 𝓕 (fun u : ℝ ↦ (Kb u : ℂ)) η =
      (polyaLaguerreSqProd negRootTail (2 * Real.pi * Complex.I * (η : ℂ)))⁻¹ := fun η ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (fun u : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * u * η) * Complex.I) • (Kb u : ℂ)) =
        (Iio 0).indicator (fun u : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)) * (u : ℂ)) * (Kb u : ℂ)) := by
      ext u; by_cases hu : u < 0
      · simp only [mem_Iio, hu, indicator_of_mem, smul_eq_mul]; congr 2; push_cast; ring
      · simp only [mem_Iio, hu, not_false_eq_true, indicator_of_notMem, smul_eq_mul, Kb]
        rw [polyaLaguerreKernel_eq_zero_of_nonneg pos_negRootTail summable_inv_negRootTail
          (not_lt.mp hu), Complex.ofReal_zero, mul_zero]
    rw [hsplit, integral_indicator measurableSet_Iio]
    exact integral_exp_neg_mul_polyaLaguerreKernel_eq_inv pos_negRootTail summable_inv_negRootTail
      fun j ↦ by rw [re_two_pi_I_mul]; exact pos_negRootTail j
  obtain ⟨c_bd, hKb_abs_bd⟩ := negRootTail_kernel_abs_le
  let g : ℝ → ℝ := posExpSq ⋆[ContinuousLinearMap.mul ℝ ℝ] Kb
  have hg_cont : Continuous g := hφ_bdd.continuous_convolution_left_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ) continuous_posExpSq hKb_int
  have hg_int : Integrable g :=
    integrable_posExpSq.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hKb_int
  have hg_four : ∀ η : ℝ, 𝓕 (fun x : ℝ ↦ (g x : ℂ)) η =
      (polyaLaguerreSqProd a (2 * Real.pi * Complex.I * (η : ℂ)))⁻¹ := fun η ↦ by
    rw [fourier_ofReal_convolution integrable_posExpSq hKb_int hKb_abs_bd η,
      hφ_four η, hKb_four η, neg_root_prod_factor, mul_inv]
  have hFg_int : Integrable (𝓕 (fun x : ℝ ↦ (g x : ℂ))) := by
    obtain ⟨cb, hcb, hlb_b⟩ := polyaLaguerreSqProd_norm_ge_vertical
      pos_negRootTail summable_inv_negRootTail (ξ := 0) pos_negRootTail
    rw [show 𝓕 (fun x : ℝ ↦ (g x : ℂ)) = fun η : ℝ ↦
        (polyaLaguerreSqProd a (2 * Real.pi * Complex.I * (η : ℂ)))⁻¹ from funext hg_four]
    refine integrable_inv_of_norm_ge hcb ?_ ?_ fun η ↦ ?_
    · rw [show (fun η : ℝ ↦ polyaLaguerreSqProd a (2 * Real.pi * Complex.I * (η : ℂ))) =
          fun η : ℝ ↦ (1 + 2 * Real.pi * Complex.I * (η : ℂ)) ^ 2 *
            polyaLaguerreSqProd negRootTail (2 * Real.pi * Complex.I * (η : ℂ)) from
          funext fun η ↦ neg_root_prod_factor _]
      exact (by fun_prop : Continuous fun η : ℝ ↦
        (1 + 2 * Real.pi * Complex.I * (η : ℂ)) ^ 2).mul
        ((continuous_polyaLaguerreSqProd pos_negRootTail
          summable_inv_negRootTail).comp (by fun_prop))
    · intro η; rw [neg_root_prod_factor]
      exact mul_ne_zero (pow_ne_zero 2 fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
        (polyaLaguerreSqProd_ne_zero_of_re_lt pos_negRootTail summable_inv_negRootTail
          fun j ↦ by rw [re_two_pi_I_mul]; exact pos_negRootTail j)
    · rw [neg_root_prod_factor, norm_mul]
      have h1 : (1 : ℝ) ≤ ‖(1 + 2 * Real.pi * Complex.I * (η : ℂ)) ^ 2‖ := by
        have hre : (1 + 2 * Real.pi * Complex.I * (η : ℂ)).re = 1 := by simp
        rw [norm_pow]; exact one_le_pow₀ ((le_abs_self _).trans (hre ▸ Complex.abs_re_le_norm _))
      have hge := hlb_b (2 * Real.pi * η)
      rw [show ((0 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (η : ℂ) by push_cast; ring] at hge
      exact (le_mul_of_one_le_left (by positivity) h1).trans
        (mul_le_mul_of_nonneg_left hge (norm_nonneg _))
  have hbr := fourierInv_eq_bromwich (fun x : ℝ ↦ (g x : ℂ))
    (Complex.continuous_ofReal.comp hg_cont) hg_int.ofReal
    (fun z ↦ (polyaLaguerreSqProd a z)⁻¹) 0
    (fun η ↦ by
      rw [hg_four η, Complex.ofReal_zero, zero_add, mul_comm Complex.I, mul_assoc]
      congr 2; ring)
    hFg_int t
  have hre_eq := congrArg Complex.re hbr
  have hpi_eq : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_re, hpi_eq, Complex.re_ofReal_mul,
    ← div_eq_mul_inv] at hre_eq
  exact hre_eq.trans (polyaLaguerreKernel_def a t).symm

private lemma negRootTail_kernel_pos_below (c : ℝ) :
    ∃ u₀ < c, 0 < polyaLaguerreKernel negRootTail u₀ := by
  let Kb := polyaLaguerreKernel negRootTail
  have hKb_nn : ∀ u, 0 ≤ Kb u :=
    polyaLaguerreKernel_nonneg pos_negRootTail summable_inv_negRootTail
  have hKb_cont : Continuous Kb :=
    continuous_polyaLaguerreKernel pos_negRootTail summable_inv_negRootTail
  have hKb_int : IntegrableOn Kb (Iio 0) :=
    integrableOn_polyaLaguerreKernel_Iio pos_negRootTail summable_inv_negRootTail
  have hKb_mass : ∫ u in Iio (0 : ℝ), Kb u = 1 :=
    integral_polyaLaguerreKernel_eq_one pos_negRootTail summable_inv_negRootTail
  by_contra! hle
  have hzero_lt : ∀ u < c, Kb u = 0 := fun u hu ↦ le_antisymm (hle u hu) (hKb_nn u)
  have hb0 : negRootTail 0 = 4 := by dsimp [negRootTail]; norm_num
  have hmin : ∀ j : ℕ, (4 : ℝ) ≤ negRootTail j := fun j ↦ by
    dsimp [negRootTail]; nlinarith [j.cast_nonneg (α := ℝ)]
  have hbd : ∀ n : ℕ,
      ((polyaLaguerreSqProd negRootTail ((4 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))⁻¹).re ≤
        Real.exp (-4 * c) := fun n ↦ by
    set x : ℝ := 4 - ((n : ℝ) + 1)⁻¹
    have hx_lt4 : x < 4 := by dsimp [x]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    have hx_lt : ∀ j : ℕ, ((x : ℂ)).re < negRootTail j := fun j ↦ by
      rw [Complex.ofReal_re]; exact hx_lt4.trans_le (hmin j)
    have hlap := integral_exp_neg_mul_polyaLaguerreKernel_eq_inv
      pos_negRootTail summable_inv_negRootTail hx_lt
    have hbound : ∀ u ∈ Iio (0 : ℝ), Real.exp (-x * u) * Kb u ≤ Real.exp (-4 * c) * Kb u := by
      intro u hu
      by_cases huc : u < c
      · simp [hzero_lt u huc]
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hKb_nn u)
        nlinarith [not_lt.mp huc, mem_Iio.mp hu]
    have hint_r : IntegrableOn (fun u : ℝ ↦ Real.exp (-x * u) * Kb u) (Iio 0) := by
      refine (hKb_int.const_mul (Real.exp (-4 * c))).mono'
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-x * u)).mul
          hKb_cont).aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Iio fun u hu ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hKb_nn u))]
      exact hbound u hu
    have hLHS : (∫ u in Set.Iio (0 : ℝ), Complex.exp (-(x : ℂ) * (u : ℂ)) * (Kb u : ℂ)).re =
        ∫ u in Set.Iio (0 : ℝ), Real.exp (-x * u) * Kb u := by
      simpa [Complex.ofReal_neg] using re_integral_cexp_mul_ofReal_Iio (x := -x) hint_r
    rw [← congrArg Complex.re hlap, hLHS]
    calc ∫ u in Iio (0 : ℝ), Real.exp (-x * u) * Kb u
        ≤ ∫ u in Iio (0 : ℝ), Real.exp (-4 * c) * Kb u :=
          setIntegral_mono_on hint_r (hKb_int.const_mul _) measurableSet_Iio hbound
      _ = Real.exp (-4 * c) := by rw [integral_const_mul, hKb_mass, mul_one]
  have hlim_zero : Tendsto (fun n : ℕ ↦
      polyaLaguerreSqProd negRootTail ((4 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hzero4 : polyaLaguerreSqProd negRootTail (4 : ℂ) = 0 := by
      rw [polyaLaguerreSqProd_eq_zero_iff pos_negRootTail summable_inv_negRootTail]
      exact ⟨0, by simp [hb0]⟩
    have hx_lim : Tendsto (fun n : ℕ ↦ ((4 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (4 : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    exact hzero4 ▸ (continuous_polyaLaguerreSqProd pos_negRootTail
      summable_inv_negRootTail).continuousAt.tendsto.comp hx_lim
  have hre_lim : Tendsto (fun n : ℕ ↦
      (polyaLaguerreSqProd negRootTail ((4 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)).re)
      atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp hlim_zero
  obtain ⟨n, hn⟩ := (hre_lim.eventually (gt_mem_nhds
    (inv_pos.mpr (add_pos (Real.exp_pos (-4 * c)) one_pos)))).exists
  set x : ℝ := 4 - ((n : ℝ) + 1)⁻¹
  have hx_lt : ∀ j : ℕ, x < negRootTail j := fun j ↦
    (show x < 4 by dsimp [x]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]).trans_le
      (hmin j)
  have hre_pos : 0 < (polyaLaguerreSqProd negRootTail (x : ℂ)).re :=
    polyaLaguerreSqProd_ofReal_pos_of_lt pos_negRootTail summable_inv_negRootTail hx_lt
  have hcast : polyaLaguerreSqProd negRootTail (x : ℂ) =
      (((polyaLaguerreSqProd negRootTail (x : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (polyaLaguerreSqProd_ofReal_im negRootTail x)
  have hinv_re : ((polyaLaguerreSqProd negRootTail (x : ℂ))⁻¹).re =
      ((polyaLaguerreSqProd negRootTail (x : ℂ)).re)⁻¹ := by
    conv_lhs => rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hbig : Real.exp (-4 * c) + 1 <
      ((polyaLaguerreSqProd negRootTail (x : ℂ))⁻¹).re := by
    rw [hinv_re]; exact (lt_inv_comm₀ hre_pos (add_pos (Real.exp_pos (-4 * c)) one_pos)).mp hn
  linarith [hbd n]

/-- Negative witness: when `a 0 = -1` (a negative root) and `a (j + 1) = (j + 1) ^ 2`,
`polyaLaguerreKernel a` fails to be supported on `(-∞, 0]`: `0 < polyaLaguerreKernel a t`
for every `t : ℝ`. -/
theorem polyaLaguerreKernel_neg_root_pos (t : ℝ) :
    0 < polyaLaguerreKernel (fun j : ℕ ↦ if j = 0 then -1 else ((j : ℝ) + 1) ^ 2) t := by
  let Kb : ℝ → ℝ := polyaLaguerreKernel negRootTail
  have hKb_cont : Continuous Kb :=
    continuous_polyaLaguerreKernel pos_negRootTail summable_inv_negRootTail
  have hKb_nn : ∀ u, 0 ≤ Kb u :=
    polyaLaguerreKernel_nonneg pos_negRootTail summable_inv_negRootTail
  obtain ⟨c_bd, hKb_abs_bd⟩ := negRootTail_kernel_abs_le
  rw [← neg_root_kernel_eq_conv t]
  obtain ⟨u₀, hu₀_lt, hu₀_pos⟩ := negRootTail_kernel_pos_below (t - 1)
  rw [MeasureTheory.convolution_def]
  have hf_int :
      Integrable (fun s : ℝ ↦ (ContinuousLinearMap.mul ℝ ℝ) (posExpSq s) (Kb (t - s))) := by
    simp only [ContinuousLinearMap.mul_apply']
    exact integrable_mul_comp_sub integrable_posExpSq hKb_cont.aestronglyMeasurable hKb_abs_bd t
  have hf_cont :
      Continuous (fun s : ℝ ↦ (ContinuousLinearMap.mul ℝ ℝ) (posExpSq s) (Kb (t - s))) := by
    simp only [ContinuousLinearMap.mul_apply']
    exact continuous_posExpSq.mul (hKb_cont.comp (continuous_const.sub continuous_id))
  have hf_nn : ∀ s : ℝ, 0 ≤ (ContinuousLinearMap.mul ℝ ℝ) (posExpSq s) (Kb (t - s)) := fun s ↦ by
    simp only [ContinuousLinearMap.mul_apply']
    exact mul_nonneg (by
      by_cases hs : 0 < s
      · simp only [posExpSq, hs, ite_true]; exact mul_nonneg hs.le (Real.exp_pos _).le
      · simp [posExpSq, hs]) (hKb_nn _)
  have hs₀_pos : 0 < t - u₀ := by linarith
  have hf_ne :
      (ContinuousLinearMap.mul ℝ ℝ) (posExpSq (t - u₀)) (Kb (t - (t - u₀))) ≠ 0 := by
    simp only [ContinuousLinearMap.mul_apply']
    have hφs : 0 < posExpSq (t - u₀) := by
      simp only [posExpSq, hs₀_pos, ite_true]; exact mul_pos hs₀_pos (Real.exp_pos _)
    rw [sub_sub_cancel]; exact mul_ne_zero hφs.ne' hu₀_pos.ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int hf_nn hf_ne

end Witnesses

end PaperLib.Real
