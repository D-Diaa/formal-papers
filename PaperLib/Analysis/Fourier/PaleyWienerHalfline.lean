module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Half-Line Paley–Wiener Theorem on Schwartz Space and Multiplier Support Preservation

This module develops the one-sided (half-line) Paley–Wiener characterization on Schwartz space
`𝓢(ℝ, ℂ)` (Stein–Shakarchi, *Complex Analysis*, Ch. 4, Theorem 3.5) and its application to
half-line support preservation for Fourier multipliers:

1. **Complexified unitary Bochner–Fourier transform (`MeasureTheory.bochnerFourierComplex`)**:
   analytic extension of `MeasureTheory.bochnerFourier` defined by
   `z ↦ (2π)^{-1/2} ∫ x : ℝ, exp (-i x z) f(x) dx`, with agreement `bochnerFourierComplex_ofReal`
   on `ℝ`, reflection symmetry `bochnerFourierComplex_neg_arg`, and `L¹(ℝ)` integrability of
   `bochnerFourier f` for `f : 𝓢(ℝ, ℂ)`.
2. **Half-line Paley–Wiener–Stein characterization**:
   a Schwartz function `f : 𝓢(ℝ, ℂ)` has `tsupport f ⊆ (-∞, 0]` (`Set.Iic 0`) if and only if
   `bochnerFourier f` extends to a bounded continuous function `F` on `{z : ℂ | 0 ≤ z.im}` that is
   holomorphic on `{z : ℂ | 0 < z.im}` (`SchwartzMap.tsupport_subset_Iic_zero_iff_bochnerFourier`),
   in which case `F` coincides with `bochnerFourierComplex f` on `{z : ℂ | 0 ≤ z.im}`.
   Symmetric characterizations hold for `tsupport f ⊆ [0, ∞)` (`Set.Ici 0`) on `{z : ℂ | z.im ≤ 0}`,
   together with Mathlib `𝓕` versions (`tsupport_subset_Iic_zero_iff_fourier`,
   `tsupport_subset_Ici_zero_iff_fourier`).
3. **Half-line support preservation under Fourier multipliers**:
   using shifted-derivative integration by parts on `(-∞, 0]` for `(z + i)^K bochnerFourierComplex`,
   any temperate-growth symbol `P : ℝ → ℂ` extending continuously to `{z : ℂ | 0 ≤ z.im}`,
   holomorphically to `{z : ℂ | 0 < z.im}`, and obeying a polynomial growth bound preserves
   `tsupport ⊆ Set.Iic 0` under `fourierMultiplierCLM ℂ (fun ξ ↦ P (2πξ))` (and symmetrically for
   `Set.Ici 0` on `{z : ℂ | z.im ≤ 0}`).
4. **Concrete and sharpness witnesses**:
   non-half-line-support of `SchwartzMap.gaussian`, half-line preservation for the rational
   multipliers `(1 - i ·)⁻¹` (on `(-∞, 0]`) and `(1 + i ·)⁻¹` (on `[0, ∞)`), and a nontrivial
   `𝓢(ℝ, ℂ)` witness supported in `(-∞, 0]`.

## Main declarations

* `MeasureTheory.bochnerFourierComplex`, `MeasureTheory.bochnerFourierComplex_def`,
  `MeasureTheory.bochnerFourierComplex_apply`, `MeasureTheory.bochnerFourierComplex_ofReal`,
  `MeasureTheory.bochnerFourierComplex_neg_arg`, `MeasureTheory.integrable_bochnerFourier_schwartz`
* `SchwartzMap.tsupport_subset_Iic_zero_iff_forall_pos`,
  `SchwartzMap.tsupport_subset_Ici_zero_iff_forall_neg`
* `SchwartzMap.continuousOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero`,
  `SchwartzMap.differentiableOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero`,
  `SchwartzMap.bddAbove_norm_bochnerFourierComplex_of_tsupport_subset_Iic_zero`,
  `SchwartzMap.eqOn_bochnerFourierComplex_of_im_nonneg`
* `SchwartzMap.tsupport_subset_Iic_zero_iff_bochnerFourier`,
  `SchwartzMap.tsupport_subset_Ici_zero_iff_bochnerFourier`,
  `SchwartzMap.tsupport_subset_Iic_zero_iff_fourier`,
  `SchwartzMap.tsupport_subset_Ici_zero_iff_fourier`
* `SchwartzMap.bochnerFourierComplex_neg_I_smul_derivCLM`,
  `SchwartzMap.exists_tsupport_subset_Iic_zero_bochnerFourierComplex_eq_add_I_pow_mul`,
  `SchwartzMap.tsupport_fourierMultiplierCLM_subset_Iic_zero`,
  `SchwartzMap.tsupport_fourierMultiplierCLM_subset_Iic_zero_of_polynomial`,
  `SchwartzMap.tsupport_fourierMultiplierCLM_subset_Ici_zero`,
  `SchwartzMap.tsupport_fourierMultiplierCLM_subset_Ici_zero_of_polynomial`
* `SchwartzMap.not_tsupport_gaussian_subset_Iic_zero`,
  `SchwartzMap.not_tsupport_gaussian_subset_Ici_zero`,
  `SchwartzMap.hasTemperateGrowth_inv_one_sub_I_mul`,
  `SchwartzMap.hasTemperateGrowth_inv_one_add_I_mul`,
  `SchwartzMap.tsupport_fourierMultiplierCLM_inv_one_sub_I_mul_subset_Iic_zero`,
  `SchwartzMap.tsupport_fourierMultiplierCLM_inv_one_add_I_mul_subset_Ici_zero`,
  `SchwartzMap.exists_nontrivial_tsupport_subset_Iic_zero`
-/

public noncomputable section

open MeasureTheory Real Set Filter
open scoped ContDiff Topology FourierTransform SchwartzMap InnerProductSpace

namespace MeasureTheory

section BochnerFourierComplex

/-- Complexified unitary angular-frequency Bochner–Fourier integral on `ℝ`:
`bochnerFourierComplex f z = (2 * π) ^ (-1 / 2) • ∫ x : ℝ, exp (-i x z) • f x`. -/
def bochnerFourierComplex (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
    ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x

/-- Definitional unfolding of `bochnerFourierComplex`. -/
theorem bochnerFourierComplex_def (f : ℝ → ℂ) (z : ℂ) :
    bochnerFourierComplex f z =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x := by
  rfl

/-- Evaluation formula for `bochnerFourierComplex`. -/
theorem bochnerFourierComplex_apply (f : ℝ → ℂ) (z : ℂ) :
    bochnerFourierComplex f z =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x := by
  rfl

/-- `bochnerFourierComplex` vanishes on the zero function. -/
theorem bochnerFourierComplex_zero (z : ℂ) : bochnerFourierComplex (0 : ℝ → ℂ) z = 0 := by
  simp [bochnerFourierComplex_def]

/-- Scalar homogeneity of `bochnerFourierComplex`. -/
theorem bochnerFourierComplex_smul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    bochnerFourierComplex (c • f) z = c * bochnerFourierComplex f z := by
  rw [bochnerFourierComplex_def, bochnerFourierComplex_def]
  have heq : (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • (c • f) x) =
      c • ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [heq, smul_comm, smul_eq_mul]

/-- Additivity of `bochnerFourierComplex` when both integrands are integrable. -/
theorem bochnerFourierComplex_add {f g : ℝ → ℂ} {z : ℂ}
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) • f x) volume)
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) • g x) volume) :
    bochnerFourierComplex (f + g) z =
      bochnerFourierComplex f z + bochnerFourierComplex g z := by
  simp only [bochnerFourierComplex_def, Pi.add_apply, smul_add]
  rw [integral_add hf hg, smul_add]

/-- Spatial reflection swaps the sign of the complex frequency:
`bochnerFourierComplex (fun x ↦ f (-x)) z = bochnerFourierComplex f (-z)`. -/
theorem bochnerFourierComplex_neg_arg (f : ℝ → ℂ) (z : ℂ) :
    bochnerFourierComplex (fun x : ℝ ↦ f (-x)) z = bochnerFourierComplex f (-z) := by
  rw [bochnerFourierComplex_def, bochnerFourierComplex_def]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [Complex.ofReal_neg, neg_neg]
  congr 2
  ring

/-- On the real axis, `bochnerFourierComplex f (ξ : ℂ)` agrees with `bochnerFourier f ξ`. -/
theorem bochnerFourierComplex_ofReal (f : ℝ → ℂ) (ξ : ℝ) :
    bochnerFourierComplex f (ξ : ℂ) = bochnerFourier f ξ := by
  rw [bochnerFourierComplex_def, bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- The unitary Bochner–Fourier transform `bochnerFourier (f : ℝ → ℂ)` of any Schwartz function
`f : 𝓢(ℝ, ℂ)` is integrable on `ℝ`. -/
theorem integrable_bochnerFourier_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (bochnerFourier (f : ℝ → ℂ)) volume := by
  have heq : bochnerFourier (f : ℝ → ℂ) = fun ξ : ℝ ↦
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ
    rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, Nat.cast_one]
    rfl
  rw [heq]
  have hpi_ne : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  exact (((𝓕 f).integrable (μ := volume)).comp_smul hpi_ne).smul
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ))

end BochnerFourierComplex

end MeasureTheory

namespace SchwartzMap

section SupportIicIci

/-- A Schwartz function `f : 𝓢(ℝ, ℂ)` has `tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0` if and only if
`f x = 0` for all `x > 0`. -/
theorem tsupport_subset_Iic_zero_iff_forall_pos (f : 𝓢(ℝ, ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0 ↔ ∀ x : ℝ, 0 < x → f x = 0 := by
  constructor
  · intro h x hx
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx.not_ge (h hmem)
  · intro h
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Iic
    by_contra hxle
    exact hx (h x (lt_of_not_ge hxle))

/-- A Schwartz function `f : 𝓢(ℝ, ℂ)` has `tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0` if and only if
`f x = 0` for all `x < 0`. -/
theorem tsupport_subset_Ici_zero_iff_forall_neg (f : 𝓢(ℝ, ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0 ↔ ∀ x : ℝ, x < 0 → f x = 0 := by
  constructor
  · intro h x hx
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx.not_ge (h hmem)
  · intro h
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
    by_contra hxle
    exact hx (h x (lt_of_not_ge hxle))

/-- Any Schwartz function supported in `(-∞, 0]` vanishes at `0` by continuity. -/
theorem apply_zero_of_tsupport_subset_Iic_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) : f 0 = 0 := by
  have hsub : Ioi (0 : ℝ) ⊆ {x : ℝ | f x = 0} := fun x hx ↦
    (tsupport_subset_Iic_zero_iff_forall_pos f).1 hf x hx
  have hcl : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr le_rfl
  exact closure_minimal hsub (isClosed_eq f.continuous continuous_const) hcl

/-- Any Schwartz function supported in `[0, ∞)` vanishes at `0` by continuity. -/
theorem apply_zero_of_tsupport_subset_Ici_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0) : f 0 = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | f x = 0} := fun x hx ↦
    (tsupport_subset_Ici_zero_iff_forall_neg f).1 hf x hx
  have hcl : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact mem_Iic.mpr le_rfl
  exact closure_minimal hsub (isClosed_eq f.continuous continuous_const) hcl

end SupportIicIci

section ForwardHalfLine

private lemma norm_cexp_neg_I_mul_smul_le {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) {z : ℂ} (hz : 0 ≤ z.im) (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) * z) • f x‖ ≤ ‖f x‖ := by
  by_cases hx : 0 < x
  · have hfx : f x = 0 := (tsupport_subset_Iic_zero_iff_forall_pos f).1 hf x hx
    simp [hfx]
  · have hx0 : x ≤ 0 := le_of_not_gt hx
    rw [smul_eq_mul, norm_mul, Complex.norm_exp]
    have hre : (-Complex.I * (x : ℂ) * z).re = x * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hexp : Real.exp (x * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx0 hz)
    exact mul_le_of_le_one_left (norm_nonneg _) hexp

private lemma integrable_cexp_neg_I_mul_smul {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) {z : ℂ} (hz : 0 ≤ z.im) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) • f x) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) • f x) volume :=
    ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).smul
      f.continuous).aestronglyMeasurable
  exact f.integrable.norm.mono' hmeas (.of_forall (norm_cexp_neg_I_mul_smul_le hf hz))

/-- Explicit uniform bound on `bochnerFourierComplex (f : ℝ → ℂ) z` over `{z : ℂ | 0 ≤ z.im}`
when `tsupport f ⊆ Set.Iic 0`. -/
theorem norm_bochnerFourierComplex_le_of_tsupport_subset_Iic_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖bochnerFourierComplex (f : ℝ → ℂ) z‖ ≤
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ x : ℝ, ‖f x‖ := by
  rw [bochnerFourierComplex_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-Complex.I * (x : ℂ) * z) • f x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, ‖f x‖ :=
        integral_mono (integrable_cexp_neg_I_mul_smul hf hz).norm f.integrable.norm
          (norm_cexp_neg_I_mul_smul_le hf hz)

/-- Boundedness of `bochnerFourierComplex (f : ℝ → ℂ)` on the closed upper half-plane
`{z : ℂ | 0 ≤ z.im}` when `tsupport f ⊆ Set.Iic 0`. -/
theorem bddAbove_norm_bochnerFourierComplex_of_tsupport_subset_Iic_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) :
    BddAbove (norm ∘ bochnerFourierComplex (f : ℝ → ℂ) '' {z : ℂ | 0 ≤ z.im}) := by
  refine ⟨(2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ x : ℝ, ‖f x‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_bochnerFourierComplex_le_of_tsupport_subset_Iic_zero hf hz

/-- Continuity of `bochnerFourierComplex (f : ℝ → ℂ)` on the closed upper half-plane
`{z : ℂ | 0 ≤ z.im}` when `tsupport f ⊆ Set.Iic 0`. -/
theorem continuousOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) :
    ContinuousOn (bochnerFourierComplex (f : ℝ → ℂ)) {z : ℂ | 0 ≤ z.im} := by
  have hint_cont : ContinuousOn
      (fun z : ℂ ↦ ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x) {z : ℂ | 0 ≤ z.im} := by
    refine continuousOn_of_dominated (fun z _ ↦ ?_) (fun z hz ↦ .of_forall ?_)
      f.integrable.norm (.of_forall fun x ↦ ?_)
    · exact ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).smul
        f.continuous).aestronglyMeasurable
    · exact norm_cexp_neg_I_mul_smul_le hf hz
    · fun_prop
  have hdef : bochnerFourierComplex (f : ℝ → ℂ) = fun z : ℂ ↦
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) • f x := by
    ext z
    exact bochnerFourierComplex_apply _ z
  rw [hdef]
  exact hint_cont.const_smul (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ))

/-- Holomorphy of `bochnerFourierComplex (f : ℝ → ℂ)` on the open upper half-plane
`{z : ℂ | 0 < z.im}` when `tsupport f ⊆ Set.Iic 0`. -/
theorem differentiableOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) :
    DifferentiableOn ℂ (bochnerFourierComplex (f : ℝ → ℂ)) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  let G : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (-Complex.I * (x : ℂ) * z) • f x
  let G' : ℂ → ℝ → ℂ := fun z x ↦
    (-Complex.I * (x : ℂ)) * (Complex.exp (-Complex.I * (x : ℂ) * z) • f x)
  have hG_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) volume :=
    .of_forall fun z ↦ ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).smul
      f.continuous).aestronglyMeasurable
  have hG_int : Integrable (G z₀) volume := integrable_cexp_neg_I_mul_smul hf hz₀_pos.le
  have hG'_meas : AEStronglyMeasurable (G' z₀) volume :=
    ((continuous_const.mul Complex.continuous_ofReal).mul
      ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).smul
        f.continuous)).aestronglyMeasurable
  have hball_im : ∀ z ∈ Metric.ball z₀ z₀.im, 0 ≤ z.im := fun z hz ↦ by
    have hd : dist z₀ z < z₀.im := Metric.mem_ball'.mp hz
    have him : z₀.im - z.im ≤ ‖z₀ - z‖ := by
      calc z₀.im - z.im ≤ |z₀.im - z.im| := le_abs_self _
        _ = |(z₀ - z).im| := by simp
        _ ≤ ‖z₀ - z‖ := Complex.abs_im_le_norm _
    rw [dist_eq_norm] at hd
    linarith
  have h_bound : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ z₀.im, ‖G' z x‖ ≤ |x| * ‖f x‖ :=
    .of_forall fun x z hz ↦ by
      dsimp only [G']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_cexp_neg_I_mul_smul_le hf (hball_im z hz) x)
        (abs_nonneg x)
  have hbound_int : Integrable (fun x : ℝ ↦ |x| * ‖f x‖) volume := by
    simpa [Real.norm_eq_abs] using f.integrable_pow_mul volume 1
  have h_diff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ z₀.im, HasDerivAt (G · x) (G' z x) z :=
    .of_forall fun x z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * (x : ℂ) * w) (-Complex.I * (x : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (-Complex.I * (x : ℂ))
      have heq_d :
          Complex.exp (-Complex.I * (x : ℂ) * z) * (-Complex.I * (x : ℂ)) * f x = G' z x := by
        dsimp only [G']
        rw [smul_eq_mul]
        ring
      simpa [G, smul_eq_mul] using (hlin.cexp.mul_const (f x)).congr_deriv heq_d
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hz₀_pos) hG_meas hG_int hG'_meas h_bound hbound_int h_diff).2
  have hdiff_at : DifferentiableAt ℂ (bochnerFourierComplex (f : ℝ → ℂ)) z₀ := by
    have heq : bochnerFourierComplex (f : ℝ → ℂ) = fun z : ℂ ↦
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • ∫ x : ℝ, G z x := by
      ext z
      exact bochnerFourierComplex_apply _ z
    rw [heq]
    exact hderiv.differentiableAt.const_smul (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ))
  exact hdiff_at.differentiableWithinAt

/-- **Upper-half-plane boundary uniqueness**: if `tsupport f ⊆ Set.Iic 0` and `F : ℂ → ℂ` is
continuous on `{z | 0 ≤ z.im}`, holomorphic on `{z | 0 < z.im}`, and agrees with
`bochnerFourier (f : ℝ → ℂ)` on `ℝ`, then `F` agrees with `bochnerFourierComplex (f : ℝ → ℂ)` on
all of `{z | 0 ≤ z.im}`. -/
theorem eqOn_bochnerFourierComplex_of_im_nonneg {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_real : ∀ ξ : ℝ, F (ξ : ℂ) = bochnerFourier (f : ℝ → ℂ) ξ) :
    EqOn F (bochnerFourierComplex (f : ℝ → ℂ)) {z : ℂ | 0 ≤ z.im} := by
  let D : ℂ → ℂ := fun z ↦ F z - bochnerFourierComplex (f : ℝ → ℂ) z
  have hD_eq : EqOn D 0 (univ ∩ {z : ℂ | 0 ≤ z.im}) := by
    refine TauCeti.eqOn_zero_of_zero_on_real_axis isOpen_univ isPreconnected_univ
      (fun _ _ ↦ mem_univ _) (x := 0) (mem_univ _) ?_ ?_ fun z _ hz ↦ ?_
    · rw [univ_inter]
      exact hF_cont.sub (continuousOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf)
    · rw [univ_inter]
      exact hF_diff.sub (differentiableOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf)
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz
      dsimp only [D]
      rw [hz_eq, hF_real, bochnerFourierComplex_ofReal, sub_self]
  intro z hz
  exact sub_eq_zero.mp (hD_eq ⟨mem_univ z, hz⟩)

end ForwardHalfLine

section ConverseHalfLine

private lemma norm_one_add_I_mul_ofReal_mul_sq_ge {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : ζ.im ≤ 0) :
    (1 / 2 : ℝ) * (min δ 1) ^ 2 * (1 + ‖ζ‖) ^ 2 ≤
      ‖1 + Complex.I * (δ : ℂ) * ζ‖ ^ 2 ∧
      1 ≤ (1 + Complex.I * (δ : ℂ) * ζ).re := by
  let w : ℂ := 1 + Complex.I * (δ : ℂ) * ζ
  have hw_re : w.re = 1 - δ * ζ.im := by
    simp [w, Complex.mul_re, Complex.mul_im]
    ring
  have hw_im : w.im = δ * ζ.re := by
    simp [w, Complex.mul_re, Complex.mul_im]
  have hre_ge : 1 ≤ w.re := by
    rw [hw_re]
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hζ]
  have hnorm_sq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hζ_sq : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexpand : w.re * w.re + w.im * w.im =
      1 - 2 * δ * ζ.im + δ ^ 2 * (ζ.re * ζ.re + ζ.im * ζ.im) := by
    rw [hw_re, hw_im]
    ring
  let m : ℝ := min δ 1
  have hm_nonneg : 0 ≤ m := le_min hδ.le zero_le_one
  have hm1 : m ^ 2 ≤ 1 := by
    have : m ≤ 1 := min_le_right δ 1
    nlinarith
  have hmδ : m ^ 2 ≤ δ ^ 2 := by
    have : m ≤ δ := min_le_left δ 1
    nlinarith
  have hsq2 : (1 + ‖ζ‖) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2) := by nlinarith [sq_nonneg (‖ζ‖ - 1)]
  have h1 : 1 + δ ^ 2 * ‖ζ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hnorm_sq, hexpand, ← hζ_sq]
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le) hζ]
  have h2 : m ^ 2 * (1 + ‖ζ‖ ^ 2) ≤ 1 + δ ^ 2 * ‖ζ‖ ^ 2 := by
    have : m ^ 2 * (1 + ‖ζ‖ ^ 2) = m ^ 2 + m ^ 2 * ‖ζ‖ ^ 2 := by ring
    rw [this]
    exact add_le_add hm1 (mul_le_mul_of_nonneg_right hmδ (sq_nonneg _))
  have h3 : (1 / 2 : ℝ) * m ^ 2 * (1 + ‖ζ‖) ^ 2 ≤ m ^ 2 * (1 + ‖ζ‖ ^ 2) := by
    have : (1 / 2 : ℝ) * m ^ 2 * (1 + ‖ζ‖) ^ 2 = m ^ 2 * ((1 / 2 : ℝ) * (1 + ‖ζ‖) ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  exact ⟨(h3.trans h2).trans h1, hre_ge⟩

private lemma bddAbove_extract_bound {F : ℂ → ℂ}
    (hF_bdd : BddAbove (norm ∘ F '' {z : ℂ | 0 ≤ z.im})) :
    ∃ M ≥ 0, ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hF_bdd
  refine ⟨M, (norm_nonneg (F 0)).trans (hM ⟨0, by simp, rfl⟩), fun z hz ↦ hM ⟨z, hz, rfl⟩⟩

private lemma integral_exp_mul_bochnerFourier_eq_zero_of_im_nonneg_extension
    (f : 𝓢(ℝ, ℂ)) {F : ℂ → ℂ} (hF_cont : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hF_bdd : BddAbove (norm ∘ F '' {z : ℂ | 0 ≤ z.im}))
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_real : ∀ ξ : ℝ, F (ξ : ℂ) = bochnerFourier (f : ℝ → ℂ) ξ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ) = 0 := by
  obtain ⟨M, hM0, hM⟩ := bddAbove_extract_bound hF_bdd
  have hstep1 : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) *
        F ((ξ : ℂ) + Complex.I * (ε : ℂ)) / (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) = 0 := by
    intro δ hδ ε hε
    let m : ℝ := min δ 1
    have hm_pos : 0 < m := lt_min hδ zero_lt_one
    let D : ℝ := 2 * M / m ^ 2
    have hD : 0 ≤ D := by positivity
    let g : ℂ → ℂ := fun ζ ↦
      Complex.exp (Complex.I * (x₀ : ℂ) * (-ζ)) * F (-ζ + Complex.I * (ε : ℂ)) /
        (1 + Complex.I * (δ : ℂ) * ζ) ^ 2
    have hdiff_g : ∀ ζ : ℂ, ζ.im ≤ 0 → DifferentiableAt ℂ g ζ := by
      intro ζ hζ
      have him_pos : -ζ + Complex.I * (ε : ℂ) ∈ {w : ℂ | 0 < w.im} := by
        simp only [mem_ofPred_eq, Complex.add_im, Complex.neg_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        linarith
      have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hF_at : DifferentiableAt ℂ F (-ζ + Complex.I * (ε : ℂ)) :=
        hF_diff.differentiableAt (hopen.mem_nhds him_pos)
      have hcomp_F : DifferentiableAt ℂ (fun w : ℂ ↦ F (-w + Complex.I * (ε : ℂ))) ζ :=
        hF_at.comp ζ (differentiableAt_id.neg.add (differentiableAt_const _))
      have hden_ne : (1 + Complex.I * (δ : ℂ) * ζ) ^ 2 ≠ 0 := by
        apply pow_ne_zero 2
        intro h0
        have hre := (norm_one_add_I_mul_ofReal_mul_sq_ge hδ hζ).2
        rw [h0, Complex.zero_re] at hre
        linarith
      exact ((differentiableAt_id.neg.const_mul (Complex.I * (x₀ : ℂ))).cexp.mul hcomp_F).div
        ((differentiableAt_const _ |>.add
          (differentiableAt_id.const_mul (Complex.I * (δ : ℂ)))).pow 2) hden_ne
    have hb_g : ∀ ζ : ℂ, ζ.im ≤ 0 → ‖g ζ‖ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
      intro ζ hζ
      obtain ⟨hsq_ge, _⟩ := norm_one_add_I_mul_ofReal_mul_sq_ge hδ hζ
      have him_ge : 0 ≤ (-ζ + Complex.I * (ε : ℂ)).im := by
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        linarith
      have hexp_le : ‖Complex.exp (Complex.I * (x₀ : ℂ) * (-ζ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (Complex.I * (x₀ : ℂ) * (-ζ)).re = x₀ * ζ.im := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        exact mul_nonpos_of_nonneg_of_nonpos hx₀.le hζ
      have hnum_le : ‖Complex.exp (Complex.I * (x₀ : ℂ) * (-ζ)) *
          F (-ζ + Complex.I * (ε : ℂ))‖ ≤ M := by
        rw [norm_mul]
        calc ‖Complex.exp (Complex.I * (x₀ : ℂ) * (-ζ))‖ * ‖F (-ζ + Complex.I * (ε : ℂ))‖
            ≤ 1 * M := mul_le_mul hexp_le (hM _ him_ge) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have hden_pos : 0 < ‖1 + Complex.I * (δ : ℂ) * ζ‖ ^ 2 :=
        (by positivity : 0 < (1 / 2 : ℝ) * m ^ 2 * (1 + ‖ζ‖) ^ 2).trans_le hsq_ge
      have hinv_le : ‖(1 + Complex.I * (δ : ℂ) * ζ) ^ 2‖⁻¹ ≤
          (2 / m ^ 2) * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
        rw [norm_pow, inv_le_iff_one_le_mul₀ hden_pos]
        calc (1 : ℝ)
            = (2 / m ^ 2) * ((1 + ‖ζ‖) ^ 2)⁻¹ * ((1 / 2 : ℝ) * m ^ 2 * (1 + ‖ζ‖) ^ 2) := by
              field_simp [hm_pos.ne', (by positivity : (1 + ‖ζ‖) ≠ 0)]
          _ ≤ (2 / m ^ 2) * ((1 + ‖ζ‖) ^ 2)⁻¹ * ‖1 + Complex.I * (δ : ℂ) * ζ‖ ^ 2 := by
              gcongr
      dsimp only [g]
      rw [norm_div, div_eq_mul_inv]
      calc ‖Complex.exp (Complex.I * (x₀ : ℂ) * (-ζ)) * F (-ζ + Complex.I * (ε : ℂ))‖ *
            ‖(1 + Complex.I * (δ : ℂ) * ζ) ^ 2‖⁻¹
          ≤ M * ((2 / m ^ 2) * ((1 + ‖ζ‖) ^ 2)⁻¹) :=
            mul_le_mul hnum_le hinv_le (inv_nonneg.mpr (norm_nonneg _)) hM0
        _ = D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by dsimp [D]; ring
    have hint_g : Integrable (fun ξ : ℝ ↦ g (ξ : ℂ)) volume := by
      have hdom : Integrable (fun ξ : ℝ ↦ D * (1 + ‖ξ‖) ^ (-2 : ℝ)) volume :=
        (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul D
      have hcont : Continuous fun ξ : ℝ ↦ g (ξ : ℂ) :=
        continuous_iff_continuousAt.2 fun ξ ↦
          (hdiff_g (ξ : ℂ) (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt
      refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      have hbx := hb_g (ξ : ℂ) (by simp)
      have hpos : 0 < 1 + ‖ξ‖ := by positivity
      rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simpa [Complex.norm_real, Real.norm_eq_abs] using hbx
    have hzero_g := PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound hD hdiff_g hint_g hb_g
    have hzero_neg : (∫ ξ : ℝ, g (-(ξ : ℂ))) = 0 := by
      have hchg : (∫ ξ : ℝ, g (-(ξ : ℂ))) = ∫ ξ : ℝ, g (ξ : ℂ) := by
        simpa [Complex.ofReal_neg] using
          integral_neg_eq_self (μ := volume) (fun ξ : ℝ ↦ g (ξ : ℂ))
      rw [hchg, hzero_g]
    have hneg_eq : (fun ξ : ℝ ↦ g (-(ξ : ℂ))) = fun ξ : ℝ ↦
        Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * F ((ξ : ℂ) + Complex.I * (ε : ℂ)) /
          (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2 := by
      ext ξ
      dsimp only [g]
      simp only [neg_neg]
      congr 2
      ring
    rwa [← hneg_eq]
  have hstep2 : ∀ δ : ℝ, 0 < δ →
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
        (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) = 0 := by
    intro δ hδ
    let m : ℝ := min δ 1
    have hm_pos : 0 < m := lt_min hδ zero_lt_one
    let D : ℝ := 2 * M / m ^ 2
    let bound : ℝ → ℝ := fun ξ ↦ D * (1 + ‖ξ‖) ^ (-2 : ℝ)
    have hbound_int : Integrable bound volume :=
      (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul D
    have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * F ((ξ : ℂ) + Complex.I * (ε : ℂ)) /
          (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) volume := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      have hF_cont_line : Continuous fun ξ : ℝ ↦ F ((ξ : ℂ) + Complex.I * (ε : ℂ)) :=
        hF_cont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun ξ ↦ by
          simp [hε_pos.le]
      have hden_ne : ∀ ξ : ℝ, (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2 ≠ 0 := fun ξ ↦ by
        apply pow_ne_zero 2
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hF_cont_line).div
        (((continuous_const.sub
          (continuous_const.mul Complex.continuous_ofReal)).pow 2)) hden_ne).aestronglyMeasurable
    have h_bd : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ξ : ℝ ∂volume,
        ‖Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * F ((ξ : ℂ) + Complex.I * (ε : ℂ)) /
          (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2‖ ≤ bound ξ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine .of_forall fun ξ ↦ ?_
      have hε_pos : 0 < ε := hε
      have him : 0 ≤ ((ξ : ℂ) + Complex.I * (ε : ℂ)).im := by simp [hε_pos.le]
      have hsq_ge := (norm_one_add_I_mul_ofReal_mul_sq_ge hδ (ζ := -(ξ : ℂ)) (by simp)).1
      have hden_eq :
          1 - Complex.I * (δ : ℂ) * (ξ : ℂ) = 1 + Complex.I * (δ : ℂ) * (-(ξ : ℂ)) := by ring
      have hnorm_neg : ‖-(ξ : ℂ)‖ = ‖ξ‖ := by simp
      rw [← hden_eq, hnorm_neg] at hsq_ge
      have hden_pos : 0 < ‖1 - Complex.I * (δ : ℂ) * (ξ : ℂ)‖ ^ 2 :=
        (by positivity : 0 < (1 / 2 : ℝ) * m ^ 2 * (1 + ‖ξ‖) ^ 2).trans_le hsq_ge
      have hinv_le : ‖(1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2‖⁻¹ ≤
          (2 / m ^ 2) * ((1 + ‖ξ‖) ^ 2)⁻¹ := by
        rw [norm_pow, inv_le_iff_one_le_mul₀ hden_pos]
        calc (1 : ℝ)
            = (2 / m ^ 2) * ((1 + ‖ξ‖) ^ 2)⁻¹ * ((1 / 2 : ℝ) * m ^ 2 * (1 + ‖ξ‖) ^ 2) := by
              field_simp [hm_pos.ne', (by positivity : (1 + ‖ξ‖) ≠ 0)]
          _ ≤ (2 / m ^ 2) * ((1 + ‖ξ‖) ^ 2)⁻¹ * ‖1 - Complex.I * (δ : ℂ) * (ξ : ℂ)‖ ^ 2 := by
              gcongr
      have hexp1 : ‖Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [show Complex.I * (x₀ : ℂ) * (ξ : ℂ) = ((x₀ * ξ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_div, div_eq_mul_inv, norm_mul, hexp1, one_mul]
      calc ‖F ((ξ : ℂ) + Complex.I * (ε : ℂ))‖ * ‖(1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2‖⁻¹
          ≤ M * ((2 / m ^ 2) * ((1 + ‖ξ‖) ^ 2)⁻¹) :=
            mul_le_mul (hM _ him) hinv_le (inv_nonneg.mpr (norm_nonneg _)) hM0
        _ = bound ξ := by
            dsimp only [bound, D]
            have hpos : 0 < 1 + ‖ξ‖ := by positivity
            rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
    have h_lim : ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun ε : ℝ ↦
        Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * F ((ξ : ℂ) + Complex.I * (ε : ℂ)) /
          (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
          (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2)) := by
      refine .of_forall fun ξ ↦ ?_
      rw [← hF_real ξ]
      have htend_arg : Tendsto (fun ε : ℝ ↦ (ξ : ℂ) + Complex.I * (ε : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (ξ : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun ε : ℝ ↦ (ξ : ℂ) + Complex.I * (ε : ℂ) :=
            continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε_pos : 0 < ε := hε
          simp [hε_pos.le]
      have hF_lim : Tendsto (fun ε : ℝ ↦ F ((ξ : ℂ) + Complex.I * (ε : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (F (ξ : ℂ))) :=
        (hF_cont (ξ : ℂ) (by simp)).tendsto.comp htend_arg
      exact (tendsto_const_nhds.mul hF_lim).div_const _
    have htend_int := tendsto_integral_filter_of_dominated_convergence
      bound hmeas h_bd hbound_int h_lim
    have hconst : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (∫ ξ : ℝ, Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) *
          F ((ξ : ℂ) + Complex.I * (ε : ℂ)) / (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hstep1 δ hδ ε hε
    exact tendsto_nhds_unique htend_int (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  have hmeas2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
        (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) volume := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    have hbf_cont : Continuous (bochnerFourier (f : ℝ → ℂ)) := by
      have heq : bochnerFourier (f : ℝ → ℂ) = fun ξ : ℝ ↦
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
            ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
        ext ξ
        rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, Nat.cast_one]
        rfl
      rw [heq]
      exact ((𝓕 f).continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ))
    have hden_ne : ∀ ξ : ℝ, (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2 ≠ 0 := fun ξ ↦ by
      apply pow_ne_zero 2
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hbf_cont).div
      ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow 2)
      hden_ne).aestronglyMeasurable
  have h_bd2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ‖Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
        (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2‖ ≤ ‖bochnerFourier (f : ℝ → ℂ) ξ‖ := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    refine .of_forall fun ξ ↦ ?_
    have hden_ge : 1 ≤ ‖1 - Complex.I * (δ : ℂ) * (ξ : ℂ)‖ := by
      have hre : (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)).re = 1 := by simp
      calc (1 : ℝ) = |(1 - Complex.I * (δ : ℂ) * (ξ : ℂ)).re| := by rw [hre]; norm_num
        _ ≤ ‖1 - Complex.I * (δ : ℂ) * (ξ : ℂ)‖ := Complex.abs_re_le_norm _
    have hsq_ge : 1 ≤ ‖(1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2‖ := by
      rw [norm_pow]
      nlinarith
    have hexp1 : ‖Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [show Complex.I * (x₀ : ℂ) * (ξ : ℂ) = ((x₀ * ξ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_div, norm_mul, hexp1, one_mul]
    exact div_le_self (norm_nonneg _) hsq_ge
  have h_lim2 : ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun δ : ℝ ↦
      Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
        (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ)) := by
    refine .of_forall fun ξ ↦ ?_
    have hc : Continuous fun δ : ℝ ↦
        Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
          (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2 := by
      refine continuous_const.div
        ((continuous_const.sub
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).pow 2) ?_
      intro δ
      apply pow_ne_zero 2
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have htend_int2 := tendsto_integral_filter_of_dominated_convergence
    (fun ξ : ℝ ↦ ‖bochnerFourier (f : ℝ → ℂ) ξ‖)
    hmeas2 h_bd2 (integrable_bochnerFourier_schwartz f).norm h_lim2
  have hconst2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ /
        (1 - Complex.I * (δ : ℂ) * (ξ : ℂ)) ^ 2) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hstep2 δ hδ
  exact tendsto_nhds_unique htend_int2
    (tendsto_const_nhds.congr' (hconst2.mono fun _ h ↦ h.symm))

/-- **Half-line Paley–Wiener–Stein theorem (`Set.Iic 0`, Bochner–Fourier form)**:
a Schwartz function `f : 𝓢(ℝ, ℂ)` satisfies `tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0` if and only if
`bochnerFourier (f : ℝ → ℂ)` extends to a bounded continuous function `F` on `{z : ℂ | 0 ≤ z.im}`
that is holomorphic on `{z : ℂ | 0 < z.im}` (in which case `F` coincides with
`bochnerFourierComplex (f : ℝ → ℂ)` on `{z : ℂ | 0 ≤ z.im}`). -/
theorem tsupport_subset_Iic_zero_iff_bochnerFourier (f : 𝓢(ℝ, ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0 ↔
      ∃ F : ℂ → ℂ, ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
        BddAbove (norm ∘ F '' {z : ℂ | 0 ≤ z.im}) ∧
        DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        ∀ ξ : ℝ, F (ξ : ℂ) = bochnerFourier (f : ℝ → ℂ) ξ := by
  constructor
  · intro hf
    refine ⟨bochnerFourierComplex (f : ℝ → ℂ),
      continuousOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf,
      bddAbove_norm_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf,
      differentiableOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf,
      fun ξ ↦ bochnerFourierComplex_ofReal (f : ℝ → ℂ) ξ⟩
  · rintro ⟨F, hF_cont, hF_bdd, hF_diff, hF_real⟩
    refine (tsupport_subset_Iic_zero_iff_forall_pos f).2 fun x₀ hx₀ ↦ ?_
    have hint0 := integral_exp_mul_bochnerFourier_eq_zero_of_im_nonneg_extension
      f hF_cont hF_bdd hF_diff hF_real hx₀
    have hinv : f x₀ = bochnerFourier (fun ξ : ℝ ↦ bochnerFourier (f : ℝ → ℂ) (-ξ)) x₀ :=
      (MeasureTheory.Lp.bochnerFourier_bochnerFourier_neg_schwartz f x₀).symm
    rw [hinv, bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one]
    have hint_eq : (∫ ξ : ℝ, Complex.exp (-(⟪ξ, x₀⟫_ℝ : ℂ) * Complex.I) •
          bochnerFourier (f : ℝ → ℂ) (-ξ)) =
        ∫ ξ : ℝ, Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ := by
      rw [← integral_neg_eq_self (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (x₀ : ℂ) * (ξ : ℂ)) * bochnerFourier (f : ℝ → ℂ) ξ)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2
      push_cast
      ring
    rw [hint_eq, hint0, smul_zero]

/-- **Lower-half-plane boundary uniqueness**: if `tsupport f ⊆ Set.Ici 0` and `F : ℂ → ℂ` is
continuous on `{z | z.im ≤ 0}`, holomorphic on `{z | z.im < 0}`, and agrees with
`bochnerFourier (f : ℝ → ℂ)` on `ℝ`, then `F` agrees with `bochnerFourierComplex (f : ℝ → ℂ)` on
all of `{z | z.im ≤ 0}`. -/
theorem eqOn_bochnerFourierComplex_of_im_nonpos {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0) {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F {z : ℂ | z.im ≤ 0})
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | z.im < 0})
    (hF_real : ∀ ξ : ℝ, F (ξ : ℂ) = bochnerFourier (f : ℝ → ℂ) ξ) :
    EqOn F (bochnerFourierComplex (f : ℝ → ℂ)) {z : ℂ | z.im ≤ 0} := by
  let g : 𝓢(ℝ, ℂ) := compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f
  have hg_eq : (g : ℝ → ℂ) = fun x : ℝ ↦ f (-x) := rfl
  have hg_supp : tsupport (g : ℝ → ℂ) ⊆ Set.Iic 0 := by
    refine (tsupport_subset_Iic_zero_iff_forall_pos g).2 fun x hx ↦ ?_
    exact (tsupport_subset_Ici_zero_iff_forall_neg f).1 hf (-x) (neg_lt_zero.mpr hx)
  let G : ℂ → ℂ := fun z ↦ F (-z)
  have hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.im} :=
    hF_cont.comp continuous_neg.continuousOn fun z hz ↦ by simpa using hz
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
    hF_diff.comp differentiable_neg.differentiableOn fun z hz ↦ by simpa using hz
  have hG_real : ∀ ξ : ℝ, G (ξ : ℂ) = bochnerFourier (g : ℝ → ℂ) ξ := fun ξ ↦ by
    dsimp only [G]
    rw [← Complex.ofReal_neg, hF_real (-ξ), ← bochnerFourierComplex_ofReal,
      Complex.ofReal_neg, ← bochnerFourierComplex_neg_arg, ← hg_eq, bochnerFourierComplex_ofReal]
  have hG_eq := eqOn_bochnerFourierComplex_of_im_nonneg hg_supp hG_cont hG_diff hG_real
  intro z hz
  have hneg_im : 0 ≤ (-z).im := by simpa using hz
  have hz_eq := hG_eq hneg_im
  dsimp only [G] at hz_eq
  rw [neg_neg] at hz_eq
  rw [hz_eq, hg_eq, bochnerFourierComplex_neg_arg, neg_neg]

/-- **Half-line Paley–Wiener–Stein theorem (`Set.Ici 0`, Bochner–Fourier form)**:
a Schwartz function `f : 𝓢(ℝ, ℂ)` satisfies `tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0` if and only if
`bochnerFourier (f : ℝ → ℂ)` extends to a bounded continuous function `F` on `{z : ℂ | z.im ≤ 0}`
that is holomorphic on `{z : ℂ | z.im < 0}`. -/
theorem tsupport_subset_Ici_zero_iff_bochnerFourier (f : 𝓢(ℝ, ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0 ↔
      ∃ F : ℂ → ℂ, ContinuousOn F {z : ℂ | z.im ≤ 0} ∧
        BddAbove (norm ∘ F '' {z : ℂ | z.im ≤ 0}) ∧
        DifferentiableOn ℂ F {z : ℂ | z.im < 0} ∧
        ∀ ξ : ℝ, F (ξ : ℂ) = bochnerFourier (f : ℝ → ℂ) ξ := by
  let g : 𝓢(ℝ, ℂ) := compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f
  have hg_eq : (g : ℝ → ℂ) = fun x : ℝ ↦ f (-x) := rfl
  have hsupp_iff : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0 ↔ tsupport (g : ℝ → ℂ) ⊆ Set.Iic 0 := by
    rw [tsupport_subset_Ici_zero_iff_forall_neg, tsupport_subset_Iic_zero_iff_forall_pos]
    exact ⟨fun h x hx ↦ h (-x) (neg_lt_zero.mpr hx),
      fun h x hx ↦ by simpa [g] using h (-x) (neg_pos.mpr hx)⟩
  have hbf_g : ∀ ξ : ℝ, bochnerFourier (g : ℝ → ℂ) ξ = bochnerFourier (f : ℝ → ℂ) (-ξ) := fun ξ ↦ by
    rw [← bochnerFourierComplex_ofReal, hg_eq, bochnerFourierComplex_neg_arg,
      ← Complex.ofReal_neg, bochnerFourierComplex_ofReal]
  rw [hsupp_iff, tsupport_subset_Iic_zero_iff_bochnerFourier g]
  constructor
  · rintro ⟨G, hG_cont, hG_bdd, hG_diff, hG_real⟩
    refine ⟨fun z ↦ G (-z),
      hG_cont.comp continuous_neg.continuousOn (fun z hz ↦ by simpa using hz), ?_,
      hG_diff.comp differentiable_neg.differentiableOn (fun z hz ↦ by simpa using hz),
      fun ξ ↦ by dsimp only; rw [← Complex.ofReal_neg, hG_real (-ξ), hbf_g, neg_neg]⟩
    obtain ⟨M, hM⟩ := hG_bdd
    exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM ⟨-z, by simpa using hz, rfl⟩⟩
  · rintro ⟨F, hF_cont, hF_bdd, hF_diff, hF_real⟩
    refine ⟨fun z ↦ F (-z),
      hF_cont.comp continuous_neg.continuousOn (fun z hz ↦ by simpa using hz), ?_,
      hF_diff.comp differentiable_neg.differentiableOn (fun z hz ↦ by simpa using hz),
      fun ξ ↦ by dsimp only; rw [← Complex.ofReal_neg, hF_real (-ξ), hbf_g]⟩
    obtain ⟨M, hM⟩ := hF_bdd
    exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM ⟨-z, by simpa using hz, rfl⟩⟩

private lemma fourier_eq_sqrt_two_pi_smul_bochnerFourier (f : ℝ → ℂ) (η : ℝ) :
    𝓕 f η = ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) • bochnerFourier f (2 * Real.pi * η) := by
  rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, Nat.cast_one, smul_smul]
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hinv : (2 * Real.pi)⁻¹ • (2 * Real.pi * η) = η := by
    rw [smul_eq_mul, inv_mul_cancel_left₀ hpi.ne']
  rw [hinv, ← Real.rpow_add hpi, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero,
    one_smul]

/-- **Half-line Paley–Wiener–Stein theorem (`Set.Iic 0`, Mathlib `𝓕` form)**:
a Schwartz function `f : 𝓢(ℝ, ℂ)` satisfies `tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0` if and only if
`𝓕 (f : ℝ → ℂ)` extends to a bounded continuous function `F` on `{z : ℂ | 0 ≤ z.im}` that is
holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem tsupport_subset_Iic_zero_iff_fourier (f : 𝓢(ℝ, ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0 ↔
      ∃ F : ℂ → ℂ, ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
        BddAbove (norm ∘ F '' {z : ℂ | 0 ≤ z.im}) ∧
        DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        ∀ η : ℝ, F (η : ℂ) = 𝓕 (f : ℝ → ℂ) η := by
  rw [tsupport_subset_Iic_zero_iff_bochnerFourier f]
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  constructor
  · rintro ⟨G, hG_cont, hG_bdd, hG_diff, hG_real⟩
    let c : ℂ := ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ)
    let F : ℂ → ℂ := fun z ↦ c * G ((2 * Real.pi : ℂ) * z)
    have hmul_cont : Continuous fun z : ℂ ↦ (2 * Real.pi : ℂ) * z :=
      continuous_const.mul continuous_id
    have hmul_diff : Differentiable ℂ fun z : ℂ ↦ (2 * Real.pi : ℂ) * z :=
      differentiable_id.const_mul _
    refine ⟨F, continuousOn_const.mul (hG_cont.comp hmul_cont.continuousOn fun z hz ↦ ?_), ?_,
      (hG_diff.comp hmul_diff.differentiableOn fun z hz ↦ ?_).const_mul c, fun η ↦ ?_⟩
    · simpa [Complex.mul_im, hpi.le] using mul_nonneg hpi.le hz
    · obtain ⟨M, hM⟩ := hG_bdd
      refine ⟨‖c‖ * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      dsimp only [Function.comp_apply, F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hM ⟨(2 * Real.pi : ℂ) * z, by simpa [Complex.mul_im, hpi.le] using mul_nonneg hpi.le hz,
          rfl⟩)
        (norm_nonneg c)
    · simpa [Complex.mul_im] using mul_pos hpi hz
    · dsimp only [F, c]
      rw [show (2 * Real.pi : ℂ) * (η : ℂ) = ((2 * Real.pi * η : ℝ) : ℂ) by push_cast; ring,
        hG_real, fourier_eq_sqrt_two_pi_smul_bochnerFourier, Complex.real_smul]
  · rintro ⟨F, hF_cont, hF_bdd, hF_diff, hF_real⟩
    let c' : ℂ := ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ)
    let G : ℂ → ℂ := fun z ↦ c' * F (((2 * Real.pi : ℝ)⁻¹ : ℂ) * z)
    have hinv_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr hpi
    have hmul_cont : Continuous fun z : ℂ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * z :=
      continuous_const.mul continuous_id
    have hmul_diff : Differentiable ℂ fun z : ℂ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * z :=
      differentiable_id.const_mul _
    refine ⟨G, continuousOn_const.mul (hF_cont.comp hmul_cont.continuousOn fun z hz ↦ ?_), ?_,
      (hF_diff.comp hmul_diff.differentiableOn fun z hz ↦ ?_).const_mul c', fun ξ ↦ ?_⟩
    · simpa [Complex.mul_im] using mul_nonneg hinv_pos.le hz
    · obtain ⟨M, hM⟩ := hF_bdd
      refine ⟨‖c'‖ * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      dsimp only [Function.comp_apply, G]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hM ⟨((2 * Real.pi : ℝ)⁻¹ : ℂ) * z,
          by simpa [Complex.mul_im] using mul_nonneg hinv_pos.le hz, rfl⟩)
        (norm_nonneg c')
    · simpa [Complex.mul_im] using mul_pos hinv_pos hz
    · dsimp only [G, c']
      rw [show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (ξ : ℂ) = (((2 * Real.pi)⁻¹ * ξ : ℝ) : ℂ) by
          push_cast; rfl, hF_real, bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ,
        Nat.cast_one, Complex.real_smul]
      rfl

/-- **Half-line Paley–Wiener–Stein theorem (`Set.Ici 0`, Mathlib `𝓕` form)**:
a Schwartz function `f : 𝓢(ℝ, ℂ)` satisfies `tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0` if and only if
`𝓕 (f : ℝ → ℂ)` extends to a bounded continuous function `F` on `{z : ℂ | z.im ≤ 0}` that is
holomorphic on `{z : ℂ | z.im < 0}`. -/
theorem tsupport_subset_Ici_zero_iff_fourier (f : 𝓢(ℝ, ℂ)) :
    tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0 ↔
      ∃ F : ℂ → ℂ, ContinuousOn F {z : ℂ | z.im ≤ 0} ∧
        BddAbove (norm ∘ F '' {z : ℂ | z.im ≤ 0}) ∧
        DifferentiableOn ℂ F {z : ℂ | z.im < 0} ∧
        ∀ η : ℝ, F (η : ℂ) = 𝓕 (f : ℝ → ℂ) η := by
  let g : 𝓢(ℝ, ℂ) := compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f
  have hsupp_iff : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0 ↔ tsupport (g : ℝ → ℂ) ⊆ Set.Iic 0 := by
    rw [tsupport_subset_Ici_zero_iff_forall_neg, tsupport_subset_Iic_zero_iff_forall_pos]
    constructor
    · intro h x hx; exact h (-x) (neg_lt_zero.mpr hx)
    · intro h x hx; simpa [g] using h (-x) (neg_pos.mpr hx)
  have hf_g : ∀ η : ℝ, 𝓕 (g : ℝ → ℂ) η = 𝓕 (f : ℝ → ℂ) (-η) := fun η ↦ by
    have hg_eq : (g : ℝ → ℂ) = fun x : ℝ ↦ f (-x) := rfl
    rw [hg_eq, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self (μ := volume)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp only [neg_neg, smul_eq_mul]; congr 2; push_cast; ring
  rw [hsupp_iff, tsupport_subset_Iic_zero_iff_fourier g]
  constructor
  · rintro ⟨G, hG_cont, hG_bdd, hG_diff, hG_real⟩
    refine ⟨fun z ↦ G (-z),
      hG_cont.comp continuous_neg.continuousOn (fun z hz ↦ by simpa using hz), ?_,
      hG_diff.comp differentiable_neg.differentiableOn (fun z hz ↦ by simpa using hz),
      fun η ↦ by dsimp only; rw [← Complex.ofReal_neg, hG_real (-η), hf_g, neg_neg]⟩
    obtain ⟨M, hM⟩ := hG_bdd
    exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM ⟨-z, by simpa using hz, rfl⟩⟩
  · rintro ⟨F, hF_cont, hF_bdd, hF_diff, hF_real⟩
    refine ⟨fun z ↦ F (-z),
      hF_cont.comp continuous_neg.continuousOn (fun z hz ↦ by simpa using hz), ?_,
      hF_diff.comp differentiable_neg.differentiableOn (fun z hz ↦ by simpa using hz),
      fun η ↦ by dsimp only; rw [← Complex.ofReal_neg, hF_real (-η), hf_g]⟩
    obtain ⟨M, hM⟩ := hF_bdd
    exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM ⟨-z, by simpa using hz, rfl⟩⟩

end ConverseHalfLine

section MultiplierSupport

/-- Integration by parts on `(-∞, 0]`: if `tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0` and `0 ≤ z.im`, then
`bochnerFourierComplex ((-Complex.I) • derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) z = z * bochnerFourierComplex f z`.
-/
theorem bochnerFourierComplex_neg_I_smul_derivCLM {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) {z : ℂ} (hz : 0 ≤ z.im) :
    bochnerFourierComplex (((-Complex.I) • derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) z =
      z * bochnerFourierComplex (f : ℝ → ℂ) z := by
  let h : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (x : ℂ) * z) * f x
  let h' : ℝ → ℂ := fun x ↦
    (-Complex.I * z) * (Complex.exp (-Complex.I * (x : ℂ) * z) * f x) +
      Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x
  have hderiv : ∀ x ∈ Set.Iic (0 : ℝ), HasDerivAt h (h' x) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * z))
        ((-Complex.I * z) * Complex.exp (-Complex.I * (x : ℂ) * z)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ) * z) (-Complex.I * z) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I)).mul_const z
      exact hlin.cexp.congr_deriv (by ring)
    exact (hexp.mul (f.hasDerivAt x)).congr_deriv (by dsimp only [h']; ring)
  have hdf_supp : tsupport (derivCLM ℂ ℂ f : ℝ → ℂ) ⊆ Set.Iic 0 :=
    (tsupport_derivCLM_subset ℂ f).trans hf
  have h_int1 : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) * f x) volume :=
    integrable_cexp_neg_I_mul_smul hf hz
  have h_int2 : Integrable (fun x : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x) volume :=
    integrable_cexp_neg_I_mul_smul hdf_supp hz
  have hh'_int : IntegrableOn h' (Iic 0) volume :=
    ((h_int1.const_mul (-Complex.I * z)).add h_int2).integrableOn
  have hh_tend : Tendsto h atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using f.tendsto_cocompact.norm.mono_left atBot_le_cocompact)
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
    simpa [h] using norm_cexp_neg_I_mul_smul_le hf hz x
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hh'_int hh_tend
  have hf0 : f 0 = 0 := apply_zero_of_tsupport_subset_Iic_zero hf
  have hh0 : h 0 = 0 := by simp [h, hf0]
  rw [hh0, sub_zero] at hftc
  have hiic1 : ∫ x in Iic (0 : ℝ), Complex.exp (-Complex.I * (x : ℂ) * z) * f x =
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx' : 0 < x := lt_of_not_ge (by simpa using hx)
    simp [(tsupport_subset_Iic_zero_iff_forall_pos f).1 hf x hx']
  have hiic2 : ∫ x in Iic (0 : ℝ), Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x =
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx' : 0 < x := lt_of_not_ge (by simpa using hx)
    have hd0 : deriv (f : ℝ → ℂ) x = 0 :=
      (tsupport_subset_Iic_zero_iff_forall_pos (derivCLM ℂ ℂ f)).1 hdf_supp x hx'
    simp [hd0]
  have hsplit : ∫ x in Iic (0 : ℝ), h' x =
      (-Complex.I * z) * (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x) +
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x := by
    have ha : ∫ x in Iic (0 : ℝ), h' x =
        (∫ x in Iic (0 : ℝ), (-Complex.I * z) * (Complex.exp (-Complex.I * (x : ℂ) * z) * f x)) +
          ∫ x in Iic (0 : ℝ), Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x :=
      integral_add (h_int1.const_mul (-Complex.I * z)).integrableOn h_int2.integrableOn
    rw [ha, integral_const_mul, hiic1, hiic2]
  have hid : (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * deriv (f : ℝ → ℂ) x) =
      Complex.I * z * ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x := by
    rw [hsplit] at hftc
    rw [eq_neg_of_add_eq_zero_right hftc]
    ring
  have hsmul_coe : (((-Complex.I) • derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      (-Complex.I) • (derivCLM ℂ ℂ f : ℝ → ℂ) := rfl
  rw [hsmul_coe, bochnerFourierComplex_smul, bochnerFourierComplex_apply,
    bochnerFourierComplex_apply]
  simp only [derivCLM_apply, smul_eq_mul]
  rw [hid, Complex.real_smul, Complex.real_smul]
  calc -Complex.I * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) *
        (Complex.I * z * ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x))
      = (-(Complex.I * Complex.I)) * z * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x) := by ring
    _ = z * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * z) * f x) := by
        rw [Complex.I_mul_I]; ring

/-- Shifted-derivative iteration on `(-∞, 0]`: for every `f : 𝓢(ℝ, ℂ)` with `tsupport f ⊆ Iic 0`
and every `K : ℕ`, there exists `g : 𝓢(ℝ, ℂ)` with `tsupport g ⊆ Iic 0` whose complexified
Bochner–Fourier transform satisfies
`bochnerFourierComplex g z = (z + I)^K * bochnerFourierComplex f z` for all `0 ≤ z.im`. -/
theorem exists_tsupport_subset_Iic_zero_bochnerFourierComplex_eq_add_I_pow_mul
    {f : 𝓢(ℝ, ℂ)} (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) (K : ℕ) :
    ∃ g : 𝓢(ℝ, ℂ), tsupport (g : ℝ → ℂ) ⊆ Set.Iic 0 ∧
      ∀ z : ℂ, 0 ≤ z.im →
        bochnerFourierComplex (g : ℝ → ℂ) z =
          (z + Complex.I) ^ K * bochnerFourierComplex (f : ℝ → ℂ) z := by
  let D : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    (-Complex.I) • derivCLM ℂ ℂ + Complex.I • ContinuousLinearMap.id ℂ _
  have hD_supp : ∀ u : 𝓢(ℝ, ℂ), tsupport (u : ℝ → ℂ) ⊆ Set.Iic 0 →
      tsupport (D u : ℝ → ℂ) ⊆ Set.Iic 0 := fun u hu ↦ by
    refine (tsupport_subset_Iic_zero_iff_forall_pos (D u)).2 fun x hx ↦ ?_
    have h1 : deriv (u : ℝ → ℂ) x = 0 :=
      (tsupport_subset_Iic_zero_iff_forall_pos (derivCLM ℂ ℂ u)).1
        ((tsupport_derivCLM_subset ℂ u).trans hu) x hx
    have h2 : u x = 0 := (tsupport_subset_Iic_zero_iff_forall_pos u).1 hu x hx
    change (-Complex.I) * deriv (u : ℝ → ℂ) x + Complex.I * u x = 0
    simp [h1, h2]
  have hD_bf : ∀ u : 𝓢(ℝ, ℂ), tsupport (u : ℝ → ℂ) ⊆ Set.Iic 0 → ∀ z : ℂ, 0 ≤ z.im →
      bochnerFourierComplex (D u : ℝ → ℂ) z =
        (z + Complex.I) * bochnerFourierComplex (u : ℝ → ℂ) z :=
    fun u hu z hz ↦ by
      have h1 := integrable_cexp_neg_I_mul_smul ((tsupport_derivCLM_subset ℂ u).trans hu) hz
      have h2 := integrable_cexp_neg_I_mul_smul hu hz
      have h1' : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * z) •
          (((-Complex.I) • derivCLM ℂ ℂ u : 𝓢(ℝ, ℂ)) x)) volume := by
        refine (h1.const_mul (-Complex.I)).congr (.of_forall fun x ↦ ?_)
        dsimp only; rw [smul_eq_mul, smul_apply, smul_eq_mul]; ring
      have h2' : Integrable (fun x : ℝ ↦
          Complex.exp (-Complex.I * (x : ℂ) * z) • ((Complex.I • u : 𝓢(ℝ, ℂ)) x)) volume := by
        refine (h2.const_mul Complex.I).congr (.of_forall fun x ↦ ?_)
        dsimp only; rw [smul_eq_mul, smul_apply, smul_eq_mul]; ring
      have hcoe : (D u : ℝ → ℂ) = (((-Complex.I) • derivCLM ℂ ℂ u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) +
          ((Complex.I • u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := rfl
      rw [hcoe, bochnerFourierComplex_add h1' h2', bochnerFourierComplex_neg_I_smul_derivCLM hu hz]
      have hsmul_coe : ((Complex.I • u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = Complex.I • (u : ℝ → ℂ) := rfl
      have hsmul : bochnerFourierComplex ((Complex.I • u : 𝓢(ℝ, ℂ)) : ℝ → ℂ) z =
          Complex.I * bochnerFourierComplex (u : ℝ → ℂ) z := by
        rw [hsmul_coe, bochnerFourierComplex_smul]
      rw [hsmul]
      ring
  induction K with
  | zero => exact ⟨f, hf, fun z _ ↦ by simp⟩
  | succ K ih =>
    obtain ⟨g, hg_supp, hg_bf⟩ := ih
    refine ⟨D g, hD_supp g hg_supp, fun z hz ↦ ?_⟩
    rw [hD_bf g hg_supp z hz, hg_bf z hz, pow_succ']
    ring

private lemma one_add_norm_le_three_mul_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) :
    1 + ‖z‖ ≤ 3 * ‖z + Complex.I‖ := by
  have him : 1 ≤ ‖z + Complex.I‖ := by
    calc (1 : ℝ) ≤ z.im + 1 := by linarith
      _ = (z + Complex.I).im := by simp
      _ ≤ |(z + Complex.I).im| := le_abs_self _
      _ ≤ ‖z + Complex.I‖ := Complex.abs_im_le_norm _
  have hz_le : ‖z‖ ≤ 2 * ‖z + Complex.I‖ := by
    calc ‖z‖ = ‖(z + Complex.I) - Complex.I‖ := by simp
      _ ≤ ‖z + Complex.I‖ + ‖Complex.I‖ := norm_sub_le _ _
      _ = ‖z + Complex.I‖ + 1 := by simp
      _ ≤ ‖z + Complex.I‖ + ‖z + Complex.I‖ := by linarith
      _ = 2 * ‖z + Complex.I‖ := by ring
  linarith

private lemma hasTemperateGrowth_comp_two_pi {P : ℝ → ℂ} (hP : P.HasTemperateGrowth) :
    (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)).HasTemperateGrowth :=
  hP.comp (((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)

/-- **Half-line support preservation for Fourier multipliers (`Set.Iic 0`)**:
if `P : ℝ → ℂ` has temperate growth and extends continuously to `Pext : ℂ → ℂ` on
`{z : ℂ | 0 ≤ z.im}`, holomorphically on `{z : ℂ | 0 < z.im}`, with polynomial growth
`‖Pext z‖ ≤ C * (1 + ‖z‖) ^ K`, then `fourierMultiplierCLM ℂ (fun ξ ↦ P (2 * Real.pi * ξ))`
preserves `tsupport ⊆ Set.Iic 0`. -/
theorem tsupport_fourierMultiplierCLM_subset_Iic_zero {P : ℝ → ℂ}
    (hP_temp : P.HasTemperateGrowth) {Pext : ℂ → ℂ}
    (hPext_cont : ContinuousOn Pext {z : ℂ | 0 ≤ z.im})
    (hPext_diff : DifferentiableOn ℂ Pext {z : ℂ | 0 < z.im})
    (hPext_real : ∀ ξ : ℝ, Pext (ξ : ℂ) = P ξ)
    (hPext_bd : ∃ C ≥ 0, ∃ K : ℕ, ∀ z : ℂ, 0 ≤ z.im → ‖Pext z‖ ≤ C * (1 + ‖z‖) ^ K)
    {f : 𝓢(ℝ, ℂ)} (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) :
    tsupport (fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)) f : ℝ → ℂ) ⊆
      Set.Iic 0 := by
  let m : 𝓢(ℝ, ℂ) := fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)) f
  let F : ℂ → ℂ := fun z ↦ Pext z * bochnerFourierComplex (f : ℝ → ℂ) z
  obtain ⟨C, hC, K, hPK⟩ := hPext_bd
  obtain ⟨gK, hgK_supp, hgK_bf⟩ :=
    exists_tsupport_subset_Iic_zero_bochnerFourierComplex_eq_add_I_pow_mul hf K
  let M : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ x : ℝ, ‖gK x‖
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hF_bdd : BddAbove (norm ∘ F '' {z : ℂ | 0 ≤ z.im}) := by
    refine ⟨C * 3 ^ K * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [Function.comp_apply, F]
    rw [norm_mul]
    have hpow : (1 + ‖z‖) ^ K ≤ 3 ^ K * ‖(z + Complex.I) ^ K‖ := by
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (one_add_norm_le_three_mul_norm_add_I hz) K
    have hbf_le : ‖(z + Complex.I) ^ K * bochnerFourierComplex (f : ℝ → ℂ) z‖ ≤ M := by
      rw [← hgK_bf z hz]
      exact norm_bochnerFourierComplex_le_of_tsupport_subset_Iic_zero hgK_supp hz
    calc ‖Pext z‖ * ‖bochnerFourierComplex (f : ℝ → ℂ) z‖
        ≤ (C * (1 + ‖z‖) ^ K) * ‖bochnerFourierComplex (f : ℝ → ℂ) z‖ :=
          mul_le_mul_of_nonneg_right (hPK z hz) (norm_nonneg _)
      _ ≤ (C * (3 ^ K * ‖(z + Complex.I) ^ K‖)) * ‖bochnerFourierComplex (f : ℝ → ℂ) z‖ := by
          gcongr
      _ = C * 3 ^ K * ‖(z + Complex.I) ^ K * bochnerFourierComplex (f : ℝ → ℂ) z‖ := by
          rw [norm_mul]; ring
      _ ≤ C * 3 ^ K * M := mul_le_mul_of_nonneg_left hbf_le (by positivity)
  have hF_real : ∀ ξ : ℝ, F (ξ : ℂ) = bochnerFourier (m : ℝ → ℂ) ξ := fun ξ ↦ by
    dsimp only [F]
    have hfm : 𝓕 m = smulLeftCLM ℂ (fun η : ℝ ↦ P (2 * Real.pi * η)) (𝓕 f) := by
      dsimp only [m]
      rw [fourierMultiplierCLM_apply]
      exact FourierInvPair.fourier_fourierInv_eq _
    have hfm_eval : ∀ η : ℝ, (𝓕 m) η = P (2 * Real.pi * η) * (𝓕 f) η := fun η ↦ by
      rw [hfm, smulLeftCLM_apply (hasTemperateGrowth_comp_two_pi hP_temp)]
      rfl
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hinv_mul : (2 * Real.pi : ℝ) * ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_eq_mul, mul_inv_cancel_left₀ hpi_ne]
    rw [hPext_real ξ, bochnerFourierComplex_ofReal,
      bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
      ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
      hfm_eval ((2 * Real.pi)⁻¹ • ξ), hinv_mul,
      Complex.real_smul, Complex.real_smul]
    ring
  exact (tsupport_subset_Iic_zero_iff_bochnerFourier m).2
    ⟨F, hPext_cont.mul (continuousOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf),
      hF_bdd,
      hPext_diff.mul (differentiableOn_bochnerFourierComplex_of_tsupport_subset_Iic_zero hf),
      hF_real⟩

private lemma exists_bound_of_polynomial_bound {Pext : ℂ → ℂ}
    (hPext_bd : ∃ C ≥ 0, ∃ Q : Polynomial ℂ, ∀ z : ℂ, 0 ≤ z.im → ‖Pext z‖ ≤ C * ‖Q.eval z‖) :
    ∃ C' ≥ 0, ∃ K : ℕ, ∀ z : ℂ, 0 ≤ z.im → ‖Pext z‖ ≤ C' * (1 + ‖z‖) ^ K := by
  obtain ⟨C, hC, Q, hQ⟩ := hPext_bd
  refine ⟨C * ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖,
    mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), Q.natDegree, fun z hz ↦ ?_⟩
  have hQ_le : ‖Q.eval z‖ ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) *
      (1 + ‖z‖) ^ Q.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg z) (by linarith) i
      _ ≤ (1 + ‖z‖) ^ Q.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi
  calc ‖Pext z‖ ≤ C * ‖Q.eval z‖ := hQ z hz
    _ ≤ C * ((∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * (1 + ‖z‖) ^ Q.natDegree) :=
        mul_le_mul_of_nonneg_left hQ_le hC
    _ = (C * ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * (1 + ‖z‖) ^ Q.natDegree := by
        ring

/-- Polynomial-bound form of `tsupport_fourierMultiplierCLM_subset_Iic_zero`. -/
theorem tsupport_fourierMultiplierCLM_subset_Iic_zero_of_polynomial {P : ℝ → ℂ}
    (hP_temp : P.HasTemperateGrowth) {Pext : ℂ → ℂ}
    (hPext_cont : ContinuousOn Pext {z : ℂ | 0 ≤ z.im})
    (hPext_diff : DifferentiableOn ℂ Pext {z : ℂ | 0 < z.im})
    (hPext_real : ∀ ξ : ℝ, Pext (ξ : ℂ) = P ξ)
    (hPext_bd : ∃ C ≥ 0, ∃ Q : Polynomial ℂ, ∀ z : ℂ, 0 ≤ z.im → ‖Pext z‖ ≤ C * ‖Q.eval z‖)
    {f : 𝓢(ℝ, ℂ)} (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) :
    tsupport (fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)) f : ℝ → ℂ) ⊆
      Set.Iic 0 :=
  tsupport_fourierMultiplierCLM_subset_Iic_zero hP_temp hPext_cont hPext_diff hPext_real
    (exists_bound_of_polynomial_bound hPext_bd) hf

private lemma negSchwartz_fourierMultiplierCLM (g : ℝ → ℂ) (hg : g.HasTemperateGrowth)
    (f : 𝓢(ℝ, ℂ)) :
    compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
        (fourierMultiplierCLM ℂ g f) =
      fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ g (-ξ))
        (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f) := by
  let neg : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
  have hg_neg : (fun ξ : ℝ ↦ g (-ξ)).HasTemperateGrowth :=
    hg.comp (-ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  have hfourier_neg : 𝓕 (neg f) = neg (𝓕 f) := by
    ext ξ
    have hneg_coe : (neg f : ℝ → ℂ) = fun x : ℝ ↦ f (-x) := rfl
    rw [SchwartzMap.fourier_coe, hneg_coe]
    change 𝓕 (fun x : ℝ ↦ f (-x)) ξ = 𝓕 (f : ℝ → ℂ) (-ξ)
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self (μ := volume)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp only [neg_neg, smul_eq_mul]; congr 2; push_cast; ring
  have hfourierInv_neg : ∀ h : 𝓢(ℝ, ℂ), neg (𝓕⁻ h) = 𝓕⁻ (neg h) := fun h ↦ by
    ext x
    have h1 : (neg (𝓕⁻ h) : ℝ → ℂ) x = (𝓕⁻ h) (-x) := rfl
    have hneg_coe : (neg h : ℝ → ℂ) = fun ξ : ℝ ↦ h (-ξ) := rfl
    rw [h1, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hneg_coe,
      Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self (μ := volume)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; simp only [neg_neg, smul_eq_mul]; congr 2; push_cast; ring
  change neg (𝓕⁻ (smulLeftCLM ℂ g (𝓕 f))) = 𝓕⁻ (smulLeftCLM ℂ (fun ξ ↦ g (-ξ)) (𝓕 (neg f)))
  rw [hfourierInv_neg, hfourier_neg]
  congr 1
  ext ξ
  change (smulLeftCLM ℂ g (𝓕 f)) (-ξ) = (smulLeftCLM ℂ (fun ξ ↦ g (-ξ)) (neg (𝓕 f))) ξ
  rw [smulLeftCLM_apply hg, smulLeftCLM_apply hg_neg]
  rfl

/-- **Half-line support preservation for Fourier multipliers (`Set.Ici 0`)**:
if `P : ℝ → ℂ` has temperate growth and extends continuously to `Pext : ℂ → ℂ` on
`{z : ℂ | z.im ≤ 0}`, holomorphically on `{z : ℂ | z.im < 0}`, with polynomial growth
`‖Pext z‖ ≤ C * (1 + ‖z‖) ^ K`, then `fourierMultiplierCLM ℂ (fun ξ ↦ P (2 * Real.pi * ξ))`
preserves `tsupport ⊆ Set.Ici 0`. -/
theorem tsupport_fourierMultiplierCLM_subset_Ici_zero {P : ℝ → ℂ}
    (hP_temp : P.HasTemperateGrowth) {Pext : ℂ → ℂ}
    (hPext_cont : ContinuousOn Pext {z : ℂ | z.im ≤ 0})
    (hPext_diff : DifferentiableOn ℂ Pext {z : ℂ | z.im < 0})
    (hPext_real : ∀ ξ : ℝ, Pext (ξ : ℂ) = P ξ)
    (hPext_bd : ∃ C ≥ 0, ∃ K : ℕ, ∀ z : ℂ, z.im ≤ 0 → ‖Pext z‖ ≤ C * (1 + ‖z‖) ^ K)
    {f : 𝓢(ℝ, ℂ)} (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0) :
    tsupport (fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)) f : ℝ → ℂ) ⊆
      Set.Ici 0 := by
  let neg : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
  let Q : ℝ → ℂ := fun ξ ↦ P (-ξ)
  let Qext : ℂ → ℂ := fun z ↦ Pext (-z)
  have hQ_temp : Q.HasTemperateGrowth :=
    hP_temp.comp (-ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  have hQext_cont : ContinuousOn Qext {z : ℂ | 0 ≤ z.im} :=
    hPext_cont.comp continuous_neg.continuousOn fun z hz ↦ by simpa using hz
  have hQext_diff : DifferentiableOn ℂ Qext {z : ℂ | 0 < z.im} :=
    hPext_diff.comp differentiable_neg.differentiableOn fun z hz ↦ by simpa using hz
  have hQext_real : ∀ ξ : ℝ, Qext (ξ : ℂ) = Q ξ := fun ξ ↦ by
    dsimp only [Qext, Q]; rw [← Complex.ofReal_neg]; exact hPext_real (-ξ)
  have hQext_bd : ∃ C ≥ 0, ∃ K : ℕ, ∀ z : ℂ, 0 ≤ z.im → ‖Qext z‖ ≤ C * (1 + ‖z‖) ^ K := by
    obtain ⟨C, hC, K, hbd⟩ := hPext_bd
    exact ⟨C, hC, K, fun z hz ↦ by simpa [Qext] using hbd (-z) (by simpa using hz)⟩
  have hnf : tsupport (neg f : ℝ → ℂ) ⊆ Set.Iic 0 :=
    (tsupport_subset_Iic_zero_iff_forall_pos (neg f)).2 fun x hx ↦
      (tsupport_subset_Ici_zero_iff_forall_neg f).1 hf (-x) (neg_lt_zero.mpr hx)
  have hmul_sub := tsupport_fourierMultiplierCLM_subset_Iic_zero hQ_temp hQext_cont hQext_diff
    hQext_real hQext_bd hnf
  have hmult_eq : neg (fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)) f) =
      fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ Q (2 * Real.pi * ξ)) (neg f) := by
    have h1 := negSchwartz_fourierMultiplierCLM (fun ξ : ℝ ↦ P (2 * Real.pi * ξ))
      (hasTemperateGrowth_comp_two_pi hP_temp) f
    simpa [neg, Q, mul_neg] using h1
  rw [← hmult_eq] at hmul_sub
  refine (tsupport_subset_Ici_zero_iff_forall_neg _).2 fun x hx ↦ ?_
  have hx' := (tsupport_subset_Iic_zero_iff_forall_pos _).1 hmul_sub (-x) (neg_pos.mpr hx)
  simpa [neg] using hx'

/-- Polynomial-bound form of `tsupport_fourierMultiplierCLM_subset_Ici_zero`. -/
theorem tsupport_fourierMultiplierCLM_subset_Ici_zero_of_polynomial {P : ℝ → ℂ}
    (hP_temp : P.HasTemperateGrowth) {Pext : ℂ → ℂ}
    (hPext_cont : ContinuousOn Pext {z : ℂ | z.im ≤ 0})
    (hPext_diff : DifferentiableOn ℂ Pext {z : ℂ | z.im < 0})
    (hPext_real : ∀ ξ : ℝ, Pext (ξ : ℂ) = P ξ)
    (hPext_bd : ∃ C ≥ 0, ∃ Q : Polynomial ℂ, ∀ z : ℂ, z.im ≤ 0 → ‖Pext z‖ ≤ C * ‖Q.eval z‖)
    {f : 𝓢(ℝ, ℂ)} (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0) :
    tsupport (fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ P (2 * Real.pi * ξ)) f : ℝ → ℂ) ⊆
      Set.Ici 0 := by
  obtain ⟨C, hC, Q, hQ⟩ := hPext_bd
  have hbd' :
      ∃ C ≥ 0, ∃ Q' : Polynomial ℂ, ∀ z : ℂ, 0 ≤ z.im → ‖Pext (-z)‖ ≤ C * ‖Q'.eval z‖ :=
    ⟨C, hC, Q.comp (-Polynomial.X), fun z hz ↦ by
      simpa [Polynomial.eval_comp] using hQ (-z) (by simpa using hz)⟩
  obtain ⟨C', hC', K, hK⟩ := exists_bound_of_polynomial_bound hbd'
  refine tsupport_fourierMultiplierCLM_subset_Ici_zero hP_temp hPext_cont hPext_diff hPext_real
    ⟨C', hC', K, fun z hz ↦ ?_⟩ hf
  simpa using hK (-z) (by simpa using hz)

end MultiplierSupport

section Witnesses

/-- **Negative half-line witness**: the standard Gaussian `SchwartzMap.gaussian` is everywhere
positive on `ℝ`, so its topological support is not contained in `(-∞, 0]`. -/
theorem not_tsupport_gaussian_subset_Iic_zero :
    ¬ (tsupport (SchwartzMap.gaussian (V := ℝ) (by norm_num : (0 : ℝ) < (1 : ℂ).re) : ℝ → ℂ) ⊆
      Set.Iic 0) := by
  intro h
  have h1 := (tsupport_subset_Iic_zero_iff_forall_pos _).1 h 1 one_pos
  rw [SchwartzMap.gaussian_apply] at h1
  exact Complex.exp_ne_zero _ h1

/-- **Negative half-line witness**: the standard Gaussian `SchwartzMap.gaussian` is not supported
in `[0, ∞)`. -/
theorem not_tsupport_gaussian_subset_Ici_zero :
    ¬ (tsupport (SchwartzMap.gaussian (V := ℝ) (by norm_num : (0 : ℝ) < (1 : ℂ).re) : ℝ → ℂ) ⊆
      Set.Ici 0) := by
  intro h
  have h1 := (tsupport_subset_Ici_zero_iff_forall_neg _).1 h (-1) (by norm_num)
  rw [SchwartzMap.gaussian_apply] at h1
  exact Complex.exp_ne_zero _ h1

/-- The rational symbol `ξ ↦ (1 - i ξ)⁻¹` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_inv_one_sub_I_mul :
    (fun ξ : ℝ ↦ (1 - Complex.I * (ξ : ℂ))⁻¹).HasTemperateGrowth := by
  have heq : (fun ξ : ℝ ↦ (1 - Complex.I * (ξ : ℂ))⁻¹) =
      fun ξ : ℝ ↦ (1 + Complex.I * (ξ : ℂ)) * (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    ext ξ
    have hmul : (1 - Complex.I * (ξ : ℂ)) * (1 + Complex.I * (ξ : ℂ)) =
        (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [Real.norm_eq_abs, sq_abs]; push_cast; linear_combination -(ξ : ℂ) ^ 2 * hi
    have hne : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Real.rpow_neg_one, Complex.ofReal_inv, ← hmul, eq_comm]
    have h1 : 1 - Complex.I * (ξ : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    have h2 : 1 + Complex.I * (ξ : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    field_simp [h1, h2]
  rw [heq]
  have hlin : (fun ξ : ℝ ↦ 1 + Complex.I * (ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add
      ((Function.HasTemperateGrowth.const Complex.I).mul Complex.ofRealCLM.hasTemperateGrowth)
  have hinv : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1))
  exact hlin.mul hinv

/-- The rational symbol `ξ ↦ (1 + i ξ)⁻¹` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_inv_one_add_I_mul :
    (fun ξ : ℝ ↦ (1 + Complex.I * (ξ : ℂ))⁻¹).HasTemperateGrowth := by
  have heq : (fun ξ : ℝ ↦ (1 + Complex.I * (ξ : ℂ))⁻¹) =
      fun ξ : ℝ ↦ (1 - Complex.I * (-ξ : ℝ))⁻¹ := by
    ext ξ; push_cast; ring_nf
  rw [heq]
  exact hasTemperateGrowth_inv_one_sub_I_mul.comp (-ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth

/-- **Positive rational multiplier witness (`Set.Iic 0`)**: the resolvent Fourier multiplier
`fourierMultiplierCLM ℂ (fun ξ ↦ (1 - Complex.I * (2 * π * ξ))⁻¹)` preserves `tsupport ⊆ Set.Iic 0`.
-/
theorem tsupport_fourierMultiplierCLM_inv_one_sub_I_mul_subset_Iic_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0) :
    tsupport (fourierMultiplierCLM ℂ
        (fun ξ : ℝ ↦ (1 - Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹) f : ℝ → ℂ) ⊆
      Set.Iic 0 := by
  let Pext : ℂ → ℂ := fun z ↦ (1 - Complex.I * z)⁻¹
  have hge : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖1 - Complex.I * z‖ := fun z hz ↦ by
    have hre : (1 - Complex.I * z).re = 1 + z.im := by simp [Complex.mul_re]
    calc (1 : ℝ) ≤ 1 + z.im := by linarith
      _ = |(1 - Complex.I * z).re| := by rw [hre, abs_of_nonneg (by linarith)]
      _ ≤ ‖1 - Complex.I * z‖ := Complex.abs_re_le_norm _
  have hne : ∀ z : ℂ, 0 ≤ z.im → 1 - Complex.I * z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hge z hz; rw [h0, norm_zero] at h1; linarith
  refine tsupport_fourierMultiplierCLM_subset_Iic_zero hasTemperateGrowth_inv_one_sub_I_mul
    (Pext := Pext) ?_ ?_ (fun _ ↦ rfl) ⟨1, zero_le_one, 0, fun z hz ↦ ?_⟩ hf
  · intro z hz
    exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀
      (hne z hz)).continuousWithinAt
  · intro z hz
    exact ((differentiableAt_const 1 |>.sub (differentiableAt_id.const_mul Complex.I)).inv
      (hne z hz.le)).differentiableWithinAt
  · simp only [pow_zero, mul_one, Pext, norm_inv]
    exact inv_le_one_of_one_le₀ (hge z hz)

/-- **Positive rational multiplier witness (`Set.Ici 0`)**: the resolvent Fourier multiplier
`fourierMultiplierCLM ℂ (fun ξ ↦ (1 + Complex.I * (2 * π * ξ))⁻¹)` preserves `tsupport ⊆ Set.Ici 0`.
-/
theorem tsupport_fourierMultiplierCLM_inv_one_add_I_mul_subset_Ici_zero {f : 𝓢(ℝ, ℂ)}
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ici 0) :
    tsupport (fourierMultiplierCLM ℂ
        (fun ξ : ℝ ↦ (1 + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹) f : ℝ → ℂ) ⊆
      Set.Ici 0 := by
  let Pext : ℂ → ℂ := fun z ↦ (1 + Complex.I * z)⁻¹
  have hge : ∀ z : ℂ, z.im ≤ 0 → 1 ≤ ‖1 + Complex.I * z‖ := fun z hz ↦ by
    have hre : (1 + Complex.I * z).re = 1 - z.im := by simp [Complex.mul_re]; ring
    calc (1 : ℝ) ≤ 1 - z.im := by linarith
      _ = |(1 + Complex.I * z).re| := by rw [hre, abs_of_nonneg (by linarith)]
      _ ≤ ‖1 + Complex.I * z‖ := Complex.abs_re_le_norm _
  have hne : ∀ z : ℂ, z.im ≤ 0 → 1 + Complex.I * z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hge z hz; rw [h0, norm_zero] at h1; linarith
  refine tsupport_fourierMultiplierCLM_subset_Ici_zero hasTemperateGrowth_inv_one_add_I_mul
    (Pext := Pext) ?_ ?_ (fun _ ↦ rfl) ⟨1, zero_le_one, 0, fun z hz ↦ ?_⟩ hf
  · intro z hz
    exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀
      (hne z hz)).continuousWithinAt
  · intro z hz
    exact ((differentiableAt_const 1 |>.add (differentiableAt_id.const_mul Complex.I)).inv
      (hne z hz.le)).differentiableWithinAt
  · simp only [pow_zero, mul_one, Pext, norm_inv]
    exact inv_le_one_of_one_le₀ (hge z hz)

/-- **Nontrivial half-line Schwartz witness**: there exists a nonzero Schwartz function
`f : 𝓢(ℝ, ℂ)` supported in `(-∞, 0]` whose resolvent multiplier image
`fourierMultiplierCLM ℂ (fun ξ ↦ (1 - Complex.I * (2 * π * ξ))⁻¹) f` is also nonzero and supported
in `(-∞, 0]`. -/
theorem exists_nontrivial_tsupport_subset_Iic_zero :
    ∃ f : 𝓢(ℝ, ℂ), f ≠ 0 ∧ tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0 ∧
      let g := fourierMultiplierCLM ℂ
        (fun ξ : ℝ ↦ (1 - Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹) f
      g ≠ 0 ∧ tsupport (g : ℝ → ℂ) ⊆ Set.Iic 0 := by
  let φ0 : ℝ → ℂ := fun t ↦ PaleyWiener.posBump12 (-t)
  have hφ0_cpt : HasCompactSupport φ0 :=
    (PaleyWiener.isSupportedOnIcc_posBump12.hasCompactSupport).comp_homeomorph (Homeomorph.neg ℝ)
  have hφ0_smooth : ContDiff ℝ ∞ φ0 := PaleyWiener.contDiff_posBump12.comp contDiff_neg
  let f : 𝓢(ℝ, ℂ) := hφ0_cpt.toSchwartzMap hφ0_smooth
  have hf_supp : tsupport (f : ℝ → ℂ) ⊆ Set.Iic 0 := by
    refine (tsupport_subset_Iic_zero_iff_forall_pos f).2 fun x hx ↦ ?_
    change φ0 x = 0
    exact PaleyWiener.isSupportedOnIcc_posBump12 (-x) fun hmem ↦ by linarith [hmem.1]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval : f (-3 / 2) = 0 := by simp [h0]
    have hbump : f (-3 / 2) = 1 := by
      change PaleyWiener.posBump12 (-(-3 / 2 : ℝ)) = 1
      rw [show -(-3 / 2 : ℝ) = (3 / 2 : ℝ) by ring]
      exact PaleyWiener.posBump12_three_halves
    exact one_ne_zero (hbump.symm.trans hval)
  let P : ℝ → ℂ := fun ξ ↦ (1 - Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹
  have hP_temp : P.HasTemperateGrowth :=
    hasTemperateGrowth_comp_two_pi hasTemperateGrowth_inv_one_sub_I_mul
  let g : 𝓢(ℝ, ℂ) := fourierMultiplierCLM ℂ P f
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hfg : (𝓕 g : 𝓢(ℝ, ℂ)) = 0 := by
      ext ξ
      rw [hg0, SchwartzMap.fourier_coe]
      simp [Real.fourier_real_eq_integral_exp_smul]
    have hfg' : (𝓕 g : 𝓢(ℝ, ℂ)) = smulLeftCLM ℂ P (𝓕 f) := by
      dsimp only [g]; rw [fourierMultiplierCLM_apply]; exact FourierInvPair.fourier_fourierInv_eq _
    have hFf0 : (𝓕 f : 𝓢(ℝ, ℂ)) = 0 := by
      ext ξ
      have hξ : (𝓕 g : 𝓢(ℝ, ℂ)) ξ = 0 := by simp [hfg]
      rw [hfg', smulLeftCLM_apply hP_temp] at hξ
      change P ξ * (𝓕 f) ξ = 0 at hξ
      have hP_ne : P ξ ≠ 0 := inv_ne_zero fun h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre
      rw [_root_.zero_apply]
      exact (mul_eq_zero.mp hξ).resolve_left hP_ne
    have hf0 : f = 0 := by
      have h1 : f = 𝓕⁻ (𝓕 f : 𝓢(ℝ, ℂ)) := (FourierPair.fourierInv_fourier_eq f).symm
      rw [hFf0] at h1
      ext x
      rw [h1, SchwartzMap.fourierInv_coe]
      simp [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    exact hf_ne hf0
  exact ⟨f, hf_ne, hf_supp, hg_ne,
    tsupport_fourierMultiplierCLM_inv_one_sub_I_mul_subset_Iic_zero hf_supp⟩

end Witnesses

end SchwartzMap
