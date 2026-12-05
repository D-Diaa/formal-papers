module

public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Leray–Helmholtz Projector and 3D Oseen Tensor Kernel

This module develops the Fourier-analytic and kernel theory of the three-dimensional Leray–Helmholtz
projector and Oseen tensor kernel on `EuclideanSpace ℝ (Fin 3)`:

1. **Leray–Helmholtz symbol and `L²` projector** (`\label{def:uhc-mild-ns}`(i)): the matrix symbol
   `leraySymbol j k ξ = δ_{jk} - ξ_j ξ_k / ‖ξ‖²` (with uniform bound `‖leraySymbol j k ξ‖ ≤ 1`,
   symmetry, zero-homogeneity, transversality `∑ j, ξ_j P_{jk}(ξ) = 0`, and idempotence
   `P² = P`), and its `L²(ℝ³, ℂ)` Fourier-multiplier realization `P_{jk} = δ_{jk} I + R_j ∘ R_k`
   via `TauCeti.rieszTransform`.
2. **3D Oseen tensor kernel** (`\label{def:uhc-mild-ns}`(ii)): the Fourier symbol
   `oseenTensorSymbol j k l t ξ = 2πi ξ_l (δ_{jk} - ξ_j ξ_k / ‖ξ‖²) exp(-4π² t ‖ξ‖²)` and the
   real-space kernel
   `oseenTensorKernel j k l t x = δ_{jk} ∂_l W_t(x) + ∫_t^∞ ∂_l ∂_j ∂_k W_s(x) ds`,
   with exact parabolic homogeneity `K_{jkl}(c x, c² t) = c^{-4} K_{jkl}(x, t)`, pointwise decay
   `|K_{jkl}(x, t)| ≤ C (‖x‖ + √t)^{-4}`, spatial integrability and `L¹` scaling, globally
   Borel-measurable representation `oseenKernelPos`, exact Fourier transform
   `𝓕 K_{jkl}(·, t)(ξ) = oseenTensorSymbol j k l t ξ`, and zero integral.

## Main declarations

* `MeasureTheory.leraySymbol`, `MeasureTheory.leraySymbol_apply`,
  `MeasureTheory.leraySymbol_eq_add_rieszSymbol`, `MeasureTheory.norm_leraySymbol_le`,
  `MeasureTheory.sum_mul_leraySymbol`, `MeasureTheory.sum_leraySymbol_mul`,
  `MeasureTheory.leraySymbolLp`, `MeasureTheory.lerayProjectorEntry`,
  `MeasureTheory.lerayProjectorEntry_eq_riesz`.
* `MeasureTheory.oseenTensorSymbol`, `MeasureTheory.norm_oseenTensorSymbol_le`,
  `MeasureTheory.integrable_oseenTensorSymbol`, `MeasureTheory.oseenTensorKernel`,
  `MeasureTheory.oseenKernelPos`, `MeasureTheory.stronglyMeasurable_oseenKernelPos`,
  `MeasureTheory.oseenKernelPos_eq_of_pos`, `MeasureTheory.oseenTensorKernel_parabolicScale`,
  `MeasureTheory.exists_abs_oseenTensorKernel_le`,
  `MeasureTheory.integrable_oseenTensorKernel`,
  `MeasureTheory.integral_abs_oseenTensorKernel`,
  `MeasureTheory.aestronglyMeasurable_oseenTensorKernel`,
  `MeasureTheory.fourier_oseenTensorKernel`,
  `MeasureTheory.integral_oseenTensorKernel_eq_zero`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace

namespace MeasureTheory

section LerayAndOseen

private lemma norm_single_fin3 (j : Fin 3) :
    ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp

private lemma finrank_fin3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp

/-- The `(j, k)`-entry of the 3D Leray–Helmholtz Fourier multiplier symbol
`δ_{jk} - ξ_j ξ_k / ‖ξ‖²` (evaluated at `0` as `δ_{jk}`). -/
def leraySymbol (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (if j = k then 1 else 0) - TauCeti.hessianSymbol (EuclideanSpace.single j 1)
    (EuclideanSpace.single k 1) ξ

theorem leraySymbol_def (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    leraySymbol j k ξ =
      (if j = k then 1 else 0) - TauCeti.hessianSymbol (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) ξ := rfl

/-- Explicit coordinate formula `δ_{jk} - ξ_j ξ_k / ‖ξ‖²` for `leraySymbol`. -/
theorem leraySymbol_apply (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    leraySymbol j k ξ = (if j = k then 1 else 0) - ((ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  simp [leraySymbol_def, TauCeti.hessianSymbol_apply, EuclideanSpace.inner_single_right]

/-- Relation with Riesz symbols: `leraySymbol j k ξ = δ_{jk} + R_j(ξ) R_k(ξ)`. -/
theorem leraySymbol_eq_add_rieszSymbol (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    leraySymbol j k ξ = (if j = k then 1 else 0) +
      TauCeti.rieszSymbol (EuclideanSpace.single j 1) ξ *
        TauCeti.rieszSymbol (EuclideanSpace.single k 1) ξ := by
  rw [leraySymbol_def, TauCeti.rieszSymbol_mul_rieszSymbol, sub_eq_add_neg]

theorem leraySymbol_symm (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    leraySymbol j k ξ = leraySymbol k j ξ := by
  simp only [leraySymbol_apply, eq_comm, mul_comm (ξ j)]

/-- Homogeneity of degree `0` of `leraySymbol`. -/
@[simp] theorem leraySymbol_smul {c : ℝ} (hc : 0 < c) (j k : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) : leraySymbol j k (c • ξ) = leraySymbol j k ξ := by
  rw [leraySymbol_eq_add_rieszSymbol, leraySymbol_eq_add_rieszSymbol,
    TauCeti.rieszSymbol_smul_right hc, TauCeti.rieszSymbol_smul_right hc]

/-- Sharp uniform bound `‖leraySymbol j k ξ‖ ≤ 1`. -/
theorem norm_leraySymbol_le (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖leraySymbol j k ξ‖ ≤ 1 := by
  rw [leraySymbol_apply]
  by_cases hξ : ξ = 0
  · subst hξ; split_ifs <;> simp
  have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hcj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
  have hck : |ξ k| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ k
  split_ifs with hjk
  · subst hjk
    have hq0 : 0 ≤ ξ j * ξ j / ‖ξ‖ ^ 2 := div_nonneg (mul_self_nonneg _) hnorm_pos.le
    have hq1 : ξ j * ξ j / ‖ξ‖ ^ 2 ≤ 1 := (div_le_one hnorm_pos).mpr <| by
      rw [← sq, ← sq_abs (ξ j)]; nlinarith [abs_nonneg (ξ j), norm_nonneg ξ]
    rw [show (1 : ℂ) - ((ξ j * ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ) = ((1 - ξ j * ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ)
      by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hnorm_pos]
    exact (div_le_one hnorm_pos).mpr (by
      have := mul_le_mul hcj hck (abs_nonneg _) (norm_nonneg ξ); rwa [← sq] at this)

/-- **Transversality** of `leraySymbol`: `∑ j, ξ_j * leraySymbol j k ξ = 0`. -/
theorem sum_mul_leraySymbol (k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 3, (ξ j : ℂ) * leraySymbol j k ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hnorm : (‖ξ‖ : ℝ) ^ 2 = ∑ j : Fin 3, ξ j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp only [leraySymbol_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_zero]
  have hsum : ∑ j : Fin 3, (ξ j : ℂ) * ((ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) =
      (((∑ j : Fin 3, ξ j ^ 2) * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← hnorm, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))]

/-- **Idempotence** of the Leray symbol matrix:
`∑ m, leraySymbol j m ξ * leraySymbol m k ξ = leraySymbol j k ξ`. -/
theorem sum_leraySymbol_mul (j k : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∑ m : Fin 3, leraySymbol j m ξ * leraySymbol m k ξ = leraySymbol j k ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [leraySymbol_apply]
  have hnorm : (‖ξ‖ : ℝ) ^ 2 = ∑ m : Fin 3, ξ m ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hsq : ∑ m : Fin 3, ((ξ j * ξ m / ‖ξ‖ ^ 2 : ℝ) : ℂ) * ((ξ m * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) =
      ((ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hreal : ∑ m : Fin 3, (ξ j * ξ m / ‖ξ‖ ^ 2) * (ξ m * ξ k / ‖ξ‖ ^ 2) =
        ξ j * ξ k / ‖ξ‖ ^ 2 := by
      simp_rw [show ∀ m : Fin 3, (ξ j * ξ m / ‖ξ‖ ^ 2) * (ξ m * ξ k / ‖ξ‖ ^ 2) =
          (ξ j * ξ k / (‖ξ‖ ^ 2) ^ 2) * ξ m ^ 2 from fun _ ↦ by ring, ← Finset.mul_sum, ← hnorm]
      field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, hreal]
  simp only [leraySymbol_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hsq]; ring

/-- The `(j, k)`-entry of the Leray symbol as an element of `L^∞(ℝ³, ℂ)`. -/
def leraySymbolLp (j k : Fin 3) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (memLp_top_of_bound (by
      have hm : Measurable (leraySymbol j k) := by
        unfold leraySymbol; exact measurable_const.sub (TauCeti.measurable_hessianSymbol _ _)
      exact hm.aestronglyMeasurable)
    1 (.of_forall (norm_leraySymbol_le j k))).toLp _

theorem coeFn_leraySymbolLp (j k : Fin 3) : leraySymbolLp j k =ᵐ[volume] leraySymbol j k :=
  MemLp.coeFn_toLp _

/-- The `(j, k)`-entry `P_{jk} = δ_{jk} + R_j R_k` of the Leray–Helmholtz projector on
`L²(ℝ³, ℂ)`. -/
def lerayProjectorEntry (j k : Fin 3) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  Lp.fourierMultiplierCLM ℂ (leraySymbolLp j k)

theorem lerayProjectorEntry_def (j k : Fin 3) :
    lerayProjectorEntry j k = Lp.fourierMultiplierCLM ℂ (leraySymbolLp j k) := rfl

/-- **Riesz-transform realization of the Leray–Helmholtz projector** (`\label{def:uhc-mild-ns}`(i)):
`P_{jk} = δ_{jk} I + R_j ∘ R_k` on `L²(ℝ³, ℂ)`. -/
theorem lerayProjectorEntry_eq_riesz (j k : Fin 3) :
    lerayProjectorEntry j k =
      (if j = k then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ _ +
        TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) ∘L
          TauCeti.rieszTransform ℂ (EuclideanSpace.single k 1) := by
  rw [lerayProjectorEntry_def, TauCeti.rieszTransform_compL_rieszTransform]
  set c : ℂ := if j = k then 1 else 0
  set cLp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (memLp_top_of_bound (aestronglyMeasurable_const (b := c)) ‖c‖
      (.of_forall fun _ ↦ le_rfl)).toLp _
  have hcLp : cLp =ᵐ[volume] fun _ ↦ c := MemLp.coeFn_toLp _
  have hsym : leraySymbolLp j k = cLp - TauCeti.hessianSymbolLp
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k 1) := by
    apply Lp.ext
    filter_upwards [coeFn_leraySymbolLp j k, Lp.coeFn_sub cLp _, hcLp,
      TauCeti.coeFn_hessianSymbolLp (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single k 1)] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4, leraySymbol_def]
  rw [hsym, sub_eq_add_neg, Lp.fourierMultiplierCLM_add,
    ← neg_one_smul ℂ (TauCeti.hessianSymbolLp _ _), Lp.fourierMultiplierCLM_smul, neg_one_smul,
    Lp.fourierMultiplierCLM_of_ae_eq_const hcLp]

/-- The Fourier symbol of the 3D Oseen tensor kernel:
`2πi ξ_l (δ_{jk} - ξ_j ξ_k / ‖ξ‖²) exp(-4π² t ‖ξ‖²)`. -/
def oseenTensorSymbol (j k l : Fin 3) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (2 * Real.pi * Complex.I * (ξ l : ℂ)) * leraySymbol j k ξ *
    (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ)

theorem oseenTensorSymbol_def (j k l : Fin 3) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenTensorSymbol j k l t ξ =
      (2 * Real.pi * Complex.I * (ξ l : ℂ)) * leraySymbol j k ξ *
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := rfl

/-- Pointwise norm bound on the Oseen tensor Fourier symbol:
`‖oseenTensorSymbol j k l t ξ‖ ≤ 2 π ‖ξ‖ exp(-4 π² t ‖ξ‖²)`. -/
theorem norm_oseenTensorSymbol_le (j k l : Fin 3) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenTensorSymbol j k l t ξ‖ ≤
      2 * Real.pi * ‖ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
  rw [oseenTensorSymbol_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖(2 * Real.pi * Complex.I * (ξ l : ℂ))‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p := 2) ξ l) (by positivity)
  calc ‖(2 * Real.pi * Complex.I * (ξ l : ℂ))‖ * ‖leraySymbol j k ξ‖ *
        Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))
    _ ≤ (2 * Real.pi * ‖ξ‖) * 1 * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
        gcongr; exact norm_leraySymbol_le j k ξ
    _ = 2 * Real.pi * ‖ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by ring

/-- Integrability of the Oseen tensor Fourier symbol for every `t > 0`. -/
theorem integrable_oseenTensorSymbol (j k l : Fin 3) {t : ℝ} (ht : 0 < t) :
    Integrable (oseenTensorSymbol j k l t) (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hm : AEStronglyMeasurable (oseenTensorSymbol j k l t) volume := by
    unfold oseenTensorSymbol leraySymbol
    exact (((measurable_const.mul (Complex.measurable_ofReal.comp
      (EuclideanSpace.proj l).continuous.measurable)).mul (measurable_const.sub
      (TauCeti.measurable_hessianSymbol _ _))).mul (Complex.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((measurable_const.mul
      (continuous_norm.measurable.pow_const 2)).neg)))).aestronglyMeasurable
  set s : ℝ := (8 * Real.pi ^ 2 * t)⁻¹
  have hK : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-(2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) volume := by
    refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin 3))
      (by positivity : 0 < s)).const_mul
      ((4 * Real.pi * s) ^ ((finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2))).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [TauCeti.heatKernel_apply, ← mul_assoc, neg_div,
      Real.rpow_neg (by positivity), mul_inv_cancel₀ (by positivity), one_mul]
    congr 1; simp only [s]; field_simp; ring
  refine (hK.const_mul (2 * Real.pi / Real.sqrt (2 * Real.pi ^ 2 * t))).mono' hm
    (ae_of_all _ fun ξ ↦ ?_)
  set a : ℝ := Real.sqrt (2 * Real.pi ^ 2 * t)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hexp : ‖ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) ≤
      a⁻¹ * Real.exp (-(2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
    have hle : a * ‖ξ‖ ≤ Real.exp (a ^ 2 * ‖ξ‖ ^ 2) := by
      have h1 : a * ‖ξ‖ ≤ 1 + (a * ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      have h2 : 1 + (a * ‖ξ‖) ^ 2 ≤ Real.exp ((a * ‖ξ‖) ^ 2) := by
        linarith [Real.add_one_le_exp ((a * ‖ξ‖) ^ 2)]
      rw [mul_pow] at h2; linarith
    rw [show Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) =
        Real.exp (-(a ^ 2 * ‖ξ‖ ^ 2)) * Real.exp (-(2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) from by
          rw [← Real.exp_add]; congr 1; rw [Real.sq_sqrt (by positivity)]; ring,
      ← mul_assoc, Real.exp_neg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm a⁻¹]
    exact (le_mul_inv_iff₀ ha).mpr (by linarith)
  calc ‖oseenTensorSymbol j k l t ξ‖
    _ ≤ 2 * Real.pi * (‖ξ‖ * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) := by
        simpa [mul_assoc] using norm_oseenTensorSymbol_le j k l t ξ
    _ ≤ 2 * Real.pi * (a⁻¹ * Real.exp (-(2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * Real.pi / a * Real.exp (-(2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by ring

/-- The **3D Oseen tensor kernel** in real space (`\label{def:uhc-mild-ns}`(ii)):
`K_{jkl}(x, t) = δ_{jk} ∂_l W_t(x) + ∫_t^∞ ∂_l ∂_j ∂_k W_s(x) ds`. -/
def oseenTensorKernel (j k l : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1) else 0) +
    ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x
      ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]

theorem oseenTensorKernel_def (j k l : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    oseenTensorKernel j k l t x =
      (if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1) else 0) +
        ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x
          ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1] := rfl

private lemma parabolic_inv_sqrt_smul {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (c ^ 2 * t) ^ (-1 / 2 : ℝ) • (c • x) = t ^ (-1 / 2 : ℝ) • x := by
  rw [smul_smul, Real.mul_rpow (sq_nonneg c) ht.le, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
    show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_comm c⁻¹,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private lemma iteratedFDeriv_heatKernel_parabolicScale {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (v : Fin m → EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ m (TauCeti.heatKernel (c ^ 2 * t)) (c • x) v =
      c ^ (-(3 + (m : ℝ))) * iteratedFDeriv ℝ m (TauCeti.heatKernel t) x v := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have h1 := congrArg (fun L ↦ L v)
    (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := EuclideanSpace ℝ (Fin 3))
      (mul_pos hc2 ht).le m (c • x))
  have h2 := congrArg (fun L ↦ L v)
    (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := EuclideanSpace ℝ (Fin 3)) ht.le m x)
  simp only [smul_apply, smul_eq_mul, finrank_fin3] at h1 h2
  rw [parabolic_inv_sqrt_smul hc ht x] at h1
  rw [h1, h2, Real.mul_rpow hc2.le ht.le, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
    ← mul_assoc]
  congr 2; congr 1; push_cast; ring

/-- **Exact parabolic homogeneity of the 3D Oseen tensor kernel** (`\label{def:uhc-mild-ns}`(ii)):
`K_{jkl}(c x, c² t) = c^{-4} K_{jkl}(x, t)` for all `c > 0`, `t > 0`, and `x ∈ ℝ³`. -/
theorem oseenTensorKernel_parabolicScale (j k l : Fin 3) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    oseenTensorKernel j k l (c ^ 2 * t) (c • x) = c ^ (-4 : ℝ) * oseenTensorKernel j k l t x := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  rw [oseenTensorKernel_def, oseenTensorKernel_def, mul_add]; congr 1
  · split_ifs
    · simpa [iteratedFDeriv_one_apply, show -(3 + (1 : ℝ)) = -4 by norm_num] using
        iteratedFDeriv_heatKernel_parabolicScale hc ht 1 x ![EuclideanSpace.single l 1]
    · simp
  · have hsmulSet : c ^ 2 • Ioi t = Ioi (c ^ 2 * t) := by
      ext σ; simp only [mem_smul_set, mem_Ioi, smul_eq_mul]
      exact ⟨fun ⟨s, hs, hseq⟩ ↦ hseq ▸ mul_lt_mul_of_pos_left hs hc2, fun hσ ↦
        ⟨(c ^ 2)⁻¹ * σ, by rwa [lt_inv_mul_iff₀ hc2], mul_inv_cancel_left₀ hc2.ne' σ⟩⟩
    have hchg := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℝ))
      (fun σ ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel σ) (c • x) v) (Ioi t) hc2
    simp only [Module.finrank_self, pow_one, smul_eq_mul, hsmulSet] at hchg
    rw [show ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel (c ^ 2 * s)) (c • x) v =
        c ^ (-6 : ℝ) * ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v from by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          simpa [show -(3 + (3 : ℝ)) = -6 by norm_num] using
            iteratedFDeriv_heatKernel_parabolicScale hc (ht.trans hs) 3 x v] at hchg
    have hmul : c ^ 2 * (c ^ (-6 : ℝ) *
          ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v) =
        ∫ s in Ioi (c ^ 2 * t), iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) (c • x) v := by
      calc c ^ 2 * (c ^ (-6 : ℝ) * _) = c ^ 2 * ((c ^ 2)⁻¹ * _) := congrArg (c ^ 2 * ·) hchg
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc2.ne', one_mul]
    rw [← hmul, ← mul_assoc]; congr 1
    rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]; norm_num

/-- Globally Borel-measurable representation of `oseenTensorKernel j k l p.1 p.2` on
`ℝ × ℝ³` via `heatKernel 1` rescaling (agreeing with `oseenTensorKernel` whenever `p.1 > 0`). -/
def oseenKernelPos (j k l : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (if j = k then p.1 ^ (-(((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
    iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1) (p.1 ^ (-1 / 2 : ℝ) • p.2)
      ![EuclideanSpace.single l 1] else 0) +
    ∫ s in Ioi (0 : ℝ), {q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ | q.1.1 < q.2}.indicator
      (fun q ↦ q.2 ^ (-(((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
        iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (q.2 ^ (-1 / 2 : ℝ) • q.1.2)
          ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]) (p, s)

/-- `oseenKernelPos j k l` is strongly Borel measurable on all of `ℝ × ℝ³`. -/
theorem stronglyMeasurable_oseenKernelPos (j k l : Fin 3) :
    StronglyMeasurable (oseenKernelPos j k l) := by
  have hmeas_iter (m : ℕ) (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        p.1 ^ (-(((3 : ℕ) : ℝ) + (m : ℝ)) / 2) *
          iteratedFDeriv ℝ m (TauCeti.heatKernel 1) (p.1 ^ (-1 / 2 : ℝ) • p.2) w) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        iteratedFDeriv ℝ m (TauCeti.heatKernel 1) x w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℝ
        w).continuous.comp ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 3))
        (k := m) 1).continuous_iteratedFDeriv le_rfl)
    exact (measurable_fst.pow_const _).mul
      (hcont.measurable.comp ((measurable_fst.pow_const (-1 / 2 : ℝ)).smul measurable_snd))
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  have hm1 : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      if j = k then p.1 ^ (-(((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
        iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1) (p.1 ^ (-1 / 2 : ℝ) • p.2)
          ![EuclideanSpace.single l 1] else 0) := by
    split_ifs
    · exact (hmeas_iter 1 ![EuclideanSpace.single l 1]).stronglyMeasurable
    · exact stronglyMeasurable_const
  have hS : MeasurableSet {q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ | q.1.1 < q.2} :=
    (isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd).measurableSet
  have hG : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
      {q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ | q.1.1 < q.2}.indicator
        (fun q ↦ q.2 ^ (-(((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
          iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (q.2 ^ (-1 / 2 : ℝ) • q.1.2) v) q) :=
    (((hmeas_iter 3 v).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS).stronglyMeasurable
  exact hm1.add (hG.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))))

/-- Pointwise agreement `oseenKernelPos j k l (t, x) = oseenTensorKernel j k l t x` for `t > 0`. -/
theorem oseenKernelPos_eq_of_pos (j k l : Fin 3) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    oseenKernelPos j k l (t, x) = oseenTensorKernel j k l t x := by
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  rw [oseenKernelPos, oseenTensorKernel_def]; congr 1
  · split_ifs
    · have h := congrArg (fun L ↦ L ![EuclideanSpace.single l 1])
        (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := EuclideanSpace ℝ (Fin 3)) ht.le 1 x)
      simpa [finrank_fin3, iteratedFDeriv_one_apply] using h.symm
    · rfl
  · have heq : ∀ s ∈ Ioi (0 : ℝ),
        {q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ | q.1.1 < q.2}.indicator
          (fun q ↦ q.2 ^ (-(((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
            iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (q.2 ^ (-1 / 2 : ℝ) • q.1.2) v) ((t, x), s) =
        (Ioi t).indicator (fun s ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v) s := by
      intro s hs
      by_cases hts : t < s
      · rw [indicator_of_mem (show t < s from hts), indicator_of_mem (show s ∈ Ioi t from hts)]
        have h := congrArg (fun L ↦ L v)
          (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := EuclideanSpace ℝ (Fin 3))
            (mem_Ioi.mp hs).le 3 x)
        simpa [finrank_fin3] using h.symm
      · simp [hts]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi ht.le)]

/-- **Joint measurability of the 3D Oseen tensor kernel** on `(0, ∞) × ℝ³`. -/
theorem aestronglyMeasurable_oseenTensorKernel (j k l : Fin 3) :
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        oseenTensorKernel j k l p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine (stronglyMeasurable_oseenKernelPos j k l).aestronglyMeasurable.congr ?_
  rw [show ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =
    volume.restrict (Ioi (0 : ℝ) ×ˢ Set.univ) from by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
  exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun p hp ↦
    oseenKernelPos_eq_of_pos j k l hp.1 p.2

/-- **Pointwise decay of the 3D Oseen tensor kernel** (`\label{def:uhc-mild-ns}`(ii)):
there exists `C > 0` such that `|K_{jkl}(x, t)| ≤ C (‖x‖ + √t)^{-4}` for all `j, k, l`,
`t > 0`, and `x ∈ ℝ³`. -/
theorem exists_abs_oseenTensorKernel_le :
    ∃ C > 0, ∀ (j k l : Fin 3) {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 3),
      |oseenTensorKernel j k l t x| ≤ C * (‖x‖ + Real.sqrt t) ^ (-4 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := EuclideanSpace ℝ (Fin 3)) 1
  obtain ⟨C₃, hC₃⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := EuclideanSpace ℝ (Fin 3)) 3
  set M₁ : ℝ := max C₁ 1; set M₃ : ℝ := max C₃ 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₃ : 0 < M₃ := by positivity
  set K : ℝ := max (M₁ + M₃ / 2) (128 * M₁ + 64 * M₃)
  refine ⟨16 * K, by positivity, fun j k l {t} ht x ↦ ?_⟩
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  have hv1 : ∏ i : Fin 3, ‖v i‖ = 1 := by simp [v, Fin.prod_univ_three]
  have h3bound (s : ℝ) (hs : 0 < s) :
      |iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v| ≤
        M₃ * s ^ (-3 : ℝ) * Real.exp (-‖x‖ ^ 2 / (8 * s)) := by
    have hnorm := (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v
    rw [hv1, mul_one, Real.norm_eq_abs] at hnorm
    have hb := hC₃ s hs x
    rw [finrank_fin3, show -(((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2 = (-3 : ℝ) by norm_num] at hb
    refine hnorm.trans (hb.trans ?_); gcongr; exact le_max_left C₃ 1
  have h1bound : |fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)| ≤
      M₁ * t ^ (-2 : ℝ) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
    have hnorm := (fderiv ℝ (TauCeti.heatKernel t) x).le_opNorm (EuclideanSpace.single l 1)
    rw [norm_single_fin3, mul_one, Real.norm_eq_abs] at hnorm
    have hb := hC₁ t ht x
    rw [finrank_fin3, norm_iteratedFDeriv_one,
      show -(((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2 = (-2 : ℝ) by norm_num] at hb
    refine hnorm.trans (hb.trans ?_); gcongr; exact le_max_left C₁ 1
  rcases le_total ‖x‖ (Real.sqrt t) with hx | hx
  · have htime : |oseenTensorKernel j k l t x| ≤ (M₁ + M₃ / 2) * t ^ (-2 : ℝ) := by
      rw [oseenTensorKernel_def]; refine (abs_add_le _ _).trans ?_
      have hterm1 : |if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)
          else 0| ≤ M₁ * t ^ (-2 : ℝ) := by
        split_ifs
        · exact h1bound.trans (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
              (by positivity))))
        · rw [abs_zero]; positivity
      have hint_t : ∫ s in Ioi t, M₃ * s ^ (-3 : ℝ) = (M₃ / 2) * t ^ (-2 : ℝ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -3) (by norm_num) ht,
          show (-3 : ℝ) + 1 = -2 by norm_num]; ring
      have hterm2 : |∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v| ≤
          (M₃ / 2) * t ^ (-2 : ℝ) := by
        rw [← hint_t, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) ht).const_mul M₃)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
        have hspos : 0 < s := ht.trans hs; rw [Real.norm_eq_abs]
        exact (h3bound s hspos).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
            (by positivity))))
      linarith
    have h2sq : (2 * Real.sqrt t) ^ (-4 : ℝ) = (16 : ℝ)⁻¹ * t ^ (-2 : ℝ) := by
      rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * (-4) = -2 by norm_num,
        Real.rpow_neg zero_le_two]; norm_num
    calc |oseenTensorKernel j k l t x|
      _ ≤ K * t ^ (-2 : ℝ) := htime.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity))
      _ = 16 * K * (2 * Real.sqrt t) ^ (-4 : ℝ) := by rw [h2sq]; ring
      _ ≤ 16 * K * (‖x‖ + Real.sqrt t) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
            (by positivity)
  · have hxpos : 0 < ‖x‖ := (Real.sqrt_pos.mpr ht).trans_le hx
    have h2x : (2 * ‖x‖) ^ (-4 : ℝ) = (16 : ℝ)⁻¹ * ‖x‖ ^ (-4 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hxpos.le, Real.rpow_neg zero_le_two]; norm_num
    have hspace : |oseenTensorKernel j k l t x| ≤ (128 * M₁ + 64 * M₃) * ‖x‖ ^ (-4 : ℝ) := by
      rw [oseenTensorKernel_def]; refine (abs_add_le _ _).trans ?_
      have hterm1 : |if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)
          else 0| ≤ 128 * M₁ * ‖x‖ ^ (-4 : ℝ) := by
        split_ifs
        · refine h1bound.trans ?_
          set u : ℝ := ‖x‖ ^ 2 / (8 * t); have hu : 0 < u := by positivity
          have hexp_le : Real.exp (-u) ≤ 2 * u ^ (-2 : ℝ) := by
            have hpoly : u ^ 2 / 2 ≤ Real.exp u := by
              have h := Real.sum_le_exp_of_nonneg hu.le 3
              simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
            rw [Real.exp_neg, Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, inv_le_iff_one_le_mul₀' (Real.exp_pos u)]
            have hdiv : 1 ≤ Real.exp u / (u ^ 2 / 2) := (one_le_div (by positivity)).mpr hpoly
            have heq : Real.exp u / (u ^ 2 / 2) = Real.exp u * (2 * (u ^ 2)⁻¹) := by
              field_simp [hu.ne']
            linarith
          rw [show -‖x‖ ^ 2 / (8 * t) = -u by simp only [u, neg_div]]
          refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
          have hu2 : u ^ (-2 : ℝ) = 64 * t ^ (2 : ℝ) * ‖x‖ ^ (-4 : ℝ) := by
            simp only [u]
            rw [Real.div_rpow (sq_nonneg ‖x‖) (by positivity),
              Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8) ht.le,
              ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le,
              show ((2 : ℕ) : ℝ) * (-2 : ℝ) = -4 by norm_num,
              show (8 : ℝ) ^ (-2 : ℝ) = (64 : ℝ)⁻¹ by rw [Real.rpow_neg (by positivity)]; norm_num,
              Real.rpow_neg ht.le]
            field_simp [(Real.rpow_pos_of_pos ht (2 : ℝ)).ne']
          rw [hu2]
          have htinv : t ^ (-2 : ℝ) * t ^ (2 : ℝ) = 1 := by
            rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
          linear_combination (128 * M₁ * ‖x‖ ^ (-4 : ℝ)) * htinv
        · rw [abs_zero]; positivity
      have hr : 0 < ‖x‖ ^ 2 / 8 := by positivity
      have hdom0 : IntegrableOn (fun s : ℝ ↦ s ^ (-3 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 8 / s)))
          (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 2) two_pos hr).congr_fun
          (fun _ _ ↦ by norm_num) measurableSet_Ioi
      have hint_x : ∫ s in Ioi t, M₃ * (s ^ (-3 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 8 / s))) ≤
          64 * M₃ * ‖x‖ ^ (-4 : ℝ) := by
        rw [integral_const_mul]
        have hle0 := setIntegral_mono_set hdom0
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (Real.exp_pos _).le)
          (Ioi_subset_Ioi ht.le).eventuallySubset
        have heval : ∫ s in Ioi (0 : ℝ), s ^ (-3 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 8 / s)) =
            64 * ‖x‖ ^ (-4 : ℝ) := by
          have h := TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := 2) two_pos hr
          rw [show -((2 : ℝ) + 1) = -3 by norm_num, show Real.Gamma 2 = 1 by simp, mul_one] at h
          rw [h, show (1 / (‖x‖ ^ 2 / 8)) = 8 * (‖x‖ ^ 2)⁻¹ by field_simp,
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (sq_nonneg _),
            ← Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
          norm_num
        rw [heval] at hle0; nlinarith [hM₃]
      have hterm2 : |∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v| ≤
          64 * M₃ * ‖x‖ ^ (-4 : ℝ) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le ((hdom0.mono_set (Ioi_subset_Ioi ht.le)).const_mul M₃)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)).trans hint_x
        rw [Real.norm_eq_abs, ← mul_assoc, show -(‖x‖ ^ 2 / 8 / s) = -‖x‖ ^ 2 / (8 * s) by ring]
        exact h3bound s (ht.trans hs)
      linarith
    calc |oseenTensorKernel j k l t x|
      _ ≤ K * ‖x‖ ^ (-4 : ℝ) := hspace.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (by positivity))
      _ = 16 * K * (2 * ‖x‖) ^ (-4 : ℝ) := by rw [h2x]; ring
      _ ≤ 16 * K * (‖x‖ + Real.sqrt t) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
            (by positivity)

/-- Spatial integrability of the 3D Oseen tensor kernel `x ↦ K_{jkl}(x, t)` for every `t > 0`. -/
theorem integrable_oseenTensorKernel (j k l : Fin 3) {t : ℝ} (ht : 0 < t) :
    Integrable (oseenTensorKernel j k l t) (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨C, hC, hK⟩ := exists_abs_oseenTensorKernel_le
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      C * ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume :=
    (TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (Real.sqrt_pos.mpr ht).ne' (r := 4) (by simp; norm_num)).const_mul C
  have hm : AEStronglyMeasurable (oseenTensorKernel j k l t) volume :=
    (((stronglyMeasurable_oseenKernelPos j k l).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr
      (.of_forall fun x ↦ oseenKernelPos_eq_of_pos j k l ht x)
  refine hdom.mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; refine (hK j k l ht x).trans ?_
  have h3 : ((‖x‖ + Real.sqrt t) ^ 2) ^ (-2 : ℝ) ≤ ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [norm_nonneg x, (Real.sqrt_pos.mpr ht).le]) (by norm_num)
  rw [← Real.rpow_natCast (‖x‖ + Real.sqrt t) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (-2 : ℝ) = -4 by norm_num, show (-2 : ℝ) = -(4 : ℝ) / 2 by norm_num] at h3
  exact mul_le_mul_of_nonneg_left h3 hC.le

/-- Exact `L¹` scaling of the 3D Oseen tensor kernel:
`∫ |K_{jkl}(x, t)| dx = (√t)⁻¹ ∫ |K_{jkl}(y, 1)| dy` for `t > 0`. -/
theorem integral_abs_oseenTensorKernel (j k l : Fin 3) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin 3), |oseenTensorKernel j k l t x| =
      (Real.sqrt t)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 3), |oseenTensorKernel j k l 1 y| := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ |oseenTensorKernel j k l t x|) =
      fun x ↦ (Real.sqrt t) ^ (-4 : ℝ) * |oseenTensorKernel j k l 1 ((Real.sqrt t)⁻¹ • x)| from by
        ext x
        have h := oseenTensorKernel_parabolicScale j k l hst one_pos ((Real.sqrt t)⁻¹ • x)
        rw [Real.sq_sqrt ht.le, mul_one, smul_inv_smul₀ hst.ne'] at h
        rw [h, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hst _)],
    integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (fun y ↦ |oseenTensorKernel j k l 1 y|) hst.le,
    finrank_fin3, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast (Real.sqrt t) 3, ← Real.rpow_add hst,
    show (-4 : ℝ) + ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- **Exact Fourier transform of the 3D Oseen tensor kernel** (`\label{def:uhc-mild-ns}`(ii)):
`𝓕 K_{jkl}(·, t)(ξ) = 2πi ξ_l (δ_{jk} - ξ_j ξ_k / ‖ξ‖²) exp(-4π² t ‖ξ‖²)` for every `t > 0`
and `ξ : EuclideanSpace ℝ (Fin 3)`. -/
theorem fourier_oseenTensorKernel (j k l : Fin 3) {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (oseenTensorKernel j k l t x : ℂ)) ξ =
      oseenTensorSymbol j k l t ξ := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e l, e j, e k]
  have hv1 : ∏ i : Fin 3, ‖v i‖ = 1 := by simp [v, e, Fin.prod_univ_three]
  have hK_cd (s : ℝ) (m : ℕ) :
      ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 3) ↦ (TauCeti.heatKernel s x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (TauCeti.contDiff_heatKernel s)
  have hK_iter (s : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
      iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin 3) ↦ (TauCeti.heatKernel s y : ℂ)) x =
        Complex.ofRealCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ m (TauCeti.heatKernel s) x) :=
    Complex.ofRealCLM.iteratedFDeriv_comp_left
      ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 3)) (k := ⊤) s).contDiffAt)
      (by simp)
  have hK_int (s : ℝ) (hs : 0 < s) (m : ℕ) :
      Integrable (iteratedFDeriv ℝ m (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (TauCeti.heatKernel s x : ℂ))) volume := by
    refine (TauCeti.integrable_iteratedFDeriv_heatKernel hs m).norm.mono'
      ((hK_cd s m).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [hK_iter s m x]
    exact (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans (by
      rw [Complex.ofRealCLM_norm, one_mul])
  have hfourier_iter (s : ℝ) (hs : 0 < s) (m : ℕ) (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
      𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (iteratedFDeriv ℝ m (TauCeti.heatKernel s) x w : ℂ)) ξ =
        ((2 * Real.pi * Complex.I) ^ m * ∏ i : Fin m, (⟪ξ, w i⟫_ℝ : ℂ)) *
          (Real.exp (-(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) : ℂ) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (iteratedFDeriv ℝ m (TauCeti.heatKernel s) x w : ℂ)) =
        fun x ↦ iteratedFDeriv ℝ m (fun y ↦ (TauCeti.heatKernel s y : ℂ)) x w from by
          ext x; rw [hK_iter s m x]; rfl,
      ← Real.fourier_continuousMultilinearMap_apply (hK_int s hs m),
      Real.fourier_iteratedFDeriv (N := (m : ℕ∞)) (hK_cd s m) (fun n _ ↦ hK_int s hs n) le_rfl]
    simp only [VectorFourier.fourierPowSMulRight_apply, neg_apply, smul_eq_mul, Complex.real_smul,
      TauCeti.fourier_heatKernel hs ξ, Complex.ofReal_prod, Complex.ofReal_neg]
    rw [← mul_assoc]
    refine congrArg (· * (Real.exp (-(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) : ℂ)) ?_
    calc (-(2 * (Real.pi : ℂ) * Complex.I)) ^ m * ∏ i : Fin m, (-(⟪ξ, w i⟫_ℝ : ℂ))
      _ = (-(2 * (Real.pi : ℂ) * Complex.I)) ^ m *
            ((-1 : ℂ) ^ m * ∏ i : Fin m, (⟪ξ, w i⟫_ℝ : ℂ)) := by
          simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      _ = (-(2 * (Real.pi : ℂ) * Complex.I) * (-1 : ℂ)) ^ m * ∏ i : Fin m, (⟪ξ, w i⟫_ℝ : ℂ) := by
          rw [← mul_assoc, ← mul_pow]
      _ = (2 * (Real.pi : ℂ) * Complex.I) ^ m * ∏ i : Fin m, (⟪ξ, w i⟫_ℝ : ℂ) := by ring_nf
  have hterm1_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((if j = k then fderiv ℝ (TauCeti.heatKernel t) x (e l) else 0 : ℝ) : ℂ)) volume := by
    split_ifs
    · refine (TauCeti.integrable_iteratedFDeriv_heatKernel ht 1).norm.mono'
        (Complex.continuous_ofReal.comp
          (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 3)) (k := ⊤)
            t).continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Complex.norm_real, norm_iteratedFDeriv_one]
      simpa [e, norm_single_fin3] using (fderiv ℝ (TauCeti.heatKernel t) x).le_opNorm (e l)
    · exact integrable_zero _ _ _
  have hterm1 : 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((if j = k then fderiv ℝ (TauCeti.heatKernel t) x (e l) else 0 : ℝ) : ℂ)) ξ =
      (if j = k then (1 : ℂ) else 0) * (2 * Real.pi * Complex.I * (ξ l : ℂ)) *
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
    split_ifs
    · have h := hfourier_iter t ht 1 ![e l]
      simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one, Fin.prod_univ_one,
        e, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at h
      rw [h]; ring
    · simp [Real.fourier_eq]
  set F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ := fun p ↦
    Real.fourierChar (-⟪p.1, ξ⟫_ℝ) • (iteratedFDeriv ℝ 3 (TauCeti.heatKernel p.2) p.1 v : ℂ)
  have hF_meas : AEStronglyMeasurable F
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume.restrict (Ioi t))) := by
    have hcont3 : Continuous (iteratedFDeriv ℝ 3
        (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin 3)) 1)) :=
      (TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 3)) (k := 3)
        1).continuous_iteratedFDeriv le_rfl
    have hm_surr : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (Real.fourierChar (-⟪p.1, ξ⟫_ℝ) : ℂ) * ((p.2 ^ (-(((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
          iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (p.2 ^ (-1 / 2 : ℝ) • p.1) v : ℝ) : ℂ)) :=
      (Continuous.measurable (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_fst.inner continuous_const).neg)))).mul
        (Complex.measurable_ofReal.comp ((measurable_snd.pow_const _).mul
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 3)) ℝ
            v).continuous.comp hcont3).measurable.comp
            ((measurable_snd.pow_const (-1 / 2 : ℝ)).smul measurable_fst))))
    refine hm_surr.aestronglyMeasurable.congr ?_
    rw [show ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume.restrict (Ioi t))) =
      volume.restrict (Set.univ ×ˢ Ioi t) from by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)).mono fun p hp ↦ by
      dsimp only [F]; rw [Circle.smul_def, smul_eq_mul]
      have h := congrArg (fun L ↦ L v)
        (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := EuclideanSpace ℝ (Fin 3))
          (ht.trans hp.2).le 3 p.1)
      simpa [finrank_fin3] using congrArg
        (fun r : ℝ ↦ (Real.fourierChar (-⟪p.1, ξ⟫_ℝ) : ℂ) * (r : ℂ)) h.symm
  have hF_int : Integrable F
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume.restrict (Ioi t))) := by
    obtain ⟨C, hC⟩ :=
      TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin 3)) 3
    rw [integrable_prod_iff' hF_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_, ?_⟩
    · refine (TauCeti.integrable_iteratedFDeriv_heatKernel (ht.trans hs) 3).norm.mono'
        ((Real.continuous_fourierChar.comp ((continuous_id.inner continuous_const).neg)).smul
          (Complex.continuous_ofReal.comp
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 3)) ℝ
              v).continuous.comp ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 3))
              (k := 3) s).continuous_iteratedFDeriv le_rfl)))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [F]; rw [Circle.norm_smul, Complex.norm_real]
      simpa [hv1] using (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v
    · have hm_int : AEStronglyMeasurable (fun s : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 3), ‖F (x, s)‖)
          (volume.restrict (Ioi t)) :=
        (hF_meas.norm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := volume.restrict (Ioi t))
            (ν := (volume : Measure (EuclideanSpace ℝ (Fin 3))))).quasiMeasurePreserving
          ).integral_prod_right'
      refine ((integrableOn_Ioi_rpow_of_lt (a := -(3 : ℝ) / 2) (by norm_num) ht).const_mul
        (max C 0)).mono' hm_int ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
      have hspos : 0 < s := ht.trans hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (TauCeti.integrable_iteratedFDeriv_heatKernel hspos 3).norm (ae_of_all _ fun x ↦ by
          dsimp only [F]; rw [Circle.norm_smul, Complex.norm_real]
          simpa [hv1] using (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v)).trans
        (hC s hspos)).trans ?_
      rw [show s ^ (-((3 : ℕ) : ℝ) / 2) = s ^ (-(3 : ℝ) / 2) by norm_cast]
      exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hspos.le _)
  have hterm2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℝ) : ℂ)) volume :=
    ((Complex.ofRealCLM.integrable_comp (integrable_oseenTensorKernel j k l ht)).sub
      hterm1_int).congr (.of_forall fun x ↦ by simp [oseenTensorKernel_def, e, v])
  have hmul_char {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Integrable f volume) :
      Integrable (fun x ↦ Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x) volume :=
    hf.norm.mono' ((Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (.of_forall fun x ↦ by rw [Circle.norm_smul])
  have hadd : 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (oseenTensorKernel j k l t x : ℂ)) ξ =
      𝓕 (fun x ↦ ((if j = k then fderiv ℝ (TauCeti.heatKernel t) x (e l) else 0 : ℝ) : ℂ)) ξ +
      𝓕 (fun x ↦ ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℝ) : ℂ)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      ← integral_add (hmul_char hterm1_int) (hmul_char hterm2_int)]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [oseenTensorKernel_def, e, v, smul_add])
  rw [hadd, hterm1]
  have hterm2 : 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℝ) : ℂ)) ξ =
      -(2 * Real.pi * Complex.I * (ξ l : ℂ)) * ((ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
    have hfub : 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℝ) : ℂ)) ξ =
        ∫ s in Ioi t, 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℂ)) ξ := by
      rw [Real.fourier_eq]
      have hL (x : EuclideanSpace ℝ (Fin 3)) :
          Real.fourierChar (-⟪x, ξ⟫_ℝ) •
            ((∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℝ) : ℂ) =
          ∫ s in Ioi t, F (x, s) := by
        rw [← integral_complex_ofReal, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (Circle.smul_def _ _).symm
      simp_rw [hL, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (Real.fourier_eq _ _).symm
    have hcoeff : ∫ s in Ioi t, 𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v : ℂ)) ξ =
        ((2 * Real.pi * Complex.I) ^ 3 * ((ξ l : ℂ) * (ξ j : ℂ) * (ξ k : ℂ))) *
          ∫ s in Ioi t, (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s)) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hfourier_iter s (ht.trans hs) 3 v]
      have hprod : ∏ i : Fin 3, (⟪ξ, v i⟫_ℝ : ℂ) = (ξ l : ℂ) * (ξ j : ℂ) * (ξ k : ℂ) := by
        simp [Fin.prod_univ_three, v, e, EuclideanSpace.inner_single_right]
      rw [hprod, show 4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s by ring]
    rw [hfub, hcoeff]
    by_cases hξ : ξ = 0
    · subst hξ; simp
    have ha : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have hexp_int : ∫ s in Ioi t, (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s)) : ℂ) =
        (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ *
          Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]; congr 1
      have hchg := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℝ))
        (fun u : ℝ ↦ Real.exp (-u)) (Ioi t) ha
      have hsmulSet : (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) • Ioi t =
          Ioi (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t) := by
        ext u; simp only [mem_smul_set, mem_Ioi, smul_eq_mul]
        exact ⟨fun ⟨s, hs, hseq⟩ ↦ hseq ▸ mul_lt_mul_of_pos_left hs ha, fun hu ↦
          ⟨(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ * u, by rwa [lt_inv_mul_iff₀ ha],
            mul_inv_cancel_left₀ ha.ne' u⟩⟩
      simp only [Module.finrank_self, pow_one, smul_eq_mul, hsmulSet, integral_exp_neg_Ioi] at hchg
      rw [hchg]; congr 2; ring
    rw [hexp_int]
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hne : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; rw [mul_pow, mul_pow, hI3]; field_simp [hne, hπ]; ring
  rw [hterm2, oseenTensorSymbol_def, leraySymbol_apply]; ring

/-- **Zero mean of the 3D Oseen tensor kernel**: `∫ K_{jkl}(x, t) dx = 0` for every `t > 0`. -/
@[simp] theorem integral_oseenTensorKernel_eq_zero (j k l : Fin 3) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin 3), oseenTensorKernel j k l t x = 0 := by
  have hf := fourier_oseenTensorKernel j k l ht 0
  rw [Real.fourier_eq, oseenTensorSymbol_def] at hf
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, PiLp.zero_apply,
    Complex.ofReal_zero, mul_zero, zero_mul] at hf
  rw [integral_complex_ofReal] at hf
  exact Complex.ofReal_eq_zero.mp hf

end LerayAndOseen

end MeasureTheory
