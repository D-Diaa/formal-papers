/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CompensatedCompactness.DistributionalPDE
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier $H^{-1}$ Compactness and Space-Time Gauss–Faraday Symbol Identities

Compact-support Fourier $H^{-1}$ convergence on $L^1 \cap L^2$ and the complexified 3D vector
calculus and Fourier symbol identities underlying space-time Faraday–Gauss compensated
compactness.

## Main declarations

* `PaperLib.CompensatedCompactness.tendsto_integral_fourier_div_one_add_sq`
* `PaperLib.CompensatedCompactness.realToComplex3`,
  `PaperLib.CompensatedCompactness.crossC`
* `PaperLib.CompensatedCompactness.plancherel_norm_sq`,
  `PaperLib.CompensatedCompactness.parseval_inner`
* `PaperLib.CompensatedCompactness.complex_faraday_pointwise_bound`,
  `PaperLib.CompensatedCompactness.fourier_gauss_faraday_identities`,
  `PaperLib.CompensatedCompactness.tendsto_fourier_smul_of_weakStar_zero`,
  `PaperLib.CompensatedCompactness.tendsto_fourier_g4_and_h4_zero`

## References

* L. Tartar, *The Compensated Compactness Method Applied to Systems of Conservation Laws*,
  in *Systems of Nonlinear Partial Differential Equations*, Springer, 1983, 263--285.
  DOI `10.1007/978-94-009-7189-9_13`.
* L. C. Evans, *Weak Convergence Methods for Nonlinear Partial Differential Equations*,
  CBMS Regional Conference Series in Mathematics, 1990. DOI `10.1090/cbms/074`.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, 249, Springer, 2014.
  DOI `10.1007/978-1-4939-1194-3`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
  Classics in Mathematics, Springer, 2003. DOI `10.1007/978-3-642-61497-2`.
-/

public section

noncomputable section

namespace PaperLib.CompensatedCompactness

open Filter MeasureTheory PaperLib.Analysis.PDE Set TauCeti.PDE
open scoped ComplexConjugate FourierTransform InnerProductSpace Real Topology

/-! ### 1. Compact-Support Fourier $H^{-1}$ Convergence and $L^1 \cap L^2$ Plancherel Helpers -/

section FourierHMinusOne

private lemma integral_norm_sq_eq_sq_norm_L2 {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u : Lp F 2 (volume : Measure E)) :
    ∫ x : E, ‖(u : E → F) x‖ ^ 2 = ‖u‖ ^ 2 := by
  have hre : Complex.re (⟪u, u⟫_ℂ) = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hint : RCLike.re (∫ a : E, ⟪(u : E → F) a, (u : E → F) a⟫_ℂ) =
      ∫ a : E, RCLike.re (⟪(u : E → F) a, (u : E → F) a⟫_ℂ) :=
    (integral_re (L2.integrable_inner u u)).symm
  rw [← hre, L2.inner_def]
  change ∫ x : E, ‖(u : E → F) x‖ ^ 2 = RCLike.re (∫ a : E, ⟪(u : E → F) a, (u : E → F) a⟫_ℂ)
  rw [hint]
  exact integral_congr_ae (.of_forall fun x ↦ by
    change ‖(u : E → F) x‖ ^ 2 = Complex.re (⟪(u : E → F) x, (u : E → F) x⟫_ℂ)
    rw [inner_self_eq_norm_sq_to_K]; norm_cast)

/-- Plancherel squared-norm identity on `L¹ ∩ L²`. -/
theorem plancherel_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {f : E → F} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ξ : E, ‖𝓕 f ξ‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have h1 : (∫ ξ : E, ‖𝓕 f ξ‖ ^ 2) =
      ∫ ξ : E, ‖(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 :=
    integral_congr_ae ((hf.coeFn_fourier_toLp hf₂).symm.mono fun _ hξ ↦ congrArg (‖·‖ ^ 2) hξ)
  have h2 : (∫ x : E, ‖f x‖ ^ 2) = ∫ x : E, ‖(hf₂.toLp f : E → F) x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.symm.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  rw [h1, h2, integral_norm_sq_eq_sq_norm_L2, integral_norm_sq_eq_sq_norm_L2, Lp.norm_fourier_eq]

/-- Parseval inner-product identity on `L¹ ∩ L²`. -/
theorem parseval_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {f g : E → F} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ ξ : E, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ = ∫ x : E, ⟪f x, g x⟫_ℂ := by
  have h1 : (∫ ξ : E, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ) = ⟪𝓕 (hf₂.toLp f), 𝓕 (hg₂.toLp g)⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae
      (((hf.coeFn_fourier_toLp hf₂).symm.and (hg.coeFn_fourier_toLp hg₂).symm).mono
        fun _ ⟨h1, h2⟩ ↦ congrArg₂ (inner ℂ) h1 h2)
  have h2 : (∫ x : E, ⟪f x, g x⟫_ℂ) = ⟪hf₂.toLp f, hg₂.toLp g⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae
      ((hf₂.coeFn_toLp.symm.and hg₂.coeFn_toLp.symm).mono
        fun _ ⟨h1, h2⟩ ↦ congrArg₂ (inner ℂ) h1 h2)
  rw [h1, h2, Lp.inner_fourier_eq]

/-- Nonnegative $L^2$ Cauchy--Schwarz inequality: for nonnegative measurable functions
$a, b \in L^2(E)$, $a b \in L^1(E)$ and
$\int_E a b \le \sqrt{\int_E a^2}\,\sqrt{\int_E b^2}$. -/
theorem integral_mul_le_sqrt_mul_sqrt {E : Type*} [MeasureSpace E]
    {a b : E → ℝ} (ha_m : AEStronglyMeasurable a volume) (hb_m : AEStronglyMeasurable b volume)
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha₂ : Integrable (fun x ↦ a x ^ 2) volume) (hb₂ : Integrable (fun x ↦ b x ^ 2) volume) :
    Integrable (fun x ↦ a x * b x) volume ∧
      ∫ x : E, a x * b x ≤ Real.sqrt (∫ x : E, a x ^ 2) * Real.sqrt (∫ x : E, b x ^ 2) := by
  have hab_int : Integrable (fun x ↦ a x * b x) volume := by
    refine ((ha₂.add hb₂).const_mul (2⁻¹ : ℝ)).mono' (ha_m.mul hb_m) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_nn x) (hb_nn x))]
    change a x * b x ≤ 2⁻¹ * (a x ^ 2 + b x ^ 2); nlinarith [sq_nonneg (a x - b x)]
  refine ⟨hab_int, ?_⟩
  have hA : 0 ≤ ∫ x : E, a x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ x : E, b x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x : E, a x ^ 2) + 2 * t * (∫ x : E, a x * b x) +
      ∫ x : E, b x ^ 2 := fun t ↦ by
    have hpt : ∀ x : E, 0 ≤ t ^ 2 * a x ^ 2 + 2 * t * (a x * b x) + b x ^ 2 := fun x ↦ by
      have : t ^ 2 * a x ^ 2 + 2 * t * (a x * b x) + b x ^ 2 = (t * a x + b x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h1 : Integrable (fun x : E ↦ t ^ 2 * a x ^ 2) volume := ha₂.const_mul (t ^ 2)
    have h2 : Integrable (fun x : E ↦ 2 * t * (a x * b x)) volume := hab_int.const_mul (2 * t)
    have h12 : Integrable (fun x : E ↦ t ^ 2 * a x ^ 2 + 2 * t * (a x * b x)) volume := h1.add h2
    have hint : 0 ≤ ∫ x : E, (t ^ 2 * a x ^ 2 + 2 * t * (a x * b x) + b x ^ 2) :=
      integral_nonneg hpt
    rw [integral_add h12 hb₂, integral_add h1 h2, integral_const_mul, integral_const_mul] at hint
    exact hint
  have hdisc : (∫ x : E, a x * b x) ^ 2 ≤ (∫ x : E, a x ^ 2) * (∫ x : E, b x ^ 2) := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · by_contra hlt; push Not at hlt
      have hAB_nn : 0 ≤ ∫ x : E, a x * b x :=
        integral_nonneg fun x ↦ mul_nonneg (ha_nn x) (hb_nn x)
      have hpos : 0 < ∫ x : E, a x * b x := by nlinarith [mul_nonneg hA hB]
      have hq := hquad (-(∫ x : E, b x ^ 2) / (2 * ∫ x : E, a x * b x) - 1)
      rw [← hA0, mul_zero, zero_add] at hq
      have hcalc : 2 * (-(∫ x : E, b x ^ 2) / (2 * ∫ x : E, a x * b x) - 1) *
          (∫ x : E, a x * b x) + (∫ x : E, b x ^ 2) = -2 * (∫ x : E, a x * b x) := by
        field_simp [hpos.ne']; ring
      linarith
    · have hq := hquad (-(∫ x : E, a x * b x) / (∫ x : E, a x ^ 2))
      have hcalc : (-(∫ x : E, a x * b x) / (∫ x : E, a x ^ 2)) ^ 2 * (∫ x : E, a x ^ 2) +
          2 * (-(∫ x : E, a x * b x) / (∫ x : E, a x ^ 2)) * (∫ x : E, a x * b x) +
          (∫ x : E, b x ^ 2) =
          ((∫ x : E, a x ^ 2) * (∫ x : E, b x ^ 2) - (∫ x : E, a x * b x) ^ 2) /
            (∫ x : E, a x ^ 2) := by
        field_simp [hApos.ne']; ring
      rw [hcalc] at hq
      have hnum := (div_nonneg_iff.mp hq).resolve_right (fun hc ↦ by linarith [hc.2])
      linarith [hnum.1]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; exact hdisc

/-- **Compact-support Fourier $H^{-1}$ convergence** (`\label{lem:cc-fourier-hminus1}`):
if strongly measurable functions $f_n \colon E \to F$ vanish outside a finite-measure set
$S \subseteq E$, satisfy $\int_E \|f_n\|^2 \le M^2$ uniformly, and have Fourier transforms
converging pointwise to $0$, then $f_n \in L^1 \cap L^2$ and
$\int_E \|\widehat{f_n}(\xi)\|^2 / (1 + 4\pi^2 \|\xi\|^2)\,\mathrm{d}\xi \to 0$. -/
theorem tendsto_integral_fourier_div_one_add_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {S : Set E} (hS_meas : MeasurableSet S) (hS_fin : volume S < ⊤)
    {f : ℕ → E → F} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : ∀ n : ℕ, StronglyMeasurable (f n))
    (hf_supp : ∀ n : ℕ, ∀ y ∉ S, f n y = 0)
    (hf_l2 : ∀ n : ℕ, Integrable (fun y ↦ ‖f n y‖ ^ 2) volume ∧ ∫ y : E, ‖f n y‖ ^ 2 ≤ M ^ 2)
    (hf_ft0 : ∀ ξ : E, Tendsto (fun n : ℕ ↦ 𝓕 (f n) ξ) atTop (𝓝 0)) :
    (∀ n : ℕ, Integrable (f n) volume ∧ MemLp (f n) 2 volume) ∧
      Tendsto (fun n : ℕ ↦ ∫ ξ : E, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2))
        atTop (𝓝 0) := by
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hf_l1l2 : ∀ n : ℕ, Integrable (f n) volume ∧ MemLp (f n) 2 volume ∧
      ∫ y : E, ‖f n y‖ ≤ Real.sqrt (volume.real S) * M := fun n ↦ by
    have h2 : MemLp (f n) 2 volume :=
      (memLp_two_iff_integrable_sq_norm (hf_meas n).aestronglyMeasurable).mpr (hf_l2 n).1
    let indS : E → ℝ := S.indicator (fun _ ↦ 1)
    have hind_sq : (fun y : E ↦ indS y ^ 2) = indS := by
      ext y; by_cases hy : y ∈ S <;> simp [indS, hy]
    have hind_int : Integrable (fun y : E ↦ indS y ^ 2) volume := by
      rw [hind_sq]; exact (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)
    obtain ⟨hprod_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt
      (hf_meas n).norm.aestronglyMeasurable (aestronglyMeasurable_const.indicator hS_meas)
      (fun _ ↦ norm_nonneg _) (fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
      (hf_l2 n).1 hind_int
    have heq_norm : (fun y : E ↦ ‖f n y‖ * indS y) = fun y ↦ ‖f n y‖ := by
      ext y; by_cases hy : y ∈ S
      · simp [indS, hy]
      · simp [hf_supp n y hy]
    rw [heq_norm] at hprod_int hcs
    have hind_sq_val : ∫ y : E, indS y ^ 2 = volume.real S := by
      rw [hind_sq, integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hcs' : ∫ y : E, ‖f n y‖ ≤ Real.sqrt (volume.real S) * M := by
      rw [hind_sq_val, mul_comm] at hcs
      refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      simpa [Real.sqrt_sq hM] using Real.sqrt_le_sqrt (hf_l2 n).2
    exact ⟨(integrable_norm_iff (hf_meas n).aestronglyMeasurable).mp hprod_int, h2, hcs'⟩
  refine ⟨fun n ↦ ⟨(hf_l1l2 n).1, (hf_l1l2 n).2.1⟩, ?_⟩
  have hF_unif : ∀ (n : ℕ) (ξ : E), ‖𝓕 (f n) ξ‖ ≤ Real.sqrt (volume.real S) * M := fun n ξ ↦
    (Real.norm_fourier_le_integral_norm (f n) ξ).trans (hf_l1l2 n).2.2
  have hF_l2 : ∀ n : ℕ, Integrable (fun ξ : E ↦ ‖𝓕 (f n) ξ‖ ^ 2) volume ∧
      ∫ ξ : E, ‖𝓕 (f n) ξ‖ ^ 2 ≤ M ^ 2 := fun n ↦ by
    have hmem := (hf_l1l2 n).1.memLp_fourier_two (hf_l1l2 n).2.1
    refine ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem, ?_⟩
    rw [plancherel_norm_sq (hf_l1l2 n).1 (hf_l1l2 n).2.1]; exact (hf_l2 n).2
  have hw_pos : ∀ ξ : E, 0 < 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := fun ξ ↦ by positivity
  have hw_ge_one : ∀ ξ : E, 1 ≤ 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := fun ξ ↦ by
    have : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith
  have hquot_int : ∀ n : ℕ,
      Integrable (fun ξ : E ↦ ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) volume := fun n ↦ by
    have hcont : Continuous fun ξ : E ↦ ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) :=
      ((hf_l1l2 n).1.continuous_fourier.norm.pow 2).div
        (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
        fun ξ ↦ (hw_pos ξ).ne'
    refine (hF_l2 n).1.mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw_pos ξ).le)]
    exact div_le_self (sq_nonneg _) (hw_ge_one ξ)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let R : ℝ := Real.sqrt (2 * M ^ 2 / ε + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * M ^ 2 / ε + 1 := Real.sq_sqrt (by positivity)
  have htail_bd : M ^ 2 / (1 + 4 * π ^ 2 * R ^ 2) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h4pi : (1 : ℝ) < 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmul : 2 * M ^ 2 / ε < 4 * π ^ 2 * R ^ 2 := by
      rw [hR_sq]
      nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg M)) hε.le]
    have hkey : M ^ 2 < (ε / 2) * (4 * π ^ 2 * R ^ 2) := by
      have := mul_lt_mul_of_pos_left hmul (half_pos hε)
      have hsimp : ε / 2 * (2 * M ^ 2 / ε) = M ^ 2 := by field_simp [hε.ne']
      linarith
    nlinarith [half_pos hε]
  let B : Set E := Metric.ball (0 : E) R
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E) R).measure_lt_top
  have hB_tend : Tendsto
      (fun n : ℕ ↦ ∫ ξ in B, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in B, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun _ : E ↦ (Real.sqrt (volume.real S) * M) ^ 2)
      (fun n ↦ (hquot_int n).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (integrableOn_const hB_fin.ne) (fun n ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw_pos ξ).le)]
      exact (div_le_self (sq_nonneg _) (hw_ge_one ξ)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hF_unif n ξ) 2)
    · have hsq0 : Tendsto (fun n : ℕ ↦ ‖𝓕 (f n) ξ‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((hf_ft0 ξ).norm).pow 2
      simpa using hsq0.div_const (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB_tend.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun ξ ↦ div_nonneg (sq_nonneg _) (hw_pos ξ).le)]
  have hsplit : (∫ ξ : E, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) =
      (∫ ξ in B, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) +
      (∫ ξ in Bᶜ, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)) :=
    (integral_add_compl hB_meas (hquot_int n)).symm
  have htail : ∫ ξ in Bᶜ, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ≤
      M ^ 2 / (1 + 4 * π ^ 2 * R ^ 2) := by
    have hpt : ∀ ξ ∈ Bᶜ, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ≤
        ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * R ^ 2) := fun ξ hξ ↦ by
      have hge : R ≤ ‖ξ‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
      have hden : 1 + 4 * π ^ 2 * R ^ 2 ≤ 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
        have hsq : R ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hge 2
        nlinarith [sq_nonneg π]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    calc ∫ ξ in Bᶜ, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)
        ≤ ∫ ξ in Bᶜ, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * R ^ 2) :=
          setIntegral_mono_on (hquot_int n).integrableOn
            ((hF_l2 n).1.div_const _).integrableOn hB_meas.compl hpt
      _ ≤ ∫ ξ : E, ‖𝓕 (f n) ξ‖ ^ 2 / (1 + 4 * π ^ 2 * R ^ 2) :=
          setIntegral_le_integral ((hF_l2 n).1.div_const _)
            (.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
      _ = (∫ ξ : E, ‖𝓕 (f n) ξ‖ ^ 2) / (1 + 4 * π ^ 2 * R ^ 2) := integral_div _ _
      _ ≤ M ^ 2 / (1 + 4 * π ^ 2 * R ^ 2) :=
          div_le_div_of_nonneg_right (hF_l2 n).2 (by positivity)
  linarith [hN n hn]

end FourierHMinusOne

/-! ### 2. Complexified 3D Vector Algebra and Fourier Symbol Identities -/

section SpaceTimeFaradayAlgebra

/-- Canonical real-linear isometric embedding `ℝ³ → ℂ³`. -/
def realToComplex3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ (v i : ℂ)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

@[simp, grind =]
theorem realToComplex3_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    realToComplex3 v i = (v i : ℂ) := by rfl

/-- `realToComplex3` is norm-preserving (`‖realToComplex3 v‖ = ‖v‖`). -/
theorem norm_realToComplex3 (v : EuclideanSpace ℝ (Fin 3)) : ‖realToComplex3 v‖ = ‖v‖ := by
  have hsq : ‖realToComplex3 v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, realToComplex3_apply, Complex.norm_real]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `realToComplex3` intertwines the real and complex Euclidean inner products. -/
theorem inner_realToComplex3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪realToComplex3 u, realToComplex3 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Complexified 3D cross product `k × v` for real wavevector `k ∈ ℝ³` and `v ∈ ℂ³`. -/
def crossC (k : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![
    (k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1,
    (k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2,
    (k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0]

@[simp, grind =]
theorem crossC_apply_zero (k : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    crossC k v 0 = (k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1 := by rfl

@[simp, grind =]
theorem crossC_apply_one (k : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    crossC k v 1 = (k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2 := by rfl

@[simp, grind =]
theorem crossC_apply_two (k : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    crossC k v 2 = (k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0 := by rfl

/-- Pointwise Hermitian algebraic estimate for the Gauss–Faraday symbol on `ℂ³`. -/
theorem complex_faraday_pointwise_bound (k : EuclideanSpace ℝ (Fin 3)) (ω : ℝ)
    (u v : EuclideanSpace ℂ (Fin 3)) :
    let g : ℂ := ∑ i : Fin 3, (k i : ℂ) * u i
    let w : EuclideanSpace ℂ (Fin 3) := (ω : ℂ) • u + crossC k v
    let R : ℝ := Real.sqrt (1 + ‖k‖ ^ 2 + ω ^ 2)
    |(⟪u, v⟫_ℂ).re| ≤
      (‖u‖ / R) * ‖v‖ + (‖g‖ / R) * ‖v‖ + ‖u‖ * (‖w‖ / R) + (‖w‖ / R) * ‖v‖ := by
  intro g w R
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 1 + ‖k‖ ^ 2 + ω ^ 2 := Real.sq_sqrt (by positivity)
  have hk_le_R : ‖k‖ ≤ R :=
    le_of_sq_le_sq (by rw [hR_sq]; nlinarith [sq_nonneg ω]) hR_pos.le
  have hω_le_R : |ω| ≤ R :=
    le_of_sq_le_sq (by rw [sq_abs, hR_sq]; nlinarith [sq_nonneg ‖k‖]) hR_pos.le
  have hdot_v : ‖∑ i : Fin 3, (k i : ℂ) * v i‖ ≤ ‖k‖ * ‖v‖ := by
    have hinner : ∑ i : Fin 3, (k i : ℂ) * v i = ⟪realToComplex3 k, v⟫_ℂ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hinner]; exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_realToComplex3])
  have hcross_u : ‖crossC k u‖ ≤ ‖k‖ * ‖u‖ := by
    have hsq : ‖crossC k u‖ ^ 2 ≤ (‖k‖ * ‖u‖) ^ 2 := by
      have hlag : ‖crossC k u‖ ^ 2 + ‖∑ i : Fin 3, (k i : ℂ) * u i‖ ^ 2 = ‖k‖ ^ 2 * ‖u‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, crossC_apply_zero, crossC_apply_one,
          crossC_apply_two, Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [mul_pow]; linarith [sq_nonneg ‖∑ i : Fin 3, (k i : ℂ) * u i‖]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg k) (norm_nonneg u))
  have hid : R ^ 2 * (⟪u, v⟫_ℂ).re =
      (⟪u, v⟫_ℂ).re + (g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re +
      (⟪w, crossC k u⟫_ℂ).re + ω * (⟪w, v⟫_ℂ).re := by
    rw [hR_sq, show ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, w, g,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossC_apply_zero, crossC_apply_one,
      crossC_apply_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, map_add, map_sub, map_mul, Complex.conj_ofReal]
    ring
  have hbound_R2 : R ^ 2 * |(⟪u, v⟫_ℂ).re| ≤
      R * (‖u‖ * ‖v‖ + ‖g‖ * ‖v‖ + ‖u‖ * ‖w‖ + ‖w‖ * ‖v‖) := by
    rw [← abs_of_pos (sq_pos_of_pos hR_pos), ← abs_mul, hid]
    have h1 : |(⟪u, v⟫_ℂ).re| ≤ R * (‖u‖ * ‖v‖) := by
      have hR1 : 1 ≤ R :=
        le_of_sq_le_sq (by rw [one_pow, hR_sq]; nlinarith [sq_nonneg ‖k‖, sq_nonneg ω]) hR_pos.le
      calc |(⟪u, v⟫_ℂ).re| ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
        _ ≤ R * (‖u‖ * ‖v‖) :=
            le_mul_of_one_le_left (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hR1
    have h2 : |(g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re| ≤ R * (‖g‖ * ‖v‖) :=
      (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, Complex.norm_conj]
        calc ‖g‖ * ‖∑ i : Fin 3, (k i : ℂ) * v i‖ ≤ ‖g‖ * (‖k‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hdot_v (norm_nonneg g)
          _ = ‖k‖ * (‖g‖ * ‖v‖) := by ring
          _ ≤ R * (‖g‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_right hk_le_R (mul_nonneg (norm_nonneg g) (norm_nonneg v))
    have h3 : |(⟪w, crossC k u⟫_ℂ).re| ≤ R * (‖u‖ * ‖w‖) :=
      (Complex.abs_re_le_norm _).trans <|
        (norm_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_left hcross_u (norm_nonneg w)).trans <| by
            rw [show ‖w‖ * (‖k‖ * ‖u‖) = ‖k‖ * (‖u‖ * ‖w‖) by ring]
            exact mul_le_mul_of_nonneg_right hk_le_R (mul_nonneg (norm_nonneg u) (norm_nonneg w))
    have h4 : |ω * (⟪w, v⟫_ℂ).re| ≤ R * (‖w‖ * ‖v‖) := by
      rw [abs_mul]
      exact (mul_le_mul hω_le_R (Complex.abs_re_le_norm _) (abs_nonneg _) hR_pos.le).trans
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm w v) hR_pos.le)
    calc |(⟪u, v⟫_ℂ).re + (g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re +
            (⟪w, crossC k u⟫_ℂ).re + ω * (⟪w, v⟫_ℂ).re|
        ≤ |(⟪u, v⟫_ℂ).re| + |(g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re| +
            |(⟪w, crossC k u⟫_ℂ).re| + |ω * (⟪w, v⟫_ℂ).re| := by
          linarith [abs_add_le ((⟪u, v⟫_ℂ).re + (g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re +
              (⟪w, crossC k u⟫_ℂ).re) (ω * (⟪w, v⟫_ℂ).re),
            abs_add_le ((⟪u, v⟫_ℂ).re + (g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re)
              (⟪w, crossC k u⟫_ℂ).re,
            abs_add_le (⟪u, v⟫_ℂ).re (g * conj (∑ i : Fin 3, (k i : ℂ) * v i)).re]
      _ ≤ R * (‖u‖ * ‖v‖ + ‖g‖ * ‖v‖ + ‖u‖ * ‖w‖ + ‖w‖ * ‖v‖) := by linarith
  have hdiv := div_le_div_of_nonneg_right hbound_R2 (sq_pos_of_pos hR_pos).le
  have hlhs_s : R ^ 2 * |(⟪u, v⟫_ℂ).re| / R ^ 2 = |(⟪u, v⟫_ℂ).re| := by field_simp [hR_pos.ne']
  have hrhs_s : R * (‖u‖ * ‖v‖ + ‖g‖ * ‖v‖ + ‖u‖ * ‖w‖ + ‖w‖ * ‖v‖) / R ^ 2 =
      (‖u‖ / R) * ‖v‖ + (‖g‖ / R) * ‖v‖ + ‖u‖ * (‖w‖ / R) + (‖w‖ / R) * ‖v‖ := by
    field_simp [hR_pos.ne']
  rwa [hlhs_s, hrhs_s] at hdiv

private lemma complex_exp_phase_split (θ : ℝ) :
    Complex.exp ((-2 * π * θ : ℝ) * Complex.I) =
      (Real.cos (2 * π * θ) : ℂ) - (Real.sin (2 * π * θ) : ℂ) * Complex.I := by
  have h1 : ((-2 * π * θ : ℝ) : ℂ) * Complex.I = (-(2 * π * θ) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I]
  simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]

private lemma integrable_trig_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} (hu : Integrable u volume) (ξ : E) :
    Integrable (fun y : E ↦ Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * u y) volume ∧
    Integrable (fun y : E ↦ Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * u y) volume := by
  have hlin : Continuous fun y : E ↦ 2 * π * ⟪y, ξ⟫_ℝ :=
    continuous_const.mul (continuous_id.inner continuous_const)
  refine ⟨hu.norm.mono'
      ((Real.continuous_cos.comp hlin).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)),
    hu.norm.mono'
      ((Real.continuous_sin.comp hlin).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))⟩

private lemma integral_ofReal_sub_I_mul {E : Type*} [MeasureSpace E] {f g : E → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ y : E, ((f y : ℂ) - (g y : ℂ) * Complex.I) =
      ((∫ y : E, f y : ℝ) : ℂ) - ((∫ y : E, g y : ℝ) : ℂ) * Complex.I := by
  have h1 : Integrable (fun y : E ↦ (f y : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
  have h2 : Integrable (fun y : E ↦ (g y : ℂ) * Complex.I) volume :=
    (Complex.ofRealCLM.integrable_comp hg).mul_const Complex.I
  rw [integral_sub h1 h2, integral_mul_const]
  exact congrArg₂ (fun a b : ℂ ↦ a - b * Complex.I)
    (Complex.ofRealCLM.integral_comp_comm hf) (Complex.ofRealCLM.integral_comp_comm hg)

private lemma fourier_realToComplex_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : E → EuclideanSpace ℝ (Fin 3)} (hu : Integrable u volume) (ξ : E) (j : Fin 3) :
    𝓕 (fun y ↦ realToComplex3 (u y)) ξ j =
      ((∫ y : E, Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * u y j : ℝ) : ℂ) -
        ((∫ y : E, Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * u y j : ℝ) : ℂ) * Complex.I := by
  have hu_c : Integrable (fun y : E ↦ realToComplex3 (u y)) volume :=
    realToComplex3.integrable_comp hu
  have hu_j : Integrable (fun y : E ↦ u y j) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hu
  have hproj : 𝓕 (fun y ↦ realToComplex3 (u y)) ξ j =
      ∫ y : E, Complex.exp ((-2 * π * ⟪y, ξ⟫_ℝ : ℝ) * Complex.I) * (u y j : ℂ) := by
    rw [Real.fourier_eq']
    have hint_exp : Integrable (fun y : E ↦
        Complex.exp (↑(-2 * π * ⟪y, ξ⟫_ℝ) * Complex.I) • realToComplex3 (u y)) volume := by
      have h1 := (Real.fourierIntegral_convergent_iff (μ := volume)
        (f := fun y ↦ realToComplex3 (u y)) ξ).mpr hu_c
      simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using h1
    have hcomm :=
      ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).integral_comp_comm hint_exp
    simpa only [ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply, PiLp.smul_apply,
      smul_eq_mul, realToComplex3_apply] using hcomm.symm
  rw [hproj]
  obtain ⟨hcos_int, hsin_int⟩ := integrable_trig_mul hu_j ξ
  have hexpand : (fun y : E ↦ Complex.exp ((-2 * π * ⟪y, ξ⟫_ℝ : ℝ) * Complex.I) * (u y j : ℂ)) =
      fun y ↦ ((Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * u y j : ℝ) : ℂ) -
        ((Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * u y j : ℝ) : ℂ) * Complex.I := by
    ext y; rw [complex_exp_phase_split]; push_cast; ring
  rw [hexpand, integral_ofReal_sub_I_mul hcos_int hsin_int]

private lemma fourier_scalar_real_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} (hu : Integrable u volume) (ξ : E) :
    𝓕 (fun y ↦ (u y : ℂ)) ξ =
      ((∫ y : E, Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * u y : ℝ) : ℂ) -
        ((∫ y : E, Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * u y : ℝ) : ℂ) * Complex.I := by
  rw [Real.fourier_eq']
  obtain ⟨hcos_int, hsin_int⟩ := integrable_trig_mul hu ξ
  have hexpand : (fun y : E ↦ Complex.exp (↑(-2 * π * ⟪y, ξ⟫_ℝ) * Complex.I) • (u y : ℂ)) =
      fun y ↦ ((Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * u y : ℝ) : ℂ) -
        ((Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * u y : ℝ) : ℂ) * Complex.I := by
    ext y; rw [smul_eq_mul, complex_exp_phase_split]; push_cast; ring
  rw [hexpand, integral_ofReal_sub_I_mul hcos_int hsin_int]

private lemma partialDeriv_phase_cos_sin (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (ξ : EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    let e := spaceTime3EquivEuclid4
    let θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun q ↦ 2 * π * ⟪e q, ξ⟫_ℝ
    let ξx : EuclideanSpace ℝ (Fin 3) := (e.symm ξ).1
    let ξt : ℝ := (e.symm ξ).2
    spatialGrad (fun x ↦ φ (x, p.2) * Real.cos (θ (x, p.2))) p.1 =
        Real.cos (θ p) • spatialGrad (fun x ↦ φ (x, p.2)) p.1 -
          (2 * π * φ p * Real.sin (θ p)) • ξx ∧
    spatialGrad (fun x ↦ φ (x, p.2) * Real.sin (θ (x, p.2))) p.1 =
        Real.sin (θ p) • spatialGrad (fun x ↦ φ (x, p.2)) p.1 +
          (2 * π * φ p * Real.cos (θ p)) • ξx ∧
    deriv (fun s ↦ φ (p.1, s) * Real.cos (θ (p.1, s))) p.2 =
        Real.cos (θ p) * deriv (fun s ↦ φ (p.1, s)) p.2 -
          2 * π * φ p * Real.sin (θ p) * ξt ∧
    deriv (fun s ↦ φ (p.1, s) * Real.sin (θ (p.1, s))) p.2 =
        Real.sin (θ p) * deriv (fun s ↦ φ (p.1, s)) p.2 +
          2 * π * φ p * Real.cos (θ p) * ξt := by
  intro e θ ξx ξt
  have hθ_eq : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, θ q = 2 * π * (⟪q.1, ξx⟫_ℝ + q.2 * ξt) := by
    intro q; have hξ : e (ξx, ξt) = ξ := e.apply_symm_apply ξ
    change 2 * π * ⟪e q, ξ⟫_ℝ = _; rw [← hξ, inner_spaceTime3EquivEuclid4]
  have hφ_x : DifferentiableAt ℝ (fun x ↦ φ (x, p.2)) p.1 :=
    (hφ.differentiable one_ne_zero p).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hφ_t : DifferentiableAt ℝ (fun s ↦ φ (p.1, s)) p.2 :=
    (hφ.differentiable one_ne_zero p).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hθ_x_pd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ θ (x, p.2))
      ((2 * π : ℝ) • innerSL ℝ ξx) p.1 := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 3) ↦ θ (x, p.2)) =
        fun x ↦ (2 * π : ℝ) • ⟪ξx, x⟫_ℝ + 2 * π * (p.2 * ξt) := by
      ext x; rw [hθ_eq, real_inner_comm, smul_eq_mul]; ring
    rw [hlin]; exact (((innerSL ℝ ξx).hasFDerivAt (x := p.1)).const_smul (2 * π : ℝ)).add_const _
  have hθ_t_d : HasDerivAt (fun s : ℝ ↦ θ (p.1, s)) (2 * π * ξt) p.2 := by
    have hlin : (fun s : ℝ ↦ θ (p.1, s)) = fun s ↦ 2 * π * ⟪p.1, ξx⟫_ℝ + (2 * π * ξt) * s := by
      ext s; rw [hθ_eq]; ring
    rw [hlin]
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * π * ξt) * s) (2 * π * ξt * 1) p.2 :=
      (hasDerivAt_id p.2).const_mul (2 * π * ξt)
    rw [mul_one] at h1
    exact h1.const_add (2 * π * ⟪p.1, ξx⟫_ℝ)
  have hcos_x : HasFDerivAt (fun x ↦ Real.cos (θ (x, p.2)))
      ((-Real.sin (θ p)) • ((2 * π : ℝ) • innerSL ℝ ξx)) p.1 := by
    have h := (Real.hasDerivAt_cos (θ p)).comp_hasFDerivAt p.1 hθ_x_pd
    exact h
  have hsin_x : HasFDerivAt (fun x ↦ Real.sin (θ (x, p.2)))
      ((Real.cos (θ p)) • ((2 * π : ℝ) • innerSL ℝ ξx)) p.1 := by
    have h := (Real.hasDerivAt_sin (θ p)).comp_hasFDerivAt p.1 hθ_x_pd
    exact h
  have hcos_t : HasDerivAt (fun s ↦ Real.cos (θ (p.1, s)))
      (-Real.sin (θ p) * (2 * π * ξt)) p.2 := by
    have h := (Real.hasDerivAt_cos (θ p)).comp p.2 hθ_t_d
    exact h
  have hsin_t : HasDerivAt (fun s ↦ Real.sin (θ (p.1, s)))
      (Real.cos (θ p) * (2 * π * ξt)) p.2 := by
    have h := (Real.hasDerivAt_sin (θ p)).comp p.2 hθ_t_d
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    have hm : HasFDerivAt (fun x ↦ φ (x, p.2) * Real.cos (θ (x, p.2))) _ p.1 :=
      hφ_x.hasFDerivAt.mul hcos_x
    rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, spatialGrad_apply, spatialGrad_apply,
      partialDeriv_apply, partialDeriv_apply, hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
  · ext i
    have hm : HasFDerivAt (fun x ↦ φ (x, p.2) * Real.sin (θ (x, p.2))) _ p.1 :=
      hφ_x.hasFDerivAt.mul hsin_x
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, spatialGrad_apply, spatialGrad_apply,
      partialDeriv_apply, partialDeriv_apply, hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
  · have hm : HasDerivAt (fun s ↦ φ (p.1, s) * Real.cos (θ (p.1, s))) _ p.2 :=
      hφ_t.hasDerivAt.mul hcos_t
    rw [hm.deriv]; ring
  · have hm : HasDerivAt (fun s ↦ φ (p.1, s) * Real.sin (θ (p.1, s))) _ p.2 :=
      hφ_t.hasDerivAt.mul hsin_t
    rw [hm.deriv]; ring

/-- Continuity and off-support vanishing of `∇_x φ` and `∂_t φ` for `φ ∈ C¹(ℝ³ × ℝ)`. -/
theorem continuous_and_vanish_grad_deriv_spaceTime {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ spatialGrad (fun x ↦ φ (x, p.2)) p.1) ∧
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) ∧
    (∀ p ∉ tsupport φ, spatialGrad (fun x ↦ φ (x, p.2)) p.1 = 0) ∧
    (∀ p ∉ tsupport φ, deriv (fun s ↦ φ (p.1, s)) p.2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ ?_)
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        partialDeriv i (fun x ↦ φ (x, p.2)) p.1) =
        fun p ↦ fderiv ℝ φ p (EuclideanSpace.single i 1, 0) := funext fun p ↦ by
      have hcomp : HasFDerivAt (fun x ↦ φ (x, p.2))
          ((fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p.1 :=
        (hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.1
          (hasFDerivAt_id p.1 |>.prodMk (hasFDerivAt_const p.2 p.1))
      rw [partialDeriv_apply, hcomp.fderiv]; rfl
    simpa only [spatialGrad_apply, heq] using
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) =
        fun p ↦ fderiv ℝ φ p (0, 1) := funext fun p ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv
    rw [heq]; exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · intro p hp
    have hf0 : fderiv ℝ (fun x ↦ φ (x, p.2)) p.1 = 0 :=
      ((hasFDerivAt_const (0 : ℝ) p.1).congr_of_eventuallyEq
        ((continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp))).fderiv
    ext i; simp [spatialGrad_apply, partialDeriv_apply, hf0]
  · intro p hp
    exact ((hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp))).deriv

private lemma integrable_smul_of_compact_cutoff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hK : IsCompact K)
    {u : EuclideanSpace ℝ (Fin 3) × ℝ → F} (hu_K : IntegrableOn u K volume)
    {a : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (ha_cont : Continuous a)
    (ha_van : ∀ p ∉ K, a p = 0) :
    Integrable (fun p ↦ a p • u p) volume := by
  have ha_supp : HasCompactSupport a :=
    HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ by
      by_contra hn; exact hp (ha_van p hn)
  obtain ⟨M, hM⟩ := ha_supp.exists_bound_of_continuous ha_cont
  have hint_K : IntegrableOn (fun p ↦ a p • u p) K volume :=
    (hu_K.norm.mul_const (max M 0)).mono'
      (ha_cont.aestronglyMeasurable.smul hu_K.aestronglyMeasurable) (.of_forall fun p ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((hM p).trans (le_max_left M 0)) (norm_nonneg _))
  have hind : (fun p ↦ a p • u p) = K.indicator (fun p ↦ a p • u p) := by
    ext p; by_cases hp : p ∈ K
    · simp [hp]
    · simp [hp, ha_van p hp]
  rw [hind, integrable_indicator_iff hK.isClosed.measurableSet]; exact hint_K

private lemma integrable_spaceTime_to_euclid4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 3) × ℝ → F} (hu : Integrable u volume)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦ u (spaceTime3EquivEuclid4.symm y)) volume ∧
    ∀ g : ℝ → ℝ,
      (∫ y : EuclideanSpace ℝ (Fin 4),
          g (2 * π * ⟪y, ξ⟫_ℝ) • u (spaceTime3EquivEuclid4.symm y)) =
        ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
          g (2 * π * ⟪spaceTime3EquivEuclid4 p, ξ⟫_ℝ) • u p := by
  refine ⟨(measurePreserving_spaceTime3EquivEuclid4_symm.integrable_comp_emb
      spaceTime3EquivEuclid4.symm.toHomeomorph.measurableEmbedding).mpr hu, fun g ↦ ?_⟩
  have hcomp := measurePreserving_spaceTime3EquivEuclid4.integral_comp
    spaceTime3EquivEuclid4.toHomeomorph.measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin 4) ↦
      g (2 * π * ⟪y, ξ⟫_ℝ) • u (spaceTime3EquivEuclid4.symm y))
  simpa only [spaceTime3EquivEuclid4.symm_apply_apply] using hcomp.symm

/-- Fourier-side symbol identities for a cutoff `φ ∈ C_c^∞(Ω)` applied to a distributional
Gauss–Faraday solution `(B, E)`. -/
theorem fourier_gauss_faraday_identities
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hgf : IsDistGaussFaradayOn Ω B E)
    {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    let e := spaceTime3EquivEuclid4
    let b₄ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
      fun y ↦ realToComplex3 (φ (e.symm y) • B (e.symm y))
    let e₄ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
      fun y ↦ realToComplex3 (φ (e.symm y) • E (e.symm y))
    let g₄ : EuclideanSpace ℝ (Fin 4) → ℂ :=
      fun y ↦ (⟪spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1, B (e.symm y)⟫_ℝ : ℂ)
    let h₄ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
      fun y ↦ realToComplex3 (deriv (fun s ↦ φ ((e.symm y).1, s)) (e.symm y).2 • B (e.symm y) +
        crossVec3 (spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1) (E (e.symm y)))
    let k : EuclideanSpace ℝ (Fin 3) := (2 * π : ℝ) • (e.symm ξ).1
    let ω : ℝ := 2 * π * (e.symm ξ).2
    (Complex.I * ∑ i : Fin 3, (k i : ℂ) * 𝓕 b₄ ξ i = 𝓕 g₄ ξ) ∧
    (Complex.I • ((ω : ℂ) • 𝓕 b₄ ξ + crossC k (𝓕 e₄ ξ)) = 𝓕 h₄ ξ) := by
  intro e b₄ e₄ g₄ h₄ k ω
  let ξx : EuclideanSpace ℝ (Fin 3) := (e.symm ξ).1
  let ξt : ℝ := (e.symm ξ).2
  let θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ 2 * π * ⟪e p, ξ⟫_ℝ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hθ_sm : ContDiff ℝ (⊤ : ℕ∞) θ :=
    contDiff_const.mul ((innerSL ℝ ξ).contDiff.comp e.contDiff |> fun h ↦ by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm ξ] using h)
  have hcos_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ φ p * Real.cos (θ p)) :=
    hφ.mul (Real.contDiff_cos.comp hθ_sm)
  have hsin_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ φ p * Real.sin (θ p)) :=
    hφ.mul (Real.contDiff_sin.comp hθ_sm)
  have hcos_sub : tsupport (fun p ↦ φ p * Real.cos (θ p)) ⊆ Ω :=
    (tsupport_mul_subset_left (f := φ)).trans hφ_sub
  have hsin_sub : tsupport (fun p ↦ φ p * Real.sin (θ p)) ⊆ Ω :=
    (tsupport_mul_subset_left (f := φ)).trans hφ_sub
  obtain ⟨hdφx_cont, hdφt_cont, hdφx_van, hdφt_van⟩ :=
    continuous_and_vanish_grad_deriv_spaceTime hφ1
  have hB_K : IntegrableOn B (tsupport φ) volume :=
    (hgf.1.mono_set hφ_sub).integrableOn_isCompact hφ_supp
  have hE_K : IntegrableOn E (tsupport φ) volume :=
    (hgf.2.1.mono_set hφ_sub).integrableOn_isCompact hφ_supp
  have hb_int_st : Integrable (fun p ↦ φ p • B p) volume :=
    integrable_smul_of_compact_cutoff hφ_supp hB_K hφ1.continuous
      fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp
  have he_int_st : Integrable (fun p ↦ φ p • E p) volume :=
    integrable_smul_of_compact_cutoff hφ_supp hE_K hφ1.continuous
      fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp
  have hcoord_prod : ∀ (u : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IntegrableOn u (tsupport φ) volume → ∀ a b : Fin 3,
      Integrable (fun p ↦ spatialGrad (fun x ↦ φ (x, p.2)) p.1 a * u p b) volume := by
    intro u hu_K a b
    have h1 := integrable_smul_of_compact_cutoff hφ_supp
      ((EuclideanSpace.proj (𝕜 := ℝ) b).integrable_comp hu_K)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hdφx_cont)
      fun p hp ↦ by simp [hdφx_van p hp]
    simpa only [Function.comp_def, PiLp.proj_apply, smul_eq_mul] using h1
  have hg_int_st : Integrable (fun p ↦ ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ) volume := by
    have heq : (fun p ↦ ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ) =
        fun p ↦ ∑ i : Fin 3, spatialGrad (fun x ↦ φ (x, p.2)) p.1 i * B p i := by
      ext p; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [heq]; exact integrable_finsetSum _ fun i _ ↦ hcoord_prod B hB_K i i
  have hh_int_st : Integrable (fun p ↦ deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
      crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) volume := by
    have h1 := integrable_smul_of_compact_cutoff hφ_supp hB_K hdφt_cont hdφt_van
    have hsum : (fun p ↦ crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) =
        fun p ↦
          (spatialGrad (fun x ↦ φ (x, p.2)) p.1 1 * E p 2 -
            spatialGrad (fun x ↦ φ (x, p.2)) p.1 2 * E p 1) • EuclideanSpace.single 0 (1 : ℝ) +
          ((spatialGrad (fun x ↦ φ (x, p.2)) p.1 2 * E p 0 -
            spatialGrad (fun x ↦ φ (x, p.2)) p.1 0 * E p 2) • EuclideanSpace.single 1 (1 : ℝ) +
           (spatialGrad (fun x ↦ φ (x, p.2)) p.1 0 * E p 1 -
            spatialGrad (fun x ↦ φ (x, p.2)) p.1 1 * E p 0) • EuclideanSpace.single 2 (1 : ℝ)) := by
      ext p i; fin_cases i <;>
        simp [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
    exact h1.add (hsum ▸ (((hcoord_prod E hE_K 1 2).sub (hcoord_prod E hE_K 2 1)).smul_const _).add
      ((((hcoord_prod E hE_K 2 0).sub (hcoord_prod E hE_K 0 2)).smul_const _).add
        (((hcoord_prod E hE_K 0 1).sub (hcoord_prod E hE_K 1 0)).smul_const _)))
  have hb_int4 := (integrable_spaceTime_to_euclid4 hb_int_st ξ).1
  have he_int4 := (integrable_spaceTime_to_euclid4 he_int_st ξ).1
  have hg_int4 := (integrable_spaceTime_to_euclid4 hg_int_st ξ).1
  have hh_int4 := (integrable_spaceTime_to_euclid4 hh_int_st ξ).1
  have hbi_st : ∀ i : Fin 3, Integrable (fun p ↦ φ p * B p i) volume := fun i ↦ by
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hb_int_st
  have hei_st : ∀ i : Fin 3, Integrable (fun p ↦ φ p * E p i) volume := fun i ↦ by
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp he_int_st
  have hhi_st : ∀ j : Fin 3, Integrable (fun p ↦
      (deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
        crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j) volume := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hh_int_st
  have hb_coord : ∀ i : Fin 3, 𝓕 b₄ ξ i =
      ((∫ p, Real.cos (θ p) * (φ p * B p i) : ℝ) : ℂ) -
        ((∫ p, Real.sin (θ p) * (φ p * B p i) : ℝ) : ℂ) * Complex.I := fun i ↦ by
    rw [fourier_realToComplex_eq hb_int4 ξ i]
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      congrArg₂ (fun a b : ℝ ↦ (a : ℂ) - (b : ℂ) * Complex.I)
        ((integrable_spaceTime_to_euclid4 (hbi_st i) ξ).2 Real.cos)
        ((integrable_spaceTime_to_euclid4 (hbi_st i) ξ).2 Real.sin)
  have he_coord : ∀ i : Fin 3, 𝓕 e₄ ξ i =
      ((∫ p, Real.cos (θ p) * (φ p * E p i) : ℝ) : ℂ) -
        ((∫ p, Real.sin (θ p) * (φ p * E p i) : ℝ) : ℂ) * Complex.I := fun i ↦ by
    rw [fourier_realToComplex_eq he_int4 ξ i]
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      congrArg₂ (fun a b : ℝ ↦ (a : ℂ) - (b : ℂ) * Complex.I)
        ((integrable_spaceTime_to_euclid4 (hei_st i) ξ).2 Real.cos)
        ((integrable_spaceTime_to_euclid4 (hei_st i) ξ).2 Real.sin)
  have htrig_int : ∀ {u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}, Integrable u volume →
      Integrable (fun p ↦ Real.cos (θ p) * u p) volume ∧
      Integrable (fun p ↦ Real.sin (θ p) * u p) volume := fun hu ↦
    ⟨hu.norm.mono' ((Real.continuous_cos.comp hθ_sm.continuous).aestronglyMeasurable.mul
        hu.aestronglyMeasurable) (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)),
     hu.norm.mono' ((Real.continuous_sin.comp hθ_sm.continuous).aestronglyMeasurable.mul
        hu.aestronglyMeasurable) (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))⟩
  have hpart1 : Complex.I * ∑ i : Fin 3, (k i : ℂ) * 𝓕 b₄ ξ i = 𝓕 g₄ ξ := by
    have htest_g : ∀ (f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ Ω →
        ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
          ⟪B p, spatialGrad (fun x ↦ f (x, p.2)) p.1⟫_ℝ = 0 := fun f hf hf_s hf_sub ↦ by
      have h0 := hgf.2.2.1 f hf hf_s hf_sub
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
        rw [(continuous_and_vanish_grad_deriv_spaceTime (hf.of_le (by simp))).2.2.1 p
          (fun hm ↦ hp (hf_sub hm)), inner_zero_right])] at h0
    have hBξ_int : Integrable (fun p ↦ φ p * ⟪ξx, B p⟫_ℝ) volume := by
      simpa only [innerSL_apply_apply, real_inner_smul_right] using
        (innerSL ℝ ξx).integrable_comp hb_int_st
    have hgc_split : (∫ p, Real.cos (θ p) * ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ) =
        2 * π * ∫ p, Real.sin (θ p) * (φ p * ⟪ξx, B p⟫_ℝ) := by
      have h0 := htest_g _ hcos_sm hφ_supp.mul_right hcos_sub
      have heq : (fun p ↦ ⟪B p, spatialGrad (fun x ↦ φ (x, p.2) * Real.cos (θ (x, p.2))) p.1⟫_ℝ) =
          fun p ↦ Real.cos (θ p) * ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ -
            2 * π * (Real.sin (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) := by
        ext p; rw [(partialDeriv_phase_cos_sin φ hφ1 ξ p).1, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm (B p), real_inner_comm (B p)]; ring
      rw [heq, integral_sub (htrig_int hg_int_st).1 ((htrig_int hBξ_int).2.const_mul (2 * π)),
        integral_const_mul] at h0; linarith
    have hgs_split : (∫ p, Real.sin (θ p) * ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ) =
        -(2 * π * ∫ p, Real.cos (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) := by
      have h0 := htest_g _ hsin_sm hφ_supp.mul_right hsin_sub
      have heq : (fun p ↦ ⟪B p, spatialGrad (fun x ↦ φ (x, p.2) * Real.sin (θ (x, p.2))) p.1⟫_ℝ) =
          fun p ↦ Real.sin (θ p) * ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ +
            2 * π * (Real.cos (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) := by
        ext p; rw [(partialDeriv_phase_cos_sin φ hφ1 ξ p).2.1, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_comm (B p),
          real_inner_comm (B p)]; ring
      rw [heq, integral_add (htrig_int hg_int_st).2 ((htrig_int hBξ_int).1.const_mul (2 * π)),
        integral_const_mul] at h0; linarith
    have hhg_cos : (∫ y : EuclideanSpace ℝ (Fin 4), Real.cos (2 * π * ⟪y, ξ⟫_ℝ) *
          ⟪spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1, B (e.symm y)⟫_ℝ) =
        ∫ p, Real.cos (θ p) * ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ :=
      (integrable_spaceTime_to_euclid4 hg_int_st ξ).2 Real.cos
    have hhg_sin : (∫ y : EuclideanSpace ℝ (Fin 4), Real.sin (2 * π * ⟪y, ξ⟫_ℝ) *
          ⟪spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1, B (e.symm y)⟫_ℝ) =
        ∫ p, Real.sin (θ p) * ⟪spatialGrad (fun x ↦ φ (x, p.2)) p.1, B p⟫_ℝ :=
      (integrable_spaceTime_to_euclid4 hg_int_st ξ).2 Real.sin
    rw [fourier_scalar_real_eq hg_int4 ξ, hhg_cos, hhg_sin, hgc_split, hgs_split]
    have hBξ_cos : (∫ p, Real.cos (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) =
        ∑ i : Fin 3, ξx i * ∫ p, Real.cos (θ p) * (φ p * B p i) := by
      have hexp : (fun p ↦ Real.cos (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) =
          fun p ↦ ∑ i : Fin 3, ξx i * (Real.cos (θ p) * (φ p * B p i)) := by
        ext p; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, integral_finsetSum _ fun i _ ↦ (htrig_int (hbi_st i)).1.const_mul (ξx i)]
      simp_rw [integral_const_mul]
    have hBξ_sin : (∫ p, Real.sin (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) =
        ∑ i : Fin 3, ξx i * ∫ p, Real.sin (θ p) * (φ p * B p i) := by
      have hexp : (fun p ↦ Real.sin (θ p) * (φ p * ⟪ξx, B p⟫_ℝ)) =
          fun p ↦ ∑ i : Fin 3, ξx i * (Real.sin (θ p) * (φ p * B p i)) := by
        ext p; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, integral_finsetSum _ fun i _ ↦ (htrig_int (hbi_st i)).2.const_mul (ξx i)]
      simp_rw [integral_const_mul]
    rw [hBξ_cos, hBξ_sin]; simp_rw [hb_coord, k, PiLp.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp [Fin.sum_univ_three] <;> ring
  have hpart2 : Complex.I • ((ω : ℂ) • 𝓕 b₄ ξ + crossC k (𝓕 e₄ ξ)) = 𝓕 h₄ ξ := by
    have htest_faraday : ∀ (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ Ω →
        ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
          (B p j * deriv (fun s ↦ f (p.1, s)) p.2 +
            ⟪E p, crossVec3 (EuclideanSpace.single j 1)
              (spatialGrad (fun x ↦ f (x, p.2)) p.1)⟫_ℝ) = 0 := by
      intro j f hf hf_supp hf_sub
      let Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun p ↦ f p • EuclideanSpace.single j (1 : ℝ)
      have hΨ_sub : tsupport Ψ ⊆ Ω :=
        (closure_minimal (s := Function.support Ψ)
          (fun p hp ↦ subset_tsupport f fun h0 ↦ hp (by simp [Ψ, h0]))
          (isClosed_tsupport f)).trans hf_sub
      have h0 := hgf.2.2.2 Ψ (hf.smul contDiff_const) hf_supp.smul_right hΨ_sub
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
        have hnot : p ∉ tsupport Ψ := fun hm ↦ hp (hΨ_sub hm)
        have hd0 : deriv (fun s ↦ Ψ (p.1, s)) p.2 = 0 :=
          ((hasDerivAt_const p.2 (0 : EuclideanSpace ℝ (Fin 3))).congr_of_eventuallyEq
            ((continuous_const.prodMk continuous_id).continuousAt.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot))).deriv
        have hc0 : spatialCurl (fun x ↦ Ψ (x, p.2)) p.1 = 0 := by
          have hnhds : (fun x ↦ Ψ (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnot)
          have h0i : ∀ i : Fin 3, fderiv ℝ (fun x ↦ Ψ (x, p.2) i) p.1 = 0 := fun i ↦
            ((hasFDerivAt_const (0 : ℝ) p.1).congr_of_eventuallyEq
              (hnhds.mono fun x hx ↦ by simp [hx])).fderiv
          ext i; fin_cases i <;>
            simp [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
              partialDeriv_apply, h0i]
        simp [hd0, hc0])] at h0
      refine Eq.trans ?_ h0; congr 1; ext p
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
      have hft : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 :=
        (hf1.differentiable one_ne_zero p).comp p.2
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
      have hfx : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
        (hf1.differentiable one_ne_zero p).comp p.1
          (differentiableAt_id.prodMk (differentiableAt_const p.2))
      have hdt_Ψ : deriv (fun s ↦ Ψ (p.1, s)) p.2 =
          deriv (fun s ↦ f (p.1, s)) p.2 • EuclideanSpace.single j 1 :=
        (hft.hasDerivAt.smul_const (EuclideanSpace.single j (1 : ℝ))).deriv
      have hcurl_Ψ : spatialCurl (fun x ↦ Ψ (x, p.2)) p.1 =
          crossVec3 (spatialGrad (fun x ↦ f (x, p.2)) p.1) (EuclideanSpace.single j 1) := by
        simpa [Ψ] using
          spatialCurl_smul hfx (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
      rw [hdt_Ψ, hcurl_Ψ, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial, crossVec3_comm (spatialGrad _ _), inner_neg_right, sub_neg_eq_add, mul_comm]
    have htriple : ∀ (u v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
        ⟪u, crossVec3 (EuclideanSpace.single j 1) v⟫_ℝ = crossVec3 v u j := fun u v j ↦ by
      fin_cases j <;>
        simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
          crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two, PiLp.single_apply,
          Fin.isValue] <;> norm_num <;> ring
    have hsplit_lin : ∀ (t : ℝ → ℝ), Continuous t → (∀ s, |t s| ≤ 1) →
        ∀ (a b c : Fin 3),
        (∫ p, t (θ p) * (ξt * (φ p * B p a) + (ξx b * (φ p * E p c) - ξx c * (φ p * E p b)))) =
          ξt * (∫ p, t (θ p) * (φ p * B p a)) +
            (ξx b * (∫ p, t (θ p) * (φ p * E p c)) - ξx c * (∫ p, t (θ p) * (φ p * E p b))) := by
      intro t ht_c ht_b a b c
      have hmt : ∀ {u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}, Integrable u volume →
          Integrable (fun p ↦ t (θ p) * u p) volume := fun hu ↦
        hu.norm.mono' ((ht_c.comp hθ_sm.continuous).aestronglyMeasurable.mul
            hu.aestronglyMeasurable) (.of_forall fun p ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (abs_nonneg _) (ht_b _))
      have heq : (fun p ↦ t (θ p) *
          (ξt * (φ p * B p a) + (ξx b * (φ p * E p c) - ξx c * (φ p * E p b)))) =
          fun p ↦ ξt * (t (θ p) * (φ p * B p a)) +
            (ξx b * (t (θ p) * (φ p * E p c)) - ξx c * (t (θ p) * (φ p * E p b))) := by
        ext p; ring
      have hsub_i : Integrable (fun p ↦ ξx b * (t (θ p) * (φ p * E p c)) -
          ξx c * (t (θ p) * (φ p * E p b))) volume :=
        ((hmt (hei_st c)).const_mul (ξx b)).sub ((hmt (hei_st b)).const_mul (ξx c))
      rw [heq, integral_add ((hmt (hbi_st a)).const_mul ξt) hsub_i,
        integral_sub ((hmt (hei_st c)).const_mul (ξx b)) ((hmt (hei_st b)).const_mul (ξx c)),
        integral_const_mul, integral_const_mul, integral_const_mul]
    ext j
    have hterm2_int : Integrable
        (fun p ↦ ξt * (φ p * B p j) + crossVec3 ξx (φ p • E p) j) volume := by
      have hcr : Integrable (fun p ↦ crossVec3 ξx (φ p • E p) j) volume := by
        fin_cases j
        · have hsub : Integrable (fun p ↦ ξx 1 * (φ p * E p 2) - ξx 2 * (φ p * E p 1)) volume :=
            ((hei_st 2).const_mul (ξx 1)).sub ((hei_st 1).const_mul (ξx 2))
          exact hsub
        · have hsub : Integrable (fun p ↦ ξx 2 * (φ p * E p 0) - ξx 0 * (φ p * E p 2)) volume :=
            ((hei_st 0).const_mul (ξx 2)).sub ((hei_st 2).const_mul (ξx 0))
          exact hsub
        · have hsub : Integrable (fun p ↦ ξx 0 * (φ p * E p 1) - ξx 1 * (φ p * E p 0)) volume :=
            ((hei_st 1).const_mul (ξx 0)).sub ((hei_st 0).const_mul (ξx 1))
          exact hsub
      exact ((hbi_st j).const_mul ξt).add hcr
    have hstep_cos : (∫ p, Real.cos (θ p) * ((deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
          crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j)) =
        2 * π * ∫ p, Real.sin (θ p) * (ξt * (φ p * B p j) + crossVec3 ξx (φ p • E p) j) := by
      have h0 := htest_faraday j _ hcos_sm hφ_supp.mul_right hcos_sub
      have hrew : (fun p ↦ B p j * deriv (fun s ↦ φ (p.1, s) * Real.cos (θ (p.1, s))) p.2 +
          ⟪E p, crossVec3 (EuclideanSpace.single j 1)
            (spatialGrad (fun x ↦ φ (x, p.2) * Real.cos (θ (x, p.2))) p.1)⟫_ℝ) =
          fun p ↦ Real.cos (θ p) * ((deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
            crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j) -
            2 * π * (Real.sin (θ p) * (ξt * (φ p * B p j) + crossVec3 ξx (φ p • E p) j)) := by
        ext p
        rw [(partialDeriv_phase_cos_sin φ hφ1 ξ p).2.2.1, (partialDeriv_phase_cos_sin φ hφ1 ξ p).1,
          htriple, crossVec3_sub_left, crossVec3_smul_left, crossVec3_smul_left,
          crossVec3_smul_right]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hrew, integral_sub (htrig_int (hhi_st j)).1 ((htrig_int hterm2_int).2.const_mul (2 * π)),
        integral_const_mul] at h0; linarith
    have hstep_sin : (∫ p, Real.sin (θ p) * ((deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
          crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j)) =
        -(2 * π * ∫ p, Real.cos (θ p) * (ξt * (φ p * B p j) + crossVec3 ξx (φ p • E p) j)) := by
      have h0 := htest_faraday j _ hsin_sm hφ_supp.mul_right hsin_sub
      have hrew : (fun p ↦ B p j * deriv (fun s ↦ φ (p.1, s) * Real.sin (θ (p.1, s))) p.2 +
          ⟪E p, crossVec3 (EuclideanSpace.single j 1)
            (spatialGrad (fun x ↦ φ (x, p.2) * Real.sin (θ (x, p.2))) p.1)⟫_ℝ) =
          fun p ↦ Real.sin (θ p) * ((deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
            crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j) +
            2 * π * (Real.cos (θ p) * (ξt * (φ p * B p j) + crossVec3 ξx (φ p • E p) j)) := by
        ext p
        rw [(partialDeriv_phase_cos_sin φ hφ1 ξ p).2.2.2,
          (partialDeriv_phase_cos_sin φ hφ1 ξ p).2.1, htriple, crossVec3_add_left,
          crossVec3_smul_left, crossVec3_smul_left, crossVec3_smul_right]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hrew, integral_add (htrig_int (hhi_st j)).2 ((htrig_int hterm2_int).1.const_mul (2 * π)),
        integral_const_mul] at h0; linarith
    have hrhs_j : 𝓕 h₄ ξ j =
        ((∫ p, Real.cos (θ p) * ((deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
          crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j) : ℝ) : ℂ) -
        ((∫ p, Real.sin (θ p) * ((deriv (fun s ↦ φ (p.1, s)) p.2 • B p +
          crossVec3 (spatialGrad (fun x ↦ φ (x, p.2)) p.1) (E p)) j) : ℝ) : ℂ) * Complex.I := by
      rw [fourier_realToComplex_eq hh_int4 ξ j]
      exact congrArg₂ (fun a b : ℝ ↦ (a : ℂ) - (b : ℂ) * Complex.I)
        ((integrable_spaceTime_to_euclid4 (hhi_st j) ξ).2 Real.cos)
        ((integrable_spaceTime_to_euclid4 (hhi_st j) ξ).2 Real.sin)
    rw [hrhs_j, hstep_cos, hstep_sin]
    fin_cases j
    · change (Complex.I • ((ω : ℂ) • 𝓕 b₄ ξ + crossC k (𝓕 e₄ ξ))) 0 =
        ((2 * π * ∫ p, Real.sin (θ p) *
            (ξt * (φ p * B p 0) + crossVec3 ξx (φ p • E p) 0) : ℝ) : ℂ) -
        ((-(2 * π * ∫ p, Real.cos (θ p) *
            (ξt * (φ p * B p 0) + crossVec3 ξx (φ p • E p) 0)) : ℝ) : ℂ) * Complex.I
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, crossC_apply_zero,
        crossVec3_apply_zero, hsplit_lin Real.cos Real.continuous_cos Real.abs_cos_le_one 0 1 2,
        hsplit_lin Real.sin Real.continuous_sin Real.abs_sin_le_one 0 1 2, hb_coord, he_coord, k, ω]
      apply Complex.ext <;> simp [ξx, ξt] <;> ring
    · change (Complex.I • ((ω : ℂ) • 𝓕 b₄ ξ + crossC k (𝓕 e₄ ξ))) 1 =
        ((2 * π * ∫ p, Real.sin (θ p) *
            (ξt * (φ p * B p 1) + crossVec3 ξx (φ p • E p) 1) : ℝ) : ℂ) -
        ((-(2 * π * ∫ p, Real.cos (θ p) *
            (ξt * (φ p * B p 1) + crossVec3 ξx (φ p • E p) 1)) : ℝ) : ℂ) * Complex.I
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, crossC_apply_one,
        crossVec3_apply_one, hsplit_lin Real.cos Real.continuous_cos Real.abs_cos_le_one 1 2 0,
        hsplit_lin Real.sin Real.continuous_sin Real.abs_sin_le_one 1 2 0, hb_coord, he_coord, k, ω]
      apply Complex.ext <;> simp [ξx, ξt] <;> ring
    · change (Complex.I • ((ω : ℂ) • 𝓕 b₄ ξ + crossC k (𝓕 e₄ ξ))) 2 =
        ((2 * π * ∫ p, Real.sin (θ p) *
            (ξt * (φ p * B p 2) + crossVec3 ξx (φ p • E p) 2) : ℝ) : ℂ) -
        ((-(2 * π * ∫ p, Real.cos (θ p) *
            (ξt * (φ p * B p 2) + crossVec3 ξx (φ p • E p) 2)) : ℝ) : ℂ) * Complex.I
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, crossC_apply_two,
        crossVec3_apply_two, hsplit_lin Real.cos Real.continuous_cos Real.abs_cos_le_one 2 0 1,
        hsplit_lin Real.sin Real.continuous_sin Real.abs_sin_le_one 2 0 1, hb_coord, he_coord, k, ω]
      apply Complex.ext <;> simp [ξx, ξt] <;> ring
  exact ⟨hpart1, hpart2⟩

private lemma tendsto_vec3C_zero_of_coords {f : ℕ → EuclideanSpace ℂ (Fin 3)}
    (h : ∀ j : Fin 3, Tendsto (fun n ↦ f n j) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hpi : Tendsto (fun n ↦ WithLp.ofLp (f n)) atTop (𝓝 0) := tendsto_pi_nhds.mpr h
  have hcont := ((WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv.continuous
    |>.tendsto 0).comp hpi
  have heq : (⇑(WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv ∘
      fun n ↦ WithLp.ofLp (f n)) = f := funext fun _ ↦ rfl
  rwa [heq, map_zero] at hcont

/-- Compactly supported smooth modulation of a weakly-$*$ null sequence has Fourier transform
converging pointwise to `0`. -/
theorem tendsto_fourier_smul_of_weakStar_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {u : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : TendstoWeakStarLInf Ω u (fun _ ↦ 0))
    {a : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (ha_c : Continuous a)
    (ha_s : HasCompactSupport a) (ha_sub : tsupport a ⊆ Ω)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun n ↦ 𝓕 (fun y ↦ realToComplex3 (a (spaceTime3EquivEuclid4.symm y) •
      u n (spaceTime3EquivEuclid4.symm y))) ξ) atTop (𝓝 0) := by
  let e := spaceTime3EquivEuclid4
  let θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ 2 * π * ⟪e p, ξ⟫_ℝ
  have hθ_c : Continuous θ :=
    continuous_const.mul ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 4))).continuous₂.comp
      (e.continuous.prodMk continuous_const))
  refine tendsto_vec3C_zero_of_coords fun j ↦ ?_
  have ha_van : ∀ p ∉ Ω, a p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hp (ha_sub hm)
  have htrig_tend : ∀ (t : ℝ → ℝ) (ht_c : Continuous t),
      Tendsto (fun n ↦ ∫ y : EuclideanSpace ℝ (Fin 4),
        t (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j)) atTop (𝓝 0) := by
    intro t ht_c
    have htest_int : IntegrableOn (fun p ↦ t (θ p) * a p) Ω volume :=
      ((ht_c.comp hθ_c).mul ha_c |>.integrable_of_hasCompactSupport ha_s.mul_left).integrableOn
    have hws := (hu.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) j)).2.2.2 _ htest_int
    have hrew : ∀ n, (∫ y : EuclideanSpace ℝ (Fin 4),
          t (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j)) =
        ∫ p in Ω, (t (θ p) * a p) • (EuclideanSpace.proj (𝕜 := ℝ) j (u n p)) := fun n ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by simp [ha_van p hp])]
      have hcomp := measurePreserving_spaceTime3EquivEuclid4.integral_comp
        e.toHomeomorph.measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin 4) ↦
          t (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j))
      rw [← hcomp]; congr 1; ext p; simp [θ, e, mul_assoc]
    simp_rw [hrew]; simpa using hws
  have hu_int4 : ∀ n, Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      a (e.symm y) • u n (e.symm y)) volume := fun n ↦ by
    have hst : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ a p • u n p) volume := by
      have hK_int : IntegrableOn (u n) (tsupport a) volume := by
        obtain ⟨M, hM⟩ := hu.2.2.1
        have hle : volume.restrict (tsupport a) ≤ volume.restrict Ω :=
          Measure.restrict_mono ha_sub le_rfl
        have _ : IsFiniteMeasure (volume.restrict (tsupport a)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact ha_s.measure_lt_top⟩
        exact (integrable_const M).mono' ((hu.1 n).mono_measure hle)
          ((hM n).filter_mono (ae_mono hle))
      exact integrable_smul_of_compact_cutoff ha_s hK_int ha_c
        fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp
    exact (measurePreserving_spaceTime3EquivEuclid4_symm.integrable_comp_emb
      e.symm.toHomeomorph.measurableEmbedding).mpr hst
  have heq : ∀ n, 𝓕 (fun y ↦ realToComplex3 (a (e.symm y) • u n (e.symm y))) ξ j =
      ((∫ y : EuclideanSpace ℝ (Fin 4),
          Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j) : ℝ) : ℂ) -
      ((∫ y : EuclideanSpace ℝ (Fin 4),
          Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j) : ℝ) : ℂ) *
        Complex.I := fun n ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul] using fourier_realToComplex_eq (hu_int4 n) ξ j
  have h1 : Tendsto (fun n ↦ ((∫ y : EuclideanSpace ℝ (Fin 4),
      Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have ht := (Complex.continuous_ofReal.tendsto 0).comp (htrig_tend Real.cos Real.continuous_cos)
    rw [Complex.ofReal_zero] at ht; exact ht
  have h2 : Tendsto (fun n ↦ ((∫ y : EuclideanSpace ℝ (Fin 4),
      Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (a (e.symm y) * u n (e.symm y) j) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 0) := by
    have ht := ((Complex.continuous_ofReal.tendsto 0).comp
      (htrig_tend Real.sin Real.continuous_sin)).mul_const Complex.I
    rw [Complex.ofReal_zero, zero_mul] at ht; exact ht
  have h12 := h1.sub h2
  rw [sub_zero] at h12
  exact h12.congr fun n ↦ (heq n).symm

/-- Integrability and $L^2$ norm bound for a strongly measurable function supported in a
finite-measure set `S ⊆ ℝ⁴`. -/
theorem integrable_and_l2_of_compact_bound {F : Type*} [NormedAddCommGroup F]
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hS_meas : MeasurableSet S) (hS_fin : volume S < ⊤)
    {u : EuclideanSpace ℝ (Fin 4) → F} {C : ℝ} (hu_sm : StronglyMeasurable u)
    (hu_supp : ∀ y ∉ S, u y = 0) (hu_bd : ∀ y, ‖u y‖ ≤ C) :
    Integrable u volume ∧ Integrable (fun y ↦ ‖u y‖ ^ 2) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 4), ‖u y‖ ^ 2 ≤
        (max C 0 * Real.sqrt (volume.real S)) ^ 2 := by
  have hC' : ∀ y, ‖u y‖ ≤ max C 0 := fun y ↦ (hu_bd y).trans (le_max_left C 0)
  have hind1 : u = S.indicator u := by
    ext y; by_cases hy : y ∈ S
    · simp [hy]
    · simp [hy, hu_supp y hy]
  have hint1 : Integrable u volume := by
    rw [hind1, integrable_indicator_iff hS_meas]
    exact (integrableOn_const (C := max C 0) hS_fin.ne).mono' hu_sm.aestronglyMeasurable
      (.of_forall hC')
  have hind2 : (fun y ↦ ‖u y‖ ^ 2) = S.indicator (fun y ↦ ‖u y‖ ^ 2) := by
    ext y; by_cases hy : y ∈ S
    · simp [hy]
    · simp [hy, hu_supp y hy]
  have hint2 : Integrable (fun y ↦ ‖u y‖ ^ 2) volume := by
    rw [hind2, integrable_indicator_iff hS_meas]
    exact (integrableOn_const (C := (max C 0) ^ 2) hS_fin.ne).mono'
      (hu_sm.norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC' y) 2)
  refine ⟨hint1, hint2, ?_⟩
  rw [hind2, integral_indicator hS_meas]
  calc ∫ y in S, ‖u y‖ ^ 2
      ≤ ∫ _ in S, (max C 0) ^ 2 := setIntegral_mono_on hint2.integrableOn
          (integrableOn_const hS_fin.ne) hS_meas fun y _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hC' y) 2
    _ = volume.real S * (max C 0) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ = (max C 0 * Real.sqrt (volume.real S)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by rw [Measure.real]; exact ENNReal.toReal_nonneg)]; ring

/-- Pointwise Fourier convergence to `0` for the commutator terms `g_n = ∇_x φ · B_n` and
`h_n = ∂_t φ B_n + ∇_x φ × E_n` associated with weakly-$*$ null bounded sequences. -/
theorem tendsto_fourier_g4_and_h4_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B' E' : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB'_ws : TendstoWeakStarLInf Ω B' (fun _ ↦ 0))
    (hE'_ws : TendstoWeakStarLInf Ω E' (fun _ ↦ 0))
    {MB ME : ℝ} (hB'_sm : ∀ n, StronglyMeasurable (B' n))
    (hE'_sm : ∀ n, StronglyMeasurable (E' n))
    (hB'_bdd : ∀ n p, ‖B' n p‖ ≤ MB) (hE'_bdd : ∀ n p, ‖E' n p‖ ≤ ME)
    {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hφ1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    let e := spaceTime3EquivEuclid4
    let g₄ : ℕ → EuclideanSpace ℝ (Fin 4) → ℂ :=
      fun n y ↦ (⟪spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1, B' n (e.symm y)⟫_ℝ : ℂ)
    let h₄ : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) :=
      fun n y ↦ realToComplex3 (deriv (fun s ↦ φ ((e.symm y).1, s)) (e.symm y).2 • B' n (e.symm y) +
        crossVec3 (spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1) (E' n (e.symm y)))
    Tendsto (fun n ↦ 𝓕 (g₄ n) ξ) atTop (𝓝 0) ∧ Tendsto (fun n ↦ 𝓕 (h₄ n) ξ) atTop (𝓝 0) := by
  intro e g₄ h₄
  let S : Set (EuclideanSpace ℝ (Fin 4)) := e '' tsupport φ
  have hS_cpt : IsCompact S := hφ_supp.image e.continuous
  have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
  have hS_fin : volume S < ⊤ := hS_cpt.measure_lt_top
  have hS_iff : ∀ y ∉ S, e.symm y ∉ tsupport φ := fun y hy hm ↦
    hy ⟨e.symm y, hm, e.apply_symm_apply y⟩
  let dφx : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ spatialGrad (fun x ↦ φ (x, p.2)) p.1
  let dφt : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (p.1, s)) p.2
  obtain ⟨hdφx_cont, hdφt_cont, hdφx_van, hdφt_van⟩ :=
    continuous_and_vanish_grad_deriv_spaceTime hφ1
  have hdφx_supp : HasCompactSupport dφx :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hn; exact hp (hdφx_van p hn)
  have hdφt_supp : HasCompactSupport dφt :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun p hp ↦ by
      by_contra hn; exact hp (hdφt_van p hn)
  have hdφx_sub : tsupport dφx ⊆ Ω :=
    (closure_minimal (fun p hp ↦ by by_contra hn; exact hp (hdφx_van p hn))
      (isClosed_tsupport φ)).trans hφ_sub
  have hdφt_sub : tsupport dφt ⊆ Ω :=
    (closure_minimal (fun p hp ↦ by by_contra hn; exact hp (hdφt_van p hn))
      (isClosed_tsupport φ)).trans hφ_sub
  obtain ⟨Cdx₀, hCdx₀⟩ := hdφx_supp.exists_bound_of_continuous hdφx_cont
  obtain ⟨Cdt₀, hCdt₀⟩ := hdφt_supp.exists_bound_of_continuous hdφt_cont
  let Cdx := max Cdx₀ 0; let Cdt := max Cdt₀ 0
  have hCdx : ∀ p, ‖dφx p‖ ≤ Cdx := fun p ↦ (hCdx₀ p).trans (le_max_left _ _)
  have hCdt : ∀ p, |dφt p| ≤ Cdt := fun p ↦ (Real.norm_eq_abs _ ▸ hCdt₀ p).trans (le_max_left _ _)
  have hdφx_coord_supp : ∀ i : Fin 3,
      HasCompactSupport (fun p ↦ dφx p i) ∧ tsupport (fun p ↦ dφx p i) ⊆ Ω := fun i ↦
    ⟨hdφx_supp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)),
      (closure_minimal (s := Function.support (fun p ↦ dφx p i))
        (fun p hp ↦ subset_tsupport dφx fun h0 ↦ hp (by simp [h0]))
        (isClosed_tsupport dφx)).trans hdφx_sub⟩
  constructor
  · have hterm : ∀ i : Fin 3, Tendsto (fun n ↦
        𝓕 (fun y ↦ realToComplex3 (dφx (e.symm y) i • B' n (e.symm y))) ξ i) atTop (𝓝 0) :=
      fun i ↦ by
        have ht := tendsto_fourier_smul_of_weakStar_zero hB'_ws
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hdφx_cont)
          (hdφx_coord_supp i).1 (hdφx_coord_supp i).2 ξ
        have hcomp := ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto 0).comp ht
        simpa only [Function.comp_def, PiLp.proj_apply, map_zero] using hcomp
    have hsum_eq : ∀ n, 𝓕 (g₄ n) ξ = ∑ i : Fin 3,
        𝓕 (fun y ↦ realToComplex3 (dφx (e.symm y) i • B' n (e.symm y))) ξ i := fun n ↦ by
      have hg_int_r : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          ⟪dφx (e.symm y), B' n (e.symm y)⟫_ℝ) volume :=
        (integrable_and_l2_of_compact_bound hS_meas hS_fin (C := Cdx * max MB 0)
          ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous₂.comp_stronglyMeasurable
            ((hdφx_cont.comp e.symm.continuous).stronglyMeasurable.prodMk
              ((hB'_sm n).comp_measurable e.symm.continuous.measurable)))
          (fun y hy ↦ by
            change ⟪spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1, B' n (e.symm y)⟫_ℝ = 0
            rw [hdφx_van _ (hS_iff y hy), inner_zero_left])
          (fun y ↦ (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hCdx _) ((hB'_bdd n _).trans (le_max_left _ _)) (norm_nonneg _)
              (le_max_right _ _)))).1
      have hci_int : ∀ i : Fin 3, Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          dφx (e.symm y) i • B' n (e.symm y)) volume := fun i ↦
        (integrable_and_l2_of_compact_bound hS_meas hS_fin (C := Cdx * max MB 0)
          (u := fun y ↦ dφx (e.symm y) i • B' n (e.symm y))
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (hdφx_cont.comp e.symm.continuous)).stronglyMeasurable.smul
            ((hB'_sm n).comp_measurable e.symm.continuous.measurable))
          (fun y hy ↦ by
            change spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1 i • B' n (e.symm y) = 0
            rw [hdφx_van _ (hS_iff y hy)]; simp)
          (fun y ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((PiLp.norm_apply_le _ i).trans (hCdx _))
              ((hB'_bdd n _).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))).1
      rw [fourier_scalar_real_eq hg_int_r ξ]
      simp_rw [fun i ↦ fourier_realToComplex_eq (hci_int i) ξ i, PiLp.smul_apply, smul_eq_mul]
      have hbi : ∀ i : Fin 3, Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          dφx (e.symm y) i * B' n (e.symm y) i) volume := fun i ↦ by
        simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hci_int i)
      have hcos_s : (∫ y : EuclideanSpace ℝ (Fin 4),
            Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * ⟪dφx (e.symm y), B' n (e.symm y)⟫_ℝ) =
          ∑ i : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 4), Real.cos (2 * π * ⟪y, ξ⟫_ℝ) *
            (dφx (e.symm y) i * B' n (e.symm y) i) := by
        rw [← integral_finsetSum _ fun i _ ↦ (integrable_trig_mul (hbi i) ξ).1]
        congr 1; ext y
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsin_s : (∫ y : EuclideanSpace ℝ (Fin 4),
            Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * ⟪dφx (e.symm y), B' n (e.symm y)⟫_ℝ) =
          ∑ i : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 4), Real.sin (2 * π * ⟪y, ξ⟫_ℝ) *
            (dφx (e.symm y) i * B' n (e.symm y) i) := by
        rw [← integral_finsetSum _ fun i _ ↦ (integrable_trig_mul (hbi i) ξ).2]
        congr 1; ext y
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcos_s, hsin_s]; push_cast; simp [Finset.sum_sub_distrib, Finset.sum_mul]
    simp_rw [hsum_eq]; simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  · have htB := tendsto_fourier_smul_of_weakStar_zero hB'_ws hdφt_cont hdφt_supp hdφt_sub ξ
    have htE : ∀ a : Fin 3, Tendsto (fun n ↦
        𝓕 (fun y ↦ realToComplex3 (dφx (e.symm y) a • E' n (e.symm y))) ξ) atTop (𝓝 0) := fun a ↦
      tendsto_fourier_smul_of_weakStar_zero hE'_ws
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hdφx_cont)
        (hdφx_coord_supp a).1 (hdφx_coord_supp a).2 ξ
    have hcross_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        crossVec3 p.1 p.2) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ ?_)
      have hp1 : ∀ j : Fin 3, Continuous
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 j) :=
        fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
      have hp2 : ∀ j : Fin 3, Continuous
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
        fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
      fin_cases i
      · exact ((hp1 1).mul (hp2 2)).sub ((hp1 2).mul (hp2 1))
      · exact ((hp1 2).mul (hp2 0)).sub ((hp1 0).mul (hp2 2))
      · exact ((hp1 0).mul (hp2 1)).sub ((hp1 1).mul (hp2 0))
    refine tendsto_vec3C_zero_of_coords fun j ↦ ?_
    have hh_int : ∀ n, Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        dφt (e.symm y) • B' n (e.symm y) + crossVec3 (dφx (e.symm y)) (E' n (e.symm y))) volume :=
      fun n ↦ (integrable_and_l2_of_compact_bound hS_meas hS_fin
        (u := fun y ↦ dφt (e.symm y) • B' n (e.symm y) +
          crossVec3 (dφx (e.symm y)) (E' n (e.symm y)))
        (C := Cdt * max MB 0 + Cdx * max ME 0)
        (((hdφt_cont.comp e.symm.continuous).stronglyMeasurable.smul
            ((hB'_sm n).comp_measurable e.symm.continuous.measurable)).add
          (hcross_cont.comp_stronglyMeasurable
            ((hdφx_cont.comp e.symm.continuous).stronglyMeasurable.prodMk
              ((hE'_sm n).comp_measurable e.symm.continuous.measurable))))
        (fun y hy ↦ by
          change deriv (fun s ↦ φ ((e.symm y).1, s)) (e.symm y).2 • B' n (e.symm y) +
            crossVec3 (spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1) (E' n (e.symm y)) = 0
          rw [hdφt_van _ (hS_iff y hy), hdφx_van _ (hS_iff y hy)]; simp)
        (fun y ↦ by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hCdt _) ((hB'_bdd n _).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _)
          · exact (norm_crossVec3_le _ _).trans (mul_le_mul (hCdx _)
              ((hE'_bdd n _).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)))).1
    have hB_i : ∀ n, Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        dφt (e.symm y) • B' n (e.symm y)) volume := fun n ↦
      (integrable_and_l2_of_compact_bound hS_meas hS_fin (C := Cdt * max MB 0)
        (u := fun y ↦ dφt (e.symm y) • B' n (e.symm y))
        ((hdφt_cont.comp e.symm.continuous).stronglyMeasurable.smul
          ((hB'_sm n).comp_measurable e.symm.continuous.measurable))
        (fun y hy ↦ by
          change deriv (fun s ↦ φ ((e.symm y).1, s)) (e.symm y).2 • B' n (e.symm y) = 0
          rw [hdφt_van _ (hS_iff y hy)]; simp)
        (fun y ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hCdt _) ((hB'_bdd n _).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))).1
    have hE_i : ∀ (n : ℕ) (a : Fin 3), Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        dφx (e.symm y) a • E' n (e.symm y)) volume := fun n a ↦
      (integrable_and_l2_of_compact_bound hS_meas hS_fin (C := Cdx * max ME 0)
        (u := fun y ↦ dφx (e.symm y) a • E' n (e.symm y))
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
          (hdφx_cont.comp e.symm.continuous)).stronglyMeasurable.smul
          ((hE'_sm n).comp_measurable e.symm.continuous.measurable))
        (fun y hy ↦ by
          change spatialGrad (fun x ↦ φ (x, (e.symm y).2)) (e.symm y).1 a • E' n (e.symm y) = 0
          rw [hdφx_van _ (hS_iff y hy)]; simp)
        (fun y ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((PiLp.norm_apply_le _ a).trans (hCdx _))
            ((hE'_bdd n _).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))).1
    have hsplit_j : ∀ (n : ℕ) (a b : Fin 3),
        (∀ y, (dφt (e.symm y) • B' n (e.symm y) +
            crossVec3 (dφx (e.symm y)) (E' n (e.symm y))) j =
          dφt (e.symm y) * B' n (e.symm y) j +
            (dφx (e.symm y) a * E' n (e.symm y) b - dφx (e.symm y) b * E' n (e.symm y) a)) →
        𝓕 (h₄ n) ξ j =
          𝓕 (fun y ↦ realToComplex3 (dφt (e.symm y) • B' n (e.symm y))) ξ j +
          (𝓕 (fun y ↦ realToComplex3 (dφx (e.symm y) a • E' n (e.symm y))) ξ b -
           𝓕 (fun y ↦ realToComplex3 (dφx (e.symm y) b • E' n (e.symm y))) ξ a) := by
      intro n a b hpt
      rw [fourier_realToComplex_eq (hh_int n) ξ j, fourier_realToComplex_eq (hB_i n) ξ j,
        fourier_realToComplex_eq (hE_i n a) ξ b, fourier_realToComplex_eq (hE_i n b) ξ a]
      have hiB : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          dφt (e.symm y) * B' n (e.symm y) j) volume := by
        simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hB_i n)
      have hiEa : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          dφx (e.symm y) a * E' n (e.symm y) b) volume := by
        simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj (𝕜 := ℝ) b).integrable_comp (hE_i n a)
      have hiEb : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          dφx (e.symm y) b * E' n (e.symm y) a) volume := by
        simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
          (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hE_i n b)
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hc : (∫ y : EuclideanSpace ℝ (Fin 4), Real.cos (2 * π * ⟪y, ξ⟫_ℝ) *
          (dφt (e.symm y) • B' n (e.symm y) + crossVec3 (dφx (e.symm y)) (E' n (e.symm y))) j) =
          (∫ y, Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (dφt (e.symm y) * B' n (e.symm y) j)) +
          ((∫ y, Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) a * E' n (e.symm y) b)) -
           (∫ y, Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) b * E' n (e.symm y) a))) := by
        have hsub : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
            Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) a * E' n (e.symm y) b) -
            Real.cos (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) b * E' n (e.symm y) a)) volume :=
          (integrable_trig_mul hiEa ξ).1.sub (integrable_trig_mul hiEb ξ).1
        simp_rw [hpt, mul_add, mul_sub]
        rw [integral_add (integrable_trig_mul hiB ξ).1 hsub,
          integral_sub (integrable_trig_mul hiEa ξ).1 (integrable_trig_mul hiEb ξ).1]
      have hs : (∫ y : EuclideanSpace ℝ (Fin 4), Real.sin (2 * π * ⟪y, ξ⟫_ℝ) *
          (dφt (e.symm y) • B' n (e.symm y) + crossVec3 (dφx (e.symm y)) (E' n (e.symm y))) j) =
          (∫ y, Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (dφt (e.symm y) * B' n (e.symm y) j)) +
          ((∫ y, Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) a * E' n (e.symm y) b)) -
           (∫ y, Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) b * E' n (e.symm y) a))) := by
        have hsub : Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
            Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) a * E' n (e.symm y) b) -
            Real.sin (2 * π * ⟪y, ξ⟫_ℝ) * (dφx (e.symm y) b * E' n (e.symm y) a)) volume :=
          (integrable_trig_mul hiEa ξ).2.sub (integrable_trig_mul hiEb ξ).2
        simp_rw [hpt, mul_add, mul_sub]
        rw [integral_add (integrable_trig_mul hiB ξ).2 hsub,
          integral_sub (integrable_trig_mul hiEa ξ).2 (integrable_trig_mul hiEb ξ).2]
      rw [hc, hs]; push_cast; ring
    have htB' : ∀ i : Fin 3, Tendsto (fun n ↦ 𝓕 (fun y ↦ realToComplex3
        (dφt (e.symm y) • B' n (e.symm y))) ξ i) atTop (𝓝 0) := fun i ↦ by
      simpa only [Function.comp_def, PiLp.proj_apply, map_zero] using
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto 0).comp htB
    have htE' : ∀ a i : Fin 3, Tendsto (fun n ↦ 𝓕 (fun y ↦ realToComplex3
        (dφx (e.symm y) a • E' n (e.symm y))) ξ i) atTop (𝓝 0) := fun a i ↦ by
      simpa only [Function.comp_def, PiLp.proj_apply, map_zero] using
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto 0).comp (htE a)
    fin_cases j
    · simp_rw [fun n ↦ hsplit_j n 1 2 fun y ↦ by simp [crossVec3_apply_zero]]
      simpa using (htB' 0).add ((htE' 1 2).sub (htE' 2 1))
    · simp_rw [fun n ↦ hsplit_j n 2 0 fun y ↦ by simp [crossVec3_apply_one]]
      simpa using (htB' 1).add ((htE' 2 0).sub (htE' 0 2))
    · simp_rw [fun n ↦ hsplit_j n 0 1 fun y ↦ by simp [crossVec3_apply_two]]
      simpa using (htB' 2).add ((htE' 0 1).sub (htE' 1 0))

end SpaceTimeFaradayAlgebra

end PaperLib.CompensatedCompactness
