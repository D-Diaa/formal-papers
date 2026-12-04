module

public import PaperLib.Dynamics.NilfactorGowers.ContBandLimit
public import PaperLib.Dynamics.NilfactorGowers.ContPolyFourier
public import PaperLib.Dynamics.NilfactorGowers.SmoothBump

import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Anisotropic Smooth Cutoffs and Van der Corput Replacement Bounds

This module defines the anisotropic tensor-product smooth cutoff `anisoSmoothBump d r` (with
per-coordinate scale `r : Fin d → ℝ`), proves its scale-uniform $L^p(\mathbb{R}^d)$ multiplier
bound (both alone and composed with `contPolyMult d t`), and proves the van der Corput pointwise
decay bound for replacing `anisoSmoothBump` by an isotropic `smoothBump` in `contPolyMult`.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.ContinuousPolyVar
  MeasureTheory.GaussSampling
  MeasureTheory.MajorArcApprox MeasureTheory.WeylPrimeArcs
  PaperLib.Dynamics.NilfactorGowers
open scoped ENNReal NNReal BigOperators FourierTransform

namespace MeasureTheory.AnisoBump

/-! ### 1. Anisotropic Smooth Cutoff -/

/-- Anisotropic tensor-product cutoff on $\mathbb{R}^d$ equal to `1` on
`∏ i, [-r i, r i]` and `0` outside `∏ i, (-2 * r i, 2 * r i)`. -/
noncomputable def anisoSmoothBump (d : ℕ) (r : Fin d → ℝ) (ξ : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, smoothBump1D (ξ i / (4 * r i))

theorem anisoSmoothBump_const (d : ℕ) (r₀ : ℝ) (ξ : Fin d → ℝ) :
    anisoSmoothBump d (fun _ ↦ r₀) ξ = smoothBump d r₀ ξ := rfl

theorem anisoSmoothBump_eq_one {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) {ξ : Fin d → ℝ}
    (hξ : ∀ i, |ξ i| ≤ r i) : anisoSmoothBump d r ξ = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ smoothBump1D_eq_one ?_
  have hri : 0 < 4 * r i := by linarith [hr i]
  rw [abs_div, abs_of_pos hri, div_le_iff₀ hri]
  linarith [hξ i]

@[simp]
theorem anisoSmoothBump_zero (d : ℕ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    anisoSmoothBump d r 0 = 1 :=
  anisoSmoothBump_eq_one hr fun i ↦ by simp [(hr i).le]

theorem anisoSmoothBump_eq_zero {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) {ξ : Fin d → ℝ}
    (hξ : ∃ i, 2 * r i ≤ |ξ i|) : anisoSmoothBump d r ξ = 0 := by
  obtain ⟨i, hi⟩ := hξ
  refine Finset.prod_eq_zero (Finset.mem_univ i) (smoothBump1D_eq_zero ?_)
  have hri : 0 < 4 * r i := by linarith [hr i]
  rw [abs_div, abs_of_pos hri, le_div_iff₀ hri]
  linarith

theorem anisoSmoothBump_eq_zero_of_notMem_symmCube {d : ℕ} {r : Fin d → ℝ} {R : ℝ}
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 2 * r i ≤ R) {ξ : Fin d → ℝ}
    (hξ : ξ ∉ symmCube d R) : anisoSmoothBump d r ξ = 0 := by
  have hex : ∃ i : Fin d, R < |ξ i| := by
    by_contra hall
    push Not at hall
    exact hξ fun i _ ↦ abs_le.mp (hall i)
  obtain ⟨i, hi⟩ := hex
  exact anisoSmoothBump_eq_zero hr ⟨i, (hR i).trans hi.le⟩

private lemma norm_smoothBump1D_le_one' (t : ℝ) : ‖smoothBump1D t‖ ≤ 1 := by
  have h := norm_smoothBump_le_one 1 (1 / 4) (fun _ ↦ t)
  simpa [smoothBump_def] using h

theorem norm_anisoSmoothBump_le_one (d : ℕ) (r : Fin d → ℝ) (ξ : Fin d → ℝ) :
    ‖anisoSmoothBump d r ξ‖ ≤ 1 := by
  rw [anisoSmoothBump, norm_prod]
  exact (Finset.prod_induction (fun i : Fin d ↦ ‖smoothBump1D (ξ i / (4 * r i))‖)
    (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
    ⟨zero_le_one, le_rfl⟩
    fun i _ ↦ ⟨norm_nonneg _, norm_smoothBump1D_le_one' _⟩).2

private lemma continuous_smoothBump1D : Continuous smoothBump1D := by
  have h := continuous_smoothBump 1 (1 / 4)
  have heq : smoothBump1D = fun t : ℝ ↦ smoothBump 1 (1 / 4) (fun _ ↦ t) := by
    ext t; simp [smoothBump_def]
  rw [heq]
  exact h.comp (continuous_pi fun _ ↦ continuous_id)

theorem continuous_anisoSmoothBump (d : ℕ) (r : Fin d → ℝ) : Continuous (anisoSmoothBump d r) := by
  have hc := continuous_smoothBump1D
  unfold anisoSmoothBump; fun_prop

/-! ### 2. Scale-Uniform $L^p(\mathbb{R}^d)$ Multiplier Bounds -/

private noncomputable def anisoSmoothKernel (d : ℕ) (r : Fin d → ℝ) (y : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, ((4 * r i : ℝ) : ℂ) * smoothKernel1D (4 * r i * y i)

private lemma continuous_anisoSmoothKernel (d : ℕ) (r : Fin d → ℝ) :
    Continuous (anisoSmoothKernel d r) := by
  have hc := continuous_smoothKernel1D
  unfold anisoSmoothKernel; fun_prop

private lemma integrable_anisoSmoothKernel (d : ℕ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    Integrable (anisoSmoothKernel d r) volume := by
  unfold anisoSmoothKernel; rw [volume_pi]
  refine MeasureTheory.Integrable.fintype_prod
    (f := fun (i : Fin d) (t : ℝ) ↦ ((4 * r i : ℝ) : ℂ) * smoothKernel1D (4 * r i * t))
    fun i ↦ ?_
  have hne : (4 * r i : ℝ) ≠ 0 := by linarith [hr i]
  exact (integrable_smoothKernel1D.comp_mul_left' hne).const_mul _

private lemma lintegral_enorm_anisoSmoothKernel (d : ℕ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    ∫⁻ y : Fin d → ℝ, ‖anisoSmoothKernel d r y‖ₑ =
      (ENNReal.ofReal (∫ t : ℝ, ‖smoothKernel1D t‖)) ^ d := by
  have hprod : ∀ y : Fin d → ℝ, ‖anisoSmoothKernel d r y‖ₑ =
      ∏ i : Fin d, ENNReal.ofReal ((4 * r i) * ‖smoothKernel1D (4 * r i * y i)‖) := fun y ↦ by
    rw [anisoSmoothKernel, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact Finset.prod_congr rfl fun i _ ↦ by
      have hri : 0 < 4 * r i := by linarith [hr i]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hri.le]
  have hint1 : ∀ i : Fin d,
      Integrable (fun t : ℝ ↦ (4 * r i) * ‖smoothKernel1D (4 * r i * t)‖) volume := fun i ↦ by
    have hne : (4 * r i : ℝ) ≠ 0 := by linarith [hr i]
    exact (integrable_smoothKernel1D.norm.comp_mul_left' hne).const_mul _
  have hval1 : ∀ i : Fin d,
      ∫ t : ℝ, (4 * r i) * ‖smoothKernel1D (4 * r i * t)‖ = ∫ u : ℝ, ‖smoothKernel1D u‖ :=
    fun i ↦ by
      have hri : 0 < 4 * r i := by linarith [hr i]
      rw [integral_const_mul,
        Measure.integral_comp_mul_left (fun u ↦ ‖smoothKernel1D u‖) (4 * r i),
        abs_of_pos (inv_pos.mpr hri), smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hri.ne', one_mul]
  simp_rw [hprod]
  rw [lintegral_fintype_prod_ofReal hint1 (fun i _ ↦ by
    have hri : 0 < 4 * r i := by linarith [hr i]
    exact mul_nonneg hri.le (norm_nonneg _))]
  simp [hval1]

private lemma contFourier_anisoSmoothKernel (d : ℕ) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    (ξ : Fin d → ℝ) : contFourier (anisoSmoothKernel d r) ξ = anisoSmoothBump d r ξ := by
  change ∫ x : Fin d → ℝ, (∏ i : Fin d, ((4 * r i : ℝ) : ℂ) * smoothKernel1D (4 * r i * x i)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ∏ i : Fin d, smoothBump1D (ξ i / (4 * r i))
  have hprod : (fun x : Fin d → ℝ ↦
      (∏ i : Fin d, ((4 * r i : ℝ) : ℂ) * smoothKernel1D (4 * r i * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun x ↦ ∏ i : Fin d, (((4 * r i : ℝ) : ℂ) * smoothKernel1D (4 * r i * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x i : ℂ) * (ξ i : ℂ)) := by
    ext x; rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring
  rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
    ((4 * r i : ℝ) : ℂ) * smoothKernel1D (4 * r i * t) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ i : ℂ)))]
  exact Finset.prod_congr rfl fun i _ ↦
    fourier_scaled_smoothKernel1D (by linarith [hr i]) (ξ i)

private lemma contMult_anisoSmoothBump_eq_conv {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    {F : (Fin d → ℝ) → ℂ} (hFc : Continuous F) (hFi : Integrable F volume)
    (hFhat : Integrable (contFourier F) volume) (x : Fin d → ℝ) :
    contMult (anisoSmoothBump d r) F x = ∫ y : Fin d → ℝ, anisoSmoothKernel d r y * F (x - y) := by
  have hprod_int : Integrable (Function.uncurry fun (y ξ : Fin d → ℝ) ↦
      anisoSmoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (y ξ : Fin d → ℝ) ↦
        anisoSmoothKernel d r y * contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)))
        (volume.prod volume) :=
      (((integrable_anisoSmoothKernel d hr).aestronglyMeasurable.comp_fst).mul
        (hFhat.aestronglyMeasurable.comp_snd)).mul
        (by fun_prop : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((x - p.1) i : ℂ) * (p.2 i : ℂ))).aestronglyMeasurable
    refine ((integrable_anisoSmoothKernel d hr).norm.mul_prod hFhat.norm).mono' hmeas
      (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul,
      show ∑ i : Fin d, ((x - p.1) i : ℂ) * (p.2 i : ℂ) =
        ((∑ i : Fin d, (x - p.1) i * p.2 i : ℝ) : ℂ) by push_cast; rfl,
      norm_cexp_two_pi_I, mul_one]
  have hfub := MeasureTheory.integral_integral_swap hprod_int
  have hlhs : ∫ ξ : Fin d → ℝ, ∫ y : Fin d → ℝ,
      anisoSmoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) =
      contMult (anisoSmoothBump d r) F x := by
    change _ = ∫ ξ : Fin d → ℝ, anisoSmoothBump d r ξ * contFourier F ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← contFourier_anisoSmoothKernel d hr ξ]
    change _ = (∫ y : Fin d → ℝ, anisoSmoothKernel d r y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
      contFourier F ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    rw [← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [← hexp]; ring
  have hrhs : ∫ y : Fin d → ℝ, ∫ ξ : Fin d → ℝ,
      anisoSmoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) =
      ∫ y : Fin d → ℝ, anisoSmoothKernel d r y * F (x - y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hpull : (fun ξ : Fin d → ℝ ↦ anisoSmoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ))) =
        fun ξ ↦ anisoSmoothKernel d r y * (contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ))) := by
      ext ξ; ring
    rw [hpull, integral_const_mul]
    exact congrArg (anisoSmoothKernel d r y * ·)
      (contFourierInv_contFourier_eq hFc hFi hFhat (x - y))
  rw [← hlhs, ← hfub, hrhs]

theorem continuous_contMult_anisoSmoothBump {d : ℕ} (r : Fin d → ℝ) {F : (Fin d → ℝ) → ℂ}
    (hFhat : Integrable (contFourier F) volume) :
    Continuous (contMult (anisoSmoothBump d r) F) := by
  have hint : Integrable (fun ξ ↦ anisoSmoothBump d r ξ * contFourier F ξ) volume :=
    hFhat.norm.mono' ((continuous_anisoSmoothBump d r).aestronglyMeasurable.mul
      hFhat.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_anisoSmoothBump_le_one d r ξ))
  refine continuous_of_dominated (bound := fun ξ ↦ ‖anisoSmoothBump d r ξ * contFourier F ξ‖)
    (fun x ↦ hint.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun ξ ↦ ?_) hint.norm (ae_of_all _ fun ξ ↦ by fun_prop)
  rw [norm_mul, show ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ) =
    ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I, mul_one]

/-- Scale-uniform $L^p(\mathbb{R}^d)$ multiplier bound for `anisoSmoothBump d r`. -/
theorem exists_eLpNorm_contMult_anisoSmoothBump_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∀ {r : Fin d → ℝ}, (∀ i, 0 < r i) →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (contMult (anisoSmoothBump d r) F) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  let L0 : ℝ := ∫ t : ℝ, ‖smoothKernel1D t‖
  have hL0 : 0 ≤ L0 := integral_nonneg fun _ ↦ norm_nonneg _
  let C1 : ℝ≥0 := ⟨L0, hL0⟩
  have hC1 : (C1 : ℝ≥0∞) = ENNReal.ofReal L0 := (ENNReal.ofReal_eq_coe_nnreal hL0).symm
  refine ⟨C1 ^ d, fun {p} hp hpt {r} hr F hFc hFi hFhat ↦ ?_⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hT_meas : Measurable (contMult (anisoSmoothBump d r) F) :=
    (continuous_contMult_anisoSmoothBump r hFhat).measurable
  have hptw : ∀ x : Fin d → ℝ,
      ‖contMult (anisoSmoothBump d r) F x‖ₑ ≤
        ∫⁻ y : Fin d → ℝ, ‖anisoSmoothKernel d r y‖ₑ * ‖F (x - y)‖ₑ := fun x ↦ by
    rw [contMult_anisoSmoothBump_eq_conv hr hFc hFi hFhat x]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ eNorm_mul _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hT_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hFc.measurable.aestronglyMeasurable]
  have hmeas_xy : Measurable (Function.uncurry fun (x y : Fin d → ℝ) ↦
      ‖anisoSmoothKernel d r y‖ₑ * ‖F (x - y)‖ₑ) :=
    ((continuous_anisoSmoothKernel d r).measurable.eNorm.comp measurable_snd).mul
      ((hFc.comp (continuous_fst.sub continuous_snd)).measurable.eNorm)
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin d → ℝ)))
    (ν := (volume : Measure (Fin d → ℝ)))
    (f := fun x y ↦ ‖anisoSmoothKernel d r y‖ₑ * ‖F (x - y)‖ₑ)
    hmeas_xy.aemeasurable hpr1
  calc (∫⁻ x, ‖contMult (anisoSmoothBump d r) F x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖anisoSmoothKernel d r y‖ₑ * ‖F (x - y)‖ₑ) ^ p.toReal) ^
          (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hptw x) hpr0.le)
          (by positivity)
    _ ≤ ∫⁻ y, (∫⁻ x, (‖anisoSmoothKernel d r y‖ₑ * ‖F (x - y)‖ₑ) ^ p.toReal) ^
          (1 / p.toReal) := hmink
    _ = ∫⁻ y, ‖anisoSmoothKernel d r y‖ₑ *
          (∫⁻ x, ‖F x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        refine lintegral_congr fun y ↦ ?_
        have hpull : (fun x : Fin d → ℝ ↦ (‖anisoSmoothKernel d r y‖ₑ * ‖F (x - y)‖ₑ) ^ p.toReal) =
            fun x ↦ ‖anisoSmoothKernel d r y‖ₑ ^ p.toReal * ‖F (x - y)‖ₑ ^ p.toReal := by
          ext x; exact ENNReal.mul_rpow_of_nonneg _ _ hpr0.le
        have hmeas_F : Measurable (fun x : Fin d → ℝ ↦ ‖F (x - y)‖ₑ ^ p.toReal) :=
          ((hFc.comp (continuous_id.sub continuous_const)).measurable.eNorm).pow_const _
        rw [hpull, lintegral_const_mul _ hmeas_F,
          lintegral_sub_right_eq_self (fun x : Fin d → ℝ ↦ ‖F x‖ₑ ^ p.toReal) y,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
    _ = ((C1 ^ d : ℝ≥0) : ℝ≥0∞) * (∫⁻ x, ‖F x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [lintegral_mul_const _ (continuous_anisoSmoothKernel d r).measurable.eNorm,
          lintegral_enorm_anisoSmoothKernel d hr]
        push_cast; rw [hC1]

/-- Scale-uniform $L^p(\mathbb{R}^d)$ multiplier bound for
`contPolyMult d t * anisoSmoothBump d r`. -/
theorem exists_eLpNorm_contMult_contPolyMult_anisoSmoothBump_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∀ (t : ℝ) {r : Fin d → ℝ}, (∀ i, 0 < r i) →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (contMult (fun ξ ↦ contPolyMult d t ξ * anisoSmoothBump d r ξ) F) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_contMult_anisoSmoothBump_le d
  refine ⟨C, fun {p} hp hpt t {r} hr F hFc hFi hFhat ↦ ?_⟩
  let G := contMult (anisoSmoothBump d r) F
  have hGc : Continuous G := continuous_contMult_anisoSmoothBump r hFhat
  have hGi : Integrable G volume := by
    have h1 := hC le_rfl ENNReal.one_ne_top hr F hFc hFi hFhat
    have hF1 : MemLp F 1 volume := memLp_one_iff_integrable.mpr hFi
    exact memLp_one_iff_integrable.mp
      (lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.coe_lt_top hF1))
  have hcontF_eq : ∀ ξ : Fin d → ℝ,
      contFourier G ξ = anisoSmoothBump d r ξ * contFourier F ξ := fun ξ ↦ by
    let H : (Fin d → ℝ) → ℂ := fun η ↦ anisoSmoothBump d r η * contFourier F η
    have hHc : Continuous H := (continuous_anisoSmoothBump d r).mul (continuous_contFourier hFi)
    have hHi : Integrable H volume :=
      hFhat.norm.mono' hHc.aestronglyMeasurable (ae_of_all _ fun η ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_anisoSmoothBump_le_one d r η))
    have hinv_eq : ∀ x : Fin d → ℝ, contFourierInv H x = G x := fun _ ↦ rfl
    have hG_eq : contFourier G ξ = contFourier (contFourierInv H) ξ := rfl
    let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hmp : MeasurePreserving e volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hHEc : Continuous (H ∘ e) := hHc.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
    have hHEi : Integrable (H ∘ e) volume := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hHi
    have hinner : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ u v = ∑ i : Fin d, e u i * e v i :=
      fun u v ↦ by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]
    have hinvE : 𝓕⁻ (H ∘ e) = G ∘ e := by
      ext w
      change 𝓕⁻ (H ∘ e) w = ∫ η : Fin d → ℝ, H η *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (e w i : ℂ) * (η i : ℂ))
      rw [Real.fourierInv_eq', ← hmp.integral_comp' (g := fun η ↦ H η *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (e w i : ℂ) * (η i : ℂ)))]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [Function.comp_apply, smul_eq_mul, hinner]
      rw [mul_comm]; congr 2; push_cast
      simp_rw [mul_comm (e w _ : ℂ)]; ring
    have hFE_four : Integrable (𝓕 (H ∘ e)) volume := by
      have heq : 𝓕 (H ∘ e) = fun w ↦ (𝓕⁻ (H ∘ e)) (-w) := by
        ext w; rw [Real.fourierInv_eq', Real.fourier_eq']
        exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [inner_neg_right])
      rw [heq, hinvE]
      exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hGi).comp_neg
    have hfourE : 𝓕 (G ∘ e) (e.symm ξ) = contFourier G ξ := by
      change 𝓕 (G ∘ e) (e.symm ξ) = ∫ x : Fin d → ℝ,
        G x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
      rw [Real.fourier_eq', ← hmp.integral_comp' (g := fun x ↦ G x *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [Function.comp_apply, smul_eq_mul, hinner, MeasurableEquiv.apply_symm_apply]
      rw [mul_comm]; congr 2; push_cast; ring
    have hthm := congrFun (hHEc.fourier_fourierInv_eq hHEi hFE_four) (e.symm ξ)
    rw [hinvE, hfourE] at hthm
    simpa [H] using hthm
  have hGhat : Integrable (contFourier G) volume := by
    rw [show contFourier G = fun ξ ↦ anisoSmoothBump d r ξ * contFourier F ξ from
      funext hcontF_eq]
    exact hFhat.norm.mono'
      ((continuous_anisoSmoothBump d r).aestronglyMeasurable.mul hFhat.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_anisoSmoothBump_le_one d r ξ))
  have heq : contMult (fun ξ ↦ contPolyMult d t ξ * anisoSmoothBump d r ξ) F =
      contPolyAvg d t G := by
    ext x
    rw [← contMult_contPolyMult_eq_contPolyAvg t hGc hGi hGhat x]
    change (∫ ξ : Fin d → ℝ, (contPolyMult d t ξ * anisoSmoothBump d r ξ) * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      ∫ ξ : Fin d → ℝ, contPolyMult d t ξ * contFourier G ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [hcontF_eq ξ]; ring
  rw [heq]
  exact (eLpNorm_contPolyAvg_le d t hp hpt hGc.measurable).trans (hC hp hpt hr F hFc hFi hFhat)

/-! ### 3. Van der Corput Replacement of `anisoSmoothBump` by `smoothBump` -/

/-- Pointwise van der Corput decay when replacing `anisoSmoothBump d η` (`η j = R / N^{j+1}`)
by an isotropic `smoothBump d r` (with `η j ≤ r` for all `j`) inside `contPolyMult d N`. -/
theorem exists_norm_contPolyMult_mul_aniso_sub_smoothBump_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N R r : ℝ}, 0 < N → 1 ≤ R → 0 < r →
      (∀ j : Fin d, R / N ^ (j.1 + 1) ≤ r) →
      ∀ β : Fin d → ℝ,
        ‖contPolyMult d N β *
            (anisoSmoothBump d (fun j : Fin d ↦ R / N ^ (j.1 + 1)) β - smoothBump d r β)‖ ≤
          C * R ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C₀, hC₀, hdecay⟩ := exists_poly_stdExp_integral_decay d hd
  refine ⟨2 * C₀, by positivity, fun {N R r} hN hR hr hηr β ↦ ?_⟩
  let η : Fin d → ℝ := fun j ↦ R / N ^ (j.1 + 1)
  have hηpos : ∀ j : Fin d, 0 < η j := fun j ↦ by
    dsimp only [η]; exact div_pos (by linarith) (pow_pos hN _)
  by_cases hin : ∀ j : Fin d, |β j| ≤ η j
  · have h1 : anisoSmoothBump d η β = 1 := anisoSmoothBump_eq_one hηpos hin
    have h2 : smoothBump d r β = 1 :=
      smoothBump_eq_one hr fun j _ ↦ abs_le.mp ((hin j).trans (hηr j))
    rw [h1, h2, sub_self, mul_zero, norm_zero]
    positivity
  · push Not at hin
    obtain ⟨j₀, hj₀⟩ := hin
    have hdiff_le : ‖anisoSmoothBump d η β - smoothBump d r β‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [norm_anisoSmoothBump_le_one d η β, norm_smoothBump_le_one d r β])
    let c : Fin d → ℝ := fun j ↦ N ^ (j.1 + 1) * β j
    have hpm_eq : contPolyMult d N β =
        ∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1)) := by
      rw [contPolyMult_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [CircleMethod.stdExp_def]
      congr 3
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]; rw [mul_pow]; ring
    have hsum_ge : R ≤ 1 + ∑ j : Fin d, |c j| := by
      have hj_ge : R ≤ |c j₀| := by
        dsimp only [c]
        rw [abs_mul, abs_of_pos (pow_pos hN _)]
        have hlt := (div_lt_iff₀ (pow_pos hN (j₀.1 + 1))).mp hj₀
        linarith
      have hterm : |c j₀| ≤ ∑ j : Fin d, |c j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ j₀)
      linarith
    have hpm_le : ‖contPolyMult d N β‖ ≤ C₀ * R ^ (-(1 / (d : ℝ))) := by
      rw [hpm_eq]
      refine (hdecay c).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hsum_ge (neg_nonpos.mpr (by positivity))
    rw [norm_mul]
    calc ‖contPolyMult d N β‖ * ‖anisoSmoothBump d η β - smoothBump d r β‖
        ≤ (C₀ * R ^ (-(1 / (d : ℝ)))) * 2 :=
          mul_le_mul hpm_le hdiff_le (norm_nonneg _) (by positivity)
      _ = 2 * C₀ * R ^ (-(1 / (d : ℝ))) := by ring

end MeasureTheory.AnisoBump
