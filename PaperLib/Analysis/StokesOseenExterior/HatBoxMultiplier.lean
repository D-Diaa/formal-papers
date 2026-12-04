/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.HatBoxCoords
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Uniform Bogovskii Fourier Multiplier Bound and $L^2$ Bochner–Minkowski Inequality

This module completes the harmonic-analysis engine for the $L^2 \to H^1$ boundedness of the
star-shaped Bogovskii operator in $\mathbb{R}^3$ without Calderón–Zygmund theory:

1. **Frequency-slice Bogovskii kernel** $K_{D, \xi, j}$ on $B(0, D) \subset \mathbb{R}^3$:
   integrability (`integrable_bogovskiiKernel`), uniform $L^\infty$ Fourier bound
   (`norm_fourier_bogovskiiKernel_le`), and the key gradient Fourier multiplier bound
   $$2\pi \|\eta\|\, \|\widehat{K_{D, \xi, j}}(\eta)\| \le
     (28\pi + 36\pi\sqrt{2})\, D^3 (1 + 2\pi D \|\xi\|)$$
   proved by rotating $\eta$ onto the $e_2$-axis via `exists_ortho_e2_eq`, changing to Archimedes
   hat-box coordinates (`integral_ball_eq_hatBox`), splitting at the equator $z = 0$, bounding the
   equatorial slice by `abs_integral_sin_div_le`, and integrating by parts once in $\rho$.
2. **Elementary $L^2$ Bochner–Minkowski inequality** (`eLpNorm_integral_two_le`) via weighted
   Cauchy–Schwarz (`ENNReal.lintegral_mul_le_Lp_mul_Lq`) and Tonelli (`lintegral_lintegral_swap`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set Real
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform

/-! ### Part 1: Bogovskii Frequency-Slice Kernel and Uniform Multiplier Bound -/

section FourierMultiplierBound

/-- Bogovskii frequency-slice kernel for parameter `D > 0` and Fourier variable `ξ : Euclid3`,
component `j : Fin 3`:
$$K_{D, \xi, j}(h) = \mathbf{1}_{B(0, D) \setminus \{0\}}(h)\, \frac{h_j}{\|h\|^3}
  \int_0^D e^{2\pi i r \langle h / \|h\|, \xi \rangle} (r + \|h\|)^2\, dr.$$ -/
def bogovskiiKernel (D : ℝ) (ξ : Euclid3) (j : Fin 3) (h : Euclid3) : ℂ :=
  Set.indicator {x : Euclid3 | x ∈ ball (0 : Euclid3) D ∧ x ≠ 0}
    (fun x ↦ ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
      ∫ r in (0 : ℝ)..D,
        Complex.exp ((2 * π * r * ⟪‖x‖⁻¹ • x, ξ⟫ : ℝ) * Complex.I) *
          (((r + ‖x‖) ^ 2 : ℝ) : ℂ)) h

/-- `bogovskiiKernel D ξ j` vanishes outside `ball 0 D`. -/
theorem bogovskiiKernel_of_notMem_ball {D : ℝ} {ξ h : Euclid3} {j : Fin 3}
    (hh : h ∉ ball (0 : Euclid3) D) : bogovskiiKernel D ξ j h = 0 := by
  rw [bogovskiiKernel]
  exact Set.indicator_of_notMem (s := {x : Euclid3 | x ∈ ball (0 : Euclid3) D ∧ x ≠ 0})
    (fun hm ↦ hh hm.1) _

private lemma norm_exp_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := by
    simpa using Real.abs_sin_sub_sin_le ((a - b) / 2) 0
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

/-- Explicit Archimedes hat-box formula for `bogovskiiKernel D ξ j` composed with an orthogonal
rotation `Q`. -/
theorem bogovskiiKernel_on_hatBox {D : ℝ} (_hD : 0 < D) (ξ : Euclid3) (j : Fin 3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {p : Euclid3} (hp : p ∈ hatBoxDomain D) :
    (p 0 ^ 2 : ℝ) • bogovskiiKernel D ξ j (Q (hatBoxMap p)) =
      ((Q (hatBoxUnit (p 1) (p 2)) j : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..D,
          Complex.exp ((2 * π * r * ⟪Q (hatBoxUnit (p 1) (p 2)), ξ⟫ : ℝ) * Complex.I) *
            (((r + p 0) ^ 2 : ℝ) : ℂ) := by
  have hp' := mem_hatBoxDomain.mp hp
  have hnorm : ‖Q (hatBoxMap p)‖ = p 0 := by
    rw [Q.norm_map, norm_hatBoxMap hp]
  have hmem : Q (hatBoxMap p) ∈ {x : Euclid3 | x ∈ ball (0 : Euclid3) D ∧ x ≠ 0} := by
    refine ⟨by rw [mem_ball_zero_iff, hnorm]; exact hp'.1.2, ?_⟩
    rw [ne_eq, ← norm_eq_zero, hnorm]
    exact hp'.1.1.ne'
  have hunit : ‖Q (hatBoxMap p)‖⁻¹ • Q (hatBoxMap p) = Q (hatBoxUnit (p 1) (p 2)) := by
    rw [hnorm, hatBoxMap_eq, map_smul, smul_smul, inv_mul_cancel₀ hp'.1.1.ne', one_smul]
  have hcomp : Q (hatBoxMap p) j = p 0 * Q (hatBoxUnit (p 1) (p 2)) j := by
    rw [hatBoxMap_eq, map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [bogovskiiKernel, Set.indicator_of_mem hmem, hunit, hnorm, hcomp, Complex.real_smul,
    ← mul_assoc]
  congr 1
  have hp0 : p 0 ≠ 0 := hp'.1.1.ne'
  push_cast
  field_simp [hp0]

/-- `hatBoxDomain D` has finite Lebesgue measure for every `D : ℝ`. -/
theorem volume_hatBoxDomain_lt_top (D : ℝ) : volume (hatBoxDomain D) < ⊤ := by
  have hsub : hatBoxDomain D ⊆ ball 0 (|D| + 2 + π) := fun p hp ↦ by
    have hp' := mem_hatBoxDomain.mp hp
    rw [mem_ball_zero_iff]
    have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    have hD_le : D ≤ |D| := le_abs_self D
    have hpi : 0 < π := Real.pi_pos
    nlinarith [hp'.1.1, hp'.1.2, hp'.2.1.1, hp'.2.1.2, hp'.2.2.1, hp'.2.2.2, norm_nonneg p]
  exact (measure_mono hsub).trans_lt measure_ball_lt_top

private lemma norm_smul_bogovskiiKernel_hatBox_le {D : ℝ} (hD : 0 < D) (ξ : Euclid3)
    (j : Fin 3) {p : Euclid3} (hp : p ∈ hatBoxDomain D) :
    ‖(p 0 ^ 2) • bogovskiiKernel D ξ j (hatBoxMap p)‖ ≤ 4 * D ^ 3 := by
  have hp' := mem_hatBoxDomain.mp hp
  have h1 := bogovskiiKernel_on_hatBox hD ξ j (LinearIsometryEquiv.refl ℝ Euclid3) hp
  change (p 0 ^ 2 : ℝ) • bogovskiiKernel D ξ j (hatBoxMap p) =
      ((hatBoxUnit (p 1) (p 2) j : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..D,
          Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
            (((r + p 0) ^ 2 : ℝ) : ℂ) at h1
  rw [h1, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hθ : |hatBoxUnit (p 1) (p 2) j| ≤ 1 := by
    calc |hatBoxUnit (p 1) (p 2) j| = ‖hatBoxUnit (p 1) (p 2) j‖ := rfl
      _ ≤ ‖hatBoxUnit (p 1) (p 2)‖ := PiLp.norm_apply_le _ j
      _ = 1 := norm_hatBoxUnit ⟨hp'.2.1.1.le, hp'.2.1.2.le⟩ (p 2)
  have hint : ‖∫ r in (0 : ℝ)..D,
      Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
        (((r + p 0) ^ 2 : ℝ) : ℂ)‖ ≤ 4 * D ^ 3 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := D)
      (f := fun r ↦ Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
        (((r + p 0) ^ 2 : ℝ) : ℂ))
      (C := 4 * D ^ 2) fun r hr ↦ by
        rw [uIoc_of_le hD.le] at hr
        rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r + p 0))]
        nlinarith [hr.1, hr.2, hp'.1.1, hp'.1.2]
    rw [sub_zero, abs_of_nonneg hD.le] at hle
    nlinarith
  nlinarith [norm_nonneg (∫ r in (0 : ℝ)..D,
    Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
      (((r + p 0) ^ 2 : ℝ) : ℂ))]

private lemma continuous_setIntegral_Ioo {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X]
    {a b : ℝ} {G : X → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) :
    Continuous (fun x ↦ ∫ t in Ioo a b, G x t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨M, hM⟩ := (hK_comp.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    hG.continuousOn
  have hmeas : ∀ x, AEStronglyMeasurable (G x) (volume.restrict (Ioo a b)) := fun x ↦
    (hG.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable
  refine continuousAt_of_dominated (F := G) (bound := fun _ ↦ M)
    (Eventually.of_forall hmeas) ?_ (integrableOn_const measure_Ioo_lt_top.ne)
    (Eventually.of_forall fun t ↦ (hG.comp (continuous_id'.prodMk continuous_const)).continuousAt)
  filter_upwards [hK_nhds] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩

private lemma integral_Ioo_swap {a₁ b₁ a₂ b₂ : ℝ} {G : ℝ → ℝ → ℂ}
    (hG : Continuous (Function.uncurry G)) :
    (∫ x in Ioo a₁ b₁, ∫ y in Ioo a₂ b₂, G x y) =
      ∫ y in Ioo a₂ b₂, ∫ x in Ioo a₁ b₁, G x y := by
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact integral_integral_swap hint

/-- `bogovskiiKernel D ξ j` is integrable on `Euclid3`. -/
theorem integrable_bogovskiiKernel {D : ℝ} (hD : 0 < D) (ξ : Euclid3) (j : Fin 3) :
    Integrable (bogovskiiKernel D ξ j) volume := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := ball 0 D)
    (fun h hh ↦ by by_contra hnot; exact hh (bogovskiiKernel_of_notMem_ball hnot))]
  rw [integrableOn_ball_iff_hatBox]
  have hmeas : AEStronglyMeasurable (fun p ↦ (p 0 ^ 2) • bogovskiiKernel D ξ j (hatBoxMap p))
      (volume.restrict (hatBoxDomain D)) := by
    have hunit_cont : Continuous (fun p : Euclid3 ↦ hatBoxUnit (p 1) (p 2)) :=
      continuous_hatBoxUnit.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).prodMk
          (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))
    have hc1 : Continuous (fun p : Euclid3 ↦ ((hatBoxUnit (p 1) (p 2) j : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp hunit_cont)
    have hG_cont : Continuous (Function.uncurry fun (p : Euclid3) (r : ℝ) ↦
        Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
          (((r + p 0) ^ 2 : ℝ) : ℂ)) := by
      have h1 : Continuous (fun q : Euclid3 × ℝ ↦
          2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), ξ⟫) :=
        ((continuous_const.mul continuous_snd).mul
          ((hunit_cont.comp continuous_fst).inner continuous_const))
      have h2 : Continuous (fun q : Euclid3 × ℝ ↦ (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_snd.add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst)).pow 2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp h1).mul continuous_const)).mul h2
    have hc2 : Continuous (fun p : Euclid3 ↦ ∫ r in (0 : ℝ)..D,
        Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
          (((r + p 0) ^ 2 : ℝ) : ℂ)) := by
      have heq : (fun p : Euclid3 ↦ ∫ r in (0 : ℝ)..D,
          Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
            (((r + p 0) ^ 2 : ℝ) : ℂ)) =
          (fun p : Euclid3 ↦ ∫ r in Ioo (0 : ℝ) D,
            Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
              (((r + p 0) ^ 2 : ℝ) : ℂ)) := by
        ext p; rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]
      rw [heq]
      exact continuous_setIntegral_Ioo hG_cont
    refine (hc1.mul hc2).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (isOpen_hatBoxDomain D).measurableSet] with p hp
    have h1 := bogovskiiKernel_on_hatBox hD ξ j (LinearIsometryEquiv.refl ℝ Euclid3) hp
    exact h1.symm
  refine (integrableOn_const (volume_hatBoxDomain_lt_top D).ne (C := 4 * D ^ 3)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (isOpen_hatBoxDomain D).measurableSet] with p hp
  exact norm_smul_bogovskiiKernel_hatBox_le hD ξ j hp

/-- Uniform $L^\infty$ bound on the Fourier transform of `bogovskiiKernel D ξ j`. -/
theorem norm_fourier_bogovskiiKernel_le {D : ℝ} (hD : 0 < D) (ξ η : Euclid3) (j : Fin 3) :
    ‖𝓕 (bogovskiiKernel D ξ j) η‖ ≤ 16 * π * D ^ 4 := by
  have hnorm_le : ‖𝓕 (bogovskiiKernel D ξ j) η‖ ≤ ∫ h, ‖bogovskiiKernel D ξ j h‖ := by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
    simp [Circle.smul_def]
  refine hnorm_le.trans ?_
  have hsupp : ∫ h, ‖bogovskiiKernel D ξ j h‖ = ∫ h in ball 0 D, ‖bogovskiiKernel D ξ j h‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; ext h
    by_cases hh : h ∈ ball (0 : Euclid3) D
    · simp [hh]
    · simp [hh, bogovskiiKernel_of_notMem_ball hh]
  rw [hsupp, integral_ball_eq_hatBox ((integrable_bogovskiiKernel hD ξ j).norm.integrableOn)]
  have hle : ∫ p in hatBoxDomain D, (p 0 ^ 2) • ‖bogovskiiKernel D ξ j (hatBoxMap p)‖ ≤
      ∫ _p in hatBoxDomain D, (4 * D ^ 3 : ℝ) := by
    refine setIntegral_mono_on ?_ ?_ (isOpen_hatBoxDomain D).measurableSet fun p hp ↦ ?_
    · exact integrableOn_ball_iff_hatBox.mp
        (integrable_bogovskiiKernel hD ξ j).norm.integrableOn
    · exact integrableOn_const (volume_hatBoxDomain_lt_top D).ne
    · have heq : (p 0 ^ 2) • ‖bogovskiiKernel D ξ j (hatBoxMap p)‖ =
          ‖(p 0 ^ 2) • bogovskiiKernel D ξ j (hatBoxMap p)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul]
      rw [heq]
      exact norm_smul_bogovskiiKernel_hatBox_le hD ξ j hp
  have hvol : volume.real (hatBoxDomain D) = 4 * π * D := by
    let S : Set (ℝ × (ℝ × ℝ)) := Ioo 0 D ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-π) π)
    have hpre : euclid3ToProd ⁻¹' S = hatBoxDomain D := by
      ext p; simp [S, hatBoxDomain_eq, euclid3ToProd_apply]
    have hS : MeasurableSet S :=
      measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
    have hmeas : volume (hatBoxDomain D) = volume S := by
      rw [← hpre]
      exact volume_preserving_euclid3ToProd.measure_preimage hS.nullMeasurableSet
    rw [Measure.real, hmeas]
    simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, hvol]
  ring

private lemma radial_osc_ibp_bound {D M r z : ℝ} (hD : 0 < D) (hM : 0 < M)
    (hr0 : 0 ≤ r) (hrD : r ≤ D) (hz : z ≠ 0) :
    ‖((2 * π * M : ℝ) : ℂ) * Complex.I *
        ∫ ρ in (0 : ℝ)..D, (((r + ρ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((-2 * π * M * z * ρ : ℝ) : ℂ) * Complex.I)‖ ≤
      9 * D ^ 2 / |z| := by
  let c : ℂ := ((2 * π * M * z : ℝ) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hM.ne') hz
  have hfactor : ((2 * π * M : ℝ) : ℂ) * Complex.I = ((z⁻¹ : ℝ) : ℂ) * c := by
    simp only [c]
    push_cast
    field_simp [hz]
  let u : ℝ → ℂ := fun ρ ↦ (((r + ρ) ^ 2 : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun ρ ↦ ((2 * (r + ρ) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun ρ ↦ -c⁻¹ * Complex.exp (-c * (ρ : ℂ))
  let v' : ℝ → ℂ := fun ρ ↦ Complex.exp (-c * (ρ : ℂ))
  have hexp_eq : ∀ ρ : ℝ,
      Complex.exp (((-2 * π * M * z * ρ : ℝ) : ℂ) * Complex.I) = v' ρ := fun ρ ↦ by
    simp only [v', c]; congr 1; push_cast; ring
  have hu : ContinuousOn u (uIcc 0 D) :=
    (Complex.continuous_ofReal.comp ((continuous_const.add continuous_id').pow 2)).continuousOn
  have hv : ContinuousOn v (uIcc 0 D) :=
    ContinuousOn.mul continuousOn_const
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have huu' : ∀ ρ ∈ Ioo (min 0 D) (max 0 D), HasDerivAt u (u' ρ) ρ := fun ρ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (r + t) ^ 2) (2 * (r + ρ)) ρ := by
      have h0 : HasDerivAt (fun t : ℝ ↦ r + t) 1 ρ := (hasDerivAt_id ρ).const_add r
      convert h0.pow 2 using 1
      ring
    exact h1.ofReal_comp
  have hvv' : ∀ ρ ∈ Ioo (min 0 D) (max 0 D), HasDerivAt v (v' ρ) ρ := fun ρ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) ρ := by
      simpa using ((hasDerivAt_id ρ).ofReal_comp).const_mul (-c)
    have h2 := h1.cexp.const_mul (-c⁻¹)
    convert h2 using 1
    simp only [v']
    field_simp [hc_ne]
  have hu'_int : IntervalIntegrable u' volume 0 D :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.add continuous_id'))).intervalIntegrable 0 D
  have hv'_int : IntervalIntegrable v' volume 0 D :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 D
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hv huu' hvv' hu'_int hv'_int
  have hrew : (∫ ρ in (0 : ℝ)..D, (((r + ρ) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((-2 * π * M * z * ρ : ℝ) : ℂ) * Complex.I)) =
      ∫ ρ in (0 : ℝ)..D, u ρ * v' ρ :=
    intervalIntegral.integral_congr fun ρ _ ↦ by rw [hexp_eq]
  rw [hrew, hibp, hfactor, mul_assoc, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg z)
  have hmul_c : c * (u D * v D - u 0 * v 0 - ∫ ρ in (0 : ℝ)..D, u' ρ * v ρ) =
      -(u D * v' D) + u 0 * v' 0 + ∫ ρ in (0 : ℝ)..D, u' ρ * v' ρ := by
    have hcv : ∀ ρ : ℝ, c * v ρ = -v' ρ := fun ρ ↦ by
      simp only [v, v']; field_simp [hc_ne]
    rw [mul_sub, mul_sub, ← intervalIntegral.integral_const_mul]
    have h1 : c * (u D * v D) = -(u D * v' D) := by
      calc c * (u D * v D) = u D * (c * v D) := by ring
        _ = u D * (-v' D) := by rw [hcv]
        _ = -(u D * v' D) := by ring
    have h2 : c * (u 0 * v 0) = -(u 0 * v' 0) := by
      calc c * (u 0 * v 0) = u 0 * (c * v 0) := by ring
        _ = u 0 * (-v' 0) := by rw [hcv]
        _ = -(u 0 * v' 0) := by ring
    have h3 : (∫ ρ in (0 : ℝ)..D, c * (u' ρ * v ρ)) =
        -(∫ ρ in (0 : ℝ)..D, u' ρ * v' ρ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      calc c * (u' ρ * v ρ) = u' ρ * (c * v ρ) := by ring
        _ = u' ρ * (-v' ρ) := by rw [hcv]
        _ = -(u' ρ * v' ρ) := by ring
    rw [h1, h2, h3]
    ring
  rw [hmul_c]
  have hv'_norm : ∀ ρ : ℝ, ‖v' ρ‖ = 1 := fun ρ ↦ by
    rw [← hexp_eq, Complex.norm_exp_ofReal_mul_I]
  have hb1 : ‖-(u D * v' D)‖ ≤ 4 * D ^ 2 := by
    rw [norm_neg, Complex.norm_mul, hv'_norm, mul_one]
    simp only [u, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r + D))]
    nlinarith
  have hb2 : ‖u 0 * v' 0‖ ≤ D ^ 2 := by
    rw [Complex.norm_mul, hv'_norm, mul_one]
    simp only [u, add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have hb3 : ‖∫ ρ in (0 : ℝ)..D, u' ρ * v' ρ‖ ≤ 4 * D ^ 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := D)
      (f := fun ρ ↦ u' ρ * v' ρ) (C := 4 * D) fun ρ hρ ↦ by
        rw [uIoc_of_le hD.le] at hρ
        rw [Complex.norm_mul, hv'_norm, mul_one]
        simp only [u', Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith [hρ.1])]
        linarith [hρ.2]
    rw [sub_zero, abs_of_nonneg hD.le] at hle
    nlinarith
  calc ‖-(u D * v' D) + u 0 * v' 0 + ∫ ρ in (0 : ℝ)..D, u' ρ * v' ρ‖
      ≤ ‖-(u D * v' D) + u 0 * v' 0‖ + ‖∫ ρ in (0 : ℝ)..D, u' ρ * v' ρ‖ := norm_add_le _ _
    _ ≤ ‖-(u D * v' D)‖ + ‖u 0 * v' 0‖ + ‖∫ ρ in (0 : ℝ)..D, u' ρ * v' ρ‖ := by
        linarith [norm_add_le (-(u D * v' D)) (u 0 * v' 0)]
    _ ≤ 9 * D ^ 2 := by linarith

private lemma integral_exp_neg_mul_I_Icc {a : ℝ} (ha : a ≠ 0) :
    ∫ z in (-1 : ℝ)..1, Complex.exp (((-a * z : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin a / a : ℝ) : ℂ) := by
  let c : ℂ := (a : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ ↦ -c⁻¹ * Complex.exp (-c * (z : ℂ)))
    (f' := fun z : ℝ ↦ Complex.exp (-c * (z : ℂ))) (a := -1) (b := 1)
    (fun z _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) z := by
        simpa using ((hasDerivAt_id z).ofReal_comp).const_mul (-c)
      have h2 := h1.cexp.const_mul (-c⁻¹)
      convert h2 using 1
      field_simp [hc_ne])
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-1) 1)
  have hrew : (∫ z in (-1 : ℝ)..1, Complex.exp (((-a * z : ℝ) : ℂ) * Complex.I)) =
      ∫ z in (-1 : ℝ)..1, Complex.exp (-c * (z : ℂ)) := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [c]; congr 1; push_cast; ring
  rw [hrew, hftc]
  have hsin : Complex.exp c - Complex.exp (-c) = 2 * Complex.I * (Real.sin a : ℂ) := by
    simp only [c]
    have hneg : -((a : ℂ) * Complex.I) = ((-a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg]
    push_cast
    ring
  have h1 : -c * ((1 : ℝ) : ℂ) = -c := by simp
  have h2 : -c * ((-1 : ℝ) : ℂ) = c := by simp
  rw [h1, h2]
  have hdiff : -c⁻¹ * Complex.exp (-c) - -c⁻¹ * Complex.exp c =
      c⁻¹ * (Complex.exp c - Complex.exp (-c)) := by ring
  rw [hdiff, hsin]
  simp only [c]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha, Complex.I_ne_zero]

private lemma radial_osc_zero_slice_bound {D M r : ℝ} (hD : 0 < D) (hM : 0 < M)
    (hr0 : 0 ≤ r) (hrD : r ≤ D) :
    ‖∫ z in (-1 : ℝ)..1,
      ((2 * π * M : ℝ) : ℂ) * Complex.I *
        ∫ ρ in (0 : ℝ)..D, (((r + ρ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((-2 * π * M * z * ρ : ℝ) : ℂ) * Complex.I)‖ ≤
      14 * D ^ 2 := by
  let G : ℝ → ℝ → ℂ := fun z ρ ↦
    (((r + ρ) ^ 2 : ℝ) : ℂ) * Complex.exp (((-2 * π * M * z * ρ : ℝ) : ℂ) * Complex.I)
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun q : ℝ × ℝ ↦ (((r + q.2) ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.add continuous_snd).pow 2)
    have h2 : Continuous (fun q : ℝ × ℝ ↦
        Complex.exp (((-2 * π * M * q.1 * q.2 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul continuous_snd)).mul continuous_const)
    exact h1.mul h2
  have hpull : (∫ z in (-1 : ℝ)..1, ((2 * π * M : ℝ) : ℂ) * Complex.I *
      ∫ ρ in (0 : ℝ)..D, G z ρ) =
      ((2 * π * M : ℝ) : ℂ) * Complex.I *
        ∫ ρ in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, G z ρ := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    have hinner : (fun z ↦ ∫ ρ in (0 : ℝ)..D, G z ρ) =
        fun z ↦ ∫ ρ in Ioo (0 : ℝ) D, G z ρ := by
      ext z; rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]
    rw [hinner]
    exact integral_Ioo_swap hG_cont
  rw [hpull]
  have heval : ∫ ρ in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, G z ρ =
      ∫ ρ in Ioo (0 : ℝ) D,
        ((((r + ρ) ^ 2 * (2 * Real.sin (2 * π * M * ρ) / (2 * π * M * ρ)) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpull_ρ : (∫ z in (-1 : ℝ)..1, G z ρ) =
        (((r + ρ) ^ 2 : ℝ) : ℂ) *
          ∫ z in (-1 : ℝ)..1, Complex.exp (((-(2 * π * M * ρ) * z : ℝ) : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      simp only [G]; congr 2; push_cast; ring
    rw [hpull_ρ]
    have ha_ne : 2 * π * M * ρ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hM.ne') hρ.1.ne'
    rw [integral_exp_neg_mul_I_Icc ha_ne]
    push_cast; ring
  rw [heval, ← integral_const_mul]
  have hint1_Icc : IntegrableOn (fun ρ : ℝ ↦ r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ))
      (uIcc 0 D) volume := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ r ^ 2 * (2 * π * M)) (uIcc 0 D) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' ?_ (Eventually.of_forall fun ρ ↦ ?_)
    · exact (measurable_const.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id')).measurable.div
          measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), abs_div]
      by_cases hρ : ρ = 0
      · rw [hρ, abs_zero, div_zero, mul_zero]; positivity
      · have hsin : |Real.sin (2 * π * M * ρ)| ≤ 2 * π * M * |ρ| := by
          calc |Real.sin (2 * π * M * ρ)| ≤ |2 * π * M * ρ| := by
                simpa using Real.abs_sin_sub_sin_le (2 * π * M * ρ) 0
            _ = 2 * π * M * |ρ| := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * M)]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (abs_pos.mpr hρ)).mpr hsin) (sq_nonneg r)
  have hint2_Icc : IntegrableOn (fun ρ : ℝ ↦ (2 * r + ρ) * Real.sin (2 * π * M * ρ))
      (uIcc 0 D) volume :=
    ((continuous_const.add continuous_id').mul
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_id'))).continuousOn.integrableOn_Icc
  have hreal_int : IntegrableOn
      (fun ρ : ℝ ↦ r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
        (2 * r + ρ) * Real.sin (2 * π * M * ρ)) (Ioo 0 D) volume :=
    (hint1_Icc.add hint2_Icc).mono_set (by rw [uIcc_of_le hD.le]; exact Ioo_subset_Icc_self)
  have hsimp : (∫ ρ in Ioo (0 : ℝ) D,
      ((2 * π * M : ℝ) : ℂ) * Complex.I *
        ((((r + ρ) ^ 2 * (2 * Real.sin (2 * π * M * ρ) / (2 * π * M * ρ)) : ℝ) : ℂ))) =
      ((2 : ℂ) * Complex.I) *
        ((∫ ρ in (0 : ℝ)..D,
          r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
            (2 * r + ρ) * Real.sin (2 * π * M * ρ) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]
    have hcast : ((∫ ρ in Ioo (0 : ℝ) D,
        r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
          (2 * r + ρ) * Real.sin (2 * π * M * ρ) : ℝ) : ℂ) =
        ∫ ρ in Ioo (0 : ℝ) D,
          ((r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
            (2 * r + ρ) * Real.sin (2 * π * M * ρ) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hreal_int).symm
    rw [hcast, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hρ_ne : ρ ≠ 0 := hρ.1.ne'
    have hM_ne : 2 * π * M ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hM.ne'
    have hreal : 2 * π * M * ((r + ρ) ^ 2 * (2 * Real.sin (2 * π * M * ρ) / (2 * π * M * ρ))) =
        2 * (r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
          (2 * r + ρ) * Real.sin (2 * π * M * ρ)) := by
      field_simp [hρ_ne, hM_ne]
      ring
    calc ((2 * π * M : ℝ) : ℂ) * Complex.I *
          (((r + ρ) ^ 2 * (2 * Real.sin (2 * π * M * ρ) / (2 * π * M * ρ)) : ℝ) : ℂ)
        = Complex.I * (((2 * π * M *
            ((r + ρ) ^ 2 * (2 * Real.sin (2 * π * M * ρ) / (2 * π * M * ρ))) : ℝ) : ℂ)) := by
          push_cast; ring
      _ = Complex.I * (((2 * (r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
            (2 * r + ρ) * Real.sin (2 * π * M * ρ)) : ℝ) : ℂ)) := by rw [hreal]
      _ = (2 : ℂ) * Complex.I *
            ((r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ) +
              (2 * r + ρ) * Real.sin (2 * π * M * ρ) : ℝ) : ℂ) := by push_cast; ring
  rw [hsimp, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  rw [intervalIntegral.integral_add hint1_Icc.intervalIntegrable hint2_Icc.intervalIntegrable]
  have hb1 : |∫ ρ in (0 : ℝ)..D, r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ)| ≤ 4 * D ^ 2 := by
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hcov : (∫ ρ in (0 : ℝ)..D, Real.sin (2 * π * M * ρ) / ρ) =
        ∫ t in (0 : ℝ)..(2 * π * M * D), Real.sin t / t := by
      have hM_ne : 2 * π * M ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hM.ne'
      have hrew : (∫ ρ in (0 : ℝ)..D, Real.sin (2 * π * M * ρ) / ρ) =
          (2 * π * M) * ∫ ρ in (0 : ℝ)..D, Real.sin (2 * π * M * ρ) / (2 * π * M * ρ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
        by_cases hρ : ρ = 0
        · simp [hρ]
        · field_simp [hM_ne, hρ]
      rw [hrew, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_left (fun t ↦ Real.sin t / t) (2 * π * M),
        mul_zero]
    rw [hcov]
    have hdir := abs_integral_sin_div_le (by positivity : 0 ≤ 2 * π * M * D)
    have hr2 : r ^ 2 ≤ D ^ 2 := by nlinarith
    nlinarith [abs_nonneg (∫ t in (0 : ℝ)..(2 * π * M * D), Real.sin t / t)]
  have hb2 : |∫ ρ in (0 : ℝ)..D, (2 * r + ρ) * Real.sin (2 * π * M * ρ)| ≤ 3 * D ^ 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := D)
      (f := fun ρ ↦ (2 * r + ρ) * Real.sin (2 * π * M * ρ)) (C := 3 * D) fun ρ hρ ↦ by
        rw [uIoc_of_le hD.le] at hρ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hρ.1])]
        have hsin : |Real.sin (2 * π * M * ρ)| ≤ 1 := Real.abs_sin_le_one _
        nlinarith [hρ.1, hρ.2]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hD.le] at hle
    nlinarith
  have hsum : |(∫ ρ in (0 : ℝ)..D, r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ)) +
      ∫ ρ in (0 : ℝ)..D, (2 * r + ρ) * Real.sin (2 * π * M * ρ)| ≤ 7 * D ^ 2 := by
    calc _ ≤ |∫ ρ in (0 : ℝ)..D, r ^ 2 * (Real.sin (2 * π * M * ρ) / ρ)| +
            |∫ ρ in (0 : ℝ)..D, (2 * r + ρ) * Real.sin (2 * π * M * ρ)| := abs_add_le _ _
      _ ≤ 7 * D ^ 2 := by linarith
  linarith

/-- **Uniform gradient Fourier multiplier bound for the Bogovskii frequency-slice kernel**:
for all `D > 0`, `ξ, η ∈ ℝ³`, and `j ∈ Fin 3`,
$$2\pi \|\eta\|\, \|\widehat{K_{D, \xi, j}}(\eta)\| \le
  (28\pi + 36\pi\sqrt{2})\, D^3 (1 + 2\pi D \|\xi\|).$$ -/
theorem mul_norm_fourier_bogovskiiKernel_le {D : ℝ} (hD : 0 < D)
    (ξ η : Euclid3) (j : Fin 3) :
    2 * π * ‖η‖ * ‖𝓕 (bogovskiiKernel D ξ j) η‖ ≤
      (28 * π + 36 * π * Real.sqrt 2) * D ^ 3 * (1 + 2 * π * D * ‖ξ‖) := by
  by_cases hη : η = 0
  · simp only [hη, norm_zero, mul_zero, zero_mul]
    positivity
  · set M : ℝ := ‖η‖
    have hM : 0 < M := norm_pos_iff.mpr hη
    obtain ⟨Q, hQ⟩ := exists_ortho_e2_eq η hη
    have hQ_symm_η : Q.symm η = M • EuclideanSpace.single 2 1 := by
      apply Q.injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hQ, smul_smul,
        mul_inv_cancel₀ hM.ne', one_smul]
    have hinner_Q : ∀ p : Euclid3, ⟪Q (hatBoxMap p), η⟫ = M * p 0 * p 1 := fun p ↦ by
      have h1 : ⟪Q (hatBoxMap p), η⟫ = ⟪hatBoxMap p, Q.symm η⟫ := by
        simpa using Q.inner_map_eq_flip (hatBoxMap p) η
      rw [h1, hQ_symm_η, real_inner_smul_right, EuclideanSpace.inner_single_right,
        hatBoxMap_apply_two, starRingEnd_apply, star_trivial]
      ring
    -- Step 1: Rotate Fourier integral by Q and change to hat-box coordinates
    have hF_rot : 𝓕 (bogovskiiKernel D ξ j) η =
        ∫ h in ball (0 : Euclid3) D,
          𝐞 (-⟪Q h, η⟫) • bogovskiiKernel D ξ j (Q h) := by
      rw [Real.fourier_eq]
      have hmp := (show MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume from
        Q.measurePreserving).integral_comp'
        (g := fun h ↦ 𝐞 (-⟪h, η⟫) • bogovskiiKernel D ξ j h)
      change (∫ h, 𝐞 (-⟪Q h, η⟫) • bogovskiiKernel D ξ j (Q h)) =
        ∫ h, 𝐞 (-⟪h, η⟫) • bogovskiiKernel D ξ j h at hmp
      rw [← hmp, ← integral_indicator measurableSet_ball]
      congr 1; ext h
      by_cases hh : h ∈ ball (0 : Euclid3) D
      · simp [hh]
      · have hQh : Q h ∉ ball (0 : Euclid3) D := by
          simpa [mem_ball_zero_iff, Q.norm_map] using hh
        simp [hh, bogovskiiKernel_of_notMem_ball hQh]
    have hint_rot : IntegrableOn (fun h ↦ 𝐞 (-⟪Q h, η⟫) • bogovskiiKernel D ξ j (Q h))
        (ball 0 D) volume := by
      have hint_all : Integrable (fun h ↦ 𝐞 (-⟪Q h, η⟫) • bogovskiiKernel D ξ j (Q h))
          volume := by
        have hcomp : Integrable (fun h ↦ bogovskiiKernel D ξ j (Q h)) volume :=
          (Q.measurePreserving.integrable_comp_emb Q.toHomeomorph.measurableEmbedding).mpr
            (integrable_bogovskiiKernel hD ξ j)
        refine hcomp.norm.mono' ?_ (Eventually.of_forall fun h ↦ by simp [Circle.smul_def])
        have hcont_char : Continuous (fun h : Euclid3 ↦ (𝐞 (-⟪Q h, η⟫) : ℂ)) := by
          have : (fun h : Euclid3 ↦ (𝐞 (-⟪Q h, η⟫) : ℂ)) =
              fun h ↦ Complex.exp (((2 * π * (-⟪Q h, η⟫) : ℝ) : ℂ) * Complex.I) := by
            ext h; exact Real.fourierChar_apply _
          rw [this]
          exact Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (Q.continuous.inner continuous_const).neg)).mul
              continuous_const)
        have hsmul : (fun h : Euclid3 ↦ 𝐞 (-⟪Q h, η⟫) • bogovskiiKernel D ξ j (Q h)) =
            fun h ↦ (𝐞 (-⟪Q h, η⟫) : ℂ) * bogovskiiKernel D ξ j (Q h) := by
          ext h; simp [Circle.smul_def]
        rw [hsmul]
        exact hcont_char.aestronglyMeasurable.mul hcomp.aestronglyMeasurable
      exact hint_all.integrableOn
    -- Define the 4-variable continuous factors A(z, α, r) and K(r, z, ρ)
    let A : ℝ → ℝ → ℝ → ℂ := fun z α r ↦
      ((Q (hatBoxUnit z α) j : ℝ) : ℂ) *
        Complex.exp ((2 * π * r * ⟪Q (hatBoxUnit z α), ξ⟫ : ℝ) * Complex.I)
    let K : ℝ → ℝ → ℝ → ℂ := fun r z ρ ↦
      (((r + ρ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((-2 * π * M * z * ρ : ℝ) : ℂ) * Complex.I)
    have hA_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ A q.1.1 q.1.2 q.2) := by
      have hQθ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Q (hatBoxUnit q.1.1 q.1.2)) :=
        Q.continuous.comp (continuous_hatBoxUnit.comp continuous_fst)
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          ((Q (hatBoxUnit q.1.1 q.1.2) j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp hQθ)
      have hc2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          Complex.exp ((2 * π * q.2 * ⟪Q (hatBoxUnit q.1.1 q.1.2), ξ⟫ : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_snd).mul (hQθ.inner continuous_const))).mul
            continuous_const)
      exact hc1.mul hc2
    have hK_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ K q.1.1 q.1.2 q.2) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (((q.1.1 + q.2) ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((continuous_fst.comp continuous_fst).add continuous_snd).pow 2)
      have hc2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          Complex.exp (((-2 * π * M * q.1.2 * q.2 : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_snd.comp continuous_fst)).mul continuous_snd)).mul
            continuous_const)
      exact hc1.mul hc2
    -- Rewrite Fourier integral as iterated integral over (ρ, z, α, r)
    have hF_iter : 𝓕 (bogovskiiKernel D ξ j) η =
        ∫ ρ in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π,
          ∫ r in Ioo (0 : ℝ) D, A z α r * K r z ρ := by
      rw [hF_rot, integral_ball_eq_hatBox hint_rot]
      have hhat_int : IntegrableOn
          (fun p : Euclid3 ↦ (p 0 ^ 2) • (𝐞 (-⟪Q (hatBoxMap p), η⟫) •
            bogovskiiKernel D ξ j (Q (hatBoxMap p)))) (hatBoxDomain D) volume :=
        integrableOn_ball_iff_hatBox.mp hint_rot
      have hpt_eq : ∀ p ∈ hatBoxDomain D,
          (p 0 ^ 2) • (𝐞 (-⟪Q (hatBoxMap p), η⟫) •
            bogovskiiKernel D ξ j (Q (hatBoxMap p))) =
          ∫ r in Ioo (0 : ℝ) D, A (p 1) (p 2) r * K r (p 1) (p 0) := fun p hp ↦ by
        rw [smul_comm, bogovskiiKernel_on_hatBox hD ξ j Q hp, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply, hinner_Q p, intervalIntegral.integral_of_le hD.le,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        simp only [A, K]
        have hexp : Complex.exp (↑(2 * π * -(M * p 0 * p 1)) * Complex.I) =
            Complex.exp (((-2 * π * M * p 1 * p 0 : ℝ) : ℂ) * Complex.I) := by
          congr 1; push_cast; ring
        rw [hexp]; ring
      rw [setIntegral_congr_fun (isOpen_hatBoxDomain D).measurableSet hpt_eq]
      have hint_AK : IntegrableOn
          (fun p : Euclid3 ↦ ∫ r in Ioo (0 : ℝ) D, A (p 1) (p 2) r * K r (p 1) (p 0))
          (hatBoxDomain D) volume :=
        hhat_int.congr_fun hpt_eq (isOpen_hatBoxDomain D).measurableSet
      rw [hatBoxDomain_eq] at hint_AK ⊢
      have hbox := integral_euclid3_box measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
        hint_AK
      simpa using hbox
    -- Step 2: Reorder (ρ, z, α, r) -> (α, r, z, ρ) via 5 Fubini swaps
    have hF_swap : 𝓕 (bogovskiiKernel D ξ j) η =
        ∫ α in Ioo (-π) π, ∫ r in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1,
          ∫ ρ in Ioo (0 : ℝ) D, A z α r * K r z ρ := by
      rw [hF_iter]
      have hF4_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
          A q.1.1.2 q.1.2 q.2 * K q.2 q.1.1.2 q.1.1.1) := by
        have h1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ A q.1.1.2 q.1.2 q.2) :=
          hA_cont.comp
            (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
        have h2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ K q.2 q.1.1.2 q.1.1.1) :=
          hK_cont.comp
            ((continuous_snd.prodMk
              (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
              (continuous_fst.comp (continuous_fst.comp continuous_fst)))
        exact h1.mul h2
      have h1 : ∀ ρ, (∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π,
            ∫ r in Ioo (0 : ℝ) D, A z α r * K r z ρ) =
          ∫ α in Ioo (-π) π, ∫ z in Ioo (-1 : ℝ) 1,
            ∫ r in Ioo (0 : ℝ) D, A z α r * K r z ρ := fun ρ ↦
        integral_Ioo_swap (continuous_setIntegral_Ioo (hF4_cont.comp
          (((continuous_const.prodMk (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
      simp_rw [h1]
      have h2_cont : Continuous (Function.uncurry fun ρ α ↦
          ∫ z in Ioo (-1 : ℝ) 1, ∫ r in Ioo (0 : ℝ) D, A z α r * K r z ρ) :=
        continuous_setIntegral_Ioo (G := fun (q : ℝ × ℝ) (z : ℝ) ↦
          ∫ r in Ioo (0 : ℝ) D, A z q.2 r * K r z q.1)
          (continuous_setIntegral_Ioo (hF4_cont.comp
            ((((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_fst)).prodMk
              (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
              continuous_snd)))
      rw [integral_Ioo_swap h2_cont]
      refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      have h3 : ∀ ρ, (∫ z in Ioo (-1 : ℝ) 1, ∫ r in Ioo (0 : ℝ) D, A z α r * K r z ρ) =
          ∫ r in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, A z α r * K r z ρ := fun ρ ↦
        integral_Ioo_swap (hF4_cont.comp
          (((continuous_const.prodMk continuous_fst).prodMk continuous_const).prodMk
            continuous_snd))
      simp_rw [h3]
      have h4_cont : Continuous (Function.uncurry fun ρ r ↦
          ∫ z in Ioo (-1 : ℝ) 1, A z α r * K r z ρ) :=
        continuous_setIntegral_Ioo (hF4_cont.comp
          ((((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            continuous_const).prodMk (continuous_snd.comp continuous_fst)))
      rw [integral_Ioo_swap h4_cont]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      exact integral_Ioo_swap (hF4_cont.comp
        (((continuous_fst.prodMk continuous_snd).prodMk continuous_const).prodMk continuous_const))
    -- Step 3: Multiply by 2πMi and estimate each (α, r) slice via z = 0 splitting
    have hnorm_lhs : 2 * π * ‖η‖ * ‖𝓕 (bogovskiiKernel D ξ j) η‖ =
        ‖((2 * π * M : ℝ) : ℂ) * Complex.I * 𝓕 (bogovskiiKernel D ξ j) η‖ := by
      rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), Complex.norm_I, mul_one]
    rw [hnorm_lhs, hF_swap]
    let Irad : ℝ → ℝ → ℂ := fun r z ↦
      ((2 * π * M : ℝ) : ℂ) * Complex.I * ∫ ρ in (0 : ℝ)..D, K r z ρ
    have hpull_I : ((2 * π * M : ℝ) : ℂ) * Complex.I *
        ∫ α in Ioo (-π) π, ∫ r in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1,
          ∫ ρ in Ioo (0 : ℝ) D, A z α r * K r z ρ =
        ∫ α in Ioo (-π) π, ∫ r in Ioo (0 : ℝ) D,
          ∫ z in (-1 : ℝ)..1, A z α r * Irad r z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [← integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      simp only [Irad]
      rw [integral_const_mul, intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]
      ring
    rw [hpull_I]
    have hslice : ∀ α ∈ Ioo (-π) π, ∀ r ∈ Ioo (0 : ℝ) D,
        ‖∫ z in (-1 : ℝ)..1, A z α r * Irad r z‖ ≤
          (14 + 18 * Real.sqrt 2) * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) := fun α _ r hr ↦ by
      have hr0 : 0 < r := hr.1
      have hIrad_cont : Continuous (fun z : ℝ ↦ Irad r z) := by
        have heq : (fun z : ℝ ↦ Irad r z) =
            fun z ↦ ((2 * π * M : ℝ) : ℂ) * Complex.I * ∫ ρ in Ioo (0 : ℝ) D, K r z ρ := by
          ext z; simp only [Irad]
          rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo]
        rw [heq]
        exact continuous_const.mul (continuous_setIntegral_Ioo
          (hK_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))
      have hA_cont_z : Continuous (fun z : ℝ ↦ A z α r) :=
        hA_cont.comp ((continuous_id'.prodMk continuous_const).prodMk continuous_const)
      have hsplit : (∫ z in (-1 : ℝ)..1, A z α r * Irad r z) =
          A 0 α r * (∫ z in (-1 : ℝ)..1, Irad r z) +
            ∫ z in (-1 : ℝ)..1, (A z α r - A 0 α r) * Irad r z := by
        have hi1 : IntervalIntegrable (fun z ↦ A 0 α r * Irad r z) volume (-1) 1 :=
          (continuous_const.mul hIrad_cont).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun z ↦ (A z α r - A 0 α r) * Irad r z) volume (-1) 1 :=
          ((hA_cont_z.sub continuous_const).mul hIrad_cont).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun z _ ↦ by ring
      rw [hsplit]
      have hA0_norm : ‖A 0 α r‖ ≤ 1 := by
        simp only [A, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        calc |Q (hatBoxUnit 0 α) j| = ‖Q (hatBoxUnit 0 α) j‖ := rfl
          _ ≤ ‖Q (hatBoxUnit 0 α)‖ := PiLp.norm_apply_le _ j
          _ = ‖hatBoxUnit 0 α‖ := Q.norm_map _
          _ = 1 := norm_hatBoxUnit ⟨by norm_num, by norm_num⟩ α
      have hterm1 : ‖A 0 α r * ∫ z in (-1 : ℝ)..1, Irad r z‖ ≤ 14 * D ^ 2 := by
        rw [Complex.norm_mul]
        have hzero := radial_osc_zero_slice_bound hD hM hr.1.le hr.2.le
        nlinarith [norm_nonneg (∫ z in (-1 : ℝ)..1, Irad r z)]
      have hdiff_bd : ∀ z ∈ Icc (-1 : ℝ) 1,
          ‖A z α r - A 0 α r‖ ≤ Real.sqrt 2 * (1 + 2 * π * D * ‖ξ‖) * |z| := fun z hz ↦ by
        let u : ℝ → ℂ := fun t ↦ ((Q (hatBoxUnit t α) j : ℝ) : ℂ)
        let E : ℝ → ℂ := fun t ↦
          Complex.exp ((2 * π * r * ⟪Q (hatBoxUnit t α), ξ⟫ : ℝ) * Complex.I)
        have hdecomp : A z α r - A 0 α r = (u z - u 0) * E z + u 0 * (E z - E 0) := by
          simp only [A, u, E]; ring
        have hθ_lip : ‖Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α)‖ ≤ Real.sqrt 2 * |z| := by
          rw [← map_sub, Q.norm_map]
          exact norm_hatBoxUnit_sub_zero_le hz α
        have hu_diff : ‖u z - u 0‖ ≤ Real.sqrt 2 * |z| := by
          have : u z - u 0 = (((Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α)) j : ℝ) : ℂ) := by
            simp [u, PiLp.sub_apply]
          rw [this, Complex.norm_real, Real.norm_eq_abs]
          exact (PiLp.norm_apply_le (Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α)) j).trans hθ_lip
        have hE_norm : ‖E z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        have hu0_norm : ‖u 0‖ ≤ 1 := by
          simp only [u, Complex.norm_real, Real.norm_eq_abs]
          calc |Q (hatBoxUnit 0 α) j| = ‖Q (hatBoxUnit 0 α) j‖ := rfl
            _ ≤ ‖Q (hatBoxUnit 0 α)‖ := PiLp.norm_apply_le _ j
            _ = ‖hatBoxUnit 0 α‖ := Q.norm_map _
            _ = 1 := norm_hatBoxUnit ⟨by norm_num, by norm_num⟩ α
        have hE_diff : ‖E z - E 0‖ ≤ 2 * π * D * ‖ξ‖ * (Real.sqrt 2 * |z|) := by
          refine (norm_exp_mul_I_sub_le _ _).trans ?_
          have hsub : 2 * π * r * ⟪Q (hatBoxUnit z α), ξ⟫ -
              2 * π * r * ⟪Q (hatBoxUnit 0 α), ξ⟫ =
              2 * π * r * ⟪Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α), ξ⟫ := by
            rw [inner_sub_left]; ring
          rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * r)]
          have hcs : |⟪Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α), ξ⟫| ≤
              ‖Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α)‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
          have h1 : 2 * π * r * |⟪Q (hatBoxUnit z α) - Q (hatBoxUnit 0 α), ξ⟫| ≤
              2 * π * r * (Real.sqrt 2 * |z| * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul_of_nonneg_right hθ_lip (norm_nonneg ξ))) (by positivity)
          have h2 : 2 * π * r * (Real.sqrt 2 * |z| * ‖ξ‖) ≤
              2 * π * D * (Real.sqrt 2 * |z| * ‖ξ‖) :=
            mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, hr.2]) (by positivity)
          linarith
        rw [hdecomp]
        calc ‖(u z - u 0) * E z + u 0 * (E z - E 0)‖
            ≤ ‖(u z - u 0) * E z‖ + ‖u 0 * (E z - E 0)‖ := norm_add_le _ _
          _ = ‖u z - u 0‖ * 1 + ‖u 0‖ * ‖E z - E 0‖ := by
              rw [Complex.norm_mul, Complex.norm_mul, hE_norm]
          _ ≤ Real.sqrt 2 * |z| + 1 * (2 * π * D * ‖ξ‖ * (Real.sqrt 2 * |z|)) := by
              nlinarith [norm_nonneg (E z - E 0), norm_nonneg (u 0)]
          _ = Real.sqrt 2 * (1 + 2 * π * D * ‖ξ‖) * |z| := by ring
      have hterm2 : ‖∫ z in (-1 : ℝ)..1, (A z α r - A 0 α r) * Irad r z‖ ≤
          18 * Real.sqrt 2 * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
          (f := fun z ↦ (A z α r - A 0 α r) * Irad r z)
          (C := 9 * Real.sqrt 2 * D ^ 2 * (1 + 2 * π * D * ‖ξ‖)) fun z hz ↦ by
            rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
            by_cases hz0 : z = 0
            · simp only [hz0, sub_self, zero_mul, norm_zero]
              positivity
            · rw [Complex.norm_mul]
              have h1 := hdiff_bd z ⟨hz.1.le, hz.2⟩
              have h2 := radial_osc_ibp_bound hD hM hr.1.le hr.2.le hz0
              have hmul : ‖A z α r - A 0 α r‖ * ‖Irad r z‖ ≤
                  (Real.sqrt 2 * (1 + 2 * π * D * ‖ξ‖) * |z|) * (9 * D ^ 2 / |z|) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              have hsimp_z : (Real.sqrt 2 * (1 + 2 * π * D * ‖ξ‖) * |z|) * (9 * D ^ 2 / |z|) =
                  9 * Real.sqrt 2 * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) := by
                have hz_abs : |z| ≠ 0 := abs_ne_zero.mpr hz0
                field_simp [hz_abs]
              linarith
        have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
        rw [hlen] at hle
        linarith
      calc ‖A 0 α r * (∫ z in (-1 : ℝ)..1, Irad r z) +
              ∫ z in (-1 : ℝ)..1, (A z α r - A 0 α r) * Irad r z‖
          ≤ ‖A 0 α r * ∫ z in (-1 : ℝ)..1, Irad r z‖ +
              ‖∫ z in (-1 : ℝ)..1, (A z α r - A 0 α r) * Irad r z‖ := norm_add_le _ _
        _ ≤ 14 * D ^ 2 + 18 * Real.sqrt 2 * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) := by linarith
        _ ≤ 14 * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) +
              18 * Real.sqrt 2 * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) := by
            have h1le : 1 ≤ 1 + 2 * π * D * ‖ξ‖ := by
              linarith [show 0 ≤ 2 * π * D * ‖ξ‖ by positivity]
            nlinarith
        _ = (14 + 18 * Real.sqrt 2) * D ^ 2 * (1 + 2 * π * D * ‖ξ‖) := by ring
    -- Step 4: Integrate slice bound over r ∈ (0, D) and α ∈ (-π, π)
    set Cslice : ℝ := (14 + 18 * Real.sqrt 2) * D ^ 2 * (1 + 2 * π * D * ‖ξ‖)
    have hr_bd : ∀ α ∈ Ioo (-π) π,
        ‖∫ r in Ioo (0 : ℝ) D, ∫ z in (-1 : ℝ)..1, A z α r * Irad r z‖ ≤ Cslice * D := by
      intro α hα
      have hle := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) D)
        (C := Cslice) (hs := measure_Ioo_lt_top (μ := (volume : Measure ℝ)))
        (fun r hr ↦ hslice α hα r hr)
      have hvol : volume.real (Ioo (0 : ℝ) D) = D := by
        rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hD.le]
      rw [hvol] at hle
      linarith
    have hα_bd : ‖∫ α in Ioo (-π) π, ∫ r in Ioo (0 : ℝ) D,
        ∫ z in (-1 : ℝ)..1, A z α r * Irad r z‖ ≤ Cslice * D * (2 * π) := by
      have hle := norm_setIntegral_le_of_norm_le_const (s := Ioo (-π) π)
        (C := Cslice * D) (hs := measure_Ioo_lt_top (μ := (volume : Measure ℝ)))
        (fun α hα ↦ hr_bd α hα)
      have hvol : volume.real (Ioo (-π) π) = 2 * π := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
      rw [hvol] at hle
      nlinarith
    calc ‖∫ α in Ioo (-π) π, ∫ r in Ioo (0 : ℝ) D,
            ∫ z in (-1 : ℝ)..1, A z α r * Irad r z‖
        ≤ Cslice * D * (2 * π) := hα_bd
      _ = (28 * π + 36 * π * Real.sqrt 2) * D ^ 3 * (1 + 2 * π * D * ‖ξ‖) := by
          simp only [Cslice]; ring

end FourierMultiplierBound

/-! ### Part 2: Elementary $L^2$ Bochner–Minkowski Inequality -/

section BochnerMinkowski

/-- Elementary $L^2$ Bochner–Minkowski inequality for weighted parameter integrals:
if `F : α → β → E` is jointly `AEStronglyMeasurable`, `w : α → ℝ` is nonnegative and integrable,
`F a b = 0` whenever `w a = 0`, and `‖F a‖_{L^2(ν)} ≤ C * w a` for every `a`, then
`‖fun b ↦ ∫ a, F a b ∂μ‖_{L^2(ν)} ≤ C * ∫ a, w a ∂μ`. -/
theorem eLpNorm_integral_two_le {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : α → β → E} {w : α → ℝ} {C : ℝ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_int : Integrable w μ) (hC : 0 ≤ C)
    (hzero : ∀ a b, w a = 0 → F a b = 0)
    (hbound : ∀ a, eLpNorm (F a) 2 ν ≤ ENNReal.ofReal (C * w a)) :
    eLpNorm (fun b ↦ ∫ a, F a b ∂μ) 2 ν ≤ ENNReal.ofReal (C * ∫ a, w a ∂μ) := by
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_neTop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hint_meas : AEStronglyMeasurable (fun b ↦ ∫ a, F a b ∂μ) ν :=
    hF_meas.prod_swap.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne0 h2_neTop hint_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  let g : α → β → ℝ≥0∞ := fun a b ↦ ‖F a b‖ₑ / ENNReal.ofReal (w a)
  have hfac : ∀ a b, ‖F a b‖ₑ = ENNReal.ofReal (w a) * g a b := fun a b ↦ by
    by_cases hw : w a = 0
    · simp [g, hw, hzero a b hw]
    · have hw_pos : 0 < w a := lt_of_le_of_ne (hw_nonneg a) (Ne.symm hw)
      have hne0 : ENNReal.ofReal (w a) ≠ 0 := (ENNReal.ofReal_pos.mpr hw_pos).ne'
      dsimp only [g]
      rw [mul_comm, ENNReal.div_mul_cancel hne0 ENNReal.ofReal_ne_top]
  have hIw : ∫⁻ a, ENNReal.ofReal (w a) ∂μ = ENNReal.ofReal (∫ a, w a ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nonneg)).symm
  have hw_prod_meas : AEMeasurable (fun p : α × β ↦ ENNReal.ofReal (w p.1)) (μ.prod ν) :=
    (hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hg_prod_meas : AEMeasurable (Function.uncurry g) (μ.prod ν) :=
    hF_meas.eNorm.div hw_prod_meas
  have hterm_prod_meas : AEMeasurable
      (fun p : α × β ↦ ENNReal.ofReal (w p.1) * g p.1 p.2 ^ (2 : ℝ)) (μ.prod ν) :=
    hw_prod_meas.mul (hg_prod_meas.pow_const _)
  have hg_ae_b : ∀ᵐ b ∂ν, AEMeasurable (fun a ↦ g a b) μ := by
    have hswap : AEMeasurable (fun q : β × α ↦ g q.2 q.1) (ν.prod μ) :=
      hg_prod_meas.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    filter_upwards [Measure.ae_ae_of_ae_prod hswap.ae_eq_mk] with b hb
    exact ⟨fun a ↦ hswap.mk _ (b, a), hswap.measurable_mk.comp measurable_prodMk_left, hb⟩
  have hpt : ∀ᵐ b ∂ν, ‖∫ a, F a b ∂μ‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ a, ENNReal.ofReal (w a) ∂μ) *
        ∫⁻ a, ENNReal.ofReal (w a) * g a b ^ (2 : ℝ) ∂μ := by
    filter_upwards [hg_ae_b] with b hgb
    have hnorm : ‖∫ a, F a b ∂μ‖ₑ ≤ ∫⁻ a, ‖F a b‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    have hrpow : ‖∫ a, F a b ∂μ‖ₑ ^ (2 : ℝ) ≤ (∫⁻ a, ‖F a b‖ₑ ∂μ) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hnorm (by norm_num)
    refine hrpow.trans ?_
    have hsplit : ∫⁻ a, ‖F a b‖ₑ ∂μ =
        ∫⁻ a, (ENNReal.ofReal (w a) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (w a) ^ (1 / 2 : ℝ) * g a b) ∂μ := by
      refine lintegral_congr fun a ↦ ?_
      rw [hfac a b, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [hsplit]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun a ↦ ENNReal.ofReal (w a) ^ (1 / 2 : ℝ))
      (g := fun a ↦ ENNReal.ofReal (w a) ^ (1 / 2 : ℝ) * g a b)
      ((hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const _)
      (((hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const _).mul hgb)
    have hsq : (∫⁻ a, ENNReal.ofReal (w a) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (w a) ^ (1 / 2 : ℝ) * g a b) ∂μ) ^ (2 : ℝ) ≤
        ((∫⁻ a, (ENNReal.ofReal (w a) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ a, (ENNReal.ofReal (w a) ^ (1 / 2 : ℝ) * g a b) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^
          (2 : ℝ) := ENNReal.rpow_le_rpow hholder (by norm_num)
    refine hsq.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
    congr 1
    · refine lintegral_congr fun a ↦ by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    · refine lintegral_congr fun a ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hslice_g : ∀ a, ∫⁻ b, g a b ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal C ^ (2 : ℝ) := fun a ↦ by
    by_cases hw : w a = 0
    · have h0 : ∀ b, g a b = 0 := fun b ↦ by simp [g, hw, hzero a b hw]
      simp [h0]
    · have hw_pos : 0 < w a := lt_of_le_of_ne (hw_nonneg a) (Ne.symm hw)
      have hFa_meas : AEStronglyMeasurable (F a) ν :=
        aestronglyMeasurable_of_eLpNorm_ne_top
          ((hbound a).trans_lt ENNReal.ofReal_lt_top).ne
      have hbd_sq : ∫⁻ b, ‖F a b‖ₑ ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal (C * w a) ^ (2 : ℝ) := by
        have hb := hbound a
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne0 h2_neTop hFa_meas] at hb
        simp only [ENNReal.toReal_ofNat, one_div] at hb
        have hsq := ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 2)
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one] at hsq
      have hdiv : ∫⁻ b, g a b ^ (2 : ℝ) ∂ν =
          (∫⁻ b, ‖F a b‖ₑ ^ (2 : ℝ) ∂ν) / ENNReal.ofReal (w a) ^ (2 : ℝ) := by
        simp only [g]
        have h1 : ∀ b, (‖F a b‖ₑ / ENNReal.ofReal (w a)) ^ (2 : ℝ) =
            ‖F a b‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal (w a) ^ (2 : ℝ))⁻¹ := fun b ↦ by
          rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
        simp_rw [h1]
        rw [div_eq_mul_inv, lintegral_mul_const']
        exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hw_pos)
          ENNReal.ofReal_ne_top).ne'
      rw [hdiv]
      calc (∫⁻ b, ‖F a b‖ₑ ^ (2 : ℝ) ∂ν) / ENNReal.ofReal (w a) ^ (2 : ℝ)
          ≤ ENNReal.ofReal (C * w a) ^ (2 : ℝ) / ENNReal.ofReal (w a) ^ (2 : ℝ) :=
            ENNReal.div_le_div_right hbd_sq _
        _ = (ENNReal.ofReal C ^ (2 : ℝ) * ENNReal.ofReal (w a) ^ (2 : ℝ)) /
              ENNReal.ofReal (w a) ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        _ = ENNReal.ofReal C ^ (2 : ℝ) := by
            refine ENNReal.mul_div_cancel_right ?_ ?_
            · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hw_pos) ENNReal.ofReal_ne_top).ne'
            · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hint_sq : ∫⁻ b, ‖∫ a, F a b ∂μ‖ₑ ^ (2 : ℝ) ∂ν ≤
      (ENNReal.ofReal (C * ∫ a, w a ∂μ)) ^ (2 : ℝ) := by
    calc ∫⁻ b, ‖∫ a, F a b ∂μ‖ₑ ^ (2 : ℝ) ∂ν
        ≤ ∫⁻ b, (∫⁻ a, ENNReal.ofReal (w a) ∂μ) *
            ∫⁻ a, ENNReal.ofReal (w a) * g a b ^ (2 : ℝ) ∂μ ∂ν := lintegral_mono_ae hpt
      _ = (∫⁻ a, ENNReal.ofReal (w a) ∂μ) *
            ∫⁻ b, ∫⁻ a, ENNReal.ofReal (w a) * g a b ^ (2 : ℝ) ∂μ ∂ν :=
          lintegral_const_mul' _ _ (by rw [hIw]; exact ENNReal.ofReal_ne_top)
      _ = (∫⁻ a, ENNReal.ofReal (w a) ∂μ) *
            ∫⁻ a, ∫⁻ b, ENNReal.ofReal (w a) * g a b ^ (2 : ℝ) ∂ν ∂μ := by
          congr 1
          exact (lintegral_lintegral_swap hterm_prod_meas).symm
      _ ≤ (∫⁻ a, ENNReal.ofReal (w a) ∂μ) *
            ∫⁻ a, ENNReal.ofReal (w a) * ENNReal.ofReal C ^ (2 : ℝ) ∂μ := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun a ↦ ?_) bot_le
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (hslice_g a) bot_le
      _ = (∫⁻ a, ENNReal.ofReal (w a) ∂μ) *
            ((∫⁻ a, ENNReal.ofReal (w a) ∂μ) * ENNReal.ofReal C ^ (2 : ℝ)) := by
          congr 1
          exact lintegral_mul_const' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      _ = (ENNReal.ofReal (C * ∫ a, w a ∂μ)) ^ (2 : ℝ) := by
          rw [hIw, ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          have hsq : ENNReal.ofReal (∫ a, w a ∂μ) ^ (2 : ℝ) =
              ENNReal.ofReal (∫ a, w a ∂μ) * ENNReal.ofReal (∫ a, w a ∂μ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
          rw [hsq]
          ring
  have hr := ENNReal.rpow_le_rpow hint_sq (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hr

end BochnerMinkowski

end TauCeti.PDE
