/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoUnique

/-!
# Collisional $L^1$ Exponential-Weight Grönwall Estimates for Boltzmann Equations

Provides the velocity-space collision-operator $L^1$ exponential-weight Grönwall estimates used
for propagating non-negativity and uniqueness of periodic Boltzmann solutions with Grad cutoff
kernels:

## Main declarations

- `PaperLib.MeasureTheory.boltzmannLossIntegral_abs_le_of_exp`: pointwise quadratic bound on the
  Boltzmann loss integral under Gaussian velocity decay.
- `PaperLib.MeasureTheory.collision_phiNeg_integral_le`: smoothed negative-part
  ($\phi_{\mathrm{neg}}$) collision Grönwall estimate for propagating non-negativity.
- `PaperLib.MeasureTheory.collision_phiAbs_integral_le`: smoothed absolute-difference
  ($\phi_{\mathrm{abs}}$) collision Grönwall estimate for $L^1$ uniqueness.
-/

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace PaperLib.MeasureTheory

section CollisionEntropyEstimates

private lemma integral_comp_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (hf : MeasurePreserving f μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    (∫ x, g (f x) ∂μ) = ∫ x, g x ∂μ := by
  have hmp := hf.map_eq
  calc (∫ x, g (f x) ∂μ) = ∫ y, g y ∂Measure.map f μ :=
        (integral_map hf.measurable.aemeasurable
          (by rw [hmp]; exact hg.aestronglyMeasurable)).symm
    _ = ∫ x, g x ∂μ := by rw [hmp]

private noncomputable def swapTripleMap (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  fun q ↦ ((q.1.2, q.1.1), q.2)

private lemma measurePreserving_swapTripleMap (d : ℕ) :
    MeasurePreserving (swapTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).prod
    (MeasurePreserving.id (sphereSurfaceMeasure d))

/-- Pointwise quadratic growth bound for the Boltzmann loss integral of a function satisfying a
Gaussian velocity decay estimate. -/
public lemma boltzmannLossIntegral_abs_le_of_exp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {K_ker : ℝ}
    (hK_ker : ∀ vStar : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
          Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
        K_ker * (1 + ‖vStar‖ ^ 2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf_bd : ∀ w, |f w| ≤ C_f * Real.exp (-‖w‖ ^ 2 / 4))
    (v : EuclideanSpace ℝ (Fin d))
    (hloss : Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
      volume) :
    |∫ vStar,
        boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v vStar| ≤
      C_f * K_ker * (1 + ‖v‖ ^ 2) := by
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  have hker_int := (hK_ker v).1
  have hker_le := (hK_ker v).2
  have hexp_le : ∀ w : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖w‖ ^ 2 / 4) ≤ Real.exp (-‖w‖ ^ 2 / 8) := fun w ↦
    Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖w‖])
  have hnorm_i : ‖∫ vStar, boltzmannLossInnerIntegrand B f v vStar‖ ≤
      ∫ vStar, ‖boltzmannLossInnerIntegrand B f v vStar‖ :=
    norm_integral_le_integral_norm _
  rw [Real.norm_eq_abs] at hnorm_i
  have hdom_l : Integrable (fun vStar ↦
      C_f * (∫ (uω : EuclideanSpace ℝ (Fin d)),
        B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8) ∂sphereSurfaceMeasure d)) volume :=
    (hker_int.integral_prod_left).const_mul C_f
  have hpt_l : (fun vStar ↦ ‖boltzmannLossInnerIntegrand B f v vStar‖) ≤ᵐ[volume]
      fun vStar ↦
        C_f * (∫ (uω : EuclideanSpace ℝ (Fin d)),
          B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8) ∂sphereSurfaceMeasure d) := by
    filter_upwards [ae_ne_volume hd v] with vStar hv
    have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    have hang := boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb hne
    dsimp only [boltzmannLossInnerIntegrand_apply]
    rw [Real.norm_eq_abs, abs_mul, hang.2, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (gradCutoffConst_pos hd hb).le), ← hang.2,
      boltzmannAngularIntegral_apply, ← integral_mul_const, ← integral_const_mul]
    refine le_of_eq_of_le (by ring) ?_
    refine integral_mono (hang.1.mul_const _) ((hang.1.mul_const _).const_mul _) fun uω ↦ ?_
    calc B (v - vStar) uω * |f vStar|
        ≤ B (v - vStar) uω * (C_f * Real.exp (-‖vStar‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hf_bd vStar) (gradCutoffKernel_sym_nonneg γ b _ _)
      _ ≤ B (v - vStar) uω * (C_f * Real.exp (-‖vStar‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hexp_le vStar) (by positivity))
            (gradCutoffKernel_sym_nonneg γ b _ _)
      _ = C_f * (B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8)) := by ring
  calc |∫ vStar, boltzmannLossInnerIntegrand B f v vStar|
      ≤ ∫ vStar, ‖boltzmannLossInnerIntegrand B f v vStar‖ := hnorm_i
    _ ≤ ∫ vStar, C_f * (∫ (uω : EuclideanSpace ℝ (Fin d)),
          B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8)
            ∂sphereSurfaceMeasure d) := integral_mono_ae hloss.norm hdom_l hpt_l
    _ = C_f * ∫ p, B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)
          ∂(volume.prod (sphereSurfaceMeasure d)) := by
        rw [integral_const_mul,
          integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) hker_int]
    _ ≤ C_f * (K_ker * (1 + ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hker_le (by positivity)
    _ = C_f * K_ker * (1 + ‖v‖ ^ 2) := by ring

/-- Smoothed negative-part (`phiNeg`) exponential-weight Grönwall estimate for the Boltzmann
collision operator. -/
public lemma collision_phiNeg_integral_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {K_ker : ℝ} (hK_ker_pos : 0 < K_ker)
    (hK_ker : ∀ vStar : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
          Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
        K_ker * (1 + ‖vStar‖ ^ 2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_m : Measurable f)
    {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf_bd : ∀ w, |f w| ≤ C_f * Real.exp (-‖w‖ ^ 2 / 4))
    (hgain : ∀ v, Integrable
      (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
      (volume.prod (sphereSurfaceMeasure d)))
    (hloss : ∀ v, Integrable
      (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v) volume)
    {c a : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (ha : 0 < a) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ Real.exp (c * (1 + ‖v‖ ^ 2))
    let ε : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ a * Real.exp (-‖v‖ ^ 2 / 4)
    let K_gron : ℝ := (2 * Real.exp (1 / 8) + 1) * C_f * K_ker + 1
    let C_err : ℝ := (1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
      ∫ v : EuclideanSpace ℝ (Fin d),
        (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
    Integrable (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) *
        boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f v)) volume ∧
    Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * (ψ v * phiNeg (ε v) (f v))) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d),
        ψ v * (phiNegDeriv (ε v) (f v) *
          boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f v)) ≤
      K_gron * (∫ v : EuclideanSpace ℝ (Fin d),
        (1 + ‖v‖ ^ 2) * (ψ v * phiNeg (ε v) (f v))) + a * C_err := by
  intro ψ ε K_gron C_err
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  have hε_pos : ∀ v, 0 < ε v := fun v ↦ mul_pos ha (Real.exp_pos _)
  have hε_m : Measurable ε :=
    measurable_const.mul (Real.continuous_exp.comp (by fun_prop)).measurable
  have hψ_m : Measurable ψ := (Real.continuous_exp.comp (by fun_prop)).measurable
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hm_deriv : Measurable (fun v ↦ phiNegDeriv (ε v) (f v)) := by
    refine Measurable.div_const ?_ 2
    refine Measurable.sub ?_ measurable_const
    exact hf_m.div ((hf_m.pow_const 2).add (hε_m.pow_const 2)).sqrt
  have hm_phi : Measurable (fun v ↦ phiNeg (ε v) (f v)) := by
    refine Measurable.div_const ?_ 2
    exact ((hf_m.pow_const 2).add (hε_m.pow_const 2)).sqrt.sub hf_m
  have hbase_one : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) volume :=
    integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1
  have hψ_exp_le : ∀ v, ψ v * Real.exp (-‖v‖ ^ 2 / 4) ≤
      Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8) := fun v ↦
    psi_exp_neg_div_four_le hc1 v
  have hgain_int : Integrable (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) *
      boltzmannGainOp B f v)) volume := by
    have hsm : AEStronglyMeasurable (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) *
        boltzmannGainOp B f v)) volume :=
      (hψ_m.aestronglyMeasurable).mul ((hm_deriv.aestronglyMeasurable).mul
        (aestronglyMeasurable_boltzmannGainOp hf_m hgain))
    refine (hbase_one.const_mul (C_f ^ 2 * K_ker * Real.exp (1 / 8))).mono' hsm
      (.of_forall fun v ↦ ?_)
    have hbd := (boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf hf_bd v
      (hgain v) (hloss v)).1
    have hder_bd : |phiNegDeriv (ε v) (f v)| ≤ 1 := by
      rw [abs_le]
      exact ⟨neg_one_le_phiNegDeriv (hε_pos v) (f v),
        (phiNegDeriv_le_zero (hε_pos v) (f v)).trans zero_le_one⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    have hexp8 : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
    rw [hexp8]
    calc ψ v * (|phiNegDeriv (ε v) (f v)| * |boltzmannGainOp B f v|)
        ≤ ψ v * (1 * (C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hder_bd hbd (abs_nonneg _) zero_le_one)
            (Real.exp_pos _).le
      _ = C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)) := by ring
      _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) *
            (Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le v) (by positivity)
      _ = (C_f ^ 2 * K_ker * Real.exp (1 / 8)) *
            ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) := by
          ring
  have hloss_int : Integrable (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) *
      boltzmannLossOp B f v)) volume := by
    have hsm : AEStronglyMeasurable (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) *
        boltzmannLossOp B f v)) volume :=
      (hψ_m.aestronglyMeasurable).mul ((hm_deriv.aestronglyMeasurable).mul
        (aestronglyMeasurable_boltzmannLossOp hf_m))
    refine (hbase_one.const_mul (C_f ^ 2 * K_ker * Real.exp (1 / 8))).mono' hsm
      (.of_forall fun v ↦ ?_)
    have hbd := (boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf hf_bd v
      (hgain v) (hloss v)).2
    have hder_bd : |phiNegDeriv (ε v) (f v)| ≤ 1 := by
      rw [abs_le]
      exact ⟨neg_one_le_phiNegDeriv (hε_pos v) (f v),
        (phiNegDeriv_le_zero (hε_pos v) (f v)).trans zero_le_one⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    have hexp8 : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
    rw [hexp8]
    calc ψ v * (|phiNegDeriv (ε v) (f v)| * |boltzmannLossOp B f v|)
        ≤ ψ v * (1 * (C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hder_bd hbd (abs_nonneg _) zero_le_one)
            (Real.exp_pos _).le
      _ = C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)) := by ring
      _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) *
            (Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le v) (by positivity)
      _ = (C_f ^ 2 * K_ker * Real.exp (1 / 8)) *
            ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) := by
          ring
  have hcol_int : Integrable (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) *
      boltzmannCollisionOp B f v)) volume := by
    have heq : (fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) * boltzmannCollisionOp B f v)) =
        fun v ↦ ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v) -
          ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v) := by
      ext v; rw [boltzmannCollisionOp_apply]; ring
    rw [heq]
    exact hgain_int.sub hloss_int
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u * phiNeg (ε u) (f u)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u * |f u|
  have hg₁_m : Measurable g₁ := hψ_m.mul hm_phi
  have hg₂_m : Measurable g₂ := hψ_m.mul (continuous_abs.measurable.comp hf_m)
  have hg₁_nn : ∀ u, 0 ≤ g₁ u := fun u ↦
    mul_nonneg (Real.exp_pos _).le (phiNeg_nonneg (hε_pos u).le _)
  have hg₂_nn : ∀ u, 0 ≤ g₂ u := fun u ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hg₁_bd : ∀ u, g₁ u ≤
      ((C_f + a / 2) * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by
    intro u
    calc ψ u * phiNeg (ε u) (f u)
        ≤ ψ u * (|f u| + ε u / 2) :=
          mul_le_mul_of_nonneg_left (phiNeg_le_abs_add (hε_pos u).le (f u)) (Real.exp_pos _).le
      _ ≤ ψ u * (C_f * Real.exp (-‖u‖ ^ 2 / 4) + (a / 2) * Real.exp (-‖u‖ ^ 2 / 4)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (hf_bd u) ?_) (Real.exp_pos _).le
          dsimp only [ε]; linarith
      _ = (C_f + a / 2) * (ψ u * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
      _ ≤ (C_f + a / 2) * (Real.exp (1 / 8) * Real.exp (-‖u‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le u) (by positivity)
      _ = ((C_f + a / 2) * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by ring
  have hg₂_bd : ∀ u, g₂ u ≤ (C_f * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by
    intro u
    calc ψ u * |f u|
        ≤ ψ u * (C_f * Real.exp (-‖u‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hf_bd u) (Real.exp_pos _).le
      _ = C_f * (ψ u * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
      _ ≤ C_f * (Real.exp (1 / 8) * Real.exp (-‖u‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le u) hCf
      _ = (C_f * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by ring
  have htrip := integral_triple_prod_kernel_le hK_ker hg₁_m hg₂_m hg₁_nn hg₂_nn
    (by positivity) (by positivity) hg₁_bd hg₂_bd
  have hphi_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) * g₁ v)
      volume :=
    htrip.2.1
  refine ⟨hcol_int, hphi_int, ?_⟩
  have heq_split : (∫ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannCollisionOp B f v)) =
      (∫ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v)) +
        ∫ v, -(ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v)) := by
    rw [integral_neg, ← sub_eq_add_neg, ← integral_sub hgain_int hloss_int]
    congr 1; ext v; rw [boltzmannCollisionOp_apply]; ring
  rw [heq_split]
  let H : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ψ q.1.1 * phiNegDeriv (ε q.1.1) (f q.1.1) *
      (B (q.1.1 - q.1.2) q.2 * f (elasticPostVel q.1.1 q.1.2 q.2) *
        f (elasticPostVelStar q.1.1 q.1.2 q.2))
  have hmH : Measurable H := by
    refine ((hψ_m.comp (measurable_fst.comp measurable_fst)).mul
      (hm_deriv.comp (measurable_fst.comp measurable_fst))).mul ?_
    have hmB : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ B (q.1.1 - q.1.2) q.2) := by
      refine Measurable.mul ?_ ?_
      · exact ((continuous_norm.comp ((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst))).measurable).pow_const γ
      · refine (measurable_symCutoffProfile b).comp ?_
        exact (((((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst)).inner continuous_snd).measurable).div
          (continuous_norm.comp ((continuous_fst.comp continuous_fst).sub
            (continuous_snd.comp continuous_fst))).measurable)
    have hmp1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact hc.measurable
    have hmp2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact hc.measurable
    exact (hmB.mul (hf_m.comp hmp1)).mul (hf_m.comp hmp2)
  have hae : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hH_dom : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖H q‖ ≤ (C_f ^ 2 * Real.exp (1 / 8)) *
        (B (q.1.1 - q.1.2) q.2 * Real.exp (-‖q.1.1‖ ^ 2 / 8) *
          Real.exp (-‖q.1.2‖ ^ 2 / 8)) := by
    filter_upwards [hae] with q hq2
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)]
    have hder_bd : |phiNegDeriv (ε q.1.1) (f q.1.1)| ≤ 1 := by
      rw [abs_le]
      exact ⟨neg_one_le_phiNegDeriv (hε_pos q.1.1) (f q.1.1),
        (phiNegDeriv_le_zero (hε_pos q.1.1) (f q.1.1)).trans zero_le_one⟩
    have hcons := norm_sq_elasticPostVel_add_norm_sq q.1.1 q.1.2 hq2
    have hexp_prod : Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4) *
          Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4) =
        Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
    have hexp_le : Real.exp (-‖q.1.2‖ ^ 2 / 4) ≤ Real.exp (-‖q.1.2‖ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖q.1.2‖])
    calc ψ q.1.1 * |phiNegDeriv (ε q.1.1) (f q.1.1)| *
          (B (q.1.1 - q.1.2) q.2 * |f (elasticPostVel q.1.1 q.1.2 q.2)| *
            |f (elasticPostVelStar q.1.1 q.1.2 q.2)|)
        ≤ ψ q.1.1 * 1 * (B (q.1.1 - q.1.2) q.2 *
            (C_f * Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4)) *
            (C_f * Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hder_bd (Real.exp_pos _).le) ?_
            (mul_nonneg (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (abs_nonneg _))
              (abs_nonneg _))
            (mul_nonneg (Real.exp_pos _).le zero_le_one)
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd _)
            (gradCutoffKernel_sym_nonneg γ b _ _)) (hf_bd _) (abs_nonneg _)
            (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (by positivity))
      _ = C_f ^ 2 * B (q.1.1 - q.1.2) q.2 * (ψ q.1.1 * Real.exp (-‖q.1.1‖ ^ 2 / 4)) *
            Real.exp (-‖q.1.2‖ ^ 2 / 4) := by
          calc ψ q.1.1 * 1 * (B (q.1.1 - q.1.2) q.2 *
                (C_f * Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4)) *
                (C_f * Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4)))
              = C_f ^ 2 * B (q.1.1 - q.1.2) q.2 * ψ q.1.1 *
                  (Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4) *
                    Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4)) := by ring
            _ = C_f ^ 2 * B (q.1.1 - q.1.2) q.2 * ψ q.1.1 *
                  (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
                rw [hexp_prod]
            _ = C_f ^ 2 * B (q.1.1 - q.1.2) q.2 * (ψ q.1.1 * Real.exp (-‖q.1.1‖ ^ 2 / 4)) *
                  Real.exp (-‖q.1.2‖ ^ 2 / 4) := by ring
      _ ≤ C_f ^ 2 * B (q.1.1 - q.1.2) q.2 * (Real.exp (1 / 8) * Real.exp (-‖q.1.1‖ ^ 2 / 8)) *
            Real.exp (-‖q.1.2‖ ^ 2 / 8) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hψ_exp_le _)
            (mul_nonneg (sq_nonneg _) (gradCutoffKernel_sym_nonneg γ b _ _))) hexp_le
            (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg (sq_nonneg _) (gradCutoffKernel_sym_nonneg γ b _ _))
              (by positivity))
      _ = (C_f ^ 2 * Real.exp (1 / 8)) *
            (B (q.1.1 - q.1.2) q.2 * Real.exp (-‖q.1.1‖ ^ 2 / 8) *
              Real.exp (-‖q.1.2‖ ^ 2 / 8)) := by ring
  have hH_int : Integrable H ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((integrable_triple_kernel_exp_mul hK_ker).const_mul _).mono' hmH.aestronglyMeasurable hH_dom
  let hmp_assoc := measurePreserving_tripleAssoc d
  have hH_assoc : Integrable (H ∘ MeasurableEquiv.prodAssoc.symm)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (hmp_assoc.symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hH_int
  have hgain_fub : (∫ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v)) =
      ∫ q, H q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have heq_v : ∀ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          H (MeasurableEquiv.prodAssoc.symm (v, p)) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      intro v
      have heq_p : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            H (MeasurableEquiv.prodAssoc.symm (v, p))) =
          fun p ↦ (ψ v * phiNegDeriv (ε v) (f v)) * boltzmannGainInnerIntegrand B f v p := by
        ext p
        change ψ v * phiNegDeriv (ε v) (f v) * (B (v - p.1) p.2 *
          f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2)) = _
        rfl
      rw [heq_p, integral_const_mul,
        integral_prod (fun p ↦ boltzmannGainInnerIntegrand B f v p) (hgain v)]
      dsimp only [boltzmannGainInnerIntegrand_apply]
      rw [boltzmannGainOp_apply, mul_assoc]
    simp_rw [heq_v]
    rw [← integral_prod (fun z ↦ H (MeasurableEquiv.prodAssoc.symm z)) hH_assoc,
      hmp_assoc.symm.integral_comp' (g := H)]
  let K_base : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ B (q.1.1 - q.1.2) q.2 * g₁ q.1.1 * g₂ q.1.2
  have hswap_int : Integrable (K_base ∘ elasticSwapTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (measurePreserving_elasticSwapTripleMap d).integrable_comp_of_integrable htrip.1
  have htri_int : Integrable (K_base ∘ elasticTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (measurePreserving_elasticTripleMap d).integrable_comp_of_integrable htrip.1
  have hH_le : H ≤ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ (K_base ∘ elasticSwapTripleMap d) q + (K_base ∘ elasticTripleMap d) q := by
    filter_upwards [hae] with q hq2
    dsimp only [H, Function.comp_def, K_base, elasticSwapTripleMap_def, elasticTripleMap_def]
    have hψ_le := psi_le_psi_elasticPostVel hc0 q.1.1 q.1.2 q.2 hq2
    have hprod_le := phiNegDeriv_mul_prod_le (hε_pos q.1.1) (f q.1.1)
      (f (elasticPostVel q.1.1 q.1.2 q.2)) (f (elasticPostVelStar q.1.1 q.1.2 q.2))
    have hB_swap : B (q.1.1 - q.1.2) q.2 =
        B (elasticPostVelStar q.1.1 q.1.2 q.2 - elasticPostVel q.1.1 q.1.2 q.2) q.2 :=
      (gradCutoffKernel_sym_elasticSwapPostVel γ b q.1.1 q.1.2 q.2 hq2).symm
    have hB_tri : B (q.1.1 - q.1.2) q.2 =
        B (elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2) q.2 :=
      (gradCutoffKernel_sym_elasticPostVel γ b q.1.1 q.1.2 q.2 hq2).symm
    have hn1 : max (-f (elasticPostVel q.1.1 q.1.2 q.2)) 0 ≤
        phiNeg (ε (elasticPostVel q.1.1 q.1.2 q.2)) (f (elasticPostVel q.1.1 q.1.2 q.2)) :=
      negPart_le_phiNeg (hε_pos _).le _
    have hn2 : max (-f (elasticPostVelStar q.1.1 q.1.2 q.2)) 0 ≤
        phiNeg (ε (elasticPostVelStar q.1.1 q.1.2 q.2))
          (f (elasticPostVelStar q.1.1 q.1.2 q.2)) :=
      negPart_le_phiNeg (hε_pos _).le _
    calc ψ q.1.1 * phiNegDeriv (ε q.1.1) (f q.1.1) *
          (B (q.1.1 - q.1.2) q.2 * f (elasticPostVel q.1.1 q.1.2 q.2) *
            f (elasticPostVelStar q.1.1 q.1.2 q.2))
        = (ψ q.1.1 * B (q.1.1 - q.1.2) q.2) * (phiNegDeriv (ε q.1.1) (f q.1.1) *
            (f (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2))) := by
          ring
      _ ≤ (ψ q.1.1 * B (q.1.1 - q.1.2) q.2) *
            (|f (elasticPostVel q.1.1 q.1.2 q.2)| *
              max (-f (elasticPostVelStar q.1.1 q.1.2 q.2)) 0 +
              max (-f (elasticPostVel q.1.1 q.1.2 q.2)) 0 *
                |f (elasticPostVelStar q.1.1 q.1.2 q.2)|) :=
          mul_le_mul_of_nonneg_left hprod_le
            (mul_nonneg (Real.exp_pos _).le (gradCutoffKernel_sym_nonneg γ b _ _))
      _ ≤ (ψ (elasticPostVel q.1.1 q.1.2 q.2) * ψ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
            B (q.1.1 - q.1.2) q.2 *
            (|f (elasticPostVel q.1.1 q.1.2 q.2)| *
              phiNeg (ε (elasticPostVelStar q.1.1 q.1.2 q.2))
                (f (elasticPostVelStar q.1.1 q.1.2 q.2)) +
              phiNeg (ε (elasticPostVel q.1.1 q.1.2 q.2))
                (f (elasticPostVel q.1.1 q.1.2 q.2)) *
                |f (elasticPostVelStar q.1.1 q.1.2 q.2)|) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hψ_le (gradCutoffKernel_sym_nonneg γ b _ _))
            (add_le_add (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hn1 (abs_nonneg _)))
            (add_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ 0))
              (mul_nonneg (le_max_right _ 0) (abs_nonneg _)))
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (gradCutoffKernel_sym_nonneg γ b _ _))
      _ = B (q.1.1 - q.1.2) q.2 * g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) *
              g₂ (elasticPostVel q.1.1 q.1.2 q.2) +
            B (q.1.1 - q.1.2) q.2 * g₁ (elasticPostVel q.1.1 q.1.2 q.2) *
              g₂ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
          dsimp only [g₁, g₂]; ring
      _ = B (elasticPostVelStar q.1.1 q.1.2 q.2 - elasticPostVel q.1.1 q.1.2 q.2) q.2 *
              g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) * g₂ (elasticPostVel q.1.1 q.1.2 q.2) +
            B (elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2) q.2 *
              g₁ (elasticPostVel q.1.1 q.1.2 q.2) *
              g₂ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
          rw [← hB_swap, ← hB_tri]
  have hgain_le : (∫ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v)) ≤
      2 * (C_f * Real.exp (1 / 8)) * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := by
    calc (∫ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v))
        = ∫ q, H q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := hgain_fub
      _ ≤ ∫ q, (K_base ∘ elasticSwapTripleMap d) q + (K_base ∘ elasticTripleMap d) q
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          integral_mono_ae hH_int (hswap_int.add htri_int) hH_le
      _ = (∫ q, K_base (elasticSwapTripleMap d q)
              ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) +
            ∫ q, K_base (elasticTripleMap d q)
              ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          integral_add hswap_int htri_int
      _ = (∫ q, K_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) +
            ∫ q, K_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
          rw [integral_comp_measurePreserving (measurePreserving_elasticSwapTripleMap d) htrip.1,
            integral_comp_measurePreserving (measurePreserving_elasticTripleMap d) htrip.1]
      _ ≤ 2 * (C_f * Real.exp (1 / 8)) * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := by
          linarith [htrip.2.2]
  have hloss_pt : ∀ v, -(ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v)) ≤
      a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
        ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2))) +
      C_f * K_ker * ((1 + ‖v‖ ^ 2) * g₁ v) := by
    intro v
    have hL_bd := boltzmannLossIntegral_abs_le_of_exp hd hb hK_ker hCf hf_bd v (hloss v)
    let L_int := ∫ vStar, boltzmannLossInnerIntegrand B f v vStar
    have hneg_le := neg_phiNegDeriv_mul_self_le (hε_pos v) (f v) L_int
    have heq_l : -(ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v)) =
        ψ v * (-phiNegDeriv (ε v) (f v) * f v * L_int) := by
      rw [boltzmannLossOp_apply]
      dsimp only [L_int, boltzmannLossInnerIntegrand_apply]
      ring
    rw [heq_l]
    have hstep1 : ψ v * (-phiNegDeriv (ε v) (f v) * f v * L_int) ≤
        ψ v * ((ε v / 2) * (C_f * K_ker * (1 + ‖v‖ ^ 2)) +
          phiNeg (ε v) (f v) * (C_f * K_ker * (1 + ‖v‖ ^ 2))) := by
      refine mul_le_mul_of_nonneg_left (hneg_le.trans (add_le_add ?_ ?_)) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_left hL_bd (by positivity)
      · exact mul_le_mul_of_nonneg_left hL_bd (phiNeg_nonneg (hε_pos v).le _)
    have hstep2 : ψ v * ((ε v / 2) * (C_f * K_ker * (1 + ‖v‖ ^ 2))) =
        a * ((1 / 2) * C_f * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4))) := by
      dsimp only [ε]; ring
    have hstep3 :
        a * ((1 / 2) * C_f * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4))) ≤
        a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
          ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2))) := by
      rw [Real.rpow_one]
      have hexp8 : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
      rw [hexp8]
      calc a * ((1 / 2) * C_f * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)))
          ≤ a * ((1 / 2) * C_f * K_ker * (1 + ‖v‖ ^ 2) *
              (Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_exp_le v)
              (by positivity)) ha.le
        _ = a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
              ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8))) := by ring
    have hstep4 : ψ v * (phiNeg (ε v) (f v) * (C_f * K_ker * (1 + ‖v‖ ^ 2))) =
        C_f * K_ker * ((1 + ‖v‖ ^ 2) * g₁ v) := by
      dsimp only [g₁]; ring
    linarith
  have hdom_loss : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
        ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2))) +
      C_f * K_ker * ((1 + ‖v‖ ^ 2) * g₁ v)) volume :=
    ((hbase_one.const_mul _).const_mul a).add (hphi_int.const_mul _)
  have hloss_le : (∫ v, -(ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v))) ≤
      C_f * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) + a * C_err := by
    calc (∫ v, -(ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v)))
        ≤ ∫ v, a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
              ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2))) +
            C_f * K_ker * ((1 + ‖v‖ ^ 2) * g₁ v) :=
          integral_mono hloss_int.neg hdom_loss hloss_pt
      _ = (∫ v, a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
              ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)))) +
            ∫ v, C_f * K_ker * ((1 + ‖v‖ ^ 2) * g₁ v) :=
          integral_add ((hbase_one.const_mul _).const_mul a) (hphi_int.const_mul _)
      _ = a * ((1 / 2) * C_f * K_ker * Real.exp (1 / 8) *
              ∫ v, (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) +
            C_f * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
      _ = C_f * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) + a * C_err := by
          dsimp only [C_err]; ring
  have hg₁_int_nn : 0 ≤ ∫ u, (1 + ‖u‖ ^ 2) * g₁ u :=
    integral_nonneg fun u ↦ mul_nonneg (by positivity) (hg₁_nn u)
  have hcoef_le : (2 * (C_f * Real.exp (1 / 8)) * K_ker + C_f * K_ker) ≤ K_gron := by
    dsimp only [K_gron]; linarith
  calc (∫ v, ψ v * (phiNegDeriv (ε v) (f v) * boltzmannGainOp B f v)) +
        ∫ v, -(ψ v * (phiNegDeriv (ε v) (f v) * boltzmannLossOp B f v))
      ≤ 2 * (C_f * Real.exp (1 / 8)) * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) +
          (C_f * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) + a * C_err) :=
        add_le_add hgain_le hloss_le
    _ = (2 * (C_f * Real.exp (1 / 8)) * K_ker + C_f * K_ker) *
          (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) + a * C_err := by ring
    _ ≤ K_gron * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) + a * C_err := by
        gcongr

/-- Smoothed absolute-difference (`phiAbs`) exponential-weight Grönwall estimate for the
difference of two Boltzmann collision operators, used for $L^1$ uniqueness. -/
public lemma collision_phiAbs_integral_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {K_ker : ℝ} (hK_ker_pos : 0 < K_ker)
    (hK_ker : ∀ vStar : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
          Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
        K_ker * (1 + ‖vStar‖ ^ 2))
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁_nn : ∀ w, 0 ≤ f₁ w)
    {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C_f * Real.exp (-‖w‖ ^ 2 / 4))
    (hf₂_bd : ∀ w, |f₂ w| ≤ C_f * Real.exp (-‖w‖ ^ 2 / 4))
    (hgain₁ : ∀ v, Integrable
      (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f₁ v)
      (volume.prod (sphereSurfaceMeasure d)))
    (hloss₁ : ∀ v, Integrable
      (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f₁ v) volume)
    (hgain₂ : ∀ v, Integrable
      (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f₂ v)
      (volume.prod (sphereSurfaceMeasure d)))
    (hloss₂ : ∀ v, Integrable
      (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f₂ v) volume)
    {c a : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 8) (ha : 0 < a) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ Real.exp (c * (1 + ‖v‖ ^ 2))
    let ε : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ a * Real.exp (-‖v‖ ^ 2 / 4)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ f₁ v - f₂ v
    let K_gron : ℝ := 3 * C_f * Real.exp (1 / 8) * K_ker + 1
    let C_err : ℝ := 3 * C_f * Real.exp (1 / 4) * K_ker *
      ∫ v : EuclideanSpace ℝ (Fin d),
        (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
    Integrable (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f₁ v -
          boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f₂ v))) volume ∧
    Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * (ψ v * phiAbs (ε v) (w v))) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d),
        ψ v * (phiAbsDeriv (ε v) (w v) *
          (boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f₁ v -
            boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f₂ v))) ≤
      K_gron * (∫ v : EuclideanSpace ℝ (Fin d),
        (1 + ‖v‖ ^ 2) * (ψ v * phiAbs (ε v) (w v))) + a * C_err := by
  intro ψ ε w K_gron C_err
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  have hε_pos : ∀ v, 0 < ε v := fun v ↦ mul_pos ha (Real.exp_pos _)
  have hε_m : Measurable ε :=
    measurable_const.mul (Real.continuous_exp.comp (by fun_prop)).measurable
  have hψ_m : Measurable ψ := (Real.continuous_exp.comp (by fun_prop)).measurable
  have hw_m : Measurable w := hf₁_m.sub hf₂_m
  have hm_deriv : Measurable (fun v ↦ phiAbsDeriv (ε v) (w v)) :=
    hw_m.div ((hw_m.pow_const 2).add (hε_m.pow_const 2)).sqrt
  have hm_phi : Measurable (fun v ↦ phiAbs (ε v) (w v)) :=
    ((hw_m.pow_const 2).add (hε_m.pow_const 2)).sqrt.sub hε_m
  have hbase_one : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) volume :=
    integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1
  have hψ_exp_le : ∀ v, ψ v * Real.exp (-‖v‖ ^ 2 / 4) ≤
      Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8) := fun v ↦
    psi_exp_neg_div_four_le hc1 v
  have hgain_int : Integrable (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
      (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v))) volume := by
    have hsm : AEStronglyMeasurable (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v))) volume :=
      (hψ_m.aestronglyMeasurable).mul ((hm_deriv.aestronglyMeasurable).mul
        ((aestronglyMeasurable_boltzmannGainOp hf₁_m hgain₁).sub
          (aestronglyMeasurable_boltzmannGainOp hf₂_m hgain₂)))
    refine (hbase_one.const_mul (2 * C_f ^ 2 * K_ker * Real.exp (1 / 8))).mono' hsm
      (.of_forall fun v ↦ ?_)
    have hbd₁ := (boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf hf₁_bd v
      (hgain₁ v) (hloss₁ v)).1
    have hbd₂ := (boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf hf₂_bd v
      (hgain₂ v) (hloss₂ v)).1
    have hder_bd : |phiAbsDeriv (ε v) (w v)| ≤ 1 := abs_phiAbsDeriv_le_one (hε_pos v) (w v)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    have hexp8 : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
    rw [hexp8]
    have hdiff_bd : |boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v| ≤
        2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
      calc |boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v|
          ≤ |boltzmannGainOp B f₁ v| + |boltzmannGainOp B f₂ v| := abs_sub _ _
        _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) +
              C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) :=
            add_le_add hbd₁ hbd₂
        _ = 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by ring
    calc ψ v * (|phiAbsDeriv (ε v) (w v)| * |boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v|)
        ≤ ψ v * (1 * (2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hder_bd hdiff_bd (abs_nonneg _) zero_le_one)
            (Real.exp_pos _).le
      _ = 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)) := by ring
      _ ≤ 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) *
            (Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le v) (by positivity)
      _ = (2 * C_f ^ 2 * K_ker * Real.exp (1 / 8)) *
            ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) := by ring
  have hloss_int : Integrable (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
      (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v))) volume := by
    have hsm : AEStronglyMeasurable (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v))) volume :=
      (hψ_m.aestronglyMeasurable).mul ((hm_deriv.aestronglyMeasurable).mul
        ((aestronglyMeasurable_boltzmannLossOp hf₁_m).sub
          (aestronglyMeasurable_boltzmannLossOp hf₂_m)))
    refine (hbase_one.const_mul (2 * C_f ^ 2 * K_ker * Real.exp (1 / 8))).mono' hsm
      (.of_forall fun v ↦ ?_)
    have hbd₁ := (boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf hf₁_bd v
      (hgain₁ v) (hloss₁ v)).2
    have hbd₂ := (boltzmannGainLoss_abs_le_of_exp hd hb hK_ker hCf hf₂_bd v
      (hgain₂ v) (hloss₂ v)).2
    have hder_bd : |phiAbsDeriv (ε v) (w v)| ≤ 1 := abs_phiAbsDeriv_le_one (hε_pos v) (w v)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    have hexp8 : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
    rw [hexp8]
    have hdiff_bd : |boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v| ≤
        2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
      calc |boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v|
          ≤ |boltzmannLossOp B f₁ v| + |boltzmannLossOp B f₂ v| := abs_sub _ _
        _ ≤ C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) +
              C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) :=
            add_le_add hbd₁ hbd₂
        _ = 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by ring
    calc ψ v * (|phiAbsDeriv (ε v) (w v)| * |boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v|)
        ≤ ψ v * (1 * (2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hder_bd hdiff_bd (abs_nonneg _) zero_le_one)
            (Real.exp_pos _).le
      _ = 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)) := by ring
      _ ≤ 2 * C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) *
            (Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le v) (by positivity)
      _ = (2 * C_f ^ 2 * K_ker * Real.exp (1 / 8)) *
            ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) := by ring
  have hcol_int : Integrable (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
      (boltzmannCollisionOp B f₁ v - boltzmannCollisionOp B f₂ v))) volume := by
    have heq : (fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
          (boltzmannCollisionOp B f₁ v - boltzmannCollisionOp B f₂ v))) =
        fun v ↦ ψ v * (phiAbsDeriv (ε v) (w v) *
            (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v)) -
          ψ v * (phiAbsDeriv (ε v) (w v) *
            (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v)) := by
      ext v; rw [boltzmannCollisionOp_apply, boltzmannCollisionOp_apply]; ring
    rw [heq]
    exact hgain_int.sub hloss_int
  let g₁₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u * phiAbs (ε u) (w u)
  let g_err : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u * Real.exp (-‖u‖ ^ 2 / 4)
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u * (phiAbs (ε u) (w u) + ε u)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ u * max |f₁ u| |f₂ u|
  have hg₁₀_m : Measurable g₁₀ := hψ_m.mul hm_phi
  have hg₁_m : Measurable g₁ := hψ_m.mul (hm_phi.add hε_m)
  have hg₂_m : Measurable g₂ :=
    hψ_m.mul ((continuous_abs.measurable.comp hf₁_m).max
      (continuous_abs.measurable.comp hf₂_m))
  have hg₁₀_nn : ∀ u, 0 ≤ g₁₀ u := fun u ↦
    mul_nonneg (Real.exp_pos _).le (phiAbs_nonneg (hε_pos u).le _)
  have hg₁_nn : ∀ u, 0 ≤ g₁ u := fun u ↦
    mul_nonneg (Real.exp_pos _).le (add_nonneg (phiAbs_nonneg (hε_pos u).le _) (hε_pos u).le)
  have hg₂_nn : ∀ u, 0 ≤ g₂ u := fun u ↦
    mul_nonneg (Real.exp_pos _).le (le_trans (abs_nonneg _) (le_max_left _ _))
  have hg₁_bd : ∀ u, g₁ u ≤
      ((2 * C_f + a) * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by
    intro u
    have hw_bd : |w u| ≤ 2 * C_f * Real.exp (-‖u‖ ^ 2 / 4) := by
      calc |f₁ u - f₂ u| ≤ |f₁ u| + |f₂ u| := abs_sub _ _
        _ ≤ C_f * Real.exp (-‖u‖ ^ 2 / 4) + C_f * Real.exp (-‖u‖ ^ 2 / 4) :=
            add_le_add (hf₁_bd u) (hf₂_bd u)
        _ = 2 * C_f * Real.exp (-‖u‖ ^ 2 / 4) := by ring
    calc ψ u * (phiAbs (ε u) (w u) + ε u)
        ≤ ψ u * (|w u| + ε u) :=
          mul_le_mul_of_nonneg_left (add_le_add (phiAbs_le_abs (hε_pos u).le _) le_rfl)
            (Real.exp_pos _).le
      _ ≤ ψ u * (2 * C_f * Real.exp (-‖u‖ ^ 2 / 4) + a * Real.exp (-‖u‖ ^ 2 / 4)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hw_bd le_rfl) (Real.exp_pos _).le
      _ = (2 * C_f + a) * (ψ u * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
      _ ≤ (2 * C_f + a) * (Real.exp (1 / 8) * Real.exp (-‖u‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le u) (by positivity)
      _ = ((2 * C_f + a) * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by ring
  have hg₂_bd : ∀ u, g₂ u ≤ (C_f * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by
    intro u
    calc ψ u * max |f₁ u| |f₂ u|
        ≤ ψ u * (C_f * Real.exp (-‖u‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (max_le (hf₁_bd u) (hf₂_bd u)) (Real.exp_pos _).le
      _ = C_f * (ψ u * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
      _ ≤ C_f * (Real.exp (1 / 8) * Real.exp (-‖u‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hψ_exp_le u) hCf
      _ = (C_f * Real.exp (1 / 8)) * Real.exp (-‖u‖ ^ 2 / 8) := by ring
  have htrip := integral_triple_prod_kernel_le hK_ker hg₁_m hg₂_m hg₁_nn hg₂_nn
    (by positivity) (by positivity) hg₁_bd hg₂_bd
  have hphi_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) * g₁₀ v)
      volume := by
    refine htrip.2.1.mono'
      ((continuous_const.add (continuous_norm.pow 2)).measurable.mul
        hg₁₀_m).aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg₁₀_nn v))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hε_pos v).le) (Real.exp_pos _).le
  have hg_err_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) * (a * g_err v)) volume := by
    refine (hbase_one.const_mul (a * Real.exp (1 / 8))).mono' ?_ (.of_forall fun v ↦ ?_)
    · have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖v‖ ^ 2) * (a * g_err v)) := by
        dsimp only [g_err, ψ]; fun_prop
      exact hc.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by dsimp only [g_err]; positivity), Real.rpow_one]
      have hexp8 : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
      rw [hexp8]
      calc (1 + ‖v‖ ^ 2) * (a * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)))
          = a * (1 + ‖v‖ ^ 2) * (ψ v * Real.exp (-‖v‖ ^ 2 / 4)) := by ring
        _ ≤ a * (1 + ‖v‖ ^ 2) * (Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hψ_exp_le v) (by positivity)
        _ = (a * Real.exp (1 / 8)) * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) := by ring
  refine ⟨hcol_int, hphi_int, ?_⟩
  have heq_split : (∫ v, ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannCollisionOp B f₁ v - boltzmannCollisionOp B f₂ v))) =
      (∫ v, ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v))) +
      ∫ v, -(ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v))) := by
    rw [integral_neg, ← sub_eq_add_neg, ← integral_sub hgain_int hloss_int]
    congr 1; ext v; rw [boltzmannCollisionOp_apply, boltzmannCollisionOp_apply]; ring
  rw [heq_split]
  let H : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ψ q.1.1 * phiAbsDeriv (ε q.1.1) (w q.1.1) *
      (B (q.1.1 - q.1.2) q.2 *
        (f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
          f₂ (elasticPostVel q.1.1 q.1.2 q.2) * f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)))
  have hmH : Measurable H := by
    refine ((hψ_m.comp (measurable_fst.comp measurable_fst)).mul
      (hm_deriv.comp (measurable_fst.comp measurable_fst))).mul ?_
    have hmB : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ B (q.1.1 - q.1.2) q.2) := by
      refine Measurable.mul ?_ ?_
      · exact ((continuous_norm.comp ((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst))).measurable).pow_const γ
      · refine (measurable_symCutoffProfile b).comp ?_
        exact (((((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst)).inner continuous_snd).measurable).div
          (continuous_norm.comp ((continuous_fst.comp continuous_fst).sub
            (continuous_snd.comp continuous_fst))).measurable)
    have hmp1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact hc.measurable
    have hmp2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
      have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact hc.measurable
    exact hmB.mul (((hf₁_m.comp hmp1).mul (hf₁_m.comp hmp2)).sub
      ((hf₂_m.comp hmp1).mul (hf₂_m.comp hmp2)))
  have hae : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hH_dom : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖H q‖ ≤ (2 * C_f ^ 2 * Real.exp (1 / 8)) *
        (B (q.1.1 - q.1.2) q.2 * Real.exp (-‖q.1.1‖ ^ 2 / 8) *
          Real.exp (-‖q.1.2‖ ^ 2 / 8)) := by
    filter_upwards [hae] with q hq2
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)]
    have hder_bd : |phiAbsDeriv (ε q.1.1) (w q.1.1)| ≤ 1 :=
      abs_phiAbsDeriv_le_one (hε_pos q.1.1) (w q.1.1)
    have hcons := norm_sq_elasticPostVel_add_norm_sq q.1.1 q.1.2 hq2
    have hexp_prod : Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4) *
          Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4) =
        Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
    have hexp_le : Real.exp (-‖q.1.2‖ ^ 2 / 4) ≤ Real.exp (-‖q.1.2‖ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖q.1.2‖])
    have hprod_abs : |f₁ (elasticPostVel q.1.1 q.1.2 q.2) *
          f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
          f₂ (elasticPostVel q.1.1 q.1.2 q.2) * f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| ≤
        2 * C_f ^ 2 * (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
      have h1 : |f₁ (elasticPostVel q.1.1 q.1.2 q.2)| *
            |f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)| ≤
          C_f ^ 2 * (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
        calc |f₁ (elasticPostVel q.1.1 q.1.2 q.2)| *
              |f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)|
            ≤ (C_f * Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4)) *
                (C_f * Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4)) :=
              mul_le_mul (hf₁_bd _) (hf₁_bd _) (abs_nonneg _) (by positivity)
          _ = C_f ^ 2 * (Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4) *
                Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4)) := by ring
          _ = C_f ^ 2 * (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
              rw [hexp_prod]
      have h2 : |f₂ (elasticPostVel q.1.1 q.1.2 q.2)| *
            |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| ≤
          C_f ^ 2 * (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
        calc |f₂ (elasticPostVel q.1.1 q.1.2 q.2)| *
              |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)|
            ≤ (C_f * Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4)) *
                (C_f * Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4)) :=
              mul_le_mul (hf₂_bd _) (hf₂_bd _) (abs_nonneg _) (by positivity)
          _ = C_f ^ 2 * (Real.exp (-‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ 2 / 4) *
                Real.exp (-‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ 2 / 4)) := by ring
          _ = C_f ^ 2 * (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
              rw [hexp_prod]
      calc |f₁ (elasticPostVel q.1.1 q.1.2 q.2) *
              f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)|
          ≤ |f₁ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)| +
              |f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| := abs_sub _ _
        _ = |f₁ (elasticPostVel q.1.1 q.1.2 q.2)| *
                |f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)| +
              |f₂ (elasticPostVel q.1.1 q.1.2 q.2)| *
                |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| := by
            rw [abs_mul, abs_mul]
        _ ≤ 2 * C_f ^ 2 *
              (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)) := by
            linarith
    calc ψ q.1.1 * |phiAbsDeriv (ε q.1.1) (w q.1.1)| *
          (B (q.1.1 - q.1.2) q.2 *
            |f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)|)
        ≤ ψ q.1.1 * 1 * (B (q.1.1 - q.1.2) q.2 *
            (2 * C_f ^ 2 *
              (Real.exp (-‖q.1.1‖ ^ 2 / 4) * Real.exp (-‖q.1.2‖ ^ 2 / 4)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hder_bd (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hprod_abs (gradCutoffKernel_sym_nonneg γ b _ _))
            (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (abs_nonneg _))
            (mul_nonneg (Real.exp_pos _).le zero_le_one)
      _ = 2 * C_f ^ 2 * B (q.1.1 - q.1.2) q.2 * (ψ q.1.1 * Real.exp (-‖q.1.1‖ ^ 2 / 4)) *
            Real.exp (-‖q.1.2‖ ^ 2 / 4) := by ring
      _ ≤ 2 * C_f ^ 2 * B (q.1.1 - q.1.2) q.2 *
            (Real.exp (1 / 8) * Real.exp (-‖q.1.1‖ ^ 2 / 8)) *
            Real.exp (-‖q.1.2‖ ^ 2 / 8) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hψ_exp_le _)
            (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (gradCutoffKernel_sym_nonneg γ b _ _))) hexp_le
            (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (gradCutoffKernel_sym_nonneg γ b _ _)) (by positivity))
      _ = (2 * C_f ^ 2 * Real.exp (1 / 8)) *
            (B (q.1.1 - q.1.2) q.2 * Real.exp (-‖q.1.1‖ ^ 2 / 8) *
              Real.exp (-‖q.1.2‖ ^ 2 / 8)) := by ring
  have hH_int : Integrable H ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((integrable_triple_kernel_exp_mul hK_ker).const_mul _).mono' hmH.aestronglyMeasurable hH_dom
  let hmp_assoc := measurePreserving_tripleAssoc d
  have hH_assoc : Integrable (H ∘ MeasurableEquiv.prodAssoc.symm)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (hmp_assoc.symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hH_int
  have hgain_fub : (∫ v, ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v))) =
      ∫ q, H q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have heq_v : ∀ v, ψ v * (phiAbsDeriv (ε v) (w v) *
          (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v)) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          H (MeasurableEquiv.prodAssoc.symm (v, p)) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      intro v
      have heq_p : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            H (MeasurableEquiv.prodAssoc.symm (v, p))) =
          fun p ↦ (ψ v * phiAbsDeriv (ε v) (w v)) *
            (boltzmannGainInnerIntegrand B f₁ v p -
              boltzmannGainInnerIntegrand B f₂ v p) := by
        ext p
        change ψ v * phiAbsDeriv (ε v) (w v) * (B (v - p.1) p.2 *
          (f₁ (elasticPostVel v p.1 p.2) * f₁ (elasticPostVelStar v p.1 p.2) -
            f₂ (elasticPostVel v p.1 p.2) * f₂ (elasticPostVelStar v p.1 p.2))) = _
        dsimp only [boltzmannGainInnerIntegrand_apply]; ring
      rw [heq_p, integral_const_mul, integral_sub (hgain₁ v) (hgain₂ v),
        integral_prod _ (hgain₁ v), integral_prod _ (hgain₂ v)]
      dsimp only [boltzmannGainInnerIntegrand_apply]
      rw [← boltzmannGainOp_apply, ← boltzmannGainOp_apply, mul_assoc]
    simp_rw [heq_v]
    rw [← integral_prod (fun z ↦ H (MeasurableEquiv.prodAssoc.symm z)) hH_assoc,
      hmp_assoc.symm.integral_comp' (g := H)]
  let K_base : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ B (q.1.1 - q.1.2) q.2 * g₁ q.1.1 * g₂ q.1.2
  have hswap_int : Integrable (K_base ∘ elasticSwapTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (measurePreserving_elasticSwapTripleMap d).integrable_comp_of_integrable htrip.1
  have htri_int : Integrable (K_base ∘ elasticTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (measurePreserving_elasticTripleMap d).integrable_comp_of_integrable htrip.1
  have hH_le : H ≤ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ (K_base ∘ elasticSwapTripleMap d) q + (K_base ∘ elasticTripleMap d) q := by
    filter_upwards [hae] with q hq2
    dsimp only [H, Function.comp_def, K_base, elasticSwapTripleMap_def, elasticTripleMap_def]
    have hψ_le := psi_le_psi_elasticPostVel hc0 q.1.1 q.1.2 q.2 hq2
    have hB_swap : B (q.1.1 - q.1.2) q.2 =
        B (elasticPostVelStar q.1.1 q.1.2 q.2 - elasticPostVel q.1.1 q.1.2 q.2) q.2 :=
      (gradCutoffKernel_sym_elasticSwapPostVel γ b q.1.1 q.1.2 q.2 hq2).symm
    have hB_tri : B (q.1.1 - q.1.2) q.2 =
        B (elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2) q.2 :=
      (gradCutoffKernel_sym_elasticPostVel γ b q.1.1 q.1.2 q.2 hq2).symm
    have hder_bd : |phiAbsDeriv (ε q.1.1) (w q.1.1)| ≤ 1 :=
      abs_phiAbsDeriv_le_one (hε_pos q.1.1) (w q.1.1)
    have hdiff_id : f₁ (elasticPostVel q.1.1 q.1.2 q.2) *
          f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
          f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
            f₂ (elasticPostVelStar q.1.1 q.1.2 q.2) =
        f₁ (elasticPostVel q.1.1 q.1.2 q.2) * w (elasticPostVelStar q.1.1 q.1.2 q.2) +
          w (elasticPostVel q.1.1 q.1.2 q.2) * f₂ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
      dsimp only [w]; ring
    have hw1 : |w (elasticPostVel q.1.1 q.1.2 q.2)| ≤
        phiAbs (ε (elasticPostVel q.1.1 q.1.2 q.2)) (w (elasticPostVel q.1.1 q.1.2 q.2)) +
          ε (elasticPostVel q.1.1 q.1.2 q.2) :=
      abs_le_phiAbs_add (hε_pos _).le _
    have hw2 : |w (elasticPostVelStar q.1.1 q.1.2 q.2)| ≤
        phiAbs (ε (elasticPostVelStar q.1.1 q.1.2 q.2))
            (w (elasticPostVelStar q.1.1 q.1.2 q.2)) +
          ε (elasticPostVelStar q.1.1 q.1.2 q.2) :=
      abs_le_phiAbs_add (hε_pos _).le _
    have hprod_le : |phiAbsDeriv (ε q.1.1) (w q.1.1) *
          (f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
              f₂ (elasticPostVelStar q.1.1 q.1.2 q.2))| ≤
        max |f₁ (elasticPostVel q.1.1 q.1.2 q.2)| |f₂ (elasticPostVel q.1.1 q.1.2 q.2)| *
          (phiAbs (ε (elasticPostVelStar q.1.1 q.1.2 q.2))
              (w (elasticPostVelStar q.1.1 q.1.2 q.2)) +
            ε (elasticPostVelStar q.1.1 q.1.2 q.2)) +
        (phiAbs (ε (elasticPostVel q.1.1 q.1.2 q.2)) (w (elasticPostVel q.1.1 q.1.2 q.2)) +
            ε (elasticPostVel q.1.1 q.1.2 q.2)) *
          max |f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)|
            |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| := by
      calc |phiAbsDeriv (ε q.1.1) (w q.1.1) *
            (f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2))|
          = |phiAbsDeriv (ε q.1.1) (w q.1.1)| *
              |f₁ (elasticPostVel q.1.1 q.1.2 q.2) * w (elasticPostVelStar q.1.1 q.1.2 q.2) +
                w (elasticPostVel q.1.1 q.1.2 q.2) *
                  f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| := by
            rw [abs_mul, hdiff_id]
        _ ≤ 1 * (|f₁ (elasticPostVel q.1.1 q.1.2 q.2)| *
                |w (elasticPostVelStar q.1.1 q.1.2 q.2)| +
              |w (elasticPostVel q.1.1 q.1.2 q.2)| *
                |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)|) := by
            refine mul_le_mul hder_bd ?_ (abs_nonneg _) zero_le_one
            calc |f₁ _ * w _ + w _ * f₂ _|
                ≤ |f₁ _ * w _| + |w _ * f₂ _| := abs_add_le _ _
              _ = |f₁ _| * |w _| + |w _| * |f₂ _| := by rw [abs_mul, abs_mul]
        _ ≤ max |f₁ (elasticPostVel q.1.1 q.1.2 q.2)| |f₂ (elasticPostVel q.1.1 q.1.2 q.2)| *
              (phiAbs (ε (elasticPostVelStar q.1.1 q.1.2 q.2))
                  (w (elasticPostVelStar q.1.1 q.1.2 q.2)) +
                ε (elasticPostVelStar q.1.1 q.1.2 q.2)) +
            (phiAbs (ε (elasticPostVel q.1.1 q.1.2 q.2))
                  (w (elasticPostVel q.1.1 q.1.2 q.2)) +
                ε (elasticPostVel q.1.1 q.1.2 q.2)) *
              max |f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)|
                |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)| := by
            rw [one_mul]
            exact add_le_add
              (mul_le_mul (le_max_left _ _) hw2 (abs_nonneg _)
                (le_trans (abs_nonneg _) (le_max_left _ _)))
              (mul_le_mul hw1 (le_max_right _ _) (abs_nonneg _)
                (add_nonneg (phiAbs_nonneg (hε_pos _).le _) (hε_pos _).le))
    calc ψ q.1.1 * phiAbsDeriv (ε q.1.1) (w q.1.1) *
          (B (q.1.1 - q.1.2) q.2 *
            (f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)))
        = (ψ q.1.1 * B (q.1.1 - q.1.2) q.2) * (phiAbsDeriv (ε q.1.1) (w q.1.1) *
            (f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2))) := by ring
      _ ≤ (ψ q.1.1 * B (q.1.1 - q.1.2) q.2) * |phiAbsDeriv (ε q.1.1) (w q.1.1) *
            (f₁ (elasticPostVel q.1.1 q.1.2 q.2) * f₁ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              f₂ (elasticPostVel q.1.1 q.1.2 q.2) *
                f₂ (elasticPostVelStar q.1.1 q.1.2 q.2))| :=
          mul_le_mul_of_nonneg_left (le_abs_self _)
            (mul_nonneg (Real.exp_pos _).le (gradCutoffKernel_sym_nonneg γ b _ _))
      _ ≤ (ψ (elasticPostVel q.1.1 q.1.2 q.2) * ψ (elasticPostVelStar q.1.1 q.1.2 q.2) *
            B (q.1.1 - q.1.2) q.2) *
          (max |f₁ (elasticPostVel q.1.1 q.1.2 q.2)| |f₂ (elasticPostVel q.1.1 q.1.2 q.2)| *
              (phiAbs (ε (elasticPostVelStar q.1.1 q.1.2 q.2))
                  (w (elasticPostVelStar q.1.1 q.1.2 q.2)) +
                ε (elasticPostVelStar q.1.1 q.1.2 q.2)) +
            (phiAbs (ε (elasticPostVel q.1.1 q.1.2 q.2))
                  (w (elasticPostVel q.1.1 q.1.2 q.2)) +
                ε (elasticPostVel q.1.1 q.1.2 q.2)) *
              max |f₁ (elasticPostVelStar q.1.1 q.1.2 q.2)|
                |f₂ (elasticPostVelStar q.1.1 q.1.2 q.2)|) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hψ_le (gradCutoffKernel_sym_nonneg γ b _ _))
            hprod_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (gradCutoffKernel_sym_nonneg γ b _ _))
      _ = B (elasticPostVelStar q.1.1 q.1.2 q.2 - elasticPostVel q.1.1 q.1.2 q.2) q.2 *
              g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) * g₂ (elasticPostVel q.1.1 q.1.2 q.2) +
            B (elasticPostVel q.1.1 q.1.2 q.2 - elasticPostVelStar q.1.1 q.1.2 q.2) q.2 *
              g₁ (elasticPostVel q.1.1 q.1.2 q.2) *
              g₂ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
          rw [← hB_swap, ← hB_tri]; dsimp only [g₁, g₂]; ring
  have hgain_le : (∫ v, ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v))) ≤
      2 * (C_f * Real.exp (1 / 8)) * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := by
    calc (∫ v, ψ v * (phiAbsDeriv (ε v) (w v) *
            (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v)))
        = ∫ q, H q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := hgain_fub
      _ ≤ ∫ q, (K_base ∘ elasticSwapTripleMap d) q + (K_base ∘ elasticTripleMap d) q
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          integral_mono_ae hH_int (hswap_int.add htri_int) hH_le
      _ = (∫ q, K_base (elasticSwapTripleMap d q)
              ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) +
            ∫ q, K_base (elasticTripleMap d q)
              ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          integral_add hswap_int htri_int
      _ = (∫ q, K_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) +
            ∫ q, K_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
          rw [integral_comp_measurePreserving (measurePreserving_elasticSwapTripleMap d) htrip.1,
            integral_comp_measurePreserving (measurePreserving_elasticTripleMap d) htrip.1]
      _ ≤ 2 * (C_f * Real.exp (1 / 8)) * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := by
          linarith [htrip.2.2]
  let K_loss : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ B (q.1.1 - q.1.2) q.2 * g₂ q.1.1 * g₁ q.1.2
  have hK_loss_eq : K_loss = K_base ∘ swapTripleMap d := by
    ext q
    dsimp only [K_loss, K_base, Function.comp_def, swapTripleMap, B]
    rw [gradCutoffKernel_sym_comm]
    ring
  have hK_loss_int : Integrable K_loss ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    rw [hK_loss_eq]
    exact (measurePreserving_swapTripleMap d).integrable_comp_of_integrable htrip.1
  have hK_loss_assoc : Integrable (K_loss ∘ MeasurableEquiv.prodAssoc.symm)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (hmp_assoc.symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hK_loss_int
  have hloss_pt : ∀ v, -(ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v))) ≤
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        K_loss (MeasurableEquiv.prodAssoc.symm (v, p))
          ∂(volume.prod (sphereSurfaceMeasure d)) := by
    intro v
    let L₁ := ∫ vStar, boltzmannLossInnerIntegrand B f₁ v vStar
    let L₂ := ∫ vStar, boltzmannLossInnerIntegrand B f₂ v vStar
    have hL₁_nn : 0 ≤ L₁ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_ne_volume hd v] with vStar hv
      have hang := boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb
        (sub_ne_zero.mpr (Ne.symm hv))
      dsimp only [boltzmannLossInnerIntegrand_apply]
      rw [hang.2]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (gradCutoffConst_pos hd hb).le) (hf₁_nn vStar)
    have hsplit_l : -(ψ v * (phiAbsDeriv (ε v) (w v) *
          (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v))) =
        -(ψ v * (phiAbsDeriv (ε v) (w v) * w v * L₁)) +
          -(ψ v * (phiAbsDeriv (ε v) (w v) * f₂ v * (L₁ - L₂))) := by
      rw [boltzmannLossOp_apply, boltzmannLossOp_apply]
      dsimp only [L₁, L₂, w, boltzmannLossInnerIntegrand_apply]; ring
    have h1_nonpos : -(ψ v * (phiAbsDeriv (ε v) (w v) * w v * L₁)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (phiAbsDeriv_mul_self_nonneg (ε v) (w v)) hL₁_nn))
    have h2_bd : -(ψ v * (phiAbsDeriv (ε v) (w v) * f₂ v * (L₁ - L₂))) ≤
        g₂ v * |L₁ - L₂| := by
      calc -(ψ v * (phiAbsDeriv (ε v) (w v) * f₂ v * (L₁ - L₂)))
          ≤ |ψ v * (phiAbsDeriv (ε v) (w v) * f₂ v * (L₁ - L₂))| := neg_le_abs _
        _ = ψ v * |phiAbsDeriv (ε v) (w v)| * |f₂ v| * |L₁ - L₂| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
        _ ≤ ψ v * 1 * max |f₁ v| |f₂ v| * |L₁ - L₂| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (abs_phiAbsDeriv_le_one (hε_pos v) (w v)) (Real.exp_pos _).le)
              (le_max_right _ _) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le zero_le_one)
        _ = g₂ v * |L₁ - L₂| := by dsimp only [g₂]; ring
    have hdiff_eq : L₁ - L₂ =
        ∫ vStar, (boltzmannLossInnerIntegrand B f₁ v vStar -
          boltzmannLossInnerIntegrand B f₂ v vStar) :=
      (integral_sub (hloss₁ v) (hloss₂ v)).symm
    have hnorm_l : |L₁ - L₂| ≤
        ∫ vStar, ‖boltzmannLossInnerIntegrand B f₁ v vStar -
          boltzmannLossInnerIntegrand B f₂ v vStar‖ := by
      rw [hdiff_eq, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have hp_dom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K_loss (MeasurableEquiv.prodAssoc.symm (v, p)))
        (volume.prod (sphereSurfaceMeasure d)) := by
      have hdom_k : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (g₂ v * ((2 * C_f + a) * Real.exp (1 / 8))) *
            (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)))
          (volume.prod (sphereSurfaceMeasure d)) :=
        (hK_ker v).1.const_mul _
      have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          K_loss (MeasurableEquiv.prodAssoc.symm (v, p))) := by
        change Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B (v - p.1) p.2 * g₂ v * g₁ p.1)
        refine ((Measurable.mul ?_ ?_).mul measurable_const).mul (hg₁_m.comp measurable_fst)
        · exact ((continuous_norm.comp
            (continuous_const.sub continuous_fst)).measurable).pow_const γ
        · refine (measurable_symCutoffProfile b).comp ?_
          exact (((continuous_const.sub continuous_fst).inner continuous_snd).measurable).div
            (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable
      refine hdom_k.mono' hm_p.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      change ‖B (v - p.1) p.2 * g₂ v * g₁ p.1‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)
        (hg₂_nn v)) (hg₁_nn p.1))]
      calc B (v - p.1) p.2 * g₂ v * g₁ p.1
          ≤ B (v - p.1) p.2 * g₂ v *
              (((2 * C_f + a) * Real.exp (1 / 8)) * Real.exp (-‖p.1‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hg₁_bd p.1)
              (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (hg₂_nn v))
        _ = (g₂ v * ((2 * C_f + a) * Real.exp (1 / 8))) *
              (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by ring
    have hpt_ae : (fun vStar ↦ g₂ v * ‖boltzmannLossInnerIntegrand B f₁ v vStar -
          boltzmannLossInnerIntegrand B f₂ v vStar‖) ≤ᵐ[volume]
        fun vStar ↦ ∫ uω, K_loss (MeasurableEquiv.prodAssoc.symm (v, (vStar, uω)))
          ∂sphereSurfaceMeasure d := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      have hang := boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb hne
      have h1_le_ψ : 1 ≤ ψ vStar := Real.one_le_exp (mul_nonneg hc0 (by positivity))
      have hw_le_g₁ : |w vStar| ≤ g₁ vStar := by
        calc |w vStar| ≤ phiAbs (ε vStar) (w vStar) + ε vStar :=
              abs_le_phiAbs_add (hε_pos vStar).le _
          _ = 1 * (phiAbs (ε vStar) (w vStar) + ε vStar) := (one_mul _).symm
          _ ≤ ψ vStar * (phiAbs (ε vStar) (w vStar) + ε vStar) :=
              mul_le_mul_of_nonneg_right h1_le_ψ
                (add_nonneg (phiAbs_nonneg (hε_pos vStar).le _) (hε_pos vStar).le)
      dsimp only [boltzmannLossInnerIntegrand_apply]
      have hsub_f : boltzmannAngularIntegral B (v - vStar) * f₁ vStar -
            boltzmannAngularIntegral B (v - vStar) * f₂ vStar =
          boltzmannAngularIntegral B (v - vStar) * w vStar := by
        dsimp only [w]; ring
      rw [hsub_f, Real.norm_eq_abs, abs_mul, hang.2,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (gradCutoffConst_pos hd hb).le),
        ← hang.2, boltzmannAngularIntegral_apply, ← integral_mul_const, ← integral_const_mul]
      have hK_eq_uω : (fun uω ↦ K_loss (MeasurableEquiv.prodAssoc.symm (v, (vStar, uω)))) =
          fun uω ↦ g₂ v * g₁ vStar * B (v - vStar) uω := by
        ext uω
        change B (v - vStar) uω * g₂ v * g₁ vStar = _
        ring
      rw [hK_eq_uω]
      refine le_of_eq_of_le (by ring) ?_
      refine integral_mono ((hang.1.mul_const _).const_mul _) (hang.1.const_mul _) fun uω ↦ ?_
      calc g₂ v * (B (v - vStar) uω * |w vStar|)
          = g₂ v * |w vStar| * B (v - vStar) uω := by ring
        _ ≤ g₂ v * g₁ vStar * B (v - vStar) uω :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le_g₁ (hg₂_nn v))
              (gradCutoffKernel_sym_nonneg γ b _ _)
    calc -(ψ v * (phiAbsDeriv (ε v) (w v) *
            (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v)))
        ≤ g₂ v * |L₁ - L₂| := by linarith
      _ ≤ g₂ v * ∫ vStar, ‖boltzmannLossInnerIntegrand B f₁ v vStar -
            boltzmannLossInnerIntegrand B f₂ v vStar‖ :=
          mul_le_mul_of_nonneg_left hnorm_l (hg₂_nn v)
      _ = ∫ vStar, g₂ v * ‖boltzmannLossInnerIntegrand B f₁ v vStar -
            boltzmannLossInnerIntegrand B f₂ v vStar‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ vStar, ∫ uω, K_loss (MeasurableEquiv.prodAssoc.symm (v, (vStar, uω)))
            ∂sphereSurfaceMeasure d :=
          integral_mono_ae (((hloss₁ v).sub (hloss₂ v)).norm.const_mul _)
            hp_dom.integral_prod_left hpt_ae
      _ = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            K_loss (MeasurableEquiv.prodAssoc.symm (v, p))
              ∂(volume.prod (sphereSurfaceMeasure d)) :=
          (integral_prod _ hp_dom).symm
  have hloss_le : (∫ v, -(ψ v * (phiAbsDeriv (ε v) (w v) *
        (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v)))) ≤
      (C_f * Real.exp (1 / 8)) * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := by
    calc (∫ v, -(ψ v * (phiAbsDeriv (ε v) (w v) *
            (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v))))
        ≤ ∫ v, ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            K_loss (MeasurableEquiv.prodAssoc.symm (v, p))
              ∂(volume.prod (sphereSurfaceMeasure d)) :=
          integral_mono hloss_int.neg hK_loss_assoc.integral_prod_left hloss_pt
      _ = ∫ q, K_loss q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
          rw [← integral_prod (fun z ↦ K_loss (MeasurableEquiv.prodAssoc.symm z)) hK_loss_assoc,
            hmp_assoc.symm.integral_comp' (g := K_loss)]
      _ = ∫ q, K_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
          rw [hK_loss_eq]
          exact integral_comp_measurePreserving (measurePreserving_swapTripleMap d) htrip.1
      _ ≤ (C_f * Real.exp (1 / 8)) * K_ker * ∫ u, (1 + ‖u‖ ^ 2) * g₁ u := htrip.2.2
  have hg₁_split : (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) =
      (∫ u, (1 + ‖u‖ ^ 2) * g₁₀ u) + ∫ u, (1 + ‖u‖ ^ 2) * (a * g_err u) := by
    rw [← integral_add hphi_int hg_err_int]
    congr 1; ext u; dsimp only [g₁, g₁₀, g_err, ε]; ring
  have hg_err_le : (∫ u, (1 + ‖u‖ ^ 2) * (a * g_err u)) ≤
      a * Real.exp (1 / 8) *
        ∫ v : EuclideanSpace ℝ (Fin d),
          (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
    calc (∫ u, (1 + ‖u‖ ^ 2) * (a * g_err u))
        ≤ ∫ u, (a * Real.exp (1 / 8)) *
            ((1 + ‖u‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖u‖ ^ 2)) := by
          refine integral_mono hg_err_int (hbase_one.const_mul _) fun u ↦ ?_
          rw [Real.rpow_one]
          have hexp8 : -(1 / 8 : ℝ) * ‖u‖ ^ 2 = -‖u‖ ^ 2 / 8 := by ring
          rw [hexp8]
          calc (1 + ‖u‖ ^ 2) * (a * (ψ u * Real.exp (-‖u‖ ^ 2 / 4)))
              = a * (1 + ‖u‖ ^ 2) * (ψ u * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
            _ ≤ a * (1 + ‖u‖ ^ 2) * (Real.exp (1 / 8) * Real.exp (-‖u‖ ^ 2 / 8)) :=
                mul_le_mul_of_nonneg_left (hψ_exp_le u) (by positivity)
            _ = (a * Real.exp (1 / 8)) *
                  ((1 + ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2 / 8)) := by ring
      _ = a * Real.exp (1 / 8) * ∫ v : EuclideanSpace ℝ (Fin d),
            (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) :=
          integral_const_mul _ _
  have hg₁₀_int_nn : 0 ≤ ∫ u, (1 + ‖u‖ ^ 2) * g₁₀ u :=
    integral_nonneg fun u ↦ mul_nonneg (by positivity) (hg₁₀_nn u)
  have hexp_sq : Real.exp (1 / 8) * Real.exp (1 / 8) = Real.exp (1 / 4) := by
    rw [← Real.exp_add]; congr 1; norm_num
  calc (∫ v, ψ v * (phiAbsDeriv (ε v) (w v) *
          (boltzmannGainOp B f₁ v - boltzmannGainOp B f₂ v))) +
        ∫ v, -(ψ v * (phiAbsDeriv (ε v) (w v) *
          (boltzmannLossOp B f₁ v - boltzmannLossOp B f₂ v)))
      ≤ 2 * (C_f * Real.exp (1 / 8)) * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) +
          (C_f * Real.exp (1 / 8)) * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) :=
        add_le_add hgain_le hloss_le
    _ = 3 * C_f * Real.exp (1 / 8) * K_ker * (∫ u, (1 + ‖u‖ ^ 2) * g₁ u) := by ring
    _ ≤ 3 * C_f * Real.exp (1 / 8) * K_ker *
          ((∫ u, (1 + ‖u‖ ^ 2) * g₁₀ u) + a * Real.exp (1 / 8) *
            ∫ v : EuclideanSpace ℝ (Fin d),
              (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hg₁_split]
        exact add_le_add le_rfl hg_err_le
    _ = (3 * C_f * Real.exp (1 / 8) * K_ker) * (∫ u, (1 + ‖u‖ ^ 2) * g₁₀ u) +
          a * (3 * C_f * (Real.exp (1 / 8) * Real.exp (1 / 8)) * K_ker *
            ∫ v : EuclideanSpace ℝ (Fin d),
              (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by ring
    _ = (3 * C_f * Real.exp (1 / 8) * K_ker) * (∫ u, (1 + ‖u‖ ^ 2) * g₁₀ u) +
          a * C_err := by
        rw [hexp_sq]
    _ ≤ K_gron * (∫ u, (1 + ‖u‖ ^ 2) * g₁₀ u) + a * C_err := by
        gcongr; dsimp only [K_gron]; linarith

end CollisionEntropyEstimates

end PaperLib.MeasureTheory
