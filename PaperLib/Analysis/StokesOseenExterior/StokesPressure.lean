/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.Sobolev.StarShapedPoincare
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local-to-Global $L^q$ Upgrade from Weak Gradients on Bounded Lipschitz Domains

Proves that every locally integrable scalar function on a bounded open Lipschitz domain
$D \subset \mathbb{R}^n$ ($n > 0$) whose weak gradient belongs to $L^q(D; \mathbb{R}^n)$ for
$1 \le q < \infty$ automatically belongs to $L^q(D)$, together with the corresponding corollary
for complex-valued scalar fields.

The interior estimate mollifies to $C^1$ functions and applies the star-shaped Poincaré–Wirtinger
inequality on concentric balls. Near each boundary point $z \in \partial D$, a rigid boundary
graph chart represents $D$ as an epigraph over an $M$-Lipschitz profile; shifted epigraph patches
anchored at an interior apex are star-convex with uniform inner and outer concentric balls,
allowing uniform $L^q$ control via mollification, inner-ball mean transfer, and monotone
exhaustion (`TauCeti.eLpNorm_sub_const_restrict_le_liminf`). A finite open cover of $\overline{D}$
then yields global $L^q(D)$ integrability.

## Main declarations

* `PaperLib.Analysis.memLp_of_hasWeakFDerivOn_of_hasLipschitzBoundary`:
  $L^q$ upgrade ($1 \le q < \infty$) for real scalar fields on bounded open domains with
  `MeasureTheory.HasLipschitzBoundary`.
* `PaperLib.Analysis.memLp_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain`:
  $L^q$ upgrade ($1 \le q < \infty$) on `MeasureTheory.IsBoundedLipschitzDomain`.
* `PaperLib.Analysis.memLp_complex_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain`:
  $L^q$ upgrade ($1 \le q < \infty$) for complex scalar fields whose real and imaginary parts
  have $L^q$ weak derivatives on a `MeasureTheory.IsBoundedLipschitzDomain`.
-/

public section

noncomputable section

namespace PaperLib.Analysis

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

section WeakGradientLpUpgrade

private lemma exists_bump_seq_subset {n : ℕ} {Q V : Opens (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin n)))))
    (hQV : closure (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) ∧
      ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ (Q : Set (EuclideanSpace ℝ (Fin n))) →
        closedBall x (φ k).rOut ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) := by
  have hex_r : ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ closure (Q : Set (EuclideanSpace ℝ (Fin n))),
        closedBall x r ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) := by
    by_cases hne : (closure (Q : Set (EuclideanSpace ℝ (Fin n)))).Nonempty
    · obtain ⟨r, hr, hsub⟩ := hQ_comp.exists_thickening_subset_open V.isOpen hQV
      refine ⟨r / 2, half_pos hr, fun x hx y hy ↦ hsub ?_⟩
      rw [Metric.mem_thickening_iff]
      exact ⟨x, hx, lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr)⟩
    · refine ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨r, hr, hr_sub⟩ := hex_r
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    { rIn := r / (2 * ((k : ℝ) + 1))
      rOut := r / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact div_lt_div_of_pos_left hr hden (by linarith) }
  refine ⟨φ, ?_, fun k x hx ↦ ?_⟩
  · have h0 := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
    exact h0.congr fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; rfl
  · refine (closedBall_subset_closedBall ?_).trans (hr_sub x (subset_closure hx))
    exact div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma eLpNorm_sub_setAverage_le_mean_transfer {n : ℕ}
    {Q S : Set (EuclideanSpace ℝ (Fin n))} (hSQ : S ⊆ Q) (hS0 : volume S ≠ 0)
    (hQ_lt : volume Q < ⊤) {x₀ : EuclideanSpace ℝ (Fin n)} {R_out : ℝ}
    (hQR : Q ⊆ ball x₀ R_out) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f Q volume) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) :
    eLpNorm (fun x ↦ f x - ⨍ y in S, f y) q (volume.restrict Q) ≤
      ENNReal.ofReal (1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
          (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
        eLpNorm (fun x ↦ f x - ⨍ y in Q, f y) q (volume.restrict Q) := by
  let μQ := volume.restrict Q
  let μS := volume.restrict S
  let d : ℝ := ⨍ y in Q, f y
  let c : ℝ := ⨍ y in S, f y
  have hS_lt : volume S < ⊤ := (measure_mono hSQ).trans_lt hQ_lt
  have hS_pos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS_lt.ne
  have : IsFiniteMeasure μS := ⟨by simpa [μS] using hS_lt⟩
  have hfS : Integrable f μS := hf.mono_set hSQ
  have hcd_eq : c - d = ⨍ y in S, (f y - d) := by
    have hint_sub : ∫ y in S, (f y - d) = (∫ y in S, f y) - volume.real S * d := by
      rw [integral_sub hfS (integrable_const d), setIntegral_const, smul_eq_mul]
    rw [setAverage_eq, hint_sub, smul_eq_mul, mul_sub]
    have hmul : (volume.real S)⁻¹ * (volume.real S * d) = d := by
      field_simp [hS_pos.ne']
    rw [hmul, ← smul_eq_mul, ← setAverage_eq]
  have hdc_norm : ‖d - c‖ ≤ (volume.real S)⁻¹ * ∫ y in S, ‖f y - d‖ := by
    rw [norm_sub_rev, hcd_eq, setAverage_eq, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have h1_mem : MemLp (fun y ↦ f y - d) 1 μS :=
    memLp_one_iff_integrable.2 (hfS.sub (integrable_const d))
  have h1_eq : (eLpNorm (fun y ↦ f y - d) 1 μS).toReal = ∫ y in S, ‖f y - d‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm h1_mem.aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm h1_mem.aestronglyMeasurable]
  have h1_le_q : eLpNorm (fun y ↦ f y - d) 1 μS ≤
      eLpNorm (fun y ↦ f y - d) q μS * (volume S) ^ (1 - 1 / q.toReal) := by
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := μS) (f := fun y ↦ f y - d) (p := 1) (q := q) hq one_pos
    simpa [μS, Measure.restrict_apply_univ] using hcmp
  have hS_mono : eLpNorm (fun y ↦ f y - d) q μS ≤ eLpNorm (fun y ↦ f y - d) q μQ :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hSQ le_rfl)
  have h_eLp_const : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ d - c) q μQ ≤
      ‖d - c‖ₑ * (volume Q) ^ (1 / q.toReal) := by
    have h0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    simpa [μQ, Measure.restrict_apply_univ] using
      (eLpNorm_const' (μ := μQ) (p := q) (d - c) h0 hq').le
  have h_volQ_le : (volume Q) ^ (1 / q.toReal) ≤ (volume (ball x₀ R_out)) ^ (1 / q.toReal) := by
    gcongr
  have h_enorm_dc : ‖d - c‖ₑ ≤ ENNReal.ofReal (volume.real S)⁻¹ *
      (volume S) ^ (1 - 1 / q.toReal) * eLpNorm (fun y ↦ f y - d) q μQ := by
    calc ‖d - c‖ₑ = ENNReal.ofReal ‖d - c‖ := by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal ((volume.real S)⁻¹ * ∫ y in S, ‖f y - d‖) :=
          ENNReal.ofReal_le_ofReal hdc_norm
      _ = ENNReal.ofReal (volume.real S)⁻¹ *
            ENNReal.ofReal (eLpNorm (fun y ↦ f y - d) 1 μS).toReal := by
          rw [h1_eq, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (volume.real S)⁻¹ * eLpNorm (fun y ↦ f y - d) 1 μS := by
          rw [ENNReal.ofReal_toReal h1_mem.eLpNorm_ne_top]
      _ ≤ ENNReal.ofReal (volume.real S)⁻¹ *
            (eLpNorm (fun y ↦ f y - d) q μS * (volume S) ^ (1 - 1 / q.toReal)) := by
          gcongr
      _ ≤ ENNReal.ofReal (volume.real S)⁻¹ *
            (eLpNorm (fun y ↦ f y - d) q μQ * (volume S) ^ (1 - 1 / q.toReal)) := by
          gcongr
      _ = ENNReal.ofReal (volume.real S)⁻¹ * (volume S) ^ (1 - 1 / q.toReal) *
            eLpNorm (fun y ↦ f y - d) q μQ := by ring
  have h_ball_eq : (volume (ball x₀ R_out)) ^ (1 / q.toReal) =
      ENNReal.ofReal (volume.real (ball x₀ R_out) ^ (1 / q.toReal)) := by
    rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact ENNReal.ofReal_rpow_of_nonneg (x := volume.real (ball x₀ R_out)) (p := 1 / q.toReal)
      ENNReal.toReal_nonneg (by positivity)
  have h_S_eq : (volume S) ^ (1 - 1 / q.toReal) =
      ENNReal.ofReal (volume.real S ^ (1 - 1 / q.toReal)) := by
    rw [← ENNReal.ofReal_toReal hS_lt.ne]
    exact ENNReal.ofReal_rpow_of_pos (p := 1 - 1 / q.toReal) hS_pos
  have h_const_bound : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ d - c) q μQ ≤
      ENNReal.ofReal (volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
          (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
        eLpNorm (fun y ↦ f y - d) q μQ := by
    calc eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ d - c) q μQ
        ≤ ‖d - c‖ₑ * (volume Q) ^ (1 / q.toReal) := h_eLp_const
      _ ≤ (ENNReal.ofReal (volume.real S)⁻¹ * (volume S) ^ (1 - 1 / q.toReal) *
            eLpNorm (fun y ↦ f y - d) q μQ) * (volume (ball x₀ R_out)) ^ (1 / q.toReal) := by
          gcongr
      _ = ((volume (ball x₀ R_out)) ^ (1 / q.toReal) * ENNReal.ofReal (volume.real S)⁻¹ *
            (volume S) ^ (1 - 1 / q.toReal)) * eLpNorm (fun y ↦ f y - d) q μQ := by ring
      _ = ENNReal.ofReal (volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
            (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
            eLpNorm (fun y ↦ f y - d) q μQ := by
          rw [h_ball_eq, h_S_eq, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hsplit : (fun x ↦ f x - c) = (fun x ↦ f x - d) + (fun _ ↦ d - c) := by
    ext x; simp [Pi.add_apply]
  calc eLpNorm (fun x ↦ f x - c) q μQ
      ≤ eLpNorm (fun x ↦ f x - d) q μQ +
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ d - c) q μQ := by
        rw [hsplit]; exact eLpNorm_add_le hq
    _ ≤ 1 * eLpNorm (fun x ↦ f x - d) q μQ +
          ENNReal.ofReal (volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
            (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
            eLpNorm (fun x ↦ f x - d) q μQ := by
        rw [one_mul]; exact add_le_add_right h_const_bound _
    _ = ENNReal.ofReal (1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
          (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
          eLpNorm (fun x ↦ f x - d) q μQ := by
        rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]

private lemma eLpNorm_sub_avg_le_of_w11_starConvex_sub {n : ℕ}
    {Q V : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ R_out : ℝ}
    (hQ_star : StarConvex ℝ x₀ (Q : Set (EuclideanSpace ℝ (Fin n))))
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R_out)
    (hB₀ : ball x₀ r₀ ⊆ (Q : Set (EuclideanSpace ℝ (Fin n))))
    (hQR : (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball x₀ R_out)
    (hQ_comp : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin n)))))
    (hQV : closure (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSQ : S ⊆ (Q : Set (EuclideanSpace ℝ (Fin n)))) (hS0 : volume S ≠ 0)
    (u : TauCeti.W1p volume V 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hgradq : MemLp (TauCeti.W1p.gradient u) q
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))) :
    eLpNorm (fun x ↦ TauCeti.W1p.value u x - ⨍ y in S, TauCeti.W1p.value u y) q
        (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal ((1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
          (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
          starConvexPoincareConst n r₀ R_out) *
        eLpNorm (TauCeti.W1p.gradient u) q
          (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hQ_bdd : Bornology.IsBounded (Q : Set (EuclideanSpace ℝ (Fin n))) :=
    isBounded_ball.subset hQR
  have hQleV : (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) :=
    subset_closure.trans hQV
  obtain ⟨φ, hφ_lim, hφ_sub⟩ := exists_bump_seq_subset hQ_comp hQV
  let w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    TauCeti.Wkp.smoothField (φ k) (TauCeti.W1p.value u)
  have hw_cd : ∀ k, ContDiffOn ℝ 1 (w k) (Q : Set (EuclideanSpace ℝ (Fin n))) := fun k ↦
    ((TauCeti.Wkp.contDiff_smoothField (φ k) (TauCeti.W1p.value u)).of_le (by simp)).contDiffOn
  have hw_grad : ∀ k, ∀ x ∈ (Q : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (w k) x =
        innerSL ℝ (TauCeti.Wkp.smoothField (φ k) (TauCeti.W1p.gradient u) x) :=
    fun k x hx ↦ by
      have h1 := TauCeti.Wkp.gradient_smoothField (u : TauCeti.Wkp volume V 1 1) (φ k) x
        (hφ_sub k x hx)
      have hvo : TauCeti.Wkp.value 1 (u : TauCeti.Wkp volume V 1 1) = TauCeti.W1p.value u :=
        TauCeti.Wkp.value_one u
      have hgo : TauCeti.Wkp.iteratedGradient 0 (u : TauCeti.Wkp volume V 1 1) =
          TauCeti.W1p.gradient u :=
        TauCeti.Wkp.iteratedGradient_zero u
      rw [hvo, hgo] at h1
      rw [← toDual_gradient]
      change innerSL ℝ (gradient (w k) x) = _
      exact congrArg (innerSL ℝ) h1
  have hw_grad_le : ∀ k,
      eLpNorm (fderiv ℝ (w k)) q (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) ≤
        eLpNorm (TauCeti.W1p.gradient u) q
          (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) := fun k ↦ by
    have hmeas1 : AEStronglyMeasurable (fderiv ℝ (w k))
        (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((TauCeti.Wkp.contDiff_smoothField (φ k) (TauCeti.W1p.value u)).continuous_fderiv
        (by simp)).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable (TauCeti.Wkp.smoothField (φ k) (TauCeti.W1p.gradient u))
        (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) :=
      (TauCeti.Wkp.contDiff_smoothField (φ k)
        (TauCeti.W1p.gradient u)).continuous.aestronglyMeasurable
    have hnorm_ae : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ (w k) x‖ = ‖TauCeti.Wkp.smoothField (φ k) (TauCeti.W1p.gradient u) x‖ :=
      (ae_restrict_mem Q.isOpen.measurableSet).mono fun x hx ↦ by
        rw [hw_grad k x hx, innerSL_apply_norm]
    have hmem_ind : MemLp ((V : Set (EuclideanSpace ℝ (Fin n))).indicator
        (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) q
        volume :=
      (memLp_indicator_iff_restrict V.isOpen.measurableSet.nullMeasurableSet).2 hgradq
    calc eLpNorm (fderiv ℝ (w k)) q (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n))))
        = eLpNorm (TauCeti.Wkp.smoothField (φ k) (TauCeti.W1p.gradient u)) q
            (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) :=
          eLpNorm_congr_norm_ae hmeas1 hmeas2 hnorm_ae
      _ ≤ eLpNorm (TauCeti.Wkp.smoothField (φ k) (TauCeti.W1p.gradient u)) q volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm ((V : Set (EuclideanSpace ℝ (Fin n))).indicator
            (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
            q volume := by
          rw [TauCeti.Wkp.smoothField_def]
          exact TauCeti.eLpNorm_normed_convolution_le hq' (φ k) hmem_ind
      _ = eLpNorm (TauCeti.W1p.gradient u) q
            (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
          eLpNorm_indicator_eq_eLpNorm_restrict V.isOpen.measurableSet.nullMeasurableSet
  have hpw_k : ∀ k, eLpNorm (fun x ↦ w k x - ⨍ y in S, w k y) q
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal ((1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
          (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
          starConvexPoincareConst n r₀ R_out) *
        eLpNorm (TauCeti.W1p.gradient u) q
          (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) := fun k ↦ by
    have hw_intQ : IntegrableOn (w k) (Q : Set (EuclideanSpace ℝ (Fin n))) volume :=
      (TauCeti.Wkp.contDiff_smoothField (φ k)
        (TauCeti.W1p.value u)).continuous.continuousOn.integrableOn_compact hQ_comp |>.mono_set
        subset_closure
    have htr := eLpNorm_sub_setAverage_le_mean_transfer hSQ hS0 hQ_bdd.measure_lt_top hQR
      hw_intQ hq hq'
    have hsc := eLpNorm_sub_setAverage_le_of_starConvex_of_ball (μ := volume) Q.isOpen
      hQ_star hr₀ hr₀R hB₀ hQR (hw_cd k) hq hq'
    rw [finrank_euclideanSpace_fin] at hsc
    have hc1 : 0 ≤ 1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
        (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal) := by positivity
    calc eLpNorm (fun x ↦ w k x - ⨍ y in S, w k y) q
            (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n))))
        ≤ ENNReal.ofReal (1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
              (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
            eLpNorm (fun x ↦ w k x - ⨍ y in (Q : Set (EuclideanSpace ℝ (Fin n))), w k y) q
              (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) := htr
      _ ≤ ENNReal.ofReal (1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
              (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
            (ENNReal.ofReal (starConvexPoincareConst n r₀ R_out) *
              eLpNorm (fderiv ℝ (w k)) q
                (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n))))) := by
          gcongr
      _ ≤ ENNReal.ofReal (1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
              (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
            (ENNReal.ofReal (starConvexPoincareConst n r₀ R_out) *
              eLpNorm (TauCeti.W1p.gradient u) q
                (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))) := by
          gcongr; exact hw_grad_le k
      _ = ENNReal.ofReal ((1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
              (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
              starConvexPoincareConst n r₀ R_out) *
            eLpNorm (TauCeti.W1p.gradient u) q
              (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc1]
  have hL1 : Tendsto (fun k ↦ eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n))))) atTop (𝓝 0) := by
    have hV := TauCeti.Wkp.tendsto_eLpNorm_smoothField_sub (mu := volume) (Omega := V) (p := 1)
      ENNReal.one_ne_top hφ_lim (TauCeti.W1p.value u)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hQleV le_rfl)
  have hL1_S : Tendsto (fun k ↦
      eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
        (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hSQ le_rfl)
  have hS_lt_top : volume S < ⊤ := (measure_mono hSQ).trans_lt hQ_bdd.measure_lt_top
  have havg : Tendsto (fun k ↦ ⨍ y in S, w k y) atTop
      (𝓝 (⨍ y in S, TauCeti.W1p.value u y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hvol_pos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS_lt_top.ne
    have hL1_toReal : Tendsto (fun k ↦
        (eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
          (volume.restrict S)).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL1_S
      rw [ENNReal.toReal_zero] at hc
      exact hc.congr fun _ ↦ rfl
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1_toReal (ε * volume.real S) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hw_int : Integrable (w k) (volume.restrict S) :=
      ((TauCeti.Wkp.contDiff_smoothField (φ k)
        (TauCeti.W1p.value u)).continuous.continuousOn.integrableOn_compact
        hQ_comp).mono_set (hSQ.trans subset_closure)
    have hu_int : Integrable (TauCeti.W1p.value u) (volume.restrict S) :=
      (memLp_one_iff_integrable.1 (Lp.memLp (TauCeti.W1p.value u))).mono_measure
        (Measure.restrict_mono (hSQ.trans hQleV) le_rfl)
    have hdiff_eq : (⨍ y in S, w k y) - ⨍ y in S, TauCeti.W1p.value u y =
        (volume.real S)⁻¹ * ∫ y in S, (w k y - TauCeti.W1p.value u y) := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_sub,
        ← integral_sub hw_int hu_int]
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
    have hint_le : |∫ y in S, (w k y - TauCeti.W1p.value u y)| ≤
        (eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
          (volume.restrict S)).toReal := by
      have hmem : MemLp (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
          (volume.restrict S) :=
        memLp_one_iff_integrable.2 (hw_int.sub hu_int)
      calc |∫ y in S, (w k y - TauCeti.W1p.value u y)|
          = ‖∫ y in S, (w k y - TauCeti.W1p.value u y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in S, ‖w k y - TauCeti.W1p.value u y‖ := norm_integral_le_integral_norm _
        _ = (eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
              (volume.restrict S)).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
            exact integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable
    have hsmall : (eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
        (volume.restrict S)).toReal < ε * volume.real S := by
      have hbn := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hbn
      exact hbn
    calc (volume.real S)⁻¹ * |∫ y in S, (w k y - TauCeti.W1p.value u y)|
        ≤ (volume.real S)⁻¹ *
            (eLpNorm (w k - (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)) 1
              (volume.restrict S)).toReal := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ < (volume.real S)⁻¹ * (ε * volume.real S) :=
          mul_lt_mul_of_pos_left hsmall (inv_pos.mpr hvol_pos)
      _ = ε := by field_simp [hvol_pos.ne']
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  have hlim_ae : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k ↦ w (ns k) x - ⨍ y in S, w (ns k) y) atTop
        (𝓝 (TauCeti.W1p.value u x - ⨍ y in S, TauCeti.W1p.value u y)) :=
    hae.mono fun x hx ↦ hx.sub (havg.comp hns.tendsto_atTop)
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q)
    (fun k ↦ ((TauCeti.Wkp.contDiff_smoothField (φ (ns k))
      (TauCeti.W1p.value u)).continuous.sub continuous_const).aestronglyMeasurable)
    (fun x ↦ TauCeti.W1p.value u x - ⨍ y in S, TauCeti.W1p.value u y)
    (((Lp.aestronglyMeasurable (TauCeti.W1p.value u)).mono_measure
      (Measure.restrict_mono hQleV le_rfl)).sub aestronglyMeasurable_const)
    hlim_ae
  exact hfatou.trans (Filter.liminf_le_of_frequently_le'
    (Filter.Frequently.of_forall fun k ↦ hpw_k (ns k)))

private lemma memLp_real_of_hasWeakFDerivOn_interior {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrableOn u (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hw : TauCeti.HasWeakFDerivOn volume D u (fun x ↦ innerSL ℝ (g x)))
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hg : MemLp g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (D : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ r : ℝ, 0 < r ∧ MemLp u q (volume.restrict (ball x r)) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp D.isOpen x hx
  have hr : 0 < ε / 4 := by positivity
  let Q : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x (ε / 4), isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x (ε / 2), isOpen_ball⟩
  have hV_cl : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (D : Set (EuclideanSpace ℝ (Fin n))) :=
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans hball
  have hV_le : V ≤ D := subset_closure.trans hV_cl
  have hQ_cl : closure (Q : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin n))) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have huV1 : MemLp u 1 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_one_iff_integrable.2 ((hu.integrableOn_compact_subset hV_cl
      isBounded_ball.isCompact_closure).mono_set subset_closure)
  have hgVq : MemLp g q (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    hg.mono_measure (Measure.restrict_mono hV_le le_rfl)
  have hgV1 : MemLp g 1 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) := by
    have : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨by simpa [V] using measure_ball_lt_top⟩
    exact hgVq.mono_exponent hq
  have hwfV : TauCeti.HasWeakFDerivOn volume V (huV1.toLp u)
      (fun y ↦ innerSL ℝ (hgV1.toLp g y)) :=
    ((hw.mono hV_le).congr_ae huV1.coeFn_toLp.symm).congr_ae_deriv
      (hgV1.coeFn_toLp.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  let U : TauCeti.W1p volume V 1 := TauCeti.W1p.mk (huV1.toLp u) (hgV1.toLp g) hwfV
  have hU_val : TauCeti.W1p.value U =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] u := by
    rw [TauCeti.W1p.value_mk]; exact huV1.coeFn_toLp
  have hU_grad : TauCeti.W1p.gradient U =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      g := by
    rw [TauCeti.W1p.gradient_mk]; exact hgV1.coeFn_toLp
  have hbound := eLpNorm_sub_avg_le_of_w11_starConvex_sub (Q := Q) (V := V)
    ((convex_ball x (ε / 4)).starConvex (mem_ball_self hr)) (x₀ := x) hr le_rfl
    Subset.rfl Subset.rfl isBounded_ball.isCompact_closure hQ_cl
    (S := (Q : Set (EuclideanSpace ℝ (Fin n)))) Subset.rfl
    (measure_ball_pos volume x hr).ne' U hq hq' (hgVq.ae_eq hU_grad.symm)
  have hlt : eLpNorm (fun y ↦ TauCeti.W1p.value U y -
        ⨍ z in (Q : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value U z) q
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) < ⊤ :=
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hgVq.ae_eq hU_grad.symm).eLpNorm_lt_top)
  have : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa [Q] using measure_ball_lt_top⟩
  have hsub_mem : MemLp (fun y ↦ TauCeti.W1p.value U y -
        ⨍ z in (Q : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value U z) q
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [memLp_iff]; exact hlt
  have hval_mem : MemLp (TauCeti.W1p.value U) q
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) := by
    have heq : (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin n) → ℝ) =
        (fun y ↦ TauCeti.W1p.value U y -
            ⨍ z in (Q : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value U z) +
          fun _ ↦ ⨍ z in (Q : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value U z := by
      ext y; simp
    rw [heq]; exact hsub_mem.add (memLp_const _)
  exact ⟨ε / 4, hr, hval_mem.ae_eq (hU_val.filter_mono
    (ae_mono (Measure.restrict_mono (subset_closure.trans hQ_cl) le_rfl)))⟩

private def shiftedEpigraph {n : ℕ} (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (r δ R_top : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖tangentialCoord y‖ < r ∧ ψ (tangentialCoord y) + δ < verticalCoord y ∧
    verticalCoord y < R_top}

private lemma continuous_tangentialCoord (n : ℕ) :
    Continuous (@tangentialCoord n) := by
  have heq : (@tangentialCoord n) = fun x ↦
      WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ :=
    funext tangentialCoord_def
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ)
    ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩

private lemma isOpen_shiftedEpigraph {n : ℕ} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : Continuous ψ) (r δ R_top : ℝ) : IsOpen (shiftedEpigraph ψ r δ R_top) := by
  have heq : shiftedEpigraph ψ r δ R_top =
      {y | ‖tangentialCoord y‖ < r} ∩
        ({y | ψ (tangentialCoord y) + δ < verticalCoord y} ∩ {y | verticalCoord y < R_top}) := by
    ext y; rfl
  rw [heq]
  exact (isOpen_lt (continuous_norm.comp (continuous_tangentialCoord n)) continuous_const).inter
    ((isOpen_lt ((hψ.comp (continuous_tangentialCoord n)).add continuous_const)
      (continuous_verticalCoord n)).inter
      (isOpen_lt (continuous_verticalCoord n) continuous_const))

private lemma tangentialCoord_smul {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (c • y) = c • tangentialCoord y := by
  ext i; simp [tangentialCoord_apply]

private lemma tangentialCoord_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (x - y) = tangentialCoord x - tangentialCoord y := by
  ext i; simp [tangentialCoord_apply]

private lemma verticalCoord_smul {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (c • y) = c * verticalCoord y := by
  by_cases hn : 0 < n <;> simp [verticalCoord_def, hn]

private lemma verticalCoord_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (x - y) = verticalCoord x - verticalCoord y := by
  by_cases hn : 0 < n <;> simp [verticalCoord_def, hn]

private lemma abs_verticalCoord_le_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    |verticalCoord y| ≤ ‖y‖ := by
  by_cases hn : 0 < n
  · rw [verticalCoord_apply_of_pos hn]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · simp [verticalCoord_def, hn]

private lemma norm_le_norm_tangentialCoord_add_abs_verticalCoord {n : ℕ} (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hsplit : y = euclideanSplitJoin (tangentialCoord y) (verticalCoord y) :=
    (euclideanSplitJoin_tangentialCoord_verticalCoord y).symm
  conv_lhs => rw [hsplit]
  rw [norm_sq_euclideanSplitJoin hn, ← sq_abs (verticalCoord y)]
  nlinarith [norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y)]

private lemma starConvex_shiftedEpigraph {n : ℕ} (hn : 0 < n) {r₀ M δ : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h0 : ψ 0 = 0) (hlip : ∀ a b, |ψ a - ψ b| ≤ M * ‖a - b‖)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ r₀ / 16) :
    StarConvex ℝ (euclideanSplitJoin 0 ((M + 1) * r₀))
      (shiftedEpigraph ψ (r₀ / 4 - δ) δ ((M + 3 / 2) * r₀ - δ)) := by
  intro y hy a b ha hb hab
  let y₀ : EuclideanSpace ℝ (Fin n) := euclideanSplitJoin 0 ((M + 1) * r₀)
  have hy₀_tan : tangentialCoord y₀ = 0 := tangentialCoord_euclideanSplitJoin 0 _
  have hy₀_vert : verticalCoord y₀ = (M + 1) * r₀ := verticalCoord_euclideanSplitJoin hn 0 _
  have htan_eq : tangentialCoord (a • y₀ + b • y) = b • tangentialCoord y := by
    rw [tangentialCoord_add, tangentialCoord_smul, tangentialCoord_smul,
      hy₀_tan, smul_zero, zero_add]
  have hvert_eq : verticalCoord (a • y₀ + b • y) = a * ((M + 1) * r₀) + b * verticalCoord y := by
    rw [verticalCoord_add, verticalCoord_smul, verticalCoord_smul, hy₀_vert]
  have hδ_lt_r : 0 < r₀ / 4 - δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [htan_eq, norm_smul, Real.norm_of_nonneg hb]
    rcases hb.eq_or_lt with rfl | hb'
    · simpa using hδ_lt_r
    · exact (mul_lt_mul_of_pos_left hy.1 hb').trans_le
        (mul_le_of_le_one_left hδ_lt_r.le (by linarith))
  · rw [htan_eq, hvert_eq]
    rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      rw [ha1, zero_smul, h0, zero_mul, add_zero, one_mul, zero_add]
      nlinarith
    · have ha_eq : a = 1 - b := by linarith
      have hdiff_tan : ‖b • tangentialCoord y - tangentialCoord y‖ = a * ‖tangentialCoord y‖ := by
        have hsm : b • tangentialCoord y - tangentialCoord y = -(a • tangentialCoord y) := by
          rw [ha_eq]; module
        rw [hsm, norm_neg, norm_smul, Real.norm_of_nonneg ha]
      have hlip_b : ψ (b • tangentialCoord y) ≤
          ψ (tangentialCoord y) + a * (M * ‖tangentialCoord y‖) := by
        have h1 := (abs_le.mp (hlip (b • tangentialCoord y) (tangentialCoord y))).2
        rw [hdiff_tan] at h1
        linarith
      have hψ_y : ψ (tangentialCoord y) ≤ M * ‖tangentialCoord y‖ := by
        have h1 := (abs_le.mp (hlip (tangentialCoord y) 0)).2
        rw [h0, sub_zero, sub_zero] at h1
        exact h1
      have h_rem : ψ (tangentialCoord y) + δ + M * ‖tangentialCoord y‖ ≤ (M + 1) * r₀ := by
        have htan_bd : ‖tangentialCoord y‖ < r₀ / 4 := by linarith [hy.1]
        nlinarith
      have h1 : ψ (b • tangentialCoord y) + δ ≤
          b * (ψ (tangentialCoord y) + δ) +
            a * (ψ (tangentialCoord y) + δ + M * ‖tangentialCoord y‖) := by
        have h_ab : ψ (tangentialCoord y) + δ =
            b * (ψ (tangentialCoord y) + δ) + a * (ψ (tangentialCoord y) + δ) := by
          rw [← add_mul, add_comm b a, hab, one_mul]
        linarith
      have h2 : b * (ψ (tangentialCoord y) + δ) < b * verticalCoord y :=
        mul_lt_mul_of_pos_left hy.2.1 hb'
      have h3 : a * (ψ (tangentialCoord y) + δ + M * ‖tangentialCoord y‖) ≤ a * ((M + 1) * r₀) :=
        mul_le_mul_of_nonneg_left h_rem ha
      linarith
  · rw [hvert_eq]
    have hy₀_lt : (M + 1) * r₀ < (M + 3 / 2) * r₀ - δ := by linarith
    have hsum : a * ((M + 1) * r₀) + b * verticalCoord y <
        a * ((M + 3 / 2) * r₀ - δ) + b * ((M + 3 / 2) * r₀ - δ) := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]; exact hy.2.2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy₀_lt ha')
          (mul_le_mul_of_nonneg_left hy.2.2.le hb)
    have hrhs : a * ((M + 3 / 2) * r₀ - δ) + b * ((M + 3 / 2) * r₀ - δ) =
        (M + 3 / 2) * r₀ - δ := by
      rw [← add_mul, hab, one_mul]
    linarith

private lemma ball_subset_shiftedEpigraph {n : ℕ} (hn : 0 < n) {r₀ M δ : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h0 : ψ 0 = 0) (hlip : ∀ a b, |ψ a - ψ b| ≤ M * ‖a - b‖) (hδ₁ : δ ≤ r₀ / 16) :
    ball (euclideanSplitJoin 0 ((M + 1) * r₀)) (r₀ / 8) ⊆
      shiftedEpigraph ψ (r₀ / 4 - δ) δ ((M + 3 / 2) * r₀ - δ) := by
  intro y hy
  let y₀ : EuclideanSpace ℝ (Fin n) := euclideanSplitJoin 0 ((M + 1) * r₀)
  rw [mem_ball, dist_eq_norm] at hy
  have htan_eq : tangentialCoord (y - y₀) = tangentialCoord y := by
    rw [tangentialCoord_sub, tangentialCoord_euclideanSplitJoin, sub_zero]
  have htan : ‖tangentialCoord y‖ < r₀ / 8 := by
    rw [← htan_eq]
    exact (norm_tangentialCoord_le (y - y₀)).trans_lt hy
  have hvert_eq : verticalCoord (y - y₀) = verticalCoord y - (M + 1) * r₀ := by
    rw [verticalCoord_sub, verticalCoord_euclideanSplitJoin hn]
  have hvert : |verticalCoord y - (M + 1) * r₀| < r₀ / 8 := by
    rw [← hvert_eq]
    exact (abs_verticalCoord_le_norm (y - y₀)).trans_lt hy
  have hψ_bd : |ψ (tangentialCoord y)| ≤ M * (r₀ / 8) := by
    have h1 := hlip (tangentialCoord y) 0
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htan.le hM.le)
  refine ⟨by linarith, ?_, ?_⟩
  · have hlo := (abs_lt.mp hvert).1
    have hψ_hi := (abs_le.mp hψ_bd).2
    nlinarith
  · have hhi := (abs_lt.mp hvert).2
    linarith

private lemma shiftedEpigraph_subset_ball {n : ℕ} (hn : 0 < n) {r₀ M δ : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h0 : ψ 0 = 0) (hlip : ∀ a b, |ψ a - ψ b| ≤ M * ‖a - b‖) (hδ₀ : 0 ≤ δ) :
    shiftedEpigraph ψ (r₀ / 4 - δ) δ ((M + 3 / 2) * r₀ - δ) ⊆
      ball (euclideanSplitJoin 0 ((M + 1) * r₀)) ((3 * M + 4) * r₀) := by
  intro y hy
  let y₀ : EuclideanSpace ℝ (Fin n) := euclideanSplitJoin 0 ((M + 1) * r₀)
  rw [mem_ball, dist_eq_norm]
  have htan_eq : tangentialCoord (y - y₀) = tangentialCoord y := by
    rw [tangentialCoord_sub, tangentialCoord_euclideanSplitJoin, sub_zero]
  have htan : ‖tangentialCoord y‖ < r₀ / 4 := by linarith [hy.1]
  have hψ_bd : |ψ (tangentialCoord y)| ≤ M * (r₀ / 4) := by
    have h1 := hlip (tangentialCoord y) 0
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htan.le hM.le)
  have hvert_eq : verticalCoord (y - y₀) = verticalCoord y - (M + 1) * r₀ := by
    rw [verticalCoord_sub, verticalCoord_euclideanSplitJoin hn]
  have hvert_abs : |verticalCoord (y - y₀)| ≤ (5 / 4 * M + 1) * r₀ := by
    rw [hvert_eq, abs_le]
    have hlo : -(M * (r₀ / 4)) ≤ ψ (tangentialCoord y) := (abs_le.mp hψ_bd).1
    constructor
    · linarith [hy.2.1]
    · nlinarith [hy.2.2]
  calc ‖y - y₀‖
      ≤ ‖tangentialCoord (y - y₀)‖ + |verticalCoord (y - y₀)| :=
        norm_le_norm_tangentialCoord_add_abs_verticalCoord hn _
    _ = ‖tangentialCoord y‖ + |verticalCoord (y - y₀)| := by rw [htan_eq]
    _ < r₀ / 4 + (5 / 4 * M + 1) * r₀ := by linarith
    _ < (3 * M + 4) * r₀ := by nlinarith

private lemma closure_shiftedEpigraph_subset {n : ℕ} {r₀ M δ₁ δ₂ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : Continuous ψ) (hδ : δ₂ < δ₁) :
    closure (shiftedEpigraph ψ (r₀ / 4 - δ₁) δ₁ ((M + 3 / 2) * r₀ - δ₁)) ⊆
      shiftedEpigraph ψ (r₀ / 4 - δ₂) δ₂ ((M + 3 / 2) * r₀ - δ₂) := by
  let S_cl : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ‖tangentialCoord y‖ ≤ r₀ / 4 - δ₁ ∧
      ψ (tangentialCoord y) + δ₁ ≤ verticalCoord y ∧
      verticalCoord y ≤ (M + 3 / 2) * r₀ - δ₁}
  have hcl : IsClosed S_cl := by
    have heq : S_cl =
        {y | ‖tangentialCoord y‖ ≤ r₀ / 4 - δ₁} ∩
          ({y | ψ (tangentialCoord y) + δ₁ ≤ verticalCoord y} ∩
            {y | verticalCoord y ≤ (M + 3 / 2) * r₀ - δ₁}) := by
      ext y; rfl
    rw [heq]
    exact (isClosed_le (continuous_norm.comp (continuous_tangentialCoord n)) continuous_const).inter
      ((isClosed_le ((hψ.comp (continuous_tangentialCoord n)).add continuous_const)
        (continuous_verticalCoord n)).inter
        (isClosed_le (continuous_verticalCoord n) continuous_const))
  have hsub : shiftedEpigraph ψ (r₀ / 4 - δ₁) δ₁ ((M + 3 / 2) * r₀ - δ₁) ⊆ S_cl :=
    fun y hy ↦ ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
  exact (closure_minimal hsub hcl).trans fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2]⟩

private lemma shiftedEpigraph_subset_boundaryCylinder {n : ℕ} {r₀ M δ : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h0 : ψ 0 = 0) (hlip : ∀ a b, |ψ a - ψ b| ≤ M * ‖a - b‖) (hδ₀ : 0 ≤ δ) :
    shiftedEpigraph ψ (r₀ / 4 - δ) δ ((M + 3 / 2) * r₀ - δ) ⊆ boundaryCylinder n r₀ M := by
  intro y hy
  rw [mem_boundaryCylinder]
  have htan : ‖tangentialCoord y‖ < r₀ := by linarith [hy.1]
  have hψ_bd : |ψ (tangentialCoord y)| ≤ M * r₀ := by
    have h1 := hlip (tangentialCoord y) 0
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htan.le hM.le)
  have hlo : -(M * r₀) ≤ ψ (tangentialCoord y) := (abs_le.mp hψ_bd).1
  refine ⟨htan, abs_lt.mpr ⟨?_, ?_⟩⟩
  · nlinarith [hy.2.1]
  · nlinarith [hy.2.2]

private lemma iUnion_shiftedEpigraph_eq {n : ℕ} {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    (⋃ k : ℕ, shiftedEpigraph ψ (r₀ / 4 - r₀ / (32 * ((k : ℝ) + 1)))
      (r₀ / (32 * ((k : ℝ) + 1))) ((M + 3 / 2) * r₀ - r₀ / (32 * ((k : ℝ) + 1)))) =
      shiftedEpigraph ψ (r₀ / 4) 0 ((M + 3 / 2) * r₀) := by
  ext y
  simp only [mem_iUnion, shiftedEpigraph, mem_ofPred_eq, add_zero]
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    have hpos : (0 : ℝ) < r₀ / (32 * ((k : ℝ) + 1)) := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    let ε : ℝ := min (r₀ / 4 - ‖tangentialCoord y‖)
      (min (verticalCoord y - ψ (tangentialCoord y)) ((M + 3 / 2) * r₀ - verticalCoord y))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    obtain ⟨k, hk⟩ := exists_nat_gt (r₀ / (32 * ε))
    have hk_lt : r₀ / (32 * ((k : ℝ) + 1)) < ε := by
      have hden : 0 < 32 * ((k : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * ε)] at hk
      rw [div_lt_iff₀ hden]
      nlinarith
    have hk1 : r₀ / (32 * ((k : ℝ) + 1)) < r₀ / 4 - ‖tangentialCoord y‖ :=
      hk_lt.trans_le (min_le_left _ _)
    have hk2 : r₀ / (32 * ((k : ℝ) + 1)) < verticalCoord y - ψ (tangentialCoord y) :=
      hk_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hk3 : r₀ / (32 * ((k : ℝ) + 1)) < (M + 3 / 2) * r₀ - verticalCoord y :=
      hk_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨k, by linarith, by linarith, by linarith⟩

private lemma memLp_real_of_hasWeakFDerivOn_boundary {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hD : HasLipschitzBoundary r₀ M (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrableOn u (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hw : TauCeti.HasWeakFDerivOn volume D u (fun x ↦ innerSL ℝ (g x)))
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hg : MemLp g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier (D : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ r : ℝ, 0 < r ∧
      MemLp u q (volume.restrict ((D : Set (EuclideanSpace ℝ (Fin n))) ∩ ball z r)) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rcases hasLipschitzBoundary_iff.1 hD with ⟨hn, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts z hz
  have hψ_cont : Continuous C.profile := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / M, by positivity, fun b hb ↦ ?_⟩
    rw [dist_eq_norm] at hb
    rw [Real.dist_eq]
    calc |C.profile b - C.profile a| ≤ M * ‖b - a‖ := hlip b a
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hb hM
      _ = ε := by field_simp [hM.ne']
  let Φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    C.rotation.symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) C.center)
  have hΦ_eq : ∀ y, Φ y = C.fromCoord y := fun y ↦ by
    simp only [Φ, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      BoundaryGraphChart.fromCoord_apply, vadd_eq_add]
  let Q₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    shiftedEpigraph C.profile (r₀ / 4) 0 ((M + 3 / 2) * r₀)
  let Q : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun δ ↦
    shiftedEpigraph C.profile (r₀ / 4 - δ) δ ((M + 3 / 2) * r₀ - δ)
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := Φ '' Q₀
  let y₀ : EuclideanSpace ℝ (Fin n) := euclideanSplitJoin 0 ((M + 1) * r₀)
  let x₀ : EuclideanSpace ℝ (Fin n) := Φ y₀
  let ρ₀ : ℝ := r₀ / 8
  let R_out : ℝ := (3 * M + 4) * r₀
  let S : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ ρ₀
  have hρ₀ : 0 < ρ₀ := by positivity
  have hρ₀R : ρ₀ ≤ R_out := by dsimp only [ρ₀, R_out]; nlinarith
  have hS_pos : volume S ≠ 0 := (measure_ball_pos volume x₀ hρ₀).ne'
  have hQ_sub_D : ∀ {δ : ℝ}, 0 ≤ δ → Φ '' Q δ ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) := by
    intro δ hδ x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hcyl : y ∈ boundaryCylinder n r₀ M :=
      shiftedEpigraph_subset_boundaryCylinder hr₀ hM h0 hlip hδ hy
    have hprof : C.profile (tangentialCoord y) < verticalCoord y := by linarith [hy.2.1]
    have hset := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1 y
    obtain ⟨w, hwD, hweq⟩ := (hset.2 ⟨hcyl, hprof⟩).1
    have hfrom : Φ y = w := by rw [hΦ_eq, ← hweq, BoundaryGraphChart.fromCoord_toCoord]
    rwa [hfrom]
  have hU₀_sub_D : U₀ ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) := by
    have hQ₀_eq : Q₀ = Q 0 := by simp [Q₀, Q]
    dsimp only [U₀]; rw [hQ₀_eq]; exact hQ_sub_D le_rfl
  have hU₀_bdd : Bornology.IsBounded U₀ := by
    have hQ₀_ball : Q₀ ⊆ ball y₀ R_out := by
      simpa [Q₀] using shiftedEpigraph_subset_ball hn hr₀ hM h0 hlip (δ := 0) le_rfl
    have hU₀_ball : U₀ ⊆ ball x₀ R_out := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball, Φ.dist_map]
      exact hQ₀_ball hy
    exact isBounded_ball.subset hU₀_ball
  let δ : ℕ → ℝ := fun k ↦ r₀ / (32 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ r₀ / 16 := fun k ↦ by
    dsimp only [δ]
    exact div_le_div_of_nonneg_left hr₀.le (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hUk_est : ∀ k : ℕ,
      eLpNorm (fun x ↦ u x - ⨍ y in S, u y) q (volume.restrict (Φ '' Q (δ k))) ≤
        ENNReal.ofReal ((1 + volume.real (ball x₀ R_out) ^ (1 / q.toReal) *
            (volume.real S)⁻¹ * volume.real S ^ (1 - 1 / q.toReal)) *
            starConvexPoincareConst n ρ₀ R_out) *
          eLpNorm g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro k
    let Uk : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Φ '' Q (δ k), Φ.toHomeomorph.isOpenMap _ (isOpen_shiftedEpigraph hψ_cont _ _ _)⟩
    let Vk : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Φ '' Q (δ k / 2), Φ.toHomeomorph.isOpenMap _ (isOpen_shiftedEpigraph hψ_cont _ _ _)⟩
    have hUk_cl : closure (Uk : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Vk : Set (EuclideanSpace ℝ (Fin n))) := by
      have hsub := image_mono (f := Φ)
        (closure_shiftedEpigraph_subset (r₀ := r₀) (M := M) hψ_cont (half_lt_self (hδ_pos k)))
      have himg : closure (Uk : Set (EuclideanSpace ℝ (Fin n))) = ⇑Φ '' closure (Q (δ k)) :=
        (Φ.toHomeomorph.image_closure (Q (δ k))).symm
      exact himg.subset.trans hsub
    have hVk_cl_D : closure (Vk : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (D : Set (EuclideanSpace ℝ (Fin n))) := by
      have hsub := image_mono (f := Φ)
        (closure_shiftedEpigraph_subset (r₀ := r₀) (M := M) hψ_cont
          (half_lt_self (half_pos (hδ_pos k))))
      have himg : closure (Vk : Set (EuclideanSpace ℝ (Fin n))) = ⇑Φ '' closure (Q (δ k / 2)) :=
        (Φ.toHomeomorph.image_closure (Q (δ k / 2))).symm
      exact (himg.subset.trans hsub).trans (hQ_sub_D (by positivity))
    have hVk_le : Vk ≤ D := subset_closure.trans hVk_cl_D
    have hVk_ball : (Vk : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball x₀ R_out := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball, Φ.dist_map]
      exact shiftedEpigraph_subset_ball hn hr₀ hM h0 hlip (by positivity) hy
    have hVk_comp : IsCompact (closure (Vk : Set (EuclideanSpace ℝ (Fin n)))) :=
      (isBounded_ball.subset hVk_ball).isCompact_closure
    have hUk_comp : IsCompact (closure (Uk : Set (EuclideanSpace ℝ (Fin n)))) :=
      hVk_comp.of_isClosed_subset isClosed_closure (hUk_cl.trans subset_closure)
    have hUk_star : StarConvex ℝ x₀ (Uk : Set (EuclideanSpace ℝ (Fin n))) := by
      have hQ_star := starConvex_shiftedEpigraph hn hr₀ hM h0 hlip (hδ_pos k).le (hδ_le k)
      rintro _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • y₀ + b • y, hQ_star hy ha hb hab, ?_⟩
      change Φ (a • y₀ + b • y) = a • Φ y₀ + b • Φ y
      calc Φ (a • y₀ + b • y)
          = C.center + (a • C.rotation.symm y₀ + b • C.rotation.symm y) := by
              simp [hΦ_eq, BoundaryGraphChart.fromCoord_apply]
        _ = (a + b) • C.center + (a • C.rotation.symm y₀ + b • C.rotation.symm y) := by
              rw [hab, one_smul]
        _ = a • Φ y₀ + b • Φ y := by
              simp only [hΦ_eq, BoundaryGraphChart.fromCoord_apply, smul_add, add_smul]
              abel
    have hB₀ : ball x₀ ρ₀ ⊆ (Uk : Set (EuclideanSpace ℝ (Fin n))) := by
      intro x hx
      refine ⟨Φ.symm x, ball_subset_shiftedEpigraph hn hr₀ hM h0 hlip (hδ_le k) ?_,
        Φ.apply_symm_apply x⟩
      rw [mem_ball] at hx ⊢
      calc dist (Φ.symm x) y₀ = dist (Φ (Φ.symm x)) (Φ y₀) := (Φ.dist_map _ _).symm
        _ = dist x x₀ := by rw [Φ.apply_symm_apply]
        _ < ρ₀ := hx
    have hUk_ball : (Uk : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball x₀ R_out := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ball, Φ.dist_map]
      exact shiftedEpigraph_subset_ball hn hr₀ hM h0 hlip (hδ_pos k).le hy
    have huVk1 : MemLp u 1 (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))) :=
      memLp_one_iff_integrable.2 ((hu.integrableOn_compact_subset hVk_cl_D hVk_comp).mono_set
        subset_closure)
    have hgVkq : MemLp g q (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))) :=
      hg.mono_measure (Measure.restrict_mono hVk_le le_rfl)
    have hgVk1 : MemLp g 1 (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))) := by
      have : IsFiniteMeasure (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))) :=
        ⟨by simpa using (measure_mono subset_closure).trans_lt hVk_comp.measure_lt_top⟩
      exact hgVkq.mono_exponent hq
    have hwfVk : TauCeti.HasWeakFDerivOn volume Vk (huVk1.toLp u)
        (fun x ↦ innerSL ℝ (hgVk1.toLp g x)) :=
      ((hw.mono hVk_le).congr_ae huVk1.coeFn_toLp.symm).congr_ae_deriv
        (hgVk1.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    let U_Vk : TauCeti.W1p volume Vk 1 := TauCeti.W1p.mk (huVk1.toLp u) (hgVk1.toLp g) hwfVk
    have hU_val : TauCeti.W1p.value U_Vk =ᵐ[volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))]
        u := by
      rw [TauCeti.W1p.value_mk]; exact huVk1.coeFn_toLp
    have hU_grad :
        TauCeti.W1p.gradient U_Vk =ᵐ[volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))] g := by
      rw [TauCeti.W1p.gradient_mk]; exact hgVk1.coeFn_toLp
    have hpw := eLpNorm_sub_avg_le_of_w11_starConvex_sub hUk_star hρ₀ hρ₀R hB₀ hUk_ball
      hUk_comp hUk_cl hB₀ hS_pos U_Vk hq hq' (hgVkq.ae_eq hU_grad.symm)
    have hU_val_Uk :
        TauCeti.W1p.value U_Vk =ᵐ[volume.restrict (Uk : Set (EuclideanSpace ℝ (Fin n)))] u :=
      hU_val.filter_mono (ae_mono (Measure.restrict_mono (subset_closure.trans hUk_cl) le_rfl))
    have hU_val_S : TauCeti.W1p.value U_Vk =ᵐ[volume.restrict S] u :=
      hU_val_Uk.filter_mono (ae_mono (Measure.restrict_mono hB₀ le_rfl))
    have havg_eq : (⨍ y in S, TauCeti.W1p.value U_Vk y) = ⨍ y in S, u y :=
      average_congr hU_val_S
    have hcongr : eLpNorm (fun x ↦ u x - ⨍ y in S, u y) q
        (volume.restrict (Uk : Set (EuclideanSpace ℝ (Fin n)))) =
        eLpNorm (fun x ↦ TauCeti.W1p.value U_Vk x - ⨍ y in S, TauCeti.W1p.value U_Vk y) q
          (volume.restrict (Uk : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [havg_eq]
      exact eLpNorm_congr_ae (hU_val_Uk.symm.mono fun x hx ↦ by simp only [hx])
    have hgrad_le_D : eLpNorm (TauCeti.W1p.gradient U_Vk) q
        (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))) ≤
        eLpNorm g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := by
      calc eLpNorm (TauCeti.W1p.gradient U_Vk) q
              (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n))))
          = eLpNorm g q (volume.restrict (Vk : Set (EuclideanSpace ℝ (Fin n)))) :=
            eLpNorm_congr_ae hU_grad
        _ ≤ eLpNorm g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono hVk_le le_rfl)
    calc eLpNorm (fun x ↦ u x - ⨍ y in S, u y) q
            (volume.restrict (Uk : Set (EuclideanSpace ℝ (Fin n))))
        = eLpNorm (fun x ↦ TauCeti.W1p.value U_Vk x - ⨍ y in S, TauCeti.W1p.value U_Vk y) q
            (volume.restrict (Uk : Set (EuclideanSpace ℝ (Fin n)))) := hcongr
      _ ≤ _ := hpw.trans (by gcongr)
  have hu_meas_U₀ : AEStronglyMeasurable u (volume.restrict U₀) :=
    hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hU₀_sub_D le_rfl)
  have hUk_mono : Monotone (fun k : ℕ ↦ Φ '' Q (δ k)) := by
    rintro k m hkm _ ⟨y, hy, rfl⟩
    have hδ_km : δ m ≤ δ k := by
      dsimp only [δ]; exact div_le_div_of_nonneg_left hr₀.le (by positivity) (by gcongr)
    exact ⟨y, ⟨lt_of_lt_of_le hy.1 (by linarith), lt_of_le_of_lt (by linarith) hy.2.1,
      lt_of_lt_of_le hy.2.2 (by linarith)⟩, rfl⟩
  have hUk_iUnion : (⋃ k : ℕ, Φ '' Q (δ k)) = U₀ := by
    rw [← image_iUnion]
    exact congrArg (Φ '' ·) (iUnion_shiftedEpigraph_eq hr₀ C.profile)
  have hlim := TauCeti.eLpNorm_sub_const_restrict_le_liminf (p := q) hu_meas_U₀
    (V := fun k ↦ Φ '' Q (δ k))
    (fun k ↦ (Φ.toHomeomorph.isOpenMap _ (isOpen_shiftedEpigraph hψ_cont _ _ _)).measurableSet)
    hUk_mono hUk_iUnion (tendsto_const_nhds (x := ⨍ y in S, u y))
  have hU₀_lt : eLpNorm (fun x ↦ u x - ⨍ y in S, u y) q (volume.restrict U₀) < ⊤ :=
    lt_of_le_of_lt (hlim.trans (Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall hUk_est)))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
  have : IsFiniteMeasure (volume.restrict U₀) :=
    ⟨by simpa using hU₀_bdd.measure_lt_top⟩
  have hu_mem_U₀ : MemLp u q (volume.restrict U₀) := by
    have hsub : MemLp (fun x ↦ u x - ⨍ y in S, u y) q (volume.restrict U₀) := by
      rw [memLp_iff]; exact hU₀_lt
    have heq : u = (fun x ↦ u x - ⨍ y in S, u y) + fun _ ↦ ⨍ y in S, u y := by
      ext x; simp
    rw [heq]; exact hsub.add (memLp_const _)
  refine ⟨r₀ / (8 * (M + 1)), by positivity,
    hu_mem_U₀.mono_measure (Measure.restrict_mono ?_ le_rfl)⟩
  intro x ⟨hxD, hxb⟩
  refine ⟨C.toCoord x, ?_, ?_⟩
  · have hnorm_cx : ‖C.toCoord x‖ < r₀ / (8 * (M + 1)) := by
      rw [← hcent] at hxb
      rw [mem_ball, dist_eq_norm] at hxb
      rw [BoundaryGraphChart.toCoord_apply, LinearIsometryEquiv.norm_map]
      exact hxb
    have htan : ‖tangentialCoord (C.toCoord x)‖ < r₀ / (8 * (M + 1)) :=
      (norm_tangentialCoord_le _).trans_lt hnorm_cx
    have hvert : |verticalCoord (C.toCoord x)| < r₀ / (8 * (M + 1)) :=
      (abs_verticalCoord_le_norm _).trans_lt hnorm_cx
    have hρ_le : r₀ / (8 * (M + 1)) ≤ r₀ / 8 :=
      div_le_div_of_nonneg_left hr₀.le (by positivity) (by linarith)
    have hcyl : C.toCoord x ∈ boundaryCylinder n r₀ M := by
      rw [mem_boundaryCylinder]
      exact ⟨htan.trans_le (by linarith), hvert.trans_le (by nlinarith)⟩
    have hprof : C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) := by
      have hset := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1 (C.toCoord x)
      exact (hset.1 ⟨⟨x, hxD, rfl⟩, hcyl⟩).2
    refine ⟨htan.trans_le (by linarith), by linarith, ?_⟩
    have hvert_hi := (abs_lt.mp hvert).2
    nlinarith
  · rw [hΦ_eq, BoundaryGraphChart.fromCoord_toCoord]

private lemma memLp_restrict_of_finite_cover {n : ℕ} {ι : Type*} {s : Finset ι}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (hcov : S ⊆ ⋃ i ∈ s, U i)
    (hmem : ∀ i ∈ s, MemLp f q (volume.restrict (U i))) :
    MemLp f q (volume.restrict S) := by
  classical
  have hU : ∀ (t : Finset ι), (∀ i ∈ t, MemLp f q (volume.restrict (U i))) →
      MemLp f q (volume.restrict (⋃ i ∈ t, U i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
      rw [memLp_iff, eLpNorm_measure_zero]
      exact ENNReal.zero_lt_top
    | insert a t _ ih =>
      intro ht
      rw [Finset.set_biUnion_insert]
      exact ((ht a (Finset.mem_insert_self a t)).add_measure
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).mono_measure
        (Measure.restrict_union_le _ _)
  exact (hU s hmem).mono_measure (Measure.restrict_mono hcov le_rfl)

private lemma memLp_innerSL_of_hasWeakFDerivOn_of_hasLipschitzBoundary {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {r₀ M : ℝ} (hD : HasLipschitzBoundary r₀ M (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrableOn u (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hw : TauCeti.HasWeakFDerivOn volume D u (fun x ↦ innerSL ℝ (g x)))
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hg : MemLp g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp u q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hloc : ∀ x : closure (D : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧
        MemLp u q (volume.restrict ((D : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x.1 r)) :=
    fun x ↦ by
      by_cases hxD : x.1 ∈ (D : Set (EuclideanSpace ℝ (Fin n)))
      · obtain ⟨r, hr, hmem⟩ := memLp_real_of_hasWeakFDerivOn_interior hu hw hq hq' hg hxD
        exact ⟨r, hr, hmem.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)⟩
      · exact memLp_real_of_hasWeakFDerivOn_boundary hD hu hw hq hq' hg
          ⟨x.2, by rwa [D.isOpen.interior_eq]⟩
  choose rad hrad hmem using hloc
  obtain ⟨s, hs_cov⟩ := hD_bdd.isCompact_closure.elim_finite_subcover
    (fun x : closure (D : Set (EuclideanSpace ℝ (Fin n))) ↦ ball x.1 (rad x))
    (fun _ ↦ isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrad ⟨y, hy⟩)⟩)
  have hD_sub : (D : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ x ∈ s, (D : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x.1 (rad x) := by
    intro y hy
    obtain ⟨x, hx_s, hy_b⟩ := mem_iUnion₂.mp (hs_cov (subset_closure hy))
    exact mem_iUnion₂.mpr ⟨x, hx_s, hy, hy_b⟩
  exact memLp_restrict_of_finite_cover hD_sub fun x _ ↦ hmem x

/-- **$L^q$ Upgrade from Weak Gradient on Bounded Lipschitz Domains**: every locally integrable
real scalar function $u$ on a bounded open set $D \subset \mathbb{R}^n$ ($n > 0$) with uniformly
Lipschitz boundary whose weak Fréchet derivative $L$ belongs to $L^q(D)$ ($1 \le q < \infty$)
belongs to $L^q(D)$. -/
theorem memLp_of_hasWeakFDerivOn_of_hasLipschitzBoundary {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n)))) {r₀ M : ℝ}
    (hD : HasLipschitzBoundary r₀ M (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hu : LocallyIntegrableOn u (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hw : TauCeti.HasWeakFDerivOn volume D u L)
    (hL : MemLp L q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp u q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ dualInv (L x)
  have hw' : TauCeti.HasWeakFDerivOn volume D u (fun x ↦ innerSL ℝ (g x)) := by
    convert hw using 2 with x
    ext v; simp [g, dualInv]
  have hg : MemLp g q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    dualInv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hL
  exact memLp_innerSL_of_hasWeakFDerivOn_of_hasLipschitzBoundary hD_bdd hD hu hw' hq hq' hg

/-- **$L^q$ Upgrade on `IsBoundedLipschitzDomain`**: every locally integrable real scalar function
$u$ on a bounded Lipschitz domain $D \subset \mathbb{R}^n$ whose weak Fréchet derivative $L$
belongs to $L^q(D)$ ($1 \le q < \infty$) belongs to $L^q(D)$. -/
theorem memLp_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hu : LocallyIntegrableOn u (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hw : TauCeti.HasWeakFDerivOn volume D u L)
    (hL : MemLp L q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp u q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  rcases isBoundedLipschitzDomain_iff.1 hD with ⟨hD_bdd, r₀, M, hD_lip⟩
  exact memLp_of_hasWeakFDerivOn_of_hasLipschitzBoundary hD_bdd hD_lip hq hq' hu hw hL

/-- **$L^q$ Upgrade for Complex Scalar Fields on Bounded Lipschitz Domains**: if the real and
imaginary parts of a complex scalar field $u : \mathbb{R}^n \to \mathbb{C}$ are locally
integrable on a bounded Lipschitz domain $D \subset \mathbb{R}^n$ and admit weak Fréchet
derivatives in $L^q(D)$ ($1 \le q < \infty$), then $u \in L^q(D; \mathbb{C})$. -/
theorem memLp_complex_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n) → ℂ}
    {LRe LIm : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (huRe : LocallyIntegrableOn (fun x ↦ (u x).re)
      (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (huIm : LocallyIntegrableOn (fun x ↦ (u x).im)
      (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hwRe : TauCeti.HasWeakFDerivOn volume D (fun x ↦ (u x).re) LRe)
    (hwIm : TauCeti.HasWeakFDerivOn volume D (fun x ↦ (u x).im) LIm)
    (hLRe : MemLp LRe q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (hLIm : MemLp LIm q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp u q (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hRe := memLp_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain hD hq hq' huRe hwRe hLRe
  have hIm := memLp_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain hD hq hq' huIm hwIm hLIm
  have heq : u = fun x ↦ ((u x).re : ℂ) + Complex.I * ((u x).im : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.ofRealCLM.comp_memLp' hRe).add
    ((Complex.ofRealCLM.comp_memLp' hIm).const_mul Complex.I)

/-- Non-vacuity witness on the unit ball $B(0, 1) \subset \mathbb{R}^3$. -/
example :
    let D : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) 2
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro D
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  have hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin 3))) :=
    isBoundedLipschitzDomain_ball3 0 one_pos
  have hu_cont : Continuous u := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hu : LocallyIntegrableOn u (D : Set (EuclideanSpace ℝ (Fin 3))) volume :=
    hu_cont.locallyIntegrable.locallyIntegrableOn _
  have hcd : ContDiffOn ℝ 1 u (D : Set (EuclideanSpace ℝ (Fin 3))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := D) hcd
  have hgrad_eq : ∀ x, innerSL ℝ (gradient u x) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
    fun x ↦ by
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) (gradient u x) = _
      rw [toDual_gradient]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv
  have hL : MemLp (fun x ↦ innerSL ℝ (gradient u x)) 2
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3)))) := by
    have : IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨by simpa [D] using measure_ball_lt_top⟩
    have hL_eq : (fun x ↦ innerSL ℝ (gradient u x)) =
        fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := funext hgrad_eq
    rw [hL_eq]
    exact memLp_const _
  change MemLp u 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))))
  exact memLp_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain hD one_le_two
    ENNReal.ofNat_ne_top hu hw hL

end WeakGradientLpUpgrade

end PaperLib.Analysis

end
