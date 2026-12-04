/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.StarShapedApprox
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Supercritical Morrey Continuous Extension on Chunky Star-Shaped Domains

For any $\theta$-chunky star-shaped open domain `U ⊆ V`, exponent `1 ≤ p ≤ ∞`, and orders
`s ≤ n_ord` with `(finrank ℝ V : ℝ≥0∞) < s * p`, every `u ∈ W^{n_ord, p}(U)` admits a unique
continuous representative on `closure U` via
`morreyClosureScalar : Wkp volume U p n_ord →L[ℝ] C(closure (U : Set V), ℝ)`, obeying the
uniform `h_U`-scaled `C^0(closure U)` Morrey estimate.

## Main declarations

* `ExteriorCalculus.wkpDropOrderL`, `value_wkpDropOrderL`, `wkpSeminorm_wkpDropOrderL_of_le`:
  order-lowering projection `Wkp volume U p n_ord →L[ℝ] Wkp volume U p s`.
* `ExteriorCalculus.morreyClosureScalar`, `morreyClosureScalar_ae`,
  `morreyClosureScalar_ae_restrict`, `eq_morreyClosureScalar_of_ae_eq`,
  `eq_morreyClosureScalar_of_ae_restrict`, `morreyClosureScalar_eq_of_continuousOn`,
  `morreyClosureScalar_ofPolyScalar`: supercritical Morrey extension and compatibility.
* `ExteriorCalculus.exists_abs_morreyClosureScalar_le`, `exists_norm_morreyClosureScalar_le`:
  uniform `h_U`-scaled `C^0(closure U)` Morrey inequality across all `1 ≤ p ≤ ∞` and `d ≥ 0`.
* `ExteriorCalculus.isChunkyStarShaped_unitBall_euclideanFin2`,
  `exists_nontrivial_morreyClosureScalar_euclideanFin2`: 2D unit-disk non-vacuity witness.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

namespace ExteriorCalculus

/-! ### Section 1: Order-Lowering Projection on `Wkp` -/

section DropOrder

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Continuous linear projection `Wkp volume U p n_ord →L[ℝ] Wkp volume U p s` forgetting weak
derivatives strictly above order `s` (`s ≤ n_ord`). -/
def wkpDropOrderL (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) :
    ∀ (n_ord : ℕ), s ≤ n_ord → Wkp volume U p n_ord →L[ℝ] Wkp volume U p s
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ ContinuousLinearMap.id ℝ _
  | k + 1, h =>
    if hsk : s = k + 1 then hsk ▸ ContinuousLinearMap.id ℝ _
    else (wkpDropOrderL U p s k (by omega)).comp (Wkp.lowerOrderL k)

@[simp]
theorem wkpDropOrderL_self (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) :
    wkpDropOrderL U p s s le_rfl = ContinuousLinearMap.id ℝ _ := by
  cases s <;> simp [wkpDropOrderL]

@[simp]
theorem value_wkpDropOrderL (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hsn : s ≤ n_ord) (u : Wkp volume U p n_ord) :
    Wkp.value s (wkpDropOrderL U p s n_ord hsn u) = Wkp.value n_ord u := by
  induction n_ord with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hsn; rfl
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk; simp [wkpDropOrderL]
    · simp only [wkpDropOrderL, hsk, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [Wkp.lowerOrderL_apply, ih (by omega) (Wkp.lowerOrder k u), Wkp.value_succ]

theorem wkpSeminorm_wkpDropOrderL_of_le (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {t s n_ord : ℕ} (hts : t ≤ s) (hsn : s ≤ n_ord) (u : Wkp volume U p n_ord) :
    wkpSeminorm t (wkpDropOrderL U p s n_ord hsn u) = wkpSeminorm t u := by
  induction n_ord with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hsn; rfl
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk; simp [wkpDropOrderL]
    · simp only [wkpDropOrderL, hsk, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [Wkp.lowerOrderL_apply, ih (by omega) (Wkp.lowerOrder k u)]
      cases t with
      | zero => rw [wkpSeminorm_zero_order, wkpSeminorm_zero_order, Wkp.value_succ]
      | succ m =>
        rw [wkpSeminorm_succ, wkpSeminorm_succ, wkpDerivL_succ_of_ne U p (by omega : m ≠ k),
          ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]

end DropOrder

/-! ### Section 2: Shared Cone-Potential Helpers and First-Order Hölder Morrey -/

section ConeMorreyOrderOne

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

private theorem measureReal_chunky_le {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    (hd_pos : 0 < finrank ℝ V) :
    volume.real (U : Set V) ≤
      (diam (U : Set V)) ^ finrank ℝ V * volume.real (closedBall (0 : V) 1) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  have hh_pos : 0 < diam (U : Set V) := hU.diam_pos hd_pos
  have hθ_pos := hU.theta_pos
  obtain ⟨x₀, hBU, -⟩ := hU.exists_ball_starConvex hd_pos
  have hx₀U : x₀ ∈ (U : Set V) := hBU (mem_ball_self (by positivity))
  have hUh : (U : Set V) ⊆ closedBall x₀ (diam (U : Set V)) := fun z hz ↦
    mem_closedBall.mpr (dist_le_diam_of_mem hU.isBounded hz hx₀U)
  refine (ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hUh)).trans_eq ?_
  simp only [Measure.real, Measure.addHaar_closedBall' volume x₀ hh_pos.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le _)]

/-- Cone-to-ball Riesz potential oscillation bound (before Hölder/Young): if `f : V → F` is `C¹`
on an open set `U` and every point of `ball c ρ ⊆ U ∩ closedBall x D` is visible from `x` in `U`,
then `‖f x - ⨍_{ball c ρ} f‖ₑ` is controlled by the Riesz potential of `‖fderiv ℝ f‖ₑ` over
`U ∩ closedBall x D`. -/
private theorem enorm_sub_ball_average_le_riesz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hd_pos : 0 < finrank ℝ V) {U : Set V} (hUo : IsOpen U)
    {f : V → F} (hf : ContDiffOn ℝ 1 f U) {x c : V} {ρ D : ℝ} (hρ : 0 < ρ) (hBU : ball c ρ ⊆ U)
    (hBD : ball c ρ ⊆ closedBall x D) (hseg : ∀ z ∈ ball c ρ, segment ℝ x z ⊆ U) :
    ‖f x - ⨍ z in ball c ρ, f z ∂volume‖ₑ ≤
      ENNReal.ofReal ((D / ρ) ^ finrank ℝ V / (finrank ℝ V * volume.real (ball (0 : V) 1))) *
        ∫⁻ w in U ∩ closedBall x D,
          ‖fderiv ℝ f w‖ₑ * ‖x - w‖ₑ ^ (1 - (finrank ℝ V : ℝ)) ∂volume := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  set d := finrank ℝ V
  set vol1 := volume.real (ball (0 : V) 1)
  have hvol1_pos : 0 < vol1 := Metric.measureReal_ball_pos volume 0 one_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  set S_cone : Set V := U ∩ closedBall x D
  have hSm : MeasurableSet S_cone := hUo.measurableSet.inter measurableSet_closedBall
  set G : V → ℝ≥0∞ := S_cone.indicator fun w ↦ ‖fderiv ℝ f w‖ₑ with hG_def
  have hcont := hf.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hGm : Measurable G := by
    rw [hG_def, ← piecewise_eq_indicator]
    exact (hcont.mono inter_subset_left).eNorm.measurable_piecewise continuousOn_const hSm
  have hinc : ∀ z ∈ ball c ρ,
      ‖f x - f z‖ₑ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, G (x + t • (z - x))) * ‖x - z‖ₑ := by
    intro z hz
    have hmemU : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ U := fun t ht ↦
      hseg z hz (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)
    have hmemD : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ closedBall x D := fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      have hzx : ‖z - x‖ ≤ D := by simpa only [dist_eq_norm] using mem_closedBall.mp (hBD hz)
      nlinarith [ht.2, norm_nonneg (z - x)]
    have h := enorm_sub_le_lintegral_enorm_fderiv_apply (u := f) x (z - x) fun t ht ↦
      (hf.differentiableOn one_ne_zero _ (hmemU t ht)).differentiableAt
        (hUo.mem_nhds (hmemU t ht))
    rw [add_sub_cancel, eNorm_sub_rev] at h
    rw [← lintegral_mul_const' _ _ eNorm_ne_top, setLIntegral_congr Ioc_ae_eq_Icc]
    refine h.trans (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_)
    have hS : x + t • (z - x) ∈ S_cone := ⟨hmemU t ht, hmemD t ht⟩
    rw [hG_def, indicator_of_mem hS, eNorm_sub_rev x z]
    exact ContinuousLinearMap.le_opENorm (fderiv ℝ f (x + t • (z - x))) (z - x)
  have hB0 : volume (ball c ρ) ≠ 0 := (measure_ball_pos volume c hρ).ne'
  have hBtop : volume (ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
  have hBm : AEStronglyMeasurable f (volume.restrict (ball c ρ)) :=
    (hf.continuousOn.aestronglyMeasurable hUo.measurableSet).mono_measure
      (Measure.restrict_mono hBU le_rfl)
  have hvolB : volume (ball c ρ) = ENNReal.ofReal (ρ ^ d * vol1) := by
    rw [Measure.addHaar_ball_of_pos volume c hρ, ← ofReal_measureReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hρ.le _)]
  calc ‖f x - ⨍ z in ball c ρ, f z ∂volume‖ₑ
      ≤ (volume (ball c ρ))⁻¹ * ∫⁻ z in ball c ρ, ‖f x - f z‖ₑ ∂volume := by
        rw [eNorm_sub_rev, ← ENNReal.div_eq_inv_mul, ← setLAverage_eq]
        exact (enorm_setAverage_sub_le_setLAverage hBm hB0 hBtop (f x)).trans_eq
          (congrArg (laverage _) (funext fun z ↦ eNorm_sub_rev _ _))
    _ ≤ (volume (ball c ρ))⁻¹ *
          ∫⁻ z in closedBall x D,
            (∫⁻ t in Ioc (0 : ℝ) 1, G (x + t • (z - x))) * ‖x - z‖ₑ ∂volume :=
        mul_le_mul_right ((setLIntegral_mono' measurableSet_ball hinc).trans
          (lintegral_mono_set hBD)) _
    _ ≤ (volume (ball c ρ))⁻¹ * (ENNReal.ofReal (D ^ d / d) *
          ∫⁻ w, G w * ‖x - w‖ₑ ^ (1 - (d : ℝ)) ∂volume) :=
        mul_le_mul_right (setLIntegral_closedBall_lintegral_segment_le hGm x D) _
    _ = ENNReal.ofReal ((D / ρ) ^ d / (d * vol1)) *
          ∫⁻ w in S_cone, ‖fderiv ℝ f w‖ₑ * ‖x - w‖ₑ ^ (1 - (d : ℝ)) ∂volume := by
        rw [hvolB, ← mul_assoc, ← ENNReal.div_eq_inv_mul,
          ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hρ _) hvol1_pos),
          ← lintegral_indicator hSm]
        simp only [G, indicator_mul_left]
        congr 2; rw [div_pow]; field_simp [hρ.ne', hvol1_pos.ne', hd_real.ne']

/-- Hölder consequence of `enorm_sub_ball_average_le_riesz` when `finrank ℝ V < q`. -/
private theorem enorm_sub_ball_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hd_pos : 0 < finrank ℝ V) {q : ℝ≥0} (hq : (finrank ℝ V : ℝ≥0) < q)
    {U : Set V} (hUo : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ 1 f U)
    {x c : V} {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) (hBU : ball c ρ ⊆ U)
    (hBD : ball c ρ ⊆ closedBall x D) (hseg : ∀ z ∈ ball c ρ, segment ℝ x z ⊆ U) :
    ‖f x - ⨍ z in ball c ρ, f z ∂volume‖ₑ ≤
      ENNReal.ofReal (((D / ρ) ^ finrank ℝ V / (finrank ℝ V * volume.real (ball (0 : V) 1))) *
        (finrank ℝ V * volume.real (ball (0 : V) 1) * (q - 1) / (q - finrank ℝ V)) ^
          (1 - 1 / (q : ℝ)) * D ^ (1 - finrank ℝ V / (q : ℝ))) *
        eLpNorm (fderiv ℝ f) q (volume.restrict U) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  set d := finrank ℝ V
  set vol1 := volume.real (ball (0 : V) 1)
  have hvol1_pos : 0 < vol1 := Metric.measureReal_ball_pos volume 0 one_pos
  have hq_real : (d : ℝ) < q := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := (by exact_mod_cast hd_pos : (1 : ℝ) ≤ d).trans hq_real.le
  set S_cone : Set V := U ∩ closedBall x D
  have hSm : MeasurableSet S_cone := hUo.measurableSet.inter measurableSet_closedBall
  have hcont := (hf.continuousOn_fderiv_of_isOpen hUo le_rfl).mono (inter_subset_left : S_cone ⊆ U)
  have h2 := setLIntegral_mul_enorm_sub_rpow_one_sub_finrank_le (μ := volume)
    (inter_subset_right : S_cone ⊆ closedBall x D) (hcont.eNorm.aemeasurable hSm) hq
  rw [← eLpNorm_nnreal_eq_lintegral (zero_le.trans_lt hq).ne' (hcont.aestronglyMeasurable hSm)]
    at h2
  have h3 := h2.trans (mul_le_mul_right (eLpNorm_mono_measure _
    (Measure.restrict_mono (inter_subset_left : S_cone ⊆ U) le_rfl)) _)
  refine (enorm_sub_ball_average_le_riesz hd_pos hUo hf hρ hBU hBD hseg).trans ?_
  refine (mul_le_mul_right h3 _).trans_eq ?_
  have hK_nn : 0 ≤ (d * vol1 * (q - 1) / (q - d)) ^ (1 - 1 / (q : ℝ)) *
      D ^ (1 - (d : ℝ) / (q : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) _) (Real.rpow_nonneg hD.le _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

/-- Classical `MemLp` and `lpNorm = wkpSeminorm` identifications for smooth `W^{1, q}` functions. -/
private theorem memLp_and_lpNorm_of_contDiffOn_w1p {U : Opens V} {q : ℝ≥0}
    [Fact (1 ≤ (q : ℝ≥0∞))] {v : Wkp volume U (q : ℝ≥0∞) 1} {f : V → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (U : Set V))
    (hvae : (Wkp.value 1 v : V → ℝ) =ᵐ[volume.restrict (U : Set V)] f) :
    MemLp f q (volume.restrict (U : Set V)) ∧
    MemLp (fderiv ℝ f) q (volume.restrict (U : Set V)) ∧
    lpNorm f q (volume.restrict (U : Set V)) = wkpSeminorm 0 v ∧
    lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) = wkpSeminorm 1 v := by
  have hf1 : ContDiffOn ℝ (1 : ℕ) f (U : Set V) := hf.of_le (by simp)
  have hm0 := (Wkp.memLp_iteratedFDeriv_of_contDiffOn 1 v hf1 hvae 0 (by omega)).congr_norm
    (hf.continuousOn.aestronglyMeasurable U.isOpen.measurableSet)
    (.of_forall fun _ ↦ norm_iteratedFDeriv_zero)
  have hm1 := (Wkp.memLp_iteratedFDeriv_of_contDiffOn 1 v hf1 hvae 1 le_rfl).congr_norm
    ((hf.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).aestronglyMeasurable
      U.isOpen.measurableSet)
    (.of_forall fun _ ↦ norm_iteratedFDeriv_one (f := f))
  refine ⟨hm0, hm1, ?_, ?_⟩
  · rw [wkpSeminorm_eq_lpNorm_of_contDiffOn (by omega) hf1 hvae]
    simp only [lpNorm]; congr 1
    exact eLpNorm_congr_norm_ae hm0.aestronglyMeasurable
      ((ContinuousOn.continuousOn_iteratedFDeriv hf1 U.isOpen (by simp)).aestronglyMeasurable
        U.isOpen.measurableSet) (.of_forall fun _ ↦ norm_iteratedFDeriv_zero.symm)
  · rw [wkpSeminorm_eq_lpNorm_of_contDiffOn le_rfl hf1 hvae]
    simp only [lpNorm]; congr 1
    exact eLpNorm_congr_norm_ae hm1.aestronglyMeasurable
      ((ContinuousOn.continuousOn_iteratedFDeriv hf1 U.isOpen (by simp)).aestronglyMeasurable
        U.isOpen.measurableSet) (.of_forall fun _ ↦ (norm_iteratedFDeriv_one (f := f)).symm)

/-- Pointwise `L^∞` and `1 - d / q` Hölder bounds on `U` for smooth functions on chunky
star-shaped domains (`1 ≤ d < q < ∞`). -/
private theorem exists_smooth_morrey_bounds_order_one {θ : ℝ} (hθ : 0 < θ)
    (hd_pos : 0 < finrank ℝ V) {q : ℝ≥0} (hq : (finrank ℝ V : ℝ≥0) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ {f : V → ℝ}, ContDiffOn ℝ 1 f (U : Set V) →
        MemLp f q (volume.restrict (U : Set V)) →
        MemLp (fderiv ℝ f) q (volume.restrict (U : Set V)) →
        (∀ x ∈ (U : Set V),
          |f x| ≤ C * ((diam (U : Set V)) ^ (-(finrank ℝ V : ℝ) / (q : ℝ)) *
              lpNorm f q (volume.restrict (U : Set V)) +
            (diam (U : Set V)) ^ (1 - (finrank ℝ V : ℝ) / (q : ℝ)) *
              lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)))) ∧
        (∀ x ∈ (U : Set V), ∀ y ∈ (U : Set V),
          |f x - f y| ≤ C * ‖x - y‖ ^ (1 - (finrank ℝ V : ℝ) / (q : ℝ)) *
            lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  set d := finrank ℝ V
  set vol1 := volume.real (ball (0 : V) 1)
  have hvol1_pos : 0 < vol1 := Metric.measureReal_ball_pos volume 0 one_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hq_real : (d : ℝ) < q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := hd_real.trans hq_real
  have hq_one : (1 : ℝ) ≤ q := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith
  set α : ℝ := 1 - (d : ℝ) / (q : ℝ)
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hq_pos).mpr hq_real)
  set K_q : ℝ := (d * vol1 * (q - 1) / (q - d)) ^ (1 - 1 / (q : ℝ))
  have hKq_nn : 0 ≤ K_q :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) _
  let C_avg : ℝ := ((θ / 2) ^ d * vol1) ^ (-(1 / (q : ℝ)))
  let C_osc : ℝ := (4 / θ) ^ d / (d * vol1) * K_q * 2 ^ α
  let C_cone_x : ℝ := (8 / θ + 1) ^ d / (d * vol1) * K_q * (4 / θ + 1 / 2) ^ α
  let C_cone_c : ℝ := 2 ^ d / (d * vol1) * K_q
  let C_ball : ℝ := 2 ^ (d + 1) / (d * vol1) * K_q * 4 ^ α
  let C_far : ℝ := 2 * C_osc * (4 / θ) ^ α
  let C_near : ℝ := 2 * (C_cone_x + C_cone_c) + C_ball
  let C_tot : ℝ := C_avg + C_osc + C_far + C_near + 1
  have hCavg_nn : 0 ≤ C_avg := Real.rpow_nonneg (by positivity) _
  have hCosc_nn : 0 ≤ C_osc := by positivity
  have hCfar_nn : 0 ≤ C_far := by positivity
  have hCnear_nn : 0 ≤ C_near := by positivity
  refine ⟨C_tot, by positivity, fun U hU {f} hf hfq hfdq ↦ ?_⟩
  set h := diam (U : Set V)
  have hh_pos : 0 < h := hU.diam_pos hd_pos
  set R := θ * h / 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨x₀, hBU, hstar⟩ := hU.exists_ball_starConvex hd_pos
  have hx₀U : x₀ ∈ (U : Set V) := hBU (mem_ball_self hR_pos)
  have hUh : (U : Set V) ⊆ closedBall x₀ h := fun z hz ↦
    mem_closedBall.mpr (dist_le_diam_of_mem hU.isBounded hz hx₀U)
  set avg_B : ℝ := ⨍ z in ball x₀ R, f z ∂volume
  have hosc_B : ∀ x ∈ (U : Set V),
      |f x - avg_B| ≤ C_osc * h ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
    intro x hx
    have hBD : ball x₀ R ⊆ closedBall x (2 * h) := fun z hz ↦ by
      rw [mem_closedBall]
      linarith [dist_triangle z x₀ x, mem_closedBall.mp (hUh (hBU hz)), mem_closedBall'.mp (hUh hx)]
    have hseg : ∀ z ∈ ball x₀ R, segment ℝ x z ⊆ (U : Set V) := fun z hz ↦ by
      rw [segment_symm]; exact (hstar z hz).segment_subset hx
    have he := enorm_sub_ball_average_le hd_pos hq U.isOpen hf hR_pos (by positivity) hBU hBD hseg
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hfdq.eLpNorm_lt_top.ne) he
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ← lpNorm, ENNReal.toReal_ofReal (by positivity),
      show 2 * h / R = 4 / θ by simp only [R]; field_simp [hh_pos.ne', hθ.ne']; ring,
      Real.mul_rpow two_pos.le hh_pos.le] at hto
    exact hto.trans_eq (by simp only [C_osc]; ring)
  have havg_le : |avg_B| ≤
      C_avg * h ^ (-(d : ℝ) / (q : ℝ)) * lpNorm f q (volume.restrict (U : Set V)) := by
    have hvolB : volume (ball x₀ R) = ENNReal.ofReal ((θ / 2) ^ d * vol1 * h ^ d) := by
      rw [Measure.addHaar_ball_of_pos volume x₀ hR_pos, ← ofReal_measureReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le _)]; congr 1; simp only [R]; ring
    have he := TauCeti.enorm_setAverage_le (mu := volume) (s := ball x₀ R) (f := f)
      (p := (q : ℝ≥0∞)) (by exact_mod_cast hq_one) ENNReal.coe_ne_top
    have he' : ‖avg_B‖ₑ ≤ volume (ball x₀ R) ^ (-(1 / (q : ℝ))) *
        eLpNorm f q (volume.restrict (U : Set V)) := by
      simpa only [ENNReal.coe_toReal, one_div] using he.trans
        (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure f (Measure.restrict_mono hBU le_rfl))
          zero_le)
    have hB_pos : volume (ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR_pos).ne'
    have hfin_r : volume (ball x₀ R) ^ (-(1 / (q : ℝ))) *
        eLpNorm f q (volume.restrict (U : Set V)) ≠ ∞ :=
      ENNReal.mul_ne_top (by
        rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_top.mpr
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB_pos) measure_ball_lt_top.ne).ne')
        hfq.eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin_r he'
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ← lpNorm, ← ENNReal.toReal_rpow, hvolB, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) (pow_nonneg hh_pos.le _),
      ← Real.rpow_natCast h, ← Real.rpow_mul hh_pos.le] at hto
    exact hto.trans_eq (by
      simp only [C_avg]; rw [show (d : ℝ) * -(1 / (q : ℝ)) = -(d : ℝ) / (q : ℝ) by ring])
  have hsup : ∀ x ∈ (U : Set V),
      |f x| ≤ C_tot * (h ^ (-(d : ℝ) / (q : ℝ)) * lpNorm f q (volume.restrict (U : Set V)) +
        h ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V))) := by
    intro x hx
    have h1 : |f x| ≤ |avg_B| + |f x - avg_B| := by
      simpa [add_comm] using abs_add_le (f x - avg_B) avg_B
    have hN0 : 0 ≤ h ^ (-(d : ℝ) / (q : ℝ)) * lpNorm f q (volume.restrict (U : Set V)) :=
      mul_nonneg (Real.rpow_nonneg hh_pos.le _) (by rw [lpNorm]; exact ENNReal.toReal_nonneg)
    have hN1 : 0 ≤ h ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) :=
      mul_nonneg (Real.rpow_nonneg hh_pos.le _) (by rw [lpNorm]; exact ENNReal.toReal_nonneg)
    refine (h1.trans (add_le_add havg_le (hosc_B x hx))).trans ?_
    simp only [C_tot]; nlinarith
  refine ⟨hsup, fun x hx y hy ↦ ?_⟩
  set r := ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr_pos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr0.symm)
    subst hxy; simp [r, Real.zero_rpow hα_pos.ne']
  · set t := 4 / θ * (r / h)
    have ht_pos : 0 < t := by positivity
    have hN_fd : 0 ≤ lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
      rw [lpNorm]; exact ENNReal.toReal_nonneg
    rcases le_or_gt 1 t with ht1 | ht1
    · have hhr : h ≤ 4 / θ * r := by
        have := (mul_le_mul_iff_left₀ hh_pos).mpr ht1
        have heq : h * (4 / θ * (r / h)) = 4 / θ * r := by field_simp [hh_pos.ne']
        linarith
      have hrpow_h : h ^ α ≤ (4 / θ) ^ α * r ^ α :=
        (Real.rpow_le_rpow hh_pos.le hhr hα_pos.le).trans_eq
          (Real.mul_rpow (by positivity) hr_pos.le)
      have htri : |f x - f y| ≤ |f x - avg_B| + |f y - avg_B| := by
        simpa [sub_sub_sub_cancel_right] using
          (abs_add_le (f x - avg_B) (avg_B - f y)).trans_eq (by rw [abs_sub_comm avg_B (f y)])
      calc |f x - f y|
          ≤ 2 * C_osc * h ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
            linarith [hosc_B x hx, hosc_B y hy]
        _ ≤ C_far * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
            simp only [C_far]
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow_h (by positivity : 0 ≤ 2 * C_osc)) hN_fd
            linarith
        _ ≤ C_tot * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (Real.rpow_nonneg hr_pos.le _)) hN_fd
            simp only [C_tot]; linarith
    · have htR : t * R = 2 * r := by simp only [t, R]; field_simp [hh_pos.ne', hθ.ne']; ring
      have hcone_pt : ∀ p ∈ (U : Set V),
          let c_p := (1 - t) • p + t • x₀
          ball c_p (2 * r) ⊆ (U : Set V) ∧
          |f p - f c_p| ≤ (C_cone_x + C_cone_c) * r ^ α *
            lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
        intro p hp
        set c_p := (1 - t) • p + t • x₀
        have hray : ∀ w ∈ ball c_p (2 * r),
            let z := x₀ + t⁻¹ • (w - c_p)
            z ∈ ball x₀ R ∧ w ∈ segment ℝ p z := by
          intro w hw
          set z := x₀ + t⁻¹ • (w - c_p)
          have hzB : z ∈ ball x₀ R := by
            rw [mem_ball_iff_norm, show z - x₀ = t⁻¹ • (w - c_p) by simp [z],
              norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
            exact (inv_mul_lt_iff₀ ht_pos).mpr (htR ▸ mem_ball_iff_norm.mp hw)
          refine ⟨hzB, ⟨1 - t, t, by linarith, ht_pos.le, by ring, ?_⟩⟩
          simp only [z, c_p, smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
        have hball_sub : ball c_p (2 * r) ⊆ (U : Set V) := fun w hw ↦ by
          have hw_seg : w ∈ segment ℝ _ p := segment_symm ℝ p _ ▸ (hray w hw).2
          exact (hstar _ (hray w hw).1).segment_subset hp hw_seg
        have hseg_p : ∀ w ∈ ball c_p (r / 2), segment ℝ p w ⊆ (U : Set V) := fun w hw ↦ by
          obtain ⟨hzB, hw_seg⟩ := hray w (ball_subset_ball (by linarith) hw)
          exact ((convex_segment p _).segment_subset (left_mem_segment ℝ p _) hw_seg).trans
            (by rw [segment_symm]; exact (hstar _ hzB).segment_subset hp)
        have hBp_sub : ball c_p (r / 2) ⊆ (U : Set V) :=
          (ball_subset_ball (by linarith)).trans hball_sub
        have hBD_p : ball c_p (r / 2) ⊆ closedBall p ((4 / θ + 1 / 2) * r) := fun w hw ↦ by
          rw [mem_closedBall, dist_eq_norm]
          have hcp_p : ‖c_p - p‖ ≤ 4 / θ * r := by
            rw [show c_p - p = t • (x₀ - p) by simp only [c_p]; module,
              norm_smul, Real.norm_of_nonneg ht_pos.le]
            have hxp : ‖x₀ - p‖ ≤ h := by
              simpa only [dist_comm, dist_eq_norm] using mem_closedBall.mp (hUh hp)
            calc t * ‖x₀ - p‖ ≤ t * h := mul_le_mul_of_nonneg_left hxp ht_pos.le
              _ = 4 / θ * r := by simp only [t]; field_simp [hh_pos.ne']
          have hwc : ‖w - c_p‖ < r / 2 := mem_ball_iff_norm.mp hw
          have htri : ‖w - p‖ ≤ ‖w - c_p‖ + ‖c_p - p‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (w - c_p) (c_p - p)
          linarith
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hto_p := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfdq.eLpNorm_lt_top.ne)
          (enorm_sub_ball_average_le hd_pos hq U.isOpen hf (by positivity) (by positivity)
            hBp_sub hBD_p hseg_p)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
          ← lpNorm, ENNReal.toReal_ofReal (by positivity),
          show (4 / θ + 1 / 2) * r / (r / 2) = 8 / θ + 1 by field_simp [hr_ne, hθ.ne']; ring,
          Real.mul_rpow (by positivity) hr_pos.le] at hto_p
        have hBD_c : ball c_p (r / 2) ⊆ closedBall c_p r :=
          ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
        have hseg_c : ∀ w ∈ ball c_p (r / 2), segment ℝ c_p w ⊆ (U : Set V) := fun w hw ↦
          ((convex_ball c_p (r / 2)).segment_subset (mem_ball_self (by positivity)) hw).trans
            hBp_sub
        have hto_c := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfdq.eLpNorm_lt_top.ne)
          (enorm_sub_ball_average_le hd_pos hq U.isOpen hf (by positivity) hr_pos hBp_sub hBD_c
            hseg_c)
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
          ← lpNorm, ENNReal.toReal_ofReal (by positivity),
          show r / (r / 2) = 2 by field_simp [hr_ne]] at hto_c
        refine ⟨hball_sub, ?_⟩
        have htri_p : |f p - f c_p| ≤
            |f p - ⨍ z in ball c_p (r / 2), f z ∂volume| +
              |f c_p - ⨍ z in ball c_p (r / 2), f z ∂volume| := by
          simpa [sub_sub_sub_cancel_right] using
            (abs_add_le (f p - ⨍ z in ball c_p (r / 2), f z ∂volume)
              ((⨍ z in ball c_p (r / 2), f z ∂volume) - f c_p)).trans_eq
              (by rw [abs_sub_comm _ (f c_p)])
        have hb1 : |f p - ⨍ z in ball c_p (r / 2), f z ∂volume| ≤
            C_cone_x * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) :=
          hto_p.trans_eq (by simp only [C_cone_x]; ring)
        have hb2 : |f c_p - ⨍ z in ball c_p (r / 2), f z ∂volume| ≤
            C_cone_c * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) :=
          hto_c.trans_eq (by simp only [C_cone_c]; ring)
        linarith
      obtain ⟨hball_x, hdiff_x⟩ := hcone_pt x hx
      obtain ⟨-, hdiff_y⟩ := hcone_pt y hy
      set c_x := (1 - t) • x + t • x₀
      set c_y := (1 - t) • y + t • x₀
      have hcy_mem : c_y ∈ ball c_x (2 * r) := by
        rw [mem_ball_iff_norm, show c_y - c_x = (1 - t) • (y - x) by
          simp only [c_x, c_y]; module,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
        nlinarith [ht_pos]
      have he_mid : ‖f c_x - f c_y‖ₑ ≤
          ENNReal.ofReal (2 ^ (d + 1) / (d * vol1) * K_q * (2 * (2 * r)) ^ α) *
            eLpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) :=
        (TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := volume)
          (hf.mono hball_x) (mem_ball_self (by positivity)) hcy_mem hq).trans
          (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hball_x le_rfl)) _)
      have hto_mid := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfdq.eLpNorm_lt_top.ne) he_mid
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
        ← lpNorm, ENNReal.toReal_ofReal (by positivity),
        show 2 * (2 * r) = 4 * r by ring, Real.mul_rpow (by positivity) hr_pos.le] at hto_mid
      have hmid : |f c_x - f c_y| ≤
          C_ball * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) :=
        hto_mid.trans_eq (by simp only [C_ball]; ring)
      have htri3 : |f x - f y| ≤ |f x - f c_x| + |f c_x - f c_y| + |f y - f c_y| := by
        have h1 : f x - f y = (f x - f c_x) + (f c_x - f c_y) + (f c_y - f y) := by ring
        rw [h1, ← abs_sub_comm (f c_y) (f y)]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      calc |f x - f y|
          ≤ C_near * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
            simp only [C_near]; linarith
        _ ≤ C_tot * r ^ α * lpNorm (fderiv ℝ f) q (volume.restrict (U : Set V)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (Real.rpow_nonneg hr_pos.le _)) hN_fd
            simp only [C_tot]; linarith

/-- First-order supercritical Morrey continuous extension on chunky star-shaped domains
(`1 ≤ finrank ℝ V < q < ∞`), via Meyers–Serrin and dense Hölder extension to `closure U`. -/
private theorem exists_continuousMap_morrey_order_one_of_chunky {θ : ℝ} (hθ : 0 < θ)
    (hd_pos : 0 < finrank ℝ V) {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (finrank ℝ V : ℝ≥0) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ (u : Wkp volume U (q : ℝ≥0∞) 1),
        ∃ g : C(closure (U : Set V), ℝ),
          (∀ᵐ x ∂volume, ∀ hx : x ∈ U, g ⟨x, subset_closure hx⟩ = Wkp.value 1 u x) ∧
          ∀ x : closure (U : Set V),
            |g x| ≤ C * ((diam (U : Set V)) ^ (-(finrank ℝ V : ℝ) / (q : ℝ)) * wkpSeminorm 0 u +
              (diam (U : Set V)) ^ (1 - (finrank ℝ V : ℝ) / (q : ℝ)) * wkpSeminorm 1 u) := by
  obtain ⟨C, hC, hsmooth⟩ := exists_smooth_morrey_bounds_order_one (V := V) hθ hd_pos hq
  refine ⟨C, hC, fun U hU u ↦ ?_⟩
  set d := finrank ℝ V
  set h := diam (U : Set V)
  set α_nn : ℝ≥0 := 1 - (d : ℝ≥0) / q
  have hα_pos : 0 < α_nn := tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hq)).mpr hq)
  have hα_coe : (α_nn : ℝ) = 1 - (d : ℝ) / (q : ℝ) := by
    rw [NNReal.coe_sub ((div_le_one (zero_le.trans_lt hq)).mpr hq.le), NNReal.coe_one,
      NNReal.coe_div, NNReal.coe_natCast]
  obtain ⟨v_seq, f_seq, hf_cd, hfv_ae, hv_tend⟩ :=
    Wkp.exists_contDiffOn_approximation (ENNReal.coe_ne_top : (q : ℝ≥0∞) ≠ ∞) 1 u
  have hval_tend : Tendsto (fun n ↦ Wkp.value 1 (v_seq n)) atTop (𝓝 (Wkp.value 1 u)) := by
    simp_rw [← Wkp.valueL_apply]
    exact ((Wkp.valueL 1).continuous.tendsto u).comp hv_tend
  obtain ⟨ns, hmono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  have hconv_vol : ∀ᵐ x ∂volume, x ∈ (U : Set V) →
      Tendsto (fun k ↦ f_seq (ns k) x) atTop (𝓝 (Wkp.value 1 u x)) := by
    refine (ae_restrict_iff' U.isOpen.measurableSet).mp ?_
    filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hfv_ae (ns k)] with x hx hfx
    exact hx.congr fun k ↦ hfx k
  set A : Set V := {x ∈ (U : Set V) |
    Tendsto (fun k ↦ f_seq (ns k) x) atTop (𝓝 (Wkp.value 1 u x))}
  set S : Set (closure (U : Set V)) := {z : closure (U : Set V) | z.1 ∈ A}
  have hS_dense : Dense S := fun z ↦ mem_closure_iff.mpr fun W' hW' hzW' ↦ by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hW'
    have hWU_pos : 0 < volume (W ∩ (U : Set V)) :=
      (hW.inter U.isOpen).measure_pos volume (mem_closure_iff.mp z.2 W hW hzW')
    have hWA_ne : (W ∩ A).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine hWU_pos.ne' (measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hconv_vol))
      intro hall; exact hempty.subset ⟨hy.1, hy.2, hall hy.2⟩
    obtain ⟨y, hyW, hyA⟩ := hWA_ne
    exact ⟨⟨y, subset_closure hyA.1⟩, hyW, hyA⟩
  have hmem_lp := fun n ↦ memLp_and_lpNorm_of_contDiffOn_w1p (hf_cd n) (hfv_ae n)
  let K_H : ℝ≥0 := Real.toNNReal (C * wkpSeminorm 1 u)
  have hK_H_coe : (K_H : ℝ) = C * wkpSeminorm 1 u :=
    Real.coe_toNNReal _ (mul_nonneg hC.le (wkpSeminorm_nonneg 1 u))
  have hsemi0_tend :=
    ((continuous_wkpSeminorm 0 1).tendsto u).comp (hv_tend.comp hmono.tendsto_atTop)
  have hsemi1_tend :=
    ((continuous_wkpSeminorm 1 1).tendsto u).comp (hv_tend.comp hmono.tendsto_atTop)
  have hholder_S : HolderOnWith K_H α_nn (fun z : closure (U : Set V) ↦ Wkp.value 1 u z.1) S := by
    refine HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [hK_H_coe, hα_coe, mul_right_comm C (wkpSeminorm 1 u)]
    have hdist_lim : Tendsto (fun k ↦ |f_seq (ns k) z₁.1 - f_seq (ns k) z₂.1|) atTop
        (𝓝 (dist (Wkp.value 1 u z₁.1) (Wkp.value 1 u z₂.1))) := by
      rw [Real.dist_eq]; exact continuous_abs.continuousAt.tendsto.comp (hz₁.2.sub hz₂.2)
    have hrhs_lim : Tendsto
        (fun k ↦ C * ‖z₁.1 - z₂.1‖ ^ (1 - (d : ℝ) / (q : ℝ)) * wkpSeminorm 1 (v_seq (ns k)))
        atTop (𝓝 (C * dist z₁ z₂ ^ (1 - (d : ℝ) / (q : ℝ)) * wkpSeminorm 1 u)) := by
      rw [← dist_eq_norm z₁.1 z₂.1]; exact tendsto_const_nhds.mul hsemi1_tend
    refine le_of_tendsto_of_tendsto' hdist_lim hrhs_lim fun k ↦ ?_
    obtain ⟨hm0, hm1, -, hlp1⟩ := hmem_lp (ns k)
    have hb := (hsmooth U hU ((hf_cd (ns k)).of_le (by simp)) hm0 hm1).2 z₁.1 hz₁.1 z₂.1 hz₂.1
    rwa [hlp1] at hb
  set M_u : ℝ := C * (h ^ (-(d : ℝ) / (q : ℝ)) * wkpSeminorm 0 u +
    h ^ (1 - (d : ℝ) / (q : ℝ)) * wkpSeminorm 1 u)
  have hbound_S : ∀ z ∈ S, |Wkp.value 1 u z.1| ≤ M_u := fun z hz ↦ by
    refine le_of_tendsto_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hz.2)
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hsemi0_tend).add
        (tendsto_const_nhds.mul hsemi1_tend))) fun k ↦ ?_
    obtain ⟨hm0, hm1, hlp0, hlp1⟩ := hmem_lp (ns k)
    have hb := (hsmooth U hU ((hf_cd (ns k)).of_le (by simp)) hm0 hm1).1 z.1 hz.1
    rwa [hlp0, hlp1] at hb
  obtain ⟨g_fun, hg_hold, hg_eqOn⟩ := hholder_S.extend_of_dense hS_dense
  have hg_cont : Continuous g_fun := hg_hold.continuous hα_pos
  have hg_bound : ∀ z : closure (U : Set V), |g_fun z| ≤ M_u := fun z ↦
    (isClosed_le (continuous_abs.comp hg_cont) continuous_const).closure_subset_iff.mpr
      (fun w hw ↦ by change |g_fun w| ≤ M_u; rw [← hg_eqOn hw]; exact hbound_S w hw)
      (hS_dense.closure_eq.symm ▸ mem_univ z)
  refine ⟨⟨g_fun, hg_cont⟩, ?_, hg_bound⟩
  filter_upwards [hconv_vol] with x hx hxU
  exact (hg_eqOn (⟨hxU, hx hxU⟩ : (⟨x, subset_closure hxU⟩ : closure (U : Set V)) ∈ S)).symm

end ConeMorreyOrderOne

/-! ### Section 3: Higher-Order Riesz Potential Sobolev Ladder (`s ≥ 1`, `p < ∞`) -/

section SobolevLadder

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Banach-space-valued smooth Riesz potential step `L^{r₂}(U) ← W^{1, r₁}(U)` on chunky
star-shaped domains (`1 ≤ r₁ ≤ r₂ < ∞`, `δ := r₁⁻¹ - r₂⁻¹ < (finrank ℝ V)⁻¹`). -/
private theorem lpNorm_le_of_contDiffOn_chunky_step {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {θ : ℝ} (hθ : 0 < θ) (hd_pos : 0 < finrank ℝ V)
    {r₁ r₂ : ℝ≥0} (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) {δ : ℝ}
    (hδ_eq : (r₁ : ℝ)⁻¹ - (r₂ : ℝ)⁻¹ = δ) (hδ_lt : δ < (finrank ℝ V : ℝ)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ {g : V → F}, ContDiffOn ℝ 1 g (U : Set V) →
        MemLp g r₁ (volume.restrict (U : Set V)) →
        MemLp (fderiv ℝ g) r₁ (volume.restrict (U : Set V)) →
        MemLp g r₂ (volume.restrict (U : Set V)) ∧
        lpNorm g r₂ (volume.restrict (U : Set V)) ≤
          C * ((diam (U : Set V)) ^ (-(finrank ℝ V : ℝ) * δ) *
              lpNorm g r₁ (volume.restrict (U : Set V)) +
            (diam (U : Set V)) ^ (1 - (finrank ℝ V : ℝ) * δ) *
              lpNorm (fderiv ℝ g) r₁ (volume.restrict (U : Set V))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  set d := finrank ℝ V
  set vol1 := volume.real (ball (0 : V) 1)
  set vol1_bar := volume.real (closedBall (0 : V) 1)
  have hvol1_pos : 0 < vol1 := Metric.measureReal_ball_pos volume 0 one_pos
  have hvol1b_pos : 0 < vol1_bar := Metric.measureReal_closedBall_pos volume 0 one_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  set κ : ℝ := (d : ℝ)⁻¹
  have hκ_le1 : κ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
  have hr₁_real : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hr₂_pos : (0 : ℝ) < r₂ := zero_lt_one.trans_le (hr₁_real.trans (by exact_mod_cast hr₁₂))
  have hκδ_pos : 0 < κ - δ := sub_pos.mpr hδ_lt
  have hδ1_pos : 0 < 1 - δ := sub_pos.mpr (hδ_lt.trans_le hκ_le1)
  let C_cone : ℝ := (4 / θ) ^ d / (d * vol1)
  let C_riesz : ℝ := ((1 - δ) / (κ - δ)) ^ (1 - δ) * vol1 ^ (1 - κ) * vol1_bar ^ (κ - δ)
  let C_avg : ℝ := vol1_bar ^ ((r₂ : ℝ)⁻¹) * ((θ / 2) ^ d * vol1) ^ (-(r₁ : ℝ)⁻¹)
  let C_tot : ℝ := C_avg + C_cone * C_riesz + 1
  have hCcone_nn : 0 ≤ C_cone := by positivity
  refine ⟨C_tot, by positivity, fun U hU {g} hg hgr₁ hfdr₁ ↦ ?_⟩
  set h := diam (U : Set V)
  have hh_pos : 0 < h := hU.diam_pos hd_pos
  set R := θ * h / 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨x₀, hBU, hstar⟩ := hU.exists_ball_starConvex hd_pos
  have hx₀U : x₀ ∈ (U : Set V) := hBU (mem_ball_self hR_pos)
  have hUh : (U : Set V) ⊆ closedBall x₀ h := fun z hz ↦
    mem_closedBall.mpr (dist_le_diam_of_mem hU.isBounded hz hx₀U)
  have hU_vol_le : volume.real (U : Set V) ≤ h ^ d * vol1_bar := measureReal_chunky_le hU hd_pos
  have hUfin : volume (U : Set V) ≠ ∞ :=
    ((measure_mono hUh).trans_lt measure_closedBall_lt_top).ne
  set avg_B : F := ⨍ z in ball x₀ R, g z ∂volume
  have hpt : ∀ x ∈ (U : Set V),
      ‖g x - avg_B‖ₑ ≤ ENNReal.ofReal C_cone *
        ∫⁻ w in (U : Set V), ‖x - w‖ₑ ^ ((d : ℝ) * (κ - 1)) * ‖fderiv ℝ g w‖ₑ ∂volume := by
    intro x hx
    have hBD : ball x₀ R ⊆ closedBall x (2 * h) := fun z hz ↦ by
      rw [mem_closedBall]
      linarith [dist_triangle z x₀ x, mem_closedBall.mp (hUh (hBU hz)), mem_closedBall'.mp (hUh hx)]
    have hseg : ∀ z ∈ ball x₀ R, segment ℝ x z ⊆ (U : Set V) := fun z hz ↦ by
      rw [segment_symm]; exact (hstar z hz).segment_subset hx
    have h1 := enorm_sub_ball_average_le_riesz hd_pos U.isOpen hg hR_pos hBU hBD hseg
    have hrat : 2 * h / R = 4 / θ := by simp only [R]; field_simp [hh_pos.ne', hθ.ne']; ring
    have hexp_k : 1 - (d : ℝ) = (d : ℝ) * (κ - 1) := by
      simp only [κ]; field_simp [hd_real.ne']
    rw [hrat] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    refine (lintegral_mono_set inter_subset_left).trans_eq ?_
    exact lintegral_congr fun w ↦ by rw [hexp_k, mul_comm]
  have hsub_asm : AEStronglyMeasurable (fun x ↦ g x - avg_B) (volume.restrict (U : Set V)) :=
    hgr₁.aestronglyMeasurable.sub aestronglyMeasurable_const
  have he_sub : eLpNorm (fun x ↦ g x - avg_B) r₂ (volume.restrict (U : Set V)) ≤
      ENNReal.ofReal C_cone *
        (ENNReal.ofReal (((1 - δ) / (κ - δ)) ^ (1 - δ) * vol1 ^ (1 - κ)) *
          volume (U : Set V) ^ (κ - δ) *
          eLpNorm (fderiv ℝ g) r₁ (volume.restrict (U : Set V))) := by
    set fd_s : V → V →L[ℝ] F := C_cone • fderiv ℝ g
    have hfd_s_asm : AEStronglyMeasurable fd_s (volume.restrict (U : Set V)) :=
      hfdr₁.aestronglyMeasurable.const_smul C_cone
    have hriesz_s := TauCeti.eLpNorm_setLIntegral_enorm_sub_rpow_mul_le (μ := volume)
      (Ω := (U : Set V)) hr₁ hr₁₂ hδ_eq hδ_lt hκ_le1 U.isOpen.measurableSet hfd_s_asm.eNorm
    have hC_enorm : ‖C_cone‖ₑ = ENNReal.ofReal C_cone := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hCcone_nn]
    rw [eLpNorm_eNorm _ hfd_s_asm, eLpNorm_const_smul C_cone (fderiv ℝ g), hC_enorm] at hriesz_s
    have hle1 : eLpNorm (fun x ↦ g x - avg_B) r₂ (volume.restrict (U : Set V)) ≤
        eLpNorm (fun x ↦ ∫⁻ w in (U : Set V),
          ‖x - w‖ₑ ^ ((d : ℝ) * (κ - 1)) * ‖fd_s w‖ₑ ∂volume) r₂
          (volume.restrict (U : Set V)) := by
      refine eLpNorm_mono_eNorm_ae hsub_asm ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      rw [eNorm_eq_self]
      refine (hpt x hx).trans_eq ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w ↦ ?_
      simp only [fd_s, Pi.smul_apply, eNorm_smul, hC_enorm]; ring
    exact hle1.trans (hriesz_s.trans_eq (by ring))
  have he_avg_norm : ‖avg_B‖ₑ ≤ volume (ball x₀ R) ^ (-(r₁ : ℝ)⁻¹) *
      eLpNorm g r₁ (volume.restrict (U : Set V)) := by
    have h1 := TauCeti.enorm_setAverage_le (mu := volume) (s := ball x₀ R) (f := g)
      (p := (r₁ : ℝ≥0∞)) (by exact_mod_cast hr₁) ENNReal.coe_ne_top
    simpa only [ENNReal.coe_toReal, one_div] using h1.trans
      (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure g (Measure.restrict_mono hBU le_rfl))
        zero_le)
  have he_const : eLpNorm (fun _ : V ↦ avg_B) r₂ (volume.restrict (U : Set V)) ≤
      volume (U : Set V) ^ ((r₂ : ℝ)⁻¹) *
        (volume (ball x₀ R) ^ (-(r₁ : ℝ)⁻¹) * eLpNorm g r₁ (volume.restrict (U : Set V))) := by
    rw [eLpNorm_const' avg_B (by exact_mod_cast hr₂_pos.ne') ENNReal.coe_ne_top,
      Measure.restrict_apply_univ, ENNReal.coe_toReal, one_div, mul_comm]
    exact mul_le_mul_right he_avg_norm _
  have hB_pos : volume (ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR_pos).ne'
  have hsub_fin : MemLp (fun x ↦ g x - avg_B) r₂ (volume.restrict (U : Set V)) :=
    he_sub.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
        (ENNReal.rpow_ne_top_of_nonneg hκδ_pos.le hUfin).lt_top) hfdr₁.eLpNorm_lt_top))
  have hconst_fin : MemLp (fun _ : V ↦ avg_B) r₂ (volume.restrict (U : Set V)) :=
    he_const.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hUfin).lt_top
      (ENNReal.mul_lt_top (by
        rw [ENNReal.rpow_neg]
        exact (ENNReal.inv_ne_top.mpr
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB_pos) measure_ball_lt_top.ne).ne').lt_top)
        hgr₁.eLpNorm_lt_top))
  have hg_split : g = (fun _ : V ↦ avg_B) + (fun x ↦ g x - avg_B) :=
    funext fun x ↦ (add_sub_cancel avg_B (g x)).symm
  refine ⟨hg_split ▸ hconst_fin.add hsub_fin, ?_⟩
  have hvolU_rpow1 : (volume.real (U : Set V)) ^ (κ - δ) ≤
      vol1_bar ^ (κ - δ) * h ^ (1 - (d : ℝ) * δ) := by
    calc (volume.real (U : Set V)) ^ (κ - δ)
        ≤ (h ^ d * vol1_bar) ^ (κ - δ) :=
          Real.rpow_le_rpow measureReal_nonneg hU_vol_le hκδ_pos.le
      _ = vol1_bar ^ (κ - δ) * h ^ (1 - (d : ℝ) * δ) := by
          rw [Real.mul_rpow (pow_nonneg hh_pos.le _) hvol1b_pos.le, ← Real.rpow_natCast h,
            ← Real.rpow_mul hh_pos.le, mul_comm]
          congr 2; simp only [κ]; field_simp [hd_real.ne']
  have hlp_fd_nn : 0 ≤ lpNorm (fderiv ℝ g) r₁ (volume.restrict (U : Set V)) := by
    rw [lpNorm]; exact ENNReal.toReal_nonneg
  have hlp_g_nn : 0 ≤ lpNorm g r₁ (volume.restrict (U : Set V)) := by
    rw [lpNorm]; exact ENNReal.toReal_nonneg
  have hlp_sub : lpNorm (fun x ↦ g x - avg_B) r₂ (volume.restrict (U : Set V)) ≤
      C_cone * C_riesz * h ^ (1 - (d : ℝ) * δ) *
        lpNorm (fderiv ℝ g) r₁ (volume.restrict (U : Set V)) := by
    have hfin_r : ENNReal.ofReal C_cone *
        (ENNReal.ofReal (((1 - δ) / (κ - δ)) ^ (1 - δ) * vol1 ^ (1 - κ)) *
          volume (U : Set V) ^ (κ - δ) *
          eLpNorm (fderiv ℝ g) r₁ (volume.restrict (U : Set V))) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hκδ_pos.le hUfin)) hfdr₁.eLpNorm_lt_top.ne)
    have hto := ENNReal.toReal_mono hfin_r he_sub
    rw [← lpNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← lpNorm,
      ← ENNReal.toReal_rpow, ← Measure.real,
      ENNReal.toReal_ofReal hCcone_nn, ENNReal.toReal_ofReal (by positivity)] at hto
    refine hto.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvolU_rpow1 (by positivity)) hlp_fd_nn) hCcone_nn).trans_eq ?_)
    simp only [C_riesz]; ring
  have hlp_const : lpNorm (fun _ : V ↦ avg_B) r₂ (volume.restrict (U : Set V)) ≤
      C_avg * h ^ (-(d : ℝ) * δ) * lpNorm g r₁ (volume.restrict (U : Set V)) := by
    have hvolB_real : volume.real (ball x₀ R) = (θ / 2) ^ d * vol1 * h ^ d := by
      simp only [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hR_pos,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _), vol1, R]; ring
    have hfin_c : volume (U : Set V) ^ ((r₂ : ℝ)⁻¹) *
        (volume (ball x₀ R) ^ (-(r₁ : ℝ)⁻¹) * eLpNorm g r₁ (volume.restrict (U : Set V))) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hUfin)
        (ENNReal.mul_ne_top (by
          rw [ENNReal.rpow_neg]
          exact ENNReal.inv_ne_top.mpr
            (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB_pos) measure_ball_lt_top.ne).ne')
          hgr₁.eLpNorm_lt_top.ne)
    have hto := ENNReal.toReal_mono hfin_c he_const
    rw [← lpNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ← lpNorm,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Measure.real, ← Measure.real,
      hvolB_real, Real.mul_rpow (by positivity) (pow_nonneg hh_pos.le _),
      ← Real.rpow_natCast h, ← Real.rpow_mul hh_pos.le] at hto
    have hvolU_rpow2 : (volume.real (U : Set V)) ^ ((r₂ : ℝ)⁻¹) ≤
        vol1_bar ^ ((r₂ : ℝ)⁻¹) * h ^ ((d : ℝ) * (r₂ : ℝ)⁻¹) :=
      (Real.rpow_le_rpow measureReal_nonneg hU_vol_le (by positivity)).trans_eq
        (by rw [Real.mul_rpow (pow_nonneg hh_pos.le _) hvol1b_pos.le, ← Real.rpow_natCast h,
          ← Real.rpow_mul hh_pos.le, mul_comm])
    refine hto.trans ((mul_le_mul_of_nonneg_right hvolU_rpow2
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hh_pos.le _))
        hlp_g_nn)).trans_eq ?_)
    simp only [C_avg]
    rw [show vol1_bar ^ (r₂ : ℝ)⁻¹ * h ^ ((d : ℝ) * (r₂ : ℝ)⁻¹) *
        (((θ / 2) ^ d * vol1) ^ (-(r₁ : ℝ)⁻¹) * h ^ ((d : ℝ) * -(r₁ : ℝ)⁻¹) *
          lpNorm g r₁ (volume.restrict (U : Set V))) =
        vol1_bar ^ (r₂ : ℝ)⁻¹ * ((θ / 2) ^ d * vol1) ^ (-(r₁ : ℝ)⁻¹) *
          (h ^ ((d : ℝ) * (r₂ : ℝ)⁻¹) * h ^ ((d : ℝ) * -(r₁ : ℝ)⁻¹)) *
          lpNorm g r₁ (volume.restrict (U : Set V)) by ring,
      ← Real.rpow_add hh_pos,
      show (d : ℝ) * (r₂ : ℝ)⁻¹ + (d : ℝ) * -(r₁ : ℝ)⁻¹ = -(d : ℝ) * δ by
        rw [← hδ_eq]; ring]
  have htri_lp : lpNorm g r₂ (volume.restrict (U : Set V)) ≤
      lpNorm (fun _ : V ↦ avg_B) r₂ (volume.restrict (U : Set V)) +
        lpNorm (fun x ↦ g x - avg_B) r₂ (volume.restrict (U : Set V)) := by
    conv_lhs => rw [hg_split]
    simp only [lpNorm]
    rw [← ENNReal.toReal_add hconst_fin.ne hsub_fin.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hconst_fin.ne, hsub_fin.ne⟩)
      (eLpNorm_add_le (by exact_mod_cast (hr₁.trans hr₁₂)))
  have hN0 : 0 ≤ h ^ (-(d : ℝ) * δ) * lpNorm g r₁ (volume.restrict (U : Set V)) :=
    mul_nonneg (Real.rpow_nonneg hh_pos.le _) hlp_g_nn
  have hN1 : 0 ≤ h ^ (1 - (d : ℝ) * δ) * lpNorm (fderiv ℝ g) r₁ (volume.restrict (U : Set V)) :=
    mul_nonneg (Real.rpow_nonneg hh_pos.le _) hlp_fd_nn
  refine (htri_lp.trans (add_le_add hlp_const hlp_sub)).trans ?_
  have hCavg_nn : 0 ≤ C_avg := mul_nonneg (Real.rpow_nonneg hvol1b_pos.le _)
    (Real.rpow_nonneg (by positivity) _)
  have hCcr_nn : 0 ≤ C_cone * C_riesz := by positivity
  simp only [C_tot]; nlinarith

/-- One higher-order Sobolev ladder step `Wkp volume U r₁ (m + 1) →L[ℝ] Wkp volume U r₂ m`
preserving values a.e. and multiplying the `h_U`-weighted Sobolev sum by at most `C`. -/
private theorem exists_wkp_step_of_chunky {θ : ℝ} (hθ : 0 < θ) (hd_pos : 0 < finrank ℝ V)
    {r₁ r₂ : ℝ≥0} [Fact (1 ≤ (r₁ : ℝ≥0∞))] [Fact (1 ≤ (r₂ : ℝ≥0∞))]
    (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hδ_lt : (r₁ : ℝ)⁻¹ - (r₂ : ℝ)⁻¹ < (finrank ℝ V : ℝ)⁻¹) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∃ T : Wkp volume U (r₁ : ℝ≥0∞) (m + 1) →L[ℝ] Wkp volume U (r₂ : ℝ≥0∞) m,
        (∀ v, Wkp.value m (T v) =ᵐ[volume.restrict (U : Set V)] Wkp.value (m + 1) v) ∧
        (∀ v, ∑ t ∈ Finset.range (m + 1),
            (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) / (r₂ : ℝ)) *
              wkpSeminorm t (T v) ≤
          C * ∑ t ∈ Finset.range (m + 2),
            (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) / (r₁ : ℝ)) *
              wkpSeminorm t v) := by
  set d := finrank ℝ V
  set δ : ℝ := (r₁ : ℝ)⁻¹ - (r₂ : ℝ)⁻¹
  obtain ⟨C₀, hC₀_pos, hstep_real⟩ :=
    lpNorm_le_of_contDiffOn_chunky_step (V := V) (F := ℝ) hθ hd_pos hr₁ hr₁₂ rfl hδ_lt
  choose Ct hCt_pos hstep_t using fun t : ℕ ↦
    lpNorm_le_of_contDiffOn_chunky_step (V := V) (F := V [×t]→L[ℝ] ℝ) hθ hd_pos hr₁ hr₁₂ rfl hδ_lt
  let C_max : ℝ := C₀ + ∑ t ∈ Finset.range (m + 1), Ct t
  have hCmax_pos : 0 < C_max := by
    have : 0 ≤ ∑ t ∈ Finset.range (m + 1), Ct t := Finset.sum_nonneg fun t _ ↦ (hCt_pos t).le
    linarith
  refine ⟨2 * C_max, by positivity, fun U hU ↦ ?_⟩
  set h := diam (U : Set V)
  have hh_pos : 0 < h := hU.diam_pos hd_pos
  let B_U : ℝ := C₀ * (h ^ (-(d : ℝ) * δ) + h ^ (1 - (d : ℝ) * δ))
  have hBU_pos : 0 < B_U := by positivity
  have hw1p_bound : ∀ w : W1p volume U (r₁ : ℝ≥0∞),
      eLpNorm (W1p.value w) (r₂ : ℝ≥0∞) (volume.restrict (U : Set V)) ≤
        Real.toNNReal B_U * ‖w‖ₑ := by
    intro w
    let w1 : Wkp volume U (r₁ : ℝ≥0∞) 1 := w
    obtain ⟨v_seq, f_seq, hf_cd, hfv_ae, hv_tend⟩ :=
      Wkp.exists_contDiffOn_approximation (ENNReal.coe_ne_top : (r₁ : ℝ≥0∞) ≠ ∞) 1 w1
    have hval_tend : Tendsto (fun n ↦ Wkp.value 1 (v_seq n)) atTop (𝓝 (Wkp.value 1 w1)) := by
      simp_rw [← Wkp.valueL_apply]
      exact ((Wkp.valueL 1).continuous.tendsto w1).comp hv_tend
    obtain ⟨ns, hmono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
    have hlim_enorm : ∀ᵐ x ∂volume.restrict (U : Set V),
        Tendsto (fun k ↦ ‖f_seq (ns k) x‖ₑ) atTop (𝓝 ‖W1p.value w x‖ₑ) := by
      filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hfv_ae (ns k)] with x hx hfx
      have hx' : Tendsto (fun k ↦ f_seq (ns k) x) atTop (𝓝 (W1p.value w x)) := by
        have hw_eq : Wkp.value 1 w1 = W1p.value w := Wkp.value_one w
        rw [← hw_eq]; exact hx.congr fun k ↦ hfx k
      exact continuous_eNorm.continuousAt.tendsto.comp hx'
    have hf_meas : ∀ k, AEMeasurable (fun x ↦ ‖f_seq (ns k) x‖ₑ) (volume.restrict (U : Set V)) :=
      fun k ↦ ((hf_cd (ns k)).continuousOn.aestronglyMeasurable U.isOpen.measurableSet).eNorm
    have h_each : ∀ k, eLpNorm (fun x ↦ ‖f_seq (ns k) x‖ₑ) (r₂ : ℝ≥0∞)
        (volume.restrict (U : Set V)) ≤ ENNReal.ofReal (B_U * ‖v_seq (ns k)‖) := by
      intro k
      obtain ⟨hm0, hm1, hlp0, hlp1⟩ :=
        memLp_and_lpNorm_of_contDiffOn_w1p (hf_cd (ns k)) (hfv_ae (ns k))
      obtain ⟨hmem_r₂, hlp_le⟩ := hstep_real U hU ((hf_cd (ns k)).of_le (by simp)) hm0 hm1
      have hlp_tot : lpNorm (f_seq (ns k)) r₂ (volume.restrict (U : Set V)) ≤
          B_U * ‖v_seq (ns k)‖ := by
        rw [hlp0, hlp1] at hlp_le
        refine (hlp_le.trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (wkpSeminorm_le_norm 0 _) (Real.rpow_nonneg hh_pos.le _))
          (mul_le_mul_of_nonneg_left (wkpSeminorm_le_norm 1 _) (Real.rpow_nonneg hh_pos.le _)))
          hC₀_pos.le)).trans_eq (by simp only [B_U]; ring)
      rw [eLpNorm_eNorm _ hmem_r₂.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal hmem_r₂.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hlp_tot
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        eLpNorm (W1p.value w) (r₂ : ℝ≥0∞) (volume.restrict (U : Set V)) ≤
          ENNReal.ofReal (B_U * ‖w‖ + ε) := fun ε hε ↦ by
      have hnorm_tend : Tendsto (fun k ↦ B_U * ‖v_seq (ns k)‖) atTop (𝓝 (B_U * ‖w‖)) :=
        tendsto_const_nhds.mul ((continuous_norm.tendsto w1).comp
          (hv_tend.comp hmono.tendsto_atTop))
      have hev : ∀ᶠ k in atTop,
          eLpNorm (fun x ↦ ‖f_seq (ns k) x‖ₑ) (r₂ : ℝ≥0∞) (volume.restrict (U : Set V)) ≤
            ENNReal.ofReal (B_U * ‖w‖ + ε) := by
        filter_upwards [hnorm_tend.eventually
          (Iio_mem_nhds (by linarith : B_U * ‖w‖ < B_U * ‖w‖ + ε))] with k hk
        exact (h_each k).trans (ENNReal.ofReal_le_ofReal hk.le)
      have hfatou := TauCeti.eLpNorm_ennreal_le_of_ae_tendsto hf_meas hlim_enorm hev.frequently
      rwa [eLpNorm_eNorm _ (Lp.aestronglyMeasurable (W1p.value w))] at hfatou
    have hlim0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (B_U * ‖w‖ + 1 / ((j : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal (B_U * ‖w‖ + 0))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have hle_lim := ge_of_tendsto hlim0 (Eventually.of_forall fun j ↦
      hfor_eps (1 / ((j : ℝ) + 1)) (Nat.one_div_pos_of_nat))
    have hnorm_w : ENNReal.ofReal ‖w‖ = ‖w‖ₑ := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)
    rwa [add_zero, ENNReal.ofReal_mul hBU_pos.le, hnorm_w] at hle_lim
  obtain ⟨S, hS⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl ⟨_, hw1p_bound⟩
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S hS m
  refine ⟨T, hT, fun v ↦ ?_⟩
  have hsemi_step : ∀ t ∈ Finset.range (m + 1),
      wkpSeminorm t (T v) ≤ C_max * (h ^ (-(d : ℝ) * δ) * wkpSeminorm t v +
        h ^ (1 - (d : ℝ) * δ) * wkpSeminorm (t + 1) v) := by
    intro t ht_mem
    have ht_le : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
    obtain ⟨v_seq, f_seq, hf_cd, hfv_ae, hv_tend⟩ :=
      Wkp.exists_contDiffOn_approximation (ENNReal.coe_ne_top : (r₁ : ℝ≥0∞) ≠ ∞) (m + 1) v
    refine le_of_tendsto_of_tendsto'
      (((continuous_wkpSeminorm t m).tendsto (T v)).comp ((T.continuous.tendsto v).comp hv_tend))
      (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (((continuous_wkpSeminorm t (m + 1)).tendsto v).comp hv_tend)).add
          (tendsto_const_nhds.mul
            (((continuous_wkpSeminorm (t + 1) (m + 1)).tendsto v).comp hv_tend))))
      fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hTv_ae : (Wkp.value m (T (v_seq n)) : V → ℝ) =ᵐ[volume.restrict (U : Set V)] f_seq n :=
      (hT (v_seq n)).trans (hfv_ae n)
    rw [wkpSeminorm_eq_lpNorm_of_contDiffOn ht_le ((hf_cd n).of_le (by simp)) hTv_ae,
      wkpSeminorm_eq_lpNorm_of_contDiffOn (by omega) ((hf_cd n).of_le (by simp)) (hfv_ae n),
      wkpSeminorm_eq_lpNorm_of_contDiffOn (by omega) ((hf_cd n).of_le (by simp)) (hfv_ae n)]
    set g_t : V → V [×t]→L[ℝ] ℝ := iteratedFDeriv ℝ t (f_seq n)
    have hgt_cd : ContDiffOn ℝ 1 g_t (U : Set V) := fun x hx ↦
      (((hf_cd n).contDiffAt (U.isOpen.mem_nhds hx)).iteratedFDeriv_right
        (m := (1 : ℕ)) (by simp)).contDiffWithinAt
    have hgt_mem := Wkp.memLp_iteratedFDeriv_of_contDiffOn (m + 1) (v_seq n)
      ((hf_cd n).of_le (by simp)) (hfv_ae n) t (by omega)
    have hfd_norm : ∀ x : V, ‖fderiv ℝ g_t x‖ = ‖iteratedFDeriv ℝ (t + 1) (f_seq n) x‖ := fun x ↦ by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hfd_mem := (Wkp.memLp_iteratedFDeriv_of_contDiffOn (m + 1) (v_seq n)
      ((hf_cd n).of_le (by simp)) (hfv_ae n) (t + 1) (by omega)).congr_norm
      ((hgt_cd.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).aestronglyMeasurable
        U.isOpen.measurableSet) (.of_forall fun x ↦ (hfd_norm x).symm)
    obtain ⟨-, hlp_bound⟩ := hstep_t t U hU hgt_cd hgt_mem hfd_mem
    have hlp_fd_eq : lpNorm (fderiv ℝ g_t) r₁ (volume.restrict (U : Set V)) =
        lpNorm (iteratedFDeriv ℝ (t + 1) (f_seq n)) r₁ (volume.restrict (U : Set V)) := by
      simp only [lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae hfd_mem.aestronglyMeasurable
        ((ContinuousOn.continuousOn_iteratedFDeriv (hf_cd n) U.isOpen
          (by simp)).aestronglyMeasurable U.isOpen.measurableSet) (.of_forall hfd_norm)
    rw [hlp_fd_eq] at hlp_bound
    have hCt_le : Ct t ≤ C_max := by
      have := Finset.single_le_sum (fun i _ ↦ (hCt_pos i).le) ht_mem
      simp only [C_max]; linarith
    refine hlp_bound.trans (mul_le_mul_of_nonneg_right hCt_le ?_)
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hh_pos.le _)
      (by rw [lpNorm]; exact ENNReal.toReal_nonneg))
      (mul_nonneg (Real.rpow_nonneg hh_pos.le _) (by rw [lpNorm]; exact ENNReal.toReal_nonneg))
  have hterm : ∀ t ∈ Finset.range (m + 1),
      h ^ ((t : ℝ) - (d : ℝ) / (r₂ : ℝ)) * wkpSeminorm t (T v) ≤
        C_max * (h ^ ((t : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm t v +
          h ^ (((t + 1 : ℕ) : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm (t + 1) v) := fun t ht_mem ↦ by
    refine (mul_le_mul_of_nonneg_left (hsemi_step t ht_mem)
      (Real.rpow_nonneg hh_pos.le _)).trans_eq ?_
    have hexp0 : ((t : ℝ) - (d : ℝ) / (r₂ : ℝ)) + (-(d : ℝ) * δ) =
        (t : ℝ) - (d : ℝ) / (r₁ : ℝ) := by simp only [δ, div_eq_mul_inv]; ring
    have hexp1 : ((t : ℝ) - (d : ℝ) / (r₂ : ℝ)) + (1 - (d : ℝ) * δ) =
        ((t + 1 : ℕ) : ℝ) - (d : ℝ) / (r₁ : ℝ) := by
      push_cast; simp only [δ, div_eq_mul_inv]; ring
    calc h ^ ((t : ℝ) - (d : ℝ) / (r₂ : ℝ)) *
          (C_max * (h ^ (-(d : ℝ) * δ) * wkpSeminorm t v +
            h ^ (1 - (d : ℝ) * δ) * wkpSeminorm (t + 1) v))
        = C_max * ((h ^ ((t : ℝ) - (d : ℝ) / (r₂ : ℝ)) * h ^ (-(d : ℝ) * δ)) * wkpSeminorm t v +
            (h ^ ((t : ℝ) - (d : ℝ) / (r₂ : ℝ)) * h ^ (1 - (d : ℝ) * δ)) *
              wkpSeminorm (t + 1) v) := by ring
      _ = C_max * (h ^ ((t : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm t v +
            h ^ (((t + 1 : ℕ) : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm (t + 1) v) := by
          rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos, hexp0, hexp1]
  have hnn : ∀ i : ℕ, 0 ≤ h ^ ((i : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm i v := fun i ↦
    mul_nonneg (Real.rpow_nonneg hh_pos.le _) (wkpSeminorm_nonneg i v)
  have hsum1 : ∑ t ∈ Finset.range (m + 1),
      h ^ ((t : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm t v ≤
      ∑ t ∈ Finset.range (m + 2), h ^ ((t : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm t v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ hnn i
  have hsum2 : ∑ t ∈ Finset.range (m + 1),
      h ^ (((t + 1 : ℕ) : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm (t + 1) v ≤
      ∑ t ∈ Finset.range (m + 2), h ^ ((t : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm t v := by
    rw [Finset.sum_range_succ' (fun k ↦ h ^ ((k : ℝ) - (d : ℝ) / (r₁ : ℝ)) * wkpSeminorm k v)
      (m + 1)]
    exact le_add_of_nonneg_right (hnn 0)
  have hstep_sum := (Finset.sum_le_sum hterm).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib])
  nlinarith

/-- Higher-order supercritical Morrey continuous extension for finite `p` (`1 ≤ p < ∞`,
`1 ≤ finrank ℝ V < s * p`), proved by iterating `s - 1` Riesz potential ladder steps down to
`W^{1, s p}(U)`. -/
private theorem exists_continuousMap_morrey_finite_of_chunky {θ : ℝ} (hθ : 0 < θ)
    (hd_pos : 0 < finrank ℝ V) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (s : ℕ)
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ (u : Wkp volume U p s),
        ∃ g : C(closure (U : Set V), ℝ),
          (∀ᵐ x ∂volume, ∀ hx : x ∈ U, g ⟨x, subset_closure hx⟩ = Wkp.value s u x) ∧
          ∀ z : closure (U : Set V),
            |g z| ≤ C * ∑ t ∈ Finset.range (s + 1),
              (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
                wkpSeminorm t u := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀, s = k₀ + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun hs0 ↦ by subst hs0; simp at hp
  set d := finrank ℝ V
  set p_nn : ℝ≥0 := p.toNNReal
  have hp_coe : (p_nn : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hp1 : (1 : ℝ≥0) ≤ p_nn := by
    have : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (p_nn : ℝ≥0∞) := by simpa [hp_coe] using (Fact.out : 1 ≤ p)
    exact ENNReal.coe_le_coe.mp this
  set q_end : ℝ≥0 := (k₀ + 1 : ℕ) * p_nn
  have hq_end_gt : (d : ℝ≥0) < q_end := by
    have hp' : ((d : ℝ≥0) : ℝ≥0∞) < (q_end : ℝ≥0∞) := by
      simpa [q_end, hp_coe] using hp
    exact ENNReal.coe_lt_coe.mp hp'
  have hq_end_pos : (0 : ℝ) < q_end :=
    (Nat.cast_pos.mpr hd_pos).trans (by exact_mod_cast hq_end_gt)
  let qStep : ℕ → ℝ≥0 := fun m ↦ q_end / (m + 1 : ℕ)
  have hqStep_ge1 : ∀ m ≤ k₀, 1 ≤ qStep m := fun m hm ↦ by
    simp only [qStep, q_end]
    calc (1 : ℝ≥0) ≤ p_nn := hp1
      _ = ((k₀ + 1 : ℕ) : ℝ≥0) * p_nn / ((k₀ + 1 : ℕ) : ℝ≥0) :=
          (mul_div_cancel_left₀ _ (by positivity)).symm
      _ ≤ ((k₀ + 1 : ℕ) : ℝ≥0) * p_nn / ((m + 1 : ℕ) : ℝ≥0) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hm)
  -- Forward induction on `m ≤ k₀` parameterized by `p_ext = (qStep m : ℝ≥0∞)` to avoid casts
  have hind : ∀ m ≤ k₀, ∃ C_m : ℝ, 0 < C_m ∧
      ∀ {p_ext : ℝ≥0∞} [Fact (1 ≤ p_ext)], p_ext = (qStep m : ℝ≥0∞) →
        ∀ (U : Opens V), IsChunkyStarShaped θ U → ∀ (v : Wkp volume U p_ext (m + 1)),
          ∃ g : C(closure (U : Set V), ℝ),
            (∀ᵐ x ∂volume, ∀ hx : x ∈ U, g ⟨x, subset_closure hx⟩ = Wkp.value (m + 1) v x) ∧
            ∀ z : closure (U : Set V),
              |g z| ≤ C_m * ∑ t ∈ Finset.range (m + 2),
                (diam (U : Set V)) ^ ((t : ℝ) - (d : ℝ) / (qStep m : ℝ)) * wkpSeminorm t v := by
    intro m
    induction m with
    | zero =>
      intro hm
      let _ : Fact (1 ≤ (qStep 0 : ℝ≥0∞)) := ⟨by exact_mod_cast hqStep_ge1 0 hm⟩
      have hq0_gt : (d : ℝ≥0) < qStep 0 := by simpa [qStep] using hq_end_gt
      obtain ⟨C₀, hC₀, hmor0⟩ :=
        exists_continuousMap_morrey_order_one_of_chunky (V := V) hθ hd_pos hq0_gt
      refine ⟨C₀, hC₀, fun {p_ext} _ hp_eq U hU v ↦ ?_⟩
      subst hp_eq
      obtain ⟨g, hgae, hgb⟩ := hmor0 U hU v
      refine ⟨g, hgae, fun z ↦ (hgb z).trans_eq ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      push_cast; dsimp only [d]; rw [zero_sub, neg_div]
    | succ m ih =>
      intro hm
      have hm' : m ≤ k₀ := by omega
      let _ : Fact (1 ≤ (qStep m : ℝ≥0∞)) := ⟨by exact_mod_cast hqStep_ge1 m hm'⟩
      let _ : Fact (1 ≤ (qStep (m + 1) : ℝ≥0∞)) := ⟨by exact_mod_cast hqStep_ge1 (m + 1) hm⟩
      obtain ⟨C_m, hC_m, hmor_m⟩ := ih hm'
      have hr₁₂ : qStep (m + 1) ≤ qStep m :=
        div_le_div_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ q_end) (by positivity)
          (by exact_mod_cast Nat.le_succ (m + 1))
      have hδ_lt : (qStep (m + 1) : ℝ)⁻¹ - (qStep m : ℝ)⁻¹ < (d : ℝ)⁻¹ := by
        have hdiff : (qStep (m + 1) : ℝ)⁻¹ - (qStep m : ℝ)⁻¹ = (q_end : ℝ)⁻¹ := by
          simp only [qStep, NNReal.coe_div, NNReal.coe_natCast]
          field_simp [hq_end_pos.ne']; push_cast; ring
        rw [hdiff]
        exact inv_strictAnti₀ (Nat.cast_pos.mpr hd_pos) (by exact_mod_cast hq_end_gt)
      obtain ⟨C_s, hC_s, hstep⟩ :=
        exists_wkp_step_of_chunky (V := V) hθ hd_pos (hqStep_ge1 (m + 1) hm) hr₁₂ hδ_lt (m + 1)
      refine ⟨C_m * C_s, mul_pos hC_m hC_s, fun {p_ext} _ hp_eq U hU v ↦ ?_⟩
      subst hp_eq
      obtain ⟨T, hTae, hTbound⟩ := hstep U hU
      obtain ⟨g, hgae, hgb⟩ := hmor_m rfl U hU (T v)
      refine ⟨g, ?_, fun z ↦ ?_⟩
      · filter_upwards [hgae,
          (ae_restrict_iff' U.isOpen.measurableSet).mp (hTae v)] with x hx₁ hx₂ hxU
        rw [hx₁ hxU, hx₂ hxU]
      · exact (hgb z).trans ((mul_le_mul_of_nonneg_left (hTbound v) hC_m.le).trans_eq (by ring))
  have hqk_nn : qStep k₀ = p_nn := by
    simp only [qStep, q_end]; exact mul_div_cancel_left₀ p_nn (by positivity)
  have hqk : (qStep k₀ : ℝ≥0∞) = p := by rw [hqk_nn, hp_coe]
  obtain ⟨C_k, hC_k, hmor_k⟩ := hind k₀ le_rfl
  refine ⟨C_k, hC_k, fun U hU u ↦ ?_⟩
  obtain ⟨g, hgae, hgb⟩ := hmor_k hqk.symm U hU u
  refine ⟨g, hgae, fun z ↦ (hgb z).trans_eq ?_⟩
  have hinv : (qStep k₀ : ℝ)⁻¹ = (p⁻¹).toReal := by
    rw [hqk_nn, ENNReal.toReal_inv, ← hp_coe, ENNReal.coe_toReal]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [div_eq_mul_inv, hinv]

end SobolevLadder

/-! ### Section 4: Full Range (`d ≥ 0`, `1 ≤ p ≤ ∞`), `morreyClosureScalar`, and API -/

section MorreyClosureScalar

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Full-range Morrey continuous extension across `1 ≤ p ≤ ∞` and `finrank ℝ V ≥ 0`. -/
private theorem exists_continuousMap_morrey_of_chunky {θ : ℝ} (hθ : 0 < θ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) (hp : (finrank ℝ V : ℝ≥0∞) < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ (u : Wkp volume U p s),
        ∃ g : C(closure (U : Set V), ℝ),
          (∀ᵐ x ∂volume, ∀ hx : x ∈ U, g ⟨x, subset_closure hx⟩ = Wkp.value s u x) ∧
          ∀ z : closure (U : Set V),
            |g z| ≤ C * ∑ t ∈ Finset.range (s + 1),
              (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
                wkpSeminorm t u := by
  by_cases hd0 : finrank ℝ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hd0
    have : DiscreteTopology V := Subsingleton.discreteTopology
    have hv_pos : 0 < volume.real (univ : Set V) :=
      ENNReal.toReal_pos ((isOpen_univ.measure_pos volume univ_nonempty).ne')
        isCompact_univ.measure_lt_top.ne
    let C₀ : ℝ := max 1 ((volume.real (univ : Set V))⁻¹) + 1
    refine ⟨C₀, by positivity, fun U hU u ↦ ?_⟩
    have hUuniv : (U : Set V) = univ := Subsingleton.eq_univ_of_nonempty hU.nonempty
    let c_u : ℝ := Wkp.value s u 0
    refine ⟨ContinuousMap.const _ c_u, Eventually.of_forall fun x _ ↦ by
      change c_u = Wkp.value s u x; rw [Subsingleton.elim x 0], fun z ↦ ?_⟩
    change |c_u| ≤ _
    obtain ⟨u₁, hu₁_ae, hu₁_semi⟩ :=
      exists_wkp_of_exponent_le hU.isBounded (Fact.out : (1 : ℝ≥0∞) ≤ p) s u
    have hu₁_eq : Wkp.value s u₁ 0 = c_u := by
      have hae_vol := (ae_restrict_iff' U.isOpen.measurableSet).mp hu₁_ae
      rw [ae_eq_top_of_discreteTopology volume] at hae_vol
      exact (eventually_top.mp hae_vol) 0 (hUuniv ▸ mem_univ 0)
    have hl1_eq : wkpSeminorm 0 u₁ = |c_u| * volume.real (univ : Set V) := by
      rw [wkpSeminorm_zero_order, Lp.norm_def,
        show (Wkp.value s u₁ : V → ℝ) = fun _ ↦ c_u from
          funext fun x ↦ (congrArg (Wkp.value s u₁) (Subsingleton.elim x 0)).trans hu₁_eq,
        hUuniv, Measure.restrict_univ, eLpNorm_const' c_u one_ne_zero ENNReal.one_ne_top,
        Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
      simp [Measure.real]
    have hl1 : |c_u| * volume.real (univ : Set V) ≤
        (volume.real (univ : Set V)) ^ (1 - (p⁻¹).toReal) * wkpSeminorm 0 u := by
      have h0 := hu₁_semi 0 (Nat.zero_le s)
      rwa [hl1_eq, hUuniv, inv_one, ENNReal.toReal_one] at h0
    have hdiv : |c_u| ≤ (volume.real (univ : Set V)) ^ (-(p⁻¹).toReal) * wkpSeminorm 0 u := by
      refine ((le_div_iff₀ hv_pos).mpr hl1).trans_eq ?_
      rw [mul_div_right_comm]; congr 1; rw [← Real.rpow_sub_one hv_pos.ne']; congr 1; ring
    have hrpow_le : (volume.real (univ : Set V)) ^ (-(p⁻¹).toReal) ≤ C₀ := by
      have hp_inv1 : (p⁻¹).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr Fact.out)
      rw [Real.rpow_neg hv_pos.le, ← Real.inv_rpow hv_pos.le]
      have hbase := (Real.rpow_le_rpow (by positivity)
        (le_max_right 1 ((volume.real (univ : Set V))⁻¹)) ENNReal.toReal_nonneg).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hp_inv1)
      rw [Real.rpow_one] at hbase; simp only [C₀]; linarith
    have hcu_le : |c_u| ≤ C₀ * wkpSeminorm 0 u :=
      hdiv.trans (mul_le_mul_of_nonneg_right hrpow_le (wkpSeminorm_nonneg 0 u))
    let f_term : ℕ → ℝ := fun t ↦
      (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) * wkpSeminorm t u
    have hterm0 : wkpSeminorm 0 u ≤ ∑ t ∈ Finset.range (s + 1), f_term t := by
      rw [show wkpSeminorm 0 u = f_term 0 by simp [f_term, hd0]]
      refine Finset.single_le_sum (f := f_term) (fun t _ ↦ ?_)
        (Finset.mem_range.mpr (Nat.succ_pos s))
      simp only [f_term, hd0, Nat.cast_zero, zero_mul, sub_zero]
      exact mul_nonneg (Real.rpow_nonneg diam_nonneg _) (wkpSeminorm_nonneg t u)
    exact hcu_le.trans (mul_le_mul_of_nonneg_left hterm0 (by positivity))
  · have hd_pos : 0 < finrank ℝ V := Nat.pos_of_ne_zero hd0
    set d := finrank ℝ V
    by_cases hp_top : p = ∞
    · subst hp_top
      have hs_ge1 : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 ↦ by subst hs0; simp at hp
      let q₀ : ℝ≥0 := (d + 1 : ℕ)
      let _ : Fact (1 ≤ (q₀ : ℝ≥0∞)) := ⟨by simp [q₀]⟩
      have hq₀_gt : (finrank ℝ V : ℝ≥0∞) < s * (q₀ : ℝ≥0∞) := by
        have : (d : ℝ≥0) < (s : ℝ≥0) * q₀ := calc
          (d : ℝ≥0) < (d + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self d
          _ = 1 * q₀ := (one_mul _).symm
          _ ≤ (s : ℝ≥0) * q₀ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hs_ge1) (by positivity)
        exact_mod_cast this
      obtain ⟨C₀, hC₀, hfin_morrey⟩ :=
        exists_continuousMap_morrey_finite_of_chunky (V := V) hθ hd_pos ENNReal.coe_ne_top s hq₀_gt
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
      set vol1_bar := volume.real (closedBall (0 : V) 1)
      have hvol1b_pos : 0 < vol1_bar := Metric.measureReal_closedBall_pos volume 0 one_pos
      let C_inf : ℝ := C₀ * vol1_bar ^ ((q₀ : ℝ)⁻¹)
      refine ⟨C_inf, by positivity, fun U hU u ↦ ?_⟩
      set h := diam (U : Set V)
      have hh_pos : 0 < h := hU.diam_pos hd_pos
      obtain ⟨u₀, hu₀_ae, hu₀_semi⟩ :=
        exists_wkp_of_exponent_le hU.isBounded (le_top : (q₀ : ℝ≥0∞) ≤ ∞) s u
      obtain ⟨g, hgae, hgb⟩ := hfin_morrey U hU u₀
      refine ⟨g, ?_, fun z ↦ ?_⟩
      · filter_upwards [hgae,
          (ae_restrict_iff' U.isOpen.measurableSet).mp hu₀_ae] with x hx₁ hx₂ hxU
        rw [hx₁ hxU, hx₂ hxU]
      · have hinv : ((q₀ : ℝ≥0∞)⁻¹).toReal = (q₀ : ℝ)⁻¹ := by
          rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
        have hvol_rpow : (volume.real (U : Set V)) ^ (((q₀ : ℝ≥0∞)⁻¹).toReal) ≤
            vol1_bar ^ ((q₀ : ℝ)⁻¹) * h ^ ((d : ℝ) * (q₀ : ℝ)⁻¹) := by
          rw [hinv]
          exact (Real.rpow_le_rpow measureReal_nonneg (measureReal_chunky_le hU hd_pos)
            (by positivity)).trans_eq
            (by rw [Real.mul_rpow (pow_nonneg hh_pos.le _) hvol1b_pos.le, ← Real.rpow_natCast h,
              ← Real.rpow_mul hh_pos.le, mul_comm])
        calc |g z|
            ≤ C₀ * ∑ t ∈ Finset.range (s + 1),
                h ^ ((t : ℝ) - (d : ℝ) * (q₀ : ℝ)⁻¹) * wkpSeminorm t u₀ := by
              simpa only [hinv] using hgb z
          _ ≤ C₀ * ∑ t ∈ Finset.range (s + 1),
                h ^ ((t : ℝ) - (d : ℝ) * (q₀ : ℝ)⁻¹) *
                  (vol1_bar ^ ((q₀ : ℝ)⁻¹) * h ^ ((d : ℝ) * (q₀ : ℝ)⁻¹) * wkpSeminorm t u) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) hC₀.le
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh_pos.le _)
              have hst := hu₀_semi t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
              rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at hst
              exact hst.trans (mul_le_mul_of_nonneg_right hvol_rpow (wkpSeminorm_nonneg t u))
          _ = C_inf * ∑ t ∈ Finset.range (s + 1),
                h ^ ((t : ℝ) - (d : ℝ) * ((∞ : ℝ≥0∞)⁻¹).toReal) * wkpSeminorm t u := by
              simp only [C_inf, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero]
              rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [show h ^ ((t : ℝ) - (d : ℝ) * (q₀ : ℝ)⁻¹) *
                  (vol1_bar ^ (q₀ : ℝ)⁻¹ * h ^ ((d : ℝ) * (q₀ : ℝ)⁻¹) * wkpSeminorm t u) =
                  vol1_bar ^ (q₀ : ℝ)⁻¹ *
                    ((h ^ ((t : ℝ) - (d : ℝ) * (q₀ : ℝ)⁻¹) * h ^ ((d : ℝ) * (q₀ : ℝ)⁻¹)) *
                      wkpSeminorm t u) by ring,
                ← Real.rpow_add hh_pos, sub_add_cancel]
    · exact exists_continuousMap_morrey_finite_of_chunky (V := V) hθ hd_pos hp_top s hp

/-- **Supercritical Morrey continuous extension (`morreyClosureScalar`)**:
for any chunky star-shaped domain `U` (`IsChunkyStarShaped θ U`), `1 ≤ p ≤ ∞`, and `s ≤ n_ord` with
`(finrank ℝ V : ℝ≥0∞) < s * p`, maps every `u ∈ W^{n_ord, p}(U)` continuously and linearly to its
unique continuous representative on `closure U`. -/
def morreyClosureScalar {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) :
    Wkp volume U p n_ord →L[ℝ] C(closure (U : Set V), ℝ) := by
  have : CompactSpace (closure (U : Set V)) :=
    isCompact_iff_compactSpace.mp hU.isBounded.isCompact_closure
  let hmor := exists_continuousMap_morrey_of_chunky (V := V) hU.theta_pos p s hp
  let C : ℝ := Classical.choose hmor
  have hC_spec := Classical.choose_spec hmor
  let toFunS : Wkp volume U p s → C(closure (U : Set V), ℝ) :=
    fun v ↦ Classical.choose (hC_spec.2 U hU v)
  have hspecS : ∀ v,
      (∀ᵐ x ∂volume, ∀ hx : x ∈ U, (toFunS v) ⟨x, subset_closure hx⟩ = Wkp.value s v x) ∧
      ∀ z : closure (U : Set V), |toFunS v z| ≤ C * ∑ t ∈ Finset.range (s + 1),
        (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) * wkpSeminorm t v :=
    fun v ↦ Classical.choose_spec (hC_spec.2 U hU v)
  let linS : Wkp volume U p s →ₗ[ℝ] C(closure (U : Set V), ℝ) :=
    { toFun := toFunS
      map_add' := fun v₁ v₂ ↦ by
        refine ContinuousMap.coe_injective (IsOpen.ext_closure_of_ae_eq (μ := (volume : Measure V))
          U.isOpen (toFunS (v₁ + v₂)).continuous ((toFunS v₁ + toFunS v₂).continuous) ?_)
        have hadd := (ae_restrict_iff' U.isOpen.measurableSet).mp
          (Lp.coeFn_add (Wkp.value s v₁) (Wkp.value s v₂))
        filter_upwards [(hspecS (v₁ + v₂)).1, (hspecS v₁).1, (hspecS v₂).1, hadd]
          with x h12 h1 h2 ha hxU
        rw [h12 hxU, Wkp.value_add, ha hxU, Pi.add_apply, ← h1 hxU, ← h2 hxU]; rfl
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply]
        refine ContinuousMap.coe_injective (IsOpen.ext_closure_of_ae_eq (μ := (volume : Measure V))
          U.isOpen (toFunS (c • v)).continuous ((c • toFunS v).continuous) ?_)
        have hsmul := (ae_restrict_iff' U.isOpen.measurableSet).mp
          (Lp.coeFn_smul c (Wkp.value s v))
        filter_upwards [(hspecS (c • v)).1, (hspecS v).1, hsmul] with x hcv hv hs hxU
        rw [hcv hxU, Wkp.value_smul, hs hxU, Pi.smul_apply, ← hv hxU]; rfl }
  let K_op : ℝ := C * ∑ t ∈ Finset.range (s + 1),
    (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal)
  have hK_nn : 0 ≤ K_op := mul_nonneg hC_spec.1.le
    (Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg diam_nonneg _)
  let clmS : Wkp volume U p s →L[ℝ] C(closure (U : Set V), ℝ) :=
    linS.mkContinuous K_op fun v ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg hK_nn (norm_nonneg v))).mpr fun z ↦ ?_
      rw [Real.norm_eq_abs]
      refine ((hspecS v).2 z).trans ?_
      simp only [K_op, mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (wkpSeminorm_le_norm t v) (Real.rpow_nonneg diam_nonneg _))
        hC_spec.1.le
  exact clmS.comp (wkpDropOrderL U p s n_ord hsn)

/-- Almost-everywhere agreement of `morreyClosureScalar hU hp hsn u` with `Wkp.value n_ord u` on
`U` (for ambient Lebesgue measure `volume`). -/
theorem morreyClosureScalar_ae {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) (u : Wkp volume U p n_ord) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ U,
      morreyClosureScalar hU hp hsn u ⟨x, subset_closure hx⟩ = Wkp.value n_ord u x := by
  let hmor := exists_continuousMap_morrey_of_chunky (V := V) hU.theta_pos p s hp
  have hspec := (Classical.choose_spec
    ((Classical.choose_spec hmor).2 U hU (wkpDropOrderL U p s n_ord hsn u))).1
  filter_upwards [hspec] with x hx hxU
  simpa only [morreyClosureScalar, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, value_wkpDropOrderL] using hx hxU

/-- Almost-everywhere agreement of `morreyClosureScalar hU hp hsn u` (extended by `0` outside
`closure U`) with `Wkp.value n_ord u` under `volume.restrict (U : Set V)`. -/
theorem morreyClosureScalar_ae_restrict {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) (u : Wkp volume U p n_ord) :
    (fun x : V ↦ @dite _ _ (Classical.propDecidable _)
      (fun hx : x ∈ closure (U : Set V) ↦ morreyClosureScalar hU hp hsn u ⟨x, hx⟩)
      (fun _ ↦ 0)) =ᵐ[volume.restrict (U : Set V)] Wkp.value n_ord u := by
  refine (ae_restrict_iff' U.isOpen.measurableSet).mpr ?_
  filter_upwards [morreyClosureScalar_ae hU hp hsn u] with x hx hxU
  rw [dite_eq_left (subset_closure hxU)]
  exact hx hxU

/-- **Uniqueness of `morreyClosureScalar`**: any `g : C(closure (U : Set V), ℝ)` agreeing with
`Wkp.value n_ord u` almost everywhere on `U` equals `morreyClosureScalar hU hp hsn u`. -/
theorem eq_morreyClosureScalar_of_ae_eq {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) {u : Wkp volume U p n_ord}
    {g : C(closure (U : Set V), ℝ)}
    (hg : ∀ᵐ x ∂volume, ∀ hx : x ∈ U, g ⟨x, subset_closure hx⟩ = Wkp.value n_ord u x) :
    g = morreyClosureScalar hU hp hsn u := by
  refine ContinuousMap.coe_injective
    (IsOpen.ext_closure_of_ae_eq (μ := (volume : Measure V)) U.isOpen g.continuous
      (morreyClosureScalar hU hp hsn u).continuous ?_)
  filter_upwards [hg, morreyClosureScalar_ae hU hp hsn u] with x hx₁ hx₂ hxU
  rw [hx₁ hxU, hx₂ hxU]

/-- Restricted-measure variant of `eq_morreyClosureScalar_of_ae_eq`. -/
theorem eq_morreyClosureScalar_of_ae_restrict {θ : ℝ} {U : Opens V} (hU : IsChunkyStarShaped θ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) {u : Wkp volume U p n_ord}
    {g : C(closure (U : Set V), ℝ)}
    (hg : (fun x : V ↦ @dite _ _ (Classical.propDecidable _)
      (fun hx : x ∈ closure (U : Set V) ↦ g ⟨x, hx⟩) (fun _ ↦ 0))
        =ᵐ[volume.restrict (U : Set V)] Wkp.value n_ord u) :
    g = morreyClosureScalar hU hp hsn u := by
  refine eq_morreyClosureScalar_of_ae_eq hU hp hsn ?_
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp hg] with x hx hxU
  simpa only [dite_eq_left (subset_closure hxU)] using hx hxU

/-- **Exact pointwise compatibility with functions continuous up to `closure U`**:
if `f : V → ℝ` is continuous on `closure U` and represents `Wkp.value n_ord u` a.e. on `U`, then
`morreyClosureScalar hU hp hsn u` coincides with `f` at every point of `closure U`. -/
theorem morreyClosureScalar_eq_of_continuousOn {θ : ℝ} {U : Opens V}
    (hU : IsChunkyStarShaped θ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) {u : Wkp volume U p n_ord}
    {f : V → ℝ} (hf : ContinuousOn f (closure (U : Set V)))
    (hu : (Wkp.value n_ord u : V → ℝ) =ᵐ[volume.restrict (U : Set V)] f)
    (z : closure (U : Set V)) :
    morreyClosureScalar hU hp hsn u z = f z.1 := by
  let g : C(closure (U : Set V), ℝ) :=
    ⟨(closure (U : Set V)).domRestrict f, hf.domRestrict⟩
  have hg : g = morreyClosureScalar hU hp hsn u := by
    refine eq_morreyClosureScalar_of_ae_eq hU hp hsn ?_
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp hu] with x hx hxU
    exact (hx hxU).symm
  exact (congrArg (fun φ : C(closure (U : Set V), ℝ) ↦ φ z) hg).symm

/-- `morreyClosureScalar` evaluates polynomial Sobolev functions `ofPolyScalar` identically at
every point of `closure U`. -/
@[simp, grind =]
theorem morreyClosureScalar_ofPolyScalar {θ : ℝ} {U : Opens V}
    (hU : IsChunkyStarShaped θ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s n_ord r : ℕ}
    (hp : (finrank ℝ V : ℝ≥0∞) < s * p) (hsn : s ≤ n_ord) (q : polyScalar V r)
    (z : closure (U : Set V)) :
    morreyClosureScalar hU hp hsn (ofPolyScalar hU.isBounded p n_ord q) z = q.1 z.1 :=
  morreyClosureScalar_eq_of_continuousOn hU hp hsn
    (contDiff_of_mem_polyScalar q.2).continuous.continuousOn
    (value_ofPolyScalar_ae hU.isBounded p n_ord q) z

/-- **Uniform `h_U`-scaled pointwise Morrey bound on `closure U`**:
for every `θ > 0`, `1 ≤ p ≤ ∞`, and `s` with `(finrank ℝ V : ℝ≥0∞) < s * p`, there exists `C > 0`
(depending only on `θ`, `V`, `s`, `p`) bounding `|morreyClosureScalar hU hp hsn u z|` across all
chunky star-shaped `U`, all `n_ord ≥ s`, all `u ∈ W^{n_ord, p}(U)`, and all `z ∈ closure U`. -/
theorem exists_abs_morreyClosureScalar_le {θ : ℝ} (hθ : 0 < θ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : ℕ) (hp : (finrank ℝ V : ℝ≥0∞) < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V) (hU : IsChunkyStarShaped θ U) {n_ord : ℕ} (hsn : s ≤ n_ord)
      (u : Wkp volume U p n_ord) (z : closure (U : Set V)),
        |morreyClosureScalar hU hp hsn u z| ≤
          C * ∑ t ∈ Finset.range (s + 1),
            (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
              wkpSeminorm t u := by
  let hmor := exists_continuousMap_morrey_of_chunky (V := V) hθ p s hp
  refine ⟨Classical.choose hmor, (Classical.choose_spec hmor).1, fun U hU {n_ord} hsn u z ↦ ?_⟩
  have hspec := Classical.choose_spec
    ((Classical.choose_spec hmor).2 U hU (wkpDropOrderL U p s n_ord hsn u))
  have heq : morreyClosureScalar hU hp hsn u =
      Classical.choose ((Classical.choose_spec hmor).2 U hU (wkpDropOrderL U p s n_ord hsn u)) :=
    (eq_morreyClosureScalar_of_ae_eq hU hp hsn (by
      filter_upwards [hspec.1] with x hx hxU
      rw [hx hxU, value_wkpDropOrderL])).symm
  rw [heq]
  refine (hspec.2 z).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [wkpSeminorm_wkpDropOrderL_of_le U p (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hsn u]

/-- **Uniform `h_U`-scaled `C^0(closure U)` norm Morrey bound**:
norm formulation of `exists_abs_morreyClosureScalar_le` in the Banach space
`C(closure (U : Set V), ℝ)`. -/
theorem exists_norm_morreyClosureScalar_le {θ : ℝ} (hθ : 0 < θ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : ℕ) (hp : (finrank ℝ V : ℝ≥0∞) < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V) (hU : IsChunkyStarShaped θ U),
      let _ : CompactSpace (closure (U : Set V)) :=
        isCompact_iff_compactSpace.mp hU.isBounded.isCompact_closure
      ∀ {n_ord : ℕ} (hsn : s ≤ n_ord) (u : Wkp volume U p n_ord),
        ‖morreyClosureScalar hU hp hsn u‖ ≤
          C * ∑ t ∈ Finset.range (s + 1),
            (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) *
              wkpSeminorm t u := by
  obtain ⟨C, hC, habs⟩ := exists_abs_morreyClosureScalar_le (V := V) hθ p s hp
  refine ⟨C, hC, fun U hU ↦ ?_⟩
  let _ : CompactSpace (closure (U : Set V)) :=
    isCompact_iff_compactSpace.mp hU.isBounded.isCompact_closure
  dsimp only
  intro n_ord hsn u
  have hrhs_nn : 0 ≤ C * ∑ t ∈ Finset.range (s + 1),
      (diam (U : Set V)) ^ ((t : ℝ) - (finrank ℝ V : ℝ) * (p⁻¹).toReal) * wkpSeminorm t u :=
    mul_nonneg hC.le (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (Real.rpow_nonneg diam_nonneg _) (wkpSeminorm_nonneg t u))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun z ↦ ?_
  rw [Real.norm_eq_abs]; exact habs U hU hsn u z

end MorreyClosureScalar

/-! ### Section 5: 2D Unit-Ball Non-Vacuity Witness -/

section Witness

/-- The open unit disk `ball 0 1` in `EuclideanSpace ℝ (Fin 2)` is `(1 / 2)`-chunky star-shaped. -/
theorem isChunkyStarShaped_unitBall_euclideanFin2 :
    IsChunkyStarShaped (1 / 2) ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ where
  theta_pos := by norm_num
  nonempty := ⟨0, mem_ball_self one_pos⟩
  isBounded := isBounded_ball
  exists_ball_starConvex _ := by
    have hdle : diam (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 2 * 1 :=
      Metric.diam_ball zero_le_one
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 2))
        ((1 / 2) * diam (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) / 2) ⊆ ball 0 1 :=
      ball_subset_ball (by linarith)
    exact ⟨0, hsub, fun z hz ↦ (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).starConvex (hsub hz)⟩

/-- Non-vacuity witness on the 2D unit disk (`d = 2`, `s = 2`, `p = 2`, so `2 < 2 * 2 = 4`):
`morreyClosureScalar` extends a nonconstant `W^{2,2}` function up to the boundary circle
`‖x‖ = 1` with nonzero boundary value `1`. -/
theorem exists_nontrivial_morreyClosureScalar_euclideanFin2 :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hU := isChunkyStarShaped_unitBall_euclideanFin2
    have hp : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞) < (2 : ℕ) * (2 : ℝ≥0∞) := by
      simp; norm_num
    ∃ (u : Wkp volume U 2 2) (z : closure (U : Set (EuclideanSpace ℝ (Fin 2)))),
      z.1 ∉ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
      morreyClosureScalar hU hp le_rfl u z = 1 := by
  intro U hU hp
  let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hmem : (fun x : EuclideanSpace ℝ (Fin 2) ↦ e₀ x) ∈
      polyScalar (EuclideanSpace ℝ (Fin 2)) 1 := by
    have h1 := prod_mem_homogPolyScalarAt (0 : EuclideanSpace ℝ (Fin 2)) (fun _ : Fin 1 ↦ e₀)
    exact homogPolyScalarAt_le_polyScalar 0 le_rfl (by simpa using h1)
  let q : polyScalar (EuclideanSpace ℝ (Fin 2)) 1 := ⟨fun x ↦ e₀ x, hmem⟩
  let u : Wkp volume U 2 2 := ofPolyScalar hU.isBounded 2 2 q
  let pt : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hpt_norm : ‖pt‖ = 1 := by simp [pt]
  have hpt_cl : pt ∈ closure (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    change pt ∈ closure (ball 0 1)
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hpt_norm]
  have hpt_not_U : pt ∉ (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    change pt ∉ ball 0 1
    rw [mem_ball_zero_iff, hpt_norm]; exact lt_irrefl 1
  refine ⟨u, ⟨pt, hpt_cl⟩, hpt_not_U, ?_⟩
  rw [morreyClosureScalar_ofPolyScalar]
  simp [q, pt, e₀]

end Witness

end ExteriorCalculus
