/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Holder.Little
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.Analysis.Complex.Pompeiu.Holder.Gain
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Vitushkin localization in little Hölder spaces

This module constructs Vitushkin's $\bar\partial$-localization operator on the little Hölder
space `TauCeti.HolderSpace.littleHolder α ℂ ℂ` (`0 < α < 1`), proves holomorphy on an open
neighborhood of `U ∪ {p}`, and establishes norm-dense approximation preserving holomorphy on `U`
while extending holomorphy across a point `p`.

## Main declarations

* `Complex.vitushkinCutoff`: smooth radial cutoff equal to `1` on `closedBall p (δ / 2)` and
  supported inside `ball p δ`.
* `Complex.vitushkinLocalizeDefect`: the Vitushkin localization defect
  `V_δ f(w) = ψ_δ(w) (f(w) - f(p)) - T((f - f(p)) \bar∂ψ_δ)(w)` in `TauCeti.HolderSpace α ℂ ℂ`.
* `Complex.vitushkinLocalizeBump`: the localized approximant `g_δ = f - V_δ f`.
* `Complex.vitushkinLocalize_holomorphic`: if `f` is holomorphic on open `U`, then `g_δ` is
  holomorphic on `U ∪ Metric.ball p (δ / 2)`.
* `Complex.exists_littleHolder_differentiableOn_nhds_union_singleton`: every `f` in
  `TauCeti.HolderSpace.littleHolder α ℂ ℂ` holomorphic on open `U` is arbitrarily close in the
  `C^{0,α}` norm to some `g ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ` holomorphic on an open
  neighborhood of `U ∪ {p}`.
* `Complex.vitushkin_nonvacuity_check`: concrete intended-domain check on `Metric.ball 0 1` and
  boundary point `1`.

## References

* A. G. Vitushkin, *Analytic capacity of sets in problems of approximation theory*,
  Russian Math. Surveys **22** (1967), 139–200.
* T. W. Gamelin, *Uniform Algebras*, Prentice-Hall, 1969, Chapter VIII.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal Real BoundedContinuousFunction ContDiff

namespace Complex

/-! ### 1. Fixed radial bump and rescaled Vitushkin cutoff -/

private def unitBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def unitBumpC (u : ℂ) : ℂ := (unitBump u : ℝ)

private def unitBumpDbar (u : ℂ) : ℂ := TauCeti.conjWirtingerDeriv unitBumpC u 1

private lemma unitBumpC_contDiff : ContDiff ℝ ∞ unitBumpC :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff

private lemma unitBumpC_hasCompactSupport : HasCompactSupport unitBumpC :=
  unitBump.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma norm_unitBumpC_le_one (u : ℂ) : ‖unitBumpC u‖ ≤ 1 := by
  rw [unitBumpC, Complex.norm_real, Real.norm_of_nonneg unitBump.nonneg]; exact unitBump.le_one

private lemma unitBumpDbar_contDiff : ContDiff ℝ 1 unitBumpDbar :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ unitBumpC_contDiff.contDiffAt.conjWirtingerDeriv_apply
    (by simp) 1

private lemma unitBumpC_eq_zero_of_notMem_ball {u : ℂ} (hu : u ∉ Metric.ball (0 : ℂ) 1) :
    unitBumpC u = 0 := by
  by_contra hne
  have hsupp : u ∈ Function.support unitBump := fun h0 ↦ hne (by simp [unitBumpC, h0])
  rw [unitBump.support_eq] at hsupp; exact hu hsupp

private lemma unitBumpC_eq_one_of_mem_closedBall {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) (1 / 2)) : unitBumpC u = 1 := by
  simp only [unitBumpC, unitBump.one_of_mem_closedBall (by simpa [unitBump] using hu),
    Complex.ofReal_one]

private lemma unitBumpDbar_eq_zero_of_notMem_closedBall {u : ℂ}
    (hu : u ∉ Metric.closedBall (0 : ℂ) 1) : unitBumpDbar u = 0 := by
  have hev : unitBumpC =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu] with y hy
    exact unitBumpC_eq_zero_of_notMem_ball fun h ↦ hy (Metric.ball_subset_closedBall h)
  dsimp only [unitBumpDbar]
  rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; rfl

private lemma unitBumpDbar_hasCompactSupport : HasCompactSupport unitBumpDbar :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun u hu ↦ by
    by_contra hnot; exact hu (unitBumpDbar_eq_zero_of_notMem_closedBall hnot)

/-- Smooth radial cutoff equal to `1` on `Metric.closedBall p (δ / 2)` and vanishing off
`Metric.ball p δ` for `δ > 0`. -/
def vitushkinCutoff (p : ℂ) (δ : ℝ) (z : ℂ) : ℂ := unitBumpC ((δ⁻¹ : ℝ) • (z - p))

/-- On `Metric.closedBall p (δ / 2)`, `vitushkinCutoff p δ` equals `1`. -/
@[simp]
theorem vitushkinCutoff_of_mem_closedBall {p z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Metric.closedBall p (δ / 2)) : vitushkinCutoff p δ z = 1 := by
  refine unitBumpC_eq_one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  calc δ⁻¹ * ‖z - p‖ ≤ δ⁻¹ * (δ / 2) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hδ.le)
    _ = 1 / 2 := by field_simp

/-- Outside `Metric.ball p δ`, `vitushkinCutoff p δ` equals `0`. -/
@[simp]
theorem vitushkinCutoff_of_notMem_ball {p z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : z ∉ Metric.ball p δ) : vitushkinCutoff p δ z = 0 := by
  refine unitBumpC_eq_zero_of_notMem_ball ?_
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
    not_lt]
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
  calc 1 = δ⁻¹ * δ := by field_simp
    _ ≤ δ⁻¹ * ‖z - p‖ := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hδ.le)

private lemma vitushkinCutoff_contDiff (p : ℂ) (δ : ℝ) : ContDiff ℝ 1 (vitushkinCutoff p δ) :=
  (unitBumpC_contDiff.of_le (by simp)).comp
    ((contDiff_const (c := (δ⁻¹ : ℝ))).smul (contDiff_id.sub contDiff_const))

private lemma conjWirtingerDeriv_vitushkinCutoff (p : ℂ) (δ : ℝ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1 =
      ((δ⁻¹ : ℝ) : ℂ) * unitBumpDbar ((δ⁻¹ : ℝ) • (ζ - p)) := by
  have haff : HasFDerivAt (fun z : ℂ ↦ (δ⁻¹ : ℝ) • (z - p))
      (δ⁻¹ • ContinuousLinearMap.id ℝ ℂ) ζ :=
    ((hasFDerivAt_id ζ).sub_const p).const_smul (δ⁻¹ : ℝ)
  have hcomp : HasFDerivAt (vitushkinCutoff p δ)
      ((fderiv ℝ unitBumpC ((δ⁻¹ : ℝ) • (ζ - p))).comp (δ⁻¹ • ContinuousLinearMap.id ℝ ℂ)) ζ :=
    ((unitBumpC_contDiff.differentiable (by simp)) ((δ⁻¹ : ℝ) • (ζ - p))).hasFDerivAt.comp ζ haff
  have hfderiv : fderiv ℝ (vitushkinCutoff p δ) ζ =
      δ⁻¹ • fderiv ℝ unitBumpC ((δ⁻¹ : ℝ) • (ζ - p)) := by rw [hcomp.fderiv]; ext v; simp
  rw [TauCeti.conjWirtingerDeriv_apply, hfderiv, unitBumpDbar, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_apply, Complex.real_smul, smul_eq_mul, mul_one]; ring

private lemma vitushkinCutoff_hasCompactSupport {p : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (vitushkinCutoff p δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ) fun z hz ↦
    Metric.ball_subset_closedBall (by by_contra h; exact hz (vitushkinCutoff_of_notMem_ball hδ h))

/-! ### 2. Fixed-scale Cauchy transform bounds and Lipschitz gluing -/

private lemma dist_le_of_crossing {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] {L : ℝ≥0} {f : E → F} {c : E} {R : ℝ}
    (hin : LipschitzOnWith L f (Metric.closedBall c R))
    (hout : LipschitzOnWith L f (Metric.ball c R)ᶜ)
    {x y : E} (hx : x ∈ Metric.closedBall c R) (hy : y ∉ Metric.closedBall c R) :
    dist (f x) (f y) ≤ L * dist x y := by
  have hy' : R < dist y c := by simpa [Metric.mem_closedBall, not_le] using hy
  have hcont : Continuous (fun t : ℝ ↦ dist (x + t • (y - x)) c) :=
    (continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn ⟨by simpa [Metric.mem_closedBall] using hx, by simpa using hy'.le⟩
  set z := x + t • (y - x)
  have hdxz : dist x z = t * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show x - z = -t • (y - x) from by dsimp only [z]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1, norm_sub_rev]
  have hdzy : dist z y = (1 - t) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show z - y = (1 - t) • (x - y) from by dsimp only [z]; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ ≤ L * dist x z + L * dist z y := add_le_add
        (hin.dist_le_mul x hx z (by rw [Metric.mem_closedBall]; exact hgt.le))
        (hout.dist_le_mul z (by rw [Set.mem_compl_iff, Metric.mem_ball, not_lt]; exact hgt.ge)
          y (fun h ↦ hy (Metric.ball_subset_closedBall h)))
    _ = L * dist x y := by rw [hdxz, hdzy]; ring

private lemma lipschitzWith_of_closedBall_of_compl_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {L : ℝ≥0} {f : E → F} {c : E} {R : ℝ}
    (hin : LipschitzOnWith L f (Metric.closedBall c R))
    (hout : LipschitzOnWith L f (Metric.ball c R)ᶜ) : LipschitzWith L f := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  by_cases hx : x ∈ Metric.closedBall c R <;> by_cases hy : y ∈ Metric.closedBall c R
  · exact hin.dist_le_mul x hx y hy
  · exact dist_le_of_crossing hin hout hx hy
  · rw [dist_comm (f x), dist_comm x]; exact dist_le_of_crossing hin hout hy hx
  · exact hout.dist_le_mul x (fun h ↦ hx (Metric.ball_subset_closedBall h))
      y (fun h ↦ hy (Metric.ball_subset_closedBall h))

private lemma volume_real_closedBall_zero_one :
    volume.real (Metric.closedBall (0 : ℂ) 1) = Real.pi := by
  rw [measureReal_def, Complex.volume_closedBall]; simp

private lemma cauchyTransform_norm_exterior_le {S : ℂ → ℂ} {M_S : ℝ≥0}
    (hS_cont : Continuous S) (hS_supp : Function.support S ⊆ Metric.closedBall (0 : ℂ) 1)
    (hS_bound : ∀ z, ‖S z‖ ≤ M_S) {w : ℂ} (hw : 2 ≤ ‖w‖) :
    ‖TauCeti.cauchyTransform S w‖ ≤ 2 * M_S := by
  have hS_int : Integrable S volume := hS_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hS_supp)
  have hint_le : ∫ z, ‖S z‖ ≤ (M_S : ℝ) * Real.pi := by
    rw [show ∫ z, ‖S z‖ = ∫ z in Metric.closedBall (0 : ℂ) 1, ‖S z‖ from
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        by_cases h0 : S z = 0 <;> [simp [h0]; exact False.elim (hz (hS_supp h0))]).symm]
    simpa only [setIntegral_const, smul_eq_mul, volume_real_closedBall_zero_one, mul_comm] using
      setIntegral_mono_on (s := Metric.closedBall (0 : ℂ) 1) hS_int.norm.integrableOn
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)) isClosed_closedBall.measurableSet
        fun z _ ↦ hS_bound z
  have hmul : ‖TauCeti.cauchyTransform S w‖ * ‖w‖ ≤ 2 * M_S * ‖w‖ := by
    rw [mul_comm _ ‖w‖]
    calc ‖w‖ * ‖TauCeti.cauchyTransform S w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖S z‖ :=
          TauCeti.norm_mul_norm_cauchyTransform_le hS_supp hS_int (by linarith : 2 * 1 ≤ ‖w‖)
      _ ≤ 2 * Real.pi⁻¹ * ((M_S : ℝ) * Real.pi) := by gcongr
      _ = 2 * M_S := by field_simp [Real.pi_ne_zero]
      _ ≤ 2 * M_S * ‖w‖ := by
          simpa using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ ‖w‖)
            (by positivity : (0 : ℝ) ≤ 2 * M_S)
  exact le_of_mul_le_mul_right hmul (by linarith)

private lemma cauchyTransform_lipschitzOn_exterior {S : ℂ → ℂ} {M_S : ℝ≥0}
    (hS_cont : Continuous S) (hS_supp : Function.support S ⊆ Metric.closedBall (0 : ℂ) 1)
    (hS_bound : ∀ z, ‖S z‖ ≤ M_S) :
    LipschitzOnWith M_S (TauCeti.cauchyTransform S) (Metric.ball (0 : ℂ) 2)ᶜ := by
  have hS_cpt := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hS_supp
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx2 : 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy2 : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
  rw [dist_eq_norm, dist_eq_norm, TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
    ← smul_sub, ← integral_sub
      ((Complex.locallyIntegrable_sub_inv x).integrable_smul_right_of_hasCompactSupport
        hS_cont hS_cpt)
      ((Complex.locallyIntegrable_sub_inv y).integrable_smul_right_of_hasCompactSupport
        hS_cont hS_cpt),
    norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    show (∫ z, ((x - z)⁻¹ • S z - (y - z)⁻¹ • S z)) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, ((x - z)⁻¹ - (y - z)⁻¹) • S z from by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun z _ ↦ ?_
        exact (sub_smul _ _ _).symm
      · intro z hz; have h0 : S z = 0 := by by_contra hne; exact hz (hS_supp hne)
        simp [h0]]
  have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖((x - z)⁻¹ - (y - z)⁻¹) • S z‖ ≤ (M_S : ℝ) * ‖x - y‖ := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hxz : 1 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
    have hyz : 1 ≤ ‖y - z‖ := by linarith [norm_sub_norm_le y z]
    have hxz0 : x - z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hyz0 : y - z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hker : ‖(x - z)⁻¹ - (y - z)⁻¹‖ ≤ ‖x - y‖ := by
      rw [show (x - z)⁻¹ - (y - z)⁻¹ = (y - x) / ((x - z) * (y - z)) from by field_simp; ring,
        norm_div, norm_mul, norm_sub_rev y x]
      exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hxz hyz)
    rw [norm_smul, mul_comm (M_S : ℝ)]
    exact mul_le_mul hker (hS_bound z) (norm_nonneg _) (norm_nonneg _)
  have hint := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Metric.closedBall (0 : ℂ) 1) measure_closedBall_lt_top hbound
  rw [volume_real_closedBall_zero_one] at hint
  calc Real.pi⁻¹ * ‖∫ z in Metric.closedBall (0 : ℂ) 1, ((x - z)⁻¹ - (y - z)⁻¹) • S z‖
      ≤ Real.pi⁻¹ * ((M_S : ℝ) * ‖x - y‖ * Real.pi) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.pi_pos.le)
    _ = (M_S : ℝ) * ‖x - y‖ := by field_simp [Real.pi_ne_zero]

private lemma fixed_scale_cauchy_lipschitz_and_sup {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_gain : ℝ≥0, ∀ {S : ℂ → ℂ} {H_S M_S : ℝ≥0},
      Function.support S ⊆ Metric.closedBall (0 : ℂ) 1 →
      HolderWith H_S α S → (∀ z, ‖S z‖ ≤ M_S) →
      LipschitzWith (max (C_gain * (H_S + M_S)) M_S) (TauCeti.cauchyTransform S) ∧
        ∀ w, ‖TauCeti.cauchyTransform S w‖ ≤ 6 * M_S := by
  obtain ⟨C_gain, hC_gain⟩ :=
    TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul
      (F := ℂ) hα0 hα1 0 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨C_gain, fun {S H_S M_S} hS_supp hS_hol hS_bound ↦ ?_⟩
  obtain ⟨hcd, -, hfderiv_bound, -⟩ := hC_gain hS_supp hS_hol hS_bound
  rw [← show TauCeti.cauchyTransform S = fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • S z from
    funext (TauCeti.cauchyTransform_apply S)] at hcd hfderiv_bound
  have hS_cont : Continuous S := hS_hol.continuous hα0
  have hdiff_in : ∀ x ∈ Metric.closedBall (0 : ℂ) 2,
      DifferentiableAt ℝ (TauCeti.cauchyTransform S) x := fun x hx ↦
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by norm_num) hx))).differentiableAt one_ne_zero
  let L : ℝ≥0 := max (C_gain * (H_S + M_S)) M_S
  have hlip_in : LipschitzOnWith L (TauCeti.cauchyTransform S) (Metric.closedBall (0 : ℂ) 2) :=
    (convex_closedBall 0 2).lipschitzOnWith_of_nnNorm_fderiv_le hdiff_in fun x hx ↦
      (show ‖fderiv ℝ (TauCeti.cauchyTransform S) x‖ ≤ (C_gain * (H_S + M_S) : ℝ≥0) from
        hfderiv_bound x hx).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  have hlip_out : LipschitzOnWith L (TauCeti.cauchyTransform S) (Metric.ball (0 : ℂ) 2)ᶜ :=
    fun x hx y hy ↦ (cauchyTransform_lipschitzOn_exterior hS_cont hS_supp hS_bound hx hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_right _ _)) (by positivity))
  refine ⟨lipschitzWith_of_closedBall_of_compl_ball hlip_in hlip_out, fun w ↦ ?_⟩
  by_cases hw : w ∈ Metric.closedBall (0 : ℂ) 2
  · have hpi := TauCeti.norm_pi_inv_smul_integral_sub_inv_smul_le
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) hS_supp hS_bound hw
    rw [← TauCeti.cauchyTransform_apply] at hpi; linarith
  · have hw2 : 2 ≤ ‖w‖ := by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw; exact hw.le
    exact (cauchyTransform_norm_exterior_le hS_cont hS_supp hS_bound hw2).trans
      (by linarith [M_S.coe_nonneg])

private lemma fixed_scale_defect_bounds {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_sup C_hol : ℝ≥0, ∀ {F : ℂ → ℂ} {M₀ H₀ : ℝ≥0},
      (∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖F u‖ ≤ M₀) →
      HolderOnWith H₀ α F (Metric.closedBall (0 : ℂ) 1) →
      let G : ℂ → ℂ := fun w ↦ unitBumpC w * F w -
        TauCeti.cauchyTransform (fun u ↦ F u * unitBumpDbar u) w
      Continuous G ∧ (∀ w, ‖G w‖ ≤ C_sup * (M₀ + H₀)) ∧
        HolderWith (C_hol * (M₀ + H₀)) α G ∧
        LipschitzWith (C_hol * (M₀ + H₀))
          (TauCeti.cauchyTransform (fun u ↦ F u * unitBumpDbar u)) := by
  obtain ⟨K_b, hK_b, -⟩ :=
    (unitBumpC_contDiff.of_le (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport
      unitBumpC_hasCompactSupport hα1.le
  obtain ⟨M_d, hK_d, hM_d⟩ :=
    unitBumpDbar_contDiff.exists_holderWith_and_norm_le_of_hasCompactSupport
      unitBumpDbar_hasCompactSupport hα1.le
  obtain ⟨C_gain, hC_gain⟩ := fixed_scale_cauchy_lipschitz_and_sup hα0 hα1
  let C_sup : ℝ≥0 := 1 + 6 * M_d
  let C_Tlip : ℝ≥0 := C_gain * (2 * M_d + M_d) + M_d
  let C_hol : ℝ≥0 := 1 + K_b + C_Tlip + 12 * M_d
  refine ⟨C_sup, C_hol, fun {F M₀ H₀} hF_sup hF_hol ↦ ?_⟩; intro G
  let G₁ : ℂ → ℂ := fun w ↦ unitBumpC w * F w
  let S : ℂ → ℂ := fun u ↦ F u * unitBumpDbar u
  let T : ℂ → ℂ := TauCeti.cauchyTransform S
  have hG₁_hol : HolderWith (1 * H₀ + M₀ * K_b) α G₁ := by
    simpa only [G₁, smul_eq_mul] using hK_b.smul_of_eq_zero (Mc := (1 : ℝ≥0)) hF_hol
      (fun x ↦ by simpa using norm_unitBumpC_le_one x) hF_sup
      fun x hx ↦ unitBumpC_eq_zero_of_notMem_ball fun h ↦ hx (Metric.ball_subset_closedBall h)
  have hG₁_sup : ∀ w, ‖G₁ w‖ ≤ M₀ := fun w ↦ by
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) 1
    · exact (norm_mul (unitBumpC w) (F w)).symm ▸ (mul_le_mul (norm_unitBumpC_le_one w)
        (hF_sup w hw) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [show G₁ w = unitBumpC w * F w from rfl, unitBumpC_eq_zero_of_notMem_ball fun h ↦
        hw (Metric.ball_subset_closedBall h), zero_mul, norm_zero]; exact M₀.coe_nonneg
  have hS_supp : Function.support S ⊆ Metric.closedBall (0 : ℂ) 1 := fun u hu ↦ by
    by_contra hnot; exact hu (by simp [S, unitBumpDbar_eq_zero_of_notMem_closedBall hnot])
  have hS_hol : HolderWith (M_d * H₀ + M₀ * M_d) α S := by
    have h := hK_d.smul_of_eq_zero hF_hol hM_d hF_sup
      fun x hx ↦ unitBumpDbar_eq_zero_of_notMem_closedBall hx
    rwa [show (fun u ↦ unitBumpDbar u • F u) = S from funext fun u ↦ by simp [S, mul_comm]] at h
  have hS_sup : ∀ u, ‖S u‖ ≤ (M_d * M₀ : ℝ≥0) := fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) 1
    · rw [show S u = F u * unitBumpDbar u from rfl, norm_mul, mul_comm, NNReal.coe_mul]
      exact mul_le_mul (hM_d u) (hF_sup u hu) (norm_nonneg _) M_d.coe_nonneg
    · rw [show S u = F u * unitBumpDbar u from rfl, unitBumpDbar_eq_zero_of_notMem_closedBall hu,
        mul_zero, norm_zero]; exact NNReal.coe_nonneg _
  obtain ⟨hT_lip, hT_sup⟩ := hC_gain hS_supp hS_hol hS_sup
  have hmax_le : max (C_gain * (M_d * H₀ + M₀ * M_d + M_d * M₀)) (M_d * M₀) ≤
      C_Tlip * (M₀ + H₀) := max_le (by
    calc C_gain * (M_d * H₀ + M₀ * M_d + M_d * M₀)
        = C_gain * (M_d * H₀ + 2 * M_d * M₀) := by ring
      _ ≤ C_gain * (M_d * (M₀ + H₀) + 2 * M_d * (M₀ + H₀)) := by
          gcongr
          · exact le_add_self
          · exact le_self_add
      _ = C_gain * (2 * M_d + M_d) * (M₀ + H₀) := by ring
      _ ≤ C_Tlip * (M₀ + H₀) := by gcongr; dsimp only [C_Tlip]; exact le_self_add)
    (calc M_d * M₀ ≤ M_d * (M₀ + H₀) := by gcongr; exact le_self_add
      _ ≤ C_Tlip * (M₀ + H₀) := by gcongr; dsimp only [C_Tlip]; exact le_add_self)
  have hT_lip' : LipschitzWith (C_hol * (M₀ + H₀)) T := fun x y ↦
    (hT_lip x y).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (hmax_le.trans
      (mul_le_mul_of_nonneg_right (le_trans le_add_self (le_self_add : 1 + K_b + C_Tlip ≤ C_hol))
        (zero_le : (0 : ℝ≥0) ≤ _)))) (by positivity))
  have hT_hol := holderOnWith_univ.mp ((hT_lip.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le
    (M := 6 * (M_d * M₀)) (fun x _ ↦ by push_cast; exact hT_sup x) hα1.le)
  have hG_hol : HolderWith (C_hol * (M₀ + H₀)) α G := by
    refine (holderOnWith_univ.mp ((hG₁_hol.holderOnWith univ).sub
      (hT_hol.holderOnWith univ))).mono ?_
    have h1 : H₀ ≤ M₀ + H₀ := le_add_self
    have h2 : M₀ ≤ M₀ + H₀ := le_self_add
    have h12 : 2 * (6 * (M_d * M₀)) ≤ 12 * M_d * (M₀ + H₀) :=
      (show 2 * (6 * (M_d * M₀)) = 12 * M_d * M₀ from by ring).trans_le
        (mul_le_mul_of_nonneg_left h2 (zero_le : (0 : ℝ≥0) ≤ _))
    calc 1 * H₀ + M₀ * K_b +
          (max (C_gain * (M_d * H₀ + M₀ * M_d + M_d * M₀)) (M_d * M₀) + 2 * (6 * (M_d * M₀)))
        ≤ 1 * (M₀ + H₀) + (M₀ + H₀) * K_b + (C_Tlip * (M₀ + H₀) + 12 * M_d * (M₀ + H₀)) := by
          gcongr
      _ = C_hol * (M₀ + H₀) := by dsimp only [C_hol]; ring
  refine ⟨hG₁_hol.continuous hα0 |>.sub hT_lip.continuous, fun w ↦ ?_, hG_hol, hT_lip'⟩
  calc ‖G w‖ ≤ ‖G₁ w‖ + ‖T w‖ := norm_sub_le _ _
    _ ≤ M₀ + 6 * (M_d * M₀ : ℝ≥0) := by
        simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using add_le_add (hG₁_sup w) (hT_sup w)
    _ = (1 + 6 * (M_d : ℝ)) * M₀ := by push_cast; ring
    _ ≤ C_sup * (M₀ + H₀) := by
        push_cast [C_sup]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right H₀.coe_nonneg) (by positivity)

/-! ### 3. Rescaling identity, Vitushkin defect, and approximant -/

private def rescaledOsc (α : ℝ≥0) (p : ℂ) (δ : ℝ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  (δ : ℝ) ^ (-(α : ℝ)) • (f (p + (δ : ℝ) • u) - f p)

private lemma rpow_mul_neg_rpow_eq_one {δ : ℝ} (hδ : 0 < δ) (α : ℝ) :
    (((δ : ℝ) ^ α : ℝ) : ℂ) * (((δ : ℝ) ^ (-α) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]

private lemma rescaledOsc_bounds_of_dist_lt {α : ℝ≥0} {p : ℂ} {δ r₀ : ℝ} {η : ℝ≥0}
    (hδ : 0 < δ) (h2δ : 2 * δ < r₀) {f : ℂ → ℂ}
    (hrf : ∀ x y, dist x y < r₀ → dist (f x) (f y) ≤ η * dist x y ^ (α : ℝ)) :
    (∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖rescaledOsc α p δ f u‖ ≤ η) ∧
      HolderOnWith η α (rescaledOsc α p δ f) (Metric.closedBall (0 : ℂ) 1) := by
  have hpow_inv : δ ^ (-(α : ℝ)) * δ ^ (α : ℝ) = 1 := by
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  refine ⟨fun u hu ↦ ?_, HolderOnWith.of_dist_le fun u hu v hv ↦ ?_⟩
  · have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hd_u : dist (p + (δ : ℝ) • u) p = δ * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have hdist := hrf (p + (δ : ℝ) • u) p
      (by rw [hd_u]; linarith [mul_le_of_le_one_right hδ.le hu1])
    rw [rescaledOsc, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _), ← dist_eq_norm]
    calc δ ^ (-(α : ℝ)) * dist (f (p + (δ : ℝ) • u)) (f p)
        ≤ δ ^ (-(α : ℝ)) * (η * (δ * ‖u‖) ^ (α : ℝ)) := by gcongr; rwa [← hd_u]
      _ ≤ δ ^ (-(α : ℝ)) * (η * (δ * 1) ^ (α : ℝ)) := by gcongr
      _ = (δ ^ (-(α : ℝ)) * δ ^ (α : ℝ)) * η := by rw [mul_one]; ring
      _ = η := by rw [hpow_inv, one_mul]
  · have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hd_uv : dist (p + (δ : ℝ) • u) (p + (δ : ℝ) • v) = δ * dist u v := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hδ.le]
    have hdist := hrf (p + (δ : ℝ) • u) (p + (δ : ℝ) • v) (by
      rw [hd_uv, dist_eq_norm]
      linarith [mul_le_mul_of_nonneg_left
        ((norm_sub_le u v).trans (by linarith : ‖u‖ + ‖v‖ ≤ 2)) hδ.le])
    rw [rescaledOsc, rescaledOsc, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
      show (f (p + (δ : ℝ) • u) - f p) - (f (p + (δ : ℝ) • v) - f p) =
        f (p + (δ : ℝ) • u) - f (p + (δ : ℝ) • v) from by ring, ← dist_eq_norm]
    calc δ ^ (-(α : ℝ)) * dist (f (p + (δ : ℝ) • u)) (f (p + (δ : ℝ) • v))
        ≤ δ ^ (-(α : ℝ)) * (η * (δ * dist u v) ^ (α : ℝ)) := by gcongr; rwa [← hd_uv]
      _ = (δ ^ (-(α : ℝ)) * δ ^ (α : ℝ)) * (η * dist u v ^ (α : ℝ)) := by
          rw [Real.mul_rpow hδ.le dist_nonneg]; ring
      _ = η * dist u v ^ (α : ℝ) := by rw [hpow_inv, one_mul]

private lemma rescaled_cauchyTransform_eq {α : ℝ≥0} (p : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) z =
      (δ : ℝ) ^ (α : ℝ) • TauCeti.cauchyTransform
        (fun u ↦ rescaledOsc α p δ f u * unitBumpDbar u) ((δ⁻¹ : ℝ) • (z - p)) := by
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply, smul_comm]; congr 1
  rw [← integral_add_left_eq_self _ p]
  have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun ζ ↦ (z - (p + ζ))⁻¹ •
      ((f (p + ζ) - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) (p + ζ) 1))
    δ (hR := hδ.le)
  rw [Complex.finrank_real_complex] at hscale
  rw [show (∫ ζ, (z - (p + ζ))⁻¹ •
      ((f (p + ζ) - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) (p + ζ) 1)) =
      δ ^ 2 • ∫ u, (z - (p + (δ : ℝ) • u))⁻¹ •
        ((f (p + (δ : ℝ) • u) - f p) *
          TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) (p + (δ : ℝ) • u) 1) from by
      rw [hscale, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hδ.ne'), one_smul],
    ← integral_smul, ← integral_smul]
  congr 1 with u
  rw [conjWirtingerDeriv_vitushkinCutoff, show (δ⁻¹ : ℝ) • ((p + (δ : ℝ) • u) - p) = u from by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul],
    show z - (p + (δ : ℝ) • u) = ((δ : ℝ) : ℂ) * ((δ⁻¹ : ℝ) • (z - p) - u) from by
      conv_lhs => rw [Complex.real_smul]
      conv_rhs => rw [Complex.real_smul, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']; ring, rescaledOsc]
  simp only [smul_eq_mul]
  conv_lhs => rw [Complex.real_smul, mul_inv]
  conv_rhs => rw [Complex.real_smul]; rhs; rhs; rw [Complex.real_smul]
  have hsq : ((δ : ℝ) : ℂ) ^ 2 * ((δ : ℝ) : ℂ)⁻¹ * ((δ⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
  rw [show ((δ ^ 2 : ℝ) : ℂ) * (((δ : ℝ) : ℂ)⁻¹ * ((δ⁻¹ : ℝ) • (z - p) - u)⁻¹ *
      ((f (p + (δ : ℝ) • u) - f p) * (((δ⁻¹ : ℝ) : ℂ) * unitBumpDbar u))) =
      (((δ : ℝ) : ℂ) ^ 2 * ((δ : ℝ) : ℂ)⁻¹ * ((δ⁻¹ : ℝ) : ℂ)) *
        (((δ⁻¹ : ℝ) • (z - p) - u)⁻¹ * ((f (p + (δ : ℝ) • u) - f p) * unitBumpDbar u)) from by
    push_cast; ring, hsq, one_mul, ← one_mul (((δ⁻¹ : ℝ) • (z - p) - u)⁻¹ * _),
    ← rpow_mul_neg_rpow_eq_one hδ (α : ℝ)]
  ring

private lemma rescaled_defect_eq {α : ℝ≥0} (p : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (f : ℂ → ℂ) (z : ℂ) :
    (vitushkinCutoff p δ z * (f z - f p) -
      TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) z) =
      (δ : ℝ) ^ (α : ℝ) •
        (unitBumpC ((δ⁻¹ : ℝ) • (z - p)) * rescaledOsc α p δ f ((δ⁻¹ : ℝ) • (z - p)) -
          TauCeti.cauchyTransform
            (fun u ↦ rescaledOsc α p δ f u * unitBumpDbar u) ((δ⁻¹ : ℝ) • (z - p))) := by
  rw [smul_sub, ← rescaled_cauchyTransform_eq p hδ f z]; congr 1
  rw [vitushkinCutoff, rescaledOsc, show p + (δ : ℝ) • ((δ⁻¹ : ℝ) • (z - p)) = z from by
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]]
  simp only [Complex.real_smul]
  conv_lhs => rw [← one_mul (f z - f p), ← rpow_mul_neg_rpow_eq_one hδ (α : ℝ)]
  ring

private lemma holderWith_rescale {α K : ℝ≥0} {p : ℂ} {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ}
    (hG : HolderWith K α G) :
    HolderWith K α (fun z ↦ (δ : ℝ) ^ (α : ℝ) • G ((δ⁻¹ : ℝ) • (z - p))) := by
  rw [← holderOnWith_univ]; refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
    ← dist_eq_norm]
  have hdist := hG.dist_le ((δ⁻¹ : ℝ) • (x - p)) ((δ⁻¹ : ℝ) • (y - p))
  have hd : dist ((δ⁻¹ : ℝ) • (x - p)) ((δ⁻¹ : ℝ) • (y - p)) = δ⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  rw [hd, Real.mul_rpow (inv_nonneg.mpr hδ.le) dist_nonneg, Real.inv_rpow hδ.le] at hdist
  calc δ ^ (α : ℝ) * dist (G ((δ⁻¹ : ℝ) • (x - p))) (G ((δ⁻¹ : ℝ) • (y - p)))
      ≤ δ ^ (α : ℝ) * (K * ((δ ^ (α : ℝ))⁻¹ * dist x y ^ (α : ℝ))) := by gcongr
    _ = (δ ^ (α : ℝ) * (δ ^ (α : ℝ))⁻¹) * (K * dist x y ^ (α : ℝ)) := by ring
    _ = K * dist x y ^ (α : ℝ) := by
        rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ _).ne', one_mul]

private lemma vitushkinDefect_properties {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (p : ℂ) {δ : ℝ} (hδ : 0 < δ) (f : TauCeti.HolderSpace α ℂ ℂ) :
    let V : ℂ → ℂ := fun w ↦ vitushkinCutoff p δ w * (f w - f p) -
      TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) w
    Continuous V ∧ (∃ M : ℝ, ∀ w, ‖V w‖ ≤ M) ∧ MemHolder α V ∧
      Continuous (TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1)) ∧
      TauCeti.MemLittleHolder α (TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1)) := by
  intro V
  obtain ⟨C_sup, C_hol, hG⟩ := fixed_scale_defect_bounds hα0 hα1
  obtain ⟨hF_sup, hF_hol⟩ := rescaledOsc_bounds_of_dist_lt (α := α) (p := p) hδ
    (by linarith : 2 * δ < 2 * δ + 1) fun x y _ ↦ f.holderWith_nnnorm.dist_le x y
  obtain ⟨hG_cont, hG_sup, hG_hol, hT_lip⟩ := hG hF_sup hF_hol
  have hV_eq : V = fun w ↦ (δ : ℝ) ^ (α : ℝ) •
      (unitBumpC ((δ⁻¹ : ℝ) • (w - p)) * rescaledOsc α p δ f ((δ⁻¹ : ℝ) • (w - p)) -
        TauCeti.cauchyTransform
          (fun u ↦ rescaledOsc α p δ f u * unitBumpDbar u) ((δ⁻¹ : ℝ) • (w - p))) :=
    funext (rescaled_defect_eq p hδ f)
  have hT_eq : TauCeti.cauchyTransform
      (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) =
      fun w ↦ (δ : ℝ) ^ (α : ℝ) • TauCeti.cauchyTransform
        (fun u ↦ rescaledOsc α p δ f u * unitBumpDbar u) ((δ⁻¹ : ℝ) • (w - p)) :=
    funext (rescaled_cauchyTransform_eq (α := α) p hδ f)
  have haff_lip : LipschitzWith (δ⁻¹).toNNReal (fun w : ℂ ↦ (δ⁻¹ : ℝ) • (w - p)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
  have hsmul_lip : LipschitzWith (δ ^ (α : ℝ)).toNNReal (fun v : ℂ ↦ (δ : ℝ) ^ (α : ℝ) • v) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
        Real.coe_toNNReal _ (Real.rpow_nonneg hδ.le _)]
  have hT_lip_rescaled : LipschitzWith ((δ ^ (α : ℝ)).toNNReal *
      (C_hol * (‖f‖₊ + ‖f‖₊)) * (δ⁻¹).toNNReal) (TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1)) := by
    rw [hT_eq]; exact (hsmul_lip.comp hT_lip).comp haff_lip
  have hV_cont : Continuous V := by
    rw [hV_eq]; exact (continuous_const (y := (δ : ℝ) ^ (α : ℝ))).smul
      (hG_cont.comp (by fun_prop : Continuous fun w : ℂ ↦ (δ⁻¹ : ℝ) • (w - p)))
  exact ⟨hV_cont, ⟨δ ^ (α : ℝ) * (C_sup * (‖f‖₊ + ‖f‖₊) : ℝ≥0), fun w ↦ by
      rw [hV_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
      exact mul_le_mul_of_nonneg_left (hG_sup _) (Real.rpow_nonneg hδ.le _)⟩,
    (by rw [hV_eq]; exact (holderWith_rescale hδ hG_hol).memHolder),
    hT_lip_rescaled.continuous, hT_lip_rescaled.memLittleHolder hα1⟩

/-- The **Vitushkin localization defect**
`V_δ f(w) = ψ_δ(w) (f(w) - f(p)) - T((f - f(p)) \bar∂ψ_δ)(w)` in `TauCeti.HolderSpace α ℂ ℂ`. -/
def vitushkinLocalizeDefect {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (p : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : TauCeti.HolderSpace α ℂ ℂ) : TauCeti.HolderSpace α ℂ ℂ :=
  have hprops := vitushkinDefect_properties hα0 hα1 p hδ f
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hprops.1
      (Classical.choose hprops.2.1) (Classical.choose_spec hprops.2.1))
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hprops.2.2.1)

/-- Pointwise formula for `vitushkinLocalizeDefect`. -/
@[simp]
theorem vitushkinLocalizeDefect_apply {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (p : ℂ) {δ : ℝ} (hδ : 0 < δ) (f : TauCeti.HolderSpace α ℂ ℂ) (w : ℂ) :
    vitushkinLocalizeDefect hα0 hα1 p hδ f w =
      vitushkinCutoff p δ w * (f w - f p) -
        TauCeti.cauchyTransform
          (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) w := by
  change (TauCeti.HolderSpace.ofBoundedContinuousFunction _ _) w = _
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]; rfl

/-- The **Vitushkin localization approximant** `g_δ = f - V_δ f` in
`TauCeti.HolderSpace α ℂ ℂ`. -/
def vitushkinLocalizeBump {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (p : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : TauCeti.HolderSpace α ℂ ℂ) : TauCeti.HolderSpace α ℂ ℂ :=
  f - vitushkinLocalizeDefect hα0 hα1 p hδ f

/-- The approximant `vitushkinLocalizeBump` equals `f - vitushkinLocalizeDefect`. -/
theorem vitushkinLocalizeBump_eq_sub {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (p : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : TauCeti.HolderSpace α ℂ ℂ) :
    vitushkinLocalizeBump hα0 hα1 p hδ f = f - vitushkinLocalizeDefect hα0 hα1 p hδ f := by
  rw [vitushkinLocalizeBump]

/-- Pointwise formula for `vitushkinLocalizeBump`. -/
@[simp]
theorem vitushkinLocalizeBump_apply {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (p : ℂ) {δ : ℝ} (hδ : 0 < δ) (f : TauCeti.HolderSpace α ℂ ℂ) (w : ℂ) :
    vitushkinLocalizeBump hα0 hα1 p hδ f w =
      f w - (vitushkinCutoff p δ w * (f w - f p) -
        TauCeti.cauchyTransform
          (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) w) := by
  rw [vitushkinLocalizeBump_eq_sub, TauCeti.HolderSpace.sub_apply, vitushkinLocalizeDefect_apply]

/-! ### 4. Holomorphy on `U ∪ Metric.ball p (δ / 2)` -/

/-- **Holomorphy of the Vitushkin approximant**: if `f` is holomorphic on an open set `U`, then
`vitushkinLocalizeBump hα0 hα1 p hδ f` is holomorphic on `U ∪ Metric.ball p (δ / 2)`. -/
theorem vitushkinLocalize_holomorphic {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {U : Set ℂ} (hU : IsOpen U) {f : TauCeti.HolderSpace α ℂ ℂ}
    (hhol : DifferentiableOn ℂ f U) (p : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (vitushkinLocalizeBump hα0 hα1 p hδ f)
      (U ∪ Metric.ball p (δ / 2)) := by
  let ψ : ℂ → ℂ := vitushkinCutoff p δ
  let s : ℂ → ℂ := fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv ψ ζ 1
  let T : ℂ → ℂ := TauCeti.cauchyTransform s
  let V : ℂ → ℂ := fun w ↦ ψ w * (f w - f p) - T w
  have hprops := vitushkinDefect_properties hα0 hα1 p hδ f
  have hψ_c1 : ContDiff ℝ 1 ψ := vitushkinCutoff_contDiff p δ
  have hdbar_cont : Continuous (fun ζ ↦ TauCeti.conjWirtingerDeriv ψ ζ 1) := by
    simp only [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    have hd := hψ_c1.continuous_fderiv one_ne_zero; fun_prop
  have hs_supp : Function.support s ⊆ Metric.closedBall p δ := fun ζ hζ ↦ by
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
      exact vitushkinCutoff_of_notMem_ball hδ fun h ↦ hy (Metric.ball_subset_closedBall h)
    exact hζ (by simp [s, show TauCeti.conjWirtingerDeriv ψ ζ 1 = 0 from by
      rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]
      rfl])
  have hs_int : Integrable s volume :=
    ((f.continuous.sub continuous_const).mul hdbar_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ) hs_supp)
  have hV_diff_U : DifferentiableOn ℂ V U := by
    let U_open : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
    have hf_sub_diff : DifferentiableOn ℂ (fun z ↦ f z - f p) U :=
      hhol.sub (differentiableOn_const (f p))
    have hweak_prod := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume)
      (Ω := U_open) (hψ_c1.contDiffOn.mul ((hf_sub_diff.contDiffOn hU).restrict_scalars ℝ) :
        ContDiffOn ℝ 1 (fun z ↦ ψ z * (f z - f p)) U_open)
    have hae_d : (fun z ↦ TauCeti.conjWirtingerDeriv (fun y ↦ ψ y * (f y - f p)) z 1)
        =ᵐ[volume.restrict U_open] s := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U_open.isOpen.measurableSet]
      refine Eventually.of_forall fun z hz ↦ ?_
      have hf_diff_z := hf_sub_diff.differentiableAt (hU.mem_nhds hz)
      rw [TauCeti.conjWirtingerDeriv_fun_mul (hψ_c1.differentiable one_ne_zero z)
        (hf_diff_z.restrictScalars ℝ)]
      simp only [hf_diff_z.conjWirtingerDeriv_eq_zero, smul_zero, zero_add, smul_apply,
        smul_eq_mul, s]
    have hweak0 := (hweak_prod.congr_ae_deriv hae_d).sub
      (TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hs_int U_open)
    rw [sub_self] at hweak0
    exact hweak0.differentiableOn hprops.1.continuousOn
  have hg_diff_U := (hhol.sub hV_diff_U).congr
    fun z _ ↦ vitushkinLocalizeBump_apply hα0 hα1 p hδ f z
  have hT_diff_B : DifferentiableOn ℂ T (Metric.ball p (δ / 2)) := by
    let B_open : TopologicalSpace.Opens ℂ := ⟨Metric.ball p (δ / 2), Metric.isOpen_ball⟩
    have hae_d : s =ᵐ[volume.restrict B_open] (0 : ℂ → ℂ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' B_open.isOpen.measurableSet]
      refine Eventually.of_forall fun ζ hζ ↦ ?_
      have hev : ψ =ᶠ[𝓝 ζ] fun _ ↦ (1 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with y hy
        exact vitushkinCutoff_of_mem_closedBall hδ (Metric.ball_subset_closedBall hy)
      simp [s, show TauCeti.conjWirtingerDeriv ψ ζ 1 = 0 from by
        rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero]
        rfl]
    exact ((TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hs_int B_open).congr_ae_deriv
      hae_d).differentiableOn hprops.2.2.2.1.continuousOn
  have hg_diff_B : DifferentiableOn ℂ (vitushkinLocalizeBump hα0 hα1 p hδ f)
      (Metric.ball p (δ / 2)) := by
    refine ((differentiableOn_const (f p)).add hT_diff_B).congr fun z hz ↦ ?_
    rw [vitushkinLocalizeBump_apply]
    have hψ1 : ψ z = 1 := vitushkinCutoff_of_mem_closedBall hδ (Metric.ball_subset_closedBall hz)
    change f z - (ψ z * (f z - f p) - T z) = f p + T z
    rw [hψ1, one_mul]; ring
  intro w hw; rcases hw with hwU | hwB
  · exact (hg_diff_U.differentiableAt (hU.mem_nhds hwU)).differentiableWithinAt
  · exact (hg_diff_B.differentiableAt (Metric.isOpen_ball.mem_nhds hwB)).differentiableWithinAt

/-! ### 5. Preservation of `littleHolder` and quantitative `C^{0,α}` approximation -/

private lemma memLittleHolder_mul_of_bounded {α : ℝ≥0} {a b : ℂ → ℂ} {M_a M_b : ℝ}
    (ha_mem : TauCeti.MemLittleHolder α a) (hb_mem : TauCeti.MemLittleHolder α b)
    (ha_bound : ∀ z, ‖a z‖ ≤ M_a) (hb_bound : ∀ z, ‖b z‖ ≤ M_b) :
    TauCeti.MemLittleHolder α (fun z ↦ a z * b z) := by
  have hMa : 0 ≤ M_a := (norm_nonneg (a 0)).trans (ha_bound 0)
  have hMb : 0 ≤ M_b := (norm_nonneg (b 0)).trans (hb_bound 0)
  have hscale : ∀ M ε d : ℝ, 0 ≤ M → 0 ≤ ε → 0 ≤ d →
      M * (ε / (2 * (M + 1)) * d) ≤ ε / 2 * d := fun M ε d hM hε hd ↦ by
    rw [show M * (ε / (2 * (M + 1)) * d) = (M / (M + 1)) * (ε / 2 * d) from by
      field_simp [show M + 1 ≠ 0 by linarith]]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
      (by positivity)).trans_eq (one_mul _)
  rw [TauCeti.memLittleHolder_iff] at ha_mem hb_mem ⊢; intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hb_mem (ε / (2 * (M_a + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := ha_mem (ε / (2 * (M_b + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hxy ↦ ?_⟩
  rw [dist_eq_norm, show a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y by ring]
  have h1 : ‖a x * (b x - b y)‖ ≤ ε / 2 * dist x y ^ (α : ℝ) := by
    rw [norm_mul, ← dist_eq_norm (b x) (b y)]
    exact (mul_le_mul (ha_bound x) (h₁ x y (hxy.trans_le (min_le_left _ _))) dist_nonneg hMa).trans
      (hscale M_a ε _ hMa hε.le (by positivity))
  have h2 : ‖(a x - a y) * b y‖ ≤ ε / 2 * dist x y ^ (α : ℝ) := by
    rw [norm_mul, ← dist_eq_norm (a x) (a y), mul_comm]
    exact (mul_le_mul (hb_bound y) (h₂ x y (hxy.trans_le (min_le_right _ _)))
      dist_nonneg hMb).trans (hscale M_b ε _ hMb hε.le (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The Vitushkin approximant `vitushkinLocalizeBump` preserves membership in the little Hölder
space `TauCeti.HolderSpace.littleHolder α ℂ ℂ`. -/
theorem vitushkinLocalizeBump_mem_littleHolder {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (p : ℂ) {δ : ℝ} (hδ : 0 < δ) {f : TauCeti.HolderSpace α ℂ ℂ}
    (hf : f ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ) :
    vitushkinLocalizeBump hα0 hα1 p hδ f ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ := by
  rw [TauCeti.HolderSpace.mem_littleHolder_iff, TauCeti.memLittleHolder_iff] at hf ⊢
  obtain ⟨L_ψ, hL_ψ⟩ := (vitushkinCutoff_contDiff p δ).lipschitzWith_of_hasCompactSupport
    (vitushkinCutoff_hasCompactSupport hδ) one_ne_zero
  have hterm1 := memLittleHolder_mul_of_bounded (M_a := 1) (M_b := 2 * ‖f‖)
    (hL_ψ.memLittleHolder hα1) (by
      rw [TauCeti.memLittleHolder_iff]; intro ε hε; obtain ⟨r, hr, hrf⟩ := hf ε hε
      exact ⟨r, hr, fun x y hxy ↦ by simpa only [dist_sub_right] using hrf x y hxy⟩)
    (fun z ↦ norm_unitBumpC_le_one ((δ⁻¹ : ℝ) • (z - p)))
    fun z ↦ (norm_sub_le (f z) (f p)).trans (by linarith [f.norm_apply_le z, f.norm_apply_le p])
  have hV_mem : TauCeti.MemLittleHolder α (vitushkinLocalizeDefect hα0 hα1 p hδ f) := by
    rw [show (vitushkinLocalizeDefect hα0 hα1 p hδ f : ℂ → ℂ) =
      (fun w ↦ vitushkinCutoff p δ w * (f w - f p)) - TauCeti.cauchyTransform
        (fun ζ ↦ (f ζ - f p) * TauCeti.conjWirtingerDeriv (vitushkinCutoff p δ) ζ 1) from
      funext (vitushkinLocalizeDefect_apply hα0 hα1 p hδ f)]
    exact hterm1.sub (vitushkinDefect_properties hα0 hα1 p hδ f).2.2.2.2
  have hg_mem := (TauCeti.memLittleHolder_iff.mpr hf).sub hV_mem
  rw [TauCeti.memLittleHolder_iff] at hg_mem
  intro ε hε; obtain ⟨r, hr, hrg⟩ := hg_mem ε hε
  exact ⟨r, hr, fun x y hxy ↦ by simpa only [vitushkinLocalizeBump_eq_sub,
    TauCeti.HolderSpace.sub_apply, Pi.sub_apply] using hrg x y hxy⟩

/-- **Vitushkin approximation in `h^{0,α}(ℂ)`**: every function `f` in the little Hölder space
`TauCeti.HolderSpace.littleHolder α ℂ ℂ` (`0 < α < 1`) that is holomorphic on an open set `U` can
be approximated arbitrarily closely in the `C^{0,α}` norm by a little Hölder function `g` that is
holomorphic on an open neighborhood of `U ∪ {p}`. -/
theorem exists_littleHolder_differentiableOn_nhds_union_singleton
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {U : Set ℂ} (hU : IsOpen U)
    {f : TauCeti.HolderSpace α ℂ ℂ}
    (hf : f ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ)
    (hhol : DifferentiableOn ℂ f U) (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : TauCeti.HolderSpace α ℂ ℂ,
      g ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
      (∃ V : Set ℂ, IsOpen V ∧ U ∪ {p} ⊆ V ∧ DifferentiableOn ℂ g V) ∧
      ‖f - g‖ < ε := by
  obtain ⟨C_sup, C_hol, hG⟩ := fixed_scale_defect_bounds hα0 hα1
  let C_tot : ℝ := 2 * ((C_sup : ℝ) + (C_hol : ℝ)) + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  let η : ℝ := ε / (2 * C_tot)
  have hη_pos : 0 < η := by positivity
  let η₀ : ℝ≥0 := ⟨η, hη_pos.le⟩
  obtain ⟨r₀, hr₀, hrf⟩ := TauCeti.memLittleHolder_iff.mp
    (TauCeti.HolderSpace.mem_littleHolder_iff.mp hf) η hη_pos
  let δ : ℝ := min (r₀ / 3) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_rpow : δ ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hδ_pos.le (min_le_right _ _) α.coe_nonneg
  obtain ⟨hF_sup, hF_hol⟩ := rescaledOsc_bounds_of_dist_lt (α := α) (p := p) (r₀ := r₀) (η := η₀)
    (f := (f : ℂ → ℂ)) hδ_pos (by linarith [min_le_left (r₀ / 3) 1]) hrf
  obtain ⟨-, hG_sup, hG_hol, -⟩ := hG hF_sup hF_hol
  let g := vitushkinLocalizeBump hα0 hα1 p hδ_pos f
  refine ⟨g, vitushkinLocalizeBump_mem_littleHolder hα0 hα1 p hδ_pos hf,
    ⟨U ∪ Metric.ball p (δ / 2), hU.union Metric.isOpen_ball, Set.union_subset Set.subset_union_left
      (Set.singleton_subset_iff.mpr (Set.mem_union_right U (Metric.mem_ball_self
        (half_pos hδ_pos)))), vitushkinLocalize_holomorphic hα0 hα1 hU hhol p hδ_pos⟩, ?_⟩
  rw [show f - g = vitushkinLocalizeDefect hα0 hα1 p hδ_pos f from by
    dsimp only [g]; rw [vitushkinLocalizeBump_eq_sub, sub_sub_cancel]]
  have hV_sup : ∀ w, ‖vitushkinLocalizeDefect hα0 hα1 p hδ_pos f w‖ ≤
      (C_sup : ℝ) * (2 * η) := fun w ↦ by
    rw [vitushkinLocalizeDefect_apply, rescaled_defect_eq (α := α) p hδ_pos f w,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ_pos.le _)]
    have hGw := hG_sup ((δ⁻¹ : ℝ) • (w - p)); rw [show (η₀ : ℝ) = η from rfl, ← two_mul] at hGw
    exact (mul_le_mul hδ_rpow hGw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hV_hol : HolderWith (C_hol * (η₀ + η₀)) α
      (vitushkinLocalizeDefect hα0 hα1 p hδ_pos f) := by
    rw [show (vitushkinLocalizeDefect hα0 hα1 p hδ_pos f : ℂ → ℂ) =
      fun w ↦ (δ : ℝ) ^ (α : ℝ) •
        (unitBumpC ((δ⁻¹ : ℝ) • (w - p)) * rescaledOsc α p δ f ((δ⁻¹ : ℝ) • (w - p)) -
          TauCeti.cauchyTransform
            (fun u ↦ rescaledOsc α p δ f u * unitBumpDbar u) ((δ⁻¹ : ℝ) • (w - p))) from
      funext fun w ↦ by
        rw [vitushkinLocalizeDefect_apply, rescaled_defect_eq (α := α) p hδ_pos f w]]
    exact holderWith_rescale hδ_pos hG_hol
  calc ‖vitushkinLocalizeDefect hα0 hα1 p hδ_pos f‖
      ≤ (C_sup : ℝ) * (2 * η) + (C_hol * (η₀ + η₀) : ℝ≥0) :=
        TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (by positivity) hV_sup hV_hol
    _ = 2 * ((C_sup : ℝ) + (C_hol : ℝ)) * η := by
        simp only [NNReal.coe_mul, NNReal.coe_add, show (η₀ : ℝ) = η from rfl]; ring
    _ < C_tot * η := by dsimp only [C_tot]; nlinarith [hη_pos]
    _ = ε / 2 := by dsimp only [η]; field_simp [hC_tot_pos.ne']
    _ < ε := half_lt_self hε

/-! ### 6. Intended-domain non-vacuity check -/

/-- **Non-vacuity check**: on `U = Metric.ball (0 : ℂ) 1` and boundary point `p = 1`, a compactly
supported smooth bump shifted to `2` belongs to `littleHolder (1 / 2) ℂ ℂ`, vanishes identically
on `U` (hence is holomorphic on `U`), is non-constant on every neighborhood of `1`, and yet admits
arbitrary `C^{0, 1/2}`-close little Hölder approximations holomorphic on an open neighborhood of
`U ∪ {1}`. -/
theorem vitushkin_nonvacuity_check :
    let α : ℝ≥0 := 1 / 2
    let U : Set ℂ := Metric.ball (0 : ℂ) 1
    let p : ℂ := 1
    ∃ f : TauCeti.HolderSpace α ℂ ℂ,
      f ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧ DifferentiableOn ℂ f U ∧
      (∀ r > 0, ¬ (∀ z ∈ Metric.ball p r, f z = f p)) ∧
      ∀ ε > 0, ∃ g : TauCeti.HolderSpace α ℂ ℂ,
        g ∈ TauCeti.HolderSpace.littleHolder α ℂ ℂ ∧
        (∃ V : Set ℂ, IsOpen V ∧ U ∪ {p} ⊆ V ∧ DifferentiableOn ℂ g V) ∧ ‖f - g‖ < ε := by
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let f₀ : ℂ → ℂ := fun z ↦ unitBumpC (z - 2)
  have hf₀_smooth : ContDiff ℝ 1 f₀ :=
    (unitBumpC_contDiff.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  obtain ⟨L, hL⟩ := hf₀_smooth.lipschitzWith_of_hasCompactSupport
    (unitBumpC_hasCompactSupport.comp_homeomorph (Homeomorph.subRight (2 : ℂ))) one_ne_zero
  have hf₀_bound : ∀ z, ‖f₀ z‖ ≤ 1 := fun z ↦ norm_unitBumpC_le_one (z - 2)
  let f : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup f₀ hf₀_smooth.continuous 1 hf₀_bound)
      (holderOnWith_univ.mp ((hL.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le
        (M := (1 : ℝ≥0)) (fun x _ ↦ hf₀_bound x) hα1.le)).memHolder
  have hf_eq : ∀ z, f z = f₀ z := fun z ↦
    (TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ z).trans rfl
  have hf_little : f ∈ TauCeti.HolderSpace.littleHolder (1 / 2 : ℝ≥0) ℂ ℂ := by
    rw [TauCeti.HolderSpace.mem_littleHolder_iff, funext hf_eq]; exact hL.memLittleHolder hα1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
    refine (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ ?_
    rw [hf_eq]; refine unitBumpC_eq_zero_of_notMem_ball fun hball ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz hball
    have h2 : ‖(2 : ℂ)‖ ≤ ‖z‖ + ‖z - 2‖ :=
      (show ‖(2 : ℂ)‖ = ‖z - (z - 2)‖ from by ring_nf).trans_le (norm_sub_le _ _)
    norm_num at h2; linarith
  refine ⟨f, hf_little, hf_diff, ?_, fun ε hε ↦
    exists_littleHolder_differentiableOn_nhds_union_singleton hα0 hα1 Metric.isOpen_ball
      hf_little hf_diff 1 hε⟩
  intro r hr hconst; set t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  let w : ℂ := 1 + (t : ℂ)
  have hw_ball : w ∈ Metric.ball (1 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, show w - 1 = (t : ℂ) from by simp [w],
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr)
  have hfw_ne : f w ≠ f 1 := by
    rw [hf_eq, hf_eq]; dsimp only [f₀]
    rw [show unitBumpC (1 - 2) = 0 from unitBumpC_eq_zero_of_notMem_ball
      (by simp [Metric.mem_ball, dist_eq_norm]; norm_num)]
    have hpos : 0 < unitBump (w - 2) := unitBump.pos_of_mem_ball (by
      rw [show unitBump.rOut = 1 from rfl, Metric.mem_ball, dist_zero_right,
        show w - 2 = -((1 - t : ℝ) : ℂ) from by simp only [w]; push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    simpa only [unitBumpC] using Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hfw_ne (hconst w hw_ball)

end Complex
