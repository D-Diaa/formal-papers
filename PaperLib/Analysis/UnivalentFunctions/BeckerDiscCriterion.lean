module

public import PaperLib.Analysis.Complex.PreSchwarzian.Basic

import PaperLib.Analysis.Complex.BeckerPommerenke
import PaperLib.Analysis.Complex.BeckerUnivalence
import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
import PaperLib.Topology.Maps.Proper
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering

/-!
# Becker's Unit-Disc Univalence Criterion and Unnormalized Pre-Schwarzian Bound

Proves Becker's 1972 univalence criterion on the open unit disc `Metric.ball (0 : ℂ) 1` via the
Becker–Pommerenke reflection extension, covering-map injectivity, and radial rescaling, together
with the unnormalized pre-Schwarzian bound `preSchwarzianNorm f ≤ 6` for any holomorphic injection
on `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `Complex.injOn_ball_of_becker_bound`: Becker's disc univalence criterion: a holomorphic function
  `f` on `Metric.ball (0 : ℂ) 1` with `deriv f z ≠ 0` and
  `(1 - ‖z‖ ^ 2) * ‖z * preSchwarzian f z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1` is injective
  on `Metric.ball (0 : ℂ) 1`.
- `Complex.IsNormalizedAnalytic.isSchlicht_of_becker_bound`: normalized schlicht specialization for
  `IsNormalizedAnalytic f`.
- `Complex.isPreSchwarzianBoundedBy_six_of_injOn`,
  `Complex.hasFinitePreSchwarzianNorm_of_injOn`,
  `Complex.preSchwarzianNorm_le_six_of_injOn`: unnormalized Becker–Pommerenke bound
  `preSchwarzianNorm f ≤ 6` for any injective holomorphic function on `Metric.ball (0 : ℂ) 1`.
- `Complex.becker_bound_id`, `Complex.injOn_ball_add_quarter_sq`,
  `Complex.not_injOn_ball_exp_eight_mul`: positive and negative witnesses.
-/

public section

namespace Complex
open PaperLib.Complex

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Unnormalized pre-Schwarzian bound for injective holomorphic maps -/

section UnnormalizedPreSchwarzian

private lemma preSchwarzian_affine_norm_eq {f : ℂ → ℂ} {z₀ c : ℂ} (hc : c ≠ 0)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (preSchwarzian (fun w ↦ (f w - z₀) / c)) (preSchwarzian f) (Metric.ball 0 1) := by
  intro z hz
  have hdiff_d : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun u ↦ (f u - z₀) / c) w = deriv f w / c := fun w hw ↦ by
    have hfw := (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    exact ((hfw.sub_const z₀).div_const c).deriv
  have hev : deriv (fun u ↦ (f u - z₀) / c) =ᶠ[𝓝 z] fun u ↦ deriv f u / c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdiff_d
  have hd2_at : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  rw [preSchwarzian_apply, preSchwarzian_apply, hev.deriv_eq, (hd2_at.div_const c).deriv,
    hdiff_d z hz]
  field_simp [hc]

/-- **Unnormalized Becker–Pommerenke bound:** every injective holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfies `IsPreSchwarzianBoundedBy f 6`. -/
theorem isPreSchwarzianBoundedBy_six_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1)) :
    IsPreSchwarzianBoundedBy f 6 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj h0
  let F : ℂ → ℂ := fun w ↦ (f w - f 0) / deriv f 0
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (hf.sub (differentiableOn_const (f 0))).div_const (deriv f 0)
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    refine hinj hw₁ hw₂ ?_
    have hmul := congrArg (· * deriv f 0) heq
    dsimp only [F] at hmul
    rw [div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0] at hmul
    exact sub_left_inj.mp hmul
  have hF0 : F 0 = 0 := by simp [F]
  have hdF0 : deriv F 0 = 1 := by
    have hf0 := (hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    rw [show deriv F 0 = deriv f 0 / deriv f 0 from ((hf0.sub_const (f 0)).div_const _).deriv,
      div_self hd0]
  have hF_sch : IsSchlicht F := isSchlicht_iff.mpr ⟨hF_diff, hF_inj, hF0, hdF0⟩
  rw [isPreSchwarzianBoundedBy_iff]
  intro z hz
  rw [← preSchwarzian_affine_norm_eq hd0 hf hz]
  exact isPreSchwarzianBoundedBy_iff.mp
    (PaperLib.Complex.IsSchlicht.isPreSchwarzianBoundedBy_six hF_sch) z hz

/-- Every injective holomorphic function on `Metric.ball (0 : ℂ) 1` has finite pre-Schwarzian
norm. -/
theorem hasFinitePreSchwarzianNorm_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1)) :
    HasFinitePreSchwarzianNorm f :=
  (isPreSchwarzianBoundedBy_six_of_injOn hf hinj).hasFinitePreSchwarzianNorm

/-- Every injective holomorphic function on `Metric.ball (0 : ℂ) 1` satisfies
`preSchwarzianNorm f ≤ 6`. -/
theorem preSchwarzianNorm_le_six_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1)) :
    preSchwarzianNorm f ≤ 6 :=
  (isPreSchwarzianBoundedBy_six_of_injOn hf hinj).preSchwarzianNorm_le

end UnnormalizedPreSchwarzian

/-! ### Becker's univalence criterion via covering reflection -/

section BeckerDisc

private lemma norm_inv_conj_sub_of_norm_eq_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : 1 ≤ ‖w‖) :
    ‖(conj w)⁻¹ - z‖ = ‖w - z‖ / ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hc_w : conj w ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hc_z : conj z ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hz_inv : (conj z)⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num)
  have hid : (conj w)⁻¹ - z = (conj z - conj w) / (conj w * conj z) := by
    conv_lhs => rw [← hz_inv]
    field_simp [hc_w, hc_z]
  rw [hid, norm_div, norm_mul, ← map_sub, norm_conj, norm_conj, norm_conj, hz, mul_one,
    norm_sub_rev]

private lemma norm_becker_factor_ext {z : ℂ} (hz : 1 < ‖z‖) :
    ‖-((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹)‖ = (1 - ‖(conj z)⁻¹‖ ^ 2) * ‖(conj z)⁻¹‖ := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hc_ne : conj z ≠ 0 := by rw [ne_eq, map_eq_zero]; exact norm_pos_iff.mp hz_pos
  have hsub : z - (conj z)⁻¹ = (((‖z‖ ^ 2 - 1 : ℝ) : ℂ)) / conj z := by
    rw [eq_div_iff hc_ne, sub_mul, inv_mul_cancel₀ hc_ne, mul_conj, normSq_eq_norm_sq,
      ofReal_sub, ofReal_one]
  rw [norm_neg, norm_mul, hsub, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by nlinarith : 0 ≤ ‖z‖ ^ 2 - 1),
    norm_inv, norm_pow, norm_conj, norm_inv, norm_conj]
  field_simp [hz_pos.ne']

private lemma injOn_ball_of_strict_becker_extended {F : ℂ → ℂ} {R k : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hF0 : F 0 = 0) (hdF0 : deriv F 0 = 1)
    (hd : ∀ w ∈ Metric.ball (0 : ℂ) R, deriv F w ≠ 0) (hk1 : k < 1)
    (hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖w * preSchwarzian F w‖ ≤ k) :
    Set.InjOn F (Metric.ball 0 1) := by
  let G : ℂ → ℂ := beckerPommerenkeExtension F
  let ι : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then z else (conj z)⁻¹
  let a : ℂ → ℂ := fun z ↦ deriv F (ι z)
  let b : ℂ → ℂ := fun z ↦
    if ‖z‖ ≤ 1 then 0 else -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv F) (conj z)⁻¹
  let D : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ wirtingerMap (a z) (b z)
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R := ball_subset_ball hR.le
  have hcball_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
    closedBall_subset_ball hR
  have hι_mem : ∀ z : ℂ, ι z ∈ Metric.closedBall (0 : ℂ) 1 := fun z ↦ by
    dsimp only [ι]
    split_ifs with h
    · exact mem_closedBall_zero_iff.mpr h
    · rw [mem_closedBall_zero_iff, norm_inv, norm_conj]
      exact (inv_lt_one_of_one_lt₀ (not_le.mp h)).le
  have hF_ball : DifferentiableOn ℂ F (Metric.ball 0 1) := hF.mono hball_sub
  have hdF_contOn : ContinuousOn (deriv F) (Metric.ball 0 R) :=
    (hF.deriv isOpen_ball).continuousOn
  have hddF_contOn : ContinuousOn (deriv (deriv F)) (Metric.ball 0 R) :=
    ((hF.deriv isOpen_ball).deriv isOpen_ball).continuousOn
  have hι_cont : Continuous ι := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
    · have hev : ι =ᶠ[𝓝 z₀] id := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with z hz
        simp [ι, (mem_ball_zero_iff.mp hz).le]
      exact continuousAt_id.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
      rw [show ι z₀ = z₀ by simp [ι, heq.le], dist_eq_norm]
      by_cases hle : ‖z‖ ≤ 1
      · simp only [ι, hle, ↓reduceIte]
        simpa [dist_eq_norm] using hz
      · have hgt' : 1 < ‖z‖ := not_le.mp hle
        simp only [ι, hle, ↓reduceIte]
        rw [norm_inv_conj_sub_of_norm_eq_one heq hgt'.le]
        exact (div_le_self (norm_nonneg _) hgt'.le).trans_lt (by simpa [dist_eq_norm] using hz)
    · have hev : ι =ᶠ[𝓝 z₀] fun z ↦ (conj z)⁻¹ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
        simp [ι, not_le.mpr hz]
      have hz₀_ne : conj z₀ ≠ 0 := by
        rw [ne_eq, map_eq_zero]
        exact norm_pos_iff.mp (zero_lt_one.trans hgt)
      exact ((continuousAt_inv₀ hz₀_ne).comp continuous_conj.continuousAt).congr hev.symm
  have ha_cont : Continuous a :=
    hdF_contOn.comp_continuous hι_cont fun z ↦ hcball_sub (hι_mem z)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hddF_contOn.mono hcball_sub)
  have hb_cont : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
    · have hev : b =ᶠ[𝓝 z₀] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with z hz
        simp [b, (mem_ball_zero_iff.mp hz).le]
      exact continuousAt_const.congr hev.symm
    · have hM_pos : 0 < max M₂ 0 + 1 := by positivity
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (2 * (max M₂ 0 + 1)), by positivity, fun {z} hz ↦ ?_⟩
      rw [show b z₀ = 0 by simp [b, heq.le], dist_zero_right]
      by_cases hle : ‖z‖ ≤ 1
      · simp [b, hle, hε]
      · have hgt' : 1 < ‖z‖ := not_le.mp hle
        simp only [b, hle, ↓reduceIte]
        have hw_mem : (conj z)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_inv, norm_conj]
          exact (inv_lt_one_of_one_lt₀ hgt').le
        have hdd_le : ‖deriv (deriv F) (conj z)⁻¹‖ ≤ max M₂ 0 + 1 :=
          (hM₂ _ hw_mem).trans (by linarith [le_max_left M₂ 0])
        have hz_sub : ‖z - (conj z)⁻¹‖ ≤ 2 * ‖z - z₀‖ := by
          have heq_sub : z - (conj z)⁻¹ = (z - z₀) - ((conj z)⁻¹ - z₀) := by ring
          rw [heq_sub]
          have h1 := norm_sub_le (z - z₀) ((conj z)⁻¹ - z₀)
          rw [norm_inv_conj_sub_of_norm_eq_one heq hgt'.le] at h1
          exact h1.trans (by linarith [div_le_self (norm_nonneg (z - z₀)) hgt'.le])
        have hcz_ge : 1 ≤ ‖conj z ^ 2‖ := by
          rw [norm_pow, norm_conj]
          nlinarith
        rw [norm_mul, norm_neg, norm_mul, norm_inv]
        calc ‖z - (conj z)⁻¹‖ * ‖conj z ^ 2‖⁻¹ * ‖deriv (deriv F) (conj z)⁻¹‖
            ≤ (2 * ‖z - z₀‖) * 1 * (max M₂ 0 + 1) := by
              refine mul_le_mul (mul_le_mul hz_sub (inv_le_one_of_one_le₀ hcz_ge)
                (inv_nonneg.mpr (norm_nonneg _)) (by positivity)) hdd_le (norm_nonneg _)
                (by positivity)
          _ = 2 * (max M₂ 0 + 1) * dist z z₀ := by rw [dist_eq_norm]; ring
          _ < 2 * (max M₂ 0 + 1) * (ε / (2 * (max M₂ 0 + 1))) :=
              mul_lt_mul_of_pos_left hz (by positivity)
          _ = ε := by field_simp [hM_pos.ne']
    · have hev : b =ᶠ[𝓝 z₀]
          fun z ↦ -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv F) (conj z)⁻¹ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
        simp [b, not_le.mpr hz]
      have hz₀_ne : conj z₀ ≠ 0 := by
        rw [ne_eq, map_eq_zero]
        exact norm_pos_iff.mp (zero_lt_one.trans hgt)
      have hι₀ : ContinuousAt (fun z : ℂ ↦ (conj z)⁻¹) z₀ :=
        (continuousAt_inv₀ hz₀_ne).comp continuous_conj.continuousAt
      have hsub_c : ContinuousAt (fun z : ℂ ↦ -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹)) z₀ :=
        ((continuousAt_id.sub hι₀).mul ((continuous_conj.continuousAt.pow 2).inv₀
          (pow_ne_zero 2 hz₀_ne))).neg
      have hdd_c : ContinuousAt (fun z : ℂ ↦ deriv (deriv F) (conj z)⁻¹) z₀ :=
        (hddF_contOn.continuousAt (isOpen_ball.mem_nhds (hcball_sub (by
          rw [mem_closedBall_zero_iff, norm_inv, norm_conj]
          exact (inv_lt_one_of_one_lt₀ hgt).le)))).comp hι₀
      exact (hsub_c.mul hdd_c).congr hev.symm
  have hD_cont : Continuous D := continuous_wirtingerMap.comp (ha_cont.prodMk hb_cont)
  have hG_fderiv : ∀ z : ℂ, HasFDerivAt G (D z) z := by
    intro z₀
    rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
    · have hev : G =ᶠ[𝓝 z₀] F := beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one F hlt
      have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := hball_sub (mem_ball_zero_iff.mpr hlt)
      have hF_at := (hF.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)).hasDerivAt
      have hfd : HasFDerivAt F (D z₀) z₀ := by
        have h1 := hF_at.hasFDerivAt.restrictScalars ℝ
        have hD_eq : (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z₀)).restrictScalars ℝ =
            D z₀ := by
          ext v
          simp [D, a, b, ι, hlt.le, wirtingerMap_apply, mul_comm]
        rwa [hD_eq] at h1
      exact hfd.congr_of_eventuallyEq hev
    · have hG_z₀ : G z₀ = F z₀ := beckerPommerenkeExtension_of_norm_le_one F heq.le
      have hD_z₀ :
          D z₀ = (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z₀)).restrictScalars ℝ := by
        ext v
        simp [D, a, b, ι, heq.le, wirtingerMap_apply, mul_comm]
      rw [hD_z₀, hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := hcball_sub (mem_closedBall_zero_iff.mpr heq.le)
      have hF_at := (hF.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)).hasDerivAt
      have hF_o := Asymptotics.isLittleO_iff.mp hF_at.hasFDerivAt.isLittleO hε2
      rw [eventually_nhds_iff_ball] at hF_o ⊢
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hF_o
      have hdF_c := (hdF_contOn.continuousAt (isOpen_ball.mem_nhds hz₀_mem))
      rw [Metric.continuousAt_iff] at hdF_c
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hdF_c (ε / 4) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun h hh ↦ ?_⟩
      have hh_lt : ‖h‖ < min δ₁ δ₂ := by simpa [mem_ball_zero_iff] using hh
      have hh1 : ‖h‖ < δ₁ := hh_lt.trans_le (min_le_left _ _)
      have hh2 : ‖h‖ < δ₂ := hh_lt.trans_le (min_le_right _ _)
      rw [hG_z₀]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm h (deriv F z₀)]
      by_cases hle : ‖z₀ + h‖ ≤ 1
      · change ‖beckerPommerenkeExtension F (z₀ + h) - F z₀ - deriv F z₀ * h‖ ≤ ε * ‖h‖
        rw [beckerPommerenkeExtension_of_norm_le_one F hle]
        have hF_est := hδ₁ (z₀ + h) (by simpa [Metric.mem_ball, dist_eq_norm] using hh1)
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          add_sub_cancel_left] at hF_est
        rw [mul_comm h (deriv F z₀)] at hF_est
        exact hF_est.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
      · have hgt' : 1 < ‖z₀ + h‖ := not_le.mp hle
        let w : ℂ := (conj (z₀ + h))⁻¹
        have hw_sub : ‖w - z₀‖ ≤ ‖h‖ := by
          have heq_w := norm_inv_conj_sub_of_norm_eq_one heq hgt'.le (w := z₀ + h)
          simp only [add_sub_cancel_left] at heq_w
          exact heq_w ▸ div_le_self (norm_nonneg h) hgt'.le
        have hzw_sub : ‖(z₀ + h) - w‖ ≤ 2 * ‖h‖ := by
          have heq_zw : (z₀ + h) - w = h - (w - z₀) := by ring
          rw [heq_zw]
          exact (norm_sub_le h (w - z₀)).trans (by linarith)
        change ‖beckerPommerenkeExtension F (z₀ + h) - F z₀ - deriv F z₀ * h‖ ≤ ε * ‖h‖
        rw [beckerPommerenkeExtension_of_one_lt_norm F hgt', beckerPommerenkeExterior_apply]
        have hsplit : F w + deriv F w * ((z₀ + h) - w) - F z₀ - deriv F z₀ * h =
            (F w - F z₀ - deriv F z₀ * (w - z₀)) + (deriv F w - deriv F z₀) * ((z₀ + h) - w) := by
          ring
        rw [hsplit]
        have h1 : ‖F w - F z₀ - deriv F z₀ * (w - z₀)‖ ≤ (ε / 2) * ‖h‖ := by
          have hmem : w ∈ Metric.ball z₀ δ₁ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hw_sub.trans_lt hh1
          have hF_est := hδ₁ w hmem
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hF_est
          rw [mul_comm (w - z₀) (deriv F z₀)] at hF_est
          exact hF_est.trans (mul_le_mul_of_nonneg_left hw_sub hε2.le)
        have h2 : ‖(deriv F w - deriv F z₀) * ((z₀ + h) - w)‖ ≤ (ε / 2) * ‖h‖ := by
          have hd_lt : ‖deriv F w - deriv F z₀‖ < ε / 4 := by
            simpa [dist_eq_norm] using hδ₂ (by simpa [dist_eq_norm] using hw_sub.trans_lt hh2)
          rw [norm_mul]
          calc ‖deriv F w - deriv F z₀‖ * ‖(z₀ + h) - w‖
              ≤ (ε / 4) * (2 * ‖h‖) :=
                mul_le_mul hd_lt.le hzw_sub (norm_nonneg _) (by positivity)
            _ = (ε / 2) * ‖h‖ := by ring
        exact (norm_add_le _ _).trans (by linarith)
    · have hev : G =ᶠ[𝓝 z₀] beckerPommerenkeExterior F :=
        beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm F hgt
      have hdiff_ext := differentiableAt_beckerPommerenkeExterior hF_ball hgt
      have hD_eq : fderiv ℝ (beckerPommerenkeExterior F) z₀ = D z₀ := by
        ext v
        rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
          planarWirtingerDeriv_beckerPommerenkeExterior hF_ball hgt,
          planarWirtingerDerivBar_beckerPommerenkeExterior hF_ball hgt, wirtingerMap_apply]
        simp [a, b, ι, not_le.mpr hgt]
      exact (hD_eq ▸ hdiff_ext.hasFDerivAt).congr_of_eventuallyEq hev
  have hG_strict : ∀ z : ℂ, HasStrictFDerivAt G (D z) z := fun z ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Filter.Eventually.of_forall hG_fderiv)
      hD_cont.continuousAt
  have hG_local : IsLocalHomeomorph G := by
    refine IsLocalHomeomorph.mk G fun z ↦ ?_
    have hexiv : ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = D z := by
      by_cases hz : ‖z‖ ≤ 1
      · have ha_ne : a z ≠ 0 := hd _ (hcball_sub (hι_mem z))
        refine ⟨wirtingerEquiv (a z) 0 (by simp [norm_pos_iff.mpr ha_ne]), ?_⟩
        dsimp only [D]
        simp [b, hz]
      · have hgt : 1 < ‖z‖ := not_le.mp hz
        let w : ℂ := (conj z)⁻¹
        have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_inv, norm_conj]
          exact inv_lt_one_of_one_lt₀ hgt
        have hdw : deriv F w ≠ 0 := hd w (hball_sub hw_mem)
        have hlt : ‖b z‖ < ‖a z‖ := by
          have hb_norm : ‖b z‖ = (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv F) w‖ := by
            simp only [b, hz, ↓reduceIte, norm_mul, norm_becker_factor_ext hgt, w, mul_assoc]
          have hbecker_w := hb w hw_mem
          rw [preSchwarzian_apply, ← mul_div_assoc, norm_div, ← mul_div_assoc,
            div_le_iff₀ (norm_pos_iff.mpr hdw)] at hbecker_w
          rw [hb_norm, show a z = deriv F w by simp [a, ι, hz, w]]
          exact hbecker_w.trans_lt
            ((mul_lt_mul_of_pos_right hk1 (norm_pos_iff.mpr hdw)).trans_eq (one_mul _))
        refine ⟨wirtingerEquiv (a z) (b z) hlt, ?_⟩
        simp [D]
    obtain ⟨e, he⟩ := hexiv
    have hs : HasStrictFDerivAt G (e : ℂ →L[ℝ] ℂ) z := he ▸ hG_strict z
    exact ⟨hs.toOpenPartialHomeomorph G, hs.mem_toOpenPartialHomeomorph_source,
      fun _ _ ↦ (congr_fun hs.toOpenPartialHomeomorph_coe _).symm⟩
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun z ↦ (hG_fderiv z).continuousAt
  have hcoercive : Tendsto (fun z : ℂ ↦ ‖G z‖) (cobounded ℂ) atTop := by
    have hinv_0 : Tendsto (fun z : ℂ ↦ (conj z)⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).congr fun z ↦ by simp)
    have hF_0 : Tendsto (fun z : ℂ ↦ F (conj z)⁻¹) (cobounded ℂ) (𝓝 0) := by
      simpa only [Function.comp_def, hF0] using
        (hF.differentiableAt (isOpen_ball.mem_nhds (hball_sub
          (mem_ball_self one_pos)))).continuousAt.tendsto.comp hinv_0
    have hdF_0 : Tendsto (fun z : ℂ ↦ deriv F (conj z)⁻¹) (cobounded ℂ) (𝓝 1) := by
      simpa only [Function.comp_def, hdF0] using
        (hdF_contOn.continuousAt (isOpen_ball.mem_nhds (hball_sub
          (mem_ball_self one_pos)))).tendsto.comp hinv_0
    have hF_bd := hF_0.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
    have hdF_bd := hdF_0.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.tendsto_atTop]
    intro C
    have hnorm_ge := Filter.tendsto_atTop.mp (tendsto_norm_cobounded_atTop (E := ℂ))
      (max 2 (2 * (max C 0 + 3)))
    filter_upwards [hF_bd, hdF_bd, hnorm_ge] with z hFz hdFz hz_ge
    have hz_gt2 : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz_ge
    have hz_gt1 : 1 < ‖z‖ := by linarith
    have hzC : 2 * (max C 0 + 3) ≤ ‖z‖ := (le_max_right _ _).trans hz_ge
    have hF_norm : ‖F (conj z)⁻¹‖ < 1 := by simpa [mem_ball_zero_iff] using hFz
    have hdF_norm : (1 / 2 : ℝ) < ‖deriv F (conj z)⁻¹‖ := by
      have h1 : ‖deriv F (conj z)⁻¹ - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using hdFz
      have htri := norm_sub_norm_le (1 : ℂ) (deriv F (conj z)⁻¹)
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hzw_norm : ‖z‖ - 1 ≤ ‖z - (conj z)⁻¹‖ := by
      have htri := norm_sub_norm_le z (conj z)⁻¹
      have hinv_le : ‖(conj z)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_conj]
        exact (inv_lt_one_of_one_lt₀ hz_gt1).le
      linarith
    change C ≤ ‖beckerPommerenkeExtension F z‖
    rw [beckerPommerenkeExtension_of_one_lt_norm F hz_gt1, beckerPommerenkeExterior_apply]
    have htri := norm_sub_norm_le (deriv F (conj z)⁻¹ * (z - (conj z)⁻¹)) (-F (conj z)⁻¹)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul] at htri
    have hprod : (1 / 2 : ℝ) * (‖z‖ - 1) ≤ ‖deriv F (conj z)⁻¹‖ * ‖z - (conj z)⁻¹‖ :=
      mul_le_mul hdF_norm.le hzw_norm (by linarith) (by positivity)
    linarith [le_max_left C 0]
  have hG_proper : IsProperMap G :=
    isProperMap_iff_tendsto_norm_cobounded_atTop.mpr ⟨hG_cont, hcoercive⟩
  have hG_cov : IsCoveringMap G := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hG_proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ ↦ ?_) ?_
    · refine (hG_proper.isCompact_preimage isCompact_singleton).finite ?_
      exact hG_local.isLocalHomeomorphOn.isDiscrete_of_image
        (Set.Subsingleton.isDiscrete
          ((Set.subsingleton_singleton (a := y)).anti (image_preimage_subset G {y})))
    · simpa [preimage_univ, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using hG_local
  intro z₁ hz₁ z₂ hz₂ hFeq
  apply hG_cov.injective
  change beckerPommerenkeExtension F z₁ = beckerPommerenkeExtension F z₂
  rwa [beckerPommerenkeExtension_of_norm_le_one F (mem_ball_zero_iff.mp hz₁).le,
    beckerPommerenkeExtension_of_norm_le_one F (mem_ball_zero_iff.mp hz₂).le]

/-- **Becker's univalence criterion on the unit disc:** if `f : ℂ → ℂ` is complex differentiable on
`Metric.ball (0 : ℂ) 1` with `deriv f z ≠ 0` and `(1 - ‖z‖ ^ 2) * ‖z * preSchwarzian f z‖ ≤ 1`
for all `z ∈ Metric.ball (0 : ℂ) 1`, then `f` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ball_of_becker_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖z * preSchwarzian f z‖ ≤ 1) :
    Set.InjOn f (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  let m : ℝ := max ‖z₁‖ ‖z₂‖
  have hm_nonneg : 0 ≤ m := le_max_of_le_left (norm_nonneg z₁)
  have hm_lt1 : m < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  let r : ℝ := (1 + m) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt1
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hd0 : deriv f 0 ≠ 0 := hd 0 (mem_ball_self one_pos)
  let c : ℂ := (r : ℂ) * deriv f 0
  let F : ℂ → ℂ := fun w ↦ (f ((r : ℂ) * w) - f 0) / c
  have hmaps_fixed : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹, (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc r * ‖w‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hw hr_pos
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 r⁻¹) :=
    ((hf.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hmaps_fixed).sub
      (differentiableOn_const (f 0))).div_const c
  have hF0 : F 0 = 0 := by simp [F]
  have hdF_eq : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹,
      deriv F w = deriv f ((r : ℂ) * w) / deriv f 0 := fun w hw ↦ by
    have hcomp : HasDerivAt (fun u : ℂ ↦ f ((r : ℂ) * u))
        (deriv f ((r : ℂ) * w) * (r : ℂ)) w :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hmaps_fixed w hw))).hasDerivAt.comp w
        (by simpa using (hasDerivAt_id' w).const_mul (r : ℂ))
    rw [((hcomp.sub_const (f 0)).div_const c).deriv]
    dsimp only [c]
    field_simp [hrc, hd0]
  have hdF0 : deriv F 0 = 1 := by
    rw [hdF_eq 0 (mem_ball_self (by linarith)), mul_zero, div_self hd0]
  have hdF_ne : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹, deriv F w ≠ 0 := fun w hw ↦ by
    rw [hdF_eq w hw]
    exact div_ne_zero (hd _ (hmaps_fixed w hw)) hd0
  have hpre_F : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹,
      preSchwarzian F w = (r : ℂ) * preSchwarzian f ((r : ℂ) * w) := fun w hw ↦ by
    have hev : deriv F =ᶠ[𝓝 w] fun u ↦ deriv f ((r : ℂ) * u) / deriv f 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hdF_eq
    have hcomp2 : HasDerivAt (fun u : ℂ ↦ deriv f ((r : ℂ) * u))
        (deriv (deriv f) ((r : ℂ) * w) * (r : ℂ)) w :=
      ((hf.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hmaps_fixed w hw))).hasDerivAt.comp w
        (by simpa using (hasDerivAt_id' w).const_mul (r : ℂ))
    rw [preSchwarzian_apply, hev.deriv_eq, (hcomp2.div_const (deriv f 0)).deriv, hdF_eq w hw,
      preSchwarzian_apply]
    field_simp [hd0, hd _ (hmaps_fixed w hw)]
  have hpre_cont : ContinuousOn (preSchwarzian F) (Metric.closedBall 0 1) := by
    rw [preSchwarzian_def]
    exact ((hF_diff.deriv isOpen_ball).deriv isOpen_ball |>.div (hF_diff.deriv isOpen_ball)
      hdF_ne).continuousOn.mono (closedBall_subset_ball h1r)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hpre_cont
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  let δ : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let k : ℝ := max (1 / 2) (1 - (1 - r ^ 2) * δ ^ 2)
  have hk1 : k < 1 := max_lt (by norm_num) (by
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hpos : 0 < (1 - r ^ 2) * δ ^ 2 := mul_pos h1r2 (sq_pos_of_pos hδ_pos)
    linarith)
  have hF_becker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * preSchwarzian F w‖ ≤ k := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    by_cases hsmall : ‖w‖ ≤ δ
    · have h1w_le : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      have hM_w : ‖preSchwarzian F w‖ ≤ M :=
        (hM₀ w (ball_subset_closedBall hw)).trans (le_max_left M₀ 0)
      have hδ_le : δ ≤ 1 / (2 * (M + 1)) := min_le_right _ _
      have hprod : ‖w‖ * ‖preSchwarzian F w‖ ≤ 1 / 2 := by
        calc ‖w‖ * ‖preSchwarzian F w‖ ≤ δ * M :=
              mul_le_mul hsmall hM_w (norm_nonneg _) hδ_pos.le
          _ ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hδ_le hM_nonneg
          _ ≤ (1 / (2 * (M + 1))) * (M + 1) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [show (0 : ℝ) < M + 1 by linarith]
      rw [norm_mul]
      calc (1 - ‖w‖ ^ 2) * (‖w‖ * ‖preSchwarzian F w‖)
          ≤ 1 * (1 / 2) := mul_le_mul h1w_le hprod (by positivity) zero_le_one
        _ = 1 / 2 := one_mul _
        _ ≤ k := le_max_left _ _
    · have _hlarge : δ < ‖w‖ := not_le.mp hsmall
      have hwr_mem : w ∈ Metric.ball (0 : ℂ) r⁻¹ := ball_subset_ball h1r.le hw
      have hz_mem : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := hmaps_fixed w hwr_mem
      have hz_norm : ‖(r : ℂ) * w‖ = r * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have h1z : 0 < 1 - r ^ 2 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hb_z := hb ((r : ℂ) * w) hz_mem
      rw [hz_norm, mul_pow] at hb_z
      have hzw_eq : (r : ℂ) * w * preSchwarzian f ((r : ℂ) * w) = w * preSchwarzian F w := by
        rw [hpre_F w hwr_mem]
        ring
      rw [hzw_eq] at hb_z
      have hnorm_le : ‖w * preSchwarzian F w‖ ≤ 1 / (1 - r ^ 2 * ‖w‖ ^ 2) :=
        (le_div_iff₀' h1z).mpr hb_z
      have hmul_le : (1 - ‖w‖ ^ 2) * ‖w * preSchwarzian F w‖ ≤
          (1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2) := by
        calc (1 - ‖w‖ ^ 2) * ‖w * preSchwarzian F w‖
            ≤ (1 - ‖w‖ ^ 2) * (1 / (1 - r ^ 2 * ‖w‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hnorm_le h1w.le
          _ = (1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2) := by ring
      have hfrac_le : (1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2) ≤ 1 - (1 - r ^ 2) * δ ^ 2 := by
        have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
        have hgap : (1 - r ^ 2) * δ ^ 2 ≤ 1 - (1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2) := by
          have hid : 1 - (1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2) =
              (1 - r ^ 2) * ‖w‖ ^ 2 / (1 - r ^ 2 * ‖w‖ ^ 2) := by
            rw [eq_div_iff h1z.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1z.ne']
            ring
          rw [hid, le_div_iff₀ h1z]
          have hsq : δ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [hδ_pos.le]
          have hden1 : 1 - r ^ 2 * ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r * ‖w‖)]
          calc (1 - r ^ 2) * δ ^ 2 * (1 - r ^ 2 * ‖w‖ ^ 2)
              ≤ (1 - r ^ 2) * δ ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hden1 (mul_nonneg h1r2_nn (sq_nonneg δ))
            _ = (1 - r ^ 2) * δ ^ 2 := mul_one _
            _ ≤ (1 - r ^ 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hsq h1r2_nn
        linarith
      exact (hmul_le.trans hfrac_le).trans (le_max_right _ _)
  have hF_inj := injOn_ball_of_strict_becker_extended h1r hF_diff hF0 hdF0 hdF_ne hk1
    hF_becker
  have hw₁ : z₁ / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_lt_one hr_pos]
    have hle1 : ‖z₁‖ ≤ m := le_max_left _ _
    dsimp only [r]
    linarith
  have hw₂ : z₂ / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_lt_one hr_pos]
    have hle2 : ‖z₂‖ ≤ m := le_max_right _ _
    dsimp only [r]
    linarith
  have hFeq : F (z₁ / (r : ℂ)) = F (z₂ / (r : ℂ)) := by
    simp only [F, mul_div_cancel₀ _ hrc, hfeq]
  have hweq := hF_inj hw₁ hw₂ hFeq
  exact hne (by simpa [mul_div_cancel₀ _ hrc] using congrArg ((r : ℂ) * ·) hweq)

/-- **Normalized schlicht specialization of Becker's disc criterion:** every `IsNormalizedAnalytic`
function satisfying `deriv f z ≠ 0` and `(1 - ‖z‖ ^ 2) * ‖z * preSchwarzian f z‖ ≤ 1` on
`Metric.ball (0 : ℂ) 1` belongs to `Complex.IsSchlicht`. -/
theorem IsNormalizedAnalytic.isSchlicht_of_becker_bound {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖z * preSchwarzian f z‖ ≤ 1) :
    IsSchlicht f :=
  isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨hf, injOn_ball_of_becker_bound hf.differentiableOn hd hb⟩

end BeckerDisc

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: the identity map satisfies Becker's bound on `Metric.ball (0 : ℂ) 1`. -/
theorem becker_bound_id (z : ℂ) :
    (1 - ‖z‖ ^ 2) * ‖z * preSchwarzian id z‖ ≤ 1 := by
  simp [preSchwarzian_id]

private lemma hasDerivAt_add_quarter_sq (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 2) (1 + (1 / 2 : ℂ) * w) w := by
  have h := (hasDerivAt_id w).add ((hasDerivAt_pow 2 w).const_mul (1 / 4 : ℂ))
  refine h.congr_deriv ?_
  ring

/-- Nontrivial positive witness: `z ↦ z + (1 / 4) z ^ 2` satisfies Becker's bound and is therefore
injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ball_add_quarter_sq :
    Set.InjOn (fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 2) (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun w _ ↦ (hasDerivAt_add_quarter_sq w).differentiableAt.differentiableWithinAt
  have hd_eq : ∀ w : ℂ, deriv f w = 1 + (1 / 2 : ℂ) * w :=
    fun w ↦ (hasDerivAt_add_quarter_sq w).deriv
  have hnorm_lb : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) < ‖1 + (1 / 2 : ℂ) * w‖ := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have htri := norm_sub_norm_le (1 : ℂ) (-((1 / 2 : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      at htri
    linarith
  have hd_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 := by
    intro w hw h0
    rw [hd_eq w] at h0
    have hlb := hnorm_lb w hw
    rw [h0, norm_zero] at hlb
    linarith
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖w * preSchwarzian f w‖ ≤ 1 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hdd : deriv (deriv f) w = (1 / 2 : ℂ) := by
      rw [show deriv f = fun u ↦ 1 + (1 / 2 : ℂ) * u from funext hd_eq]
      have h : HasDerivAt (fun u : ℂ ↦ 1 + (1 / 2 : ℂ) * u) ((1 / 2 : ℂ) * 1) w :=
        ((hasDerivAt_id w).const_mul (1 / 2 : ℂ)).const_add 1
      rw [h.deriv, mul_one]
    have hden_lb := hnorm_lb w hw
    rw [preSchwarzian_apply, hdd, hd_eq w, norm_mul, norm_div,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hdiv_le : (1 / 2 : ℝ) / ‖1 + (1 / 2 : ℂ) * w‖ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc (1 - ‖w‖ ^ 2) * (‖w‖ * ((1 / 2 : ℝ) / ‖1 + (1 / 2 : ℂ) * w‖))
        ≤ 1 * (1 * 1) := by
          refine mul_le_mul (by nlinarith [norm_nonneg w])
            (mul_le_mul hw1.le hdiv_le (by positivity) zero_le_one) (by positivity) zero_le_one
      _ = 1 := by norm_num
  exact injOn_ball_of_becker_bound hf hd_ne hb

/-- Negative witness: `z ↦ Complex.exp (8 * z)` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1` yet fails injectivity on `Metric.ball (0 : ℂ) 1` (and violates Becker's
bound). -/
theorem not_injOn_ball_exp_eight_mul :
    ¬ Set.InjOn (fun z : ℂ ↦ Complex.exp (8 * z)) (Metric.ball 0 1) := by
  intro hinj
  let z₀ : ℂ := ((Real.pi / 4 : ℝ) : ℂ) * I
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [z₀, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.pi_lt_four]
  have hfeq : Complex.exp (8 * (0 : ℂ)) = Complex.exp (8 * z₀) := by
    rw [mul_zero, Complex.exp_zero]
    have harg : 8 * z₀ = 2 * Real.pi * I := by
      dsimp only [z₀]
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hzero := hinj (mem_ball_self one_pos) hz₀_mem hfeq
  have him := congrArg Complex.im hzero
  simp only [z₀, zero_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, zero_mul, add_zero]
    at him
  linarith [Real.pi_pos]

end Witnesses

end Complex
