module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Uniform-in-Time and $L^2_t H^1_x$ Slice Energy Bound for Zero-Component Vorticity

Eliminates the time-cutoff $\kappa \to 0^+$ at Lebesgue time slices $t_2 \in (-R'^2, 0)$ in
`energy_eq_sliceConv` and packages the resulting a.e.-in-time $\Phi_{p,M}$ bound and spacetime
gradient bound for Moser iteration in `ZeroSliceVorticity`.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Left-sided approximate identity at Lebesgue points -/

private def bumpKernel (t₂ κ t : ℝ) : ℝ :=
  κ⁻¹ * bump01.normed (volume : Measure ℝ) ((t - (t₂ - κ)) / κ)

private lemma bumpKernel_nonneg {t₂ κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    0 ≤ bumpKernel t₂ κ t :=
  mul_nonneg (inv_pos.mpr hκ).le (bump01.nonneg_normed _)

private lemma bumpKernel_eq_zero_of_notMem {t₂ κ : ℝ} (hκ : 0 < κ) {t : ℝ}
    (ht : t ∉ Ioo (t₂ - κ) t₂) : bumpKernel t₂ κ t = 0 := by
  have harg : (t - (t₂ - κ)) / κ ∉ Ioo (0 : ℝ) 1 := by
    intro ⟨h0, h1⟩
    rw [lt_div_iff₀ hκ, zero_mul] at h0
    rw [div_lt_one hκ] at h1
    exact ht ⟨by linarith, by linarith⟩
  dsimp only [bumpKernel]
  rw [bump01_normed_eq_zero_of_notMem harg, mul_zero]

private lemma continuous_bumpKernel (t₂ κ : ℝ) : Continuous (bumpKernel t₂ κ) :=
  continuous_const.mul ((bump01.contDiff_normed (n := ⊤)).continuous.comp
    ((continuous_id.sub continuous_const).div_const κ))

private lemma integral_bumpKernel_Ioo' {a b t₂ κ : ℝ} (hκ : 0 < κ) (ha : a < t₂ - κ)
    (hb : t₂ < b) : ∫ t in Ioo a b, bumpKernel t₂ κ t = 1 := by
  have h_eq : ∫ t in Ioo a b, bumpKernel t₂ κ t =
      ∫ t in (t₂ - κ)..t₂, bumpKernel t₂ κ t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo (t₂ - κ) t₂
    · have ht1 : t ∈ Ioo a b := ⟨ha.trans ht.1, ht.2.trans hb⟩
      have ht2 : t ∈ Ioc (t₂ - κ) t₂ := ⟨ht.1, ht.2.le⟩
      simp [ht1, ht2]
    · by_cases ht' : t = t₂
      · subst t
        have hz : bumpKernel t₂ κ t₂ = 0 :=
          bumpKernel_eq_zero_of_notMem hκ (fun h ↦ h.2.ne rfl)
        have ht1 : t₂ ∈ Ioo a b := ⟨ha.trans (by linarith), hb⟩
        have ht2 : t₂ ∈ Ioc (t₂ - κ) t₂ := ⟨by linarith, le_rfl⟩
        simp [ht1, ht2, hz]
      · have ht2 : t ∉ Ioc (t₂ - κ) t₂ := fun h ↦ ht ⟨h.1, lt_of_le_of_ne h.2 ht'⟩
        simp only [ht2, not_false_eq_true, indicator_of_notMem]
        by_cases ht1 : t ∈ Ioo a b
        · rw [indicator_of_mem ht1, bumpKernel_eq_zero_of_notMem hκ ht]
        · rw [indicator_of_notMem ht1]
  rw [h_eq]
  dsimp only [bumpKernel]
  rw [intervalIntegral.integral_const_mul]
  have hsub_eq : (fun t : ℝ ↦ bump01.normed (volume : Measure ℝ) ((t - (t₂ - κ)) / κ)) =
      fun t ↦ bump01.normed (volume : Measure ℝ) (t / κ - (t₂ - κ) / κ) := by
    ext t; congr 1; ring
  rw [hsub_eq, intervalIntegral.integral_comp_div hκ.ne'
    (f := fun s ↦ bump01.normed (volume : Measure ℝ) (s - (t₂ - κ) / κ))]
  rw [intervalIntegral.integral_comp_sub_right
    (fun s ↦ bump01.normed (volume : Measure ℝ) s) ((t₂ - κ) / κ)]
  have h1 : t₂ / κ - (t₂ - κ) / κ = 1 := by field_simp [hκ.ne']; ring
  rw [sub_self, h1, integral_bump01_normed_Ioo, smul_eq_mul, mul_one, inv_mul_cancel₀ hκ.ne']

private lemma tendsto_setIntegral_bumpKernel_mul {a b t₂ : ℝ} (ha : a < t₂) (hb : t₂ < b)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Ioo a b) volume)
    (hleb : Tendsto (fun κ : ℝ ↦ ⨍ y in closedBall t₂ κ,
      ‖(Ioo a b).indicator F y - (Ioo a b).indicator F t₂‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun κ : ℝ ↦ ∫ t in Ioo a b, bumpKernel t₂ κ t * F t)
      (𝓝[>] 0) (𝓝 (F t₂)) := by
  obtain ⟨Cb, hCb_pos, hCb⟩ := bump01_normed_bdd
  let F₀ : ℝ → ℝ := (Ioo a b).indicator F
  have ht₂_ab : t₂ ∈ Ioo a b := ⟨ha, hb⟩
  have hFt₂ : F₀ t₂ = F t₂ := by
    dsimp only [F₀]; rw [indicator_of_mem ht₂_ab]
  have h_ev : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      |(∫ t in Ioo a b, bumpKernel t₂ κ t * F t) - F t₂| ≤
        (2 * Cb) * ⨍ y in closedBall t₂ κ, ‖F₀ y - F₀ t₂‖ := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha)] with κ ⟨hκ, hκa⟩
    have hκ_int : ∫ t in Ioo a b, bumpKernel t₂ κ t = 1 :=
      integral_bumpKernel_Ioo' hκ (by linarith) hb
    have h_mul_int : IntegrableOn (fun t ↦ bumpKernel t₂ κ t * F t) (Ioo a b) volume := by
      refine hF.norm.const_mul (κ⁻¹ * Cb) |>.mono'
        ((continuous_bumpKernel t₂ κ).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (bumpKernel_nonneg hκ t)]
      exact mul_le_mul_of_nonneg_left (hCb _) (inv_pos.mpr hκ).le
    have h_const_int : IntegrableOn (fun t ↦ bumpKernel t₂ κ t * F t₂) (Ioo a b) volume := by
      have h_k : IntegrableOn (bumpKernel t₂ κ) (Ioo a b) volume :=
        (continuous_bumpKernel t₂ κ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact h_k.mul_const (F t₂)
    have hdiff : (∫ t in Ioo a b, bumpKernel t₂ κ t * F t) - F t₂ =
        ∫ t in Ioo a b, bumpKernel t₂ κ t * (F t - F t₂) := by
      calc (∫ t in Ioo a b, bumpKernel t₂ κ t * F t) - F t₂
          = (∫ t in Ioo a b, bumpKernel t₂ κ t * F t) -
              (∫ t in Ioo a b, bumpKernel t₂ κ t * F t₂) := by
            rw [integral_mul_const, hκ_int, one_mul]
        _ = ∫ t in Ioo a b, (bumpKernel t₂ κ t * F t - bumpKernel t₂ κ t * F t₂) :=
            (integral_sub h_mul_int h_const_int).symm
        _ = ∫ t in Ioo a b, bumpKernel t₂ κ t * (F t - F t₂) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    rw [hdiff]
    have hF₀_int : IntegrableOn (fun y ↦ ‖F₀ y - F₀ t₂‖)
        (closedBall t₂ κ) volume := by
      have hF₀ : Integrable F₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hF
      have hcst : IntegrableOn (fun _ ↦ F₀ t₂) (closedBall t₂ κ) volume :=
        integrableOn_const (hs := measure_closedBall_lt_top.ne)
      exact (hF₀.integrableOn.sub hcst).norm
    have h_sub_cb : Ioo (t₂ - κ) t₂ ⊆ closedBall t₂ κ := fun t ht ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h_le_ab : |∫ t in Ioo a b, bumpKernel t₂ κ t * (F t - F t₂)| ≤
        (Cb / κ) * ∫ y in closedBall t₂ κ, ‖F₀ y - F₀ t₂‖ := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h_eq_ind : ∫ t in Ioo a b, |bumpKernel t₂ κ t * (F t - F t₂)| =
          ∫ t in closedBall t₂ κ, (Ioo (t₂ - κ) t₂).indicator
            (fun t ↦ |bumpKernel t₂ κ t * (F t - F t₂)|) t := by
        rw [← integral_indicator measurableSet_Ioo,
          ← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Ioo (t₂ - κ) t₂
        · have h1 : t ∈ Ioo a b := ⟨by linarith [ht.1], ht.2.trans hb⟩
          have h2 : t ∈ closedBall t₂ κ := h_sub_cb ht
          simp [ht, h1, h2]
        · by_cases hcb : t ∈ closedBall t₂ κ <;> by_cases ht1 : t ∈ Ioo a b <;>
            simp [ht, hcb, ht1, bumpKernel_eq_zero_of_notMem hκ ht]
      rw [h_eq_ind, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ ?_)
        (hF₀_int.const_mul (Cb / κ)) (Eventually.of_forall fun t ↦ ?_)
      · by_cases ht : t ∈ Ioo (t₂ - κ) t₂
        · rw [indicator_of_mem ht]; positivity
        · simp [ht]
      · by_cases ht : t ∈ Ioo (t₂ - κ) t₂
        · rw [indicator_of_mem ht, abs_mul, abs_of_nonneg (bumpKernel_nonneg hκ t)]
          have ht_ab : t ∈ Ioo a b := ⟨by linarith [ht.1], ht.2.trans hb⟩
          have hkb : bumpKernel t₂ κ t ≤ Cb / κ := by
            calc bumpKernel t₂ κ t
                = κ⁻¹ * bump01.normed volume ((t - (t₂ - κ)) / κ) := rfl
              _ ≤ κ⁻¹ * Cb := mul_le_mul_of_nonneg_left (hCb _) (inv_pos.mpr hκ).le
              _ = Cb / κ := by ring
          have hFeq : |F t - F t₂| = ‖F₀ t - F₀ t₂‖ := by
            dsimp only [F₀]
            rw [indicator_of_mem ht_ab, indicator_of_mem ht₂_ab, Real.norm_eq_abs]
          rw [hFeq]
          exact mul_le_mul_of_nonneg_right hkb (norm_nonneg _)
        · rw [indicator_of_notMem ht]
          exact mul_nonneg (div_nonneg hCb_pos.le hκ.le) (norm_nonneg _)
    have hvol : (volume.real (closedBall t₂ κ)) = 2 * κ := by
      rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
    have havg : (Cb / κ) * ∫ y in closedBall t₂ κ, ‖F₀ y - F₀ t₂‖ =
        (2 * Cb) * ⨍ y in closedBall t₂ κ, ‖F₀ y - F₀ t₂‖ := by
      rw [setAverage_eq, smul_eq_mul, hvol]
      field_simp [hκ.ne']
    exact h_le_ab.trans_eq havg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (h_ev.mono fun κ h ↦ by simpa only [Real.norm_eq_abs] using h) ?_
  have hlim0 : Tendsto (fun κ : ℝ ↦ (2 * Cb) *
      ⨍ y in closedBall t₂ κ, ‖F₀ y - F₀ t₂‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hleb.const_mul (2 * Cb)
  exact hlim0

/-! ### 2. Cutoff derivative and Lebesgue-slice energy inequality -/

private lemma radCutSq_fderiv_bound :
    ∃ C_z : ℝ, 0 < C_z ∧ ∀ {R' R : ℝ}, 1 / 2 ≤ R' → R' < R → R ≤ 3 / 4 →
      (∀ x : Vec3, ‖fderiv ℝ (fun y ↦ (radCut R' R y) ^ 2) x‖ ≤
        2 * C_z / (R - R')) ∧
      (∀ x : Vec3, |Δ (fun y ↦ (radCut R' R y) ^ 2) x| ≤ C_z / (R - R') ^ 2) := by
  obtain ⟨C_z, hCz, hbd⟩ := radCut_fderiv_laplacian_bound
  refine ⟨C_z, hCz, fun {R' R} hR' hRR' hR ↦ ⟨fun x ↦ ?_, (hbd hR' hRR' hR).2⟩⟩
  have hf := ((contDiff_radCut R' R).differentiable (by simp) x).hasFDerivAt
  have hsq : HasFDerivAt (fun y ↦ (radCut R' R y) ^ 2)
      ((2 * radCut R' R x) • fderiv ℝ (radCut R' R) x) x := by
    have hmul : HasFDerivAt (fun y ↦ (radCut R' R y) ^ 2)
        (radCut R' R x • fderiv ℝ (radCut R' R) x +
          radCut R' R x • fderiv ℝ (radCut R' R) x) x := by
      simpa only [pow_two] using hf.fun_mul hf
    refine hmul.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
    abs_of_nonneg (radCut_nonneg R' R x)]
  calc 2 * radCut R' R x * ‖fderiv ℝ (radCut R' R) x‖
      ≤ 2 * 1 * (C_z / (R - R')) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (radCut_le_one R' R x) zero_le_two)
          ((hbd hR' hRR' hR).1 x) (norm_nonneg _) (by positivity)
    _ = 2 * C_z / (R - R') := by ring

private lemma vortHWeight_bdd (p : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ y : ℝ, |vortHWeight p M y| ≤ CH := by
  have hcs : HasCompactSupport (vortHWeight p M) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * M)) (b := 2 * M)) fun w hw ↦
      abs_le.mp (le_of_not_gt fun hgt ↦ hw (vortHWeight_eq_zero_of_le_abs hM hgt.le))
  obtain ⟨B₀, hB₀⟩ :=
    hcs.exists_bound_of_continuous (contDiff_vortHWeight p M).continuous
  refine ⟨max B₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  have hy : |vortHWeight p M y| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ y
  exact hy.trans (le_max_left _ _)

private lemma sliceEnergyBound_rhs_le {v : Spacetime3 → Vec3} {vort vort_r : Spacetime3 → ℝ}
    {R' R r p M : ℝ} (hdiff_pos : 0 < R - R') (hinv_le : 1 / (R - R') ≤ 1 / (R - R') ^ 2)
    (hr : 0 < r) (hp : 7 / 5 ≤ p) {C_z C_t C_e Cψ B : ℝ}
    (hCz : 0 < C_z) (hCt : 0 < C_t) (hCψ_nn : 0 ≤ Cψ)
    (hψ_bdd : ∀ y : ℝ, |vortPsi p M y| ≤ Cψ)
    (hCe_left : C_t + C_z ≤ C_e) (hCe_right : 4 * C_z ≤ C_e)
    {χ₁ : Vec3 → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hΔχ₁_c : Continuous (Δ χ₁))
    (hχ₁_fd_c : ∀ j : Fin 3, Continuous (fun x ↦ fderiv ℝ χ₁ x (single j (1 : ℝ))))
    (hχ₁_nn : ∀ x, 0 ≤ χ₁ x) (hχ₁_le : ∀ x, χ₁ x ≤ 1)
    (hgrad_bd : ∀ x, ‖fderiv ℝ χ₁ x‖ ≤ 2 * C_z / (R - R'))
    (hlap_bd : ∀ x, |Δ χ₁ x| ≤ C_z / (R - R') ^ 2)
    (htramp_bd : ∀ t, |deriv (timeRamp R' R) t| ≤ C_t / (R - R'))
    {χ₂ : ℝ → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_nn : ∀ t, 0 ≤ χ₂ t)
    (hχ₂_le : ∀ t, χ₂ t ≤ 1)
    {S Q_R : Set Spacetime3} (hS_sub : S ⊆ Q_R) (hS_m : MeasurableSet S)
    (hωr_mem_QR : MemLp vort_r 2 (volume.restrict Q_R))
    (hΦ_mem_QR : MemLp (fun z ↦ vortPhi p M (vort_r z)) 2 (volume.restrict Q_R))
    (hΦ_int_QR : IntegrableOn (fun z ↦ vortPhi p M (vort_r z)) Q_R volume)
    (hv_mem_QR : MemLp v 2 (volume.restrict Q_R))
    (hvΦ_int_QR : IntegrableOn (fun z ↦ ‖v z‖ * vortPhi p M (vort_r z)) Q_R volume)
    (hcomm_int_QR : IntegrableOn (fun z ↦
      |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1|)
      Q_R volume)
    (hcomm_raw_m : AEStronglyMeasurable (fun z : Spacetime3 ↦
      spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1)
      (volume.restrict S))
    (hB_eq : B = (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p M (vort_r z)) +
        (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z)) +
        Cψ * ∫ z in Q_R,
          |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ vort (y, z.2)) z.1|) :
    IntegrableOn (fun z ↦ (χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2 +
        (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z))
      S volume ∧
    (∫ z in S, (χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2 +
        (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z)) -
      (∫ z in S, (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
        (spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1)) ≤ B := by
  have hCe_nn : 0 ≤ C_e := by linarith
  have hΦ_S : IntegrableOn (fun z ↦ vortPhi p M (vort_r z)) S volume :=
    hΦ_int_QR.mono_set hS_sub
  let g₁ : Spacetime3 → ℝ := fun z ↦
    (χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2) * vortPhi p M (vort_r z)
  let g₂ : Spacetime3 → ℝ := fun z ↦
    ((v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
      v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z)
  let g₃ : Spacetime3 → ℝ := fun z ↦
    (χ₁ z.1 * χ₂ z.2) * vortPsi p M (vort_r z) *
      (spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1)
  have hg₁_int : IntegrableOn g₁ S volume := by
    have hm1 : AEStronglyMeasurable (fun z : Spacetime3 ↦
        χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2)
        (volume.restrict S) :=
      (((hχ₁_cd.continuous.comp continuous_fst).mul
        (((contDiff_timeRamp R' R).continuous_deriv (by simp)).comp continuous_snd)).add
        ((hΔχ₁_c.comp continuous_fst).mul
          (hχ₂_cd.continuous.comp continuous_snd))).aestronglyMeasurable
    refine (hΦ_S.norm.const_mul (C_t / (R - R') + C_z / (R - R') ^ 2)).mono'
      (hm1.mul (hΦ_mem_QR.mono_measure
        (Measure.restrict_mono hS_sub le_rfl)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (vortPhi_nonneg hp M _),
      abs_of_nonneg (vortPhi_nonneg hp M _)]
    refine mul_le_mul_of_nonneg_right ?_ (vortPhi_nonneg hp M _)
    calc |χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2|
        ≤ |χ₁ z.1 * deriv (timeRamp R' R) z.2| + |Δ χ₁ z.1 * χ₂ z.2| := abs_add_le _ _
      _ = χ₁ z.1 * |deriv (timeRamp R' R) z.2| + |Δ χ₁ z.1| * χ₂ z.2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ₁_nn z.1), abs_of_nonneg (hχ₂_nn z.2)]
      _ ≤ 1 * (C_t / (R - R')) + (C_z / (R - R') ^ 2) * 1 :=
          add_le_add (mul_le_mul (hχ₁_le z.1) (htramp_bd z.2) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hlap_bd z.1) (hχ₂_le z.2) (hχ₂_nn z.2) (by positivity))
      _ = C_t / (R - R') + C_z / (R - R') ^ 2 := by ring
  have hg₂_int : IntegrableOn g₂ S volume := by
    have hvΦ_S := hvΦ_int_QR.mono_set hS_sub
    have hv_S_m (k : Fin 3) :
        AEStronglyMeasurable (fun z : Spacetime3 ↦ v z k) (volume.restrict S) :=
      (memLp_piLp_iff.mp (hv_mem_QR.mono_measure
        (Measure.restrict_mono hS_sub le_rfl)) k).aestronglyMeasurable
    have hm0 := (hv_S_m 0).mul ((hχ₁_fd_c 0).comp continuous_fst).aestronglyMeasurable
    have hm1 := (hv_S_m 1).mul ((hχ₁_fd_c 1).comp continuous_fst).aestronglyMeasurable
    have hm01 := hm0.add hm1
    have hm2 := (hm01.mul (hχ₂_cd.continuous.comp continuous_snd).aestronglyMeasurable).mul
      (hΦ_mem_QR.mono_measure (Measure.restrict_mono hS_sub le_rfl)).aestronglyMeasurable
    refine (hvΦ_S.norm.const_mul (4 * C_z / (R - R'))).mono' hm2 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (vortPhi_nonneg hp M _)),
      abs_of_nonneg (hχ₂_nn z.2), abs_of_nonneg (vortPhi_nonneg hp M _)]
    have hfd_bd (j : Fin 3) : |fderiv ℝ χ₁ z.1 (single j 1)| ≤ 2 * C_z / (R - R') := by
      have h1 := (fderiv ℝ χ₁ z.1).le_opNorm (single j (1 : ℝ))
      rw [Real.norm_eq_abs] at h1
      have hs1 : ‖(single j (1 : ℝ) : Vec3)‖ = 1 := by simp
      rw [hs1, mul_one] at h1
      exact h1.trans (hgrad_bd z.1)
    have hvk (k : Fin 3) : |v z k| ≤ ‖v z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v z) k
    have hv_sum : |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
        v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)| ≤ (4 * C_z / (R - R')) * ‖v z‖ := by
      calc |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
            v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)|
          ≤ |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1)| +
              |v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)| := abs_add_le _ _
        _ = |v z 0| * |fderiv ℝ χ₁ z.1 (single 0 1)| +
              |v z 1| * |fderiv ℝ χ₁ z.1 (single 1 1)| := by rw [abs_mul, abs_mul]
        _ ≤ ‖v z‖ * (2 * C_z / (R - R')) + ‖v z‖ * (2 * C_z / (R - R')) :=
            add_le_add (mul_le_mul (hvk 0) (hfd_bd 0) (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (hvk 1) (hfd_bd 1) (abs_nonneg _) (norm_nonneg _))
        _ = (4 * C_z / (R - R')) * ‖v z‖ := by ring
    calc |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)| * χ₂ z.2 * vortPhi p M (vort_r z)
        ≤ (4 * C_z / (R - R')) * ‖v z‖ * 1 * vortPhi p M (vort_r z) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hv_sum (hχ₂_le z.2) (hχ₂_nn z.2) (by positivity))
            (vortPhi_nonneg hp M _)
      _ = (4 * C_z / (R - R')) * (‖v z‖ * vortPhi p M (vort_r z)) := by ring
  have hg₃_int : IntegrableOn g₃ S volume := by
    have hc_S := hcomm_int_QR.mono_set hS_sub
    have hm_psi := ((contDiff_vortPsi p M).continuous.comp_aestronglyMeasurable
      (hωr_mem_QR.mono_measure (Measure.restrict_mono hS_sub le_rfl)).aestronglyMeasurable)
    have hm_g3 : AEStronglyMeasurable g₃ (volume.restrict S) :=
      ((((hχ₁_cd.continuous.comp continuous_fst).mul
        (hχ₂_cd.continuous.comp continuous_snd)).aestronglyMeasurable.mul hm_psi).mul
        hcomm_raw_m)
    refine (hc_S.norm.const_mul Cψ).mono' hm_g3 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ₁_nn z.1),
      abs_of_nonneg (hχ₂_nn z.2), Real.norm_of_nonneg (abs_nonneg _)]
    have h1 : χ₁ z.1 * χ₂ z.2 * |vortPsi p M (vort_r z)| ≤ Cψ := by
      calc χ₁ z.1 * χ₂ z.2 * |vortPsi p M (vort_r z)|
          ≤ 1 * 1 * Cψ :=
            mul_le_mul (mul_le_mul (hχ₁_le z.1) (hχ₂_le z.2) (hχ₂_nn z.2) zero_le_one)
              (hψ_bdd _) (abs_nonneg _) (by positivity)
        _ = Cψ := by ring
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hg_all : IntegrableOn (fun z ↦
      (χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2 +
        (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z))
      S volume :=
    (hg₁_int.add hg₂_int).congr_fun
      (fun z _ ↦ by simp only [Pi.add_apply, g₁, g₂]; ring) hS_m
  refine ⟨hg_all, ?_⟩
  have h1_bd : ∫ z in S, g₁ z ≤
      (C_e / (R - R') ^ 2) * ∫ z in Q_R, vortPhi p M (vort_r z) := by
    have hS1 : ∫ z in S, g₁ z ≤
        (C_t / (R - R') + C_z / (R - R') ^ 2) * ∫ z in S, vortPhi p M (vort_r z) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg₁_int (hΦ_S.const_mul _) hS_m fun z _ ↦ ?_
      have hle : |χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2| ≤
          C_t / (R - R') + C_z / (R - R') ^ 2 := by
        calc |χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2|
            ≤ |χ₁ z.1 * deriv (timeRamp R' R) z.2| +
                |Δ χ₁ z.1 * χ₂ z.2| := abs_add_le _ _
          _ = χ₁ z.1 * |deriv (timeRamp R' R) z.2| + |Δ χ₁ z.1| * χ₂ z.2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hχ₁_nn z.1), abs_of_nonneg (hχ₂_nn z.2)]
          _ ≤ 1 * (C_t / (R - R')) + (C_z / (R - R') ^ 2) * 1 :=
              add_le_add (mul_le_mul (hχ₁_le z.1) (htramp_bd z.2) (abs_nonneg _) zero_le_one)
                (mul_le_mul (hlap_bd z.1) (hχ₂_le z.2) (hχ₂_nn z.2) (by positivity))
          _ = C_t / (R - R') + C_z / (R - R') ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hle) (vortPhi_nonneg hp M _)
    have hcoef : C_t / (R - R') + C_z / (R - R') ^ 2 ≤ C_e / (R - R') ^ 2 := by
      calc C_t / (R - R') + C_z / (R - R') ^ 2
          = C_t * (1 / (R - R')) + C_z / (R - R') ^ 2 := by ring
        _ ≤ C_t * (1 / (R - R') ^ 2) + C_z / (R - R') ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hinv_le hCt.le) le_rfl
        _ = (C_t + C_z) / (R - R') ^ 2 := by ring
        _ ≤ C_e / (R - R') ^ 2 := div_le_div_of_nonneg_right hCe_left (sq_nonneg _)
    have hS_QR : ∫ z in S, vortPhi p M (vort_r z) ≤ ∫ z in Q_R, vortPhi p M (vort_r z) :=
      setIntegral_mono_set hΦ_int_QR (Eventually.of_forall fun _ ↦ vortPhi_nonneg hp M _)
        hS_sub.eventuallySubset
    have hnn1 : 0 ≤ ∫ z in S, vortPhi p M (vort_r z) :=
      setIntegral_nonneg hS_m fun _ _ ↦ vortPhi_nonneg hp M _
    exact hS1.trans (mul_le_mul hcoef hS_QR hnn1 (by positivity))
  have h2_bd : ∫ z in S, g₂ z ≤
      (C_e / (R - R')) * ∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z) := by
    have hS2 : ∫ z in S, g₂ z ≤
        (4 * C_z / (R - R')) * ∫ z in S, ‖v z‖ * vortPhi p M (vort_r z) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg₂_int ((hvΦ_int_QR.mono_set hS_sub).const_mul _)
        hS_m fun z _ ↦ ?_
      have hfd_bd (j : Fin 3) : |fderiv ℝ χ₁ z.1 (single j 1)| ≤ 2 * C_z / (R - R') := by
        have h1 := (fderiv ℝ χ₁ z.1).le_opNorm (single j (1 : ℝ))
        rw [Real.norm_eq_abs] at h1
        have hs1 : ‖(single j (1 : ℝ) : Vec3)‖ = 1 := by simp
        rw [hs1, mul_one] at h1
        exact h1.trans (hgrad_bd z.1)
      have hvk (k : Fin 3) : |v z k| ≤ ‖v z‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v z) k
      have hv_sum : |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)| ≤ (4 * C_z / (R - R')) * ‖v z‖ := by
        calc |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
              v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)|
            ≤ |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1)| +
                |v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)| := abs_add_le _ _
          _ = |v z 0| * |fderiv ℝ χ₁ z.1 (single 0 1)| +
                |v z 1| * |fderiv ℝ χ₁ z.1 (single 1 1)| := by rw [abs_mul, abs_mul]
          _ ≤ ‖v z‖ * (2 * C_z / (R - R')) + ‖v z‖ * (2 * C_z / (R - R')) :=
              add_le_add (mul_le_mul (hvk 0) (hfd_bd 0) (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul (hvk 1) (hfd_bd 1) (abs_nonneg _) (norm_nonneg _))
          _ = (4 * C_z / (R - R')) * ‖v z‖ := by ring
      have h3 : (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2 ≤
          (4 * C_z / (R - R')) * ‖v z‖ :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (hχ₂_nn z.2)]
          calc |v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
                v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)| * χ₂ z.2
              ≤ ((4 * C_z / (R - R')) * ‖v z‖) * 1 :=
                mul_le_mul hv_sum (hχ₂_le z.2) (hχ₂_nn z.2) (by positivity)
            _ = _ := mul_one _)
      dsimp only [g₂]
      calc (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
            v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2 * vortPhi p M (vort_r z)
          ≤ (4 * C_z / (R - R')) * ‖v z‖ * vortPhi p M (vort_r z) :=
            mul_le_mul_of_nonneg_right h3 (vortPhi_nonneg hp M _)
        _ = (4 * C_z / (R - R')) * (‖v z‖ * vortPhi p M (vort_r z)) := by ring
    have hcoef : 4 * C_z / (R - R') ≤ C_e / (R - R') :=
      div_le_div_of_nonneg_right hCe_right hdiff_pos.le
    have hS_QR : ∫ z in S, ‖v z‖ * vortPhi p M (vort_r z) ≤
        ∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z) :=
      setIntegral_mono_set hvΦ_int_QR
        (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (vortPhi_nonneg hp M _))
        hS_sub.eventuallySubset
    have hnn2 : 0 ≤ ∫ z in S, ‖v z‖ * vortPhi p M (vort_r z) :=
      setIntegral_nonneg hS_m fun _ _ ↦ mul_nonneg (norm_nonneg _) (vortPhi_nonneg hp M _)
    exact hS2.trans (mul_le_mul hcoef hS_QR hnn2 (by positivity))
  have h3_bd : -∫ z in S, g₃ z ≤ Cψ * ∫ z in Q_R,
      |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1| := by
    have hneg : -∫ z in S, g₃ z ≤ ∫ z in S, |g₃ z| :=
      (neg_le_abs _).trans abs_integral_le_integral_abs
    have hS3 : ∫ z in S, |g₃ z| ≤ Cψ * ∫ z in S,
        |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1| := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg₃_int.abs ((hcomm_int_QR.mono_set hS_sub).const_mul Cψ)
        hS_m fun z _ ↦ ?_
      dsimp only [g₃]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ₁_nn z.1), abs_of_nonneg (hχ₂_nn z.2)]
      have h1 : χ₁ z.1 * χ₂ z.2 * |vortPsi p M (vort_r z)| ≤ Cψ := by
        calc χ₁ z.1 * χ₂ z.2 * |vortPsi p M (vort_r z)|
            ≤ 1 * 1 * Cψ :=
              mul_le_mul (mul_le_mul (hχ₁_le z.1) (hχ₂_le z.2) (hχ₂_nn z.2) zero_le_one)
                (hψ_bdd _) (abs_nonneg _) (by positivity)
          _ = Cψ := by ring
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hS_QR := setIntegral_mono_set hcomm_int_QR
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hS_sub.eventuallySubset
    exact hneg.trans (hS3.trans (mul_le_mul_of_nonneg_left hS_QR hCψ_nn))
  have hsplit12 : (∫ z in S, (g₁ z + g₂ z)) = (∫ z in S, g₁ z) + ∫ z in S, g₂ z :=
    integral_add hg₁_int hg₂_int
  have hcongr12 : (∫ z in S, (χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2 +
        (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
          v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z)) =
      ∫ z in S, (g₁ z + g₂ z) := by
    refine setIntegral_congr_fun hS_m fun z _ ↦ ?_
    dsimp only [g₁, g₂]; ring
  rw [hB_eq, hcongr12, hsplit12]
  dsimp only [g₃] at h3_bd
  linarith [h1_bd, h2_bd, h3_bd]

private lemma sliceEnergyBound_step_ev {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0)
    {R' R r p M : ℝ} (hR_pos : 0 < R) (hR'_pos : 0 < R') (hRR' : R' < R) (hR₃ : R < 3 / 4)
    (hdiff_pos : 0 < R - R') (hinv_le : 1 / (R - R') ≤ 1 / (R - R') ^ 2)
    (hr : 0 < r) (hrR : r < 3 / 4 - R) (hp : 7 / 5 ≤ p) (hM : 0 < M)
    {C_z C_t C_e Cψ B : ℝ} (hCz : 0 < C_z) (hCt : 0 < C_t) (hCψ_nn : 0 ≤ Cψ)
    (hψ_bdd : ∀ y : ℝ, |vortPsi p M y| ≤ Cψ)
    (hCe_left : C_t + C_z ≤ C_e) (hCe_right : 4 * C_z ≤ C_e)
    {χ₁ : Vec3 → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hΔχ₁_c : Continuous (Δ χ₁))
    (hχ₁_fd_c : ∀ j : Fin 3, Continuous (fun x ↦ fderiv ℝ χ₁ x (single j (1 : ℝ))))
    (hχ₁_sub : tsupport χ₁ ⊆ euclidBall 0 R)
    (hχ₁_nn : ∀ x, 0 ≤ χ₁ x) (hχ₁_le : ∀ x, χ₁ x ≤ 1)
    (hgrad_bd : ∀ x, ‖fderiv ℝ χ₁ x‖ ≤ 2 * C_z / (R - R'))
    (hlap_bd : ∀ x, |Δ χ₁ x| ≤ C_z / (R - R') ^ 2)
    (htramp_bd : ∀ t, |deriv (timeRamp R' R) t| ≤ C_t / (R - R'))
    {vort vort_r : Spacetime3 → ℝ}
    (hvort_eq : vort = vorticityComp H)
    (hvort_r_eq : vort_r = sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort)
    {Q_R : Set Spacetime3} (hQ_R_eq : Q_R = euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0)
    (_hI_R_sub : Ioo (-R ^ 2) 0 ⊆ Ioo (-(3 / 4 : ℝ) ^ 2) 0)
    (hω_1 : IntegrableOn vort (parabolicCyl (0, 0) (3 / 4)) volume)
    (hω_sl : MemLp (fun s ↦ ∫ y in euclidBall 0 (3 / 4), |vort (y, s)|) 2
      (volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0)))
    (hωr_mem_QR : MemLp vort_r 2 (volume.restrict Q_R))
    (hΦ_mem_QR : MemLp (fun z ↦ vortPhi p M (vort_r z)) 2 (volume.restrict Q_R))
    (hΦ_int_QR : IntegrableOn (fun z ↦ vortPhi p M (vort_r z)) Q_R volume)
    (hv_mem_QR : MemLp v 2 (volume.restrict Q_R))
    (hvΦ_int_QR : IntegrableOn (fun z ↦ ‖v z‖ * vortPhi p M (vort_r z)) Q_R volume)
    (hcomm_int_QR : IntegrableOn (fun z ↦
      |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1|)
      Q_R volume)
    (hcomm_raw_QR : AEStronglyMeasurable (fun z : Spacetime3 ↦
      spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1)
      (volume.restrict Q_R))
    (hF_int : IntegrableOn
      (fun t ↦ ∫ x in euclidBall 0 R, χ₁ x * vortPhi p M (vort_r (x, t)))
      (Ioo (-R ^ 2) 0) volume)
    (hB_eq : B = (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p M (vort_r z)) +
        (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z)) +
        Cψ * ∫ z in Q_R,
          |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
              (fun y ↦ vort (y, z.2)) z.1 +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
              (fun y ↦ vort (y, z.2)) z.1|)
    {t₂ : ℝ} (ht₂ : t₂ ∈ Ioo (-R' ^ 2) 0)
    (ht₂_leb : Tendsto (fun κ : ℝ ↦ ⨍ y in closedBall t₂ κ,
      ‖(Ioo (-R ^ 2) 0).indicator
        (fun t ↦ ∫ x in euclidBall 0 R, χ₁ x * vortPhi p M (vort_r (x, t))) y -
       (Ioo (-R ^ 2) 0).indicator
        (fun t ↦ ∫ x in euclidBall 0 R, χ₁ x * vortPhi p M (vort_r (x, t))) t₂‖)
      (𝓝[>] 0) (𝓝 0))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (-R' ^ 2) t₂) :
    (∫ x in euclidBall 0 R, χ₁ x * vortPhi p M (vort_r (x, t₂))) +
      ∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁,
        χ₁ z.1 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 ≤ B := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in euclidBall 0 R, χ₁ x * vortPhi p M (vort_r (x, t))
  let δ : ℝ := -t₂ / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [ht₂.2]
  have hδR : δ < R ^ 2 := by dsimp only [δ]; nlinarith [ht₂.1]
  have ht₂_lt_negδ : t₂ < -δ := by dsimp only [δ]; linarith [ht₂.2]
  let κ₀ : ℝ := min (t₂ + R' ^ 2) (t₂ - t₁)
  have hκ₀ : 0 < κ₀ := lt_min (by linarith [ht₂.1]) (by linarith [ht₁.2])
  let L₁ : ℝ := ∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁,
      χ₁ z.1 * vortHWeight p M (vort_r z) *
        (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2
  have h_ev : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (∫ t in Ioo (-R ^ 2) 0, bumpKernel t₂ κ t * F t) + L₁ ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT hκ₀] with κ ⟨hκ, hκ_lt⟩
    have hκ1 : κ < t₂ + R' ^ 2 := hκ_lt.trans_le (min_le_left _ _)
    have hκ2 : κ < t₂ - t₁ := hκ_lt.trans_le (min_le_right _ _)
    let χ₂ : ℝ → ℝ := fun t ↦ timeRamp R' R t * unitDecBump ((t - (t₂ - κ)) / κ)
    have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
      (contDiff_timeRamp R' R).mul
        (contDiff_unitDecBump.comp ((contDiff_id.sub contDiff_const).div_const κ))
    have hχ₂_sub : tsupport χ₂ ⊆ Ioo (-R ^ 2) (-δ) := by
      have hsub : Function.support χ₂ ⊆ Icc (-R ^ 2 + (R ^ 2 - R' ^ 2) / 4) t₂ := by
        intro t ht
        rw [Function.mem_support] at ht
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          exact ht (by simp [χ₂, timeRamp_eq_zero_of_le hR'_pos.le hRR' hlt.le])
        · by_contra hlt; push Not at hlt
          have h1 : 1 ≤ (t - (t₂ - κ)) / κ := (one_le_div hκ).mpr (by linarith)
          exact ht (by simp [χ₂, unitDecBump_eq_zero_of_one_le h1])
      refine (closure_minimal hsub isClosed_Icc).trans fun t ht ↦ ?_
      have hgap : 0 < (R ^ 2 - R' ^ 2) / 4 := by nlinarith
      exact ⟨by linarith [ht.1], ht.2.trans_lt ht₂_lt_negδ⟩
    have hid := energy_eq_sliceConv hsw hslice hH_meas hH_int hmom hv2
      hR_pos hR₃ hδ hδR hr hrR hp hM hχ₁_cd hχ₁_sub hχ₂_cd hχ₂_sub
    dsimp only at hid
    rw [← hvort_eq, ← hvort_r_eq] at hid
    let S : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-R ^ 2) (-δ)
    have hS_sub : S ⊆ Q_R := by
      rw [hQ_R_eq]; exact Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (by linarith))
    have hS_m : MeasurableSet S := measurableSet_ball.prod measurableSet_Ioo
    have hderiv_χ₂ (t : ℝ) :
        deriv χ₂ t = deriv (timeRamp R' R) t - bumpKernel t₂ κ t := by
      by_cases ht_lt : t < t₂ - κ
      · have hev : χ₂ =ᶠ[𝓝 t] timeRamp R' R := by
          filter_upwards [eventually_lt_nhds ht_lt] with s hs
          have harg : (s - (t₂ - κ)) / κ ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
          simp only [χ₂, unitDecBump_eq_one_of_nonpos harg, mul_one]
        have hbk : bumpKernel t₂ κ t = 0 :=
          bumpKernel_eq_zero_of_notMem hκ fun h ↦ by linarith [h.1, ht_lt]
        rw [hev.deriv_eq, hbk, sub_zero]
      · push Not at ht_lt
        have ht_gt : -R' ^ 2 < t := by linarith
        have hev1 : χ₂ =ᶠ[𝓝 t] fun s ↦ unitDecBump ((s - (t₂ - κ)) / κ) := by
          filter_upwards [eventually_gt_nhds ht_gt] with s hs
          simp only [χ₂, timeRamp_eq_one_of_ge hR'_pos.le hRR' hs.le, one_mul]
        have hev2 : timeRamp R' R =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [eventually_gt_nhds ht_gt] with s hs
          exact timeRamp_eq_one_of_ge hR'_pos.le hRR' hs.le
        have hlin : HasDerivAt (fun s : ℝ ↦ (s - (t₂ - κ)) / κ) κ⁻¹ t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const _).div_const κ
        have hcomp : HasDerivAt (fun s ↦ unitDecBump ((s - (t₂ - κ)) / κ))
            (-bumpKernel t₂ κ t) t := by
          have hd := (hasDerivAt_unitDecBump ((t - (t₂ - κ)) / κ)).comp t hlin
          refine hd.congr_deriv ?_
          dsimp only [bumpKernel]; ring
        rw [hev1.deriv_eq, hev2.deriv_eq, deriv_const, hcomp.deriv, zero_sub]
    have hχ₂_nn (t : ℝ) : 0 ≤ χ₂ t :=
      mul_nonneg (timeRamp_nonneg R' R t) (unitDecBump_nonneg _)
    have hχ₂_le (t : ℝ) : χ₂ t ≤ 1 := by
      have h1 := timeRamp_nonneg R' R t
      have h2 := timeRamp_le_one R' R t
      have h3 := unitDecBump_nonneg ((t - (t₂ - κ)) / κ)
      have h4 := unitDecBump_le_one ((t - (t₂ - κ)) / κ)
      dsimp only [χ₂]; nlinarith
    have hΦ_S : IntegrableOn (fun z ↦ vortPhi p M (vort_r z)) S volume :=
      hΦ_int_QR.mono_set hS_sub
    have hbump_S : IntegrableOn
        (fun z ↦ χ₁ z.1 * bumpKernel t₂ κ z.2 * vortPhi p M (vort_r z)) S volume := by
      obtain ⟨Cb, _, hCb⟩ := bump01_normed_bdd
      refine (hΦ_S.norm.const_mul (κ⁻¹ * Cb)).mono'
        ((((hχ₁_cd.continuous.comp continuous_fst).mul
          ((continuous_bumpKernel t₂ κ).comp continuous_snd)).aestronglyMeasurable).mul
          (hΦ_mem_QR.mono_measure (Measure.restrict_mono hS_sub le_rfl)).aestronglyMeasurable)
        ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ₁_nn z.1),
        abs_of_nonneg (bumpKernel_nonneg hκ z.2),
        abs_of_nonneg (vortPhi_nonneg hp M _), Real.norm_of_nonneg (vortPhi_nonneg hp M _)]
      have h1 : χ₁ z.1 * bumpKernel t₂ κ z.2 ≤ κ⁻¹ * Cb := by
        calc χ₁ z.1 * bumpKernel t₂ κ z.2 ≤ 1 * bumpKernel t₂ κ z.2 :=
              mul_le_mul_of_nonneg_right (hχ₁_le z.1) (bumpKernel_nonneg hκ z.2)
          _ = bumpKernel t₂ κ z.2 := one_mul _
          _ ≤ κ⁻¹ * Cb := mul_le_mul_of_nonneg_left (hCb _) (inv_pos.mpr hκ).le
      exact mul_le_mul_of_nonneg_right h1 (vortPhi_nonneg hp M _)
    have hcomm_raw_S : AEStronglyMeasurable (fun z : Spacetime3 ↦
        spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1)
        (volume.restrict S) :=
      hcomm_raw_QR.mono_measure (Measure.restrict_mono hS_sub le_rfl)
    obtain ⟨hg_all, hrhs_bound_S⟩ := sliceEnergyBound_rhs_le hdiff_pos hinv_le hr hp hCz hCt
      hCψ_nn hψ_bdd hCe_left hCe_right hχ₁_cd hΔχ₁_c hχ₁_fd_c hχ₁_nn hχ₁_le
      hgrad_bd hlap_bd htramp_bd hχ₂_cd hχ₂_nn hχ₂_le hS_sub hS_m hωr_mem_QR
      hΦ_mem_QR hΦ_int_QR hv_mem_QR hvΦ_int_QR hcomm_int_QR hcomm_raw_S hB_eq
    have hid_split :
        (∫ z in S, (χ₁ z.1 * deriv χ₂ z.2 + Δ χ₁ z.1 * χ₂ z.2 +
            (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
              v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z)) =
          (∫ z in S, (χ₁ z.1 * deriv (timeRamp R' R) z.2 + Δ χ₁ z.1 * χ₂ z.2 +
            (v z 0 * fderiv ℝ χ₁ z.1 (single 0 1) +
              v z 1 * fderiv ℝ χ₁ z.1 (single 1 1)) * χ₂ z.2) * vortPhi p M (vort_r z)) -
            ∫ z in S, χ₁ z.1 * bumpKernel t₂ κ z.2 * vortPhi p M (vort_r z) := by
      rw [← integral_sub hg_all hbump_S]
      refine setIntegral_congr_fun hS_m fun z _ ↦ ?_
      rw [hderiv_χ₂ z.2]; ring
    have hbump_eq : ∫ z in S, χ₁ z.1 * bumpKernel t₂ κ z.2 * vortPhi p M (vort_r z) =
        ∫ t in Ioo (-R ^ 2) 0, bumpKernel t₂ κ t * F t := by
      have hprodS : (volume : Measure Spacetime3).restrict S =
          (volume.restrict (euclidBall 0 R)).prod (volume.restrict (Ioo (-R ^ 2) (-δ))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      have hbump_p : Integrable
          (fun z ↦ χ₁ z.1 * bumpKernel t₂ κ z.2 * vortPhi p M (vort_r z))
          ((volume.restrict (euclidBall 0 R)).prod (volume.restrict (Ioo (-R ^ 2) (-δ)))) := by
        rwa [← hprodS]
      have hS_fub : ∫ z in S, χ₁ z.1 * bumpKernel t₂ κ z.2 * vortPhi p M (vort_r z) =
          ∫ t in Ioo (-R ^ 2) (-δ),
            ∫ x in euclidBall 0 R,
              χ₁ x * bumpKernel t₂ κ t * vortPhi p M (vort_r (x, t)) := by
        rw [hprodS]
        exact integral_prod_symm _ hbump_p
      have h_inner (t : ℝ) :
          ∫ x in euclidBall 0 R, χ₁ x * bumpKernel t₂ κ t * vortPhi p M (vort_r (x, t)) =
            bumpKernel t₂ κ t * F t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
      rw [hS_fub]
      simp_rw [h_inner]
      have hI1_sub : Ioo (-R ^ 2) (-δ) ⊆ Ioo (-R ^ 2) 0 := Ioo_subset_Ioo le_rfl (by linarith)
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo (-R ^ 2) (-δ)
      · simp [ht, hI1_sub ht]
      · rw [indicator_of_notMem ht]
        by_cases ht0 : t ∈ Ioo (-R ^ 2) 0
        · have hnot : t ∉ Ioo (t₂ - κ) t₂ :=
            fun h ↦ ht ⟨ht0.1, h.2.trans ht₂_lt_negδ⟩
          rw [indicator_of_mem ht0, bumpKernel_eq_zero_of_notMem hκ hnot, zero_mul]
        · rw [indicator_of_notMem ht0]
    have hLHS_ge : L₁ ≤ ∑ j : Fin 3, ∫ z in S,
        (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsub_j : euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁ ⊆ S := Set.prod_mono Subset.rfl
        (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) (ht₁.2.trans ht₂_lt_negδ).le)
      obtain ⟨CH, hCH_nn, hCH_bd⟩ := vortHWeight_bdd p hM
      have hm_j : MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j) 2
          (volume.restrict S) :=
        memLp_sliceConvDeriv_on_prod (Ioo_subset_Ioo (neg_le_neg (by nlinarith))
          (by linarith)) hr hω_1 hω_sl j
      have hi_S : IntegrableOn (fun z ↦ (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2) S volume := by
        refine (hm_j.integrable_sq.norm.const_mul CH).mono'
          (((((hχ₁_cd.continuous.comp continuous_fst).mul
            (hχ₂_cd.continuous.comp continuous_snd)).aestronglyMeasurable.mul
            ((contDiff_vortHWeight p M).continuous.comp_aestronglyMeasurable
              (hωr_mem_QR.mono_measure
                (Measure.restrict_mono hS_sub le_rfl)).aestronglyMeasurable)).mul
            (hm_j.aestronglyMeasurable.pow 2))) ?_
        filter_upwards with z
        have hnn : 0 ≤ (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (hχ₁_nn z.1) (hχ₂_nn z.2))
            (vortHWeight_nonneg hp M _)) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) ≤ CH := by
          calc (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z)
              ≤ (1 * 1) * CH := mul_le_mul (mul_le_mul (hχ₁_le z.1) (hχ₂_le z.2)
                  (hχ₂_nn z.2) zero_le_one)
                ((le_abs_self _).trans (hCH_bd _)) (vortHWeight_nonneg hp M _) (by positivity)
            _ = CH := by ring
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hle_on : ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁,
            χ₁ z.1 * vortHWeight p M (vort_r z) *
              (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 ≤
          ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁,
            (χ₁ z.1 * χ₂ z.2) * vortHWeight p M (vort_r z) *
              (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 := by
        refine le_of_eq (setIntegral_congr_fun (measurableSet_ball.prod measurableSet_Ioo)
          fun z hz ↦ ?_)
        have htr1 : timeRamp R' R z.2 = 1 :=
          timeRamp_eq_one_of_ge hR'_pos.le hRR' hz.2.1.le
        have hdb1 : unitDecBump ((z.2 - (t₂ - κ)) / κ) = 1 :=
          unitDecBump_eq_one_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2.2, hκ2]) hκ.le)
        simp only [χ₂, htr1, hdb1, mul_one]
      exact hle_on.trans (setIntegral_mono_set hi_S
        (Eventually.of_forall fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg (hχ₁_nn z.1)
          (hχ₂_nn z.2)) (vortHWeight_nonneg hp M _)) (sq_nonneg _))
        hsub_j.eventuallySubset)
    linarith [hid, hid_split, hbump_eq, hrhs_bound_S, hLHS_ge]
  have hlim : Tendsto
      (fun κ : ℝ ↦ (∫ t in Ioo (-R ^ 2) 0, bumpKernel t₂ κ t * F t) + L₁)
      (𝓝[>] 0) (𝓝 (F t₂ + L₁)) :=
    (tendsto_setIntegral_bumpKernel_mul
      (by nlinarith [ht₂.1]) ht₂.2 hF_int ht₂_leb).add_const L₁
  exact le_of_tendsto hlim h_ev

@[simp] lemma radCut_zero {R' R : ℝ} (hR' : 0 < R') (hRR' : R' < R) : radCut R' R 0 = 1 :=
  radCut_eq_one_of_mem_ball hR'.le hRR' (by simpa [euclidBall_def] using hR')

/-- **Slice-mollified energy inequality** on `euclidBall 0 R × Ioo (-R' ^ 2) 0`.
Eliminates the time-cutoff $\kappa \to 0^+$ at Lebesgue slices of
$\int \chi_1 \Phi_{p,M}(\omega_r)$. -/
theorem sliceEnergyBound_of_zero_comp {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0) :
    ∃ C_e : ℝ, 0 < C_e ∧
      ∀ {R' R r p M : ℝ}, 1 / 2 ≤ R' → R' < R → R < 3 / 4 →
      ∀ (hr : 0 < r), r < 3 / 4 - R → 7 / 5 ≤ p → 0 < M →
      ∀ (Cψ : ℝ), (0 ≤ Cψ ∧ ∀ y : ℝ, |vortPsi p M y| ≤ Cψ) →
      let vort := vorticityComp H
      let vort_r := sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort
      let Q_R := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
      let B := (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p M (vort_r z)) +
          (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z)) +
          Cψ * ∫ z in Q_R,
            |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
                (fun y ↦ vort (y, z.2)) z.1 +
              spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
                (fun y ↦ vort (y, z.2)) z.1|
      (∀ᵐ t₂ ∂volume.restrict (Ioo (-R' ^ 2) 0),
        ∫ x in euclidBall 0 R,
          (radCut R' R x) ^ 2 * vortPhi p M (vort_r (x, t₂)) ≤ B) ∧
      (∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) 0,
        (radCut R' R z.1) ^ 2 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 ≤ B) := by
  obtain ⟨C_z, hCz, hrad⟩ := radCutSq_fderiv_bound
  obtain ⟨C_t, hCt, htramp⟩ := timeRamp_deriv_bound
  let C_e : ℝ := max (C_t + C_z) (4 * C_z)
  have hCe_pos : 0 < C_e := by positivity
  refine ⟨C_e, hCe_pos,
    fun {R' R r p M} hR' hRR' hR₃ hr hrR hp hM Cψ ⟨hCψ_nn, hψ_bdd⟩ ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hR'_pos : 0 < R' := by linarith
  have hdiff_pos : 0 < R - R' := sub_pos.mpr hRR'
  have hdiff_le : R - R' ≤ 1 := by linarith
  have hinv_le : 1 / (R - R') ≤ 1 / (R - R') ^ 2 := by
    rw [div_le_div_iff₀ hdiff_pos (sq_pos_of_pos hdiff_pos)]
    nlinarith
  let vort := vorticityComp H
  let vort_r := sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort
  let χ₁ : Vec3 → ℝ := fun x ↦ (radCut R' R x) ^ 2
  let Q_R : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  have hI_R_sub : Ioo (-R ^ 2) 0 ⊆ I₃ :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  have hQ_R_sub : Q_R ⊆ Q₃ := by
    rw [hQ₃_eq]
    have hBR_sub : euclidBall 0 R ⊆ B₃ := by
      dsimp only [B₃]; rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hR₃.le
    exact Set.prod_mono hBR_sub hI_R_sub
  have hv_m : AEStronglyMeasurable v (volume.restrict Q₃) := by
    rw [hQ₃_eq]; exact (isSuitableWeakSolutionOn_iff.mp hsw).2.2.1
  have hv_bdd : HasSliceL2BoundOn v (0, 0) (3 / 4) :=
    ⟨_, hsw.2.2.2.2.2.2.2.2.choose_spec.choose_spec.1, by
      simpa only [zero_sub] using hslice.mono fun t ⟨hm, hle, _⟩ ↦ ⟨hm, hle⟩⟩
  have hv_103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hv_m hv_bdd hH_int
    (by simpa only [zero_sub] using hslice.mono fun t ⟨_, _, hw, _⟩ ↦ hw)
  have hv_2 : MemLp v 2 (volume.restrict Q₃) := by
    have hm103 : MemLp v (ENNReal.ofReal (10 / 3)) (volume.restrict Q₃) :=
      (integrable_norm_rpow_iff hv_m (by norm_num) ENNReal.ofReal_ne_top).mp
        (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hv_103)
    simpa using hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 10 / 3))
  have hH_2 (i j : Fin 3) : MemLp (fun w ↦ H w i j) 2 (volume.restrict Q₃) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hω_2 : MemLp vort 2 (volume.restrict Q₃) := (hH_2 1 0).sub (hH_2 0 1)
  have hω_1 : IntegrableOn vort Q₃ volume := hω_2.integrable one_le_two
  have hB₃_fin : volume B₃ < ⊤ := by
    simp only [B₃, euclidBall_def, measure_ball_lt_top]
  have hI₃_fin : volume I₃ < ⊤ := measure_Ioo_lt_top
  have hω_sl : MemLp (fun s ↦ ∫ y in B₃, |vort (y, s)|) 2 (volume.restrict I₃) :=
    memLp_slice_integral_abs_of_memLp_two hB₃_fin hI₃_fin (hQ₃_eq ▸ hω_2)
  have hωr_mem_QR : MemLp vort_r 2 (volume.restrict Q_R) :=
    memLp_sliceConv_on_prod hI_R_sub hr hω_1 hω_sl
  have hΦ_lip : ∀ y₁ y₂ : ℝ,
      |vortPhi p M y₁ - vortPhi p M y₂| ≤ Cψ * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have hder : ∀ x ∈ univ, HasDerivAt (vortPhi p M) (vortPsi p M x) x :=
      fun x _ ↦ hasDerivAt_vortPhi p M x
    have hnorm : ∀ x ∈ univ, ‖vortPsi p M x‖ ≤ Cψ := fun x _ ↦ by
      rw [Real.norm_eq_abs]; exact hψ_bdd x
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hder x hx).hasDerivWithinAt) hnorm convex_univ (mem_univ y₂) (mem_univ y₁)
  have hΦ_0 : vortPhi p M 0 = 0 := by simp [vortPhi_def]
  have hΦ_mem_QR : MemLp (fun z ↦ vortPhi p M (vort_r z)) 2 (volume.restrict Q_R) := by
    have hm := (contDiff_vortPhi p M).continuous.comp_aestronglyMeasurable
      hωr_mem_QR.aestronglyMeasurable
    refine (hωr_mem_QR.norm.const_mul Cψ).mono' hm ?_
    filter_upwards with z
    have hbd := hΦ_lip (vort_r z) 0
    rw [hΦ_0, sub_zero, sub_zero] at hbd
    rwa [Real.norm_eq_abs, Real.norm_eq_abs]
  have hQ_R_fin : volume Q_R < ⊤ :=
    (measure_mono hQ_R_sub).trans_lt hQ₃_fin
  have : IsFiniteMeasure (volume.restrict Q_R) := ⟨by simp [hQ_R_fin]⟩
  have hΦ_int_QR : IntegrableOn (fun z ↦ vortPhi p M (vort_r z)) Q_R volume :=
    hΦ_mem_QR.integrable one_le_two
  have hv_mem_QR : MemLp v 2 (volume.restrict Q_R) :=
    hv_2.mono_measure (Measure.restrict_mono hQ_R_sub le_rfl)
  have hvΦ_int_QR : IntegrableOn (fun z ↦ ‖v z‖ * vortPhi p M (vort_r z)) Q_R volume :=
    hv_mem_QR.norm.integrable_mul hΦ_mem_QR
  have hprod_R3 : (volume : Measure Spacetime3).restrict (euclidBall 0 R ×ˢ I₃) =
      (volume.restrict (euclidBall 0 R)).prod (volume.restrict I₃) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hcomm_raw_QR : AEStronglyMeasurable (fun z : Spacetime3 ↦
      spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1)
      (volume.restrict Q_R) := by
    obtain ⟨_, h_sl, _⟩ := slice_prod_memLp hH_meas hH_int hω_2
    have hm_raw := aestronglyMeasurable_sum_spatialComm_raw hR₃ hr hrR hv_m hω_2
      (hslice.mono fun _ ht ↦ ht.1) h_sl
    have hm_R3 : AEStronglyMeasurable (fun z : Spacetime3 ↦
        spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1)
        (volume.restrict (euclidBall 0 R ×ˢ I₃)) := by
      rwa [hprod_R3]
    exact hm_R3.mono_measure (Measure.restrict_mono (Set.prod_mono Subset.rfl hI_R_sub) le_rfl)
  have hcomm_int_QR : IntegrableOn (fun z ↦
      |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
          (fun y ↦ vort (y, z.2)) z.1 +
        spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
          (fun y ↦ vort (y, z.2)) z.1|)
      Q_R volume := by
    obtain ⟨_, h_sl, hH_sl⟩ := slice_prod_memLp hH_meas hH_int hω_2
    have hm := aestronglyMeasurable_sum_spatialComm hR₃ hr hrR hv_m hω_2
      (hslice.mono fun _ ht ↦ ht.1) h_sl
    let C₀ : ℝ := volume.real (ball (0 : Vec3) 1) * spatialKerGradBound
    let bound : ℝ → ℝ := fun t ↦
      C₀ * ((∫ x in B₃, velGradNormSq (H (x, t))) + ∫ x in B₃, ‖vort (x, t)‖ ^ 2)
    have hprod3 : (volume : Measure Spacetime3).restrict Q₃ =
        (volume.restrict B₃).prod (volume.restrict I₃) := by
      rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
    have hG_prod : Integrable (fun z ↦ velGradNormSq (H z))
        ((volume.restrict B₃).prod (volume.restrict I₃)) := by
      rwa [IntegrableOn, hprod3] at hH_int
    have hω_prod_sq : Integrable (fun z ↦ ‖vort z‖ ^ 2)
        ((volume.restrict B₃).prod (volume.restrict I₃)) :=
      hprod3 ▸ hω_2.norm.integrable_sq
    have hbound_int : Integrable bound (volume.restrict I₃) :=
      (hG_prod.integral_prod_right.add hω_prod_sq.integral_prod_right).const_mul C₀
    have hslice_all : ∀ᵐ t ∂volume.restrict I₃,
        Integrable (fun x ↦
          |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, t) 0)
              (fun y ↦ vort (y, t)) x +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, t) 1)
              (fun y ↦ vort (y, t)) x|)
          (volume.restrict (euclidBall 0 R)) ∧
        (∫ x in euclidBall 0 R,
          |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, t) 0)
              (fun y ↦ vort (y, t)) x +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, t) 1)
              (fun y ↦ vort (y, t)) x|) ≤ bound t := by
      filter_upwards [hslice, h_sl, hH_sl] with t ⟨hv_t, _, hw_t, _⟩ hω_t hH_t
      exact setIntegral_abs_sum_spatialComm_slice_le hR_pos hR₃ hr hrR hw_t hv_t hH_t hω_t
    have hint_R3 : Integrable (fun z ↦
        |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1|)
        ((volume.restrict (euclidBall 0 R)).prod (volume.restrict I₃)) := by
      rw [integrable_prod_iff' hm]
      have hm_norm : AEStronglyMeasurable (fun t ↦ ∫ x in euclidBall 0 R,
          ‖|spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, t) 0)
                (fun y ↦ vort (y, t)) x +
              spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, t) 1)
                (fun y ↦ vort (y, t)) x|‖)
          (volume.restrict I₃) :=
        hm.prod_swap.integral_prod_right'.congr (Eventually.of_forall fun _ ↦
          integral_congr_ae (Eventually.of_forall fun _ ↦
            (Real.norm_of_nonneg (abs_nonneg _)).symm))
      refine ⟨hslice_all.mono fun _ h ↦ h.1, hbound_int.mono' hm_norm
        (hslice_all.mono fun t ⟨_, ht⟩ ↦ ?_)⟩
      have hnn : 0 ≤ ∫ x in euclidBall 0 R,
          |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, t) 0)
              (fun y ↦ vort (y, t)) x +
            spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, t) 1)
              (fun y ↦ vort (y, t)) x| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      simpa only [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hnn] using ht
    have hint_on_R3 : IntegrableOn (fun z ↦
        |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1|)
        (euclidBall 0 R ×ˢ I₃) volume := by
      rwa [IntegrableOn, hprod_R3]
    exact hint_on_R3.mono_set (Set.prod_mono Subset.rfl hI_R_sub)
  let B : ℝ := (C_e / (R - R') ^ 2) * (∫ z in Q_R, vortPhi p M (vort_r z)) +
      (C_e / (R - R')) * (∫ z in Q_R, ‖v z‖ * vortPhi p M (vort_r z)) +
      Cψ * ∫ z in Q_R,
        |spatialComm (euclidBall 0 (3 / 4)) hr 0 (fun y ↦ v (y, z.2) 0)
            (fun y ↦ vort (y, z.2)) z.1 +
          spatialComm (euclidBall 0 (3 / 4)) hr 1 (fun y ↦ v (y, z.2) 1)
            (fun y ↦ vort (y, z.2)) z.1|
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := (contDiff_radCut R' R).pow 2
  have hΔχ₁_c : Continuous (Δ χ₁) := by
    have heq : Δ χ₁ = fun x ↦
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1) := by
      ext x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        ((hχ₁_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.basisFun_apply]
    have hjc (j : Fin 3) : Continuous (fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ χ₁ y (single j 1)) x (single j 1)) :=
      ((((hχ₁_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := 1) (by simp)).clm_apply contDiff_const).continuous
    rw [heq]
    simp only [Fin.sum_univ_three]
    exact ((hjc 0).add (hjc 1)).add (hjc 2)
  have hχ₁_fd_c (j : Fin 3) :
      Continuous (fun x ↦ fderiv ℝ χ₁ x (single j (1 : ℝ))) :=
    ((hχ₁_cd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  have hχ₁_sub : tsupport χ₁ ⊆ euclidBall 0 R :=
    (closure_mono fun x hx ↦ by
      simpa [χ₁, Function.mem_support, sq_eq_zero_iff] using hx).trans
      (tsupport_radCut_subset hR'_pos.le hRR')
  have hχ₁_nn : ∀ x, 0 ≤ χ₁ x := fun x ↦ sq_nonneg _
  have hχ₁_le : ∀ x, χ₁ x ≤ 1 := fun x ↦ by
    have h0 := radCut_nonneg R' R x
    have h1 := radCut_le_one R' R x
    dsimp only [χ₁]; nlinarith
  obtain ⟨hgrad_bd, hlap_bd⟩ := hrad hR' hRR' hR₃.le
  have htramp_bd := htramp hR' hRR' hR₃.le
  let F : ℝ → ℝ := fun t ↦ ∫ x in euclidBall 0 R, χ₁ x * vortPhi p M (vort_r (x, t))
  have hprod_QR : (volume : Measure Spacetime3).restrict Q_R =
      (volume.restrict (euclidBall 0 R)).prod (volume.restrict (Ioo (-R ^ 2) 0)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hχ₁Φ_int_QR : Integrable (fun z ↦ χ₁ z.1 * vortPhi p M (vort_r z))
      ((volume.restrict (euclidBall 0 R)).prod (volume.restrict (Ioo (-R ^ 2) 0))) := by
    rw [← hprod_QR]
    refine hΦ_int_QR.mono'
      (((hχ₁_cd.continuous.comp continuous_fst).aestronglyMeasurable).mul
        hΦ_mem_QR.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ₁_nn z.1),
      abs_of_nonneg (vortPhi_nonneg hp M _)]
    exact mul_le_of_le_one_left (vortPhi_nonneg hp M _) (hχ₁_le z.1)
  have hF_int : IntegrableOn F (Ioo (-R ^ 2) 0) volume := by
    exact hχ₁Φ_int_QR.integral_prod_right
  have hF_leb : ∀ᵐ t₂ ∂volume, Tendsto (fun κ : ℝ ↦ ⨍ y in closedBall t₂ κ,
      ‖(Ioo (-R ^ 2) 0).indicator F y - (Ioo (-R ^ 2) 0).indicator F t₂‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume)
      ((integrable_indicator_iff measurableSet_Ioo).mpr hF_int).locallyIntegrable 1
    refine hdiff.mono fun t₂ ht₂ ↦ ht₂ (fun _ ↦ t₂) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    exact mem_closedBall_self (by simp [hκ.le])
  have hF_leb_I' : ∀ᵐ t₂ ∂volume.restrict (Ioo (-R' ^ 2) 0),
      t₂ ∈ Ioo (-R' ^ 2) 0 ∧
      Tendsto (fun κ : ℝ ↦ ⨍ y in closedBall t₂ κ,
        ‖(Ioo (-R ^ 2) 0).indicator F y - (Ioo (-R ^ 2) 0).indicator F t₂‖)
        (𝓝[>] 0) (𝓝 0) := by
    refine (ae_restrict_mem measurableSet_Ioo).and ?_
    exact ae_restrict_of_ae hF_leb
  have hkey_le : ∀ (t₂ : ℝ) (ht₂ : t₂ ∈ Ioo (-R' ^ 2) 0)
      (ht₂_leb : Tendsto (fun κ : ℝ ↦ ⨍ y in closedBall t₂ κ,
        ‖(Ioo (-R ^ 2) 0).indicator F y - (Ioo (-R ^ 2) 0).indicator F t₂‖)
        (𝓝[>] 0) (𝓝 0))
      (t₁ : ℝ) (ht₁ : t₁ ∈ Ioo (-R' ^ 2) t₂),
      F t₂ + ∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁,
        χ₁ z.1 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 ≤ B :=
    fun t₂ ht₂ ht₂_leb t₁ ht₁ ↦ sliceEnergyBound_step_ev hsw hslice hH_meas hH_int
      hmom hv2
      hR_pos hR'_pos hRR' hR₃ hdiff_pos hinv_le hr hrR hp hM hCz hCt hCψ_nn hψ_bdd
      (le_max_left _ _) (le_max_right _ _) hχ₁_cd hΔχ₁_c hχ₁_fd_c hχ₁_sub hχ₁_nn
      hχ₁_le hgrad_bd hlap_bd htramp_bd rfl rfl rfl hI_R_sub hω_1 hω_sl hωr_mem_QR
      hΦ_mem_QR hΦ_int_QR hv_mem_QR hvΦ_int_QR hcomm_int_QR hcomm_raw_QR hF_int rfl ht₂
      ht₂_leb ht₁
  refine ⟨?_, ?_⟩
  · refine hF_leb_I'.mono fun t₂ ⟨ht₂, ht₂_leb⟩ ↦ ?_
    obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ ∈ Ioo (-R' ^ 2) t₂ :=
      ⟨(-R' ^ 2 + t₂) / 2, by linarith [ht₂.1], by linarith [ht₂.1]⟩
    have hL₁_nn : 0 ≤ ∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) t₁,
        χ₁ z.1 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg (measurableSet_ball.prod measurableSet_Ioo)
        fun z _ ↦ mul_nonneg
          (mul_nonneg (hχ₁_nn z.1) (vortHWeight_nonneg hp M _)) (sq_nonneg _)
    exact (le_add_of_nonneg_right hL₁_nn).trans (hkey_le t₂ ht₂ ht₂_leb t₁ ht₁)
  · let Q' : Set Spacetime3 := euclidBall 0 R ×ˢ Ioo (-R' ^ 2) 0
    have hQ'_sub : Q' ⊆ Q_R := Set.prod_mono Subset.rfl
      (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)
    obtain ⟨CH, hCH_nn, hCH_bd⟩ := vortHWeight_bdd p hM
    have hi_Q' (j : Fin 3) : IntegrableOn (fun z ↦ χ₁ z.1 * vortHWeight p M (vort_r z) *
        (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2) Q' volume := by
      have hm_j : MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j) 2
          (volume.restrict Q') :=
        memLp_sliceConvDeriv_on_prod (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)
          hr hω_1 hω_sl j
      refine (hm_j.integrable_sq.norm.const_mul CH).mono'
        (((hχ₁_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
          ((contDiff_vortHWeight p M).continuous.comp_aestronglyMeasurable
            (hωr_mem_QR.mono_measure
              (Measure.restrict_mono hQ'_sub le_rfl)).aestronglyMeasurable)).mul
          (hm_j.aestronglyMeasurable.pow 2)) ?_
      filter_upwards with z
      have hnn : 0 ≤ χ₁ z.1 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 :=
        mul_nonneg (mul_nonneg (hχ₁_nn z.1) (vortHWeight_nonneg hp M _)) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : χ₁ z.1 * vortHWeight p M (vort_r z) ≤ CH := by
        calc χ₁ z.1 * vortHWeight p M (vort_r z) ≤ 1 * CH :=
              mul_le_mul (hχ₁_le z.1) ((le_abs_self _).trans (hCH_bd _))
                (vortHWeight_nonneg hp M _) zero_le_one
          _ = CH := one_mul _
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    let tseq : ℕ → ℝ := fun n ↦ -(R' ^ 2) / ((n : ℝ) + 2)
    have htseq_mem (n : ℕ) : tseq n ∈ Ioo (-R' ^ 2) 0 := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      refine ⟨?_, div_neg_of_neg_of_pos (by nlinarith) (by positivity)⟩
      dsimp only [tseq]
      rw [neg_lt, neg_div, neg_neg, div_lt_iff₀ (by positivity)]
      nlinarith
    have h_each (n : ℕ) :
        ∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2 ≤ B := by
      have hpos : volume (Ioo (tseq n) 0) ≠ 0 := by
        rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
        linarith [(htseq_mem n).2]
      have hgood : ∀ᵐ t₂ ∂volume.restrict (Ioo (tseq n) 0),
          t₂ ∈ Ioo (-R' ^ 2) 0 ∧
          Tendsto (fun κ : ℝ ↦ ⨍ y in closedBall t₂ κ,
            ‖(Ioo (-R ^ 2) 0).indicator F y - (Ioo (-R ^ 2) 0).indicator F t₂‖)
            (𝓝[>] 0) (𝓝 0) :=
        (ae_restrict_mem measurableSet_Ioo).mono
          (fun t ht ↦ ⟨(htseq_mem n).1.trans ht.1, ht.2⟩)
          |>.and (ae_restrict_of_ae hF_leb)
      have hpos_m : (volume.restrict (Ioo (tseq n) 0)) Set.univ ≠ 0 := by
        rwa [Measure.restrict_apply_univ]
      have : NeBot (ae (volume.restrict (Ioo (tseq n) 0))) := ae_neBot.mpr fun h0 ↦
        hpos_m (by simpa using congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) h0)
      obtain ⟨t₂, ht₂_int, ht₂, ht₂_leb⟩ :=
        (ae_restrict_mem measurableSet_Ioo |>.and hgood).exists
      have hF_nn : 0 ≤ F t₂ :=
        setIntegral_nonneg measurableSet_ball fun x _ ↦
          mul_nonneg (hχ₁_nn x) (vortPhi_nonneg hp M _)
      exact (le_add_of_nonneg_left hF_nn).trans
        (hkey_le t₂ ht₂ ht₂_leb (tseq n) ⟨(htseq_mem n).1, ht₂_int.1⟩)
    have hlim_j (j : Fin 3) : Tendsto (fun n : ℕ ↦
        ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2)
        atTop (𝓝 (∫ z in Q',
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2)) := by
      let f_j : Spacetime3 → ℝ := fun z ↦
        χ₁ z.1 * vortHWeight p M (vort_r z) *
          (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2
      have hS_m (n : ℕ) : MeasurableSet (euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n)) :=
        (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
      have heq_n (n : ℕ) : ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n), f_j z =
          ∫ z in Q', (euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n)).indicator f_j z := by
        have hsub : euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n) ⊆ Q' :=
          Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (htseq_mem n).2.le)
        rw [setIntegral_indicator (hS_m n), inter_eq_self_of_subset_right hsub]
      change Tendsto (fun n : ℕ ↦ ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n), f_j z)
        atTop (𝓝 (∫ z in Q', f_j z))
      simp_rw [heq_n]
      refine tendsto_integral_of_dominated_convergence f_j ?_ (hi_Q' j) ?_ ?_
      · intro n
        exact (hi_Q' j).aestronglyMeasurable.indicator (hS_m n)
      · intro n
        refine Eventually.of_forall fun z ↦ ?_
        have hnn : 0 ≤ f_j z :=
          mul_nonneg (mul_nonneg (hχ₁_nn z.1) (vortHWeight_nonneg hp M _)) (sq_nonneg _)
        by_cases hz : z ∈ euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n)
        · rw [indicator_of_mem hz, Real.norm_of_nonneg hnn]
        · rw [indicator_of_notMem hz, norm_zero]; exact hnn
      · refine (ae_restrict_mem ((isOpen_euclidBall 0 R).measurableSet.prod
            measurableSet_Ioo)).mono fun z hz ↦ ?_
        have hlim_seq : Tendsto tseq atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp h1
          dsimp only [tseq]
          simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
        have hev : ∀ᶠ n in atTop, z.2 < tseq n := (tendsto_order.1 hlim_seq).1 z.2 hz.2.2
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        dsimp only
        rw [indicator_of_mem (show z ∈ euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n) from
          ⟨hz.1, hz.2.1, hn⟩)]
    have hlim_sum : Tendsto (fun n : ℕ ↦
        (∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 0 z) ^ 2) +
        (∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 1 z) ^ 2) +
        (∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 2 z) ^ 2))
        atTop (𝓝 ((∫ z in Q',
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 0 z) ^ 2) +
        (∫ z in Q',
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 1 z) ^ 2) +
        (∫ z in Q',
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 2 z) ^ 2))) :=
      ((hlim_j 0).add (hlim_j 1)).add (hlim_j 2)
    have h_each' (n : ℕ) :
        (∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 0 z) ^ 2) +
        (∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 1 z) ^ 2) +
        (∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) (tseq n),
          χ₁ z.1 * vortHWeight p M (vort_r z) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort 2 z) ^ 2) ≤ B := by
      simpa only [Fin.sum_univ_three] using h_each n
    simpa only [Fin.sum_univ_three] using le_of_tendsto hlim_sum (Eventually.of_forall h_each')

end IncompressibleNavierStokes

end
