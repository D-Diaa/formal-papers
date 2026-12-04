module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Every-Slice $L^3(\mathbb{R}^3)$ Norm Upgrade under Weak-$L^2_{\mathrm{loc}}$ Continuity

Upgrades an almost-everywhere-in-time spatial $L^3(\mathbb{R}^3)$ bound
$\|u(\cdot, t)\|_{L^3} \le M_3$ on $(0, T)$ to every time slice $t \in [0, T]$ (including the
endpoints $t = 0$ and $t = T$) under local integrability and weak-$L^2_{\mathrm{loc}}$ temporal
continuity, via smooth compactly supported duality and approximate-identity mollification.

## Main declarations
* `IncompressibleNavierStokes.memLp_three_and_integral_norm_pow_three_le_of_weakL2ContinuousOn`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter
open scoped ContDiff Convolution ENNReal RealInnerProductSpace Topology

private lemma le_of_continuousOn_Icc_of_ae_Ioo {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) : f t ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp
    (hf.continuousWithinAt ht (Ioi_mem_nhds hlt))
  rcases Metric.nhds_basis_ball.mem_iff.mp (hU_open.mem_nhds htU) with ⟨r, hr, hrU⟩
  let l := max a (t - r / 2); let u := min b (t + r / 2)
  have hlu : l < u := max_lt_iff.mpr
    ⟨lt_min hab (by linarith [ht.1]), lt_min (by linarith [ht.2]) (by linarith)⟩
  have hsub : Ioo l u ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hvol : 0 < volume (Ioo l u) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  have : NeBot (ae (volume.restrict (Ioo l u))) :=
    ae_neBot.mpr fun h0 ↦ hvol.ne' (by simpa using congr_arg (fun μ : Measure ℝ ↦ μ univ) h0)
  obtain ⟨s, hs_mem, hs_le⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae_restrict_of_subset hsub hae)).exists
  have hs_ball : s ∈ ball t r := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right a (t - r / 2)).trans_lt hs_mem.1],
      by linarith [hs_mem.2.trans_le (min_le_right b (t + r / 2))]⟩
  have hgt : C < f s := hU_sub ⟨hrU hs_ball, ⟨(hsub hs_mem).1.le, (hsub hs_mem).2.le⟩⟩
  linarith

private lemma memLp_three_and_integral_le_of_duality {M₃ : ℝ} (hM₃ : 0 ≤ M₃) {w : Vec3 → Vec3}
    (hw_loc : LocallyIntegrable w volume)
    (hdual : ∀ ψ : Vec3 → Vec3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      |∫ x, ⟪w x, ψ x⟫| ≤ M₃ * (∫ x, ‖ψ x‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) :
    MemLp w 3 volume ∧ (∫ x, ‖w x‖ ^ 3) ≤ M₃ ^ 3 := by
  have hw_asm : AEStronglyMeasurable w volume := hw_loc.aestronglyMeasurable
  let g : ℕ → Vec3 → ℝ := fun n ↦ (ball (0 : Vec3) n).indicator fun x ↦ min ‖w x‖ (n : ℝ)
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x ↦
    indicator_nonneg (fun _ _ ↦ le_min (norm_nonneg _) (Nat.cast_nonneg n)) x
  have hg_le_n : ∀ n x, g n x ≤ (n : ℝ) := fun n x ↦ by
    dsimp only [g]; by_cases hx : x ∈ ball (0 : Vec3) n
    · rw [indicator_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_notMem hx]; exact Nat.cast_nonneg n
  have hg_le_norm : ∀ n x, g n x ≤ ‖w x‖ := fun n x ↦ by
    dsimp only [g]; by_cases hx : x ∈ ball (0 : Vec3) n
    · rw [indicator_of_mem hx]; exact min_le_left _ _
    · rw [indicator_of_notMem hx]; exact norm_nonneg _
  have hg_asm : ∀ n, AEStronglyMeasurable (g n) volume := fun n ↦
    (hw_asm.norm.inf aestronglyMeasurable_const).indicator measurableSet_ball
  have hslice_n : ∀ n : ℕ, Integrable (fun x ↦ g n x ^ 3) volume ∧ (∫ x, g n x ^ 3) ≤ M₃ ^ 3 :=
    fun n ↦ by
    let v : Vec3 → Vec3 := (ball (0 : Vec3) n).indicator fun x ↦
      if w x = 0 then 0 else ((min ‖w x‖ (n : ℝ)) ^ 2 / ‖w x‖) • w x
    have hv_norm : ∀ x, ‖v x‖ = g n x ^ 2 := fun x ↦ by
      dsimp only [v, g]; by_cases hx : x ∈ ball (0 : Vec3) n
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        by_cases hwx : w x = 0
        · simp [hwx]
        · have hpos : 0 < ‖w x‖ := norm_pos_iff.mpr hwx
          simp only [hwx, ↓reduceIte]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    have hv_inner : ∀ x, g n x ^ 3 ≤ ⟪w x, v x⟫ := fun x ↦ by
      dsimp only [v, g]; by_cases hx : x ∈ ball (0 : Vec3) n
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        by_cases hwx : w x = 0
        · simp [hwx]
        · have hpos : 0 < ‖w x‖ := norm_pos_iff.mpr hwx
          simp only [hwx, ↓reduceIte]
          rw [inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_eq_mul_div, sq ‖w x‖, ← mul_assoc, mul_div_cancel_right₀ _ hpos.ne']
          have hle : min ‖w x‖ (n : ℝ) ≤ ‖w x‖ := min_le_left _ _
          nlinarith [sq_nonneg (min ‖w x‖ (n : ℝ))]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right]; norm_num
    have hv_asm : AEStronglyMeasurable v volume := by
      have heq : v =ᵐ[volume] (ball (0 : Vec3) n).indicator fun x ↦
          if hw_asm.mk w x = 0 then 0
          else ((min ‖hw_asm.mk w x‖ (n : ℝ)) ^ 2 / ‖hw_asm.mk w x‖) • hw_asm.mk w x :=
        hw_asm.ae_eq_mk.mono fun x hx ↦ by
          dsimp only [v]; by_cases h : x ∈ ball (0 : Vec3) n <;> simp [h, hx]
      have hm : Measurable (hw_asm.mk w) := hw_asm.stronglyMeasurable_mk.measurable
      exact ((Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
        ((((hm.norm.min measurable_const).pow_const 2).div hm.norm).smul hm)).indicator
        measurableSet_ball).aestronglyMeasurable.congr heq.symm
    have hv_le_ind : ∀ x, ‖v x‖ ≤ (ball (0 : Vec3) n).indicator (fun _ ↦ (n : ℝ) ^ 2) x :=
      fun x ↦ by
        rw [hv_norm x]; by_cases hx : x ∈ ball (0 : Vec3) n
        · rw [indicator_of_mem hx]; exact pow_le_pow_left₀ (hg_nn n x) (hg_le_n n x) 2
        · rw [indicator_of_notMem hx]; dsimp only [g]; rw [indicator_of_notMem hx]; norm_num
    have hv_1 : Integrable v volume :=
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := (n : ℝ) ^ 2) (hs := measure_ball_lt_top.ne))).mono' hv_asm
        (Eventually.of_forall hv_le_ind)
    have hg3_int : Integrable (fun x ↦ g n x ^ 3) volume :=
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := (n : ℝ) ^ 3) (hs := measure_ball_lt_top.ne))).mono'
        ((hg_asm n).pow 3) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hg_nn n x) 3)]
          by_cases hx : x ∈ ball (0 : Vec3) n
          · rw [indicator_of_mem hx]; exact pow_le_pow_left₀ (hg_nn n x) (hg_le_n n x) 3
          · rw [indicator_of_notMem hx]; dsimp only [g]; rw [indicator_of_notMem hx]; norm_num)
    have hv_32_eq : ∀ x, ‖v x‖ ^ (3 / 2 : ℝ) = g n x ^ 3 := fun x ↦ by
      rw [hv_norm x, ← Real.rpow_natCast (g n x) 2, ← Real.rpow_mul (hg_nn n x)]; norm_num
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2)) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
    have hv_32 : MemLp v (ENNReal.ofReal (3 / 2)) volume :=
      (integrable_norm_rpow_iff hv_asm (by norm_num) ENNReal.ofReal_ne_top).1 (by
        simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), hv_32_eq] using hg3_int)
    let ρ : ℕ → ContDiffBump (0 : Vec3) := fun m ↦
      ⟨(2 * ((m : ℝ) + 1))⁻¹, ((m : ℝ) + 1)⁻¹, by positivity,
        inv_strictAnti₀ (by positivity) (by linarith)⟩
    have hρ_tendsto : Tendsto (fun m ↦ (ρ m).rOut) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let ψ : ℕ → Vec3 → Vec3 := fun m ↦
      (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
    have hψ_cd : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m ↦
      (ρ m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ m).contDiff_normed hv_1.locallyIntegrable
    have hψ_zero : ∀ m x, x ∉ closedBall (0 : Vec3) ((n : ℝ) + 1) → ψ m x = 0 := fun m x hx ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hx
      change ∫ y, (ρ m).normed volume y • v (x - y) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      change (ρ m).normed volume y • v (x - y) = 0
      by_cases hy : y ∈ ball (0 : Vec3) ((m : ℝ) + 1)⁻¹
      · have hy_le : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le.trans
          (inv_le_one_of_one_le₀ (by linarith))
        have hxy : x - y ∉ ball (0 : Vec3) n := by
          rw [mem_ball_zero_iff, not_lt]
          have htri' : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - y) y
          linarith
        dsimp only [v]; rw [indicator_of_notMem hxy, smul_zero]
      · have hρ0 : (ρ m).normed volume y = 0 := by
          by_contra hne
          have hmem : y ∈ ball (0 : Vec3) (ρ m).rOut :=
            (ρ m).support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne
          exact hy hmem
        rw [hρ0, zero_smul]
    have hψ_cs : ∀ m, HasCompactSupport (ψ m) := fun m ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) ((n : ℝ) + 1))
        (Function.support_subset_iff'.mpr (hψ_zero m))
    have hψ_bound : ∀ m x, ‖ψ m x‖ ≤ (n : ℝ) ^ 2 := fun m x ↦ by
      change ‖∫ y, (ρ m).normed volume y • v (x - y)‖ ≤ (n : ℝ) ^ 2
      have hpt : ∀ y, ‖(ρ m).normed volume y • v (x - y)‖ ≤
          (ρ m).normed volume y * (n : ℝ) ^ 2 := fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg ((ρ m).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left ((hv_le_ind (x - y)).trans (by
          by_cases h : x - y ∈ ball (0 : Vec3) n
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]; positivity)) ((ρ m).nonneg_normed y)
      have hint_maj : Integrable (fun y ↦ (ρ m).normed volume y * (n : ℝ) ^ 2) volume :=
        ((ρ m).integrable_normed (μ := volume)).mul_const ((n : ℝ) ^ 2)
      have hmeas_int : AEStronglyMeasurable (fun y ↦ (ρ m).normed volume y • v (x - y)) volume :=
        ((ρ m).integrable_normed (μ := volume)).aestronglyMeasurable.smul
          (hv_asm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
      calc ‖∫ y, (ρ m).normed volume y • v (x - y)‖
          ≤ ∫ y, ‖(ρ m).normed volume y • v (x - y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, (ρ m).normed volume y * (n : ℝ) ^ 2 :=
            integral_mono (hint_maj.mono' hmeas_int.norm
              (Eventually.of_forall fun y ↦ by rw [norm_norm]; exact hpt y)) hint_maj hpt
        _ = (n : ℝ) ^ 2 := by rw [integral_mul_const, (ρ m).integral_normed, one_mul]
    have hψ_32 : ∀ m, (∫ x, ‖ψ m x‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        (∫ x, g n x ^ 3) ^ (2 / 3 : ℝ) := fun m ↦ by
      have hcon := TauCeti.eLpNorm_normed_convolution_le (p := ENNReal.ofReal (3 / 2))
        ENNReal.ofReal_ne_top (ρ m) hv_32
      have hψ_mem : MemLp (ψ m) (ENNReal.ofReal (3 / 2)) volume :=
        (hψ_cd m).continuous.memLp_of_hasCompactSupport (hψ_cs m)
      have hto := ENNReal.toReal_mono hv_32.eLpNorm_ne_top hcon
      rw [toReal_eLpNorm, toReal_eLpNorm,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofReal_ne_top
          hψ_mem.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofReal_ne_top hv_asm] at hto
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), hv_32_eq,
        show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] using hto
    have hl1_lim : Tendsto (fun m ↦ eLpNorm (ψ m - v) 1 volume) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hρ_tendsto
        (memLp_one_iff_integrable.mpr hv_1)
    obtain ⟨φ, _, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hl1_lim).exists_seq_tendsto_ae
    have hdom_int : Integrable ((closedBall (0 : Vec3) ((n : ℝ) + 1)).indicator
        fun x ↦ ‖w x‖ * (n : ℝ) ^ 2) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr <|
        (hw_loc.integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) ((n : ℝ) + 1))).norm.mul_const ((n : ℝ) ^ 2)
    have hlim_inner : Tendsto (fun j ↦ ∫ x, ⟪w x, ψ (φ j) x⟫) atTop (𝓝 (∫ x, ⟪w x, v x⟫)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun j ↦
        hw_asm.inner (hψ_cd (φ j)).continuous.aestronglyMeasurable) hdom_int (fun j ↦
        Eventually.of_forall fun x ↦ ?_) (hφ_ae.mono fun x hx ↦
          (continuous_const.inner continuous_id).continuousAt.tendsto.comp hx)
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ closedBall (0 : Vec3) ((n : ℝ) + 1)
      · rw [indicator_of_mem hx]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hψ_bound (φ j) x) (norm_nonneg _))
      · rw [indicator_of_notMem hx, hψ_zero (φ j) x hx, inner_zero_right, abs_zero]
    have hint_wv : Integrable (fun x ↦ ⟪w x, v x⟫) volume :=
      hdom_int.mono' (hw_asm.inner hv_asm) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ ball (0 : Vec3) n
        · rw [indicator_of_mem ((ball_subset_closedBall.trans
              (closedBall_subset_closedBall (by linarith))) hx)]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((hv_le_ind x).trans_eq (indicator_of_mem hx _)) (norm_nonneg _))
        · dsimp only [v]; rw [indicator_of_notMem hx, inner_zero_right, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) x)
    have hI_le : ∫ x, g n x ^ 3 ≤ M₃ * (∫ x, g n x ^ 3) ^ (2 / 3 : ℝ) :=
      (integral_mono hg3_int hint_wv hv_inner).trans <|
        le_of_tendsto hlim_inner (Eventually.of_forall fun j ↦
          (le_abs_self _).trans ((hdual (ψ (φ j)) (hψ_cd (φ j)) (hψ_cs (φ j))).trans
            (mul_le_mul_of_nonneg_left (hψ_32 (φ j)) hM₃)))
    refine ⟨hg3_int, ?_⟩
    set I := ∫ x, g n x ^ 3
    have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ pow_nonneg (hg_nn n x) 3
    rcases eq_or_lt_of_le hI_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hI_split : I = I ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      have hI13 : I ^ (1 / 3 : ℝ) ≤ M₃ := by
        conv_lhs at hI_le => rw [hI_split]
        exact le_of_mul_le_mul_right hI_le (Real.rpow_pos_of_pos hpos _)
      have hcub := pow_le_pow_left₀ (Real.rpow_nonneg hI_nn _) hI13 3
      rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul hI_nn,
        show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hcub
  let F : ℕ → Vec3 → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (g n x ^ 3)
  have hF_mono : Monotone F := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal <|
    pow_le_pow_left₀ (hg_nn m x) (by
      dsimp only [g]; by_cases hx : x ∈ ball (0 : Vec3) m
      · rw [indicator_of_mem hx, indicator_of_mem (ball_subset_ball (Nat.cast_le.mpr hmn) hx)]
        exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ ↦ le_min (norm_nonneg _) (Nat.cast_nonneg n)) x) 3
  have hF_sup : ∀ x, (⨆ n, F n x) = ‖w x‖ₑ ^ 3 := fun x ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg_nn n x) (hg_le_norm n x) 3)
    · obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ ‖w x‖)
      refine le_iSup_of_le n ?_
      dsimp only [F, g]
      rw [indicator_of_mem (mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hn)),
        min_eq_left ((le_max_right _ _).trans_lt hn).le, ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
  have hlint_le : (∫⁻ x, ‖w x‖ₑ ^ 3) ≤ ENNReal.ofReal (M₃ ^ 3) := by
    have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n ↦
      ((hg_asm n).pow 3).aemeasurable.ennreal_ofReal
    rw [show (fun x ↦ ‖w x‖ₑ ^ 3) = fun x ↦ ⨆ n, F n x from funext fun x ↦ (hF_sup x).symm,
      lintegral_iSup' hF_meas (Eventually.of_forall fun _ _ _ hmn ↦ hF_mono hmn _)]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hslice_n n).1
      (Eventually.of_forall fun x ↦ pow_nonneg (hg_nn n x) 3)]
    exact ENNReal.ofReal_le_ofReal (hslice_n n).2
  have hw_mem3 : MemLp w 3 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw_asm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact (ENNReal.rpow_le_rpow hlint_le (by norm_num)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  refine ⟨hw_mem3, (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hM₃ 3)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (hw_mem3.integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)]
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hlint_le

/-- Every-slice $L^3(\mathbb{R}^3)$ norm upgrade under weak-$L^2_{\mathrm{loc}}$ continuity: if
$u(\cdot, t) \in L^1_{\mathrm{loc}}(\mathbb{R}^3)$ for every $t \in [0, T]$, $t \mapsto \int
\langle u(x, t), \psi(x)\rangle\,dx$ is continuous on $[0, T]$ for every
$\psi \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$, and $\|u(\cdot, t)\|_{L^3} \le M_3$ for almost
every $t \in (0, T)$, then $u(\cdot, t) \in L^3(\mathbb{R}^3)$ and
$\int_{\mathbb{R}^3} \|u(x, t)\|^3\,dx \le M_3^3$ hold for *every* $t \in [0, T]$ (including
$t = 0$ and $t = T$). -/
theorem memLp_three_and_integral_norm_pow_three_le_of_weakL2ContinuousOn
    {T M₃ : ℝ} (hT : 0 < T) (hM₃ : 0 ≤ M₃) {u : Spacetime3 → Vec3}
    (hu_loc : ∀ t ∈ Icc 0 T, LocallyIntegrable (fun x ↦ u (x, t)) volume)
    (hu_wcont : ∀ ψ : Vec3 → Vec3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t ↦ ∫ x, ⟪u (x, t), ψ x⟫) (Icc 0 T))
    (hl3_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, t)) 3 volume ∧ (∫ x, ‖u (x, t)‖ ^ 3) ≤ M₃ ^ 3) :
    ∀ t ∈ Icc 0 T,
      MemLp (fun x ↦ u (x, t)) 3 volume ∧ (∫ x, ‖u (x, t)‖ ^ 3) ≤ M₃ ^ 3 := fun t ht ↦ by
  refine memLp_three_and_integral_le_of_duality hM₃ (hu_loc t ht) fun ψ hψ hψ_cs ↦ ?_
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal 3) (ENNReal.ofReal (3 / 2)) := hpq.ennrealOfReal
  have hψ_32 : MemLp (fun x ↦ ‖ψ x‖) (ENNReal.ofReal (3 / 2)) volume :=
    hψ.continuous.norm.memLp_of_hasCompactSupport hψ_cs.norm
  refine le_of_continuousOn_Icc_of_ae_Ioo hT
    (continuous_abs.comp_continuousOn (hu_wcont ψ hψ hψ_cs)) ?_ ht
  refine hl3_ae.mono fun s ⟨hs_mem, hs_le⟩ ↦ ?_
  have hs_mem' : MemLp (fun x ↦ ‖u (x, s)‖) (ENNReal.ofReal 3) volume := by
    simpa only [show ENNReal.ofReal (3 : ℝ) = 3 by norm_num] using hs_mem.norm
  have hint_prod : Integrable (fun x ↦ ‖u (x, s)‖ * ‖ψ x‖) volume := hs_mem'.integrable_mul hψ_32
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hs_mem' hψ_32
  have hM_le : (∫ x, ‖u (x, s)‖ ^ 3) ^ (1 / 3 : ℝ) ≤ M₃ :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3) hs_le
      (by norm_num)).trans_eq (by rw [← Real.rpow_natCast M₃ 3, ← Real.rpow_mul hM₃]; norm_num)
  rw [show (∫ x, ‖u (x, s)‖ ^ (3 : ℝ)) = ∫ x, ‖u (x, s)‖ ^ 3 from
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.rpow_ofNat _ 3),
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  calc |∫ x, ⟪u (x, s), ψ x⟫|
      = ‖∫ x, ⟪u (x, s), ψ x⟫‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖⟪u (x, s), ψ x⟫‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u (x, s)‖ * ‖ψ x‖ :=
        integral_mono (hint_prod.mono' ((hs_mem.aestronglyMeasurable.inner
          hψ.continuous.aestronglyMeasurable).norm)
          (Eventually.of_forall fun x ↦ by
            rw [norm_norm, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))
          hint_prod (fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    _ ≤ (∫ x, ‖u (x, s)‖ ^ 3) ^ (1 / 3 : ℝ) * (∫ x, ‖ψ x‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := hhold
    _ ≤ M₃ * (∫ x, ‖ψ x‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hM_le
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)

end IncompressibleNavierStokes

end
