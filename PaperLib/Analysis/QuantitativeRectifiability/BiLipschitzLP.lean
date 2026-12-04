module

public import PaperLib.Analysis.QuantitativeRectifiability.SquareFunctionT1
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzExtension

/-!
# Littlewood–Paley $L^2$ Bounds on Global Bi-Lipschitz Images

This module establishes the Carleson packing and volume $L^2$ discrete Littlewood–Paley bounds on
the image $\Gamma = g(\mathbb{R}^d) \subseteq \mathbb{R}^N$ of any global $(L_1, L_2)$-bi-Lipschitz
map $g : \mathbb{R}^d \to \mathbb{R}^N$:
1. `MeasureTheory.bilipschitz_carleson_waveletAvg`: the pushforward measure
   $\nu = g_* \mathcal{L}^d$ satisfies the Carleson packing condition for the wavelet averages
   `waveletAvg d ψ ν`, reduced directly to `MeasureTheory.dorronsoro_tsum_le` via the oddness
   of $\psi$ and Cauchy–Schwarz on symmetric balls.
2. `MeasureTheory.bilipschitz_squareFunction_volume_L2`: applying
   `MeasureTheory.squareFunction_T1_bound` to $\nu = g_* \mathcal{L}^d$ yields the uniform
   $L^2(\mathbb{R}^d)$ square-function bound.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BiLipschitzHelpers

/-- The integral of an odd function over a centered ball vanishes. -/
private theorem setIntegral_ball_zero_eq_zero_of_odd {d : ℕ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hodd : ∀ h, f (-h) = -f h) :
    ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f h = 0 := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  have h1 := integral_neg_eq_self (B.indicator f) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hneg : (fun h ↦ B.indicator f (-h)) = fun h ↦ -(B.indicator f h) := by
    ext h
    have hmem : -h ∈ B ↔ h ∈ B := by simp [B, Metric.mem_ball]
    by_cases hh : h ∈ B
    · rw [Set.indicator_of_mem (hmem.mpr hh), Set.indicator_of_mem hh, hodd]
    · rw [Set.indicator_of_notMem (mt hmem.mp hh), Set.indicator_of_notMem hh, neg_zero]
  rw [hneg, integral_neg] at h1
  linarith

/-- Global lower and upper $d$-ADR bounds for the pushforward measure `Measure.map g volume`
of a global $(L_1, L_2)$-bi-Lipschitz map $g : \mathbb{R}^d \to \mathbb{R}^N$. -/
private theorem map_volume_adr_bounds {d N : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hg_lip : LipschitzWith L₁ g) (hg_anti : AntilipschitzWith L₂ g) :
    let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    (0 < ω) ∧
    (∀ x ∈ Set.range g, ∀ r > 0,
      ENNReal.ofReal ((ω / (L₁ : ℝ) ^ d) * r ^ d) ≤
        Measure.map g volume (Metric.ball x r)) ∧
    (∀ x ∈ Set.range g, ∀ r > 0,
      Measure.map g volume (Metric.closedBall x r) ≤
        ENNReal.ofReal ((ω * (L₂ : ℝ) ^ d) * r ^ d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at this
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB₁_pos : 0 < volume B₁ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hB₁_lt : volume B₁ < ⊤ := measure_ball_lt_top
  set ω : ℝ := (volume B₁).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos hB₁_pos.ne' hB₁_lt.ne
  have hω_eq : volume B₁ = ENNReal.ofReal ω := (ENNReal.ofReal_toReal hB₁_lt.ne).symm
  refine ⟨hω_pos, ?_, ?_⟩
  · rintro _ ⟨u₀, rfl⟩ r hr
    rw [Measure.map_apply hg_lip.continuous.measurable Metric.isOpen_ball.measurableSet]
    have hsub : Metric.ball u₀ (r / (L₁ : ℝ)) ⊆ g ⁻¹' Metric.ball (g u₀) r := by
      intro u hu
      rw [Set.mem_preimage, Metric.mem_ball]
      have h1 : dist u u₀ < r / (L₁ : ℝ) := Metric.mem_ball.mp hu
      have h2 := hg_lip.dist_le_mul u u₀
      calc dist (g u) (g u₀) ≤ (L₁ : ℝ) * dist u u₀ := h2
        _ < (L₁ : ℝ) * (r / (L₁ : ℝ)) := mul_lt_mul_of_pos_left h1 hL₁
        _ = r := mul_div_cancel₀ r hL₁.ne'
    calc ENNReal.ofReal ((ω / (L₁ : ℝ) ^ d) * r ^ d)
        = ENNReal.ofReal ((r / (L₁ : ℝ)) ^ d) * ENNReal.ofReal ω := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [div_pow]; ring
      _ = volume (Metric.ball u₀ (r / (L₁ : ℝ))) := by
          rw [Measure.addHaar_ball volume u₀ (by positivity), finrank_euclideanSpace_fin, hω_eq]
      _ ≤ volume (g ⁻¹' Metric.ball (g u₀) r) := measure_mono hsub
  · rintro _ ⟨u₀, rfl⟩ r hr
    rw [Measure.map_apply hg_lip.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    have hsub : g ⁻¹' Metric.closedBall (g u₀) r ⊆ Metric.closedBall u₀ ((L₂ : ℝ) * r) := by
      intro u hu
      rw [Metric.mem_closedBall]
      have h1 : dist (g u) (g u₀) ≤ r := Metric.mem_closedBall.mp hu
      exact (hg_anti.le_mul_dist u u₀).trans (mul_le_mul_of_nonneg_left h1 L₂.coe_nonneg)
    calc volume (g ⁻¹' Metric.closedBall (g u₀) r)
        ≤ volume (Metric.closedBall u₀ ((L₂ : ℝ) * r)) := measure_mono hsub
      _ = ENNReal.ofReal (((L₂ : ℝ) * r) ^ d) * ENNReal.ofReal ω := by
          rw [Measure.addHaar_closedBall volume u₀ (by positivity),
            finrank_euclideanSpace_fin, hω_eq]
      _ = ENNReal.ofReal ((ω * (L₂ : ℝ) ^ d) * r ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow]; ring

end BiLipschitzHelpers

section CarlesonAndL2

/-- **Carleson packing bound for wavelet averages on a global bi-Lipschitz image.**
For any $d \ge 1$, $L_1, L_2 > 0$, and smooth compactly supported odd wavelet kernel
$\psi : \mathbb{R}^N \to \mathbb{R}$, there exists $C_{\mathrm{Carl}} > 0$ depending only on
$(d, N, L_1, L_2, \psi)$ such that for every global $(L_1, L_2)$-bi-Lipschitz map
$g : \mathbb{R}^d \to \mathbb{R}^N$, the pushforward measure $\nu = g_* \mathcal{L}^d$ satisfies
the Carleson packing condition for `waveletAvg d ψ ν`. -/
theorem bilipschitz_carleson_waveletAvg {d N : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_Carl : ℝ, 0 < C_Carl ∧
      ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith L₁ g → AntilipschitzWith L₂ g →
        let ν : Measure (EuclideanSpace ℝ (Fin N)) := Measure.map g volume
        ∀ x ∈ Set.range g, ∀ r > 0,
          (∑' k : ℤ, if (2 : ℝ) ^ k < r then
            ∫⁻ y in Metric.ball x r, ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
            else 0) ≤ ENNReal.ofReal (C_Carl * r ^ d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w ⟨0, hd⟩) h
    simp at this
  obtain ⟨R_ψ, M_ψ, L_ψ, hR_ge, hM_ge, hL_ge, hψ_supp, hψ_sup, hψ_lip⟩ :=
    hψ.exists_support_sup_lip_bounds
  have hR_pos : 0 < R_ψ := by linarith
  have hM_pos : 0 < M_ψ := by linarith
  have hL_pos : 0 < L_ψ := by linarith
  set ρ : ℝ := (L₂ : ℝ) * R_ψ + 1
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨C_D, hCD_pos, hDor⟩ := dorronsoro_tsum_le (d := d) (N := N) hd hρ_pos
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB₁_pos : 0 < volume B₁ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hB₁_lt : volume B₁ < ⊤ := measure_ball_lt_top
  set ω : ℝ := (volume B₁).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos hB₁_pos.ne' hB₁_lt.ne
  have hω_eq : volume B₁ = ENNReal.ofReal ω := (ENNReal.ofReal_toReal hB₁_lt.ne).symm
  let C_fac : ℝ := (L_ψ * ρ ^ d * ω) ^ 2
  let C_Carl : ℝ :=
    C_fac * C_D * ((3 * (L₁ : ℝ)) ^ 2) * (2 * (ρ + (L₂ : ℝ) + 1)) ^ d * ω
  have hCfac_pos : 0 < C_fac := by dsimp [C_fac]; positivity
  have hCarl_pos : 0 < C_Carl := by dsimp [C_Carl]; positivity
  refine ⟨C_Carl, hCarl_pos, fun g hg_lip hg_anti x hx r hr ↦ ?_⟩
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := Measure.map g volume
  obtain ⟨u₀, rfl⟩ := hx
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ k) := fun k ↦
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hψk_odd : ∀ (k : ℤ) (z : EuclideanSpace ℝ (Fin N)),
      dyadicScaledKernel d ψ k (-z) = -dyadicScaledKernel d ψ k z := fun k z ↦ by
    rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, smul_neg,
      (isSmoothCompactOddKernel_iff.mp hψ).2.2, mul_neg]
  have hψk_supp : ∀ (k : ℤ) (z : EuclideanSpace ℝ (Fin N)),
      R_ψ * (2 : ℝ) ^ k ≤ ‖z‖ → dyadicScaledKernel d ψ k z = 0 := fun k z hz ↦ by
    rw [dyadicScaledKernel_apply]
    have h1 : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R_ψ = (2 : ℝ) ^ (-k) * (R_ψ * (2 : ℝ) ^ k) := by
            rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    rw [hψ_supp _ h1, mul_zero]
  have hψk_lip : ∀ (k : ℤ) (z₁ z₂ : EuclideanSpace ℝ (Fin N)),
      |dyadicScaledKernel d ψ k z₁ - dyadicScaledKernel d ψ k z₂| ≤
        L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖z₁ - z₂‖ := fun k z₁ z₂ ↦ by
    rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ (-k)) ^ d * |ψ ((2 : ℝ) ^ (-k) • z₁) - ψ ((2 : ℝ) ^ (-k) • z₂)|
        ≤ ((2 : ℝ) ^ (-k)) ^ d *
            (L_ψ * ‖(2 : ℝ) ^ (-k) • z₁ - (2 : ℝ) ^ (-k) • z₂‖) :=
          mul_le_mul_of_nonneg_left (hψ_lip _ _) (by positivity)
      _ = L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖z₁ - z₂‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ]; ring
  let g_shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) := fun w ↦ g (w + u₀)
  have hgs_lip : LipschitzWith L₁ g_shift :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      simpa [g_shift, dist_eq_norm] using hg_lip.dist_le_mul (w₁ + u₀) (w₂ + u₀)
  let R_cut : ℝ := (ρ + (L₂ : ℝ) + 1) * r
  have hRcut_pos : 0 < R_cut := by dsimp [R_cut]; positivity
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) :=
    lipschitzCutoffMap R_cut g_shift
  have hG_lip : LipschitzWith (3 * L₁) G := lipschitzWith_lipschitzCutoffMap hRcut_pos hgs_lip
  have hG_cpt : HasCompactSupport G := hasCompactSupport_lipschitzCutoffMap hRcut_pos g_shift
  have hG_tsupp : tsupport G ⊆ Metric.closedBall 0 (2 * R_cut) :=
    tsupport_lipschitzCutoffMap_subset hRcut_pos g_shift
  have hwav_meas : ∀ k : ℤ, Measurable (waveletAvg d ψ ν k) := fun k ↦ by
    have hloc : IsLocallyFiniteMeasure ν := by
      have ⟨_, _, hν_up⟩ := map_volume_adr_bounds hd hL₁ hL₂ hg_lip hg_anti
      have hν_supp : ν (Set.range g)ᶜ = 0 := by
        rw [Measure.map_apply hg_lip.continuous.measurable
          (hg_anti.isClosed_range hg_lip.uniformContinuous).measurableSet.compl]
        simp
      exact ⟨fun y ↦ ⟨Metric.closedBall y 1, Metric.closedBall_mem_nhds y zero_lt_one,
        (measure_closedBall_le_everywhere hν_supp hν_up y zero_lt_one).trans_lt
          ENNReal.ofReal_lt_top⟩⟩
    have : SigmaFinite ν := inferInstance
    exact (((hψk_cont k).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
      ).integral_prod_right'.measurable
  have hpoint : ∀ (k : ℤ), (2 : ℝ) ^ k < r →
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((L₂ : ℝ) * r),
        ENNReal.ofReal (waveletAvg d ψ ν k (g (w + u₀)) ^ 2) ≤
          ENNReal.ofReal C_fac *
            ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
              ENNReal.ofReal
                ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
                  (2 : ℝ) ^ k) ^ 2) := by
    intro k hk_lt w hw
    set u : EuclideanSpace ℝ (Fin d) := w + u₀
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (ρ * (2 : ℝ) ^ k)
    set L := fderiv ℝ (dorronsoroMollify G k) w
    have hB_pos : 0 < volume B := Metric.measure_ball_pos volume 0 (by positivity)
    have hB_lt : volume B < ⊤ := measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_lt⟩
    have hB_vol : volume B = ENNReal.ofReal (ρ ^ d * ((2 : ℝ) ^ k) ^ d * ω) := by
      rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity),
        finrank_euclideanSpace_fin, hω_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow]
    have hB_toReal : (volume B).toReal = ρ ^ d * ((2 : ℝ) ^ k) ^ d * ω := by
      rw [hB_vol, ENNReal.toReal_ofReal (by positivity)]
    have hwav_eq_int : waveletAvg d ψ ν k (g u) =
        ∫ h in B, (dyadicScaledKernel d ψ k (g u - g (u + h)) -
          dyadicScaledKernel d ψ k (-(L h))) := by
      have h1 : waveletAvg d ψ ν k (g u) = ∫ v, dyadicScaledKernel d ψ k (g u - g v) := by
        change ∫ y, dyadicScaledKernel d ψ k (g u - y) ∂Measure.map g volume = _
        exact integral_map hg_lip.continuous.aemeasurable
          ((hψk_cont k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have h2 : ∫ v, dyadicScaledKernel d ψ k (g u - g v) =
          ∫ h, dyadicScaledKernel d ψ k (g u - g (u + h)) :=
        (integral_add_left_eq_self (fun v ↦ dyadicScaledKernel d ψ k (g u - g v)) u).symm
      have h3 : ∫ h, dyadicScaledKernel d ψ k (g u - g (u + h)) =
          ∫ h in B, dyadicScaledKernel d ψ k (g u - g (u + h)) := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
        by_cases hh : h ∈ B
        · rw [Set.indicator_of_mem hh]
        · rw [Set.indicator_of_notMem hh]
          have hge : ρ * (2 : ℝ) ^ k ≤ ‖h‖ := by
            simpa [B, Metric.mem_ball, dist_zero_right] using hh
          have hanti := hg_anti.le_mul_dist (u + h) u
          rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_sub_rev] at hanti
          have hnorm_ge : R_ψ * (2 : ℝ) ^ k ≤ ‖g u - g (u + h)‖ := by
            have hstep :
                (L₂ : ℝ) * (R_ψ * (2 : ℝ) ^ k) ≤ (L₂ : ℝ) * ‖g u - g (u + h)‖ :=
              calc (L₂ : ℝ) * (R_ψ * (2 : ℝ) ^ k)
                  ≤ ρ * (2 : ℝ) ^ k := by
                    dsimp [ρ]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
                _ ≤ ‖h‖ := hge
                _ ≤ (L₂ : ℝ) * ‖g u - g (u + h)‖ := hanti
            exact le_of_mul_le_mul_left hstep hL₂
          exact hψk_supp k _ hnorm_ge
      have h4 : ∫ h in B, dyadicScaledKernel d ψ k (-(L h)) = 0 :=
        setIntegral_ball_zero_eq_zero_of_odd fun h ↦ by
          rw [map_neg, neg_neg, ← neg_neg (L h), hψk_odd, neg_neg]
      have hint1 :
          IntegrableOn (fun h ↦ dyadicScaledKernel d ψ k (g u - g (u + h))) B volume := by
        have hcont : Continuous (fun h ↦ dyadicScaledKernel d ψ k (g u - g (u + h))) :=
          (hψk_cont k).comp (continuous_const.sub (hg_lip.continuous.comp
            (continuous_const.add continuous_id)))
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (ρ * (2 : ℝ) ^ k))).mono_set Metric.ball_subset_closedBall
      have hint2 : IntegrableOn (fun h ↦ dyadicScaledKernel d ψ k (-(L h))) B volume := by
        have hcont : Continuous (fun h ↦ dyadicScaledKernel d ψ k (-(L h))) :=
          (hψk_cont k).comp (L.continuous.neg)
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (ρ * (2 : ℝ) ^ k))).mono_set Metric.ball_subset_closedBall
      rw [h1, h2, h3, integral_sub hint1 hint2, h4, sub_zero]
    let e : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      ‖G (w + h) - G w - L h‖ / (2 : ℝ) ^ k
    have he_cont : Continuous e :=
      ((((hG_lip.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
        L.continuous).norm).div_const _
    have he_mem2 : MemLp e 2 (volume.restrict B) := by
      obtain ⟨Ce, hCe⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
        (ρ * (2 : ℝ) ^ k)).exists_bound_of_continuousOn he_cont.continuousOn
      refine MemLp.of_bound he_cont.aestronglyMeasurable Ce ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with h hh
      exact hCe h (Metric.ball_subset_closedBall hh)
    have h1_mem2 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict B) :=
      memLp_const 1
    have hG_agree : ∀ h ∈ B, g (u + h) - g u = G (w + h) - G w := fun h hh ↦ by
      have hw_lt : ‖w‖ < (L₂ : ℝ) * r := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hh_lt : ‖h‖ < ρ * (2 : ℝ) ^ k := by
        simpa [B, Metric.mem_ball, dist_zero_right] using hh
      have hw_le : ‖w‖ ≤ R_cut := by dsimp [R_cut]; nlinarith
      have hwh_le : ‖w + h‖ ≤ R_cut := by
        have htri := norm_add_le w h
        dsimp [R_cut]; nlinarith
      dsimp [G]
      rw [lipschitzCutoffMap_eq_sub hRcut_pos g_shift hwh_le,
        lipschitzCutoffMap_eq_sub hRcut_pos g_shift hw_le]
      dsimp [g_shift, u]
      rw [add_right_comm w h u₀, sub_sub_sub_cancel_right]
    have habs_le : |waveletAvg d ψ ν k (g u)| ≤
        L_ψ * ((2 : ℝ) ^ (-k)) ^ d * ∫ h in B, e h := by
      rw [hwav_eq_int]
      have h_int_e : IntegrableOn e B volume :=
        (he_cont.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (ρ * (2 : ℝ) ^ k))).mono_set Metric.ball_subset_closedBall
      calc |∫ h in B, (dyadicScaledKernel d ψ k (g u - g (u + h)) -
              dyadicScaledKernel d ψ k (-(L h)))|
          ≤ ∫ h in B, |dyadicScaledKernel d ψ k (g u - g (u + h)) -
              dyadicScaledKernel d ψ k (-(L h))| := abs_integral_le_integral_abs
        _ ≤ ∫ h in B, L_ψ * ((2 : ℝ) ^ (-k)) ^ d * e h := by
            refine setIntegral_mono_on ?_ (h_int_e.const_mul _)
              Metric.isOpen_ball.measurableSet fun h hh ↦ ?_
            · have hcont : Continuous (fun h ↦ |dyadicScaledKernel d ψ k (g u - g (u + h)) -
                  dyadicScaledKernel d ψ k (-(L h))|) :=
                (((hψk_cont k).comp (continuous_const.sub
                  (hg_lip.continuous.comp (continuous_const.add continuous_id)))).sub
                  ((hψk_cont k).comp L.continuous.neg)).abs
              exact (hcont.continuousOn.integrableOn_compact
                (isCompact_closedBall 0 (ρ * (2 : ℝ) ^ k))).mono_set Metric.ball_subset_closedBall
            · have hdiff : (g u - g (u + h)) - (-(L h)) = -(G (w + h) - G w - L h) := by
                rw [← hG_agree h hh]; abel
              calc |dyadicScaledKernel d ψ k (g u - g (u + h)) -
                      dyadicScaledKernel d ψ k (-(L h))|
                  ≤ L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖(g u - g (u + h)) - (-(L h))‖ :=
                    hψk_lip k _ _
                _ = L_ψ * ((2 : ℝ) ^ (-k)) ^ d * e h := by
                    rw [hdiff, norm_neg, pow_succ, zpow_neg]
                    dsimp [e]; ring
        _ = L_ψ * ((2 : ℝ) ^ (-k)) ^ d * ∫ h in B, e h := integral_const_mul _ _
    have hcs : (∫ h in B, e h) ^ 2 ≤ (volume B).toReal * ∫ h in B, e h ^ 2 := by
      have h0 : |∫ h in B, (1 : ℝ) * e h| ≤
          Real.sqrt (∫ h in B, (1 : ℝ) ^ 2) * Real.sqrt (∫ h in B, e h ^ 2) :=
        abs_integral_mul_le_sqrt_mul_sqrt h1_mem2 he_mem2
      simp only [one_mul, one_pow] at h0
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h0 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ zero_le_one),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
      have hone : ∫ _ in B, (1 : ℝ) = (volume B).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rwa [hone] at hsq
    have hsq_bound : waveletAvg d ψ ν k (g u) ^ 2 ≤
        (L_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2 * ((volume B).toReal * ∫ h in B, e h ^ 2) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rw [sq_abs, mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    have havg_eq : ENNReal.ofReal (∫ h in B, e h ^ 2) =
        volume B * ⨍⁻ h in B, ENNReal.ofReal (e h ^ 2) := by
      rw [← lintegral_ofReal_sq_eq_ofReal_integral_sq he_mem2, setLAverage_eq,
        ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hB_pos.ne' hB_lt.ne, one_mul]
    calc ENNReal.ofReal (waveletAvg d ψ ν k (g u) ^ 2)
        ≤ ENNReal.ofReal
            ((L_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2 * ((volume B).toReal * ∫ h in B, e h ^ 2)) :=
          ENNReal.ofReal_le_ofReal hsq_bound
      _ = ENNReal.ofReal ((L_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2 * (volume B).toReal) *
            ENNReal.ofReal (∫ h in B, e h ^ 2) := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((L_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2 * (volume B).toReal) *
            (volume B * ⨍⁻ h in B, ENNReal.ofReal (e h ^ 2)) := by rw [havg_eq]
      _ = ENNReal.ofReal C_fac * ⨍⁻ h in B, ENNReal.ofReal (e h ^ 2) := by
          rw [hB_toReal, ← mul_assoc, hB_vol, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          dsimp [C_fac]
          rw [mul_pow, zpow_neg, inv_pow]
          field_simp [show ((2 : ℝ) ^ k) ^ d ≠ 0 by positivity]
  have hterm : ∀ k : ℤ,
      (if (2 : ℝ) ^ k < r then
        ∫⁻ y in Metric.ball (g u₀) r, ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
      else 0) ≤
      ENNReal.ofReal C_fac * ∫⁻ w : EuclideanSpace ℝ (Fin d),
        ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal
            ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
              (2 : ℝ) ^ k) ^ 2) := by
    intro k
    by_cases hk : (2 : ℝ) ^ k < r
    · simp only [hk, ↓reduceIte]
      have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
          (Metric.ball (g u₀) r).indicator
            (fun z ↦ ENNReal.ofReal (waveletAvg d ψ ν k z ^ 2)) y) :=
        (ENNReal.measurable_ofReal.comp ((hwav_meas k).pow_const 2)).indicator
          Metric.isOpen_ball.measurableSet
      have hpull : ∫⁻ y in Metric.ball (g u₀) r,
            ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν =
          ∫⁻ u in g ⁻¹' Metric.ball (g u₀) r,
            ENNReal.ofReal (waveletAvg d ψ ν k (g u) ^ 2) := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
          ← lintegral_indicator (hg_lip.continuous.measurable Metric.isOpen_ball.measurableSet)]
        have hmap := lintegral_map hm_y hg_lip.continuous.measurable (μ := volume)
        rw [hmap]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : g u ∈ Metric.ball (g u₀) r <;> simp [hu]
      have hsub : g ⁻¹' Metric.ball (g u₀) r ⊆ Metric.ball u₀ ((L₂ : ℝ) * r) := by
        intro u hu
        rw [Metric.mem_ball]
        have h1 : dist (g u) (g u₀) < r := Metric.mem_ball.mp hu
        exact (hg_anti.le_mul_dist u u₀).trans_lt (mul_lt_mul_of_pos_left h1 hL₂)
      have hshift : ∫⁻ u in Metric.ball u₀ ((L₂ : ℝ) * r),
            ENNReal.ofReal (waveletAvg d ψ ν k (g u) ^ 2) =
          ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((L₂ : ℝ) * r),
            ENNReal.ofReal (waveletAvg d ψ ν k (g (w + u₀)) ^ 2) := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
          ← lintegral_indicator Metric.isOpen_ball.measurableSet,
          ← lintegral_add_right_eq_self _ u₀]
        refine lintegral_congr fun w ↦ ?_
        have hmem : w + u₀ ∈ Metric.ball u₀ ((L₂ : ℝ) * r) ↔
            w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((L₂ : ℝ) * r) := by
          simp [Metric.mem_ball, dist_eq_norm]
        by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((L₂ : ℝ) * r)
        · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
      calc ∫⁻ y in Metric.ball (g u₀) r, ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
          = ∫⁻ u in g ⁻¹' Metric.ball (g u₀) r,
              ENNReal.ofReal (waveletAvg d ψ ν k (g u) ^ 2) := hpull
        _ ≤ ∫⁻ u in Metric.ball u₀ ((L₂ : ℝ) * r),
              ENNReal.ofReal (waveletAvg d ψ ν k (g u) ^ 2) := lintegral_mono_set hsub
        _ = ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((L₂ : ℝ) * r),
              ENNReal.ofReal (waveletAvg d ψ ν k (g (w + u₀)) ^ 2) := hshift
        _ ≤ ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((L₂ : ℝ) * r),
              ENNReal.ofReal C_fac *
                ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
                  ENNReal.ofReal
                    ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
                      (2 : ℝ) ^ k) ^ 2) :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet (hpoint k hk)
        _ ≤ ∫⁻ w : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal C_fac *
                ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
                  ENNReal.ofReal
                    ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
                      (2 : ℝ) ^ k) ^ 2) := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal C_fac * ∫⁻ w : EuclideanSpace ℝ (Fin d),
              ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
                ENNReal.ofReal
                  ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
                    (2 : ℝ) ^ k) ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · simp only [hk, ↓reduceIte]; exact bot_le
  have hvol_tsupp : volume (tsupport G) ≤ ENNReal.ofReal ((2 * R_cut) ^ d * ω) := by
    calc volume (tsupport G)
        ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R_cut)) :=
          measure_mono hG_tsupp
      _ = ENNReal.ofReal ((2 * R_cut) ^ d) * ENNReal.ofReal ω := by
          rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity),
            finrank_euclideanSpace_fin, hω_eq]
      _ = ENNReal.ofReal ((2 * R_cut) ^ d * ω) := (ENNReal.ofReal_mul (by positivity)).symm
  calc (∑' k : ℤ, if (2 : ℝ) ^ k < r then
          ∫⁻ y in Metric.ball (g u₀) r, ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
        else 0)
      ≤ ∑' k : ℤ, ENNReal.ofReal C_fac * ∫⁻ w : EuclideanSpace ℝ (Fin d),
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal
              ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
                (2 : ℝ) ^ k) ^ 2) := tsum_le_tsum hterm
    _ = ENNReal.ofReal C_fac * ∑' k : ℤ, ∫⁻ w : EuclideanSpace ℝ (Fin d),
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal
              ((‖G (w + h) - G w - fderiv ℝ (dorronsoroMollify G k) w h‖ /
                (2 : ℝ) ^ k) ^ 2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C_fac *
          (ENNReal.ofReal (C_D * ((3 * L₁ : ℝ≥0) : ℝ) ^ 2) * volume (tsupport G)) :=
        mul_le_mul_right (hDor hG_lip hG_cpt) _
    _ ≤ ENNReal.ofReal C_fac *
          (ENNReal.ofReal (C_D * ((3 * L₁ : ℝ≥0) : ℝ) ^ 2) *
            ENNReal.ofReal ((2 * R_cut) ^ d * ω)) :=
        mul_le_mul_right (mul_le_mul_right hvol_tsupp _) _
    _ = ENNReal.ofReal (C_Carl * r ^ d) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hr_pow : (2 * R_cut) ^ d = (2 * (ρ + (L₂ : ℝ) + 1)) ^ d * r ^ d := by
          dsimp only [R_cut]; rw [← mul_assoc, mul_pow]
        rw [hr_pow]
        dsimp only [C_Carl]
        push_cast
        ring

/-- **Uniform $L^2(\mathbb{R}^d)$ square-function bound on a global bi-Lipschitz image.**
For any $d \ge 1$, $L_1, L_2 > 0$, and smooth compactly supported odd kernel
$\psi : \mathbb{R}^N \to \mathbb{R}$, there exists $C_2 > 0$ depending only on
$(d, N, L_1, L_2, \psi)$ such that for every global $(L_1, L_2)$-bi-Lipschitz map
$g : \mathbb{R}^d \to \mathbb{R}^N$ and every $f \in L^2(\mathbb{R}^d)$,
$$\sum_{k \in \mathbb{Z}} \int_{\mathbb{R}^d}
    \Bigl(\int_{\mathbb{R}^d} \psi_{d,k}(g(u) - g(v)) f(v) \, dv\Bigr)^2 du
  \le C_2 \int_{\mathbb{R}^d} f(v)^2 \, dv.$$ -/
theorem bilipschitz_squareFunction_volume_L2 {d N : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith L₁ g → AntilipschitzWith L₂ g →
        ∀ ⦃f : EuclideanSpace ℝ (Fin d) → ℝ⦄, MemLp f 2 volume →
          (∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal
              ((∫ v : EuclideanSpace ℝ (Fin d),
                dyadicScaledKernel d ψ k (g u - g v) * f v) ^ 2)) ≤
          ENNReal.ofReal C₂ *
            ∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f v ^ 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w ⟨0, hd⟩) h
    simp at this
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_ball_lt_top.ne
  let c₁ : ℝ := ω / (L₁ : ℝ) ^ d
  let c₂ : ℝ := ω * (L₂ : ℝ) ^ d
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  obtain ⟨C_Carl, hCarl_pos, hCarl⟩ :=
    bilipschitz_carleson_waveletAvg (N := N) hd hL₁ hL₂ hψ
  obtain ⟨C_T1, hCT1_pos, hT1⟩ := squareFunction_T1_bound (d := d) hc₁ hc₂ hCarl_pos hψ
  refine ⟨C_T1, hCT1_pos, fun g hg_lip hg_anti f hf ↦ ?_⟩
  set Γ : Set (EuclideanSpace ℝ (Fin N)) := Set.range g
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := Measure.map g volume
  have hΓ_closed : IsClosed Γ := hg_anti.isClosed_range hg_lip.uniformContinuous
  have hΓ_meas : MeasurableSet Γ := hΓ_closed.measurableSet
  have hν_supp : ν Γᶜ = 0 := by
    rw [Measure.map_apply hg_lip.continuous.measurable hΓ_meas.compl]
    simp [Γ]
  have ⟨_, hν_lo, hν_up⟩ := map_volume_adr_bounds hd hL₁ hL₂ hg_lip hg_anti
  have hemb : MeasurableEmbedding g :=
    (hg_anti.isClosedEmbedding hg_lip.uniformContinuous).measurableEmbedding
  let fm := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[volume] fm := hf.aestronglyMeasurable.ae_eq_mk
  let F : EuclideanSpace ℝ (Fin N) → ℝ := Function.extend g fm 0
  have hF_comp : ∀ u : EuclideanSpace ℝ (Fin d), F (g u) = fm u := fun u ↦
    hg_anti.injective.extend_apply fm 0 u
  have hF_meas : Measurable F := by
    intro s hs
    by_cases h0 : (0 : ℝ) ∈ s
    · have hpre : F ⁻¹' s = g '' (fm ⁻¹' s) ∪ Γᶜ := by
        ext y
        by_cases hy : y ∈ Γ
        · obtain ⟨u, rfl⟩ := hy
          have h1 : g u ∉ Γᶜ := fun h ↦ h ⟨u, rfl⟩
          simp only [Set.mem_preimage, hF_comp, Set.mem_union, Set.mem_image]
          constructor
          · intro h; exact Or.inl ⟨u, h, rfl⟩
          · rintro (⟨v, hv, hgv⟩ | h2)
            · rw [← hg_anti.injective hgv]; exact hv
            · exact (h1 h2).elim
        · have hF0 : F y = 0 := Function.extend_apply' _ _ _ (by simpa [Γ] using hy)
          simp only [Set.mem_preimage, hF0, h0, Set.mem_union, Set.mem_compl_iff, hy,
            not_false_eq_true, or_true]
      rw [hpre]
      exact (hemb.measurableSet_image.mpr (hfm_meas hs)).union hΓ_meas.compl
    · have hpre : F ⁻¹' s = g '' (fm ⁻¹' s) := by
        ext y
        by_cases hy : y ∈ Γ
        · obtain ⟨u, rfl⟩ := hy
          simp only [Set.mem_preimage, hF_comp, Set.mem_image]
          constructor
          · intro h; exact ⟨u, h, rfl⟩
          · rintro ⟨v, hv, hgv⟩; rw [← hg_anti.injective hgv]; exact hv
        · have hF0 : F y = 0 := Function.extend_apply' _ _ _ (by simpa [Γ] using hy)
          have hnotimg : y ∉ g '' (fm ⁻¹' s) := by rintro ⟨u, _, rfl⟩; exact hy ⟨u, rfl⟩
          simp only [Set.mem_preimage, hF0, h0, hnotimg]
      rw [hpre]
      exact hemb.measurableSet_image.mpr (hfm_meas hs)
  have hF_sq : ∫⁻ y, ENNReal.ofReal (F y ^ 2) ∂ν = ∫⁻ v, ENNReal.ofReal (f v ^ 2) := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (F y ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hF_meas.pow_const 2)
    rw [lintegral_map hm hg_lip.continuous.measurable]
    refine lintegral_congr_ae (hfm_ae.symm.mono fun v hv ↦ ?_)
    dsimp only; rw [hF_comp v, hv]
  have hF_memLp : MemLp F 2 ν := by
    refine memLp_two_of_lintegral_ofReal_sq_lt_top hF_meas.aestronglyMeasurable ?_
    rw [hF_sq, lintegral_ofReal_sq_eq_ofReal_integral_sq hf]
    exact ENNReal.ofReal_lt_top
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ k) := fun k ↦
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hQ_pull : ∀ (k : ℤ) (u : EuclideanSpace ℝ (Fin d)),
      (∫ y, dyadicScaledKernel d ψ k (g u - y) * F y ∂ν) =
        ∫ v, dyadicScaledKernel d ψ k (g u - g v) * f v := fun k u ↦ by
    have hmeas_int : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin N) ↦ dyadicScaledKernel d ψ k (g u - y) * F y)
        (Measure.map g volume) :=
      ((((hψk_cont k).comp (continuous_const.sub continuous_id)).measurable.mul hF_meas)
        ).aestronglyMeasurable
    have hmap := integral_map (φ := g) (μ := volume) hg_lip.continuous.aemeasurable hmeas_int
    change ∫ y, dyadicScaledKernel d ψ k (g u - y) * F y ∂Measure.map g volume = _
    rw [hmap]
    refine integral_congr_ae (hfm_ae.symm.mono fun v hv ↦ ?_)
    dsimp only; rw [hF_comp v, hv]
  have hloc : IsLocallyFiniteMeasure ν := ⟨fun y ↦ ⟨Metric.closedBall y 1,
    Metric.closedBall_mem_nhds y zero_lt_one,
    (measure_closedBall_le_everywhere hν_supp hν_up y zero_lt_one).trans_lt
      ENNReal.ofReal_lt_top⟩⟩
  have : SigmaFinite ν := inferInstance
  have hT1_applied := hT1 hΓ_meas hν_supp hν_lo hν_up (hCarl hg_lip hg_anti) hF_memLp
  have hlhs_eq : (∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * f v) ^ 2)) =
      ∑' k : ℤ, ∫⁻ x,
        ENNReal.ofReal ((∫ y, dyadicScaledKernel d ψ k (x - y) * F y ∂ν) ^ 2) ∂ν := by
    refine tsum_congr fun k ↦ ?_
    have hm_Q : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal ((∫ y, dyadicScaledKernel d ψ k (x - y) * F y ∂ν) ^ 2)) := by
      have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          dyadicScaledKernel d ψ k (p.1 - p.2) * F p.2) :=
        (((hψk_cont k).comp (continuous_fst.sub continuous_snd)).measurable).mul
          (hF_meas.comp measurable_snd)
      exact ENNReal.measurable_ofReal.comp
        ((hprod.stronglyMeasurable.integral_prod_right'.measurable).pow_const 2)
    rw [lintegral_map hm_Q hg_lip.continuous.measurable]
    exact lintegral_congr fun u ↦ by rw [hQ_pull k u]
  rw [hlhs_eq, ← hF_sq]
  exact hT1_applied

end CarlesonAndL2

end MeasureTheory
