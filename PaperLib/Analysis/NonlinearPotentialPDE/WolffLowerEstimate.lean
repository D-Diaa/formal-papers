/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MacroWeakHarnack

/-!
# Pointwise Lower Wolff Potential Estimate for Renormalized `p`-Laplace Solutions

This module proves the pointwise lower Wolff potential estimate for clean nonnegative renormalized
`p`-Laplace solutions (`1 < p ≤ N`):
1. Oscillation-to-measure estimate (`TauCeti.PDE.exists_osc_measure_const`) via `negPow_caccioppoli`
   with `β = wolffBeta N p`, Hölder's inequality for `‖gradTrunc k‖^{p - 1}`, passage `ε → 0⁺` and
   `k → ∞`, and distributional testing against a radial cutoff.
2. Dyadic telescoping sum (`TauCeti.PDE.exists_wolffLower_const`) yielding the pointwise lower
   bound `K_lo⁻¹ * W_{1, p, N}^{μ|_Ω, dist(x, Ωᶜ)/3}(x) ≤ essLiminfOn Ω u x`.

## Main declarations

* `TauCeti.PDE.exists_osc_measure_const`: scale-invariant oscillation-to-measure bound on balls
  `B(x₀, 2 r) ⊆ Ω` with finite essential infimum.
* `TauCeti.PDE.exists_wolffLower_const`: pointwise lower Wolff potential estimate
  `K_lo⁻¹ * W_{1, p, N}^{μ|_Ω, dist(x, Ωᶜ)/3}(x) ≤ essLiminfOn Ω u x` for all `x ∈ Ω`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Oscillation-to-Measure Bound via `L^{p-1}` Gradient Caccioppoli -/

section OscillationToMeasure

variable {N : ℕ}

/-- **Fundamental oscillation-to-measure estimate**: for `N ≥ 1` and `1 < p ≤ N`, there exist
`K_rad : ℕ` and `C_osc > 0` depending only on `N` and `p` such that for every open `Ω`, Borel
measure `μ` with `μ Ω < ⊤`, clean nonnegative renormalized `p`-Laplace solution `u`, and ball
`B(x₀, 2 r) ⊆ Ω` (`r > 0`) with finite essential infimum,
`(μ(B(x₀, r)) * r^{p - N})^{1 / (p - 1)} ≤
C_osc * (ballEssInf u x₀ (r / 2^{K_rad}) - ballEssInf u x₀ (2 r))`. -/
theorem exists_osc_measure_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ K_rad : ℕ, ∃ C_osc : ℝ, 0 < C_osc ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}, μ Ω < ⊤ →
          ∀ {u : EuclideanSpace ℝ (Fin N) → EReal}
            {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
            CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
            ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ},
              0 < r → Metric.ball x₀ (2 * r) ⊆ Ω →
              ballEssInf u x₀ (2 * r) ≠ ⊤ →
              (μ (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
                ENNReal.ofReal C_osc *
                  (ballEssInf u x₀ (r / (2 : ℝ) ^ K_rad) -
                    ballEssInf u x₀ (2 * r)).toENNReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  set β : ℝ := wolffBeta N p
  have hβ : 0 < β := wolffBeta_pos hp1 hpN
  set q₁ : ℝ := p - 1 - β
  have hq₁ : 0 < q₁ := sub_one_sub_wolffBeta_pos hp1 hpN
  set q₂ : ℝ := (β + 1) * (p - 1)
  have hq₂ : 0 < q₂ := by dsimp only [q₂]; positivity
  set q_star : ℝ := wolffExp N p
  have hq_star : 0 < q_star := wolffExp_pos hp1 hpN
  have hq₁_le : q₁ ≤ q_star := (sub_one_sub_wolffBeta_lt_wolffExp hp1 hpN).le
  have hq₂_le : q₂ ≤ q_star := (mul_sub_one_lt_wolffExp hp1 hpN).le
  obtain ⟨c_η, hc_η, hcut⟩ := exists_smooth_radial_cutoff N
  obtain ⟨K_rad, C_MWH, hC_MWH, hMWH⟩ := exists_macro_weakHarnack (N := N) hp1 hpN
  set n : ℕ := Nat.ceil p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : p ≤ (n : ℝ) := Nat.le_ceil p; linarith
  set C_cac : ℝ := 2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p
  have hC_cac : 0 < C_cac := by dsimp only [C_cac]; positivity
  set volU : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hvolU : 0 < volU := ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  set C_grad : ℝ :=
    (C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) * (2 : ℝ) ^ (p - 1)
  have hC_grad : 0 < C_grad := by dsimp only [C_grad]; positivity
  set C_osc : ℝ := (4 * c_η * C_grad) ^ (1 / (p - 1)) * C_MWH
  have hC_osc : 0 < C_osc := by dsimp only [C_osc]; positivity
  refine ⟨K_rad, C_osc, hC_osc, ?_⟩
  intro Ω hΩ μ μ₀ μs hμΩ u gradU gradTrunc lamPos hsol x₀ r hr hB2Ω hinf_ne_top
  -- Express `ballEssInf u x₀ (2 * r)` as `(a : EReal)` with `0 ≤ a`.
  have h0_le_inf : (0 : EReal) ≤ ballEssInf u x₀ (2 * r) :=
    le_ballEssInf_iff.mpr (ae_mono (Measure.restrict_mono hB2Ω le_rfl) hsol.u_nonneg_vol)
  have hinf_ne_bot : ballEssInf u x₀ (2 * r) ≠ ⊥ := by
    intro hbot; rw [hbot] at h0_le_inf
    exact (EReal.bot_lt_coe (0 : ℝ)).not_ge h0_le_inf
  set a : ℝ := (ballEssInf u x₀ (2 * r)).toReal
  have hinf_eq : ballEssInf u x₀ (2 * r) = (a : EReal) :=
    (EReal.coe_toReal hinf_ne_top hinf_ne_bot).symm
  have ha : 0 ≤ a := by
    rw [hinf_eq] at h0_le_inf; exact EReal.coe_nonneg.mp h0_le_inf
  have ha_2r : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (2 * r))), (a : EReal) ≤ u x := by
    rw [← hinf_eq]; exact ballEssInf_ae_le u x₀ (2 * r)
  set I_osc : ℝ≥0∞ := (ballEssInf u x₀ (r / (2 : ℝ) ^ K_rad) - (a : EReal)).toENNReal
  rw [hinf_eq]
  change (μ (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
    ENNReal.ofReal C_osc * I_osc
  -- If `I_osc = ⊤`, the right-hand side is `⊤`.
  rcases eq_or_ne I_osc ⊤ with hI_top | hI_ne_top
  · rw [hI_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_osc).ne']; exact le_top
  -- Macroscopic weak Harnack gives `L^{q_*}` average bound on `ball x₀ ((3/2) r)`.
  have hMWH_b := hMWH hΩ hsol hr ha hB2Ω ha_2r
  set A_star : ℝ≥0∞ :=
    ⨍⁻ x in Metric.ball x₀ ((3 / 2) * r), (u x - (a : EReal)).toENNReal ^ q_star ∂volume
  have hA_le : A_star ^ (1 / q_star) ≤ ENNReal.ofReal C_MWH * I_osc := hMWH_b
  have hA_ne_top : A_star ≠ ⊤ := by
    have h1 : A_star ^ (1 / q_star) < ⊤ :=
      hA_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_ne_top.lt_top)
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq_star)] at h1
    exact lt_irrefl ⊤ h1
  -- Cutoffs for Caccioppoli (`(5/4) r ⊂ (3/2) r`) and distributional PDE (`r ⊂ (5/4) r`).
  have hB32_sub : Metric.ball x₀ ((3 / 2) * r) ⊆ Metric.ball x₀ (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hB54_sub : Metric.ball x₀ ((5 / 4) * r) ⊆ Metric.ball x₀ ((3 / 2) * r) :=
    Metric.ball_subset_ball (by linarith)
  have hBr_sub : Metric.ball x₀ r ⊆ Metric.ball x₀ ((5 / 4) * r) :=
    Metric.ball_subset_ball (by linarith)
  have hB32_Ω : Metric.ball x₀ ((3 / 2) * r) ⊆ Ω := hB32_sub.trans hB2Ω
  have hB54_Ω : Metric.ball x₀ ((5 / 4) * r) ⊆ Ω := hB54_sub.trans hB32_Ω
  have ha_32 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((3 / 2) * r))), (a : EReal) ≤ u x :=
    ae_mono (Measure.restrict_mono hB32_sub le_rfl) ha_2r
  obtain ⟨η₁, hη₁_sm, hη₁_c, hη₁_01, hη₁_one, hη₁_B, hη₁_grad⟩ :=
    hcut x₀ (show 0 ≤ (5 / 4) * r by positivity) (show (5 / 4) * r < (3 / 2) * r by linarith)
  have hη₁_cd : ContDiff ℝ 1 η₁ := hη₁_sm.of_le (by simp)
  have hdiff₁ : (3 / 2) * r - (5 / 4) * r = r / 4 := by ring
  have hη₁_g : ∀ x, ‖gradient η₁ x‖ ≤ 4 * c_η / r := fun x ↦ by
    have h1 := hη₁_grad x; rw [hdiff₁] at h1
    rwa [show c_η / (r / 4) = 4 * c_η / r by ring] at h1
  -- Step A: For any `k > a` and `ε > 0`, bound `∫⁻_{B((5/4) r)} ‖gradTrunc k‖ₑ^{p - 1}`.
  have hgradTrunc_eps : ∀ {k ε : ℝ}, a < k → 0 < ε →
      ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gradTrunc k x‖ₑ ^ (p - 1) ∂volume ≤
        ENNReal.ofReal ((C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
            r ^ ((N : ℝ) - (p - 1))) *
          (ENNReal.ofReal ((2 : ℝ) ^ q_star) *
            (A_star + ENNReal.ofReal ε ^ q_star)) ^ ((p - 1) / q_star) := fun {k ε} hak hε ↦ by
    have hk0 : 0 < k := ha.trans_lt hak
    set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
    set gw := gradTrunc k
    set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x - a + ε
    have hv_m : Measurable v :=
      (((continuous_symmTruncEReal hk0.le).measurable.comp hsol.u_meas).sub measurable_const).add
        measurable_const
    have hv_ae_32 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((3 / 2) * r))),
        a ≤ w x ∧ w x ≤ k ∧ ε ≤ v x ∧ v x ≤ k - a + ε :=
      ae_bounds_trunc_sub_add ha hak ha_32
    have hv_ae_54 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((5 / 4) * r))),
        a ≤ w x ∧ w x ≤ k ∧ ε ≤ v x ∧ v x ≤ k - a + ε :=
      ae_mono (Measure.restrict_mono hB54_sub le_rfl) hv_ae_32
    have hcac := negPow_caccioppoli hp1 hΩ hsol ha hak hε hβ hB32_Ω ha_32
      hη₁_cd hη₁_c hη₁_01 hη₁_B
    have hgw_int : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) (Metric.ball x₀ ((3 / 2) * r)) volume := by
      have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg k hk0)).2.2.1
      have hi : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) Ω volume := by
        change Integrable _ (volume.restrict Ω)
        simpa [ENNReal.toReal_ofReal hp0.le] using
          hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      exact hi.mono_set hB32_Ω
    have hLHS_int : IntegrableOn (fun x ↦ η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)
        (Metric.ball x₀ ((3 / 2) * r)) volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦ η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)
          (volume.restrict (Metric.ball x₀ ((3 / 2) * r))) :=
        (((hη₁_cd.continuous.pow n).measurable.mul (hv_m.pow_const _)).aestronglyMeasurable
          |>.restrict).mul hgw_int.aestronglyMeasurable
      refine (hgw_int.const_mul (ε ^ (-β - 1))).mono' hmeas ?_
      filter_upwards [hv_ae_32] with x hxb
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη₁_01 x).1 n)
        (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) p))]
      calc η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p
          ≤ 1 * ε ^ (-β - 1) * ‖gw x‖ ^ p :=
            mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ (hη₁_01 x).1 (hη₁_01 x).2)
              (Real.rpow_le_rpow_of_nonpos hε hxb.2.2.1 (by linarith))
              (Real.rpow_nonneg hv_pos.le _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
        _ = ε ^ (-β - 1) * ‖gw x‖ ^ p := by ring
    have hVq₁_int : IntegrableOn (fun x ↦ v x ^ q₁) (Metric.ball x₀ ((3 / 2) * r)) volume := by
      refine (integrableOn_const (C := (k - a + ε) ^ q₁) measure_ball_lt_top.ne).mono'
        (hv_m.pow_const q₁).aestronglyMeasurable.restrict ?_
      filter_upwards [hv_ae_32] with x hxb
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)]
      exact Real.rpow_le_rpow (hε.le.trans hxb.2.2.1) hxb.2.2.2 hq₁.le
    have hgη₁_cont : Continuous (gradient η₁) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη₁_cd.continuous_fderiv one_ne_zero)
    have hRHS_int : IntegrableOn (fun x ↦ v x ^ q₁ * ‖gradient η₁ x‖ ^ p)
        (Metric.ball x₀ ((3 / 2) * r)) volume := by
      refine (hVq₁_int.mul_const ((4 * c_η / r) ^ p)).mono'
        (((hv_m.pow_const q₁).mul (hgη₁_cont.norm.measurable.pow_const p)).aestronglyMeasurable
          |>.restrict) ?_
      filter_upwards [hv_ae_32] with x hxb
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
        (Real.rpow_nonneg (norm_nonneg _) p))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη₁_g x) hp0.le)
        (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
    -- Convert Caccioppoli into `ℝ≥0∞` bound on `∫⁻_{B((5/4) r)} v^{-β-1} ‖gw‖^p`.
    have hI1_le : ∫⁻ x in Metric.ball x₀ ((5 / 4) * r),
        ENNReal.ofReal (v x ^ (-β - 1) * ‖gw x‖ ^ p) ∂volume ≤
        ENNReal.ofReal (C_cac * (4 * c_η / r) ^ p) *
          ∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q₁ ∂volume := by
      have hpt54 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((5 / 4) * r))),
          ENNReal.ofReal (v x ^ (-β - 1) * ‖gw x‖ ^ p) =
            ENNReal.ofReal (η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [hη₁_one x (Metric.ball_subset_closedBall hx), one_pow, one_mul]
      have hRHS_real : ∫ x in Metric.ball x₀ ((3 / 2) * r), v x ^ q₁ * ‖gradient η₁ x‖ ^ p ∂volume ≤
          (4 * c_η / r) ^ p * ∫ x in Metric.ball x₀ ((3 / 2) * r), v x ^ q₁ ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono_ae hRHS_int (hVq₁_int.const_mul _) ?_
        filter_upwards [hv_ae_32] with x hxb
        rw [mul_comm ((4 * c_η / r) ^ p)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη₁_g x) hp0.le)
          (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
      have hLHS_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((3 / 2) * r))),
          0 ≤ η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p :=
        hv_ae_32.mono fun x hxb ↦ mul_nonneg (mul_nonneg (pow_nonneg (hη₁_01 x).1 n)
          (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)) (Real.rpow_nonneg (norm_nonneg _) p)
      have hVq₁_eq : ENNReal.ofReal (∫ x in Metric.ball x₀ ((3 / 2) * r), v x ^ q₁ ∂volume) =
          ∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q₁ ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hVq₁_int
          (hv_ae_32.mono fun x hxb ↦ Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)]
        refine lintegral_congr_ae (hv_ae_32.mono fun x hxb ↦ ?_)
        exact (ENNReal.ofReal_rpow_of_pos (hε.trans_le hxb.2.2.1)).symm
      calc ∫⁻ x in Metric.ball x₀ ((5 / 4) * r),
              ENNReal.ofReal (v x ^ (-β - 1) * ‖gw x‖ ^ p) ∂volume
          = ∫⁻ x in Metric.ball x₀ ((5 / 4) * r),
              ENNReal.ofReal (η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p) ∂volume :=
            lintegral_congr_ae hpt54
        _ ≤ ∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
              ENNReal.ofReal (η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p) ∂volume :=
            lintegral_mono_set hB54_sub
        _ = ENNReal.ofReal (∫ x in Metric.ball x₀ ((3 / 2) * r),
              η₁ x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_nn).symm
        _ ≤ ENNReal.ofReal (C_cac * ((4 * c_η / r) ^ p *
              ∫ x in Metric.ball x₀ ((3 / 2) * r), v x ^ q₁ ∂volume)) :=
            ENNReal.ofReal_le_ofReal (hcac.trans (mul_le_mul_of_nonneg_left hRHS_real hC_cac.le))
        _ = ENNReal.ofReal (C_cac * (4 * c_η / r) ^ p) *
              ∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q₁ ∂volume := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), hVq₁_eq]
    -- Apply Hölder with conjugate exponents `p / (p - 1)` and `p` to `‖gw‖ₑ^{p - 1}`.
    have hconj : Real.HolderConjugate (p / (p - 1)) p := by
      refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hp1_pos).mpr (by linarith), ?_⟩
      field_simp [hp0.ne', hp1_pos.ne']
      ring
    set f₁ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (v x ^ (-β - 1) * ‖gw x‖ ^ p) ^ ((p - 1) / p)
    set f₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (v x) ^ ((β + 1) * (p - 1) / p)
    have hf₁_m : AEMeasurable f₁ (volume.restrict (Metric.ball x₀ ((5 / 4) * r))) :=
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hv_m.pow_const (-β - 1)).aemeasurable.restrict.mul
          (hgw_int.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hB54_sub le_rfl)).aemeasurable)).pow_const _
    have hf₂_m : AEMeasurable f₂ (volume.restrict (Metric.ball x₀ ((5 / 4) * r))) :=
      (ENNReal.continuous_ofReal.measurable.comp hv_m).aemeasurable.restrict.pow_const _
    have hsplit : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((5 / 4) * r))),
        ‖gw x‖ₑ ^ (p - 1) = f₁ x * f₂ x := by
      filter_upwards [hv_ae_54] with x hxb
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      dsimp only [f₁, f₂]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp1_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
          (Real.rpow_nonneg (norm_nonneg _) p)) (by positivity),
        ENNReal.ofReal_rpow_of_pos hv_pos, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hv_pos.le _) (Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ _ hp0.ne', mul_right_comm, ← Real.rpow_add hv_pos]
      have hexp0 : (-β - 1) * ((p - 1) / p) + (β + 1) * (p - 1) / p = 0 := by ring
      rw [hexp0, Real.rpow_zero, one_mul]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (Metric.ball x₀ ((5 / 4) * r))) hconj hf₁_m hf₂_m
    have hf₁_pow : (fun x ↦ f₁ x ^ (p / (p - 1))) =
        fun x ↦ ENNReal.ofReal (v x ^ (-β - 1) * ‖gw x‖ ^ p) := by
      ext x; dsimp only [f₁]
      rw [← ENNReal.rpow_mul, div_mul_div_comm, mul_comm (p - 1) p,
        div_self (mul_pos hp0 hp1_pos).ne', ENNReal.rpow_one]
    have hf₂_pow : (fun x ↦ f₂ x ^ p) = fun x ↦ ENNReal.ofReal (v x) ^ q₂ := by
      ext x; dsimp only [f₂, q₂]
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne']
    simp only [Pi.mul_apply] at hhold
    rw [← lintegral_congr_ae hsplit, hf₁_pow, hf₂_pow, one_div_div] at hhold
    -- Bound the two factors by `L^{q_*}` averages on `ball x₀ ((3/2) r)`.
    have hB32_pos : volume (Metric.ball x₀ ((3 / 2) * r)) ≠ 0 :=
      (measure_ball_pos volume x₀ (by positivity)).ne'
    have hB32_top : volume (Metric.ball x₀ ((3 / 2) * r)) ≠ ⊤ := measure_ball_lt_top.ne
    have hfv_m : AEMeasurable (fun x ↦ ENNReal.ofReal (v x))
        (volume.restrict (Metric.ball x₀ ((3 / 2) * r))) :=
      (ENNReal.continuous_ofReal.measurable.comp hv_m).aemeasurable.restrict
    set Av : ℝ≥0∞ := ⨍⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q_star ∂volume
    have hJ1 : (∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q₁ ∂volume) ≤
        volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₁ / q_star) := by
      have h1 := setLAverage_rpow_le_of_le hB32_pos hB32_top hfv_m hq₁ hq₁_le
      have h2 := ENNReal.rpow_le_rpow h1 hq₁.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, one_div_mul_eq_div, setLAverage_eq,
        ENNReal.div_le_iff hB32_pos hB32_top] at h2
      exact h2.trans_eq (mul_comm _ _)
    have hJ2 : (∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q₂ ∂volume) ≤
        volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₂ / q_star) := by
      have h1 := setLAverage_rpow_le_of_le hB32_pos hB32_top hfv_m hq₂ hq₂_le
      have h2 := ENNReal.rpow_le_rpow h1 hq₂.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₂.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, one_div_mul_eq_div, setLAverage_eq,
        ENNReal.div_le_iff hB32_pos hB32_top] at h2
      exact h2.trans_eq (mul_comm _ _)
    have hAv_le : Av ≤ ENNReal.ofReal ((2 : ℝ) ^ q_star) *
        (A_star + ENNReal.ofReal ε ^ q_star) := by
      have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((3 / 2) * r))),
          ENNReal.ofReal (v x) ^ q_star ≤
            ENNReal.ofReal ((2 : ℝ) ^ q_star) *
              ((u x - (a : EReal)).toENNReal ^ q_star + ENNReal.ofReal ε ^ q_star) := by
        filter_upwards [ha_32, hv_ae_32] with x hxa hxb
        have hle_sum : ENNReal.ofReal (v x) ≤
            (u x - (a : EReal)).toENNReal + ENNReal.ofReal ε := by
          cases hux : u x with
          | bot => rw [hux] at hxa; exact absurd hxa (not_le.mpr (EReal.bot_lt_coe a))
          | top => rw [EReal.top_sub_coe, EReal.toENNReal_top, top_add]; exact le_top
          | coe s =>
            rw [hux] at hxa
            have hs : a ≤ s := EReal.coe_le_coe_iff.mp hxa
            dsimp only [v]
            rw [ENNReal.ofReal_add (by linarith [hxb.1]) hε.le, ← EReal.coe_sub,
              EReal.real_coe_toENNReal]
            refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
            dsimp only [w]
            rw [hux, symmTruncEReal_coe, symmTrunc_def,
              max_eq_right (le_min (by linarith) (by linarith))]
            linarith [min_le_right k s]
        exact (ENNReal.rpow_le_rpow hle_sum hq_star.le).trans
          (ennreal_add_rpow_le_two_rpow_mul hq_star _ _)
      have hlin : ∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q_star ∂volume ≤
          ENNReal.ofReal ((2 : ℝ) ^ q_star) *
            ((∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
                (u x - (a : EReal)).toENNReal ^ q_star ∂volume) +
              ENNReal.ofReal ε ^ q_star * volume (Metric.ball x₀ ((3 / 2) * r))) := by
        calc ∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q_star ∂volume
            ≤ ∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
                ENNReal.ofReal ((2 : ℝ) ^ q_star) *
                  ((u x - (a : EReal)).toENNReal ^ q_star + ENNReal.ofReal ε ^ q_star) ∂volume :=
              lintegral_mono_ae hpt
          _ = ENNReal.ofReal ((2 : ℝ) ^ q_star) *
                ∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
                  ((u x - (a : EReal)).toENNReal ^ q_star + ENNReal.ofReal ε ^ q_star) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal ((2 : ℝ) ^ q_star) *
                ((∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
                    (u x - (a : EReal)).toENNReal ^ q_star ∂volume) +
                  ENNReal.ofReal ε ^ q_star * volume (Metric.ball x₀ ((3 / 2) * r))) := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      dsimp only [Av, A_star]
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_le_iff hB32_pos hB32_top]
      calc ∫⁻ x in Metric.ball x₀ ((3 / 2) * r), ENNReal.ofReal (v x) ^ q_star ∂volume
          ≤ ENNReal.ofReal ((2 : ℝ) ^ q_star) *
              ((∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
                  (u x - (a : EReal)).toENNReal ^ q_star ∂volume) +
                ENNReal.ofReal ε ^ q_star * volume (Metric.ball x₀ ((3 / 2) * r))) := hlin
        _ = ENNReal.ofReal ((2 : ℝ) ^ q_star) *
              ((∫⁻ x in Metric.ball x₀ ((3 / 2) * r),
                  (u x - (a : EReal)).toENNReal ^ q_star ∂volume) /
                volume (Metric.ball x₀ ((3 / 2) * r)) + ENNReal.ofReal ε ^ q_star) *
              volume (Metric.ball x₀ ((3 / 2) * r)) := by
            rw [mul_assoc, add_mul, ENNReal.div_mul_cancel hB32_pos hB32_top]
    -- Combine `hhold`, `hI1_le`, `hJ1`, `hJ2`, and `hAv_le`.
    have hexp_sum : q₁ / q_star * ((p - 1) / p) + q₂ / q_star * (1 / p) = (p - 1) / q_star := by
      dsimp only [q₁, q₂]
      field_simp [hp0.ne', hq_star.ne']
      ring
    have hvol_eq : volume (Metric.ball x₀ ((3 / 2) * r)) =
        ENNReal.ofReal (((3 / 2 : ℝ) ^ N * volU) * r ^ (N : ℝ)) := by
      rw [volume_ball_eq_ofReal_pow x₀ (by positivity),
        ← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      change ENNReal.ofReal (((3 / 2) * r) ^ N) * ENNReal.ofReal volU = _
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← Real.rpow_natCast r N]
      congr 1; ring
    have hfac1 : (ENNReal.ofReal (C_cac * (4 * c_η / r) ^ p)) ^ ((p - 1) / p) *
        volume (Metric.ball x₀ ((3 / 2) * r)) =
        ENNReal.ofReal ((C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
          r ^ ((N : ℝ) - (p - 1))) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), hvol_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow (by positivity) hr.le, mul_div_assoc',
        Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le,
        mul_div_cancel₀ _ hp0.ne', div_eq_mul_inv, ← Real.rpow_neg hr.le]
      calc (C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * r ^ (-(p - 1)) *
              ((3 / 2 : ℝ) ^ N * volU * r ^ (N : ℝ))
          = (C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
              (r ^ (N : ℝ) * r ^ (-(p - 1))) := by ring
        _ = (C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
              r ^ ((N : ℝ) - (p - 1)) := by
            rw [← Real.rpow_add hr, ← sub_eq_add_neg]
    have hAv_pow : (volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₁ / q_star)) ^ ((p - 1) / p) *
        (volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₂ / q_star)) ^ (1 / p) =
        volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ ((p - 1) / q_star) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      calc volume (Metric.ball x₀ ((3 / 2) * r)) ^ ((p - 1) / p) *
              Av ^ (q₁ / q_star * ((p - 1) / p)) *
              (volume (Metric.ball x₀ ((3 / 2) * r)) ^ (1 / p) * Av ^ (q₂ / q_star * (1 / p)))
          = (volume (Metric.ball x₀ ((3 / 2) * r)) ^ ((p - 1) / p) *
              volume (Metric.ball x₀ ((3 / 2) * r)) ^ (1 / p)) *
              (Av ^ (q₁ / q_star * ((p - 1) / p)) * Av ^ (q₂ / q_star * (1 / p))) := by ring
        _ = volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ ((p - 1) / q_star) := by
            have he1 : 0 ≤ q₁ / q_star * ((p - 1) / p) := by positivity
            have he2 : 0 ≤ q₂ / q_star * (1 / p) := by positivity
            rw [← ENNReal.rpow_add _ _ hB32_pos hB32_top,
              show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, ENNReal.rpow_one,
              ← ENNReal.rpow_add_of_nonneg _ _ he1 he2, hexp_sum]
    calc ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gw x‖ₑ ^ (p - 1) ∂volume
        ≤ (∫⁻ x in Metric.ball x₀ ((5 / 4) * r),
              ENNReal.ofReal (v x ^ (-β - 1) * ‖gw x‖ ^ p) ∂volume) ^ ((p - 1) / p) *
            (∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ENNReal.ofReal (v x) ^ q₂ ∂volume) ^ (1 / p) :=
          hhold
      _ ≤ (ENNReal.ofReal (C_cac * (4 * c_η / r) ^ p) *
              (volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₁ / q_star))) ^ ((p - 1) / p) *
            (volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₂ / q_star)) ^ (1 / p) :=
          mul_le_mul'
            (ENNReal.rpow_le_rpow (hI1_le.trans (mul_le_mul' le_rfl hJ1)) (by positivity))
            (ENNReal.rpow_le_rpow ((lintegral_mono_set hB54_sub).trans hJ2) (by positivity))
      _ = ENNReal.ofReal (C_cac * (4 * c_η / r) ^ p) ^ ((p - 1) / p) *
            ((volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₁ / q_star)) ^ ((p - 1) / p) *
              (volume (Metric.ball x₀ ((3 / 2) * r)) * Av ^ (q₂ / q_star)) ^ (1 / p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
      _ = (ENNReal.ofReal (C_cac * (4 * c_η / r) ^ p) ^ ((p - 1) / p) *
              volume (Metric.ball x₀ ((3 / 2) * r))) * Av ^ ((p - 1) / q_star) := by
          rw [hAv_pow, ← mul_assoc]
      _ = ENNReal.ofReal ((C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
              r ^ ((N : ℝ) - (p - 1))) * Av ^ ((p - 1) / q_star) := by rw [hfac1]
      _ ≤ ENNReal.ofReal ((C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
              r ^ ((N : ℝ) - (p - 1))) *
            (ENNReal.ofReal ((2 : ℝ) ^ q_star) *
              (A_star + ENNReal.ofReal ε ^ q_star)) ^ ((p - 1) / q_star) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hAv_le (by positivity))
  -- Step B: Let `ε = (j + 1)⁻¹ → 0⁺` to get a uniform bound for every `k > a`.
  have hgradTrunc_unif : ∀ {k : ℝ}, a < k →
      ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gradTrunc k x‖ₑ ^ (p - 1) ∂volume ≤
        ENNReal.ofReal (C_grad * r ^ ((N : ℝ) - (p - 1))) *
          (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1) := fun {k} hak ↦ by
    set Cpre : ℝ := (C_cac * (4 * c_η) ^ p) ^ ((p - 1) / p) * ((3 / 2 : ℝ) ^ N * volU) *
      r ^ ((N : ℝ) - (p - 1))
    have htend : Tendsto (fun j : ℕ ↦
        ENNReal.ofReal Cpre *
          (ENNReal.ofReal ((2 : ℝ) ^ q_star) *
            (A_star + ENNReal.ofReal (((j : ℝ) + 1)⁻¹) ^ q_star)) ^ ((p - 1) / q_star))
        atTop (𝓝 (ENNReal.ofReal Cpre *
          (ENNReal.ofReal ((2 : ℝ) ^ q_star) * (A_star + 0)) ^ ((p - 1) / q_star))) := by
      have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hof : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (((j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_ofReal.tendsto 0).comp hinv
        simpa [Function.comp_def, ENNReal.ofReal_zero] using h
      have hpow0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (((j : ℝ) + 1)⁻¹) ^ q_star) atTop (𝓝 0) := by
        have h := ((ENNReal.continuous_rpow_const (y := q_star)).tendsto 0).comp hof
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hq_star] using h
      have hadd := tendsto_const_nhds (x := A_star).add hpow0
      have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 : ℝ) ^ q_star)) hadd
        (Or.inr ENNReal.ofReal_ne_top)
      have hrp := ((ENNReal.continuous_rpow_const (y := (p - 1) / q_star)).tendsto _).comp hmul
      exact ENNReal.Tendsto.const_mul hrp (Or.inr ENNReal.ofReal_ne_top)
    have hlim := ge_of_tendsto htend (Eventually.of_forall fun j ↦
      hgradTrunc_eps hak (show (0 : ℝ) < ((j : ℝ) + 1)⁻¹ by positivity))
    rw [add_zero, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul zero_le_two,
      mul_div_cancel₀ _ hq_star.ne', ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hlim
    have hCeq : Cpre * (2 : ℝ) ^ (p - 1) = C_grad * r ^ ((N : ℝ) - (p - 1)) := by
      dsimp only [Cpre, C_grad]; ring
    rw [hCeq] at hlim
    have hA_pow : A_star ^ ((p - 1) / q_star) ≤ (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1) := by
      rw [show (p - 1) / q_star = (1 / q_star) * (p - 1) by ring, ENNReal.rpow_mul]
      exact ENNReal.rpow_le_rpow hA_le hp1_pos.le
    exact hlim.trans (mul_le_mul' le_rfl hA_pow)
  -- Step C: Send `k_j = a + j + 1 → ∞` via monotone convergence to bound `∫⁻ ‖gradU‖ₑ^{p - 1}`.
  have hgradU_le : ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gradU x‖ₑ ^ (p - 1) ∂volume ≤
      ENNReal.ofReal (C_grad * r ^ ((N : ℝ) - (p - 1))) *
        (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1) := by
    let gseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun j x ↦
      ‖gradTrunc (a + (j : ℝ) + 1) x‖ₑ ^ (p - 1)
    have hg_meas : ∀ j, AEMeasurable (gseq j) (volume.restrict (Metric.ball x₀ ((5 / 4) * r))) :=
      fun j ↦
        ((hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg (a + (j : ℝ) + 1) (by positivity))).2.2.1
          |>.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB54_Ω le_rfl)).eNorm
          |>.pow_const _
    have hgt_all : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((5 / 4) * r))),
        ∀ j : ℕ, gradTrunc (a + (j : ℝ) + 1) x =
          if u x ≤ ((a + (j : ℝ) + 1 : ℝ) : EReal) then gradU x else 0 :=
      ae_all_iff.mpr fun j ↦ ae_mono (Measure.restrict_mono hB54_Ω le_rfl)
        (hsol.gradTrunc_ae (a + (j : ℝ) + 1) (by positivity))
    have hg_mono : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((5 / 4) * r))),
        Monotone (fun j ↦ gseq j x) := by
      filter_upwards [hgt_all] with x hxg
      refine monotone_nat_of_le_succ fun j ↦ ?_
      dsimp only [gseq]; rw [hxg j, hxg (j + 1)]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        have hle : ((a + (j : ℝ) + 1 : ℝ) : EReal) ≤ ((a + ((j + 1 : ℕ) : ℝ) + 1 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by push_cast; linarith)
        exact h1.trans hle
      · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hp1_pos]; exact zero_le
      · exact le_rfl
    have hg_sup : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ((5 / 4) * r))),
        (⨆ j : ℕ, gseq j x) = ‖gradU x‖ₑ ^ (p - 1) := by
      filter_upwards [hgt_all, ae_mono (Measure.restrict_mono hB54_Ω le_rfl) hsol.u_fin_vol]
        with x hxg hfin
      refine le_antisymm ?_ ?_
      · refine iSup_le fun j ↦ ?_
        dsimp only [gseq]; rw [hxg j]
        split_ifs
        · exact le_rfl
        · simp [ENNReal.zero_rpow_of_pos hp1_pos]
      · cases hux : u x with
        | bot => exact absurd hux hfin.1
        | top => exact absurd hux hfin.2
        | coe s =>
          obtain ⟨j, hj⟩ := exists_nat_gt s
          refine le_iSup_of_le j ?_
          dsimp only [gseq]; rw [hxg j, hux]
          split_ifs with hle
          · exact le_rfl
          · exfalso; apply hle
            exact_mod_cast (by linarith : s ≤ a + (j : ℝ) + 1)
    rw [← lintegral_congr_ae hg_sup, lintegral_iSup' hg_meas hg_mono]
    exact iSup_le fun j ↦ hgradTrunc_unif (by linarith)
  -- Step D: Test `hsol.dist_eq` with a radial cutoff `η₀` (`closedBall x₀ r ⊂ ball x₀ ((5/4) r)`).
  obtain ⟨η₀, hη₀_sm, hη₀_c, hη₀_01, hη₀_one, hη₀_B, hη₀_grad⟩ :=
    hcut x₀ hr.le (show r < (5 / 4) * r by linarith)
  have hη₀_cd : ContDiff ℝ 1 η₀ := hη₀_sm.of_le (by simp)
  have hdiff₀ : (5 / 4) * r - r = r / 4 := by ring
  have hη₀_g : ∀ x, ‖gradient η₀ x‖ ≤ 4 * c_η / r := fun x ↦ by
    have h1 := hη₀_grad x; rw [hdiff₀] at h1
    rwa [show c_η / (r / 4) = 4 * c_η / r by ring] at h1
  have hdist := hsol.dist_eq η₀ hη₀_cd hη₀_c (hη₀_B.trans hB54_Ω)
  have hμ_fin : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμΩ⟩
  have hη₀_int_μ : IntegrableOn η₀ Ω μ :=
    Integrable.of_bound hη₀_cd.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hη₀_01 x).1]; exact (hη₀_01 x).2)
  have hBr_Ω : Metric.ball x₀ r ⊆ Ω := hBr_sub.trans hB54_Ω
  have hμ_ball_le_int : μ.real (Metric.ball x₀ r) ≤ ∫ x in Ω, η₀ x ∂μ := by
    calc μ.real (Metric.ball x₀ r) = ∫ _ in Metric.ball x₀ r, (1 : ℝ) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ x in Metric.ball x₀ r, η₀ x ∂μ :=
          integral_mono_ae (integrableOn_const ((measure_mono hBr_Ω).trans_lt hμΩ).ne)
            (hη₀_int_μ.mono_set hBr_Ω)
            (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
              (hη₀_one x (Metric.ball_subset_closedBall hx)).ge)
      _ ≤ ∫ x in Ω, η₀ x ∂μ :=
          setIntegral_mono_set hη₀_int_μ (Eventually.of_forall fun x ↦ (hη₀_01 x).1)
            (Eventually.of_forall hBr_Ω)
  have hLHS_eq : ∫ x in Ω, ⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ ∂volume =
      ∫ x in Metric.ball x₀ ((5 / 4) * r), ⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ ∂volume := by
    rw [← inter_eq_right.mpr hB54_Ω, ← setIntegral_indicator measurableSet_ball]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    by_cases hx : x ∈ Metric.ball x₀ ((5 / 4) * r)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hg0 : gradient η₀ x = 0 := by
        rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦
          hx (hη₀_B (tsupport_fderiv_subset ℝ h)), map_zero]
      simp [hg0]
  have hpL_norm_int : IntegrableOn (fun x ↦ ‖gradU x‖ ^ (p - 1))
      (Metric.ball x₀ ((5 / 4) * r)) volume := by
    have h1 := (hsol.pLaplace_int.mono_set hB54_Ω).norm
    exact h1.congr (Eventually.of_forall fun x ↦ norm_pLaplaceVec hp1 (gradU x))
  have hinner_int : IntegrableOn (fun x ↦ ⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ)
      (Metric.ball x₀ ((5 / 4) * r)) volume := by
    have hg_cont : Continuous (gradient η₀) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη₀_cd.continuous_fderiv one_ne_zero)
    refine (hpL_norm_int.const_mul (4 * c_η / r)).mono'
      (((hsol.pLaplace_int.mono_set hB54_Ω).aestronglyMeasurable).inner
        hg_cont.aestronglyMeasurable.restrict) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ|
        ≤ ‖pLaplaceVec p (gradU x)‖ * ‖gradient η₀ x‖ := abs_real_inner_le_norm _ _
      _ = ‖gradU x‖ ^ (p - 1) * ‖gradient η₀ x‖ := by rw [norm_pLaplaceVec hp1]
      _ ≤ ‖gradU x‖ ^ (p - 1) * (4 * c_η / r) :=
          mul_le_mul_of_nonneg_left (hη₀_g x) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (4 * c_η / r) * ‖gradU x‖ ^ (p - 1) := mul_comm _ _
  have hμ_real_le : μ.real (Metric.ball x₀ r) ≤
      (4 * c_η / r) * ∫ x in Metric.ball x₀ ((5 / 4) * r), ‖gradU x‖ ^ (p - 1) ∂volume := by
    rw [← integral_const_mul]
    calc μ.real (Metric.ball x₀ r) ≤ ∫ x in Ω, η₀ x ∂μ := hμ_ball_le_int
      _ = ∫ x in Metric.ball x₀ ((5 / 4) * r),
            ⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ ∂volume := by rw [← hLHS_eq, hdist]
      _ ≤ ∫ x in Metric.ball x₀ ((5 / 4) * r), (4 * c_η / r) * ‖gradU x‖ ^ (p - 1) ∂volume :=
          integral_mono hinner_int (hpL_norm_int.const_mul _) fun x ↦ by
            calc ⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ
                ≤ |⟪pLaplaceVec p (gradU x), gradient η₀ x⟫_ℝ| := le_abs_self _
              _ ≤ ‖pLaplaceVec p (gradU x)‖ * ‖gradient η₀ x‖ := abs_real_inner_le_norm _ _
              _ = ‖gradU x‖ ^ (p - 1) * ‖gradient η₀ x‖ := by rw [norm_pLaplaceVec hp1]
              _ ≤ ‖gradU x‖ ^ (p - 1) * (4 * c_η / r) :=
                  mul_le_mul_of_nonneg_left (hη₀_g x) (Real.rpow_nonneg (norm_nonneg _) _)
              _ = (4 * c_η / r) * ‖gradU x‖ ^ (p - 1) := mul_comm _ _
  have hμ_enn_le : μ (Metric.ball x₀ r) ≤
      ENNReal.ofReal (4 * c_η / r) *
        ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gradU x‖ₑ ^ (p - 1) ∂volume := by
    have hμr_ne : μ (Metric.ball x₀ r) ≠ ⊤ := ((measure_mono hBr_Ω).trans_lt hμΩ).ne
    have hlin_eq : ENNReal.ofReal (∫ x in Metric.ball x₀ ((5 / 4) * r),
          ‖gradU x‖ ^ (p - 1) ∂volume) =
        ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gradU x‖ₑ ^ (p - 1) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hpL_norm_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp1_pos.le]
    calc μ (Metric.ball x₀ r) = ENNReal.ofReal (μ.real (Metric.ball x₀ r)) :=
          (ofReal_measureReal hμr_ne).symm
      _ ≤ ENNReal.ofReal ((4 * c_η / r) *
            ∫ x in Metric.ball x₀ ((5 / 4) * r), ‖gradU x‖ ^ (p - 1) ∂volume) :=
          ENNReal.ofReal_le_ofReal hμ_real_le
      _ = ENNReal.ofReal (4 * c_η / r) *
            ∫⁻ x in Metric.ball x₀ ((5 / 4) * r), ‖gradU x‖ₑ ^ (p - 1) ∂volume := by
          rw [ENNReal.ofReal_mul (by positivity), hlin_eq]
  -- Multiply by `r^{p - N}` (all powers of `r` cancel!) and raise to `1 / (p - 1)`.
  have hr_cancel : (4 * c_η / r) * (C_grad * r ^ ((N : ℝ) - (p - 1))) * r ^ (p - (N : ℝ)) =
      4 * c_η * C_grad := by
    have h1 : r ^ ((N : ℝ) - (p - 1)) * r ^ (p - (N : ℝ)) = r := by
      rw [← Real.rpow_add hr, show (N : ℝ) - (p - 1) + (p - (N : ℝ)) = 1 by ring, Real.rpow_one]
    calc (4 * c_η / r) * (C_grad * r ^ ((N : ℝ) - (p - 1))) * r ^ (p - (N : ℝ))
        = (4 * c_η * C_grad) * ((r ^ ((N : ℝ) - (p - 1)) * r ^ (p - (N : ℝ))) / r) := by ring
      _ = (4 * c_η * C_grad) * (r / r) := by rw [h1]
      _ = 4 * c_η * C_grad := by rw [div_self hr.ne', mul_one]
  have hprod : μ (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ))) ≤
      ENNReal.ofReal (4 * c_η * C_grad) * (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1) := by
    calc μ (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))
        ≤ (ENNReal.ofReal (4 * c_η / r) *
            (ENNReal.ofReal (C_grad * r ^ ((N : ℝ) - (p - 1))) *
              (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1))) *
            ENNReal.ofReal (r ^ (p - (N : ℝ))) :=
          mul_le_mul' (hμ_enn_le.trans (mul_le_mul' le_rfl hgradU_le)) le_rfl
      _ = (ENNReal.ofReal (4 * c_η / r) *
            ENNReal.ofReal (C_grad * r ^ ((N : ℝ) - (p - 1))) *
            ENNReal.ofReal (r ^ (p - (N : ℝ)))) *
            (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1) := by ring
      _ = ENNReal.ofReal (4 * c_η * C_grad) * (ENNReal.ofReal C_MWH * I_osc) ^ (p - 1) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hr_cancel]
  have hrp := ENNReal.rpow_le_rpow hprod (one_div_nonneg.mpr hp1_pos.le)
  conv_rhs at hrp =>
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp1_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp1_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
  exact hrp

end OscillationToMeasure

/-! ### 2. Pointwise Lower Wolff Potential Estimate -/

section WolffLower

variable {N : ℕ}

/-- **Pointwise lower Wolff potential estimate**: for `N ≥ 1` and `1 < p ≤ N`, there exists
`K_lo > 0` depending only on `N` and `p` such that for every open `Ω`, Borel measure `μ` with
`μ Ω < ⊤`, clean nonnegative renormalized `p`-Laplace solution `u`, and every `x ∈ Ω`,
`K_lo⁻¹ * W_{1, p, N}^{μ|_Ω, dist(x, Ωᶜ)/3}(x) ≤ essLiminfOn Ω u x`. -/
theorem exists_wolffLower_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ K_lo : ℝ, 0 < K_lo ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}, μ Ω < ⊤ →
          ∀ {u : EuclideanSpace ℝ (Fin N) → EReal}
            {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
            CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
            ∀ x ∈ Ω,
              ((ENNReal.ofReal K_lo⁻¹ *
                TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
                  (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ essLiminfOn Ω u x := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨K_rad, C_osc, hC_osc, hosc⟩ := exists_osc_measure_const (N := N) hp1 hpN
  set S : ℕ := K_rad + 1
  set C_dyad : ℝ := Real.log 2 * (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))
  have hC_dyad : 0 < C_dyad := mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos two_pos _)
  set K_lo : ℝ := C_dyad * C_osc * (S : ℝ)
  have hK_lo : 0 < K_lo := by dsimp only [K_lo, S]; positivity
  refine ⟨K_lo, hK_lo, ?_⟩
  intro Ω hΩ μ μ₀ μs hμΩ u gradU gradTrunc lamPos hsol x₀ hx₀
  set R₀ : ℝ := Metric.infDist x₀ Ωᶜ / 3
  -- If `R₀ ≤ 0`, the truncated Wolff potential is `0` while `0 ≤ essLiminfOn Ω u x₀`.
  rcases le_or_gt R₀ 0 with hR₀ | hR₀
  · rw [TauCeti.truncatedWolffPotential_of_nonpos _ _ _ _ hR₀, mul_zero]
    exact essLiminfOn_nonneg_of_ae hsol.u_nonneg_vol x₀
  -- If `essLiminfOn Ω u x₀ = ⊤`, the inequality holds trivially.
  cases hess : essLiminfOn Ω u x₀ with
  | top => exact le_top
  | bot =>
    have hnn := essLiminfOn_nonneg_of_ae hsol.u_nonneg_vol x₀
    rw [hess] at hnn
    exact absurd hnn (not_le.mpr (EReal.bot_lt_coe (0 : ℝ)))
  | coe L =>
    have hL_nn : 0 ≤ L := by
      have hnn := essLiminfOn_nonneg_of_ae hsol.u_nonneg_vol x₀
      rw [hess] at hnn
      exact EReal.coe_nonneg.mp hnn
    -- Since `0 < R₀ = infDist x₀ Ωᶜ / 3`, `ball x₀ (2 * R₀) ⊆ Ω`.
    have hB2R₀_Ω : Metric.ball x₀ (2 * R₀) ⊆ Ω := fun y hy ↦ by
      by_contra hyΩ
      have h1 : Metric.infDist x₀ Ωᶜ ≤ dist x₀ y := Metric.infDist_le_dist_of_mem hyΩ
      rw [Metric.mem_ball, dist_comm] at hy
      dsimp only [R₀] at hy hR₀
      linarith
    -- Define dyadic radii `r_j = R₀ / 2^j` and infima `m_j = ballEssInf u x₀ (2 * R₀ / 2^j)`.
    let rseq : ℕ → ℝ := fun j ↦ R₀ / (2 : ℝ) ^ j
    let mseq : ℕ → EReal := fun j ↦ ballEssInf u x₀ (2 * R₀ / (2 : ℝ) ^ j)
    have hr_pos : ∀ j, 0 < rseq j := fun j ↦ by dsimp only [rseq]; positivity
    have hB2rj_Ω : ∀ j, Metric.ball x₀ (2 * rseq j) ⊆ Ω := fun j ↦ by
      refine (Metric.ball_subset_ball ?_).trans hB2R₀_Ω
      dsimp only [rseq]
      rw [mul_div_assoc']
      exact div_le_self (by linarith) (one_le_pow₀ one_le_two)
    have hm_nn : ∀ j, (0 : EReal) ≤ mseq j := fun j ↦ by
      dsimp only [mseq]
      refine le_ballEssInf_iff.mpr (ae_mono (Measure.restrict_mono ?_ le_rfl) hsol.u_nonneg_vol)
      simpa only [rseq, mul_div_assoc'] using hB2rj_Ω j
    have hm_le_L : ∀ j, mseq j ≤ (L : EReal) := fun j ↦ by
      rw [← hess]
      dsimp only [mseq]
      refine ballEssInf_le_essLiminfOn (by positivity) ?_
      simpa only [rseq, mul_div_assoc'] using hB2rj_Ω j
    have hm_ne_top : ∀ j, mseq j ≠ ⊤ := fun j htop ↦ by
      have h1 := hm_le_L j; rw [htop] at h1
      exact (EReal.coe_lt_top L).not_ge h1
    have hm_ne_bot : ∀ j, mseq j ≠ ⊥ := fun j hbot ↦ by
      have h1 := hm_nn j; rw [hbot] at h1
      exact (EReal.bot_lt_coe (0 : ℝ)).not_ge h1
    let bseq : ℕ → ℝ := fun j ↦ (mseq j).toReal
    have hm_eq_b : ∀ j, mseq j = (bseq j : EReal) := fun j ↦
      (EReal.coe_toReal (hm_ne_top j) (hm_ne_bot j)).symm
    have hb_nn : ∀ j, 0 ≤ bseq j := fun j ↦ by
      have h1 := hm_nn j; rw [hm_eq_b j] at h1; exact EReal.coe_nonneg.mp h1
    have hb_le_L : ∀ j, bseq j ≤ L := fun j ↦ by
      have h1 := hm_le_L j; rw [hm_eq_b j] at h1; exact EReal.coe_le_coe_iff.mp h1
    -- Apply `hosc` at each scale `rseq j`.
    have hdyad_term : ∀ j : ℕ,
        (μ (Metric.ball x₀ (rseq j)) * ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
          ENNReal.ofReal C_osc * ENNReal.ofReal (bseq (j + S) - bseq j) := fun j ↦ by
      have h2eq : 2 * rseq j = 2 * R₀ / (2 : ℝ) ^ j := by dsimp only [rseq]; ring
      have hKeq : rseq j / (2 : ℝ) ^ K_rad = 2 * R₀ / (2 : ℝ) ^ (j + S) := by
        dsimp only [rseq, S]
        rw [pow_add, pow_add, pow_one]
        field_simp
      have hinf_fin : ballEssInf u x₀ (2 * rseq j) ≠ ⊤ := by rw [h2eq]; exact hm_ne_top j
      have hstep := hosc hΩ hμΩ hsol (hr_pos j) (hB2rj_Ω j) hinf_fin
      rw [hKeq, h2eq] at hstep
      change _ ≤ ENNReal.ofReal C_osc * (mseq (j + S) - mseq j).toENNReal at hstep
      rwa [hm_eq_b (j + S), hm_eq_b j, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hstep
    -- Telescope `∑_{j < M} (bseq (j + S) - bseq j) ≤ S * L`.
    have htele : ∀ M : ℕ,
        ∑ j ∈ Finset.range M, ENNReal.ofReal (bseq (j + S) - bseq j) ≤
          ENNReal.ofReal ((S : ℝ) * L) := fun M ↦ by
      have hmono : ∀ j : ℕ, bseq j ≤ bseq (j + 1) := fun j ↦ by
        have h1 : mseq j ≤ mseq (j + 1) := ballEssInf_mono_radius (by
          rw [pow_succ]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]))
        rw [hm_eq_b j, hm_eq_b (j + 1)] at h1
        exact EReal.coe_le_coe_iff.mp h1
      have hmono_S : ∀ j : ℕ, 0 ≤ bseq (j + S) - bseq j := fun j ↦ by
        have h1 : mseq j ≤ mseq (j + S) := ballEssInf_mono_radius (by
          rw [pow_add]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)))
        rw [hm_eq_b j, hm_eq_b (j + S)] at h1
        linarith [EReal.coe_le_coe_iff.mp h1]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hmono_S j]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : ∀ j : ℕ, bseq (j + S) - bseq j =
          ∑ i ∈ Finset.range S, (bseq (j + i + 1) - bseq (j + i)) := fun j ↦ by
        have h1 := Finset.sum_range_sub (fun i ↦ bseq (j + i)) S
        simpa [add_assoc] using h1.symm
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      calc ∑ i ∈ Finset.range S, ∑ j ∈ Finset.range M, (bseq (j + i + 1) - bseq (j + i))
          = ∑ i ∈ Finset.range S, (bseq (M + i) - bseq i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have h1 := Finset.sum_range_sub (fun j ↦ bseq (j + i)) M
              simpa [add_right_comm, zero_add] using h1
        _ ≤ ∑ _ ∈ Finset.range S, L :=
              Finset.sum_le_sum fun i _ ↦ by linarith [hb_nn i, hb_le_L (M + i)]
        _ = (S : ℝ) * L := by simp
    -- Bound the full dyadic `tsum` by `C_osc * S * L`.
    have htsum_le : ∑' j : ℕ,
        (μ (Metric.ball x₀ (rseq j)) * ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
        ENNReal.ofReal (C_osc * (S : ℝ) * L) := by
      refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
      calc ∑ j ∈ Finset.range M,
              (μ (Metric.ball x₀ (rseq j)) *
                ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
          ≤ ∑ j ∈ Finset.range M, ENNReal.ofReal C_osc * ENNReal.ofReal (bseq (j + S) - bseq j) :=
            Finset.sum_le_sum fun j _ ↦ hdyad_term j
        _ = ENNReal.ofReal C_osc *
              ∑ j ∈ Finset.range M, ENNReal.ofReal (bseq (j + S) - bseq j) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal C_osc * ENNReal.ofReal ((S : ℝ) * L) :=
            mul_le_mul' le_rfl (htele M)
        _ = ENNReal.ofReal (C_osc * (S : ℝ) * L) := by
            rw [← ENNReal.ofReal_mul hC_osc.le, mul_assoc]
    -- Compare `truncatedWolffPotential` over `Ioc 0 R₀` to the dyadic `tsum`.
    have hIoc_union : Ioc (0 : ℝ) R₀ = ⋃ j : ℕ, Ioc (rseq (j + 1)) (rseq j) := by
      ext t; simp only [mem_Ioc, mem_iUnion]
      constructor
      · rintro ⟨ht0, htR⟩
        have hpos : 0 < R₀ / t := div_pos hR₀ ht0
        obtain ⟨n, hn⟩ := exists_nat_gt (R₀ / t)
        have hlt_pow : R₀ / t < (2 : ℝ) ^ n :=
          hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)
        have hEx : ∃ k : ℕ, rseq (k + 1) < t := by
          refine ⟨n, ?_⟩
          dsimp only [rseq]
          rw [div_lt_iff₀ (pow_pos two_pos _)]
          rw [div_lt_iff₀ ht0] at hlt_pow
          have hpow2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
          nlinarith
        let j := Nat.find hEx
        have hj_lt : rseq (j + 1) < t := Nat.find_spec hEx
        refine ⟨j, hj_lt, ?_⟩
        cases hj : j with
        | zero => simpa [rseq] using htR
        | succ k =>
          have hnot : ¬ rseq (k + 1) < t :=
            Nat.find_min hEx (by change k < j; rw [hj]; exact Nat.lt_succ_self k)
          exact not_lt.mp hnot
      · rintro ⟨j, hlo, hhi⟩
        refine ⟨(hr_pos (j + 1)).trans hlo, hhi.trans ?_⟩
        dsimp only [rseq]
        exact div_le_self hR₀.le (one_le_pow₀ one_le_two)
    have hIoc_disj : Pairwise (Disjoint on fun j : ℕ ↦ Ioc (rseq (j + 1)) (rseq j)) := by
      have hlt : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ →
          Disjoint (Ioc (rseq (j₁ + 1)) (rseq j₁)) (Ioc (rseq (j₂ + 1)) (rseq j₂)) :=
        fun {j₁ j₂} h ↦ by
        rw [disjoint_iff_inter_eq_empty]; ext t
        simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1_lo, _⟩, ⟨_, h2_hi⟩⟩
        have hle : rseq j₂ ≤ rseq (j₁ + 1) := by
          dsimp only [rseq]
          exact div_le_div_of_nonneg_left hR₀.le (pow_pos two_pos _)
            (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt h))
        linarith
      intro j₁ j₂ hne
      exact hne.lt_or_gt.elim hlt fun hgt ↦ (hlt hgt).symm
    have hwolff_le : TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) R₀ x₀ ≤
        ENNReal.ofReal C_dyad *
          ∑' j : ℕ, (μ (Metric.ball x₀ (rseq j)) *
            ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
      rw [TauCeti.truncatedWolffPotential_def, hIoc_union,
        lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hIoc_disj, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      have hsub_Ω : Metric.ball x₀ (rseq j) ⊆ Ω :=
        (Metric.ball_subset_ball (by linarith [hr_pos j])).trans (hB2rj_Ω j)
      have hμ_eq : (μ.restrict Ω) (Metric.ball x₀ (rseq j)) = μ (Metric.ball x₀ (rseq j)) := by
        rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub_Ω]
      have hpt : ∀ r ∈ Ioc (rseq (j + 1)) (rseq j),
          TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ r ≤
            (ENNReal.ofReal ((2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) *
              (μ (Metric.ball x₀ (rseq j)) *
                ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))) *
              (ENNReal.ofReal r)⁻¹ := fun r hr ↦ by
        rw [TauCeti.wolffIntegrand_def, one_mul, ENNReal.div_eq_inv_mul,
          mul_comm (ENNReal.ofReal r)⁻¹]
        refine mul_le_mul' ?_ le_rfl
        have hμ_mono : (μ.restrict Ω) (Metric.ball x₀ r) ≤ μ (Metric.ball x₀ (rseq j)) := by
          rw [← hμ_eq]; exact measure_mono (Metric.ball_subset_ball hr.2)
        have hr_pow : r ^ (p - (N : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) - p) * rseq j ^ (p - (N : ℝ)) := by
          have h1 : r ^ (p - (N : ℝ)) ≤ (rseq (j + 1)) ^ (p - (N : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (hr_pos (j + 1)) hr.1.le (by linarith)
          have h2 : rseq (j + 1) = rseq j / 2 := by
            dsimp only [rseq, R₀]; rw [pow_succ]; ring
          rw [h2, Real.div_rpow (hr_pos j).le zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, show -(p - (N : ℝ)) = (N : ℝ) - p by ring, mul_comm] at h1
          exact h1
        calc ((μ.restrict Ω) (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) ^
                (1 / (p - 1))
            ≤ (μ (Metric.ball x₀ (rseq j)) *
                ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) - p) * rseq j ^ (p - (N : ℝ)))) ^
                (1 / (p - 1)) :=
              ENNReal.rpow_le_rpow (mul_le_mul' hμ_mono (ENNReal.ofReal_le_ofReal hr_pow))
                (one_div_nonneg.mpr hp1_pos.le)
          _ = (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) - p)) *
                (μ (Metric.ball x₀ (rseq j)) * ENNReal.ofReal (rseq j ^ (p - (N : ℝ))))) ^
                (1 / (p - 1)) := by
              rw [ENNReal.ofReal_mul (by positivity)]; ring_nf
          _ = ENNReal.ofReal ((2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) *
                (μ (Metric.ball x₀ (rseq j)) *
                  ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp1_pos.le),
                ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul zero_le_two,
                mul_one_div]
      have hlog : ∫⁻ r in Ioc (rseq (j + 1)) (rseq j), (ENNReal.ofReal r)⁻¹ ∂volume =
          ENNReal.ofReal (Real.log 2) := by
        have hle : rseq (j + 1) ≤ rseq j := by
          dsimp only [rseq]; rw [pow_succ]
          exact div_le_div_of_nonneg_left hR₀.le (pow_pos two_pos _)
            (by linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j])
        rw [setLIntegral_Ioc_inv_eq_log (hr_pos (j + 1)) hle]
        congr 2
        dsimp only [rseq]; rw [pow_succ]; field_simp
      calc ∫⁻ r in Ioc (rseq (j + 1)) (rseq j),
              TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ r ∂volume
          ≤ ∫⁻ r in Ioc (rseq (j + 1)) (rseq j),
              (ENNReal.ofReal ((2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) *
                (μ (Metric.ball x₀ (rseq j)) *
                  ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))) *
                (ENNReal.ofReal r)⁻¹ ∂volume :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = (ENNReal.ofReal ((2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) *
              (μ (Metric.ball x₀ (rseq j)) *
                ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))) *
              ∫⁻ r in Ioc (rseq (j + 1)) (rseq j), (ENNReal.ofReal r)⁻¹ ∂volume :=
            lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.inv)
        _ = ENNReal.ofReal C_dyad *
              (μ (Metric.ball x₀ (rseq j)) *
                ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
            rw [hlog]; dsimp only [C_dyad]
            rw [ENNReal.ofReal_mul (Real.log_nonneg one_le_two)]; ring
    -- Conclude `K_lo⁻¹ * truncatedWolffPotential ≤ ENNReal.ofReal L`.
    have hfinal_enn : ENNReal.ofReal K_lo⁻¹ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) R₀ x₀ ≤
        ENNReal.ofReal L := by
      calc ENNReal.ofReal K_lo⁻¹ *
              TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) R₀ x₀
          ≤ ENNReal.ofReal K_lo⁻¹ *
              (ENNReal.ofReal C_dyad * ENNReal.ofReal (C_osc * (S : ℝ) * L)) :=
            mul_le_mul' le_rfl (hwolff_le.trans (mul_le_mul' le_rfl htsum_le))
        _ = ENNReal.ofReal (K_lo⁻¹ * (C_dyad * (C_osc * (S : ℝ) * L))) := by
            rw [← ENNReal.ofReal_mul hC_dyad.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_lo.le)]
        _ = ENNReal.ofReal L := by
            congr 1; dsimp only [K_lo]
            have hS_ne : (S : ℝ) ≠ 0 := by dsimp only [S]; positivity
            field_simp [hC_dyad.ne', hC_osc.ne', hS_ne]
    have hL_coe : ((ENNReal.ofReal L : ℝ≥0∞) : EReal) = (L : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hL_nn]
    rw [← hL_coe]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfinal_enn

end WolffLower

end TauCeti.PDE
