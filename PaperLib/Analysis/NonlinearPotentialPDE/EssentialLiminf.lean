/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli

import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Essential Lower Semicontinuity Representative (`u = essLiminfOn Ω u` a.e.)

This module establishes the essential lower semicontinuous representative identity of
Kilpeläinen–Malý / Phuc–Verbitsky potential theory: every clean nonnegative renormalized
$p$-Laplace solution ($1 < p \le N$) on an open set $\Omega \subseteq \mathbb{R}^N$ satisfies
`u =ᵐ[volume.restrict Ω] essLiminfOn Ω u`.

The proof combines a countable rational-ball covering showing `essLiminfOn Ω u ≤ u` a.e., a
subsolution Caccioppoli inequality and $L^{2p} \to L^\infty$ Moser iteration for
`max (M - T_m(u)) 0`, and application at $L^1$-Lebesgue points of the truncations `T_m(u)`.

## Main declarations

* `TauCeti.PDE.essLiminfOn_ae_le`: every function `u : EuclideanSpace ℝ (Fin N) → EReal` satisfies
  `essLiminfOn Ω u ≤ u` a.e. on an open set `Ω`.
* `TauCeti.PDE.ae_eq_essLiminfOn_of_cleanRenormalizedSol`: every clean nonnegative renormalized
  $p$-Laplace solution ($1 < p \le N$) agrees a.e. on `Ω` with `essLiminfOn Ω u`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section EssLiminfAE

variable {N : ℕ}

/-- Every function `u` satisfies `essLiminfOn Ω u ≤ u` a.e. on an open set `Ω`. -/
theorem essLiminfOn_ae_le [NeZero N] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} :
    ∀ᵐ x ∂(volume.restrict Ω), essLiminfOn Ω u x ≤ u x := by
  let toPt : (Fin N → ℚ) → EuclideanSpace ℝ (Fin N) :=
    fun c ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ (c i : ℝ))
  let I := {p : ℚ × (Fin N → ℚ) × ℚ //
    0 < (p.2.2 : ℝ) ∧ ∀ᵐ y ∂(volume.restrict (Metric.ball (toPt p.2.1) (p.2.2 : ℝ) ∩ Ω)),
      ((p.1 : ℝ) : EReal) ≤ u y}
  have hnull : ∀ idx : I,
      (volume.restrict Ω) {x | x ∈ Metric.ball (toPt idx.1.2.1) (idx.1.2.2 : ℝ) ∧
        u x < ((idx.1.1 : ℝ) : EReal)} = 0 := fun idx ↦ by
    have hae := idx.2.2
    rw [ae_iff, Measure.restrict_apply' (measurableSet_ball.inter hΩ.measurableSet)] at hae
    rw [Measure.restrict_apply' hΩ.measurableSet]
    refine measure_mono_null (t := {y | ¬ ((idx.1.1 : ℝ) : EReal) ≤ u y} ∩
      (Metric.ball (toPt idx.1.2.1) (idx.1.2.2 : ℝ) ∩ Ω)) (fun x hx ↦ ?_) hae
    exact ⟨not_le.mpr hx.1.2, hx.1.1, hx.2⟩
  rw [ae_iff]
  have hsub : {x | ¬ essLiminfOn Ω u x ≤ u x} ⊆
      ⋃ idx : I, {x | x ∈ Metric.ball (toPt idx.1.2.1) (idx.1.2.2 : ℝ) ∧
        u x < ((idx.1.1 : ℝ) : EReal)} := fun x hx ↦ by
    have hlt : u x < essLiminfOn Ω u x := not_le.mp hx
    obtain ⟨r₀, hr₁, hr₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨a, ⟨r, hr, ha⟩, hra⟩ := lt_sSup_iff.mp (essLiminfOn_def Ω u x ▸ hr₂)
    obtain ⟨r₁, hr₁', hr₂'⟩ := EReal.lt_iff_exists_real_btwn.mp hra
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hr₁')
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (0 : ℝ) < r / 3 by positivity)
    have happrox : ∀ i : Fin N, ∃ ci : ℚ, |x i - (ci : ℝ)| < (s : ℝ) / Real.sqrt (N : ℝ) :=
      fun i ↦ by
        have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        have hδ : 0 < (s : ℝ) / Real.sqrt (N : ℝ) := by positivity
        obtain ⟨ci, hci1, hci2⟩ := exists_rat_btwn
          (show x i - (s : ℝ) / Real.sqrt (N : ℝ) < x i + (s : ℝ) / Real.sqrt (N : ℝ) by linarith)
        exact ⟨ci, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose c hc using happrox
    have hdist : dist x (toPt c) < (s : ℝ) := by
      rw [EuclideanSpace.dist_eq]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      have hsum : ∑ i : Fin N, dist (x i) (toPt c i) ^ 2 < (s : ℝ) ^ 2 := by
        have hlt_each : ∀ i : Fin N,
            dist (x i) (toPt c i) ^ 2 < ((s : ℝ) / Real.sqrt (N : ℝ)) ^ 2 := fun i ↦ by
          have hi : dist (x i) (toPt c i) = |x i - (c i : ℝ)| := by
            simp [toPt, Real.dist_eq]
          rw [hi]
          exact sq_lt_sq' (by linarith [abs_nonneg (x i - (c i : ℝ)), hc i]) (hc i)
        calc ∑ i : Fin N, dist (x i) (toPt c i) ^ 2
            < ∑ _ : Fin N, ((s : ℝ) / Real.sqrt (N : ℝ)) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_each i
          _ = (N : ℝ) * ((s : ℝ) / Real.sqrt (N : ℝ)) ^ 2 := by simp
          _ = (s : ℝ) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']
      calc √(∑ i : Fin N, dist (x i) (toPt c i) ^ 2) < √((s : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
        _ = (s : ℝ) := Real.sqrt_sq hs1.le
    have hball_sub : Metric.ball (toPt c) (s : ℝ) ∩ Ω ⊆ Metric.ball x r ∩ Ω :=
      fun y ⟨hy, hyΩ⟩ ↦ ⟨Metric.mem_ball.mpr (by
        have := dist_triangle y (toPt c) x
        rw [dist_comm (toPt c) x] at this
        linarith [Metric.mem_ball.mp hy]), hyΩ⟩
    have hae_q : ∀ᵐ y ∂(volume.restrict (Metric.ball (toPt c) (s : ℝ) ∩ Ω)),
        ((q : ℝ) : EReal) ≤ u y := by
      filter_upwards [ae_mono (Measure.restrict_mono hball_sub le_rfl) ha] with y hy
      exact ((EReal.coe_lt_coe_iff.mpr hq2).trans hr₂').le.trans hy
    exact mem_iUnion.mpr ⟨⟨(q, c, s), hs1, hae_q⟩, Metric.mem_ball.mpr hdist,
      hr₁.trans (EReal.coe_lt_coe_iff.mpr hq1)⟩
  exact measure_mono_null hsub (measure_iUnion_null hnull)

/-- Subsolution Caccioppoli inequality for `f = max (M - T_m(u)) 0` using the smooth power
cutoff `η ^ Nat.ceil p`. -/
private theorem subsolution_caccioppoli {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {m M α : ℝ} (hm : 0 < m) (hM : 0 < M) (hα : 1 < α)
    {x₀ : EuclideanSpace ℝ (Fin N)} {ρ₂ : ℝ} (hBΩ : Metric.ball x₀ ρ₂ ⊆ Ω)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball x₀ ρ₂) :
    let n := Nat.ceil p
    ∫ x in Metric.ball x₀ ρ₂,
        η x ^ n * (max (M - symmTruncEReal m (u x)) 0) ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume ≤
      (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) *
        ∫ x in Metric.ball x₀ ρ₂,
          (max (M - symmTruncEReal m (u x)) 0) ^ (α - 1 + p) * ‖gradient η x‖ ^ p ∂volume := by
  intro n
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le hnp
    have : 1 < n := by exact_mod_cast this
    omega
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal m (u x)
  set gw := gradTrunc m
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (M - w x) 0
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_cd : ContDiff ℝ 1 ηn := hη.pow n
  have hn_ne : n ≠ 0 := by omega
  have hηn_supp : HasCompactSupport ηn := hasCompactSupport_pow_of_ne_zero hηc hn_ne
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ ρ₂ := (tsupport_pow_le hn_ne).trans hηB
  have hηn_Ω : tsupport ηn ⊆ Ω := hηn_B.trans hBΩ
  set Φ := subPosPow M α
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ηn x * Φ (w x)
  set gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (ηn x * deriv Φ (w x)) • gw x + Φ (w x) • gradient ηn x
  have hφ_wdg : HasWeakDirichletGrad p Ω φ gφ := by
    simpa only [gφ, smul_smul] using
      (hsol.gradTrunc_wdg m hm).mul_comp_contDiff_of_tsupport hp1.le hΩ.measurableSet
        hηn_cd hηn_supp hηn_Ω (contDiff_subPosPow hM hα) (by positivity)
        (abs_deriv_subPosPow_le hM hα)
  have hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C := by
    refine ⟨M ^ α + α * M ^ (α - 1) * m, fun x ↦ ?_⟩
    have hηn_le1 : |ηn x| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (hη01 x).1 n)]
      exact pow_le_one₀ (hη01 x).1 (hη01 x).2
    have hΦ_le : |Φ (w x)| ≤ M ^ α + α * M ^ (α - 1) * m := by
      rw [abs_of_nonneg (subPosPow_nonneg hM hα _)]
      exact subPosPow_le_of_abs_le hM hα hm.le (abs_symmTruncEReal_le hm.le (u x))
    calc |φ x| = |ηn x| * |Φ (w x)| := abs_mul _ _
      _ ≤ 1 * (M ^ α + α * M ^ (α - 1) * m) :=
          mul_le_mul hηn_le1 hΦ_le (abs_nonneg _) zero_le_one
      _ = M ^ α + α * M ^ (α - 1) * m := one_mul _
  have hsup := hsol.supersol m hm φ gφ hφ_wdg hφ_bdd fun x _ ↦
    mul_nonneg (pow_nonneg (hη01 x).1 n) (subPosPow_nonneg hM hα (w x))
  have hB_m : MeasurableSet (Metric.ball x₀ ρ₂) := measurableSet_ball
  have hsup_B : 0 ≤ ∫ x in Metric.ball x₀ ρ₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume := by
    have heq : ∫ x in Ω, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume =
        ∫ x in Metric.ball x₀ ρ₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume := by
      rw [← inter_eq_right.mpr hBΩ, ← setIntegral_indicator hB_m]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
      by_cases hxB : x ∈ Metric.ball x₀ ρ₂
      · rw [indicator_of_mem hxB]
      · rw [indicator_of_notMem hxB]
        have hnot : x ∉ tsupport ηn := fun h ↦ hxB (hηn_B h)
        have h1 : ηn x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have h2 : gradient ηn x = 0 := by
          rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h),
            map_zero]
        simp [gφ, indicator_of_mem hxΩ, h1, h2]
    linarith
  have hgw_int : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) (Metric.ball x₀ ρ₂) volume := by
    have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg m hm)).2.2.1
    have hi : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) Ω volume := by
      change Integrable _ (volume.restrict Ω)
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact hi.mono_set hBΩ
  have hw_m : Measurable w := (continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas
  have hf_m : Measurable f := (measurable_const.sub hw_m).max measurable_const
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hf_bdd_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), 0 ≤ w x ∧ f x ≤ M := by
    filter_upwards [ae_mono (Measure.restrict_mono hBΩ le_rfl) hsol.u_nonneg_vol] with x hx0
    have hw0 : 0 ≤ w x := by
      cases hux : u x with
      | bot => rw [hux] at hx0; exact absurd hx0 (not_le.mpr (EReal.bot_lt_coe 0))
      | top => simp [w, hux, hm.le]
      | coe s =>
        rw [hux] at hx0
        have hs : 0 ≤ s := EReal.coe_nonneg.mp hx0
        simp only [w, hux, symmTruncEReal_coe, symmTrunc_def]
        exact (le_min hm.le hs).trans (le_max_right _ _)
    exact ⟨hw0, max_le (by linarith) hM.le⟩
  have hLHS_int : IntegrableOn (fun x ↦ η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)
      (Metric.ball x₀ ρ₂) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)
        (volume.restrict (Metric.ball x₀ ρ₂)) :=
      (((hη.continuous.pow n).measurable.mul (hf_m.pow_const (α - 1))).aestronglyMeasurable.restrict
        |>.mul hgw_int.aestronglyMeasurable)
    refine (hgw_int.const_mul (M ^ (α - 1))).mono' hmeas ?_
    filter_upwards [hf_bdd_ae] with x ⟨_, hfx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
      (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (norm_nonneg _) p))]
    have h1 : η x ^ n ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
    have h2 : f x ^ (α - 1) ≤ M ^ (α - 1) :=
      Real.rpow_le_rpow (le_max_right _ _) hfx (sub_pos.mpr hα).le
    calc η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p
        ≤ 1 * M ^ (α - 1) * ‖gw x‖ ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg (le_max_right _ _) _)
            zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
      _ = M ^ (α - 1) * ‖gw x‖ ^ p := by ring
  have hRHS_int : IntegrableOn (fun x ↦ f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)
      (Metric.ball x₀ ρ₂) volume := by
    obtain ⟨M₁, hM₁⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
    have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)
        (volume.restrict (Metric.ball x₀ ρ₂)) :=
      ((hf_m.pow_const (α - 1 + p)).mul
        (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable.restrict
    refine (integrableOn_const (C := M ^ (α - 1 + p) * (max M₁ 0) ^ p)
      measure_ball_lt_top.ne).mono' hmeas ?_
    filter_upwards [hf_bdd_ae] with x ⟨_, hfx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hfx (by linarith))
      (Real.rpow_le_rpow (norm_nonneg _) ((hM₁ x).trans (le_max_left M₁ 0)) hp0.le)
      (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hM.le _)
  have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)),
      ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ≤
        -((α / 2) * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)) +
          (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
            (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p) := by
    filter_upwards [hf_bdd_ae, ae_restrict_mem hB_m] with x ⟨hw0, _⟩ hxB
    have hxΩ : x ∈ Ω := hBΩ hxB
    have hΦ_eq : Φ (w x) = f x ^ α := subPosPow_eq_of_nonneg hα hw0
    have hdΦ_eq : deriv Φ (w x) = -(α * f x ^ (α - 1)) := by
      rw [(hasDerivAt_subPosPow hM hα (w x)).deriv, subPosPowDeriv_eq_of_nonneg hα hw0]
    have hgradηn : gradient ηn x = ((n : ℝ) * η x ^ (n - 1)) • gradient η x :=
      gradient_pow_apply hη n x
    have hsplit : ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ =
        -(α * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)) +
          ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * ⟪pLaplaceVec p (gw x), gradient η x⟫_ℝ := by
      simp only [gφ, indicator_of_mem hxΩ, inner_add_right, real_inner_smul_right,
        inner_pLaplaceVec_self hp1, hΦ_eq, hdΦ_eq, hgradηn, smul_smul, ηn]
      ring
    have hcs : ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * ⟪pLaplaceVec p (gw x), gradient η x⟫_ℝ ≤
        ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (hη01 x).1 (n - 1))) (Real.rpow_nonneg (le_max_right _ _) α))
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (by rw [norm_pLaplaceVec hp1]))
    have hη_pow := rpow_nat_pred_le_ceil_div hp1 (hη01 x).1 (hη01 x).2
    set A := η x ^ ((n : ℝ) / p) * f x ^ ((α - 1) / p) * ‖gw x‖
    set B := ((n : ℝ) / p) * f x ^ ((α - 1 + p) / p) * ‖gradient η x‖
    have hA_nn : 0 ≤ A :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _)
    have hB_nn : 0 ≤ B :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _))
        (norm_nonneg _)
    have hY := young_p_absorb hp1 hA_nn hB_nn hα0 (A := A) (B := B)
    have hAB : ((n : ℝ) * η x ^ (n - 1) * f x ^ α) * (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) ≤
        p * A ^ (p - 1) * B := by
      have hAp : A ^ (p - 1) = (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
          f x ^ ((α - 1) * (p - 1) / p) * ‖gw x‖ ^ (p - 1) := by
        dsimp only [A]
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
            (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg (le_max_right _ _) _),
          ← Real.rpow_mul (le_max_right _ _)]
        congr 3; ring
      have hf_eq : f x ^ ((α - 1) * (p - 1) / p) * f x ^ ((α - 1 + p) / p) = f x ^ α := by
        rcases eq_or_lt_of_le (le_max_right (M - w x) 0) with hf0 | hfpos
        · change 0 = f x at hf0
          rw [← hf0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
            Real.zero_rpow hα0.ne', mul_zero]
        · change 0 < f x at hfpos
          rw [← Real.rpow_add hfpos]; congr 1; field_simp [hp0.ne']; ring
      have hprod : p * A ^ (p - 1) * B =
          ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) * f x ^ α) *
            (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by
        rw [hAp]; dsimp only [B]
        calc p * ((η x ^ ((n : ℝ) / p)) ^ (p - 1) * f x ^ ((α - 1) * (p - 1) / p) *
                ‖gw x‖ ^ (p - 1)) * (((n : ℝ) / p) * f x ^ ((α - 1 + p) / p) * ‖gradient η x‖)
            = (n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
                (f x ^ ((α - 1) * (p - 1) / p) * f x ^ ((α - 1 + p) / p)) *
                (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by field_simp [hp0.ne']
          _ = ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) * f x ^ α) *
                (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by rw [hf_eq]
      rw [hprod]
      gcongr
    have hApow : A ^ p = η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p := by
      dsimp only [A]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
          (Real.rpow_nonneg (le_max_right _ _) _)) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg (le_max_right _ _) _),
        ← Real.rpow_mul (hη01 x).1, ← Real.rpow_mul (le_max_right _ _),
        div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    have hBpow : B ^ p = ((n : ℝ) / p) ^ p * (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p) := by
      dsimp only [B]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _))
          (norm_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_max_right _ _) _),
        ← Real.rpow_mul (le_max_right _ _), div_mul_cancel₀ _ hp0.ne']
      ring
    rw [hApow, hBpow] at hY
    linarith
  have hgφ_int : IntegrableOn (fun x ↦ ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ)
      (Metric.ball x₀ ρ₂) volume :=
    (integrableOn_inner_pLaplace_wdg hp1 (hsol.gradTrunc_wdg m hm) hφ_wdg).mono_set hBΩ
  have hA_int : IntegrableOn (fun x ↦ -((α / 2) * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)))
      (Metric.ball x₀ ρ₂) volume := (hLHS_int.const_mul (α / 2)).neg
  have hB_int : IntegrableOn (fun x ↦
      (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
        (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)) (Metric.ball x₀ ρ₂) volume :=
    hRHS_int.const_mul _
  have hint_le : ∫ x in Metric.ball x₀ ρ₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume ≤
      ∫ x in Metric.ball x₀ ρ₂,
        (-((α / 2) * (η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p)) +
          (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
            (f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p)) ∂volume :=
    integral_mono_ae hgφ_int (hA_int.add hB_int) hpt
  rw [integral_add hA_int hB_int, integral_neg, integral_const_mul, integral_const_mul] at hint_le
  have hfinal : (α / 2) * ∫ x in Metric.ball x₀ ρ₂, η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p ∂volume ≤
      (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
        ∫ x in Metric.ball x₀ ρ₂, f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p ∂volume := by
    linarith
  have hconst : (2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p / (α / 2) =
      2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p := by
    rw [Real.div_rpow (by positivity) hα0.le, Real.mul_rpow zero_le_two (sub_pos.mpr hp1).le]
    have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
      rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
    have hαp : α ^ (p - 1) * α = α ^ p := by
      rw [← Real.rpow_add_one hα0.ne']; congr 1; ring
    field_simp [hα0.ne', (Real.rpow_pos_of_pos hα0 (p - 1)).ne']
    rw [← h2p, ← hαp]; ring
  calc ∫ x in Metric.ball x₀ ρ₂, η x ^ n * f x ^ (α - 1) * ‖gw x‖ ^ p ∂volume
      ≤ ((2 * (p - 1) / α) ^ (p - 1) * ((n : ℝ) / p) ^ p *
          ∫ x in Metric.ball x₀ ρ₂, f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p ∂volume) / (α / 2) :=
        (le_div_iff₀' (half_pos hα0)).mpr hfinal
    _ = (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) *
          ∫ x in Metric.ball x₀ ρ₂, f x ^ (α - 1 + p) * ‖gradient η x‖ ^ p ∂volume := by
        rw [← hconst]; ring

/-- Subsolution Moser `L^{2p} → L^∞` estimate for `max (M - T_m(u)) 0` on balls `B(x₀, 2r) ⊆ Ω`.
-/
private theorem exists_subsolution_moser_const [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {m M : ℝ}, 0 < m → 0 < M →
            ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
              Metric.ball x₀ (2 * r) ⊆ Ω →
              ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)),
                ENNReal.ofReal (max (M - symmTruncEReal m (u y)) 0) ≤
                  ENNReal.ofReal C *
                    (⨍⁻ z in Metric.ball x₀ (2 * r),
                      ENNReal.ofReal (max (M - symmTruncEReal m (u z)) 0) ^ (2 * p) ∂volume) ^
                        (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ := sobolevGain N p
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  obtain ⟨c_η, hc_η, hcutoff⟩ := exists_smooth_radial_cutoff N
  obtain ⟨C_S, hC_S, hsob⟩ := sobolev_ball_mul_comp (N := N) hp1 hpN
  set n : ℕ := Nat.ceil p
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le hnp
    have : 1 < n := by exact_mod_cast this
    omega
  set C_cac : ℝ := 2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * (2 / p) ^ p
  set A₀ : ℝ := max 1 (2 ^ ((N : ℝ) / (κ * p)) * C_S * 2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * c_η)
  have hA₀1 : 1 ≤ A₀ := le_max_left 1 _
  set C_M : ℝ := (A₀ * 4) ^ (p * κ / ((2 * p) * (κ - 1))) *
    2 ^ (p * κ / ((2 * p) * (κ - 1) ^ 2))
  refine ⟨C_M, by positivity, ?_⟩
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol m M hm hM x₀ r hr hB2Ω
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal m (u x)
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (M - w x) 0
  set F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hf_m : Measurable f :=
    (measurable_const.sub ((continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas)).max
      measurable_const
  have hF_m : AEMeasurable F (volume.restrict (Metric.ball x₀ (2 * r))) :=
    (ENNReal.continuous_ofReal.measurable.comp hf_m).aemeasurable
  have hstep : ∀ {ρ₁ ρ₂ γ : ℝ}, (2 * r) / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 2 * r → 2 * p ≤ γ →
      (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * γ)) ≤
        ENNReal.ofReal ((A₀ * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / γ) :=
      fun {ρ₁ ρ₂ γ} hlo h12 hhi hγ ↦ by
    have hρ₁ : 0 < ρ₁ := by linarith
    have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
    have hγ0 : 0 < γ := by linarith
    have hB₂Ω : Metric.ball x₀ ρ₂ ⊆ Ω := (Metric.ball_subset_ball hhi).trans hB2Ω
    set q : ℝ := γ / p
    have hq2 : 2 ≤ q := (le_div_iff₀ hp0).mpr (by linarith)
    have hq1 : 1 < q := by linarith
    have hq0 : 0 < q := by linarith
    set α : ℝ := γ - p + 1
    have hα1 : 1 < α := by dsimp only [α]; linarith
    have hα0 : 0 < α := zero_lt_one.trans hα1
    have hq_div_α : q / α ≤ 2 / p := by
      dsimp only [q, α]
      rw [div_div, div_le_div_iff₀ (mul_pos hp0 hα0) hp0]
      nlinarith
    obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ := hcutoff x₀ hρ₁.le h12
    have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
    set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
    have hηn_cd : ContDiff ℝ 1 ηn := hη_cd.pow n
    have hn_ne : n ≠ 0 := by omega
    have hηn_supp : HasCompactSupport ηn := hasCompactSupport_pow_of_ne_zero hηc hn_ne
    have hηn_B : tsupport ηn ⊆ Metric.ball x₀ ρ₂ := (tsupport_pow_le hn_ne).trans hηB
    have hηn_Ω : tsupport ηn ⊆ Ω := hηn_B.trans hB₂Ω
    have hsob_q := hsob hΩ.measurableSet hρ₂ (hsol.gradTrunc_wdg m hm) hηn_cd hηn_supp hηn_B hηn_Ω
      (contDiff_subPosPow hM hq1) (by positivity) (abs_deriv_subPosPow_le hM hq1)
    have hcac := subsolution_caccioppoli hp1 hΩ hsol hm hM hα1 hB₂Ω hη_cd hηc hη01 hηB
    -- Relate `ball x₀ ρ₁` to `ball x₀ ρ₂` with `ηn = 1` on `ball x₀ ρ₁`.
    have hw_nn_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), 0 ≤ w x := by
      filter_upwards [ae_mono (Measure.restrict_mono hB₂Ω le_rfl) hsol.u_nonneg_vol] with x hx0
      cases hux : u x with
      | bot => rw [hux] at hx0; exact absurd hx0 (not_le.mpr (EReal.bot_lt_coe 0))
      | top => simp [w, hux, hm.le]
      | coe s =>
        rw [hux] at hx0
        simp only [w, hux, symmTruncEReal_coe, symmTrunc_def]
        exact (le_min hm.le (EReal.coe_nonneg.mp hx0)).trans (le_max_right _ _)
    have hκγ_eq : κ * γ = (κ * p) * q := by dsimp only [q]; field_simp [hp0.ne']
    have h1_le : (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume) ^
            (1 / (κ * p)) := by
      have havg_eq : ⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume =
          ⨍⁻ x in Metric.ball x₀ ρ₁, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume := by
        rw [setLAverage_eq, setLAverage_eq]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Metric.ball_subset_ball h12.le) le_rfl)
          hw_nn_ae, ae_restrict_mem measurableSet_ball] with x hw0 hx1
        have hη1 : ηn x = 1 := by
          simp only [ηn, hη_one x (Metric.ball_subset_closedBall hx1), one_pow]
        rw [hη1, one_mul, subPosPow_eq_of_nonneg hq1 hw0, Real.eNorm_eq_ofReal
          (Real.rpow_nonneg (le_max_right _ _) q),
          ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hq0.le, ← ENNReal.rpow_mul,
          hκγ_eq, mul_comm (κ * p) q]
      rw [havg_eq]
      have hmono := setLAverage_ball_mono_radius (x₀ := x₀) hρ₁ h12.le
        (fun x ↦ ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p))
      have hrat : (ρ₂ / ρ₁) ^ N ≤ (2 : ℝ) ^ N := by
        refine pow_le_pow_left₀ (by positivity) ?_ N
        rw [div_le_iff₀ hρ₁]; linarith
      calc (⨍⁻ x in Metric.ball x₀ ρ₁, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p))
          ≤ (ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) *
              ⨍⁻ x in Metric.ball x₀ ρ₂, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p)) := ENNReal.rpow_le_rpow hmono (by positivity)
        _ = ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p)) *
              (⨍⁻ x in Metric.ball x₀ ρ₂, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume) ^
                (1 / (κ * p)) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
              (⨍⁻ x in Metric.ball x₀ ρ₂, ‖ηn x * subPosPow M q (w x)‖ₑ ^ (κ * p) ∂volume) ^
                (1 / (κ * p)) := by
            refine mul_le_mul' ?_ le_rfl
            have hpow_l : ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p)) =
                ENNReal.ofReal (((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p))) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
            rw [hpow_l, ← Real.rpow_natCast (ρ₂ / ρ₁) N, ← Real.rpow_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (ρ₂ / ρ₁) ^ ((N : ℝ) * (1 / (κ * p)))
                ≤ 2 ^ ((N : ℝ) * (1 / (κ * p))) :=
                  Real.rpow_le_rpow (by positivity)
                    (by rw [div_le_iff₀ hρ₁]; linarith) (by positivity)
              _ = 2 ^ ((N : ℝ) / (κ * p)) := by rw [mul_one_div]
    -- Bound the gradient integral on `ball x₀ ρ₂` via `hcac`.
    have hgrad_le : ∫⁻ x in Metric.ball x₀ ρ₂,
        ‖Ω.indicator (fun x ↦ (ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x +
          subPosPow M q (w x) • gradient ηn x) x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
          ∫⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume := by
      have hpt_g : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)),
          ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
            subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ≤
          ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
            (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p))) := by
        filter_upwards [hw_nn_ae, ae_restrict_mem measurableSet_ball] with x hw0 hx2
        rw [indicator_of_mem (hB₂Ω hx2), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : ‖(ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x +
            subPosPow M q (w x) • gradient ηn x‖ ≤
            ‖(ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x‖ +
            ‖subPosPow M q (w x) • gradient ηn x‖ := norm_add_le _ _
        have h1 : ‖(ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x‖ ^ p ≤
            q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) := by
          have hd : |deriv (subPosPow M q) (w x)| = q * f x ^ (q - 1) := by
            rw [(hasDerivAt_subPosPow hM hq1 (w x)).deriv, subPosPowDeriv_eq_of_nonneg hq1 hw0,
              abs_neg, abs_of_nonneg (mul_nonneg hq0.le
                (Real.rpow_nonneg (show 0 ≤ f x from le_max_right _ _) _))]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hη01 x).1 n), hd,
            Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 n)
              (mul_nonneg hq0.le (Real.rpow_nonneg (le_max_right _ _) _))) (norm_nonneg _),
            Real.mul_rpow (pow_nonneg (hη01 x).1 n)
              (mul_nonneg hq0.le (Real.rpow_nonneg (le_max_right _ _) _)),
            Real.mul_rpow hq0.le (Real.rpow_nonneg (le_max_right _ _) _),
            ← Real.rpow_mul (le_max_right _ _)]
          have hexp : (q - 1) * p = α - 1 := by dsimp only [q, α]; field_simp [hp0.ne']; ring
          have hηnp : (ηn x) ^ p ≤ η x ^ n := by
            dsimp only [ηn]
            rcases eq_or_lt_of_le (pow_nonneg (hη01 x).1 n) with h0 | hpos
            · rw [← h0, Real.zero_rpow hp0.ne']
            · calc (η x ^ n) ^ p ≤ (η x ^ n) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos
                    (pow_le_one₀ (hη01 x).1 (hη01 x).2) hp1.le
                _ = η x ^ n := Real.rpow_one _
          rw [hexp]
          have hfac_nn : 0 ≤ q ^ p * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le p)
              (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (norm_nonneg _) p)
          calc (ηn x) ^ p * (q ^ p * f x ^ (α - 1)) * ‖gradTrunc m x‖ ^ p
              = (ηn x) ^ p * (q ^ p * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) := by ring
            _ ≤ η x ^ n * (q ^ p * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) :=
                mul_le_mul_of_nonneg_right hηnp hfac_nn
            _ = q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) := by ring
        have h2 : ‖subPosPow M q (w x) • gradient ηn x‖ ^ p ≤
            (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p) := by
          rw [subPosPow_eq_of_nonneg hq1 hw0, gradient_pow_apply hη_cd n x, smul_smul, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) q)
              (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))]
          have hle1 : η x ^ (n - 1) ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
          have hnorm_le : f x ^ q * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖ ≤
              (n : ℝ) * f x ^ q * ‖gradient η x‖ := by
            have : 0 ≤ f x ^ q * (n : ℝ) * ‖gradient η x‖ :=
              mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) q) (Nat.cast_nonneg n))
                (norm_nonneg _)
            nlinarith
          calc (f x ^ q * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖) ^ p
              ≤ ((n : ℝ) * f x ^ q * ‖gradient η x‖) ^ p :=
                Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) q)
                  (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))
                  (norm_nonneg _)) hnorm_le hp0.le
            _ = (n : ℝ) ^ p * (f x ^ q) ^ p * ‖gradient η x‖ ^ p := by
                rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg n)
                    (Real.rpow_nonneg (le_max_right _ _) q)) (norm_nonneg _),
                  Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg (le_max_right _ _) q)]
            _ = (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p) := by
                rw [← Real.rpow_mul (le_max_right _ _)]
                have hqp : q * p = γ := by dsimp only [q]; field_simp [hp0.ne']
                rw [hqp]; ring
        calc ‖(ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x +
                subPosPow M q (w x) • gradient ηn x‖ ^ p
            ≤ (‖(ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x‖ +
                ‖subPosPow M q (w x) • gradient ηn x‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
          _ ≤ 2 ^ p * (‖(ηn x * deriv (subPosPow M q) (w x)) • gradTrunc m x‖ ^ p +
                ‖subPosPow M q (w x) • gradient ηn x‖ ^ p) :=
              rpow_add_le_two_rpow hp0.le (norm_nonneg _) (norm_nonneg _)
          _ ≤ 2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
                (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p)) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg zero_le_two p)
      have hα_exp : α - 1 + p = γ := by dsimp only [α]; ring
      rw [hα_exp] at hcac
      -- Convert the real Caccioppoli bound to `ℝ≥0∞`.
      have hgw_int : IntegrableOn (fun x ↦ ‖gradTrunc m x‖ ^ p) (Metric.ball x₀ ρ₂) volume := by
        have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg m hm)).2.2.1
        have hi : IntegrableOn (fun x ↦ ‖gradTrunc m x‖ ^ p) Ω volume := by
          change Integrable _ (volume.restrict Ω)
          simpa [ENNReal.toReal_ofReal hp0.le] using
            hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        exact hi.mono_set hB₂Ω
      have hf_le_M : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ρ₂)), f x ≤ M :=
        hw_nn_ae.mono fun x hx ↦ max_le (by linarith) hM.le
      have hI1_int : IntegrableOn (fun x ↦ η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p)
          (Metric.ball x₀ ρ₂) volume := by
        have hmeas : AEStronglyMeasurable
            (fun x ↦ η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p)
            (volume.restrict (Metric.ball x₀ ρ₂)) :=
          (((hη_cd.continuous.pow n).measurable.mul (hf_m.pow_const (α - 1))).aestronglyMeasurable
            |>.restrict).mul hgw_int.aestronglyMeasurable
        refine (hgw_int.const_mul (M ^ (α - 1))).mono' hmeas ?_
        filter_upwards [hf_le_M] with x hfx
        have hnn : 0 ≤ η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p :=
          mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n) (Real.rpow_nonneg (le_max_right _ _) _))
            (Real.rpow_nonneg (norm_nonneg _) p)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p
            ≤ 1 * M ^ (α - 1) * ‖gradTrunc m x‖ ^ p :=
              mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
                (Real.rpow_le_rpow (le_max_right _ _) hfx (sub_pos.mpr hα1).le)
                (Real.rpow_nonneg (le_max_right _ _) _) zero_le_one)
                (Real.rpow_nonneg (norm_nonneg _) p)
          _ = M ^ (α - 1) * ‖gradTrunc m x‖ ^ p := by ring
      have hgη_cont : Continuous (gradient η) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv one_ne_zero)
      have hI2_int : IntegrableOn (fun x ↦ f x ^ γ * ‖gradient η x‖ ^ p)
          (Metric.ball x₀ ρ₂) volume := by
        have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ γ * ‖gradient η x‖ ^ p)
            (volume.restrict (Metric.ball x₀ ρ₂)) :=
          ((hf_m.pow_const γ).mul (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable
            |>.restrict
        refine (integrableOn_const (C := M ^ γ * (c_η / (ρ₂ - ρ₁)) ^ p)
          measure_ball_lt_top.ne).mono' hmeas ?_
        filter_upwards [hf_le_M] with x hfx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
          (Real.rpow_nonneg (norm_nonneg _) p))]
        exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hfx hγ0.le)
          (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
          (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hM.le _)
      have hFγ_int : IntegrableOn (fun x ↦ f x ^ γ) (Metric.ball x₀ ρ₂) volume := by
        refine (integrableOn_const (C := M ^ γ) measure_ball_lt_top.ne).mono'
          (hf_m.pow_const γ).aestronglyMeasurable.restrict ?_
        filter_upwards [hf_le_M] with x hfx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
        exact Real.rpow_le_rpow (le_max_right _ _) hfx hγ0.le
      have hI2_le : ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume ≤
          (c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono hI2_int (hFγ_int.const_mul _) fun x ↦ ?_
        rw [mul_comm ((c_η / (ρ₂ - ρ₁)) ^ p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
          (Real.rpow_nonneg (le_max_right _ _) γ)
      have hq_cac : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) ≤ C_cac := by
        have hqp_le : (q / α) ^ p ≤ (2 / p) ^ p := Real.rpow_le_rpow (by positivity) hq_div_α hp0.le
        rw [Real.div_rpow hq0.le hα0.le] at hqp_le
        dsimp only [C_cac]
        have hrew : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) =
            2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * (q ^ p / α ^ p) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hqp_le (by positivity)
      have hsum_real : ∫ x in Metric.ball x₀ ρ₂,
          2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
            (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p)) ∂volume ≤
          2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
            ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume := by
        rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
          integral_const_mul, integral_const_mul]
        have hI2_nn : 0 ≤ ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume :=
          integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (le_max_right _ _) γ)
            (Real.rpow_nonneg (norm_nonneg _) p)
        have h1 : q ^ p * ∫ x in Metric.ball x₀ ρ₂,
            η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume ≤
            C_cac * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume := by
          calc q ^ p * ∫ x in Metric.ball x₀ ρ₂,
                η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume
              ≤ q ^ p * ((2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p) *
                  ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume) :=
                mul_le_mul_of_nonneg_left hcac (by positivity)
            _ = (q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / α ^ p)) *
                  ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume := by ring
            _ ≤ C_cac * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume :=
                mul_le_mul_of_nonneg_right hq_cac hI2_nn
        calc 2 ^ p * (q ^ p * ∫ x in Metric.ball x₀ ρ₂,
                η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p ∂volume +
              (n : ℝ) ^ p * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume)
            ≤ 2 ^ p * (C_cac * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume +
              (n : ℝ) ^ p * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
          _ = 2 ^ p * (C_cac + (n : ℝ) ^ p) *
              ∫ x in Metric.ball x₀ ρ₂, f x ^ γ * ‖gradient η x‖ ^ p ∂volume := by ring
          _ ≤ 2 ^ p * (C_cac + (n : ℝ) ^ p) *
              ((c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume) :=
              mul_le_mul_of_nonneg_left hI2_le (by positivity)
          _ = 2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
              ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume := by ring
      have hsum_nn : ∀ x, 0 ≤ 2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
          (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p)) := fun x ↦
        mul_nonneg (Real.rpow_nonneg zero_le_two p)
          (add_nonneg
            (mul_nonneg (Real.rpow_nonneg hq0.le p)
              (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
                (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (norm_nonneg _) p)))
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
              (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) γ)
                (Real.rpow_nonneg (norm_nonneg _) p))))
      calc ∫⁻ x in Metric.ball x₀ ρ₂,
              ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
                subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ∂volume
          ≤ ∫⁻ x in Metric.ball x₀ ρ₂,
              ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
                (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p))) ∂volume :=
            lintegral_mono_ae hpt_g
        _ = ENNReal.ofReal (∫ x in Metric.ball x₀ ρ₂,
              2 ^ p * (q ^ p * (η x ^ n * f x ^ (α - 1) * ‖gradTrunc m x‖ ^ p) +
                (n : ℝ) ^ p * (f x ^ γ * ‖gradient η x‖ ^ p)) ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal
              (((hI1_int.const_mul _).add (hI2_int.const_mul _)).const_mul _)
              (Eventually.of_forall hsum_nn)).symm
        _ ≤ ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
              ∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume) := ENNReal.ofReal_le_ofReal hsum_real
        _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
              ENNReal.ofReal (∫ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
              ∫⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume := by
            congr 1
            rw [ofReal_integral_eq_lintegral_ofReal hFγ_int
              (Eventually.of_forall fun x ↦ Real.rpow_nonneg (le_max_right _ _) γ)]
            refine lintegral_congr fun x ↦ ?_
            exact (ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hγ0.le).symm
    -- Combine Sobolev + gradient bound and raise to `1 / q = p / γ`.
    have havg_grad : (⨍⁻ x in Metric.ball x₀ ρ₂,
        ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
          subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
        ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
      have h1 : ⨍⁻ x in Metric.ball x₀ ρ₂,
          ‖Ω.indicator (fun y ↦ (ηn y * deriv (subPosPow M q) (w y)) • gradTrunc m y +
            subPosPow M q (w y) • gradient ηn y) x‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
            ⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          mul_left_comm]
        exact mul_le_mul' le_rfl hgrad_le
      calc _ ≤ (ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
              ⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) ^ (1 / p) *
              (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
              (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_nonneg
              (show 0 ≤ 2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p by positivity)
              (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul (div_nonneg hc_η.le (sub_pos.mpr h12).le),
              mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
    have hcomb : (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal (A₀ * (ρ₂ / (ρ₂ - ρ₁))) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
      calc (⨍⁻ x in Metric.ball x₀ ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * p))
          ≤ ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p))) *
              (ENNReal.ofReal (C_S * ρ₂) *
                (ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
                  (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p))) :=
            h1_le.trans (mul_le_mul' le_rfl (hsob_q.trans (mul_le_mul' le_rfl havg_grad)))
        _ = ENNReal.ofReal (2 ^ ((N : ℝ) / (κ * p)) * C_S * 2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) *
              c_η * (ρ₂ / (ρ₂ - ρ₁))) *
              (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
        _ ≤ ENNReal.ofReal (A₀ * (ρ₂ / (ρ₂ - ρ₁))) *
              (⨍⁻ x in Metric.ball x₀ ρ₂, F x ^ γ ∂volume) ^ (1 / p) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (le_max_right 1 _) (div_nonneg hρ₂.le (sub_pos.mpr h12).le))) le_rfl
    have hpow := ENNReal.rpow_le_rpow hcomb (show 0 ≤ p / γ by positivity)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ A₀ * (ρ₂ / (ρ₂ - ρ₁)) by positivity)
        (by positivity)] at hpow
    have he1 : 1 / (κ * p) * (p / γ) = 1 / (κ * γ) := by field_simp [hp0.ne', hκ0.ne', hγ0.ne']
    have he2 : 1 / p * (p / γ) = 1 / γ := by field_simp [hp0.ne', hγ0.ne']
    rwa [he1, he2] at hpow
  have hmoser := moser_iteration hκ1 hp0 (by positivity : 0 < 2 * p) hA₀1
    (by positivity : 0 < 2 * r) hF_m hstep
  have hr_eq : 2 * r / 2 = r := by ring
  rw [hr_eq] at hmoser
  exact hmoser

/-- **Essential lower semicontinuous representative identity** of Kilpeläinen–Malý /
Phuc–Verbitsky potential theory: for `1 < p ≤ N`, every clean nonnegative renormalized
`p`-Laplace solution `u` on an open set `Ω ⊆ ℝ^N` agrees a.e. on `Ω` with
`essLiminfOn Ω u`. -/
theorem ae_eq_essLiminfOn_of_cleanRenormalizedSol [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos) :
    u =ᵐ[volume.restrict Ω] essLiminfOn Ω u := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨C_sub, hC_sub, hmoser⟩ := exists_subsolution_moser_const (N := N) hp1 hpN
  have hge : ∀ᵐ x ∂(volume.restrict Ω), essLiminfOn Ω u x ≤ u x := essLiminfOn_ae_le hΩ
  have htrunc_le : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict Ω),
      (symmTruncEReal ((k : ℝ) + 1) (u x) : EReal) ≤ essLiminfOn Ω u x := fun k ↦ by
    set m : ℝ := (k : ℝ) + 1
    have hm : 0 < m := by positivity
    set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal m (u x)
    have hw_loc : LocallyIntegrable w volume := by
      have hw_m : Measurable w := (continuous_symmTruncEReal hm.le).measurable.comp hsol.u_meas
      refine locallyIntegrable_iff.mpr fun K hK ↦
        (integrableOn_const (C := m) hK.measure_lt_top.ne).mono'
          hw_m.aestronglyMeasurable.restrict (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_symmTruncEReal_le hm.le _
    have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hw_loc 1
    filter_upwards [ae_restrict_of_ae hleb, hsol.u_nonneg_vol,
      ae_restrict_mem hΩ.measurableSet] with x hx_leb hx0 hxΩ
    have hwx_nn : 0 ≤ w x := by
      cases hux : u x with
      | bot => rw [hux] at hx0; exact absurd hx0 (not_le.mpr (EReal.bot_lt_coe 0))
      | top => simp [w, hux, hm.le]
      | coe s =>
        rw [hux] at hx0
        simp only [w, hux, symmTruncEReal_coe, symmTrunc_def]
        exact (le_min hm.le (EReal.coe_nonneg.mp hx0)).trans (le_max_right _ _)
    rcases eq_or_lt_of_le hwx_nn with h0 | hM
    · change (w x : EReal) ≤ essLiminfOn Ω u x
      rw [← h0]; exact essLiminfOn_nonneg_of_ae hsol.u_nonneg_vol x
    · set M : ℝ := w x
      -- Show `((M - ε : ℝ) : EReal) ≤ essLiminfOn Ω u x` for all `ε > 0`.
      have hle_sub : ∀ ε : ℝ, 0 < ε → ((M - ε : ℝ) : EReal) ≤ essLiminfOn Ω u x := fun ε hε ↦ by
        obtain ⟨R₀, hR₀, hBR₀⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
        set δ : ℕ → ℝ := fun j ↦ 2 * ((j : ℝ) + 1)⁻¹
        have hδ_tend : Tendsto δ atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun j ↦ by simp only [mem_Ioi, δ]; positivity⟩
          have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [δ] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
        have havg_tend : Tendsto (fun j : ℕ ↦ ⨍ y in Metric.closedBall x (δ j), ‖w y - M‖ ∂volume)
            atTop (𝓝 0) :=
          hx_leb (fun _ ↦ x) δ hδ_tend (Eventually.of_forall fun j ↦ by
            simp only [Metric.mem_closedBall, dist_self, one_mul]; dsimp only [δ]; positivity)
        have hsmall : Tendsto (fun j : ℕ ↦ C_sub * (M ^ (2 * p - 1) * (2 : ℝ) ^ N *
            ⨍ y in Metric.closedBall x (δ j), ‖w y - M‖ ∂volume) ^ (1 / (2 * p)))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun j : ℕ ↦ M ^ (2 * p - 1) * (2 : ℝ) ^ N *
              ⨍ y in Metric.closedBall x (δ j), ‖w y - M‖ ∂volume) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul havg_tend
          have h2 : Tendsto (fun j : ℕ ↦ (M ^ (2 * p - 1) * (2 : ℝ) ^ N *
              ⨍ y in Metric.closedBall x (δ j), ‖w y - M‖ ∂volume) ^ (1 / (2 * p)))
              atTop (𝓝 0) := by
            have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (2 * p))).continuousAt
              (x := (0 : ℝ)).tendsto
            rw [Real.zero_rpow (by positivity)] at hc
            simpa [Function.comp_def] using hc.comp h1
          simpa using tendsto_const_nhds.mul h2
        have hrad_tend : Tendsto δ atTop (𝓝 0) := hδ_tend.mono_right nhdsWithin_le_nhds
        obtain ⟨j, hj_rad, hj_sm⟩ := ((hrad_tend.eventually (gt_mem_nhds hR₀)).and
          (hsmall.eventually (gt_mem_nhds hε))).exists
        set r : ℝ := ((j : ℝ) + 1)⁻¹
        have hr : 0 < r := by positivity
        have h2r_eq : 2 * r = δ j := rfl
        have hB2Ω : Metric.ball x (2 * r) ⊆ Ω := (Metric.ball_subset_ball hj_rad.le).trans hBR₀
        have hmos := hmoser hΩ hsol hm hM hr hB2Ω
        -- Bound `L^{2p}` average on `ball x (2 * r)` by `L^1` average on `closedBall x (2 * r)`.
        have hl1_le : ⨍⁻ z in Metric.ball x (2 * r),
            ENNReal.ofReal (max (M - w z) 0) ^ (2 * p) ∂volume ≤
            ENNReal.ofReal (M ^ (2 * p - 1) * (2 : ℝ) ^ N *
              ⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume) := by
          have hpt_l1 : ∀ᵐ z ∂(volume.restrict (Metric.ball x (2 * r))),
              ENNReal.ofReal (max (M - w z) 0) ^ (2 * p) ≤
                ENNReal.ofReal (M ^ (2 * p - 1) * ‖w z - M‖) := by
            filter_upwards [ae_mono (Measure.restrict_mono hB2Ω le_rfl) hsol.u_nonneg_vol]
              with z hz0
            have hwz_nn : 0 ≤ w z := by
              cases huz : u z with
              | bot => rw [huz] at hz0; exact absurd hz0 (not_le.mpr (EReal.bot_lt_coe 0))
              | top => simp [w, huz, hm.le]
              | coe s =>
                rw [huz] at hz0
                simp only [w, huz, symmTruncEReal_coe, symmTrunc_def]
                exact (le_min hm.le (EReal.coe_nonneg.mp hz0)).trans (le_max_right _ _)
            rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right (M - w z) 0) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hleM : max (M - w z) 0 ≤ M := max_le (by linarith) hM.le
            have hleN : max (M - w z) 0 ≤ ‖w z - M‖ := by
              rw [Real.norm_eq_abs]
              exact max_le (by linarith [neg_le_abs (w z - M)]) (abs_nonneg _)
            calc max (M - w z) 0 ^ (2 * p)
                = max (M - w z) 0 ^ (2 * p - 1) * max (M - w z) 0 := by
                  rcases eq_or_lt_of_le (le_max_right (M - w z) 0) with h0 | hpos
                  · rw [← h0, Real.zero_rpow (by positivity), mul_zero]
                  · rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
              _ ≤ M ^ (2 * p - 1) * ‖w z - M‖ :=
                  mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hleM (by linarith))
                    hleN (le_max_right _ _) (by positivity)
          have hvol_le : volume (Metric.closedBall x (δ j)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball x (2 * r)) := by
            have hsub : Metric.closedBall x (δ j) ⊆ Metric.ball x (2 * (2 * r)) :=
              Metric.closedBall_subset_ball (by dsimp only [δ, r]; linarith)
            calc volume (Metric.closedBall x (δ j))
                ≤ volume (Metric.ball x (2 * (2 * r))) := measure_mono hsub
              _ = ENNReal.ofReal ((2 * (2 * r)) ^ N) *
                    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
                  volume_ball_eq_ofReal_pow x (by positivity)
              _ = ENNReal.ofReal ((2 : ℝ) ^ N) *
                    (ENNReal.ofReal ((2 * r) ^ N) *
                      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
                  rw [mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
              _ = ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball x (2 * r)) := by
                  rw [volume_ball_eq_ofReal_pow x (by positivity)]
          have hint_cb : IntegrableOn (fun z ↦ ‖w z - M‖) (Metric.closedBall x (δ j)) volume :=
            ((hw_loc.integrableOn_isCompact (isCompact_closedBall x (δ j))).sub
              (integrableOn_const measure_closedBall_lt_top.ne)).norm
          have hlin_le : ∫⁻ z in Metric.ball x (2 * r), ENNReal.ofReal (max (M - w z) 0) ^ (2 * p)
              ∂volume ≤ ENNReal.ofReal (M ^ (2 * p - 1)) *
                ∫⁻ z in Metric.closedBall x (δ j), ENNReal.ofReal ‖w z - M‖ ∂volume := by
            calc ∫⁻ z in Metric.ball x (2 * r),
                    ENNReal.ofReal (max (M - w z) 0) ^ (2 * p) ∂volume
                ≤ ∫⁻ z in Metric.ball x (2 * r),
                    ENNReal.ofReal (M ^ (2 * p - 1) * ‖w z - M‖) ∂volume :=
                  lintegral_mono_ae hpt_l1
              _ = ENNReal.ofReal (M ^ (2 * p - 1)) *
                    ∫⁻ z in Metric.ball x (2 * r), ENNReal.ofReal ‖w z - M‖ ∂volume := by
                  simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
                  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
              _ ≤ ENNReal.ofReal (M ^ (2 * p - 1)) *
                    ∫⁻ z in Metric.closedBall x (δ j), ENNReal.ofReal ‖w z - M‖ ∂volume :=
                  mul_le_mul' le_rfl (lintegral_mono_set Metric.ball_subset_closedBall)
          have havg_cb : ∫⁻ z in Metric.closedBall x (δ j), ENNReal.ofReal ‖w z - M‖ ∂volume =
              volume (Metric.closedBall x (δ j)) *
                ENNReal.ofReal (⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_cb
                (Eventually.of_forall fun _ ↦ norm_nonneg _),
              setAverage_eq, smul_eq_mul, Measure.real,
              ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
              ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos
                (measure_closedBall_pos volume x (by dsimp only [δ]; positivity)).ne'
                measure_closedBall_lt_top.ne),
              ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, ← mul_assoc,
              ENNReal.mul_inv_cancel (measure_closedBall_pos volume x
                (by dsimp only [δ]; positivity)).ne' measure_closedBall_lt_top.ne, one_mul]
          rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume x (by positivity)).ne'
            measure_ball_lt_top.ne]
          calc ∫⁻ z in Metric.ball x (2 * r), ENNReal.ofReal (max (M - w z) 0) ^ (2 * p) ∂volume
              ≤ ENNReal.ofReal (M ^ (2 * p - 1)) * (volume (Metric.closedBall x (δ j)) *
                  ENNReal.ofReal (⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume)) :=
                hlin_le.trans (by rw [havg_cb])
            _ ≤ ENNReal.ofReal (M ^ (2 * p - 1)) *
                  ((ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball x (2 * r))) *
                    ENNReal.ofReal (⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume)) :=
                mul_le_mul' le_rfl (mul_le_mul' hvol_le le_rfl)
            _ = ENNReal.ofReal (M ^ (2 * p - 1) * (2 : ℝ) ^ N *
                  ⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume) *
                  volume (Metric.ball x (2 * r)) := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
        rw [essLiminfOn_def]
        refine le_sSup ⟨r, hr, ?_⟩
        have hB1Ω : Metric.ball x r ∩ Ω = Metric.ball x r :=
          inter_eq_left.mpr ((Metric.ball_subset_ball (by linarith)).trans hB2Ω)
        rw [hB1Ω]
        filter_upwards [hmos, ae_mono (Measure.restrict_mono
          ((Metric.ball_subset_ball (by linarith)).trans hB2Ω) le_rfl) hsol.u_nonneg_vol]
          with y hy hy0
        have havg_nn : 0 ≤ ⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume := by
          rw [setAverage_eq, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
            (integral_nonneg fun _ ↦ norm_nonneg _)
        have hy_le : ENNReal.ofReal (max (M - w y) 0) ≤ ENNReal.ofReal ε := by
          calc ENNReal.ofReal (max (M - w y) 0)
              ≤ ENNReal.ofReal C_sub * (ENNReal.ofReal (M ^ (2 * p - 1) * (2 : ℝ) ^ N *
                  ⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume)) ^ (1 / (2 * p)) :=
                hy.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hl1_le (by positivity)))
            _ = ENNReal.ofReal (C_sub * (M ^ (2 * p - 1) * (2 : ℝ) ^ N *
                  ⨍ z in Metric.closedBall x (δ j), ‖w z - M‖ ∂volume) ^ (1 / (2 * p))) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul hC_sub.le]
            _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hj_sm.le
        have hMw : M - w y ≤ ε := by
          have h1 := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hy_le
          linarith [le_max_left (M - w y) 0]
        have hwy_le_u : (w y : EReal) ≤ u y := by
          cases huy : u y with
          | bot => rw [huy] at hy0; exact absurd hy0 (not_le.mpr (EReal.bot_lt_coe 0))
          | top => exact le_top
          | coe s =>
            rw [huy] at hy0
            have hs : 0 ≤ s := EReal.coe_nonneg.mp hy0
            simp only [w, huy, symmTruncEReal_coe, symmTrunc_def, EReal.coe_le_coe_iff]
            exact max_le (by linarith) (min_le_right m s)
        exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hwy_le_u
      -- Let `ε → 0⁺`.
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      cases a with
      | bot => exact bot_le
      | top => exact absurd ha (not_lt_of_ge le_top)
      | coe s =>
        have hs : s < M := EReal.coe_lt_coe_iff.mp ha
        have h1 := hle_sub (M - s) (sub_pos.mpr hs)
        simpa using h1
  have hle : ∀ᵐ x ∂(volume.restrict Ω), u x ≤ essLiminfOn Ω u x := by
    filter_upwards [hsol.u_fin_vol, hsol.u_nonneg_vol, ae_all_iff.mpr htrunc_le] with
      x hfin hnn hall
    cases hux : u x with
    | bot => exact absurd hux hfin.1
    | top => exact absurd hux hfin.2
    | coe s =>
      rw [hux] at hnn
      have hs0 : 0 ≤ s := EReal.coe_nonneg.mp hnn
      obtain ⟨k, hk⟩ := exists_nat_gt s
      have hsymm : symmTruncEReal ((k : ℝ) + 1) (u x) = s := by
        rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
          max_eq_right (by linarith)]
      have h1 := hall k
      rwa [hsymm] at h1
  filter_upwards [hle, hge] with x h1 h2
  exact le_antisymm h1 h2

end EssLiminfAE

end TauCeti.PDE
