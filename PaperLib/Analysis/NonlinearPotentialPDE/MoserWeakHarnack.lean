/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.LogCrossoverMoser

/-!
# Small-Ball Weak Harnack Inequality via Fixed-Step Positive Moser Iteration

This module completes the small-ball weak Harnack inequality for clean nonnegative renormalized
`p`-Laplace solutions (`1 < p ≤ N`) by combining fixed-step positive Moser iteration with the
logarithmic John–Nirenberg crossover and negative Moser iteration from `LogCrossoverMoser`.

## Main declarations

* `TauCeti.PDE.exists_posMoser_step_const`: single positive Moser `L^γ → L^{κ γ}` gain step for
  `symmTruncEReal k (u x) - a + ε` at any exponent `0 < γ ≤ p - 1 - wolffBeta N p`.
* `TauCeti.PDE.exists_posMoser_iter_const`: fixed-step (`m + 1` iterations) positive Moser
  estimate from `L^{q₀}` on `B(y, 4 ρ)` to `L^{wolffExp N p}` on `B(y, 2 ρ)`.
* `TauCeti.PDE.exists_smallBall_weakHarnack`: small-ball weak Harnack inequality on
  `B(y, 16 √N ρ) ⊆ Ω`, obtained by combining `exists_log_crossover_const`, `exists_negMoser_const`,
  and `exists_posMoser_iter_const` and passing to the limit `ε → 0⁺` and `k → ∞`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 5. Fixed-Step Positive Moser `L^{q₀} → L^{q_*}` Iteration -/

section PositiveMoser

variable {N : ℕ}

/-- Single positive Moser gain step for `1 < p ≤ N`: there exists `C_pos(N, p) > 0` such that
for any clean nonnegative renormalized `p`-Laplace solution `u` on an open set `Ω`, concentric
balls `Metric.ball y ρ₁ ⊂ Metric.ball y ρ₂ ⊆ Ω` (`0 < ρ₁ < ρ₂`), parameters `0 ≤ a < k`, `0 < ε`,
and exponent `0 < γ ≤ p - 1 - wolffBeta N p` with `(a : EReal) ≤ u` a.e. on `Metric.ball y ρ₂`,
the `L^{κ γ}` average of `symmTruncEReal k (u x) - a + ε` on `Metric.ball y ρ₁`
(`κ = sobolevGain N p`) is bounded by the `L^γ` average on `Metric.ball y ρ₂` with explicit
radius factor. -/
theorem exists_posMoser_step_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {y : EuclideanSpace ℝ (Fin N)} {ρ₁ ρ₂ a k ε γ : ℝ},
            0 < ρ₁ → ρ₁ < ρ₂ → 0 ≤ a → a < k → 0 < ε →
            0 < γ → γ ≤ p - 1 - wolffBeta N p →
            Metric.ball y ρ₂ ⊆ Ω →
            (∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)), (a : EReal) ≤ u x) →
            (⨍⁻ x in Metric.ball y ρ₁,
                ENNReal.ofReal (symmTruncEReal k (u x) - a + ε) ^
                  (sobolevGain N p * γ) ∂volume) ^ (1 / (sobolevGain N p * γ)) ≤
              ENNReal.ofReal ((C_pos * (ρ₂ / ρ₁) ^ ((N : ℝ) / (sobolevGain N p * p)) *
                (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
                (⨍⁻ x in Metric.ball y ρ₂,
                  ENNReal.ofReal (symmTruncEReal k (u x) - a + ε) ^ γ ∂volume) ^ (1 / γ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ : ℝ := sobolevGain N p
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  set β_star : ℝ := wolffBeta N p
  have hβ_pos : 0 < β_star := wolffBeta_pos hp1 hpN
  obtain ⟨c_η, hc_η, hcut⟩ := exists_smooth_radial_cutoff N
  obtain ⟨C_S, hC_S, hsob⟩ := sobolev_ball_mul_comp (N := N) hp1 hpN
  set n : ℕ := Nat.ceil p
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le hnp
    have : 1 < n := by exact_mod_cast this
    omega
  set C_cac : ℝ := 2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * ((p - 1) / (p * β_star)) ^ p
  have hC_cac_nn : 0 ≤ C_cac := by dsimp only [C_cac]; have := sub_pos.mpr hp1; positivity
  set C_pos : ℝ := C_S * 2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * c_η
  refine ⟨C_pos, by dsimp only [C_pos]; positivity, ?_⟩
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol y ρ₁ ρ₂ a k ε γ
    hρ₁ h12 ha hak hε hγ0 hγ_hi hB₂Ω ha_2
  have hk0 : 0 < k := ha.trans_lt hak
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h12
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x - a + ε
  set V : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (v x)
  have hv_m : Measurable v :=
    (((continuous_symmTruncEReal hk0.le).measurable.comp hsol.u_meas).sub measurable_const).add
      measurable_const
  have hv_ae_2 := ae_bounds_trunc_sub_add (ε := ε) ha hak ha_2
  set q : ℝ := γ / p
  have hq0 : 0 < q := div_pos hγ0 hp0
  set β : ℝ := p - 1 - γ
  have hβ_ge : β_star ≤ β := by dsimp only [β]; linarith
  have hβ0 : 0 < β := hβ_pos.trans_le hβ_ge
  have hq_div_β : q / β ≤ (p - 1) / (p * β_star) := by
    dsimp only [q]
    rw [div_div]
    have hγ_le : γ ≤ p - 1 := by linarith
    exact div_le_div₀ (sub_pos.mpr hp1).le hγ_le (by positivity)
      (mul_le_mul_of_nonneg_left hβ_ge hp0.le)
  obtain ⟨η, hη_sm, hηc, hη01, hη_one, hηB, hη_grad⟩ := hcut y hρ₁.le h12
  have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_cd : ContDiff ℝ 1 ηn := hη_cd.pow n
  have hn_ne : n ≠ 0 := by omega
  have hηn_supp : HasCompactSupport ηn := hasCompactSupport_pow_of_ne_zero hηc hn_ne
  have hηn_B : tsupport ηn ⊆ Metric.ball y ρ₂ := (tsupport_pow_le hn_ne).trans hηB
  have hcac := negPow_caccioppoli hp1 hΩ hsol ha hak hε hβ0 hB₂Ω ha_2 hη_cd hηc hη01 hηB
  have hL_nn : 0 ≤ q * max (ε ^ (q - 1)) ((k - a + ε) ^ (q - 1)) :=
    mul_nonneg hq0.le ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))
  have hsob_q := hsob hΩ.measurableSet hρ₂ (hsol.gradTrunc_wdg k hk0) hηn_cd hηn_supp hηn_B
    (hηn_B.trans hB₂Ω) (contDiff_posPowClamp (a := a) (k := k) (ε := ε) (γ := q) hak hε)
    hL_nn (abs_deriv_posPowClamp_le hak hε hq0)
  have hκγ_eq : κ * γ = (κ * p) * q := by dsimp only [q]; field_simp [hp0.ne']
  have h1_le : (⨍⁻ x in Metric.ball y ρ₁, V x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
      ENNReal.ofReal ((ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p))) *
        (⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
          (1 / (κ * p)) := by
    have havg_eq : ⨍⁻ x in Metric.ball y ρ₁, V x ^ (κ * γ) ∂volume =
        ⨍⁻ x in Metric.ball y ρ₁, ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p) ∂volume := by
      rw [setLAverage_eq, setLAverage_eq]; congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Metric.ball_subset_ball h12.le) le_rfl)
        hv_ae_2, ae_restrict_mem measurableSet_ball] with x hxb hx1
      have hη1 : ηn x = 1 := by
        simp only [ηn, hη_one x (Metric.ball_subset_closedBall hx1), one_pow]
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      rw [hη1, one_mul, posPowClamp_eq_of_mem hxb.1 hxb.2.1,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hv_pos.le _),
        ← ENNReal.ofReal_rpow_of_pos hv_pos, ← ENNReal.rpow_mul,
        hκγ_eq, mul_comm (κ * p) q]
    rw [havg_eq]
    have hmono := setLAverage_ball_mono_radius (x₀ := y) hρ₁ h12.le
      (fun x ↦ ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p))
    calc (⨍⁻ x in Metric.ball y ρ₁, ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
            (1 / (κ * p))
        ≤ (ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) *
            ⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
            (1 / (κ * p)) := ENNReal.rpow_le_rpow hmono (by positivity)
      _ = ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) ^ (1 / (κ * p)) *
            (⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p)) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal ((ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p))) *
            (⨍⁻ x in Metric.ball y ρ₂, ‖ηn x * posPowClamp a k ε q (w x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p)) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (ρ₂ / ρ₁) ^ N by positivity)
            (by positivity), ← Real.rpow_natCast (ρ₂ / ρ₁) N, ← Real.rpow_mul (by positivity),
            mul_one_div]
  have hgrad_le : ∫⁻ x in Metric.ball y ρ₂,
      ‖Ω.indicator (fun x ↦ (ηn x * deriv (posPowClamp a k ε q) (w x)) • gradTrunc k x +
        posPowClamp a k ε q (w x) • gradient ηn x) x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
        ∫⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume := by
    have hpt_g : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        ‖Ω.indicator (fun z ↦ (ηn z * deriv (posPowClamp a k ε q) (w z)) • gradTrunc k z +
          posPowClamp a k ε q (w z) • gradient ηn z) x‖ₑ ^ p ≤
        ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
          (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p))) := by
      filter_upwards [hv_ae_2, ae_restrict_mem measurableSet_ball] with x hxb hx2
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      rw [indicator_of_mem (hB₂Ω hx2), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri := norm_add_le
        ((ηn x * deriv (posPowClamp a k ε q) (w x)) • gradTrunc k x)
        (posPowClamp a k ε q (w x) • gradient ηn x)
      have h1 : ‖(ηn x * deriv (posPowClamp a k ε q) (w x)) • gradTrunc k x‖ ^ p ≤
          q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) := by
        have hd : |deriv (posPowClamp a k ε q) (w x)| = q * v x ^ (q - 1) := by
          rw [deriv_posPowClamp_eq_of_mem hak hε hxb.1 hxb.2.1,
            abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _))]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hη01 x).1 n), hd,
          Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 n)
            (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _))) (norm_nonneg _),
          Real.mul_rpow (pow_nonneg (hη01 x).1 n)
            (mul_nonneg hq0.le (Real.rpow_nonneg hv_pos.le _)),
          Real.mul_rpow hq0.le (Real.rpow_nonneg hv_pos.le _), ← Real.rpow_mul hv_pos.le]
        have hexp : (q - 1) * p = -β - 1 := by dsimp only [q, β]; field_simp [hp0.ne']; ring
        have hηnp : (ηn x) ^ p ≤ η x ^ n := by
          dsimp only [ηn]
          rcases eq_or_lt_of_le (pow_nonneg (hη01 x).1 n) with h0 | hpos
          · rw [← h0, Real.zero_rpow hp0.ne']
          · calc (η x ^ n) ^ p ≤ (η x ^ n) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hpos
                  (pow_le_one₀ (hη01 x).1 (hη01 x).2) hp1.le
              _ = η x ^ n := Real.rpow_one _
        rw [hexp]
        have hfac_nn : 0 ≤ q ^ p * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le p) (Real.rpow_nonneg hv_pos.le _))
            (Real.rpow_nonneg (norm_nonneg _) p)
        calc (ηn x) ^ p * (q ^ p * v x ^ (-β - 1)) * ‖gradTrunc k x‖ ^ p
            = (ηn x) ^ p * (q ^ p * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) := by ring
          _ ≤ η x ^ n * (q ^ p * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) :=
              mul_le_mul_of_nonneg_right hηnp hfac_nn
          _ = q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) := by ring
      have h2 : ‖posPowClamp a k ε q (w x) • gradient ηn x‖ ^ p ≤
          (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p) := by
        rw [posPowClamp_eq_of_mem hxb.1 hxb.2.1, gradient_pow_apply hη_cd n x, smul_smul, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
            (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))]
        have hle1 : η x ^ (n - 1) ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
        have hnorm_le : v x ^ q * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖ ≤
            (n : ℝ) * v x ^ q * ‖gradient η x‖ := by
          have : 0 ≤ v x ^ q * (n : ℝ) * ‖gradient η x‖ :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (Nat.cast_nonneg n))
              (norm_nonneg _)
          nlinarith
        calc (v x ^ q * ((n : ℝ) * η x ^ (n - 1)) * ‖gradient η x‖) ^ p
            ≤ ((n : ℝ) * v x ^ q * ‖gradient η x‖) ^ p :=
              Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
                (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη01 x).1 (n - 1))))
                (norm_nonneg _)) hnorm_le hp0.le
          _ = (n : ℝ) ^ p * (v x ^ q) ^ p * ‖gradient η x‖ ^ p := by
              rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hv_pos.le _))
                  (norm_nonneg _),
                Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hv_pos.le _)]
          _ = (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p) := by
              rw [← Real.rpow_mul hv_pos.le]
              have hqp : q * p = γ := by dsimp only [q]; field_simp [hp0.ne']
              rw [hqp]; ring
      calc ‖(ηn x * deriv (posPowClamp a k ε q) (w x)) • gradTrunc k x +
              posPowClamp a k ε q (w x) • gradient ηn x‖ ^ p
          ≤ (‖(ηn x * deriv (posPowClamp a k ε q) (w x)) • gradTrunc k x‖ +
              ‖posPowClamp a k ε q (w x) • gradient ηn x‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
        _ ≤ 2 ^ p * (‖(ηn x * deriv (posPowClamp a k ε q) (w x)) • gradTrunc k x‖ ^ p +
              ‖posPowClamp a k ε q (w x) • gradient ηn x‖ ^ p) :=
            rpow_add_le_two_rpow hp0.le (norm_nonneg _) (norm_nonneg _)
        _ ≤ 2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
              (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg zero_le_two p)
    have hβ_exp : p - 1 - β = γ := by dsimp only [β]; ring
    rw [hβ_exp] at hcac
    have hgw_int : IntegrableOn (fun x ↦ ‖gradTrunc k x‖ ^ p) (Metric.ball y ρ₂) volume := by
      have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg k hk0)).2.2.1
      have hi : IntegrableOn (fun x ↦ ‖gradTrunc k x‖ ^ p) Ω volume := by
        change Integrable _ (volume.restrict Ω)
        simpa [ENNReal.toReal_ofReal hp0.le] using
          hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      exact hi.mono_set hB₂Ω
    have hI1_int : IntegrableOn (fun x ↦ η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p)
        (Metric.ball y ρ₂) volume := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p)
          (volume.restrict (Metric.ball y ρ₂)) :=
        (((hη_cd.continuous.pow n).measurable.mul (hv_m.pow_const _)).aestronglyMeasurable
          |>.restrict)
          |>.mul hgw_int.aestronglyMeasurable
      refine (hgw_int.const_mul (ε ^ (-β - 1))).mono' hmeas ?_
      filter_upwards [hv_ae_2] with x hxb
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
        (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) p))]
      calc η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p
          ≤ 1 * ε ^ (-β - 1) * ‖gradTrunc k x‖ ^ p :=
            mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
              (Real.rpow_le_rpow_of_nonpos hε hxb.2.2.1 (by linarith))
              (Real.rpow_nonneg hv_pos.le _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
        _ = ε ^ (-β - 1) * ‖gradTrunc k x‖ ^ p := by ring
    have hgη_cont : Continuous (gradient η) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv one_ne_zero)
    have hI2_int : IntegrableOn (fun x ↦ v x ^ γ * ‖gradient η x‖ ^ p)
        (Metric.ball y ρ₂) volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦ v x ^ γ * ‖gradient η x‖ ^ p)
          (volume.restrict (Metric.ball y ρ₂)) :=
        ((hv_m.pow_const γ).mul (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable
          |>.restrict
      refine (integrableOn_const (C := (k - a + ε) ^ γ * (c_η / (ρ₂ - ρ₁)) ^ p)
        measure_ball_lt_top.ne).mono' hmeas ?_
      filter_upwards [hv_ae_2] with x hxb
      have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
        (Real.rpow_nonneg (norm_nonneg _) p))]
      exact mul_le_mul (Real.rpow_le_rpow hv_pos.le hxb.2.2.2 hγ0.le)
        (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
        (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (by linarith) _)
    have hV_int : IntegrableOn (fun x ↦ v x ^ γ) (Metric.ball y ρ₂) volume := by
      refine (integrableOn_const (C := (k - a + ε) ^ γ) measure_ball_lt_top.ne).mono'
        (hv_m.pow_const γ).aestronglyMeasurable.restrict ?_
      filter_upwards [hv_ae_2] with x hxb
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)]
      exact Real.rpow_le_rpow (hε.le.trans hxb.2.2.1) hxb.2.2.2 hγ0.le
    have hI2_le : ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume ≤
        (c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ γ ∂volume := by
      rw [← integral_const_mul]
      refine integral_mono_ae hI2_int (hV_int.const_mul _) ?_
      filter_upwards [hv_ae_2] with x hxb
      rw [mul_comm ((c_η / (ρ₂ - ρ₁)) ^ p)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le)
        (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
    have hq_cac : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) ≤ C_cac := by
      have hqp_le : (q / β) ^ p ≤ ((p - 1) / (p * β_star)) ^ p :=
        Real.rpow_le_rpow (by positivity) hq_div_β hp0.le
      rw [Real.div_rpow hq0.le hβ0.le] at hqp_le
      dsimp only [C_cac]
      have hrew : q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) =
          2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p * (q ^ p / β ^ p) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hqp_le (by have := sub_pos.mpr hp1; positivity)
    have hsum_real : ∫ x in Metric.ball y ρ₂,
        2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
          (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p)) ∂volume ≤
        2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
          ∫ x in Metric.ball y ρ₂, v x ^ γ ∂volume := by
      rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have hI2_nn : 0 ≤ ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume :=
        integral_nonneg_of_ae (hv_ae_2.mono fun x hxb ↦
          mul_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
            (Real.rpow_nonneg (norm_nonneg _) p))
      have h1 : q ^ p * ∫ x in Metric.ball y ρ₂,
          η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume ≤
          C_cac * ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume := by
        calc q ^ p * ∫ x in Metric.ball y ρ₂,
              η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume
            ≤ q ^ p * ((2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) *
                ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume) :=
              mul_le_mul_of_nonneg_left hcac (by positivity)
          _ = (q ^ p * (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p)) *
                ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume := by ring
          _ ≤ C_cac * ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume :=
              mul_le_mul_of_nonneg_right hq_cac hI2_nn
      calc 2 ^ p * (q ^ p * ∫ x in Metric.ball y ρ₂,
              η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume +
            (n : ℝ) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume)
          ≤ 2 ^ p * (C_cac * ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume +
            (n : ℝ) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
        _ = 2 ^ p * (C_cac + (n : ℝ) ^ p) *
            ∫ x in Metric.ball y ρ₂, v x ^ γ * ‖gradient η x‖ ^ p ∂volume := by ring
        _ ≤ 2 ^ p * (C_cac + (n : ℝ) ^ p) *
            ((c_η / (ρ₂ - ρ₁)) ^ p * ∫ x in Metric.ball y ρ₂, v x ^ γ ∂volume) :=
            mul_le_mul_of_nonneg_left hI2_le (by positivity)
        _ = 2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
            ∫ x in Metric.ball y ρ₂, v x ^ γ ∂volume := by ring
    have hsum_nn : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ₂)),
        0 ≤ 2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
          (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p)) :=
      hv_ae_2.mono fun x hxb ↦
        mul_nonneg (Real.rpow_nonneg zero_le_two p)
          (add_nonneg
            (mul_nonneg (Real.rpow_nonneg hq0.le p)
              (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
                (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _))
                (Real.rpow_nonneg (norm_nonneg _) p)))
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
              (mul_nonneg (Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)
                (Real.rpow_nonneg (norm_nonneg _) p))))
    calc ∫⁻ x in Metric.ball y ρ₂,
            ‖Ω.indicator (fun z ↦ (ηn z * deriv (posPowClamp a k ε q) (w z)) • gradTrunc k z +
              posPowClamp a k ε q (w z) • gradient ηn z) x‖ₑ ^ p ∂volume
        ≤ ∫⁻ x in Metric.ball y ρ₂,
            ENNReal.ofReal (2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
              (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p))) ∂volume :=
          lintegral_mono_ae hpt_g
      _ = ENNReal.ofReal (∫ x in Metric.ball y ρ₂,
            2 ^ p * (q ^ p * (η x ^ n * v x ^ (-β - 1) * ‖gradTrunc k x‖ ^ p) +
              (n : ℝ) ^ p * (v x ^ γ * ‖gradient η x‖ ^ p)) ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal
            (((hI1_int.const_mul _).add (hI2_int.const_mul _)).const_mul _) hsum_nn).symm
      _ ≤ ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p *
            ∫ x in Metric.ball y ρ₂, v x ^ γ ∂volume) := ENNReal.ofReal_le_ofReal hsum_real
      _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
            ENNReal.ofReal (∫ x in Metric.ball y ρ₂, v x ^ γ ∂volume) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
            ∫⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume := by
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal hV_int
            (hv_ae_2.mono fun x hxb ↦ Real.rpow_nonneg (hε.le.trans hxb.2.2.1) _)]
          refine lintegral_congr_ae (hv_ae_2.mono fun x hxb ↦ ?_)
          exact (ENNReal.ofReal_rpow_of_pos (hε.trans_le hxb.2.2.1)).symm
  have havg_grad : (⨍⁻ x in Metric.ball y ρ₂,
      ‖Ω.indicator (fun z ↦ (ηn z * deriv (posPowClamp a k ε q) (w z)) • gradTrunc k z +
        posPowClamp a k ε q (w z) • gradient ηn z) x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
        (⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p) := by
    have h1 : ⨍⁻ x in Metric.ball y ρ₂,
        ‖Ω.indicator (fun z ↦ (ηn z * deriv (posPowClamp a k ε q) (w z)) • gradTrunc k z +
          posPowClamp a k ε q (w z) • gradient ηn z) x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
          ⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume := by
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        mul_left_comm]
      exact mul_le_mul' le_rfl hgrad_le
    calc _ ≤ (ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) *
            ⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = ENNReal.ofReal (2 ^ p * (C_cac + (n : ℝ) ^ p) * (c_η / (ρ₂ - ρ₁)) ^ p) ^ (1 / p) *
            (⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
            (⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p) := by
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
  have hcomb : (⨍⁻ x in Metric.ball y ρ₁, V x ^ (κ * γ) ∂volume) ^ (1 / (κ * p)) ≤
      ENNReal.ofReal (C_pos * (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p)) * (ρ₂ / (ρ₂ - ρ₁))) *
        (⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p) := by
    calc (⨍⁻ x in Metric.ball y ρ₁, V x ^ (κ * γ) ∂volume) ^ (1 / (κ * p))
        ≤ ENNReal.ofReal ((ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p))) *
            (ENNReal.ofReal (C_S * ρ₂) *
              (ENNReal.ofReal (2 * (C_cac + (n : ℝ) ^ p) ^ (1 / p) * (c_η / (ρ₂ - ρ₁))) *
                (⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p))) :=
          h1_le.trans (mul_le_mul' le_rfl (hsob_q.trans (mul_le_mul' le_rfl havg_grad)))
      _ = ENNReal.ofReal (C_pos * (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p)) * (ρ₂ / (ρ₂ - ρ₁))) *
            (⨍⁻ x in Metric.ball y ρ₂, V x ^ γ ∂volume) ^ (1 / p) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp only [C_pos]; ring
  have hpow := ENNReal.rpow_le_rpow hcomb (show 0 ≤ p / γ by positivity)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg
      (show 0 ≤ C_pos * (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p)) * (ρ₂ / (ρ₂ - ρ₁)) by positivity)
      (by positivity)] at hpow
  have he1 : 1 / (κ * p) * (p / γ) = 1 / (κ * γ) := by field_simp [hp0.ne', hκ0.ne', hγ0.ne']
  have he2 : 1 / p * (p / γ) = 1 / γ := by field_simp [hp0.ne', hγ0.ne']
  rwa [he1, he2] at hpow

/-- Fixed-step (`m + 1` iterations) positive Moser estimate for `1 < p ≤ N`: there exists
`C_pos(N, p, m) > 0` such that for any clean nonnegative renormalized `p`-Laplace solution `u` on
an open set `Ω`, any ball `Metric.ball y (4 * ρ) ⊆ Ω` (`0 < ρ`), and `0 ≤ a < k`, `0 < ε` with
`(a : EReal) ≤ u` a.e. on `Metric.ball y (4 * ρ)`, the `L^{wolffExp N p}` average of
`symmTruncEReal k (u x) - a + ε` on `Metric.ball y (2 * ρ)` is bounded by `C_pos` times its
`L^{q₀}` average on `Metric.ball y (4 * ρ)`, where
`q₀ = (p - 1 - wolffBeta N p) / sobolevGain N p ^ m`. -/
theorem exists_posMoser_iter_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (m : ℕ) :
    ∃ C_pos : ℝ, 0 < C_pos ∧
      let q₀ := (p - 1 - wolffBeta N p) / sobolevGain N p ^ m
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {y : EuclideanSpace ℝ (Fin N)} {ρ a k ε : ℝ},
            0 < ρ → 0 ≤ a → a < k → 0 < ε →
            Metric.ball y (4 * ρ) ⊆ Ω →
            (∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), (a : EReal) ≤ u x) →
            (⨍⁻ x in Metric.ball y (2 * ρ),
                ENNReal.ofReal (symmTruncEReal k (u x) - a + ε) ^ wolffExp N p ∂volume) ^
                (1 / wolffExp N p) ≤
              ENNReal.ofReal C_pos *
                (⨍⁻ x in Metric.ball y (4 * ρ),
                  ENNReal.ofReal (symmTruncEReal k (u x) - a + ε) ^ q₀ ∂volume) ^ (1 / q₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set κ : ℝ := sobolevGain N p
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hβ_rem : 0 < p - 1 - wolffBeta N p := sub_one_sub_wolffBeta_pos hp1 hpN
  obtain ⟨C_step, hC_step, hstep⟩ := exists_posMoser_step_const (N := N) hp1 hpN
  set q₀ : ℝ := (p - 1 - wolffBeta N p) / κ ^ m
  have hq₀ : 0 < q₀ := div_pos hβ_rem (pow_pos hκ0 m)
  set γ : ℕ → ℝ := fun j ↦ κ ^ j * q₀
  set fac : ℕ → ℝ := fun j ↦
    (C_step * 2 ^ ((N : ℝ) / (κ * p)) * (2 * ((m : ℝ) + 1))) ^ (p / γ j)
  have hfac_pos : ∀ j, 0 < fac j := fun j ↦ by
    dsimp only [fac, γ]; positivity
  set C_tot : ℝ := ∏ j ∈ Finset.range (m + 1), fac j
  refine ⟨C_tot, Finset.prod_pos fun j _ ↦ hfac_pos j, ?_⟩
  dsimp only
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol y ρ a k ε hρ ha hak hε hB4Ω ha_4
  set V : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (symmTruncEReal k (u x) - a + ε)
  set r : ℕ → ℝ := fun j ↦ 4 * ρ - (j : ℝ) * (2 * ρ / ((m : ℝ) + 1))
  have hr_ge : ∀ j ≤ m + 1, 2 * ρ ≤ r j := fun j hj ↦ by
    dsimp only [r]
    have hjr : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj
    have h1 : (j : ℝ) * (2 * ρ / ((m : ℝ) + 1)) ≤ 2 * ρ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hr_le : ∀ j, r j ≤ 4 * ρ := fun j ↦ by
    dsimp only [r]
    have : 0 ≤ (j : ℝ) * (2 * ρ / ((m : ℝ) + 1)) := by positivity
    linarith
  have hiter : ∀ j ≤ m + 1,
      (⨍⁻ x in Metric.ball y (r j), V x ^ (γ j) ∂volume) ^ (1 / γ j) ≤
        ENNReal.ofReal (∏ i ∈ Finset.range j, fac i) *
          (⨍⁻ x in Metric.ball y (4 * ρ), V x ^ q₀ ∂volume) ^ (1 / q₀) := by
    intro j hj
    induction j with
    | zero =>
      have hr0 : r 0 = 4 * ρ := by dsimp only [r]; ring
      have hγ0 : γ 0 = q₀ := by dsimp only [γ]; ring
      simp [hr0, hγ0]
    | succ l ihl =>
      have hl_le : l ≤ m := Nat.le_of_succ_le_succ hj
      have hγ_next : γ (l + 1) = κ * γ l := by dsimp only [γ]; rw [pow_succ']; ring
      have hγl_pos : 0 < γ l := by dsimp only [γ]; positivity
      have hγl_hi : γ l ≤ p - 1 - wolffBeta N p := by
        dsimp only [γ, q₀]
        rw [mul_div_assoc', div_le_iff₀ (pow_pos hκ0 m)]
        have hpow_le : κ ^ l ≤ κ ^ m := pow_le_pow_right₀ hκ1.le hl_le
        nlinarith
      have hrl1_pos : 0 < r (l + 1) := by linarith [hr_ge (l + 1) hj]
      have hdiff : r l - r (l + 1) = 2 * ρ / ((m : ℝ) + 1) := by
        dsimp only [r]; push_cast; ring
      have hrl_lt : r (l + 1) < r l := by linarith [show 0 < 2 * ρ / ((m : ℝ) + 1) by positivity]
      have hBl4 : Metric.ball y (r l) ⊆ Metric.ball y (4 * ρ) := Metric.ball_subset_ball (hr_le l)
      have hs := hstep hΩ hsol hrl1_pos hrl_lt ha hak hε hγl_pos hγl_hi (hBl4.trans hB4Ω)
        (ae_mono (Measure.restrict_mono hBl4 le_rfl) ha_4)
      rw [← hγ_next] at hs
      have hrat1 : r l / r (l + 1) ≤ 2 := by
        rw [div_le_iff₀ hrl1_pos]; linarith [hr_le l, hr_ge (l + 1) hj]
      have hrat2 : r l / (r l - r (l + 1)) ≤ 2 * ((m : ℝ) + 1) := by
        rw [hdiff, div_le_iff₀ (by positivity)]
        have hmul : 2 * ((m : ℝ) + 1) * (2 * ρ / ((m : ℝ) + 1)) = 4 * ρ := by
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
        rw [hmul]; exact hr_le l
      have hrl_pos : 0 < r l := hrl1_pos.trans hrl_lt
      have hdiff_pos : 0 < r l - r (l + 1) := sub_pos.mpr hrl_lt
      have hfac_le : (C_step * (r l / r (l + 1)) ^ ((N : ℝ) / (κ * p)) *
            (r l / (r l - r (l + 1)))) ^ (p / γ l) ≤ fac l := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        have h1 : (r l / r (l + 1)) ^ ((N : ℝ) / (κ * p)) ≤ 2 ^ ((N : ℝ) / (κ * p)) :=
          Real.rpow_le_rpow (by positivity) hrat1 (by positivity)
        have h2 : C_step * (r l / r (l + 1)) ^ ((N : ℝ) / (κ * p)) ≤
            C_step * 2 ^ ((N : ℝ) / (κ * p)) := mul_le_mul_of_nonneg_left h1 hC_step.le
        exact mul_le_mul h2 hrat2 (by positivity) (by positivity)
      calc (⨍⁻ x in Metric.ball y (r (l + 1)), V x ^ (γ (l + 1)) ∂volume) ^ (1 / γ (l + 1))
          ≤ ENNReal.ofReal (fac l) *
              (⨍⁻ x in Metric.ball y (r l), V x ^ (γ l) ∂volume) ^ (1 / γ l) :=
            hs.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hfac_le) le_rfl)
        _ ≤ ENNReal.ofReal (fac l) *
              (ENNReal.ofReal (∏ i ∈ Finset.range l, fac i) *
                (⨍⁻ x in Metric.ball y (4 * ρ), V x ^ q₀ ∂volume) ^ (1 / q₀)) :=
            mul_le_mul' le_rfl (ihl (Nat.le_of_succ_le hj))
        _ = ENNReal.ofReal (∏ i ∈ Finset.range (l + 1), fac i) *
              (⨍⁻ x in Metric.ball y (4 * ρ), V x ^ q₀ ∂volume) ^ (1 / q₀) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (hfac_pos l).le, Finset.prod_range_succ,
              mul_comm (fac l)]
  have hfinal := hiter (m + 1) le_rfl
  have hrm : r (m + 1) = 2 * ρ := by
    dsimp only [r]; push_cast
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hγm : γ (m + 1) = wolffExp N p := by
    dsimp only [γ, q₀]
    rw [wolffExp_def, pow_succ', mul_assoc, mul_div_cancel₀ _ (pow_pos hκ0 m).ne']
  rwa [hrm, hγm] at hfinal

end PositiveMoser

/-! ### 6. Small-Ball Weak Harnack Inequality -/

section SmallBallWeakHarnack

variable {N : ℕ}

/-- **Small-ball weak Harnack inequality**: for `1 < p ≤ N`, there exists `C_WH(N, p) > 0` such
that for any clean nonnegative renormalized `p`-Laplace solution `u` on an open set `Ω`, any ball
`Metric.ball y (16 * √N * ρ) ⊆ Ω` (`0 < ρ`), and any `a ≥ 0` with `(a : EReal) ≤ u` a.e. on
`Metric.ball y (16 * √N * ρ)`,
`(⨍⁻ x in Metric.ball y (2 * ρ), (u x - a).toENNReal ^ q_*) ^ (1 / q_*) ≤
  C_WH * (ballEssInf u y ρ - a).toENNReal`, where `q_* = wolffExp N p`. -/
theorem exists_smallBall_weakHarnack [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {y : EuclideanSpace ℝ (Fin N)} {ρ a : ℝ},
            0 < ρ → 0 ≤ a → Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ Ω →
            (∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), (a : EReal) ≤ u x) →
            (⨍⁻ x in Metric.ball y (2 * ρ),
                (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume) ^ (1 / wolffExp N p) ≤
              ENNReal.ofReal C_WH * (ballEssInf u y ρ - (a : EReal)).toENNReal := by
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < sobolevGain N p := zero_lt_one.trans hκ1
  have hβ_rem : 0 < p - 1 - wolffBeta N p := sub_one_sub_wolffBeta_pos hp1 hpN
  have hq_star : 0 < wolffExp N p := wolffExp_pos hp1 hpN
  obtain ⟨m, C_JN, hC_JN, hcross⟩ :=
    exists_log_crossover_const (N := N) hp1 hpN
      (wolffBeta_lt_sub_one hp1 hpN) (one_lt_two : (1 : ℝ) < 2)
  set q₀ : ℝ := (p - 1 - wolffBeta N p) / sobolevGain N p ^ m
  have hq₀ : 0 < q₀ := div_pos hβ_rem (pow_pos hκ0 m)
  obtain ⟨C_neg, hC_neg, hneg⟩ := exists_negMoser_const (N := N) hp1 hpN hq₀
  obtain ⟨C_pos, hC_pos, hpos⟩ := exists_posMoser_iter_const (N := N) hp1 hpN m
  set C_WH : ℝ := C_pos * C_JN ^ (1 / q₀) * C_neg
  have hC_WH : 0 < C_WH := by dsimp only [C_WH]; positivity
  refine ⟨C_WH, hC_WH, ?_⟩
  intro Ω hΩ μ μ₀ μs u gradU gradTrunc lamPos hsol y ρ a hρ ha hBΩ ha_le
  have hs1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le (n := N))
  have h4_sub : Metric.ball y (4 * ρ) ⊆ Metric.ball y (16 * √(N : ℝ) * ρ) :=
    Metric.ball_subset_ball (by nlinarith)
  have h2_sub : Metric.ball y (2 * ρ) ⊆ Metric.ball y (4 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have h1_sub : Metric.ball y ρ ⊆ Metric.ball y (2 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have ha_4 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), (a : EReal) ≤ u x :=
    ae_mono (Measure.restrict_mono h4_sub le_rfl) ha_le
  have ha_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * ρ))), (a : EReal) ≤ u x :=
    ae_mono (Measure.restrict_mono h2_sub le_rfl) ha_4
  have ha_1 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ)), (a : EReal) ≤ u x :=
    ae_mono (Measure.restrict_mono h1_sub le_rfl) ha_2
  have ha_le_inf : (a : EReal) ≤ ballEssInf u y ρ := le_ballEssInf_iff.mpr ha_1
  -- If `ballEssInf u y ρ = ⊤`, the right-hand side is `⊤`.
  cases hinf : ballEssInf u y ρ with
  | bot => rw [hinf] at ha_le_inf; exact absurd ha_le_inf (not_le.mpr (EReal.bot_lt_coe a))
  | top =>
    have hsub_top : ((⊤ : EReal) - (a : EReal)).toENNReal = ⊤ := by
      rw [EReal.top_sub_coe, EReal.toENNReal_top]
    rw [hsub_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_WH).ne']
    exact le_top
  | coe m_inf =>
    rw [hinf] at ha_le_inf
    have ham : a ≤ m_inf := EReal.coe_le_coe_iff.mp ha_le_inf
    have hsub_inf : ((m_inf : EReal) - (a : EReal)).toENNReal = ENNReal.ofReal (m_inf - a) := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [hsub_inf]
    -- Step A: For `k > a`, `ε > 0`, bound the truncated average by `C_WH * (m_inf - a + ε)`.
    have htrunc_eps : ∀ {k ε : ℝ}, a < k → 0 < ε →
        (⨍⁻ x in Metric.ball y (2 * ρ),
            ENNReal.ofReal (symmTruncEReal k (u x) - a) ^ wolffExp N p ∂volume) ^
            (1 / wolffExp N p) ≤
          ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a + ε) := fun {k ε} hak hε ↦ by
      have hk0 : 0 < k := ha.trans_lt hak
      set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x) - a + ε
      set I_pos : ℝ≥0∞ :=
        (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (v x) ^ q₀ ∂volume) ^ (1 / q₀)
      set I_neg : ℝ≥0∞ :=
        (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀)
      have hv_ae_4 := ae_bounds_trunc_sub_add (ε := ε) ha hak ha_4
      -- Show `0 < I_neg < ⊤`.
      have hI_neg_pos : I_neg ≠ 0 := by
        have hlo : ENNReal.ofReal ((k - a + ε)⁻¹) ^ q₀ ≤
            ⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume := by
          have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
              ENNReal.ofReal ((k - a + ε)⁻¹) ^ q₀ ≤ ENNReal.ofReal ((v x)⁻¹) ^ q₀ :=
            hv_ae_4.mono fun x hxb ↦ ENNReal.rpow_le_rpow
              (ENNReal.ofReal_le_ofReal (inv_anti₀ (hε.trans_le hxb.2.2.1) hxb.2.2.2)) hq₀.le
          have h2 := lintegral_mono_ae h1
          rw [setLIntegral_const] at h2
          rw [setLAverage_eq, ENNReal.le_div_iff_mul_le
            (Or.inl (measure_ball_pos volume y (by positivity)).ne')
            (Or.inl measure_ball_lt_top.ne)]
          exact h2
        have hpos_lo : (0 : ℝ≥0∞) < (ENNReal.ofReal ((k - a + ε)⁻¹) ^ q₀) ^ (1 / q₀) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀.ne', ENNReal.rpow_one]
          exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))
        exact (hpos_lo.trans_le (ENNReal.rpow_le_rpow hlo (by positivity))).ne'
      have hI_neg_top : I_neg ≠ ⊤ := by
        have hhi : ⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((v x)⁻¹) ^ q₀ ∂volume ≤
            ENNReal.ofReal (ε⁻¹) ^ q₀ := by
          have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
              ENNReal.ofReal ((v x)⁻¹) ^ q₀ ≤ ENNReal.ofReal (ε⁻¹) ^ q₀ :=
            hv_ae_4.mono fun x hxb ↦ ENNReal.rpow_le_rpow
              (ENNReal.ofReal_le_ofReal (inv_anti₀ hε hxb.2.2.1)) hq₀.le
          have h2 := lintegral_mono_ae h1
          rw [setLIntegral_const] at h2
          rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume y (by positivity)).ne'
            measure_ball_lt_top.ne]
          exact h2
        have htop_hi : (ENNReal.ofReal (ε⁻¹) ^ q₀) ^ (1 / q₀) ≠ ⊤ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀.ne', ENNReal.rpow_one]
          exact ENNReal.ofReal_ne_top
        exact ((ENNReal.rpow_le_rpow hhi (by positivity)).trans_lt htop_hi.lt_top).ne
      -- Lower bound `m_inf - a + ε` by `(C_neg * I_neg)⁻¹`.
      have h22 : 2 * (2 * ρ) = 4 * ρ := by ring
      have hneg_2 := hneg hΩ hsol (show 0 < 2 * ρ by positivity) ha hak hε
        (by rw [h22]; exact h4_sub.trans hBΩ) (by rw [h22]; exact ha_4)
      rw [h22] at hneg_2
      have hneg_1 := ae_mono (Measure.restrict_mono h1_sub le_rfl) hneg_2
      set b_enn : ℝ≥0∞ := (ENNReal.ofReal C_neg * I_neg)⁻¹
      have hb_top : b_enn ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_neg).ne' hI_neg_pos)
      have hb_pos : 0 < b_enn.toReal :=
        ENNReal.toReal_pos (ENNReal.inv_pos.mpr
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_neg_top)).ne' hb_top
      have hb_le_u : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ)),
          ((a + b_enn.toReal - ε : ℝ) : EReal) ≤ u x := by
        filter_upwards [hneg_1,
          ae_mono (Measure.restrict_mono (h1_sub.trans h2_sub) le_rfl) hv_ae_4,
          ha_1] with x hx_neg hxb hxa
        have hv_pos : 0 < v x := hε.trans_le hxb.2.2.1
        have hinv_le : (ENNReal.ofReal (v x))⁻¹ ≤ ENNReal.ofReal C_neg * I_neg := by
          rwa [← ENNReal.ofReal_inv_of_pos hv_pos]
        have hb_le_v : b_enn ≤ ENNReal.ofReal (v x) := by
          have := ENNReal.inv_le_inv.mpr hinv_le
          rwa [inv_inv] at this
        have hreal : b_enn.toReal ≤ v x := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb_le_v
          rwa [ENNReal.toReal_ofReal hv_pos.le] at h1
        have hw_le_u : (symmTruncEReal k (u x) : EReal) ≤ u x := by
          cases hux : u x with
          | bot => rw [hux] at hxa; exact absurd hxa (not_le.mpr (EReal.bot_lt_coe a))
          | top => exact le_top
          | coe s =>
            rw [hux] at hxa
            have hs : a ≤ s := EReal.coe_le_coe_iff.mp hxa
            simp only [symmTruncEReal_coe, symmTrunc_def, EReal.coe_le_coe_iff]
            exact max_le (by linarith) (min_le_right k s)
        have hcoe : ((a + b_enn.toReal - ε : ℝ) : EReal) ≤ (symmTruncEReal k (u x) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by dsimp only [v] at hreal; linarith)
        exact hcoe.trans hw_le_u
      have hb_le_inf : b_enn ≤ ENNReal.ofReal (m_inf - a + ε) := by
        have h1 : ((a + b_enn.toReal - ε : ℝ) : EReal) ≤ (m_inf : EReal) := by
          rw [← hinf]; exact le_ballEssInf_iff.mpr hb_le_u
        have h2 : a + b_enn.toReal - ε ≤ m_inf := EReal.coe_le_coe_iff.mp h1
        rw [← ENNReal.ofReal_toReal hb_top]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      -- Combine crossover, negative Moser, and positive Moser.
      have hprod : I_pos * I_neg ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) := by
        have h2_4_sub : Metric.ball y (2 * (4 * ρ)) ⊆ Metric.ball y (16 * √(N : ℝ) * ρ) :=
          Metric.ball_subset_ball (by nlinarith)
        have hc := hcross hΩ hsol (show 0 < 4 * ρ by positivity) ha hak hε
          (h2_4_sub.trans hBΩ) (ae_mono (Measure.restrict_mono h2_4_sub le_rfl) ha_le)
        have hrp := ENNReal.rpow_le_rpow hc (show 0 ≤ 1 / q₀ by positivity)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos hC_JN] at hrp
        exact hrp
      have hI_pos_le : I_pos ≤ ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) *
          ENNReal.ofReal (m_inf - a + ε) := by
        have hmul_inv : I_pos = (I_pos * I_neg) * I_neg⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hI_neg_pos hI_neg_top, mul_one]
        have hinv_eq : I_neg⁻¹ = ENNReal.ofReal C_neg * b_enn := by
          dsimp only [b_enn]
          rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hC_neg).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_neg).ne' ENNReal.ofReal_ne_top,
            one_mul]
        calc I_pos = (I_pos * I_neg) * (ENNReal.ofReal C_neg * b_enn) := by
              conv_lhs => rw [hmul_inv, hinv_eq]
          _ ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) *
                (ENNReal.ofReal C_neg * ENNReal.ofReal (m_inf - a + ε)) :=
              mul_le_mul' hprod (mul_le_mul' le_rfl hb_le_inf)
          _ = ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal (m_inf - a + ε) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hmono_eps : (⨍⁻ x in Metric.ball y (2 * ρ),
            ENNReal.ofReal (symmTruncEReal k (u x) - a) ^ wolffExp N p ∂volume) ^
            (1 / wolffExp N p) ≤
          (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (v x) ^ wolffExp N p ∂volume) ^
            (1 / wolffExp N p) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [setLAverage_eq, setLAverage_eq]
        refine ENNReal.div_le_div_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (by dsimp only [v]; linarith)) hq_star.le) _
      have hp_bound := hpos hΩ hsol hρ ha hak hε (h4_sub.trans hBΩ) ha_4
      calc (⨍⁻ x in Metric.ball y (2 * ρ),
              ENNReal.ofReal (symmTruncEReal k (u x) - a) ^ wolffExp N p ∂volume) ^
              (1 / wolffExp N p)
          ≤ ENNReal.ofReal C_pos * I_pos := hmono_eps.trans hp_bound
        _ ≤ ENNReal.ofReal C_pos *
              (ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal (m_inf - a + ε)) :=
            mul_le_mul' le_rfl hI_pos_le
        _ = ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a + ε) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]; dsimp only [C_WH]; ring_nf
    -- Step B: Let `ε → 0⁺` for fixed `k > a`.
    have htrunc : ∀ {k : ℝ}, a < k →
        (⨍⁻ x in Metric.ball y (2 * ρ),
            ENNReal.ofReal (symmTruncEReal k (u x) - a) ^ wolffExp N p ∂volume) ^
            (1 / wolffExp N p) ≤
          ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a) := fun {k} hak ↦ by
      have htend : Tendsto (fun j : ℕ ↦
          ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a + ((j : ℝ) + 1)⁻¹)) atTop
          (𝓝 (ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a))) := by
        have h1 : Tendsto (fun j : ℕ ↦ m_inf - a + ((j : ℝ) + 1)⁻¹) atTop (𝓝 (m_inf - a)) := by
          have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [add_zero] using tendsto_const_nhds.add hinv
        have h2 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (m_inf - a + ((j : ℝ) + 1)⁻¹)) atTop
            (𝓝 (ENNReal.ofReal (m_inf - a))) :=
          (ENNReal.continuous_ofReal.tendsto (m_inf - a)).comp h1
        exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
      exact ge_of_tendsto htend (Eventually.of_forall fun j ↦ htrunc_eps hak (by positivity))
    -- Step C: Send `k_j = a + j + 1 → ∞` via monotone convergence (`lintegral_iSup`).
    set fseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun j x ↦
      ENNReal.ofReal (symmTruncEReal (a + (j : ℝ) + 1) (u x) - a) ^ wolffExp N p
    have hf_meas : ∀ j, Measurable (fseq j) := fun j ↦
      ((ENNReal.continuous_ofReal.measurable.comp
        (((continuous_symmTruncEReal (by positivity)).measurable.comp hsol.u_meas).sub
          measurable_const)).pow_const _)
    have hf_mono : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * ρ))),
        Monotone (fun j ↦ fseq j x) := by
      filter_upwards [ha_2] with x hxa
      refine monotone_nat_of_le_succ fun j ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_)
        hq_star.le
      have h1 : symmTruncEReal (a + (j : ℝ) + 1) (u x) ≤
          symmTruncEReal (a + ((j + 1 : ℕ) : ℝ) + 1) (u x) := by
        cases hux : u x with
        | bot => rw [hux] at hxa; exact absurd hxa (not_le.mpr (EReal.bot_lt_coe a))
        | top => simp only [symmTruncEReal_top]; push_cast; linarith
        | coe s =>
          rw [hux] at hxa
          have hs : a ≤ s := EReal.coe_le_coe_iff.mp hxa
          simp only [symmTruncEReal_coe, symmTrunc_def]
          push_cast
          have hl : max (-(a + (j : ℝ) + 1)) (min (a + (j : ℝ) + 1) s) =
              min (a + (j : ℝ) + 1) s := max_eq_right (le_min (by linarith) (by linarith))
          have hr : max (-(a + ((j : ℝ) + 1) + 1)) (min (a + ((j : ℝ) + 1) + 1) s) =
              min (a + ((j : ℝ) + 1) + 1) s := max_eq_right (le_min (by linarith) (by linarith))
          rw [hl, hr]
          exact min_le_min_right s (by linarith)
      linarith
    have hf_sup : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * ρ))),
        (⨆ j : ℕ, fseq j x) = (u x - (a : EReal)).toENNReal ^ wolffExp N p := by
      filter_upwards [ha_2] with x hxa
      cases hux : u x with
      | bot => rw [hux] at hxa; exact absurd hxa (not_le.mpr (EReal.bot_lt_coe a))
      | top =>
        rw [EReal.top_sub_coe, EReal.toENNReal_top, ENNReal.top_rpow_of_pos hq_star]
        refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_)
        obtain ⟨j, hj⟩ := exists_nat_gt (t.toReal ^ (1 / wolffExp N p))
        refine le_iSup_of_le j ?_
        dsimp only [fseq]
        rw [hux, symmTruncEReal_top]
        have hsub_eq : a + (j : ℝ) + 1 - a = (j : ℝ) + 1 := by ring
        rw [hsub_eq, ENNReal.ofReal_rpow_of_pos (by positivity)]
        have ht_ne : t ≠ ⊤ := ht.ne
        rw [← ENNReal.ofReal_toReal ht_ne]
        refine ENNReal.ofReal_le_ofReal ?_
        calc t.toReal = (t.toReal ^ (1 / wolffExp N p)) ^ wolffExp N p := by
              rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq_star.ne',
                Real.rpow_one]
          _ ≤ ((j : ℝ) + 1) ^ wolffExp N p :=
              Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by linarith) hq_star.le
      | coe s =>
        rw [hux] at hxa
        have hs : a ≤ s := EReal.coe_le_coe_iff.mp hxa
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun j ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq_star.le
          rw [hux, symmTruncEReal_coe, symmTrunc_def]
          have hmax : max (-(a + (j : ℝ) + 1)) (min (a + (j : ℝ) + 1) s) =
              min (a + (j : ℝ) + 1) s := max_eq_right (le_min (by linarith) (by linarith))
          rw [hmax]; linarith [min_le_right (a + (j : ℝ) + 1) s]
        · obtain ⟨j, hj⟩ := exists_nat_gt s
          refine le_iSup_of_le j ?_
          dsimp only [fseq]
          rw [hux, symmTruncEReal_coe, symmTrunc_def,
            min_eq_right (by linarith : s ≤ a + (j : ℝ) + 1),
            max_eq_right (by linarith : -(a + (j : ℝ) + 1) ≤ s)]
    have hlint_sup : ∫⁻ x in Metric.ball y (2 * ρ),
        (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume =
        ⨆ j : ℕ, ∫⁻ x in Metric.ball y (2 * ρ), fseq j x ∂volume := by
      rw [← lintegral_congr_ae hf_sup]
      exact lintegral_iSup' (fun j ↦ (hf_meas j).aemeasurable) hf_mono
    have havg_bound : ∀ j : ℕ,
        ⨍⁻ x in Metric.ball y (2 * ρ), fseq j x ∂volume ≤
          (ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a)) ^ wolffExp N p := fun j ↦ by
      have hj := htrunc (k := a + (j : ℝ) + 1) (by linarith)
      have hp := ENNReal.rpow_le_rpow hj hq_star.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_star.ne', ENNReal.rpow_one] at hp
    have hfin_avg : ⨍⁻ x in Metric.ball y (2 * ρ),
        (u x - (a : EReal)).toENNReal ^ wolffExp N p ∂volume ≤
        (ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf - a)) ^ wolffExp N p := by
      rw [setLAverage_eq, hlint_sup, ENNReal.div_le_iff
        (measure_ball_pos volume y (by positivity)).ne' measure_ball_lt_top.ne]
      refine iSup_le fun j ↦ ?_
      have h1 := havg_bound j
      rwa [setLAverage_eq, ENNReal.div_le_iff
        (measure_ball_pos volume y (by positivity)).ne' measure_ball_lt_top.ne] at h1
    have hrp := ENNReal.rpow_le_rpow hfin_avg (show 0 ≤ 1 / wolffExp N p by positivity)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_star.ne', ENNReal.rpow_one] at hrp

end SmallBallWeakHarnack

end TauCeti.PDE
