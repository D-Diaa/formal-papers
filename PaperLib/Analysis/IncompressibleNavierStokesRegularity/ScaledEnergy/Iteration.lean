module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.PressureDecay
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling

/-!
# Seregin–Zhou Scaled Energy Contraction and Iteration

This module completes the proof of the Seregin–Zhou local scaled energy bound
(`IncompressibleNavierStokes.sereginZhou_scaledEnergy_bound`). Combining the local energy
inequality and quartic Gagliardo–Nirenberg estimate from `ScaledEnergy.LocalEnergy` with the
pressure decay estimate from `ScaledEnergy.PressureDecay`, it establishes a one-step contraction
for the combined functional $F(\rho) = A(u; \rho) + E(u; \rho) + D(\pi; \rho)$ at a universal
ratio $\theta_0 \in (0, 1/8]$, iterates geometrically from $\rho = 1/2$ down to all $0 < r < r_0$,
and translates from the origin to an arbitrary space-time point $z_0$.

## Main declarations

* `IncompressibleNavierStokes.sereginZhou_scaledEnergy_bound_proof`: complete proof in Lean with
  standard axioms of
  the Seregin–Zhou local scaled energy bound at unit reference scale.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set

/-! ### Elementary algebraic inequalities -/

private lemma young_half {ε a y : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a * y ^ (1 / 2 : ℝ) ≤ ε * y + a ^ 2 / (4 * ε) := by
  have hsq : 0 ≤ (Real.sqrt ε * Real.sqrt y - a / (2 * Real.sqrt ε)) ^ 2 := sq_nonneg _
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq_e : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hsq_y : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hcross :
      2 * (Real.sqrt ε * Real.sqrt y) * (a / (2 * Real.sqrt ε)) = a * y ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow y]
    field_simp [hsqrt_pos.ne']
  have hterm1 : (Real.sqrt ε * Real.sqrt y) ^ 2 = ε * y := by
    rw [mul_pow, hsq_e, hsq_y]
  have hterm2 : (a / (2 * Real.sqrt ε)) ^ 2 = a ^ 2 / (4 * ε) := by
    rw [div_pow, mul_pow, hsq_e]
    ring
  have hnn : 0 ≤ a := ha
  linarith [hsq, hcross, hterm1, hterm2, hnn]

private lemma young_three_fourths {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ (3 / 4 : ℝ) ≤ ε * y + 27 / (256 * ε ^ 3) * x ^ 4 := by
  set u : ℝ := y ^ (1 / 4 : ℝ)
  set α : ℝ := 4 / 3 * ε
  set t : ℝ := x / α
  have hu : 0 ≤ u := Real.rpow_nonneg hy _
  have hα : 0 < α := by positivity
  have ht : 0 ≤ t := div_nonneg hx hα.le
  have hu4 : u ^ 4 = y := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hy]
    norm_num
  have hu3 : u ^ 3 = y ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hy]
    norm_num
  have hpoly : 0 ≤ (t - u) ^ 2 * (t ^ 2 + 2 * t * u + 3 * u ^ 2) := by positivity
  have h4tu : 4 * t * u ^ 3 ≤ 3 * u ^ 4 + t ^ 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left h4tu (show 0 ≤ α / 4 by positivity)
  have hlhs : α / 4 * (4 * t * u ^ 3) = x * y ^ (3 / 4 : ℝ) := by
    rw [hu3]
    dsimp only [t]
    field_simp [hα.ne']
  have hrhs : α / 4 * (3 * u ^ 4 + t ^ 4) = ε * y + 27 / (256 * ε ^ 3) * x ^ 4 := by
    rw [hu4]
    dsimp only [t, α]
    field_simp [hε.ne']
    ring
  linarith

private lemma am_gm_one_third_two_thirds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ) ≤ u + v := by
  set a : ℝ := u ^ (1 / 3 : ℝ)
  set b : ℝ := v ^ (1 / 3 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have hb : 0 ≤ b := Real.rpow_nonneg hv _
  have ha3 : a ^ 3 = u := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hu]
    norm_num
  have hb3 : b ^ 3 = v := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hv]
    norm_num
  have hb2 : b ^ 2 = v ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hv]
    norm_num
  have hpoly : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := by positivity
  rw [← hb2, ← ha3, ← hb3]
  nlinarith [pow_nonneg ha 3, pow_nonneg hb 3]

private lemma rpow_two_thirds_le_one_add {u : ℝ} (hu : 0 ≤ u) :
    u ^ (2 / 3 : ℝ) ≤ 1 + u := by
  set a : ℝ := u ^ (1 / 3 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have ha2 : a ^ 2 = u ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hu]
    norm_num
  have ha3 : a ^ 3 = u := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hu]
    norm_num
  rw [← ha2, ← ha3]
  rcases le_total a 1 with ha1 | ha1
  · nlinarith [pow_nonneg ha 3]
  · nlinarith [sq_nonneg a]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, Real.sqrt x ^ k = Real.sqrt (x ^ k)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ, sqrt_pow_eq hx k, Real.sqrt_mul (pow_nonneg hx k)]

/-! ### Universal contraction constants and combined functional -/

private def szTheta : ℝ :=
  min (1 / 8) (1 / (2 * (1024 * localEnergyConst + 512)) ^ 2)

private lemma szTheta_pos : 0 < szTheta := by
  have hc₁ : 0 < localEnergyConst := localEnergyConst_pos
  unfold szTheta
  positivity

private lemma szTheta_le_one_eighth : szTheta ≤ 1 / 8 := min_le_left _ _

private lemma szTheta_lt_one : szTheta < 1 := by
  linarith [szTheta_le_one_eighth]

private lemma sqrt_szTheta_pos : 0 < Real.sqrt szTheta := Real.sqrt_pos.mpr szTheta_pos

private lemma sqrt_szTheta_lt_one : Real.sqrt szTheta < 1 := by
  rw [Real.sqrt_lt' one_pos]
  simpa using szTheta_lt_one

private lemma szTheta_pressure_coeff_le :
    (1024 * localEnergyConst + 512) * szTheta ≤ 1 / 2 * Real.sqrt szTheta := by
  set M : ℝ := 1024 * localEnergyConst + 512
  have hM : 0 < M := by have := localEnergyConst_pos; positivity
  have hθ_le : szTheta ≤ 1 / (2 * M) ^ 2 := min_le_right _ _
  have hsqrt_le : Real.sqrt szTheta ≤ 1 / (2 * M) := by
    calc Real.sqrt szTheta ≤ Real.sqrt (1 / (2 * M) ^ 2) := Real.sqrt_le_sqrt hθ_le
      _ = 1 / (2 * M) := by
          rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div]
  calc M * szTheta = M * Real.sqrt szTheta * Real.sqrt szTheta := by
        rw [mul_assoc, Real.mul_self_sqrt szTheta_pos.le]
    _ ≤ M * (1 / (2 * M)) * Real.sqrt szTheta := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_le hM.le) sqrt_szTheta_pos.le
    _ = 1 / 2 * Real.sqrt szTheta := by
        field_simp [hM.ne']

private def szAlphaC : ℝ := l4GagliardoVelConst * (4 * szTheta)⁻¹ ^ (3 / 4 : ℝ)

private def szAlphaD1 : ℝ := pressureDecayConst * (4 * szTheta)⁻¹ ^ (3 / 4 : ℝ)

private def szAlphaD2 : ℝ := pressureDecayConst * (2 * szTheta)⁻¹ ^ (3 / 4 : ℝ)

private def szGamma : ℝ :=
  2 * localEnergyConst * szAlphaC + localEnergyConst * szAlphaD1 + szAlphaD2

private def szK0 : ℝ :=
  max ((localEnergyConst * szAlphaC ^ (2 / 3 : ℝ)) ^ 2 / Real.sqrt szTheta)
    (27 / (256 * (1 / 4 * Real.sqrt szTheta) ^ 3) * szGamma ^ 4)

private lemma szAlphaC_pos : 0 < szAlphaC := by
  have := l4GagliardoVelConst_pos
  have := szTheta_pos
  unfold szAlphaC
  positivity

private lemma szAlphaD1_pos : 0 < szAlphaD1 := by
  have := pressureDecayConst_pos
  have := szTheta_pos
  unfold szAlphaD1
  positivity

private lemma szAlphaD2_pos : 0 < szAlphaD2 := by
  have := pressureDecayConst_pos
  have := szTheta_pos
  unfold szAlphaD2
  positivity

private lemma szGamma_pos : 0 < szGamma := by
  have := localEnergyConst_pos
  have := szAlphaC_pos
  have := szAlphaD1_pos
  have := szAlphaD2_pos
  unfold szGamma
  positivity

private lemma szK0_nonneg : 0 ≤ szK0 := by
  have := localEnergyConst_pos
  have := szAlphaC_pos
  have := sqrt_szTheta_pos
  unfold szK0
  exact le_trans (by positivity) (le_max_left _ _)

private def combinedEnergyF (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ) (r : ℝ) : ℝ :=
  scaledEnergyA u (0, 0) r + scaledDirichletE u (0, 0) r + scaledPressureD π (0, 0) r

private lemma combinedEnergyF_nonneg (u : Spacetime3 → Vec3) (π : Spacetime3 → ℝ)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ combinedEnergyF u π r :=
  add_nonneg
    (add_nonneg (scaledEnergyA_nonneg u (0, 0) hr) (scaledDirichletE_nonneg u (0, 0) hr))
    (scaledPressureD_nonneg π (0, 0) r)

private lemma integrableOn_abs_pi_rpow_three_halves {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume := by
  obtain ⟨_, _, _, _, hπ, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  refine hπ.mono_set fun z hz ↦ ?_
  rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub] at hz
  refine ⟨Set.mem_univ _, ?_, hz.2.2⟩
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith
  linarith [hz.2.1]

private lemma combinedEnergyF_mono_scale {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π) {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ) (hρ1 : ρ ≤ 1) :
    combinedEnergyF u π r ≤ (ρ / r) ^ 2 * combinedEnergyF u π ρ := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hratio_ge1 : 1 ≤ ρ / r := (one_le_div hr).mpr hrρ
  have hratio_le_sq : ρ / r ≤ (ρ / r) ^ 2 := by nlinarith
  have hA := (scaledEnergyA_mono_scale hr hrρ
    (hasSliceL2BoundOn_origin_of_suitable hsw hρ hρ1)).2
  have hE := scaledDirichletE_mono_scale hsw hr hrρ hρ1
  have hD := scaledPressureD_mono_scale hr hrρ
    (integrableOn_abs_pi_rpow_three_halves hsw hρ.le hρ1)
  have hA' : scaledEnergyA u (0, 0) r ≤ (ρ / r) ^ 2 * scaledEnergyA u (0, 0) ρ :=
    hA.trans (mul_le_mul_of_nonneg_right hratio_le_sq (scaledEnergyA_nonneg u (0, 0) hρ.le))
  have hE' : scaledDirichletE u (0, 0) r ≤ (ρ / r) ^ 2 * scaledDirichletE u (0, 0) ρ :=
    hE.trans (mul_le_mul_of_nonneg_right hratio_le_sq (scaledDirichletE_nonneg u (0, 0) hρ.le))
  unfold combinedEnergyF
  linarith

/-! ### One-step contraction and geometric iteration -/

private lemma combinedEnergyF_contraction {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {B ρ : ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u) (hρ : 0 < ρ) (hρ_half : ρ ≤ 1 / 2) :
    combinedEnergyF u π (szTheta * ρ) ≤
      Real.sqrt szTheta * combinedEnergyF u π ρ + szK0 * (B ^ 2 + B ^ 6) := by
  have hθ_pos : 0 < szTheta := szTheta_pos
  have hθ_le : szTheta ≤ 1 / 8 := szTheta_le_one_eighth
  have hB_nn : 0 ≤ B := (hasLocalL4GagliardoBoundOn_iff.mp hB).1
  have hρ1 : ρ ≤ 1 := by linarith
  have h4θρ_pos : 0 < 4 * szTheta * ρ := by positivity
  have h4θρ_le : 4 * szTheta * ρ ≤ ρ := by nlinarith
  have h2θρ_pos : 0 < 2 * szTheta * ρ := by positivity
  have h2θρ_le1 : 2 * szTheta * ρ ≤ 1 := by nlinarith
  set AE := scaledEnergyA u (0, 0) ρ + scaledDirichletE u (0, 0) ρ
  have hAE_nn : 0 ≤ AE :=
    add_nonneg (scaledEnergyA_nonneg u (0, 0) hρ.le) (scaledDirichletE_nonneg u (0, 0) hρ.le)
  have hAE_4θ :
      scaledEnergyA u (0, 0) (4 * szTheta * ρ) + scaledDirichletE u (0, 0) (4 * szTheta * ρ) ≤
        (4 * szTheta)⁻¹ * AE := by
    have hA := (scaledEnergyA_mono_scale h4θρ_pos h4θρ_le
      (hasSliceL2BoundOn_origin_of_suitable hsw hρ hρ1)).2
    have hE := scaledDirichletE_mono_scale hsw h4θρ_pos h4θρ_le hρ1
    have hrat : ρ / (4 * szTheta * ρ) = (4 * szTheta)⁻¹ := by
      field_simp [hρ.ne', hθ_pos.ne']
    rw [hrat] at hA hE
    linarith
  have hC_bound :
      scaledL3VelC u (0, 0) (2 * szTheta * ρ) ≤
        szAlphaC * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by
    have hC0 := scaledL3VelC_le_of_gagliardo hsw hB h2θρ_pos (by nlinarith)
    have h2eq : 2 * (2 * szTheta * ρ) = 4 * szTheta * ρ := by ring
    rw [h2eq] at hC0
    have hpow := Real.rpow_le_rpow
      (add_nonneg (scaledEnergyA_nonneg u (0, 0) h4θρ_pos.le)
        (scaledDirichletE_nonneg u (0, 0) h4θρ_pos.le))
      hAE_4θ (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.mul_rpow (by positivity) hAE_nn] at hpow
    have hmul_nn : 0 ≤ l4GagliardoVelConst * B ^ (3 / 2 : ℝ) := by
      have := l4GagliardoVelConst_pos; positivity
    calc scaledL3VelC u (0, 0) (2 * szTheta * ρ)
        ≤ l4GagliardoVelConst * B ^ (3 / 2 : ℝ) *
            ((4 * szTheta)⁻¹ ^ (3 / 4 : ℝ) * AE ^ (3 / 4 : ℝ)) :=
          hC0.trans (mul_le_mul_of_nonneg_left hpow hmul_nn)
      _ = szAlphaC * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by
          unfold szAlphaC; ring
  have hC23_bound :
      scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) ≤
        szAlphaC ^ (2 / 3 : ℝ) * B * AE ^ (1 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow (scaledL3VelC_nonneg u (0, 0) _) hC_bound
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    refine hpow.trans_eq ?_
    have hαC_nn : 0 ≤ szAlphaC := szAlphaC_pos.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hAE_nn _),
      Real.mul_rpow hαC_nn (Real.rpow_nonneg hB_nn _),
      ← Real.rpow_mul hB_nn, ← Real.rpow_mul hAE_nn]
    norm_num
  have hD_half : scaledPressureD π (0, 0) (ρ / 2) ≤ 4 * scaledPressureD π (0, 0) ρ := by
    have hmono := scaledPressureD_mono_scale (half_pos hρ) (by linarith)
      (integrableOn_abs_pi_rpow_three_halves hsw hρ.le hρ1)
    have hrat : (ρ / (ρ / 2)) ^ 2 = 4 := by
      field_simp [hρ.ne']
      norm_num
    rwa [hrat] at hmono
  have hD_2θ :
      scaledPressureD π (0, 0) (2 * szTheta * ρ) ≤
        1024 * szTheta * scaledPressureD π (0, 0) ρ +
          szAlphaD1 * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by
    have hdec := scaledPressureD_decay (ρ := ρ / 2) hsw hB h2θρ_pos (by nlinarith) (by linarith)
    have h2h : 2 * (ρ / 2) = ρ := by ring
    have hr1 : 2 * szTheta * ρ / (ρ / 2) = 4 * szTheta := by field_simp [hρ.ne']; ring
    have hr2 : ρ / 2 / (2 * szTheta * ρ) = (4 * szTheta)⁻¹ := by
      field_simp [hρ.ne', hθ_pos.ne']; ring
    rw [h2h, hr1, hr2] at hdec
    have hterm : 64 * (4 * szTheta) * scaledPressureD π (0, 0) (ρ / 2) ≤
        1024 * szTheta * scaledPressureD π (0, 0) ρ := by
      calc 64 * (4 * szTheta) * scaledPressureD π (0, 0) (ρ / 2)
          ≤ 64 * (4 * szTheta) * (4 * scaledPressureD π (0, 0) ρ) :=
            mul_le_mul_of_nonneg_left hD_half (by positivity)
        _ = 1024 * szTheta * scaledPressureD π (0, 0) ρ := by ring
    unfold szAlphaD1
    linarith
  have hD_θ :
      scaledPressureD π (0, 0) (szTheta * ρ) ≤
        512 * szTheta * scaledPressureD π (0, 0) ρ +
          szAlphaD2 * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by
    have hdec := scaledPressureD_decay (ρ := ρ / 2) hsw hB (mul_pos hθ_pos hρ)
      (by nlinarith) (by linarith)
    have h2h : 2 * (ρ / 2) = ρ := by ring
    have hr1 : szTheta * ρ / (ρ / 2) = 2 * szTheta := by field_simp [hρ.ne']
    have hr2 : ρ / 2 / (szTheta * ρ) = (2 * szTheta)⁻¹ := by
      field_simp [hρ.ne', hθ_pos.ne']
    rw [h2h, hr1, hr2] at hdec
    have hterm : 64 * (2 * szTheta) * scaledPressureD π (0, 0) (ρ / 2) ≤
        512 * szTheta * scaledPressureD π (0, 0) ρ := by
      calc 64 * (2 * szTheta) * scaledPressureD π (0, 0) (ρ / 2)
          ≤ 64 * (2 * szTheta) * (4 * scaledPressureD π (0, 0) ρ) :=
            mul_le_mul_of_nonneg_left hD_half (by positivity)
        _ = 512 * szTheta * scaledPressureD π (0, 0) ρ := by ring
    unfold szAlphaD2
    linarith
  have hAE_θ :
      scaledEnergyA u (0, 0) (szTheta * ρ) + scaledDirichletE u (0, 0) (szTheta * ρ) ≤
        localEnergyConst *
          (scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) +
            2 * scaledL3VelC u (0, 0) (2 * szTheta * ρ) +
            scaledPressureD π (0, 0) (2 * szTheta * ρ)) := by
    have hloc := scaledEnergyA_add_scaledDirichletE_half_le hsw h2θρ_pos h2θρ_le1
    have hhalf : 2 * szTheta * ρ / 2 = szTheta * ρ := by ring
    rw [hhalf] at hloc
    have ham := am_gm_one_third_two_thirds
      (scaledL3VelC_nonneg u (0, 0) (2 * szTheta * ρ))
      (scaledPressureD_nonneg π (0, 0) (2 * szTheta * ρ))
    have hc₁ : 0 ≤ localEnergyConst := localEnergyConst_pos.le
    have hsum_le :
        scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) +
          scaledL3VelC u (0, 0) (2 * szTheta * ρ) +
          scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (1 / 3 : ℝ) *
            scaledPressureD π (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) ≤
        scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) +
          2 * scaledL3VelC u (0, 0) (2 * szTheta * ρ) +
          scaledPressureD π (0, 0) (2 * szTheta * ρ) := by linarith
    exact hloc.trans (mul_le_mul_of_nonneg_left hsum_le hc₁)
  have hF_step :
      combinedEnergyF u π (szTheta * ρ) ≤
        (localEnergyConst * szAlphaC ^ (2 / 3 : ℝ) * B) * AE ^ (1 / 2 : ℝ) +
          (szGamma * B ^ (3 / 2 : ℝ)) * AE ^ (3 / 4 : ℝ) +
          (1024 * localEnergyConst + 512) * szTheta * scaledPressureD π (0, 0) ρ := by
    have hc₁ : 0 ≤ localEnergyConst := localEnergyConst_pos.le
    have h1 := mul_le_mul_of_nonneg_left hC23_bound hc₁
    have h2 := mul_le_mul_of_nonneg_left hC_bound (show 0 ≤ 2 * localEnergyConst by positivity)
    have h3 := mul_le_mul_of_nonneg_left hD_2θ hc₁
    have hF_expand :
        combinedEnergyF u π (szTheta * ρ) =
          (scaledEnergyA u (0, 0) (szTheta * ρ) + scaledDirichletE u (0, 0) (szTheta * ρ)) +
            scaledPressureD π (0, 0) (szTheta * ρ) := rfl
    have hgam :
        (szGamma * B ^ (3 / 2 : ℝ)) * AE ^ (3 / 4 : ℝ) =
          2 * localEnergyConst * (szAlphaC * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ)) +
            localEnergyConst * (szAlphaD1 * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ)) +
            szAlphaD2 * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by
      unfold szGamma; ring
    have hcoef :
        (1024 * localEnergyConst + 512) * szTheta * scaledPressureD π (0, 0) ρ =
          localEnergyConst * (1024 * szTheta * scaledPressureD π (0, 0) ρ) +
            512 * szTheta * scaledPressureD π (0, 0) ρ := by ring
    have hAE_exp :
        localEnergyConst *
          (scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) +
            2 * scaledL3VelC u (0, 0) (2 * szTheta * ρ) +
            scaledPressureD π (0, 0) (2 * szTheta * ρ)) =
        localEnergyConst * scaledL3VelC u (0, 0) (2 * szTheta * ρ) ^ (2 / 3 : ℝ) +
          2 * localEnergyConst * scaledL3VelC u (0, 0) (2 * szTheta * ρ) +
          localEnergyConst * scaledPressureD π (0, 0) (2 * szTheta * ρ) := by ring
    have hC23_assoc :
        localEnergyConst * (szAlphaC ^ (2 / 3 : ℝ) * B * AE ^ (1 / 2 : ℝ)) =
          (localEnergyConst * szAlphaC ^ (2 / 3 : ℝ) * B) * AE ^ (1 / 2 : ℝ) := by ring
    linarith [hF_expand, hAE_θ, hAE_exp, h1, h2, h3, hD_θ, hgam, hcoef, hC23_assoc]
  have hε_pos : 0 < 1 / 4 * Real.sqrt szTheta := by
    have := sqrt_szTheta_pos; positivity
  have hy1 := young_half hε_pos
    (show 0 ≤ localEnergyConst * szAlphaC ^ (2 / 3 : ℝ) * B by
      have := localEnergyConst_pos; have := szAlphaC_pos; positivity)
    hAE_nn
  have hy2 := young_three_fourths hε_pos
    (show 0 ≤ szGamma * B ^ (3 / 2 : ℝ) by have := szGamma_pos; positivity)
    hAE_nn
  have hB2_eq :
      (localEnergyConst * szAlphaC ^ (2 / 3 : ℝ) * B) ^ 2 / (4 * (1 / 4 * Real.sqrt szTheta)) =
        (localEnergyConst * szAlphaC ^ (2 / 3 : ℝ)) ^ 2 / Real.sqrt szTheta * B ^ 2 := by
    have hs := sqrt_szTheta_pos.ne'
    field_simp [hs]
  have hB6_eq :
      27 / (256 * (1 / 4 * Real.sqrt szTheta) ^ 3) * (szGamma * B ^ (3 / 2 : ℝ)) ^ 4 =
        27 / (256 * (1 / 4 * Real.sqrt szTheta) ^ 3) * szGamma ^ 4 * B ^ 6 := by
    have hBpow : (B ^ (3 / 2 : ℝ)) ^ (4 : ℕ) = B ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast (B ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hB_nn,
        ← Real.rpow_natCast B 6]
      norm_num
    rw [mul_pow szGamma (B ^ (3 / 2 : ℝ)) 4, hBpow]
    ring
  rw [hB2_eq] at hy1
  rw [hB6_eq] at hy2
  have hB_sum :
      (localEnergyConst * szAlphaC ^ (2 / 3 : ℝ)) ^ 2 / Real.sqrt szTheta * B ^ 2 +
        27 / (256 * (1 / 4 * Real.sqrt szTheta) ^ 3) * szGamma ^ 4 * B ^ 6 ≤
        szK0 * (B ^ 2 + B ^ 6) := by
    have hk1 : (localEnergyConst * szAlphaC ^ (2 / 3 : ℝ)) ^ 2 / Real.sqrt szTheta * B ^ 2 ≤
        szK0 * B ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg B)
    have hk2 : 27 / (256 * (1 / 4 * Real.sqrt szTheta) ^ 3) * szGamma ^ 4 * B ^ 6 ≤
        szK0 * B ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hB_nn 6)
    linarith
  have hD_term :
      (1024 * localEnergyConst + 512) * szTheta * scaledPressureD π (0, 0) ρ ≤
        1 / 2 * Real.sqrt szTheta * scaledPressureD π (0, 0) ρ :=
    mul_le_mul_of_nonneg_right szTheta_pressure_coeff_le (scaledPressureD_nonneg π (0, 0) ρ)
  have hF_def : combinedEnergyF u π ρ = AE + scaledPressureD π (0, 0) ρ := rfl
  have hhalf_F : 1 / 2 * Real.sqrt szTheta * combinedEnergyF u π ρ ≤
      Real.sqrt szTheta * combinedEnergyF u π ρ := by
    have hprod_nn : 0 ≤ Real.sqrt szTheta * combinedEnergyF u π ρ :=
      mul_nonneg sqrt_szTheta_pos.le (combinedEnergyF_nonneg u π hρ.le)
    linarith
  have hlin_F :
      1 / 4 * Real.sqrt szTheta * AE + 1 / 4 * Real.sqrt szTheta * AE +
          1 / 2 * Real.sqrt szTheta * scaledPressureD π (0, 0) ρ =
        1 / 2 * Real.sqrt szTheta * combinedEnergyF u π ρ := by
    rw [hF_def]; ring
  linarith [hF_step, hy1, hy2, hB_sum, hD_term, hlin_F, hhalf_F]

private lemma combinedEnergyF_iter {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {B : ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u) :
    ∀ k : ℕ, combinedEnergyF u π (szTheta ^ k * (1 / 2)) ≤
      Real.sqrt szTheta ^ k * combinedEnergyF u π (1 / 2) +
        szK0 / (1 - Real.sqrt szTheta) * (B ^ 2 + B ^ 6)
  | 0 => by
      have h1 : 0 < 1 - Real.sqrt szTheta := sub_pos.mpr sqrt_szTheta_lt_one
      have hB_nn : 0 ≤ B := (hasLocalL4GagliardoBoundOn_iff.mp hB).1
      have hnn : 0 ≤ szK0 / (1 - Real.sqrt szTheta) * (B ^ 2 + B ^ 6) :=
        mul_nonneg (div_nonneg szK0_nonneg h1.le) (by positivity)
      simp only [pow_zero, one_mul]
      linarith
  | k + 1 => by
      have ih := combinedEnergyF_iter hsw hB k
      have hρ_pos : 0 < szTheta ^ k * (1 / 2) := by
        have := szTheta_pos; positivity
      have hρ_half : szTheta ^ k * (1 / 2) ≤ 1 / 2 := by
        have hpow_le : szTheta ^ k ≤ 1 := pow_le_one₀ szTheta_pos.le szTheta_lt_one.le
        linarith
      have hstep := combinedEnergyF_contraction hsw hB hρ_pos hρ_half
      have hpow_eq : szTheta ^ (k + 1) * (1 / 2) = szTheta * (szTheta ^ k * (1 / 2)) := by
        rw [pow_succ']; ring
      rw [hpow_eq]
      have h1_sub : 1 - Real.sqrt szTheta ≠ 0 := (sub_pos.mpr sqrt_szTheta_lt_one).ne'
      have hcoeff :
          Real.sqrt szTheta * (szK0 / (1 - Real.sqrt szTheta)) + szK0 =
            szK0 / (1 - Real.sqrt szTheta) := by
        field_simp [h1_sub]
        ring
      have hmul := mul_le_mul_of_nonneg_left ih sqrt_szTheta_pos.le
      calc combinedEnergyF u π (szTheta * (szTheta ^ k * (1 / 2)))
          ≤ Real.sqrt szTheta * combinedEnergyF u π (szTheta ^ k * (1 / 2)) +
              szK0 * (B ^ 2 + B ^ 6) := hstep
        _ ≤ Real.sqrt szTheta * (Real.sqrt szTheta ^ k * combinedEnergyF u π (1 / 2) +
              szK0 / (1 - Real.sqrt szTheta) * (B ^ 2 + B ^ 6)) +
              szK0 * (B ^ 2 + B ^ 6) := add_le_add hmul le_rfl
        _ = Real.sqrt szTheta ^ (k + 1) * combinedEnergyF u π (1 / 2) +
              (Real.sqrt szTheta * (szK0 / (1 - Real.sqrt szTheta)) + szK0) *
                (B ^ 2 + B ^ 6) := by
            rw [pow_succ']; ring
        _ = Real.sqrt szTheta ^ (k + 1) * combinedEnergyF u π (1 / 2) +
              szK0 / (1 - Real.sqrt szTheta) * (B ^ 2 + B ^ 6) := by
            rw [hcoeff]

private lemma combinedEnergyF_half_le {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {M₀ : ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hM : scaledL3VelC u (0, 0) 1 + scaledPressureD π (0, 0) 1 ≤ M₀) :
    combinedEnergyF u π (1 / 2) ≤ localEnergyConst * (1 + 3 * M₀) + 4 * M₀ := by
  have hC_nn := scaledL3VelC_nonneg u (0, 0) 1
  have hD_nn := scaledPressureD_nonneg π (0, 0) 1
  have hloc := scaledEnergyA_add_scaledDirichletE_half_le hsw one_pos le_rfl
  have h23 := rpow_two_thirds_le_one_add hC_nn
  have ham := am_gm_one_third_two_thirds hC_nn hD_nn
  have hAE_half :
      scaledEnergyA u (0, 0) (1 / 2) + scaledDirichletE u (0, 0) (1 / 2) ≤
        localEnergyConst * (1 + 3 * M₀) := by
    have hc₁ : 0 ≤ localEnergyConst := localEnergyConst_pos.le
    nlinarith
  have hD_half : scaledPressureD π (0, 0) (1 / 2) ≤ 4 * M₀ := by
    have hmono := scaledPressureD_mono_scale (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (integrableOn_abs_pi_rpow_three_halves hsw zero_le_one le_rfl)
    have hrat : (1 / (1 / 2 : ℝ)) ^ 2 = 4 := by norm_num
    rw [hrat] at hmono
    linarith
  unfold combinedEnergyF
  linarith

private def szCF1 (M₀ : ℝ) : ℝ :=
  (szTheta ^ 2)⁻¹ * Real.sqrt (2 / szTheta) * (localEnergyConst * (1 + 3 * M₀) + 4 * M₀)

private def szCF2 : ℝ :=
  (szTheta ^ 2)⁻¹ * (szK0 / (1 - Real.sqrt szTheta))

private lemma szCF1_nonneg {M₀ : ℝ} (hM₀ : 0 ≤ M₀) : 0 ≤ szCF1 M₀ := by
  have := szTheta_pos
  have := localEnergyConst_pos
  unfold szCF1
  positivity

private lemma szCF2_nonneg : 0 ≤ szCF2 := by
  have := szTheta_pos
  have := szK0_nonneg
  have h1 : 0 < 1 - Real.sqrt szTheta := sub_pos.mpr sqrt_szTheta_lt_one
  unfold szCF2
  positivity

private lemma combinedEnergyF_le_of_le_half {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {M₀ B s : ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u)
    (hM : scaledL3VelC u (0, 0) 1 + scaledPressureD π (0, 0) 1 ≤ M₀)
    (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    combinedEnergyF u π s ≤ szCF1 M₀ * s ^ (1 / 2 : ℝ) + szCF2 * (B ^ 2 + B ^ 6) := by
  have hθ_pos : 0 < szTheta := szTheta_pos
  have hθ_lt1 : szTheta < 1 := szTheta_lt_one
  have hex : ∃ n : ℕ, szTheta ^ n < 2 * s :=
    exists_pow_lt_of_lt_one (by positivity : 0 < 2 * s) hθ_lt1
  classical
  set m : ℕ := Nat.find hex
  have hm_lt : szTheta ^ m < 2 * s := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm_lt
    linarith
  set k : ℕ := m - 1
  have hm_eq : m = k + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)).symm
  have hk_ge : 2 * s ≤ szTheta ^ k := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (show k < m by omega) hlt
  set ρk : ℝ := szTheta ^ k * (1 / 2)
  have hs_le_ρk : s ≤ ρk := by dsimp only [ρk]; linarith
  have hρk_le_half : ρk ≤ 1 / 2 := by
    dsimp only [ρk]
    have hpow_le : szTheta ^ k ≤ 1 := pow_le_one₀ hθ_pos.le hθ_lt1.le
    linarith
  have hθρk_lt_s : szTheta * ρk < s := by
    rw [hm_eq, pow_succ'] at hm_lt
    dsimp only [ρk]
    linarith
  have hratio_le : ρk / s ≤ szTheta⁻¹ := by
    rw [div_le_iff₀ hs, inv_mul_eq_div, le_div_iff₀ hθ_pos]
    linarith
  have hmono : combinedEnergyF u π s ≤ (szTheta ^ 2)⁻¹ * combinedEnergyF u π ρk := by
    have h1 := combinedEnergyF_mono_scale hsw hs hs_le_ρk (by linarith)
    have hsq : (ρk / s) ^ 2 ≤ (szTheta ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hratio_le 2
    exact h1.trans (mul_le_mul_of_nonneg_right hsq
      (combinedEnergyF_nonneg u π (hs.trans_le hs_le_ρk).le))
  have hsqrt_k : Real.sqrt szTheta ^ k ≤ Real.sqrt (2 / szTheta) * s ^ (1 / 2 : ℝ) := by
    have hθk_lt : szTheta ^ k ≤ 2 / szTheta * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ_pos]
      rw [hm_eq, pow_succ'] at hm_lt
      linarith
    calc Real.sqrt szTheta ^ k = Real.sqrt (szTheta ^ k) := sqrt_pow_eq hθ_pos.le k
      _ ≤ Real.sqrt (2 / szTheta * s) := Real.sqrt_le_sqrt hθk_lt
      _ = Real.sqrt (2 / szTheta) * s ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s]
  have hiter := combinedEnergyF_iter hsw hB k
  have hhalf := combinedEnergyF_half_le hsw hM
  have hF_half_nn : 0 ≤ combinedEnergyF u π (1 / 2) :=
    combinedEnergyF_nonneg u π (by norm_num)
  have hstep1 :
      Real.sqrt szTheta ^ k * combinedEnergyF u π (1 / 2) ≤
        Real.sqrt (2 / szTheta) * (localEnergyConst * (1 + 3 * M₀) + 4 * M₀) *
          s ^ (1 / 2 : ℝ) := by
    calc Real.sqrt szTheta ^ k * combinedEnergyF u π (1 / 2)
        ≤ (Real.sqrt (2 / szTheta) * s ^ (1 / 2 : ℝ)) *
            (localEnergyConst * (1 + 3 * M₀) + 4 * M₀) :=
          mul_le_mul hsqrt_k hhalf hF_half_nn (by positivity)
      _ = Real.sqrt (2 / szTheta) * (localEnergyConst * (1 + 3 * M₀) + 4 * M₀) *
            s ^ (1 / 2 : ℝ) := by ring
  have hcomb : combinedEnergyF u π ρk ≤
      Real.sqrt (2 / szTheta) * (localEnergyConst * (1 + 3 * M₀) + 4 * M₀) *
        s ^ (1 / 2 : ℝ) + szK0 / (1 - Real.sqrt szTheta) * (B ^ 2 + B ^ 6) :=
    hiter.trans (add_le_add hstep1 le_rfl)
  calc combinedEnergyF u π s
      ≤ (szTheta ^ 2)⁻¹ * combinedEnergyF u π ρk := hmono
    _ ≤ (szTheta ^ 2)⁻¹ *
          (Real.sqrt (2 / szTheta) * (localEnergyConst * (1 + 3 * M₀) + 4 * M₀) *
            s ^ (1 / 2 : ℝ) + szK0 / (1 - Real.sqrt szTheta) * (B ^ 2 + B ^ 6)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = szCF1 M₀ * s ^ (1 / 2 : ℝ) + szCF2 * (B ^ 2 + B ^ 6) := by
        unfold szCF1 szCF2; ring

/-! ### Full origin bound and translation to arbitrary centers -/

private def szFinalConst (M₀ : ℝ) : ℝ :=
  1 + (1 + Real.sqrt 2) * szCF1 M₀ + 32 * M₀ +
    (2 * szCF2 + 27 / 256 * l4GagliardoVelConst ^ 4)

private lemma szFinalConst_pos {M₀ : ℝ} (hM₀ : 0 ≤ M₀) : 0 < szFinalConst M₀ := by
  have := szCF1_nonneg hM₀
  have := szCF2_nonneg
  have := l4GagliardoVelConst_pos
  unfold szFinalConst
  positivity

private lemma origin_sereginZhou_bound {M₀ B : ℝ} (hM₀ : 0 ≤ M₀)
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u)
    (hM : scaledL3VelC u (0, 0) 1 + scaledPressureD π (0, 0) 1 ≤ M₀)
    {r₀ r : ℝ} (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hr_pos : 0 < r) (hr_lt : r < r₀) :
    HasSliceL2BoundOn u (0, 0) r ∧
      scaledEnergyA u (0, 0) r + scaledL3VelC u (0, 0) r +
        scaledPressureD π (0, 0) r + scaledDirichletE u (0, 0) r ≤
        szFinalConst M₀ * (r₀ ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6) := by
  have hr_half : r ≤ 1 / 2 := by linarith
  have hB_nn : 0 ≤ B := (hasLocalL4GagliardoBoundOn_iff.mp hB).1
  refine ⟨hasSliceL2BoundOn_origin_of_suitable hsw hr_pos (by linarith), ?_⟩
  have hFr :
      combinedEnergyF u π r ≤ szCF1 M₀ * r₀ ^ (1 / 2 : ℝ) + szCF2 * (B ^ 2 + B ^ 6) := by
    have h1 := combinedEnergyF_le_of_le_half hsw hB hM hr_pos hr_half
    have hpow := Real.rpow_le_rpow hr_pos.le hr_lt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hcf1 := szCF1_nonneg hM₀
    have hmul := mul_le_mul_of_nonneg_left hpow hcf1
    linarith
  have hCr :
      scaledL3VelC u (0, 0) r ≤
        (Real.sqrt 2 * szCF1 M₀ + 32 * M₀) * r₀ ^ (1 / 2 : ℝ) +
          (szCF2 + 27 / 256 * l4GagliardoVelConst ^ 4) * (B ^ 2 + B ^ 6) := by
    rcases le_or_gt r (1 / 4) with hr_q | hr_q
    · have h2r_pos : 0 < 2 * r := by positivity
      have h2r_half : 2 * r ≤ 1 / 2 := by linarith
      have hC0 := scaledL3VelC_le_of_gagliardo hsw hB hr_pos (by linarith)
      have hAE2_nn :
          0 ≤ scaledEnergyA u (0, 0) (2 * r) + scaledDirichletE u (0, 0) (2 * r) :=
        add_nonneg (scaledEnergyA_nonneg u (0, 0) h2r_pos.le)
          (scaledDirichletE_nonneg u (0, 0) h2r_pos.le)
      have hy := young_three_fourths one_pos
        (show 0 ≤ l4GagliardoVelConst * B ^ (3 / 2 : ℝ) by
          have := l4GagliardoVelConst_pos; positivity)
        hAE2_nn
      have hBpow : (l4GagliardoVelConst * B ^ (3 / 2 : ℝ)) ^ (4 : ℕ) =
          l4GagliardoVelConst ^ 4 * B ^ 6 := by
        rw [mul_pow, ← Real.rpow_natCast (B ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hB_nn,
          ← Real.rpow_natCast B 6]
        norm_num
      rw [hBpow] at hy
      have hAE2_le_F2 :
          scaledEnergyA u (0, 0) (2 * r) + scaledDirichletE u (0, 0) (2 * r) ≤
            combinedEnergyF u π (2 * r) := by
        unfold combinedEnergyF
        linarith [scaledPressureD_nonneg π (0, 0) (2 * r)]
      have hF2 := combinedEnergyF_le_of_le_half hsw hB hM h2r_pos h2r_half
      have h2r_pow : (2 * r) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * r₀ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr_pos.le hr_lt.le (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (Real.sqrt_nonneg 2)
      have hterm1 : szCF1 M₀ * (2 * r) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 2 * szCF1 M₀ * r₀ ^ (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h2r_pow (szCF1_nonneg hM₀)
        linarith
      have hterm2 : 0 ≤ 32 * M₀ * r₀ ^ (1 / 2 : ℝ) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hr₀_pos.le _)
      have hterm3 : 0 ≤ 27 / 256 * l4GagliardoVelConst ^ 4 * B ^ 2 := by
        have := l4GagliardoVelConst_pos; positivity
      have hy' :
          l4GagliardoVelConst * B ^ (3 / 2 : ℝ) *
              (scaledEnergyA u (0, 0) (2 * r) +
                scaledDirichletE u (0, 0) (2 * r)) ^ (3 / 4 : ℝ) ≤
            (scaledEnergyA u (0, 0) (2 * r) + scaledDirichletE u (0, 0) (2 * r)) +
              27 / 256 * l4GagliardoVelConst ^ 4 * B ^ 6 := by
        have h1 : (27 : ℝ) / (256 * 1 ^ 3) = 27 / 256 := by norm_num
        rw [one_mul, h1] at hy
        linarith
      have hdist :
          (Real.sqrt 2 * szCF1 M₀ + 32 * M₀) * r₀ ^ (1 / 2 : ℝ) +
            (szCF2 + 27 / 256 * l4GagliardoVelConst ^ 4) * (B ^ 2 + B ^ 6) =
          Real.sqrt 2 * szCF1 M₀ * r₀ ^ (1 / 2 : ℝ) + 32 * M₀ * r₀ ^ (1 / 2 : ℝ) +
            szCF2 * (B ^ 2 + B ^ 6) + 27 / 256 * l4GagliardoVelConst ^ 4 * B ^ 2 +
            27 / 256 * l4GagliardoVelConst ^ 4 * B ^ 6 := by ring
      linarith [hC0, hy', hAE2_le_F2, hF2, hterm1, hterm2, hterm3, hdist]
    · have hu3 := integrableOn_unitParabolicCyl_norm_pow_three_of_suitable hsw one_pos le_rfl
      have hmono := scaledL3VelC_mono_scale hr_pos (by linarith : r ≤ 1) hu3
      have hinv_le : (1 / r) ^ 2 ≤ 16 := by
        have h1 : 1 / r ≤ 4 := by
          rw [div_le_iff₀ hr_pos]
          linarith
        have h2 : (1 / r) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith
      have hC1_le : scaledL3VelC u (0, 0) 1 ≤ M₀ := by
        linarith [scaledPressureD_nonneg π (0, 0) 1]
      have hCr_le_16M : scaledL3VelC u (0, 0) r ≤ 16 * M₀ := by
        calc scaledL3VelC u (0, 0) r ≤ (1 / r) ^ 2 * scaledL3VelC u (0, 0) 1 := hmono
          _ ≤ 16 * M₀ :=
              mul_le_mul hinv_le hC1_le (scaledL3VelC_nonneg u (0, 0) 1) (by norm_num)
      have hhalf_le : 1 / 2 ≤ r₀ ^ (1 / 2 : ℝ) := by
        have h1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ r₀ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        have h2 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
          rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        linarith
      have h16M_le : 16 * M₀ ≤ 32 * M₀ * r₀ ^ (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hhalf_le (show 0 ≤ 32 * M₀ by positivity)
        linarith
      have ht1 : 0 ≤ Real.sqrt 2 * szCF1 M₀ * r₀ ^ (1 / 2 : ℝ) := by
        have := szCF1_nonneg hM₀; positivity
      have ht2 : 0 ≤ (szCF2 + 27 / 256 * l4GagliardoVelConst ^ 4) * (B ^ 2 + B ^ 6) := by
        have := szCF2_nonneg; have := l4GagliardoVelConst_pos; positivity
      have hdist :
          (Real.sqrt 2 * szCF1 M₀ + 32 * M₀) * r₀ ^ (1 / 2 : ℝ) =
            Real.sqrt 2 * szCF1 M₀ * r₀ ^ (1 / 2 : ℝ) +
              32 * M₀ * r₀ ^ (1 / 2 : ℝ) := by ring
      linarith [hCr_le_16M, h16M_le, ht1, ht2, hdist]
  have hsum_eq :
      scaledEnergyA u (0, 0) r + scaledL3VelC u (0, 0) r +
        scaledPressureD π (0, 0) r + scaledDirichletE u (0, 0) r =
        combinedEnergyF u π r + scaledL3VelC u (0, 0) r := by
    unfold combinedEnergyF; ring
  rw [hsum_eq]
  set A₁ : ℝ := (1 + Real.sqrt 2) * szCF1 M₀ + 32 * M₀
  set A₂ : ℝ := 2 * szCF2 + 27 / 256 * l4GagliardoVelConst ^ 4
  have hA₁_nn : 0 ≤ A₁ := by have := szCF1_nonneg hM₀; positivity
  have hA₂_nn : 0 ≤ A₂ := by have := szCF2_nonneg; have := l4GagliardoVelConst_pos; positivity
  have hfinal : szFinalConst M₀ = 1 + A₁ + A₂ := by
    unfold szFinalConst; dsimp only [A₁, A₂]; ring
  have hA₁_le : A₁ ≤ szFinalConst M₀ := by linarith
  have hA₂_le : A₂ ≤ szFinalConst M₀ := by linarith
  have hsum_le :
      combinedEnergyF u π r + scaledL3VelC u (0, 0) r ≤
        A₁ * r₀ ^ (1 / 2 : ℝ) + A₂ * (B ^ 2 + B ^ 6) := by
    have h1 :
        szCF1 M₀ * r₀ ^ (1 / 2 : ℝ) +
            (Real.sqrt 2 * szCF1 M₀ + 32 * M₀) * r₀ ^ (1 / 2 : ℝ) =
          A₁ * r₀ ^ (1 / 2 : ℝ) := by dsimp only [A₁]; ring
    have h2 : szCF2 * (B ^ 2 + B ^ 6) +
        (szCF2 + 27 / 256 * l4GagliardoVelConst ^ 4) * (B ^ 2 + B ^ 6) =
        A₂ * (B ^ 2 + B ^ 6) := by dsimp only [A₂]; ring
    linarith [hFr, hCr, h1, h2]
  have hbound1 := mul_le_mul_of_nonneg_right hA₁_le (Real.rpow_nonneg hr₀_pos.le (1 / 2 : ℝ))
  have hbound2 := mul_le_mul_of_nonneg_right hA₂_le (show 0 ≤ B ^ 2 + B ^ 6 by positivity)
  have hrhs_eq :
      szFinalConst M₀ * r₀ ^ (1 / 2 : ℝ) + szFinalConst M₀ * (B ^ 2 + B ^ 6) =
        szFinalConst M₀ * (r₀ ^ (1 / 2 : ℝ) + B ^ 2 + B ^ 6) := by ring
  linarith [hsum_le, hbound1, hbound2, hrhs_eq]

/-- Complete proof under standard Lean axioms of the Seregin–Zhou local scaled energy bound at
unit reference
cylinder scale (`IncompressibleNavierStokes.sereginZhou_scaledEnergy_bound`). -/
theorem sereginZhou_scaledEnergy_bound_proof {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ c : ℝ, 0 < c ∧ SereginZhouScaledEnergyClause M₀ c := by
  refine ⟨szFinalConst M₀, szFinalConst_pos hM₀, sereginZhouScaledEnergyClause_iff.mpr ?_⟩
  intro t₁ t₂ B u π hsw hB z₀ ht₁ ht₂ hM r₀ r hr₀_pos hr₀_half hr_pos hr_lt
  let u' : Spacetime3 → Vec3 := fun z ↦ u (translateSpacetime z₀ z)
  let π' : Spacetime3 → ℝ := fun z ↦ π (translateSpacetime z₀ z)
  have hsw_tr : IsSuitableWeakSolutionOn Set.univ (t₁ - z₀.2) (t₂ - z₀.2) u' π' := by
    simpa only [Set.preimage_univ] using hsw.translate z₀
  have hsw' : IsSuitableWeakSolutionOn Set.univ (-1) 0 u' π' :=
    hsw_tr.mono isOpen_univ Subset.rfl (by norm_num) (by linarith) (by linarith)
  have hB' : HasLocalL4GagliardoBoundOn (-1) 0 B u' := by
    obtain ⟨hB_nn, hae⟩ := hasLocalL4GagliardoBoundOn_iff.mp (hB.translate z₀)
    exact hasLocalL4GagliardoBoundOn_iff.mpr ⟨hB_nn,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith) (by linarith)) hae⟩
  have hz₀ : translateSpacetime z₀ (0, 0) = z₀ := by
    ext <;> simp [translateSpacetime_def]
  have hM' : scaledL3VelC u' (0, 0) 1 + scaledPressureD π' (0, 0) 1 ≤ M₀ := by
    simpa only [u', π', scaledL3VelC_translate, scaledPressureD_translate, hz₀] using hM
  obtain ⟨hbdd', hineq'⟩ :=
    origin_sereginZhou_bound hM₀ hsw' hB' hM' hr₀_pos hr₀_half hr_pos hr_lt
  refine ⟨?_, ?_⟩
  · simpa only [u', hasSliceL2BoundOn_translate_iff, hz₀] using hbdd'
  · simpa only [u', π', scaledEnergyA_translate, scaledL3VelC_translate,
      scaledPressureD_translate, scaledDirichletE_translate, hz₀] using hineq'

end IncompressibleNavierStokes

end
