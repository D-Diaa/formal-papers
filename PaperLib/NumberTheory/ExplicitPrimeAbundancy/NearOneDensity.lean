module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBox

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyLargeValues
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.NearOneDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFourthMoment
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

/-!
# Unconditional Near-One Zero-Density Estimate for the Riemann Zeta Function

Proves an unconditional near-one zero-density estimate `RiemannZeta.exists_near_one_zero_density`
with exponent `11 / 5`: there exist absolute constants `C > 0` and `B ≥ 0` such that for all
`3 ≤ T` and all `9 / 10 ≤ σ ≤ 1`,
`N(σ, T) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B`, together with its extension
`RiemannZeta.exists_near_one_zero_density_two_le` to all `2 ≤ T` and `9 / 10 ≤ σ`.

Using `X = T ^ (1 / 40)` and `Y = T ^ (11 / 20)` from `NearOneDetection`, every Type I dyadic
block `(N, 2N]` on `(⌊X⌋, ⌈Y (log T)^2⌉]` raises to a power `k ∈ [2, 35]` landing in
`[T ^ (7 / 10), 2 ^ 37 * T ^ (11 / 10) * (log T) ^ 4]`, where Huxley's large-values estimate gives
`M ^ (2 - 2σ) ≪ T ^ ((11 / 5)(1 - σ)) (log T) ^ 4` and `T * M ^ (4 - 6σ) ≤ T ^ ((11 / 5)(1 - σ))`
for `9 / 10 ≤ σ ≤ 1`, while Ingham's fourth-moment Type II bound contributes
`Y ^ (2 - 4σ) * X ^ 2 * T = T ^ (43 / 20 - 11σ / 5) ≤ T ^ ((11 / 5)(1 - σ))`.

## Main declarations

- `RiemannZeta.exists_near_one_zero_density`: unconditional near-one zero-density bound
  `N(σ, T) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B` for `3 ≤ T` and `9 / 10 ≤ σ ≤ 1`.
- `RiemannZeta.exists_near_one_zero_density_two_le`: extension to all `2 ≤ T` and `9 / 10 ≤ σ`.

## References

- M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. 15 (1972), 164--170.
- H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics,
  vol. 227, Springer, 1971, Chapter 12.
- A. Ivić, *The Riemann Zeta-Function*, Wiley, 1985, Chapter 11.
-/

public section

open scoped Real Topology
open Complex Filter MeasureTheory Set

namespace RiemannZeta

/-! ### Section 1: Type I Zero Count for `9 / 10 ≤ σ ≤ 1` with Exponent `11 / 5` -/

private lemma two_mul_log_sq_le_rpow_fifth {T : ℝ} (hT : Real.exp 200 ≤ T) :
    2 * (Real.log T) ^ 2 ≤ T ^ (1 / 5 : ℝ) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hL : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hstep : Real.log T / 30 ≤ Real.exp (Real.log T / 30) := by
    linarith [Real.add_one_le_exp (Real.log T / 30)]
  have hpow6 : (Real.log T / 30) ^ 6 ≤ T ^ (1 / 5 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hstep 6
    have h2 : (Real.exp (Real.log T / 30)) ^ 6 = T ^ (1 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hT_pos]; congr 1; push_cast; ring
    linarith
  have h6 : 2 * (Real.log T) ^ 2 ≤ (Real.log T / 30) ^ 6 := by
    have hL4 : 2 * (30 : ℝ) ^ 6 ≤ (Real.log T) ^ 4 := by
      have h1 : (200 : ℝ) ^ 4 ≤ (Real.log T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
      norm_num at h1 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hL4 (sq_nonneg (Real.log T))
    have hdiv : (Real.log T / 30) ^ 6 = (Real.log T) ^ 4 * (Real.log T) ^ 2 / (30 : ℝ) ^ 6 := by
      ring
    rw [hdiv, le_div_iff₀ (by norm_num : (0 : ℝ) < (30 : ℝ) ^ 6)]; linarith
  linarith

private lemma exists_near_one_type_I_dyadic_pow_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (k M : ℕ) (f : ℕ → ℂ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (9 / 10 : ℝ) ≤ σ → σ ≤ 1 →
      1 ≤ k → k ≤ 35 → 1 ≤ M →
      T ^ (7 / 10 : ℝ) ≤ (M : ℝ) →
      (M : ℝ) ≤ (2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 →
      (∀ n, ‖f n‖ ≤ (iterDivCount 2 n : ℝ)) →
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, (35 * (12 * Real.log T) ^ 35)⁻¹ ≤
        ‖∑ m ∈ Finset.Ioc M (2 * M), dirichletPow f k m * (m : ℂ) ^ (-ρ)‖) →
      (S.card : ℝ) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ) := by
  obtain ⟨Chux, hChux, hhux⟩ := exists_huxley_large_values_le
  set K_V : ℝ := 35 * (12 : ℝ) ^ 35
  obtain ⟨K_G, hK_G_eq⟩ : ∃ K_G : ℝ, K_G = 2 * (4 : ℝ) ^ 4900 := ⟨_, rfl⟩
  have hK_G_pos : 0 < K_G := by rw [hK_G_eq]; positivity
  set C_B1 : ℝ := (4 * Real.exp 4) * Chux * K_G * K_V ^ 2 * (2 : ℝ) ^ 37
  set C_B2 : ℝ := (64 * Real.exp 64) * Chux * K_G ^ 3 * K_V ^ 6
  refine ⟨C_B1 + C_B2, by positivity,
    fun T σ k M f S hT hσ_lo hσ_hi hk1 hk35 hM1 hM_lo hM_hi hf hS hsep hlarge ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge2 : 2 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hlogT_ge1 : 1 ≤ Real.log T := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  set V : ℝ := (35 * (12 * Real.log T) ^ 35)⁻¹
  have hV_pos : 0 < V := by positivity
  have hV_inv : V⁻¹ = K_V * (Real.log T) ^ 35 := by
    dsimp only [V, K_V]; rw [inv_inv, mul_pow]; ring
  have h2M_le_T3 : (2 * M : ℝ) ≤ T ^ (3 : ℕ) := by
    have hlog4 : (Real.log T) ^ 4 ≤ T ^ (2 / 5 : ℝ) := by
      have h1 := two_mul_log_sq_le_rpow_fifth hT
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (T ^ (1 / 5 : ℝ)) ^ 2 = T ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
      nlinarith
    have h238 : (2 : ℝ) ^ 38 ≤ T ^ (3 / 2 : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hpow38 : (2 : ℝ) ^ 38 ≤ Real.exp 38 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2e 38
        have hexp38 : (Real.exp 1) ^ 38 = Real.exp 38 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        linarith
      have h300 : Real.exp 38 ≤ T ^ (3 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
      exact hpow38.trans h300
    calc (2 * M : ℝ) ≤ 2 * ((2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4) := by linarith
      _ = (2 : ℝ) ^ 38 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by ring
      _ ≤ T ^ (3 / 2 : ℝ) * T ^ (11 / 10 : ℝ) * T ^ (2 / 5 : ℝ) := by gcongr
      _ = T ^ (3 : ℕ) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_natCast]
          congr 1; norm_num
  have hlog2M : 1 + Real.log (2 * M : ℝ) ≤ 4 * Real.log T := by
    have h1 : Real.log (2 * M : ℝ) ≤ 3 * Real.log T := by
      calc Real.log (2 * M : ℝ) ≤ Real.log (T ^ (3 : ℕ)) :=
            Real.log_le_log (by positivity) h2M_le_T3
        _ = 3 * Real.log T := by rw [Real.log_pow]; push_cast; rfl
    linarith
  set b : ℕ → ℂ := dirichletPow f k
  set G₀ : ℝ := ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
  have hG₀_le : G₀ ≤ K_G * (Real.log T) ^ 4900 * (M : ℝ) ^ (1 - 2 * σ) := by
    have hpow_le : (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1) ≤ (4 * Real.log T) ^ 4900 := by
      have hk2 : k ^ 2 ≤ 1225 := by nlinarith
      have hexp_le : 4 * k ^ 2 - 1 ≤ 4900 := by omega
      have h1 : 1 ≤ 1 + Real.log (2 * M : ℝ) := by
        have : (1 : ℝ) ≤ (2 * M : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
        linarith [Real.log_nonneg this]
      calc (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1)
          ≤ (1 + Real.log (2 * M : ℝ)) ^ 4900 := pow_le_pow_right₀ h1 hexp_le
        _ ≤ (4 * Real.log T) ^ 4900 := pow_le_pow_left₀ (by linarith) hlog2M 4900
    have hsum_b := sum_norm_sq_dirichletPow_le hf hk1 hM1
    calc G₀ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (M : ℝ) ^ (-2 * σ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ioc] at hm
          have hle : (m : ℝ) ^ (-2 * σ) ≤ (M : ℝ) ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hm.1.le) (by linarith)
          exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2) * (M : ℝ) ^ (-2 * σ) := (Finset.sum_mul ..).symm
      _ ≤ ((2 * M : ℝ) * (1 + Real.log (2 * M : ℝ)) ^ (4 * k ^ 2 - 1)) * (M : ℝ) ^ (-2 * σ) :=
          mul_le_mul_of_nonneg_right hsum_b (by positivity)
      _ ≤ ((2 * M : ℝ) * (4 * Real.log T) ^ 4900) * (M : ℝ) ^ (-2 * σ) := by gcongr
      _ = (2 * (4 : ℝ) ^ 4900) * (Real.log T) ^ 4900 * ((M : ℝ) * (M : ℝ) ^ (-2 * σ)) := by
          rw [mul_pow]; ac_rfl
      _ = K_G * (Real.log T) ^ 4900 * (M : ℝ) ^ (1 - 2 * σ) := by
          rw [hK_G_eq, show (M : ℝ) * (M : ℝ) ^ (-2 * σ) = (M : ℝ) ^ (1 - 2 * σ) by
            rw [show (1 - 2 * σ : ℝ) = -2 * σ + 1 by ring, Real.rpow_add_one hM_pos.ne', mul_comm]]
  have hM_2m2s : (M : ℝ) ^ (2 - 2 * σ) ≤
      (2 : ℝ) ^ 37 * (Real.log T) ^ 4 * T ^ ((11 / 5 : ℝ) * (1 - σ)) := by
    have he_nn : 0 ≤ 2 - 2 * σ := by linarith
    have he_le1 : 2 - 2 * σ ≤ 1 := by linarith
    have hfac_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 37 * (Real.log T) ^ 4 := by
      have h1 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ hlogT_ge1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 37 := by norm_num
      nlinarith
    calc (M : ℝ) ^ (2 - 2 * σ)
        ≤ ((2 : ℝ) ^ 37 * (Real.log T) ^ 4 * T ^ (11 / 10 : ℝ)) ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow hM_pos.le (by linarith) he_nn
      _ = ((2 : ℝ) ^ 37 * (Real.log T) ^ 4) ^ (2 - 2 * σ) *
            (T ^ (11 / 10 : ℝ)) ^ (2 - 2 * σ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((2 : ℝ) ^ 37 * (Real.log T) ^ 4) ^ (1 : ℝ) * T ^ ((11 / 5 : ℝ) * (1 - σ)) := by
          rw [← Real.rpow_mul hT_pos.le,
            show (11 / 10 : ℝ) * (2 - 2 * σ) = (11 / 5 : ℝ) * (1 - σ) by ring]
          gcongr
      _ = (2 : ℝ) ^ 37 * (Real.log T) ^ 4 * T ^ ((11 / 5 : ℝ) * (1 - σ)) := by rw [Real.rpow_one]
  have him_inj : ∀ S' : Finset ℂ, S' ⊆ S →
      (S'.image Complex.im).card = S'.card ∧
      (∀ t ∈ S'.image Complex.im, |t| ≤ T) ∧
      (∀ t₁ ∈ S'.image Complex.im, ∀ t₂ ∈ S'.image Complex.im, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) := by
    intro S' hS'
    refine ⟨Finset.card_image_of_injOn fun ρ₁ h₁ ρ₂ h₂ heq ↦ ?_, fun t ht ↦ ?_,
      fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
    · by_contra hne
      have := hsep ρ₁ (hS' h₁) ρ₂ (hS' h₂) hne
      rw [heq, sub_self, abs_zero] at this; linarith
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht; exact (hS ρ (hS' hρ)).2.2
    · obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp ht₂
      exact hsep ρ₁ (hS' hρ₁) ρ₂ (hS' hρ₂) fun h ↦ hne (congrArg Complex.im h)
  have hshift := card_large_values_shift_le (M := M) hM1 (σ := σ) (V := V)
    (A := Chux * (Real.log T) ^ 2 * (M : ℝ))
    (B := Chux * (Real.log T) ^ 2 * (M : ℝ) * T)
    hV_pos (by positivity) (by positivity) (b := b) (S := S)
    (fun ρ hρ ↦ ⟨(hS ρ hρ).1, by linarith [(hS ρ hρ).2.1]⟩) hlarge (fun j ↦ ?_)
  · have hM_mul : (M : ℝ) * (M : ℝ) ^ (1 - 2 * σ) = (M : ℝ) ^ (2 - 2 * σ) := by
      rw [show (2 - 2 * σ : ℝ) = (1 - 2 * σ) + 1 by ring, Real.rpow_add_one hM_pos.ne', mul_comm]
    have hterm1 : (4 * Real.exp 4) * (Chux * (Real.log T) ^ 2 * (M : ℝ)) * (G₀ / V ^ 2) ≤
        C_B1 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 15000 := by
      have hlog_mono : (Real.log T) ^ 4976 ≤ (Real.log T) ^ 15000 :=
        pow_le_pow_right₀ hlogT_ge1 (by norm_num)
      calc (4 * Real.exp 4) * (Chux * (Real.log T) ^ 2 * (M : ℝ)) * (G₀ / V ^ 2)
          = (4 * Real.exp 4) * Chux * (Real.log T) ^ 2 * (M : ℝ) * G₀ * (V⁻¹) ^ 2 := by
            rw [div_eq_mul_inv, inv_pow]; ring
        _ ≤ (4 * Real.exp 4) * Chux * (Real.log T) ^ 2 * (M : ℝ) *
              (K_G * (Real.log T) ^ 4900 * (M : ℝ) ^ (1 - 2 * σ)) *
              (K_V * (Real.log T) ^ 35) ^ 2 := by rw [hV_inv]; gcongr
        _ = (4 * Real.exp 4) * Chux * K_G * K_V ^ 2 *
              ((M : ℝ) * (M : ℝ) ^ (1 - 2 * σ)) * (Real.log T) ^ 4972 := by ring
        _ ≤ (4 * Real.exp 4) * Chux * K_G * K_V ^ 2 *
              ((2 : ℝ) ^ 37 * (Real.log T) ^ 4 * T ^ ((11 / 5 : ℝ) * (1 - σ))) *
              (Real.log T) ^ 4972 := by rw [hM_mul]; gcongr
        _ = C_B1 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4976 := by
            dsimp only [C_B1]; ring
        _ ≤ C_B1 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 15000 := by gcongr
    have hterm2 : (64 * Real.exp 64) * (Chux * (Real.log T) ^ 2 * (M : ℝ) * T) *
        (G₀ ^ 3 / V ^ 6) ≤ C_B2 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 15000 := by
      have hM_4m6s : T * ((M : ℝ) * ((M : ℝ) ^ (1 - 2 * σ)) ^ 3) ≤
          T ^ ((11 / 5 : ℝ) * (1 - σ)) := by
        have hpow : (M : ℝ) * ((M : ℝ) ^ (1 - 2 * σ)) ^ 3 = (M : ℝ) ^ (4 - 6 * σ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le,
            show (4 - 6 * σ : ℝ) = (1 - 2 * σ) * (3 : ℕ) + 1 by push_cast; ring,
            Real.rpow_add_one hM_pos.ne', mul_comm]
        rw [hpow]
        have h1 : (M : ℝ) ^ (4 - 6 * σ) ≤ (T ^ (7 / 10 : ℝ)) ^ (4 - 6 * σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hM_lo (by linarith)
        rw [← Real.rpow_mul hT_pos.le] at h1
        calc T * (M : ℝ) ^ (4 - 6 * σ)
            ≤ T * T ^ ((7 / 10 : ℝ) * (4 - 6 * σ)) := mul_le_mul_of_nonneg_left h1 hT_pos.le
          _ = T ^ ((7 / 10 : ℝ) * (4 - 6 * σ) + 1) := by
              rw [Real.rpow_add_one hT_pos.ne', mul_comm]
          _ ≤ T ^ ((11 / 5 : ℝ) * (1 - σ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hG₀_nn : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hlog_mono : (Real.log T) ^ 14912 ≤ (Real.log T) ^ 15000 :=
        pow_le_pow_right₀ hlogT_ge1 (by norm_num)
      calc (64 * Real.exp 64) * (Chux * (Real.log T) ^ 2 * (M : ℝ) * T) * (G₀ ^ 3 / V ^ 6)
          = (64 * Real.exp 64) * Chux * (Real.log T) ^ 2 * (M : ℝ) * T * G₀ ^ 3 * (V⁻¹) ^ 6 := by
            rw [div_eq_mul_inv, inv_pow]; ring
        _ ≤ (64 * Real.exp 64) * Chux * (Real.log T) ^ 2 * (M : ℝ) * T *
              (K_G * (Real.log T) ^ 4900 * (M : ℝ) ^ (1 - 2 * σ)) ^ 3 *
              (K_V * (Real.log T) ^ 35) ^ 6 := by rw [hV_inv]; gcongr
        _ = C_B2 * (T * ((M : ℝ) * ((M : ℝ) ^ (1 - 2 * σ)) ^ 3)) *
              (Real.log T) ^ 14912 := by
            dsimp only [C_B2]; ring
        _ ≤ C_B2 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 15000 := by gcongr
    have hS_le : (S.card : ℝ) ≤
        (4 * Real.exp 4) * (Chux * (Real.log T) ^ 2 * (M : ℝ)) * (G₀ / V ^ 2) +
        (64 * Real.exp 64) * (Chux * (Real.log T) ^ 2 * (M : ℝ) * T) * (G₀ ^ 3 / V ^ 6) :=
      hshift
    linarith
  · dsimp only
    set a_j : ℕ → ℂ := fun m ↦
      b m * (m : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) ^ j
    set V_j : ℝ := (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) * V
    set S_j : Finset ℂ := S.filter fun ρ ↦
      V_j ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖
    have hV_j_pos : 0 < V_j := by
      dsimp only [V_j]; exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
        (by positivity)) hV_pos
    obtain ⟨hcard_j, hT_j, hsep_j⟩ := him_inj S_j (Finset.filter_subset _ S)
    have hhux_j := hhux T M a_j (S_j.image Complex.im) V_j hT_ge2 hM1 hV_j_pos hT_j hsep_j
      (fun t ht ↦ by
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
        exact (Finset.mem_filter.mp hρ).2)
    rw [hcard_j] at hhux_j
    calc (S_j.card : ℝ)
        ≤ Chux * (Real.log T) ^ 2 *
            ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) * (M : ℝ) / V_j ^ 2 +
             (∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) ^ 3 * (M : ℝ) * T / V_j ^ 6) := hhux_j
      _ = Chux * (Real.log T) ^ 2 * (M : ℝ) *
            ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) / V_j ^ 2) +
          Chux * (Real.log T) ^ 2 * (M : ℝ) * T *
            ((∑ m ∈ Finset.Ioc M (2 * M), ‖a_j m‖ ^ 2) ^ 3 / V_j ^ 6) := by ring

private lemma sum_Ioc_dyadic_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (A L : ℕ) :
    ∑ n ∈ Finset.Ioc A (A * 2 ^ L), f n =
      ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ioc (A * 2 ^ j) (2 * (A * 2 ^ j)), f n := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle1 : A ≤ A * 2 ^ L := Nat.le_mul_of_pos_right A (by positivity)
    have hle2 : A * 2 ^ L ≤ A * 2 ^ (L + 1) :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))
    have heq : 2 * (A * 2 ^ L) = A * 2 ^ (L + 1) := by ring
    rw [heq, Finset.sum_Ioc_consecutive f hle1 hle2]

private lemma exists_near_one_type_I_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (9 / 10 : ℝ) ≤ σ → σ ≤ 1 →
      let X : ℝ := T ^ (1 / 40 : ℝ)
      let Y : ℝ := T ^ (11 / 20 : ℝ)
      let X₀ : ℕ := Nat.floor X
      let U : ℕ := Nat.ceil (Y * (Real.log T) ^ 2)
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, (1 / 4 : ℝ) ≤
        ‖∑ n ∈ Finset.Ioc X₀ U,
          (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖) →
      (S.card : ℝ) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15001 : ℕ) := by
  classical
  obtain ⟨Cpow, hCpow, hpow_bd⟩ := exists_near_one_type_I_dyadic_pow_card_le
  refine ⟨105 * Cpow, by positivity, ?_⟩
  intro T σ S hT hσ_lo hσ_hi X Y X₀ U hS hsep hI
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hY_pos : 0 < Y := by positivity
  have hX_ge : Real.exp 5 ≤ X := by
    dsimp only [X]; rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hX_ge4 : 4 ≤ X := by linarith [Real.add_one_le_exp 5]
  have hX₀_ge1 : 1 ≤ X₀ := Nat.le_floor (by norm_num; linarith)
  have hX₀_rpow : T ^ (1 / 50 : ℝ) ≤ (X₀ : ℝ) := by
    have hT200 : 2 ≤ T ^ (1 / 200 : ℝ) := by
      have h1 : Real.exp 1 ≤ T ^ (1 / 200 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp 1]
    have hX_half : X / 2 ≤ (X₀ : ℝ) := by
      have h1 : X - 1 < (X₀ : ℝ) := Nat.sub_one_lt_floor X
      linarith
    have hmul : T ^ (1 / 50 : ℝ) * 2 ≤ X := by
      calc T ^ (1 / 50 : ℝ) * 2 ≤ T ^ (1 / 50 : ℝ) * T ^ (1 / 200 : ℝ) := by gcongr
        _ = T ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    linarith
  have hYlog_ge1 : 1 ≤ Y * (Real.log T) ^ 2 := by
    have h1 : 1 ≤ Y := Real.one_le_rpow (by linarith [Real.add_one_le_exp 200]) (by norm_num)
    have h2 : 1 ≤ (Real.log T) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hU_le_2Y : (U : ℝ) ≤ 2 * Y * (Real.log T) ^ 2 := by
    have h1 : (U : ℝ) < Y * (Real.log T) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hU_le_T : (U : ℝ) ≤ T := by
    have h1 := two_mul_log_sq_le_rpow_fifth hT
    calc (U : ℝ) ≤ Y * (2 * (Real.log T) ^ 2) := by linarith
      _ ≤ Y * T ^ (1 / 5 : ℝ) := by gcongr
      _ = T ^ (3 / 4 : ℝ) := by dsimp only [Y]; rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      _ ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 200]) (by norm_num)
      _ = T := Real.rpow_one T
  set L : ℕ := Nat.log 2 U + 1
  have hL_le : (L : ℝ) ≤ 3 * Real.log T := by
    have hU_pos : 1 ≤ U := Nat.le_ceil _ |> fun h ↦ by
      have : (1 : ℝ) ≤ (U : ℝ) := hYlog_ge1.trans h; exact_mod_cast this
    have h2pow : (2 : ℝ) ^ (Nat.log 2 U) ≤ (U : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_nat : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log T := by
      have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 U)) ≤ Real.log T :=
        Real.log_le_log (by positivity) (h2pow.trans hU_le_T)
      rwa [Real.log_pow] at h1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnat_le : (Nat.log 2 U : ℝ) ≤ 2 * Real.log T := by nlinarith
    dsimp only [L]; push_cast; linarith
  have hU_lt_X₀L : U ≤ X₀ * 2 ^ L := by
    have h1 : U < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two U
    have h2 : 2 ^ L ≤ X₀ * 2 ^ L := Nat.le_mul_of_pos_left _ hX₀_ge1
    omega
  set g : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc X₀ U then
    mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hg_bd : ∀ n, ‖g n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
    dsimp only [g]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-(n : ℝ) / Y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) hY_pos.le)
      calc ‖mollifierConv X₀ n‖ * Real.exp (-(n : ℝ) / Y)
          ≤ ‖mollifierConv X₀ n‖ * 1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
        _ = ‖mollifierConv X₀ n‖ := mul_one _
        _ ≤ (iterDivCount 2 n : ℝ) := norm_mollifierConv_le_iterDivCount X₀ n
    · simp only [norm_zero]; exact Nat.cast_nonneg _
  set J : Finset ℕ := (Finset.range L).filter fun j ↦ X₀ * 2 ^ j < U
  have hJ_card : (J.card : ℝ) ≤ 3 * Real.log T :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
      (le_of_eq (Finset.card_range L)))).trans hL_le
  have hsum_eq_J : ∀ ρ : ℂ,
      ∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ) =
      ∑ j ∈ J, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ) := by
    intro ρ
    have h1 : ∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ) =
        ∑ n ∈ Finset.Ioc X₀ (X₀ * 2 ^ L), g n * (n : ℂ) ^ (-ρ) := by
      have hsub : Finset.Ioc X₀ U ⊆ Finset.Ioc X₀ (X₀ * 2 ^ L) :=
        Finset.Ioc_subset_Ioc_right hU_lt_X₀L
      rw [← Finset.sum_subset hsub (fun n _ hn ↦ by simp only [g, hn, ↓reduceIte, zero_mul])]
      refine Finset.sum_congr rfl fun n hn ↦ by simp only [g, hn, ↓reduceIte]
    rw [h1, sum_Ioc_dyadic_split (fun n ↦ g n * (n : ℂ) ^ (-ρ)) X₀ L]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot
    have hge : U ≤ X₀ * 2 ^ j := not_lt.mp fun hlt ↦ hnot ⟨hj, hlt⟩
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hnot_mem : n ∉ Finset.Ioc X₀ U := fun h ↦ by rw [Finset.mem_Ioc] at h; omega
    simp only [g, hnot_mem, ↓reduceIte, zero_mul]
  set Sj : ℕ → Finset ℂ := fun j ↦ S.filter fun ρ ↦
    (12 * Real.log T)⁻¹ ≤
      ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖
  have hS_cov : S ⊆ J.biUnion Sj := by
    intro ρ hρ
    have h14 := hI ρ hρ
    rw [hsum_eq_J ρ] at h14
    have htri := (norm_sum_le J _).trans' h14
    by_contra hnone
    rw [Finset.mem_biUnion] at hnone
    push Not at hnone
    have hlt_all : ∀ j ∈ J,
        ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖ <
          (12 * Real.log T)⁻¹ := fun j hj ↦ by
      have hnot := hnone j hj
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact hnot hρ
    rcases J.eq_empty_or_nonempty with hJ0 | hJne
    · rw [hJ0, Finset.sum_empty] at htri; linarith
    · have hlt_sum : ∑ j ∈ J,
          ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖ <
          (J.card : ℝ) * (12 * Real.log T)⁻¹ := by
        calc ∑ j ∈ J,
              ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖
            < ∑ _j ∈ J, (12 * Real.log T)⁻¹ := Finset.sum_lt_sum_of_nonempty hJne hlt_all
          _ = (J.card : ℝ) * (12 * Real.log T)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hle14 : (J.card : ℝ) * (12 * Real.log T)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      linarith
  have hSj_bd : ∀ j ∈ J, ((Sj j).card : ℝ) ≤
      35 * Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ) := by
    intro j hj
    set N : ℕ := X₀ * 2 ^ j
    have hN_ge_X₀ : X₀ ≤ N := Nat.le_mul_of_pos_right X₀ (by positivity)
    have hN_ge1 : 1 ≤ N := hX₀_ge1.trans hN_ge_X₀
    have hN_lt_U : N < U := (Finset.mem_filter.mp hj).2
    have hN_rpow_lo : T ^ (1 / 50 : ℝ) ≤ (N : ℝ) :=
      hX₀_rpow.trans (by exact_mod_cast hN_ge_X₀)
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
        have : Real.exp 4 ≤ T ^ (1 / 50 : ℝ) := by
          rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp 4]
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hexists_k : ∃ k : ℕ, 2 ≤ k ∧ k ≤ 35 ∧
        T ^ (7 / 10 : ℝ) ≤ ((N : ℝ) ^ k) ∧
        (2 : ℝ) ^ (k - 1) * ((N : ℝ) ^ k) ≤
          (2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by
      rcases le_or_gt (T ^ (7 / 20 : ℝ)) (N : ℝ) with hN_big | hN_small
      · refine ⟨2, le_rfl, by norm_num, ?_, ?_⟩
        · calc T ^ (7 / 10 : ℝ) = (T ^ (7 / 20 : ℝ)) ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
            _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN_big 2
        · have hN_le : (N : ℝ) ≤ 2 * T ^ (11 / 20 : ℝ) * (Real.log T) ^ 2 :=
            (by exact_mod_cast hN_lt_U.le : (N : ℝ) ≤ (U : ℝ)).trans hU_le_2Y
          have hN2 : (N : ℝ) ^ 2 ≤ 4 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by
            have h1 := pow_le_pow_left₀ (by positivity) hN_le 2
            have hT11 : (T ^ (11 / 20 : ℝ)) ^ 2 = T ^ (11 / 10 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
            calc (N : ℝ) ^ 2 ≤ (2 * T ^ (11 / 20 : ℝ) * (Real.log T) ^ 2) ^ 2 := h1
              _ = 4 * (T ^ (11 / 20 : ℝ)) ^ 2 * (Real.log T) ^ 4 := by ring
              _ = 4 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by rw [hT11]
          have h8 : (2 : ℝ) ^ (2 - 1) * 4 ≤ (2 : ℝ) ^ 37 := by norm_num
          have hnn : 0 ≤ T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by positivity
          nlinarith
      · set k : ℕ := Nat.ceil ((7 / 10 : ℝ) * Real.log T / Real.log (N : ℝ))
        have hlogN_lt : Real.log (N : ℝ) < (7 / 20 : ℝ) * Real.log T := by
          have h1 := Real.log_lt_log (by positivity) hN_small
          rwa [Real.log_rpow hT_pos] at h1
        have hlogN_ge : (1 / 50 : ℝ) * Real.log T ≤ Real.log (N : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hN_rpow_lo
          rwa [Real.log_rpow hT_pos] at h1
        have hq_gt2 : 2 < (7 / 10 : ℝ) * Real.log T / Real.log (N : ℝ) := by
          rw [lt_div_iff₀ hlogN_pos]; linarith
        have hq_le35 : (7 / 10 : ℝ) * Real.log T / Real.log (N : ℝ) ≤ 35 := by
          rw [div_le_iff₀ hlogN_pos]; linarith
        have hk_ge2 : 2 ≤ k := by
          have h1 : (2 : ℝ) < (k : ℝ) := hq_gt2.trans_le (Nat.le_ceil _)
          have h2 : (2 : ℕ) < k := by exact_mod_cast h1
          omega
        have hk_le35 : k ≤ 35 := Nat.ceil_le.mpr hq_le35
        have hk_lo : T ^ (7 / 10 : ℝ) ≤ (N : ℝ) ^ k := by
          rw [Real.rpow_def_of_pos hT_pos,
            ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < N) k), Real.log_pow]
          refine Real.exp_le_exp.mpr ?_
          have h1 : (7 / 10 : ℝ) * Real.log T / Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ hlogN_pos] at h1
          linarith
        have hk_hi : (N : ℝ) ^ k ≤ T ^ (11 / 10 : ℝ) := by
          have hkm1_lt : ((k - 1 : ℕ) : ℝ) < (7 / 10 : ℝ) * Real.log T / Real.log (N : ℝ) := by
            have h1 : (k : ℝ) < (7 / 10 : ℝ) * Real.log T / Real.log (N : ℝ) + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            linarith
          have hNkm1 : (N : ℝ) ^ (k - 1) ≤ T ^ (7 / 10 : ℝ) := by
            rw [Real.rpow_def_of_pos hT_pos,
              ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < N) (k - 1)), Real.log_pow]
            refine Real.exp_le_exp.mpr ?_
            rw [lt_div_iff₀ hlogN_pos] at hkm1_lt
            linarith
          have hk_eq : k = (k - 1) + 1 := by omega
          calc (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
                conv_lhs => rw [hk_eq, pow_succ]
            _ ≤ T ^ (7 / 10 : ℝ) * T ^ (7 / 20 : ℝ) :=
                mul_le_mul hNkm1 hN_small.le (by positivity) (by positivity)
            _ = T ^ (21 / 20 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
            _ ≤ T ^ (11 / 10 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Real.add_one_le_exp 200]) (by norm_num)
        refine ⟨k, hk_ge2, hk_le35, hk_lo, ?_⟩
        have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ 37 :=
          pow_le_pow_right₀ one_le_two (by omega)
        have hlog4 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ (by linarith)
        calc (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k
            ≤ (2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) :=
              mul_le_mul h2pow hk_hi (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by
              have hnn : 0 ≤ (2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) := by positivity
              nlinarith
    obtain ⟨k, hk2, hk35, hNk_lo, hNk_hi⟩ := hexists_k
    set g_j : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc N (2 * N) then g n else 0
    have hgj_supp : ∀ n, n ∉ Finset.Ioc N (2 * N) → g_j n = 0 := fun n hn ↦ by
      simp only [g_j, hn, ↓reduceIte]
    have hgj_bd : ∀ n, ‖g_j n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
      dsimp only [g_j]; split_ifs
      · exact hg_bd n
      · simp only [norm_zero]; exact Nat.cast_nonneg _
    set Sjr : ℕ → Finset ℂ := fun r ↦ (Sj j).filter fun ρ ↦
      (35 * (12 * Real.log T) ^ 35)⁻¹ ≤
        ‖∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
          dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖
    have hSj_cov : Sj j ⊆ (Finset.range k).biUnion Sjr := by
      intro ρ hρ
      have hD_lo : (12 * Real.log T)⁻¹ ≤
          ‖∑ n ∈ Finset.Ioc N (2 * N), g_j n * (n : ℂ) ^ (-ρ)‖ := by
        have h1 := (Finset.mem_filter.mp hρ).2
        have heq : ∑ n ∈ Finset.Ioc N (2 * N), g_j n * (n : ℂ) ^ (-ρ) =
            ∑ n ∈ Finset.Ioc N (2 * N), g n * (n : ℂ) ^ (-ρ) :=
          Finset.sum_congr rfl fun n hn ↦ by simp only [g_j, hn, ↓reduceIte]
        rwa [heq]
      have hpow_lo : ((12 * Real.log T)⁻¹) ^ k ≤
          ‖∑ r ∈ Finset.range k, ∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
            dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖ := by
        have h1 : ((12 * Real.log T)⁻¹) ^ k ≤
            ‖(∑ n ∈ Finset.Ioc N (2 * N), g_j n * (n : ℂ) ^ (-ρ)) ^ k‖ := by
          rw [norm_pow]; exact pow_le_pow_left₀ (by positivity) hD_lo k
        rw [dirichletPow_eval hgj_supp (by omega : 1 ≤ k) ρ] at h1
        have hmul_pow : (2 * N) ^ k = N ^ k * 2 ^ k := by ring
        rw [hmul_pow, sum_Ioc_dyadic_split (fun m ↦ dirichletPow g_j k m * (m : ℂ) ^ (-ρ))
          (N ^ k) k] at h1
        exact h1
      have htri := hpow_lo.trans (norm_sum_le (Finset.range k) _)
      by_contra hnone
      rw [Finset.mem_biUnion] at hnone
      push Not at hnone
      have hlt_all : ∀ r ∈ Finset.range k,
          ‖∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
            dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖ < (35 * (12 * Real.log T) ^ 35)⁻¹ :=
        fun r hr ↦ by
          have hnot := hnone r hr
          rw [Finset.mem_filter] at hnot; push Not at hnot; exact hnot hρ
      have hkne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have hsum_lt : ∑ r ∈ Finset.range k,
          ‖∑ m ∈ Finset.Ioc (N ^ k * 2 ^ r) (2 * (N ^ k * 2 ^ r)),
            dirichletPow g_j k m * (m : ℂ) ^ (-ρ)‖ <
          (k : ℝ) * (35 * (12 * Real.log T) ^ 35)⁻¹ := by
        calc _ < ∑ _r ∈ Finset.range k, (35 * (12 * Real.log T) ^ 35)⁻¹ :=
              Finset.sum_lt_sum_of_nonempty hkne hlt_all
          _ = (k : ℝ) * (35 * (12 * Real.log T) ^ 35)⁻¹ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcomp : (k : ℝ) * (35 * (12 * Real.log T) ^ 35)⁻¹ ≤ ((12 * Real.log T)⁻¹) ^ k := by
        have hk35R : (k : ℝ) ≤ 35 := by exact_mod_cast hk35
        have h12 : (1 : ℝ) ≤ 12 * Real.log T := by linarith
        have hpow_mono : (12 * Real.log T) ^ k ≤ (12 * Real.log T) ^ 35 :=
          pow_le_pow_right₀ h12 hk35
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have h1 : (k : ℝ) * (12 * Real.log T) ^ k ≤ 35 * (12 * Real.log T) ^ 35 :=
          mul_le_mul hk35R hpow_mono (by positivity) (by norm_num)
        calc (k : ℝ) ≤ (k : ℝ) * ((12 * Real.log T) ^ k * ((12 * Real.log T) ^ k)⁻¹) := by
              rw [mul_inv_cancel₀ (by positivity), mul_one]
          _ = ((k : ℝ) * (12 * Real.log T) ^ k) * ((12 * Real.log T) ^ k)⁻¹ := by ring
          _ ≤ (35 * (12 * Real.log T) ^ 35) * ((12 * Real.log T) ^ k)⁻¹ := by gcongr
          _ = ((12 * Real.log T) ^ k)⁻¹ * (35 * (12 * Real.log T) ^ 35) := mul_comm _ _
      linarith
    have hSjr_bd : ∀ r ∈ Finset.range k,
        ((Sjr r).card : ℝ) ≤ Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ) := by
      intro r hr
      have hr_lt : r < k := Finset.mem_range.mp hr
      set M : ℕ := N ^ k * 2 ^ r
      have hM1 : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hN_ge1) (by positivity)
      have hM_lo : T ^ (7 / 10 : ℝ) ≤ (M : ℝ) := by
        have h1 : (N : ℝ) ^ k ≤ (M : ℝ) := by
          dsimp only [M]; push_cast
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
        exact hNk_lo.trans h1
      have hM_hi : (M : ℝ) ≤ (2 : ℝ) ^ 37 * T ^ (11 / 10 : ℝ) * (Real.log T) ^ 4 := by
        have h1 : (M : ℝ) ≤ (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ k := by
          dsimp only [M]; push_cast
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
        exact h1.trans hNk_hi
      have hSjr_sub : Sjr r ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact hpow_bd T σ k M g_j (Sjr r) hT hσ_lo hσ_hi (by omega) hk35 hM1 hM_lo hM_hi hgj_bd
        (fun ρ hρ ↦ hS ρ (hSjr_sub hρ))
        (fun ρ₁ h₁ ρ₂ h₂ hne ↦ hsep ρ₁ (hSjr_sub h₁) ρ₂ (hSjr_sub h₂) hne)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have hcard_bi : ((Sj j).card : ℝ) ≤ ∑ r ∈ Finset.range k, ((Sjr r).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_le_card hSj_cov).trans Finset.card_biUnion_le
    calc ((Sj j).card : ℝ)
        ≤ ∑ r ∈ Finset.range k, ((Sjr r).card : ℝ) := hcard_bi
      _ ≤ ∑ _r ∈ Finset.range k,
            (Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ)) :=
          Finset.sum_le_sum hSjr_bd
      _ = (k : ℝ) * (Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 35 * (Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ)) := by
          gcongr; exact_mod_cast hk35
      _ = 35 * Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ) := by ring
  have hcard_S : (S.card : ℝ) ≤ ∑ j ∈ J, ((Sj j).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hS_cov).trans Finset.card_biUnion_le
  calc (S.card : ℝ)
      ≤ ∑ j ∈ J, ((Sj j).card : ℝ) := hcard_S
    _ ≤ ∑ _j ∈ J, (35 * Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ)) :=
        Finset.sum_le_sum hSj_bd
    _ = (J.card : ℝ) *
          (35 * Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * Real.log T) *
          (35 * Cpow * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15000 : ℕ)) := by gcongr
    _ = (105 * Cpow) * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15001 : ℕ) := by
        rw [pow_succ]; ring

/-! ### Section 2: Type II Zero Count via Fourth Moment of `riemannZeta` -/

private lemma integral_exp_neg_abs : ∫ v : ℝ, Real.exp (-|v|) = 2 := by
  have hint : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_abs_mul zero_lt_one
  have hpos_int : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) = 1 := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..R, Real.exp (-v)) atTop (𝓝 1) := by
      have heq : ∀ R : ℝ, ∫ v in (0 : ℝ)..R, Real.exp (-v) = 1 - Real.exp (-R) := fun R ↦ by
        have hd : ∀ v ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-v)) v := fun v _ ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) v := (hasDerivAt_id v).neg
          have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-v) * -1) v := h1.exp
          have h3 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (-(Real.exp (-v) * -1)) v := h2.neg
          simpa using h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 R)]
        simp; ring
      simp_rw [heq]
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.sub h0
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (f := fun v : ℝ ↦ Real.exp (-v)) (b := id)
      (by
        refine (hint.integrableOn (s := Set.Ioi 0)).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
        dsimp only; rw [abs_of_pos hv])
      tendsto_id
    exact tendsto_nhds_unique hlim htend
  have hIoi : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-|v|) = 1 := by
    rw [← hpos_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [abs_of_pos hv]
  have hneg_int : ∫ v in Set.Iic (0 : ℝ), Real.exp v = 1 := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..(0 : ℝ), Real.exp v) atTop (𝓝 1) := by
      have heq : ∀ R : ℝ, ∫ v in (-R)..(0 : ℝ), Real.exp v = 1 - Real.exp (-R) := fun R ↦ by
        have hd : ∀ v ∈ Set.uIcc (-R) (0 : ℝ), HasDerivAt Real.exp (Real.exp v) v :=
          fun v _ ↦ Real.hasDerivAt_exp v
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) (-R) 0), Real.exp_zero]
      simp_rw [heq]
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.sub h0
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (b := (0 : ℝ))
      (f := Real.exp) (a := fun R : ℝ ↦ -R)
      (by
        refine (hint.integrableOn (s := Set.Iic 0)).congr_fun (fun v hv ↦ ?_) measurableSet_Iic
        dsimp only; rw [abs_of_nonpos hv, neg_neg])
      tendsto_neg_atTop_atBot
    exact tendsto_nhds_unique hlim htend
  have hIic : ∫ v in (Set.Ioi (0 : ℝ))ᶜ, Real.exp (-|v|) = 1 := by
    rw [Set.compl_Ioi, ← hneg_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
      rw [abs_of_nonpos hv, neg_neg]
  rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint, hIoi, hIic]
  norm_num

private lemma sq_integral_mul_le {a b : ℝ → ℝ}
    (ha2 : Integrable (fun v ↦ a v ^ 2)) (hb2 : Integrable (fun v ↦ b v ^ 2))
    (hab : Integrable (fun v ↦ a v * b v)) :
    (∫ v : ℝ, a v * b v) ^ 2 ≤ (∫ v : ℝ, a v ^ 2) * (∫ v : ℝ, b v ^ 2) := by
  set A : ℝ := ∫ v : ℝ, a v ^ 2
  set B : ℝ := ∫ v : ℝ, a v * b v
  set C : ℝ := ∫ v : ℝ, b v ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A + 2 * lam * B + C := fun lam ↦ by
    have hnn : 0 ≤ ∫ v : ℝ, (lam * a v + b v) ^ 2 :=
      MeasureTheory.integral_nonneg fun v ↦ sq_nonneg _
    have hexp : (fun v : ℝ ↦ (lam * a v + b v) ^ 2) =
        fun v ↦ lam ^ 2 * a v ^ 2 + (2 * lam * (a v * b v) + b v ^ 2) := by
      ext v; ring
    have hi1 := MeasureTheory.integral_add (ha2.const_mul (lam ^ 2))
      ((hab.const_mul (2 * lam)).add hb2)
    have hi2 := MeasureTheory.integral_add (hab.const_mul (2 * lam)) hb2
    dsimp only [Pi.add_apply] at hi1 hi2
    rw [hexp, hi1, hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    dsimp only [A, B, C]; linarith
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at h
      have hmul : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at h
    have hdiv : B ^ 2 / A ≤ C := by linarith
    have hmul := (div_le_iff₀ hApos).mp hdiv
    linarith

private lemma pow_four_integral_mul_exp_le {g : ℝ → ℝ}
    (h1 : Integrable (fun v ↦ g v * Real.exp (-|v|)))
    (h2 : Integrable (fun v ↦ g v ^ 2 * Real.exp (-|v|)))
    (h4 : Integrable (fun v ↦ g v ^ 4 * Real.exp (-|v|))) :
    (∫ v : ℝ, g v * Real.exp (-|v|)) ^ 4 ≤ 8 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|) := by
  have hexp_sq : ∀ v : ℝ, Real.exp (-|v| / 2) ^ 2 = Real.exp (-|v|) := fun v ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hint_exp : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_abs_mul zero_lt_one
  have hcs1 : (∫ v : ℝ, g v * Real.exp (-|v|)) ^ 2 ≤ 2 * ∫ v : ℝ, g v ^ 2 * Real.exp (-|v|) := by
    have h := sq_integral_mul_le (a := fun v ↦ g v * Real.exp (-|v| / 2))
      (b := fun v ↦ Real.exp (-|v| / 2))
      (by simpa [mul_pow, hexp_sq] using h2)
      (by simpa [hexp_sq] using hint_exp)
      (by simpa [mul_assoc, ← Real.exp_add, show ∀ v : ℝ, -|v| / 2 + -|v| / 2 = -|v| from
        fun v ↦ by ring] using h1)
    have hlhs : (fun v : ℝ ↦ g v * Real.exp (-|v| / 2) * Real.exp (-|v| / 2)) =
        fun v ↦ g v * Real.exp (-|v|) := by
      ext v; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have ha_eq : (fun v : ℝ ↦ (g v * Real.exp (-|v| / 2)) ^ 2) =
        fun v ↦ g v ^ 2 * Real.exp (-|v|) := by
      ext v; rw [mul_pow, hexp_sq]
    have hb_eq : (fun v : ℝ ↦ Real.exp (-|v| / 2) ^ 2) = fun v ↦ Real.exp (-|v|) := by
      ext v; exact hexp_sq v
    rw [hlhs, ha_eq, hb_eq, integral_exp_neg_abs] at h
    linarith
  have hcs2 : (∫ v : ℝ, g v ^ 2 * Real.exp (-|v|)) ^ 2 ≤
      2 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|) := by
    have h := sq_integral_mul_le (a := fun v ↦ g v ^ 2 * Real.exp (-|v| / 2))
      (b := fun v ↦ Real.exp (-|v| / 2))
      (by simpa [mul_pow, hexp_sq, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h4)
      (by simpa [hexp_sq] using hint_exp)
      (by simpa [mul_assoc, ← Real.exp_add, show ∀ v : ℝ, -|v| / 2 + -|v| / 2 = -|v| from
        fun v ↦ by ring] using h2)
    have hlhs : (fun v : ℝ ↦ g v ^ 2 * Real.exp (-|v| / 2) * Real.exp (-|v| / 2)) =
        fun v ↦ g v ^ 2 * Real.exp (-|v|) := by
      ext v; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have ha_eq : (fun v : ℝ ↦ (g v ^ 2 * Real.exp (-|v| / 2)) ^ 2) =
        fun v ↦ g v ^ 4 * Real.exp (-|v|) := by
      ext v; rw [mul_pow, hexp_sq]; ring
    have hb_eq : (fun v : ℝ ↦ Real.exp (-|v| / 2) ^ 2) = fun v ↦ Real.exp (-|v|) := by
      ext v; exact hexp_sq v
    rw [hlhs, ha_eq, hb_eq, integral_exp_neg_abs] at h
    linarith
  calc (∫ v : ℝ, g v * Real.exp (-|v|)) ^ 4
      = ((∫ v : ℝ, g v * Real.exp (-|v|)) ^ 2) ^ 2 := by ring
    _ ≤ (2 * ∫ v : ℝ, g v ^ 2 * Real.exp (-|v|)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = 4 * (∫ v : ℝ, g v ^ 2 * Real.exp (-|v|)) ^ 2 := by ring
    _ ≤ 4 * (2 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|)) := by gcongr
    _ = 8 * ∫ v : ℝ, g v ^ 4 * Real.exp (-|v|) := by ring

private lemma sum_exp_neg_abs_sub_le {c : ℝ} (hc : 0 < c) (t : ℝ) {S : Finset ℂ}
    (hsep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ ρ ∈ S, Real.exp (-c * |t - ρ.im|) ≤ 2 / (1 - Real.exp (-c)) := by
  classical
  set r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := hasSum_geometric_of_lt_one hr_pos.le hr_lt1
  have hside : ∀ W : Finset ℂ, W ⊆ S → (∀ ρ ∈ W, 0 ≤ t - ρ.im ∨ 0 ≤ ρ.im - t) →
      ∀ φ : ℂ → ℕ, Set.InjOn φ W → (∀ ρ ∈ W, (φ ρ : ℝ) ≤ |t - ρ.im|) →
      ∑ ρ ∈ W, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := by
    intro W _ _ φ hinj hle
    calc ∑ ρ ∈ W, Real.exp (-c * |t - ρ.im|)
        ≤ ∑ ρ ∈ W, r ^ (φ ρ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hpow : r ^ (φ ρ) = Real.exp (-c * (φ ρ : ℝ)) := by
            dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hpow]
          exact Real.exp_le_exp.mpr (by nlinarith [hle ρ hρ])
      _ = ∑ k ∈ W.image φ, r ^ k := (Finset.sum_image (by
            intro x hx y hy hxy; exact hinj hx hy hxy)).symm
      _ ≤ ∑' k : ℕ, r ^ k := hgeom.summable.sum_le_tsum _ (fun k _ ↦ pow_nonneg hr_pos.le k)
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
  set S_le : Finset ℂ := S.filter fun ρ ↦ ρ.im ≤ t
  set S_gt : Finset ℂ := S.filter fun ρ ↦ ¬ ρ.im ≤ t
  have h1 : ∑ ρ ∈ S_le, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := by
    refine hside S_le (Finset.filter_subset _ S) (fun ρ hρ ↦ Or.inl (by
      linarith [(Finset.mem_filter.mp hρ).2])) (fun ρ ↦ Nat.floor (t - ρ.im)) ?_ ?_
    · intro ρ₁ h₁ ρ₂ h₂ heq
      by_contra hne
      have hsep12 := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne
      have hnn1 : 0 ≤ t - ρ₁.im := by linarith [(Finset.mem_filter.mp h₁).2]
      have hnn2 : 0 ≤ t - ρ₂.im := by linarith [(Finset.mem_filter.mp h₂).2]
      have hlo1 := Nat.floor_le hnn1
      have hhi1 := Nat.lt_floor_add_one (t - ρ₁.im)
      have hlo2 := Nat.floor_le hnn2
      have hhi2 := Nat.lt_floor_add_one (t - ρ₂.im)
      have heqR : (Nat.floor (t - ρ₁.im) : ℝ) = (Nat.floor (t - ρ₂.im) : ℝ) := by
        exact_mod_cast heq
      have hlt : |ρ₁.im - ρ₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · intro ρ hρ
      have hnn : 0 ≤ t - ρ.im := by linarith [(Finset.mem_filter.mp hρ).2]
      rw [abs_of_nonneg hnn]
      exact Nat.floor_le hnn
  have h2 : ∑ ρ ∈ S_gt, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := by
    refine hside S_gt (Finset.filter_subset _ S) (fun ρ hρ ↦ Or.inr (by
      have := (Finset.mem_filter.mp hρ).2; linarith)) (fun ρ ↦ Nat.floor (ρ.im - t)) ?_ ?_
    · intro ρ₁ h₁ ρ₂ h₂ heq
      by_contra hne
      have hsep12 := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne
      have hnn1 : 0 ≤ ρ₁.im - t := by have := (Finset.mem_filter.mp h₁).2; linarith
      have hnn2 : 0 ≤ ρ₂.im - t := by have := (Finset.mem_filter.mp h₂).2; linarith
      have hlo1 := Nat.floor_le hnn1
      have hhi1 := Nat.lt_floor_add_one (ρ₁.im - t)
      have hlo2 := Nat.floor_le hnn2
      have hhi2 := Nat.lt_floor_add_one (ρ₂.im - t)
      have heqR : (Nat.floor (ρ₁.im - t) : ℝ) = (Nat.floor (ρ₂.im - t) : ℝ) := by
        exact_mod_cast heq
      have hlt : |ρ₁.im - ρ₂.im| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · intro ρ hρ
      have hnn : 0 ≤ ρ.im - t := by have := (Finset.mem_filter.mp hρ).2; linarith
      rw [abs_sub_comm, abs_of_nonneg hnn]
      exact Nat.floor_le hnn
  have hsplit : ∑ ρ ∈ S, Real.exp (-c * |t - ρ.im|) =
      (∑ ρ ∈ S_le, Real.exp (-c * |t - ρ.im|)) + ∑ ρ ∈ S_gt, Real.exp (-c * |t - ρ.im|) := by
    simpa [S_le, S_gt] using (Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ ρ.im ≤ t)
      (fun ρ ↦ Real.exp (-c * |t - ρ.im|))).symm
  rw [hsplit, div_eq_mul_inv]
  linarith

private lemma exists_one_add_rpow_mul_exp_neg_le (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ A * Real.exp (-c * x) ≤ C := by
  set n : ℕ := Nat.ceil A
  have hAn : A ≤ (n : ℝ) := Nat.le_ceil A
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine ⟨(2 : ℝ) ^ n * (1 + (n.factorial : ℝ) / c ^ n), by positivity, fun x hx ↦ ?_⟩
  have h1 : (1 + x) ^ A ≤ (1 + x) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hAn
  have h2 : (1 + x) ^ n ≤ (2 : ℝ) ^ n * (1 + x ^ n) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1x : (1 + x) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have hnn : 0 ≤ x ^ n := pow_nonneg hx n
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    · have h1x : (1 + x) ^ n ≤ (2 * x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      rw [mul_pow] at h1x
      have hnn : 0 ≤ (2 : ℝ) ^ n := by positivity
      nlinarith
  have hxn : x ^ n * Real.exp (-c * x) ≤ (n.factorial : ℝ) / c ^ n := by
    have hcx_nn : 0 ≤ c * x := mul_nonneg hc.le hx
    have hpow := Real.pow_div_factorial_le_exp (c * x) hcx_nn n
    rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
    rw [show -c * x = -(c * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc n)]
    linarith
  have hexp_le1 : Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc (1 + x) ^ A * Real.exp (-c * x)
      ≤ (1 + x) ^ n * Real.exp (-c * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ ((2 : ℝ) ^ n * (1 + x ^ n)) * Real.exp (-c * x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * (Real.exp (-c * x) + x ^ n * Real.exp (-c * x)) := by ring
    _ ≤ (2 : ℝ) ^ n * (1 + (n.factorial : ℝ) / c ^ n) := by gcongr

private lemma integrable_norm_riemannZeta_half_pow_mul_exp (k : ℕ) (t₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun v : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k * Real.exp (-c * |v|) := by
  obtain ⟨Cζ, A, _, hA, hζ⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) (1 / 2)
  have hcont_line : Continuous fun u : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (u : ℂ) * I)‖ := by
    refine (continuous_iff_continuousAt.mpr fun u ↦ ?_).norm
    have hne : ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun x : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_line.continuousOn
  set K : ℝ := max Cζ (max M 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans (le_max_right _ _))
  have hall : ∀ u : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + (u : ℂ) * I)‖ ≤ K * (1 + |u|) ^ A := fun u ↦ by
    rcases le_or_gt 1 |u| with hu | hu
    · have h1 := hζ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) (by simp) (by simp) (by simpa using hu)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        add_zero, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu.le
      have h1 : ‖riemannZeta ((1 / 2 : ℝ) + (u : ℂ) * I)‖ ≤ M := by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM u hmem
      have h2 : (1 : ℝ) ≤ (1 + |u|) ^ A := Real.one_le_rpow (by linarith [abs_nonneg u]) hA
      have hMK : M ≤ K := (le_max_left M 1).trans (le_max_right _ _)
      nlinarith
  obtain ⟨Ce, hCe, hpoly⟩ := exists_one_add_rpow_mul_exp_neg_le ((k : ℝ) * A) (half_pos hc)
  have hcont : Continuous fun v : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k * Real.exp (-c * |v|) :=
    ((hcont_line.comp (continuous_const.add continuous_id)).pow k).mul (by fun_prop)
  refine ((integrable_exp_neg_abs_mul (half_pos hc)).const_mul
    (K ^ k * (1 + |t₀|) ^ ((k : ℝ) * A) * Ce)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
  have h1 : ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k ≤
      (K * (1 + |t₀ + v|) ^ A) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hall (t₀ + v)) k
  have h2 : (1 + |t₀ + v|) ≤ (1 + |t₀|) * (1 + |v|) := by
    have htri := abs_add_le t₀ v
    nlinarith [abs_nonneg t₀, abs_nonneg v]
  have h3 : ((1 + |t₀ + v|) ^ A) ^ k ≤
      (1 + |t₀|) ^ ((k : ℝ) * A) * (1 + |v|) ^ ((k : ℝ) * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm A (k : ℝ),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hexp_split : Real.exp (-c * |v|) =
      Real.exp (-(c / 2) * |v|) * Real.exp (-(c / 2) * |v|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ ^ k * Real.exp (-c * |v|)
      ≤ (K ^ k * ((1 + |t₀ + v|) ^ A) ^ k) * Real.exp (-c * |v|) := by
        rw [← mul_pow]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (K ^ k * ((1 + |t₀|) ^ ((k : ℝ) * A) * (1 + |v|) ^ ((k : ℝ) * A))) *
          (Real.exp (-(c / 2) * |v|) * Real.exp (-(c / 2) * |v|)) := by
        rw [← hexp_split]; gcongr
    _ = K ^ k * (1 + |t₀|) ^ ((k : ℝ) * A) *
          ((1 + |v|) ^ ((k : ℝ) * A) * Real.exp (-(c / 2) * |v|)) *
          Real.exp (-(c / 2) * |v|) := by ring
    _ ≤ K ^ k * (1 + |t₀|) ^ ((k : ℝ) * A) * Ce * Real.exp (-(c / 2) * |v|) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hpoly |v| (abs_nonneg v)) (by positivity)) (Real.exp_pos _).le

private lemma exists_near_one_type_II_card_le (C_II : ℝ) (hC_II : 0 < C_II) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (9 / 10 : ℝ) ≤ σ → σ ≤ 1 →
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S,
        (1 / 4 : ℝ) ≤ C_II * (T ^ (11 / 20 : ℝ)) ^ (1 / 2 - ρ.re) *
          Real.sqrt (T ^ (1 / 40 : ℝ)) *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            Real.exp (-|v|)) →
      (S.card : ℝ) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4 := by
  obtain ⟨C₄, hC₄, hfourth⟩ := exists_integral_norm_riemannZeta_pow_four_le
  set f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ pow_nonneg (norm_nonneg _) 4
  have hf_cont : Continuous f := by
    refine ((continuous_iff_continuousAt.mpr fun t ↦ ?_).norm).pow 4
    have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  have htail_int : Integrable fun t : ℝ ↦ f t * Real.exp (-(1 / 4 : ℝ) * |t|) := by
    simpa only [f, zero_add] using integrable_norm_riemannZeta_half_pow_mul_exp 4 0 (by norm_num)
  set I_tail : ℝ := ∫ t : ℝ, f t * Real.exp (-(1 / 4 : ℝ) * |t|)
  have hI_tail_nn : 0 ≤ I_tail :=
    MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (hf_nn t) (Real.exp_pos _).le
  set C_tot : ℝ := 2048 * C_II ^ 4 * (128 * C₄ + 6 * I_tail + 1)
  refine ⟨C_tot, by positivity, fun T σ S hT _ _ hS hsep hII ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge2 : 2 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  set X : ℝ := T ^ (1 / 40 : ℝ)
  set Y : ℝ := T ^ (11 / 20 : ℝ)
  have hY_ge1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by norm_num)
  have hX_nn : 0 ≤ X := by positivity
  have hpt_pow4 : ∀ ρ ∈ S,
      (1 / 256 : ℝ) ≤ 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
        ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by
    intro ρ hρ
    have hρ_bd := hII ρ hρ
    have hY_mono : Y ^ (1 / 2 - ρ.re) ≤ Y ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith [(hS ρ hρ).1])
    have hI_nn : 0 ≤ ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
        Real.exp (-|v|) :=
      MeasureTheory.integral_nonneg fun v ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hstep1 : (1 / 4 : ℝ) ≤ C_II * Y ^ (1 / 2 - σ) * Real.sqrt X *
        ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|) := by
      refine hρ_bd.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_mono hC_II.le)
          (Real.sqrt_nonneg X)) hI_nn
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hstep1 4
    have hcs := pow_four_integral_mul_exp_le
      (g := fun v : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖)
      (by simpa only [pow_one, neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 1 ρ.im zero_lt_one)
      (by simpa only [neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 2 ρ.im zero_lt_one)
      (by simpa only [neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 4 ρ.im zero_lt_one)
    have hshift : (∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ ^ 4 *
        Real.exp (-|v|)) = ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by
      have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun t : ℝ ↦ f t * Real.exp (-|t - ρ.im|)) ρ.im
      simpa only [f, add_sub_cancel_left] using h
    have hY4 : (Y ^ (1 / 2 - σ)) ^ (4 : ℕ) = Y ^ (2 - 4 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hX4 : (Real.sqrt X) ^ (4 : ℕ) = X ^ 2 := by
      calc (Real.sqrt X) ^ (4 : ℕ) = ((Real.sqrt X) ^ 2) ^ 2 := by ring
        _ = X ^ 2 := by rw [Real.sq_sqrt hX_nn]
    calc (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ 4 := by norm_num
      _ ≤ (C_II * Y ^ (1 / 2 - σ) * Real.sqrt X) ^ 4 *
          (∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            Real.exp (-|v|)) ^ 4 := by
          rw [← mul_pow]; exact hpow
      _ ≤ (C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2) *
          (8 * ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|)) := by
          rw [mul_pow, mul_pow, hY4, hX4, ← hshift]
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
          ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by ring
  have hint_ρ : ∀ ρ ∈ S, Integrable fun t : ℝ ↦ f t * Real.exp (-|t - ρ.im|) := fun ρ _ ↦ by
    have h0 : Integrable fun t : ℝ ↦ f t * Real.exp (-|t|) := by
      simpa only [f, zero_add, neg_one_mul] using
        integrable_norm_riemannZeta_half_pow_mul_exp 4 0 zero_lt_one
    have hcont : Continuous fun t : ℝ ↦ f t * Real.exp (-|t - ρ.im|) :=
      hf_cont.mul (by fun_prop)
    refine (h0.const_mul (Real.exp |ρ.im|)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn t) (Real.exp_pos _).le)]
    have htri : |t| - |ρ.im| ≤ |t - ρ.im| := abs_sub_abs_le_abs_sub t ρ.im
    have hexp : Real.exp (-|t - ρ.im|) ≤ Real.exp |ρ.im| * Real.exp (-|t|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc f t * Real.exp (-|t - ρ.im|)
        ≤ f t * (Real.exp |ρ.im| * Real.exp (-|t|)) := mul_le_mul_of_nonneg_left hexp (hf_nn t)
      _ = Real.exp |ρ.im| * (f t * Real.exp (-|t|)) := by ring
  have hsum_int : (S.card : ℝ) / 256 ≤ 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
      ∫ t : ℝ, f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
    have h1 : (S.card : ℝ) / 256 ≤ ∑ ρ ∈ S, 8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
        ∫ t : ℝ, f t * Real.exp (-|t - ρ.im|) := by
      have hcard_eq : (S.card : ℝ) / 256 = ∑ _ρ ∈ S, (1 / 256 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard_eq]
      exact Finset.sum_le_sum hpt_pow4
    rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum S hint_ρ] at h1
    have hfun : (fun t : ℝ ↦ ∑ ρ ∈ S, f t * Real.exp (-|t - ρ.im|)) =
        fun t ↦ f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
      ext t; rw [Finset.mul_sum]
    rwa [hfun] at h1
  have hF_int : Integrable fun t : ℝ ↦ f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
    have h := MeasureTheory.integrable_finsetSum S hint_ρ
    exact h.congr (Filter.Eventually.of_forall fun t ↦ (Finset.mul_sum ..).symm)
  have hmain_box : ∫ t in Set.Ioc (-2 * T) (2 * T), f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
      128 * C₄ * T * (Real.log T) ^ 4 := by
    have hsum4 : ∀ t : ℝ, ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 4 := fun t ↦ by
      have h := sum_exp_neg_abs_sub_le zero_lt_one t hsep
      have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
        linarith [Real.add_one_le_exp 1]
      have h2 : 2 / (1 - Real.exp (-1)) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      simpa only [neg_one_mul] using h.trans h2
    have hf_int_box : IntegrableOn f (Set.Ioc (-2 * T) (2 * T)) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ t in Set.Ioc (-2 * T) (2 * T), f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
        ∫ t in Set.Ioc (-2 * T) (2 * T), 4 * f t := by
      refine MeasureTheory.setIntegral_mono_on hF_int.integrableOn (hf_int_box.const_mul 4)
        measurableSet_Ioc fun t _ ↦ ?_
      calc f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ f t * 4 :=
            mul_le_mul_of_nonneg_left (hsum4 t) (hf_nn t)
        _ = 4 * f t := mul_comm _ _
    have hhalf_cast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    have h4th : ∫ t in (-(2 * T))..(2 * T), f t ≤ C₄ * (2 * T) * (Real.log (2 * T)) ^ 4 := by
      simpa only [f, hhalf_cast] using hfourth (2 * T) (by linarith)
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) hT_pos.ne']
      linarith [Real.log_le_log (by norm_num) hT_ge2]
    have hbox_eq : ∫ t in Set.Ioc (-2 * T) (2 * T), f t = ∫ t in (-(2 * T))..(2 * T), f t := by
      rw [intervalIntegral.integral_of_le (by linarith), neg_mul]
    calc ∫ t in Set.Ioc (-2 * T) (2 * T), f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
        ≤ 4 * ∫ t in Set.Ioc (-2 * T) (2 * T), f t := by
          simpa only [MeasureTheory.integral_const_mul] using hmono
      _ = 4 * ∫ t in (-(2 * T))..(2 * T), f t := by rw [hbox_eq]
      _ ≤ 4 * (C₄ * (2 * T) * (Real.log (2 * T)) ^ 4) := by gcongr
      _ ≤ 4 * (C₄ * (2 * T) * (2 * Real.log T) ^ 4) := by
          gcongr
          exact Real.log_nonneg (by linarith)
      _ = 128 * C₄ * T * (Real.log T) ^ 4 := by ring
  have hcompl_box : ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ,
      f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 6 * I_tail := by
    have hsum6 : ∀ t : ℝ, ∑ ρ ∈ S, Real.exp (-(1 / 2 : ℝ) * |t - ρ.im|) ≤ 6 := fun t ↦ by
      have h := sum_exp_neg_abs_sub_le (by norm_num : (0 : ℝ) < 1 / 2) t hsep
      have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div]
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have h2 : 2 / (1 - Real.exp (-(1 / 2 : ℝ))) ≤ 6 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      exact h.trans h2
    have hpt_c : ∀ t ∈ (Set.Ioc (-2 * T) (2 * T))ᶜ,
        f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) := by
      intro t ht
      have htabs : 2 * T ≤ |t| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc] at ht
        push Not at ht
        rcases le_or_gt t (-2 * T) with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have h2 : 2 * T < t := ht hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hsum_le : ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
          Real.exp (-(1 / 4 : ℝ) * |t|) * ∑ ρ ∈ S, Real.exp (-(1 / 2 : ℝ) * |t - ρ.im|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : |t| - |ρ.im| ≤ |t - ρ.im| := abs_sub_abs_le_abs_sub t ρ.im
        have hrim : |ρ.im| ≤ T := (hS ρ hρ).2
        linarith
      calc f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
          ≤ f t * (Real.exp (-(1 / 4 : ℝ) * |t|) *
              ∑ ρ ∈ S, Real.exp (-(1 / 2 : ℝ) * |t - ρ.im|)) :=
            mul_le_mul_of_nonneg_left hsum_le (hf_nn t)
        _ ≤ f t * (Real.exp (-(1 / 4 : ℝ) * |t|) * 6) := by
            gcongr; exact hsum6 t
        _ = 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) := by ring
    calc ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ, f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
        ≤ ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ, 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) :=
          MeasureTheory.setIntegral_mono_on hF_int.integrableOn
            (htail_int.const_mul 6).integrableOn measurableSet_Ioc.compl hpt_c
      _ ≤ ∫ t : ℝ, 6 * (f t * Real.exp (-(1 / 4 : ℝ) * |t|)) :=
          MeasureTheory.setIntegral_le_integral (htail_int.const_mul 6)
            (Filter.Eventually.of_forall fun t ↦ mul_nonneg (by norm_num)
              (mul_nonneg (hf_nn t) (Real.exp_pos _).le))
      _ = 6 * I_tail := MeasureTheory.integral_const_mul 6 _
  have hfull_int : ∫ t : ℝ, f t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
      (128 * C₄ + 6 * I_tail + 1) * T * (Real.log T) ^ 4 := by
    rw [← MeasureTheory.integral_add_compl
      (s := Set.Ioc (-2 * T) (2 * T)) measurableSet_Ioc hF_int]
    have h1_le : 1 ≤ T * (Real.log T) ^ 4 := by
      have hlog1 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have htail_le : 6 * I_tail ≤ (6 * I_tail + 1) * T * (Real.log T) ^ 4 := by nlinarith
    linarith
  have hexp_T : Y ^ (2 - 4 * σ) * X ^ 2 * T ≤ T ^ ((11 / 5 : ℝ) * (1 - σ)) := by
    have hY_eq : Y ^ (2 - 4 * σ) = T ^ ((11 / 20 : ℝ) * (2 - 4 * σ)) := by
      dsimp only [Y]; rw [← Real.rpow_mul hT_pos.le]
    have hX_eq : X ^ (2 : ℕ) = T ^ (1 / 20 : ℝ) := by
      dsimp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      congr 1; norm_num
    rw [hY_eq, hX_eq, ← Real.rpow_add hT_pos, ← Real.rpow_add_one hT_pos.ne']
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc (S.card : ℝ) = 256 * ((S.card : ℝ) / 256) := by ring
    _ ≤ 256 * (8 * C_II ^ 4 * Y ^ (2 - 4 * σ) * X ^ 2 *
          ((128 * C₄ + 6 * I_tail + 1) * T * (Real.log T) ^ 4)) := by
        gcongr
        exact hsum_int.trans (mul_le_mul_of_nonneg_left hfull_int (by positivity))
    _ = C_tot * (Y ^ (2 - 4 * σ) * X ^ 2 * T) * (Real.log T) ^ 4 := by dsimp only [C_tot]; ring
    _ ≤ C_tot * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4 := by gcongr

/-! ### Section 3: Main Near-One Zero-Density Theorems -/

/-- Unconditional zero-density estimate near `σ = 1` with exponent `11 / 5`: there exist
`C > 0` and `B ≥ 0` such that `N(σ, T) ≤ C * T ^ ((11 / 5) * (1 - σ)) * (Real.log T) ^ B`
for all `3 ≤ T` and `9 / 10 ≤ σ ≤ 1`. -/
theorem exists_near_one_zero_density :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, (9 / 10 : ℝ) ≤ σ → σ ≤ 1 →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B := by
  classical
  obtain ⟨C₀, hC₀, hzero⟩ := exists_zetaZeroCount_zero_le
  obtain ⟨Csep, hCsep, hsep_red⟩ := exists_separated_zero_reduction
  obtain ⟨T₀, C_II, hT₀_exp, hC_II, hdich⟩ := exists_near_one_zero_detection_dichotomy
  obtain ⟨C_I, hC_I, htypeI⟩ := exists_near_one_type_I_card_le
  obtain ⟨C_2, hC_2, htypeII⟩ := exists_near_one_type_II_card_le C_II hC_II
  set B : ℕ := 15100
  have hlog3_ge1 : 1 ≤ Real.log 3 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set M₀ : ℝ := (zetaZeroCount 0 T₀ : ℝ)
  set C_all : ℝ := max (M₀ + 1) (2 * C₀ + 2 * Csep * (C_I + C_2))
  refine ⟨C_all, (B : ℝ), by positivity, Nat.cast_nonneg B, fun T hT σ hσ_lo hσ_hi ↦ ?_⟩
  have hlogT_ge1 : 1 ≤ Real.log T := hlog3_ge1.trans (Real.log_le_log (by norm_num) hT)
  have hT_rpow_ge1 : 1 ≤ T ^ ((11 / 5 : ℝ) * (1 - σ)) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hlogB_ge1 : 1 ≤ (Real.log T) ^ (B : ℝ) := by
    rw [Real.rpow_natCast]; exact one_le_pow₀ hlogT_ge1
  rcases lt_or_ge T T₀ with hT_lt | hT_ge
  · have hle : (zetaZeroCount σ T : ℝ) ≤ M₀ := by
      have h1 : zetaZeroCount σ T ≤ zetaZeroCount 0 T := zetaZeroCount_anti_left (by linarith)
      have h2 : zetaZeroCount 0 T ≤ zetaZeroCount 0 T₀ := zetaZeroCount_mono_right hT_lt.le
      dsimp only [M₀]
      exact_mod_cast h1.trans h2
    have hM₀_le : M₀ ≤ C_all := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    have hprod_ge1 : 1 ≤ T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) :=
      one_le_mul_of_one_le_of_one_le hT_rpow_ge1 hlogB_ge1
    have hC_nn : 0 ≤ C_all := by positivity
    nlinarith
  have hT_exp : Real.exp 200 ≤ T := hT₀_exp.trans hT_ge
  have hlogT_ge200 : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT_exp; rwa [Real.log_exp] at this
  set Z : Finset ℂ := zetaZerosInBox σ T
  set Z_lo : Finset ℂ := Z.filter fun ρ ↦ |ρ.im| < (Real.log T) ^ 2
  set Z_hi : Finset ℂ := Z.filter fun ρ ↦ ¬ |ρ.im| < (Real.log T) ^ 2
  have hZ_split : (zetaZeroCount σ T : ℝ) =
      (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) := by
    rw [zetaZeroCount_def, Nat.cast_sum]
    simpa [Z, Z_lo, Z_hi] using (Finset.sum_filter_add_sum_filter_not Z
      (fun ρ ↦ |ρ.im| < (Real.log T) ^ 2) (fun ρ ↦ (zetaZeroOrder ρ : ℝ))).symm
  have hZ_lo_bd : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * (Real.log T) ^ 3 := by
    have hsub : Z_lo ⊆ zetaZerosInBox 0 ((Real.log T) ^ 2) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hζ, hre_lo, hre_hi, _⟩ := mem_zetaZerosInBox.mp hρ.1
      exact mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hre_hi, hρ.2.le⟩
    have hle1 : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤
        (zetaZeroCount 0 ((Real.log T) ^ 2) : ℝ) := by
      rw [zetaZeroCount_def, ← Nat.cast_sum]
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have hlogsq_ge2 : 2 ≤ (Real.log T) ^ 2 := by nlinarith
    have hloglog : Real.log ((Real.log T) ^ 2) ≤ 2 * Real.log T := by
      rw [Real.log_pow]
      push_cast
      have h1 : Real.log (Real.log T) ≤ Real.log T := by
        have hpos : 0 < Real.log T := by linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
      linarith
    calc ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)
        ≤ C₀ * (Real.log T) ^ 2 * Real.log ((Real.log T) ^ 2) :=
          hle1.trans (hzero ((Real.log T) ^ 2) hlogsq_ge2)
      _ ≤ C₀ * (Real.log T) ^ 2 * (2 * Real.log T) := by gcongr
      _ = 2 * C₀ * (Real.log T) ^ 3 := by ring
  have hZ_hi_mem : ∀ ρ ∈ Z_hi, riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    obtain ⟨hζ, hre_lo, hre_hi, him⟩ := mem_zetaZerosInBox.mp (Finset.filter_subset _ Z hρ)
    exact ⟨hζ, by linarith, hre_hi, him⟩
  obtain ⟨S₁, S₂, hS₁, hS₂, hsep₁, hsep₂, hhi_bd⟩ := hsep_red T Z_hi hT hZ_hi_mem
  have hsep_card_bd : ∀ S : Finset ℂ, S ⊆ Z_hi →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (S.card : ℝ) ≤ (C_I + C_2) * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15001 : ℕ) := by
    intro S hSZ hsepS
    set X : ℝ := T ^ (1 / 40 : ℝ)
    set Y : ℝ := T ^ (11 / 20 : ℝ)
    set X₀ : ℕ := Nat.floor X
    set U : ℕ := Nat.ceil (Y * (Real.log T) ^ 2)
    set S_I : Finset ℂ := S.filter fun ρ ↦ (1 / 4 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X₀ U,
        (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖
    set S_II : Finset ℂ := S.filter fun ρ ↦ (1 / 4 : ℝ) ≤
      C_II * Y ^ (1 / 2 - ρ.re) * Real.sqrt X *
        ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)
    have hcov : S ⊆ S_I ∪ S_II := by
      intro ρ hρ
      have hρ_hi := hSZ hρ
      rw [Finset.mem_filter] at hρ_hi
      obtain ⟨hζ, hre_lo, _, him_hi⟩ := mem_zetaZerosInBox.mp hρ_hi.1
      have him_lo : (Real.log T) ^ 2 ≤ |ρ.im| := not_lt.mp hρ_hi.2
      rcases hdich T hT_ge ρ hζ (by linarith) him_lo him_hi with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h2⟩)
    have hSI_bd : (S_I.card : ℝ) ≤
        C_I * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15001 : ℕ) :=
      htypeI T σ S_I hT_exp hσ_lo hσ_hi
        (fun ρ hρ ↦ by
          have hmem := Finset.filter_subset _ Z (hSZ (Finset.filter_subset _ S hρ))
          obtain ⟨_, hre_lo, hre_hi, him⟩ := mem_zetaZerosInBox.mp hmem
          exact ⟨hre_lo, hre_hi, him⟩)
        (fun ρ₁ h₁ ρ₂ h₂ hne ↦
          hsepS ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have hSII_bd : (S_II.card : ℝ) ≤
        C_2 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 4 :=
      htypeII T σ S_II hT_exp hσ_lo hσ_hi
        (fun ρ hρ ↦ by
          have hmem := Finset.filter_subset _ Z (hSZ (Finset.filter_subset _ S hρ))
          obtain ⟨_, hre_lo, _, him⟩ := mem_zetaZerosInBox.mp hmem
          exact ⟨hre_lo, him⟩)
        (fun ρ₁ h₁ ρ₂ h₂ hne ↦
          hsepS ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S h₂) hne)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have hSII_mono : (Real.log T) ^ 4 ≤ (Real.log T) ^ (15001 : ℕ) :=
      pow_le_pow_right₀ hlogT_ge1 (by norm_num)
    have hcard_u : (S.card : ℝ) ≤ (S_I.card : ℝ) + (S_II.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S_I S_II)
    have hSII_bd' : (S_II.card : ℝ) ≤
        C_2 * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15001 : ℕ) :=
      hSII_bd.trans (by gcongr)
    linarith
  have hS₁_bd := hsep_card_bd S₁ hS₁ hsep₁
  have hS₂_bd := hsep_card_bd S₂ hS₂ hsep₂
  have hZ_hi_bd : ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) ≤
      2 * Csep * (C_I + C_2) * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15002 : ℕ) := by
    calc ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ)
        ≤ Csep * Real.log T * ((S₁.card : ℝ) + (S₂.card : ℝ)) := hhi_bd
      _ ≤ Csep * Real.log T *
            (2 * (C_I + C_2) * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15001 : ℕ)) := by
          gcongr; linarith
      _ = 2 * Csep * (C_I + C_2) * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (15002 : ℕ) := by
          rw [show (15002 : ℕ) = 15001 + 1 from rfl, pow_succ]; ring
  have hlog3_leB : (Real.log T) ^ 3 ≤ (Real.log T) ^ (B : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ hlogT_ge1 (by dsimp only [B]; omega)
  have hlog15002_leB : (Real.log T) ^ (15002 : ℕ) ≤ (Real.log T) ^ (B : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ hlogT_ge1 (by dsimp only [B]; omega)
  have hlo_final : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤
      2 * C₀ * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by
    calc ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * (Real.log T) ^ 3 := hZ_lo_bd
      _ ≤ 2 * C₀ * (T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ)) := by
          gcongr
          calc (Real.log T) ^ 3 = 1 * (Real.log T) ^ 3 := (one_mul _).symm
            _ ≤ T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by gcongr
      _ = 2 * C₀ * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by ring
  have hhi_final : ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) ≤
      2 * Csep * (C_I + C_2) * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) :=
    hZ_hi_bd.trans (by gcongr)
  have hC_ge : 2 * C₀ + 2 * Csep * (C_I + C_2) ≤ C_all := le_max_right _ _
  rw [hZ_split]
  calc (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) + ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ)
      ≤ (2 * C₀ + 2 * Csep * (C_I + C_2)) *
          T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by linarith
    _ ≤ C_all * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ (B : ℝ) := by gcongr

/-- Extension of `RiemannZeta.exists_near_one_zero_density` to all `2 ≤ T` and `9 / 10 ≤ σ`:
there exist `C > 0` and `B ≥ 0` such that
`N(σ, T) ≤ C * T ^ ((11 / 5) * (1 - σ)) * (Real.log T) ^ B`. -/
theorem exists_near_one_zero_density_two_le :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, (9 / 10 : ℝ) ≤ σ →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B := by
  obtain ⟨C, B, hC, hB, hbd⟩ := exists_near_one_zero_density
  refine ⟨C, B, hC, hB, fun T hT σ hσ ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hrhs_nn : 0 ≤ C * T ^ ((11 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ B :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_pos_of_pos hT_pos _).le)
      (Real.rpow_pos_of_pos hlog_pos B).le
  rcases lt_or_ge 1 σ with hσ1 | hσ1
  · rw [zetaZeroCount_of_one_le hσ1.le T, Nat.cast_zero]
    exact hrhs_nn
  · rcases lt_or_ge T 3 with hT3 | hT3
    · rw [zetaZeroCount_eq_zero_of_le_twenty_seven_halves (by linarith) (by linarith),
        Nat.cast_zero]
      exact hrhs_nn
    · exact hbd T hT3 σ hσ hσ1

end RiemannZeta

end
