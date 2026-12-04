/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteCoverPhases

/-!
# Multipartite Cover-Down Lemma

Proves `SimpleGraph.exists_cover_down`: given a dense `K_r`-divisible `r`-partite graph `G` on
`Fin r × Fin n` and nested balanced vertex subsets `C ⊆ B` with `A := univ \ B` and
`B_clean := B \ C`, extracts an edge-disjoint `K_r`-decomposable subgraph `D_step ≤ G` covering all
edges outside `B`, avoiding all edges inside `C`, and keeping degree loss inside `B` at most
`(η / 100) * m` (and into `C` at most `ε_loss * m_C`).
-/

namespace SimpleGraph

public section

/-- Numeric parameter bounds for Phase 1 (`cover_down_nibble_phase`) inside `exists_cover_down`. -/
private lemma cover_down_nibble_bounds {r n m m_C Δ Δ_L : ℕ} (hr : 3 ≤ r)
    {η p q ε_loss ε_G : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hp0 : 0 < p) (hp_le : p ≤ η / 32)
    (hq_pos : 0 < q) (hq_le_η : q ≤ η / 10 ^ 6)
    (hεl_def : ε_loss = p * q ^ 4 * η / (10 ^ 6 * (r : ℝ) ^ 6))
    (hεG_def : ε_G = ε_loss * (η / 4) * p ^ 3 * q / (10 ^ 8 * (r : ℝ) ^ 4))
    (hεG_le_q : ε_G ≤ q)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hm_lo : (p / 2) * (n : ℝ) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ p * (n : ℝ)) (hn_m : (n : ℝ) ≤ (2 / p) * (m : ℝ))
    (hmB_lo_m : (1 / 2 : ℝ) * (m : ℝ) ≤ ((m - m_C : ℕ) : ℝ))
    (h4_size : 20 ≤ q * ε_loss * p * (n : ℝ))
    (hΔ_def : Δ = max 1 (Nat.ceil (4 * q * ε_loss * (m : ℝ))))
    (hΔL_def : Δ_L = (17 * Δ + 1) + Nat.floor (ε_G * (n : ℝ))) :
    ε_G * (m : ℝ) ≤ (1 / 16 : ℝ) * q ^ 2 * η * ((m - m_C : ℕ) : ℝ) ∧
    1 ≤ Δ ∧ m ≤ n ∧ 20 * (17 * Δ + 1) ≤ n ∧
    (m : ℝ) + (q + ε_G) * (n : ℝ) + (17 * (Δ : ℝ) + 1) ≤
      ((7 / 8 : ℝ) * η - (3 / 4 : ℝ) * η) * (n : ℝ) ∧
    2 * (1 + q) * ε_G * (m : ℝ) + 2 * ε_G * (n : ℝ) ≤ (Δ : ℝ) ∧
    2 * q * ε_loss * (m : ℝ) + 2 * ε_G * (m : ℝ) ≤ (Δ : ℝ) ∧
    (Δ_L : ℝ) ≤ 87 * q * ε_loss * (m : ℝ) := by
  let α : ℝ := η / 4
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp1 : p ≤ 1 / 128 := by linarith only [hp_le, hη4]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ 1 / 16 := by dsimp only [α]; linarith only [hη4]
  have hr4_ge : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hrR])
  have hq_le_one : q ≤ 1 / 10 ^ 6 := by linarith only [hq_le_η, hη4]
  have hεl_pos : 0 < ε_loss := by rw [hεl_def]; positivity
  have hεl_le : ε_loss ≤ η / 200 := by
    have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
    have hr6 : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hrR])
    have hpq4 : p * q ^ 4 ≤ 1 := by nlinarith only [hp0, hp1, hq4]
    rw [hεl_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : p * q ^ 4 * η * 200 ≤ 200 * η := by nlinarith only [hpq4, hη]
    nlinarith only [h1, hr6, hη]
  have hεG_pos : 0 < ε_G := by rw [hεG_def]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hεG_qεl_m : 6 * ε_G * (n : ℝ) ≤ q * ε_loss * (m : ℝ) := by
    have hcoeff : 12 * α * p ^ 2 / (10 ^ 8 * (r : ℝ) ^ 4) ≤ 1 := by
      have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
      have h1 : 12 * α * p ^ 2 ≤ 1 := by nlinarith only [hα_pos, hα_le, hp2, sq_nonneg p]
      rw [div_le_one (by positivity)]; nlinarith only [h1, hr4_ge]
    have h1 : 6 * ε_G * (n : ℝ) ≤ (12 * α * p ^ 2 / (10 ^ 8 * (r : ℝ) ^ 4)) *
        (q * ε_loss * (m : ℝ)) := by
      calc 6 * ε_G * (n : ℝ) ≤ 6 * ε_G * ((2 / p) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_m (by positivity)
        _ = (12 * α * p ^ 2 / (10 ^ 8 * (r : ℝ) ^ 4)) * (q * ε_loss * (m : ℝ)) := by
            rw [hεG_def]; dsimp only [α]; field_simp [hp0.ne']; norm_num
    nlinarith only [h1, hcoeff, show 0 ≤ q * ε_loss * (m : ℝ) by positivity]
  have hεG_m_le_q2 : ε_G * (m : ℝ) ≤ (1 / 16 : ℝ) * q ^ 2 * η * ((m - m_C : ℕ) : ℝ) := by
    have h1 : ε_G ≤ (1 / 32 : ℝ) * q ^ 2 * η := by
      have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
      have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
      have hr6 : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hrR])
      have hεl_q : ε_loss ≤ q * η := by
        rw [hεl_def, div_le_iff₀ (by positivity)]
        have hpq3 : p * q ^ 3 ≤ 1 := by
          nlinarith only [hp0, hp1, hq3, show 0 ≤ q ^ 3 by positivity]
        have hlhs : p * q ^ 4 * η = (p * q ^ 3) * (q * η) := by ring
        rw [hlhs]; nlinarith only [hpq3, hr6, show 0 ≤ q * η by positivity]
      have hprod : ε_loss * α * p ^ 3 ≤ q * η := by
        have hαp3 : α * p ^ 3 ≤ 1 := by
          nlinarith only [hα_pos, hα_le, hp3, show 0 ≤ p ^ 3 by positivity]
        have hlhs : ε_loss * α * p ^ 3 = ε_loss * (α * p ^ 3) := by ring
        rw [hlhs]; nlinarith only [hεl_q, hαp3, hεl_pos, show 0 ≤ α * p ^ 3 by positivity]
      have hq2η : (ε_loss * α * p ^ 3) * q ≤ q ^ 2 * η := by
        have hrhs : (q * η) * q = q ^ 2 * η := by ring
        nlinarith only [hprod, hq_pos, hrhs]
      rw [hεG_def, div_le_iff₀ (by positivity)]
      dsimp only [α] at hq2η; nlinarith only [hq2η, hr4_ge, show 0 ≤ q ^ 2 * η by positivity]
    nlinarith only [h1, hmB_lo_m, hm_pos, show 0 ≤ q ^ 2 * η by positivity]
  have hΔ_pos : 1 ≤ Δ := by rw [hΔ_def]; exact le_max_left _ _
  have hΔ_ge : 4 * q * ε_loss * (m : ℝ) ≤ (Δ : ℝ) := by
    rw [hΔ_def]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hm_le_n : m ≤ n := by
    exact_mod_cast (by nlinarith only [hm_hi, hp1, hn_pos] : (m : ℝ) ≤ (n : ℝ))
  have hm_le_nR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
  have h10 : 10 ≤ q * ε_loss * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm_lo (show 0 ≤ 2 * q * ε_loss by positivity)
    linarith only [h4_size, h]
  have hΔ_le : (Δ : ℝ) ≤ 5 * q * ε_loss * (m : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4 * q * ε_loss * (m : ℝ) by positivity)
    have hmax : (Δ : ℝ) = max (1 : ℝ) (Nat.ceil (4 * q * ε_loss * (m : ℝ)) : ℝ) := by
      rw [hΔ_def]; simp [Nat.cast_max]
    rw [hmax, max_le_iff]; constructor <;> linarith only [h10, hceil]
  have hn_bal : 20 * (17 * Δ + 1) ≤ n := by
    have hqε : q * ε_loss ≤ 1 / 10 ^ 6 := by
      nlinarith only [hq_pos, hq_le_one, hεl_pos, hεl_le, hη4]
    have hqεp : q * ε_loss * p ≤ 1 / 10 ^ 6 := by nlinarith only [hqε, hp0, hp1]
    have h20n : (20 : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * (n : ℝ) := by
      have h1 : q * ε_loss * p * (n : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * (n : ℝ) := by
        nlinarith only [hqεp, hn_pos]
      linarith only [h4_size, h1]
    have hΔn : (Δ : ℝ) ≤ (5 / 10 ^ 6 : ℝ) * (n : ℝ) := by
      have h1 : q * ε_loss * (m : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * (n : ℝ) := by
        nlinarith only [hqε, hm_le_nR, hm_pos, hn_pos]
      linarith only [hΔ_le, h1]
    exact_mod_cast (show (20 : ℝ) * (17 * (Δ : ℝ) + 1) ≤ (n : ℝ) by linarith only [h20n, hΔn])
  have hmin_gap : (m : ℝ) + (q + ε_G) * (n : ℝ) + (17 * (Δ : ℝ) + 1) ≤
      ((7 / 8 : ℝ) * η - (3 / 4 : ℝ) * η) * (n : ℝ) := by
    have hm_η : (m : ℝ) ≤ (η / 32) * (n : ℝ) := by nlinarith only [hm_hi, hp_le, hn_pos]
    have hqε_η : (q + ε_G) * (n : ℝ) ≤ (2 * η / 10 ^ 6) * (n : ℝ) := by
      nlinarith only [hεG_le_q, hq_le_η, hn_pos]
    have hΔ_η : 17 * (Δ : ℝ) + 1 ≤ (1 / 16 : ℝ) * η * (n : ℝ) := by
      have h1Δ : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
      have hεm : ε_loss * (m : ℝ) ≤ (n : ℝ) := by
        nlinarith only [hεl_pos, hεl_le, hη4, hm_le_nR, hm_pos]
      have hqεm : q * (ε_loss * (m : ℝ)) ≤ (η / 10 ^ 6) * (n : ℝ) := by
        have h1 : q * (ε_loss * (m : ℝ)) ≤ q * (n : ℝ) := by nlinarith only [hq_pos, hεm]
        have h2 : q * (n : ℝ) ≤ (η / 10 ^ 6) * (n : ℝ) := by nlinarith only [hq_le_η, hn_pos]
        linarith only [h1, h2]
      have hΔ_ub : (Δ : ℝ) ≤ 5 * (η / 10 ^ 6) * (n : ℝ) := by linarith only [hΔ_le, hqεm]
      nlinarith only [h1Δ, hΔ_ub, hη, hn_pos]
    linarith only [hm_η, hqε_η, hΔ_η]
  have hΔ_B : 2 * (1 + q) * ε_G * (m : ℝ) + 2 * ε_G * (n : ℝ) ≤ (Δ : ℝ) := by
    have hq1_le : 1 + q ≤ 2 := by linarith only [hq_le_one]
    have h1 : 2 * (1 + q) * ε_G * (m : ℝ) ≤ 4 * ε_G * (n : ℝ) := by
      calc 2 * (1 + q) * ε_G * (m : ℝ)
          ≤ 2 * 2 * ε_G * (m : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq1_le zero_le_two) hεG_pos.le)
              (Nat.cast_nonneg m)
        _ ≤ 2 * 2 * ε_G * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hm_le_nR (by positivity)
        _ = 4 * ε_G * (n : ℝ) := by ring
    linarith only [h1, hεG_qεl_m, hΔ_ge, show 0 ≤ q * ε_loss * (m : ℝ) by positivity]
  have hΔ_A : 2 * q * ε_loss * (m : ℝ) + 2 * ε_G * (m : ℝ) ≤ (Δ : ℝ) := by
    have h2εG_m : 2 * ε_G * (m : ℝ) ≤ q * ε_loss * (m : ℝ) := by
      nlinarith only [hεG_qεl_m, hm_le_nR, hεG_pos]
    linarith only [h2εG_m, hΔ_ge, show 0 ≤ q * ε_loss * (m : ℝ) by positivity]
  have hΔL_ub : (Δ_L : ℝ) ≤ 87 * q * ε_loss * (m : ℝ) := by
    have hfl : (Nat.floor (ε_G * (n : ℝ)) : ℝ) ≤ ε_G * (n : ℝ) := Nat.floor_le (by positivity)
    have hcast : (Δ_L : ℝ) = 17 * (Δ : ℝ) + 1 + (Nat.floor (ε_G * (n : ℝ)) : ℝ) := by
      rw [hΔL_def]; push_cast; ring
    rw [hcast]; linarith only [hΔ_le, hfl, hεG_qεl_m, h10]
  exact ⟨hεG_m_le_q2, hΔ_pos, hm_le_n, hn_bal, hmin_gap, hΔ_B, hΔ_A, hΔL_ub⟩

/-- Numeric parameter bounds for Phase 2 (`cover_down_cleanup_phase`) inside `exists_cover_down`. -/
private lemma cover_down_cleanup_bounds {r n m m_B Δ_L D_cap : ℕ} (hr : 3 ≤ r)
    {η p q ε_loss ε_G : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hp0 : 0 < p) (hp_le : p ≤ η / 32)
    (hq_pos : 0 < q) (hq_le_η : q ≤ η / 10 ^ 6)
    (hεl_def : ε_loss = p * q ^ 4 * η / (10 ^ 6 * (r : ℝ) ^ 6))
    (hεG_m_le_q2 : ε_G * (m : ℝ) ≤ (1 / 16 : ℝ) * q ^ 2 * η * (m_B : ℝ))
    (hm_lo : (p / 2) * (n : ℝ) ≤ (m : ℝ)) (hn_m : (n : ℝ) ≤ (2 / p) * (m : ℝ))
    (hmB_lo_m : (1 / 2 : ℝ) * (m : ℝ) ≤ (m_B : ℝ))
    (hmB_lo_n : (p / 4) * (n : ℝ) ≤ (m_B : ℝ))
    (h3_size : 64 * (r : ℝ) ≤ q ^ 2 * η * p * (n : ℝ))
    (hΔL_ub : (Δ_L : ℝ) ≤ 87 * q * ε_loss * (m : ℝ))
    (hDcap_def : D_cap = Nat.floor ((q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ))) :
    1 ≤ D_cap ∧
    (D_cap : ℝ) ≤ (q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ) ∧
    ε_G * (m : ℝ) ≤ (1 / 8 : ℝ) * q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) ∧
    (r : ℝ) ^ 2 * (n : ℝ) * (Δ_L : ℝ) ≤
      (1 / 2 : ℝ) * q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) * (D_cap : ℝ) ∧
    2 * ((r - 1 : ℕ) : ℝ) * (Δ_L : ℝ) + ((r - 3 : ℕ) : ℝ) * (D_cap : ℝ) + (r : ℝ) ≤
      q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp1 : p ≤ 1 / 128 := by linarith only [hp_le, hη4]
  have hq_le_one : q ≤ 1 / 10 ^ 6 := by linarith only [hq_le_η, hη4]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℝ) < q ^ 2 * η * p * (n : ℝ) := lt_of_lt_of_le (by positivity) h3_size
    nlinarith only [h1, show (0 : ℝ) < q ^ 2 * η * p by positivity]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hq2ηmB : 16 * (r : ℝ) ≤ q ^ 2 * η * (m_B : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmB_lo_n (show 0 ≤ q ^ 2 * η by positivity)
    linarith only [h3_size, h]
  have hDcap_ge : (q ^ 2 * η / (8 * (r : ℝ))) * (m_B : ℝ) ≤ (D_cap : ℝ) := by
    have hge4 : 4 ≤ (q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith only [hq2ηmB]
    have hhalf : (q ^ 2 * η / (8 * (r : ℝ))) * (m_B : ℝ) =
        (1 / 2 : ℝ) * ((q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ)) := by ring
    have hfl : (q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ) - 1 < (D_cap : ℝ) := by
      have := Nat.lt_floor_add_one ((q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ))
      rw [hDcap_def]; linarith only [this]
    linarith only [hge4, hhalf, hfl]
  have hDcap_le : (D_cap : ℝ) ≤ (q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ) := by
    rw [hDcap_def]; exact Nat.floor_le (by positivity)
  have hDcap_pos : 1 ≤ D_cap := by
    have hge2 : (2 : ℝ) ≤ (D_cap : ℝ) := by
      have h2 : 2 ≤ (q ^ 2 * η / (8 * (r : ℝ))) * (m_B : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith only [hq2ηmB]
      linarith only [h2, hDcap_ge]
    exact_mod_cast (show (1 : ℝ) ≤ (D_cap : ℝ) by linarith only [hge2])
  have hε_conc : ε_G * (m : ℝ) ≤ (1 / 8 : ℝ) * q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) := by
    have hqmB : 0 ≤ q ^ 2 * η * (m_B : ℝ) := by positivity
    linarith only [hεG_m_le_q2, hqmB]
  have hΔL_edge_ub : (r : ℝ) ^ 2 * (n : ℝ) * (Δ_L : ℝ) ≤
      (1 / 2 : ℝ) * q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) * (D_cap : ℝ) := by
    have h1 : (r : ℝ) ^ 2 * (n : ℝ) * (87 * q * ε_loss * (m : ℝ)) ≤
        (174 * (r : ℝ) ^ 2 * q * ε_loss / p) * (m : ℝ) * (m : ℝ) := by
      have hεl_nn : 0 ≤ ε_loss := by rw [hεl_def]; positivity
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn_m (by positivity : 0 ≤ (r : ℝ) ^ 2))
        (by positivity : 0 ≤ 87 * q * ε_loss * (m : ℝ))
      have heq : (r : ℝ) ^ 2 * ((2 / p) * (m : ℝ)) * (87 * q * ε_loss * (m : ℝ)) =
          (174 * (r : ℝ) ^ 2 * q * ε_loss / p) * (m : ℝ) * (m : ℝ) := by
        field_simp [hp0.ne']; ring
      linarith only [h, heq]
    have hεl_nn : 0 ≤ ε_loss := by rw [hεl_def]; positivity
    have h2 : (r : ℝ) ^ 2 * (n : ℝ) * (Δ_L : ℝ) ≤
        (2784 * (r : ℝ) ^ 3 * ε_loss / (p * q * η)) * (m : ℝ) *
          ((q ^ 2 * η / (8 * (r : ℝ))) * (m_B : ℝ)) := by
      have hLHS : (r : ℝ) ^ 2 * (n : ℝ) * (Δ_L : ℝ) ≤
          (r : ℝ) ^ 2 * (n : ℝ) * (87 * q * ε_loss * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hΔL_ub (by positivity)
      have hrhs : (2784 * (r : ℝ) ^ 3 * ε_loss / (p * q * η)) * (m : ℝ) *
          ((q ^ 2 * η / (8 * (r : ℝ))) * (m_B : ℝ)) =
          2 * ((174 * (r : ℝ) ^ 2 * q * ε_loss / p) * (m : ℝ)) * (m_B : ℝ) := by
        field_simp [hp0.ne', hq_pos.ne', hη.ne', (show (r : ℝ) ≠ 0 by linarith only [hrR])]; ring
      rw [hrhs]
      nlinarith only [hLHS, h1, hmB_lo_m,
        show 0 ≤ (174 * (r : ℝ) ^ 2 * q * ε_loss / p) * (m : ℝ) by positivity]
    have h3 : (2784 * (r : ℝ) ^ 3 * ε_loss / (p * q * η)) * (m : ℝ) ≤
        (1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by
      have hsimp : 2784 * (r : ℝ) ^ 3 * ε_loss / (p * q * η) =
          (2784 / (10 ^ 6 * (r : ℝ) ^ 3)) * (q ^ 2 * q) := by
        rw [hεl_def]
        field_simp [hp0.ne', hq_pos.ne', hη.ne', (show (r : ℝ) ≠ 0 by linarith only [hrR])]
      rw [hsimp]
      have hr3 : (27 : ℝ) ≤ (r : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hr 3
      have hcoeff : 2784 / (10 ^ 6 * (r : ℝ) ^ 3) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hr3]
      have ha : (2784 / (10 ^ 6 * (r : ℝ) ^ 3)) * (q ^ 2 * q) ≤
          (1 / 100 : ℝ) * (q ^ 2 * η) :=
        mul_le_mul hcoeff
          (mul_le_mul_of_nonneg_left (by linarith only [hq_le_η, hη]) (sq_nonneg q))
          (by positivity) (by positivity)
      have hm_2mB : (m : ℝ) ≤ 2 * (m_B : ℝ) := by linarith only [hmB_lo_m]
      have h5 := mul_le_mul ha hm_2mB hm_pos.le (by positivity)
      linarith only [h5, show 0 ≤ q ^ 2 * η * (m_B : ℝ) by positivity]
    have h4 : (2784 * (r : ℝ) ^ 3 * ε_loss / (p * q * η)) * (m : ℝ) *
        ((q ^ 2 * η / (8 * (r : ℝ))) * (m_B : ℝ)) ≤
        ((1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ)) * (D_cap : ℝ) :=
      mul_le_mul h3 hDcap_ge (by positivity) (by positivity)
    have h5 : ((1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ)) * (D_cap : ℝ) ≤
        (1 / 2 : ℝ) * q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) * (D_cap : ℝ) := by
      have hnn : 0 ≤ q ^ 2 * η * (m_B : ℝ) * (D_cap : ℝ) := by positivity
      linarith only [hnn]
    exact h2.trans (h4.trans h5)
  have hslack_deg : 2 * ((r - 1 : ℕ) : ℝ) * (Δ_L : ℝ) +
      ((r - 3 : ℕ) : ℝ) * (D_cap : ℝ) + (r : ℝ) ≤ q ^ 2 * ((7 / 8 : ℝ) * η) * (m_B : ℝ) := by
    have h2rΔ_ub : 2 * ((r - 1 : ℕ) : ℝ) * (Δ_L : ℝ) ≤ (1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hε_qη : 348 * (r : ℝ) * ε_loss ≤ (1 / 4 : ℝ) * q * η := by
        have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
        have hr5 : (1 : ℝ) ≤ (r : ℝ) ^ 5 := one_le_pow₀ (by linarith only [hrR])
        rw [hεl_def]
        have heq : 348 * (r : ℝ) * (p * q ^ 4 * η / (10 ^ 6 * (r : ℝ) ^ 6)) =
            (348 * p * q ^ 3 / (10 ^ 6 * (r : ℝ) ^ 5)) * (q * η) := by
          field_simp [(show (r : ℝ) ≠ 0 by linarith only [hrR])]
        rw [heq]
        have hc : 348 * p * q ^ 3 / (10 ^ 6 * (r : ℝ) ^ 5) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hp0, hp1, hq3, hr5]
        nlinarith only [hc, show 0 ≤ q * η by positivity]
      have hεl_nn : 0 ≤ ε_loss := by rw [hεl_def]; positivity
      calc 2 * ((r - 1 : ℕ) : ℝ) * (Δ_L : ℝ)
          ≤ 2 * (r : ℝ) * (87 * q * ε_loss * (m : ℝ)) :=
            mul_le_mul (by linarith only [hr1]) hΔL_ub (Nat.cast_nonneg _) (by positivity)
        _ ≤ (348 * (r : ℝ) * ε_loss) * q * (m_B : ℝ) := by
            nlinarith only [hmB_lo_m, show 0 ≤ (174 * (r : ℝ) * ε_loss) * q by positivity]
        _ ≤ (1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by
            have h := mul_le_mul_of_nonneg_right hε_qη (show 0 ≤ q * (m_B : ℝ) by positivity)
            linarith only [h]
    have hDcap_r : ((r - 3 : ℕ) : ℝ) * (D_cap : ℝ) ≤ (1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by
      have hr3 : ((r - 3 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 3
      calc ((r - 3 : ℕ) : ℝ) * (D_cap : ℝ)
          ≤ (r : ℝ) * ((q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ)) :=
            mul_le_mul hr3 hDcap_le (Nat.cast_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by
            field_simp [(show (r : ℝ) ≠ 0 by linarith only [hrR])]
    have hr_ub : (r : ℝ) ≤ (1 / 16 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by linarith only [hq2ηmB]
    have hqmB_nn : 0 ≤ q ^ 2 * η * (m_B : ℝ) := by positivity
    linarith only [h2rΔ_ub, hDcap_r, hr_ub, hqmB_nn]
  exact ⟨hDcap_pos, hDcap_le, hε_conc, hΔL_edge_ub, hslack_deg⟩

/-- Numeric parameter bounds for Phase 3 (`cover_down_link_hypotheses`) inside
`exists_cover_down`. -/
private lemma cover_down_link_bounds {r n m m_C m_B N_fac Δ_L D_cap d_lo T Δ_B codeg_max : ℕ}
    (hr : 3 ≤ r) {η p q ε_loss ε_G c1 c3 B_1 B_3 : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hp0 : 0 < p) (hp_le : p ≤ η / 32)
    (hq_def : q = (η / 4) * p ^ 2 * η / (10 ^ 6 * (r : ℝ) ^ 4))
    (hεl_def : ε_loss = p * q ^ 4 * η / (10 ^ 6 * (r : ℝ) ^ 6))
    (hc1_def : c1 = η * q * p / 256) (hc3_def : c3 = ε_loss * p ^ 2 / 8)
    (hd_lo_def : d_lo = Nat.floor ((1 - 1 / ((r : ℝ) + 1) + (3 / 4 : ℝ) * η) * q * (m_B : ℝ)))
    (hT_def : T = Nat.floor (((η / 4) / 2) * (d_lo : ℝ)))
    (hΔB_def : Δ_B = Nat.ceil (2 * q * (n : ℝ) + (Δ_L : ℝ)))
    (hcodeg_def : codeg_max = Nat.ceil (2 * q ^ 2 * (m : ℝ) + 2 * (Δ_L : ℝ)))
    (hB1_def : B_1 = (η / 16) * (d_lo : ℝ)) (hB3_def : B_3 = ε_loss * (m_C : ℝ))
    (hεG_le_q : ε_G ≤ q)
    (hεG_m_le_q2 : ε_G * (m : ℝ) ≤ (1 / 16 : ℝ) * q ^ 2 * η * (m_B : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hm_lo : (p / 2) * (n : ℝ) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ p * (n : ℝ)) (hn_m : (n : ℝ) ≤ (2 / p) * (m : ℝ))
    (hmB_lo_m : (1 / 2 : ℝ) * (m : ℝ) ≤ (m_B : ℝ)) (hmB_hi_m : (m_B : ℝ) ≤ (m : ℝ))
    (hmB_lo_n : (p / 4) * (n : ℝ) ≤ (m_B : ℝ))
    (hmC : m_C = 0 ∨ ((p / 2) * (m : ℝ) ≤ (m_C : ℝ) ∧ (m_C : ℝ) ≤ p * (m : ℝ)))
    (h1_size : (N_fac : ℝ) + 4 ≤ (3 / 16 : ℝ) * q * p * (n : ℝ))
    (h2_size : 64 ≤ (η / 4) * q * p * (n : ℝ))
    (h3_size : 64 * (r : ℝ) ≤ q ^ 2 * η * p * (n : ℝ))
    (hΔL_ub : (Δ_L : ℝ) ≤ 87 * q * ε_loss * (m : ℝ))
    (hDcap_le : (D_cap : ℝ) ≤ (q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ))
    (C : Finset (Fin r × Fin n)) (hCcard : ∀ i : Fin r, (C ∩ multipartitePart r n i).card = m_C) :
    N_fac ≤ d_lo ∧ 1 ≤ T ∧ (T : ℝ) ≤ ((η / 4) / 2) * (d_lo : ℝ) ∧
    (d_lo : ℝ) ≤ (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q * (m_B : ℝ) -
      ε_G * (m : ℝ) - (((r - 1) * Δ_L : ℕ) : ℝ) ∧
    q * (n : ℝ) + ε_G * (n : ℝ) + (Δ_L : ℝ) ≤ (Δ_B : ℝ) ∧
    q ^ 2 * (m_B : ℝ) + ε_G * (m : ℝ) + 2 * (Δ_L : ℝ) ≤ (codeg_max : ℝ) ∧
    B_1 + 3 * (ε_G * (m : ℝ)) + (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) + (D_cap : ℝ) ≤
      ((7 / 8 : ℝ) * η - η / 4) * (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q * (m_B : ℝ) ∧
    2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) + c1 * (n : ℝ) * (T : ℝ) ≤
      B_1 * (T : ℝ) ∧
    (C.Nonempty → 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) + c3 * (n : ℝ) * (T : ℝ) ≤
      B_3 * (T : ℝ)) ∧
    ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) ≤ (η / 200) * (m : ℝ) := by
  let α : ℝ := η / 4
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp1 : p ≤ 1 / 128 := by linarith only [hp_le, hη4]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ 1 / 16 := by dsimp only [α]; linarith only [hη4]
  have hr4_ge : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hrR])
  have hq_pos : 0 < q := by rw [hq_def]; positivity
  have hq_le_η : q ≤ η / 10 ^ 6 := by
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
    have h1 : α * p ^ 2 ≤ 1 := by nlinarith only [hα_pos, hα_le, hp2]
    rw [hq_def, div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp only [α] at h1; nlinarith only [h1, hη, hr4_ge]
  have hq_le_one : q ≤ 1 / 10 ^ 6 := by linarith only [hq_le_η, hη4]
  have hεl_pos : 0 < ε_loss := by rw [hεl_def]; positivity
  have hεl_le : ε_loss ≤ η / 200 := by
    have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
    have hr6 : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hrR])
    have hpq4 : p * q ^ 4 ≤ 1 := by nlinarith only [hp0, hp1, hq4]
    rw [hεl_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : p * q ^ 4 * η * 200 ≤ 200 * η := by nlinarith only [hpq4, hη]
    nlinarith only [h1, hr6, hη]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hmB_pos : (0 : ℝ) < (m_B : ℝ) := lt_of_lt_of_le (by positivity) hmB_lo_n
  have hinv4 : 1 / ((r : ℝ) + 1) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hrR])
  have hqmB_lo : (1 / 4 : ℝ) * q * p * (n : ℝ) ≤ q * (m_B : ℝ) := by
    nlinarith only [hq_pos, hmB_lo_n]
  have hqpn_nn : 0 ≤ q * p * (n : ℝ) := by positivity
  have hd_lo_Nfac : N_fac ≤ d_lo := by
    rw [hd_lo_def]; exact Nat.le_floor (by
      nlinarith only [h1_size, hqmB_lo, hinv4, hη, hq_pos, hmB_pos])
  have hd_lo_ge_half : (1 / 2 : ℝ) * q * (m_B : ℝ) ≤ (d_lo : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((1 - 1 / ((r : ℝ) + 1) + (3 / 4 : ℝ) * η) * q * (m_B : ℝ))
    have hqm : 16 ≤ q * (m_B : ℝ) := by nlinarith only [h2_size, hη4, hqmB_lo, hqpn_nn]
    rw [hd_lo_def]; nlinarith only [h1, hqm, hinv4, hη, hq_pos, hmB_pos]
  have hd_lo_le_ub : (d_lo : ℝ) ≤ (1 - 1 / ((r : ℝ) + 1) + (3 / 4 : ℝ) * η) * q * (m_B : ℝ) := by
    rw [hd_lo_def]
    exact Nat.floor_le (by
      have h1 : 0 ≤ 1 - 1 / ((r : ℝ) + 1) + (3 / 4 : ℝ) * η := by linarith only [hinv4, hη]
      positivity)
  have hT_le : (T : ℝ) ≤ (α / 2) * (d_lo : ℝ) := by
    rw [hT_def]; exact Nat.floor_le (by positivity)
  have hT_ge : (α / 4) * (d_lo : ℝ) ≤ (T : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((α / 2) * (d_lo : ℝ))
    have h2 : 2 ≤ (α / 4) * (d_lo : ℝ) := by
      have hd : (1 / 8 : ℝ) * q * p * (n : ℝ) ≤ (d_lo : ℝ) := by
        nlinarith only [hd_lo_ge_half, hqmB_lo]
      dsimp only [α]; nlinarith only [h2_size, hd, hη]
    rw [hT_def]; linarith only [h1, h2]
  have hT_pos : 1 ≤ T := by
    have hd : (1 / 8 : ℝ) * q * p * (n : ℝ) ≤ (d_lo : ℝ) := by
      nlinarith only [hd_lo_ge_half, hqmB_lo]
    have h2 : (2 : ℝ) ≤ (α / 4) * (d_lo : ℝ) := by
      dsimp only [α]; nlinarith only [h2_size, hd, hη]
    exact_mod_cast (show (1 : ℝ) ≤ (T : ℝ) by linarith only [hT_ge, h2])
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hT_ge_m : (α / 16) * q * (m : ℝ) ≤ (T : ℝ) := by
    have h1 : (1 / 4 : ℝ) * q * (m : ℝ) ≤ (d_lo : ℝ) := by
      nlinarith only [hd_lo_ge_half, hmB_lo_m, hq_pos]
    nlinarith only [hT_ge, h1, hα_pos]
  have hΔB_ub : (Δ_B : ℝ) ≤ (8 / p) * q * (m : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * q * (n : ℝ) + (Δ_L : ℝ) by positivity)
    have hqn1 : 1 ≤ q * (n : ℝ) := by
      have hηp : (η / 4) * p ≤ 1 := by nlinarith only [hη4, hp0, hp1]
      nlinarith only [h2_size, hηp, show 0 ≤ q * (n : ℝ) by positivity]
    have hΔL_qn : (Δ_L : ℝ) ≤ q * (n : ℝ) := by
      have h87 : 87 * ε_loss * (m : ℝ) ≤ (n : ℝ) := by
        have h87p : 87 * ε_loss * p ≤ 1 := by nlinarith only [hεl_le, hη4, hp0, hp1]
        nlinarith only [h87p, hm_hi, hn_pos, hεl_pos]
      nlinarith only [hΔL_ub, h87, hq_pos]
    calc (Δ_B : ℝ) ≤ 4 * q * (n : ℝ) := by rw [hΔB_def]; linarith only [hceil, hqn1, hΔL_qn]
      _ ≤ 4 * q * ((2 / p) * (m : ℝ)) := mul_le_mul_of_nonneg_left hn_m (by positivity)
      _ = (8 / p) * q * (m : ℝ) := by ring
  have hcodeg_ub : (codeg_max : ℝ) ≤ 4 * q ^ 2 * (m : ℝ) := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 2 * q ^ 2 * (m : ℝ) + 2 * (Δ_L : ℝ) by positivity)
    have h1 : 174 * ε_loss ≤ q := by
      have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
      have hr6 : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hrR])
      rw [hεl_def, mul_div_assoc', div_le_iff₀ (by positivity)]
      have hq4 : q ^ 4 = q * q ^ 3 := by ring
      have hpη : p * η ≤ 1 := by nlinarith only [hp0, hp1, hη, hη4]
      have hprod : p * q ^ 3 * η ≤ 1 := by
        have hq3_nn : 0 ≤ q ^ 3 := by positivity
        nlinarith only [hpη, hq3, hq3_nn, hp0, hη]
      rw [hq4]
      have hlhs : 174 * (p * (q * q ^ 3) * η) = 174 * (p * q ^ 3 * η) * q := by ring
      rw [hlhs]; nlinarith only [hprod, hq_pos, hr6]
    have hq2m : 1 ≤ q ^ 2 * (m : ℝ) := by
      have h2m : q ^ 2 * η * p * (n : ℝ) ≤ 2 * η * (q ^ 2 * (m : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hm_lo (show 0 ≤ 2 * q ^ 2 * η by positivity)
        linarith only [h]
      nlinarith only [h3_size, hrR, h2m, hη4, show 0 ≤ q ^ 2 * (m : ℝ) by positivity]
    rw [hcodeg_def]; nlinarith only [hceil, hΔL_ub, h1, hq2m, hq_pos, hm_pos]
  have hrΔ_err : (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) ≤
      (1 / 16 : ℝ) * η * q * (m_B : ℝ) := by
    have hnat : (r - 1) * Δ_L + 2 * Δ_L ≤ 2 * r * Δ_L := by
      calc (r - 1) * Δ_L + 2 * Δ_L = (r - 1 + 2) * Δ_L := by ring
        _ ≤ (2 * r) * Δ_L := Nat.mul_le_mul_right Δ_L (by omega)
        _ = 2 * r * Δ_L := by ring
    have hR1 : (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) ≤ 2 * (r : ℝ) * (Δ_L : ℝ) := by
      exact_mod_cast hnat
    have hε_η : 348 * (r : ℝ) * ε_loss ≤ (1 / 16 : ℝ) * η := by
      have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
      have hr5 : (1 : ℝ) ≤ (r : ℝ) ^ 5 := one_le_pow₀ (by linarith only [hrR])
      rw [hεl_def]
      have heq : 348 * (r : ℝ) * (p * q ^ 4 * η / (10 ^ 6 * (r : ℝ) ^ 6)) =
          (348 * p * q ^ 4 / (10 ^ 6 * (r : ℝ) ^ 5)) * η := by
        field_simp [(show (r : ℝ) ≠ 0 by linarith only [hrR])]
      rw [heq]
      have hc : 348 * p * q ^ 4 / (10 ^ 6 * (r : ℝ) ^ 5) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hp0, hp1, hq4, hr5]
      nlinarith only [hc, hη]
    calc (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ)
        ≤ 2 * (r : ℝ) * (87 * q * ε_loss * (m : ℝ)) :=
          hR1.trans (mul_le_mul_of_nonneg_left hΔL_ub (by positivity))
      _ ≤ (348 * (r : ℝ) * ε_loss) * q * (m_B : ℝ) := by
          nlinarith only [hmB_lo_m, show 0 ≤ (174 * (r : ℝ) * ε_loss) * q by positivity]
      _ ≤ (1 / 16 : ℝ) * η * q * (m_B : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hε_η (show 0 ≤ q * (m_B : ℝ) by positivity)
          linarith only [h]
  have hεG_err : ε_G * (m : ℝ) ≤ (1 / 16 : ℝ) * η * q * (m_B : ℝ) := by
    have hqm : 0 ≤ η * q * (m_B : ℝ) := by positivity
    have h1 : (1 / 16 : ℝ) * q ^ 2 * η * (m_B : ℝ) = ((1 / 16 : ℝ) * q) * (η * q * (m_B : ℝ)) := by
      ring
    have h2 : ((1 / 16 : ℝ) * q) * (η * q * (m_B : ℝ)) ≤ (1 / 16 : ℝ) * (η * q * (m_B : ℝ)) := by
      nlinarith only [hq_le_one, hqm]
    linarith only [hεG_m_le_q2, h1, h2]
  have hd_lo_ub : (d_lo : ℝ) ≤ (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q * (m_B : ℝ) -
      ε_G * (m : ℝ) - (((r - 1) * Δ_L : ℕ) : ℝ) := by
    have hΔL_nn : (0 : ℝ) ≤ (Δ_L : ℝ) := Nat.cast_nonneg Δ_L
    linarith only [hd_lo_le_ub, hrΔ_err, hεG_err, hΔL_nn]
  have hΔB_lb : q * (n : ℝ) + ε_G * (n : ℝ) + (Δ_L : ℝ) ≤ (Δ_B : ℝ) := by
    have h1 : q * (n : ℝ) + ε_G * (n : ℝ) + (Δ_L : ℝ) ≤ 2 * q * (n : ℝ) + (Δ_L : ℝ) := by
      nlinarith only [hεG_le_q, hn_pos]
    rw [hΔB_def]; exact h1.trans (Nat.le_ceil _)
  have hcodeg_lb : q ^ 2 * (m_B : ℝ) + ε_G * (m : ℝ) + 2 * (Δ_L : ℝ) ≤ (codeg_max : ℝ) := by
    have hεG_q2m : ε_G * (m : ℝ) ≤ q ^ 2 * (m : ℝ) := by
      have hηmB : (1 / 16 : ℝ) * η * (m_B : ℝ) ≤ (m : ℝ) := by
        nlinarith only [hmB_hi_m, hη, hη4, hm_pos]
      have h := mul_le_mul_of_nonneg_left hηmB (sq_nonneg q)
      linarith only [hεG_m_le_q2, h,
        show q ^ 2 * ((1 / 16 : ℝ) * η * (m_B : ℝ)) = (1 / 16 : ℝ) * q ^ 2 * η * (m_B : ℝ) by ring]
    have hmB_le_q2 : q ^ 2 * (m_B : ℝ) ≤ q ^ 2 * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hmB_hi_m (sq_nonneg q)
    rw [hcodeg_def]
    exact (by linarith only [hmB_le_q2, hεG_q2m] :
      q ^ 2 * (m_B : ℝ) + ε_G * (m : ℝ) + 2 * (Δ_L : ℝ) ≤
        2 * q ^ 2 * (m : ℝ) + 2 * (Δ_L : ℝ)).trans (Nat.le_ceil _)
  have hlink_err : B_1 + 3 * (ε_G * (m : ℝ)) + (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) +
      (D_cap : ℝ) ≤ ((7 / 8 : ℝ) * η - η / 4) * (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q *
        (m_B : ℝ) := by
    have hlow : (3 / 4 : ℝ) ≤ 1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η := by
      linarith only [hinv4, hη]
    have hB1_ub : B_1 ≤ (η / 16 : ℝ) * (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q *
        (m_B : ℝ) := by
      have h1 : (d_lo : ℝ) ≤ (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q * (m_B : ℝ) := by
        have hnn : 0 ≤ η * q * (m_B : ℝ) := by positivity
        linarith only [hd_lo_le_ub, hnn]
      rw [hB1_def]; nlinarith only [h1, hη]
    have hDcap_err : (D_cap : ℝ) ≤ (1 / 12 : ℝ) * η * q * (m_B : ℝ) := by
      have h1 : q ^ 2 * η / (4 * (r : ℝ)) ≤ (1 / 12 : ℝ) * η * q := by
        rw [div_le_iff₀ (by positivity)]
        have hqη_pos : 0 ≤ q * η := by positivity
        have hq_le_r : q ≤ (1 / 3 : ℝ) * (r : ℝ) := by linarith only [hq_le_one, hrR]
        have h2 := mul_le_mul_of_nonneg_left hq_le_r hqη_pos
        linarith only [h2]
      nlinarith only [hDcap_le, h1, hmB_pos]
    have hrem : 3 * (ε_G * (m : ℝ)) + (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) + (D_cap : ℝ) ≤
        (1 / 3 : ℝ) * η * q * (m_B : ℝ) := by linarith only [hεG_err, hrΔ_err, hDcap_err]
    have hqmB_nn : 0 ≤ η * q * (m_B : ℝ) := by positivity
    have h1 : (1 / 3 : ℝ) * η * q * (m_B : ℝ) ≤
        (9 / 16 : ℝ) * η * (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q * (m_B : ℝ) := by
      nlinarith only [hlow, hqmB_nn]
    have heq : ((7 / 8 : ℝ) * η - η / 4) * (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q *
        (m_B : ℝ) =
        (5 / 8 : ℝ) * η * (1 - 1 / ((r : ℝ) + 1) + (7 / 8 : ℝ) * η) * q * (m_B : ℝ) := by ring
    rw [heq]; linarith only [hB1_ub, hrem, h1]
  have hpot1_rate : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) +
      c1 * (n : ℝ) * (T : ℝ) ≤ B_1 * (T : ℝ) := by
    have hterm : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) ≤ B_1 / 2 := by
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hnum : ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) ≤
          (r : ℝ) * ((8 / p) * q * (m : ℝ)) * (4 * q ^ 2 * (m : ℝ)) :=
        mul_le_mul (mul_le_mul hr1 hΔB_ub (Nat.cast_nonneg _) (by positivity))
          hcodeg_ub (Nat.cast_nonneg _) (by positivity)
      have hquot : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) ≤
          (1024 * (r : ℝ) / (p * α)) * q ^ 2 * (m : ℝ) := by
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hT_ge_m
        have hsimp : 2 * ((r : ℝ) * ((8 / p) * q * (m : ℝ)) * (4 * q ^ 2 * (m : ℝ)) /
            ((α / 16) * q * (m : ℝ))) = (1024 * (r : ℝ) / (p * α)) * q ^ 2 * (m : ℝ) := by
          field_simp [hp0.ne', hα_pos.ne', hq_pos.ne', hm_pos.ne']; ring
        linarith only [hdiv, hsimp]
      have hq_small : (1024 * (r : ℝ) / (p * α)) * q ≤ η / 128 := by
        have hsimp : (1024 * (r : ℝ) / (p * α)) * q =
            (1024 * p / (10 ^ 6 * (r : ℝ) ^ 3)) * η := by
          rw [hq_def]
          field_simp [hp0.ne', hα_pos.ne', (show (r : ℝ) ≠ 0 by linarith only [hrR])]
          dsimp only [α]; ring
        rw [hsimp]
        have hr3 : (27 : ℝ) ≤ (r : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hr 3
        have hc : 1024 * p / (10 ^ 6 * (r : ℝ) ^ 3) ≤ 1 / 128 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hp1, hr3]
        nlinarith only [hc, hη]
      have hqm : (1 / 4 : ℝ) * q * (m : ℝ) ≤ (d_lo : ℝ) := by
        nlinarith only [hd_lo_ge_half, hmB_lo_m, hq_pos]
      have hB1_lo : (η / 128) * q * (m : ℝ) ≤ B_1 / 2 := by
        rw [hB1_def]; nlinarith only [hη, hqm]
      have hq2 : q ^ 2 = q * q := by ring
      have hqm_nn : 0 ≤ q * (m : ℝ) := by positivity
      rw [hq2] at hquot; nlinarith only [hquot, hq_small, hB1_lo, hqm_nn]
    have hqn : (1 / 8 : ℝ) * q * p * (n : ℝ) ≤ (d_lo : ℝ) := by
      nlinarith only [hd_lo_ge_half, hmB_lo_n, hq_pos]
    have hB1_n : c1 * (n : ℝ) ≤ B_1 / 2 := by rw [hc1_def, hB1_def]; nlinarith only [hη, hqn]
    have hdiv_le : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) / (T : ℝ) ≤
        B_1 - c1 * (n : ℝ) := by
      have heq : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) =
          2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) / (T : ℝ) := by ring
      linarith only [hterm, hB1_n, heq]
    linarith only [(div_le_iff₀ hT_posR).mp hdiv_le]
  have hpot3_rate : C.Nonempty → 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) +
      c3 * (n : ℝ) * (T : ℝ) ≤ B_3 * (T : ℝ) := by
    intro hCne
    have hmC_pos_nat : m_C ≠ 0 := by
      intro h0
      rcases hCne with ⟨v, hv⟩
      have hpos := Finset.card_pos.mpr
        ⟨v, Finset.mem_inter.mpr ⟨hv, mem_multipartitePart_iff.mpr rfl⟩⟩
      rw [hCcard v.1, h0] at hpos; exact Nat.lt_irrefl 0 hpos
    have hmC_lo : (p / 2) * (m : ℝ) ≤ (m_C : ℝ) := by
      rcases hmC with h0 | ⟨hlo, _⟩
      · exact (hmC_pos_nat h0).elim
      · exact hlo
    have hterm : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) ≤ B_3 / 2 := by
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hnum : ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) ≤
          (r : ℝ) * ((8 / p) * q * (m : ℝ)) * (87 * q * ε_loss * (m : ℝ)) :=
        mul_le_mul (mul_le_mul hr1 hΔB_ub (Nat.cast_nonneg _) (by positivity))
          hΔL_ub (Nat.cast_nonneg _) (by positivity)
      have hquot : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) ≤
          (22272 * (r : ℝ) * q / (p * α)) * ε_loss * (m : ℝ) := by
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hT_ge_m
        have hsimp : 2 * ((r : ℝ) * ((8 / p) * q * (m : ℝ)) * (87 * q * ε_loss * (m : ℝ)) /
            ((α / 16) * q * (m : ℝ))) = (22272 * (r : ℝ) * q / (p * α)) * ε_loss * (m : ℝ) := by
          field_simp [hp0.ne', hα_pos.ne', hq_pos.ne', hm_pos.ne']; ring
        linarith only [hdiv, hsimp]
      have hq_small : 22272 * (r : ℝ) * q / (p * α) ≤ p / 4 := by
        have hsimp : 22272 * (r : ℝ) * q / (p * α) =
            (22272 * η / (10 ^ 6 * (r : ℝ) ^ 3)) * p := by
          rw [hq_def]
          field_simp [hp0.ne', hα_pos.ne', (show (r : ℝ) ≠ 0 by linarith only [hrR])]
          dsimp only [α]; ring
        rw [hsimp]
        have hr3 : (27 : ℝ) ≤ (r : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hr 3
        have hc : 22272 * η / (10 ^ 6 * (r : ℝ) ^ 3) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hη4, hr3]
        nlinarith only [hc, hp0]
      have hB3_lo : (p / 4) * ε_loss * (m : ℝ) ≤ B_3 / 2 := by
        rw [hB3_def]; nlinarith only [hεl_pos, hmC_lo]
      have hcmp := mul_le_mul_of_nonneg_right hq_small (show 0 ≤ ε_loss * (m : ℝ) by positivity)
      linarith only [hquot, hcmp, hB3_lo]
    have hpm : (p ^ 2 / 4) * (n : ℝ) ≤ (m_C : ℝ) := by nlinarith only [hmC_lo, hm_lo, hp0]
    have hB3_n : c3 * (n : ℝ) ≤ B_3 / 2 := by rw [hc3_def, hB3_def]; nlinarith only [hεl_pos, hpm]
    have hdiv_le : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) / (T : ℝ) ≤
        B_3 - c3 * (n : ℝ) := by
      have heq : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) =
          2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) / (T : ℝ) := by ring
      linarith only [hterm, hB3_n, heq]
    linarith only [(div_le_iff₀ hT_posR).mp hdiv_le]
  have h2_ub : ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) ≤ (η / 200) * (m : ℝ) := by
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    have hsimp : (r : ℝ) * ((8 / p) * q) = (8 * α * p / (10 ^ 6 * (r : ℝ) ^ 3)) * η := by
      rw [hq_def]; field_simp [hp0.ne', (show (r : ℝ) ≠ 0 by linarith only [hrR])]
      dsimp only [α]; ring
    have hc : (r : ℝ) * ((8 / p) * q) ≤ η / 200 := by
      rw [hsimp]
      have hr3 : (27 : ℝ) ≤ (r : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hr 3
      have h1 : 8 * α * p / (10 ^ 6 * (r : ℝ) ^ 3) ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hα_pos, hα_le, hp0, hp1, hr3]
      nlinarith only [h1, hη]
    calc ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ)
        ≤ (r : ℝ) * ((8 / p) * q * (m : ℝ)) :=
          mul_le_mul hr1 hΔB_ub (Nat.cast_nonneg _) (by positivity)
      _ = ((r : ℝ) * ((8 / p) * q)) * (m : ℝ) := by ring
      _ ≤ (η / 200) * (m : ℝ) := mul_le_mul_of_nonneg_right hc hm_pos.le
  exact ⟨hd_lo_Nfac, hT_pos, hT_le, hd_lo_ub, hΔB_lb, hcodeg_lb, hlink_err, hpot1_rate,
    hpot3_rate, h2_ub⟩

/-- **Cover-down lemma**: given a dense `K_r`-divisible `r`-partite graph `G` on `Fin r × Fin n`
and nested balanced vertex subsets `C ⊆ B` with `B_clean := B \ C`, extracts a `K_r`-decomposable
subgraph `D_step ≤ G` covering all edges outside `B`, avoiding all edges inside `C`, and keeping
degree loss inside `B` at most `(η / 100) * m` (and into `C` at most `ε_loss * m_C`). -/
theorem exists_cover_down {r : ℕ} (hr : 3 ≤ r) {η p : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hp0 : 0 < p) (hp_le : p ≤ η / 32) :
    ∃ ε_loss ε_G : ℝ, ∃ N_cd : ℕ,
      0 < ε_loss ∧ 0 < ε_G ∧ ε_loss ≤ η / 200 ∧ ε_G ≤ ε_loss / 4 ∧
      ∀ {n m m_C : ℕ}, N_cd ≤ n →
        (p / 2) * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ p * (n : ℝ) →
        (m_C = 0 ∨ ((p / 2) * (m : ℝ) ≤ (m_C : ℝ) ∧ (m_C : ℝ) ≤ p * (m : ℝ))) →
        ∀ (B C : Finset (Fin r × Fin n)), C ⊆ B →
          (∀ i : Fin r, (B ∩ multipartitePart r n i).card = m) →
          (∀ i : Fin r, (C ∩ multipartitePart r n i).card = m_C) →
          ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
            G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
            (fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η) * (n : ℝ) ≤
              (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
            (∀ x : Fin r × Fin n, ∀ b : Fin r, b ≠ x.1 →
              (fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η) * ((m - m_C : ℕ) : ℝ) ≤
                (G.crossDegree ((B \ C) ∩ multipartitePart r n b) x : ℝ)) →
            (∀ v ∈ B, ∀ a b : Fin r, a ≠ v.1 → b ≠ v.1 →
              |(G.crossDegree (B ∩ multipartitePart r n a) v : ℝ) -
                (G.crossDegree (B ∩ multipartitePart r n b) v : ℝ)| ≤ 2 * ε_G * (m : ℝ)) →
            (∀ x ∈ Finset.univ \ B, ∀ a b : Fin r, a ≠ x.1 → b ≠ x.1 →
              |(G.crossDegree ((B \ C) ∩ multipartitePart r n a) x : ℝ) -
                (G.crossDegree ((B \ C) ∩ multipartitePart r n b) x : ℝ)| ≤
                2 * ε_loss * (m : ℝ)) →
            ∃ D_step : SimpleGraph (Fin r × Fin n),
              D_step ≤ G ∧
              D_step.HasPureCliqueDecomp r ∧
              (∀ u v, (G \ D_step).Adj u v → u ∈ B ∧ v ∈ B) ∧
              (∀ u ∈ C, ∀ v ∈ C, ¬ D_step.Adj u v) ∧
              (∀ [DecidableRel D_step.Adj], ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
                (D_step.crossDegree (B ∩ multipartitePart r n c) v : ℝ) ≤
                  (η / 100) * (m : ℝ)) ∧
              (∀ [DecidableRel D_step.Adj], ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
                C.Nonempty →
                (D_step.crossDegree (C ∩ multipartitePart r n c) v : ℝ) ≤
                  ε_loss * (m_C : ℝ)) := by
  classical
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp1 : p ≤ 1 / 128 := by linarith only [hp_le, hη4]
  let α : ℝ := η / 4
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ 1 / 16 := by dsimp only [α]; linarith only [hη4]
  let q : ℝ := α * p ^ 2 * η / (10 ^ 6 * (r : ℝ) ^ 4)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hr4_ge : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hrR])
  have hq_le_one : q ≤ 1 / 10 ^ 6 := by
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
    have h1 : α * p ^ 2 ≤ 1 := by nlinarith only [hα_pos, hα_le, hp2, sq_nonneg p]
    have hnum : α * p ^ 2 * η ≤ 1 := by
      have hαp2_nn : 0 ≤ α * p ^ 2 := by positivity
      nlinarith only [h1, hαp2_nn, hη, hη4]
    dsimp only [q]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hnum, hr4_ge]
  have hq_le_η : q ≤ η / 10 ^ 6 := by
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
    have h1 : α * p ^ 2 ≤ 1 := by nlinarith only [hα_pos, hα_le, hp2, sq_nonneg p]
    dsimp only [q]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : α * p ^ 2 * η ≤ η := by nlinarith only [h1, hη]
    nlinarith only [h2, hr4_ge, hη]
  let ε_loss : ℝ := p * q ^ 4 * η / (10 ^ 6 * (r : ℝ) ^ 6)
  have hεl_pos : 0 < ε_loss := by dsimp only [ε_loss]; positivity
  have hεl_le : ε_loss ≤ η / 200 := by
    have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq_pos.le (by linarith only [hq_le_one])
    have hr6 : (1 : ℝ) ≤ (r : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hrR])
    have hpq4 : p * q ^ 4 ≤ 1 := by
      nlinarith only [hp0, hp1, hq4, show 0 ≤ q ^ 4 by positivity]
    dsimp only [ε_loss]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : p * q ^ 4 * η * 200 ≤ 200 * η := by nlinarith only [hpq4, hη]
    nlinarith only [h1, hr6, hη]
  let ε_G : ℝ := ε_loss * α * p ^ 3 * q / (10 ^ 8 * (r : ℝ) ^ 4)
  have hεG_pos : 0 < ε_G := by dsimp only [ε_G]; positivity
  have hεG_le : ε_G ≤ ε_loss / 4 := by
    have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
    have h1 : α * p ^ 3 ≤ 1 := by
      nlinarith only [hα_pos, hα_le, hp3, show 0 ≤ p ^ 3 by positivity]
    have hprod : α * p ^ 3 * q ≤ 1 := by
      nlinarith only [h1, hq_pos, hq_le_one, show 0 ≤ α * p ^ 3 by positivity]
    dsimp only [ε_G]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ε_loss * α * p ^ 3 * q ≤ ε_loss := by
      have heq : ε_loss * α * p ^ 3 * q = ε_loss * (α * p ^ 3 * q) := by ring
      rw [heq]; nlinarith only [hprod, hεl_pos]
    nlinarith only [h2, hr4_ge, hεl_pos]
  have hεG_le_q : ε_G ≤ q := by
    have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le (by linarith only [hp1])
    have h1 : ε_loss * α ≤ 1 := by
      nlinarith only [hεl_pos, hεl_le, hη4, hα_pos, hα_le]
    have hprod : ε_loss * α * p ^ 3 ≤ 1 := by
      nlinarith only [h1, hp3, show 0 ≤ p ^ 3 by positivity, show 0 ≤ ε_loss * α by positivity]
    dsimp only [ε_G]; rw [div_le_iff₀ (by positivity)]
    have h2 : ε_loss * α * p ^ 3 * q ≤ q := by nlinarith only [hprod, hq_pos]
    nlinarith only [h2, hr4_ge, hq_pos]
  obtain ⟨N_rand, hRand⟩ := exists_random_cover_subgraph hr hp0 (by linarith only [hp1]) hq_pos
    (by linarith only [hq_le_one]) hεG_pos
  obtain ⟨N_nib, hNib⟩ := exists_approx_clique_decomp hr
    (show (0 : ℝ) < (3 / 4 : ℝ) * η by positivity) hεG_pos
  obtain ⟨N_fac, hFac⟩ := exists_link_factor_cover hr hα_pos
  let c1 : ℝ := η * q * p / 256
  obtain ⟨N_pot1, hN_pot1⟩ := exists_poly_exp_lt 2 (show 0 < c1 by dsimp only [c1]; positivity)
    (show 0 < 1 / (2 * (r : ℝ) ^ 3 * Real.exp 2) by positivity)
  let c3 : ℝ := ε_loss * p ^ 2 / 8
  obtain ⟨N_pot3, hN_pot3⟩ := exists_poly_exp_lt 1 (show 0 < c3 by dsimp only [c3]; positivity)
    (show 0 < 1 / (2 * (r : ℝ) ^ 2) by positivity)
  let N_size : ℕ :=
    max (Nat.ceil (((N_fac : ℝ) + 4) / ((3 / 16 : ℝ) * q * p)) + 1)
      (max (Nat.ceil (64 / (α * q * p)) + 1)
        (max (Nat.ceil (64 * (r : ℝ) / (q ^ 2 * η * p)) + 1)
          (Nat.ceil (20 / (q * ε_loss * p)) + 1)))
  let N_cd : ℕ := max (max N_rand N_nib) (max (max N_pot1 N_pot3) (max N_size 2))
  refine ⟨ε_loss, ε_G, N_cd, hεl_pos, hεG_pos, hεl_le, hεG_le, ?_⟩
  intro n m m_C hn hm_lo hm_hi hmC B C hCB hBcard hCcard G _ hdiv hmin hBclean_min
    hB_bal hA_bal
  have hn_rand : N_rand ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn_nib : N_nib ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hn_pot1 : N_pot1 ≤ n :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hn
  have hn_pot3 : N_pot3 ≤ n :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hn
  have hn_size : N_size ≤ n :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hn
  have hn2 : 2 ≤ n :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hn_m : (n : ℝ) ≤ (2 / p) * (m : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith only [hm_lo]
  have hδ_lo : 1 - 1 / ((r : ℝ) + 1) ≤ fractionalCliqueDecompThreshold r :=
    one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
  have hmC_le_m : m_C ≤ m := by
    have i0 : Fin r := ⟨0, by omega⟩
    rw [← hCcard i0, ← hBcard i0]
    exact Finset.card_le_card (Finset.inter_subset_inter_right hCB)
  have hmC_le_pm : (m_C : ℝ) ≤ p * (m : ℝ) := by
    rcases hmC with rfl | ⟨_, hhi⟩
    · simp only [Nat.cast_zero]; positivity
    · exact hhi
  let m_B : ℕ := m - m_C
  have hmB_cast : (m_B : ℝ) = (m : ℝ) - (m_C : ℝ) := Nat.cast_sub hmC_le_m
  have hmB_lo_m : (1 / 2 : ℝ) * (m : ℝ) ≤ (m_B : ℝ) := by
    rw [hmB_cast]; nlinarith only [hmC_le_pm, hp1, hm_pos]
  have hmB_hi_m : (m_B : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m m_C
  have hmB_lo_n : (p / 4) * (n : ℝ) ≤ (m_B : ℝ) := by linarith only [hm_lo, hmB_lo_m]
  have hmB_pos : (0 : ℝ) < (m_B : ℝ) := lt_of_lt_of_le (by positivity) hmB_lo_n
  have h1_size : (N_fac : ℝ) + 4 ≤ (3 / 16 : ℝ) * q * p * (n : ℝ) := by
    have hle : Nat.ceil (((N_fac : ℝ) + 4) / ((3 / 16 : ℝ) * q * p)) + 1 ≤ n :=
      (le_max_left _ _).trans hn_size
    have hR : ((N_fac : ℝ) + 4) / ((3 / 16 : ℝ) * q * p) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (((N_fac : ℝ) + 4) / ((3 / 16 : ℝ) * q * p)) ≤ n))
    have hmul := (div_le_iff₀ (show 0 < (3 / 16 : ℝ) * q * p by positivity)).mp hR
    linarith only [hmul]
  have h2_size : 64 ≤ α * q * p * (n : ℝ) := by
    have hle : Nat.ceil (64 / (α * q * p)) + 1 ≤ n :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn_size
    have hR : 64 / (α * q * p) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (64 / (α * q * p)) ≤ n))
    have hmul := (div_le_iff₀ (show 0 < α * q * p by positivity)).mp hR
    linarith only [hmul]
  have h3_size : 64 * (r : ℝ) ≤ q ^ 2 * η * p * (n : ℝ) := by
    have hle : Nat.ceil (64 * (r : ℝ) / (q ^ 2 * η * p)) + 1 ≤ n :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hn_size
    have hR : 64 * (r : ℝ) / (q ^ 2 * η * p) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (64 * (r : ℝ) / (q ^ 2 * η * p)) ≤ n))
    have hmul := (div_le_iff₀ (show 0 < q ^ 2 * η * p by positivity)).mp hR
    linarith only [hmul]
  have h4_size : 20 ≤ q * ε_loss * p * (n : ℝ) := by
    have hle : Nat.ceil (20 / (q * ε_loss * p)) + 1 ≤ n :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hn_size
    have hR : 20 / (q * ε_loss * p) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (20 / (q * ε_loss * p)) ≤ n))
    have hmul := (div_le_iff₀ (show 0 < q * ε_loss * p by positivity)).mp hR
    linarith only [hmul]
  let A : Finset (Fin r × Fin n) := Finset.univ \ B
  let B_clean : Finset (Fin r × Fin n) := B \ C
  have hBc_card : ∀ i : Fin r, (B_clean ∩ multipartitePart r n i).card = m_B := fun i ↦ by
    have heq : B_clean ∩ multipartitePart r n i =
        (B ∩ multipartitePart r n i) \ (C ∩ multipartitePart r n i) := by
      ext z; simp only [B_clean, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [heq, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.inter_subset_inter_right hCB), hBcard i, hCcard i]
  have hη_r : (7 / 8 : ℝ) * η ≤ 1 / ((r : ℝ) + 1) := by
    let x₀ : Fin r × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let b₀ : Fin r := ⟨1, by omega⟩
    have hlo : (fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η) * (m_B : ℝ) ≤
        (G.crossDegree (B_clean ∩ multipartitePart r n b₀) x₀ : ℝ) :=
      hBclean_min x₀ b₀ (by simp only [x₀, b₀, ne_eq, Fin.ext_iff]; omega)
    have hhi : (G.crossDegree (B_clean ∩ multipartitePart r n b₀) x₀ : ℝ) ≤ (m_B : ℝ) := by
      rw [crossDegree_def, ← hBc_card b₀]
      exact_mod_cast Finset.card_le_card fun w hw ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hw).1
    have hmul : (fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η) * (m_B : ℝ) ≤
        1 * (m_B : ℝ) := by linarith only [hlo, hhi]
    have hle1 : fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η ≤ 1 :=
      le_of_mul_le_mul_right hmul hmB_pos
    linarith only [hδ_lo, hle1]
  have hG_mp : ∀ u v, G.Adj u v → u.1 ≠ v.1 := fun u v huv heq ↦
    hdiv.1.2.2 u.1 u (mem_multipartitePart_iff.mpr rfl) v
      (mem_multipartitePart_iff.mpr heq.symm) huv
  obtain ⟨H_cd, hH_le, hH_bip, hH_degA, hH_degB, hH_link, hH_codeg, hH_nonnbr⟩ :=
    hRand hn_rand hm_lo (by nlinarith only [hm_hi, hp1, hn_pos]) B C hBcard G
  let G_B0 : SimpleGraph (Fin r × Fin n) := restrictGraph G B
  let G_1 : SimpleGraph (Fin r × Fin n) := G \ (H_cd ⊔ G_B0)
  let Δ : ℕ := max 1 (Nat.ceil (4 * q * ε_loss * (m : ℝ)))
  let Δ_L : ℕ := (17 * Δ + 1) + Nat.floor (ε_G * (n : ℝ))
  obtain ⟨hεG_m_le_q2, hΔ_pos, hm_le_n, hn_bal, hmin_gap, hΔ_B, hΔ_A, hΔL_ub⟩ :=
    cover_down_nibble_bounds (m_C := m_C) hr hη hη4 hp0 hp_le hq_pos hq_le_η rfl rfl
      hεG_le_q hn_pos hm_lo hm_hi hn_m hmB_lo_m h4_size rfl rfl
  obtain ⟨D_nib, hDnib_le_G1, hDnib_dec, hLtot_deg⟩ :=
    PaperLib.SimpleGraph.cover_down_nibble_phase
      (r := r) (n := n) (m := m) (Δ := Δ)
      (η_in := (7 / 8 : ℝ) * η) (η_out := (3 / 4 : ℝ) * η) (q := q)
      (ε_A := ε_loss) (ε_B := ε_G) (ε_G := ε_G) (ε_nib := ε_G)
      hr hΔ_pos hn_bal
      (mul_nonneg (by norm_num) hη.le) hq_pos.le hεG_pos.le hm_le_n hmin_gap
      hΔ_B hΔ_A B B_clean Finset.sdiff_subset hBcard G H_cd hdiv hmin hB_bal hA_bal hH_le hH_bip
      hH_degA hH_degB (fun G₂ _ h2d h2m ↦ hNib hn_nib G₂ h2d h2m)
  let L_tot : SimpleGraph (Fin r × Fin n) := G_1 \ D_nib
  let L_A : SimpleGraph (Fin r × Fin n) := restrictGraph L_tot A
  let L_AB : SimpleGraph (Fin r × Fin n) := bipGraph L_tot A B
  have hLA_deg : ∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 →
      L_A.crossDegree (multipartitePart r n j) x ≤ Δ_L := fun x _ j hjx ↦ by
    refine (?_ : L_A.crossDegree (multipartitePart r n j) x ≤
      L_tot.crossDegree (multipartitePart r n j) x).trans (hLtot_deg x j hjx)
    rw [crossDegree_def, crossDegree_def]
    exact Finset.card_le_card fun w hw ↦
      (mem_crossNeighbors_iff _ _ _ _).mpr
        ⟨((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
         ((mem_crossNeighbors_iff _ _ _ _).mp hw).2.1⟩
  have hLAB_deg : ∀ x : Fin r × Fin n, ∀ j : Fin r, j ≠ x.1 →
      L_AB.crossDegree (multipartitePart r n j) x ≤ Δ_L := fun x j hjx ↦ by
    refine (?_ : L_AB.crossDegree (multipartitePart r n j) x ≤
      L_tot.crossDegree (multipartitePart r n j) x).trans (hLtot_deg x j hjx)
    rw [crossDegree_def, crossDegree_def]
    exact Finset.card_le_card fun w hw ↦
      (mem_crossNeighbors_iff _ _ _ _).mpr
        ⟨((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
         ((mem_crossNeighbors_iff _ _ _ _).mp hw).2.1⟩
  let D_cap : ℕ := Nat.floor ((q ^ 2 * η / (4 * (r : ℝ))) * (m_B : ℝ))
  obtain ⟨hDcap_pos, hDcap_le, hε_conc, hΔL_edge_ub, hslack_deg⟩ :=
    cover_down_cleanup_bounds hr hη hη4 hp0 hp_le hq_pos hq_le_η rfl hεG_m_le_q2
      hm_lo hn_m hmB_lo_m hmB_lo_n h3_size hΔL_ub rfl
  have hdisj_AB : Disjoint A B_clean :=
    Finset.disjoint_left.mpr fun z hzA hzBc ↦
      (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzBc).1
  obtain ⟨D_A, hDA_le, hLA_le_DA, hDA_dec, hDA_supp, hDA_degA, hDA_degB⟩ :=
    PaperLib.SimpleGraph.cover_down_cleanup_phase
      (r := r) (n := n) (m_B := m_B) (Δ_L := Δ_L) (D_cap := D_cap)
      (η := (7 / 8 : ℝ) * η) (q := q) (ε_conc := ε_G * (m : ℝ))
      hr hDcap_pos (mul_pos (by norm_num) hη) hη_r
      hε_conc hΔL_edge_ub hslack_deg A B_clean hdisj_AB hBc_card G H_cd L_A hG_mp
      (fun _ _ h ↦ h.1.1.1) (fun _ _ h ↦ h.2) hLA_deg hH_bip hBclean_min hH_codeg hH_nonnbr
  have hDA_le_G : D_A ≤ G := hDA_le.trans (sup_le (sup_le (fun _ _ h ↦ h.1.1.1) hH_le)
    (fun _ _ h ↦ h.1))
  have hDnib_le_G : D_nib ≤ G := hDnib_le_G1.trans sdiff_le
  have hdisj_nib_DA : Disjoint D_nib D_A :=
    disjoint_iff_not_adj.mpr fun u v ⟨h1, h2⟩ ↦ by
      have hG1 : G_1.Adj u v := hDnib_le_G1 h1
      rcases hDA_le h2 with (hLA | hH) | hBc
      · exact hLA.1.2 h1
      · exact hG1.2 (Or.inl hH)
      · exact hG1.2 (Or.inr ⟨hBc.1, (Finset.mem_sdiff.mp hBc.2.1).1,
          (Finset.mem_sdiff.mp hBc.2.2).1⟩)
  let D_done : SimpleGraph (Fin r × Fin n) := D_nib ⊔ D_A
  have hDdone_le : D_done ≤ G := sup_le hDnib_le_G hDA_le_G
  have hDdone_dec : D_done.HasPureCliqueDecomp r :=
    hasPureCliqueDecomp_sup_of_disjoint hDnib_dec hDA_dec hdisj_nib_DA
  have hDdone_div : D_done.IsCliqueDivisibleMultipartite (multipartitePart r n) :=
    ((hasPureCliqueDecomp_iff_hasCliqueDecomposition).mp hDdone_dec).isCliqueDivisibleMultipartite
      (isMultipartiteWith_of_not_adj_fst_eq fun u v heq h ↦ hG_mp u v (hDdone_le h) heq)
  have hGrem_div : (G \ D_done).IsCliqueDivisibleMultipartite (multipartitePart r n) :=
    isCliqueDivisibleMultipartite_sdiff hDdone_le hdiv hDdone_div
  let R : SimpleGraph (Fin r × Fin n) := (H_cd \ D_A) ⊔ L_AB
  let G_B : SimpleGraph (Fin r × Fin n) := G_B0 \ D_A
  have hR_bip : ∀ u v, R.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := fun u v h ↦ by
    rcases h with ⟨hH, _⟩ | ⟨_, hAB⟩
    · exact (hH_bip u v hH).elim (fun h ↦ Or.inl ⟨h.1, (Finset.mem_sdiff.mp h.2).1⟩)
        (fun h ↦ Or.inr ⟨(Finset.mem_sdiff.mp h.1).1, h.2⟩)
    · exact hAB
  have hGrem_eq : G \ D_done = R ⊔ G_B := by
    ext u v
    simp only [D_done, R, G_B, G_B0, G_1, L_tot, L_AB, restrictGraph_adj, bipGraph_adj,
      sdiff_adj, sup_adj]
    constructor
    · rintro ⟨hG, hnot⟩
      have hnNib : ¬ D_nib.Adj u v := fun h ↦ hnot (Or.inl h)
      have hnDA : ¬ D_A.Adj u v := fun h ↦ hnot (Or.inr h)
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · exact Or.inr ⟨⟨hG, huB, hvB⟩, hnDA⟩
      · by_cases hH : H_cd.Adj u v
        · exact Or.inl (Or.inl ⟨hH, hnDA⟩)
        · refine Or.inl (Or.inr ⟨⟨⟨hG, fun h ↦ h.elim hH (fun hB ↦ hvB hB.2.2)⟩, hnNib⟩,
            Or.inr ⟨huB, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩⟩⟩)
      · by_cases hH : H_cd.Adj u v
        · exact Or.inl (Or.inl ⟨hH, hnDA⟩)
        · refine Or.inl (Or.inr ⟨⟨⟨hG, fun h ↦ h.elim hH (fun hB ↦ huB hB.2.1)⟩, hnNib⟩,
            Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huB⟩, hvB⟩⟩)
      · exfalso
        have huA : u ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huB⟩
        have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩
        have hG1uv : G_1.Adj u v := ⟨hG, fun h ↦ h.elim
          (fun hH ↦ (hH_bip u v hH).elim (fun h' ↦ hvB (Finset.mem_sdiff.mp h'.2).1)
            (fun h' ↦ huB (Finset.mem_sdiff.mp h'.1).1))
          (fun hB ↦ huB hB.2.1)⟩
        exact hnDA (hLA_le_DA ⟨⟨hG1uv, hnNib⟩, huA, hvA⟩)
    · rintro ((⟨hH, hnDA⟩ | ⟨⟨⟨hG, hnotHB⟩, hnNib⟩, hAB⟩) | ⟨⟨hG, huB, hvB⟩, hnDA⟩)
      · refine ⟨hH_le hH, fun h ↦ h.elim (fun hN ↦ (hDnib_le_G1 hN).2 (Or.inl hH)) hnDA⟩
      · refine ⟨hG, fun h ↦ h.elim hnNib fun hDA ↦ ?_⟩
        rcases hDA_le hDA with (hLA | hH) | hBc
        · rcases hAB with ⟨_, hvB⟩ | ⟨huB, _⟩
          · exact (Finset.mem_sdiff.mp hLA.2.2).2 hvB
          · exact (Finset.mem_sdiff.mp hLA.2.1).2 huB
        · exact hnotHB (Or.inl hH)
        · rcases hAB with ⟨huA, _⟩ | ⟨_, hvA⟩
          · exact (Finset.mem_sdiff.mp huA).2 (Finset.mem_sdiff.mp hBc.2.1).1
          · exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_sdiff.mp hBc.2.2).1
      · refine ⟨hG, fun h ↦ h.elim
          (fun hN ↦ (hDnib_le_G1 hN).2 (Or.inr ⟨hG, huB, hvB⟩)) hnDA⟩
  have hR_le_G : R ≤ G := fun u v h ↦ ((hGrem_eq ▸ Or.inl h : (G \ D_done).Adj u v)).1
  have hR_bal : ∀ x ∈ A, ∀ j k : Fin r, j ≠ x.1 → k ≠ x.1 →
      R.crossDegree (multipartitePart r n j) x = R.crossDegree (multipartitePart r n k) x := by
    have hEq : ∀ x ∈ A, ∀ j : Fin r,
        R.crossDegree (multipartitePart r n j) x =
          (G \ D_done).crossDegree (multipartitePart r n j) x := fun x hxA j ↦ by
      rw [crossDegree_def, crossDegree_def]; congr 1; ext w
      simp only [hGrem_eq, mem_crossNeighbors_iff, sup_adj]
      exact ⟨fun ⟨hw, hR⟩ ↦ ⟨hw, Or.inl hR⟩, fun ⟨hw, h⟩ ↦ ⟨hw, h.elim id fun hB ↦
        ((Finset.mem_sdiff.mp hxA).2 hB.1.2.1).elim⟩⟩
    intro x hxA j k hjx hkx
    rw [hEq x hxA j, hEq x hxA k]
    exact hGrem_div.2 x.1 j k hjx.symm hkx.symm x (mem_multipartitePart_iff.mpr rfl)
  have hDA_degB_le : ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
      D_A.crossDegree (multipartitePart r n c) v ≤ D_cap := fun v hvB c hcv ↦ by
    by_cases hvBc : v ∈ B_clean
    · exact hDA_degB v hvBc c hcv
    · have hz : D_A.crossDegree (multipartitePart r n c) v = 0 := by
        rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_union.mp (hDA_supp v w ((mem_crossNeighbors_iff _ _ _ _).mp hw).2).1
          with hvA | hvBc'
        · exact (Finset.mem_sdiff.mp hvA).2 hvB
        · exact hvBc hvBc'
      rw [hz]; exact Nat.zero_le _
  let d_lo : ℕ := Nat.floor ((1 - 1 / ((r : ℝ) + 1) + (3 / 4 : ℝ) * η) * q * (m_B : ℝ))
  let T : ℕ := Nat.floor ((α / 2) * (d_lo : ℝ))
  let Δ_B : ℕ := Nat.ceil (2 * q * (n : ℝ) + (Δ_L : ℝ))
  let codeg_max : ℕ := Nat.ceil (2 * q ^ 2 * (m : ℝ) + 2 * (Δ_L : ℝ))
  let B_1 : ℝ := (η / 16) * (d_lo : ℝ)
  let B_3 : ℝ := ε_loss * (m_C : ℝ)
  obtain ⟨hd_lo_Nfac, hT_pos, hT_le, hd_lo_ub, hΔB_lb, hcodeg_lb, hlink_err, hpot1_rate,
      hpot3_rate, h2_ub⟩ :=
    cover_down_link_bounds hr hη hη4 hp0 hp_le rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hεG_le_q hεG_m_le_q2 hn_pos hm_lo hm_hi hn_m hmB_lo_m hmB_hi_m hmB_lo_n hmC
      h1_size h2_size h3_size hΔL_ub hDcap_le C hCcard
  obtain ⟨hR_deg_lo, hR_deg_B, hR_codeg, hR_degC, hR_link, hpot1, hpot3⟩ :=
    PaperLib.SimpleGraph.cover_down_link_hypotheses
      (r := r) (n := n) (m_B := m_B) (d_lo := d_lo) (T := T) (Δ_B := Δ_B)
      (codeg_max := codeg_max) (Δ_L := Δ_L) (D_cap := D_cap)
      (η_B := (7 / 8 : ℝ) * η) (α := α) (q := q)
      (ε_Am := ε_G * (m : ℝ)) (ε_Bn := ε_G * (n : ℝ))
      (B_1 := B_1) (B_3 := B_3) (c₁ := c1) (c₃ := c3)
      hr hT_pos B C
      (mul_nonneg (by norm_num) hη.le) hq_pos.le hα_pos.le
      (by linarith only [hα_le]) (by dsimp only [α]; linarith only [hη])
      (mul_nonneg hεG_pos.le (Nat.cast_nonneg m))
      (mul_nonneg hεG_pos.le (Nat.cast_nonneg n))
      hd_lo_ub hΔB_lb hcodeg_lb hlink_err hpot1_rate
      (hN_pot1 n hn_pot1) hpot3_rate (fun _ ↦ by simpa only [pow_one] using hN_pot3 n hn_pot3)
      hBc_card G H_cd L_AB D_A R G_B rfl rfl hBclean_min hH_bip hH_degA hH_degB hH_link hH_codeg
      hLAB_deg hDA_degA hDA_degB_le
  obtain ⟨D_AB, hDAB_le, hR_le_DAB, hDAB_dec, _, hDAB_noC, hDAB_degB, hDAB_degC⟩ :=
    hFac B C hCB R G_B (fun u v h ↦ hG_mp u v (hR_le_G h)) hR_bip hR_bal
      (fun u v h ↦ hG_mp u v h.1.1) (fun _ _ h ↦ h.1.2)
      hd_lo_Nfac hT_pos hT_le hR_deg_lo hR_deg_B hR_codeg hR_degC hR_link hpot1 hpot3
  have hDAB_le_rem : D_AB ≤ G \ D_done := by
    rw [hGrem_eq]; exact hDAB_le.trans (sup_le_sup_left (deleteInside_le G_B C) R)
  have hdisj_done_AB : Disjoint D_done D_AB :=
    disjoint_iff_not_adj.mpr fun _ _ ⟨h1, h2⟩ ↦ (hDAB_le_rem h2).2 h1
  let D_step : SimpleGraph (Fin r × Fin n) := D_done ⊔ D_AB
  refine ⟨D_step, sup_le hDdone_le (hDAB_le_rem.trans sdiff_le),
    hasPureCliqueDecomp_sup_of_disjoint hDdone_dec hDAB_dec hdisj_done_AB, ?_, ?_, ?_, ?_⟩
  · intro u v ⟨hG, hnot⟩
    have hrem : (G \ D_done).Adj u v := ⟨hG, fun h ↦ hnot (Or.inl h)⟩
    rw [hGrem_eq] at hrem
    rcases hrem with hR | hGB
    · exact (hnot (Or.inr (hR_le_DAB hR))).elim
    · exact hGB.1.2
  · intro u huC v hvC hD
    rcases hD with (hNib | hDA) | hDAB
    · exact (hDnib_le_G1 hNib).2 (Or.inr ⟨hDnib_le_G hNib, hCB huC, hCB hvC⟩)
    · rcases Finset.mem_union.mp (hDA_supp u v hDA).1 with huA | huBc
      · exact (Finset.mem_sdiff.mp huA).2 (hCB huC)
      · exact (Finset.mem_sdiff.mp huBc).2 huC
    · exact hDAB_noC u huC v hvC hDAB
  · intro dD v hvB c hcv
    have hDnib_z : D_nib.crossDegree (B ∩ multipartitePart r n c) v = 0 := by
      rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwBP, hN⟩
      exact (hDnib_le_G1 hN).2 (Or.inr ⟨hDnib_le_G hN, hvB, (Finset.mem_inter.mp hwBP).1⟩)
    have hDA_le_cap : D_A.crossDegree (B ∩ multipartitePart r n c) v ≤ D_cap := by
      refine (?_ : D_A.crossDegree (B ∩ multipartitePart r n c) v ≤
        D_A.crossDegree (multipartitePart r n c) v).trans (hDA_degB_le v hvB c hcv)
      rw [crossDegree_def, crossDegree_def]
      exact Finset.card_le_card fun w hw ↦
        (mem_crossNeighbors_iff _ _ _ _).mpr
          ⟨(Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).2,
           ((mem_crossNeighbors_iff _ _ _ _).mp hw).2⟩
    have hsum : D_step.crossDegree (B ∩ multipartitePart r n c) v =
        D_nib.crossDegree (B ∩ multipartitePart r n c) v +
          D_A.crossDegree (B ∩ multipartitePart r n c) v +
          D_AB.crossDegree (B ∩ multipartitePart r n c) v := by
      dsimp only [D_step, D_done]
      rw [crossDegree_sup_of_disjoint hdisj_done_AB, crossDegree_sup_of_disjoint hdisj_nib_DA]
    rw [hsum, hDnib_z, zero_add]
    have hR : ((D_A.crossDegree (B ∩ multipartitePart r n c) v +
        D_AB.crossDegree (B ∩ multipartitePart r n c) v : ℕ) : ℝ) ≤
        (D_cap : ℝ) + ((r - 1 : ℕ) : ℝ) * (Nat.ceil (2 * q * (n : ℝ) + (Δ_L : ℝ)) : ℝ) := by
      push_cast
      have h1 : (D_A.crossDegree (B ∩ multipartitePart r n c) v : ℝ) ≤ (D_cap : ℝ) := by
        exact_mod_cast hDA_le_cap
      have h2 : (D_AB.crossDegree (B ∩ multipartitePart r n c) v : ℝ) ≤
          ((r - 1 : ℕ) : ℝ) * (Nat.ceil (2 * q * (n : ℝ) + (Δ_L : ℝ)) : ℝ) := by
        have hnat : D_AB.crossDegree (B ∩ multipartitePart r n c) v ≤
            (r - 1) * Nat.ceil (2 * q * (n : ℝ) + (Δ_L : ℝ)) := hDAB_degB v hvB c hcv
        simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
      linarith only [h1, h2]
    have h1_ub : (D_cap : ℝ) ≤ (η / 200) * (m : ℝ) := by
      have hq2 : q ^ 2 ≤ 1 / 100 := by nlinarith only [hq_pos, hq_le_one]
      have hfrac : q ^ 2 * η / (4 * (r : ℝ)) ≤ η / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : q ^ 2 * η * 200 ≤ 2 * η := by nlinarith only [hq2, hη]
        nlinarith only [h1, hrR, hη]
      have hDcap_m : (D_cap : ℝ) ≤ (q ^ 2 * η / (4 * (r : ℝ))) * (m : ℝ) :=
        hDcap_le.trans (mul_le_mul_of_nonneg_left hmB_hi_m (by positivity))
      exact hDcap_m.trans (mul_le_mul_of_nonneg_right hfrac hm_pos.le)
    have h2_ub' : ((r - 1 : ℕ) : ℝ) * (Nat.ceil (2 * q * (n : ℝ) + (Δ_L : ℝ)) : ℝ) ≤
        (η / 200) * (m : ℝ) := h2_ub
    linarith only [hR, h1_ub, h2_ub']
  · intro dD v hvB c hcv hCne
    have hDnib_z : D_nib.crossDegree (C ∩ multipartitePart r n c) v = 0 := by
      rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwCP, hN⟩
      exact (hDnib_le_G1 hN).2 (Or.inr ⟨hDnib_le_G hN, hvB, hCB (Finset.mem_inter.mp hwCP).1⟩)
    have hDA_z : D_A.crossDegree (C ∩ multipartitePart r n c) v = 0 := by
      rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwCP, hD⟩
      rcases Finset.mem_union.mp (hDA_supp v w hD).2 with hwA | hwBc
      · exact (Finset.mem_sdiff.mp hwA).2 (hCB (Finset.mem_inter.mp hwCP).1)
      · exact (Finset.mem_sdiff.mp hwBc).2 (Finset.mem_inter.mp hwCP).1
    have hsum : D_step.crossDegree (C ∩ multipartitePart r n c) v =
        D_nib.crossDegree (C ∩ multipartitePart r n c) v +
          D_A.crossDegree (C ∩ multipartitePart r n c) v +
          D_AB.crossDegree (C ∩ multipartitePart r n c) v := by
      dsimp only [D_step, D_done]
      rw [crossDegree_sup_of_disjoint hdisj_done_AB, crossDegree_sup_of_disjoint hdisj_nib_DA]
    rw [hsum, hDnib_z, hDA_z, zero_add, zero_add]
    exact (hDAB_degC v hvB c hcv hCne).le

end

end SimpleGraph
