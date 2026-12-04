module

public import PaperLib.Geometry.Discrete.AperiodicOrder.QuasiPeriodicSet

import Mathlib.Analysis.Real.Sqrt

/-!
# Linear Repetitivity of Sturmian Point Sets for Slope `√2 - 1`

This module proves under standard Lean axioms that for $\theta = \sqrt{2} - 1 \in (0, 1)$ and
every $\rho > 0$, the Sturmian point set `PaperLib.AperiodicOrder.omegaAlphaRho (Real.sqrt 2 - 1) ρ`
is linearly repetitive (`PaperLib.AperiodicOrder.IsLinearlyRepetitive1D`), providing a linearly
repetitive aperiodic quasicrystal at $\rho = 2$ and contrasting with periodic rational slopes
$p / q$.

## Main declarations

- `PaperLib.AperiodicOrder.one_div_five_mul_le_abs_mul_sqrt_two_sub_one_sub`
- `PaperLib.AperiodicOrder.exists_beattyStep_block_match_sqrt_two_sub_one`
- `PaperLib.AperiodicOrder.isLinearlyRepetitive1D_omegaAlphaRho_sqrt_two_sub_one`
- `PaperLib.AperiodicOrder.isLinearlyRepetitive1D_and_periodic_omegaAlphaRho_div`
-/

public section

open Set

namespace PaperLib.AperiodicOrder

/-! ### 1. Quadratic Diophantine Lower Bound for `√2 - 1` -/

section DiophantineBound

private noncomputable abbrev silverSlope : ℝ := Real.sqrt 2 - 1

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  refine ⟨by rw [show (1 : ℝ) = Real.sqrt 1 by simp]
             exact Real.sqrt_lt_sqrt zero_le_one one_lt_two, ?_⟩
  have hlt : Real.sqrt 2 < Real.sqrt (9 / 4) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  rwa [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hlt

private lemma silverSlope_bounds : 0 < silverSlope ∧ silverSlope < 1 / 2 :=
  ⟨by dsimp [silverSlope]; linarith [sqrt_two_bounds.1],
    by dsimp [silverSlope]; linarith [sqrt_two_bounds.2]⟩

private lemma silverSlope_sq_add_two_mul : silverSlope ^ 2 + 2 * silverSlope = 1 := by
  dsimp [silverSlope]; nlinarith [Real.sq_sqrt zero_le_two]

private lemma norm_silverSlope_ne_zero {q : ℕ} (hq : 1 ≤ q) (p : ℤ) :
    p ^ 2 + 2 * p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
  intro hzero
  have hsqZ : (p + (q : ℤ)) ^ 2 = 2 * (q : ℤ) ^ 2 := by
    calc (p + (q : ℤ)) ^ 2 = (p ^ 2 + 2 * p * (q : ℤ) - (q : ℤ) ^ 2) + 2 * (q : ℤ) ^ 2 := by ring
      _ = 2 * (q : ℤ) ^ 2 := by rw [hzero, zero_add]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let r : ℚ := |((p + (q : ℤ) : ℤ) : ℚ) / (q : ℚ)|
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast abs_nonneg _
  have hr_sq : (r : ℝ) ^ 2 = 2 := by
    have hsqR : ((p + (q : ℤ) : ℤ) : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by exact_mod_cast hsqZ
    have hcast : (r : ℝ) = |((p + (q : ℤ) : ℤ) : ℝ) / (q : ℝ)| := by dsimp [r]; push_cast; rfl
    rw [hcast, sq_abs, div_pow, hsqR, mul_div_cancel_right₀ _ (ne_of_gt (sq_pos_of_pos hqR_pos))]
  exact irrational_sqrt_two ⟨r, by rw [← hr_sq, Real.sqrt_sq hr_nn]⟩

/-- Quadratic Diophantine bound `1 / (5 * q) ≤ |q * (√2 - 1) - p|` for `1 ≤ q` and `p : ℤ`. -/
theorem one_div_five_mul_le_abs_mul_sqrt_two_sub_one_sub {q : ℕ} (hq : 1 ≤ q) (p : ℤ) :
    1 / (5 * (q : ℝ)) ≤ |(q : ℝ) * (Real.sqrt 2 - 1) - (p : ℝ)| := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h5q_pos : (0 : ℝ) < 5 * (q : ℝ) := by positivity
  by_cases hhalf : 1 / 2 ≤ |(q : ℝ) * silverSlope - (p : ℝ)|
  · exact ((div_le_div_iff₀ h5q_pos zero_lt_two).mpr (by linarith)).trans hhalf
  · push Not at hhalf
    let conj : ℝ := -Real.sqrt 2 - 1
    let N : ℤ := p ^ 2 + 2 * p * (q : ℤ) - (q : ℤ) ^ 2
    have hprod : ((q : ℝ) * silverSlope - (p : ℝ)) * ((q : ℝ) * conj - (p : ℝ)) = (N : ℝ) := by
      dsimp [silverSlope, conj, N]; push_cast; nlinarith [Real.sq_sqrt zero_le_two]
    have hN_ge : (1 : ℝ) ≤ |(N : ℝ)| := by
      exact_mod_cast Int.one_le_abs (norm_silverSlope_ne_zero hq p)
    have hmul_ge : (1 : ℝ) ≤ |(q : ℝ) * silverSlope - (p : ℝ)| * |(q : ℝ) * conj - (p : ℝ)| := by
      rwa [← abs_mul, hprod]
    have hconj_le : |(q : ℝ) * conj - (p : ℝ)| ≤ 5 * (q : ℝ) := by
      rw [show (q : ℝ) * conj - (p : ℝ) = ((q : ℝ) * silverSlope - (p : ℝ)) -
        2 * Real.sqrt 2 * (q : ℝ) by dsimp [silverSlope, conj]; ring]
      have htri := abs_sub ((q : ℝ) * silverSlope - (p : ℝ)) (2 * Real.sqrt 2 * (q : ℝ))
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2 * (q : ℝ))] at htri
      nlinarith [sqrt_two_bounds.2]
    exact (div_le_iff₀ h5q_pos).mpr
      (hmul_ge.trans (mul_le_mul_of_nonneg_left hconj_le (abs_nonneg _)))

end DiophantineBound

/-! ### 2. Discontinuity Partition and Pell Mesh Hitting Bound -/

section PellMeshAndStepRecurrence

private def pellDenom : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * pellDenom (k + 1) + pellDenom k

private def pellNumer : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * pellNumer (k + 1) + pellNumer k

private lemma pellDenom_pos (k : ℕ) : 0 < pellDenom k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => decide
    | k + 2 => have := ih k (by omega); simp only [pellDenom]; omega

private lemma pellDenom_le_succ (k : ℕ) : pellDenom k ≤ pellDenom (k + 1) := by
  cases k with
  | zero => decide
  | succ k => simp only [pellDenom]; omega

private lemma pell_approx_eq (k : ℕ) :
    (pellDenom k : ℝ) * silverSlope - (pellNumer k : ℝ) =
      (-1 : ℝ) ^ k * silverSlope ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [pellDenom, pellNumer]
    | 1 =>
      simp only [pellDenom, pellNumer, Nat.cast_ofNat, Int.cast_one]
      rw [show (-1 : ℝ) ^ 1 * silverSlope ^ (1 + 1) = -silverSlope ^ 2 by ring]
      linarith [silverSlope_sq_add_two_mul]
    | k + 2 =>
      have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
      have h1 : 1 - 2 * silverSlope = silverSlope ^ 2 := by linarith [silverSlope_sq_add_two_mul]
      simp only [pellDenom, pellNumer, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      calc (2 * (pellDenom (k + 1) : ℝ) + (pellDenom k : ℝ)) * silverSlope -
            (2 * (pellNumer (k + 1) : ℝ) + (pellNumer k : ℝ))
          = 2 * ((-1 : ℝ) ^ (k + 1) * silverSlope ^ (k + 2)) +
              (-1 : ℝ) ^ k * silverSlope ^ (k + 1) := by linarith [ih0, ih1]
        _ = (-1 : ℝ) ^ k * silverSlope ^ (k + 1) * (1 - 2 * silverSlope) := by ring
        _ = (-1 : ℝ) ^ (k + 2) * silverSlope ^ (k + 3) := by rw [h1]; ring

private lemma pellDenom_mul_pow_le_one (k : ℕ) : (pellDenom k : ℝ) * silverSlope ^ k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [pellDenom]
    | 1 => simp only [pellDenom, Nat.cast_ofNat, pow_one]; linarith [silverSlope_bounds.2]
    | k + 2 =>
      have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
      simp only [pellDenom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hθ0 : 0 ≤ silverSlope := silverSlope_bounds.1.le
      have hle1 := mul_le_mul_of_nonneg_right ih1 (show 0 ≤ 2 * silverSlope by positivity)
      have hle2 := mul_le_mul_of_nonneg_right ih0 (show 0 ≤ silverSlope ^ 2 by positivity)
      have hsplit : (2 * (pellDenom (k + 1) : ℝ) + (pellDenom k : ℝ)) * silverSlope ^ (k + 2) =
          ((pellDenom (k + 1) : ℝ) * silverSlope ^ (k + 1)) * (2 * silverSlope) +
            ((pellDenom k : ℝ) * silverSlope ^ k) * silverSlope ^ 2 := by ring
      linarith [silverSlope_sq_add_two_mul]

private lemma silverSlope_pow_sub_succ (k : ℕ) :
    silverSlope ^ (k + 1) - silverSlope ^ (k + 2) =
      silverSlope ^ (k + 2) + silverSlope ^ (k + 3) := by
  have h1 : 1 - silverSlope = silverSlope + silverSlope ^ 2 := by
    linarith [silverSlope_sq_add_two_mul]
  calc silverSlope ^ (k + 1) - silverSlope ^ (k + 2)
      = silverSlope ^ (k + 1) * (1 - silverSlope) := by ring
    _ = silverSlope ^ (k + 2) + silverSlope ^ (k + 3) := by rw [h1]; ring

private noncomputable def pellVal (j : ℕ) (p : ℤ) : ℝ := (j : ℝ) * silverSlope - (p : ℝ)

private lemma pellVal_add_one (j : ℕ) (p : ℤ) (k : ℕ) :
    pellVal (j + pellDenom k) (p + pellNumer k) =
      pellVal j p + (-1 : ℝ) ^ k * silverSlope ^ (k + 1) := by
  simp only [pellVal, Nat.cast_add, Int.cast_add]; linarith [pell_approx_eq k]

private lemma pellVal_add_two (j : ℕ) (p : ℤ) (k : ℕ) :
    pellVal (j + 2 * pellDenom k) (p + 2 * pellNumer k) =
      pellVal j p + 2 * ((-1 : ℝ) ^ k * silverSlope ^ (k + 1)) := by
  simp only [pellVal, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  linarith [pell_approx_eq k]

private lemma pell_mesh_cover (k : ℕ) (z : ℝ) :
    ∃ (jL jR : ℕ) (pL pR : ℤ),
      jL < pellDenom (k + 1) ∧ jR < pellDenom (k + 1) ∧ pellVal jL pL ≤ z ∧ z ≤ pellVal jR pR ∧
      (pellVal jR pR - pellVal jL pL = silverSlope ^ (k + 1) ∨
        (pellVal jR pR - pellVal jL pL = silverSlope ^ (k + 1) + silverSlope ^ (k + 2) ∧
          (Even k → jR < pellDenom k) ∧ (¬ Even k → jL < pellDenom k))) := by
  induction k with
  | zero =>
    let n : ℤ := ⌊z⌋
    have hn_le : (n : ℝ) ≤ z := Int.floor_le z
    have hz_lt : z < (n : ℝ) + 1 := Int.lt_floor_add_one z
    rcases le_or_gt z (silverSlope + (n : ℝ)) with hle | hgt
    · exact ⟨0, 1, -n, -n, by decide, by decide, by simp [pellVal, hn_le],
        by simpa [pellVal, sub_neg_eq_add] using hle, Or.inl (by simp [pellVal])⟩
    · refine ⟨1, 0, -n, -(n + 1), by decide, by decide,
        by simpa [pellVal, sub_neg_eq_add] using hgt.le, by simpa [pellVal] using hz_lt.le,
        Or.inr ⟨?_, fun _ ↦ by decide, fun h ↦ absurd Even.zero h⟩⟩
      change ((0 : ℕ) : ℝ) * silverSlope - ((-(n + 1) : ℤ) : ℝ) -
        (((1 : ℕ) : ℝ) * silverSlope - ((-n : ℤ) : ℝ)) = silverSlope ^ 1 + silverSlope ^ 2
      push_cast; linarith [silverSlope_sq_add_two_mul]
  | succ k ih =>
    rcases ih with ⟨jL, jR, pL, pR, hjL, hjR, hzL, hzR, hgap⟩
    have hq_pos : 0 < pellDenom k := pellDenom_pos k
    have hq2 : pellDenom (k + 1 + 1) = 2 * pellDenom (k + 1) + pellDenom k := rfl
    have hsplit := silverSlope_pow_sub_succ k
    by_cases hk : Even k
    · have hnot1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hs1 : pellVal (jR + pellDenom (k + 1)) (pR + pellNumer (k + 1)) =
          pellVal jR pR - silverSlope ^ (k + 2) := by
        rw [pellVal_add_one, pow_succ, hk.neg_one_pow]; ring
      rcases le_or_gt (pellVal jR pR - silverSlope ^ (k + 2)) z with hm1 | hm1
      · exact ⟨jR + pellDenom (k + 1), jR, pR + pellNumer (k + 1), pR, by omega, by omega,
          by linarith [hs1], hzR, Or.inl (by linarith [hs1])⟩
      · rcases hgap with hE1 | ⟨hE2, hRk, _⟩
        · exact ⟨jL, jR + pellDenom (k + 1), pL, pR + pellNumer (k + 1), by omega, by omega,
            hzL, by linarith [hs1], Or.inr ⟨by linarith [hs1, hE1, hsplit],
              fun h ↦ absurd h hnot1, fun _ ↦ hjL⟩⟩
        · have hjRk : jR < pellDenom k := hRk hk
          have hs2 : pellVal (jR + 2 * pellDenom (k + 1)) (pR + 2 * pellNumer (k + 1)) =
              pellVal jR pR - 2 * silverSlope ^ (k + 2) := by
            rw [pellVal_add_two, pow_succ, hk.neg_one_pow]; ring
          rcases le_or_gt (pellVal jR pR - 2 * silverSlope ^ (k + 2)) z with hm2 | hm2
          · exact ⟨jR + 2 * pellDenom (k + 1), jR + pellDenom (k + 1),
              pR + 2 * pellNumer (k + 1), pR + pellNumer (k + 1), by omega, by omega,
              by linarith [hs2], by linarith [hs1], Or.inl (by linarith [hs1, hs2])⟩
          · exact ⟨jL, jR + 2 * pellDenom (k + 1), pL, pR + 2 * pellNumer (k + 1), by omega,
              by omega, hzL, by linarith [hs2], Or.inr ⟨by linarith [hs2, hE2, hsplit],
                fun h ↦ absurd h hnot1, fun _ ↦ hjL⟩⟩
    · have hev1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hs1 : pellVal (jL + pellDenom (k + 1)) (pL + pellNumer (k + 1)) =
          pellVal jL pL + silverSlope ^ (k + 2) := by
        rw [pellVal_add_one, hev1.neg_one_pow, one_mul]
      rcases le_or_gt z (pellVal jL pL + silverSlope ^ (k + 2)) with hm1 | hm1
      · exact ⟨jL, jL + pellDenom (k + 1), pL, pL + pellNumer (k + 1), by omega, by omega,
          hzL, by linarith [hs1], Or.inl (by linarith [hs1])⟩
      · rcases hgap with hO1 | ⟨hO2, _, hLk⟩
        · exact ⟨jL + pellDenom (k + 1), jR, pL + pellNumer (k + 1), pR, by omega, by omega,
            by linarith [hs1], hzR, Or.inr ⟨by linarith [hs1, hO1, hsplit],
              fun _ ↦ hjR, fun h ↦ absurd hev1 h⟩⟩
        · have hjLk : jL < pellDenom k := hLk hk
          have hs2 : pellVal (jL + 2 * pellDenom (k + 1)) (pL + 2 * pellNumer (k + 1)) =
              pellVal jL pL + 2 * silverSlope ^ (k + 2) := by
            rw [pellVal_add_two, hev1.neg_one_pow, one_mul]
          rcases le_or_gt z (pellVal jL pL + 2 * silverSlope ^ (k + 2)) with hm2 | hm2
          · exact ⟨jL + pellDenom (k + 1), jL + 2 * pellDenom (k + 1),
              pL + pellNumer (k + 1), pL + 2 * pellNumer (k + 1), by omega, by omega,
              by linarith [hs1], by linarith [hs2], Or.inl (by linarith [hs1, hs2])⟩
          · exact ⟨jL + 2 * pellDenom (k + 1), jR, pL + 2 * pellNumer (k + 1), pR, by omega,
              by omega, by linarith [hs2], hzR, Or.inr ⟨by linarith [hs2, hO2, hsplit],
                fun _ ↦ hjR, fun h ↦ absurd hev1 h⟩⟩

private lemma exists_fract_mem_Ico_of_pell_mesh {u v : ℝ} (hu0 : 0 ≤ u) (hv1 : v ≤ 1)
    {k : ℕ} (hwidth : silverSlope ^ (k + 1) + silverSlope ^ (k + 2) < v - u) (n₀ : ℤ) :
    ∃ j : ℕ, j < pellDenom (k + 1) ∧
      u ≤ Int.fract (((n₀ + (j : ℤ) : ℤ) : ℝ) * silverSlope) ∧
      Int.fract (((n₀ + (j : ℤ) : ℤ) : ℝ) * silverSlope) < v := by
  let z : ℝ := (u + v) / 2 - (n₀ : ℝ) * silverSlope
  obtain ⟨jL, jR, pL, pR, hjL, hjR, hzL, hzR, hgap⟩ := pell_mesh_cover k z
  have hθ_pos : 0 < silverSlope ^ (k + 2) := pow_pos silverSlope_bounds.1 (k + 2)
  have hlen : pellVal jR pR - pellVal jL pL ≤ silverSlope ^ (k + 1) + silverSlope ^ (k + 2) := by
    rcases hgap with h1 | ⟨h2, _⟩ <;> linarith
  obtain ⟨j, p, hj_lt, hclose⟩ : ∃ (j : ℕ) (p : ℤ), j < pellDenom (k + 1) ∧
      |pellVal j p - z| ≤ (silverSlope ^ (k + 1) + silverSlope ^ (k + 2)) / 2 := by
    rcases le_or_gt (z - pellVal jL pL) ((silverSlope ^ (k + 1) + silverSlope ^ (k + 2)) / 2) with
      hL | hR
    · exact ⟨jL, pL, hjL, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨jR, pR, hjR, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let y : ℝ := ((n₀ + (j : ℤ) : ℤ) : ℝ) * silverSlope - (p : ℝ)
  have hy_lu := abs_lt.mp (show |y - (u + v) / 2| < (v - u) / 2 by
    have heq : y - (u + v) / 2 = pellVal j p - z := by dsimp [y, z, pellVal]; push_cast; ring
    rw [heq]; linarith)
  have hfr : Int.fract (((n₀ + (j : ℤ) : ℤ) : ℝ) * silverSlope) = y :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨p, by dsimp [y]; ring⟩⟩
  exact ⟨j, hj_lt, hfr ▸ (by linarith : u ≤ y), hfr ▸ (by linarith : y < v)⟩

private lemma exists_silverSlope_pow_lt (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, silverSlope ^ (k + 1) + silverSlope ^ (k + 2) < 1 / (5 * (m : ℝ)) := by
  have hpow2 : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      push_cast; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k),
        show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
  obtain ⟨k, hk⟩ := exists_nat_gt (5 * (m : ℝ))
  refine ⟨k, ?_⟩
  have hp := pow_le_pow_left₀ silverSlope_bounds.1.le silverSlope_bounds.2.le (k + 1)
  have hsum : silverSlope ^ (k + 1) + silverSlope ^ (k + 2) < 2 * silverSlope ^ (k + 1) := by
    have hpos := pow_pos silverSlope_bounds.1 (k + 1)
    have hfac : silverSlope ^ (k + 2) = silverSlope ^ (k + 1) * silverSlope := by ring
    nlinarith [silverSlope_bounds.2]
  have h2pow : 2 * ((1 / 2 : ℝ) ^ (k + 1)) = 1 / (2 : ℝ) ^ k := by
    rw [one_div_pow]; field_simp; ring
  have hle_inv : 1 / (2 : ℝ) ^ k ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (hpow2 k)
  have hlt_m : 1 / ((k : ℝ) + 1) < 1 / (5 * (m : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

private lemma fract_const_on_discontinuity_free_Ico {α u v y : ℝ} {m : ℕ}
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (huy : u ≤ y) (hyv : y < v)
    (hgap : ∀ r : ℕ, r ≤ m →
      ¬ (u < Int.fract (-(r : ℝ) * α) ∧ Int.fract (-(r : ℝ) * α) < v))
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    (Int.fract (y + (i : ℝ) * α) < α) ↔ (Int.fract (u + (i : ℝ) * α) < α) := by
  let f₀ : ℝ := Int.fract (u + (i : ℝ) * α)
  let N₀ : ℤ := ⌊u + (i : ℝ) * α⌋
  have hf₀_nn : 0 ≤ f₀ := Int.fract_nonneg _; have hf₀_lt : f₀ < 1 := Int.fract_lt_one _
  have hu_eq : u + (i : ℝ) * α = (N₀ : ℝ) + f₀ := (Int.floor_add_fract _).symm
  have hsum_lt_one : f₀ + (y - u) < 1 := by
    by_contra hge; push Not at hge
    let z : ℝ := u + (1 - f₀)
    have hzf : Int.fract (-(i : ℝ) * α) = z :=
      Int.fract_eq_iff.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith,
        ⟨-(N₀ + 1), by dsimp [z]; push_cast; linarith⟩⟩
    exact hgap i him ⟨hzf ▸ (by dsimp [z]; linarith), hzf ▸ (by dsimp [z]; linarith)⟩
  rw [Int.fract_eq_iff.mpr ⟨by linarith, hsum_lt_one, ⟨N₀, by linarith⟩⟩]
  change (f₀ + (y - u) < α) ↔ (f₀ < α)
  refine ⟨fun h ↦ by linarith, fun hf_lt ↦ ?_⟩
  by_contra hge; push Not at hge
  let z : ℝ := u + (α - f₀)
  have hi_cast : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hi1).symm
  have hzf : Int.fract (-((i - 1 : ℕ) : ℝ) * α) = z :=
    Int.fract_eq_iff.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith,
      ⟨-N₀, by dsimp [z]; push_cast; linarith [hu_eq, congrArg (· * α) hi_cast]⟩⟩
  exact hgap (i - 1) (by omega) ⟨hzf ▸ (by dsimp [z]; linarith), hzf ▸ (by dsimp [z]; linarith)⟩

private lemma silver_gap_ge (q : ℕ) {m : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m) (p : ℤ) {w : ℝ}
    (hw_pos : 0 < w) (hw_eq : w = (q : ℝ) * silverSlope - (p : ℝ) ∨
      w = -((q : ℝ) * silverSlope - (p : ℝ))) : 1 / (5 * (m : ℝ)) ≤ w := by
  have hbd := one_div_five_mul_le_abs_mul_sqrt_two_sub_one_sub hq1 p
  have hqmR : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
  have hdiv : 1 / (5 * (m : ℝ)) ≤ 1 / (5 * (q : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have habs : |(q : ℝ) * (Real.sqrt 2 - 1) - (p : ℝ)| = w := by
    change |(q : ℝ) * silverSlope - (p : ℝ)| = w
    rcases hw_eq with hw | hw
    · rw [← hw, abs_of_pos hw_pos]
    · rw [show (q : ℝ) * silverSlope - (p : ℝ) = -w by linarith, abs_neg, abs_of_pos hw_pos]
  exact hdiv.trans (habs ▸ hbd)

private lemma exists_discontinuity_free_Ico (k₀ : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ Int.fract ((k₀ : ℝ) * silverSlope) ∧
      Int.fract ((k₀ : ℝ) * silverSlope) < v ∧ v ≤ 1 ∧ 1 / (5 * (m : ℝ)) ≤ v - u ∧
      ∀ r : ℕ, r ≤ m →
        ¬ (u < Int.fract (-(r : ℝ) * silverSlope) ∧ Int.fract (-(r : ℝ) * silverSlope) < v) := by
  classical
  let Dm : Finset ℝ :=
    insert 1 ((Finset.range (m + 1)).image fun r : ℕ ↦ Int.fract (-(r : ℝ) * silverSlope))
  have h0_mem : (0 : ℝ) ∈ Dm := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have h1_mem : (1 : ℝ) ∈ Dm := Finset.mem_insert_self 1 _
  let x₀ : ℝ := Int.fract ((k₀ : ℝ) * silverSlope)
  let Dlo := Dm.filter fun d ↦ d ≤ x₀; let Dhi := Dm.filter fun d ↦ x₀ < d
  have hlo_ne : Dlo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_mem, Int.fract_nonneg _⟩⟩
  have hhi_ne : Dhi.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1_mem, Int.fract_lt_one _⟩⟩
  let u : ℝ := Dlo.max' hlo_ne; let v : ℝ := Dhi.min' hhi_ne
  have hu_mem : u ∈ Dm ∧ u ≤ x₀ := Finset.mem_filter.mp (Finset.max'_mem Dlo hlo_ne)
  have hv_mem : v ∈ Dm ∧ x₀ < v := Finset.mem_filter.mp (Finset.min'_mem Dhi hhi_ne)
  have hu0 : 0 ≤ u := Finset.le_max' Dlo 0 (Finset.mem_filter.mpr ⟨h0_mem, Int.fract_nonneg _⟩)
  have hv1 : v ≤ 1 := Finset.min'_le Dhi 1 (Finset.mem_filter.mpr ⟨h1_mem, Int.fract_lt_one _⟩)
  have huv_pos : 0 < v - u := by linarith [hu_mem.2, hv_mem.2]
  refine ⟨u, v, hu0, hu_mem.2, hv_mem.2, hv1, ?_, fun r hr ⟨_, _⟩ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hu_mem.1 with hu_one | hu_img
    · linarith [Int.fract_lt_one ((k₀ : ℝ) * silverSlope)]
    rcases Finset.mem_image.mp hu_img with ⟨r₁, hr₁_mem, hr₁_eq⟩
    have hr₁_le : r₁ ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr₁_mem)
    let z₁ : ℤ := ⌊-(r₁ : ℝ) * silverSlope⌋
    have hu_fl : u = -(r₁ : ℝ) * silverSlope - (z₁ : ℝ) := by
      linarith [hr₁_eq, Int.floor_add_fract (-(r₁ : ℝ) * silverSlope)]
    rcases Finset.mem_insert.mp hv_mem.1 with hv_one | hv_img
    · rcases eq_or_ne r₁ 0 with rfl | hr₁_ne
      · have h0 : u = 0 := by simpa using hr₁_eq.symm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [hv_one, h0, sub_zero, div_le_iff₀ (by positivity)]; linarith
      · exact silver_gap_ge r₁ (Nat.one_le_iff_ne_zero.mpr hr₁_ne) hr₁_le (-1 - z₁) huv_pos
          (Or.inl (by rw [hv_one, hu_fl]; push_cast; ring))
    · rcases Finset.mem_image.mp hv_img with ⟨r₂, hr₂_mem, hr₂_eq⟩
      have hr₂_le : r₂ ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr₂_mem)
      let z₂ : ℤ := ⌊-(r₂ : ℝ) * silverSlope⌋
      have hv_fl : v = -(r₂ : ℝ) * silverSlope - (z₂ : ℝ) := by
        linarith [hr₂_eq, Int.floor_add_fract (-(r₂ : ℝ) * silverSlope)]
      have hr_ne : r₁ ≠ r₂ := fun heq ↦ by subst heq; linarith [hr₁_eq, hr₂_eq]
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have hcq : ((r₂ - r₁ : ℕ) : ℝ) = (r₂ : ℝ) - (r₁ : ℝ) := by
          exact_mod_cast Nat.cast_sub hlt.le
        exact silver_gap_ge (r₂ - r₁) (by omega) (by omega) (z₁ - z₂) huv_pos
          (Or.inr (by rw [hcq, hu_fl, hv_fl]; push_cast; ring))
      · have hcq : ((r₁ - r₂ : ℕ) : ℝ) = (r₁ : ℝ) - (r₂ : ℝ) := by
          exact_mod_cast Nat.cast_sub hgt.le
        exact silver_gap_ge (r₁ - r₂) (by omega) (by omega) (z₂ - z₁) huv_pos
          (Or.inl (by rw [hcq, hu_fl, hv_fl]; push_cast; ring))
  · have hrm : Int.fract (-(r : ℝ) * silverSlope) ∈ Dm := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩)
    rcases le_or_gt (Int.fract (-(r : ℝ) * silverSlope)) x₀ with hle | hgt
    · linarith [Finset.le_max' Dlo _ (Finset.mem_filter.mpr ⟨hrm, hle⟩)]
    · linarith [Finset.min'_le Dhi _ (Finset.mem_filter.mpr ⟨hrm, hgt⟩)]

/-- Linear recurrence of Sturmian step blocks for slope `√2 - 1`: for any `k₀ n₀ : ℤ` and `m : ℕ`,
some offset `j ≤ 30 * max m 1` matches `beattyStep (√2 - 1)` across `1 ≤ i ≤ m`. -/
theorem exists_beattyStep_block_match_sqrt_two_sub_one (k₀ n₀ : ℤ) (m : ℕ) :
    ∃ j : ℕ, j ≤ 30 * max m 1 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m →
        beattyStep (Real.sqrt 2 - 1) (k₀ + (i : ℤ)) =
          beattyStep (Real.sqrt 2 - 1) (n₀ + (j : ℤ) + (i : ℤ)) := by
  classical
  rcases eq_or_ne m 0 with rfl | hm_ne
  · exact ⟨0, Nat.zero_le _, fun i hi1 hi0 ↦ absurd (hi1.trans hi0) (by norm_num)⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  rw [max_eq_left hm]
  have hθ0 : 0 < silverSlope := silverSlope_bounds.1
  have hθ1 : silverSlope < 1 := by linarith [silverSlope_bounds.2]
  obtain ⟨u, v, hu0, hux₀, hx₀v, hv1, hwidth, hno_mid⟩ := exists_discontinuity_free_Ico k₀ hm
  have hex_k := exists_silverSlope_pow_lt m hm
  let k : ℕ := Nat.find hex_k
  have hk_spec : silverSlope ^ (k + 1) + silverSlope ^ (k + 2) < 1 / (5 * (m : ℝ)) :=
    Nat.find_spec hex_k
  have hqk_le : pellDenom (k + 1) ≤ 30 * m := by
    rcases eq_or_ne k 0 with hk0 | hk_pos
    · rw [hk0]; change 2 ≤ 30 * m; omega
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos
      have hk'_lt : k' < Nat.find hex_k := by change k' < k; omega
      have hmin : 1 / (5 * (m : ℝ)) ≤ silverSlope ^ (k' + 1) * (1 + silverSlope) := by
        linarith [not_lt.mp (Nat.find_min hex_k hk'_lt),
          show silverSlope ^ (k' + 1) + silverSlope ^ (k' + 2) =
            silverSlope ^ (k' + 1) * (1 + silverSlope) by ring]
      have hq_stepR : (pellDenom (k' + 2) : ℝ) ≤ 3 * (pellDenom (k' + 1) : ℝ) := by
        exact_mod_cast (show pellDenom (k' + 2) ≤ 3 * pellDenom (k' + 1) by
          have := pellDenom_le_succ k'; simp only [pellDenom]; omega)
      have hprod_le : (pellDenom (k' + 2) : ℝ) * (1 / (5 * (m : ℝ))) ≤ 6 := by
        have h1 := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ pellDenom (k' + 2))
        have h2 := mul_le_mul_of_nonneg_right hq_stepR
          (by positivity : 0 ≤ silverSlope ^ (k' + 1) * (1 + silverSlope))
        nlinarith [pellDenom_mul_pow_le_one (k' + 1), silverSlope_bounds.1, silverSlope_bounds.2]
      have h5m_pos : (0 : ℝ) < 5 * (m : ℝ) := by positivity
      have hqR_le : (pellDenom (k' + 2) : ℝ) ≤ 30 * (m : ℝ) := by
        have := (mul_inv_le_iff₀ h5m_pos).mp (by simpa [one_div] using hprod_le); linarith
      rw [hk']; exact_mod_cast hqR_le
  obtain ⟨j, hj_lt, hju, hjv⟩ :=
    exists_fract_mem_Ico_of_pell_mesh hu0 hv1 (hk_spec.trans_le hwidth) n₀
  refine ⟨j, hj_lt.le.trans hqk_le, fun i hi1 him ↦ ?_⟩
  change beattyStep silverSlope (k₀ + (i : ℤ)) = beattyStep silverSlope (n₀ + (j : ℤ) + (i : ℤ))
  rw [beattyStep_eq_ite_sturmianSeq hθ0 hθ1, beattyStep_eq_ite_sturmianSeq hθ0 hθ1,
    Dynamics.sturmianSeq_apply, Dynamics.sturmianSeq_apply, zero_add, zero_add]
  have hfr_eq : ∀ s : ℤ, Int.fract (((s + (i : ℤ) : ℤ) : ℝ) * silverSlope) =
      Int.fract (Int.fract ((s : ℝ) * silverSlope) + (i : ℝ) * silverSlope) := fun s ↦ by
    rw [Int.fract_fract_add]; congr 1; push_cast; ring
  rw [hfr_eq k₀, hfr_eq (n₀ + (j : ℤ))]
  have hiff := (fract_const_on_discontinuity_free_Ico hu0 hv1 hux₀ hx₀v hno_mid hi1 him).trans
    (fract_const_on_discontinuity_free_Ico hu0 hv1 hju hjv hno_mid hi1 him).symm
  simp only [decide_eq_true_eq, hiff]

end PellMeshAndStepRecurrence

/-! ### 3. Linear Repetitivity of `ω(√2 - 1, ρ)` and Separation Witnesses -/

section LinearRepetitivity

private lemma beattyQuasiPoint_add_nat_bounds {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (k : ℤ) (m : ℕ) :
    (m : ℝ) * min 1 ρ ≤ beattyQuasiPoint α ρ (k + (m : ℤ)) - beattyQuasiPoint α ρ k ∧
      beattyQuasiPoint α ρ (k + (m : ℤ)) - beattyQuasiPoint α ρ k ≤ (m : ℝ) * max 1 ρ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := beattyQuasiPoint_succ_sub_bounds hα0 hα1 (ρ := ρ) (k + (m : ℤ))
    rw [show k + ((m + 1 : ℕ) : ℤ) = (k + (m : ℤ)) + 1 by push_cast; ring]
    push_cast; exact ⟨by linarith [ih.1, hstep.1], by linarith [ih.2, hstep.2]⟩

private lemma exists_first_beattyQuasiPoint_gt {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ : 0 < ρ) (a : ℝ) :
    ∃ n₀ : ℤ, beattyQuasiPoint α ρ (n₀ - 1) ≤ a ∧ a < beattyQuasiPoint α ρ n₀ := by
  classical
  let q := beattyQuasiPoint α ρ; let δ : ℝ := min 1 ρ
  have hδ : 0 < δ := lt_min one_pos hρ
  have hq : StrictMono q := strictMono_beattyQuasiPoint hα0 hα1 hρ
  obtain ⟨N, hN⟩ := exists_nat_gt ((|a| + 1) / δ)
  have hN_mul : |a| + 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hlo : q (-(N : ℤ)) ≤ a := by
    have hb := (beattyQuasiPoint_add_nat_bounds hα0 hα1 (ρ := ρ) (-(N : ℤ)) N).1
    rw [neg_add_cancel, beattyQuasiPoint_zero] at hb; linarith [neg_abs_le a]
  have hhi : a < q (N : ℤ) := by
    have hb := (beattyQuasiPoint_add_nat_bounds hα0 hα1 (ρ := ρ) 0 N).1
    rw [zero_add, beattyQuasiPoint_zero] at hb; linarith [le_abs_self a]
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k ↦ q k ≤ a
  have hS_ne : S.Nonempty :=
    ⟨-(N : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlo⟩⟩
  let k_max : ℤ := S.max' hS_ne
  have hk_mem : k_max ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧ q k_max ≤ a :=
    Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hk_le : q k_max ≤ a := hk_mem.2
  have hk_lt_N : k_max < (N : ℤ) := by
    by_contra hge; linarith [hq.monotone (not_lt.mp hge), hk_le]
  refine ⟨k_max + 1, by rwa [add_sub_cancel_right], ?_⟩
  by_contra hle
  have hsucc_mem : k_max + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk_mem.1).1], by omega⟩, not_lt.mp hle⟩
  linarith [Finset.le_max' S (k_max + 1) hsucc_mem]

private lemma isLinearlyRepetitive1D_omegaAlphaRho_of_step_match {α ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 < ρ) {C : ℕ} (hC : 1 ≤ C)
    (hrec : ∀ (k₀ n₀ : ℤ) (m : ℕ), ∃ j : ℕ, j ≤ C * max m 1 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m →
        beattyStep α (k₀ + (i : ℤ)) = beattyStep α (n₀ + (j : ℤ) + (i : ℤ))) :
    IsLinearlyRepetitive1D (omegaAlphaRho α ρ) := by
  classical
  let q := beattyQuasiPoint α ρ; let δ : ℝ := min 1 ρ; let Δ : ℝ := max 1 ρ
  have hδ : 0 < δ := lt_min one_pos hρ; have hΔ : 0 < Δ := lt_of_lt_of_le hδ min_le_max
  have hq : StrictMono q := strictMono_beattyQuasiPoint hα0 hα1 hρ
  let A : ℝ := (((C : ℝ) + 1) * Δ) / δ; let B : ℝ := ((C : ℝ) + 3) * Δ
  refine ⟨⟨q 0, 0, rfl⟩, A, B, by positivity, by positivity, fun R hR a b hab c d hdiam ↦ ?_⟩
  rcases (omegaAlphaRho α ρ ∩ Set.Ioo c d).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨a', b', ha', _, hb'b, hdisj⟩ := (isLocallyFinite1D_omegaAlphaRho hα0 hα1 hρ
      ).exists_Ioo_disjoint (by linarith [show 0 < A * R + B by positivity] : a < b)
    exact ⟨0, a', b', ha', hb'b, by rw [hemp, image_empty, hdisj]⟩
  · have hpre_eq : q ⁻¹' Set.Ioo c d = q ⁻¹' (omegaAlphaRho α ρ ∩ Set.Ioo c d) := by
      ext k; simp [q, mem_omegaAlphaRho_iff]
    have hfin_idx : (q ⁻¹' Set.Ioo c d).Finite :=
      hpre_eq ▸ (isLocallyFinite1D_omegaAlphaRho hα0 hα1 hρ c d).preimage hq.injective.injOn
    let F : Finset ℤ := hfin_idx.toFinset
    have hF_ne : F.Nonempty := by
      rcases hne with ⟨_, ⟨k, rfl⟩, hk⟩; exact ⟨k, hfin_idx.mem_toFinset.mpr hk⟩
    let k₀ : ℤ := F.min' hF_ne; let k₁ : ℤ := F.max' hF_ne
    have hk₀_le_k₁ : k₀ ≤ k₁ := Finset.min'_le F k₁ (Finset.max'_mem F hF_ne)
    let m : ℕ := (k₁ - k₀).toNat
    have hk₁_eq : k₁ = k₀ + (m : ℤ) := by dsimp [m]; omega
    have hk₀_in : q k₀ ∈ Set.Ioo c d := hfin_idx.mem_toFinset.mp (Finset.min'_mem F hF_ne)
    have hk₁_in : q (k₀ + (m : ℤ)) ∈ Set.Ioo c d :=
      hk₁_eq ▸ hfin_idx.mem_toFinset.mp (Finset.max'_mem F hF_ne)
    have hpat_iff : ∀ k : ℤ, q k ∈ Set.Ioo c d ↔ k₀ ≤ k ∧ k ≤ k₀ + (m : ℤ) := fun k ↦
      ⟨fun hk ↦ ⟨Finset.min'_le F k (hfin_idx.mem_toFinset.mpr hk),
          hk₁_eq ▸ Finset.le_max' F k (hfin_idx.mem_toFinset.mpr hk)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hk₀_in.1.trans_le (hq.monotone h1), (hq.monotone h2).trans_lt hk₁_in.2⟩⟩
    have hm_div : (m : ℝ) ≤ R / δ := by
      have hb_m := (beattyQuasiPoint_add_nat_bounds hα0 hα1 (ρ := ρ) k₀ m).1
      have hbdd : Bornology.IsBounded (omegaAlphaRho α ρ ∩ Set.Ioo c d) :=
        (Metric.isBounded_Ioo c d).subset inter_subset_right
      have hk₁_mem : q (k₀ + (m : ℤ)) ∈ omegaAlphaRho α ρ ∩ Set.Ioo c d :=
        ⟨⟨k₀ + (m : ℤ), rfl⟩, hk₁_in⟩
      have hk₀_mem : q k₀ ∈ omegaAlphaRho α ρ ∩ Set.Ioo c d := ⟨⟨k₀, rfl⟩, hk₀_in⟩
      have hdist := Metric.dist_le_diam_of_mem hbdd hk₁_mem hk₀_mem
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hq.monotone (by omega)))] at hdist
      exact (le_div_iff₀ hδ).mpr (hb_m.trans (hdist.trans hdiam))
    obtain ⟨n₀, hn₀_prev, ha_lt_n₀⟩ := exists_first_beattyQuasiPoint_gt hα0 hα1 hρ a
    obtain ⟨j, hj_le, hj_step⟩ := hrec k₀ n₀ m
    let n : ℤ := n₀ + (j : ℤ)
    have hshift_eq : ∀ i : ℕ, i ≤ m → q (k₀ + (i : ℤ)) + (q n - q k₀) = q (n + (i : ℤ)) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hst := hj_step (i + 1) (Nat.succ_pos i) hi
        have hg1 := beattyQuasiPoint_sub_pred α ρ (k₀ + ((i + 1 : ℕ) : ℤ))
        have hg2 := beattyQuasiPoint_sub_pred α ρ (n + ((i + 1 : ℕ) : ℤ))
        rw [show k₀ + ((i + 1 : ℕ) : ℤ) - 1 = k₀ + (i : ℤ) by push_cast; ring] at hg1
        rw [show n + ((i + 1 : ℕ) : ℤ) - 1 = n + (i : ℤ) by push_cast; ring] at hg2
        change q (n₀ + (j : ℤ) + ((i + 1 : ℕ) : ℤ)) - q (n + (i : ℤ)) = _ at hg2
        rw [hst] at hg1; linarith [ih (Nat.le_of_succ_le hi)]
    have ha_lt_qn : a < q n := ha_lt_n₀.trans_le (hq.monotone (by dsimp [n]; omega))
    have hqn_lt_b : q (n + (m : ℤ)) < b := by
      have hs := (beattyQuasiPoint_succ_sub_bounds hα0 hα1 (ρ := ρ) (n₀ - 1)).2
      rw [sub_add_cancel] at hs
      have hspan := (beattyQuasiPoint_add_nat_bounds hα0 hα1 (ρ := ρ) n₀ (j + m)).2
      rw [show n₀ + ((j + m : ℕ) : ℤ) = n + (m : ℤ) by dsimp [n]; omega] at hspan
      have hmax_le : ((max m 1 : ℕ) : ℝ) ≤ R / δ + 1 := by
        rcases le_or_gt 1 m with hm1 | hm0
        · rw [max_eq_left hm1]; linarith
        · rw [show m = 0 by omega, max_eq_right zero_le_one, Nat.cast_one]
          linarith [div_pos hR hδ]
      have hjR : (j : ℝ) ≤ (C : ℝ) * (R / δ + 1) :=
        (by exact_mod_cast hj_le : (j : ℝ) ≤ (C : ℝ) * ((max m 1 : ℕ) : ℝ)).trans
          (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      have hsum_jm : ((j + m : ℕ) : ℝ) + 1 < ((C : ℝ) + 1) * (R / δ) + ((C : ℝ) + 3) := by
        push_cast; linarith
      have hmul_Δ := mul_lt_mul_of_pos_right hsum_jm hΔ
      rw [show (((C : ℝ) + 1) * (R / δ) + ((C : ℝ) + 3)) * Δ = A * R + B by dsimp [A, B]; ring]
        at hmul_Δ
      linarith
    let a' : ℝ := max a (q n - δ / 2); let b' : ℝ := min b (q (n + (m : ℤ)) + δ / 2)
    refine ⟨q n - q k₀, a', b', le_max_left _ _, min_le_left _ _, ?_⟩
    ext x; simp only [mem_image, omegaAlphaRho_def, mem_inter_iff, mem_range, mem_Ioo]
    constructor
    · rintro ⟨_, ⟨⟨k, rfl⟩, hk_cd⟩, rfl⟩
      obtain ⟨hk_lo, hk_hi⟩ := (hpat_iff k).mp hk_cd
      let i : ℕ := (k - k₀).toNat
      change (∃ r : ℤ, q r = q k + (q n - q k₀)) ∧
        a' < q k + (q n - q k₀) ∧ q k + (q n - q k₀) < b'
      rw [show k = k₀ + (i : ℤ) by dsimp [i]; omega, hshift_eq i (by dsimp [i]; omega)]
      exact ⟨⟨n + (i : ℤ), rfl⟩,
        max_lt (ha_lt_qn.trans_le (hq.monotone (by omega)))
          (by linarith [hq.monotone (show n ≤ n + (i : ℤ) by omega)]),
        lt_min ((hq.monotone (by dsimp [i]; omega)).trans_lt hqn_lt_b)
          (by linarith [hq.monotone (show n + (i : ℤ) ≤ n + (m : ℤ) by dsimp [i]; omega)])⟩
    · rintro ⟨⟨r, rfl⟩, hr_lo, hr_hi⟩
      change ∃ y, ((∃ k : ℤ, q k = y) ∧ c < y ∧ y < d) ∧ y + (q n - q k₀) = q r
      have hr_gt : q n - δ / 2 < q r := (le_max_right a _).trans_lt hr_lo
      have hr_lt : q r < q (n + (m : ℤ)) + δ / 2 := hr_hi.trans_le (min_le_right b _)
      have hnr : n ≤ r := by
        by_contra hlt; have h2 := (beattyQuasiPoint_succ_sub_bounds hα0 hα1 (ρ := ρ) (n - 1)).1
        rw [sub_add_cancel] at h2; linarith [hq.monotone (show r ≤ n - 1 by omega)]
      have hrm : r ≤ n + (m : ℤ) := by
        by_contra hgt
        have h2 := (beattyQuasiPoint_succ_sub_bounds hα0 hα1 (ρ := ρ) (n + (m : ℤ))).1
        linarith [hq.monotone (show n + (m : ℤ) + 1 ≤ r by omega)]
      let i : ℕ := (r - n).toNat
      have hk_cd := (hpat_iff (k₀ + (i : ℤ))).mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
      exact ⟨q (k₀ + (i : ℤ)), ⟨⟨k₀ + (i : ℤ), rfl⟩, hk_cd.1, hk_cd.2⟩,
        (show r = n + (i : ℤ) by dsimp [i]; omega) ▸ hshift_eq i (by dsimp [i]; omega)⟩

/-- For slope `√2 - 1` and every `ρ > 0`, `omegaAlphaRho (√2 - 1) ρ` is linearly repetitive. -/
theorem isLinearlyRepetitive1D_omegaAlphaRho_sqrt_two_sub_one {ρ : ℝ} (hρ : 0 < ρ) :
    IsLinearlyRepetitive1D (omegaAlphaRho (Real.sqrt 2 - 1) ρ) :=
  isLinearlyRepetitive1D_omegaAlphaRho_of_step_match
    silverSlope_bounds.1.le (by linarith [silverSlope_bounds.2]) hρ (by norm_num)
    exists_beattyStep_block_match_sqrt_two_sub_one

/- `omegaAlphaRho (√2 - 1) 2` is linearly repetitive, a quasicrystal, and aperiodic. -/
example :
    IsLinearlyRepetitive1D (omegaAlphaRho (Real.sqrt 2 - 1) 2) ∧
      IsQuasicrystal1D (omegaAlphaRho (Real.sqrt 2 - 1) 2) ∧
      ∀ t : ℝ, t ≠ 0 →
        (· + t) '' omegaAlphaRho (Real.sqrt 2 - 1) 2 ≠
          omegaAlphaRho (Real.sqrt 2 - 1) 2 := by
  have hα : Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨silverSlope_bounds.1, by linarith [silverSlope_bounds.2]⟩
  have hα_irr : Irrational (Real.sqrt 2 - 1) := by
    simpa using irrational_sqrt_two.sub_intCast 1
  exact ⟨isLinearlyRepetitive1D_omegaAlphaRho_sqrt_two_sub_one zero_lt_two,
    isQuasicrystal1D_omegaAlphaRho hα hα_irr zero_lt_two,
    fun t ht ↦ aperiodic_omegaAlphaRho hα hα_irr zero_lt_two (by norm_num) ht⟩

/-- For rational slopes `p / q` (`p < q`) and `ρ > 0`, `omegaAlphaRho (p / q) ρ` is linearly
repetitive and periodic with strictly positive period `q + (ρ - 1) * p`. -/
theorem isLinearlyRepetitive1D_and_periodic_omegaAlphaRho_div {p q : ℕ} (hpq : p < q)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsLinearlyRepetitive1D (omegaAlphaRho ((p : ℝ) / (q : ℝ)) ρ) ∧
      0 < (q : ℝ) + (ρ - 1) * (p : ℝ) ∧
      (· + ((q : ℝ) + (ρ - 1) * (p : ℝ))) '' omegaAlphaRho ((p : ℝ) / (q : ℝ)) ρ =
        omegaAlphaRho ((p : ℝ) / (q : ℝ)) ρ := by
  have hq1 : 1 ≤ q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let α : ℝ := (p : ℝ) / (q : ℝ)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α < 1 := (div_lt_one hqR_pos).mpr (Nat.cast_lt.mpr hpq)
  have hfl_shift : ∀ (s t : ℤ),
      ⌊((s + t * (q : ℤ) : ℤ) : ℝ) * α⌋ = ⌊(s : ℝ) * α⌋ + t * (p : ℤ) := fun s t ↦ by
    rw [show ((s + t * (q : ℤ) : ℤ) : ℝ) * α = (s : ℝ) * α + ((t * (p : ℤ) : ℤ) : ℝ) by
      dsimp [α]; push_cast; field_simp, Int.floor_add_intCast]
  have hstep_per : ∀ (s t : ℤ), beattyStep α (s + t * (q : ℤ)) = beattyStep α s := fun s t ↦ by
    rw [beattyStep_apply, beattyStep_apply, hfl_shift s t,
      show s + t * (q : ℤ) - 1 = s - 1 + t * (q : ℤ) by ring, hfl_shift (s - 1) t]; ring
  have hlr : IsLinearlyRepetitive1D (omegaAlphaRho α ρ) := by
    refine isLinearlyRepetitive1D_omegaAlphaRho_of_step_match hα0 hα1 hρ hq1 fun k₀ n₀ m ↦ ?_
    let r : ℤ := (k₀ - n₀) % (q : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrq : r < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let j : ℕ := r.toNat
    have hj_eq : (j : ℤ) = r := Int.toNat_of_nonneg hr0
    refine ⟨j, (show j ≤ q * 1 by omega).trans (Nat.mul_le_mul_left q (le_max_right m 1)),
      fun i _ _ ↦ ?_⟩
    let t_int : ℤ := (k₀ - n₀) / (q : ℤ)
    have hdiv := Int.mul_ediv_add_emod (k₀ - n₀) (q : ℤ)
    rw [show k₀ + (i : ℤ) = (n₀ + (j : ℤ) + (i : ℤ)) + t_int * (q : ℤ) by
      dsimp [t_int, r] at hdiv ⊢; linarith, hstep_per]
  have hT_pos : 0 < (q : ℝ) + (ρ - 1) * (p : ℝ) := by
    have hpqR : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hpq
    linarith [show 0 ≤ ρ * (p : ℝ) by positivity]
  refine ⟨hlr, hT_pos, ?_⟩
  ext x; simp only [mem_image, omegaAlphaRho_def, mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    have hf := hfl_shift k 1; rw [one_mul, one_mul] at hf
    refine ⟨k + (q : ℤ), ?_⟩
    rw [beattyQuasiPoint_apply, beattyQuasiPoint_apply, hf]; push_cast; ring
  · rintro ⟨k, rfl⟩
    have hf := hfl_shift k (-1); rw [show k + -1 * (q : ℤ) = k - (q : ℤ) by ring] at hf
    exact ⟨beattyQuasiPoint α ρ (k - (q : ℤ)), ⟨k - (q : ℤ), rfl⟩,
      by rw [beattyQuasiPoint_apply, beattyQuasiPoint_apply, hf]; push_cast; ring⟩

end LinearRepetitivity

end PaperLib.AperiodicOrder
