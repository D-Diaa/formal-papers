module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

/-!
# Gegenbauer Half-Integer Positive Connection Formula

Establishes the explicit positive connection expansion of the classical Gegenbauer polynomial
`gegenbauerPoly ℝ (k + 1) n` in the shifted Gegenbauer basis
`gegenbauerPoly ℝ (k + 1 / 2) (n - 2 * r)` (`0 ≤ r ≤ n / 2`) for integers `1 ≤ k`.

## Main declarations

* `Polynomial.gegenbauerPoly_succ_eq_sum_half_shift`: positive connection expansion of
  `gegenbauerPoly ℝ (k + 1) n` in terms of `gegenbauerPoly ℝ (k + 1 / 2) (n - 2 * r)`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Polynomial

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

section GegenbauerHalfShift

private noncomputable def gegenConnCoeff (k n r : ℕ) : ℝ :=
  if 2 * r ≤ n then
    ((ascPochhammer ℝ r).eval (1 / 2) / (r.factorial : ℝ)) *
      (((n - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
      (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1) /
      (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2)
  else 0

private lemma gegenConnCoeff_nonneg {k : ℕ} (n r : ℕ) :
    0 ≤ gegenConnCoeff k n r := by
  dsimp only [gegenConnCoeff]
  split_ifs with hle
  · have h1 : 0 < (ascPochhammer ℝ r).eval (1 / 2) := ascPochhammer_pos_of_pos (by norm_num) r
    have h2 : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
    have h3 : 0 < ((n - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n - 2 * r), Nat.cast_nonneg (α := ℝ) k]
    have h4 : 0 < (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1) :=
      ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - r)
    have h5 : 0 < (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2) :=
      ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - r + 1)
    positivity
  · exact le_rfl

private lemma mul_X_gegenbauerPoly_eq (lam : ℝ) (d : ℕ) :
    C (2 * ((d : ℝ) + lam)) * X * gegenbauerPoly ℝ lam d =
      C ((d : ℝ) + 1) * gegenbauerPoly ℝ lam (d + 1) +
        if d = 0 then 0 else C ((d : ℝ) + 2 * lam - 1) * gegenbauerPoly ℝ lam (d - 1) := by
  cases d with
  | zero =>
    simp [gegenbauerPoly_zero, gegenbauerPoly_one]
  | succ m =>
    have hrec := gegenbauerPoly_recurrence ℝ lam m
    rw [smul_eq_C_mul] at hrec
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have h1 : C ((m : ℝ) + 1 + 1) * gegenbauerPoly ℝ lam (m + 2) =
        C (2 * ((m : ℝ) + 1 + lam)) * X * gegenbauerPoly ℝ lam (m + 1) -
          C ((m : ℝ) + 2 * lam) * gegenbauerPoly ℝ lam m := by
      simpa [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using hrec
    have h2 : C ((m : ℝ) + 1 + 2 * lam - 1) = C ((m : ℝ) + 2 * lam) := by
      congr 1
      ring
    rw [h2]
    linear_combination -h1

private lemma gegenConnCoeff_step_zero (k n : ℕ) :
    ((n : ℝ) + 2) * gegenConnCoeff k (n + 2) 0 =
      ((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) 0 *
        (((n + 2 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2)) := by
  simp only [gegenConnCoeff, Nat.mul_zero, zero_le, ↓reduceIte, Nat.sub_zero,
    ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  have hp1 : (ascPochhammer ℝ (n + 2)).eval ((k : ℝ) + 1) =
      (ascPochhammer ℝ (n + 1)).eval ((k : ℝ) + 1) * ((k : ℝ) + 1 + (n + 1 : ℕ)) := by
    rw [ascPochhammer_succ_eval]
  have hp2 : (ascPochhammer ℝ (n + 3)).eval ((k : ℝ) + 1 / 2) =
      (ascPochhammer ℝ (n + 2)).eval ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + (n + 2 : ℕ)) := by
    rw [ascPochhammer_succ_eval]
  have hd1 : (ascPochhammer ℝ (n + 2)).eval ((k : ℝ) + 1 / 2) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n + 2)).ne'
  have hd2 : (ascPochhammer ℝ (n + 3)).eval ((k : ℝ) + 1 / 2) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n + 3)).ne'
  have hd3 : ((n + 1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) (n + 1), Nat.cast_nonneg (α := ℝ) k]
  rw [hp1, hp2]
  field_simp [hd1, hd2, hd3]
  push_cast
  ring

private lemma gegenConnCoeff_step_succ (k n r : ℕ) (hr : 2 * (r + 1) ≤ n + 2) :
    ((n : ℝ) + 2) * gegenConnCoeff k (n + 2) (r + 1) +
      ((n : ℝ) + 2 * ((k : ℝ) + 1)) * gegenConnCoeff k n r =
      ((n : ℝ) + (k : ℝ) + 2) *
        ((if 2 * (r + 1) ≤ n + 1 then
            gegenConnCoeff k (n + 1) (r + 1) *
              (((n + 1 - 2 * (r + 1) : ℕ) : ℝ) + 1) /
              (((n + 1 - 2 * (r + 1) : ℕ) : ℝ) + (k : ℝ) + 1 / 2)
          else 0) +
          gegenConnCoeff k (n + 1) r *
            (((n + 1 - 2 * r : ℕ) : ℝ) + 2 * (k : ℝ)) /
            (((n + 1 - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2)) := by
  have hr0 : 2 * r ≤ n := by omega
  have hr1 : 2 * r ≤ n + 1 := by omega
  have hp_half : (ascPochhammer ℝ (r + 1)).eval (1 / 2) =
      (ascPochhammer ℝ r).eval (1 / 2) * (1 / 2 + (r : ℝ)) := by
    rw [ascPochhammer_succ_eval]
  have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hsub_nr : n + 2 - (r + 1) = n - r + 1 := by omega
  have hsub_n1r : n + 1 - r = n - r + 1 := by omega
  have hp_k1 : (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1) =
      (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1) * ((k : ℝ) + 1 + ((n - r : ℕ) : ℝ)) := by
    rw [ascPochhammer_succ_eval]
  have hp_kh : (ascPochhammer ℝ (n - r + 2)).eval ((k : ℝ) + 1 / 2) =
      (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2) *
        ((k : ℝ) + 1 / 2 + ((n - r + 1 : ℕ) : ℝ)) := by
    rw [ascPochhammer_succ_eval]
  have hden_kh1 : (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - r + 1)).ne'
  have hcast_nr : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hcast_n2r : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * (r : ℝ) := by
    rw [Nat.cast_sub hr0]
    push_cast
    ring
  have hcast_n1_2r : ((n + 1 - 2 * r : ℕ) : ℝ) = (n : ℝ) + 1 - 2 * (r : ℝ) := by
    rw [Nat.cast_sub hr1]
    push_cast
    ring
  have hcast_n2_2r2 : ((n + 2 - 2 * (r + 1) : ℕ) : ℝ) = (n : ℝ) - 2 * (r : ℝ) := by
    rw [show n + 2 - 2 * (r + 1) = n - 2 * r by omega, hcast_n2r]
  split_ifs with hlt
  · have hsub_n1r1 : n + 1 - (r + 1) = n - r := by omega
    have hcast_n1_2r2 : ((n + 1 - 2 * (r + 1) : ℕ) : ℝ) = (n : ℝ) - 1 - 2 * (r : ℝ) := by
      rw [Nat.cast_sub hlt]
      push_cast
      ring
    have hd_pos1 : (n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2 ≠ 0 := by
      have h : 0 < ((n + 1 - 2 * (r + 1) : ℕ) : ℝ) + (k : ℝ) + 1 / 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) (n + 1 - 2 * (r + 1)), Nat.cast_nonneg (α := ℝ) k]
      rw [hcast_n1_2r2] at h
      exact h.ne'
    have hd_pos2 : (n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2 ≠ 0 := by
      have h : 0 < ((n + 1 - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) (n + 1 - 2 * r), Nat.cast_nonneg (α := ℝ) k]
      rw [hcast_n1_2r] at h
      exact h.ne'
    have hcast_nr1 : ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
      rw [Nat.cast_add, hcast_nr, Nat.cast_one]
    have hden_step : (k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1) ≠ 0 := by
      have h : 0 < (k : ℝ) + 1 / 2 + ((n - r + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (n - r + 1), Nat.cast_nonneg (α := ℝ) k]
      rw [hcast_nr1] at h
      exact h.ne'
    simp only [gegenConnCoeff, hr, hr0, hr1, hlt, ↓reduceIte, hsub_nr, hsub_n1r, hsub_n1r1]
    rw [hp_half, hfac, hp_k1, hp_kh, hcast_n2_2r2, hcast_n2r, hcast_n1_2r2, hcast_n1_2r,
      hcast_nr1, hcast_nr]
    set P_half := (ascPochhammer ℝ r).eval (1 / 2)
    set P_k1 := (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1)
    set P_kh := (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2)
    have hclear_lhs1 :
        (r.factorial : ℝ) * ((r : ℝ) + 1) * P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) *
          (P_half * (1 / 2 + (r : ℝ)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) *
            ((n : ℝ) - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
            (P_k1 * ((k : ℝ) + 1 + ((n : ℝ) - (r : ℝ)))) /
            (P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)))) =
        P_half * (1 / 2 + (r : ℝ)) * ((n : ℝ) - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
          P_k1 * ((k : ℝ) + 1 + ((n : ℝ) - (r : ℝ))) := by
      have hd_a : ((r : ℝ) + 1) * (r.factorial : ℝ) ≠ 0 := mul_ne_zero hr1_ne hrf_ne
      have hd_b : P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) ≠ 0 :=
        mul_ne_zero hden_kh1 hden_step
      calc
        _ = (((r : ℝ) + 1) * (r.factorial : ℝ)) *
              (P_half * (1 / 2 + (r : ℝ)) / (((r : ℝ) + 1) * (r.factorial : ℝ))) *
              ((n : ℝ) - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
              (P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) *
                (P_k1 * ((k : ℝ) + 1 + ((n : ℝ) - (r : ℝ))) /
                  (P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1))))) := by ring
        _ = _ := by
              rw [mul_div_cancel₀ _ hd_a, mul_div_cancel₀ _ hd_b]
              ring
    have hclear_lhs2 :
        (r.factorial : ℝ) * P_kh *
          (P_half / (r.factorial : ℝ) * ((n : ℝ) - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * P_k1 / P_kh) =
        P_half * ((n : ℝ) - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * P_k1 := by
      calc
        _ = ((r.factorial : ℝ) * (P_half / (r.factorial : ℝ))) *
              ((n : ℝ) - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * (P_kh * (P_k1 / P_kh)) := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hrf_ne, mul_div_cancel₀ _ hden_kh1]
    have hclear_rhs1 :
        (r.factorial : ℝ) * ((r : ℝ) + 1) * P_kh * ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
          (P_half * (1 / 2 + (r : ℝ)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) *
            ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * P_k1 / P_kh *
            ((n : ℝ) - 1 - 2 * (r : ℝ) + 1) /
            ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2)) =
        P_half * (1 / 2 + (r : ℝ)) * ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
          P_k1 * ((n : ℝ) - 1 - 2 * (r : ℝ) + 1) := by
      have hd_a : ((r : ℝ) + 1) * (r.factorial : ℝ) ≠ 0 := mul_ne_zero hr1_ne hrf_ne
      calc
        _ = (((r : ℝ) + 1) * (r.factorial : ℝ) *
              (P_half * (1 / 2 + (r : ℝ)) / (((r : ℝ) + 1) * (r.factorial : ℝ)))) *
              ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * (P_kh * (P_k1 / P_kh)) *
              (((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
                (((n : ℝ) - 1 - 2 * (r : ℝ) + 1) /
                  ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2))) := by ring
        _ = _ := by
              rw [mul_div_cancel₀ _ hd_a, mul_div_cancel₀ _ hden_kh1, mul_div_cancel₀ _ hd_pos1]
    have hclear_rhs2 :
        (r.factorial : ℝ) * P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) *
          ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
          (P_half / (r.factorial : ℝ) * ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
            (P_k1 * ((k : ℝ) + 1 + ((n : ℝ) - (r : ℝ)))) /
            (P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1))) *
            ((n : ℝ) + 1 - 2 * (r : ℝ) + 2 * (k : ℝ)) /
            ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2)) =
        P_half * ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
          P_k1 * ((k : ℝ) + 1 + ((n : ℝ) - (r : ℝ))) *
          ((n : ℝ) + 1 - 2 * (r : ℝ) + 2 * (k : ℝ)) := by
      have hd_b : P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) ≠ 0 :=
        mul_ne_zero hden_kh1 hden_step
      calc
        _ = ((r.factorial : ℝ) * (P_half / (r.factorial : ℝ))) *
              ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
              (P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) *
                (P_k1 * ((k : ℝ) + 1 + ((n : ℝ) - (r : ℝ))) /
                  (P_kh * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1))))) *
              (((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
                (((n : ℝ) + 1 - 2 * (r : ℝ) + 2 * (k : ℝ)) /
                  ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2))) := by ring
        _ = _ := by
              rw [mul_div_cancel₀ _ hrf_ne, mul_div_cancel₀ _ hd_b, mul_div_cancel₀ _ hd_pos2]
              ring
    apply mul_left_cancel₀ hrf_ne
    apply mul_left_cancel₀ hr1_ne
    apply mul_left_cancel₀ hden_kh1
    apply mul_left_cancel₀ hden_step
    apply mul_left_cancel₀ hd_pos1
    apply mul_left_cancel₀ hd_pos2
    linear_combination
      ((n : ℝ) + 2) * ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
        ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * hclear_lhs1 +
      ((n : ℝ) + 2 * ((k : ℝ) + 1)) * ((r : ℝ) + 1) *
        ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) *
        ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) *
        ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * hclear_lhs2 -
      ((n : ℝ) + (k : ℝ) + 2) * ((k : ℝ) + 1 / 2 + ((n : ℝ) - (r : ℝ) + 1)) *
        ((n : ℝ) + 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * hclear_rhs1 -
      ((n : ℝ) + (k : ℝ) + 2) * ((r : ℝ) + 1) *
        ((n : ℝ) - 1 - 2 * (r : ℝ) + (k : ℝ) + 1 / 2) * hclear_rhs2
  · have heq2r : n = 2 * r := by omega
    subst heq2r
    simp only [gegenConnCoeff, hr, hr0, hr1, ↓reduceIte, hsub_nr, hsub_n1r]
    rw [hp_half, hfac, hp_k1, hp_kh]
    have h1 : 2 * r + 2 - 2 * (r + 1) = 0 := by omega
    have h2 : 2 * r - 2 * r = 0 := by omega
    have h3 : 2 * r + 1 - 2 * r = 1 := by omega
    have h4 : 2 * r - r = r := by omega
    rw [h4] at hden_kh1
    rw [h1, h2, h3, h4]
    have hd_pos2 : ((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_step : (k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (r + 1), Nat.cast_nonneg (α := ℝ) k]
    set P_half := (ascPochhammer ℝ r).eval (1 / 2)
    set P_k1 := (ascPochhammer ℝ r).eval ((k : ℝ) + 1)
    set P_kh := (ascPochhammer ℝ (r + 1)).eval ((k : ℝ) + 1 / 2)
    have hclear1 :
        (r.factorial : ℝ) * ((r : ℝ) + 1) * P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) *
          (P_half * (1 / 2 + (r : ℝ)) / (((r : ℝ) + 1) * (r.factorial : ℝ)) *
            (((0 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) * (P_k1 * ((k : ℝ) + 1 + (r : ℝ))) /
            (P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)))) =
        P_half * (1 / 2 + (r : ℝ)) * (((0 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
          P_k1 * ((k : ℝ) + 1 + (r : ℝ)) := by
      have hd_a : ((r : ℝ) + 1) * (r.factorial : ℝ) ≠ 0 := mul_ne_zero hr1_ne hrf_ne
      have hd_b : P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) ≠ 0 :=
        mul_ne_zero hden_kh1 hden_step
      calc
        _ = (((r : ℝ) + 1) * (r.factorial : ℝ) *
              (P_half * (1 / 2 + (r : ℝ)) / (((r : ℝ) + 1) * (r.factorial : ℝ)))) *
              (((0 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
              (P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) *
                (P_k1 * ((k : ℝ) + 1 + (r : ℝ)) /
                  (P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ))))) := by ring
        _ = _ := by
              rw [mul_div_cancel₀ _ hd_a, mul_div_cancel₀ _ hd_b]
              ring
    have hclear2 :
        (r.factorial : ℝ) * P_kh *
          (P_half / (r.factorial : ℝ) * (((0 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) * P_k1 / P_kh) =
        P_half * (((0 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) * P_k1 := by
      calc
        _ = ((r.factorial : ℝ) * (P_half / (r.factorial : ℝ))) *
              (((0 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) * (P_kh * (P_k1 / P_kh)) := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hrf_ne, mul_div_cancel₀ _ hden_kh1]
    have hclear3 :
        (r.factorial : ℝ) * P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) *
          (((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
          (P_half / (r.factorial : ℝ) * (((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
            (P_k1 * ((k : ℝ) + 1 + (r : ℝ))) /
            (P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ))) *
            (((1 : ℕ) : ℝ) + 2 * (k : ℝ)) / (((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2)) =
        P_half * (((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) * P_k1 * ((k : ℝ) + 1 + (r : ℝ)) *
          (((1 : ℕ) : ℝ) + 2 * (k : ℝ)) := by
      have hd_b : P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) ≠ 0 :=
        mul_ne_zero hden_kh1 hden_step
      calc
        _ = ((r.factorial : ℝ) * (P_half / (r.factorial : ℝ))) *
              (((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
              (P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ)) *
                (P_k1 * ((k : ℝ) + 1 + (r : ℝ)) /
                  (P_kh * ((k : ℝ) + 1 / 2 + ((r + 1 : ℕ) : ℝ))))) *
              ((((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
                ((((1 : ℕ) : ℝ) + 2 * (k : ℝ)) / (((1 : ℕ) : ℝ) + (k : ℝ) + 1 / 2))) := by ring
        _ = _ := by
              rw [mul_div_cancel₀ _ hrf_ne, mul_div_cancel₀ _ hd_b, mul_div_cancel₀ _ hd_pos2]
              ring
    apply mul_left_cancel₀ hrf_ne
    apply mul_left_cancel₀ hr1_ne
    apply mul_left_cancel₀ hden_kh1
    apply mul_left_cancel₀ hden_step
    apply mul_left_cancel₀ hd_pos2
    push_cast at hclear1 hclear2 hclear3 ⊢
    linear_combination
      (2 * (r : ℝ) + 2) * (1 + (k : ℝ) + 1 / 2) * hclear1 +
      (2 * (r : ℝ) + 2 * ((k : ℝ) + 1)) * ((r : ℝ) + 1) *
        ((k : ℝ) + 1 / 2 + ((r : ℝ) + 1)) * (1 + (k : ℝ) + 1 / 2) * hclear2 -
      (2 * (r : ℝ) + (k : ℝ) + 2) * ((r : ℝ) + 1) * hclear3

/-- **Gegenbauer half-integer positive connection identity:** for every integer `k` with `1 ≤ k`
and every degree `n : ℕ`, `gegenbauerPoly ℝ (k + 1) n` expands as an explicit positive linear
combination of `gegenbauerPoly ℝ (k + 1 / 2) (n - 2 * r)` over `0 ≤ r ≤ n / 2`. -/
theorem gegenbauerPoly_succ_eq_sum_half_shift {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gegenbauerPoly ℝ ((k : ℝ) + 1) n =
      ∑ r ∈ Finset.range (n / 2 + 1),
        C (((ascPochhammer ℝ r).eval (1 / 2) / (r.factorial : ℝ)) *
          (((n - 2 * r : ℕ) : ℝ) + (k : ℝ) + 1 / 2) *
          (ascPochhammer ℝ (n - r)).eval ((k : ℝ) + 1) /
          (ascPochhammer ℝ (n - r + 1)).eval ((k : ℝ) + 1 / 2)) *
        gegenbauerPoly ℝ ((k : ℝ) + 1 / 2) (n - 2 * r) := by
  let _ := hk
  suffices h : ∀ m : ℕ, gegenbauerPoly ℝ ((k : ℝ) + 1) m =
      ∑ r ∈ Finset.range (m / 2 + 1),
        C (gegenConnCoeff k m r) * gegenbauerPoly ℝ ((k : ℝ) + 1 / 2) (m - 2 * r) by
    rw [h n]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : 2 * r ≤ n := by
      have hr' : r ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    simp only [gegenConnCoeff, hrle, ↓reduceIte]
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
        gegenbauerPoly_zero, mul_one, gegenConnCoeff, Nat.mul_zero, le_refl, ↓reduceIte,
        Nat.sub_zero, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul, ascPochhammer_one, eval_X, Nat.cast_zero]
      have hk_pos : (k : ℝ) + 1 / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [div_self hk_pos, map_one]
    | 1 =>
      have h12 : (1 : ℕ) / 2 = 0 := by norm_num
      rw [h12, zero_add, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.mul_zero, Nat.sub_zero, gegenbauerPoly_one, gegenConnCoeff, zero_le,
        ↓reduceIte, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul, ascPochhammer_one, eval_X]
      have hp2 : (ascPochhammer ℝ 2).eval ((k : ℝ) + 1 / 2) =
          ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 2 + 1) := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_one, eval_X,
          Nat.cast_one]
      rw [hp2, ← mul_assoc, ← map_mul]
      congr 2
      have h1 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (k : ℝ) + 1 / 2 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp [h1, h2]
      ring
    | n + 2 =>
      set lam : ℝ := (k : ℝ) + 1 / 2
      have hn2_ne : (C ((n : ℝ) + 2) : ℝ[X]) ≠ 0 := C_ne_zero.mpr (by positivity)
      apply mul_left_cancel₀ hn2_ne
      have hrec := gegenbauerPoly_recurrence ℝ ((k : ℝ) + 1) n
      rw [smul_eq_C_mul] at hrec
      rw [hrec, ih (n + 1) (by omega), ih n (by omega)]
      set M := (n + 1) / 2
      have hmul_sum :
          C (2 * ((n : ℝ) + 1 + ((k : ℝ) + 1))) * X *
            (∑ r ∈ Finset.range (M + 1),
              C (gegenConnCoeff k (n + 1) r) * gegenbauerPoly ℝ lam (n + 1 - 2 * r)) =
          (∑ r ∈ Finset.range (M + 1),
            C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) r *
              (((n + 1 - 2 * r : ℕ) : ℝ) + 1) /
              (((n + 1 - 2 * r : ℕ) : ℝ) + lam)) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * r)) +
          (∑ r ∈ Finset.range (M + 1),
            if n + 1 - 2 * r = 0 then 0
            else C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) r *
              (((n + 1 - 2 * r : ℕ) : ℝ) + 2 * lam - 1) /
              (((n + 1 - 2 * r : ℕ) : ℝ) + lam)) *
              gegenbauerPoly ℝ lam (n - 2 * r)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrle : 2 * r ≤ n + 1 := by
          have hr' : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          dsimp only [M] at hr'
          omega
        set d := n + 1 - 2 * r
        have hd_pos : (d : ℝ) + lam ≠ 0 := by
          dsimp only [lam]
          linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]
        have hstep := mul_X_gegenbauerPoly_eq lam d
        have hd1 : d + 1 = n + 2 - 2 * r := by omega
        have hcoeff_split :
            C (2 * ((n : ℝ) + 1 + ((k : ℝ) + 1))) * X *
              (C (gegenConnCoeff k (n + 1) r) * gegenbauerPoly ℝ lam d) =
            C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) r / ((d : ℝ) + lam)) *
              (C (2 * ((d : ℝ) + lam)) * X * gegenbauerPoly ℝ lam d) := by
          have hsc : 2 * ((n : ℝ) + 1 + ((k : ℝ) + 1)) * gegenConnCoeff k (n + 1) r =
              (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) r / ((d : ℝ) + lam)) *
                (2 * ((d : ℝ) + lam)) := by
            field_simp [hd_pos]
            ring
          have h1 :
              C (2 * ((n : ℝ) + 1 + ((k : ℝ) + 1))) * X *
                (C (gegenConnCoeff k (n + 1) r) * gegenbauerPoly ℝ lam d) =
              C (2 * ((n : ℝ) + 1 + ((k : ℝ) + 1)) * gegenConnCoeff k (n + 1) r) *
                (X * gegenbauerPoly ℝ lam d) := by
            rw [← mul_assoc, mul_right_comm _ X, ← C_mul, mul_assoc]
          have h2 :
              C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) r / ((d : ℝ) + lam)) *
                (C (2 * ((d : ℝ) + lam)) * X * gegenbauerPoly ℝ lam d) =
              C ((((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) r / ((d : ℝ) + lam)) *
                (2 * ((d : ℝ) + lam))) * (X * gegenbauerPoly ℝ lam d) := by
            rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_assoc]
          rw [h1, h2, hsc]
        rw [hcoeff_split, hstep, mul_add, ← mul_assoc, ← map_mul, hd1]
        congr 1
        · congr 2
          ring
        · split_ifs with hd0
          · simp
          · have hd_sub : d - 1 = n - 2 * r := by omega
            rw [← mul_assoc, ← map_mul, hd_sub]
            congr 2
            ring
      rw [hmul_sum]
      have hdiv_eq : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [hdiv_eq, Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_range_succ' _ (n / 2 + 1)]
      rw [Finset.sum_range_succ' _ M]
      have hr0_match :
          C ((n : ℝ) + 2) *
            (C (gegenConnCoeff k (n + 2) 0) * gegenbauerPoly ℝ lam (n + 2 - 2 * 0)) =
          C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) 0 *
            (((n + 1 - 2 * 0 : ℕ) : ℝ) + 1) / (((n + 1 - 2 * 0 : ℕ) : ℝ) + lam)) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * 0) := by
        rw [← mul_assoc, ← map_mul]
        congr 1
        congr 1
        have hs0 := gegenConnCoeff_step_zero k n
        simp only [Nat.mul_zero, Nat.sub_zero] at hs0 ⊢
        dsimp only [lam]
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hcast]
        linear_combination hs0
      have hsum1_trim :
          ∑ s ∈ Finset.range M,
            C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) (s + 1) *
              (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + 1) /
              (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + lam)) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * (s + 1)) =
          ∑ s ∈ Finset.range (n / 2 + 1),
            C (if 2 * (s + 1) ≤ n + 1 then
                ((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) (s + 1) *
                  (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + 1) /
                  (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + lam)
              else 0) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * (s + 1)) := by
        have hM_le : M ≤ n / 2 + 1 := by
          dsimp only [M]
          omega
        rw [← Finset.sum_subset (Finset.range_mono hM_le)]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_lt : s < M := Finset.mem_range.mp hs
          have hle : 2 * (s + 1) ≤ n + 1 := by
            dsimp only [M] at hs_lt
            omega
          simp [hle]
        · intro s _ hnot
          have hs_ge : M ≤ s := by
            rw [Finset.mem_range, not_lt] at hnot
            exact hnot
          have hgt : ¬ (2 * (s + 1) ≤ n + 1) := by
            dsimp only [M] at hs_ge
            omega
          simp [hgt]
      have hsum2_trim :
          ∑ s ∈ Finset.range (M + 1),
            (if n + 1 - 2 * s = 0 then (0 : ℝ[X])
            else C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) s *
              (((n + 1 - 2 * s : ℕ) : ℝ) + 2 * lam - 1) /
              (((n + 1 - 2 * s : ℕ) : ℝ) + lam)) *
              gegenbauerPoly ℝ lam (n - 2 * s)) =
          ∑ s ∈ Finset.range (n / 2 + 1),
            C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) s *
              (((n + 1 - 2 * s : ℕ) : ℝ) + 2 * lam - 1) /
              (((n + 1 - 2 * s : ℕ) : ℝ) + lam)) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * (s + 1)) := by
        have hle_M : n / 2 + 1 ≤ M + 1 := by
          dsimp only [M]
          omega
        rw [← Finset.sum_subset (Finset.range_mono hle_M)]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_le : s ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hnz : n + 1 - 2 * s ≠ 0 := by omega
          have hsub : n - 2 * s = n + 2 - 2 * (s + 1) := by omega
          simp [hnz, hsub]
        · intro s hs hnot
          have hs_lt : s < M + 1 := Finset.mem_range.mp hs
          have hs_gt : n / 2 + 1 ≤ s := by
            rw [Finset.mem_range, not_lt] at hnot
            exact hnot
          have hz : n + 1 - 2 * s = 0 := by
            dsimp only [M] at hs_lt
            omega
          simp [hz]
      rw [hsum1_trim, hsum2_trim, ← hr0_match]
      have hcomb :
          (∑ s ∈ Finset.range (n / 2 + 1),
            C ((n : ℝ) + 2) * (C (gegenConnCoeff k (n + 2) (s + 1)) *
              gegenbauerPoly ℝ lam (n + 2 - 2 * (s + 1)))) +
          (∑ s ∈ Finset.range (n / 2 + 1),
            C ((n : ℝ) + 2 * ((k : ℝ) + 1)) * (C (gegenConnCoeff k n s) *
              gegenbauerPoly ℝ lam (n - 2 * s))) =
          (∑ s ∈ Finset.range (n / 2 + 1),
            C (if 2 * (s + 1) ≤ n + 1 then
                ((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) (s + 1) *
                  (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + 1) /
                  (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + lam)
              else 0) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * (s + 1))) +
          (∑ s ∈ Finset.range (n / 2 + 1),
            C (((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) s *
              (((n + 1 - 2 * s : ℕ) : ℝ) + 2 * lam - 1) /
              (((n + 1 - 2 * s : ℕ) : ℝ) + lam)) *
            gegenbauerPoly ℝ lam (n + 2 - 2 * (s + 1))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hr_le : 2 * (s + 1) ≤ n + 2 := by omega
        have hsub : n - 2 * s = n + 2 - 2 * (s + 1) := by omega
        rw [hsub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← add_mul,
          ← map_add, ← map_add]
        congr 2
        have hstep_s := gegenConnCoeff_step_succ k n s hr_le
        dsimp only [lam]
        have h2lam :
            ((n + 1 - 2 * s : ℕ) : ℝ) + 2 * ((k : ℝ) + 1 / 2) - 1 =
              ((n + 1 - 2 * s : ℕ) : ℝ) + 2 * (k : ℝ) := by
          ring
        rw [h2lam]
        have hite :
            (if 2 * (s + 1) ≤ n + 1 then
              ((n : ℝ) + (k : ℝ) + 2) * gegenConnCoeff k (n + 1) (s + 1) *
                (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + 1) /
                (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + ((k : ℝ) + 1 / 2))
            else 0) =
            ((n : ℝ) + (k : ℝ) + 2) *
              (if 2 * (s + 1) ≤ n + 1 then
                gegenConnCoeff k (n + 1) (s + 1) *
                  (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + 1) /
                  (((n + 1 - 2 * (s + 1) : ℕ) : ℝ) + (k : ℝ) + 1 / 2)
              else 0) := by
          split_ifs
          · ring
          · ring
        rw [hite]
        linear_combination hstep_s
      linear_combination -hcomb

end GegenbauerHalfShift

end Polynomial
