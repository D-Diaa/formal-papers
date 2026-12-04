module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.SymmetricOrthogonal

import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ContinuousRoots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wall--Wetzel Extreme-Root Bounds for Symmetric Orthogonal Polynomials

This module proves the Wall--Wetzel extreme-root upper bound for monic orthogonal polynomial
systems with symmetric three-term recurrences under standard Lean axioms:

1. **Wall--Wetzel bound (`Polynomial.wall_wetzel_poly_pos_of_three_term_recurrence`,
   `Polynomial.IsMonicOrthogonalOn.max_root_le_wall_wetzel_bound_of_even`,
   `Polynomial.IsMonicOrthogonalOn.wall_wetzel_max_root_bound_of_even`)**: direct trigonometric
   recurrence proof that every root of $S_n$ ($n \ge 2$) is bounded by
   $2 \cos(\pi / (n + 1)) \sqrt{\max_{1 \le k \le n - 1} \beta_k}$ and strictly bounded by
   $\max_{1 \le k \le n - 1} \sqrt{c_n \beta_k}$ for $c_n = 4\cos^2(\pi / (n + 1)) + \varepsilon$
   ($\varepsilon > 0$).
2. **Non-vacuity and sharpness witnesses**: concrete symmetric weight $w(x) = 1$ on $(-1, 1)$,
   verifying the strict Wall--Wetzel bound for all $n \ge 2$, $\varepsilon > 0$ and equality
   sharpness at $n = 2$ when $\varepsilon = 0$.

## Main declarations

* `Polynomial.wall_wetzel_poly_pos_of_three_term_recurrence`,
  `Polynomial.IsMonicOrthogonalOn.max_root_le_wall_wetzel_bound_of_even`,
  `Polynomial.IsMonicOrthogonalOn.wall_wetzel_max_root_bound_of_even`,
  `Polynomial.wall_wetzel_witness_Ioo_neg_one_one`,
  `Polynomial.not_wall_wetzel_max_root_strict_of_eps_zero`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### 1. Wall--Wetzel Extreme-Root Bound -/

section WallWetzel

private lemma sin_succ_two_add_sin (k : ℕ) (θ : ℝ) :
    Real.sin (((k + 2 : ℕ) : ℝ) * θ) + Real.sin ((k : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
  have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma wall_wetzel_induction {P : ℕ → ℝ[X]} {β : ℕ → ℝ} {n : ℕ} {B x : ℝ}
    (hn : 2 ≤ n) (hP0 : P 0 = 1) (hP1 : P 1 = X)
    (hrec : ∀ k, P (k + 2) = X * P (k + 1) - C (β (k + 1)) * P k)
    (hB_pos : 0 < B) (hβ_le : ∀ k ∈ Finset.Icc 1 (n - 1), β k ≤ B)
    (hx : 2 * Real.sqrt B * Real.cos (Real.pi / (n + 1)) < x) :
    ∀ k ≤ n - 1,
      0 < (P k).eval x ∧
        Real.sqrt B * Real.sin (((k + 2 : ℕ) : ℝ) * (Real.pi / (n + 1))) * (P k).eval x <
          Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / (n + 1))) * (P (k + 1)).eval x := by
  let θ : ℝ := Real.pi / (n + 1)
  let s : ℕ → ℝ := fun m ↦ Real.sin (((m + 1 : ℕ) : ℝ) * θ)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt_pi2 : θ < Real.pi / 2 := by
    dsimp only [θ]
    refine div_lt_div_of_pos_left Real.pi_pos zero_lt_two ?_
    exact_mod_cast (by omega : 2 < n + 1)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
  have hs_pos : ∀ m ≤ n - 1, 0 < s m := fun m hm ↦ by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hθ_pos
    · have hmul : ((m + 1 : ℕ) : ℝ) * θ = (((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) * Real.pi := by
        dsimp only [θ]; ring
      have hlt : (((m + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : m + 1 < n + 1)
      rw [hmul]
      nlinarith [Real.pi_pos]
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp [hP0], ?_⟩
    have hP0x : (P 0).eval x = 1 := by simp [hP0]
    have hP1x : (P 1).eval x = x := by simp [hP1]
    have hs1 : Real.sin (((0 + 2 : ℕ) : ℝ) * θ) = 2 * Real.sin θ * Real.cos θ := by
      have : ((0 + 2 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [this, Real.sin_two_mul]
    have hs0 : Real.sin (((0 + 1 : ℕ) : ℝ) * θ) = Real.sin θ := by simp
    rw [hP0x, hP1x, hs1, hs0]
    have hs0_pos : 0 < Real.sin θ := by simpa [s] using hs_pos 0 (Nat.zero_le _)
    nlinarith
  | succ m ih =>
    obtain ⟨hPm_pos, ihm⟩ := ih (by omega)
    have hsm_pos : 0 < s m := hs_pos m (by omega)
    have hsm1_pos : 0 < s (m + 1) := hs_pos (m + 1) hk
    have hPm1_pos : 0 < (P (m + 1)).eval x := by
      have hpos : 0 < s m * (P (m + 1)).eval x := by
        have hmul : 0 ≤ Real.sqrt B * s (m + 1) * (P m).eval x :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg B) hsm1_pos.le) hPm_pos.le
        exact lt_of_le_of_lt hmul ihm
      exact (mul_pos_iff_of_pos_left hsm_pos).mp hpos
    refine ⟨hPm1_pos, ?_⟩
    have hrec_ev : (P (m + 2)).eval x = x * (P (m + 1)).eval x - β (m + 1) * (P m).eval x := by
      have := congrArg (eval x) (hrec m)
      simpa only [eval_sub, eval_mul, eval_X, eval_C] using this
    have htrig : Real.sin (((m + 1 + 2 : ℕ) : ℝ) * θ) =
        2 * Real.cos θ * s (m + 1) - s m := by
      have heq := sin_succ_two_add_sin (m + 1) θ
      have hs_m : Real.sin (((m + 1 : ℕ) : ℝ) * θ) = s m := rfl
      have hs_m1 : Real.sin (((m + 1 + 1 : ℕ) : ℝ) * θ) = s (m + 1) := rfl
      linarith [heq, hs_m, hs_m1]
    have hβm : β (m + 1) ≤ B := hβ_le (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
    have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have hstep1 : (Real.sqrt B) ^ 2 * s (m + 1) * (P m).eval x <
        Real.sqrt B * s m * (P (m + 1)).eval x := by
      have hmul := mul_lt_mul_of_pos_left ihm hsqrt_pos
      dsimp only [s] at hmul ⊢
      linarith
    rw [Real.sq_sqrt hB_pos.le] at hstep1
    have hstep2 : β (m + 1) * s (m + 1) * (P m).eval x ≤ B * s (m + 1) * (P m).eval x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hβm hsm1_pos.le) hPm_pos.le
    have hstep3 : 0 < s (m + 1) * (x - 2 * Real.sqrt B * Real.cos θ) * (P (m + 1)).eval x :=
      mul_pos (mul_pos hsm1_pos (sub_pos.mpr hx)) hPm1_pos
    change Real.sqrt B * Real.sin (((m + 1 + 2 : ℕ) : ℝ) * θ) * (P (m + 1)).eval x <
      s (m + 1) * (P (m + 2)).eval x
    rw [htrig, hrec_ev]
    linarith

/-- **Wall--Wetzel polynomial positivity**: if `P : ℕ → ℝ[X]` satisfies a symmetric monic
three-term recurrence `P (k + 2) = X * P (k + 1) - C (β (k + 1)) * P k` (`P 0 = 1`, `P 1 = X`),
`2 ≤ n`, `0 < B`, and `β k ≤ B` for `1 ≤ k ≤ n - 1`, then `(P n).eval x > 0` for all
`x > 2 * Real.sqrt B * Real.cos (Real.pi / (n + 1))`. -/
theorem wall_wetzel_poly_pos_of_three_term_recurrence {P : ℕ → ℝ[X]} {β : ℕ → ℝ} {n : ℕ}
    {B x : ℝ} (hn : 2 ≤ n) (hP0 : P 0 = 1) (hP1 : P 1 = X)
    (hrec : ∀ k, P (k + 2) = X * P (k + 1) - C (β (k + 1)) * P k)
    (hB_pos : 0 < B) (hβ_le : ∀ k ∈ Finset.Icc 1 (n - 1), β k ≤ B)
    (hx : 2 * Real.sqrt B * Real.cos (Real.pi / (n + 1)) < x) :
    0 < (P n).eval x := by
  have hmain := (wall_wetzel_induction hn hP0 hP1 hrec hB_pos hβ_le hx (n - 1) le_rfl).2
  have hn1 : n - 1 + 2 = n + 1 := by omega
  have hn0 : n - 1 + 1 = n := by omega
  have hsin_n1 : Real.sin (((n - 1 + 2 : ℕ) : ℝ) * (Real.pi / (n + 1))) = 0 := by
    rw [hn1]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 1)) = Real.pi := by
      push_cast; field_simp [hne]
    rw [hmul, Real.sin_pi]
  have hθ_pos : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
  have hsin_n_pos : 0 < Real.sin ((n : ℝ) * (Real.pi / (n + 1))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (Nat.cast_pos.mpr (by omega)) hθ_pos) ?_
    have hmul : (n : ℝ) * (Real.pi / ((n : ℝ) + 1)) = ((n : ℝ) / ((n : ℝ) + 1)) * Real.pi := by
      ring
    have hlt : ((n : ℝ) / ((n : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    rw [hmul]
    nlinarith [Real.pi_pos]
  rw [hsin_n1, mul_zero, zero_mul, hn0] at hmain
  exact (mul_pos_iff_of_pos_left hsin_n_pos).mp hmain

namespace IsMonicOrthogonalOn

/-- Nonstrict Wall--Wetzel upper bound on the largest root of `S n` (`2 ≤ n`) for a symmetric
even nonnegative weight. -/
theorem max_root_le_wall_wetzel_bound_of_even {s : Set ℝ} {w : ℝ → ℝ} {S : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w S h) (hs : MeasurableSet s)
    (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s) (hw_even : ∀ x ∈ s, w (-x) = w x)
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) {n : ℕ} (hn : 2 ≤ n) :
    let I := Finset.Icc 1 (n - 1)
    let hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let B := I.sup' hI (fun k ↦ monicRecBeta h k)
    ((S n).roots.sort (· ≤ ·))[n - 1]'(by
        rw [hO.roots_sort_length hw_nonneg n]; omega) ≤
      2 * Real.sqrt B * Real.cos (Real.pi / (n + 1)) := by
  intro I hI B
  by_contra hgt; push Not at hgt
  have hB_pos : 0 < B := lt_of_lt_of_le (monicRecBeta_pos hO.normSq_pos one_ne_zero)
    (Finset.le_sup' (fun k ↦ monicRecBeta h k) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hS0 : S 0 = 1 := hO.poly_zero_eq_one
  have hS1 : S 1 = X := by
    have hrec0 := hO.three_term_recurrence_of_even hs hs_symm hw_even 0
    rw [hS0, mul_one, monicRecBeta_zero, map_zero, zero_mul, add_zero] at hrec0
    exact hrec0.symm
  have hrec : ∀ k, S (k + 2) = X * S (k + 1) - C (monicRecBeta h (k + 1)) * S k := fun k ↦ by
    have hr := hO.three_term_recurrence_of_even hs hs_symm hw_even (k + 1)
    simp only [Nat.add_sub_cancel] at hr
    linear_combination -hr
  have hpos := wall_wetzel_poly_pos_of_three_term_recurrence hn hS0 hS1 hrec hB_pos
    (fun k hk ↦ Finset.le_sup' (fun j ↦ monicRecBeta h j) hk) hgt
  have hmem : ((S n).roots.sort (· ≤ ·))[n - 1]'(by
      rw [hO.roots_sort_length hw_nonneg n]; omega) ∈ (S n).roots := by
    rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
  have hev := ((mem_roots (hO.monic n).ne_zero).mp hmem).eq_zero
  linarith

/-- **Wall--Wetzel extreme-root bound**: for a symmetric even nonnegative weight on `s : Set ℝ`,
`n ≥ 2`, and `ε > 0`, letting `c_n = 4 * cos^2 (π / (n + 1)) + ε`, the largest root of `S n`
satisfies `0 < r_max < max_{1 ≤ k ≤ n - 1} √(c_n * β_k)`. -/
theorem wall_wetzel_max_root_bound_of_even {s : Set ℝ} {w : ℝ → ℝ} {S : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w S h) (hs : MeasurableSet s)
    (hs_symm : ∀ x, x ∈ s ↔ -x ∈ s) (hw_even : ∀ x ∈ s, w (-x) = w x)
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let c := 4 * (Real.cos (Real.pi / (n + 1))) ^ 2 + ε
    let I := Finset.Icc 1 (n - 1)
    let hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    0 < ((S n).roots.sort (· ≤ ·))[n - 1]'(by
          rw [hO.roots_sort_length hw_nonneg n]; omega) ∧
      ((S n).roots.sort (· ≤ ·))[n - 1]'(by
          rw [hO.roots_sort_length hw_nonneg n]; omega) <
        I.sup' hI (fun k ↦ Real.sqrt (c * monicRecBeta h k)) := by
  intro c I hI
  refine ⟨?_, ?_⟩
  · exact (hO.roots_sort_pos_iff_of_even hs hs_symm hw_even hw_nonneg (by omega : n - 1 < n)).mpr
      (by omega)
  · let B := I.sup' hI (fun k ↦ monicRecBeta h k)
    have hle := hO.max_root_le_wall_wetzel_bound_of_even hs hs_symm hw_even hw_nonneg hn
    obtain ⟨k₀, hk₀, hB_eq⟩ := Finset.exists_mem_eq_sup' hI (fun k ↦ monicRecBeta h k)
    have hB_pos : 0 < B := lt_of_lt_of_le (monicRecBeta_pos hO.normSq_pos one_ne_zero)
      (Finset.le_sup' (fun k ↦ monicRecBeta h k) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hθ_pos : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
    have hθ_lt : Real.pi / ((n : ℝ) + 1) < Real.pi / 2 := by
      refine div_lt_div_of_pos_left Real.pi_pos zero_lt_two ?_
      exact_mod_cast (by omega : 2 < n + 1)
    have hcos_pos : 0 < Real.cos (Real.pi / (n + 1)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
    have hsq_eq : 2 * Real.sqrt B * Real.cos (Real.pi / (n + 1)) =
        Real.sqrt (4 * (Real.cos (Real.pi / (n + 1))) ^ 2 * B) := by
      rw [mul_right_comm 2 (Real.sqrt B), ← Real.sqrt_sq (mul_pos two_pos hcos_pos).le,
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; ring
    have hlt_sqrt : Real.sqrt (4 * (Real.cos (Real.pi / (n + 1))) ^ 2 * B) <
        Real.sqrt (c * B) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      dsimp only [c]
      nlinarith
    have hsup_ge : Real.sqrt (c * B) ≤ I.sup' hI (fun k ↦ Real.sqrt (c * monicRecBeta h k)) := by
      dsimp only [B]
      rw [hB_eq]
      exact Finset.le_sup' (fun k ↦ Real.sqrt (c * monicRecBeta h k)) hk₀
    linarith

end IsMonicOrthogonalOn

end WallWetzel

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section WallWetzelWitnesses

/-- Positive joint witness for `Polynomial.IsMonicOrthogonalOn.wall_wetzel_max_root_bound_of_even`:
on `(-1, 1)` with uniform weight `w(x) = 1`, for every `n ≥ 2` and `ε > 0`, the largest root
satisfies `0 < r_max < max_{1 ≤ k ≤ n - 1} √(c_n * β_k)`. -/
theorem wall_wetzel_witness_Ioo_neg_one_one :
    let s := Set.Ioo (-1 : ℝ) 1
    let S := gramSchmidtMonicPoly s (fun _ ↦ 1)
    let h := gramSchmidtNormSq s (fun _ ↦ 1)
    IsMonicOrthogonalOn s (fun _ ↦ 1) S h ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε),
        let c := 4 * (Real.cos (Real.pi / (n + 1))) ^ 2 + ε
        let I := Finset.Icc 1 (n - 1)
        let hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
        0 < ((S n).roots.sort (· ≤ ·))[n - 1]'(by
              rw [symmetric_orthogonal_witness_Ioo_neg_one_one.1.roots_sort_length
                (fun _ _ ↦ zero_le_one) n]; omega) ∧
          ((S n).roots.sort (· ≤ ·))[n - 1]'(by
              rw [symmetric_orthogonal_witness_Ioo_neg_one_one.1.roots_sort_length
                (fun _ _ ↦ zero_le_one) n]; omega) <
            I.sup' hI (fun k ↦ Real.sqrt (c * monicRecBeta h k)) := by
  have hO := symmetric_orthogonal_witness_Ioo_neg_one_one.1
  have hs_symm : ∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 ↔ -x ∈ Set.Ioo (-1 : ℝ) 1 := fun x ↦ by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨hO, fun n hn ε hε ↦ ?_⟩
  exact hO.wall_wetzel_max_root_bound_of_even measurableSet_Ioo hs_symm
    (fun _ _ ↦ rfl) (fun _ _ ↦ zero_le_one) hn hε

/-- Sharpness witness for `Polynomial.IsMonicOrthogonalOn.wall_wetzel_max_root_bound_of_even`:
at `n = 2` on `(-1, 1)` with `w ≡ 1`, setting `ε = 0` achieves equality with
`√(4 cos^2(π/3) β₁) = √β₁`, so strict inequality fails without `ε > 0`. -/
theorem not_wall_wetzel_max_root_strict_of_eps_zero :
    let s := Set.Ioo (-1 : ℝ) 1
    let S := gramSchmidtMonicPoly s (fun _ ↦ 1)
    let h := gramSchmidtNormSq s (fun _ ↦ 1)
    let c₀ := 4 * (Real.cos (Real.pi / (2 + 1))) ^ 2
    ((S 2).roots.sort (· ≤ ·))[1]'(by
      rw [symmetric_orthogonal_witness_Ioo_neg_one_one.1.roots_sort_length
        (fun _ _ ↦ zero_le_one) 2]; exact one_lt_two) =
      Real.sqrt (c₀ * monicRecBeta h 1) := by
  have hO := symmetric_orthogonal_witness_Ioo_neg_one_one.1
  have hs_symm : ∀ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 ↔ -x ∈ Set.Ioo (-1 : ℝ) 1 := fun x ↦ by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hS0 : gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 0 = 1 :=
    hO.poly_zero_eq_one
  have hS1 : gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 1 = X := by
    have hrec0 := hO.three_term_recurrence_of_even measurableSet_Ioo hs_symm (fun _ _ ↦ rfl) 0
    rw [hS0, mul_one, monicRecBeta_zero, map_zero, zero_mul, add_zero] at hrec0
    exact hrec0.symm
  have hS2 : gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 2 =
      X ^ 2 - C (monicRecBeta (gramSchmidtNormSq (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1)) 1) := by
    have hrec1 := hO.three_term_recurrence_of_even measurableSet_Ioo hs_symm (fun _ _ ↦ rfl) 1
    rw [hS1, hS0, mul_one, ← sq] at hrec1
    linear_combination -hrec1
  let r : ℝ := ((gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 2).roots.sort (· ≤ ·))[1]'(
    by rw [hO.roots_sort_length (fun _ _ ↦ zero_le_one) 2]; exact one_lt_two)
  have hr_pos : 0 < r :=
    (hO.roots_sort_pos_iff_of_even measurableSet_Ioo hs_symm (fun _ _ ↦ rfl)
      (fun _ _ ↦ zero_le_one) (n := 2) (i := 1) one_lt_two).mpr (by omega)
  have hr_root : (gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 2).eval r = 0 := by
    have hmem : r ∈ (gramSchmidtMonicPoly (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 2).roots := by
      rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
    exact ((mem_roots (hO.monic 2).ne_zero).mp hmem).eq_zero
  rw [hS2] at hr_root
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr_root
  have hc₀ : 4 * (Real.cos (Real.pi / (2 + 1))) ^ 2 = 1 := by
    rw [show Real.pi / ((2 : ℝ) + 1) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  change r = Real.sqrt (4 * (Real.cos (Real.pi / (2 + 1))) ^ 2 *
    monicRecBeta (gramSchmidtNormSq (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1)) 1)
  rw [hc₀, one_mul, ← hr_root, Real.sqrt_sq hr_pos.le]

end WallWetzelWitnesses

end Polynomial

end
