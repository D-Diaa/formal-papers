/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostGouveaLayers
public import PaperLib.NumberTheory.ModularForms.GhostPuncturedSteps
public import PaperLib.NumberTheory.ModularForms.GhostSeries
public import TauCeti.Analysis.Convex.Sequence.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg
import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

/-!
# Punctured Ghost Valuation Estimates and Convex-Hull Helpers

This module establishes the `p`-adic valuation estimates, `5 ≤ p` rank bounds, and lower convex
envelope (`TauCeti.lowerConvexEnvelope`) lemmas shared by the proofs of Bergdall–Pollack II
Theorems 3.1 / Corollary 3.2 and Ren's ghost Gouvêa–Mazur theorem:

1. **Legendre lower bound and interval-weight asymptotics**
   (`le_mul_ghostPadicFactorialVal_add_log`, `ghostIntervalWeight_asymptotic`).
2. **Exact punctured valuation steps and unramified increment asymptotics**
   (`ghostHatVal_congruent_eq_sum`, `ghostHatVal_congruent_succ_sub_eq`,
   `ghostHatVal_unramified_step_asymptotic`).
3. **Punctured newform duality and convex-hull truncation / reflection lemmas**
   (`ghostHatVal_punctured_duality_five`, `lce_add_affine`,
   `lce_truncate_of_supporting_line`, `lce_reflect_eq`, `ghostNewtonPolygon_at_weightPoint`).

## References

* J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture, II",
  *Trans. Amer. Math. Soc.* **372** (2019), 357–388, Section 3.

## Companion LaTeX labels

* `\label{thm:mf-ghsv-interval}`: `ghostIntervalWeight_asymptotic`.
* `\label{thm:mf-ghsv-step}`: `ghostHatVal_unramified_step_asymptotic`.
-/

public section

open ModularForm.GhostSeries
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Legendre lower bound, interval-weight asymptotics, and `5 ≤ p` rank bounds -/

/-- Complementary Legendre lower bound `n ≤ (p - 1) * v_p(n!) + (p - 1) * (Nat.log p n + 1)`. -/
theorem le_mul_ghostPadicFactorialVal_add_log {p : ℕ} [Fact p.Prime] (n : ℕ) :
    n ≤ (p - 1) * ghostPadicFactorialVal p n + (p - 1) * (Nat.log p n + 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < p
    · rw [Nat.log_of_lt hlt]; omega
    · have hih := ih (n / p) (Nat.div_lt_self (by omega) hp_prime.one_lt)
      have hlog : Nat.log p (n / p) + 1 = Nat.log p n := by
        rw [Nat.log_div_base]; exact Nat.sub_add_cancel (Nat.log_pos hp_prime.one_lt (by omega))
      rw [ghostPadicFactorialVal_rec, mul_add, ← hlog]
      have hmod : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
      have hrem : n % p ≤ p - 1 := by have := Nat.mod_lt n hp_prime.pos; omega
      have hmul : p * (n / p) = (p - 1) * (n / p) + n / p := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      have hdist : (p - 1) * (Nat.log p (n / p) + 1 + 1) =
          (p - 1) * (Nat.log p (n / p) + 1) + (p - 1) := by ring
      linarith

/-- Two-sided asymptotic for `ghostIntervalWeight p A B` when `1 ≤ A` and `B ≤ M`. -/
theorem ghostIntervalWeight_asymptotic {p : ℕ} [Fact p.Prime] {A B : ℤ} {M : ℕ}
    (hA : 1 ≤ A) (hBM : B ≤ (M : ℤ)) :
    |(ghostIntervalWeight p A B : ℝ) -
        ((p : ℝ) / ((p : ℝ) - 1)) * (max 0 (B - A + 1) : ℝ)| ≤ (Nat.log p M : ℝ) + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  by_cases hAB : B < A
  · rw [ghostIntervalWeight_eq_zero_of_lt p hAB, Int.cast_zero,
      max_eq_left (by exact_mod_cast (show B - A + 1 ≤ 0 by omega) : (B - A + 1 : ℝ) ≤ 0)]
    simp only [mul_zero, sub_zero, abs_zero]; positivity
  · push Not at hAB
    rw [ghostIntervalWeight_eq_of_le p hAB,
      max_eq_right (by exact_mod_cast (show (0 : ℤ) ≤ B - A + 1 by omega) :
        (0 : ℝ) ≤ (B - A + 1 : ℝ))]
    set b : ℕ := B.toNat; set a1 : ℕ := (A - 1).toNat
    have hb_eq : (b : ℤ) = B := Int.toNat_of_nonneg (by omega)
    have ha1_eq : (a1 : ℤ) = A - 1 := Int.toNat_of_nonneg (by omega)
    have hbM : b ≤ M := by omega
    have ha1M : a1 ≤ M := by omega
    have hlog_b : Nat.log p b ≤ Nat.log p M := Nat.log_mono_right hbM
    have hlog_a : Nat.log p a1 ≤ Nat.log p M := Nat.log_mono_right ha1M
    have hub_b : ((p : ℤ) - 1) * (ghostPadicFactorialVal p b : ℤ) ≤ (b : ℤ) := by
      have := mul_ghostPadicFactorialVal_le (p := p) b
      have hz : ((p - 1 : ℕ) : ℤ) * (ghostPadicFactorialVal p b : ℤ) ≤ (b : ℤ) := by
        exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hz
    have hlb_b : (b : ℤ) ≤ ((p : ℤ) - 1) * (ghostPadicFactorialVal p b : ℤ) +
        ((p : ℤ) - 1) * ((Nat.log p M : ℤ) + 1) := by
      have := le_mul_ghostPadicFactorialVal_add_log (p := p) b
      have hz : (b : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (ghostPadicFactorialVal p b : ℤ) +
          ((p - 1 : ℕ) : ℤ) * ((Nat.log p b : ℤ) + 1) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hz
      have hlm : ((p : ℤ) - 1) * ((Nat.log p b : ℤ) + 1) ≤
          ((p : ℤ) - 1) * ((Nat.log p M : ℤ) + 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    have hub_a : ((p : ℤ) - 1) * (ghostPadicFactorialVal p a1 : ℤ) ≤ (a1 : ℤ) := by
      have := mul_ghostPadicFactorialVal_le (p := p) a1
      have hz : ((p - 1 : ℕ) : ℤ) * (ghostPadicFactorialVal p a1 : ℤ) ≤ (a1 : ℤ) := by
        exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hz
    have hlb_a : (a1 : ℤ) ≤ ((p : ℤ) - 1) * (ghostPadicFactorialVal p a1 : ℤ) +
        ((p : ℤ) - 1) * ((Nat.log p M : ℤ) + 1) := by
      have := le_mul_ghostPadicFactorialVal_add_log (p := p) a1
      have hz : (a1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (ghostPadicFactorialVal p a1 : ℤ) +
          ((p - 1 : ℕ) : ℤ) * ((Nat.log p a1 : ℤ) + 1) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hz
      have hlm : ((p : ℤ) - 1) * ((Nat.log p a1 : ℤ) + 1) ≤
          ((p : ℤ) - 1) * ((Nat.log p M : ℤ) + 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    have hdiff_lo : ((B - A + 1 : ℤ) : ℝ) - ((p : ℝ) - 1) * ((Nat.log p M : ℝ) + 1) ≤
        ((p : ℝ) - 1) * ((ghostPadicFactorialVal p b : ℝ) -
          (ghostPadicFactorialVal p a1 : ℝ)) := by
      have hz : (B - A + 1 : ℤ) - ((p : ℤ) - 1) * ((Nat.log p M : ℤ) + 1) ≤
          ((p : ℤ) - 1) * ((ghostPadicFactorialVal p b : ℤ) -
            (ghostPadicFactorialVal p a1 : ℤ)) := by linarith
      exact_mod_cast hz
    have hdiff_hi : ((p : ℝ) - 1) * ((ghostPadicFactorialVal p b : ℝ) -
          (ghostPadicFactorialVal p a1 : ℝ)) ≤
        ((B - A + 1 : ℤ) : ℝ) + ((p : ℝ) - 1) * ((Nat.log p M : ℝ) + 1) := by
      have hz : ((p : ℤ) - 1) * ((ghostPadicFactorialVal p b : ℤ) -
            (ghostPadicFactorialVal p a1 : ℤ)) ≤
          (B - A + 1 : ℤ) + ((p : ℤ) - 1) * ((Nat.log p M : ℤ) + 1) := by linarith
      exact_mod_cast hz
    have hmul : ∀ u v : ℝ, ((p : ℝ) - 1) * u ≤ ((p : ℝ) - 1) * v → u ≤ v := fun u v h ↦
      le_of_mul_le_mul_left h hp1_pos
    have hkey : ((p : ℝ) - 1) * ((p : ℝ) / ((p : ℝ) - 1) * ((B : ℝ) - (A : ℝ) + 1)) =
        (p : ℝ) * ((B : ℝ) - (A : ℝ) + 1) := by field_simp [hp1_pos.ne']
    push_cast at hdiff_lo hdiff_hi
    rw [abs_le]; constructor
    · apply hmul; push_cast; rw [mul_neg, mul_sub, mul_add, hkey]; linarith
    · apply hmul; push_cast; rw [mul_sub, mul_add, hkey]; linarith

/-- Bounds `0 ≤ deltaShift p a s ≤ 1` for `5 ≤ p` and `s < p - 1`. -/
theorem deltaShift_bounds_five {p a s : ℕ} (hp : 5 ≤ p) (hs : s < p - 1) :
    0 ≤ deltaShift p a s ∧ deltaShift p a s ≤ 1 := by
  have hu_lt := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + (s : ℤ))
  rw [deltaShift_eq]
  have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (by omega)
  exact ⟨Int.ediv_nonneg (by positivity) (by omega), by omega⟩

/-- Basic bounds on `urShift1` and `urShift2` for `5 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`. -/
theorem urShift_bounds_five {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    deltaShift p a s ≤ urShift1 p a s ∧ urShift1 p a s ≤ (p : ℤ) - 2 ∧
    urShift1 p a s + 3 ≤ urShift2 p a s ∧ urShift2 p a s ≤ urShift1 p a s + (p : ℤ) - 2 ∧
    urShift2 p a s ≤ (p : ℤ) + deltaShift p a s := by
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have hu : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) =
      if a + s < p - 1 then (a : ℤ) + (s : ℤ) else (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
    rw [coe_modSubOne_eq_emod (by omega)]; split_ifs with hlt
    · exact Int.emod_eq_of_lt (by positivity) (by omega)
    · conv_lhs => rw [show (a : ℤ) + (s : ℤ) =
        ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + ((p : ℤ) - 1) by ring]
      rw [Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  by_cases has : a + s < p - 1
  · simp only [has, ↓reduceIte] at hu
    have hd_iff : deltaShift p a s = 1 → p - 1 ≤ a + 2 * s := fun h1 ↦ by
      by_contra hlt; rw [deltaShift_eq, hu] at h1
      have := Int.ediv_eq_zero_of_lt (a := (s : ℤ) + ((a : ℤ) + (s : ℤ))) (b := (p : ℤ) - 1)
        (by omega) (by omega); omega
    rw [urShift1_eq, urShift2_eq, ite_eq_left has, ite_eq_left has]
    by_cases h1 : deltaShift p a s = 1 <;> [have := hd_iff h1; skip] <;> omega
  · simp only [has, ↓reduceIte] at hu
    rw [urShift1_eq, urShift2_eq, ite_eq_right has, ite_eq_right has, hu]; omega

/-- Linear two-sided bound on `unramifiedClassicalRank p a s k` for `5 ≤ p`. -/
theorem unramifiedClassicalRank_linear_bounds {p a s : ℕ} (hp : 5 ≤ p) (_ha1 : 1 ≤ a)
    (_ha2 : a ≤ p - 4) (_hs : s < p - 1) (k : ℕ) :
    ((p : ℤ) + 1) * (unramifiedClassicalRank p a s k - 2) ≤
      2 * (k : ℤ) - (urShift1 p a s + urShift2 p a s) ∧
    2 * (k : ℤ) - (urShift1 p a s + urShift2 p a s) <
      ((p : ℤ) + 1) * unramifiedClassicalRank p a s k := by
  rw [unramifiedClassicalRank_eq]
  set Q : ℤ := (p : ℤ) + 1; have hQ : (0 : ℤ) < Q := by dsimp [Q]; omega
  have h1l := Int.ediv_mul_le ((k : ℤ) - urShift1 p a s) hQ.ne'
  have h1u : (k : ℤ) - urShift1 p a s < Q * (((k : ℤ) - urShift1 p a s) / Q + 1) := by
    have := Int.mul_ediv_add_emod ((k : ℤ) - urShift1 p a s) Q
    have := Int.emod_lt_of_pos ((k : ℤ) - urShift1 p a s) hQ; nlinarith
  have h2l := Int.ediv_mul_le ((k : ℤ) - urShift2 p a s) hQ.ne'
  have h2u : (k : ℤ) - urShift2 p a s < Q * (((k : ℤ) - urShift2 p a s) / Q + 1) := by
    have := Int.mul_ediv_add_emod ((k : ℤ) - urShift2 p a s) Q
    have := Int.emod_lt_of_pos ((k : ℤ) - urShift2 p a s) hQ; nlinarith
  constructor <;> nlinarith

/-- Monotonicity of `unramifiedClassicalRank p a s k` in `k`. -/
theorem unramifiedClassicalRank_mono_five {p a s : ℕ} (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) :
    unramifiedClassicalRank p a s k₁ ≤ unramifiedClassicalRank p a s k₂ := by
  rw [unramifiedClassicalRank_eq, unramifiedClassicalRank_eq]
  have hQ : (0 : ℤ) < (p : ℤ) + 1 := by omega
  have h1 := Int.ediv_le_ediv hQ
    (show (k₁ : ℤ) - urShift1 p a s ≤ (k₂ : ℤ) - urShift1 p a s by omega)
  have h2 := Int.ediv_le_ediv hQ
    (show (k₁ : ℤ) - urShift2 p a s ≤ (k₂ : ℤ) - urShift2 p a s by omega)
  omega

/-- Increment bound `d_{k+1}^ur ≤ d_k^ur + 1` for `5 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`. -/
theorem unramifiedClassicalRank_succ_le_add_one {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k : ℕ) :
    unramifiedClassicalRank p a s (k + 1) ≤ unramifiedClassicalRank p a s k + 1 := by
  have ⟨_, _, ht13, ht21, _⟩ := urShift_bounds_five hp ha1 ha2 hs
  rw [unramifiedClassicalRank_eq, unramifiedClassicalRank_eq]
  set Q : ℤ := (p : ℤ) + 1; have hQ : (0 : ℤ) < Q := by dsimp [Q]; omega
  have hlt_ediv : ∀ x : ℤ, x < Q * (x / Q + 1) := fun x ↦ by
    have := Int.mul_ediv_add_emod x Q; have := Int.emod_lt_of_pos x hQ; nlinarith
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
  have hstep : ∀ t : ℤ, (((k + 1 : ℕ) : ℤ) - t) / Q ≤ ((k : ℤ) - t) / Q + 1 := fun t ↦ by
    have h1 := Int.ediv_mul_le (((k + 1 : ℕ) : ℤ) - t) hQ.ne'
    have h2 := hlt_ediv ((k : ℤ) - t)
    by_contra hgt
    have hge : ((k : ℤ) - t) / Q + 2 ≤ (((k + 1 : ℕ) : ℤ) - t) / Q := by omega
    have hQ6 : 6 ≤ Q := by dsimp [Q]; omega
    nlinarith
  by_contra hgt
  have h1 := hstep (urShift1 p a s); have h2 := hstep (urShift2 p a s)
  have heq1 : (((k + 1 : ℕ) : ℤ) - urShift1 p a s) / Q = ((k : ℤ) - urShift1 p a s) / Q + 1 := by
    omega
  have heq2 : (((k + 1 : ℕ) : ℤ) - urShift2 p a s) / Q = ((k : ℤ) - urShift2 p a s) / Q + 1 := by
    omega
  have hdvd : ∀ t : ℤ, (((k + 1 : ℕ) : ℤ) - t) / Q = ((k : ℤ) - t) / Q + 1 →
      Q ∣ ((k + 1 : ℕ) : ℤ) - t := fun t heq ↦ by
    have hlo := Int.ediv_mul_le (((k + 1 : ℕ) : ℤ) - t) hQ.ne'
    have hhi := hlt_ediv ((k : ℤ) - t)
    rw [heq] at hlo
    have hmul : (((k + 1 : ℕ) : ℤ) - t) = Q * (((k : ℤ) - t) / Q + 1) := by nlinarith
    exact ⟨((k : ℤ) - t) / Q + 1, hmul⟩
  obtain ⟨q1, hq1⟩ := hdvd (urShift1 p a s) heq1
  obtain ⟨q2, hq2⟩ := hdvd (urShift2 p a s) heq2
  have hdiff : urShift2 p a s - urShift1 p a s = Q * (q1 - q2) := by linarith
  have hq_pos : 0 < q1 - q2 := by nlinarith
  have hq_ge : 1 ≤ q1 - q2 := by omega
  nlinarith

/-- Strict monotonicity of `d_k^Iw - d_k^ur` in `k` for `5 ≤ p`. -/
theorem iwahoriMinusUr_strictMono {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    StrictMono (fun k : ℕ ↦
      2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h := unramifiedClassicalRank_succ_le_add_one hp ha1 ha2 hs k
  push_cast; omega

/-! ### 2. Exact punctured valuation sum and unramified single-step asymptotics -/

/-- Additive `p`-adic valuation of `weightPoint p k₀ - weightPoint p k₁` for `k₀, k₁` congruent. -/
theorem padicNormAddVal_weightPoint_ghostWeight_sub {p : ℕ} [hp : Fact p.Prime] {a s : ℕ}
    (hp2 : 2 < p) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
      1 + ((Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))).factorization p : ℝ) := by
  have hp_prime : p.Prime := hp.out
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne'
  set x : ℕ := Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))
  have hx0 : x ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hdiff : (ghostWeight p a s k₁ : ℤ) - (ghostWeight p a s k₂ : ℤ) =
      ((p : ℤ) - 1) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
    rw [ghostWeight_eq, ghostWeight_eq]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
  have hw_ne : (ghostWeight p a s k₁ : ℤ) ≠ (ghostWeight p a s k₂ : ℤ) := fun h ↦ by
    have : ((p : ℤ) - 1) * ((k₁ : ℤ) - (k₂ : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> omega
  have hsub_ne : ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
      ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hw_ne (weightPoint_injective hp2.ne' (PadicInt.coe_inj.mp h))
  have hpm1_ndvd : ¬ (p : ℤ) ∣ ((p : ℤ) - 1) := by
    intro ⟨c, hc⟩
    have : (p : ℤ) * (1 - c) = 1 := by linarith
    have hd : (p : ℤ) ∣ 1 := ⟨1 - c, this.symm⟩
    have := Int.le_of_dvd (by omega) hd; omega
  have hnorm_pm1 : ‖(((p : ℤ) - 1 : ℤ) : ℚ_[p])‖ = 1 := by
    have hnz : (((p : ℤ) - 1 : ℤ) : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [Padic.norm_eq_zpow_neg_valuation hnz, Padic.valuation_intCast,
      padicValInt.eq_zero_of_not_dvd hpm1_ndvd]; simp
  have hnorm_diff : ‖(((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℚ_[p])‖ =
      (p : ℝ) ^ (-(x.factorization p : ℤ)) := by
    have hnz : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℚ_[p]) ≠ 0 :=
      Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    rw [Padic.norm_eq_zpow_neg_valuation hnz, Padic.valuation_intCast]
    congr 1; unfold padicValInt
    simp only [x, Nat.factorization_def _ hp_prime]
  have hnorm : ‖((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
      ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])‖ =
      (p : ℝ) ^ (-((1 + x.factorization p : ℕ) : ℤ)) := by
    rw [norm_weightPoint_sub_eq hp2.ne', hdiff, Int.cast_mul, norm_mul, hnorm_pm1, one_mul,
      hnorm_diff]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [show -((1 + x.factorization p : ℕ) : ℤ) = (-1 : ℤ) + -(x.factorization p : ℤ) by
      push_cast; ring, zpow_add₀ hp_ne, zpow_neg_one]
  rw [padicNormAddVal_apply_of_ne_zero hsub_ne, WithTop.untop₀_coe, hnorm, Real.log_zpow]
  push_cast; field_simp [hlogp]

/-- Exact valuation-sum expression for `ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet) n`
for all `5 ≤ p` and `n : ℕ`. -/
theorem ghostHatVal_congruent_eq_sum {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (k_bullet n : ℕ) :
    ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet : ℤ) n =
      ∑ k' ∈ (Finset.range (ghostSupportBound p n)) \ {k_bullet},
        (ghostExp p a s n k' : ℝ) *
          (1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ)) := by
  have hp2 : 2 < p := by omega
  set w_k : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
  have heval_eq : (((ghostHatFactor p a s n {k_bullet}).eval
      (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) =
      ∏ k' ∈ (Finset.range (ghostSupportBound p n)) \ {k_bullet},
        (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
          ghostExp p a s n k' := by
    rw [ghostHatFactor_eq, Polynomial.eval_prod]
    change PadicInt.Coe.ringHom _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k' _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      map_pow, map_sub]; rfl
  have hval := ghostHatVal_eval_congruent (p := p) (a := a) (s := s) hp2.ne' n k_bullet
  rw [heval_eq] at hval
  have hprod_val : padicNormAddVal p ℚ_[p]
      (∏ k' ∈ (Finset.range (ghostSupportBound p n)) \ {k_bullet},
        (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
          ghostExp p a s n k') =
      ∑ k' ∈ (Finset.range (ghostSupportBound p n)) \ {k_bullet},
        (ghostExp p a s n k' : ℕ) •
          padicNormAddVal p ℚ_[p]
            (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) := by
    rw [AddValuation.map_prod]
    exact Finset.sum_congr rfl fun k' _ ↦ AddValuation.map_pow _ _ _
  rw [hprod_val] at hval
  have hterm : ∀ k' ∈ (Finset.range (ghostSupportBound p n)) \ {k_bullet},
      (ghostExp p a s n k' : ℕ) •
        padicNormAddVal p ℚ_[p]
          (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) =
        WithTop.some ((ghostExp p a s n k' : ℝ) *
          (1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ))) := fun k' hk' ↦ by
    have hne : k_bullet ≠ k' := fun h ↦
      (Finset.mem_sdiff.mp hk').2 (Finset.mem_singleton.mpr h.symm)
    have hw_ne : (ghostWeight p a s k_bullet : ℤ) ≠ (ghostWeight p a s k' : ℤ) := fun h ↦ by
      rw [ghostWeight_eq, ghostWeight_eq] at h
      have hnat : ghostBaseWeight p a s + (p - 1) * k_bullet =
          ghostBaseWeight p a s + (p - 1) * k' := Nat.cast_inj.mp h
      exact hne (by nlinarith [show 0 < p - 1 by omega])
    have hsub_ne : w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hw_ne (weightPoint_injective hp2.ne' (PadicInt.coe_inj.mp h))
    have hne_top : padicNormAddVal p ℚ_[p]
        (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ≠ ⊤ := by
      rw [padicNormAddVal_apply_of_ne_zero hsub_ne]; exact WithTop.coe_ne_top
    rw [← WithTop.coe_untop₀_of_ne_top hne_top,
      padicNormAddVal_weightPoint_ghostWeight_sub hp2 hne]
    change (ghostExp p a s n k' : ℕ) • WithTop.some _ = WithTop.some _
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum] at hval
  exact (WithTop.coe_inj.mp hval).symm

/-- Exact single-step formula for `ghostHatVal p a s {k_bullet} k₀ (n + 1) - ghostHatVal ... n`
for all `5 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, `k_bullet`, `n`. -/
theorem ghostHatVal_congruent_succ_sub_eq {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet n : ℕ) :
    let H := ghostHatVal p a s {k_bullet} (ghostWeight p a s k_bullet : ℤ)
    let f : ℕ → ℝ := fun k' ↦ 1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ)
    let Ip : Finset ℕ := (Finset.range (ghostSupportBound p (n + 1))).filter fun k' ↦
      k' ≠ k_bullet ∧ unramifiedClassicalRank p a s k' ≤ (n : ℤ) ∧
        (n : ℤ) + deltaShift p a s ≤ (k' : ℤ)
    let Im : Finset ℕ := (Finset.range (ghostSupportBound p (n + 1))).filter fun k' ↦
      k' ≠ k_bullet ∧ (k' : ℤ) < (n : ℤ) + deltaShift p a s ∧
        (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
    H (n + 1) - H n = (∑ k' ∈ Ip, f k') - (∑ k' ∈ Im, f k') := by
  intro H f Ip Im
  have hBn : ghostSupportBound p n ≤ ghostSupportBound p (n + 1) := by
    rw [ghostSupportBound_eq, ghostSupportBound_eq]; nlinarith
  have hH1 := ghostHatVal_congruent_eq_sum (a := a) (s := s) hp k_bullet (n + 1)
  have hH0 := ghostHatVal_congruent_eq_sum (a := a) (s := s) hp k_bullet n
  have hH0' : H n = ∑ k' ∈ (Finset.range (ghostSupportBound p (n + 1))) \ {k_bullet},
      (ghostExp p a s n k' : ℝ) * f k' := by
    dsimp [H, f]; rw [hH0]
    refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.range_mono hBn) le_rfl)
      fun k' _ hk' ↦ ?_
    have hk'_ge : ghostSupportBound p n ≤ k' := by
      by_contra hlt; apply hk'
      rw [Finset.mem_sdiff]; exact ⟨Finset.mem_range.mpr (by omega), (Finset.mem_sdiff.mp ‹_›).2⟩
    rw [ghostExp_eq_zero_of_ge_bound (by omega) (by omega) hs hk'_ge]; simp
  change H (n + 1) = ∑ k' ∈ (Finset.range (ghostSupportBound p (n + 1))) \ {k_bullet},
      (ghostExp p a s (n + 1) k' : ℝ) * f k' at hH1
  rw [hH1, hH0', ← Finset.sum_sub_distrib]
  have hstep : ∀ k' : ℕ, ((ghostExp p a s (n + 1) k' : ℝ) - (ghostExp p a s n k' : ℝ)) =
      (if unramifiedClassicalRank p a s k' ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (k' : ℤ)
        then (1 : ℝ) else 0) -
      (if (k' : ℤ) < (n : ℤ) + deltaShift p a s ∧
          (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
        then (1 : ℝ) else 0) := fun k' ↦ by
    have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k'
    have hnew_nn := newClassicalRank_nonneg hp ha1 ha2 hs k'
    rw [newClassicalRank_eq] at hnew_nn
    have hz : ((ghostExp p a s (n + 1) k' : ℤ) - (ghostExp p a s n k' : ℤ)) =
        (if unramifiedClassicalRank p a s k' ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (k' : ℤ)
          then (1 : ℤ) else 0) -
        (if (k' : ℤ) < (n : ℤ) + deltaShift p a s ∧
            (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
          then (1 : ℤ) else 0) := by
      rw [ghostExp_eq, ghostExp_eq]; dsimp only
      by_cases hn0 : n = 0
      · subst hn0; simp only [↓reduceIte, zero_add, one_ne_zero, Nat.cast_zero, Nat.cast_one]
        split_ifs <;> omega
      · rw [ite_eq_right (by omega : n + 1 ≠ 0), ite_eq_right hn0]
        split_ifs <;> omega
    have hcast : (((ghostExp p a s (n + 1) k' : ℤ) - (ghostExp p a s n k' : ℤ) : ℤ) : ℝ) =
        (((if unramifiedClassicalRank p a s k' ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (k' : ℤ)
          then (1 : ℤ) else 0) -
        (if (k' : ℤ) < (n : ℤ) + deltaShift p a s ∧
            (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
          then (1 : ℤ) else 0) : ℤ) : ℝ) := by exact_mod_cast hz
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
  have hrew : ∀ k' ∈ (Finset.range (ghostSupportBound p (n + 1))) \ {k_bullet},
      (ghostExp p a s (n + 1) k' : ℝ) * f k' - (ghostExp p a s n k' : ℝ) * f k' =
        (if unramifiedClassicalRank p a s k' ≤ (n : ℤ) ∧ (n : ℤ) + deltaShift p a s ≤ (k' : ℤ)
          then f k' else 0) -
        (if (k' : ℤ) < (n : ℤ) + deltaShift p a s ∧
            (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
          then f k' else 0) := fun k' _ ↦ by
    rw [← sub_mul, hstep k', sub_mul]; simp [ite_mul]
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1 <;> [refine Finset.sum_congr ?_ (fun _ _ ↦ rfl);
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)] <;>
  · ext k'; simp only [Ip, Im, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]; tauto

private lemma ghostPadicFactorialVal_eq_sum_Icc {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ghostPadicFactorialVal p n = ∑ x ∈ Finset.Icc 1 n, x.factorization p := by
  have hp_prime : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [ghostPadicFactorialVal_zero]
    · rw [ghostPadicFactorialVal_rec, ih (n / p) (Nat.div_lt_self (by omega) hp_prime.one_lt)]
      have hsplit : ∑ x ∈ Finset.Icc 1 n, x.factorization p =
          ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ p ∣ x), x.factorization p := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun x ↦ p ∣ x)]
        have hzero : ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ ¬p ∣ x), x.factorization p = 0 :=
          Finset.sum_eq_zero fun x hx ↦
            Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hx).2
        omega
      rw [hsplit]
      have hbij : ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ p ∣ x), x.factorization p =
          ∑ y ∈ Finset.Icc 1 (n / p), (1 + y.factorization p) := by
        refine Finset.sum_nbij (fun x ↦ x / p)
          (fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
            obtain ⟨⟨hx1, hxn⟩, k, rfl⟩ := hx
            have hk : 1 ≤ k := by nlinarith [hp_prime.pos]
            rw [Nat.mul_div_cancel_left _ hp_prime.pos]
            exact ⟨hk, (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith)⟩)
          (fun x1 hx1 x2 hx2 h ↦ by
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx2)).2
            dsimp only at h
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h])
          (fun y hy ↦ by
            have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hy)
            refine ⟨p * y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp_prime.pos],
                (Nat.le_div_iff_mul_le hp_prime.pos).mp h1.2 |> fun h ↦ by linarith⟩,
              ⟨y, rfl⟩⟩), Nat.mul_div_cancel_left y hp_prime.pos⟩)
          (fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx
            obtain ⟨⟨hx1, _⟩, y, rfl⟩ := hx
            have hy0 : y ≠ 0 := by intro h; subst h; omega
            rw [Nat.mul_div_cancel_left y hp_prime.pos,
              Nat.factorization_mul hp_prime.ne_zero hy0, Finsupp.add_apply,
              hp_prime.factorization_self])
      rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        Nat.add_sub_cancel]

/-- Sum of `1 + v_p(k_bullet - k')` over an interval `k' ∈ Icc L U` (`U < k_bullet`) equals
`ghostIntervalWeight p (k_bullet - U) (k_bullet - L)`. -/
private lemma sum_Icc_sub_eq_intervalWeight {p : ℕ} [Fact p.Prime] (k_bullet : ℕ) {L U : ℕ}
    (hUk : U < k_bullet) :
    (∑ k' ∈ Finset.Icc L U,
        (1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ))) =
      (ghostIntervalWeight p ((k_bullet : ℤ) - (U : ℤ)) ((k_bullet : ℤ) - (L : ℤ)) : ℝ) := by
  by_cases hLU : L ≤ U
  · have hnat : ∑ x ∈ Finset.Icc (k_bullet - U) (k_bullet - L), (1 + x.factorization p) =
        ((k_bullet - L) - (k_bullet - U) + 1) +
          (ghostPadicFactorialVal p (k_bullet - L) -
            ghostPadicFactorialVal p ((k_bullet - U) - 1)) := by
      have ha : 1 ≤ k_bullet - U := by omega
      have hab : k_bullet - U ≤ k_bullet - L := by omega
      have hunion : Finset.Icc 1 (k_bullet - L) =
          Finset.Icc 1 ((k_bullet - U) - 1) ∪ Finset.Icc (k_bullet - U) (k_bullet - L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 ((k_bullet - U) - 1))
          (Finset.Icc (k_bullet - U) (k_bullet - L)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hsum : ghostPadicFactorialVal p (k_bullet - L) =
          ghostPadicFactorialVal p ((k_bullet - U) - 1) +
            ∑ x ∈ Finset.Icc (k_bullet - U) (k_bullet - L), x.factorization p := by
        rw [ghostPadicFactorialVal_eq_sum_Icc, ghostPadicFactorialVal_eq_sum_Icc,
          hunion, Finset.sum_union hdisj]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
    have hbij : ∑ k' ∈ Finset.Icc L U,
        (1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ)) =
        ((∑ x ∈ Finset.Icc (k_bullet - U) (k_bullet - L), (1 + x.factorization p) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_nbij (fun k' ↦ k_bullet - k')
        (fun k' hk' ↦ by simp only [Finset.mem_Icc] at hk' ⊢; omega)
        (fun k1 hk1 k2 hk2 h ↦ by
          have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk1)
          have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk2)
          dsimp only at h; omega)
        (fun x hx ↦ by
          have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
          exact ⟨k_bullet - x, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩)
        (fun k' hk' ↦ by
          simp only [Finset.mem_Icc] at hk'
          have habs : Int.natAbs ((k_bullet : ℤ) - (k' : ℤ)) = k_bullet - k' := by omega
          rw [habs]; push_cast; rfl)
    rw [hbij, hnat, ghostIntervalWeight_eq_of_le p (by omega)]
    have hmono := ghostPadicFactorialVal_mono p (show (k_bullet - U) - 1 ≤ k_bullet - L by omega)
    have hto1 : ((k_bullet : ℤ) - (L : ℤ)).toNat = k_bullet - L := by omega
    have hto2 : ((k_bullet : ℤ) - (U : ℤ) - 1).toNat = (k_bullet - U) - 1 := by omega
    rw [hto1, hto2]
    have hz : ((((k_bullet - L) - (k_bullet - U) + 1) +
        (ghostPadicFactorialVal p (k_bullet - L) -
          ghostPadicFactorialVal p ((k_bullet - U) - 1)) : ℕ) : ℤ) =
        ((k_bullet : ℤ) - (L : ℤ) - ((k_bullet : ℤ) - (U : ℤ)) + 1) +
          ((ghostPadicFactorialVal p (k_bullet - L) : ℤ) -
            (ghostPadicFactorialVal p ((k_bullet - U) - 1) : ℤ)) := by omega
    exact_mod_cast hz
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      ghostIntervalWeight_eq_zero_of_lt p (by omega), Int.cast_zero]

/-- Unramified single-step asymptotic for `5 ≤ p`: for `0 ≤ n < d_k^ur`, the punctured valuation
increment `H (n + 1) - H n` equals `((p - 1) / 2) * n` up to `2 * Nat.log p k_bullet + 4 * p + 12`.
-/
theorem ghostHatVal_unramified_step_asymptotic {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet n : ℕ}
    (hn : (n : ℤ) < unramifiedClassicalRank p a s k_bullet) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    |(ghostHatVal p a s {k_bullet} k₀ (n + 1) - ghostHatVal p a s {k_bullet} k₀ n) -
        ((p : ℝ) - 1) / 2 * (n : ℝ)| ≤ 2 * (Nat.log p k_bullet : ℝ) + 4 * (p : ℝ) + 12 := by
  intro k₀
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have ⟨hdt1, ht1_u, ht13, ht21, ht2_u⟩ := urShift_bounds_five hp ha1 ha2 hs
  have hstep := ghostHatVal_congruent_succ_sub_eq hp ha1 ha2 hs k_bullet n
  dsimp only at hstep
  set Ip : Finset ℕ := (Finset.range (ghostSupportBound p (n + 1))).filter fun k' ↦
    k' ≠ k_bullet ∧ unramifiedClassicalRank p a s k' ≤ (n : ℤ) ∧
      (n : ℤ) + deltaShift p a s ≤ (k' : ℤ)
  set Im : Finset ℕ := (Finset.range (ghostSupportBound p (n + 1))).filter fun k' ↦
    k' ≠ k_bullet ∧ (k' : ℤ) < (n : ℤ) + deltaShift p a s ∧
      (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'
  -- Every k' with d_ur(k') ≤ n satisfies k' < k_bullet (by monotonicity of d_ur) and k' < B(n+1).
  have hk'_lt_kb : ∀ k' : ℕ, unramifiedClassicalRank p a s k' ≤ (n : ℤ) → k' < k_bullet := by
    intro k' hk'; by_contra hge; push Not at hge
    have := unramifiedClassicalRank_mono_five (p := p) (a := a) (s := s) k_bullet k' hge; omega
  have hk'_lt_B : ∀ k' : ℕ, unramifiedClassicalRank p a s k' ≤ (n : ℤ) →
      k' < ghostSupportBound p (n + 1) := by
    intro k' hk'
    have ⟨_, hlin⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs k'
    rw [ghostSupportBound_eq]; nlinarith
  -- Find the maximal k' with d_ur(k') ≤ n. Since d_ur(0) ≤ 2 and d_ur(k_bullet) > n,
  -- if Ip is nonempty, U₁ = max(Ip), else L₁ > U₁.
  set L₁ : ℕ := ((n : ℤ) + deltaShift p a s).toNat
  have hL₁_eq : (L₁ : ℤ) = (n : ℤ) + deltaShift p a s := Int.toNat_of_nonneg (by omega)
  have hk_exists : ∃ k : ℕ, (n : ℤ) < unramifiedClassicalRank p a s k := ⟨k_bullet, hn⟩
  set K_hi : ℕ := Nat.find hk_exists
  have hKhi_gt : (n : ℤ) < unramifiedClassicalRank p a s K_hi := Nat.find_spec hk_exists
  have hKhi_le : K_hi ≤ k_bullet := Nat.find_min' hk_exists hn
  by_cases hKhi0 : K_hi = 0
  · rw [hKhi0] at hKhi_gt
    have hd0_le : unramifiedClassicalRank p a s 0 ≤ 1 - deltaShift p a s := by
      rw [unramifiedClassicalRank_eq]; simp only [Nat.cast_zero, zero_sub]
      have hQ : (0 : ℤ) < (p : ℤ) + 1 := by omega
      have h1 : -urShift1 p a s / ((p : ℤ) + 1) ≤ -deltaShift p a s := by
        have hlt : -urShift1 p a s < (-deltaShift p a s + 1) * ((p : ℤ) + 1) := by
          by_cases hδ : deltaShift p a s = 0
          · rw [hδ] at *; omega
          · have hδ1 : deltaShift p a s = 1 := by omega
            rw [hδ1] at *; omega
        have := Int.ediv_lt_of_lt_mul hQ hlt; omega
      have h2 : -urShift2 p a s / ((p : ℤ) + 1) ≤ -1 := by
        have := Int.ediv_lt_of_lt_mul hQ (show -urShift2 p a s < 0 * ((p : ℤ) + 1) by omega)
        omega
      omega
    have hn0 : n = 0 := by omega
    have hdelta0 : deltaShift p a s = 0 := by omega
    have hIp_e : Ip = ∅ := by
      ext k'; simp only [Ip, Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨_, _, h, _⟩
      have := unramifiedClassicalRank_mono_five (p := p) (a := a) (s := s) 0 k' (Nat.zero_le k')
      omega
    have hIm_e : Im = ∅ := by
      ext k'; simp only [Im, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [hstep, hIp_e, hIm_e, Finset.sum_empty, hn0]
    simp only [sub_self, CharP.cast_eq_zero, mul_zero, abs_zero]
    positivity
  have hKhi_pos : 0 < K_hi := Nat.pos_of_ne_zero hKhi0
  set U₁ : ℕ := K_hi - 1
  have hU₁_lt : U₁ < k_bullet := by omega
  have hU₁_ur : unramifiedClassicalRank p a s U₁ ≤ (n : ℤ) := by
    by_contra hgt; push Not at hgt
    exact Nat.find_min hk_exists (show U₁ < K_hi by omega) hgt
  have hIp_eq : Ip = Finset.Icc L₁ U₁ := by
    ext k'; simp only [Ip, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨_, _, hur, hlo⟩
      have hlt : k' < K_hi := by
        by_contra hge; push Not at hge
        have := unramifiedClassicalRank_mono_five (p := p) (a := a) (s := s) K_hi k' hge; omega
      omega
    · rintro ⟨h1, h2⟩
      have hur : unramifiedClassicalRank p a s k' ≤ (n : ℤ) :=
        (unramifiedClassicalRank_mono_five k' U₁ h2).trans hU₁_ur
      exact ⟨hk'_lt_B k' hur, (hk'_lt_kb k' hur).ne, hur, by omega⟩
  -- For Im: strict monotonicity of f(k') = 2k' + 2 - 2δ - d_ur(k') gives Im = Icc L₂ U₂.
  have him_ex : ∃ k : ℕ, (n : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k := by
    refine ⟨k_bullet, ?_⟩
    have hnew := newClassicalRank_nonneg hp ha1 ha2 hs k_bullet
    rw [newClassicalRank_eq] at hnew; omega
  set L₂ : ℕ := Nat.find him_ex
  have hL₂_gt : (n : ℤ) < 2 * (L₂ : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s L₂ := Nat.find_spec him_ex
  have hL₂_le : L₂ ≤ k_bullet := Nat.find_min' him_ex (by
    have hnew := newClassicalRank_nonneg hp ha1 ha2 hs k_bullet
    rw [newClassicalRank_eq] at hnew; omega)
  have hL₁_le_kb : L₁ ≤ k_bullet := by
    have hnew := newClassicalRank_nonneg hp ha1 ha2 hs k_bullet
    rw [newClassicalRank_eq] at hnew; omega
  -- Evaluate sums on Ip and Im via ghostIntervalWeight.
  have hsum_Ip : (∑ k' ∈ Ip,
      (1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ))) =
      (ghostIntervalWeight p ((k_bullet : ℤ) - (U₁ : ℤ)) ((k_bullet : ℤ) - (L₁ : ℤ)) : ℝ) := by
    rw [hIp_eq]; exact sum_Icc_sub_eq_intervalWeight k_bullet hU₁_lt
  have hsum_Im : (∑ k' ∈ Im,
      (1 + ((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p : ℝ))) =
      (ghostIntervalWeight p ((k_bullet : ℤ) - ((L₁ : ℤ) - 1))
        ((k_bullet : ℤ) - (L₂ : ℤ)) : ℝ) := by
    by_cases hL₁0 : L₁ = 0
    · have hIm_empty : Im = ∅ := by
        ext k'; simp only [Im, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      rw [hIm_empty, Finset.sum_empty, ghostIntervalWeight_eq_zero_of_lt p (by omega),
        Int.cast_zero]
    · set U₂ : ℕ := L₁ - 1
      have hU₂_lt : U₂ < k_bullet := by omega
      have hIm_eq : Im = Finset.Icc L₂ U₂ := by
        ext k'; simp only [Im, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨_, _, hlt, hgt⟩; exact ⟨Nat.find_min' him_ex hgt, by omega⟩
        · rintro ⟨h1, h2⟩
          have hgt : (n : ℤ) < 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k' :=
            lt_of_lt_of_le hL₂_gt ((iwahoriMinusUr_strictMono hp ha1 ha2 hs).monotone h1)
          have hB : k' < ghostSupportBound p (n + 1) := by
            have hk'le : k' ≤ n := by omega
            rw [ghostSupportBound_eq]; nlinarith
          exact ⟨hB, by omega, by omega, hgt⟩
      rw [hIm_eq, sum_Icc_sub_eq_intervalWeight k_bullet hU₂_lt]
      congr 2
      exact_mod_cast (by omega : (k_bullet : ℤ) - (U₂ : ℤ) = (k_bullet : ℤ) - ((L₁ : ℤ) - 1))
  -- Apply Legendre interval-weight asymptotics to both terms.
  have hW1 := ghostIntervalWeight_asymptotic (p := p) (A := (k_bullet : ℤ) - (U₁ : ℤ))
    (B := (k_bullet : ℤ) - (L₁ : ℤ)) (M := k_bullet) (by omega) (by omega)
  have hW2 := ghostIntervalWeight_asymptotic (p := p) (A := (k_bullet : ℤ) - ((L₁ : ℤ) - 1))
    (B := (k_bullet : ℤ) - (L₂ : ℤ)) (M := k_bullet) (by omega) (by omega)
  -- Linear bounds on U₁ and L₂.
  have hp1_nn : (0 : ℤ) ≤ (p : ℤ) + 1 := by omega
  have hdp0 : 0 ≤ ((p : ℤ) + 1) * deltaShift p a s := mul_nonneg hp1_nn hd0
  have hdp1 : ((p : ℤ) + 1) * deltaShift p a s ≤ (p : ℤ) + 1 := by
    simpa using mul_le_mul_of_nonneg_left hd1 hp1_nn
  have hU₁_bounds : ((p : ℤ) + 1) * (n : ℤ) - ((p : ℤ) + 3) ≤ 2 * (U₁ : ℤ) ∧
      2 * (U₁ : ℤ) ≤ ((p : ℤ) + 1) * (n : ℤ) + 3 * (p : ℤ) + 1 := by
    have ⟨_, hhi⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs U₁
    have ⟨hlo, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs K_hi
    have hK_eq : (K_hi : ℤ) = (U₁ : ℤ) + 1 := by omega
    have hlo' := mul_le_mul_of_nonneg_left
      (show (n : ℤ) - 1 ≤ unramifiedClassicalRank p a s K_hi - 2 by omega) hp1_nn
    have hhi' := mul_le_mul_of_nonneg_left
      (show unramifiedClassicalRank p a s U₁ ≤ (n : ℤ) by omega) hp1_nn
    have hex1 : ((p : ℤ) + 1) * ((n : ℤ) - 1) =
        ((p : ℤ) + 1) * (n : ℤ) - ((p : ℤ) + 1) := by ring
    constructor <;> linarith
  have hL₂_bounds : ((p : ℤ) + 1) * (n : ℤ) - 3 * (p : ℤ) - 2 ≤ 2 * (p : ℤ) * (L₂ : ℤ) ∧
      2 * (p : ℤ) * (L₂ : ℤ) ≤ ((p : ℤ) + 1) * (n : ℤ) + 4 * (p : ℤ) + 2 := by
    have ⟨_, hhi2⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs L₂
    have hlow : ((p : ℤ) + 1) * (n : ℤ) - 3 * (p : ℤ) - 2 ≤ 2 * (p : ℤ) * (L₂ : ℤ) := by
      have hm := mul_le_mul_of_nonneg_left
        (show unramifiedClassicalRank p a s L₂ ≤
          2 * (L₂ : ℤ) + 1 - 2 * deltaShift p a s - (n : ℤ) by omega) hp1_nn
      have hex : ((p : ℤ) + 1) * (2 * (L₂ : ℤ) + 1 - 2 * deltaShift p a s - (n : ℤ)) =
          2 * (p : ℤ) * (L₂ : ℤ) + 2 * (L₂ : ℤ) + ((p : ℤ) + 1) -
            2 * (((p : ℤ) + 1) * deltaShift p a s) - ((p : ℤ) + 1) * (n : ℤ) := by ring
      linarith
    have hupp : 2 * (p : ℤ) * (L₂ : ℤ) ≤ ((p : ℤ) + 1) * (n : ℤ) + 4 * (p : ℤ) + 2 := by
      by_cases hL₂0 : L₂ = 0
      · rw [hL₂0]; simp only [CharP.cast_eq_zero, mul_zero]
        have : (0 : ℤ) ≤ ((p : ℤ) + 1) * (n : ℤ) := mul_nonneg hp1_nn (Int.natCast_nonneg n)
        linarith
      · have hprev : 2 * ((L₂ - 1 : ℕ) : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s (L₂ - 1) ≤ (n : ℤ) := by
          by_contra hgt; push Not at hgt
          exact Nat.find_min him_ex (show L₂ - 1 < L₂ by omega) hgt
        have ⟨hlo_p, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs (L₂ - 1)
        have hsub : ((L₂ - 1 : ℕ) : ℤ) = (L₂ : ℤ) - 1 := by omega
        rw [hsub] at hlo_p
        have hm := mul_le_mul_of_nonneg_left
          (show 2 * (L₂ : ℤ) - 2 * deltaShift p a s - (n : ℤ) - 2 ≤
            unramifiedClassicalRank p a s (L₂ - 1) - 2 by omega) hp1_nn
        have hex : ((p : ℤ) + 1) * (2 * (L₂ : ℤ) - 2 * deltaShift p a s - (n : ℤ) - 2) =
            2 * (p : ℤ) * (L₂ : ℤ) + 2 * (L₂ : ℤ) - 2 * (((p : ℤ) + 1) * deltaShift p a s) -
              ((p : ℤ) + 1) * (n : ℤ) - 2 * ((p : ℤ) + 1) := by ring
        linarith
    exact ⟨hlow, hupp⟩
  -- Combine lengths max 0 (U₁ - L₁ + 1) and max 0 (L₁ - L₂).
  set len1 : ℝ := max 0 (((k_bullet : ℤ) - (L₁ : ℤ)) - ((k_bullet : ℤ) - (U₁ : ℤ)) + 1 : ℝ)
  set len2 : ℝ := max 0 (((k_bullet : ℤ) - (L₂ : ℤ)) - ((k_bullet : ℤ) - ((L₁ : ℤ) - 1)) + 1 : ℝ)
  have hlen1_eq : len1 = max 0 ((U₁ : ℝ) - (L₁ : ℝ) + 1) := by
    dsimp [len1]; congr 1; push_cast; ring
  have hlen2_eq : len2 = max 0 ((L₁ : ℝ) - (L₂ : ℝ)) := by dsimp [len2]; congr 1; push_cast; ring
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlen1_err : |len1 - ((p : ℝ) - 1) / 2 * (n : ℝ)| ≤ (3 * (p : ℝ) + 5) / 2 := by
    rw [hlen1_eq]
    have hU1_lo : ((p : ℝ) + 1) * (n : ℝ) - ((p : ℝ) + 3) ≤ 2 * (U₁ : ℝ) := by
      exact_mod_cast hU₁_bounds.1
    have hU1_hi : 2 * (U₁ : ℝ) ≤ ((p : ℝ) + 1) * (n : ℝ) + 3 * (p : ℝ) + 1 := by
      exact_mod_cast hU₁_bounds.2
    have hL1_r : (L₁ : ℝ) = (n : ℝ) + (deltaShift p a s : ℝ) := by exact_mod_cast hL₁_eq
    have hd0_r : (0 : ℝ) ≤ (deltaShift p a s : ℝ) := by exact_mod_cast hd0
    have hd1_r : (deltaShift p a s : ℝ) ≤ 1 := by exact_mod_cast hd1
    have hraw_lo : ((p : ℝ) - 1) / 2 * (n : ℝ) - ((p : ℝ) + 3) / 2 ≤ (U₁ : ℝ) - (L₁ : ℝ) + 1 := by
      linarith
    have hraw_hi : (U₁ : ℝ) - (L₁ : ℝ) + 1 ≤
        ((p : ℝ) - 1) / 2 * (n : ℝ) + (3 * (p : ℝ) + 3) / 2 := by
      linarith
    have hm1 : (U₁ : ℝ) - (L₁ : ℝ) + 1 ≤ max 0 ((U₁ : ℝ) - (L₁ : ℝ) + 1) := le_max_right _ _
    have hm2 : max 0 ((U₁ : ℝ) - (L₁ : ℝ) + 1) ≤
        ((p : ℝ) - 1) / 2 * (n : ℝ) + (3 * (p : ℝ) + 5) / 2 :=
      max_le (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hlen2_err : |len2 - ((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ)| ≤ 4 := by
    rw [hlen2_eq]
    have hL2_lo : ((p : ℝ) + 1) * (n : ℝ) - 3 * (p : ℝ) - 2 ≤ 2 * (p : ℝ) * (L₂ : ℝ) := by
      exact_mod_cast hL₂_bounds.1
    have hL2_hi : 2 * (p : ℝ) * (L₂ : ℝ) ≤ ((p : ℝ) + 1) * (n : ℝ) + 4 * (p : ℝ) + 2 := by
      exact_mod_cast hL₂_bounds.2
    have hL1_r : (L₁ : ℝ) = (n : ℝ) + (deltaShift p a s : ℝ) := by exact_mod_cast hL₁_eq
    have hd0_r : (0 : ℝ) ≤ (deltaShift p a s : ℝ) := by exact_mod_cast hd0
    have hd1_r : (deltaShift p a s : ℝ) ≤ 1 := by exact_mod_cast hd1
    have hL1_p : 2 * (p : ℝ) * (L₁ : ℝ) =
        2 * (p : ℝ) * (n : ℝ) + 2 * (p : ℝ) * (deltaShift p a s : ℝ) := by rw [hL1_r]; ring
    have hd_p0 : 0 ≤ 2 * (p : ℝ) * (deltaShift p a s : ℝ) := by positivity
    have hd_p1 : 2 * (p : ℝ) * (deltaShift p a s : ℝ) ≤ 2 * (p : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hd1_r (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))
    have hmul : ∀ u v : ℝ, (2 * (p : ℝ)) * u ≤ (2 * (p : ℝ)) * v → u ≤ v := fun u v h ↦
      le_of_mul_le_mul_left h (by positivity)
    have hkey : (2 * (p : ℝ)) * (((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ)) =
        ((p : ℝ) - 1) * (n : ℝ) := by field_simp [hp_pos.ne']
    have hraw_lo : ((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ) - 4 ≤ (L₁ : ℝ) - (L₂ : ℝ) :=
      hmul _ _ (by rw [mul_sub, hkey, mul_sub]; linarith)
    have hraw_hi : (L₁ : ℝ) - (L₂ : ℝ) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ) + 4 :=
      hmul _ _ (by rw [mul_sub, mul_add, hkey]; linarith)
    have hm1 : (L₁ : ℝ) - (L₂ : ℝ) ≤ max 0 ((L₁ : ℝ) - (L₂ : ℝ)) := le_max_right _ _
    have hm2 : max 0 ((L₁ : ℝ) - (L₂ : ℝ)) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ) + 4 :=
      max_le (by positivity) hraw_hi
    rw [abs_le]; constructor <;> linarith
  have hmain : ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / 2 * (n : ℝ)) -
      ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ)) =
      ((p : ℝ) - 1) / 2 * (n : ℝ) := by
    field_simp [hp1_pos.ne', hp_pos.ne']
  have hrat_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ hp1_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hrat_nn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := by positivity
  rw [hstep, hsum_Ip, hsum_Im]
  have h1 := abs_le.mp hW1; have h2 := abs_le.mp hW2
  have h3 := abs_le.mp hlen1_err; have h4 := abs_le.mp hlen2_err
  have h3' := mul_le_mul_of_nonneg_left h3.2 hrat_nn
  have h3'' := mul_le_mul_of_nonneg_left h3.1 hrat_nn
  have h4' := mul_le_mul_of_nonneg_left h4.2 hrat_nn
  have h4'' := mul_le_mul_of_nonneg_left h4.1 hrat_nn
  have hb1 : (p : ℝ) / ((p : ℝ) - 1) * ((3 * (p : ℝ) + 5) / 2) ≤ 5 / 4 * ((3 * (p : ℝ) + 5) / 2) :=
    mul_le_mul_of_nonneg_right hrat_le (by positivity)
  have hb2 : (p : ℝ) / ((p : ℝ) - 1) * 4 ≤ 5 / 4 * 4 :=
    mul_le_mul_of_nonneg_right hrat_le (by norm_num)
  have h1' : -((Nat.log p k_bullet : ℝ) + 1) ≤
      (ghostIntervalWeight p ((k_bullet : ℤ) - (U₁ : ℤ)) ((k_bullet : ℤ) - (L₁ : ℤ)) : ℝ) -
        (p : ℝ) / ((p : ℝ) - 1) * len1 ∧
      (ghostIntervalWeight p ((k_bullet : ℤ) - (U₁ : ℤ)) ((k_bullet : ℤ) - (L₁ : ℤ)) : ℝ) -
        (p : ℝ) / ((p : ℝ) - 1) * len1 ≤ (Nat.log p k_bullet : ℝ) + 1 := by
    dsimp [len1]; push_cast at h1 ⊢; exact h1
  have h2' : -((Nat.log p k_bullet : ℝ) + 1) ≤
      (ghostIntervalWeight p ((k_bullet : ℤ) - ((L₁ : ℤ) - 1)) ((k_bullet : ℤ) - (L₂ : ℤ)) : ℝ) -
        (p : ℝ) / ((p : ℝ) - 1) * len2 ∧
      (ghostIntervalWeight p ((k_bullet : ℤ) - ((L₁ : ℤ) - 1)) ((k_bullet : ℤ) - (L₂ : ℤ)) : ℝ) -
        (p : ℝ) / ((p : ℝ) - 1) * len2 ≤ (Nat.log p k_bullet : ℝ) + 1 := by
    dsimp [len2]; push_cast at h2 ⊢; exact h2
  rw [abs_le]; constructor <;> linarith

/-! ### 3. Large-weight congruent supporting lines for `5 ≤ p` -/

/-- Punctured Atkin–Lehner duality across the newform range `[d_ur, d - d_ur]` for `5 ≤ p`. -/
theorem ghostHatVal_punctured_duality_five {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    ghostHatVal p a s {k_bullet} k₀ (d - d_ur) - ghostHatVal p a s {k_bullet} k₀ d_ur =
      (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * (((k₀ : ℝ) - 2) / 2) := by
  intro k₀ d_ur d
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k_bullet
  have hnew_nn := newClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hnew_eq := newClassicalRank_eq p a s k_bullet
  have hdur_c : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg hdur_nn
  have hd_c : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by dsimp [d]; omega
  set L : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have h2L : 2 * L = d - 2 * d_ur := by dsimp [L]; omega
  let H := ghostHatVal p a s {k_bullet} k₀
  have hind : ∀ t ≤ L, H (d - d_ur - (L - t)) - H (d_ur + (L - t)) = ((k₀ : ℝ) - 2) * (t : ℝ) := by
    intro t; induction t with
    | zero =>
      intro _; rw [show d - d_ur - (L - 0) = d_ur + (L - 0) by omega]; simp
    | succ t ih =>
      intro ht
      set n := d_ur + (L - (t + 1))
      have hst := ghostHatVal_punctured_al_step_of_five_le hp ha1 ha2 hs (k_bullet := k_bullet)
        (n := n) (by dsimp [n]; omega) (by dsimp [n]; omega)
      change (H (n + 1) - H n) + (H (d - n) - H (d - 1 - n)) = (k₀ : ℝ) - 2 at hst
      have h1 : n + 1 = d_ur + (L - t) := by dsimp [n]; omega
      have h2 : d - n = d - d_ur - (L - (t + 1)) := by dsimp [n]; omega
      have h3 : d - 1 - n = d - d_ur - (L - t) := by dsimp [n]; omega
      rw [h1, h2, h3] at hst; have := ih (by omega); push_cast; linarith
  have hres := hind L le_rfl; rw [Nat.sub_self, Nat.sub_zero, Nat.add_zero] at hres
  have hdiff : ((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ) = 2 * (L : ℝ) := by
    have hz : ((d - d_ur : ℕ) : ℤ) - (d_ur : ℤ) = 2 * (L : ℤ) := by omega
    exact_mod_cast hz
  rw [hres, hdiff]; ring

/-- Elementary inequality `4 * Nat.log p n ≤ n` for `5 ≤ p`. -/
theorem four_mul_log_le {p n : ℕ} (hp : 5 ≤ p) : 4 * Nat.log p n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpow : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn
    have hind : ∀ e : ℕ, 4 * e ≤ p ^ e := fun e ↦ by
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ]
        by_cases he : e = 0
        · subst he; simp; omega
        · have : 4 ≤ p ^ e := le_trans (by omega) ih
          nlinarith
    exact le_trans (hind (Nat.log p n)) hpow

private lemma isConvexSeq_affine (a b : ℝ) :
    TauCeti.IsConvexSeq (fun n : ℕ ↦ WithTop.some (a + b * (n : ℝ))) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le]
  refine ⟨by rw [show {n : ℕ | WithTop.some (a + b * (n : ℝ)) ≠ ⊤} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top]; exact Set.ordConnected_univ,
    fun n _ _ ↦ by
      change 2 * (a + b * ((n + 1 : ℕ) : ℝ)) ≤ (a + b * (n : ℝ)) + (a + b * ((n + 2 : ℕ) : ℝ))
      push_cast; linarith⟩

private lemma isConvexSeq_add_affine {h : ℕ → WithTop ℝ} (hh : TauCeti.IsConvexSeq h) (α β : ℝ) :
    TauCeti.IsConvexSeq (fun n ↦ h n + WithTop.some (α + β * (n : ℝ))) := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le] at hh ⊢
  have hne : ∀ n, h n + WithTop.some (α + β * (n : ℝ)) ≠ ⊤ ↔ h n ≠ ⊤ := fun n ↦ by
    cases h n with
    | top => simp
    | coe r => exact iff_of_true WithTop.coe_ne_top WithTop.coe_ne_top
  refine ⟨by convert hh.1 using 1; ext n; exact hne n, fun n hn0 hn2 ↦ ?_⟩
  rw [hne] at hn0 hn2; have hn1 : h (n + 1) ≠ ⊤ := hh.1.out hn0 hn2 ⟨by omega, by omega⟩
  have hun : ∀ m, h m ≠ ⊤ → (h m + WithTop.some (α + β * (m : ℝ))).untop₀ =
      (h m).untop₀ + (α + β * (m : ℝ)) := fun m hm ↦ by
    cases hm_eq : h m with
    | top => exact (hm hm_eq).elim
    | coe r => rfl
  rw [hun n hn0, hun (n + 1) hn1, hun (n + 2) hn2]; have := hh.2 n hn0 hn2; push_cast; linarith

/-- Adding an affine function commutes with `TauCeti.lowerConvexEnvelope`. -/
theorem lce_add_affine {A : ℕ → WithTop ℝ} (hA : TauCeti.IsAdmissible A) (α β : ℝ) :
    TauCeti.lowerConvexEnvelope (fun n ↦ A n + WithTop.some (α + β * (n : ℝ))) =
      fun n ↦ TauCeti.lowerConvexEnvelope A n + WithTop.some (α + β * (n : ℝ)) := by
  let B : ℕ → WithTop ℝ := fun n ↦ A n + WithTop.some (α + β * (n : ℝ))
  have hadd : ∀ x y : ℝ, WithTop.some x + WithTop.some y = WithTop.some (x + y) := fun _ _ ↦ rfl
  have hB : TauCeti.IsAdmissible B := by
    rw [TauCeti.isAdmissible_iff] at hA ⊢; obtain ⟨c, m, hcm⟩ := hA
    refine ⟨c + α, m + β, fun n ↦ ?_⟩
    change WithTop.some (c + α + (m + β) * (n : ℝ)) ≤ A n + WithTop.some (α + β * (n : ℝ))
    rw [show c + α + (m + β) * (n : ℝ) = c + m * (n : ℝ) + (α + β * (n : ℝ)) by ring, ← hadd]
    exact add_le_add (hcm n) le_rfl
  have hle1 : (fun n ↦ TauCeti.lowerConvexEnvelope A n + WithTop.some (α + β * (n : ℝ))) ≤
      TauCeti.lowerConvexEnvelope B := TauCeti.le_lowerConvexEnvelope
    (isConvexSeq_add_affine (TauCeti.isConvexSeq_lowerConvexEnvelope A) α β)
    fun n ↦ add_le_add (TauCeti.lowerConvexEnvelope_le hA n) le_rfl
  have hle2' : (fun n ↦ TauCeti.lowerConvexEnvelope B n + WithTop.some (-α + (-β) * (n : ℝ))) ≤
      TauCeti.lowerConvexEnvelope A := TauCeti.le_lowerConvexEnvelope
    (isConvexSeq_add_affine (TauCeti.isConvexSeq_lowerConvexEnvelope B) (-α) (-β)) fun n ↦ by
      have h1 := add_le_add (TauCeti.lowerConvexEnvelope_le hB n)
        (le_rfl : WithTop.some (-α + (-β) * (n : ℝ)) ≤ _)
      change _ ≤ A n + WithTop.some (α + β * (n : ℝ)) + WithTop.some (-α + (-β) * (n : ℝ)) at h1
      rw [add_assoc, hadd, show α + β * (n : ℝ) + (-α + (-β) * (n : ℝ)) = 0 by ring] at h1
      exact h1.trans_eq (add_zero _)
  ext n; refine le_antisymm ?_ (hle1 n)
  have h2 := add_le_add (hle2' n) (le_rfl : WithTop.some (α + β * (n : ℝ)) ≤ _)
  rw [add_assoc, hadd, show -α + (-β) * (n : ℝ) + (α + β * (n : ℝ)) = 0 by ring] at h2
  exact (add_zero _).symm.trans_le h2

/-- A supporting line at `d` lets `TauCeti.lowerConvexEnvelope` be truncated at `d`. -/
theorem lce_truncate_of_supporting_line {v : ℕ → WithTop ℝ} {d : ℕ} {vd c : ℝ}
    (hv0 : v 0 ≠ ⊤) (hvd : v d = WithTop.some vd)
    (hsupp : ∀ n : ℕ, WithTop.some (vd + ((n : ℝ) - (d : ℝ)) * c) ≤ v n) :
    ∀ n ≤ d, TauCeti.lowerConvexEnvelope v n =
      TauCeti.lowerConvexEnvelope (fun m ↦ if m ≤ d then v m else ⊤) n := by
  let trunc : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then v m else ⊤
  let L : ℕ → WithTop ℝ := fun m ↦ WithTop.some (vd - (d : ℝ) * c + c * (m : ℝ))
  have hL_eq : ∀ m : ℕ, L m = WithTop.some (vd + ((m : ℝ) - (d : ℝ)) * c) := fun m ↦
    congrArg WithTop.some (by ring)
  have hv_adm : TauCeti.IsAdmissible v :=
    TauCeti.isAdmissible_iff.mpr ⟨vd - (d : ℝ) * c, c, fun n ↦ (hL_eq n).trans_le (hsupp n)⟩
  have htr_adm : TauCeti.IsAdmissible trunc :=
    TauCeti.isAdmissible_of_forall_gt (p := d) fun m hm ↦ by dsimp [trunc]; simp [not_le.mpr hm]
  have hle1 : TauCeti.lowerConvexEnvelope v ≤ TauCeti.lowerConvexEnvelope trunc :=
    TauCeti.lowerConvexEnvelope_mono hv_adm fun m ↦ by dsimp [trunc]; split_ifs <;> simp
  have hL_le_lce : L ≤ TauCeti.lowerConvexEnvelope trunc :=
    TauCeti.le_lowerConvexEnvelope (isConvexSeq_affine (vd - (d : ℝ) * c) c) fun m ↦ by
      change L m ≤ if m ≤ d then v m else ⊤
      split_ifs <;> [exact (hL_eq m).trans_le (hsupp m); exact le_top]
  have hlce_d : TauCeti.lowerConvexEnvelope trunc d = WithTop.some vd := by
    rw [TauCeti.lowerConvexEnvelope_eq_of_forall_gt (a := trunc) (p := d)
      fun m hm ↦ by dsimp [trunc]; simp [not_le.mpr hm]]; dsimp [trunc]; simp [hvd]
  have hlce_ne : ∀ m ≤ d, TauCeti.lowerConvexEnvelope trunc m ≠ ⊤ := fun m hm ↦
    (TauCeti.lowerConvexEnvelope_ne_top_iff htr_adm).mpr
      ⟨0, Nat.zero_le m, d, hm, by dsimp [trunc]; simp [hv0], by dsimp [trunc]; simp [hvd]⟩
  let g : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then TauCeti.lowerConvexEnvelope trunc m else L m
  have hg_ne : ∀ m, g m ≠ ⊤ := fun m ↦ by
    dsimp [g]; split_ifs with hm <;> [exact hlce_ne m hm; exact WithTop.coe_ne_top]
  have hg_conv : TauCeti.IsConvexSeq g := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    refine ⟨(by rw [show {n : ℕ | g n ≠ ⊤} = Set.univ from Set.eq_univ_of_forall hg_ne]
                exact Set.ordConnected_univ), fun n _ _ ↦ ?_⟩
    by_cases h1 : n + 2 ≤ d
    · dsimp [g]; simp only [show n ≤ d by omega, show n + 1 ≤ d by omega, h1, ↓reduceIte]
      exact (TauCeti.isConvexSeq_iff_two_mul_le.mp
        (TauCeti.isConvexSeq_lowerConvexEnvelope trunc)).2 n (hlce_ne n (by omega))
        (hlce_ne (n + 2) h1)
    · by_cases h2 : d ≤ n
      · dsimp [g]; simp only [show ¬ n + 1 ≤ d by omega, show ¬ n + 2 ≤ d by omega, ↓reduceIte]
        by_cases hdn : n = d
        · rw [hdn, ite_eq_left le_rfl, hlce_d]
          change 2 * (vd - (d : ℝ) * c + c * ((d + 1 : ℕ) : ℝ)) ≤
            vd + (vd - (d : ℝ) * c + c * ((d + 2 : ℕ) : ℝ)); push_cast; linarith
        · rw [ite_eq_right (by omega)]
          change 2 * (vd - (d : ℝ) * c + c * ((n + 1 : ℕ) : ℝ)) ≤
            (vd - (d : ℝ) * c + c * (n : ℝ)) + (vd - (d : ℝ) * c + c * ((n + 2 : ℕ) : ℝ))
          push_cast; linarith
      · have hnd : n + 1 = d := by omega
        dsimp [g]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), hnd, hlce_d]
        have hprev := hL_le_lce n
        rw [← WithTop.coe_untop₀_of_ne_top (hlce_ne n (by omega))] at hprev
        have hprev' := WithTop.coe_le_coe.mp hprev
        change 2 * vd ≤ (TauCeti.lowerConvexEnvelope trunc n).untop₀ +
          (vd - (d : ℝ) * c + c * ((n + 2 : ℕ) : ℝ))
        have hcd : c * ((n : ℝ) + 1) = c * (d : ℝ) := congrArg (c * ·) (by exact_mod_cast hnd)
        push_cast; linarith
  have hle2 := TauCeti.le_lowerConvexEnvelope hg_conv fun m ↦ by
    change (if m ≤ d then TauCeti.lowerConvexEnvelope trunc m else L m) ≤ v m
    split_ifs with hm
    · exact (TauCeti.lowerConvexEnvelope_le htr_adm m).trans (by dsimp [trunc]; simp [hm])
    · exact hL_eq m ▸ hsupp m
  intro n hn; exact le_antisymm (hle1 n) (by simpa [g, hn] using hle2 n)

/-- Reversing a sequence supported on `[0, d]` reverses its `TauCeti.lowerConvexEnvelope`. -/
theorem lce_reflect_eq {A B : ℕ → WithTop ℝ} {d : ℕ}
    (hAd : ∀ n > d, A n = ⊤) (hBd : ∀ n > d, B n = ⊤)
    (hAB : ∀ n ≤ d, A n = B (d - n)) :
    ∀ n ≤ d, TauCeti.lowerConvexEnvelope A n = TauCeti.lowerConvexEnvelope B (d - n) := by
  have hrev : ∀ {X Y : ℕ → WithTop ℝ}, (∀ n > d, X n = ⊤) → (∀ n > d, Y n = ⊤) →
      (∀ n ≤ d, X n = Y (d - n)) →
      ∀ n ≤ d, TauCeti.lowerConvexEnvelope Y (d - n) ≤ TauCeti.lowerConvexEnvelope X n := by
    intro X Y hXd hYd hXY
    have hY_adm : TauCeti.IsAdmissible Y := TauCeti.isAdmissible_of_forall_gt hYd
    let g : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then TauCeti.lowerConvexEnvelope Y (d - m) else ⊤
    have hg_conv : TauCeti.IsConvexSeq g := by
      rw [TauCeti.isConvexSeq_iff_two_mul_le]
      have hconvY := TauCeti.isConvexSeq_iff_two_mul_le.mp
        (TauCeti.isConvexSeq_lowerConvexEnvelope Y)
      refine ⟨⟨fun i hi j hj m hm ↦ ?_⟩, fun n hn0 hn2 ↦ ?_⟩
      · have hi' : i ≤ d := by by_contra h; exact hi (by dsimp [g]; simp [h])
        have hj' : j ≤ d := by by_contra h; exact hj (by dsimp [g]; simp [h])
        have hm' : m ≤ d := le_trans hm.2 hj'
        dsimp [g] at hi hj ⊢; rw [ite_eq_left hi'] at hi; rw [ite_eq_left hj'] at hj
        rw [ite_eq_left hm']
        exact hconvY.1.out hj hi ⟨Nat.sub_le_sub_left hm.2 d, Nat.sub_le_sub_left hm.1 d⟩
      · have hn2' : n + 2 ≤ d := by by_contra h; exact hn2 (by dsimp [g]; simp [h])
        have hn0' : n ≤ d := by omega
        have hn1' : n + 1 ≤ d := by omega
        dsimp [g] at hn0 hn2 ⊢
        rw [ite_eq_left hn0'] at hn0; rw [ite_eq_left hn2'] at hn2
        rw [ite_eq_left hn0', ite_eq_left hn1', ite_eq_left hn2']
        have h2 := hconvY.2 (d - (n + 2)) hn2
          (by rw [show d - (n + 2) + 2 = d - n by omega]; exact hn0)
        rw [show d - (n + 2) + 1 = d - (n + 1) by omega,
          show d - (n + 2) + 2 = d - n by omega] at h2; linarith
    have hle := TauCeti.le_lowerConvexEnvelope (a := X) hg_conv fun m ↦ by
      dsimp [g]; split_ifs with hm
      · rw [hXY m hm]; exact TauCeti.lowerConvexEnvelope_le hY_adm (d - m)
      · rw [hXd m (by omega)]
    intro n hn; simpa [g, hn] using hle n
  intro n hn
  refine le_antisymm ?_ (hrev hAd hBd hAB n hn)
  have hBA : ∀ m ≤ d, B m = A (d - m) := fun m hm ↦ by
    rw [hAB (d - m) (Nat.sub_le d m), Nat.sub_sub_self hm]
  have h1 := hrev hBd hAd hBA (d - n) (Nat.sub_le d n)
  rwa [Nat.sub_sub_self hn] at h1

/-- Rewrites `ghostNewtonPolygon` at `weightPoint p k₀` as `TauCeti.lowerConvexEnvelope`. -/
theorem ghostNewtonPolygon_at_weightPoint {p : ℕ} [Fact p.Prime] (a s : ℕ) (k₀ : ℤ) :
    ghostNewtonPolygon p a s ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p]) =
      TauCeti.lowerConvexEnvelope fun n ↦ padicNormAddVal p ℚ_[p]
        (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) := by
  rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]; congr 1; ext n
  rw [coeff_evalGhostSeries]; congr 1
  exact (Polynomial.hom_eval₂ (ghostCoeffPoly p a s n) (RingHom.id ℤ_[p])
    PadicInt.Coe.ringHom (weightPoint p k₀)).symm


end PaperLib.ModularForm.GhostSeries
