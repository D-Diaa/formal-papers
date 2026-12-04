module

public import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Bilinear Rectangle Polynomial Exponential Sum Bound

Provides the zero-$N^\varepsilon$-loss bilinear polynomial exponential sum bound
`exists_bilinear_rect_poly_bound` for Type II Vaughan sums over rectangles
`Ico M₁ (M₁ + M₀) × Ico L₁ (L₁ + L₀)` with arbitrary complex weights `a, b : ℕ → ℂ` and any
real polynomial `P : ℝ[X]` of degree at most `d` (`2 ≤ d`).

## Proof outline
1. **Cauchy--Schwarz reduction**: bounds `‖T‖ ^ 4 ≤ ‖a‖₂⁴ ‖b‖₂⁴ · E(I, J, P(mr))` where
   `E(I, J, F) = ∑ m₁, m₂ ∈ I, ‖∑ r ∈ J, e(F(m₁, r) - F(m₂, r))‖ ^ 2`.
2. **Iterated 2D Weyl differencing in `r`**: iterates the single-step energy inequality
   `E(I, J, F) ^ 2 ≤ 2 L₀ M₀² ∑ h, E(I, J(h), Δ_h F)` `d - 2` times and performs one final exact
   swap to obtain `d - 1` differences in `r`.
3. **Exact `(d - 1)`-th forward difference of `x ^ d`**: computes
   `2 * Δ_{h₁,...,h_{d-1}} (r ^ d) = d! (∏ h_j) (2r + ∑ h_j)`, where `2r + ∑ h_j ∈ [2 L₁, 2 L₂)`.
4. **1D Weyl differencing in `m` and divisor-moment Cauchy--Schwarz**: applies
   `CircleMethod.norm_sum_stdExp_pow_two_pow_le_folded` in `m`, groups frequencies by
   `u = d! (d!/2) (∏ k_i) (∏ |h_j|) (2r + ∑ h_j)` with fiber size at most `2^(d-1) τ(u)^(2d-2)`,
   and applies Cauchy--Schwarz with `sum_Icc_card_divisors_pow_le` and
   `Real.sum_Icc_linearExpBound_le`.
-/

@[expose] public section

open Finset Polynomial
open scoped fwdDiff

namespace MeasureTheory.WeylPrimeArcs

/-! ### 1. Exact `(d - 1)`-th Forward Difference of `x ^ d` -/

section FwdDiffPowers

private lemma fwdDiffList_const_mul_local {R : Type*} [CommRing R] (l : List R) (c : R)
    (f : R → R) (x : R) :
    TauCeti.fwdDiffList l (fun y ↦ c * f y) x = c * TauCeti.fwdDiffList l f x := by
  induction l generalizing x with
  | nil => simp
  | cons h₀ l ih =>
    rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_cons]
    change TauCeti.fwdDiffList l (fun y ↦ c * f y) (x + h₀) -
        TauCeti.fwdDiffList l (fun y ↦ c * f y) x =
      c * (TauCeti.fwdDiffList l f (x + h₀) - TauCeti.fwdDiffList l f x)
    rw [ih, ih, mul_sub]

private lemma fwdDiffList_finset_sum_local {R ι : Type*} [CommRing R] (l : List R) (s : Finset ι)
    (F : ι → R → R) (x : R) :
    TauCeti.fwdDiffList l (fun y ↦ ∑ j ∈ s, F j y) x =
      ∑ j ∈ s, TauCeti.fwdDiffList l (F j) x := by
  induction l generalizing x with
  | nil => simp
  | cons h₀ l ih =>
    simp_rw [TauCeti.fwdDiffList_cons]
    change TauCeti.fwdDiffList l (fun y ↦ ∑ j ∈ s, F j y) (x + h₀) -
        TauCeti.fwdDiffList l (fun y ↦ ∑ j ∈ s, F j y) x =
      ∑ j ∈ s, (TauCeti.fwdDiffList l (F j) (x + h₀) - TauCeti.fwdDiffList l (F j) x)
    rw [ih, ih, Finset.sum_sub_distrib]

private lemma fwdDiff_fwdDiffList_comm_local (h : ℝ) :
    ∀ (l : List ℝ) (f : ℝ → ℝ),
      fwdDiff h (TauCeti.fwdDiffList l f) = TauCeti.fwdDiffList l (fwdDiff h f)
  | [], _ => by simp [TauCeti.fwdDiffList_nil]
  | h' :: l, f => by
    rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_cons, ← fwdDiff_fwdDiffList_comm_local h l]
    ext x
    change (TauCeti.fwdDiffList l f (x + h + h') - TauCeti.fwdDiffList l f (x + h)) -
        (TauCeti.fwdDiffList l f (x + h') - TauCeti.fwdDiffList l f x) =
      (TauCeti.fwdDiffList l f (x + h' + h) - TauCeti.fwdDiffList l f (x + h')) -
        (TauCeti.fwdDiffList l f (x + h) - TauCeti.fwdDiffList l f x)
    rw [add_right_comm x h h']; ring

private lemma fwdDiffList_pow_lt_eq_zero :
    ∀ (l : List ℝ) (k : ℕ), k < l.length →
      ∀ x : ℝ, TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ k) x = 0
  | [], k, hk, _ => by simp at hk
  | h₀ :: l, k, hk, x => by
    simp only [List.length_cons] at hk
    have hstep : fwdDiff h₀ (fun y : ℝ ↦ y ^ k) =
        fun y : ℝ ↦ ∑ j ∈ range k, ((Nat.choose k j : ℕ) : ℝ) * h₀ ^ (k - j) * y ^ j := by
      ext y
      change (y + h₀) ^ k - y ^ k = _
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        mul_one, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [TauCeti.fwdDiffList_cons, fwdDiff_fwdDiffList_comm_local, hstep]
    rw [fwdDiffList_finset_sum_local]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [fwdDiffList_const_mul_local,
      fwdDiffList_pow_lt_eq_zero l j (by have := mem_range.mp hj; omega) x, mul_zero]

private lemma fwdDiffList_pow_eq_factorial :
    ∀ (l : List ℝ) (x : ℝ),
      TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ l.length) x = (l.length.factorial : ℝ) * l.prod := by
  intro l x
  have h := Polynomial.fwdDiffList_eval_eq_of_length_eq (P := (Polynomial.X : ℝ[X]) ^ l.length)
    (d := l.length) (l := l) rfl (Polynomial.natDegree_X_pow_le l.length) x
  simpa [Polynomial.coeff_X_pow_self] using h

private lemma two_mul_fwdDiffList_pow_succ :
    ∀ (l : List ℝ) (x : ℝ),
      2 * TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ (l.length + 1)) x =
        (((l.length + 1).factorial : ℕ) : ℝ) * l.prod * (2 * x + l.sum)
  | [], x => by simp
  | h₀ :: l, x => by
    set d : ℕ := l.length + 1
    have hstep : fwdDiff h₀ (fun y : ℝ ↦ y ^ (d + 1)) =
        fun y : ℝ ↦ ((d + 1 : ℕ) : ℝ) * h₀ * y ^ d +
          (((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * h₀ ^ 2 * y ^ (d - 1) +
            ∑ j ∈ range (d - 1),
              ((Nat.choose (d + 1) j : ℕ) : ℝ) * h₀ ^ (d + 1 - j) * y ^ j) := by
      ext y
      change (y + h₀) ^ (d + 1) - y ^ (d + 1) = _
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        mul_one, mul_one, add_sub_cancel_right]
      have hd1 : d = (d - 1) + 1 := rfl
      rw [Finset.sum_range_succ, hd1, Finset.sum_range_succ]
      have h1 : (d - 1) + 1 + 1 - ((d - 1) + 1) = 1 := by omega
      have h2 : (d - 1) + 1 + 1 - (d - 1) = 2 := by omega
      have hc1 : Nat.choose ((d - 1) + 1 + 1) ((d - 1) + 1) = (d - 1) + 1 + 1 :=
        Nat.choose_succ_self_right ((d - 1) + 1)
      rw [h1, h2, pow_one, hc1, ← hd1]
      have hsum_c : ∑ j ∈ range (d - 1),
          y ^ j * h₀ ^ (d + 1 - j) * ((Nat.choose (d + 1) j : ℕ) : ℝ) =
          ∑ j ∈ range (d - 1),
            ((Nat.choose (d + 1) j : ℕ) : ℝ) * h₀ ^ (d + 1 - j) * y ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_c]; ring
    rw [List.length_cons, TauCeti.fwdDiffList_cons, fwdDiff_fwdDiffList_comm_local]
    change 2 * TauCeti.fwdDiffList l (fwdDiff h₀ (fun y : ℝ ↦ y ^ (d + 1))) x = _
    rw [hstep]
    have hadd1 := congr_fun (TauCeti.fwdDiffList_add l
      (fun y : ℝ ↦ ((d + 1 : ℕ) : ℝ) * h₀ * y ^ d)
      (fun y : ℝ ↦ ((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * h₀ ^ 2 * y ^ (d - 1) +
        ∑ j ∈ range (d - 1),
          ((Nat.choose (d + 1) j : ℕ) : ℝ) * h₀ ^ (d + 1 - j) * y ^ j)) x
    have hadd2 := congr_fun (TauCeti.fwdDiffList_add l
      (fun y : ℝ ↦ ((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * h₀ ^ 2 * y ^ (d - 1))
      (fun y : ℝ ↦ ∑ j ∈ range (d - 1),
        ((Nat.choose (d + 1) j : ℕ) : ℝ) * h₀ ^ (d + 1 - j) * y ^ j)) x
    have hsm1 := fwdDiffList_const_mul_local l (((d + 1 : ℕ) : ℝ) * h₀) (fun y : ℝ ↦ y ^ d) x
    have hsm2 := fwdDiffList_const_mul_local l
      (((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * h₀ ^ 2) (fun y : ℝ ↦ y ^ (d - 1)) x
    have hsum0 : TauCeti.fwdDiffList l
        (fun y : ℝ ↦ ∑ j ∈ range (d - 1),
          ((Nat.choose (d + 1) j : ℕ) : ℝ) * h₀ ^ (d + 1 - j) * y ^ j) x = 0 := by
      rw [fwdDiffList_finset_sum_local]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [fwdDiffList_const_mul_local]
      have hlt : j < l.length := by have := mem_range.mp hj; dsimp [d] at this; omega
      rw [fwdDiffList_pow_lt_eq_zero l j hlt x, mul_zero]
    rw [hadd1, hadd2, hsm1, hsm2, hsum0, add_zero]
    have hdm1 : d - 1 = l.length := rfl
    have hterm1 : 2 * TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ d) x =
        (d.factorial : ℝ) * l.prod * (2 * x + l.sum) := two_mul_fwdDiffList_pow_succ l x
    have hterm2 : TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ (d - 1)) x =
        (l.length.factorial : ℝ) * l.prod := by
      rw [hdm1]; exact fwdDiffList_pow_eq_factorial l x
    have hch : 2 * Nat.choose (d + 1) l.length * l.length.factorial = (d + 1).factorial := by
      have hsub : (d + 1) - l.length = 2 := by dsimp [d]; omega
      have h1 := Nat.choose_mul_factorial_mul_factorial (show l.length ≤ d + 1 by dsimp [d]; omega)
      rw [hsub, Nat.factorial_two] at h1
      linarith
    have hchR : 2 * ((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * (l.length.factorial : ℝ) =
        (((d + 1).factorial : ℕ) : ℝ) := by
      rw [hdm1]; exact_mod_cast hch
    have hfac : ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) = (((d + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_succ d |>.symm
    rw [hterm2, List.prod_cons, List.sum_cons]
    calc 2 * (((d + 1 : ℕ) : ℝ) * h₀ * TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ d) x +
            ((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * h₀ ^ 2 * ((l.length.factorial : ℝ) * l.prod))
        = ((d + 1 : ℕ) : ℝ) * h₀ * (2 * TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ d) x) +
            (2 * ((Nat.choose (d + 1) (d - 1) : ℕ) : ℝ) * (l.length.factorial : ℝ)) *
              h₀ ^ 2 * l.prod := by ring
      _ = ((d + 1 : ℕ) : ℝ) * h₀ * ((d.factorial : ℝ) * l.prod * (2 * x + l.sum)) +
            (((d + 1).factorial : ℕ) : ℝ) * h₀ ^ 2 * l.prod := by rw [hterm1, hchR]
      _ = (((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ)) * h₀ * l.prod * (2 * x + l.sum) +
            (((d + 1).factorial : ℕ) : ℝ) * h₀ ^ 2 * l.prod := by ring
      _ = (((d + 1).factorial : ℕ) : ℝ) * (h₀ * l.prod) * (2 * x + (h₀ + l.sum)) := by
          rw [hfac]; ring

/-- The `(d - 1)`-th forward difference of `y ↦ P(m * y)` is a degree-`≤ d` polynomial in `m`
with degree-`d` coefficient `(d!/2) * (∏ h_i) * (2r + ∑ h_i) * P.coeff d`. -/
theorem poly_fwdDiff_mul_eq {d : ℕ} (hd : 2 ≤ d) (P : ℝ[X]) (hP : P.natDegree ≤ d)
    (h : Fin (d - 1) → ℤ) (r : ℤ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ d ∧
      Q.coeff d = ((d.factorial / 2 : ℕ) : ℝ) * (∏ i, (h i : ℝ)) *
        (2 * (r : ℝ) + ∑ i, (h i : ℝ)) * P.coeff d ∧
      ∀ m : ℤ, TauCeti.fwdDiffList (List.ofFn h) (fun y : ℤ ↦ P.eval ((m : ℝ) * (y : ℝ))) r =
        Q.eval (m : ℝ) := by
  let l : List ℝ := List.ofFn (fun i : Fin (d - 1) ↦ (h i : ℝ))
  have hl_len : l.length = d - 1 := by simp [l]
  let c : ℕ → ℝ := fun j ↦ P.coeff j * TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ j) (r : ℝ)
  let Q : ℝ[X] := ∑ j ∈ range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j
  refine ⟨Q, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
  · have hcoeff : Q.coeff d =
        ∑ j ∈ range (d + 1), (Polynomial.C (c j) * Polynomial.X ^ j).coeff d :=
      map_sum (Polynomial.lcoeff ℝ d) _ _
    rw [hcoeff, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      dsimp [c]
      have h2 := two_mul_fwdDiffList_pow_succ l (r : ℝ)
      have hd_eq : l.length + 1 = d := by rw [hl_len]; omega
      rw [hd_eq] at h2
      have h2dvd : 2 * (d.factorial / 2) = d.factorial :=
        Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hd)
      have h2dvdR : 2 * ((d.factorial / 2 : ℕ) : ℝ) = (d.factorial : ℝ) := by exact_mod_cast h2dvd
      have hprod : l.prod = ∏ i, (h i : ℝ) := by simp [l, List.prod_ofFn]
      have hsum : l.sum = ∑ i, (h i : ℝ) := by simp [l, List.sum_ofFn]
      rw [hprod, hsum, ← h2dvdR] at h2
      have hval : TauCeti.fwdDiffList l (fun y : ℝ ↦ y ^ d) (r : ℝ) =
          ((d.factorial / 2 : ℕ) : ℝ) * (∏ i, (h i : ℝ)) * (2 * (r : ℝ) + ∑ i, (h i : ℝ)) := by
        linarith
      rw [hval]; ring
    · intro j hj hne
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hne]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) hnot
  · intro m
    rw [TauCeti.fwdDiffList_intCast_comp (List.ofFn h) (fun y : ℝ ↦ P.eval ((m : ℝ) * y)) r]
    have hlmap : (List.ofFn h).map (Int.cast : ℤ → ℝ) = l := by
      simp [l, List.map_ofFn, Function.comp_def]
    rw [hlmap]
    have hPsum : (fun y : ℝ ↦ P.eval ((m : ℝ) * y)) =
        fun y : ℝ ↦ ∑ j ∈ range (d + 1), (P.coeff j * (m : ℝ) ^ j) * y ^ j := by
      ext y
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hPsum, fwdDiffList_finset_sum_local]
    have hQeval : Q.eval (m : ℝ) =
        ∑ j ∈ range (d + 1), (Polynomial.C (c j) * Polynomial.X ^ j).eval (m : ℝ) :=
      map_sum (Polynomial.evalRingHom (m : ℝ)) _ _
    rw [hQeval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fwdDiffList_const_mul_local]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, c]
    ring

end FwdDiffPowers

/-! ### 2. 2D Energy Differencing and Weyl Interval Bounds -/

section Energy2D

/-- Any `x ∈ CircleMethod.weylInterval a b h` satisfies `x ∈ [a, b)` and `x + ∑ h_i ∈ [a, b)`. -/
theorem mem_weylInterval_bounds : ∀ {r : ℕ} {a b : ℤ} {h : Fin r → ℤ} {x : ℤ},
    x ∈ CircleMethod.weylInterval a b h →
      a ≤ x ∧ x < b ∧ a ≤ x + ∑ i, h i ∧ x + ∑ i, h i < b
  | 0, a, b, h, x, hx => by
    rw [CircleMethod.weylInterval_zero, mem_Ico] at hx
    exact ⟨hx.1, hx.2, by simpa using hx.1, by simpa using hx.2⟩
  | r + 1, a, b, h, x, hx => by
    rw [CircleMethod.weylInterval_succ] at hx
    have ih := mem_weylInterval_bounds hx
    have htail : ∑ i : Fin r, Fin.tail h i = ∑ i : Fin r, h i.succ := rfl
    rw [htail] at ih
    rw [Fin.sum_univ_succ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Dyadic Hölder inequality `(∑ g_i)^(2^m) ≤ (#s)^(2^m - 1) ∑ g_i^(2^m)`. -/
theorem pow_two_pow_sum_le_local {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∀ m : ℕ, (∑ i ∈ s, g i) ^ (2 ^ m) ≤ (#s : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ s, g i ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    have hcs : (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, g i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) g
    have ih := pow_two_pow_sum_le_local s (fun i ↦ g i ^ 2) m
    have h1 : ((∑ i ∈ s, g i) ^ 2) ^ (2 ^ m) ≤ ((#s : ℝ) * ∑ i ∈ s, g i ^ 2) ^ (2 ^ m) :=
      pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ m)
    have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    calc (∑ i ∈ s, g i) ^ (2 ^ (m + 1)) = ((∑ i ∈ s, g i) ^ 2) ^ (2 ^ m) := by
          rw [← pow_mul, pow_succ']
      _ ≤ (#s : ℝ) ^ (2 ^ m) * (∑ i ∈ s, g i ^ 2) ^ (2 ^ m) := by rwa [mul_pow] at h1
      _ ≤ (#s : ℝ) ^ (2 ^ m) * ((#s : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ s, (g i ^ 2) ^ (2 ^ m)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (#s : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ i ∈ s, g i ^ (2 ^ (m + 1)) := by
          rw [← mul_assoc, ← pow_add, hexp]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, pow_succ']

private lemma sum_piFinset_succ_local {α : Type*} (m : ℕ) (S : Finset α)
    (F : (Fin (m + 1) → α) → ℝ) :
    (∑ h ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S), F h) =
      ∑ h₀ ∈ S, ∑ h' ∈ Fintype.piFinset (fun _ : Fin m ↦ S), F (Fin.cons h₀ h') := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun h _ ↦ (h 0, Fin.tail h)) (fun p _ ↦ Fin.cons p.1 p.2)
    (fun h hh ↦ ?_) (fun p hp ↦ ?_) (fun h _ ↦ Fin.cons_self_tail h)
    (fun p _ ↦ by ext <;> simp) (fun h _ ↦ by rw [Fin.cons_self_tail])
  · rw [Fintype.mem_piFinset] at hh; rw [mem_product, Fintype.mem_piFinset]
    exact ⟨hh 0, fun i ↦ hh i.succ⟩
  · rw [mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
    exact fun i ↦ Fin.cases hp.1 (fun j ↦ hp.2 j) i

/-- Number of tuples in `(-N, N)^r` having at least one zero entry is at most `r * (2N)^(r-1)`. -/
theorem card_pi_sdiff_Ioo_le {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) :
    #(Fintype.piFinset (fun _ : Fin r ↦ Ioo (-(N : ℤ)) N) \
        Fintype.piFinset (fun _ : Fin r ↦ (Ioo (-(N : ℤ)) N).erase 0)) ≤
      r * (2 * N) ^ (r - 1) := by
  classical
  let S := Ioo (-(N : ℤ)) N
  let S₀ := S.erase 0
  have hsub : Fintype.piFinset (fun _ : Fin r ↦ S₀) ⊆ Fintype.piFinset (fun _ : Fin r ↦ S) :=
    Fintype.piFinset_subset _ _ fun _ ↦ erase_subset 0 S
  have h0_mem : (0 : ℤ) ∈ S := by rw [mem_Ioo]; omega
  have hcard_S : #S = 2 * N - 1 := by dsimp [S]; rw [Int.card_Ioo]; omega
  have hcard_S0 : #S₀ = #S - 1 := card_erase_of_mem h0_mem
  have hcard_diff : #(Fintype.piFinset (fun _ : Fin r ↦ S) \
      Fintype.piFinset (fun _ : Fin r ↦ S₀)) = (#S) ^ r - (#S₀) ^ r := by
    rw [card_sdiff_of_subset hsub, Fintype.card_piFinset, Fintype.card_piFinset]
    simp [Finset.prod_const]
  rw [hcard_diff]
  have hpow_diff : ∀ {m : ℕ}, 1 ≤ m → ∀ b : ℕ, (b + 1) ^ m - b ^ m ≤ m * (b + 1) ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro b; simp
    | succ m hm ih =>
      intro b
      have hle : b ^ m ≤ (b + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ b) m
      have hdecomp : (b + 1) ^ (m + 1) - b ^ (m + 1) =
          b * ((b + 1) ^ m - b ^ m) + (b + 1) ^ m := by
        zify [hle, Nat.pow_le_pow_left (Nat.le_succ b) (m + 1)]; ring
      rw [hdecomp]
      calc b * ((b + 1) ^ m - b ^ m) + (b + 1) ^ m
          ≤ (b + 1) * (m * (b + 1) ^ (m - 1)) + (b + 1) ^ m :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ b) (ih b)) _
        _ = m * ((b + 1) * (b + 1) ^ (m - 1)) + (b + 1) ^ m := by ring
        _ = (m + 1) * (b + 1) ^ m := by
            rw [← pow_succ', show m - 1 + 1 = m by omega]; ring
  have hS_pos : 1 ≤ #S := by omega
  have hS_eq : #S = #S₀ + 1 := by omega
  rw [hS_eq]
  refine (hpow_diff hr #S₀).trans ?_
  rw [← hS_eq]
  exact Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by omega) (r - 1))

private lemma norm_sum_stdExp_sq_eq_weyl {a b : ℤ} {L : ℕ} (hab : b - a ≤ L) (g : ℤ → ℝ) :
    ((‖∑ r ∈ Ico a b, CircleMethod.stdExp (g r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Ioo (-(L : ℤ)) L, ∑ r ∈ Ico (max a (a - h)) (min b (b - h)),
        CircleMethod.stdExp (fwdDiff h g r) := by
  have hmul : ((‖∑ r ∈ Ico a b, CircleMethod.stdExp (g r)‖ ^ 2 : ℝ) : ℂ) =
      (∑ r₁ ∈ Ico a b, CircleMethod.stdExp (g r₁)) *
        star (∑ r₂ ∈ Ico a b, CircleMethod.stdExp (g r₂)) := by
    change ((‖∑ r ∈ Ico a b, CircleMethod.stdExp (g r)‖ ^ 2 : ℝ) : ℂ) =
      (∑ r ∈ Ico a b, CircleMethod.stdExp (g r)) *
        starRingEnd ℂ (∑ r ∈ Ico a b, CircleMethod.stdExp (g r))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hmul, star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1 - p.2, p.2⟩) (fun q _ ↦ (q.2 + q.1, q.2))
    (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    (fun p _ ↦ by ext <;> simp) (fun q _ ↦ by ext <;> simp)
    (fun p _ ↦ ?_)
  · rw [mem_product, mem_Ico, mem_Ico] at hp
    rw [mem_sigma, mem_Ioo, mem_Ico]
    dsimp only; omega
  · rw [mem_sigma, mem_Ioo, mem_Ico] at hq
    rw [mem_product, mem_Ico, mem_Ico]
    dsimp only; omega
  · simp only [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    change CircleMethod.stdExp (g p.1 + -g p.2) =
      CircleMethod.stdExp (g (p.2 + (p.1 - p.2)) - g p.2)
    rw [add_sub_cancel, sub_eq_add_neg]

private lemma energy2D_eq_swap (I : Finset ℤ) {a b : ℤ} {L : ℕ} (hab : b - a ≤ L)
    (F : ℤ → ℤ → ℝ) :
    ∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2 =
      ∑ h ∈ Ioo (-(L : ℤ)) L, ∑ r ∈ Ico (max a (a - h)) (min b (b - h)),
        ‖∑ m ∈ I, CircleMethod.stdExp (fwdDiff h (F m) r)‖ ^ 2 := by
  suffices hC : (((∑ m₁ ∈ I, ∑ m₂ ∈ I,
      ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2 : ℝ) : ℂ)) =
      (((∑ h ∈ Ioo (-(L : ℤ)) L, ∑ r ∈ Ico (max a (a - h)) (min b (b - h)),
        ‖∑ m ∈ I, CircleMethod.stdExp (fwdDiff h (F m) r)‖ ^ 2 : ℝ) : ℂ)) from
    Complex.ofReal_injective hC
  simp only [Complex.ofReal_sum]
  have hL : ∀ m₁ m₂ : ℤ,
      ((‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h ∈ Ioo (-(L : ℤ)) L, ∑ r ∈ Ico (max a (a - h)) (min b (b - h)),
          CircleMethod.stdExp (fwdDiff h (F m₁) r) *
            star (CircleMethod.stdExp (fwdDiff h (F m₂) r)) := by
    intro m₁ m₂
    rw [norm_sum_stdExp_sq_eq_weyl hab (fun r ↦ F m₁ r - F m₂ r)]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    change CircleMethod.stdExp ((F m₁ (r + h) - F m₂ (r + h)) - (F m₁ r - F m₂ r)) =
      CircleMethod.stdExp ((F m₁ (r + h) - F m₁ r) + -(F m₂ (r + h) - F m₂ r))
    congr 1; ring
  simp_rw [hL]
  have hswap1 : ∀ m₁ ∈ I,
      ∑ m₂ ∈ I, ∑ h ∈ Ioo (-(L : ℤ)) L, ∑ r ∈ Ico (max a (a - h)) (min b (b - h)),
        CircleMethod.stdExp (fwdDiff h (F m₁) r) *
          star (CircleMethod.stdExp (fwdDiff h (F m₂) r)) =
      ∑ h ∈ Ioo (-(L : ℤ)) L, ∑ r ∈ Ico (max a (a - h)) (min b (b - h)), ∑ m₂ ∈ I,
        CircleMethod.stdExp (fwdDiff h (F m₁) r) *
          star (CircleMethod.stdExp (fwdDiff h (F m₂) r)) := by
    intro m₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl (fun m₁ hm₁ ↦ hswap1 m₁ hm₁)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change ∑ m₁ ∈ I, ∑ m₂ ∈ I,
      CircleMethod.stdExp (fwdDiff h (F m₁) r) *
        starRingEnd ℂ (CircleMethod.stdExp (fwdDiff h (F m₂) r)) =
    (∑ m ∈ I, CircleMethod.stdExp (fwdDiff h (F m) r)) *
      starRingEnd ℂ (∑ m ∈ I, CircleMethod.stdExp (fwdDiff h (F m) r))
  rw [map_sum, Finset.sum_mul_sum]

private lemma energy2D_step (I : Finset ℤ) {a b : ℤ} {L : ℕ} (hab : b - a ≤ L)
    (F : ℤ → ℤ → ℝ) :
    (∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ 2 ≤
      (2 * (L : ℝ) * (#I : ℝ) ^ 2) *
        ∑ h ∈ Ioo (-(L : ℤ)) L, ∑ m₁ ∈ I, ∑ m₂ ∈ I,
          ‖∑ r ∈ Ico (max a (a - h)) (min b (b - h)),
            CircleMethod.stdExp (fwdDiff h (F m₁) r - fwdDiff h (F m₂) r)‖ ^ 2 := by
  let H := Ioo (-(L : ℤ)) L
  let T : ℤ × ℤ × ℤ → ℝ := fun p ↦
    ‖∑ r ∈ Ico (max a (a - p.1)) (min b (b - p.1)),
      CircleMethod.stdExp (fwdDiff p.1 (F p.2.1) r - fwdDiff p.1 (F p.2.2) r)‖
  have hle : ∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2 ≤
      ∑ p ∈ H ×ˢ (I ×ˢ I), T p := by
    have h1 : ∀ m₁ m₂ : ℤ,
        ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2 ≤
          ∑ h ∈ H, T (h, m₁, m₂) := by
      intro m₁ m₂
      have hsq := CircleMethod.norm_sum_stdExp_sq_le hab (fun r ↦ F m₁ r - F m₂ r)
      refine hsq.trans_eq (Finset.sum_congr rfl fun h _ ↦ ?_)
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      change CircleMethod.stdExp ((F m₁ (r + h) - F m₂ (r + h)) - (F m₁ r - F m₂ r)) =
        CircleMethod.stdExp ((F m₁ (r + h) - F m₁ r) - (F m₂ (r + h) - F m₂ r))
      congr 1; ring
    refine (Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ h1 m₁ m₂).trans_eq ?_
    symm
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
  have hcs : (∑ p ∈ H ×ˢ (I ×ˢ I), T p) ^ 2 ≤
      (#(H ×ˢ (I ×ˢ I)) : ℝ) * ∑ p ∈ H ×ˢ (I ×ˢ I), T p ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (H ×ˢ (I ×ˢ I)) (fun _ ↦ (1 : ℝ)) T
  have hcard : (#(H ×ˢ (I ×ˢ I)) : ℝ) ≤ 2 * (L : ℝ) * (#I : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul, ← sq]
    have hH : (#H : ℝ) ≤ 2 * (L : ℝ) := by
      dsimp [H]; rw [Int.card_Ioo]
      exact_mod_cast (by omega : ((L : ℤ) - -(L : ℤ) - 1).toNat ≤ 2 * L)
    exact mul_le_mul_of_nonneg_right hH (sq_nonneg _)
  have hsum_eq : ∑ p ∈ H ×ˢ (I ×ˢ I), T p ^ 2 =
      ∑ h ∈ H, ∑ m₁ ∈ I, ∑ m₂ ∈ I, T (h, m₁, m₂) ^ 2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_product _ _ _
  have hnn : 0 ≤ ∑ m₁ ∈ I, ∑ m₂ ∈ I,
      ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ 2
      ≤ (∑ p ∈ H ×ˢ (I ×ˢ I), T p) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ ≤ (#(H ×ˢ (I ×ˢ I)) : ℝ) * ∑ p ∈ H ×ˢ (I ×ˢ I), T p ^ 2 := hcs
    _ ≤ (2 * (L : ℝ) * (#I : ℝ) ^ 2) * ∑ p ∈ H ×ˢ (I ×ˢ I), T p ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (2 * (L : ℝ) * (#I : ℝ) ^ 2) * ∑ h ∈ H, ∑ m₁ ∈ I, ∑ m₂ ∈ I, T (h, m₁, m₂) ^ 2 := by
        rw [hsum_eq]

private lemma energy2D_iter (I : Finset ℤ) :
    ∀ (t : ℕ) {a b : ℤ} {L : ℕ}, b - a ≤ L → ∀ (F : ℤ → ℤ → ℝ),
      (∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ (2 ^ t) ≤
        (2 * (L : ℝ)) ^ (2 ^ (t + 1) - t - 2) * ((#I : ℝ) ^ 2) ^ (2 ^ t - 1) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin t ↦ Ioo (-(L : ℤ)) L),
            ∑ m₁ ∈ I, ∑ m₂ ∈ I,
              ‖∑ r ∈ CircleMethod.weylInterval a b h,
                CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m₁) r -
                  TauCeti.fwdDiffList (List.ofFn h) (F m₂) r)‖ ^ 2
  | 0, a, b, L, _, F => by
    simp [CircleMethod.weylInterval_zero, TauCeti.fwdDiffList_nil]
  | t + 1, a, b, L, hab, F => by
    let H := Ioo (-(L : ℤ)) L
    let E : ℤ → ℝ := fun h₀ ↦ ∑ m₁ ∈ I, ∑ m₂ ∈ I,
      ‖∑ r ∈ Ico (max a (a - h₀)) (min b (b - h₀)),
        CircleMethod.stdExp (fwdDiff h₀ (F m₁) r - fwdDiff h₀ (F m₂) r)‖ ^ 2
    have hstep := energy2D_step I hab F
    have hpow1 : (∑ m₁ ∈ I, ∑ m₂ ∈ I,
        ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ (2 ^ (t + 1)) ≤
        (2 * (L : ℝ) * (#I : ℝ) ^ 2) ^ (2 ^ t) * (#H : ℝ) ^ (2 ^ t - 1) *
          ∑ h₀ ∈ H, E h₀ ^ (2 ^ t) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ t)
      have h2 := pow_two_pow_sum_le_local H E t
      calc (∑ m₁ ∈ I, ∑ m₂ ∈ I,
              ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ (2 ^ (t + 1))
          = ((∑ m₁ ∈ I, ∑ m₂ ∈ I,
              ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ 2) ^ (2 ^ t) := by
            rw [← pow_mul, pow_succ']
        _ ≤ (2 * (L : ℝ) * (#I : ℝ) ^ 2) ^ (2 ^ t) * (∑ h₀ ∈ H, E h₀) ^ (2 ^ t) := by
            rwa [mul_pow] at h1
        _ ≤ (2 * (L : ℝ) * (#I : ℝ) ^ 2) ^ (2 ^ t) *
              ((#H : ℝ) ^ (2 ^ t - 1) * ∑ h₀ ∈ H, E h₀ ^ (2 ^ t)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * (L : ℝ) * (#I : ℝ) ^ 2) ^ (2 ^ t) * (#H : ℝ) ^ (2 ^ t - 1) *
              ∑ h₀ ∈ H, E h₀ ^ (2 ^ t) := by ring
    have hcard_H : (#H : ℝ) ^ (2 ^ t - 1) ≤ (2 * (L : ℝ)) ^ (2 ^ t - 1) := by
      have hH : (#H : ℝ) ≤ 2 * (L : ℝ) := by
        dsimp [H]; rw [Int.card_Ioo]
        exact_mod_cast (by omega : ((L : ℤ) - -(L : ℤ) - 1).toNat ≤ 2 * L)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH _
    have hsum_ih : ∑ h₀ ∈ H, E h₀ ^ (2 ^ t) ≤
        (2 * (L : ℝ)) ^ (2 ^ (t + 1) - t - 2) * ((#I : ℝ) ^ 2) ^ (2 ^ t - 1) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin (t + 1) ↦ H),
            ∑ m₁ ∈ I, ∑ m₂ ∈ I,
              ‖∑ r ∈ CircleMethod.weylInterval a b h,
                CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m₁) r -
                  TauCeti.fwdDiffList (List.ofFn h) (F m₂) r)‖ ^ 2 := by
      rw [sum_piFinset_succ_local, Finset.mul_sum]
      refine Finset.sum_le_sum fun h₀ _ ↦ ?_
      have ih := energy2D_iter I t (a := max a (a - h₀)) (b := min b (b - h₀)) (L := L)
        (by omega) (fun m ↦ fwdDiff h₀ (F m))
      refine ih.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun m₁ _ ↦
        Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [CircleMethod.weylInterval_succ, Fin.cons_zero, Fin.tail_cons,
        TauCeti.fwdDiffList_ofFn_succ, TauCeti.fwdDiffList_ofFn_succ, Fin.cons_zero, Fin.tail_cons]
    have h2t : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self (n := t)
    have hexpL : 2 ^ t + (2 ^ t - 1) + (2 ^ (t + 1) - t - 2) =
        2 ^ (t + 2) - (t + 1) - 2 := by
      have h1 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      have h2 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
      omega
    have hexpI : 2 ^ t + (2 ^ t - 1) = 2 ^ (t + 1) - 1 := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
    calc (∑ m₁ ∈ I, ∑ m₂ ∈ I,
            ‖∑ r ∈ Ico a b, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^ (2 ^ (t + 1))
        ≤ (2 * (L : ℝ) * (#I : ℝ) ^ 2) ^ (2 ^ t) * (#H : ℝ) ^ (2 ^ t - 1) *
            ∑ h₀ ∈ H, E h₀ ^ (2 ^ t) := hpow1
      _ ≤ (2 * (L : ℝ) * (#I : ℝ) ^ 2) ^ (2 ^ t) * (2 * (L : ℝ)) ^ (2 ^ t - 1) *
            ((2 * (L : ℝ)) ^ (2 ^ (t + 1) - t - 2) * ((#I : ℝ) ^ 2) ^ (2 ^ t - 1) *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin (t + 1) ↦ H),
                ∑ m₁ ∈ I, ∑ m₂ ∈ I,
                  ‖∑ r ∈ CircleMethod.weylInterval a b h,
                    CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m₁) r -
                      TauCeti.fwdDiffList (List.ofFn h) (F m₂) r)‖ ^ 2) := by
          gcongr
      _ = (2 * (L : ℝ)) ^ (2 ^ (t + 2) - (t + 1) - 2) * ((#I : ℝ) ^ 2) ^ (2 ^ (t + 1) - 1) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin (t + 1) ↦ H),
              ∑ m₁ ∈ I, ∑ m₂ ∈ I,
                ‖∑ r ∈ CircleMethod.weylInterval a b h,
                  CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m₁) r -
                    TauCeti.fwdDiffList (List.ofFn h) (F m₂) r)‖ ^ 2 := by
          rw [mul_pow, ← hexpL, ← hexpI, pow_add, pow_add, pow_add]; ring

/-- Iterated 2D Weyl differencing in `r` reducing the 2D energy to a sum of `m`-exponential sums
with `(d - 1)` forward differences in `r`. -/
theorem energy2D_to_m_sum {d : ℕ} (hd : 2 ≤ d) (I : Finset ℤ) {L₁ L₂ : ℤ} {L₀ : ℕ}
    (hL : L₂ - L₁ ≤ L₀) (F : ℤ → ℤ → ℝ) :
    (∑ m₁ ∈ I, ∑ m₂ ∈ I, ‖∑ r ∈ Ico L₁ L₂, CircleMethod.stdExp (F m₁ r - F m₂ r)‖ ^ 2) ^
        (2 ^ (d - 2)) ≤
      (2 * (L₀ : ℝ)) ^ (2 ^ (d - 1) - d) * ((#I : ℝ) ^ 2) ^ (2 ^ (d - 2) - 1) *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ioo (-(L₀ : ℤ)) L₀),
          ∑ r ∈ CircleMethod.weylInterval L₁ L₂ h,
            ‖∑ m ∈ I, CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m) r)‖ ^ 2 := by
  have hit := energy2D_iter I (d - 2) hL F
  have hexp1 : 2 ^ (d - 2 + 1) - (d - 2) - 2 = 2 ^ (d - 1) - d := by
    rw [show d - 2 + 1 = d - 1 by omega]; omega
  rw [hexp1] at hit
  refine hit.trans_eq ?_
  congr 1
  have hpi : ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ioo (-(L₀ : ℤ)) L₀),
      ∑ r ∈ CircleMethod.weylInterval L₁ L₂ h,
        ‖∑ m ∈ I, CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m) r)‖ ^ 2 =
      ∑ h' ∈ Fintype.piFinset (fun _ : Fin (d - 2) ↦ Ioo (-(L₀ : ℤ)) L₀),
        ∑ h₀ ∈ Ioo (-(L₀ : ℤ)) L₀,
          ∑ r ∈ Ico (max (CircleMethod.weylIntervalBounds L₁ L₂ h').1
              ((CircleMethod.weylIntervalBounds L₁ L₂ h').1 - h₀))
            (min (CircleMethod.weylIntervalBounds L₁ L₂ h').2
              ((CircleMethod.weylIntervalBounds L₁ L₂ h').2 - h₀)),
            ‖∑ m ∈ I, CircleMethod.stdExp
              (fwdDiff h₀ (TauCeti.fwdDiffList (List.ofFn h') (F m)) r)‖ ^ 2 := by
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    let H := Ioo (-(L₀ : ℤ)) L₀
    have hbij : ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ H),
          ∑ r ∈ CircleMethod.weylInterval L₁ L₂ h,
            ‖∑ m ∈ I, CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn h) (F m) r)‖ ^ 2 =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin (d - 2) ↦ H) ×ˢ H,
          ∑ r ∈ CircleMethod.weylInterval L₁ L₂ (Fin.snoc (α := fun _ ↦ ℤ) p.1 p.2 ∘
              finCongr hd1),
            ‖∑ m ∈ I, CircleMethod.stdExp (TauCeti.fwdDiffList
              (List.ofFn (Fin.snoc (α := fun _ ↦ ℤ) p.1 p.2 ∘ finCongr hd1)) (F m) r)‖ ^ 2 := by
      refine Finset.sum_bij'
        (fun h _ ↦ (Fin.init (h ∘ finCongr hd1.symm), (h ∘ finCongr hd1.symm) (Fin.last (d - 2))))
        (fun p _ ↦ Fin.snoc (α := fun _ ↦ ℤ) p.1 p.2 ∘ finCongr hd1)
        (fun h hh ↦ ?_) (fun p hp ↦ ?_) (fun h _ ↦ ?_) (fun p _ ↦ ?_) (fun h _ ↦ ?_)
      · rw [Fintype.mem_piFinset] at hh; rw [mem_product, Fintype.mem_piFinset]
        exact ⟨fun i ↦ hh _, hh _⟩
      · rw [mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
        intro i
        dsimp only [Function.comp_def]
        refine Fin.lastCases ?_ (fun j ↦ ?_) (finCongr hd1 i)
        · simp [hp.2]
        · simp [hp.1]
      · ext i; simp [Function.comp_def]
      · ext i
        · simp [Fin.init, Fin.snoc, Function.comp_def]
        · simp [Fin.snoc, Function.comp_def]
      · have hEq : h = Fin.snoc (α := fun _ ↦ ℤ)
            (Fin.init (h ∘ finCongr hd1.symm)) ((h ∘ finCongr hd1.symm) (Fin.last (d - 2))) ∘
            finCongr hd1 := by ext i; simp [Function.comp_def]
        conv_lhs => rw [hEq]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun h₀ _ ↦ ?_
    have htail_snoc : ∀ {r : ℕ} (u : Fin (r + 1) → ℤ) (v : ℤ),
        Fin.tail (Fin.snoc (α := fun _ ↦ ℤ) u v) = Fin.snoc (α := fun _ ↦ ℤ) (Fin.tail u) v := by
      intro r u v
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.tail, Fin.snoc]
      · rw [Fin.tail, show j.castSucc.succ = j.succ.castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
    have hsnoc_int : ∀ {r : ℕ} (a b : ℤ) (u : Fin r → ℤ) (v : ℤ),
        CircleMethod.weylInterval a b (Fin.snoc (α := fun _ ↦ ℤ) u v) =
          Ico (max (CircleMethod.weylIntervalBounds a b u).1
              ((CircleMethod.weylIntervalBounds a b u).1 - v))
            (min (CircleMethod.weylIntervalBounds a b u).2
              ((CircleMethod.weylIntervalBounds a b u).2 - v)) := by
      intro r
      induction r with
      | zero =>
        intro a b u v
        rw [CircleMethod.weylInterval_succ, CircleMethod.weylInterval_zero,
          CircleMethod.weylIntervalBounds_zero]
        simp [Fin.snoc]
      | succ r ih =>
        intro a b u v
        rw [CircleMethod.weylInterval_succ, CircleMethod.weylIntervalBounds_succ]
        have h0 : Fin.snoc (α := fun _ ↦ ℤ) u v 0 = u 0 := by simp [Fin.snoc]
        rw [h0, htail_snoc]
        exact ih _ _ _ _
    have hcongr_int : ∀ {r₁ r₂ : ℕ} (e : r₁ = r₂) (a b : ℤ) (u : Fin r₂ → ℤ),
        CircleMethod.weylInterval a b (u ∘ finCongr e) = CircleMethod.weylInterval a b u := by
      intro r₁ r₂ e; subst e; intro a b u; rfl
    have hcongr_list : ∀ {r₁ r₂ : ℕ} (e : r₁ = r₂) (u : Fin r₂ → ℤ),
        List.ofFn (u ∘ finCongr e) = List.ofFn u := by
      intro r₁ r₂ e; subst e; intro u; rfl
    have hsnoc_fd : ∀ {r : ℕ} (u : Fin r → ℤ) (v : ℤ) (g : ℤ → ℝ),
        TauCeti.fwdDiffList (List.ofFn (Fin.snoc (α := fun _ ↦ ℤ) u v)) g =
          fwdDiff v (TauCeti.fwdDiffList (List.ofFn u) g) := by
      intro r
      induction r with
      | zero =>
        intro u v g
        rw [List.ofFn_succ, List.ofFn_zero, List.ofFn_zero, TauCeti.fwdDiffList_nil,
          TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_nil]
        simp [Fin.snoc]
      | succ r ih =>
        intro u v g
        have h0 : Fin.snoc (α := fun _ ↦ ℤ) u v 0 = u 0 := by simp [Fin.snoc]
        rw [TauCeti.fwdDiffList_ofFn_succ, h0, htail_snoc, ih, ← TauCeti.fwdDiffList_ofFn_succ]
    rw [hcongr_int hd1, hsnoc_int]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcongr_list hd1, hsnoc_fd]
  rw [hpi]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [CircleMethod.weylInterval_def]
  exact energy2D_eq_swap I ((CircleMethod.weylIntervalBounds_sub_le L₁ L₂ h').trans hL)
    (fun m r ↦ TauCeti.fwdDiffList (List.ofFn h') (F m) r)

end Energy2D

end MeasureTheory.WeylPrimeArcs
