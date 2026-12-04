module

public import PaperLib.Algebra.Lie.Zassenhaus.FormalODE

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Homogeneous Zassenhaus Exponents in Noncommutative Word Series

This module establishes existence and uniqueness of the homogeneous Zassenhaus exponents
`(C_n)_{n ≥ 2}` in `TauCeti.WordSeries ι R` over a commutative `ℚ`-algebra `R`, proves
filtration-congruence estimates for formal word-series exponentials and partial Zassenhaus
products, computes the degree-`2` homogeneous Zassenhaus exponent
`C_2(X, Y) = -(1/2)(X * Y - Y * X)`, and verifies nonvanishing on free two-letter generators in
`WordSeries (Fin 2) ℚ`, proved under standard Lean axioms.

## Main declarations

* `TauCeti.WordSeries.zassenhausProd`, `TauCeti.WordSeries.zassenhausProd_zero`,
  `TauCeti.WordSeries.zassenhausProd_one`, `TauCeti.WordSeries.zassenhausProd_succ_succ`,
  `TauCeti.WordSeries.zassenhausTerm`, `TauCeti.WordSeries.isHomogeneous_zassenhausTerm`,
  `TauCeti.WordSeries.zassenhausProd_zassenhausTerm_sub_mem_filtration`,
  `TauCeti.WordSeries.eq_of_homogeneous_zassenhaus`,
  `TauCeti.WordSeries.existsUnique_homogeneous_zassenhaus`: partial Zassenhaus exponential products
  and existence and uniqueness of homogeneous Zassenhaus terms.
* `TauCeti.WordSeries.exp_sub_one_add_mem_filtration`,
  `TauCeti.WordSeries.exp_sub_exp_mem_filtration`, `TauCeti.WordSeries.zassenhausTerm_two`,
  `FormalTimeSeries.zassenhausTerm_two_X_zero_one_ne_zero`: exponential filtration remainder
  estimates, closed-form degree-`2` Zassenhaus exponent, and nonvanishing in
  `WordSeries (Fin 2) ℚ`.
-/

public section

noncomputable section

/-! ### Part 1: Existence and Uniqueness of Homogeneous Zassenhaus Terms -/

namespace TauCeti.WordSeries

section HomogeneousZassenhaus

variable {ι R : Type*} [CommRing R] [Algebra ℚ R]

/-- Partial Zassenhaus exponential product $P_d$: $P_0 = 1$, $P_1 = \exp(X)\exp(Y)$, and
$P_{d+2} = P_{d+1}\exp(C_{d+2})$. -/
def zassenhausProd {X Y : WordSeries ι R} (hX : constantCoeff X = 0) (hY : constantCoeff Y = 0)
    (C : ℕ → WordSeries ι R) (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) :
    ℕ → WordSeries ι R
  | 0 => 1
  | 1 => exp hX * exp hY
  | d + 2 => zassenhausProd hX hY C hC (d + 1) * exp (hC (d + 2) (by omega))

/-- Definitional characterization of `zassenhausProd` at `0`. -/
@[simp, grind =]
theorem zassenhausProd_zero {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) :
    zassenhausProd hX hY C hC 0 = 1 := by rfl

/-- Definitional characterization of `zassenhausProd` at `1`. -/
@[simp, grind =]
theorem zassenhausProd_one {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) :
    zassenhausProd hX hY C hC 1 = exp hX * exp hY := by rfl

/-- Recursive step of `zassenhausProd` at `d + 2`. -/
@[simp, grind =]
theorem zassenhausProd_succ_succ {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) (d : ℕ) :
    zassenhausProd hX hY C hC (d + 2) =
      zassenhausProd hX hY C hC (d + 1) * exp (hC (d + 2) (by omega)) := by rfl

/-- Every partial Zassenhaus product has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_zassenhausProd {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) (d : ℕ) :
    constantCoeff (zassenhausProd hX hY C hC d) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d => simp [ih]

/-- `zassenhausProd` up to degree `d` depends on `C n` only for `2 ≤ n ≤ d`. -/
theorem zassenhausProd_congr {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) {C₁ C₂ : ℕ → WordSeries ι R}
    (hC₁ : ∀ n, 2 ≤ n → constantCoeff (C₁ n) = 0)
    (hC₂ : ∀ n, 2 ≤ n → constantCoeff (C₂ n) = 0) {d : ℕ}
    (hEq : ∀ n, 2 ≤ n → n ≤ d → C₁ n = C₂ n) :
    zassenhausProd hX hY C₁ hC₁ d = zassenhausProd hX hY C₂ hC₂ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [zassenhausProd_succ_succ, zassenhausProd_succ_succ,
        ih (fun n hn2 hnd ↦ hEq n hn2 (by omega))]
      exact congrArg _ (exp_congr (hEq (d + 2) (by omega) le_rfl))

private def zassenhausProdInv {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) : ℕ → WordSeries ι R
  | 0 => 1
  | 1 =>
    exp (by simp [hY] : constantCoeff (-Y) = 0) * exp (by simp [hX] : constantCoeff (-X) = 0)
  | d + 2 =>
    exp (by simp [hC (d + 2) (by omega)] : constantCoeff (-C (d + 2)) = 0) *
      zassenhausProdInv hX hY C hC (d + 1)

private lemma zassenhausProdInv_mul {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) (d : ℕ) :
    zassenhausProdInv hX hY C hC d * zassenhausProd hX hY C hC d = 1 := by
  induction d with
  | zero => simp [zassenhausProdInv]
  | succ d ih =>
    cases d with
    | zero =>
      rw [zassenhausProdInv, zassenhausProd_one, mul_assoc,
        ← mul_assoc (exp (by simp [hX] : constantCoeff (-X) = 0)),
        exp_neg_mul_exp hX, one_mul, exp_neg_mul_exp hY]
    | succ d =>
      rw [zassenhausProdInv, zassenhausProd_succ_succ, mul_assoc,
        ← mul_assoc (zassenhausProdInv hX hY C hC (d + 1)), ih, one_mul,
        exp_neg_mul_exp (hC (d + 2) (by omega))]

private lemma mul_zassenhausProdInv {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (C : ℕ → WordSeries ι R)
    (hC : ∀ n, 2 ≤ n → constantCoeff (C n) = 0) (d : ℕ) :
    zassenhausProd hX hY C hC d * zassenhausProdInv hX hY C hC d = 1 := by
  induction d with
  | zero => simp [zassenhausProdInv]
  | succ d ih =>
    cases d with
    | zero =>
      rw [zassenhausProdInv, zassenhausProd_one, mul_assoc, ← mul_assoc (exp hY),
        exp_mul_exp_neg hY, one_mul, exp_mul_exp_neg hX]
    | succ d =>
      rw [zassenhausProdInv, zassenhausProd_succ_succ, mul_assoc,
        ← mul_assoc (exp (hC (d + 2) (by omega))),
        exp_mul_exp_neg (hC (d + 2) (by omega)), one_mul, ih]

/-- First-order remainder bound $\exp(U) - (1 + U) \in \mathcal{F}_{2d}$ for $U \in \mathcal{F}_d$
($d \ge 1$). -/
theorem exp_sub_one_add_mem_filtration {U : WordSeries ι R} {d : ℕ}
    (hU : U ∈ filtration d) (hd : 1 ≤ d) :
    exp (mem_filtration_one_iff.mp (filtration_antitone hd hU)) - (1 + U) ∈ filtration (2 * d) := by
  rw [mem_filtration]
  intro w hw
  have hU0 : constantCoeff U = 0 := mem_filtration_one_iff.mp (filtration_antitone hd hU)
  rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_add, coeff_exp]
  rcases eq_or_ne w 1 with rfl | hw1
  · rw [FreeMonoid.toList_one, List.length_nil, Finset.sum_range_one]
    simp [← constantCoeff_apply, hU0]
  · have hw_pos : 1 ≤ w.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hw1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    have hsplit :
        ∑ k ∈ Finset.range (w.toList.length + 1),
            algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff w (U ^ k) =
          algebraMap ℚ R (1 / ((0 : ℕ).factorial : ℚ)) * coeff w (U ^ 0) +
            algebraMap ℚ R (1 / ((1 : ℕ).factorial : ℚ)) * coeff w (U ^ 1) := by
      have hsub : {0, 1} ⊆ Finset.range (w.toList.length + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide)]
      · intro k _ hk_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        have hk2 : 2 ≤ k := by omega
        have hmem : U ^ k ∈ filtration (k * d) := pow_mem_filtration hU k
        have hlt : w.toList.length < k * d :=
          lt_of_lt_of_le hw (Nat.mul_le_mul_right d hk2)
        rw [(mem_filtration _ _).mp hmem w hlt, mul_zero]
    classical
    rw [hsplit, pow_zero, pow_one, coeff_one, ite_eq_right hw1]
    simp

/-- Filtration continuity of `exp`: if `U, V ∈ filtration 1` satisfy `U - V ∈ filtration m`, then
`exp hU - exp hV ∈ filtration m`. -/
theorem exp_sub_exp_mem_filtration {U V : WordSeries ι R}
    (hU : constantCoeff U = 0) (hV : constantCoeff V = 0) {m : ℕ} (hUV : U - V ∈ filtration m) :
    exp hU - exp hV ∈ filtration m := by
  have hpow : ∀ k : ℕ, U ^ k - V ^ k ∈ filtration m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : U ^ (k + 1) - V ^ (k + 1) = (U - V) * U ^ k + V * (U ^ k - V ^ k) := by
        rw [pow_succ', pow_succ', sub_mul, mul_sub]
        abel
      rw [heq]
      exact add_mem (mul_mem_filtration_right hUV _) (mul_mem_filtration_left _ ih)
  rw [mem_filtration]
  intro w hw
  rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_exp, coeff_exp, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := (mem_filtration _ _).mp (hpow k) w hw
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg] at hk
  rw [← mul_sub, hk, mul_zero]

private lemma exp_add_sub_mul_exp_mem_filtration_two {X Y : WordSeries ι R}
    (hX : constantCoeff X = 0) (hY : constantCoeff Y = 0) :
    exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) - exp hX * exp hY ∈ filtration 2 := by
  have hXf : X ∈ filtration 1 := mem_filtration_one_iff.mpr hX
  have hYf : Y ∈ filtration 1 := mem_filtration_one_iff.mpr hY
  have hXYf : X + Y ∈ filtration 1 := add_mem hXf hYf
  have h1 : exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) - (1 + (X + Y)) ∈ filtration 2 := by
    simpa using exp_sub_one_add_mem_filtration hXYf le_rfl
  have h2 : exp hX - (1 + X) ∈ filtration 2 := by
    simpa using exp_sub_one_add_mem_filtration hXf le_rfl
  have h3 : exp hY - (1 + Y) ∈ filtration 2 := by
    simpa using exp_sub_one_add_mem_filtration hYf le_rfl
  have h4 : (1 + X) * (1 + Y) - (1 + (X + Y)) ∈ filtration 2 := by
    have hmul : X * Y ∈ filtration 2 := by simpa using mul_mem_filtration hXf hYf
    have heq : (1 + X) * (1 + Y) - (1 + (X + Y)) = X * Y := by
      rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul]
      abel
    rwa [heq]
  have h5 : exp hX * exp hY - (1 + X) * (1 + Y) ∈ filtration 2 := by
    have heq : exp hX * exp hY - (1 + X) * (1 + Y) =
        (exp hX - (1 + X)) * exp hY + (1 + X) * (exp hY - (1 + Y)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [heq]
    exact add_mem (mul_mem_filtration_right h2 _) (mul_mem_filtration_left _ h3)
  have heq :
      exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) - exp hX * exp hY =
        (exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) - (1 + (X + Y))) -
          ((exp hX * exp hY - (1 + X) * (1 + Y)) + ((1 + X) * (1 + Y) - (1 + (X + Y)))) := by
    abel
  rw [heq]
  exact sub_mem h1 (add_mem h5 h4)

private def zassenhausHomogAux {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) : ℕ → WordSeries ι R × WordSeries ι R × WordSeries ι R
  | 0 => (1, 1, 0)
  | 1 =>
    (exp hX * exp hY,
     exp (by simp [hY] : constantCoeff (-Y) = 0) * exp (by simp [hX] : constantCoeff (-X) = 0),
     0)
  | d + 2 =>
    let prev := zassenhausHomogAux hX hY (d + 1)
    let P := prev.1
    let Q := prev.2.1
    let Cd := homogeneousProj R ι (d + 2)
      (Q * exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) - 1)
    have hCd : constantCoeff Cd = 0 :=
      (isHomogeneous_homogeneousProj _ (d + 2)).constantCoeff_eq_zero (by omega)
    (P * exp hCd,
     exp (by simp [hCd] : constantCoeff (-Cd) = 0) * Q,
     Cd)

/-- Canonical homogeneous Zassenhaus exponent sequence $(C_n)_{n \in \mathbb{N}}$ associated to
constant-free word series $X, Y \in \mathcal{F}_1$, vanishing for $n < 2$ and extracting at each
$n \ge 2$ the degree-$n$ homogeneous part of $P_{n-1}^{-1}\exp(X + Y) - 1$. -/
def zassenhausTerm {X Y : WordSeries ι R} (hX : constantCoeff X = 0) (hY : constantCoeff Y = 0)
    (n : ℕ) : WordSeries ι R :=
  (zassenhausHomogAux hX hY n).2.2

/-- For `n < 2`, `zassenhausTerm hX hY n = 0`. -/
theorem zassenhausTerm_lt_two {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) {n : ℕ} (hn : n < 2) : zassenhausTerm hX hY n = 0 := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · omega

/-- For every `n ≥ 2`, `zassenhausTerm hX hY n` is homogeneous of degree `n`. -/
theorem isHomogeneous_zassenhausTerm {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) {n : ℕ} (hn : 2 ≤ n) :
    (zassenhausTerm hX hY n).IsHomogeneous n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 2 d, zassenhausTerm, zassenhausHomogAux] using
    isHomogeneous_homogeneousProj (R := R) (ι := ι)
      ((zassenhausHomogAux hX hY (d + 1)).2.1 *
        exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) - 1)
      (d + 2)

/-- For every `n ≥ 2`, `zassenhausTerm hX hY n` has zero constant coefficient. -/
theorem constantCoeff_zassenhausTerm {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) {n : ℕ} (hn : 2 ≤ n) :
    constantCoeff (zassenhausTerm hX hY n) = 0 :=
  (isHomogeneous_zassenhausTerm hX hY hn).constantCoeff_eq_zero (by omega)

private lemma zassenhausHomogAux_eq_prod {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) (d : ℕ) :
     (zassenhausHomogAux hX hY d).1 =
        zassenhausProd hX hY (zassenhausTerm hX hY)
          (fun _ hn ↦ constantCoeff_zassenhausTerm hX hY hn) d ∧
      (zassenhausHomogAux hX hY d).2.1 =
        zassenhausProdInv hX hY (zassenhausTerm hX hY)
          (fun _ hn ↦ constantCoeff_zassenhausTerm hX hY hn) d := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d =>
      refine ⟨?_, ?_⟩
      · simp only [zassenhausHomogAux, zassenhausProd_succ_succ, ih.1]
        exact congrArg _ (exp_congr rfl)
      · simp only [zassenhausHomogAux, zassenhausProdInv, ih.2]
        exact congrArg (· * _) (exp_congr rfl)

/-- Partial-product approximation modulo `filtration (d + 1)` for `zassenhausTerm`. -/
theorem zassenhausProd_zassenhausTerm_sub_mem_filtration {X Y : WordSeries ι R}
    (hX : constantCoeff X = 0) (hY : constantCoeff Y = 0) {d : ℕ} (hd : 1 ≤ d) :
    exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) -
        zassenhausProd hX hY (zassenhausTerm hX hY)
          (fun _ hn ↦ constantCoeff_zassenhausTerm hX hY hn) d ∈
      filtration (d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  rw [Nat.add_comm 1 k]
  induction k with
  | zero =>
    simpa using exp_add_sub_mul_exp_mem_filtration_two hX hY
  | succ k ih =>
    set hC := fun (n : ℕ) (hn : 2 ≤ n) ↦ constantCoeff_zassenhausTerm hX hY hn
    set P := zassenhausProd hX hY (zassenhausTerm hX hY) hC (k + 1)
    set Q := zassenhausProdInv hX hY (zassenhausTerm hX hY) hC (k + 1)
    set E := exp (by simp [hX, hY] : constantCoeff (X + Y) = 0)
    have hQP : Q * P = 1 := zassenhausProdInv_mul hX hY _ hC (k + 1)
    have hPQ : P * Q = 1 := mul_zassenhausProdInv hX hY _ hC (k + 1)
    have hQE : Q * E - 1 ∈ filtration (k + 2) := by
      have hmul : Q * (E - P) ∈ filtration (k + 2) := mul_mem_filtration_left Q ih
      rwa [mul_sub, hQP] at hmul
    have hCd_eq : zassenhausTerm hX hY (k + 2) = homogeneousProj R ι (k + 2) (Q * E - 1) := by
      simp only [zassenhausTerm, zassenhausHomogAux, (zassenhausHomogAux_eq_prod hX hY (k + 1)).2]
      rfl
    set Cd := zassenhausTerm hX hY (k + 2)
    have hrem1 : (Q * E - 1) - Cd ∈ filtration (k + 3) := by
      rw [hCd_eq]
      exact homogeneousProj_sub_mem_filtration_succ hQE
    have hCd_fil : Cd ∈ filtration (k + 2) :=
      (isHomogeneous_zassenhausTerm hX hY (by omega)).mem_filtration
    have hexp_rem :
        exp (hC (k + 2) (by omega)) - (1 + Cd) ∈ filtration (k + 3) :=
      filtration_antitone (by omega : k + 3 ≤ 2 * (k + 2))
        (exp_sub_one_add_mem_filtration hCd_fil (by omega))
    have hQdiff : Q * E - exp (hC (k + 2) (by omega)) ∈ filtration (k + 3) := by
      have heq : Q * E - exp (hC (k + 2) (by omega)) =
          ((Q * E - 1) - Cd) - (exp (hC (k + 2) (by omega)) - (1 + Cd)) := by
        abel
      rw [heq]
      exact sub_mem hrem1 hexp_rem
    have hPmul : P * (Q * E - exp (hC (k + 2) (by omega))) ∈ filtration (k + 3) :=
      mul_mem_filtration_left P hQdiff
    rw [zassenhausProd_succ_succ]
    have hfinal : E - P * exp (hC (k + 2) (by omega)) =
        P * (Q * E - exp (hC (k + 2) (by omega))) := by
      rw [mul_sub, ← mul_assoc, hPQ, one_mul]
    rwa [hfinal]

/-- **Uniqueness of homogeneous Zassenhaus terms**: any two sequences `C₁, C₂` of homogeneous terms
`(Cᵢ n).IsHomogeneous n` (`n ≥ 2`) whose partial Zassenhaus products approximate `exp (X + Y)`
modulo `filtration (k + 1)` for all `1 ≤ k ≤ d` agree for all `2 ≤ n ≤ d`. -/
theorem eq_of_homogeneous_zassenhaus {X Y : WordSeries ι R} (hX : constantCoeff X = 0)
    (hY : constantCoeff Y = 0) {C₁ C₂ : ℕ → WordSeries ι R}
    (hC₁ : ∀ n, 2 ≤ n → (C₁ n).IsHomogeneous n)
    (hC₂ : ∀ n, 2 ≤ n → (C₂ n).IsHomogeneous n) {d : ℕ}
    (h₁ : ∀ k, 1 ≤ k → k ≤ d →
      exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) -
        zassenhausProd hX hY C₁ (fun n hn ↦ (hC₁ n hn).constantCoeff_eq_zero (by omega)) k ∈
          filtration (k + 1))
    (h₂ : ∀ k, 1 ≤ k → k ≤ d →
      exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) -
        zassenhausProd hX hY C₂ (fun n hn ↦ (hC₂ n hn).constantCoeff_eq_zero (by omega)) k ∈
          filtration (k + 1)) :
    ∀ n, 2 ≤ n → n ≤ d → C₁ n = C₂ n := by
  induction d with
  | zero => intro _ hn2 hnd; omega
  | succ d ih =>
    cases d with
    | zero => intro _ hn2 hnd; omega
    | succ d =>
      have hprev : ∀ n, 2 ≤ n → n ≤ d + 1 → C₁ n = C₂ n :=
        ih (fun k hk1 hkd ↦ h₁ k hk1 (by omega)) (fun k hk1 hkd ↦ h₂ k hk1 (by omega))
      intro n hn2 hnd
      rcases lt_or_eq_of_le hnd with hlt | rfl
      · exact hprev n hn2 (by omega)
      · set hC₁0 := fun (m : ℕ) (hm : 2 ≤ m) ↦ (hC₁ m hm).constantCoeff_eq_zero (by omega)
        set hC₂0 := fun (m : ℕ) (hm : 2 ≤ m) ↦ (hC₂ m hm).constantCoeff_eq_zero (by omega)
        have hPeq : zassenhausProd hX hY C₁ hC₁0 (d + 1) =
            zassenhausProd hX hY C₂ hC₂0 (d + 1) :=
          zassenhausProd_congr hX hY hC₁0 hC₂0 hprev
        set P := zassenhausProd hX hY C₁ hC₁0 (d + 1)
        set Q := zassenhausProdInv hX hY C₁ hC₁0 (d + 1)
        have hQP : Q * P = 1 := zassenhausProdInv_mul hX hY C₁ hC₁0 (d + 1)
        have hd1 := h₁ (d + 2) (by omega) le_rfl
        have hd2 := h₂ (d + 2) (by omega) le_rfl
        rw [zassenhausProd_succ_succ, ← hPeq] at hd2
        rw [zassenhausProd_succ_succ] at hd1
        have hPdiff :
            P * (exp (hC₁0 (d + 2) (by omega)) - exp (hC₂0 (d + 2) (by omega))) ∈
              filtration (d + 3) := by
          have heq :
              P * (exp (hC₁0 (d + 2) (by omega)) - exp (hC₂0 (d + 2) (by omega))) =
                (exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) -
                    P * exp (hC₂0 (d + 2) (by omega))) -
                  (exp (by simp [hX, hY] : constantCoeff (X + Y) = 0) -
                    P * exp (hC₁0 (d + 2) (by omega))) := by
            rw [mul_sub]
            abel
          rw [heq]
          exact sub_mem hd2 hd1
        have hexp_diff :
            exp (hC₁0 (d + 2) (by omega)) - exp (hC₂0 (d + 2) (by omega)) ∈
              filtration (d + 3) := by
          have hmul := mul_mem_filtration_left Q hPdiff
          rwa [← mul_assoc, hQP, one_mul] at hmul
        have hr1 :
            exp (hC₁0 (d + 2) (by omega)) - (1 + C₁ (d + 2)) ∈ filtration (d + 3) :=
          filtration_antitone (by omega : d + 3 ≤ 2 * (d + 2))
            (exp_sub_one_add_mem_filtration (hC₁ (d + 2) (by omega)).mem_filtration (by omega))
        have hr2 :
            exp (hC₂0 (d + 2) (by omega)) - (1 + C₂ (d + 2)) ∈ filtration (d + 3) :=
          filtration_antitone (by omega : d + 3 ≤ 2 * (d + 2))
            (exp_sub_one_add_mem_filtration (hC₂ (d + 2) (by omega)).mem_filtration (by omega))
        have hCdiff : C₁ (d + 2) - C₂ (d + 2) ∈ filtration (d + 3) := by
          have heq : C₁ (d + 2) - C₂ (d + 2) =
              (exp (hC₁0 (d + 2) (by omega)) - exp (hC₂0 (d + 2) (by omega))) -
                (exp (hC₁0 (d + 2) (by omega)) - (1 + C₁ (d + 2))) +
                (exp (hC₂0 (d + 2) (by omega)) - (1 + C₂ (d + 2))) := by
            abel
          rw [heq]
          exact add_mem (sub_mem hexp_diff hr1) hr2
        exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_mem_filtration_succ
          ((hC₁ (d + 2) (by omega)).sub (hC₂ (d + 2) (by omega))) hCdiff)

/-- **Existence and uniqueness of homogeneous Zassenhaus terms**: for homogeneous degree-$1$ word
series $X, Y \in R\langle\langle \iota \rangle\rangle$ over a commutative $\mathbb{Q}$-algebra $R$,
there exists a unique sequence $(C_n)_{n \in \mathbb{N}}$ with $C_n = 0$ for $n < 2$ and $C_n$
homogeneous of degree $n$ for $n \ge 2$ such that
$\exp(X + Y) \equiv \exp(X)\exp(Y)\exp(C_2)\cdots\exp(C_d) \pmod{\mathcal{F}_{d+1}}$ for all
$d \ge 1$. -/
theorem existsUnique_homogeneous_zassenhaus {X Y : WordSeries ι R}
    (hX : X.IsHomogeneous 1) (hY : Y.IsHomogeneous 1) :
    ∃! C : ℕ → WordSeries ι R,
      (∀ n, n < 2 → C n = 0) ∧
        ∃ hC : ∀ n, 2 ≤ n → (C n).IsHomogeneous n,
          ∀ d, 1 ≤ d →
            exp (by
                simp [hX.constantCoeff_eq_zero le_rfl, hY.constantCoeff_eq_zero le_rfl] :
                  constantCoeff (X + Y) = 0) -
              zassenhausProd (hX.constantCoeff_eq_zero le_rfl) (hY.constantCoeff_eq_zero le_rfl) C
                (fun n hn ↦ (hC n hn).constantCoeff_eq_zero (by omega)) d ∈
                filtration (d + 1) := by
  have hX0 : constantCoeff X = 0 := hX.constantCoeff_eq_zero le_rfl
  have hY0 : constantCoeff Y = 0 := hY.constantCoeff_eq_zero le_rfl
  refine ⟨zassenhausTerm hX0 hY0, ⟨fun _ hn ↦ zassenhausTerm_lt_two hX0 hY0 hn,
    fun _ hn ↦ isHomogeneous_zassenhausTerm hX0 hY0 hn,
    fun _ hd ↦ zassenhausProd_zassenhausTerm_sub_mem_filtration hX0 hY0 hd⟩, ?_⟩
  rintro C ⟨hClt, hChom, hCfil⟩
  funext n
  by_cases hn : n < 2
  · rw [hClt n hn, zassenhausTerm_lt_two hX0 hY0 hn]
  · have hn2 : 2 ≤ n := by omega
    exact eq_of_homogeneous_zassenhaus hX0 hY0 hChom
      (fun _ hm ↦ isHomogeneous_zassenhausTerm hX0 hY0 hm)
      (fun k hk1 _ ↦ hCfil k hk1)
      (fun k hk1 _ ↦ zassenhausProd_zassenhausTerm_sub_mem_filtration hX0 hY0 hk1)
      n hn2 le_rfl

private lemma exp_sub_quad_mem_filtration_three {U : WordSeries ι R} (hU : U ∈ filtration 1) :
    exp (mem_filtration_one_iff.mp hU) - (1 + U + algebraMap ℚ R (1 / 2) • U ^ 2) ∈
      filtration 3 := by
  rw [mem_filtration]
  intro w hw
  have hsum :
      ∑ k ∈ Finset.range (w.toList.length + 1),
          algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff w (U ^ k) =
        ∑ k ∈ Finset.range 3,
          algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff w (U ^ k) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk3 hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    have hmem : U ^ k ∈ filtration (k * 1) := pow_mem_filtration hU k
    rw [(mem_filtration _ _).mp hmem w (by omega), mul_zero]
  rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_add, coeff_add, coeff_smul, coeff_exp, hsum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]

omit [Algebra ℚ R] in
private lemma mul_sub_mul_mem_filtration {a₁ a₂ b₁ b₂ : WordSeries ι R} {m : ℕ}
    (ha : a₁ - a₂ ∈ filtration m) (hb : b₁ - b₂ ∈ filtration m) :
    a₁ * b₁ - a₂ * b₂ ∈ filtration m := by
  have heq : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
    rw [sub_mul, mul_sub]
    abel
  rw [heq]
  exact add_mem (mul_mem_filtration_right ha _) (mul_mem_filtration_left _ hb)

/-- Closed-form degree-$2$ homogeneous Zassenhaus exponent: for homogeneous degree-$1$ word series
$X, Y \in R\langle\langle \iota \rangle\rangle$ over a commutative $\mathbb{Q}$-algebra $R$,
$C_2(X, Y) = -\frac{1}{2}(X Y - Y X)$. -/
theorem zassenhausTerm_two {X Y : WordSeries ι R}
    (hX : X.IsHomogeneous 1) (hY : Y.IsHomogeneous 1) :
    zassenhausTerm (hX.constantCoeff_eq_zero le_rfl) (hY.constantCoeff_eq_zero le_rfl) 2 =
      algebraMap ℚ R (-1 / 2) • (X * Y - Y * X) := by
  have hX0 : constantCoeff X = 0 := hX.constantCoeff_eq_zero le_rfl
  have hY0 : constantCoeff Y = 0 := hY.constantCoeff_eq_zero le_rfl
  have hXf : X ∈ filtration 1 := hX.mem_filtration
  have hYf : Y ∈ filtration 1 := hY.mem_filtration
  set C₂ : WordSeries ι R := algebraMap ℚ R (-1 / 2) • (X * Y - Y * X)
  have hC₂hom : C₂.IsHomogeneous 2 := ((hX.mul hY).sub (hY.mul hX)).smul _
  set C : ℕ → WordSeries ι R := fun n ↦ if n = 2 then C₂ else zassenhausTerm hX0 hY0 n
  have hChom : ∀ n, 2 ≤ n → (C n).IsHomogeneous n := by
    intro n hn2
    dsimp only [C]
    split_ifs with h2
    · subst h2
      exact hC₂hom
    · exact isHomogeneous_zassenhausTerm hX0 hY0 hn2
  have hprod2 :
      exp (by simp [hX0, hY0] : constantCoeff (X + Y) = 0) -
          zassenhausProd hX0 hY0 C (fun n hn ↦ (hChom n hn).constantCoeff_eq_zero (by omega)) 2 ∈
        filtration 3 := by
    set h := algebraMap ℚ R (1 / 2)
    set A := 1 + X + h • X ^ 2
    set B := 1 + Y + h • Y ^ 2
    set D := 1 + C₂
    have hE_XY :
        exp (by simp [hX0, hY0] : constantCoeff (X + Y) = 0) - (1 + (X + Y) + h • (X + Y) ^ 2) ∈
          filtration 3 :=
      exp_sub_quad_mem_filtration_three (add_mem hXf hYf)
    have hE_X : exp hX0 - A ∈ filtration 3 := exp_sub_quad_mem_filtration_three hXf
    have hE_Y : exp hY0 - B ∈ filtration 3 := exp_sub_quad_mem_filtration_three hYf
    have hC2_eq : C 2 = C₂ := rfl
    have hC₂0 : constantCoeff C₂ = 0 := hC₂hom.constantCoeff_eq_zero (by decide)
    have hE_C : exp (by rw [hC2_eq]; exact hC₂0 : constantCoeff (C 2) = 0) - D ∈ filtration 3 := by
      rw [exp_congr hC2_eq (hg := hC₂0)]
      exact filtration_antitone (by decide : 3 ≤ 2 * 2)
        (exp_sub_one_add_mem_filtration hC₂hom.mem_filtration (by decide))
    have hP_approx :
        zassenhausProd hX0 hY0 C (fun n hn ↦ (hChom n hn).constantCoeff_eq_zero (by omega)) 2 -
            A * B * D ∈ filtration 3 := by
      rw [zassenhausProd_succ_succ, zassenhausProd_one]
      exact mul_sub_mul_mem_filtration (mul_sub_mul_mem_filtration hE_X hE_Y) hE_C
    have hhX2f : h • X ^ 2 ∈ filtration 2 := by
      rw [pow_two]
      exact ((hX.mul hX).smul h).mem_filtration
    have hhY2f : h • Y ^ 2 ∈ filtration 2 := by
      rw [pow_two]
      exact ((hY.mul hY).smul h).mem_filtration
    set M := X + Y + h • X ^ 2 + X * Y + h • Y ^ 2
    have hAB : A * B - (1 + M) ∈ filtration 3 := by
      have heq : A * B - (1 + M) =
          X * (h • Y ^ 2) + (h • X ^ 2) * Y + (h • X ^ 2) * (h • Y ^ 2) := by
        simp only [A, B, M]
        simp only [add_mul, mul_add, one_mul, mul_one]
        abel
      rw [heq]
      have ht1 : X * (h • Y ^ 2) ∈ filtration 3 := by simpa using mul_mem_filtration hXf hhY2f
      have ht2 : (h • X ^ 2) * Y ∈ filtration 3 := by simpa using mul_mem_filtration hhX2f hYf
      have ht3 : (h • X ^ 2) * (h • Y ^ 2) ∈ filtration 3 :=
        filtration_antitone (by decide : 3 ≤ 2 + 2) (mul_mem_filtration hhX2f hhY2f)
      exact add_mem (add_mem ht1 ht2) ht3
    have hMf : M ∈ filtration 1 := by
      refine add_mem (add_mem (add_mem (add_mem hXf hYf)
        (filtration_antitone (by decide : 1 ≤ 2) hhX2f))
        (filtration_antitone (by decide : 1 ≤ 1 + 1) (mul_mem_filtration hXf hYf)))
        (filtration_antitone (by decide : 1 ≤ 2) hhY2f)
    have hABD : A * B * D - (1 + M + C₂) ∈ filtration 3 := by
      have h1 : (A * B - (1 + M)) * D ∈ filtration 3 := mul_mem_filtration_right hAB D
      have h2 : M * C₂ ∈ filtration 3 := by
        simpa using mul_mem_filtration hMf hC₂hom.mem_filtration
      have heq : A * B * D - (1 + M + C₂) = (A * B - (1 + M)) * D + M * C₂ := by
        simp only [D]
        simp only [sub_mul, mul_add, add_mul, mul_one, one_mul]
        abel
      rw [heq]
      exact add_mem h1 h2
    have hident : 1 + (X + Y) + h • (X + Y) ^ 2 = 1 + M + C₂ := by
      have hsum : h + h = 1 := by
        have hq : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
        simpa [h, map_add, map_one] using congrArg (algebraMap ℚ R) hq
      have hneg : algebraMap ℚ R (-1 / 2) = -h := by
        have hq : (-1 / 2 : ℚ) = -(1 / 2) := by norm_num
        simpa [h, map_neg] using congrArg (algebraMap ℚ R) hq
      have hxy : X * Y = h • (X * Y) + h • (X * Y) := by
        rw [← add_smul, hsum, one_smul]
      have hM_eq : M = X + Y + h • (X * X) + (h • (X * Y) + h • (X * Y)) + h • (Y * Y) := by
        simp only [M, pow_two]
        rw [← hxy]
      have hC₂_eq : C₂ = -(h • (X * Y)) + h • (Y * X) := by
        simp only [C₂, hneg, neg_smul, smul_sub]
        abel
      rw [hM_eq, hC₂_eq]
      simp only [pow_two, add_mul, mul_add, smul_add]
      abel
    rw [← hident] at hABD
    have hcomb :
        exp (by simp [hX0, hY0] : constantCoeff (X + Y) = 0) -
            zassenhausProd hX0 hY0 C
              (fun n hn ↦ (hChom n hn).constantCoeff_eq_zero (by omega)) 2 =
          (exp (by simp [hX0, hY0] : constantCoeff (X + Y) = 0) -
              (1 + (X + Y) + h • (X + Y) ^ 2)) -
            (zassenhausProd hX0 hY0 C
                (fun n hn ↦ (hChom n hn).constantCoeff_eq_zero (by omega)) 2 - A * B * D) -
            (A * B * D - (1 + (X + Y) + h • (X + Y) ^ 2)) := by
      abel
    rw [hcomb]
    exact sub_mem (sub_mem hE_XY hP_approx) hABD
  have huniq := eq_of_homogeneous_zassenhaus hX0 hY0
    (fun _ hm ↦ isHomogeneous_zassenhausTerm hX0 hY0 hm) hChom
    (fun k hk1 _ ↦ zassenhausProd_zassenhausTerm_sub_mem_filtration hX0 hY0 hk1)
    (fun k hk1 hk2 ↦ by
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · simpa using exp_add_sub_mul_exp_mem_filtration_two hX0 hY0
      · exact hprod2)
    2 le_rfl le_rfl
  exact huniq

end HomogeneousZassenhaus

end TauCeti.WordSeries

/-! ### Part 2: Concrete Noncommuting Word-Series Witness -/

namespace FormalTimeSeries

open TauCeti TauCeti.WordSeries

/-- Concrete noncommutative Zassenhaus witness in `WordSeries (Fin 2) ℚ`: the unique degree-$2$
homogeneous Zassenhaus term of `(X 0, X 1)` is nonzero. -/
theorem zassenhausTerm_two_X_zero_one_ne_zero :
    zassenhausTerm (constantCoeff_X (0 : Fin 2) : constantCoeff (X 0 : WordSeries (Fin 2) ℚ) = 0)
      (constantCoeff_X (1 : Fin 2)) 2 ≠ 0 := by
  intro h0
  set hX0 : constantCoeff (X (0 : Fin 2) : WordSeries (Fin 2) ℚ) = 0 := constantCoeff_X 0
  set hY0 : constantCoeff (X (1 : Fin 2) : WordSeries (Fin 2) ℚ) = 0 := constantCoeff_X 1
  have hfil := zassenhausProd_zassenhausTerm_sub_mem_filtration hX0 hY0 (d := 2) (by decide)
  have hprod2 :
      zassenhausProd hX0 hY0 (zassenhausTerm hX0 hY0)
          (fun _ hn ↦ constantCoeff_zassenhausTerm hX0 hY0 hn) 2 =
        exp hX0 * exp hY0 * exp (constantCoeff_zassenhausTerm hX0 hY0 le_rfl) := by rfl
  rw [hprod2] at hfil
  have hexp0 :
      exp (constantCoeff_zassenhausTerm hX0 hY0 (le_rfl : 2 ≤ 2)) = 1 := by
    rw [exp_congr h0 (hg := map_zero constantCoeff)]
    ext w
    rw [coeff_exp, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [zero_pow hk0, coeff_zero, mul_zero]
    · simp
  rw [hexp0, mul_one] at hfil
  have hw_len : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1).toList.length < 3 := by decide
  have hc := (mem_filtration _ _).mp hfil (FreeMonoid.of 0 * FreeMonoid.of 1) hw_len
  rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_exp_X_add_X_zero_one_rat,
    coeff_exp_X_mul_exp_X_zero_one_rat] at hc
  norm_num at hc

end FormalTimeSeries

end
