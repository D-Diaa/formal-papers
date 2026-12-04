/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LSeries.Classical
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.ModularForms.EisensteinLFunction
public import PaperLib.NumberTheory.ModularForms.HeckeCoordinates
public import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import PaperLib.NumberTheory.ModularForms.CrossStackInterop.EisensteinRankinCohen
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform

/-!
# Cross-Stack Bridges: Hecke Euler Factors, Eisenstein L-Series, Dirichlet Twists, and Eta Values

This module provides cross-stack `L`-series and Mellin-transform interoperability bridges linking
the formal and analytic degree-two Euler products of Hecke eigenforms and newforms
(`TauCeti.NumberTheory.ModularForms.Newforms` and `PaperLib.NumberTheory.ModularForms`), the
Riemann-zeta factorization and sharp convergence abscissa of classical Eisenstein Dirichlet series
(`PaperLib.NumberTheory.LSeries.Classical` and `EisensteinRankinCohen`), character
twists and primitive conductor pullbacks for Dirichlet `L`-series
(`TauCeti.NumberTheory.DirichletCharacter`), and even-integer special-value identities uniting the
Dirichlet eta function, the Fermi–Dirac Mellin integral, the Riemann zeta function, and Eisenstein
Fourier coefficients (`PaperLib.NumberTheory.LSeries.DirichletEta.Basic`).

## Main declarations

- `PaperLib.NumberTheory.LSeries.ModularInterop.heckeEulerDenom`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.heckeEulerDenom_mul_mk_eq_one_iff`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.heckeMultiplicative_iff_eulerProduct_coeff`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.LSeries_eulerProduct_hasProd_of_heckeRecursion`:
  formal power-series denominator $1 - A X + B X^2$, exact equivalence between normalized coprime
  multiplicativity with three-term prime-power Hecke recursion and degree-two local Euler-factor
  inversion, and unconditionally proved analytic Euler products on the absolute-convergence domain.
- `PaperLib.NumberTheory.LSeries.ModularInterop.eigenform_LSeries_eulerProduct_hasProd`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.eigenform_L_eulerProduct_hasProd`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.newform_LSeries_eulerProduct_hasProd`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.newform_L_eulerProduct_hasProd`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.discriminant_LSeries_eulerProduct_hasProd`:
  degree-two Euler products for normalized `HeckeRing.GL2.Eigenform`s, `HeckeRing.GL2.Newform`s,
  and Ramanujan's level-one weight-$12$ discriminant eigenform.
- `PaperLib.NumberTheory.LSeries.ModularInterop.LSeriesSummable_E_qExpansion_coeff_iff`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.abscissaOfAbsConv_E_qExpansion_coeff`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.eisensteinLSeries_eq_zeta_mul_shiftedZeta`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.L_E_eq_zeta_mul_shiftedZeta`:
  sharp abscissa $\sigma_a = k$ and exact factorization
  $L(E_k, s) = -(2k / B_k)\,\zeta(s)\,\zeta(s - k + 1)$ for level-one Eisenstein series.
- `PaperLib.NumberTheory.LSeries.ModularInterop.dirichletChar_twistedLSeries_eulerFactor`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.LSeries_eq_primitiveCharacter_mul_eulerFactors`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.LFunction_eq_primitiveCharacter_mul_eulerFactors`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.LFunction_eq_zero_iff_primitiveCharacter`:
  character-twisted Eisenstein divisor-sum Euler products and primitive-conductor `L`-series and
  `L`-function pullback formulas.
- `PaperLib.NumberTheory.LSeries.ModularInterop.dirichletEta_zeta_eisenstein_specialValue`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.integral_fermiDirac_even_eq_div_E_coeff_one`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.qExpansion_coeff_one_E_four`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.dirichletEta_four`,
  `PaperLib.NumberTheory.LSeries.ModularInterop.integral_fermiDirac_three`:
  even-integer bridge between $\eta(2m)$, $\zeta(2m)$, the Fermi–Dirac Mellin integral, and the
  first Fourier coefficient of $E_{2m}$, with concrete weight-$4$ evaluations.
-/

public noncomputable section

open Complex CongruenceSubgroup EisensteinSeries Filter Matrix.SpecialLinearGroup MeasureTheory
open UpperHalfPlane hiding I
open PaperLib.DirichletEta
open scoped LSeries.notation MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.LSeries.ModularInterop

/-! ### 1. Formal and Analytic Degree-Two Hecke Euler Factors -/

/-- The degree-two formal Hecke Euler denominator polynomial $1 - A X + B X^2 \in \mathbb{C}[[X]]$
with trace parameter $A \in \mathbb{C}$ and determinant parameter $B \in \mathbb{C}$. -/
def heckeEulerDenom (A B : ℂ) : PowerSeries ℂ :=
  1 - A • PowerSeries.X + B • PowerSeries.X ^ 2

/-- Definitional unfolding of `heckeEulerDenom`. -/
theorem heckeEulerDenom_def (A B : ℂ) :
    heckeEulerDenom A B = 1 - A • PowerSeries.X + B • PowerSeries.X ^ 2 := by
  rw [heckeEulerDenom]

/-- Zeroth formal coefficient of `heckeEulerDenom A B`. -/
@[simp]
theorem coeff_zero_heckeEulerDenom (A B : ℂ) :
    (heckeEulerDenom A B).coeff 0 = 1 := by
  rw [heckeEulerDenom_def, sq]
  simp

/-- First formal coefficient of `heckeEulerDenom A B`. -/
@[simp]
theorem coeff_one_heckeEulerDenom (A B : ℂ) :
    (heckeEulerDenom A B).coeff 1 = -A := by
  rw [heckeEulerDenom_def, sq]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- Second formal coefficient of `heckeEulerDenom A B`. -/
@[simp]
theorem coeff_two_heckeEulerDenom (A B : ℂ) :
    (heckeEulerDenom A B).coeff 2 = B := by
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [heckeEulerDenom_def, sq, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    h2, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- All coefficients of `heckeEulerDenom A B` in degree at least $3$ vanish. -/
@[simp]
theorem coeff_add_three_heckeEulerDenom (A B : ℂ) (n : ℕ) :
    (heckeEulerDenom A B).coeff (n + 3) = 0 := by
  have h3 : n + 3 = (n + 2) + 1 := rfl
  have h2 : n + 2 = (n + 1) + 1 := rfl
  rw [heckeEulerDenom_def, sq, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    h3, PowerSeries.coeff_succ_X_mul, h2, PowerSeries.coeff_X]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

private lemma coeff_heckeEulerDenom_mul_mk_zero (A B : ℂ) (c : ℕ → ℂ) :
    (heckeEulerDenom A B * PowerSeries.mk c).coeff 0 = c 0 := by
  rw [heckeEulerDenom_def, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, sq,
    mul_assoc, map_add, map_sub, map_smul, map_smul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_zero_X_mul]
  simp

private lemma coeff_heckeEulerDenom_mul_mk_one (A B : ℂ) (c : ℕ → ℂ) :
    (heckeEulerDenom A B * PowerSeries.mk c).coeff 1 = c 1 - A * c 0 := by
  have h1 : (1 : ℕ) = 0 + 1 := rfl
  rw [heckeEulerDenom_def, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, sq,
    mul_assoc, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  simp

private lemma coeff_heckeEulerDenom_mul_mk_add_two (A B : ℂ) (c : ℕ → ℂ) (r : ℕ) :
    (heckeEulerDenom A B * PowerSeries.mk c).coeff (r + 2) =
      c (r + 2) - A * c (r + 1) + B * c r := by
  have hr2 : r + 2 = (r + 1) + 1 := rfl
  rw [heckeEulerDenom_def, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, sq,
    mul_assoc, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hr2,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  simp

/-- **Local formal Hecke Euler-factor equivalence**: a formal power series $\sum_{r \ge 0} c_r X^r$
is the multiplicative inverse of $1 - A X + B X^2$ in $\mathbb{C}[[X]]$ if and only if $c_0 = 1$,
$c_1 = A$, and $c_{r+2} = A c_{r+1} - B c_r$ for all $r \in \mathbb{N}$. -/
theorem heckeEulerDenom_mul_mk_eq_one_iff (A B : ℂ) (c : ℕ → ℂ) :
    heckeEulerDenom A B * PowerSeries.mk c = 1 ↔
      c 0 = 1 ∧ c 1 = A ∧ ∀ r : ℕ, c (r + 2) = A * c (r + 1) - B * c r := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h
    have h0 : c 0 = 1 := by
      have := h 0
      rwa [coeff_heckeEulerDenom_mul_mk_zero, PowerSeries.coeff_one, ite_eq_left rfl] at this
    have h1 : c 1 = A := by
      have := h 1
      rw [coeff_heckeEulerDenom_mul_mk_one, h0, mul_one, PowerSeries.coeff_one,
        ite_eq_right one_ne_zero, sub_eq_zero] at this
      exact this
    refine ⟨h0, h1, fun r ↦ ?_⟩
    have hr := h (r + 2)
    rw [coeff_heckeEulerDenom_mul_mk_add_two, PowerSeries.coeff_one,
      ite_eq_right (by omega : r + 2 ≠ 0)] at hr
    linear_combination hr
  · rintro ⟨h0, h1, hrec⟩ n
    rcases n with _ | _ | r
    · rw [coeff_heckeEulerDenom_mul_mk_zero, h0, PowerSeries.coeff_one, ite_eq_left rfl]
    · rw [coeff_heckeEulerDenom_mul_mk_one, h0, h1, mul_one, sub_self, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero 0)]
    · rw [coeff_heckeEulerDenom_mul_mk_add_two, hrec r, PowerSeries.coeff_one,
        ite_eq_right (by omega : r + 2 ≠ 0)]
      ring

/-- **Global Hecke recursion–Euler factor equivalence**: an arithmetic sequence $a : \mathbb{N} \to
\mathbb{C}$ satisfies $a(1) = 1$, coprime multiplicativity on positive integers, and the prime-power
Hecke recursion $a(p^{r+2}) = a(p) a(p^{r+1}) - \chi(p) p^{k-1} a(p^r)$ for every prime $p$ if and
only if it is coprime-multiplicative on positive integers and for every prime $p$ the prime-power
generating series $\sum_{r \ge 0} a(p^r) X^r$ is the formal inverse of
$1 - a(p) X + \chi(p) p^{k-1} X^2$. -/
theorem heckeMultiplicative_iff_eulerProduct_coeff
    (a : ℕ → ℂ) {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℤ) :
    (a 1 = 1 ∧
      (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → a (m * n) = a m * a n) ∧
      ∀ {p : ℕ}, p.Prime → ∀ r : ℕ,
        a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - χ p * (p : ℂ) ^ (k - 1) * a (p ^ r)) ↔
    ((∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → a (m * n) = a m * a n) ∧
      ∀ {p : ℕ}, p.Prime →
        heckeEulerDenom (a p) (χ p * (p : ℂ) ^ (k - 1)) *
          PowerSeries.mk (fun r ↦ a (p ^ r)) = 1) := by
  constructor
  · rintro ⟨ha1, hmul, hrec⟩
    refine ⟨hmul, fun hp ↦ (heckeEulerDenom_mul_mk_eq_one_iff _ _ _).mpr ?_⟩
    exact ⟨by simpa using ha1, by simp, fun r ↦ hrec hp r⟩
  · rintro ⟨hmul, heuler⟩
    have ha1 : a 1 = 1 := by
      have h2 := (heckeEulerDenom_mul_mk_eq_one_iff _ _ _).mp (heuler Nat.prime_two)
      simpa using h2.1
    refine ⟨ha1, hmul, fun hp r ↦ ?_⟩
    exact ((heckeEulerDenom_mul_mk_eq_one_iff _ _ _).mp (heuler hp)).2.2 r

/-- Analytic local degree-two summation identity: if $c_0 = 1$, $c_1 = A$,
$c_{r+2} = A c_{r+1} - B c_r$, and $\sum_{r=0}^\infty c_r z^r$ is summable, then
$(1 - A z + B z^2) \sum_{r=0}^\infty c_r z^r = 1$. -/
theorem mul_tsum_eq_one_of_heckeRecursion {A B z : ℂ} {c : ℕ → ℂ}
    (hc0 : c 0 = 1) (hc1 : c 1 = A)
    (hrec : ∀ r : ℕ, c (r + 2) = A * c (r + 1) - B * c r)
    (hsum : Summable (fun r : ℕ ↦ c r * z ^ r)) :
    (1 - A * z + B * z ^ 2) * (∑' r : ℕ, c r * z ^ r) = 1 := by
  let g : ℕ → ℂ := fun r ↦ c r * z ^ r
  have hg : Summable g := hsum
  have hg1 : Summable (fun r : ℕ ↦ g (r + 1)) := (summable_nat_add_iff 1).mpr hg
  have hg2 : Summable (fun r : ℕ ↦ g (r + 2)) := (summable_nat_add_iff 2).mpr hg
  have hS1 : (∑' r : ℕ, g r) = 1 + ∑' r : ℕ, g (r + 1) := by
    rw [hg.tsum_eq_zero_add]
    simp [g, hc0]
  have hS2 : (∑' r : ℕ, g (r + 1)) = A * z + ∑' r : ℕ, g (r + 2) := by
    rw [hg1.tsum_eq_zero_add]
    simp [g, hc1]
  have htail : (∑' r : ℕ, g (r + 2)) - A * z * (∑' r : ℕ, g (r + 1)) +
      B * z ^ 2 * (∑' r : ℕ, g r) = 0 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← hg2.tsum_sub (hg1.mul_left (A * z)),
      ← (hg2.sub (hg1.mul_left (A * z))).tsum_add (hg.mul_left (B * z ^ 2))]
    convert tsum_zero with r
    dsimp only [g]
    rw [hrec r]
    ring
  calc
    (1 - A * z + B * z ^ 2) * (∑' r : ℕ, g r)
        = (∑' r : ℕ, g r) - A * z * (∑' r : ℕ, g r) + B * z ^ 2 * (∑' r : ℕ, g r) := by ring
    _ = (1 + (A * z + ∑' r : ℕ, g (r + 2))) - A * z * (1 + ∑' r : ℕ, g (r + 1)) +
          B * z ^ 2 * (∑' r : ℕ, g r) := by
        conv_lhs =>
           enter [1, 1]
           rw [hS1, hS2]
        conv_lhs =>
           enter [1, 2, 2]
           rw [hS1]
    _ = 1 + ((∑' r : ℕ, g (r + 2)) - A * z * (∑' r : ℕ, g (r + 1)) +
          B * z ^ 2 * (∑' r : ℕ, g r)) := by ring
    _ = 1 := by rw [htail, add_zero]

/-- Whenever $\sum_{r=0}^\infty c_r z^r$ converges for a sequence satisfying the Hecke three-term
recursion with parameters $(A, B)$, the quadratic denominator $1 - A z + B z^2$ is nonzero. -/
theorem heckeEulerFactor_ne_zero_of_summable {A B z : ℂ} {c : ℕ → ℂ}
    (hc0 : c 0 = 1) (hc1 : c 1 = A)
    (hrec : ∀ r : ℕ, c (r + 2) = A * c (r + 1) - B * c r)
    (hsum : Summable (fun r : ℕ ↦ c r * z ^ r)) :
    1 - A * z + B * z ^ 2 ≠ 0 :=
  left_ne_zero_of_mul_eq_one (mul_tsum_eq_one_of_heckeRecursion hc0 hc1 hrec hsum)

/-- Analytic evaluation $\sum_{r=0}^\infty c_r z^r = (1 - A z + B z^2)^{-1}$ under summability of
the prime-power series. -/
theorem tsum_eq_inv_heckeEulerFactor_of_summable {A B z : ℂ} {c : ℕ → ℂ}
    (hc0 : c 0 = 1) (hc1 : c 1 = A)
    (hrec : ∀ r : ℕ, c (r + 2) = A * c (r + 1) - B * c r)
    (hsum : Summable (fun r : ℕ ↦ c r * z ^ r)) :
    (∑' r : ℕ, c r * z ^ r) = (1 - A * z + B * z ^ 2)⁻¹ := by
  have hmul := mul_tsum_eq_one_of_heckeRecursion hc0 hc1 hrec hsum
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma natCast_pow_cpow_neg (p r : ℕ) (s : ℂ) :
    ((p ^ r : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (p ^ r), ← Complex.ofReal_natCast p,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s),
      Complex.ofReal_natCast (p ^ r), Complex.ofReal_natCast p, ih, pow_succ]

private lemma prime_cpow_k_sub_one_mul_sq {p : ℕ} (hp : p.Prime) (k : ℤ) (s : ℂ) :
    (p : ℂ) ^ (k - 1) * ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [sq, ← Complex.cpow_add _ _ hp0, ← Complex.cpow_intCast (p : ℂ) (k - 1),
    ← Complex.cpow_add _ _ hp0]
  congr 1
  push_cast
  ring

private lemma term_prime_pow_eq_mul_cpow_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) (r : ℕ) :
    LSeries.term a s (p ^ r) = a (p ^ r) * ((p : ℂ) ^ (-s)) ^ r := by
  have hpr : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  rw [LSeries.term_of_ne_zero hpr, div_eq_mul_inv, ← Complex.cpow_neg, natCast_pow_cpow_neg]

/-- **Analytic degree-two Euler product (`HasProd`)**: for any sequence $a : \mathbb{N} \to
\mathbb{C}$ satisfying $a(1) = 1$, coprime multiplicativity, and the prime-power Hecke recursion
with character $\chi$ and weight $k$, at every $s \in \mathbb{C}$ with `LSeriesSummable a s` the
product of $(1 - a(p) p^{-s} + \chi(p) p^{k - 1 - 2s})^{-1}$ over all primes converges to
`LSeries a s`. -/
theorem LSeries_eulerProduct_hasProd_of_heckeRecursion
    (a : ℕ → ℂ) {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℤ) {s : ℂ}
    (ha1 : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → a (m * n) = a m * a n)
    (hrec : ∀ {p : ℕ}, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - χ p * (p : ℂ) ^ (k - 1) * a (p ^ r))
    (hsum : LSeriesSummable a s) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - a p * (p : ℂ) ^ (-s) + χ p * (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))⁻¹)
      (LSeries a s) := by
  let t : ℕ → ℂ := LSeries.term a s
  have ht1 : t 1 = 1 := by
    simp [t, ha1]
  have htmul : ∀ {m n : ℕ}, Nat.Coprime m n → t (m * n) = t m * t n := by
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · simp [t]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [t]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [t, LSeries.term_of_ne_zero hmn0, LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn]
    rw [hmul hm hn hmn, Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s, div_mul_div_comm]
  have hprod := EulerProduct.eulerProduct_hasProd ht1 htmul (summable_norm_iff.mpr hsum)
    (LSeries.term_zero (f := a) (s := s))
  refine hprod.congr_fun fun p ↦ ?_
  have hp_term : (fun e : ℕ ↦ t ((p : ℕ) ^ e)) =
      fun e : ℕ ↦ a ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e :=
    funext (term_prime_pow_eq_mul_cpow_pow a p.prop s)
  have hp_sum : Summable (fun e : ℕ ↦ a ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e) := by
    rw [← hp_term]
    exact hsum.comp_injective (Nat.pow_right_injective p.prop.one_lt)
  rw [show (∑' e : ℕ, t ((p : ℕ) ^ e)) =
      ∑' e : ℕ, a ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e by rw [hp_term],
    tsum_eq_inv_heckeEulerFactor_of_summable (by simpa using ha1) (by simp)
      (fun r ↦ hrec p.prop r) hp_sum]
  congr 2
  rw [mul_assoc, prime_cpow_k_sub_one_mul_sq p.prop k s]

/-- Infinite-product (`∏'`) form of `LSeries_eulerProduct_hasProd_of_heckeRecursion`. -/
theorem LSeries_eulerProduct_tprod_of_heckeRecursion
    (a : ℕ → ℂ) {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℤ) {s : ℂ}
    (ha1 : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n → a (m * n) = a m * a n)
    (hrec : ∀ {p : ℕ}, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - χ p * (p : ℂ) ^ (k - 1) * a (p ^ r))
    (hsum : LSeriesSummable a s) :
    (∏' p : Nat.Primes,
      (1 - a p * (p : ℂ) ^ (-s) + χ p * (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))⁻¹) =
      LSeries a s :=
  (LSeries_eulerProduct_hasProd_of_heckeRecursion a χ k ha1 hmul hrec hsum).tprod_eq

/-! ### 2. Eigenform, Newform, and Discriminant Euler Products -/

/-- Every normalized full Hecke eigenform $f \in S_k(\Gamma_1(N), \chi)$ satisfies the formal
degree-two local Euler-factor identity at every prime $p$ (good or dividing $N$). -/
theorem eigenform_heckeEulerDenom_mul_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) {p : ℕ} (hp : p.Prime) :
    heckeEulerDenom ((qExpansion 1 f.toCuspForm).coeff p)
      ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1)) *
      PowerSeries.mk (fun r ↦ (qExpansion 1 f.toCuspForm).coeff (p ^ r)) = 1 := by
  refine ((heckeMultiplicative_iff_eulerProduct_coeff
    (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n)
    (MulChar.ofUnitHom f.χ) k).mp ?_).2 hp
  exact ⟨h₁, fun _ _ hmn ↦ f.qExpansion_coeff_mul h₁ hmn,
    fun hq r ↦ f.qExpansion_coeff_prime_pow_add_two h₁ hq r⟩

/-- **Degree-two Euler product for normalized full Hecke eigenforms (`LSeries`)**: for every
normalized $f \in S_k(\Gamma_1(N), \chi)$ and $\mathrm{Re}(s) > (k + 1) / 2$, the Euler product
converges to the Fourier-coefficient Dirichlet series of $f$. -/
theorem eigenform_LSeries_eulerProduct_hasProd {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) {s : ℂ}
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p *
            (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))⁻¹)
      (LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s) := by
  have hsum : LSeriesSummable (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s := by
    have h := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs
    rwa [strictWidthInfty_Gamma1] at h
  exact LSeries_eulerProduct_hasProd_of_heckeRecursion
    (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (MulChar.ofUnitHom f.χ) k h₁
    (fun _ _ hmn ↦ f.qExpansion_coeff_mul h₁ hmn)
    (fun hp r ↦ f.qExpansion_coeff_prime_pow_add_two h₁ hp r) hsum

/-- **Degree-two Euler product for `ModularForm.L` of a normalized full Hecke eigenform**: on
$\mathrm{Re}(s) > k / 2 + 1$ ($k > 0$), the Euler product converges to `ModularForm.L hk f s`. -/
theorem eigenform_L_eulerProduct_hasProd {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Eigenform N k)
    (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) {s : ℂ}
    (hs : (k : ℝ) / 2 + 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p *
            (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))⁻¹)
      (ModularForm.L hk f.toCuspForm s) := by
  have hL : LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s =
      ModularForm.L hk f.toCuspForm s := by
    have h := CuspForm.LSeries_qExpansion_coeff_eq hk f.toCuspForm hs
    simpa [strictWidthInfty_Gamma1] using h
  rw [← hL]
  exact eigenform_LSeries_eulerProduct_hasProd f h₁ (by linarith)

/-- **Degree-two Euler product for every `HeckeRing.GL2.Newform` (`LSeries`)** on
$\mathrm{Re}(s) > (k + 1) / 2$, including bad primes dividing $N$. -/
theorem newform_LSeries_eulerProduct_hasProd {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {s : ℂ}
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p *
            (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))⁻¹)
      (LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s) := by
  simpa using eigenform_LSeries_eulerProduct_hasProd f.toEigenform
    f.toEigenform_qExpansion_coeff_one hs

/-- **Degree-two Euler product for `ModularForm.L` of a `HeckeRing.GL2.Newform`** on
$\mathrm{Re}(s) > k / 2 + 1$ ($k > 0$). -/
theorem newform_L_eulerProduct_hasProd {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform N k) {s : ℂ}
    (hs : (k : ℝ) / 2 + 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p *
            (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))⁻¹)
      (ModularForm.L hk f.toCuspForm s) := by
  simpa using eigenform_L_eulerProduct_hasProd hk f.toEigenform
    f.toEigenform_qExpansion_coeff_one hs

/-- **Ramanujan–Mordell Euler product witness for $\Delta$**: for $\mathrm{Re}(s) > 13 / 2$,
$\prod_p (1 - \tau(p) p^{-s} + p^{11 - 2s})^{-1}$ converges to the Ramanujan-tau Dirichlet series
of `CuspForm.discriminant`. -/
theorem discriminant_LSeries_eulerProduct_hasProd {s : ℂ} (hs : (13 : ℝ) / 2 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 CuspForm.discriminant).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ ((11 : ℂ) - 2 * s))⁻¹)
      (LSeries (fun n ↦ (qExpansion 1 CuspForm.discriminant).coeff n) s) := by
  have hcoe : (TauCeti.discriminantEigenform.toCuspForm : ℍ → ℂ) =
      (CuspForm.discriminant : ℍ → ℂ) := TauCeti.coe_discriminantEigenform
  have h1 : (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff 1 = 1 := by
    rw [TauCeti.coe_discriminantEigenform]
    exact ModularForm.discriminant_qExpansion_coeff_one
  have hprod := eigenform_LSeries_eulerProduct_hasProd TauCeti.discriminantEigenform h1
    (by norm_num at hs ⊢; exact hs)
  have hL : LSeries (fun n ↦ (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff n) s =
      LSeries (fun n ↦ (qExpansion 1 CuspForm.discriminant).coeff n) s := by
    congr 1 with n
    exact congrArg (fun g : ℍ → ℂ ↦ (qExpansion 1 g).coeff n) hcoe
  rw [hL] at hprod
  refine hprod.congr_fun fun p ↦ ?_
  have hp_coeff : (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff p =
      (qExpansion 1 CuspForm.discriminant).coeff p :=
    congrArg (fun g : ℍ → ℂ ↦ (qExpansion 1 g).coeff p) hcoe
  have hχ : (MulChar.ofUnitHom TauCeti.discriminantEigenform.χ : DirichletCharacter ℂ 1) p = 1 := by
    rw [TauCeti.discriminantEigenform_χ]
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  rw [hp_coeff, hχ, one_mul]
  norm_num

/-! ### 3. Eisenstein L-Series Factorization and Sharp Abscissa -/

private lemma term_E_qExpansion_coeff_eq {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m ↦ (qExpansion 1 (ModularForm.E hk)).coeff m) s n =
      -(2 * (k : ℂ) / (bernoulli k : ℂ)) *
        LSeries.term ↗(ArithmeticFunction.sigma (k - 1)) s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, E_qExpansion_coeff hk hk2 n,
      ite_eq_right hn, mul_div_assoc]

/-- **Sharp absolute-convergence criterion for $L(E_k, s)$**: for every even weight $k \ge 3$,
the Fourier-coefficient Dirichlet series of `ModularForm.E hk` converges absolutely at $s$ if and
only if $\mathrm{Re}(s) > k$. -/
theorem LSeriesSummable_E_qExpansion_coeff_iff {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {s : ℂ} :
    LSeriesSummable (fun n ↦ (qExpansion 1 (ModularForm.E hk)).coeff n) s ↔ (k : ℝ) < s.re := by
  have hc_ne : -(2 * (k : ℂ) / (bernoulli k : ℂ)) ≠ 0 := by
    have hBk : (bernoulli k : ℂ) ≠ 0 := mod_cast
      (PaperLib.NumberTheory.ModularForms.CrossStackInterop.bernoulli_even_ne_zero
        (by omega) hk2)
    have hk0 : (2 * (k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    exact neg_ne_zero.mpr (div_ne_zero hk0 hBk)
  rw [LSeriesSummable, funext (term_E_qExpansion_coeff_eq hk hk2 s),
    summable_mul_left_iff hc_ne, ← LSeriesSummable,
    ArithmeticFunction.LSeriesSummable_sigma_iff, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of the Fourier-coefficient Dirichlet series of
`ModularForm.E hk` ($k \ge 3$ even) is $k$. -/
theorem abscissaOfAbsConv_E_qExpansion_coeff {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 (ModularForm.E hk)).coeff n) = k := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_E_qExpansion_coeff_iff hk hk2,
    Complex.ofReal_re, Set.Ioi_def, EReal.image_coe_Ioi, EReal.coe_natCast]
    using csInf_Ioo (EReal.coe_lt_top (k : ℝ))

/-- **Eisenstein Dirichlet-series factorization**: for every even weight $k \ge 3$ and every
$s \in \mathbb{C}$ in the sharp absolute-convergence half-plane $\mathrm{Re}(s) > k$,
$$L(E_k, s) = -\frac{2k}{B_k}\,\zeta(s)\,\zeta(s - k + 1).$$ -/
theorem eisensteinLSeries_eq_zeta_mul_shiftedZeta {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeries (fun n ↦ (qExpansion 1 (ModularForm.E hk)).coeff n) s =
      -(2 * (k : ℂ) / (bernoulli k : ℂ)) *
        (riemannZeta s * riemannZeta (s - (k : ℂ) + 1)) := by
  have hs' : ((k - 1 : ℕ) : ℝ) + 1 < s.re := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  rw [LSeries, tsum_congr (term_E_qExpansion_coeff_eq hk hk2 s), tsum_mul_left, ← LSeries,
    ArithmeticFunction.LSeries_sigma hs', Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring_nf

/-- On $\mathrm{Re}(s) > k + 1$ ($k \ge 3$ even), Mathlib's uncompleted modular `L`-function
`ModularForm.L` of `ModularForm.E hk` agrees with
$-(2k / B_k)\,\zeta(s)\,\zeta(s - k + 1)$. -/
theorem L_E_eq_zeta_mul_shiftedZeta {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    ModularForm.L (by omega : 0 < (k : ℤ)) (ModularForm.E hk) s =
      -(2 * (k : ℂ) / (bernoulli k : ℂ)) *
        (riemannZeta s * riemannZeta (s - (k : ℂ) + 1)) := by
  have hwidth : (𝒮ℒ).strictWidthInfty = 1 := by
    rw [← PaperLib.NumberTheory.ModularForms.CrossStackInterop.gamma1_one_map_eq_SL2Z]
    exact strictWidthInfty_Gamma1 1
  have hq := ModularForm.LSeries_qExpansion_coeff_eq (by omega : 0 < (k : ℤ))
    (ModularForm.E hk) (by exact_mod_cast hs)
  rw [hwidth, Complex.ofReal_one, Complex.one_cpow, one_mul] at hq
  rw [← hq]
  exact eisensteinLSeries_eq_zeta_mul_shiftedZeta hk hk2 (by linarith)

/-- For every $e \in \mathbb{N}$ and prime $p$, the divisor-power sequence
$r \mapsto \sigma_e(p^r)$ satisfies the degree-two formal Hecke Euler-denominator identity
$(1 - (1 + p^e) X + p^e X^2) \sum_{r \ge 0} \sigma_e(p^r) X^r = 1$. -/
theorem sigma_heckeEulerDenom_mul_eq_one (e : ℕ) {p : ℕ} (hp : p.Prime) :
    heckeEulerDenom (1 + (p : ℂ) ^ e) ((p : ℂ) ^ e) *
      PowerSeries.mk (fun r ↦ (ArithmeticFunction.sigma e (p ^ r) : ℂ)) = 1 := by
  rw [heckeEulerDenom_mul_mk_eq_one_iff]
  refine ⟨?_, ?_, fun r ↦ ?_⟩
  · simp [ArithmeticFunction.sigma_apply]
  · have h1 := ArithmeticFunction.sigma_apply_prime_pow (k := e) (i := 1) hp
    simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      zero_mul, pow_zero, one_mul] at h1 ⊢
    exact_mod_cast h1
  · simp only [ArithmeticFunction.sigma_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set S : ℂ := ∑ x ∈ Finset.range (r + 1), (p : ℂ) ^ (x * e)
    have hpow1 : (p : ℂ) ^ ((r + 1) * e) = (p : ℂ) ^ (r * e) * (p : ℂ) ^ e := by
      rw [← pow_add, Nat.succ_mul]
    have hpow2 : (p : ℂ) ^ ((r + 2) * e) = (p : ℂ) ^ ((r + 1) * e) * (p : ℂ) ^ e := by
      rw [← pow_add, Nat.succ_mul]
    rw [hpow2, hpow1]
    ring

/-! ### 4. Dirichlet Twisted L-Series, Euler Factors, and Conductor Pullbacks -/

/-- **Degree-one Euler product for index-power twisted Dirichlet `L`-series**: for any Dirichlet
character $\chi$ mod $N$ and parameters $z, s \in \mathbb{C}$ with $\mathrm{Re}(s + z) > 1$,
$\prod_p (1 - \chi(p) p^{-(s+z)})^{-1}$ converges to the twisted series
`LSeries (fun n ↦ χ n * n ^ (-z)) s`. -/
theorem LSeries_dirichletChar_cpow_twist_eulerProduct_hasProd {N : ℕ}
    (χ : DirichletCharacter ℂ N) {z s : ℂ} (hs : 1 < (s + z).re) :
    HasProd (fun p : Nat.Primes ↦ (1 - χ p * (p : ℂ) ^ (-(s + z)))⁻¹)
      (LSeries (fun n ↦ χ n * (n : ℂ) ^ (-z)) s) := by
  rw [TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]
  exact DirichletCharacter.LSeries_eulerProduct_hasProd χ hs

/-- Pointwise twisting of `DirichletCharacter.twistedDivisorSum e ψ φ` by a Dirichlet character
$\chi$ mod $M$ produces `DirichletCharacter.twistedDivisorSum e (χ.mul ψ) (χ.mul φ) n`. -/
theorem mul_twistedDivisorSum_eq {M u v : ℕ} (e : ℕ)
    (χ : DirichletCharacter ℂ M) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (n : ℕ) :
    χ n * DirichletCharacter.twistedDivisorSum e ψ φ n =
      DirichletCharacter.twistedDivisorSum e (χ.mul ψ) (χ.mul φ) n := by
  rw [DirichletCharacter.twistedDivisorSum_apply, DirichletCharacter.twistedDivisorSum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdiv : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hχ : χ n = χ (n / d : ℕ) * χ d := by
    conv_lhs => rw [← hdiv]
    rw [Nat.cast_mul, map_mul]
  rw [hχ, DirichletCharacter.mul_natCast, DirichletCharacter.mul_natCast]
  ring

/-- On $\mathrm{Re}(s) > e + 1$, the `L`-series of $\chi \cdot \sigma_{e,\psi,\varphi}$ factors as
$(\chi \cdot \psi).LFunction(s) \cdot (\chi \cdot \varphi).LFunction(s - e)$. -/
theorem LSeries_mul_twistedDivisorSum {M u v : ℕ} [NeZero M] [NeZero u] [NeZero v] (e : ℕ)
    (χ : DirichletCharacter ℂ M) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    {s : ℂ} (hs : (e : ℝ) + 1 < s.re)
    (hMu : NeZero (Nat.lcm M u) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne u)⟩)
    (hMv : NeZero (Nat.lcm M v) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne v)⟩) :
    LSeries (fun n ↦ χ n * DirichletCharacter.twistedDivisorSum e ψ φ n) s =
      (χ.mul ψ).LFunction s * (χ.mul φ).LFunction (s - (e : ℂ)) := by
  let _ := hMu
  let _ := hMv
  rw [LSeries_congr (fun {n} _ ↦ mul_twistedDivisorSum_eq e χ ψ φ n) s]
  exact DirichletCharacter.LSeries_twistedDivisorSum e (χ.mul ψ) (χ.mul φ) hs

/-- **Degree-two Euler product for character-twisted Eisenstein divisor sums**: for nonzero moduli
$M, u, v$, characters $\chi, \psi, \varphi$, exponent $e \in \mathbb{N}$, and
$\mathrm{Re}(s) > e + 1$, the Euler product with local factor
$((1 - \chi(p)\psi(p) p^{-s})(1 - \chi(p)\varphi(p) p^{e - s}))^{-1}$ converges to
`LSeries (fun n ↦ χ n * DirichletCharacter.twistedDivisorSum e ψ φ n) s`. -/
theorem dirichletChar_twistedLSeries_eulerFactor {M u v : ℕ} [NeZero M] [NeZero u] [NeZero v]
    (e : ℕ) (χ : DirichletCharacter ℂ M) (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        ((1 - χ p * ψ p * (p : ℂ) ^ (-s)) *
          (1 - χ p * φ p * (p : ℂ) ^ ((e : ℂ) - s)))⁻¹)
      (LSeries (fun n ↦ χ n * DirichletCharacter.twistedDivisorSum e ψ φ n) s) := by
  let _ : NeZero (Nat.lcm M u) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne u)⟩
  let _ : NeZero (Nat.lcm M v) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne v)⟩
  have hs1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have hs2 : 1 < (s - (e : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  rw [LSeries_mul_twistedDivisorSum e χ ψ φ hs,
    (χ.mul ψ).LFunction_eq_LSeries hs1, (χ.mul φ).LFunction_eq_LSeries hs2]
  have hp1 := DirichletCharacter.LSeries_eulerProduct_hasProd (χ.mul ψ) hs1
  have hp2 := DirichletCharacter.LSeries_eulerProduct_hasProd (χ.mul φ) hs2
  refine (hp1.mul hp2).congr_fun fun p ↦ ?_
  rw [DirichletCharacter.mul_natCast, DirichletCharacter.mul_natCast, neg_sub, mul_inv]

/-- A Dirichlet character modulo $N \ne 0$ is principal if and only if its induced primitive
character modulo `χ.conductor` is principal. -/
@[simp]
theorem primitiveCharacter_eq_one_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  let _ : NeZero χ.conductor := NeZero.of_dvd χ.conductor_dvd_level
  rw [χ.primitiveCharacter_isPrimitive.eq_one_iff, DirichletCharacter.eq_one_iff_conductor_eq_one]

/-- **Primitive-conductor pullback for `LSeries`**: on $\mathrm{Re}(s) > 1$, the Dirichlet series
of any character $\chi$ modulo $N \ne 0$ equals the Dirichlet series of `χ.primitiveCharacter`
multiplied by the finite Euler-factor correction $\prod_{p \mid N} (1 - \chi_0(p) p^{-s})$. -/
theorem LSeries_eq_primitiveCharacter_mul_eulerFactors {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗χ s =
      LSeries ↗χ.primitiveCharacter s *
        ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact DirichletCharacter.LSeries_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hs

/-- **Primitive-conductor pullback for continued `LFunction`s**: for any character $\chi$ modulo
$N \ne 0$ and $s \in \mathbb{C}$ with $\chi \ne 1 \vee s \ne 1$, `χ.LFunction s` equals
`χ.primitiveCharacter.LFunction s` times $\prod_{p \mid N} (1 - \chi_0(p) p^{-s})$. -/
theorem LFunction_eq_primitiveCharacter_mul_eulerFactors {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (h : χ ≠ 1 ∨ s ≠ 1)
    (hc : NeZero χ.conductor := NeZero.of_dvd χ.conductor_dvd_level) :
    χ.LFunction s =
      χ.primitiveCharacter.LFunction s *
        ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  let _ := hc
  have h0 : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 :=
    h.imp_left (mt (primitiveCharacter_eq_one_iff χ).mp)
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h0

/-- On the open right half-plane $\mathrm{Re}(s) > 0$ (away from $s = 1$ when $\chi = 1$), passing
from $\chi$ to its primitive character `χ.primitiveCharacter` preserves zeros of `LFunction`. -/
theorem LFunction_eq_zero_iff_primitiveCharacter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) (h : χ ≠ 1 ∨ s ≠ 1)
    (hc : NeZero χ.conductor := NeZero.of_dvd χ.conductor_dvd_level) :
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  let _ := hc
  rw [LFunction_eq_primitiveCharacter_mul_eulerFactors χ h, mul_eq_zero,
    or_iff_left (DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero (N := N)
      χ.primitiveCharacter hs)]

/-! ### 5. Dirichlet Eta, Fermi–Dirac Mellin, and Eisenstein Special-Value Bridges -/

/-- First Fourier coefficient of the weight-$2m$ Eisenstein series ($3 \le 2m$):
$a_1(E_{2m}) = -4m / B_{2m}$. -/
theorem E_qExpansion_coeff_one_even {m : ℕ} (hk : 3 ≤ 2 * m) :
    (qExpansion 1 (ModularForm.E hk)).coeff 1 = -(4 * (m : ℂ)) / (bernoulli (2 * m) : ℂ) := by
  have hk2 : Even (2 * m) := ⟨m, by ring⟩
  rw [E_qExpansion_coeff hk hk2 1, ite_eq_right one_ne_zero]
  have hσ1 : ArithmeticFunction.sigma (2 * m - 1) 1 = 1 := by
    simp [ArithmeticFunction.sigma_apply]
  rw [hσ1, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For every $m \ge 2$, the first Fourier coefficient of `ModularForm.E` of weight $2m$ is
nonzero. -/
theorem E_qExpansion_coeff_one_ne_zero {m : ℕ} (hm : 2 ≤ m)
    (hk : 3 ≤ 2 * m := by omega) :
    (qExpansion 1 (ModularForm.E hk)).coeff 1 ≠ 0 := by
  have hk2 : Even (2 * m) := ⟨m, by ring⟩
  rw [E_qExpansion_coeff_one_even hk]
  have hBm : (bernoulli (2 * m) : ℂ) ≠ 0 := mod_cast
    (PaperLib.NumberTheory.ModularForms.CrossStackInterop.bernoulli_even_ne_zero
      (by omega) hk2)
  have hm0 : -(4 * (m : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
  exact div_ne_zero hm0 hBm

/-- Exact bridge expressing $\zeta(2m)$ ($m \ge 2$) in terms of the first Fourier coefficient of
the weight-$2m$ Eisenstein series:
$$\zeta(2m) = \frac{(-1)^m (2\pi)^{2m}}{(2m - 1)!\,a_1(E_{2m})}.$$ -/
theorem riemannZeta_two_mul_eq_div_E_coeff_one {m : ℕ} (hm : 2 ≤ m)
    (hk : 3 ≤ 2 * m := by omega) :
    riemannZeta (2 * (m : ℂ)) =
      (-1 : ℂ) ^ m * (2 * (Real.pi : ℂ)) ^ (2 * m) /
        (((2 * m - 1).factorial : ℂ) * (qExpansion 1 (ModularForm.E hk)).coeff 1) := by
  have hk2 : Even (2 * m) := ⟨m, by ring⟩
  have hm0 : m ≠ 0 := by omega
  have hBm : (bernoulli (2 * m) : ℂ) ≠ 0 := mod_cast
    (PaperLib.NumberTheory.ModularForms.CrossStackInterop.bernoulli_even_ne_zero
      (by omega) hk2)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hfacC : (((2 * m - 1).factorial : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_split : ((2 * m).factorial : ℂ) =
      (2 * (m : ℂ)) * ((2 * m - 1).factorial : ℂ) := by
    have hn : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [hn, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    ring
  have hpow2 : (2 : ℂ) ^ (2 * m - 1) * 2 = (2 : ℂ) ^ (2 * m) := by
    rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
  rw [riemannZeta_two_mul_nat hm0, E_qExpansion_coeff_one_even hk, hfac_split, mul_pow,
    ← hpow2, pow_succ (-1 : ℂ) m]
  field_simp [hBm, hmC, hfacC]
  ring

/-- **Dirichlet-eta, Riemann-zeta, and Eisenstein special-value bridge**: for every integer
$m \ge 2$,
$$\eta(2m) = \left(1 - 2^{1 - 2m}\right)
  \frac{(-1)^m (2\pi)^{2m}}{(2m - 1)!\,a_1(E_{2m})}.$$ -/
theorem dirichletEta_zeta_eisenstein_specialValue {m : ℕ} (hm : 2 ≤ m)
    (hk : 3 ≤ 2 * m := by omega) :
    dirichletEta (2 * (m : ℂ)) =
      (1 - (2 : ℂ) ^ (1 - 2 * (m : ℂ))) *
        ((-1 : ℂ) ^ m * (2 * (Real.pi : ℂ)) ^ (2 * m) /
          (((2 * m - 1).factorial : ℂ) * (qExpansion 1 (ModularForm.E hk)).coeff 1)) := by
  have hs_ne : (2 * (m : ℂ)) ≠ 1 := by
    rw [show (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) by push_cast; rfl]
    exact_mod_cast (by omega : 2 * m ≠ 1)
  rw [dirichletEta_eq_of_ne_one hs_ne, riemannZeta_two_mul_eq_div_E_coeff_one hm hk]

/-- **Fermi–Dirac Mellin–Eisenstein bridge**: for every integer $m \ge 2$, the factorial
$\Gamma(2m) = (2m - 1)!$ cancels against the denominator of $\eta(2m)$ to yield
$$\int_0^\infty \frac{t^{2m - 1}}{e^t + 1}\,\mathrm{d}t
  = \frac{(-1)^m (1 - 2^{1 - 2m}) (2\pi)^{2m}}{a_1(E_{2m})}.$$ -/
theorem integral_fermiDirac_even_eq_div_E_coeff_one {m : ℕ} (hm : 2 ≤ m)
    (hk : 3 ≤ 2 * m := by omega) :
    (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (2 * (m : ℂ) - 1) / (Complex.exp t + 1)) =
      (-1 : ℂ) ^ m * (1 - (2 : ℂ) ^ (1 - 2 * (m : ℂ))) *
        (2 * (Real.pi : ℂ)) ^ (2 * m) / (qExpansion 1 (ModularForm.E hk)).coeff 1 := by
  have hs_pos : 0 < (2 * (m : ℂ)).re := by
    rw [show (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) by push_cast; rfl, Complex.natCast_re]
    exact_mod_cast (by omega : 0 < 2 * m)
  have hInt := integral_Ioi_cpow_sub_one_div_exp_add_one (s := 2 * (m : ℂ)) hs_pos
    (x := 1) zero_lt_one
  simp only [Complex.ofReal_one, one_mul, Complex.one_cpow] at hInt
  have hGamma : Complex.Gamma (2 * (m : ℂ)) = ((2 * m - 1).factorial : ℂ) := by
    have hn : (2 * (m : ℂ)) = ((2 * m - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      ring
    rw [hn, Complex.Gamma_nat_eq_factorial]
  have hfacC : (((2 * m - 1).factorial : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha1 : (qExpansion 1 (ModularForm.E hk)).coeff 1 ≠ 0 :=
    E_qExpansion_coeff_one_ne_zero hm hk
  rw [hInt, hGamma, dirichletEta_zeta_eisenstein_specialValue hm hk]
  field_simp [hfacC, ha1]

/-- Concrete weight-$4$ witness: the first Fourier coefficient of $E_4$ equals $240$. -/
theorem qExpansion_coeff_one_E_four :
    (qExpansion 1 (ModularForm.E (by decide : 3 ≤ 4))).coeff 1 = 240 := by
  have hzeta := riemannZeta_two_mul_eq_div_E_coeff_one (m := 2) (by decide) (by decide)
  have h4 : (2 * ((2 : ℕ) : ℂ)) = 4 := by norm_num
  have hfac_nat : (2 * 2 - 1).factorial = 6 := rfl
  rw [h4, riemannZeta_four, hfac_nat, Nat.cast_ofNat] at hzeta
  have ha1 : (qExpansion 1 (ModularForm.E (by decide : 3 ≤ 4))).coeff 1 ≠ 0 :=
    E_qExpansion_coeff_one_ne_zero (m := 2) (by decide) (by decide)
  have hpi : (Real.pi : ℂ) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) ha1)] at hzeta
  apply mul_left_cancel₀ hpi
  linear_combination hzeta / 6

/-- Concrete weight-$4$ witness: $\eta(4) = 7\pi^4 / 720$. -/
theorem dirichletEta_four :
    dirichletEta 4 = 7 * (Real.pi : ℂ) ^ 4 / 720 := by
  have h := dirichletEta_zeta_eisenstein_specialValue (m := 2) (by decide) (by decide)
  have h4 : (2 * ((2 : ℕ) : ℂ)) = 4 := by norm_num
  have hfac_nat : (2 * 2 - 1).factorial = 6 := rfl
  have hpow2 : (2 : ℂ) ^ (1 - (4 : ℂ)) = 1 / 8 := by
    rw [show (1 - (4 : ℂ)) = ((-3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [h4, hfac_nat, Nat.cast_ofNat, hpow2, qExpansion_coeff_one_E_four] at h
  rw [h]
  ring

/-- Concrete Stefan–Boltzmann / Fermi–Dirac Mellin witness ($m = 2$):
$\int_0^\infty \frac{t^3}{e^t + 1}\,\mathrm{d}t = \frac{7\pi^4}{120}$. -/
theorem integral_fermiDirac_three :
    (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (3 : ℂ) / (Complex.exp t + 1)) =
      7 * (Real.pi : ℂ) ^ 4 / 120 := by
  have h := integral_fermiDirac_even_eq_div_E_coeff_one (m := 2) (by decide) (by decide)
  have h3 : (2 * ((2 : ℕ) : ℂ) - 1) = 3 := by norm_num
  have hpow2 : (2 : ℂ) ^ (1 - 2 * ((2 : ℕ) : ℂ)) = 1 / 8 := by
    rw [show (1 - 2 * ((2 : ℕ) : ℂ)) = ((-3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [h3, hpow2, qExpansion_coeff_one_E_four] at h
  rw [h]
  ring

end PaperLib.NumberTheory.LSeries.ModularInterop

end
