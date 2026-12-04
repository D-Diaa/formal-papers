/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QuadraticForms.FourierDensityProduct
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rationality and Bounded-Denominator Integrality of Hermitian Fourier Coefficients

This module develops two complementary layers around
`PaperLib.NumberTheory.QuadraticForms.FourierDensityProduct`:

1. **Analytic `π`-cancellation and rationality over `ℚ(i)/ℚ`**: connecting
   `archimedeanStiefelDensity` and the prime Euler product of `localUnimodularFactor` at the
   Gaussian prime splitting `gaussianSplitting` (`p = 2` ramified, `p ≡ 1 (mod 4)` split,
   `p ≡ 3 (mod 4)` inert) to `riemannZeta` (at even integers) and
   `PaperLib.DirichletBeta.dirichletBeta` (at odd integers), canceling `Real.pi ^ stiefelPiExp n m`
   and `hermitianStiefelGamma` to an explicit rational number, and establishing strict rationality
   and uniform denominator divisibility of `braunSiegelEulerProduct` and `genusAvgRep` with
   Hironaka–Nagaoka finite-place Laurent polynomial factors.
2. **Combinatorial exponent matching, generic Laurent-polynomial denominator clearing, and
   obstructions**: exact `π`-exponent matching (`completedHeckePiExp_eq_archimedean`) over any
   degree `d` and number field degree `cmFieldDegree F`, discriminant square-root parity pairing
   (`even_covolumeSqrtExp_add_gaussSqrtExp`, `even_dualCovolumeSqrtExp_add_gauss`), rationality and
   denominator clearing for `localUnimodularFactor`, generic Laurent-polynomial and
   `Polynomial ℤ` clearing (`hironakaLaurentPoly`, `badPlaceEulerProduct`), uniform
   bounded-denominator and prime-support theorems (`genusFourierCoeffWithMass`,
   `genusAvgRep_clears`), irrationality of uncancelled `archimedeanStiefelDensity` via
   `Real.transcendental_rat_pi`, unbounded `p`-adic denominators without product-formula
   cancellation, and non-positive-semidefinite representation vanishing on `hermitianPullback`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* H. Braun (1950), *Hermitian modular functions. II. Genus invariants of Hermitian forms*,
  Ann. of Math. (2) 51, 92–104 (Theorem 2). doi:10.2307/1969499.
* Y. Hironaka (1998), *Local zeta functions on Hermitian forms and its application to local
  densities*, J. Number Theory 71, 40–64. doi:10.1006/jnth.1998.2237.
* Y. Hironaka (1999), *Spherical functions and local densities on Hermitian forms*,
  J. Math. Soc. Japan 51, 553–581. doi:10.2969/jmsj/05130553.
* S. Nagaoka (1996), *Note on Siegel–Eisenstein series*, Abh. Math. Sem. Univ. Hamburg 66,
  159–176. doi:10.1007/BF02940799.
* G. Shimura (1964), *Arithmetic of unitary groups*, Ann. of Math. (2) 79, 369–409.
  doi:10.2307/1970551.
-/

public section

namespace PaperLib.NumberTheory.QuadraticForms.RationalFourierIntegrality

open Finset
open _root_.NumberTheory.QuadraticForms.FourierDensityProduct

/-! ### 1. Transcendental `π`-Exponent Matching and Discriminant Square-Root Parity -/

/-- Total archimedean Hermitian Stiefel `π`-exponent `d * stiefelPiExp n m` across degree `d`
for ambient rank `n` and target rank `m`. -/
@[expose]
def archimedeanPiExp (d n m : ℕ) : ℕ := d * stiefelPiExp n m

/-- At target rank `m = 0`, `archimedeanPiExp d n 0 = 0`. -/
@[scoped simp]
lemma archimedeanPiExp_zero_rank (d n : ℕ) : archimedeanPiExp d n 0 = 0 := by
  simp [archimedeanPiExp]

/-- At target rank `m = 1`, `archimedeanPiExp d n 1 = d * n`. -/
@[scoped simp]
lemma archimedeanPiExp_rank_one (d n : ℕ) : archimedeanPiExp d n 1 = d * n := by
  simp [archimedeanPiExp]

/-- Inductive rank-step identity for `archimedeanPiExp` whenever `m + 1 ≤ n`. -/
lemma archimedeanPiExp_succ {d n m : ℕ} (hmn : m + 1 ≤ n) :
    archimedeanPiExp d n (m + 1) = archimedeanPiExp d n m + d * (n - m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [archimedeanPiExp]
  · rw [archimedeanPiExp, archimedeanPiExp, stiefelPiExp_succ hm hmn, Nat.mul_add]

/-- Strict positivity of `archimedeanPiExp d n m` whenever `1 ≤ d`, `1 ≤ m`, and `m ≤ n`. -/
theorem archimedeanPiExp_pos {d n m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 < archimedeanPiExp d n m :=
  Nat.mul_pos hd (stiefelPiExp_pos hm hmn)

/-- Cumulative `π`-exponent `∑_{j=0}^{m-1} d * (n - j)` contributed by `m` completed quadratic
Hecke and Dedekind `L`-values `L(n - j, χ_{E/F}^{n - j})` across degree `d`. -/
@[expose]
def completedHeckePiExp (d n m : ℕ) : ℕ := ∑ j ∈ Finset.range m, d * (n - j)

/-- At target rank `m = 0`, `completedHeckePiExp d n 0 = 0`. -/
@[scoped simp]
lemma completedHeckePiExp_zero (d n : ℕ) : completedHeckePiExp d n 0 = 0 := by
  simp [completedHeckePiExp]

/-- Rank-step recurrence for `completedHeckePiExp`. -/
lemma completedHeckePiExp_succ (d n m : ℕ) :
    completedHeckePiExp d n (m + 1) = completedHeckePiExp d n m + d * (n - m) := by
  simp [completedHeckePiExp, Finset.sum_range_succ]

/-- Exact `π`-exponent matching theorem: for every degree `d` and ranks `m ≤ n`, the cumulative
`π`-exponent `completedHeckePiExp d n m` equals `archimedeanPiExp d n m`. -/
theorem completedHeckePiExp_eq_archimedean (d : ℕ) {n m : ℕ} (hmn : m ≤ n) :
    completedHeckePiExp d n m = archimedeanPiExp d n m := by
  induction m with
  | zero => simp
  | succ k ih => rw [completedHeckePiExp_succ, ih (by omega), archimedeanPiExp_succ hmn]

/-- Number-field specialization of `π`-exponent matching for any number field `[Field F]
[NumberField F]` of degree `cmFieldDegree F = [F : ℚ]` and ranks `m ≤ n`. -/
theorem completedHeckePiExp_numberField_eq (F : Type*) [Field F] [NumberField F]
    {n m : ℕ} (hmn : m ≤ n) :
    completedHeckePiExp (cmFieldDegree F) n m = archimedeanPiExp (cmFieldDegree F) n m :=
  completedHeckePiExp_eq_archimedean (cmFieldDegree F) hmn

/-- Cumulative Gauss-sum square-root exponent `∑_{j=0}^{m-1} ((n - j) % 2)` counting odd
character powers among `n - j` (`0 ≤ j < m`). -/
@[expose]
def gaussSqrtExp (n m : ℕ) : ℕ := ∑ j ∈ Finset.range m, ((n - j) % 2)

/-- Integral Hermitian lattice covolume square-root exponent `stiefelPiExp n m = m n - m(m - 1)/2`.
-/
@[expose]
def covolumeSqrtExp (n m : ℕ) : ℕ := stiefelPiExp n m

/-- Dual Hermitian lattice covolume square-root exponent `m n + m(m - 1)/2` arising in
Siegel–Eisenstein Fourier expansions indexed by the trace-dual lattice. -/
@[expose]
def dualCovolumeSqrtExp (n m : ℕ) : ℕ := m * n + m * (m - 1) / 2

/-- Discriminant square-root parity theorem: for all `m ≤ n`, the sum
`covolumeSqrtExp n m + gaussSqrtExp n m` is even, ensuring `(√D)`-factors collapse to rational
powers of `D`. -/
theorem even_covolumeSqrtExp_add_gaussSqrtExp {n m : ℕ} (hmn : m ≤ n) :
    Even (covolumeSqrtExp n m + gaussSqrtExp n m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [covolumeSqrtExp, gaussSqrtExp]
  · rw [covolumeSqrtExp, ← sum_range_codim_eq_stiefelPiExp hm hmn, gaussSqrtExp,
      ← Finset.sum_add_distrib]
    refine ⟨∑ j ∈ Finset.range m, ((n - j) / 2 + (n - j) % 2), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ by omega)

/-- Dual-lattice discriminant square-root parity theorem: for all `m ≤ n`, the sum
`dualCovolumeSqrtExp n m + gaussSqrtExp n m` is even. -/
theorem even_dualCovolumeSqrtExp_add_gauss {n m : ℕ} (hmn : m ≤ n) :
    Even (dualCovolumeSqrtExp n m + gaussSqrtExp n m) := by
  have hbase := even_covolumeSqrtExp_add_gaussSqrtExp hmn
  have hmn_le : m * (m - 1) ≤ m * n := Nat.mul_le_mul_left m ((Nat.sub_le m 1).trans hmn)
  have hle : m * (m - 1) / 2 ≤ m * n := (Nat.div_le_self _ 2).trans hmn_le
  have hshift :
      dualCovolumeSqrtExp n m + gaussSqrtExp n m =
        (covolumeSqrtExp n m + gaussSqrtExp n m) + 2 * (m * (m - 1) / 2) := by
    rw [dualCovolumeSqrtExp, covolumeSqrtExp, stiefelPiExp_def]
    omega
  rw [hshift]
  exact hbase.add ⟨m * (m - 1) / 2, by ring⟩

/-! ### 2. Gaussian `L`-Values, Euler-Product Decomposition, and Exact `π`-Cancellation -/

/-- Unramified rational reciprocal Hecke `L`-core `∏_{j=0}^{r-1} qL(n - j) ∈ ℚ` at ambient rank
`n` and target rank `r`. -/
@[expose]
def unramifiedRationalCore (n r : ℕ) (qL : ℕ → ℚ) : ℚ := ∏ j ∈ Finset.range r, qL (n - j)

/-- At target rank `r = 0`, `unramifiedRationalCore n 0 qL = 1`. -/
@[scoped simp]
lemma unramifiedRationalCore_zero (n : ℕ) (qL : ℕ → ℚ) : unramifiedRationalCore n 0 qL = 1 := by
  simp [unramifiedRationalCore]

/-- Rank-step recurrence for `unramifiedRationalCore`. -/
lemma unramifiedRationalCore_succ (n r : ℕ) (qL : ℕ → ℚ) :
    unramifiedRationalCore n (r + 1) qL = unramifiedRationalCore n r qL * qL (n - r) := by
  simp [unramifiedRationalCore, Finset.prod_range_succ]

/-- Strict positivity of `unramifiedRationalCore n m qL` whenever `m = 0 ∨ m + 1 ≤ n` (in
particular in the convergent Braun–Shimura range `2 * m < n`) and `0 < qL s` for all `2 ≤ s`. -/
theorem unramifiedRationalCore_pos {n m : ℕ} (hmn : m = 0 ∨ m + 1 ≤ n)
    {qL : ℕ → ℚ} (hqL : ∀ s : ℕ, 2 ≤ s → 0 < qL s) :
    0 < unramifiedRationalCore n m qL := by
  refine Finset.prod_pos (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  rcases hmn with rfl | hle
  · exact False.elim (Nat.not_lt_zero j hj)
  · exact hqL (n - j) (by omega)

/-- Prime splitting rule for the Gaussian extension `ℚ(i) / ℚ`: `p = 2` is ramified,
`p ≡ 1 (mod 4)` is split, and `p ≡ 3 (mod 4)` is inert. -/
@[expose]
def gaussianSplitting (p : Nat.Primes) : PlaceSplitting :=
  if (p : ℕ) = 2 then .ramified else if (p : ℕ) % 4 = 1 then .split else .inert

private lemma placeCharSign_gaussianSplitting (p : Nat.Primes) :
    (placeCharSign (gaussianSplitting p) : ℂ) =
      PaperLib.DirichletBeta.dirichletBetaChar (p : ℕ) := by
  rw [gaussianSplitting]
  by_cases hp2 : (p : ℕ) = 2
  · rw [ite_eq_left hp2, placeCharSign_ramified, Int.cast_zero, hp2]
    change (0 : ℂ) = PaperLib.DirichletBeta.dirichletBetaChar (2 : ZMod 4)
    simp
  · rw [ite_eq_right hp2]
    have hp_odd : (p : ℕ) % 2 = 1 :=
      p.prop.eq_two_or_odd.resolve_left hp2
    have hp_mod : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by omega
    rw [PaperLib.DirichletBeta.dirichletBetaChar_natCast_mod_four]
    rcases hp_mod with h1 | h3
    · rw [ite_eq_left h1, placeCharSign_split, Int.cast_one, h1]; simp
    · have hne1 : (p : ℕ) % 4 ≠ 1 := by omega
      rw [ite_eq_right hne1, placeCharSign_inert, Int.cast_neg, Int.cast_one, h3]; simp

/-- Analytic Gaussian quadratic `L`-factor at `s : ℕ`: `(1 - 2^{-s}) Re ζ(s)` for even `s`,
and `Re β(s)` for odd `s` (`L(s, χ_{-4}^s)`). -/
@[expose]
noncomputable def gaussianCompletedLFactor (s : ℕ) : ℝ :=
  if Even s then (1 - (2 : ℝ) ^ (-(s : ℤ))) * (riemannZeta (s : ℂ)).re
  else (PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re

/-- Explicit rational prefactor `gaussianCompletedLFactor s / π^s` for `2 ≤ s`, expressed via
Bernoulli numbers at even integers and Euler numbers at odd integers. -/
@[expose]
noncomputable def gaussianRationalLCore (s : ℕ) : ℚ :=
  if Even s then
    (1 - ((2 : ℚ) ^ s)⁻¹) *
      ((-1 : ℚ) ^ (s / 2 + 1) * (2 : ℚ) ^ (s - 1) * bernoulli s / (s.factorial : ℚ))
  else
    (-1 : ℚ) ^ ((s - 1) / 2) * (eulerNumber (s - 1) : ℚ) /
      ((2 : ℚ) ^ (s + 1) * ((s - 1).factorial : ℚ))

private lemma riemannZeta_nat_re_eq_tsum {s : ℕ} (hs : 2 ≤ s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ s := by
  have hs1 : (1 : ℝ) < (s : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < s)
  have hterm : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (s : ℂ)) =
      (((1 : ℝ) / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := fun n ↦ by
    push_cast; rw [← Complex.cpow_natCast]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma riemannZeta_nat_im_eq_zero {s : ℕ} (hs : 2 ≤ s) :
    (riemannZeta (s : ℂ)).im = 0 := by
  have hs1 : (1 : ℝ) < (s : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < s)
  have hterm : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (s : ℂ)) =
      (((1 : ℝ) / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := fun n ↦ by
    push_cast; rw [← Complex.cpow_natCast]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_im]

private lemma riemannZeta_two_mul_re {k : ℕ} (hk : k ≠ 0) :
    (riemannZeta ((2 * k : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  rw [riemannZeta_nat_re_eq_tsum (by omega : 2 ≤ 2 * k)]
  have hz := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0), div_zero,
    sub_zero] at hz
  have hz' : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hz
  exact hz'.tsum_eq

/-- Exact `π`-power extraction for `gaussianCompletedLFactor s` (`2 ≤ s`):
`gaussianCompletedLFactor s = (gaussianRationalLCore s : ℝ) * Real.pi ^ s`. -/
theorem gaussianCompletedLFactor_eq_ratCore_mul_pi_pow {s : ℕ} (hs : 2 ≤ s) :
    gaussianCompletedLFactor s = (gaussianRationalLCore s : ℝ) * Real.pi ^ s := by
  by_cases hev : Even s
  · rcases hev with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by omega
    have hs_even : Even (k + k) := ⟨k, rfl⟩
    have hkk : k + k = 2 * k := by omega
    have hhalf : (k + k) / 2 = k := by omega
    rw [gaussianCompletedLFactor, ite_eq_left hs_even, gaussianRationalLCore, ite_eq_left hs_even,
      hkk, riemannZeta_two_mul_re hk0]
    rw [← hkk, hhalf, hkk, zpow_neg, zpow_natCast, inv_eq_one_div]
    push_cast
    ring
  · have hodd : Odd s := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨k, rfl⟩
    have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    have hbeta := PaperLib.DirichletBeta.dirichletBeta_two_mul_add_one_re k
    rw [← show ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 by push_cast; rfl] at hbeta
    rw [gaussianCompletedLFactor, ite_eq_right hnot, gaussianRationalLCore, ite_eq_right hnot,
      hbeta]
    have hk1 : (2 * k + 1 - 1) / 2 = k := by omega
    have hk2 : 2 * k + 1 - 1 = 2 * k := by omega
    have hk3 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hk1, hk2, hk3]
    push_cast
    ring

/-- Strict positivity of `gaussianCompletedLFactor s` for every `2 ≤ s`. -/
theorem gaussianCompletedLFactor_pos {s : ℕ} (hs : 2 ≤ s) :
    0 < gaussianCompletedLFactor s := by
  by_cases hev : Even s
  · rw [gaussianCompletedLFactor, ite_eq_left hev]
    have h2s : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have h1 : 0 < 1 - (2 : ℝ) ^ (-(s : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      linarith [inv_lt_one_of_one_lt₀ h2s]
    have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ s) := by
      simpa only [Function.comp_def, Nat.cast_succ] using
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s)).comp_injective Nat.succ_injective
    have hzeta_re : 0 < (riemannZeta (s : ℂ)).re := by
      rw [riemannZeta_nat_re_eq_tsum hs]
      exact hsumm.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
    exact mul_pos h1 hzeta_re
  · rw [gaussianCompletedLFactor, ite_eq_right hev]
    exact PaperLib.DirichletBeta.dirichletBeta_pos_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ s) : (1 : ℝ) ≤ s)

/-- Strict positivity of `gaussianRationalLCore s` for every `2 ≤ s`. -/
theorem gaussianRationalLCore_pos {s : ℕ} (hs : 2 ≤ s) :
    0 < gaussianRationalLCore s := by
  have h1 := gaussianCompletedLFactor_pos hs
  rw [gaussianCompletedLFactor_eq_ratCore_mul_pi_pow hs] at h1
  exact Rat.cast_pos.mp (pos_of_mul_pos_left h1 (pow_pos Real.pi_pos s).le)

private lemma hasProd_real_euler_of_complex {f : Nat.Primes → ℝ} {L : ℝ}
    (hC : HasProd (fun p : Nat.Primes ↦ ((f p : ℂ))) (L : ℂ)) :
    HasProd f L := by
  have hre := (Complex.continuous_re.tendsto (L : ℂ)).comp hC
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  have hcast : ∀ S : Finset Nat.Primes, (∏ p ∈ S, (f p : ℂ)).re = ∏ p ∈ S, f p := fun S ↦ by
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  simpa only [HasProd, hcast] using hre

private lemma hasProd_of_hasProd_inv {β : Type*} {g : β → ℂ} {a : ℂ} (ha : a ≠ 0)
    (h : HasProd (fun p ↦ (g p)⁻¹) a) : HasProd g a⁻¹ := by
  have hinv := Filter.Tendsto.inv₀ h ha
  have hcongr :
      (fun S : Finset β ↦ (∏ p ∈ S, (g p)⁻¹)⁻¹) = fun S : Finset β ↦ ∏ p ∈ S, g p := by
    ext S
    rw [Finset.prod_inv_distrib]
    simp only [inv_inv]
  rw [HasProd, ← hcongr]
  exact hinv

private lemma multipliable_gaussianSplitting_factor {s : ℕ} (hs : 2 ≤ s) :
    Multipliable (fun p : Nat.Primes ↦
      1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ s) / ((p : ℝ) ^ s)) := by
  have hsum_p : Summable (fun p : Nat.Primes ↦ (1 : ℝ) / (p : ℝ) ^ s) :=
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s)).comp_injective Subtype.val_injective
  have hsum_diff : Summable (fun p : Nat.Primes ↦
      (1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ s) / ((p : ℝ) ^ s)) - 1) := by
    refine Summable.of_norm_bounded hsum_p (fun p ↦ ?_)
    have hnorm : |((placeCharSign (gaussianSplitting p) : ℝ) ^ s)| ≤ 1 := by
      rw [abs_pow]
      cases gaussianSplitting p <;> simp [placeCharSign_split, placeCharSign_inert,
        placeCharSign_ramified, zero_pow (by omega : s ≠ 0)]
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ s := pow_pos (by exact_mod_cast p.prop.pos) s
    rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos,
      div_eq_mul_one_div]
    calc |((placeCharSign (gaussianSplitting p) : ℝ) ^ s)| * (1 / (p : ℝ) ^ s)
        ≤ 1 * (1 / (p : ℝ) ^ s) := by gcongr
      _ = 1 / (p : ℝ) ^ s := one_mul _
  have hmul := Real.multipliable_one_add_of_summable hsum_diff
  exact hmul.congr (fun _ ↦ by ring)

/-- Exact Euler-product evaluation at `s ≥ 2` for `gaussianSplitting`:
`∏'_p (1 - χ_{ℚ(i)}(p)^s / p^s) = (gaussianCompletedLFactor s)⁻¹`. -/
theorem tprod_gaussianSplitting_euler_eq_inv {s : ℕ} (hs : 2 ≤ s) :
    (∏' p : Nat.Primes,
      (1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ s) / ((p : ℝ) ^ s))) =
        (gaussianCompletedLFactor s)⁻¹ := by
  have hs_re : (1 : ℝ) < (s : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < s)
  by_cases hev : Even s
  · have hzeta := riemannZeta_eulerProduct_hasProd hs_re
    have hne_zeta : riemannZeta (s : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hinv_c : HasProd (fun p : Nat.Primes ↦ 1 - (p : ℂ) ^ (-(s : ℂ))) (riemannZeta (s : ℂ))⁻¹ :=
      hasProd_of_hasProd_inv hne_zeta hzeta
    have hzeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [riemannZeta_nat_im_eq_zero hs])
    have hre_z : (riemannZeta (s : ℂ))⁻¹ = ((((riemannZeta (s : ℂ)).re)⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hzeq]
      push_cast; rfl
    have hreal_zeta : HasProd (fun p : Nat.Primes ↦ 1 - (p : ℝ) ^ (-(s : ℤ)))
        ((riemannZeta (s : ℂ)).re)⁻¹ := by
      refine hasProd_real_euler_of_complex ?_
      rw [← hre_z]
      refine hinv_c.congr_fun (fun p ↦ ?_)
      push_cast
      rw [zpow_neg, zpow_natCast, ← Complex.cpow_natCast, Complex.cpow_neg]
    let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
    have hp2_val : (1 : ℝ) - (2 : ℝ) ^ (-(s : ℤ)) ≠ 0 := by
      have h2s : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      rw [zpow_neg, zpow_natCast]
      linarith [inv_lt_one_of_one_lt₀ h2s]
    have hp2_prod : HasProd (fun p : Nat.Primes ↦ if p = p2 then 1 - (2 : ℝ) ^ (-(s : ℤ)) else 1)
        (1 - (2 : ℝ) ^ (-(s : ℤ))) := hasProd_ite_eq p2 (1 - (2 : ℝ) ^ (-(s : ℤ)))
    have hmul_prod := (multipliable_gaussianSplitting_factor hs).hasProd.mul hp2_prod
    have hcongr : ∀ p : Nat.Primes,
        (1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ s) / ((p : ℝ) ^ s)) *
          (if p = p2 then 1 - (2 : ℝ) ^ (-(s : ℤ)) else 1) =
          1 - (p : ℝ) ^ (-(s : ℤ)) := by
      intro p
      by_cases hp : p = p2
      · rw [hp, ite_eq_left (rfl : p2 = p2), gaussianSplitting,
          ite_eq_left (rfl : (p2 : ℕ) = 2), placeCharSign_ramified, Int.cast_zero,
          zero_pow (by omega : s ≠ 0), zero_div, sub_zero, one_mul]
        rfl
      · have hne2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
        have hp_mod : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by
          have := p.prop.eq_two_or_odd.resolve_left hne2
          omega
        rw [ite_eq_right hp, mul_one, gaussianSplitting, ite_eq_right hne2]
        have hsign : (placeCharSign (if (p : ℕ) % 4 = 1 then .split else .inert) : ℝ) ^ s = 1 := by
          rcases hp_mod with h1 | h3
          · rw [ite_eq_left h1, placeCharSign_split, Int.cast_one, one_pow]
          · rw [ite_eq_right (by omega : (p : ℕ) % 4 ≠ 1), placeCharSign_inert, Int.cast_neg,
              Int.cast_one, Even.neg_one_pow hev]
        rw [hsign, zpow_neg, zpow_natCast, one_div]
    have hprod_eq := (hmul_prod.congr_fun (fun p ↦ (hcongr p).symm)).unique hreal_zeta
    rw [gaussianCompletedLFactor, ite_eq_left hev, mul_inv]
    apply mul_right_cancel₀ hp2_val
    rw [hprod_eq, mul_right_comm, inv_mul_cancel₀ hp2_val, one_mul]
  · have hodd : Odd s := Nat.not_even_iff_odd.mp hev
    have hbeta_ep :=
      DirichletCharacter.LSeries_eulerProduct_hasProd PaperLib.DirichletBeta.dirichletBetaChar hs_re
    rw [PaperLib.DirichletBeta.LSeries_dirichletBetaChar_eq_dirichletBeta hs_re] at hbeta_ep
    have hbeta_ne : PaperLib.DirichletBeta.dirichletBeta (s : ℂ) ≠ 0 := by
      intro hz
      have hpos := PaperLib.DirichletBeta.dirichletBeta_pos_of_one_le
        (by exact_mod_cast (by omega : 1 ≤ s) : (1 : ℝ) ≤ s)
      rw [Complex.ofReal_natCast, hz, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    have hinv_c := hasProd_of_hasProd_inv hbeta_ne hbeta_ep
    have hbeq : PaperLib.DirichletBeta.dirichletBeta (s : ℂ) =
        ((PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using PaperLib.DirichletBeta.dirichletBeta_ofReal_im (s : ℝ))
    have hbeta_re_eq : (PaperLib.DirichletBeta.dirichletBeta (s : ℂ))⁻¹ =
        ((((PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re)⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [hbeq]
      push_cast; rfl
    have hreal_hasProd : HasProd (fun p : Nat.Primes ↦
        1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ s) / ((p : ℝ) ^ s))
        ((PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re)⁻¹ := by
      refine hasProd_real_euler_of_complex ?_
      rw [← hbeta_re_eq]
      refine hinv_c.congr_fun (fun p ↦ ?_)
      have hpow_odd : (placeCharSign (gaussianSplitting p) : ℂ) ^ s =
          (placeCharSign (gaussianSplitting p) : ℂ) := by
        cases gaussianSplitting p
        · simp [placeCharSign_split]
        · simp [placeCharSign_inert, Odd.neg_one_pow hodd]
        · simp [placeCharSign_ramified, zero_pow (by omega : s ≠ 0)]
      push_cast
      rw [hpow_odd, placeCharSign_gaussianSplitting, div_eq_mul_inv,
        ← Complex.cpow_natCast, ← Complex.cpow_neg]
    rw [hreal_hasProd.tprod_eq, gaussianCompletedLFactor, ite_eq_right hev]

private lemma tprod_finset_range_prod {β : Type*} (k : ℕ) (f : ℕ → β → ℝ)
    (hf : ∀ j < k, Multipliable (f j)) :
    (∏' x : β, ∏ j ∈ Finset.range k, f j x) = ∏ j ∈ Finset.range k, ∏' x : β, f j x := by
  have hprod : HasProd (fun x : β ↦ ∏ j ∈ Finset.range k, f j x)
      (∏ j ∈ Finset.range k, ∏' x : β, f j x) := by
    induction k with
    | zero =>
      have h1 : HasProd (fun _ : β ↦ (1 : ℝ)) 1 := hasProd_one
      simpa only [Finset.prod_range_zero] using h1
    | succ m ih =>
      simp only [Finset.prod_range_succ]
      exact (ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))).mul (hf m (Nat.lt_succ_self m)).hasProd
  exact hprod.tprod_eq

/-- Exact Gaussian unramified Euler-product identity for `localUnimodularFactor`:
for all `m + 1 ≤ n`, `∏'_p localUnimodularFactor (gaussianSplitting p) p n m` equals
`(∏_{k < m} gaussianCompletedLFactor (n - k))⁻¹`. -/
theorem tprod_localUnimodularFactor_gaussianSplitting {n m : ℕ} (hmn : m + 1 ≤ n) :
    (∏' p : Nat.Primes, localUnimodularFactor (gaussianSplitting p) (p : ℕ) n m) =
      (∏ k ∈ Finset.range m, gaussianCompletedLFactor (n - k))⁻¹ := by
  have hdef : ∀ p : Nat.Primes, localUnimodularFactor (gaussianSplitting p) (p : ℕ) n m =
      ∏ k ∈ Finset.range m,
        (1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ (n - k)) / ((p : ℝ) ^ (n - k))) :=
    fun _ ↦ rfl
  have htprod :
      (∏' p : Nat.Primes, ∏ k ∈ Finset.range m,
        (1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ (n - k)) / ((p : ℝ) ^ (n - k)))) =
      ∏ k ∈ Finset.range m, ∏' p : Nat.Primes,
        (1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ (n - k)) / ((p : ℝ) ^ (n - k))) :=
    tprod_finset_range_prod (β := Nat.Primes) m
      (fun k p ↦ 1 - ((placeCharSign (gaussianSplitting p) : ℝ) ^ (n - k)) / ((p : ℝ) ^ (n - k)))
      (fun k hk ↦ multipliable_gaussianSplitting_factor (by omega))
  simp_rw [hdef]
  rw [htprod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl (fun k hk ↦ tprod_gaussianSplitting_euler_eq_inv
    (by have := Finset.mem_range.mp hk; omega))

/-- Exact rational quotient obtained after canceling `π^{stiefelPiExp n m}` and
`hermitianStiefelGamma` between `archimedeanStiefelDensity` and the Gaussian Euler product,
incorporating `unramifiedRationalCore n m (fun s ↦ (gaussianRationalLCore s)⁻¹)`. -/
@[expose]
noncomputable def gaussianUnramifiedRatioRat (n m : ℕ) (detL detT : ℚ) : ℚ :=
  ((2 : ℚ) ^ stiefelPiExp n m /
      (∏ j ∈ Finset.range m, ((n - 1 - j).factorial : ℚ))) *
    detL ^ (-(m : ℤ)) * detT ^ ((n : ℤ) - (m : ℤ)) *
    unramifiedRationalCore n m (fun s ↦ (gaussianRationalLCore s)⁻¹)

/-- Non-circular transcendental `π`- and `Γ`-cancellation over `ℚ(i) / ℚ`: for every `m + 1 ≤ n`
and positive rationals `0 < detL`, `0 < detT`, multiplying `archimedeanStiefelDensity` by the
infinite unramified Gaussian Euler product of `localUnimodularFactor` yields the exact rational
number `(gaussianUnramifiedRatioRat n m detL detT : ℝ)`. -/
theorem archimedeanStiefelDensity_mul_gaussianEuler_eq_rat {n m : ℕ} (hmn : m + 1 ≤ n)
    {detL detT : ℚ} (hL : 0 < detL) (hT : 0 < detT) :
    archimedeanStiefelDensity n m (detL : ℝ) (detT : ℝ) *
      (∏' p : Nat.Primes, localUnimodularFactor (gaussianSplitting p) (p : ℕ) n m) =
        (gaussianUnramifiedRatioRat n m detL detT : ℝ) := by
  rw [tprod_localUnimodularFactor_gaussianSplitting hmn, archimedeanStiefelDensity_def,
    hermitianStiefelGamma_eq_prod_factorial (by omega : m ≤ n)]
  have hpi_sum : (∏ k ∈ Finset.range m, Real.pi ^ (n - k)) = Real.pi ^ stiefelPiExp n m := by
    rw [Finset.prod_pow_eq_pow_sum]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [sum_range_codim_eq_stiefelPiExp hm (by omega : m ≤ n)]
  have hprod_factor :
      (∏ k ∈ Finset.range m, gaussianCompletedLFactor (n - k)) =
        (∏ k ∈ Finset.range m, (gaussianRationalLCore (n - k) : ℝ)) *
          Real.pi ^ stiefelPiExp n m := by
    have hterm : ∀ k ∈ Finset.range m, gaussianCompletedLFactor (n - k) =
        (gaussianRationalLCore (n - k) : ℝ) * Real.pi ^ (n - k) := fun k hk ↦
      gaussianCompletedLFactor_eq_ratCore_mul_pi_pow (by have := Finset.mem_range.mp hk; omega)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, hpi_sum]
  have hcore_ne : (∏ k ∈ Finset.range m, (gaussianRationalLCore (n - k) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k hk ↦ Rat.cast_ne_zero.mpr
      (gaussianRationalLCore_pos (by have := Finset.mem_range.mp hk; omega)).ne')
  have hpi_ne : Real.pi ^ stiefelPiExp n m ≠ 0 := pow_ne_zero _ Real.pi_pos.ne'
  have hgam_ne : (∏ j ∈ Finset.range m, ((n - 1 - j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hL_ne : (detL : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hL.ne'
  have hT_ne : (detT : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hT.ne'
  have hdetL_pow : ((detL : ℝ) ^ (-(m : ℝ))) = ((detL ^ (-(m : ℤ)) : ℚ) : ℝ) := by
    rw [show -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]; push_cast; rfl
  have hdetT_pow : ((detT : ℝ) ^ ((n : ℝ) - (m : ℝ))) =
      ((detT ^ ((n : ℤ) - (m : ℤ)) : ℚ) : ℝ) := by
    rw [show (n : ℝ) - (m : ℝ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast]
    push_cast; rfl
  rw [hprod_factor, hdetL_pow, hdetT_pow, mul_pow, gaussianUnramifiedRatioRat,
    unramifiedRationalCore, mul_inv, Finset.prod_inv_distrib]
  push_cast
  field_simp [hcore_ne, hpi_ne, hgam_ne, hL_ne, hT_ne]

/-! ### 3. Local Density Rationality, Laurent-Polynomial Clearing, and Product Formula -/

/-- Fundamental reduced-denominator divisibility: if a rational number `x : ℚ` satisfies
`x = (N : ℚ) / (D : ℚ)` with `N : ℤ` and `D : ℕ`, then `x.den ∣ D`. -/
theorem rat_den_dvd_of_eq_int_div_nat {x : ℚ} {N : ℤ} {D : ℕ}
    (hx : x = (N : ℚ) / (D : ℚ)) :
    x.den ∣ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact dvd_zero x.den
  · have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hrat_eq : (x.num : ℚ) / (x.den : ℚ) = (N : ℚ) / (D : ℚ) := by
      rw [Rat.num_div_den, hx]
    have hcross_z : x.num * (D : ℤ) = N * (x.den : ℤ) := by
      exact_mod_cast (div_eq_div_iff hden_ne hD_ne).mp hrat_eq
    have habs_eq : x.num.natAbs * D = N.natAbs * x.den := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congr_arg Int.natAbs hcross_z
    exact x.reduced.symm.dvd_of_dvd_mul_left ⟨N.natAbs, by linarith⟩

/-- Exact rational counterpart of `localUnimodularFactor sp q n m`. -/
@[expose]
def unimodularLocalRat (sp : PlaceSplitting) (q n m : ℕ) : ℚ :=
  ∏ k ∈ Finset.range m, (1 - ((placeCharSign sp : ℚ) ^ (n - k)) / ((q : ℚ) ^ (n - k)))

/-- Every unimodular local Hermitian density `localUnimodularFactor sp q n m` is the real cast of
the rational number `unimodularLocalRat sp q n m`. -/
theorem localUnimodularFactor_eq_ratCast (sp : PlaceSplitting) (q n m : ℕ) :
    localUnimodularFactor sp q n m = (unimodularLocalRat sp q n m : ℝ) := by
  have hdef : localUnimodularFactor sp q n m =
      ∏ k ∈ Finset.range m,
        (1 - ((placeCharSign sp : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k))) := rfl
  rw [hdef, unimodularLocalRat]
  push_cast
  rfl

/-- Exact denominator clearing for `unimodularLocalRat sp q n m`: for all `q ≠ 0` and `m ≤ n`,
multiplying by `q ^ stiefelPiExp n m` clears it to an explicit integer product. -/
theorem q_pow_stiefelPiExp_mul_unimodularLocalRat_eq_int (sp : PlaceSplitting) {q n m : ℕ}
    (hq : q ≠ 0) (hmn : m ≤ n) :
    (q : ℚ) ^ stiefelPiExp n m * unimodularLocalRat sp q n m =
      ((∏ k ∈ Finset.range m, ((q : ℤ) ^ (n - k) - (placeCharSign sp) ^ (n - k)) : ℤ) : ℚ) := by
  have hsum : (∏ k ∈ Finset.range m, (q : ℚ) ^ (n - k)) = (q : ℚ) ^ stiefelPiExp n m := by
    rw [Finset.prod_pow_eq_pow_sum]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [sum_range_codim_eq_stiefelPiExp hm hmn]
  rw [← hsum, unimodularLocalRat, ← Finset.prod_mul_distrib, Int.cast_prod]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  have hq0 : (q : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)
  push_cast
  field_simp [hq0]

/-- Reduced denominator divisibility `(unimodularLocalRat sp q n m).den ∣ q ^ stiefelPiExp n m`
for all `q ≠ 0` and `m ≤ n`. -/
theorem unimodularLocalRat_den_dvd (sp : PlaceSplitting) {q n m : ℕ}
    (hq : q ≠ 0) (hmn : m ≤ n) :
    (unimodularLocalRat sp q n m).den ∣ q ^ stiefelPiExp n m := by
  have hqpow_ne : ((q ^ stiefelPiExp n m : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ hq)
  have hx : unimodularLocalRat sp q n m =
      ((∏ k ∈ Finset.range m, ((q : ℤ) ^ (n - k) - (placeCharSign sp) ^ (n - k)) : ℤ) : ℚ) /
        ((q ^ stiefelPiExp n m : ℕ) : ℚ) := by
    rw [← q_pow_stiefelPiExp_mul_unimodularLocalRat_eq_int sp hq hmn]
    push_cast; field_simp [hqpow_ne]
  exact rat_den_dvd_of_eq_int_div_nat hx

/-- Generic local Laurent polynomial `F_q(e, c) = ∑_{r=0}^{e} c_r q^{-r} ∈ ℚ` with integral
coefficients `c : ℕ → ℤ`. -/
@[expose]
def hironakaLaurentPoly (q e : ℕ) (c : ℕ → ℤ) : ℚ :=
  ∑ r ∈ Finset.range (e + 1), (c r : ℚ) * (((q : ℚ) ^ r))⁻¹

/-- At valuation bound `e = 0`, `hironakaLaurentPoly q 0 c = c 0`. -/
@[scoped simp]
lemma hironakaLaurentPoly_zero_deg (q : ℕ) (c : ℕ → ℤ) :
    hironakaLaurentPoly q 0 c = (c 0 : ℚ) := by
  simp [hironakaLaurentPoly]

/-- Unimodular constant-term normalization guard: when all higher Laurent coefficients vanish
(`c r = 0` for `1 ≤ r ≤ e`), `hironakaLaurentPoly q e c = 1` if and only if `c 0 = 1`. -/
theorem hironakaLaurentPoly_eq_one_iff (q e : ℕ) {c : ℕ → ℤ}
    (hvan : ∀ r : ℕ, 1 ≤ r → r ≤ e → c r = 0) :
    hironakaLaurentPoly q e c = 1 ↔ c 0 = 1 := by
  rw [hironakaLaurentPoly, Finset.sum_range_succ']
  have htail : (∑ k ∈ Finset.range e, (c (k + 1) : ℚ) * (((q : ℚ) ^ (k + 1)))⁻¹) = 0 := by
    refine Finset.sum_eq_zero (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    simp [hvan (k + 1) (by omega) (by omega)]
  rw [htail, zero_add, pow_zero, inv_one, mul_one]
  exact_mod_cast Iff.rfl

/-- Unimodular reduction: when `c 0 = 1` and `c r = 0` for all `1 ≤ r ≤ e`,
`hironakaLaurentPoly q e c = 1`. -/
theorem hironakaLaurentPoly_unimodular (q e : ℕ) {c : ℕ → ℤ} (hc0 : c 0 = 1)
    (hvan : ∀ r : ℕ, 1 ≤ r → r ≤ e → c r = 0) :
    hironakaLaurentPoly q e c = 1 :=
  (hironakaLaurentPoly_eq_one_iff q e hvan).mpr hc0

/-- Cleared integer numerator `∑_{r=0}^{e} c_r q^{e - r} ∈ ℤ` obtained on multiplying
`hironakaLaurentPoly q e c` by `q^e`. -/
@[expose]
def hironakaClearedInt (q e : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ r ∈ Finset.range (e + 1), c r * (q : ℤ) ^ (e - r)

/-- Exact denominator clearing: for every `q ≠ 0`, `e : ℕ`, and `c : ℕ → ℤ`,
`q^e * hironakaLaurentPoly q e c = (hironakaClearedInt q e c : ℚ)`. -/
theorem q_pow_mul_hironakaLaurentPoly_eq_int {q : ℕ} (hq : q ≠ 0) (e : ℕ) (c : ℕ → ℤ) :
    (q : ℚ) ^ e * hironakaLaurentPoly q e c = (hironakaClearedInt q e c : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [hironakaLaurentPoly, Finset.mul_sum, hironakaClearedInt, Int.cast_sum]
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  have hle : r ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : (q : ℚ) ^ e * (((q : ℚ) ^ r))⁻¹ = (q : ℚ) ^ (e - r) := by
    nth_rw 1 [← Nat.sub_add_cancel hle]
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hq0), mul_one]
  push_cast
  calc (q : ℚ) ^ e * ((c r : ℚ) * (((q : ℚ) ^ r))⁻¹)
      = (c r : ℚ) * ((q : ℚ) ^ e * (((q : ℚ) ^ r))⁻¹) := by ring
    _ = (c r : ℚ) * (q : ℚ) ^ (e - r) := by rw [hpow]

/-- Bridge from an integral polynomial `P : Polynomial ℤ` of degree `≤ e`: evaluating `P` at
`ε * q⁻¹` yields `hironakaLaurentPoly q e (fun r ↦ ε ^ r * P.coeff r)`. -/
theorem poly_eval_inv_eq_hironakaLaurentPoly (P : Polynomial ℤ) {e : ℕ} (hdeg : P.natDegree ≤ e)
    (ε : ℤ) (q : ℕ) :
    (P.map (Int.castRingHom ℚ)).eval ((ε : ℚ) * (q : ℚ)⁻¹) =
      hironakaLaurentPoly q e (fun r ↦ ε ^ r * P.coeff r) := by
  have hmdeg : (P.map (Int.castRingHom ℚ)).natDegree < e + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hdeg)
  rw [Polynomial.eval_eq_sum_range' hmdeg, hironakaLaurentPoly]
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  rw [Polynomial.coeff_map, eq_intCast]
  push_cast
  rw [mul_pow, inv_pow]
  ring

/-- Clearing the evaluation of any `P : Polynomial ℤ` with `P.natDegree ≤ e` at `ε * q⁻¹`
by `q^e` yields an exact integer `hironakaClearedInt q e (fun r ↦ ε ^ r * P.coeff r)`
for `q ≠ 0`. -/
theorem q_pow_mul_poly_eval_inv_eq_int (P : Polynomial ℤ) {e : ℕ} (hdeg : P.natDegree ≤ e)
    (ε : ℤ) {q : ℕ} (hq : q ≠ 0) :
    (q : ℚ) ^ e * (P.map (Int.castRingHom ℚ)).eval ((ε : ℚ) * (q : ℚ)⁻¹) =
      (hironakaClearedInt q e (fun r ↦ ε ^ r * P.coeff r) : ℚ) := by
  rw [poly_eval_inv_eq_hironakaLaurentPoly P hdeg ε q,
    q_pow_mul_hironakaLaurentPoly_eq_int hq e (fun r ↦ ε ^ r * P.coeff r)]

/-- Reversed Laurent polynomial `∑_{r=0}^{e} c_{e - r} q^{-r}` arising under local
functional-equation duality. -/
@[expose]
def hironakaDualLaurentPoly (q e : ℕ) (c : ℕ → ℤ) : ℚ :=
  ∑ r ∈ Finset.range (e + 1), (c (e - r) : ℚ) * (((q : ℚ) ^ r))⁻¹

/-- Palindromic reciprocity: whenever `c (e - r) = c r` for all `r ≤ e`,
`hironakaDualLaurentPoly q e c = hironakaLaurentPoly q e c`. -/
theorem hironakaLaurentPoly_palindromic (q e : ℕ) {c : ℕ → ℤ}
    (hpal : ∀ r : ℕ, r ≤ e → c (e - r) = c r) :
    hironakaDualLaurentPoly q e c = hironakaLaurentPoly q e c :=
  Finset.sum_congr rfl (fun r hr ↦ by rw [hpal r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))])

/-- Strict positivity in `ℤ` of `hironakaClearedInt q e c` whenever `q ≠ 0`, `1 ≤ c 0`, and
higher coefficients `c r` (`1 ≤ r ≤ e`) are nonnegative. -/
theorem hironakaClearedInt_pos_of_nonneg {q : ℕ} (hq : q ≠ 0) (e : ℕ) {c : ℕ → ℤ}
    (hc0 : 1 ≤ c 0) (hnonneg : ∀ r : ℕ, 1 ≤ r → r ≤ e → 0 ≤ c r) :
    0 < hironakaClearedInt q e c := by
  rw [hironakaClearedInt, Finset.sum_range_succ']
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hhead : 0 < c 0 * (q : ℤ) ^ (e - 0) :=
    mul_pos (lt_of_lt_of_le zero_lt_one hc0) (pow_pos hq_pos _)
  have htail : 0 ≤ ∑ k ∈ Finset.range e, c (k + 1) * (q : ℤ) ^ (e - (k + 1)) :=
    Finset.sum_nonneg (fun k hk ↦ mul_nonneg
      (hnonneg (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega))
      (pow_nonneg hq_pos.le _))
  linarith

/-- Strict positivity in `ℚ` of `hironakaLaurentPoly q e c` whenever `q ≠ 0`, `1 ≤ c 0`, and
higher coefficients `c r` (`1 ≤ r ≤ e`) are nonnegative. -/
theorem hironakaLaurentPoly_pos_of_nonneg {q : ℕ} (hq : q ≠ 0) (e : ℕ) {c : ℕ → ℤ}
    (hc0 : 1 ≤ c 0) (hnonneg : ∀ r : ℕ, 1 ≤ r → r ≤ e → 0 ≤ c r) :
    0 < hironakaLaurentPoly q e c := by
  have hq_pos : (0 : ℚ) < (q : ℚ) ^ e := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)) e
  have hprod : (0 : ℚ) < (q : ℚ) ^ e * hironakaLaurentPoly q e c := by
    rw [q_pow_mul_hironakaLaurentPoly_eq_int hq e c]
    exact Int.cast_pos.mpr (hironakaClearedInt_pos_of_nonneg hq e hc0 hnonneg)
  exact pos_of_mul_pos_right hprod hq_pos.le

/-- Alternating sign sequence `(-1)^r` governing Nagaoka's rank-`1` local Hermitian representation
polynomial at an inert prime of valuation `a`. -/
@[expose]
def nagaokaInertAltCoeffs : ℕ → ℤ := fun r ↦ (-1 : ℤ) ^ r

/-- At index `0`, `nagaokaInertAltCoeffs 0 = 1`. -/
@[scoped simp]
lemma nagaokaInertAltCoeffs_zero : nagaokaInertAltCoeffs 0 = 1 := rfl

/-- Exact telescoping identity `(Q + 1) * ∑_{r=0}^{a} (-1)^r Q^{a - r} = Q^{a + 1} + (-1)^a`. -/
theorem nagaokaInertCleared_mul_add_one (Q a : ℕ) :
    ((Q : ℤ) + 1) * hironakaClearedInt Q a nagaokaInertAltCoeffs =
      (Q : ℤ) ^ (a + 1) + (-1 : ℤ) ^ a := by
  induction a with
  | zero => simp [hironakaClearedInt, nagaokaInertAltCoeffs]
  | succ k ih =>
    have hstep : hironakaClearedInt Q (k + 1) nagaokaInertAltCoeffs =
        (Q : ℤ) * hironakaClearedInt Q k nagaokaInertAltCoeffs + (-1 : ℤ) ^ (k + 1) := by
      rw [hironakaClearedInt, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        hironakaClearedInt, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun r hr ↦ ?_)
      rw [show k + 1 - r = (k - r) + 1 by have := Finset.mem_range.mp hr; omega, pow_succ]
      dsimp only [nagaokaInertAltCoeffs]; ring
    calc ((Q : ℤ) + 1) * hironakaClearedInt Q (k + 1) nagaokaInertAltCoeffs
        = (Q : ℤ) * (((Q : ℤ) + 1) * hironakaClearedInt Q k nagaokaInertAltCoeffs) +
            ((Q : ℤ) + 1) * (-1 : ℤ) ^ (k + 1) := by rw [hstep]; ring
      _ = (Q : ℤ) * ((Q : ℤ) ^ (k + 1) + (-1 : ℤ) ^ k) +
            ((Q : ℤ) + 1) * (-1 : ℤ) ^ (k + 1) := by rw [ih]
      _ = (Q : ℤ) ^ (k + 2) + (-1 : ℤ) ^ (k + 1) := by
        rw [pow_succ (-1 : ℤ) k, pow_succ' (Q : ℤ) (k + 1)]; ring

/-- Strict positivity in `ℤ` of Nagaoka's alternating inert cleared polynomial
`hironakaClearedInt Q a nagaokaInertAltCoeffs` for every `2 ≤ Q` and `a : ℕ`. -/
theorem nagaokaInertCleared_pos {Q : ℕ} (hQ : 2 ≤ Q) (a : ℕ) :
    0 < hironakaClearedInt Q a nagaokaInertAltCoeffs := by
  have hQ1 : (0 : ℤ) < (Q : ℤ) + 1 := by linarith [(by exact_mod_cast hQ : (2 : ℤ) ≤ Q)]
  have hQpow : (2 : ℤ) ≤ (Q : ℤ) ^ (a + 1) := by
    have hpow : (2 : ℕ) ≤ Q ^ (a + 1) :=
      le_trans hQ (Nat.le_self_pow (Nat.succ_ne_zero a) Q)
    exact_mod_cast hpow
  have hsign : (-1 : ℤ) ≤ (-1 : ℤ) ^ a := by
    rcases Nat.even_or_odd a with h | h
    · rw [Even.neg_one_pow h]; decide
    · rw [Odd.neg_one_pow h]
  have hmul : 0 < ((Q : ℤ) + 1) * hironakaClearedInt Q a nagaokaInertAltCoeffs := by
    rw [nagaokaInertCleared_mul_add_one]; linarith
  exact pos_of_mul_pos_right hmul hQ1.le

/-- Strict positivity in `ℚ` of Nagaoka's alternating inert Laurent polynomial
`hironakaLaurentPoly Q a nagaokaInertAltCoeffs` for every `2 ≤ Q` and `a : ℕ`. -/
theorem nagaokaInertLaurentPoly_pos {Q : ℕ} (hQ : 2 ≤ Q) (a : ℕ) :
    0 < hironakaLaurentPoly Q a nagaokaInertAltCoeffs := by
  have hQ_pos : (0 : ℚ) < (Q : ℚ) ^ a := pow_pos (by exact_mod_cast (by omega : 0 < Q)) a
  have hprod : (0 : ℚ) < (Q : ℚ) ^ a * hironakaLaurentPoly Q a nagaokaInertAltCoeffs := by
    rw [q_pow_mul_hironakaLaurentPoly_eq_int (by omega) a nagaokaInertAltCoeffs]
    exact Int.cast_pos.mpr (nagaokaInertCleared_pos hQ a)
  exact pos_of_mul_pos_right hprod hQ_pos.le

/-- Geometric power sequence `k^r` governing Nagaoka's rank-`1` local Hermitian representation
polynomial at a split prime with codimension factor `k`. -/
@[expose]
def nagaokaSplitGeomCoeffs (k r : ℕ) : ℤ := (k : ℤ) ^ r

/-- At index `0`, `nagaokaSplitGeomCoeffs k 0 = 1`. -/
@[scoped simp]
lemma nagaokaSplitGeomCoeffs_zero (k : ℕ) : nagaokaSplitGeomCoeffs k 0 = 1 := rfl

/-- Exact geometric telescoping identity
`(Q - k) * ∑_{r=0}^{a} k^r Q^{a - r} = Q^{a + 1} - k^{a + 1}`. -/
theorem nagaokaSplitCleared_mul_sub (Q k a : ℕ) :
    ((Q : ℤ) - (k : ℤ)) * hironakaClearedInt Q a (nagaokaSplitGeomCoeffs k) =
      (Q : ℤ) ^ (a + 1) - (k : ℤ) ^ (a + 1) := by
  induction a with
  | zero => simp [hironakaClearedInt, nagaokaSplitGeomCoeffs]
  | succ m ih =>
    have hstep : hironakaClearedInt Q (m + 1) (nagaokaSplitGeomCoeffs k) =
        (Q : ℤ) * hironakaClearedInt Q m (nagaokaSplitGeomCoeffs k) + (k : ℤ) ^ (m + 1) := by
      rw [hironakaClearedInt, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        hironakaClearedInt, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun r hr ↦ ?_)
      rw [show m + 1 - r = (m - r) + 1 by have := Finset.mem_range.mp hr; omega, pow_succ]
      ring
    calc ((Q : ℤ) - (k : ℤ)) * hironakaClearedInt Q (m + 1) (nagaokaSplitGeomCoeffs k)
        = (Q : ℤ) * (((Q : ℤ) - (k : ℤ)) *
            hironakaClearedInt Q m (nagaokaSplitGeomCoeffs k)) +
            ((Q : ℤ) - (k : ℤ)) * (k : ℤ) ^ (m + 1) := by rw [hstep]; ring
      _ = (Q : ℤ) * ((Q : ℤ) ^ (m + 1) - (k : ℤ) ^ (m + 1)) +
            ((Q : ℤ) - (k : ℤ)) * (k : ℤ) ^ (m + 1) := by rw [ih]
      _ = (Q : ℤ) ^ (m + 2) - (k : ℤ) ^ (m + 2) := by
        rw [pow_succ' (Q : ℤ) (m + 1), pow_succ' (k : ℤ) (m + 1)]; ring

/-- Strict positivity in `ℤ` of Nagaoka's split cleared polynomial for all `Q ≠ 0`, `k`, and `a`. -/
theorem nagaokaSplitCleared_pos {Q : ℕ} (hQ : Q ≠ 0) (k a : ℕ) :
    0 < hironakaClearedInt Q a (nagaokaSplitGeomCoeffs k) :=
  hironakaClearedInt_pos_of_nonneg hQ a (by simp [nagaokaSplitGeomCoeffs])
    (fun r _ _ ↦ pow_nonneg (Int.natCast_nonneg k) r)

/-- Strict local split-over-inert dominance for Nagaoka's bad-place valuation polynomials at any
positive valuation `1 ≤ a` (`Q ≠ 0`). -/
theorem nagaokaInertCleared_lt_splitCleared {Q a : ℕ} (hQ : Q ≠ 0) (ha : 1 ≤ a) :
    hironakaClearedInt Q a nagaokaInertAltCoeffs <
      hironakaClearedInt Q a (nagaokaSplitGeomCoeffs 1) := by
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hQ)
  refine Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hQ_pos.le _))
    ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  · simp only [nagaokaInertAltCoeffs, nagaokaSplitGeomCoeffs, Nat.cast_one, one_pow]
    rcases Nat.even_or_odd r with h | h
    · rw [Even.neg_one_pow h]
    · rw [Odd.neg_one_pow h]; decide
  · simp only [nagaokaInertAltCoeffs, nagaokaSplitGeomCoeffs, pow_one, Nat.cast_one, neg_mul,
      one_mul]
    linarith [pow_pos hQ_pos (a - 1)]

/-- Coefficientwise additivity of `hironakaLaurentPoly`. -/
lemma hironakaLaurentPoly_add (q e : ℕ) (c₁ c₂ : ℕ → ℤ) :
    hironakaLaurentPoly q e (fun r ↦ c₁ r + c₂ r) =
      hironakaLaurentPoly q e c₁ + hironakaLaurentPoly q e c₂ := by
  simp only [hironakaLaurentPoly, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Finite product `∏_{v ∈ S} F_{q_v, e_v}(c_v) ∈ ℚ` of local Laurent factors across a finite
place set `S`. -/
@[expose]
def badPlaceEulerProduct {ι : Type*} (S : Finset ι) (q e : ι → ℕ) (c : ι → ℕ → ℤ) : ℚ :=
  ∏ v ∈ S, hironakaLaurentPoly (q v) (e v) (c v)

/-- When the finite place set `S` is empty, `badPlaceEulerProduct ∅ q e c = 1`. -/
@[scoped simp]
lemma badPlaceEulerProduct_empty {ι : Type*} (q e : ι → ℕ) (c : ι → ℕ → ℤ) :
    badPlaceEulerProduct (∅ : Finset ι) q e c = 1 := by
  simp [badPlaceEulerProduct]

/-- Cleared multi-place integer numerator `∏_{v ∈ S} hironakaClearedInt (q v) (e v) (c v) ∈ ℤ`. -/
@[expose]
def badPlaceClearedIntProd {ι : Type*} (S : Finset ι) (q e : ι → ℕ) (c : ι → ℕ → ℤ) : ℤ :=
  ∏ v ∈ S, hironakaClearedInt (q v) (e v) (c v)

/-- Simultaneous denominator clearing across a finite place set `S`: whenever `q v ≠ 0` for all
`v ∈ S`, multiplying `badPlaceEulerProduct S q e c` by `∏_{v ∈ S} q_v^{e_v}` produces the exact
integer `badPlaceClearedIntProd S q e c`. -/
theorem badPlace_product_clears_to_int {ι : Type*} (S : Finset ι) {q : ι → ℕ}
    (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) (c : ι → ℕ → ℤ) :
    (∏ v ∈ S, (q v : ℚ) ^ (e v)) * badPlaceEulerProduct S q e c =
      (badPlaceClearedIntProd S q e c : ℚ) := by
  rw [badPlaceEulerProduct, ← Finset.prod_mul_distrib, badPlaceClearedIntProd, Int.cast_prod]
  exact Finset.prod_congr rfl
    (fun v hv ↦ q_pow_mul_hironakaLaurentPoly_eq_int (hq v hv) (e v) (c v))

/-- Strict positivity of `badPlaceClearedIntProd S q e c` whenever each local cleared factor
`hironakaClearedInt (q v) (e v) (c v)` (`v ∈ S`) is strictly positive in `ℤ`. -/
theorem badPlaceClearedIntProd_pos {ι : Type*} (S : Finset ι) {q e : ι → ℕ} {c : ι → ℕ → ℤ}
    (hpos : ∀ v ∈ S, 0 < hironakaClearedInt (q v) (e v) (c v)) :
    0 < badPlaceClearedIntProd S q e c :=
  Finset.prod_pos hpos

/-- Positivity and simultaneous integer clearing for an arbitrary finite place-indexed family
`(S : Finset ι, q, e, c)` with `q v ≠ 0` and positive local cleared numerators. -/
theorem badPlaceEulerProduct_pos_and_clears {ι : Type*} (S : Finset ι) {q e : ι → ℕ}
    {c : ι → ℕ → ℤ} (hq : ∀ v ∈ S, q v ≠ 0)
    (hpos : ∀ v ∈ S, 0 < hironakaClearedInt (q v) (e v) (c v)) :
    0 < badPlaceEulerProduct S q e c ∧
      (∏ v ∈ S, (q v : ℚ) ^ (e v)) * badPlaceEulerProduct S q e c =
        (badPlaceClearedIntProd S q e c : ℚ) := by
  have hclear := badPlace_product_clears_to_int S hq e c
  have hpow : (0 : ℚ) < ∏ v ∈ S, (q v : ℚ) ^ (e v) :=
    Finset.prod_pos (fun v hv ↦ pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hq v hv))) _)
  have hmul : (0 : ℚ) < (∏ v ∈ S, (q v : ℚ) ^ (e v)) * badPlaceEulerProduct S q e c := by
    rw [hclear]; exact Int.cast_pos.mpr (badPlaceClearedIntProd_pos S hpos)
  exact ⟨pos_of_mul_pos_right hmul hpow.le, hclear⟩

example :
    let q : Fin 2 → ℕ := ![2, 3]
    let e : Fin 2 → ℕ := ![1, 2]
    let c : Fin 2 → ℕ → ℤ := fun v ↦
      if v = 0 then nagaokaSplitGeomCoeffs 1 else nagaokaInertAltCoeffs
    0 < badPlaceEulerProduct Finset.univ q e c ∧
      (∏ v : Fin 2, (q v : ℚ) ^ (e v)) * badPlaceEulerProduct Finset.univ q e c =
        (badPlaceClearedIntProd Finset.univ q e c : ℚ) := by
  refine badPlaceEulerProduct_pos_and_clears Finset.univ (fun v _ ↦ by fin_cases v <;> decide)
    (fun v _ ↦ ?_)
  fin_cases v
  · simpa using nagaokaSplitCleared_pos (by decide : 2 ≠ 0) 1 1
  · simpa using nagaokaInertCleared_pos (by decide : 2 ≤ 3) 2

/-- Global determinant product factor `(detT : ℚ)^{n - m} * ∏_{v ∈ S} p_v^{-valT(v)(n - m)}`
formulated with exact integer `zpow` exponent `(n : ℤ) - (m : ℤ)` across all `n, m : ℕ`. -/
@[expose]
def globalDetProductFactor {ι : Type*} (detT n m : ℕ) (S : Finset ι) (p valT : ι → ℕ) : ℚ :=
  (detT : ℚ) ^ ((n : ℤ) - (m : ℤ)) *
    ∏ v ∈ S, (p v : ℚ) ^ (-((valT v : ℤ) * ((n : ℤ) - (m : ℤ))))

/-- Adelic product-formula determinant cancellation: whenever `detT = ∏_{v ∈ S} p_v^{valT(v)}`
with `p_v ≠ 0`, `globalDetProductFactor detT n m S p valT = 1` identically for all `n, m : ℕ`. -/
theorem globalDetProductFactor_eq_one {ι : Type*} {detT n m : ℕ} {S : Finset ι}
    {p valT : ι → ℕ} (hp : ∀ v ∈ S, p v ≠ 0) (hFact : detT = ∏ v ∈ S, (p v) ^ (valT v)) :
    globalDetProductFactor detT n m S p valT = 1 := by
  rw [globalDetProductFactor, hFact, Nat.cast_prod, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun v hv ↦ ?_)
  have hp0 : (p v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp v hv)
  rw [Nat.cast_pow, ← zpow_natCast, ← zpow_mul, zpow_neg]
  exact mul_inv_cancel₀ (zpow_ne_zero _ hp0)

/-! ### 4. Genus-Averaged Fourier Coefficients and Bounded-Denominator Theorems -/

/-- Rational rank-`r` Fourier coefficient combining `unramifiedRationalCore n r qL` with a
rank-indexed modification `badRankFactor`. -/
@[expose]
def eisensteinGenusFourierCoeff (n r : ℕ) (qL : ℕ → ℚ) (badRankFactor : ℕ → ℚ) : ℚ :=
  unramifiedRationalCore n r qL * ∏ j ∈ Finset.range r, badRankFactor j

/-- Exact constant-term normalization at `r = 0`:
`eisensteinGenusFourierCoeff n 0 qL badRankFactor = 1`. -/
@[scoped simp]
theorem eisensteinGenusFourierCoeff_zero_rank (n : ℕ) (qL badRankFactor : ℕ → ℚ) :
    eisensteinGenusFourierCoeff n 0 qL badRankFactor = 1 := by
  simp [eisensteinGenusFourierCoeff]

/-- Rank-step recurrence for `eisensteinGenusFourierCoeff`. -/
lemma eisensteinGenusFourierCoeff_succ_rank (n r : ℕ) (qL badRankFactor : ℕ → ℚ) :
    eisensteinGenusFourierCoeff n (r + 1) qL badRankFactor =
      eisensteinGenusFourierCoeff n r qL badRankFactor * (qL (n - r) * badRankFactor r) := by
  rw [eisensteinGenusFourierCoeff, eisensteinGenusFourierCoeff,
    unramifiedRationalCore_succ, Finset.prod_range_succ]
  ring

/-- Strict positivity `0 < eisensteinGenusFourierCoeff n m qL badRankFactor` whenever
`m = 0 ∨ m + 1 ≤ n` (covering the convergent range `2 * m < n`), `0 < qL s` for `2 ≤ s`, and
`0 < badRankFactor j` for `j < m`. -/
theorem eisensteinGenusFourierCoeff_pos {n m : ℕ} (hmn : m = 0 ∨ m + 1 ≤ n)
    {qL : ℕ → ℚ} (hqL : ∀ s : ℕ, 2 ≤ s → 0 < qL s) {badRankFactor : ℕ → ℚ}
    (hBad : ∀ j < m, 0 < badRankFactor j) :
    0 < eisensteinGenusFourierCoeff n m qL badRankFactor :=
  mul_pos (unramifiedRationalCore_pos hmn hqL)
    (Finset.prod_pos (fun j hj ↦ hBad j (Finset.mem_range.mp hj)))

/-- Unimodular collapse: when `badRankFactor j = 1` for all `j < m`,
`eisensteinGenusFourierCoeff n m qL badRankFactor = unramifiedRationalCore n m qL`. -/
theorem eisensteinGenusFourierCoeff_unimodular (n m : ℕ) (qL : ℕ → ℚ)
    {badRankFactor : ℕ → ℚ} (hOne : ∀ j < m, badRankFactor j = 1) :
    eisensteinGenusFourierCoeff n m qL badRankFactor = unramifiedRationalCore n m qL := by
  rw [eisensteinGenusFourierCoeff, Finset.prod_eq_one (fun j hj ↦ hOne j (Finset.mem_range.mp hj)),
    mul_one]

/-- Uniform denominator `numMass * coreDen * ∏_{v ∈ S} q_v^{e_v}` independent of local Laurent
coefficients `c`. -/
@[expose]
def uniformFourierDenom {ι : Type*} (numMass coreDen : ℕ) (S : Finset ι) (q e : ι → ℕ) : ℕ :=
  numMass * coreDen * ∏ v ∈ S, (q v) ^ (e v)

/-- Strict positivity of `uniformFourierDenom` whenever `numMass ≠ 0`, `coreDen ≠ 0`, and
`q v ≠ 0` for every `v ∈ S`. -/
theorem uniformFourierDenom_pos {ι : Type*} {numMass coreDen : ℕ}
    (hNum : numMass ≠ 0) (hCore : coreDen ≠ 0) {S : Finset ι} {q : ι → ℕ}
    (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) :
    0 < uniformFourierDenom numMass coreDen S q e :=
  Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hNum) (Nat.pos_of_ne_zero hCore))
    (Finset.prod_pos (fun v hv ↦ Nat.pow_pos (Nat.pos_of_ne_zero (hq v hv))))

/-- Rational expression combining inverse genus mass `denMass / numMass`, unramified core
`coreNum / coreDen`, and finite-place Laurent product `badPlaceEulerProduct S q e c`. -/
@[expose]
def genusFourierCoeffWithMass {ι : Type*} (numMass denMass coreNum coreDen : ℕ)
    (S : Finset ι) (q e : ι → ℕ) (c : ι → ℕ → ℤ) : ℚ :=
  ((denMass : ℚ) / (numMass : ℚ)) * ((coreNum : ℚ) / (coreDen : ℚ)) *
    badPlaceEulerProduct S q e c

/-- Unit-mass normalization guard: when `numMass ≠ 0`, `coreNum = coreDen` (`coreDen ≠ 0`), and
`badPlaceEulerProduct S q e c = 1`, `genusFourierCoeffWithMass` equals `1` if and only if
`denMass = numMass`. -/
theorem genusFourierCoeffWithMass_eq_one_iff {ι : Type*}
    {numMass denMass coreDen : ℕ} (hNumM : numMass ≠ 0) (hDenC : coreDen ≠ 0)
    {S : Finset ι} {q e : ι → ℕ} {c : ι → ℕ → ℤ}
    (hBadOne : badPlaceEulerProduct S q e c = 1) :
    genusFourierCoeffWithMass numMass denMass coreDen coreDen S q e c = 1 ↔ denMass = numMass := by
  rw [genusFourierCoeffWithMass, hBadOne, div_self (Nat.cast_ne_zero.mpr hDenC), mul_one, mul_one,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hNumM)]
  exact_mod_cast Iff.rfl

/-- Exact denominator clearing for `genusFourierCoeffWithMass`: whenever `numMass ≠ 0`,
`coreDen ≠ 0`, and `∀ v ∈ S, q v ≠ 0`, `genusFourierCoeffWithMass` equals
`((denMass * coreNum : ℤ) * badPlaceClearedIntProd S q e c : ℚ) / uniformFourierDenom`. -/
theorem genusFourierCoeffWithMass_clears_denom {ι : Type*}
    {numMass denMass coreNum coreDen : ℕ} (hNumM : numMass ≠ 0) (hDenC : coreDen ≠ 0)
    {S : Finset ι} {q : ι → ℕ} (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) (c : ι → ℕ → ℤ) :
    genusFourierCoeffWithMass numMass denMass coreNum coreDen S q e c =
      (((denMass : ℤ) * (coreNum : ℤ) * badPlaceClearedIntProd S q e c : ℤ) : ℚ) /
        (uniformFourierDenom numMass coreDen S q e : ℚ) := by
  have hNM0 : (numMass : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNumM
  have hDC0 : (coreDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDenC
  have hProd0 : (∏ v ∈ S, (q v : ℚ) ^ (e v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v hv ↦ pow_ne_zero (e v) (Nat.cast_ne_zero.mpr (hq v hv)))
  rw [genusFourierCoeffWithMass, uniformFourierDenom]
  push_cast
  rw [← badPlace_product_clears_to_int S hq e c]
  field_simp [hNM0, hDC0, hProd0]

/-- Strict positivity of `genusFourierCoeffWithMass` when all numerator and denominator parameters
and the cleared Hironaka product are positive. -/
theorem genusFourierCoeffWithMass_pos {ι : Type*}
    {numMass denMass coreNum coreDen : ℕ} (hNumM : 0 < numMass) (hDenM : 0 < denMass)
    (hNumC : 0 < coreNum) (hDenC : 0 < coreDen) {S : Finset ι} {q : ι → ℕ}
    (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) {c : ι → ℕ → ℤ}
    (hIntPos : 0 < badPlaceClearedIntProd S q e c) :
    0 < genusFourierCoeffWithMass numMass denMass coreNum coreDen S q e c := by
  rw [genusFourierCoeffWithMass_clears_denom hNumM.ne' hDenC.ne' hq e c]
  have hnum :
      (0 : ℚ) < (((denMass : ℤ) * (coreNum : ℤ) * badPlaceClearedIntProd S q e c : ℤ) : ℚ) :=
    Int.cast_pos.mpr (mul_pos (mul_pos (Int.natCast_pos.mpr hDenM) (Int.natCast_pos.mpr hNumC))
      hIntPos)
  exact div_pos hnum (Nat.cast_pos.mpr (uniformFourierDenom_pos hNumM.ne' hDenC.ne' hq e))

/-- Uniform bounded-denominator theorem across an arbitrary index family `𝒯`: one single positive
integer `D_unif > 0` clears `genusFourierCoeffWithMass ... (cFam T)` to an integer for every
`T : 𝒯`. -/
theorem uniform_siegel_braun_bounded_denom {𝒯 ι : Type*}
    {numMass denMass coreNum coreDen : ℕ} (hNumM : numMass ≠ 0) (hDenC : coreDen ≠ 0)
    {S : Finset ι} {q : ι → ℕ} (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) (cFam : 𝒯 → ι → ℕ → ℤ) :
    ∃ D_unif : ℕ, 0 < D_unif ∧ ∀ T : 𝒯, ∃ N : ℤ,
      genusFourierCoeffWithMass numMass denMass coreNum coreDen S q e (cFam T) =
        (N : ℚ) / (D_unif : ℚ) :=
  ⟨uniformFourierDenom numMass coreDen S q e, uniformFourierDenom_pos hNumM hDenC hq e,
    fun T ↦ ⟨(denMass : ℤ) * (coreNum : ℤ) * badPlaceClearedIntProd S q e (cFam T),
      genusFourierCoeffWithMass_clears_denom hNumM hDenC hq e (cFam T)⟩⟩

/-- Reduced denominator divisibility: `(genusFourierCoeffWithMass ...).den` divides
`uniformFourierDenom numMass coreDen S q e`. -/
theorem genusFourierCoeffWithMass_den_dvd {ι : Type*}
    {numMass denMass coreNum coreDen : ℕ} (hNumM : numMass ≠ 0) (hDenC : coreDen ≠ 0)
    {S : Finset ι} {q : ι → ℕ} (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) (c : ι → ℕ → ℤ) :
    (genusFourierCoeffWithMass numMass denMass coreNum coreDen S q e c).den ∣
      uniformFourierDenom numMass coreDen S q e :=
  rat_den_dvd_of_eq_int_div_nat (genusFourierCoeffWithMass_clears_denom hNumM hDenC hq e c)

/-- Sharpness of the `numMass` denominator factor under coprimality: when `numMass ≠ 0`,
`Nat.Coprime numMass denMass`, `coreNum = 1`, `coreDen = 1`, and `S = ∅`, the reduced denominator
of `genusFourierCoeffWithMass` equals `numMass`. -/
theorem genusFourierCoeffWithMass_den_coprime {ι : Type*}
    {numMass denMass : ℕ} (hNumM : numMass ≠ 0) (hCop : Nat.Coprime numMass denMass)
    (q e : ι → ℕ) (c : ι → ℕ → ℤ) :
    (genusFourierCoeffWithMass numMass denMass 1 1 (∅ : Finset ι) q e c).den = numMass := by
  let x : ℚ := genusFourierCoeffWithMass numMass denMass 1 1 (∅ : Finset ι) q e c
  have hx : x = ((denMass : ℤ) : ℚ) / (numMass : ℚ) := by simp [x, genusFourierCoeffWithMass]
  have hdvd1 : x.den ∣ numMass := rat_den_dvd_of_eq_int_div_nat hx
  have hrat_eq : (x.num : ℚ) / (x.den : ℚ) = (denMass : ℚ) / (numMass : ℚ) := by
    rw [Rat.num_div_den]; simpa only [Int.cast_natCast] using hx
  have hcross_z : x.num * (numMass : ℤ) = (denMass : ℤ) * (x.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr x.den_nz)
      (Nat.cast_ne_zero.mpr hNumM)).mp hrat_eq
  have habs_eq : x.num.natAbs * numMass = denMass * x.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congr_arg Int.natAbs hcross_z
  exact Nat.dvd_antisymm hdvd1 (hCop.dvd_of_dvd_mul_left ⟨x.num.natAbs, by linarith⟩)

/-- Prime-support confinement: every prime `p` dividing the reduced denominator of
`genusFourierCoeffWithMass` divides `numMass`, `coreDen`, or some `q v` (`v ∈ S`). -/
theorem prime_dvd_fourier_den_support {ι : Type*}
    {numMass denMass coreNum coreDen : ℕ} (hNumM : numMass ≠ 0) (hDenC : coreDen ≠ 0)
    {S : Finset ι} {q : ι → ℕ} (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) (c : ι → ℕ → ℤ)
    {p : ℕ} (hp : Nat.Prime p)
    (hdvd : p ∣ (genusFourierCoeffWithMass numMass denMass coreNum coreDen S q e c).den) :
    p ∣ numMass ∨ p ∣ coreDen ∨ ∃ v ∈ S, p ∣ q v := by
  have hdvd_unif : p ∣ numMass * coreDen * ∏ v ∈ S, (q v) ^ (e v) :=
    dvd_trans hdvd (genusFourierCoeffWithMass_den_dvd hNumM hDenC hq e c)
  rcases hp.dvd_mul.mp hdvd_unif with hleft | hprod
  · rcases hp.dvd_mul.mp hleft with hM | hC
    · exact Or.inl hM
    · exact Or.inr (Or.inl hC)
  · classical
    rcases Prime.exists_mem_finset_dvd hp.prime hprod with ⟨v, hv, hv_pow⟩
    exact Or.inr (Or.inr ⟨v, hv, hp.dvd_of_dvd_pow hv_pow⟩)

/-- Any prime `ℓ` not dividing `numMass`, `coreDen`, or any `q v` (`v ∈ S`) cannot divide the
reduced denominator of `genusFourierCoeffWithMass`. -/
theorem outside_prime_not_dvd_fourier_den {ι : Type*}
    {numMass denMass coreNum coreDen : ℕ} (hNumM : numMass ≠ 0) (hDenC : coreDen ≠ 0)
    {S : Finset ι} {q : ι → ℕ} (hq : ∀ v ∈ S, q v ≠ 0) (e : ι → ℕ) (c : ι → ℕ → ℤ)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hNotM : ¬ ℓ ∣ numMass) (hNotC : ¬ ℓ ∣ coreDen)
    (hNotS : ∀ v ∈ S, ¬ ℓ ∣ q v) :
    ¬ ℓ ∣ (genusFourierCoeffWithMass numMass denMass coreNum coreDen S q e c).den := by
  intro hdvd
  rcases prime_dvd_fourier_den_support hNumM hDenC hq e c hℓ hdvd with
    hM | hC | ⟨v, hv, hqv⟩
  · exact hNotM hM
  · exact hNotC hC
  · exact hNotS v hv hqv

/-- Single-class unimodular integrality (`numMass = 1`, `coreDen = 1`, `S = ∅`): the reduced
denominator equals `1` unconditionally for all `denMass, coreNum : ℕ`. -/
theorem singleClass_fourier_den_eq_one {ι : Type*} (denMass coreNum : ℕ)
    (q e : ι → ℕ) (c : ι → ℕ → ℤ) :
    (genusFourierCoeffWithMass 1 denMass coreNum 1 (∅ : Finset ι) q e c).den = 1 := by
  have hdvd := genusFourierCoeffWithMass_den_dvd (denMass := denMass) (coreNum := coreNum)
    (q := q) one_ne_zero one_ne_zero (fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)) e c
  simp only [uniformFourierDenom, Finset.prod_empty, mul_one] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Cleared integer numerator `∑_{i ∈ G} denMass * (lcmAut / |Aut(M_i)|) * r(M_i, T)` for
`genusAvgRep G autCard repCount` when `genusMass G autCard = numMass / denMass` and
`|Aut(M_i)| ∣ lcmAut`. -/
@[expose]
def combinatorialGenusClearedNum {ι : Type*} (G : Finset ι) (denMass lcmAut : ℕ)
    (autCard repCount : ι → ℕ) : ℕ :=
  ∑ i ∈ G, denMass * (lcmAut / autCard i) * repCount i

/-- Direct denominator clearing for `genusAvgRep` from `FourierDensityProduct`: if
`genusMass G autCard = numMass / denMass` (`0 < numMass`, `0 < denMass`) and every `autCard i`
divides `lcmAut > 0`, then `numMass * lcmAut` clears `genusAvgRep G autCard repCount` to an
integer. -/
theorem genusAvgRep_clears {ι : Type*} (G : Finset ι)
    {numMass denMass lcmAut : ℕ} (hNumM : 0 < numMass) (hDenM : 0 < denMass)
    (hLcm : 0 < lcmAut) {autCard : ι → ℕ} (repCount : ι → ℕ)
    (hAutDvd : ∀ i ∈ G, autCard i ∣ lcmAut)
    (hMassEq : genusMass G autCard = (numMass : ℚ) / (denMass : ℚ)) :
    genusAvgRep G autCard repCount =
      ((combinatorialGenusClearedNum G denMass lcmAut autCard repCount : ℤ) : ℚ) /
        ((numMass * lcmAut : ℕ) : ℚ) := by
  have hAutPos : ∀ i ∈ G, 0 < autCard i := fun i hi ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    rcases hAutDvd i hi with ⟨k, hk⟩
    rw [h0, zero_mul] at hk; omega
  have hsum_clear :
      (lcmAut : ℚ) * ∑ i ∈ G, ((autCard i : ℚ))⁻¹ * (repCount i : ℚ) =
        ∑ i ∈ G, ((lcmAut / autCard i : ℕ) : ℚ) * (repCount i : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rcases hAutDvd i hi with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left k (hAutPos i hi), Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (hAutPos i hi).ne']
  rw [genusAvgRep_def, hMassEq, Int.cast_natCast, combinatorialGenusClearedNum]
  simp only [Nat.cast_sum, Nat.cast_mul]
  have hnum_factor :
      (∑ i ∈ G, (denMass : ℚ) * ((lcmAut / autCard i : ℕ) : ℚ) * (repCount i : ℚ)) =
        (denMass : ℚ) * ((lcmAut : ℚ) * ∑ i ∈ G, ((autCard i : ℚ))⁻¹ * (repCount i : ℚ)) := by
    rw [hsum_clear, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hnum_factor]
  field_simp [Nat.cast_ne_zero.mpr hNumM.ne', Nat.cast_ne_zero.mpr hDenM.ne',
    Nat.cast_ne_zero.mpr hLcm.ne']

/-- Combinatorial reduced-denominator bound on `genusAvgRep`: `(genusAvgRep G autCard repCount).den`
divides `numMass * lcmAut`. -/
theorem genusAvgRep_den_dvd {ι : Type*} (G : Finset ι)
    {numMass denMass lcmAut : ℕ} (hNumM : 0 < numMass) (hDenM : 0 < denMass)
    (hLcm : 0 < lcmAut) {autCard : ι → ℕ} (repCount : ι → ℕ)
    (hAutDvd : ∀ i ∈ G, autCard i ∣ lcmAut)
    (hMassEq : genusMass G autCard = (numMass : ℚ) / (denMass : ℚ)) :
    (genusAvgRep G autCard repCount).den ∣ numMass * lcmAut :=
  rat_den_dvd_of_eq_int_div_nat (genusAvgRep_clears G hNumM hDenM hLcm repCount hAutDvd hMassEq)

/-! ### 5. Transcendental, `p`-Adic Denominator, and Non-Positive Cone Obstructions -/

/-- Irrationality of every positive integer power `Real.pi ^ k` (`1 ≤ k`), proved unconditionally
from `Real.transcendental_rat_pi`. -/
theorem irrational_pi_pow {k : ℕ} (hk : 1 ≤ k) : Irrational (Real.pi ^ k) := by
  rw [Irrational, Set.mem_range]
  rintro ⟨r, hr⟩
  apply Real.transcendental_rat_pi
  refine ⟨Polynomial.X ^ k - Polynomial.C r, ?_, ?_⟩
  · intro hp0
    have hcoeff := congr_arg (fun P : Polynomial ℚ ↦ P.coeff k) hp0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Polynomial.coeff_zero, ↓reduceIte, ite_eq_right (by omega : k ≠ 0), sub_zero,
      one_ne_zero] at hcoeff
  · simp [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← hr]

/-- Irrationality of `(c : ℝ) * Real.pi ^ k` for every nonzero rational `c ≠ 0` and `1 ≤ k`. -/
theorem irrational_ratCast_mul_pi_pow {c : ℚ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    Irrational ((c : ℝ) * Real.pi ^ k) := by
  rw [mul_comm]
  exact (irrational_pi_pow hk).mul_ratCast hc

/-- Unconditional irrationality of the archimedean Stiefel density `archimedeanStiefelDensity n m
(detL : ℝ) (detT : ℝ)` (and any nonzero rational multiple thereof) for `1 ≤ m ≤ n` and positive
rationals `0 < detL`, `0 < detT`, showing that without the full Euler `L`-product canceling
`π^{stiefelPiExp n m}`, the archimedean density cannot be rational. -/
theorem irrational_ratCast_mul_archimedeanStiefelDensity {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {detL detT r : ℚ} (hL : 0 < detL) (hT : 0 < detT) (hr : r ≠ 0) :
    Irrational ((r : ℝ) * archimedeanStiefelDensity n m (detL : ℝ) (detT : ℝ)) := by
  rw [archimedeanStiefelDensity_def, hermitianStiefelGamma_eq_prod_factorial hmn]
  let c : ℚ := r * ((2 : ℚ) ^ stiefelPiExp n m /
    (∏ j ∈ Finset.range m, ((n - 1 - j).factorial : ℚ))) *
    detL ^ (-(m : ℤ)) * detT ^ ((n : ℤ) - (m : ℤ))
  have hgam_ne : (∏ j ∈ Finset.range m, ((n - 1 - j).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr
    (div_ne_zero (pow_ne_zero _ (by norm_num)) hgam_ne))
    (zpow_ne_zero _ hL.ne')) (zpow_ne_zero _ hT.ne')
  have hdetL : ((detL : ℝ) ^ (-(m : ℝ))) = ((detL ^ (-(m : ℤ)) : ℚ) : ℝ) := by
    rw [show -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]; push_cast; rfl
  have hdetT : ((detT : ℝ) ^ ((n : ℝ) - (m : ℝ))) = ((detT ^ ((n : ℤ) - (m : ℤ)) : ℚ) : ℝ) := by
    rw [show (n : ℝ) - (m : ℝ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast]
    push_cast; rfl
  have heq : (r : ℝ) * (((2 * Real.pi) ^ stiefelPiExp n m /
      (∏ j ∈ Finset.range m, ((n - 1 - j).factorial : ℝ))) *
      (detL : ℝ) ^ (-(m : ℝ)) * (detT : ℝ) ^ ((n : ℝ) - (m : ℝ))) =
      (c : ℝ) * Real.pi ^ stiefelPiExp n m := by
    rw [hdetL, hdetT, mul_pow]; dsimp only [c]; push_cast; ring
  rw [heq]
  exact irrational_ratCast_mul_pi_pow hc_ne (stiefelPiExp_pos hm hmn)

/-- Standalone irrationality of `archimedeanStiefelDensity n m (detL : ℝ) (detT : ℝ)` for
`1 ≤ m ≤ n` and `0 < detL`, `0 < detT`. -/
theorem irrational_archimedeanStiefelDensity {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {detL detT : ℚ} (hL : 0 < detL) (hT : 0 < detT) :
    Irrational (archimedeanStiefelDensity n m (detL : ℝ) (detT : ℝ)) := by
  simpa using irrational_ratCast_mul_archimedeanStiefelDensity hm hmn hL hT one_ne_zero

/-- Exact denominator formula `(((p : ℚ) ^ r)⁻¹).den = p ^ r` for pure negative powers of any
nonzero natural number `p ≠ 0`. -/
theorem inv_nat_pow_den_eq {p : ℕ} (hp : p ≠ 0) (r : ℕ) :
    ((((p : ℚ) ^ r))⁻¹).den = p ^ r := by
  let x : ℚ := (((p : ℚ) ^ r))⁻¹
  have hpr_pos : 0 < p ^ r := Nat.pow_pos (Nat.pos_of_ne_zero hp)
  have hx_eq : x = ((1 : ℤ) : ℚ) / ((p ^ r : ℕ) : ℚ) := by
    simp only [x, inv_eq_one_div, Int.cast_one, Nat.cast_pow]
  have hrat_eq : (x.num : ℚ) / (x.den : ℚ) = 1 / ((p ^ r : ℕ) : ℚ) := by
    rw [Rat.num_div_den]; simpa only [Int.cast_one] using hx_eq
  have hcross_z : x.num * ((p ^ r : ℕ) : ℤ) = (x.den : ℤ) := by
    exact_mod_cast (one_mul (x.den : ℚ)) ▸ (div_eq_div_iff (Nat.cast_ne_zero.mpr x.den_nz)
      (Nat.cast_ne_zero.mpr hpr_pos.ne')).mp hrat_eq
  have habs_eq : x.num.natAbs * p ^ r = x.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congr_arg Int.natAbs hcross_z
  exact Nat.dvd_antisymm (rat_den_dvd_of_eq_int_div_nat hx_eq) ⟨x.num.natAbs, by linarith⟩

/-- Unbounded `p`-adic denominator obstruction: without global product-formula cancellation, pure
local negative powers `((p : ℚ) ^ r)⁻¹` (`2 ≤ p`) admit no uniform denominator bound across
`r : ℕ`. -/
theorem not_exists_den_bound_pure_local {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ D_unif : ℕ, 0 < D_unif ∧ ∀ r : ℕ, ((((p : ℚ) ^ r))⁻¹).den ≤ D_unif := by
  rintro ⟨D_unif, _, hBound⟩
  have hSpec := hBound D_unif
  rw [inv_nat_pow_den_eq (by omega) D_unif] at hSpec
  exact not_lt_of_ge hSpec (Nat.lt_pow_self (lt_of_lt_of_le (by decide : 1 < 2) hp))

/-- Unbounded `p`-adic divisibility obstruction: no positive integer `D_unif > 0` is divisible by
the reduced denominators `(((p : ℚ) ^ r)⁻¹).den` for all `r : ℕ` (`2 ≤ p`). -/
theorem not_exists_den_dvd_pure_local {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ D_unif : ℕ, 0 < D_unif ∧ ∀ r : ℕ, ((((p : ℚ) ^ r))⁻¹).den ∣ D_unif := by
  rintro ⟨D_unif, hDpos, hDvd⟩
  exact not_exists_den_bound_pure_local hp ⟨D_unif, hDpos, fun r ↦ Nat.le_of_dvd hDpos (hDvd r)⟩

/-- Every diagonal entry of the Euclidean complex Hermitian Gram pullback
`hermitianPullback 1 X = Xᴴ * X` has nonnegative real part `0 ≤ ((Xᴴ * X) i i).re`. -/
lemma hermitianPullback_one_diag_re_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (i : Fin m) :
    0 ≤ (hermitianPullback (1 : Matrix (Fin n) (Fin n) ℂ) X i i).re := by
  rw [hermitianPullback_one_left, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ ↦ ?_)
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  nlinarith

/-- Non-positive-definite cone vanishing obstruction: if `T` has a diagonal entry `i : Fin m`
with `(T i i).re < 0`, the complex Hermitian representation locus `{X | hermitianPullback 1 X = T}`
is empty. -/
theorem complexRepSet_empty_of_neg_diag (n : ℕ) {m : ℕ} (i : Fin m)
    {T : Matrix (Fin m) (Fin m) ℂ} (hneg : (T i i).re < 0) :
    {X : Matrix (Fin n) (Fin m) ℂ |
      hermitianPullback (1 : Matrix (Fin n) (Fin n) ℂ) X = T} = ∅ := by
  ext X
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
  intro hEq
  have hnonneg := hermitianPullback_one_diag_re_nonneg X i
  rw [hEq] at hnonneg
  linarith

/-! ### 6. Cross-Module Braun–Siegel Rationality and Bounded-Denominator Synthesis -/

/-- Exact decomposition of `totalArchimedeanStiefelDensity` over any number field `F` in terms
of `archimedeanPiExp (cmFieldDegree F) n m` and `(hermitianStiefelGamma m n) ^ cmFieldDegree F`. -/
theorem totalArchimedeanStiefelDensity_pi_pow (F : Type*) [Field F] [NumberField F]
    (n m : ℕ) (normDetL normDetT : ℝ) :
    totalArchimedeanStiefelDensity F n m normDetL normDetT =
      ((2 : ℝ) ^ archimedeanPiExp (cmFieldDegree F) n m *
          Real.pi ^ archimedeanPiExp (cmFieldDegree F) n m /
          (hermitianStiefelGamma m n) ^ cmFieldDegree F) *
        normDetL ^ (-(m : ℝ)) * normDetT ^ ((n : ℝ) - (m : ℝ)) := by
  rw [totalArchimedeanStiefelDensity_def, archimedeanStiefelDensity_def, archimedeanPiExp]
  simp only [Real.one_rpow, mul_one, div_pow, mul_pow, ← pow_mul, Nat.mul_comm]

/-- Global Euler-product factorization with rational Hironaka–Nagaoka bad-place polynomials:
when `badFactor v = (hironakaLaurentPoly (qSeq v) (e v) (c v) : ℝ)` on `v ∈ S` and `1` outside `S`
(`m + 1 ≤ n`, injective `qSeq ≥ 2`), `braunSiegelEulerProduct` splits into the unramified global
density product times `(badPlaceEulerProduct S qSeq e c : ℝ)`. -/
theorem braunSiegelEulerProduct_factor_bad {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {n m : ℕ} (hmn : m + 1 ≤ n) (detL detT : ℝ)
    (sp : ι → PlaceSplitting) {qSeq : ι → ℕ} (hinj : Function.Injective qSeq)
    (hq : ∀ v : ι, 2 ≤ qSeq v) (e : ι → ℕ) (c : ι → ℕ → ℤ) :
    braunSiegelEulerProduct n m detL detT sp qSeq
        (fun v ↦ if v ∈ S then (hironakaLaurentPoly (qSeq v) (e v) (c v) : ℝ) else 1) =
      (archimedeanStiefelDensity n m detL detT *
          ∏' v : ι, localUnimodularFactor (sp v) (qSeq v) n m) *
        (badPlaceEulerProduct S qSeq e c : ℝ) := by
  have hUnram : ∀ v : ι, v ∉ S →
      (if v ∈ S then (hironakaLaurentPoly (qSeq v) (e v) (c v) : ℝ) else 1) = 1 :=
    fun v hv ↦ by simp [hv]
  have hprod_S :
      (∏ v ∈ S, (if v ∈ S then (hironakaLaurentPoly (qSeq v) (e v) (c v) : ℝ) else 1)) =
        (badPlaceEulerProduct S qSeq e c : ℝ) := by
    rw [badPlaceEulerProduct, Rat.cast_prod]
    exact Finset.prod_congr rfl (fun v hv ↦ by simp [hv])
  rw [braunSiegelEulerProduct_def,
    tprod_localModifiedDensity_factor_badPlaces S sp hinj hq hmn hUnram, hprod_S, mul_assoc]

/-- Non-circular rationality of the full global `braunSiegelEulerProduct` over `ℚ(i) / ℚ`:
for all `m + 1 ≤ n`, positive rationals `0 < detL`, `0 < detT`, finite bad-place prime set
`S : Finset Nat.Primes`, valuation bounds `e`, and integral Laurent coefficients `c`, the global
analytic `braunSiegelEulerProduct` equals the exact rational value
`gaussianUnramifiedRatioRat n m detL detT * badPlaceEulerProduct S Subtype.val e c`. -/
theorem braunSiegelEulerProduct_gaussian_eq_rat
    (S : Finset Nat.Primes) {n m : ℕ} (hmn : m + 1 ≤ n)
    {detL detT : ℚ} (hL : 0 < detL) (hT : 0 < detT)
    (e : Nat.Primes → ℕ) (c : Nat.Primes → ℕ → ℤ) :
    braunSiegelEulerProduct n m (detL : ℝ) (detT : ℝ) gaussianSplitting Subtype.val
        (fun p ↦ if p ∈ S then (hironakaLaurentPoly (p : ℕ) (e p) (c p) : ℝ) else 1) =
      ((gaussianUnramifiedRatioRat n m detL detT *
        badPlaceEulerProduct S (fun p ↦ (p : ℕ)) e c : ℚ) : ℝ) := by
  rw [braunSiegelEulerProduct_factor_bad S hmn (detL : ℝ) (detT : ℝ) gaussianSplitting
      Subtype.val_injective (fun p ↦ p.prop.two_le) e c,
    archimedeanStiefelDensity_mul_gaussianEuler_eq_rat hmn hL hT]
  push_cast; rfl

/-- Non-circular Braun–Siegel–Shimura–Nagaoka synthesis over `ℚ(i) / ℚ`: whenever the genus
representation average `(genusAvgRep G autCard repCount : ℝ)` equals the convergent Gaussian
`braunSiegelEulerProduct` (`m + 1 ≤ n`, `0 < detL`, `0 < detT`, positive Hironaka factors on a
finite set `S` of bad primes), `genusAvgRep` is strictly positive, at least one genus class
represents `T`, `genusAvgRep` equals the explicit rational core times `badPlaceEulerProduct`, its
reduced denominator divides `(gaussianUnramifiedRatioRat n m detL detT).den * ∏ p ∈ S, p^{e(p)}`,
and no prime outside `(gaussianUnramifiedRatioRat n m detL detT).den` and `{p | p ∈ S}` divides
its reduced denominator. -/
theorem braunSiegel_gaussian_genusAvgRep_integrality {ι : Type*}
    {G : Finset ι} {autCard repCount : ι → ℕ} (S : Finset Nat.Primes)
    {n m : ℕ} (hmn : m + 1 ≤ n) {detL detT : ℚ} (hL : 0 < detL) (hT : 0 < detT)
    (e : Nat.Primes → ℕ) (c : Nat.Primes → ℕ → ℤ)
    (hBadPos : ∀ p ∈ S, 0 < hironakaLaurentPoly (p : ℕ) (e p) (c p))
    (hEuler : (genusAvgRep G autCard repCount : ℝ) =
      braunSiegelEulerProduct n m (detL : ℝ) (detT : ℝ) gaussianSplitting Subtype.val
        (fun p ↦ if p ∈ S then (hironakaLaurentPoly (p : ℕ) (e p) (c p) : ℝ) else 1)) :
    0 < genusAvgRep G autCard repCount ∧
      (∃ i ∈ G, 0 < repCount i) ∧
      genusAvgRep G autCard repCount =
        gaussianUnramifiedRatioRat n m detL detT *
          badPlaceEulerProduct S (fun p ↦ (p : ℕ)) e c ∧
      (genusAvgRep G autCard repCount).den ∣
        (gaussianUnramifiedRatioRat n m detL detT).den * ∏ p ∈ S, (p : ℕ) ^ (e p) ∧
      ∀ ℓ : ℕ, Nat.Prime ℓ →
        ¬ ℓ ∣ (gaussianUnramifiedRatioRat n m detL detT).den →
        (∀ p ∈ S, ℓ ≠ (p : ℕ)) →
        ¬ ℓ ∣ (genusAvgRep G autCard repCount).den := by
  have hBadAllPos : ∀ p : Nat.Primes,
      0 < (if p ∈ S then (hironakaLaurentPoly (p : ℕ) (e p) (c p) : ℝ) else 1) := fun p ↦ by
    by_cases hp : p ∈ S
    · simp only [hp, ite_true]; exact Rat.cast_pos.mpr (hBadPos p hp)
    · simp [hp]
  have hUnram : ∀ p : Nat.Primes, p ∉ S →
      (if p ∈ S then (hironakaLaurentPoly (p : ℕ) (e p) (c p) : ℝ) else 1) = 1 :=
    fun p hp ↦ by simp [hp]
  rcases braunSiegel_exists_rep_of_product_eq S hmn (Rat.cast_pos.mpr hL) (Rat.cast_pos.mpr hT)
      gaussianSplitting Subtype.val_injective (fun p ↦ p.prop.two_le) hBadAllPos hUnram hEuler
    with ⟨hPos, hEx⟩
  have hRatEq : genusAvgRep G autCard repCount =
      gaussianUnramifiedRatioRat n m detL detT * badPlaceEulerProduct S (fun p ↦ (p : ℕ)) e c := by
    exact_mod_cast hEuler.trans (braunSiegelEulerProduct_gaussian_eq_rat S hmn hL hT e c)
  let rCore : ℚ := gaussianUnramifiedRatioRat n m detL detT
  have hP0 : (∏ p ∈ S, ((p : ℕ) : ℚ) ^ (e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))
  have hclear_bad := badPlace_product_clears_to_int S (fun p _ ↦ p.prop.ne_zero) e c
  have hEqDiv : genusAvgRep G autCard repCount =
      ((rCore.num * badPlaceClearedIntProd S (fun p ↦ (p : ℕ)) e c : ℤ) : ℚ) /
        ((rCore.den * ∏ p ∈ S, (p : ℕ) ^ (e p) : ℕ) : ℚ) := by
    have hbad : badPlaceEulerProduct S (fun p ↦ (p : ℕ)) e c =
        (badPlaceClearedIntProd S (fun p ↦ (p : ℕ)) e c : ℚ) /
          (∏ p ∈ S, ((p : ℕ) : ℚ) ^ (e p)) := (eq_div_iff hP0).mpr (by rw [mul_comm, hclear_bad])
    calc genusAvgRep G autCard repCount
        = rCore * badPlaceEulerProduct S (fun p ↦ (p : ℕ)) e c := hRatEq
      _ = ((rCore.num : ℚ) / (rCore.den : ℚ)) *
            ((badPlaceClearedIntProd S (fun p ↦ (p : ℕ)) e c : ℚ) /
              (∏ p ∈ S, ((p : ℕ) : ℚ) ^ (e p))) := by
          conv_lhs => rw [← Rat.num_div_den rCore, hbad]
      _ = ((rCore.num * badPlaceClearedIntProd S (fun p ↦ (p : ℕ)) e c : ℤ) : ℚ) /
            ((rCore.den * ∏ p ∈ S, (p : ℕ) ^ (e p) : ℕ) : ℚ) := by
          push_cast; field_simp [Nat.cast_ne_zero.mpr rCore.den_nz, hP0]
  have hdvd : (genusAvgRep G autCard repCount).den ∣ rCore.den * ∏ p ∈ S, (p : ℕ) ^ (e p) :=
    rat_den_dvd_of_eq_int_div_nat hEqDiv
  refine ⟨hPos, hEx, hRatEq, hdvd, fun ℓ hℓ hNotCore hNotS hdvd_ell ↦ ?_⟩
  rcases hℓ.dvd_mul.mp (dvd_trans hdvd_ell hdvd) with hC | hS
  · exact hNotCore hC
  · classical
    rcases Prime.exists_mem_finset_dvd hℓ.prime hS with ⟨p, hpS, hp_pow⟩
    exact hNotS p hpS ((p.prop.eq_one_or_self_of_dvd ℓ (hℓ.dvd_of_dvd_pow hp_pow)).resolve_left
      hℓ.ne_one)

example :
    gaussianUnramifiedRatioRat 3 1 1 1 = 128 ∧
      archimedeanStiefelDensity 3 1 1 1 *
        (∏' p : Nat.Primes, localUnimodularFactor (gaussianSplitting p) (p : ℕ) 3 1) = 128 := by
  have h1 : gaussianUnramifiedRatioRat 3 1 1 1 = 128 := by
    have hnot : ¬ Even 3 := by decide
    rw [gaussianUnramifiedRatioRat, unramifiedRationalCore]
    simp only [Finset.prod_range_one, Nat.sub_zero, stiefelPiExp_rank_one, gaussianRationalLCore,
      ite_eq_right hnot]
    rw [eulerNumber_two]
    norm_num
  refine ⟨h1, ?_⟩
  have h2 := archimedeanStiefelDensity_mul_gaussianEuler_eq_rat (n := 3) (m := 1)
    (by decide) zero_lt_one zero_lt_one
  simpa [h1] using h2

end PaperLib.NumberTheory.QuadraticForms.RationalFourierIntegrality
end
