/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.Approximation
public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.ContinuedFractions.GaussLevy
public import PaperLib.Algebra.ContinuedFractions.PurePeriodic
public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Algebra.ContinuedFractions.DiophantineOptimality
import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Dynamics.Circle.ConvergentError
import PaperLib.Dynamics.Circle.Ostrowski
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diophantine Convergents, Best Approximations, Legendre, Hurwitz, Lagrange, and Lévy

This module synthesizes the core theory of Diophantine approximation by regular continued-fraction
convergents under `PaperLib.NumberTheory.ContinuedFractionPell`: unimodular continuant
`GL (Fin 2) R` matrices and Cassini determinant identities, first- and second-kind best rational
approximations (Lagrange--Khinchin characterization), Legendre's `1 / (2 q ^ 2)` theorem with
Vahlen's two-consecutive bound and sharpness, Borel's three-convergent theorem, Hurwitz's
`1 / (√5 q ^ 2)` theorem with golden-ratio and golden-conjugate sharpness, Lagrange's eventual
periodicity and Galois's pure periodicity theorems for real quadratic irrationals, and the
Khinchin--Lévy almost-everywhere logarithmic and root growth laws for convergent denominators.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.ContinuedFractionPell.continuantGL`: unimodular `2 × 2` continuant
  matrices in `GL (Fin 2) R` associated to `[a₀; a]`.

## Main results

* `PaperLib.NumberTheory.ContinuedFractionPell.continuantGL_def`,
  `PaperLib.NumberTheory.ContinuedFractionPell.coe_continuantGL`,
  `PaperLib.NumberTheory.ContinuedFractionPell.det_continuantGL`,
  `PaperLib.NumberTheory.ContinuedFractionPell.continuantGL_nil`,
  `PaperLib.NumberTheory.ContinuedFractionPell.continuantGL_zero_one`,
  `PaperLib.NumberTheory.ContinuedFractionPell.continuantGL_one_one`,
  `PaperLib.NumberTheory.ContinuedFractionPell.continuantGL_append`: matrix and determinant API
  for `continuantGL`.
* `PaperLib.NumberTheory.ContinuedFractionPell.convergentContinuant_det`,
  `PaperLib.NumberTheory.ContinuedFractionPell.convergentContinuant_det_succ`,
  `PaperLib.NumberTheory.ContinuedFractionPell.convergent_isCoprime_num_den`,
  `PaperLib.NumberTheory.ContinuedFractionPell.convergent_num_mul_den_sub`: Cassini determinant
  and coprimality identities for regular continued fractions and real convergents.
* `PaperLib.NumberTheory.ContinuedFractionPell.bestApproxSecondKind_isConvergent`,
  `PaperLib.NumberTheory.ContinuedFractionPell.bestApproxSecondKind_real_convergent`,
  `PaperLib.NumberTheory.ContinuedFractionPell.convergent_isBestApproxSecondKind`,
  `PaperLib.NumberTheory.ContinuedFractionPell.bestApproxSecondKind_implies_firstKind`:
  Lagrange--Khinchin correspondence between second-kind best rational approximations and
  convergents.
* `PaperLib.NumberTheory.ContinuedFractionPell.legendre_coprime_nums_dens_eq`,
  `PaperLib.NumberTheory.ContinuedFractionPell.legendre_halfInvSq_isConvergent`,
  `PaperLib.NumberTheory.ContinuedFractionPell.legendre_real_convergent_eq`,
  `PaperLib.NumberTheory.ContinuedFractionPell.vahlen_twoConsecutive_halfInvSq`,
  `PaperLib.NumberTheory.ContinuedFractionPell.legendre_halfInvSq_sharpness`: Legendre's criterion,
  Vahlen's consecutive-convergent inequality, and sharpness of `1 / 2`.
* `PaperLib.NumberTheory.ContinuedFractionPell.borel_threeConsecutive_one_div_sqrt5`,
  `PaperLib.NumberTheory.ContinuedFractionPell.borel_threeConsecutive_genContFract`,
  `PaperLib.NumberTheory.ContinuedFractionPell.hurwitz_infinite_one_div_sqrt5`,
  `PaperLib.NumberTheory.ContinuedFractionPell.hurwitz_infinite_convergents_one_div_sqrt5`,
  `PaperLib.NumberTheory.ContinuedFractionPell.hurwitz_goldenRatio_sharpness`,
  `PaperLib.NumberTheory.ContinuedFractionPell.hurwitz_goldenConj_sharpness`: Borel's
  three-convergent theorem, Hurwitz's theorem, and sharpness of `1 / √5`.
* `PaperLib.NumberTheory.ContinuedFractionPell.lagrange_quadraticIrrational_eventuallyPeriodic`,
  `PaperLib.NumberTheory.ContinuedFractionPell.lagrange_purelyPeriodic_iff_reduced`: Lagrange's
  theorem on eventual periodicity of quadratic irrationals and Galois's characterization of purely
  periodic expansions.
* `PaperLib.NumberTheory.ContinuedFractionPell.levy_ae_tendsto_nthRoot_convergent_den`,
  `PaperLib.NumberTheory.ContinuedFractionPell.levy_ae_tendsto_log_convergent_den`: Khinchin--Lévy
  almost-everywhere denominator growth theorems.

## References

* A. Ya. Khinchin, *Continued Fractions*, Mathematical Association of America, 1963,
  ISBN 978-0-88385-926-1, doi:10.5948/upo9780883859261.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, Oxford University Press, 2008, ISBN 978-0-19-921986-5,
  doi:10.1093/oso/9780199219858.001.0001.
* M. Iosifescu and C. Kraaikamp, *Metrical Theory of Continued Fractions*, Kluwer Academic
  Publishers, 2002, doi:10.1007/978-94-015-9940-5.
* A. Hurwitz, *Ueber die angenäherte Darstellung der Irrationalzahlen durch rationale Brüche*,
  Mathematische Annalen 39 (1891), no. 2, 279–284, doi:10.1007/bf01206656.

## Tags

continued fractions, Diophantine approximation, best approximations, Legendre's theorem,
Hurwitz's theorem, Lagrange's theorem, Lévy's constant
-/

public section

open Filter GenContFract MeasureTheory
open scoped Topology

namespace PaperLib.NumberTheory.ContinuedFractionPell

/-! ### 1. Unimodular Continuant Matrices and Cassini Determinants -/

section ContinuantMatrices

/-- Unimodular `2 × 2` continuant matrix associated to `[a₀; a]` over a commutative ring `R`,
defined via `GenContFract.cfMatrixProdGL (a₀ :: a)`. -/
@[expose] def continuantGL {R : Type*} [CommRing R] (a₀ : R) (a : List R) : GL (Fin 2) R :=
  GenContFract.cfMatrixProdGL (a₀ :: a)

/-- Definitional equation for `continuantGL`. -/
theorem continuantGL_def {R : Type*} [CommRing R] (a₀ : R) (a : List R) :
    continuantGL a₀ a = GenContFract.cfMatrixProdGL (a₀ :: a) := rfl

/-- Underlying `Matrix (Fin 2) (Fin 2) R` of `continuantGL a₀ a`. -/
@[simp, grind =]
theorem coe_continuantGL {R : Type*} [CommRing R] (a₀ : R) (a : List R) :
    (continuantGL a₀ a : Matrix (Fin 2) (Fin 2) R) = GenContFract.cfMatrixProd (a₀ :: a) :=
  GenContFract.coe_cfMatrixProdGL (a₀ :: a)

/-- Determinant of `continuantGL a₀ a` as a unit `(-1) ^ (a.length + 1)`. -/
@[simp, grind =]
theorem det_continuantGL {R : Type*} [CommRing R] (a₀ : R) (a : List R) :
    (continuantGL a₀ a).det = (-1 : Rˣ) ^ (a.length + 1) := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_continuantGL, GenContFract.det_cfMatrixProd,
    List.length_cons, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- Base continuant matrix `continuantGL a₀ []` on an empty tail list. -/
@[simp, grind =]
theorem continuantGL_nil {R : Type*} [CommRing R] (a₀ : R) :
    continuantGL a₀ [] = GenContFract.cfStepMatrixGL a₀ := by
  simp [continuantGL]

/-- The `(0, 1)` entry of `continuantGL a₀ a` equals the Euler continuant `continuant a`. -/
@[simp]
theorem continuantGL_zero_one {R : Type*} [CommRing R] (a₀ : R) (a : List R) :
    (continuantGL a₀ a : Matrix (Fin 2) (Fin 2) R) 0 1 = GenContFract.continuant a := by
  rw [coe_continuantGL, GenContFract.cfMatrixProd_zero_one]

/-- The `(1, 1)` entry of `continuantGL a₀ a` equals `GenContFract.continuant (a₀ :: a)`. -/
@[simp]
theorem continuantGL_one_one {R : Type*} [CommRing R] (a₀ : R) (a : List R) :
    (continuantGL a₀ a : Matrix (Fin 2) (Fin 2) R) 1 1 =
      GenContFract.continuant (a₀ :: a) := by
  rw [coe_continuantGL, GenContFract.cfMatrixProd_one_one]

/-- Multiplicative splitting law for `continuantGL` under list concatenation. -/
theorem continuantGL_append {R : Type*} [CommRing R] (a₀ : R) (a b : List R) :
    continuantGL a₀ (a ++ b) = continuantGL a₀ a * GenContFract.cfMatrixProdGL b := by
  rw [continuantGL_def, continuantGL_def, ← GenContFract.cfMatrixProdGL_append]
  rfl

end ContinuantMatrices

section Determinants

/-- Cassini's determinant identity for a regular continued fraction `c : ContFract K` at any
index `n ≥ 1` where `c` has not terminated at `n - 1`. -/
theorem convergentContinuant_det {K : Type*} [Field K] [LT K] (c : ContFract K) {n : ℕ}
    (hn : 1 ≤ n) (hterm : ¬(c : GenContFract K).TerminatedAt (n - 1)) :
    (c : GenContFract K).nums n * (c : GenContFract K).dens (n - 1) -
      (c : GenContFract K).nums (n - 1) * (c : GenContFract K).dens n = (-1 : K) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hterm ⊢
  have hdet := (c : SimpContFract K).determinant hterm
  linear_combination -hdet

/-- Successor form of Cassini's determinant identity for `c : ContFract K`. -/
theorem convergentContinuant_det_succ {K : Type*} [Field K] [LT K] (c : ContFract K) (n : ℕ)
    (hterm : ¬(c : GenContFract K).TerminatedAt n) :
    (c : GenContFract K).nums (n + 1) * (c : GenContFract K).dens n -
      (c : GenContFract K).nums n * (c : GenContFract K).dens (n + 1) = (-1 : K) ^ n := by
  simpa using convergentContinuant_det c (Nat.succ_pos n) hterm

/-- Coprimality of the reduced integer numerator and denominator of `α.convergent n`. -/
theorem convergent_isCoprime_num_den (α : ℝ) (n : ℕ) :
    IsCoprime (α.convergent n).num ((α.convergent n).den : ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact (α.convergent n).reduced

/-- Integer unimodular determinant identity between consecutive convergents of `α : ℝ`. -/
theorem convergent_num_mul_den_sub {α : ℝ} {n : ℕ}
    (hterm : ¬(GenContFract.of α).TerminatedAt n) :
    (α.convergent (n + 1)).num * ((α.convergent n).den : ℤ) -
      (α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) = (-1 : ℤ) ^ n := by
  have hdet : (GenContFract.of α).nums (n + 1) * (GenContFract.of α).dens n -
      (GenContFract.of α).nums n * (GenContFract.of α).dens (n + 1) = (-1 : ℝ) ^ n :=
    convergentContinuant_det_succ (ContFract.of α) n hterm
  rw [← Real.num_convergent, ← Real.num_convergent,
    ← Real.den_convergent, ← Real.den_convergent] at hdet
  exact_mod_cast hdet

end Determinants

/-! ### 2. Best Rational Approximations of the First and Second Kinds -/

section BestApproximations

/-- Every best rational approximation of the second kind `(p, q)` to `α` arises as a continuant
pair `(Aₙ(α), Bₙ(α)) = (p, q)` and convergent `(GenContFract.of α).convs n = p / q`. -/
theorem bestApproxSecondKind_isConvergent {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {α : K} {p q : ℤ} (h : PaperLib.GenContFract.IsBestApproxSecondKind α p q) :
    ∃ n : ℕ, (GenContFract.of α).nums n = p ∧ (GenContFract.of α).dens n = q ∧
      (GenContFract.of α).convs n = (p : K) / q := by
  obtain ⟨n, hn, hd⟩ :=
    PaperLib.GenContFract.exists_nums_dens_eq_of_isBestApproxSecondKind h
  exact ⟨n, hn, hd, by rw [GenContFract.conv_eq_num_div_den, hn, hd]⟩

/-- For `α : ℝ`, every best rational approximation of the second kind `(p, q)` equals
`α.convergent n` in `ℚ` for some `n : ℕ`. -/
theorem bestApproxSecondKind_real_convergent {α : ℝ} {p q : ℤ}
    (h : PaperLib.GenContFract.IsBestApproxSecondKind α p q) :
    ∃ n : ℕ, α.convergent n = (p : ℚ) / q := by
  obtain ⟨n, _, _, hconv⟩ := bestApproxSecondKind_isConvergent h
  refine ⟨n, Rat.cast_injective (α := ℝ) ?_⟩
  rw [← Real.convs_eq_convergent, hconv]
  push_cast
  rfl

/-- Every active positive-index continuant pair `(Aₙ(α), Bₙ(α)) = (p, q)` is a best rational
approximation of the second kind to `α`. -/
theorem convergent_isBestApproxSecondKind {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {α : K} {n : ℕ} {p q : ℤ} (hn : 1 ≤ n)
    (hterm : ¬(GenContFract.of α).TerminatedAt (n - 1))
    (hp : (GenContFract.of α).nums n = p) (hq : (GenContFract.of α).dens n = q) :
    PaperLib.GenContFract.IsBestApproxSecondKind α p q :=
  PaperLib.GenContFract.isBestApproxSecondKind_of_nums_dens hn hterm hp hq

/-- Every best rational approximation of the second kind is also a best rational approximation of
the first kind. -/
theorem bestApproxSecondKind_implies_firstKind {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} {p q : ℤ} (h : PaperLib.GenContFract.IsBestApproxSecondKind α p q) :
    PaperLib.GenContFract.IsBestApproxFirstKind α p q :=
  h.isBestApproxFirstKind

end BestApproximations

/-! ### 3. Legendre's Theorem, Vahlen's Bound, and Sharpness of `1 / 2` -/

section Legendre

private lemma coprime_cross_ne {p q p' q' : ℤ}
    (hcop : IsCoprime p q) (hq' : 0 < q') (hq'_le : q' ≤ q) (hne : (p', q') ≠ (p, q)) :
    p' * q - p * q' ≠ 0 := by
  intro hsub
  have hmul : q * p' = p * q' := by linarith
  have hdvd : q ∣ q' := hcop.symm.dvd_of_dvd_mul_left ⟨p', hmul.symm⟩
  obtain rfl : q' = q := le_antisymm hq'_le (Int.le_of_dvd hq' hdvd)
  exact hne (Prod.ext (mul_left_cancel₀ hq'.ne' (by linarith)) rfl)

/-- **Legendre's theorem (coprime continuant form)**: over any strictly ordered floor field `K`,
if `IsCoprime p q`, `0 < q`, and `|α - p / q| < 1 / (2 * q ^ 2)`, then `(p, q)` equals the `n`-th
continuant pair `((GenContFract.of α).nums n, (GenContFract.of α).dens n)` for some `n : ℕ`. -/
theorem legendre_coprime_nums_dens_eq {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {α : K} {p q : ℤ} (hq : 0 < q) (hcop : IsCoprime p q)
    (happrox : |α - (p : K) / q| < 1 / (2 * (q : K) ^ 2)) :
    ∃ n : ℕ, (GenContFract.of α).nums n = p ∧ (GenContFract.of α).dens n = q := by
  refine PaperLib.GenContFract.exists_nums_dens_eq_of_isBestApproxSecondKind ⟨hq,
    fun p' q' hq' hq'_le hne ↦ ?_⟩
  by_contra hnot
  have hle : |(q' : K) * α - p'| ≤ |(q : K) * α - p| := not_lt.mp hnot
  have hqK : (0 : K) < q := Int.cast_pos.mpr hq
  have hq'K : (0 : K) < q' := Int.cast_pos.mpr hq'
  have hq'_leK : (q' : K) ≤ q := Int.cast_le.mpr hq'_le
  have hcross_pos : (1 : K) ≤ |((p' * q - p * q' : ℤ) : K)| :=
    mod_cast Int.one_le_abs (coprime_cross_ne hcop hq' hq'_le hne)
  have hdiff_ge : 1 / ((q : K) * q') ≤ |(p' : K) / q' - (p : K) / q| := by
    have hsub_eq : (p' : K) / q' - (p : K) / q =
        ((p' * q - p * q' : ℤ) : K) / ((q : K) * q') := by
      push_cast
      field_simp [hqK.ne', hq'K.ne']
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hqK hq'K)]
    exact div_le_div_of_nonneg_right hcross_pos (mul_pos hqK hq'K).le
  have htri : |(p' : K) / q' - (p : K) / q| ≤ |α - (p' : K) / q'| + |α - (p : K) / q| := by
    rw [show (p' : K) / q' - (p : K) / q = (α - (p : K) / q) - (α - (p' : K) / q') by ring]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  have herr1 : |α - (p : K) / q| = |(q : K) * α - p| / q := by
    rw [show α - (p : K) / q = ((q : K) * α - p) / q by
      rw [sub_div, mul_div_cancel_left₀ _ hqK.ne'], abs_div, abs_of_pos hqK]
  have herr2 : |α - (p' : K) / q'| = |(q' : K) * α - p'| / q' := by
    rw [show α - (p' : K) / q' = ((q' : K) * α - p') / q' by
      rw [sub_div, mul_div_cancel_left₀ _ hq'K.ne'], abs_div, abs_of_pos hq'K]
  have hlin_lt : |(q : K) * α - p| < 1 / (2 * (q : K)) := by
    rw [herr1, div_lt_iff₀ hqK] at happrox
    have hrhs : 1 / (2 * (q : K) ^ 2) * q = 1 / (2 * (q : K)) := by
      field_simp [hqK.ne']
    linarith
  have hsum_le : |α - (p' : K) / q'| + |α - (p : K) / q| ≤
      |(q : K) * α - p| * (1 / (q' : K) + 1 / (q : K)) := by
    rw [herr1, herr2]
    have hdiv_le : |(q' : K) * α - p'| / q' ≤ |(q : K) * α - p| / q' :=
      div_le_div_of_nonneg_right hle hq'K.le
    linarith [show |(q : K) * α - p| / q' + |(q : K) * α - p| / q =
      |(q : K) * α - p| * (1 / (q' : K) + 1 / (q : K)) by ring]
  have hinv_le : (1 : K) / q' + 1 / q ≤ 2 / q' := by
    have h1 : (1 : K) / q ≤ 1 / q' := one_div_le_one_div_of_le hq'K hq'_leK
    linarith [show (2 : K) / q' = 1 / q' + 1 / q' by ring]
  have hinv_pos : (0 : K) < 1 / q' + 1 / q := add_pos (one_div_pos.mpr hq'K) (one_div_pos.mpr hqK)
  have hprod_lt : |(q : K) * α - p| * (1 / (q' : K) + 1 / (q : K)) < 1 / ((q : K) * q') := by
    calc |(q : K) * α - p| * (1 / (q' : K) + 1 / (q : K))
        < (1 / (2 * (q : K))) * (1 / (q' : K) + 1 / (q : K)) :=
          mul_lt_mul_of_pos_right hlin_lt hinv_pos
      _ ≤ (1 / (2 * (q : K))) * (2 / (q' : K)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 1 / ((q : K) * q') := by field_simp [hqK.ne', hq'K.ne']
  linarith

/-- **Legendre's theorem (general fraction form)**: over any strictly ordered floor field `K`,
if `0 < q` and `|α - p / q| < 1 / (2 * q ^ 2)`, then `(GenContFract.of α).convs n = p / q`
for some `n : ℕ`. -/
theorem legendre_halfInvSq_isConvergent {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {α : K} {p q : ℤ} (hq : 0 < q)
    (happrox : |α - (p : K) / q| < 1 / (2 * (q : K) ^ 2)) :
    ∃ n : ℕ, (GenContFract.of α).convs n = (p : K) / q := by
  set g : ℤ := ↑(Int.gcd p q)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right p hq.ne')
  have hg_ge : (1 : ℤ) ≤ g := hg_pos
  set p₁ : ℤ := p / g
  set q₁ : ℤ := q / g
  have hp_eq : p = g * p₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq_eq : q = g * q₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  have hq₁_pos : 0 < q₁ := by nlinarith
  have hcop₁ : IsCoprime p₁ q₁ := by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    have hgcd_mul : (g * p₁).gcd (g * q₁) = g.natAbs * p₁.gcd q₁ := Int.gcd_mul_left g p₁ q₁
    rw [← hp_eq, ← hq_eq] at hgcd_mul
    have hg_nat_pos : 0 < g.natAbs := Int.gcd_pos_of_ne_zero_right p hq.ne'
    have hleft : p.gcd q = g.natAbs * 1 := by simp [g]
    exact Nat.eq_of_mul_eq_mul_left hg_nat_pos (hgcd_mul.symm.trans hleft)
  have hdiv_eq : (p₁ : K) / q₁ = (p : K) / q := by
    rw [hp_eq, hq_eq]
    push_cast
    have hgK : (g : K) ≠ 0 := Int.cast_ne_zero.mpr hg_pos.ne'
    have hq₁K : (q₁ : K) ≠ 0 := Int.cast_ne_zero.mpr hq₁_pos.ne'
    field_simp [hgK, hq₁K]
  have hq₁_le : (q₁ : K) ≤ q := by
    have : q₁ ≤ q := by nlinarith
    exact Int.cast_le.mpr this
  have happrox₁ : |α - (p₁ : K) / q₁| < 1 / (2 * (q₁ : K) ^ 2) := by
    rw [hdiv_eq]
    have hq₁K_pos : (0 : K) < q₁ := Int.cast_pos.mpr hq₁_pos
    have hsq_le : 2 * (q₁ : K) ^ 2 ≤ 2 * (q : K) ^ 2 := by
      have : (q₁ : K) ^ 2 ≤ (q : K) ^ 2 := sq_le_sq' (by linarith) hq₁_le
      linarith
    exact happrox.trans_le (one_div_le_one_div_of_le (by positivity) hsq_le)
  obtain ⟨n, hn, hd⟩ := legendre_coprime_nums_dens_eq hq₁_pos hcop₁ happrox₁
  exact ⟨n, by rw [GenContFract.conv_eq_num_div_den, hn, hd, hdiv_eq]⟩

/-- **Legendre's theorem on `ℝ`**: if `|α - r| < 1 / (2 * (r.den : ℝ) ^ 2)`, then `r` is a
convergent `α.convergent n` for some `n : ℕ`. -/
theorem legendre_real_convergent_eq (α : ℝ) {r : ℚ}
    (happrox : |α - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2)) :
    ∃ n : ℕ, α.convergent n = r := by
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent happrox
  exact ⟨n, hn.symm⟩

/-- **Vahlen's theorem**: among any two consecutive convergents `n` and `n + 1` of
`GenContFract.of α`, at least one satisfies `|α - Cₖ| < 1 / (2 * Bₖ ^ 2)`. -/
theorem vahlen_twoConsecutive_halfInvSq {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] (α : K) (n : ℕ) :
    |α - (GenContFract.of α).convs n| < 1 / (2 * (GenContFract.of α).dens n ^ 2) ∨
      |α - (GenContFract.of α).convs (n + 1)| <
        1 / (2 * (GenContFract.of α).dens (n + 1) ^ 2) :=
  PaperLib.GenContFract.vahlen_of_convs α n

/-- **Sharpness of Legendre's constant `1 / 2`**: for every `ε > 1 / 2`, there exist an
irrational real number `α` and a rational `r : ℚ` such that `|α - r| < ε / r.den ^ 2` and `r`
is not a convergent of `α`. -/
theorem legendre_halfInvSq_sharpness {ε : ℝ} (hε : 1 / 2 < ε) :
    ∃ α : ℝ, Irrational α ∧ ∃ r : ℚ,
      |α - (r : ℝ)| < ε / (r.den : ℝ) ^ 2 ∧ ∀ n : ℕ, α.convergent n ≠ r := by
  obtain ⟨α, hα, r, hr, hne⟩ := Real.exists_irrational_rat_approxCoeff_lt_and_forall_convs_ne hε
  refine ⟨α, hα, r, Real.approxCoeff_lt_iff.mp hr, fun n hconv ↦ ?_⟩
  apply hne n
  rw [Real.convs_eq_convergent, hconv]

end Legendre

/-! ### 4. Borel's Three-Convergent Theorem, Hurwitz's Theorem, and Sharpness of `1 / √5` -/

section BorelHurwitz

/-- **Borel's three-convergent theorem** in `Real.convergent` form. -/
theorem borel_threeConsecutive_one_div_sqrt5 (α : ℝ) (n : ℕ) :
    |α - (α.convergent n : ℝ)| < 1 / (Real.sqrt 5 * ((α.convergent n).den : ℝ) ^ 2) ∨
      |α - (α.convergent (n + 1) : ℝ)| <
        1 / (Real.sqrt 5 * ((α.convergent (n + 1)).den : ℝ) ^ 2) ∨
      |α - (α.convergent (n + 2) : ℝ)| <
        1 / (Real.sqrt 5 * ((α.convergent (n + 2)).den : ℝ) ^ 2) := by
  simpa only [Real.convs_eq_convergent, Real.den_convergent] using
    PaperLib.GenContFract.borel_of_convs α n

/-- **Borel's three-convergent theorem** in `GenContFract.of` form. -/
theorem borel_threeConsecutive_genContFract (α : ℝ) (n : ℕ) :
    |α - (GenContFract.of α).convs n| < 1 / (Real.sqrt 5 * (GenContFract.of α).dens n ^ 2) ∨
      |α - (GenContFract.of α).convs (n + 1)| <
        1 / (Real.sqrt 5 * (GenContFract.of α).dens (n + 1) ^ 2) ∨
      |α - (GenContFract.of α).convs (n + 2)| <
        1 / (Real.sqrt 5 * (GenContFract.of α).dens (n + 2) ^ 2) :=
  PaperLib.GenContFract.borel_of_convs α n

/-- **Hurwitz's theorem**: for every irrational real number `α`, infinitely many rationals `r : ℚ`
satisfy `|α - r| < 1 / (√5 * (r.den : ℝ) ^ 2)`. -/
theorem hurwitz_infinite_one_div_sqrt5 {α : ℝ} (hα : Irrational α) :
    {r : ℚ | |α - (r : ℝ)| < 1 / (Real.sqrt 5 * (r.den : ℝ) ^ 2)}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hα

/-- **Hurwitz's convergent theorem**: for every irrational real number `α`, infinitely many
convergent indices `k : ℕ` satisfy `|α - α.convergent k| < 1 / (√5 * (α.convergent k).den ^ 2)`.
-/
theorem hurwitz_infinite_convergents_one_div_sqrt5 {α : ℝ} (hα : Irrational α) :
    {k : ℕ | |α - (α.convergent k : ℝ)| <
      1 / (Real.sqrt 5 * ((α.convergent k).den : ℝ) ^ 2)}.Infinite :=
  PaperLib.Real.infinite_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq hα

/-- **Sharpness of Hurwitz's constant `1 / √5` at the golden conjugate `(√5 - 1) / 2`**: for
every `c < 1 / √5`, only finitely many rationals `r : ℚ` satisfy
`|(√5 - 1) / 2 - r| < c / (r.den : ℝ) ^ 2`. -/
theorem hurwitz_goldenConj_sharpness {c : ℝ} (hc : c < 1 / Real.sqrt 5) :
    {r : ℚ | |((Real.sqrt 5 - 1) / 2 : ℝ) - (r : ℝ)| < c / (r.den : ℝ) ^ 2}.Finite := by
  have hfin := Real.finite_rat_approxCoeff_golden_sub_one_lt hc
  have hset : {r : ℚ | |((Real.sqrt 5 - 1) / 2 : ℝ) - (r : ℝ)| < c / (r.den : ℝ) ^ 2} =
      {r : ℚ | Real.approxCoeff ((Real.sqrt 5 - 1) / 2) r < c} := by
    ext r
    simp only [Set.mem_ofPred_eq, Real.approxCoeff_lt_iff]
  rwa [hset]

/-- **Sharpness of Hurwitz's constant `1 / √5` at the golden ratio `φ = (1 + √5) / 2`**: for
every `c < 1 / √5`, only finitely many rationals `r : ℚ` satisfy
`|Real.goldenRatio - r| < c / (r.den : ℝ) ^ 2`. -/
theorem hurwitz_goldenRatio_sharpness {c : ℝ} (hc : c < 1 / Real.sqrt 5) :
    {r : ℚ | |Real.goldenRatio - (r : ℝ)| < c / (r.den : ℝ) ^ 2}.Finite := by
  have hfin := hurwitz_goldenConj_sharpness hc
  have hmap : {r : ℚ | |Real.goldenRatio - (r : ℝ)| < c / (r.den : ℝ) ^ 2} ⊆
      (fun r : ℚ ↦ r - 1) ⁻¹'
        {r : ℚ | |((Real.sqrt 5 - 1) / 2 : ℝ) - (r : ℝ)| < c / (r.den : ℝ) ^ 2} := by
    intro r hr
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
    have hden_eq : (r - 1).den = r.den := by
      have hsub : r - 1 = (((r.num - (r.den : ℤ)) : ℤ) : ℚ) / (r.den : ℤ) := by
        have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        conv_lhs => rw [← Rat.num_div_den r]
        push_cast
        rw [div_sub_one hd]
      rw [hsub]
      have hcop : (r.num - (r.den : ℤ)).natAbs.Coprime r.den := by
        rw [← Int.natAbs_natCast r.den, ← Int.isCoprime_iff_nat_coprime]
        have hcop0 : IsCoprime r.num (r.den : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
          exact r.reduced
        simpa using
          (IsCoprime.sub_mul_right_left_iff (x := r.num) (y := (r.den : ℤ)) (z := 1)).mpr hcop0
      simpa using Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr r.pos) hcop
    have hdiff : ((Real.sqrt 5 - 1) / 2 : ℝ) - ((r - 1 : ℚ) : ℝ) =
        Real.goldenRatio - (r : ℝ) := by
      rw [Real.goldenRatio]
      push_cast
      ring
    rwa [hden_eq, hdiff]
  exact (hfin.preimage (fun a _ b _ hab ↦ sub_left_inj.mp hab)).subset hmap

end BorelHurwitz

/-! ### 5. Lagrange's Theorem and Galois's Pure Periodicity Theorem -/

section LagrangeGalois

/-- **Lagrange's theorem**: every real quadratic irrational `α` has an eventually periodic
regular continued-fraction digit sequence `cfDigit (Int.fract α)` with a positive even period
`m > 0`. -/
theorem lagrange_quadraticIrrational_eventuallyPeriodic {α : ℝ}
    (hα : Real.IsQuadraticIrrational α) :
    ∃ s m : ℕ, 0 < m ∧ Even m ∧
      GenContFract.IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract α)) s m :=
  hα.exists_isEventuallyPeriodicFrom_cfDigit

/-- **Galois's theorem (1828)**: a real quadratic irrational `α` has a purely periodic regular
continued fraction if and only if `1 < α` and `-1 < ᾱ < 0`, where `ᾱ = hα.conj` is its
algebraic conjugate. -/
theorem lagrange_purelyPeriodic_iff_reduced {α : ℝ} (hα : Real.IsQuadraticIrrational α) :
    Real.IsPurelyPeriodic α ↔ 1 < α ∧ -1 < hα.conj ∧ hα.conj < 0 :=
  Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo hα

end LagrangeGalois

/-! ### 6. Khinchin--Lévy Denominator Growth Laws -/

section KhinchinLevy

/-- **Khinchin--Lévy theorem (exponential root form)**: for Lebesgue-almost every `α ∈ [0, 1)`,
`((α.convergent n).den : ℝ) ^ ((n : ℝ)⁻¹)` converges to `Real.exp GenContFract.levyConstant`. -/
theorem levy_ae_tendsto_nthRoot_convergent_den :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)),
      Filter.Tendsto (fun n : ℕ ↦ ((α.convergent n).den : ℝ) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds (Real.exp GenContFract.levyConstant)) :=
  GenContFract.ae_tendsto_rpow_inv_den_convergent

/-- **Khinchin--Lévy theorem (logarithmic form)**: for Lebesgue-almost every `α ∈ [0, 1)`,
`Real.log ((α.convergent n).den : ℝ) / n` converges to `GenContFract.levyConstant`. -/
theorem levy_ae_tendsto_log_convergent_den :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)),
      Filter.Tendsto (fun n : ℕ ↦ Real.log ((α.convergent n).den : ℝ) / (n : ℝ))
        Filter.atTop (nhds GenContFract.levyConstant) := by
  have hirr : ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun α hα ↦ ?_)
      ((Set.countable_range (Rat.cast : ℚ → ℝ)).measure_zero
        (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)))
    simpa [Irrational] using hα
  filter_upwards [GenContFract.ae_tendsto_div_log_convDen, hirr] with α hlim hα
  refine hlim.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Dynamics.den_convergent_eq_convDen hα n]

end KhinchinLevy

/-! ### 7. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete unimodular continuant matrix witness for `[1; 2, 3] = 10 / 7`:
`continuantGL (1 : ℤ) [2, 3]` has entries `[[2, 3], [7, 10]]` and determinant `(-1) ^ 3 = -1`. -/
private theorem convergentContinuant_det_witness :
    (continuantGL (1 : ℤ) [2, 3] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 7 ∧
      (continuantGL (1 : ℤ) [2, 3] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 10 ∧
      (continuantGL (1 : ℤ) [2, 3]).det = (-1 : ℤˣ) ^ 3 ∧
      IsCoprime (10 : ℤ) 7 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [continuantGL_zero_one, GenContFract.continuant_pair]
    norm_num
  · rw [continuantGL_one_one, GenContFract.continuant_cons_cons, GenContFract.continuant_pair]
    norm_num
  · simp

/-- Concrete second-kind best rational approximation witness on `ℚ`: `(2, 3)` is a best
approximation of the second kind to `7 / 10`, hence also of the first kind and coprime, whereas
`(1, 2)` is first-kind best without being second-kind best. -/
private theorem bestApproxSecondKind_witness :
    PaperLib.GenContFract.IsBestApproxSecondKind (7 / 10 : ℚ) 2 3 ∧
      PaperLib.GenContFract.IsBestApproxFirstKind (7 / 10 : ℚ) 2 3 ∧
      IsCoprime (2 : ℤ) 3 ∧
      (∃ n : ℕ, (GenContFract.of (7 / 10 : ℚ)).convs n = 2 / 3) ∧
      ¬PaperLib.GenContFract.IsBestApproxSecondKind (7 / 10 : ℚ) 1 2 := by
  have h23 := PaperLib.GenContFract.isBestApproxSecondKind_seven_tenths_two_three
  have h12 := PaperLib.GenContFract.isBestApproxFirstKind_seven_tenths_one_two
  obtain ⟨n, _, _, hconv⟩ := bestApproxSecondKind_isConvergent h23
  exact ⟨h23, bestApproxSecondKind_implies_firstKind h23, h23.isCoprime,
    ⟨n, by simpa using hconv⟩, h12.2⟩

/-- Concrete Legendre `1 / 2` witness and sharpness witness: `(3 / 2 : ℚ)` satisfies Legendre's
bound for `√2` (`|√2 - 3 / 2| < 1 / (2 * 2 ^ 2)`), while `(1 / 2 - √2 / 10 : ℝ)` is irrational and
satisfies `|(1 / 2 - √2 / 10 : ℝ) - 1| < 7 / 10` without `1` ever being a convergent. -/
private theorem legendre_halfInvSq_witness :
    |(Real.sqrt 2) - ((3 / 2 : ℚ) : ℝ)| < 1 / (2 * ((3 / 2 : ℚ).den : ℝ) ^ 2) ∧
      (∃ n : ℕ, (Real.sqrt 2).convergent n = 3 / 2) ∧
      Irrational (1 / 2 - Real.sqrt 2 / 10) ∧
      |(1 / 2 - Real.sqrt 2 / 10 : ℝ) - ((1 : ℚ) : ℝ)| < (7 / 10 : ℝ) / ((1 : ℚ).den : ℝ) ^ 2 ∧
      ∀ n : ℕ, (1 / 2 - Real.sqrt 2 / 10 : ℝ).convergent n ≠ 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt : (11 : ℝ) / 8 < Real.sqrt 2 := by nlinarith
  have hs2_lt : Real.sqrt 2 < 12 / 8 := by nlinarith
  have hden32 : (3 / 2 : ℚ).den = 2 := by norm_num
  have hleg : |(Real.sqrt 2) - ((3 / 2 : ℚ) : ℝ)| < 1 / (2 * ((3 / 2 : ℚ).den : ℝ) ^ 2) := by
    rw [hden32]
    push_cast
    have habs : |Real.sqrt 2 - (3 : ℝ) / 2| = (3 : ℝ) / 2 - Real.sqrt 2 := by
      rw [abs_sub_comm]
      exact abs_of_pos (by linarith)
    rw [habs]
    linarith
  obtain ⟨n, hn⟩ := legendre_real_convergent_eq (Real.sqrt 2) hleg
  have hsharp := Real.legendre_half_sharpness_witness
  refine ⟨hleg, ⟨n, hn⟩, hsharp.1, ?_, fun k hconv ↦ hsharp.2.2.2 k ?_⟩
  · have hlt := Real.approxCoeff_lt_iff.mp hsharp.2.2.1
    simpa using hlt
  · rw [Real.convs_eq_convergent, hconv]
    simp

/-- Concrete Hurwitz golden-ratio witness: `Real.goldenRatio` is purely periodic and
satisfies `|Real.goldenRatio - (5 / 3 : ℚ)| < 1 / (√5 * ((5 / 3 : ℚ).den : ℝ) ^ 2)`, while
`1 / √5 < ((3 / 2 : ℚ).den : ℝ) ^ 2 * |Real.goldenRatio - (3 / 2 : ℚ)| < 1 / 2`. -/
private theorem hurwitz_goldenRatio_witness :
    Real.IsPurelyPeriodic Real.goldenRatio ∧
      |Real.goldenRatio - ((5 / 3 : ℚ) : ℝ)| <
        1 / (Real.sqrt 5 * ((5 / 3 : ℚ).den : ℝ) ^ 2) ∧
      1 / Real.sqrt 5 <
        ((3 / 2 : ℚ).den : ℝ) ^ 2 * |Real.goldenRatio - ((3 / 2 : ℚ) : ℝ)| ∧
      ((3 / 2 : ℚ).den : ℝ) ^ 2 * |Real.goldenRatio - ((3 / 2 : ℚ) : ℝ)| < 1 / 2 := by
  have hper : Real.IsPurelyPeriodic Real.goldenRatio := by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := by
      simp only [Real.goldenRatio]
    exact ⟨1, hgr ▸ Real.goldenRatio_isPurelyPeriodicWith_one.1⟩
  have hw := Real.goldenRatio_approxCoeff_witness
  have h53 : |Real.goldenRatio - ((5 / 3 : ℚ) : ℝ)| <
      1 / (Real.sqrt 5 * ((5 / 3 : ℚ).den : ℝ) ^ 2) := by
    have hlt := Real.approxCoeff_lt_iff.mp hw.2.2.2.2.2.2
    simpa [div_eq_mul_inv, mul_comm] using hlt
  have h32_lo : 1 / Real.sqrt 5 <
      ((3 / 2 : ℚ).den : ℝ) ^ 2 * |Real.goldenRatio - ((3 / 2 : ℚ) : ℝ)| := by
    simpa [Real.approxCoeff_def] using hw.2.2.1
  have h32_hi :
      ((3 / 2 : ℚ).den : ℝ) ^ 2 * |Real.goldenRatio - ((3 / 2 : ℚ) : ℝ)| < 1 / 2 := by
    simpa [Real.approxCoeff_def] using hw.2.2.2.1
  exact ⟨hper, h53, h32_lo, h32_hi⟩

end Witnesses

end PaperLib.NumberTheory.ContinuedFractionPell
