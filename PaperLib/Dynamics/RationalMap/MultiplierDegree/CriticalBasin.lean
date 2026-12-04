/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.RationalMap.MultiplierDegree.PeriodicMultiplier

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Fixed Points, Critical Points, Riemann–Hurwitz, and Local Attracting Basins

This module develops projective fixed-point and critical-point multiplicity theory and quantitative
local attracting basins for non-constant rational self-maps on $\mathbb{P}^1(K)$, proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.RationalSelfMap.fixPoly`, `PaperLib.Dynamics.RationalSelfMap.fixPolyAtInfty`,
  `PaperLib.Dynamics.RationalSelfMap.fixMultiplicityAtInfty`: finite and inversion-chart
  fixed-point polynomials and projective fixed-point multiplicity at `∞`.
* `PaperLib.Dynamics.RationalSelfMap.critPolyAtInfty`,
  `PaperLib.Dynamics.RationalSelfMap.critMultiplicityAtInfty`,
  `PaperLib.Dynamics.RationalSelfMap.critMultiplicity`: inversion-chart critical polynomial and
  projective critical-point multiplicity on `OnePoint K`.
* `PaperLib.Dynamics.inversionGL`: the coordinate-inversion matrix in `GL (Fin 2) K`.
* `PaperLib.Dynamics.squaringRatMap`, `PaperLib.Dynamics.joukowskyRatMap`: the degree-$2$ squaring
  and Joukowsky rational self-maps.

## Main results

* `PaperLib.Dynamics.RationalSelfMap.card_fixedPoints_with_multiplicity`,
  `PaperLib.Dynamics.RationalSelfMap.sum_fixedPoints_rootMultiplicity`: Beardon's exact
  `φ.deg + 1` fixed-point count with multiplicity over algebraically closed fields.
* `PaperLib.Dynamics.RationalSelfMap.critMultiplicity_conjugateGL_inversionGL`,
  `PaperLib.Dynamics.RationalSelfMap.wronskianPoly_ne_zero`,
  `PaperLib.Dynamics.RationalSelfMap.riemannHurwitz_criticalPointCount`,
  `PaperLib.Dynamics.RationalSelfMap.sum_criticalPoints_rootMultiplicity`: inversion-chart
  invariance, Wronskian nonvanishing, and the Riemann–Hurwitz `2 * φ.deg - 2` critical-point count
  in characteristic zero.
* `PaperLib.Dynamics.RationalSelfMap.hasDerivAt_evalFinite`,
  `PaperLib.Dynamics.RationalSelfMap.isAttractingFixedPt_evalFinite`,
  `PaperLib.Dynamics.RationalSelfMap.isSuperattractingFixedPt_evalFinite`,
  `PaperLib.Dynamics.RationalSelfMap.exists_linearAttractingBasin`,
  `PaperLib.Dynamics.RationalSelfMap.exists_quadraticSuperattractingBasin`,
  `PaperLib.Dynamics.RationalSelfMap.exists_periodicAttractingBasin`: complex differentiability and
  quantitative local linear, quadratic superattracting, and periodic attracting basins over `ℂ`.

## References

* A. F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*,
  Graduate Texts in Mathematics 132, Springer-Verlag, New York, 1991,
  `doi:10.1007/978-1-4612-4422-6`, ISBN 978-0-387-97589-4.
* J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, ISBN 978-0-691-12488-9.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Springer, New York, 2007,
  `doi:10.1007/978-0-387-69904-2`.
* L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer-Verlag, New York,
  1993, `doi:10.1007/978-1-4612-4364-9`, ISBN 978-0-387-97942-7.
* P. Fatou, *Sur les équations fonctionnelles*, Bull. Soc. Math. France **47** (1919), 161–271,
  `doi:10.24033/bsmf.998`.
-/

public section

open Dynamics Polynomial Finset OnePoint
open scoped MatrixGroups

noncomputable section

namespace PaperLib.Dynamics

/-! ### Section 1: Fixed-Point Multiplicity and Riemann–Hurwitz Critical-Point Count -/

section FixedAndCriticalPoints

variable {K : Type*} [Field K]

/-- Finite fixed-point polynomial `X * φ.den - φ.num` of `φ : RationalSelfMap K`. -/
def RationalSelfMap.fixPoly (φ : RationalSelfMap K) : K[X] :=
  X * φ.den - φ.num

/-- Definitional formula for `RationalSelfMap.fixPoly`. -/
theorem RationalSelfMap.fixPoly_def (φ : RationalSelfMap K) :
    RationalSelfMap.fixPoly φ = X * φ.den - φ.num := by
  unfold RationalSelfMap.fixPoly; rfl

/-- Degree bound `(RationalSelfMap.fixPoly φ).natDegree ≤ φ.deg + 1`. -/
theorem RationalSelfMap.fixPoly_natDegree_le (φ : RationalSelfMap K) :
    (RationalSelfMap.fixPoly φ).natDegree ≤ φ.deg + 1 := by
  rw [RationalSelfMap.fixPoly_def]
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ (le_trans φ.num_natDegree_le (Nat.le_succ _)))
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_X, add_comm]
  exact Nat.add_le_add_right φ.den_natDegree_le 1

/-- Inversion-chart fixed-point polynomial `φ.den.reflect φ.deg - X * φ.num.reflect φ.deg` at
`∞`. -/
def RationalSelfMap.fixPolyAtInfty (φ : RationalSelfMap K) : K[X] :=
  φ.den.reflect φ.deg - X * φ.num.reflect φ.deg

/-- Definitional formula for `RationalSelfMap.fixPolyAtInfty`. -/
theorem RationalSelfMap.fixPolyAtInfty_def (φ : RationalSelfMap K) :
    RationalSelfMap.fixPolyAtInfty φ = φ.den.reflect φ.deg - X * φ.num.reflect φ.deg := by
  unfold RationalSelfMap.fixPolyAtInfty; rfl

private theorem reflect_sub_eq {R : Type*} [Ring R] (N : ℕ) (a b : Polynomial R) :
    (a - b).reflect N = a.reflect N - b.reflect N := by
  ext k; simp

private theorem fixPolyAtInfty_eq_reflect (φ : RationalSelfMap K) :
    RationalSelfMap.fixPolyAtInfty φ = (RationalSelfMap.fixPoly φ).reflect (φ.deg + 1) := by
  rw [RationalSelfMap.fixPolyAtInfty_def, RationalSelfMap.fixPoly_def, reflect_sub_eq,
    add_comm φ.deg 1]
  conv_rhs =>
    rw [show φ.num = 1 * φ.num by rw [one_mul],
      Polynomial.reflect_mul X φ.den natDegree_X.le φ.den_natDegree_le,
      Polynomial.reflect_mul 1 φ.num (by simp) φ.num_natDegree_le]
  simp

/-- Projective fixed-point multiplicity of `φ : RationalSelfMap K` at `∞`, defined as the root
multiplicity of `RationalSelfMap.fixPolyAtInfty φ` at `0`. -/
def RationalSelfMap.fixMultiplicityAtInfty (φ : RationalSelfMap K) : ℕ :=
  (RationalSelfMap.fixPolyAtInfty φ).rootMultiplicity 0

/-- Definitional formula for `RationalSelfMap.fixMultiplicityAtInfty`. -/
theorem RationalSelfMap.fixMultiplicityAtInfty_def (φ : RationalSelfMap K) :
    RationalSelfMap.fixMultiplicityAtInfty φ =
      (RationalSelfMap.fixPolyAtInfty φ).rootMultiplicity 0 := by
  unfold RationalSelfMap.fixMultiplicityAtInfty; rfl

/-- Degree-defect formula `φ.deg + 1 - (RationalSelfMap.fixPoly φ).natDegree` for
`fixMultiplicityAtInfty` when `RationalSelfMap.fixPoly φ ≠ 0`. -/
theorem RationalSelfMap.fixMultiplicityAtInfty_eq (φ : RationalSelfMap K)
    (hfix : RationalSelfMap.fixPoly φ ≠ 0) :
    RationalSelfMap.fixMultiplicityAtInfty φ = φ.deg + 1 - (RationalSelfMap.fixPoly φ).natDegree :=
  by
  rw [RationalSelfMap.fixMultiplicityAtInfty_def, fixPolyAtInfty_eq_reflect]
  exact Polynomial.rootMultiplicity_reflect_zero _ hfix (RationalSelfMap.fixPoly_natDegree_le φ)

/-- Characterization of finite fixed points `(x : OnePoint K)` via roots of
`RationalSelfMap.fixPoly φ`. -/
theorem RationalSelfMap.evalOnePoint_coe_eq_self_iff (φ : RationalSelfMap K) (x : K) :
    φ.evalOnePoint (x : OnePoint K) = (x : OnePoint K) ↔ (RationalSelfMap.fixPoly φ).IsRoot x := by
  rw [RationalSelfMap.fixPoly_def, Polynomial.IsRoot, eval_sub, eval_mul, eval_X]
  by_cases hden : φ.den.eval x = 0
  · rw [φ.evalOnePoint_coe_of_eq hden]
    constructor
    · intro h; exact absurd h.symm (OnePoint.coe_ne_infty x)
    · intro h
      have hnum : φ.num.eval x = 0 := by
        rw [hden, mul_zero, zero_sub, neg_eq_zero] at h; exact h
      exact absurd ⟨hnum, hden⟩ (φ.not_eval_eq_zero x)
  · rw [φ.evalOnePoint_coe_of_ne hden, OnePoint.coe_eq_coe, div_eq_iff hden, eq_comm, sub_eq_zero]

/-- When `RationalSelfMap.fixPoly φ ≠ 0`, `∞` has positive fixed-point multiplicity iff
`φ.evalOnePoint ∞ = ∞`. -/
theorem RationalSelfMap.pos_fixMultiplicityAtInfty_iff (φ : RationalSelfMap K)
    (hfix : RationalSelfMap.fixPoly φ ≠ 0) :
    0 < RationalSelfMap.fixMultiplicityAtInfty φ ↔ φ.evalOnePoint ∞ = ∞ := by
  have href_ne : RationalSelfMap.fixPolyAtInfty φ ≠ 0 := by
    rw [fixPolyAtInfty_eq_reflect]; simpa using hfix
  rw [RationalSelfMap.fixMultiplicityAtInfty_def, Polynomial.rootMultiplicity_pos',
    and_iff_right href_ne, Polynomial.IsRoot, RationalSelfMap.fixPolyAtInfty_def, eval_sub,
    eval_mul, eval_X, zero_mul, sub_zero]
  have hev0 : (φ.den.reflect φ.deg).eval 0 = φ.den.coeff φ.deg := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
  rw [hev0]
  constructor
  · exact φ.evalOnePoint_infty_of_eq
  · intro h; by_contra hc
    rw [φ.evalOnePoint_infty_of_ne hc] at h
    exact OnePoint.coe_ne_infty _ h

/-- Every rational self-map of degree `≥ 2` is non-identity (`RationalSelfMap.fixPoly φ ≠ 0`). -/
theorem RationalSelfMap.fixPoly_ne_zero_of_two_le_deg (φ : RationalSelfMap K)
    (hdeg : 2 ≤ φ.deg) : RationalSelfMap.fixPoly φ ≠ 0 := by
  intro hfix
  rw [RationalSelfMap.fixPoly_def, sub_eq_zero] at hfix
  have hdvd : φ.den ∣ 1 := by
    rcases φ.coprime with ⟨a, b, hab⟩
    refine ⟨a * X + b, ?_⟩
    calc (1 : K[X]) = a * φ.num + b * φ.den := hab.symm
      _ = a * (X * φ.den) + b * φ.den := by rw [← hfix]
      _ = φ.den * (a * X + b) := by ring
  have hunit : IsUnit φ.den := isUnit_of_dvd_one hdvd
  have hden0 : φ.den.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hnum1 : φ.num.natDegree ≤ 1 := by
    rw [← hfix]
    calc (X * φ.den).natDegree ≤ X.natDegree + φ.den.natDegree := natDegree_mul_le
      _ ≤ 1 + 0 := by rw [natDegree_X, hden0]
      _ = 1 := rfl
  have hdeg_le : φ.deg ≤ 1 := by
    rw [Dynamics.RationalSelfMap.deg_def]
    exact max_le hnum1 (by omega)
  omega

/-- Beardon's exact `φ.deg + 1` fixed-point count for any non-identity rational map
(`RationalSelfMap.fixPoly φ ≠ 0`) over an algebraically closed field. -/
theorem RationalSelfMap.card_fixedPoints_with_multiplicity [IsAlgClosed K]
    (φ : RationalSelfMap K) (hfix : RationalSelfMap.fixPoly φ ≠ 0) :
    (RationalSelfMap.fixPoly φ).roots.card + RationalSelfMap.fixMultiplicityAtInfty φ =
      φ.deg + 1 := by
  rw [RationalSelfMap.fixMultiplicityAtInfty_eq _ hfix]
  have hsplits : (RationalSelfMap.fixPoly φ).Splits := IsAlgClosed.splits _
  have hle := RationalSelfMap.fixPoly_natDegree_le φ
  rw [← hsplits.natDegree_eq_card_roots]
  omega

/-- Finite-set sum formulation of Beardon's `φ.deg + 1` fixed-point theorem. -/
theorem RationalSelfMap.sum_fixedPoints_rootMultiplicity [IsAlgClosed K] [DecidableEq K]
    (φ : RationalSelfMap K) (hfix : RationalSelfMap.fixPoly φ ≠ 0) :
    (∑ x ∈ (RationalSelfMap.fixPoly φ).roots.toFinset,
        (RationalSelfMap.fixPoly φ).rootMultiplicity x) +
      RationalSelfMap.fixMultiplicityAtInfty φ = φ.deg + 1 := by
  have hsum : (∑ x ∈ (RationalSelfMap.fixPoly φ).roots.toFinset,
      (RationalSelfMap.fixPoly φ).rootMultiplicity x) =
      (RationalSelfMap.fixPoly φ).roots.card := by
    rw [← Multiset.toFinset_sum_count_eq (RationalSelfMap.fixPoly φ).roots]
    exact Finset.sum_congr rfl fun x _ ↦ (Polynomial.count_roots _).symm
  rw [hsum]
  exact RationalSelfMap.card_fixedPoints_with_multiplicity φ hfix

/-- Inversion-chart critical-point polynomial
`Polynomial.wronskian (φ.num.reflect φ.deg) (φ.den.reflect φ.deg)` at `∞`. -/
def RationalSelfMap.critPolyAtInfty (φ : RationalSelfMap K) : K[X] :=
  Polynomial.wronskian (φ.num.reflect φ.deg) (φ.den.reflect φ.deg)

/-- Definitional formula for `RationalSelfMap.critPolyAtInfty`. -/
theorem RationalSelfMap.critPolyAtInfty_def (φ : RationalSelfMap K) :
    RationalSelfMap.critPolyAtInfty φ =
      Polynomial.wronskian (φ.num.reflect φ.deg) (φ.den.reflect φ.deg) := by
  unfold RationalSelfMap.critPolyAtInfty; rfl

/-- Reflection identity
`RationalSelfMap.critPolyAtInfty φ = φ.wronskianPoly.reflect (2 * φ.deg - 2)`. -/
theorem RationalSelfMap.critPolyAtInfty_eq (φ : RationalSelfMap K) :
    RationalSelfMap.critPolyAtInfty φ = φ.wronskianPoly.reflect (2 * φ.deg - 2) := by
  rw [RationalSelfMap.critPolyAtInfty_def, Dynamics.RationalSelfMap.wronskianPoly_def]
  exact wronskian_reflect_eq φ.num_natDegree_le φ.den_natDegree_le

/-- Critical-point multiplicity of `φ` at `∞`. -/
def RationalSelfMap.critMultiplicityAtInfty (φ : RationalSelfMap K) : ℕ :=
  (RationalSelfMap.critPolyAtInfty φ).rootMultiplicity 0

/-- Definitional formula for `RationalSelfMap.critMultiplicityAtInfty`. -/
theorem RationalSelfMap.critMultiplicityAtInfty_def (φ : RationalSelfMap K) :
    RationalSelfMap.critMultiplicityAtInfty φ =
      (RationalSelfMap.critPolyAtInfty φ).rootMultiplicity 0 := by
  unfold RationalSelfMap.critMultiplicityAtInfty; rfl

/-- Projective critical-point multiplicity of `φ : RationalSelfMap K` at any `z : OnePoint K`. -/
def RationalSelfMap.critMultiplicity (φ : RationalSelfMap K) (z : OnePoint K) : ℕ :=
  OnePoint.rec (C := fun _ ↦ ℕ) (RationalSelfMap.critMultiplicityAtInfty φ)
    (fun x ↦ φ.wronskianPoly.rootMultiplicity x) z

/-- Definitional unfolding of `RationalSelfMap.critMultiplicity`. -/
theorem RationalSelfMap.critMultiplicity_def (φ : RationalSelfMap K) (z : OnePoint K) :
    RationalSelfMap.critMultiplicity φ z =
      OnePoint.rec (C := fun _ ↦ ℕ) (RationalSelfMap.critMultiplicityAtInfty φ)
        (fun x ↦ φ.wronskianPoly.rootMultiplicity x) z := by
  unfold RationalSelfMap.critMultiplicity; rfl

/-- Critical-point multiplicity at a finite point `(x : K)`. -/
@[simp] theorem RationalSelfMap.critMultiplicity_coe (φ : RationalSelfMap K) (x : K) :
    RationalSelfMap.critMultiplicity φ (x : OnePoint K) = φ.wronskianPoly.rootMultiplicity x := by
  unfold RationalSelfMap.critMultiplicity; rfl

/-- Critical-point multiplicity at `∞`. -/
@[simp] theorem RationalSelfMap.critMultiplicity_infty (φ : RationalSelfMap K) :
    RationalSelfMap.critMultiplicity φ ∞ = RationalSelfMap.critMultiplicityAtInfty φ := by
  unfold RationalSelfMap.critMultiplicity; rfl

end FixedAndCriticalPoints

/-- Coordinate inversion matrix `!![0, 1; 1, 0]` in `GL (Fin 2) K`. -/
def inversionGL (K : Type*) [Field K] : GL (Fin 2) K where
  val := !![(0 : K), 1; 1, 0]
  inv := !![(0 : K), 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entries of `PaperLib.Dynamics.inversionGL`. -/
@[simp] theorem inversionGL_apply (K : Type*) [Field K] :
    ((inversionGL K : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![(0 : K), 1; 1, 0] := by
  unfold inversionGL; rfl

private theorem inversionGL_inv (K : Type*) [Field K] :
    (inversionGL K)⁻¹ = inversionGL K := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem ofGL_inversionGL (K : Type*) [Field K] :
    Dynamics.RationalSelfMap.ofGL (inversionGL K) = Dynamics.RationalSelfMap.inv K := by
  apply Dynamics.RationalSelfMap.ext <;> simp

section InftyAndCounting

variable {K : Type*} [Field K]

private theorem homSubst_one_X {R : Type*} [CommRing R] {d : ℕ} {f : Polynomial R}
    (hd : f.natDegree ≤ d) : homSubst d f 1 X = f.reflect d := by
  rw [homSubst_def]
  ext k
  simp only [finsetSum_coeff, one_pow, mul_one, coeff_C_mul_X_pow, coeff_reflect]
  by_cases hk : k ≤ d
  · rw [revAt_le hk, Finset.sum_eq_single (d - k)]
    · split_ifs with h
      · rfl
      · omega
    · intro i hi hne
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs with h
      · omega
      · rfl
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · have hlt : d < k := lt_of_not_ge hk
    rw [revAt_eq_self_of_lt hlt, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hlt)]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs with h
      · omega
      · rfl

private theorem homSubst_one_left {R : Type*} [CommRing R] (P Q : Polynomial R) :
    homSubst 1 (1 : Polynomial R) P Q = Q := by
  rw [homSubst_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_one]

private theorem homSubst_X_left {R : Type*} [CommRing R] (P Q : Polynomial R) :
    homSubst 1 (X : Polynomial R) P Q = P := by
  rw [homSubst_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Conjugating `φ : RationalSelfMap K` by `PaperLib.Dynamics.inversionGL K` transports
critical-point multiplicity at `∞` to `0`. -/
theorem RationalSelfMap.critMultiplicity_conjugateGL_inversionGL (φ : RationalSelfMap K) :
    RationalSelfMap.critMultiplicity (φ.conjugateGL (inversionGL K)) ((0 : K) : OnePoint K) =
      RationalSelfMap.critMultiplicity φ ∞ := by
  rw [RationalSelfMap.critMultiplicity_coe, RationalSelfMap.critMultiplicity_infty,
    RationalSelfMap.critMultiplicityAtInfty_def, RationalSelfMap.critPolyAtInfty_def,
    Dynamics.RationalSelfMap.wronskianPoly_def, Dynamics.RationalSelfMap.conjugateGL_def,
    inversionGL_inv, ofGL_inversionGL]
  have hnum : ((Dynamics.RationalSelfMap.inv K).comp
      (φ.comp (Dynamics.RationalSelfMap.inv K))).num = φ.den.reflect φ.deg := by
    rw [Dynamics.RationalSelfMap.comp_num, Dynamics.RationalSelfMap.inv_deg,
      Dynamics.RationalSelfMap.inv_num, homSubst_one_left, Dynamics.RationalSelfMap.comp_den,
      Dynamics.RationalSelfMap.inv_num, Dynamics.RationalSelfMap.inv_den,
      homSubst_one_X φ.den_natDegree_le]
  have hden : ((Dynamics.RationalSelfMap.inv K).comp
      (φ.comp (Dynamics.RationalSelfMap.inv K))).den = φ.num.reflect φ.deg := by
    rw [Dynamics.RationalSelfMap.comp_den, Dynamics.RationalSelfMap.inv_deg,
      Dynamics.RationalSelfMap.inv_den, homSubst_X_left, Dynamics.RationalSelfMap.comp_num,
      Dynamics.RationalSelfMap.inv_num, Dynamics.RationalSelfMap.inv_den,
      homSubst_one_X φ.num_natDegree_le]
  rw [hnum, hden]

private theorem derivative_ne_zero_of_pos_deg [CharZero K] {P : K[X]}
    (hpos : 0 < P.natDegree) : P.derivative ≠ 0 := by
  have hne : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hpos; exact Nat.lt_irrefl 0 hpos
  intro hd0
  have hc : P.derivative.coeff (P.natDegree - 1) = 0 := by simp [hd0]
  rw [coeff_derivative, Nat.sub_add_cancel hpos, mul_eq_zero] at hc
  rcases hc with hlead | hzero
  · exact leadingCoeff_ne_zero.mpr hne hlead
  · exact Nat.cast_add_one_ne_zero (P.natDegree - 1) hzero

/-- In characteristic zero, `φ.wronskianPoly` is nonzero for every `φ : RationalSelfMap K`. -/
theorem RationalSelfMap.wronskianPoly_ne_zero [CharZero K] (φ : RationalSelfMap K) :
    φ.wronskianPoly ≠ 0 := by
  rw [Dynamics.RationalSelfMap.wronskianPoly_def]
  intro hw0
  have hder := (φ.coprime.symm.wronskian_eq_zero_iff).mp hw0
  have hp0 : φ.num.natDegree = 0 := by
    by_contra hp_ne
    exact derivative_ne_zero_of_pos_deg (Nat.pos_of_ne_zero hp_ne) hder.2
  have hq0 : φ.den.natDegree = 0 := by
    by_contra hq_ne
    exact derivative_ne_zero_of_pos_deg (Nat.pos_of_ne_zero hq_ne) hder.1
  have hpos := φ.deg_pos
  rw [Dynamics.RationalSelfMap.deg_def, hp0, hq0, max_self] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Exact degree-defect formula `2 * φ.deg - 2 - φ.wronskianPoly.natDegree` for critical
multiplicity at `∞` in characteristic zero. -/
theorem RationalSelfMap.critMultiplicityAtInfty_eq [CharZero K] (φ : RationalSelfMap K) :
    RationalSelfMap.critMultiplicityAtInfty φ = 2 * φ.deg - 2 - φ.wronskianPoly.natDegree := by
  rw [RationalSelfMap.critMultiplicityAtInfty_def, RationalSelfMap.critPolyAtInfty_eq]
  exact Polynomial.rootMultiplicity_reflect_zero _ (RationalSelfMap.wronskianPoly_ne_zero φ)
    φ.wronskianPoly_natDegree_le

/-- Riemann–Hurwitz critical-point count `2 * φ.deg - 2` for `φ : RationalSelfMap K` over an
algebraically closed field of characteristic zero. -/
theorem RationalSelfMap.riemannHurwitz_criticalPointCount [IsAlgClosed K] [CharZero K]
    (φ : RationalSelfMap K) :
    φ.wronskianPoly.roots.card + RationalSelfMap.critMultiplicityAtInfty φ = 2 * φ.deg - 2 := by
  rw [RationalSelfMap.critMultiplicityAtInfty_eq]
  have hsplits : φ.wronskianPoly.Splits := IsAlgClosed.splits φ.wronskianPoly
  have hle := φ.wronskianPoly_natDegree_le
  rw [← hsplits.natDegree_eq_card_roots]
  omega

/-- Finite-set sum formulation of the Riemann–Hurwitz critical-point count `2 * φ.deg - 2`. -/
theorem RationalSelfMap.sum_criticalPoints_rootMultiplicity [IsAlgClosed K] [CharZero K]
    [DecidableEq K] (φ : RationalSelfMap K) :
    (∑ x ∈ φ.wronskianPoly.roots.toFinset, RationalSelfMap.critMultiplicity φ (x : OnePoint K)) +
      RationalSelfMap.critMultiplicityAtInfty φ = 2 * φ.deg - 2 := by
  have hsum : (∑ x ∈ φ.wronskianPoly.roots.toFinset,
      RationalSelfMap.critMultiplicity φ (x : OnePoint K)) = φ.wronskianPoly.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq φ.wronskianPoly.roots]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RationalSelfMap.critMultiplicity_coe, Polynomial.count_roots]
  rw [hsum]
  exact RationalSelfMap.riemannHurwitz_criticalPointCount φ

end InftyAndCounting

/-! ### Section 2: Complex Derivative and Local Attracting Basins over `ℂ` -/

section ComplexBasins

private theorem exists_ball_evalOnePoint_ne_infty (φ : RationalSelfMap ℂ) {z₀ : ℂ}
    (hpole : φ.evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞) :
    ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ, φ.evalOnePoint (z : OnePoint ℂ) ≠ ∞ := by
  have hden : φ.den.eval z₀ ≠ 0 := fun h0 ↦ hpole (φ.evalOnePoint_coe_of_eq h0)
  rcases Metric.continuousAt_iff.mp φ.den.continuous.continuousAt (‖φ.den.eval z₀‖ / 2)
    (half_pos (norm_pos_iff.mpr hden)) with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hqz : φ.den.eval z ≠ 0 := fun h0 ↦ by
    have hdist := hmap hz
    rw [h0, dist_zero_left] at hdist
    linarith [norm_nonneg (φ.den.eval z₀)]
  rw [φ.evalOnePoint_coe_of_ne hqz]
  exact OnePoint.coe_ne_infty _

private lemma evalOnePoint_coe_eq_of_ne_infty {K : Type*} [Field K] (φ : RationalSelfMap K)
    {x : K} (hx : φ.evalOnePoint (x : OnePoint K) ≠ ∞) :
    φ.evalOnePoint (x : OnePoint K) = (φ.evalFinite x : OnePoint K) := by
  have hq : φ.den.eval x ≠ 0 := fun h0 ↦ hx (φ.evalOnePoint_coe_of_eq h0)
  rw [φ.evalOnePoint_coe_of_ne hq, Dynamics.RationalSelfMap.evalFinite_apply]

/-- Over `ℂ`, `φ.evalFinite` has complex derivative `φ.chartDeriv (z₀ : OnePoint ℂ)` at every
non-pole `z₀`. -/
theorem RationalSelfMap.hasDerivAt_evalFinite (φ : RationalSelfMap ℂ) {z₀ : ℂ}
    (hpole : φ.evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞) :
    HasDerivAt φ.evalFinite (φ.chartDeriv (z₀ : OnePoint ℂ)) z₀ := by
  have hden : φ.den.eval z₀ ≠ 0 := fun h0 ↦ hpole (φ.evalOnePoint_coe_of_eq h0)
  rw [φ.chartDeriv_coe_of_ne hden]
  have hfn : φ.evalFinite = fun z ↦ φ.num.eval z / φ.den.eval z :=
    funext φ.evalFinite_apply
  rw [hfn]
  have hder := (φ.num.hasDerivAt z₀).div (φ.den.hasDerivAt z₀) hden
  convert hder using 1
  rw [Dynamics.RationalSelfMap.wronskianPoly_def, Polynomial.wronskian]
  simp only [eval_sub, eval_mul]
  ring

/-- A non-pole finite fixed point of `φ : RationalSelfMap ℂ` with
`‖φ.chartDeriv (z₀ : OnePoint ℂ)‖ < 1` satisfies `IsAttractingFixedPt φ.evalFinite z₀`. -/
theorem RationalSelfMap.isAttractingFixedPt_evalFinite (φ : RationalSelfMap ℂ) {z₀ : ℂ}
    (hpole : φ.evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞) (hfix : φ.evalFinite z₀ = z₀)
    (hlt : ‖φ.chartDeriv (z₀ : OnePoint ℂ)‖ < 1) :
    IsAttractingFixedPt φ.evalFinite z₀ := by
  have hd := RationalSelfMap.hasDerivAt_evalFinite φ hpole
  refine ⟨hfix, hd.differentiableAt, ?_⟩
  rwa [hd.deriv]

/-- A non-pole finite fixed point of `φ : RationalSelfMap ℂ` with
`φ.chartDeriv (z₀ : OnePoint ℂ) = 0` satisfies `IsSuperattractingFixedPt φ.evalFinite z₀`. -/
theorem RationalSelfMap.isSuperattractingFixedPt_evalFinite (φ : RationalSelfMap ℂ) {z₀ : ℂ}
    (hpole : φ.evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞) (hfix : φ.evalFinite z₀ = z₀)
    (hderiv : φ.chartDeriv (z₀ : OnePoint ℂ) = 0) :
    IsSuperattractingFixedPt φ.evalFinite z₀ := by
  have hd := RationalSelfMap.hasDerivAt_evalFinite φ hpole
  refine ⟨hfix, hd.differentiableAt, ?_⟩
  rw [hd.deriv, hderiv]

private theorem ball_of_norm_le_pow {z₀ z w : ℂ} {r δ δ' : ℝ} {k : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : z ∈ Metric.ball z₀ δ) (hδ : δ ≤ δ')
    (hw : ‖w - z₀‖ ≤ r ^ k * ‖z - z₀‖) : w ∈ Metric.ball z₀ δ' := by
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖w - z₀‖ ≤ r ^ k * ‖z - z₀‖ := hw
    _ ≤ 1 * ‖z - z₀‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 (le_of_lt hr1)) (norm_nonneg _)
    _ < δ' := lt_of_lt_of_le (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz) hδ

/-- Linear attracting basin: if `‖φ.chartDeriv (z₀ : OnePoint ℂ)‖ < r < 1` at a non-pole finite
fixed point `z₀`, then on an open ball `Metric.ball z₀ δ`, all iterates stay away from poles,
contract geometrically by `r ^ n`, and belong to `attractingBasin φ.evalFinite z₀`. -/
theorem RationalSelfMap.exists_linearAttractingBasin (φ : RationalSelfMap ℂ) {z₀ : ℂ}
    (hpole : φ.evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞) (hfix : φ.evalFinite z₀ = z₀) {r : ℝ}
    (hr0 : ‖φ.chartDeriv (z₀ : OnePoint ℂ)‖ < r) (hr1 : r < 1) :
    ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ,
      (∀ n : ℕ, φ.evalOnePoint (φ.evalFinite^[n] z : OnePoint ℂ) ≠ ∞ ∧
        ‖φ.evalFinite^[n] z - z₀‖ ≤ r ^ n * ‖z - z₀‖) ∧
      z ∈ attractingBasin φ.evalFinite z₀ := by
  obtain ⟨δ₁, hδ₁, hpole_ball⟩ := exists_ball_evalOnePoint_ne_infty φ hpole
  have hd := RationalSelfMap.hasDerivAt_evalFinite φ hpole
  have hAtt : IsAttractingFixedPt φ.evalFinite z₀ :=
    RationalSelfMap.isAttractingFixedPt_evalFinite φ hpole hfix (hr0.trans hr1)
  have hderiv_lt : ‖deriv φ.evalFinite z₀‖ < r := by rwa [hd.deriv]
  obtain ⟨δ₂, hδ₂, _, hstep, _, hsub⟩ :=
    hAtt.exists_ball_mapsTo_and_norm_iterate_le hderiv_lt hr1
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg _) (le_of_lt hr0)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
  have horb : ∀ n : ℕ,
      φ.evalOnePoint (φ.evalFinite^[n] z : OnePoint ℂ) ≠ ∞ ∧
        ‖φ.evalFinite^[n] z - z₀‖ ≤ r ^ n * ‖z - z₀‖ := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul, le_refl, and_true]
      exact hpole_ball z (Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)))
    | succ n ih =>
      have hn_ball : φ.evalFinite^[n] z ∈ Metric.ball z₀ δ₂ :=
        ball_of_norm_le_pow hr_nonneg hr1 hz (min_le_right _ _) ih.2
      have hnorm_succ : ‖φ.evalFinite^[n + 1] z - z₀‖ ≤ r ^ (n + 1) * ‖z - z₀‖ := by
        rw [Function.iterate_succ_apply']
        calc ‖φ.evalFinite (φ.evalFinite^[n] z) - z₀‖ ≤ r * ‖φ.evalFinite^[n] z - z₀‖ :=
              hstep _ hn_ball
          _ ≤ r * (r ^ n * ‖z - z₀‖) := mul_le_mul_of_nonneg_left ih.2 hr_nonneg
          _ = r ^ (n + 1) * ‖z - z₀‖ := by rw [pow_succ', mul_assoc]
      exact ⟨hpole_ball _ (ball_of_norm_le_pow hr_nonneg hr1 hz (min_le_left _ _) hnorm_succ),
        hnorm_succ⟩
  exact ⟨horb, hsub (Metric.mem_ball.mpr
    (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)))⟩

/-- Superattracting quadratic basin: if `φ.chartDeriv (z₀ : OnePoint ℂ) = 0` at a non-pole finite
fixed point `z₀`, then on a small ball `Metric.ball z₀ δ`,
`‖φ.evalFinite z - z₀‖ ≤ M * ‖z - z₀‖ ^ 2` with `M * δ < 1` and
`‖φ.evalFinite^[n] z - z₀‖ ≤ (M * δ) ^ (2 ^ n - 1) * ‖z - z₀‖`. -/
theorem RationalSelfMap.exists_quadraticSuperattractingBasin (φ : RationalSelfMap ℂ) {z₀ : ℂ}
    (hpole : φ.evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞) (hfix : φ.evalFinite z₀ = z₀)
    (hderiv : φ.chartDeriv (z₀ : OnePoint ℂ) = 0) :
    ∃ M ≥ 0, ∃ δ > 0, M * δ < 1 ∧
      (∀ z ∈ Metric.ball z₀ δ, φ.evalOnePoint (z : OnePoint ℂ) ≠ ∞ ∧
        ‖φ.evalFinite z - z₀‖ ≤ M * ‖z - z₀‖ ^ 2) ∧
      (∀ z ∈ Metric.ball z₀ δ, ∀ n : ℕ,
        ‖φ.evalFinite^[n] z - z₀‖ ≤ (M * δ) ^ (2 ^ n - 1) * ‖z - z₀‖) := by
  -- Step 1: Factor `(X - C z₀) ^ 2` out of `φ.num - C z₀ * φ.den` using the vanishing derivative.
  have hden : φ.den.eval z₀ ≠ 0 := fun h0 ↦ hpole (φ.evalOnePoint_coe_of_eq h0)
  let G : ℂ[X] := φ.num - C z₀ * φ.den
  have hfix' : φ.num.eval z₀ = z₀ * φ.den.eval z₀ := by
    rw [Dynamics.RationalSelfMap.evalFinite_apply, div_eq_iff hden] at hfix
    exact hfix
  have hG0 : G.eval z₀ = 0 := by simp [G, hfix']
  have hG1 : G.derivative.eval z₀ = 0 := by
    rw [φ.chartDeriv_coe_of_ne hden, div_eq_zero_iff] at hderiv
    have hw0 : φ.wronskianPoly.eval z₀ = 0 :=
      hderiv.resolve_right (fun h2 ↦ hden (sq_eq_zero_iff.mp h2))
    rw [Dynamics.RationalSelfMap.wronskianPoly_def, Polynomial.wronskian] at hw0
    simp only [eval_sub, eval_mul] at hw0
    have hmul : φ.den.eval z₀ * G.derivative.eval z₀ = 0 := by
      simp only [G, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
      calc φ.den.eval z₀ * (φ.num.derivative.eval z₀ - z₀ * φ.den.derivative.eval z₀)
          = φ.den.eval z₀ * φ.num.derivative.eval z₀ -
              φ.den.derivative.eval z₀ * (z₀ * φ.den.eval z₀) := by ring
        _ = 0 := by rw [← hfix']; exact hw0
    exact (mul_eq_zero.mp hmul).resolve_left hden
  obtain ⟨H, hGH⟩ := dvd_iff_isRoot.mpr hG0
  have hH0 : H.eval z₀ = 0 := by
    have hd := congrArg (fun r : ℂ[X] ↦ r.derivative.eval z₀) hGH
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    rw [hG1] at hd
    exact hd.symm
  obtain ⟨R, hHR⟩ := dvd_iff_isRoot.mpr hH0
  have hG_sq : G = (X - C z₀) ^ 2 * R := by rw [hGH, hHR]; ring
  -- Step 2: Bound `‖R.eval z‖ / ‖φ.den.eval z‖` on a small pole-free ball with `M * δ < 1`.
  rcases Metric.continuousAt_iff.mp φ.den.continuous.continuousAt (‖φ.den.eval z₀‖ / 2)
    (half_pos (norm_pos_iff.mpr hden)) with ⟨δ₁, hδ₁, hq_lb⟩
  rcases Metric.continuousAt_iff.mp R.continuous.continuousAt 1 zero_lt_one with ⟨δ₂, hδ₂, hR_ub⟩
  set M : ℝ := (‖R.eval z₀‖ + 1) / (‖φ.den.eval z₀‖ / 2)
  have hM_nonneg : 0 ≤ M := by positivity
  set δ₀ : ℝ := min δ₁ δ₂
  set δ : ℝ := min δ₀ (1 / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  have hMδ_lt : M * δ < 1 := by
    have h1 : M * δ ≤ M / (2 * (M + 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nonneg).trans_eq (by ring)
    have h2 : M / (2 * (M + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hquad : ∀ z ∈ Metric.ball z₀ δ, φ.evalOnePoint (z : OnePoint ℂ) ≠ ∞ ∧
      ‖φ.evalFinite z - z₀‖ ≤ M * ‖z - z₀‖ ^ 2 := by
    intro z hz
    have hz0 : dist z z₀ < δ₀ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
    have hq_ge : ‖φ.den.eval z₀‖ / 2 ≤ ‖φ.den.eval z‖ := by
      have hd := hq_lb (lt_of_lt_of_le hz0 (min_le_left _ _))
      rw [dist_eq_norm, norm_sub_rev] at hd
      linarith [norm_sub_norm_le (φ.den.eval z₀) (φ.den.eval z)]
    have hq_z : φ.den.eval z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hq_ge
      linarith [norm_pos_iff.mpr hden]
    refine ⟨by rw [φ.evalOnePoint_coe_of_ne hq_z]; exact OnePoint.coe_ne_infty _, ?_⟩
    have hsub : φ.evalFinite z - z₀ = (z - z₀) ^ 2 * R.eval z / φ.den.eval z := by
      rw [Dynamics.RationalSelfMap.evalFinite_apply]
      have hnum_sub : φ.num.eval z - z₀ * φ.den.eval z = (z - z₀) ^ 2 * R.eval z := by
        have h1 : G.eval z = φ.num.eval z - z₀ * φ.den.eval z := by simp [G]
        have h2 : G.eval z = (z - z₀) ^ 2 * R.eval z := by rw [hG_sq]; simp
        exact h1.symm.trans h2
      field_simp [hq_z]
      linear_combination hnum_sub
    have hR_le : ‖R.eval z‖ ≤ ‖R.eval z₀‖ + 1 := by
      have hr := hR_ub (lt_of_lt_of_le hz0 (min_le_right _ _))
      rw [dist_eq_norm] at hr
      linarith [norm_sub_norm_le (R.eval z) (R.eval z₀)]
    rw [hsub, norm_div, norm_mul, norm_pow]
    calc ‖z - z₀‖ ^ 2 * ‖R.eval z‖ / ‖φ.den.eval z‖
        ≤ ‖z - z₀‖ ^ 2 * (‖R.eval z₀‖ + 1) / (‖φ.den.eval z₀‖ / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR_le (by positivity))
            (half_pos (norm_pos_iff.mpr hden)) hq_ge
      _ = M * ‖z - z₀‖ ^ 2 := by dsimp [M]; ring
  -- Step 3: Iterate the one-step quadratic contraction to obtain double-exponential decay.
  refine ⟨M, hM_nonneg, δ, hδ, hMδ_lt, hquad, fun z hz n ↦ ?_⟩
  have hMδ_nonneg : 0 ≤ M * δ := mul_nonneg hM_nonneg (le_of_lt hδ)
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_ball := ball_of_norm_le_pow hMδ_nonneg hMδ_lt hz (le_refl _) ih
    have hz_le : ‖z - z₀‖ ≤ δ := le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have hexp : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    rw [Function.iterate_succ_apply']
    calc ‖φ.evalFinite (φ.evalFinite^[n] z) - z₀‖
        ≤ M * ‖φ.evalFinite^[n] z - z₀‖ ^ 2 := (hquad _ hn_ball).2
      _ ≤ M * ((M * δ) ^ (2 ^ n - 1) * ‖z - z₀‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ih 2) hM_nonneg
      _ = M * (M * δ) ^ (2 * (2 ^ n - 1)) * ‖z - z₀‖ * ‖z - z₀‖ := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ M * (M * δ) ^ (2 * (2 ^ n - 1)) * δ * ‖z - z₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_le (by positivity)) (norm_nonneg _)
      _ = (M * δ) ^ (2 ^ (n + 1) - 1) * ‖z - z₀‖ := by rw [← hexp, pow_succ]; ring

private theorem exists_ball_iterate_eq_evalFinite (φ : RationalSelfMap ℂ) (z₀ : ℂ) (n : ℕ)
    (horb : ∀ k < n, φ.evalOnePoint (φ.evalFinite^[k] z₀ : OnePoint ℂ) ≠ ∞) :
    ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ,
      (φ.iterate n).evalOnePoint (z : OnePoint ℂ) ≠ ∞ ∧
        φ.evalFinite^[n] z = (φ.iterate n).evalFinite z := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
    have hpole0 : (φ.iterate 0).evalOnePoint (z : OnePoint ℂ) ≠ ∞ := by
      rw [Dynamics.RationalSelfMap.iterate_evalOnePoint, Function.iterate_zero_apply]
      exact OnePoint.coe_ne_infty z
    refine ⟨hpole0, OnePoint.coe_injective ?_⟩
    rw [Function.iterate_zero_apply, ← evalOnePoint_coe_eq_of_ne_infty _ hpole0,
      Dynamics.RationalSelfMap.iterate_evalOnePoint, Function.iterate_zero_apply]
  | succ n ih =>
    obtain ⟨δ₁, hδ₁, hball₁⟩ := ih (fun k hk ↦ horb k (Nat.lt_succ_of_lt hk))
    have hpole_n : (φ.iterate n).evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞ :=
      (hball₁ z₀ (Metric.mem_ball_self hδ₁)).1
    have hcont_it : ContinuousAt (φ.iterate n).evalFinite z₀ :=
      (RationalSelfMap.hasDerivAt_evalFinite (φ.iterate n) hpole_n).continuousAt
    have hpole_f : φ.evalOnePoint ((φ.iterate n).evalFinite z₀ : OnePoint ℂ) ≠ ∞ := by
      rw [← (hball₁ z₀ (Metric.mem_ball_self hδ₁)).2]
      exact horb n (Nat.lt_succ_self n)
    obtain ⟨δf, hδf, hball_f⟩ := exists_ball_evalOnePoint_ne_infty φ hpole_f
    rcases Metric.continuousAt_iff.mp hcont_it δf hδf with ⟨δ₂, hδ₂, hmap₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
    have hz1 : z ∈ Metric.ball z₀ δ₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
    have hz2 : dist z z₀ < δ₂ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
    have hpole_fz : φ.evalOnePoint ((φ.iterate n).evalFinite z : OnePoint ℂ) ≠ ∞ :=
      hball_f _ (Metric.mem_ball.mpr (hmap₂ hz2))
    have hpole_succ : (φ.iterate (n + 1)).evalOnePoint (z : OnePoint ℂ) ≠ ∞ := by
      rw [Dynamics.RationalSelfMap.iterate_evalOnePoint, Function.iterate_succ_apply',
        ← Dynamics.RationalSelfMap.iterate_evalOnePoint,
        evalOnePoint_coe_eq_of_ne_infty _ (hball₁ z hz1).1]
      exact hpole_fz
    refine ⟨hpole_succ, OnePoint.coe_injective ?_⟩
    calc (φ.evalFinite^[n + 1] z : OnePoint ℂ)
        = (φ.evalFinite ((φ.iterate n).evalFinite z) : OnePoint ℂ) := by
          rw [Function.iterate_succ_apply', (hball₁ z hz1).2]
      _ = φ.evalOnePoint ((φ.iterate n).evalFinite z : OnePoint ℂ) :=
          (evalOnePoint_coe_eq_of_ne_infty φ hpole_fz).symm
      _ = φ.evalOnePoint ((φ.iterate n).evalOnePoint (z : OnePoint ℂ)) := by
          rw [evalOnePoint_coe_eq_of_ne_infty _ (hball₁ z hz1).1]
      _ = (φ.iterate (n + 1)).evalOnePoint (z : OnePoint ℂ) := by
          rw [Dynamics.RationalSelfMap.iterate_evalOnePoint,
            Dynamics.RationalSelfMap.iterate_evalOnePoint, Function.iterate_succ_apply']
      _ = ((φ.iterate (n + 1)).evalFinite z : OnePoint ℂ) :=
          evalOnePoint_coe_eq_of_ne_infty _ hpole_succ

/-- Periodic cycle attracting basin: if `z₀` lies on a finite `n`-periodic cycle with
multiplier `‖φ.cycleMultiplier (z₀ : OnePoint ℂ) n‖ < r < 1` (which automatically forces `0 < n`),
then on an open ball around `z₀`, iterates of `φ.evalFinite^[n]` contract geometrically by `r ^ m`
and place `z` in `cycleAttractingBasin φ.evalFinite n z₀`. -/
theorem RationalSelfMap.exists_periodicAttractingBasin (φ : RationalSelfMap ℂ) {z₀ : ℂ} {n : ℕ}
    (horb : ∀ k < n, φ.evalOnePoint (φ.evalFinite^[k] z₀ : OnePoint ℂ) ≠ ∞)
    (hper : φ.evalFinite^[n] z₀ = z₀) {r : ℝ}
    (hr0 : ‖φ.cycleMultiplier (z₀ : OnePoint ℂ) n‖ < r) (hr1 : r < 1) :
    ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ,
      (∀ m : ℕ, ‖(φ.evalFinite^[n])^[m] z - z₀‖ ≤ r ^ m * ‖z - z₀‖) ∧
      z ∈ cycleAttractingBasin φ.evalFinite n z₀ := by
  -- Step 1: Rule out `n = 0` and identify `φ.evalFinite^[n]` with `(φ.iterate n).evalFinite`.
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    rw [Dynamics.RationalSelfMap.cycleMultiplier_zero, norm_one] at hr0
    linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_ball_iterate_eq_evalFinite φ z₀ n horb
  have hpole_it : (φ.iterate n).evalOnePoint (z₀ : OnePoint ℂ) ≠ ∞ :=
    (hball₁ z₀ (Metric.mem_ball_self hδ₁)).1
  have hfix_it : (φ.iterate n).evalFinite z₀ = z₀ := by
    rw [← (hball₁ z₀ (Metric.mem_ball_self hδ₁)).2, hper]
  -- Step 2: Apply the linear attracting basin theorem to `φ.iterate n` and transfer back.
  rw [φ.cycleMultiplier_eq_chartDeriv_iterate (z₀ : OnePoint ℂ) n] at hr0
  obtain ⟨δ₂, hδ₂, hbasin⟩ :=
    RationalSelfMap.exists_linearAttractingBasin (φ.iterate n) hpole_it hfix_it hr0 hr1
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg _) (le_of_lt hr0)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
  rcases hbasin z (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)))
    with ⟨hit_bound, hmem_att⟩
  have hit_eq : ∀ m : ℕ, (φ.evalFinite^[n])^[m] z = (φ.iterate n).evalFinite^[m] z := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_ball := ball_of_norm_le_pow hr_nonneg hr1 hz (min_le_left _ _) (hit_bound m).2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, (hball₁ _ hm_ball).2]
  have hmem_cyc : z ∈ cycleAttractingBasin φ.evalFinite n z₀ := by
    rw [mem_cycleAttractingBasin_iff]
    refine ⟨0, hn_pos, ?_⟩
    rw [Function.iterate_zero_apply, mem_attractingBasin_iff]
    rw [mem_attractingBasin_iff] at hmem_att
    simpa only [hit_eq] using hmem_att
  exact ⟨fun m ↦ by rw [hit_eq m]; exact (hit_bound m).2, hmem_cyc⟩

end ComplexBasins

/-! ### Section 3: Concrete Textbook Examples (Squaring and Joukowsky Maps) -/

section Examples

/-- Concrete degree-2 squaring map `z ↦ z ^ 2` as `RationalSelfMap K` over any field `K`. -/
def squaringRatMap (K : Type*) [Field K] : RationalSelfMap K where
  num := X ^ 2
  den := 1
  coprime := isCoprime_one_right
  degree_pos := by simp

/-- Definitional formula for `PaperLib.Dynamics.squaringRatMap`. -/
theorem squaringRatMap_def (K : Type*) [Field K] :
    (squaringRatMap K).num = X ^ 2 ∧ (squaringRatMap K).den = 1 ∧
      (squaringRatMap K).deg = 2 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [Dynamics.RationalSelfMap.deg_def, squaringRatMap]

private theorem squaringRatMap_evalOnePoint_coe {K : Type*} [Field K] (x : K) :
    (squaringRatMap K).evalOnePoint (x : OnePoint K) = ((x ^ 2 : K) : OnePoint K) := by
  rw [(squaringRatMap K).evalOnePoint_coe_of_ne (by simp [(squaringRatMap_def K).2.1])]
  simp [(squaringRatMap_def K).1, (squaringRatMap_def K).2.1]

private theorem squaringRatMap_chartDeriv_coe {K : Type*} [Field K] (x : K) :
    (squaringRatMap K).chartDeriv (x : OnePoint K) = 2 * x := by
  rw [(squaringRatMap K).chartDeriv_coe_of_ne (by simp [(squaringRatMap_def K).2.1]),
    Dynamics.RationalSelfMap.wronskianPoly_def, (squaringRatMap_def K).1,
    (squaringRatMap_def K).2.1, Polynomial.wronskian]
  simp only [derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, derivative_X,
    derivative_one, zero_mul, sub_zero, one_mul, mul_one, eval_mul, eval_C, eval_X, eval_one,
    one_pow, div_one]

private theorem squaringRatMap_iterate_fixed {K : Type*} [Field K] {x : K} (hx : x ^ 2 = x)
    (k : ℕ) : (squaringRatMap K).evalOnePoint^[k] (x : OnePoint K) = (x : OnePoint K) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, squaringRatMap_evalOnePoint_coe, hx]

/-- Self-composition `(squaringRatMap K).comp (squaringRatMap K)` equals `X ^ 4 / 1` of degree `4`.
-/
theorem squaringRatMap_comp_eq (K : Type*) [Field K] :
    ((squaringRatMap K).comp (squaringRatMap K)).num = X ^ 4 ∧
      ((squaringRatMap K).comp (squaringRatMap K)).den = 1 ∧
      ((squaringRatMap K).comp (squaringRatMap K)).deg = 4 := by
  have hnum_sq : (squaringRatMap K).num = X ^ 2 := rfl
  have hden_sq : (squaringRatMap K).den = 1 := rfl
  have hdeg_sq : (squaringRatMap K).deg = 2 := (squaringRatMap_def K).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.RationalSelfMap.comp_num, hdeg_sq, hnum_sq, hden_sq, homSubst_def]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_X_pow]; ring
  · rw [Dynamics.RationalSelfMap.comp_den, hdeg_sq, hden_sq, homSubst_def]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_one]
  · rw [rationalDegree_comp_eq_mul, hdeg_sq]

/-- Over an algebraically closed field `K`, the fixed-point multiplicities of `squaringRatMap K`
sum to `3`. -/
theorem squaringRatMap_fixedPoints_card (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K] :
    (∑ x ∈ (RationalSelfMap.fixPoly (squaringRatMap K)).roots.toFinset,
      (RationalSelfMap.fixPoly (squaringRatMap K)).rootMultiplicity x) +
      RationalSelfMap.fixMultiplicityAtInfty (squaringRatMap K) = 3 := by
  have hdeg2 : 2 ≤ (squaringRatMap K).deg := by rw [(squaringRatMap_def K).2.2]
  simpa [(squaringRatMap_def K).2.2] using
    RationalSelfMap.sum_fixedPoints_rootMultiplicity (squaringRatMap K)
      (RationalSelfMap.fixPoly_ne_zero_of_two_le_deg (squaringRatMap K) hdeg2)

/-- Over an algebraically closed field `K` of characteristic zero, `squaringRatMap K` has `2`
critical points counted with multiplicity. -/
theorem squaringRatMap_criticalPoints_card (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    (squaringRatMap K).wronskianPoly.roots.card +
      RationalSelfMap.critMultiplicityAtInfty (squaringRatMap K) = 2 := by
  simpa [(squaringRatMap_def K).2.2] using
    RationalSelfMap.riemannHurwitz_criticalPointCount (squaringRatMap K)

/-- Concrete degree-2 Joukowsky map `(X ^ 2 + 1) / X` concentrating all `3` fixed points at `∞`. -/
def joukowskyRatMap (K : Type*) [Field K] : RationalSelfMap K where
  num := X ^ 2 + 1
  den := X
  coprime := ⟨1, -X, by ring⟩
  degree_pos := by
    have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    simp [hdeg]

/-- Definitional formula for `PaperLib.Dynamics.joukowskyRatMap`. -/
theorem joukowskyRatMap_def (K : Type*) [Field K] :
    (joukowskyRatMap K).num = X ^ 2 + 1 ∧ (joukowskyRatMap K).den = X ∧
      (joukowskyRatMap K).deg = 2 := by
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  refine ⟨rfl, rfl, ?_⟩
  simp [Dynamics.RationalSelfMap.deg_def, joukowskyRatMap, hdeg]

/-- All `3` fixed points of `joukowskyRatMap K` are concentrated at `∞`. -/
theorem joukowskyRatMap_fixMultiplicityAtInfty (K : Type*) [Field K] :
    RationalSelfMap.fixMultiplicityAtInfty (joukowskyRatMap K) = 3 := by
  have hfix : RationalSelfMap.fixPoly (joukowskyRatMap K) = -1 := by
    rw [RationalSelfMap.fixPoly_def, (joukowskyRatMap_def K).1, (joukowskyRatMap_def K).2.1]
    ring
  rw [RationalSelfMap.fixMultiplicityAtInfty_eq _ (by rw [hfix]; exact neg_ne_zero.mpr one_ne_zero),
    (joukowskyRatMap_def K).2.2, hfix, natDegree_neg, natDegree_one]

/-- Over an algebraically closed field `K` of characteristic zero, `joukowskyRatMap K` has `2`
critical points counted with multiplicity. -/
theorem joukowskyRatMap_criticalPoints_card (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    (joukowskyRatMap K).wronskianPoly.roots.card +
      RationalSelfMap.critMultiplicityAtInfty (joukowskyRatMap K) = 2 := by
  simpa [(joukowskyRatMap_def K).2.2] using
    RationalSelfMap.riemannHurwitz_criticalPointCount (joukowskyRatMap K)

/-- Explicit conjugacy invariance sending `0` to `∞` under `inversionGL K` for `squaringRatMap K`.
-/
theorem squaringRatMap_conjugate_inversionGL_multiplier_infty (K : Type*) [Field K]
    {n : ℕ} (hn : 0 < n) :
    ((squaringRatMap K).conjugateGL (inversionGL K)).cycleMultiplier ∞ n = 0 := by
  classical
  have hsmul0 : inversionGL K • ((0 : K) : OnePoint K) = ∞ := by
    rw [← Dynamics.RationalSelfMap.ofGL_evalOnePoint, ofGL_inversionGL]
    exact Dynamics.RationalSelfMap.inv_evalOnePoint_zero
  have hfix : ∀ k : ℕ, (squaringRatMap K).evalOnePoint^[k] ((0 : K) : OnePoint K) =
      ((0 : K) : OnePoint K) := squaringRatMap_iterate_fixed (by ring)
  have hderiv0 : (squaringRatMap K).chartDeriv ((0 : K) : OnePoint K) = 0 := by
    rw [squaringRatMap_chartDeriv_coe, mul_zero]
  have hzero : (squaringRatMap K).cycleMultiplier ((0 : K) : OnePoint K) n = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
    rw [Dynamics.RationalSelfMap.cycleMultiplier_def, Finset.prod_range_succ']
    simp [hderiv0]
  rw [← hsmul0, periodicMultiplier_conjugacyInvariant (inversionGL K) (squaringRatMap K)
    ((0 : K) : OnePoint K) n (hfix n), hzero]

/-- Explicit nonzero multiplier witness `(2 : K) ^ n` at `(1 : OnePoint K)` for
`(squaringRatMap K).conjugateGL (inversionGL K)`. -/
theorem squaringRatMap_conjugate_inversionGL_multiplier_one (K : Type*) [Field K] (n : ℕ) :
    ((squaringRatMap K).conjugateGL (inversionGL K)).cycleMultiplier ((1 : K) : OnePoint K) n =
      (2 : K) ^ n := by
  classical
  have hsmul1 : inversionGL K • ((1 : K) : OnePoint K) = ((1 : K) : OnePoint K) := by
    rw [← Dynamics.RationalSelfMap.ofGL_evalOnePoint, ofGL_inversionGL,
      Dynamics.RationalSelfMap.inv_evalOnePoint_coe one_ne_zero, inv_one]
  have hfix : ∀ k : ℕ, (squaringRatMap K).evalOnePoint^[k] ((1 : K) : OnePoint K) =
      ((1 : K) : OnePoint K) := squaringRatMap_iterate_fixed (by ring)
  have hderiv1 : (squaringRatMap K).chartDeriv ((1 : K) : OnePoint K) = 2 := by
    rw [squaringRatMap_chartDeriv_coe, mul_one]
  rw [← hsmul1, periodicMultiplier_conjugacyInvariant (inversionGL K) (squaringRatMap K)
    ((1 : K) : OnePoint K) n (hfix n), Dynamics.RationalSelfMap.cycleMultiplier_def]
  simp [hfix, hderiv1]

/-- Explicit quadratic superattraction identity `‖(z^2)^[n]‖ = ‖z‖ ^ (2 ^ n)` at `0` over `ℂ`. -/
theorem squaringRatMap_quadratic_basin_zero (z : ℂ) (n : ℕ) :
    ‖(squaringRatMap ℂ).evalFinite^[n] z - 0‖ = ‖z‖ ^ (2 ^ n) := by
  have hev : ∀ w : ℂ, (squaringRatMap ℂ).evalFinite w = w ^ 2 := fun w ↦ by
    rw [Dynamics.RationalSelfMap.evalFinite_apply, (squaringRatMap_def ℂ).1,
      (squaringRatMap_def ℂ).2.1]
    simp
  rw [sub_zero]
  induction n with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', hev, norm_pow, ih, ← pow_mul, pow_succ]

end Examples

end PaperLib.Dynamics

end

end
