/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Units.Log.Covolume

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.PowerBasis
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.RealPlace
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units

/-!
# Real Quadratic Regulators, Euclidean Unit Lattice Covolumes, and Pell-4 Height Bridges

This module connects Dirichlet unit lattice covolumes and regulators for real quadratic fields
(via `TauCeti.NumberTheory.NumberField.Units`) with signed Pell polynomials, Dickson/Chebyshev
identities, Pell-4 solution towers, and absolute logarithmic Weil heights (via
`PaperLib.NumberTheory.Zsqrtd.PellUnitHeight` and `Mathlib.RingTheory.Polynomial.Chebyshev`),
all verified under standard Lean axioms.

## Main declarations

- `NumberTheory.DirichletLogLatticeRepInterop.realQuadratic_units_rank_eq_one`,
  `NumberTheory.DirichletLogLatticeRepInterop.realQuadratic_covolume_euclideanUnitLattice`,
  `NumberTheory.DirichletLogLatticeRepInterop.realQuadratic_regulator_eq_logFundUnit`:
  real quadratic unit rank, Euclidean unit lattice covolume $\sqrt{2} R_K$, regulator evaluation
  $R_K = \log w(\varepsilon)$, and Weil height identities $h(\varepsilon) = R_K / 2$.
- `NumberTheory.DirichletLogLatticeRepInterop.signedPellPoly_dicksonChebyshev_identity`:
  unification of `Pell.signedPellPoly 1 k`, `Polynomial.dickson 1 1 k`, and `Polynomial.Chebyshev.T`
  / `Polynomial.Chebyshev.C`, together with binomial, product-to-sum, composition, and Binet
  evaluation identities.
- `NumberTheory.DirichletLogLatticeRepInterop.pellFourUnit`,
  `NumberTheory.DirichletLogLatticeRepInterop.pellFourPowM`,
  `NumberTheory.DirichletLogLatticeRepInterop.pellFourPowN`,
  `NumberTheory.DirichletLogLatticeRepInterop.posPellFourSol_logHeight_linearGrowth`:
  power parameterization of positive $+4$ Pell solutions and exact linear growth of absolute
  logarithmic Weil height.
- Concrete worked bridges for $d = 5$ and $\mathbb{Q}(\sqrt{5})$ (`sqrtFive_*`) as well as
  explicit Pell-4 non-vacuity witnesses for $d = 5, 2, 3$.
-/

public section

namespace NumberTheory.DirichletLogLatticeRepInterop

open NumberField NumberField.InfinitePlace NumberField.Units Polynomial
open scoped NumberField

/-! ### Part 1: Real Quadratic Regulator, Euclidean Covolume, and Height Bridge -/

section RealQuadraticRegulator

variable {K : Type*} [Field K] [NumberField K]

private lemma realQuadratic_nrComplexPlaces_eq_zero [NumberField.IsTotallyReal K] :
    nrComplexPlaces K = 0 :=
  IsTotallyReal.nrComplexPlaces_eq_zero K

private lemma realQuadratic_nrRealPlaces_eq_two [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) : nrRealPlaces K = 2 := by
  rw [← IsTotallyReal.finrank K, hdeg]

/-- A real quadratic field has exactly two infinite places. -/
theorem realQuadratic_card_infinitePlace_eq_two [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) : Fintype.card (InfinitePlace K) = 2 := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces K,
    realQuadratic_nrRealPlaces_eq_two hdeg, realQuadratic_nrComplexPlaces_eq_zero]

/-- Every real quadratic number field has Dirichlet unit rank `1`. -/
theorem realQuadratic_units_rank_eq_one [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) : NumberField.Units.rank K = 1 := by
  have h := NumberField.Units.rank_add_nrComplexPlaces_add_one K
  rw [realQuadratic_nrComplexPlaces_eq_zero, hdeg] at h
  omega

/-- For a real quadratic field $K$, the Euclidean unit lattice covolume equals
$\sqrt{2} \cdot R_K$. -/
theorem realQuadratic_covolume_euclideanUnitLattice [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
      Real.sqrt 2 * NumberField.Units.regulator K := by
  rw [TauCeti.covolume_euclideanUnitLattice, realQuadratic_units_rank_eq_one hdeg]
  norm_num

/-- For a real quadratic field $K$, the full unit lattice covolume with respect to
`TauCeti.fullLogEuclideanVolume` equals $\sqrt{2} \cdot R_K$. -/
theorem realQuadratic_covolume_fullUnitLattice_fullLogEuclideanVolume
    [NumberField.IsTotallyReal K] (hdeg : Module.finrank ℚ K = 2) :
    ZLattice.covolume (TauCeti.fullUnitLattice K) (TauCeti.fullLogEuclideanVolume K) =
      Real.sqrt 2 * NumberField.Units.regulator K := by
  rw [TauCeti.covolume_fullUnitLattice_fullLogEuclideanVolume,
    realQuadratic_units_rank_eq_one hdeg]
  norm_num

/-- A generator modulo torsion in a real quadratic field determines the regulator at any infinite
place via $R_K = |\log w(\varepsilon)|$. -/
theorem realQuadratic_regulator_eq_absLogUnit [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (w : InfinitePlace K) :
    NumberField.Units.regulator K = |Real.log (w (ε : K))| := by
  rw [TauCeti.NumberField.Units.regulator_eq_mult_abs_log_of_rank_eq_one
    (realQuadratic_units_rank_eq_one hdeg) ε hε w,
    IsTotallyReal.mult_eq w, Nat.cast_one, one_mul]

/-- In a real quadratic field $K$, the regulator equals $\log w(\varepsilon)$ for any fundamental
unit $\varepsilon$ with $1 < w(\varepsilon)$. -/
theorem realQuadratic_regulator_eq_logFundUnit [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (w : InfinitePlace K) (hw : 1 < w (ε : K)) :
    NumberField.Units.regulator K = Real.log (w (ε : K)) := by
  rw [TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one
    (realQuadratic_units_rank_eq_one hdeg) ε hε w hw,
    IsTotallyReal.mult_eq w, Nat.cast_one, one_mul]

/-- The Euclidean unit lattice covolume of a real quadratic field equals
$\sqrt{2} \log w(\varepsilon)$ for a fundamental unit $\varepsilon$ with $1 < w(\varepsilon)$. -/
theorem realQuadratic_covolume_euclideanUnitLattice_eq_sqrt_two_mul_logFundUnit
    [NumberField.IsTotallyReal K] (hdeg : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (w : InfinitePlace K) (hw : 1 < w (ε : K)) :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) = Real.sqrt 2 * Real.log (w (ε : K)) := by
  rw [realQuadratic_covolume_euclideanUnitLattice hdeg,
    realQuadratic_regulator_eq_logFundUnit hdeg ε hε w hw]

/-- In a real quadratic field, the relative logarithmic height of any unit equals
$|\log w(u)|$ at every infinite place $w$. -/
theorem realQuadratic_logHeight₁_unit_eq_abs_log [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    Height.logHeight₁ (u : K) = |Real.log (w (u : K))| := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 2 :=
    realQuadratic_card_infinitePlace_eq_two hdeg
  have : Nontrivial (InfinitePlace K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w', hne⟩ := exists_ne w
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {w', w} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])).symm
  have hprod := NumberField.Units.sum_mult_mul_log u
  rw [huniv, Finset.sum_pair hne] at hprod
  simp only [IsTotallyReal.mult_eq, Nat.cast_one, one_mul] at hprod
  have hlog : Real.log (w' (u : K)) = -Real.log (w (u : K)) := by linarith
  have hsum := TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_mult_mul_abs_log u
  rw [huniv, Finset.sum_pair hne] at hsum
  simp only [IsTotallyReal.mult_eq, Nat.cast_one, one_mul, hlog, abs_neg] at hsum
  linarith

/-- For a fundamental unit $\varepsilon$ in a real quadratic field,
`Height.logHeight₁ (ε : K)` equals the regulator $R_K$. -/
theorem realQuadratic_logHeight₁_eq_regulator [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤) :
    Height.logHeight₁ (ε : K) = NumberField.Units.regulator K := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [realQuadratic_logHeight₁_unit_eq_abs_log hdeg ε w,
    realQuadratic_regulator_eq_absLogUnit hdeg ε hε w]

/-- For a fundamental unit $\varepsilon$ in a real quadratic field, the absolute logarithmic
height `NumberField.absLogHeight₁ (ε : K)` equals $R_K / 2$. -/
theorem realQuadratic_absLogHeight₁_eq_regulator_div_two [NumberField.IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤) :
    NumberField.absLogHeight₁ (ε : K) = NumberField.Units.regulator K / 2 := by
  rw [NumberField.absLogHeight₁_eq_div, hdeg, Nat.cast_ofNat,
    realQuadratic_logHeight₁_eq_regulator hdeg ε hε]

/-- The Euclidean unit lattice covolume of a real quadratic field equals
$2 \sqrt{2} \cdot h(\varepsilon)$ for any fundamental unit $\varepsilon$. -/
theorem realQuadratic_covolume_eq_two_mul_sqrt_two_mul_absLogHeight₁
    [NumberField.IsTotallyReal K] (hdeg : Module.finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤) :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
      2 * Real.sqrt 2 * NumberField.absLogHeight₁ (ε : K) := by
  rw [realQuadratic_covolume_euclideanUnitLattice hdeg,
    realQuadratic_absLogHeight₁_eq_regulator_div_two hdeg ε hε]
  ring

end RealQuadraticRegulator

/-! ### Part 2: Signed Pell Polynomials, Dickson Polynomials, and Chebyshev Identities -/

section SignedPellDicksonChebyshev

/-- The signed Pell polynomial $P_k^1(X)$ with parameter $\varepsilon = 1$ equals the
Chebyshev polynomial of the first kind $T_k(X)$. -/
@[simp]
theorem signedPellPoly_one_eq_chebyshev_T {R : Type*} [CommRing R] :
    ∀ k : ℕ, Pell.signedPellPoly (1 : R) k = Chebyshev.T R k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [Pell.signedPellPoly_add_two, signedPellPoly_one_eq_chebyshev_T (k + 1),
      signedPellPoly_one_eq_chebyshev_T k, C_1, one_mul]
    rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; rfl,
      show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl,
      Chebyshev.T_add_two]

private lemma dickson_one_one_eq_chebyshev_C {R : Type*} [CommRing R] (k : ℕ) :
    dickson 1 (1 : R) k = Chebyshev.C R k :=
  Polynomial.dickson_one_one_eq_chebyshev_C R k

private lemma dickson_one_one_comp_two_mul_X {R : Type*} [CommRing R] (k : ℕ) :
    (dickson 1 (1 : R) k).comp (2 * X) = 2 * Chebyshev.T R k := by
  rw [dickson_one_one_eq_chebyshev_C, Chebyshev.C_comp_two_mul_X]

/-- Exact unification of `Pell.signedPellPoly (1 : R) k`, `Polynomial.dickson 1 (1 : R) k`,
`Polynomial.Chebyshev.T R k`, and `Polynomial.Chebyshev.C R k`. -/
theorem signedPellPoly_dicksonChebyshev_identity {R : Type*} [CommRing R] (k : ℕ) :
    Pell.signedPellPoly (1 : R) k = Chebyshev.T R k ∧
      (dickson 1 (1 : R) k).comp (2 * X) = 2 * Chebyshev.T R k ∧
      dickson 1 (1 : R) k = Chebyshev.C R k :=
  ⟨signedPellPoly_one_eq_chebyshev_T k, dickson_one_one_comp_two_mul_X k,
    dickson_one_one_eq_chebyshev_C k⟩

/-- General-sign Dickson binomial expansion for `2 * Pell.signedPellPoly ε k`. -/
theorem signedPellPoly_two_mul_eq_sum_dicksonBinomCoeff {R : Type*} [CommRing R] (ε : R)
    (k : ℕ) :
    2 * Pell.signedPellPoly ε k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        C ((Pell.dicksonBinomCoeff k i : R) * (-ε) ^ i) * (2 * X) ^ (k - 2 * i) := by
  rw [Pell.two_mul_signedPellPoly_eq_dickson_comp, Pell.dickson_one_eq_sum_dicksonBinomCoeff,
    sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp]

private lemma signedPellPoly_prod_to_sum_aux {R : Type*} [CommRing R] (ε : R) :
    ∀ n d : ℕ,
      2 * Pell.signedPellPoly ε (d + n) * Pell.signedPellPoly ε n =
        Pell.signedPellPoly ε (d + 2 * n) + C (ε ^ n) * Pell.signedPellPoly ε d := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro d
    simp [two_mul]
  | one =>
    intro d
    rw [show d + 1 + 1 = d + 2 by omega, show d + 2 * 1 = d + 2 by omega]
    have hrec := Pell.signedPellPoly_add_two ε d
    simp only [Pell.signedPellPoly_one, pow_one]
    linear_combination -hrec
  | more n ih0 ih1 =>
    intro d
    have h1 := ih1 (d + 1)
    have h2 := ih0 (d + 2)
    have hrec_n : Pell.signedPellPoly ε (n + 2) =
        2 * X * Pell.signedPellPoly ε (n + 1) - C ε * Pell.signedPellPoly ε n :=
      Pell.signedPellPoly_add_two ε n
    have hrec_dn : Pell.signedPellPoly ε (d + 2 * n + 4) =
        2 * X * Pell.signedPellPoly ε (d + 2 * n + 3) -
          C ε * Pell.signedPellPoly ε (d + 2 * n + 2) :=
      Pell.signedPellPoly_add_two ε (d + 2 * n + 2)
    have hrec_d : Pell.signedPellPoly ε (d + 2) =
        2 * X * Pell.signedPellPoly ε (d + 1) - C ε * Pell.signedPellPoly ε d :=
      Pell.signedPellPoly_add_two ε d
    have hid1 : d + (n + 2) = (d + 1) + (n + 1) := by omega
    have hid2 : d + (n + 2) = (d + 2) + n := by omega
    rw [show d + 1 + 2 * (n + 1) = d + 2 * n + 3 by omega] at h1
    rw [show d + 2 + 2 * n = d + 2 * n + 2 by omega] at h2
    rw [show d + 2 * (n + 2) = d + 2 * n + 4 by omega]
    have hmul : 2 * Pell.signedPellPoly ε (d + (n + 2)) * Pell.signedPellPoly ε (n + 2) =
        2 * X * (2 * Pell.signedPellPoly ε ((d + 1) + (n + 1)) * Pell.signedPellPoly ε (n + 1)) -
          C ε * (2 * Pell.signedPellPoly ε ((d + 2) + n) * Pell.signedPellPoly ε n) := by
      rw [← hid1, ← hid2, hrec_n]
      ring
    rw [hmul, h1, h2, hrec_dn]
    have hC1 : C ε * C (ε ^ n) = C (ε ^ (n + 1)) := by rw [← C_mul, ← pow_succ']
    have hC2 : C ε * C (ε ^ (n + 1)) = C (ε ^ (n + 2)) := by rw [← C_mul, ← pow_succ']
    rw [hrec_d, ← hC2, ← hC1]
    ring

/-- Product-to-sum identity for general-sign `Pell.signedPellPoly` when $n \le m$. -/
theorem signedPellPoly_prod_to_sum {R : Type*} [CommRing R] (ε : R) {m n : ℕ} (hnm : n ≤ m) :
    2 * Pell.signedPellPoly ε m * Pell.signedPellPoly ε n =
      Pell.signedPellPoly ε (m + n) + C (ε ^ n) * Pell.signedPellPoly ε (m - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm n d, Nat.add_sub_cancel, show d + n + n = d + 2 * n by omega]
  exact signedPellPoly_prod_to_sum_aux ε n d

/-- Composition / multiplicative-index law
$P_{m n}^\varepsilon(X) = P_m^{\varepsilon^n}(P_n^\varepsilon(X))$. -/
theorem signedPellPoly_mul_comp {R : Type*} [CommRing R] (ε : R) :
    ∀ m n : ℕ, Pell.signedPellPoly ε (m * n) =
      (Pell.signedPellPoly (ε ^ n) m).comp (Pell.signedPellPoly ε n)
  | 0, n => by simp
  | 1, n => by simp
  | m + 2, n => by
    have hprod := signedPellPoly_prod_to_sum ε (show n ≤ (m + 1) * n by nlinarith)
    have hsum : (m + 1) * n + n = (m + 2) * n := by ring
    have hsub : (m + 1) * n - n = m * n := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    rw [hsum, hsub] at hprod
    rw [Pell.signedPellPoly_add_two]
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp, C_comp,
      ← signedPellPoly_mul_comp ε (m + 1) n, ← signedPellPoly_mul_comp ε m n]
    linear_combination -hprod

private lemma dickson_one_prod_to_sum_aux {R : Type*} [CommRing R] (ε : R) :
    ∀ n d : ℕ,
      dickson 1 ε (d + n) * dickson 1 ε n =
        dickson 1 ε (d + 2 * n) + C (ε ^ n) * dickson 1 ε d := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro d
    simp only [add_zero, dickson_zero, pow_zero, C_1, one_mul, mul_zero]
    norm_num
    ring
  | one =>
    intro d
    rw [show d + 1 + 1 = d + 2 by omega, show d + 2 * 1 = d + 2 by omega]
    have hrec := dickson_add_two 1 ε d
    simp only [dickson_one, pow_one]
    linear_combination -hrec
  | more n ih0 ih1 =>
    intro d
    have h1 := ih1 (d + 1)
    have h2 := ih0 (d + 2)
    have hrec_n : dickson 1 ε (n + 2) =
        X * dickson 1 ε (n + 1) - C ε * dickson 1 ε n := dickson_add_two 1 ε n
    have hrec_dn : dickson 1 ε (d + 2 * n + 4) =
        X * dickson 1 ε (d + 2 * n + 3) - C ε * dickson 1 ε (d + 2 * n + 2) :=
      dickson_add_two 1 ε (d + 2 * n + 2)
    have hrec_d : dickson 1 ε (d + 2) =
        X * dickson 1 ε (d + 1) - C ε * dickson 1 ε d := dickson_add_two 1 ε d
    rw [show d + 1 + 2 * (n + 1) = d + 2 * n + 3 by omega] at h1
    rw [show d + 2 + 2 * n = d + 2 * n + 2 by omega] at h2
    rw [show d + 2 * (n + 2) = d + 2 * n + 4 by omega]
    have hmul : dickson 1 ε (d + (n + 2)) * dickson 1 ε (n + 2) =
        X * (dickson 1 ε ((d + 1) + (n + 1)) * dickson 1 ε (n + 1)) -
          C ε * (dickson 1 ε ((d + 2) + n) * dickson 1 ε n) := by
      rw [show d + (n + 2) = (d + 1) + (n + 1) by omega,
        show (d + 1) + (n + 1) = (d + 2) + n by omega, hrec_n]
      ring
    rw [hmul, h1, h2, hrec_dn]
    have hC1 : C ε * C (ε ^ n) = C (ε ^ (n + 1)) := by rw [← C_mul, ← pow_succ']
    have hC2 : C ε * C (ε ^ (n + 1)) = C (ε ^ (n + 2)) := by rw [← C_mul, ← pow_succ']
    rw [hrec_d, ← hC2, ← hC1]
    ring

/-- Product-to-sum identity for general-parameter Dickson polynomials of the first kind. -/
theorem dickson_one_prod_to_sum {R : Type*} [CommRing R] (ε : R) {m n : ℕ} (hnm : n ≤ m) :
    dickson 1 ε m * dickson 1 ε n =
      dickson 1 ε (m + n) + C (ε ^ n) * dickson 1 ε (m - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm n d, Nat.add_sub_cancel, show d + n + n = d + 2 * n by omega]
  exact dickson_one_prod_to_sum_aux ε n d

/-- Composition / multiplicative-index law for general-parameter Dickson polynomials
$D_{m n}(X, \varepsilon) = D_m(D_n(X, \varepsilon), \varepsilon^n)$. -/
theorem dickson_one_mul_comp {R : Type*} [CommRing R] (ε : R) :
    ∀ m n : ℕ, dickson 1 ε (m * n) = (dickson 1 (ε ^ n) m).comp (dickson 1 ε n)
  | 0, n => by simp [dickson_zero]
  | 1, n => by simp
  | m + 2, n => by
    have hprod := dickson_one_prod_to_sum ε (show n ≤ (m + 1) * n by nlinarith)
    have hsum : (m + 1) * n + n = (m + 2) * n := by ring
    have hsub : (m + 1) * n - n = m * n := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    rw [hsum, hsub] at hprod
    rw [dickson_add_two]
    simp only [sub_comp, mul_comp, X_comp, C_comp,
      ← dickson_one_mul_comp ε (m + 1) n, ← dickson_one_mul_comp ε m n]
    linear_combination -hprod

/-- Cleared-denominator Binet evaluation identity for `Pell.signedPellPoly` in any commutative
ring: if $x y = \varepsilon$ and $2 z = x + y$, then $2 P_k^\varepsilon(z) = x^k + y^k$. -/
theorem signedPellPoly_two_mul_eval_of_mul_eq {R : Type*} [CommRing R] {ε x y z : R}
    (hxy : x * y = ε) (hz : 2 * z = x + y) (k : ℕ) :
    2 * (Pell.signedPellPoly ε k).eval z = x ^ k + y ^ k := by
  have h1 : (2 * Pell.signedPellPoly ε k).eval z = 2 * (Pell.signedPellPoly ε k).eval z := by
    simp
  rw [← h1, Pell.two_mul_signedPellPoly_eq_dickson_comp, eval_comp]
  simp only [eval_mul, eval_ofNat, eval_X, hz]
  exact dickson_one_eval_add hxy k

/-- Binet evaluation identity for `Pell.signedPellPoly` over any field with `2 ≠ 0`:
$2 P_k^\varepsilon((u + \varepsilon u^{-1})/2) = u^k + (\varepsilon u^{-1})^k$ for $u \ne 0$. -/
theorem signedPellPoly_eval_half_add_inv {F : Type*} [Field F] [NeZero (2 : F)] {ε u : F}
    (hu : u ≠ 0) (k : ℕ) :
    2 * (Pell.signedPellPoly ε k).eval ((u + ε * u⁻¹) / 2) = u ^ k + (ε * u⁻¹) ^ k :=
  signedPellPoly_two_mul_eval_of_mul_eq
    (by rw [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ hu, one_mul])
    (mul_div_cancel₀ _ (NeZero.ne 2)) k

/-- Binet evaluation identity for `Polynomial.dickson 1 ε k` over any field:
$D_k(u + \varepsilon u^{-1}, \varepsilon) = u^k + (\varepsilon u^{-1})^k$ for $u \ne 0$. -/
theorem dickson_one_eval_add_inv {F : Type*} [Field F] {ε u : F} (hu : u ≠ 0) (k : ℕ) :
    (dickson 1 ε k).eval (u + ε * u⁻¹) = u ^ k + (ε * u⁻¹) ^ k :=
  dickson_one_eval_add (by rw [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]) k

end SignedPellDicksonChebyshev

/-! ### Part 3: Pell-4 Unit Sequences, Power Laws, and Linear Height Growth -/

section PellFourSequencesAndHeights

/-- Real algebraic number $\frac{m + n \sqrt{d}}{2}$ attached to a Pell-4 pair $(m, n)$. -/
noncomputable def pellFourUnit (d m n : ℕ) : ℝ :=
  ((m : ℝ) + (n : ℝ) * Real.sqrt d) / 2

/-- Definitional formula for `pellFourUnit`. -/
lemma pellFourUnit_def (d m n : ℕ) :
    pellFourUnit d m n = ((m : ℝ) + (n : ℝ) * Real.sqrt d) / 2 := by rfl

/-- At $d = 5, m = 1, n = 1$, `pellFourUnit 5 1 1` equals `Real.goldenRatio`. -/
@[simp]
lemma pellFourUnit_five_one_one : pellFourUnit 5 1 1 = Real.goldenRatio := by
  rw [pellFourUnit_def, Real.goldenRatio]
  push_cast
  ring

/-- The $k$-th $m$-coordinate sequence $M_k(m)$ generating powers of a $+4$ Pell unit. -/
def pellFourPowM (m : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => m
  | k + 2 => m * pellFourPowM m (k + 1) - pellFourPowM m k

/-- Definitional formula for `pellFourPowM`. -/
lemma pellFourPowM_def (m k : ℕ) :
    pellFourPowM m k =
      match k with
      | 0 => 2
      | 1 => m
      | k + 2 => m * pellFourPowM m (k + 1) - pellFourPowM m k := by
  rcases k with _ | _ | k <;> rfl

/-- Base value $M_0(m) = 2$. -/
@[simp]
lemma pellFourPowM_zero (m : ℕ) : pellFourPowM m 0 = 2 := by rfl

/-- Base value $M_1(m) = m$. -/
@[simp]
lemma pellFourPowM_one (m : ℕ) : pellFourPowM m 1 = m := by rfl

/-- Three-term recurrence for `pellFourPowM`. -/
lemma pellFourPowM_add_two (m k : ℕ) :
    pellFourPowM m (k + 2) = m * pellFourPowM m (k + 1) - pellFourPowM m k := by rfl

/-- The $k$-th $n$-coordinate sequence $N_k(m, n)$ generating powers of a $+4$ Pell unit. -/
def pellFourPowN (m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => n
  | k + 2 => m * pellFourPowN m n (k + 1) - pellFourPowN m n k

/-- Definitional formula for `pellFourPowN`. -/
lemma pellFourPowN_def (m n k : ℕ) :
    pellFourPowN m n k =
      match k with
      | 0 => 0
      | 1 => n
      | k + 2 => m * pellFourPowN m n (k + 1) - pellFourPowN m n k := by
  rcases k with _ | _ | k <;> rfl

/-- Base value $N_0(m, n) = 0$. -/
@[simp]
lemma pellFourPowN_zero (m n : ℕ) : pellFourPowN m n 0 = 0 := by rfl

/-- Base value $N_1(m, n) = n$. -/
@[simp]
lemma pellFourPowN_one (m n : ℕ) : pellFourPowN m n 1 = n := by rfl

/-- Three-term recurrence for `pellFourPowN`. -/
lemma pellFourPowN_add_two (m n k : ℕ) :
    pellFourPowN m n (k + 2) = m * pellFourPowN m n (k + 1) - pellFourPowN m n k := by rfl

private lemma pellFourPowM_mono_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 2 ≤ pellFourPowM m k ∧ pellFourPowM m k ≤ pellFourPowM m (k + 1)
  | 0 => ⟨le_rfl, hm⟩
  | k + 1 => by
    have ih := pellFourPowM_mono_of_two_le hm k
    have hrec : pellFourPowM m (k + 2) = m * pellFourPowM m (k + 1) - pellFourPowM m k := rfl
    have hle : pellFourPowM m k ≤ m * pellFourPowM m (k + 1) :=
      ih.2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h2 : 2 * pellFourPowM m (k + 1) ≤ m * pellFourPowM m (k + 1) :=
      Nat.mul_le_mul_right _ hm
    refine ⟨by omega, ?_⟩
    rw [hrec]
    omega

private lemma pellFourPowN_mono_of_two_le {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∀ k : ℕ, pellFourPowN m n k ≤ pellFourPowN m n (k + 1)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := pellFourPowN_mono_of_two_le hm n k
    have hrec : pellFourPowN m n (k + 2) =
        m * pellFourPowN m n (k + 1) - pellFourPowN m n k := rfl
    have h2 : 2 * pellFourPowN m n (k + 1) ≤ m * pellFourPowN m n (k + 1) :=
      Nat.mul_le_mul_right _ hm
    rw [hrec]
    omega

private lemma pellFourPowN_ge_of_two_le {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → n ≤ pellFourPowN m n k
  | 0, hk => by omega
  | 1, _ => le_rfl
  | k + 2, _ =>
    (pellFourPowN_ge_of_two_le hm n (by omega : 1 ≤ k + 1)).trans
      (pellFourPowN_mono_of_two_le hm n (k + 1))

private lemma two_le_m_of_isPosPellFourSol {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n) :
    2 ≤ m := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith [h.2.2, Nat.zero_le (d * n ^ 2)]
  nlinarith

/-- For $m \ge 2$, `(pellFourPowM m k : ℝ)` equals `(Polynomial.dickson 1 (1 : ℝ) k).eval m`. -/
theorem pellFourPowM_cast_eq_dickson {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, (pellFourPowM m k : ℝ) = (dickson 1 (1 : ℝ) k).eval (m : ℝ)
  | 0 => by simp; norm_num
  | 1 => by simp
  | k + 2 => by
    have hle : pellFourPowM m k ≤ m * pellFourPowM m (k + 1) :=
      (pellFourPowM_mono_of_two_le hm k).2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hnat := pellFourPowM_add_two m k
    have hcast : (pellFourPowM m (k + 2) : ℝ) =
        (m : ℝ) * (pellFourPowM m (k + 1) : ℝ) - (pellFourPowM m k : ℝ) := by
      rw [hnat, Nat.cast_sub hle, Nat.cast_mul]
    rw [hcast, pellFourPowM_cast_eq_dickson hm (k + 1), pellFourPowM_cast_eq_dickson hm k,
      dickson_add_two]
    simp

/-- For $m \ge 2$, `(pellFourPowM m k : ℝ)` equals `2 * (Pell.signedPellPoly 1 k).eval (m / 2)`. -/
theorem pellFourPowM_cast_eq_two_mul_signedPellPoly {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (pellFourPowM m k : ℝ) = 2 * (Pell.signedPellPoly (1 : ℝ) k).eval ((m : ℝ) / 2) := by
  rw [pellFourPowM_cast_eq_dickson hm]
  have h : (2 * Pell.signedPellPoly (1 : ℝ) k).eval ((m : ℝ) / 2) =
      2 * (Pell.signedPellPoly (1 : ℝ) k).eval ((m : ℝ) / 2) := by simp
  rw [← h, Pell.two_mul_signedPellPoly_eq_dickson_comp, eval_comp]
  simp [mul_div_cancel₀]

/-- For $m \ge 2$, `(pellFourPowN m n (k + 1) : ℝ)` equals
`n * (Polynomial.dickson 2 (1 : ℝ) k).eval m`. -/
theorem pellFourPowN_succ_cast_eq_dickson {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∀ k : ℕ, (pellFourPowN m n (k + 1) : ℝ) = (n : ℝ) * (dickson 2 (1 : ℝ) k).eval (m : ℝ)
  | 0 => by simp; norm_num
  | 1 => by
    rw [pellFourPowN_add_two, pellFourPowN_one, pellFourPowN_zero, Nat.sub_zero, Nat.cast_mul,
      mul_comm]
    simp
  | k + 2 => by
    have hle : pellFourPowN m n (k + 1) ≤ m * pellFourPowN m n (k + 2) :=
      (pellFourPowN_mono_of_two_le hm n (k + 1)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hnat := pellFourPowN_add_two m n (k + 1)
    have hcast : (pellFourPowN m n (k + 3) : ℝ) =
        (m : ℝ) * (pellFourPowN m n (k + 2) : ℝ) - (pellFourPowN m n (k + 1) : ℝ) := by
      rw [hnat, Nat.cast_sub hle, Nat.cast_mul]
    rw [show k + 2 + 1 = k + 3 by omega, hcast, pellFourPowN_succ_cast_eq_dickson hm n (k + 1),
      pellFourPowN_succ_cast_eq_dickson hm n k, dickson_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C, one_mul]
    ring

/-- Dickson and signed-Pell polynomial expression of `pellFourPowM` for any $+4$ Pell
solution. -/
theorem posPellFourSol_pellFourPowM_eq_dickson {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n)
    (k : ℕ) :
    (pellFourPowM m k : ℝ) = (dickson 1 (1 : ℝ) k).eval (m : ℝ) ∧
      (dickson 1 (1 : ℝ) k).eval (m : ℝ) =
        2 * (Pell.signedPellPoly (1 : ℝ) k).eval ((m : ℝ) / 2) := by
  have hm := two_le_m_of_isPosPellFourSol h
  refine ⟨pellFourPowM_cast_eq_dickson hm k, ?_⟩
  rw [← pellFourPowM_cast_eq_dickson hm k, pellFourPowM_cast_eq_two_mul_signedPellPoly hm k]

private lemma pellFourUnit_conj_prod {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n) :
    pellFourUnit d m n * (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) = 1 := by
  rw [pellFourUnit_def]
  have hm2 : (m : ℝ) ^ 2 = (d : ℝ) * (n : ℝ) ^ 2 + 4 := by exact_mod_cast h.2.2
  have hsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  nlinarith

private lemma pellFourPowM_and_N_real_binet {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n)
    (k : ℕ) :
    (pellFourPowM m k : ℝ) =
        pellFourUnit d m n ^ k + (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k ∧
      (pellFourPowN m n k : ℝ) * Real.sqrt d =
        pellFourUnit d m n ^ k - (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k := by
  have hm := two_le_m_of_isPosPellFourSol h
  have hprod := pellFourUnit_conj_prod h
  have hsum : pellFourUnit d m n + (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) = m := by
    rw [pellFourUnit_def]; ring
  have hdiff : pellFourUnit d m n - (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) =
      (n : ℝ) * Real.sqrt d := by
    rw [pellFourUnit_def]; ring
  constructor
  · rw [pellFourPowM_cast_eq_dickson hm k]
    conv_lhs => rw [← hsum]
    exact dickson_one_eval_add hprod k
  · rcases k with _ | k
    · simp
    · have h2 := dickson_two_eval_add_mul_sub hprod k
      rw [hsum, hdiff] at h2
      rw [pellFourPowN_succ_cast_eq_dickson hm n k]
      linear_combination h2

/-- The unit associated with `(pellFourPowM m k, pellFourPowN m n k)` equals
`(pellFourUnit d m n) ^ k`. -/
theorem posPellFourSol_pellFourUnit_pow {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n) (k : ℕ) :
    pellFourUnit d (pellFourPowM m k) (pellFourPowN m n k) = pellFourUnit d m n ^ k := by
  obtain ⟨hM, hN⟩ := pellFourPowM_and_N_real_binet h k
  rw [pellFourUnit_def, hM, hN]
  ring

/-- For every $k \ge 1$ and positive $+4$ Pell solution $(m, n)$, the sequence
`(pellFourPowM m k, pellFourPowN m n k)` is again a positive $+4$ Pell solution. -/
theorem posPellFourSol_isPosPellFourSol_pow {d m n k : ℕ} (h : Pell.IsPosPellFourSol d m n)
    (hk : 1 ≤ k) : Pell.IsPosPellFourSol d (pellFourPowM m k) (pellFourPowN m n k) := by
  have hm := two_le_m_of_isPosPellFourSol h
  have hM1 : 1 ≤ pellFourPowM m k := le_trans (by omega) (pellFourPowM_mono_of_two_le hm k).1
  have hN1 : 1 ≤ pellFourPowN m n k := h.2.1.trans (pellFourPowN_ge_of_two_le hm n hk)
  obtain ⟨hM, hN⟩ := pellFourPowM_and_N_real_binet h k
  have hprod := pellFourUnit_conj_prod h
  have hreal : (pellFourPowM m k : ℝ) ^ 2 = (d : ℝ) * (pellFourPowN m n k : ℝ) ^ 2 + 4 := by
    have hsq : ((pellFourPowM m k : ℝ) + (pellFourPowN m n k : ℝ) * Real.sqrt d) *
        ((pellFourPowM m k : ℝ) - (pellFourPowN m n k : ℝ) * Real.sqrt d) = 4 := by
      rw [hM, hN]
      calc (pellFourUnit d m n ^ k + (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k +
              (pellFourUnit d m n ^ k - (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k)) *
            (pellFourUnit d m n ^ k + (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k -
              (pellFourUnit d m n ^ k - (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k))
          = 4 * (pellFourUnit d m n ^ k * (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) ^ k) := by ring
        _ = 4 * (pellFourUnit d m n * (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2)) ^ k := by
            rw [← mul_pow]
        _ = 4 := by rw [hprod, one_pow, mul_one]
    have hdsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    nlinarith
  exact ⟨hM1, hN1, by exact_mod_cast hreal⟩

private lemma two_le_of_not_isSquare_nat {d : ℕ} (hd : ¬ IsSquare d) : 2 ≤ d := by
  by_contra! hlt
  interval_cases d <;> [exact hd ⟨0, by ring⟩; exact hd ⟨1, by ring⟩]

/-- Any positive $+4$ Pell solution for nonsquare $d$ gives `1 < pellFourUnit d m n`. -/
theorem posPellFourSol_one_lt_pellFourUnit {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n)
    (hd : ¬ IsSquare d) : 1 < pellFourUnit d m n := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast two_le_of_not_isSquare_nat hd
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.2.1
  have hsqrt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [pellFourUnit_def]
  linarith [le_mul_of_one_le_left (Real.sqrt_nonneg d) hn]

/-- Any positive $\pm 4$ Pell solution for nonsquare $d$ gives `1 < pellFourUnit d m n`. -/
theorem pellFour_one_lt_pellFourUnit {d m n : ℕ} (h : Pell.IsPellFourSol d m n)
    (hd : ¬ IsSquare d) : 1 < pellFourUnit d m n := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast two_le_of_not_isSquare_nat hd
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le_left
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.one_le_right
  have hsqrt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [pellFourUnit_def]
  linarith [le_mul_of_one_le_left (Real.sqrt_nonneg d) hn]

/-- For nonsquare $d$ and $n \ge 1$, `pellFourUnit d m n` is irrational. -/
theorem pellFour_irrational_pellFourUnit {d m n : ℕ} (hn : 1 ≤ n) (hd : ¬ IsSquare d) :
    Irrational (pellFourUnit d m n) := by
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hd
  have hrew : pellFourUnit d m n =
      (((m : ℚ) / 2 : ℚ) : ℝ) + ((n : ℚ) / 2 : ℚ) * Real.sqrt d := by
    rw [pellFourUnit_def]
    push_cast
    ring
  rw [hrew]
  have hn0 : ((n : ℚ) / 2 : ℚ) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hn
    positivity
  exact (hirr.ratCast_mul hn0).ratCast_add ((m : ℚ) / 2)

/-- For any positive $\pm 4$ Pell solution for nonsquare $d$, the absolute logarithmic Weil height
of `pellFourUnit d m n` equals $\frac{1}{2} \log \mathrm{pellFourUnit}(d, m, n)$. -/
theorem pellFour_absLogHeight₁_pellFourUnit {d m n : ℕ} (h : Pell.IsPellFourSol d m n)
    (hd : ¬ IsSquare d) :
    NumberField.absLogHeight₁ (pellFourUnit d m n) = Real.log (pellFourUnit d m n) / 2 := by
  have h1 := pellFour_one_lt_pellFourUnit h hd
  have hirr := pellFour_irrational_pellFourUnit (m := m) h.one_le_right hd
  have hdsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  rcases h with hpos | hneg
  · have hm2 : (m : ℝ) ^ 2 = (d : ℝ) * (n : ℝ) ^ 2 + 4 := by exact_mod_cast hpos.2.2
    have hpoly : pellFourUnit d m n ^ 2 - ((m : ℤ) : ℝ) * pellFourUnit d m n + ((1 : ℤ) : ℝ) =
        0 := by
      rw [pellFourUnit_def]
      push_cast
      nlinarith
    exact Pell.absLogHeight₁_of_quadratic_unit h1 (Or.inl rfl) hpoly hirr
  · have hm2 : (m : ℝ) ^ 2 + 4 = (d : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hneg.2.2
    have hpoly : pellFourUnit d m n ^ 2 - ((m : ℤ) : ℝ) * pellFourUnit d m n + ((-1 : ℤ) : ℝ) =
        0 := by
      rw [pellFourUnit_def]
      push_cast
      nlinarith
    exact Pell.absLogHeight₁_of_quadratic_unit h1 (Or.inr rfl) hpoly hirr

/-- Exact linear growth of the absolute logarithmic Weil height along powers of any positive $+4$
Pell unit. -/
theorem posPellFourSol_logHeight_linearGrowth {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n)
    (hd : ¬ IsSquare d) (k : ℕ) :
    NumberField.absLogHeight₁ (pellFourUnit d m n ^ k) =
        (k : ℝ) * NumberField.absLogHeight₁ (pellFourUnit d m n) ∧
      NumberField.absLogHeight₁ (pellFourUnit d m n ^ k) =
        (k : ℝ) * (Real.log (pellFourUnit d m n) / 2) := by
  have hpow : NumberField.absLogHeight₁ (pellFourUnit d m n ^ k) =
      (k : ℝ) * NumberField.absLogHeight₁ (pellFourUnit d m n) :=
    NumberField.absLogHeight₁_pow (pellFourUnit d m n) k
  refine ⟨hpow, ?_⟩
  rw [hpow, pellFour_absLogHeight₁_pellFourUnit h.isPellFourSol hd]

/-- Companion linear Weil height growth for `(pellFourPowM m k, pellFourPowN m n k)`. -/
theorem posPellFourSol_logHeight_powMN {d m n : ℕ} (h : Pell.IsPosPellFourSol d m n)
    (hd : ¬ IsSquare d) (k : ℕ) :
    NumberField.absLogHeight₁ (pellFourUnit d (pellFourPowM m k) (pellFourPowN m n k)) =
        (k : ℝ) * NumberField.absLogHeight₁ (pellFourUnit d m n) ∧
      NumberField.absLogHeight₁ (pellFourUnit d (pellFourPowM m k) (pellFourPowN m n k)) =
        (k : ℝ) * (Real.log (pellFourUnit d m n) / 2) := by
  rw [posPellFourSol_pellFourUnit_pow h k]
  exact posPellFourSol_logHeight_linearGrowth h hd k

/-- Companion linear Weil height growth along powers of `Pell.fundUnit d`. -/
theorem posPellFourSol_fundUnit_logHeight_linearGrowth {d : ℤ} (hd : 2 ≤ d)
    (hsq : ¬ IsSquare d) (k : ℕ) :
    NumberField.absLogHeight₁ (Pell.fundUnit d ^ k) =
        (k : ℝ) * NumberField.absLogHeight₁ (Pell.fundUnit d) ∧
      NumberField.absLogHeight₁ (Pell.fundUnit d ^ k) =
        (k : ℝ) * (Real.log (Pell.fundUnit d) / 2) := by
  have hpow : NumberField.absLogHeight₁ (Pell.fundUnit d ^ k) =
      (k : ℝ) * NumberField.absLogHeight₁ (Pell.fundUnit d) :=
    NumberField.absLogHeight₁_pow (Pell.fundUnit d) k
  refine ⟨hpow, ?_⟩
  rw [hpow, Pell.absLogHeight₁_fundUnit hd hsq]

end PellFourSequencesAndHeights

/-! ### Part 4: Real Quadratic Unit ↔ Pell-4 Bridge and $\mathbb{Q}(\sqrt{5})$ Worked Bridge -/

section PellFourFieldBridge

private lemma pellFour_real_root_eq_of_one_lt {d m n : ℕ} {s : ℤ}
    (hs : (s = 1 ∧ Pell.IsPosPellFourSol d m n) ∨ (s = -1 ∧ Pell.IsNegPellFourSol d m n))
    (hd : ¬ IsSquare d) {x : ℝ} (hx : x ^ 2 - (m : ℝ) * x + (s : ℝ) = 0) (hx1 : 1 < |x|) :
    x = pellFourUnit d m n := by
  have hsol : Pell.IsPellFourSol d m n := by
    rcases hs with ⟨_, hp⟩ | ⟨_, hn⟩
    · exact hp.isPellFourSol
    · exact hn.isPellFourSol
  have h1 : 1 < pellFourUnit d m n := pellFour_one_lt_pellFourUnit hsol hd
  have hdsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hdiff : (x - pellFourUnit d m n) *
      (x - (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2)) = 0 := by
    rw [pellFourUnit_def]
    rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
    · have hm2 : (m : ℝ) ^ 2 = (d : ℝ) * (n : ℝ) ^ 2 + 4 := by exact_mod_cast hpos.2.2
      push_cast at hx ⊢
      nlinarith
    · have hm2 : (m : ℝ) ^ 2 + 4 = (d : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hneg.2.2
      push_cast at hx ⊢
      nlinarith
  rcases mul_eq_zero.mp hdiff with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hx_eq : x = ((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2 := sub_eq_zero.mp h
    have hmul : |x| * pellFourUnit d m n = 1 := by
      rw [← abs_of_pos (lt_trans zero_lt_one h1), ← abs_mul, hx_eq, pellFourUnit_def]
      rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
      · have hm2 : (m : ℝ) ^ 2 = (d : ℝ) * (n : ℝ) ^ 2 + 4 := by exact_mod_cast hpos.2.2
        have h1' : (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) *
            (((m : ℝ) + (n : ℝ) * Real.sqrt d) / 2) = 1 := by nlinarith
        rw [h1', abs_one]
      · have hm2 : (m : ℝ) ^ 2 + 4 = (d : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hneg.2.2
        have h1' : (((m : ℝ) - (n : ℝ) * Real.sqrt d) / 2) *
            (((m : ℝ) + (n : ℝ) * Real.sqrt d) / 2) = -1 := by nlinarith
        rw [h1', abs_neg, abs_one]
    nlinarith [lt_trans zero_lt_one h1]

/-- Real-embedding bridge for a unit $\varepsilon \in \mathcal{O}_K^\times$ satisfying
$\varepsilon^2 - m \varepsilon + s = 0$ ($s \in \{1, -1\}$) associated with a Pell-4 solution
$m^2 - d n^2 = 4 s$. -/
theorem pellFour_unit_embedding_bridge {K : Type*} [Field K] [NumberField K]
    {d m n : ℕ} {s : ℤ}
    (hs : (s = 1 ∧ Pell.IsPosPellFourSol d m n) ∨ (s = -1 ∧ Pell.IsNegPellFourSol d m n))
    (hd : ¬ IsSquare d) (ε : (𝓞 K)ˣ)
    (hpoly : (ε : K) ^ 2 - (m : K) * (ε : K) + (s : K) = 0)
    (σ : K →+* ℝ) (hσ : 1 < σ (ε : K)) :
    σ (ε : K) = pellFourUnit d m n ∧
      InfinitePlace.mk (Complex.ofRealHom.comp σ) (ε : K) = pellFourUnit d m n ∧
      NumberField.absLogHeight₁ (ε : K) = Real.log (pellFourUnit d m n) / 2 := by
  have hsol : Pell.IsPellFourSol d m n := by
    rcases hs with ⟨_, hp⟩ | ⟨_, hn⟩
    · exact hp.isPellFourSol
    · exact hn.isPellFourSol
  have hxpoly : (σ (ε : K)) ^ 2 - (m : ℝ) * σ (ε : K) + (s : ℝ) = 0 := by
    have h := congrArg σ hpoly
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_intCast, map_zero] at h
    exact h
  have hσ_eq : σ (ε : K) = pellFourUnit d m n :=
    pellFour_real_root_eq_of_one_lt hs hd hxpoly (by rwa [abs_of_pos (by linarith)])
  have hw_eq : InfinitePlace.mk (Complex.ofRealHom.comp σ) (ε : K) = pellFourUnit d m n := by
    rw [InfinitePlace.apply]
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
      hσ_eq]
    exact abs_of_pos (lt_trans zero_lt_one (pellFour_one_lt_pellFourUnit hsol hd))
  have hheight : NumberField.absLogHeight₁ (ε : K) = Real.log (pellFourUnit d m n) / 2 := by
    rw [← NumberField.absLogHeight₁_map σ (ε : K), hσ_eq]
    exact pellFour_absLogHeight₁_pellFourUnit hsol hd
  exact ⟨hσ_eq, hw_eq, hheight⟩

/-- Infinite-place, height, regulator, and Euclidean covolume bridge for a fundamental unit
$\varepsilon \in \mathcal{O}_K^\times$ associated with a Pell-4 solution $m^2 - d n^2 = 4 s$. -/
theorem pellFour_fundamentalUnit_covolume_bridge {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hdeg : Module.finrank ℚ K = 2)
    {d m n : ℕ} {s : ℤ}
    (hs : (s = 1 ∧ Pell.IsPosPellFourSol d m n) ∨ (s = -1 ∧ Pell.IsNegPellFourSol d m n))
    (hd : ¬ IsSquare d) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hpoly : (ε : K) ^ 2 - (m : K) * (ε : K) + (s : K) = 0)
    (w : InfinitePlace K) (hw : 1 < w (ε : K)) :
    w (ε : K) = pellFourUnit d m n ∧
      NumberField.absLogHeight₁ (ε : K) = Real.log (pellFourUnit d m n) / 2 ∧
      NumberField.Units.regulator K = Real.log (pellFourUnit d m n) ∧
      ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
        Real.sqrt 2 * Real.log (pellFourUnit d m n) := by
  let σ : K →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have hw_abs : |σ (ε : K)| = w (ε : K) := by
    simpa [σ, Real.norm_eq_abs] using
      InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w) (ε : K)
  have hxpoly : (σ (ε : K)) ^ 2 - (m : ℝ) * σ (ε : K) + (s : ℝ) = 0 := by
    have h := congrArg σ hpoly
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_intCast, map_zero] at h
    exact h
  have hσ_eq : σ (ε : K) = pellFourUnit d m n :=
    pellFour_real_root_eq_of_one_lt hs hd hxpoly (by rwa [hw_abs])
  have hw_eq : w (ε : K) = pellFourUnit d m n := by
    rw [← hw_abs, hσ_eq]
    have hsol : Pell.IsPellFourSol d m n := by
      rcases hs with ⟨_, hp⟩ | ⟨_, hn⟩
      · exact hp.isPellFourSol
      · exact hn.isPellFourSol
    exact abs_of_pos (lt_trans zero_lt_one (pellFour_one_lt_pellFourUnit hsol hd))
  have hreg := realQuadratic_regulator_eq_logFundUnit hdeg ε hε w hw
  have hcov := realQuadratic_covolume_euclideanUnitLattice_eq_sqrt_two_mul_logFundUnit
    hdeg ε hε w hw
  have hht := realQuadratic_absLogHeight₁_eq_regulator_div_two hdeg ε hε
  rw [hw_eq] at hreg hcov
  rw [hreg] at hht
  exact ⟨hw_eq, hht, hreg, hcov⟩

/-- At $d = 5$, the minimal Pell-4 $m$-coordinate `Pell.minPellFourM 5` equals $1$. -/
@[simp]
theorem sqrtFive_minPellFourM : Pell.minPellFourM 5 = 1 := by
  rw [Pell.minPellFourM_def]
  have hmem : (1 : ℕ) ∈ {m : ℕ | ∃ n : ℕ, Pell.IsPellFourSol 5 m n} :=
    ⟨1, Or.inr ⟨le_rfl, le_rfl, by norm_num⟩⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨_, hn⟩ := Nat.sInf_mem ⟨1, hmem⟩
  exact hn.one_le_left

/-- At $d = 5$, the minimal Pell-4 $n$-coordinate `Pell.minPellFourN 5` equals $1$. -/
@[simp]
theorem sqrtFive_minPellFourN : Pell.minPellFourN 5 = 1 := by
  rw [Pell.minPellFourN_def, sqrtFive_minPellFourM]
  have hmem : (1 : ℕ) ∈ {n : ℕ | Pell.IsPellFourSol 5 1 n} :=
    Or.inr ⟨le_rfl, le_rfl, by norm_num⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).one_le_right

/-- At $d = 5$, `Pell.quadraticFundamentalUnit 5` equals `Real.goldenRatio`. -/
@[simp]
theorem sqrtFive_quadraticFundamentalUnit :
    Pell.quadraticFundamentalUnit 5 = Real.goldenRatio := by
  rw [Pell.quadraticFundamentalUnit_def, sqrtFive_minPellFourM, sqrtFive_minPellFourN,
    Real.goldenRatio]
  push_cast
  ring

/-- At $d = 5$, `Pell.quadraticRegulator 5` equals `Real.log Real.goldenRatio`. -/
@[simp]
theorem sqrtFive_quadraticRegulator :
    Pell.quadraticRegulator 5 = Real.log Real.goldenRatio := by
  rw [Pell.quadraticRegulator_def, sqrtFive_quadraticFundamentalUnit]

/-- For any model $K = \mathbb{Q}(\theta)$ of $\mathbb{Q}(\sqrt{5})$ generated by a root of
$X^2 - X - 1$, `NumberField.Units.regulator K` equals `Pell.quadraticRegulator 5`. -/
theorem sqrtFive_regulator_eq_quadraticRegulator {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.Units.regulator K = Pell.quadraticRegulator 5 := by
  rw [TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio hmin hgen,
    sqrtFive_quadraticRegulator]

/-- For any model $K = \mathbb{Q}(\theta)$ of $\mathbb{Q}(\sqrt{5})$ generated by a root of
$X^2 - X - 1$, the Euclidean unit lattice covolume equals
$\sqrt{2} \cdot \mathrm{quadraticRegulator}(5)$. -/
theorem sqrtFive_covolume_euclideanUnitLattice {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
      Real.sqrt 2 * Pell.quadraticRegulator 5 := by
  have : NumberField.IsTotallyReal K := TauCeti.NumberField.Sqrt5.isTotallyReal hmin hgen
  have hdeg : Module.finrank ℚ K = 2 := TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen
  rw [realQuadratic_covolume_euclideanUnitLattice hdeg,
    sqrtFive_regulator_eq_quadraticRegulator hmin hgen]

/-- For any model $K = \mathbb{Q}(\theta)$ of $\mathbb{Q}(\sqrt{5})$, the full unit lattice
covolume under `TauCeti.fullLogEuclideanVolume` equals
$\sqrt{2} \cdot \mathrm{quadraticRegulator}(5)$. -/
theorem sqrtFive_covolume_fullUnitLattice_fullLogEuclideanVolume {K : Type*} [Field K]
    [NumberField K] {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ZLattice.covolume (TauCeti.fullUnitLattice K) (TauCeti.fullLogEuclideanVolume K) =
      Real.sqrt 2 * Pell.quadraticRegulator 5 := by
  have : NumberField.IsTotallyReal K := TauCeti.NumberField.Sqrt5.isTotallyReal hmin hgen
  have hdeg : Module.finrank ℚ K = 2 := TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen
  rw [realQuadratic_covolume_fullUnitLattice_fullLogEuclideanVolume hdeg,
    sqrtFive_regulator_eq_quadraticRegulator hmin hgen]

/-- For any model $K = \mathbb{Q}(\theta)$ of $\mathbb{Q}(\sqrt{5})$, the absolute logarithmic
Weil height `NumberField.absLogHeight₁ (θ : K)` equals `Pell.quadraticRegulator 5 / 2`. -/
theorem sqrtFive_absLogHeight₁_eq_quadraticRegulator_div_two {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.absLogHeight₁ (θ : K) = Pell.quadraticRegulator 5 / 2 := by
  have : NumberField.IsTotallyReal K := TauCeti.NumberField.Sqrt5.isTotallyReal hmin hgen
  have hdeg : Module.finrank ℚ K = 2 := TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen
  let u : (𝓞 K)ˣ :=
    Units.mkOfMulEqOne θ (θ - 1) (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hmin)
  have hu : (u : 𝓞 K) = θ := Units.val_mkOfMulEqOne _
  have hclosure := TauCeti.NumberField.Sqrt5.closure_sup_torsion_eq_top hmin hgen hu
  have hht := realQuadratic_absLogHeight₁_eq_regulator_div_two hdeg u hclosure
  have hcoe : (u : K) = (θ : K) := congrArg ((↑) : 𝓞 K → K) hu
  rw [hcoe, sqrtFive_regulator_eq_quadraticRegulator hmin hgen] at hht
  exact hht

/-- For any model $K = \mathbb{Q}(\theta)$ of $\mathbb{Q}(\sqrt{5})$, the Euclidean unit lattice
covolume equals $2 \sqrt{2} \cdot h(\theta)$. -/
theorem sqrtFive_covolume_eq_two_mul_sqrt_two_mul_absLogHeight₁ {K : Type*} [Field K]
    [NumberField K] {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
      2 * Real.sqrt 2 * NumberField.absLogHeight₁ (θ : K) := by
  rw [sqrtFive_covolume_euclideanUnitLattice hmin hgen,
    sqrtFive_absLogHeight₁_eq_quadraticRegulator_div_two hmin hgen]
  ring

/-- For a totally real quadratic field $K = \mathbb{Q}(\theta)$ with
$\mathrm{minpoly}_{\mathbb{Z}}(\theta) = X^2 - d$, the Euclidean unit lattice covolume equals
$\sqrt{2} \cdot R_K$. -/
theorem realQuadratic_covolume_of_minpoly_sq_sub {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
      Real.sqrt 2 * NumberField.Units.regulator K :=
  realQuadratic_covolume_euclideanUnitLattice (NumberField.finrank_rat_eq_two hmin hgen)

/-- For any model $K = \mathbb{Q}(\theta)$ of $\mathbb{Q}(\sqrt{5})$, there exists a real
infinite place $w$ with $w(\theta) = \varphi$ and $R_K = \log w(\theta)$. -/
theorem sqrtFive_exists_realPlace_goldenRatio {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ w : InfinitePlace K,
      w.IsReal ∧ w (θ : K) = Real.goldenRatio ∧
        NumberField.Units.regulator K = Real.log (w (θ : K)) := by
  obtain ⟨w, hw_real, hw_phi⟩ :=
    TauCeti.NumberField.Sqrt5.exists_isReal_and_apply_eq_goldenRatio hmin hgen
  refine ⟨w, hw_real, hw_phi, ?_⟩
  rw [hw_phi, TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio hmin hgen]

end PellFourFieldBridge

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete $+4$ Pell-4 witness for $d = 5$ at $(m, n) = (3, 1)$, verifying `pellFourPowM`,
`pellFourPowN`, `dickson`, `signedPellPoly`, and `pellFourUnit`. -/
theorem pellFour_witness_d5_pos :
    Pell.IsPosPellFourSol 5 3 1 ∧
      pellFourPowM 3 2 = 7 ∧
      pellFourPowN 3 1 2 = 3 ∧
      Pell.IsPosPellFourSol 5 (pellFourPowM 3 2) (pellFourPowN 3 1 2) ∧
      (dickson 1 (1 : ℝ) 2).eval 3 = 7 ∧
      2 * (Pell.signedPellPoly (1 : ℝ) 2).eval (3 / 2) = 7 ∧
      pellFourUnit 5 3 1 = Real.goldenRatio ^ 2 := by
  have hsol : Pell.IsPosPellFourSol 5 3 1 := by decide
  have hm2 : pellFourPowM 3 2 = 7 := by simp [pellFourPowM_add_two]
  have hn2 : pellFourPowN 3 1 2 = 3 := by simp [pellFourPowN_add_two]
  have hpow : Pell.IsPosPellFourSol 5 (pellFourPowM 3 2) (pellFourPowN 3 1 2) := by
    rw [hm2, hn2]
    decide
  have hdick : (dickson 1 (1 : ℝ) 2).eval 3 = 7 := by
    rw [dickson_two]
    norm_num
  have hsp : 2 * (Pell.signedPellPoly (1 : ℝ) 2).eval (3 / 2) = 7 := by
    rw [Pell.signedPellPoly_two]
    norm_num
  have hunit : pellFourUnit 5 3 1 = Real.goldenRatio ^ 2 := by
    rw [pellFourUnit_def, Real.goldenRatio_sq, Real.goldenRatio]
    push_cast
    ring
  exact ⟨hsol, hm2, hn2, hpow, hdick, hsp, hunit⟩

/-- Concrete $-4$ Pell-4 witness for $d = 5$ at $(m, n) = (1, 1)$. -/
theorem pellFour_witness_d5_neg :
    Pell.IsNegPellFourSol 5 1 1 ∧
      Pell.IsPellFourSol 5 1 1 ∧
      pellFourUnit 5 1 1 = Real.goldenRatio := by
  have hneg : Pell.IsNegPellFourSol 5 1 1 := by decide
  exact ⟨hneg, hneg.isPellFourSol, pellFourUnit_five_one_one⟩

/-- Concrete $+4$ Pell-4 witness for $d = 2$ at $(m, n) = (6, 4)$. -/
theorem pellFour_witness_d2 :
    Pell.IsPosPellFourSol 2 6 4 ∧
      pellFourPowM 6 2 = 34 ∧
      pellFourPowN 6 4 2 = 24 ∧
      Pell.IsPosPellFourSol 2 (pellFourPowM 6 2) (pellFourPowN 6 4 2) ∧
      (dickson 1 (1 : ℝ) 2).eval 6 = 34 := by
  have hsol : Pell.IsPosPellFourSol 2 6 4 := by decide
  have hm2 : pellFourPowM 6 2 = 34 := by simp [pellFourPowM_add_two]
  have hn2 : pellFourPowN 6 4 2 = 24 := by simp [pellFourPowN_add_two]
  have hpow : Pell.IsPosPellFourSol 2 (pellFourPowM 6 2) (pellFourPowN 6 4 2) := by
    rw [hm2, hn2]
    decide
  have hdick : (dickson 1 (1 : ℝ) 2).eval 6 = 34 := by
    rw [dickson_two]
    norm_num
  exact ⟨hsol, hm2, hn2, hpow, hdick⟩

/-- Concrete $+4$ Pell-4 witness for $d = 3$ at $(m, n) = (4, 2)$. -/
theorem pellFour_witness_d3 :
    Pell.IsPosPellFourSol 3 4 2 ∧
      pellFourPowM 4 2 = 14 ∧
      pellFourPowN 4 2 2 = 8 ∧
      Pell.IsPosPellFourSol 3 (pellFourPowM 4 2) (pellFourPowN 4 2 2) ∧
      (dickson 1 (1 : ℝ) 2).eval 4 = 14 := by
  have hsol : Pell.IsPosPellFourSol 3 4 2 := by decide
  have hm2 : pellFourPowM 4 2 = 14 := by simp [pellFourPowM_add_two]
  have hn2 : pellFourPowN 4 2 2 = 8 := by simp [pellFourPowN_add_two]
  have hpow : Pell.IsPosPellFourSol 3 (pellFourPowM 4 2) (pellFourPowN 4 2 2) := by
    rw [hm2, hn2]
    decide
  have hdick : (dickson 1 (1 : ℝ) 2).eval 4 = 14 := by
    rw [dickson_two]
    norm_num
  exact ⟨hsol, hm2, hn2, hpow, hdick⟩

/-- Concrete non-vacuity field covolume witness using
$K = \mathbb{Q}(\varphi) \subset \mathbb{R}$. -/
theorem sqrtFive_exists_field_covolume_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K),
      Module.finrank ℚ K = 2 ∧
      NumberField.Units.rank K = 1 ∧
      NumberField.Units.regulator K = Pell.quadraticRegulator 5 ∧
      ZLattice.covolume (TauCeti.euclideanUnitLattice K) =
        Real.sqrt 2 * Pell.quadraticRegulator 5 ∧
      ∃ ε : (𝓞 K)ˣ,
        Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤ ∧
        NumberField.absLogHeight₁ (ε : K) = Pell.quadraticRegulator 5 / 2 := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({Real.goldenRatio} : Set ℝ)
  let K : Type := F
  have hint : IsIntegral ℤ Real.goldenRatio := Pell.isIntegral_int_goldenRatio
  have hfin : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint.tower_top
  have hnf : NumberField K := {}
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hint.tower_top
  let θ₀ : K := pb.gen
  have hθ₀_coe : (θ₀ : ℝ) = Real.goldenRatio := by
    change (IntermediateField.adjoin.powerBasis hint.tower_top).gen.1 = Real.goldenRatio
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hθ₀_sq : (θ₀ : ℝ) ^ 2 - (θ₀ : ℝ) - 1 = 0 := by
    rw [hθ₀_coe]
    linarith [Real.goldenRatio_sq]
  have hθ₀_aeval : aeval θ₀ (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    apply Subtype.ext
    change F.val (aeval θ₀ (X ^ 2 - X - 1 : ℤ[X])) = 0
    simp only [map_sub, map_pow, aeval_X, map_one, IntermediateField.coe_val]
    exact hθ₀_sq
  have hθ₀_int : IsIntegral ℤ θ₀ := ⟨X ^ 2 - X - 1, by monicity!, hθ₀_aeval⟩
  let θ : 𝓞 K := ⟨θ₀, hθ₀_int⟩
  have hpZ_irred : Irreducible (X ^ 2 - X - 1 : ℤ[X]) := by
    let pZ : ℤ[X] := X ^ 2 - X - 1
    have hpZ_deg : pZ.natDegree = 2 := by dsimp [pZ]; compute_degree!
    have hpZ_monic : pZ.Monic := by dsimp [pZ]; monicity!
    refine ⟨fun h ↦ by
      have h0 : pZ.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h
      omega, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun ha ↦ by
      have hp0 : pZ ≠ 0 := hpZ_monic.ne_zero
      rw [ha, zero_mul] at hab
      exact hp0 hab
    have hb0 : b ≠ 0 := fun hb ↦ by
      have hp0 : pZ ≠ 0 := hpZ_monic.ne_zero
      rw [hb, mul_zero] at hab
      exact hp0 hab
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hpZ_deg]
    by_cases had : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero had]
      have hlc : (1 : ℤ) = a.coeff 0 * b.leadingCoeff := by
        have hlc0 := congrArg leadingCoeff hab
        rw [hpZ_monic.leadingCoeff, leadingCoeff_mul, eq_C_of_natDegree_eq_zero had,
          leadingCoeff_C] at hlc0
        exact hlc0
      exact isUnit_C.mpr (IsUnit.of_mul_eq_one _ hlc.symm)
    · by_cases hbd : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hbd]
        have hlc : (1 : ℤ) = a.leadingCoeff * b.coeff 0 := by
          have hlc0 := congrArg leadingCoeff hab
          rw [hpZ_monic.leadingCoeff, leadingCoeff_mul, eq_C_of_natDegree_eq_zero hbd,
            leadingCoeff_C] at hlc0
          exact hlc0
        exact isUnit_C.mpr (IsUnit.of_mul_eq_one a.leadingCoeff (by rw [mul_comm, ← hlc]))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
          have hlc0 := congrArg leadingCoeff hab
          rw [hpZ_monic.leadingCoeff, leadingCoeff_mul] at hlc0
          exact hlc0.symm
        have ha_unit : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
        have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
          conv_lhs => rw [eq_X_add_C_of_natDegree_le_one ha1.le]
          rw [leadingCoeff, ha1]
        let r : ℤ := -(a.leadingCoeff * a.coeff 0)
        have har : a.eval r = 0 := by
          rw [ha_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          rcases Int.isUnit_iff.mp ha_unit with h1 | h1 <;> rw [h1] <;> ring
        have hpr : pZ.eval r = 0 := by
          dsimp only [pZ]
          rw [hab, eval_mul, har, zero_mul]
        have hparity : r ^ 2 - r - 1 = 0 := by simpa [pZ] using hpr
        have hrel : r * (r - 1) = 1 := by linear_combination hparity
        rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · have : r * (r - 1) = 2 * (k * (2 * k - 1)) := by rw [hk]; ring
          omega
        · have : r * (r - 1) = 2 * ((2 * k + 1) * k) := by rw [hk]; ring
          omega
  have hminZ : minpoly ℤ θ = X ^ 2 - X - 1 := by
    have hθ_int : IsIntegral ℤ θ := IsIntegralClosure.isIntegral ℤ K θ
    have haeval : aeval θ (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
      apply Subtype.ext
      change algebraMap (𝓞 K) K (aeval θ (X ^ 2 - X - 1 : ℤ[X])) = 0
      rw [← aeval_algebraMap_apply K θ]
      exact hθ₀_aeval
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ_int haeval
    have hdeg_pos : 0 < (minpoly ℤ θ).natDegree := minpoly.natDegree_pos hθ_int
    have hunit_q : IsUnit q := by
      rcases hpZ_irred.isUnit_or_isUnit hq with hunit_min | hunit_q
      · exfalso
        have h0 : (minpoly ℤ θ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_min
        omega
      · exact hunit_q
    have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_q
    have hq_lc : q.leadingCoeff = 1 := by
      have hmonic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
      have hmul_lc := congrArg leadingCoeff hq
      rw [hmonic.leadingCoeff, leadingCoeff_mul, (minpoly.monic hθ_int).leadingCoeff,
        one_mul] at hmul_lc
      exact hmul_lc.symm
    have hq_one : q = 1 := by
      rw [eq_C_of_natDegree_eq_zero hq_deg]
      have hlc0 : q.coeff 0 = 1 := by simpa [leadingCoeff, hq_deg] using hq_lc
      rw [hlc0, C_1]
    rw [hq, hq_one, mul_one]
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    change Algebra.adjoin ℚ {pb.gen} = ⊤
    exact pb.adjoin_gen_eq_top
  have hreal : NumberField.IsTotallyReal K :=
    TauCeti.NumberField.Sqrt5.isTotallyReal hminZ hgen
  have hdeg : Module.finrank ℚ K = 2 := TauCeti.NumberField.Sqrt5.finrank_eq_two hminZ hgen
  let ε : (𝓞 K)ˣ :=
    Units.mkOfMulEqOne θ (θ - 1) (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hminZ)
  have hε_eq : (ε : 𝓞 K) = θ := Units.val_mkOfMulEqOne _
  refine ⟨K, inferInstance, hnf, hreal, hdeg,
    realQuadratic_units_rank_eq_one hdeg,
    sqrtFive_regulator_eq_quadraticRegulator hminZ hgen,
    sqrtFive_covolume_euclideanUnitLattice hminZ hgen,
    ε, TauCeti.NumberField.Sqrt5.closure_sup_torsion_eq_top hminZ hgen hε_eq, ?_⟩
  have hcoe : (ε : K) = (θ : K) := congrArg ((↑) : 𝓞 K → K) hε_eq
  rw [hcoe]
  exact sqrtFive_absLogHeight₁_eq_quadraticRegulator_div_two hminZ hgen

end ConcreteWitnesses

end NumberTheory.DirichletLogLatticeRepInterop
