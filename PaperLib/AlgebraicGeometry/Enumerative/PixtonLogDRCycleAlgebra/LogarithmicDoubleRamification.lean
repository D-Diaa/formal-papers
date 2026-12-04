/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Enumerative.PixtonLogDRCycleAlgebra.HodgeDoubleRamification
public import PaperLib.AlgebraicGeometry.Toric.PiecewisePolyLogChow.LogarithmicChowRing

import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor
import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Toric.Algebraic.Examples.AffinePlane.Basic
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# Truncated Exponentials, Courant Expansions, and Logarithmic DR Subdivisions

This module develops the logarithmic Chow and piecewise-polynomial algebra supporting logarithmic
double ramification cycles in `PaperLib.AlgebraicGeometry.Enumerative`:

1. Truncated exponential rings `truncatedExpRing R D := R[T] / (T^{D+1})`, exponential elements
   `truncatedExpElement`, and their additivity/multiplicativity law.
2. Courant piecewise-linear expansions `courantExpansion_supportFunction` and
   `courantExpansion_toStrictPiecewisePolynomial` for regular finite fans without requiring a
   `[Fintype Φ.Ray]` typeclass assumption, together with tropical tree `A`-stability slopes
   `IsAStabilityTropicalSlope`, `treePotentialCharacter`, and `tropicalTreeSupportFunction`.
3. Logarithmic tautological pullback `logTautologicalPullback`, truncated exponential classes
   `logTautologicalExpTruncated`, pairing and subdivision compatibility, and the Courant logarithmic
   Chow class identity `piecewiseLinearCourant_logDRSubdivision_class`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Enumerative.truncatedExpRing`,
  `PaperLib.AlgebraicGeometry.Enumerative.truncatedExpElement`,
  `PaperLib.AlgebraicGeometry.Enumerative.evalTruncatedExp`: truncated exponential quotient algebra
  and coefficient-sum evaluation at `T = 1`.
* `PaperLib.AlgebraicGeometry.Enumerative.IsAStabilityTropicalSlope`,
  `PaperLib.AlgebraicGeometry.Enumerative.treePotentialCharacter`,
  `PaperLib.AlgebraicGeometry.Enumerative.tropicalTreeSupportFunction`: tropical tree
  `A`-stability slope condition, canonical tree potential characters, and induced support functions.
* `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalPullback`,
  `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalExpTruncated`: subdivision pullback on
  `LogTautologicalSpace` and truncated exponential classes.

## Main results

* `PaperLib.AlgebraicGeometry.Enumerative.truncatedExpElement_zero`,
  `PaperLib.AlgebraicGeometry.Enumerative.truncatedExpElement_add`,
  `PaperLib.AlgebraicGeometry.Enumerative.truncatedExpElement_mul_neg`: homomorphic exponential
  additivity in `truncatedExpRing R D`.
* `PaperLib.AlgebraicGeometry.Enumerative.courantExpansion_supportFunction`,
  `PaperLib.AlgebraicGeometry.Enumerative.courantExpansion_toStrictPiecewisePolynomial`: exact
  ray-divisor Courant decompositions on any regular finite fan.
* `PaperLib.AlgebraicGeometry.Enumerative.isAStabilityTropicalSlope_treePotentialCharacter`: slope
  compatibility of canonical tree potential characters.
* `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalPullback_id`,
  `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalPullback_comp`,
  `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalPullback_pairing`,
  `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalExpTruncated_pairing`,
  `PaperLib.AlgebraicGeometry.Enumerative.logTautologicalPullback_expTruncated`,
  `PaperLib.AlgebraicGeometry.Enumerative.piecewiseLinearCourant_logDRSubdivision_class`:
  subdivision pullback functoriality, pairing preservation, and logarithmic Chow Courant classes.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics 211,
  Ch. IV, XVI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* W. Fulton, *Introduction to Toric Varieties* (1993), Annals of Mathematics Studies 131,
  §§3.3–3.4, ISBN 0-691-00049-2.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties* (2011), Graduate Studies in
  Mathematics 124, Ch. 4, 12, ISBN 978-0-8218-4819-7.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry* (2015), Graduate Studies in
  Mathematics 161, Ch. 4, 6, ISBN 978-0-8218-5198-2.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.LogChowDoubleRamif CategoryTheory
  TauCeti.DualGraph TauCeti.Toric

namespace PaperLib.AlgebraicGeometry.Enumerative

open Toric

universe u v w

/-! ### 1. Truncated exponential algebra `R[T] / (T^{D + 1})` -/

section TruncatedExponential

/-- Truncated polynomial algebra `R[T] / (T^{D + 1})` for exponential degree-`≤ D` calculus. -/
abbrev truncatedExpRing (R : Type*) [CommRing R] (D : ℕ) : Type _ :=
  Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (D + 1)}

private noncomputable def truncatedExpPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : ℕ) (x : R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * x ^ k) * Polynomial.X ^ k

private lemma coeff_truncatedExpPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : ℕ) (x : R) (k : ℕ) :
    (truncatedExpPoly D x).coeff k =
      if k < D + 1 then algebraMap ℚ R (k.factorial : ℚ)⁻¹ * x ^ k else 0 := by
  classical
  rw [truncatedExpPoly, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ b : ℕ,
      (Polynomial.lcoeff R k)
        (Polynomial.C (algebraMap ℚ R (b.factorial : ℚ)⁻¹ * x ^ b) * Polynomial.X ^ b) =
        if b = k then algebraMap ℚ R (k.factorial : ℚ)⁻¹ * x ^ k else 0 := fun b ↦ by
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [Finset.sum_congr rfl (fun b _ ↦ hterm b), Finset.sum_ite_eq']
  simp [Finset.mem_range]

/-- Truncated exponential element `∑_{k ≤ D} (x^k / k!) T^k` in `truncatedExpRing R D`. -/
noncomputable def truncatedExpElement {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : ℕ) (x : R) : truncatedExpRing R D :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (D + 1)})
    (truncatedExpPoly D x)

/-- Definitional expansion of `truncatedExpElement D x` as a quotient polynomial sum. -/
theorem truncatedExpElement_def {R : Type*} [CommRing R] [Algebra ℚ R] (D : ℕ) (x : R) :
    truncatedExpElement D x =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (D + 1)})
        (∑ k ∈ Finset.range (D + 1),
          Polynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * x ^ k) * Polynomial.X ^ k) := by
  unfold truncatedExpElement truncatedExpPoly; rfl

/-- The truncated exponential of `0` is `1`. -/
@[simp] theorem truncatedExpElement_zero {R : Type*} [CommRing R] [Algebra ℚ R] (D : ℕ) :
    truncatedExpElement D (0 : R) = 1 := by
  rw [truncatedExpElement, ← map_one (Ideal.Quotient.mk
    (Ideal.span {(Polynomial.X : Polynomial R) ^ (D + 1)}))]
  apply Ideal.Quotient.eq.2
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, coeff_truncatedExpPoly, ite_eq_left hd, Polynomial.coeff_one]
  cases d with
  | zero => simp
  | succ k => simp

/-- Truncated exponentials convert addition into multiplication in `R[T] / (T^{D + 1})`. -/
theorem truncatedExpElement_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : ℕ) (x y : R) :
    truncatedExpElement D (x + y) = truncatedExpElement D x * truncatedExpElement D y := by
  rw [truncatedExpElement, truncatedExpElement, truncatedExpElement, ← map_mul]
  apply Ideal.Quotient.eq.2
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, coeff_truncatedExpPoly, ite_eq_left hd, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (truncatedExpPoly D x).coeff i * (truncatedExpPoly D y).coeff j)]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (truncatedExpPoly D x).coeff i * (truncatedExpPoly D y).coeff (d - i) =
        algebraMap ℚ R (d.factorial : ℚ)⁻¹ *
          ((x ^ i * y ^ (d - i)) * (d.choose i : R)) := fun i hi ↦ by
    have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi1 : i < D + 1 := lt_of_le_of_lt hid hd
    have hi2 : d - i < D + 1 := lt_of_le_of_lt (Nat.sub_le d i) hd
    rw [coeff_truncatedExpPoly, ite_eq_left hi1, coeff_truncatedExpPoly, ite_eq_left hi2]
    have hq : ((i.factorial : ℚ)⁻¹ * ((d - i).factorial : ℚ)⁻¹) =
        (d.factorial : ℚ)⁻¹ * (d.choose i : ℚ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial hid
      have hch_q : ((d.choose i : ℚ) * (i.factorial : ℚ) * ((d - i).factorial : ℚ)) =
          (d.factorial : ℚ) := by exact_mod_cast hch
      have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
      have hfd : ((d - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
      have hfn : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hq_map := congrArg (algebraMap ℚ R) hq
    simp only [map_mul, map_natCast] at hq_map
    calc (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * x ^ i) *
          (algebraMap ℚ R ((d - i).factorial : ℚ)⁻¹ * y ^ (d - i))
        = (algebraMap ℚ R (i.factorial : ℚ)⁻¹ *
            algebraMap ℚ R ((d - i).factorial : ℚ)⁻¹) * (x ^ i * y ^ (d - i)) := by ring
      _ = (algebraMap ℚ R (d.factorial : ℚ)⁻¹ * (d.choose i : R)) * (x ^ i * y ^ (d - i)) := by
            rw [hq_map]
      _ = algebraMap ℚ R (d.factorial : ℚ)⁻¹ * ((x ^ i * y ^ (d - i)) * (d.choose i : R)) := by
            ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, sub_self]

/-- Multiplying truncated exponentials of `x` and `-x` yields `1`. -/
theorem truncatedExpElement_mul_neg {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : ℕ) (x : R) :
    truncatedExpElement D x * truncatedExpElement D (-x) = 1 := by
  rw [← truncatedExpElement_add, add_neg_cancel, truncatedExpElement_zero]

/-- Coefficient-sum evaluation at `T = 1` on `truncatedExpRing R D`. -/
noncomputable def evalTruncatedExp (R : Type*) [CommRing R] (D : ℕ) :
    truncatedExpRing R D →+ R :=
  QuotientAddGroup.lift (Ideal.span {(Polynomial.X : Polynomial R) ^ (D + 1)}).toAddSubgroup
    { toFun := fun P ↦ ∑ k ∈ Finset.range (D + 1), P.coeff k
      map_zero' := by simp
      map_add' := fun P Q ↦ by simp only [Polynomial.coeff_add, Finset.sum_add_distrib] }
    (fun P hP ↦ by
      rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hP
      exact Finset.sum_eq_zero fun k hk ↦ hP k (Finset.mem_range.1 hk))

/-- Evaluation of `evalTruncatedExp R D` on a polynomial quotient coset sums coefficients through
degree `D`. -/
@[simp] theorem evalTruncatedExp_mk {R : Type*} [CommRing R] (D : ℕ) (P : Polynomial R) :
    evalTruncatedExp R D
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (D + 1)}) P) =
      ∑ k ∈ Finset.range (D + 1), P.coeff k := by
  unfold evalTruncatedExp; rfl

/-- Evaluation of `evalTruncatedExp R D` on `truncatedExpElement D x` returns
`∑_{k ≤ D} x^k / k!`. -/
@[simp] theorem evalTruncatedExp_truncatedExpElement {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : ℕ) (x : R) :
    evalTruncatedExp R D (truncatedExpElement D x) =
      ∑ k ∈ Finset.range (D + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ * x ^ k := by
  change ∑ k ∈ Finset.range (D + 1), (truncatedExpPoly D x).coeff k = _
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coeff_truncatedExpPoly, ite_eq_left (Finset.mem_range.1 hk)]

end TruncatedExponential

/-! ### 2. Courant piecewise-linear expansions and tropical tree `A`-stability slopes -/

section CourantAndTropicalTrees

/-- **Courant piecewise-linear expansion** in `PL(Φ)` on any regular finite fan `Φ`, decomposing
every support function `ψ` into negated divisor-weighted Courant generators without requiring a
`[Fintype Φ.Ray]` typeclass assumption. -/
theorem courantExpansion_supportFunction {N V : Type w} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hΦ : Φ.IsRegular) (ψ : Fan.SupportFunction Φ) :
    ψ = (Φ.divisorOfSupportFunction ψ).sum (fun ρ a ↦ (-a) • Φ.courantSupportFunction hΦ ρ) := by
  apply Φ.divisorOfSupportFunction_injective
  rw [map_finsuppSum]
  simp_rw [map_zsmul, Φ.divisorOfSupportFunction_courantSupportFunction hΦ, neg_smul_neg]
  exact (Φ.sum_primeDivisor (Φ.divisorOfSupportFunction ψ)).symm

/-- **Courant expansion** in `StrictPiecewisePolynomial Φ` for any integral support function on a
regular fan `Φ`. -/
theorem courantExpansion_toStrictPiecewisePolynomial {N V : Type w} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hΦ : Φ.IsRegular)
    (ψ : Fan.SupportFunction Φ) :
    ψ.toStrictPiecewisePolynomial =
      (Φ.divisorOfSupportFunction ψ).sum (fun ρ a ↦ (-a) • Φ.courantPiecewisePoly hΦ ρ) := by
  conv_lhs => rw [courantExpansion_supportFunction Φ hΦ ψ]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun ρ _ ↦ ?_
  rw [map_zsmul, Φ.courantPiecewisePoly_def hΦ ρ]

/-- An integral vertex-character family `φ : Fin nv → ((Fin ne → ℤ) →+ ℤ)` satisfies the
tropical tree **`A`-stability slope condition** for `(G, k, A)` when across every edge `e`
the difference `φ (G.endpoint e 1) - φ (G.endpoint e 0)` evaluates to `treeEdgeFlow G k A e * y e`
on every lattice vector `y : Fin ne → ℤ`. -/
@[expose] def IsAStabilityTropicalSlope {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (k : ℤ) (A : Fin n → ℤ) (φ : Fin nv → ((Fin ne → ℤ) →+ ℤ)) : Prop :=
  ∀ (e : Fin ne) (y : Fin ne → ℤ),
    (φ (G.endpoint e 1) - φ (G.endpoint e 0)) y = treeEdgeFlow G k A e * y e

/-- Canonical tree potential character at vertex `v` relative to base vertex `v₀` on a tree dual
graph (`G.toDualGraph.firstBetti = 0`), pairing `y : Fin ne → ℤ` with the edge-flow weighted path
from `v₀` to `v`. -/
noncomputable def treePotentialCharacter {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (hb : G.toDualGraph.firstBetti = 0) (k : ℤ) (A : Fin n → ℤ)
    (v₀ v : Fin nv) : (Fin ne → ℤ) →+ ℤ where
  toFun y := ∑ e : Fin ne,
    (treeEdgeFlow G k A e * (isSpanningTree_univ_of_firstBetti_eq_zero hb).treePath v₀ v e) * y e
  map_zero' := by simp
  map_add' y₁ y₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Formula for evaluating `treePotentialCharacter G hb k A v₀ v` on a lattice vector `y`. -/
theorem treePotentialCharacter_apply {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (hb : G.toDualGraph.firstBetti = 0) (k : ℤ) (A : Fin n → ℤ)
    (v₀ v : Fin nv) (y : Fin ne → ℤ) :
    treePotentialCharacter G hb k A v₀ v y = ∑ e : Fin ne,
      (treeEdgeFlow G k A e *
        (isSpanningTree_univ_of_firstBetti_eq_zero hb).treePath v₀ v e) * y e := by
  unfold treePotentialCharacter; rfl

/-- `treePotentialCharacter G hb k A v₀` satisfies `IsAStabilityTropicalSlope G k A`. -/
theorem isAStabilityTropicalSlope_treePotentialCharacter {nv ne n : ℕ}
    (G : FinDualGraph nv ne n) (hb : G.toDualGraph.firstBetti = 0)
    (k : ℤ) (A : Fin n → ℤ) (v₀ : Fin nv) :
    IsAStabilityTropicalSlope G k A (treePotentialCharacter G hb k A v₀) := by
  intro e y
  let hT := isSpanningTree_univ_of_firstBetti_eq_zero hb
  have hpath : hT.treePath v₀ (G.endpoint e 1) - hT.treePath v₀ (G.endpoint e 0) =
      Pi.single e (1 : ℤ) := by
    have hdiff : hT.treePath v₀ (G.endpoint e 1) - hT.treePath v₀ (G.endpoint e 0) =
        hT.treePath (G.endpoint e 0) (G.endpoint e 1) := by
      have htr := hT.treePath_trans v₀ (G.endpoint e 0) (G.endpoint e 1)
      exact sub_eq_of_eq_add' htr.symm
    rw [hdiff]
    symm
    exact hT.treePath_unique (fun _ hnot ↦ absurd (Finset.mem_univ _) hnot)
      (G.toDualGraph.boundaryMap_single e 1)
  rw [AddMonoidHom.sub_apply, treePotentialCharacter_apply, treePotentialCharacter_apply,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ f : Fin ne,
      (treeEdgeFlow G k A f * hT.treePath v₀ (G.endpoint e 1) f) * y f -
        (treeEdgeFlow G k A f * hT.treePath v₀ (G.endpoint e 0) f) * y f =
      (treeEdgeFlow G k A f * (Pi.single e (1 : ℤ) : Fin ne → ℤ) f) * y f := fun f ↦ by
    have hpf := congrFun hpath f
    rw [Pi.sub_apply] at hpf
    rw [← hpf]
    ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hfe; simp [hfe]
  · intro hnot; exact absurd (Finset.mem_univ e) hnot

/-- Tropical tree support function `-Φ.ofCharacter (treePotentialCharacter G hb k A v₀ v)` in
`PL(Φ)` for any fan `Φ` over the edge-length lattice `(Fin ne → ℤ) →+ (Fin ne → ℝ)`. -/
noncomputable def tropicalTreeSupportFunction {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (hb : G.toDualGraph.firstBetti = 0) (k : ℤ) (A : Fin n → ℤ) (v₀ v : Fin nv)
    (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin ne))) : Fan.SupportFunction Φ :=
  -Φ.ofCharacter (treePotentialCharacter G hb k A v₀ v)

/-- Pointwise evaluation of `tropicalTreeSupportFunction` on a point `x : Φ.support`. -/
@[simp] theorem tropicalTreeSupportFunction_apply {nv ne n : ℕ}
    (G : FinDualGraph nv ne n) (hb : G.toDualGraph.firstBetti = 0) (k : ℤ) (A : Fin n → ℤ)
    (v₀ v : Fin nv) (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin ne))) (x : Φ.support) :
    tropicalTreeSupportFunction G hb k A v₀ v Φ x =
      ∑ e : Fin ne,
        ((treeEdgeFlow G k A e *
          (isSpanningTree_univ_of_firstBetti_eq_zero hb).treePath v₀ v e : ℤ) : ℝ) * x.1 e := by
  rw [tropicalTreeSupportFunction, Fan.SupportFunction.neg_apply, Fan.ofCharacter_apply, neg_neg]
  have hx : x.1 = ∑ e : Fin ne, x.1 e •
      ((Int.castAddHom ℝ).compLeft (Fin ne)) (Pi.single e (1 : ℤ)) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddMonoidHom.compLeft_apply,
      Int.coe_castAddHom]
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Φ.lattice.realCharacter_apply, mul_comm]
  simp only [treePotentialCharacter_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end CourantAndTropicalTrees

/-! ### 3. Logarithmic tautological pullback, truncated exponentials, and Courant classes -/

section LogarithmicTautologicalPullback

/-- `ℚ`-linear subdivision pullback on `LogTautologicalSpace`, acting as the identity on decorated
strata `StrataSpace g n` and via `ComplexSubdivision.pullbackRingHom h` on piecewise polynomials. -/
noncomputable def logTautologicalPullback (g n : ℕ) {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) :
    LogTautologicalSpace g n S₁.toRationalConeComplex →ₗ[ℚ]
      LogTautologicalSpace g n S₂.toRationalConeComplex where
  toFun := TensorProduct.map LinearMap.id
    (ComplexSubdivision.pullbackRingHom h).toAddMonoidHom.toIntLinearMap
  map_add' x y := map_add _ x y
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s f =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul']; rfl
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]

/-- Action of `logTautologicalPullback` on a pure tensor `x ⊗ₜ[ℤ] f`. -/
@[simp] theorem logTautologicalPullback_tmul (g n : ℕ) {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) (x : StrataSpace g n)
    (f : PiecewisePolynomialRing S₁.toRationalConeComplex) :
    logTautologicalPullback g n h (x ⊗ₜ[ℤ] f) =
      x ⊗ₜ[ℤ] ComplexSubdivision.pullbackRingHom h f := by
  unfold logTautologicalPullback; rfl

/-- `logTautologicalPullback` along a reflexive subdivision `S ≤ S` is the identity linear map. -/
theorem logTautologicalPullback_id (g n : ℕ) {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} (S : ComplexSubdivision K) :
    logTautologicalPullback g n (le_refl S) = LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x f =>
    rw [logTautologicalPullback_tmul, ComplexSubdivision.pullbackRingHom_id, RingHom.id_apply,
      LinearMap.id_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Composition functoriality of `logTautologicalPullback` along `S₁ ≤ S₂ ≤ S₃`. -/
theorem logTautologicalPullback_comp (g n : ℕ) {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {S₁ S₂ S₃ : ComplexSubdivision K}
    (h₁₂ : S₁ ≤ S₂) (h₂₃ : S₂ ≤ S₃) :
    (logTautologicalPullback g n h₂₃).comp (logTautologicalPullback g n h₁₂) =
      logTautologicalPullback g n (h₁₂.trans h₂₃) := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x f =>
    simp only [LinearMap.comp_apply, logTautologicalPullback_tmul, ← RingHom.comp_apply,
      ComplexSubdivision.pullbackRingHom_comp]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Evaluation pairing commutes with `logTautologicalPullback` via the induced realization map. -/
theorem logTautologicalPullback_pairing (g n : ℕ) {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) (s : DecoratedStratum g n) (p : S₂.toRationalConeComplex.realization)
    (z : LogTautologicalSpace g n S₁.toRationalConeComplex) :
    logTautologicalEvalPairing g n S₂.toRationalConeComplex s p
        (logTautologicalPullback g n h z) =
      logTautologicalEvalPairing g n S₁.toRationalConeComplex s
        ((subdivisionComplexHom h).realizationMap p) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x f =>
    rw [logTautologicalPullback_tmul, logTautologicalEvalPairing_tmul,
      logTautologicalEvalPairing_tmul, ComplexSubdivision.pullbackRingHom_def,
      PiecewisePolynomialRing.comap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Degree-`≤ D` truncated exponential class `∑_{k ≤ D} ((k!)⁻¹ • x) ⊗ f^k` in
`LogTautologicalSpace g n K`. -/
noncomputable def logTautologicalExpTruncated (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (D : ℕ) (x : StrataSpace g n)
    (f : PiecewisePolynomialRing K) : LogTautologicalSpace g n K :=
  ∑ k ∈ Finset.range (D + 1), (((k.factorial : ℚ)⁻¹ • x) ⊗ₜ[ℤ] (f ^ k))

/-- Definitional expansion of `logTautologicalExpTruncated`. -/
theorem logTautologicalExpTruncated_def (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (D : ℕ) (x : StrataSpace g n)
    (f : PiecewisePolynomialRing K) :
    logTautologicalExpTruncated g n K D x f =
      ∑ k ∈ Finset.range (D + 1), (((k.factorial : ℚ)⁻¹ • x) ⊗ₜ[ℤ] (f ^ k)) := by
  unfold logTautologicalExpTruncated; rfl

/-- Evaluation pairing of `logTautologicalExpTruncated` equals the stratum coefficient times
`evalTruncatedExp ℝ D (truncatedExpElement D (f p))`. -/
theorem logTautologicalExpTruncated_pairing (g n : ℕ) {J : Type u} [Category.{v} J]
    (K : RationalConeComplex.{u, v, w} J) (D : ℕ) (s : DecoratedStratum g n)
    (p : K.realization) (x : StrataSpace g n) (f : PiecewisePolynomialRing K) :
    logTautologicalEvalPairing g n K s p (logTautologicalExpTruncated g n K D x f) =
      (x s : ℝ) * evalTruncatedExp ℝ D (truncatedExpElement D (f p)) := by
  rw [logTautologicalExpTruncated, map_sum, evalTruncatedExp_truncatedExpElement, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [logTautologicalEvalPairing_tmul, Finsupp.smul_apply, smul_eq_mul,
    PiecewisePolynomialRing.pow_apply, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
    Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one]
  push_cast
  ring

/-- `logTautologicalPullback` commutes with `logTautologicalExpTruncated` by pulling back `f`. -/
theorem logTautologicalPullback_expTruncated (g n : ℕ) {J : Type u} [Category.{v} J]
    {K : RationalConeComplex.{u, v, w} J} {S₁ S₂ : ComplexSubdivision K}
    (h : S₁ ≤ S₂) (D : ℕ) (x : StrataSpace g n)
    (f : PiecewisePolynomialRing S₁.toRationalConeComplex) :
    logTautologicalPullback g n h
        (logTautologicalExpTruncated g n S₁.toRationalConeComplex D x f) =
      logTautologicalExpTruncated g n S₂.toRationalConeComplex D x
        (ComplexSubdivision.pullbackRingHom h f) := by
  rw [logTautologicalExpTruncated, logTautologicalExpTruncated, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [logTautologicalPullback_tmul, map_pow]

/-- In `LogarithmicChowRing Φ`, the first Chern class of a piecewise-linear support function
`ψ : SupportFunction Φ` agrees with the logarithmic Chow image of the Courant expansion of
`SupportFunction.comap hsub.toFanHom ψ` on any regular subdivision `Ψ` of `Φ`. -/
theorem piecewiseLinearCourant_logDRSubdivision_class {N V : Type w}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ Ψ : Fan i}
    (hsub : Ψ.IsSubdivision Φ) (hΨ : Ψ.IsRegular) (ψ : Fan.SupportFunction Φ) :
    strictPiecewiseLinearFirstChernHom Φ ψ =
      logarithmicChowColimitPullbackRingHom Φ ⟨Ψ, hsub⟩
        ((Ψ.divisorOfSupportFunction (Fan.SupportFunction.comap hsub.toFanHom ψ)).sum
          (fun ρ a ↦ (-a) • Ψ.courantPiecewisePoly hΨ ρ)) := by
  rw [← courantExpansion_toStrictPiecewisePolynomial Ψ hΨ
    (Fan.SupportFunction.comap hsub.toFanHom ψ)]
  exact (strictPiecewiseLinearFirstChernHom_comap hsub ψ).symm

end LogarithmicTautologicalPullback

/-! ### 4. Non-degenerate subdivision and sharpness witnesses -/

section Witnesses

private lemma twoVertexTree4_flow_eq :
    treeEdgeFlow (twoVertexTreeGraph 4 {0, 1}).graph 0 ![1, 1, -1, -1] 0 = -2 := by
  let Γ := twoVertexTreeGraph 4 {0, 1}
  let A : Fin 4 → ℤ := ![1, 1, -1, -1]
  have hgen : Γ.graph.toDualGraph.arithmeticGenus = 0 := Γ.arithmeticGenus_eq
  have hbal : IsKBalancedRamification Γ.graph.toDualGraph.arithmeticGenus 4 0 A := by
    rw [hgen, isKBalancedRamification_iff, Fin.sum_univ_four]
    norm_num [A]
  have hb : Γ.graph.toDualGraph.firstBetti = 0 := firstBetti_twoVertexTreeGraph 4 {0, 1}
  have hT := isSpanningTree_univ_of_firstBetti_eq_zero hb
  have hex := treeFlowOfTarget_exists_solution Γ.graph hT (vertexFlowTarget Γ.graph 0 A)
    (sum_vertexFlowTarget_eq_zero Γ.graph hbal)
  have hv0 := hex.2 (0 : Fin 2)
  have hfilt : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
      Γ.graph.endpoint h.1 h.2 = (0 : Fin 2)) = {(0, 0)} := by
    ext ⟨e, i⟩; fin_cases e; fin_cases i <;> decide
  have hmark0 : (Finset.univ.filter fun i : Fin 4 ↦ Γ.graph.marking i = (0 : Fin 2)) =
      {0, 1} := by
    ext i; fin_cases i <;> decide
  have hvt : vertexFlowTarget Γ.graph 0 A (0 : Fin 2) = -2 := by
    rw [vertexFlowTarget_def, hmark0]
    norm_num [A]
  rw [hfilt, Finset.sum_singleton] at hv0
  dsimp only [↓reduceIte] at hv0
  change treeEdgeFlow Γ.graph 0 A 0 = vertexFlowTarget Γ.graph 0 A (0 : Fin 2) at hv0
  rw [hv0, hvt]

/-- Non-degenerate logarithmic DR subdivision witness checking tree flows, blowup Courant
classes, truncated exponential pairing, and multiplicative inversion. -/
private theorem logDRSubdivision_witness :
    let Γ := twoVertexTreeGraph 4 {0, 1}
    let A : Fin 4 → ℤ := ![1, 1, -1, -1]
    have hb : Γ.graph.toDualGraph.firstBetti = 0 := firstBetti_twoVertexTreeGraph 4 {0, 1}
    let m : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) →+ ℤ :=
      { toFun := fun v ↦ v.1 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let ψ : Fan.SupportFunction affinePlaneFan := affinePlaneFan.ofCharacter m
    let K := RationalConeComplex.ofFan affinePlaneFan
    let f : PiecewisePolynomialRing K :=
      (piecewisePolynomialRingOfFanEquiv affinePlaneFan).symm ψ.toStrictPiecewisePolynomial
    IsKBalancedRamification Γ.graph.toDualGraph.arithmeticGenus 4 0 A ∧
      IsAStabilityTropicalSlope Γ.graph 0 A (treePotentialCharacter Γ.graph hb 0 A 0) ∧
      treeEdgeFlow Γ.graph 0 A 0 = -2 ∧
      (∀ (Φ_tree : Fan ((Int.castAddHom ℝ).compLeft (Fin Γ.ne))) (x : Φ_tree.support),
        x.1 0 = 1 → tropicalTreeSupportFunction Γ.graph hb 0 A 0 1 Φ_tree x = -2) ∧
      (∃ (Φ_tree : Fan ((Int.castAddHom ℝ).compLeft (Fin Γ.ne))), Nonempty Φ_tree.support) ∧
      strictPiecewiseLinearFirstChernHom affinePlaneFan ψ ≠ 0 ∧
      strictPiecewiseLinearFirstChernHom affinePlaneFan ψ =
        logarithmicChowColimitPullbackRingHom affinePlaneFan
          ⟨affinePlaneBlowUpFan, affinePlaneBlowUpFan_isSubdivision⟩
          ((affinePlaneBlowUpFan.divisorOfSupportFunction
            (Fan.SupportFunction.comap affinePlaneBlowUpFan_isSubdivision.toFanHom ψ)).sum
            (fun ρ a ↦ (-a) • affinePlaneBlowUpFan.courantPiecewisePoly
              isRegular_affinePlaneBlowUpFan ρ)) ∧
      logTautologicalExpTruncated 0 4 K 2 (stratumBasis (DecoratedStratum.mk Γ)) f ≠ 0 ∧
      truncatedExpElement 2 (1 : ℝ) * truncatedExpElement 2 (-1 : ℝ) = 1 := by
  intro Γ A hb m ψ K f
  have hgen : Γ.graph.toDualGraph.arithmeticGenus = 0 := Γ.arithmeticGenus_eq
  have hbal : IsKBalancedRamification Γ.graph.toDualGraph.arithmeticGenus 4 0 A := by
    rw [hgen, isKBalancedRamification_iff, Fin.sum_univ_four]
    norm_num [A]
  have hT := isSpanningTree_univ_of_firstBetti_eq_zero hb
  have hflow : treeEdgeFlow Γ.graph 0 A 0 = -2 := twoVertexTree4_flow_eq
  have hpath01 : hT.treePath (0 : Fin 2) (1 : Fin 2) = Pi.single (0 : Fin 1) 1 :=
    (hT.treePath_unique (fun _ hnot ↦ absurd (Finset.mem_univ _) hnot)
      (Γ.graph.toDualGraph.boundaryMap_single 0 1)).symm
  let Φ_tree : Fan ((Int.castAddHom ℝ).compLeft (Fin Γ.ne)) :=
    Fan.ofCone (isIntegralLattice_intCast Γ.ne)
      (isRegularCone_hull_image_basis (isIntegralLattice_intCast Γ.ne)
        (Pi.basisFun ℤ (Fin Γ.ne)) Set.univ).toIsToricCone
  have hcone : PointedCone.hull ℝ (((Int.castAddHom ℝ).compLeft (Fin Γ.ne)) ''
      ((Pi.basisFun ℤ (Fin Γ.ne)) '' Set.univ)) ∈ Φ_tree.cones :=
    (Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl _)
  have htree_nonempty : Nonempty Φ_tree.support :=
    ⟨⟨0, Φ_tree.zero_mem_support hcone⟩⟩
  have hdiag : ((1, 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ affinePlaneFan.support := by
    rw [← affinePlaneBlowUpFan_isSubdivision.support_eq]
    exact affinePlaneBlowUpFan.subset_support
      affinePlaneBlowUpDiagonalCone_mem_affinePlaneBlowUpFan_cones
      ((mem_affinePlaneBlowUpDiagonalCone_iff _).2 (by simp))
  have hψ_val : ψ ⟨(1, 1), hdiag⟩ = -1 := by
    dsimp only [ψ]
    rw [Fan.ofCharacter_apply]
    have hcoe : (⟨(1, 1), hdiag⟩ : affinePlaneFan.support).1 =
        (((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap ((Int.castAddHom ℝ).compLeft (Fin 1)))
          ((1, 1) : (Fin 1 → ℤ) × (Fin 1 → ℤ)) := by
      ext i <;> simp
    rw [hcoe, affinePlaneFan.lattice.realCharacter_apply]
    simp [m]
  have hchern_ne : strictPiecewiseLinearFirstChernHom affinePlaneFan ψ ≠ 0 := by
    intro h0
    have hsf := strictPiecewiseLinearFirstChernHom_injective affinePlaneFan
      (h0.trans (map_zero _).symm)
    have hv := DFunLike.congr_fun hsf ⟨(1, 1), hdiag⟩
    rw [hψ_val, Fan.SupportFunction.zero_apply] at hv
    norm_num at hv
  have hlog_ne : logTautologicalExpTruncated 0 4 K 2
      (stratumBasis (DecoratedStratum.mk Γ)) f ≠ 0 := by
    intro h0
    let p := (ofFanRealizationEquiv affinePlaneFan).symm ⟨(1, 1), hdiag⟩
    have hv := congrArg (logTautologicalEvalPairing 0 4 K (DecoratedStratum.mk Γ) p) h0
    rw [map_zero, logTautologicalExpTruncated_pairing, stratumBasis_def,
      Finsupp.single_eq_same, Rat.cast_one, one_mul, evalTruncatedExp_truncatedExpElement] at hv
    have hfp : f p = -1 := by
      dsimp only [f, p]
      rw [piecewisePolynomialRingOfFanEquiv_symm_apply, Equiv.apply_symm_apply,
        Fan.SupportFunction.toStrictPiecewisePolynomial_apply, hψ_val]
    rw [hfp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hv
    norm_num at hv
  refine ⟨hbal, isAStabilityTropicalSlope_treePotentialCharacter Γ.graph hb 0 A 0, hflow,
    fun Φ x hx ↦ ?_, ⟨Φ_tree, htree_nonempty⟩, hchern_ne,
    piecewiseLinearCourant_logDRSubdivision_class affinePlaneBlowUpFan_isSubdivision
      isRegular_affinePlaneBlowUpFan ψ,
    hlog_ne, truncatedExpElement_mul_neg 2 (1 : ℝ)⟩
  rw [tropicalTreeSupportFunction_apply, Fin.sum_univ_one]
  have hp0 : hT.treePath (0 : Fin 2) (1 : Fin 2) 0 = 1 := by
    have := congrFun hpath01 0; simpa using this
  change (((treeEdgeFlow Γ.graph 0 A 0 *
    hT.treePath (0 : Fin 2) (1 : Fin 2) 0 : ℤ) : ℝ)) * x.1 0 = -2
  rw [hflow, hp0, hx]
  norm_num

/-- Sharpness witness capturing strict boundaries across stability, tropical slope balancing,
and truncated exponential degree cutoff. -/
private theorem logDR_sharpness_witness :
    ¬ (rosePrestableGraph 0 2).graph.toDualGraph.IsStable ∧
      (rosePrestableGraph 1 1).graph.toDualGraph.IsStable ∧
      ¬ IsAStabilityTropicalSlope (twoVertexTreeGraph 4 {0, 1}).graph 0 ![1, 1, -1, -1]
        (fun _ ↦ 0) ∧
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
        (Polynomial.X : Polynomial ℚ)) ^ 2 ≠ 0) ∧
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
        (Polynomial.X : Polynomial ℚ)) ^ 3 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isStable_rosePrestableGraph_iff]; omega
  · rw [isStable_rosePrestableGraph_iff]; omega
  · intro h
    have h0 := h 0 (fun _ ↦ 1)
    rw [sub_self, AddMonoidHom.zero_apply, twoVertexTree4_flow_eq] at h0
    norm_num at h0
  · intro h0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff] at h0
    have hc := h0 2 (by decide)
    rw [Polynomial.coeff_X_pow_self] at hc
    exact one_ne_zero hc
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl

end Witnesses

end PaperLib.AlgebraicGeometry.Enumerative
