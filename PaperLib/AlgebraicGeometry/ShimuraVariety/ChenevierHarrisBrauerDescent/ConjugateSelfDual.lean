/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.RingTheory.Semisimple.Trace.Basic

/-!
# Conjugate Self-Duality and the Bellaïche–Chenevier Sign Dichotomy

Conjugate self-duality for linear and jointly continuous representations with respect to a group
automorphism `c : G ≃* G` and multiplier character `μ : G →* kˣ`, reciprocal characteristic
polynomial identities, Brauer–Nesbitt descent from dense subsets, and the Bellaïche–Chenevier
pairing uniqueness and sign dichotomy.

All results are proved using standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped MonoidAlgebra Polynomial Matrix

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent

/-! ### Section 1: Conjugate Representations and Conjugate Self-Duality -/

section ConjugateRep

variable {k : Type*} {G : Type*} {V : Type*}
  [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The conjugate representation `ρ ∘ c` obtained by precomposing `ρ` with `c : G ≃* G`. -/
def conjugateRep (c : G ≃* G) (ρ : Representation k G V) : Representation k G V :=
  ρ.comp c.toMonoidHom

/-- Evaluation of `conjugateRep c ρ` at a group element. -/
theorem conjugateRep_apply (c : G ≃* G) (ρ : Representation k G V) (g : G) :
    conjugateRep c ρ g = ρ (c g) := by rfl

/-- Action of `conjugateRep c ρ` on a vector. -/
theorem conjugateRep_apply_apply (c : G ≃* G) (ρ : Representation k G V) (g : G) (v : V) :
    conjugateRep c ρ g v = ρ (c g) v := by rfl

/-- Conjugating by the identity automorphism leaves a representation unchanged. -/
@[simp]
theorem conjugateRep_refl (ρ : Representation k G V) :
    conjugateRep (MulEquiv.refl G) ρ = ρ := by ext g v; rfl

/-- Iterated conjugation composes the automorphisms. -/
@[simp]
theorem conjugateRep_comp (c₁ c₂ : G ≃* G) (ρ : Representation k G V) :
    conjugateRep c₁ (conjugateRep c₂ ρ) = conjugateRep (c₁.trans c₂) ρ := by ext g v; rfl

/-- Jointly continuous conjugate representation along a continuous monoid automorphism `c`. -/
def continuousConjugateRep [TopologicalSpace G] [TopologicalSpace V]
    (c : G ≃* G) (hc : Continuous c) (ρ : TauCeti.ContinuousRep G k V) :
    TauCeti.ContinuousRep G k V where
  toRepresentation := conjugateRep c ρ.toRepresentation
  continuous_action := ρ.continuous_action.comp (hc.prodMap continuous_id)

/-- The underlying representation of `continuousConjugateRep` is `conjugateRep`. -/
@[simp]
theorem toRepresentation_continuousConjugateRep [TopologicalSpace G] [TopologicalSpace V]
    (c : G ≃* G) (hc : Continuous c) (ρ : TauCeti.ContinuousRep G k V) :
    (continuousConjugateRep c hc ρ).toRepresentation = conjugateRep c ρ.toRepresentation := by rfl

/-- Evaluation of `continuousConjugateRep` at a group element. -/
theorem continuousConjugateRep_apply [TopologicalSpace G] [TopologicalSpace V]
    (c : G ≃* G) (hc : Continuous c) (ρ : TauCeti.ContinuousRep G k V) (g : G) :
    continuousConjugateRep c hc ρ g = ρ (c g) := by rfl

end ConjugateRep

section ConjugateRepRing

variable {k : Type*} {G : Type*} {V : Type*}
  [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- Trace of a conjugate representation at `g` equals the trace of `ρ (c g)`. -/
theorem trace_conjugateRep (c : G ≃* G) (ρ : Representation k G V) (g : G) :
    LinearMap.trace k V (conjugateRep c ρ g) = LinearMap.trace k V (ρ (c g)) := by rfl

/-- Characteristic polynomial of a conjugate representation at `g`. -/
theorem charpoly_conjugateRep [Module.Free k V] [Module.Finite k V]
    (c : G ≃* G) (ρ : Representation k G V) (g : G) :
    (conjugateRep c ρ g).charpoly = (ρ (c g)).charpoly := by rfl

end ConjugateRepRing

section ConjugateSelfDualDefs

variable {k : Type*} {G : Type*} {V : Type*}
  [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- `ρ` is `(c, μ)`-conjugate self-dual if `conjugateRep c ρ` is isomorphic to
`Representation.charTwist μ ρ.dual`. -/
def IsConjugateSelfDual (c : G ≃* G) (μ : G →* kˣ) (ρ : Representation k G V) : Prop :=
  Nonempty ((conjugateRep c ρ).Equiv (Representation.charTwist μ ρ.dual))

/-- Characterization of `IsConjugateSelfDual`. -/
theorem isConjugateSelfDual_iff (c : G ≃* G) (μ : G →* kˣ) (ρ : Representation k G V) :
    IsConjugateSelfDual c μ ρ ↔
      Nonempty ((conjugateRep c ρ).Equiv (Representation.charTwist μ ρ.dual)) := by rfl

/-- A `(c, μ)`-conjugate self-dual pairing is a nondegenerate bilinear form `B` on `V` satisfying
`B (ρ g x) (ρ (c g) y) = (μ g : k) * B x y`. -/
def IsConjugateSelfDualPairing (c : G ≃* G) (μ : G →* kˣ) (ρ : Representation k G V)
    (B : LinearMap.BilinForm k V) : Prop :=
  B.Nondegenerate ∧ ∀ g x y, B (ρ g x) (ρ (c g) y) = (μ g : k) * B x y

/-- Characterization of `IsConjugateSelfDualPairing`. -/
theorem isConjugateSelfDualPairing_iff (c : G ≃* G) (μ : G →* kˣ) (ρ : Representation k G V)
    (B : LinearMap.BilinForm k V) :
    IsConjugateSelfDualPairing c μ ρ B ↔
      B.Nondegenerate ∧ ∀ g x y, B (ρ g x) (ρ (c g) y) = (μ g : k) * B x y := by rfl

end ConjugateSelfDualDefs

/-! ### Section 2: Reciprocal-Scaled Characteristic Polynomial and Dual Trace Identities -/

section ReciprocalPolynomial

variable {k : Type*}

/-- The scaled reciprocal polynomial `∑_{i=0}^{deg P} (P.coeff i * m ^ i) * X ^ (deg P - i)`. -/
noncomputable def reciprocalScale [Semiring k] (m : k) (P : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial (P.natDegree - i) (P.coeff i * m ^ i)

/-- Coefficient formula for `reciprocalScale`. -/
theorem coeff_reciprocalScale [Semiring k] (m : k) (P : k[X]) (j : ℕ) :
    (reciprocalScale m P).coeff j =
      if j ≤ P.natDegree then P.coeff (P.natDegree - j) * m ^ (P.natDegree - j) else 0 := by
  rw [reciprocalScale, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with hj
  · rw [Finset.sum_eq_single (P.natDegree - j)]
    · rw [Nat.sub_sub_self hj]; simp
    · intro i hi hne
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      exact Finsupp.single_eq_of_ne (by omega)
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · exact Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      exact Finsupp.single_eq_of_ne (by omega)

/-- The degree-`P.natDegree` coefficient of `reciprocalScale m P` is `P.coeff 0`. -/
@[simp]
theorem coeff_natDegree_reciprocalScale [Semiring k] (m : k) (P : k[X]) :
    (reciprocalScale m P).coeff P.natDegree = P.coeff 0 := by
  rw [coeff_reciprocalScale]; simp

/-- Monic normalized reciprocal-scaled characteristic polynomial
`C (P.coeff 0)⁻¹ * reciprocalScale m P`. -/
noncomputable def reciprocalCharpoly [Field k] (m : k) (P : k[X]) : k[X] :=
  Polynomial.C (P.coeff 0)⁻¹ * reciprocalScale m P

/-- Coefficient formula for `reciprocalCharpoly`. -/
theorem coeff_reciprocalCharpoly [Field k] (m : k) (P : k[X]) (j : ℕ) :
    (reciprocalCharpoly m P).coeff j =
      if j ≤ P.natDegree then
        (P.coeff 0)⁻¹ * (P.coeff (P.natDegree - j) * m ^ (P.natDegree - j))
      else 0 := by
  rw [reciprocalCharpoly, Polynomial.coeff_C_mul, coeff_reciprocalScale]
  split_ifs <;> simp

/-- When `P.coeff 0 ≠ 0`, `reciprocalCharpoly m P` has the same `natDegree` as `P`. -/
theorem natDegree_reciprocalCharpoly [Field k] (m : k) {P : k[X]} (h0 : P.coeff 0 ≠ 0) :
    (reciprocalCharpoly m P).natDegree = P.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_reciprocalCharpoly, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hj))]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_reciprocalCharpoly]
    simp [inv_mul_cancel₀ h0]

/-- When `P.coeff 0 ≠ 0`, `reciprocalCharpoly m P` is monic. -/
theorem monic_reciprocalCharpoly [Field k] (m : k) {P : k[X]} (h0 : P.coeff 0 ≠ 0) :
    (reciprocalCharpoly m P).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_reciprocalCharpoly m h0,
    coeff_reciprocalCharpoly]
  simp [inv_mul_cancel₀ h0]

/-- The degree `P.natDegree - 1` coefficient of `reciprocalCharpoly m P` when `1 ≤ P.natDegree`. -/
theorem coeff_natDegree_sub_one_reciprocalCharpoly [Field k] (m : k) {P : k[X]}
    (hdeg : 1 ≤ P.natDegree) :
    (reciprocalCharpoly m P).coeff (P.natDegree - 1) = (P.coeff 0)⁻¹ * (P.coeff 1 * m) := by
  rw [coeff_reciprocalCharpoly, ite_eq_left_iff.mpr (fun h => absurd (Nat.sub_le _ _) h)]
  have hsub : P.natDegree - (P.natDegree - 1) = 1 := by omega
  rw [hsub, pow_one]

end ReciprocalPolynomial

section TraceAndCharpolyDual

private theorem toMatrix_dualMap_eq_transpose {k V ι : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (f : Module.End k V) :
    LinearMap.toMatrix b.dualBasis b.dualBasis f.dualMap = (LinearMap.toMatrix b b f)ᵀ := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply, Module.Basis.dualBasis_repr,
    LinearMap.dualMap_apply]
  change (b.dualBasis j) (f (b i)) = b.repr (f (b i)) j
  rw [Module.Basis.dualBasis_apply]

/-- The trace of the dual of a linear endomorphism equals the trace of the endomorphism. -/
theorem trace_dualMap {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) :
    LinearMap.trace k (Module.Dual k V) f.dualMap = LinearMap.trace k V f := by
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace k b.dualBasis, LinearMap.trace_eq_matrix_trace k b,
    toMatrix_dualMap_eq_transpose, Matrix.trace_transpose]

/-- The characteristic polynomial of the dual of an endomorphism equals that of the
endomorphism. -/
theorem charpoly_dualMap {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) :
    f.dualMap.charpoly = f.charpoly := by
  let b := Module.finBasis k V
  rw [← LinearMap.charpoly_toMatrix f.dualMap b.dualBasis,
    ← LinearMap.charpoly_toMatrix f b,
    toMatrix_dualMap_eq_transpose, Matrix.charpoly_transpose]

/-- Trace of the character-twisted dual representation `Representation.charTwist μ ρ.dual`. -/
theorem trace_charTwist_dual {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (μ : G →* kˣ) (ρ : Representation k G V) (g : G) :
    LinearMap.trace k (Module.Dual k V) (Representation.charTwist μ ρ.dual g) =
      (μ g : k) * LinearMap.trace k V (ρ g⁻¹) := by
  rw [Representation.charTwist_apply, map_smul, smul_eq_mul]
  change (μ g : k) * LinearMap.trace k (Module.Dual k V) (ρ g⁻¹).dualMap = _
  rw [trace_dualMap]

private theorem det_C_smul_one_sub_X_mul_map_C {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ}
    (m : k) (A : Matrix (Fin n) (Fin n) k) :
    (Matrix.scalar (Fin n) (Polynomial.C m) -
        Matrix.scalar (Fin n) Polynomial.X * A.map Polynomial.C).det =
      reciprocalScale m A.charpoly := by
  apply Polynomial.toLaurent_injective
  let ψ : k[X] →+* LaurentPolynomial k :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.C m * LaurentPolynomial.T (-1))
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hRHS :
      Polynomial.toLaurent (reciprocalScale m A.charpoly) =
        LaurentPolynomial.T (n : ℤ) * ψ A.charpoly := by
    rw [reciprocalScale, map_sum, hdeg]
    conv_rhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow A.charpoly, hdeg, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X, map_mul, map_pow]
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_pow]
    have hpow : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial k) ^ i =
        LaurentPolynomial.T (-(i : ℤ)) := by
      rw [LaurentPolynomial.T_pow]; congr 1; ring
    have hpow2 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial k) ^ (n - i) =
        LaurentPolynomial.T ((n - i : ℕ) : ℤ) := by
      rw [LaurentPolynomial.T_pow]; simp
    have hT : (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial k) *
        LaurentPolynomial.T (-(i : ℤ)) = LaurentPolynomial.T ((n - i : ℕ) : ℤ) := by
      rw [← LaurentPolynomial.T_add]; congr 1; omega
    rw [hpow, hpow2, ← hT]; ring
  rw [hRHS]
  let M : Matrix (Fin n) (Fin n) (LaurentPolynomial k) :=
    Matrix.scalar (Fin n) (LaurentPolynomial.C m * LaurentPolynomial.T (-1)) -
      A.map LaurentPolynomial.C
  have hLHS :
      Polynomial.toLaurent
          (Matrix.scalar (Fin n) (Polynomial.C m) -
            Matrix.scalar (Fin n) Polynomial.X * A.map Polynomial.C).det =
        ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial k) • M).det := by
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have hTT : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial k) *
          LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      calc
        LaurentPolynomial.C m - LaurentPolynomial.T 1 * LaurentPolynomial.C (A i i)
          = LaurentPolynomial.C m * 1 - LaurentPolynomial.T 1 * LaurentPolynomial.C (A i i) := by
            ring
        _ = LaurentPolynomial.C m * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) -
              LaurentPolynomial.T 1 * LaurentPolynomial.C (A i i) := by rw [hTT]
        _ = LaurentPolynomial.T 1 *
              (LaurentPolynomial.C m * LaurentPolynomial.T (-1) - LaurentPolynomial.C (A i i)) := by
            ring
    · simp only [hij, ite_false, zero_sub, map_neg, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X, mul_neg]
  rw [hLHS, Matrix.det_smul, Fintype.card_fin, LaurentPolynomial.T_pow, mul_one]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, map_sub]
  by_cases hij : i = j
  · subst hij; simp [ψ]
  · simp [hij, ψ]

private theorem charpoly_smul_inv_matrix {k : Type*} [Field k] {n : ℕ}
    (m : k) (A : Matrix (Fin n) (Fin n) k) (hA : IsUnit A.det) :
    (m • A⁻¹).charpoly = reciprocalCharpoly m A.charpoly := by
  have hcoeff0 : A.charpoly.coeff 0 = (-1 : k) ^ n * A.det := by
    have h := Matrix.det_eq_sign_charpoly_coeff A
    rw [Fintype.card_fin] at h
    calc
      A.charpoly.coeff 0 = (-1 : k) ^ n * ((-1 : k) ^ n * A.charpoly.coeff 0) := by
        rw [← mul_assoc, ← mul_pow]; simp
      _ = (-1 : k) ^ n * A.det := by rw [← h]
  have hcoeff0_ne : A.charpoly.coeff 0 ≠ 0 := by
    rw [hcoeff0]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA.ne_zero
  have hmul :
      Polynomial.C A.det * (m • A⁻¹).charpoly =
        (-1 : k[X]) ^ n * reciprocalScale m A.charpoly := by
    rw [← det_C_smul_one_sub_X_mul_map_C, Matrix.charpoly, Matrix.charmatrix]
    have hCdet : Polynomial.C A.det = (A.map Polynomial.C).det := by rw [RingHom.map_det]; rfl
    rw [hCdet, ← Matrix.det_mul]
    have h1 : A.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X =
        Matrix.scalar (Fin n) Polynomial.X * A.map Polynomial.C :=
      (Algebra.commutes Polynomial.X (A.map Polynomial.C)).symm
    have h2 : A.map Polynomial.C * Polynomial.C.mapMatrix (m • A⁻¹) =
        Matrix.scalar (Fin n) (Polynomial.C m) := by
      have hsmul : A * (m • A⁻¹) = m • (1 : Matrix (Fin n) (Fin n) k) := by
        rw [Matrix.mul_smul, Matrix.mul_nonsing_inv A hA]
      change A.map Polynomial.C * (m • A⁻¹).map Polynomial.C = _
      rw [← Matrix.map_mul, hsmul]
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
    have hmat :
        A.map Polynomial.C *
            (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (m • A⁻¹)) =
          -(Matrix.scalar (Fin n) (Polynomial.C m) -
            Matrix.scalar (Fin n) Polynomial.X * A.map Polynomial.C) := by
      rw [mul_sub, neg_sub, h1, h2]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
  have hkey :
      Polynomial.C (A.charpoly.coeff 0) * (m • A⁻¹).charpoly = reciprocalScale m A.charpoly := by
    rw [hcoeff0, map_mul, map_pow, map_neg, map_one, mul_assoc, hmul, ← mul_assoc, ← mul_pow]; simp
  rw [reciprocalCharpoly, ← hkey, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoeff0_ne,
    map_one, one_mul]

/-- The characteristic polynomial of the character-twisted dual representation equals the
reciprocal-scaled characteristic polynomial of `ρ g`. -/
theorem charpoly_charTwist_dual {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (μ : G →* kˣ) (ρ : Representation k G V) (g : G) :
    (Representation.charTwist μ ρ.dual g).charpoly =
      reciprocalCharpoly (μ g : k) (ρ g).charpoly := by
  have h1 : Representation.charTwist μ ρ.dual g = ((μ g : k) • (ρ g⁻¹)).dualMap := by
    ext f v
    simp only [Representation.charTwist_apply, LinearMap.smul_apply, smul_eq_mul,
      Representation.dual_apply, LinearMap.dualMap_apply]
    rw [map_smul, smul_eq_mul]; rfl
  rw [h1, charpoly_dualMap]
  let b := Module.finBasis k V
  rw [← LinearMap.charpoly_toMatrix ((μ g : k) • (ρ g⁻¹)) b,
    ← LinearMap.charpoly_toMatrix (ρ g) b, map_smul]
  set A := LinearMap.toMatrix b b (ρ g)
  set B := LinearMap.toMatrix b b (ρ g⁻¹)
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b b (ρ g * ρ g⁻¹) = 1
    rw [← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]
  have hA : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
  rw [(Matrix.inv_eq_right_inv hAB).symm]
  exact charpoly_smul_inv_matrix (μ g : k) A hA

/-- Two endomorphisms of a finite-dimensional vector space with equal characteristic polynomials
have equal traces. -/
theorem trace_eq_of_charpoly_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {f g : Module.End k V} (h : f.charpoly = g.charpoly) :
    LinearMap.trace k V f = LinearMap.trace k V g := by
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k b]
  by_cases hn : Module.finrank k V = 0
  · simp [Matrix.trace, hn]
  · have : Nonempty (Fin (Module.finrank k V)) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hM : (LinearMap.toMatrix b b f).charpoly = (LinearMap.toMatrix b b g).charpoly := by
      rw [LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, h]
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hM]

end TraceAndCharpolyDual

/-! ### Section 3: Global Conjugate Self-Duality from Dense Characteristic Polynomials -/

section SemisimplicityAndDensity

private theorem isSemisimpleModule_asModule_conjugateRep {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (c : G ≃* G) (ρ : Representation k G V)
    (hss : IsSemisimpleModule k[G] ρ.asModule) :
    IsSemisimpleModule k[G] (conjugateRep c ρ).asModule := by
  rw [isSemisimpleModule_iff] at hss ⊢
  refine ⟨fun U => ?_⟩
  let eC := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := conjugateRep c ρ)
  let eR := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let U₀ : Subrepresentation ρ :=
    { toSubmodule := (eC.symm U).toSubmodule
      apply_mem_toSubmodule := fun g v hv => by
        simpa [conjugateRep_apply] using (eC.symm U).apply_mem_toSubmodule (c.symm g) hv }
  obtain ⟨W₁, hW₁⟩ := hss.exists_isCompl (eR U₀)
  let W₀ : Subrepresentation (conjugateRep c ρ) :=
    { toSubmodule := (eR.symm W₁).toSubmodule
      apply_mem_toSubmodule := fun g v hv => (eR.symm W₁).apply_mem_toSubmodule (c g) hv }
  refine ⟨eC W₀, ?_⟩
  have h1 : IsCompl U₀ (eR.symm W₁) := by
    rw [← eR.apply_symm_apply W₁] at hW₁
    exact eR.isCompl_iff.mpr hW₁
  have hcompl_rep : IsCompl (eC.symm U) W₀ := by
    constructor
    · rw [disjoint_iff]
      apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_inf]
      exact congrArg Subrepresentation.toSubmodule h1.disjoint.eq_bot
    · rw [codisjoint_iff]
      apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_sup]
      exact congrArg Subrepresentation.toSubmodule h1.codisjoint.eq_top
  rw [← eC.apply_symm_apply U]
  exact eC.isCompl_iff.mp hcompl_rep

private theorem dualAnnihilator_dualCoannihilator_eq_self {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (U₀ : Submodule k (Module.Dual k V)) :
    U₀.dualCoannihilator.dualAnnihilator = U₀ := by
  apply le_antisymm
  · intro f hf
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U₀), Submodule.mem_dualCoannihilator]
    intro Φ hΦ
    obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective Φ
    rw [Submodule.mem_dualAnnihilator] at hΦ hf
    have hv : v ∈ U₀.dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]; exact fun g hg => hΦ g hg
    exact hf v hv
  · intro f hf
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    exact hv f hf

private theorem isSemisimpleModule_asModule_dual {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (hss : IsSemisimpleModule k[G] ρ.asModule) :
    IsSemisimpleModule k[G] ρ.dual.asModule := by
  rw [isSemisimpleModule_iff] at hss ⊢
  refine ⟨fun U => ?_⟩
  let eD := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ.dual)
  let eR := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let U_rep := eD.symm U; let U₀ := U_rep.toSubmodule
  let W_rep : Subrepresentation ρ :=
    { toSubmodule := U₀.dualCoannihilator
      apply_mem_toSubmodule := fun g v hv => by
        rw [Submodule.mem_dualCoannihilator] at hv ⊢
        intro f hf
        simpa [Representation.dual_apply, Module.Dual.transpose_apply] using
          hv (ρ.dual g⁻¹ f) (U_rep.apply_mem_toSubmodule g⁻¹ hf) }
  obtain ⟨W'₁, hcompl₁⟩ := hss.exists_isCompl (eR W_rep)
  let W'_rep := eR.symm W'₁
  have hcompl_rep : IsCompl W_rep W'_rep := by
    rw [← eR.apply_symm_apply W'₁] at hcompl₁; exact eR.isCompl_iff.mpr hcompl₁
  have hcompl_V : IsCompl U₀.dualCoannihilator W'_rep.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hcompl_rep.disjoint.eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hcompl_rep.codisjoint.eq_top)⟩
  let U'_rep : Subrepresentation ρ.dual :=
    { toSubmodule := W'_rep.toSubmodule.dualAnnihilator
      apply_mem_toSubmodule := fun g f hf => by
        rw [Submodule.mem_dualAnnihilator] at hf ⊢
        intro v hv
        simpa [Representation.dual_apply, Module.Dual.transpose_apply] using
          hf (ρ g⁻¹ v) (W'_rep.apply_mem_toSubmodule g⁻¹ hv) }
  refine ⟨eD U'_rep, ?_⟩
  have hcompl_dual : IsCompl U_rep U'_rep := by
    constructor
    · rw [disjoint_iff]; apply Subrepresentation.toSubmodule_injective
      change U_rep.toSubmodule ⊓ U'_rep.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]; intro f ⟨hfU, hfU'⟩; ext v
      have hv : v ∈ U₀.dualCoannihilator ⊔ W'_rep.toSubmodule := by
        rw [hcompl_V.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rw [Submodule.mem_dualCoannihilator] at hv₁
      change f ∈ W'_rep.toSubmodule.dualAnnihilator at hfU'
      rw [Submodule.mem_dualAnnihilator] at hfU'
      simp [hv₁ f hfU, hfU' v₂ hv₂]
    · rw [codisjoint_iff]; apply Subrepresentation.toSubmodule_injective
      change U_rep.toSubmodule ⊔ U'_rep.toSubmodule = ⊤
      rw [Submodule.eq_top_iff']; intro f
      let p : V →ₗ[k] V := U₀.dualCoannihilator.subtype.comp
        (U₀.dualCoannihilator.projectionOnto W'_rep.toSubmodule hcompl_V)
      let f₁ := f.comp p; let f₂ := f - f₁
      have hf₁ : f₁ ∈ W'_rep.toSubmodule.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]; intro v hv
        simp only [f₁, p, LinearMap.comp_apply, Submodule.coe_subtype]
        have hp := Submodule.projectionOnto_apply_right hcompl_V ⟨v, hv⟩
        change f ↑((U₀.dualCoannihilator.projectionOnto W'_rep.toSubmodule hcompl_V)
          (⟨v, hv⟩ : W'_rep.toSubmodule)) = 0
        rw [hp]; simp
      have hf₂ : f₂ ∈ U₀ := by
        rw [← dualAnnihilator_dualCoannihilator_eq_self U₀, Submodule.mem_dualAnnihilator]
        intro v hv
        simp only [f₂, f₁, p, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        have hp := Submodule.projectionOnto_apply_left hcompl_V ⟨v, hv⟩
        change f v - f ↑((U₀.dualCoannihilator.projectionOnto W'_rep.toSubmodule hcompl_V)
          (⟨v, hv⟩ : U₀.dualCoannihilator)) = 0
        rw [hp]; simp
      have hsum : f = f₂ + f₁ := by ext v; simp [f₂]
      rw [hsum]; exact Submodule.add_mem_sup hf₂ hf₁
  rw [← eD.apply_symm_apply U]; exact eD.isCompl_iff.mp hcompl_dual

private theorem isSemisimpleModule_asModule_charTwist {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (μ : G →* kˣ) (ρ : Representation k G V)
    (hss : IsSemisimpleModule k[G] ρ.asModule) :
    IsSemisimpleModule k[G] (Representation.charTwist μ ρ).asModule := by
  rw [isSemisimpleModule_iff] at hss ⊢
  let e : Submodule k[G] (Representation.charTwist μ ρ).asModule ≃o Submodule k[G] ρ.asModule :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso
        (ρ := Representation.charTwist μ ρ)).symm.trans
      ((Representation.subrepresentationCharTwistOrderIso μ ρ).trans
        (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)))
  refine ⟨fun U => ?_⟩
  obtain ⟨W, hW⟩ := hss.exists_isCompl (e U)
  refine ⟨e.symm W, ?_⟩
  rw [← e.apply_symm_apply W] at hW
  exact e.isCompl_iff.mpr hW

private theorem trace_lsmul_asModule_single {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (g : G) :
    LinearMap.trace k ρ.asModule
        (Algebra.lsmul k k ρ.asModule (MonoidAlgebra.single g (1 : k) : k[G])) =
      LinearMap.trace k V (ρ g) := by
  let e : ρ.asModule ≃ₗ[k] V := ρ.asModuleEquiv
  have hconj :
      e.conj (Algebra.lsmul k k ρ.asModule (MonoidAlgebra.single g (1 : k) : k[G])) = ρ g := by
    ext v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change e ((MonoidAlgebra.single g (1 : k) : k[G]) • e.symm v) = ρ g v
    have hsmul : (MonoidAlgebra.single g (1 : k) : k[G]) • e.symm v = e.symm (ρ g v) := by
      change ρ.asAlgebraHom (MonoidAlgebra.single g (1 : k)) (e.symm v) = _
      rw [Representation.asAlgebraHom_single, one_smul]; rfl
    rw [hsmul, LinearEquiv.apply_symm_apply]
  rw [← hconj, LinearMap.trace_conj']

private theorem nonempty_equiv_of_nonempty_asModule_linearEquiv {k G V W : Type*}
    [CommRing k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (h : Nonempty (ρ.asModule ≃ₗ[k[G]] σ.asModule)) :
    Nonempty (ρ.Equiv σ) := by
  rcases h with ⟨e⟩
  let e_lin : V ≃ₗ[k] W :=
    ρ.asModuleEquiv.symm.trans ((e.restrictScalars k).trans σ.asModuleEquiv)
  refine ⟨Representation.Equiv.mk e_lin fun g => ?_⟩
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e_lin, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply]
  have h1 : ρ.asModuleEquiv.symm (ρ g v) =
      (MonoidAlgebra.single g (1 : k) : k[G]) • ρ.asModuleEquiv.symm v := by
    change _ = ρ.asAlgebraHom (MonoidAlgebra.single g (1 : k)) (ρ.asModuleEquiv.symm v)
    rw [Representation.asAlgebraHom_single, one_smul]; rfl
  have h2 :
      σ.asModuleEquiv ((MonoidAlgebra.single g (1 : k) : k[G]) • e (ρ.asModuleEquiv.symm v)) =
        σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v))) := by
    change σ.asModuleEquiv (σ.asAlgebraHom (MonoidAlgebra.single g (1 : k)) _) = _
    rw [Representation.asAlgebraHom_single, one_smul]; rfl
  rw [h1, map_smul, h2]

private theorem continuous_finset_sum_aux {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Over a topological ring `k`, `g ↦ LinearMap.trace k V (ρ g)` is continuous for any
finite-dimensional jointly continuous representation carrying the `k`-module topology. -/
@[fun_prop]
theorem continuous_trace {k G V : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Monoid G] [TopologicalSpace G] [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [IsModuleTopology k V] [FiniteDimensional k V] (ρ : TauCeti.ContinuousRep G k V) :
    Continuous (fun g => LinearMap.trace k V (ρ g)) := by
  let b := Module.finBasis k V
  have htr :
      (fun g => LinearMap.trace k V (ρ g)) =
        fun g => ∑ i : Fin (Module.finrank k V), b.dualBasis i (ρ g (b i)) := by
    ext g
    rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.toMatrix_apply]
  rw [htr]
  refine continuous_finset_sum_aux _ _ fun i _ => ?_
  exact (IsModuleTopology.continuous_of_linearMap (b.dualBasis i)).comp (ρ.continuous_orbit (b i))

/-- Global conjugate self-duality from trace equality on a dense subset, given continuity of
`g ↦ LinearMap.trace k V (ρ g)`. -/
theorem isConjugateSelfDual_of_dense_trace_of_continuous_trace
    {k G V : Type*} [Field k] [CharZero k] [TopologicalSpace k] [T2Space k] [ContinuousMul k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [FiniteDimensional k V]
    (ρ : TauCeti.ContinuousRep G k V)
    (hss : ρ.toRepresentation.IsSemisimpleRepresentation)
    (c : G ≃* G) (hc : Continuous c)
    (μ : G →* kˣ) (hμ : Continuous fun g => (μ g : k))
    (htrace : Continuous fun g => LinearMap.trace k V (ρ g))
    {S : Set G} (hS : Dense S)
    (hEq : ∀ g ∈ S,
      LinearMap.trace k V (ρ (c g)) = (μ g : k) * LinearMap.trace k V (ρ g⁻¹)) :
    IsConjugateSelfDual c μ ρ.toRepresentation := by
  have hEq_all :
      ∀ g : G, LinearMap.trace k V (ρ (c g)) = (μ g : k) * LinearMap.trace k V (ρ g⁻¹) :=
    congrFun (Continuous.ext_on hS (htrace.comp hc) (hμ.mul (htrace.comp continuous_inv)) hEq)
  let ρ₁ := conjugateRep c ρ.toRepresentation
  let ρ₂ := Representation.charTwist μ ρ.toRepresentation.dual
  have hss₀ : IsSemisimpleModule k[G] ρ.toRepresentation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss
  have : IsSemisimpleModule k[G] ρ₁.asModule :=
    isSemisimpleModule_asModule_conjugateRep c ρ.toRepresentation hss₀
  have : IsSemisimpleModule k[G] ρ₂.asModule :=
    isSemisimpleModule_asModule_charTwist μ ρ.toRepresentation.dual
      (isSemisimpleModule_asModule_dual ρ.toRepresentation hss₀)
  have : FiniteDimensional k ρ₁.asModule := Module.Finite.equiv ρ₁.asModuleEquiv.symm
  have : FiniteDimensional k ρ₂.asModule := Module.Finite.equiv ρ₂.asModuleEquiv.symm
  have hrepTrace :
      ∀ a : k[G], LinearMap.trace k ρ₁.asModule (Algebra.lsmul k k ρ₁.asModule a) =
        LinearMap.trace k ρ₂.asModule (Algebra.lsmul k k ρ₂.asModule a) := by
    have hlin : (LinearMap.trace k ρ₁.asModule).comp
        (Algebra.lsmul k k ρ₁.asModule (A := k[G])).toLinearMap =
        (LinearMap.trace k ρ₂.asModule).comp
          (Algebra.lsmul k k ρ₂.asModule (A := k[G])).toLinearMap := by
      apply MonoidAlgebra.lhom_ext'
      intro g; ext
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, MonoidAlgebra.lsingle_apply]
      rw [trace_lsmul_asModule_single, trace_lsmul_asModule_single]
      change LinearMap.trace k V (ρ (c g)) =
        LinearMap.trace k (Module.Dual k V) (Representation.charTwist μ ρ.toRepresentation.dual g)
      rw [trace_charTwist_dual, hEq_all g]; rfl
    exact fun a => LinearMap.congr_fun hlin a
  exact nonempty_equiv_of_nonempty_asModule_linearEquiv
    (IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := k) (A := k[G])
      ρ₁.asModule ρ₂.asModule hrepTrace)

/-- Global conjugate self-duality from trace equality on a dense subset for a finite-dimensional
semisimple continuous representation carrying the `k`-module topology. -/
theorem isConjugateSelfDual_of_dense_trace
    {k G V : Type*} [Field k] [CharZero k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsModuleTopology k V]
    [FiniteDimensional k V]
    (ρ : TauCeti.ContinuousRep G k V) (hss : ρ.toRepresentation.IsSemisimpleRepresentation)
    (c : G ≃* G) (hc : Continuous c) (μ : G →* kˣ) (hμ : Continuous fun g => (μ g : k))
    {S : Set G} (hS : Dense S)
    (hEq : ∀ g ∈ S,
      LinearMap.trace k V (ρ (c g)) = (μ g : k) * LinearMap.trace k V (ρ g⁻¹)) :
    IsConjugateSelfDual c μ ρ.toRepresentation :=
  isConjugateSelfDual_of_dense_trace_of_continuous_trace ρ hss c hc μ hμ (continuous_trace ρ)
    hS hEq

/-- Global conjugate self-duality from characteristic polynomial equality on a dense subset,
given continuity of `g ↦ LinearMap.trace k V (ρ g)`. -/
theorem isConjugateSelfDual_of_dense_charpoly_of_continuous_trace
    {k G V : Type*} [Field k] [CharZero k] [TopologicalSpace k] [T2Space k] [ContinuousMul k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [FiniteDimensional k V]
    (ρ : TauCeti.ContinuousRep G k V) (hss : ρ.toRepresentation.IsSemisimpleRepresentation)
    (c : G ≃* G) (hc : Continuous c) (μ : G →* kˣ) (hμ : Continuous fun g => (μ g : k))
    (htrace : Continuous fun g => LinearMap.trace k V (ρ g))
    {S : Set G} (hS : Dense S)
    (hEq : ∀ g ∈ S, (ρ (c g)).charpoly = reciprocalCharpoly (μ g : k) (ρ g).charpoly) :
    IsConjugateSelfDual c μ ρ.toRepresentation := by
  refine isConjugateSelfDual_of_dense_trace_of_continuous_trace ρ hss c hc μ hμ htrace hS ?_
  intro g hg
  have hcp : (ρ (c g)).charpoly = ((μ g : k) • (ρ g⁻¹)).charpoly := by
    have h1 := charpoly_charTwist_dual μ ρ.toRepresentation g
    have h2 : Representation.charTwist μ ρ.toRepresentation.dual g =
        ((μ g : k) • (ρ g⁻¹)).dualMap := by
      ext f v
      simp only [Representation.charTwist_apply, LinearMap.smul_apply, smul_eq_mul,
        Representation.dual_apply, LinearMap.dualMap_apply]
      rw [map_smul, smul_eq_mul]; rfl
    rw [hEq g hg]
    change reciprocalCharpoly (μ g : k) (ρ.toRepresentation g).charpoly = _
    rw [← h1, h2, charpoly_dualMap]
  simpa [map_smul, smul_eq_mul] using trace_eq_of_charpoly_eq hcp

/-- Global conjugate self-duality from characteristic polynomial equality on a dense subset for a
finite-dimensional semisimple continuous representation carrying the `k`-module topology. -/
theorem isConjugateSelfDual_of_dense_charpoly
    {k G V : Type*} [Field k] [CharZero k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsModuleTopology k V]
    [FiniteDimensional k V]
    (ρ : TauCeti.ContinuousRep G k V) (hss : ρ.toRepresentation.IsSemisimpleRepresentation)
    (c : G ≃* G) (hc : Continuous c) (μ : G →* kˣ) (hμ : Continuous fun g => (μ g : k))
    {S : Set G} (hS : Dense S)
    (hEq : ∀ g ∈ S, (ρ (c g)).charpoly = reciprocalCharpoly (μ g : k) (ρ g).charpoly) :
    IsConjugateSelfDual c μ ρ.toRepresentation :=
  isConjugateSelfDual_of_dense_charpoly_of_continuous_trace ρ hss c hc μ hμ (continuous_trace ρ)
    hS hEq

end SemisimplicityAndDensity

/-! ### Section 4: Bellaïche–Chenevier Bilinear Pairing Uniqueness and Sign Dichotomy -/

section BilinearPairingDichotomy

variable {k : Type*} {G : Type*} {V : Type*}
  [Field k] [Group G] [AddCommGroup V] [Module k V]

private noncomputable def equivOfPairing {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V}
    {B : LinearMap.BilinForm k V} [FiniteDimensional k V]
    (hB : IsConjugateSelfDualPairing c μ ρ B) :
    (conjugateRep c ρ).Equiv (Representation.charTwist μ ρ.dual) := by
  have hinj : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot]; exact hB.1.flip.ker_eq_bot
  have hbij : Function.Bijective B.flip :=
    ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm |>.mp hinj⟩
  refine Representation.Equiv.mk (LinearEquiv.ofBijective B.flip hbij) fun g => ?_
  ext y x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
    conjugateRep_apply, Representation.charTwist_apply, LinearMap.smul_apply, smul_eq_mul,
    Representation.dual_apply]
  have hinv := hB.2 g (ρ g⁻¹ x) y
  have hcancel : ρ g (ρ g⁻¹ x) = x := by
    change (ρ g * ρ g⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; simp
  rw [hcancel] at hinv; exact hinv

private def pairingOfEquiv {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (φ : (conjugateRep c ρ).Equiv (Representation.charTwist μ ρ.dual)) :
    LinearMap.BilinForm k V :=
  φ.toLinearMap.flip

private theorem isConjugateSelfDualPairing_pairingOfEquiv {c : G ≃* G} {μ : G →* kˣ}
    {ρ : Representation k G V} [FiniteDimensional k V]
    (φ : (conjugateRep c ρ).Equiv (Representation.charTwist μ ρ.dual)) :
    IsConjugateSelfDualPairing c μ ρ (pairingOfEquiv φ) := by
  constructor
  · have hflip : (pairingOfEquiv φ).flip = φ.toLinearMap := by ext y x; rfl
    have hflip_nd : (pairingOfEquiv φ).flip.Nondegenerate := by
      rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, hflip, LinearMap.ker_eq_bot]
      exact φ.toLinearEquiv.injective
    exact LinearMap.BilinForm.nondegenerate_flip_iff.mp hflip_nd
  · intro g x y
    change (φ (ρ (c g) y)) (ρ g x) = (μ g : k) * (φ y) x
    have hint_y := LinearMap.congr_fun (φ.isIntertwining' g) y
    simp only [LinearMap.comp_apply, conjugateRep_apply, Representation.charTwist_apply,
      LinearMap.smul_apply] at hint_y
    change (φ.toLinearMap (ρ (c g) y)) (ρ g x) = _
    rw [hint_y]
    simp only [LinearMap.smul_apply, smul_eq_mul, Representation.dual_apply]
    change (μ g : k) * (φ y) (ρ g⁻¹ (ρ g x)) = _
    have hcancel : ρ g⁻¹ (ρ g x) = x := by
      change (ρ g⁻¹ * ρ g) x = x; rw [← map_mul, inv_mul_cancel, map_one]; simp
    rw [hcancel]

/-- For a finite-dimensional representation over a field, `(c, μ)`-conjugate self-duality is
equivalent to the existence of a nondegenerate `(c, μ)`-conjugate self-dual bilinear pairing. -/
theorem isConjugateSelfDual_iff_exists_pairing [FiniteDimensional k V]
    (c : G ≃* G) (μ : G →* kˣ) (ρ : Representation k G V) :
    IsConjugateSelfDual c μ ρ ↔
      ∃ B : LinearMap.BilinForm k V, IsConjugateSelfDualPairing c μ ρ B := by
  constructor
  · rintro ⟨φ⟩; exact ⟨pairingOfEquiv φ, isConjugateSelfDualPairing_pairingOfEquiv φ⟩
  · rintro ⟨B, hB⟩; exact ⟨equivOfPairing hB⟩

private theorem exists_ne_zero_of_nondegenerate {B : LinearMap.BilinForm k V}
    [Nontrivial V] (hB : B.Nondegenerate) : ∃ x y, B x y ≠ 0 := by
  by_contra h; push Not at h
  exact hB.ne_zero (LinearMap.ext fun x => LinearMap.ext fun y => h x y)

private theorem scalar_eq_of_bilinForm_eq {B : LinearMap.BilinForm k V} [Nontrivial V]
    (hB : B.Nondegenerate) {a b : k} (h : ∀ x y, a * B x y = b * B x y) : a = b := by
  rcases exists_ne_zero_of_nondegenerate hB with ⟨x, y, hxy⟩
  exact mul_right_cancel₀ hxy (h x y)

/-- Uniqueness of `(c, μ)`-conjugate self-dual pairings up to nonzero scalar for Schur-split
representations. -/
theorem exists_unique_smul_of_isConjugateSelfDualPairing [FiniteDimensional k V]
    {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (hsplit : Module.IsSchurSplit k k[G] ρ.asModule)
    {B₁ B₂ : LinearMap.BilinForm k V}
    (hB₁ : IsConjugateSelfDualPairing c μ ρ B₁)
    (hB₂ : IsConjugateSelfDualPairing c μ ρ B₂) :
    ∃! lam : kˣ, B₂ = (lam : k) • B₁ := by
  have := hsplit.nontrivial
  have : Nontrivial V := ρ.asModuleEquiv.symm.nontrivial
  let φ₁ := equivOfPairing hB₁
  let φ₂ := equivOfPairing hB₂
  let ψ : (conjugateRep c ρ).Equiv (conjugateRep c ρ) := φ₂.trans φ₁.symm
  have hψ_comm : ∀ g : G, ∀ v : V, ψ (ρ g v) = ρ g (ψ v) := fun g v => by
    simpa [conjugateRep_apply] using LinearMap.congr_fun (ψ.isIntertwining' (c.symm g)) v
  let f : Module.End k[G] ρ.asModule :=
    { toFun := fun v => ρ.asModuleEquiv.symm (ψ (ρ.asModuleEquiv v))
      map_add' := fun u v => by simp
      map_smul' := fun a v => by
        simp only [RingHom.id_apply]
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [add_smul, map_add, map_add, map_add, ha, hb, add_smul]
        | single g r =>
          have hact : ∀ w : ρ.asModule,
              (MonoidAlgebra.single g r : k[G]) • w =
                ρ.asModuleEquiv.symm (r • ρ g (ρ.asModuleEquiv w)) := fun w => by
            change ρ.asAlgebraHom (MonoidAlgebra.single g r) w = _
            rw [Representation.asAlgebraHom_single]; rfl
          rw [hact, hact, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_smul,
            hψ_comm] }
  obtain ⟨s, hs⟩ := hsplit.exists_smul_eq f
  have hψ_smul : ∀ v : V, ψ v = s • v := fun v => by
    simpa [f] using congrArg ρ.asModuleEquiv (hs (ρ.asModuleEquiv.symm v))
  have hB₂_eq : B₂ = s • B₁ := by
    ext x y
    have hφ : φ₁ (ψ y) = φ₂ y := φ₁.apply_symm_apply (φ₂ y)
    have hφ' : φ₂ y = s • φ₁ y := by rw [← hφ, hψ_smul y, map_smul]
    have hx := LinearMap.congr_fun hφ' x
    simp only [φ₁, φ₂, equivOfPairing, Representation.Equiv.mk_apply,
      LinearMap.smul_apply, smul_eq_mul] at hx
    exact hx
  have hs_ne : s ≠ 0 := fun hs0 => by rw [hs0, zero_smul] at hB₂_eq; exact hB₂.1.ne_zero hB₂_eq
  refine ⟨Units.mk0 s hs_ne, hB₂_eq, fun lam hlam => Units.ext ?_⟩
  exact scalar_eq_of_bilinForm_eq hB₁.1 fun x y => by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun hlam x) y
    have h2 := LinearMap.congr_fun (LinearMap.congr_fun hB₂_eq x) y
    simpa using h1.symm.trans h2

/-- The twisted transpose pairing `(x, y) ↦ B y (ρ z₀ x)` attached to `B` and `z₀ : G`. -/
def twistedTransposePairing (ρ : Representation k G V) (z₀ : G) (B : LinearMap.BilinForm k V) :
    LinearMap.BilinForm k V :=
  B.flip.comp (ρ z₀) LinearMap.id

/-- Evaluation of `twistedTransposePairing` on vectors `x` and `y`. -/
theorem twistedTransposePairing_apply (ρ : Representation k G V) (z₀ : G)
    (B : LinearMap.BilinForm k V) (x y : V) :
    twistedTransposePairing ρ z₀ B x y = B y (ρ z₀ x) := by rfl

/-- If `c (c g) = z₀ * g * z₀⁻¹` and `μ (c g) = μ g`, then the twisted transpose pairing of a
`(c, μ)`-conjugate self-dual pairing is again `(c, μ)`-conjugate self-dual. -/
theorem isConjugateSelfDualPairing_twistedTransposePairing [FiniteDimensional k V]
    {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V} {z₀ : G}
    (hc2 : ∀ g, c (c g) = z₀ * g * z₀⁻¹) (hμc : ∀ g, μ (c g) = μ g)
    {B : LinearMap.BilinForm k V} (hB : IsConjugateSelfDualPairing c μ ρ B) :
    IsConjugateSelfDualPairing c μ ρ (twistedTransposePairing ρ z₀ B) := by
  constructor
  · apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have hker : ρ z₀ x ∈ LinearMap.ker B.flip := LinearMap.ext fun y => hx y
    rw [hB.1.flip.ker_eq_bot, Submodule.mem_bot] at hker
    have hcancel : ρ z₀⁻¹ (ρ z₀ x) = x := by
      change (ρ z₀⁻¹ * ρ z₀) x = x; rw [← map_mul, inv_mul_cancel, map_one]; simp
    rw [← hcancel, hker, map_zero]
  · intro g x y
    simp only [twistedTransposePairing_apply]
    have hconj : z₀ * g = c (c g) * z₀ := by rw [hc2 g, mul_assoc, inv_mul_cancel, mul_one]
    have hρ : ρ z₀ (ρ g x) = ρ (c (c g)) (ρ z₀ x) := by
      change (ρ z₀ * ρ g) x = (ρ (c (c g)) * ρ z₀) x; rw [← map_mul, ← map_mul, hconj]
    rw [hρ, hB.2 (c g) y (ρ z₀ x), hμc g]

/-- Determinant relation `lam ^ (Module.finrank k V) = LinearMap.det (ρ z₀)` for a nondegenerate
bilinear pairing satisfying `B y (ρ z₀ x) = lam * B x y`. -/
theorem pow_finrank_eq_det_of_twistedTranspose_eq [FiniteDimensional k V]
    {ρ : Representation k G V} {z₀ : G} {B : LinearMap.BilinForm k V}
    (hB : B.Nondegenerate) {lam : k} (hlam : ∀ x y, B y (ρ z₀ x) = lam * B x y) :
    lam ^ Module.finrank k V = LinearMap.det (ρ z₀) := by
  let b := Module.finBasis k V
  set M := LinearMap.BilinForm.toMatrix b B
  set A := LinearMap.toMatrix b b (ρ z₀)
  have hMA : M * A = lam • Mᵀ := by
    ext j i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, M, A,
      LinearMap.BilinForm.toMatrix_apply, LinearMap.toMatrix_apply]
    have hsum :
        ∑ r : Fin (Module.finrank k V), B (b j) (b r) * b.repr (ρ z₀ (b i)) r =
          B (b j) (ρ z₀ (b i)) := by
      have hdecomp : ∑ r : Fin (Module.finrank k V), b.repr (ρ z₀ (b i)) r • b r = ρ z₀ (b i) :=
        b.sum_repr (ρ z₀ (b i))
      conv_rhs => rw [← hdecomp, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum, hlam (b i) (b j)]
  have hdetM : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have hdetEq : M.det * A.det = lam ^ Module.finrank k V * M.det := by
    have := congrArg Matrix.det hMA
    simpa [Matrix.det_mul, Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin] using this
  rw [← LinearMap.det_toMatrix b (ρ z₀)]
  exact mul_right_cancel₀ hdetM (hdetEq.symm.trans (mul_comm _ _))

/-- **Bellaïche–Chenevier Sign Dichotomy.**
For a finite-dimensional Schur-split representation `ρ` with a `(c, μ)`-conjugate self-dual
pairing `B` (where `c² = Ad(z₀)`, `c(z₀) = z₀`, `μ ∘ c = μ`), there is a unique `lam : kˣ` with
`lam² = μ(z₀)`, `lam ^ dim(V) = det(ρ(z₀))`, `B y (ρ z₀ x) = lam * B x y`, and
`B y x = lam⁻¹ * B x (ρ z₀ y)`. -/
theorem bellaicheChenevier_sign_dichotomy [FiniteDimensional k V]
    {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (hsplit : Module.IsSchurSplit k k[G] ρ.asModule)
    {z₀ : G} (hc2 : ∀ g, c (c g) = z₀ * g * z₀⁻¹) (hcz0 : c z₀ = z₀)
    (hμc : ∀ g, μ (c g) = μ g)
    {B : LinearMap.BilinForm k V} (hB : IsConjugateSelfDualPairing c μ ρ B) :
    ∃! lam : kˣ,
      (lam : k) ^ 2 = (μ z₀ : k) ∧
      (lam : k) ^ Module.finrank k V = LinearMap.det (ρ z₀) ∧
      (∀ x y, B y (ρ z₀ x) = (lam : k) * B x y) ∧
      (∀ x y, B y x = (lam⁻¹ : k) * B x (ρ z₀ y)) := by
  have := hsplit.nontrivial
  have : Nontrivial V := ρ.asModuleEquiv.symm.nontrivial
  have hB' := isConjugateSelfDualPairing_twistedTransposePairing hc2 hμc hB
  obtain ⟨lam, hlam_eq, hlam_uniq⟩ :=
    exists_unique_smul_of_isConjugateSelfDualPairing hsplit hB hB'
  have hlam_app : ∀ x y, B y (ρ z₀ x) = (lam : k) * B x y := fun x y => by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hlam_eq x) y
    simpa [twistedTransposePairing_apply] using h
  have hlam_sq : (lam : k) ^ 2 = (μ z₀ : k) :=
    scalar_eq_of_bilinForm_eq hB.1 fun x y => by
      have h1 : B (ρ z₀ x) (ρ z₀ y) = (μ z₀ : k) * B x y := by
        have := hB.2 z₀ x y; rwa [hcz0] at this
      have h2 : B (ρ z₀ x) (ρ z₀ y) = (lam : k) ^ 2 * B x y := by
        rw [hlam_app y (ρ z₀ x), hlam_app x y]; ring
      exact h2.symm.trans h1
  have hlam_det := pow_finrank_eq_det_of_twistedTranspose_eq hB.1 hlam_app
  have hlam_inv : ∀ x y, B y x = (lam⁻¹ : k) * B x (ρ z₀ y) := fun x y => by
    rw [hlam_app y x, ← mul_assoc]; simp
  refine ⟨lam, ⟨hlam_sq, hlam_det, hlam_app, hlam_inv⟩, fun lam' ⟨_, _, hlam'_app, _⟩ => ?_⟩
  exact hlam_uniq lam' (LinearMap.ext fun x => LinearMap.ext fun y => by
    simpa [twistedTransposePairing_apply] using hlam'_app x y)

/-- When `μ(z₀) = 1`, the unique Bellaïche–Chenevier sign lies in `{1, -1}` and satisfies
`B y x = (lam : k) * B x (ρ z₀ y)`. -/
theorem bellaicheChenevier_sign_in_pm_one [FiniteDimensional k V]
    {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (hsplit : Module.IsSchurSplit k k[G] ρ.asModule)
    {z₀ : G} (hc2 : ∀ g, c (c g) = z₀ * g * z₀⁻¹) (hcz0 : c z₀ = z₀)
    (hμc : ∀ g, μ (c g) = μ g) (hμz0 : (μ z₀ : k) = 1)
    {B : LinearMap.BilinForm k V} (hB : IsConjugateSelfDualPairing c μ ρ B) :
    ∃! lam : kˣ,
      (lam = 1 ∨ lam = -1) ∧
      (∀ x y, B y (ρ z₀ x) = (lam : k) * B x y) ∧
      (∀ x y, B y x = (lam : k) * B x (ρ z₀ y)) := by
  have := hsplit.nontrivial
  have : Nontrivial V := ρ.asModuleEquiv.symm.nontrivial
  obtain ⟨lam, ⟨hsq, _, happ, hinv⟩, _⟩ :=
    bellaicheChenevier_sign_dichotomy hsplit hc2 hcz0 hμc hB
  rw [hμz0] at hsq
  have hpm : lam = 1 ∨ lam = -1 :=
    (sq_eq_one_iff.mp hsq).imp Units.ext Units.ext
  have hinv_eq : (lam⁻¹ : k) = (lam : k) := by rcases hpm with rfl | rfl <;> simp
  refine ⟨lam, ⟨hpm, happ, fun x y => by rw [← hinv_eq]; exact hinv x y⟩,
    fun lam' ⟨_, hlam'_app, _⟩ => Units.ext (scalar_eq_of_bilinForm_eq hB.1 fun x y =>
      (hlam'_app x y).symm.trans (happ x y))⟩

/-- When `μ(z₀) = 1`, `det(ρ(z₀)) = 1`, and `Module.finrank k V` is odd, the unique
Bellaïche–Chenevier sign is automatically `+1`. -/
theorem bellaicheChenevier_sign_eq_one_of_odd_finrank [FiniteDimensional k V]
    {c : G ≃* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (hsplit : Module.IsSchurSplit k k[G] ρ.asModule)
    {z₀ : G} (hc2 : ∀ g, c (c g) = z₀ * g * z₀⁻¹) (hcz0 : c z₀ = z₀)
    (hμc : ∀ g, μ (c g) = μ g) (hμz0 : (μ z₀ : k) = 1)
    (hdet : LinearMap.det (ρ z₀) = 1) (hodd : Odd (Module.finrank k V))
    {B : LinearMap.BilinForm k V} (hB : IsConjugateSelfDualPairing c μ ρ B) :
    (∀ x y, B y (ρ z₀ x) = B x y) ∧
    (∀ x y, B y x = B x (ρ z₀ y)) ∧
    (∀ lam : kˣ, (∀ x y, B y (ρ z₀ x) = (lam : k) * B x y) → lam = 1) := by
  have := hsplit.nontrivial
  have : Nontrivial V := ρ.asModuleEquiv.symm.nontrivial
  obtain ⟨lam, ⟨hsq, hpow, happ, hinv⟩, _⟩ :=
    bellaicheChenevier_sign_dichotomy hsplit hc2 hcz0 hμc hB
  rw [hμz0] at hsq; rw [hdet] at hpow
  have hlam1 : lam = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact Units.ext h
    · rw [h, hodd.neg_one_pow] at hpow; exact Units.ext (h.trans hpow)
  refine ⟨fun x y => by simpa [hlam1] using happ x y,
    fun x y => by simpa [hlam1] using hinv x y, fun lam' hlam'_app =>
      (Units.ext (scalar_eq_of_bilinForm_eq hB.1 fun x y =>
        (hlam'_app x y).symm.trans (happ x y))).trans hlam1⟩

end BilinearPairingDichotomy

/-! ### Section 5: Instantiated Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem toMatrix'_conj_lsmul_single {G : Type*} [Monoid G] {n : ℕ}
    (ρ : Representation ℚ G (Fin n → ℚ)) (mat : G → Matrix (Fin n) (Fin n) ℚ)
    (hρ : ∀ g, ρ g = Matrix.toLin' (mat g)) (g : G) (r : ℚ) :
    LinearMap.toMatrix' (ρ.asModuleEquiv.conj
        (Algebra.lsmul ℚ ℚ ρ.asModule (MonoidAlgebra.single g r))) =
      r • mat g := by
  have hconj :
      ρ.asModuleEquiv.conj (Algebra.lsmul ℚ ℚ ρ.asModule (MonoidAlgebra.single g r)) =
        r • Matrix.toLin' (mat g) := by
    refine LinearMap.ext fun x => funext fun k => ?_
    change ρ.asModuleEquiv
        (ρ.asAlgebraHom (MonoidAlgebra.single g r) (ρ.asModuleEquiv.symm x)) k = _
    rw [Representation.asAlgebraHom_single, hρ g]; rfl
  rw [hconj, map_smul, LinearMap.toMatrix'_toLin']

/-- The standard 3-dimensional orthogonal representation of `O(3, ℚ)` on `Fin 3 → ℚ`. -/
private def orthogonalFinThreeRep :
    Representation ℚ (Matrix.orthogonalGroup (Fin 3) ℚ) (Fin 3 → ℚ) where
  toFun g := Matrix.toLin' g.1
  map_one' := by ext x i; simp
  map_mul' g h := by ext x i; simp

/-- Evaluation of `orthogonalFinThreeRep` at a group element. -/
private theorem orthogonalFinThreeRep_apply (g : Matrix.orthogonalGroup (Fin 3) ℚ) :
    orthogonalFinThreeRep g = Matrix.toLin' g.1 := by rfl

/-- The standard dot-product bilinear form on `Fin 3 → ℚ`. -/
private def dotBilinFormFinThree : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' (1 : Matrix (Fin 3) (Fin 3) ℚ)

/-- Definitional unfolding lemma for `dotBilinFormFinThree`. -/
private theorem dotBilinFormFinThree_def :
    dotBilinFormFinThree = Matrix.toBilin' (1 : Matrix (Fin 3) (Fin 3) ℚ) := by rfl

/-- Evaluation of `dotBilinFormFinThree`. -/
private theorem dotBilinFormFinThree_apply (x y : Fin 3 → ℚ) :
    dotBilinFormFinThree x y = x ⬝ᵥ y := by
  simp [dotBilinFormFinThree, Matrix.toBilin'_apply']

private def permOrthogonalFinThree (σ : Equiv.Perm (Fin 3)) :
    Matrix.orthogonalGroup (Fin 3) ℚ :=
  ⟨Matrix.of fun r s => if r = σ s then (1 : ℚ) else 0, by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 3) ℚ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩

private def diagSignOrthogonalFinThree (j : Fin 3) :
    Matrix.orthogonalGroup (Fin 3) ℚ :=
  ⟨Matrix.diagonal (fun r : Fin 3 => if r = j then (1 : ℚ) else -1), by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 3) ℚ]
    ext r s
    by_cases hrs : r = s
    · subst hrs; by_cases hrj : r = j <;> simp [hrj]
    · simp [hrs]⟩

/-- **Non-vacuity witness 1 (`s = +1`, odd dimension `n = 3`).**
`O(3, ℚ)` on `ℚ³` is Schur-split, preserves the nondegenerate dot-product pairing with `c = id`,
`μ = 1`, `z₀ = 1`, has odd dimension `3`, and realizes the unique sign `lam = 1`. -/
private theorem bellaicheChenevier_witness_sign_pos_odd_dim :
    Module.IsSchurSplit ℚ ℚ[Matrix.orthogonalGroup (Fin 3) ℚ] orthogonalFinThreeRep.asModule ∧
    IsConjugateSelfDualPairing (MulEquiv.refl _) (1 : Matrix.orthogonalGroup (Fin 3) ℚ →* ℚˣ)
      orthogonalFinThreeRep dotBilinFormFinThree ∧
    Odd (Module.finrank ℚ (Fin 3 → ℚ)) ∧
    LinearMap.det (orthogonalFinThreeRep 1) = 1 ∧
    (∀ x y, dotBilinFormFinThree y (orthogonalFinThreeRep 1 x) =
      ((1 : ℚˣ) : ℚ) * dotBilinFormFinThree x y) ∧
    (∀ lam : ℚˣ,
      (∀ x y, dotBilinFormFinThree y (orthogonalFinThreeRep 1 x) =
        (lam : ℚ) * dotBilinFormFinThree x y) → lam = 1) := by
  have hsplit :
      Module.IsSchurSplit ℚ ℚ[Matrix.orthogonalGroup (Fin 3) ℚ] orthogonalFinThreeRep.asModule := by
    have : Nontrivial orthogonalFinThreeRep.asModule :=
      orthogonalFinThreeRep.asModuleEquiv.nontrivial
    rw [Module.isSchurSplit_iff_lsmul_surjective]
    intro f
    let M := LinearMap.toMatrix' (orthogonalFinThreeRep.asModuleEquiv.conj f)
    let elem (i j : Fin 3) : ℚ[Matrix.orthogonalGroup (Fin 3) ℚ] :=
      MonoidAlgebra.single (permOrthogonalFinThree (Equiv.swap i j)) ((1 : ℚ) / 2) +
      MonoidAlgebra.single
        (permOrthogonalFinThree (Equiv.swap i j) * diagSignOrthogonalFinThree j) ((1 : ℚ) / 2)
    refine ⟨∑ i : Fin 3, ∑ j : Fin 3, M i j • elem i j, ?_⟩
    apply orthogonalFinThreeRep.asModuleEquiv.conj.injective
    apply LinearMap.toMatrix'.injective
    change LinearMap.toMatrix' (orthogonalFinThreeRep.asModuleEquiv.conj _) = M
    have helem : ∀ i j : Fin 3,
        LinearMap.toMatrix' (orthogonalFinThreeRep.asModuleEquiv.conj
            (Algebra.lsmul ℚ ℚ orthogonalFinThreeRep.asModule (elem i j))) =
          Matrix.single i j (1 : ℚ) := fun i j => by
      simp only [elem, map_add,
        toMatrix'_conj_lsmul_single orthogonalFinThreeRep (fun g => g.1)
          orthogonalFinThreeRep_apply]
      ext a b
      have hmul :
          (permOrthogonalFinThree (Equiv.swap i j) * diagSignOrthogonalFinThree j).1 a b =
            (if a = Equiv.swap i j b then (1 : ℚ) else 0) * (if b = j then 1 else -1) := by
        change ((permOrthogonalFinThree (Equiv.swap i j)).1 *
          (diagSignOrthogonalFinThree j).1) a b = _
        simp [permOrthogonalFinThree, diagSignOrthogonalFinThree, Matrix.mul_diagonal]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hmul,
        Matrix.single, Matrix.of_apply]
      change (1 / 2 : ℚ) * (if a = Equiv.swap i j b then 1 else 0) +
          (1 / 2 : ℚ) * ((if a = Equiv.swap i j b then 1 else 0) * (if b = j then 1 else -1)) =
        if i = a ∧ j = b then 1 else 0
      by_cases hbj : b = j
      · subst hbj
        simp only [ite_true, mul_one, Equiv.swap_apply_right, and_true]
        by_cases hai : a = i
        · subst hai; simp; norm_num
        · simp [hai, Ne.symm hai]
      · simp only [hbj, ite_false, show j ≠ b from Ne.symm hbj, and_false]
        split_ifs <;> norm_num
    simp only [map_sum, map_smul, helem]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  have hB :
      IsConjugateSelfDualPairing (MulEquiv.refl _) (1 : Matrix.orthogonalGroup (Fin 3) ℚ →* ℚˣ)
        orthogonalFinThreeRep dotBilinFormFinThree := by
    constructor
    · rw [dotBilinFormFinThree_def, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
      simp
    · intro g x y
      simp only [dotBilinFormFinThree_apply, orthogonalFinThreeRep_apply, MulEquiv.refl_apply,
        MonoidHom.one_apply, Units.val_one, one_mul, Matrix.toLin'_apply]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℚ).mp g.2, Matrix.vecMul_one]
  have hodd : Odd (Module.finrank ℚ (Fin 3 → ℚ)) := by
    rw [Module.finrank_fin_fun]; exact ⟨1, rfl⟩
  have hdet : LinearMap.det (orthogonalFinThreeRep 1) = 1 := by simp
  have hsign :=
    bellaicheChenevier_sign_eq_one_of_odd_finrank hsplit (z₀ := 1)
      (fun g => by simp) rfl (fun g => rfl) rfl hdet hodd hB
  refine ⟨hsplit, hB, hodd, hdet,
    fun x y => by simpa using hsign.1 x y,
    fun lam happ => hsign.2.2 lam happ⟩

/-- The standard 2-dimensional representation of `SL(2, ℚ)` on `Fin 2 → ℚ`. -/
private def specialLinearFinTwoRep :
    Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) (Fin 2 → ℚ) where
  toFun g := Matrix.toLin' g.1
  map_one' := by ext x i; simp
  map_mul' g h := by ext x i; simp

/-- Evaluation of `specialLinearFinTwoRep` at a group element. -/
private theorem specialLinearFinTwoRep_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    specialLinearFinTwoRep g = Matrix.toLin' g.1 := by rfl

/-- The standard symplectic bilinear form `B x y = x 0 * y 1 - x 1 * y 0` on `Fin 2 → ℚ`. -/
private def symplecticBilinFormFinTwo : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  Matrix.toBilin' !![(0 : ℚ), 1; -1, 0]

/-- Definitional unfolding lemma for `symplecticBilinFormFinTwo`. -/
private theorem symplecticBilinFormFinTwo_def :
    symplecticBilinFormFinTwo = Matrix.toBilin' !![(0 : ℚ), 1; -1, 0] := by rfl

/-- Explicit coordinate formula for `symplecticBilinFormFinTwo`. -/
private theorem symplecticBilinFormFinTwo_apply (x y : Fin 2 → ℚ) :
    symplecticBilinFormFinTwo x y = x 0 * y 1 - x 1 * y 0 := by
  simp only [symplecticBilinFormFinTwo, Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_two,
    Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def sl2Upper : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![(1 : ℚ), 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def sl2Lower : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![(1 : ℚ), 0; 1, 1], by simp [Matrix.det_fin_two]⟩

private def sl2Diag : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![(2 : ℚ), 0; 0, (1 : ℚ) / 2], by norm_num [Matrix.det_fin_two]⟩

/-- **Non-vacuity witness 2 (`s = -1`, even dimension `n = 2`).**
`SL(2, ℚ)` on `ℚ²` is Schur-split, preserves the nondegenerate symplectic pairing with `c = id`,
`μ = 1`, `z₀ = 1`, has dimension `2`, and realizes the unique sign `lam = -1`. -/
private theorem bellaicheChenevier_witness_sign_neg_even_dim :
    Module.IsSchurSplit ℚ ℚ[Matrix.SpecialLinearGroup (Fin 2) ℚ] specialLinearFinTwoRep.asModule ∧
    IsConjugateSelfDualPairing (MulEquiv.refl _) (1 : Matrix.SpecialLinearGroup (Fin 2) ℚ →* ℚˣ)
      specialLinearFinTwoRep symplecticBilinFormFinTwo ∧
    Module.finrank ℚ (Fin 2 → ℚ) = 2 ∧
    (∀ x y, symplecticBilinFormFinTwo y (specialLinearFinTwoRep 1 x) =
      ((-1 : ℚˣ) : ℚ) * symplecticBilinFormFinTwo x y) ∧
    (∀ lam : ℚˣ,
      (∀ x y, symplecticBilinFormFinTwo y (specialLinearFinTwoRep 1 x) =
        (lam : ℚ) * symplecticBilinFormFinTwo x y) → lam = -1) := by
  have hsplit :
      Module.IsSchurSplit ℚ ℚ[Matrix.SpecialLinearGroup (Fin 2) ℚ]
        specialLinearFinTwoRep.asModule := by
    have : Nontrivial specialLinearFinTwoRep.asModule :=
      specialLinearFinTwoRep.asModuleEquiv.nontrivial
    rw [Module.isSchurSplit_iff_lsmul_surjective]
    intro f
    let M := LinearMap.toMatrix' (specialLinearFinTwoRep.asModuleEquiv.conj f)
    let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
    let rD : ℚ := (2 / 3 : ℚ) * (a - d)
    let rI : ℚ := (4 / 3 : ℚ) * d - (1 / 3 : ℚ) * a - b - c
    refine ⟨MonoidAlgebra.single sl2Diag rD + MonoidAlgebra.single 1 rI +
        MonoidAlgebra.single sl2Upper b + MonoidAlgebra.single sl2Lower c, ?_⟩
    apply specialLinearFinTwoRep.asModuleEquiv.conj.injective
    apply LinearMap.toMatrix'.injective
    change LinearMap.toMatrix' (specialLinearFinTwoRep.asModuleEquiv.conj _) = M
    simp only [map_add,
      toMatrix'_conj_lsmul_single specialLinearFinTwoRep (fun g => g.1)
        specialLinearFinTwoRep_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Diag, sl2Upper, sl2Lower, rD, rI, a, b, c, d] <;> ring
  have hB :
      IsConjugateSelfDualPairing (MulEquiv.refl _) (1 : Matrix.SpecialLinearGroup (Fin 2) ℚ →* ℚˣ)
        specialLinearFinTwoRep symplecticBilinFormFinTwo := by
    constructor
    · rw [symplecticBilinFormFinTwo_def,
        LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
      norm_num [Matrix.det_fin_two]
    · intro g x y
      simp only [symplecticBilinFormFinTwo_apply, specialLinearFinTwoRep_apply,
        MulEquiv.refl_apply, MonoidHom.one_apply, Units.val_one, one_mul, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have h := g.2; rwa [Matrix.det_fin_two] at h
      calc
        (g.1 0 0 * x 0 + g.1 0 1 * x 1) * (g.1 1 0 * y 0 + g.1 1 1 * y 1) -
            (g.1 1 0 * x 0 + g.1 1 1 * x 1) * (g.1 0 0 * y 0 + g.1 0 1 * y 1)
          = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (x 0 * y 1 - x 1 * y 0) := by ring
        _ = x 0 * y 1 - x 1 * y 0 := by rw [hdet, one_mul]
  have hdim : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by simp
  have hneg : ∀ x y,
      symplecticBilinFormFinTwo y (specialLinearFinTwoRep 1 x) =
        ((-1 : ℚˣ) : ℚ) * symplecticBilinFormFinTwo x y := fun x y => by
    simp only [map_one, one_apply_eq_self, symplecticBilinFormFinTwo_apply, Units.val_neg,
      Units.val_one]
    ring
  refine ⟨hsplit, hB, hdim, hneg, fun lam' hlam'_app => ?_⟩
  have h01 := hlam'_app ![1, 0] ![0, 1]
  have hneg01 := hneg ![1, 0] ![0, 1]
  exact Units.ext (by simpa [symplecticBilinFormFinTwo_apply] using h01.symm.trans hneg01)

end NonVacuityWitnesses

end PaperLib.AlgebraicGeometry.ShimuraVariety.ChenevierHarrisBrauerDescent
