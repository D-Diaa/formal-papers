/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.BellaicheChenevier.PseudorepQuotient
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

import Mathlib.Tactic.FinCases

/-!
# Cayley--Hamilton Trace Identities, Residual Separation, and Characteristic-2 Sharpness

This module develops $2$-dimensional Cayley--Hamilton pseudorepresentations over arbitrary
commutative rings, canonical matrix and $\mathrm{GL}_2$ group-algebra producers, reducible sums of
characters in all characteristics, residual multiplicity-freeness with complete orthogonal
idempotent lifting in the faithful Cayley--Hamilton quotient, and characteristic-$2$ sharpness
counterexamples, following J. Bellaiche and G. Chenevier, *Families of Galois Representations
and Selmer Groups* (Asterisque 324, 2009, Chapter 1, Sections 1.2.1--1.2.3 and 1.3.2).

## Main definitions and theorems

* `NumberTheory.BellaicheChenevier.IsDimTwoCayleyHamilton`, `cayleyHamiltonQuad`:
  Dimension-$2$ Cayley--Hamilton pseudorepresentations equipped with an explicit quadratic
  determinant map $\det : A \to R$ valid in arbitrary characteristic, proving universal kernel
  membership $x^2 - T(x)x + \det(x) \in \ker(T)$, universal vanishing of $S_3(T)$, the identity
  $2 \det(x) = T(x)^2 - T(x^2)$, uniqueness of $\det$ when $2 \in R^\times$, and descent to the
  faithful quotient $A / \ker(T)$.
* `NumberTheory.BellaicheChenevier.matrixPseudorep`, `Pseudorep.ofMatrixAlgHom`,
  `Pseudorep.ofGL2Rep`, `isDimTwoCayleyHamilton_addSum_ofAlgHom`: Canonical Cayley--Hamilton
  pseudorepresentations attached to $M_2(R)$, $R$-algebra representations into $M_2(R)$, group
  representations $G \to \mathrm{GL}_2(R)$ lifted to $R[G]$, and reducible sums
  $\chi_1 \oplus \chi_2$ in all characteristics.
* `NumberTheory.BellaicheChenevier.IsResiduallyMultiplicityFree`, `cayleyHamiltonProjLeft`,
  `cayleyHamiltonProjRight`: Dedekind-style pairwise separation of characters, unit lifting along
  local homomorphisms, and complete orthogonal trace-$1$ idempotents in $A / \ker(T)$.
* `NumberTheory.BellaicheChenevier.zmod2_matrix_bilinearDet2_eq_zero_ne_det_one`,
  `NumberTheory.BellaicheChenevier.zmod2_cayleyHamilton_detMap_not_unique`: Characteristic-$2$
  sharpness counterexamples demonstrating necessity of $2 \in R^\times$.
-/

public section

namespace PaperLib.NumberTheory.BellaicheChenevier

open scoped BigOperators

section DimTwoCayleyHamilton

/-- Evaluation $x^2 - T(x)x + \det(x) \cdot 1_A \in A$ of the universal quadratic Cayley--Hamilton
polynomial at $x \in A$. -/
@[expose] def cayleyHamiltonQuad {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (detMap : A → R) (x : A) : A :=
  x * x - algebraMap R A (T.trace x) * x + algebraMap R A (detMap x)

/-- Dimension-$2$ Cayley--Hamilton pseudorepresentation structure equipping a central trace
functional $T : A \to R$ of formal dimension $2$ with an explicit quadratic determinant map
$\det : A \to R$ satisfying multiplicativity, quadratic $R$-homogeneity, polarization against
`T.bilinearDet2`, and the universal $2 \times 2$ Cayley--Hamilton trace relation
(Bellaiche--Chenevier, Asterisque 324, Section 1.2.1--1.2.2). -/
structure IsDimTwoCayleyHamilton {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (detMap : A → R) : Prop where
  /-- Formal dimension is $2$. -/
  dim_eq_two : T.dim = 2
  /-- Unit normalization $\det(1) = 1$. -/
  detMap_one : detMap 1 = 1
  /-- Multiplicativity $\det(xy) = \det(x)\det(y)$. -/
  detMap_mul : ∀ x y : A, detMap (x * y) = detMap x * detMap y
  /-- Quadratic $R$-homogeneity $\det(r \cdot x) = r^2 \det(x)$. -/
  detMap_smul : ∀ (r : R) (x : A), detMap (r • x) = r ^ 2 * detMap x
  /-- Polarization $\det(x + y) - \det(x) - \det(y) = T(x)T(y) - T(xy)$. -/
  detMap_add_sub : ∀ x y : A, detMap (x + y) - detMap x - detMap y = T.bilinearDet2 x y
  /-- Universal $2 \times 2$ Cayley--Hamilton trace identity
  $T(x^2 z) - T(x)T(xz) + \det(x)T(z) = 0$. -/
  cayley_hamilton_trace : ∀ x z : A,
    T.trace (x * x * z) - T.trace x * T.trace (x * z) + detMap x * T.trace z = 0

theorem IsDimTwoCayleyHamilton.trace_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) :
    T.trace 1 = 2 := by
  rw [T.trace_one, hT.dim_eq_two, Nat.cast_two]

theorem IsDimTwoCayleyHamilton.detMap_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) :
    detMap 0 = 0 := by
  have h := hT.detMap_smul 0 0
  rw [zero_smul] at h
  rw [h]
  ring

theorem IsDimTwoCayleyHamilton.detMap_algebraMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (r : R) :
    detMap (algebraMap R A r) = r ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, hT.detMap_smul, hT.detMap_one, mul_one]

/-- Every element $x \in A$ satisfies $x^2 - T(x)x + \det(x) \in \ker(T)$ under a $2$-dimensional
Cayley--Hamilton pseudorepresentation. -/
theorem IsDimTwoCayleyHamilton.cayleyHamiltonQuad_mem_kerSubmodule
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (x : A) :
    cayleyHamiltonQuad T detMap x ∈ T.kerSubmodule := by
  rw [Pseudorep.mem_kerSubmodule]
  intro z
  unfold cayleyHamiltonQuad
  rw [add_mul, sub_mul, mul_assoc (algebraMap R A (T.trace x)) x z]
  rw [← Algebra.smul_def (T.trace x) (x * z), ← Algebra.smul_def (detMap x) z]
  rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact hT.cayley_hamilton_trace x z

/-- Characteristic-free quadratic trace identity $2 \det(x) = T(x)^2 - T(x^2)$. -/
theorem IsDimTwoCayleyHamilton.two_mul_detMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (x : A) :
    2 * detMap x = T.bilinearDet2 x x := by
  have hpol := hT.detMap_add_sub x x
  have htwo : x + x = (2 : R) • x := (two_smul R x).symm
  rw [htwo, hT.detMap_smul 2 x] at hpol
  rw [← hpol]
  ring

/-- Explicit trace-polynomial form $2 \det(x) = T(x)^2 - T(x^2)$. -/
theorem IsDimTwoCayleyHamilton.two_mul_detMap_eq_trace_sq_sub
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (x : A) :
    2 * detMap x = T.trace x ^ 2 - T.trace (x * x) := by
  rw [hT.two_mul_detMap x, Pseudorep.bilinearDet2_apply]
  ring

/-- When $2$ is invertible in $R$, the quadratic determinant map is explicitly forced to equal
$\frac{1}{2}(T(x)^2 - T(x^2))$. -/
theorem IsDimTwoCayleyHamilton.detMap_eq_invOf_two_mul_bilinearDet2
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (x : A) :
    detMap x = ⅟(2 : R) * T.bilinearDet2 x x := by
  rw [← hT.two_mul_detMap x, ← mul_assoc, invOf_mul_self, one_mul]

/-- Uniqueness of the quadratic determinant map attached to $T$ whenever $2 \in R^\times$. -/
theorem IsDimTwoCayleyHamilton.detMap_unique_of_isUnit_two
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (h2 : IsUnit (2 : R))
    {T : Pseudorep R A} {detMap₁ detMap₂ : A → R}
    (h₁ : IsDimTwoCayleyHamilton T detMap₁) (h₂ : IsDimTwoCayleyHamilton T detMap₂) :
    detMap₁ = detMap₂ := by
  rcases h2 with ⟨u, hu⟩
  funext x
  have hdiff : (2 : R) * detMap₁ x = (2 : R) * detMap₂ x := by
    rw [h₁.two_mul_detMap x, h₂.two_mul_detMap x]
  rw [← hu] at hdiff
  have hcancel := congrArg (fun r : R => ((u⁻¹ : Rˣ) : R) * r) hdiff
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one] at hcancel
  rw [one_mul, one_mul] at hcancel
  exact hcancel

/-- Universal vanishing of the degree-$3$ Amitsur--Procesi identity $S_3(T)(x, y, z) = 0$ for every
$2$-dimensional Cayley--Hamilton pseudorepresentation in arbitrary characteristic. -/
theorem IsDimTwoCayleyHamilton.trilinearDet3_eq_zero
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (x y z : A) :
    T.trilinearDet3 x y z = 0 := by
  have hxy := hT.cayley_hamilton_trace (x + y) z
  have hx := hT.cayley_hamilton_trace x z
  have hy := hT.cayley_hamilton_trace y z
  have hpol := hT.detMap_add_sub x y
  have hexp : (x + y) * (x + y) * z = x * x * z + x * y * z + y * x * z + y * y * z := by
    rw [add_mul, mul_add, mul_add, add_mul, add_mul, add_mul]
    abel
  have hyxz : T.trace (y * x * z) = T.trace (x * z * y) := by
    rw [mul_assoc y x z, T.trace_mul_comm y (x * z), mul_assoc]
  rw [hexp, add_mul x y z, map_add, map_add, map_add, map_add, map_add, hyxz] at hxy
  have hlin : T.trilinearDet3 x y z =
      (T.trace (x * x * z) + T.trace (x * y * z) + T.trace (x * z * y) + T.trace (y * y * z) -
        (T.trace x + T.trace y) * (T.trace (x * z) + T.trace (y * z)) +
        detMap (x + y) * T.trace z) -
      (T.trace (x * x * z) - T.trace x * T.trace (x * z) + detMap x * T.trace z) -
      (T.trace (y * y * z) - T.trace y * T.trace (y * z) + detMap y * T.trace z) -
      T.trace z * (detMap (x + y) - detMap x - detMap y -
        (T.trace x * T.trace y - T.trace (x * y))) := by
    rw [Pseudorep.trilinearDet3_eq]
    ring
  rw [hlin, hxy, hx, hy, hpol, Pseudorep.bilinearDet2_apply]
  ring

/-- Pullback of a $2$-dimensional Cayley--Hamilton pseudorepresentation along an $R$-algebra
homomorphism $\varphi : A \to_R B$. -/
theorem IsDimTwoCayleyHamilton.compAlgHom
    {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {T : Pseudorep R B} {detMap : B → R} (hT : IsDimTwoCayleyHamilton T detMap)
    (φ : A →ₐ[R] B) :
    IsDimTwoCayleyHamilton (T.compAlgHom φ) (fun x => detMap (φ x)) where
  dim_eq_two := hT.dim_eq_two
  detMap_one := by
    rw [map_one φ, hT.detMap_one]
  detMap_mul x y := by
    rw [map_mul φ, hT.detMap_mul]
  detMap_smul r x := by
    rw [map_smul φ, hT.detMap_smul]
  detMap_add_sub x y := by
    rw [map_add φ, hT.detMap_add_sub, T.compAlgHom_bilinearDet2]
  cayley_hamilton_trace x z := by
    simp only [Pseudorep.compAlgHom_trace_apply, map_mul]
    exact hT.cayley_hamilton_trace (φ x) (φ z)

/-- Exact Cayley--Hamilton polynomial vanishing $\bar{x}^2 - \overline{T}(\bar{x})\bar{x} +
\det(x) = 0$ in the faithful quotient algebra $A / \ker(T)$ in arbitrary characteristic. -/
theorem IsDimTwoCayleyHamilton.kerQuotientMk_cayleyHamilton_eq_zero
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap) (x : A) :
    let xbar := T.kerQuotientMk x
    xbar * xbar - algebraMap R T.KerQuotient (T.quotientPseudorep.trace xbar) * xbar +
      algebraMap R T.KerQuotient (detMap x) = 0 := by
  dsimp only
  rw [T.quotientPseudorep_trace_mk]
  have hmem := hT.cayleyHamiltonQuad_mem_kerSubmodule x
  have hmk := (T.kerQuotientMk_eq_zero_iff (cayleyHamiltonQuad T detMap x)).mpr hmem
  unfold cayleyHamiltonQuad at hmk
  rw [map_add, map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes] at hmk
  exact hmk

/-- Descended quadratic determinant map on $A / \ker(T)$ when $2 \in R^\times$. -/
@[expose] def Pseudorep.quotientDetMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Invertible (2 : R)] (T : Pseudorep R A) (xbar : T.KerQuotient) : R :=
  ⅟(2 : R) * T.quotientPseudorep.bilinearDet2 xbar xbar

theorem IsDimTwoCayleyHamilton.quotientDetMap_mk {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Invertible (2 : R)] {T : Pseudorep R A} {detMap : A → R}
    (hT : IsDimTwoCayleyHamilton T detMap) (x : A) :
    T.quotientDetMap (T.kerQuotientMk x) = detMap x := by
  unfold Pseudorep.quotientDetMap
  rw [hT.detMap_eq_invOf_two_mul_bilinearDet2 x]
  rw [Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply]
  rw [← map_mul T.kerQuotientMk x x, T.quotientPseudorep_trace_mk, T.quotientPseudorep_trace_mk]

/-- When $2$ is invertible in $R$, the faithful quotient $A / \ker(T)$ inherits a canonical
$2$-dimensional Cayley--Hamilton structure in which every element satisfies its quadratic
Cayley--Hamilton equation identically. -/
theorem IsDimTwoCayleyHamilton.quotientPseudorep {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Invertible (2 : R)] {T : Pseudorep R A} {detMap : A → R}
    (hT : IsDimTwoCayleyHamilton T detMap) :
    IsDimTwoCayleyHamilton T.quotientPseudorep T.quotientDetMap where
  dim_eq_two := hT.dim_eq_two
  detMap_one := by
    rw [← map_one T.kerQuotientMk, hT.quotientDetMap_mk, hT.detMap_one]
  detMap_mul xbar ybar := by
    rcases T.kerQuotientMk_surjective xbar with ⟨x, rfl⟩
    rcases T.kerQuotientMk_surjective ybar with ⟨y, rfl⟩
    rw [← map_mul T.kerQuotientMk x y, hT.quotientDetMap_mk, hT.quotientDetMap_mk]
    rw [hT.quotientDetMap_mk, hT.detMap_mul]
  detMap_smul r xbar := by
    rcases T.kerQuotientMk_surjective xbar with ⟨x, rfl⟩
    rw [← map_smul T.kerQuotientMk r x, hT.quotientDetMap_mk, hT.quotientDetMap_mk]
    exact hT.detMap_smul r x
  detMap_add_sub xbar ybar := by
    rcases T.kerQuotientMk_surjective xbar with ⟨x, rfl⟩
    rcases T.kerQuotientMk_surjective ybar with ⟨y, rfl⟩
    rw [← map_add T.kerQuotientMk x y, hT.quotientDetMap_mk, hT.quotientDetMap_mk]
    rw [hT.quotientDetMap_mk, hT.detMap_add_sub]
    rw [Pseudorep.bilinearDet2_apply, Pseudorep.bilinearDet2_apply, ← map_mul T.kerQuotientMk x y]
    simp only [Pseudorep.quotientPseudorep_trace_mk]
  cayley_hamilton_trace xbar zbar := by
    rcases T.kerQuotientMk_surjective xbar with ⟨x, rfl⟩
    rcases T.kerQuotientMk_surjective zbar with ⟨z, rfl⟩
    rw [hT.quotientDetMap_mk, ← map_mul T.kerQuotientMk x x, ← map_mul T.kerQuotientMk (x * x) z]
    rw [← map_mul T.kerQuotientMk x z]
    simp only [Pseudorep.quotientPseudorep_trace_mk]
    exact hT.cayley_hamilton_trace x z

end DimTwoCayleyHamilton

section MatrixAndCharacterProducers

/-- Canonical dimension-$n$ central trace functional on the $n \times n$ matrix algebra
`Matrix (Fin n) (Fin n) R`. -/
@[expose] def matrixPseudorep (R : Type*) [CommRing R] (n : ℕ) :
    Pseudorep R (Matrix (Fin n) (Fin n) R) where
  trace := Matrix.traceLinearMap (Fin n) R R
  dim := n
  trace_one := by
    change Matrix.trace (1 : Matrix (Fin n) (Fin n) R) = (n : R)
    rw [Matrix.trace_one, Fintype.card_fin]
  trace_mul_comm := Matrix.trace_mul_comm

@[scoped simp]
theorem matrixPseudorep_trace_apply (R : Type*) [CommRing R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    (matrixPseudorep R n).trace M = Matrix.trace M :=
  rfl

@[scoped simp]
theorem matrixPseudorep_dim (R : Type*) [CommRing R] (n : ℕ) :
    (matrixPseudorep R n).dim = n :=
  rfl

/-- Exact $2 \times 2$ matrix Cayley--Hamilton identity $M^2 - \mathrm{tr}(M) M + \det(M) I_2 = 0$
over an arbitrary commutative ring $R$. -/
theorem matrix_fin_two_cayley_hamilton {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * M - algebraMap R (Matrix (Fin 2) (Fin 2) R) (Matrix.trace M) * M +
      algebraMap R (Matrix (Fin 2) (Fin 2) R) (Matrix.det M) = 0 := by
  ext i j
  rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.zero_apply, Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two,
    smul_eq_mul]
  fin_cases i
  · fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.one_apply_eq]
      ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true]
      ring
  · fin_cases j
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Matrix.one_apply_ne, ne_eq,
        one_ne_zero, not_false_eq_true]
      ring
    · simp only [Fin.isValue, Fin.mk_one, Matrix.one_apply_eq]
      ring

/-- The canonical trace and determinant on `Matrix (Fin 2) (Fin 2) R` form a $2$-dimensional
Cayley--Hamilton pseudorepresentation over every commutative ring $R$. -/
theorem isDimTwoCayleyHamilton_matrix (R : Type*) [CommRing R] :
    IsDimTwoCayleyHamilton (matrixPseudorep R 2) Matrix.det where
  dim_eq_two := rfl
  detMap_one := Matrix.det_one
  detMap_mul := Matrix.det_mul
  detMap_smul r M := by
    rw [Matrix.det_smul, Fintype.card_fin]
  detMap_add_sub M N := by
    rw [Pseudorep.bilinearDet2_apply]
    simp only [matrixPseudorep_trace_apply, Matrix.det_fin_two, Matrix.add_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  cayley_hamilton_trace M Z := by
    have hch := congrArg (fun X => Matrix.trace (X * Z)) (matrix_fin_two_cayley_hamilton M)
    rw [zero_mul, Matrix.trace_zero] at hch
    rw [add_mul, sub_mul, mul_assoc (algebraMap R _ (Matrix.trace M)) M Z] at hch
    rw [← Algebra.smul_def (Matrix.trace M) (M * Z), ← Algebra.smul_def (Matrix.det M) Z] at hch
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul] at hch
    rw [smul_eq_mul, smul_eq_mul] at hch
    exact hch

/-- Pseudorepresentation induced by an $R$-algebra representation
$\rho : A \to_R M_2(R)$. -/
@[expose] def Pseudorep.ofMatrixAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ρ : A →ₐ[R] Matrix (Fin 2) (Fin 2) R) : Pseudorep R A :=
  (matrixPseudorep R 2).compAlgHom ρ

/-- Quadratic determinant map $x \mapsto \det(\rho(x))$ attached to $\rho : A \to_R M_2(R)$. -/
@[expose] def matrixAlgHomDet {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ρ : A →ₐ[R] Matrix (Fin 2) (Fin 2) R) (x : A) : R :=
  Matrix.det (ρ x)

/-- Every $2$-dimensional matrix algebra representation $\rho : A \to_R M_2(R)$ canonically
induces a $2$-dimensional Cayley--Hamilton pseudorepresentation. -/
theorem isDimTwoCayleyHamilton_ofMatrixAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ρ : A →ₐ[R] Matrix (Fin 2) (Fin 2) R) :
    IsDimTwoCayleyHamilton (Pseudorep.ofMatrixAlgHom ρ) (matrixAlgHomDet ρ) :=
  (isDimTwoCayleyHamilton_matrix R).compAlgHom ρ

/-- Canonical $R$-algebra lift $R[G] \to_R M_2(R)$ of a group representation
$\rho : G \to \mathrm{GL}_2(R)$. -/
@[expose] noncomputable def gl2MonoidAlgebraHom {R G : Type*} [CommRing R] [Monoid G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    MonoidAlgebra R G →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) R) G
    ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)

/-- Pseudorepresentation on `MonoidAlgebra R G` induced by $\rho : G \to \mathrm{GL}_2(R)$. -/
@[expose] noncomputable def Pseudorep.ofGL2Rep {R G : Type*} [CommRing R] [Monoid G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    Pseudorep R (MonoidAlgebra R G) :=
  Pseudorep.ofMatrixAlgHom (gl2MonoidAlgebraHom ρ)

/-- Quadratic determinant map on `MonoidAlgebra R G` induced by $\rho : G \to \mathrm{GL}_2(R)$. -/
@[expose] noncomputable def gl2MonoidAlgebraDet {R G : Type*} [CommRing R] [Monoid G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (x : MonoidAlgebra R G) : R :=
  matrixAlgHomDet (gl2MonoidAlgebraHom ρ) x

@[scoped simp]
theorem ofGL2Rep_trace_single_one {R G : Type*} [CommRing R] [Monoid G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (g : G) :
    (Pseudorep.ofGL2Rep ρ).trace (MonoidAlgebra.single g 1) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R) := by
  change Matrix.trace (gl2MonoidAlgebraHom ρ (MonoidAlgebra.single g 1)) = _
  unfold gl2MonoidAlgebraHom
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

@[scoped simp]
theorem gl2MonoidAlgebraDet_single_one {R G : Type*} [CommRing R] [Monoid G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (g : G) :
    gl2MonoidAlgebraDet ρ (MonoidAlgebra.single g 1) =
      Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) R) := by
  unfold gl2MonoidAlgebraDet matrixAlgHomDet gl2MonoidAlgebraHom
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

/-- Every group representation $\rho : G \to \mathrm{GL}_2(R)$ lifted to `MonoidAlgebra R G`
satisfies `IsDimTwoCayleyHamilton`. -/
theorem isDimTwoCayleyHamilton_ofGL2Rep {R G : Type*} [CommRing R] [Monoid G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    IsDimTwoCayleyHamilton (Pseudorep.ofGL2Rep ρ) (gl2MonoidAlgebraDet ρ) :=
  isDimTwoCayleyHamilton_ofMatrixAlgHom (gl2MonoidAlgebraHom ρ)

/-- Product determinant map $x \mapsto \chi_1(x)\chi_2(x)$ of two $R$-algebra characters. -/
@[expose] def charProdDet {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ₁ χ₂ : A →ₐ[R] R) (x : A) : R :=
  χ₁ x * χ₂ x

@[scoped simp]
theorem charProdDet_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ₁ χ₂ : A →ₐ[R] R) (x : A) :
    charProdDet χ₁ χ₂ x = χ₁ x * χ₂ x :=
  rfl

/-- The reducible sum $\chi_1 \oplus \chi_2$ of two $R$-algebra characters satisfies
`IsDimTwoCayleyHamilton` with determinant $\chi_1 \cdot \chi_2$ in all characteristics
(including characteristic $2$). -/
theorem isDimTwoCayleyHamilton_addSum_ofAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ₁ χ₂ : A →ₐ[R] R) :
    IsDimTwoCayleyHamilton
      ((Pseudorep.ofAlgHom χ₁).addSum (Pseudorep.ofAlgHom χ₂))
      (charProdDet χ₁ χ₂) where
  dim_eq_two := rfl
  detMap_one := by
    rw [charProdDet_apply, map_one, map_one, mul_one]
  detMap_mul x y := by
    rw [charProdDet_apply, charProdDet_apply, charProdDet_apply, map_mul, map_mul]
    ring
  detMap_smul r x := by
    rw [charProdDet_apply, charProdDet_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  detMap_add_sub x y := by
    rw [Pseudorep.bilinearDet2_apply]
    simp only [charProdDet_apply, Pseudorep.addSum_trace_apply, Pseudorep.ofAlgHom_trace_apply,
      map_add, map_mul]
    ring
  cayley_hamilton_trace x z := by
    simp only [charProdDet_apply, Pseudorep.addSum_trace_apply, Pseudorep.ofAlgHom_trace_apply,
      map_mul]
    ring

end MatrixAndCharacterProducers

section ResidualMultiplicityFreeness

/-- Residual multiplicity-freeness of an $r$-tuple of characters $\chi_i : G \to k^\times$:
pairwise distinctness $\chi_i \ne \chi_j$ for all $i \ne j$
(Bellaiche--Chenevier, Section 1.2.3 and Section 1.4). -/
@[expose] def IsResiduallyMultiplicityFree {G k : Type*} [Monoid G] [CommRing k] {r : ℕ}
    (χ : Fin r → (G →* kˣ)) : Prop :=
  Pairwise fun i j : Fin r => χ i ≠ χ j

@[scoped simp]
theorem isResiduallyMultiplicityFree_iff {G k : Type*} [Monoid G] [CommRing k] {r : ℕ}
    (χ : Fin r → (G →* kˣ)) :
    IsResiduallyMultiplicityFree χ ↔ Pairwise fun i j : Fin r => χ i ≠ χ j :=
  Iff.rfl

/-- Dedekind-style pairwise separation witness: an $r$-tuple of characters is multiplicity-free
if and only if every distinct pair $(i, j)$ admits a separating element $g \in G$ with
$\chi_i(g) \ne \chi_j(g)$ in $k$. -/
theorem isResiduallyMultiplicityFree_iff_exists_sep {G k : Type*} [Monoid G] [CommRing k]
    {r : ℕ} (χ : Fin r → (G →* kˣ)) :
    IsResiduallyMultiplicityFree χ ↔
      ∀ i j : Fin r, i ≠ j → ∃ g : G, ((χ i g : kˣ) : k) ≠ ((χ j g : kˣ) : k) := by
  constructor
  · intro hMF i j hij
    have hne : χ i ≠ χ j := hMF hij
    rw [DFunLike.ne_iff] at hne
    rcases hne with ⟨g, hg⟩
    exact ⟨g, fun hval => hg (Units.ext hval)⟩
  · intro hsep i j hij heq
    rcases hsep i j hij with ⟨g, hg⟩
    rw [heq] at hg
    exact hg rfl

/-- Characterization of `IsResiduallyMultiplicityFree` on a group $G$ via non-triviality of all
off-diagonal ratio characters `ratioChar (χ i) (χ j)`. -/
theorem isResiduallyMultiplicityFree_iff_ratioChar_ne_one {G k : Type*} [Group G] [CommRing k]
    {r : ℕ} (χ : Fin r → (G →* kˣ)) :
    IsResiduallyMultiplicityFree χ ↔
      ∀ i j : Fin r, i ≠ j → ratioChar (χ i) (χ j) ≠ 1 := by
  constructor
  · intro hMF i j hij hrat
    apply hMF hij
    ext g
    have hg := congrArg (fun φ : G →* kˣ => φ g) hrat
    dsimp only [MonoidHom.one_apply] at hg
    rw [ratioChar_apply, mul_inv_eq_one] at hg
    exact congrArg Units.val hg
  · intro hrat i j hij heq
    apply hrat i j hij
    ext g
    rw [ratioChar_apply, heq, mul_inv_cancel, MonoidHom.one_apply]

/-- Left Lagrange projector $\frac{\bar{a}_0 - \mu_2}{\mu_1 - \mu_2}$ in the faithful
Cayley--Hamilton quotient $A / \ker(T)$ associated with an element $a_0 \in A$ having invertible
eigenvalue difference $u = \mu_1 - \mu_2 \in R^\times$. -/
@[expose] def cayleyHamiltonProjLeft {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (a₀ : A) (μ₂ : R) (u : Rˣ) : T.KerQuotient :=
  ((u⁻¹ : Rˣ) : R) • (T.kerQuotientMk a₀ - algebraMap R T.KerQuotient μ₂)

/-- Complementary right Lagrange projector
$-\frac{\bar{a}_0 - \mu_1}{\mu_1 - \mu_2}$ in $A / \ker(T)$. -/
@[expose] def cayleyHamiltonProjRight {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (a₀ : A) (μ₁ : R) (u : Rˣ) : T.KerQuotient :=
  (-((u⁻¹ : Rˣ) : R)) • (T.kerQuotientMk a₀ - algebraMap R T.KerQuotient μ₁)

/-- Partition of unity `e₁ + e₂ = 1` for the Cayley--Hamilton Lagrange projectors whenever
$u = \mu_1 - \mu_2 \in R^\times$. -/
theorem cayleyHamiltonProj_add_eq_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (a₀ : A) {μ₁ μ₂ : R} (u : Rˣ) (hu : (u : R) = μ₁ - μ₂) :
    cayleyHamiltonProjLeft T a₀ μ₂ u + cayleyHamiltonProjRight T a₀ μ₁ u = 1 := by
  unfold cayleyHamiltonProjLeft cayleyHamiltonProjRight
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
  have hsub : (T.kerQuotientMk a₀ - algebraMap R T.KerQuotient μ₂) -
      (T.kerQuotientMk a₀ - algebraMap R T.KerQuotient μ₁) =
        algebraMap R T.KerQuotient (μ₁ - μ₂) := by
    rw [map_sub]
    abel
  rw [hsub, ← hu, Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul]
  rw [inv_mul_cancel, Units.val_one, one_smul]

/-- Orthogonality `e₁ * e₂ = 0` in the faithful Cayley--Hamilton quotient $A / \ker(T)$ whenever
$T(a_0) = \mu_1 + \mu_2$ and $\det(a_0) = \mu_1 \mu_2$. -/
theorem cayleyHamiltonProj_mul_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap)
    (a₀ : A) {μ₁ μ₂ : R} (htr : T.trace a₀ = μ₁ + μ₂) (hdet : detMap a₀ = μ₁ * μ₂)
    (u : Rˣ) :
    cayleyHamiltonProjLeft T a₀ μ₂ u * cayleyHamiltonProjRight T a₀ μ₁ u = 0 := by
  unfold cayleyHamiltonProjLeft cayleyHamiltonProjRight
  rw [smul_mul_smul_comm]
  have hch := hT.kerQuotientMk_cayleyHamilton_eq_zero a₀
  dsimp only at hch
  rw [T.quotientPseudorep_trace_mk, htr, hdet] at hch
  have hfac : (T.kerQuotientMk a₀ - algebraMap R T.KerQuotient μ₂) *
      (T.kerQuotientMk a₀ - algebraMap R T.KerQuotient μ₁) =
        T.kerQuotientMk a₀ * T.kerQuotientMk a₀ -
          algebraMap R T.KerQuotient (μ₁ + μ₂) * T.kerQuotientMk a₀ +
          algebraMap R T.KerQuotient (μ₁ * μ₂) := by
    rw [sub_mul, mul_sub, mul_sub, ← Algebra.commutes μ₁ (T.kerQuotientMk a₀)]
    rw [← map_mul (algebraMap R T.KerQuotient) μ₂ μ₁, mul_comm μ₂ μ₁, map_add, add_mul]
    abel
  rw [hfac, hch, smul_zero]

/-- Complete orthogonal trace-$1$ idempotent decomposition in the faithful Cayley--Hamilton
quotient $A / \ker(T)$ from any element $a_0 \in A$ with residually separated eigenvalues
$\mu_1 - \mu_2 \in R^\times$ (Bellaiche--Chenevier, Lemma 1.2.7 / Lemma 1.3.2). -/
theorem IsDimTwoCayleyHamilton.complete_orthogonal_idempotents
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hT : IsDimTwoCayleyHamilton T detMap)
    (a₀ : A) {μ₁ μ₂ : R} (htr : T.trace a₀ = μ₁ + μ₂) (hdet : detMap a₀ = μ₁ * μ₂)
    (u : Rˣ) (hu : (u : R) = μ₁ - μ₂) :
    let e₁ := cayleyHamiltonProjLeft T a₀ μ₂ u
    let e₂ := cayleyHamiltonProjRight T a₀ μ₁ u
    IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
      e₁ + e₂ = 1 ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧
      T.quotientPseudorep.trace e₁ = 1 ∧ T.quotientPseudorep.trace e₂ = 1 := by
  dsimp only
  have hsum := cayleyHamiltonProj_add_eq_one T a₀ u hu
  have horth₁₂ := cayleyHamiltonProj_mul_eq_zero hT a₀ htr hdet u
  have he₁ : IsIdempotentElem (cayleyHamiltonProjLeft T a₀ μ₂ u) := by
    unfold IsIdempotentElem
    have h1 : cayleyHamiltonProjLeft T a₀ μ₂ u =
        cayleyHamiltonProjLeft T a₀ μ₂ u *
          (cayleyHamiltonProjLeft T a₀ μ₂ u + cayleyHamiltonProjRight T a₀ μ₁ u) := by
      rw [hsum, mul_one]
    conv_rhs => rw [h1]
    rw [mul_add, horth₁₂, add_zero]
  have horth₂₁ : cayleyHamiltonProjRight T a₀ μ₁ u * cayleyHamiltonProjLeft T a₀ μ₂ u = 0 := by
    have h2 : (cayleyHamiltonProjLeft T a₀ μ₂ u + cayleyHamiltonProjRight T a₀ μ₁ u) *
        cayleyHamiltonProjLeft T a₀ μ₂ u = cayleyHamiltonProjLeft T a₀ μ₂ u := by
      rw [hsum, one_mul]
    rw [add_mul, he₁.eq] at h2
    exact add_eq_left.mp h2
  have he₂ : IsIdempotentElem (cayleyHamiltonProjRight T a₀ μ₁ u) := by
    unfold IsIdempotentElem
    have h3 : cayleyHamiltonProjRight T a₀ μ₁ u =
        (cayleyHamiltonProjLeft T a₀ μ₂ u + cayleyHamiltonProjRight T a₀ μ₁ u) *
          cayleyHamiltonProjRight T a₀ μ₁ u := by
      rw [hsum, one_mul]
    conv_rhs => rw [h3]
    rw [add_mul, horth₁₂, zero_add]
  have htr₁ : T.quotientPseudorep.trace (cayleyHamiltonProjLeft T a₀ μ₂ u) = 1 := by
    unfold cayleyHamiltonProjLeft
    rw [map_smul, map_sub, T.quotientPseudorep_trace_mk, htr]
    rw [T.quotientPseudorep.trace_algebraMap, T.quotientPseudorep_dim, hT.dim_eq_two, Nat.cast_two]
    rw [smul_eq_mul]
    have hcalc : μ₁ + μ₂ - μ₂ * 2 = (u : R) := by
      rw [hu]
      ring
    rw [hcalc, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have htr₂ : T.quotientPseudorep.trace (cayleyHamiltonProjRight T a₀ μ₁ u) = 1 := by
    have htot := congrArg T.quotientPseudorep.trace hsum
    rw [map_add, htr₁, T.quotientPseudorep.trace_one, T.quotientPseudorep_dim] at htot
    rw [hT.dim_eq_two, Nat.cast_two] at htot
    have hgoal : T.quotientPseudorep.trace (cayleyHamiltonProjRight T a₀ μ₁ u) =
        (1 + T.quotientPseudorep.trace (cayleyHamiltonProjRight T a₀ μ₁ u)) - 1 := by
      ring
    rw [hgoal, htot]
    ring
  exact ⟨he₁, he₂, hsum, horth₁₂, horth₂₁, htr₁, htr₂⟩

end ResidualMultiplicityFreeness

section FieldAndLocalResidueSeparation

/-- Lifting residual multiplicity-freeness along a local ring homomorphism $\pi : R \to k$ into a
residue field $k$: for distinct indices $i \ne j$, there exists $g \in G$ such that
$\chi_i(g) - \chi_j(g) \in R^\times$. -/
theorem exists_isUnit_sub_of_residue_multiplicityFree
    {R k G : Type*} [CommRing R] [Field k] [Monoid G] (π : R →+* k) [IsLocalHom π]
    {r : ℕ} (χ : Fin r → (G →* Rˣ))
    (hMF : IsResiduallyMultiplicityFree (fun i => (Units.map π.toMonoidHom).comp (χ i)))
    {i j : Fin r} (hij : i ≠ j) :
    ∃ g : G, IsUnit (((χ i g : Rˣ) : R) - ((χ j g : Rˣ) : R)) := by
  rw [isResiduallyMultiplicityFree_iff_exists_sep] at hMF
  rcases hMF i j hij with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  apply isUnit_of_map_unit π
  rw [map_sub]
  exact Ne.isUnit (sub_ne_zero.mpr hg)

/-- Orthogonal projection separation for two distinct characters $\chi_1 \ne \chi_2$ valued in
$k^\times$ over a field $k$: the faithful Cayley--Hamilton quotient of $\chi_1 \oplus \chi_2$ on
$k[G]$ contains complete non-zero orthogonal trace-$1$ idempotents $e_1, e_2$. -/
theorem exists_orthogonal_idempotents_of_distinct_chars
    {G k : Type*} [Monoid G] [Field k] {χ₁ χ₂ : G →* kˣ} (hne : χ₁ ≠ χ₂) :
    let T := (Pseudorep.ofAlgHom (unitCharAlgHom χ₁)).addSum
      (Pseudorep.ofAlgHom (unitCharAlgHom χ₂))
    ∃ e₁ e₂ : T.KerQuotient,
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
        e₁ + e₂ = 1 ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧
        T.quotientPseudorep.trace e₁ = 1 ∧ T.quotientPseudorep.trace e₂ = 1 ∧
        e₁ ≠ 0 ∧ e₂ ≠ 0 := by
  dsimp only
  have hfg : ∃ g : G, ((χ₁ g : kˣ) : k) ≠ ((χ₂ g : kˣ) : k) := by
    rw [DFunLike.ne_iff] at hne
    rcases hne with ⟨g, hg⟩
    exact ⟨g, fun hval => hg (Units.ext hval)⟩
  rcases hfg with ⟨g₀, hg₀⟩
  let T := (Pseudorep.ofAlgHom (unitCharAlgHom χ₁)).addSum
    (Pseudorep.ofAlgHom (unitCharAlgHom χ₂))
  let u : kˣ := Units.mk0 (((χ₁ g₀ : kˣ) : k) - ((χ₂ g₀ : kˣ) : k)) (sub_ne_zero.mpr hg₀)
  have hCH := isDimTwoCayleyHamilton_addSum_ofAlgHom (unitCharAlgHom χ₁) (unitCharAlgHom χ₂)
  have htr : T.trace (MonoidAlgebra.single g₀ 1) =
      ((χ₁ g₀ : kˣ) : k) + ((χ₂ g₀ : kˣ) : k) := by
    simp only [T, Pseudorep.addSum_trace_apply, Pseudorep.ofAlgHom_trace_apply,
      unitCharAlgHom_single_one]
  have hdet : charProdDet (unitCharAlgHom χ₁) (unitCharAlgHom χ₂) (MonoidAlgebra.single g₀ 1) =
      ((χ₁ g₀ : kˣ) : k) * ((χ₂ g₀ : kˣ) : k) := by
    simp only [charProdDet_apply, unitCharAlgHom_single_one]
  have hidem := hCH.complete_orthogonal_idempotents (MonoidAlgebra.single g₀ 1) htr hdet u rfl
  dsimp only at hidem
  rcases hidem with ⟨he₁, he₂, hsum, hm₁₂, hm₂₁, htr₁, htr₂⟩
  refine ⟨cayleyHamiltonProjLeft T (MonoidAlgebra.single g₀ 1) (χ₂ g₀) u,
    cayleyHamiltonProjRight T (MonoidAlgebra.single g₀ 1) (χ₁ g₀) u,
    he₁, he₂, hsum, hm₁₂, hm₂₁, htr₁, htr₂, ?_, ?_⟩
  · intro hz₁
    rw [hz₁, map_zero] at htr₁
    exact zero_ne_one htr₁
  · intro hz₂
    rw [hz₂, map_zero] at htr₂
    exact zero_ne_one htr₂

end FieldAndLocalResidueSeparation

section ConcreteWitnessesAndSharpness

/-- Concrete reflection matrix $s \in \mathrm{GL}_2(R)$ of order $2$ swapping the two basis
vectors. -/
@[expose] def dihedralSwapGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete rotation matrix $t \in \mathrm{GL}_2(R)$ of order $3$, generating a non-abelian
$S_3$-subgroup together with `dihedralSwapGL2 R`. -/
@[expose] def dihedralRotGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![0, -1], ![1, -1]]
  inv := Matrix.of ![![-1, 1], ![-1, 0]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-vacuity witness 1 for `IsDimTwoCayleyHamilton` and `Pseudorep.baseChange`: non-abelian
$S_3$-generated $\mathrm{GL}_2(\mathbb{Z})$ representation on `MonoidAlgebra ℤ (GL 2 ℤ)` and its
base change to the non-domain local ring $\mathbb{Z}/9\mathbb{Z} = \mathrm{ZMod}\;9$. -/
private theorem witness_isDimTwoCayleyHamilton_nonabelian_int_and_zmod9 :
    let ρℤ := MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℤ)
    let Tℤ := Pseudorep.ofGL2Rep ρℤ
    let s := dihedralSwapGL2 ℤ
    let t := dihedralRotGL2 ℤ
    s * t ≠ t * s ∧
      IsDimTwoCayleyHamilton Tℤ (gl2MonoidAlgebraDet ρℤ) ∧
      Tℤ.trace (MonoidAlgebra.single s 1) = 0 ∧
      Tℤ.trace (MonoidAlgebra.single t 1) = -1 ∧
      (Tℤ.baseChange (Int.castRingHom (ZMod 9))).trace (MonoidAlgebra.single t 1) =
        (-1 : ZMod 9) := by
  dsimp only
  refine ⟨?_, isDimTwoCayleyHamilton_ofGL2Rep _, ?_, ?_, ?_⟩
  · intro hcomm
    have h00 := congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 2) ℤ => (u : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hcomm
    dsimp only [Units.val_mul, dihedralSwapGL2, dihedralRotGL2] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h00
    omega
  · rw [ofGL2Rep_trace_single_one]
    simp [dihedralSwapGL2, Matrix.trace, Fin.sum_univ_two]
  · rw [ofGL2Rep_trace_single_one]
    simp [dihedralRotGL2, Matrix.trace, Fin.sum_univ_two]
  · rw [Pseudorep.baseChange_trace_single, one_mul, ofGL2Rep_trace_single_one]
    simp [dihedralRotGL2, Matrix.trace, Fin.sum_univ_two]

/-- Non-semisimple upper-triangular $2 \times 2$ subalgebra over any commutative ring $R$. -/
@[expose] def upperTriSubalgebra (R : Type*) [CommRing R] :
    Subalgebra R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M : Matrix (Fin 2) (Fin 2) R | M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    change (M * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM, hN, zero_mul, mul_zero, add_zero]
  one_mem' := rfl
  add_mem' {M N} hM hN := by
    change M 1 0 + N 1 0 = 0
    rw [hM, hN, add_zero]
  zero_mem' := rfl
  algebraMap_mem' r := by
    change (algebraMap R (Matrix (Fin 2) (Fin 2) R) r) 1 0 = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_ne (by omega : (1 : Fin 2) ≠ 0)]
    rw [smul_zero]

/-- Non-vacuity witness 2 for `IsDimTwoCayleyHamilton` and `Pseudorep.KerQuotient`: on the
upper-triangular $2 \times 2$ subalgebra over $\mathbb{Z}/9\mathbb{Z}$, the strictly
upper-triangular unipotent generator $E_{0,1} \ne 0$ lies in `T.kerSubmodule` ($\ker(T) \ne \bot$)
and vanishes in the faithful Cayley--Hamilton quotient while $1 \notin \ker(T)$. -/
private theorem witness_upperTriangular_zmod9_nontrivial_kerQuotient :
    let U := upperTriSubalgebra (ZMod 9)
    let T := Pseudorep.ofMatrixAlgHom U.val
    let D := matrixAlgHomDet U.val
    let e01 : U := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩
    IsDimTwoCayleyHamilton T D ∧
      e01 ≠ 0 ∧
      e01 ∈ T.kerSubmodule ∧
      (1 : U) ∉ T.kerSubmodule ∧
      T.kerQuotientMk e01 = 0 ∧
      T.kerQuotientMk 1 ≠ 0 := by
  dsimp only
  let U := upperTriSubalgebra (ZMod 9)
  let T := Pseudorep.ofMatrixAlgHom U.val
  let e01 : U := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩
  have he01_ne : e01 ≠ 0 := by
    intro h0
    have h01 := congrArg (fun x : U => x.1 0 1) h0
    dsimp only [e01, ZeroMemClass.coe_zero, Matrix.zero_apply] at h01
    exact absurd (congrArg ZMod.val h01) (by change 1 ≠ 0; omega)
  have he01_ker : e01 ∈ T.kerSubmodule := by
    rw [Pseudorep.mem_kerSubmodule]
    intro y
    change Matrix.trace (e01.1 * y.1) = 0
    have hy10 : y.1 1 0 = 0 := y.2
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [e01, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hy10]
    ring
  have hone_not_ker : (1 : U) ∉ T.kerSubmodule := by
    intro h1
    have htr := T.trace_eq_zero_of_mem_ker h1
    have h2 : T.trace 1 = (2 : ZMod 9) :=
      (isDimTwoCayleyHamilton_ofMatrixAlgHom U.val).trace_one
    rw [h2] at htr
    exact absurd (congrArg ZMod.val htr) (by change 2 ≠ 0; omega)
  refine ⟨isDimTwoCayleyHamilton_ofMatrixAlgHom U.val, he01_ne, he01_ker, hone_not_ker, ?_, ?_⟩
  · exact (T.kerQuotientMk_eq_zero_iff e01).mpr he01_ker
  · intro hmk1
    exact hone_not_ker ((T.kerQuotientMk_eq_zero_iff 1).mp hmk1)

/-- Non-vacuity witness 2 for `Pseudorep.baseChange`: reduction modulo $3$ along
$\mathrm{ZMod}\;9 \to \mathrm{ZMod}\;3$ of the $S_3$-generated $\mathrm{GL}_2(\mathrm{ZMod}\;9)$
pseudorepresentation. -/
private theorem witness_baseChange_zmod9_to_zmod3 :
    let ρ9 := MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) (ZMod 9))
    let T9 := Pseudorep.ofGL2Rep ρ9
    let π : ZMod 9 →+* ZMod 3 := ZMod.castHom ⟨3, rfl⟩ (ZMod 3)
    (T9.baseChange π).dim = 2 ∧
      (T9.baseChange π).trace (MonoidAlgebra.single (dihedralRotGL2 (ZMod 9)) 1) =
        (2 : ZMod 3) := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rw [Pseudorep.baseChange_trace_single, one_mul, ofGL2Rep_trace_single_one]
  dsimp only [MonoidHom.id_apply]
  have htr : Matrix.trace (dihedralRotGL2 (ZMod 9) : Matrix (Fin 2) (Fin 2) (ZMod 9)) = -1 := by
    simp [dihedralRotGL2, Matrix.trace, Fin.sum_univ_two]
  rw [htr, map_neg, map_one]
  rfl

/-- Non-vacuity witness 1 for `IsResiduallyMultiplicityFree` and orthogonal idempotents:
the trivial character and `modTwoSignCharMod5` on `Multiplicative (ZMod 2)` over `ZMod 5`. -/
private theorem witness_residuallyMultiplicityFree_two_chars_zmod5 :
    let χ : Fin 2 → (Multiplicative (ZMod 2) →* (ZMod 5)ˣ) := ![1, modTwoSignCharMod5]
    IsResiduallyMultiplicityFree χ ∧
      ∃ e₁ e₂ :
          ((Pseudorep.ofAlgHom (unitCharAlgHom (χ 0))).addSum
            (Pseudorep.ofAlgHom (unitCharAlgHom (χ 1)))).KerQuotient,
        IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ e₁ + e₂ = 1 ∧ e₁ * e₂ = 0 ∧
          e₁ ≠ 0 ∧ e₂ ≠ 0 := by
  dsimp only
  let χ : Fin 2 → (Multiplicative (ZMod 2) →* (ZMod 5)ˣ) := ![1, modTwoSignCharMod5]
  have h01 : χ 0 ≠ χ 1 := by
    intro heq
    have hg := congrArg
      (fun φ => ((φ (Multiplicative.ofAdd (1 : ZMod 2)) : (ZMod 5)ˣ) : ZMod 5)) heq
    dsimp only [χ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      MonoidHom.one_apply, Units.val_one] at hg
    simp only [modTwoSignCharMod5_ofAdd_one, Units.val_neg, Units.val_one] at hg
    exact absurd (congrArg ZMod.val hg) (by change 1 ≠ 4; omega)
  have hMF : IsResiduallyMultiplicityFree χ := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · exact h01
    · fin_cases j
      · exact h01.symm
      · exact False.elim (hij rfl)
  let T := (Pseudorep.ofAlgHom (unitCharAlgHom (χ 0))).addSum
    (Pseudorep.ofAlgHom (unitCharAlgHom (χ 1)))
  let g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let u : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
  have hCH := isDimTwoCayleyHamilton_addSum_ofAlgHom
    (unitCharAlgHom (χ 0)) (unitCharAlgHom (χ 1))
  have htr : T.trace (MonoidAlgebra.single g₀ 1) = (1 : ZMod 5) + (-1 : ZMod 5) := by
    simp only [T, Pseudorep.addSum_trace_apply, Pseudorep.ofAlgHom_trace_apply,
      unitCharAlgHom_single_one, χ, g₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, MonoidHom.one_apply, Units.val_one,
      modTwoSignCharMod5_ofAdd_one, Units.val_neg]
  have hdet : charProdDet (unitCharAlgHom (χ 0)) (unitCharAlgHom (χ 1))
      (MonoidAlgebra.single g₀ 1) = (1 : ZMod 5) * (-1 : ZMod 5) := by
    simp only [charProdDet_apply, unitCharAlgHom_single_one, χ, g₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      MonoidHom.one_apply, Units.val_one, modTwoSignCharMod5_ofAdd_one, Units.val_neg]
  have hidem := hCH.complete_orthogonal_idempotents
    (MonoidAlgebra.single g₀ 1) htr hdet u rfl
  dsimp only at hidem
  rcases hidem with ⟨he₁, he₂, hsum, hm₁₂, _, htr₁, htr₂⟩
  refine ⟨hMF, cayleyHamiltonProjLeft T (MonoidAlgebra.single g₀ 1) (-1) u,
    cayleyHamiltonProjRight T (MonoidAlgebra.single g₀ 1) 1 u,
    he₁, he₂, hsum, hm₁₂, ?_, ?_⟩
  · intro hz₁
    rw [hz₁, map_zero] at htr₁
    exact absurd (congrArg ZMod.val htr₁) (by change 0 ≠ 1; omega)
  · intro hz₂
    rw [hz₂, map_zero] at htr₂
    exact absurd (congrArg ZMod.val htr₂) (by change 0 ≠ 1; omega)

/-- Canonical primitive $3$rd root of unity $2 \in (\mathrm{ZMod}\;7)^\times$ ($2^3 \equiv 1$). -/
@[expose] def mod7CubeRootUnit : (ZMod 7)ˣ where
  val := 2
  inv := 4
  val_inv := rfl
  inv_val := rfl

/-- Order-$3$ character family on `Multiplicative (ZMod 3)` into `(ZMod 7)ˣ` indexed by
$k \in \mathrm{Fin}\;3$, sending the generator to $2^k \bmod 7$. -/
@[expose] def modThreeCubeRootCharMod7 (k : Fin 3) : Multiplicative (ZMod 3) →* (ZMod 7)ˣ where
  toFun g := (mod7CubeRootUnit ^ k.val) ^ (Multiplicative.toAdd g).val
  map_one' := by
    change (mod7CubeRootUnit ^ k.val) ^ (0 : ZMod 3).val = 1
    simp
  map_mul' g h := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
    change (mod7CubeRootUnit ^ k.val) ^ (a + b).val =
      (mod7CubeRootUnit ^ k.val) ^ a.val * (mod7CubeRootUnit ^ k.val) ^ b.val
    fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

/-- Non-vacuity witness 2 for `IsResiduallyMultiplicityFree`: $3$-tuple of pairwise distinct
characters on `Multiplicative (ZMod 3)` over `ZMod 7` valued in $\{1, 2, 4\}$. -/
private theorem witness_residuallyMultiplicityFree_three_chars_zmod7 :
    IsResiduallyMultiplicityFree modThreeCubeRootCharMod7 := by
  rw [isResiduallyMultiplicityFree_iff_exists_sep]
  intro i j hij
  refine ⟨Multiplicative.ofAdd (1 : ZMod 3), ?_⟩
  change (((mod7CubeRootUnit ^ i.val) ^ (1 : ZMod 3).val : (ZMod 7)ˣ) : ZMod 7) ≠
    (((mod7CubeRootUnit ^ j.val) ^ (1 : ZMod 3).val : (ZMod 7)ˣ) : ZMod 7)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · intro h; exact absurd (congrArg ZMod.val h) (by change 1 ≠ 2; omega)
  · intro h; exact absurd (congrArg ZMod.val h) (by change 1 ≠ 4; omega)
  · intro h; exact absurd (congrArg ZMod.val h) (by change 2 ≠ 1; omega)
  · exact absurd rfl hij
  · intro h; exact absurd (congrArg ZMod.val h) (by change 2 ≠ 4; omega)
  · intro h; exact absurd (congrArg ZMod.val h) (by change 4 ≠ 1; omega)
  · intro h; exact absurd (congrArg ZMod.val h) (by change 4 ≠ 2; omega)
  · exact absurd rfl hij

/-- **Characteristic-$2$ Sharpness Counterexample A**: Over $R = \mathrm{ZMod}\;2$, the quadratic
trace expression $\Lambda_2(T)(M, M) = \mathrm{tr}(M)^2 - \mathrm{tr}(M^2)$ vanishes identically on
`Matrix (Fin 2) (Fin 2) (ZMod 2)` while $\det(I_2) = 1 \ne 0$, proving that $\Lambda_2(T)(x, x)$
fails multiplicativity/unit normalization and cannot recover $\det$ without `IsUnit (2 : R)`. -/
theorem zmod2_matrix_bilinearDet2_eq_zero_ne_det_one :
    ¬ IsUnit (2 : ZMod 2) ∧
      Matrix.det (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 ∧
      (1 : ZMod 2) ≠ 0 ∧
      ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
        (matrixPseudorep (ZMod 2) 2).bilinearDet2 M M = 0 := by
  have h2z : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  refine ⟨by rw [h2z]; exact not_isUnit_zero, Matrix.det_one, one_ne_zero, ?_⟩
  intro M
  have htwo := (isDimTwoCayleyHamilton_matrix (ZMod 2)).two_mul_detMap M
  rw [h2z, zero_mul] at htwo
  exact htwo.symm

/-- **Characteristic-$2$ Sharpness Counterexample B (Chenevier Determinant Non-Uniqueness)**:
Over $R = \mathrm{ZMod}\;2$ on $A = \mathrm{ZMod}\;2 \times \mathrm{ZMod}\;2$, a single
$2$-dimensional central trace functional $T$ admits two genuinely distinct quadratic determinant
maps `detMap₁ ≠ detMap₂` both satisfying `IsDimTwoCayleyHamilton`, proving that the hypothesis
`IsUnit (2 : R)` in `IsDimTwoCayleyHamilton.detMap_unique_of_isUnit_two` is sharp. -/
theorem zmod2_cayleyHamilton_detMap_not_unique :
    ¬ IsUnit (2 : ZMod 2) ∧
      ∃ (T : Pseudorep (ZMod 2) (ZMod 2 × ZMod 2))
        (detMap₁ detMap₂ : ZMod 2 × ZMod 2 → ZMod 2),
        IsDimTwoCayleyHamilton T detMap₁ ∧
          IsDimTwoCayleyHamilton T detMap₂ ∧
          detMap₁ (1, 0) = 1 ∧
          detMap₂ (1, 0) = 0 ∧
          detMap₁ ≠ detMap₂ := by
  refine ⟨by rw [show (2 : ZMod 2) = ((2 : ℕ) : ZMod 2) from rfl, ZMod.natCast_self 2]
             exact not_isUnit_zero, ?_⟩
  let χ₁ : ZMod 2 × ZMod 2 →ₐ[ZMod 2] ZMod 2 := AlgHom.fst (ZMod 2) (ZMod 2) (ZMod 2)
  let χ₂ : ZMod 2 × ZMod 2 →ₐ[ZMod 2] ZMod 2 := AlgHom.snd (ZMod 2) (ZMod 2) (ZMod 2)
  let T₁ := (Pseudorep.ofAlgHom χ₁).addSum (Pseudorep.ofAlgHom χ₁)
  let T₂ := (Pseudorep.ofAlgHom χ₂).addSum (Pseudorep.ofAlgHom χ₂)
  have hTeq : T₁ = T₂ := by
    apply Pseudorep.ext
    · apply LinearMap.ext
      rintro ⟨a, b⟩
      change χ₁ (a, b) + χ₁ (a, b) = χ₂ (a, b) + χ₂ (a, b)
      simp only [χ₁, χ₂, AlgHom.fst_apply, AlgHom.snd_apply]
      fin_cases a <;> fin_cases b <;> rfl
    · rfl
  have hCH₁ : IsDimTwoCayleyHamilton T₁ (charProdDet χ₁ χ₁) :=
    isDimTwoCayleyHamilton_addSum_ofAlgHom χ₁ χ₁
  have hCH₂ : IsDimTwoCayleyHamilton T₁ (charProdDet χ₂ χ₂) := by
    rw [hTeq]
    exact isDimTwoCayleyHamilton_addSum_ofAlgHom χ₂ χ₂
  refine ⟨T₁, charProdDet χ₁ χ₁, charProdDet χ₂ χ₂, hCH₁, hCH₂, rfl, rfl, ?_⟩
  intro heq
  have h10 : charProdDet χ₁ χ₁ (1, 0) = charProdDet χ₂ χ₂ (1, 0) :=
    congrArg (fun f : ZMod 2 × ZMod 2 → ZMod 2 => f (1, 0)) heq
  exact one_ne_zero h10

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.BellaicheChenevier
