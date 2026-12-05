/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Bellaïche–Chenevier Cayley–Hamilton Generalized Matrix Algebras and Peirce Trace Structure

This module develops multiplicity-free generalized matrix algebras (GMAs), universal trace-faithful
quotients, characteristic-free Cayley–Hamilton identities in ranks `2` and `3`, Newton–Peirce
idempotent lifting across nilpotent ideals, and rank-`3` upper-Iwahori GMA realizations, following:
* J. Bellaïche and G. Chenevier (2009), *Families of Galois Representations and Selmer Groups*,
  *Astérisque* **324**, Soc. Math. France, §§1.2–1.4, Proposition 1.2.3, Lemma 1.4.3, Theorem 1.4.4.
* J. Bellaïche and G. Chenevier (2006), *Lissité de la courbe de Hecke de `GL_2` aux points
  Eisenstein critiques*, *J. Inst. Math. Jussieu* **5**, 333–349.
-/

public section

namespace PaperLib.GaloisDeformation.CayleyHamiltonTrace

section PeirceCore

/-- Pure-data tuple of idempotent elements and diagonal scalar coordinate forms on an `A`-algebra
`E` indexed by `ι`, following Bellaïche–Chenevier (2009), Section 1.3. -/
structure PeirceSplitting (A E ι : Type*) [CommRing A] [Ring E] [Algebra A E] where
  /-- Assigned algebra element for each block index `i : ι`. -/
  idem : ι → E
  /-- Assigned `A`-linear diagonal coordinate extraction form for each index `i : ι`. -/
  diagCoord : ι → (E →ₗ[A] A)

/-- Unbundled predicate asserting that `e : ι → E` is a complete pairwise-orthogonal family of
idempotents in `E`. -/
@[expose] def IsCompleteOrthogonalIdempotents {E ι : Type*} [Ring E] [Fintype ι]
    (e : ι → E) : Prop :=
  (∀ i : ι, e i * e i = e i) ∧
    (∀ i j : ι, i ≠ j → e i * e j = 0) ∧
    (∑ i : ι, e i) = 1

theorem IsCompleteOrthogonalIdempotents.mul_self {E ι : Type*} [Ring E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) (i : ι) :
    e i * e i = e i :=
  he.1 i

theorem IsCompleteOrthogonalIdempotents.mul_eq_zero_of_ne {E ι : Type*} [Ring E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) {i j : ι}
    (hij : i ≠ j) : e i * e j = 0 :=
  he.2.1 i j hij

theorem IsCompleteOrthogonalIdempotents.sum_eq_one {E ι : Type*} [Ring E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) :
    (∑ i : ι, e i) = 1 :=
  he.2.2

/-- Unbundled predicate asserting that `P : PeirceSplitting A E ι` equips `E` with a
multiplicity-free `(1, ..., 1)` scalar Peirce decomposition over `A` (Bellaïche–Chenevier 2009,
Definition 1.3.1 and Theorem 1.4.4). -/
@[expose] def IsScalarPeirceDecomposition {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] (P : PeirceSplitting A E ι) : Prop :=
  IsCompleteOrthogonalIdempotents P.idem ∧
    (∀ i : ι, P.diagCoord i (P.idem i) = 1) ∧
    (∀ (i : ι) (x : E), P.idem i * x * P.idem i = algebraMap A E (P.diagCoord i x) * P.idem i) ∧
    (∀ (i : ι) (x : E), P.diagCoord i (P.idem i * x * P.idem i) = P.diagCoord i x) ∧
    (∀ (i j k : ι) (x : E), (i ≠ j ∨ j ≠ k) → P.diagCoord j (P.idem i * x * P.idem k) = 0)

theorem IsScalarPeirceDecomposition.isCompleteOrthogonalIdempotents {A E ι : Type*}
    [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) :
    IsCompleteOrthogonalIdempotents P.idem :=
  hP.1

theorem IsScalarPeirceDecomposition.diagCoord_idem {A E ι : Type*}
    [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) (i : ι) :
    P.diagCoord i (P.idem i) = 1 :=
  hP.2.1 i

theorem IsScalarPeirceDecomposition.idem_mul_idem_eq {A E ι : Type*}
    [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) (i : ι) (x : E) :
    P.idem i * x * P.idem i = algebraMap A E (P.diagCoord i x) * P.idem i :=
  hP.2.2.1 i x

theorem IsScalarPeirceDecomposition.diagCoord_idem_mul_idem {A E ι : Type*}
    [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) (i : ι) (x : E) :
    P.diagCoord i (P.idem i * x * P.idem i) = P.diagCoord i x :=
  hP.2.2.2.1 i x

theorem IsScalarPeirceDecomposition.diagCoord_offDiag_eq_zero {A E ι : Type*}
    [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) {i j k : ι}
    (x : E) (h : i ≠ j ∨ j ≠ k) :
    P.diagCoord j (P.idem i * x * P.idem k) = 0 :=
  hP.2.2.2.2 i j k x h

/-- The `(i, j)` Peirce corner `A`-linear endomorphism `x ↦ e_i * x * e_j` on `E`. -/
@[expose] def peirceProjLinearMap (A : Type*) [CommRing A] {E ι : Type*} [Ring E] [Algebra A E]
    (e : ι → E) (i j : ι) : E →ₗ[A] E where
  toFun x := e i * x * e j
  map_add' x y := by
    calc
      e i * (x + y) * e j = (e i * x + e i * y) * e j := by rw [mul_add]
      _ = e i * x * e j + e i * y * e j := by rw [add_mul]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

@[scoped simp]
theorem peirceProjLinearMap_apply (A : Type*) [CommRing A] {E ι : Type*} [Ring E] [Algebra A E]
    (e : ι → E) (i j : ι) (x : E) :
    peirceProjLinearMap A e i j x = e i * x * e j :=
  rfl

/-- The `(i, j)` Peirce corner `A`-submodule `A_{i, j} = {x ∈ E | e_i x = x ∧ x e_j = x}`. -/
@[expose] def peirceCornerSubmodule (A : Type*) [CommRing A] {E ι : Type*} [Ring E] [Algebra A E]
    (e : ι → E) (i j : ι) : Submodule A E where
  carrier := {x : E | e i * x = x ∧ x * e j = x}
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · rw [mul_add, hx.1, hy.1]
    · rw [add_mul, hx.2, hy.2]
  zero_mem' := ⟨mul_zero (e i), zero_mul (e j)⟩
  smul_mem' r x hx := by
    refine ⟨?_, ?_⟩
    · rw [Algebra.mul_smul_comm, hx.1]
    · rw [Algebra.smul_mul_assoc, hx.2]

@[scoped simp]
theorem mem_peirceCornerSubmodule_iff {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (e : ι → E) (i j : ι) (x : E) :
    x ∈ peirceCornerSubmodule A e i j ↔ e i * x = x ∧ x * e j = x :=
  Iff.rfl

theorem peirceProjLinearMap_mem_corner {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {e : ι → E} (he : IsCompleteOrthogonalIdempotents e)
    (i j : ι) (x : E) :
    peirceProjLinearMap A e i j x ∈ peirceCornerSubmodule A e i j := by
  rw [mem_peirceCornerSubmodule_iff, peirceProjLinearMap_apply]
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, he.mul_self]
  · rw [mul_assoc, he.mul_self]

/-- Canonical sum-of-diagonals `A`-linear trace form `T_P = ∑_i diagCoord_i : E →ₗ[A] A`. -/
@[expose] def peirceSumTrace {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    (P : PeirceSplitting A E ι) : E →ₗ[A] A :=
  ∑ i : ι, P.diagCoord i

@[scoped simp]
theorem peirceSumTrace_apply {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E] [Fintype ι]
    (P : PeirceSplitting A E ι) (x : E) :
    peirceSumTrace P x = ∑ i : ι, P.diagCoord i x :=
  LinearMap.sum_apply (Finset.univ : Finset ι) P.diagCoord x

/-- Bilinear multiplication `A_{i, j} →ₗ[A] A_{j, k} →ₗ[A] A_{i, k}` between Peirce corners. -/
@[expose] def peirceCornerMulBilin (A : Type*) [CommRing A] {E ι : Type*} [Ring E] [Algebra A E]
    (e : ι → E) (i j k : ι) :
    peirceCornerSubmodule A e i j →ₗ[A]
      peirceCornerSubmodule A e j k →ₗ[A]
        peirceCornerSubmodule A e i k where
  toFun x :=
    { toFun := fun y =>
        ⟨x.1 * y.1, by
          refine ⟨?_, ?_⟩
          · rw [← mul_assoc, x.2.1]
          · rw [mul_assoc, y.2.2]⟩
      map_add' := fun y₁ y₂ => Subtype.ext (mul_add x.1 y₁.1 y₂.1)
      map_smul' := fun r y => Subtype.ext (Algebra.mul_smul_comm r x.1 y.1) }
  map_add' x₁ x₂ := by
    ext y
    exact add_mul x₁.1 x₂.1 y.1
  map_smul' r x := by
    ext y
    exact Algebra.smul_mul_assoc r x.1 y.1

@[scoped simp]
theorem coe_peirceCornerMulBilin_apply (A : Type*) [CommRing A] {E ι : Type*} [Ring E]
    [Algebra A E] (e : ι → E) (i j k : ι)
    (x : peirceCornerSubmodule A e i j) (y : peirceCornerSubmodule A e j k) :
    ((peirceCornerMulBilin A e i j k x y) : E) = x.1 * y.1 :=
  rfl

/-- Structural `A`-module tensor-product multiplication
`m_{i, j, k} : A_{i, j} ⊗[A] A_{j, k} →ₗ[A] A_{i, k}` (Bellaïche–Chenevier 2009, (1.3.1)). -/
@[expose] def peirceCornerMulTensor (A : Type*) [CommRing A] {E ι : Type*} [Ring E] [Algebra A E]
    (e : ι → E) (i j k : ι) :
    TensorProduct A (peirceCornerSubmodule A e i j) (peirceCornerSubmodule A e j k) →ₗ[A]
      peirceCornerSubmodule A e i k :=
  TensorProduct.lift (peirceCornerMulBilin A e i j k)

@[scoped simp]
theorem coe_peirceCornerMulTensor_tmul (A : Type*) [CommRing A] {E ι : Type*} [Ring E]
    [Algebra A E] (e : ι → E) (i j k : ι)
    (x : peirceCornerSubmodule A e i j) (y : peirceCornerSubmodule A e j k) :
    ((peirceCornerMulTensor A e i j k (x ⊗ₜ[A] y)) : E) = x.1 * y.1 :=
  rfl

/-- Standard diagonal matrix Peirce tuple on `Matrix ι ι A` for any finite decidable `ι`. -/
@[expose] def matrixPeirce (A ι : Type*) [CommRing A] [Fintype ι] [DecidableEq ι] :
    PeirceSplitting A (Matrix ι ι A) ι where
  idem i := Matrix.single i i 1
  diagCoord i :=
    { toFun := fun M => M i i
      map_add' := fun M N => Matrix.add_apply M N i i
      map_smul' := fun r M => Matrix.smul_apply r M i i }

@[scoped simp]
theorem matrixPeirce_idem_apply (A ι : Type*) [CommRing A] [Fintype ι] [DecidableEq ι]
    (i : ι) :
    (matrixPeirce A ι).idem i = Matrix.single i i 1 :=
  rfl

@[scoped simp]
theorem matrixPeirce_diagCoord_apply (A ι : Type*) [CommRing A] [Fintype ι] [DecidableEq ι]
    (i : ι) (M : Matrix ι ι A) :
    (matrixPeirce A ι).diagCoord i M = M i i :=
  rfl

/-- Rank-3 (`d = 3`) closed ground producer over the Artinian local ring `ZMod 9`. -/
@[expose] def finThreeZModNinePeirce :
    PeirceSplitting (ZMod 9) (Matrix (Fin 3) (Fin 3) (ZMod 9)) (Fin 3) :=
  matrixPeirce (ZMod 9) (Fin 3)

/-- Rank-3 (`d = 3`) closed ground producer over the Artinian local ring `DualNumber (ZMod 5)`. -/
@[expose] def finThreeDualZModFivePeirce :
    PeirceSplitting (DualNumber (ZMod 5))
      (Matrix (Fin 3) (Fin 3) (DualNumber (ZMod 5))) (Fin 3) :=
  matrixPeirce (DualNumber (ZMod 5)) (Fin 3)

end PeirceCore

section PeirceDecompositionAndBimoduleAssociativity
/-- Centrality predicate `∀ x y, T (x * y) = T (y * x)` for an `A`-linear trace form `T`. -/
@[expose]
def IsCentralTraceForm {A R : Type*} [CommRing A] [Ring R] [Algebra A R] (T : R →ₗ[A] A) : Prop :=
  ∀ x y : R, T (x * y) = T (y * x)

/-- Faithfulness predicate `∀ x, (∀ y, T (x * y) = 0) → x = 0` (Bellaïche–Chenevier Def. 1.2.1). -/
@[expose]
def IsFaithfulTraceForm {A R : Type*} [CommRing A] [Ring R] [Algebra A R] (T : R →ₗ[A] A) : Prop :=
  ∀ x : R, (∀ y : R, T (x * y) = 0) → x = 0
variable {E ι : Type*} [Ring E]
/-- Complete two-sided Peirce resolution of the identity `x = ∑_i ∑_j e_i x e_j`. -/
theorem sum_peirceProjLinearMap_eq_self (A : Type*) [CommRing A] [Algebra A E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) (x : E) :
    (∑ i : ι, ∑ j : ι, peirceProjLinearMap A e i j x) = x := by
  simp only [peirceProjLinearMap_apply, ← Finset.mul_sum, he.sum_eq_one, mul_one,
    ← Finset.sum_mul, one_mul]

/-- An element whose two-sided Peirce corners all vanish is zero. -/
theorem eq_zero_of_peirceProj_eq_zero [Fintype ι] {e : ι → E}
    (he : IsCompleteOrthogonalIdempotents e) {x : E} (h : ∀ i j : ι, e i * x * e j = 0) :
    x = 0 := by
  rw [← sum_peirceProjLinearMap_eq_self ℤ he x]
  simp only [peirceProjLinearMap_apply, h, Finset.sum_const_zero]

/-- Expansion of the `(i, j)` Peirce corner of a product `x * y` along intermediate indices. -/
theorem peirce_mul_expand [Fintype ι] {e : ι → E} (he : IsCompleteOrthogonalIdempotents e)
    (i j : ι) (x y : E) : e i * (x * y) * e j = ∑ k : ι, (e i * x * e k) * (e k * y * e j) := by
  have hterm : ∀ k : ι, (e i * x * e k) * (e k * y * e j) = (e i * x * e k) * (y * e j) :=
    fun k => by
      calc
        (e i * x * e k) * (e k * y * e j) = e i * x * (e k * e k) * (y * e j) := by
          simp only [mul_assoc]
        _ = (e i * x * e k) * (y * e j) := by rw [he.mul_self k]
  simp only [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, he.sum_eq_one, mul_one]
  simp only [mul_assoc]

/-- Linear-endomorphism idempotence `P_{i, j} ∘ₗ P_{i, j} = P_{i, j}`. -/
theorem peirceProjLinearMap_comp_self (A : Type*) [CommRing A] [Algebra A E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) (i j : ι) :
    (peirceProjLinearMap A e i j).comp (peirceProjLinearMap A e i j) =
      peirceProjLinearMap A e i j := by
  ext x
  simp only [LinearMap.comp_apply, peirceProjLinearMap_apply]
  calc
    e i * (e i * x * e j) * e j = (e i * e i) * x * (e j * e j) := by simp only [mul_assoc]
    _ = e i * x * e j := by rw [he.mul_self i, he.mul_self j]

/-- Mutual orthogonality `P_{i, j} ∘ₗ P_{i', j'} = 0` when `(i, j) ≠ (i', j')`. -/
theorem peirceProjLinearMap_comp_eq_zero_of_ne (A : Type*) [CommRing A] [Algebra A E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) {i j i' j' : ι} (h : i ≠ i' ∨ j ≠ j') :
    (peirceProjLinearMap A e i j).comp (peirceProjLinearMap A e i' j') = 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, peirceProjLinearMap_apply]
  rw [(by simp only [mul_assoc] : e i * (e i' * x * e j') * e j = (e i * e i') * x * (e j' * e j))]
  rcases h with hii | hjj
  · rw [he.mul_eq_zero_of_ne hii, zero_mul, zero_mul]
  · rw [he.mul_eq_zero_of_ne (Ne.symm hjj), mul_zero]

/-- Fixed-point characterization and range identity of `peirceProjLinearMap A e i j`. -/
theorem range_peirceProjLinearMap_eq_corner (A : Type*) [CommRing A] [Algebra A E] [Fintype ι]
    {e : ι → E} (he : IsCompleteOrthogonalIdempotents e) (i j : ι) :
    LinearMap.range (peirceProjLinearMap A e i j) = peirceCornerSubmodule A e i j := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ peirceProjLinearMap_mem_corner he i j y,
    fun hx => ⟨x, by rw [peirceProjLinearMap_apply, hx.1, hx.2]⟩⟩

/-- Orthogonality of Peirce corner multiplication across mismatched inner indices `j ≠ j'`. -/
theorem corner_mul_eq_zero_of_ne {A : Type*} [CommRing A] [Algebra A E] [Fintype ι] {e : ι → E}
    (he : IsCompleteOrthogonalIdempotents e) {i j j' k : ι} (hjj : j ≠ j') {x y : E}
    (hx : x ∈ peirceCornerSubmodule A e i j) (hy : y ∈ peirceCornerSubmodule A e j' k) :
    x * y = 0 := by
  calc
    x * y = (x * e j) * (e j' * y) := by rw [hx.2, hy.1]
    _ = x * (e j * e j') * y := by simp only [mul_assoc]
    _ = 0 := by rw [he.mul_eq_zero_of_ne hjj, mul_zero, zero_mul]

/-- Associativity of bilinear Peirce corner multiplication `peirceCornerMulBilin`. -/
theorem peirceCornerMulBilin_assoc (A : Type*) [CommRing A] [Algebra A E] (e : ι → E)
    (i j k l : ι) (x : peirceCornerSubmodule A e i j) (y : peirceCornerSubmodule A e j k)
    (z : peirceCornerSubmodule A e k l) :
    peirceCornerMulBilin A e i k l (peirceCornerMulBilin A e i j k x y) z =
      peirceCornerMulBilin A e i j l x (peirceCornerMulBilin A e j k l y z) :=
  Subtype.ext (mul_assoc x.1 y.1 z.1)

/-- Pentagon associator compatibility for `peirceCornerMulTensor` (Bellaïche–Chenevier (1.3.2)). -/
theorem peirceCornerMulTensor_assoc_comp (A : Type*) [CommRing A] [Algebra A E] (e : ι → E)
    (i j k l : ι) :
    (peirceCornerMulTensor A e i k l).comp
        (TensorProduct.map (peirceCornerMulTensor A e i j k) LinearMap.id) =
      (peirceCornerMulTensor A e i j l).comp
        ((TensorProduct.map LinearMap.id (peirceCornerMulTensor A e j k l)).comp
          (TensorProduct.assoc A (peirceCornerSubmodule A e i j)
            (peirceCornerSubmodule A e j k) (peirceCornerSubmodule A e k l)).toLinearMap) :=
  TensorProduct.ext_threefold fun x y z => Subtype.ext (mul_assoc x.1 y.1 z.1)
variable {A : Type*} [CommRing A] [Algebra A E]
/-- Canonical `A`-linear isomorphism `A_{i, i} ≃ₗ[A] A` via `P.diagCoord i`. -/
@[expose] def diagCornerLinearEquiv [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i : ι) : peirceCornerSubmodule A P.idem i i ≃ₗ[A] A where
  toFun x := P.diagCoord i x.1
  map_add' x y := map_add (P.diagCoord i) x.1 y.1
  map_smul' r x := map_smul (P.diagCoord i) r x.1
  invFun a := ⟨algebraMap A E a * P.idem i, by
    have he := hP.isCompleteOrthogonalIdempotents
    refine ⟨?_, by rw [mul_assoc, he.mul_self i]⟩
    rw [← mul_assoc, ← Algebra.commutes a (P.idem i), mul_assoc, he.mul_self i]⟩
  left_inv x := Subtype.ext (by
    dsimp only
    rw [← hP.idem_mul_idem_eq i x.1, x.2.1, x.2.2])
  right_inv a := by
    change P.diagCoord i (algebraMap A E a * P.idem i) = a
    rw [← Algebra.smul_def, map_smul, hP.diagCoord_idem i, smul_eq_mul, mul_one]

@[scoped simp] theorem diagCornerLinearEquiv_apply [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i : ι) (x : peirceCornerSubmodule A P.idem i i) :
    diagCornerLinearEquiv hP i x = P.diagCoord i x.1 := rfl

@[scoped simp] theorem coe_diagCornerLinearEquiv_symm_apply [Fintype ι]
    {P : PeirceSplitting A E ι} (hP : IsScalarPeirceDecomposition P) (i : ι) (a : A) :
    ((diagCornerLinearEquiv hP i).symm a : E) = algebraMap A E a * P.idem i := rfl

/-- Every primitive Peirce idempotent `P.idem i` has canonical trace `1`. -/
theorem peirceSumTrace_idem [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i : ι) : peirceSumTrace P (P.idem i) = 1 := by
  have he := hP.isCompleteOrthogonalIdempotents
  rw [peirceSumTrace_apply, Finset.sum_eq_single i]
  · exact hP.diagCoord_idem i
  · intro j _ hji
    rw [← (by rw [he.mul_self i, he.mul_self i] : P.idem i * P.idem i * P.idem i = P.idem i)]
    exact hP.diagCoord_offDiag_eq_zero (P.idem i) (Or.inl (Ne.symm hji))
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

/-- The multiplicative identity `1 : E` has canonical trace `Fintype.card ι`. -/
theorem peirceSumTrace_one [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) : peirceSumTrace P 1 = (Fintype.card ι : A) := by
  rw [← hP.isCompleteOrthogonalIdempotents.sum_eq_one, map_sum]
  simp only [peirceSumTrace_idem hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Scalar elements `algebraMap A E a` have canonical trace `a * Fintype.card ι`. -/
theorem peirceSumTrace_algebraMap [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (a : A) :
    peirceSumTrace P (algebraMap A E a) = a * (Fintype.card ι : A) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, peirceSumTrace_one hP, smul_eq_mul]

/-- Off-diagonal Peirce corner elements (`i ≠ j`) have trace zero. -/
theorem peirceSumTrace_corner_of_ne [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) {i j : ι} (hij : i ≠ j) {x : E}
    (hx : x ∈ peirceCornerSubmodule A P.idem i j) : peirceSumTrace P x = 0 := by
  rw [peirceSumTrace_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← (by rw [hx.1, hx.2] : P.idem i * x * P.idem j = x)]
  by_cases hik : i = k
  · exact hP.diagCoord_offDiag_eq_zero x (Or.inr (hik ▸ hij))
  · exact hP.diagCoord_offDiag_eq_zero x (Or.inl hik)

/-- On the `i`-th diagonal Peirce corner `A_{i, i}`, `peirceSumTrace P` equals `P.diagCoord i`. -/
theorem peirceSumTrace_corner_diag [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) {i : ι} {x : E}
    (hx : x ∈ peirceCornerSubmodule A P.idem i i) : peirceSumTrace P x = P.diagCoord i x := by
  rw [peirceSumTrace_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rw [← (by rw [hx.1, hx.2] : P.idem i * x * P.idem i = x)]
    exact hP.diagCoord_offDiag_eq_zero x (Or.inl (Ne.symm hki))
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

private theorem peirceSumTrace_corner_mul_right [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) {i j : ι} {x : E}
    (hx : x ∈ peirceCornerSubmodule A P.idem i j) (z : E) :
    peirceSumTrace P (x * z) = P.diagCoord i (x * (P.idem j * z * P.idem i)) := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hsum : x * z = ∑ l : ι, peirceProjLinearMap A P.idem i l (x * z) := by
    have h1 : ∀ l : ι, peirceProjLinearMap A P.idem i l (x * z) = (x * z) * P.idem l := fun l => by
      rw [peirceProjLinearMap_apply, ← mul_assoc (P.idem i) x z, hx.1]
    simp only [h1, ← Finset.mul_sum, he.sum_eq_one, mul_one]
  rw [hsum, map_sum, Finset.sum_eq_single i]
  · refine (peirceSumTrace_corner_diag hP (peirceProjLinearMap_mem_corner he i i (x * z))).trans
      (congr_arg (P.diagCoord i) ?_)
    calc
      peirceProjLinearMap A P.idem i i (x * z) = (P.idem i * x) * z * P.idem i := by
        simp only [peirceProjLinearMap_apply, mul_assoc]
      _ = (x * P.idem j) * z * P.idem i := by rw [hx.1, hx.2]
      _ = x * (P.idem j * z * P.idem i) := by simp only [mul_assoc]
  · exact fun l _ hli => peirceSumTrace_corner_of_ne hP (Ne.symm hli)
      (peirceProjLinearMap_mem_corner he i l (x * z))
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

private theorem peirceSumTrace_mul_corner_left [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (x : E) {i j : ι} {y : E}
    (hy : y ∈ peirceCornerSubmodule A P.idem j i) :
    peirceSumTrace P (x * y) = P.diagCoord i ((P.idem i * x * P.idem j) * y) := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hsum : x * y = ∑ k : ι, peirceProjLinearMap A P.idem k i (x * y) := by
    have h1 : ∀ k : ι, peirceProjLinearMap A P.idem k i (x * y) = P.idem k * (x * y) := fun k => by
      rw [peirceProjLinearMap_apply, mul_assoc (P.idem k) (x * y) (P.idem i),
        mul_assoc x y (P.idem i), hy.2]
    simp only [h1, ← Finset.sum_mul, he.sum_eq_one, one_mul]
  rw [hsum, map_sum, Finset.sum_eq_single i]
  · refine (peirceSumTrace_corner_diag hP (peirceProjLinearMap_mem_corner he i i (x * y))).trans
      (congr_arg (P.diagCoord i) ?_)
    calc
      peirceProjLinearMap A P.idem i i (x * y) = P.idem i * x * (y * P.idem i) := by
        simp only [peirceProjLinearMap_apply, mul_assoc]
      _ = P.idem i * x * (P.idem j * y) := by rw [hy.2, hy.1]
      _ = (P.idem i * x * P.idem j) * y := by simp only [mul_assoc]
  · exact fun k _ hki => peirceSumTrace_corner_of_ne hP hki
      (peirceProjLinearMap_mem_corner he k i (x * y))
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

/-- Symmetry of diagonal coordinates under opposite Peirce corner multiplication. -/
theorem diagCoord_mul_symm [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P)) {i j : ι}
    {x y : E} (hx : x ∈ peirceCornerSubmodule A P.idem i j)
    (hy : y ∈ peirceCornerSubmodule A P.idem j i) : P.diagCoord i (x * y) = P.diagCoord j (y * x) :=
  by
  have hxy : x * y ∈ peirceCornerSubmodule A P.idem i i :=
    (peirceCornerMulBilin A P.idem i j i ⟨x, hx⟩ ⟨y, hy⟩).2
  have hyx : y * x ∈ peirceCornerSubmodule A P.idem j j :=
    (peirceCornerMulBilin A P.idem j i j ⟨y, hy⟩ ⟨x, hx⟩).2
  rw [← peirceSumTrace_corner_diag hP hxy, ← peirceSumTrace_corner_diag hP hyx]
  exact hT x y

/-- Corner-pairing criterion for faithfulness of `peirceSumTrace P` (Bellaïche–Chenevier §1.3.2). -/
theorem isFaithfulTraceForm_peirceSumTrace_iff [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) :
    IsFaithfulTraceForm (peirceSumTrace P) ↔
      ∀ (i j : ι) (x : E), x ∈ peirceCornerSubmodule A P.idem i j → x ≠ 0 →
        ∃ y ∈ peirceCornerSubmodule A P.idem j i, P.diagCoord i (x * y) ≠ 0 := by
  have he := hP.isCompleteOrthogonalIdempotents
  refine ⟨fun hfaith i j x hx hx0 => ?_, fun hpair x hx => ?_⟩
  · by_contra hnone
    refine hx0 (hfaith x fun z => ?_)
    rw [peirceSumTrace_corner_mul_right hP hx z]
    by_contra hnz
    exact hnone ⟨P.idem j * z * P.idem i, peirceProjLinearMap_mem_corner he j i z, hnz⟩
  · refine eq_zero_of_peirceProj_eq_zero he fun i j => ?_
    by_contra hij0
    rcases hpair i j (P.idem i * x * P.idem j)
        (peirceProjLinearMap_mem_corner he i j x) hij0 with ⟨y, hy, hdiag⟩
    exact hdiag ((peirceSumTrace_mul_corner_left hP x hy).symm.trans (hx y))
end PeirceDecompositionAndBimoduleAssociativity

section UniversalTraceQuotientAndCayleyHamilton
/-- General-rank degree-`d` Cayley–Hamilton identity and identity trace `d` on `M_d(A)`. -/
theorem matrix_aeval_charpoly_eq_zero (A : Type*) [CommRing A] (d : ℕ)
    (M : Matrix (Fin d) (Fin d) A) :
    Polynomial.aeval M M.charpoly = 0 ∧
      peirceSumTrace (matrixPeirce A (Fin d)) 1 = (d : A) := by
  refine ⟨Matrix.aeval_self_charpoly M, ?_⟩
  simp only [peirceSumTrace_apply, matrixPeirce_diagCoord_apply, Matrix.one_apply_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
variable {A R B E ι : Type*} [CommRing A] [Ring R] [Algebra A R] [Ring B] [Algebra A B]
  [Ring E] [Algebra A E]
/-- The trace-radical `A`-submodule `{x ∈ R | ∀ y : R, T (x * y) = 0}` of `T : R →ₗ[A] A`. -/
@[expose] def traceKernelSubmodule (T : R →ₗ[A] A) : Submodule A R where
  carrier := {x : R | ∀ y : R, T (x * y) = 0}
  add_mem' {x1 x2} hx1 hx2 y := by rw [add_mul, map_add, hx1 y, hx2 y, add_zero]
  zero_mem' y := by rw [zero_mul, map_zero]
  smul_mem' a x hx y := by rw [Algebra.smul_mul_assoc, map_smul, hx y, smul_zero]

theorem mem_traceKernelSubmodule_iff (T : R →ₗ[A] A) (x : R) :
    x ∈ traceKernelSubmodule T ↔ ∀ y : R, T (x * y) = 0 := Iff.rfl

/-- Right-ideal stability `T ((x * r) * y) = T (x * (r * y)) = 0` of `traceKernelSubmodule T`. -/
theorem mul_mem_right_traceKernelSubmodule {T : R →ₗ[A] A} {x : R}
    (hx : x ∈ traceKernelSubmodule T) (r : R) : x * r ∈ traceKernelSubmodule T :=
  fun y => by simpa only [mul_assoc] using hx (r * y)

/-- Left-ideal stability `T ((r * x) * y) = T (x * (y * r)) = 0` under `IsCentralTraceForm T`. -/
theorem mul_mem_left_traceKernelSubmodule {T : R →ₗ[A] A} (hT : IsCentralTraceForm T) (r : R)
    {x : R} (hx : x ∈ traceKernelSubmodule T) : r * x ∈ traceKernelSubmodule T :=
  fun y => by simpa only [mul_assoc, hT r (x * y)] using hx (y * r)

/-- Two-sided ring congruence `∀ u v, T (u * (x - y) * v) = 0` cutting out `R / ker T`. -/
@[expose] def traceKernelRingCon (T : R →ₗ[A] A) : RingCon R where
  r x y := ∀ u v : R, T (u * (x - y) * v) = 0
  iseqv :=
    { refl := fun _ u v => by rw [sub_self, mul_zero, zero_mul, map_zero]
      symm := fun {x y} hxy u v => by
        rw [(by noncomm_ring : u * (y - x) * v = -(u * (x - y) * v)), map_neg, hxy u v, neg_zero]
      trans := fun {x y z} hxy hyz u v => by
        rw [(by noncomm_ring : u * (x - z) * v = u * (x - y) * v + u * (y - z) * v), map_add,
          hxy u v, hyz u v, add_zero] }
  add' {x1 y1 x2 y2} h1 h2 u v := by
    rw [(by noncomm_ring : u * (x1 + x2 - (y1 + y2)) * v =
      u * (x1 - y1) * v + u * (x2 - y2) * v), map_add, h1 u v, h2 u v, add_zero]
  mul' {x1 y1 x2 y2} h1 h2 u v := by
    rw [(by noncomm_ring : u * (x1 * x2 - y1 * y2) * v =
      u * (x1 - y1) * (x2 * v) + (u * y1) * (x2 - y2) * v), map_add, h1 u (x2 * v),
      h2 (u * y1) v, add_zero]

/-- Centrality of `T` equates `traceKernelRingCon T x y` with `x - y ∈ traceKernelSubmodule T`. -/
theorem traceKernelRingCon_iff_of_isCentral {T : R →ₗ[A] A} (hT : IsCentralTraceForm T)
    (x y : R) : traceKernelRingCon T x y ↔ x - y ∈ traceKernelSubmodule T :=
  ⟨fun h v => by simpa only [one_mul] using h 1 v,
   fun h u v => mul_mem_left_traceKernelSubmodule hT u h v⟩

/-- Universal trace-faithful quotient `A`-algebra `R / ker T` (Bellaïche–Chenevier Prop. 1.2.3). -/
@[expose] def TraceFaithfulQuotient (T : R →ₗ[A] A) : Type _ := (traceKernelRingCon T).Quotient

/-- Scoped ring structure on `TraceFaithfulQuotient T`. -/
scoped instance instRingTraceFaithfulQuotient (T : R →ₗ[A] A) : Ring (TraceFaithfulQuotient T) :=
  inferInstanceAs (Ring (traceKernelRingCon T).Quotient)

/-- Scoped `A`-algebra structure on `TraceFaithfulQuotient T`. -/
scoped instance instAlgebraTraceFaithfulQuotient (T : R →ₗ[A] A) :
    Algebra A (TraceFaithfulQuotient T) :=
  inferInstanceAs (Algebra A (traceKernelRingCon T).Quotient)

/-- Canonical surjective `A`-algebra quotient map `R →ₐ[A] TraceFaithfulQuotient T`. -/
@[expose] def mkTraceFaithfulQuotient (T : R →ₗ[A] A) : R →ₐ[A] TraceFaithfulQuotient T :=
  { (traceKernelRingCon T).mk' with commutes' := fun _ => rfl }

/-- Surjectivity of `mkTraceFaithfulQuotient T`. -/
theorem mkTraceFaithfulQuotient_surjective (T : R →ₗ[A] A) :
    Function.Surjective (mkTraceFaithfulQuotient T) := (traceKernelRingCon T).mk'_surjective

/-- Under `IsCentralTraceForm T`, `mkTraceFaithfulQuotient T x = 0 ↔ x ∈ traceKernelSubmodule T`. -/
theorem mkTraceFaithfulQuotient_eq_zero_iff {T : R →ₗ[A] A} (hT : IsCentralTraceForm T) (x : R) :
    mkTraceFaithfulQuotient T x = 0 ↔ x ∈ traceKernelSubmodule T :=
  (Quotient.eq (r := (traceKernelRingCon T).toSetoid)).trans
    ((traceKernelRingCon_iff_of_isCentral hT x 0).trans (by rw [sub_zero]))

/-- Descended `A`-linear trace form on `TraceFaithfulQuotient T`. -/
@[expose] def quotientTraceForm (T : R →ₗ[A] A) : TraceFaithfulQuotient T →ₗ[A] A where
  toFun := Quotient.lift (s := (traceKernelRingCon T).toSetoid) T fun x y hxy => by
    simpa only [one_mul, mul_one, map_sub, sub_eq_zero] using hxy 1 1
  map_add' q1 q2 := Quotient.inductionOn₂ q1 q2 fun x y => map_add T x y
  map_smul' a q := Quotient.inductionOn q fun x => map_smul T a x

@[scoped simp] theorem quotientTraceForm_mk (T : R →ₗ[A] A) (x : R) :
    quotientTraceForm T (mkTraceFaithfulQuotient T x) = T x := rfl

/-- Centrality of `quotientTraceForm T` inherited from `IsCentralTraceForm T`. -/
theorem isCentralTraceForm_quotientTraceForm {T : R →ₗ[A] A} (hT : IsCentralTraceForm T) :
    IsCentralTraceForm (quotientTraceForm T) :=
  fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun x y => hT x y

/-- Unconditional faithfulness of `quotientTraceForm T` for any central trace form `T`. -/
theorem isFaithfulTraceForm_quotientTraceForm {T : R →ₗ[A] A} (hT : IsCentralTraceForm T) :
    IsFaithfulTraceForm (quotientTraceForm T) :=
  fun q => Quotient.inductionOn q fun x hq =>
    (mkTraceFaithfulQuotient_eq_zero_iff hT x).mpr fun y => hq (mkTraceFaithfulQuotient T y)

/-- Universal `A`-algebra descent of any `f : R →ₐ[A] B` annihilating `traceKernelSubmodule T`. -/
@[expose] def liftTraceFaithfulQuotient {T : R →ₗ[A] A} (hT : IsCentralTraceForm T) (f : R →ₐ[A] B)
    (hf : ∀ x ∈ traceKernelSubmodule T, f x = 0) : TraceFaithfulQuotient T →ₐ[A] B :=
  { RingCon.lift (traceKernelRingCon T) f.toRingHom (fun x y hxy => by
      change f x = f y
      rw [← sub_eq_zero, ← map_sub]
      exact hf (x - y) ((traceKernelRingCon_iff_of_isCentral hT x y).mp hxy)) with
    commutes' := fun a => f.commutes a }

@[scoped simp] theorem liftTraceFaithfulQuotient_mk {T : R →ₗ[A] A} (hT : IsCentralTraceForm T)
    (f : R →ₐ[A] B) (hf : ∀ x ∈ traceKernelSubmodule T, f x = 0) (x : R) :
    liftTraceFaithfulQuotient hT f hf (mkTraceFaithfulQuotient T x) = f x := rfl

/-- Uniqueness of the `A`-algebra factorization through `TraceFaithfulQuotient T`. -/
theorem eq_liftTraceFaithfulQuotient {T : R →ₗ[A] A} (hT : IsCentralTraceForm T) (f : R →ₐ[A] B)
    (hf : ∀ x ∈ traceKernelSubmodule T, f x = 0) (g : TraceFaithfulQuotient T →ₐ[A] B)
    (hg : ∀ x : R, g (mkTraceFaithfulQuotient T x) = f x) : g = liftTraceFaithfulQuotient hT f hf :=
  AlgHom.ext fun q => Quotient.inductionOn q hg

/-- Surjective trace-compatible `A`-algebra homs into faithful-trace algebras kill `ker T`. -/
theorem apply_eq_zero_of_mem_traceKernelSubmodule {T : R →ₗ[A] A} {TB : B →ₗ[A] A}
    (hTB : IsFaithfulTraceForm TB) {f : R →ₐ[A] B} (hsurj : Function.Surjective f)
    (hcomp : ∀ r : R, TB (f r) = T r) {x : R} (hx : x ∈ traceKernelSubmodule T) : f x = 0 := by
  refine hTB (f x) fun b => ?_
  rcases hsurj b with ⟨y, rfl⟩
  rw [← map_mul, hcomp (x * y)]
  exact hx y

/-- Canonical `A`-algebra isomorphism `TraceFaithfulQuotient T ≃ₐ[A] B` for surjective `f`. -/
@[expose]
noncomputable def traceFaithfulQuotientAlgEquiv {T : R →ₗ[A] A} (hT : IsCentralTraceForm T)
    {TB : B →ₗ[A] A} (hTB : IsFaithfulTraceForm TB) (f : R →ₐ[A] B)
    (hsurj : Function.Surjective f) (hcomp : ∀ r : R, TB (f r) = T r) :
    TraceFaithfulQuotient T ≃ₐ[A] B :=
  AlgEquiv.ofBijective
    (liftTraceFaithfulQuotient hT f fun _ hx =>
      apply_eq_zero_of_mem_traceKernelSubmodule hTB hsurj hcomp hx)
    ⟨fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun x y hq => by
      change f x = f y at hq
      rw [← sub_eq_zero, ← map_sub] at hq
      change mkTraceFaithfulQuotient T x = mkTraceFaithfulQuotient T y
      rw [← sub_eq_zero, ← map_sub, mkTraceFaithfulQuotient_eq_zero_iff hT]
      intro z
      rw [← hcomp ((x - y) * z), map_mul, hq, zero_mul, map_zero],
     fun b => by
      rcases hsurj b with ⟨x, rfl⟩
      exact ⟨mkTraceFaithfulQuotient T x, rfl⟩⟩

@[scoped simp] theorem traceFaithfulQuotientAlgEquiv_mk {T : R →ₗ[A] A} (hT : IsCentralTraceForm T)
    {TB : B →ₗ[A] A} (hTB : IsFaithfulTraceForm TB) (f : R →ₐ[A] B)
    (hsurj : Function.Surjective f) (hcomp : ∀ r : R, TB (f r) = T r) (x : R) :
    traceFaithfulQuotientAlgEquiv hT hTB f hsurj hcomp (mkTraceFaithfulQuotient T x) = f x := rfl

private def pPair (P : PeirceSplitting A E ι) (i j : ι) (x : E) : A :=
  P.diagCoord i (P.idem i * x * P.idem j * x * P.idem i)

private def pTrip (P : PeirceSplitting A E ι) (i j k : ι) (x : E) : A :=
  P.diagCoord i (P.idem i * x * P.idem j * x * P.idem k * x * P.idem i)

private theorem mul_peirceCorner_opp_eq [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i j : ι) (x : E) :
    (P.idem i * x * P.idem j) * (P.idem j * x * P.idem i) =
      algebraMap A E (pPair P i j x) * P.idem i := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hcol : (P.idem i * x * P.idem j) * (P.idem j * x * P.idem i) =
      P.idem i * (x * P.idem j * x) * P.idem i := by
    calc
      (P.idem i * x * P.idem j) * (P.idem j * x * P.idem i) =
          P.idem i * x * (P.idem j * P.idem j) * x * P.idem i := by simp only [mul_assoc]
      _ = P.idem i * (x * P.idem j * x) * P.idem i := by
        rw [he.mul_self j]
        simp only [mul_assoc]
  rw [pPair, hcol, hP.idem_mul_idem_eq i (x * P.idem j * x),
    ← hP.diagCoord_idem_mul_idem i (x * P.idem j * x)]
  simp only [mul_assoc]

private theorem diagCoord_peircePair_symm [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P))
    (i j : ι) (x : E) : pPair P i j x = pPair P j i x := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hpair : ∀ a b : ι, P.idem a * x * P.idem b * x * P.idem a =
      (P.idem a * x * P.idem b) * (P.idem b * x * P.idem a) := fun a b => by
    calc
      P.idem a * x * P.idem b * x * P.idem a =
          P.idem a * x * (P.idem b * P.idem b) * x * P.idem a := by rw [he.mul_self b]
      _ = _ := by simp only [mul_assoc]
  rw [pPair, pPair, hpair i j, hpair j i]
  exact diagCoord_mul_symm hP hT
    (peirceProjLinearMap_mem_corner he i j x) (peirceProjLinearMap_mem_corner he j i x)

private theorem algebraMap_idem_mul_self {e : E} (he : e * e = e) (r s : A) :
    (algebraMap A E r * e) * (algebraMap A E s * e) = algebraMap A E (r * s) * e := by
  rw [mul_assoc (algebraMap A E r) e, ← mul_assoc e (algebraMap A E s) e,
    ← Algebra.commutes s e, mul_assoc (algebraMap A E s) e e, he, ← mul_assoc, ← map_mul]

private theorem algebraMap_idem_corner_left [Fintype ι] {e : ι → E}
    (he : IsCompleteOrthogonalIdempotents e) (a b : ι) (r : A) (x : E) :
    (algebraMap A E r * e a) * (e a * x * e b) = algebraMap A E r * (e a * x * e b) := by
  rw [mul_assoc (algebraMap A E r) (e a), ← mul_assoc (e a) (e a * x), ← mul_assoc (e a) (e a),
    he.mul_self a]

private theorem algebraMap_idem_corner_right [Fintype ι] {e : ι → E}
    (he : IsCompleteOrthogonalIdempotents e) (a b : ι) (r : A) (x : E) :
    (e a * x * e b) * (algebraMap A E r * e b) = algebraMap A E r * (e a * x * e b) := by
  rw [← mul_assoc (e a * x * e b) (algebraMap A E r), ← Algebra.commutes r (e a * x * e b),
    mul_assoc (algebraMap A E r), mul_assoc (e a * x) (e b) (e b), he.mul_self b]

private theorem peirce_proj_smul {e : ι → E} (i j : ι) (c : A) (y : E) :
    e i * (algebraMap A E c * y) * e j = algebraMap A E c * (e i * y * e j) := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Rank-`2` (`Fin 2`) Peirce determinant `d_0(x) d_1(x) - d_0(e_0 x e_1 x e_0)`. -/
@[expose] def peirceDetTwo (P : PeirceSplitting A E (Fin 2)) (x : E) : A :=
  P.diagCoord 0 x * P.diagCoord 1 x - P.diagCoord 0 (P.idem 0 * x * P.idem 1 * x * P.idem 0)

/-- Characteristic-free degree-`2` Cayley–Hamilton identity under `Fin 2` Peirce structure. -/
theorem peirce_finTwo_cayley_hamilton {P : PeirceSplitting A E (Fin 2)}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P)) (x : E) :
    x ^ 2 - algebraMap A E (peirceSumTrace P x) * x + algebraMap A E (peirceDetTwo P x) = 0 := by
  have he := hP.isCompleteOrthogonalIdempotents
  have htr : peirceSumTrace P x = P.diagCoord 0 x + P.diagCoord 1 x := by
    rw [peirceSumTrace_apply, Fin.sum_univ_two]
  let q : E := x ^ 2 - algebraMap A E (peirceSumTrace P x) * x + algebraMap A E (peirceDetTwo P x)
  have hexp : ∀ i j : Fin 2, P.idem i * q * P.idem j =
      ((P.idem i * x * P.idem 0) * (P.idem 0 * x * P.idem j) +
        (P.idem i * x * P.idem 1) * (P.idem 1 * x * P.idem j)) -
        algebraMap A E (peirceSumTrace P x) * (P.idem i * x * P.idem j) +
        algebraMap A E (peirceDetTwo P x) * (P.idem i * P.idem j) := fun i j => by
    dsimp only [q]
    rw [(by noncomm_ring : P.idem i * (x ^ 2 - algebraMap A E (peirceSumTrace P x) * x +
        algebraMap A E (peirceDetTwo P x)) * P.idem j = P.idem i * (x ^ 2) * P.idem j -
        P.idem i * (algebraMap A E (peirceSumTrace P x) * x) * P.idem j +
        P.idem i * algebraMap A E (peirceDetTwo P x) * P.idem j),
      sq, peirce_mul_expand he i j x x, Fin.sum_univ_two, peirce_proj_smul,
      ← Algebra.commutes (peirceDetTwo P x) (P.idem i),
      mul_assoc (algebraMap A E (peirceDetTwo P x))]
  refine eq_zero_of_peirceProj_eq_zero he
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · rw [hexp 0 0, htr, peirceDetTwo, hP.idem_mul_idem_eq 0 x, mul_peirceCorner_opp_eq hP 0 1 x,
      pPair, algebraMap_idem_mul_self (he.mul_self 0), he.mul_self 0]
    simp only [← mul_assoc, ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
    rw [← zero_mul (P.idem 0), ← map_zero (algebraMap A E)]
    congr 2
    ring
  · rw [hexp 0 1, htr, hP.idem_mul_idem_eq 0 x, hP.idem_mul_idem_eq 1 x,
      algebraMap_idem_corner_left he 0 1, algebraMap_idem_corner_right he 0 1,
      he.mul_eq_zero_of_ne Fin.zero_ne_one, mul_zero, add_zero, map_add]
    noncomm_ring
  · rw [hexp 1 0, htr, hP.idem_mul_idem_eq 0 x, hP.idem_mul_idem_eq 1 x,
      algebraMap_idem_corner_left he 1 0, algebraMap_idem_corner_right he 1 0,
      he.mul_eq_zero_of_ne Fin.zero_ne_one.symm, mul_zero, add_zero, map_add]
    noncomm_ring
  · rw [hexp 1 1, htr, peirceDetTwo, mul_peirceCorner_opp_eq hP 1 0 x,
      diagCoord_peircePair_symm hP hT 1 0 x, pPair, hP.idem_mul_idem_eq 1 x,
      algebraMap_idem_mul_self (he.mul_self 1), he.mul_self 1]
    simp only [← mul_assoc, ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
    rw [← zero_mul (P.idem 1), ← map_zero (algebraMap A E)]
    congr 2
    ring

/-- Rank-`3` (`Fin 3`, Picard rank) quadratic trace-minor invariant `s_2(x)`. -/
@[expose] def peirceSecondInvThree (P : PeirceSplitting A E (Fin 3)) (x : E) : A :=
  P.diagCoord 0 x * P.diagCoord 1 x + P.diagCoord 0 x * P.diagCoord 2 x +
    P.diagCoord 1 x * P.diagCoord 2 x -
    P.diagCoord 0 (P.idem 0 * x * P.idem 1 * x * P.idem 0) -
    P.diagCoord 0 (P.idem 0 * x * P.idem 2 * x * P.idem 0) -
    P.diagCoord 1 (P.idem 1 * x * P.idem 2 * x * P.idem 1)

/-- Rank-`3` (`Fin 3`, Picard rank) Peirce determinant `det_P(x)`. -/
@[expose] def peirceDetThree (P : PeirceSplitting A E (Fin 3)) (x : E) : A :=
  P.diagCoord 0 x * P.diagCoord 1 x * P.diagCoord 2 x -
    P.diagCoord 0 x * P.diagCoord 1 (P.idem 1 * x * P.idem 2 * x * P.idem 1) -
    P.diagCoord 1 x * P.diagCoord 0 (P.idem 0 * x * P.idem 2 * x * P.idem 0) -
    P.diagCoord 2 x * P.diagCoord 0 (P.idem 0 * x * P.idem 1 * x * P.idem 0) +
    P.diagCoord 0 (P.idem 0 * x * P.idem 1 * x * P.idem 2 * x * P.idem 0) +
    P.diagCoord 0 (P.idem 0 * x * P.idem 2 * x * P.idem 1 * x * P.idem 0)

private theorem diagCoord_peirceTriple_cycle [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P))
    (i j k : ι) (x : E) : pTrip P i j k x = pTrip P j k i x := by
  have he := hP.isCompleteOrthogonalIdempotents
  have h1 : ∀ a b c : ι, P.idem a * x * P.idem b * x * P.idem c * x * P.idem a =
      peirceProjLinearMap A P.idem a b x *
        (peirceProjLinearMap A P.idem b c x * peirceProjLinearMap A P.idem c a x) := fun a b c => by
    simp only [peirceProjLinearMap_apply]
    calc
      P.idem a * x * P.idem b * x * P.idem c * x * P.idem a =
          P.idem a * x * (P.idem b * P.idem b) * x * (P.idem c * P.idem c) * x * P.idem a := by
        rw [he.mul_self b, he.mul_self c]
      _ = _ := by simp only [mul_assoc]
  rw [pTrip, pTrip, h1 i j k, h1 j k i, ← mul_assoc (peirceProjLinearMap A P.idem j k x)]
  exact diagCoord_mul_symm hP hT (peirceProjLinearMap_mem_corner he i j x)
    (peirceCornerMulBilin A P.idem j k i ⟨_, peirceProjLinearMap_mem_corner he j k x⟩
      ⟨_, peirceProjLinearMap_mem_corner he k i x⟩).2

private theorem peirce_sq_diag_three [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i j k : ι) (x : E)
    (hsumE : ∀ f : ι → E, (∑ m : ι, f m) = f i + f j + f k) :
    P.idem i * (x ^ 2) * P.idem i =
      algebraMap A E (P.diagCoord i x ^ 2 + pPair P i j x + pPair P i k x) * P.idem i := by
  have he := hP.isCompleteOrthogonalIdempotents
  rw [sq, peirce_mul_expand he i i x x, hsumE, hP.idem_mul_idem_eq i x,
    mul_peirceCorner_opp_eq hP i j x, mul_peirceCorner_opp_eq hP i k x,
    algebraMap_idem_mul_self (he.mul_self i), ← sq, map_add, map_add]
  noncomm_ring

private theorem peirce_sq_offDiag_three [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i j k : ι) (x : E)
    (hsumE : ∀ f : ι → E, (∑ m : ι, f m) = f i + f j + f k) :
    P.idem i * (x ^ 2) * P.idem j =
      algebraMap A E (P.diagCoord i x + P.diagCoord j x) * (P.idem i * x * P.idem j) +
        (P.idem i * x * P.idem k) * (P.idem k * x * P.idem j) := by
  have he := hP.isCompleteOrthogonalIdempotents
  rw [sq, peirce_mul_expand he i j x x, hsumE, hP.idem_mul_idem_eq i x, hP.idem_mul_idem_eq j x,
    algebraMap_idem_corner_left he i j, algebraMap_idem_corner_right he i j, map_add]
  noncomm_ring

private theorem peirce_cubic_diag_zero [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (i j k : ι) (x : E)
    (hsumE : ∀ f : ι → E, (∑ m : ι, f m) = f i + f j + f k) {s1 s2 s3 : A}
    (hs1 : s1 = P.diagCoord i x + P.diagCoord j x + P.diagCoord k x)
    (hs2 : s2 = P.diagCoord i x * P.diagCoord j x + P.diagCoord i x * P.diagCoord k x +
      P.diagCoord j x * P.diagCoord k x - pPair P i j x - pPair P i k x - pPair P j k x)
    (hs3 : s3 = P.diagCoord i x * P.diagCoord j x * P.diagCoord k x -
      P.diagCoord i x * pPair P j k x - P.diagCoord j x * pPair P i k x -
      P.diagCoord k x * pPair P i j x + pTrip P i j k x + pTrip P i k j x) :
    P.idem i * (x ^ 3 - algebraMap A E s1 * x ^ 2 +
        algebraMap A E s2 * x - algebraMap A E s3) * P.idem i = 0 := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hmul_alg : ∀ (r : A) (u v : E), u * (algebraMap A E r * v) = algebraMap A E r * (u * v) :=
    fun r u v => by rw [← mul_assoc, ← Algebra.commutes r u, mul_assoc]
  have htrip : ∀ b c : ι,
      (P.idem i * x * P.idem b) * ((P.idem b * x * P.idem c) * (P.idem c * x * P.idem i)) =
        algebraMap A E (pTrip P i b c x) * P.idem i := fun b c => by
    have hcol : (P.idem i * x * P.idem b) *
        ((P.idem b * x * P.idem c) * (P.idem c * x * P.idem i)) =
        P.idem i * (x * P.idem b * x * P.idem c * x) * P.idem i := by
      calc
        (P.idem i * x * P.idem b) * ((P.idem b * x * P.idem c) * (P.idem c * x * P.idem i)) =
            P.idem i * x * (P.idem b * P.idem b) * x * (P.idem c * P.idem c) * x * P.idem i := by
          simp only [mul_assoc]
        _ = _ := by
          rw [he.mul_self b, he.mul_self c]
          simp only [mul_assoc]
    rw [pTrip, hcol, hP.idem_mul_idem_eq i (x * P.idem b * x * P.idem c * x),
      ← hP.diagCoord_idem_mul_idem i (x * P.idem b * x * P.idem c * x)]
    simp only [mul_assoc]
  rw [(by noncomm_ring : P.idem i * (x ^ 3 - algebraMap A E s1 * x ^ 2 +
        algebraMap A E s2 * x - algebraMap A E s3) * P.idem i =
      P.idem i * (x ^ 3) * P.idem i - P.idem i * (algebraMap A E s1 * x ^ 2) * P.idem i +
        P.idem i * (algebraMap A E s2 * x) * P.idem i - P.idem i * algebraMap A E s3 * P.idem i),
    peirce_proj_smul, peirce_proj_smul, ← Algebra.commutes s3 (P.idem i),
    mul_assoc (algebraMap A E s3), he.mul_self i, (by noncomm_ring : x ^ 3 = x * x ^ 2),
    peirce_mul_expand he i i x (x ^ 2), hsumE, peirce_sq_diag_three hP i j k x hsumE,
    peirce_sq_offDiag_three hP j i k x fun f => (hsumE f).trans (by abel),
    peirce_sq_offDiag_three hP k i j x fun f => (hsumE f).trans (by abel),
    hP.idem_mul_idem_eq i x, mul_add, mul_add, algebraMap_idem_mul_self (he.mul_self i),
    hmul_alg, hmul_alg, mul_peirceCorner_opp_eq hP i j x, mul_peirceCorner_opp_eq hP i k x,
    htrip j k, htrip k j]
  simp only [← mul_assoc, ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
  rw [← zero_mul (P.idem i), ← map_zero (algebraMap A E)]
  congr 2
  rw [hs1, hs2, hs3]
  ring

private theorem peirce_cubic_offDiag_zero [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P))
    (i j k : ι) (hij : i ≠ j) (x : E)
    (hsumE : ∀ f : ι → E, (∑ m : ι, f m) = f i + f j + f k) {s1 s2 : A} (s3 : A)
    (hs1 : s1 = P.diagCoord i x + P.diagCoord j x + P.diagCoord k x)
    (hs2 : s2 = P.diagCoord i x * P.diagCoord j x + P.diagCoord i x * P.diagCoord k x +
      P.diagCoord j x * P.diagCoord k x - pPair P i j x - pPair P i k x - pPair P j k x) :
    P.idem i * (x ^ 3 - algebraMap A E s1 * x ^ 2 +
        algebraMap A E s2 * x - algebraMap A E s3) * P.idem j = 0 := by
  let d (a : ι) : A := P.diagCoord a x
  let u1 : E := P.idem i * x * P.idem j
  let u2 : E := (P.idem i * x * P.idem k) * (P.idem k * x * P.idem j)
  have he := hP.isCompleteOrthogonalIdempotents
  have hmul_alg : ∀ (r : A) (u v : E), u * (algebraMap A E r * v) = algebraMap A E r * (u * v) :=
    fun r u v => by rw [← mul_assoc, ← Algebra.commutes r u, mul_assoc]
  have hleft_prod : ∀ r : A,
      (algebraMap A E r * P.idem i) * ((P.idem i * x * P.idem k) * (P.idem k * x * P.idem j)) =
        algebraMap A E r * ((P.idem i * x * P.idem k) * (P.idem k * x * P.idem j)) := fun r => by
    rw [← mul_assoc (algebraMap A E r * P.idem i), algebraMap_idem_corner_left he i k r x,
      mul_assoc]
  have hsq_jj : P.idem j * (x ^ 2) * P.idem j =
      algebraMap A E (d j ^ 2 + pPair P i j x + pPair P j k x) * P.idem j := by
    dsimp only [d]
    rw [← diagCoord_peircePair_symm hP hT j i x]
    exact peirce_sq_diag_three hP j i k x fun f => (hsumE f).trans (by abel)
  have hcub : P.idem i * (x ^ 3) * P.idem j =
      algebraMap A E ((d i + d j) * d i + (d j ^ 2 + pPair P i j x + pPair P j k x) +
        pPair P i k x) * u1 + algebraMap A E (d i + (d k + d j)) * u2 := by
    dsimp only [d, u1, u2]
    rw [(by noncomm_ring : x ^ 3 = x * x ^ 2), peirce_mul_expand he i j x (x ^ 2), hsumE,
      hP.idem_mul_idem_eq i x, peirce_sq_offDiag_three hP i j k x hsumE, hsq_jj,
      peirce_sq_offDiag_three hP k j i x fun f => (hsumE f).trans (by abel),
      mul_add, mul_add, algebraMap_idem_corner_right he i j, hmul_alg, hmul_alg,
      algebraMap_idem_corner_left he i j, hleft_prod,
      ← mul_assoc (P.idem i * x * P.idem k) (P.idem k * x * P.idem i),
      mul_peirceCorner_opp_eq hP i k x, algebraMap_idem_corner_left he i j,
      ← mul_assoc (algebraMap A E (P.diagCoord i x + P.diagCoord j x)), ← map_mul (algebraMap A E)]
    dsimp only [d]
    simp only [map_add]
    noncomm_ring
  have hval : P.idem i * (x ^ 3 - algebraMap A E s1 * x ^ 2 +
        algebraMap A E s2 * x - algebraMap A E s3) * P.idem j =
      algebraMap A E ((d i + d j) * d i + (d j ^ 2 + pPair P i j x + pPair P j k x) +
        pPair P i k x - s1 * (d i + d j) + s2) * u1 +
      algebraMap A E (d i + (d k + d j) - s1) * u2 := by
    rw [(by noncomm_ring : P.idem i * (x ^ 3 - algebraMap A E s1 * x ^ 2 +
          algebraMap A E s2 * x - algebraMap A E s3) * P.idem j =
        P.idem i * (x ^ 3) * P.idem j - P.idem i * (algebraMap A E s1 * x ^ 2) * P.idem j +
          P.idem i * (algebraMap A E s2 * x) * P.idem j -
          P.idem i * algebraMap A E s3 * P.idem j),
      peirce_proj_smul, peirce_proj_smul, ← Algebra.commutes s3 (P.idem i),
      mul_assoc (algebraMap A E s3), he.mul_eq_zero_of_ne hij, mul_zero, sub_zero, hcub,
      peirce_sq_offDiag_three hP i j k x hsumE, mul_add (algebraMap A E s1),
      ← mul_assoc (algebraMap A E s1), ← map_mul (algebraMap A E)]
    dsimp only [d, u1, u2]
    simp only [map_sub, map_add]
    noncomm_ring
  have hc1 : (d i + d j) * d i + (d j ^ 2 + pPair P i j x + pPair P j k x) + pPair P i k x -
      s1 * (d i + d j) + s2 = 0 := by
    dsimp only [d]
    rw [hs1, hs2]
    ring
  have hc2 : d i + (d k + d j) - s1 = 0 := by
    dsimp only [d]
    rw [hs1]
    ring
  rw [hval, hc1, hc2, map_zero, zero_mul, zero_mul, add_zero]

private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun ⟨i, hi⟩ => by
  rcases i with _ | _ | _ | n
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- Characteristic-free degree-`3` (Picard rank) Cayley–Hamilton identity over any `CommRing A`. -/
theorem peirce_finThree_cayley_hamilton {P : PeirceSplitting A E (Fin 3)}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P)) (x : E) :
    x ^ 3 - algebraMap A E (peirceSumTrace P x) * x ^ 2 +
      algebraMap A E (peirceSecondInvThree P x) * x -
      algebraMap A E (peirceDetThree P x) = 0 := by
  have he := hP.isCompleteOrthogonalIdempotents
  have htr : peirceSumTrace P x = P.diagCoord 0 x + P.diagCoord 1 x + P.diagCoord 2 x := by
    rw [peirceSumTrace_apply, Fin.sum_univ_three]
  have hd10 := diagCoord_peircePair_symm hP hT 1 0 x
  have hd20 := diagCoord_peircePair_symm hP hT 2 0 x
  have hd21 := diagCoord_peircePair_symm hP hT 2 1 x
  have ht120 := diagCoord_peirceTriple_cycle hP hT 0 1 2 x
  have ht201 := diagCoord_peirceTriple_cycle hP hT 1 2 0 x
  have ht102 := diagCoord_peirceTriple_cycle hP hT 2 1 0 x
  have ht210 := diagCoord_peirceTriple_cycle hP hT 0 2 1 x
  have hs2_eq : peirceSecondInvThree P x = P.diagCoord 0 x * P.diagCoord 1 x +
      P.diagCoord 0 x * P.diagCoord 2 x + P.diagCoord 1 x * P.diagCoord 2 x -
      pPair P 0 1 x - pPair P 0 2 x - pPair P 1 2 x := rfl
  have hs3_eq : peirceDetThree P x = P.diagCoord 0 x * P.diagCoord 1 x * P.diagCoord 2 x -
      P.diagCoord 0 x * pPair P 1 2 x - P.diagCoord 1 x * pPair P 0 2 x -
      P.diagCoord 2 x * pPair P 0 1 x + pTrip P 0 1 2 x + pTrip P 0 2 1 x := rfl
  refine eq_zero_of_peirceProj_eq_zero he (forall_fin_three
    (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_) (forall_fin_three ?_ ?_ ?_))
  · exact peirce_cubic_diag_zero hP 0 1 2 x Fin.sum_univ_three htr hs2_eq hs3_eq
  · exact peirce_cubic_offDiag_zero hP hT 0 1 2 (by simp) x Fin.sum_univ_three _ htr hs2_eq
  · refine peirce_cubic_offDiag_zero hP hT 0 2 1 (by simp) x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) _ (htr.trans (by ring)) ?_
    rw [hs2_eq, hd21]
    ring
  · refine peirce_cubic_offDiag_zero hP hT 1 0 2 (by simp) x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) _ (htr.trans (by ring)) ?_
    rw [hs2_eq, hd10]
    ring
  · refine peirce_cubic_diag_zero hP 1 2 0 x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) (htr.trans (by ring)) ?_ ?_
    · rw [hs2_eq, hd10, hd20]
      ring
    · rw [hs3_eq, hd10, hd20, ← ht120, ← ht102, ← ht210]
      ring
  · refine peirce_cubic_offDiag_zero hP hT 1 2 0 (by simp) x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) _ (htr.trans (by ring)) ?_
    rw [hs2_eq, hd10, hd20]
    ring
  · refine peirce_cubic_offDiag_zero hP hT 2 0 1 (by simp) x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) _ (htr.trans (by ring)) ?_
    rw [hs2_eq, hd20, hd21]
    ring
  · refine peirce_cubic_offDiag_zero hP hT 2 1 0 (by simp) x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) _ (htr.trans (by ring)) ?_
    rw [hs2_eq, hd20, hd21, hd10]
    ring
  · refine peirce_cubic_diag_zero hP 2 0 1 x
      (fun f => (Fin.sum_univ_three f).trans (by abel)) (htr.trans (by ring)) ?_ ?_
    · rw [hs2_eq, hd20, hd21]
      ring
    · rw [hs3_eq, hd20, hd21, ← ht201, ← ht120, ← ht210]
      ring

/-- Newton's quadratic trace identity `2 * s_2(x) = T(x) ^ 2 - T(x ^ 2)` in rank `3`. -/
theorem two_mul_peirceSecondInvThree {P : PeirceSplitting A E (Fin 3)}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P)) (x : E) :
    2 * peirceSecondInvThree P x = (peirceSumTrace P x) ^ 2 - peirceSumTrace P (x ^ 2) := by
  have hdiag : ∀ (i j k : Fin 3), (∀ f : Fin 3 → E, (∑ m : Fin 3, f m) = f i + f j + f k) →
      P.diagCoord i (x ^ 2) = P.diagCoord i x ^ 2 + pPair P i j x + pPair P i k x :=
    fun i j k hsum => by
      rw [← hP.diagCoord_idem_mul_idem i (x ^ 2), peirce_sq_diag_three hP i j k x hsum,
        ← Algebra.smul_def, map_smul, hP.diagCoord_idem i, smul_eq_mul, mul_one]
  have hs2_eq : peirceSecondInvThree P x = P.diagCoord 0 x * P.diagCoord 1 x +
      P.diagCoord 0 x * P.diagCoord 2 x + P.diagCoord 1 x * P.diagCoord 2 x -
      pPair P 0 1 x - pPair P 0 2 x - pPair P 1 2 x := rfl
  rw [peirceSumTrace_apply, peirceSumTrace_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    hdiag 0 1 2 Fin.sum_univ_three,
    hdiag 1 0 2 (fun f => (Fin.sum_univ_three f).trans (by abel)),
    hdiag 2 0 1 (fun f => (Fin.sum_univ_three f).trans (by abel)),
    diagCoord_peircePair_symm hP hT 1 0 x, diagCoord_peircePair_symm hP hT 2 0 x,
    diagCoord_peircePair_symm hP hT 2 1 x, hs2_eq]
  ring

/-- Newton's cubic trace identity `6 * det_P(x) = T(x)^3 - 3 T(x) T(x^2) + 2 T(x^3)` in rank `3`. -/
theorem six_mul_peirceDetThree {P : PeirceSplitting A E (Fin 3)}
    (hP : IsScalarPeirceDecomposition P) (hT : IsCentralTraceForm (peirceSumTrace P)) (x : E) :
    6 * peirceDetThree P x = (peirceSumTrace P x) ^ 3 -
      3 * peirceSumTrace P x * peirceSumTrace P (x ^ 2) + 2 * peirceSumTrace P (x ^ 3) := by
  have hch := congr_arg (peirceSumTrace P) (peirce_finThree_cayley_hamilton hP hT x)
  rw [map_sub, map_add, map_sub, map_zero, ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, peirceSumTrace_algebraMap hP,
    Fintype.card_fin, Nat.cast_ofNat] at hch
  linear_combination -2 * hch + peirceSumTrace P x * two_mul_peirceSecondInvThree hP hT x
end UniversalTraceQuotientAndCayleyHamilton

section NilpotentIdempotentLiftingAndResidualSplitting
variable {R S : Type*} [Ring R] [Ring S]
/-- Newton–Peirce cubic idempotent-lifting polynomial `3 * e ^ 2 - 2 * e ^ 3`. -/
@[expose] def newtonIdemLift (e : R) : R := 3 * e ^ 2 - 2 * e ^ 3

/-- Exact congruence identity `newtonIdemLift e - e = (1 - 2 * e) * (e ^ 2 - e)`. -/
theorem newtonIdemLift_sub_self (e : R) : newtonIdemLift e - e = (1 - 2 * e) * (e ^ 2 - e) := by
  rw [newtonIdemLift]
  noncomm_ring

/-- Quadratic error `(newtonIdemLift e)^2 - newtonIdemLift e = (4 e^2 - 4 e - 3)(e^2 - e)^2`. -/
theorem newtonIdemLift_sq_sub_self (e : R) :
    (newtonIdemLift e) ^ 2 - newtonIdemLift e = (4 * e ^ 2 - 4 * e - 3) * (e ^ 2 - e) ^ 2 := by
  rw [newtonIdemLift]
  noncomm_ring

/-- Single-step square-zero idempotent lifting from `(e ^ 2 - e) ^ 2 = 0`. -/
theorem newtonIdemLift_idem_of_sq_eq_zero {e : R} (hz : (e ^ 2 - e) ^ 2 = 0) :
    (newtonIdemLift e) ^ 2 = newtonIdemLift e := by
  rw [← sub_eq_zero, newtonIdemLift_sq_sub_self, hz, mul_zero]

/-- Ring homomorphisms commute with `newtonIdemLift`. -/
theorem map_newtonIdemLift (f : R →+* S) (e : R) : f (newtonIdemLift e) = newtonIdemLift (f e) := by
  simp only [newtonIdemLift, map_sub, map_mul, map_pow, map_ofNat]

/-- Iterated Newton–Peirce idempotent lift `e ↦ newtonIdemLift^[k](e)`. -/
@[expose] def iteratedNewtonIdemLift : ℕ → R → R
  | 0, e => e
  | k + 1, e => newtonIdemLift (iteratedNewtonIdemLift k e)

@[scoped simp] theorem iteratedNewtonIdemLift_zero (e : R) : iteratedNewtonIdemLift 0 e = e := rfl

@[scoped simp] theorem iteratedNewtonIdemLift_succ (k : ℕ) (e : R) :
    iteratedNewtonIdemLift (k + 1) e = newtonIdemLift (iteratedNewtonIdemLift k e) := rfl

/-- Iterated nilpotent idempotent lifting from `(e ^ 2 - e) ^ (2 ^ k) = 0`. -/
theorem iteratedNewtonIdemLift_idem_of_pow_two_pow_eq_zero (k : ℕ) {e : R}
    (hz : (e ^ 2 - e) ^ (2 ^ k) = 0) :
    (iteratedNewtonIdemLift k e) ^ 2 = iteratedNewtonIdemLift k e := by
  have hcomm_iter : ∀ (m : ℕ) (x : R), iteratedNewtonIdemLift m (newtonIdemLift x) =
      newtonIdemLift (iteratedNewtonIdemLift m x) := fun m x => by
    induction m with
    | zero => rfl
    | succ m ih => rw [iteratedNewtonIdemLift_succ, ih, iteratedNewtonIdemLift_succ]
  induction k generalizing e with
  | zero => rwa [pow_zero, pow_one, sub_eq_zero] at hz
  | succ k ih =>
    rw [iteratedNewtonIdemLift_succ, ← hcomm_iter]
    refine ih ?_
    have hcomm : Commute (4 * e ^ 2 - 4 * e - 3) ((e ^ 2 - e) ^ 2) := by
      change (4 * e ^ 2 - 4 * e - 3) * (e ^ 2 - e) ^ 2 = (e ^ 2 - e) ^ 2 * (4 * e ^ 2 - 4 * e - 3)
      noncomm_ring
    rw [newtonIdemLift_sq_sub_self, hcomm.mul_pow, ← pow_mul, ← pow_succ', hz, mul_zero]

/-- Residual congruence `f (iteratedNewtonIdemLift k e) = f e` when `f e * f e = f e`. -/
theorem map_iteratedNewtonIdemLift_of_idem (f : R →+* S) (k : ℕ) {e : R} (he : f e * f e = f e) :
    f (iteratedNewtonIdemLift k e) = f e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedNewtonIdemLift_succ, map_newtonIdemLift, ih, ← sub_eq_zero,
      newtonIdemLift_sub_self, sq, he, sub_self, mul_zero]

/-- Uniqueness of commuting (hence central) idempotent lifts across nilpotent differences. -/
theorem eq_of_idem_of_commute_of_pow_sub_eq_zero {e1 e2 : R} (he1 : e1 * e1 = e1)
    (he2 : e2 * e2 = e2) (hc : Commute e1 e2) {n : ℕ} (hpow : (e1 - e2) ^ n = 0) : e1 = e2 := by
  have hcube : (e1 - e2) ^ 3 = e1 - e2 := by
    have hc_eq : e2 * e1 = e1 * e2 := hc.eq.symm
    have h121 : e1 * e2 * e1 = e1 * e2 := by rw [mul_assoc, hc_eq, ← mul_assoc, he1]
    have h122 : e1 * e2 * e2 = e1 * e2 := by rw [mul_assoc, he2]
    rw [(by noncomm_ring : (e1 - e2) ^ 3 = e1 * e1 * e1 - (e1 * e1) * e2 - e1 * e2 * e1 +
        e1 * (e2 * e2) - e2 * (e1 * e1) + e2 * (e1 * e2) + (e2 * e2) * e1 - e2 * e2 * e2),
      he1, he1, he2, he2, hc_eq, h121, ← mul_assoc e2 e1 e2, hc_eq, h122]
    noncomm_ring
  have hodd : ∀ m : ℕ, (e1 - e2) ^ (2 * m + 1) = e1 - e2 := fun m => by
    induction m with
    | zero => rw [mul_zero, zero_add, pow_one]
    | succ m ih => rw [(by omega : 2 * (m + 1) + 1 = (2 * m + 1) + 2), pow_add, ih, ← pow_succ',
        hcube]
  rw [← sub_eq_zero, ← hodd n, (by omega : 2 * n + 1 = n + (n + 1)), pow_add, hpow, zero_mul]

/-- Preservation of orthogonality for commuting idempotent lifts whose product is nilpotent. -/
theorem mul_eq_zero_of_idem_of_commute_of_pow_eq_zero {e1 e2 : R} (he1 : e1 * e1 = e1)
    (he2 : e2 * e2 = e2) (hc : Commute e1 e2) {n : ℕ} (hn : n ≠ 0) (hpow : (e1 * e2) ^ n = 0) :
    e1 * e2 = 0 := by
  have hidem : (e1 * e2) * (e1 * e2) = e1 * e2 := by
    rw [mul_assoc e1 e2, ← mul_assoc e2 e1 e2, hc.eq.symm, mul_assoc e1 e2 e2, he2, ← mul_assoc,
      he1]
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
  have hpow_k : ∀ m : ℕ, (e1 * e2) ^ (m + 1) = e1 * e2 := fun m => by
    induction m with
    | zero => exact pow_one (e1 * e2)
    | succ m ih => rw [pow_succ, ih, hidem]
  rw [← hpow_k k, hpow]

/-- Peirce orthogonalization `(1 - e1) * e2 * (1 - e1)` (Bellaïche–Chenevier Lemma 1.4.3). -/
@[expose] def peirceOrthogonalize (e1 e2 : R) : R := (1 - e1) * e2 * (1 - e1)

/-- Residual preservation `f (peirceOrthogonalize e1 e2) = f e2` for orthogonal residual images. -/
theorem map_peirceOrthogonalize_eq (f : R →+* S) {e1 e2 : R} (h12 : f e1 * f e2 = 0)
    (h21 : f e2 * f e1 = 0) : f (peirceOrthogonalize e1 e2) = f e2 := by
  rw [peirceOrthogonalize, map_mul, map_mul, map_sub, map_one, sub_mul, one_mul, h12, sub_zero,
    mul_sub, mul_one, h21, sub_zero]

/-- Two-sided orthogonality of `iteratedNewtonIdemLift k (peirceOrthogonalize e1 e2)` to `e1`. -/
theorem orthogonal_iteratedNewtonIdemLift_peirceOrthogonalize {e1 : R} (he1 : e1 * e1 = e1)
    (e2 : R) (k : ℕ) : e1 * iteratedNewtonIdemLift k (peirceOrthogonalize e1 e2) = 0 ∧
      iteratedNewtonIdemLift k (peirceOrthogonalize e1 e2) * e1 = 0 := by
  induction k with
  | zero =>
    rw [iteratedNewtonIdemLift_zero, peirceOrthogonalize]
    have hl : e1 * (1 - e1) = 0 := by rw [mul_sub, mul_one, he1, sub_self]
    have hr : (1 - e1) * e1 = 0 := by rw [sub_mul, one_mul, he1, sub_self]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, hl, zero_mul, zero_mul],
      by rw [mul_assoc, hr, mul_zero]⟩
  | succ k ih =>
    rw [iteratedNewtonIdemLift_succ, newtonIdemLift]
    let u := iteratedNewtonIdemLift k (peirceOrthogonalize e1 e2)
    have hl : ∀ m : ℕ, e1 * u ^ (m + 1) = 0 := fun m => by
      rw [pow_succ', ← mul_assoc, ih.1, zero_mul]
    have hr : ∀ m : ℕ, u ^ (m + 1) * e1 = 0 := fun m => by
      rw [pow_succ, mul_assoc, ih.2, mul_zero]
    exact ⟨by rw [(by noncomm_ring : e1 * (3 * u ^ 2 - 2 * u ^ 3) =
        3 * (e1 * u ^ (1 + 1)) - 2 * (e1 * u ^ (2 + 1))), hl 1, hl 2, mul_zero, mul_zero, sub_self],
      by rw [(by noncomm_ring : (3 * u ^ 2 - 2 * u ^ 3) * e1 =
        3 * (u ^ (1 + 1) * e1) - 2 * (u ^ (2 + 1) * e1)), hr 1, hr 2, mul_zero, mul_zero, sub_self]⟩
end NilpotentIdempotentLiftingAndResidualSplitting

section IwahoriRankThreeProducersAndSharpness
private theorem single_diag_mul_single_diag {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (i k : ι) (M : Matrix ι ι A) :
    Matrix.single i i (1 : A) * M * Matrix.single k k (1 : A) = Matrix.single i k (M i k) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp only [and_true, true_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      by_cases hir : i = r
      · simp only [hir, ↓reduceIte, true_and]
      · simp only [hir, ↓reduceIte, false_and, ite_self]
    · exact fun m _ hmi => by
        simp only [show ¬(i = r ∧ i = m) from fun h => hmi h.2.symm, ↓reduceIte, zero_mul]
    · exact fun hi => False.elim (hi (Finset.mem_univ i))
  · exact fun m _ hmk => by
      simp only [show ¬(k = m ∧ k = c) from fun h => hmk h.1.symm, ↓reduceIte, mul_zero]
  · exact fun hk => False.elim (hk (Finset.mem_univ k))

private theorem trace_mul_single_eq {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (j i : ι) (r : A) :
    Matrix.trace (M * Matrix.single j i r) = M i j * r := by
  rw [Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply, and_self, ↓reduceIte]
    · exact fun k _ hkj => by simp only [Matrix.single_apply, Ne.symm hkj, false_and, ↓reduceIte,
        mul_zero]
    · exact fun hj => False.elim (hj (Finset.mem_univ j))
  · intro m _ hmi
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [Matrix.single_apply, Ne.symm hmi, and_false, ↓reduceIte, mul_zero]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

/-- `matrixPeirce A ι` equips `Matrix ι ι A` with a scalar Peirce decomposition. -/
theorem isScalarPeirceDecomposition_matrixPeirce (A ι : Type*) [CommRing A]
    [Fintype ι] [DecidableEq ι] : IsScalarPeirceDecomposition (matrixPeirce A ι) := by
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, ?_⟩, fun i => ?_, fun i M => ?_,
    fun i M => ?_, fun i j k M h => ?_⟩
  · simp only [matrixPeirce_idem_apply, Matrix.single_mul_single_same, mul_one]
  · simp only [matrixPeirce_idem_apply,
      Matrix.single_mul_single_of_ne (1 : A) i i j hij (1 : A)]
  · ext r c
    rw [Matrix.sum_apply, Finset.sum_eq_single r]
    · simp only [matrixPeirce_idem_apply, Matrix.single_apply, true_and, Matrix.one_apply]
    · exact fun k _ hkr => by simp only [matrixPeirce_idem_apply, Matrix.single_apply, hkr,
        false_and, ↓reduceIte]
    · exact fun hr => False.elim (hr (Finset.mem_univ r))
  · simp only [matrixPeirce_diagCoord_apply, matrixPeirce_idem_apply,
      Matrix.single_apply_same]
  · simp only [matrixPeirce_idem_apply, matrixPeirce_diagCoord_apply,
      single_diag_mul_single_diag, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_single, smul_eq_mul, mul_one]
  · simp only [matrixPeirce_diagCoord_apply, matrixPeirce_idem_apply,
      single_diag_mul_single_diag, Matrix.single_apply_same]
  · simp only [matrixPeirce_diagCoord_apply, matrixPeirce_idem_apply,
      single_diag_mul_single_diag, Matrix.single_apply,
      show ¬(i = j ∧ k = j) from fun ⟨h1, h2⟩ => h.elim (· h1) (· h2.symm), ↓reduceIte]

@[scoped simp] theorem peirceSumTrace_matrixPeirce_apply (A ι : Type*) [CommRing A]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι A) :
    peirceSumTrace (matrixPeirce A ι) M = Matrix.trace M :=
  peirceSumTrace_apply (matrixPeirce A ι) M

/-- Centrality of `peirceSumTrace (matrixPeirce A ι)`. -/
theorem isCentralTraceForm_matrixPeirce (A ι : Type*) [CommRing A]
    [Fintype ι] [DecidableEq ι] : IsCentralTraceForm (peirceSumTrace (matrixPeirce A ι)) :=
  fun M N => by
    rw [peirceSumTrace_matrixPeirce_apply, peirceSumTrace_matrixPeirce_apply]
    exact Matrix.trace_mul_comm M N

/-- Unconditional faithfulness of `peirceSumTrace (matrixPeirce A ι)`. -/
theorem isFaithfulTraceForm_matrixPeirce (A ι : Type*) [CommRing A]
    [Fintype ι] [DecidableEq ι] : IsFaithfulTraceForm (peirceSumTrace (matrixPeirce A ι)) :=
  fun M hM => Matrix.ext fun i j => by
    have htr := hM (Matrix.single j i 1)
    rwa [peirceSumTrace_matrixPeirce_apply, trace_mul_single_eq, mul_one] at htr

/-- Ground rank-`3` scalar Peirce decomposition and central faithful trace over `ZMod 9`. -/
theorem isScalarPeirceDecomposition_finThreeZModNinePeirce :
    IsScalarPeirceDecomposition finThreeZModNinePeirce ∧
      IsCentralTraceForm (peirceSumTrace finThreeZModNinePeirce) ∧
      IsFaithfulTraceForm (peirceSumTrace finThreeZModNinePeirce) :=
  ⟨isScalarPeirceDecomposition_matrixPeirce (ZMod 9) (Fin 3),
   isCentralTraceForm_matrixPeirce (ZMod 9) (Fin 3),
   isFaithfulTraceForm_matrixPeirce (ZMod 9) (Fin 3)⟩

/-- Ground rank-`3` Peirce decomposition and central faithful trace over `DualNumber (ZMod 5)`. -/
theorem isScalarPeirceDecomposition_finThreeDualZModFivePeirce :
    IsScalarPeirceDecomposition finThreeDualZModFivePeirce ∧
      IsCentralTraceForm (peirceSumTrace finThreeDualZModFivePeirce) ∧
      IsFaithfulTraceForm (peirceSumTrace finThreeDualZModFivePeirce) :=
  ⟨isScalarPeirceDecomposition_matrixPeirce (DualNumber (ZMod 5)) (Fin 3),
   isCentralTraceForm_matrixPeirce (DualNumber (ZMod 5)) (Fin 3),
   isFaithfulTraceForm_matrixPeirce (DualNumber (ZMod 5)) (Fin 3)⟩

/-- Conjugated Peirce tuple `(u * e_i * v, x ↦ diagCoord_i (v * x * u))` on `E`. -/
@[expose] def conjPeirce {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    (P : PeirceSplitting A E ι) (u v : E) : PeirceSplitting A E ι where
  idem i := u * P.idem i * v
  diagCoord i :=
    { toFun := fun x => P.diagCoord i (v * x * u)
      map_add' := fun x y => by
        rw [mul_add, add_mul, map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul] }

/-- Transport of `IsScalarPeirceDecomposition` along mutually inverse elements. -/
theorem isScalarPeirceDecomposition_conjPeirce {A E ι : Type*} [CommRing A] [Ring E]
    [Algebra A E] [Fintype ι] {P : PeirceSplitting A E ι}
    (hP : IsScalarPeirceDecomposition P) {u v : E} (huv : u * v = 1) (hvu : v * u = 1) :
    IsScalarPeirceDecomposition (conjPeirce P u v) := by
  have he := hP.isCompleteOrthogonalIdempotents
  have hmid : ∀ x y : E, (x * v) * (u * y) = x * y := fun x y => by
    rw [mul_assoc x v (u * y), ← mul_assoc v u y, hvu, one_mul]
  have hvu_cancel : ∀ a : E, v * (u * a * v) * u = a := fun a => by
    calc
      v * (u * a * v) * u = (v * u) * a * (v * u) := by simp only [mul_assoc]
      _ = a := by rw [hvu, one_mul, mul_one]
  have hc : ∀ (a b x : E), (u * a * v) * x * (u * b * v) = u * (a * (v * x * u) * b) * v :=
    fun a b x => by simp only [mul_assoc]
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, ?_⟩, fun i => ?_, fun i x => ?_, fun i x => ?_,
    fun i j k x h => ?_⟩
  · dsimp only [conjPeirce]
    rw [← mul_assoc (u * P.idem i * v) (u * P.idem i) v, hmid, mul_assoc u, he.mul_self i]
  · dsimp only [conjPeirce]
    rw [← mul_assoc (u * P.idem i * v) (u * P.idem j) v, hmid, mul_assoc u,
      he.mul_eq_zero_of_ne hij, mul_zero, zero_mul]
  · dsimp only [conjPeirce]
    rw [← Finset.sum_mul, ← Finset.mul_sum, he.sum_eq_one, mul_one, huv]
  · dsimp only [conjPeirce, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hvu_cancel, hP.diagCoord_idem i]
  · dsimp only [conjPeirce, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hP.idem_mul_idem_eq i (v * x * u), ← mul_assoc u, ← Algebra.commutes _ u]
    simp only [mul_assoc]
  · dsimp only [conjPeirce, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hvu_cancel, hP.diagCoord_idem_mul_idem i (v * x * u)]
  · dsimp only [conjPeirce, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hvu_cancel]
    exact hP.diagCoord_offDiag_eq_zero (v * x * u) h

/-- Invariance of `peirceSumTrace` under unit conjugation when `peirceSumTrace P` is central. -/
theorem peirceSumTrace_conjPeirce_eq {A E ι : Type*} [CommRing A] [Ring E] [Algebra A E]
    [Fintype ι] {P : PeirceSplitting A E ι} (hT : IsCentralTraceForm (peirceSumTrace P))
    {u v : E} (huv : u * v = 1) : peirceSumTrace (conjPeirce P u v) = peirceSumTrace P := by
  ext x
  have h1 : peirceSumTrace (conjPeirce P u v) x = peirceSumTrace P ((v * x) * u) := by
    simp only [peirceSumTrace_apply, conjPeirce, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, hT (v * x) u, ← mul_assoc, huv, one_mul]

/-- Rank-`d` upper-Iwahori GMA subalgebra `{M ∈ M_d(A) | ∀ i j, j < i → M_{i, j} ∈ I}`. -/
@[expose] def iwahoriMatrixSubalgebra (A : Type*) [CommRing A] (d : ℕ) (I : Ideal A) :
    Subalgebra A (Matrix (Fin d) (Fin d) A) where
  carrier := {M | ∀ i j : Fin d, j < i → M i j ∈ I}
  mul_mem' {M N} hM hN i j hij := by
    rw [Matrix.mul_apply]
    exact I.sum_mem fun k _ => if hki : k < i then I.mul_mem_right (N k j) (hM i k hki)
      else I.mul_mem_left (M i k) (hN k j (lt_of_lt_of_le hij (not_lt.mp hki)))
  one_mem' i j hij := by
    rw [Matrix.one_apply_ne (ne_of_gt hij)]
    exact I.zero_mem
  add_mem' {M N} hM hN i j hij := I.add_mem (hM i j hij) (hN i j hij)
  zero_mem' _ _ _ := I.zero_mem
  algebraMap_mem' r i j hij := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_gt hij),
      smul_zero]
    exact I.zero_mem

theorem mem_iwahoriMatrixSubalgebra_iff (A : Type*) [CommRing A] (d : ℕ)
    (I : Ideal A) (M : Matrix (Fin d) (Fin d) A) :
    M ∈ iwahoriMatrixSubalgebra A d I ↔ ∀ i j : Fin d, j < i → M i j ∈ I := Iff.rfl

/-- Restriction of `matrixPeirce A (Fin d)` to `iwahoriMatrixSubalgebra A d I`. -/
@[expose] def iwahoriPeirce (A : Type*) [CommRing A] (d : ℕ) (I : Ideal A) :
    PeirceSplitting A (iwahoriMatrixSubalgebra A d I) (Fin d) where
  idem i := ⟨Matrix.single i i 1, fun r c hrc => by
    simp only [Matrix.single_apply,
      show ¬(i = r ∧ i = c) from fun ⟨h1, h2⟩ => (ne_of_lt hrc) (h2.symm.trans h1),
      ↓reduceIte, I.zero_mem]⟩
  diagCoord i :=
    { toFun := fun M => M.1 i i
      map_add' := fun M N => Matrix.add_apply M.1 N.1 i i
      map_smul' := fun r M => Matrix.smul_apply r M.1 i i }

/-- `iwahoriPeirce A d I` defines a scalar Peirce decomposition for all `d` and ideals `I`. -/
theorem isScalarPeirceDecomposition_iwahoriPeirce (A : Type*) [CommRing A] (d : ℕ)
    (I : Ideal A) : IsScalarPeirceDecomposition (iwahoriPeirce A d I) := by
  have hmat := isScalarPeirceDecomposition_matrixPeirce A (Fin d)
  exact ⟨⟨fun i => Subtype.ext (hmat.1.1 i), fun i j hij => Subtype.ext (hmat.1.2.1 i j hij),
    Subtype.ext ((map_sum (iwahoriMatrixSubalgebra A d I).val _ _).trans hmat.1.2.2)⟩,
    fun i => hmat.2.1 i, fun i M => Subtype.ext (hmat.2.2.1 i M.1),
    fun i M => hmat.2.2.2.1 i M.1, fun i j k M h => hmat.2.2.2.2 i j k M.1 h⟩

@[scoped simp] theorem peirceSumTrace_iwahoriPeirce_apply (A : Type*) [CommRing A] (d : ℕ)
    (I : Ideal A) (M : iwahoriMatrixSubalgebra A d I) :
    peirceSumTrace (iwahoriPeirce A d I) M = Matrix.trace M.1 :=
  peirceSumTrace_apply (iwahoriPeirce A d I) M

/-- Centrality of `peirceSumTrace (iwahoriPeirce A d I)` for all `d` and ideals `I`. -/
theorem isCentralTraceForm_iwahoriPeirce (A : Type*) [CommRing A] (d : ℕ) (I : Ideal A) :
    IsCentralTraceForm (peirceSumTrace (iwahoriPeirce A d I)) := fun M N => by
  rw [peirceSumTrace_iwahoriPeirce_apply, peirceSumTrace_iwahoriPeirce_apply]
  exact Matrix.trace_mul_comm M.1 N.1

/-- Closed rank-`3` Iwahori Peirce tuple over `ZMod 9` at `I = Ideal.span {3}`. -/
@[expose] def iwahoriFinThreeZModNinePeirce :
    PeirceSplitting (ZMod 9)
      (iwahoriMatrixSubalgebra (ZMod 9) 3 (Ideal.span {(3 : ZMod 9)})) (Fin 3) :=
  iwahoriPeirce (ZMod 9) 3 (Ideal.span {(3 : ZMod 9)})

/-- Ground rank-`3` Iwahori scalar Peirce decomposition and central trace over `ZMod 9`. -/
theorem isScalarPeirceDecomposition_iwahoriFinThreeZModNinePeirce :
    IsScalarPeirceDecomposition iwahoriFinThreeZModNinePeirce ∧
      IsCentralTraceForm (peirceSumTrace iwahoriFinThreeZModNinePeirce) :=
  ⟨isScalarPeirceDecomposition_iwahoriPeirce (ZMod 9) 3 (Ideal.span {(3 : ZMod 9)}),
   isCentralTraceForm_iwahoriPeirce (ZMod 9) 3 (Ideal.span {(3 : ZMod 9)})⟩

/-- Closed rank-`3` Iwahori Peirce tuple over `DualNumber (ZMod 5)` at `I = Ideal.span {eps}`. -/
@[expose] def iwahoriFinThreeDualZModFivePeirce :
    PeirceSplitting (DualNumber (ZMod 5))
      (iwahoriMatrixSubalgebra (DualNumber (ZMod 5)) 3 (Ideal.span {DualNumber.eps})) (Fin 3) :=
  iwahoriPeirce (DualNumber (ZMod 5)) 3 (Ideal.span {DualNumber.eps})

/-- Ground rank-`3` Iwahori Peirce decomposition and central trace over `DualNumber (ZMod 5)`. -/
theorem isScalarPeirceDecomposition_iwahoriFinThreeDualZModFivePeirce :
    IsScalarPeirceDecomposition iwahoriFinThreeDualZModFivePeirce ∧
      IsCentralTraceForm (peirceSumTrace iwahoriFinThreeDualZModFivePeirce) :=
  ⟨isScalarPeirceDecomposition_iwahoriPeirce (DualNumber (ZMod 5)) 3
     (Ideal.span {DualNumber.eps}),
   isCentralTraceForm_iwahoriPeirce (DualNumber (ZMod 5)) 3 (Ideal.span {DualNumber.eps})⟩

/-- Elementary upper-triangular matrix `E_{0, 2}` in `iwahoriMatrixSubalgebra (ZMod 9) 3 ⊥`. -/
@[expose] def iwahoriBotUpperElem : iwahoriMatrixSubalgebra (ZMod 9) 3 ⊥ :=
  ⟨Matrix.single 0 2 1, fun i j hij => by
    simp only [Matrix.single_apply,
      show ¬((0 : Fin 3) = i ∧ (2 : Fin 3) = j) from fun ⟨h1, h2⟩ =>
        absurd (h1 ▸ h2 ▸ hij) (by simp),
      ↓reduceIte, Submodule.zero_mem]⟩

/-- Nonzero trace-kernel witness `E_{0, 2}` proving `¬ IsFaithfulTraceForm` at `I = ⊥`. -/
theorem not_isFaithfulTraceForm_iwahoriBot :
    iwahoriBotUpperElem ≠ 0 ∧
      iwahoriBotUpperElem ∈
        traceKernelSubmodule (peirceSumTrace (iwahoriPeirce (ZMod 9) 3 ⊥)) ∧
      ¬ IsFaithfulTraceForm (peirceSumTrace (iwahoriPeirce (ZMod 9) 3 ⊥)) := by
  have hne : iwahoriBotUpperElem ≠ 0 := fun h => by
    have h02 : (1 : ZMod 9) = 0 := by
      simpa [iwahoriBotUpperElem] using congr_arg (fun M => M.1 0 2) h
    cases h02
  have hker : iwahoriBotUpperElem ∈
      traceKernelSubmodule (peirceSumTrace (iwahoriPeirce (ZMod 9) 3 ⊥)) := fun Y => by
    rw [peirceSumTrace_iwahoriPeirce_apply, Subalgebra.coe_mul, Matrix.trace_mul_comm]
    change Matrix.trace (Y.1 * Matrix.single 0 2 1) = 0
    rw [trace_mul_single_eq, mul_one]
    exact Ideal.mem_bot.mp (Y.2 2 0 (by simp))
  exact ⟨hne, hker, fun hfaith => hne (hfaith iwahoriBotUpperElem hker)⟩

/-- Over any domain `A`, `peirceSumTrace (iwahoriPeirce A d I)` is faithful if `I ≠ ⊥`. -/
theorem isFaithfulTraceForm_iwahoriPeirce_of_mem_ne_zero {A : Type*} [CommRing A]
    [IsDomain A] (d : ℕ) {I : Ideal A} {r : A} (hr_mem : r ∈ I) (hr_ne : r ≠ 0) :
    IsFaithfulTraceForm (peirceSumTrace (iwahoriPeirce A d I)) := fun X hX =>
  Subtype.ext (Matrix.ext fun i j => by
    have hN_mem : Matrix.single j i r ∈ iwahoriMatrixSubalgebra A d I := fun a b _ => by
      by_cases hab : j = a ∧ i = b
      · simp only [Matrix.single_apply, hab, and_self, ↓reduceIte, hr_mem]
      · simp only [Matrix.single_apply, hab, ↓reduceIte, I.zero_mem]
    have htr := hX ⟨Matrix.single j i r, hN_mem⟩
    rw [peirceSumTrace_iwahoriPeirce_apply, Subalgebra.coe_mul, trace_mul_single_eq] at htr
    exact (mul_eq_zero.mp htr).resolve_right hr_ne)

/-- Faithfulness of `peirceSumTrace` on `iwahoriMatrixSubalgebra ℤ 3 (Ideal.span {3})`. -/
theorem isFaithfulTraceForm_iwahoriSpanThreeInt :
    IsFaithfulTraceForm (peirceSumTrace (iwahoriPeirce ℤ 3 (Ideal.span {(3 : ℤ)}))) :=
  isFaithfulTraceForm_iwahoriPeirce_of_mem_ne_zero 3
    (Ideal.mem_span_singleton_self (3 : ℤ)) (by omega)

/-- Unipotent-conjugated rank-`3` Peirce tuple `(1 + E_{0, 2}) e_i (1 - E_{0, 2})` over `ZMod 9`. -/
@[expose] def unipotentConjFinThreeZModNinePeirce :
    PeirceSplitting (ZMod 9) (Matrix (Fin 3) (Fin 3) (ZMod 9)) (Fin 3) :=
  conjPeirce finThreeZModNinePeirce
    (1 + Matrix.single 0 2 1) (1 - Matrix.single 0 2 1)

/-- Distinct unipotent-conjugated rank-`3` Peirce idempotents sharing exact trace `Matrix.trace`. -/
theorem unipotentConjFinThreeZModNinePeirce_same_trace_and_idem_ne :
    IsScalarPeirceDecomposition unipotentConjFinThreeZModNinePeirce ∧
      peirceSumTrace unipotentConjFinThreeZModNinePeirce =
        peirceSumTrace finThreeZModNinePeirce ∧
      unipotentConjFinThreeZModNinePeirce.idem 0 ≠
        finThreeZModNinePeirce.idem 0 := by
  let E02 : Matrix (Fin 3) (Fin 3) (ZMod 9) := Matrix.single 0 2 1
  have hsq : E02 * E02 = 0 := Matrix.single_mul_single_of_ne (1 : ZMod 9) (0 : Fin 3)
    (2 : Fin 3) (0 : Fin 3) (by simp : (2 : Fin 3) ≠ 0) (1 : ZMod 9)
  have huv : (1 + E02) * (1 - E02) = 1 := by
    rw [(by noncomm_ring : (1 + E02) * (1 - E02) = 1 - E02 * E02), hsq, sub_zero]
  have hvu : (1 - E02) * (1 + E02) = 1 := by
    rw [(by noncomm_ring : (1 - E02) * (1 + E02) = 1 - E02 * E02), hsq, sub_zero]
  exact ⟨isScalarPeirceDecomposition_conjPeirce
    isScalarPeirceDecomposition_finThreeZModNinePeirce.1 huv hvu,
    peirceSumTrace_conjPeirce_eq isScalarPeirceDecomposition_finThreeZModNinePeirce.2.1
      huv, fun heq => by
      have h02 := congr_arg (fun M => M 0 2) heq
      simp only [unipotentConjFinThreeZModNinePeirce, conjPeirce, finThreeZModNinePeirce,
        matrixPeirce, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.single_apply] at h02
      cases h02⟩
end IwahoriRankThreeProducersAndSharpness

end PaperLib.GaloisDeformation.CayleyHamiltonTrace
