/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.IdempotentMatrix
public import PaperLib.Algebra.Semiring.Matrix
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Tropical.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Localized Generic Matrices, Boolean Support Homomorphisms, and Idempotent Matrix Semirings

This module connects the localized general linear generic matrix
`TauCeti.GeneralLinear.localizedGenericMatrix R n` and Borel weight filtrations
`TauCeti.GeneralLinear.UpperTriangular.weights n` with additively idempotent matrix semirings
(`AddIdempSemiring.matrixMul`, `AddIdempSemiring.D2`, `Matrix.constMat`,
`AddIdempSemiring.IsAbsorbingTop`), the Boolean semifield (`BoolSemifield`,
`BoolSemifield.ofZeroSumFreeDomain`), and tropical matrices (`MinTropical (WithTop α)`), proved
entirely under standard Lean axioms.

## Main definitions

- `PaperLib.Algebra.GLHopfParabolicInterop.supportD2`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportD2Hom`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportMatrix`:
  entrywise support maps into the two-element distributive lattice `AddIdempSemiring.D2`.
- `PaperLib.Algebra.GLHopfParabolicInterop.boolSemifieldAddIdempSemiring`,
  `PaperLib.Algebra.GLHopfParabolicInterop.boolSemifieldEquivD2`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportSemiringHom`,
  `PaperLib.Algebra.GLHopfParabolicInterop.matrixSupportSemiringHom`:
  canonical isomorphism `BoolSemifield ≃[addIdempSemiring] D2` and Boolean matrix support
  homomorphisms.
- `PaperLib.Algebra.GLHopfParabolicInterop.minTropicalAddIdempSemiring`:
  explicit `AddIdempSemiring` structure on `MinTropical (WithTop α)`.
- `PaperLib.Algebra.GLHopfParabolicInterop.IsWeightBlockTriangularAt`,
  `PaperLib.Algebra.GLHopfParabolicInterop.IsWeightBlockTriangular`,
  `PaperLib.Algebra.GLHopfParabolicInterop.IsWeightBlockDiagonal`:
  weight-block triangular and diagonal matrix predicates.

## Main results

- `PaperLib.Algebra.GLHopfParabolicInterop.supportMatrix_mul_natLE`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportMatrix_mul_eq`,
  `PaperLib.Algebra.GLHopfParabolicInterop.minTropical_matrixMul_eq_mul`:
  universal `natLE` submultiplicativity over arbitrary semirings, exact preservation on
  zero-sum-free domains, and tropical matrix multiplication compatibility.
- `PaperLib.Algebra.GLHopfParabolicInterop.localizedGenericMatrix_apply_ne_zero`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportMatrix_localizedGenericMatrix`,
  `PaperLib.Algebra.GLHopfParabolicInterop.localizedGenericMatrix_supportSemiringHom`,
  `PaperLib.Algebra.GLHopfParabolicInterop.exists_perm_supportD2_of_isUnit_det`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportMatrix_mul_inv_natLE`,
  `PaperLib.Algebra.GLHopfParabolicInterop.boolMatrix_isUnit_exists_perm`:
  nonvanishing and Boolean support of `localizedGenericMatrix R n`, determinant-inverted support
  bounds via `natLE`, and characterization of invertible Boolean matrices as permutation matrices.
- `PaperLib.Algebra.GLHopfParabolicInterop.upperTriangular_idempMatrix_closure`,
  `PaperLib.Algebra.GLHopfParabolicInterop.supportMatrix_upperTriangular_closure`:
  additive-idempotent matrix closure laws matching `TauCeti.GeneralLinear.UpperTriangular.weights`.
- `PaperLib.Algebra.GLHopfParabolicInterop.constMat_idempMul_absorption`,
  `PaperLib.Algebra.GLHopfParabolicInterop.d2_constMat_one_mul_of_col_ne_zero`,
  `PaperLib.Algebra.GLHopfParabolicInterop.d2_mul_constMat_one_of_row_ne_zero`,
  `PaperLib.Algebra.GLHopfParabolicInterop.constMat_idempMul_localizedGenericMatrix`:
  `IsAbsorbingTop` and `D2` constant-matrix absorption laws for `localizedGenericMatrix` and its
  inverse.

## References

* J. S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, Dordrecht, 1999,
  doi:10.1007/978-94-015-9333-5.
* K. H. Kim, *Boolean Matrix Theory and Applications*, Marcel Dekker, New York, 1982.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer-Verlag, New York, 1979,
  doi:10.1007/978-1-4612-6217-6.
-/

public section

open FirstOrder FirstOrder.Language

namespace PaperLib.Algebra.GLHopfParabolicInterop

/-! ### 1. Support Maps, Boolean Semifield Characters, and Tropical Matrix Transport -/

section SupportMaps

open scoped AddIdempMatrix

universe u v

/-- Entrywise support map into the two-element distributive-lattice idempotent semiring `D2`,
sending `0 ↦ D2.zero` and every nonzero element to `D2.one`. -/
@[expose] noncomputable def supportD2 {α : Type u} [Zero α] (a : α) : AddIdempSemiring.D2 := by
  classical
  exact if a = 0 then AddIdempSemiring.D2.zero else AddIdempSemiring.D2.one

/-- Definitional unfolding of `supportD2`. -/
theorem supportD2_def {α : Type u} [Zero α] (a : α) :
    supportD2 a =
      @ite AddIdempSemiring.D2 (a = 0) (Classical.propDecidable _)
        AddIdempSemiring.D2.zero AddIdempSemiring.D2.one := by
  rfl

/-- The support of `0` in `D2` is `D2.zero`. -/
@[simp]
theorem supportD2_zero (α : Type u) [Zero α] :
    supportD2 (0 : α) = AddIdempSemiring.D2.zero := by
  classical
  simp [supportD2]

/-- The support of any nonzero element in `D2` is `D2.one`. -/
theorem supportD2_of_ne_zero {α : Type u} [Zero α] {a : α} (ha : a ≠ 0) :
    supportD2 a = AddIdempSemiring.D2.one := by
  classical
  simp [supportD2, ha]

/-- Characterization of `supportD2 a = D2.zero`. -/
@[simp, grind =]
theorem supportD2_eq_zero_iff {α : Type u} [Zero α] {a : α} :
    supportD2 a = AddIdempSemiring.D2.zero ↔ a = 0 := by
  classical
  unfold supportD2
  split_ifs with h <;> simp [h]

/-- Characterization of `supportD2 a = D2.one`. -/
@[simp, grind =]
theorem supportD2_eq_one_iff {α : Type u} [Zero α] {a : α} :
    supportD2 a = AddIdempSemiring.D2.one ↔ a ≠ 0 := by
  classical
  unfold supportD2
  split_ifs with h <;> simp [h]

/-- An element of `D2` lies below `D2.zero` in `natLE` if and only if it equals `D2.zero`. -/
theorem d2_natLE_zero_iff (x : AddIdempSemiring.D2) :
    AddIdempSemiring.natLE x AddIdempSemiring.D2.zero ↔ x = AddIdempSemiring.D2.zero := by
  rw [AddIdempSemiring.natLE_iff]
  cases x <;> decide

/-- `D2.zero` is the least element of `D2` under `natLE`. -/
theorem d2_zero_natLE (x : AddIdempSemiring.D2) :
    AddIdempSemiring.natLE AddIdempSemiring.D2.zero x := by
  rw [AddIdempSemiring.natLE_iff]
  cases x <;> decide

/-- `D2.one` is the greatest element of `D2` under `natLE`. -/
theorem d2_natLE_one (x : AddIdempSemiring.D2) :
    AddIdempSemiring.natLE x AddIdempSemiring.D2.one := by
  rw [AddIdempSemiring.natLE_iff]
  cases x <;> decide

/-- Over any `AddMonoid`, `supportD2` is subadditive with respect to `AddIdempSemiring.natLE`. -/
theorem supportD2_add_natLE {α : Type u} [AddMonoid α] (a b : α) :
    AddIdempSemiring.natLE (supportD2 (a + b)) (supportD2 a + supportD2 b) := by
  by_cases ha : a = 0
  · subst ha; simp [AddIdempSemiring.D2.zero_add]
  · by_cases hb : b = 0
    · subst hb; simp [AddIdempSemiring.D2.add_zero]
    · rw [supportD2_of_ne_zero ha, supportD2_of_ne_zero hb, AddIdempSemiring.add_self]
      exact d2_natLE_one _

/-- Over a zero-sum-free `AddZeroClass`, `supportD2` preserves addition. -/
@[simp]
theorem supportD2_add_eq {α : Type u} [AddZeroClass α] [IsZeroSumFree α] (a b : α) :
    supportD2 (a + b) = supportD2 a + supportD2 b := by
  by_cases ha : a = 0
  · subst ha; simp [AddIdempSemiring.D2.zero_add]
  · by_cases hb : b = 0
    · subst hb; simp [AddIdempSemiring.D2.add_zero]
    · have hab : a + b ≠ 0 := fun h ↦ ha (IsZeroSumFree.eq_zero_of_add_eq_zero_left h)
      rw [supportD2_of_ne_zero ha, supportD2_of_ne_zero hb, supportD2_of_ne_zero hab,
        AddIdempSemiring.add_self]

/-- Over any `MulZeroClass`, `supportD2` is submultiplicative with respect to
`AddIdempSemiring.natLE`. -/
theorem supportD2_mul_natLE {α : Type u} [MulZeroClass α] (a b : α) :
    AddIdempSemiring.natLE (supportD2 (a * b)) (supportD2 a * supportD2 b) := by
  by_cases ha : a = 0
  · subst ha; simp [AddIdempSemiring.D2.zero_mul]
  · by_cases hb : b = 0
    · subst hb; simp [AddIdempSemiring.D2.mul_zero]
    · rw [supportD2_of_ne_zero ha, supportD2_of_ne_zero hb, AddIdempSemiring.D2.one_mul]
      exact d2_natLE_one _

/-- Over a `MulZeroClass` with `NoZeroDivisors`, `supportD2` preserves multiplication. -/
@[simp]
theorem supportD2_mul_eq {α : Type u} [MulZeroClass α] [NoZeroDivisors α] (a b : α) :
    supportD2 (a * b) = supportD2 a * supportD2 b := by
  by_cases ha : a = 0
  · subst ha; simp [AddIdempSemiring.D2.zero_mul]
  · by_cases hb : b = 0
    · subst hb; simp [AddIdempSemiring.D2.mul_zero]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      rw [supportD2_of_ne_zero ha, supportD2_of_ne_zero hb, supportD2_of_ne_zero hab,
        AddIdempSemiring.D2.one_mul]

/-- Support homomorphism `S →[addIdempSemiring] D2` for an additively idempotent zero-sum-free
semiring with `NoZeroDivisors`. -/
@[expose] noncomputable def supportD2Hom (S : Type u) [Semiring S] [IsZeroSumFree S]
    [NoZeroDivisors S] (hidemp : ∀ a : S, a + a = a) :
    let _ := AddIdempSemiring.ofNonUnitalSemiring hidemp
    S →[addIdempSemiring] AddIdempSemiring.D2 :=
  let _ := AddIdempSemiring.ofNonUnitalSemiring hidemp
  AddIdempSemiring.mkHom supportD2 supportD2_add_eq supportD2_mul_eq

/-- Application of `supportD2Hom` evaluates via `supportD2`. -/
@[simp, grind =]
theorem supportD2Hom_apply (S : Type u) [Semiring S] [IsZeroSumFree S] [NoZeroDivisors S]
    (hidemp : ∀ a : S, a + a = a) (a : S) :
    supportD2Hom S hidemp a = supportD2 a :=
  rfl

/-- Explicit `AddIdempSemiring` structure on `BoolSemifield`, avoiding global instance pollution. -/
@[instance_reducible, expose] def boolSemifieldAddIdempSemiring :
    AddIdempSemiring BoolSemifield :=
  AddIdempSemiring.ofNonUnitalSemiring BoolSemifield.add_idem

/-- Canonical `addIdempSemiring`-isomorphism `BoolSemifield ≃ D2`. -/
@[expose] def boolSemifieldEquivD2 :
    let _ := boolSemifieldAddIdempSemiring
    BoolSemifield ≃[addIdempSemiring] AddIdempSemiring.D2 :=
  let _ := boolSemifieldAddIdempSemiring
  AddIdempSemiring.mkEquiv
    { toFun := fun b ↦ if b.val then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero
      invFun := fun
        | AddIdempSemiring.D2.zero => 0
        | AddIdempSemiring.D2.one => 1
      left_inv := fun b ↦ by cases b with | mk v => cases v <;> rfl
      right_inv := fun d ↦ by cases d <;> rfl }
    (fun a b ↦ by
      cases a with | mk va => cases b with | mk vb => cases va <;> cases vb <;> rfl)
    (fun a b ↦ by
      cases a with | mk va => cases b with | mk vb => cases va <;> cases vb <;> rfl)

/-- `boolSemifieldEquivD2` sends `0` to `D2.zero`. -/
@[simp]
theorem boolSemifieldEquivD2_zero :
    boolSemifieldEquivD2 0 = AddIdempSemiring.D2.zero :=
  rfl

/-- `boolSemifieldEquivD2` sends `1` to `D2.one`. -/
@[simp]
theorem boolSemifieldEquivD2_one :
    boolSemifieldEquivD2 1 = AddIdempSemiring.D2.one :=
  rfl

/-- The Boolean support semiring homomorphism `S →+* BoolSemifield` on a nontrivial zero-sum-free
domain. -/
@[expose] noncomputable def supportSemiringHom (S : Type u) [Semiring S] [Nontrivial S]
    [IsZeroSumFree S] [NoZeroDivisors S] :
    S →+* BoolSemifield :=
  BoolSemifield.ofZeroSumFreeDomain

/-- Matrix-ring Boolean support homomorphism `Matrix (Fin n) (Fin n) S →+* Matrix (Fin n) (Fin n)
BoolSemifield`. -/
@[expose] noncomputable def matrixSupportSemiringHom (S : Type u) [Semiring S] [Nontrivial S]
    [IsZeroSumFree S] [NoZeroDivisors S] (n : ℕ) :
    Matrix (Fin n) (Fin n) S →+* Matrix (Fin n) (Fin n) BoolSemifield :=
  (supportSemiringHom S).mapMatrix

/-- Entrywise evaluation of `matrixSupportSemiringHom`. -/
@[simp, grind =]
theorem matrixSupportSemiringHom_apply {S : Type u} [Semiring S] [Nontrivial S] [IsZeroSumFree S]
    [NoZeroDivisors S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    matrixSupportSemiringHom S n M i j = supportSemiringHom S (M i j) :=
  rfl

/-- Transporting `supportSemiringHom` along `boolSemifieldEquivD2` recovers `supportD2`. -/
@[simp]
theorem boolSemifieldEquivD2_supportSemiringHom {S : Type u} [Semiring S] [Nontrivial S]
    [IsZeroSumFree S] [NoZeroDivisors S] (a : S) :
    boolSemifieldEquivD2 (supportSemiringHom S a) = supportD2 a := by
  classical
  by_cases ha : a = 0
  · subst ha
    have h0 : supportSemiringHom S 0 = 0 := map_zero _
    rw [h0, boolSemifieldEquivD2_zero, supportD2_zero]
  · have h1 : supportSemiringHom S a = 1 :=
      (BoolSemifield.ofZeroSumFreeDomain_eq_one_iff).mpr ha
    rw [h1, boolSemifieldEquivD2_one, supportD2_of_ne_zero ha]

/-- Entrywise `D2`-support matrix of any matrix over a zeroed carrier. -/
@[expose] noncomputable def supportMatrix {m n : Type*} {α : Type u} [Zero α] (M : Matrix m n α) :
    Matrix m n AddIdempSemiring.D2 :=
  M.map supportD2

/-- Definitional unfolding of `supportMatrix`. -/
theorem supportMatrix_def {m n : Type*} {α : Type u} [Zero α] (M : Matrix m n α) :
    supportMatrix M = M.map supportD2 :=
  rfl

/-- Entrywise evaluation of `supportMatrix`. -/
@[simp, grind =]
theorem supportMatrix_apply {m n : Type*} {α : Type u} [Zero α] (M : Matrix m n α) (i : m)
    (j : n) :
    supportMatrix M i j = supportD2 (M i j) :=
  rfl

/-- Over any `[AddMonoid α]`, entrywise `D2` support is subadditive on matrices. -/
theorem supportMatrix_add_natLE {ι : Type*} [Fintype ι] [Nonempty ι] {α : Type u}
    [AddMonoid α] (A B : Matrix ι ι α) :
    AddIdempSemiring.natLE (supportMatrix (A + B)) (supportMatrix A + supportMatrix B) := by
  rw [AddIdempSemiring.matrix_natLE_iff]
  intro i j
  simpa using supportD2_add_natLE (A i j) (B i j)

/-- Over ANY semiring `α` (including rings with additive cancellation such as `CoordinateRing R n`),
`supportMatrix` is submultiplicative with respect to `AddIdempSemiring.matrixMul` and `natLE`. -/
theorem supportMatrix_mul_natLE {ι : Type*} [Fintype ι] [Nonempty ι] {α : Type u}
    [NonUnitalNonAssocSemiring α] (A B : Matrix ι ι α) :
    AddIdempSemiring.natLE (supportMatrix (A * B)) (supportMatrix A * supportMatrix B) := by
  rw [AddIdempSemiring.matrix_natLE_iff]
  intro i j
  by_cases hij : (A * B) i j = 0
  · simp [hij]
  · have hsum : ∑ k : ι, A i k * B k j ≠ 0 := hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hik : A i k ≠ 0 := fun h ↦ hk (by simp [h])
    have hkj : B k j ≠ 0 := fun h ↦ hk (by simp [h])
    have hterm : supportD2 (A i k) * supportD2 (B k j) = AddIdempSemiring.D2.one := by
      simp [supportD2_of_ne_zero hik, supportD2_of_ne_zero hkj]
    have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
      (fun k' ↦ supportMatrix A i k' * supportMatrix B k' j) (Finset.mem_univ k)
    change AddIdempSemiring.natLE (supportD2 ((A * B) i j))
      (AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
        (fun k' ↦ supportMatrix A i k' * supportMatrix B k' j))
    rw [supportD2_of_ne_zero hij]
    rw [supportMatrix_apply, supportMatrix_apply, hterm] at hle
    exact hle

/-- Over a zero-sum-free semiring without zero divisors, `supportMatrix` strictly preserves
matrix multiplication into `AddIdempSemiring.matrixMul`. -/
@[simp]
theorem supportMatrix_mul_eq {ι : Type*} [Fintype ι] [Nonempty ι] {S : Type u}
    [NonUnitalNonAssocSemiring S] [IsZeroSumFree S] [NoZeroDivisors S] (A B : Matrix ι ι S) :
    supportMatrix (A * B) = supportMatrix A * supportMatrix B := by
  ext i j
  rw [supportMatrix_apply, AddIdempSemiring.matrix_mul_apply]
  by_cases hij : (A * B) i j = 0
  · rw [hij, supportD2_zero]
    symm
    refine AddIdempSemiring.natLE_antisymm ?_ (d2_zero_natLE _)
    refine (AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
    have hterm0 : A i k * B k j = 0 :=
      (Finset.sum_eq_zero_iff_of_isZeroSumFree Finset.univ
        (fun k' ↦ A i k' * B k' j)).mp hij k (Finset.mem_univ k)
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hterm0 with h1 | h2
    · simp [h1]
    · simp [h2]
  · rw [supportD2_of_ne_zero hij]
    have hmul : (supportMatrix A * supportMatrix B) i j =
        AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
          (fun k ↦ supportMatrix A i k * supportMatrix B k j) := rfl
    have hle : AddIdempSemiring.natLE AddIdempSemiring.D2.one
        ((supportMatrix A * supportMatrix B) i j) := by
      have h0 := supportMatrix_mul_natLE A B
      rw [AddIdempSemiring.matrix_natLE_iff] at h0
      have hi := h0 i j
      rwa [supportMatrix_apply, supportD2_of_ne_zero hij] at hi
    rw [hmul] at hle
    exact (AddIdempSemiring.natLE_antisymm (d2_natLE_one _) hle).symm

/-- Explicit `AddIdempSemiring` structure on `MinTropical (WithTop α)`. -/
@[instance_reducible, expose] def minTropicalAddIdempSemiring (α : Type u)
    [AddCancelCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α] :
    AddIdempSemiring (MinTropical (WithTop α)) :=
  AddIdempSemiring.ofNonUnitalSemiring fun a ↦ MinTropical.add_self a

/-- Every `MinTropical (WithTop α)` is zero-sum-free (`min x y = ⊤ ↔ x = ⊤ ∧ y = ⊤`). -/
theorem minTropical_isZeroSumFree (α : Type u) [LinearOrder α] :
    IsZeroSumFree (MinTropical (WithTop α)) :=
  ⟨fun hab ↦ (MinTropical.add_eq_zero_iff.mp hab).1,
   fun hab ↦ (MinTropical.add_eq_zero_iff.mp hab).2⟩

/-- On `Matrix (Fin n) (Fin n) (MinTropical (WithTop α))`, Mathlib's semiring matrix
multiplication coincides identically with `AddIdempSemiring.matrixMul` under
`minTropicalAddIdempSemiring`. -/
theorem minTropical_matrixMul_eq_mul (α : Type u) [AddCancelCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (n : ℕ) [NeZero n]
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop α))) :
    let inst := minTropicalAddIdempSemiring α
    @AddIdempSemiring.matrixMul (Fin n) _ _ _ inst A B = A * B := by
  let inst := minTropicalAddIdempSemiring α
  ext i j
  rw [@AddIdempSemiring.matrixMul_apply (Fin n) _ _ (MinTropical (WithTop α)) inst A B i j,
    Matrix.mul_apply]
  exact AddIdempSemiring.finsetSum_ofNonUnitalSemiring_eq_sum
    (fun a : MinTropical (WithTop α) ↦ MinTropical.add_self a)
    Finset.univ_nonempty (fun k ↦ A i k * B k j)

end SupportMaps

/-! ### 2. `localizedGenericMatrix` Support and Invertible-Determinant Bounds -/

section GenericMatrixSupport

open scoped AddIdempMatrix

universe u

variable (R : Type u) [CommRing R]

/-- Multivariate polynomials over a zero-sum-free commutative semiring are zero-sum-free. -/
theorem mvPolynomial_isZeroSumFree {σ S : Type*} [CommSemiring S] [IsZeroSumFree S] :
    IsZeroSumFree (MvPolynomial σ S) := by
  refine IsZeroSumFree.of_comm fun {p q} hpq ↦ ?_
  have hm := congrArg AddMonoidAlgebra.coeff hpq
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero] at hm
  exact AddMonoidAlgebra.ext (by
    simpa only [AddMonoidAlgebra.coeff_zero] using IsZeroSumFree.eq_zero_of_add_eq_zero_left hm)

private lemma coordinateRing_one_ne_zero [Nontrivial R] {n : ℕ} :
    (1 : TauCeti.GeneralLinear.CoordinateRing R n) ≠ 0 := by
  intro h10
  let ev : TauCeti.GeneralLinear.CoordinateRing R n →ₐ[R] R :=
    (TauCeti.GeneralLinear.generalLinearToPoint (R := R) n 1).ofConv.comp
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).toAlgHom
  have h := congrArg ev h10
  simp only [map_one, map_zero] at h
  exact one_ne_zero h

/-- Over any `[Nontrivial R]`, every coordinate entry `(localizedGenericMatrix R n) i j` is
nonzero in `CoordinateRing R n`. -/
theorem localizedGenericMatrix_apply_ne_zero [Nontrivial R] {n : ℕ} (i j : Fin n) :
    TauCeti.GeneralLinear.localizedGenericMatrix R n i j ≠ 0 := by
  intro hzero
  by_cases hij : i = j
  · subst hij
    let ev : TauCeti.GeneralLinear.CoordinateRing R n →ₐ[R] R :=
      (TauCeti.GeneralLinear.generalLinearToPoint (R := R) n 1).ofConv.comp
        (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).toAlgHom
    have h1 := congrArg ev hzero
    rw [TauCeti.GeneralLinear.localizedGenericMatrix_apply] at h1
    simp only [ev, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.GeneralLinear.generalLinearToPoint_apply, map_zero] at h1
    simp at h1
  · let ev : TauCeti.GeneralLinear.CoordinateRing R n →ₐ[R] R :=
      (TauCeti.GeneralLinear.generalLinearToPoint (R := R) n
        (TauCeti.transvectionUnit hij (1 : R))).ofConv.comp
        (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).toAlgHom
    have h1 := congrArg ev hzero
    rw [TauCeti.GeneralLinear.localizedGenericMatrix_apply] at h1
    simp only [ev, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.GeneralLinear.generalLinearToPoint_apply,
      TauCeti.coe_transvectionUnit_eq_one_add_single, map_zero] at h1
    simp [hij] at h1

/-- Over `[Nontrivial R]`, the entrywise `D2`-support matrix of `localizedGenericMatrix R n` is the
constant all-ones matrix `Matrix.constMat (Fin n) D2.one`. -/
@[simp]
theorem supportMatrix_localizedGenericMatrix [Nontrivial R] (n : ℕ) :
    supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n) =
      Matrix.constMat (Fin n) AddIdempSemiring.D2.one := by
  ext i j
  rw [supportMatrix_apply, Matrix.constMat_apply,
    supportD2_of_ne_zero (localizedGenericMatrix_apply_ne_zero R i j)]

/-- **Generic matrix Boolean support bridge**: equipping `MvPolynomial (Fin n × Fin n) ℕ` with its
canonical zero-sum-free domain structure, `matrixSupportSemiringHom` sends the integral generic
matrix `Matrix.mvPolynomialX (Fin n) (Fin n) ℕ` to the all-ones Boolean matrix, whose `D2`-image
coincides with `supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n)` over any
`[Nontrivial R]`. -/
theorem localizedGenericMatrix_supportSemiringHom [Nontrivial R] (n : ℕ) :
    let inst : IsZeroSumFree (MvPolynomial (Fin n × Fin n) ℕ) := mvPolynomial_isZeroSumFree
    @supportMatrix (Fin n) (Fin n) _ _ (TauCeti.GeneralLinear.localizedGenericMatrix R n) =
        (@matrixSupportSemiringHom (MvPolynomial (Fin n × Fin n) ℕ) _ _ inst _ n
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℕ)).map (boolSemifieldEquivD2 ·) ∧
      @matrixSupportSemiringHom (MvPolynomial (Fin n × Fin n) ℕ) _ _ inst _ n
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℕ) =
        Matrix.of (fun _ _ ↦ (1 : BoolSemifield)) := by
  let inst : IsZeroSumFree (MvPolynomial (Fin n × Fin n) ℕ) := mvPolynomial_isZeroSumFree
  have h1 :
      @matrixSupportSemiringHom (MvPolynomial (Fin n × Fin n) ℕ) _ _ inst _ n
          (Matrix.mvPolynomialX (Fin n) (Fin n) ℕ) =
        Matrix.of (fun _ _ ↦ (1 : BoolSemifield)) := by
    apply Matrix.ext
    intro i j
    change BoolSemifield.ofZeroSumFreeDomain (R := MvPolynomial (Fin n × Fin n) ℕ)
        (Matrix.mvPolynomialX (Fin n) (Fin n) ℕ i j) = 1
    rw [@BoolSemifield.ofZeroSumFreeDomain_eq_one_iff _ _ _ inst, Matrix.mvPolynomialX_apply]
    exact MvPolynomial.X_ne_zero (i, j)
  refine ⟨?_, h1⟩
  rw [h1, supportMatrix_localizedGenericMatrix]
  ext i j
  rfl

variable {R}

/-- Every matrix `M : Matrix (Fin n) (Fin n) R` with invertible determinant over `[Nontrivial R]`
has full `D2` support along at least one permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_supportD2_of_isUnit_det [Nontrivial R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, supportD2 (M (σ i) i) = AddIdempSemiring.D2.one := by
  by_contra hnone
  push Not at hnone
  have hdet0 : M.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨i, hi⟩ := hnone σ
    have hMi0 : M (σ i) i = 0 := by
      rw [← supportD2_eq_zero_iff]
      cases h : supportD2 (M (σ i) i)
      · rfl
      · exact False.elim (hi h)
    have hprod : ∏ j : Fin n, M (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hMi0
    rw [hprod, smul_zero]
  exact hM.ne_zero hdet0

/-- **Determinant-inverted support bound**: for any matrix `M` with unit determinant (and `n > 0`),
`supportMatrix 1 ≤ supportMatrix M * supportMatrix M⁻¹` in `AddIdempSemiring.natLE`. -/
theorem supportMatrix_mul_inv_natLE {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsUnit M.det) :
    AddIdempSemiring.natLE (supportMatrix (1 : Matrix (Fin n) (Fin n) R))
      (supportMatrix M * supportMatrix M⁻¹) := by
  rw [← Matrix.mul_nonsing_inv M hM]
  exact supportMatrix_mul_natLE M M⁻¹

/-- Determinant-inverted support bound specialized to
`TauCeti.GeneralLinear.localizedGenericMatrix`. -/
theorem supportMatrix_localizedGenericMatrix_mul_inv_natLE [Nontrivial R] (n : ℕ) [NeZero n] :
    AddIdempSemiring.natLE
      (supportMatrix (1 : Matrix (Fin n) (Fin n) (TauCeti.GeneralLinear.CoordinateRing R n)))
      (Matrix.constMat (Fin n) AddIdempSemiring.D2.one *
        supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n)⁻¹) := by
  rw [← supportMatrix_localizedGenericMatrix R n]
  exact supportMatrix_mul_inv_natLE (TauCeti.GeneralLinear.isUnit_det_localizedGenericMatrix R n)

/-- Every invertible matrix over `BoolSemifield` is supported on the graph of a unique permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem boolMatrix_isUnit_exists_perm {n : ℕ} {M N : Matrix (Fin n) (Fin n) BoolSemifield}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    ∃! σ : Equiv.Perm (Fin n), ∀ i j : Fin n, M i j = if σ j = i then 1 else 0 := by
  -- Step 1: Each column `j` of `M` has a unique `1` entry `f j`, paired with `N j (f j) = 1`.
  have hcol : ∀ j : Fin n, ∃ i : Fin n, M i j = 1 ∧ N j i = 1 ∧ ∀ i', M i' j = 1 → i' = i := by
    intro j
    have h1 : (N * M) j j = 1 := by simp [hNM]
    rw [Matrix.mul_apply] at h1
    have hne : ∑ k : Fin n, N j k * M k j ≠ 0 := by simp [h1]
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hMi : M i j = 1 := by
      rw [← BoolSemifield.ne_zero_iff_eq_one]
      exact fun h0 ↦ hi (by simp [h0])
    have hNji : N j i = 1 := by
      rw [← BoolSemifield.ne_zero_iff_eq_one]
      exact fun h0 ↦ hi (by simp [h0])
    refine ⟨i, hMi, hNji, fun i' hi' ↦ ?_⟩
    by_contra hne_ii'
    have h0 : (M * N) i' i = 0 := by rw [hMN, Matrix.one_apply_ne hne_ii']
    rw [Matrix.mul_apply] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_isZeroSumFree Finset.univ
      (fun k ↦ M i' k * N k i)).mp h0 j (Finset.mem_univ j)
    simp [hi', hNji] at hterm
  choose f hf hN_diag hf_uniq using hcol
  -- Step 2: `f` is injective, hence a permutation `σ : Equiv.Perm (Fin n)`.
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfeq
    by_contra hne
    have h0 : (N * M) j₁ j₂ = 0 := by rw [hNM, Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_isZeroSumFree Finset.univ
      (fun k ↦ N j₁ k * M k j₂)).mp h0 (f j₂) (Finset.mem_univ _)
    have hNj₁ : N j₁ (f j₂) = 1 := hfeq ▸ hN_diag j₁
    simp [hNj₁, hf j₂] at hterm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
  refine ⟨σ, fun i j ↦ ?_, fun τ hτ ↦ ?_⟩
  · by_cases hσ : σ j = i
    · simp only [hσ, ↓reduceIte]
      rw [← hσ]
      exact hf j
    · simp only [hσ, ↓reduceIte]
      rw [← BoolSemifield.ne_one_iff_eq_zero]
      intro hMij
      exact hσ (hf_uniq j i hMij).symm
  · apply Equiv.Perm.ext
    intro j
    have hτ_val : M (τ j) j = 1 := by simpa using hτ (τ j) j
    exact hf_uniq j (τ j) hτ_val

end GenericMatrixSupport

/-! ### 3. Weight Block-Triangular Closure for Idempotent Matrix Semirings -/

section WeightBlockTriangular

open scoped AddIdempMatrix

/-- General zero-element weight block-triangular predicate `∀ i j, w i < w j → M i j = z`,
supporting both standard `[Zero S]` matrices and two-element semirings such as `D2`. -/
def IsWeightBlockTriangularAt {ι α S : Type*} [LT α] (z : S) (w : ι → α)
    (M : Matrix ι ι S) : Prop :=
  ∀ i j, w i < w j → M i j = z

/-- Definitional unfolding of `IsWeightBlockTriangularAt`. -/
theorem isWeightBlockTriangularAt_def {ι α S : Type*} [LT α] (z : S) (w : ι → α)
    (M : Matrix ι ι S) :
    IsWeightBlockTriangularAt z w M ↔ ∀ i j, w i < w j → M i j = z :=
  Iff.rfl

/-- Entrywise characterization of `IsWeightBlockTriangularAt z w M`. -/
theorem isWeightBlockTriangularAt_iff {ι α S : Type*} [LT α] (z : S) {w : ι → α}
    {M : Matrix ι ι S} :
    IsWeightBlockTriangularAt z w M ↔ ∀ i j, w i < w j → M i j = z :=
  Iff.rfl

/-- A matrix `M : Matrix ι ι S` over `[Zero S]` is weight block-triangular with respect to
`w : ι → α` when `M i j = 0` for all `i, j` satisfying `w i < w j`, matching
`weightParabolicPoints`. -/
abbrev IsWeightBlockTriangular {ι α S : Type*} [LT α] [Zero S] (w : ι → α)
    (M : Matrix ι ι S) : Prop :=
  IsWeightBlockTriangularAt (0 : S) w M

/-- Definitional unfolding of `IsWeightBlockTriangular`. -/
theorem isWeightBlockTriangular_def {ι α S : Type*} [LT α] [Zero S] (w : ι → α)
    (M : Matrix ι ι S) :
    IsWeightBlockTriangular w M ↔ ∀ i j, w i < w j → M i j = 0 :=
  Iff.rfl

/-- Entrywise characterization of `IsWeightBlockTriangular w M`. -/
theorem isWeightBlockTriangular_iff {ι α S : Type*} [LT α] [Zero S] {w : ι → α}
    {M : Matrix ι ι S} :
    IsWeightBlockTriangular w M ↔ ∀ i j, w i < w j → M i j = 0 :=
  Iff.rfl

/-- Equivalence between `IsWeightBlockTriangular w M` and Mathlib's `Matrix.BlockTriangular`
for the order-dual weight `OrderDual.toDual ∘ w`. -/
theorem isWeightBlockTriangular_iff_blockTriangular_toDual {ι α S : Type*} [LT α] [Zero S]
    (w : ι → α) (M : Matrix ι ι S) :
    IsWeightBlockTriangular w M ↔ M.BlockTriangular (OrderDual.toDual ∘ w) :=
  ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

/-- With the standard Borel weights `UpperTriangular.weights n`, `IsWeightBlockTriangular`
coincides with `Matrix.IsUpperTriangular`. -/
theorem isWeightBlockTriangular_weights_iff_isUpperTriangular {n : ℕ} {S : Type*} [Zero S]
    (M : Matrix (Fin n) (Fin n) S) :
    IsWeightBlockTriangular (TauCeti.GeneralLinear.UpperTriangular.weights n) M ↔
      M.IsUpperTriangular := by
  refine ⟨fun h i j hij ↦
      h i j ((TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mpr hij),
    fun h i j hij ↦
      h ((TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mp hij)⟩

/-- A matrix `M : Matrix ι ι S` is weight block-diagonal with respect to `w : ι → α` when
`M i j = 0` for all `i, j` with `w i ≠ w j`, matching `weightLeviGroupScheme`. -/
def IsWeightBlockDiagonal {ι α S : Type*} [Zero S] (w : ι → α) (M : Matrix ι ι S) : Prop :=
  ∀ i j, w i ≠ w j → M i j = 0

/-- Definitional unfolding of `IsWeightBlockDiagonal`. -/
theorem isWeightBlockDiagonal_def {ι α S : Type*} [Zero S] (w : ι → α) (M : Matrix ι ι S) :
    IsWeightBlockDiagonal w M ↔ ∀ i j, w i ≠ w j → M i j = 0 :=
  Iff.rfl

/-- Entrywise characterization of `IsWeightBlockDiagonal w M`. -/
theorem isWeightBlockDiagonal_iff {ι α S : Type*} [Zero S] {w : ι → α}
    {M : Matrix ι ι S} :
    IsWeightBlockDiagonal w M ↔ ∀ i j, w i ≠ w j → M i j = 0 :=
  Iff.rfl

/-- Every weight block-diagonal matrix is weight block-triangular. -/
theorem IsWeightBlockDiagonal.isWeightBlockTriangular {ι α S : Type*} [Preorder α] [Zero S]
    {w : ι → α} {M : Matrix ι ι S} (hM : IsWeightBlockDiagonal w M) :
    IsWeightBlockTriangular w M :=
  fun _ _ hij ↦ hM _ _ (ne_of_lt hij)

/-- Over a linear order, a matrix is weight block-diagonal iff it is weight block-triangular for
both `w` and `OrderDual.toDual ∘ w`. -/
theorem isWeightBlockDiagonal_iff_linear {ι α S : Type*} [LinearOrder α] [Zero S]
    (w : ι → α) (M : Matrix ι ι S) :
    IsWeightBlockDiagonal w M ↔
      IsWeightBlockTriangular w M ∧
        IsWeightBlockTriangular (fun i ↦ OrderDual.toDual (w i)) M := by
  refine ⟨fun h ↦ ⟨h.isWeightBlockTriangular, fun i j hij ↦ ?_⟩, ?_⟩
  · exact h i j (ne_of_gt (show w j < w i from hij))
  · rintro ⟨h1, h2⟩ i j hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact h1 i j hij
    · exact h2 i j hij

/-- Weight block-triangular matrices are closed under matrix addition whenever `0 + 0 = 0`. -/
theorem isWeightBlockTriangular_add {ι α S : Type*} [LT α] [AddZeroClass S]
    {w : ι → α} {A B : Matrix ι ι S} (hA : IsWeightBlockTriangular w A)
    (hB : IsWeightBlockTriangular w B) :
    IsWeightBlockTriangular w (A + B) := fun i j hij ↦ by
  rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

/-- General `AddIdempSemiring.matrixMul` closure for `IsWeightBlockTriangularAt z`. -/
theorem isWeightBlockTriangularAt_matrixMul {ι α S : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder α] [AddIdempSemiring S] {z : S} (hzmul : ∀ x : S, z * x = z)
    (hmulz : ∀ x : S, x * z = z) {w : ι → α} {A B : Matrix ι ι S}
    (hA : IsWeightBlockTriangularAt z w A) (hB : IsWeightBlockTriangularAt z w B) :
    IsWeightBlockTriangularAt z w (A * B) := by
  intro i j hij
  rw [AddIdempSemiring.matrix_mul_apply]
  have hterm : ∀ k : ι, A i k * B k j = z := by
    intro k
    by_cases hik : w i < w k
    · rw [hA i k hik, hzmul]
    · have hkj : w k < w j := lt_of_le_of_lt (not_lt.mp hik) hij
      rw [hB k j hkj, hmulz]
  have hfun : (fun k : ι ↦ A i k * B k j) = fun _ ↦ z := funext hterm
  rw [hfun, AddIdempSemiring.finsetSum_const Finset.univ_nonempty]

/-- Weight block-triangular matrices over an `AddIdempSemiring` with absorbing `0` are closed
under `AddIdempSemiring.matrixMul`. -/
theorem isWeightBlockTriangular_matrixMul {ι α S : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder α] [AddIdempSemiring S] [Zero S] (h0mul : ∀ x : S, (0 : S) * x = 0)
    (hmul0 : ∀ x : S, x * (0 : S) = 0) {w : ι → α} {A B : Matrix ι ι S}
    (hA : IsWeightBlockTriangular w A) (hB : IsWeightBlockTriangular w B) :
    IsWeightBlockTriangular w (A * B) :=
  isWeightBlockTriangularAt_matrixMul h0mul hmul0 hA hB

/-- Weight block-triangular matrices over `D2` are closed under `AddIdempSemiring.matrixMul`. -/
theorem isWeightBlockTriangular_d2_matrixMul {ι α : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder α] {w : ι → α} {A B : Matrix ι ι AddIdempSemiring.D2}
    (hA : IsWeightBlockTriangularAt AddIdempSemiring.D2.zero w A)
    (hB : IsWeightBlockTriangularAt AddIdempSemiring.D2.zero w B) :
    IsWeightBlockTriangularAt AddIdempSemiring.D2.zero w (A * B) :=
  isWeightBlockTriangularAt_matrixMul AddIdempSemiring.D2.zero_mul
    AddIdempSemiring.D2.mul_zero hA hB

/-- Weight block-triangular matrices over any additively idempotent non-unital semiring (such as
`BoolSemifield` or `MinTropical (WithTop α)`) are closed under `AddIdempSemiring.matrixMul`. -/
theorem isWeightBlockTriangular_nonUnital_matrixMul {ι α S : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder α] [NonUnitalSemiring S] (hidemp : ∀ a : S, a + a = a)
    {w : ι → α} {A B : Matrix ι ι S} (hA : IsWeightBlockTriangular w A)
    (hB : IsWeightBlockTriangular w B) :
    let inst := AddIdempSemiring.ofNonUnitalSemiring hidemp
    IsWeightBlockTriangular w (@AddIdempSemiring.matrixMul ι _ _ S inst A B) := by
  let inst := AddIdempSemiring.ofNonUnitalSemiring hidemp
  exact @isWeightBlockTriangularAt_matrixMul ι α S _ _ _ inst (0 : S) zero_mul mul_zero w A B hA hB

/-- **Upper-triangular idempotent matrix closure**: upper-triangular matrices over any
`AddIdempSemiring S` with `0`-absorption (equivalently weight block-triangular matrices for
`UpperTriangular.weights n`) are closed under both `+` and `AddIdempSemiring.matrixMul`. -/
theorem upperTriangular_idempMatrix_closure {n : ℕ} [NeZero n] {S : Type*}
    [AddIdempSemiring S] [Zero S] (h0add : (0 : S) + 0 = 0)
    (h0mul : ∀ x : S, (0 : S) * x = 0) (hmul0 : ∀ x : S, x * (0 : S) = 0)
    {A B : Matrix (Fin n) (Fin n) S} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A + B).IsUpperTriangular ∧ (A * B).IsUpperTriangular := by
  have hAw : IsWeightBlockTriangular (TauCeti.GeneralLinear.UpperTriangular.weights n) A :=
    (isWeightBlockTriangular_weights_iff_isUpperTriangular A).mpr hA
  have hBw : IsWeightBlockTriangular (TauCeti.GeneralLinear.UpperTriangular.weights n) B :=
    (isWeightBlockTriangular_weights_iff_isUpperTriangular B).mpr hB
  refine ⟨?_, ?_⟩
  · rw [← isWeightBlockTriangular_weights_iff_isUpperTriangular]
    intro i j hij
    rw [Matrix.add_apply, hAw i j hij, hBw i j hij, h0add]
  · rw [← isWeightBlockTriangular_weights_iff_isUpperTriangular]
    exact isWeightBlockTriangular_matrixMul h0mul hmul0 hAw hBw

/-- Compatibility of `supportMatrix` with upper-triangular closure: upper-triangular matrices over
any `[Semiring R]` project to weight block-triangular `D2`-matrices for `UpperTriangular.weights n`,
and their `AddIdempMatrix` sum and product preserve that upper-triangular support. -/
theorem supportMatrix_upperTriangular_closure {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
        (TauCeti.GeneralLinear.UpperTriangular.weights n) (supportMatrix A) ∧
      IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
        (TauCeti.GeneralLinear.UpperTriangular.weights n) (supportMatrix A + supportMatrix B) ∧
      IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
        (TauCeti.GeneralLinear.UpperTriangular.weights n) (supportMatrix A * supportMatrix B) := by
  have hAs : IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
      (TauCeti.GeneralLinear.UpperTriangular.weights n) (supportMatrix A) := fun i j hij ↦ by
    rw [supportMatrix_apply,
      hA ((TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mp hij),
      supportD2_zero]
  have hBs : IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
      (TauCeti.GeneralLinear.UpperTriangular.weights n) (supportMatrix B) := fun i j hij ↦ by
    rw [supportMatrix_apply,
      hB ((TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mp hij),
      supportD2_zero]
  refine ⟨hAs, fun i j hij ↦ ?_, isWeightBlockTriangular_d2_matrixMul hAs hBs⟩
  rw [Matrix.add_apply, hAs i j hij, hBs i j hij, AddIdempSemiring.D2.zero_add]

/-- Non-vacuity witness for `IsWeightBlockTriangularAt` on `2 × 2` matrices over `D2`: `E_{01}` is
weight block-triangular for `UpperTriangular.weights 2` and closed under squaring, whereas `E_{10}`
fails upper triangularity. -/
private theorem upperTriangular_d2_witness :
    let U : Matrix (Fin 2) (Fin 2) AddIdempSemiring.D2 :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero
    let L : Matrix (Fin 2) (Fin 2) AddIdempSemiring.D2 :=
      Matrix.of fun i j ↦
        if i = 1 ∧ j = 0 then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero
    IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
        (TauCeti.GeneralLinear.UpperTriangular.weights 2) U ∧
      IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
        (TauCeti.GeneralLinear.UpperTriangular.weights 2) (U * U) ∧
      ¬ IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
        (TauCeti.GeneralLinear.UpperTriangular.weights 2) L := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 2) AddIdempSemiring.D2 :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero
  let L : Matrix (Fin 2) (Fin 2) AddIdempSemiring.D2 :=
    Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero
  have hU : IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
      (TauCeti.GeneralLinear.UpperTriangular.weights 2) U := by
    intro i j hij
    have hji : j < i :=
      (TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff 2 i j).mp hij
    fin_cases i <;> fin_cases j <;> simp_all [U]
  have hUU := isWeightBlockTriangular_d2_matrixMul hU hU
  have hL : ¬ IsWeightBlockTriangularAt AddIdempSemiring.D2.zero
      (TauCeti.GeneralLinear.UpperTriangular.weights 2) L := by
    intro h
    have hw := (TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff 2 1 0).mpr
      (by decide)
    have h10 := h 1 0 hw
    simp [L] at h10
  exact ⟨hU, hUU, hL⟩

end WeightBlockTriangular

/-! ### 4. Constant-Matrix Absorption under Idempotent Matrix Multiplication -/

section ConstMatAbsorption

open scoped AddIdempMatrix

/-- **Constant-matrix idempotent absorption**: whenever `top : S` is an absorbing top element in an
`AddIdempSemiring S`, `Matrix.constMat ι top` absorbs addition, left/right `AddIdempMatrix`
multiplication, and self-multiplication for finite nonempty `ι`. -/
theorem constMat_idempMul_absorption {ι : Type*} [Fintype ι] [Nonempty ι] {S : Type*}
    [AddIdempSemiring S] {top : S} (htop : AddIdempSemiring.IsAbsorbingTop top)
    (A : Matrix ι ι S) :
    A + Matrix.constMat ι top = Matrix.constMat ι top ∧
      Matrix.constMat ι top + A = Matrix.constMat ι top ∧
      A * Matrix.constMat ι top = Matrix.constMat ι top ∧
      Matrix.constMat ι top * A = Matrix.constMat ι top ∧
      Matrix.constMat ι top * Matrix.constMat ι top = Matrix.constMat ι top := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; exact htop.add_top (A i j)
  · ext i j; exact htop.top_add (A i j)
  · ext i j
    rw [AddIdempSemiring.matrix_mul_apply, Matrix.constMat_apply]
    have hfun : (fun k : ι ↦ A i k * Matrix.constMat ι top k j) = fun _ ↦ top :=
      funext fun k ↦ htop.mul_top (A i k)
    rw [hfun, AddIdempSemiring.finsetSum_const Finset.univ_nonempty]
  · ext i j
    rw [AddIdempSemiring.matrix_mul_apply, Matrix.constMat_apply]
    have hfun : (fun k : ι ↦ Matrix.constMat ι top i k * A k j) = fun _ ↦ top :=
      funext fun k ↦ htop.top_mul (A k j)
    rw [hfun, AddIdempSemiring.finsetSum_const Finset.univ_nonempty]
  · rw [← Matrix.constMat_mul ι top top, htop.mul_top top]

/-- In `Matrix ι ι D2`, multiplying on the left by `Matrix.constMat ι D2.one` yields
`Matrix.constMat ι D2.one` whenever every column of `A` contains a nonzero entry. -/
theorem d2_constMat_one_mul_of_col_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι AddIdempSemiring.D2}
    (hcol : ∀ j : ι, ∃ i : ι, A i j = AddIdempSemiring.D2.one) :
    Matrix.constMat ι AddIdempSemiring.D2.one * A = Matrix.constMat ι AddIdempSemiring.D2.one := by
  ext i j
  rw [AddIdempSemiring.matrix_mul_apply, Matrix.constMat_apply]
  obtain ⟨k, hk⟩ := hcol j
  refine AddIdempSemiring.natLE_antisymm ?_ ?_
  · rw [AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty]
    intro r _
    exact d2_natLE_one _
  · have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
      (fun r ↦ Matrix.constMat ι AddIdempSemiring.D2.one i r * A r j) (Finset.mem_univ k)
    simpa [Matrix.constMat_apply, hk] using hle

/-- In `Matrix ι ι D2`, multiplying on the right by `Matrix.constMat ι D2.one` yields
`Matrix.constMat ι D2.one` whenever every row of `A` contains a nonzero entry. -/
theorem d2_mul_constMat_one_of_row_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι AddIdempSemiring.D2}
    (hrow : ∀ i : ι, ∃ j : ι, A i j = AddIdempSemiring.D2.one) :
    A * Matrix.constMat ι AddIdempSemiring.D2.one = Matrix.constMat ι AddIdempSemiring.D2.one := by
  ext i j
  rw [AddIdempSemiring.matrix_mul_apply, Matrix.constMat_apply]
  obtain ⟨k, hk⟩ := hrow i
  refine AddIdempSemiring.natLE_antisymm ?_ ?_
  · rw [AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty]
    intro r _
    exact d2_natLE_one _
  · have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
      (fun r ↦ A i r * Matrix.constMat ι AddIdempSemiring.D2.one r j) (Finset.mem_univ k)
    simpa [Matrix.constMat_apply, hk] using hle

/-- Over `[Nontrivial R]` and `n > 0`, `supportMatrix (localizedGenericMatrix R n)` is an
idempotent constant matrix that absorbs both left and right `D2`-matrix multiplication by the
support of `(localizedGenericMatrix R n)⁻¹`. -/
theorem constMat_idempMul_localizedGenericMatrix {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] :
    supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n) *
          supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n) =
        Matrix.constMat (Fin n) AddIdempSemiring.D2.one ∧
      supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n) *
          supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n)⁻¹ =
        Matrix.constMat (Fin n) AddIdempSemiring.D2.one ∧
      supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n)⁻¹ *
          supportMatrix (TauCeti.GeneralLinear.localizedGenericMatrix R n) =
        Matrix.constMat (Fin n) AddIdempSemiring.D2.one := by
  let M := TauCeti.GeneralLinear.localizedGenericMatrix R n
  have hunit := TauCeti.GeneralLinear.isUnit_det_localizedGenericMatrix R n
  have hcol : ∀ j : Fin n, ∃ i : Fin n,
      supportMatrix M⁻¹ i j = AddIdempSemiring.D2.one := by
    intro j
    have h1 : (M * M⁻¹) j j = 1 := by rw [Matrix.mul_nonsing_inv M hunit, Matrix.one_apply_eq]
    have hne : ∑ i : Fin n, M j i * M⁻¹ i j ≠ 0 := by
      rw [← Matrix.mul_apply, h1]
      exact coordinateRing_one_ne_zero R
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hinv_ne : M⁻¹ i j ≠ 0 := fun h0 ↦ hi (by simp [h0])
    exact ⟨i, by simp [hinv_ne]⟩
  have hrow : ∀ i : Fin n, ∃ j : Fin n,
      supportMatrix M⁻¹ i j = AddIdempSemiring.D2.one := by
    intro i
    have h1 : (M⁻¹ * M) i i = 1 := by rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_apply_eq]
    have hne : ∑ j : Fin n, M⁻¹ i j * M j i ≠ 0 := by
      rw [← Matrix.mul_apply, h1]
      exact coordinateRing_one_ne_zero R
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hinv_ne : M⁻¹ i j ≠ 0 := fun h0 ↦ hj (by simp [h0])
    exact ⟨j, by simp [hinv_ne]⟩
  rw [supportMatrix_localizedGenericMatrix]
  refine ⟨?_, d2_constMat_one_mul_of_col_ne_zero hcol, d2_mul_constMat_one_of_row_ne_zero hrow⟩
  rw [← Matrix.constMat_mul (Fin n) AddIdempSemiring.D2.one AddIdempSemiring.D2.one]
  rfl

/-- Non-vacuity witness showing both genuine `IsAbsorbingTop` absorption on `M2` and failure of
`constMat` absorption when a row of a `D2`-matrix vanishes. -/
private theorem constMat_absorption_witness :
    AddIdempSemiring.IsAbsorbingTop AddIdempSemiring.M2.one ∧
      (Matrix.of (fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero) *
        Matrix.constMat (Fin 2) AddIdempSemiring.D2.one) ≠
      Matrix.constMat (Fin 2) AddIdempSemiring.D2.one := by
  refine ⟨AddIdempSemiring.isAbsorbingTop_M2_one, ?_⟩
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp only [AddIdempSemiring.matrix_mul_apply, Matrix.of_apply, Matrix.constMat_apply] at h10
  have h0 : (fun k : Fin 2 ↦
      (if (1 : Fin 2) = 0 ∧ k = 0 then AddIdempSemiring.D2.one else AddIdempSemiring.D2.zero) *
        AddIdempSemiring.D2.one) = fun _ ↦ AddIdempSemiring.D2.zero := by
    ext k; simp
  rw [h0, AddIdempSemiring.finsetSum_const Finset.univ_nonempty] at h10
  cases h10

end ConstMatAbsorption

end PaperLib.Algebra.GLHopfParabolicInterop

end
