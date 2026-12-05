module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.PolynomialDetLaw
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Generalized Matrix Algebras

This file develops the theory of generalized matrix algebras (GMAs) over an arbitrary commutative
ring `A`, following Bellaïche–Chenevier (2009, Chapter 1, §1.3).

## Main Definitions

* `GeneralizedMatrixAlgebra.GMAStructure A R d`: an intrinsic GMA structure of type `d : Fin r → ℕ`
  on an `A`-algebra `R`, consisting of a complete orthogonal family of idempotents `e_i`,
  `A`-algebra isomorphisms `e_i R e_i ≃ₐ[A] M_{d_i}(A)`, and trace commutativity `Tr(xy) = Tr(yx)`.
* `GeneralizedMatrixAlgebra.GMAStructure.traceLinearMap`, `matrixUnit`, `rankOneIdem`,
  `blockModule`, `diagBlockEquiv`, `structMap`, and `traceIdeal`: the trace form, block matrix
  units, rank-one Peirce modules `A_{i,j}`, structural multiplication maps, and trace ideals
  `I_{i,j}`.
* `GeneralizedMatrixAlgebra.StandardGMA A d` and `StandardGMA.BlockMatrix`: abstract block-matrix
  GMA data `(A_{i,j}, φ_i, m_{i,j,k})` satisfying `(UNIT)`, `(ASSOC)`, and `(COMM)`, together with
  the associated block-matrix `A`-algebra.
* `GeneralizedMatrixAlgebra.GMAStructure.blockMatrixAlgEquiv`: the canonical `A`-algebra
  isomorphism `R ≃ₐ[A] (E.toStandardGMA hd).BlockMatrix` intertwining traces and idempotents.

## Main Results

* `GeneralizedMatrixAlgebra.GMAStructure.traceIdeal_symm`, `traceIdeal_self`, `traceIdeal_mul_le`:
  symmetry, diagonal unitality, and the triangle inequality `I_{i,j} I_{j,k} ≤ I_{i,k}`.
* `GeneralizedMatrixAlgebra.GMAStructure.blockMatrixAlgEquiv_traceLinearMap` and
  `blockMatrixAlgEquiv_idem`: structural equivalence between intrinsic and standard GMAs.
* `GeneralizedMatrixAlgebra.eval_one_add_mul_comm`, `eval_one_add_offDiag_eq_one`, and
  `eval_one_add_offDiag_eq_one_symm`: commutativity `D(1 + u v) = D(1 + v u)` and unipotence
  invariance `D(1 + z) = 1` for off-diagonal elements relative to an idempotent `e`.
* `GeneralizedMatrixAlgebra.exists_nontrivial_congruence_gma_int`: concrete non-vacuity witness
  for the `2 × 2` congruence GMA `[[ℤ, ℤ], [2ℤ, ℤ]]`.
-/

open scoped TensorProduct Matrix
open TensorProduct

namespace GeneralizedMatrixAlgebra

public section

universe u v w

/-! ### 1. Intrinsic GMA Data (`GMAStructure`) -/

/-- An intrinsic generalized matrix algebra (GMA) datum of type `d : Fin r → ℕ` on an `A`-algebra
`R`, consisting of a complete orthogonal family of idempotents `e_i`, `A`-algebra isomorphisms
`e_i R e_i ≃ₐ[A] M_{d_i}(A)`, and commutativity of the induced trace form. -/
structure GMAStructure (A : Type u) [CommRing A] (R : Type v) [Ring R] [Algebra A R]
    {r : ℕ} (d : Fin r → ℕ) where
  /-- The complete orthogonal family of block idempotents `e_1, ..., e_r ∈ R`. -/
  idem : Fin r → R
  /-- Completeness and pairwise orthogonality of the block idempotents. -/
  completeOrthogonal : CompleteOrthogonalIdempotents idem
  /-- Diagonal corner identifications `e_i R e_i ≃ₐ[A] M_{d_i}(A)`. -/
  blockEquiv :
    ∀ i : Fin r, (completeOrthogonal.idem i).Corner ≃ₐ[A] Matrix (Fin (d i)) (Fin (d i)) A
  /-- Trace commutativity `Tr_E(x y) = Tr_E(y x)`. -/
  trace_mul_comm : ∀ x y : R,
    (∑ i : Fin r, (blockEquiv i ((completeOrthogonal.idem i).compress (x * y))).trace) =
      ∑ i : Fin r, (blockEquiv i ((completeOrthogonal.idem i).compress (y * x))).trace

namespace GMAStructure

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

/-- The canonical trace `A`-linear form `Tr_E : R →ₗ[A] A` attached to a GMA datum `E`. -/
def traceLinearMap (E : GMAStructure A R d) : R →ₗ[A] A where
  toFun x := ∑ i : Fin r, (E.blockEquiv i ((E.completeOrthogonal.idem i).compress x)).trace
  map_add' x y := by
    simp only [IsIdempotentElem.compress_add, map_add, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [IsIdempotentElem.compress_smul, map_smul, Matrix.trace_smul, RingHom.id_apply,
      Finset.smul_sum]

theorem traceLinearMap_def (E : GMAStructure A R d) :
    ⇑E.traceLinearMap = fun x ↦
      ∑ i : Fin r, (E.blockEquiv i ((E.completeOrthogonal.idem i).compress x)).trace := by rfl

@[simp, grind =]
theorem traceLinearMap_apply (E : GMAStructure A R d) (x : R) :
    E.traceLinearMap x =
      ∑ i : Fin r, (E.blockEquiv i ((E.completeOrthogonal.idem i).compress x)).trace := by rfl

theorem traceLinearMap_mul_comm (E : GMAStructure A R d) (x y : R) :
    E.traceLinearMap (x * y) = E.traceLinearMap (y * x) :=
  E.trace_mul_comm x y

private lemma compress_idem_eq (E : GMAStructure A R d) (i j : Fin r) :
    (E.completeOrthogonal.idem j).compress (E.idem i) = if j = i then 1 else 0 := by
  split_ifs with hji
  · subst hji
    exact Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one,
        (E.completeOrthogonal.idem j).eq, (E.completeOrthogonal.idem j).eq]
  · exact Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_zero,
        E.completeOrthogonal.ortho hji, zero_mul]

theorem traceLinearMap_idem (E : GMAStructure A R d) (i : Fin r) :
    E.traceLinearMap (E.idem i) = (d i : A) := by
  rw [traceLinearMap_apply]
  trans ∑ j : Fin r, if j = i then (d j : A) else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [compress_idem_eq]
    split_ifs <;> simp [Matrix.trace_one]
  · simp

theorem traceLinearMap_one (E : GMAStructure A R d) :
    E.traceLinearMap 1 = ((∑ i : Fin r, d i : ℕ) : A) := by
  rw [← E.completeOrthogonal.complete, map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ E.traceLinearMap_idem i

/-- The `(a, b)`-th matrix unit `E_i^{a,b} ∈ e_i R e_i ⊆ R` in block `i`. -/
def matrixUnit (E : GMAStructure A R d) (i : Fin r) (a b : Fin (d i)) : R :=
  ((E.blockEquiv i).symm (Matrix.single a b (1 : A))).1

theorem matrixUnit_def (E : GMAStructure A R d) (i : Fin r) (a b : Fin (d i)) :
    E.matrixUnit i a b = ((E.blockEquiv i).symm (Matrix.single a b (1 : A))).1 := by rfl

theorem idem_mul_matrixUnit (E : GMAStructure A R d) (i : Fin r) (a b : Fin (d i)) :
    E.idem i * E.matrixUnit i a b = E.matrixUnit i a b :=
  (E.completeOrthogonal.idem i).mul_corner_val _

theorem matrixUnit_mul_idem (E : GMAStructure A R d) (i : Fin r) (a b : Fin (d i)) :
    E.matrixUnit i a b * E.idem i = E.matrixUnit i a b :=
  (E.completeOrthogonal.idem i).corner_val_mul _

theorem matrixUnit_mul_same (E : GMAStructure A R d) (i : Fin r) (a b c : Fin (d i)) :
    E.matrixUnit i a b * E.matrixUnit i b c = E.matrixUnit i a c := by
  have h : (E.blockEquiv i).symm (Matrix.single a b (1 : A)) *
      (E.blockEquiv i).symm (Matrix.single b c (1 : A)) =
      (E.blockEquiv i).symm (Matrix.single a c (1 : A)) := by
    rw [← map_mul, Matrix.single_mul_single_same, mul_one]
  simpa [matrixUnit, IsIdempotentElem.Corner.val_mul] using congrArg Subtype.val h

theorem matrixUnit_mul_of_ne_col (E : GMAStructure A R d) (i : Fin r) (a : Fin (d i))
    {b c : Fin (d i)} (hbc : b ≠ c) (e : Fin (d i)) :
    E.matrixUnit i a b * E.matrixUnit i c e = 0 := by
  have h : (E.blockEquiv i).symm (Matrix.single a b (1 : A)) *
      (E.blockEquiv i).symm (Matrix.single c e (1 : A)) = 0 := by
    rw [← map_mul]
    simp [hbc]
  simpa [matrixUnit, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_zero] using
    congrArg Subtype.val h

theorem matrixUnit_mul_of_ne_idx (E : GMAStructure A R d) {i j : Fin r} (hij : i ≠ j)
    (a b : Fin (d i)) (c e : Fin (d j)) :
    E.matrixUnit i a b * E.matrixUnit j c e = 0 := by
  rw [← E.matrixUnit_mul_idem i a b, ← E.idem_mul_matrixUnit j c e, mul_assoc,
    ← mul_assoc (E.idem i), E.completeOrthogonal.ortho hij, zero_mul, mul_zero]

theorem matrixUnit_mul_matrixUnit (E : GMAStructure A R d) (i j : Fin r)
    (a b : Fin (d i)) (c e : Fin (d j)) :
    E.matrixUnit i a b * E.matrixUnit j c e =
      if h : i = j then if b = h ▸ c then E.matrixUnit i a (h ▸ e) else 0 else 0 := by
  split_ifs with hij hbc
  · subst hij; subst hbc; exact E.matrixUnit_mul_same i a b e
  · subst hij; exact E.matrixUnit_mul_of_ne_col i a hbc e
  · exact E.matrixUnit_mul_of_ne_idx hij a b c e

private lemma val_corner_sum {e : R} (he : IsIdempotentElem e) {α : Type*} (s : Finset α)
    (f : α → he.Corner) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, IsIdempotentElem.Corner.val_add, ih]

theorem sum_matrixUnit_diag (E : GMAStructure A R d) (i : Fin r) :
    ∑ a : Fin (d i), E.matrixUnit i a a = E.idem i := by
  simp only [matrixUnit]
  rw [← val_corner_sum (E.completeOrthogonal.idem i), ← map_sum, Matrix.sum_single_one,
    map_one, IsIdempotentElem.Corner.val_one]

theorem sum_sum_matrixUnit_diag (E : GMAStructure A R d) :
    ∑ i : Fin r, ∑ a : Fin (d i), E.matrixUnit i a a = 1 := by
  simp_rw [E.sum_matrixUnit_diag]
  exact E.completeOrthogonal.complete

theorem traceLinearMap_matrixUnit (E : GMAStructure A R d) (i : Fin r) (a b : Fin (d i)) :
    E.traceLinearMap (E.matrixUnit i a b) = if a = b then 1 else 0 := by
  rw [traceLinearMap_apply, Finset.sum_eq_single i]
  · have hc : (E.completeOrthogonal.idem i).compress (E.matrixUnit i a b) =
        (E.blockEquiv i).symm (Matrix.single a b (1 : A)) := Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, E.idem_mul_matrixUnit, E.matrixUnit_mul_idem, matrixUnit]
    rw [hc, AlgEquiv.apply_symm_apply]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single a]
    · simp [Matrix.single_apply, eq_comm]
    · intro c _ hca; simp [hca.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro j _ hji
    have hc : (E.completeOrthogonal.idem j).compress (E.matrixUnit i a b) = 0 := Subtype.ext <| by
      rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_zero,
        ← E.idem_mul_matrixUnit i a b, ← mul_assoc, E.completeOrthogonal.ortho hji,
        zero_mul, zero_mul]
    rw [hc, map_zero, Matrix.trace_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

section PositiveRanks

variable (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)

/-- The rank-one idempotent `E_i^{0,0}` inside block `i` when every block size `d i` is positive. -/
def rankOneIdem (i : Fin r) : R :=
  E.matrixUnit i ⟨0, hd i⟩ ⟨0, hd i⟩

theorem rankOneIdem_def (i : Fin r) :
    E.rankOneIdem hd i = E.matrixUnit i ⟨0, hd i⟩ ⟨0, hd i⟩ := by rfl

theorem isIdempotentElem_rankOneIdem (i : Fin r) :
    IsIdempotentElem (E.rankOneIdem hd i) :=
  E.matrixUnit_mul_same i ⟨0, hd i⟩ ⟨0, hd i⟩ ⟨0, hd i⟩

theorem rankOneIdem_mul_of_ne {i j : Fin r} (hij : i ≠ j) :
    E.rankOneIdem hd i * E.rankOneIdem hd j = 0 :=
  E.matrixUnit_mul_of_ne_idx hij _ _ _ _

theorem traceLinearMap_rankOneIdem (i : Fin r) :
    E.traceLinearMap (E.rankOneIdem hd i) = 1 := by
  simp [rankOneIdem, E.traceLinearMap_matrixUnit]

/-- The `(i, j)`-th Peirce block `A`-submodule `A_{i,j} = E_i^{0,0} R E_j^{0,0}` of `R`. -/
def blockModule (i j : Fin r) : Submodule A R where
  carrier := { x : R | E.rankOneIdem hd i * x * E.rankOneIdem hd j = x }
  add_mem' {x y} hx hy := by
    change E.rankOneIdem hd i * (x + y) * E.rankOneIdem hd j = x + y
    rw [mul_add, add_mul, hx, hy]
  zero_mem' := by change E.rankOneIdem hd i * 0 * E.rankOneIdem hd j = 0; simp
  smul_mem' a x hx := by
    change E.rankOneIdem hd i * (a • x) * E.rankOneIdem hd j = a • x
    rw [mul_smul_comm, smul_mul_assoc, hx]

theorem blockModule_def (i j : Fin r) :
    (E.blockModule hd i j : Set R) =
      { x : R | E.rankOneIdem hd i * x * E.rankOneIdem hd j = x } := by rfl

@[simp, grind =]
theorem mem_blockModule_iff (i j : Fin r) (x : R) :
    x ∈ E.blockModule hd i j ↔ E.rankOneIdem hd i * x * E.rankOneIdem hd j = x := by rfl

private lemma rankOneIdem_mul_of_mem {i j : Fin r} {x : R} (hx : x ∈ E.blockModule hd i j) :
    E.rankOneIdem hd i * x = x := by
  rw [mem_blockModule_iff] at hx
  conv_lhs => rw [← hx]
  rw [← mul_assoc, ← mul_assoc, (E.isIdempotentElem_rankOneIdem hd i).eq, hx]

private lemma mul_rankOneIdem_of_mem {i j : Fin r} {x : R} (hx : x ∈ E.blockModule hd i j) :
    x * E.rankOneIdem hd j = x := by
  rw [mem_blockModule_iff] at hx
  conv_lhs => rw [← hx]
  rw [mul_assoc, (E.isIdempotentElem_rankOneIdem hd j).eq, hx]

theorem mul_mem_blockModule {i j k : Fin r} {x y : R}
    (hx : x ∈ E.blockModule hd i j) (hy : y ∈ E.blockModule hd j k) :
    x * y ∈ E.blockModule hd i k := by
  rw [mem_blockModule_iff, ← mul_assoc, E.rankOneIdem_mul_of_mem hd hx, mul_assoc,
    E.mul_rankOneIdem_of_mem hd hy]

theorem smul_rankOneIdem_mem_blockModule (i : Fin r) (a : A) :
    a • E.rankOneIdem hd i ∈ E.blockModule hd i i := by
  rw [mem_blockModule_iff, mul_smul_comm, smul_mul_assoc,
    (E.isIdempotentElem_rankOneIdem hd i).eq, (E.isIdempotentElem_rankOneIdem hd i).eq]

private lemma eq_traceLinearMap_smul_rankOneIdem {i : Fin r} {x : R}
    (hx : x ∈ E.blockModule hd i i) :
    E.traceLinearMap x • E.rankOneIdem hd i = x := by
  rw [mem_blockModule_iff] at hx
  have hmem : x ∈ Subsemigroup.corner (E.idem i) := by
    rw [Subsemigroup.mem_corner_iff (E.completeOrthogonal.idem i)]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← hx]
      rw [← mul_assoc, ← mul_assoc, rankOneIdem, E.idem_mul_matrixUnit]
      exact hx
    · conv_lhs => rw [← hx]
      rw [mul_assoc, rankOneIdem, E.matrixUnit_mul_idem]
      exact hx
  let c : (E.completeOrthogonal.idem i).Corner := ⟨x, hmem⟩
  have hmat : E.blockEquiv i c =
      Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ ((E.blockEquiv i c) ⟨0, hd i⟩ ⟨0, hd i⟩) := by
    have hmul : (E.blockEquiv i).symm (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ (1 : A)) * c *
        (E.blockEquiv i).symm (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ (1 : A)) = c := by
      apply Subtype.ext
      rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul]
      exact hx
    have hmul' := congrArg (E.blockEquiv i) hmul
    simp only [map_mul, AlgEquiv.apply_symm_apply] at hmul'
    ext a b
    rw [← hmul']
    by_cases ha : a = ⟨0, hd i⟩
    · subst ha
      by_cases hb : b = ⟨0, hd i⟩
      · subst hb; simp [Matrix.mul_apply, Matrix.single_apply]
      · simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hb]
    · simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm ha]
  have htr : E.traceLinearMap x = (E.blockEquiv i c) ⟨0, hd i⟩ ⟨0, hd i⟩ := by
    rw [traceLinearMap_apply, Finset.sum_eq_single i]
    · rw [(E.completeOrthogonal.idem i).compress_val c, hmat]
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_eq_single ⟨0, hd i⟩ (fun b _ hb ↦ by simp [hb.symm])
        (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    · intro j _ hji
      have h0 : E.idem j * E.rankOneIdem hd i = 0 := by
        rw [rankOneIdem, ← E.idem_mul_matrixUnit i, ← mul_assoc,
          E.completeOrthogonal.ortho hji, zero_mul]
      have hc : (E.completeOrthogonal.idem j).compress x = 0 := Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_zero, ← hx,
          ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul, zero_mul]
      rw [hc, map_zero, Matrix.trace_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hceq : E.traceLinearMap x • (E.blockEquiv i).symm
      (Matrix.single ⟨0, hd i⟩ ⟨0, hd i⟩ (1 : A)) = c := by
    apply (E.blockEquiv i).injective
    rw [map_smul, AlgEquiv.apply_symm_apply, hmat, htr]
    ext a b; simp [Matrix.single_apply]
  simpa [c, rankOneIdem, matrixUnit, IsIdempotentElem.Corner.val_smul] using
    congrArg Subtype.val hceq

/-- Canonical `A`-linear isomorphism `A_{i,i} ≃ₗ[A] A` given by `Tr_E` with inverse
`a ↦ a • E_i^{0,0}`. -/
def diagBlockEquiv (i : Fin r) : E.blockModule hd i i ≃ₗ[A] A where
  toFun x := E.traceLinearMap x.1
  map_add' x y := E.traceLinearMap.map_add x.1 y.1
  map_smul' a x := E.traceLinearMap.map_smul a x.1
  invFun a := ⟨a • E.rankOneIdem hd i, E.smul_rankOneIdem_mem_blockModule hd i a⟩
  left_inv x := Subtype.ext (E.eq_traceLinearMap_smul_rankOneIdem hd x.2)
  right_inv a := by simp [E.traceLinearMap_rankOneIdem hd i]

theorem diagBlockEquiv_def (i : Fin r) :
    ⇑(E.diagBlockEquiv hd i) = fun x ↦ E.traceLinearMap x.1 := by rfl

@[simp, grind =]
theorem diagBlockEquiv_apply (i : Fin r) (x : E.blockModule hd i i) :
    E.diagBlockEquiv hd i x = E.traceLinearMap x.1 := by rfl

@[simp, grind =]
theorem val_diagBlockEquiv_symm (i : Fin r) (a : A) :
    ((E.diagBlockEquiv hd i).symm a : R) = a • E.rankOneIdem hd i := by rfl

/-- The structural `A`-linear multiplication map `A_{i,j} ⊗[A] A_{j,k} →ₗ[A] A_{i,k}`. -/
def structMap (i j k : Fin r) :
    E.blockModule hd i j ⊗[A] E.blockModule hd j k →ₗ[A] E.blockModule hd i k :=
  TensorProduct.lift <|
    LinearMap.mk₂ A (fun x y ↦ ⟨x.1 * y.1, E.mul_mem_blockModule hd x.2 y.2⟩)
      (fun x₁ x₂ y ↦ Subtype.ext (add_mul x₁.1 x₂.1 y.1))
      (fun a x y ↦ Subtype.ext (smul_mul_assoc a x.1 y.1))
      (fun x y₁ y₂ ↦ Subtype.ext (mul_add x.1 y₁.1 y₂.1))
      (fun a x y ↦ Subtype.ext (mul_smul_comm a x.1 y.1))

theorem structMap_def (i j k : Fin r) (x : E.blockModule hd i j) (y : E.blockModule hd j k) :
    E.structMap hd i j k (x ⊗ₜ[A] y) = ⟨x.1 * y.1, E.mul_mem_blockModule hd x.2 y.2⟩ := by rfl

@[simp, grind =]
theorem val_structMap_tmul (i j k : Fin r) (x : E.blockModule hd i j) (y : E.blockModule hd j k) :
    (E.structMap hd i j k (x ⊗ₜ[A] y) : R) = x.1 * y.1 := by rfl

theorem structMap_one_left (i j : Fin r) (x : E.blockModule hd i j) :
    E.structMap hd i i j ((E.diagBlockEquiv hd i).symm 1 ⊗ₜ[A] x) = x :=
  Subtype.ext <| by rw [val_structMap_tmul, val_diagBlockEquiv_symm, one_smul,
    E.rankOneIdem_mul_of_mem hd x.2]

theorem structMap_one_right (i j : Fin r) (x : E.blockModule hd i j) :
    E.structMap hd i j j (x ⊗ₜ[A] (E.diagBlockEquiv hd j).symm 1) = x :=
  Subtype.ext <| by rw [val_structMap_tmul, val_diagBlockEquiv_symm, one_smul,
    E.mul_rankOneIdem_of_mem hd x.2]

theorem structMap_assoc (i j k l : Fin r) (x : E.blockModule hd i j)
    (y : E.blockModule hd j k) (z : E.blockModule hd k l) :
    E.structMap hd i k l (E.structMap hd i j k (x ⊗ₜ[A] y) ⊗ₜ[A] z) =
      E.structMap hd i j l (x ⊗ₜ[A] E.structMap hd j k l (y ⊗ₜ[A] z)) :=
  Subtype.ext (mul_assoc x.1 y.1 z.1)

theorem structMap_comm_diag (i j : Fin r) (x : E.blockModule hd i j) (y : E.blockModule hd j i) :
    E.diagBlockEquiv hd i (E.structMap hd i j i (x ⊗ₜ[A] y)) =
      E.diagBlockEquiv hd j (E.structMap hd j i j (y ⊗ₜ[A] x)) :=
  E.traceLinearMap_mul_comm x.1 y.1

/-- The `(i, j)`-th trace ideal `I_{i,j} = Im(A_{i,j} ⊗[A] A_{j,i} → A)` of the GMA `E`. -/
def traceIdeal (i j : Fin r) : Ideal A :=
  LinearMap.range ((E.diagBlockEquiv hd i).toLinearMap.comp (E.structMap hd i j i))

theorem traceIdeal_def (i j : Fin r) :
    E.traceIdeal hd i j =
      LinearMap.range ((E.diagBlockEquiv hd i).toLinearMap.comp (E.structMap hd i j i)) := by rfl

theorem traceIdeal_eq_span (i j : Fin r) :
    E.traceIdeal hd i j =
      Ideal.span { a : A | ∃ (x : E.blockModule hd i j) (y : E.blockModule hd j i),
        E.diagBlockEquiv hd i (E.structMap hd i j i (x ⊗ₜ[A] y)) = a } := by
  apply le_antisymm
  · rintro a ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact Ideal.subset_span ⟨x, y, rfl⟩
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Ideal.add_mem _ h₁ h₂
  · rw [Ideal.span_le]; rintro a ⟨x, y, rfl⟩; exact ⟨x ⊗ₜ[A] y, rfl⟩

theorem traceIdeal_symm (i j : Fin r) :
    E.traceIdeal hd i j = E.traceIdeal hd j i := by
  rw [E.traceIdeal_eq_span hd i j, E.traceIdeal_eq_span hd j i]
  congr 1; ext a
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨y, x, h ▸ (E.structMap_comm_diag hd i j x y).symm⟩,
    fun ⟨y, x, h⟩ ↦ ⟨x, y, h ▸ E.structMap_comm_diag hd i j x y⟩⟩

theorem traceIdeal_self (i : Fin r) :
    E.traceIdeal hd i i = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine ⟨(E.diagBlockEquiv hd i).symm 1 ⊗ₜ[A] (E.diagBlockEquiv hd i).symm 1, ?_⟩
  simp [E.structMap_one_left hd i i]

theorem traceIdeal_mul_le (i j k : Fin r) :
    E.traceIdeal hd i j * E.traceIdeal hd j k ≤ E.traceIdeal hd i k := by
  rw [E.traceIdeal_eq_span hd i j, E.traceIdeal_eq_span hd j k, Ideal.span_mul_span,
    Ideal.span_le]
  rintro c ⟨a, ⟨x, y, rfl⟩, b, ⟨u, v, rfl⟩, rfl⟩
  rw [E.traceIdeal_eq_span hd i k]
  refine Ideal.subset_span ⟨E.structMap hd i j k (x ⊗ₜ[A] u),
    E.structMap hd k j i (v ⊗ₜ[A] y), ?_⟩
  have huv : u.1 * v.1 =
      E.diagBlockEquiv hd j (E.structMap hd j k j (u ⊗ₜ[A] v)) • E.rankOneIdem hd j :=
    (E.eq_traceLinearMap_smul_rankOneIdem hd (E.structMap hd j k j (u ⊗ₜ[A] v)).2).symm
  have hprod : (x.1 * u.1) * (v.1 * y.1) =
      E.diagBlockEquiv hd j (E.structMap hd j k j (u ⊗ₜ[A] v)) • (x.1 * y.1) := by
    rw [mul_assoc x.1, ← mul_assoc u.1, huv, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, E.mul_rankOneIdem_of_mem hd x.2]
  simp only [diagBlockEquiv_apply, val_structMap_tmul, hprod, map_smul, smul_eq_mul, mul_comm]

end PositiveRanks

end GMAStructure

/-! ### 2. Standard Block-Matrix GMA (`StandardGMA`) and Structural Isomorphism -/

/-- Abstract block-matrix GMA data of type `d : Fin r → ℕ` over a commutative ring `A`, consisting
of `A`-modules `A_{i,j}`, diagonal identifications `A_{i,i} ≃ₗ[A] A`, and structural maps
`A_{i,j} ⊗[A] A_{j,k} →ₗ[A] A_{i,k}` satisfying `(UNIT)`, `(ASSOC)`, and `(COMM)`. -/
structure StandardGMA (A : Type u) [CommRing A] {r : ℕ} (d : Fin r → ℕ) where
  /-- The `(i, j)`-th `A`-module `A_{i,j}`. -/
  mod : Fin r → Fin r → Type v
  /-- Additive group structure on each `A_{i,j}`. -/
  [addCommGroup : ∀ i j, AddCommGroup (mod i j)]
  /-- `A`-module structure on each `A_{i,j}`. -/
  [module : ∀ i j, Module A (mod i j)]
  /-- Diagonal `A`-linear identifications `φ_i : A_{i,i} ≃ₗ[A] A`. -/
  diagEquiv : ∀ i, mod i i ≃ₗ[A] A
  /-- Structural multiplication maps `m_{i,j,k} : A_{i,j} ⊗[A] A_{j,k} →ₗ[A] A_{i,k}`. -/
  mulMap : ∀ i j k, mod i j ⊗[A] mod j k →ₗ[A] mod i k
  /-- Left unit law `(UNIT)` for `1_i = φ_i⁻¹(1)`. -/
  one_mul : ∀ {i j} (x : mod i j), mulMap i i j ((diagEquiv i).symm 1 ⊗ₜ[A] x) = x
  /-- Right unit law `(UNIT)` for `1_j = φ_j⁻¹(1)`. -/
  mul_one : ∀ {i j} (x : mod i j), mulMap i j j (x ⊗ₜ[A] (diagEquiv j).symm 1) = x
  /-- Associativity `(ASSOC)` of structural multiplication. -/
  mul_assoc : ∀ {i j k l} (x : mod i j) (y : mod j k) (z : mod k l),
    mulMap i k l (mulMap i j k (x ⊗ₜ[A] y) ⊗ₜ[A] z) =
      mulMap i j l (x ⊗ₜ[A] mulMap j k l (y ⊗ₜ[A] z))
  /-- Trace commutativity `(COMM)` on diagonal products. -/
  mul_comm_diag : ∀ {i j} (x : mod i j) (y : mod j i),
    diagEquiv i (mulMap i j i (x ⊗ₜ[A] y)) = diagEquiv j (mulMap j i j (y ⊗ₜ[A] x))

namespace StandardGMA

variable {A : Type u} [CommRing A] {r : ℕ} {d : Fin r → ℕ}

instance instAddCommGroupMod (S : StandardGMA A d) (i j : Fin r) :
    AddCommGroup (S.mod i j) :=
  S.addCommGroup i j

instance instModuleMod (S : StandardGMA A d) (i j : Fin r) :
    Module A (S.mod i j) :=
  S.module i j

/-- Curried structural multiplication `x · y = m_{i,j,k}(x ⊗ y)` in a `StandardGMA`. -/
def mul (S : StandardGMA A d) {i j k : Fin r} (x : S.mod i j) (y : S.mod j k) : S.mod i k :=
  S.mulMap i j k (x ⊗ₜ[A] y)

theorem mul_def (S : StandardGMA A d) {i j k : Fin r} (x : S.mod i j) (y : S.mod j k) :
    S.mul x y = S.mulMap i j k (x ⊗ₜ[A] y) := by rfl

@[simp, grind =]
theorem zero_mul (S : StandardGMA A d) {i j k : Fin r} (y : S.mod j k) :
    S.mul (0 : S.mod i j) y = 0 := by
  rw [mul_def, TensorProduct.zero_tmul, map_zero]

@[simp, grind =]
theorem mul_zero (S : StandardGMA A d) {i j k : Fin r} (x : S.mod i j) :
    S.mul x (0 : S.mod j k) = 0 := by
  rw [mul_def, TensorProduct.tmul_zero, map_zero]

theorem add_mul (S : StandardGMA A d) {i j k : Fin r} (x₁ x₂ : S.mod i j) (y : S.mod j k) :
    S.mul (x₁ + x₂) y = S.mul x₁ y + S.mul x₂ y := by
  rw [mul_def, mul_def, mul_def, TensorProduct.add_tmul, map_add]

theorem mul_add (S : StandardGMA A d) {i j k : Fin r} (x : S.mod i j) (y₁ y₂ : S.mod j k) :
    S.mul x (y₁ + y₂) = S.mul x y₁ + S.mul x y₂ := by
  rw [mul_def, mul_def, mul_def, TensorProduct.tmul_add, map_add]

theorem smul_mul (S : StandardGMA A d) {i j k : Fin r} (a : A) (x : S.mod i j)
    (y : S.mod j k) :
    S.mul (a • x) y = a • S.mul x y := by
  rw [mul_def, mul_def, ← TensorProduct.smul_tmul', map_smul]

theorem mul_smul (S : StandardGMA A d) {i j k : Fin r} (a : A) (x : S.mod i j)
    (y : S.mod j k) :
    S.mul x (a • y) = a • S.mul x y := by
  rw [mul_def, mul_def, TensorProduct.tmul_smul, map_smul]

theorem sum_mul (S : StandardGMA A d) {α : Type*} (s : Finset α) {i j k : Fin r}
    (f : α → S.mod i j) (y : S.mod j k) :
    S.mul (∑ a ∈ s, f a) y = ∑ a ∈ s, S.mul (f a) y := by
  rw [mul_def, TensorProduct.sum_tmul, map_sum]; rfl

theorem mul_sum (S : StandardGMA A d) {α : Type*} (s : Finset α) {i j k : Fin r}
    (x : S.mod i j) (g : α → S.mod j k) :
    S.mul x (∑ a ∈ s, g a) = ∑ a ∈ s, S.mul x (g a) := by
  rw [mul_def, TensorProduct.tmul_sum, map_sum]; rfl

theorem diag_symm_mul (S : StandardGMA A d) {i j : Fin r} (a : A) (x : S.mod i j) :
    S.mul ((S.diagEquiv i).symm a) x = a • x := by
  have h : (S.diagEquiv i).symm a = a • (S.diagEquiv i).symm 1 := by
    rw [← map_smul, smul_eq_mul, _root_.mul_one]
  rw [h, S.smul_mul, mul_def, S.one_mul]

theorem mul_diag_symm (S : StandardGMA A d) {i j : Fin r} (x : S.mod i j) (a : A) :
    S.mul x ((S.diagEquiv j).symm a) = a • x := by
  have h : (S.diagEquiv j).symm a = a • (S.diagEquiv j).symm 1 := by
    rw [← map_smul, smul_eq_mul, _root_.mul_one]
  rw [h, S.mul_smul, mul_def, S.mul_one]

theorem diagEquiv_mul_diag (S : StandardGMA A d) {i : Fin r} (x y : S.mod i i) :
    S.diagEquiv i (S.mul x y) = S.diagEquiv i x * S.diagEquiv i y := by
  conv_lhs => rw [← (S.diagEquiv i).symm_apply_apply x]
  rw [S.diag_symm_mul, map_smul, smul_eq_mul]

/-- The `(i, j)`-th trace ideal `I_{i,j} = Im(A_{i,j} ⊗[A] A_{j,i} → A)` of `S`. -/
def traceIdeal (S : StandardGMA A d) (i j : Fin r) : Ideal A :=
  LinearMap.range ((S.diagEquiv i).toLinearMap.comp (S.mulMap i j i))

theorem traceIdeal_def (S : StandardGMA A d) (i j : Fin r) :
    S.traceIdeal i j =
      LinearMap.range ((S.diagEquiv i).toLinearMap.comp (S.mulMap i j i)) := by rfl

theorem traceIdeal_eq_span (S : StandardGMA A d) (i j : Fin r) :
    S.traceIdeal i j =
      Ideal.span { a : A | ∃ (x : S.mod i j) (y : S.mod j i), S.diagEquiv i (S.mul x y) = a } := by
  apply le_antisymm
  · rintro a ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact Ideal.subset_span ⟨x, y, rfl⟩
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Ideal.add_mem _ h₁ h₂
  · rw [Ideal.span_le]; rintro a ⟨x, y, rfl⟩; exact ⟨x ⊗ₜ[A] y, rfl⟩

theorem traceIdeal_symm (S : StandardGMA A d) (i j : Fin r) :
    S.traceIdeal i j = S.traceIdeal j i := by
  rw [S.traceIdeal_eq_span i j, S.traceIdeal_eq_span j i]
  congr 1; ext a
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨y, x, h ▸ (S.mul_comm_diag x y).symm⟩,
    fun ⟨y, x, h⟩ ↦ ⟨x, y, h ▸ S.mul_comm_diag x y⟩⟩

theorem traceIdeal_self (S : StandardGMA A d) (i : Fin r) :
    S.traceIdeal i i = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine ⟨(S.diagEquiv i).symm 1 ⊗ₜ[A] (S.diagEquiv i).symm 1, ?_⟩
  simp [S.one_mul]

theorem mul_assoc_mul (S : StandardGMA A d) {i j k l : Fin r}
    (x : S.mod i j) (y : S.mod j k) (z : S.mod k l) :
    S.mul (S.mul x y) z = S.mul x (S.mul y z) :=
  S.mul_assoc x y z

theorem traceIdeal_mul_le (S : StandardGMA A d) (i j k : Fin r) :
    S.traceIdeal i j * S.traceIdeal j k ≤ S.traceIdeal i k := by
  rw [S.traceIdeal_eq_span i j, S.traceIdeal_eq_span j k, Ideal.span_mul_span, Ideal.span_le]
  rintro c ⟨a, ⟨x, y, rfl⟩, b, ⟨u, v, rfl⟩, rfl⟩
  rw [S.traceIdeal_eq_span i k]
  refine Ideal.subset_span ⟨S.mul x u, S.mul v y, ?_⟩
  have h1 : S.mul (S.mul x u) (S.mul v y) = S.mul (S.mul x (S.mul u v)) y := by
    rw [S.mul_assoc_mul, ← S.mul_assoc_mul u v y, ← S.mul_assoc_mul]
  have huv : S.mul u v = (S.diagEquiv j).symm (S.diagEquiv j (S.mul u v)) :=
    ((S.diagEquiv j).symm_apply_apply _).symm
  conv_lhs =>
    rw [h1, huv, S.mul_diag_symm, S.smul_mul, map_smul, smul_eq_mul, mul_comm]

/-- The block-matrix `A`-algebra associated to `S : StandardGMA A d`, whose elements are
tuples of `d i × d j` matrices with entries in `S.mod i j`. -/
@[ext]
structure BlockMatrix (S : StandardGMA A d) where
  /-- The `(i, j)`-th `d i × d j` block with entries in `S.mod i j`. -/
  entry : ∀ i j : Fin r, Matrix (Fin (d i)) (Fin (d j)) (S.mod i j)

namespace BlockMatrix

variable {S : StandardGMA A d}

/-- Block multiplication of a `d i × d j` matrix over `A_{i,j}` with a `d j × d k` matrix over
`A_{j,k}`. -/
def blockMul {i j k : Fin r} (X : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j))
    (Y : Matrix (Fin (d j)) (Fin (d k)) (S.mod j k)) :
    Matrix (Fin (d i)) (Fin (d k)) (S.mod i k) :=
  Matrix.of fun a c ↦ ∑ b : Fin (d j), S.mul (X a b) (Y b c)

theorem blockMul_def {i j k : Fin r} (X : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j))
    (Y : Matrix (Fin (d j)) (Fin (d k)) (S.mod j k)) :
    blockMul X Y = Matrix.of fun a c ↦ ∑ b : Fin (d j), S.mul (X a b) (Y b c) := by rfl

@[simp, grind =]
theorem blockMul_apply {i j k : Fin r} (X : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j))
    (Y : Matrix (Fin (d j)) (Fin (d k)) (S.mod j k)) (a : Fin (d i)) (c : Fin (d k)) :
    blockMul X Y a c = ∑ b : Fin (d j), S.mul (X a b) (Y b c) := by rfl

instance instZero : Zero S.BlockMatrix := ⟨⟨fun _ _ ↦ 0⟩⟩

instance instAdd : Add S.BlockMatrix := ⟨fun x y ↦ ⟨fun i j ↦ x.entry i j + y.entry i j⟩⟩

instance instNeg : Neg S.BlockMatrix := ⟨fun x ↦ ⟨fun i j ↦ -x.entry i j⟩⟩

instance instSub : Sub S.BlockMatrix := ⟨fun x y ↦ ⟨fun i j ↦ x.entry i j - y.entry i j⟩⟩

instance instSMul : SMul A S.BlockMatrix := ⟨fun a x ↦ ⟨fun i j ↦ a • x.entry i j⟩⟩

instance instOne : One S.BlockMatrix :=
  ⟨⟨fun i j ↦ if h : i = j then
    h ▸ Matrix.diagonal (fun _ : Fin (d i) ↦ (S.diagEquiv i).symm 1) else 0⟩⟩

instance instMul : Mul S.BlockMatrix :=
  ⟨fun x y ↦ ⟨fun i k ↦ ∑ j : Fin r, blockMul (x.entry i j) (y.entry j k)⟩⟩

@[simp, grind =] theorem zero_entry (i j : Fin r) : (0 : S.BlockMatrix).entry i j = 0 := by rfl

@[simp, grind =] theorem add_entry (x y : S.BlockMatrix) (i j : Fin r) :
    (x + y).entry i j = x.entry i j + y.entry i j := by rfl

@[simp, grind =] theorem neg_entry (x : S.BlockMatrix) (i j : Fin r) :
    (-x).entry i j = -x.entry i j := by rfl

@[simp, grind =] theorem sub_entry (x y : S.BlockMatrix) (i j : Fin r) :
    (x - y).entry i j = x.entry i j - y.entry i j := by rfl

@[simp, grind =] theorem smul_entry (a : A) (x : S.BlockMatrix) (i j : Fin r) :
    (a • x).entry i j = a • x.entry i j := by rfl

@[simp, grind =]
theorem one_entry_same (i : Fin r) :
    (1 : S.BlockMatrix).entry i i =
      Matrix.diagonal (fun _ : Fin (d i) ↦ (S.diagEquiv i).symm 1) := by
  have h : (1 : S.BlockMatrix).entry i i =
      if h : i = i then
        h ▸ Matrix.diagonal (fun _ : Fin (d i) ↦ (S.diagEquiv i).symm 1) else 0 := rfl
  simpa using h

@[simp, grind =]
theorem one_entry_of_ne {i j : Fin r} (hij : i ≠ j) :
    (1 : S.BlockMatrix).entry i j = 0 := by
  have h : (1 : S.BlockMatrix).entry i j =
      if h : i = j then
        h ▸ Matrix.diagonal (fun _ : Fin (d i) ↦ (S.diagEquiv i).symm 1) else 0 := rfl
  simpa [hij] using h

@[simp, grind =]
theorem mul_entry (x y : S.BlockMatrix) (i k : Fin r) :
    (x * y).entry i k = ∑ j : Fin r, blockMul (x.entry i j) (y.entry j k) := by rfl

theorem mul_entry_apply (x y : S.BlockMatrix) (i k : Fin r) (a : Fin (d i)) (c : Fin (d k)) :
    (x * y).entry i k a c =
      ∑ j : Fin r, ∑ b : Fin (d j), S.mul (x.entry i j a b) (y.entry j k b c) := by
  simp [mul_entry, Matrix.sum_apply, blockMul_apply]

instance instAddCommGroup : AddCommGroup S.BlockMatrix where
  add_assoc x y z := by ext i j a b; simp [add_assoc]
  zero_add x := by ext i j a b; simp
  add_zero x := by ext i j a b; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := by ext i j a b; simp [sub_eq_add_neg]
  neg_add_cancel x := by ext i j a b; simp
  add_comm x y := by ext i j a b; simp [add_comm]

theorem sum_entry {α : Type*} (s : Finset α) (f : α → S.BlockMatrix) (i j : Fin r) :
    (∑ t ∈ s, f t).entry i j = ∑ t ∈ s, (f t).entry i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => simp [Finset.sum_insert ht, ih]

instance instRing : Ring S.BlockMatrix where
  left_distrib x y z := by
    ext i k a c
    simp only [add_entry, mul_entry_apply, Matrix.add_apply, S.mul_add, Finset.sum_add_distrib]
  right_distrib x y z := by
    ext i k a c
    simp only [add_entry, mul_entry_apply, Matrix.add_apply, S.add_mul, Finset.sum_add_distrib]
  zero_mul x := by ext i k a c; simp [mul_entry_apply]
  mul_zero x := by ext i k a c; simp [mul_entry_apply]
  mul_assoc x y z := by
    ext i l a e
    simp only [mul_entry_apply, S.sum_mul, S.mul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun c _ ↦ S.mul_assoc_mul (x.entry i j a b) (y.entry j k b c)
        (z.entry k l c e)
  one_mul x := by
    ext i k a c
    rw [mul_entry_apply, Finset.sum_eq_single i]
    · rw [one_entry_same, Finset.sum_eq_single a]
      · simp [Matrix.diagonal_apply_eq, S.mul_def, S.one_mul]
      · intro b _ hba; simp [Matrix.diagonal_apply_ne _ (Ne.symm hba)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro j _ hji; simp [one_entry_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  mul_one x := by
    ext i k a c
    rw [mul_entry_apply, Finset.sum_eq_single k]
    · rw [one_entry_same, Finset.sum_eq_single c]
      · simp [Matrix.diagonal_apply_eq, S.mul_def, S.mul_one]
      · intro b _ hbc; simp [Matrix.diagonal_apply_ne _ hbc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro j _ hjk; simp [one_entry_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk

instance instModule : Module A S.BlockMatrix where
  one_smul x := by ext i j a b; simp
  mul_smul a b x := by ext i j p q; simp [smul_smul]
  smul_zero a := by ext i j p q; simp
  smul_add a x y := by ext i j p q; simp
  add_smul a b x := by ext i j p q; simp [add_smul]
  zero_smul x := by ext i j p q; simp

instance instAlgebra : Algebra A S.BlockMatrix :=
  Algebra.ofModule
    (fun a x y ↦ by
      ext i k p q
      simp only [smul_entry, Matrix.smul_apply, mul_entry_apply, S.smul_mul, Finset.smul_sum])
    (fun a x y ↦ by
      ext i k p q
      simp only [smul_entry, Matrix.smul_apply, mul_entry_apply, S.mul_smul, Finset.smul_sum])

theorem algebraMap_entry_same (a : A) (i : Fin r) :
    (algebraMap A S.BlockMatrix a).entry i i =
      Matrix.diagonal (fun _ : Fin (d i) ↦ (S.diagEquiv i).symm a) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_entry, one_entry_same]
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [Matrix.diagonal_apply_eq, ← map_smul]
  · simp [Matrix.diagonal_apply_ne _ hpq]

theorem algebraMap_entry_of_ne (a : A) {i j : Fin r} (hij : i ≠ j) :
    (algebraMap A S.BlockMatrix a).entry i j = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_entry, one_entry_of_ne hij, smul_zero]

/-- Single-block matrix placing `M : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j)` in block `(i, j)`
and zero elsewhere. -/
def blockSingle (i j : Fin r) (M : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j)) : S.BlockMatrix :=
  ⟨fun p q ↦ if hp : i = p then if hq : j = q then hp ▸ hq ▸ M else 0 else 0⟩

theorem blockSingle_def (i j : Fin r) (M : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j)) :
    blockSingle i j M =
      ⟨fun p q ↦ if hp : i = p then if hq : j = q then hp ▸ hq ▸ M else 0 else 0⟩ := by rfl

@[simp, grind =]
theorem blockSingle_entry_same (i j : Fin r) (M : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j)) :
    (blockSingle i j M).entry i j = M := by
  simp [blockSingle]

theorem blockSingle_entry_of_ne {i j p q : Fin r} (h : i ≠ p ∨ j ≠ q)
    (M : Matrix (Fin (d i)) (Fin (d j)) (S.mod i j)) :
    (blockSingle i j M).entry p q = 0 := by
  rcases h with hip | hjq
  · simp [blockSingle, hip]
  · by_cases hip : i = p
    · subst hip; simp [blockSingle, hjq]
    · simp [blockSingle, hip]

/-- The `i`-th diagonal block idempotent in `S.BlockMatrix`. -/
def diagIdem (S : StandardGMA A d) (i : Fin r) : S.BlockMatrix :=
  blockSingle i i (Matrix.diagonal fun _ : Fin (d i) ↦ (S.diagEquiv i).symm 1)

theorem diagIdem_def (S : StandardGMA A d) (i : Fin r) :
    diagIdem S i =
      blockSingle i i (Matrix.diagonal fun _ : Fin (d i) ↦ (S.diagEquiv i).symm 1) := by rfl

theorem diagIdem_mul_entry (x : S.BlockMatrix) (i p q : Fin r) :
    (diagIdem S i * x).entry p q = if i = p then x.entry p q else 0 := by
  ext a b; rw [mul_entry_apply]
  split_ifs with hip
  · subst hip
    rw [Finset.sum_eq_single i]
    · rw [diagIdem, blockSingle_entry_same, Finset.sum_eq_single a]
      · simp [Matrix.diagonal_apply_eq, S.mul_def, S.one_mul]
      · intro c _ hca; simp [Matrix.diagonal_apply_ne _ (Ne.symm hca)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro k _ hki; simp [diagIdem, blockSingle_entry_of_ne (Or.inr (Ne.symm hki))]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [diagIdem, blockSingle_entry_of_ne (Or.inl hip), Matrix.zero_apply, S.zero_mul]

theorem mul_diagIdem_entry (x : S.BlockMatrix) (i p q : Fin r) :
    (x * diagIdem S i).entry p q = if i = q then x.entry p q else 0 := by
  ext a b; rw [mul_entry_apply]
  split_ifs with hiq
  · subst hiq
    rw [Finset.sum_eq_single i]
    · rw [diagIdem, blockSingle_entry_same, Finset.sum_eq_single b]
      · simp [Matrix.diagonal_apply_eq, S.mul_def, S.mul_one]
      · intro c _ hcb; simp [Matrix.diagonal_apply_ne _ hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro k _ hki; simp [diagIdem, blockSingle_entry_of_ne (Or.inl (Ne.symm hki))]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [diagIdem, blockSingle_entry_of_ne (Or.inr hiq), Matrix.zero_apply, S.mul_zero]

theorem completeOrthogonal_diagIdem (S : StandardGMA A d) :
    CompleteOrthogonalIdempotents (diagIdem S) := by
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
  · ext p q a b
    rw [diagIdem_mul_entry]
    split_ifs with hip
    · rfl
    · simp [diagIdem, blockSingle_entry_of_ne (Or.inl hip)]
  · ext p q a b
    rw [diagIdem_mul_entry, zero_entry]
    split_ifs with hip
    · subst hip; simp [diagIdem, blockSingle_entry_of_ne (Or.inl hij.symm)]
    · rfl
  · ext p q a b
    rw [sum_entry, Matrix.sum_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [one_entry_same, Finset.sum_eq_single p]
      · simp [diagIdem]
      · intro i _ hip; simp [diagIdem, blockSingle_entry_of_ne (Or.inl hip)]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · rw [one_entry_of_ne hpq, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hip : i = p
      · subst hip; simp [diagIdem, blockSingle_entry_of_ne (Or.inr hpq)]
      · simp [diagIdem, blockSingle_entry_of_ne (Or.inl hip)]

private lemma compress_diagIdem_entry_same (x : S.BlockMatrix) (i : Fin r) :
    (((completeOrthogonal_diagIdem S).idem i).compress x).1.entry i i = x.entry i i := by
  rw [IsIdempotentElem.val_compress, mul_diagIdem_entry, diagIdem_mul_entry]; simp

private def cornerAlgEquiv (S : StandardGMA A d) (i : Fin r) :
    ((completeOrthogonal_diagIdem S).idem i).Corner ≃ₐ[A] Matrix (Fin (d i)) (Fin (d i)) A where
  toFun x := Matrix.of fun a b ↦ S.diagEquiv i (x.1.entry i i a b)
  invFun M :=
    ⟨blockSingle i i (Matrix.of fun a b ↦ (S.diagEquiv i).symm (M a b)),
      (Subsemigroup.mem_corner_iff ((completeOrthogonal_diagIdem S).idem i)).mpr ⟨by
        ext p q a b; rw [diagIdem_mul_entry]
        split_ifs with hip
        · rfl
        · simp [blockSingle_entry_of_ne (Or.inl hip)], by
        ext p q a b; rw [mul_diagIdem_entry]
        split_ifs with hiq
        · rfl
        · simp [blockSingle_entry_of_ne (Or.inr hiq)]⟩⟩
  left_inv x := by
    apply Subtype.ext; ext p q a b
    have hmem := (Subsemigroup.mem_corner_iff ((completeOrthogonal_diagIdem S).idem i)).mp x.2
    by_cases hp : i = p
    · subst hp
      by_cases hq : i = q
      · subst hq; simp [blockSingle_entry_same]
      · rw [blockSingle_entry_of_ne (Or.inr hq), Matrix.zero_apply]
        have h1 := congrArg (fun z : S.BlockMatrix ↦ z.entry i q a b) hmem.2
        rw [mul_diagIdem_entry] at h1; simpa [hq] using h1
    · rw [blockSingle_entry_of_ne (Or.inl hp), Matrix.zero_apply]
      have h1 := congrArg (fun z : S.BlockMatrix ↦ z.entry p q a b) hmem.1
      rw [diagIdem_mul_entry] at h1; simpa [hp] using h1
  right_inv M := by ext a b; simp [blockSingle_entry_same]
  map_mul' x y := by
    ext a c
    have hx := (Subsemigroup.mem_corner_iff ((completeOrthogonal_diagIdem S).idem i)).mp x.2
    simp only [Matrix.of_apply, Matrix.mul_apply, IsIdempotentElem.Corner.val_mul, mul_entry_apply,
      map_sum]
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun b _ ↦ S.diagEquiv_mul_diag _ _
    · intro j _ hji
      have hxj : x.1.entry i j = 0 := by
        have h1 := congrArg (fun z : S.BlockMatrix ↦ z.entry i j) hx.2
        rw [mul_diagIdem_entry] at h1; simpa [Ne.symm hji] using h1.symm
      simp [hxj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' x y := by ext a b; simp [IsIdempotentElem.Corner.val_add]
  commutes' a := by
    ext p q
    change S.diagEquiv i
      ((algebraMap A ((completeOrthogonal_diagIdem S).idem i).Corner a).1.entry i i p q) = _
    rw [IsIdempotentElem.Corner.val_algebraMap, smul_entry, diagIdem, blockSingle_entry_same,
      Matrix.smul_apply, Matrix.algebraMap_matrix_apply]
    by_cases hpq : p = q
    · subst hpq; simp [Matrix.diagonal_apply_eq, Algebra.algebraMap_self]
    · simp [hpq]

private lemma cornerAlgEquiv_apply (S : StandardGMA A d) (i : Fin r)
    (x : ((completeOrthogonal_diagIdem S).idem i).Corner) (a b : Fin (d i)) :
    cornerAlgEquiv S i x a b = S.diagEquiv i (x.1.entry i i a b) := by rfl

end BlockMatrix

/-- The canonical `GMAStructure` structure on `S.BlockMatrix`. -/
def toGMAStructure (S : StandardGMA A d) : GMAStructure A S.BlockMatrix d where
  idem := BlockMatrix.diagIdem S
  completeOrthogonal := BlockMatrix.completeOrthogonal_diagIdem S
  blockEquiv := BlockMatrix.cornerAlgEquiv S
  trace_mul_comm x y := by
    have htr : ∀ u v : S.BlockMatrix,
        (∑ i : Fin r, (BlockMatrix.cornerAlgEquiv S i
          (((BlockMatrix.completeOrthogonal_diagIdem S).idem i).compress (u * v))).trace) =
        ∑ i : Fin r, ∑ a : Fin (d i), ∑ j : Fin r, ∑ b : Fin (d j),
          S.diagEquiv i (S.mul (u.entry i j a b) (v.entry j i b a)) := fun u v ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.trace, Matrix.diag_apply, BlockMatrix.cornerAlgEquiv_apply,
          BlockMatrix.compress_diagIdem_entry_same, BlockMatrix.mul_entry_apply, map_sum]
    rw [htr x y, htr y x]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun a _ ↦ S.mul_comm_diag (x.entry i j a b) (y.entry j i b a)

theorem toGMAStructure_idem (S : StandardGMA A d) (i : Fin r) :
    S.toGMAStructure.idem i = BlockMatrix.diagIdem S i := by rfl

theorem toGMAStructure_blockEquiv_apply (S : StandardGMA A d) (i : Fin r)
    (x : (S.toGMAStructure.completeOrthogonal.idem i).Corner) (a b : Fin (d i)) :
    S.toGMAStructure.blockEquiv i x a b = S.diagEquiv i (x.1.entry i i a b) := by rfl

theorem toGMAStructure_traceLinearMap (S : StandardGMA A d) (x : S.BlockMatrix) :
    S.toGMAStructure.traceLinearMap x =
      ∑ i : Fin r, (Matrix.of fun a b ↦ S.diagEquiv i (x.entry i i a b)).trace := by
  rw [GMAStructure.traceLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.of fun a b ↦
    S.diagEquiv i
      ((((BlockMatrix.completeOrthogonal_diagIdem S).idem i).compress x).1.entry i i a b)).trace = _
  rw [BlockMatrix.compress_diagIdem_entry_same]

end StandardGMA

namespace GMAStructure

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

section StructuralIso

variable (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)

/-- The `StandardGMA` extracted from an intrinsic GMA `E` with positive block ranks. -/
abbrev toStandardGMA : StandardGMA A d where
  mod i j := E.blockModule hd i j
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  diagEquiv i := E.diagBlockEquiv hd i
  mulMap i j k := E.structMap hd i j k
  one_mul x := E.structMap_one_left hd _ _ x
  mul_one x := E.structMap_one_right hd _ _ x
  mul_assoc x y z := E.structMap_assoc hd _ _ _ _ x y z
  mul_comm_diag x y := E.structMap_comm_diag hd _ _ x y

theorem toStandardGMA_traceIdeal (i j : Fin r) :
    (E.toStandardGMA hd).traceIdeal i j = E.traceIdeal hd i j := by rfl

private lemma blockEntry_mem (x : R) (i j : Fin r) (a : Fin (d i)) (b : Fin (d j)) :
    E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit j b ⟨0, hd j⟩ ∈ E.blockModule hd i j := by
  rw [mem_blockModule_iff, rankOneIdem, rankOneIdem, ← mul_assoc, ← mul_assoc,
    E.matrixUnit_mul_same, mul_assoc, mul_assoc, E.matrixUnit_mul_same, ← mul_assoc]

/-- Bellaïche–Chenevier structural isomorphism: an intrinsic GMA `E` of positive block ranks `d`
is canonically isomorphic as an `A`-algebra to the standard block-matrix algebra
`(E.toStandardGMA hd).BlockMatrix`. -/
def blockMatrixAlgEquiv : R ≃ₐ[A] (E.toStandardGMA hd).BlockMatrix where
  toFun x :=
    ⟨fun i j ↦ Matrix.of fun a b ↦
      ⟨E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit j b ⟨0, hd j⟩,
        E.blockEntry_mem hd x i j a b⟩⟩
  invFun M :=
    ∑ i : Fin r, ∑ j : Fin r, ∑ a : Fin (d i), ∑ b : Fin (d j),
      E.matrixUnit i a ⟨0, hd i⟩ * (M.entry i j a b).1 * E.matrixUnit j ⟨0, hd j⟩ b
  left_inv x := by
    have hterm : ∀ (i j : Fin r) (a : Fin (d i)) (b : Fin (d j)),
        E.matrixUnit i a ⟨0, hd i⟩ *
          (E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit j b ⟨0, hd j⟩) *
          E.matrixUnit j ⟨0, hd j⟩ b =
        E.matrixUnit i a a * x * E.matrixUnit j b b := fun i j a b ↦ by
      rw [← mul_assoc, ← mul_assoc, E.matrixUnit_mul_same, mul_assoc, mul_assoc,
        E.matrixUnit_mul_same, ← mul_assoc]
    simp only [Matrix.of_apply, hterm]
    calc
      (∑ i : Fin r, ∑ j : Fin r, ∑ a : Fin (d i), ∑ b : Fin (d j),
          E.matrixUnit i a a * x * E.matrixUnit j b b)
          = ∑ i : Fin r, ∑ j : Fin r,
              (∑ a : Fin (d i), E.matrixUnit i a a) * x *
                (∑ b : Fin (d j), E.matrixUnit j b b) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : Fin r, ∑ a : Fin (d i), E.matrixUnit i a a) * x *
            (∑ j : Fin r, ∑ b : Fin (d j), E.matrixUnit j b b) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = x := by rw [E.sum_sum_matrixUnit_diag, one_mul, mul_one]
  right_inv M := by
    ext i j a b
    simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [← mul_assoc, ← mul_assoc, E.matrixUnit_mul_same, mul_assoc, mul_assoc,
              E.matrixUnit_mul_same, ← mul_assoc]
            exact (E.mem_blockModule_iff hd i j _).mp (M.entry i j a b).2
          · intro b' _ hb'
            rw [mul_assoc, mul_assoc, E.matrixUnit_mul_of_ne_col j _ hb', mul_zero, mul_zero]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc, E.matrixUnit_mul_of_ne_col i _ (Ne.symm ha'),
            zero_mul, zero_mul, zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro j' _ hj'; refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
        rw [mul_assoc, mul_assoc, E.matrixUnit_mul_of_ne_idx hj', mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun a' _ ↦
        Finset.sum_eq_zero fun b' _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, E.matrixUnit_mul_of_ne_idx (Ne.symm hi'),
        zero_mul, zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_mul' x y := by
    ext i k a c
    rw [StandardGMA.BlockMatrix.mul_entry_apply]
    simp only [Matrix.of_apply, Submodule.coe_sum]
    change E.matrixUnit i ⟨0, hd i⟩ a * (x * y) * E.matrixUnit k c ⟨0, hd k⟩ =
      ∑ j : Fin r, ∑ b : Fin (d j),
        (E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit j b ⟨0, hd j⟩) *
          (E.matrixUnit j ⟨0, hd j⟩ b * y * E.matrixUnit k c ⟨0, hd k⟩)
    calc
      E.matrixUnit i ⟨0, hd i⟩ a * (x * y) * E.matrixUnit k c ⟨0, hd k⟩
          = E.matrixUnit i ⟨0, hd i⟩ a * x *
              (∑ j : Fin r, ∑ b : Fin (d j), E.matrixUnit j b b) * y *
              E.matrixUnit k c ⟨0, hd k⟩ := by
            rw [E.sum_sum_matrixUnit_diag, mul_one]; simp only [mul_assoc]
      _ = ∑ j : Fin r, ∑ b : Fin (d j),
            (E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit j b ⟨0, hd j⟩) *
              (E.matrixUnit j ⟨0, hd j⟩ b * y * E.matrixUnit k c ⟨0, hd k⟩) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← E.matrixUnit_mul_same j b ⟨0, hd j⟩ b]; simp only [mul_assoc]
  map_add' x y := by ext i j a b; simp [mul_add, add_mul]
  commutes' a := by
    ext i j p q
    by_cases hij : i = j
    · subst hij
      rw [StandardGMA.BlockMatrix.algebraMap_entry_same]
      simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
        mul_one]
      by_cases hpq : p = q
      · subst hpq; rw [Matrix.diagonal_apply_eq, E.matrixUnit_mul_same]; rfl
      · rw [Matrix.diagonal_apply_ne _ hpq, E.matrixUnit_mul_of_ne_col i _ hpq, smul_zero]; rfl
    · rw [StandardGMA.BlockMatrix.algebraMap_entry_of_ne a hij]
      simp only [Matrix.of_apply, Matrix.zero_apply, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, smul_mul_assoc, mul_one, E.matrixUnit_mul_of_ne_idx hij, smul_zero]; rfl

theorem blockMatrixAlgEquiv_entry (x : R) (i j : Fin r) (a : Fin (d i)) (b : Fin (d j)) :
    ((E.blockMatrixAlgEquiv hd x).entry i j a b : R) =
      E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit j b ⟨0, hd j⟩ := by rfl

theorem blockMatrixAlgEquiv_traceLinearMap (x : R) :
    (E.toStandardGMA hd).toGMAStructure.traceLinearMap (E.blockMatrixAlgEquiv hd x) =
      E.traceLinearMap x := by
  rw [StandardGMA.toGMAStructure_traceLinearMap]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  change ∑ i : Fin r, ∑ a : Fin (d i),
      E.traceLinearMap (E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit i a ⟨0, hd i⟩) =
    E.traceLinearMap x
  calc
    (∑ i : Fin r, ∑ a : Fin (d i),
        E.traceLinearMap (E.matrixUnit i ⟨0, hd i⟩ a * x * E.matrixUnit i a ⟨0, hd i⟩))
        = ∑ i : Fin r, ∑ a : Fin (d i), E.traceLinearMap (E.matrixUnit i a a * x) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
            rw [E.traceLinearMap_mul_comm, ← mul_assoc, E.matrixUnit_mul_same]
    _ = E.traceLinearMap ((∑ i : Fin r, ∑ a : Fin (d i), E.matrixUnit i a a) * x) := by
          simp only [Finset.sum_mul, map_sum]
    _ = E.traceLinearMap x := by rw [E.sum_sum_matrixUnit_diag, one_mul]

theorem blockMatrixAlgEquiv_idem (i : Fin r) :
    E.blockMatrixAlgEquiv hd (E.idem i) = (E.toStandardGMA hd).toGMAStructure.idem i := by
  ext p q a b
  rw [blockMatrixAlgEquiv_entry, StandardGMA.toGMAStructure_idem,
    StandardGMA.BlockMatrix.diagIdem]
  by_cases hp : i = p
  · subst hp
    by_cases hq : i = q
    · subst hq
      rw [StandardGMA.BlockMatrix.blockSingle_entry_same, E.matrixUnit_mul_idem]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, E.matrixUnit_mul_same]
        change E.rankOneIdem hd i = (1 : A) • E.rankOneIdem hd i
        rw [one_smul]
      · rw [Matrix.diagonal_apply_ne _ hab, E.matrixUnit_mul_of_ne_col i _ hab]; rfl
    · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inr hq), Matrix.zero_apply,
        E.matrixUnit_mul_idem, E.matrixUnit_mul_of_ne_idx hq]; rfl
  · rw [StandardGMA.BlockMatrix.blockSingle_entry_of_ne (Or.inl hp), Matrix.zero_apply,
      ← E.matrixUnit_mul_idem p ⟨0, hd p⟩ a, mul_assoc (E.matrixUnit p _ a),
      E.completeOrthogonal.ortho (Ne.symm hp), mul_zero, zero_mul]; rfl

end StructuralIso

end GMAStructure

/-- Non-vacuity witness: the `2 × 2` congruence GMA `[[ℤ, ℤ], [2ℤ, ℤ]]` of type `![1, 1]` over `ℤ`
has trace ideal `I_{0,1} = (2) ⊊ ℤ` and nontrivial trace `Tr(1) = 2`. -/
theorem exists_nontrivial_congruence_gma_int :
    ∃ S : StandardGMA.{0, 0} ℤ ![1, 1],
      S.traceIdeal 0 1 = Ideal.span {(2 : ℤ)} ∧ S.toGMAStructure.traceLinearMap 1 = 2 := by
  let scale : Fin 2 → Fin 2 → Fin 2 → ℤ := fun i j k ↦
    if i = 0 ∧ j = 1 ∧ k = 0 then 2
    else if i = 1 ∧ j = 0 ∧ k = 1 then 2
    else 1
  let S : StandardGMA ℤ ![1, 1] :=
    { mod := fun _ _ ↦ ℤ
      addCommGroup := fun _ _ ↦ inferInstance
      module := fun _ _ ↦ inferInstance
      diagEquiv := fun _ ↦ LinearEquiv.refl ℤ ℤ
      mulMap := fun i j k ↦
        TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y ↦ scale i j k * x * y)
          (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring)
          (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul]; ring))
      one_mul := fun {i j} x ↦ by
        fin_cases i <;> fin_cases j <;> simp [scale]
      mul_one := fun {i j} x ↦ by
        fin_cases i <;> fin_cases j <;> simp [scale]
      mul_assoc := fun {i j k l} x y z ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp [scale] <;> ring
      mul_comm_diag := fun {i j} x y ↦ by
        fin_cases i <;> fin_cases j <;> simp [scale] <;> ring }
  refine ⟨S, ?_, ?_⟩
  · rw [S.traceIdeal_eq_span 0 1]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro a ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨x * y, by change (2 : ℤ) * x * y = 2 * (x * y); ring⟩
    · rw [Ideal.span_le]
      rintro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact Ideal.subset_span ⟨(1 : ℤ), (1 : ℤ), by change (2 : ℤ) * 1 * 1 = 2; norm_num⟩
  · rw [S.toGMAStructure.traceLinearMap_one]
    simp [Fin.sum_univ_two]

/-! ### 4. General Determinant Law Unipotence Identities -/

section GeneralDetLaw

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

/-- Commutativity of `D(1 + u * v)` for any determinant law `D` over any commutative `A`-algebra
`S`. -/
theorem eval_one_add_mul_comm (D : PolynomialLaw.DeterminantLaw A R d)
    (S : Type w) [CommRing S] [Algebra A S] (u v : S ⊗[A] R) :
    D.eval S (1 + u * v) = D.eval S (1 + v * u) := by
  have h := congrArg (Polynomial.eval (-1 : S)) ((D.baseChange S).charpolyRev_mul_comm u v)
  rw [PolynomialLaw.DeterminantLaw.eval_charpolyRev, PolynomialLaw.DeterminantLaw.eval_charpolyRev,
    PolynomialLaw.DeterminantLaw.ground_baseChange,
    PolynomialLaw.DeterminantLaw.ground_baseChange] at h
  simpa [neg_one_smul, sub_neg_eq_add] using h

/-- Unipotence invariance: for any determinant law `D`, any idempotent `e ∈ S ⊗[A] R`, and any
element `z ∈ S ⊗[A] R` with `e * z = z` and `z * e = 0`, one has `D.eval S (1 + z) = 1`. -/
theorem eval_one_add_offDiag_eq_one (D : PolynomialLaw.DeterminantLaw A R d)
    (S : Type w) [CommRing S] [Algebra A S] {e z : S ⊗[A] R}
    (he : e * e = e) (hez : e * z = z) (hze : z * e = 0) :
    D.eval S (1 + z) = 1 := by
  let L := LaurentPolynomial S
  let cS : S →ₐ[A] Polynomial S := (Polynomial.CAlgHom (R := S)).restrictScalars A
  let toL : Polynomial S →ₐ[A] L := (Polynomial.toLaurentAlg (R := S)).restrictScalars A
  let cL : S →ₐ[A] L := toL.comp cS
  let mapSL : (S ⊗[A] R) →ₐ[A] (L ⊗[A] R) := Algebra.TensorProduct.map cL (AlgHom.id A R)
  have hmapSL : ∀ w, mapSL w = cL.toLinearMap.rTensor R w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hr1 : ∀ {T₁ T₂ : Type w} [CommRing T₁] [Algebra A T₁] [CommRing T₂] [Algebra A T₂]
      (φ : T₁ →ₐ[A] T₂), φ.toLinearMap.rTensor R (1 : T₁ ⊗[A] R) = 1 := fun φ ↦ by
    change φ.toLinearMap.rTensor R ((1 : _) ⊗ₜ[A] (1 : R)) = (1 : _) ⊗ₜ[A] (1 : R); simp
  let eL := mapSL e; let zL := mapSL z
  have heL : eL * eL = eL := by rw [← map_mul, he]
  have hezL : eL * zL = zL := by rw [← map_mul, hez]
  have hzeL : zL * eL = 0 := by rw [← map_mul, hze, map_zero]
  let t : L := LaurentPolynomial.T 1; let ti : L := LaurentPolynomial.T (-1)
  have htti : t * ti = 1 := by
    change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = 1
    rw [← LaurentPolynomial.T_add]; simp
  have hidem_unit : ∀ a b : L, b * a = 1 → (a • eL + (1 - eL)) * (b • eL + (1 - eL)) = 1 := by
    intro a b hab
    have h1 : eL * (1 - eL) = 0 := by rw [mul_sub, mul_one, heL, sub_self]
    have h2 : (1 - eL) * eL = 0 := by rw [sub_mul, one_mul, heL, sub_self]
    have h3 : (1 - eL) * (1 - eL) = 1 - eL := by rw [mul_sub, mul_one, h2, sub_zero]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, heL, h1, h2, h3,
      smul_zero, add_zero, zero_add]
    rw [hab, one_smul]; abel
  let u := t • eL + (1 - eL); let v := ti • eL + (1 - eL)
  have huv : u * v = 1 := hidem_unit t ti (by rw [mul_comm, htti])
  have hvu : v * u = 1 := hidem_unit ti t htti
  have hconj : u * (1 + zL) * v = 1 + t • zL := by
    have huz : u * zL = t • zL := by
      simp only [u, add_mul, smul_mul_assoc, hezL, sub_mul, one_mul, sub_self, add_zero]
    have hzv : zL * v = zL := by
      simp only [v, mul_add, mul_smul_comm, hzeL, smul_zero, zero_add, mul_sub, mul_one, sub_zero]
    rw [mul_add (a := u), mul_one, add_mul, huv, mul_assoc, hzv, huz]
  let p : Polynomial S :=
    D.eval (Polynomial S) (1 + (Polynomial.X : Polynomial S) • cS.toLinearMap.rTensor R z)
  have hp_toL : toL p = D.eval L (1 + t • zL) := by
    rw [D.eval_isCompat toL]; congr 1; rw [map_add, hr1]; congr 1
    have hsmul : ∀ w : S ⊗[A] R,
        toL.toLinearMap.rTensor R ((Polynomial.X : Polynomial S) • cS.toLinearMap.rTensor R w) =
          t • cL.toLinearMap.rTensor R w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s r =>
        change toL (Polynomial.X * Polynomial.C s) ⊗ₜ[A] r = (t * toL (Polynomial.C s)) ⊗ₜ[A] r
        congr 1; rw [map_mul]; congr 1; exact Polynomial.toLaurent_X
      | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
    rw [hsmul z, ← hmapSL z]
  have hp_eq : p = Polynomial.C (D.eval S (1 + z)) := by
    have hinj : Function.Injective toL := fun f g hfg ↦ by
      simpa [toL] using congrArg LaurentPolynomial.trunc hfg
    apply hinj; rw [hp_toL, ← hconj, D.eval_conj ⟨u, v, huv, hvu⟩ (1 + zL)]
    change D.eval L (1 + zL) = cL (D.eval S (1 + z))
    rw [D.eval_isCompat cL, map_add, hr1, ← hmapSL z]
  have hev0 := congrArg (Polynomial.eval (0 : S)) hp_eq
  rw [Polynomial.eval_C] at hev0; rw [← hev0]
  let ev0 : Polynomial S →ₐ[A] S :=
    { Polynomial.evalRingHom (0 : S) with
      commutes' := fun a ↦ by
        change Polynomial.eval (0 : S) (Polynomial.C (algebraMap A S a)) = _; simp }
  change ev0 p = 1; rw [D.eval_isCompat ev0, map_add, hr1]
  have h0 : ∀ w : S ⊗[A] R,
      ev0.toLinearMap.rTensor R ((Polynomial.X : Polynomial S) • cS.toLinearMap.rTensor R w) = 0 :=
    fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s r =>
        change ev0 (Polynomial.X * Polynomial.C s) ⊗ₜ[A] r = 0
        have : ev0 (Polynomial.X * Polynomial.C s) = 0 := by
          change Polynomial.eval (0 : S) (Polynomial.X * Polynomial.C s) = 0; simp
        rw [this, TensorProduct.zero_tmul]
      | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  rw [h0 z, add_zero, D.eval_one]

/-- Symmetric unipotence invariance: if `e * e = e`, `e * z = 0`, and `z * e = z`, then
`D.eval S (1 + z) = 1`. -/
theorem eval_one_add_offDiag_eq_one_symm (D : PolynomialLaw.DeterminantLaw A R d)
    (S : Type w) [CommRing S] [Algebra A S] {e z : S ⊗[A] R}
    (he : e * e = e) (hez : e * z = 0) (hze : z * e = z) :
    D.eval S (1 + z) = 1 :=
  eval_one_add_offDiag_eq_one D S (e := 1 - e)
    (by rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero])
    (by rw [sub_mul, one_mul, hez, sub_zero]) (by rw [mul_sub, mul_one, hze, sub_self])

end GeneralDetLaw

end

end GeneralizedMatrixAlgebra
