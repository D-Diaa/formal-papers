module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinary Frobenius Unit-Root Hodge Splitting and CM Comparison on Unitary PEL Schemes

This file develops the classical algebraic theory of ordinary Frobenius unit-root Hodge splittings,
Dwork's matrix Riccati contraction over nilpotent bases, the ordinary CM unit-root vs.
anti-holomorphic comparison of Katz (1978, *Invent. Math.* 49, Section 4) and
Eischen--Harris--Li--Skinner (2020, *Forum Math. Pi* 8, e9, Section 3.2), differential jet
projection at ordinary CM points, and Lagrangian isotropy under unitary/symplectic PEL pairings
following Lan (2013, *LMS Monogr.* 36, Chapter 6).

## Mathematical Overview

1. **Complementary Hodge--Unit-Root Projector Pairs and Block Slope Splittings**:
   Complementary linear projector pairs `IsSplitPair`, internal direct-sum uniqueness, kernel-range
   duality, linear-equivalence conjugation, `R`-algebra base change, and concrete block projectors
   `hodgeSlopeMat S`, `unitSlopeMat S`, and `shearUnit S` on `Fin a ⊕ Fin b`.
2. **Ordinary Frobenius Block Endomorphisms and Dwork's Nilpotent Riccati Contraction**:
   `OrdFrobBlock R a b`, equivalence of unit-root graph stability with Dwork's matrix Riccati
   equation and `dworkStep F S = S`, shear triangularization, determinant factorization, Dwork's
   `I`-adic contraction law under `IsOrdModIdeal I F`, the **Katz--Dwork Existence and Uniqueness
   Theorem** for `iterDwork F m` when `I ^ m = ⊥`, quotient base-change compatibility, and
   invertibility of the restricted unit-root operator `F.subBlk * S + F.unitBlk.val`.
3. **Katz--EHLS Ordinary CM Comparison, Differential Jets, and Unitary PEL Isotropy**:
   `CmSplitEndo R a b` and `cmDiagMat α₁ α₂`, Sylvester block diagonalization when
   `IsUnit (α₁ - α₂)`, coincidence of `unitSlopeMat (iterDwork F m)` with `cmAntiProj` and of
   `slopeJetEval (iterDwork F m)` with the archimedean CM jet at ordinary CM points, and PEL
   Lagrangian isotropy `Sᵀ = S` under `stdPelForm R a`.
4. **Explicit Rank-`(2, 2)` Ground Producers and Sharpness Obstructions**:
   Closed non-scalar rank-`(2, 2)` producers over `ZMod 9` and `ZMod 25` exercising every field of
   `OrdFrobBlock` and `CmSplitEndo`, together with three sharpness obstructions.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties.DworkFrobenSplit

open scoped Matrix

/-! ### 1. Complementary Hodge--Unit-Root Projector Pairs on Modules -/

section ModuleProjectors

/-- A complementary pair `(πH, πU)` of `R`-linear endomorphisms on `H` decomposing the identity
into mutually orthogonal Hodge and unit-root projections. -/
def IsSplitPair {R : Type*} {H : Type*} [Semiring R] [AddCommMonoid H] [Module R H]
    (πH πU : H →ₗ[R] H) : Prop :=
  πH ∘ₗ πH = πH ∧ πH ∘ₗ πU = 0 ∧ πU ∘ₗ πH = 0 ∧ πH + πU = LinearMap.id

/-- In any complementary projector pair `(πH, πU)`, the second component `πU` is also idempotent. -/
theorem IsSplitPair.unit_idempotent {R : Type*} {H : Type*} [Semiring R] [AddCommMonoid H]
    [Module R H] {πH πU : H →ₗ[R] H} (h : IsSplitPair πH πU) : πU ∘ₗ πU = πU := by
  have hsum : πU ∘ₗ (πH + πU) = πU ∘ₗ LinearMap.id := congrArg (πU ∘ₗ ·) h.2.2.2
  rw [LinearMap.comp_add, h.2.2.1, zero_add, LinearMap.comp_id] at hsum
  exact hsum

/-- Complementary projector pairs are symmetric under swapping the Hodge and unit-root factors. -/
theorem IsSplitPair.symm {R : Type*} {H : Type*} [Semiring R] [AddCommMonoid H] [Module R H]
    {πH πU : H →ₗ[R] H} (h : IsSplitPair πH πU) : IsSplitPair πU πH := by
  refine ⟨h.unit_idempotent, h.2.2.1, h.2.1, ?_⟩
  rw [add_comm]
  exact h.2.2.2

/-- Pointwise internal decomposition `x = πH x + πU x` for any complementary projector pair. -/
theorem IsSplitPair.eq_add_apply {R : Type*} {H : Type*} [Semiring R] [AddCommMonoid H]
    [Module R H] {πH πU : H →ₗ[R] H} (h : IsSplitPair πH πU) (x : H) : πH x + πU x = x := by
  have hx := LinearMap.congr_fun h.2.2.2 x
  simpa only [LinearMap.add_apply, LinearMap.id_apply] using hx

/-- Uniqueness of the internal direct-sum decomposition `x = xH + xU` with `xH ∈ range πH` and
`xU ∈ range πU`. -/
theorem IsSplitPair.unique_decomp {R : Type*} {H : Type*} [Semiring R] [AddCommMonoid H]
    [Module R H] {πH πU : H →ₗ[R] H} (h : IsSplitPair πH πU) {x xH xU : H}
    (hxH : xH ∈ LinearMap.range πH) (hxU : xU ∈ LinearMap.range πU) (hx : xH + xU = x) :
    xH = πH x ∧ xU = πU x := by
  rcases hxH with ⟨yH, rfl⟩
  rcases hxU with ⟨yU, rfl⟩
  have hHH : πH (πH yH) = πH yH := LinearMap.congr_fun h.1 yH
  have hHU : πH (πU yU) = 0 := LinearMap.congr_fun h.2.1 yU
  have hUH : πU (πH yH) = 0 := LinearMap.congr_fun h.2.2.1 yH
  have hUU : πU (πU yU) = πU yU := LinearMap.congr_fun h.unit_idempotent yU
  refine ⟨?_, ?_⟩
  · rw [← hx, map_add, hHH, hHU, add_zero]
  · rw [← hx, map_add, hUH, hUU, zero_add]

/-- Every idempotent `R`-linear endomorphism `πH` induces `IsSplitPair πH (id - πH)`. -/
theorem isSplitPair_of_idempotent {R : Type*} {H : Type*} [Ring R] [AddCommGroup H] [Module R H]
    (πH : H →ₗ[R] H) (hπ : πH ∘ₗ πH = πH) : IsSplitPair πH (LinearMap.id - πH) := by
  refine ⟨hπ, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_sub, LinearMap.comp_id, hπ, sub_self]
  · rw [LinearMap.sub_comp, LinearMap.id_comp, hπ, sub_self]
  · abel

/-- For a complementary projector pair over a ring, `range πU = ker πH`. -/
theorem IsSplitPair.range_unit_eq_ker_hodge {R : Type*} {H : Type*} [Ring R] [AddCommGroup H]
    [Module R H] {πH πU : H →ₗ[R] H} (h : IsSplitPair πH πU) :
    LinearMap.range πU = LinearMap.ker πH := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun h.2.1 y
  · intro hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨x, ?_⟩
    have hsum := h.eq_add_apply x
    rw [hx, zero_add] at hsum
    exact hsum

/-- For a complementary projector pair over a ring, `range πH = ker πU`. -/
theorem IsSplitPair.range_hodge_eq_ker_unit {R : Type*} {H : Type*} [Ring R] [AddCommGroup H]
    [Module R H] {πH πU : H →ₗ[R] H} (h : IsSplitPair πH πU) :
    LinearMap.range πH = LinearMap.ker πU := h.symm.range_unit_eq_ker_hodge

private theorem conj_linearEquiv_comp {R : Type*} {H H' : Type*} [Semiring R] [AddCommMonoid H]
    [AddCommMonoid H'] [Module R H] [Module R H'] (e : H ≃ₗ[R] H') (f g : H →ₗ[R] H) :
    (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) ∘ₗ (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap) =
      e.toLinearMap ∘ₗ (f ∘ₗ g) ∘ₗ e.symm.toLinearMap := by
  ext x
  simp

/-- Conjugation of a complementary projector pair by `e : H ≃ₗ[R] H'` preserves `IsSplitPair`. -/
theorem IsSplitPair.conj_linearEquiv {R : Type*} {H H' : Type*} [Semiring R] [AddCommMonoid H]
    [AddCommMonoid H'] [Module R H] [Module R H'] (e : H ≃ₗ[R] H') {πH πU : H →ₗ[R] H}
    (h : IsSplitPair πH πU) :
    IsSplitPair (e.toLinearMap ∘ₗ πH ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ πU ∘ₗ e.symm.toLinearMap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conj_linearEquiv_comp, h.1]
  · rw [conj_linearEquiv_comp, h.2.1, LinearMap.zero_comp, LinearMap.comp_zero]
  · rw [conj_linearEquiv_comp, h.2.2.1, LinearMap.zero_comp, LinearMap.comp_zero]
  · ext x
    have hx := h.eq_add_apply (e.symm x)
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [← map_add, hx, e.apply_symm_apply]

/-- Scalar extension `LinearMap.baseChange A` along any `R`-algebra `A` preserves `IsSplitPair`. -/
theorem IsSplitPair.baseChange {R : Type*} (A : Type*) {H : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid H] [Module R H] {πH πU : H →ₗ[R] H}
    (h : IsSplitPair πH πU) :
    IsSplitPair (πH.baseChange A) (πU.baseChange A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.baseChange_comp, h.1]
  · rw [← LinearMap.baseChange_comp, h.2.1, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, h.2.2.1, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_add, h.2.2.2, LinearMap.baseChange_id]

end ModuleProjectors

/-! ### 2. Block Slope Projectors and Shear Conjugation on `Fin a ⊕ Fin b` -/

section BlockSlopeProjectors

/-- Concrete block Hodge projector `[[1, -S], [0, 0]]` on `Fin a ⊕ Fin b` attached to `S`. -/
def hodgeSlopeMat {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks 1 (-S) 0 0

/-- Concrete block unit-root graph projector `[[0, S], [0, 1]]` on `Fin a ⊕ Fin b`. -/
def unitSlopeMat {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks 0 S 0 1

/-- Upper-triangular unipotent change-of-basis unit `[[1, S], [0, 1]]` in
`Matrix.GeneralLinearGroup (Fin a ⊕ Fin b) R` with explicit inverse `[[1, -S], [0, 1]]`. -/
def shearUnit {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    Matrix.GeneralLinearGroup (Fin a ⊕ Fin b) R where
  val := Matrix.fromBlocks 1 S 0 1
  inv := Matrix.fromBlocks 1 (-S) 0 1
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.mul_one,
      neg_add_cancel, Matrix.zero_mul, neg_zero, zero_add, Matrix.fromBlocks_one]
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, add_neg_cancel,
      Matrix.zero_mul, zero_add, Matrix.fromBlocks_one]

/-- Underlying block matrix of the unipotent shear unit `shearUnit S`. -/
theorem shearUnit_val {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    (shearUnit S).val = Matrix.fromBlocks 1 S 0 1 := rfl

/-- Explicit block matrix of the inverse `(shearUnit S)⁻¹`. -/
theorem shearUnit_inv_val {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    (shearUnit S)⁻¹.val = Matrix.fromBlocks 1 (-S) 0 1 := rfl

/-- The shear map `S ↦ shearUnit S` sends `0` to the identity element of `GL`. -/
@[scoped simp] theorem shearUnit_zero (R : Type*) [Ring R] (a b : ℕ) :
    shearUnit (0 : Matrix (Fin a) (Fin b) R) = 1 := by
  ext i j
  change Matrix.fromBlocks 1 (0 : Matrix (Fin a) (Fin b) R) 0 1 i j =
    (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) i j
  rw [Matrix.fromBlocks_one]

/-- The shear map `S ↦ shearUnit S` converts matrix addition into group multiplication in `GL`. -/
theorem shearUnit_add {R : Type*} [Ring R] {a b : ℕ} (S₁ S₂ : Matrix (Fin a) (Fin b) R) :
    shearUnit (S₁ + S₂) = shearUnit S₁ * shearUnit S₂ := by
  apply Units.ext
  change Matrix.fromBlocks 1 (S₁ + S₂) 0 1 =
    Matrix.fromBlocks 1 S₁ 0 1 * Matrix.fromBlocks 1 S₂ 0 1
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.zero_mul, zero_add]
  rw [add_comm S₂ S₁]

/-- Exact idempotence of the block Hodge slope projector `hodgeSlopeMat S`. -/
@[scoped simp] theorem hodgeSlopeMat_mul_self {R : Type*} [Ring R] {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) R) : hodgeSlopeMat S * hodgeSlopeMat S = hodgeSlopeMat S := by
  simp only [hodgeSlopeMat, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, neg_zero,
    add_zero, Matrix.mul_neg, Matrix.zero_mul]

/-- Exact idempotence of the block unit-root graph projector `unitSlopeMat S`. -/
@[scoped simp] theorem unitSlopeMat_mul_self {R : Type*} [Ring R] {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) R) : unitSlopeMat S * unitSlopeMat S = unitSlopeMat S := by
  simp only [unitSlopeMat, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.mul_one, zero_add]

/-- Orthogonality `hodgeSlopeMat S * unitSlopeMat S = 0`. -/
@[scoped simp] theorem hodgeSlopeMat_mul_unitSlopeMat {R : Type*} [Ring R] {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) R) : hodgeSlopeMat S * unitSlopeMat S = 0 := by
  simp only [hodgeSlopeMat, unitSlopeMat, Matrix.fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_zero, add_zero, Matrix.mul_one, add_neg_cancel, Matrix.zero_mul,
    Matrix.fromBlocks_zero]

/-- Orthogonality `unitSlopeMat S * hodgeSlopeMat S = 0`. -/
@[scoped simp] theorem unitSlopeMat_mul_hodgeSlopeMat {R : Type*} [Ring R] {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) R) : unitSlopeMat S * hodgeSlopeMat S = 0 := by
  simp only [hodgeSlopeMat, unitSlopeMat, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_zero, Matrix.fromBlocks_zero]

/-- Completeness `hodgeSlopeMat S + unitSlopeMat S = 1` of the block slope projectors. -/
@[scoped simp] theorem hodgeSlopeMat_add_unitSlopeMat {R : Type*} [Ring R] {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) R) : hodgeSlopeMat S + unitSlopeMat S = 1 := by
  simp only [hodgeSlopeMat, unitSlopeMat, Matrix.fromBlocks_add, add_zero, zero_add,
    neg_add_cancel, Matrix.fromBlocks_one]

/-- The trace of `hodgeSlopeMat S` equals the Hodge rank `(a : R)`, independent of `S`. -/
theorem trace_hodgeSlopeMat {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    (hodgeSlopeMat S).trace = (a : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, hodgeSlopeMat, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero,
    add_zero]
  change (1 : Matrix (Fin a) (Fin a) R).trace = (a : R)
  rw [Matrix.trace_one, Fintype.card_fin]

/-- The trace of `unitSlopeMat S` equals the unit-root rank `(b : R)`, independent of `S`. -/
theorem trace_unitSlopeMat {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    (unitSlopeMat S).trace = (b : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, unitSlopeMat, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero,
    zero_add]
  change (1 : Matrix (Fin b) (Fin b) R).trace = (b : R)
  rw [Matrix.trace_one, Fintype.card_fin]

/-- Conjugating `[[1, 0], [0, 0]]` by `shearUnit S` yields `hodgeSlopeMat S`. -/
theorem shearUnit_conj_hodge {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    (shearUnit S).val * Matrix.fromBlocks 1 0 0 0 * (shearUnit S)⁻¹.val = hodgeSlopeMat S := by
  simp only [shearUnit_val, shearUnit_inv_val, hodgeSlopeMat, Matrix.fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_neg, neg_zero]

/-- Conjugating `[[0, 0], [0, 1]]` by `shearUnit S` yields `unitSlopeMat S`. -/
theorem shearUnit_conj_unit {R : Type*} [Ring R] {a b : ℕ} (S : Matrix (Fin a) (Fin b) R) :
    (shearUnit S).val * Matrix.fromBlocks 0 0 0 1 * (shearUnit S)⁻¹.val = unitSlopeMat S := by
  simp only [shearUnit_val, shearUnit_inv_val, unitSlopeMat, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, Matrix.mul_one, zero_add, Matrix.zero_mul]

/-- Over a commutative ring `R`, `hodgeSlopeMat S` and `unitSlopeMat S` induce a complementary
projector pair on `(Fin a ⊕ Fin b) → R`. -/
theorem isSplitPair_slopeToLin {R : Type*} [CommRing R] {a b : ℕ}
    (S : Matrix (Fin a) (Fin b) R) :
    IsSplitPair (Matrix.toLin' (hodgeSlopeMat S)) (Matrix.toLin' (unitSlopeMat S)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.toLin'_mul, hodgeSlopeMat_mul_self]
  · rw [← Matrix.toLin'_mul, hodgeSlopeMat_mul_unitSlopeMat, map_zero]
  · rw [← Matrix.toLin'_mul, unitSlopeMat_mul_hodgeSlopeMat, map_zero]
  · rw [← map_add, hodgeSlopeMat_add_unitSlopeMat, Matrix.toLin'_one]

private theorem map_one_fin {n : ℕ} {R R' : Type*} [Ring R] [Ring R'] (f : R →+* R') :
    (1 : Matrix (Fin n) (Fin n) R).map f = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

/-- Ring-homomorphism base change commutes with `hodgeSlopeMat`. -/
theorem map_hodgeSlopeMat {R R' : Type*} [Ring R] [Ring R'] {a b : ℕ} (f : R →+* R')
    (S : Matrix (Fin a) (Fin b) R) :
    (hodgeSlopeMat S).map f = hodgeSlopeMat (S.map f) := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · exact congrFun (congrFun (map_one_fin f) i) j
    · simp [hodgeSlopeMat]
  · rcases j with j | j
    · simp [hodgeSlopeMat]
    · simp [hodgeSlopeMat]

/-- Ring-homomorphism base change commutes with `unitSlopeMat`. -/
theorem map_unitSlopeMat {R R' : Type*} [Ring R] [Ring R'] {a b : ℕ} (f : R →+* R')
    (S : Matrix (Fin a) (Fin b) R) :
    (unitSlopeMat S).map f = unitSlopeMat (S.map f) := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp [unitSlopeMat]
    · simp [unitSlopeMat]
  · rcases j with j | j
    · simp [unitSlopeMat]
    · exact congrFun (congrFun (map_one_fin f) i) j

end BlockSlopeProjectors

/-! ### 3. Ordinary PEL Frobenius Block Endomorphisms and Dwork's Riccati Contraction -/

/-- Block decomposition of an ordinary Frobenius operator of signature `(a, b)` over `R`, storing
the Hodge `(0, 0)` block `hodgeBlk`, the Kodaira--Spencer / Serre--Tate `(0, 1)` block `offBlk`,
the subdiagonal `(1, 0)` block `subBlk`, and the invertible `(1, 1)` unit-root block `unitBlk` in
`Matrix.GeneralLinearGroup (Fin b) R`. -/
@[scoped ext]
structure OrdFrobBlock (R : Type*) [Ring R] (a b : ℕ) where
  /-- `(0, 0)` Hodge block of Frobenius, divisible by the uniformizer in the ordinary locus. -/
  hodgeBlk : Matrix (Fin a) (Fin a) R
  /-- `(0, 1)` Kodaira--Spencer / Serre--Tate off-diagonal block of Frobenius. -/
  offBlk : Matrix (Fin a) (Fin b) R
  /-- `(1, 0)` subdiagonal block of Frobenius. -/
  subBlk : Matrix (Fin b) (Fin a) R
  /-- Invertible `(1, 1)` unit-root block of Frobenius in `GL (Fin b) R`. -/
  unitBlk : Matrix.GeneralLinearGroup (Fin b) R

/-- Canonical trivial ordinary Frobenius block with zero nilpotent blocks and identity unit. -/
scoped instance instInhabitedFrob (R : Type*) [Ring R] (a b : ℕ) :
    Inhabited (OrdFrobBlock R a b) := ⟨⟨0, 0, 0, 1⟩⟩

/-- Full `(Fin a ⊕ Fin b) × (Fin a ⊕ Fin b)` Frobenius matrix assembled from an `OrdFrobBlock`. -/
def fullFrobMat {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks F.hodgeBlk F.offBlk F.subBlk F.unitBlk.val

/-- Single step of Dwork's quadratic matrix Riccati operator
`S ↦ (D * S + B - S * C * S) * A⁻¹`, using the genuine group inverse in `GL (Fin b) R`. -/
def dworkStep {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b)
    (S : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) R :=
  (F.hodgeBlk * S + F.offBlk - S * F.subBlk * S) *
    (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin b) R).val

/-- Iterated Dwork lift `S_0 = 0`, `S_{k+1} = dworkStep F S_k` approximating the unit-root slope. -/
def iterDwork {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b) (k : ℕ) :
    Matrix (Fin a) (Fin b) R :=
  match k with
  | 0 => 0
  | k + 1 => dworkStep F (iterDwork F k)

/-- Ordinariness modulo an ideal `I : Ideal R`: every entry of `F.hodgeBlk` and `F.subBlk` lies
in `I`, while `F.unitBlk` is already an invertible element of `GL (Fin b) R`. -/
def IsOrdModIdeal {R : Type*} [CommRing R] {a b : ℕ} (I : Ideal R)
    (F : OrdFrobBlock R a b) : Prop :=
  (∀ i j, F.hodgeBlk i j ∈ I) ∧ (∀ i j, F.subBlk i j ∈ I)

/-- Pushforward of an ordinary Frobenius block along a ring homomorphism `f : R →+* R'`. -/
def mapOrdFrob {R R' : Type*} [Ring R] [Ring R'] {a b : ℕ} (f : R →+* R')
    (F : OrdFrobBlock R a b) : OrdFrobBlock R' a b where
  hodgeBlk := F.hodgeBlk.map f
  offBlk := F.offBlk.map f
  subBlk := F.subBlk.map f
  unitBlk :=
    { val := F.unitBlk.val.map f
      inv := (F.unitBlk⁻¹).val.map f
      val_inv := by
        rw [← Matrix.map_mul, Units.mul_inv]
        exact map_one_fin f
      inv_val := by
        rw [← Matrix.map_mul, Units.inv_mul]
        exact map_one_fin f }

/-- Zeroth Dwork iterate vanishes identically. -/
@[scoped simp] theorem iterDwork_zero {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b) :
    iterDwork F 0 = 0 := rfl

/-- Successor step of `iterDwork` applies `dworkStep F`. -/
@[scoped simp] theorem iterDwork_succ {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b)
    (k : ℕ) : iterDwork F (k + 1) = dworkStep F (iterDwork F k) := rfl

/-- First Dwork iterate `dworkStep F 0` equals `F.offBlk * (F.unitBlk⁻¹).val`. -/
theorem dworkStep_zero {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b) :
    dworkStep F 0 = F.offBlk * (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin b) R).val := by
  simp only [dworkStep, Matrix.mul_zero, zero_add, Matrix.zero_mul, sub_zero]

/-- Block formula for `hodgeSlopeMat S * fullFrobMat F * unitSlopeMat S`. -/
theorem hodgeSlopeMat_mul_fullFrobMat_mul_unitSlopeMat {R : Type*} [Ring R] {a b : ℕ}
    (F : OrdFrobBlock R a b) (S : Matrix (Fin a) (Fin b) R) :
    hodgeSlopeMat S * fullFrobMat F * unitSlopeMat S =
      Matrix.fromBlocks 0
        (F.hodgeBlk * S + F.offBlk - S * F.subBlk * S - S * F.unitBlk.val) 0 0 := by
  simp only [hodgeSlopeMat, fullFrobMat, unitSlopeMat, Matrix.fromBlocks_multiply, Matrix.one_mul,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_one]
  congr 1
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **Fundamental Unit-Root Graph Stability Equivalence (Riccati Form)**: `range (unitSlopeMat S)`
is stable under `fullFrobMat F` if and only if `S` satisfies Dwork's matrix Riccati equation. -/
theorem unitSlope_stable_iff_riccati {R : Type*} [Ring R] {a b : ℕ}
    (F : OrdFrobBlock R a b) (S : Matrix (Fin a) (Fin b) R) :
    hodgeSlopeMat S * fullFrobMat F * unitSlopeMat S = 0 ↔
      F.hodgeBlk * S + F.offBlk - S * F.subBlk * S = S * F.unitBlk.val := by
  rw [hodgeSlopeMat_mul_fullFrobMat_mul_unitSlopeMat, ← Matrix.fromBlocks_zero,
    Matrix.fromBlocks_inj]
  simp only [true_and, and_true, sub_eq_zero]

/-- **Fundamental Unit-Root Stability Equivalence (Fixed-Point Form)**: `range (unitSlopeMat S)`
is stable under `fullFrobMat F` if and only if `S` is a fixed point of `dworkStep F`. -/
theorem unitSlope_stable_iff_dworkStep {R : Type*} [Ring R] {a b : ℕ}
    (F : OrdFrobBlock R a b) (S : Matrix (Fin a) (Fin b) R) :
    hodgeSlopeMat S * fullFrobMat F * unitSlopeMat S = 0 ↔ dworkStep F S = S := by
  rw [unitSlope_stable_iff_riccati]
  constructor
  · intro h
    rw [dworkStep, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · intro h
    have hmul := congrArg (· * F.unitBlk.val) h
    rw [dworkStep, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at hmul
    exact hmul

/-- Conjugating `fullFrobMat F` by `shearUnit S` exhibits the Riccati defect in the `(0, 1)` block
and the restricted unit-root operator `F.subBlk * S + F.unitBlk.val` in the `(1, 1)` block. -/
theorem shearUnit_conj_fullFrobMat {R : Type*} [Ring R] {a b : ℕ} (F : OrdFrobBlock R a b)
    (S : Matrix (Fin a) (Fin b) R) :
    (shearUnit S)⁻¹.val * fullFrobMat F * (shearUnit S).val =
      Matrix.fromBlocks (F.hodgeBlk - S * F.subBlk)
        (F.hodgeBlk * S + F.offBlk - S * F.subBlk * S - S * F.unitBlk.val)
        F.subBlk (F.subBlk * S + F.unitBlk.val) := by
  simp only [shearUnit_inv_val, fullFrobMat, shearUnit_val, Matrix.fromBlocks_multiply,
    Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero,
    Matrix.mul_one]
  congr 1
  · abel
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel

/-- Whenever `S` stabilizes the unit-root subspace, `(fullFrobMat F).det` factors into the Hodge
quotient determinant times `(F.subBlk * S + F.unitBlk.val).det`. -/
theorem det_fullFrobMat_of_stable {R : Type*} [CommRing R] {a b : ℕ} (F : OrdFrobBlock R a b)
    (S : Matrix (Fin a) (Fin b) R)
    (hS : hodgeSlopeMat S * fullFrobMat F * unitSlopeMat S = 0) :
    (fullFrobMat F).det =
      (F.hodgeBlk - S * F.subBlk).det * (F.subBlk * S + F.unitBlk.val).det := by
  have hric : F.hodgeBlk * S + F.offBlk - S * F.subBlk * S - S * F.unitBlk.val = 0 :=
    sub_eq_zero.mpr ((unitSlope_stable_iff_riccati F S).mp hS)
  have hconj := congrArg Matrix.det (shearUnit_conj_fullFrobMat F S)
  rw [hric, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul, Matrix.det_mul, mul_comm,
    ← mul_assoc, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul] at hconj
  exact hconj

/-- Whenever `S` stabilizes the unit-root graph projector, `fullFrobMat F * unitSlopeMat S`
factors through `unitSlopeMat S` with restricted `(1, 1)` block `F.subBlk * S + F.unitBlk.val`. -/
theorem fullFrobMat_mul_unitSlopeMat_of_stable {R : Type*} [Ring R] {a b : ℕ}
    (F : OrdFrobBlock R a b) (S : Matrix (Fin a) (Fin b) R)
    (hS : hodgeSlopeMat S * fullFrobMat F * unitSlopeMat S = 0) :
    fullFrobMat F * unitSlopeMat S =
      unitSlopeMat S * Matrix.fromBlocks 0 0 0 (F.subBlk * S + F.unitBlk.val) := by
  have hric : F.hodgeBlk * S + F.offBlk = S * F.subBlk * S + S * F.unitBlk.val := by
    have hr := (unitSlope_stable_iff_riccati F S).mp hS
    calc
      F.hodgeBlk * S + F.offBlk
        = (F.hodgeBlk * S + F.offBlk - S * F.subBlk * S) + S * F.subBlk * S := by abel
      _ = S * F.unitBlk.val + S * F.subBlk * S := by rw [hr]
      _ = S * F.subBlk * S + S * F.unitBlk.val := by abel
  simp only [fullFrobMat, unitSlopeMat, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero,
    Matrix.mul_one, zero_add, Matrix.one_mul]
  congr 1
  rw [hric, Matrix.mul_add, Matrix.mul_assoc]

private theorem mat_mul_mem_mul {m n p R : Type*} [Fintype n] [CommRing R] {I J : Ideal R}
    {A : Matrix m n R} {B : Matrix n p R} (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ J) :
    ∀ i j, (A * B) i j ∈ I * J := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem (I * J) fun k _ ↦ Ideal.mul_mem_mul (hA i k) (hB k j)

private theorem mat_mul_mem_left {m n p R : Type*} [Fintype n] [CommRing R] {I : Ideal R}
    (A : Matrix m n R) {B : Matrix n p R} (hB : ∀ i j, B i j ∈ I) :
    ∀ i j, (A * B) i j ∈ I := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem I fun k _ ↦ Ideal.mul_mem_left I (A i k) (hB k j)

private theorem mat_mul_mem_right {m n p R : Type*} [Fintype n] [CommRing R] {I : Ideal R}
    {A : Matrix m n R} (hA : ∀ i j, A i j ∈ I) (B : Matrix n p R) :
    ∀ i j, (A * B) i j ∈ I := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem I fun k _ ↦ Ideal.mul_mem_right (B k j) I (hA i k)

/-- **Dwork's `I`-adic Contraction Lemma**: if `F` is ordinary modulo `I` and `S₁ - S₂` has
entries in `J`, then `dworkStep F S₁ - dworkStep F S₂` has every entry in `I * J`. -/
theorem dworkStep_sub_mem_mul {R : Type*} [CommRing R] {a b : ℕ} {I J : Ideal R}
    {F : OrdFrobBlock R a b} (hF : IsOrdModIdeal I F) {S₁ S₂ : Matrix (Fin a) (Fin b) R}
    (hS : ∀ i j, (S₁ - S₂) i j ∈ J) :
    ∀ i j, (dworkStep F S₁ - dworkStep F S₂) i j ∈ I * J := by
  have hdiff : dworkStep F S₁ - dworkStep F S₂ =
      (F.hodgeBlk * (S₁ - S₂) - (S₁ - S₂) * F.subBlk * S₁ - S₂ * F.subBlk * (S₁ - S₂)) *
        (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin b) R).val := by
    simp only [dworkStep, ← Matrix.sub_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : ∀ i j, (F.hodgeBlk * (S₁ - S₂)) i j ∈ I * J := mat_mul_mem_mul hF.1 hS
  have h2a : ∀ i j, ((S₁ - S₂) * F.subBlk) i j ∈ I * J := fun i j ↦ by
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem (I * J) fun k _ ↦ ?_
    rw [mul_comm ((S₁ - S₂) i k)]
    exact Ideal.mul_mem_mul (hF.2 k j) (hS i k)
  have h2 : ∀ i j, ((S₁ - S₂) * F.subBlk * S₁) i j ∈ I * J := mat_mul_mem_right h2a S₁
  have h3 : ∀ i j, (S₂ * F.subBlk * (S₁ - S₂)) i j ∈ I * J :=
    mat_mul_mem_mul (mat_mul_mem_left S₂ hF.2) hS
  have hcomb : ∀ i j,
      (F.hodgeBlk * (S₁ - S₂) - (S₁ - S₂) * F.subBlk * S₁ - S₂ * F.subBlk * (S₁ - S₂)) i j ∈
        I * J := fun i j ↦
    Submodule.sub_mem (I * J) (Submodule.sub_mem (I * J) (h1 i j) (h2 i j)) (h3 i j)
  rw [hdiff]
  exact mat_mul_mem_right hcomb (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin b) R).val

/-- Consecutive Dwork iterates satisfy `iterDwork F (k + 1) - iterDwork F k ∈ M_{a×b}(I ^ k)`. -/
theorem iterDwork_succ_sub_mem_pow {R : Type*} [CommRing R] {a b : ℕ} {I : Ideal R}
    {F : OrdFrobBlock R a b} (hF : IsOrdModIdeal I F) (k : ℕ) :
    ∀ i j, (iterDwork F (k + 1) - iterDwork F k) i j ∈ I ^ k := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    intro i j
    rw [pow_succ']
    exact dworkStep_sub_mem_mul hF ih i j

/-- **Katz--Dwork Existence Theorem**: when `IsOrdModIdeal I F` and `I ^ m = ⊥`, `iterDwork F m`
is a fixed point of `dworkStep F` and stabilizes the unit-root subspace under `fullFrobMat F`. -/
theorem iterDwork_fixed_and_stable {R : Type*} [CommRing R] {a b : ℕ} {I : Ideal R}
    {F : OrdFrobBlock R a b} (hF : IsOrdModIdeal I F) {m : ℕ} (hnil : I ^ m = ⊥) :
    dworkStep F (iterDwork F m) = iterDwork F m ∧
      hodgeSlopeMat (iterDwork F m) * fullFrobMat F * unitSlopeMat (iterDwork F m) = 0 := by
  have hfixed : dworkStep F (iterDwork F m) = iterDwork F m := by
    ext i j
    have hmem := iterDwork_succ_sub_mem_pow hF m i j
    rw [hnil, Submodule.mem_bot, iterDwork_succ, Matrix.sub_apply, sub_eq_zero] at hmem
    exact hmem
  exact ⟨hfixed, (unitSlope_stable_iff_dworkStep F (iterDwork F m)).mpr hfixed⟩

/-- **Katz--Dwork Uniqueness Theorem**: whenever `IsOrdModIdeal I F` and `I ^ m = ⊥`, any slope
matrix `S'` stabilizing the unit-root subspace under `fullFrobMat F` equals `iterDwork F m`. -/
theorem unique_slope_of_unitSlope_stable {R : Type*} [CommRing R] {a b : ℕ} {I : Ideal R}
    {F : OrdFrobBlock R a b} (hF : IsOrdModIdeal I F) {m : ℕ} (hnil : I ^ m = ⊥)
    {S' : Matrix (Fin a) (Fin b) R}
    (hS' : hodgeSlopeMat S' * fullFrobMat F * unitSlopeMat S' = 0) :
    S' = iterDwork F m := by
  have hfix : dworkStep F S' = S' := (unitSlope_stable_iff_dworkStep F S').mp hS'
  have hpow : ∀ k : ℕ, ∀ i j, (S' - iterDwork F k) i j ∈ I ^ k := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro i j
      rw [iterDwork_succ, ← hfix, pow_succ']
      exact dworkStep_sub_mem_mul hF ih i j
  ext i j
  have hm := hpow m i j
  rw [hnil, Submodule.mem_bot, Matrix.sub_apply, sub_eq_zero] at hm
  exact hm

/-- Pushforward along a ring homomorphism commutes with `fullFrobMat`. -/
theorem fullFrobMat_mapOrdFrob {R R' : Type*} [Ring R] [Ring R'] {a b : ℕ} (f : R →+* R')
    (F : OrdFrobBlock R a b) :
    fullFrobMat (mapOrdFrob f F) = (fullFrobMat F).map f := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · rfl
    · rfl
  · rcases j with j | j
    · rfl
    · rfl

private theorem map_add_matrix {m n R R' : Type*} [Ring R] [Ring R'] (f : R →+* R')
    (M N : Matrix m n R) : (M + N).map f = M.map f + N.map f := by
  ext i j
  simp

private theorem map_sub_matrix {m n R R' : Type*} [Ring R] [Ring R'] (f : R →+* R')
    (M N : Matrix m n R) : (M - N).map f = M.map f - N.map f := by
  ext i j
  simp

/-- Pushforward along a ring homomorphism `f : R →+* R'` commutes with `dworkStep`. -/
theorem dworkStep_mapOrdFrob {R R' : Type*} [Ring R] [Ring R'] {a b : ℕ} (f : R →+* R')
    (F : OrdFrobBlock R a b) (S : Matrix (Fin a) (Fin b) R) :
    dworkStep (mapOrdFrob f F) (S.map f) = (dworkStep F S).map f := by
  simp only [dworkStep, mapOrdFrob, Matrix.map_mul, map_sub_matrix, map_add_matrix]
  rfl

/-- Pushforward along any ring homomorphism `f : R →+* R'` commutes with all Dwork iterates. -/
theorem iterDwork_mapOrdFrob {R R' : Type*} [Ring R] [Ring R'] {a b : ℕ} (f : R →+* R')
    (F : OrdFrobBlock R a b) (k : ℕ) :
    iterDwork (mapOrdFrob f F) k = (iterDwork F k).map f := by
  induction k with
  | zero =>
    ext i j
    simp
  | succ k ih =>
    rw [iterDwork_succ, iterDwork_succ, ih, dworkStep_mapOrdFrob]

/-- Reduction compatibility under quotient homomorphisms `Ideal.Quotient.mk J : R →+* R ⧸ J`. -/
theorem iterDwork_quotient {R : Type*} [CommRing R] {a b : ℕ} (J : Ideal R)
    (F : OrdFrobBlock R a b) (k : ℕ) :
    (iterDwork F k).map (Ideal.Quotient.mk J) =
      iterDwork (mapOrdFrob (Ideal.Quotient.mk J) F) k :=
  (iterDwork_mapOrdFrob (Ideal.Quotient.mk J) F k).symm

private theorem geom_mul_one_sub {S : Type*} [Ring S] (N : S) (m : ℕ) :
    (1 - N) * (∑ k ∈ Finset.range m, N ^ k) = 1 - N ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private theorem one_sub_mul_geom {S : Type*} [Ring S] (N : S) (m : ℕ) :
    (∑ k ∈ Finset.range m, N ^ k) * (1 - N) = 1 - N ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private theorem mat_pow_mem_pow {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {I : Ideal R} {N : Matrix n n R} (hN : ∀ i j, N i j ∈ I) :
    ∀ k : ℕ, 1 ≤ k → ∀ i j, (N ^ k) i j ∈ I ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h0 | hpos
    · have hk0 : k = 0 := by omega
      subst hk0
      intro i j
      rw [Nat.zero_add, pow_one, pow_one]
      exact hN i j
    · have hk1 : 1 ≤ k := by omega
      intro i j
      rw [pow_succ', pow_succ']
      exact mat_mul_mem_mul hN (ih hk1) i j

/-- **Invertibility of the Restricted Unit-Root Frobenius Operator**: whenever `IsOrdModIdeal I F`
and `I ^ m = ⊥`, for any slope `S`, `F.subBlk * S + F.unitBlk.val` is a two-sided matrix unit. -/
theorem isUnit_restricted_unitRoot {R : Type*} [CommRing R] {a b : ℕ} {I : Ideal R}
    {F : OrdFrobBlock R a b} (hF : IsOrdModIdeal I F) {m : ℕ} (hnil : I ^ m = ⊥)
    (S : Matrix (Fin a) (Fin b) R) :
    IsUnit (F.subBlk * S + F.unitBlk.val) := by
  let Ainv : Matrix (Fin b) (Fin b) R := (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin b) R).val
  let N : Matrix (Fin b) (Fin b) R := -(F.subBlk * S * Ainv)
  have hN : ∀ i j, N i j ∈ I := fun i j ↦
    Submodule.neg_mem I (mat_mul_mem_right (mat_mul_mem_right hF.2 S) Ainv i j)
  have hNm : (1 : Matrix (Fin b) (Fin b) R) - N ^ m = 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hone : (1 : R) = 0 := by
        have hmem : (1 : R) ∈ I ^ 0 := by
          rw [pow_zero, Ideal.one_eq_top]
          exact Submodule.mem_top
        rwa [hnil, Submodule.mem_bot] at hmem
      ext i j
      rw [pow_zero, sub_self]
      by_cases hij : i = j
      · subst hij
        simp [hone]
      · simp [Matrix.one_apply_ne hij]
    · have hzero : N ^ m = 0 := by
        ext i j
        have hij := mat_pow_mem_pow hN m hmpos i j
        rwa [hnil, Submodule.mem_bot] at hij
      rw [hzero, sub_zero]
  have h1N : IsUnit ((1 : Matrix (Fin b) (Fin b) R) - N) := by
    refine ⟨⟨1 - N, ∑ k ∈ Finset.range m, N ^ k, ?_, ?_⟩, rfl⟩
    · rw [geom_mul_one_sub, hNm]
    · rw [one_sub_mul_geom, hNm]
  have hfact : F.subBlk * S + F.unitBlk.val = (1 - N) * F.unitBlk.val := by
    simp only [N, Ainv, sub_neg_eq_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [Units.inv_mul, Matrix.mul_one, add_comm]
  rw [hfact]
  exact h1N.mul F.unitBlk.isUnit

/-! ### 4. Katz--EHLS Ordinary CM Comparison, Jets, and Unitary PEL Isotropy -/

/-- Split CM endomorphism of signature `(a, b)` over `R`, storing the holomorphic `(0, 0)` block
`holBlk` and the anti-holomorphic `(1, 1)` block `antiBlk`. -/
@[scoped ext]
structure CmSplitEndo (R : Type*) [Ring R] (a b : ℕ) where
  /-- Holomorphic `(0, 0)` block of the split CM endomorphism. -/
  holBlk : Matrix (Fin a) (Fin a) R
  /-- Anti-holomorphic `(1, 1)` block of the split CM endomorphism. -/
  antiBlk : Matrix (Fin b) (Fin b) R

/-- Canonical zero split CM endomorphism. -/
scoped instance instInhabitedCm (R : Type*) [Ring R] (a b : ℕ) :
    Inhabited (CmSplitEndo R a b) :=
  ⟨⟨0, 0⟩⟩

/-- Block-diagonal `(Fin a ⊕ Fin b)` matrix associated to a `CmSplitEndo`. -/
def cmEndoMat {R : Type*} [Ring R] {a b : ℕ} (E : CmSplitEndo R a b) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks E.holBlk 0 0 E.antiBlk

/-- Scalar split CM endomorphism with eigenvalue `α₁` on the Hodge block and `α₂` on the
anti-holomorphic block. -/
def cmDiagEndo {R : Type*} [Ring R] (a b : ℕ) (α₁ α₂ : R) : CmSplitEndo R a b where
  holBlk := Matrix.scalar (Fin a) α₁
  antiBlk := Matrix.scalar (Fin b) α₂

/-- Block-diagonal scalar CM endomorphism `diag(α₁ I_a, α₂ I_b)` on `Fin a ⊕ Fin b`. -/
def cmDiagMat {R : Type*} [Ring R] {a b : ℕ} (α₁ α₂ : R) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks (Matrix.scalar (Fin a) α₁) 0 0 (Matrix.scalar (Fin b) α₂)

/-- Algebraic CM holomorphic coordinate projector `[[1, 0], [0, 0]]` on `Fin a ⊕ Fin b`. -/
def cmHolProj (R : Type*) [Ring R] (a b : ℕ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks 1 0 0 0

/-- Algebraic CM anti-holomorphic coordinate projector `[[0, 0], [0, 1]]` on `Fin a ⊕ Fin b`. -/
def cmAntiProj (R : Type*) [Ring R] (a b : ℕ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks 0 0 0 1

/-- Slope-projected differential jet evaluation `(∂_hol, ∂_anti) ↦ ∂_hol + S * ∂_anti` comparing
the `p`-adic unit-root splitting of slope `S` with the coordinate CM splitting (`S = 0`). -/
def slopeJetEval {R : Type*} [Ring R] {a b c : ℕ} (S : Matrix (Fin a) (Fin b) R)
    (dHol : Matrix (Fin a) (Fin c) R) (dAnti : Matrix (Fin b) (Fin c) R) :
    Matrix (Fin a) (Fin c) R :=
  dHol + S * dAnti

/-- Standard skew-symmetric unitary/symplectic PEL pairing matrix `[[0, 1], [-1, 0]]` on
`Fin a ⊕ Fin a`. -/
def stdPelForm (R : Type*) [Ring R] (a : ℕ) :
    Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) R :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The block matrix of `cmDiagEndo a b α₁ α₂` equals `cmDiagMat α₁ α₂`. -/
@[scoped simp] theorem cmEndoMat_cmDiagEndo {R : Type*} [Ring R] {a b : ℕ} (α₁ α₂ : R) :
    cmEndoMat (cmDiagEndo a b α₁ α₂) = cmDiagMat α₁ α₂ := rfl

/-- At zero slope, `hodgeSlopeMat 0` coincides with the algebraic CM holomorphic projector. -/
@[scoped simp] theorem hodgeSlopeMat_zero (R : Type*) [Ring R] (a b : ℕ) :
    hodgeSlopeMat (0 : Matrix (Fin a) (Fin b) R) = cmHolProj R a b := by
  simp only [hodgeSlopeMat, cmHolProj, neg_zero]

/-- At zero slope, `unitSlopeMat 0` coincides with the algebraic CM anti-holomorphic projector. -/
@[scoped simp] theorem unitSlopeMat_zero (R : Type*) [Ring R] (a b : ℕ) :
    unitSlopeMat (0 : Matrix (Fin a) (Fin b) R) = cmAntiProj R a b := rfl

/-- Multiplicativity of scalar CM block matrices `cmDiagMat`. -/
theorem cmDiagMat_mul {R : Type*} [Ring R] {a b : ℕ} (α₁ α₂ β₁ β₂ : R) :
    cmDiagMat (a := a) (b := b) α₁ α₂ * cmDiagMat β₁ β₂ = cmDiagMat (α₁ * β₁) (α₂ * β₂) := by
  simp only [cmDiagMat, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, ← map_mul]

/-- Block-by-block commutation criterion for a general split CM endomorphism `cmEndoMat E`. -/
theorem cmEndoMat_comm_fromBlocks_iff {R : Type*} [Ring R] {a b : ℕ} (E : CmSplitEndo R a b)
    (D : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (A : Matrix (Fin b) (Fin b) R) :
    cmEndoMat E * Matrix.fromBlocks D B C A = Matrix.fromBlocks D B C A * cmEndoMat E ↔
      E.holBlk * D = D * E.holBlk ∧ E.holBlk * B = B * E.antiBlk ∧
        E.antiBlk * C = C * E.holBlk ∧ E.antiBlk * A = A * E.antiBlk := by
  simp only [cmEndoMat, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.fromBlocks_inj]

/-- **Sylvester / CM Block-Diagonalization Theorem**: if `M` commutes with `cmDiagMat α₁ α₂` and
`IsUnit (α₁ - α₂)`, then both off-diagonal blocks `M.toBlocks₁₂` and `M.toBlocks₂₁` vanish. -/
theorem sylvester_cm_block_diag {R : Type*} [CommRing R] {a b : ℕ} {α₁ α₂ : R}
    (hsep : IsUnit (α₁ - α₂)) {M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R}
    (hcomm : cmDiagMat α₁ α₂ * M = M * cmDiagMat α₁ α₂) :
    M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0 := by
  rcases hsep with ⟨u, hu⟩
  have hblk : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M).symm
  rw [hblk, ← cmEndoMat_cmDiagEndo, cmEndoMat_comm_fromBlocks_iff] at hcomm
  rcases hcomm with ⟨_, hB, hC, _⟩
  simp only [cmDiagEndo, Matrix.scalar_apply] at hB hC
  refine ⟨?_, ?_⟩
  · ext i j
    have hent := congrFun (congrFun hB i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (M.toBlocks₁₂ i j) α₂] at hent
    have hij : u.val * M.toBlocks₁₂ i j = 0 := by rw [hu, sub_mul, hent, sub_self]
    have h0 := congrArg ((u⁻¹ : Rˣ).val * ·) hij
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero, Matrix.zero_apply] using h0
  · ext i j
    have hent := congrFun (congrFun hC i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (M.toBlocks₂₁ i j) α₁] at hent
    have hij : u.val * M.toBlocks₂₁ i j = 0 := by rw [hu, sub_mul, ← hent, sub_self]
    have h0 := congrArg ((u⁻¹ : Rˣ).val * ·) hij
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero, Matrix.zero_apply] using h0

/-- At any CM point where `fullFrobMat F` commutes with `cmDiagMat α₁ α₂` (`IsUnit (α₁ - α₂)`),
all Dwork iterates `iterDwork F m` vanish identically. -/
theorem cm_comm_iterDwork_eq_zero {R : Type*} [CommRing R] {a b : ℕ} {α₁ α₂ : R}
    (hsep : IsUnit (α₁ - α₂)) {F : OrdFrobBlock R a b}
    (hcomm : cmDiagMat α₁ α₂ * fullFrobMat F = fullFrobMat F * cmDiagMat α₁ α₂) (m : ℕ) :
    iterDwork F m = 0 := by
  have hoff : F.offBlk = 0 := by
    simpa only [fullFrobMat, Matrix.toBlocks_fromBlocks₁₂] using
      (sylvester_cm_block_diag hsep hcomm).1
  induction m with
  | zero => rfl
  | succ m ih => rw [iterDwork_succ, ih, dworkStep_zero, hoff, Matrix.zero_mul]

/-- **Katz (1978, §4) and EHLS (2020, §3.2) Ordinary CM Unit-Root Comparison Theorem**: at any
ordinary CM point where `fullFrobMat F` commutes with `cmDiagMat α₁ α₂` and `IsUnit (α₁ - α₂)`,
`F.offBlk = 0`, `F.subBlk = 0`, `unitSlopeMat (iterDwork F m) = cmAntiProj R a b`, and
`hodgeSlopeMat (iterDwork F m) = cmHolProj R a b`. -/
theorem katz_ehls_cm_unitRoot_comparison {R : Type*} [CommRing R] {a b : ℕ} {α₁ α₂ : R}
    (hsep : IsUnit (α₁ - α₂)) {F : OrdFrobBlock R a b}
    (hcomm : cmDiagMat α₁ α₂ * fullFrobMat F = fullFrobMat F * cmDiagMat α₁ α₂) (m : ℕ) :
    F.offBlk = 0 ∧ F.subBlk = 0 ∧ unitSlopeMat (iterDwork F m) = cmAntiProj R a b ∧
      hodgeSlopeMat (iterDwork F m) = cmHolProj R a b := by
  have hdiag := sylvester_cm_block_diag hsep hcomm
  have hoff : F.offBlk = 0 := by
    simpa only [fullFrobMat, Matrix.toBlocks_fromBlocks₁₂] using hdiag.1
  have hsub : F.subBlk = 0 := by
    simpa only [fullFrobMat, Matrix.toBlocks_fromBlocks₂₁] using hdiag.2
  have hiter : iterDwork F m = 0 := cm_comm_iterDwork_eq_zero hsep hcomm m
  refine ⟨hoff, hsub, ?_, ?_⟩
  · rw [hiter, unitSlopeMat_zero]
  · rw [hiter, hodgeSlopeMat_zero]

/-- **Uniqueness Form of Katz--EHLS Ordinary CM Comparison**: over a nilpotent base `I ^ m = ⊥`
with `IsOrdModIdeal I F` and `IsUnit (α₁ - α₂)` commuting with `F`, *every* Frobenius-stable
unit-root graph projector coincides with `cmAntiProj R a b`. -/
theorem katz_ehls_unique_cm_splitting {R : Type*} [CommRing R] {a b : ℕ} {I : Ideal R}
    {F : OrdFrobBlock R a b} (hF : IsOrdModIdeal I F) {m : ℕ} (hnil : I ^ m = ⊥) {α₁ α₂ : R}
    (hsep : IsUnit (α₁ - α₂))
    (hcomm : cmDiagMat α₁ α₂ * fullFrobMat F = fullFrobMat F * cmDiagMat α₁ α₂)
    {S' : Matrix (Fin a) (Fin b) R}
    (hS' : hodgeSlopeMat S' * fullFrobMat F * unitSlopeMat S' = 0) :
    S' = 0 ∧ unitSlopeMat S' = cmAntiProj R a b := by
  have huniq : S' = iterDwork F m := unique_slope_of_unitSlope_stable hF hnil hS'
  rw [cm_comm_iterDwork_eq_zero hsep hcomm m] at huniq
  refine ⟨huniq, ?_⟩
  rw [huniq, unitSlopeMat_zero]
/-- Zero-slope evaluation of `slopeJetEval` recovers the pure holomorphic jet `dHol`. -/
@[scoped simp] theorem slopeJetEval_zero {R : Type*} [Ring R] {a b c : ℕ}
    (dHol : Matrix (Fin a) (Fin c) R) (dAnti : Matrix (Fin b) (Fin c) R) :
    slopeJetEval (0 : Matrix (Fin a) (Fin b) R) dHol dAnti = dHol := by
  simp only [slopeJetEval, Matrix.zero_mul, add_zero]
/-- Additivity of `slopeJetEval` in the holomorphic and anti-holomorphic differential jet pairs. -/
theorem slopeJetEval_add {R : Type*} [Ring R] {a b c : ℕ} (S : Matrix (Fin a) (Fin b) R)
    (dHol₁ dHol₂ : Matrix (Fin a) (Fin c) R) (dAnti₁ dAnti₂ : Matrix (Fin b) (Fin c) R) :
    slopeJetEval S (dHol₁ + dHol₂) (dAnti₁ + dAnti₂) =
      slopeJetEval S dHol₁ dAnti₁ + slopeJetEval S dHol₂ dAnti₂ := by
  simp only [slopeJetEval, Matrix.mul_add]
  abel
/-- Block Hodge-projector realization of `slopeJetEval` via `hodgeSlopeMat (-S)`. -/
theorem hodgeSlopeMat_neg_mul_jet {R : Type*} [Ring R] {a b c : ℕ}
    (S : Matrix (Fin a) (Fin b) R) (dHol : Matrix (Fin a) (Fin c) R)
    (dAnti : Matrix (Fin b) (Fin c) R) :
    hodgeSlopeMat (-S) *
        Matrix.fromBlocks dHol (0 : Matrix (Fin a) (Fin c) R) dAnti (0 : Matrix (Fin b) (Fin c) R) =
      Matrix.fromBlocks (slopeJetEval S dHol dAnti) (0 : Matrix (Fin a) (Fin c) R)
        0 (0 : Matrix (Fin b) (Fin c) R) := by
  simp only [hodgeSlopeMat, slopeJetEval, neg_neg, Matrix.fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_zero, add_zero, Matrix.zero_mul]
/-- **Maass--Shimura vs. `p`-adic Unit-Root Jet Comparison at Ordinary CM Points**: whenever
`fullFrobMat F` commutes with `cmDiagMat α₁ α₂` (`IsUnit (α₁ - α₂)`), `slopeJetEval (iterDwork F m)`
agrees identically with the archimedean CM-split jet `slopeJetEval 0` (`= dHol`). -/
theorem maass_shimura_cm_jet_comparison {R : Type*} [CommRing R] {a b c : ℕ} {α₁ α₂ : R}
    (hsep : IsUnit (α₁ - α₂)) {F : OrdFrobBlock R a b}
    (hcomm : cmDiagMat α₁ α₂ * fullFrobMat F = fullFrobMat F * cmDiagMat α₁ α₂) (m : ℕ)
    (dHol : Matrix (Fin a) (Fin c) R) (dAnti : Matrix (Fin b) (Fin c) R) :
    slopeJetEval (iterDwork F m) dHol dAnti =
        slopeJetEval (0 : Matrix (Fin a) (Fin b) R) dHol dAnti ∧
      slopeJetEval (iterDwork F m) dHol dAnti = dHol := by
  rw [cm_comm_iterDwork_eq_zero hsep hcomm m, slopeJetEval_zero]
  exact ⟨rfl, rfl⟩
/-- Skew-symmetry `(stdPelForm R a)ᵀ = -stdPelForm R a` of the standard PEL pairing matrix. -/
@[scoped simp] theorem transpose_stdPelForm (R : Type*) [Ring R] (a : ℕ) :
    (stdPelForm R a)ᵀ = -stdPelForm R a := by
  simp only [stdPelForm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.transpose_one, Matrix.fromBlocks_neg, neg_zero, neg_neg]
/-- Complex-structure identity `stdPelForm R a * stdPelForm R a = -1`. -/
@[scoped simp] theorem stdPelForm_mul_self (R : Type*) [Ring R] (a : ℕ) :
    stdPelForm R a * stdPelForm R a = -1 := by
  simp only [stdPelForm, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, zero_add,
    Matrix.mul_zero, Matrix.mul_one, add_zero, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg,
    neg_zero]
/-- Universal Lagrangian isotropy `(hodgeSlopeMat S)ᵀ * stdPelForm R a * hodgeSlopeMat S = 0` of
the Hodge filtration projector for every slope matrix `S`. -/
@[scoped simp] theorem hodgeSlopeMat_pel_isotropic {R : Type*} [Ring R] {a : ℕ}
    (S : Matrix (Fin a) (Fin a) R) :
    (hodgeSlopeMat S)ᵀ * stdPelForm R a * hodgeSlopeMat S = 0 := by
  simp only [hodgeSlopeMat, stdPelForm, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.transpose_neg, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, neg_zero, add_zero, Matrix.one_mul, Matrix.mul_neg, Matrix.fromBlocks_zero]

/-- Block formula `(unitSlopeMat S)ᵀ * stdPelForm R a * unitSlopeMat S = [[0, 0], [0, Sᵀ - S]]`
measuring failure of Lagrangian isotropy for the unit-root graph of `S`. -/
theorem unitSlopeMat_pel_form {R : Type*} [Ring R] {a : ℕ} (S : Matrix (Fin a) (Fin a) R) :
    (unitSlopeMat S)ᵀ * stdPelForm R a * unitSlopeMat S =
      Matrix.fromBlocks 0 0 0 (Sᵀ - S) := by
  simp only [unitSlopeMat, stdPelForm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero, Matrix.one_mul,
    Matrix.mul_zero, Matrix.mul_one, Matrix.neg_mul, zero_add]
  congr 1
  abel

/-- **Unitary / Symplectic PEL Lagrangian Isotropy Criterion**: `unitSlopeMat S` is isotropic
with respect to `stdPelForm R a` if and only if `S` is symmetric. -/
theorem unitSlopeMat_isotropic_iff_symm {R : Type*} [Ring R] {a : ℕ}
    (S : Matrix (Fin a) (Fin a) R) :
    (unitSlopeMat S)ᵀ * stdPelForm R a * unitSlopeMat S = 0 ↔ Sᵀ = S := by
  rw [unitSlopeMat_pel_form, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [true_and, sub_eq_zero]

/-- Siegel unipotent criterion: `shearUnit S` preserves `stdPelForm R a` if and only if `Sᵀ = S`. -/
theorem shearUnit_symplectic_iff_symm {R : Type*} [Ring R] {a : ℕ}
    (S : Matrix (Fin a) (Fin a) R) :
    ((shearUnit S).val)ᵀ * stdPelForm R a * (shearUnit S).val = stdPelForm R a ↔ Sᵀ = S := by
  simp only [shearUnit_val, stdPelForm, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.neg_mul, Matrix.fromBlocks_inj,
    true_and]
  constructor
  · intro h
    calc
      Sᵀ = (-S + Sᵀ) + S := by abel
      _ = S := by rw [h, zero_add]
  · intro h
    rw [h, neg_add_cancel]

/-- **Stepwise PEL Symmetry Preservation**: when `F.subBlk = 0` and `fullFrobMat F` preserves
`stdPelForm R a` up to scalar similitude `μ : R`, `dworkStep F` preserves `Sᵀ = S`. -/
theorem dworkStep_transpose_of_pel {R : Type*} [CommRing R] {a : ℕ} {F : OrdFrobBlock R a a}
    (hsub : F.subBlk = 0) {μ : R}
    (hpel : (fullFrobMat F)ᵀ * stdPelForm R a * fullFrobMat F = μ • stdPelForm R a)
    {S : Matrix (Fin a) (Fin a) R} (hS : Sᵀ = S) :
    (dworkStep F S)ᵀ = dworkStep F S := by
  have hrel : (F.hodgeBlk)ᵀ * F.unitBlk.val = μ • 1 ∧
      (F.offBlk)ᵀ * F.unitBlk.val = (F.unitBlk.val)ᵀ * F.offBlk := by
    simp only [fullFrobMat, hsub, stdPelForm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, neg_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.fromBlocks_smul, smul_zero,
      Matrix.fromBlocks_inj] at hpel
    refine ⟨hpel.2.1, ?_⟩
    have h4 := hpel.2.2.2
    calc
      (F.offBlk)ᵀ * F.unitBlk.val
        = (-((F.unitBlk.val)ᵀ * F.offBlk) + (F.offBlk)ᵀ * F.unitBlk.val) +
            (F.unitBlk.val)ᵀ * F.offBlk := by abel
      _ = (F.unitBlk.val)ᵀ * F.offBlk := by rw [h4, zero_add]
  have hAD : (F.unitBlk.val)ᵀ * F.hodgeBlk = μ • 1 := by
    have ht := congrArg Matrix.transpose hrel.1
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_one] using ht
  have hcore : (F.unitBlk.val)ᵀ * (F.hodgeBlk * S + F.offBlk) =
      (S * (F.hodgeBlk)ᵀ + (F.offBlk)ᵀ) * F.unitBlk.val := by
    calc
      (F.unitBlk.val)ᵀ * (F.hodgeBlk * S + F.offBlk)
        = ((F.unitBlk.val)ᵀ * F.hodgeBlk) * S + (F.unitBlk.val)ᵀ * F.offBlk := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
      _ = μ • S + (F.offBlk)ᵀ * F.unitBlk.val := by
          rw [hAD, Matrix.smul_mul, Matrix.one_mul, hrel.2]
      _ = S * (μ • 1) + (F.offBlk)ᵀ * F.unitBlk.val := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (S * (F.hodgeBlk)ᵀ + (F.offBlk)ᵀ) * F.unitBlk.val := by
          rw [← hrel.1, Matrix.add_mul, Matrix.mul_assoc]
  have hdwork : dworkStep F S =
      (F.hodgeBlk * S + F.offBlk) * (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val := by
    simp only [dworkStep, hsub, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  have hAt_inv : ((F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ * (F.unitBlk.val)ᵀ =
      1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  rw [hdwork, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul, hS]
  calc
    ((F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ *
        (S * (F.hodgeBlk)ᵀ + (F.offBlk)ᵀ)
      = ((F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ *
          ((S * (F.hodgeBlk)ᵀ + (F.offBlk)ᵀ) * F.unitBlk.val) *
          (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val := by
        rw [Matrix.mul_assoc ((F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ,
          Matrix.mul_assoc (S * (F.hodgeBlk)ᵀ + (F.offBlk)ᵀ), Units.mul_inv, Matrix.mul_one]
    _ = ((F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ *
          ((F.unitBlk.val)ᵀ * (F.hodgeBlk * S + F.offBlk)) *
          (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val := by rw [hcore]
    _ = (F.hodgeBlk * S + F.offBlk) *
          (F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val := by
        rw [← Matrix.mul_assoc ((F.unitBlk⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ,
          hAt_inv, Matrix.one_mul]

/-- Every Dwork iterate `iterDwork F k` is symmetric and PEL-isotropic when `F.subBlk = 0` and
`fullFrobMat F` preserves `stdPelForm R a` up to similitude `μ`. -/
theorem iterDwork_isotropic_of_subBlk_zero {R : Type*} [CommRing R] {a : ℕ}
    {F : OrdFrobBlock R a a} (hsub : F.subBlk = 0) {μ : R}
    (hpel : (fullFrobMat F)ᵀ * stdPelForm R a * fullFrobMat F = μ • stdPelForm R a) (k : ℕ) :
    (iterDwork F k)ᵀ = iterDwork F k ∧
      (unitSlopeMat (iterDwork F k))ᵀ * stdPelForm R a * unitSlopeMat (iterDwork F k) = 0 := by
  have hsymm : (iterDwork F k)ᵀ = iterDwork F k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterDwork_succ]
      exact dworkStep_transpose_of_pel hsub hpel ih
  exact ⟨hsymm, (unitSlopeMat_isotropic_iff_symm (iterDwork F k)).mpr hsymm⟩

/-- In positive rank `0 < a`, any PEL similitude multiplier `μ` of an `I`-ordinary Frobenius
operator `F` automatically belongs to `I`. -/
theorem pel_similitude_mem_ideal {R : Type*} [CommRing R] {a : ℕ} (ha : 0 < a) {I : Ideal R}
    {F : OrdFrobBlock R a a} (hF : IsOrdModIdeal I F) {μ : R}
    (hpel : (fullFrobMat F)ᵀ * stdPelForm R a * fullFrobMat F = μ • stdPelForm R a) :
    μ ∈ I := by
  let i₀ : Fin a := ⟨0, ha⟩
  have h01 := congrFun (congrFun hpel (Sum.inl i₀)) (Sum.inr i₀)
  simp only [fullFrobMat, stdPelForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h01
  rw [← h01, Matrix.add_apply, Matrix.neg_apply]
  have hDt : ∀ p q, (F.hodgeBlk)ᵀ p q ∈ I := fun p q ↦ hF.1 q p
  have hCt : ∀ p q, (F.subBlk)ᵀ p q ∈ I := fun p q ↦ hF.2 q p
  exact Submodule.add_mem I (Submodule.neg_mem I (mat_mul_mem_right hCt F.offBlk i₀ i₀))
    (mat_mul_mem_right hDt F.unitBlk.val i₀ i₀)

/-- **General PEL Lagrangian Isotropy of the Converged Katz--Dwork Unit-Root Subspace** (allowing
`F.subBlk ≠ 0`): whenever `IsOrdModIdeal I F`, `I ^ m = ⊥`, and `fullFrobMat F` preserves
`stdPelForm R a` with similitude multiplier `μ ∈ I`, `iterDwork F m` is symmetric and isotropic. -/
theorem iterDwork_isotropic_of_pel {R : Type*} [CommRing R] {a : ℕ} {I : Ideal R}
    {F : OrdFrobBlock R a a} (hF : IsOrdModIdeal I F) {m : ℕ} (hnil : I ^ m = ⊥) {μ : R}
    (hμ : μ ∈ I)
    (hpel : (fullFrobMat F)ᵀ * stdPelForm R a * fullFrobMat F = μ • stdPelForm R a) :
    (iterDwork F m)ᵀ = iterDwork F m ∧
      (unitSlopeMat (iterDwork F m))ᵀ * stdPelForm R a * unitSlopeMat (iterDwork F m) = 0 := by
  let S := iterDwork F m
  have hstab := (iterDwork_fixed_and_stable hF hnil).2
  have hfact := fullFrobMat_mul_unitSlopeMat_of_stable F S hstab
  rcases isUnit_restricted_unitRoot hF hnil S with ⟨U, hU⟩
  have hblock : Matrix.fromBlocks (0 : Matrix (Fin a) (Fin a) R) 0 0 (μ • (Sᵀ - S)) =
      Matrix.fromBlocks 0 0 0 ((U.val)ᵀ * (Sᵀ - S) * U.val) := by
    calc
      Matrix.fromBlocks (0 : Matrix (Fin a) (Fin a) R) 0 0 (μ • (Sᵀ - S))
        = (unitSlopeMat S)ᵀ * (μ • stdPelForm R a) * unitSlopeMat S := by
          rw [Matrix.mul_smul, Matrix.smul_mul, unitSlopeMat_pel_form, Matrix.fromBlocks_smul,
            smul_zero]
      _ = ((fullFrobMat F * unitSlopeMat S)ᵀ * stdPelForm R a) *
            (fullFrobMat F * unitSlopeMat S) := by
          rw [← hpel, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (Matrix.fromBlocks (0 : Matrix (Fin a) (Fin a) R) 0 0 U.val)ᵀ *
            ((unitSlopeMat S)ᵀ * stdPelForm R a * unitSlopeMat S) *
            Matrix.fromBlocks 0 0 0 U.val := by
          rw [hfact, ← hU, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks 0 0 0 ((U.val)ᵀ * (Sᵀ - S) * U.val) := by
          rw [unitSlopeMat_pel_form]
          simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
            Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have heq : μ • (Sᵀ - S) = (U.val)ᵀ * (Sᵀ - S) * U.val :=
    (Matrix.fromBlocks_inj.mp hblock).2.2.2
  have hUt_inv : ((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ * (U.val)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hstep : Sᵀ - S =
      μ • (((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ * (Sᵀ - S) *
        (U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val) := by
    have hmul := congrArg
      (fun X ↦ ((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ * X *
        (U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val) heq
    simp only [Matrix.mul_smul, Matrix.smul_mul] at hmul
    have hrhs : ((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ *
        ((U.val)ᵀ * (Sᵀ - S) * U.val) *
        (U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val = Sᵀ - S := by
      calc
        ((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ *
            ((U.val)ᵀ * (Sᵀ - S) * U.val) *
            (U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val
          = (((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ * (U.val)ᵀ) * (Sᵀ - S) *
              (U.val * (U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val) := by
            simp only [Matrix.mul_assoc]
        _ = Sᵀ - S := by
            rw [hUt_inv, Matrix.one_mul, Units.mul_inv, Matrix.mul_one]
    rw [hrhs] at hmul
    exact hmul.symm
  have hpow : ∀ k : ℕ, ∀ i j, (Sᵀ - S) i j ∈ I ^ k := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro i j
      rw [hstep, pow_succ', Matrix.smul_apply, smul_eq_mul]
      have hinner := mat_mul_mem_right
        (mat_mul_mem_left ((U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val)ᵀ ih)
        (U⁻¹ : Matrix.GeneralLinearGroup (Fin a) R).val
      exact Ideal.mul_mem_mul hμ (hinner i j)
  have hsymm : Sᵀ = S := by
    ext i j
    have hij := hpow m i j
    rw [hnil, Submodule.mem_bot, Matrix.sub_apply, sub_eq_zero] at hij
    exact hij
  exact ⟨hsymm, (unitSlopeMat_isotropic_iff_symm S).mpr hsymm⟩

/-! ### 5. Closed Rank-`(2, 2)` Ground Producers and Sharpness Obstructions -/

/-- Explicit `2 × 2` matrix constructor `[[x₀₀, x₀₁], [x₁₀, x₁₁]]` avoiding `!![...]` macros. -/
def matTwo {R : Type*} (x₀₀ x₀₁ x₁₀ x₁₁ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then x₀₀ else x₀₁) else (if j = 0 then x₁₀ else x₁₁)

/-- Determinant formula for `matTwo x₀₀ x₀₁ x₁₀ x₁₁`. -/
theorem det_matTwo {R : Type*} [CommRing R] (x₀₀ x₀₁ x₁₀ x₁₁ : R) :
    (matTwo x₀₀ x₀₁ x₁₀ x₁₁).det = x₀₀ * x₁₁ - x₀₁ * x₁₀ := by
  rw [Matrix.det_fin_two]
  rfl

private theorem ext_fin_two {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem matTwo_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matTwo a₁ b₁ c₁ d₁ * matTwo a₂ b₂ c₂ d₂ =
      matTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) :=
  ext_fin_two
    (by simp [matTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [matTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [matTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [matTwo, Matrix.mul_apply, Fin.sum_univ_two])

private theorem matTwo_one {R : Type*} [Zero R] [One R] : matTwo (1 : R) 0 0 1 = 1 :=
  ext_fin_two rfl rfl rfl rfl

private theorem matTwo_mem_span {R : Type*} [CommRing R]
    {p x₀₀ x₀₁ x₁₀ x₁₁ q₀₀ q₀₁ q₁₀ q₁₁ : R}
    (h00 : x₀₀ = p * q₀₀) (h01 : x₀₁ = p * q₀₁)
    (h10 : x₁₀ = p * q₁₀) (h11 : x₁₁ = p * q₁₁) :
    ∀ i j, matTwo x₀₀ x₀₁ x₁₀ x₁₁ i j ∈ Ideal.span {p} := by
  intro i j
  rw [Ideal.mem_span_singleton]
  fin_cases i
  · fin_cases j
    · exact ⟨q₀₀, h00⟩
    · exact ⟨q₀₁, h01⟩
  · fin_cases j
    · exact ⟨q₁₀, h10⟩
    · exact ⟨q₁₁, h11⟩

/-- First non-scalar invertible `2 × 2` matrix `[[1, 1], [0, 2]]` over `ZMod 9` (`det = 2`). -/
def glNineOne : Matrix.GeneralLinearGroup (Fin 2) (ZMod 9) :=
  ⟨matTwo 1 1 0 2, matTwo 1 4 0 5, by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one,
    by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one⟩
/-- Second non-scalar invertible `2 × 2` matrix `[[2, 1], [0, 1]]` over `ZMod 9` (`det = 2`). -/
def glNineTwo : Matrix.GeneralLinearGroup (Fin 2) (ZMod 9) :=
  ⟨matTwo 2 1 0 1, matTwo 5 4 0 1, by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one,
    by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one⟩
/-- First non-scalar invertible `2 × 2` matrix `[[1, 1], [0, 2]]` over `ZMod 25` (`det = 2`). -/
def glFiveOne : Matrix.GeneralLinearGroup (Fin 2) (ZMod 25) :=
  ⟨matTwo 1 1 0 2, matTwo 1 12 0 13, by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one,
    by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one⟩
/-- Second non-scalar invertible `2 × 2` matrix `[[2, 1], [0, 3]]` over `ZMod 25` (`det = 6`). -/
def glFiveTwo : Matrix.GeneralLinearGroup (Fin 2) (ZMod 25) :=
  ⟨matTwo 2 1 0 3, matTwo 13 4 0 17, by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one,
    by exact (matTwo_mul _ _ _ _ _ _ _ _).trans matTwo_one⟩
/-- First non-CM ordinary Frobenius ground producer over `ZMod 9` of signature `(2, 2)`. -/
def frobNineOrd : OrdFrobBlock (ZMod 9) 2 2 :=
  ⟨matTwo 3 3 0 6, matTwo 1 0 0 2, matTwo 3 0 6 3, glNineOne⟩
/-- Second ordinary Frobenius ground producer over `ZMod 9` realizing a CM PEL point. -/
def frobNineCm : OrdFrobBlock (ZMod 9) 2 2 := ⟨matTwo 6 0 3 3, 0, 0, glNineTwo⟩
/-- First ordinary Frobenius ground producer over `ZMod 25` realizing a non-CM PEL operator. -/
def frobFivePel : OrdFrobBlock (ZMod 25) 2 2 :=
  ⟨matTwo 5 0 10 15, matTwo 1 2 13 13, 0, glFiveOne⟩
/-- Second ordinary Frobenius ground producer over `ZMod 25` with all four blocks non-zero. -/
def frobFiveOrd : OrdFrobBlock (ZMod 25) 2 2 :=
  ⟨matTwo 5 10 0 15, matTwo 2 1 3 4, matTwo 5 0 15 10, glFiveTwo⟩
/-- First non-scalar split CM endomorphism ground producer over `ZMod 9` of signature `(2, 2)`. -/
def cmNineOne : CmSplitEndo (ZMod 9) 2 2 := ⟨matTwo 7 0 3 4, matTwo 2 1 0 1⟩
/-- Second non-scalar split CM endomorphism ground producer over `ZMod 9` of signature `(2, 2)`. -/
def cmNineTwo : CmSplitEndo (ZMod 9) 2 2 := ⟨matTwo 4 2 0 7, matTwo 1 3 2 5⟩
/-- First non-scalar split CM endomorphism ground producer over `ZMod 25` of signature `(2, 2)`. -/
def cmFiveOne : CmSplitEndo (ZMod 25) 2 2 := ⟨matTwo 6 0 10 16, matTwo 1 1 0 2⟩
/-- Second non-scalar split CM endomorphism ground producer over `ZMod 25` of signature `(2, 2)`. -/
def cmFiveTwo : CmSplitEndo (ZMod 25) 2 2 := ⟨matTwo 3 4 1 8, matTwo 2 7 0 9⟩
/-- Supersingular rank-`(2, 2)` block operator `[[3 I₂, I₂], [0, 3 I₂]]` over `ZMod 9`. -/
def supersingularNine : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 9) :=
  Matrix.fromBlocks ((3 : ZMod 9) • 1) 1 0 ((3 : ZMod 9) • 1)
/-- Ground verification exercising all four fields of `frobNineOrd` and `glNineOne`. -/
theorem frobNineOrd_fields :
    frobNineOrd.hodgeBlk 0 1 = 3 ∧ frobNineOrd.offBlk 1 1 = 2 ∧
      frobNineOrd.subBlk 1 0 = 6 ∧ frobNineOrd.unitBlk = glNineOne :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification exercising all four fields of `frobNineCm` and `glNineTwo`. -/
theorem frobNineCm_fields :
    frobNineCm.hodgeBlk 0 0 = 6 ∧ frobNineCm.offBlk = 0 ∧
      frobNineCm.subBlk = 0 ∧ frobNineCm.unitBlk = glNineTwo :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification exercising all four fields of `frobFivePel` and `glFiveOne`. -/
theorem frobFivePel_fields :
    frobFivePel.hodgeBlk 1 0 = 10 ∧ frobFivePel.offBlk 1 0 = 13 ∧
      frobFivePel.subBlk = 0 ∧ frobFivePel.unitBlk = glFiveOne :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification exercising all four fields of `frobFiveOrd` and `glFiveTwo`. -/
theorem frobFiveOrd_fields :
    frobFiveOrd.hodgeBlk 0 1 = 10 ∧ frobFiveOrd.offBlk 1 1 = 4 ∧
      frobFiveOrd.subBlk 1 0 = 15 ∧ frobFiveOrd.unitBlk = glFiveTwo :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification exercising all fields of `cmNineOne` and `cmNineTwo`. -/
theorem cmNine_fields :
    CmSplitEndo.holBlk cmNineOne 0 0 = 7 ∧ CmSplitEndo.antiBlk cmNineOne 0 1 = 1 ∧
      CmSplitEndo.holBlk cmNineTwo 0 1 = 2 ∧ CmSplitEndo.antiBlk cmNineTwo 1 1 = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification exercising all fields of `cmFiveOne` and `cmFiveTwo`. -/
theorem cmFive_fields :
    CmSplitEndo.holBlk cmFiveOne 1 0 = 10 ∧ CmSplitEndo.antiBlk cmFiveOne 1 1 = 2 ∧
      CmSplitEndo.holBlk cmFiveTwo 0 1 = 4 ∧ CmSplitEndo.antiBlk cmFiveTwo 0 1 = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The non-scalar CM operator `cmNineOne` commutes with `fullFrobMat frobNineCm`. -/
theorem cmNineOne_comm_frobNineCm :
    cmEndoMat cmNineOne * fullFrobMat frobNineCm =
      fullFrobMat frobNineCm * cmEndoMat cmNineOne := by
  rw [fullFrobMat, cmEndoMat_comm_fromBlocks_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change matTwo 7 0 3 4 * matTwo 6 0 3 3 = matTwo 6 0 3 3 * matTwo 7 0 3 4
    rw [matTwo_mul, matTwo_mul]
    rfl
  · simp [frobNineCm]
  · simp [frobNineCm]
  · change matTwo 2 1 0 1 * matTwo 2 1 0 1 = matTwo 2 1 0 1 * matTwo 2 1 0 1
    rfl

/-- Ordinariness of `frobNineOrd` modulo `Ideal.span {(3 : ZMod 9)}`. -/
theorem frobNineOrd_isOrd :
    IsOrdModIdeal (Ideal.span {(3 : ZMod 9)}) frobNineOrd :=
  ⟨matTwo_mem_span (q₀₀ := 1) (q₀₁ := 1) (q₁₀ := 0) (q₁₁ := 2) rfl rfl rfl rfl,
    matTwo_mem_span (q₀₀ := 1) (q₀₁ := 0) (q₁₀ := 2) (q₁₁ := 1) rfl rfl rfl rfl⟩

/-- Ordinariness of `frobFiveOrd` modulo `Ideal.span {(5 : ZMod 25)}` and nilpotence `(5)^2 = ⊥`. -/
theorem frobFiveOrd_isOrd_and_nil :
    IsOrdModIdeal (Ideal.span {(5 : ZMod 25)}) frobFiveOrd ∧
      (Ideal.span {(5 : ZMod 25)}) ^ 2 = ⊥ := by
  refine ⟨⟨matTwo_mem_span (q₀₀ := 1) (q₀₁ := 2) (q₁₀ := 0) (q₁₁ := 3) rfl rfl rfl rfl,
    matTwo_mem_span (q₀₀ := 1) (q₀₁ := 0) (q₁₀ := 3) (q₁₁ := 2) rfl rfl rfl rfl⟩, ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.span_eq_bot]
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  rfl

/-- Nilpotence `(Ideal.span {(3 : ZMod 9)}) ^ 2 = ⊥` in `ZMod 9`. -/
theorem span_three_sq_eq_bot :
    (Ideal.span {(3 : ZMod 9)}) ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow, Ideal.span_eq_bot]
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  rfl

/-- Ordinariness of `frobFivePel` modulo `Ideal.span {(5 : ZMod 25)}` and symplectic PEL
similitude, producing a non-zero symmetric converged slope `iterDwork frobFivePel 2`. -/
theorem frobFivePel_pel_and_symm :
    IsOrdModIdeal (Ideal.span {(5 : ZMod 25)}) frobFivePel ∧
      (iterDwork frobFivePel 2)ᵀ = iterDwork frobFivePel 2 ∧
      iterDwork frobFivePel 2 0 0 = 6 := by
  have hord : IsOrdModIdeal (Ideal.span {(5 : ZMod 25)}) frobFivePel :=
    ⟨matTwo_mem_span (q₀₀ := 1) (q₀₁ := 0) (q₁₀ := 2) (q₁₁ := 3) rfl rfl rfl rfl,
      fun i j ↦ by simp [frobFivePel]⟩
  have hpel : (fullFrobMat frobFivePel)ᵀ * stdPelForm (ZMod 25) 2 * fullFrobMat frobFivePel =
      (5 : ZMod 25) • stdPelForm (ZMod 25) 2 := by
    simp only [fullFrobMat, frobFivePel, stdPelForm, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply, neg_zero, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.fromBlocks_smul,
      smul_zero, smul_neg, Matrix.fromBlocks_inj, true_and]
    exact ⟨ext_fin_two (by decide) (by decide) (by decide) (by decide),
      ext_fin_two (by decide) (by decide) (by decide) (by decide),
      ext_fin_two (by decide) (by decide) (by decide) (by decide)⟩
  have hsymm := (iterDwork_isotropic_of_subBlk_zero (F := frobFivePel) rfl hpel 2).1
  exact ⟨hord, hsymm, by decide⟩

/-- Explicit converged Katz--Dwork fixed-point slope `iterDwork frobNineOrd 2 = [[4, 4], [3, 7]]`
over `ZMod 9`. -/
theorem frobNineOrd_iterDwork_two :
    iterDwork frobNineOrd 2 = matTwo 4 4 3 7 :=
  ext_fin_two (by decide) (by decide) (by decide) (by decide)

/-- **Sharpness Obstruction 1 (Non-CM Ordinary Non-Vanishing Slope)**: on the ordinary non-CM
producer `frobNineOrd` over `ZMod 9`, `iterDwork frobNineOrd 2` is non-zero and its `p`-adic
unit-root projector diverges from `cmAntiProj`. -/
theorem sharpness_noncm_slope_ne_zero :
    iterDwork frobNineOrd 2 ≠ 0 ∧
      unitSlopeMat (iterDwork frobNineOrd 2) ≠ cmAntiProj (ZMod 9) 2 2 := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have h00 : iterDwork frobNineOrd 2 0 0 = 0 := by rw [hzero, Matrix.zero_apply]
    rw [frobNineOrd_iterDwork_two] at h00
    exact absurd h00 (by decide)
  · intro heq
    have h01 : unitSlopeMat (iterDwork frobNineOrd 2) (Sum.inl 0) (Sum.inr 0) =
        cmAntiProj (ZMod 9) 2 2 (Sum.inl 0) (Sum.inr 0) :=
      congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 0)
    simp only [unitSlopeMat, cmAntiProj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      frobNineOrd_iterDwork_two] at h01
    exact absurd h01 (by decide)

/-- Ground verification of the off-diagonal identity block of `supersingularNine`. -/
theorem supersingularNine_topRight :
    supersingularNine (Sum.inl 0) (Sum.inr 0) = 1 :=
  rfl

/-- **Sharpness Obstruction 2 (Supersingular Non-Existence Obstruction)**: over `ZMod 9` in
signature `(2, 2)`, `supersingularNine = [[3 I₂, I₂], [0, 3 I₂]]` admits *no* Frobenius-stable
unit-root graph splitting `unitSlopeMat S`. -/
theorem sharpness_supersingular_no_unitSlope :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) (ZMod 9),
      hodgeSlopeMat S * supersingularNine * unitSlopeMat S = 0 := by
  rintro ⟨S, hS⟩
  have hprod : hodgeSlopeMat S * supersingularNine * unitSlopeMat S =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) (ZMod 9))
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 9))
        (0 : Matrix (Fin 2) (Fin 2) (ZMod 9))
        (0 : Matrix (Fin 2) (Fin 2) (ZMod 9)) := by
    simp only [hodgeSlopeMat, supersingularNine, unitSlopeMat, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.zero_mul,
      Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hprod] at hS
  have h01 := congrFun (congrFun hS (Sum.inl 0)) (Sum.inr 0)
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, Matrix.zero_apply] at h01
  exact absurd h01 (by decide)

/-- Equal-eigenvalue scalar CM matrices `cmDiagMat α α` are central and commute with every block
matrix `M`. -/
theorem cmDiagMat_equal_comm {R : Type*} [CommRing R] {a b : ℕ} (α : R)
    (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) :
    cmDiagMat α α * M = M * cmDiagMat α α := by
  have hscalar : cmDiagMat (a := a) (b := b) α α = α • 1 := by
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · by_cases hij : i = j
        · subst hij
          simp [cmDiagMat]
        · simp [cmDiagMat, hij]
      · simp [cmDiagMat]
    · rcases j with j | j
      · simp [cmDiagMat]
      · by_cases hij : i = j
        · subst hij
          simp [cmDiagMat]
        · simp [cmDiagMat, hij]
  rw [hscalar, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- **Sharpness Obstruction 3 (Degenerate CM Eigenvalue Obstruction)**: when `α₁ = α₂`,
`cmDiagMat α₁ α₁` commutes with `fullFrobMat frobNineOrd` even though `frobNineOrd` is ordinary
modulo `(3)` with `(3)^2 = ⊥` and `iterDwork frobNineOrd 2 ≠ 0`, proving `IsUnit (α₁ - α₂)` is
indispensable in the Katz--EHLS Ordinary CM Comparison Theorem. -/
theorem sharpness_degenerate_cm_eigenvalue :
    cmDiagMat (2 : ZMod 9) (2 : ZMod 9) * fullFrobMat frobNineOrd =
        fullFrobMat frobNineOrd * cmDiagMat (2 : ZMod 9) (2 : ZMod 9) ∧
      IsOrdModIdeal (Ideal.span {(3 : ZMod 9)}) frobNineOrd ∧
      iterDwork frobNineOrd 2 ≠ 0 :=
  ⟨cmDiagMat_equal_comm 2 (fullFrobMat frobNineOrd), frobNineOrd_isOrd,
    sharpness_noncm_slope_ne_zero.1⟩

end NumberTheory.ShimuraVarieties.DworkFrobenSplit
