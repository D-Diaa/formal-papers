module

public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.RepresentationTheory.Algebra.Burnside
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Matrix Orthogonal Projectors, Operator Commutants, Schur's Lemma, and Burnside's Theorem

Finite-dimensional matrix operator-algebra foundations:

1. **Orthogonal and nontrivial projectors** (`Matrix.IsOrthogonalProj`,
   `Matrix.IsNontrivialProj`): Hermitian idempotent matrices, complement closure `P ↦ 1 - P`,
   and positive semidefiniteness over `[RCLike 𝕜]`.
2. **Operator commutants and self-adjoint sets** (`Matrix.operatorCommutant`,
   `Matrix.IsSelfAdjointOpSet`): the commutant subalgebra of a subset of `Matrix n n R`,
   antitonicity, invariance under passing to the generated unital subalgebra, and closure of
   commutants under conjugate transpose when the generating set is self-adjoint.
3. **Irreducible operator sets, Schur's lemma, and Burnside's theorem**
   (`Matrix.IsIrreducibleOpSet`, `Matrix.schurLemma_of_isIrreducibleOpSet`,
   `Matrix.schurLemma_of_isSelfAdjointOpSet`, `Matrix.burnsideTheorem`): characterization of
   irreducible sets over algebraically closed fields, the self-adjoint commutant equivalence over
   `ℂ`, and Burnside's theorem for unital matrix subalgebras (covering both empty and nonempty
   finite index types).
4. **Finite-dimensional witnesses**: `Fin 2` non-vacuity and sharpness witnesses showing necessity
   of self-adjointness in the converse of Schur's lemma and necessity of algebraic closure in
   Burnside's theorem.

## Main declarations

- `Matrix.IsOrthogonalProj`, `Matrix.isOrthogonalProj_def`, `Matrix.isOrthogonalProj_iff`,
  `Matrix.IsNontrivialProj`, `Matrix.isNontrivialProj_def`, `Matrix.isNontrivialProj_iff`.
- `Matrix.operatorCommutant`, `Matrix.operatorCommutant_def`, `Matrix.mem_operatorCommutant`,
  `Matrix.IsSelfAdjointOpSet`, `Matrix.isSelfAdjointOpSet_def`, `Matrix.isSelfAdjointOpSet_iff`,
  `Matrix.IsIrreducibleOpSet`, `Matrix.isIrreducibleOpSet_def`, `Matrix.isIrreducibleOpSet_iff`.
- `Matrix.schurLemma_of_isIrreducibleOpSet`, `Matrix.schurLemma_of_isSelfAdjointOpSet`,
  `Matrix.burnsideTheorem`.
- `Matrix.isIrreducibleOpSet_fin_two_selfAdjoint_witness`,
  `Matrix.operatorCommutant_eq_bot_not_isIrreducibleOpSet_fin_two`,
  `Matrix.isIrreducibleOpSet_real_complexRotation_ne_top`.

## Scope notes

- None.
-/

public section

open scoped ComplexOrder Matrix InnerProductSpace

namespace Matrix

section Projectors

/-- A square matrix `P : Matrix n n 𝕜` over a `*`-semiring is an **orthogonal projector** if it is
Hermitian (`Pᴴ = P`) and idempotent (`P * P = P`). -/
def IsOrthogonalProj {𝕜 n : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]
    (P : Matrix n n 𝕜) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- Definitional expansion of `Matrix.IsOrthogonalProj`. -/
theorem isOrthogonalProj_def {𝕜 n : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]
    (P : Matrix n n 𝕜) :
    IsOrthogonalProj P = (P.IsHermitian ∧ P * P = P) := by
  rfl

/-- Characterization of `Matrix.IsOrthogonalProj`. -/
@[simp, grind =]
theorem isOrthogonalProj_iff {𝕜 n : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]
    {P : Matrix n n 𝕜} :
    IsOrthogonalProj P ↔ P.IsHermitian ∧ P * P = P := by
  rfl

/-- An orthogonal projector is Hermitian. -/
theorem IsOrthogonalProj.isHermitian {𝕜 n : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]
    {P : Matrix n n 𝕜} (hP : IsOrthogonalProj P) : P.IsHermitian :=
  hP.1

/-- An orthogonal projector is idempotent (`P * P = P`). -/
theorem IsOrthogonalProj.mul_self {𝕜 n : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]
    {P : Matrix n n 𝕜} (hP : IsOrthogonalProj P) : P * P = P :=
  hP.2

/-- An orthogonal projector satisfies `Pᴴ * P = P`. -/
theorem IsOrthogonalProj.conjTranspose_mul_self {𝕜 n : Type*} [Fintype n] [Semiring 𝕜]
    [StarRing 𝕜] {P : Matrix n n 𝕜} (hP : IsOrthogonalProj P) : Pᴴ * P = P := by
  rw [hP.1.eq, hP.2]

/-- The zero matrix is an orthogonal projector. -/
theorem isOrthogonalProj_zero {𝕜 n : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜] :
    IsOrthogonalProj (0 : Matrix n n 𝕜) :=
  ⟨Matrix.isHermitian_zero, Matrix.zero_mul 0⟩

/-- The identity matrix is an orthogonal projector. -/
theorem isOrthogonalProj_one {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    [StarRing 𝕜] :
    IsOrthogonalProj (1 : Matrix n n 𝕜) :=
  ⟨Matrix.isHermitian_one, Matrix.one_mul 1⟩

/-- The complement `1 - P` of an orthogonal projector over a `*`-ring is an orthogonal projector. -/
theorem IsOrthogonalProj.one_sub {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜] [StarRing 𝕜]
    {P : Matrix n n 𝕜} (hP : IsOrthogonalProj P) :
    IsOrthogonalProj (1 - P) := by
  refine ⟨Matrix.isHermitian_one.sub hP.1, ?_⟩
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.2]
  abel

/-- `1 - P` is an orthogonal projector iff `P` is an orthogonal projector. -/
theorem isOrthogonalProj_one_sub_iff {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜]
    [StarRing 𝕜] (P : Matrix n n 𝕜) :
    IsOrthogonalProj (1 - P) ↔ IsOrthogonalProj P :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.one_sub, fun h ↦ h.one_sub⟩

/-- Over an `RCLike` field, every orthogonal projector is positive semidefinite. -/
theorem IsOrthogonalProj.posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {P : Matrix n n 𝕜} (hP : IsOrthogonalProj P) : P.PosSemidef := by
  rw [← hP.conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- A square matrix `P` is a **nontrivial orthogonal projector** if it is an orthogonal projector
distinct from `0` and `1`. -/
def IsNontrivialProj {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜]
    (P : Matrix n n 𝕜) : Prop :=
  IsOrthogonalProj P ∧ P ≠ 0 ∧ P ≠ 1

/-- Definitional expansion of `Matrix.IsNontrivialProj`. -/
theorem isNontrivialProj_def {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜]
    (P : Matrix n n 𝕜) :
    IsNontrivialProj P = (IsOrthogonalProj P ∧ P ≠ 0 ∧ P ≠ 1) := by
  rfl

/-- Characterization of `Matrix.IsNontrivialProj`. -/
@[simp, grind =]
theorem isNontrivialProj_iff {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜]
    {P : Matrix n n 𝕜} :
    IsNontrivialProj P ↔ IsOrthogonalProj P ∧ P ≠ 0 ∧ P ≠ 1 := by
  rfl

/-- A nontrivial orthogonal projector is an orthogonal projector. -/
theorem IsNontrivialProj.isOrthogonalProj {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    [StarRing 𝕜] {P : Matrix n n 𝕜} (hP : IsNontrivialProj P) :
    IsOrthogonalProj P :=
  hP.1

/-- The complement `1 - P` of a nontrivial orthogonal projector is nontrivial. -/
theorem IsNontrivialProj.one_sub {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜] [StarRing 𝕜]
    {P : Matrix n n 𝕜} (hP : IsNontrivialProj P) :
    IsNontrivialProj (1 - P) := by
  refine ⟨hP.1.one_sub, ?_, ?_⟩
  · intro h
    exact hP.2.2 (sub_eq_zero.mp h).symm
  · intro h
    exact hP.2.1 (sub_eq_self.mp h)

/-- `1 - P` is a nontrivial orthogonal projector iff `P` is. -/
theorem isNontrivialProj_one_sub_iff {𝕜 n : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜]
    [StarRing 𝕜] (P : Matrix n n 𝕜) :
    IsNontrivialProj (1 - P) ↔ IsNontrivialProj P :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.one_sub, fun h ↦ h.one_sub⟩

end Projectors

section CommutantAndIrreducibility

/-- The commutant subalgebra `S' = {X | ∀ A ∈ S, X * A = A * X}` of a matrix subset
`S : Set (Matrix n n R)` over a commutative semiring `R`. -/
def operatorCommutant {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n R)) : Subalgebra R (Matrix n n R) where
  carrier := { X : Matrix n n R | ∀ A ∈ S, X * A = A * X }
  mul_mem' {X Y} hX hY A hA := by
    rw [Matrix.mul_assoc, hY A hA, ← Matrix.mul_assoc, hX A hA, Matrix.mul_assoc]
  one_mem' A _ := by simp
  add_mem' {X Y} hX hY A hA := by rw [add_mul, mul_add, hX A hA, hY A hA]
  zero_mem' A _ := by simp
  algebraMap_mem' c A _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Carrier set expansion of `Matrix.operatorCommutant`. -/
theorem operatorCommutant_def {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n R)) :
    (operatorCommutant S : Set (Matrix n n R)) =
      { X : Matrix n n R | ∀ A ∈ S, X * A = A * X } := by
  rfl

/-- Membership characterization for `Matrix.operatorCommutant`. -/
@[simp, grind =]
theorem mem_operatorCommutant {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    {S : Set (Matrix n n R)} {X : Matrix n n R} :
    X ∈ operatorCommutant S ↔ ∀ A ∈ S, X * A = A * X := by
  rfl

/-- Taking the commutant reverses inclusion (`S ⊆ T → T' ≤ S'`). -/
theorem operatorCommutant_antitone {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    {S T : Set (Matrix n n R)} (hST : S ⊆ T) :
    operatorCommutant T ≤ operatorCommutant S :=
  fun _ hX A hA ↦ hX A (hST hA)

/-- The commutant of `S` coincides with the commutant of the `R`-subalgebra generated by `S`. -/
theorem operatorCommutant_adjoin {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n R)) :
    operatorCommutant (Algebra.adjoin R S : Set (Matrix n n R)) = operatorCommutant S := by
  refine le_antisymm (operatorCommutant_antitone Algebra.subset_adjoin) fun X hX A hA ↦ ?_
  change A ∈ Algebra.adjoin R S at hA
  induction hA using Algebra.adjoin_induction with
  | mem B hB => exact hX B hB
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add B C _ _ hB hC => rw [mul_add, add_mul, hB, hC]
  | mul B C _ _ hB hC =>
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, hC, ← Matrix.mul_assoc]

/-- Self-adjointness of a matrix set (`A ∈ S → Aᴴ ∈ S`). -/
def IsSelfAdjointOpSet {R n : Type*} [Star R] (S : Set (Matrix n n R)) : Prop :=
  ∀ A ∈ S, Aᴴ ∈ S

/-- Definitional expansion of `Matrix.IsSelfAdjointOpSet`. -/
theorem isSelfAdjointOpSet_def {R n : Type*} [Star R] (S : Set (Matrix n n R)) :
    IsSelfAdjointOpSet S = (∀ A ∈ S, Aᴴ ∈ S) := by
  rfl

/-- Characterization of `Matrix.IsSelfAdjointOpSet`. -/
@[simp, grind =]
theorem isSelfAdjointOpSet_iff {R n : Type*} [Star R] {S : Set (Matrix n n R)} :
    IsSelfAdjointOpSet S ↔ ∀ A ∈ S, Aᴴ ∈ S := by
  rfl

/-- If `S` is self-adjoint, then its commutant `operatorCommutant S` is also self-adjoint. -/
theorem IsSelfAdjointOpSet.isSelfAdjointOpSet_operatorCommutant {R n : Type*}
    [CommSemiring R] [StarRing R] [Fintype n] [DecidableEq n]
    {S : Set (Matrix n n R)} (hS : IsSelfAdjointOpSet S) :
    IsSelfAdjointOpSet (operatorCommutant S : Set (Matrix n n R)) := by
  intro X hX A hA
  have hcomm : X * Aᴴ = Aᴴ * X := hX Aᴴ (hS A hA)
  calc Xᴴ * A = (Aᴴ * X)ᴴ := by simp [Matrix.conjTranspose_mul]
    _ = (X * Aᴴ)ᴴ := by rw [hcomm]
    _ = A * Xᴴ := by simp [Matrix.conjTranspose_mul]

/-- A matrix set `S : Set (Matrix n n R)` acts **irreducibly** on `n → R` if every `R`-submodule
invariant under `A.mulVec` for all `A ∈ S` is either `⊥` or `⊤`. -/
def IsIrreducibleOpSet {R n : Type*} [Fintype n] [Semiring R] (S : Set (Matrix n n R)) : Prop :=
  ∀ W : Submodule R (n → R), (∀ A ∈ S, ∀ v ∈ W, A.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Definitional expansion of `Matrix.IsIrreducibleOpSet`. -/
theorem isIrreducibleOpSet_def {R n : Type*} [Fintype n] [Semiring R] (S : Set (Matrix n n R)) :
    IsIrreducibleOpSet S =
      (∀ W : Submodule R (n → R), (∀ A ∈ S, ∀ v ∈ W, A.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) := by
  rfl

/-- Characterization of `Matrix.IsIrreducibleOpSet`. -/
@[simp, grind =]
theorem isIrreducibleOpSet_iff {R n : Type*} [Fintype n] [Semiring R]
    {S : Set (Matrix n n R)} :
    IsIrreducibleOpSet S ↔
      ∀ W : Submodule R (n → R), (∀ A ∈ S, ∀ v ∈ W, A.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  rfl

/-- Irreducibility of a set `S` is equivalent to irreducibility of the generated unital
`R`-subalgebra `Algebra.adjoin R S`. -/
theorem isIrreducibleOpSet_adjoin_iff {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n R)) :
    IsIrreducibleOpSet (Algebra.adjoin R S : Set (Matrix n n R)) ↔ IsIrreducibleOpSet S := by
  refine ⟨fun h W hW ↦ h W fun A hA v hv ↦ ?_,
    fun h W hW ↦ h W fun A hA ↦ hW A (Algebra.subset_adjoin hA)⟩
  change A ∈ Algebra.adjoin R S at hA
  induction hA using Algebra.adjoin_induction generalizing v with
  | mem B hB => exact hW B hB v hv
  | algebraMap r =>
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using W.smul_mem r hv
  | add B C _ _ hB hC =>
    rw [Matrix.add_mulVec]
    exact W.add_mem (hB v hv) (hC v hv)
  | mul B C _ _ hB hC =>
    rw [← Matrix.mulVec_mulVec]
    exact hB (C.mulVec v) (hC v hv)

end CommutantAndIrreducibility

section SchurAndBurnside

/-- **Schur's lemma (forward direction)** over an algebraically closed field: if
`S : Set (Matrix n n 𝕜)` acts irreducibly on `n → 𝕜`, then its commutant `operatorCommutant S`
consists solely of scalar multiples of the identity (`= ⊥`). -/
theorem schurLemma_of_isIrreducibleOpSet {𝕜 n : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
    [Fintype n] [DecidableEq n] {S : Set (Matrix n n 𝕜)} (hS : IsIrreducibleOpSet S) :
    operatorCommutant S = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  by_cases hn : IsEmpty n
  · have hzero : X = 0 := Subsingleton.elim X 0
    rw [hzero]
    exact Subalgebra.zero_mem ⊥
  · have : Nonempty n := not_isEmpty_iff.mp hn
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue X.mulVecLin
    let W : Submodule 𝕜 (n → 𝕜) := Module.End.eigenspace X.mulVecLin μ
    have hW_ne : W ≠ ⊥ := hμ
    have hW_inv : ∀ A ∈ S, ∀ v ∈ W, A.mulVec v ∈ W := by
      intro A hA v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change X.mulVec (A.mulVec v) = μ • A.mulVec v
      rw [Matrix.mulVec_mulVec, mem_operatorCommutant.mp hX A hA, ← Matrix.mulVec_mulVec]
      change A.mulVec (X.mulVecLin v) = μ • A.mulVec v
      rw [hv, Matrix.mulVec_smul]
    have hW_top : W = ⊤ := (hS W hW_inv).resolve_left hW_ne
    have hX_eq : X = algebraMap 𝕜 (Matrix n n 𝕜) μ := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      let ej : n → 𝕜 := Pi.single j 1
      have hej : ej ∈ W := by rw [hW_top]; trivial
      rw [Module.End.mem_eigenspace_iff] at hej
      have hcomp := congrFun hej i
      change (X.mulVec ej) i = (μ • ej) i at hcomp
      simpa [ej, Matrix.mulVec_single, mul_one, Pi.single_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.one_apply] using hcomp
    rw [hX_eq]
    exact Subalgebra.algebraMap_mem ⊥ μ

private lemma toEuclideanLin_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma euclidean_inner_toEuclideanLin_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪Aᴴ.toEuclideanLin x, y⟫_ℂ = ⟪x, A.toEuclideanLin y⟫_ℂ := by
  have h1 : ⟪Aᴴ.toEuclideanLin x, y⟫_ℂ = ∑ i : n, star ((Aᴴ *ᵥ x.ofLp) i) * y.ofLp i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h2 : ⟪x, A.toEuclideanLin y⟫_ℂ = ∑ i : n, star (x.ofLp i) * (A *ᵥ y.ofLp) i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [h1, h2]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Schur's lemma for self-adjoint sets**: over `ℂ`, a self-adjoint operator set
`S : Set (Matrix n n ℂ)` has scalar commutant `operatorCommutant S = ⊥` if and only if `S` is
irreducible (`IsIrreducibleOpSet S`). -/
theorem schurLemma_of_isSelfAdjointOpSet {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (Matrix n n ℂ)} (hS : IsSelfAdjointOpSet S) :
    operatorCommutant S = ⊥ ↔ IsIrreducibleOpSet S := by
  refine ⟨fun hcomm W hW ↦ ?_, fun hS_irred ↦ schurLemma_of_isIrreducibleOpSet hS_irred⟩
  by_cases hn : IsEmpty n
  · left
    exact Subsingleton.elim W ⊥
  · have : Nonempty n := not_isEmpty_iff.mp hn
    let e : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := (WithLp.linearEquiv 2 ℂ (n → ℂ))
    let W' : Submodule ℂ (EuclideanSpace ℂ n) := W.comap e.toLinearMap
    let P_op : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := W'.starProjection
    let P : Matrix n n ℂ := Matrix.toEuclideanLin.symm P_op.toLinearMap
    have hP_toLin : P.toEuclideanLin = P_op.toLinearMap :=
      Matrix.toEuclideanLin.apply_symm_apply P_op.toLinearMap
    have hW'_inv : ∀ A ∈ S, ∀ x ∈ W', A.toEuclideanLin x ∈ W' := by
      intro A hA x hx
      change e (A.toEuclideanLin x) ∈ W
      have hxW : e x ∈ W := hx
      have heq : e (A.toEuclideanLin x) = A.mulVec (e x) := rfl
      rw [heq]
      exact hW A hA (e x) hxW
    have hW'_orth_inv : ∀ A ∈ S, ∀ u ∈ W'ᗮ, A.toEuclideanLin u ∈ W'ᗮ := by
      intro A hA u hu v hv
      have hAv : Aᴴ.toEuclideanLin v ∈ W' := hW'_inv Aᴴ (hS A hA) v hv
      rw [← euclidean_inner_toEuclideanLin_conjTranspose]
      exact (Submodule.mem_orthogonal W' u).mp hu (Aᴴ.toEuclideanLin v) hAv
    have hP_comm : P ∈ operatorCommutant S := by
      intro A hA
      apply Matrix.toEuclideanLin.injective
      ext x
      have hdecomp : x = P_op x + (x - P_op x) := (add_sub_cancel _ _).symm
      have hp_mem : P_op x ∈ W' := Submodule.starProjection_apply_mem W' x
      have hq_mem : x - P_op x ∈ W'ᗮ := Submodule.sub_starProjection_mem_orthogonal (K := W') x
      have hAp_fix : P_op (A.toEuclideanLin (P_op x)) = A.toEuclideanLin (P_op x) :=
        Submodule.starProjection_eq_self_iff.mpr (hW'_inv A hA (P_op x) hp_mem)
      have hAq_zero : P_op (A.toEuclideanLin (x - P_op x)) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff W').mpr
          (hW'_orth_inv A hA (x - P_op x) hq_mem)
      have hLHS : (P * A).toEuclideanLin x = P_op (A.toEuclideanLin x) := by
        rw [toEuclideanLin_mul_eq, LinearMap.comp_apply, hP_toLin]
        rfl
      have hRHS : (A * P).toEuclideanLin x = A.toEuclideanLin (P_op x) := by
        rw [toEuclideanLin_mul_eq, LinearMap.comp_apply, hP_toLin]
        rfl
      rw [hLHS, hRHS]
      conv_lhs => rw [hdecomp, map_add, map_add, hAp_fix, hAq_zero, add_zero]
    rw [hcomm, Algebra.mem_bot] at hP_comm
    obtain ⟨c, hc⟩ := hP_comm
    have hP_idem : P * P = P := by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_mul_eq, hP_toLin]
      exact LinearMap.ext fun x ↦
        Submodule.starProjection_eq_self_iff.mpr (W'.starProjection_apply_mem x)
    have hc_sq : c * c = c := by
      have h1 : (c * c) • (1 : Matrix n n ℂ) = c • (1 : Matrix n n ℂ) := by
        simpa [← hc, Algebra.algebraMap_eq_smul_one, smul_smul] using hP_idem
      have h00 := congrFun (congrFun h1 (Classical.arbitrary n)) (Classical.arbitrary n)
      simpa using h00
    have hc_cases : c = 0 ∨ c = 1 := by
      have hfac : c * (c - 1) = 0 := by linear_combination hc_sq
      rcases mul_eq_zero.mp hfac with rfl | h1
      · left; rfl
      · right; exact sub_eq_zero.mp h1
    rcases hc_cases with rfl | rfl
    · left
      rw [eq_bot_iff]
      intro v hv
      let x : EuclideanSpace ℂ n := e.symm v
      have hx : x ∈ W' := by simpa [W', x] using hv
      have hPx : P_op x = x := Submodule.starProjection_eq_self_iff.mpr hx
      have hP0 : P = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
      have hPop0 : P_op x = 0 := by
        calc P_op x = P.toEuclideanLin x := by rw [hP_toLin]; rfl
          _ = 0 := by simp [hP0]
      have hx0 : x = 0 := hPx.symm.trans hPop0
      have hv0 : v = 0 := by
        have := congrArg e hx0
        simpa [x] using this
      rw [hv0]
      exact Submodule.zero_mem ⊥
    · right
      rw [eq_top_iff]
      intro v _
      let x : EuclideanSpace ℂ n := e.symm v
      have hP1 : P = 1 := by simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
      have hPopx : P_op x = x := by
        calc P_op x = P.toEuclideanLin x := by rw [hP_toLin]; rfl
          _ = x := by simp [hP1]
      have hx : x ∈ W' := Submodule.starProjection_eq_self_iff.mp hPopx
      simpa [W', x] using hx

/-- **Burnside's theorem on matrix algebras**: over an algebraically closed field `𝕜`, a unital
subalgebra `𝔸 : Subalgebra 𝕜 (Matrix n n 𝕜)` acts irreducibly on `n → 𝕜` if and only if
`𝔸 = ⊤`. -/
theorem burnsideTheorem {𝕜 n : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Fintype n] [DecidableEq n]
    (𝔸 : Subalgebra 𝕜 (Matrix n n 𝕜)) :
    IsIrreducibleOpSet (𝔸 : Set (Matrix n n 𝕜)) ↔ 𝔸 = ⊤ := by
  by_cases hn : IsEmpty n
  · refine ⟨fun _ ↦ ?_, fun _ W _ ↦ ?_⟩
    · rw [eq_top_iff]; intro M _; rw [Subsingleton.elim M 0]; exact 𝔸.zero_mem
    · left; exact Subsingleton.elim W ⊥
  · have : Nonempty n := not_isEmpty_iff.mp hn
    exact (PaperLib.Matrix.subalgebra_eq_top_iff_forall_mulVec_mem_eq_bot_or_top 𝔸).symm

end SchurAndBurnside

section Witnesses

/-- Concrete `Fin 2` self-adjoint irreducible set witness:
`S = {E₀₁, E₁₀, E₀₀}` is self-adjoint, irreducible, has scalar commutant `⊥`, and generates
`Mat₂(ℂ)`. -/
theorem isIrreducibleOpSet_fin_two_selfAdjoint_witness :
    let S : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
      {Matrix.single 0 1 1, Matrix.single 1 0 1, Matrix.single 0 0 1}
    IsSelfAdjointOpSet S ∧ IsIrreducibleOpSet S ∧ operatorCommutant S = ⊥ ∧
      Algebra.adjoin ℂ S = ⊤ := by
  intro S
  have hSA : IsSelfAdjointOpSet S := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp
    · right; right; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcomm : operatorCommutant S = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    have h01 := hX (Matrix.single 0 1 1) (Or.inl rfl)
    have h00 := hX (Matrix.single 0 0 1) (Or.inr (Or.inr rfl))
    have hx01 : X 0 1 = 0 := by
      have h := congrFun (congrFun h00 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h.symm
    have hx10 : X 1 0 = 0 := by
      have h := congrFun (congrFun h00 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hx00_11 : X 0 0 = X 1 1 := by
      have h := congrFun (congrFun h01 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hXeq : X = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (X 0 0) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx01, hx10, hx00_11]
    rw [hXeq]
    exact Subalgebra.algebraMap_mem ⊥ (X 0 0)
  have hirred : IsIrreducibleOpSet S := (schurLemma_of_isSelfAdjointOpSet hSA).mp hcomm
  have htop : Algebra.adjoin ℂ S = ⊤ := by
    rw [← burnsideTheorem, isIrreducibleOpSet_adjoin_iff]
    exact hirred
  exact ⟨hSA, hirred, hcomm, htop⟩

/-- Sharpness of self-adjointness in Schur's lemma: the upper-triangular generator set
`B = {E₀₀, E₀₁}` has scalar commutant `⊥`, yet is NOT irreducible (the line `ℂ e₀` is
invariant), and fails `IsSelfAdjointOpSet`. -/
theorem operatorCommutant_eq_bot_not_isIrreducibleOpSet_fin_two :
    let B : Set (Matrix (Fin 2) (Fin 2) ℂ) := {Matrix.single 0 0 1, Matrix.single 0 1 1}
    operatorCommutant B = ⊥ ∧ ¬ IsIrreducibleOpSet B ∧ ¬ IsSelfAdjointOpSet B := by
  intro B
  have hcomm : operatorCommutant B = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    have h00 := hX (Matrix.single 0 0 1) (Or.inl rfl)
    have h01 := hX (Matrix.single 0 1 1) (Or.inr rfl)
    have hx01 : X 0 1 = 0 := by
      have h := congrFun (congrFun h00 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h.symm
    have hx10 : X 1 0 = 0 := by
      have h := congrFun (congrFun h00 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hx00_11 : X 0 0 = X 1 1 := by
      have h := congrFun (congrFun h01 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hXeq : X = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (X 0 0) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx01, hx10, hx00_11]
    rw [hXeq]
    exact Subalgebra.algebraMap_mem ⊥ (X 0 0)
  let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 0]}
  have hW_inv : ∀ A ∈ B, ∀ v ∈ W, A.mulVec v ∈ W := by
    intro A hA v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [Submodule.mem_span_singleton]
    rcases hA with rfl | rfl
    · refine ⟨c, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hmem : (![1, 0] : Fin 2 → ℂ) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp at h0
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : (![0, 1] : Fin 2 → ℂ) ∈ W := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
  have hnot_irred : ¬ IsIrreducibleOpSet B := fun h ↦ by
    rcases h W hW_inv with hbot | htop
    · exact hW_ne_bot hbot
    · exact hW_ne_top htop
  have hnot_sa : ¬ IsSelfAdjointOpSet B := by
    intro hsa
    have hmem := hsa (Matrix.single 0 1 1) (Or.inr rfl)
    rcases hmem with h1 | h2
    · have h := congrFun (congrFun h1 1) 0; simp at h
    · have h := congrFun (congrFun h2 1) 0; simp at h
  exact ⟨hcomm, hnot_irred, hnot_sa⟩

/-- Sharpness of algebraic closure in Burnside's theorem: over `ℝ`, the `2`-dimensional rotation
subalgebra `ℝ[J]` (`J = !![0, -1; 1, 0]`) acts irreducibly on `Fin 2 → ℝ`, yet `ℝ[J] ≠ ⊤`. -/
theorem isIrreducibleOpSet_real_complexRotation_ne_top :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let 𝔸 : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Algebra.adjoin ℝ {J}
    IsIrreducibleOpSet (𝔸 : Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧ 𝔸 ≠ ⊤ := by
  intro J 𝔸
  have hJ_mul : ∀ v : Fin 2 → ℝ, J.mulVec v = ![-(v 1), v 0] := by
    intro v; ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct]
  have hirred : IsIrreducibleOpSet (𝔸 : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hJvW : J.mulVec v ∈ W := hW J (Algebra.subset_adjoin rfl) v hvW
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
        intro hsq
        have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)
      let d : ℝ := v 0 ^ 2 + v 1 ^ 2
      have he0 : (![1, 0] : Fin 2 → ℝ) ∈ W := by
        have hlin : d⁻¹ • (v 0 • v + (-v 1) • J.mulVec v) = ![1, 0] := by
          ext i
          fin_cases i
          · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hJ_mul]
            change d⁻¹ * (v 0 * v 0 + (-v 1) * (-v 1)) = 1
            dsimp only [d]; field_simp [hv_sq]
          · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hJ_mul]
            change d⁻¹ * (v 0 * v 1 + (-v 1) * v 0) = 0
            ring
        rw [← hlin]
        exact W.smul_mem d⁻¹ (W.add_mem (W.smul_mem (v 0) hvW) (W.smul_mem (-v 1) hJvW))
      have he1 : (![0, 1] : Fin 2 → ℝ) ∈ W := by
        have hJe0 : J.mulVec ![1, 0] = ![0, 1] := by
          rw [hJ_mul]; ext i; fin_cases i <;> simp
        rw [← hJe0]
        exact hW J (Algebra.subset_adjoin rfl) _ he0
      intro x _
      have hx : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
        ext i; fin_cases i <;> simp
      rw [hx]
      exact W.add_mem (W.smul_mem (x 0) he0) (W.smul_mem (x 1) he1)
  have hne_top : 𝔸 ≠ ⊤ := by
    intro htop
    have hmem : Matrix.single (0 : Fin 2) 0 (1 : ℝ) ∈ 𝔸 := by rw [htop]; trivial
    have hskew_diag : ∀ A ∈ 𝔸, A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0 := by
      intro A hA
      change A ∈ Algebra.adjoin ℝ {J} at hA
      induction hA using Algebra.adjoin_induction with
      | mem B hB =>
        rcases Set.mem_singleton_iff.mp hB with rfl
        simp [J]
      | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
      | add B C _ _ hB hC =>
        simp only [Matrix.add_apply]
        exact ⟨by linarith [hB.1, hC.1], by linarith [hB.2, hC.2]⟩
      | mul B C _ _ hB hC =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ⟨by rw [hB.1, hB.2, hC.1, hC.2]; ring,
          by rw [hB.1, hB.2, hC.1, hC.2]; ring⟩
    have hbad := (hskew_diag _ hmem).1
    simp at hbad
  exact ⟨hirred, hne_top⟩

end Witnesses

end Matrix
