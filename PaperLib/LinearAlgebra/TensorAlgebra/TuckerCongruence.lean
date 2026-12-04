module

public import PaperLib.LinearAlgebra.TensorAlgebra.Conjugation
public import PaperLib.LinearAlgebra.TensorAlgebra.TruncatedTensor
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multi-Mode Tucker Matrix-Tensor Congruence and the Universal Truncation Homomorphism

Given a commutative semiring `R` and a matrix `A : Matrix ι κ R` over a finite column alphabet `κ`,
simultaneous action by `A` along every tensor mode defines multi-mode Tucker matrix-tensor
congruence on fixed-level coordinate tensors `LevelTensor R κ j` and on the $k$-truncated coordinate
tensor algebra `TruncatedTensor R κ k`, bridging coordinate-free tensor algebras
`TensorAlgebra R (ι → R)` with `TruncatedTensor R ι k`:

1. **Level-`j` Tucker congruence (`LevelTensor.tuckerCongr`, `LevelTensor.tuckerCongrLinearMap`)**:
   maps `C : LevelTensor R κ j` to `w ↦ ∑ α : Fin j → κ, (∏ u : Fin j, A (w u) (α u)) * C α`,
   satisfying $R$-linearity, identity and multiplicative matrix functoriality, degree-`j` scalar
   homogeneity `tuckerCongr (c • A) C = (c ^ j) • tuckerCongr A C`, signed word-reversal antipode
   commutation over commutative rings, explicit coordinate formulas at levels `1, 2, 3`, and matrix
   specializations `A.mulVec v` (`j = 1`) and `A * M * A.transpose` (`j = 2`).
2. **Levelwise truncated Tucker congruence (`TruncatedTensor.tuckerCongr`,
   `TruncatedTensor.tuckerCongrLinearMap`, `TruncatedTensor.tuckerCongrAlgHom`)**: acts levelwise on
   `TruncatedTensor R κ k` as a unital $R$-algebra homomorphism preserving `levelZero`, binary and
   iterated deconcatenation products, identity and matrix multiplication, the coordinate antipode,
   and `TruncatedTensor.IsAntipodeInvertible`.
3. **Congruence coordinate polynomials (`LevelTensor.tuckerCoordPoly`)**: represents each entry
   `(tuckerCongr A C) w` as a degree-`j` homogeneous multivariate polynomial in
   `MvPolynomial (ι × κ) R` evaluated at the matrix entries `(i, β) ↦ A i β`.
4. **Universal truncation homomorphism (`TruncatedTensor.inclLinearMap`,
   `TruncatedTensor.ofTensorAlgebra`)**: lifts the level-`1` coordinate inclusion over an arbitrary
   alphabet `ι` to the canonical $R$-algebra homomorphism
   `TensorAlgebra R (ι → R) →ₐ[R] TruncatedTensor R ι k`, with exact pure-product and pure-tensor
   coordinate formulas, antipode commutation over commutative rings, and Tucker equivariance along
   `TensorAlgebra.map A.mulVecLin`.
5. **Concrete integer witnesses**: explicit matrices and truncated tensors over `ℤ` and `Fin 2`
   witnessing non-identity antipode-invertible Tucker congruence and non-invertible boundary cases.

## Main declarations

- `LevelTensor.tuckerCongr`, `LevelTensor.tuckerCongrLinearMap`: multi-mode Tucker congruence on
  fixed-level coordinate tensors and its bundled $R$-linear map, with `LevelTensor.tuckerCongr_one`,
  `LevelTensor.tuckerCongr_mul_matrix`, `LevelTensor.tuckerCongr_smul_matrix`,
  `LevelTensor.tuckerCongr_antipode`, `LevelTensor.oneEquiv_tuckerCongr_symm`, and
  `LevelTensor.twoEquivMatrix_tuckerCongr_symm`.
- `LevelTensor.tuckerCoordPoly`, `LevelTensor.isHomogeneous_tuckerCoordPoly`,
  `LevelTensor.aeval_tuckerCoordPoly`, `LevelTensor.eval_tuckerCoordPoly`: homogeneous coordinate
  polynomials in `MvPolynomial (ι × κ) R` for Tucker congruence entries.
- `TruncatedTensor.tuckerCongr`, `TruncatedTensor.tuckerCongrLinearMap`,
  `TruncatedTensor.tuckerCongrAlgHom`: levelwise Tucker congruence on `TruncatedTensor R κ k` as an
  $R$-linear map and unital $R$-algebra homomorphism, with
  `TruncatedTensor.tuckerCongr_iteratedMul`, `TruncatedTensor.tuckerCongr_antipode`, and
  `TruncatedTensor.IsAntipodeInvertible.tuckerCongr`.
- `TruncatedTensor.inclLinearMap`, `TruncatedTensor.ofTensorAlgebra`: level-`1` coordinate inclusion
  and universal truncation $R$-algebra homomorphism from `TensorAlgebra R (ι → R)`, with
  `TruncatedTensor.coeff_ofTensorAlgebra_tprod`, `TruncatedTensor.ofTensorAlgebra_antipode`, and
  `TruncatedTensor.ofTensorAlgebra_map_mulVecLin`.
- `TruncatedTensor.exists_tuckerCongr_ne_self_and_isAntipodeInvertible_int`: concrete witness over
  `ℤ` and `Fin 2`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Fixed-level multi-mode Tucker congruence and coordinate polynomials -/

namespace LevelTensor

section CommSemiring

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ] {j : ℕ}

/-- Multi-mode Tucker matrix-tensor congruence on level-`j` coordinate tensors: `A : Matrix ι κ R`
acts simultaneously along all `j` modes of `C : LevelTensor R κ j` via
`w ↦ ∑ α : Fin j → κ, (∏ u : Fin j, A (w u) (α u)) * C α`. -/
def tuckerCongr (A : Matrix ι κ R) (C : LevelTensor R κ j) : LevelTensor R ι j :=
  fun w ↦ ∑ α : Fin j → κ, (∏ u : Fin j, A (w u) (α u)) * C α

/-- Definitional unfolding of `LevelTensor.tuckerCongr A C`. -/
theorem tuckerCongr_def (A : Matrix ι κ R) (C : LevelTensor R κ j) :
    tuckerCongr A C = fun w ↦ ∑ α : Fin j → κ, (∏ u : Fin j, A (w u) (α u)) * C α :=
  rfl

/-- Evaluating `LevelTensor.tuckerCongr A C` at a length-`j` word `w` gives
`∑ α, (∏ u, A (w u) (α u)) * C α`. -/
@[simp, grind =]
theorem tuckerCongr_apply (A : Matrix ι κ R) (C : LevelTensor R κ j) (w : Fin j → ι) :
    tuckerCongr A C w = ∑ α : Fin j → κ, (∏ u : Fin j, A (w u) (α u)) * C α :=
  rfl

/-- `LevelTensor.tuckerCongr A` sends the zero tensor to zero. -/
@[simp]
theorem tuckerCongr_zero (A : Matrix ι κ R) :
    tuckerCongr A (0 : LevelTensor R κ j) = 0 := by
  ext w
  simp

/-- `LevelTensor.tuckerCongr A` preserves coordinatewise addition. -/
theorem tuckerCongr_add (A : Matrix ι κ R) (C₁ C₂ : LevelTensor R κ j) :
    tuckerCongr A (C₁ + C₂) = tuckerCongr A C₁ + tuckerCongr A C₂ := by
  ext w
  simp [mul_add, Finset.sum_add_distrib]

/-- `LevelTensor.tuckerCongr A` commutes with scalar multiplication. -/
theorem tuckerCongr_smul (A : Matrix ι κ R) (c : R) (C : LevelTensor R κ j) :
    tuckerCongr A (c • C) = c • tuckerCongr A C := by
  ext w
  simp only [tuckerCongr_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ mul_left_comm _ c (C α)

/-- Level-`j` multi-mode Tucker congruence bundled as an `R`-linear map
`LevelTensor R κ j →ₗ[R] LevelTensor R ι j`. -/
def tuckerCongrLinearMap (A : Matrix ι κ R) (j : ℕ) :
    LevelTensor R κ j →ₗ[R] LevelTensor R ι j where
  toFun := tuckerCongr A
  map_add' := tuckerCongr_add A
  map_smul' := tuckerCongr_smul A

/-- Definitional unfolding of `LevelTensor.tuckerCongrLinearMap A j`. -/
theorem tuckerCongrLinearMap_def (A : Matrix ι κ R) (j : ℕ) :
    tuckerCongrLinearMap A j =
      { toFun := tuckerCongr A
        map_add' := tuckerCongr_add A
        map_smul' := tuckerCongr_smul A } :=
  rfl

/-- Applying `LevelTensor.tuckerCongrLinearMap A j` to `C` yields `LevelTensor.tuckerCongr A C`. -/
@[simp, grind =]
theorem tuckerCongrLinearMap_apply (A : Matrix ι κ R) (j : ℕ) (C : LevelTensor R κ j) :
    tuckerCongrLinearMap A j C = tuckerCongr A C :=
  rfl

/-- At level `0`, Tucker congruence preserves the empty-word scalar coordinate. -/
theorem tuckerCongr_elim0 (A : Matrix ι κ R) (C : LevelTensor R κ 0) (w : Fin 0 → ι) :
    tuckerCongr A C w = C Fin.elim0 := by
  rw [tuckerCongr_apply, Fintype.sum_eq_single Fin.elim0
    (fun α hα ↦ absurd (Subsingleton.elim α Fin.elim0) hα)]
  simp

/-- Scaling the matrix `A` by `c : R` scales level-`j` Tucker congruence by `c ^ j`. -/
theorem tuckerCongr_smul_matrix (c : R) (A : Matrix ι κ R) (C : LevelTensor R κ j) :
    tuckerCongr (c • A) C = (c ^ j) • tuckerCongr A C := by
  ext w
  simp only [tuckerCongr_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, mul_assoc]

/-- Bundled linear-map form of degree-`j` homogeneity `tuckerCongrLinearMap (c • A) j`. -/
theorem tuckerCongrLinearMap_smul (c : R) (A : Matrix ι κ R) (j : ℕ) :
    tuckerCongrLinearMap (c • A) j = (c ^ j) • tuckerCongrLinearMap A j := by
  ext C w
  exact congrFun (tuckerCongr_smul_matrix c A C) w

end CommSemiring

section Functoriality

/-- Acting by the identity matrix `1 : Matrix ι ι R` on `LevelTensor R ι j` is the identity. -/
@[simp]
theorem tuckerCongr_one {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] {j : ℕ}
    (C : LevelTensor R ι j) :
    tuckerCongr (1 : Matrix ι ι R) C = C := by
  ext w
  rw [tuckerCongr_apply, Fintype.sum_eq_single w]
  · simp
  · intro α hα
    have hex : ∃ u : Fin j, w u ≠ α u := by
      by_contra hall
      push Not at hall
      exact hα (funext hall).symm
    rcases hex with ⟨u, hu⟩
    have hzero : (∏ v : Fin j, (1 : Matrix ι ι R) (w v) (α v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) (Matrix.one_apply_ne hu)
    rw [hzero, zero_mul]

/-- `LevelTensor.tuckerCongrLinearMap` sends the identity matrix to `LinearMap.id`. -/
@[simp]
theorem tuckerCongrLinearMap_one {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (j : ℕ) :
    tuckerCongrLinearMap (1 : Matrix ι ι R) j = LinearMap.id :=
  LinearMap.ext tuckerCongr_one

/-- Covariant functoriality of `LevelTensor.tuckerCongr` with respect to matrix multiplication:
`tuckerCongr (A * B) C = tuckerCongr A (tuckerCongr B C)`. -/
theorem tuckerCongr_mul_matrix {R ι κ ν : Type*} [CommSemiring R] [Fintype κ] [Fintype ν] {j : ℕ}
    (A : Matrix ι κ R) (B : Matrix κ ν R) (C : LevelTensor R ν j) :
    tuckerCongr (A * B) C = tuckerCongr A (tuckerCongr B C) := by
  ext w
  simp only [tuckerCongr_apply, Matrix.mul_apply]
  have hprod : ∀ γ : Fin j → ν,
      (∏ u : Fin j, ∑ β : κ, A (w u) β * B β (γ u)) =
        ∑ β : Fin j → κ, (∏ u : Fin j, A (w u) (β u)) * ∏ u : Fin j, B (β u) (γ u) := by
    intro γ
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.prod_mul_distrib
  simp_rw [hprod, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ (Finset.mul_sum _ _ _).symm

/-- Bundled linear-map composition law for `LevelTensor.tuckerCongrLinearMap`. -/
theorem tuckerCongrLinearMap_mul {R ι κ ν : Type*} [CommSemiring R] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ R) (B : Matrix κ ν R) (j : ℕ) :
    tuckerCongrLinearMap (A * B) j =
      (tuckerCongrLinearMap A j).comp (tuckerCongrLinearMap B j) :=
  LinearMap.ext (tuckerCongr_mul_matrix A B)

end Functoriality

section CommRing

variable {R ι κ : Type*} [CommRing R] [Fintype κ] {j : ℕ}

/-- `LevelTensor.tuckerCongr A` commutes with negation over a commutative ring. -/
theorem tuckerCongr_neg (A : Matrix ι κ R) (C : LevelTensor R κ j) :
    tuckerCongr A (-C) = -tuckerCongr A C :=
  map_neg (tuckerCongrLinearMap A j) C

/-- `LevelTensor.tuckerCongr A` preserves subtraction over a commutative ring. -/
theorem tuckerCongr_sub (A : Matrix ι κ R) (C₁ C₂ : LevelTensor R κ j) :
    tuckerCongr A (C₁ - C₂) = tuckerCongr A C₁ - tuckerCongr A C₂ :=
  map_sub (tuckerCongrLinearMap A j) C₁ C₂

/-- Over a commutative ring, level-`j` Tucker congruence commutes with the signed word-reversal
antipode `LevelTensor.antipode j`. -/
theorem tuckerCongr_antipode (A : Matrix ι κ R) (C : LevelTensor R κ j) :
    tuckerCongr A (antipode j C) = antipode j (tuckerCongr A C) := by
  ext w
  simp only [tuckerCongr_apply, antipode_apply, Finset.mul_sum]
  let revWord : (Fin j → κ) ≃ (Fin j → κ) :=
    { toFun := fun α ↦ α ∘ Fin.rev
      invFun := fun α ↦ α ∘ Fin.rev
      left_inv := fun α ↦ funext fun u ↦ by simp
      right_inv := fun α ↦ funext fun u ↦ by simp }
  rw [← revWord.sum_comp]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [revWord, Equiv.coe_fn_mk]
  have hrev : (β ∘ Fin.rev) ∘ Fin.rev = β := funext fun u ↦ by simp
  have hprod : (∏ u : Fin j, A (w u) ((β ∘ Fin.rev) u)) =
      ∏ u : Fin j, A ((w ∘ Fin.rev) u) (β u) := by
    rw [← Equiv.prod_comp (Fin.revPerm : Fin j ≃ Fin j)]
    simp
  rw [hrev, hprod]
  ring

end CommRing

section LowLevelAndMatrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ]

/-- Explicit coordinate expansion of level-`1` Tucker congruence. -/
theorem tuckerCongr_level_one (A : Matrix ι κ R) (C : LevelTensor R κ 1) (w : Fin 1 → ι) :
    tuckerCongr A C w = ∑ β₀ : κ, A (w 0) β₀ * C ![β₀] := by
  let e₁ : κ ≃ (Fin 1 → κ) :=
    { toFun := fun β₀ ↦ ![β₀]
      invFun := fun α ↦ α 0
      left_inv := fun _ ↦ rfl
      right_inv := fun α ↦ funext fun u ↦ by fin_cases u; rfl }
  rw [tuckerCongr_apply, ← e₁.sum_comp]
  refine Finset.sum_congr rfl fun β₀ _ ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- Explicit coordinate expansion of level-`2` Tucker congruence. -/
theorem tuckerCongr_level_two (A : Matrix ι κ R) (C : LevelTensor R κ 2) (w : Fin 2 → ι) :
    tuckerCongr A C w = ∑ β₀ : κ, ∑ β₁ : κ, A (w 0) β₀ * A (w 1) β₁ * C ![β₀, β₁] := by
  let e₂ : κ × κ ≃ (Fin 2 → κ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun α ↦ (α 0, α 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun α ↦ funext fun u ↦ by fin_cases u <;> rfl }
  rw [tuckerCongr_apply, ← e₂.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β₀ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
  rw [Fin.prod_univ_two]
  rfl

/-- Explicit coordinate expansion of level-`3` Tucker congruence. -/
theorem tuckerCongr_level_three (A : Matrix ι κ R) (C : LevelTensor R κ 3) (w : Fin 3 → ι) :
    tuckerCongr A C w =
      ∑ β₀ : κ, ∑ β₁ : κ, ∑ β₂ : κ,
        A (w 0) β₀ * A (w 1) β₁ * A (w 2) β₂ * C ![β₀, β₁, β₂] := by
  let e₃ : κ × κ × κ ≃ (Fin 3 → κ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun α ↦ (α 0, α 1, α 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun α ↦ funext fun u ↦ by fin_cases u <;> rfl }
  rw [tuckerCongr_apply, ← e₃.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
  rw [Fin.prod_univ_three]
  rfl

/-- Under `LevelTensor.oneEquiv`, level-`1` Tucker congruence by `A` coincides with matrix-vector
multiplication `A.mulVec v`. -/
theorem oneEquiv_tuckerCongr_symm (A : Matrix ι κ R) (v : κ → R) :
    oneEquiv R ι (tuckerCongr A ((oneEquiv R κ).symm v)) = A.mulVec v := by
  ext i
  rw [oneEquiv_apply, tuckerCongr_level_one, Matrix.mulVec_apply_eq_sum]
  rfl

/-- Under `LevelTensor.twoEquivMatrix`, level-`2` Tucker congruence by `A` coincides with two-sided
matrix congruence `A * M * A.transpose`. -/
theorem twoEquivMatrix_tuckerCongr_symm (A : Matrix ι κ R) (M : Matrix κ κ R) :
    twoEquivMatrix R ι (tuckerCongr A ((twoEquivMatrix R κ).symm M)) = A * M * A.transpose := by
  ext i₁ i₂
  rw [twoEquivMatrix_apply, tuckerCongr_level_two]
  simp only [twoEquivMatrix_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₀ _ ↦ ?_
  ring

end LowLevelAndMatrix

section CoordPoly

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ] {j : ℕ}

/-- Congruence coordinate polynomial in `MvPolynomial (ι × κ) R` representing the `w`-entry of
level-`j` Tucker congruence on `C : LevelTensor R κ j` in formal matrix indeterminates
`X (i, β)`. -/
noncomputable def tuckerCoordPoly (C : LevelTensor R κ j) (w : Fin j → ι) :
    MvPolynomial (ι × κ) R :=
  ∑ α : Fin j → κ, MvPolynomial.C (C α) * ∏ u : Fin j, MvPolynomial.X (w u, α u)

/-- Definitional unfolding of `LevelTensor.tuckerCoordPoly C w`. -/
theorem tuckerCoordPoly_def (C : LevelTensor R κ j) (w : Fin j → ι) :
    tuckerCoordPoly C w =
      ∑ α : Fin j → κ, MvPolynomial.C (C α) * ∏ u : Fin j, MvPolynomial.X (w u, α u) :=
  rfl

/-- Every congruence coordinate polynomial `LevelTensor.tuckerCoordPoly C w` is homogeneous of
total degree `j`. -/
theorem isHomogeneous_tuckerCoordPoly (C : LevelTensor R κ j) (w : Fin j → ι) :
    (tuckerCoordPoly C w).IsHomogeneous j := by
  rw [tuckerCoordPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
  have hC : (MvPolynomial.C (C α) : MvPolynomial (ι × κ) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (ι × κ) (C α)
  have hX : (∏ u : Fin j, (MvPolynomial.X (w u, α u) : MvPolynomial (ι × κ) R)).IsHomogeneous
      (∑ _u : Fin j, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ (fun _ ↦ 1) fun u _ ↦
      MvPolynomial.isHomogeneous_X R (w u, α u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hX
  simpa using hC.mul hX

/-- Evaluating `LevelTensor.tuckerCoordPoly C w` via `MvPolynomial.aeval` at the matrix entries
`p ↦ A p.1 p.2` recovers `LevelTensor.tuckerCongr A C w`. -/
@[simp] theorem aeval_tuckerCoordPoly (A : Matrix ι κ R) (C : LevelTensor R κ j)
    (w : Fin j → ι) :
    MvPolynomial.aeval (fun p : ι × κ ↦ A p.1 p.2) (tuckerCoordPoly C w) =
      tuckerCongr A C w := by
  rw [tuckerCoordPoly_def, tuckerCongr_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [map_prod, mul_comm]

/-- Evaluating `LevelTensor.tuckerCoordPoly C w` via `MvPolynomial.eval` at the matrix entries
`p ↦ A p.1 p.2` recovers `LevelTensor.tuckerCongr A C w`. -/
@[simp] theorem eval_tuckerCoordPoly (A : Matrix ι κ R) (C : LevelTensor R κ j)
    (w : Fin j → ι) :
    MvPolynomial.eval (fun p : ι × κ ↦ A p.1 p.2) (tuckerCoordPoly C w) =
      tuckerCongr A C w := by
  rw [← MvPolynomial.coe_aeval_eq_eval, AlgHom.coe_toRingHom, aeval_tuckerCoordPoly]

end CoordPoly

end LevelTensor

/-! ### 2. Levelwise truncated Tucker congruence and universal truncation homomorphism -/

namespace TruncatedTensor

section TuckerCongr

section Helpers

private lemma prod_splitWordEquiv_symm {R ι κ : Type*} [CommSemiring R]
    (A : Matrix ι κ R) {a b m : ℕ} (hab : a + b = m) (w : Fin m → ι)
    (α₁ : Fin a → κ) (α₂ : Fin b → κ) :
    (∏ u : Fin m, A (w u) ((Fin.splitWordEquiv a b hab).symm (α₁, α₂) u)) =
      (∏ u₁ : Fin a, A (Fin.take a (by omega) w u₁) (α₁ u₁)) *
        ∏ u₂ : Fin b, A (Fin.subword a b (by omega) w u₂) (α₂ u₂) := by
  let e : Fin a ⊕ Fin b ≃ Fin m := finSumFinEquiv.trans (finCongr hab)
  rw [← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun u₁ _ ↦ ?_
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.splitWordEquiv_symm_apply, u₁.isLt, ↓reduceDIte, Fin.eta,
      Fin.take_apply]
    rfl
  · refine Finset.prod_congr rfl fun u₂ _ ↦ ?_
    have hlt : ¬ ((e (Sum.inr u₂)).val < a) := by
      simp [e]
    simp only [Fin.splitWordEquiv_symm_apply, hlt, ↓reduceDIte, Fin.subword_apply]
    have hw : e (Sum.inr u₂) = ⟨a + u₂.val, by omega⟩ := by
      ext; simp [e]
    have hα : (⟨(e (Sum.inr u₂)).val - a, by omega⟩ : Fin b) = u₂ := by
      ext; simp [e]
    exact congrArg₂ (fun i β ↦ A (w i) (α₂ β)) hw hα

end Helpers

section CommSemiring

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}

/-- Levelwise multi-mode Tucker congruence on the $k$-truncated coordinate tensor algebra, acting
at each level `j : Fin (k + 1)` via `LevelTensor.tuckerCongr A`. -/
def tuckerCongr (A : Matrix ι κ R) (S : TruncatedTensor R κ k) : TruncatedTensor R ι k :=
  ⟨fun j ↦ LevelTensor.tuckerCongr A (S.coeff j)⟩

/-- Definitional unfolding of `TruncatedTensor.tuckerCongr A S`. -/
theorem tuckerCongr_def (A : Matrix ι κ R) (S : TruncatedTensor R κ k) :
    tuckerCongr A S = ⟨fun j ↦ LevelTensor.tuckerCongr A (S.coeff j)⟩ :=
  rfl

/-- Level-`j` coordinate tensor of `TruncatedTensor.tuckerCongr A S` equals
`LevelTensor.tuckerCongr A (S.coeff j)`. -/
@[simp, grind =]
theorem coeff_tuckerCongr (A : Matrix ι κ R) (S : TruncatedTensor R κ k) (j : Fin (k + 1)) :
    (tuckerCongr A S).coeff j = LevelTensor.tuckerCongr A (S.coeff j) :=
  rfl

/-- Levelwise Tucker congruence preserves the level-`0` scalar augmentation `levelZero`. -/
@[simp, grind =]
theorem levelZero_tuckerCongr (A : Matrix ι κ R) (S : TruncatedTensor R κ k) :
    (tuckerCongr A S).levelZero = S.levelZero := by
  rw [levelZero_def, levelZero_def, coeff_tuckerCongr]
  exact LevelTensor.tuckerCongr_elim0 A (S.coeff ⟨0, Nat.zero_lt_succ k⟩) Fin.elim0

/-- `TruncatedTensor.tuckerCongr A` sends `0` to `0`. -/
@[simp]
theorem tuckerCongr_zero (A : Matrix ι κ R) :
    tuckerCongr A (0 : TruncatedTensor R κ k) = 0 := by
  ext j w
  simp

/-- `TruncatedTensor.tuckerCongr A` preserves addition. -/
theorem tuckerCongr_add (A : Matrix ι κ R) (S T : TruncatedTensor R κ k) :
    tuckerCongr A (S + T) = tuckerCongr A S + tuckerCongr A T := by
  ext j w
  exact congrFun (LevelTensor.tuckerCongr_add A (S.coeff j) (T.coeff j)) w

/-- `TruncatedTensor.tuckerCongr A` commutes with scalar multiplication. -/
theorem tuckerCongr_smul (A : Matrix ι κ R) (c : R) (S : TruncatedTensor R κ k) :
    tuckerCongr A (c • S) = c • tuckerCongr A S := by
  ext j w
  exact congrFun (LevelTensor.tuckerCongr_smul A c (S.coeff j)) w

/-- Levelwise Tucker congruence bundled as an `R`-linear map
`TruncatedTensor R κ k →ₗ[R] TruncatedTensor R ι k`. -/
def tuckerCongrLinearMap (A : Matrix ι κ R) (k : ℕ) :
    TruncatedTensor R κ k →ₗ[R] TruncatedTensor R ι k where
  toFun := tuckerCongr A
  map_add' := tuckerCongr_add A
  map_smul' := tuckerCongr_smul A

/-- Definitional unfolding of `TruncatedTensor.tuckerCongrLinearMap A k`. -/
theorem tuckerCongrLinearMap_def (A : Matrix ι κ R) (k : ℕ) :
    tuckerCongrLinearMap A k =
      { toFun := tuckerCongr A
        map_add' := tuckerCongr_add A
        map_smul' := tuckerCongr_smul A } :=
  rfl

/-- Applying `TruncatedTensor.tuckerCongrLinearMap A k` to `S` yields
`TruncatedTensor.tuckerCongr A S`. -/
@[simp, grind =]
theorem tuckerCongrLinearMap_apply (A : Matrix ι κ R) (k : ℕ) (S : TruncatedTensor R κ k) :
    tuckerCongrLinearMap A k S = tuckerCongr A S :=
  rfl

/-- Levelwise Tucker congruence preserves the multiplicative identity `1`. -/
@[simp]
theorem tuckerCongr_one (A : Matrix ι κ R) :
    tuckerCongr A (1 : TruncatedTensor R κ k) = 1 := by
  ext j w
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
    subst hj0
    rw [coeff_tuckerCongr, LevelTensor.tuckerCongr_elim0, coeff_one, coeff_one]
  · simp [hj]

/-- Levelwise Tucker congruence respects deconcatenation multiplication:
`tuckerCongr A (S * T) = tuckerCongr A S * tuckerCongr A T`. -/
theorem tuckerCongr_mul (A : Matrix ι κ R) (S T : TruncatedTensor R κ k) :
    tuckerCongr A (S * T) = tuckerCongr A S * tuckerCongr A T := by
  ext j w
  simp only [coeff_tuckerCongr, coeff_mul, LevelTensor.tuckerCongr_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hab : a.val + (j.val - a.val) = j.val :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
  rw [← (Fin.splitWordEquiv (α := κ) a.val (j.val - a.val) hab).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  have hsplit :=
    (Fin.splitWordEquiv (α := κ) a.val (j.val - a.val) hab).apply_symm_apply (α₁, α₂)
  have htake : Fin.take a.val (by omega)
      ((Fin.splitWordEquiv (α := κ) a.val (j.val - a.val) hab).symm (α₁, α₂)) = α₁ :=
    congrArg Prod.fst hsplit
  have hsub : Fin.subword a.val (j.val - a.val) (by omega)
      ((Fin.splitWordEquiv (α := κ) a.val (j.val - a.val) hab).symm (α₁, α₂)) = α₂ :=
    congrArg Prod.snd hsplit
  rw [prod_splitWordEquiv_symm A hab w α₁ α₂, htake, hsub]
  ring

/-- Levelwise Tucker congruence preserves `algebraMap R` scalars embedded at level `0`. -/
@[simp]
theorem tuckerCongr_algebraMap (A : Matrix ι κ R) (r : R) :
    tuckerCongr A (algebraMap R (TruncatedTensor R κ k) r) =
      algebraMap R (TruncatedTensor R ι k) r := by
  rw [Algebra.algebraMap_eq_smul_one, tuckerCongr_smul, tuckerCongr_one,
    ← Algebra.algebraMap_eq_smul_one]

/-- Levelwise Tucker congruence bundled as a unital `R`-algebra homomorphism
`TruncatedTensor R κ k →ₐ[R] TruncatedTensor R ι k`. -/
def tuckerCongrAlgHom (A : Matrix ι κ R) (k : ℕ) :
    TruncatedTensor R κ k →ₐ[R] TruncatedTensor R ι k where
  toFun := tuckerCongr A
  map_one' := tuckerCongr_one A
  map_mul' := tuckerCongr_mul A
  map_zero' := tuckerCongr_zero A
  map_add' := tuckerCongr_add A
  commutes' := tuckerCongr_algebraMap A

/-- Definitional unfolding of `TruncatedTensor.tuckerCongrAlgHom A k`. -/
theorem tuckerCongrAlgHom_def (A : Matrix ι κ R) (k : ℕ) :
    tuckerCongrAlgHom A k =
      { toFun := tuckerCongr A
        map_one' := tuckerCongr_one A
        map_mul' := tuckerCongr_mul A
        map_zero' := tuckerCongr_zero A
        map_add' := tuckerCongr_add A
        commutes' := tuckerCongr_algebraMap A } :=
  rfl

/-- Applying `TruncatedTensor.tuckerCongrAlgHom A k` to `S` yields
`TruncatedTensor.tuckerCongr A S`. -/
@[simp, grind =]
theorem tuckerCongrAlgHom_apply (A : Matrix ι κ R) (k : ℕ) (S : TruncatedTensor R κ k) :
    tuckerCongrAlgHom A k S = tuckerCongr A S :=
  rfl

/-- Levelwise Tucker congruence commutes with `n`-fold iterated truncated multiplication. -/
theorem tuckerCongr_iteratedMul (A : Matrix ι κ R) (n : ℕ)
    (S : Fin n → TruncatedTensor R κ k) :
    tuckerCongr A (iteratedMul n S) = iteratedMul n (fun i ↦ tuckerCongr A (S i)) := by
  rw [← tuckerCongrAlgHom_apply, iteratedMul_eq_list_prod, iteratedMul_eq_list_prod,
    map_list_prod, List.map_ofFn]
  rfl

end CommSemiring

section Functoriality

/-- Acting by the identity matrix `1 : Matrix ι ι R` on `TruncatedTensor R ι k` is the identity. -/
@[simp]
theorem tuckerCongr_one_matrix {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {k : ℕ} (S : TruncatedTensor R ι k) :
    tuckerCongr (1 : Matrix ι ι R) S = S := by
  ext j w
  exact congrFun (LevelTensor.tuckerCongr_one (S.coeff j)) w

/-- `TruncatedTensor.tuckerCongrLinearMap` sends `1 : Matrix ι ι R` to `LinearMap.id`. -/
@[simp]
theorem tuckerCongrLinearMap_one {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (k : ℕ) :
    tuckerCongrLinearMap (1 : Matrix ι ι R) k = LinearMap.id :=
  LinearMap.ext tuckerCongr_one_matrix

/-- `TruncatedTensor.tuckerCongrAlgHom` sends `1 : Matrix ι ι R` to `AlgHom.id`. -/
@[simp]
theorem tuckerCongrAlgHom_one {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (k : ℕ) :
    tuckerCongrAlgHom (1 : Matrix ι ι R) k = AlgHom.id R (TruncatedTensor R ι k) :=
  AlgHom.ext tuckerCongr_one_matrix

/-- Covariant functoriality of `TruncatedTensor.tuckerCongr` under matrix multiplication:
`tuckerCongr (A * B) S = tuckerCongr A (tuckerCongr B S)`. -/
theorem tuckerCongr_mul_matrix {R ι κ ν : Type*} [CommSemiring R] [Fintype κ] [Fintype ν] {k : ℕ}
    (A : Matrix ι κ R) (B : Matrix κ ν R) (S : TruncatedTensor R ν k) :
    tuckerCongr (A * B) S = tuckerCongr A (tuckerCongr B S) := by
  ext j w
  exact congrFun (LevelTensor.tuckerCongr_mul_matrix A B (S.coeff j)) w

/-- Bundled linear-map composition law for `TruncatedTensor.tuckerCongrLinearMap`. -/
theorem tuckerCongrLinearMap_mul {R ι κ ν : Type*} [CommSemiring R] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ R) (B : Matrix κ ν R) (k : ℕ) :
    tuckerCongrLinearMap (A * B) k =
      (tuckerCongrLinearMap A k).comp (tuckerCongrLinearMap B k) :=
  LinearMap.ext (tuckerCongr_mul_matrix A B)

/-- Bundled algebra-homomorphism composition law for `TruncatedTensor.tuckerCongrAlgHom`. -/
theorem tuckerCongrAlgHom_mul {R ι κ ν : Type*} [CommSemiring R] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ R) (B : Matrix κ ν R) (k : ℕ) :
    tuckerCongrAlgHom (A * B) k =
      (tuckerCongrAlgHom A k).comp (tuckerCongrAlgHom B k) :=
  AlgHom.ext (tuckerCongr_mul_matrix A B)

end Functoriality

section CommRing

variable {R ι κ : Type*} [CommRing R] [Fintype κ] {k : ℕ}

/-- `TruncatedTensor.tuckerCongr A` commutes with negation over a commutative ring. -/
theorem tuckerCongr_neg (A : Matrix ι κ R) (S : TruncatedTensor R κ k) :
    tuckerCongr A (-S) = -tuckerCongr A S :=
  map_neg (tuckerCongrLinearMap A k) S

/-- `TruncatedTensor.tuckerCongr A` preserves subtraction over a commutative ring. -/
theorem tuckerCongr_sub (A : Matrix ι κ R) (S T : TruncatedTensor R κ k) :
    tuckerCongr A (S - T) = tuckerCongr A S - tuckerCongr A T :=
  map_sub (tuckerCongrLinearMap A k) S T

/-- Over a commutative ring, levelwise Tucker congruence commutes with the signed word-reversal
antipode `TruncatedTensor.antipode`. -/
theorem tuckerCongr_antipode (A : Matrix ι κ R) (S : TruncatedTensor R κ k) :
    tuckerCongr A S.antipode = (tuckerCongr A S).antipode := by
  ext j w
  have hcoeff : S.antipode.coeff j = LevelTensor.antipode j.val (S.coeff j) :=
    funext fun u ↦ by simp
  rw [coeff_tuckerCongr, hcoeff, LevelTensor.tuckerCongr_antipode]
  simp

/-- Over a commutative ring, multi-mode Tucker congruence preserves antipode invertibility. -/
theorem IsAntipodeInvertible.tuckerCongr {S : TruncatedTensor R κ k}
    (hS : S.IsAntipodeInvertible) (A : Matrix ι κ R) :
    (TruncatedTensor.tuckerCongr A S).IsAntipodeInvertible := by
  rw [isAntipodeInvertible_iff] at hS ⊢
  rcases hS with ⟨hS0, hSR, hSL⟩
  refine ⟨by simp [hS0], ?_, ?_⟩
  · rw [← tuckerCongr_antipode, ← tuckerCongr_mul, hSR, tuckerCongr_one]
  · rw [← tuckerCongr_antipode, ← tuckerCongr_mul, hSL, tuckerCongr_one]

end CommRing

end TuckerCongr

/-! ### 3. Universal truncation homomorphism from `TensorAlgebra R (ι → R)` -/

section OfTensorAlgebra

section InclLinearMap

/-- Level-`1` coordinate inclusion `(ι → R) →ₗ[R] TruncatedTensor R ι k`, equal to `0` at `k = 0`
and embedding `v : ι → R` at level `1` via `w ↦ v (w 0)` when `1 ≤ k`. -/
def inclLinearMap (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    (ι → R) →ₗ[R] TruncatedTensor R ι k where
  toFun v := ⟨fun j w ↦ if h : j.val = 1 then v (w ⟨0, by omega⟩) else 0⟩
  map_add' u v := by
    ext j w
    by_cases hj : j.val = 1 <;> simp [hj]
  map_smul' r v := by
    ext j w
    by_cases hj : j.val = 1 <;> simp [hj]

/-- Definitional unfolding of `TruncatedTensor.inclLinearMap R ι k`. -/
theorem inclLinearMap_def (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    inclLinearMap R ι k =
      { toFun := fun v ↦ ⟨fun j w ↦ if h : j.val = 1 then v (w ⟨0, by omega⟩) else 0⟩
        map_add' := (inclLinearMap R ι k).map_add'
        map_smul' := (inclLinearMap R ι k).map_smul' } :=
  rfl

/-- Level-`j` coordinate of `TruncatedTensor.inclLinearMap R ι k v`, equal to `v (w 0)` at
`j = 1` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_inclLinearMap {R ι : Type*} [CommSemiring R] {k : ℕ} (v : ι → R)
    (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (inclLinearMap R ι k v).coeff j w = if h : j.val = 1 then v (w ⟨0, by omega⟩) else 0 :=
  rfl

/-- At truncation level `k = 0`, `TruncatedTensor.inclLinearMap R ι 0` vanishes identically. -/
@[simp]
theorem inclLinearMap_zero_level (R : Type*) [CommSemiring R] (ι : Type*) :
    inclLinearMap R ι 0 = 0 := by
  ext v j w
  simp only [coeff_inclLinearMap, LinearMap.zero_apply, coeff_zero, dite_eq_right_iff]
  intro hj
  omega

/-- Every vector in the image of `TruncatedTensor.inclLinearMap` has `levelZero` equal to `0`. -/
@[simp, grind =]
theorem levelZero_inclLinearMap {R ι : Type*} [CommSemiring R] {k : ℕ} (v : ι → R) :
    (inclLinearMap R ι k v).levelZero = 0 := by
  rw [levelZero_def, coeff_inclLinearMap]
  simp

/-- Levelwise Tucker congruence intertwines `TruncatedTensor.inclLinearMap` with `A.mulVec`. -/
theorem tuckerCongr_inclLinearMap {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) (v : κ → R) :
    tuckerCongr A (inclLinearMap R κ k v) = inclLinearMap R ι k (A.mulVec v) := by
  ext j w
  rw [coeff_tuckerCongr, coeff_inclLinearMap]
  by_cases hj : j.val = 1
  · simp only [hj, ↓reduceDIte]
    have hk : 1 ≤ k := by omega
    have hj1 : j = ⟨1, Nat.lt_succ_of_le hk⟩ := Fin.ext hj
    subst hj1
    have hcoeff : (inclLinearMap R κ k v).coeff ⟨1, Nat.lt_succ_of_le hk⟩ =
        (LevelTensor.oneEquiv R κ).symm v :=
      funext fun α ↦ by simp
    rw [hcoeff, LevelTensor.tuckerCongr_level_one, Matrix.mulVec_apply_eq_sum]
    rfl
  · simp only [hj, ↓reduceDIte, LevelTensor.tuckerCongr_apply]
    exact Finset.sum_eq_zero fun α _ ↦ by simp [hj]

end InclLinearMap

section LiftAndPureTensors

/-- Universal truncation `R`-algebra homomorphism
`TensorAlgebra R (ι → R) →ₐ[R] TruncatedTensor R ι k` obtained by lifting
`TruncatedTensor.inclLinearMap R ι k`. -/
def ofTensorAlgebra (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    TensorAlgebra R (ι → R) →ₐ[R] TruncatedTensor R ι k :=
  TensorAlgebra.lift R (inclLinearMap R ι k)

/-- Definitional unfolding of `TruncatedTensor.ofTensorAlgebra R ι k`. -/
theorem ofTensorAlgebra_def (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    ofTensorAlgebra R ι k = TensorAlgebra.lift R (inclLinearMap R ι k) :=
  rfl

/-- `TruncatedTensor.ofTensorAlgebra R ι k` sends every generator `TensorAlgebra.ι R v` to
`TruncatedTensor.inclLinearMap R ι k v`. -/
@[simp, grind =]
theorem ofTensorAlgebra_ι {R ι : Type*} [CommSemiring R] {k : ℕ} (v : ι → R) :
    ofTensorAlgebra R ι k (TensorAlgebra.ι R v) = inclLinearMap R ι k v :=
  TensorAlgebra.lift_ι_apply _ v

/-- Precomposing `TruncatedTensor.ofTensorAlgebra R ι k` with `TensorAlgebra.ι R` recovers
`TruncatedTensor.inclLinearMap R ι k`. -/
@[simp]
theorem ofTensorAlgebra_comp_ι (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    (ofTensorAlgebra R ι k).toLinearMap.comp (TensorAlgebra.ι R) = inclLinearMap R ι k :=
  TensorAlgebra.ι_comp_lift _

/-- Composing `TruncatedTensor.levelZeroAlgHom` with `TruncatedTensor.ofTensorAlgebra` recovers the
augmentation counit `TensorAlgebra.algebraMapInv`. -/
@[simp]
theorem levelZeroAlgHom_comp_ofTensorAlgebra (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    levelZeroAlgHom.comp (ofTensorAlgebra R ι k) =
      (TensorAlgebra.algebraMapInv : TensorAlgebra R (ι → R) →ₐ[R] R) := by
  ext v
  simp [TensorAlgebra.algebraMapInv]

/-- The level-`0` scalar augmentation of `ofTensorAlgebra R ι k x` equals
`TensorAlgebra.algebraMapInv x`. -/
@[simp, grind =]
theorem levelZero_ofTensorAlgebra {R ι : Type*} [CommSemiring R] {k : ℕ}
    (x : TensorAlgebra R (ι → R)) :
    (ofTensorAlgebra R ι k x).levelZero = TensorAlgebra.algebraMapInv x :=
  AlgHom.congr_fun (levelZeroAlgHom_comp_ofTensorAlgebra R ι k) x

/-- Coordinate formula for `TruncatedTensor.ofTensorAlgebra` on a pure tensor word
`TensorAlgebra.tprod R (ι → R) m v`: level `j` equals `∏ u, v u (w u)` when `j = m` and `0`
otherwise. -/
theorem coeff_ofTensorAlgebra_tprod {R ι : Type*} [CommSemiring R] {k m : ℕ}
    (v : Fin m → (ι → R)) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (ofTensorAlgebra R ι k (TensorAlgebra.tprod R (ι → R) m v)).coeff j w =
      if h : j.val = m then ∏ u : Fin j.val, v (u.cast h) (w u) else 0 := by
  induction m generalizing j with
  | zero =>
    have ht0 : TensorAlgebra.tprod R (ι → R) 0 v = 1 := by
      simp [TensorAlgebra.tprod_apply]
    rw [ht0, map_one, coeff_one]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, ↓reduceDIte]
      symm
      exact Finset.prod_eq_one fun u _ ↦ absurd u.isLt (by omega)
    · simp [hj]
  | succ m ih =>
    have htsucc : TensorAlgebra.tprod R (ι → R) (m + 1) v =
        TensorAlgebra.tprod R (ι → R) m (fun i ↦ v i.castSucc) *
          TensorAlgebra.ι R (v (Fin.last m)) := by
      rw [TensorAlgebra.tprod_apply, TensorAlgebra.tprod_apply,
        List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rw [htsucc, map_mul, ofTensorAlgebra_ι, coeff_mul]
    by_cases hj : j.val = m + 1
    · simp only [hj, ↓reduceDIte]
      let a₀ : Fin (j.val + 1) := ⟨m, by omega⟩
      rw [Fintype.sum_eq_single a₀]
      · have ha₀ : a₀.val = m := rfl
        have hsub : j.val - m = 1 := by omega
        rw [ih (fun i ↦ v i.castSucc) ⟨a₀.val, by omega⟩ (Fin.take a₀.val (by omega) w),
          coeff_inclLinearMap]
        simp only [ha₀, hsub, ↓reduceDIte]
        rw [← (finCongr hj).symm.prod_comp, Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) ?_ ?_
        · exact Finset.prod_congr rfl fun u _ ↦ rfl
        · simp only [Fin.subword_apply, finCongr_symm, finCongr_apply]
          exact congrArg (v (Fin.last m)) (congrArg w (Fin.ext (by dsimp [a₀])))
      · intro b hb
        have hbm : b.val ≠ m := fun hval ↦ hb (Fin.ext hval)
        rw [ih (fun i ↦ v i.castSucc) ⟨b.val, by omega⟩ (Fin.take b.val (by omega) w)]
        simp [hbm]
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbm : b.val = m
      · have hsub : j.val - b.val ≠ 1 := by omega
        rw [coeff_inclLinearMap]
        simp [hsub]
      · rw [ih (fun i ↦ v i.castSucc) ⟨b.val, by omega⟩ (Fin.take b.val (by omega) w)]
        simp [hbm]

/-- Coordinate formula for `TruncatedTensor.ofTensorAlgebra` on an `m`-fold generator product
`(List.ofFn (fun u ↦ TensorAlgebra.ι R (v u))).prod`. -/
theorem coeff_ofTensorAlgebra_ofFn_ι_prod {R ι : Type*} [CommSemiring R] {k m : ℕ}
    (v : Fin m → (ι → R)) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (ofTensorAlgebra R ι k (List.ofFn fun u : Fin m ↦ TensorAlgebra.ι R (v u)).prod).coeff j w =
      if h : j.val = m then ∏ u : Fin j.val, v (u.cast h) (w u) else 0 := by
  rw [← TensorAlgebra.tprod_apply, coeff_ofTensorAlgebra_tprod]

/-- At matching degree `j ≤ k`, `TruncatedTensor.ofTensorAlgebra` evaluates a pure tensor word
`TensorAlgebra.tprod R (ι → R) j v` at word `w` to `∏ u : Fin j, v u (w u)`. -/
theorem coeff_ofTensorAlgebra_tprod_self {R ι : Type*} [CommSemiring R] {j k : ℕ} (hj : j ≤ k)
    (v : Fin j → (ι → R)) (w : Fin j → ι) :
    (ofTensorAlgebra R ι k (TensorAlgebra.tprod R (ι → R) j v)).coeff
      ⟨j, Nat.lt_succ_of_le hj⟩ w = ∏ u : Fin j, v u (w u) := by
  rw [coeff_ofTensorAlgebra_tprod]
  simp

/-- Pure tensor words of degree `m > k` lie in the kernel of `TruncatedTensor.ofTensorAlgebra`. -/
theorem ofTensorAlgebra_tprod_eq_zero_of_lt {R ι : Type*} [CommSemiring R] {k m : ℕ}
    (hkm : k < m) (v : Fin m → (ι → R)) :
    ofTensorAlgebra R ι k (TensorAlgebra.tprod R (ι → R) m v) = 0 := by
  ext j w
  have hne : j.val ≠ m := by omega
  rw [coeff_ofTensorAlgebra_tprod, coeff_zero]
  simp [hne]

/-- Coordinate formula for `TruncatedTensor.ofTensorAlgebra` on a pure tensor embedded via
`TensorPower.toTensorAlgebra (PiTensorProduct.tprod R v)`. -/
theorem coeff_ofTensorAlgebra_toTensorAlgebra_tprod {R ι : Type*} [CommSemiring R] {k m : ℕ}
    (v : Fin m → (ι → R)) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (ofTensorAlgebra R ι k (TensorPower.toTensorAlgebra (PiTensorProduct.tprod R v))).coeff j w =
      if h : j.val = m then ∏ u : Fin j.val, v (u.cast h) (w u) else 0 := by
  rw [TensorPower.toTensorAlgebra_tprod, coeff_ofTensorAlgebra_tprod]

/-- At matching degree `j ≤ k`, `TruncatedTensor.ofTensorAlgebra` sends
`TensorPower.toTensorAlgebra (PiTensorProduct.tprod R v)` at word `w` to
`∏ u : Fin j, v u (w u)`. -/
theorem coeff_ofTensorAlgebra_toTensorAlgebra_tprod_self {R ι : Type*} [CommSemiring R]
    {j k : ℕ} (hj : j ≤ k) (v : Fin j → (ι → R)) (w : Fin j → ι) :
    (ofTensorAlgebra R ι k (TensorPower.toTensorAlgebra (PiTensorProduct.tprod R v))).coeff
      ⟨j, Nat.lt_succ_of_le hj⟩ w = ∏ u : Fin j, v u (w u) := by
  rw [TensorPower.toTensorAlgebra_tprod, coeff_ofTensorAlgebra_tprod_self hj]

/-- Pure tensors `PiTensorProduct.tprod R v` of degree `m > k` map to `0` under
`TruncatedTensor.ofTensorAlgebra` after `TensorPower.toTensorAlgebra`. -/
theorem ofTensorAlgebra_toTensorAlgebra_tprod_eq_zero_of_lt {R ι : Type*} [CommSemiring R]
    {k m : ℕ} (hkm : k < m) (v : Fin m → (ι → R)) :
    ofTensorAlgebra R ι k (TensorPower.toTensorAlgebra (PiTensorProduct.tprod R v)) = 0 := by
  rw [TensorPower.toTensorAlgebra_tprod, ofTensorAlgebra_tprod_eq_zero_of_lt hkm]

end LiftAndPureTensors

section AntipodeAndTuckerEquivariance

/-- Over a commutative ring, the universal truncation homomorphism `TruncatedTensor.ofTensorAlgebra`
intertwines `TensorAlgebra.antipode` with `TruncatedTensor.antipode`. -/
theorem ofTensorAlgebra_antipode {R ι : Type*} [CommRing R] {k : ℕ}
    (x : TensorAlgebra R (ι → R)) :
    ofTensorAlgebra R ι k (TensorAlgebra.antipode x) = (ofTensorAlgebra R ι k x).antipode := by
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    rw [TensorAlgebra.antipode_algebraMap, AlgHom.commutes]
    ext j w
    by_cases hj : j.val = 0 <;> simp [hj]
  | ι v =>
    rw [TensorAlgebra.antipode_ι, map_neg, ofTensorAlgebra_ι]
    ext j w
    by_cases hj : j.val = 1
    · have hk : 1 ≤ k := by omega
      have hj1 : j = ⟨1, Nat.lt_succ_of_le hk⟩ := Fin.ext hj
      subst hj1
      simp
    · simp [hj]
  | mul a b ha hb =>
    simp only [TensorAlgebra.antipode_mul, map_mul, ha, hb, antipode_mul]
  | add a b ha hb =>
    simp only [map_add, ha, hb, antipode_add]

/-- Bundled algebra-homomorphism equivariance of `TruncatedTensor.ofTensorAlgebra` under
`TensorAlgebra.map A.mulVecLin` and `TruncatedTensor.tuckerCongrAlgHom A k`. -/
theorem ofTensorAlgebra_comp_map_mulVecLin {R ι κ : Type*} [CommSemiring R] [Fintype κ]
    (A : Matrix ι κ R) (k : ℕ) :
    (ofTensorAlgebra R ι k).comp (TensorAlgebra.map A.mulVecLin) =
      (tuckerCongrAlgHom A k).comp (ofTensorAlgebra R κ k) := by
  ext v
  simp [tuckerCongr_inclLinearMap]

/-- Universal truncation `TruncatedTensor.ofTensorAlgebra` intertwines
`TensorAlgebra.map A.mulVecLin` with `TruncatedTensor.tuckerCongr A`. -/
theorem ofTensorAlgebra_map_mulVecLin {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) (x : TensorAlgebra R (κ → R)) :
    ofTensorAlgebra R ι k (TensorAlgebra.map A.mulVecLin x) =
      tuckerCongr A (ofTensorAlgebra R κ k x) :=
  AlgHom.congr_fun (ofTensorAlgebra_comp_map_mulVecLin A k) x

end AntipodeAndTuckerEquivariance

end OfTensorAlgebra

/-! ### 4. Concrete non-vacuity and non-triviality witnesses over `ℤ` -/

section Witnesses

/-- Concrete integer witness on `Fin 2` at truncation level `2`: there exist `A` and `S` with
`TruncatedTensor.tuckerCongr A S ≠ S` and
`(TruncatedTensor.tuckerCongr A S).IsAntipodeInvertible`. -/
theorem exists_tuckerCongr_ne_self_and_isAntipodeInvertible_int :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (S : TruncatedTensor ℤ (Fin 2) 2),
      tuckerCongr A S ≠ S ∧ (TruncatedTensor.tuckerCongr A S).IsAntipodeInvertible := by
  refine ⟨(2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ), antipodeInvertibleWitness, ?_,
    isAntipodeInvertible_antipodeInvertibleWitness.tuckerCongr _⟩
  intro h
  have h1 := congrArg (fun T : TruncatedTensor ℤ (Fin 2) 2 ↦ T.coeff 1 (fun _ ↦ 0)) h
  rw [coeff_tuckerCongr, LevelTensor.tuckerCongr_smul_matrix, LevelTensor.tuckerCongr_one] at h1
  simp at h1

/-- Complementary boundary witness on `Fin 2` at truncation level `2`: Tucker congruence of `0` is
not antipode-invertible. -/
theorem exists_not_isAntipodeInvertible_tuckerCongr_int :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (S : TruncatedTensor ℤ (Fin 2) 2),
      ¬ (tuckerCongr A S).IsAntipodeInvertible :=
  ⟨1, 0, by rw [tuckerCongr_zero]; exact not_isAntipodeInvertible_zero⟩

end Witnesses

end TruncatedTensor
