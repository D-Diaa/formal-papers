module

public import PaperLib.Optimization.Complementarity.BasisExistence
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Connected.Clopen

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uni-Parametric Sufficient LCPs, Polynomial Lifting, and Component Bounds

For a finite index type `ι`, this module develops the polynomial-lifting framework for
uni-parametric linear complementarity problems `LCP(M₀ + θ • M₁, q₀ + θ • q₁)` (`θ : ℝ`) and
connected-component bounds for univariate real semi-algebraic polynomial sets:

1. **Affine pencils and polynomial lifting**: polynomial lifts
   `Complementarity.polyLiftMatrix`, `Complementarity.polyLiftVec`, and
   `Complementarity.polyLiftBasisMatrix` into `R[X]`, basis determinant polynomial
   `Complementarity.basisDetPoly`, adjugate basic-vector polynomial
   `Complementarity.basisAdjugateVecPoly`, evaluation compatibility
   (`Complementarity.eval_basisDetPoly`, `Complementarity.eval_basisAdjugateVecPoly`), weak sign
   invariance across `P₀`- and `P`-matrix loci
   (`Complementarity.complementaryBasisSign_mul_det_pencil_eq_principalMinor`,
   `Complementarity.complementaryBasisSign_mul_det_pencil_nonneg_of_isP0Matrix`,
   `Complementarity.complementaryBasisSign_mul_det_pencil_pos_of_isP0Matrix_of_ne_zero`,
   `Complementarity.complementaryBasisSign_mul_det_pencil_pos_of_isPMatrix`), uniform degree bounds
   `≤ Fintype.card ι` (`Complementarity.natDegree_basisDetPoly_le`,
   `Complementarity.natDegree_basisAdjugateVecPoly_le`), and rational adjugate basic-solution
   representation on `{θ | (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0}`
   (`Complementarity.basicSolVec_eq_smul_eval_basisAdjugateVecPoly`,
   `Complementarity.isLCPSolution_basicPairZ_pencil_iff`).
2. **Odd-multiplicity root separation and connected-component bounds**: existence of an
   odd-multiplicity root on `(a, b)` when `p.eval a * p.eval b < 0`
   (`Complementarity.exists_odd_multiplicity_root_of_eval_mul_lt_zero`), the `n / 2 + 1` bound on
   connected components of univariate real polynomial sublevel/superlevel sets on intervals
   (`Complementarity.ncard_connectedComponents_nonneg_le`,
   `Complementarity.ncard_connectedComponents_pos_le`,
   `Complementarity.ncard_connectedComponents_nonpos_le`,
   `Complementarity.ncard_connectedComponents_neg_le`), the `c₁ + c₂ - 1` intersection bound
   (`Complementarity.ncard_connectedComponents_inter_le`), the `(Fintype.card ι + 1) *
   (Fintype.card ι / 2) + 1` bound for the nonsingular basic-solution locus
   (`Complementarity.nonsingBasicLocus`,
   `Complementarity.ncard_connectedComponents_nonsingBasicLocus_le`), single-polynomial sharpness
   (`Complementarity.sharpness_nonneg_connectedComponents`), and a `Fin 2` monotone `P`-matrix
   pencil exhibiting `3 > 2 / 2 + 1` connected components
   (`Complementarity.exists_nonsingBasicLocus_three_components_fin_two`).

## Main declarations

- `Complementarity.polyLiftMatrix`, `Complementarity.polyLiftMatrix_def`,
  `Complementarity.polyLiftMatrix_apply`, `Complementarity.polyLiftMatrix_map_eval`,
  `Complementarity.polyLiftVec`, `Complementarity.polyLiftVec_def`,
  `Complementarity.polyLiftVec_apply`, `Complementarity.eval_polyLiftVec`,
  `Complementarity.polyLiftBasisMatrix`, `Complementarity.polyLiftBasisMatrix_def`,
  `Complementarity.polyLiftBasisMatrix_apply_inl`,
  `Complementarity.polyLiftBasisMatrix_apply_inr`, `Complementarity.basisDetPoly`,
  `Complementarity.basisDetPoly_def`, `Complementarity.basisAdjugateVecPoly`,
  `Complementarity.basisAdjugateVecPoly_def`, `Complementarity.basisAdjugateVecPoly_apply`,
  `Complementarity.eval_basisDetPoly`, `Complementarity.eval_basisAdjugateVecPoly`,
  `Complementarity.complementaryBasisSign_mul_det_pencil_eq_principalMinor`,
  `Complementarity.complementaryBasisSign_mul_det_pencil_nonneg_of_isP0Matrix`,
  `Complementarity.complementaryBasisSign_mul_det_pencil_pos_of_isP0Matrix_of_ne_zero`,
  `Complementarity.complementaryBasisSign_mul_det_pencil_pos_of_isPMatrix`,
  `Complementarity.natDegree_basisDetPoly_le`,
  `Complementarity.natDegree_basisAdjugateVecPoly_le`,
  `Complementarity.basicSolVec_eq_smul_eval_basisAdjugateVecPoly`,
  `Complementarity.isLCPSolution_basicPairZ_pencil_iff`.
- `Complementarity.exists_odd_multiplicity_root_of_eval_mul_lt_zero`,
  `Complementarity.ncard_connectedComponents_nonneg_le`,
  `Complementarity.ncard_connectedComponents_pos_le`,
  `Complementarity.ncard_connectedComponents_nonpos_le`,
  `Complementarity.ncard_connectedComponents_neg_le`,
  `Complementarity.ncard_connectedComponents_inter_le`, `Complementarity.nonsingBasicLocus`,
  `Complementarity.nonsingBasicLocus_def`, `Complementarity.mem_nonsingBasicLocus_iff`,
  `Complementarity.ncard_connectedComponents_nonsingBasicLocus_le`,
  `Complementarity.sharpness_nonneg_connectedComponents`,
  `Complementarity.exists_nonsingBasicLocus_three_components_fin_two`.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators

namespace Complementarity

/-! ### Polynomial Lifting, Weak Sign Invariance, Degree Bounds, and Adjugate Representation -/

section PolynomialPencil

variable {ι R : Type*}

/-- The polynomial lift `M₀ + X • M₁` in `Matrix ι ι R[X]` of an affine matrix pencil
`θ ↦ M₀ + θ • M₁`. -/
noncomputable def polyLiftMatrix [CommRing R] (M₀ M₁ : Matrix ι ι R) : Matrix ι ι R[X] :=
  M₀.map C + (X : R[X]) • M₁.map C

/-- Definitional expansion of `Complementarity.polyLiftMatrix`. -/
theorem polyLiftMatrix_def [CommRing R] (M₀ M₁ : Matrix ι ι R) :
    polyLiftMatrix M₀ M₁ = M₀.map C + (X : R[X]) • M₁.map C :=
  rfl

/-- Entrywise evaluation of `Complementarity.polyLiftMatrix`. -/
@[simp, grind =]
theorem polyLiftMatrix_apply [CommRing R] (M₀ M₁ : Matrix ι ι R) (i j : ι) :
    polyLiftMatrix M₀ M₁ i j = C (M₀ i j) + X * C (M₁ i j) :=
  rfl

/-- Entrywise polynomial evaluation sends `polyLiftMatrix M₀ M₁` to `M₀ + θ • M₁`. -/
theorem polyLiftMatrix_map_eval [CommRing R] (M₀ M₁ : Matrix ι ι R) (θ : R) :
    (polyLiftMatrix M₀ M₁).map (Polynomial.evalRingHom θ) = M₀ + θ • M₁ := by
  ext i j
  simp only [polyLiftMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, smul_eq_mul]

/-- The polynomial lift `q₀ + X • q₁` in `ι → R[X]` of an affine vector pencil `θ ↦ q₀ + θ • q₁`. -/
noncomputable def polyLiftVec [CommRing R] (q₀ q₁ : ι → R) : ι → R[X] :=
  fun i ↦ C (q₀ i) + X * C (q₁ i)

/-- Definitional expansion of `Complementarity.polyLiftVec`. -/
theorem polyLiftVec_def [CommRing R] (q₀ q₁ : ι → R) :
    polyLiftVec q₀ q₁ = fun i ↦ C (q₀ i) + X * C (q₁ i) :=
  rfl

/-- Entrywise evaluation of `Complementarity.polyLiftVec`. -/
@[simp, grind =]
theorem polyLiftVec_apply [CommRing R] (q₀ q₁ : ι → R) (i : ι) :
    polyLiftVec q₀ q₁ i = C (q₀ i) + X * C (q₁ i) :=
  rfl

/-- Polynomial evaluation sends `polyLiftVec q₀ q₁` to `q₀ + θ • q₁`. -/
theorem eval_polyLiftVec [CommRing R] (q₀ q₁ : ι → R) (θ : R) (i : ι) :
    (polyLiftVec q₀ q₁ i).eval θ = (q₀ + θ • q₁) i := by
  simp only [polyLiftVec_apply, Pi.add_apply, Pi.smul_apply, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]

/-- The augmented polynomial LCP basis matrix `[1 | -(M₀ + X • M₁)]` over `R[X]`. -/
noncomputable def polyLiftBasisMatrix [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R) :
    Matrix ι (ι ⊕ ι) R[X] :=
  lcpBasisMatrix (polyLiftMatrix M₀ M₁)

/-- Definitional expansion of `Complementarity.polyLiftBasisMatrix`. -/
theorem polyLiftBasisMatrix_def [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R) :
    polyLiftBasisMatrix M₀ M₁ = lcpBasisMatrix (polyLiftMatrix M₀ M₁) :=
  rfl

/-- Left-block entry evaluation of `Complementarity.polyLiftBasisMatrix`. -/
@[simp, grind =]
theorem polyLiftBasisMatrix_apply_inl [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R)
    (i c : ι) :
    polyLiftBasisMatrix M₀ M₁ i (Sum.inl c) = (1 : Matrix ι ι R[X]) i c :=
  rfl

/-- Right-block entry evaluation of `Complementarity.polyLiftBasisMatrix`. -/
@[simp, grind =]
theorem polyLiftBasisMatrix_apply_inr [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R)
    (i c : ι) :
    polyLiftBasisMatrix M₀ M₁ i (Sum.inr c) = -polyLiftMatrix M₀ M₁ i c :=
  rfl

/-- The determinant polynomial `D_B(X) = det(G_hat_{•B})` in `R[X]` associated with an ordered
complementary basis `(B, τ)`. -/
noncomputable def basisDetPoly [Fintype ι] [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R)
    (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) : R[X] :=
  (orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).det

/-- Definitional expansion of `Complementarity.basisDetPoly`. -/
theorem basisDetPoly_def [Fintype ι] [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R)
    (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) :
    basisDetPoly M₀ M₁ B τ = (orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).det :=
  rfl

/-- The adjugate basic-vector polynomial `N_B(X) = adj(G_hat_{•B}) *ᵥ q_hat` in `ι → R[X]`
associated with an ordered complementary basis `(B, τ)`. -/
noncomputable def basisAdjugateVecPoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₀ M₁ : Matrix ι ι R) (q₀ q₁ : ι → R) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) : ι → R[X] :=
  (orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).adjugate *ᵥ polyLiftVec q₀ q₁

/-- Definitional expansion of `Complementarity.basisAdjugateVecPoly`. -/
theorem basisAdjugateVecPoly_def [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₀ M₁ : Matrix ι ι R) (q₀ q₁ : ι → R) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) :
    basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ =
      (orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).adjugate *ᵥ polyLiftVec q₀ q₁ :=
  rfl

/-- Coordinate evaluation of `Complementarity.basisAdjugateVecPoly`. -/
@[simp, grind =]
theorem basisAdjugateVecPoly_apply [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₀ M₁ : Matrix ι ι R) (q₀ q₁ : ι → R) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (c : ι) :
    basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c =
      ((orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).adjugate *ᵥ
        polyLiftVec q₀ q₁) c :=
  rfl

/-- Evaluating `basisDetPoly M₀ M₁ B τ` at `θ` equals the determinant of the ordered complementary
basis submatrix at `M₀ + θ • M₁`. -/
theorem eval_basisDetPoly [Fintype ι] [DecidableEq ι] [CommRing R] (M₀ M₁ : Matrix ι ι R)
    (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (θ : R) :
    (basisDetPoly M₀ M₁ B τ).eval θ =
      (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).det := by
  rw [basisDetPoly_def]
  change Polynomial.evalRingHom θ
      (orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).det = _
  rw [RingHom.map_det]
  change ((orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ).map
      (Polynomial.evalRingHom θ)).det = _
  rw [← orderedComplementarySubmatrix_map, polyLiftMatrix_map_eval]

/-- Evaluating `basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ` at `θ` equals the adjugate product
`adj(G(θ)_{•B}) *ᵥ (q₀ + θ • q₁)`. -/
theorem eval_basisAdjugateVecPoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₀ M₁ : Matrix ι ι R) (q₀ q₁ : ι → R) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (θ : R) (c : ι) :
    (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ =
      ((orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).adjugate *ᵥ (q₀ + θ • q₁)) c := by
  rw [basisAdjugateVecPoly_apply]
  let φ : R[X] →+* R := Polynomial.evalRingHom θ
  let A : Matrix ι ι R[X] := orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ
  change φ ((A.adjugate *ᵥ polyLiftVec q₀ q₁) c) = _
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hadj : φ.mapMatrix A.adjugate =
      (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).adjugate := by
    rw [RingHom.map_adjugate]
    change (A.map φ).adjugate = _
    dsimp [A]
    rw [← orderedComplementarySubmatrix_map, polyLiftMatrix_map_eval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : φ (A.adjugate c j) =
      (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).adjugate c j := by
    simpa [φ] using congrFun (congrFun hadj c) j
  rw [h1]
  change (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).adjugate c j *
    (polyLiftVec q₀ q₁ j).eval θ = _
  rw [eval_polyLiftVec q₀ q₁ θ j]

/-- **Weak sign invariance identity**: for every parameter `θ`, multiplying the ordered basis
determinant by `complementaryBasisSign R B hB τ` recovers the active principal minor
`(M₀ + θ • M₁).principalMinor (zIndexSet B)`. -/
theorem complementaryBasisSign_mul_det_pencil_eq_principalMinor [Fintype ι] [DecidableEq ι]
    [CommRing R] (M₀ M₁ : Matrix ι ι R) {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) (θ : R) :
    complementaryBasisSign R B hB τ * (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).det =
      (M₀ + θ • M₁).principalMinor (zIndexSet B) :=
  complementaryBasisSign_mul_det_orderedComplementarySubmatrix (M₀ + θ • M₁) B hB τ

/-- **Weak sign nonnegativity on the `P₀`-matrix locus**: wherever `M₀ + θ • M₁` is a `P₀`-matrix,
`complementaryBasisSign ℝ B hB τ * det(G(θ)_{•B}) ≥ 0`. -/
theorem complementaryBasisSign_mul_det_pencil_nonneg_of_isP0Matrix [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℝ} {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B)
    {θ : ℝ} (hP0 : (M₀ + θ • M₁).IsP0Matrix) :
    0 ≤ complementaryBasisSign ℝ B hB τ *
      (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).det := by
  rw [complementaryBasisSign_mul_det_pencil_eq_principalMinor]
  rcases (zIndexSet B).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Matrix.principalMinor_empty]
    exact zero_le_one
  · exact hP0.principalMinor_nonneg (zIndexSet B)

/-- **Strict weak sign positivity at nonsingular `P₀` parameters**: if `M₀ + θ • M₁` is a
`P₀`-matrix and `D_B(θ) ≠ 0`, then `complementaryBasisSign ℝ B hB τ * det(G(θ)_{•B}) > 0`. -/
theorem complementaryBasisSign_mul_det_pencil_pos_of_isP0Matrix_of_ne_zero [Fintype ι]
    [DecidableEq ι] {M₀ M₁ : Matrix ι ι ℝ} {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) {θ : ℝ} (hP0 : (M₀ + θ • M₁).IsP0Matrix)
    (hdet : (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0) :
    0 < complementaryBasisSign ℝ B hB τ *
      (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).det := by
  refine lt_of_le_of_ne
    (complementaryBasisSign_mul_det_pencil_nonneg_of_isP0Matrix hB τ hP0)
    (Ne.symm (mul_ne_zero ?_ ?_))
  · rcases complementaryBasisSign_eq_one_or_neg_one ℝ B hB τ with h1 | h1 <;> simp [h1]
  · rwa [← eval_basisDetPoly]

/-- **Strict weak sign positivity on the `P`-matrix locus**: wherever `M₀ + θ • M₁` is a
`P`-matrix, `complementaryBasisSign ℝ B hB τ * det(G(θ)_{•B}) > 0`. -/
theorem complementaryBasisSign_mul_det_pencil_pos_of_isPMatrix [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℝ} {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B)
    {θ : ℝ} (hP : (M₀ + θ • M₁).IsPMatrix) :
    0 < complementaryBasisSign ℝ B hB τ *
      (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).det := by
  rw [complementaryBasisSign_mul_det_pencil_eq_principalMinor]
  rcases (zIndexSet B).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Matrix.principalMinor_empty]
    exact zero_lt_one
  · exact hP.principalMinor_pos hne

private lemma natDegree_det_le_card_of_col_deg_le_one {κ S : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing S] (A : Matrix κ κ S[X]) (active : Finset κ)
    (h1 : ∀ r c, (A r c).natDegree ≤ 1) (h0 : ∀ r, ∀ c ∉ active, (A r c).natDegree = 0) :
    A.det.natDegree ≤ active.card := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  have hsign : (Equiv.Perm.sign σ • ∏ c : κ, A (σ c) c).natDegree ≤
      (∏ c : κ, A (σ c) c).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h]
      have hneg : ((-1 : ℤˣ) • ∏ c : κ, A (σ c) c) = -(∏ c : κ, A (σ c) c) := by
        simp [Units.smul_def]
      rw [hneg, Polynomial.natDegree_neg]
  refine hsign.trans ((Polynomial.natDegree_prod_le (s := Finset.univ)
    (f := fun c ↦ A (σ c) c)).trans ?_)
  have hsplit : ∑ c : κ, (A (σ c) c).natDegree =
      (∑ c ∈ active, (A (σ c) c).natDegree) +
        ∑ c ∈ Finset.univ \ active, (A (σ c) c).natDegree := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff),
      Finset.union_sdiff_of_subset (Finset.subset_univ active)]
  rw [hsplit, Finset.sum_eq_zero fun c hc ↦ h0 (σ c) c (Finset.mem_sdiff.mp hc).2, add_zero]
  exact (Finset.sum_le_sum fun c _ ↦ h1 (σ c) c).trans (by simp)

private lemma natDegree_polyLift_entry_le_one {S : Type*} [CommRing S] (a b : S) :
    (C a + (X : S[X]) * C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le (C a) ((X : S[X]) * C b)).trans ?_
  simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
  refine (Polynomial.natDegree_mul_le (p := (X : S[X])) (q := C b)).trans ?_
  simp only [Polynomial.natDegree_C, add_zero]
  exact Polynomial.natDegree_X_le

/-- **Uniform degree bound for `basisDetPoly`**: the determinant polynomial `D_B(X)` has degree
at most `(zIndexSet B).card ≤ Fintype.card ι`. -/
theorem natDegree_basisDetPoly_le [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₀ M₁ : Matrix ι ι R) {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    (basisDetPoly M₀ M₁ B τ).natDegree ≤ Fintype.card ι := by
  have hdet_eq : basisDetPoly M₀ M₁ B τ =
      complementaryBasisSign R[X] B hB τ * (polyLiftMatrix M₀ M₁).principalMinor (zIndexSet B) := by
    have hmul := complementaryBasisSign_mul_det_orderedComplementarySubmatrix
      (polyLiftMatrix M₀ M₁) B hB τ
    rw [← basisDetPoly_def] at hmul
    have h1 := congrArg (complementaryBasisSign R[X] B hB τ * ·) hmul
    rw [← mul_assoc, ← sq, complementaryBasisSign_sq, one_mul] at h1
    exact h1
  rw [hdet_eq]
  have hsign_deg : (complementaryBasisSign R[X] B hB τ).natDegree = 0 := by
    rcases complementaryBasisSign_eq_one_or_neg_one R[X] B hB τ with h | h <;> simp [h]
  refine (Polynomial.natDegree_mul_le (p := complementaryBasisSign R[X] B hB τ)
    (q := (polyLiftMatrix M₀ M₁).principalMinor (zIndexSet B))).trans ?_
  rw [hsign_deg, zero_add, Matrix.principalMinor_def]
  have hminor :
      ((polyLiftMatrix M₀ M₁).submatrix
        (Subtype.val : ↥(zIndexSet B) → ι) Subtype.val).det.natDegree ≤
      (Finset.univ : Finset ↥(zIndexSet B)).card := by
    refine natDegree_det_le_card_of_col_deg_le_one _ Finset.univ
      (fun r c ↦ ?_) (fun _ _ hc ↦ False.elim (hc (Finset.mem_univ _)))
    simpa [polyLiftMatrix_apply] using natDegree_polyLift_entry_le_one (M₀ r.1 c.1) (M₁ r.1 c.1)
  exact hminor.trans (by simpa using Finset.card_le_univ (zIndexSet B))

/-- **Uniform degree bound for `basisAdjugateVecPoly`**: every coordinate of `N_B(X)` has degree
at most `Fintype.card ι`. -/
theorem natDegree_basisAdjugateVecPoly_le [Fintype ι] [DecidableEq ι] [CommRing R]
    (M₀ M₁ : Matrix ι ι R) (q₀ q₁ : ι → R) {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) (c : ι) :
    (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).natDegree ≤ Fintype.card ι := by
  rw [basisAdjugateVecPoly_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  let A : Matrix ι ι R[X] := orderedComplementarySubmatrix (polyLiftMatrix M₀ M₁) B τ
  let S_B : Finset ι := Finset.univ.filter fun c' : ι ↦ ∃ j : ι, (τ c').1 = Sum.inr j
  have hSB_card : S_B.card ≤ (zIndexSet B).card := by
    refine Finset.card_le_card_of_injOn (fun c' ↦ Sum.elim id id (τ c').1)
      (fun c' hc' ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_)
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hc').2
      dsimp only
      rw [hj, Sum.elim_inr, id_eq]
      exact mem_zIndexSet_iff.mpr (hj ▸ (τ c').2)
    · have hc1 : (canonicalBasisEquiv B hB).symm (τ c₁) =
          (canonicalBasisEquiv B hB).symm (τ c₂) := by
        simp only [canonicalBasisEquiv_symm_apply]
        exact heq
      exact τ.injective ((canonicalBasisEquiv B hB).symm.injective hc1)
  have hA_col : ∀ r c', (A r c').natDegree ≤ 1 ∧ (c' ∉ S_B → (A r c').natDegree = 0) := by
    intro r c'
    dsimp [A]
    rcases hτ : (τ c').1 with j | j
    · rw [lcpBasisMatrix_apply_inl]
      refine ⟨?_, fun _ ↦ ?_⟩ <;> (by_cases hrj : r = j <;> simp [hrj, Matrix.one_apply])
    · rw [lcpBasisMatrix_apply_inr, Polynomial.natDegree_neg, polyLiftMatrix_apply]
      exact ⟨natDegree_polyLift_entry_le_one (M₀ r j) (M₁ r j), fun hnot ↦
        False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c', ⟨j, hτ⟩⟩))⟩
  have hdeg_le : (A.updateCol c (polyLiftVec q₀ q₁)).det.natDegree ≤ (insert c S_B).card := by
    refine natDegree_det_le_card_of_col_deg_le_one _ (insert c S_B)
      (fun r c' ↦ ?_) (fun r c' hc' ↦ ?_)
    · by_cases hcc' : c' = c
      · subst hcc'
        rw [Matrix.updateCol_self, polyLiftVec_apply]
        exact natDegree_polyLift_entry_le_one (q₀ r) (q₁ r)
      · rw [Matrix.updateCol_ne hcc']
        exact (hA_col r c').1
    · rw [Matrix.updateCol_ne (fun h ↦ hc' (by rw [h]; exact Finset.mem_insert_self c S_B))]
      exact (hA_col r c').2 fun hmem ↦ hc' (Finset.mem_insert_of_mem hmem)
  refine hdeg_le.trans ?_
  by_cases hcS : c ∈ S_B
  · rw [Finset.insert_eq_of_mem hcS]
    exact hSB_card.trans (by simpa using Finset.card_le_univ (zIndexSet B))
  · rw [Finset.card_insert_of_notMem hcS]
    rcases hτc : (τ c).1 with j₀ | j₀
    · have hj₀_not : j₀ ∉ zIndexSet B := by
        rw [mem_zIndexSet_iff]
        exact fun hmem ↦ (hB.isComplementarySubset j₀) ⟨hτc ▸ (τ c).2, hmem⟩
      have hlt : (zIndexSet B).card < Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card ⟨Finset.subset_univ _,
          fun huniv ↦ hj₀_not (huniv (Finset.mem_univ j₀))⟩
      omega
    · exact False.elim (hcS (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨j₀, hτc⟩⟩))

/-- **Adjugate representation on the nonsingular locus**: whenever `D_B(θ) ≠ 0`, the ordered
basic vector `(G(θ)_{•B})⁻¹ *ᵥ q(θ)` equals `D_B(θ)⁻¹ • N_B(θ)` (and coordinates match
`basicSolVec` up to `basisOrderPerm B hB τ`). -/
theorem basicSolVec_eq_smul_eval_basisAdjugateVecPoly [Fintype ι] [DecidableEq ι]
    (M₀ M₁ : Matrix ι ι ℝ) (q₀ q₁ : ι → ℝ) {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) {θ : ℝ} (_hdet : (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0) (c : ι) :
    basicSolVec (M₀ + θ • M₁) (q₀ + θ • q₁) (zIndexSet B) (basisOrderPerm B hB τ c) =
      ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ * (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ := by
  rw [← orderedComplementarySubmatrix_inv_mulVec, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, eval_basisDetPoly, eval_basisAdjugateVecPoly]

/-- **Polynomial LCP characterization on the nonsingular `P₀` locus**: when `M₀ + θ • M₁` is a
`P₀`-matrix and `D_B(θ) ≠ 0`, the basic vector `basicPairZ (M₀ + θ • M₁) (q₀ + θ • q₁)
(zIndexSet B)` solves `LCP(M₀ + θ • M₁, q₀ + θ • q₁)` if and only if every coordinate of
`σ_B * N_B(θ)` is nonnegative. -/
theorem isLCPSolution_basicPairZ_pencil_iff [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℝ} {q₀ q₁ : ι → ℝ} {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) {θ : ℝ} (hP0 : (M₀ + θ • M₁).IsP0Matrix)
    (hdet : (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0) :
    IsLCPSolution (M₀ + θ • M₁) (q₀ + θ • q₁)
        (basicPairZ (M₀ + θ • M₁) (q₀ + θ • q₁) (zIndexSet B)) ↔
      ∀ c : ι, 0 ≤ complementaryBasisSign ℝ B hB τ *
        (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ := by
  have hdet_mat : (orderedComplementarySubmatrix (M₀ + θ • M₁) B τ).det ≠ 0 := by
    rwa [← eval_basisDetPoly]
  rw [isLCPSolution_basicPairZ_iff_ordered hB τ hdet_mat]
  have hσ_pos : 0 < complementaryBasisSign ℝ B hB τ * (basisDetPoly M₀ M₁ B τ).eval θ := by
    rw [eval_basisDetPoly]
    exact complementaryBasisSign_mul_det_pencil_pos_of_isP0Matrix_of_ne_zero hB τ hP0 hdet
  have hσ_ne : complementaryBasisSign ℝ B hB τ ≠ 0 := by
    rcases complementaryBasisSign_eq_one_or_neg_one ℝ B hB τ with h | h <;> simp [h]
  refine forall_congr' fun c ↦ ?_
  rw [orderedComplementarySubmatrix_inv_mulVec (hB := hB),
    basicSolVec_eq_smul_eval_basisAdjugateVecPoly (hB := hB) M₀ M₁ q₀ q₁ τ hdet c]
  have hid : ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ *
        (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ =
      (complementaryBasisSign ℝ B hB τ * (basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ *
        (complementaryBasisSign ℝ B hB τ *
          (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) := by
    rw [mul_inv]
    calc
      ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ * (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ =
          (complementaryBasisSign ℝ B hB τ * (complementaryBasisSign ℝ B hB τ)⁻¹) *
            (((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ *
              (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) := by
            rw [mul_inv_cancel₀ hσ_ne, one_mul]
      _ = ((complementaryBasisSign ℝ B hB τ)⁻¹ * ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹) *
            (complementaryBasisSign ℝ B hB τ *
              (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) := by ring
  rw [hid]
  exact mul_nonneg_iff_right_nonneg_of_pos (inv_pos.mpr hσ_pos)

end PolynomialPencil

/-! ### Odd-Multiplicity Root Separation and Connected-Component Bounds -/

section ComponentBounds

/-- **Odd-multiplicity root separation**: if `p : ℝ[X]` is nonzero and `p.eval a * p.eval b < 0`
for `a < b`, then `p` admits at least one root `r ∈ Set.Ioo a b` of odd multiplicity. -/
theorem exists_odd_multiplicity_root_of_eval_mul_lt_zero {p : ℝ[X]} (hp : p ≠ 0)
    {a b : ℝ} (hab : a < b) (hsign : p.eval a * p.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, Odd (p.rootMultiplicity r) := by
  induction hd : p.natDegree using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have hroot : ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
      rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact intermediate_value_Ioo' hab.le p.continuous.continuousOn ⟨hb, ha⟩
      · exact intermediate_value_Ioo hab.le p.continuous.continuousOn ⟨ha, hb⟩
    obtain ⟨r, hr, hpr⟩ := hroot
    set k : ℕ := p.rootMultiplicity r
    have hk_pos : 1 ≤ k := (Polynomial.rootMultiplicity_pos hp).mpr hpr
    obtain ⟨q, hp_eq⟩ := Polynomial.pow_rootMultiplicity_dvd p r
    have hq_ne : q ≠ 0 := fun h0 ↦ hp (hp_eq.trans (by rw [h0, mul_zero]))
    have hq_root : q.eval r ≠ 0 := fun hqr ↦ by
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
      have hle : k + 1 ≤ p.rootMultiplicity r :=
        (Polynomial.le_rootMultiplicity_iff hp).mpr ⟨q', by rw [hp_eq, hq', pow_succ]; ring⟩
      omega
    by_cases hk_odd : Odd k
    · exact ⟨r, hr, hk_odd⟩
    · have hq_deg : q.natDegree < n := by
        have hdeg : p.natDegree = ((X - C r) ^ k).natDegree + q.natDegree := by
          rw [hp_eq, Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero r)) hq_ne]
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
        omega
      have hfac_pos : 0 < (a - r) ^ k * (b - r) ^ k :=
        mul_pos ((Nat.not_odd_iff_even.mp hk_odd).pow_pos (sub_ne_zero.mpr hr.1.ne))
          (pow_pos (sub_pos.mpr hr.2) k)
      have hq_sign : q.eval a * q.eval b < 0 := by
        have heval : p.eval a * p.eval b =
            ((a - r) ^ k * (b - r) ^ k) * (q.eval a * q.eval b) := by
          rw [hp_eq]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]; ring
        rw [heval] at hsign
        exact neg_of_mul_neg_right hsign hfac_pos.le
      obtain ⟨r', hr', hr'_odd⟩ := ih q.natDegree hq_deg hq_ne hq_sign rfl
      have hr'_ne : r' ≠ r := fun heq ↦
        hq_root (heq ▸ (Polynomial.rootMultiplicity_pos hq_ne).mp (Odd.pos hr'_odd))
      have hmult_eq : p.rootMultiplicity r' = q.rootMultiplicity r' := by
        rw [hp_eq, Polynomial.rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero r)) hq_ne),
          Polynomial.rootMultiplicity_eq_zero (by simp [sub_ne_zero.mpr hr'_ne]), zero_add]
      exact ⟨r', hr', hmult_eq ▸ hr'_odd⟩

private lemma finite_and_ncard_le_of_no_emb {α : Type*} (B : ℕ)
    (hno : ∀ (m : ℕ) (_ : Fin m ↪ α), m ≤ B) :
    Finite α ∧ (Set.univ : Set α).ncard ≤ B := by
  have hfin : Finite α := by
    by_contra hinf
    have : Infinite α := not_finite_iff_infinite.mp hinf
    have hle := hno (B + 1) ((Fin.valEmbedding).trans (Infinite.natEmbedding α))
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_univ]
  exact hno (Nat.card α) (Finite.equivFin α).symm.toEmbedding

private lemma component_bound_aux {K : Set ℝ} (hK : K.OrdConnected) {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (strict : Bool) :
    let S : Set ℝ := if strict then {θ ∈ K | 0 < p.eval θ} else {θ ∈ K | 0 ≤ p.eval θ}
    Finite (ConnectedComponents ↥S) ∧
      (Set.univ : Set (ConnectedComponents ↥S)).ncard ≤ n / 2 + 1 := by
  intro S
  refine finite_and_ncard_le_of_no_emb (n / 2 + 1) fun m f ↦ ?_
  by_cases hm : m ≤ 1
  · omega
  push Not at hm
  have hp_deg_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hpC : p = C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have hS_ord : S.OrdConnected := by
      dsimp [S]
      rw [hpC]
      simp only [Polynomial.eval_C]
      split_ifs
      · by_cases hc : 0 < p.coeff 0 <;> simp [hc, hK, Set.ordConnected_empty]
      · by_cases hc : 0 ≤ p.coeff 0 <;> simp [hc, hK, Set.ordConnected_empty]
    have : PreconnectedSpace ↥S :=
      Subtype.preconnectedSpace (isPreconnected_iff_ordConnected.mpr hS_ord)
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := by simp
    exact h01 (f.injective (Subsingleton.elim _ _))
  have hex_rep : ∀ k : Fin m, ∃ x : ↥S, ConnectedComponents.mk x = f k := fun k ↦
    Quotient.inductionOn' (f k) fun x ↦ ⟨x, rfl⟩
  choose x₀ hx₀ using hex_rep
  have hx₀_inj : Function.Injective fun k : Fin m ↦ (x₀ k).1 := fun j k hjk ↦
    f.injective (by rw [← hx₀ j, ← hx₀ k, Subtype.ext hjk])
  let xs : Finset ℝ := Finset.univ.image fun k : Fin m ↦ (x₀ k).1
  have hxs_card : xs.card = m := by
    rw [Finset.card_image_of_injective _ hx₀_inj, Finset.card_fin]
  let xIso : Fin m ≃o xs := xs.orderIsoOfFin hxs_card
  let x : Fin m → ℝ := fun j ↦ (xIso j).1
  have hx_strict : StrictMono x := fun _ _ hab ↦ xIso.strictMono hab
  have hx_mem : ∀ j : Fin m, x j ∈ S := fun j ↦ by
    rcases Finset.mem_image.mp (xIso j).2 with ⟨k, _, hk⟩
    have heq : x j = (x₀ k).1 := hk.symm
    exact heq ▸ (x₀ k).2
  have hx_comp_ne : ∀ j k : Fin m, j ≠ k →
      (ConnectedComponents.mk ⟨x j, hx_mem j⟩ : ConnectedComponents ↥S) ≠
        ConnectedComponents.mk ⟨x k, hx_mem k⟩ := by
    intro j k hjk hcomp
    rcases Finset.mem_image.mp (xIso j).2 with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp (xIso k).2 with ⟨b, _, hb⟩
    have hab_ne : a ≠ b := fun hab ↦ hjk (xIso.injective (Subtype.ext (by rw [← ha, ← hb, hab])))
    have hsub_a : (⟨x j, hx_mem j⟩ : ↥S) = x₀ a := Subtype.ext ha.symm
    have hsub_b : (⟨x k, hx_mem k⟩ : ↥S) = x₀ b := Subtype.ext hb.symm
    rw [hsub_a, hsub_b, hx₀ a, hx₀ b] at hcomp
    exact hab_ne (f.injective hcomp)
  have hex_gap : ∀ k : Fin (m - 1),
      ∃ y ∈ Set.Ioo (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩), y ∉ S := by
    intro k
    let j₁ : Fin m := ⟨k.1, by omega⟩
    let j₂ : Fin m := ⟨k.1 + 1, by omega⟩
    have hlt : x j₁ < x j₂ := hx_strict (by simp [j₁, j₂])
    have hnot_sub : ¬ Set.Icc (x j₁) (x j₂) ⊆ S := fun hsub ↦ by
      let incS : Set.Icc (x j₁) (x j₂) → ↥S := fun z ↦ ⟨z.1, hsub z.2⟩
      have : ConnectedSpace ↥(Set.Icc (x j₁) (x j₂)) :=
        Subtype.connectedSpace (isConnected_Icc hlt.le)
      have hconn : IsConnected (Set.range incS) := by
        rw [← Set.image_univ]
        exact isConnected_univ.image incS (continuous_subtype_val.subtype_mk _).continuousOn
      have hsub_cc : Set.range incS ⊆ connectedComponent ⟨x j₁, hx_mem j₁⟩ :=
        hconn.isPreconnected.subset_connectedComponent
          ⟨⟨x j₁, Set.left_mem_Icc.mpr hlt.le⟩, rfl⟩
      have hmem2 : (⟨x j₂, hx_mem j₂⟩ : ↥S) ∈ connectedComponent ⟨x j₁, hx_mem j₁⟩ :=
        hsub_cc ⟨⟨x j₂, Set.right_mem_Icc.mpr hlt.le⟩, rfl⟩
      exact hx_comp_ne j₁ j₂ (by simp [j₁, j₂])
        (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hmem2))
    obtain ⟨y, hyIcc, hyS⟩ := Set.not_subset.mp hnot_sub
    exact ⟨y, ⟨lt_of_le_of_ne hyIcc.1 (fun h : x j₁ = y ↦ hyS (h ▸ hx_mem j₁)),
      lt_of_le_of_ne hyIcc.2 (fun h : y = x j₂ ↦ hyS (h ▸ hx_mem j₂))⟩, hyS⟩
  choose y hy_ioo hy_notS using hex_gap
  have hy_K : ∀ k : Fin (m - 1), y k ∈ K := fun k ↦ by
    have h1 : x ⟨k.1, by omega⟩ ∈ K := by
      have h := hx_mem ⟨k.1, by omega⟩; dsimp [S] at h; split_ifs at h <;> exact h.1
    have h2 : x ⟨k.1 + 1, by omega⟩ ∈ K := by
      have h := hx_mem ⟨k.1 + 1, by omega⟩; dsimp [S] at h; split_ifs at h <;> exact h.1
    exact hK.out h1 h2 ⟨(hy_ioo k).1.le, (hy_ioo k).2.le⟩
  have hpert : ∃ pTilde : ℝ[X], pTilde ≠ 0 ∧ pTilde.natDegree = p.natDegree ∧
      (∀ j : Fin m, 0 < pTilde.eval (x j)) ∧ (∀ k : Fin (m - 1), pTilde.eval (y k) < 0) := by
    have : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    cases strict
    · let ε : ℝ := (1 / 2 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty fun k : Fin (m - 1) ↦ -p.eval (y k)
      have hε_pos : 0 < ε := mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by
        have hk_not := hy_notS k; dsimp [S] at hk_not
        simp only [not_and, not_le] at hk_not
        linarith [hk_not (hy_K k)])
      have hdeg_eq : (p + C ε).natDegree = p.natDegree :=
        Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_C]; exact Nat.pos_of_ne_zero (by omega))
      refine ⟨p + C ε, fun h0 ↦ ?_, hdeg_eq, fun j ↦ ?_, fun k ↦ ?_⟩
      · have := congrArg Polynomial.natDegree h0; simp [hdeg_eq] at this; omega
      · have hxj := hx_mem j; dsimp [S] at hxj
        simp only [Polynomial.eval_add, Polynomial.eval_C]; linarith [hxj.2]
      · have hle : 2 * ε ≤ -p.eval (y k) := by
          have hinf := Finset.inf'_le (f := fun r : Fin (m - 1) ↦ -p.eval (y r)) (Finset.mem_univ k)
          dsimp [ε]; linarith
        simp only [Polynomial.eval_add, Polynomial.eval_C]; linarith [hε_pos]
    · let ε : ℝ := (1 / 2 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦ p.eval (x j)
      have hε_pos : 0 < ε := mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ by
        have hxj := hx_mem j; dsimp [S] at hxj; exact hxj.2)
      have hdeg_eq : (p - C ε).natDegree = p.natDegree :=
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_C]; exact Nat.pos_of_ne_zero (by omega))
      refine ⟨p - C ε, fun h0 ↦ ?_, hdeg_eq, fun j ↦ ?_, fun k ↦ ?_⟩
      · have := congrArg Polynomial.natDegree h0; simp [hdeg_eq] at this; omega
      · have hle : 2 * ε ≤ p.eval (x j) := by
          have hinf := Finset.inf'_le (f := fun r : Fin m ↦ p.eval (x r)) (Finset.mem_univ j)
          dsimp [ε]; linarith
        simp only [Polynomial.eval_sub, Polynomial.eval_C]; linarith [hε_pos]
      · have hk_not := hy_notS k; dsimp [S] at hk_not
        simp only [not_and, not_lt] at hk_not
        simp only [Polynomial.eval_sub, Polynomial.eval_C]; linarith [hk_not (hy_K k)]
  obtain ⟨pTilde, hpT_ne, hpT_deg, hpT_x, hpT_y⟩ := hpert
  have hex_rL : ∀ k : Fin (m - 1),
      ∃ r ∈ Set.Ioo (x ⟨k.1, by omega⟩) (y k), pTilde.IsRoot r := fun k ↦ by
    obtain ⟨r, hr, hodd⟩ := exists_odd_multiplicity_root_of_eval_mul_lt_zero hpT_ne (hy_ioo k).1
      (mul_neg_of_pos_of_neg (hpT_x ⟨k.1, by omega⟩) (hpT_y k))
    exact ⟨r, hr, (Polynomial.rootMultiplicity_pos hpT_ne).mp (Odd.pos hodd)⟩
  have hex_rR : ∀ k : Fin (m - 1),
      ∃ r ∈ Set.Ioo (y k) (x ⟨k.1 + 1, by omega⟩), pTilde.IsRoot r := fun k ↦ by
    obtain ⟨r, hr, hodd⟩ := exists_odd_multiplicity_root_of_eval_mul_lt_zero hpT_ne (hy_ioo k).2
      (mul_neg_of_neg_of_pos (hpT_y k) (hpT_x ⟨k.1 + 1, by omega⟩))
    exact ⟨r, hr, (Polynomial.rootMultiplicity_pos hpT_ne).mp (Odd.pos hodd)⟩
  choose rL hrL_ioo hrL_root using hex_rL
  choose rR hrR_ioo hrR_root using hex_rR
  let rootsSeq : Fin (2 * (m - 1)) → ℝ := fun t ↦
    if ht : Even t.1 then rL ⟨t.1 / 2, by omega⟩ else rR ⟨t.1 / 2, by omega⟩
  have hroots_mono : StrictMono rootsSeq := by
    intro a b hab
    have hlt_val : a.1 < b.1 := hab
    let ka : Fin (m - 1) := ⟨a.1 / 2, by omega⟩
    let kb : Fin (m - 1) := ⟨b.1 / 2, by omega⟩
    have hstep : ∀ k₁ k₂ : Fin (m - 1), k₁ < k₂ → rR k₁ < rL k₂ := fun k₁ k₂ hk12 ↦ by
      have hk12_val : k₁.1 < k₂.1 := hk12
      calc
        rR k₁ < x ⟨k₁.1 + 1, by omega⟩ := (hrR_ioo k₁).2
        _ ≤ x ⟨k₂.1, by omega⟩ := hx_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        _ < rL k₂ := (hrL_ioo k₂).1
    by_cases ha : Even a.1 <;> by_cases hb : Even b.1
    · have ⟨u, hu⟩ := ha; have ⟨v, hv⟩ := hb
      have hklt : ka < kb := Fin.mk_lt_mk.mpr (by omega)
      simp only [rootsSeq, ha, hb, ↓reduceDIte]
      exact (hrL_ioo ka).2.trans ((hrR_ioo ka).1.trans (hstep ka kb hklt))
    · have ⟨u, hu⟩ := ha
      have hkle : ka ≤ kb := Fin.mk_le_mk.mpr (by omega)
      simp only [rootsSeq, ha, hb, ↓reduceDIte]
      rcases eq_or_lt_of_le hkle with heq | hklt
      · have hval : a.1 / 2 = b.1 / 2 := congrArg Fin.val heq
        simp only [hval]
        exact (hrL_ioo kb).2.trans (hrR_ioo kb).1
      · exact (hrL_ioo ka).2.trans ((hrR_ioo ka).1.trans
          ((hstep ka kb hklt).trans ((hrL_ioo kb).2.trans (hrR_ioo kb).1)))
    · have ⟨v, hv⟩ := hb
      have hklt : ka < kb := Fin.mk_lt_mk.mpr (by omega)
      simp only [rootsSeq, ha, hb, ↓reduceDIte]
      exact hstep ka kb hklt
    · have ⟨u, hu⟩ := Nat.not_even_iff_odd.mp ha
      have ⟨v, hv⟩ := Nat.not_even_iff_odd.mp hb
      have hklt : ka < kb := Fin.mk_lt_mk.mpr (by omega)
      simp only [rootsSeq, ha, hb, ↓reduceDIte]
      exact (hstep ka kb hklt).trans ((hrL_ioo kb).2.trans (hrR_ioo kb).1)
  have hcard_le : 2 * (m - 1) ≤ n := by
    calc
      2 * (m - 1) = (Finset.univ.image rootsSeq).card := by
        rw [Finset.card_image_of_injective _ hroots_mono.injective, Finset.card_fin]
      _ ≤ pTilde.roots.toFinset.card := Finset.card_le_card fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpT_ne]
        dsimp [rootsSeq]; split_ifs <;> [exact hrL_root _; exact hrR_root _]
      _ ≤ Multiset.card pTilde.roots := Multiset.toFinset_card_le _
      _ ≤ pTilde.natDegree := Polynomial.card_roots' pTilde
      _ = p.natDegree := hpT_deg
      _ ≤ n := hp
  omega

/-- **Connected-component bound for `{θ ∈ K | 0 ≤ p.eval θ}`**: on any interval `K : Set ℝ`,
the sublevel/superlevel set `{θ ∈ K | 0 ≤ p.eval θ}` has finitely many connected components, at
most `n / 2 + 1` whenever `p.natDegree ≤ n`. -/
theorem ncard_connectedComponents_nonneg_le {K : Set ℝ} (hK : K.OrdConnected) {p : ℝ[X]}
    {n : ℕ} (hp : p.natDegree ≤ n) :
    Finite (ConnectedComponents ↥{θ ∈ K | 0 ≤ p.eval θ}) ∧
      (Set.univ : Set (ConnectedComponents ↥{θ ∈ K | 0 ≤ p.eval θ})).ncard ≤ n / 2 + 1 := by
  simpa using component_bound_aux hK hp false

/-- **Connected-component bound for `{θ ∈ K | 0 < p.eval θ}`**: on any interval `K : Set ℝ`,
the strict positivity locus `{θ ∈ K | 0 < p.eval θ}` has finitely many connected components, at
most `n / 2 + 1` whenever `p.natDegree ≤ n`. -/
theorem ncard_connectedComponents_pos_le {K : Set ℝ} (hK : K.OrdConnected) {p : ℝ[X]}
    {n : ℕ} (hp : p.natDegree ≤ n) :
    Finite (ConnectedComponents ↥{θ ∈ K | 0 < p.eval θ}) ∧
      (Set.univ : Set (ConnectedComponents ↥{θ ∈ K | 0 < p.eval θ})).ncard ≤ n / 2 + 1 := by
  simpa using component_bound_aux hK hp true

/-- **Connected-component bound for `{θ ∈ K | p.eval θ ≤ 0}`**: on any interval `K : Set ℝ`,
`{θ ∈ K | p.eval θ ≤ 0}` has finitely many connected components, at most `n / 2 + 1` whenever
`p.natDegree ≤ n`. -/
theorem ncard_connectedComponents_nonpos_le {K : Set ℝ} (hK : K.OrdConnected) {p : ℝ[X]}
    {n : ℕ} (hp : p.natDegree ≤ n) :
    Finite (ConnectedComponents ↥{θ ∈ K | p.eval θ ≤ 0}) ∧
      (Set.univ : Set (ConnectedComponents ↥{θ ∈ K | p.eval θ ≤ 0})).ncard ≤ n / 2 + 1 := by
  have hset : {θ ∈ K | p.eval θ ≤ 0} = {θ ∈ K | 0 ≤ (-p).eval θ} := by ext θ; simp
  rw [hset]
  exact ncard_connectedComponents_nonneg_le hK (by simpa using hp)

/-- **Connected-component bound for `{θ ∈ K | p.eval θ < 0}`**: on any interval `K : Set ℝ`,
`{θ ∈ K | p.eval θ < 0}` has finitely many connected components, at most `n / 2 + 1` whenever
`p.natDegree ≤ n`. -/
theorem ncard_connectedComponents_neg_le {K : Set ℝ} (hK : K.OrdConnected) {p : ℝ[X]}
    {n : ℕ} (hp : p.natDegree ≤ n) :
    Finite (ConnectedComponents ↥{θ ∈ K | p.eval θ < 0}) ∧
      (Set.univ : Set (ConnectedComponents ↥{θ ∈ K | p.eval θ < 0})).ncard ≤ n / 2 + 1 := by
  have hset : {θ ∈ K | p.eval θ < 0} = {θ ∈ K | 0 < (-p).eval θ} := by ext θ; simp
  rw [hset]
  exact ncard_connectedComponents_pos_le hK (by simpa using hp)

private def ccMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) : ConnectedComponents X → ConnectedComponents Y :=
  Quotient.map' f fun x y hxy ↦ by
    have hsub : f '' connectedComponent x ⊆ connectedComponent (f x) :=
      IsPreconnected.subset_connectedComponent
        (isConnected_connectedComponent.image f hf.continuousOn).isPreconnected
        (Set.mem_image_of_mem f mem_connectedComponent)
    exact connectedComponent_eq (hsub ⟨y, hxy ▸ mem_connectedComponent, rfl⟩)

/-- **Connected-component intersection bound on `ℝ`**: if `A, B : Set ℝ` have finitely many
connected components `c₁` and `c₂`, then `A ∩ B` has at most `c₁ + c₂ - 1` connected
components. -/
theorem ncard_connectedComponents_inter_le {A B : Set ℝ}
    (hA : Finite (ConnectedComponents ↥A)) (hB : Finite (ConnectedComponents ↥B)) :
    Finite (ConnectedComponents ↥(A ∩ B)) ∧
      (Set.univ : Set (ConnectedComponents ↥(A ∩ B))).ncard ≤
        (Set.univ : Set (ConnectedComponents ↥A)).ncard +
          (Set.univ : Set (ConnectedComponents ↥B)).ncard - 1 := by
  rcases (A ∩ B).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀A, hx₀B⟩
  · rw [hemp]
    have : IsEmpty (ConnectedComponents ↥(∅ : Set ℝ)) :=
      ⟨fun C ↦ Quotient.inductionOn' C fun x ↦ x.2⟩
    refine ⟨Finite.of_subsingleton, ?_⟩
    simp
  · let c₁ : ℕ := Nat.card (ConnectedComponents ↥A)
    let c₂ : ℕ := Nat.card (ConnectedComponents ↥B)
    have hc₁_pos : 1 ≤ c₁ := Nat.card_pos_iff.mpr ⟨⟨ConnectedComponents.mk ⟨x₀, hx₀A⟩⟩, hA⟩
    have hc₂_pos : 1 ≤ c₂ := Nat.card_pos_iff.mpr ⟨⟨ConnectedComponents.mk ⟨x₀, hx₀B⟩⟩, hB⟩
    have hsort : ∀ (S : Set ℝ) (hS : Finite (ConnectedComponents ↥S)),
        ∃ (e : ConnectedComponents ↥S ≃ Fin (Nat.card (ConnectedComponents ↥S))),
          ∀ C₁ C₂ : ConnectedComponents ↥S, e C₁ < e C₂ →
            ∀ u ∈ (Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C₁}),
              ∀ v ∈ (Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C₂}), u < v := by
      intro S hS
      have hS' := hS
      let c : ℕ := Nat.card (ConnectedComponents ↥S)
      let f₀ : Fin c ≃ ConnectedComponents ↥S := (Finite.equivFin (ConnectedComponents ↥S)).symm
      have hex_pt : ∀ r : Fin c, ∃ u : ↥S, ConnectedComponents.mk u = f₀ r := fun r ↦
        Quotient.inductionOn' (f₀ r) fun u ↦ ⟨u, rfl⟩
      choose rep hrep using hex_pt
      have hrep_inj : Function.Injective fun r : Fin c ↦ (rep r).1 := fun r₁ r₂ h ↦
        f₀.injective (by rw [← hrep r₁, ← hrep r₂, Subtype.ext h])
      let pts : Finset ℝ := Finset.univ.image fun r : Fin c ↦ (rep r).1
      have hpts_card : pts.card = c := by
        rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_fin]
      let iso : Fin c ≃o pts := pts.orderIsoOfFin hpts_card
      let toPts : Fin c → pts := fun k ↦
        ⟨(rep k).1, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      have htoPts_bij : Function.Bijective toPts :=
        (Fintype.bijective_iff_injective_and_card toPts).mpr
          ⟨fun _ _ hk ↦ hrep_inj (congrArg (Subtype.val : pts → ℝ) hk), by simp [hpts_card]⟩
      let perm : Equiv.Perm (Fin c) := (Equiv.ofBijective toPts htoPts_bij).trans iso.toEquiv.symm
      let e : ConnectedComponents ↥S ≃ Fin c := f₀.symm.trans perm
      have hiso_eq : ∀ r : Fin c, (iso r).1 = (rep (perm.symm r)).1 := fun r ↦ by
        have h1 : toPts (perm.symm r) = iso r := by
          dsimp [perm]; simp [Equiv.ofBijective_apply_symm_apply]
        exact (congrArg Subtype.val h1).symm
      refine ⟨e, fun C₁ C₂ hlt u hu v hv ↦ ?_⟩
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      have hC₁ : ConnectedComponents.mk u' = C₁ := hu'
      have hC₂ : ConnectedComponents.mk v' = C₂ := hv'
      have hne_comp : C₁ ≠ C₂ := fun h ↦ (ne_of_lt hlt) (congrArg e h)
      have hdisj : Disjoint ((Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C₁}))
          ((Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C₂})) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        rw [Subtype.ext hab.symm] at ha
        exact hne_comp (ha.symm.trans hb)
      have hord_fib : ∀ (w' : ↥S) (C : ConnectedComponents ↥S),
          ConnectedComponents.mk w' = C →
          ((Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C})).OrdConnected := by
        intro w' C hCw
        have hpre : (ConnectedComponents.mk ⁻¹' {C} : Set ↥S) = connectedComponent w' := by
          ext z
          simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hCw, ConnectedComponents.coe_eq_coe]
          exact ⟨fun h ↦ h ▸ mem_connectedComponent, fun h ↦ (connectedComponent_eq h).symm⟩
        rw [hpre]
        exact isPreconnected_iff_ordConnected.mp
          (isConnected_connectedComponent.image _
            continuous_subtype_val.continuousOn).isPreconnected
      let p₁ : ℝ := (iso (e C₁)).1
      let p₂ : ℝ := (iso (e C₂)).1
      have hp₁_mem : p₁ ∈ (Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C₁}) := by
        refine ⟨rep (perm.symm (e C₁)), ?_, (hiso_eq (e C₁)).symm⟩
        change ConnectedComponents.mk (rep (perm.symm (e C₁))) = C₁
        rw [hrep]; dsimp [e]; simp
      have hp₂_mem : p₂ ∈ (Subtype.val : ↥S → ℝ) '' (ConnectedComponents.mk ⁻¹' {C₂}) := by
        refine ⟨rep (perm.symm (e C₂)), ?_, (hiso_eq (e C₂)).symm⟩
        change ConnectedComponents.mk (rep (perm.symm (e C₂))) = C₂
        rw [hrep]; dsimp [e]; simp
      have hp_lt : p₁ < p₂ := iso.strictMono hlt
      by_contra hnot_lt
      push Not at hnot_lt
      rcases le_total u'.1 p₂ with hup₂ | hp₂u
      · exact Set.disjoint_left.mp hdisj ⟨u', hu', rfl⟩
          ((hord_fib v' C₂ hC₂).out ⟨v', hv', rfl⟩ hp₂_mem ⟨hnot_lt, hup₂⟩)
      · exact Set.disjoint_left.mp hdisj
          ((hord_fib u' C₁ hC₁).out hp₁_mem ⟨u', hu', rfl⟩ ⟨hp_lt.le, hp₂u⟩) hp₂_mem
    obtain ⟨eA, heA⟩ := hsort A hA
    obtain ⟨eB, heB⟩ := hsort B hB
    let incA : ↥(A ∩ B) → ↥A := fun x ↦ ⟨x.1, x.2.1⟩
    let incB : ↥(A ∩ B) → ↥B := fun x ↦ ⟨x.1, x.2.2⟩
    have hcontA : Continuous incA := continuous_subtype_val.subtype_mk _
    have hcontB : Continuous incB := continuous_subtype_val.subtype_mk _
    let φ : ConnectedComponents ↥(A ∩ B) → Fin c₁ × Fin c₂ := fun C ↦
      (eA (ccMap hcontA C), eB (ccMap hcontB C))
    have hφ_inj : Function.Injective φ := by
      intro C₁ C₂ hφ
      have hA_eq := eA.injective (Prod.ext_iff.mp hφ).1
      have hB_eq := eB.injective (Prod.ext_iff.mp hφ).2
      induction C₁ using Quotient.inductionOn' with
      | h x₁ =>
        induction C₂ using Quotient.inductionOn' with
        | h x₂ =>
          change ConnectedComponents.mk (incA x₁) = ConnectedComponents.mk (incA x₂) at hA_eq
          change ConnectedComponents.mk (incB x₁) = ConnectedComponents.mk (incB x₂) at hB_eq
          have hord_A : ((Subtype.val : ↥A → ℝ) '' connectedComponent (incA x₁)).OrdConnected :=
            isPreconnected_iff_ordConnected.mp
              (isConnected_connectedComponent.image _
                continuous_subtype_val.continuousOn).isPreconnected
          have hord_B : ((Subtype.val : ↥B → ℝ) '' connectedComponent (incB x₁)).OrdConnected :=
            isPreconnected_iff_ordConnected.mp
              (isConnected_connectedComponent.image _
                continuous_subtype_val.continuousOn).isPreconnected
          have hsub_AB : ((Subtype.val : ↥A → ℝ) '' connectedComponent (incA x₁)) ∩
              ((Subtype.val : ↥B → ℝ) '' connectedComponent (incB x₁)) ⊆ A ∩ B := by
            rintro z ⟨⟨a, _, rfl⟩, ⟨b, _, hab⟩⟩; exact ⟨a.2, hab ▸ b.2⟩
          have hx₁_mem : x₁.1 ∈ ((Subtype.val : ↥A → ℝ) '' connectedComponent (incA x₁)) ∩
              ((Subtype.val : ↥B → ℝ) '' connectedComponent (incB x₁)) :=
            ⟨⟨incA x₁, mem_connectedComponent, rfl⟩, ⟨incB x₁, mem_connectedComponent, rfl⟩⟩
          have hx₂_mem : x₂.1 ∈ ((Subtype.val : ↥A → ℝ) '' connectedComponent (incA x₁)) ∩
              ((Subtype.val : ↥B → ℝ) '' connectedComponent (incB x₁)) :=
            ⟨⟨incA x₂,
              by rw [ConnectedComponents.coe_eq_coe.mp hA_eq]; exact mem_connectedComponent, rfl⟩,
             ⟨incB x₂,
              by rw [ConnectedComponents.coe_eq_coe.mp hB_eq]; exact mem_connectedComponent, rfl⟩⟩
          let incAB : ↥(((Subtype.val : ↥A → ℝ) '' connectedComponent (incA x₁)) ∩
              ((Subtype.val : ↥B → ℝ) '' connectedComponent (incB x₁))) → ↥(A ∩ B) :=
            fun z ↦ ⟨z.1, hsub_AB z.2⟩
          have : ConnectedSpace ↥(((Subtype.val : ↥A → ℝ) '' connectedComponent (incA x₁)) ∩
              ((Subtype.val : ↥B → ℝ) '' connectedComponent (incB x₁))) :=
            Subtype.connectedSpace
              ⟨⟨x₁.1, hx₁_mem⟩, isPreconnected_iff_ordConnected.mpr (hord_A.inter hord_B)⟩
          have hconn_AB : IsConnected (Set.range incAB) := by
            rw [← Set.image_univ]
            exact isConnected_univ.image incAB (continuous_subtype_val.subtype_mk _).continuousOn
          have hsub_cc : Set.range incAB ⊆ connectedComponent x₁ :=
            hconn_AB.isPreconnected.subset_connectedComponent ⟨⟨x₁.1, hx₁_mem⟩, rfl⟩
          have hx₂_cc : x₂ ∈ connectedComponent x₁ := hsub_cc ⟨⟨x₂.1, hx₂_mem⟩, rfl⟩
          exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hx₂_cc)
    have hmono : ∀ C₁ C₂ : ConnectedComponents ↥(A ∩ B),
        (φ C₁).1 < (φ C₂).1 → (φ C₁).2 ≤ (φ C₂).2 := by
      intro C₁ C₂ hlt
      by_contra hnot
      push Not at hnot
      induction C₁ using Quotient.inductionOn' with
      | h x₁ =>
        induction C₂ using Quotient.inductionOn' with
        | h x₂ =>
          have hx₁_A : x₁.1 ∈ (Subtype.val : ↥A → ℝ) ''
              (ConnectedComponents.mk ⁻¹' {ccMap hcontA (Quotient.mk'' x₁)}) :=
            ⟨incA x₁, Set.mem_preimage.mpr (Set.mem_singleton _), rfl⟩
          have hx₂_A : x₂.1 ∈ (Subtype.val : ↥A → ℝ) ''
              (ConnectedComponents.mk ⁻¹' {ccMap hcontA (Quotient.mk'' x₂)}) :=
            ⟨incA x₂, Set.mem_preimage.mpr (Set.mem_singleton _), rfl⟩
          have hx₁_B : x₁.1 ∈ (Subtype.val : ↥B → ℝ) ''
              (ConnectedComponents.mk ⁻¹' {ccMap hcontB (Quotient.mk'' x₁)}) :=
            ⟨incB x₁, Set.mem_preimage.mpr (Set.mem_singleton _), rfl⟩
          have hx₂_B : x₂.1 ∈ (Subtype.val : ↥B → ℝ) ''
              (ConnectedComponents.mk ⁻¹' {ccMap hcontB (Quotient.mk'' x₂)}) :=
            ⟨incB x₂, Set.mem_preimage.mpr (Set.mem_singleton _), rfl⟩
          have hlt_x := heA _ _ hlt x₁.1 hx₁_A x₂.1 hx₂_A
          have hgt_x := heB _ _ hnot x₂.1 hx₂_B x₁.1 hx₁_B
          linarith
    let ψ : ConnectedComponents ↥(A ∩ B) → Fin (c₁ + c₂ - 1) := fun C ↦
      ⟨(φ C).1.1 + (φ C).2.1, by have h1 := (φ C).1.2; have h2 := (φ C).2.2; omega⟩
    have hψ_inj : Function.Injective ψ := fun C₁ C₂ hψ ↦ by
      have hsum : (φ C₁).1.1 + (φ C₁).2.1 = (φ C₂).1.1 + (φ C₂).2.1 := Fin.ext_iff.mp hψ
      rcases lt_trichotomy (φ C₁).1 (φ C₂).1 with h1 | h1 | h1
      · have h2 := hmono C₁ C₂ h1; have h1' : (φ C₁).1.1 < (φ C₂).1.1 := h1
        have h2' : (φ C₁).2.1 ≤ (φ C₂).2.1 := h2; omega
      · exact hφ_inj (Prod.ext h1 (Fin.ext (by
          have h1' : (φ C₁).1.1 = (φ C₂).1.1 := Fin.ext_iff.mp h1; omega)))
      · have h2 := hmono C₂ C₁ h1; have h1' : (φ C₂).1.1 < (φ C₁).1.1 := h1
        have h2' : (φ C₂).2.1 ≤ (φ C₁).2.1 := h2; omega
    refine ⟨Finite.of_injective ψ hψ_inj, ?_⟩
    rw [Set.ncard_univ, Set.ncard_univ, Set.ncard_univ]
    exact (Nat.card_le_card_of_injective ψ hψ_inj).trans (by simp [c₁, c₂])

/-- The nonsingular basic-solution parameter locus
`Λ_B(K) = {θ ∈ K | D_B(θ) ≠ 0 ∧ ∀ c, 0 ≤ ((G(θ)_{•B})⁻¹ *ᵥ (q₀ + θ • q₁)) c}` on `K : Set ℝ`. -/
def nonsingBasicLocus {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ M₁ : Matrix ι ι ℝ)
    (q₀ q₁ : ι → ℝ) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (K : Set ℝ) : Set ℝ :=
  {θ ∈ K | (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0 ∧
    ∀ c : ι, 0 ≤ ((orderedComplementarySubmatrix (M₀ + θ • M₁) B τ)⁻¹ *ᵥ (q₀ + θ • q₁)) c}

/-- Definitional expansion of `Complementarity.nonsingBasicLocus`. -/
theorem nonsingBasicLocus_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M₀ M₁ : Matrix ι ι ℝ)
    (q₀ q₁ : ι → ℝ) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (K : Set ℝ) :
    nonsingBasicLocus M₀ M₁ q₀ q₁ B τ K =
      {θ ∈ K | (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0 ∧
        ∀ c : ι, 0 ≤ ((orderedComplementarySubmatrix (M₀ + θ • M₁) B τ)⁻¹ *ᵥ (q₀ + θ • q₁)) c} :=
  rfl

/-- Membership characterization for `Complementarity.nonsingBasicLocus`. -/
@[simp, grind =]
theorem mem_nonsingBasicLocus_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℝ} {q₀ q₁ : ι → ℝ} {B : Finset (ι ⊕ ι)} {τ : ι ≃ ↥B}
    {K : Set ℝ} {θ : ℝ} :
    θ ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ K ↔
      θ ∈ K ∧ (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0 ∧
        ∀ c : ι, 0 ≤ ((orderedComplementarySubmatrix (M₀ + θ • M₁) B τ)⁻¹ *ᵥ (q₀ + θ • q₁)) c :=
  Iff.rfl

/-- **Connected-component bound for the nonsingular basic-solution locus**: if `M₀ + θ • M₁` is a
`P₀`-matrix for every `θ ∈ K` on an interval `K : Set ℝ`, then `nonsingBasicLocus M₀ M₁ q₀ q₁ B τ K`
has at most `(Fintype.card ι + 1) * (Fintype.card ι / 2) + 1` connected components. -/
theorem ncard_connectedComponents_nonsingBasicLocus_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℝ} (q₀ q₁ : ι → ℝ) {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) {K : Set ℝ} (hK : K.OrdConnected)
    (hP0 : ∀ θ ∈ K, (M₀ + θ • M₁).IsP0Matrix) :
    Finite (ConnectedComponents ↥(nonsingBasicLocus M₀ M₁ q₀ q₁ B τ K)) ∧
      (Set.univ : Set (ConnectedComponents ↥(nonsingBasicLocus M₀ M₁ q₀ q₁ B τ K))).ncard ≤
        (Fintype.card ι + 1) * (Fintype.card ι / 2) + 1 := by
  let n : ℕ := Fintype.card ι
  let σ : ℝ := complementaryBasisSign ℝ B hB τ
  let pD : ℝ[X] := C σ * basisDetPoly M₀ M₁ B τ
  let pN : ι → ℝ[X] := fun c ↦ C σ * basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c
  have hdeg_pD : pD.natDegree ≤ n := by
    refine (Polynomial.natDegree_mul_le (p := C σ) (q := basisDetPoly M₀ M₁ B τ)).trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact natDegree_basisDetPoly_le M₀ M₁ hB τ
  have hdeg_pN : ∀ c : ι, (pN c).natDegree ≤ n := fun c ↦ by
    refine (Polynomial.natDegree_mul_le (p := C σ)
      (q := basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c)).trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact natDegree_basisAdjugateVecPoly_le M₀ M₁ q₀ q₁ hB τ c
  have hσ_ne : σ ≠ 0 := by
    rcases complementaryBasisSign_eq_one_or_neg_one ℝ B hB τ with h | h <;> simp [σ, h]
  have hset_eq : nonsingBasicLocus M₀ M₁ q₀ q₁ B τ K =
      {θ ∈ K | 0 < pD.eval θ} ∩ ⋂ c : ι, {θ ∈ K | 0 ≤ (pN c).eval θ} := by
    ext θ
    simp only [mem_nonsingBasicLocus_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      pD, pN, Polynomial.eval_mul, Polynomial.eval_C]
    constructor
    · rintro ⟨hθK, hdet, hu⟩
      have hσ_pos : 0 < σ * (basisDetPoly M₀ M₁ B τ).eval θ := by
        change 0 < complementaryBasisSign ℝ B hB τ * (basisDetPoly M₀ M₁ B τ).eval θ
        rw [eval_basisDetPoly]
        exact complementaryBasisSign_mul_det_pencil_pos_of_isP0Matrix_of_ne_zero
          hB τ (hP0 θ hθK) hdet
      refine ⟨⟨hθK, hσ_pos⟩, fun c ↦ ⟨hθK, ?_⟩⟩
      have hc := hu c
      rw [orderedComplementarySubmatrix_inv_mulVec (hB := hB),
        basicSolVec_eq_smul_eval_basisAdjugateVecPoly (hB := hB) M₀ M₁ q₀ q₁ τ hdet c] at hc
      have hprod := mul_nonneg hσ_pos.le hc
      have hsimp : (σ * (basisDetPoly M₀ M₁ B τ).eval θ) *
          (((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ * (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) =
          σ * (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ := by
        calc
          _ = σ * (((basisDetPoly M₀ M₁ B τ).eval θ * ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹) *
                (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hdet, one_mul]
      rwa [hsimp] at hprod
    · rintro ⟨⟨hθK, hσ_pos⟩, hN⟩
      have hdet : (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0 := fun h0 ↦ by simp [h0] at hσ_pos
      refine ⟨hθK, hdet, fun c ↦ ?_⟩
      rw [orderedComplementarySubmatrix_inv_mulVec (hB := hB),
        basicSolVec_eq_smul_eval_basisAdjugateVecPoly (hB := hB) M₀ M₁ q₀ q₁ τ hdet c]
      have hprod := mul_nonneg (inv_nonneg.mpr hσ_pos.le) (hN c).2
      have hsimp : (σ * (basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ *
          (σ * (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) =
          ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ *
            (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ := by
        rw [mul_inv]
        calc
          (σ⁻¹ * ((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹) *
              (σ * (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) =
            (σ⁻¹ * σ) * (((basisDetPoly M₀ M₁ B τ).eval θ)⁻¹ *
              (basisAdjugateVecPoly M₀ M₁ q₀ q₁ B τ c).eval θ) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hσ_ne, one_mul]
      rwa [hsimp] at hprod
  rw [hset_eq]
  have hind : ∀ s : Finset ι,
      Finite (ConnectedComponents ↥({θ ∈ K | 0 < pD.eval θ} ∩
        ⋂ c ∈ s, {θ ∈ K | 0 ≤ (pN c).eval θ})) ∧
      (Set.univ : Set (ConnectedComponents ↥({θ ∈ K | 0 < pD.eval θ} ∩
        ⋂ c ∈ s, {θ ∈ K | 0 ≤ (pN c).eval θ}))).ncard ≤ (s.card + 1) * (n / 2) + 1 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have hempty : ({θ ∈ K | 0 < pD.eval θ} ∩
          ⋂ c ∈ (∅ : Finset ι), {θ ∈ K | 0 ≤ (pN c).eval θ}) = {θ ∈ K | 0 < pD.eval θ} := by
        ext θ; simp
      rw [hempty, Finset.card_empty, zero_add, one_mul]
      exact ncard_connectedComponents_pos_le hK hdeg_pD
    | @insert a s ha ih =>
      have hinter : {θ ∈ K | 0 < pD.eval θ} ∩ ⋂ c ∈ insert a s, {θ ∈ K | 0 ≤ (pN c).eval θ} =
          ({θ ∈ K | 0 < pD.eval θ} ∩ ⋂ c ∈ s, {θ ∈ K | 0 ≤ (pN c).eval θ}) ∩
            {θ ∈ K | 0 ≤ (pN a).eval θ} := by
        ext θ
        simp only [Finset.mem_insert, Set.mem_inter_iff, Set.mem_iInter, forall_eq_or_imp]
        tauto
      rw [hinter, Finset.card_insert_of_notMem ha]
      obtain ⟨hfin1, hle1⟩ := ih
      obtain ⟨hfin2, hle2⟩ := ncard_connectedComponents_nonneg_le hK (hdeg_pN a)
      obtain ⟨hfin_tot, hle_tot⟩ := ncard_connectedComponents_inter_le hfin1 hfin2
      refine ⟨hfin_tot, hle_tot.trans ?_⟩
      have : (s.card + 1 + 1) * (n / 2) + 1 =
          ((s.card + 1) * (n / 2) + 1) + (n / 2 + 1) - 1 := by ring_nf; omega
      omega
  have huniv : ({θ ∈ K | 0 < pD.eval θ} ∩
      ⋂ c ∈ (Finset.univ : Finset ι), {θ ∈ K | 0 ≤ (pN c).eval θ}) =
      ({θ ∈ K | 0 < pD.eval θ} ∩ ⋂ c : ι, {θ ∈ K | 0 ≤ (pN c).eval θ}) := by
    ext θ; simp
  rw [← huniv]
  simpa [n] using hind Finset.univ

/-- **Sharpness of the `n / 2 + 1` single-polynomial connected-component bound**: for every `n : ℕ`,
there exists `p : ℝ[X]` with `p.natDegree ≤ n` such that `{θ : ℝ | 0 ≤ p.eval θ}` has exactly
`n / 2 + 1` connected components. -/
theorem sharpness_nonneg_connectedComponents (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (Set.univ : Set (ConnectedComponents ↥{θ : ℝ | 0 ≤ p.eval θ})).ncard = n / 2 + 1 := by
  let k₀ : ℕ := n / 2
  let fac : ℕ → ℝ[X] := fun k ↦
    (X - C (2 * ((k : ℝ) + 1))) * (X - C (2 * ((k : ℝ) + 1) + 1))
  let p : ℝ[X] := ∏ k ∈ Finset.range k₀, fac k
  have hp_deg : p.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le (s := Finset.range k₀) (f := fac)).trans ?_
    have hfac_deg : ∀ k ∈ Finset.range k₀, (fac k).natDegree ≤ 2 := fun k _ ↦ by
      dsimp [fac]
      have h1 : (X - C (2 * ((k : ℝ) + 1))).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X_sub_C]
      have h2 : (X - C (2 * ((k : ℝ) + 1) + 1)).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X_sub_C]
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    calc
      ∑ k ∈ Finset.range k₀, (fac k).natDegree ≤ ∑ _k ∈ Finset.range k₀, 2 :=
        Finset.sum_le_sum hfac_deg
      _ = 2 * k₀ := by simp [Nat.mul_comm]
      _ ≤ n := Nat.mul_div_le n 2
  have hset_eq : {θ : ℝ | 0 ≤ p.eval θ} = {θ ∈ (Set.univ : Set ℝ) | 0 ≤ p.eval θ} := by
    ext θ; simp
  have hbound := ncard_connectedComponents_nonneg_le Set.ordConnected_univ hp_deg
  rw [← hset_eq] at hbound
  have hfin : Finite (ConnectedComponents ↥{θ : ℝ | 0 ≤ p.eval θ}) := hbound.1
  let x : Fin (k₀ + 1) → ℝ := fun j ↦ (2 * j.1 + 1 : ℝ)
  have hx_mem : ∀ j : Fin (k₀ + 1), x j ∈ {θ : ℝ | 0 ≤ p.eval θ} := fun j ↦ by
    change 0 ≤ p.eval (x j)
    simp only [p, Polynomial.eval_prod]
    refine Finset.prod_nonneg fun k _ ↦ ?_
    dsimp [fac, x]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hkj : k + 1 ≤ j.1
    · have hk1 : 2 * ((k : ℝ) + 1) ≤ 2 * j.1 + 1 := by
        exact_mod_cast (by omega : 2 * (k + 1) ≤ 2 * j.1 + 1)
      have hk2 : 2 * ((k : ℝ) + 1) + 1 ≤ 2 * j.1 + 1 := by
        exact_mod_cast (by omega : 2 * (k + 1) + 1 ≤ 2 * j.1 + 1)
      exact mul_nonneg (by linarith) (by linarith)
    · have hk1 : 2 * (j.1 : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
        exact_mod_cast (by omega : 2 * j.1 + 1 ≤ 2 * (k + 1))
      have hk2 : 2 * (j.1 : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) + 1 := by
        exact_mod_cast (by omega : 2 * j.1 + 1 ≤ 2 * (k + 1) + 1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hy_neg : ∀ j : ℕ, j < k₀ → p.eval (2 * j + 5 / 2 : ℝ) < 0 := fun j hj ↦ by
    simp only [p, Polynomial.eval_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)]
    have hneg_j : (fac j).eval (2 * j + 5 / 2 : ℝ) < 0 := by
      dsimp [fac]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      nlinarith
    have hpos_rest : 0 < ∏ k ∈ (Finset.range k₀).erase j, (fac k).eval (2 * j + 5 / 2 : ℝ) := by
      refine Finset.prod_pos fun k hk ↦ ?_
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      dsimp [fac]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk1 : 2 * ((k : ℝ) + 1) < 2 * (j : ℝ) + 5 / 2 := by
          have hcast : (2 * (k + 1) : ℝ) ≤ 2 * j := by
            exact_mod_cast (by omega : 2 * (k + 1) ≤ 2 * j)
          linarith
        have hk2 : 2 * ((k : ℝ) + 1) + 1 < 2 * (j : ℝ) + 5 / 2 := by
          have hcast : (2 * (k + 1) + 1 : ℝ) ≤ 2 * j + 1 := by
            exact_mod_cast (by omega : 2 * (k + 1) + 1 ≤ 2 * j + 1)
          linarith
        exact mul_pos (by linarith) (by linarith)
      · have hk1 : 2 * (j : ℝ) + 5 / 2 < 2 * ((k : ℝ) + 1) := by
          have hcast : (2 * j + 4 : ℝ) ≤ 2 * (k + 1) := by
            exact_mod_cast (by omega : 2 * j + 4 ≤ 2 * (k + 1))
          linarith
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_neg_of_neg_of_pos hneg_j hpos_rest
  let S : Set ℝ := {θ : ℝ | 0 ≤ p.eval θ}
  let emb : Fin (k₀ + 1) ↪ ConnectedComponents ↥S :=
    ⟨fun j ↦ ConnectedComponents.mk ⟨x j, hx_mem j⟩, fun a b hab ↦ by
      by_contra hne
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hlt_val : a.1 < b.1 := hlt
      have hb_cc : (⟨x b, hx_mem b⟩ : ↥S) ∈ connectedComponent ⟨x a, hx_mem a⟩ := by
        rw [ConnectedComponents.coe_eq_coe.mp hab]
        exact mem_connectedComponent
      let Ca : Set ℝ := Subtype.val '' connectedComponent (⟨x a, hx_mem a⟩ : ↥S)
      have hCa_ord : Ca.OrdConnected := isPreconnected_iff_ordConnected.mp
        (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn).isPreconnected
      have hy_Ca : (2 * (a.1 : ℝ) + 5 / 2) ∈ Ca := by
        refine hCa_ord.out ⟨⟨x a, hx_mem a⟩, mem_connectedComponent, rfl⟩
          ⟨⟨x b, hx_mem b⟩, hb_cc, rfl⟩ ⟨?_, ?_⟩
        · dsimp [x]; linarith
        · dsimp [x]
          have hcast : (2 * (a.1 + 1) + 1 : ℝ) ≤ 2 * b.1 + 1 := by
            exact_mod_cast (by omega : 2 * (a.1 + 1) + 1 ≤ 2 * b.1 + 1)
          linarith
      rcases hy_Ca with ⟨w, _, hw⟩
      have hnonneg : 0 ≤ p.eval (2 * (a.1 : ℝ) + 5 / 2) := hw ▸ w.2
      linarith [hy_neg a.1 (by omega)]⟩
  have hlower : k₀ + 1 ≤ (Set.univ : Set (ConnectedComponents ↥S)).ncard := by
    rw [Set.ncard_univ]
    exact (Nat.card_fin _).symm.le.trans (Nat.card_le_card_of_injective emb emb.injective)
  exact ⟨p, hp_deg, le_antisymm hbound.2 hlower⟩

/-- **Multi-constraint `Fin 2` witness with `3 > 2 / 2 + 1` connected components**: for the
monotone `P`-matrix pencil `M(θ) = !![1, -θ; θ, 1]` and `q(θ) = ![-6 + θ, -6 - θ]` on `Fin 2`,
the full `z`-basis `B = Finset.univ.image Sum.inr` has `nonsingBasicLocus` equal to
`Set.Iic (-3) ∪ Set.Icc (-2) 2 ∪ Set.Ici 3`, which has `3` connected components. -/
theorem exists_nonsingBasicLocus_three_components_fin_two :
    ∃ (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ) (q₀ q₁ : Fin 2 → ℝ)
      (B : Finset (Fin 2 ⊕ Fin 2)) (hB : IsComplementaryBasis B),
      (∀ θ : ℝ, IsMonotoneMatrix (M₀ + θ • M₁) ∧ (M₀ + θ • M₁).IsPMatrix) ∧
        nonsingBasicLocus M₀ M₁ q₀ q₁ B (canonicalBasisEquiv B hB) Set.univ =
          Set.Iic (-3) ∪ Set.Icc (-2) 2 ∪ Set.Ici 3 ∧
        (Set.univ : Set (ConnectedComponents
          ↥(nonsingBasicLocus M₀ M₁ q₀ q₁ B (canonicalBasisEquiv B hB) Set.univ))).ncard = 3 := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let q₀ : Fin 2 → ℝ := ![-6, -6]
  let q₁ : Fin 2 → ℝ := ![1, -1]
  let B : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inr
  have hB : IsComplementaryBasis B := fun i ↦ by fin_cases i <;> simp [B]
  let τ : Fin 2 ≃ ↥B := canonicalBasisEquiv B hB
  have hJ : zIndexSet B = Finset.univ := by ext i; fin_cases i <;> simp [B]
  have hM_prop : ∀ θ : ℝ, IsMonotoneMatrix (M₀ + θ • M₁) ∧ (M₀ + θ • M₁).IsPMatrix := by
    intro θ
    refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
    · have hquad : x ⬝ᵥ ((M₀ + θ • M₁) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M₀, M₁, Matrix.add_apply,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        ring
      rw [hquad]; positivity
    · by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · have hs_eq : s = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
        subst hs_eq
        rw [Matrix.principalMinor_univ, Matrix.det_fin_two]
        simp only [M₀, M₁, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
        ring_nf; positivity
      · have hs_eq : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
        subst hs_eq; simp [M₀, M₁]
      · have hs_eq : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
        subst hs_eq; simp [M₀, M₁]
      · exfalso; obtain ⟨i, hi⟩ := hs; fin_cases i <;> contradiction
  have hlocus : nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ =
      Set.Iic (-3) ∪ Set.Icc (-2) 2 ∪ Set.Ici 3 := by
    ext θ
    simp only [mem_nonsingBasicLocus_iff, Set.mem_univ, true_and, Set.mem_union, Set.mem_Iic,
      Set.mem_Icc, Set.mem_Ici]
    have hdet_val : (basisDetPoly M₀ M₁ B τ).eval θ = 1 + θ ^ 2 := by
      rw [eval_basisDetPoly]
      have hsign : complementaryBasisSign ℝ B hB τ = 1 := by
        rw [complementaryBasisSign_def, basisOrderPerm_refl, Equiv.Perm.sign_refl, hJ]; simp
      have hdet_eq := complementaryBasisSign_mul_det_pencil_eq_principalMinor M₀ M₁ hB τ θ
      rw [hsign, one_mul, hJ, Matrix.principalMinor_univ] at hdet_eq
      rw [hdet_eq, Matrix.det_fin_two]
      simp only [M₀, M₁, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      ring
    have hdet_ne : (basisDetPoly M₀ M₁ B τ).eval θ ≠ 0 := by rw [hdet_val]; positivity
    have hu_formula : ∀ c : Fin 2,
        ((orderedComplementarySubmatrix (M₀ + θ • M₁) B τ)⁻¹ *ᵥ (q₀ + θ • q₁)) c =
          if c = 0 then (θ + 3) * (θ + 2) / (1 + θ ^ 2)
          else (θ - 2) * (θ - 3) / (1 + θ ^ 2) := by
      let A : Matrix (Fin 2) (Fin 2) ℝ := orderedComplementarySubmatrix (M₀ + θ • M₁) B τ
      let u : Fin 2 → ℝ := ![(θ + 3) * (θ + 2) / (1 + θ ^ 2),
        (θ - 2) * (θ - 3) / (1 + θ ^ 2)]
      have hdetA : A.det ≠ 0 := by rw [← eval_basisDetPoly]; exact hdet_ne
      have hcol : ∀ c : Fin 2, (τ c).1 = Sum.inr c := fun c ↦ by
        dsimp [τ]; rw [hJ, complementaryCol_apply_mem (Finset.mem_univ c)]
      have hAu : A *ᵥ u = q₀ + θ • q₁ := by
        ext i
        fin_cases i <;>
          (simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            orderedComplementarySubmatrix_apply, hcol, M₀, M₁, q₀, q₁, u];
           field_simp [show (1 + θ ^ 2 : ℝ) ≠ 0 by positivity]; ring)
      have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdetA)
      have hinv_u : A⁻¹ *ᵥ (q₀ + θ • q₁) = u := by
        calc
          A⁻¹ *ᵥ (q₀ + θ • q₁) = A⁻¹ *ᵥ (A *ᵥ u) := by rw [hAu]
          _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.mulVec_mulVec]
          _ = u := by rw [hinvA, Matrix.one_mulVec]
      intro c; rw [hinv_u]; fin_cases c <;> simp [u]
    simp only [hu_formula, Fin.forall_fin_two, ite_true, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ite_false]
    have hden_pos : (0 : ℝ) < 1 + θ ^ 2 := by positivity
    rw [div_nonneg_iff, div_nonneg_iff]
    constructor
    · rintro ⟨_, h0, h1⟩
      rcases h0 with ⟨h0n, _⟩ | ⟨_, h0d⟩
      · rcases h1 with ⟨h1n, _⟩ | ⟨_, h1d⟩
        · by_cases hle3 : θ ≤ -3
          · exact Or.inl (Or.inl hle3)
          · push Not at hle3
            have hge2 : -2 ≤ θ := by nlinarith
            by_cases hle2 : θ ≤ 2
            · exact Or.inl (Or.inr ⟨hge2, hle2⟩)
            · push Not at hle2; exact Or.inr (by nlinarith)
        · linarith
      · linarith
    · intro h
      refine ⟨hdet_ne, Or.inl ⟨?_, hden_pos.le⟩, Or.inl ⟨?_, hden_pos.le⟩⟩
      · rcases h with (hle3 | ⟨hge2, _⟩) | hge3 <;> nlinarith
      · rcases h with (hle3 | ⟨_, hle2⟩) | hge3 <;> nlinarith
  let L : Set ℝ := nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ
  let pts : Fin 3 → ℝ := ![-4, 0, 4]
  have hpts_mem : ∀ j : Fin 3, pts j ∈ L := fun j ↦ by
    change pts j ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ
    rw [hlocus]; fin_cases j <;> simp [pts] <;> norm_num
  let emb : Fin 3 ↪ ConnectedComponents ↥L :=
    ⟨fun j ↦ ConnectedComponents.mk ⟨pts j, hpts_mem j⟩, fun a b hab ↦ by
      by_contra hne
      have hb_cc : (⟨pts b, hpts_mem b⟩ : ↥L) ∈ connectedComponent ⟨pts a, hpts_mem a⟩ := by
        rw [ConnectedComponents.coe_eq_coe.mp hab]
        exact mem_connectedComponent
      let Ca : Set ℝ := Subtype.val '' connectedComponent (⟨pts a, hpts_mem a⟩ : ↥L)
      have hCa_ord : Ca.OrdConnected := isPreconnected_iff_ordConnected.mp
        (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn).isPreconnected
      have hnot_mid : ∀ mid : ℝ, mid ∈ Set.Icc (pts a) (pts b) ∨ mid ∈ Set.Icc (pts b) (pts a) →
          mid ∈ L := fun mid hbtw ↦ by
        have hmid_Ca : mid ∈ Ca := by
          rcases hbtw with h1 | h2
          · exact hCa_ord.out ⟨⟨pts a, hpts_mem a⟩, mem_connectedComponent, rfl⟩
              ⟨⟨pts b, hpts_mem b⟩, hb_cc, rfl⟩ h1
          · exact hCa_ord.out ⟨⟨pts b, hpts_mem b⟩, hb_cc, rfl⟩
              ⟨⟨pts a, hpts_mem a⟩, mem_connectedComponent, rfl⟩ h2
        rcases hmid_Ca with ⟨w, _, hw⟩
        exact hw ▸ w.2
      have hne_val : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
      fin_cases a <;> fin_cases b <;> simp at hne_val
      · have hL := hnot_mid (-5 / 2) (Or.inl (by norm_num [pts]))
        change (-5 / 2 : ℝ) ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ at hL
        rw [hlocus] at hL; simp at hL; norm_num at hL
      · have hL := hnot_mid (-5 / 2) (Or.inl (by norm_num [pts]))
        change (-5 / 2 : ℝ) ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ at hL
        rw [hlocus] at hL; simp at hL; norm_num at hL
      · have hL := hnot_mid (-5 / 2) (Or.inr (by norm_num [pts]))
        change (-5 / 2 : ℝ) ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ at hL
        rw [hlocus] at hL; simp at hL; norm_num at hL
      · have hL := hnot_mid (5 / 2) (Or.inl (by norm_num [pts]))
        change (5 / 2 : ℝ) ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ at hL
        rw [hlocus] at hL; simp at hL; norm_num at hL
      · have hL := hnot_mid (-5 / 2) (Or.inr (by norm_num [pts]))
        change (-5 / 2 : ℝ) ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ at hL
        rw [hlocus] at hL; simp at hL; norm_num at hL
      · have hL := hnot_mid (5 / 2) (Or.inr (by norm_num [pts]))
        change (5 / 2 : ℝ) ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ at hL
        rw [hlocus] at hL; simp at hL; norm_num at hL⟩
  have hsurj : Function.Surjective emb := by
    intro C
    induction C using Quotient.inductionOn' with
    | h x =>
      have hxL : x.1 ∈ Set.Iic (-3) ∪ Set.Icc (-2) 2 ∪ Set.Ici 3 := hlocus ▸ x.2
      have hconn_sub : ∀ {S : Set ℝ} (hS_conn : IsConnected S) (hSL : S ⊆ L)
          {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S),
          ConnectedComponents.mk (⟨u, hSL hu⟩ : ↥L) = ConnectedComponents.mk ⟨v, hSL hv⟩ := by
        intro S hS_conn hSL u v hu hv
        let fS : S → ↥L := fun z ↦ ⟨z.1, hSL z.2⟩
        have : ConnectedSpace S := Subtype.connectedSpace hS_conn
        have hrange : IsConnected (Set.range fS) := by
          rw [← Set.image_univ]
          exact isConnected_univ.image fS (continuous_subtype_val.subtype_mk _).continuousOn
        have hsub_cc : Set.range fS ⊆ connectedComponent ⟨u, hSL hu⟩ :=
          hrange.isPreconnected.subset_connectedComponent ⟨⟨u, hu⟩, rfl⟩
        have hv_cc : (⟨v, hSL hv⟩ : ↥L) ∈ connectedComponent ⟨u, hSL hu⟩ :=
          hsub_cc ⟨⟨v, hv⟩, rfl⟩
        exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hv_cc)
      rcases hxL with (hx1 | hx2) | hx3
      · refine ⟨0, ?_⟩
        exact hconn_sub isConnected_Iic
          (fun z hz ↦ by
            change z ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ
            rw [hlocus]; exact Or.inl (Or.inl hz))
          (by norm_num [pts]) hx1
      · refine ⟨1, ?_⟩
        exact hconn_sub (isConnected_Icc (by norm_num))
          (fun z hz ↦ by
            change z ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ
            rw [hlocus]; exact Or.inl (Or.inr hz))
          (by simp [pts]) hx2
      · refine ⟨2, ?_⟩
        exact hconn_sub isConnected_Ici
          (fun z hz ↦ by
            change z ∈ nonsingBasicLocus M₀ M₁ q₀ q₁ B τ Set.univ
            rw [hlocus]; exact Or.inr hz)
          (by norm_num [pts]) hx3
  have hfin : Finite (ConnectedComponents ↥L) :=
    (ncard_connectedComponents_nonsingBasicLocus_le q₀ q₁ hB τ Set.ordConnected_univ
      (fun θ _ ↦ (IsMonotoneMatrix.isSufficient (hM_prop θ).1).isP0Matrix)).1
  have hupper : (Set.univ : Set (ConnectedComponents ↥L)).ncard ≤ 3 := by
    rw [Set.ncard_univ]
    exact (Nat.card_le_card_of_injective (Function.surjInv hsurj)
      (Function.injective_surjInv hsurj)).trans (by simp)
  have hlower : 3 ≤ (Set.univ : Set (ConnectedComponents ↥L)).ncard := by
    rw [Set.ncard_univ]
    exact (Nat.card_fin 3).symm.le.trans (Nat.card_le_card_of_injective emb emb.injective)
  exact ⟨M₀, M₁, q₀, q₁, B, hB, hM_prop, hlocus, le_antisymm hupper hlower⟩

end ComponentBounds

end Complementarity
