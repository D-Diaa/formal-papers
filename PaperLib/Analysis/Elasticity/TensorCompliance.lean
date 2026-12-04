module

public import PaperLib.Analysis.Elasticity.TensorInvariants

/-!
# Fourth-Order Elasticity Tensor Inversion, Coercivity, and Ellipticity

Dimension-generic symmetric-subspace elasticity infrastructure on `Matrix ι ι ℝ` equipped with
`Matrix.Norms.Frobenius` and `Matrix.infinitesimalStrain`:

1. **Symmetric and skew-symmetric matrix submodules**: `Elasticity.SymmMatrixSubmodule`,
   `Elasticity.SkewMatrixSubmodule`, membership characterizations, strain/rotation membership, and
   Frobenius orthogonality `Elasticity.frobenius_inner_mem_symmMatrix_skewMatrix`.
2. **Fourth-order major transpose (`Elasticity.tensorTranspose`)**: involutivity, characterization
   of `HasMajorSymm`, preservation of `HasMinorSymm`, linearity, composition reversal, Frobenius
   adjointness `Elasticity.frobenius_inner_applyMatrix_eq_tensorTranspose`, and minor-symmetry
   action properties.
3. **Symmetric-subspace operators, invertibility, and compliance inversion**:
   `Elasticity.symmLinearMap`, `Elasticity.IsSymmInvertible` with bijectivity and injectivity
   equivalences, `Elasticity.tensorInv` with uniqueness, involutivity, transpose/composition/major
   symmetry laws, and comparison-medium conjugation identities (`Elasticity.isSymmInvertible_conj`,
   `Elasticity.tensorInv_conj`, `Elasticity.tensorComp_left_tensorInv_conj_transpose`,
   `Elasticity.tensorComp_left_tensorInv_conj`, `Elasticity.tensorComp_tensorInv_conj_transpose`).
4. **Symmetric positive definiteness (`Elasticity.IsSymmPosDef`)**: nonnegativity and kernel
   characterization, positive coercivity via compactness of the symmetric Frobenius unit sphere
   (`Elasticity.IsSymmPosDef.exists_pos_coercive`), invertibility, transpose/inverse/conjugation
   permanence, and isotropic elasticity positivity (`Elasticity.isSymmPosDef_isotropicElasticity`).
5. **Rank-one matrices and Legendre–Hadamard ellipticity**: `Elasticity.rankOneMatrix`,
   rank-one quadratic identity `Elasticity.dotProduct_mulVec_acousticTensor_rankOneMatrix`,
   ellipticity without major symmetry (`Elasticity.dotProduct_mulVec_acousticTensor_pos`), and
   `Matrix.PosDef` under major symmetry (`Elasticity.posDef_acousticTensor_of_isSymmPosDef`).
6. **Nontrivial `Fin 2` and `Fin 3` witnesses**: non-major-symmetric positive definite tensor and
   its compliance inverse, indefinite Hooke tensor, singular nonzero Hooke tensor, and 3D isotropic
   `IsSymmPosDef` / `PosDef` acoustic tensor witness.

## Main declarations

- `Elasticity.SymmMatrixSubmodule`, `Elasticity.SkewMatrixSubmodule`,
  `Elasticity.mem_symmMatrixSubmodule_iff`, `Elasticity.mem_skewMatrixSubmodule_iff`,
  `Elasticity.infinitesimalStrain_mem_symmMatrix`,
  `Elasticity.infinitesimalRotation_mem_skewMatrix`,
  `Elasticity.frobenius_inner_mem_symmMatrix_skewMatrix`.
- `Elasticity.tensorTranspose`, `Elasticity.tensorTranspose_def`,
  `Elasticity.tensorTranspose_apply`, `Elasticity.tensorTranspose_tensorTranspose`,
  `Elasticity.hasMajorSymm_iff_tensorTranspose_eq`, `Elasticity.hasMinorSymm_tensorTranspose_iff`,
  `Elasticity.tensorTranspose_add`, `Elasticity.tensorTranspose_sub`,
  `Elasticity.tensorTranspose_smul`, `Elasticity.tensorTranspose_symmIdentity`,
  `Elasticity.tensorTranspose_tensorComp`, `Elasticity.applyMatrix_neg_left`,
  `Elasticity.applyMatrix_neg_right`,
  `Elasticity.frobenius_inner_applyMatrix_eq_tensorTranspose`,
  `Elasticity.applyMatrix_tensorTranspose_isSymm`,
  `Elasticity.applyMatrix_tensorTranspose_infinitesimalStrain`.
- `Elasticity.symmLinearMap`, `Elasticity.IsSymmInvertible`, `Elasticity.isSymmInvertible_iff`,
  `Elasticity.isSymmInvertible_iff_bijective`, `Elasticity.isSymmInvertible_iff_injective`,
  `Elasticity.tensorInv`, `Elasticity.tensorInv_def`, `Elasticity.hasMinorSymm_tensorInv`,
  `Elasticity.tensorComp_tensorInv`, `Elasticity.tensorComp_tensorInv_left`,
  `Elasticity.applyMatrix_tensorInv_applyMatrix_of_isSymm`,
  `Elasticity.applyMatrix_applyMatrix_tensorInv`, `Elasticity.isSymmInvertible_tensorInv`,
  `Elasticity.tensorInv_tensorInv`, `Elasticity.tensorInv_unique`,
  `Elasticity.isSymmInvertible_tensorTranspose`, `Elasticity.tensorInv_tensorTranspose`,
  `Elasticity.isSymmInvertible_tensorComp`, `Elasticity.tensorInv_tensorComp`,
  `Elasticity.hasMajorSymm_tensorInv`, `Elasticity.isSymmInvertible_isotropicTensor`,
  `Elasticity.tensorInv_isotropicTensor`, `Elasticity.isSymmInvertible_isotropicElasticity`,
  `Elasticity.tensorInv_isotropicElasticity`, `Elasticity.isSymmInvertible_conj`,
  `Elasticity.tensorInv_conj`, `Elasticity.tensorComp_left_tensorInv_conj_transpose`,
  `Elasticity.tensorComp_left_tensorInv_conj`, `Elasticity.tensorComp_tensorInv_conj_transpose`.
- `Elasticity.IsSymmPosDef`, `Elasticity.isSymmPosDef_def`, `Elasticity.isSymmPosDef_iff`,
  `Elasticity.IsSymmPosDef.nonneg`, `Elasticity.IsSymmPosDef.eq_zero_iff_symm`,
  `Elasticity.IsSymmPosDef.eq_zero_iff`, `Elasticity.IsSymmPosDef.exists_pos_coercive`,
  `Elasticity.IsSymmPosDef.isSymmInvertible`, `Elasticity.IsSymmPosDef.tensorTranspose`,
  `Elasticity.IsSymmPosDef.tensorInv`, `Elasticity.IsSymmPosDef.conj`,
  `Elasticity.isSymmPosDef_isotropicTensor`, `Elasticity.isSymmPosDef_isotropicElasticity`.
- `Elasticity.rankOneMatrix`, `Elasticity.dotProduct_mulVec_acousticTensor_rankOneMatrix`,
  `Elasticity.infinitesimalStrain_rankOneMatrix_ne_zero`,
  `Elasticity.dotProduct_mulVec_acousticTensor_pos`,
  `Elasticity.posDef_acousticTensor_of_isSymmPosDef`.
- `Elasticity.exists_isSymmPosDef_not_hasMajorSymm_fin_two`,
  `Elasticity.exists_hooke_not_isSymmPosDef_fin_two`,
  `Elasticity.exists_nonzero_hooke_not_isSymmInvertible_fin_two`,
  `Elasticity.exists_isSymmPosDef_posDef_acousticTensor_fin_three`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma sum_comm_2_2_tc {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, f a b c d =
      ∑ c : ι, ∑ d : ι, ∑ a : ι, ∑ b : ι, f a b c d := by
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma frobenius_inner_smul_left_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]

private lemma frobenius_inner_one_right_tc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪A, (1 : Matrix ι ι ℝ)⟫_ℝ = A.trace := by
  rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### 1. Symmetric and Skew-Symmetric Matrix Submodules -/

section SymmSkewSubmodules

/-- The real submodule of symmetric square matrices `Aᵀ = A`. -/
def SymmMatrixSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

@[simp, grind =]
theorem mem_symmMatrixSubmodule_iff {ι : Type*} {A : Matrix ι ι ℝ} :
    A ∈ SymmMatrixSubmodule ι ↔ A.IsSymm :=
  Iff.rfl

/-- The real submodule of skew-symmetric square matrices `Aᵀ = -A`. -/
def SkewMatrixSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' hA hB := by rw [Set.mem_ofPred_eq, transpose_add, hA, hB, neg_add]
  smul_mem' c _ hA := by rw [Set.mem_ofPred_eq, transpose_smul, hA, smul_neg]

@[simp, grind =]
theorem mem_skewMatrixSubmodule_iff {ι : Type*} {A : Matrix ι ι ℝ} :
    A ∈ SkewMatrixSubmodule ι ↔ Aᵀ = -A :=
  Iff.rfl

/-- The infinitesimal strain part of any square real matrix belongs to `SymmMatrixSubmodule ι`. -/
theorem infinitesimalStrain_mem_symmMatrix {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix.infinitesimalStrain A ∈ SymmMatrixSubmodule ι :=
  Matrix.isSymm_infinitesimalStrain A

/-- The infinitesimal rotation part of any square real matrix belongs to `SkewMatrixSubmodule ι`. -/
theorem infinitesimalRotation_mem_skewMatrix {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix.infinitesimalRotation A ∈ SkewMatrixSubmodule ι :=
  Matrix.transpose_infinitesimalRotation A

/-- Every matrix in `SymmMatrixSubmodule ι` is Frobenius-orthogonal to every matrix in
`SkewMatrixSubmodule ι`. -/
theorem frobenius_inner_mem_symmMatrix_skewMatrix {ι : Type*} [Fintype ι]
    {S A : Matrix ι ι ℝ} (hS : S ∈ SymmMatrixSubmodule ι) (hA : A ∈ SkewMatrixSubmodule ι) :
    ⟪S, A⟫_ℝ = 0 := by
  rw [mem_symmMatrixSubmodule_iff] at hS
  rw [mem_skewMatrixSubmodule_iff] at hA
  rw [frobenius_real_inner_eq_sum_mul]
  have hneg : ∑ i : ι, ∑ j : ι, S i j * A i j = -(∑ i : ι, ∑ j : ι, S i j * A i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAij : A j i = -A i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
    rw [hS.apply i j, hAij]
    ring
  linarith

private lemma frobenius_inner_infinitesimalStrain_of_isSymm {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (A : Matrix ι ι ℝ) :
    ⟪A, S⟫_ℝ = ⟪Matrix.infinitesimalStrain A, S⟫_ℝ := by
  have h0 : ⟪Matrix.infinitesimalRotation A, S⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact frobenius_inner_mem_symmMatrix_skewMatrix (mem_symmMatrixSubmodule_iff.mpr hS)
      (infinitesimalRotation_mem_skewMatrix A)
  conv_lhs => rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation A]
  rw [inner_add_left, h0, add_zero]

end SymmSkewSubmodules

/-! ### 2. Fourth-Order Major Transpose and Composition Algebra -/

section TensorTranspose

/-- The fourth-order major transpose `(Cᵀ)_{ijkl} = C_{klij}` swapping index pairs. -/
def tensorTranspose {ι : Type*} (C : FourthOrderTensor ι) : FourthOrderTensor ι :=
  fun i j k l ↦ C k l i j

theorem tensorTranspose_def {ι : Type*} (C : FourthOrderTensor ι) :
    tensorTranspose C = fun i j k l ↦ C k l i j := by rfl

@[simp, grind =]
theorem tensorTranspose_apply {ι : Type*} (C : FourthOrderTensor ι) (i j k l : ι) :
    tensorTranspose C i j k l = C k l i j := by rfl

@[simp, grind =]
theorem tensorTranspose_tensorTranspose {ι : Type*} (C : FourthOrderTensor ι) :
    tensorTranspose (tensorTranspose C) = C := by rfl

/-- Major index symmetry is equivalent to invariance under `tensorTranspose`. -/
theorem hasMajorSymm_iff_tensorTranspose_eq {ι : Type*} {C : FourthOrderTensor ι} :
    HasMajorSymm C ↔ tensorTranspose C = C := by
  rw [hasMajorSymm_iff]
  refine ⟨fun h ↦ funext fun i ↦ funext fun j ↦ funext fun k ↦ funext fun l ↦ h i j k l,
    fun h i j k l ↦ ?_⟩
  simpa only [tensorTranspose_apply] using congrFun (congrFun (congrFun (congrFun h i) j) k) l

@[grind =]
theorem hasMinorSymm_tensorTranspose_iff {ι : Type*} {C : FourthOrderTensor ι} :
    HasMinorSymm (tensorTranspose C) ↔ HasMinorSymm C := by
  simp only [hasMinorSymm_iff, tensorTranspose_apply]
  refine ⟨fun h i j k l ↦ ⟨(h k l i j).2, (h k l i j).1⟩,
    fun h i j k l ↦ ⟨(h k l i j).2, (h k l i j).1⟩⟩

@[simp, grind =]
theorem tensorTranspose_zero {ι : Type*} :
    tensorTranspose (0 : FourthOrderTensor ι) = 0 := by rfl

theorem tensorTranspose_add {ι : Type*} (A B : FourthOrderTensor ι) :
    tensorTranspose (A + B) = tensorTranspose A + tensorTranspose B := by rfl

theorem tensorTranspose_sub {ι : Type*} (A B : FourthOrderTensor ι) :
    tensorTranspose (A - B) = tensorTranspose A - tensorTranspose B := by rfl

theorem tensorTranspose_smul {ι : Type*} (c : ℝ) (C : FourthOrderTensor ι) :
    tensorTranspose (c • C) = c • tensorTranspose C := by rfl

@[simp]
theorem tensorTranspose_symmIdentity {ι : Type*} [DecidableEq ι] :
    tensorTranspose (symmIdentity : FourthOrderTensor ι) = symmIdentity :=
  hasMajorSymm_iff_tensorTranspose_eq.mp hasMajorSymm_symmIdentity

/-- Major transpose reverses fourth-order double-contraction composition:
`(A : B)ᵀ = Bᵀ : Aᵀ`. -/
theorem tensorTranspose_tensorComp {ι : Type*} [Fintype ι] (A B : FourthOrderTensor ι) :
    tensorTranspose (tensorComp A B) = tensorComp (tensorTranspose B) (tensorTranspose A) := by
  funext i j k l
  simp only [tensorTranspose_apply, tensorComp_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Associativity of fourth-order double-contraction composition. -/
theorem tensorComp_assoc {ι : Type*} [Fintype ι] (A B C : FourthOrderTensor ι) :
    tensorComp (tensorComp A B) C = tensorComp A (tensorComp B C) := by
  funext i j k l
  simp only [tensorComp_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_comm_2_2_tc fun p q r s ↦ A i j r s * (B r s p q * C p q k l)

/-- Composition of two minor-symmetric fourth-order tensors is minor-symmetric. -/
theorem hasMinorSymm_tensorComp {ι : Type*} [Fintype ι] {A B : FourthOrderTensor ι}
    (hA : HasMinorSymm A) (hB : HasMinorSymm B) : HasMinorSymm (tensorComp A B) := by
  rw [hasMinorSymm_iff]
  intro i j k l
  simp only [tensorComp_apply]
  refine ⟨?_, ?_⟩
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [((hasMinorSymm_iff.mp hA) i j p q).1]
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [((hasMinorSymm_iff.mp hB) p q k l).2]

@[simp, grind =]
theorem applyMatrix_neg_left {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (A : Matrix ι ι ℝ) : applyMatrix (-C) A = -applyMatrix C A := by
  simpa using applyMatrix_smul_left (-1 : ℝ) C A

@[simp, grind =]
theorem applyMatrix_neg_right {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (A : Matrix ι ι ℝ) : applyMatrix C (-A) = -applyMatrix C A := by
  simpa using applyMatrix_smul_right C (-1 : ℝ) A

/-- Frobenius adjoint identity for fourth-order double contraction:
`⟪A, C : B⟫_ℝ = ⟪Cᵀ : A, B⟫_ℝ`. -/
theorem frobenius_inner_applyMatrix_eq_tensorTranspose {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (A B : Matrix ι ι ℝ) :
    ⟪A, applyMatrix C B⟫_ℝ = ⟪applyMatrix (tensorTranspose C) A, B⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, applyMatrix_apply, tensorTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_2_2_tc]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- If `C` has minor symmetry, then `Cᵀ : A` is symmetric for every matrix `A`. -/
theorem applyMatrix_tensorTranspose_isSymm {ι : Type*} [Fintype ι] {C : FourthOrderTensor ι}
    (hC : HasMinorSymm C) (A : Matrix ι ι ℝ) : (applyMatrix (tensorTranspose C) A).IsSymm :=
  isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_tensorTranspose_iff.mpr hC) A

/-- If `C` has minor symmetry, `Cᵀ` depends only on the infinitesimal strain `ε(A)`. -/
theorem applyMatrix_tensorTranspose_infinitesimalStrain {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMinorSymm C) (A : Matrix ι ι ℝ) :
    applyMatrix (tensorTranspose C) (Matrix.infinitesimalStrain A) =
      applyMatrix (tensorTranspose C) A :=
  applyMatrix_infinitesimalStrain_of_hasMinorSymm (hasMinorSymm_tensorTranspose_iff.mpr hC) A

end TensorTranspose

/-! ### 3. Symmetric-Subspace Linear Maps, Invertibility, and Tensor Inversion -/

section SymmBasisHelper

variable {ι : Type*} [DecidableEq ι]

private noncomputable def symmBasisMatrix (k l : ι) : Matrix ι ι ℝ :=
  Matrix.of fun p q ↦ symmIdentity p q k l

private lemma isSymm_symmBasisMatrix (k l : ι) : (symmBasisMatrix k l).IsSymm := by
  ext p q
  simp only [transpose_apply, symmBasisMatrix, Matrix.of_apply]
  exact ((hasMinorSymm_iff.mp hasMinorSymm_symmIdentity) q p k l).1.symm

private lemma symmBasisMatrix_swap (k l : ι) : symmBasisMatrix l k = symmBasisMatrix k l := by
  ext p q
  simp only [symmBasisMatrix, Matrix.of_apply]
  exact ((hasMinorSymm_iff.mp hasMinorSymm_symmIdentity) p q k l).2

private noncomputable def tensorOfSymmLinearMap
    (T : SymmMatrixSubmodule ι →ₗ[ℝ] SymmMatrixSubmodule ι) : FourthOrderTensor ι :=
  fun i j k l ↦ (T ⟨symmBasisMatrix k l, isSymm_symmBasisMatrix k l⟩ : Matrix ι ι ℝ) i j

private lemma hasMinorSymm_tensorOfSymmLinearMap
    (T : SymmMatrixSubmodule ι →ₗ[ℝ] SymmMatrixSubmodule ι) :
    HasMinorSymm (tensorOfSymmLinearMap T) := by
  rw [hasMinorSymm_iff]
  intro i j k l
  refine ⟨?_, ?_⟩
  · exact (T ⟨symmBasisMatrix k l, isSymm_symmBasisMatrix k l⟩).2.apply i j
  · simp only [tensorOfSymmLinearMap, symmBasisMatrix_swap]

end SymmBasisHelper

section SymmLinearAndInv

variable {ι : Type*} [Fintype ι]

/-- Restriction of double contraction `A ↦ C : A` of a minor-symmetric fourth-order tensor `C`
to a linear endomorphism of `SymmMatrixSubmodule ι`. -/
def symmLinearMap (C : FourthOrderTensor ι) (hC : HasMinorSymm C) :
    SymmMatrixSubmodule ι →ₗ[ℝ] SymmMatrixSubmodule ι where
  toFun A := ⟨applyMatrix C A.1, isSymm_applyMatrix_of_hasMinorSymm hC A.1⟩
  map_add' A B := Subtype.ext (applyMatrix_add_right C A.1 B.1)
  map_smul' c A := Subtype.ext (applyMatrix_smul_right C c A.1)

@[simp, grind =]
theorem symmLinearMap_apply (C : FourthOrderTensor ι) (hC : HasMinorSymm C)
    (A : SymmMatrixSubmodule ι) :
    (symmLinearMap C hC A : Matrix ι ι ℝ) = applyMatrix C (A : Matrix ι ι ℝ) := by rfl

/-- `symmLinearMap` sends `symmIdentity` to the identity linear map on `SymmMatrixSubmodule ι`. -/
theorem symmLinearMap_symmIdentity [DecidableEq ι] :
    symmLinearMap (symmIdentity : FourthOrderTensor ι) hasMinorSymm_symmIdentity = LinearMap.id :=
  LinearMap.ext fun A ↦ Subtype.ext (applyMatrix_symmIdentity_of_isSymm A.2)

/-- `symmLinearMap` turns fourth-order tensor composition into linear-map composition. -/
theorem symmLinearMap_tensorComp (A B : FourthOrderTensor ι)
    (hA : HasMinorSymm A) (hB : HasMinorSymm B) :
    symmLinearMap (tensorComp A B) (hasMinorSymm_tensorComp hA hB) =
      (symmLinearMap A hA).comp (symmLinearMap B hB) :=
  LinearMap.ext fun M ↦ Subtype.ext (applyMatrix_tensorComp A B M.1)

section TensorReconstruction

private lemma sum_smul_symmBasisMatrix [DecidableEq ι] (A : SymmMatrixSubmodule ι) :
    (∑ k : ι, ∑ l : ι,
      (A : Matrix ι ι ℝ) k l •
        (⟨symmBasisMatrix k l, isSymm_symmBasisMatrix k l⟩ : SymmMatrixSubmodule ι)) = A := by
  ext i j
  simp only [Submodule.coe_sum, SetLike.val_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symmBasisMatrix, Matrix.of_apply]
  have hact := congrFun (congrFun (applyMatrix_symmIdentity_of_isSymm A.2) i) j
  rw [applyMatrix_apply] at hact
  conv_rhs => rw [← hact]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private lemma applyMatrix_symmBasisMatrix [DecidableEq ι] {C : FourthOrderTensor ι}
    (hC : HasMinorSymm C) (i j k l : ι) : applyMatrix C (symmBasisMatrix k l) i j = C i j k l := by
  have hcomp := congrFun (congrFun (congrFun (congrFun
    (tensorComp_symmIdentity_right_of_hasMinorSymm hC) i) j) k) l
  simpa only [applyMatrix_apply, symmBasisMatrix, Matrix.of_apply, tensorComp_apply] using hcomp

private lemma symmLinearMap_tensorOfSymmLinearMap [DecidableEq ι]
    (T : SymmMatrixSubmodule ι →ₗ[ℝ] SymmMatrixSubmodule ι) :
    symmLinearMap (tensorOfSymmLinearMap T) (hasMinorSymm_tensorOfSymmLinearMap T) = T := by
  ext A i j
  have hA : ∑ k : ι, ∑ l : ι,
      (A : Matrix ι ι ℝ) k l •
        (⟨symmBasisMatrix k l, isSymm_symmBasisMatrix k l⟩ : SymmMatrixSubmodule ι) = A :=
    sum_smul_symmBasisMatrix A
  calc
    (symmLinearMap (tensorOfSymmLinearMap T) (hasMinorSymm_tensorOfSymmLinearMap T) A :
        Matrix ι ι ℝ) i j
        = ∑ k : ι, ∑ l : ι,
            (T ⟨symmBasisMatrix k l, isSymm_symmBasisMatrix k l⟩ : Matrix ι ι ℝ) i j *
              (A : Matrix ι ι ℝ) k l := by
          simp only [symmLinearMap_apply, applyMatrix_apply, tensorOfSymmLinearMap]
    _ = (T (∑ k : ι, ∑ l : ι,
            (A : Matrix ι ι ℝ) k l •
              (⟨symmBasisMatrix k l, isSymm_symmBasisMatrix k l⟩ : SymmMatrixSubmodule ι)) :
          Matrix ι ι ℝ) i j := by
        simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    _ = (T A : Matrix ι ι ℝ) i j := by rw [hA]

private lemma tensorOfSymmLinearMap_symmLinearMap [DecidableEq ι] {C : FourthOrderTensor ι}
    (hC : HasMinorSymm C) :
    tensorOfSymmLinearMap (symmLinearMap C hC) = C := by
  funext i j k l
  exact applyMatrix_symmBasisMatrix hC i j k l

private lemma symmLinearMap_injective {A B : FourthOrderTensor ι}
    (hA : HasMinorSymm A) (hB : HasMinorSymm B)
    (heq : symmLinearMap A hA = symmLinearMap B hB) : A = B := by
  classical
  rw [← tensorOfSymmLinearMap_symmLinearMap hA, ← tensorOfSymmLinearMap_symmLinearMap hB, heq]

end TensorReconstruction

section Invertibility

variable [DecidableEq ι]

/-- Predicate asserting that a minor-symmetric fourth-order tensor `C` admits a minor-symmetric
two-sided inverse under double-contraction composition `tensorComp` with identity `symmIdentity`. -/
def IsSymmInvertible (C : FourthOrderTensor ι) : Prop :=
  HasMinorSymm C ∧
    ∃ Cinv : FourthOrderTensor ι,
      HasMinorSymm Cinv ∧ tensorComp C Cinv = symmIdentity ∧ tensorComp Cinv C = symmIdentity

theorem isSymmInvertible_def (C : FourthOrderTensor ι) :
    IsSymmInvertible C =
      (HasMinorSymm C ∧
        ∃ Cinv : FourthOrderTensor ι,
          HasMinorSymm Cinv ∧ tensorComp C Cinv = symmIdentity ∧
            tensorComp Cinv C = symmIdentity) := by rfl

theorem isSymmInvertible_iff {C : FourthOrderTensor ι} :
    IsSymmInvertible C ↔
      HasMinorSymm C ∧
        ∃ Cinv : FourthOrderTensor ι,
          HasMinorSymm Cinv ∧ tensorComp C Cinv = symmIdentity ∧
            tensorComp Cinv C = symmIdentity := Iff.rfl

/-- Every symmetrically invertible fourth-order tensor has minor symmetry. -/
theorem IsSymmInvertible.hasMinorSymm {C : FourthOrderTensor ι} (hC : IsSymmInvertible C) :
    HasMinorSymm C := hC.1

/-- The symmetric fourth-order identity tensor `symmIdentity` is symmetrically invertible. -/
theorem isSymmInvertible_symmIdentity :
    IsSymmInvertible (symmIdentity : FourthOrderTensor ι) :=
  ⟨hasMinorSymm_symmIdentity, symmIdentity, hasMinorSymm_symmIdentity,
    tensorComp_symmIdentity_self, tensorComp_symmIdentity_self⟩

/-- A minor-symmetric fourth-order tensor is symmetrically invertible iff its restriction
`symmLinearMap C hC` to `SymmMatrixSubmodule ι` is bijective. -/
theorem isSymmInvertible_iff_bijective {C : FourthOrderTensor ι} (hC : HasMinorSymm C) :
    IsSymmInvertible C ↔ Function.Bijective (symmLinearMap C hC) := by
  refine ⟨fun hinv ↦ ?_, fun hbij ↦ ?_⟩
  · rcases hinv with ⟨_, Cinv, hCinv, hR, hL⟩
    have hcompR : (symmLinearMap C hC).comp (symmLinearMap Cinv hCinv) = LinearMap.id := by
      rw [← symmLinearMap_tensorComp C Cinv hC hCinv]
      simpa only [hR] using symmLinearMap_symmIdentity
    have hcompL : (symmLinearMap Cinv hCinv).comp (symmLinearMap C hC) = LinearMap.id := by
      rw [← symmLinearMap_tensorComp Cinv C hCinv hC]
      simpa only [hL] using symmLinearMap_symmIdentity
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg (symmLinearMap Cinv hCinv) hxy
      simpa only [← LinearMap.comp_apply, hcompL, LinearMap.id_apply] using this
    · intro y
      refine ⟨symmLinearMap Cinv hCinv y, ?_⟩
      simp only [← LinearMap.comp_apply, hcompR, LinearMap.id_apply]
  · let e : SymmMatrixSubmodule ι ≃ₗ[ℝ] SymmMatrixSubmodule ι :=
      LinearEquiv.ofBijective (symmLinearMap C hC) hbij
    let Cinv := tensorOfSymmLinearMap e.symm.toLinearMap
    have hCinv : HasMinorSymm Cinv := hasMinorSymm_tensorOfSymmLinearMap e.symm.toLinearMap
    have hmap : symmLinearMap Cinv hCinv = e.symm.toLinearMap :=
      symmLinearMap_tensorOfSymmLinearMap e.symm.toLinearMap
    refine ⟨hC, Cinv, hCinv, ?_, ?_⟩
    · refine symmLinearMap_injective (hasMinorSymm_tensorComp hC hCinv)
        hasMinorSymm_symmIdentity ?_
      rw [symmLinearMap_tensorComp C Cinv hC hCinv, hmap, symmLinearMap_symmIdentity]
      refine LinearMap.ext fun A ↦ Subtype.ext ?_
      exact congrArg (fun M : SymmMatrixSubmodule ι ↦ (M : Matrix ι ι ℝ)) (e.apply_symm_apply A)
    · refine symmLinearMap_injective (hasMinorSymm_tensorComp hCinv hC)
        hasMinorSymm_symmIdentity ?_
      rw [symmLinearMap_tensorComp Cinv C hCinv hC, hmap, symmLinearMap_symmIdentity]
      refine LinearMap.ext fun A ↦ Subtype.ext ?_
      exact congrArg (fun M : SymmMatrixSubmodule ι ↦ (M : Matrix ι ι ℝ)) (e.symm_apply_apply A)

/-- A minor-symmetric fourth-order tensor on a finite index type is symmetrically invertible iff
its restriction `symmLinearMap C hC` to `SymmMatrixSubmodule ι` is injective. -/
theorem isSymmInvertible_iff_injective {C : FourthOrderTensor ι} (hC : HasMinorSymm C) :
    IsSymmInvertible C ↔ Function.Injective (symmLinearMap C hC) := by
  rw [isSymmInvertible_iff_bijective hC]
  exact ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- Canonical symmetric compliance inverse of a fourth-order tensor `C` (totalized to `0` when
`C` is not symmetrically invertible). -/
noncomputable def tensorInv (C : FourthOrderTensor ι) : FourthOrderTensor ι := by
  classical
  exact if h : IsSymmInvertible C then Classical.choose (isSymmInvertible_iff.mp h).2 else 0

theorem tensorInv_def (C : FourthOrderTensor ι) :
    tensorInv C = by
      classical
      exact if h : IsSymmInvertible C then
        Classical.choose (isSymmInvertible_iff.mp h).2 else 0 := by rfl

/-- `tensorInv C` always satisfies minor symmetries (including at the `0` fallback). -/
theorem hasMinorSymm_tensorInv (C : FourthOrderTensor ι) : HasMinorSymm (tensorInv C) := by
  classical
  by_cases h : IsSymmInvertible C
  · rw [tensorInv_def, dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec (isSymmInvertible_iff.mp h).2).1
  · rw [tensorInv_def, dite_eq_right_of_eq_false (eq_false h), hasMinorSymm_iff]
    intro i j k l
    exact ⟨rfl, rfl⟩

/-- Right inverse identity `C : tensorInv C = symmIdentity` for symmetrically invertible `C`. -/
theorem tensorComp_tensorInv {C : FourthOrderTensor ι} (hC : IsSymmInvertible C) :
    tensorComp C (tensorInv C) = symmIdentity := by
  classical
  rw [tensorInv_def, dite_eq_left_of_eq_true (eq_true hC)]
  exact (Classical.choose_spec (isSymmInvertible_iff.mp hC).2).2.1

/-- Left inverse identity `tensorInv C : C = symmIdentity` for symmetrically invertible `C`. -/
theorem tensorComp_tensorInv_left {C : FourthOrderTensor ι} (hC : IsSymmInvertible C) :
    tensorComp (tensorInv C) C = symmIdentity := by
  classical
  rw [tensorInv_def, dite_eq_left_of_eq_true (eq_true hC)]
  exact (Classical.choose_spec (isSymmInvertible_iff.mp hC).2).2.2

/-- Applying `tensorInv C` after `C` projects any matrix onto its infinitesimal strain `ε(A)`. -/
theorem applyMatrix_tensorInv_applyMatrix {C : FourthOrderTensor ι} (hC : IsSymmInvertible C)
    (A : Matrix ι ι ℝ) :
    applyMatrix (tensorInv C) (applyMatrix C A) = Matrix.infinitesimalStrain A := by
  rw [← applyMatrix_tensorComp, tensorComp_tensorInv_left hC, applyMatrix_symmIdentity]

/-- Applying `tensorInv C` after `C` recovers any symmetric matrix `E`. -/
theorem applyMatrix_tensorInv_applyMatrix_of_isSymm {C : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) {E : Matrix ι ι ℝ} (hE : E.IsSymm) :
    applyMatrix (tensorInv C) (applyMatrix C E) = E := by
  rw [applyMatrix_tensorInv_applyMatrix hC, Matrix.infinitesimalStrain_eq_self_of_isSymm hE]

/-- Applying `C` after `tensorInv C` projects any matrix onto its infinitesimal strain `ε(A)`. -/
theorem applyMatrix_applyMatrix_tensorInv {C : FourthOrderTensor ι} (hC : IsSymmInvertible C)
    (A : Matrix ι ι ℝ) :
    applyMatrix C (applyMatrix (tensorInv C) A) = Matrix.infinitesimalStrain A := by
  rw [← applyMatrix_tensorComp, tensorComp_tensorInv hC, applyMatrix_symmIdentity]

/-- Applying `C` after `tensorInv C` recovers any symmetric matrix `S`. -/
theorem applyMatrix_applyMatrix_tensorInv_of_isSymm {C : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    applyMatrix C (applyMatrix (tensorInv C) S) = S := by
  rw [applyMatrix_applyMatrix_tensorInv hC, Matrix.infinitesimalStrain_eq_self_of_isSymm hS]

/-- Uniqueness of a minor-symmetric right inverse to a symmetrically invertible tensor. -/
theorem tensorInv_unique_right {C B : FourthOrderTensor ι} (hC : IsSymmInvertible C)
    (hB : HasMinorSymm B) (hCB : tensorComp C B = symmIdentity) : tensorInv C = B := by
  calc
    tensorInv C = tensorComp (tensorInv C) symmIdentity :=
      (tensorComp_symmIdentity_right_of_hasMinorSymm (hasMinorSymm_tensorInv C)).symm
    _ = tensorComp (tensorInv C) (tensorComp C B) := by rw [hCB]
    _ = tensorComp (tensorComp (tensorInv C) C) B := (tensorComp_assoc _ _ _).symm
    _ = tensorComp symmIdentity B := by rw [tensorComp_tensorInv_left hC]
    _ = B := tensorComp_symmIdentity_left_of_hasMinorSymm hB

/-- Uniqueness of a minor-symmetric left inverse to a symmetrically invertible tensor. -/
theorem tensorInv_unique_left {C B : FourthOrderTensor ι} (hC : IsSymmInvertible C)
    (hB : HasMinorSymm B) (hBC : tensorComp B C = symmIdentity) : tensorInv C = B := by
  calc
    tensorInv C = tensorComp symmIdentity (tensorInv C) :=
      (tensorComp_symmIdentity_left_of_hasMinorSymm (hasMinorSymm_tensorInv C)).symm
    _ = tensorComp (tensorComp B C) (tensorInv C) := by rw [hBC]
    _ = tensorComp B (tensorComp C (tensorInv C)) := tensorComp_assoc _ _ _
    _ = tensorComp B symmIdentity := by rw [tensorComp_tensorInv hC]
    _ = B := tensorComp_symmIdentity_right_of_hasMinorSymm hB

/-- Uniqueness of the two-sided minor-symmetric inverse of a minor-symmetric tensor. -/
theorem tensorInv_unique {C B : FourthOrderTensor ι} (hC : HasMinorSymm C) (hB : HasMinorSymm B)
    (hCB : tensorComp C B = symmIdentity) (hBC : tensorComp B C = symmIdentity) :
    tensorInv C = B :=
  tensorInv_unique_right ⟨hC, B, hB, hCB, hBC⟩ hB hCB

/-- The inverse `tensorInv C` of a symmetrically invertible tensor is symmetrically invertible. -/
theorem isSymmInvertible_tensorInv {C : FourthOrderTensor ι} (hC : IsSymmInvertible C) :
    IsSymmInvertible (tensorInv C) :=
  ⟨hasMinorSymm_tensorInv C, C, hC.hasMinorSymm, tensorComp_tensorInv_left hC,
    tensorComp_tensorInv hC⟩

/-- Symmetric tensor inversion is an involution on symmetrically invertible tensors. -/
theorem tensorInv_tensorInv {C : FourthOrderTensor ι} (hC : IsSymmInvertible C) :
    tensorInv (tensorInv C) = C :=
  tensorInv_unique (hasMinorSymm_tensorInv C) hC.hasMinorSymm
    (tensorComp_tensorInv_left hC) (tensorComp_tensorInv hC)

/-- Major transposition preserves symmetric invertibility. -/
theorem isSymmInvertible_tensorTranspose {C : FourthOrderTensor ι} (hC : IsSymmInvertible C) :
    IsSymmInvertible (tensorTranspose C) := by
  refine ⟨hasMinorSymm_tensorTranspose_iff.mpr hC.hasMinorSymm, tensorTranspose (tensorInv C),
    hasMinorSymm_tensorTranspose_iff.mpr (hasMinorSymm_tensorInv C), ?_, ?_⟩
  · rw [← tensorTranspose_tensorComp, tensorComp_tensorInv_left hC, tensorTranspose_symmIdentity]
  · rw [← tensorTranspose_tensorComp, tensorComp_tensorInv hC, tensorTranspose_symmIdentity]

/-- Symmetric tensor inversion commutes unconditionally with major transposition. -/
theorem tensorInv_tensorTranspose (C : FourthOrderTensor ι) :
    tensorInv (tensorTranspose C) = tensorTranspose (tensorInv C) := by
  classical
  by_cases hC : IsSymmInvertible C
  · refine tensorInv_unique (hasMinorSymm_tensorTranspose_iff.mpr hC.hasMinorSymm)
      (hasMinorSymm_tensorTranspose_iff.mpr (hasMinorSymm_tensorInv C)) ?_ ?_
    · rw [← tensorTranspose_tensorComp, tensorComp_tensorInv_left hC, tensorTranspose_symmIdentity]
    · rw [← tensorTranspose_tensorComp, tensorComp_tensorInv hC, tensorTranspose_symmIdentity]
  · have hCt : ¬ IsSymmInvertible (tensorTranspose C) := fun ht ↦ hC <| by
      simpa only [tensorTranspose_tensorTranspose] using isSymmInvertible_tensorTranspose ht
    rw [tensorInv_def, dite_eq_right_of_eq_false (eq_false hCt), tensorInv_def,
      dite_eq_right_of_eq_false (eq_false hC), tensorTranspose_zero]

/-- Double-contraction composition preserves symmetric invertibility. -/
theorem isSymmInvertible_tensorComp {A B : FourthOrderTensor ι}
    (hA : IsSymmInvertible A) (hB : IsSymmInvertible B) :
    IsSymmInvertible (tensorComp A B) := by
  refine ⟨hasMinorSymm_tensorComp hA.hasMinorSymm hB.hasMinorSymm,
    tensorComp (tensorInv B) (tensorInv A),
    hasMinorSymm_tensorComp (hasMinorSymm_tensorInv B) (hasMinorSymm_tensorInv A), ?_, ?_⟩
  · calc
      tensorComp (tensorComp A B) (tensorComp (tensorInv B) (tensorInv A))
          = tensorComp A (tensorComp (tensorComp B (tensorInv B)) (tensorInv A)) := by
            rw [tensorComp_assoc, ← tensorComp_assoc B (tensorInv B) (tensorInv A)]
      _ = tensorComp A (tensorComp symmIdentity (tensorInv A)) := by rw [tensorComp_tensorInv hB]
      _ = tensorComp A (tensorInv A) := by
            rw [tensorComp_symmIdentity_left_of_hasMinorSymm (hasMinorSymm_tensorInv A)]
      _ = symmIdentity := tensorComp_tensorInv hA
  · calc
      tensorComp (tensorComp (tensorInv B) (tensorInv A)) (tensorComp A B)
          = tensorComp (tensorInv B) (tensorComp (tensorComp (tensorInv A) A) B) := by
            rw [tensorComp_assoc, ← tensorComp_assoc (tensorInv A) A B]
      _ = tensorComp (tensorInv B) (tensorComp symmIdentity B) := by
            rw [tensorComp_tensorInv_left hA]
      _ = tensorComp (tensorInv B) B := by
            rw [tensorComp_symmIdentity_left_of_hasMinorSymm hB.hasMinorSymm]
      _ = symmIdentity := tensorComp_tensorInv_left hB

/-- Inverse of a composition of symmetrically invertible tensors reverses order:
`(A : B)⁻¹ = B⁻¹ : A⁻¹`. -/
theorem tensorInv_tensorComp {A B : FourthOrderTensor ι}
    (hA : IsSymmInvertible A) (hB : IsSymmInvertible B) :
    tensorInv (tensorComp A B) = tensorComp (tensorInv B) (tensorInv A) := by
  refine tensorInv_unique (hasMinorSymm_tensorComp hA.hasMinorSymm hB.hasMinorSymm)
    (hasMinorSymm_tensorComp (hasMinorSymm_tensorInv B) (hasMinorSymm_tensorInv A)) ?_ ?_
  · rw [tensorComp_assoc, ← tensorComp_assoc B (tensorInv B) (tensorInv A),
      tensorComp_tensorInv hB, tensorComp_symmIdentity_left_of_hasMinorSymm
        (hasMinorSymm_tensorInv A),
      tensorComp_tensorInv hA]
  · rw [tensorComp_assoc, ← tensorComp_assoc (tensorInv A) A B, tensorComp_tensorInv_left hA,
      tensorComp_symmIdentity_left_of_hasMinorSymm hB.hasMinorSymm,
      tensorComp_tensorInv_left hB]

/-- Major symmetry is preserved by `tensorInv`. -/
theorem hasMajorSymm_tensorInv {C : FourthOrderTensor ι} (hMaj : HasMajorSymm C) :
    HasMajorSymm (tensorInv C) := by
  rw [hasMajorSymm_iff_tensorTranspose_eq, ← tensorInv_tensorTranspose,
    hasMajorSymm_iff_tensorTranspose_eq.mp hMaj]

/-- An isotropic tensor `a • J + b • K` with `a ≠ 0` and `b ≠ 0` on a nonempty finite index
set is symmetrically invertible. -/
theorem isSymmInvertible_isotropicTensor [Nonempty ι] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSymmInvertible (isotropicTensor a b : FourthOrderTensor ι) :=
  ⟨hasMinorSymm_isotropicTensor a b, isotropicTensor a⁻¹ b⁻¹, hasMinorSymm_isotropicTensor a⁻¹ b⁻¹,
    tensorComp_isotropicTensor_inv ha hb, by
      simpa only [inv_inv] using
        tensorComp_isotropicTensor_inv (ι := ι) (inv_ne_zero ha) (inv_ne_zero hb)⟩

/-- Compliance inverse of an isotropic tensor: `(a • J + b • K)⁻¹ = a⁻¹ • J + b⁻¹ • K` for
`a ≠ 0` and `b ≠ 0` on a nonempty finite index set. -/
theorem tensorInv_isotropicTensor [Nonempty ι] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tensorInv (isotropicTensor a b : FourthOrderTensor ι) = isotropicTensor a⁻¹ b⁻¹ :=
  tensorInv_unique (hasMinorSymm_isotropicTensor a b) (hasMinorSymm_isotropicTensor a⁻¹ b⁻¹)
    (tensorComp_isotropicTensor_inv ha hb) (by
      simpa only [inv_inv] using
        tensorComp_isotropicTensor_inv (ι := ι) (inv_ne_zero ha) (inv_ne_zero hb))

/-- An isotropic elasticity tensor `isotropicElasticity κ μ` with `κ ≠ 0` and `μ ≠ 0` on a
nonempty finite index set is symmetrically invertible. -/
theorem isSymmInvertible_isotropicElasticity [Nonempty ι] {κ μ : ℝ}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
    IsSymmInvertible (isotropicElasticity κ μ : FourthOrderTensor ι) := by
  rw [isotropicElasticity_def]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact isSymmInvertible_isotropicTensor (mul_ne_zero hd hκ) (mul_ne_zero two_ne_zero hμ)

/-- Compliance inverse of `isotropicElasticity κ μ` for `κ ≠ 0` and `μ ≠ 0` on a nonempty
finite index set. -/
theorem tensorInv_isotropicElasticity [Nonempty ι] {κ μ : ℝ} (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
    tensorInv (isotropicElasticity κ μ : FourthOrderTensor ι) =
      isotropicTensor ((Fintype.card ι : ℝ) * κ)⁻¹ (2 * μ)⁻¹ := by
  rw [isotropicElasticity_def]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact tensorInv_isotropicTensor (mul_ne_zero hd hκ) (mul_ne_zero two_ne_zero hμ)

/-- Conjugation `Cᵀ : S : C` of symmetrically invertible tensors is symmetrically invertible. -/
theorem isSymmInvertible_conj {C S : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) (hS : IsSymmInvertible S) :
    IsSymmInvertible (tensorComp (tensorTranspose C) (tensorComp S C)) :=
  isSymmInvertible_tensorComp (isSymmInvertible_tensorTranspose hC)
    (isSymmInvertible_tensorComp hS hC)

/-- Inverse of the conjugation `(Cᵀ : S : C)⁻¹ = C⁻¹ : S⁻¹ : (Cᵀ)⁻¹`. -/
theorem tensorInv_conj {C S : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) (hS : IsSymmInvertible S) :
    tensorInv (tensorComp (tensorTranspose C) (tensorComp S C)) =
      tensorComp (tensorInv C) (tensorComp (tensorInv S) (tensorInv (tensorTranspose C))) := by
  rw [tensorInv_tensorComp (isSymmInvertible_tensorTranspose hC)
      (isSymmInvertible_tensorComp hS hC),
    tensorInv_tensorComp hS hC, tensorComp_assoc]

/-- Left-right cancellation `C : (Cᵀ : S : C)⁻¹ : Cᵀ = S⁻¹` for symmetrically invertible
`C` and `S`. -/
theorem tensorComp_left_tensorInv_conj_transpose {C S : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) (hS : IsSymmInvertible S) :
    tensorComp C
        (tensorComp (tensorInv (tensorComp (tensorTranspose C) (tensorComp S C)))
          (tensorTranspose C)) =
      tensorInv S := by
  rw [tensorInv_conj hC hS, tensorComp_assoc, tensorComp_assoc,
    tensorComp_tensorInv_left (isSymmInvertible_tensorTranspose hC),
    tensorComp_symmIdentity_right_of_hasMinorSymm (hasMinorSymm_tensorInv S),
    ← tensorComp_assoc, tensorComp_tensorInv hC,
    tensorComp_symmIdentity_left_of_hasMinorSymm (hasMinorSymm_tensorInv S)]

/-- Left cancellation `C : (Cᵀ : S : C)⁻¹ = S⁻¹ : (Cᵀ)⁻¹` for symmetrically invertible
`C` and `S`. -/
theorem tensorComp_left_tensorInv_conj {C S : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) (hS : IsSymmInvertible S) :
    tensorComp C (tensorInv (tensorComp (tensorTranspose C) (tensorComp S C))) =
      tensorComp (tensorInv S) (tensorInv (tensorTranspose C)) := by
  rw [tensorInv_conj hC hS, ← tensorComp_assoc, tensorComp_tensorInv hC,
    tensorComp_symmIdentity_left_of_hasMinorSymm
      (hasMinorSymm_tensorComp (hasMinorSymm_tensorInv S)
        (hasMinorSymm_tensorInv (tensorTranspose C)))]

/-- Right cancellation `(Cᵀ : S : C)⁻¹ : Cᵀ = C⁻¹ : S⁻¹` for symmetrically invertible
`C` and `S`. -/
theorem tensorComp_tensorInv_conj_transpose {C S : FourthOrderTensor ι}
    (hC : IsSymmInvertible C) (hS : IsSymmInvertible S) :
    tensorComp (tensorInv (tensorComp (tensorTranspose C) (tensorComp S C)))
        (tensorTranspose C) =
      tensorComp (tensorInv C) (tensorInv S) := by
  rw [tensorInv_conj hC hS, tensorComp_assoc, tensorComp_assoc,
    tensorComp_tensorInv_left (isSymmInvertible_tensorTranspose hC),
    tensorComp_symmIdentity_right_of_hasMinorSymm (hasMinorSymm_tensorInv S)]

end Invertibility

end SymmLinearAndInv

/-! ### 4. Symmetric Positive Definiteness (`IsSymmPosDef`) and Coercivity -/

section SymmPosDef

variable {ι : Type*} [Fintype ι]

/-- Positive-definiteness of a minor-symmetric fourth-order tensor `C` on nonzero symmetric
second-order tensors: `HasMinorSymm C` and `0 < ⟪E, C : E⟫_ℝ` for all nonzero symmetric `E`. -/
def IsSymmPosDef (C : FourthOrderTensor ι) : Prop :=
  HasMinorSymm C ∧ ∀ E : Matrix ι ι ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪E, applyMatrix C E⟫_ℝ

theorem isSymmPosDef_def (C : FourthOrderTensor ι) :
    IsSymmPosDef C =
      (HasMinorSymm C ∧ ∀ E : Matrix ι ι ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪E, applyMatrix C E⟫_ℝ) := by
  rfl

@[simp, grind =]
theorem isSymmPosDef_iff {C : FourthOrderTensor ι} :
    IsSymmPosDef C ↔
      HasMinorSymm C ∧ ∀ E : Matrix ι ι ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪E, applyMatrix C E⟫_ℝ :=
  Iff.rfl

/-- Every symmetrically positive-definite fourth-order tensor satisfies minor symmetry. -/
theorem IsSymmPosDef.hasMinorSymm {C : FourthOrderTensor ι} (hC : IsSymmPosDef C) :
    HasMinorSymm C := hC.1

/-- Nonnegativity of the quadratic form `⟪E, C : E⟫_ℝ` on arbitrary (not necessarily symmetric)
matrices for `IsSymmPosDef C`. -/
theorem IsSymmPosDef.nonneg {C : FourthOrderTensor ι} (hC : IsSymmPosDef C) (E : Matrix ι ι ℝ) :
    0 ≤ ⟪E, applyMatrix C E⟫_ℝ := by
  have heq : ⟪E, applyMatrix C E⟫_ℝ =
      ⟪Matrix.infinitesimalStrain E, applyMatrix C (Matrix.infinitesimalStrain E)⟫_ℝ := by
    rw [frobenius_inner_infinitesimalStrain_of_isSymm (isSymm_applyMatrix_of_hasMinorSymm hC.1 E),
      applyMatrix_infinitesimalStrain_of_hasMinorSymm hC.1]
  rw [heq]
  by_cases h0 : Matrix.infinitesimalStrain E = 0
  · simp [h0]
  · exact (hC.2 _ (Matrix.isSymm_infinitesimalStrain E) h0).le

/-- Kernel characterization on symmetric matrices: `⟪E, C : E⟫_ℝ = 0 ↔ E = 0`. -/
theorem IsSymmPosDef.eq_zero_iff_symm {C : FourthOrderTensor ι} (hC : IsSymmPosDef C)
    {E : Matrix ι ι ℝ} (hE : E.IsSymm) : ⟪E, applyMatrix C E⟫_ℝ = 0 ↔ E = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  by_contra hne
  exact (ne_of_gt (hC.2 E hE hne)) h0

/-- Kernel characterization on arbitrary matrices: `⟪E, C : E⟫_ℝ = 0 ↔ ε(E) = 0`. -/
theorem IsSymmPosDef.eq_zero_iff {C : FourthOrderTensor ι} (hC : IsSymmPosDef C)
    (E : Matrix ι ι ℝ) : ⟪E, applyMatrix C E⟫_ℝ = 0 ↔ Matrix.infinitesimalStrain E = 0 := by
  have heq : ⟪E, applyMatrix C E⟫_ℝ =
      ⟪Matrix.infinitesimalStrain E, applyMatrix C (Matrix.infinitesimalStrain E)⟫_ℝ := by
    rw [frobenius_inner_infinitesimalStrain_of_isSymm (isSymm_applyMatrix_of_hasMinorSymm hC.1 E),
      applyMatrix_infinitesimalStrain_of_hasMinorSymm hC.1]
  rw [heq]
  exact hC.eq_zero_iff_symm (Matrix.isSymm_infinitesimalStrain E)

/-- Quantitative Frobenius coercivity on `SymmMatrixSubmodule ι` via compactness of the
symmetric unit sphere: `∃ c > 0, ∀ E, E.IsSymm → c * ‖E‖ ^ 2 ≤ ⟪E, C : E⟫_ℝ`. -/
theorem IsSymmPosDef.exists_pos_coercive {C : FourthOrderTensor ι} (hC : IsSymmPosDef C) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : Matrix ι ι ℝ, E.IsSymm → c * ‖E‖ ^ 2 ≤ ⟪E, applyMatrix C E⟫_ℝ := by
  rcases subsingleton_or_nontrivial (SymmMatrixSubmodule ι) with hsub | hnt
  · refine ⟨1, one_pos, fun E hE ↦ ?_⟩
    have hE0 : E = 0 := congrArg Subtype.val (Subsingleton.elim (⟨E, hE⟩ : SymmMatrixSubmodule ι) 0)
    subst hE0
    simp
  · let S : Set (SymmMatrixSubmodule ι) := Metric.sphere (0 : SymmMatrixSubmodule ι) 1
    have hcomp : IsCompact S := isCompact_sphere (0 : SymmMatrixSubmodule ι) 1
    have hne : S.Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : SymmMatrixSubmodule ι)
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx]
    let q : SymmMatrixSubmodule ι → ℝ :=
      fun E ↦ ⟪(E : Matrix ι ι ℝ), applyMatrix C (E : Matrix ι ι ℝ)⟫_ℝ
    have hq_cont : Continuous q := by
      have hformula : q = fun E : SymmMatrixSubmodule ι ↦
          ∑ i : ι, ∑ j : ι, (E : Matrix ι ι ℝ) i j *
            ∑ k : ι, ∑ l : ι, C i j k l * (E : Matrix ι ι ℝ) k l := by
        funext E
        dsimp [q]
        rw [frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [applyMatrix_apply]
      rw [hformula]
      have hentry : ∀ i j : ι, Continuous fun E : SymmMatrixSubmodule ι ↦ (E : Matrix ι ι ℝ) i j :=
        fun i j ↦ (continuous_apply_apply i j).comp continuous_subtype_val
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (hentry i j).mul (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
          continuous_const.mul (hentry k l))
    obtain ⟨E₀, hE₀S, hmin⟩ := hcomp.exists_isMinOn hne hq_cont.continuousOn
    have hE₀_norm : ‖E₀‖ = 1 := by
      simpa only [S, Metric.mem_sphere, dist_zero_right] using hE₀S
    have hE₀_ne : (E₀ : Matrix ι ι ℝ) ≠ 0 := fun h0 ↦ one_ne_zero <| by
      rw [← hE₀_norm]
      exact norm_eq_zero.mpr (Subtype.ext h0)
    have hc_pos : 0 < q E₀ := hC.2 E₀.1 E₀.2 hE₀_ne
    refine ⟨q E₀, hc_pos, fun E hE ↦ ?_⟩
    by_cases hE0 : E = 0
    · subst hE0
      simp
    · have hn : ‖E‖ ≠ 0 := norm_ne_zero_iff.mpr hE0
      let u : SymmMatrixSubmodule ι := ‖E‖⁻¹ • ⟨E, hE⟩
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u]
        change ‖‖E‖⁻¹ • E‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg E)),
          inv_mul_cancel₀ hn]
      have hle : q E₀ ≤ q u := hmin huS
      have hqu : q u = (‖E‖ ^ 2)⁻¹ * ⟪E, applyMatrix C E⟫_ℝ := by
        simp only [q, u, SetLike.val_smul, applyMatrix_smul_right,
          frobenius_inner_smul_left_real, frobenius_inner_smul_right_real]
        ring
      rw [hqu] at hle
      have hn2 : 0 < ‖E‖ ^ 2 := sq_pos_of_ne_zero hn
      calc
        q E₀ * ‖E‖ ^ 2 ≤ ((‖E‖ ^ 2)⁻¹ * ⟪E, applyMatrix C E⟫_ℝ) * ‖E‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle hn2.le
        _ = ⟪E, applyMatrix C E⟫_ℝ := by
          rw [mul_assoc, mul_comm ⟪E, applyMatrix C E⟫_ℝ, ← mul_assoc,
            inv_mul_cancel₀ hn2.ne', one_mul]

/-- Every symmetrically positive-definite fourth-order tensor is symmetrically invertible. -/
theorem IsSymmPosDef.isSymmInvertible [DecidableEq ι] {C : FourthOrderTensor ι}
    (hC : IsSymmPosDef C) : IsSymmInvertible C := by
  refine (isSymmInvertible_iff_injective hC.hasMinorSymm).mpr fun A B hAB ↦ ?_
  have hsub : symmLinearMap C hC.hasMinorSymm (A - B) = 0 := by rw [map_sub, hAB, sub_self]
  have h0 : ⟪(A - B : Matrix ι ι ℝ), applyMatrix C (A - B : Matrix ι ι ℝ)⟫_ℝ = 0 := by
    have hmat : applyMatrix C (A - B : Matrix ι ι ℝ) = 0 :=
      congrArg Subtype.val hsub
    rw [hmat, inner_zero_right]
  have hAB0 : (A - B : Matrix ι ι ℝ) = 0 := (hC.eq_zero_iff_symm (A - B).2).mp h0
  exact sub_eq_zero.mp (Subtype.ext hAB0)

/-- Major transposition preserves `IsSymmPosDef`. -/
theorem IsSymmPosDef.tensorTranspose {C : FourthOrderTensor ι} (hC : IsSymmPosDef C) :
    IsSymmPosDef (Elasticity.tensorTranspose C) := by
  refine ⟨hasMinorSymm_tensorTranspose_iff.mpr hC.hasMinorSymm, fun E hE hE0 ↦ ?_⟩
  rw [frobenius_inner_applyMatrix_eq_tensorTranspose, tensorTranspose_tensorTranspose,
    real_inner_comm]
  exact hC.2 E hE hE0

/-- Symmetric tensor inversion preserves `IsSymmPosDef`. -/
theorem IsSymmPosDef.tensorInv [DecidableEq ι] {C : FourthOrderTensor ι} (hC : IsSymmPosDef C) :
    IsSymmPosDef (Elasticity.tensorInv C) := by
  have hInv := hC.isSymmInvertible
  refine ⟨hasMinorSymm_tensorInv C, fun S hS hS0 ↦ ?_⟩
  let E := applyMatrix (Elasticity.tensorInv C) S
  have hE : E.IsSymm := isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_tensorInv C) S
  have hCE : applyMatrix C E = S := applyMatrix_applyMatrix_tensorInv_of_isSymm hInv hS
  have hE0 : E ≠ 0 := fun h0 ↦ hS0 <| by
    rw [← hCE, h0, applyMatrix_zero_right]
  have heq : ⟪S, applyMatrix (Elasticity.tensorInv C) S⟫_ℝ = ⟪E, applyMatrix C E⟫_ℝ := by
    change ⟪S, E⟫_ℝ = ⟪E, applyMatrix C E⟫_ℝ
    rw [← hCE, real_inner_comm]
  rw [heq]
  exact hC.2 E hE hE0

/-- Congruence `Cᵀ : S : C` preserves `IsSymmPosDef` whenever `S` is symmetrically positive
definite and `C` is symmetrically invertible. -/
theorem IsSymmPosDef.conj [DecidableEq ι] {S C : FourthOrderTensor ι}
    (hS : IsSymmPosDef S) (hC : IsSymmInvertible C) :
    IsSymmPosDef (tensorComp (Elasticity.tensorTranspose C) (tensorComp S C)) := by
  refine ⟨hasMinorSymm_tensorComp (hasMinorSymm_tensorTranspose_iff.mpr hC.hasMinorSymm)
    (hasMinorSymm_tensorComp hS.hasMinorSymm hC.hasMinorSymm), fun E hE hE0 ↦ ?_⟩
  let F := applyMatrix C E
  have hF : F.IsSymm := isSymm_applyMatrix_of_hasMinorSymm hC.hasMinorSymm E
  have hF0 : F ≠ 0 := fun h0 ↦ hE0 <| by
    have hback := applyMatrix_tensorInv_applyMatrix_of_isSymm hC hE
    change applyMatrix (Elasticity.tensorInv C) F = E at hback
    rw [← hback, h0, applyMatrix_zero_right]
  rw [applyMatrix_tensorComp, applyMatrix_tensorComp,
    frobenius_inner_applyMatrix_eq_tensorTranspose (Elasticity.tensorTranspose C) E
      (applyMatrix S (applyMatrix C E)),
    tensorTranspose_tensorTranspose]
  exact hS.2 F hF hF0

/-- On a nonempty finite index set, the isotropic fourth-order tensor `isotropicTensor a b`
is symmetrically positive definite whenever `0 < a` and `0 < b`. -/
theorem isSymmPosDef_isotropicTensor [DecidableEq ι] [Nonempty ι] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IsSymmPosDef (isotropicTensor a b : FourthOrderTensor ι) := by
  refine ⟨hasMinorSymm_isotropicTensor a b, fun E hE hE0 ↦ ?_⟩
  have hdpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [applyMatrix_isotropicTensor_of_isSymm a b hE, inner_add_right,
    frobenius_inner_smul_right_real, frobenius_inner_smul_right_real, frobenius_inner_one_right_tc,
    frobenius_inner_deviatoric_right, real_inner_self_eq_norm_sq]
  have hpyth := frobenius_norm_sq_eq_trace_add_deviatoric E
  have hE_norm : 0 < ‖E‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hE0)
  have hmin : 0 < min a b * ‖E‖ ^ 2 := mul_pos (lt_min ha hb) hE_norm
  have htr : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * E.trace ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hdpos.le) (sq_nonneg _)
  have hle1 : min a b * ((Fintype.card ι : ℝ)⁻¹ * E.trace ^ 2) ≤
      a * (Fintype.card ι : ℝ)⁻¹ * E.trace * E.trace := by
    calc
      min a b * ((Fintype.card ι : ℝ)⁻¹ * E.trace ^ 2)
          ≤ a * ((Fintype.card ι : ℝ)⁻¹ * E.trace ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_left a b) htr
      _ = a * (Fintype.card ι : ℝ)⁻¹ * E.trace * E.trace := by ring
  have hle2 : min a b * ‖deviatoric E‖ ^ 2 ≤ b * ‖deviatoric E‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg _)
  have hle3 : min a b * ‖E‖ ^ 2 ≤
      min a b * ((Fintype.card ι : ℝ)⁻¹ * E.trace ^ 2) + min a b * ‖deviatoric E‖ ^ 2 := by
    rw [hpyth, mul_add]
  linarith [hmin, hle1, hle2, hle3]

/-- On a nonempty finite index set, the isotropic elasticity tensor `isotropicElasticity κ μ`
is symmetrically positive definite whenever `0 < κ` and `0 < μ`. -/
theorem isSymmPosDef_isotropicElasticity [DecidableEq ι] [Nonempty ι] {κ μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) : IsSymmPosDef (isotropicElasticity κ μ : FourthOrderTensor ι) := by
  rw [isotropicElasticity_def]
  have hdpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact isSymmPosDef_isotropicTensor (mul_pos hdpos hκ) (by positivity)

end SymmPosDef

/-! ### 5. Acoustic Tensor and Legendre–Hadamard Ellipticity -/

section AcousticTensor

variable {ι : Type*}

/-- Rank-one second-order tensor `(p ⊗ ξ)_{ij} = p_i ξ_j`. -/
def rankOneMatrix (p ξ : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ p i * ξ j

theorem rankOneMatrix_def (p ξ : ι → ℝ) :
    rankOneMatrix p ξ = Matrix.of fun i j ↦ p i * ξ j := by rfl

@[simp, grind =]
theorem rankOneMatrix_apply (p ξ : ι → ℝ) (i j : ι) :
    rankOneMatrix p ξ i j = p i * ξ j := by rfl

/-- The symmetric part `ε(p ⊗ ξ)` of a rank-one matrix `p ⊗ ξ` is nonzero whenever `p ≠ 0`
and `ξ ≠ 0`. -/
theorem infinitesimalStrain_rankOneMatrix_ne_zero {p ξ : ι → ℝ} (hp : p ≠ 0) (hξ : ξ ≠ 0) :
    Matrix.infinitesimalStrain (rankOneMatrix p ξ) ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
  have hii : p i * ξ i = 0 := by
    have h := congrFun (congrFun h0 i) i
    simp only [Matrix.infinitesimalStrain_apply, rankOneMatrix_apply, Matrix.zero_apply] at h
    linarith
  have hjj : p j * ξ j = 0 := by
    have h := congrFun (congrFun h0 j) j
    simp only [Matrix.infinitesimalStrain_apply, rankOneMatrix_apply, Matrix.zero_apply] at h
    linarith
  have hξi : ξ i = 0 := (mul_eq_zero.mp hii).resolve_left hi
  have hpj : p j = 0 := (mul_eq_zero.mp hjj).resolve_right hj
  have hij : p i * ξ j = 0 := by
    have h := congrFun (congrFun h0 i) j
    simp only [Matrix.infinitesimalStrain_apply, rankOneMatrix_apply, Matrix.zero_apply,
      hpj, hξi, mul_zero, add_zero] at h
    linarith
  exact mul_ne_zero hi hj hij

variable [Fintype ι]

/-- Rank-one quadratic identity connecting the acoustic tensor `acousticTensor C ξ` and
double contraction on `rankOneMatrix p ξ`:
`p ⬝ᵥ (acousticTensor C ξ) *ᵥ p = ⟪p ⊗ ξ, C : (p ⊗ ξ)⟫_ℝ`. -/
theorem dotProduct_mulVec_acousticTensor_rankOneMatrix (C : FourthOrderTensor ι) (p ξ : ι → ℝ) :
    p ⬝ᵥ (acousticTensor C ξ) *ᵥ p = ⟪rankOneMatrix p ξ, applyMatrix C (rankOneMatrix p ξ)⟫_ℝ := by
  simpa only [rankOneMatrix_def] using dotProduct_mulVec_acousticTensor C ξ p

/-- Legendre–Hadamard strong ellipticity without assuming major symmetry: whenever `C` is
symmetrically positive definite, `0 < p ⬝ᵥ (acousticTensor C ξ) *ᵥ p` for all `p ≠ 0` and
`ξ ≠ 0`. -/
theorem dotProduct_mulVec_acousticTensor_pos {C : FourthOrderTensor ι} (hC : IsSymmPosDef C)
    {p ξ : ι → ℝ} (hp : p ≠ 0) (hξ : ξ ≠ 0) :
    0 < p ⬝ᵥ (acousticTensor C ξ) *ᵥ p := by
  rw [dotProduct_mulVec_acousticTensor_rankOneMatrix,
    frobenius_inner_infinitesimalStrain_of_isSymm (isSymm_applyMatrix_of_hasMinorSymm hC.1 _),
    ← applyMatrix_infinitesimalStrain_of_hasMinorSymm hC.1]
  exact hC.2 _ (Matrix.isSymm_infinitesimalStrain _)
    (infinitesimalStrain_rankOneMatrix_ne_zero hp hξ)

/-- Under both `IsSymmPosDef C` and `HasMajorSymm C`, the acoustic tensor `acousticTensor C ξ`
is positive definite for every nonzero wavevector `ξ`. -/
theorem posDef_acousticTensor_of_isSymmPosDef {C : FourthOrderTensor ι} (hC : IsSymmPosDef C)
    (hMaj : HasMajorSymm C) {ξ : ι → ℝ} (hξ : ξ ≠ 0) : (acousticTensor C ξ).PosDef :=
  PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_acousticTensor hMaj ξ))
    fun p hp ↦ by simpa only [star_trivial] using dotProduct_mulVec_acousticTensor_pos hC hp hξ

end AcousticTensor

/-! ### 6. Nontrivial `Fin 2` and `Fin 3` Witnesses -/

section Witnesses

private def e00Fin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def e11Fin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private lemma isSymm_e00Fin2 : e00Fin2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00Fin2]

private lemma isSymm_e11Fin2 : e11Fin2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11Fin2]

/-- Positive non-major-symmetric witness on `Fin 2`: `I + E₀₀ ⊗ E₁₁ - E₁₁ ⊗ E₀₀` is
symmetrically positive definite and symmetrically invertible with symmetrically positive definite
inverse, yet lacks major symmetry and produces a non-symmetric acoustic tensor at `(1, 1)`. -/
theorem exists_isSymmPosDef_not_hasMajorSymm_fin_two :
    ∃ C : FourthOrderTensor (Fin 2),
      IsSymmPosDef C ∧ ¬ HasMajorSymm C ∧ IsSymmInvertible C ∧ IsSymmPosDef (tensorInv C) ∧
        ∃ ξ : Fin 2 → ℝ, ξ ≠ 0 ∧ ¬ (acousticTensor C ξ).IsSymm := by
  let C : FourthOrderTensor (Fin 2) :=
    symmIdentity + outerProd e00Fin2 e11Fin2 - outerProd e11Fin2 e00Fin2
  have hmin : HasMinorSymm C :=
    hasMinorSymm_sub (hasMinorSymm_add hasMinorSymm_symmIdentity
      (hasMinorSymm_outerProd isSymm_e00Fin2 isSymm_e11Fin2))
      (hasMinorSymm_outerProd isSymm_e11Fin2 isSymm_e00Fin2)
  have hpos : IsSymmPosDef C := by
    refine ⟨hmin, fun E hE hE0 ↦ ?_⟩
    have happ : applyMatrix C E =
        E + ⟪e11Fin2, E⟫_ℝ • e00Fin2 - ⟪e00Fin2, E⟫_ℝ • e11Fin2 := by
      simp only [C, applyMatrix_sub_left, applyMatrix_add_left,
        applyMatrix_symmIdentity_of_isSymm hE, applyMatrix_outerProd]
    rw [happ, inner_sub_right, inner_add_right, frobenius_inner_smul_right_real,
      frobenius_inner_smul_right_real, real_inner_comm e11Fin2 E, real_inner_comm e00Fin2 E]
    have heq : ⟪E, E⟫_ℝ + ⟪e11Fin2, E⟫_ℝ * ⟪e00Fin2, E⟫_ℝ - ⟪e00Fin2, E⟫_ℝ * ⟪e11Fin2, E⟫_ℝ =
        ‖E‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hE0)
  have hnotMaj : ¬ HasMajorSymm C := by
    intro hmaj
    have h0011 := (hasMajorSymm_iff.mp hmaj) 0 0 1 1
    simp [C, outerProd_apply, e00Fin2, e11Fin2, symmIdentity_apply] at h0011
    norm_num at h0011
  refine ⟨C, hpos, hnotMaj, hpos.isSymmInvertible, hpos.tensorInv, fun _ ↦ 1, ?_, ?_⟩
  · intro h0
    have h0' := congrFun h0 0
    norm_num at h0'
  · intro hsym
    have h01 := congrFun (congrFun hsym 0) 1
    simp only [transpose_apply, acousticTensor_apply, Fin.sum_univ_two, C, Pi.sub_apply,
      Pi.add_apply, symmIdentity_apply, outerProd_apply, e00Fin2, e11Fin2] at h01
    norm_num at h01

/-- Negative indefinite Hooke witness on `Fin 2`: `isotropicTensor 1 (-1)` has minor and major
symmetries, is positive on `1` and negative on pure shear, and fails `IsSymmPosDef`. -/
theorem exists_hooke_not_isSymmPosDef_fin_two :
    ∃ C : FourthOrderTensor (Fin 2),
      HasMinorSymm C ∧ HasMajorSymm C ∧ ¬ IsSymmPosDef C ∧
        (∃ E₁ : Matrix (Fin 2) (Fin 2) ℝ, E₁.IsSymm ∧ 0 < ⟪E₁, applyMatrix C E₁⟫_ℝ) ∧
        (∃ E₂ : Matrix (Fin 2) (Fin 2) ℝ, E₂.IsSymm ∧ ⟪E₂, applyMatrix C E₂⟫_ℝ < 0) := by
  let C : FourthOrderTensor (Fin 2) := isotropicTensor 1 (-1)
  let E₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hE₂ : E₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E₂]
  have hE₂_ne : E₂ ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [E₂] at h01
  have hpos1 : 0 < ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), applyMatrix C 1⟫_ℝ := by
    rw [show applyMatrix C 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [applyMatrix_isotropicTensor_of_isSymm 1 (-1) isSymm_one, deviatoric_one, smul_zero,
        add_zero, trace_one, Fintype.card_fin]
      ext i j; simp]
    rw [frobenius_inner_one_right_tc, trace_one, Fintype.card_fin]
    norm_num
  have hneg2 : ⟪E₂, applyMatrix C E₂⟫_ℝ < 0 := by
    have htr : E₂.trace = 0 := by simp [Matrix.trace, E₂]
    have hdev : deviatoric E₂ = E₂ := (deviatoric_eq_self_iff).mpr htr
    rw [applyMatrix_isotropicTensor_of_isSymm 1 (-1) hE₂, htr, hdev, mul_zero, zero_smul, zero_add,
      frobenius_inner_smul_right_real, real_inner_self_eq_norm_sq]
    have hn : 0 < ‖E₂‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hE₂_ne)
    linarith
  refine ⟨C, hasMinorSymm_isotropicTensor 1 (-1), hasMajorSymm_isotropicTensor 1 (-1), ?_,
    ⟨1, isSymm_one, hpos1⟩, ⟨E₂, hE₂, hneg2⟩⟩
  intro hpd
  have hpos2 := hpd.2 E₂ hE₂ hE₂_ne
  linarith

/-- Singular nonzero Hooke witness on `Fin 2`: `sphericalProjector` satisfies minor and major
symmetries and is nonzero, yet annihilates pure shear and fails `IsSymmInvertible`. -/
theorem exists_nonzero_hooke_not_isSymmInvertible_fin_two :
    ∃ C : FourthOrderTensor (Fin 2),
      C ≠ 0 ∧ HasMinorSymm C ∧ HasMajorSymm C ∧ ¬ IsSymmInvertible C := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hE : E.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [E] at h01
  have hC_ne : (sphericalProjector : FourthOrderTensor (Fin 2)) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun (congrFun (congrFun h0 0) 0) 0) 0
    simp [sphericalProjector_apply] at h00
  refine ⟨sphericalProjector, hC_ne, hasMinorSymm_sphericalProjector,
    hasMajorSymm_sphericalProjector, fun hinv ↦ hE_ne ?_⟩
  have htr : E.trace = 0 := by simp [Matrix.trace, E]
  have happ : applyMatrix (sphericalProjector : FourthOrderTensor (Fin 2)) E = 0 := by
    rw [applyMatrix_sphericalProjector, htr, zero_smul, smul_zero]
  have hback := applyMatrix_tensorInv_applyMatrix_of_isSymm hinv hE
  rw [happ, applyMatrix_zero_right] at hback
  exact hback.symm

/-- Non-vacuity witness on `Fin 3`: `isotropicElasticity 1 1` is symmetrically positive definite
with major symmetry, and its acoustic tensor at `(1, 0, 0)` is positive definite. -/
theorem exists_isSymmPosDef_posDef_acousticTensor_fin_three :
    ∃ (C : FourthOrderTensor (Fin 3)) (ξ : Fin 3 → ℝ),
      ξ ≠ 0 ∧ IsSymmPosDef C ∧ HasMajorSymm C ∧ (acousticTensor C ξ).PosDef := by
  let C : FourthOrderTensor (Fin 3) := isotropicElasticity 1 1
  let ξ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hξ : ξ ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0
    simp [ξ] at h0'
  have hC : IsSymmPosDef C := isSymmPosDef_isotropicElasticity one_pos one_pos
  have hMaj : HasMajorSymm C := by
    change HasMajorSymm (isotropicElasticity 1 1)
    rw [isotropicElasticity_def]
    exact hasMajorSymm_isotropicTensor _ _
  exact ⟨C, ξ, hξ, hC, hMaj, posDef_acousticTensor_of_isSymmPosDef hC hMaj hξ⟩

end Witnesses

end Elasticity
