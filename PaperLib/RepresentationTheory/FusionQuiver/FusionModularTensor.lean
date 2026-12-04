module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.SpecialTriples
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Categorical $T$-Matrices, Gauss Sums, and Modular $(S, T)$-Relations

Develops categorical twist scalars, $T$-matrices, and Gauss sums on ribbon and balanced spherical
categories, modular $(S, T, C)$-relations and Gauss-sum norm identities on `ModularFusionRing`,
concrete self-dual and chiral witnesses (`semion`, `fibonacci`, `chiralZ3`), and transfer across
`IsModularRealization` under standard Lean axioms.

## Main declarations

* **Categorical $T$-matrix and Gauss sums**:
  `CategoryTheory.categoricalTwistScalar`, `CategoryTheory.categoricalTwistScalar_def`,
  `CategoryTheory.categoricalTwistScalar_smul_id`,
  `CategoryTheory.categoricalTwistScalar_ne_zero`, `CategoryTheory.categoricalTwistScalar_inv`,
  `CategoryTheory.categoricalTMatrix`, `CategoryTheory.categoricalTMatrix_def`,
  `CategoryTheory.categoricalTMatrix_apply`,
  `CategoryTheory.categoricalGaussSumPos`, `CategoryTheory.categoricalGaussSumPos_def`,
  `CategoryTheory.categoricalGaussSumNeg`, `CategoryTheory.categoricalGaussSumNeg_def`.
* **Modular $(S, T, C)$-relations and Gauss sums on `ModularFusionRing`**:
  `CategoryTheory.ModularFusionRing.tMatrix`, `CategoryTheory.ModularFusionRing.tMatrixInv`,
  `CategoryTheory.ModularFusionRing.chargeConjMatrix`,
  `CategoryTheory.ModularFusionRing.gaussSumPos`, `CategoryTheory.ModularFusionRing.gaussSumNeg`,
  `CategoryTheory.ModularFusionRing.centralCharge`,
  `CategoryTheory.ModularFusionRing.sMatrix_sq`,
  `CategoryTheory.ModularFusionRing.sMatrix_mul_chargeConjMatrix`,
  `CategoryTheory.ModularFusionRing.chargeConjMatrix_mul_sMatrix`,
  `CategoryTheory.ModularFusionRing.fusion_dual_left_swap`,
  `CategoryTheory.ModularFusionRing.sMatrix_mul_tMatrix_mul_sMatrix`,
  `CategoryTheory.ModularFusionRing.sMatrix_mul_tMatrixInv_mul_sMatrix`,
  `CategoryTheory.ModularFusionRing.sMatrix_mul_tMatrix_pow_three`,
  `CategoryTheory.ModularFusionRing.sMatrix_mul_tMatrixInv_pow_three`,
  `CategoryTheory.ModularFusionRing.conj_sMatrix_mul_tMatrix_pow_three`,
  `CategoryTheory.ModularFusionRing.sMatrix_mul_tMatrix_pow_three_of_selfDual`,
  `CategoryTheory.ModularFusionRing.gaussSumPos_mul_gaussSumNeg`,
  `CategoryTheory.ModularFusionRing.norm_gaussSumPos`,
  `CategoryTheory.ModularFusionRing.norm_gaussSumNeg`,
  `CategoryTheory.ModularFusionRing.norm_centralCharge`,
  `CategoryTheory.ModularFusionRing.gaussSumPos_rev`,
  `CategoryTheory.ModularFusionRing.gaussSumNeg_rev`,
  `CategoryTheory.ModularFusionRing.gaussSumPos_deligneProd`,
  `CategoryTheory.ModularFusionRing.gaussSumNeg_deligneProd`,
  `CategoryTheory.ModularFusionRing.centralCharge_deligneProd`.
* **Witnesses and realization transfer**:
  `CategoryTheory.ModularFusionRing.semion_sMatrix_mul_tMatrix_pow_three`,
  `CategoryTheory.ModularFusionRing.fibonacci_sMatrix_mul_tMatrix_pow_three`,
  `CategoryTheory.ModularFusionRing.chiralZ3_sMatrix_mul_tMatrix_pow_three_ne`,
  `CategoryTheory.IsModularRealization.categoricalTwistScalar_eq`,
  `CategoryTheory.IsModularRealization.reindex_categoricalTMatrix`,
  `CategoryTheory.IsModularRealization.categoricalGaussSumPos_eq`,
  `CategoryTheory.IsModularRealization.categoricalGaussSumNeg_eq`,
  `CategoryTheory.IsModularRealization.categoricalGaussSum_mul`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory
open scoped Matrix

universe w v u

namespace CategoryTheory

/-! ### 1. Categorical $T$-Matrix, Gauss Sums, and Modular Group $(S, T)$-Relations -/

section CategoricalTMatrix

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C] [BraidedCategory C]
  [TauCeti.BalancedCategory C]
  [∀ S : TauCeti.SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- Twist eigenvalue $\theta_S \in k$ of a simple class $S \in \mathrm{Irr}(\mathcal{C})$. -/
def categoricalTwistScalar (S : TauCeti.SimpleClasses C) : k :=
  TauCeti.endAlgEquivOfSimple k S.repr (End.of (TauCeti.BalancedCategory.twist.hom.app S.repr))

/-- Definitional unfolding of `categoricalTwistScalar`. -/
theorem categoricalTwistScalar_def (S : TauCeti.SimpleClasses C) :
    categoricalTwistScalar k C S =
      TauCeti.endAlgEquivOfSimple k S.repr
        (End.of (TauCeti.BalancedCategory.twist.hom.app S.repr)) := rfl

/-- Scaling the identity of `S.repr` by `categoricalTwistScalar` recovers the twist morphism. -/
@[simp, grind =] theorem categoricalTwistScalar_smul_id (S : TauCeti.SimpleClasses C) :
    categoricalTwistScalar k C S • 𝟙 S.repr = TauCeti.BalancedCategory.twist.hom.app S.repr :=
  TauCeti.endAlgEquivOfSimple_smul_id _

/-- The categorical twist scalar $\theta_S$ of every simple class is nonzero. -/
theorem categoricalTwistScalar_ne_zero (S : TauCeti.SimpleClasses C) :
    categoricalTwistScalar k C S ≠ 0 := fun h ↦ one_ne_zero <| by
  calc (1 : k) = TauCeti.endAlgEquivOfSimple k S.repr
        (End.of (TauCeti.BalancedCategory.twist.hom.app S.repr ≫
          TauCeti.BalancedCategory.twist.inv.app S.repr)) := by simp
    _ = TauCeti.endAlgEquivOfSimple k S.repr
          (End.of (TauCeti.BalancedCategory.twist.inv.app S.repr)) *
          categoricalTwistScalar k C S := by rw [End.of_comp, map_mul]; rfl
    _ = 0 := by rw [h, mul_zero]

/-- The inverse of `categoricalTwistScalar` is the Schur scalar of the inverse twist morphism. -/
theorem categoricalTwistScalar_inv (S : TauCeti.SimpleClasses C) :
    (categoricalTwistScalar k C S)⁻¹ =
      TauCeti.endAlgEquivOfSimple k S.repr
        (End.of (TauCeti.BalancedCategory.twist.inv.app S.repr)) := by
  symm; apply eq_inv_of_mul_eq_one_left
  calc TauCeti.endAlgEquivOfSimple k S.repr
        (End.of (TauCeti.BalancedCategory.twist.inv.app S.repr)) * categoricalTwistScalar k C S
      = TauCeti.endAlgEquivOfSimple k S.repr
          (End.of (TauCeti.BalancedCategory.twist.hom.app S.repr ≫
            TauCeti.BalancedCategory.twist.inv.app S.repr)) := by rw [End.of_comp, map_mul]; rfl
    _ = 1 := by simp

/-- The categorical $T$-matrix $T_{\mathcal{C}}$ on `TauCeti.SimpleClasses C`. -/
def categoricalTMatrix [DecidableEq (TauCeti.SimpleClasses C)] :
    Matrix (TauCeti.SimpleClasses C) (TauCeti.SimpleClasses C) k :=
  Matrix.diagonal (categoricalTwistScalar k C)

/-- Definitional unfolding of `categoricalTMatrix`. -/
theorem categoricalTMatrix_def [DecidableEq (TauCeti.SimpleClasses C)] :
    categoricalTMatrix k C = Matrix.diagonal (categoricalTwistScalar k C) := rfl

/-- Entrywise formula for `categoricalTMatrix`. -/
@[simp, grind =] theorem categoricalTMatrix_apply [DecidableEq (TauCeti.SimpleClasses C)]
    (S T : TauCeti.SimpleClasses C) :
    categoricalTMatrix k C S T = if S = T then categoricalTwistScalar k C S else 0 :=
  Matrix.diagonal_apply (categoricalTwistScalar k C) S T

/-- Positive categorical Gauss sum $\tau^+(\mathcal{C}) = \sum_S d_S^2 \theta_S \in k$. -/
def categoricalGaussSumPos [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    [Fintype (TauCeti.SimpleClasses C)] : k :=
  ∑ S : TauCeti.SimpleClasses C,
    (TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.quantumDim S.repr))) ^ 2 *
      categoricalTwistScalar k C S

/-- Definitional unfolding of `categoricalGaussSumPos`. -/
theorem categoricalGaussSumPos_def [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    [Fintype (TauCeti.SimpleClasses C)] :
    categoricalGaussSumPos k C = ∑ S : TauCeti.SimpleClasses C,
      (TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.quantumDim S.repr))) ^ 2 *
        categoricalTwistScalar k C S := rfl

/-- Negative categorical Gauss sum $\tau^-(\mathcal{C}) = \sum_S d_S^2 \theta_S^{-1} \in k$. -/
def categoricalGaussSumNeg [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    [Fintype (TauCeti.SimpleClasses C)] : k :=
  ∑ S : TauCeti.SimpleClasses C,
    (TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.quantumDim S.repr))) ^ 2 *
      (categoricalTwistScalar k C S)⁻¹

/-- Definitional unfolding of `categoricalGaussSumNeg`. -/
theorem categoricalGaussSumNeg_def [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    [Fintype (TauCeti.SimpleClasses C)] :
    categoricalGaussSumNeg k C = ∑ S : TauCeti.SimpleClasses C,
      (TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.quantumDim S.repr))) ^ 2 *
        (categoricalTwistScalar k C S)⁻¹ := rfl

end CategoricalTMatrix

namespace ModularFusionRing

private lemma matrix_map_star_mul {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    (A * B).map star = A.map star * B.map star := by ext i j; simp [Matrix.mul_apply]

private lemma matrix_map_star_smul {I : Type*} (c : ℂ) (A : Matrix I I ℂ) :
    (c • A).map star = star c • A.map star := by ext i j; simp

section ModularRelations

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- Diagonal twist $T$-matrix $T_{i, j} = \delta_{i, j} \theta_i$ of a `ModularFusionRing`. -/
def tMatrix : Matrix I I ℂ := Matrix.diagonal M.twist

/-- Definitional unfolding of `tMatrix`. -/
theorem tMatrix_def : M.tMatrix = Matrix.diagonal M.twist := rfl

/-- Entrywise formula for `tMatrix`. -/
@[simp, grind =] theorem tMatrix_apply (i j : I) :
    M.tMatrix i j = if i = j then M.twist i else 0 := Matrix.diagonal_apply M.twist i j

/-- Inverse diagonal twist matrix $(T^{-1})_{i, j} = \delta_{i, j} \theta_i^{-1}$. -/
def tMatrixInv : Matrix I I ℂ := Matrix.diagonal fun i ↦ (M.twist i)⁻¹

/-- Definitional unfolding of `tMatrixInv`. -/
theorem tMatrixInv_def : M.tMatrixInv = Matrix.diagonal fun i ↦ (M.twist i)⁻¹ := rfl

/-- Entrywise formula for `tMatrixInv`. -/
@[simp, grind =] theorem tMatrixInv_apply (i j : I) :
    M.tMatrixInv i j = if i = j then (M.twist i)⁻¹ else 0 := Matrix.diagonal_apply _ i j

/-- Right inverse identity $T T^{-1} = I$. -/
@[simp] theorem tMatrix_mul_tMatrixInv : M.tMatrix * M.tMatrixInv = 1 := by
  rw [tMatrix, tMatrixInv, Matrix.diagonal_mul_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (M.twist_ne_zero i)]

/-- Left inverse identity $T^{-1} T = I$. -/
@[simp] theorem tMatrixInv_mul_tMatrix : M.tMatrixInv * M.tMatrix = 1 := by
  rw [tMatrix, tMatrixInv, Matrix.diagonal_mul_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (M.twist_ne_zero i)]

private lemma map_star_tMatrix : M.tMatrix.map star = M.tMatrixInv := by
  ext i j; simp only [Matrix.map_apply, tMatrix_apply, tMatrixInv_apply]
  split_ifs <;> simp [M.star_twist]

private lemma map_star_tMatrixInv : M.tMatrixInv.map star = M.tMatrix := by
  ext i j; simp only [Matrix.map_apply, tMatrix_apply, tMatrixInv_apply]
  split_ifs <;> simp [M.star_twist]

/-- Charge-conjugation permutation matrix $C_{i, j} = \delta_{i, j^*}$. -/
def chargeConjMatrix : Matrix I I ℂ := Matrix.of fun i j ↦ if i = M.dual j then 1 else 0

/-- Definitional unfolding of `chargeConjMatrix`. -/
theorem chargeConjMatrix_def :
    M.chargeConjMatrix = Matrix.of fun i j ↦ if i = M.dual j then 1 else 0 := rfl

/-- Entrywise formula for `chargeConjMatrix`. -/
@[simp, grind =] theorem chargeConjMatrix_apply (i j : I) :
    M.chargeConjMatrix i j = if i = M.dual j then 1 else 0 := rfl

/-- Positive Gauss sum $\tau^+(\mathcal{M}) = \sum_i d_i^2 \theta_i$. -/
def gaussSumPos : ℂ := ∑ i : I, (M.qdim i : ℂ) ^ 2 * M.twist i

/-- Definitional unfolding of `gaussSumPos`. -/
theorem gaussSumPos_def : M.gaussSumPos = ∑ i : I, (M.qdim i : ℂ) ^ 2 * M.twist i := rfl

/-- Negative Gauss sum $\tau^-(\mathcal{M}) = \sum_i d_i^2 \theta_i^{-1}$. -/
def gaussSumNeg : ℂ := ∑ i : I, (M.qdim i : ℂ) ^ 2 * (M.twist i)⁻¹

/-- Definitional unfolding of `gaussSumNeg`. -/
theorem gaussSumNeg_def : M.gaussSumNeg = ∑ i : I, (M.qdim i : ℂ) ^ 2 * (M.twist i)⁻¹ := rfl

/-- Multiplicative central charge $\xi(\mathcal{M}) = \tau^+(\mathcal{M}) / \sqrt{D}$. -/
def centralCharge : ℂ := M.gaussSumPos / (Real.sqrt M.globalDim : ℂ)

/-- Definitional unfolding of `centralCharge`. -/
theorem centralCharge_def : M.centralCharge = M.gaussSumPos / (Real.sqrt M.globalDim : ℂ) := rfl

/-- Complex conjugation sends $\tau^+$ to $\tau^-$. -/
@[simp] theorem star_gaussSumPos : star M.gaussSumPos = M.gaussSumNeg := by
  simp [gaussSumPos, gaussSumNeg, M.star_twist]

/-- Complex conjugation sends $\tau^-$ to $\tau^+$. -/
@[simp] theorem star_gaussSumNeg : star M.gaussSumNeg = M.gaussSumPos := by
  rw [← M.star_gaussSumPos, star_star]

/-- The charge-conjugation matrix is symmetric: $C^{\mathsf{T}} = C$. -/
@[simp] theorem chargeConjMatrix_transpose : M.chargeConjMatrixᵀ = M.chargeConjMatrix := by
  ext i j; simp only [Matrix.transpose_apply, chargeConjMatrix_apply]
  simp only [show (j = M.dual i) ↔ (i = M.dual j) from
    ⟨fun h ↦ by rw [h, M.dual_dual], fun h ↦ by rw [h, M.dual_dual]⟩]

/-- Charge conjugation is involutive: $C^2 = I$. -/
@[simp] theorem chargeConjMatrix_sq : M.chargeConjMatrix ^ 2 = 1 := by
  rw [sq]; ext i j; simp only [Matrix.mul_apply, chargeConjMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (M.dual i)]
  · simp only [M.dual_dual, ↓reduceIte, one_mul, show (M.dual i = M.dual j) ↔ (i = j) from
      ⟨fun h ↦ by simpa [M.dual_dual] using congrArg M.dual h, congrArg M.dual⟩]
  · intro x _ hx; simp [show i ≠ M.dual x from fun hi ↦ hx (by rw [hi, M.dual_dual])]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Multiplicative form of charge-conjugation involutivity: $C C = I$. -/
@[simp] theorem chargeConjMatrix_mul_self : M.chargeConjMatrix * M.chargeConjMatrix = 1 := by
  rw [← sq, M.chargeConjMatrix_sq]

/-- Charge conjugation commutes with the $T$-matrix: $C T = T C$. -/
theorem chargeConjMatrix_mul_tMatrix :
    M.chargeConjMatrix * M.tMatrix = M.tMatrix * M.chargeConjMatrix := by
  ext i j; simp only [tMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, chargeConjMatrix_apply]
  split_ifs with h <;> simp [h, M.twist_dual]

/-- Charge conjugation commutes with the inverse $T$-matrix: $C T^{-1} = T^{-1} C$. -/
theorem chargeConjMatrix_mul_tMatrixInv :
    M.chargeConjMatrix * M.tMatrixInv = M.tMatrixInv * M.chargeConjMatrix := by
  ext i j; simp only [tMatrixInv, Matrix.mul_diagonal, Matrix.diagonal_mul, chargeConjMatrix_apply]
  split_ifs with h <;> simp [h, M.twist_dual]

/-- Unitarity in conjugated form: $S \overline{S} = D \cdot I$. -/
theorem sMatrix_mul_map_star :
    M.sMatrix * M.sMatrix.map star = (M.globalDim : ℂ) • (1 : Matrix I I ℂ) := by
  have hct : M.sMatrixᴴ = M.sMatrix.map star := by
    ext i j; simp [Matrix.conjTranspose_apply, M.sMatrix_symm j i]
  rw [← hct, M.sMatrix_mul_conjTranspose]

/-- Left unitarity in conjugated form: $\overline{S} S = D \cdot I$. -/
theorem map_star_mul_sMatrix :
    M.sMatrix.map star * M.sMatrix = (M.globalDim : ℂ) • (1 : Matrix I I ℂ) := by
  have h := congrArg (Matrix.map · star) M.sMatrix_mul_map_star
  rw [matrix_map_star_mul] at h
  have hss : (M.sMatrix.map star).map star = M.sMatrix := by ext i j; simp
  have hrhs : ((M.globalDim : ℂ) • (1 : Matrix I I ℂ)).map star =
      (M.globalDim : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rwa [hss, hrhs] at h

/-- Square of the $S$-matrix: $S^2 = D \cdot C$. -/
theorem sMatrix_sq : M.sMatrix ^ 2 = (M.globalDim : ℂ) • M.chargeConjMatrix := by
  rw [sq]; ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, chargeConjMatrix_apply]
  have hv := M.verlinde a b M.unit
  rw [M.fusion_dual, ← M.globalDim_def] at hv
  have hsum : (∑ x : I, M.sMatrix a x * M.sMatrix b x * star (M.sMatrix M.unit x) /
      (M.qdim x : ℂ)) = ∑ x : I, M.sMatrix a x * M.sMatrix x b :=
    Finset.sum_congr rfl fun x _ ↦ by
      have hdx : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_pos x).ne'
      rw [M.sMatrix_unit_left, RCLike.star_def, Complex.conj_ofReal,
        mul_div_assoc, div_self hdx, mul_one, M.sMatrix_symm b x]
  rw [hsum] at hv
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_pos.ne'
  have hv' := congrArg ((M.globalDim : ℂ) * ·) hv
  rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul] at hv'; rw [← hv']
  rcases eq_or_ne b (M.dual a) with hb | hb
  · rw [ite_eq_left hb, ite_eq_left (by rw [hb, M.dual_dual])]; simp
  · rw [ite_eq_right hb, ite_eq_right (fun h ↦ hb (by rw [h, M.dual_dual]))]; simp

/-- Right multiplication by $C$ conjugates $S$: $S C = \overline{S}$. -/
theorem sMatrix_mul_chargeConjMatrix : M.sMatrix * M.chargeConjMatrix = M.sMatrix.map star := by
  refine smul_right_injective (Matrix I I ℂ) (Complex.ofReal_ne_zero.mpr M.globalDim_pos.ne') ?_
  calc (M.globalDim : ℂ) • (M.sMatrix * M.chargeConjMatrix)
      = (M.sMatrix.map star * M.sMatrix) * (M.sMatrix * M.chargeConjMatrix) := by
        rw [M.map_star_mul_sMatrix, smul_mul_assoc, one_mul]
    _ = M.sMatrix.map star * (M.sMatrix ^ 2 * M.chargeConjMatrix) := by
        rw [sq, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (M.globalDim : ℂ) • M.sMatrix.map star := by
        rw [M.sMatrix_sq, smul_mul_assoc, M.chargeConjMatrix_mul_self, mul_smul_comm, mul_one]

/-- Charge conjugation commutes with $S$: $C S = S C$. -/
theorem chargeConjMatrix_mul_sMatrix :
    M.chargeConjMatrix * M.sMatrix = M.sMatrix * M.chargeConjMatrix := by
  have hs : M.sMatrixᵀ = M.sMatrix := Matrix.ext fun i j ↦ M.sMatrix_symm j i
  have hcs : (M.sMatrix.map star)ᵀ = M.sMatrix.map star := by ext i j; simp [M.sMatrix_symm j i]
  calc M.chargeConjMatrix * M.sMatrix
      = (M.sMatrix * M.chargeConjMatrix)ᵀ := by
        rw [Matrix.transpose_mul, M.chargeConjMatrix_transpose, hs]
    _ = M.sMatrix * M.chargeConjMatrix := by rw [M.sMatrix_mul_chargeConjMatrix, hcs]

/-- Frobenius reciprocity in the Verlinde fusion ring: $N_{c, x}^y = N_{c^*, y}^x$. -/
theorem fusion_dual_left_swap (c x y : I) : M.fusion c x y = M.fusion (M.dual c) y x := by
  have h := congrArg star (M.verlinde c x y)
  rw [show star (M.fusion c x y : ℂ) = (M.fusion c x y : ℂ) by simp, star_mul',
    show star ((∑ m : I, M.qdim m ^ 2 : ℝ) : ℂ)⁻¹ = ((∑ m : I, M.qdim m ^ 2 : ℝ) : ℂ)⁻¹ by simp,
    star_sum] at h
  have hsum : (∑ z : I, star (M.sMatrix c z * M.sMatrix x z * star (M.sMatrix y z) /
      (M.qdim z : ℂ))) = ∑ z : I, M.sMatrix (M.dual c) z * M.sMatrix y z *
        star (M.sMatrix x z) / (M.qdim z : ℂ) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [star_div₀, star_mul', star_mul', star_star, ← M.sMatrix_dual_left,
        show star (M.qdim z : ℂ) = (M.qdim z : ℂ) by simp]; ring
  rw [hsum, ← M.verlinde (M.dual c) y x] at h; exact Nat.cast_injective h

/-- Fundamental Gauss-sum matrix identity:
$S T S = \tau^+(\mathcal{M})\, T^{-1} \overline{S} T^{-1}$. -/
theorem sMatrix_mul_tMatrix_mul_sMatrix :
    M.sMatrix * M.tMatrix * M.sMatrix =
      M.gaussSumPos • (M.tMatrixInv * M.sMatrix.map star * M.tMatrixInv) := by
  ext a b
  have hlhs : (M.sMatrix * M.tMatrix * M.sMatrix) a b =
      ∑ x : I, M.sMatrix a x * M.twist x * M.sMatrix x b := by
    simp only [Matrix.mul_apply, tMatrix_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]; simp
  have hrhs : (M.gaussSumPos • (M.tMatrixInv * M.sMatrix.map star * M.tMatrixInv)) a b =
      M.gaussSumPos * ((M.twist a)⁻¹ * star (M.sMatrix a b) * (M.twist b)⁻¹) := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, tMatrixInv_apply,
      smul_eq_mul]; congr 1
    rw [Finset.sum_eq_single b (fun z _ hzb ↦ by simp [hzb])
      (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single a (fun z _ hza ↦ by simp [Ne.symm hza])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
  rw [hlhs, hrhs]
  have hstep1 : ∑ x : I, M.sMatrix a x * M.twist x * M.sMatrix x b =
      ∑ c : I, (M.fusion a b c : ℂ) * ∑ x : I, M.twist x * (M.qdim x : ℂ) * M.sMatrix c x := by
    calc ∑ x : I, M.sMatrix a x * M.twist x * M.sMatrix x b
        = ∑ x : I, M.twist x * (M.sMatrix a x * M.sMatrix b x) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [M.sMatrix_symm x b]; ring
      _ = ∑ x : I, ∑ c : I, (M.fusion a b c : ℂ) *
            (M.twist x * (M.qdim x : ℂ) * M.sMatrix c x) := by
          simp_rw [M.verlinde_character_law a b]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hinner (c : I) : ∑ x : I, M.twist x * (M.qdim x : ℂ) * M.sMatrix c x =
      M.gaussSumPos * (M.twist c)⁻¹ * (M.qdim c : ℂ) := by
    calc ∑ x : I, M.twist x * (M.qdim x : ℂ) * M.sMatrix c x
        = ∑ x : I, (M.twist c)⁻¹ * (M.qdim x : ℂ) *
            ∑ y : I, (M.fusion c x y : ℂ) * M.twist y * (M.qdim y : ℂ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [M.balancing c x]; have htx := mul_inv_cancel₀ (M.twist_ne_zero x)
            linear_combination (M.twist c)⁻¹ * (M.qdim x : ℂ) *
              (∑ y : I, (M.fusion c x y : ℂ) * M.twist y * (M.qdim y : ℂ)) * htx
      _ = (M.twist c)⁻¹ * ∑ y : I, M.twist y * (M.qdim y : ℂ) *
            ∑ x : I, (M.fusion c x y : ℂ) * (M.qdim x : ℂ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (M.twist c)⁻¹ * ∑ y : I, M.twist y * (M.qdim y : ℂ) *
            ((M.qdim c : ℂ) * (M.qdim y : ℂ)) := by
          congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
          simp_rw [M.fusion_dual_left_swap c _ y]
          simpa [M.qdim_dual] using (congrArg Complex.ofReal (M.qdim_mul (M.dual c) y)).symm
      _ = M.gaussSumPos * (M.twist c)⁻¹ * (M.qdim c : ℂ) := by
          rw [gaussSumPos, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbal_conj : star (M.sMatrix a b) =
      M.twist a * M.twist b * ∑ c : I, (M.fusion a b c : ℂ) * (M.twist c)⁻¹ * (M.qdim c : ℂ) := by
    have hb := congrArg star (M.balancing a b)
    rw [star_mul', star_mul', star_inv₀, star_inv₀, M.star_twist, M.star_twist, inv_inv, inv_inv,
      star_sum] at hb; rw [hb]
    rw [show (∑ c : I, star ((M.fusion a b c : ℂ) * M.twist c * (M.qdim c : ℂ))) =
        ∑ c : I, (M.fusion a b c : ℂ) * (M.twist c)⁻¹ * (M.qdim c : ℂ) from
      Finset.sum_congr rfl fun c _ ↦ by
        rw [star_mul', star_mul', M.star_twist, star_natCast, RCLike.star_def,
          Complex.conj_ofReal]]
  rw [hstep1]; simp_rw [hinner]
  calc ∑ c : I, (M.fusion a b c : ℂ) * (M.gaussSumPos * (M.twist c)⁻¹ * (M.qdim c : ℂ))
      = M.gaussSumPos * ∑ c : I, (M.fusion a b c : ℂ) * (M.twist c)⁻¹ * (M.qdim c : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = M.gaussSumPos * ((M.twist a)⁻¹ * star (M.sMatrix a b) * (M.twist b)⁻¹) := by
        rw [hbal_conj]
        have ha := inv_mul_cancel₀ (M.twist_ne_zero a)
        have hb := mul_inv_cancel₀ (M.twist_ne_zero b)
        set Q := ∑ c : I, (M.fusion a b c : ℂ) * (M.twist c)⁻¹ * (M.qdim c : ℂ)
        calc M.gaussSumPos * Q
            = M.gaussSumPos * (((M.twist a)⁻¹ * M.twist a) * Q * (M.twist b * (M.twist b)⁻¹)) := by
              rw [ha, hb, one_mul, mul_one]
          _ = M.gaussSumPos * ((M.twist a)⁻¹ * (M.twist a * M.twist b * Q) * (M.twist b)⁻¹) := by
              ring

/-- Conjugated fundamental Gauss-sum identity:
$S T^{-1} S = \tau^-(\mathcal{M})\, T S T$. -/
theorem sMatrix_mul_tMatrixInv_mul_sMatrix :
    M.sMatrix * M.tMatrixInv * M.sMatrix = M.gaussSumNeg • (M.tMatrix * M.sMatrix * M.tMatrix) := by
  have h := congrArg (Matrix.map · star) M.sMatrix_mul_tMatrix_mul_sMatrix
  have hss : (M.sMatrix.map star).map star = M.sMatrix := by ext i j; simp
  rw [matrix_map_star_mul, matrix_map_star_mul, matrix_map_star_smul, M.star_gaussSumPos,
    matrix_map_star_mul, matrix_map_star_mul, M.map_star_tMatrix, M.map_star_tMatrixInv, hss,
    ← M.sMatrix_mul_chargeConjMatrix] at h
  have hlhs : M.sMatrix * M.chargeConjMatrix * M.tMatrixInv * (M.sMatrix * M.chargeConjMatrix) =
      M.sMatrix * M.tMatrixInv * M.sMatrix := by
    calc M.sMatrix * M.chargeConjMatrix * M.tMatrixInv * (M.sMatrix * M.chargeConjMatrix)
        = M.sMatrix * (M.chargeConjMatrix * M.tMatrixInv) * M.sMatrix * M.chargeConjMatrix := by
          simp only [Matrix.mul_assoc]
      _ = M.sMatrix * M.tMatrixInv * ((M.chargeConjMatrix * M.sMatrix) * M.chargeConjMatrix) := by
          rw [M.chargeConjMatrix_mul_tMatrixInv]; simp only [Matrix.mul_assoc]
      _ = M.sMatrix * M.tMatrixInv * (M.sMatrix *
            (M.chargeConjMatrix * M.chargeConjMatrix)) := by
          rw [M.chargeConjMatrix_mul_sMatrix]; simp only [Matrix.mul_assoc]
      _ = M.sMatrix * M.tMatrixInv * M.sMatrix := by rw [M.chargeConjMatrix_mul_self, mul_one]
  rwa [hlhs] at h

/-- Cube of $S T$: $(S T)^3 = \tau^+(\mathcal{M})\, S^2 C = (\tau^+(\mathcal{M})\, D) \cdot I$. -/
theorem sMatrix_mul_tMatrix_pow_three :
    (M.sMatrix * M.tMatrix) ^ 3 = M.gaussSumPos • (M.sMatrix ^ 2 * M.chargeConjMatrix) := by
  have h3 : (M.sMatrix * M.tMatrix) ^ 3 =
      (M.sMatrix * M.tMatrix * M.sMatrix) * (M.tMatrix * M.sMatrix * M.tMatrix) := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [h3, M.sMatrix_mul_tMatrix_mul_sMatrix, smul_mul_assoc]; congr 1
  calc M.tMatrixInv * M.sMatrix.map star * M.tMatrixInv * (M.tMatrix * M.sMatrix * M.tMatrix)
      = M.tMatrixInv * M.sMatrix.map star * (M.tMatrixInv * M.tMatrix) * M.sMatrix * M.tMatrix := by
        simp only [Matrix.mul_assoc]
    _ = M.tMatrixInv * (M.sMatrix.map star * M.sMatrix) * M.tMatrix := by
        rw [M.tMatrixInv_mul_tMatrix, mul_one]; simp only [Matrix.mul_assoc]
    _ = M.sMatrix ^ 2 * M.chargeConjMatrix := by
        rw [M.map_star_mul_sMatrix, mul_smul_comm, smul_mul_assoc, mul_one,
          M.tMatrixInv_mul_tMatrix, M.sMatrix_sq, smul_mul_assoc, M.chargeConjMatrix_mul_self]

/-- Cube of $S T^{-1}$: $(S T^{-1})^3 = \tau^-(\mathcal{M})\, S^2$. -/
theorem sMatrix_mul_tMatrixInv_pow_three :
    (M.sMatrix * M.tMatrixInv) ^ 3 = M.gaussSumNeg • M.sMatrix ^ 2 := by
  have h3 : (M.sMatrix * M.tMatrixInv) ^ 3 =
      (M.sMatrix * M.tMatrixInv * M.sMatrix) * (M.tMatrixInv * M.sMatrix * M.tMatrixInv) := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [h3, M.sMatrix_mul_tMatrixInv_mul_sMatrix, smul_mul_assoc]; congr 1
  calc M.tMatrix * M.sMatrix * M.tMatrix * (M.tMatrixInv * M.sMatrix * M.tMatrixInv)
      = M.tMatrix * M.sMatrix * (M.tMatrix * M.tMatrixInv) * M.sMatrix * M.tMatrixInv := by
        simp only [Matrix.mul_assoc]
    _ = M.tMatrix * (M.sMatrix ^ 2) * M.tMatrixInv := by
        rw [M.tMatrix_mul_tMatrixInv, mul_one, sq]; simp only [Matrix.mul_assoc]
    _ = M.sMatrix ^ 2 := by
        rw [M.sMatrix_sq, mul_smul_comm, smul_mul_assoc, ← M.chargeConjMatrix_mul_tMatrix,
          Matrix.mul_assoc, M.tMatrix_mul_tMatrixInv, mul_one, ← M.sMatrix_sq]

/-- Cube of $(S C) T = \overline{S} T$: $((S C) T)^3 = \tau^+(\mathcal{M})\, S^2$. -/
theorem conj_sMatrix_mul_tMatrix_pow_three :
    ((M.sMatrix * M.chargeConjMatrix) * M.tMatrix) ^ 3 = M.gaussSumPos • M.sMatrix ^ 2 := by
  rw [M.sMatrix_mul_chargeConjMatrix]
  have h := congrArg (Matrix.map · star) M.sMatrix_mul_tMatrixInv_pow_three
  have hp3 (A : Matrix I I ℂ) : (A ^ 3).map star = (A.map star) ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, matrix_map_star_mul]
  have hcsq : (M.sMatrix ^ 2).map star = M.sMatrix ^ 2 := by
    calc (M.sMatrix ^ 2).map star
        = M.sMatrix * ((M.chargeConjMatrix * M.sMatrix) * M.chargeConjMatrix) := by
          rw [sq, matrix_map_star_mul, ← M.sMatrix_mul_chargeConjMatrix]
          simp only [Matrix.mul_assoc]
      _ = M.sMatrix * (M.sMatrix * (M.chargeConjMatrix * M.chargeConjMatrix)) := by
          rw [M.chargeConjMatrix_mul_sMatrix]; simp only [Matrix.mul_assoc]
      _ = M.sMatrix ^ 2 := by rw [M.chargeConjMatrix_mul_self, mul_one, ← sq]
  rwa [hp3, matrix_map_star_mul, M.map_star_tMatrixInv, matrix_map_star_smul, M.star_gaussSumNeg,
    hcsq] at h

/-- On a self-dual modular fusion ring ($C = I$), $(S T)^3 = \tau^+(\mathcal{M})\, S^2$. -/
theorem sMatrix_mul_tMatrix_pow_three_of_selfDual (hd : ∀ i : I, M.dual i = i) :
    (M.sMatrix * M.tMatrix) ^ 3 = M.gaussSumPos • M.sMatrix ^ 2 := by
  rw [M.sMatrix_mul_tMatrix_pow_three, show M.chargeConjMatrix = 1 by
    ext i j; simp [chargeConjMatrix_apply, hd j, Matrix.one_apply], mul_one]

/-- Gauss-sum product formula: $\tau^+(\mathcal{M}) \tau^-(\mathcal{M}) = D(\mathcal{M})$. -/
theorem gaussSumPos_mul_gaussSumNeg : M.gaussSumPos * M.gaussSumNeg = (M.globalDim : ℂ) := by
  have htst : M.tMatrix * M.sMatrix * M.tMatrix * M.sMatrix * M.tMatrix =
      M.gaussSumPos • M.sMatrix.map star := by
    calc M.tMatrix * M.sMatrix * M.tMatrix * M.sMatrix * M.tMatrix
        = M.tMatrix * (M.sMatrix * M.tMatrix * M.sMatrix) * M.tMatrix := by
          simp only [Matrix.mul_assoc]
      _ = M.gaussSumPos • (M.tMatrix * M.tMatrixInv * M.sMatrix.map star *
            (M.tMatrixInv * M.tMatrix)) := by
          rw [M.sMatrix_mul_tMatrix_mul_sMatrix, mul_smul_comm, smul_mul_assoc]
          simp only [Matrix.mul_assoc]
      _ = M.gaussSumPos • M.sMatrix.map star := by
          rw [M.tMatrix_mul_tMatrixInv, M.tMatrixInv_mul_tMatrix, one_mul, mul_one]
  have hprod : (M.gaussSumNeg * M.gaussSumPos) • M.sMatrix.map star =
      (M.globalDim : ℂ) • M.sMatrix.map star := by
    calc (M.gaussSumNeg * M.gaussSumPos) • M.sMatrix.map star
        = (M.gaussSumNeg • (M.tMatrix * M.sMatrix * M.tMatrix)) * M.sMatrix * M.tMatrix := by
          rw [mul_smul, ← htst]; simp only [smul_mul_assoc, Matrix.mul_assoc]
      _ = M.sMatrix * M.tMatrixInv * (M.sMatrix ^ 2) * M.tMatrix := by
          rw [← M.sMatrix_mul_tMatrixInv_mul_sMatrix, sq]; simp only [Matrix.mul_assoc]
      _ = (M.globalDim : ℂ) • (M.sMatrix * (M.tMatrixInv * M.chargeConjMatrix) * M.tMatrix) := by
          rw [M.sMatrix_sq, mul_smul_comm, smul_mul_assoc]; simp only [Matrix.mul_assoc]
      _ = (M.globalDim : ℂ) • (M.sMatrix * M.chargeConjMatrix * (M.tMatrixInv * M.tMatrix)) := by
          rw [← M.chargeConjMatrix_mul_tMatrixInv]; simp only [Matrix.mul_assoc]
      _ = (M.globalDim : ℂ) • M.sMatrix.map star := by
          rw [M.tMatrixInv_mul_tMatrix, mul_one, M.sMatrix_mul_chargeConjMatrix]
  have hu := congrFun (congrFun hprod M.unit) M.unit
  simp only [Matrix.smul_apply, Matrix.map_apply, M.sMatrix_unit_left, M.qdim_unit,
    Complex.ofReal_one, star_one, smul_eq_mul, mul_one] at hu
  rwa [mul_comm] at hu

/-- The positive Gauss sum $\tau^+(\mathcal{M})$ is nonzero. -/
theorem gaussSumPos_ne_zero : M.gaussSumPos ≠ 0 := fun h ↦
  (Complex.ofReal_ne_zero.mpr M.globalDim_pos.ne')
    (by rw [← M.gaussSumPos_mul_gaussSumNeg, h, zero_mul])

/-- Norm of the positive Gauss sum: $\lvert \tau^+(\mathcal{M})\rvert = \sqrt{D(\mathcal{M})}$. -/
@[simp] theorem norm_gaussSumPos : ‖M.gaussSumPos‖ = Real.sqrt M.globalDim := by
  have hsq : ‖M.gaussSumPos‖ ^ 2 = M.globalDim := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective <| (Complex.mul_conj M.gaussSumPos).symm.trans <| by
      rw [← RCLike.star_def, M.star_gaussSumPos, M.gaussSumPos_mul_gaussSumNeg]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Norm of the negative Gauss sum: $\lvert \tau^-(\mathcal{M})\rvert = \sqrt{D(\mathcal{M})}$. -/
@[simp] theorem norm_gaussSumNeg : ‖M.gaussSumNeg‖ = Real.sqrt M.globalDim := by
  rw [← M.star_gaussSumPos, norm_star, M.norm_gaussSumPos]

/-- Norm of the multiplicative central charge: $\lvert \xi(\mathcal{M})\rvert = 1$. -/
@[simp] theorem norm_centralCharge : ‖M.centralCharge‖ = 1 := by
  rw [centralCharge, norm_div, M.norm_gaussSumPos, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    div_self (Real.sqrt_pos.mpr M.globalDim_pos).ne']

/-- Braiding reversal swaps the positive and negative Gauss sums:
$\tau^+(\mathcal{M}^{\mathrm{rev}}) = \tau^-(\mathcal{M})$. -/
@[simp] theorem gaussSumPos_rev : M.rev.gaussSumPos = M.gaussSumNeg := by
  simp [gaussSumPos, gaussSumNeg, M.star_twist]

/-- Braiding reversal swaps the negative and positive Gauss sums:
$\tau^-(\mathcal{M}^{\mathrm{rev}}) = \tau^+(\mathcal{M})$. -/
@[simp] theorem gaussSumNeg_rev : M.rev.gaussSumNeg = M.gaussSumPos := by
  simp [gaussSumPos, gaussSumNeg, M.star_twist]

end ModularRelations

section DeligneGaussSums

variable {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)

/-- Multiplicativity of the positive Gauss sum under the Deligne product:
$\tau^+(\mathcal{M}_1 \boxtimes \mathcal{M}_2) = \tau^+(\mathcal{M}_1)\,\tau^+(\mathcal{M}_2)$. -/
@[simp] theorem gaussSumPos_deligneProd :
    (M₁.deligneProd M₂).gaussSumPos = M₁.gaussSumPos * M₂.gaussSumPos := by
  simp only [gaussSumPos, deligneProd_qdim, deligneProd_twist, Complex.ofReal_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Multiplicativity of the negative Gauss sum under the Deligne product:
$\tau^-(\mathcal{M}_1 \boxtimes \mathcal{M}_2) = \tau^-(\mathcal{M}_1)\,\tau^-(\mathcal{M}_2)$. -/
@[simp] theorem gaussSumNeg_deligneProd :
    (M₁.deligneProd M₂).gaussSumNeg = M₁.gaussSumNeg * M₂.gaussSumNeg := by
  simp only [gaussSumNeg, deligneProd_qdim, deligneProd_twist, Complex.ofReal_mul, mul_inv]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Multiplicativity of the multiplicative central charge under the Deligne product:
$\xi(\mathcal{M}_1 \boxtimes \mathcal{M}_2) = \xi(\mathcal{M}_1)\,\xi(\mathcal{M}_2)$. -/
@[simp] theorem centralCharge_deligneProd :
    (M₁.deligneProd M₂).centralCharge = M₁.centralCharge * M₂.centralCharge := by
  have hD : (M₁.deligneProd M₂).globalDim = M₁.globalDim * M₂.globalDim := by
    simp only [globalDim_def, deligneProd_qdim, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [centralCharge, centralCharge, centralCharge, gaussSumPos_deligneProd, hD,
    Real.sqrt_mul M₁.globalDim_pos.le, Complex.ofReal_mul, div_mul_div_comm]

end DeligneGaussSums

/-- Self-dual witness on `semion`: $(S T)^3 = \tau^+ S^2$. -/
theorem semion_sMatrix_mul_tMatrix_pow_three :
    (semion.sMatrix * semion.tMatrix) ^ 3 = semion.gaussSumPos • semion.sMatrix ^ 2 :=
  semion.sMatrix_mul_tMatrix_pow_three_of_selfDual (by decide)

/-- Self-dual witness on `fibonacci`: $(S T)^3 = \tau^+ S^2$. -/
theorem fibonacci_sMatrix_mul_tMatrix_pow_three :
    (fibonacci.sMatrix * fibonacci.tMatrix) ^ 3 = fibonacci.gaussSumPos • fibonacci.sMatrix ^ 2 :=
  fibonacci.sMatrix_mul_tMatrix_pow_three_of_selfDual (by decide)

/-- Sharpness counterexample on `chiralZ3` ($1^* = 2 \neq 1$): $(S T)^3 \neq \tau^+ S^2$. -/
theorem chiralZ3_sMatrix_mul_tMatrix_pow_three_ne :
    (chiralZ3.sMatrix * chiralZ3.tMatrix) ^ 3 ≠ chiralZ3.gaussSumPos • chiralZ3.sMatrix ^ 2 := by
  intro h
  have h1 := chiralZ3.sMatrix_mul_tMatrix_pow_three
  rw [h, chiralZ3.sMatrix_sq, smul_mul_assoc, chiralZ3.chargeConjMatrix_mul_self] at h1
  have h2 := congrFun (congrFun h1 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    chargeConjMatrix_apply] at h2
  rw [show chiralZ3.dual 1 = 2 by decide, ite_eq_right (by decide : (1 : ZMod 3) ≠ 2),
    mul_zero, mul_zero] at h2
  exact mul_ne_zero chiralZ3.gaussSumPos_ne_zero
    (Complex.ofReal_ne_zero.mpr chiralZ3.globalDim_pos.ne') h2.symm

end ModularFusionRing

section ModularRealizationTransfer

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [TauCeti.IsFiniteSemisimpleCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)] {e : I ≃ TauCeti.SimpleClasses C}

/-- Along a modular realization `e : I ≃ SimpleClasses C`, `categoricalTwistScalar ℂ C (e i)`
equals `M.twist i`. -/
theorem IsModularRealization.categoricalTwistScalar_eq (h : IsModularRealization M C e) (i : I) :
    let _ : ∀ S : TauCeti.SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr) :=
      fun S ↦ finiteDimensional_hom_of_simple_unit S.repr S.repr
    categoricalTwistScalar ℂ C (e i) = M.twist i := by
  intro _
  exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).mpr (h.map_twist i)

/-- Reindexing the categorical $T$-matrix along `e.symm` recovers `M.tMatrix`. -/
theorem IsModularRealization.reindex_categoricalTMatrix [DecidableEq (TauCeti.SimpleClasses C)]
    (h : IsModularRealization M C e) :
    let _ : ∀ S : TauCeti.SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr) :=
      fun S ↦ finiteDimensional_hom_of_simple_unit S.repr S.repr
    Matrix.reindex e.symm e.symm (categoricalTMatrix ℂ C) = M.tMatrix := by
  intro _
  ext i j; simp [Matrix.reindex_apply, categoricalTMatrix_apply, ModularFusionRing.tMatrix_apply,
    e.injective.eq_iff, h.categoricalTwistScalar_eq]

/-- Transfer of the positive Gauss sum across a modular realization. -/
theorem IsModularRealization.categoricalGaussSumPos_eq [Fintype (TauCeti.SimpleClasses C)]
    (h : IsModularRealization M C e) :
    let _ : ∀ S : TauCeti.SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr) :=
      fun S ↦ finiteDimensional_hom_of_simple_unit S.repr S.repr
    categoricalGaussSumPos ℂ C = M.gaussSumPos := by
  intro _
  rw [categoricalGaussSumPos_def, ModularFusionRing.gaussSumPos_def, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h.map_qdim i, h.categoricalTwistScalar_eq i]

/-- Transfer of the negative Gauss sum across a modular realization. -/
theorem IsModularRealization.categoricalGaussSumNeg_eq [Fintype (TauCeti.SimpleClasses C)]
    (h : IsModularRealization M C e) :
    let _ : ∀ S : TauCeti.SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr) :=
      fun S ↦ finiteDimensional_hom_of_simple_unit S.repr S.repr
    categoricalGaussSumNeg ℂ C = M.gaussSumNeg := by
  intro _
  rw [categoricalGaussSumNeg_def, ModularFusionRing.gaussSumNeg_def, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h.map_qdim i, h.categoricalTwistScalar_eq i]

/-- Product of categorical Gauss sums across a modular realization equals `M.globalDim`. -/
theorem IsModularRealization.categoricalGaussSum_mul [Fintype (TauCeti.SimpleClasses C)]
    (h : IsModularRealization M C e) :
    let _ : ∀ S : TauCeti.SimpleClasses C, FiniteDimensional ℂ (S.repr ⟶ S.repr) :=
      fun S ↦ finiteDimensional_hom_of_simple_unit S.repr S.repr
    categoricalGaussSumPos ℂ C * categoricalGaussSumNeg ℂ C = (M.globalDim : ℂ) := by
  intro _
  rw [h.categoricalGaussSumPos_eq, h.categoricalGaussSumNeg_eq, M.gaussSumPos_mul_gaussSumNeg]

end ModularRealizationTransfer

end CategoryTheory
