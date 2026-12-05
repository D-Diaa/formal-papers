module

public import PaperLib.Analysis.Elasticity.WalpoleProjector

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Tensor Sherman–Morrison Inversion

Dimension-generic major transposition, left double contraction, and rank-one Sherman–Morrison
inversion for fourth-order tensors `FourthOrderTensor ι` on `Matrix ι ι ℝ` equipped with
`Matrix.Norms.Frobenius`:
1. Major-index transposition `Elasticity.majorTranspose` and left double contraction
   `Elasticity.leftApplyMatrix`, together with Frobenius adjointness and outer-product composition
   identities.
2. General fourth-order rank-one update inversion `Elasticity.shermanMorrisonTensor` of
   `β • B + α • outerProd C D` for `tensorComp` and `applyMatrix`.
3. Symmetric-identity specialization `Elasticity.shermanMorrisonSymm` on symmetric matrices.
4. Concrete `Fin 2` non-vacuity and parameter-sharpness witnesses.

## Main declarations

- `Elasticity.majorTranspose`, `Elasticity.leftApplyMatrix`,
  `Elasticity.frobenius_inner_applyMatrix_eq_leftApplyMatrix`,
  `Elasticity.tensorComp_left_outerProd`, `Elasticity.tensorComp_outerProd_right`.
- `Elasticity.shermanMorrisonTensor`, `Elasticity.tensorComp_shermanMorrison_right`,
  `Elasticity.tensorComp_shermanMorrison_left`, `Elasticity.applyMatrix_shermanMorrison_right`,
  `Elasticity.applyMatrix_shermanMorrison_left`.
- `Elasticity.shermanMorrisonSymm`, `Elasticity.shermanMorrisonSymm_eq_of_isSymm`,
  `Elasticity.tensorComp_shermanMorrisonSymm_right`,
  `Elasticity.tensorComp_shermanMorrisonSymm_left`,
  `Elasticity.applyMatrix_shermanMorrisonSymm_right`,
  `Elasticity.applyMatrix_shermanMorrisonSymm_left`.
- `Elasticity.shermanMorrisonSymm_fin2_witness`,
  `Elasticity.shermanMorrisonSymm_sharp_beta_zero_fin2`,
  `Elasticity.shermanMorrisonSymm_sharp_det_zero_fin2`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

section FrobeniusHelpers

private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma sum_comm_2_2 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ k : ι, ∑ l : ι, ∑ p : ι, ∑ q : ι, f k l p q =
      ∑ p : ι, ∑ q : ι, ∑ k : ι, ∑ l : ι, f k l p q := by
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end FrobeniusHelpers

/-! ### 1. Major Transposition and Left Double Contraction -/

section MajorTransposeDef
variable {ι : Type*}

/-- Major-index transpose `Cᵀ_{ijkl} = C_{klij}` of a fourth-order tensor `C`. -/
def majorTranspose (C : FourthOrderTensor ι) : FourthOrderTensor ι := fun i j k l ↦ C k l i j

theorem majorTranspose_def (C : FourthOrderTensor ι) :
    majorTranspose C = fun i j k l ↦ C k l i j := by rfl

@[simp, grind =] theorem majorTranspose_apply (C : FourthOrderTensor ι) (i j k l : ι) :
    majorTranspose C i j k l = C k l i j := by rfl

@[simp, grind =] theorem majorTranspose_majorTranspose (C : FourthOrderTensor ι) :
    majorTranspose (majorTranspose C) = C := by rfl

theorem majorTranspose_eq_self_iff {C : FourthOrderTensor ι} :
    majorTranspose C = C ↔ HasMajorSymm C := by
  rw [hasMajorSymm_iff]
  exact ⟨fun h i j k l ↦ congrFun (congrFun (congrFun (congrFun h i) j) k) l,
    fun h ↦ funext fun i ↦ funext fun j ↦ funext fun k ↦ funext fun l ↦ h i j k l⟩

/-- Major transposition swaps factors of an outer product `(A ⊗ B)ᵀ = B ⊗ A`. -/
theorem majorTranspose_outerProd (A B : Matrix ι ι ℝ) :
    majorTranspose (outerProd A B) = outerProd B A := by
  funext i j k l; simp only [majorTranspose_apply, outerProd_apply, mul_comm]

/-- Major transposition preserves minor index symmetries. -/
theorem hasMinorSymm_majorTranspose {C : FourthOrderTensor ι} (hC : HasMinorSymm C) :
    HasMinorSymm (majorTranspose C) := by
  rw [hasMinorSymm_iff] at hC ⊢; exact fun i j k l ↦ ⟨(hC k l i j).2, (hC k l i j).1⟩

end MajorTransposeDef

section ShermanMorrisonGeneral
variable {ι : Type*} [Fintype ι]

/-- Major transposition reverses double-contraction composition `(A : B)ᵀ = Bᵀ : Aᵀ`. -/
theorem majorTranspose_tensorComp (A B : FourthOrderTensor ι) :
    majorTranspose (tensorComp A B) = tensorComp (majorTranspose B) (majorTranspose A) := by
  funext i j k l; simp only [majorTranspose_apply, tensorComp_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Left double contraction `(D : C)_{kl} = applyMatrix (majorTranspose C) D`. -/
def leftApplyMatrix (C : FourthOrderTensor ι) (D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  applyMatrix (majorTranspose C) D

theorem leftApplyMatrix_def (C : FourthOrderTensor ι) (D : Matrix ι ι ℝ) :
    leftApplyMatrix C D = applyMatrix (majorTranspose C) D := by rfl

@[simp, grind =] theorem leftApplyMatrix_apply (C : FourthOrderTensor ι) (D : Matrix ι ι ℝ)
    (i j : ι) : leftApplyMatrix C D i j = ∑ k : ι, ∑ l : ι, C k l i j * D k l := by
  simp only [leftApplyMatrix_def, applyMatrix_apply, majorTranspose_apply]

/-- Under major symmetry, left double contraction coincides with right double contraction. -/
@[grind =] theorem leftApplyMatrix_eq_applyMatrix_of_hasMajorSymm {C : FourthOrderTensor ι}
    (hC : HasMajorSymm C) (D : Matrix ι ι ℝ) : leftApplyMatrix C D = applyMatrix C D := by
  rw [leftApplyMatrix_def, majorTranspose_eq_self_iff.mpr hC]

/-- Left double contraction against an outer product: `M : (A ⊗ B) = ⟪A, M⟫_ℝ • B`. -/
theorem leftApplyMatrix_outerProd (A B M : Matrix ι ι ℝ) :
    leftApplyMatrix (outerProd A B) M = ⟪A, M⟫_ℝ • B := by
  rw [leftApplyMatrix_def, majorTranspose_outerProd, applyMatrix_outerProd]

/-- Left double contraction along a tensor composition reverses order. -/
theorem leftApplyMatrix_tensorComp (A B : FourthOrderTensor ι) (D : Matrix ι ι ℝ) :
    leftApplyMatrix (tensorComp A B) D = leftApplyMatrix B (leftApplyMatrix A D) := by
  rw [leftApplyMatrix_def, majorTranspose_tensorComp, applyMatrix_tensorComp,
    ← leftApplyMatrix_def, ← leftApplyMatrix_def]

/-- Left double contraction against a minor-symmetric tensor returns a symmetric matrix. -/
theorem isSymm_leftApplyMatrix_of_hasMinorSymm {C : FourthOrderTensor ι} (hC : HasMinorSymm C)
    (D : Matrix ι ι ℝ) : (leftApplyMatrix C D).IsSymm :=
  isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_majorTranspose hC) D

/-- Adjointness of double contraction: `⟪D, applyMatrix C M⟫_ℝ = ⟪leftApplyMatrix C D, M⟫_ℝ`. -/
theorem frobenius_inner_applyMatrix_eq_leftApplyMatrix (C : FourthOrderTensor ι)
    (D M : Matrix ι ι ℝ) : ⟪D, applyMatrix C M⟫_ℝ = ⟪leftApplyMatrix C D, M⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, applyMatrix_apply, leftApplyMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_2_2]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Left composition of a fourth-order tensor with an outer product: `B : (A ⊗ E) = (B : A) ⊗ E`.
-/
theorem tensorComp_left_outerProd (B : FourthOrderTensor ι) (A E : Matrix ι ι ℝ) :
    tensorComp B (outerProd A E) = outerProd (applyMatrix B A) E := by
  funext i j k l
  simp only [tensorComp_apply, outerProd_apply, applyMatrix_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Right composition of an outer product with a fourth-order tensor:
`(C ⊗ D) : B = C ⊗ (D : B)`. -/
theorem tensorComp_outerProd_right (C D : Matrix ι ι ℝ) (B : FourthOrderTensor ι) :
    tensorComp (outerProd C D) B = outerProd C (leftApplyMatrix B D) := by
  funext i j k l
  simp only [tensorComp_apply, outerProd_apply, leftApplyMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-! ### 2. General Fourth-Order Sherman–Morrison Inversion -/

/-- Fourth-order Sherman–Morrison rank-one inverse of `β • B + α • outerProd C D` given `BInv`. -/
noncomputable def shermanMorrisonTensor (BInv : FourthOrderTensor ι) (α β : ℝ)
    (C D : Matrix ι ι ℝ) : FourthOrderTensor ι :=
  β⁻¹ • BInv - (α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) •
    outerProd (applyMatrix BInv C) (leftApplyMatrix BInv D)

theorem shermanMorrisonTensor_def (BInv : FourthOrderTensor ι) (α β : ℝ) (C D : Matrix ι ι ℝ) :
    shermanMorrisonTensor BInv α β C D = β⁻¹ • BInv -
      (α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) •
        outerProd (applyMatrix BInv C) (leftApplyMatrix BInv D) := by rfl

@[simp, grind =] theorem shermanMorrisonTensor_apply (BInv : FourthOrderTensor ι) (α β : ℝ)
    (C D : Matrix ι ι ℝ) (i j k l : ι) :
    shermanMorrisonTensor BInv α β C D i j k l = β⁻¹ * BInv i j k l -
      (α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) *
        (applyMatrix BInv C i j * leftApplyMatrix BInv D k l) := by
  simp only [shermanMorrisonTensor_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply]

/-- If `BInv` has minor symmetries, then `shermanMorrisonTensor BInv α β C D` also has minor
symmetries. -/
theorem hasMinorSymm_shermanMorrisonTensor {BInv : FourthOrderTensor ι} (hB : HasMinorSymm BInv)
    (α β : ℝ) (C D : Matrix ι ι ℝ) : HasMinorSymm (shermanMorrisonTensor BInv α β C D) :=
  hasMinorSymm_sub (hasMinorSymm_smul _ hB) (hasMinorSymm_smul _ (hasMinorSymm_outerProd
    (isSymm_applyMatrix_of_hasMinorSymm hB C) (isSymm_leftApplyMatrix_of_hasMinorSymm hB D)))

private lemma sm_ring_right {α β s x y : ℝ} (hβ : β ≠ 0) (hdet : β + α * s ≠ 0) :
    β * (β⁻¹ * x) - β * (α / (β ^ 2 + α * β * s) * y) +
      (α * (β⁻¹ * y) - α * (α / (β ^ 2 + α * β * s) * (s * y))) = x := by
  have hden : β ^ 2 + α * β * s ≠ 0 := by
    rw [show β ^ 2 + α * β * s = β * (β + α * s) by ring]; exact mul_ne_zero hβ hdet
  field_simp [hβ, hden]; ring

private lemma sm_ring_left {α β s x y : ℝ} (hβ : β ≠ 0) (hdet : β + α * s ≠ 0) :
    β⁻¹ * (β * x + α * y) - α / (β ^ 2 + α * β * s) * (β * y + α * (s * y)) = x := by
  have hden : β ^ 2 + α * β * s ≠ 0 := by
    rw [show β ^ 2 + α * β * s = β * (β + α * s) by ring]; exact mul_ne_zero hβ hdet
  field_simp [hβ, hden]; ring

/-- **Right fourth-order Sherman–Morrison inversion** for `tensorComp`. -/
theorem tensorComp_shermanMorrison_right {B BInv P : FourthOrderTensor ι} {α β : ℝ}
    {C D : Matrix ι ι ℝ} (hcomp : tensorComp B BInv = P)
    (hC : applyMatrix B (applyMatrix BInv C) = C) (hβ : β ≠ 0)
    (hdet : β + α * ⟪D, applyMatrix BInv C⟫_ℝ ≠ 0) :
    tensorComp (β • B + α • outerProd C D) (shermanMorrisonTensor BInv α β C D) = P := by
  have h1 : tensorComp (β • B + α • outerProd C D) (shermanMorrisonTensor BInv α β C D) =
      β • β⁻¹ • P - β • (α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) •
        outerProd C (leftApplyMatrix BInv D) +
      (α • β⁻¹ • outerProd C (leftApplyMatrix BInv D) -
        α • (α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) •
          ⟪D, applyMatrix BInv C⟫_ℝ • outerProd C (leftApplyMatrix BInv D)) := by
    rw [shermanMorrisonTensor_def, tensorComp_add_left, tensorComp_sub_right,
      tensorComp_sub_right, tensorComp_smul_left, tensorComp_smul_left, tensorComp_smul_left,
      tensorComp_smul_left, tensorComp_smul_right, tensorComp_smul_right, tensorComp_smul_right,
      tensorComp_smul_right, hcomp, tensorComp_left_outerProd, hC, tensorComp_outerProd_right,
      tensorComp_outerProd]
  rw [h1]; funext i j k l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply]
  exact sm_ring_right hβ hdet

/-- **Left fourth-order Sherman–Morrison inversion** for `tensorComp`. -/
theorem tensorComp_shermanMorrison_left {B BInv P : FourthOrderTensor ι} {α β : ℝ}
    {C D : Matrix ι ι ℝ} (hcomp : tensorComp BInv B = P)
    (hD : leftApplyMatrix B (leftApplyMatrix BInv D) = D) (hβ : β ≠ 0)
    (hdet : β + α * ⟪D, applyMatrix BInv C⟫_ℝ ≠ 0) :
    tensorComp (shermanMorrisonTensor BInv α β C D) (β • B + α • outerProd C D) = P := by
  have hVC : ⟪leftApplyMatrix BInv D, C⟫_ℝ = ⟪D, applyMatrix BInv C⟫_ℝ :=
    (frobenius_inner_applyMatrix_eq_leftApplyMatrix BInv D C).symm
  have h1 : tensorComp (shermanMorrisonTensor BInv α β C D) (β • B + α • outerProd C D) =
      β⁻¹ • β • P + β⁻¹ • α • outerProd (applyMatrix BInv C) D -
        ((α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) •
          β • outerProd (applyMatrix BInv C) D +
        (α / (β ^ 2 + α * β * ⟪D, applyMatrix BInv C⟫_ℝ)) •
          α • ⟪D, applyMatrix BInv C⟫_ℝ • outerProd (applyMatrix BInv C) D) := by
    rw [shermanMorrisonTensor_def, tensorComp_sub_left, tensorComp_add_right,
      tensorComp_add_right, tensorComp_smul_left, tensorComp_smul_left, tensorComp_smul_left,
      tensorComp_smul_left, tensorComp_smul_right, tensorComp_smul_right, tensorComp_smul_right,
      tensorComp_smul_right, hcomp, tensorComp_left_outerProd, tensorComp_outerProd_right, hD,
      tensorComp_outerProd, hVC]
  rw [h1]; funext i j k l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply]
  rw [← mul_add, ← mul_add]
  exact sm_ring_left hβ hdet

/-- Right Sherman–Morrison action identity on any matrix `M` fixed by `B : BInv`. -/
theorem applyMatrix_shermanMorrison_right {B BInv : FourthOrderTensor ι} {α β : ℝ}
    {C D M : Matrix ι ι ℝ} (hC : applyMatrix B (applyMatrix BInv C) = C)
    (hM : applyMatrix B (applyMatrix BInv M) = M) (hβ : β ≠ 0)
    (hdet : β + α * ⟪D, applyMatrix BInv C⟫_ℝ ≠ 0) :
    applyMatrix (β • B + α • outerProd C D)
      (applyMatrix (shermanMorrisonTensor BInv α β C D) M) = M := by
  let s := ⟪D, applyMatrix BInv C⟫_ℝ; let c := α / (β ^ 2 + α * β * s)
  have hVM : ⟪leftApplyMatrix BInv D, M⟫_ℝ = ⟪D, applyMatrix BInv M⟫_ℝ :=
    (frobenius_inner_applyMatrix_eq_leftApplyMatrix BInv D M).symm
  have h1 : applyMatrix (shermanMorrisonTensor BInv α β C D) M =
      β⁻¹ • applyMatrix BInv M - (c * ⟪D, applyMatrix BInv M⟫_ℝ) • applyMatrix BInv C := by
    rw [shermanMorrisonTensor_def, applyMatrix_sub_left, applyMatrix_smul_left,
      applyMatrix_smul_left, applyMatrix_outerProd, hVM, smul_smul]
  rw [h1, applyMatrix_add_left, applyMatrix_smul_left, applyMatrix_smul_left,
    applyMatrix_sub_right, applyMatrix_smul_right, applyMatrix_smul_right, hM, hC,
    applyMatrix_outerProd, inner_sub_right, frobenius_inner_smul_right_real,
    frobenius_inner_smul_right_real]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc β * (β⁻¹ * M i j - c * ⟪D, applyMatrix BInv M⟫_ℝ * C i j) +
        α * ((β⁻¹ * ⟪D, applyMatrix BInv M⟫_ℝ - c * ⟪D, applyMatrix BInv M⟫_ℝ * s) * C i j)
      = β * (β⁻¹ * M i j) - β * (c * (⟪D, applyMatrix BInv M⟫_ℝ * C i j)) +
          (α * (β⁻¹ * (⟪D, applyMatrix BInv M⟫_ℝ * C i j)) -
            α * (c * (s * (⟪D, applyMatrix BInv M⟫_ℝ * C i j)))) := by ring
    _ = M i j := sm_ring_right hβ hdet

/-- Left Sherman–Morrison action identity on any matrix `M` fixed by `BInv : B`. -/
theorem applyMatrix_shermanMorrison_left {B BInv : FourthOrderTensor ι} {α β : ℝ}
    {C D M : Matrix ι ι ℝ} (hD : leftApplyMatrix B (leftApplyMatrix BInv D) = D)
    (hM : applyMatrix BInv (applyMatrix B M) = M) (hβ : β ≠ 0)
    (hdet : β + α * ⟪D, applyMatrix BInv C⟫_ℝ ≠ 0) :
    applyMatrix (shermanMorrisonTensor BInv α β C D)
      (applyMatrix (β • B + α • outerProd C D) M) = M := by
  let s := ⟪D, applyMatrix BInv C⟫_ℝ; let c := α / (β ^ 2 + α * β * s)
  have hVB : ⟪leftApplyMatrix BInv D, applyMatrix B M⟫_ℝ = ⟪D, M⟫_ℝ := by
    rw [frobenius_inner_applyMatrix_eq_leftApplyMatrix, hD]
  have hVC : ⟪leftApplyMatrix BInv D, C⟫_ℝ = s :=
    (frobenius_inner_applyMatrix_eq_leftApplyMatrix BInv D C).symm
  have h1 : applyMatrix (β • B + α • outerProd C D) M =
      β • applyMatrix B M + (α * ⟪D, M⟫_ℝ) • C := by
    rw [applyMatrix_add_left, applyMatrix_smul_left, applyMatrix_smul_left, applyMatrix_outerProd,
      smul_smul]
  rw [h1, shermanMorrisonTensor_def, applyMatrix_sub_left, applyMatrix_smul_left,
    applyMatrix_smul_left, applyMatrix_add_right, applyMatrix_smul_right,
    applyMatrix_smul_right, hM, applyMatrix_outerProd, inner_add_right,
    frobenius_inner_smul_right_real, frobenius_inner_smul_right_real, hVB, hVC]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc β⁻¹ * (β * M i j + α * ⟪D, M⟫_ℝ * applyMatrix BInv C i j) -
        c * ((β * ⟪D, M⟫_ℝ + α * ⟪D, M⟫_ℝ * s) * applyMatrix BInv C i j)
      = β⁻¹ * (β * M i j + α * (⟪D, M⟫_ℝ * applyMatrix BInv C i j)) -
          c * (β * (⟪D, M⟫_ℝ * applyMatrix BInv C i j) +
            α * (s * (⟪D, M⟫_ℝ * applyMatrix BInv C i j))) := by ring
    _ = M i j := sm_ring_left hβ hdet

end ShermanMorrisonGeneral

/-! ### 3. Symmetric-Identity Specialization -/

section ShermanMorrisonSymm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric-identity specialization `shermanMorrisonTensor symmIdentity α β C D`. -/
noncomputable def shermanMorrisonSymm (α β : ℝ) (C D : Matrix ι ι ℝ) : FourthOrderTensor ι :=
  shermanMorrisonTensor symmIdentity α β C D

theorem shermanMorrisonSymm_def (α β : ℝ) (C D : Matrix ι ι ℝ) :
    shermanMorrisonSymm α β C D = shermanMorrisonTensor symmIdentity α β C D := by rfl

@[simp, grind =] theorem shermanMorrisonSymm_apply (α β : ℝ) (C D : Matrix ι ι ℝ)
    (i j k l : ι) : shermanMorrisonSymm α β C D i j k l =
      shermanMorrisonTensor symmIdentity α β C D i j k l := by rfl

/-- Explicit symmetric-tensor Sherman–Morrison formula when `C` and `D` are symmetric. -/
theorem shermanMorrisonSymm_eq_of_isSymm (α β : ℝ) {C D : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hD : D.IsSymm) : shermanMorrisonSymm α β C D =
      β⁻¹ • symmIdentity - (α / (β ^ 2 + α * β * ⟪D, C⟫_ℝ)) • outerProd C D := by
  rw [shermanMorrisonSymm_def, shermanMorrisonTensor_def,
    leftApplyMatrix_eq_applyMatrix_of_hasMajorSymm hasMajorSymm_symmIdentity,
    applyMatrix_symmIdentity_of_isSymm hC, applyMatrix_symmIdentity_of_isSymm hD]

/-- `shermanMorrisonSymm α β C D` always satisfies minor index symmetries. -/
theorem hasMinorSymm_shermanMorrisonSymm (α β : ℝ) (C D : Matrix ι ι ℝ) :
    HasMinorSymm (shermanMorrisonSymm α β C D) :=
  hasMinorSymm_shermanMorrisonTensor hasMinorSymm_symmIdentity α β C D

/-- When `C` is symmetric, the self-outer-product specialization `shermanMorrisonSymm α β C C`
satisfies major index symmetry. -/
theorem hasMajorSymm_shermanMorrisonSymm_self (α β : ℝ) {C : Matrix ι ι ℝ} (hC : C.IsSymm) :
    HasMajorSymm (shermanMorrisonSymm α β C C) := by
  rw [shermanMorrisonSymm_eq_of_isSymm α β hC hC]
  exact hasMajorSymm_sub (hasMajorSymm_smul _ hasMajorSymm_symmIdentity)
    (hasMajorSymm_smul _ (hasMajorSymm_outerProd_self C))

/-- Right symmetric-tensor Sherman–Morrison composition identity for `symmIdentity`. -/
theorem tensorComp_shermanMorrisonSymm_right {α β : ℝ} {C D : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hβ : β ≠ 0) (hdet : β + α * ⟪D, C⟫_ℝ ≠ 0) :
    tensorComp (β • symmIdentity + α • outerProd C D) (shermanMorrisonSymm α β C D) =
      symmIdentity := by
  have hC' : applyMatrix symmIdentity (applyMatrix symmIdentity C) = C := by
    simp_rw [applyMatrix_symmIdentity_of_isSymm hC]
  have hdet' : β + α * ⟪D, applyMatrix symmIdentity C⟫_ℝ ≠ 0 := by
    rwa [applyMatrix_symmIdentity_of_isSymm hC]
  exact tensorComp_shermanMorrison_right tensorComp_symmIdentity_self hC' hβ hdet'

/-- Left symmetric-tensor Sherman–Morrison composition identity for `symmIdentity`. -/
theorem tensorComp_shermanMorrisonSymm_left {α β : ℝ} {C D : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hD : D.IsSymm) (hβ : β ≠ 0) (hdet : β + α * ⟪D, C⟫_ℝ ≠ 0) :
    tensorComp (shermanMorrisonSymm α β C D) (β • symmIdentity + α • outerProd C D) =
      symmIdentity := by
  have hD' : leftApplyMatrix symmIdentity (leftApplyMatrix symmIdentity D) = D := by
    simp_rw [leftApplyMatrix_eq_applyMatrix_of_hasMajorSymm hasMajorSymm_symmIdentity,
      applyMatrix_symmIdentity_of_isSymm hD]
  have hdet' : β + α * ⟪D, applyMatrix symmIdentity C⟫_ℝ ≠ 0 := by
    rwa [applyMatrix_symmIdentity_of_isSymm hC]
  exact tensorComp_shermanMorrison_left tensorComp_symmIdentity_self hD' hβ hdet'

/-- Right symmetric-tensor Sherman–Morrison inversion for symmetric `C, M`. -/
theorem applyMatrix_shermanMorrisonSymm_right {α β : ℝ} {C D M : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hM : M.IsSymm) (hβ : β ≠ 0) (hdet : β + α * ⟪D, C⟫_ℝ ≠ 0) :
    applyMatrix (β • symmIdentity + α • outerProd C D)
      (applyMatrix (shermanMorrisonSymm α β C D) M) = M := by
  rw [← applyMatrix_tensorComp, tensorComp_shermanMorrisonSymm_right hC hβ hdet,
    applyMatrix_symmIdentity_of_isSymm hM]

/-- Left symmetric-tensor Sherman–Morrison inversion for symmetric `C, D, M`. -/
theorem applyMatrix_shermanMorrisonSymm_left {α β : ℝ} {C D M : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hD : D.IsSymm) (hM : M.IsSymm) (hβ : β ≠ 0)
    (hdet : β + α * ⟪D, C⟫_ℝ ≠ 0) :
    applyMatrix (shermanMorrisonSymm α β C D)
      (applyMatrix (β • symmIdentity + α • outerProd C D) M) = M := by
  rw [← applyMatrix_tensorComp, tensorComp_shermanMorrisonSymm_left hC hD hβ hdet,
    applyMatrix_symmIdentity_of_isSymm hM]

end ShermanMorrisonSymm

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma isSymm_fin2_witness_C : (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isSymm_fin2_witness_D : (Matrix.of ![![(0 : ℝ), 1], ![1, 1]]).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma inner_fin2_witness_DC :
    ⟪Matrix.of ![![(0 : ℝ), 1], ![1, 1]], Matrix.of ![![(1 : ℝ), 1], ![1, 0]]⟫_ℝ = 2 := by
  rw [frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_two]; norm_num

/-- Non-vacuity witness for `shermanMorrisonSymm` on non-diagonal symmetric `Fin 2` matrices. -/
theorem shermanMorrisonSymm_fin2_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 3]]
    applyMatrix ((2 : ℝ) • symmIdentity + (1 : ℝ) • outerProd C D)
        (applyMatrix (shermanMorrisonSymm 1 2 C D) M) = M ∧
      applyMatrix (shermanMorrisonSymm 1 2 C D)
        (applyMatrix ((2 : ℝ) • symmIdentity + (1 : ℝ) • outerProd C D) M) = M ∧
      applyMatrix (shermanMorrisonSymm 1 2 C D) M ≠ 0 := by
  intro C D M
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hdet : (2 : ℝ) + 1 * ⟪D, C⟫_ℝ ≠ 0 := by rw [inner_fin2_witness_DC]; norm_num
  refine ⟨applyMatrix_shermanMorrisonSymm_right isSymm_fin2_witness_C hM (by norm_num) hdet,
    applyMatrix_shermanMorrisonSymm_left isSymm_fin2_witness_C isSymm_fin2_witness_D hM
      (by norm_num) hdet, ?_⟩
  intro h0
  have h1 := congrArg (applyMatrix ((2 : ℝ) • symmIdentity + (1 : ℝ) • outerProd C D)) h0
  rw [applyMatrix_shermanMorrisonSymm_right isSymm_fin2_witness_C hM (by norm_num) hdet,
    applyMatrix_zero_right] at h1
  have h100 := congrFun (congrFun h1 0) 0; simp [M] at h100

/-- Sharpness of `β ≠ 0` in `shermanMorrisonSymm`: rank-one `outerProd C D` is non-invertible. -/
theorem shermanMorrisonSymm_sharp_beta_zero_fin2 :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    ¬ ∃ T : FourthOrderTensor (Fin 2), ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm →
        applyMatrix ((0 : ℝ) • symmIdentity + 1 • outerProd C D) (applyMatrix T M) = M := by
  intro C D ⟨T, hT⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have heq := hT M hM; rw [zero_smul, zero_add, one_smul, applyMatrix_outerProd] at heq
  have h11 := congrFun (congrFun heq 1) 1; simp [C, M] at h11

/-- Sharpness of `β + α * ⟪D, C⟫_ℝ ≠ 0` in `shermanMorrisonSymm`. -/
theorem shermanMorrisonSymm_sharp_det_zero_fin2 :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    (2 : ℝ) + (-1 : ℝ) * ⟪D, C⟫_ℝ = 0 ∧
      (¬ ∃ T : FourthOrderTensor (Fin 2), ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        M.IsSymm →
          applyMatrix ((2 : ℝ) • symmIdentity + (-1 : ℝ) • outerProd C D)
            (applyMatrix T M) = M) ∧
      (¬ ∃ T : FourthOrderTensor (Fin 2), ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        M.IsSymm →
          applyMatrix T
            (applyMatrix ((2 : ℝ) • symmIdentity + (-1 : ℝ) • outerProd C D) M) = M) := by
  intro C D
  have hsing : (2 : ℝ) + (-1 : ℝ) * ⟪D, C⟫_ℝ = 0 := by rw [inner_fin2_witness_DC]; norm_num
  refine ⟨hsing, ?_, ?_⟩
  · rintro ⟨T, hT⟩
    have hinner := congrArg (fun X ↦ ⟪D, X⟫_ℝ) (hT D isSymm_fin2_witness_D)
    rw [applyMatrix_add_left, applyMatrix_smul_left, applyMatrix_smul_left,
      applyMatrix_outerProd, inner_add_right, frobenius_inner_smul_right_real,
      frobenius_inner_smul_right_real, frobenius_inner_smul_right_real,
      frobenius_inner_applyMatrix_eq_leftApplyMatrix,
      leftApplyMatrix_eq_applyMatrix_of_hasMajorSymm hasMajorSymm_symmIdentity,
      applyMatrix_symmIdentity_of_isSymm isSymm_fin2_witness_D, inner_fin2_witness_DC]
      at hinner
    have hDD : ⟪D, D⟫_ℝ = 3 := by
      rw [frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_two, D]; norm_num
    rw [hDD] at hinner; linarith
  · rintro ⟨T, hT⟩
    have heq := hT C isSymm_fin2_witness_C
    rw [applyMatrix_add_left, applyMatrix_smul_left, applyMatrix_smul_left,
      applyMatrix_symmIdentity_of_isSymm isSymm_fin2_witness_C, applyMatrix_outerProd,
      inner_fin2_witness_DC, smul_smul, ← add_smul,
      show (2 : ℝ) + (-1 : ℝ) * 2 = 0 by norm_num, zero_smul, applyMatrix_zero_right] at heq
    have h00 := congrFun (congrFun heq 0) 0; simp [C] at h00

end Witnesses

end Elasticity
