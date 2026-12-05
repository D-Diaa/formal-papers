/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.TensorProduct.TProduct
public import PaperLib.LinearAlgebra.TubalTensor.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Third-Order Tensor Tubal Product Algebra, Slice Separability, and Adjoint Bounds

Algebraic, metric, and dimension-reduction theory of third-order Euclidean tensors
`Matrix.ThirdOrderTensor 𝕜 N₁ N₂ N₃ := EuclideanSpace 𝕜 (Fin N₁ × Fin N₂ × Fin N₃)` equipped with
the Kilmer–Martin tubal product (`tProd`) induced by rectangular block-circulant matricization
along the third mode, proved under standard Lean axioms.

## Main declarations

- **Coordinates, slices, and fibers**: `Matrix.ThirdOrderTensor`,
  `Matrix.ThirdOrderTensor.entry`, `Matrix.ThirdOrderTensor.ofFn`,
  `Matrix.ThirdOrderTensor.frontalSlice`, `Matrix.ThirdOrderTensor.ofFrontalSlices`,
  `Matrix.ThirdOrderTensor.horizSlice`, `Matrix.ThirdOrderTensor.ofHorizSlices`,
  `Matrix.ThirdOrderTensor.lateralSlice`, `Matrix.ThirdOrderTensor.tubeFiber`.
- **Matricization, unfolding, adjoint, tubal product, and identity**:
  `Matrix.ThirdOrderTensor.bcirc`, `Matrix.ThirdOrderTensor.unfold`,
  `Matrix.ThirdOrderTensor.fold`, `Matrix.ThirdOrderTensor.unfoldLinearIsometryEquiv`,
  `Matrix.ThirdOrderTensor.tConjTranspose`, `Matrix.ThirdOrderTensor.tTranspose`,
  `Matrix.ThirdOrderTensor.tProd`, `Matrix.ThirdOrderTensor.tIdentity`,
  `Matrix.ThirdOrderTensor.bcirc_tProd`, `Matrix.ThirdOrderTensor.unfold_tProd`,
  `Matrix.ThirdOrderTensor.bcirc_tConjTranspose`, `Matrix.ThirdOrderTensor.tProd_assoc`,
  `Matrix.ThirdOrderTensor.tConjTranspose_tProd`, `Matrix.ThirdOrderTensor.tIdentity_tProd`,
  `Matrix.ThirdOrderTensor.tProd_tIdentity`.
- **Mode separability, squeeze isometries, adjointness, and sharpness**:
  `Matrix.ThirdOrderTensor.horizSlice_tProd`,
  `Matrix.ThirdOrderTensor.sum_norm_sq_horizSlice_tProd`,
  `Matrix.ThirdOrderTensor.tProd_ofHorizSlices_single`,
  `Matrix.ThirdOrderTensor.tProd_eq_sum_lateralSlice_horizSlice`,
  `Matrix.ThirdOrderTensor.squeezeMode3`, `Matrix.ThirdOrderTensor.squeezeVec`,
  `Matrix.ThirdOrderTensor.squeezeTube`, `Matrix.ThirdOrderTensor.squeezeMode1`,
  `Matrix.ThirdOrderTensor.squeezeMode2`, `Matrix.ThirdOrderTensor.inner_tProd_left`,
  `Matrix.ThirdOrderTensor.real_inner_tProd_left`, `Matrix.ThirdOrderTensor.norm_sq_bcirc`,
  `Matrix.ThirdOrderTensor.norm_tProd_le`, `Matrix.ThirdOrderTensor.norm_tProd_sharpness_fin2`.
- **Canonical bridges**: `Matrix.ThirdOrderTensor.toTProductEquiv`,
  `Matrix.ThirdOrderTensor.toTubalTensorEquiv`, `Matrix.ThirdOrderTensor.toTProductEquiv_tProd`,
  `Matrix.ThirdOrderTensor.toTProductEquiv_tTranspose`,
  `Matrix.ThirdOrderTensor.toTProductEquiv_tIdentity`,
  `Matrix.ThirdOrderTensor.toTubalTensorEquiv_tProd`,
  `Matrix.ThirdOrderTensor.toTubalTensorEquiv_tConjTranspose`,
  `Matrix.ThirdOrderTensor.toTubalTensorEquiv_tTranspose`,
  `Matrix.ThirdOrderTensor.toTubalTensorEquiv_tIdentity`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-- A third-order Euclidean tensor of dimensions `N₁ × N₂ × N₃` over scalar type `𝕜`, modeled as
`EuclideanSpace 𝕜 (Fin N₁ × Fin N₂ × Fin N₃)` equipped with the Euclidean (Frobenius) `L²` inner
product and norm. -/
abbrev ThirdOrderTensor (𝕜 : Type*) (N₁ N₂ N₃ : ℕ) :=
  EuclideanSpace 𝕜 (Fin N₁ × Fin N₂ × Fin N₃)

namespace ThirdOrderTensor

private lemma frobenius_norm_sq_eq_sum {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (M : Matrix m n α) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-! ### 1. Coordinates, inner product, and Frobenius norm -/

section Coordinates
variable {𝕜 : Type*} {N₁ N₂ N₃ : ℕ}

/-- Extract the `(i, j, k)` scalar coordinate of `A : ThirdOrderTensor 𝕜 N₁ N₂ N₃`. -/
def entry (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) : 𝕜 :=
  A.ofLp (i, j, k)

theorem entry_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    A.entry i j k = A.ofLp (i, j, k) := rfl

/-- Construct a third-order tensor from its coordinate function `Fin N₁ → Fin N₂ → Fin N₃ → 𝕜`. -/
def ofFn (f : Fin N₁ → Fin N₂ → Fin N₃ → 𝕜) : ThirdOrderTensor 𝕜 N₁ N₂ N₃ :=
  WithLp.toLp 2 (fun p ↦ f p.1 p.2.1 p.2.2)

theorem ofFn_def (f : Fin N₁ → Fin N₂ → Fin N₃ → 𝕜) :
    ofFn f = WithLp.toLp 2 (fun p ↦ f p.1 p.2.1 p.2.2) := rfl

/-- Coordinate extensionality for third-order tensors. -/
theorem ext {A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃}
    (h : ∀ (i : Fin N₁) (j : Fin N₂) (k : Fin N₃), A.entry i j k = B.entry i j k) : A = B := by
  apply PiLp.ext; rintro ⟨i, j, k⟩; exact h i j k

@[simp, grind =] theorem entry_ofFn (f : Fin N₁ → Fin N₂ → Fin N₃ → 𝕜)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) : (ofFn f).entry i j k = f i j k := rfl

@[simp] theorem ofFn_entry (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : ofFn A.entry = A := by
  apply ThirdOrderTensor.ext; intro i j k; rfl

@[simp, grind =] theorem entry_smul {R : Type*} [SMul R 𝕜]
    (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (c • A).entry i j k = c • A.entry i j k := rfl

section AddGroup
variable [AddCommGroup 𝕜]

@[simp, grind =] theorem entry_zero (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃).entry i j k = 0 := rfl

@[simp, grind =] theorem entry_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (A + B).entry i j k = A.entry i j k + B.entry i j k := rfl

@[simp, grind =] theorem entry_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (A - B).entry i j k = A.entry i j k - B.entry i j k := rfl

@[simp, grind =] theorem entry_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) : (-A).entry i j k = -A.entry i j k := rfl

@[simp] theorem entry_sum {ι : Type*} (s : Finset ι) (f : ι → ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (∑ x ∈ s, f x).entry i j k = ∑ x ∈ s, (f x).entry i j k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hxs ih => simp [Finset.sum_insert hxs, ih]

end AddGroup

/-- Euclidean inner product on `ThirdOrderTensor 𝕜 N₁ N₂ N₃` as a triple coordinate sum
`∑ i, ∑ j, ∑ k, star (A.entry i j k) * B.entry i j k`. -/
theorem inner_eq_sum [RCLike 𝕜] (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ⟪A, B⟫_𝕜 = ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃,
      star (A.entry i j k) * B.entry i j k := by
  rw [PiLp.inner_apply]
  simp only [Fintype.sum_prod_type, RCLike.inner_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Real Euclidean inner product on `ThirdOrderTensor ℝ N₁ N₂ N₃` as a triple coordinate sum. -/
theorem real_inner_eq_sum (A B : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    ⟪A, B⟫_ℝ = ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃, A.entry i j k * B.entry i j k := by
  simpa using inner_eq_sum A B

/-- Squared Frobenius norm of `A : ThirdOrderTensor 𝕜 N₁ N₂ N₃` as a triple sum of squared
entrywise norms. -/
theorem norm_sq_eq_sum [SeminormedAddCommGroup 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖A‖ ^ 2 = ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃, ‖A.entry i j k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Fintype.sum_prod_type, entry_def]

end Coordinates

/-! ### 2. Frontal, horizontal, and lateral slices and mode-3 tube fibers -/

section SlicesAndFibers
variable {𝕜 : Type*} {N₁ N₂ N₃ : ℕ}

/-- The `k`-th frontal slice `A^{(k)} : Matrix (Fin N₁) (Fin N₂) 𝕜` of a third-order tensor `A`. -/
def frontalSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) : Matrix (Fin N₁) (Fin N₂) 𝕜 :=
  Matrix.of fun i j ↦ A.entry i j k

theorem frontalSlice_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    A.frontalSlice k = Matrix.of fun i j ↦ A.entry i j k := rfl

@[simp, grind =] theorem frontalSlice_apply (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (k : Fin N₃) (i : Fin N₁) (j : Fin N₂) : A.frontalSlice k i j = A.entry i j k := rfl

/-- Assemble a third-order tensor from its family of frontal slices
`Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜`. -/
def ofFrontalSlices (S : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) : ThirdOrderTensor 𝕜 N₁ N₂ N₃ :=
  ofFn fun i j k ↦ S k i j

theorem ofFrontalSlices_def (S : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) :
    ofFrontalSlices S = ofFn fun i j k ↦ S k i j := rfl

@[simp, grind =] theorem entry_ofFrontalSlices (S : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) : (ofFrontalSlices S).entry i j k = S k i j := rfl

@[simp] theorem frontalSlice_ofFrontalSlices (S : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜)
    (k : Fin N₃) : (ofFrontalSlices S).frontalSlice k = S k := by ext i j; rfl

@[simp] theorem ofFrontalSlices_frontalSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ofFrontalSlices A.frontalSlice = A := by apply ThirdOrderTensor.ext; intro i j k; rfl

theorem ofFrontalSlices_injective :
    Function.Injective (ofFrontalSlices : (Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) → _) :=
  fun _ _ h ↦ funext fun k ↦ by simpa using congrArg (fun T ↦ T.frontalSlice k) h

@[simp] theorem ofFrontalSlices_inj {S T : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜} :
    ofFrontalSlices S = ofFrontalSlices T ↔ S = T := ofFrontalSlices_injective.eq_iff

@[simp] theorem frontalSlice_smul {R : Type*} [SMul R 𝕜]
    (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    (c • A).frontalSlice k = c • A.frontalSlice k := rfl

@[simp] theorem ofFrontalSlices_smul {R : Type*} [SMul R 𝕜]
    (c : R) (S : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) :
    ofFrontalSlices (c • S) = c • ofFrontalSlices S := rfl

/-- The `i`-th horizontal slice `A(i, :, :) : ThirdOrderTensor 𝕜 1 N₂ N₃` of `A`. -/
def horizSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) : ThirdOrderTensor 𝕜 1 N₂ N₃ :=
  ofFn fun _ j k ↦ A.entry i j k

theorem horizSlice_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) :
    A.horizSlice i = ofFn fun _ j k ↦ A.entry i j k := rfl

@[simp, grind =] theorem entry_horizSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (i : Fin N₁) (u : Fin 1) (j : Fin N₂) (k : Fin N₃) :
    (A.horizSlice i).entry u j k = A.entry i j k := rfl

/-- Assemble a third-order tensor from its horizontal slices
`Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃`. -/
def ofHorizSlices (H : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) : ThirdOrderTensor 𝕜 N₁ N₂ N₃ :=
  ofFn fun i j k ↦ (H i).entry 0 j k

theorem ofHorizSlices_def (H : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) :
    ofHorizSlices H = ofFn fun i j k ↦ (H i).entry 0 j k := rfl

@[simp, grind =] theorem entry_ofHorizSlices (H : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (ofHorizSlices H).entry i j k = (H i).entry 0 j k := rfl

@[simp] theorem horizSlice_ofHorizSlices (H : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) (i : Fin N₁) :
    (ofHorizSlices H).horizSlice i = H i := by
  apply ThirdOrderTensor.ext; intro u j k; rw [Subsingleton.elim u 0]; rfl

@[simp] theorem ofHorizSlices_horizSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ofHorizSlices A.horizSlice = A := by apply ThirdOrderTensor.ext; intro i j k; rfl

@[simp] theorem horizSlice_smul {R : Type*} [SMul R 𝕜]
    (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) :
    (c • A).horizSlice i = c • A.horizSlice i := rfl

@[simp] theorem ofHorizSlices_smul {R : Type*} [SMul R 𝕜]
    (c : R) (H : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) :
    ofHorizSlices (c • H) = c • ofHorizSlices H := rfl

/-- The `j`-th lateral slice `A(:, j, :) : ThirdOrderTensor 𝕜 N₁ 1 N₃` of `A`. -/
def lateralSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (j : Fin N₂) : ThirdOrderTensor 𝕜 N₁ 1 N₃ :=
  ofFn fun i _ k ↦ A.entry i j k

theorem lateralSlice_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (j : Fin N₂) :
    A.lateralSlice j = ofFn fun i _ k ↦ A.entry i j k := rfl

@[simp, grind =] theorem entry_lateralSlice (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (j : Fin N₂) (i : Fin N₁) (u : Fin 1) (k : Fin N₃) :
    (A.lateralSlice j).entry i u k = A.entry i j k := rfl

@[simp] theorem lateralSlice_smul {R : Type*} [SMul R 𝕜]
    (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (j : Fin N₂) :
    (c • A).lateralSlice j = c • A.lateralSlice j := rfl

/-- The `(i, j)`-th mode-3 tube fiber `A(i, j, :) : EuclideanSpace 𝕜 (Fin N₃)` of `A`. -/
def tubeFiber (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) :
    EuclideanSpace 𝕜 (Fin N₃) :=
  WithLp.toLp 2 (fun k ↦ A.entry i j k)

theorem tubeFiber_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) :
    A.tubeFiber i j = WithLp.toLp 2 (fun k ↦ A.entry i j k) := rfl

@[simp, grind =] theorem tubeFiber_apply (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) : A.tubeFiber i j k = A.entry i j k := rfl

@[simp] theorem tubeFiber_smul {R : Type*} [SMul R 𝕜]
    (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) :
    (c • A).tubeFiber i j = c • A.tubeFiber i j := rfl

section SliceAddGroup
variable [AddCommGroup 𝕜]
@[simp] theorem frontalSlice_zero (k : Fin N₃) :
    (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃).frontalSlice k = 0 := rfl

@[simp] theorem frontalSlice_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    (A + B).frontalSlice k = A.frontalSlice k + B.frontalSlice k := rfl

@[simp] theorem frontalSlice_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    (A - B).frontalSlice k = A.frontalSlice k - B.frontalSlice k := rfl

@[simp] theorem frontalSlice_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    (-A).frontalSlice k = -A.frontalSlice k := rfl

@[simp] theorem ofFrontalSlices_zero :
    ofFrontalSlices (0 : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) = 0 := rfl

@[simp] theorem ofFrontalSlices_add (S T : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) :
    ofFrontalSlices (S + T) = ofFrontalSlices S + ofFrontalSlices T := rfl

@[simp] theorem ofFrontalSlices_sub (S T : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) :
    ofFrontalSlices (S - T) = ofFrontalSlices S - ofFrontalSlices T := rfl

@[simp] theorem ofFrontalSlices_neg (S : Fin N₃ → Matrix (Fin N₁) (Fin N₂) 𝕜) :
    ofFrontalSlices (-S) = -ofFrontalSlices S := rfl

@[simp] theorem horizSlice_zero (i : Fin N₁) :
    (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃).horizSlice i = 0 := rfl

@[simp] theorem horizSlice_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) :
    (A + B).horizSlice i = A.horizSlice i + B.horizSlice i := rfl

@[simp] theorem horizSlice_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) :
    (A - B).horizSlice i = A.horizSlice i - B.horizSlice i := rfl

@[simp] theorem horizSlice_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) :
    (-A).horizSlice i = -A.horizSlice i := rfl

@[simp] theorem ofHorizSlices_zero :
    ofHorizSlices (0 : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) = 0 := rfl

@[simp] theorem ofHorizSlices_add (H G : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) :
    ofHorizSlices (H + G) = ofHorizSlices H + ofHorizSlices G := rfl

@[simp] theorem ofHorizSlices_sub (H G : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) :
    ofHorizSlices (H - G) = ofHorizSlices H - ofHorizSlices G := rfl

@[simp] theorem ofHorizSlices_neg (H : Fin N₁ → ThirdOrderTensor 𝕜 1 N₂ N₃) :
    ofHorizSlices (-H) = -ofHorizSlices H := rfl

@[simp] theorem lateralSlice_zero (j : Fin N₂) :
    (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃).lateralSlice j = 0 := rfl

@[simp] theorem lateralSlice_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (j : Fin N₂) :
    (A + B).lateralSlice j = A.lateralSlice j + B.lateralSlice j := rfl

@[simp] theorem lateralSlice_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (j : Fin N₂) :
    (A - B).lateralSlice j = A.lateralSlice j - B.lateralSlice j := rfl

@[simp] theorem lateralSlice_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (j : Fin N₂) :
    (-A).lateralSlice j = -A.lateralSlice j := rfl

@[simp] theorem tubeFiber_zero (i : Fin N₁) (j : Fin N₂) :
    (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃).tubeFiber i j = 0 := rfl

@[simp] theorem tubeFiber_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) :
    (A + B).tubeFiber i j = A.tubeFiber i j + B.tubeFiber i j := rfl

@[simp] theorem tubeFiber_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) :
    (A - B).tubeFiber i j = A.tubeFiber i j - B.tubeFiber i j := rfl

@[simp] theorem tubeFiber_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) :
    (-A).tubeFiber i j = -A.tubeFiber i j := rfl
end SliceAddGroup

/-- Tensor inner product decomposes as the sum of Frobenius inner products of frontal slices. -/
theorem inner_eq_sum_frontalSlice [RCLike 𝕜] (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ⟪A, B⟫_𝕜 = ∑ k : Fin N₃, ⟪A.frontalSlice k, B.frontalSlice k⟫_𝕜 := by
  rw [inner_eq_sum]
  simp_rw [Matrix.frobenius_inner_eq_sum_conj_mul, frontalSlice_apply, RCLike.star_def]
  calc
    ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃, star (A.entry i j k) * B.entry i j k
      = ∑ i : Fin N₁, ∑ k : Fin N₃, ∑ j : Fin N₂, star (A.entry i j k) * B.entry i j k :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin N₃, ∑ i : Fin N₁, ∑ j : Fin N₂, star (A.entry i j k) * B.entry i j k :=
        Finset.sum_comm

/-- Squared tensor Frobenius norm equals the sum of squared Frobenius norms of frontal slices. -/
theorem norm_sq_eq_sum_frontalSlice [SeminormedAddCommGroup 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖A‖ ^ 2 = ∑ k : Fin N₃, ‖A.frontalSlice k‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  simp_rw [frobenius_norm_sq_eq_sum, frontalSlice_apply]
  calc
    ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin N₃, ‖A.entry i j k‖ ^ 2
      = ∑ i : Fin N₁, ∑ k : Fin N₃, ∑ j : Fin N₂, ‖A.entry i j k‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin N₃, ∑ i : Fin N₁, ∑ j : Fin N₂, ‖A.entry i j k‖ ^ 2 :=
        Finset.sum_comm

/-- Squared Frobenius norm decomposes across horizontal slices. -/
theorem norm_sq_eq_sum_horizSlice [SeminormedAddCommGroup 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖A‖ ^ 2 = ∑ i : Fin N₁, ‖A.horizSlice i‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [norm_sq_eq_sum, Fin.sum_univ_one]; rfl

end SlicesAndFibers

/-! ### 3. Block-circulant operator, vertical unfolding, adjoint, tubal product, and identity -/

section Algebra
variable {𝕜 : Type*} {N₁ N₂ K M N₃ : ℕ}

/-- Rectangular block-circulant operator `bcirc A` generated by the frontal slices of `A`. -/
def bcirc (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : Matrix (Fin N₃ × Fin N₁) (Fin N₃ × Fin N₂) 𝕜 :=
  Matrix.blockCirculant A.frontalSlice

theorem bcirc_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    bcirc A = Matrix.blockCirculant A.frontalSlice := rfl

@[simp, grind =] theorem bcirc_apply (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (r s : Fin N₃) (i : Fin N₁) (j : Fin N₂) :
    bcirc A (r, i) (s, j) = A.entry i j (r - s) := rfl

theorem bcirc_injective [NeZero N₃] :
    Function.Injective (bcirc : ThirdOrderTensor 𝕜 N₁ N₂ N₃ → _) := by
  intro A B h
  have hS : A.frontalSlice = B.frontalSlice := Matrix.blockCirculant_injective h
  rw [← ofFrontalSlices_frontalSlice A, ← ofFrontalSlices_frontalSlice B, hS]

@[simp] theorem bcirc_inj [NeZero N₃] {A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃} :
    bcirc A = bcirc B ↔ A = B := bcirc_injective.eq_iff

@[simp] theorem bcirc_smul {R : Type*} [SMul R 𝕜] (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    bcirc (c • A) = c • bcirc A := rfl

/-- Vertical block unfolding `unfold A : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜` stacking the frontal
slices of `A` vertically (`unfold A (k, i) j = A.entry i j k`). -/
def unfold (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜 :=
  Matrix.of fun p j ↦ A.entry p.2 j p.1

theorem unfold_def (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    unfold A = Matrix.of fun p j ↦ A.entry p.2 j p.1 := rfl

@[simp, grind =] theorem unfold_apply (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (k : Fin N₃) (i : Fin N₁) (j : Fin N₂) : unfold A (k, i) j = A.entry i j k := rfl

/-- Inverse vertical folding mapping `Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜` back to
`ThirdOrderTensor 𝕜 N₁ N₂ N₃`. -/
def fold (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) : ThirdOrderTensor 𝕜 N₁ N₂ N₃ :=
  ofFn fun i j k ↦ P (k, i) j

theorem fold_def (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) :
    fold P = ofFn fun i j k ↦ P (k, i) j := rfl

@[simp, grind =] theorem entry_fold (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) : (fold P).entry i j k = P (k, i) j := rfl

/-- Folding is a left inverse to vertical unfolding. -/
@[simp] theorem fold_unfold (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : fold (unfold A) = A := by
  apply ThirdOrderTensor.ext; intro i j k; rfl

/-- Vertical unfolding is a left inverse to folding. -/
@[simp] theorem unfold_fold (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) : unfold (fold P) = P := by
  ext ⟨k, i⟩ j; rfl

theorem unfold_injective : Function.Injective (unfold : ThirdOrderTensor 𝕜 N₁ N₂ N₃ → _) :=
  Function.LeftInverse.injective fold_unfold

@[simp] theorem unfold_inj {A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃} :
    unfold A = unfold B ↔ A = B := unfold_injective.eq_iff

theorem fold_injective : Function.Injective (fold : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜 → _) :=
  Function.LeftInverse.injective unfold_fold

@[simp] theorem fold_inj {P Q : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜} :
    fold P = fold Q ↔ P = Q := fold_injective.eq_iff

@[simp] theorem unfold_smul {R : Type*} [SMul R 𝕜] (c : R) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    unfold (c • A) = c • unfold A := rfl

@[simp] theorem fold_smul {R : Type*} [SMul R 𝕜]
    (c : R) (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) : fold (c • P) = c • fold P := rfl

section UnfoldAddGroup
variable [AddCommGroup 𝕜]
@[simp] theorem bcirc_zero : bcirc (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃) = 0 := rfl

@[simp] theorem bcirc_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    bcirc (A + B) = bcirc A + bcirc B := rfl

@[simp] theorem bcirc_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    bcirc (A - B) = bcirc A - bcirc B := rfl

@[simp] theorem bcirc_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : bcirc (-A) = -bcirc A := rfl

@[simp] theorem unfold_zero : unfold (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃) = 0 := rfl

@[simp] theorem unfold_add (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    unfold (A + B) = unfold A + unfold B := rfl

@[simp] theorem unfold_sub (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    unfold (A - B) = unfold A - unfold B := rfl

@[simp] theorem unfold_neg (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : unfold (-A) = -unfold A := rfl

@[simp] theorem fold_zero : fold (0 : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) = 0 := rfl

@[simp] theorem fold_add (P Q : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) :
    fold (P + Q) = fold P + fold Q := rfl

@[simp] theorem fold_sub (P Q : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) :
    fold (P - Q) = fold P - fold Q := rfl

@[simp] theorem fold_neg (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) : fold (-P) = -fold P := rfl
end UnfoldAddGroup

/-- Vertical unfolding preserves the Frobenius inner product over `𝕜`. -/
theorem inner_unfold [RCLike 𝕜] (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ⟪unfold A, unfold B⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type, inner_eq_sum]
  simp_rw [unfold_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Vertical unfolding preserves the Frobenius norm. -/
@[simp]
theorem norm_unfold [SeminormedAddCommGroup 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖unfold A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type, norm_sq_eq_sum]
  simp_rw [unfold_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

@[simp]
theorem norm_fold [SeminormedAddCommGroup 𝕜] (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) :
    ‖fold P‖ = ‖P‖ := by rw [← norm_unfold (fold P), unfold_fold]

/-- Bundled `𝕜`-linear isometric equivalence given by `unfold` and `fold`. -/
noncomputable def unfoldLinearIsometryEquiv [RCLike 𝕜] :
    ThirdOrderTensor 𝕜 N₁ N₂ N₃ ≃ₗᵢ[𝕜] Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜 where
  toFun := unfold
  invFun := fold
  map_add' := unfold_add
  map_smul' := unfold_smul
  left_inv := fold_unfold
  right_inv := unfold_fold
  norm_map' := norm_unfold

@[simp] theorem unfoldLinearIsometryEquiv_apply [RCLike 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    unfoldLinearIsometryEquiv A = unfold A := by ext ⟨k, i⟩ j; rfl

@[simp] theorem unfoldLinearIsometryEquiv_symm_apply [RCLike 𝕜]
    (P : Matrix (Fin N₃ × Fin N₁) (Fin N₂) 𝕜) :
    unfoldLinearIsometryEquiv.symm P = fold P := by apply ThirdOrderTensor.ext; intro i j k; rfl

/-- Tensor conjugate transpose `A^*`: conjugate-transposes the `0`-th frontal slice and
reverses-and-conjugate-transposes the remaining frontal slices via `k ↦ (A.frontalSlice (-k))ᴴ`. -/
def tConjTranspose [Star 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) : ThirdOrderTensor 𝕜 N₂ N₁ N₃ :=
  ofFrontalSlices fun k ↦ (A.frontalSlice (-k))ᴴ

theorem tConjTranspose_def [Star 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tConjTranspose A = ofFrontalSlices fun k ↦ (A.frontalSlice (-k))ᴴ := rfl

@[simp, grind =] theorem frontalSlice_tConjTranspose [Star 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    (tConjTranspose A).frontalSlice k = (A.frontalSlice (-k))ᴴ := rfl

@[simp, grind =] theorem entry_tConjTranspose [Star 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (j : Fin N₂) (i : Fin N₁) (k : Fin N₃) :
    (tConjTranspose A).entry j i k = star (A.entry i j (-k)) := rfl

/-- Block-circulant operator of `tConjTranspose A` equals `(bcirc A)ᴴ`. -/
@[simp] theorem bcirc_tConjTranspose [Star 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    bcirc (tConjTranspose A) = (bcirc A)ᴴ := by
  rw [bcirc_def, bcirc_def, Matrix.conjTranspose_blockCirculant]; rfl

/-- Tensor conjugate transpose is an involution over any involutive star type. -/
@[simp] theorem tConjTranspose_tConjTranspose [InvolutiveStar 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tConjTranspose (tConjTranspose A) = A := by
  apply ThirdOrderTensor.ext; intro i j k
  rcases Nat.eq_zero_or_pos N₃ with rfl | hN
  · exact k.elim0
  · have : NeZero N₃ := ⟨hN.ne'⟩; simp

@[simp] theorem tConjTranspose_zero [AddCommGroup 𝕜] [StarAddMonoid 𝕜] :
    tConjTranspose (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃) = 0 := by
  apply ThirdOrderTensor.ext; intro j i k; simp

@[simp] theorem tConjTranspose_add [AddCommGroup 𝕜] [StarAddMonoid 𝕜]
    (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tConjTranspose (A + B) = tConjTranspose A + tConjTranspose B := by
  apply ThirdOrderTensor.ext; intro j i k; simp

@[simp] theorem tConjTranspose_neg [AddCommGroup 𝕜] [StarAddMonoid 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tConjTranspose (-A) = -tConjTranspose A := by
  apply ThirdOrderTensor.ext; intro j i k; simp

@[simp] theorem tConjTranspose_sub [AddCommGroup 𝕜] [StarAddMonoid 𝕜]
    (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tConjTranspose (A - B) = tConjTranspose A - tConjTranspose B := by
  apply ThirdOrderTensor.ext; intro j i k; simp

@[simp] theorem tConjTranspose_smul [CommSemiring 𝕜] [StarRing 𝕜]
    (c : 𝕜) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tConjTranspose (c • A) = star c • tConjTranspose A := by
  apply ThirdOrderTensor.ext; intro j i k; simp

@[simp] theorem norm_tConjTranspose [SeminormedAddCommGroup 𝕜] [StarAddMonoid 𝕜]
    [NormedStarGroup 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖tConjTranspose A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_frontalSlice, norm_sq_eq_sum_frontalSlice]
  rcases Nat.eq_zero_or_pos N₃ with rfl | hN
  · simp
  · have : NeZero N₃ := ⟨hN.ne'⟩
    exact Fintype.sum_equiv (Equiv.neg (Fin N₃)) _ _ fun k ↦ by simp

/-- Kilmer–Martin real tensor transpose `tTranspose A := tConjTranspose A` on
`ThirdOrderTensor ℝ N₁ N₂ N₃`. -/
def tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃) : ThirdOrderTensor ℝ N₂ N₁ N₃ := tConjTranspose A

theorem tTranspose_def (A : ThirdOrderTensor ℝ N₁ N₂ N₃) : tTranspose A = tConjTranspose A := rfl

@[simp, grind =] theorem frontalSlice_tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (k : Fin N₃) :
    (tTranspose A).frontalSlice k = (A.frontalSlice (-k))ᵀ := rfl

@[simp, grind =] theorem entry_tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃)
    (j : Fin N₂) (i : Fin N₁) (k : Fin N₃) :
    (tTranspose A).entry j i k = A.entry i j (-k) := rfl

/-- Block-circulant operator of `tTranspose A` equals the matrix transpose `(bcirc A)ᵀ`. -/
@[simp] theorem bcirc_tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    bcirc (tTranspose A) = (bcirc A)ᵀ := by
  rw [tTranspose_def, bcirc_tConjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

@[simp] theorem tTranspose_tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    tTranspose (tTranspose A) = A := tConjTranspose_tConjTranspose A

@[simp] theorem norm_tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    ‖tTranspose A‖ = ‖A‖ := norm_tConjTranspose A

/-- The Kilmer–Martin tubal product `tProd A C := fold (bcirc A * unfold C)`. -/
def tProd [NonUnitalNonAssocSemiring 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    ThirdOrderTensor 𝕜 N₁ K N₃ := fold (bcirc A * unfold C)

theorem tProd_def [NonUnitalNonAssocSemiring 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd A C = fold (bcirc A * unfold C) := rfl

/-- Unfolding the tubal product yields `bcirc A * unfold C`. -/
@[simp] theorem unfold_tProd [NonUnitalNonAssocSemiring 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    unfold (tProd A C) = bcirc A * unfold C := unfold_fold _

/-- Explicit coordinate formula for `tProd A C` as a circular tubal matrix convolution. -/
theorem entry_tProd [NonUnitalNonAssocSemiring 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃)
    (i : Fin N₁) (l : Fin K) (r : Fin N₃) :
    (tProd A C).entry i l r =
      ∑ s : Fin N₃, ∑ j : Fin N₂, A.entry i j (r - s) * C.entry j l s := by
  rw [tProd_def, entry_fold, Matrix.mul_apply, Fintype.sum_prod_type]; rfl

/-- Frontal slice formula for `tProd A C` as circular matrix convolution of frontal slices. -/
theorem frontalSlice_tProd [NonUnitalNonAssocSemiring 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) (r : Fin N₃) :
    (tProd A C).frontalSlice r = ∑ s : Fin N₃, A.frontalSlice (r - s) * C.frontalSlice s := by
  ext i l; rw [frontalSlice_apply, entry_tProd, Matrix.sum_apply]; rfl

/-- `bcirc` is multiplicative with respect to `tProd`: `bcirc (tProd A C) = bcirc A * bcirc C`. -/
@[simp] theorem bcirc_tProd [NonUnitalNonAssocSemiring 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    bcirc (tProd A C) = bcirc A * bcirc C := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  congr 1; ext r : 1; exact frontalSlice_tProd A C r

/-- Associativity of the tensor tubal product. -/
theorem tProd_assoc [Semiring 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃)
    (C : ThirdOrderTensor 𝕜 N₂ K N₃) (D : ThirdOrderTensor 𝕜 K M N₃) :
    tProd (tProd A C) D = tProd A (tProd C D) := by
  apply unfold_injective
  rw [unfold_tProd, bcirc_tProd, Matrix.mul_assoc, ← unfold_tProd, ← unfold_tProd]

/-- Right distributivity of `tProd` over tensor addition. -/
@[simp] theorem add_tProd [NonUnitalNonAssocRing 𝕜]
    (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd (A + B) C = tProd A C + tProd B C := by apply unfold_injective; simp [Matrix.add_mul]

/-- Left distributivity of `tProd` over tensor addition. -/
@[simp] theorem tProd_add [NonUnitalNonAssocRing 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C D : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd A (C + D) = tProd A C + tProd A D := by apply unfold_injective; simp [Matrix.mul_add]

@[simp] theorem zero_tProd [NonUnitalNonAssocRing 𝕜] (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd (0 : ThirdOrderTensor 𝕜 N₁ N₂ N₃) C = 0 := by apply unfold_injective; simp

@[simp] theorem tProd_zero [NonUnitalNonAssocRing 𝕜] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tProd A (0 : ThirdOrderTensor 𝕜 N₂ K N₃) = 0 := by apply unfold_injective; simp

@[simp] theorem neg_tProd [NonUnitalNonAssocRing 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd (-A) C = -tProd A C := by apply unfold_injective; simp

@[simp] theorem tProd_neg [NonUnitalNonAssocRing 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd A (-C) = -tProd A C := by apply unfold_injective; simp

@[simp] theorem sub_tProd [NonUnitalNonAssocRing 𝕜]
    (A B : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd (A - B) C = tProd A C - tProd B C := by apply unfold_injective; simp [Matrix.sub_mul]

@[simp] theorem tProd_sub [NonUnitalNonAssocRing 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C D : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd A (C - D) = tProd A C - tProd A D := by apply unfold_injective; simp [Matrix.mul_sub]

/-- Left scalar compatibility of `tProd`. -/
@[simp] theorem smul_tProd [Semiring 𝕜]
    (c : 𝕜) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd (c • A) C = c • tProd A C := by apply unfold_injective; simp [Matrix.smul_mul]

/-- Right scalar compatibility of `tProd` over a commutative semiring. -/
@[simp] theorem tProd_smul [CommSemiring 𝕜]
    (c : 𝕜) (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd A (c • C) = c • tProd A C := by apply unfold_injective; simp [Matrix.mul_smul]

/-- Conjugate transpose reverses the order of a tubal product:
`tConjTranspose (tProd A C) = tProd (tConjTranspose C) (tConjTranspose A)`. -/
@[simp] theorem tConjTranspose_tProd [Semiring 𝕜] [StarRing 𝕜]
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tConjTranspose (tProd A C) = tProd (tConjTranspose C) (tConjTranspose A) := by
  rcases Nat.eq_zero_or_pos N₃ with rfl | hN
  · apply ThirdOrderTensor.ext; intro _ _ k; exact k.elim0
  · have : NeZero N₃ := ⟨hN.ne'⟩
    apply bcirc_injective
    rw [bcirc_tConjTranspose, bcirc_tProd, Matrix.conjTranspose_mul,
      bcirc_tProd, bcirc_tConjTranspose, bcirc_tConjTranspose]

@[simp] theorem tTranspose_tProd (A : ThirdOrderTensor ℝ N₁ N₂ N₃)
    (C : ThirdOrderTensor ℝ N₂ K N₃) :
    tTranspose (tProd A C) = tProd (tTranspose C) (tTranspose A) := tConjTranspose_tProd A C

/-- The `N₁ × N₁ × N₃` identity tensor (`N₃ ≠ 0`), whose `0`-th frontal slice is `1` and all
remaining frontal slices vanish. -/
def tIdentity (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (N₁ N₃ : ℕ) [NeZero N₃] :
    ThirdOrderTensor 𝕜 N₁ N₁ N₃ := ofFrontalSlices (Pi.single 0 1)

theorem tIdentity_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (N₁ N₃ : ℕ) [NeZero N₃] :
    tIdentity 𝕜 N₁ N₃ = ofFrontalSlices (Pi.single 0 1) := rfl

@[simp] theorem frontalSlice_tIdentity_zero [Zero 𝕜] [One 𝕜] (N₁ N₃ : ℕ) [NeZero N₃] :
    (tIdentity 𝕜 N₁ N₃).frontalSlice 0 = 1 := by simp [tIdentity_def]

theorem frontalSlice_tIdentity_of_ne [Zero 𝕜] [One 𝕜] [NeZero N₃] {k : Fin N₃} (hk : k ≠ 0) :
    (tIdentity 𝕜 N₁ N₃).frontalSlice k = 0 := by simp [tIdentity_def, Pi.single_eq_of_ne hk]

/-- `bcirc` maps the identity tensor `tIdentity 𝕜 N₁ N₃` to the identity matrix `1`. -/
@[simp] theorem bcirc_tIdentity [Zero 𝕜] [One 𝕜] (N₁ N₃ : ℕ) [NeZero N₃] :
    bcirc (tIdentity 𝕜 N₁ N₃) = 1 := by
  rw [bcirc_def, tIdentity_def, show (ofFrontalSlices (Pi.single (0 : Fin N₃)
    (1 : Matrix (Fin N₁) (Fin N₁) 𝕜))).frontalSlice = Pi.single 0 1 from
    funext (frontalSlice_ofFrontalSlices _), Matrix.blockCirculant_one]

/-- Left identity law for `tIdentity` under `tProd`. -/
@[simp] theorem tIdentity_tProd [Semiring 𝕜] [NeZero N₃] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tProd (tIdentity 𝕜 N₁ N₃) A = A := by apply unfold_injective; simp

/-- Right identity law for `tIdentity` under `tProd`. -/
@[simp] theorem tProd_tIdentity [Semiring 𝕜] [NeZero N₃] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    tProd A (tIdentity 𝕜 N₂ N₃) = A := by apply bcirc_injective; simp

@[simp] theorem tConjTranspose_tIdentity [Semiring 𝕜] [StarRing 𝕜] (N₁ N₃ : ℕ) [NeZero N₃] :
    tConjTranspose (tIdentity 𝕜 N₁ N₃) = tIdentity 𝕜 N₁ N₃ := by apply bcirc_injective; simp

end Algebra

/-! ### 4. Mode separability, circular convolution, and dimension-reduced squeeze laws -/

section SeparabilityAndSqueeze

/-- Mode-1 horizontal slice separability: `(tProd A C).horizSlice i = tProd (A.horizSlice i) C`. -/
@[simp]
theorem horizSlice_tProd {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜] {N₁ N₂ K N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) (i : Fin N₁) :
    (tProd A C).horizSlice i = tProd (A.horizSlice i) C := by
  apply ThirdOrderTensor.ext; intro u l r; rw [entry_horizSlice, entry_tProd, entry_tProd]; rfl

/-- Sum of squared norms of horizontal-slice tubal products equals `‖tProd A C‖ ^ 2`. -/
theorem sum_norm_sq_horizSlice_tProd {𝕜 : Type*} [SeminormedRing 𝕜] {N₁ N₂ K N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    ∑ i : Fin N₁, ‖tProd (A.horizSlice i) C‖ ^ 2 = ‖tProd A C‖ ^ 2 := by
  simp_rw [← horizSlice_tProd, ← norm_sq_eq_sum_horizSlice]

/-- Adjoint tubal product against a single-horizontal-slice impulse `ofHorizSlices (Pi.single i W)`
reduces to the adjoint of `A.horizSlice i` applied to `W`. -/
theorem tProd_ofHorizSlices_single {𝕜 : Type*} [NonUnitalNonAssocRing 𝕜] [Star 𝕜]
    {N₁ N₂ K N₃ : ℕ} (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁)
    (W : ThirdOrderTensor 𝕜 1 K N₃) :
    tProd (tConjTranspose A) (ofHorizSlices (Pi.single i W)) =
      tProd (tConjTranspose (A.horizSlice i)) W := by
  apply ThirdOrderTensor.ext; intro j l r
  rw [entry_tProd, entry_tProd]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.sum_univ_one, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; rw [entry_ofHorizSlices, Pi.single_eq_of_ne hi', entry_zero, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm

/-- Mode-2 outer-product decomposition of `tProd A C` into lateral-horizontal slice products. -/
theorem tProd_eq_sum_lateralSlice_horizSlice {𝕜 : Type*} [NonUnitalNonAssocRing 𝕜]
    {N₁ N₂ K N₃ : ℕ} (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    tProd A C = ∑ j : Fin N₂, tProd (A.lateralSlice j) (C.horizSlice j) := by
  apply ThirdOrderTensor.ext; intro i l r
  rw [entry_tProd, entry_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [entry_tProd]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Fin.sum_univ_one]; rfl

section SqueezeRCLike
variable {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ K N₃ : ℕ}

/-- Squeeze linear isometry for a unit third mode:
`ThirdOrderTensor 𝕜 N₁ N₂ 1 ≃ₗᵢ[𝕜] Matrix (Fin N₁) (Fin N₂) 𝕜`. -/
noncomputable def squeezeMode3 :
    ThirdOrderTensor 𝕜 N₁ N₂ 1 ≃ₗᵢ[𝕜] Matrix (Fin N₁) (Fin N₂) 𝕜 where
  toFun A := A.frontalSlice 0
  invFun P := ofFn fun i j _ ↦ P i j
  map_add' A B := frontalSlice_add A B 0
  map_smul' c A := frontalSlice_smul c A 0
  left_inv A := by apply ThirdOrderTensor.ext; intro i j k; rw [Subsingleton.elim k 0]; rfl
  right_inv P := by ext i j; rfl
  norm_map' A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_sum_frontalSlice, Fin.sum_univ_one]; rfl

@[simp, grind =] theorem squeezeMode3_apply
    (A : ThirdOrderTensor 𝕜 N₁ N₂ 1) (i : Fin N₁) (j : Fin N₂) :
    squeezeMode3 A i j = A.entry i j 0 := rfl

@[simp, grind =] theorem entry_squeezeMode3_symm
    (P : Matrix (Fin N₁) (Fin N₂) 𝕜) (i : Fin N₁) (j : Fin N₂) (k : Fin 1) :
    (squeezeMode3.symm P).entry i j k = P i j := rfl

/-- When `N₃ = 1`, `squeezeMode3` turns `tProd` into standard matrix multiplication. -/
@[simp] theorem squeezeMode3_tProd
    (A : ThirdOrderTensor 𝕜 N₁ N₂ 1) (C : ThirdOrderTensor 𝕜 N₂ K 1) :
    squeezeMode3 (tProd A C) = squeezeMode3 A * squeezeMode3 C := by
  ext i l; rw [squeezeMode3_apply, entry_tProd, Fin.sum_univ_one, Matrix.mul_apply]; rfl

@[simp] theorem squeezeMode3_tConjTranspose (A : ThirdOrderTensor 𝕜 N₁ N₂ 1) :
    squeezeMode3 (tConjTranspose A) = (squeezeMode3 A)ᴴ := by ext j i; simp

/-- Squeeze linear isometry for unit second and third modes:
`ThirdOrderTensor 𝕜 N₁ 1 1 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N₁)`. -/
noncomputable def squeezeVec :
    ThirdOrderTensor 𝕜 N₁ 1 1 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N₁) where
  toFun A := WithLp.toLp 2 (fun i ↦ A.entry i 0 0)
  invFun v := ofFn fun i _ _ ↦ v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    apply ThirdOrderTensor.ext; intro i j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]; rfl
  right_inv v := by ext i; rfl
  norm_map' A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_one, Fin.sum_univ_one]; rfl

@[simp, grind =] theorem squeezeVec_apply (A : ThirdOrderTensor 𝕜 N₁ 1 1) (i : Fin N₁) :
    squeezeVec A i = A.entry i 0 0 := rfl

@[simp, grind =] theorem entry_squeezeVec_symm
    (v : EuclideanSpace 𝕜 (Fin N₁)) (i : Fin N₁) (j : Fin 1) (k : Fin 1) :
    (squeezeVec.symm v).entry i j k = v i := rfl

/-- When `K = N₃ = 1`, `tProd` reduces under `squeezeVec` and `squeezeMode3` to matrix-vector
multiplication. -/
theorem squeezeVec_tProd (A : ThirdOrderTensor 𝕜 N₁ N₂ 1) (C : ThirdOrderTensor 𝕜 N₂ 1 1) :
    squeezeVec (tProd A C) = WithLp.toLp 2 (squeezeMode3 A *ᵥ (squeezeVec C).ofLp) := by
  ext i; change (tProd A C).entry i 0 0 = (squeezeMode3 A *ᵥ (squeezeVec C).ofLp) i
  rw [entry_tProd, Fin.sum_univ_one, Matrix.mulVec, dotProduct]; rfl

/-- Squeeze linear isometry for unit spatial modes (`1 × 1 × N₃` tubal scalars):
`ThirdOrderTensor 𝕜 1 1 N₃ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N₃)`. -/
noncomputable def squeezeTube :
    ThirdOrderTensor 𝕜 1 1 N₃ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N₃) where
  toFun A := A.tubeFiber 0 0
  invFun v := ofFn fun _ _ k ↦ v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    apply ThirdOrderTensor.ext; intro i j k
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  right_inv v := by ext k; rfl
  norm_map' A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]; rfl

@[simp, grind =] theorem squeezeTube_apply (A : ThirdOrderTensor 𝕜 1 1 N₃) (k : Fin N₃) :
    squeezeTube A k = A.entry 0 0 k := rfl

@[simp, grind =] theorem entry_squeezeTube_symm
    (v : EuclideanSpace 𝕜 (Fin N₃)) (i : Fin 1) (j : Fin 1) (k : Fin N₃) :
    (squeezeTube.symm v).entry i j k = v k := rfl

/-- When `N₁ = N₂ = K = 1`, `squeezeTube` identifies `tProd` with circulant matrix-vector
convolution `Matrix.circulant (squeezeTube A).ofLp *ᵥ (squeezeTube C).ofLp`. -/
theorem squeezeTube_tProd (A C : ThirdOrderTensor 𝕜 1 1 N₃) :
    squeezeTube (tProd A C) =
      WithLp.toLp 2 (Matrix.circulant (squeezeTube A).ofLp *ᵥ (squeezeTube C).ofLp) := by
  ext r
  change (tProd A C).entry 0 0 r =
    (Matrix.circulant (squeezeTube A).ofLp *ᵥ (squeezeTube C).ofLp) r
  rw [entry_tProd, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Fin.sum_univ_one]; rfl

/-- Squeeze linear isometry for a unit first mode (`1 × K × N₃` horizontal slices):
`ThirdOrderTensor 𝕜 1 K N₃ ≃ₗᵢ[𝕜] Matrix (Fin K) (Fin N₃) 𝕜`. -/
noncomputable def squeezeMode1 :
    ThirdOrderTensor 𝕜 1 K N₃ ≃ₗᵢ[𝕜] Matrix (Fin K) (Fin N₃) 𝕜 where
  toFun C := Matrix.of fun l k ↦ C.entry 0 l k
  invFun P := ofFn fun _ l k ↦ P l k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv C := by apply ThirdOrderTensor.ext; intro i l k; rw [Subsingleton.elim i 0]; rfl
  right_inv P := by ext l k; rfl
  norm_map' C := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum, norm_sq_eq_sum, Fin.sum_univ_one]; rfl

@[simp, grind =] theorem squeezeMode1_apply
    (C : ThirdOrderTensor 𝕜 1 K N₃) (l : Fin K) (k : Fin N₃) :
    squeezeMode1 C l k = C.entry 0 l k := rfl

@[simp, grind =] theorem entry_squeezeMode1_symm
    (P : Matrix (Fin K) (Fin N₃) 𝕜) (i : Fin 1) (l : Fin K) (k : Fin N₃) :
    (squeezeMode1.symm P).entry i l k = P l k := rfl

/-- Squeezed mode-1 tubal product of a `1 × 1 × N₃` tube `A` and a `1 × K × N₃` horizontal slice
`C`: `squeezeMode1 (tProd A C) = squeezeMode1 C * (Matrix.circulant (squeezeTube A).ofLp)ᵀ`. -/
theorem squeezeMode1_tProd (A : ThirdOrderTensor 𝕜 1 1 N₃) (C : ThirdOrderTensor 𝕜 1 K N₃) :
    squeezeMode1 (tProd A C) = squeezeMode1 C * (Matrix.circulant (squeezeTube A).ofLp)ᵀ := by
  ext l r
  rw [squeezeMode1_apply, entry_tProd, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.sum_univ_one, Matrix.transpose_apply, Matrix.circulant_apply, squeezeMode1_apply]
  exact mul_comm _ _

/-- Squeeze linear isometry for a unit second mode (`N₁ × 1 × N₃` lateral slices):
`ThirdOrderTensor 𝕜 N₁ 1 N₃ ≃ₗᵢ[𝕜] Matrix (Fin N₁) (Fin N₃) 𝕜`. -/
noncomputable def squeezeMode2 :
    ThirdOrderTensor 𝕜 N₁ 1 N₃ ≃ₗᵢ[𝕜] Matrix (Fin N₁) (Fin N₃) 𝕜 where
  toFun A := Matrix.of fun i k ↦ A.entry i 0 k
  invFun P := ofFn fun i _ k ↦ P i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by apply ThirdOrderTensor.ext; intro i j k; rw [Subsingleton.elim j 0]; rfl
  right_inv P := by ext i k; rfl
  norm_map' A := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum, norm_sq_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_one]; rfl

@[simp, grind =] theorem squeezeMode2_apply
    (A : ThirdOrderTensor 𝕜 N₁ 1 N₃) (i : Fin N₁) (k : Fin N₃) :
    squeezeMode2 A i k = A.entry i 0 k := rfl

@[simp, grind =] theorem entry_squeezeMode2_symm
    (P : Matrix (Fin N₁) (Fin N₃) 𝕜) (i : Fin N₁) (j : Fin 1) (k : Fin N₃) :
    (squeezeMode2.symm P).entry i j k = P i k := rfl

/-- Squeezed mode-2 tubal product of an `N₁ × 1 × N₃` lateral slice `A` and a `1 × 1 × N₃` tube
`C`: `squeezeMode2 (tProd A C) = squeezeMode2 A * (Matrix.circulant (squeezeTube C).ofLp)ᵀ`. -/
theorem squeezeMode2_tProd (A : ThirdOrderTensor 𝕜 N₁ 1 N₃) (C : ThirdOrderTensor 𝕜 1 1 N₃) :
    squeezeMode2 (tProd A C) = squeezeMode2 A * (Matrix.circulant (squeezeTube C).ofLp)ᵀ := by
  ext i r
  have : NeZero N₃ := ⟨(Fin.pos r).ne'⟩
  rw [squeezeMode2_apply, entry_tProd, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft r) _ _ fun s ↦ ?_
  rw [Fin.sum_univ_one, Equiv.subLeft_apply, Matrix.transpose_apply, Matrix.circulant_apply,
    squeezeMode2_apply, sub_sub_cancel]; rfl

/-- Squeezed tubal contraction of a `1 × N₂ × N₃` horizontal slice `A` and an `N₂ × 1 × N₃`
lateral slice `C` as a sum of circulant matrix-vector convolutions. -/
theorem squeezeTube_tProd_mode1_mode2
    (A : ThirdOrderTensor 𝕜 1 N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ 1 N₃) :
    squeezeTube (tProd A C) =
      WithLp.toLp 2
        (∑ j : Fin N₂, Matrix.circulant (squeezeMode1 A j) *ᵥ squeezeMode2 C j) := by
  ext r
  change (tProd A C).entry 0 0 r =
    (∑ j : Fin N₂, Matrix.circulant (squeezeMode1 A j) *ᵥ squeezeMode2 C j) r
  rw [entry_tProd, Finset.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]; rfl

end SqueezeRCLike

end SeparabilityAndSqueeze

/-! ### 5. Adjointness, Frobenius submultiplicativity, and `N₃ = 2` sharpness -/

section AdjointAndNorm

/-- Inner-product adjointness of `tConjTranspose`:
`⟪tProd A C, B⟫_𝕜 = ⟪C, tProd (tConjTranspose A) B⟫_𝕜`. -/
theorem inner_tProd_left {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ K N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃)
    (B : ThirdOrderTensor 𝕜 N₁ K N₃) :
    ⟪tProd A C, B⟫_𝕜 = ⟪C, tProd (tConjTranspose A) B⟫_𝕜 := by
  rw [← inner_unfold, ← inner_unfold C, unfold_tProd, unfold_tProd, bcirc_tConjTranspose,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Right-hand inner-product adjointness of `tConjTranspose`:
`⟪B, tProd A C⟫_𝕜 = ⟪tProd (tConjTranspose A) B, C⟫_𝕜`. -/
theorem inner_tProd_right {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ K N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (B : ThirdOrderTensor 𝕜 N₁ K N₃)
    (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    ⟪B, tProd A C⟫_𝕜 = ⟪tProd (tConjTranspose A) B, C⟫_𝕜 := by
  simpa using congrArg (starRingEnd 𝕜) (inner_tProd_left A C B)

/-- Real inner-product adjointness of `tTranspose`:
`⟪tProd A C, B⟫_ℝ = ⟪C, tProd (tTranspose A) B⟫_ℝ`. -/
theorem real_inner_tProd_left {N₁ N₂ K N₃ : ℕ}
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (C : ThirdOrderTensor ℝ N₂ K N₃)
    (B : ThirdOrderTensor ℝ N₁ K N₃) :
    ⟪tProd A C, B⟫_ℝ = ⟪C, tProd (tTranspose A) B⟫_ℝ :=
  inner_tProd_left A C B

/-- Squared Frobenius norm of `bcirc A` equals `N₃ * ‖A‖ ^ 2`. -/
theorem norm_sq_bcirc {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖bcirc A‖ ^ 2 = (N₃ : ℝ) * ‖A‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N₃ with rfl | hN
  · rw [frobenius_norm_sq_eq_sum]; simp
  · have : NeZero N₃ := ⟨hN.ne'⟩
    have h1 : ‖bcirc A‖ ^ 2 = ∑ s : Fin N₃, ∑ r : Fin N₃, ‖A.frontalSlice (r - s)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, bcirc_apply, frobenius_norm_sq_eq_sum, frontalSlice_apply]
      calc
        ∑ r : Fin N₃, ∑ i : Fin N₁, ∑ s : Fin N₃, ∑ j : Fin N₂, ‖A.entry i j (r - s)‖ ^ 2
          = ∑ r : Fin N₃, ∑ s : Fin N₃, ∑ i : Fin N₁, ∑ j : Fin N₂, ‖A.entry i j (r - s)‖ ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ s : Fin N₃, ∑ r : Fin N₃, ∑ i : Fin N₁, ∑ j : Fin N₂, ‖A.entry i j (r - s)‖ ^ 2 :=
            Finset.sum_comm
    have hcol (s : Fin N₃) : ∑ r : Fin N₃, ‖A.frontalSlice (r - s)‖ ^ 2 = ‖A‖ ^ 2 :=
      (Fintype.sum_equiv (Equiv.subRight s) _ _ fun r ↦ rfl).trans
        (norm_sq_eq_sum_frontalSlice A).symm
    rw [h1]
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Frobenius norm of `bcirc A` equals `√N₃ * ‖A‖`. -/
theorem norm_bcirc {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    ‖bcirc A‖ = Real.sqrt N₃ * ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_bcirc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N₃)]

/-- Sharp Frobenius submultiplicativity of the tensor tubal product:
`‖tProd A C‖ ≤ √N₃ * ‖A‖ * ‖C‖`. -/
theorem norm_tProd_le {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ K N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (C : ThirdOrderTensor 𝕜 N₂ K N₃) :
    ‖tProd A C‖ ≤ Real.sqrt N₃ * ‖A‖ * ‖C‖ := by
  rw [← norm_unfold (tProd A C), unfold_tProd]
  refine (Matrix.frobenius_norm_mul (bcirc A) (unfold C)).trans ?_
  rw [norm_bcirc, norm_unfold, mul_assoc]

/-- Sharpness witness on `ThirdOrderTensor ℝ 1 1 2`: the constant-`1` tensor `A` satisfies
`‖A‖ = √2`, `(tProd A A)_{0,0,k} = 2`, and `‖tProd A A‖ = 2√2 = √2 * ‖A‖ * ‖A‖`, attaining
equality in `norm_tProd_le` with factor `√N₃ = √2 > 1`. -/
theorem norm_tProd_sharpness_fin2 :
    let A : ThirdOrderTensor ℝ 1 1 2 := ofFn fun _ _ _ ↦ 1
    ‖A‖ = Real.sqrt 2 ∧
      (∀ k : Fin 2, (tProd A A).entry 0 0 k = 2) ∧
      ‖tProd A A‖ = 2 * Real.sqrt 2 ∧
      ‖tProd A A‖ = Real.sqrt 2 * ‖A‖ * ‖A‖ := by
  dsimp only
  set A : ThirdOrderTensor ℝ 1 1 2 := ofFn fun _ _ _ ↦ 1
  have hA_norm : ‖A‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [norm_sq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two,
      Real.sq_sqrt (by norm_num)]
    simp [A]; norm_num
  have hAA_entry (k : Fin 2) : (tProd A A).entry 0 0 k = 2 := by
    rw [entry_tProd, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [A]; norm_num
  have hAA_norm : ‖tProd A A‖ = 2 * Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two,
      hAA_entry 0, hAA_entry 1, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hA_norm, hAA_entry, hAA_norm, ?_⟩
  rw [hAA_norm, hA_norm, mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
  ring

end AdjointAndNorm

/-! ### 6. Canonical bridges to `Matrix.TProduct.Tensor3` and `TubalTensor.Tensor3` -/

section Bridge

private lemma fin_sub_index_eq {N₃ : ℕ} [NeZero N₃] (r s : Fin N₃) :
    (⟨((r : ℕ) + N₃ - (s : ℕ)) % N₃, Nat.mod_lt _ (NeZero.pos N₃)⟩ : Fin N₃) = r - s := by
  refine eq_sub_of_add_eq ?_
  ext
  rw [Fin.val_add]
  dsimp only [Fin.val_mk]
  rcases le_or_gt (s : ℕ) (r : ℕ) with hsr | hrs
  · have hmod : ((r : ℕ) + N₃ - (s : ℕ)) % N₃ = (r : ℕ) - (s : ℕ) := by
      have h1 : (r : ℕ) + N₃ - (s : ℕ) = ((r : ℕ) - (s : ℕ)) + N₃ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : (r : ℕ) - (s : ℕ) + (s : ℕ) = (r : ℕ) := by omega
    rw [h2, Nat.mod_eq_of_lt r.isLt]
  · have hlt : (r : ℕ) + N₃ - (s : ℕ) < N₃ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : (r : ℕ) + N₃ - (s : ℕ) + (s : ℕ) = (r : ℕ) + N₃ := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private lemma fin_neg_index_eq {N₃ : ℕ} [NeZero N₃] (k : Fin N₃) :
    (⟨(N₃ - (k : ℕ)) % N₃, Nat.mod_lt _ (NeZero.pos N₃)⟩ : Fin N₃) = -k := by
  refine eq_neg_of_add_eq_zero_left ?_
  ext
  rw [Fin.val_add, Fin.val_zero]
  dsimp only [Fin.val_mk]
  by_cases hk : (k : ℕ) = 0
  · simp [hk]
  · have hlt : N₃ - (k : ℕ) < N₃ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : N₃ - (k : ℕ) + (k : ℕ) = N₃ := by omega
    rw [hsum, Nat.mod_self]

/-- Canonical `𝕜`-linear equivalence between `ThirdOrderTensor 𝕜 N₁ N₂ N₃` and
`Matrix.TProduct.Tensor3 N₁ N₂ N₃ 𝕜`. -/
def toTProductEquiv (𝕜 : Type*) [RCLike 𝕜] (N₁ N₂ N₃ : ℕ) :
    ThirdOrderTensor 𝕜 N₁ N₂ N₃ ≃ₗ[𝕜] Matrix.TProduct.Tensor3 N₁ N₂ N₃ 𝕜 where
  toFun := entry
  invFun := ofFn
  left_inv := ofFn_entry
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toTProductEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    toTProductEquiv 𝕜 N₁ N₂ N₃ A i j k = A.entry i j k := rfl

@[simp, grind =]
theorem toTProductEquiv_symm_apply {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    (X : Matrix.TProduct.Tensor3 N₁ N₂ N₃ 𝕜) :
    (toTProductEquiv 𝕜 N₁ N₂ N₃).symm X = ofFn X := rfl

@[simp]
theorem frontalSlice_toTProductEquiv {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    Matrix.TProduct.frontalSlice (toTProductEquiv 𝕜 N₁ N₂ N₃ A) k = A.frontalSlice k := rfl

/-- Canonical `𝕜`-linear equivalence between `ThirdOrderTensor 𝕜 N₁ N₂ N₃` and
`TubalTensor.Tensor3 𝕜 N₁ N₂ N₃`. -/
def toTubalTensorEquiv (𝕜 : Type*) [RCLike 𝕜] (N₁ N₂ N₃ : ℕ) :
    ThirdOrderTensor 𝕜 N₁ N₂ N₃ ≃ₗ[𝕜] TubalTensor.Tensor3 𝕜 N₁ N₂ N₃ where
  toFun := entry
  invFun := ofFn
  left_inv := ofFn_entry
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toTubalTensorEquiv_apply {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    toTubalTensorEquiv 𝕜 N₁ N₂ N₃ A i j k = A.entry i j k := rfl

@[simp, grind =]
theorem toTubalTensorEquiv_symm_apply {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    (X : TubalTensor.Tensor3 𝕜 N₁ N₂ N₃) :
    (toTubalTensorEquiv 𝕜 N₁ N₂ N₃).symm X = ofFn X := rfl

@[simp]
theorem frontalSlice_toTubalTensorEquiv {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) (k : Fin N₃) :
    TubalTensor.frontalSlice (toTubalTensorEquiv 𝕜 N₁ N₂ N₃ A) k = A.frontalSlice k := rfl

/-- Over `ℝ`, `toTubalTensorEquiv ℝ N₁ N₂ N₃` coincides identically with
`(TubalTensor.tensor3EuclideanLinearEquiv N₁ N₂ N₃).symm`. -/
theorem toTubalTensorEquiv_real_eq_symm_tensor3EuclideanLinearEquiv (N₁ N₂ N₃ : ℕ) :
    toTubalTensorEquiv ℝ N₁ N₂ N₃ =
      (TubalTensor.tensor3EuclideanLinearEquiv N₁ N₂ N₃).symm :=
  rfl

/-- `toTProductEquiv ℝ` intertwines `ThirdOrderTensor.tProd` with `Matrix.TProduct.tMul`. -/
theorem toTProductEquiv_tProd {N₁ N₂ K N₃ : ℕ} [NeZero N₃]
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (C : ThirdOrderTensor ℝ N₂ K N₃) :
    toTProductEquiv ℝ N₁ K N₃ (tProd A C) =
      Matrix.TProduct.tMul (toTProductEquiv ℝ N₁ N₂ N₃ A) (toTProductEquiv ℝ N₂ K N₃ C) := by
  funext i l r
  rw [toTProductEquiv_apply, entry_tProd, Matrix.TProduct.tMul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft r) _ _ fun s ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, toTProductEquiv_apply, toTProductEquiv_apply]

/-- `toTProductEquiv ℝ` intertwines `ThirdOrderTensor.tTranspose` with
`Matrix.TProduct.tTranspose`. -/
theorem toTProductEquiv_tTranspose {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toTProductEquiv ℝ N₂ N₁ N₃ (tTranspose A) =
      Matrix.TProduct.tTranspose (toTProductEquiv ℝ N₁ N₂ N₃ A) := by
  funext j i k
  rw [toTProductEquiv_apply, entry_tTranspose, Matrix.TProduct.tTranspose_apply,
    toTProductEquiv_apply]

/-- `toTProductEquiv ℝ` maps `tIdentity ℝ N₁ N₃` to `Matrix.TProduct.tId N₁ N₃`. -/
theorem toTProductEquiv_tIdentity (N₁ N₃ : ℕ) [NeZero N₃] :
    toTProductEquiv ℝ N₁ N₁ N₃ (tIdentity ℝ N₁ N₃) = Matrix.TProduct.tId N₁ N₃ := by
  funext i j k
  rw [toTProductEquiv_apply, tIdentity_def, entry_ofFrontalSlices, Matrix.TProduct.tId_apply]
  by_cases hk : k = 0
  · subst hk; simp [Matrix.one_apply]
  · simp [hk]

/-- `toTubalTensorEquiv ℝ` intertwines `ThirdOrderTensor.tProd` with `TubalTensor.tProd`. -/
theorem toTubalTensorEquiv_tProd {N₁ N₂ K N₃ : ℕ} [NeZero N₃]
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (C : ThirdOrderTensor ℝ N₂ K N₃) :
    toTubalTensorEquiv ℝ N₁ K N₃ (tProd A C) =
      TubalTensor.tProd (toTubalTensorEquiv ℝ N₁ N₂ N₃ A)
        (toTubalTensorEquiv ℝ N₂ K N₃ C) := by
  funext i l r
  have htprod :
      TubalTensor.tProd (toTubalTensorEquiv ℝ N₁ N₂ N₃ A)
          (toTubalTensorEquiv ℝ N₂ K N₃ C) i l r =
        ∑ j : Fin N₂, ∑ s : Fin N₃,
          A.entry i j ⟨((r : ℕ) + N₃ - (s : ℕ)) % N₃, Nat.mod_lt _ (NeZero.pos N₃)⟩ *
            C.entry j l s :=
    rfl
  rw [toTubalTensorEquiv_apply, entry_tProd, htprod, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fin_sub_index_eq]

/-- `toTubalTensorEquiv` intertwines `ThirdOrderTensor.tConjTranspose` with
`TubalTensor.tTranspose`. -/
theorem toTubalTensorEquiv_tConjTranspose {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ : ℕ}
    [NeZero N₃] (A : ThirdOrderTensor 𝕜 N₁ N₂ N₃) :
    toTubalTensorEquiv 𝕜 N₂ N₁ N₃ (tConjTranspose A) =
      TubalTensor.tTranspose (toTubalTensorEquiv 𝕜 N₁ N₂ N₃ A) := by
  funext j i k
  have httr :
      TubalTensor.tTranspose (toTubalTensorEquiv 𝕜 N₁ N₂ N₃ A) j i k =
        star (A.entry i j ⟨(N₃ - (k : ℕ)) % N₃, Nat.mod_lt _ (NeZero.pos N₃)⟩) :=
    rfl
  rw [toTubalTensorEquiv_apply, entry_tConjTranspose, httr, fin_neg_index_eq]

/-- `toTubalTensorEquiv ℝ` intertwines `ThirdOrderTensor.tTranspose` with `TubalTensor.tTranspose`.
-/
theorem toTubalTensorEquiv_tTranspose {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toTubalTensorEquiv ℝ N₂ N₁ N₃ (tTranspose A) =
      TubalTensor.tTranspose (toTubalTensorEquiv ℝ N₁ N₂ N₃ A) :=
  toTubalTensorEquiv_tConjTranspose A

/-- `toTubalTensorEquiv ℝ` maps `tIdentity ℝ N₁ N₃` to `TubalTensor.tEye ℝ N₁`. -/
theorem toTubalTensorEquiv_tIdentity (N₁ N₃ : ℕ) [NeZero N₃] :
    toTubalTensorEquiv ℝ N₁ N₁ N₃ (tIdentity ℝ N₁ N₃) =
      (TubalTensor.tEye ℝ N₁ : TubalTensor.Tensor3 ℝ N₁ N₁ N₃) := by
  funext i j k
  have hteye :
      (TubalTensor.tEye ℝ N₁ : TubalTensor.Tensor3 ℝ N₁ N₁ N₃) i j k =
        if i = j ∧ (k : ℕ) = 0 then 1 else 0 :=
    rfl
  rw [toTubalTensorEquiv_apply, tIdentity_def, entry_ofFrontalSlices, hteye]
  by_cases hk : k = 0
  · subst hk
    by_cases hij : i = j <;> simp [hij]
  · have hk' : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk, hk']

end Bridge

end ThirdOrderTensor

end Matrix
