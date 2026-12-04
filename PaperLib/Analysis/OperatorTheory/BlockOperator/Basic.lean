module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Two-by-Two Block Continuous Linear Operators

Algebraic calculus and operator-norm bounds for `2 × 2` block continuous linear operators
`E₁ × E₂ →L[𝕜] F₁ × F₂` on products of topological modules and seminormed or normed spaces.

## Main definitions

* `PaperLib.ContinuousLinearMap.fromBlocks`: builds a `2 × 2` block operator
  `E₁ × E₂ →L[𝕜] F₁ × F₂` from four continuous linear maps.
* `PaperLib.ContinuousLinearMap.block₁₁`, `PaperLib.ContinuousLinearMap.block₁₂`,
  `PaperLib.ContinuousLinearMap.block₂₁`, `PaperLib.ContinuousLinearMap.block₂₂`: extract the four
  block entries of a continuous linear map `E₁ × E₂ →L[𝕜] F₁ × F₂`.

## Main results

* Definitional equations (`PaperLib.ContinuousLinearMap.fromBlocks_def`,
  `PaperLib.ContinuousLinearMap.block₁₁_def`, `PaperLib.ContinuousLinearMap.block₁₂_def`,
  `PaperLib.ContinuousLinearMap.block₂₁_def`, `PaperLib.ContinuousLinearMap.block₂₂_def`,
  `PaperLib.ContinuousLinearMap.fromBlocks_apply`, `PaperLib.ContinuousLinearMap.block₁₁_apply`,
  `PaperLib.ContinuousLinearMap.block₁₂_apply`, `PaperLib.ContinuousLinearMap.block₂₁_apply`,
  `PaperLib.ContinuousLinearMap.block₂₂_apply`).
* Extensionality, reconstruction, and algebraic calculus
  (`PaperLib.ContinuousLinearMap.fromBlocks_eq_iff`,
  `PaperLib.ContinuousLinearMap.eq_iff_blocks`,
  `PaperLib.ContinuousLinearMap.fromBlocks_blocks`,
  `PaperLib.ContinuousLinearMap.fromBlocks_comp`, `PaperLib.ContinuousLinearMap.fromBlocks_mul`,
  `PaperLib.ContinuousLinearMap.fromBlocks_pow_two`).
* Operator-norm bounds (`PaperLib.ContinuousLinearMap.opNorm_block₁₁_le`,
  `PaperLib.ContinuousLinearMap.opNorm_block₁₂_le`,
  `PaperLib.ContinuousLinearMap.opNorm_block₂₁_le`,
  `PaperLib.ContinuousLinearMap.opNorm_block₂₂_le`,
  `PaperLib.ContinuousLinearMap.opNorm_fromBlocks_le`,
  `PaperLib.ContinuousLinearMap.opNorm_le_max_blocks`,
  `PaperLib.ContinuousLinearMap.opNorm_fromBlocks_diag`,
  `PaperLib.ContinuousLinearMap.opNorm_fromBlocks_antiDiag`).
* Concrete Banach-space witnesses on `ℂ × ℂ` and `ℂ × (ℂ × ℂ)`
  (`PaperLib.ContinuousLinearMap.exists_noncomm_fromBlocks_complex`,
  `PaperLib.ContinuousLinearMap.exists_projection_shift_fromBlocks_complexProd`).

## References

* C. D. Meyer, *Generalized Inverses of Block Triangular Matrices*,
  SIAM Journal on Applied Mathematics (1970), DOI: 10.1137/0119075.
* C. D. Meyer and N. J. Rose, *The Index and the Drazin Inverse of Block Triangular Matrices*,
  SIAM Journal on Applied Mathematics (1977), DOI: 10.1137/0133001.
* C. Tretter, *Spectral Theory of Block Operator Matrices and Applications*,
  Imperial College Press, 2008, DOI: 10.1142/p493.
* J. B. Conway, *A Course in Functional Analysis*,
  Springer, 2007, DOI: 10.1007/978-1-4757-4383-8.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*,
  Society for Industrial and Applied Mathematics, 2009, DOI: 10.1137/1.9780898719048.
-/

public section

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section TopologicalSemiring

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [Semiring 𝕜]
  [TopologicalSpace E₁] [AddCommMonoid E₁] [Module 𝕜 E₁]
  [TopologicalSpace E₂] [AddCommMonoid E₂] [Module 𝕜 E₂]
  [TopologicalSpace F₁] [AddCommMonoid F₁] [Module 𝕜 F₁]
  [TopologicalSpace F₂] [AddCommMonoid F₂] [Module 𝕜 F₂]

/-- The `(1, 1)` block entry `π₁ ∘ M ∘ ι₁` of a continuous linear map
`M : E₁ × E₂ →L[𝕜] F₁ × F₂`. -/
def block₁₁ (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : E₁ →L[𝕜] F₁ :=
  (fst 𝕜 F₁ F₂).comp (M.comp (inl 𝕜 E₁ E₂))

/-- The `(1, 2)` block entry `π₁ ∘ M ∘ ι₂` of a continuous linear map
`M : E₁ × E₂ →L[𝕜] F₁ × F₂`. -/
def block₁₂ (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : E₂ →L[𝕜] F₁ :=
  (fst 𝕜 F₁ F₂).comp (M.comp (inr 𝕜 E₁ E₂))

/-- The `(2, 1)` block entry `π₂ ∘ M ∘ ι₁` of a continuous linear map
`M : E₁ × E₂ →L[𝕜] F₁ × F₂`. -/
def block₂₁ (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : E₁ →L[𝕜] F₂ :=
  (snd 𝕜 F₁ F₂).comp (M.comp (inl 𝕜 E₁ E₂))

/-- The `(2, 2)` block entry `π₂ ∘ M ∘ ι₂` of a continuous linear map
`M : E₁ × E₂ →L[𝕜] F₁ × F₂`. -/
def block₂₂ (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : E₂ →L[𝕜] F₂ :=
  (snd 𝕜 F₁ F₂).comp (M.comp (inr 𝕜 E₁ E₂))

theorem block₁₁_def (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₁ M = (fst 𝕜 F₁ F₂).comp (M.comp (inl 𝕜 E₁ E₂)) := by rfl

theorem block₁₂_def (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₂ M = (fst 𝕜 F₁ F₂).comp (M.comp (inr 𝕜 E₁ E₂)) := by rfl

theorem block₂₁_def (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₁ M = (snd 𝕜 F₁ F₂).comp (M.comp (inl 𝕜 E₁ E₂)) := by rfl

theorem block₂₂_def (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₂ M = (snd 𝕜 F₁ F₂).comp (M.comp (inr 𝕜 E₁ E₂)) := by rfl

@[simp, grind =]
theorem block₁₁_apply (M : E₁ × E₂ →L[𝕜] F₁ × F₂) (x₁ : E₁) :
    block₁₁ M x₁ = (M (x₁, 0)).1 := by rfl

@[simp, grind =]
theorem block₁₂_apply (M : E₁ × E₂ →L[𝕜] F₁ × F₂) (x₂ : E₂) :
    block₁₂ M x₂ = (M (0, x₂)).1 := by rfl

@[simp, grind =]
theorem block₂₁_apply (M : E₁ × E₂ →L[𝕜] F₁ × F₂) (x₁ : E₁) :
    block₂₁ M x₁ = (M (x₁, 0)).2 := by rfl

@[simp, grind =]
theorem block₂₂_apply (M : E₁ × E₂ →L[𝕜] F₁ × F₂) (x₂ : E₂) :
    block₂₂ M x₂ = (M (0, x₂)).2 := by rfl

@[simp, grind =]
theorem block₁₁_zero : block₁₁ (0 : E₁ × E₂ →L[𝕜] F₁ × F₂) = 0 := by rfl

@[simp, grind =]
theorem block₁₂_zero : block₁₂ (0 : E₁ × E₂ →L[𝕜] F₁ × F₂) = 0 := by rfl

@[simp, grind =]
theorem block₂₁_zero : block₂₁ (0 : E₁ × E₂ →L[𝕜] F₁ × F₂) = 0 := by rfl

@[simp, grind =]
theorem block₂₂_zero : block₂₂ (0 : E₁ × E₂ →L[𝕜] F₁ × F₂) = 0 := by rfl

@[simp, grind =]
theorem block₁₁_id :
    block₁₁ (_root_.ContinuousLinearMap.id 𝕜 (E₁ × E₂)) =
      _root_.ContinuousLinearMap.id 𝕜 E₁ := by rfl

@[simp, grind =]
theorem block₁₂_id :
    block₁₂ (_root_.ContinuousLinearMap.id 𝕜 (E₁ × E₂)) = (0 : E₂ →L[𝕜] E₁) := by rfl

@[simp, grind =]
theorem block₂₁_id :
    block₂₁ (_root_.ContinuousLinearMap.id 𝕜 (E₁ × E₂)) = (0 : E₁ →L[𝕜] E₂) := by rfl

@[simp, grind =]
theorem block₂₂_id :
    block₂₂ (_root_.ContinuousLinearMap.id 𝕜 (E₁ × E₂)) =
      _root_.ContinuousLinearMap.id 𝕜 E₂ := by rfl

@[simp, grind =]
theorem block₁₁_one : block₁₁ (1 : E₁ × E₂ →L[𝕜] E₁ × E₂) = 1 := by rfl

@[simp, grind =]
theorem block₁₂_one : block₁₂ (1 : E₁ × E₂ →L[𝕜] E₁ × E₂) = 0 := by rfl

@[simp, grind =]
theorem block₂₁_one : block₂₁ (1 : E₁ × E₂ →L[𝕜] E₁ × E₂) = 0 := by rfl

@[simp, grind =]
theorem block₂₂_one : block₂₂ (1 : E₁ × E₂ →L[𝕜] E₁ × E₂) = 1 := by rfl

section BlockAdd

@[simp, grind =]
theorem block₁₁_add [ContinuousAdd F₁] [ContinuousAdd F₂] (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₁ (M + N) = block₁₁ M + block₁₁ N := by rfl

@[simp, grind =]
theorem block₁₂_add [ContinuousAdd F₁] [ContinuousAdd F₂] (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₂ (M + N) = block₁₂ M + block₁₂ N := by rfl

@[simp, grind =]
theorem block₂₁_add [ContinuousAdd F₁] [ContinuousAdd F₂] (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₁ (M + N) = block₂₁ M + block₂₁ N := by rfl

@[simp, grind =]
theorem block₂₂_add [ContinuousAdd F₁] [ContinuousAdd F₂] (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₂ (M + N) = block₂₂ M + block₂₂ N := by rfl

end BlockAdd

section BlockComp

variable {G₁ G₂ : Type*}
  [TopologicalSpace G₁] [AddCommMonoid G₁] [Module 𝕜 G₁]
  [TopologicalSpace G₂] [AddCommMonoid G₂] [Module 𝕜 G₂]

private lemma prod_split_map_add (M : F₁ × F₂ →L[𝕜] G₁ × G₂) (y : F₁ × F₂) :
    M y = M (y.1, 0) + M (0, y.2) := by
  have hy : (y.1, (0 : F₂)) + ((0 : F₁), y.2) = y := Prod.ext (add_zero y.1) (zero_add y.2)
  rw [← map_add, hy]

@[simp, grind =]
theorem block₁₁_comp [ContinuousAdd G₁]
    (M : F₁ × F₂ →L[𝕜] G₁ × G₂) (N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₁ (M.comp N) = (block₁₁ M).comp (block₁₁ N) + (block₁₂ M).comp (block₂₁ N) := by
  ext x; simp [prod_split_map_add M (N (x, 0))]

@[simp, grind =]
theorem block₁₂_comp [ContinuousAdd G₁]
    (M : F₁ × F₂ →L[𝕜] G₁ × G₂) (N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₂ (M.comp N) = (block₁₁ M).comp (block₁₂ N) + (block₁₂ M).comp (block₂₂ N) := by
  ext x; simp [prod_split_map_add M (N (0, x))]

@[simp, grind =]
theorem block₂₁_comp [ContinuousAdd G₂]
    (M : F₁ × F₂ →L[𝕜] G₁ × G₂) (N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₁ (M.comp N) = (block₂₁ M).comp (block₁₁ N) + (block₂₂ M).comp (block₂₁ N) := by
  ext x; simp [prod_split_map_add M (N (x, 0))]

@[simp, grind =]
theorem block₂₂_comp [ContinuousAdd G₂]
    (M : F₁ × F₂ →L[𝕜] G₁ × G₂) (N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₂ (M.comp N) = (block₂₁ M).comp (block₁₂ N) + (block₂₂ M).comp (block₂₂ N) := by
  ext x; simp [prod_split_map_add M (N (0, x))]

@[simp, grind =]
theorem block₁₁_mul [ContinuousAdd E₁] (M N : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₁₁ (M * N) = (block₁₁ M).comp (block₁₁ N) + (block₁₂ M).comp (block₂₁ N) :=
  block₁₁_comp M N

@[simp, grind =]
theorem block₁₂_mul [ContinuousAdd E₁] (M N : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₁₂ (M * N) = (block₁₁ M).comp (block₁₂ N) + (block₁₂ M).comp (block₂₂ N) :=
  block₁₂_comp M N

@[simp, grind =]
theorem block₂₁_mul [ContinuousAdd E₂] (M N : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₂₁ (M * N) = (block₂₁ M).comp (block₁₁ N) + (block₂₂ M).comp (block₂₁ N) :=
  block₂₁_comp M N

@[simp, grind =]
theorem block₂₂_mul [ContinuousAdd E₂] (M N : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₂₂ (M * N) = (block₂₁ M).comp (block₁₂ N) + (block₂₂ M).comp (block₂₂ N) :=
  block₂₂_comp M N

@[simp, grind =]
theorem block₁₁_pow_two [ContinuousAdd E₁] (M : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₁₁ (M ^ 2) = block₁₁ M ^ 2 + (block₁₂ M).comp (block₂₁ M) := by
  rw [pow_two, block₁₁_mul]; rfl

@[simp, grind =]
theorem block₁₂_pow_two [ContinuousAdd E₁] (M : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₁₂ (M ^ 2) = (block₁₁ M).comp (block₁₂ M) + (block₁₂ M).comp (block₂₂ M) := by
  rw [pow_two, block₁₂_mul]

@[simp, grind =]
theorem block₂₁_pow_two [ContinuousAdd E₂] (M : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₂₁ (M ^ 2) = (block₂₁ M).comp (block₁₁ M) + (block₂₂ M).comp (block₂₁ M) := by
  rw [pow_two, block₂₁_mul]

@[simp, grind =]
theorem block₂₂_pow_two [ContinuousAdd E₂] (M : E₁ × E₂ →L[𝕜] E₁ × E₂) :
    block₂₂ (M ^ 2) = (block₂₁ M).comp (block₁₂ M) + block₂₂ M ^ 2 := by
  rw [pow_two, block₂₂_mul]; rfl

end BlockComp

section ContinuousAddCodomain

variable [ContinuousAdd F₁] [ContinuousAdd F₂]

/-- Construct a `2 × 2` block continuous linear operator `E₁ × E₂ →L[𝕜] F₁ × F₂` from four block
entries `A`, `B`, `C`, `D`. -/
def fromBlocks (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    E₁ × E₂ →L[𝕜] F₁ × F₂ :=
  (A.coprod B).prod (C.coprod D)

theorem fromBlocks_def (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) : fromBlocks A B C D = (A.coprod B).prod (C.coprod D) := by rfl

@[simp, grind =]
theorem fromBlocks_apply (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) (x : E₁ × E₂) :
    fromBlocks A B C D x = (A x.1 + B x.2, C x.1 + D x.2) := by rfl

@[simp, grind =]
theorem block₁₁_fromBlocks (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) : block₁₁ (fromBlocks A B C D) = A := by ext; simp

@[simp, grind =]
theorem block₁₂_fromBlocks (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) : block₁₂ (fromBlocks A B C D) = B := by ext; simp

@[simp, grind =]
theorem block₂₁_fromBlocks (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) : block₂₁ (fromBlocks A B C D) = C := by ext; simp

@[simp, grind =]
theorem block₂₂_fromBlocks (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) : block₂₂ (fromBlocks A B C D) = D := by ext; simp

/-- Every continuous linear operator between product modules equals `fromBlocks` of its four
block entries. -/
@[simp, grind =]
theorem fromBlocks_blocks (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    fromBlocks (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M) = M := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
  have hx : (x.1, (0 : E₂)) + ((0 : E₁), x.2) = x := Prod.ext (add_zero x.1) (zero_add x.2)
  refine Prod.ext ?_ ?_
  · simp only [fromBlocks_apply, block₁₁_apply, block₁₂_apply, ← Prod.fst_add, ← map_add, hx]
  · simp only [fromBlocks_apply, block₂₁_apply, block₂₂_apply, ← Prod.snd_add, ← map_add, hx]

/-- Two `2 × 2` block operators are equal if and only if all four corresponding blocks agree. -/
@[grind =]
theorem fromBlocks_eq_iff {A₁ A₂ : E₁ →L[𝕜] F₁} {B₁ B₂ : E₂ →L[𝕜] F₁}
    {C₁ C₂ : E₁ →L[𝕜] F₂} {D₁ D₂ : E₂ →L[𝕜] F₂} :
    fromBlocks A₁ B₁ C₁ D₁ = fromBlocks A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg block₁₁ h, by simpa using congrArg block₁₂ h,
    by simpa using congrArg block₂₁ h, by simpa using congrArg block₂₂ h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Two continuous linear maps between product modules are equal if and only if their four block
entries agree. -/
theorem eq_iff_blocks {M N : E₁ × E₂ →L[𝕜] F₁ × F₂} :
    M = N ↔ block₁₁ M = block₁₁ N ∧ block₁₂ M = block₁₂ N ∧
      block₂₁ M = block₂₁ N ∧ block₂₂ M = block₂₂ N := by
  conv_lhs => rw [← fromBlocks_blocks M, ← fromBlocks_blocks N]
  exact fromBlocks_eq_iff

@[simp, grind =]
theorem fromBlocks_zero :
    fromBlocks (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) = 0 := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)

@[simp, grind =]
theorem fromBlocks_add (A₁ : E₁ →L[𝕜] F₁) (B₁ : E₂ →L[𝕜] F₁) (C₁ : E₁ →L[𝕜] F₂)
    (D₁ : E₂ →L[𝕜] F₂) (A₂ : E₁ →L[𝕜] F₁) (B₂ : E₂ →L[𝕜] F₁) (C₂ : E₁ →L[𝕜] F₂)
    (D₂ : E₂ →L[𝕜] F₂) :
    fromBlocks A₁ B₁ C₁ D₁ + fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_
  · simp only [add_apply, fromBlocks_apply, Prod.fst_add]; abel
  · simp only [add_apply, fromBlocks_apply, Prod.snd_add]; abel

end ContinuousAddCodomain

section Endomorphisms

variable [ContinuousAdd E₁] [ContinuousAdd E₂]

@[simp, grind =]
theorem fromBlocks_id :
    fromBlocks (.id 𝕜 E₁) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (.id 𝕜 E₂) =
      .id 𝕜 (E₁ × E₂) := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)

@[simp, grind =]
theorem fromBlocks_one :
    fromBlocks (1 : E₁ →L[𝕜] E₁) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (1 : E₂ →L[𝕜] E₂) = 1 :=
  fromBlocks_id

end Endomorphisms

section CompAndMul

variable {G₁ G₂ : Type*}
  [TopologicalSpace G₁] [AddCommMonoid G₁] [Module 𝕜 G₁] [ContinuousAdd G₁]
  [TopologicalSpace G₂] [AddCommMonoid G₂] [Module 𝕜 G₂] [ContinuousAdd G₂]
  [ContinuousAdd F₁] [ContinuousAdd F₂]

/-- Composition of composable `2 × 2` block operators follows `2 × 2` block-matrix
multiplication. -/
@[simp, grind =]
theorem fromBlocks_comp (A₁₁ : F₁ →L[𝕜] G₁) (A₁₂ : F₂ →L[𝕜] G₁)
    (A₂₁ : F₁ →L[𝕜] G₂) (A₂₂ : F₂ →L[𝕜] G₂)
    (B₁₁ : E₁ →L[𝕜] F₁) (B₁₂ : E₂ →L[𝕜] F₁) (B₂₁ : E₁ →L[𝕜] F₂) (B₂₂ : E₂ →L[𝕜] F₂) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).comp (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) =
      fromBlocks (A₁₁ ∘L B₁₁ + A₁₂ ∘L B₂₁) (A₁₁ ∘L B₁₂ + A₁₂ ∘L B₂₂)
        (A₂₁ ∘L B₁₁ + A₂₂ ∘L B₂₁) (A₂₁ ∘L B₁₂ + A₂₂ ∘L B₂₂) := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_
  · simp only [comp_apply, fromBlocks_apply, map_add, add_apply]; abel
  · simp only [comp_apply, fromBlocks_apply, map_add, add_apply]; abel

end CompAndMul

section MulAndPow

variable [ContinuousAdd E₁] [ContinuousAdd E₂]

/-- Multiplication of `2 × 2` block endomorphisms follows `2 × 2` block-matrix multiplication. -/
@[simp, grind =]
theorem fromBlocks_mul (A₁₁ : E₁ →L[𝕜] E₁) (A₁₂ : E₂ →L[𝕜] E₁)
    (A₂₁ : E₁ →L[𝕜] E₂) (A₂₂ : E₂ →L[𝕜] E₂)
    (B₁₁ : E₁ →L[𝕜] E₁) (B₁₂ : E₂ →L[𝕜] E₁) (B₂₁ : E₁ →L[𝕜] E₂) (B₂₂ : E₂ →L[𝕜] E₂) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks (A₁₁ ∘L B₁₁ + A₁₂ ∘L B₂₁) (A₁₁ ∘L B₁₂ + A₁₂ ∘L B₂₂)
        (A₂₁ ∘L B₁₁ + A₂₂ ∘L B₂₁) (A₂₁ ∘L B₁₂ + A₂₂ ∘L B₂₂) :=
  fromBlocks_comp A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂

/-- Squaring a `2 × 2` block endomorphism on `E₁ × E₂`. -/
@[simp, grind =]
theorem fromBlocks_pow_two (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂) :
    fromBlocks A B C D ^ 2 =
      fromBlocks (A ^ 2 + B ∘L C) (A ∘L B + B ∘L D) (C ∘L A + D ∘L C) (C ∘L B + D ^ 2) := by
  rw [pow_two, fromBlocks_mul]
  rfl

end MulAndPow

end TopologicalSemiring

section TopologicalRing

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [Ring 𝕜]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module 𝕜 E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module 𝕜 E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module 𝕜 F₁] [IsTopologicalAddGroup F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module 𝕜 F₂] [IsTopologicalAddGroup F₂]

@[simp, grind =]
theorem block₁₁_neg (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : block₁₁ (-M) = -block₁₁ M := by rfl

@[simp, grind =]
theorem block₁₂_neg (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : block₁₂ (-M) = -block₁₂ M := by rfl

@[simp, grind =]
theorem block₂₁_neg (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : block₂₁ (-M) = -block₂₁ M := by rfl

@[simp, grind =]
theorem block₂₂_neg (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : block₂₂ (-M) = -block₂₂ M := by rfl

@[simp, grind =]
theorem block₁₁_sub (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₁ (M - N) = block₁₁ M - block₁₁ N := by rfl

@[simp, grind =]
theorem block₁₂_sub (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₂ (M - N) = block₁₂ M - block₁₂ N := by rfl

@[simp, grind =]
theorem block₂₁_sub (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₁ (M - N) = block₂₁ M - block₂₁ N := by rfl

@[simp, grind =]
theorem block₂₂_sub (M N : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₂ (M - N) = block₂₂ M - block₂₂ N := by rfl

@[simp, grind =]
theorem fromBlocks_neg (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (D : E₂ →L[𝕜] F₂) : -fromBlocks A B C D = fromBlocks (-A) (-B) (-C) (-D) := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_
  · simp only [neg_apply, fromBlocks_apply, Prod.fst_neg, neg_add_rev]; abel
  · simp only [neg_apply, fromBlocks_apply, Prod.snd_neg, neg_add_rev]; abel

@[simp, grind =]
theorem fromBlocks_sub (A₁ : E₁ →L[𝕜] F₁) (B₁ : E₂ →L[𝕜] F₁) (C₁ : E₁ →L[𝕜] F₂)
    (D₁ : E₂ →L[𝕜] F₂) (A₂ : E₁ →L[𝕜] F₁) (B₂ : E₂ →L[𝕜] F₁) (C₂ : E₁ →L[𝕜] F₂)
    (D₂ : E₂ →L[𝕜] F₂) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

end TopologicalRing

section SMul

variable {𝕜 S E₁ E₂ F₁ F₂ : Type*} [Semiring 𝕜]
  [TopologicalSpace E₁] [AddCommMonoid E₁] [Module 𝕜 E₁]
  [TopologicalSpace E₂] [AddCommMonoid E₂] [Module 𝕜 E₂]
  [TopologicalSpace F₁] [AddCommMonoid F₁] [Module 𝕜 F₁]
  [TopologicalSpace F₂] [AddCommMonoid F₂] [Module 𝕜 F₂]
  [DistribSMul S F₁] [SMulCommClass 𝕜 S F₁] [ContinuousConstSMul S F₁]
  [DistribSMul S F₂] [SMulCommClass 𝕜 S F₂] [ContinuousConstSMul S F₂]

@[simp, grind =]
theorem block₁₁_smul (c : S) (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₁ (c • M) = c • block₁₁ M := by rfl

@[simp, grind =]
theorem block₁₂_smul (c : S) (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₁₂ (c • M) = c • block₁₂ M := by rfl

@[simp, grind =]
theorem block₂₁_smul (c : S) (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₁ (c • M) = c • block₂₁ M := by rfl

@[simp, grind =]
theorem block₂₂_smul (c : S) (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    block₂₂ (c • M) = c • block₂₂ M := by rfl

@[simp, grind =]
theorem fromBlocks_smul [ContinuousAdd F₁] [ContinuousAdd F₂] (c : S)
    (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    c • fromBlocks A B C D = fromBlocks (c • A) (c • B) (c • C) (c • D) := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)

end SMul

section NormBounds

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

private lemma opNorm_comp_proj_incl_le {X Y Z W : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    (π : Z →L[𝕜] W) (N : Y →L[𝕜] Z) (ι : X →L[𝕜] Y) (hπ : ‖π‖ ≤ 1) (hι : ‖ι‖ ≤ 1) :
    ‖π.comp (N.comp ι)‖ ≤ ‖N‖ :=
  (opNorm_comp_le π (N.comp ι)).trans <|
    (mul_le_mul hπ (opNorm_comp_le N ι) (norm_nonneg _) zero_le_one).trans <| by
      nlinarith [norm_nonneg N]

/-- The `(1, 1)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_block₁₁_le (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : ‖block₁₁ M‖ ≤ ‖M‖ := by
  rw [block₁₁_def]
  exact opNorm_comp_proj_incl_le _ M _ (norm_fst_le 𝕜 F₁ F₂) (norm_inl_le_one 𝕜 E₁ E₂)

/-- The `(1, 2)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_block₁₂_le (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : ‖block₁₂ M‖ ≤ ‖M‖ := by
  rw [block₁₂_def]
  exact opNorm_comp_proj_incl_le _ M _ (norm_fst_le 𝕜 F₁ F₂) (norm_inr_le_one 𝕜 E₁ E₂)

/-- The `(2, 1)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_block₂₁_le (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : ‖block₂₁ M‖ ≤ ‖M‖ := by
  rw [block₂₁_def]
  exact opNorm_comp_proj_incl_le _ M _ (norm_snd_le 𝕜 F₁ F₂) (norm_inl_le_one 𝕜 E₁ E₂)

/-- The `(2, 2)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_block₂₂_le (M : E₁ × E₂ →L[𝕜] F₁ × F₂) : ‖block₂₂ M‖ ≤ ‖M‖ := by
  rw [block₂₂_def]
  exact opNorm_comp_proj_incl_le _ M _ (norm_snd_le 𝕜 F₁ F₂) (norm_inr_le_one 𝕜 E₁ E₂)

/-- The operator norm of `fromBlocks A B C D` is at most `max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖)`. -/
theorem opNorm_fromBlocks_le (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁)
    (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [fromBlocks_def, opNorm_prod, Prod.norm_def]
  exact max_le_max (opNorm_coprod_le A B) (opNorm_coprod_le C D)

/-- Operator norm upper bound for `M : E₁ × E₂ →L[𝕜] F₁ × F₂` in terms of its block entries. -/
theorem opNorm_le_max_blocks (M : E₁ × E₂ →L[𝕜] F₁ × F₂) :
    ‖M‖ ≤ max (‖block₁₁ M‖ + ‖block₁₂ M‖) (‖block₂₁ M‖ + ‖block₂₂ M‖) := by
  conv_lhs => rw [← fromBlocks_blocks M]
  exact opNorm_fromBlocks_le (block₁₁ M) (block₁₂ M) (block₂₁ M) (block₂₂ M)

/-- A block-diagonal operator `fromBlocks A 0 0 D` has operator norm `max ‖A‖ ‖D‖`. -/
@[simp]
theorem opNorm_fromBlocks_diag (A : E₁ →L[𝕜] F₁) (D : E₂ →L[𝕜] F₂) :
    ‖fromBlocks A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D‖ = max ‖A‖ ‖D‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · simpa only [opNorm_zero, add_zero, zero_add] using
      opNorm_fromBlocks_le A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D
  · simpa only [block₁₁_fromBlocks] using
      opNorm_block₁₁_le (fromBlocks A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D)
  · simpa only [block₂₂_fromBlocks] using
      opNorm_block₂₂_le (fromBlocks A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D)

/-- An anti-diagonal block operator `fromBlocks 0 B C 0` has operator norm `max ‖B‖ ‖C‖`. -/
@[simp]
theorem opNorm_fromBlocks_antiDiag (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) :
    ‖fromBlocks (0 : E₁ →L[𝕜] F₁) B C (0 : E₂ →L[𝕜] F₂)‖ = max ‖B‖ ‖C‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · simpa only [opNorm_zero, zero_add, add_zero] using
      opNorm_fromBlocks_le (0 : E₁ →L[𝕜] F₁) B C (0 : E₂ →L[𝕜] F₂)
  · simpa only [block₁₂_fromBlocks] using
      opNorm_block₁₂_le (fromBlocks (0 : E₁ →L[𝕜] F₁) B C (0 : E₂ →L[𝕜] F₂))
  · simpa only [block₂₁_fromBlocks] using
      opNorm_block₂₁_le (fromBlocks (0 : E₁ →L[𝕜] F₁) B C (0 : E₂ →L[𝕜] F₂))

end NormBounds

section Witnesses

/-- Concrete Banach-space witness on `ℂ × ℂ`: a projection `P` and nilpotent shift `S` that do
not commute (`P * S ≠ S * P`), with exact operator norms `‖P‖ = 1`, `‖S‖ = 1`, and
`‖P + S‖ = 2` attaining `opNorm_fromBlocks_le`. -/
theorem exists_noncomm_fromBlocks_complex :
    ∃ P S : ℂ × ℂ →L[ℂ] ℂ × ℂ,
      P ^ 2 = P ∧ S ^ 2 = 0 ∧ P * S ≠ S * P ∧ ‖P‖ = 1 ∧ ‖S‖ = 1 ∧ ‖P + S‖ = 2 := by
  let P : ℂ × ℂ →L[ℂ] ℂ × ℂ := fromBlocks 1 0 0 0
  let S : ℂ × ℂ →L[ℂ] ℂ × ℂ := fromBlocks 0 1 0 0
  have hP2 : P ^ 2 = P := by
    simp [P, fromBlocks_pow_two]
  have hS2 : S ^ 2 = 0 := by
    simp [S, fromBlocks_pow_two]
  have hPS_ne : P * S ≠ S * P := by
    have hPS : P * S = S := by
      simp only [P, S, fromBlocks_mul, comp_zero, zero_comp, add_zero]
      congr 1
    have hSP : S * P = 0 := by
      simp only [P, S, fromBlocks_mul, comp_zero, zero_comp, add_zero, fromBlocks_zero]
    rw [hPS, hSP]
    intro h0
    have h1 := DFunLike.congr_fun h0 (0, 1)
    simp [S] at h1
  have hP_norm : ‖P‖ = 1 := by
    simp [P, opNorm_fromBlocks_diag]
  have hS_norm : ‖S‖ = 1 := by
    simp [S, opNorm_fromBlocks_antiDiag]
  have hPS_norm : ‖P + S‖ = 2 := by
    have hle : ‖P + S‖ ≤ 2 := by
      rw [show P + S = (fromBlocks 1 1 0 0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) by simp [P, S]]
      have hbd := opNorm_fromBlocks_le (1 : ℂ →L[ℂ] ℂ) (1 : ℂ →L[ℂ] ℂ) 0 (0 : ℂ →L[ℂ] ℂ)
      simpa using hbd.trans_eq (by norm_num)
    have hge : (2 : ℝ) ≤ ‖P + S‖ := by
      have hv := (P + S).le_opNorm (1, 1)
      have hval : (P + S) (1, 1) = (2, 0) := by
        simp [P, S]; norm_num
      have hnorm_in : ‖((1 : ℂ), (1 : ℂ))‖ = 1 := by simp
      have hnorm_out : ‖((2 : ℂ), (0 : ℂ))‖ = 2 := by simp
      rw [hval, hnorm_in, hnorm_out, mul_one] at hv
      exact hv
    exact le_antisymm hle hge
  exact ⟨P, S, hP2, hS2, hPS_ne, hP_norm, hS_norm, hPS_norm⟩

/-- Concrete nested Banach-space witness on `ℂ × (ℂ × ℂ)`: a rank-2 block projection `P` and a
cross-factor projection-shift operator `S` (`S ^ 2 ≠ 0`, `S ^ 3 = 0`) that do not commute, with
exact norms `‖P‖ = 1`, `‖S‖ = 2`, and `‖S ^ 2‖ = 1`. -/
theorem exists_projection_shift_fromBlocks_complexProd :
    ∃ P S : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × (ℂ × ℂ),
      P ^ 2 = P ∧ S ^ 2 ≠ 0 ∧ S ^ 3 = 0 ∧ P * S = S ∧ P * S ≠ S * P ∧
        ‖P‖ = 1 ∧ ‖S‖ = 2 ∧ ‖S ^ 2‖ = 1 := by
  let Q : ℂ × ℂ →L[ℂ] ℂ × ℂ := fromBlocks 1 0 0 0
  let N : ℂ × ℂ →L[ℂ] ℂ × ℂ := fromBlocks 0 1 0 0
  let P : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × (ℂ × ℂ) := fromBlocks 1 0 0 Q
  let S : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × (ℂ × ℂ) := fromBlocks 0 (snd ℂ ℂ ℂ) (inl ℂ ℂ ℂ) N
  have hQ2 : Q ^ 2 = Q := by simp [Q]
  have hN2 : N ^ 2 = 0 := by simp [N]
  have hQN : Q ∘L N = N := by
    refine _root_.ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦
      Prod.ext (by simp [Q, N]) (by simp [Q, N])
  have hNQ : N ∘L Q = 0 := by
    refine _root_.ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦
      Prod.ext (by simp [Q, N]) (by simp [Q, N])
  have hQ_inl : Q ∘L inl ℂ ℂ ℂ = inl ℂ ℂ ℂ := by
    refine _root_.ContinuousLinearMap.ext fun z ↦ Prod.ext (by simp [Q]) (by simp [Q])
  have hsnd_Q : snd ℂ ℂ ℂ ∘L Q = 0 := by
    refine _root_.ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ by simp [Q]
  have hP2 : P ^ 2 = P := by
    simp [P, fromBlocks_pow_two, hQ2]
  have hsnd_inl : snd ℂ ℂ ℂ ∘L inl ℂ ℂ ℂ = 0 := by
    refine _root_.ContinuousLinearMap.ext fun z ↦ by simp
  have hsnd_N : snd ℂ ℂ ℂ ∘L N = 0 := by
    refine _root_.ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ by simp [N]
  have hN_inl : N ∘L inl ℂ ℂ ℂ = 0 := by
    refine _root_.ContinuousLinearMap.ext fun z ↦ Prod.ext (by simp [N]) (by simp [N])
  have hinl_snd : inl ℂ ℂ ℂ ∘L snd ℂ ℂ ℂ = N := by
    refine _root_.ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ Prod.ext (by simp [N]) (by simp [N])
  have hS2_eq : S ^ 2 = fromBlocks 0 0 0 N := by
    simp only [S, fromBlocks_pow_two, zero_pow two_ne_zero, zero_comp, comp_zero, hsnd_inl,
      hsnd_N, hN_inl, hinl_snd, hN2, add_zero]
  have hS2_ne : S ^ 2 ≠ 0 := by
    intro h0
    have hv := DFunLike.congr_fun h0 (0, (0, 1))
    simp [hS2_eq, N] at hv
  have hS3 : S ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hS2_eq]
    have hN2' : N ∘L N = 0 := by
      refine _root_.ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ Prod.ext (by simp [N]) (by simp [N])
    simp only [S, fromBlocks_mul, comp_zero, zero_comp, add_zero, hN_inl, hN2', fromBlocks_zero]
  have hPS : P * S = S := by
    simp only [P, S, fromBlocks_mul, comp_zero, zero_comp, add_zero, zero_add, hQ_inl, hQN]
    congr 1
  have hSP : S * P = fromBlocks 0 0 (inl ℂ ℂ ℂ) 0 := by
    simp only [P, S, fromBlocks_mul, comp_zero, zero_comp, add_zero, hsnd_Q, hNQ]
    congr 1
  have hPS_ne : P * S ≠ S * P := by
    rw [hPS, hSP]
    intro hEq
    have hv := DFunLike.congr_fun hEq (0, (0, 1))
    simp [S] at hv
  have hP_norm : ‖P‖ = 1 := by
    have hQ_norm : ‖Q‖ = 1 := by simp [Q, opNorm_fromBlocks_diag]
    simp [P, opNorm_fromBlocks_diag, hQ_norm]
  have hN_norm : ‖N‖ = 1 := by simp [N, opNorm_fromBlocks_antiDiag]
  have hS_norm : ‖S‖ = 2 := by
    have hle : ‖S‖ ≤ 2 := by
      have hbd := opNorm_fromBlocks_le (0 : ℂ →L[ℂ] ℂ) (snd ℂ ℂ ℂ) (inl ℂ ℂ ℂ) N
      calc ‖S‖ ≤ max (‖(0 : ℂ →L[ℂ] ℂ)‖ + ‖snd ℂ ℂ ℂ‖) (‖inl ℂ ℂ ℂ‖ + ‖N‖) := hbd
        _ ≤ max (0 + 1) (1 + 1) := by
          gcongr
          · simp
          · exact norm_snd_le ℂ ℂ ℂ
          · exact norm_inl_le_one ℂ ℂ ℂ
          · exact hN_norm.le
        _ = 2 := by norm_num
    have hge : (2 : ℝ) ≤ ‖S‖ := by
      have hv := S.le_opNorm (1, (0, 1))
      have hval : S (1, (0, 1)) = (1, (2, 0)) := by
        simp [S, N]; norm_num
      have hnorm_in : ‖((1 : ℂ), ((0 : ℂ), (1 : ℂ)))‖ = 1 := by simp
      have hnorm_out : ‖((1 : ℂ), ((2 : ℂ), (0 : ℂ)))‖ = 2 := by simp
      rw [hval, hnorm_in, hnorm_out, mul_one] at hv
      exact hv
    exact le_antisymm hle hge
  have hS2_norm : ‖S ^ 2‖ = 1 := by
    simp [hS2_eq, opNorm_fromBlocks_diag, hN_norm]
  exact ⟨P, S, hP2, hS2_ne, hS3, hPS, hPS_ne, hP_norm, hS_norm, hS2_norm⟩

end Witnesses

end PaperLib.ContinuousLinearMap
