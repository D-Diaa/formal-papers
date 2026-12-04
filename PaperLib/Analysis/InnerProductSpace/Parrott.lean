module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Parrott's Block Contraction Lemma and Halmos Isometric Dilation

This module proves Parrott's `2 × 2` block contraction completion theorem and Halmos's isometric
dilation identity for Hilbert-space contractions over an arbitrary `RCLike` scalar field `𝕜`.

Given bounded operators `C : E₁ →L[𝕜] F₂`, `R : E₂ →L[𝕜] F₁`, and `D : E₂ →L[𝕜] F₂` between
complete Hilbert spaces satisfying `‖rowBlockOp C D‖ ≤ γ` and `‖colBlockOp R D‖ ≤ γ` for `γ ≥ 0`,
there exists a completion `X : E₁ →L[𝕜] F₁` such that the `2 × 2` block operator
`blockOp X R C D : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)` satisfies `‖blockOp X R C D‖ ≤ γ`.

## Main declarations

* `ContinuousLinearMap.rowBlockOp`, `ContinuousLinearMap.rowBlockOp_def`,
  `ContinuousLinearMap.rowBlockOp_apply`, `ContinuousLinearMap.rowBlockOp_adjoint`,
  `ContinuousLinearMap.rowBlockOp_comp_adjoint`: `1 × 2` row block operators and their adjoints.
* `ContinuousLinearMap.colBlockOp`, `ContinuousLinearMap.colBlockOp_def`,
  `ContinuousLinearMap.colBlockOp_apply`, `ContinuousLinearMap.colBlockOp_adjoint`,
  `ContinuousLinearMap.adjoint_colBlockOp_comp`: `2 × 1` column block operators and their adjoints.
* `ContinuousLinearMap.halmos_dilation_isometry`,
  `ContinuousLinearMap.halmos_dilation_opNorm_le_one`: Halmos's isometric `2 × 2` dilation of a
  contraction `D`.
* `ContinuousLinearMap.parrott_block_contraction`: Parrott's `2 × 2` block contraction theorem.
* `ContinuousLinearMap.exists_parrott_block_contraction_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 1)`.
-/

public section

open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

/-! ### Row and column `L²` block operators -/

section RowColDefs

variable {𝕜 E₁ E₂ F₁ F₂ G : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂] [SeminormedAddCommGroup G]
  [Module 𝕜 E₁] [Module 𝕜 E₂] [Module 𝕜 F₁] [Module 𝕜 F₂] [Module 𝕜 G]

/-- The `1 × 2` row block operator `[A, B] : WithLp 2 (E₁ × E₂) →L[𝕜] G`. -/
def rowBlockOp (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) : WithLp 2 (E₁ × E₂) →L[𝕜] G :=
  A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂

/-- Definitional expansion of `ContinuousLinearMap.rowBlockOp`. -/
theorem rowBlockOp_def (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) :
    rowBlockOp A B = A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂ := by rfl

@[simp, grind =]
theorem rowBlockOp_apply (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) (x : WithLp 2 (E₁ × E₂)) :
    rowBlockOp A B x = A x.fst + B x.snd := by rfl

@[simp, grind =]
theorem rowBlockOp_comp_inlL (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) :
    rowBlockOp A B ∘L WithLp.inlL 2 𝕜 E₁ E₂ = A := by ext x; simp

@[simp, grind =]
theorem rowBlockOp_comp_inrL (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) :
    rowBlockOp A B ∘L WithLp.inrL 2 𝕜 E₁ E₂ = B := by ext x; simp

/-- The `2 × 1` column block operator `[A; B] : G →L[𝕜] WithLp 2 (F₁ × F₂)`. -/
def colBlockOp (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) : G →L[𝕜] WithLp 2 (F₁ × F₂) :=
  WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L B

/-- Definitional expansion of `ContinuousLinearMap.colBlockOp`. -/
theorem colBlockOp_def (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) :
    colBlockOp A B = WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L B := by rfl

@[simp, grind =]
theorem colBlockOp_apply (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) (x : G) :
    colBlockOp A B x = WithLp.toLp 2 (A x, B x) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero (A x)) (zero_add (B x))

@[simp, grind =]
theorem fstL_comp_colBlockOp (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) :
    WithLp.fstL 2 𝕜 F₁ F₂ ∘L colBlockOp A B = A := by ext x; simp

@[simp, grind =]
theorem sndL_comp_colBlockOp (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) :
    WithLp.sndL 2 𝕜 F₁ F₂ ∘L colBlockOp A B = B := by ext x; simp

end RowColDefs

section RowColSMul

variable {𝕜 E₁ E₂ F₁ F₂ G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
  [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜 G]

/-- Scalar compatibility of `ContinuousLinearMap.rowBlockOp`. -/
theorem rowBlockOp_smul (c : 𝕜) (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) :
    rowBlockOp (c • A) (c • B) = c • rowBlockOp A B := by ext x; simp [smul_add]

/-- Scalar compatibility of `ContinuousLinearMap.colBlockOp`. -/
theorem colBlockOp_smul (c : 𝕜) (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) :
    colBlockOp (c • A) (c • B) = c • colBlockOp A B := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

end RowColSMul

section RowColAdjoint

variable {𝕜 E₁ E₂ F₁ F₂ G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Adjoint of a `1 × 2` row block operator:
`(rowBlockOp A B)† = WithLp.inlL 2 𝕜 E₁ E₂ ∘L A† + WithLp.inrL 2 𝕜 E₁ E₂ ∘L B†`. -/
@[simp, grind =]
theorem rowBlockOp_adjoint (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) :
    (rowBlockOp A B)† =
      WithLp.inlL 2 𝕜 E₁ E₂ ∘L A† + WithLp.inrL 2 𝕜 E₁ E₂ ∘L B† := by
  rw [rowBlockOp_def, map_add, adjoint_comp, adjoint_comp, WithLp.adjoint_fstL,
    WithLp.adjoint_sndL]

/-- Gram identity for a row block operator:
`rowBlockOp A B ∘L (rowBlockOp A B)† = A ∘L A† + B ∘L B†`. -/
theorem rowBlockOp_comp_adjoint (A : E₁ →L[𝕜] G) (B : E₂ →L[𝕜] G) :
    rowBlockOp A B ∘L (rowBlockOp A B)† = A ∘L A† + B ∘L B† := by
  rw [rowBlockOp_adjoint, comp_add, ← comp_assoc, rowBlockOp_comp_inlL,
    ← comp_assoc, rowBlockOp_comp_inrL]

/-- Adjoint of a `2 × 1` column block operator:
`(colBlockOp A B)† = A† ∘L WithLp.fstL 2 𝕜 F₁ F₂ + B† ∘L WithLp.sndL 2 𝕜 F₁ F₂`. -/
@[simp, grind =]
theorem colBlockOp_adjoint (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) :
    (colBlockOp A B)† =
      A† ∘L WithLp.fstL 2 𝕜 F₁ F₂ + B† ∘L WithLp.sndL 2 𝕜 F₁ F₂ := by
  rw [colBlockOp_def, map_add, adjoint_comp, adjoint_comp, WithLp.adjoint_inlL,
    WithLp.adjoint_inrL]

/-- Gram identity for a column block operator:
`(colBlockOp A B)† ∘L colBlockOp A B = A† ∘L A + B† ∘L B`. -/
theorem adjoint_colBlockOp_comp (A : G →L[𝕜] F₁) (B : G →L[𝕜] F₂) :
    (colBlockOp A B)† ∘L colBlockOp A B = A† ∘L A + B† ∘L B := by
  rw [colBlockOp_adjoint, add_comp, comp_assoc, fstL_comp_colBlockOp,
    comp_assoc, sndL_comp_colBlockOp]

end RowColAdjoint

/-! ### Halmos isometric dilation -/

section HalmosDilation

variable {𝕜 E₂ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

private lemma one_sub_self_comp_adjoint_nonneg {D : E₂ →L[𝕜] F₂} (hD : ‖D‖ ≤ 1) :
    0 ≤ 1 - D ∘L D† :=
  nonneg_iff_isPositive.mpr (le_def.mp ((self_comp_adjoint_le_one_iff D).mpr hD))

private lemma one_sub_adjoint_comp_self_nonneg {D : E₂ →L[𝕜] F₂} (hD : ‖D‖ ≤ 1) :
    0 ≤ 1 - D† ∘L D := by
  have hDadj : ‖D†‖ ≤ 1 := by simpa only [adjoint.norm_map] using hD
  simpa only [adjoint_adjoint] using one_sub_self_comp_adjoint_nonneg hDadj

private lemma blockOp_diag_nonneg {A : E₂ →L[𝕜] E₂} {B : F₂ →L[𝕜] F₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ blockOp A (0 : F₂ →L[𝕜] E₂) 0 B := by
  have h1 : blockOp A (0 : F₂ →L[𝕜] E₂) 0 B = blockOp A ((0 : E₂ →L[𝕜] F₂)†) 0 B := by simp
  rw [h1, blockOp_nonneg_iff_norm_inner_sq_le hA hB 0]
  intro x y
  simpa only [zero_apply, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] using mul_nonneg
    ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x)
    ((nonneg_iff_isPositive.mp hB).re_inner_nonneg_left y)

section DefectIntertwining

attribute [local instance] realAlgebra realIsScalarTower

private lemma comp_posSqrt_one_sub_adjoint_comp {D : E₂ →L[𝕜] F₂} (hD : ‖D‖ ≤ 1) :
    D ∘L (1 - D† ∘L D).posSqrt = (1 - D ∘L D†).posSqrt ∘L D := by
  have h1 : 0 ≤ 1 - D† ∘L D := one_sub_adjoint_comp_self_nonneg hD
  have h2 : 0 ≤ 1 - D ∘L D† := one_sub_self_comp_adjoint_nonneg hD
  let T : WithLp 2 (E₂ × F₂) →L[𝕜] WithLp 2 (E₂ × F₂) :=
    blockOp (1 - D† ∘L D) 0 0 (1 - D ∘L D†)
  let S : WithLp 2 (E₂ × F₂) →L[𝕜] WithLp 2 (E₂ × F₂) :=
    blockOp (1 - D† ∘L D).posSqrt 0 0 (1 - D ∘L D†).posSqrt
  let J : WithLp 2 (E₂ × F₂) →L[𝕜] WithLp 2 (E₂ × F₂) := blockOp 0 0 D 0
  have hT : 0 ≤ T := blockOp_diag_nonneg h1 h2
  have hS : 0 ≤ S := blockOp_diag_nonneg (posSqrt_nonneg _) (posSqrt_nonneg _)
  have hSS : S ∘L S = T := by
    simp only [S, T, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
      posSqrt_comp_posSqrt h1, posSqrt_comp_posSqrt h2]
  have hST : S = T.posSqrt := (eq_posSqrt_iff hT).mpr ⟨hS, hSS⟩
  have hcomm : Commute T J := by
    change T ∘L J = J ∘L T
    simp only [J, T, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add]
    refine congrArg (blockOp 0 0 · 0) ?_
    ext x; simp [comp_sub, sub_comp]
  have hTsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hcommS : Commute S J := by
    rw [hST, posSqrt_eq_sqrt hT, CFC.sqrt_eq_real_sqrt T hT, cfcₙ_eq_cfc]
    have hcomm_star : Commute (star T) J := by simpa only [hTsa.star_eq] using hcomm
    exact hcomm.cfc hcomm_star Real.sqrt
  have hJS : J ∘L S = S ∘L J := hcommS.symm
  have h21 := congrArg blockEntry21 hJS
  simpa only [J, S, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
    blockEntry21_blockOp] using h21

end DefectIntertwining

/-- **Halmos isometric dilation.** For any contraction `D : E₂ →L[𝕜] F₂` (`‖D‖ ≤ 1`), the `2 × 2`
block operator `blockOp (-D†) (1 - D† ∘L D).posSqrt (1 - D ∘L D†).posSqrt D` from
`WithLp 2 (F₂ × E₂)` to `WithLp 2 (E₂ × F₂)` is an isometry. -/
theorem halmos_dilation_isometry (D : E₂ →L[𝕜] F₂) (hD : ‖D‖ ≤ 1) :
    Isometry (blockOp (-D†) ((1 - D† ∘L D).posSqrt) ((1 - D ∘L D†).posSqrt) D) := by
  have h1 : 0 ≤ 1 - D† ∘L D := one_sub_adjoint_comp_self_nonneg hD
  have h2 : 0 ≤ 1 - D ∘L D† := one_sub_self_comp_adjoint_nonneg hD
  have hint : D ∘L (1 - D† ∘L D).posSqrt = (1 - D ∘L D†).posSqrt ∘L D :=
    comp_posSqrt_one_sub_adjoint_comp hD
  have hint_adj : (1 - D† ∘L D).posSqrt ∘L D† = D† ∘L (1 - D ∘L D†).posSqrt := by
    simpa only [adjoint_comp, adjoint_posSqrt] using congrArg adjoint hint
  rw [isometry_iff_adjoint_comp_self, adjoint_blockOp, map_neg, adjoint_adjoint,
    adjoint_posSqrt, adjoint_posSqrt, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [posSqrt_comp_posSqrt h2]
  · ext x; simp [neg_comp, hint]
  · ext x; simp [comp_neg, hint_adj]
  · ext x; simp [posSqrt_comp_posSqrt h1]

/-- For any contraction `D : E₂ →L[𝕜] F₂` (`‖D‖ ≤ 1`), Halmos's `2 × 2` dilation has operator norm
at most `1`. -/
theorem halmos_dilation_opNorm_le_one (D : E₂ →L[𝕜] F₂) (hD : ‖D‖ ≤ 1) :
    ‖blockOp (-D†) ((1 - D† ∘L D).posSqrt) ((1 - D ∘L D†).posSqrt) D‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (halmos_dilation_isometry D hD).norm_map_of_map_zero (map_zero _)]

end HalmosDilation

/-! ### Parrott's block contraction lemma -/

section ParrottTheorem

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

private lemma opNorm_blockOp_diag_one_le_one {A B C : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    {K : A →L[𝕜] B} (hK : ‖K‖ ≤ 1) :
    ‖blockOp K 0 0 (1 : C →L[𝕜] C)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [blockOp_apply, zero_apply, add_zero, zero_add, one_apply_eq_self,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have hKx : ‖K x.fst‖ ≤ ‖x.fst‖ :=
    (K.le_opNorm x.fst).trans (mul_le_of_le_one_left (norm_nonneg _) hK)
  nlinarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hKx]

private lemma parrott_block_contraction_one
    (C : E₁ →L[𝕜] F₂) (R : E₂ →L[𝕜] F₁) (D : E₂ →L[𝕜] F₂)
    (hRow : ‖rowBlockOp C D‖ ≤ 1) (hCol : ‖colBlockOp R D‖ ≤ 1) :
    ∃ X : E₁ →L[𝕜] F₁, ‖blockOp X R C D‖ ≤ 1 := by
  have hD : ‖D‖ ≤ 1 := by
    calc ‖D‖ = ‖rowBlockOp C D ∘L WithLp.inrL 2 𝕜 E₁ E₂‖ := by rw [rowBlockOp_comp_inrL]
      _ ≤ ‖rowBlockOp C D‖ * ‖WithLp.inrL 2 𝕜 E₁ E₂‖ := opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hRow (WithLp.inrLi 2 𝕜 E₁ E₂).norm_toContinuousLinearMap_le
        (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let D₁ : E₂ →L[𝕜] E₂ := (1 - D† ∘L D).posSqrt
  let D₂ : F₂ →L[𝕜] F₂ := (1 - D ∘L D†).posSqrt
  have h1 : 0 ≤ 1 - D† ∘L D := one_sub_adjoint_comp_self_nonneg hD
  have h2 : 0 ≤ 1 - D ∘L D† := one_sub_self_comp_adjoint_nonneg hD
  have hRow_le : rowBlockOp C D ∘L (rowBlockOp C D)† ≤ 1 :=
    (self_comp_adjoint_le_one_iff (rowBlockOp C D)).mpr hRow
  rw [rowBlockOp_comp_adjoint] at hRow_le
  have hC_le : C ∘L C† ≤ ((1 ^ 2 : ℝ) : 𝕜) • (D₂ ∘L D₂†) := by
    rw [one_pow, RCLike.ofReal_one, one_smul, adjoint_posSqrt, posSqrt_comp_posSqrt h2, le_def]
    rw [show 1 - D ∘L D† - C ∘L C† = 1 - (C ∘L C† + D ∘L D†) by abel]
    exact le_def.mp hRow_le
  obtain ⟨K₁, hD₂K₁, hK₁⟩ := ((douglas_range_le_tfae C D₂ zero_le_one).out 2 3).mp hC_le
  have hCol_le : (colBlockOp R D)† ∘L colBlockOp R D ≤ 1 := by
    have hadj : ‖(colBlockOp R D)†‖ ≤ 1 := by simpa only [adjoint.norm_map] using hCol
    simpa only [adjoint_adjoint] using (self_comp_adjoint_le_one_iff ((colBlockOp R D)†)).mpr hadj
  rw [adjoint_colBlockOp_comp] at hCol_le
  have hR_le : R† ∘L (R†)† ≤ ((1 ^ 2 : ℝ) : 𝕜) • (D₁ ∘L D₁†) := by
    rw [one_pow, RCLike.ofReal_one, one_smul, adjoint_adjoint, adjoint_posSqrt,
      posSqrt_comp_posSqrt h1, le_def]
    rw [show 1 - D† ∘L D - R† ∘L R = 1 - (R† ∘L R + D† ∘L D) by abel]
    exact le_def.mp hCol_le
  obtain ⟨K₂adj, hD₁K₂adj, hK₂adj⟩ :=
    ((douglas_range_le_tfae (R†) D₁ zero_le_one).out 2 3).mp hR_le
  let K₂ : E₂ →L[𝕜] F₁ := K₂adj†
  have hK₂ : ‖K₂‖ ≤ 1 := by simpa only [K₂, adjoint.norm_map] using hK₂adj
  have hK₂D₁ : K₂ ∘L D₁ = R := by
    simpa only [K₂, D₁, adjoint_comp, adjoint_posSqrt, adjoint_adjoint] using
      congrArg adjoint hD₁K₂adj
  let X : E₁ →L[𝕜] F₁ := -(K₂ ∘L D† ∘L K₁)
  have hfac : blockOp X R C D =
      blockOp K₂ 0 0 (1 : F₂ →L[𝕜] F₂) ∘L blockOp (-D†) D₁ D₂ D ∘L
        blockOp K₁ 0 0 (1 : E₂ →L[𝕜] E₂) := by
    rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
    refine ⟨by ext x; simp [X], by rw [← hK₂D₁]; ext x; simp,
      by rw [← hD₂K₁]; ext x; simp, by ext x; simp⟩
  refine ⟨X, ?_⟩
  rw [hfac]
  calc ‖blockOp K₂ 0 0 (1 : F₂ →L[𝕜] F₂) ∘L blockOp (-D†) D₁ D₂ D ∘L
          blockOp K₁ 0 0 (1 : E₂ →L[𝕜] E₂)‖
      ≤ ‖blockOp K₂ 0 0 (1 : F₂ →L[𝕜] F₂)‖ *
          (‖blockOp (-D†) D₁ D₂ D‖ * ‖blockOp K₁ 0 0 (1 : E₂ →L[𝕜] E₂)‖) :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact opNorm_blockOp_diag_one_le_one hK₂
        · exact halmos_dilation_opNorm_le_one D hD
        · exact opNorm_blockOp_diag_one_le_one hK₁
    _ = 1 := by norm_num

/-- **Parrott's block contraction theorem.** If `γ ≥ 0` and the row block `[C, D]` and column
block `[R; D]` both have operator norm at most `γ`, then there exists `X : E₁ →L[𝕜] F₁` such that
`‖blockOp X R C D‖ ≤ γ`. -/
theorem parrott_block_contraction {γ : ℝ} (hγ : 0 ≤ γ)
    (C : E₁ →L[𝕜] F₂) (R : E₂ →L[𝕜] F₁) (D : E₂ →L[𝕜] F₂)
    (hRow : ‖rowBlockOp C D‖ ≤ γ) (hCol : ‖colBlockOp R D‖ ≤ γ) :
    ∃ X : E₁ →L[𝕜] F₁, ‖blockOp X R C D‖ ≤ γ := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · have hRow0 : rowBlockOp C D = 0 := norm_le_zero_iff.mp hRow
    have hCol0 : colBlockOp R D = 0 := norm_le_zero_iff.mp hCol
    have hC0 : C = 0 := by rw [← rowBlockOp_comp_inlL C D, hRow0, zero_comp]
    have hD0 : D = 0 := by rw [← rowBlockOp_comp_inrL C D, hRow0, zero_comp]
    have hR0 : R = 0 := by rw [← fstL_comp_colBlockOp R D, hCol0, comp_zero]
    exact ⟨0, by rw [hC0, hD0, hR0, blockOp_zero, norm_zero]⟩
  · let c : 𝕜 := ((γ⁻¹ : ℝ) : 𝕜)
    have hc_norm : ‖c‖ = γ⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hγpos)]
    have hRow' : ‖rowBlockOp (c • C) (c • D)‖ ≤ 1 := by
      rw [rowBlockOp_smul, norm_smul, hc_norm]
      exact (mul_le_mul_of_nonneg_left hRow (inv_pos.mpr hγpos).le).trans_eq
        (inv_mul_cancel₀ hγpos.ne')
    have hCol' : ‖colBlockOp (c • R) (c • D)‖ ≤ 1 := by
      rw [colBlockOp_smul, norm_smul, hc_norm]
      exact (mul_le_mul_of_nonneg_left hCol (inv_pos.mpr hγpos).le).trans_eq
        (inv_mul_cancel₀ hγpos.ne')
    obtain ⟨X', hX'⟩ := parrott_block_contraction_one (c • C) (c • R) (c • D) hRow' hCol'
    let g : 𝕜 := ((γ : ℝ) : 𝕜)
    have hgc : g * c = 1 := by
      dsimp only [g, c]
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hγpos.ne', RCLike.ofReal_one]
    have hg_norm : ‖g‖ = γ := by rw [RCLike.norm_ofReal, abs_of_pos hγpos]
    refine ⟨g • X', ?_⟩
    have hsmul : blockOp (g • X') R C D = g • blockOp X' (c • R) (c • C) (c • D) := by
      rw [← blockOp_smul]; simp only [smul_smul, hgc, one_smul]
    rw [hsmul, norm_smul, hg_norm]
    exact (mul_le_mul_of_nonneg_left hX' hγpos.le).trans_eq (mul_one γ)

end ParrottTheorem

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: for `C = (4 / 5) • 1`,
`R = (4 / 5) • 1`, and `D = (3 / 5) • 1`, both `rowBlockOp C D` and `colBlockOp R D` are
contractions, `X = 0` fails to make `blockOp X R C D` a contraction, and Parrott's theorem produces
a contractive completion `X`. -/
theorem exists_parrott_block_contraction_witness :
    ∃ (C R D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      C ≠ 0 ∧ R ≠ 0 ∧ D ≠ 0 ∧
      ‖rowBlockOp C D‖ ≤ 1 ∧ ‖colBlockOp R D‖ ≤ 1 ∧
      1 < ‖blockOp 0 R C D‖ ∧
      ∃ X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1), ‖blockOp X R C D‖ ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin 1)
  let C : E →L[ℝ] E := (4 / 5 : ℝ) • 1
  let R : E →L[ℝ] E := (4 / 5 : ℝ) • 1
  let D : E →L[ℝ] E := (3 / 5 : ℝ) • 1
  let e₀ : E := PiLp.single 2 0 1
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hne : ∀ (a : ℝ), a ≠ 0 → (a • (1 : E →L[ℝ] E)) ≠ 0 := fun a ha h0 ↦ by
    have h1 := DFunLike.congr_fun h0 e₀
    simp only [smul_apply, one_apply_eq_self, zero_apply] at h1
    have hnorm : ‖a • e₀‖ = 0 := by rw [h1, norm_zero]
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_eq_zero] at hnorm
    exact ha hnorm
  have hRow : ‖rowBlockOp C D‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), rowBlockOp_apply,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [C, D, smul_apply, one_apply_eq_self]
    have htri : ‖(4 / 5 : ℝ) • x.fst + (3 / 5 : ℝ) • x.snd‖ ≤
        (4 / 5 : ℝ) * ‖x.fst‖ + (3 / 5 : ℝ) * ‖x.snd‖ :=
      (norm_add_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)])
        (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]))
    have hsq : ((4 / 5 : ℝ) * ‖x.fst‖ + (3 / 5 : ℝ) * ‖x.snd‖) ^ 2 ≤
        ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
      nlinarith [sq_nonneg ((3 / 5 : ℝ) * ‖x.fst‖ - (4 / 5 : ℝ) * ‖x.snd‖)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq
  have hCol : ‖colBlockOp R D‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), colBlockOp_apply,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [R, D, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply, one_apply_eq_self, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    nlinarith [sq_nonneg ‖x‖]
  have hZero : 1 < ‖blockOp 0 R C D‖ := by
    let v : WithLp 2 (E × E) := WithLp.toLp 2 (e₀, e₀)
    have hv_sq : ‖v‖ ^ 2 = 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v, he₀]; norm_num
    have hfv_sq : ‖blockOp 0 R C D v‖ ^ 2 = (65 / 25 : ℝ) := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [v, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, zero_add,
        R, C, D, smul_apply, one_apply_eq_self, ← add_smul, norm_smul, he₀, mul_one]
      norm_num
    have hle := (blockOp 0 R C D).le_opNorm v
    have hsq_le : (65 / 25 : ℝ) ≤ ‖blockOp 0 R C D‖ ^ 2 * 2 := by
      rw [← hfv_sq, ← hv_sq, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
    nlinarith [norm_nonneg (blockOp 0 R C D)]
  exact ⟨C, R, D, hne (4 / 5) (by norm_num), hne (4 / 5) (by norm_num), hne (3 / 5) (by norm_num),
    hRow, hCol, hZero, parrott_block_contraction zero_le_one C R D hRow hCol⟩

end Witnesses

end ContinuousLinearMap
