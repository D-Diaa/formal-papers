module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Transfinite Bilinearly Blended Coons Patches and Multipatch Congruence Assembly

This module develops two reusable pillars of computational geometry and multipatch Galerkin
discretization:

1. **Transfinite bilinearly blended Coons patches (`CoonsPatch`)**: linear lofting operators
   `CoonsPatch.ruledU` and `CoonsPatch.ruledV`, the bilinear corner interpolant
   `CoonsPatch.bilinear`, and the Boolean-sum Coons patch `CoonsPatch.patch` over arbitrary real
   modules, together with exact boundary edge identities, the four-edge transfinite interpolation
   characterization `CoonsPatch.patch_interpolates_boundary_iff`, bilinear reproduction
   `CoonsPatch.patch_bilinear`, linear/translation/affine equivariance, discrete control-net
   Coons patches `CoonsPatch.discreteNet`, topological continuity and `ContDiff ℝ k` smoothness
   inheritance, and curved/incompatible-corner witnesses in `EuclideanSpace ℝ (Fin 2)`.
2. **Multipatch congruence and block-diagonal matrix assembly (`Matrix`)**: congruence assembly
   `Matrix.assembleCongruence`, index-map prolongation matrices `Matrix.indexProlongation`, and
   stacked sigma-indexed prolongations `Matrix.sigmaProlongation`, together with bilinear and
   quadratic form identities, symmetry, positive semidefiniteness, and positive definiteness
   preservation (including full-coverage index-prolongation assembly, congruent preconditioning,
   and spectral condition number bounds reusing
   `PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`), the sigma-indexed
   block-diagonal factorization via `Matrix.blockDiagonal'`, and a two-patch `3 × 3` SPD assembly
   witness.

## Main declarations

* `CoonsPatch.ruledU`, `CoonsPatch.ruledV`, `CoonsPatch.bilinear`, `CoonsPatch.patch`
* `CoonsPatch.patch_zero_left`, `CoonsPatch.patch_one_left`, `CoonsPatch.patch_zero_right`,
  `CoonsPatch.patch_one_right`, `CoonsPatch.patch_interpolates_boundary_iff`
* `CoonsPatch.patch_bilinear`, `CoonsPatch.map_patch`, `CoonsPatch.patch_add_const`,
  `CoonsPatch.affineMap_patch`
* `CoonsPatch.discreteNet`, `CoonsPatch.discreteNet_zero_left`, `CoonsPatch.discreteNet_last_left`,
  `CoonsPatch.discreteNet_zero_right`, `CoonsPatch.discreteNet_last_right`,
  `CoonsPatch.discreteNet_bilinear`, `CoonsPatch.affineMap_discreteNet`
* `CoonsPatch.continuous_patch`, `CoonsPatch.contDiff_patch`
* `CoonsPatch.exists_curved_patch_witness`,
  `CoonsPatch.exists_incompatible_corner_not_interpolating`
* `Matrix.assembleCongruence`, `Matrix.indexProlongation`, `Matrix.sigmaProlongation`
* `Matrix.dotProduct_mulVec_assembleCongruence`, `Matrix.isSymm_assembleCongruence`,
  `Matrix.posSemidef_assembleCongruence`, `Matrix.posDef_assembleCongruence`,
  `Matrix.posDef_assembleCongruence_indexProlongation`,
  `Matrix.posDef_transpose_mul_assembleCongruence_mul`,
  `Matrix.spectralCond_assembleCongruence_le`,
  `Matrix.transpose_sigmaProlongation_mul_blockDiagonal'_mul`,
  `Matrix.exists_two_patch_spd_assembly_witness`
-/

@[expose] public section

/-! ### 1. Transfinite Bilinearly Blended Coons Patches -/

namespace CoonsPatch

section AddCommMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Linear lofting surface in the second parameter `t` between bottom curve `c₀` (`t = 0`) and
top curve `c₁` (`t = 1`). -/
def ruledU (c₀ c₁ : ℝ → E) (s t : ℝ) : E :=
  (1 - t) • c₀ s + t • c₁ s

/-- Definitional formula for `CoonsPatch.ruledU`. -/
theorem ruledU_def (c₀ c₁ : ℝ → E) (s t : ℝ) :
    ruledU c₀ c₁ s t = (1 - t) • c₀ s + t • c₁ s := rfl

@[simp, grind =]
theorem ruledU_zero_right (c₀ c₁ : ℝ → E) (s : ℝ) : ruledU c₀ c₁ s 0 = c₀ s := by
  simp [ruledU]

@[simp, grind =]
theorem ruledU_one_right (c₀ c₁ : ℝ → E) (s : ℝ) : ruledU c₀ c₁ s 1 = c₁ s := by
  simp [ruledU]

/-- Linear lofting surface in the first parameter `s` between left curve `d₀` (`s = 0`) and
right curve `d₁` (`s = 1`). -/
def ruledV (d₀ d₁ : ℝ → E) (s t : ℝ) : E :=
  (1 - s) • d₀ t + s • d₁ t

/-- Definitional formula for `CoonsPatch.ruledV`. -/
theorem ruledV_def (d₀ d₁ : ℝ → E) (s t : ℝ) :
    ruledV d₀ d₁ s t = (1 - s) • d₀ t + s • d₁ t := rfl

@[simp, grind =]
theorem ruledV_zero_left (d₀ d₁ : ℝ → E) (t : ℝ) : ruledV d₀ d₁ 0 t = d₀ t := by
  simp [ruledV]

@[simp, grind =]
theorem ruledV_one_left (d₀ d₁ : ℝ → E) (t : ℝ) : ruledV d₀ d₁ 1 t = d₁ t := by
  simp [ruledV]

/-- Bilinear corner interpolant over the unit square with corner values `p₀₀` at `(0, 0)`,
`p₁₀` at `(1, 0)`, `p₀₁` at `(0, 1)`, and `p₁₁` at `(1, 1)`. -/
def bilinear (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s t : ℝ) : E :=
  (1 - s) • ((1 - t) • p₀₀ + t • p₀₁) + s • ((1 - t) • p₁₀ + t • p₁₁)

/-- Definitional formula for `CoonsPatch.bilinear`. -/
theorem bilinear_def (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s t : ℝ) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t =
      (1 - s) • ((1 - t) • p₀₀ + t • p₀₁) + s • ((1 - t) • p₁₀ + t • p₁₁) := rfl

/-- Symmetric factorization of `CoonsPatch.bilinear` with the `t`-blending outside the
`s`-blending. -/
theorem bilinear_eq_swap (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s t : ℝ) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t =
      (1 - t) • ((1 - s) • p₀₀ + s • p₁₀) + t • ((1 - s) • p₀₁ + s • p₁₁) := by
  simp only [bilinear_def, smul_add, smul_smul]
  rw [mul_comm (1 - s) (1 - t), mul_comm (1 - s) t, mul_comm s (1 - t), mul_comm s t]
  abel

@[simp, grind =]
theorem bilinear_zero_left (p₀₀ p₁₀ p₀₁ p₁₁ : E) (t : ℝ) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 t = (1 - t) • p₀₀ + t • p₀₁ := by
  simp [bilinear]

@[simp, grind =]
theorem bilinear_one_left (p₀₀ p₁₀ p₀₁ p₁₁ : E) (t : ℝ) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 t = (1 - t) • p₁₀ + t • p₁₁ := by
  simp [bilinear]

@[simp, grind =]
theorem bilinear_zero_right (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s : ℝ) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ s 0 = (1 - s) • p₀₀ + s • p₁₀ := by
  simp [bilinear]

@[simp, grind =]
theorem bilinear_one_right (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s : ℝ) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ s 1 = (1 - s) • p₀₁ + s • p₁₁ := by
  simp [bilinear]

/-- Corner evaluation of `CoonsPatch.bilinear` at `(0, 0)`. -/
theorem bilinear_zero_zero (p₀₀ p₁₀ p₀₁ p₁₁ : E) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 0 = p₀₀ := by simp

/-- Corner evaluation of `CoonsPatch.bilinear` at `(1, 0)`. -/
theorem bilinear_one_zero (p₀₀ p₁₀ p₀₁ p₁₁ : E) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 0 = p₁₀ := by simp

/-- Corner evaluation of `CoonsPatch.bilinear` at `(0, 1)`. -/
theorem bilinear_zero_one (p₀₀ p₁₀ p₀₁ p₁₁ : E) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 1 = p₀₁ := by simp

/-- Corner evaluation of `CoonsPatch.bilinear` at `(1, 1)`. -/
theorem bilinear_one_one (p₀₀ p₁₀ p₀₁ p₁₁ : E) :
    bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 1 = p₁₁ := by simp

/-- Constant reproduction for `CoonsPatch.bilinear`. -/
@[simp, grind =]
theorem bilinear_const (p : E) (s t : ℝ) : bilinear p p p p s t = p := by
  simp only [bilinear_def, ← add_smul, sub_add_cancel, one_smul]

/-- Linear equivariance of `CoonsPatch.ruledU`. -/
theorem map_ruledU {F : Type*} [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (c₀ c₁ : ℝ → E) (s t : ℝ) :
    L (ruledU c₀ c₁ s t) = ruledU (L ∘ c₀) (L ∘ c₁) s t := by
  simp [ruledU]

/-- Linear equivariance of `CoonsPatch.ruledV`. -/
theorem map_ruledV {F : Type*} [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (d₀ d₁ : ℝ → E) (s t : ℝ) :
    L (ruledV d₀ d₁ s t) = ruledV (L ∘ d₀) (L ∘ d₁) s t := by
  simp [ruledV]

/-- Linear equivariance of `CoonsPatch.bilinear`. -/
theorem map_bilinear {F : Type*} [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s t : ℝ) :
    L (bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t) = bilinear (L p₀₀) (L p₁₀) (L p₀₁) (L p₁₁) s t := by
  simp [bilinear]

end AddCommMonoid

section AddCommGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Transfinite bilinearly blended Coons patch over an arbitrary real vector space `E`, formed
as the Boolean sum `ruledU + ruledV - bilinear` from bottom (`c₀`), top (`c₁`), left (`d₀`),
and right (`d₁`) boundary curves. -/
def patch (c₀ c₁ d₀ d₁ : ℝ → E) (s t : ℝ) : E :=
  ruledU c₀ c₁ s t + ruledV d₀ d₁ s t - bilinear (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1) s t

/-- Definitional formula for `CoonsPatch.patch`. -/
theorem patch_def (c₀ c₁ d₀ d₁ : ℝ → E) (s t : ℝ) :
    patch c₀ c₁ d₀ d₁ s t =
      ruledU c₀ c₁ s t + ruledV d₀ d₁ s t - bilinear (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1) s t := rfl

@[simp, grind =]
theorem patch_zero_left (c₀ c₁ d₀ d₁ : ℝ → E) (t : ℝ) :
    patch c₀ c₁ d₀ d₁ 0 t = d₀ t := by
  simp [patch, ruledU]

@[simp, grind =]
theorem patch_one_left (c₀ c₁ d₀ d₁ : ℝ → E) (t : ℝ) :
    patch c₀ c₁ d₀ d₁ 1 t = d₁ t := by
  simp [patch, ruledU]

/-- Exact bottom-edge (`t = 0`) residual decomposition of `CoonsPatch.patch` in terms of the two
bottom corner discrepancies `d₀ 0 - c₀ 0` and `d₁ 0 - c₀ 1`. -/
theorem patch_zero_right_eq (c₀ c₁ d₀ d₁ : ℝ → E) (s : ℝ) :
    patch c₀ c₁ d₀ d₁ s 0 =
      c₀ s + (1 - s) • (d₀ 0 - c₀ 0) + s • (d₁ 0 - c₀ 1) := by
  simp only [patch, ruledU_zero_right, ruledV_def, bilinear_zero_right, smul_sub]
  abel

/-- Exact top-edge (`t = 1`) residual decomposition of `CoonsPatch.patch` in terms of the two
top corner discrepancies `d₀ 1 - c₁ 0` and `d₁ 1 - c₁ 1`. -/
theorem patch_one_right_eq (c₀ c₁ d₀ d₁ : ℝ → E) (s : ℝ) :
    patch c₀ c₁ d₀ d₁ s 1 =
      c₁ s + (1 - s) • (d₀ 1 - c₁ 0) + s • (d₁ 1 - c₁ 1) := by
  simp only [patch, ruledU_one_right, ruledV_def, bilinear_one_right, smul_sub]
  abel

/-- Bottom-edge (`t = 0`) transfinite interpolation under bottom corner compatibility. -/
theorem patch_zero_right {c₀ c₁ d₀ d₁ : ℝ → E} (h₀₀ : c₀ 0 = d₀ 0) (h₁₀ : c₀ 1 = d₁ 0) (s : ℝ) :
    patch c₀ c₁ d₀ d₁ s 0 = c₀ s := by
  rw [patch_zero_right_eq, h₀₀, h₁₀, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero]

/-- Top-edge (`t = 1`) transfinite interpolation under top corner compatibility. -/
theorem patch_one_right {c₀ c₁ d₀ d₁ : ℝ → E} (h₀₁ : c₁ 0 = d₀ 1) (h₁₁ : c₁ 1 = d₁ 1) (s : ℝ) :
    patch c₀ c₁ d₀ d₁ s 1 = c₁ s := by
  rw [patch_one_right_eq, h₀₁, h₁₁, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero]

/-- Corner evaluation of `CoonsPatch.patch` at `(0, 0)`. -/
theorem patch_zero_zero (c₀ c₁ d₀ d₁ : ℝ → E) : patch c₀ c₁ d₀ d₁ 0 0 = d₀ 0 := by simp

/-- Corner evaluation of `CoonsPatch.patch` at `(1, 0)`. -/
theorem patch_one_zero (c₀ c₁ d₀ d₁ : ℝ → E) : patch c₀ c₁ d₀ d₁ 1 0 = d₁ 0 := by simp

/-- Corner evaluation of `CoonsPatch.patch` at `(0, 1)`. -/
theorem patch_zero_one (c₀ c₁ d₀ d₁ : ℝ → E) : patch c₀ c₁ d₀ d₁ 0 1 = d₀ 1 := by simp

/-- Corner evaluation of `CoonsPatch.patch` at `(1, 1)`. -/
theorem patch_one_one (c₀ c₁ d₀ d₁ : ℝ → E) : patch c₀ c₁ d₀ d₁ 1 1 = d₁ 1 := by simp

/-- **Transfinite four-edge interpolation characterization**: `CoonsPatch.patch c₀ c₁ d₀ d₁`
interpolates all four boundary curves `c₀, c₁, d₀, d₁` along the boundary of `[0, 1]²` if and
only if the four corner compatibility equations hold. -/
theorem patch_interpolates_boundary_iff (c₀ c₁ d₀ d₁ : ℝ → E) :
    ((∀ s ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ s 0 = c₀ s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ s 1 = c₁ s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ 0 t = d₀ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ 1 t = d₁ t)) ↔
    (c₀ 0 = d₀ 0 ∧ c₀ 1 = d₁ 0 ∧ c₁ 0 = d₀ 1 ∧ c₁ 1 = d₁ 1) := by
  constructor
  · rintro ⟨hbot, htop, hleft, hright⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨(hbot 0 h0).symm.trans (hleft 0 h0), (hbot 1 h1).symm.trans (hright 0 h0),
      (htop 0 h0).symm.trans (hleft 1 h1), (htop 1 h1).symm.trans (hright 1 h1)⟩
  · rintro ⟨h₀₀, h₁₀, h₀₁, h₁₁⟩
    exact ⟨fun s _ ↦ patch_zero_right h₀₀ h₁₀ s, fun s _ ↦ patch_one_right h₀₁ h₁₁ s,
      fun t _ ↦ patch_zero_left c₀ c₁ d₀ d₁ t, fun t _ ↦ patch_one_left c₀ c₁ d₀ d₁ t⟩

/-- **Bilinear precision of `CoonsPatch.patch`**: applying the Coons patch to the four boundary
traces of `CoonsPatch.bilinear p₀₀ p₁₀ p₀₁ p₁₁` reproduces the bilinear surface identically for
all `(s, t) ∈ ℝ × ℝ`. -/
theorem patch_bilinear (p₀₀ p₁₀ p₀₁ p₁₁ : E) (s t : ℝ) :
    patch (fun u ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ u 0) (fun u ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ u 1)
      (fun v ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 v) (fun v ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 v) s t =
      bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t := by
  rw [patch_def, bilinear_zero_zero, bilinear_one_zero, bilinear_zero_one, bilinear_one_one]
  have hU : ruledU (fun u ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ u 0)
      (fun u ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ u 1) s t = bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t := by
    rw [ruledU_def, bilinear_zero_right, bilinear_one_right, bilinear_eq_swap]
  have hV : ruledV (fun v ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 v)
      (fun v ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 v) s t = bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t := by
    rw [ruledV_def, bilinear_zero_left, bilinear_one_left, bilinear_def]
  rw [hU, hV, add_sub_cancel_right]

/-- Constant reproduction for `CoonsPatch.patch`. -/
@[simp]
theorem patch_const (p : E) (s t : ℝ) :
    patch (fun _ ↦ p) (fun _ ↦ p) (fun _ ↦ p) (fun _ ↦ p) s t = p := by
  simpa using patch_bilinear p p p p s t

/-- Additivity of `CoonsPatch.patch` in its four boundary curves. -/
theorem patch_add (c₀ c₁ d₀ d₁ c₀' c₁' d₀' d₁' : ℝ → E) (s t : ℝ) :
    patch (c₀ + c₀') (c₁ + c₁') (d₀ + d₀') (d₁ + d₁') s t =
      patch c₀ c₁ d₀ d₁ s t + patch c₀' c₁' d₀' d₁' s t := by
  simp only [patch_def, ruledU_def, ruledV_def, bilinear_def, Pi.add_apply, smul_add]
  abel

/-- Scalar homogeneity of `CoonsPatch.patch` in its four boundary curves. -/
theorem patch_smul (a : ℝ) (c₀ c₁ d₀ d₁ : ℝ → E) (s t : ℝ) :
    patch (a • c₀) (a • c₁) (a • d₀) (a • d₁) s t = a • patch c₀ c₁ d₀ d₁ s t := by
  simp only [patch_def, ruledU_def, ruledV_def, bilinear_def, Pi.smul_apply, smul_add, smul_sub,
    smul_comm _ a]

/-- **Linear equivariance of `CoonsPatch.patch`**: every `ℝ`-linear map commutes with
`CoonsPatch.patch`. -/
theorem map_patch {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (c₀ c₁ d₀ d₁ : ℝ → E) (s t : ℝ) :
    L (patch c₀ c₁ d₀ d₁ s t) = patch (L ∘ c₀) (L ∘ c₁) (L ∘ d₀) (L ∘ d₁) s t := by
  rw [patch_def, map_sub, map_add, map_ruledU, map_ruledV, map_bilinear, patch_def]
  rfl

/-- **Translation equivariance of `CoonsPatch.patch`**: translating all four boundary curves by a
constant vector `v` translates the Coons patch by `v`. -/
theorem patch_add_const (c₀ c₁ d₀ d₁ : ℝ → E) (v : E) (s t : ℝ) :
    patch (fun u ↦ c₀ u + v) (fun u ↦ c₁ u + v) (fun u ↦ d₀ u + v) (fun u ↦ d₁ u + v) s t =
      patch c₀ c₁ d₀ d₁ s t + v := by
  have h := patch_add c₀ c₁ d₀ d₁ (fun _ ↦ v) (fun _ ↦ v) (fun _ ↦ v) (fun _ ↦ v) s t
  simpa [Pi.add_def] using h

/-- **Affine equivariance of `CoonsPatch.patch`**: every affine map `A : E →ᵃ[ℝ] F` commutes with
`CoonsPatch.patch`. -/
theorem affineMap_patch {F : Type*} [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F)
    (c₀ c₁ d₀ d₁ : ℝ → E) (s t : ℝ) :
    A (patch c₀ c₁ d₀ d₁ s t) = patch (A ∘ c₀) (A ∘ c₁) (A ∘ d₀) (A ∘ d₁) s t := by
  have hA : ∀ x : E, A x = A.linear x + A 0 := fun x ↦ by
    simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
  have hcomp : ∀ f : ℝ → E, A ∘ f = fun u ↦ (A.linear ∘ f) u + A 0 := fun f ↦
    funext fun u ↦ hA (f u)
  rw [hA, map_patch A.linear, hcomp c₀, hcomp c₁, hcomp d₀, hcomp d₁, patch_add_const]

/-! #### Discrete Control-Net Coons Patch -/

/-- Discrete control-net Coons patch on an `(m + 1) × (n + 1)` grid with boundary control polygons
`P_bot, P_top : Fin (m + 1) → E`, `P_left, P_right : Fin (n + 1) → E` and parameter sequences
`s : Fin (m + 1) → ℝ`, `t : Fin (n + 1) → ℝ`. -/
def discreteNet {m n : ℕ} (P_bot P_top : Fin (m + 1) → E) (P_left P_right : Fin (n + 1) → E)
    (s : Fin (m + 1) → ℝ) (t : Fin (n + 1) → ℝ) (i : Fin (m + 1)) (j : Fin (n + 1)) : E :=
  ((1 - t j) • P_bot i + t j • P_top i) +
    ((1 - s i) • P_left j + s i • P_right j) -
    bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j)

/-- Definitional formula for `CoonsPatch.discreteNet`. -/
theorem discreteNet_def {m n : ℕ} (P_bot P_top : Fin (m + 1) → E) (P_left P_right : Fin (n + 1) → E)
    (s : Fin (m + 1) → ℝ) (t : Fin (n + 1) → ℝ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    discreteNet P_bot P_top P_left P_right s t i j =
      ((1 - t j) • P_bot i + t j • P_top i) +
        ((1 - s i) • P_left j + s i • P_right j) -
        bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j) := rfl

/-- Sampling a continuous `CoonsPatch.patch` at grid parameters `(s i, t j)` with `s 0 = 0` and
`s (Fin.last m) = 1` recovers `CoonsPatch.discreteNet`. -/
theorem discreteNet_eq_patch {m n : ℕ} (c₀ c₁ d₀ d₁ : ℝ → E)
    {s : Fin (m + 1) → ℝ} {t : Fin (n + 1) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last m) = 1) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    discreteNet (c₀ ∘ s) (c₁ ∘ s) (d₀ ∘ t) (d₁ ∘ t) s t i j =
      patch c₀ c₁ d₀ d₁ (s i) (t j) := by
  simp [discreteNet, patch, ruledU, ruledV, hs0, hs1]

/-- Left-edge (`i = 0`) preservation of `CoonsPatch.discreteNet` when `s 0 = 0`. -/
theorem discreteNet_zero_left {m n : ℕ} (P_bot P_top : Fin (m + 1) → E)
    (P_left P_right : Fin (n + 1) → E) {s : Fin (m + 1) → ℝ} (t : Fin (n + 1) → ℝ)
    (hs0 : s 0 = 0) (j : Fin (n + 1)) :
    discreteNet P_bot P_top P_left P_right s t 0 j = P_left j := by
  simp [discreteNet, hs0]

/-- Right-edge (`i = Fin.last m`) preservation of `CoonsPatch.discreteNet` when
`s (Fin.last m) = 1`. -/
theorem discreteNet_last_left {m n : ℕ} (P_bot P_top : Fin (m + 1) → E)
    (P_left P_right : Fin (n + 1) → E) {s : Fin (m + 1) → ℝ} (t : Fin (n + 1) → ℝ)
    (hs1 : s (Fin.last m) = 1) (j : Fin (n + 1)) :
    discreteNet P_bot P_top P_left P_right s t (Fin.last m) j = P_right j := by
  simp [discreteNet, hs1]

/-- Bottom-edge (`j = 0`) preservation of `CoonsPatch.discreteNet` when `t 0 = 0` under bottom
corner compatibility. -/
theorem discreteNet_zero_right {m n : ℕ} {P_bot P_top : Fin (m + 1) → E}
    {P_left P_right : Fin (n + 1) → E} (s : Fin (m + 1) → ℝ) {t : Fin (n + 1) → ℝ}
    (ht0 : t 0 = 0) (h₀₀ : P_bot 0 = P_left 0) (h₁₀ : P_bot (Fin.last m) = P_right 0)
    (i : Fin (m + 1)) :
    discreteNet P_bot P_top P_left P_right s t i 0 = P_bot i := by
  simp [discreteNet, ht0, h₀₀, h₁₀]

/-- Top-edge (`j = Fin.last n`) preservation of `CoonsPatch.discreteNet` when
`t (Fin.last n) = 1` under top corner compatibility. -/
theorem discreteNet_last_right {m n : ℕ} {P_bot P_top : Fin (m + 1) → E}
    {P_left P_right : Fin (n + 1) → E} (s : Fin (m + 1) → ℝ) {t : Fin (n + 1) → ℝ}
    (ht1 : t (Fin.last n) = 1) (h₀₁ : P_top 0 = P_left (Fin.last n))
    (h₁₁ : P_top (Fin.last m) = P_right (Fin.last n)) (i : Fin (m + 1)) :
    discreteNet P_bot P_top P_left P_right s t i (Fin.last n) = P_top i := by
  simp [discreteNet, ht1, h₀₁, h₁₁]

/-- Exact reproduction of a bilinear control net by `CoonsPatch.discreteNet` when `s 0 = 0` and
`s (Fin.last m) = 1`. -/
theorem discreteNet_bilinear {m n : ℕ} (p₀₀ p₁₀ p₀₁ p₁₁ : E)
    {s : Fin (m + 1) → ℝ} (t : Fin (n + 1) → ℝ) (hs0 : s 0 = 0) (hs1 : s (Fin.last m) = 1)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    discreteNet (fun k ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ (s k) 0)
      (fun k ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ (s k) 1)
      (fun l ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 (t l))
      (fun l ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 (t l)) s t i j =
      bilinear p₀₀ p₁₀ p₀₁ p₁₁ (s i) (t j) := by
  simpa [Function.comp_def] using
    (discreteNet_eq_patch (fun u ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ u 0)
      (fun u ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ u 1) (fun v ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 0 v)
      (fun v ↦ bilinear p₀₀ p₁₀ p₀₁ p₁₁ 1 v) hs0 hs1 i j).trans
      (patch_bilinear p₀₀ p₁₀ p₀₁ p₁₁ (s i) (t j))

/-- Linear equivariance of `CoonsPatch.discreteNet`. -/
theorem map_discreteNet {F : Type*} [AddCommGroup F] [Module ℝ F] {m n : ℕ} (L : E →ₗ[ℝ] F)
    (P_bot P_top : Fin (m + 1) → E) (P_left P_right : Fin (n + 1) → E)
    (s : Fin (m + 1) → ℝ) (t : Fin (n + 1) → ℝ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    L (discreteNet P_bot P_top P_left P_right s t i j) =
      discreteNet (L ∘ P_bot) (L ∘ P_top) (L ∘ P_left) (L ∘ P_right) s t i j := by
  simp only [discreteNet_def, map_sub, map_add, map_smul, map_bilinear, Function.comp_apply]

/-- Translation equivariance of `CoonsPatch.discreteNet`. -/
theorem discreteNet_add_const {m n : ℕ} (P_bot P_top : Fin (m + 1) → E)
    (P_left P_right : Fin (n + 1) → E) (s : Fin (m + 1) → ℝ) (t : Fin (n + 1) → ℝ)
    (v : E) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    discreteNet (fun k ↦ P_bot k + v) (fun k ↦ P_top k + v)
      (fun l ↦ P_left l + v) (fun l ↦ P_right l + v) s t i j =
      discreteNet P_bot P_top P_left P_right s t i j + v := by
  have h1 : (1 - t j) • v + t j • v = v := by rw [← add_smul, sub_add_cancel, one_smul]
  have h2 : (1 - s i) • v + s i • v = v := by rw [← add_smul, sub_add_cancel, one_smul]
  have hb : bilinear (P_bot 0 + v) (P_bot (Fin.last m) + v)
      (P_top 0 + v) (P_top (Fin.last m) + v) (s i) (t j) =
      bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j) + v := by
    have hsplit : bilinear (P_bot 0 + v) (P_bot (Fin.last m) + v)
        (P_top 0 + v) (P_top (Fin.last m) + v) (s i) (t j) =
        bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j) +
        bilinear v v v v (s i) (t j) := by
      simp only [bilinear_def, smul_add]
      abel
    rw [hsplit, bilinear_const]
  simp only [discreteNet_def, smul_add, hb]
  calc
    (1 - t j) • P_bot i + (1 - t j) • v + (t j • P_top i + t j • v) +
        ((1 - s i) • P_left j + (1 - s i) • v + (s i • P_right j + s i • v)) -
        (bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j) + v)
        = (((1 - t j) • P_bot i + t j • P_top i) + ((1 - s i) • P_left j + s i • P_right j) -
            bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j)) +
          (((1 - t j) • v + t j • v) + ((1 - s i) • v + s i • v) - v) := by abel
    _ = ((1 - t j) • P_bot i + t j • P_top i) + ((1 - s i) • P_left j + s i • P_right j) -
          bilinear (P_bot 0) (P_bot (Fin.last m)) (P_top 0) (P_top (Fin.last m)) (s i) (t j) +
          v := by rw [h1, h2, add_sub_cancel_right]

/-- **Affine equivariance of `CoonsPatch.discreteNet`**: every affine map `A : E →ᵃ[ℝ] F`
commutes with `CoonsPatch.discreteNet`. -/
theorem affineMap_discreteNet {F : Type*} [AddCommGroup F] [Module ℝ F] {m n : ℕ}
    (A : E →ᵃ[ℝ] F) (P_bot P_top : Fin (m + 1) → E) (P_left P_right : Fin (n + 1) → E)
    (s : Fin (m + 1) → ℝ) (t : Fin (n + 1) → ℝ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    A (discreteNet P_bot P_top P_left P_right s t i j) =
      discreteNet (A ∘ P_bot) (A ∘ P_top) (A ∘ P_left) (A ∘ P_right) s t i j := by
  have hA : ∀ x : E, A x = A.linear x + A 0 := fun x ↦ by
    simpa [vadd_eq_add, add_comm] using A.map_vadd (0 : E) x
  have hcomp : ∀ {k : ℕ} (f : Fin k → E), A ∘ f = fun r ↦ (A.linear ∘ f) r + A 0 := fun f ↦
    funext fun r ↦ hA (f r)
  rw [hA, map_discreteNet A.linear, hcomp P_bot, hcomp P_top, hcomp P_left, hcomp P_right,
    discreteNet_add_const]

end AddCommGroup

/-! #### Continuity and Smoothness Inheritance -/

section Continuity

variable {E : Type*} [TopologicalSpace E]

/-- Joint continuity of `CoonsPatch.ruledU` in any topological real module. -/
theorem continuous_ruledU [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {c₀ c₁ : ℝ → E} (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) :
    Continuous (Function.uncurry (ruledU c₀ c₁)) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 - p.2) • c₀ p.1 + p.2 • c₁ p.1
  fun_prop

/-- Joint continuity of `CoonsPatch.ruledV` in any topological real module. -/
theorem continuous_ruledV [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {d₀ d₁ : ℝ → E} (hd₀ : Continuous d₀) (hd₁ : Continuous d₁) :
    Continuous (Function.uncurry (ruledV d₀ d₁)) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 - p.1) • d₀ p.2 + p.1 • d₁ p.2
  fun_prop

/-- Joint continuity of `CoonsPatch.bilinear` in any topological real module. -/
theorem continuous_bilinear [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (p₀₀ p₁₀ p₀₁ p₁₁ : E) :
    Continuous (Function.uncurry (bilinear p₀₀ p₁₀ p₀₁ p₁₁)) := by
  change Continuous fun p : ℝ × ℝ ↦
    (1 - p.1) • ((1 - p.2) • p₀₀ + p.2 • p₀₁) + p.1 • ((1 - p.2) • p₁₀ + p.2 • p₁₁)
  fun_prop

/-- **Continuity inheritance of `CoonsPatch.patch`**: in any topological real vector space,
continuity of all four boundary curves implies joint continuity of `Function.uncurry (patch ...)`.
-/
theorem continuous_patch [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSub E]
    [ContinuousSMul ℝ E] {c₀ c₁ d₀ d₁ : ℝ → E}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hd₀ : Continuous d₀) (hd₁ : Continuous d₁) :
    Continuous (Function.uncurry (patch c₀ c₁ d₀ d₁)) :=
  ((continuous_ruledU hc₀ hc₁).add (continuous_ruledV hd₀ hd₁)).sub
    (continuous_bilinear (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1))

end Continuity

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C^k` smoothness inheritance for `CoonsPatch.ruledU` in any real normed space. -/
theorem contDiff_ruledU {k : WithTop ℕ∞} {c₀ c₁ : ℝ → E}
    (hc₀ : ContDiff ℝ k c₀) (hc₁ : ContDiff ℝ k c₁) :
    ContDiff ℝ k (Function.uncurry (ruledU c₀ c₁)) := by
  change ContDiff ℝ k fun p : ℝ × ℝ ↦ (1 - p.2) • c₀ p.1 + p.2 • c₁ p.1
  exact ((contDiff_const.sub contDiff_snd).smul (hc₀.comp contDiff_fst)).add
    (contDiff_snd.smul (hc₁.comp contDiff_fst))

/-- `C^k` smoothness inheritance for `CoonsPatch.ruledV` in any real normed space. -/
theorem contDiff_ruledV {k : WithTop ℕ∞} {d₀ d₁ : ℝ → E}
    (hd₀ : ContDiff ℝ k d₀) (hd₁ : ContDiff ℝ k d₁) :
    ContDiff ℝ k (Function.uncurry (ruledV d₀ d₁)) := by
  change ContDiff ℝ k fun p : ℝ × ℝ ↦ (1 - p.1) • d₀ p.2 + p.1 • d₁ p.2
  exact ((contDiff_const.sub contDiff_fst).smul (hd₀.comp contDiff_snd)).add
    (contDiff_fst.smul (hd₁.comp contDiff_snd))

/-- `C^k` smoothness of `CoonsPatch.bilinear` for every order `k : WithTop ℕ∞`. -/
theorem contDiff_bilinear (k : WithTop ℕ∞) (p₀₀ p₁₀ p₀₁ p₁₁ : E) :
    ContDiff ℝ k (Function.uncurry (bilinear p₀₀ p₁₀ p₀₁ p₁₁)) := by
  change ContDiff ℝ k fun p : ℝ × ℝ ↦
    (1 - p.1) • ((1 - p.2) • p₀₀ + p.2 • p₀₁) + p.1 • ((1 - p.2) • p₁₀ + p.2 • p₁₁)
  exact ((contDiff_const.sub contDiff_fst).smul
    (((contDiff_const.sub contDiff_snd).smul contDiff_const).add
      (contDiff_snd.smul contDiff_const))).add
    (contDiff_fst.smul
      (((contDiff_const.sub contDiff_snd).smul contDiff_const).add
        (contDiff_snd.smul contDiff_const)))

/-- **`C^k` smoothness inheritance of `CoonsPatch.patch`**: in any real normed space, `ContDiff ℝ k`
regularity of all four boundary curves implies `ContDiff ℝ k` regularity of the Coons patch. -/
theorem contDiff_patch {k : WithTop ℕ∞} {c₀ c₁ d₀ d₁ : ℝ → E}
    (hc₀ : ContDiff ℝ k c₀) (hc₁ : ContDiff ℝ k c₁)
    (hd₀ : ContDiff ℝ k d₀) (hd₁ : ContDiff ℝ k d₁) :
    ContDiff ℝ k (Function.uncurry (patch c₀ c₁ d₀ d₁)) :=
  ((contDiff_ruledU hc₀ hc₁).add (contDiff_ruledV hd₀ hd₁)).sub
    (contDiff_bilinear k (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1))

end Smoothness

/-! #### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive curved-patch witness in `EuclideanSpace ℝ (Fin 2)`: with quadratic top edge
`c₁ s = !₂[s, 1 + s * (1 - s)]` and straight remaining edges of the unit square, the four
boundary curves are corner-compatible, `CoonsPatch.patch` interpolates all four edges on `[0, 1]`,
and the interior point `(1 / 2, 1 / 2)` maps to `!₂[1 / 2, 5 / 8] ≠ !₂[1 / 2, 1 / 2]` (so the
patch is genuinely non-bilinear). -/
theorem exists_curved_patch_witness :
    ∃ c₀ c₁ d₀ d₁ : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ s 0 = c₀ s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ s 1 = c₁ s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ 0 t = d₀ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, patch c₀ c₁ d₀ d₁ 1 t = d₁ t) ∧
      patch c₀ c₁ d₀ d₁ (1 / 2) (1 / 2) ≠
        bilinear (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1) (1 / 2) (1 / 2) := by
  let c₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, 0]
  let c₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, 1 + s * (1 - s)]
  let d₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[0, t]
  let d₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[1, t]
  have hcompat : c₀ 0 = d₀ 0 ∧ c₀ 1 = d₁ 0 ∧ c₁ 0 = d₀ 1 ∧ c₁ 1 = d₁ 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [c₀, c₁, d₀, d₁])
  have hinterp := (patch_interpolates_boundary_iff c₀ c₁ d₀ d₁).mpr hcompat
  have hne : patch c₀ c₁ d₀ d₁ (1 / 2) (1 / 2) ≠
      bilinear (c₀ 0) (c₀ 1) (c₁ 0) (c₁ 1) (1 / 2) (1 / 2) := by
    intro heq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    simp [patch, ruledU, ruledV, bilinear, c₀, c₁, d₀, d₁] at h1
    norm_num at h1
  exact ⟨c₀, c₁, d₀, d₁, hinterp.1, hinterp.2.1, hinterp.2.2.1, hinterp.2.2.2, hne⟩

/-- Sharpness witness for corner compatibility in `EuclideanSpace ℝ (Fin 2)`: when `c₀ 0 ≠ d₀ 0`,
`CoonsPatch.patch c₀ c₁ d₀ d₁` fails to interpolate `c₀` at `(0, 0)` (evaluating to `d₀ 0` instead
of `c₀ 0`). -/
theorem exists_incompatible_corner_not_interpolating :
    ∃ c₀ c₁ d₀ d₁ : ℝ → EuclideanSpace ℝ (Fin 2),
      c₀ 0 ≠ d₀ 0 ∧ patch c₀ c₁ d₀ d₁ 0 0 ≠ c₀ 0 := by
  let c₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, 0]
  let c₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, 1]
  let d₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[0, t + 1]
  let d₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[1, t]
  have hne : c₀ 0 ≠ d₀ 0 := by
    intro heq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    simp [c₀, d₀] at h1
  refine ⟨c₀, c₁, d₀, d₁, hne, ?_⟩
  rw [patch_zero_zero]
  exact hne.symm

end Witnesses

end CoonsPatch

/-! ### 2. Multipatch Congruence and Block-Diagonal Matrix Assembly -/

namespace Matrix

section Assembly

/-- Multipatch congruence assembly `∑ p, (E p)ᵀ * M p * E p` combining local patch matrices
`M p : Matrix (I_loc p) (I_loc p) ℝ` via prolongation matrices `E p : Matrix (I_loc p) I_glob ℝ`.
-/
def assembleCongruence {P I_glob : Type*} [Fintype P] {I_loc : P → Type*}
    [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    (M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ) : Matrix I_glob I_glob ℝ :=
  ∑ p, (E p)ᵀ * M p * E p

/-- Definitional formula for `Matrix.assembleCongruence`. -/
theorem assembleCongruence_def {P I_glob : Type*} [Fintype P] {I_loc : P → Type*}
    [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    (M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ) :
    assembleCongruence E M = ∑ p, (E p)ᵀ * M p * E p := rfl

/-- Matrix-vector action of `Matrix.assembleCongruence`. -/
theorem mulVec_assembleCongruence {P I_glob : Type*} [Fintype P] [Fintype I_glob]
    {I_loc : P → Type*} [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    (M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ) (v : I_glob → ℝ) :
    assembleCongruence E M *ᵥ v = ∑ p, (E p)ᵀ *ᵥ (M p *ᵥ (E p *ᵥ v)) := by
  rw [assembleCongruence_def, sum_mulVec]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]

/-- Bilinear form identity for `Matrix.assembleCongruence`:
`u ⬝ᵥ (assembleCongruence E M *ᵥ v) = ∑ p, (E p *ᵥ u) ⬝ᵥ (M p *ᵥ (E p *ᵥ v))`. -/
theorem dotProduct_mulVec_assembleCongruence_bilinear {P I_glob : Type*} [Fintype P]
    [Fintype I_glob] {I_loc : P → Type*} [∀ p, Fintype (I_loc p)]
    (E : ∀ p, Matrix (I_loc p) I_glob ℝ) (M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ)
    (u v : I_glob → ℝ) :
    u ⬝ᵥ (assembleCongruence E M *ᵥ v) = ∑ p, (E p *ᵥ u) ⬝ᵥ (M p *ᵥ (E p *ᵥ v)) := by
  rw [mulVec_assembleCongruence, dotProduct_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Quadratic form identity for `Matrix.assembleCongruence`:
`v ⬝ᵥ (assembleCongruence E M *ᵥ v) = ∑ p, (E p *ᵥ v) ⬝ᵥ (M p *ᵥ (E p *ᵥ v))`. -/
theorem dotProduct_mulVec_assembleCongruence {P I_glob : Type*} [Fintype P] [Fintype I_glob]
    {I_loc : P → Type*} [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    (M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ) (v : I_glob → ℝ) :
    v ⬝ᵥ (assembleCongruence E M *ᵥ v) = ∑ p, (E p *ᵥ v) ⬝ᵥ (M p *ᵥ (E p *ᵥ v)) :=
  dotProduct_mulVec_assembleCongruence_bilinear E M v v

/-- Symmetry preservation for `Matrix.assembleCongruence`: if every local matrix `M p` is
symmetric, then `assembleCongruence E M` is symmetric. -/
theorem isSymm_assembleCongruence {P I_glob : Type*} [Fintype P] {I_loc : P → Type*}
    [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    {M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ} (hM : ∀ p, (M p).IsSymm) :
    (assembleCongruence E M).IsSymm := by
  rw [assembleCongruence_def, IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [transpose_mul, transpose_mul, transpose_transpose, (hM p).eq, ← Matrix.mul_assoc]

/-- Positive semidefiniteness preservation for `Matrix.assembleCongruence`: if every local matrix
`M p` is positive semidefinite, then `assembleCongruence E M` is positive semidefinite. -/
theorem posSemidef_assembleCongruence {P I_glob : Type*} [Fintype P] [Finite I_glob]
    {I_loc : P → Type*} [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    {M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ} (hM : ∀ p, (M p).PosSemidef) :
    (assembleCongruence E M).PosSemidef := by
  cases nonempty_fintype I_glob
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_assembleCongruence E fun p ↦ (hM p).isHermitian.isSymm))
    fun v ↦ ?_
  rw [star_trivial, dotProduct_mulVec_assembleCongruence]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  simpa only [star_trivial] using (hM p).dotProduct_mulVec_nonneg (E p *ᵥ v)

/-- Positive definiteness preservation for `Matrix.assembleCongruence`: if every local matrix `M p`
is positive definite and the prolongations `{E p}` have trivial common kernel
(`∀ v ≠ 0, ∃ p, E p *ᵥ v ≠ 0`), then `assembleCongruence E M` is positive definite. -/
theorem posDef_assembleCongruence {P I_glob : Type*} [Fintype P] [Fintype I_glob]
    {I_loc : P → Type*} [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    {M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ} (hM : ∀ p, (M p).PosDef)
    (hcover : ∀ v : I_glob → ℝ, v ≠ 0 → ∃ p, E p *ᵥ v ≠ 0) :
    (assembleCongruence E M).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_assembleCongruence E fun p ↦ (hM p).isHermitian.isSymm))
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_assembleCongruence]
  obtain ⟨p₀, hp₀⟩ := hcover v hv
  refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · simpa only [star_trivial] using (hM p).posSemidef.dotProduct_mulVec_nonneg (E p *ᵥ v)
  · simpa only [star_trivial] using (hM p₀).dotProduct_mulVec_pos hp₀

/-- Congruent preconditioning of an assembled multipatch matrix via
`Matrix.posDef_transpose_mul_mul`: if each `M p` is symmetric and the preconditioned patch energy
satisfies `γ_min * (y ⬝ᵥ y) ≤ ∑ p, (E p *ᵥ (R *ᵥ y)) ⬝ᵥ (M p *ᵥ (E p *ᵥ (R *ᵥ y)))` with
`γ_min > 0`, then `Rᵀ * assembleCongruence E M * R` is positive definite. -/
theorem posDef_transpose_mul_assembleCongruence_mul {P I_glob : Type*} [Fintype P] [Fintype I_glob]
    {I_loc : P → Type*} [∀ p, Fintype (I_loc p)] (E : ∀ p, Matrix (I_loc p) I_glob ℝ)
    {M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ} (hM : ∀ p, (M p).IsSymm)
    (R : Matrix I_glob I_glob ℝ) {γ_min : ℝ} (hγ : 0 < γ_min)
    (hlo : ∀ y : I_glob → ℝ,
      γ_min * dotProduct y y ≤ ∑ p, (E p *ᵥ (R *ᵥ y)) ⬝ᵥ (M p *ᵥ (E p *ᵥ (R *ᵥ y)))) :
    (Rᵀ * assembleCongruence E M * R).PosDef :=
  posDef_transpose_mul_mul (isSymm_assembleCongruence E hM) hγ fun y ↦ by
    rw [dotProduct_mulVec_assembleCongruence]
    exact hlo y

/-- Spectral condition number bound for a positive definite assembled multipatch matrix under
two-sided patch-energy Rayleigh bounds. -/
theorem spectralCond_assembleCongruence_le {P I_glob : Type*} [Fintype P] [Fintype I_glob]
    [Nonempty I_glob] {I_loc : P → Type*} [∀ p, Fintype (I_loc p)]
    (E : ∀ p, Matrix (I_loc p) I_glob ℝ) {M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ}
    (hA : (assembleCongruence E M).PosDef) {γ_min γ_max : ℝ} (hγ : 0 < γ_min)
    (hlo : ∀ v : I_glob → ℝ,
      γ_min * dotProduct v v ≤ ∑ p, (E p *ᵥ v) ⬝ᵥ (M p *ᵥ (E p *ᵥ v)))
    (hhi : ∀ v : I_glob → ℝ,
      ∑ p, (E p *ᵥ v) ⬝ᵥ (M p *ᵥ (E p *ᵥ v)) ≤ γ_max * dotProduct v v) :
    hA.spectralCond ≤ γ_max / γ_min :=
  hA.spectralCond_le_of_rayleigh_bounds hγ
    (fun v ↦ (dotProduct_mulVec_assembleCongruence E M v).symm ▸ hlo v)
    (fun v ↦ (dotProduct_mulVec_assembleCongruence E M v).symm ▸ hhi v)

/-! #### Index-Map Prolongation Matrices -/

/-- Index-map prolongation (gather) matrix `E_ι` for a local-to-global DOF map `ι : I_loc → I_glob`,
with entries `1` at `(i, ι i)` and `0` elsewhere. -/
def indexProlongation {I_loc I_glob : Type*} [DecidableEq I_glob] (ι : I_loc → I_glob) :
    Matrix I_loc I_glob ℝ :=
  Matrix.of fun i j ↦ if ι i = j then 1 else 0

/-- Definitional formula for `Matrix.indexProlongation`. -/
theorem indexProlongation_def {I_loc I_glob : Type*} [DecidableEq I_glob] (ι : I_loc → I_glob) :
    indexProlongation ι = Matrix.of fun i j ↦ if ι i = j then 1 else 0 := rfl

@[simp, grind =]
theorem indexProlongation_apply {I_loc I_glob : Type*} [DecidableEq I_glob]
    (ι : I_loc → I_glob) (i : I_loc) (j : I_glob) :
    indexProlongation ι i j = if ι i = j then 1 else 0 := rfl

/-- Action of `Matrix.indexProlongation ι` on a global vector `v`: row `i` gathers `v (ι i)`. -/
@[simp, grind =]
theorem mulVec_indexProlongation_apply {I_loc I_glob : Type*} [Fintype I_glob]
    [DecidableEq I_glob] (ι : I_loc → I_glob) (v : I_glob → ℝ) (i : I_loc) :
    (indexProlongation ι *ᵥ v) i = v (ι i) := by
  simp [mulVec, dotProduct]

/-- Function-level action `indexProlongation ι *ᵥ v = v ∘ ι`. -/
theorem mulVec_indexProlongation {I_loc I_glob : Type*} [Fintype I_glob]
    [DecidableEq I_glob] (ι : I_loc → I_glob) (v : I_glob → ℝ) :
    indexProlongation ι *ᵥ v = v ∘ ι := by
  ext i
  exact mulVec_indexProlongation_apply ι v i

/-- Positive definiteness of index-prolongation assembly when all local patch matrices `M p` are
positive definite and the local-to-global DOF maps cover every global DOF
(`⋃ p, Set.range (ι p) = Set.univ`). -/
theorem posDef_assembleCongruence_indexProlongation {P I_glob : Type*} [Fintype P]
    [Finite I_glob] [DecidableEq I_glob] {I_loc : P → Type*} [∀ p, Fintype (I_loc p)]
    (ι : ∀ p, I_loc p → I_glob) {M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ}
    (hM : ∀ p, (M p).PosDef) (hcover : (⋃ p, Set.range (ι p)) = Set.univ) :
    (assembleCongruence (fun p ↦ indexProlongation (ι p)) M).PosDef := by
  cases nonempty_fintype I_glob
  refine posDef_assembleCongruence (fun p ↦ indexProlongation (ι p)) hM fun v hv ↦ ?_
  have hex : ∃ g : I_glob, v g ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨g, hg⟩ := hex
  have hmem : g ∈ ⋃ p, Set.range (ι p) := by rw [hcover]; trivial
  rcases Set.mem_iUnion.mp hmem with ⟨p, i, hi⟩
  refine ⟨p, fun hzero ↦ hg ?_⟩
  have hval := congrFun hzero i
  simpa [hi] using hval

/-! #### Sigma-Indexed Block-Diagonal Factorization -/

/-- Stacked sigma-indexed prolongation matrix combining patch prolongations
`E p : Matrix (I_loc p) I_glob ℝ` into a single matrix `Matrix (Σ p, I_loc p) I_glob ℝ`. -/
def sigmaProlongation {P I_glob : Type*} {I_loc : P → Type*}
    (E : ∀ p, Matrix (I_loc p) I_glob ℝ) : Matrix (Σ p, I_loc p) I_glob ℝ :=
  Matrix.of fun pi j ↦ E pi.1 pi.2 j

/-- Definitional formula for `Matrix.sigmaProlongation`. -/
theorem sigmaProlongation_def {P I_glob : Type*} {I_loc : P → Type*}
    (E : ∀ p, Matrix (I_loc p) I_glob ℝ) :
    sigmaProlongation E = Matrix.of fun pi j ↦ E pi.1 pi.2 j := rfl

@[simp, grind =]
theorem sigmaProlongation_apply {P I_glob : Type*} {I_loc : P → Type*}
    (E : ∀ p, Matrix (I_loc p) I_glob ℝ) (pi : Σ p, I_loc p) (j : I_glob) :
    sigmaProlongation E pi j = E pi.1 pi.2 j := rfl

/-- **Block-diagonal factorization of multipatch assembly**: with the sigma-indexed block-diagonal
matrix `Matrix.blockDiagonal' M` and stacked prolongation `Matrix.sigmaProlongation E`,
`(sigmaProlongation E)ᵀ * blockDiagonal' M * sigmaProlongation E = assembleCongruence E M`. -/
theorem transpose_sigmaProlongation_mul_blockDiagonal'_mul {P I_glob : Type*} [Fintype P]
    [DecidableEq P] {I_loc : P → Type*} [∀ p, Fintype (I_loc p)]
    (E : ∀ p, Matrix (I_loc p) I_glob ℝ) (M : ∀ p, Matrix (I_loc p) (I_loc p) ℝ) :
    (sigmaProlongation E)ᵀ * Matrix.blockDiagonal' M * sigmaProlongation E =
      assembleCongruence E M := by
  ext i j
  rw [assembleCongruence_def]
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply, sigmaProlongation_apply,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply_ne M y x hqp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

end Assembly

/-! #### Two-Patch SPD Assembly Witness -/

section Witnesses

/-- Nontrivial two-patch SPD assembly witness: two `2 × 2` SPD matrices `[[2, -1], [-1, 2]]`
sharing global interface DOF `1 ∈ Fin 3` via `ι₀ = ![0, 1]` and `ι₁ = ![1, 2]` assemble into
the `3 × 3` SPD global matrix `[[2, -1, 0], [-1, 4, -1], [0, -1, 2]]`. -/
theorem exists_two_patch_spd_assembly_witness :
    ∃ (ι : Fin 2 → Fin 2 → Fin 3) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ p, (M p).PosDef) ∧
      (⋃ p, Set.range (ι p)) = Set.univ ∧
      (assembleCongruence (fun p ↦ indexProlongation (ι p)) M).PosDef ∧
      assembleCongruence (fun p ↦ indexProlongation (ι p)) M 0 0 = 2 ∧
      assembleCongruence (fun p ↦ indexProlongation (ι p)) M 1 1 = 4 ∧
      assembleCongruence (fun p ↦ indexProlongation (ι p)) M 2 2 = 2 ∧
      assembleCongruence (fun p ↦ indexProlongation (ι p)) M 0 1 = -1 ∧
      assembleCongruence (fun p ↦ indexProlongation (ι p)) M 0 2 = 0 := by
  let ι : Fin 2 → Fin 2 → Fin 3 := fun p ↦ if p = 0 then ![0, 1] else ![1, 2]
  let Kloc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Kloc
  have hKloc_symm : Kloc.IsSymm := by
    refine IsSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Kloc]
  have hKloc_posDef : Kloc.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hKloc_symm) fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (Kloc *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 + (v 0 - v 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, Kloc]
      ring
    rw [hquad]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext i
      fin_cases i <;> simp [hboth]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 0 - v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
  have hM : ∀ p, (M p).PosDef := fun _ ↦ hKloc_posDef
  have hcover : (⋃ p, Set.range (ι p)) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    fin_cases g
    · exact ⟨0, 0, by simp [ι]⟩
    · exact ⟨0, 1, by simp [ι]⟩
    · exact ⟨1, 1, by simp [ι]⟩
  have hposDef : (assembleCongruence (fun p ↦ indexProlongation (ι p)) M).PosDef :=
    posDef_assembleCongruence_indexProlongation ι hM hcover
  refine ⟨ι, M, hM, hcover, hposDef, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [assembleCongruence_def, Matrix.sum_apply, Matrix.mul_apply, transpose_apply,
      Fin.sum_univ_two, ι, M, Kloc]

end Witnesses

end Matrix

end
