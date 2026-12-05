module

public import PaperLib.Geometry.MeanCurvatureBernstein.TranslationSurface

import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein

/-!
# Quasilinear Operators of Mean Curvature Type and Rigidity Foundations (under standard Lean axioms)

Quasilinear second-order non-divergence operators of mean curvature type (`namespace TauCeti`),
structural quadratic-form algebra, exact `C = 0` characterization, rank-one inverse-metric
perturbations, Euclidean Laplacian exclusion, intrinsic Gauss-map Dirichlet energy `|S_ν|_g²` and
its (under standard Lean axioms) two-dimensional quasiregularity inequality, the scale-fixed
Bernstein property,
unconditional base cases (`C ≤ 0`, `n = 1`, entire translation surfaces), and sharpness
counterexamples on bounded domains and for isotropic uniform ellipticity.

## Main declarations
- `TauCeti.meanCurvatureTypeOp`, `TauCeti.SatisfiesMeanCurvatureTypePDEOn`,
  `TauCeti.SatisfiesMeanCurvatureTypePDE`, `TauCeti.IsMeanCurvatureTypeCoeffsOn`,
  `TauCeti.IsMeanCurvatureTypeCoeffs`, `TauCeti.invGraphMetricRankOnePerturb`.
- `TauCeti.isMeanCurvatureTypeCoeffs_invGraphMetricMatrix`,
  `TauCeti.isMeanCurvatureTypeCoeffs_zero_iff`,
  `TauCeti.quadForm_invGraphMetricRankOnePerturb_bounds`,
  `TauCeti.isMeanCurvatureTypeCoeffsOn_invGraphMetricRankOnePerturb`,
  `TauCeti.isMeanCurvatureTypeCoeffs_invGraphMetricRankOnePerturb`,
  `TauCeti.meanCurvatureTypeOp_smul`, `TauCeti.satisfiesMeanCurvatureTypePDEOn_smul_iff`,
  `TauCeti.satisfiesMeanCurvatureTypePDE_smul_iff`,
  `TauCeti.IsAffineGraphFunOn.satisfiesMeanCurvatureTypePDEOn`,
  `TauCeti.IsAffineGraphFun.satisfiesMeanCurvatureTypePDE`,
  `TauCeti.satisfiesMeanCurvatureTypePDEOn_invGraphMetricMatrix_iff`,
  `TauCeti.satisfiesMeanCurvatureTypePDE_invGraphMetricMatrix_iff`,
  `TauCeti.not_isMeanCurvatureTypeCoeffs_one`.
- `TauCeti.graphGaussMapEnergy`, `TauCeti.IsAffineGraphFun.graphGaussMapEnergy_eq_zero`,
  `TauCeti.graphGaussMapEnergy_nonneg_fin_two`,
  `TauCeti.graphGaussMapEnergy_eq_sq_meanCurvature_sub_two_mul_gaussCurvature`,
  `TauCeti.graphGaussMapEnergy_le_of_meanCurvatureType`,
  `TauCeti.graphGaussCurvature2D_nonpos_of_meanCurvatureType`.
- `TauCeti.HasMeanCurvatureTypeBernsteinAt`, `TauCeti.hasMeanCurvatureTypeBernsteinAt_of_nonpos`,
  `TauCeti.isAffineGraphFun_of_meanCurvatureType_fin_one`,
  `TauCeti.isAffineGraphFun_translationGraphFun_of_minimalSurfacePDE`,
  `TauCeti.satisfiesMeanCurvatureTypePDEOn_scherkSquare`,
  `TauCeti.exists_open_isBounded_satisfiesMeanCurvatureTypePDEOn_not_affine`,
  `TauCeti.harmonicSaddle2D`, `TauCeti.satisfiesMeanCurvatureTypePDE_one_harmonicSaddle2D`,
  `TauCeti.not_isAffineGraphFun_harmonicSaddle2D`,
  `TauCeti.exists_uniformlyElliptic_entire_solution_not_isAffineGraphFun`.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti

private theorem sum_matrix_quad_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, M i j * v i * v j) = v ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Part 1: Quasilinear operators of mean curvature type -/

section MeanCurvatureTypeDefs
variable {n : ℕ}

section ExplicitDefs
variable (Ω : Set (EuclideanSpace ℝ (Fin n))) (C : ℝ)
  (A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Quasilinear second-order non-divergence operator
`(L_A u)(x) = ∑ i, ∑ j, A(x, u(x), ∇ u(x))_{ij} ∂_i ∂_j u(x)` on `ℝⁿ`. -/
noncomputable def meanCurvatureTypeOp : ℝ :=
  PDE.nonDivergenceOp (fun y ↦ A y (u y) (∇ u y)) 0 0 u x

/-- Unfolding identity for `TauCeti.meanCurvatureTypeOp` as a function on `ℝⁿ`. -/
theorem meanCurvatureTypeOp_def : meanCurvatureTypeOp A u =
    fun y ↦ PDE.nonDivergenceOp (fun z ↦ A z (u z) (∇ u z)) 0 0 u y := by rfl

/-- Pointwise evaluation formula for `TauCeti.meanCurvatureTypeOp`. -/
@[simp, grind =] theorem meanCurvatureTypeOp_apply : meanCurvatureTypeOp A u x =
    PDE.nonDivergenceOp (fun y ↦ A y (u y) (∇ u y)) 0 0 u x := by rfl

/-- Explicit double-sum expansion of `TauCeti.meanCurvatureTypeOp`. -/
theorem meanCurvatureTypeOp_eq_sum : meanCurvatureTypeOp A u x =
    ∑ i : Fin n, ∑ j : Fin n, A x (u x) (∇ u x) i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [meanCurvatureTypeOp_apply, PDE.nonDivergenceOp_apply]; simp

/-- Classical `C²(Ω)` solution predicate for `L_A u = 0` on `Ω ⊆ ℝⁿ`. -/
def SatisfiesMeanCurvatureTypePDEOn : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ y ∈ Ω, meanCurvatureTypeOp A u y = 0

/-- Unfolding identity for `TauCeti.SatisfiesMeanCurvatureTypePDEOn`. -/
theorem satisfiesMeanCurvatureTypePDEOn_def : SatisfiesMeanCurvatureTypePDEOn Ω A u =
    (ContDiffOn ℝ 2 u Ω ∧ ∀ y ∈ Ω, meanCurvatureTypeOp A u y = 0) := by rfl

/-- Entire classical `C²(ℝⁿ)` solution predicate for `L_A u = 0` on `ℝⁿ`. -/
def SatisfiesMeanCurvatureTypePDE : Prop :=
  ContDiff ℝ 2 u ∧ ∀ y, meanCurvatureTypeOp A u y = 0

/-- Unfolding identity for `TauCeti.SatisfiesMeanCurvatureTypePDE`. -/
theorem satisfiesMeanCurvatureTypePDE_def : SatisfiesMeanCurvatureTypePDE A u =
    (ContDiff ℝ 2 u ∧ ∀ y, meanCurvatureTypeOp A u y = 0) := by rfl

/-- `C`-mean-curvature-type coefficient predicate on `Ω ⊆ ℝⁿ`: `0 ≤ C` and for all `x ∈ Ω`,
`z ∈ ℝ`, `p ∈ ℝⁿ`, `A(x, z, p)` is symmetric with quadratic form sandwiched between
`invGraphMetricForm p` and `(1 + C) * invGraphMetricForm p`. -/
def IsMeanCurvatureTypeCoeffsOn : Prop :=
  0 ≤ C ∧ ∀ y ∈ Ω, ∀ (z : ℝ) (p : EuclideanSpace ℝ (Fin n)), (A y z p).IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      invGraphMetricForm p ξ ≤ (∑ i : Fin n, ∑ j : Fin n, A y z p i j * ξ i * ξ j) ∧
      (∑ i : Fin n, ∑ j : Fin n, A y z p i j * ξ i * ξ j) ≤
        (1 + C) * invGraphMetricForm p ξ

/-- Unfolding identity for `TauCeti.IsMeanCurvatureTypeCoeffsOn`. -/
theorem isMeanCurvatureTypeCoeffsOn_def : IsMeanCurvatureTypeCoeffsOn Ω C A =
    (0 ≤ C ∧ ∀ y ∈ Ω, ∀ (z : ℝ) (p : EuclideanSpace ℝ (Fin n)), (A y z p).IsSymm ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        invGraphMetricForm p ξ ≤ (∑ i : Fin n, ∑ j : Fin n, A y z p i j * ξ i * ξ j) ∧
        (∑ i : Fin n, ∑ j : Fin n, A y z p i j * ξ i * ξ j) ≤
          (1 + C) * invGraphMetricForm p ξ) := by rfl

/-- Global `C`-mean-curvature-type coefficient predicate on `ℝⁿ`. -/
def IsMeanCurvatureTypeCoeffs : Prop := IsMeanCurvatureTypeCoeffsOn Set.univ C A

/-- Unfolding identity for `TauCeti.IsMeanCurvatureTypeCoeffs`. -/
theorem isMeanCurvatureTypeCoeffs_def :
    IsMeanCurvatureTypeCoeffs C A = IsMeanCurvatureTypeCoeffsOn Set.univ C A := by rfl
end ExplicitDefs

section PredAPI
variable {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {C C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Definitional equivalence for `TauCeti.SatisfiesMeanCurvatureTypePDEOn`. -/
@[simp, grind =] theorem satisfiesMeanCurvatureTypePDEOn_iff :
    SatisfiesMeanCurvatureTypePDEOn Ω A u ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, meanCurvatureTypeOp A u x = 0 := by rfl

/-- Extract `C²` regularity on `Ω` from `TauCeti.SatisfiesMeanCurvatureTypePDEOn`. -/
theorem SatisfiesMeanCurvatureTypePDEOn.contDiffOn
    (hu : SatisfiesMeanCurvatureTypePDEOn Ω A u) : ContDiffOn ℝ 2 u Ω := hu.1

/-- Extract pointwise PDE vanishing `L_A u(x) = 0` for `x ∈ Ω`. -/
theorem SatisfiesMeanCurvatureTypePDEOn.op_eq_zero
    (hu : SatisfiesMeanCurvatureTypePDEOn Ω A u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    meanCurvatureTypeOp A u x = 0 := hu.2 x hx

/-- Restriction of `TauCeti.SatisfiesMeanCurvatureTypePDEOn` to a smaller subset `Ω₁ ⊆ Ω₂`. -/
theorem SatisfiesMeanCurvatureTypePDEOn.mono_set
    (hu : SatisfiesMeanCurvatureTypePDEOn Ω₂ A u) (hsub : Ω₁ ⊆ Ω₂) :
    SatisfiesMeanCurvatureTypePDEOn Ω₁ A u := ⟨hu.1.mono hsub, fun x hx ↦ hu.2 x (hsub hx)⟩

/-- Definitional equivalence for `TauCeti.SatisfiesMeanCurvatureTypePDE`. -/
@[simp, grind =] theorem satisfiesMeanCurvatureTypePDE_iff :
    SatisfiesMeanCurvatureTypePDE A u ↔
      ContDiff ℝ 2 u ∧ ∀ x, meanCurvatureTypeOp A u x = 0 := by rfl

/-- Equivalence between `TauCeti.SatisfiesMeanCurvatureTypePDE` and the `Set.univ` restriction. -/
theorem satisfiesMeanCurvatureTypePDE_iff_on_univ :
    SatisfiesMeanCurvatureTypePDE A u ↔ SatisfiesMeanCurvatureTypePDEOn Set.univ A u := by
  simp [contDiffOn_univ]

/-- Extract global `C²` regularity from `TauCeti.SatisfiesMeanCurvatureTypePDE`. -/
theorem SatisfiesMeanCurvatureTypePDE.contDiff
    (hu : SatisfiesMeanCurvatureTypePDE A u) : ContDiff ℝ 2 u := hu.1

/-- Extract pointwise PDE vanishing `L_A u(x) = 0` at any `x ∈ ℝⁿ`. -/
theorem SatisfiesMeanCurvatureTypePDE.op_eq_zero
    (hu : SatisfiesMeanCurvatureTypePDE A u) (x : EuclideanSpace ℝ (Fin n)) :
    meanCurvatureTypeOp A u x = 0 := hu.2 x

/-- Restrict an entire classical solution `TauCeti.SatisfiesMeanCurvatureTypePDE` to `Ω ⊆ ℝⁿ`. -/
theorem SatisfiesMeanCurvatureTypePDE.satisfiesMeanCurvatureTypePDEOn
    (hu : SatisfiesMeanCurvatureTypePDE A u) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesMeanCurvatureTypePDEOn Ω A u := ⟨hu.1.contDiffOn, fun x _ ↦ hu.2 x⟩

/-- Definitional equivalence for `TauCeti.IsMeanCurvatureTypeCoeffsOn`. -/
@[simp, grind =] theorem isMeanCurvatureTypeCoeffsOn_iff :
    IsMeanCurvatureTypeCoeffsOn Ω C A ↔
      0 ≤ C ∧ ∀ x ∈ Ω, ∀ (z : ℝ) (p : EuclideanSpace ℝ (Fin n)), (A x z p).IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          invGraphMetricForm p ξ ≤ (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ∧
          (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ≤
            (1 + C) * invGraphMetricForm p ξ := by rfl

/-- Nonnegativity `0 ≤ C` of the mean-curvature-type constant on `Ω`. -/
theorem IsMeanCurvatureTypeCoeffsOn.nonneg (hA : IsMeanCurvatureTypeCoeffsOn Ω C A) :
    0 ≤ C := hA.1

/-- Pointwise symmetry of `A(x, z, p)` for `x ∈ Ω`. -/
theorem IsMeanCurvatureTypeCoeffsOn.isSymm (hA : IsMeanCurvatureTypeCoeffsOn Ω C A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (A x z p).IsSymm := (hA.2 x hx z p).1

/-- Pointwise quadratic-form sandwich bounds for `A(x, z, p)` on `Ω`. -/
theorem IsMeanCurvatureTypeCoeffsOn.quadForm_bounds (hA : IsMeanCurvatureTypeCoeffsOn Ω C A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (z : ℝ) (p ξ : EuclideanSpace ℝ (Fin n)) :
    invGraphMetricForm p ξ ≤ (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ∧
    (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ≤
      (1 + C) * invGraphMetricForm p ξ := (hA.2 x hx z p).2 ξ

/-- Upward monotonicity of `TauCeti.IsMeanCurvatureTypeCoeffsOn` in the constant `C₁ ≤ C₂`. -/
theorem IsMeanCurvatureTypeCoeffsOn.mono_const (hA : IsMeanCurvatureTypeCoeffsOn Ω C₁ A)
    (hC : C₁ ≤ C₂) : IsMeanCurvatureTypeCoeffsOn Ω C₂ A :=
  ⟨hA.1.trans hC, fun x hx z p ↦ ⟨hA.isSymm hx z p, fun ξ ↦
    ⟨(hA.quadForm_bounds hx z p ξ).1, (hA.quadForm_bounds hx z p ξ).2.trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (le_trans (by positivity) (invGraphMetricForm_bounds p ξ).1))⟩⟩⟩

/-- Restriction of `TauCeti.IsMeanCurvatureTypeCoeffsOn` to a smaller subset `Ω₁ ⊆ Ω₂`. -/
theorem IsMeanCurvatureTypeCoeffsOn.mono_set (hA : IsMeanCurvatureTypeCoeffsOn Ω₂ C A)
    (hsub : Ω₁ ⊆ Ω₂) : IsMeanCurvatureTypeCoeffsOn Ω₁ C A := ⟨hA.1, fun x hx ↦ hA.2 x (hsub hx)⟩

/-- Pointwise positive-definiteness of `A(x, z, p)` from `TauCeti.IsMeanCurvatureTypeCoeffsOn`. -/
theorem IsMeanCurvatureTypeCoeffsOn.posDef (hA : IsMeanCurvatureTypeCoeffsOn Ω C A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (A x z p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.isSymm hx z p
  · let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hξ : ξ ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    rw [star_trivial, ← sum_matrix_quad_eq_dotProduct (A x z p) v]
    exact lt_of_lt_of_le (div_pos (pow_pos (norm_pos_iff.mpr hξ) 2) (by positivity))
      ((invGraphMetricForm_bounds p ξ).1.trans (hA.quadForm_bounds hx z p ξ).1)

/-- Definitional equivalence for `TauCeti.IsMeanCurvatureTypeCoeffs`. -/
@[simp, grind =] theorem isMeanCurvatureTypeCoeffs_iff :
    IsMeanCurvatureTypeCoeffs C A ↔
      0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)),
        (A x z p).IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
          invGraphMetricForm p ξ ≤ (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ∧
          (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ≤
            (1 + C) * invGraphMetricForm p ξ := by simp [IsMeanCurvatureTypeCoeffs]

/-- Nonnegativity `0 ≤ C` of the global mean-curvature-type constant. -/
theorem IsMeanCurvatureTypeCoeffs.nonneg (hA : IsMeanCurvatureTypeCoeffs C A) : 0 ≤ C := hA.1

/-- Global pointwise symmetry of `A(x, z, p)` from `TauCeti.IsMeanCurvatureTypeCoeffs`. -/
theorem IsMeanCurvatureTypeCoeffs.isSymm (hA : IsMeanCurvatureTypeCoeffs C A)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (A x z p).IsSymm := IsMeanCurvatureTypeCoeffsOn.isSymm hA (Set.mem_univ x) z p

/-- Global pointwise quadratic-form sandwich bounds for `A(x, z, p)`. -/
theorem IsMeanCurvatureTypeCoeffs.quadForm_bounds (hA : IsMeanCurvatureTypeCoeffs C A)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p ξ : EuclideanSpace ℝ (Fin n)) :
    invGraphMetricForm p ξ ≤ (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ∧
    (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) ≤
      (1 + C) * invGraphMetricForm p ξ :=
  IsMeanCurvatureTypeCoeffsOn.quadForm_bounds hA (Set.mem_univ x) z p ξ

/-- Upward monotonicity of `TauCeti.IsMeanCurvatureTypeCoeffs` in the constant `C₁ ≤ C₂`. -/
theorem IsMeanCurvatureTypeCoeffs.mono_const (hA : IsMeanCurvatureTypeCoeffs C₁ A)
    (hC : C₁ ≤ C₂) : IsMeanCurvatureTypeCoeffs C₂ A := IsMeanCurvatureTypeCoeffsOn.mono_const hA hC

/-- Restrict global `C`-mean-curvature-type coefficients to any subset `Ω ⊆ ℝⁿ`. -/
theorem IsMeanCurvatureTypeCoeffs.isMeanCurvatureTypeCoeffsOn (hA : IsMeanCurvatureTypeCoeffs C A)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : IsMeanCurvatureTypeCoeffsOn Ω C A :=
  IsMeanCurvatureTypeCoeffsOn.mono_set hA (Set.subset_univ Ω)

/-- Global pointwise positive-definiteness of `A(x, z, p)`. -/
theorem IsMeanCurvatureTypeCoeffs.posDef (hA : IsMeanCurvatureTypeCoeffs C A)
    (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (A x z p).PosDef := IsMeanCurvatureTypeCoeffsOn.posDef hA (Set.mem_univ x) z p
end PredAPI

/-- Rank-one symmetric perturbation `g⁻¹(p) + R v vᵀ` of `TauCeti.invGraphMetricMatrix p`. -/
noncomputable def invGraphMetricRankOnePerturb (p : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  invGraphMetricMatrix p + R • Matrix.of fun i j ↦ v i * v j

/-- Unfolding identity for `TauCeti.invGraphMetricRankOnePerturb`. -/
theorem invGraphMetricRankOnePerturb_def (p : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : invGraphMetricRankOnePerturb p R v =
    invGraphMetricMatrix p + R • Matrix.of fun i j ↦ v i * v j := by rfl

/-- Entrywise evaluation formula for `TauCeti.invGraphMetricRankOnePerturb`. -/
@[simp, grind =] theorem invGraphMetricRankOnePerturb_apply (p : EuclideanSpace ℝ (Fin n))
    (R : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    invGraphMetricRankOnePerturb p R v i j = invGraphMetricMatrix p i j + R * (v i * v j) := by
  rfl

/-- Symmetry of `TauCeti.invGraphMetricRankOnePerturb p R v`. -/
theorem invGraphMetricRankOnePerturb_isSymm (p : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : (invGraphMetricRankOnePerturb p R v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, invGraphMetricRankOnePerturb_apply,
    invGraphMetricMatrix_apply, eq_comm]; ring
end MeanCurvatureTypeDefs

/-! ### Part 2: Structural algebra, `C = 0` uniqueness, rank-one perturbations, and exclusion -/

section StructureAndPerturbations
variable {n : ℕ}

/-- The minimal-surface inverse metric `g⁻¹(p)` is of `0`-mean-curvature type on `ℝⁿ`. -/
theorem isMeanCurvatureTypeCoeffs_invGraphMetricMatrix :
    IsMeanCurvatureTypeCoeffs 0
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) (p : EuclideanSpace ℝ (Fin n)) ↦
        invGraphMetricMatrix p) := by
  rw [isMeanCurvatureTypeCoeffs_iff]
  refine ⟨le_rfl, fun _ _ p ↦ ⟨invGraphMetricMatrix_isSymm p, fun ξ ↦ ?_⟩⟩
  rw [sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm, add_zero, one_mul]; exact ⟨le_rfl, le_rfl⟩

/-- **Exact `C = 0` characterization**: `A` is of `0`-mean-curvature type on `ℝⁿ` iff
`A(x, z, p) = invGraphMetricMatrix p` identically. -/
theorem isMeanCurvatureTypeCoeffs_zero_iff
    {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} :
    IsMeanCurvatureTypeCoeffs 0 A ↔ ∀ x z p, A x z p = invGraphMetricMatrix p := by
  refine ⟨fun hA x z p ↦ ?_, fun h ↦ ?_⟩
  · set D := A x z p - invGraphMetricMatrix p
    have hD_symm : D.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, (hA.isSymm x z p).eq,
        (invGraphMetricMatrix_isSymm p).eq]
    have hD_quad (v : Fin n → ℝ) : v ⬝ᵥ (D *ᵥ v) = 0 := by
      let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hbounds := hA.quadForm_bounds x z p ξ; rw [add_zero, one_mul] at hbounds
      rw [← sum_matrix_quad_eq_dotProduct D v]
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, D i j * v i * v j) =
          (∑ i : Fin n, ∑ j : Fin n, A x z p i j * ξ i * ξ j) -
          (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * ξ i * ξ j) := by
        simp_rw [D, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; rfl
      rw [hsplit, le_antisymm hbounds.2 hbounds.1,
        sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm, sub_self]
    ext a b
    let ea : Fin n → ℝ := Pi.single a 1; let eb : Fin n → ℝ := Pi.single b 1
    have hpos := hD_quad (ea + eb); have hneg := hD_quad (ea - eb)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub] at hpos hneg
    have hpair (i j : Fin n) : Pi.single i (1 : ℝ) ⬝ᵥ (D *ᵥ Pi.single j 1) = D i j := by
      simp [Matrix.mulVec_single, single_dotProduct]
    have hsymm : D b a = D a b := congrFun (congrFun hD_symm.eq a) b
    rw [hpair, hpair, hpair, hpair] at hpos hneg
    exact sub_eq_zero.mp (show D a b = 0 by linarith)
  · have hfun : A = fun _ _ p ↦ invGraphMetricMatrix p := by ext x z p i j; rw [h x z p]
    rw [hfun]; exact isMeanCurvatureTypeCoeffs_invGraphMetricMatrix

private theorem sq_inner_le_invGraphMetricForm (p v ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪v, ξ⟫_ℝ ^ 2 ≤ (‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) * invGraphMetricForm p ξ := by
  have hden : 0 < 1 + ‖p‖ ^ 2 := by positivity
  set w : EuclideanSpace ℝ (Fin n) := v + ⟪p, v⟫_ℝ • p; set a : ℝ := ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2
  have hpw : ⟪p, w⟫_ℝ = (1 + ‖p‖ ^ 2) * ⟪p, v⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hw_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪p, v⟫_ℝ ^ 2 + ⟪p, v⟫_ℝ ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm v p]; ring
  have hpoly (t : ℝ) : 0 ≤ t ^ 2 * a + 2 * t * ⟪v, ξ⟫_ℝ + invGraphMetricForm p ξ := by
    have hnn : 0 ≤ invGraphMetricForm p (t • w + ξ) :=
      le_trans (by positivity) (invGraphMetricForm_bounds p (t • w + ξ)).1
    have hexp : invGraphMetricForm p (t • w + ξ) =
        t ^ 2 * a + 2 * t * ⟪v, ξ⟫_ℝ + invGraphMetricForm p ξ := by
      rw [invGraphMetricForm_apply, invGraphMetricForm_apply, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, inner_add_right,
        real_inner_smul_right, hpw, hw_sq, inner_add_left, real_inner_smul_left]
      dsimp only [a]; field_simp [hden.ne']; ring
    linarith
  by_cases ha : a = 0
  · have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ⟪p, v⟫_ℝ]))
    simp [hv0, ha]
  · have ha_pos : 0 < a := lt_of_le_of_ne (by positivity) (Ne.symm ha)
    have hmul := mul_nonneg ha_pos.le (hpoly (-⟪v, ξ⟫_ℝ / a))
    have halg : a * ((-⟪v, ξ⟫_ℝ / a) ^ 2 * a + 2 * (-⟪v, ξ⟫_ℝ / a) * ⟪v, ξ⟫_ℝ +
        invGraphMetricForm p ξ) = a * invGraphMetricForm p ξ - ⟪v, ξ⟫_ℝ ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith

/-- Quadratic-form sandwich bounds for `g⁻¹(p) + R v vᵀ` when
`0 ≤ R (‖v‖² + ⟪p, v⟫²) ≤ C`. -/
theorem quadForm_invGraphMetricRankOnePerturb_bounds {C R : ℝ}
    {p v ξ : EuclideanSpace ℝ (Fin n)} (hR0 : 0 ≤ R * (‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2))
    (hbound : R * (‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) ≤ C) :
    invGraphMetricForm p ξ ≤
      (∑ i : Fin n, ∑ j : Fin n, invGraphMetricRankOnePerturb p R v i j * ξ i * ξ j) ∧
    (∑ i : Fin n, ∑ j : Fin n, invGraphMetricRankOnePerturb p R v i j * ξ i * ξ j) ≤
      (1 + C) * invGraphMetricForm p ξ := by
  have hinner : (∑ i : Fin n, v i * ξ i) = ⟪v, ξ⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, invGraphMetricRankOnePerturb p R v i j * ξ i * ξ j) =
        invGraphMetricForm p ξ + R * ⟪v, ξ⟫_ℝ ^ 2 := by
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, invGraphMetricRankOnePerturb p R v i j * ξ i * ξ j) =
          (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * ξ i * ξ j) +
          R * ((∑ i : Fin n, v i * ξ i) * (∑ j : Fin n, v j * ξ j)) := by
      simp_rw [invGraphMetricRankOnePerturb_apply, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm, hinner, sq]
  rw [hquad]
  have hG : 0 ≤ invGraphMetricForm p ξ :=
    le_trans (by positivity) (invGraphMetricForm_bounds p ξ).1
  by_cases hv : v = 0
  · subst hv
    have hC : 0 ≤ C := hR0.trans hbound
    simp only [inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, le_refl, true_and]
    nlinarith
  · have ha_pos : 0 < ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 := by
      have hvn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
      linarith [sq_nonneg ⟪p, v⟫_ℝ]
    have hR : 0 ≤ R := nonneg_of_mul_nonneg_left hR0 ha_pos
    refine ⟨le_add_of_nonneg_right (mul_nonneg hR (sq_nonneg _)), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (sq_inner_le_invGraphMetricForm p v ξ) hR
    have h2 := mul_le_mul_of_nonneg_right hbound hG
    linarith [mul_assoc R (‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) (invGraphMetricForm p ξ)]

/-- Domain-level rank-one perturbation closure for `TauCeti.IsMeanCurvatureTypeCoeffsOn`. -/
theorem isMeanCurvatureTypeCoeffsOn_invGraphMetricRankOnePerturb
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hC : 0 ≤ C) (hR0 : ∀ x ∈ Ω, ∀ z p, 0 ≤ R x z p * (‖v x z p‖ ^ 2 + ⟪p, v x z p⟫_ℝ ^ 2))
    (hbound : ∀ x ∈ Ω, ∀ z p, R x z p * (‖v x z p‖ ^ 2 + ⟪p, v x z p⟫_ℝ ^ 2) ≤ C) :
    IsMeanCurvatureTypeCoeffsOn Ω C
      (fun x z p ↦ invGraphMetricRankOnePerturb p (R x z p) (v x z p)) :=
  ⟨hC, fun x hx z p ↦ ⟨invGraphMetricRankOnePerturb_isSymm p (R x z p) (v x z p),
    fun _ ↦ quadForm_invGraphMetricRankOnePerturb_bounds (hR0 x hx z p) (hbound x hx z p)⟩⟩

/-- Global rank-one perturbation closure for `TauCeti.IsMeanCurvatureTypeCoeffs`. -/
theorem isMeanCurvatureTypeCoeffs_invGraphMetricRankOnePerturb {C : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hR0 : ∀ x z p, 0 ≤ R x z p * (‖v x z p‖ ^ 2 + ⟪p, v x z p⟫_ℝ ^ 2))
    (hbound : ∀ x z p, R x z p * (‖v x z p‖ ^ 2 + ⟪p, v x z p⟫_ℝ ^ 2) ≤ C) :
    IsMeanCurvatureTypeCoeffs C
      (fun x z p ↦ invGraphMetricRankOnePerturb p (R x z p) (v x z p)) :=
  isMeanCurvatureTypeCoeffsOn_invGraphMetricRankOnePerturb
    (le_trans (hR0 0 0 0) (hbound 0 0 0))
    (fun x _ z p ↦ hR0 x z p) (fun x _ z p ↦ hbound x z p)

section MultipliersAndAffine
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {c : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Scalar multiplier homogeneity `L_{c A} u(x) = c(x, u(x), ∇ u(x)) * L_A u(x)`. -/
theorem meanCurvatureTypeOp_smul
    (c : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meanCurvatureTypeOp (fun y z p ↦ c y z p • A y z p) u x =
      c x (u x) (∇ u x) * meanCurvatureTypeOp A u x := by
  rw [meanCurvatureTypeOp_eq_sum, meanCurvatureTypeOp_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Nonvanishing scalar multiplier invariance for `TauCeti.SatisfiesMeanCurvatureTypePDEOn`. -/
theorem satisfiesMeanCurvatureTypePDEOn_smul_iff (hc : ∀ x ∈ Ω, c x (u x) (∇ u x) ≠ 0) :
    SatisfiesMeanCurvatureTypePDEOn Ω (fun y z p ↦ c y z p • A y z p) u ↔
      SatisfiesMeanCurvatureTypePDEOn Ω A u := by
  simp only [satisfiesMeanCurvatureTypePDEOn_iff, meanCurvatureTypeOp_smul]
  exact and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by
    rw [mul_eq_zero, or_iff_right (hc x hx)]

/-- Nonvanishing scalar multiplier invariance for `TauCeti.SatisfiesMeanCurvatureTypePDE`. -/
theorem satisfiesMeanCurvatureTypePDE_smul_iff (hc : ∀ x, c x (u x) (∇ u x) ≠ 0) :
    SatisfiesMeanCurvatureTypePDE (fun y z p ↦ c y z p • A y z p) u ↔
      SatisfiesMeanCurvatureTypePDE A u := by
  rw [satisfiesMeanCurvatureTypePDE_iff_on_univ, satisfiesMeanCurvatureTypePDE_iff_on_univ]
  exact satisfiesMeanCurvatureTypePDEOn_smul_iff fun x _ ↦ hc x

/-- Every function affine on an open domain `Ω ⊆ ℝⁿ` solves `L_A u = 0` on `Ω`. -/
theorem IsAffineGraphFunOn.satisfiesMeanCurvatureTypePDEOn (hΩ : IsOpen Ω)
    (hu : IsAffineGraphFunOn Ω u) : SatisfiesMeanCurvatureTypePDEOn Ω A u := by
  rcases isAffineGraphFunOn_iff.mp hu with ⟨a, c₀, h⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ a + ⟪c₀, y⟫_ℝ
  have hg_aff : IsAffineGraphFun g := isAffineGraphFun_add_inner a c₀
  refine ⟨(hg_aff.contDiff (k := 2)).contDiffOn.congr h, fun x hx ↦ ?_⟩
  have hev : u =ᶠ[nhds x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, h⟩
  have h2 : fderiv ℝ (fderiv ℝ u) x = 0 := by
    rw [hev.fderiv.fderiv_eq, hg_aff.fderiv_fderiv_eq_zero x]
  rw [meanCurvatureTypeOp_eq_sum, h2]; simp

/-- Every globally affine height function solves `L_A u = 0` on `ℝⁿ`. -/
theorem IsAffineGraphFun.satisfiesMeanCurvatureTypePDE (hu : IsAffineGraphFun u) :
    SatisfiesMeanCurvatureTypePDE A u :=
  ⟨hu.contDiff, fun x ↦ by rw [meanCurvatureTypeOp_eq_sum, hu.fderiv_fderiv_eq_zero x]; simp⟩

/-- On open `Ω ⊆ ℝⁿ`, classical `C²(Ω)` solutions of `L_{g⁻¹} u = 0` coincide with `C²(Ω)`
graphs of identically vanishing scalar mean curvature `H_u = 0` on `Ω`. -/
theorem satisfiesMeanCurvatureTypePDEOn_invGraphMetricMatrix_iff (hΩ : IsOpen Ω) :
    SatisfiesMeanCurvatureTypePDEOn Ω (fun _ _ p ↦ invGraphMetricMatrix p) u ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, graphMeanCurvature u x = 0 := by
  rw [satisfiesMeanCurvatureTypePDEOn_iff]
  refine and_congr_right fun hu ↦ forall₂_congr fun x hx ↦ ?_
  rw [graphMeanCurvature_eq_nonDivergenceOp (hu.contDiffAt (hΩ.mem_nhds hx)),
    ← meanCurvatureTypeOp_apply (fun _ _ p ↦ invGraphMetricMatrix p) u x,
    mul_eq_zero, or_iff_right (inv_ne_zero (graphAreaElement_ne_zero u x))]

/-- Globally on `ℝⁿ`, classical `C²` solutions of `L_{g⁻¹} u = 0` coincide with entire `C²`
minimal graphs `H_u ≡ 0`. -/
theorem satisfiesMeanCurvatureTypePDE_invGraphMetricMatrix_iff :
    SatisfiesMeanCurvatureTypePDE (fun _ _ p ↦ invGraphMetricMatrix p) u ↔
      ContDiff ℝ 2 u ∧ ∀ x, graphMeanCurvature u x = 0 := by
  rw [satisfiesMeanCurvatureTypePDE_iff_on_univ,
    satisfiesMeanCurvatureTypePDEOn_invGraphMetricMatrix_iff isOpen_univ]
  simp [contDiffOn_univ]
end MultipliersAndAffine

/-- **Euclidean exclusion**: for `[NeZero n]` and every `C ∈ ℝ`, the constant identity matrix
`A₀ ≡ Iₙ` (Euclidean Laplacian) is not of `C`-mean-curvature type on `ℝⁿ`. -/
theorem not_isMeanCurvatureTypeCoeffs_one [NeZero n] (C : ℝ) :
    ¬ IsMeanCurvatureTypeCoeffs C
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n)) ↦
        (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro hA; have hC : 0 ≤ C := hA.nonneg
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let p : EuclideanSpace ℝ (Fin n) := √(C + 1) • e
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hp_sq : ‖p‖ ^ 2 = C + 1 := by
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  have hpe_sq : ⟪p, e⟫_ℝ ^ 2 = C + 1 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one,
      Real.sq_sqrt (by linarith)]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j * e i * e j) = 1 := by
    rw [sum_matrix_quad_eq_dotProduct, Matrix.one_mulVec, dotProduct]
    have : (∑ i : Fin n, e i * e i) = ‖e‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, he_norm, one_pow]
  have hform : invGraphMetricForm p e = (C + 2)⁻¹ := by
    rw [invGraphMetricForm_apply, he_norm, one_pow, hp_sq, hpe_sq]
    have hden : C + 2 ≠ 0 := by linarith
    field_simp [hden]; ring
  have hup := (hA.quadForm_bounds 0 0 p e).2; rw [hquad, hform] at hup
  have hden_pos : 0 < C + 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hup hden_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one] at hmul; linarith
end StructureAndPerturbations

/-! ### Part 3: Gauss-map intrinsic Dirichlet energy and (under standard Lean axioms)
  quasiregularity
inequality -/

section GaussMapEnergyAndQuasiregularity

/-- Intrinsic Gauss-map Dirichlet energy `|S_ν|_g² = tr((S_ν)²)` of `X_u` at `x ∈ ℝⁿ`, equal to
the squared Hilbert–Schmidt norm of the shape operator along `TauCeti.graphUpwardNormal u x`. -/
noncomputable def graphGaussMapEnergy {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
    (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) ^ 2)

/-- Unfolding identity for `TauCeti.graphGaussMapEnergy`. -/
theorem graphGaussMapEnergy_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : graphGaussMapEnergy u x =
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) ^ 2) := by rfl

/-- Every affine height function has identically vanishing Gauss-map Dirichlet energy. -/
theorem IsAffineGraphFun.graphGaussMapEnergy_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAffineGraphFun u)
    (x : EuclideanSpace ℝ (Fin n)) : graphGaussMapEnergy u x = 0 := by
  have hS : shapeOperator (graphImmersion u) x (graphUpwardNormal u x) = 0 := by
    ext v i
    rw [shapeOperator_graphImmersion_graphUpwardNormal (hu.contDiff (k := 2)).contDiffAt,
      hu.fderiv_fderiv_eq_zero x]; simp
  rw [graphGaussMapEnergy_def, hS]; simp

section TwoDimQuasiregularity

private theorem shapeOperator_fin_two_matrix_entry {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (i k : Fin 2) :
    (shapeOperator (graphImmersion u) x (graphUpwardNormal u x) (EuclideanSpace.single k 1)) i =
      (graphAreaElement u x)⁻¹ *
        ((invGraphMetricMatrix (∇ u x) * Matrix.of fun a b : Fin 2 ↦
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1)
            (EuclideanSpace.single b 1)) i k) := by
  rw [shapeOperator_graphImmersion_graphUpwardNormal hu, Matrix.mul_apply]
  dsimp only; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, (hu.isSymmSndFDerivAt (by simp)).eq]

private theorem graphGaussMapEnergy_eq_trace_mul_sq_fin_two {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    let G := invGraphMetricMatrix (∇ u x)
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    graphGaussMapEnergy u x =
      ((graphAreaElement u x) ^ 2)⁻¹ * ((G * H) * (G * H)).trace := by
  intro G H; set S := shapeOperator (graphImmersion u) x (graphUpwardNormal u x)
  rw [graphGaussMapEnergy_def, LinearMap.trace_eq_sum_inner (S ^ 2)
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  have hterm (i : Fin 2) :
      ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, (S ^ 2) (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ =
        ∑ k : Fin 2, (S (EuclideanSpace.single i 1)) k * (S (EuclideanSpace.single k 1)) i := by
    rw [EuclideanSpace.basisFun_apply, pow_two, mul_apply_eq_comp, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    have hdecomp : S (EuclideanSpace.single i 1) =
        ∑ k : Fin 2, (S (EuclideanSpace.single i 1)) k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp
  simp_rw [hterm, S, shapeOperator_fin_two_matrix_entry hu]
  rw [Matrix.trace, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

private theorem det_invGraphMetricMatrix_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    (invGraphMetricMatrix p).det = (1 + ‖p‖ ^ 2)⁻¹ := by
  have hden : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [Matrix.det_fin_two]
  simp only [invGraphMetricMatrix_apply, ↓reduceIte, Fin.zero_eq_one_iff,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  field_simp [hden]; rw [hnorm]; ring

private theorem exists_cholesky_invGraphMetric_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ L Linv : Matrix (Fin 2) (Fin 2) ℝ,
      L * Lᵀ = invGraphMetricMatrix p ∧ Linv * L = 1 ∧ L * Linv = 1 ∧
      L.det ^ 2 = (1 + ‖p‖ ^ 2)⁻¹ := by
  set G := invGraphMetricMatrix p
  have hden : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hg00 : 0 < G 0 0 := by
    have h1 : G 0 0 = (1 + p 1 ^ 2) / (1 + ‖p‖ ^ 2) := by
      simp only [G, invGraphMetricMatrix_apply, ↓reduceIte]
      field_simp [hden.ne']; rw [hnorm]; ring
    rw [h1]; positivity
  have hdetG : G.det = (1 + ‖p‖ ^ 2)⁻¹ := det_invGraphMetricMatrix_fin_two p
  have hdetG_pos : 0 < G.det := hdetG ▸ inv_pos.mpr hden
  set a := √(G 0 0); set b := G 0 1 / a; set c := √(G.det / G 0 0)
  have ha : 0 < a := Real.sqrt_pos.mpr hg00
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hdetG_pos hg00)
  have ha2 : a ^ 2 = G 0 0 := Real.sq_sqrt hg00.le
  have hc2 : c ^ 2 = G.det / G 0 0 := Real.sq_sqrt (div_pos hdetG_pos hg00).le
  have hGsymm : G 1 0 = G 0 1 := congrFun (congrFun (invGraphMetricMatrix_isSymm p).eq 0) 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => a | 0, 1 => 0 | 1, 0 => b | 1, 1 => c
  let Linv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => a⁻¹ | 0, 1 => 0 | 1, 0 => -b / (a * c) | 1, 1 => c⁻¹
  refine ⟨L, Linv, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one]
    · linear_combination ha2
    · dsimp only [b]; simp [mul_div_cancel₀ _ ha.ne']
    · rw [hGsymm]; dsimp only [b]; simp [div_mul_cancel₀ _ ha.ne']
    · have hdet_eq : G 0 0 * G 1 1 - G 0 1 ^ 2 = G.det := by
        rw [Matrix.det_fin_two, hGsymm]; ring
      dsimp only [b]; rw [← sq, ← sq, div_pow, ha2, hc2]
      field_simp [hg00.ne']; linear_combination -hdet_eq
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Linv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [ha.ne', hc.ne']; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Linv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [ha.ne', hc.ne']; ring
  · have hdetL : L.det = a * c := by
      simp [L, Matrix.det_fin_two]
    rw [hdetL, mul_pow, ha2, hc2, mul_div_cancel₀ _ hg00.ne', hdetG]

private theorem cholesky_energy_curv_fin_two {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hLLt : L * Lᵀ = invGraphMetricMatrix (∇ u x))
    (hdetL2 : L.det ^ 2 = (1 + ‖∇ u x‖ ^ 2)⁻¹) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let N := Lᵀ * H * L
    N 1 0 = N 0 1 ∧
      graphGaussMapEnergy u x =
        (1 + ‖∇ u x‖ ^ 2)⁻¹ * (N 0 0 ^ 2 + 2 * N 0 1 ^ 2 + N 1 1 ^ 2) ∧
      graphGaussCurvature2D u x =
        (1 + ‖∇ u x‖ ^ 2)⁻¹ * (N 0 0 * N 1 1 - N 0 1 ^ 2) := by
  intro H N
  have hHsymm : H.IsSymm := by
    ext i j; simp only [H, Matrix.transpose_apply, Matrix.of_apply]
    exact (hu.isSymmSndFDerivAt (by simp)).eq _ _
  have hN10 : N 1 0 = N 0 1 := congrFun (congrFun (show N.IsSymm by
    rw [Matrix.IsSymm]
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hHsymm.eq, Matrix.mul_assoc]).eq
    0) 1
  refine ⟨hN10, ?_, ?_⟩
  · have htr1 : ((invGraphMetricMatrix (∇ u x) * H) * (invGraphMetricMatrix (∇ u x) * H)).trace =
        (N * N).trace := by
      calc ((invGraphMetricMatrix (∇ u x) * H) * (invGraphMetricMatrix (∇ u x) * H)).trace
          = ((L * Lᵀ * H) * (L * Lᵀ * H)).trace := by rw [hLLt]
        _ = (L * ((Lᵀ * H * L) * (Lᵀ * H))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Lᵀ * H * L) * (Lᵀ * H) * L).trace := Matrix.trace_mul_comm L _
        _ = (N * N).trace := by simp only [N, Matrix.mul_assoc]
    rw [graphGaussMapEnergy_eq_trace_mul_sq_fin_two hu, sq_graphAreaElement, htr1, Matrix.trace,
      Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hN10]; ring
  · have hden : 1 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
    have hdetN : N 0 0 * N 1 1 - N 0 1 ^ 2 = (1 + ‖∇ u x‖ ^ 2)⁻¹ * H.det := by
      calc N 0 0 * N 1 1 - N 0 1 ^ 2 = N.det := by rw [Matrix.det_fin_two, hN10]; ring
        _ = Lᵀ.det * H.det * L.det := by simp only [N, Matrix.det_mul]
        _ = L.det ^ 2 * H.det := by rw [Matrix.det_transpose]; ring
        _ = (1 + ‖∇ u x‖ ^ 2)⁻¹ * H.det := by rw [hdetL2]
    rw [graphGaussCurvature2D_apply, hdetN]; field_simp [hden]; rfl

/-- Nonnegativity `0 ≤ graphGaussMapEnergy u x` at every `C²` point `x ∈ ℝ²`. -/
theorem graphGaussMapEnergy_nonneg_fin_two {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    0 ≤ graphGaussMapEnergy u x := by
  obtain ⟨L, _, hLLt, _, _, hdetL2⟩ := exists_cholesky_invGraphMetric_fin_two (∇ u x)
  rw [(cholesky_energy_curv_fin_two hu hLLt hdetL2).2.1]; positivity

/-- **Two-dimensional Gauss–Cayley–Hamilton identity**:
`|S_ν|_g² = H_u² - 2 K_u` at every `C²` point `x ∈ ℝ²`. -/
theorem graphGaussMapEnergy_eq_sq_meanCurvature_sub_two_mul_gaussCurvature
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    graphGaussMapEnergy u x = graphMeanCurvature u x ^ 2 - 2 * graphGaussCurvature2D u x := by
  set G := invGraphMetricMatrix (∇ u x)
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hden : 1 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
  have hH_tr : graphMeanCurvature u x = (graphAreaElement u x)⁻¹ * (G * H).trace := by
    rw [graphMeanCurvature_eq_sum hu, Matrix.trace]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [G, H, Matrix.of_apply]; rw [(hu.isSymmSndFDerivAt (by simp)).eq]
  have hCH : ((G * H) * (G * H)).trace = (G * H).trace ^ 2 - 2 * (G * H).det := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.det_fin_two,
      Fin.sum_univ_two]; ring
  rw [graphGaussMapEnergy_eq_trace_mul_sq_fin_two hu, hCH, hH_tr, mul_pow, inv_pow,
    sq_graphAreaElement, Matrix.det_mul, det_invGraphMetricMatrix_fin_two,
    graphGaussCurvature2D_apply]
  field_simp [hden]; ring

private theorem exists_unit_diag_fin_two (s t : ℝ) (hr : 0 < √(s ^ 2 + t ^ 2)) :
    ∃ c d : ℝ, c ^ 2 + d ^ 2 = 1 ∧ c ^ 2 - d ^ 2 = s / √(s ^ 2 + t ^ 2) ∧
      2 * c * d = t / √(s ^ 2 + t ^ 2) := by
  set r := √(s ^ 2 + t ^ 2); have hr2 : r ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hs : 0 ≤ s
  · have hrs : 0 < r + s := by linarith
    set D := √(2 * r * (r + s)); have hD2 : D ^ 2 = 2 * r * (r + s) := Real.sq_sqrt (by positivity)
    have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ⟨(r + s) / D, t / D, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hD2]; field_simp [hr.ne', hrs.ne']; linear_combination -hr2
    · rw [div_pow, div_pow, ← sub_div, hD2]; field_simp [hr.ne', hrs.ne']; linear_combination hr2
    · field_simp [hD_ne, hr.ne', hrs.ne']; rw [hD2]
  · have hrs : 0 < r - s := by linarith
    set D := √(2 * r * (r - s)); have hD2 : D ^ 2 = 2 * r * (r - s) := Real.sq_sqrt (by positivity)
    have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ⟨t / D, (r - s) / D, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hD2]; field_simp [hr.ne', hrs.ne']; linear_combination -hr2
    · rw [div_pow, div_pow, ← sub_div, hD2]; field_simp [hr.ne', hrs.ne']; linear_combination -hr2
    · field_simp [hD_ne, hr.ne', hrs.ne']; rw [hD2]; ring

private theorem quasiregularity_two_by_two {C b₀₀ b₀₁ b₁₁ n₀₀ n₀₁ n₁₁ : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ b₀₀ * x ^ 2 + 2 * b₀₁ * x * y + b₁₁ * y ^ 2 ∧
      b₀₀ * x ^ 2 + 2 * b₀₁ * x * y + b₁₁ * y ^ 2 ≤ (1 + C) * (x ^ 2 + y ^ 2))
    (htr : b₀₀ * n₀₀ + 2 * b₀₁ * n₀₁ + b₁₁ * n₁₁ = 0) :
    n₀₀ ^ 2 + 2 * n₀₁ ^ 2 + n₁₁ ^ 2 ≤ (1 + C + (1 + C)⁻¹) * -(n₀₀ * n₁₁ - n₀₁ ^ 2) := by
  have h1C : 0 < 1 + C := by linarith
  set s := (n₀₀ - n₁₁) / 2; set m := (n₀₀ + n₁₁) / 2; set r := √(s ^ 2 + n₀₁ ^ 2)
  have hr2 : r ^ 2 = s ^ 2 + n₀₁ ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · have hsn : s ^ 2 + n₀₁ ^ 2 = 0 := by rw [hr0] at hr2; linarith
    have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg n₀₁]
    have hn01 : n₀₁ = 0 := by nlinarith [sq_nonneg s, sq_nonneg n₀₁]
    have hb00 : 1 ≤ b₀₀ := by simpa using (hB 1 0).1
    have hb11 : 1 ≤ b₁₁ := by simpa using (hB 0 1).1
    have hn00_eq : n₀₀ = n₁₁ := by dsimp only [s] at hs0; linarith
    have hn00 : n₀₀ = 0 := by rw [hn01, ← hn00_eq] at htr; nlinarith
    have hn11 : n₁₁ = 0 := by linarith
    simp [hn00, hn01, hn11]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    obtain ⟨c, d, hcd1, hcd_sub, hcd_mul⟩ := exists_unit_diag_fin_two s n₀₁ hr_pos
    change c ^ 2 - d ^ 2 = s / r at hcd_sub; change 2 * c * d = n₀₁ / r at hcd_mul
    set β₁ := b₀₀ * c ^ 2 + 2 * b₀₁ * c * d + b₁₁ * d ^ 2
    set β₂ := b₀₀ * d ^ 2 - 2 * b₀₁ * c * d + b₁₁ * c ^ 2
    have hβ₁ := hB c d; rw [hcd1, mul_one] at hβ₁
    have hβ₂ := hB (-d) c
    rw [show b₀₀ * (-d) ^ 2 + 2 * b₀₁ * (-d) * c + b₁₁ * c ^ 2 = β₂ by ring,
      show (-d) ^ 2 + c ^ 2 = 1 by linear_combination hcd1, mul_one] at hβ₂
    set μ₁ := m + r; set μ₂ := m - r; set k := β₂ / β₁
    have hbal : β₁ * μ₁ + β₂ * μ₂ = 0 := by
      have h1 : β₁ + β₂ = b₀₀ + b₁₁ := by
        calc β₁ + β₂ = (b₀₀ + b₁₁) * (c ^ 2 + d ^ 2) := by ring
          _ = b₀₀ + b₁₁ := by rw [hcd1, mul_one]
      have h2 : (β₁ - β₂) * r = (b₀₀ - b₁₁) * s + 2 * b₀₁ * n₀₁ := by
        rw [show β₁ - β₂ = (b₀₀ - b₁₁) * (c ^ 2 - d ^ 2) + 2 * b₀₁ * (2 * c * d) by ring,
          hcd_sub, hcd_mul]; field_simp [hr_pos.ne']
      rw [show β₁ * μ₁ + β₂ * μ₂ = (β₁ + β₂) * m + (β₁ - β₂) * r by ring, h1, h2]
      dsimp only [m, s]; linarith
    rw [show n₀₀ ^ 2 + 2 * n₀₁ ^ 2 + n₁₁ ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 by linear_combination -2 * hr2,
      show n₀₀ * n₁₁ - n₀₁ ^ 2 = μ₁ * μ₂ by linear_combination hr2]
    have hβ₁_pos : 0 < β₁ := by linarith [hβ₁.1]
    have hk_hi : k ≤ 1 + C := (div_le_iff₀ hβ₁_pos).mpr (by nlinarith [hβ₁.1, hβ₂.2])
    have hk_lo : (1 + C)⁻¹ ≤ k := by
      rw [inv_le_iff_one_le_mul₀ h1C]; dsimp only [k]
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ₁_pos]; nlinarith [hβ₁.2, hβ₂.1]
    have hμ₁ : μ₁ = -k * μ₂ := by dsimp only [k]; field_simp [hβ₁_pos.ne']; linarith
    rw [hμ₁]
    have hfact : (1 + C + (1 + C)⁻¹) * -(-k * μ₂ * μ₂) - ((-k * μ₂) ^ 2 + μ₂ ^ 2) =
        ((1 + C - k) * (k - (1 + C)⁻¹)) * μ₂ ^ 2 := by field_simp [h1C.ne']; ring
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 + C - k by linarith)
      (show 0 ≤ k - (1 + C)⁻¹ by linarith)) (sq_nonneg μ₂)]

/-- **Under standard Lean axioms, two-dimensional quasiregularity inequality**: at any `C²` point
`x ∈ ℝ²` where
`A` is symmetric with `g⁻¹(∇u(x)) ≤ A ≤ (1 + C) g⁻¹(∇u(x))` and
`∑ i, ∑ j, A_{ij} ∂_i ∂_j u = 0`, `|S_ν|_g² ≤ (1 + C + (1 + C)⁻¹) (-K_u)`. -/
theorem graphGaussMapEnergy_le_of_meanCurvatureType {C : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hC : 0 ≤ C) (hAsymm : A.IsSymm)
    (hAbounds : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      invGraphMetricForm (∇ u x) ξ ≤ (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j) ≤
        (1 + C) * invGraphMetricForm (∇ u x) ξ)
    (hu : ContDiffAt ℝ 2 u x)
    (hpde : ∑ i : Fin 2, ∑ j : Fin 2,
      A i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0) :
    graphGaussMapEnergy u x ≤ (1 + C + (1 + C)⁻¹) * (-graphGaussCurvature2D u x) := by
  obtain ⟨L, Linv, hLLt, hLinvL, hLLinv, hdetL2⟩ :=
    exists_cholesky_invGraphMetric_fin_two (∇ u x)
  obtain ⟨hN10, hE, hK⟩ := cholesky_energy_curv_fin_two hu hLLt hdetL2
  set G := invGraphMetricMatrix (∇ u x)
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  set N := Lᵀ * H * L; set B := Linv * A * Linvᵀ
  have hB10 : B 1 0 = B 0 1 := congrFun (congrFun (show B.IsSymm by
    rw [Matrix.IsSymm]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hAsymm.eq, Matrix.mul_assoc]).eq
    0) 1
  have hBbounds (r s : ℝ) :
      r ^ 2 + s ^ 2 ≤ B 0 0 * r ^ 2 + 2 * B 0 1 * r * s + B 1 1 * s ^ 2 ∧
      B 0 0 * r ^ 2 + 2 * B 0 1 * r * s + B 1 1 * s ^ 2 ≤ (1 + C) * (r ^ 2 + s ^ 2) := by
    let η : Fin 2 → ℝ := ![r, s]; let ξv : Fin 2 → ℝ := Linvᵀ *ᵥ η
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ξv
    have hLξ : Lᵀ *ᵥ ξv = η := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLinvL, Matrix.transpose_one,
        Matrix.one_mulVec]
    have hquadG : invGraphMetricForm (∇ u x) ξ = r ^ 2 + s ^ 2 := by
      rw [← sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm, sum_matrix_quad_eq_dotProduct]
      change ξv ⬝ᵥ (G *ᵥ ξv) = _
      rw [← hLLt, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hLξ, dotProduct, Fin.sum_univ_two]; simp [η, sq]
    have hquadA : (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j) =
        B 0 0 * r ^ 2 + 2 * B 0 1 * r * s + B 1 1 * s ^ 2 := by
      have h1 : (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j) = η ⬝ᵥ (B *ᵥ η) := by
        calc (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j)
            = ξv ⬝ᵥ (A *ᵥ ξv) := sum_matrix_quad_eq_dotProduct A ξv
          _ = (η ᵥ* Linv) ⬝ᵥ (A *ᵥ ξv) := by
              change (Linvᵀ *ᵥ η) ⬝ᵥ (A *ᵥ ξv) = _; rw [Matrix.mulVec_transpose]
          _ = η ⬝ᵥ (Linv *ᵥ (A *ᵥ (Linvᵀ *ᵥ η))) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = η ⬝ᵥ (B *ᵥ η) := by simp only [B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, dotProduct, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hB10]; ring
    simpa only [hquadG, hquadA] using hAbounds ξ
  have htrBN : B 0 0 * N 0 0 + 2 * B 0 1 * N 0 1 + B 1 1 * N 1 1 = 0 := by
    have htr1 : (B * N).trace = (A * H).trace := by
      calc (B * N).trace
          = (Linv * A * (Linvᵀ * Lᵀ) * H * L).trace := by simp only [B, N, Matrix.mul_assoc]
        _ = (Linv * A * (L * Linv)ᵀ * H * L).trace := by rw [Matrix.transpose_mul]
        _ = (Linv * (A * H * L)).trace := by
            rw [hLLinv, Matrix.transpose_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (A * H * L * Linv).trace := Matrix.trace_mul_comm Linv _
        _ = (A * H * (L * Linv)).trace := by simp only [Matrix.mul_assoc]
        _ = (A * H).trace := by rw [hLLinv, Matrix.mul_one]
    have htrAH : (A * H).trace = 0 := by
      rw [Matrix.trace]
      have heq : (∑ i : Fin 2, (A * H).diag i) = ∑ i : Fin 2, ∑ j : Fin 2, A i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [H, Matrix.of_apply]; rw [(hu.isSymmSndFDerivAt (by simp)).eq]
      exact heq.trans hpde
    have htrBN_eq : (B * N).trace = B 0 0 * N 0 0 + 2 * B 0 1 * N 0 1 + B 1 1 * N 1 1 := by
      rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hB10, hN10]; ring
    linarith
  rw [hE, hK, ← mul_neg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (quasiregularity_two_by_two hC hBbounds htrBN) (by positivity)

/-- **Nonpositive Gaussian curvature of mean-curvature-type graphs**: under the same hypotheses
as `TauCeti.graphGaussMapEnergy_le_of_meanCurvatureType`, `graphGaussCurvature2D u x ≤ 0`. -/
theorem graphGaussCurvature2D_nonpos_of_meanCurvatureType {C : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hC : 0 ≤ C) (hAsymm : A.IsSymm)
    (hAbounds : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      invGraphMetricForm (∇ u x) ξ ≤ (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ i * ξ j) ≤
        (1 + C) * invGraphMetricForm (∇ u x) ξ)
    (hu : ContDiffAt ℝ 2 u x)
    (hpde : ∑ i : Fin 2, ∑ j : Fin 2,
      A i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0) :
    graphGaussCurvature2D u x ≤ 0 := by
  have hle := graphGaussMapEnergy_le_of_meanCurvatureType hC hAsymm hAbounds hu hpde
  have hpos : 0 < 1 + C + (1 + C)⁻¹ := by positivity
  linarith [nonneg_of_mul_nonneg_right ((graphGaussMapEnergy_nonneg_fin_two hu).trans hle) hpos]
end TwoDimQuasiregularity
end GaussMapEnergyAndQuasiregularity

/-! ### Part 4: Scale-fixed Bernstein property, base cases, and sharpness counterexamples -/

section ScaleFixedBernsteinAndCounterexamples

/-- The scale-fixed mean-curvature-type Bernstein property at ellipticity constant `C ∈ ℝ`:
every entire classical `C²(ℝ²)` solution of `L_A u = 0` for `C`-mean-curvature-type `A`
is globally affine. -/
def HasMeanCurvatureTypeBernsteinAt (C : ℝ) : Prop :=
  ∀ (A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ),
    IsMeanCurvatureTypeCoeffs C A → SatisfiesMeanCurvatureTypePDE A u → IsAffineGraphFun u

/-- Unfolding identity for `TauCeti.HasMeanCurvatureTypeBernsteinAt`. -/
theorem hasMeanCurvatureTypeBernsteinAt_def (C : ℝ) : HasMeanCurvatureTypeBernsteinAt C =
    (∀ (A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMeanCurvatureTypeCoeffs C A → SatisfiesMeanCurvatureTypePDE A u → IsAffineGraphFun u) :=
  by rfl

/-- Definitional equivalence for `TauCeti.HasMeanCurvatureTypeBernsteinAt`. -/
@[grind =] theorem hasMeanCurvatureTypeBernsteinAt_iff {C : ℝ} :
    HasMeanCurvatureTypeBernsteinAt C ↔
      ∀ (A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsMeanCurvatureTypeCoeffs C A → SatisfiesMeanCurvatureTypePDE A u → IsAffineGraphFun u :=
  by rfl

/-- Downward monotonicity of `TauCeti.HasMeanCurvatureTypeBernsteinAt` along `C₁ ≤ C₂`. -/
theorem HasMeanCurvatureTypeBernsteinAt.mono {C₁ C₂ : ℝ}
    (h₂ : HasMeanCurvatureTypeBernsteinAt C₂) (hC : C₁ ≤ C₂) :
    HasMeanCurvatureTypeBernsteinAt C₁ := fun A u hA hu ↦ h₂ A u (hA.mono_const hC) hu

/-- **Base case (under standard Lean axioms) (`C ≤ 0` on `ℝ²`)**: `HasMeanCurvatureTypeBernsteinAt
  C`
holds
unconditionally for every `C ≤ 0`, reducing at `C = 0` to Bernstein's classical minimal surface
theorem (`TauCeti.isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two`). -/
theorem hasMeanCurvatureTypeBernsteinAt_of_nonpos {C : ℝ} (hC : C ≤ 0) :
    HasMeanCurvatureTypeBernsteinAt C := by
  intro A u hA hu; have hC0 : C = 0 := le_antisymm hC hA.nonneg; subst hC0
  have hA_eq : A = fun _ _ p ↦ invGraphMetricMatrix p := by
    ext x z p i j; rw [isMeanCurvatureTypeCoeffs_zero_iff.mp hA x z p]
  rw [hA_eq, satisfiesMeanCurvatureTypePDE_invGraphMetricMatrix_iff] at hu
  exact isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two hu.1 hu.2

/-- **Base case (under standard Lean axioms) (`n = 1`, arbitrary `C`)**: every entire classical `C²`
solution of a
mean-curvature-type equation on `ℝ¹` is globally affine. -/
theorem isAffineGraphFun_of_meanCurvatureType_fin_one {C : ℝ}
    {A : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hA : IsMeanCurvatureTypeCoeffs C A)
    (hu : SatisfiesMeanCurvatureTypePDE A u) : IsAffineGraphFun u := by
  rw [isAffineGraphFun_iff_fderiv_fderiv_eq_zero hu.contDiff]; intro x
  have h00 :
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := by
    have hpde := hu.op_eq_zero x
    rw [meanCurvatureTypeOp_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one] at hpde
    have hApos : 0 < A x (u x) (∇ u x) 0 0 := by
      let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      have hlo := (hA.quadForm_bounds x (u x) (∇ u x) e₀).1
      rw [Fin.sum_univ_one, Fin.sum_univ_one, show e₀ 0 = 1 by simp [e₀], mul_one, mul_one] at hlo
      linarith [lt_of_lt_of_le (div_pos (by simp [e₀]) (by positivity))
        (invGraphMetricForm_bounds (∇ u x) e₀).1]
    exact (mul_eq_zero.mp hpde).resolve_left hApos.ne'
  have hdecomp (v : EuclideanSpace ℝ (Fin 1)) :
      v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by ext i; fin_cases i; simp
  ext v w; rw [hdecomp v, hdecomp w]; simp [h00]

/-- **Base case (under standard Lean axioms) (entire translation surfaces)**: every entire `C²`
separable translation
solution of `L_{g⁻¹} u = 0` on `ℝ²` is globally affine. -/
theorem isAffineGraphFun_translationGraphFun_of_minimalSurfacePDE {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpde : SatisfiesMeanCurvatureTypePDE (fun _ _ p ↦ invGraphMetricMatrix p)
      (translationGraphFun f g)) : IsAffineGraphFun (translationGraphFun f g) :=
  (graphMeanCurvature_translationGraphFun_eq_zero_iff_isAffineGraphFun hf hg).mp
    (satisfiesMeanCurvatureTypePDE_invGraphMetricMatrix_iff.mp hpde).2

/-- Scherk's minimal surface solves `L_{g⁻¹} u = 0` classically on `TauCeti.scherkSquare`. -/
theorem satisfiesMeanCurvatureTypePDEOn_scherkSquare :
    SatisfiesMeanCurvatureTypePDEOn scherkSquare (fun _ _ p ↦ invGraphMetricMatrix p)
      scherkSurfaceFun :=
  (satisfiesMeanCurvatureTypePDEOn_invGraphMetricMatrix_iff isOpen_scherkSquare).mpr
    ⟨contDiffOn_scherkSurfaceFun.of_le (by simp),
      fun _ hx ↦ graphMeanCurvature_scherkSurfaceFun_eq_zero hx⟩

/-- **Sharpness counterexample (bounded domain)**: on the open bounded nonempty square
`TauCeti.scherkSquare`, `L_{g⁻¹} u = 0` admits a non-affine classical `C²` solution. -/
theorem exists_open_isBounded_satisfiesMeanCurvatureTypePDEOn_not_affine :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      IsMeanCurvatureTypeCoeffsOn Ω 0 (fun _ _ p ↦ invGraphMetricMatrix p) ∧
      SatisfiesMeanCurvatureTypePDEOn Ω (fun _ _ p ↦ invGraphMetricMatrix p) u ∧
      ¬ IsAffineGraphFunOn Ω u :=
  ⟨scherkSquare, scherkSurfaceFun, isOpen_scherkSquare, isBounded_scherkSquare,
    nonempty_scherkSquare,
    isMeanCurvatureTypeCoeffs_invGraphMetricMatrix.isMeanCurvatureTypeCoeffsOn scherkSquare,
    satisfiesMeanCurvatureTypePDEOn_scherkSquare, not_isAffineGraphFunOn_scherkSquare⟩

/-- The harmonic saddle `u_sad(x) = x₀² - x₁²` on `ℝ²`. -/
def harmonicSaddle2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 - x 1 ^ 2

/-- Unfolding identity for `TauCeti.harmonicSaddle2D`. -/
theorem harmonicSaddle2D_def : harmonicSaddle2D = fun x ↦ x 0 ^ 2 - x 1 ^ 2 := by rfl

/-- Pointwise evaluation formula for `TauCeti.harmonicSaddle2D`. -/
@[simp, grind =] theorem harmonicSaddle2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicSaddle2D x = x 0 ^ 2 - x 1 ^ 2 := by rfl

private theorem harmonicSaddle2D_eq_translationGraphFun :
    harmonicSaddle2D = translationGraphFun (fun t ↦ t ^ 2) (fun s ↦ -(s ^ 2)) := by
  ext x; simp [sub_eq_add_neg]

/-- Smoothness `u_sad ∈ C^k(ℝ²)` of `TauCeti.harmonicSaddle2D` for every order `k`. -/
theorem contDiff_harmonicSaddle2D {k : WithTop ℕ∞} : ContDiff ℝ k harmonicSaddle2D := by
  rw [harmonicSaddle2D_eq_translationGraphFun]
  exact (contDiff_id.pow 2).translationGraphFun (contDiff_id.pow 2).neg

/-- `TauCeti.harmonicSaddle2D` is an entire classical `C²` solution of `L_{I₂} u = 0` on `ℝ²`. -/
theorem satisfiesMeanCurvatureTypePDE_one_harmonicSaddle2D :
    SatisfiesMeanCurvatureTypePDE
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ))
      harmonicSaddle2D := by
  refine ⟨contDiff_harmonicSaddle2D, fun x ↦ ?_⟩
  rw [meanCurvatureTypeOp_eq_sum, harmonicSaddle2D_eq_translationGraphFun]
  have hf : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) (x 0) := (contDiff_id.pow 2).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun s : ℝ ↦ -(s ^ 2)) (x 1) := (contDiff_id.pow 2).neg.contDiffAt
  have hddf : deriv (deriv fun t : ℝ ↦ t ^ 2) (x 0) = 2 := by
    rw [show deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t from funext fun t ↦ by simp]; simp
  have hddg : deriv (deriv fun s : ℝ ↦ -(s ^ 2)) (x 1) = -2 := by
    rw [show deriv (fun s : ℝ ↦ -(s ^ 2)) = fun s : ℝ ↦ -2 * s from funext fun s ↦ by simp]; simp
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    fderiv_fderiv_translationGraphFun_zero_zero hf hg,
    fderiv_fderiv_translationGraphFun_one_one hf hg, hddf, hddg]; simp

/-- `TauCeti.harmonicSaddle2D` is not globally affine on `ℝ²`. -/
theorem not_isAffineGraphFun_harmonicSaddle2D : ¬ IsAffineGraphFun harmonicSaddle2D := by
  rw [isAffineGraphFun_iff]; rintro ⟨a, c, h⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have h0 : (0 : ℝ) = a := by simpa using h 0
  have hpos : (1 : ℝ) = a + ⟪c, e₀⟫_ℝ := by simpa [e₀] using h e₀
  have hneg : (1 : ℝ) = a - ⟪c, e₀⟫_ℝ := by
    simpa [e₀, inner_neg_right, sub_eq_add_neg] using h (-e₀)
  linarith

/-- **Sharpness counterexample (isotropic uniform ellipticity)**: `A₀ ≡ I₂` is everywhere
positive-definite with isotropic quadratic form `‖ξ‖²`, fails `IsMeanCurvatureTypeCoeffs C A₀`
for all `C ∈ ℝ`, and admits the non-affine entire solution `TauCeti.harmonicSaddle2D`. -/
theorem exists_uniformlyElliptic_entire_solution_not_isAffineGraphFun :
    ∃ (A₀ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x z p, (A₀ x z p).PosDef) ∧
      (∀ x z p (ξ : EuclideanSpace ℝ (Fin 2)),
        (∑ i : Fin 2, ∑ j : Fin 2, A₀ x z p i j * ξ i * ξ j) = ‖ξ‖ ^ 2) ∧
      (∀ C : ℝ, ¬ IsMeanCurvatureTypeCoeffs C A₀) ∧
      SatisfiesMeanCurvatureTypePDE A₀ u ∧ ¬ IsAffineGraphFun u := by
  have h1_posDef : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
    rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]; simp only [star_trivial]
    by_contra hle; push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨fun _ _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), harmonicSaddle2D,
    fun _ _ _ ↦ h1_posDef, fun _ _ _ ξ ↦ ?_, not_isMeanCurvatureTypeCoeffs_one,
    satisfiesMeanCurvatureTypePDE_one_harmonicSaddle2D, not_isAffineGraphFun_harmonicSaddle2D⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp [sq]

/-- Non-vacuity witness for `TauCeti.IsAffineGraphFunOn` on `TauCeti.scherkSquare` with two
distinct interior values. -/
theorem exists_isAffineGraphFunOn_fin_two :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      x ∈ scherkSquare ∧ y ∈ scherkSquare ∧ u x ≠ u y ∧
      IsAffineGraphFunOn scherkSquare u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let p : EuclideanSpace ℝ (Fin 2) := (Real.pi / 4) • e₀
  have hpi4 : Real.pi / 4 ∈ scherkInterval :=
    mem_scherkInterval_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hp_mem : p ∈ scherkSquare := mem_scherkSquare_iff.mpr
    ⟨by simpa [p, e₀] using hpi4, by simpa [p, e₀] using zero_mem_scherkInterval⟩
  refine ⟨fun z ↦ ⟪e₀, z⟫_ℝ, 0, p, zero_mem_scherkSquare, hp_mem, ?_,
    isAffineGraphFunOn_iff.mpr ⟨0, e₀, fun z _ ↦ by simp⟩⟩
  simp only [inner_zero_right, p, real_inner_smul_right, ne_eq]
  rw [show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], mul_one]; linarith [Real.pi_pos]

/-- Non-tautology witness for `TauCeti.IsAffineGraphFunOn` on `TauCeti.scherkSquare`. -/
theorem exists_not_isAffineGraphFunOn_fin_two :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 2 u scherkSquare ∧ ¬ IsAffineGraphFunOn scherkSquare u :=
  ⟨scherkSurfaceFun, contDiffOn_scherkSurfaceFun.of_le (by simp),
    not_isAffineGraphFunOn_scherkSquare⟩

/-- Non-vacuity witness for strictly positive `C > 0` mean-curvature-type coefficients distinct
from `invGraphMetricMatrix`, constructed via `TauCeti.invGraphMetricRankOnePerturb`. -/
theorem exists_isMeanCurvatureTypeCoeffs_strict_pos :
    ∃ (C : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ),
      0 < C ∧ IsMeanCurvatureTypeCoeffs C A ∧ ∃ x z p, A x z p ≠ invGraphMetricMatrix p := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ p ↦ invGraphMetricRankOnePerturb p (1 / (1 + ‖p‖ ^ 2)) e₀
  refine ⟨1, A, zero_lt_one, ?_, 0, 0, 0, ?_⟩
  · refine isMeanCurvatureTypeCoeffs_invGraphMetricRankOnePerturb (fun _ _ _ ↦ by positivity)
      fun _ _ p ↦ ?_
    have hden : 0 < 1 + ‖p‖ ^ 2 := by positivity
    rw [show ‖e₀‖ ^ 2 = 1 by simp [e₀],
      show ⟪p, e₀⟫_ℝ = p 0 by simp [e₀, EuclideanSpace.inner_single_right],
      one_div_mul_eq_div, div_le_one hden, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_nonneg (p 1)]
  · intro heq; have h00 := congrFun (congrFun heq 0) 0; simp [A, e₀] at h00

/-- Non-tautology witness for `TauCeti.IsMeanCurvatureTypeCoeffsOn`: on `Set.univ ⊆ ℝ²`, the
constant identity coefficient matrix `A₀ ≡ I₂` fails `IsMeanCurvatureTypeCoeffsOn Set.univ C` for
every `C : ℝ`. -/
theorem not_isMeanCurvatureTypeCoeffsOn_one :
    ∀ C : ℝ, ¬ IsMeanCurvatureTypeCoeffsOn Set.univ C
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  fun C ↦ not_isMeanCurvatureTypeCoeffs_one C

/-- Non-tautology witness for `TauCeti.SatisfiesMeanCurvatureTypePDEOn`: the paraboloid
`x ↦ x 0 ^ 2 + x 1 ^ 2` fails `L_{I₂} u = 0` on `Set.univ ⊆ ℝ²` since `Δ u(0) = 4 ≠ 0`. -/
theorem not_satisfiesMeanCurvatureTypePDEOn_one_sumSq :
    ¬ SatisfiesMeanCurvatureTypePDEOn Set.univ
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) := by
  intro hu
  have hpde := hu.op_eq_zero (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) =
      translationGraphFun (fun t ↦ t ^ 2) (fun s ↦ s ^ 2) := by ext x; simp
  rw [meanCurvatureTypeOp_eq_sum, hfun] at hpde
  have hf : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) ((0 : EuclideanSpace ℝ (Fin 2)) 0) :=
    (contDiff_id.pow 2).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) ((0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (contDiff_id.pow 2).contDiffAt
  have hdd (t : ℝ) : deriv (deriv fun s : ℝ ↦ s ^ 2) t = 2 := by
    rw [show deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s from funext fun s ↦ by simp]; simp
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    fderiv_fderiv_translationGraphFun_zero_zero hf hg,
    fderiv_fderiv_translationGraphFun_one_one hf hg, hdd, hdd] at hpde
  norm_num at hpde

/-- Non-tautology witness for `TauCeti.SatisfiesMeanCurvatureTypePDE`: the paraboloid
`x ↦ x 0 ^ 2 + x 1 ^ 2` fails `L_{I₂} u = 0` on `ℝ²`. -/
theorem not_satisfiesMeanCurvatureTypePDE_one_sumSq :
    ¬ SatisfiesMeanCurvatureTypePDE
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) :=
  fun hu ↦ not_satisfiesMeanCurvatureTypePDEOn_one_sumSq (hu.satisfiesMeanCurvatureTypePDEOn _)
end ScaleFixedBernsteinAndCounterexamples

end TauCeti
