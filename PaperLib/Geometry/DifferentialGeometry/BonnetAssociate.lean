module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Conformal Harmonic Surfaces and the Bonnet Associate Family

Extrinsic differential geometry of conformal and harmonic parametrized surfaces
$\sigma : \mathbb{R}^2 \to \mathbb{R}^3$, Cauchy--Riemann conjugate pairs, the one-parameter
Bonnet associate family, and the Bonnet boundary dictionary between straight line segments and
orthogonal planar free boundaries:

1. **Conformal, harmonic, and conjugate parametric surfaces**:
   `ParametricSurface.IsConformalAt`, `ParametricSurface.IsHarmonicAt`,
   `ParametricSurface.IsConjugatePairAt`, and `ParametricSurface.bonnetFamily` with `_def`,
   `@[simp]`, and first- and second-derivative APIs.
2. **Bonnet associate invariants and minimality**:
   `isConformalAt_bonnetFamily`, `firstFundForm_bonnetFamily`, `normalCross_bonnetFamily`,
   `unitNormal_bonnetFamily`, `isMinimalAt_of_isConformalAt_isHarmonicAt`,
   `isMinimalAt_bonnetFamily`, and `gaussCurvature_bonnetFamily`.
3. **The Bonnet boundary dictionary**:
   `norm_fderiv_conjugate`, `inner_fderiv_conjugate`,
   `inner_fderiv_eq_zero_and_inner_unitNormal_eq_zero_of_fderiv_eq_smul`, and
   `bonnet_boundary_planar_free_boundary`.
4. **Canonical `ℝ² → ℝ³` witnesses**:
   Enneper's minimal surface `enneperSurface` and its polynomial harmonic conjugate
   `enneperConjugate`, plus separating rotational-paraboloid, stretched-plane, and
   self-conjugacy counterexamples.

## Main declarations

- `ParametricSurface.IsConformalAt`, `ParametricSurface.IsHarmonicAt`,
  `ParametricSurface.IsConjugatePairAt`, `ParametricSurface.bonnetFamily`,
  `ParametricSurface.bonnetFamily_zero`, `ParametricSurface.bonnetFamily_pi_div_two`,
  `ParametricSurface.bonnetFamily_neg_pi_div_two`, `ParametricSurface.paramTangent_bonnetFamily`,
  `ParametricSurface.paramSecondDeriv_bonnetFamily`.
- `ParametricSurface.isConformalAt_bonnetFamily`, `ParametricSurface.firstFundForm_bonnetFamily`,
  `ParametricSurface.normalCross_bonnetFamily`, `ParametricSurface.unitNormal_bonnetFamily`,
  `ParametricSurface.isMinimalAt_of_isConformalAt_isHarmonicAt`,
  `ParametricSurface.isMinimalAt_bonnetFamily`, `ParametricSurface.gaussCurvature_bonnetFamily`.
- `ParametricSurface.norm_fderiv_conjugate`, `ParametricSurface.inner_fderiv_conjugate`,
  `ParametricSurface.inner_fderiv_eq_zero_and_inner_unitNormal_eq_zero_of_fderiv_eq_smul`,
  `ParametricSurface.bonnet_boundary_planar_free_boundary`.
- `ParametricSurface.enneperSurface`, `ParametricSurface.enneperConjugate`,
  `ParametricSurface.isMinimalAt_bonnetFamily_enneper_zero`,
  `ParametricSurface.gaussCurvature_bonnetFamily_enneper_zero`,
  `ParametricSurface.isConformalAt_paraboloid_zero`,
  `ParametricSurface.not_isHarmonicAt_paraboloid_zero`,
  `ParametricSurface.not_isMinimalAt_paraboloid_zero`.
-/

@[expose] public section

open Function Matrix WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Conformal, harmonic, and conjugate parametric surfaces -/

section CoreDefs

/-- A parametric surface `σ : ℝ² → ℝ³` is **conformal** (isothermal) at `p` if its coordinate
tangent vectors have equal length and are orthogonal. -/
def IsConformalAt (σ : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ⟪paramTangent σ p 0, paramTangent σ p 0⟫ = ⟪paramTangent σ p 1, paramTangent σ p 1⟫ ∧
    ⟪paramTangent σ p 0, paramTangent σ p 1⟫ = 0

/-- Unfolding equivalence for `ParametricSurface.IsConformalAt`. -/
@[simp, grind =]
theorem isConformalAt_iff {σ : ℝ² → ℝ³} {p : ℝ²} :
    IsConformalAt σ p ↔
      ⟪paramTangent σ p 0, paramTangent σ p 0⟫ = ⟪paramTangent σ p 1, paramTangent σ p 1⟫ ∧
        ⟪paramTangent σ p 0, paramTangent σ p 1⟫ = 0 := Iff.rfl

/-- At a conformal point, the two coordinate tangent vectors have equal Euclidean norm. -/
theorem IsConformalAt.norm_paramTangent_eq {σ : ℝ² → ℝ³} {p : ℝ²} (h : IsConformalAt σ p) :
    ‖paramTangent σ p 0‖ = ‖paramTangent σ p 1‖ := by
  have hsq : ‖paramTangent σ p 0‖ ^ 2 = ‖paramTangent σ p 1‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using h.1
  nlinarith [norm_nonneg (paramTangent σ p 0), norm_nonneg (paramTangent σ p 1)]

/-- At a conformal point, `⟪∂₁σ(p), ∂₀σ(p)⟫ = 0`. -/
theorem IsConformalAt.inner_paramTangent_one_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : IsConformalAt σ p) :
    ⟪paramTangent σ p 1, paramTangent σ p 0⟫ = 0 := by
  rw [real_inner_comm, h.2]

/-- At a conformal point, `firstFundForm σ p = ⟪∂₀σ(p), ∂₀σ(p)⟫ • 1`. -/
theorem IsConformalAt.firstFundForm_eq_smul_one {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : IsConformalAt σ p) :
    firstFundForm σ p =
      ⟪paramTangent σ p 0, paramTangent σ p 0⟫ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [firstFundForm_apply]
  · simp [firstFundForm_apply, h.2]
  · simp [firstFundForm_apply, h.inner_paramTangent_one_zero]
  · simpa [firstFundForm_apply] using h.1.symm

/-- At a conformal point, `det (firstFundForm σ p) = ⟪∂₀σ(p), ∂₀σ(p)⟫ ^ 2`. -/
theorem IsConformalAt.firstFundForm_det {σ : ℝ² → ℝ³} {p : ℝ²} (h : IsConformalAt σ p) :
    (firstFundForm σ p).det = ⟪paramTangent σ p 0, paramTangent σ p 0⟫ ^ 2 := by
  rw [h.firstFundForm_eq_smul_one, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- At a conformal point, `‖normalCross σ p‖ = ⟪∂₀σ(p), ∂₀σ(p)⟫`. -/
theorem IsConformalAt.norm_normalCross {σ : ℝ² → ℝ³} {p : ℝ²} (h : IsConformalAt σ p) :
    ‖normalCross σ p‖ = ⟪paramTangent σ p 0, paramTangent σ p 0⟫ := by
  rw [norm_normalCross_eq_sqrt_det, h.firstFundForm_det, Real.sqrt_sq real_inner_self_nonneg]

/-- At a conformal point, `normalCross σ p ≠ 0` if and only if `paramTangent σ p 0 ≠ 0`. -/
theorem IsConformalAt.normalCross_ne_zero_iff {σ : ℝ² → ℝ³} {p : ℝ²} (h : IsConformalAt σ p) :
    normalCross σ p ≠ 0 ↔ paramTangent σ p 0 ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_normalCross, real_inner_self_eq_norm_sq, ne_eq, sq_eq_zero_iff,
    norm_eq_zero]

/-- At a conformal point, the differential scales inner products by `⟪∂₀σ(p), ∂₀σ(p)⟫`. -/
theorem IsConformalAt.inner_fderiv {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : IsConformalAt σ p) (v w : ℝ²) :
    ⟪fderiv ℝ σ p v, fderiv ℝ σ p w⟫ =
      ⟪paramTangent σ p 0, paramTangent σ p 0⟫ * ⟪v, w⟫ := by
  have hvw : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
  rw [fderiv_apply_fin_two, fderiv_apply_fin_two, hvw]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h.2, h.inner_paramTangent_one_zero, ← h.1]
  ring

/-- At a conformal point, the differential scales norms by `‖∂₀σ(p)‖`. -/
theorem IsConformalAt.norm_fderiv {σ : ℝ² → ℝ³} {p : ℝ²} (h : IsConformalAt σ p) (v : ℝ²) :
    ‖fderiv ℝ σ p v‖ = ‖paramTangent σ p 0‖ * ‖v‖ := by
  have hsq : ‖fderiv ℝ σ p v‖ ^ 2 = (‖paramTangent σ p 0‖ * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h.inner_fderiv, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]; ring
  nlinarith [norm_nonneg (fderiv ℝ σ p v),
    mul_nonneg (norm_nonneg (paramTangent σ p 0)) (norm_nonneg v)]

/-- A parametric surface `σ : ℝ² → ℝ³` is **harmonic** at `p` if `∂₀∂₀σ(p) + ∂₁∂₁σ(p) = 0`. -/
def IsHarmonicAt (σ : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  paramSecondDeriv σ p 0 0 + paramSecondDeriv σ p 1 1 = 0

/-- Unfolding equivalence for `ParametricSurface.IsHarmonicAt`. -/
@[simp, grind =]
theorem isHarmonicAt_iff {σ : ℝ² → ℝ³} {p : ℝ²} :
    IsHarmonicAt σ p ↔ paramSecondDeriv σ p 0 0 + paramSecondDeriv σ p 1 1 = 0 := Iff.rfl

/-- At a harmonic point, the trace of the second fundamental form matrix vanishes. -/
theorem IsHarmonicAt.secondFundFormMat_trace_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : IsHarmonicAt σ p) :
    (secondFundFormMat σ p).trace = 0 := by
  rw [Matrix.trace_fin_two, secondFundFormMat_apply, secondFundFormMat_apply, ← inner_add_left,
    h, inner_zero_left]

/-- Two parametric surfaces `X, Y : ℝ² → ℝ³` form a **Cauchy--Riemann conjugate pair** at `p`
if `∂₀Y(p) = -∂₁X(p)` and `∂₁Y(p) = ∂₀X(p)` (preserving `∂₀Y × ∂₁Y = ∂₀X × ∂₁X`). -/
def IsConjugatePairAt (X Y : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  paramTangent Y p 0 = -paramTangent X p 1 ∧ paramTangent Y p 1 = paramTangent X p 0

/-- Unfolding equivalence for `ParametricSurface.IsConjugatePairAt`. -/
@[simp, grind =]
theorem isConjugatePairAt_iff {X Y : ℝ² → ℝ³} {p : ℝ²} :
    IsConjugatePairAt X Y p ↔
      paramTangent Y p 0 = -paramTangent X p 1 ∧
        paramTangent Y p 1 = paramTangent X p 0 := Iff.rfl

/-- A Cauchy--Riemann conjugate pair shares the same oriented cross-product normal. -/
theorem IsConjugatePairAt.normalCross_eq {X Y : ℝ² → ℝ³} {p : ℝ²}
    (h : IsConjugatePairAt X Y p) :
    normalCross Y p = normalCross X p := by
  rw [normalCross_def, normalCross_def, h.1, h.2]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- A Cauchy--Riemann conjugate pair shares the same unit normal vector. -/
theorem IsConjugatePairAt.unitNormal_eq {X Y : ℝ² → ℝ³} {p : ℝ²}
    (h : IsConjugatePairAt X Y p) :
    unitNormal Y p = unitNormal X p := by
  simp only [unitNormal_def, h.normalCross_eq]

/-- If `X` is conformal at `p` and `(X, Y)` is a conjugate pair at `p`, then `Y` is conformal
at `p`. -/
theorem IsConjugatePairAt.isConformalAt_right {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p) :
    IsConformalAt Y p := by
  rw [isConformalAt_iff, hconj.1, hconj.2, inner_neg_left, inner_neg_right, neg_neg,
    inner_neg_left, hconf.inner_paramTangent_one_zero, neg_zero]
  exact ⟨hconf.1.symm, rfl⟩

/-- If `X` is conformal at `p` and `(X, Y)` is a conjugate pair at `p`, then `X` and `Y` induce
the same first fundamental form at `p`. -/
theorem IsConjugatePairAt.firstFundForm_eq {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p) :
    firstFundForm Y p = firstFundForm X p := by
  rw [(hconj.isConformalAt_right hconf).firstFundForm_eq_smul_one,
    hconf.firstFundForm_eq_smul_one, hconj.1, inner_neg_left, inner_neg_right, neg_neg,
    ← hconf.1]

/-- The **Bonnet associate family** `X_θ(p) = cos θ · X(p) + sin θ · Y(p)`. -/
def bonnetFamily (X Y : ℝ² → ℝ³) (θ : ℝ) (p : ℝ²) : ℝ³ :=
  Real.cos θ • X p + Real.sin θ • Y p

/-- Defining formula for `ParametricSurface.bonnetFamily`. -/
theorem bonnetFamily_def (X Y : ℝ² → ℝ³) (θ : ℝ) (p : ℝ²) :
    bonnetFamily X Y θ p = Real.cos θ • X p + Real.sin θ • Y p := rfl

@[simp, grind =]
theorem bonnetFamily_zero (X Y : ℝ² → ℝ³) (p : ℝ²) : bonnetFamily X Y 0 p = X p := by
  simp [bonnetFamily_def]

@[simp, grind =]
theorem bonnetFamily_pi_div_two (X Y : ℝ² → ℝ³) (p : ℝ²) :
    bonnetFamily X Y (Real.pi / 2) p = Y p := by
  simp [bonnetFamily_def]

@[simp, grind =]
theorem bonnetFamily_neg_pi_div_two (X Y : ℝ² → ℝ³) (p : ℝ²) :
    bonnetFamily X Y (-(Real.pi / 2)) p = -Y p := by
  simp [bonnetFamily_def]

theorem bonnetFamily_pi (X Y : ℝ² → ℝ³) (p : ℝ²) : bonnetFamily X Y Real.pi p = -X p := by
  simp [bonnetFamily_def]

/-- Differentiability of `bonnetFamily X Y θ` at `p`. -/
theorem differentiableAt_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    DifferentiableAt ℝ (bonnetFamily X Y θ) p :=
  (hX.const_smul (Real.cos θ)).add (hY.const_smul (Real.sin θ))

/-- `C^n` regularity of `bonnetFamily X Y θ` at `p`. -/
theorem contDiffAt_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} {n : WithTop ℕ∞} (θ : ℝ)
    (hX : ContDiffAt ℝ n X p) (hY : ContDiffAt ℝ n Y p) :
    ContDiffAt ℝ n (bonnetFamily X Y θ) p :=
  (hX.const_smul (Real.cos θ)).add (hY.const_smul (Real.sin θ))

/-- Fréchet derivative of the Bonnet associate family. -/
theorem fderiv_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    fderiv ℝ (bonnetFamily X Y θ) p =
      Real.cos θ • fderiv ℝ X p + Real.sin θ • fderiv ℝ Y p :=
  ((hX.hasFDerivAt.const_smul (Real.cos θ)).add (hY.hasFDerivAt.const_smul (Real.sin θ))).fderiv

/-- Coordinate tangent vectors of the Bonnet associate family. -/
theorem paramTangent_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (i : Fin 2) :
    paramTangent (bonnetFamily X Y θ) p i =
      Real.cos θ • paramTangent X p i + Real.sin θ • paramTangent Y p i := by
  rw [paramTangent_def, fderiv_bonnetFamily θ hX hY]; rfl

/-- Second coordinate partial derivatives of the Bonnet associate family at a `C²` point. -/
theorem paramSecondDeriv_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p) (i j : Fin 2) :
    paramSecondDeriv (bonnetFamily X Y θ) p i j =
      Real.cos θ • paramSecondDeriv X p i j + Real.sin θ • paramSecondDeriv Y p i j := by
  have hev : (fun q ↦ paramTangent (bonnetFamily X Y θ) q j) =ᶠ[𝓝 p]
      fun q ↦ Real.cos θ • paramTangent X q j + Real.sin θ • paramTangent Y q j := by
    filter_upwards [hX.eventually (by simp), hY.eventually (by simp)] with q hXq hYq
    exact paramTangent_bonnetFamily θ (hXq.differentiableAt (by simp))
      (hYq.differentiableAt (by simp)) j
  have hdX : DifferentiableAt ℝ (fun q ↦ paramTangent X q j) p :=
    (hX.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt
  have hdY : DifferentiableAt ℝ (fun q ↦ paramTangent Y q j) p :=
    (hY.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt
  have hd : HasFDerivAt
      (fun q ↦ Real.cos θ • paramTangent X q j + Real.sin θ • paramTangent Y q j)
      (Real.cos θ • fderiv ℝ (fun q ↦ paramTangent X q j) p +
        Real.sin θ • fderiv ℝ (fun q ↦ paramTangent Y q j) p) p :=
    ((hasFDerivAt_const (Real.cos θ) p).smul hdX.hasFDerivAt).fun_add
      ((hasFDerivAt_const (Real.sin θ) p).smul hdY.hasFDerivAt) |>.congr_fderiv (by simp)
  rw [paramSecondDeriv_def, hev.fderiv_eq, hd.fderiv]; rfl

end CoreDefs

/-! ### Isometry, Gauss map, curvature, and minimality of the Bonnet associate family -/

section BonnetFamily

/-- Every member of the Bonnet associate family of a conformal conjugate pair is conformal. -/
theorem isConformalAt_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    IsConformalAt (bonnetFamily X Y θ) p := by
  rw [isConformalAt_iff, paramTangent_bonnetFamily θ hX hY 0, paramTangent_bonnetFamily θ hX hY 1,
    hconj.1, hconj.2]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hconf.2, hconf.inner_paramTangent_one_zero,
    ← hconf.1]
  constructor <;> ring

/-- **Bonnet isometry theorem.** Every member of the Bonnet associate family of a conformal
conjugate pair has the same first fundamental form as `X`. -/
theorem firstFundForm_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    firstFundForm (bonnetFamily X Y θ) p = firstFundForm X p := by
  rw [(isConformalAt_bonnetFamily θ hconf hconj hX hY).firstFundForm_eq_smul_one,
    hconf.firstFundForm_eq_smul_one, paramTangent_bonnetFamily θ hX hY 0, hconj.1]
  congr 1
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hconf.2, hconf.inner_paramTangent_one_zero,
    ← hconf.1]
  linear_combination ⟪paramTangent X p 0, paramTangent X p 0⟫ * Real.cos_sq_add_sin_sq θ

/-- **Bonnet normal cross-product invariance.** For any conjugate pair `(X, Y)` differentiable at
`p`, every member of the Bonnet associate family has the same oriented cross-product normal. -/
theorem normalCross_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hconj : IsConjugatePairAt X Y p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    normalCross (bonnetFamily X Y θ) p = normalCross X p := by
  rw [normalCross_def, normalCross_def, paramTangent_bonnetFamily θ hX hY 0,
    paramTangent_bonnetFamily θ hX hY 1, hconj.1, hconj.2]
  have hsc := Real.cos_sq_add_sin_sq θ
  ext k; fin_cases k <;> simp [cross_apply]
  · linear_combination ((paramTangent X p 0) 1 * (paramTangent X p 1) 2 -
      (paramTangent X p 0) 2 * (paramTangent X p 1) 1) * hsc
  · linear_combination ((paramTangent X p 0) 2 * (paramTangent X p 1) 0 -
      (paramTangent X p 0) 0 * (paramTangent X p 1) 2) * hsc
  · linear_combination ((paramTangent X p 0) 0 * (paramTangent X p 1) 1 -
      (paramTangent X p 0) 1 * (paramTangent X p 1) 0) * hsc

/-- **Bonnet Gauss map invariance.** For any conjugate pair `(X, Y)` differentiable at `p`, every
member of the Bonnet associate family has the same unit normal vector as `X`. -/
theorem unitNormal_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hconj : IsConjugatePairAt X Y p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    unitNormal (bonnetFamily X Y θ) p = unitNormal X p := by
  simp only [unitNormal_def, normalCross_bonnetFamily θ hconj hX hY]

/-- Every member of the Bonnet associate family of two `C²` harmonic surfaces is harmonic. -/
theorem isHarmonicAt_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p)
    (hXh : IsHarmonicAt X p) (hYh : IsHarmonicAt Y p) :
    IsHarmonicAt (bonnetFamily X Y θ) p := by
  rw [isHarmonicAt_iff, paramSecondDeriv_bonnetFamily θ hX hY 0 0,
    paramSecondDeriv_bonnetFamily θ hX hY 1 1]
  calc
    (Real.cos θ • paramSecondDeriv X p 0 0 + Real.sin θ • paramSecondDeriv Y p 0 0) +
        (Real.cos θ • paramSecondDeriv X p 1 1 + Real.sin θ • paramSecondDeriv Y p 1 1)
      = Real.cos θ • (paramSecondDeriv X p 0 0 + paramSecondDeriv X p 1 1) +
          Real.sin θ • (paramSecondDeriv Y p 0 0 + paramSecondDeriv Y p 1 1) := by
          simp only [smul_add]; abel
    _ = 0 := by rw [hXh, hYh, smul_zero, smul_zero, add_zero]

/-- At a regular `C²` conformal point, the mean curvature vector equals
`(⟪∂₀σ(p), ∂₀σ(p)⟫⁻¹ * trace (secondFundFormMat σ p)) • unitNormal σ p`. -/
theorem meanCurvatureVector_of_isConformalAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hconf : IsConformalAt σ p) :
    TauCeti.meanCurvatureVector σ p =
      (⟪paramTangent σ p 0, paramTangent σ p 0⟫⁻¹ * (secondFundFormMat σ p).trace) •
        unitNormal σ p := by
  set c : ℝ := ⟪paramTangent σ p 0, paramTangent σ p 0⟫ with hc_def
  have hc_ne : c ≠ 0 := by rw [hc_def, ← hconf.norm_normalCross]; exact norm_ne_zero_iff.mpr hnc
  have hIinv : (firstFundForm σ p)⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_left_inv <| by
      rw [hconf.firstFundForm_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have htr : ⟪unitNormal σ p, TauCeti.meanCurvatureVector σ p⟫ =
      c⁻¹ * (secondFundFormMat σ p).trace := by
    rw [← neg_trace_weingartenMatrix_eq_inner_meanCurvatureVector hσ, weingartenMatrix_def, hIinv,
      ← neg_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, neg_mul, neg_neg]
  rw [eq_smul_unitNormal_of_mem_orthogonal hnc (TauCeti.meanCurvatureVector_mem_orthogonal σ p),
    htr]

/-- **Conformal harmonic surfaces are minimal.** Every `C²` regular conformal harmonic parametric
surface `σ : ℝ² → ℝ³` is minimal in the sense of `TauCeti.IsMinimalAt`. -/
theorem isMinimalAt_of_isConformalAt_isHarmonicAt {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hconf : IsConformalAt σ p) (hharm : IsHarmonicAt σ p) :
    TauCeti.IsMinimalAt σ p := by
  rw [TauCeti.isMinimalAt_iff]
  refine ⟨(injective_fderiv_iff_normalCross_ne_zero σ p).mpr hnc, ?_⟩
  rw [meanCurvatureVector_of_isConformalAt hσ hnc hconf,
    hharm.secondFundFormMat_trace_eq_zero, mul_zero, zero_smul]

/-- **Minimality of the Bonnet associate family.** If `X, Y` are `C²` harmonic surfaces forming a
conformal conjugate pair at a regular point `p`, then every Bonnet associate `bonnetFamily X Y θ`
is minimal at `p`. -/
theorem isMinimalAt_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p)
    (hnc : normalCross X p ≠ 0) (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p)
    (hXh : IsHarmonicAt X p) (hYh : IsHarmonicAt Y p) :
    TauCeti.IsMinimalAt (bonnetFamily X Y θ) p := by
  have hXd : DifferentiableAt ℝ X p := hX.differentiableAt (by simp)
  have hYd : DifferentiableAt ℝ Y p := hY.differentiableAt (by simp)
  refine isMinimalAt_of_isConformalAt_isHarmonicAt (contDiffAt_bonnetFamily θ hX hY) ?_
    (isConformalAt_bonnetFamily θ hconf hconj hXd hYd)
    (isHarmonicAt_bonnetFamily θ hX hY hXh hYh)
  rwa [normalCross_bonnetFamily θ hconj hXd hYd]

private theorem paramSecondDeriv_conjugate_eq {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (hconj : ∀ᶠ q in 𝓝 p, IsConjugatePairAt X Y q) :
    paramSecondDeriv Y p 0 0 = -paramSecondDeriv X p 0 1 ∧
      paramSecondDeriv Y p 0 1 = paramSecondDeriv X p 0 0 ∧
      paramSecondDeriv Y p 1 0 = -paramSecondDeriv X p 1 1 ∧
      paramSecondDeriv Y p 1 1 = paramSecondDeriv X p 1 0 := by
  have h0 : (fun q ↦ paramTangent Y q 0) =ᶠ[𝓝 p] fun q ↦ -paramTangent X q 1 :=
    hconj.mono fun _ hq ↦ hq.1
  have h1 : (fun q ↦ paramTangent Y q 1) =ᶠ[𝓝 p] fun q ↦ paramTangent X q 0 :=
    hconj.mono fun _ hq ↦ hq.2
  have hdX1 : DifferentiableAt ℝ (fun q ↦ paramTangent X q 1) p :=
    (hX.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [paramSecondDeriv_def, h0.fderiv_eq, hdX1.hasFDerivAt.fun_neg.fderiv]; rfl
  · rw [paramSecondDeriv_def, h1.fderiv_eq, paramSecondDeriv_def]
  · rw [paramSecondDeriv_def, h0.fderiv_eq, hdX1.hasFDerivAt.fun_neg.fderiv]; rfl
  · rw [paramSecondDeriv_def, h1.fderiv_eq, paramSecondDeriv_def]

/-- If `X, Y` are `C²` at `p` and conjugate on a neighborhood of `p`, then `X` is harmonic. -/
theorem isHarmonicAt_left_of_eventually_isConjugatePairAt {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p)
    (hconj : ∀ᶠ q in 𝓝 p, IsConjugatePairAt X Y q) :
    IsHarmonicAt X p := by
  obtain ⟨_, hY01, hY10, _⟩ := paramSecondDeriv_conjugate_eq hX hconj
  have hcommY := paramSecondDeriv_comm hY 0 1
  rw [hY01, hY10] at hcommY
  rw [isHarmonicAt_iff, hcommY, neg_add_cancel]

/-- If `X` is `C²` at `p` and `(X, Y)` is conjugate on a neighborhood of `p`, then `Y` is
harmonic at `p`. -/
theorem isHarmonicAt_right_of_eventually_isConjugatePairAt {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (hconj : ∀ᶠ q in 𝓝 p, IsConjugatePairAt X Y q) :
    IsHarmonicAt Y p := by
  obtain ⟨hY00, _, _, hY11⟩ := paramSecondDeriv_conjugate_eq hX hconj
  rw [isHarmonicAt_iff, hY00, hY11, paramSecondDeriv_comm hX 1 0, neg_add_cancel]

/-- For a `C²` pair `(X, Y)` conjugate on a neighborhood of `p`, the determinant of the second
fundamental form matrix is invariant along the Bonnet associate family. -/
theorem secondFundFormMat_det_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p)
    (hconj : ∀ᶠ q in 𝓝 p, IsConjugatePairAt X Y q) :
    (secondFundFormMat (bonnetFamily X Y θ) p).det = (secondFundFormMat X p).det := by
  have hN := unitNormal_bonnetFamily θ hconj.self_of_nhds
    (hX.differentiableAt (by simp)) (hY.differentiableAt (by simp))
  obtain ⟨hY00, hY01, hY10, hY11⟩ := paramSecondDeriv_conjugate_eq hX hconj
  have hX11 : paramSecondDeriv X p 1 1 = -paramSecondDeriv X p 0 0 :=
    eq_neg_of_add_eq_zero_right (isHarmonicAt_left_of_eventually_isConjugatePairAt hX hY hconj)
  have hX10 : paramSecondDeriv X p 1 0 = paramSecondDeriv X p 0 1 := paramSecondDeriv_comm hX 1 0
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [secondFundFormMat_apply, paramSecondDeriv_bonnetFamily θ hX hY, hN,
    hY00, hY01, hY10, hY11, hX11, hX10, neg_neg, inner_add_left, inner_neg_left,
    real_inner_smul_left]
  set L : ℝ := ⟪paramSecondDeriv X p 0 0, unitNormal X p⟫
  set M : ℝ := ⟪paramSecondDeriv X p 0 1, unitNormal X p⟫
  linear_combination -(L ^ 2 + M ^ 2) * Real.cos_sq_add_sin_sq θ

/-- **Bonnet Gaussian curvature invariance.** If `X, Y` are `C²` at `p` and form a conjugate pair
on a neighborhood of `p`, then every Bonnet associate has the same Gaussian curvature at `p`. -/
theorem gaussCurvature_bonnetFamily {X Y : ℝ² → ℝ³} {p : ℝ²} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p)
    (hconj : ∀ᶠ q in 𝓝 p, IsConjugatePairAt X Y q) :
    gaussCurvature (bonnetFamily X Y θ) p = gaussCurvature X p := by
  have hnc_eq := normalCross_bonnetFamily θ hconj.self_of_nhds
    (hX.differentiableAt (by simp)) (hY.differentiableAt (by simp))
  by_cases hnc : normalCross X p = 0
  · rw [gaussCurvature_of_normalCross_eq_zero (hnc_eq.trans hnc),
      gaussCurvature_of_normalCross_eq_zero hnc]
  · rw [gaussCurvature_eq_det_div (hnc_eq.symm ▸ hnc), gaussCurvature_eq_det_div hnc,
      secondFundFormMat_det_bonnetFamily θ hX hY hconj,
      firstFundForm_det_eq_norm_sq_normalCross, firstFundForm_det_eq_norm_sq_normalCross, hnc_eq]

end BonnetFamily

/-! ### The Bonnet boundary dictionary -/

section BonnetBoundaryDictionary

/-- **Boundary arc-length isometry.** For a conformal conjugate pair `(X, Y)` at `p`, the
differentials `DY(p)` and `DX(p)` preserve lengths of every tangent direction `w : ℝ²`. -/
theorem norm_fderiv_conjugate {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p) (w : ℝ²) :
    ‖fderiv ℝ Y p w‖ = ‖fderiv ℝ X p w‖ := by
  rw [(hconj.isConformalAt_right hconf).norm_fderiv, hconf.norm_fderiv, hconj.1, norm_neg,
    hconf.norm_paramTangent_eq]

/-- **Orthogonality of conjugate boundary tangents.** For a conformal conjugate pair `(X, Y)` at
`p`, the pushed-forward vectors `DY(p) w` and `DX(p) w` are orthogonal for every `w : ℝ²`. -/
theorem inner_fderiv_conjugate {X Y : ℝ² → ℝ³} {p : ℝ²}
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p) (w : ℝ²) :
    ⟪fderiv ℝ Y p w, fderiv ℝ X p w⟫ = 0 := by
  rw [fderiv_apply_fin_two, fderiv_apply_fin_two, hconj.1, hconj.2]
  simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, hconf.2, hconf.inner_paramTangent_one_zero, ← hconf.1]
  ring

/-- **Pointwise planar free-boundary correspondence.** If `(X, Y)` is a conformal conjugate pair
at `p` and `DX(p) w = c • v` with `c ≠ 0`, then `DY(p) w` and `unitNormal Y p` are orthogonal
to `v`. -/
theorem inner_fderiv_eq_zero_and_inner_unitNormal_eq_zero_of_fderiv_eq_smul
    {X Y : ℝ² → ℝ³} {p w : ℝ²} {c : ℝ} {v : ℝ³}
    (hconf : IsConformalAt X p) (hconj : IsConjugatePairAt X Y p)
    (hX : fderiv ℝ X p w = c • v) (hc : c ≠ 0) :
    ⟪fderiv ℝ Y p w, v⟫ = 0 ∧ ⟪unitNormal Y p, v⟫ = 0 := by
  have htan : ⟪fderiv ℝ Y p w, v⟫ = 0 := by
    have h0 := inner_fderiv_conjugate hconf hconj w
    rw [hX, real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  have hnorm : ⟪unitNormal Y p, v⟫ = 0 := by
    have h0 : ⟪unitNormal X p, fderiv ℝ X p w⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (unitNormal_mem_orthogonal_range_fderiv X p) _ ⟨w, rfl⟩
    rw [hX, real_inner_smul_right, ← hconj.unitNormal_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  exact ⟨htan, hnorm⟩

/-- At a conformal point where `DX(p) w = c • v` with `c ≠ 0` and `v ≠ 0`, `normalCross X p ≠ 0`,
so `unitNormal X p` and `unitNormal Y p` are genuine unit vectors. -/
theorem normalCross_ne_zero_of_isConformalAt_of_fderiv_eq_smul
    {X : ℝ² → ℝ³} {p w : ℝ²} {c : ℝ} {v : ℝ³}
    (hconf : IsConformalAt X p) (hX : fderiv ℝ X p w = c • v) (hc : c ≠ 0) (hv : v ≠ 0) :
    normalCross X p ≠ 0 := by
  rw [hconf.normalCross_ne_zero_iff]
  intro h0
  have hn : ‖fderiv ℝ X p w‖ = 0 := by rw [hconf.norm_fderiv, h0, norm_zero, zero_mul]
  exact (hX.symm ▸ smul_ne_zero hc hv) (norm_eq_zero.mp hn)

/-- **Bonnet boundary dictionary (interval constancy theorem).** Along a convex set `s : Set ℝ`,
if `(X, Y)` is a differentiable conformal conjugate pair along `γ` and `(X ∘ γ)'(t) = c(t) • v`
with `c(t) ≠ 0`, then `t ↦ ⟪Y (γ t), v⟫` is constant on `s` (so `Y ∘ γ` lies in a fixed plane
orthogonal to `v`) and `⟪unitNormal Y (γ t), v⟫ = 0` for all `t ∈ s`. -/
theorem bonnet_boundary_planar_free_boundary
    {X Y : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : Set ℝ} {c : ℝ → ℝ} {v : ℝ³}
    (hs : Convex ℝ s)
    (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t)
    (hX : ∀ t ∈ s, DifferentiableAt ℝ X (γ t))
    (hY : ∀ t ∈ s, DifferentiableAt ℝ Y (γ t))
    (hconf : ∀ t ∈ s, IsConformalAt X (γ t))
    (hconj : ∀ t ∈ s, IsConjugatePairAt X Y (γ t))
    (hXγ : ∀ t ∈ s, HasDerivAt (X ∘ γ) (c t • v) t)
    (hc : ∀ t ∈ s, c t ≠ 0) :
    (∀ t₁ ∈ s, ∀ t₂ ∈ s, ⟪Y (γ t₁), v⟫ = ⟪Y (γ t₂), v⟫) ∧
      (∀ t ∈ s, ⟪unitNormal Y (γ t), v⟫ = 0) := by
  have hpt : ∀ t ∈ s,
      ⟪fderiv ℝ Y (γ t) (deriv γ t), v⟫ = 0 ∧ ⟪unitNormal Y (γ t), v⟫ = 0 := fun t ht ↦
    inner_fderiv_eq_zero_and_inner_unitNormal_eq_zero_of_fderiv_eq_smul
      (hconf t ht) (hconj t ht)
      (((hX t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht).hasDerivAt).unique (hXγ t ht))
      (hc t ht)
  have hderiv : ∀ t ∈ s, HasDerivAt (fun τ ↦ ⟪Y (γ τ), v⟫) 0 t := by
    intro t ht
    have hcompY := (hY t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht).hasDerivAt
    have hlin : HasDerivAt (fun τ ↦ ⟪v, Y (γ τ)⟫) ⟪v, fderiv ℝ Y (γ t) (deriv γ t)⟫ t :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hcompY
    have hfun : (fun τ ↦ ⟪Y (γ τ), v⟫) = fun τ ↦ ⟪v, Y (γ τ)⟫ :=
      funext fun _ ↦ real_inner_comm _ _
    rw [hfun, ← (hpt t ht).1, real_inner_comm]
    exact hlin
  refine ⟨fun t₁ ht₁ t₂ ht₂ ↦ ?_, fun t ht ↦ (hpt t ht).2⟩
  have hle := hs.norm_image_sub_le_of_norm_fderiv_le'
    (f := fun τ ↦ ⟪Y (γ τ), v⟫) (φ := 0) (C := 0)
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ by simp [(hderiv t ht).hasFDerivAt.fderiv]) ht₁ ht₂
  simp only [zero_apply, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

end BonnetBoundaryDictionary

/-! ### Canonical `[Nontrivial]` witnesses -/

section Witnesses

/-- **Enneper's minimal surface**
`X(u, v) = (u - u³ / 3 + u v², -v + v³ / 3 - u² v, u² - v²)`. -/
def enneperSurface (p : ℝ²) : ℝ³ :=
  toLp 2 ![p 0 - p 0 ^ 3 / 3 + p 0 * p 1 ^ 2,
    -p 1 + p 1 ^ 3 / 3 - p 0 ^ 2 * p 1, p 0 ^ 2 - p 1 ^ 2]

/-- Defining formula for `ParametricSurface.enneperSurface`. -/
theorem enneperSurface_def (p : ℝ²) :
    enneperSurface p = toLp 2 ![p 0 - p 0 ^ 3 / 3 + p 0 * p 1 ^ 2,
      -p 1 + p 1 ^ 3 / 3 - p 0 ^ 2 * p 1, p 0 ^ 2 - p 1 ^ 2] := rfl

/-- Exact polynomial **harmonic conjugate of Enneper's surface**,
`Y(u, v) = (v - u² v + v³ / 3, u + u³ / 3 - u v², 2 u v)`. -/
def enneperConjugate (p : ℝ²) : ℝ³ :=
  toLp 2 ![p 1 - p 0 ^ 2 * p 1 + p 1 ^ 3 / 3,
    p 0 + p 0 ^ 3 / 3 - p 0 * p 1 ^ 2, 2 * p 0 * p 1]

/-- Defining formula for `ParametricSurface.enneperConjugate`. -/
theorem enneperConjugate_def (p : ℝ²) :
    enneperConjugate p = toLp 2 ![p 1 - p 0 ^ 2 * p 1 + p 1 ^ 3 / 3,
      p 0 + p 0 ^ 3 / 3 - p 0 * p 1 ^ 2, 2 * p 0 * p 1] := rfl

private abbrev proj₂ (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private abbrev e₃ (k : Fin 3) : ℝ³ := EuclideanSpace.single k 1

private lemma contDiff_toLp_fin_three {f0 f1 f2 : ℝ² → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) :
    ContDiff ℝ ∞ (fun p : ℝ² ↦ (toLp 2 ![f0 p, f1 p, f2 p] : ℝ³)) := by
  have heq : (fun p : ℝ² ↦ (toLp 2 ![f0 p, f1 p, f2 p] : ℝ³)) =
      fun p ↦ f0 p • e₃ 0 + f1 p • e₃ 1 + f2 p • e₃ 2 := by
    funext p; ext k; fin_cases k <;> simp [e₃, EuclideanSpace.single]
  rw [heq]
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma hasFDerivAt_toLp_fin_three {f0 f1 f2 : ℝ² → ℝ} {L0 L1 L2 : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (h0 : HasFDerivAt f0 L0 p) (h1 : HasFDerivAt f1 L1 p) (h2 : HasFDerivAt f2 L2 p) :
    HasFDerivAt (fun q : ℝ² ↦ (toLp 2 ![f0 q, f1 q, f2 q] : ℝ³))
      (L0.smulRight (e₃ 0) + L1.smulRight (e₃ 1) + L2.smulRight (e₃ 2)) p := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![f0 q, f1 q, f2 q] : ℝ³)) =
      fun q ↦ f0 q • e₃ 0 + f1 q • e₃ 1 + f2 q • e₃ 2 := by
    funext q; ext k; fin_cases k <;> simp [e₃, EuclideanSpace.single]
  rw [heq]
  exact ((h0.smul_const (e₃ 0)).fun_add (h1.smul_const (e₃ 1))).fun_add (h2.smul_const (e₃ 2))

private lemma hasFDerivAt_proj_sq (i : Fin 2) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q i ^ 2) ((2 * p i) • proj₂ i) p := by
  have heq : (fun q : ℝ² ↦ q i ^ 2) = fun q ↦ proj₂ i q * proj₂ i q := funext fun q ↦ sq (q i)
  rw [heq]
  convert (proj₂ i).hasFDerivAt.mul (proj₂ i).hasFDerivAt using 1
  ext v; simp [proj₂]; ring

private lemma hasFDerivAt_proj_cube (i : Fin 2) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q i ^ 3) ((3 * p i ^ 2) • proj₂ i) p := by
  have heq : (fun q : ℝ² ↦ q i ^ 3) = fun q ↦ (q i ^ 2) * proj₂ i q :=
    funext fun q ↦ by simp [proj₂, pow_succ]
  rw [heq]
  convert (hasFDerivAt_proj_sq i p).mul (proj₂ i).hasFDerivAt using 1
  ext v; simp [proj₂]; ring

private lemma hasFDerivAt_proj_mul_sq (i j : Fin 2) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q i * q j ^ 2)
      ((p j ^ 2) • proj₂ i + (2 * p i * p j) • proj₂ j) p := by
  have heq : (fun q : ℝ² ↦ q i * q j ^ 2) = fun q ↦ proj₂ i q * (q j ^ 2) := rfl
  rw [heq]
  convert (proj₂ i).hasFDerivAt.mul (hasFDerivAt_proj_sq j p) using 1
  ext v; simp [proj₂]; ring

/-- Enneper's minimal surface is smooth (`C^∞`). -/
theorem contDiff_enneperSurface : ContDiff ℝ ∞ enneperSurface :=
  contDiff_toLp_fin_three
    (((proj₂ 0).contDiff.sub (((proj₂ 0).contDiff.pow 3).div_const 3)).add
      ((proj₂ 0).contDiff.mul ((proj₂ 1).contDiff.pow 2)))
    ((((proj₂ 1).contDiff.neg).add (((proj₂ 1).contDiff.pow 3).div_const 3)).sub
      (((proj₂ 0).contDiff.pow 2).mul (proj₂ 1).contDiff))
    (((proj₂ 0).contDiff.pow 2).sub ((proj₂ 1).contDiff.pow 2))

/-- The harmonic conjugate of Enneper's surface is smooth (`C^∞`). -/
theorem contDiff_enneperConjugate : ContDiff ℝ ∞ enneperConjugate :=
  contDiff_toLp_fin_three
    (((proj₂ 1).contDiff.sub (((proj₂ 0).contDiff.pow 2).mul (proj₂ 1).contDiff)).add
      (((proj₂ 1).contDiff.pow 3).div_const 3))
    (((proj₂ 0).contDiff.add (((proj₂ 0).contDiff.pow 3).div_const 3)).sub
      ((proj₂ 0).contDiff.mul ((proj₂ 1).contDiff.pow 2)))
    ((contDiff_const.mul (proj₂ 0).contDiff).mul (proj₂ 1).contDiff)

private lemma hasFDerivAt_proj_mul (c : ℝ) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ (c * proj₂ 0 q) * proj₂ 1 q)
      ((c * p 1) • proj₂ 0 + (c * p 0) • proj₂ 1) p := by
  convert ((proj₂ 0).hasFDerivAt (x := p) |>.const_mul c).mul ((proj₂ 1).hasFDerivAt (x := p))
    using 1
  ext v; simp [proj₂]; ring

private lemma fderiv_enneperSurface (p : ℝ²) :
    fderiv ℝ enneperSurface p =
      ((1 - p 0 ^ 2 + p 1 ^ 2) • proj₂ 0 + (2 * p 0 * p 1) • proj₂ 1).smulRight (e₃ 0) +
        ((-2 * p 0 * p 1) • proj₂ 0 + (-1 + p 1 ^ 2 - p 0 ^ 2) • proj₂ 1).smulRight (e₃ 1) +
        ((2 * p 0) • proj₂ 0 - (2 * p 1) • proj₂ 1).smulRight (e₃ 2) := by
  have hd0 := ((proj₂ 0).hasFDerivAt.fun_sub
    ((hasFDerivAt_proj_cube 0 p).mul_const (3 : ℝ)⁻¹)).fun_add (hasFDerivAt_proj_mul_sq 0 1 p)
  have hd1 := ((proj₂ 1).hasFDerivAt.fun_neg.fun_add
    ((hasFDerivAt_proj_cube 1 p).mul_const (3 : ℝ)⁻¹)).fun_sub (hasFDerivAt_proj_mul_sq 1 0 p)
  have hd2 := (hasFDerivAt_proj_sq 0 p).fun_sub (hasFDerivAt_proj_sq 1 p)
  have hfun : enneperSurface = fun q ↦ toLp 2 ![proj₂ 0 q - q 0 ^ 3 * 3⁻¹ + q 0 * q 1 ^ 2,
      -proj₂ 1 q + q 1 ^ 3 * 3⁻¹ - q 1 * q 0 ^ 2, q 0 ^ 2 - q 1 ^ 2] := by
    funext q; ext k; fin_cases k
    · simp [enneperSurface_def, proj₂, div_eq_mul_inv]
    · simp [enneperSurface_def, proj₂, div_eq_mul_inv]; ring
    · simp [enneperSurface_def]
  rw [hfun, (hasFDerivAt_toLp_fin_three hd0 hd1 hd2).fderiv]
  ext v k; fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single] <;> ring

private lemma fderiv_enneperConjugate (p : ℝ²) :
    fderiv ℝ enneperConjugate p =
      ((-2 * p 0 * p 1) • proj₂ 0 + (1 - p 0 ^ 2 + p 1 ^ 2) • proj₂ 1).smulRight (e₃ 0) +
        ((1 + p 0 ^ 2 - p 1 ^ 2) • proj₂ 0 + (-2 * p 0 * p 1) • proj₂ 1).smulRight (e₃ 1) +
        ((2 * p 1) • proj₂ 0 + (2 * p 0) • proj₂ 1).smulRight (e₃ 2) := by
  have hd0 := ((proj₂ 1).hasFDerivAt.fun_sub (hasFDerivAt_proj_mul_sq 1 0 p)).fun_add
    ((hasFDerivAt_proj_cube 1 p).mul_const (3 : ℝ)⁻¹)
  have hd1 := ((proj₂ 0).hasFDerivAt.fun_add
    ((hasFDerivAt_proj_cube 0 p).mul_const (3 : ℝ)⁻¹)).fun_sub (hasFDerivAt_proj_mul_sq 0 1 p)
  have hfun : enneperConjugate = fun q ↦ toLp 2 ![proj₂ 1 q - q 1 * q 0 ^ 2 + q 1 ^ 3 * 3⁻¹,
      proj₂ 0 q + q 0 ^ 3 * 3⁻¹ - q 0 * q 1 ^ 2, (2 * proj₂ 0 q) * proj₂ 1 q] := by
    funext q; ext k; fin_cases k
    · simp [enneperConjugate_def, proj₂, div_eq_mul_inv]; ring
    · simp [enneperConjugate_def, proj₂, div_eq_mul_inv]
    · simp [enneperConjugate_def, proj₂]
  rw [hfun, (hasFDerivAt_toLp_fin_three hd0 hd1 (hasFDerivAt_proj_mul 2 p)).fderiv]
  ext v k; fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single] <;> ring

private lemma paramTangent_enneperSurface (p : ℝ²) (i : Fin 2) :
    paramTangent enneperSurface p i =
      if i = 0 then toLp 2 ![1 - p 0 ^ 2 + p 1 ^ 2, -2 * p 0 * p 1, 2 * p 0]
      else toLp 2 ![2 * p 0 * p 1, -1 + p 1 ^ 2 - p 0 ^ 2, -2 * p 1] := by
  rw [paramTangent_def, fderiv_enneperSurface]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]

private lemma paramTangent_enneperConjugate (p : ℝ²) (i : Fin 2) :
    paramTangent enneperConjugate p i =
      if i = 0 then toLp 2 ![-2 * p 0 * p 1, 1 + p 0 ^ 2 - p 1 ^ 2, 2 * p 1]
      else toLp 2 ![1 - p 0 ^ 2 + p 1 ^ 2, -2 * p 0 * p 1, 2 * p 0] := by
  rw [paramTangent_def, fderiv_enneperConjugate]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]

/-- Enneper's surface is conformal at every point `p : ℝ²`. -/
theorem isConformalAt_enneperSurface (p : ℝ²) : IsConformalAt enneperSurface p := by
  rw [isConformalAt_iff, paramTangent_enneperSurface, paramTangent_enneperSurface]
  simp only [↓reduceIte, one_ne_zero, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

/-- Enneper's surface and its polynomial conjugate form a conjugate pair everywhere on `ℝ²`. -/
theorem isConjugatePairAt_enneper (p : ℝ²) :
    IsConjugatePairAt enneperSurface enneperConjugate p := by
  rw [isConjugatePairAt_iff, paramTangent_enneperConjugate, paramTangent_enneperConjugate,
    paramTangent_enneperSurface, paramTangent_enneperSurface]
  refine ⟨?_, rfl⟩
  ext k; fin_cases k
  · simp
  · simp; ring
  · simp

/-- Enneper's surface is harmonic at every point `p : ℝ²`. -/
theorem isHarmonicAt_enneperSurface (p : ℝ²) : IsHarmonicAt enneperSurface p :=
  isHarmonicAt_left_of_eventually_isConjugatePairAt
    (contDiff_enneperSurface.contDiffAt.of_le (by simp))
    (contDiff_enneperConjugate.contDiffAt.of_le (by simp))
    (Filter.Eventually.of_forall isConjugatePairAt_enneper)

/-- The harmonic conjugate of Enneper's surface is harmonic at every point `p : ℝ²`. -/
theorem isHarmonicAt_enneperConjugate (p : ℝ²) : IsHarmonicAt enneperConjugate p :=
  isHarmonicAt_right_of_eventually_isConjugatePairAt
    (contDiff_enneperSurface.contDiffAt.of_le (by simp))
    (Filter.Eventually.of_forall isConjugatePairAt_enneper)

/-- At `0`, the cross-product normal of Enneper's surface is `-e₂`. -/
theorem normalCross_enneperSurface_zero :
    normalCross enneperSurface 0 = -EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [normalCross_def, paramTangent_enneperSurface, paramTangent_enneperSurface]
  ext k; fin_cases k <;> simp [cross_apply, EuclideanSpace.single]

/-- At `0`, Enneper's surface is regular (`normalCross enneperSurface 0 ≠ 0`). -/
theorem normalCross_enneperSurface_zero_ne_zero : normalCross enneperSurface 0 ≠ 0 := by
  rw [normalCross_enneperSurface_zero]
  intro h; have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp [EuclideanSpace.single] at h2

/-- **Enneper Bonnet associate minimal witness.** Every member of the Bonnet associate family of
Enneper's surface is minimal at `0`. -/
theorem isMinimalAt_bonnetFamily_enneper_zero (θ : ℝ) :
    TauCeti.IsMinimalAt (bonnetFamily enneperSurface enneperConjugate θ) 0 :=
  isMinimalAt_bonnetFamily θ
    (contDiff_enneperSurface.contDiffAt.of_le (by simp))
    (contDiff_enneperConjugate.contDiffAt.of_le (by simp))
    normalCross_enneperSurface_zero_ne_zero (isConformalAt_enneperSurface 0)
    (isConjugatePairAt_enneper 0) (isHarmonicAt_enneperSurface 0) (isHarmonicAt_enneperConjugate 0)

/-- **Enneper Bonnet associate Gaussian curvature witness.** Every member of the Bonnet associate
family of Enneper's surface has Gaussian curvature `-4` at `0`. -/
theorem gaussCurvature_bonnetFamily_enneper_zero (θ : ℝ) :
    gaussCurvature (bonnetFamily enneperSurface enneperConjugate θ) 0 = -4 := by
  have hE2 : ContDiffAt ℝ 2 enneperSurface 0 := contDiff_enneperSurface.contDiffAt.of_le (by simp)
  rw [gaussCurvature_bonnetFamily θ hE2 (contDiff_enneperConjugate.contDiffAt.of_le (by simp))
    (Filter.Eventually.of_forall isConjugatePairAt_enneper)]
  have hd0 : fderiv ℝ (fun q ↦ paramTangent enneperSurface q 0) 0 =
      ((2 : ℝ) • proj₂ 0).smulRight (e₃ 2) := by
    have hf0 : (fun q ↦ paramTangent enneperSurface q 0) = fun q ↦
        toLp 2 ![1 - q 0 ^ 2 + q 1 ^ 2, (-2 * proj₂ 0 q) * proj₂ 1 q, 2 * proj₂ 0 q] := by
      funext q; rw [paramTangent_enneperSurface]; ext k; fin_cases k <;> simp [proj₂, mul_assoc]
    have h0 : HasFDerivAt (fun q : ℝ² ↦ 1 - q 0 ^ 2 + q 1 ^ 2) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa using ((hasFDerivAt_const (1 : ℝ) (0 : ℝ²)).fun_sub
        (hasFDerivAt_proj_sq 0 0)).fun_add (hasFDerivAt_proj_sq 1 0)
    have h1 : HasFDerivAt (fun q : ℝ² ↦ (-2 * proj₂ 0 q) * proj₂ 1 q) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa using hasFDerivAt_proj_mul (-2) 0
    rw [hf0, (hasFDerivAt_toLp_fin_three h0 h1
      ((proj₂ 0).hasFDerivAt (x := 0) |>.const_mul (2 : ℝ))).fderiv]
    ext v k; fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]
  have hd1 : fderiv ℝ (fun q ↦ paramTangent enneperSurface q 1) 0 =
      (-((2 : ℝ) • proj₂ 1)).smulRight (e₃ 2) := by
    have hf1 : (fun q ↦ paramTangent enneperSurface q 1) = fun q ↦
        toLp 2 ![(2 * proj₂ 0 q) * proj₂ 1 q, -1 + q 1 ^ 2 - q 0 ^ 2, -2 * proj₂ 1 q] := by
      funext q; rw [paramTangent_enneperSurface]; ext k; fin_cases k <;> simp [proj₂, mul_assoc]
    have h0 : HasFDerivAt (fun q : ℝ² ↦ (2 * proj₂ 0 q) * proj₂ 1 q) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa using hasFDerivAt_proj_mul 2 0
    have h1 : HasFDerivAt (fun q : ℝ² ↦ -1 + q 1 ^ 2 - q 0 ^ 2) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa using ((hasFDerivAt_const (-1 : ℝ) (0 : ℝ²)).fun_add
        (hasFDerivAt_proj_sq 1 0)).fun_sub (hasFDerivAt_proj_sq 0 0)
    rw [hf1, (hasFDerivAt_toLp_fin_three h0 h1
      ((proj₂ 1).hasFDerivAt (x := 0) |>.const_mul (-2 : ℝ))).fderiv]
    ext v k; fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]
  have hsd : ∀ i j : Fin 2, paramSecondDeriv enneperSurface 0 i j =
      if i = 0 ∧ j = 0 then (2 : ℝ) • e₃ 2
      else if i = 1 ∧ j = 1 then (-2 : ℝ) • e₃ 2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [paramSecondDeriv_def, hd0, hd1, proj₂, e₃, neg_smul]
  have hI : (firstFundForm enneperSurface 0).det = 1 := by
    rw [(isConformalAt_enneperSurface 0).firstFundForm_det, paramTangent_enneperSurface,
      PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hun : unitNormal enneperSurface 0 = -e₃ 2 := by
    rw [unitNormal_def, normalCross_enneperSurface_zero]; simp [e₃, EuclideanSpace.single]
  rw [gaussCurvature_eq_det_div normalCross_enneperSurface_zero_ne_zero, hI, div_one,
    Matrix.det_fin_two]
  simp only [secondFundFormMat_apply, hsd, hun, e₃, ↓reduceIte, Fin.isValue, one_ne_zero,
    zero_ne_one, and_self, and_true, and_false, inner_zero_left, inner_neg_right,
    real_inner_smul_left, EuclideanSpace.inner_single_left]
  norm_num [EuclideanSpace.single]

/-- **Enneper boundary dictionary witness.** Along the diagonal `γ(t) = (t, t)`, Enneper's surface
traces `(t + 2 t³ / 3) • (1, -1, 0)`, so its conjugate lies in an orthogonal plane and meets it
orthogonally everywhere. -/
theorem bonnet_boundary_enneper_diagonal :
    let γ : ℝ → ℝ² := fun t ↦ toLp 2 ![t, t]
    let v : ℝ³ := toLp 2 ![1, -1, 0]
    (∀ t₁ t₂ : ℝ, ⟪enneperConjugate (γ t₁), v⟫ = ⟪enneperConjugate (γ t₂), v⟫) ∧
      (∀ t : ℝ, ⟪unitNormal enneperConjugate (γ t), v⟫ = 0) := by
  intro γ v
  have hγ : ∀ t : ℝ, DifferentiableAt ℝ γ t := fun t ↦ by
    have heq : γ = fun s ↦ s • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1 := by
      funext s; ext k; fin_cases k <;> simp [γ, EuclideanSpace.single]
    rw [heq]
    exact (((hasDerivAt_id' t).smul_const (EuclideanSpace.single (0 : Fin 2) 1)).fun_add
      ((hasDerivAt_id' t).smul_const (EuclideanSpace.single (1 : Fin 2) 1))).differentiableAt
  have hXγ : ∀ t : ℝ, HasDerivAt (enneperSurface ∘ γ) ((1 + 2 * t ^ 2) • v) t := fun t ↦ by
    have hcomp : (enneperSurface ∘ γ) = fun s ↦ (s + 2 * s ^ 3 / 3) • v := by
      funext s; ext k; fin_cases k <;> simp [enneperSurface_def, γ, v] <;> ring
    rw [hcomp]
    have hd : HasDerivAt (fun s : ℝ ↦ s + 2 * s ^ 3 / 3) (1 + 2 * t ^ 2) t := by
      convert (hasDerivAt_id' t).fun_add
        ((((hasDerivAt_id' t).pow 3).const_mul 2).div_const 3) using 1; ring
    exact hd.smul_const v
  have hres := bonnet_boundary_planar_free_boundary (s := Set.univ) (c := fun t ↦ 1 + 2 * t ^ 2)
    convex_univ (fun t _ ↦ hγ t)
    (fun t _ ↦ contDiff_enneperSurface.differentiable (by simp) (γ t))
    (fun t _ ↦ contDiff_enneperConjugate.differentiable (by simp) (γ t))
    (fun t _ ↦ isConformalAt_enneperSurface (γ t)) (fun t _ ↦ isConjugatePairAt_enneper (γ t))
    (fun t _ ↦ hXγ t) (fun t _ ↦ by positivity)
  exact ⟨fun t₁ t₂ ↦ hres.1 t₁ trivial t₂ trivial, fun t ↦ hres.2 t trivial⟩

private lemma paramTangent_paraboloid (p : ℝ²) (i : Fin 2) :
    paramTangent (fun u : ℝ² ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) p i =
      if i = 0 then e₃ 0 + p 0 • e₃ 2 else e₃ 1 + p 1 • e₃ 2 := by
  have hd2 : HasFDerivAt (fun u : ℝ² ↦ (u 0 ^ 2 + u 1 ^ 2) * (2 : ℝ)⁻¹)
      (p 0 • proj₂ 0 + p 1 • proj₂ 1) p := by
    convert ((hasFDerivAt_proj_sq 0 p).fun_add (hasFDerivAt_proj_sq 1 p)).mul_const (2 : ℝ)⁻¹
      using 1
    ext v; simp [proj₂]; ring
  have hfun : (fun u : ℝ² ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) =
      fun u ↦ toLp 2 ![proj₂ 0 u, proj₂ 1 u, (u 0 ^ 2 + u 1 ^ 2) * (2 : ℝ)⁻¹] := by
    funext u; ext k; fin_cases k <;> simp [proj₂, div_eq_mul_inv]
  rw [paramTangent_def, hfun,
    (hasFDerivAt_toLp_fin_three (proj₂ 0).hasFDerivAt (proj₂ 1).hasFDerivAt hd2).fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]

/-- **Paraboloid conformal witness.** `(u, v) ↦ (u, v, (u² + v²) / 2)` is conformal at `0`. -/
theorem isConformalAt_paraboloid_zero :
    IsConformalAt (fun u : ℝ² ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) 0 := by
  rw [isConformalAt_iff, paramTangent_paraboloid, paramTangent_paraboloid]
  simp [e₃, EuclideanSpace.inner_single_left, EuclideanSpace.single]

/-- **Paraboloid non-harmonic witness.** `(u, v) ↦ (u, v, (u² + v²) / 2)` is not harmonic
at `0`. -/
theorem not_isHarmonicAt_paraboloid_zero :
    ¬ IsHarmonicAt (fun u : ℝ² ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) 0 := by
  let P : ℝ² → ℝ³ := fun u ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]
  have hdiag : ∀ i : Fin 2, paramSecondDeriv P 0 i i = e₃ 2 := fun i ↦ by
    have hfun : (fun q ↦ paramTangent P q i) =
        fun q ↦ (if i = 0 then e₃ 0 else e₃ 1) + proj₂ i q • e₃ 2 :=
      funext fun q ↦ by fin_cases i <;> simp [P, paramTangent_paraboloid, proj₂]
    have hd := (hasFDerivAt_const (if i = 0 then e₃ 0 else e₃ 1) (0 : ℝ²)).fun_add
      ((proj₂ i).hasFDerivAt.smul_const (e₃ 2))
    rw [paramSecondDeriv_def, hfun, hd.fderiv]; ext k; fin_cases k <;> simp [proj₂, e₃]
  intro h; rw [isHarmonicAt_iff, hdiag 0, hdiag 1] at h
  have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; norm_num [e₃, EuclideanSpace.single] at h2

/-- **Paraboloid non-minimal witness.** `(u, v) ↦ (u, v, (u² + v²) / 2)` is not minimal at `0`. -/
theorem not_isMinimalAt_paraboloid_zero :
    ¬ TauCeti.IsMinimalAt (fun u : ℝ² ↦ !₂[u 0, u 1, (u 0 ^ 2 + u 1 ^ 2) / 2]) 0 :=
  TauCeti.not_isMinimalAt_paraboloidGraph_zero

/-- **Non-conformal witness.** `(u, v) ↦ (2 u, v, 0)` is not conformal at `0`. -/
theorem not_isConformalAt_stretchedPlane_zero :
    ¬ IsConformalAt (fun u : ℝ² ↦ !₂[2 * u 0, u 1, 0]) 0 := by
  let S : ℝ² → ℝ³ := fun u ↦ !₂[2 * u 0, u 1, 0]
  have hd : HasFDerivAt S
      (((2 : ℝ) • proj₂ 0).smulRight (e₃ 0) + (proj₂ 1).smulRight (e₃ 1)) 0 := by
    have hfun : S = fun u ↦ (2 * proj₂ 0 u) • e₃ 0 + proj₂ 1 u • e₃ 1 := by
      funext u; ext k; fin_cases k <;> simp [S, proj₂, e₃, EuclideanSpace.single]
    rw [hfun]
    exact (((proj₂ 0).hasFDerivAt.const_mul (2 : ℝ)).smul_const (e₃ 0)).fun_add
      ((proj₂ 1).hasFDerivAt.smul_const (e₃ 1))
  have ht0 : paramTangent S 0 0 = (2 : ℝ) • e₃ 0 := by
    rw [paramTangent_def, hd.fderiv]; ext k; fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]
  have ht1 : paramTangent S 0 1 = e₃ 1 := by
    rw [paramTangent_def, hd.fderiv]; ext k; fin_cases k <;> simp [proj₂, e₃, EuclideanSpace.single]
  intro h; have h1 := h.1
  rw [ht0, ht1, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left] at h1
  norm_num [e₃, EuclideanSpace.single] at h1

/-- **Non-conjugate witness.** Enneper's surface is not conjugate to itself at `0`. -/
theorem not_isConjugatePairAt_enneper_self_zero :
    ¬ IsConjugatePairAt enneperSurface enneperSurface 0 := by
  intro h; have h0 := congrArg (fun x : ℝ³ ↦ x 0) h.1
  rw [paramTangent_enneperSurface, paramTangent_enneperSurface] at h0; norm_num at h0

end Witnesses

end ParametricSurface

end
