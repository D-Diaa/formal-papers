module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Submanifolds in Pseudo-Euclidean Spaces

Coordinate-chart moving-frame geometry and extrinsic curvature calculus for $n$-parameter
submanifolds $\Psi \colon \mathbb{R}^n \to \mathbb{R}^{n+k}$ of arbitrary codimension $k$ in a
pseudo-Euclidean space
$E_\varepsilon^{n+k} = (\mathbb{R}^{n+k}, \langle \cdot, \cdot \rangle_\varepsilon)$,
built on `PaperLib.Geometry.PseudoRiemannian.MovingFrame` and
`PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface` under standard Lean axioms.

## Main declarations

- `PseudoEuclidean.meanCurvatureVec`, `PseudoEuclidean.meanCurvatureVec_eq_sum_normal`,
  `PseudoEuclidean.meanCurvatureVec_fin2_fin2`, `PseudoEuclidean.IsMinimalSecondFF`,
  `PseudoEuclidean.meanCurvatureVec_eq_zero_iff_isMinimalSecondFF`
- `PseudoEuclidean.IsOrthogonalAdaptedFrameAt`,
  `PseudoEuclidean.firstFundForm_eq_diagonal_of_isOrthogonalAdaptedFrameAt`,
  `PseudoEuclidean.det_firstFundForm_of_isOrthogonalAdaptedFrameAt`,
  `PseudoEuclidean.IsOrthogonalAdaptedFrameAt.isNonDegenerateAt`,
  `PseudoEuclidean.IsOrthogonalAdaptedFrameAt.isUnitNormalAt`
- `PseudoEuclidean.frameDirDeriv`, `PseudoEuclidean.paramConnMatrix`,
  `PseudoEuclidean.isSkewConnectionMatrix_paramConnMatrix`,
  `PseudoEuclidean.frameCovDerivVec_paramConnMatrix`
- `PseudoEuclidean.paramSecondFFCoeff`, `PseudoEuclidean.paramSecondFFCoeff_eq_of_hasDerivAt`,
  `PseudoEuclidean.paramSecondFFCoeff_eq_signedInner_secondPartial`,
  `PseudoEuclidean.secondPartial_comm_of_contDiffAt`,
  `PseudoEuclidean.isSymmetricSecondFF_paramSecondFFCoeff`
- `PseudoEuclidean.paramSurfaceGaussCurv`,
  `PseudoEuclidean.surfaceGaussianCurvature_eq_paramSurfaceGaussCurv`
- `PseudoEuclidean.exists_isMinimalSecondFF_not_totallyGeodesic`,
  `PseudoEuclidean.exists_not_isMinimalSecondFF`,
  `PseudoEuclidean.exists_not_isOrthogonalAdaptedFrameAt`,
  `PseudoEuclidean.exists_orthogonalAdaptedFrame_meanCurvatureVec_ne_zero`
-/

public section

open scoped BigOperators Matrix ContDiff

namespace PseudoEuclidean

/-! ### Mean Curvature Vector and Minimality in Arbitrary Codimension -/

section MeanCurvature

/-- Mean curvature vector `H = (1 / n) • ∑ i, η_i • h(e_i, e_i)` of an `n`-dimensional
submanifold with codimension `k` in an adapted frame `e` with causal signs `η` and second
fundamental form coefficients `hCoeff`. -/
noncomputable def meanCurvatureVec {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    Fin (n + k) → ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n, η (Fin.castAdd k i) • secondFFVec η e hCoeff i i

/-- Definitional unfolding of `PseudoEuclidean.meanCurvatureVec`. -/
theorem meanCurvatureVec_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    meanCurvatureVec η e hCoeff =
      (1 / (n : ℝ)) • ∑ i : Fin n, η (Fin.castAdd k i) • secondFFVec η e hCoeff i i := by
  rfl

@[simp, grind =] theorem meanCurvatureVec_apply {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ)
    (a : Fin (n + k)) :
    meanCurvatureVec η e hCoeff a =
      (1 / (n : ℝ)) * ∑ i : Fin n, η (Fin.castAdd k i) * secondFFVec η e hCoeff i i a := by
  rw [meanCurvatureVec_def]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Normal-frame expansion `H = ∑ r, ((1 / n) * η_{n+r} * ∑ i, η_i * h_{ii}^r) • e_{n+r}` of
`PseudoEuclidean.meanCurvatureVec`. -/
theorem meanCurvatureVec_eq_sum_normal {n k : ℕ} (η : Fin (n + k) → ℝ)
    (e : Fin (n + k) → Fin (n + k) → ℝ) (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    meanCurvatureVec η e hCoeff =
      ∑ r : Fin k, ((1 / (n : ℝ)) * η (Fin.natAdd n r) *
        ∑ i : Fin n, η (Fin.castAdd k i) * hCoeff i i r) • e (Fin.natAdd n r) := by
  ext a
  rw [meanCurvatureVec_apply]
  simp only [secondFFVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit four-dimensional surface formula (`n = 2, k = 2`) for
`PseudoEuclidean.meanCurvatureVec`. -/
theorem meanCurvatureVec_fin2_fin2 (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    meanCurvatureVec (n := 2) (k := 2) η e hCoeff =
      ((1 / 2 : ℝ) * η 2 * (η 0 * hCoeff 0 0 0 + η 1 * hCoeff 1 1 0)) • e 2 +
        ((1 / 2 : ℝ) * η 3 * (η 0 * hCoeff 0 0 1 + η 1 * hCoeff 1 1 1)) • e 3 := by
  rw [meanCurvatureVec_eq_sum_normal, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- Pairing `PseudoEuclidean.meanCurvatureVec` with the `r`-th normal vector `e_{n+r}` recovers
the normalized causal trace `(1 / n) * ∑ i, η_i * h_{ii}^r`. -/
theorem signedInner_meanCurvatureVec_normal {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (r : Fin k) :
    signedInner ε (meanCurvatureVec η e hCoeff) (e (Fin.natAdd n r)) =
      (1 / (n : ℝ)) * ∑ i : Fin n, η (Fin.castAdd k i) * hCoeff i i r := by
  rw [meanCurvatureVec_def, signedInner_smul_left, signedInner_sum_left]
  refine congr_arg ((1 / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [signedInner_smul_left, signedInner_secondFFVec_normal he]

/-- Orthogonality `⟨H, e_j⟩_ε = 0` of `PseudoEuclidean.meanCurvatureVec` against every tangent
frame vector `e_j`. -/
theorem signedInner_meanCurvatureVec_tangent {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (he : IsPseudoOrthonormalFrame ε η e)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) (j : Fin n) :
    signedInner ε (meanCurvatureVec η e hCoeff) (e (Fin.castAdd k j)) = 0 := by
  rw [meanCurvatureVec_def, signedInner_smul_left, signedInner_sum_left]
  have hsum : ∑ i : Fin n,
      signedInner ε (η (Fin.castAdd k i) • secondFFVec η e hCoeff i i) (e (Fin.castAdd k j)) =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [signedInner_smul_left, signedInner_secondFFVec_tangent he, mul_zero]
  rw [hsum, mul_zero]

/-- Minimality condition `∀ r, ∑ i, η_i * h_{ii}^r = 0` on the second fundamental form
coefficients `hCoeff` with respect to causal signs `η`. -/
def IsMinimalSecondFF {n k : ℕ} (η : Fin (n + k) → ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) : Prop :=
  ∀ r : Fin k, ∑ i : Fin n, η (Fin.castAdd k i) * hCoeff i i r = 0

/-- Definitional unfolding of `PseudoEuclidean.IsMinimalSecondFF`. -/
theorem isMinimalSecondFF_def {n k : ℕ} (η : Fin (n + k) → ℝ)
    (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    IsMinimalSecondFF η hCoeff =
      (∀ r : Fin k, ∑ i : Fin n, η (Fin.castAdd k i) * hCoeff i i r = 0) := by
  rfl

@[simp, grind =] theorem isMinimalSecondFF_iff {n k : ℕ} {η : Fin (n + k) → ℝ}
    {hCoeff : Fin n → Fin n → Fin k → ℝ} :
    IsMinimalSecondFF η hCoeff ↔
      ∀ r : Fin k, ∑ i : Fin n, η (Fin.castAdd k i) * hCoeff i i r = 0 := Iff.rfl

/-- For `n ≠ 0` and a pseudo-orthonormal frame `e`, the mean curvature vector vanishes if and
only if `IsMinimalSecondFF η hCoeff` holds. -/
theorem meanCurvatureVec_eq_zero_iff_isMinimalSecondFF {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {e : Fin (n + k) → Fin (n + k) → ℝ} (hn : n ≠ 0)
    (he : IsPseudoOrthonormalFrame ε η e) (hCoeff : Fin n → Fin n → Fin k → ℝ) :
    meanCurvatureVec η e hCoeff = 0 ↔ IsMinimalSecondFF η hCoeff := by
  rw [isMinimalSecondFF_iff]
  refine ⟨fun hH r ↦ ?_, fun hmin ↦ ?_⟩
  · have hpair := signedInner_meanCurvatureVec_normal he hCoeff r
    rw [hH, signedInner_zero_left] at hpair
    have hn_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn)
    exact (mul_eq_zero.mp hpair.symm).resolve_left hn_ne
  · rw [meanCurvatureVec_eq_sum_normal]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hmin r, mul_zero, zero_smul]

/-- Every totally geodesic second fundamental form satisfies `PseudoEuclidean.IsMinimalSecondFF`
for any causal sign vector `η`. -/
theorem IsTotallyGeodesicSecondFF.isMinimalSecondFF {n k : ℕ} {η : Fin (n + k) → ℝ}
    {hCoeff : Fin n → Fin n → Fin k → ℝ} (htg : IsTotallyGeodesicSecondFF hCoeff) :
    IsMinimalSecondFF η hCoeff := by
  rw [isMinimalSecondFF_iff]
  intro r
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [isTotallyGeodesicSecondFF_iff.mp htg i i r, mul_zero]

end MeanCurvature

/-! ### Orthogonal-Parameterization Adapted Moving Frames -/

section OrthogonalAdaptedFrame

/-- Pointwise adapted pseudo-orthonormal moving frame `(D, e)` at `x : Fin n → ℝ` for an
orthogonally parameterized submanifold `Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ`: `e x` is
`(ε, η)`-orthonormal, each scale factor `D x i` is positive, and `∂_i Ψ(x) = D_i(x) • e_i(x)`. -/
def IsOrthogonalAdaptedFrameAt {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ) (D : (Fin n → ℝ) → Fin n → ℝ)
    (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ) (x : Fin n → ℝ) : Prop :=
  IsPseudoOrthonormalFrame ε η (e x) ∧ (∀ i : Fin n, 0 < D x i) ∧
    ∀ i : Fin n, coordPartial i Ψ x = D x i • e x (Fin.castAdd k i)

/-- Definitional unfolding of `PseudoEuclidean.IsOrthogonalAdaptedFrameAt`. -/
theorem isOrthogonalAdaptedFrameAt_def {n k : ℕ} (ε η : Fin (n + k) → ℝ)
    (Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ) (D : (Fin n → ℝ) → Fin n → ℝ)
    (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ) (x : Fin n → ℝ) :
    IsOrthogonalAdaptedFrameAt ε η Ψ D e x =
      (IsPseudoOrthonormalFrame ε η (e x) ∧ (∀ i : Fin n, 0 < D x i) ∧
        ∀ i : Fin n, coordPartial i Ψ x = D x i • e x (Fin.castAdd k i)) := by rfl

@[simp, grind =] theorem isOrthogonalAdaptedFrameAt_iff {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {x : Fin n → ℝ} :
    IsOrthogonalAdaptedFrameAt ε η Ψ D e x ↔
      IsPseudoOrthonormalFrame ε η (e x) ∧ (∀ i : Fin n, 0 < D x i) ∧
        ∀ i : Fin n, coordPartial i Ψ x = D x i • e x (Fin.castAdd k i) := Iff.rfl

section Projections

variable {n k : ℕ} {ε η : Fin (n + k) → ℝ} {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ}
  {D : (Fin n → ℝ) → Fin n → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
  {x : Fin n → ℝ}

/-- Pseudo-orthonormality of `e x` extracted from `IsOrthogonalAdaptedFrameAt`. -/
theorem IsOrthogonalAdaptedFrameAt.isPseudoOrthonormalFrame
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) :
    IsPseudoOrthonormalFrame ε η (e x) := h.1

/-- Strict positivity `0 < D x i` of coordinate scale factors in an orthogonal adapted frame. -/
theorem IsOrthogonalAdaptedFrameAt.scale_pos
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) (i : Fin n) :
    0 < D x i := h.2.1 i

/-- Nonvanishing `D x i ≠ 0` of coordinate scale factors in an orthogonal adapted frame. -/
theorem IsOrthogonalAdaptedFrameAt.scale_ne_zero
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) (i : Fin n) :
    D x i ≠ 0 := (h.scale_pos i).ne'

/-- Coordinate tangent alignment `∂_i Ψ(x) = D_i(x) • e_i(x)`. -/
theorem IsOrthogonalAdaptedFrameAt.coordPartial_eq
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) (i : Fin n) :
    coordPartial i Ψ x = D x i • e x (Fin.castAdd k i) := h.2.2 i

/-- Normalized tangent vector formula `e_i(x) = D_i(x)⁻¹ • ∂_i Ψ(x)`. -/
theorem IsOrthogonalAdaptedFrameAt.tangent_eq
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) (i : Fin n) :
    e x (Fin.castAdd k i) = (D x i)⁻¹ • coordPartial i Ψ x := by
  rw [h.coordPartial_eq i, inv_smul_smul₀ (h.scale_ne_zero i)]

/-- Diagonal metric matrix `g(x) = diag(η_0 D_0(x)^2, ..., η_{n-1} D_{n-1}(x)^2)` of an
orthogonally parameterized submanifold with adapted moving frame `(D, e)`. -/
theorem firstFundForm_eq_diagonal_of_isOrthogonalAdaptedFrameAt
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) :
    firstFundForm ε Ψ x = Matrix.diagonal fun i ↦ η (Fin.castAdd k i) * (D x i) ^ 2 := by
  ext i j
  rw [firstFundForm_apply, h.coordPartial_eq i, h.coordPartial_eq j, signedInner_smul_left,
    signedInner_smul_right, h.isPseudoOrthonormalFrame.signedInner_eq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    ring
  · have hcast : Fin.castAdd k i ≠ Fin.castAdd k j := fun hc ↦ hij (Fin.castAdd_inj.mp hc)
    simp [hij, hcast]

/-- Determinant `det g(x) = ∏ i, η_i * D_i(x)^2` of the first fundamental form in an orthogonal
adapted frame. -/
theorem det_firstFundForm_of_isOrthogonalAdaptedFrameAt
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) :
    (firstFundForm ε Ψ x).det = ∏ i : Fin n, (η (Fin.castAdd k i) * (D x i) ^ 2) := by
  rw [firstFundForm_eq_diagonal_of_isOrthogonalAdaptedFrameAt h, Matrix.det_diagonal]

/-- Every point admitting an orthogonal adapted moving frame is nondegenerate (`det g(x) ≠ 0`). -/
theorem IsOrthogonalAdaptedFrameAt.isNonDegenerateAt
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) :
    IsNonDegenerateAt ε Ψ x := by
  rw [isNonDegenerateAt_iff, det_firstFundForm_of_isOrthogonalAdaptedFrameAt h]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  exact mul_ne_zero (h.isPseudoOrthonormalFrame.isCausalSignVec.ne_zero _)
    (pow_ne_zero 2 (h.scale_ne_zero i))

private lemma castAdd_ne_natAdd {n k : ℕ} (i : Fin n) (r : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd n r := by
  intro hEq
  have hval : (Fin.castAdd k i : ℕ) = (Fin.natAdd n r : ℕ) := congr_arg Fin.val hEq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- Each normal frame field `y ↦ e y (Fin.natAdd n r)` of an orthogonal adapted frame is a
pointwise unit normal to `Ψ` at `x`. -/
theorem IsOrthogonalAdaptedFrameAt.isUnitNormalAt
    (h : IsOrthogonalAdaptedFrameAt ε η Ψ D e x) (r : Fin k) :
    IsUnitNormalAt ε Ψ (fun y ↦ e y (Fin.natAdd n r)) x := by
  rw [isUnitNormalAt_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [h.isPseudoOrthonormalFrame.signedInner_self,
      h.isPseudoOrthonormalFrame.isCausalSignVec.sq_eq_one]
  · rw [h.coordPartial_eq i, signedInner_smul_left,
      h.isPseudoOrthonormalFrame.signedInner_of_ne (castAdd_ne_natAdd i r), mul_zero]

end Projections

end OrthogonalAdaptedFrame

/-! ### Parametric Cartan Connection, Second Fundamental Form and Chain-Rule Reduction -/

section ParametricConnection

/-- Normalized directional derivative `e_i(F)(x) = D_i(x)⁻¹ • ∂_i F(x)` of an ambient-valued
map `F : (Fin n → ℝ) → Fin m → ℝ` along the `i`-th rescaled coordinate vector field. -/
noncomputable def frameDirDeriv {n m : ℕ} (D : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n)
    (F : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  (D x i)⁻¹ • coordPartial i F x

/-- Definitional unfolding of `PseudoEuclidean.frameDirDeriv`. -/
theorem frameDirDeriv_def {n m : ℕ} (D : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n)
    (F : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    frameDirDeriv D i F x = (D x i)⁻¹ • coordPartial i F x := by rfl

@[simp, grind =] theorem frameDirDeriv_apply {n m : ℕ} (D : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n)
    (F : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) (a : Fin m) :
    frameDirDeriv D i F x a = (D x i)⁻¹ * coordPartial i F x a := by rfl

/-- Parametric Cartan connection matrix `ω_a^b(e_i)(x) = ⟨D_i(x)⁻¹ ∂_i e_a(x), e_b(x)⟩_ε`
evaluated along the `i`-th normalized coordinate vector field at `x`. -/
noncomputable def paramConnMatrix {n k : ℕ} (ε : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : Matrix (Fin (n + k)) (Fin (n + k)) ℝ :=
  Matrix.of fun a b ↦ signedInner ε (frameDirDeriv D i (fun y ↦ e y a) x) (e x b)

/-- Definitional unfolding of `PseudoEuclidean.paramConnMatrix`. -/
theorem paramConnMatrix_def {n k : ℕ} (ε : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    paramConnMatrix ε D e i x =
      Matrix.of fun a b ↦ signedInner ε (frameDirDeriv D i (fun y ↦ e y a) x) (e x b) := by rfl

@[simp, grind =] theorem paramConnMatrix_apply {n k : ℕ} (ε : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (a b : Fin (n + k)) :
    paramConnMatrix ε D e i x a b =
      signedInner ε (frameDirDeriv D i (fun y ↦ e y a) x) (e x b) := by rfl

/-- Differentiating the pseudo-orthonormality identities along the `i`-th coordinate slice shows
that `paramConnMatrix ε D e i x` is skew-symmetric (`ω a b + ω b a = 0`). -/
theorem isSkewConnectionMatrix_paramConnMatrix {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    (D : (Fin n → ℝ) → Fin n → ℝ) {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {i : Fin n} {x : Fin n → ℝ}
    (horth : ∀ᶠ t in nhds (x i), IsPseudoOrthonormalFrame ε η (e (Function.update x i t)))
    (hdiff : ∀ a : Fin (n + k),
      DifferentiableAt ℝ (fun t ↦ e (Function.update x i t) a) (x i)) :
    IsSkewConnectionMatrix (paramConnMatrix ε D e i x) := by
  rw [isSkewConnectionMatrix_iff]
  intro a b
  have hu : HasDerivAt (fun t ↦ e (Function.update x i t) a)
      (coordPartial i (fun y ↦ e y a) x) (x i) := (hdiff a).hasDerivAt
  have hv : HasDerivAt (fun t ↦ e (Function.update x i t) b)
      (coordPartial i (fun y ↦ e y b) x) (x i) := (hdiff b).hasDerivAt
  have hconst_ev : (fun t ↦ signedInner ε (e (Function.update x i t) a)
      (e (Function.update x i t) b)) =ᶠ[nhds (x i)]
      fun _ ↦ if a = b then η a else 0 :=
    horth.mono fun t ht ↦ ht.signedInner_eq a b
  have hzero : HasDerivAt (fun t ↦ signedInner ε (e (Function.update x i t) a)
      (e (Function.update x i t) b)) 0 (x i) :=
    (hasDerivAt_const (x i) (if a = b then η a else 0)).congr_of_eventuallyEq hconst_ev
  have hsum := (hasDerivAt_signedInner ε hu hv).unique hzero
  simp only [Function.update_eq_self] at hsum
  rw [paramConnMatrix_apply, paramConnMatrix_apply, frameDirDeriv_def, frameDirDeriv_def,
    signedInner_smul_left, signedInner_smul_left, signedInner_comm ε _ (e x a)]
  linear_combination (D x i)⁻¹ * hsum

/-- Ambient frame expansion `∑ b, (η b * ω_a^b(e_i)) • e_b = D_i(x)⁻¹ • ∂_i e_a(x)` of the
normalized directional derivative of `e_a` when `ε` is causal and `e x` is `(ε, η)`-orthonormal. -/
theorem frameCovDerivVec_paramConnMatrix {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    (D : (Fin n → ℝ) → Fin n → ℝ) {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    (i : Fin n) {x : Fin n → ℝ} (hε : IsCausalSignVec ε)
    (he : IsPseudoOrthonormalFrame ε η (e x)) (a : Fin (n + k)) :
    frameCovDerivVec η (e x) (paramConnMatrix ε D e i x) a =
      frameDirDeriv D i (fun y ↦ e y a) x := by
  symm
  rw [eq_sum_dualOneForm_smul hε he (frameDirDeriv D i (fun y ↦ e y a) x), frameCovDerivVec_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dualOneForm_apply, paramConnMatrix_apply]

/-- Parametric second fundamental form coefficient `h_{ij}^{n+r}(x) = ω_j^{n+r}(e_i)(x)`
extracted from the tangent-normal block of `PseudoEuclidean.paramConnMatrix`. -/
noncomputable def paramSecondFFCoeff {n k : ℕ} (ε : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) (r : Fin k) : ℝ :=
  paramConnMatrix ε D e i x (Fin.castAdd k j) (Fin.natAdd n r)

/-- Definitional unfolding of `PseudoEuclidean.paramSecondFFCoeff`. -/
theorem paramSecondFFCoeff_def {n k : ℕ} (ε : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) (r : Fin k) :
    paramSecondFFCoeff ε D e x i j r =
      paramConnMatrix ε D e i x (Fin.castAdd k j) (Fin.natAdd n r) := by rfl

@[simp, grind =] theorem paramSecondFFCoeff_apply {n k : ℕ} (ε : Fin (n + k) → ℝ)
    (D : (Fin n → ℝ) → Fin n → ℝ) (e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) (r : Fin k) :
    paramSecondFFCoeff ε D e x i j r =
      signedInner ε (frameDirDeriv D i (fun y ↦ e y (Fin.castAdd k j)) x)
        (e x (Fin.natAdd n r)) := by rfl

/-- Chain-rule reduction (`HasDerivAt` version) expressing the moving-frame second fundamental
form coefficient `h_{ij}^{n+r}(x)` directly in terms of the coordinate second partial
`∂_i ∂_j Ψ(x)` and scale factors `D_i(x) * D_j(x)`:
`paramSecondFFCoeff ε D e x i j r = ⟨∂_i ∂_j Ψ(x), e_{n+r}(x)⟩_ε / (D_i(x) * D_j(x))`. -/
theorem paramSecondFFCoeff_eq_of_hasDerivAt {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {x : Fin n → ℝ} {i j : Fin n}
    {d' : ℝ} {e' : Fin (n + k) → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e x)
    (hslice : (fun t ↦ coordPartial j Ψ (Function.update x i t)) =ᶠ[nhds (x i)]
      fun t ↦ D (Function.update x i t) j • e (Function.update x i t) (Fin.castAdd k j))
    (hD : HasDerivAt (fun t ↦ D (Function.update x i t) j) d' (x i))
    (he : HasDerivAt (fun t ↦ e (Function.update x i t) (Fin.castAdd k j)) e' (x i))
    (r : Fin k) :
    paramSecondFFCoeff ε D e x i j r =
      signedInner ε (secondPartial i j Ψ x) (e x (Fin.natAdd n r)) / (D x i * D x j) := by
  have hprod : HasDerivAt
      (fun t ↦ D (Function.update x i t) j • e (Function.update x i t) (Fin.castAdd k j))
      (d' • e x (Fin.castAdd k j) + D x j • e') (x i) := by
    have hmul := hD.fun_smul he
    rw [Function.update_eq_self] at hmul
    rwa [add_comm (d' • e x (Fin.castAdd k j))]
  have hsec : secondPartial i j Ψ x = d' • e x (Fin.castAdd k j) + D x j • e' :=
    (hprod.congr_of_eventuallyEq hslice).secondPartial_eq
  have he_part : coordPartial i (fun y ↦ e y (Fin.castAdd k j)) x = e' := he.coordPartial_eq
  have horth : signedInner ε (e x (Fin.castAdd k j)) (e x (Fin.natAdd n r)) = 0 :=
    hframe.isPseudoOrthonormalFrame.signedInner_of_ne (castAdd_ne_natAdd j r)
  have hinner : signedInner ε (secondPartial i j Ψ x) (e x (Fin.natAdd n r)) =
      D x j * signedInner ε e' (e x (Fin.natAdd n r)) := by
    rw [hsec, signedInner_add_left, signedInner_smul_left, signedInner_smul_left, horth, mul_zero,
      zero_add]
  have hDi : D x i ≠ 0 := hframe.scale_ne_zero i
  have hDj : D x j ≠ 0 := hframe.scale_ne_zero j
  rw [paramSecondFFCoeff_apply, frameDirDeriv_def, he_part, signedInner_smul_left, hinner]
  field_simp

private lemma tendsto_update_nhds' {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (fun t : ℝ ↦ Function.update x i t) (nhds (x i)) (nhds x) := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update x i t) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [hji] using continuous_const
  simpa [Function.update_eq_self] using hcont.tendsto (x i)

/-- Neighborhood `DifferentiableAt` wrapper reducing `PseudoEuclidean.paramSecondFFCoeff` to
`⟨∂_i ∂_j Ψ(x), e_{n+r}(x)⟩_ε / (D_i(x) * D_j(x))` when `(D, e)` is an orthogonal adapted frame
near `x`. -/
theorem paramSecondFFCoeff_eq_signedInner_secondPartial {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {x : Fin n → ℝ} {i j : Fin n}
    (hframe : ∀ᶠ y in nhds x, IsOrthogonalAdaptedFrameAt ε η Ψ D e y)
    (hD : DifferentiableAt ℝ (fun t ↦ D (Function.update x i t) j) (x i))
    (he : DifferentiableAt ℝ (fun t ↦ e (Function.update x i t) (Fin.castAdd k j)) (x i))
    (r : Fin k) :
    paramSecondFFCoeff ε D e x i j r =
      signedInner ε (secondPartial i j Ψ x) (e x (Fin.natAdd n r)) / (D x i * D x j) := by
  have hslice : (fun t ↦ coordPartial j Ψ (Function.update x i t)) =ᶠ[nhds (x i)]
      fun t ↦ D (Function.update x i t) j • e (Function.update x i t) (Fin.castAdd k j) :=
    ((tendsto_update_nhds' x i).eventually hframe).mono fun _ ht ↦ ht.coordPartial_eq j
  exact paramSecondFFCoeff_eq_of_hasDerivAt hframe.self_of_nhds hslice hD.hasDerivAt
    he.hasDerivAt r

private lemma hasDerivAt_update_single {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update y i t) (Pi.single i 1) (y i) := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (y j) :=
      ((hasFDerivAt_id (y j)).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl))
    simpa [Function.update_self, Pi.single_eq_same] using hid
  · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const (y i) (y j)

private lemma coordPartial_eq_fderiv_single {n m : ℕ} {F : (Fin n → ℝ) → Fin m → ℝ}
    {y : Fin n → ℝ} (hF : DifferentiableAt ℝ F y) (i : Fin n) :
    coordPartial i F y = fderiv ℝ F y (Pi.single i 1) := by
  have hF' : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    simpa [Function.update_eq_self] using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (y i) (hasDerivAt_update_single y i)).coordPartial_eq

/-- Symmetry of mixed coordinate second partials `∂_i ∂_j Ψ(x) = ∂_j ∂_i Ψ(x)` (Schwarz's
theorem) for any `C^2` map `Ψ : (Fin n → ℝ) → Fin m → ℝ` at `x`. -/
theorem secondPartial_comm_of_contDiffAt {n m : ℕ} {Ψ : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ x) (i j : Fin n) :
    secondPartial i j Ψ x = secondPartial j i Ψ x := by
  have hΨ_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ Ψ y :=
    (hΨ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eval_second : ∀ p q : Fin n,
      secondPartial p q Ψ x = fderiv ℝ (fderiv ℝ Ψ) x (Pi.single p 1) (Pi.single q 1) := by
    intro p q
    have hev : coordPartial q Ψ =ᶠ[nhds x] fun y ↦ fderiv ℝ Ψ y (Pi.single q 1) :=
      hΨ_nhds.mono fun y hy ↦ coordPartial_eq_fderiv_single hy q
    rw [secondPartial_def, coordPartial_congr_of_nhds hev]
    let L : ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single q 1)
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ Ψ y (Pi.single q 1))
        (L.comp (fderiv ℝ (fderiv ℝ Ψ) x)) x :=
      L.hasFDerivAt.comp x hfderiv_diff.hasFDerivAt
    rw [coordPartial_eq_fderiv_single hcomp.differentiableAt p, hcomp.fderiv]
    rfl
  rw [eval_second i j, eval_second j i]
  exact (hΨ.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Symmetry `h_{ij}^{n+r}(x) = h_{ji}^{n+r}(x)` of `PseudoEuclidean.paramSecondFFCoeff` for a
`C^2` submanifold `Ψ` equipped with a slice-differentiable orthogonal adapted frame near `x`. -/
theorem isSymmetricSecondFF_paramSecondFFCoeff {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {x : Fin n → ℝ}
    (hframe : ∀ᶠ y in nhds x, IsOrthogonalAdaptedFrameAt ε η Ψ D e y)
    (hD : ∀ i j : Fin n, DifferentiableAt ℝ (fun t ↦ D (Function.update x i t) j) (x i))
    (he : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun t ↦ e (Function.update x i t) (Fin.castAdd k j)) (x i))
    (hΨ : ContDiffAt ℝ 2 Ψ x) :
    IsSymmetricSecondFF (paramSecondFFCoeff ε D e x) := by
  rw [isSymmetricSecondFF_iff]
  intro i j r
  rw [paramSecondFFCoeff_eq_signedInner_secondPartial hframe (hD i j) (he i j) r,
    paramSecondFFCoeff_eq_signedInner_secondPartial hframe (hD j i) (he j i) r,
    secondPartial_comm_of_contDiffAt hΨ i j, mul_comm (D x i) (D x j)]

/-- Extrinsic Gaussian curvature formula
`K(x) = η_0 η_1 (η_2 (h_{00}^0 h_{11}^0 - (h_{01}^0)^2) + η_3 (h_{00}^1 h_{11}^1 - (h_{01}^1)^2))`
of a parameterized surface (`n = 2, k = 2`) in a four-dimensional pseudo-Euclidean space. -/
noncomputable def paramSurfaceGaussCurv (ε η : Fin 4 → ℝ)
    (D : (Fin 2 → ℝ) → Fin 2 → ℝ) (e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  η 0 * η 1 *
    (η 2 * (paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 0 0 *
        paramSecondFFCoeff (n := 2) (k := 2) ε D e x 1 1 0 -
        paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 1 0 ^ 2) +
      η 3 * (paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 0 1 *
        paramSecondFFCoeff (n := 2) (k := 2) ε D e x 1 1 1 -
        paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 1 1 ^ 2))

/-- Definitional unfolding of `PseudoEuclidean.paramSurfaceGaussCurv`. -/
theorem paramSurfaceGaussCurv_def (ε η : Fin 4 → ℝ)
    (D : (Fin 2 → ℝ) → Fin 2 → ℝ) (e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 2 → ℝ) :
    paramSurfaceGaussCurv ε η D e x =
      η 0 * η 1 *
        (η 2 * (paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 0 0 *
            paramSecondFFCoeff (n := 2) (k := 2) ε D e x 1 1 0 -
            paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 1 0 ^ 2) +
          η 3 * (paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 0 1 *
            paramSecondFFCoeff (n := 2) (k := 2) ε D e x 1 1 1 -
            paramSecondFFCoeff (n := 2) (k := 2) ε D e x 0 1 1 ^ 2)) := by rfl

/-- Identification of the Gauss-equation intrinsic surface Gaussian curvature
`surfaceGaussianCurvature` with `paramSurfaceGaussCurv` for a surface (`n = 2, k = 2`) in a
four-dimensional pseudo-Euclidean space. -/
theorem surfaceGaussianCurvature_eq_paramSurfaceGaussCurv {ε η : Fin 4 → ℝ}
    {D : (Fin 2 → ℝ) → Fin 2 → ℝ} {e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 2 → ℝ}
    (he : IsPseudoOrthonormalFrame ε η (e x))
    {curv : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {h : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hgauss : SatisfiesGaussEq (signedInner ε) (signedInner ε) curv h)
    (hsym : IsSymmetricSecondFF (paramSecondFFCoeff (n := 2) (k := 2) ε D e x))
    (hh : ∀ i j : Fin 2, h (e x (Fin.castAdd 2 i)) (e x (Fin.castAdd 2 j)) =
      secondFFVec (n := 2) (k := 2) η (e x)
        (paramSecondFFCoeff (n := 2) (k := 2) ε D e x) i j) :
    surfaceGaussianCurvature (signedInner ε) curv (η 0) (η 1) (e x 0) (e x 1) =
      paramSurfaceGaussCurv ε η D e x := by
  have hEq := surfaceGaussianCurvature_secondFFVec_fin2 (k := 2) he hgauss hsym hh
  rw [Fin.sum_univ_two] at hEq
  exact hEq

end ParametricConnection

/-! ### Non-Vacuity Witnesses in Neutral Four-Space -/

section NonVacuity

/-- Existence of a minimal second fundamental form in neutral four-space `E_2^4` (`e42Sign`)
that is not totally geodesic. -/
theorem exists_isMinimalSecondFF_not_totallyGeodesic :
    ∃ hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ,
      IsMinimalSecondFF e42Sign hCoeff ∧ ¬ IsTotallyGeodesicSecondFF hCoeff := by
  refine ⟨fun i j r ↦ if r = 0 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
    else 0, ?_, ?_⟩
  · rw [isMinimalSecondFF_iff]
    intro r
    fin_cases r <;> simp [Fin.sum_univ_two]
  · rw [isTotallyGeodesicSecondFF_iff]
    intro hall
    have h00 := hall 0 0 0
    norm_num at h00

/-- Negative non-tautology witness: there exists a second fundamental form in `E_2^4` that is
not minimal with respect to `e42Sign`. -/
theorem exists_not_isMinimalSecondFF :
    ∃ hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ, ¬ IsMinimalSecondFF e42Sign hCoeff := by
  refine ⟨fun _ _ _ ↦ 1, ?_⟩
  rw [isMinimalSecondFF_iff]
  intro hmin
  have h0 := hmin 0
  simp [Fin.sum_univ_two] at h0

/-- Negative non-tautology witness for `PseudoEuclidean.IsOrthogonalAdaptedFrameAt` in `E_2^4`. -/
theorem exists_not_isOrthogonalAdaptedFrameAt :
    ∃ (Ψ : (Fin 2 → ℝ) → Fin 4 → ℝ) (D : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 2 → ℝ),
      ¬ IsOrthogonalAdaptedFrameAt (n := 2) (k := 2) e42Sign e42Sign Ψ D e x := by
  refine ⟨0, 0, 0, 0, fun h ↦ ?_⟩
  have hpos := h.scale_pos 0
  simp at hpos

private noncomputable def lorentzCylinder (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos (x 0), Real.sin (x 0), x 1, 0]

private def lorentzCylinderSign : Fin 4 → ℝ := ![1, -1, 1, -1]

private noncomputable def lorentzCylinderFrame (x : Fin 2 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-Real.sin (x 0), Real.cos (x 0), 0, 0],
    ![0, 0, 1, 0],
    ![Real.cos (x 0), Real.sin (x 0), 0, 0],
    ![0, 0, 0, 1]]

private lemma isCausalSignVec_lorentzCylinderSign : IsCausalSignVec lorentzCylinderSign := by
  intro a
  fin_cases a <;> norm_num [lorentzCylinderSign]

private lemma isPseudoOrthonormalFrame_lorentzCylinderFrame (x : Fin 2 → ℝ) :
    IsPseudoOrthonormalFrame e42Sign lorentzCylinderSign (lorentzCylinderFrame x) := by
  refine ⟨isCausalSignVec_lorentzCylinderSign, fun a b ↦ ?_⟩
  have htrig : Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 0)
  fin_cases a <;> fin_cases b <;>
    simp [lorentzCylinderFrame, lorentzCylinderSign, signedInner_apply, Fin.sum_univ_four] <;>
    nlinarith [htrig]

private lemma hasDerivAt_lorentzCylinder_zero (x : Fin 2 → ℝ) :
    HasDerivAt (fun t ↦ lorentzCylinder (Function.update x 0 t))
      (lorentzCylinderFrame x 0) (x 0) := by
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  fin_cases a
  · simpa [lorentzCylinder, lorentzCylinderFrame] using Real.hasDerivAt_cos (x 0)
  · simpa [lorentzCylinder, lorentzCylinderFrame] using Real.hasDerivAt_sin (x 0)
  · simpa [lorentzCylinder, lorentzCylinderFrame] using hasDerivAt_const (x 0) (x 1)
  · simpa [lorentzCylinder, lorentzCylinderFrame] using hasDerivAt_const (x 0) (0 : ℝ)

private lemma hasDerivAt_lorentzCylinder_one (x : Fin 2 → ℝ) :
    HasDerivAt (fun t ↦ lorentzCylinder (Function.update x 1 t))
      (lorentzCylinderFrame x 1) (x 1) := by
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  fin_cases a
  · simpa [lorentzCylinder, lorentzCylinderFrame] using hasDerivAt_const (x 1) (Real.cos (x 0))
  · simpa [lorentzCylinder, lorentzCylinderFrame] using hasDerivAt_const (x 1) (Real.sin (x 0))
  · have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (x 1) :=
      ((hasFDerivAt_id (x 1)).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl))
    simpa [lorentzCylinder, lorentzCylinderFrame] using hid
  · simpa [lorentzCylinder, lorentzCylinderFrame] using hasDerivAt_const (x 1) (0 : ℝ)

private lemma isOrthogonalAdaptedFrameAt_lorentzCylinder (x : Fin 2 → ℝ) :
    IsOrthogonalAdaptedFrameAt (n := 2) (k := 2) e42Sign lorentzCylinderSign lorentzCylinder
      (fun _ _ ↦ 1) lorentzCylinderFrame x := by
  refine ⟨isPseudoOrthonormalFrame_lorentzCylinderFrame x, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
  fin_cases i
  · simpa using (hasDerivAt_lorentzCylinder_zero x).coordPartial_eq
  · simpa using (hasDerivAt_lorentzCylinder_one x).coordPartial_eq

private lemma coordPartial_lorentzCylinderFrame_zero_zero (x : Fin 2 → ℝ) :
    coordPartial 0 (fun y ↦ lorentzCylinderFrame y 0) x = -lorentzCylinderFrame x 2 := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a
  · simpa [lorentzCylinderFrame] using (Real.hasDerivAt_sin (x 0)).fun_neg
  · simpa [lorentzCylinderFrame] using Real.hasDerivAt_cos (x 0)
  · simpa [lorentzCylinderFrame] using hasDerivAt_const (x 0) (0 : ℝ)
  · simpa [lorentzCylinderFrame] using hasDerivAt_const (x 0) (0 : ℝ)

private lemma coordPartial_lorentzCylinderFrame_one_one (x : Fin 2 → ℝ) :
    coordPartial 1 (fun y ↦ lorentzCylinderFrame y 1) x = 0 := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  fin_cases a <;>
    simpa [lorentzCylinderFrame] using hasDerivAt_const (x 1) _

/-- Concrete smooth Lorentzian cylinder `(cos s, sin s, t, 0)` in neutral four-space `E_2^4`
(`e42Sign`) admitting a global orthogonal adapted moving frame with nonzero mean curvature vector
`H(x) = (-1 / 2) • e_2(x) ≠ 0` at every point `x : Fin 2 → ℝ`. -/
theorem exists_orthogonalAdaptedFrame_meanCurvatureVec_ne_zero :
    ∃ (η : Fin 4 → ℝ) (Ψ : (Fin 2 → ℝ) → Fin 4 → ℝ)
      (D : (Fin 2 → ℝ) → Fin 2 → ℝ) (e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ),
      ContDiff ℝ ∞ Ψ ∧
      (∀ x : Fin 2 → ℝ, IsOrthogonalAdaptedFrameAt (n := 2) (k := 2) e42Sign η Ψ D e x) ∧
      ∀ x : Fin 2 → ℝ,
        meanCurvatureVec (n := 2) (k := 2) η (e x)
          (paramSecondFFCoeff (n := 2) (k := 2) e42Sign D e x) =
            (-1 / 2 : ℝ) • e x 2 ∧
        meanCurvatureVec (n := 2) (k := 2) η (e x)
          (paramSecondFFCoeff (n := 2) (k := 2) e42Sign D e x) ≠ 0 := by
  refine ⟨lorentzCylinderSign, lorentzCylinder, fun _ _ ↦ 1, lorentzCylinderFrame, ?_,
    isOrthogonalAdaptedFrameAt_lorentzCylinder, fun x ↦ ?_⟩
  · refine contDiff_pi.mpr fun a ↦ ?_
    fin_cases a
    · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
    · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
    · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
    · exact contDiff_const
  · have horth := isPseudoOrthonormalFrame_lorentzCylinderFrame x
    have h000 : paramSecondFFCoeff (n := 2) (k := 2) e42Sign (fun _ _ ↦ 1)
        lorentzCylinderFrame x 0 0 0 = -1 := by
      rw [paramSecondFFCoeff_apply, frameDirDeriv_def]
      change signedInner e42Sign ((1 : ℝ)⁻¹ • coordPartial 0 (fun y ↦ lorentzCylinderFrame y 0) x)
        (lorentzCylinderFrame x 2) = -1
      rw [inv_one, one_smul, coordPartial_lorentzCylinderFrame_zero_zero, signedInner_neg_left,
        horth.signedInner_self 2]
      norm_num [lorentzCylinderSign]
    have h001 : paramSecondFFCoeff (n := 2) (k := 2) e42Sign (fun _ _ ↦ 1)
        lorentzCylinderFrame x 0 0 1 = 0 := by
      rw [paramSecondFFCoeff_apply, frameDirDeriv_def]
      change signedInner e42Sign ((1 : ℝ)⁻¹ • coordPartial 0 (fun y ↦ lorentzCylinderFrame y 0) x)
        (lorentzCylinderFrame x 3) = 0
      rw [inv_one, one_smul, coordPartial_lorentzCylinderFrame_zero_zero, signedInner_neg_left,
        horth.signedInner_of_ne (by decide), neg_zero]
    have h110 : paramSecondFFCoeff (n := 2) (k := 2) e42Sign (fun _ _ ↦ 1)
        lorentzCylinderFrame x 1 1 0 = 0 := by
      rw [paramSecondFFCoeff_apply, frameDirDeriv_def]
      change signedInner e42Sign ((1 : ℝ)⁻¹ • coordPartial 1 (fun y ↦ lorentzCylinderFrame y 1) x)
        (lorentzCylinderFrame x 2) = 0
      rw [inv_one, one_smul, coordPartial_lorentzCylinderFrame_one_one, signedInner_zero_left]
    have h111 : paramSecondFFCoeff (n := 2) (k := 2) e42Sign (fun _ _ ↦ 1)
        lorentzCylinderFrame x 1 1 1 = 0 := by
      rw [paramSecondFFCoeff_apply, frameDirDeriv_def]
      change signedInner e42Sign ((1 : ℝ)⁻¹ • coordPartial 1 (fun y ↦ lorentzCylinderFrame y 1) x)
        (lorentzCylinderFrame x 3) = 0
      rw [inv_one, one_smul, coordPartial_lorentzCylinderFrame_one_one, signedInner_zero_left]
    have hH : meanCurvatureVec (n := 2) (k := 2) lorentzCylinderSign (lorentzCylinderFrame x)
        (paramSecondFFCoeff (n := 2) (k := 2) e42Sign (fun _ _ ↦ 1) lorentzCylinderFrame x) =
        (-1 / 2 : ℝ) • lorentzCylinderFrame x 2 := by
      rw [meanCurvatureVec_fin2_fin2, h000, h001, h110, h111]
      ext a
      simp only [lorentzCylinderSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨hH, ?_⟩
    rw [hH]
    intro hzero
    have hpair : signedInner e42Sign ((-1 / 2 : ℝ) • lorentzCylinderFrame x 2)
        (lorentzCylinderFrame x 2) = 0 := by
      rw [hzero, signedInner_zero_left]
    rw [signedInner_smul_left, horth.signedInner_self 2] at hpair
    norm_num [lorentzCylinderSign] at hpair

end NonVacuity

end PseudoEuclidean
