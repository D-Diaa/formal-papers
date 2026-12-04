module

public import PaperLib.Analysis.Matrix.Cholesky

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Weighted Quadratic Norms, Stretching Factors, and Discrete MVT Enclosures

For real matrices $M \in M_{\iota \times \iota}(\mathbb{R})$ acting on $\ell^2(\iota, \mathbb{R})$,
this module develops weighted quadratic norms $\|x\|_M = \sqrt{\langle x, M x \rangle}$,
ellipsoidal closed balls $B_M(x_0, r)$, two-metric stretching factors
$\Lambda(A_0, A_1, F) = \|A_1 F A_0^{-1}\|_{2 \to 2}$, stretching Gram matrices
$G(A_0, M_1, F) = (A_0^{\mathsf{T}})^{-1} F^{\mathsf{T}} M_1 F A_0^{-1}$, finite-time Lyapunov
exponents $\mathrm{FTLE}(\Lambda, T) = T^{-1} \ln \Lambda$, and discrete-time Mean Value Theorem
ellipsoidal ball enclosures for differentiable maps.

## Main declarations

- `Matrix.weightedNorm`, `Matrix.weightedDist`, `Matrix.weightedClosedBall`: weighted quadratic
  norm, distance, and closed ball on `EuclideanSpace ℝ ι`, Gram-factor bridges, `PosSemidef`
  subadditivity/convexity/nesting, `PosDef` definiteness/compactness, and
  `Matrix.isUnit_choleskyLower_of_posDef`.
- `Matrix.conjugatedDeformation`, `Matrix.stretchingGram`, `Matrix.stretchingFactor`,
  `Matrix.singleMetricStretching`, `Matrix.ftle`: conjugated deformation gradient, stretching Gram
  matrix, two-metric and single-metric stretching factors, finite-time Lyapunov exponent with
  domain-guarded monotonicity, `Matrix.stretchingFactor_eq_sqrt_eigenvalues₀_zero`, and
  Cholesky-factor specializations.
- `Matrix.weightedNorm_sub_le_of_stretchingFactor_le`,
  `Matrix.mem_weightedClosedBall_of_stretchingFactor_le`,
  `Matrix.mem_weightedClosedBall_of_gradientEnclosure`,
  `Matrix.mem_weightedClosedBall_of_sqrt_eigenvalues₀_stretchingGram_le`,
  `Matrix.mem_weightedClosedBall_of_posDef_of_stretchingFactor_le`,
  `Matrix.mem_weightedClosedBall_of_posDef_of_sqrt_eigenvalues₀_le`: discrete-time MVT ball
  enclosures in factor, gradient-enclosure, Gram-eigenvalue, and `PosDef` Cholesky forms.
- `Matrix.weightedNorm_separation_fin_two`, `Matrix.discreteMVT_sharp_witness_fin_two`,
  `Matrix.discreteMVT_singular_counterexample_fin_two`, `Matrix.ftle_stretchingFactor_pos_fin_two`:
  nontrivial `Fin 2` non-vacuity, boundary-attaining sharpness, and `IsUnit`-sharpness witnesses.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Matrix

noncomputable section WeightedQuadraticNorm

/-! ### Weighted Quadratic Norms, Distances, and Ellipsoidal Closed Balls -/

section WeightedNormAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted quadratic norm `√⟪x, M.toEuclideanLin x⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
def weightedNorm (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt ⟪x, M.toEuclideanLin x⟫_ℝ

/-- Unfolded definition of `Matrix.weightedNorm`. -/
theorem weightedNorm_def (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNorm M x = Real.sqrt ⟪x, M.toEuclideanLin x⟫_ℝ := by rfl

/-- The weighted quadratic distance `weightedNorm M (x - y)` induced by `M`. -/
def weightedDist (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) : ℝ := weightedNorm M (x - y)

/-- Unfolded definition of `Matrix.weightedDist`. -/
theorem weightedDist_def (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedDist M x y = weightedNorm M (x - y) := by rfl

/-- The weighted closed ellipsoidal ball `{x | weightedDist M x₀ x ≤ r}`. -/
def weightedClosedBall (M : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    Set (EuclideanSpace ℝ ι) := {x | weightedDist M x₀ x ≤ r}

/-- Unfolded definition of `Matrix.weightedClosedBall`. -/
theorem weightedClosedBall_def (M : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    weightedClosedBall M x₀ r = {x | weightedDist M x₀ x ≤ r} := by rfl

@[simp, grind =]
theorem mem_weightedClosedBall_iff {M : Matrix ι ι ℝ} {x₀ x : EuclideanSpace ℝ ι} {r : ℝ} :
    x ∈ weightedClosedBall M x₀ r ↔ weightedDist M x₀ x ≤ r := by rw [weightedClosedBall_def]; rfl

/-- Nonnegativity of `Matrix.weightedNorm`. -/
theorem weightedNorm_nonneg (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ weightedNorm M x := Real.sqrt_nonneg _

@[simp, grind =]
theorem weightedNorm_zero (M : Matrix ι ι ℝ) : weightedNorm M 0 = 0 := by simp [weightedNorm_def]

@[simp, grind =]
theorem weightedNorm_neg (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNorm M (-x) = weightedNorm M x := by simp [weightedNorm_def]

@[simp, grind =]
theorem weightedNorm_smul (M : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNorm M (c • x) = |c| * weightedNorm M x := by
  rw [weightedNorm_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    show c * (c * ⟪x, M.toEuclideanLin x⟫_ℝ) = c ^ 2 * ⟪x, M.toEuclideanLin x⟫_ℝ by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedNorm_def]

@[simp, grind =]
theorem weightedNorm_one (x : EuclideanSpace ℝ ι) : weightedNorm (1 : Matrix ι ι ℝ) x = ‖x‖ := by
  rw [weightedNorm_def, toEuclideanLin, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M x y

/-- For a positive-semidefinite matrix `M`, `(weightedNorm M x) ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ`. -/
theorem weightedNorm_sq_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ ι) : weightedNorm M x ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [weightedNorm_def, Real.sq_sqrt (by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x.ofLp)]

/-- Under a Gram factorization `Aᵀ * A = M`, `weightedNorm M x = ‖A.toEuclideanLin x‖`. -/
theorem weightedNorm_eq_norm_toEuclideanLin {κ : Type*} [Fintype κ] {A : Matrix κ ι ℝ}
    {M : Matrix ι ι ℝ} (hM : Aᵀ * A = M) (x : EuclideanSpace ℝ ι) :
    weightedNorm M x = ‖A.toEuclideanLin x‖ := by
  rw [weightedNorm_def, ← hM, sqrt_inner_transpose_mul_self_toEuclideanLin]

/-- Under `Aᵀ * A = M`, `weightedDist M x y = dist (A.toEuclideanLin x) (A.toEuclideanLin y)`. -/
theorem weightedDist_eq_dist_toEuclideanLin {κ : Type*} [Fintype κ] {A : Matrix κ ι ℝ}
    {M : Matrix ι ι ℝ} (hM : Aᵀ * A = M) (x y : EuclideanSpace ℝ ι) :
    weightedDist M x y = dist (A.toEuclideanLin x) (A.toEuclideanLin y) := by
  rw [weightedDist_def, weightedNorm_eq_norm_toEuclideanLin hM, map_sub, dist_eq_norm]

/-- Nonnegativity of `Matrix.weightedDist`. -/
theorem weightedDist_nonneg (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    0 ≤ weightedDist M x y := weightedNorm_nonneg M (x - y)

@[simp, grind =]
theorem weightedDist_self (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedDist M x x = 0 := by rw [weightedDist_def, sub_self, weightedNorm_zero]

/-- Symmetry of `Matrix.weightedDist` for every real matrix `M`. -/
theorem weightedDist_comm (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedDist M x y = weightedDist M y x := by
  rw [weightedDist_def, weightedDist_def, ← neg_sub y x, weightedNorm_neg]

@[simp, grind =]
theorem weightedDist_one (x y : EuclideanSpace ℝ ι) :
    weightedDist (1 : Matrix ι ι ℝ) x y = dist x y := by
  rw [weightedDist_def, weightedNorm_one, dist_eq_norm]

/-- Subadditivity of `Matrix.weightedNorm` under a Gram factorization `Aᵀ * A = M`. -/
theorem weightedNorm_add_le_of_transpose_mul_self {κ : Type*} [Fintype κ] {A : Matrix κ ι ℝ}
    {M : Matrix ι ι ℝ} (hM : Aᵀ * A = M) (x y : EuclideanSpace ℝ ι) :
    weightedNorm M (x + y) ≤ weightedNorm M x + weightedNorm M y := by
  simp only [weightedNorm_eq_norm_toEuclideanLin hM, map_add]; exact norm_add_le _ _

/-- Subadditivity of `Matrix.weightedNorm` for every positive-semidefinite matrix `M`. -/
theorem weightedNorm_add_le_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x y : EuclideanSpace ℝ ι) : weightedNorm M (x + y) ≤ weightedNorm M x + weightedNorm M y := by
  obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  exact weightedNorm_add_le_of_transpose_mul_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.symm) x y

/-- Definiteness of `Matrix.weightedNorm` for `M.PosDef`: `weightedNorm M x = 0 ↔ x = 0`. -/
theorem weightedNorm_eq_zero_iff_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {x : EuclideanSpace ℝ ι} : weightedNorm M x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ weightedNorm_zero M⟩
  have hinner : ⟪x, M.toEuclideanLin x⟫_ℝ = 0 := by
    rw [← weightedNorm_sq_of_posSemidef hM.posSemidef, hx]; norm_num
  by_contra hne
  have hpos : 0 < ⟪x, M.toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using
      hM.dotProduct_mulVec_pos (fun h ↦ hne (WithLp.ofLp_injective 2 h))
  exact (hinner ▸ hpos).false

/-- Triangle inequality for `Matrix.weightedDist` for every positive-semidefinite matrix `M`. -/
theorem weightedDist_triangle_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x y z : EuclideanSpace ℝ ι) :
    weightedDist M x z ≤ weightedDist M x y + weightedDist M y z := by
  simp only [weightedDist_def]
  rw [show x - z = (x - y) + (y - z) by abel]
  exact weightedNorm_add_le_of_posSemidef hM (x - y) (y - z)

/-- Definiteness of `Matrix.weightedDist` for `M.PosDef`: `weightedDist M x y = 0 ↔ x = y`. -/
theorem weightedDist_eq_zero_iff_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {x y : EuclideanSpace ℝ ι} : weightedDist M x y = 0 ↔ x = y := by
  rw [weightedDist_def, weightedNorm_eq_zero_iff_of_posDef hM, sub_eq_zero]

/-- On a finite linear order, `weightedNorm M x = ‖hM.choleskyLower.toEuclideanLin x‖`. -/
theorem PosSemidef.weightedNorm_eq_norm_choleskyLower [LinearOrder ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    weightedNorm M x = ‖hM.choleskyLower.toEuclideanLin x‖ :=
  weightedNorm_eq_norm_toEuclideanLin hM.transpose_choleskyLower_mul_self x

/-- Monotonicity of `Matrix.weightedClosedBall` in the radius. -/
theorem weightedClosedBall_mono (M : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : weightedClosedBall M x₀ r₁ ⊆ weightedClosedBall M x₀ r₂ :=
  fun _ hx ↦ hx.trans hr

/-- The center `x₀` belongs to `weightedClosedBall M x₀ r` whenever `0 ≤ r`. -/
theorem mem_weightedClosedBall_self {M : Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ}
    (hr : 0 ≤ r) : x₀ ∈ weightedClosedBall M x₀ r := by
  simpa only [mem_weightedClosedBall_iff, weightedDist_self] using hr

@[simp, grind =]
theorem weightedClosedBall_one (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    weightedClosedBall (1 : Matrix ι ι ℝ) x₀ r = Metric.closedBall x₀ r := by
  ext x; simp [dist_comm]

/-- Under `Aᵀ * A = M`, `weightedClosedBall M x₀ r` is the linear preimage
`(A.toEuclideanLin) ⁻¹' Metric.closedBall (A.toEuclideanLin x₀) r`. -/
theorem weightedClosedBall_eq_preimage_closedBall {κ : Type*} [Fintype κ] {A : Matrix κ ι ℝ}
    {M : Matrix ι ι ℝ} (hM : Aᵀ * A = M) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    weightedClosedBall M x₀ r =
      (A.toEuclideanLin) ⁻¹' Metric.closedBall (A.toEuclideanLin x₀) r := by
  ext x
  simp only [mem_weightedClosedBall_iff, Set.mem_preimage, Metric.mem_closedBall,
    weightedDist_eq_dist_toEuclideanLin hM, dist_comm]

/-- Convexity of `weightedClosedBall M x₀ r` under a Gram factorization `Aᵀ * A = M`. -/
theorem convex_weightedClosedBall_of_transpose_mul_self {κ : Type*} [Fintype κ] {A : Matrix κ ι ℝ}
    {M : Matrix ι ι ℝ} (hM : Aᵀ * A = M) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    Convex ℝ (weightedClosedBall M x₀ r) := by
  rw [weightedClosedBall_eq_preimage_closedBall hM]
  exact (convex_closedBall (A.toEuclideanLin x₀) r).linear_preimage A.toEuclideanLin

/-- Convexity of `weightedClosedBall M x₀ r` for every positive-semidefinite matrix `M`. -/
theorem convex_weightedClosedBall_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x₀ : EuclideanSpace ℝ ι) (r : ℝ) : Convex ℝ (weightedClosedBall M x₀ r) := by
  obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  exact convex_weightedClosedBall_of_transpose_mul_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.symm) x₀ r

/-- Compactness of `weightedClosedBall M x₀ r` when `M = Aᵀ * A` with `IsUnit A`. -/
theorem isCompact_weightedClosedBall_of_isUnit_transpose_mul_self {A M : Matrix ι ι ℝ}
    (hM : Aᵀ * A = M) (hA : IsUnit A) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    IsCompact (weightedClosedBall M x₀ r) := by
  let hdet : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).mp hA).ne_zero
  have himg : weightedClosedBall M x₀ r =
      (A.toEuclideanCLE hdet).symm '' Metric.closedBall (A.toEuclideanLin x₀) r := by
    ext y
    refine ⟨fun hy ↦ ⟨A.toEuclideanCLE hdet y, ?_, (A.toEuclideanCLE hdet).symm_apply_apply y⟩, ?_⟩
    · simpa only [mem_weightedClosedBall_iff, Metric.mem_closedBall, toEuclideanCLE_apply,
        weightedDist_eq_dist_toEuclideanLin hM, dist_comm] using hy
    · rintro ⟨z, hz, rfl⟩
      rw [mem_weightedClosedBall_iff, weightedDist_eq_dist_toEuclideanLin hM, dist_comm,
        ← toEuclideanCLE_apply A hdet, ContinuousLinearEquiv.apply_symm_apply]
      exact hz
  rw [himg]
  exact (isCompact_closedBall (A.toEuclideanLin x₀) r).image (A.toEuclideanCLE hdet).symm.continuous

/-- Under a square factorization `Aᵀ * A = M`, `IsUnit A ↔ M.PosDef`. -/
theorem isUnit_iff_posDef_of_transpose_mul_self {A M : Matrix ι ι ℝ} (hM : Aᵀ * A = M) :
    IsUnit A ↔ M.PosDef := by
  refine ⟨fun hA ↦ ?_, fun hPos ↦ ?_⟩
  · rw [← hM, ← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_iff_isUnit.mpr hA)
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hsub : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    have hpos := hPos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, ← hM, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero]
      at hpos
    exact lt_irrefl 0 hpos

/-- Compactness of `weightedClosedBall M x₀ r` for every positive-definite matrix `M`. -/
theorem isCompact_weightedClosedBall_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (x₀ : EuclideanSpace ℝ ι) (r : ℝ) : IsCompact (weightedClosedBall M x₀ r) := by
  obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM.posSemidef
  have hAT : Aᵀ * A = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.symm
  exact isCompact_weightedClosedBall_of_isUnit_transpose_mul_self hAT
    ((isUnit_iff_posDef_of_transpose_mul_self hAT).mpr hM) x₀ r

/-- If `y ∈ weightedClosedBall M x₀ r₁` and `M.PosSemidef`, then
`weightedClosedBall M y r₂ ⊆ weightedClosedBall M x₀ (r₁ + r₂)`. -/
theorem weightedClosedBall_subset_of_mem_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {x₀ y : EuclideanSpace ℝ ι} {r₁ : ℝ} (hy : y ∈ weightedClosedBall M x₀ r₁) (r₂ : ℝ) :
    weightedClosedBall M y r₂ ⊆ weightedClosedBall M x₀ (r₁ + r₂) := fun z hz ↦
  (weightedDist_triangle_of_posSemidef hM x₀ y z).trans (add_le_add hy hz)

/-- For a positive-definite real matrix `M` on a finite linear order, the canonical Cholesky factor
`hM.posSemidef.choleskyLower` is invertible, proved from `det_eq_prod_choleskyLower_diag_sq`. -/
theorem isUnit_choleskyLower_of_posDef [LinearOrder ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsUnit hM.posSemidef.choleskyLower := by
  have h1 : M.det = (∏ i, hM.posSemidef.choleskyLower i i) ^ 2 := by
    convert hM.posSemidef.det_eq_prod_choleskyLower_diag_sq
  have h2 : hM.posSemidef.choleskyLower.det = ∏ i, hM.posSemidef.choleskyLower i i := by
    convert det_of_isLowerTriangular _ hM.posSemidef.isLowerTriangular_choleskyLower
  have hne : hM.posSemidef.choleskyLower.det ≠ 0 := fun hzero ↦
    hM.det_pos.ne' (by rw [h1, ← h2, hzero, sq, mul_zero])
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)

omit [DecidableEq ι] in
/-- Every diagonal entry of `hM.posSemidef.choleskyLower` is strictly positive when `M.PosDef`. -/
theorem posDef_choleskyLower_diag_pos [LinearOrder ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (i : ι) : 0 < hM.posSemidef.choleskyLower i i := by
  have hprod : ∏ j, hM.posSemidef.choleskyLower j j ≠ 0 := fun hzero ↦
    hM.det_pos.ne' (by rw [hM.posSemidef.det_eq_prod_choleskyLower_diag_sq, hzero, sq, mul_zero])
  exact lt_of_le_of_ne (hM.posSemidef.choleskyLower_diag_nonneg i)
    (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)).symm

end WeightedNormAPI

/-! ### Two-Metric Stretching Factors, Gram Matrices, and FTLE -/

section StretchingAndFTLE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conjugated deformation gradient `A₁ * F * A₀⁻¹`. -/
def conjugatedDeformation (A₀ A₁ F : Matrix ι ι ℝ) : Matrix ι ι ℝ := A₁ * F * A₀⁻¹

/-- Unfolded definition of `Matrix.conjugatedDeformation`. -/
theorem conjugatedDeformation_def (A₀ A₁ F : Matrix ι ι ℝ) :
    conjugatedDeformation A₀ A₁ F = A₁ * F * A₀⁻¹ := by rfl

@[simp, grind =]
theorem conjugatedDeformation_one_one (F : Matrix ι ι ℝ) :
    conjugatedDeformation (1 : Matrix ι ι ℝ) 1 F = F := by simp [conjugatedDeformation_def]

@[simp, grind =]
theorem conjugatedDeformation_zero (A₀ A₁ : Matrix ι ι ℝ) :
    conjugatedDeformation A₀ A₁ 0 = 0 := by simp [conjugatedDeformation_def]

@[simp, grind =]
theorem conjugatedDeformation_smul (A₀ A₁ : Matrix ι ι ℝ) (c : ℝ) (F : Matrix ι ι ℝ) :
    conjugatedDeformation A₀ A₁ (c • F) = c • conjugatedDeformation A₀ A₁ F := by
  simp [conjugatedDeformation_def]

/-- Intertwining identity when `IsUnit A₀`:
`(conjugatedDeformation A₀ A₁ F).toEuclideanLin (A₀.toEuclideanLin x) =
A₁.toEuclideanLin (F.toEuclideanLin x)`. -/
theorem conjugatedDeformation_toEuclideanLin_mul {A₀ : Matrix ι ι ℝ} (hA₀ : IsUnit A₀)
    (A₁ F : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (conjugatedDeformation A₀ A₁ F).toEuclideanLin (A₀.toEuclideanLin x) =
      A₁.toEuclideanLin (F.toEuclideanLin x) := by
  have hid : A₁ * F * A₀⁻¹ * A₀ = A₁ * F := by
    rw [Matrix.mul_assoc, nonsing_inv_mul A₀ ((isUnit_iff_isUnit_det A₀).mp hA₀), Matrix.mul_one]
  rw [conjugatedDeformation_def, ← mul_toEuclideanLin_apply, hid, mul_toEuclideanLin_apply]

/-- The stretching Gram matrix `(A₀ᵀ)⁻¹ * Fᵀ * M₁ * F * A₀⁻¹`. -/
def stretchingGram (A₀ M₁ F : Matrix ι ι ℝ) : Matrix ι ι ℝ := (A₀ᵀ)⁻¹ * Fᵀ * M₁ * F * A₀⁻¹

/-- Unfolded definition of `Matrix.stretchingGram`. -/
theorem stretchingGram_def (A₀ M₁ F : Matrix ι ι ℝ) :
    stretchingGram A₀ M₁ F = (A₀ᵀ)⁻¹ * Fᵀ * M₁ * F * A₀⁻¹ := by rfl

/-- The two-metric stretching factor `‖A₁ * F * A₀⁻¹‖` in the Euclidean `ℓ₂` operator norm. -/
def stretchingFactor (A₀ A₁ F : Matrix ι ι ℝ) : ℝ := ‖A₁ * F * A₀⁻¹‖

/-- Unfolded definition of `Matrix.stretchingFactor`. -/
theorem stretchingFactor_def (A₀ A₁ F : Matrix ι ι ℝ) :
    stretchingFactor A₀ A₁ F = ‖A₁ * F * A₀⁻¹‖ := by rfl

/-- The single-metric stretching factor `‖A₁ * F * A₁⁻¹‖` in the Euclidean `ℓ₂` operator norm. -/
def singleMetricStretching (A₁ F : Matrix ι ι ℝ) : ℝ := ‖A₁ * F * A₁⁻¹‖

/-- Unfolded definition of `Matrix.singleMetricStretching`. -/
theorem singleMetricStretching_def (A₁ F : Matrix ι ι ℝ) :
    singleMetricStretching A₁ F = ‖A₁ * F * A₁⁻¹‖ := by rfl

/-- The finite-time Lyapunov exponent `Real.log Λ / T`. -/
def ftle (Λ T : ℝ) : ℝ := Real.log Λ / T

/-- Unfolded definition of `Matrix.ftle`. -/
theorem ftle_def (Λ T : ℝ) : ftle Λ T = Real.log Λ / T := by rfl

/-- `stretchingFactor A₀ A₁ F = ‖conjugatedDeformation A₀ A₁ F‖`. -/
theorem stretchingFactor_eq_norm_conjugatedDeformation (A₀ A₁ F : Matrix ι ι ℝ) :
    stretchingFactor A₀ A₁ F = ‖conjugatedDeformation A₀ A₁ F‖ := by rfl

/-- When `A₁ᵀ * A₁ = M₁`, `stretchingGram A₀ M₁ F = (conjugatedDeformation A₀ A₁ F)ᵀ *
conjugatedDeformation A₀ A₁ F`. -/
theorem stretchingGram_eq_transpose_mul_self_of_transpose_mul_self (A₀ : Matrix ι ι ℝ)
    {A₁ M₁ : Matrix ι ι ℝ} (F : Matrix ι ι ℝ) (hM₁ : A₁ᵀ * A₁ = M₁) :
    stretchingGram A₀ M₁ F = (conjugatedDeformation A₀ A₁ F)ᵀ * conjugatedDeformation A₀ A₁ F := by
  rw [stretchingGram_def, conjugatedDeformation_def, transpose_mul, transpose_mul,
    transpose_nonsing_inv, ← hM₁]
  simp only [Matrix.mul_assoc]

/-- If `A₁ᵀ * A₁ = M₁`, then `stretchingGram A₀ M₁ F` is Hermitian. -/
theorem isHermitian_stretchingGram_of_transpose_mul_self (A₀ : Matrix ι ι ℝ)
    {A₁ M₁ : Matrix ι ι ℝ} (F : Matrix ι ι ℝ) (hM₁ : A₁ᵀ * A₁ = M₁) :
    (stretchingGram A₀ M₁ F).IsHermitian := by
  rw [stretchingGram_eq_transpose_mul_self_of_transpose_mul_self A₀ F hM₁,
    ← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_conjTranspose_mul_self _

/-- For any positive-semidefinite target metric `M₁`, `(stretchingGram A₀ M₁ F).PosSemidef`. -/
theorem posSemidef_stretchingGram (A₀ : Matrix ι ι ℝ) {M₁ : Matrix ι ι ℝ} (F : Matrix ι ι ℝ)
    (hM₁ : M₁.PosSemidef) : (stretchingGram A₀ M₁ F).PosSemidef := by
  rw [show stretchingGram A₀ M₁ F = (F * A₀⁻¹)ᴴ * M₁ * (F * A₀⁻¹) by
    rw [stretchingGram_def, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_nonsing_inv]; simp only [Matrix.mul_assoc]]
  exact hM₁.conjTranspose_mul_mul_same (F * A₀⁻¹)

/-- Nonnegativity of `Matrix.stretchingFactor`. -/
theorem stretchingFactor_nonneg (A₀ A₁ F : Matrix ι ι ℝ) : 0 ≤ stretchingFactor A₀ A₁ F :=
  norm_nonneg _

@[simp, grind =]
theorem stretchingFactor_self (A₁ F : Matrix ι ι ℝ) :
    stretchingFactor A₁ A₁ F = singleMetricStretching A₁ F := by rfl

@[simp, grind =]
theorem stretchingFactor_zero (A₀ A₁ : Matrix ι ι ℝ) : stretchingFactor A₀ A₁ 0 = 0 := by
  simp [stretchingFactor_def]

@[simp, grind =]
theorem stretchingFactor_smul (A₀ A₁ : Matrix ι ι ℝ) (c : ℝ) (F : Matrix ι ι ℝ) :
    stretchingFactor A₀ A₁ (c • F) = |c| * stretchingFactor A₀ A₁ F := by
  rw [stretchingFactor_def, mul_smul_comm, smul_mul_assoc, norm_smul, Real.norm_eq_abs,
    stretchingFactor_def]

/-- Submultiplicativity of `stretchingFactor` across an invertible intermediate factor `A₁`. -/
theorem stretchingFactor_comp_le {A₀ A₁ A₂ F G : Matrix ι ι ℝ} (hA₁ : IsUnit A₁) :
    stretchingFactor A₀ A₂ (G * F) ≤ stretchingFactor A₁ A₂ G * stretchingFactor A₀ A₁ F := by
  rw [stretchingFactor_def, show A₂ * (G * F) * A₀⁻¹ = (A₂ * G * A₁⁻¹) * (A₁ * F * A₀⁻¹) by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A₁⁻¹ A₁ (F * A₀⁻¹),
      nonsing_inv_mul A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁), Matrix.one_mul]]
  exact l2_opNorm_mul _ _

/-- Two-metric linear norm bound: when `A₀ᵀ * A₀ = M₀`, `A₁ᵀ * A₁ = M₁`, and `IsUnit A₀`,
`weightedNorm M₁ (F.toEuclideanLin x) ≤ stretchingFactor A₀ A₁ F * weightedNorm M₀ x`. -/
theorem weightedNorm_toEuclideanLin_le_stretchingFactor_mul {M₀ M₁ A₀ A₁ : Matrix ι ι ℝ}
    (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) (hA₀ : IsUnit A₀) (F : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    weightedNorm M₁ (F.toEuclideanLin x) ≤ stretchingFactor A₀ A₁ F * weightedNorm M₀ x := by
  rw [weightedNorm_eq_norm_toEuclideanLin hM₁, weightedNorm_eq_norm_toEuclideanLin hM₀,
    ← conjugatedDeformation_toEuclideanLin_mul hA₀ A₁ F x,
    stretchingFactor_eq_norm_conjugatedDeformation]
  exact norm_toEuclideanLin_le _ _

@[simp, grind =]
theorem singleMetricStretching_one (F : Matrix ι ι ℝ) :
    singleMetricStretching (1 : Matrix ι ι ℝ) F = ‖F‖ := by simp [singleMetricStretching_def]

@[simp, grind =]
theorem singleMetricStretching_zero (A₁ : Matrix ι ι ℝ) : singleMetricStretching A₁ 0 = 0 := by
  simp [singleMetricStretching_def]

@[simp, grind =]
theorem singleMetricStretching_smul (A₁ : Matrix ι ι ℝ) (c : ℝ) (F : Matrix ι ι ℝ) :
    singleMetricStretching A₁ (c • F) = |c| * singleMetricStretching A₁ F :=
  stretchingFactor_smul A₁ A₁ c F

/-- On a nonempty finite index type, `(stretchingFactor A₀ A₁ F) ^ 2` equals the largest real
eigenvalue of `stretchingGram A₀ M₁ F` whenever `A₁ᵀ * A₁ = M₁`. -/
theorem stretchingFactor_sq_eq_eigenvalues₀_zero [Nonempty ι] (A₀ : Matrix ι ι ℝ)
    {A₁ M₁ : Matrix ι ι ℝ} (F : Matrix ι ι ℝ) (hM₁ : A₁ᵀ * A₁ = M₁) :
    stretchingFactor A₀ A₁ F ^ 2 =
      (isHermitian_stretchingGram_of_transpose_mul_self A₀ F hM₁).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  rw [stretchingFactor_eq_norm_conjugatedDeformation,
    l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self]
  congr 1
  rw [stretchingGram_eq_transpose_mul_self_of_transpose_mul_self A₀ F hM₁,
    conjTranspose_eq_transpose_of_trivial]

/-- On a nonempty finite index type, `stretchingFactor A₀ A₁ F` equals the square root of the
largest real eigenvalue of `stretchingGram A₀ M₁ F` whenever `A₁ᵀ * A₁ = M₁`. -/
theorem stretchingFactor_eq_sqrt_eigenvalues₀_zero [Nonempty ι] (A₀ : Matrix ι ι ℝ)
    {A₁ M₁ : Matrix ι ι ℝ} (F : Matrix ι ι ℝ) (hM₁ : A₁ᵀ * A₁ = M₁) :
    stretchingFactor A₀ A₁ F =
      √((isHermitian_stretchingGram_of_transpose_mul_self A₀ F hM₁).eigenvalues₀
        ⟨0, Fintype.card_pos⟩) := by
  rw [← stretchingFactor_sq_eq_eigenvalues₀_zero A₀ F hM₁,
    Real.sqrt_sq (stretchingFactor_nonneg A₀ A₁ F)]

/-- Canonical Cholesky-factor squared stretching eigenvalue identity for `PosSemidef` matrices. -/
theorem stretchingFactor_choleskyLower_sq_eq_eigenvalues₀_zero [LinearOrder ι] [Nonempty ι]
    {M₀ M₁ : Matrix ι ι ℝ} (hM₀ : M₀.PosSemidef) (hM₁ : M₁.PosSemidef) (F : Matrix ι ι ℝ) :
    stretchingFactor hM₀.choleskyLower hM₁.choleskyLower F ^ 2 =
      (posSemidef_stretchingGram hM₀.choleskyLower F hM₁).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
  stretchingFactor_sq_eq_eigenvalues₀_zero hM₀.choleskyLower F hM₁.transpose_choleskyLower_mul_self

/-- Canonical Cholesky-factor stretching eigenvalue identity for `PosSemidef` matrices. -/
theorem stretchingFactor_choleskyLower_eq_sqrt_eigenvalues₀_zero [LinearOrder ι] [Nonempty ι]
    {M₀ M₁ : Matrix ι ι ℝ} (hM₀ : M₀.PosSemidef) (hM₁ : M₁.PosSemidef) (F : Matrix ι ι ℝ) :
    stretchingFactor hM₀.choleskyLower hM₁.choleskyLower F =
      √((posSemidef_stretchingGram hM₀.choleskyLower F hM₁).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) :=
  stretchingFactor_eq_sqrt_eigenvalues₀_zero hM₀.choleskyLower F
    hM₁.transpose_choleskyLower_mul_self

@[simp, grind =]
theorem ftle_one (T : ℝ) : ftle 1 T = 0 := by simp [ftle_def]

/-- Monotonicity of `ftle` in the stretching factor on `0 < Λ₁ ≤ Λ₂` for `0 < T`. -/
theorem ftle_le_ftle_of_le {Λ₁ Λ₂ T : ℝ} (hΛ₁ : 0 < Λ₁) (hle : Λ₁ ≤ Λ₂) (hT : 0 < T) :
    ftle Λ₁ T ≤ ftle Λ₂ T := div_le_div_of_nonneg_right (Real.log_le_log hΛ₁ hle) hT.le

/-- Strict monotonicity of `ftle` in the stretching factor on `0 < Λ₁ < Λ₂` for `0 < T`. -/
theorem ftle_lt_ftle_of_lt {Λ₁ Λ₂ T : ℝ} (hΛ₁ : 0 < Λ₁) (hlt : Λ₁ < Λ₂) (hT : 0 < T) :
    ftle Λ₁ T < ftle Λ₂ T := div_lt_div_of_pos_right (Real.log_lt_log hΛ₁ hlt) hT

/-- Strict positivity of `ftle Λ T` when `1 < Λ` and `0 < T`. -/
theorem ftle_pos_of_one_lt {Λ T : ℝ} (hΛ : 1 < Λ) (hT : 0 < T) : 0 < ftle Λ T :=
  div_pos (Real.log_pos hΛ) hT

/-- Recovery identity `Real.exp (T * ftle Λ T) = Λ` for `0 < Λ` and `0 < T`. -/
theorem exp_mul_ftle {Λ T : ℝ} (hΛ : 0 < Λ) (hT : 0 < T) : Real.exp (T * ftle Λ T) = Λ := by
  rw [ftle_def, mul_div_cancel₀ _ hT.ne', Real.exp_log hΛ]

end StretchingAndFTLE

/-! ### Discrete-Time Mean Value Theorem Ball Enclosures -/

section DiscreteMVT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-metric Mean Value Theorem Lipschitz bound on an ellipsoidal closed ball: if `M₀ = A₀ᵀ * A₀`
with `IsUnit A₀`, `M₁ = A₁ᵀ * A₁`, `φ` is `DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀)`, and
`stretchingFactor A₀ A₁ (toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _)) ≤ Λ` on the ball, then
`weightedNorm M₁ (φ x - φ x₀) ≤ Λ * weightedNorm M₀ (x - x₀)` on `weightedClosedBall M₀ x₀ δ₀`. -/
theorem weightedNorm_sub_le_of_stretchingFactor_le
    {M₀ M₁ A₀ A₁ : Matrix ι ι ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) (hA₀ : IsUnit A₀)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hBound : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀,
      stretchingFactor A₀ A₁ (toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _)) ≤ Λ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ weightedClosedBall M₀ x₀ δ₀) :
    weightedNorm M₁ (φ x - φ x₀) ≤ Λ * weightedNorm M₀ (x - x₀) := by
  by_cases hxx₀ : x = x₀
  · simp [hxx₀]
  have hPos₀ : M₀.PosDef := (isUnit_iff_posDef_of_transpose_mul_self hM₀).mp hA₀
  have hwn_pos : 0 < weightedNorm M₀ (x - x₀) :=
    lt_of_le_of_ne (weightedNorm_nonneg M₀ (x - x₀)) fun hzero ↦
      hxx₀ (sub_eq_zero.mp ((weightedNorm_eq_zero_iff_of_posDef hPos₀).mp hzero.symm))
  have hx' : weightedNorm M₀ (x - x₀) ≤ δ₀ := by
    simpa only [mem_weightedClosedBall_iff, weightedDist_comm M₀ x₀ x, weightedDist_def] using hx
  let s := weightedClosedBall M₀ x₀ δ₀
  let γ := (AffineMap.lineMap x₀ x : ℝ → EuclideanSpace ℝ ι)
  let g : ℝ → EuclideanSpace ℝ ι := fun t ↦ A₁.toEuclideanLin (φ (γ t))
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) s :=
    (convex_weightedClosedBall_of_transpose_mul_self hM₀ x₀ δ₀).mapsTo_lineMap
      (mem_weightedClosedBall_self (hwn_pos.trans_le hx').le) hx
  have hopen : IsOpen {z : EuclideanSpace ℝ ι | weightedDist M₀ x₀ z < δ₀} := by
    have hpre : {z : EuclideanSpace ℝ ι | weightedDist M₀ x₀ z < δ₀} =
        toEuclideanCLM (𝕜 := ℝ) A₀ ⁻¹' Metric.ball (A₀.toEuclideanLin x₀) δ₀ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball,
        weightedDist_eq_dist_toEuclideanLin hM₀, toEuclideanCLM_apply, dist_comm]
    rw [hpre]
    exact Metric.isOpen_ball.preimage (toEuclideanCLM (𝕜 := ℝ) A₀).continuous
  have hIco_open : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      γ t ∈ {z : EuclideanSpace ℝ ι | weightedDist M₀ x₀ z < δ₀} := fun t ht ↦ by
    have hline : x₀ - γ t = -(t • (x - x₀)) := by
      simp only [γ, AffineMap.lineMap_apply_module]; module
    rw [Set.mem_ofPred_eq, weightedDist_def, hline, weightedNorm_neg, weightedNorm_smul,
      abs_of_nonneg ht.1]
    exact (mul_lt_of_lt_one_left hwn_pos ht.2).trans_le hx'
  have hsub_s : {z : EuclideanSpace ℝ ι | weightedDist M₀ x₀ z < δ₀} ⊆ s :=
    fun _ hz ↦ mem_weightedClosedBall_iff.mpr (le_of_lt hz)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (toEuclideanCLM (𝕜 := ℝ) A₁).continuous.comp_continuousOn
      (hDiff.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hmaps)
  have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt g (A₁.toEuclideanLin (fderiv ℝ φ (γ t) (x - x₀))) (Set.Ici t) t := by
    intro t ht
    have hdiff_at : DifferentiableAt ℝ φ (γ t) :=
      (hDiff (γ t) (hmaps (Set.Ico_subset_Icc_self ht))).differentiableAt
        (Filter.mem_of_superset (hopen.mem_nhds (hIco_open t ht)) hsub_s)
    have hlin : HasDerivAt g (toEuclideanCLM (𝕜 := ℝ) A₁ (fderiv ℝ φ (γ t) (x - x₀))) t :=
      (toEuclideanCLM (𝕜 := ℝ) A₁).hasFDerivAt.comp_hasDerivAt t
        (hdiff_at.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap)
    simpa only [toEuclideanCLM_apply] using hlin.hasDerivWithinAt
  have hg_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖A₁.toEuclideanLin (fderiv ℝ φ (γ t) (x - x₀))‖ ≤ Λ * weightedNorm M₀ (x - x₀) := by
    intro t ht
    set F : Matrix ι ι ℝ := toEuclideanLin.symm (fderiv ℝ φ (γ t) : _ →ₗ[ℝ] _)
    have hstep := weightedNorm_toEuclideanLin_le_stretchingFactor_mul hM₀ hM₁ hA₀ F (x - x₀)
    rw [weightedNorm_eq_norm_toEuclideanLin hM₁, show F.toEuclideanLin (x - x₀) =
      fderiv ℝ φ (γ t) (x - x₀) by rw [toEuclideanLin.apply_symm_apply]; rfl] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (hBound (γ t) (hmaps (Set.Ico_subset_Icc_self ht))) hwn_pos.le)
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont hg_deriv hg_bound 1
    (Set.right_mem_Icc.mpr zero_le_one)
  have hg_sub : g 1 - g 0 = A₁.toEuclideanLin (φ x - φ x₀) := by
    simp only [g, γ, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, map_sub]
  simpa only [hg_sub, sub_zero, mul_one, weightedNorm_eq_norm_toEuclideanLin hM₁] using hmvt

/-- Discrete-time Mean Value Theorem ball enclosure in two-metric `stretchingFactor` form. -/
theorem mem_weightedClosedBall_of_stretchingFactor_le
    {M₀ M₁ A₀ A₁ : Matrix ι ι ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) (hA₀ : IsUnit A₀)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hBound : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀,
      stretchingFactor A₀ A₁ (toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _)) ≤ Λ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ weightedClosedBall M₀ x₀ δ₀) :
    φ x ∈ weightedClosedBall M₁ (φ x₀) (Λ * δ₀) := by
  rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def]
  have hx' : weightedNorm M₀ (x - x₀) ≤ δ₀ := by
    simpa only [mem_weightedClosedBall_iff, weightedDist_comm M₀ x₀ x, weightedDist_def] using hx
  exact (weightedNorm_sub_le_of_stretchingFactor_le hM₀ hM₁ hA₀ hDiff hBound hx).trans
    (mul_le_mul_of_nonneg_left hx' hΛ)

/-- Image inclusion form of `mem_weightedClosedBall_of_stretchingFactor_le`. -/
theorem image_subset_weightedClosedBall_of_stretchingFactor_le
    {M₀ M₁ A₀ A₁ : Matrix ι ι ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) (hA₀ : IsUnit A₀)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hBound : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀,
      stretchingFactor A₀ A₁ (toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _)) ≤ Λ) :
    φ '' weightedClosedBall M₀ x₀ δ₀ ⊆ weightedClosedBall M₁ (φ x₀) (Λ * δ₀) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_weightedClosedBall_of_stretchingFactor_le hM₀ hM₁ hA₀ hΛ hDiff hBound hx

/-- Discrete-time MVT ball enclosure via a conservative gradient-enclosure set `ℱ`. -/
theorem mem_weightedClosedBall_of_gradientEnclosure
    {M₀ M₁ A₀ A₁ : Matrix ι ι ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) (hA₀ : IsUnit A₀)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hΛ : 0 ≤ Λ) {ℱ : Set (Matrix ι ι ℝ)}
    (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hGrad : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀, toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _) ∈ ℱ)
    (hBound : ∀ F ∈ ℱ, stretchingFactor A₀ A₁ F ≤ Λ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ weightedClosedBall M₀ x₀ δ₀) :
    φ x ∈ weightedClosedBall M₁ (φ x₀) (Λ * δ₀) :=
  mem_weightedClosedBall_of_stretchingFactor_le hM₀ hM₁ hA₀ hΛ hDiff
    (fun z hz ↦ hBound _ (hGrad z hz)) hx

/-- Discrete-time MVT ball enclosure in largest-eigenvalue form of `stretchingGram A₀ M₁ F`. -/
theorem mem_weightedClosedBall_of_sqrt_eigenvalues₀_stretchingGram_le [Nonempty ι]
    {M₀ M₁ A₀ A₁ : Matrix ι ι ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) (hA₀ : IsUnit A₀)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hΛ : 0 ≤ Λ) {ℱ : Set (Matrix ι ι ℝ)}
    (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hGrad : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀, toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _) ∈ ℱ)
    (hBound : ∀ F ∈ ℱ,
      √((isHermitian_stretchingGram_of_transpose_mul_self A₀ F hM₁).eigenvalues₀
        ⟨0, Fintype.card_pos⟩) ≤ Λ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ weightedClosedBall M₀ x₀ δ₀) :
    φ x ∈ weightedClosedBall M₁ (φ x₀) (Λ * δ₀) :=
  mem_weightedClosedBall_of_gradientEnclosure hM₀ hM₁ hA₀ hΛ hDiff hGrad
    (fun F hF ↦ (stretchingFactor_eq_sqrt_eigenvalues₀_zero A₀ F hM₁).symm ▸ hBound F hF) hx

/-- Matrix-only discrete-time MVT ball enclosure for `M₀.PosDef` and `M₁.PosDef` via canonical
Cholesky factors `hM₀.posSemidef.choleskyLower` and `hM₁.posSemidef.choleskyLower`. -/
theorem mem_weightedClosedBall_of_posDef_of_stretchingFactor_le [LinearOrder ι]
    {M₀ M₁ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (hM₁ : M₁.PosDef)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hΛ : 0 ≤ Λ) {ℱ : Set (Matrix ι ι ℝ)}
    (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hGrad : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀, toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _) ∈ ℱ)
    (hBound : ∀ F ∈ ℱ,
      stretchingFactor hM₀.posSemidef.choleskyLower hM₁.posSemidef.choleskyLower F ≤ Λ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ weightedClosedBall M₀ x₀ δ₀) :
    φ x ∈ weightedClosedBall M₁ (φ x₀) (Λ * δ₀) :=
  mem_weightedClosedBall_of_gradientEnclosure hM₀.posSemidef.transpose_choleskyLower_mul_self
    hM₁.posSemidef.transpose_choleskyLower_mul_self (isUnit_choleskyLower_of_posDef hM₀)
    hΛ hDiff hGrad hBound hx

/-- Matrix-only discrete-time MVT ball enclosure in largest-eigenvalue form for `M₀.PosDef` and
`M₁.PosDef`. -/
theorem mem_weightedClosedBall_of_posDef_of_sqrt_eigenvalues₀_le [LinearOrder ι] [Nonempty ι]
    {M₀ M₁ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (hM₁ : M₁.PosDef)
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {δ₀ Λ : ℝ}
    (hΛ : 0 ≤ Λ) {ℱ : Set (Matrix ι ι ℝ)}
    (hDiff : DifferentiableOn ℝ φ (weightedClosedBall M₀ x₀ δ₀))
    (hGrad : ∀ z ∈ weightedClosedBall M₀ x₀ δ₀, toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _) ∈ ℱ)
    (hBound : ∀ F ∈ ℱ,
      √((posSemidef_stretchingGram hM₀.posSemidef.choleskyLower F
        hM₁.posSemidef).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ≤ Λ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ weightedClosedBall M₀ x₀ δ₀) :
    φ x ∈ weightedClosedBall M₁ (φ x₀) (Λ * δ₀) :=
  mem_weightedClosedBall_of_sqrt_eigenvalues₀_stretchingGram_le
    hM₀.posSemidef.transpose_choleskyLower_mul_self hM₁.posSemidef.transpose_choleskyLower_mul_self
    (isUnit_choleskyLower_of_posDef hM₀) hΛ hDiff hGrad hBound hx

end DiscreteMVT

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity and separation witness on `Fin 2`: `M₀ = diagonal ![1, 4]` separates
`weightedClosedBall M₀ 0 1` from `Metric.closedBall 0 1` at `e₁`, while `Mₛ = diagonal ![1, 0]` is
positive semidefinite with `weightedNorm Mₛ e₁ = 0`. -/
theorem weightedNorm_separation_fin_two :
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Mₛ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Nontrivial (Fin 2) ∧ M₀.PosDef ∧ Mₛ.PosSemidef ∧ ¬ Mₛ.PosDef ∧
      e₁ ≠ 0 ∧ e₁ ∈ Metric.closedBall 0 1 ∧ e₁ ∉ weightedClosedBall M₀ 0 1 ∧
      weightedNorm Mₛ e₁ = 0 := by
  dsimp only
  refine ⟨inferInstance, PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    fun hpd ↦ by have h1 := hpd.diag_pos (i := 1); simp at h1,
    fun h ↦ by have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1,
    by simp [PiLp.norm_single], ?_, ?_⟩
  · rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def, sub_zero, weightedNorm_def,
      inner_toEuclideanLin_eq_dotProduct]
    have h4 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        Matrix.diagonal ![1, (4 : ℝ)] *ᵥ (EuclideanSpace.single 1 1).ofLp = 4 := by
      simp [dotProduct, mulVec_diagonal]
    rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [weightedNorm_def, inner_toEuclideanLin_eq_dotProduct]
    have h0 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        Matrix.diagonal ![1, (0 : ℝ)] *ᵥ (EuclideanSpace.single 1 1).ofLp = 0 := by
      simp [dotProduct, mulVec_diagonal]
    rw [h0, Real.sqrt_zero]

/-- Active non-vacuity and boundary-attaining sharpness witness on `Fin 2`:
`φ y = F.toEuclideanLin y + c` with `A₀ = diag(1, 2)`, `A₁ = diag(3, 1)`, `F = diag(1, 4)` has
`stretchingFactor A₀ A₁ F = 3` and attains `weightedDist M₁ (φ 0) (φ x) = 3`. -/
theorem discreteMVT_sharp_witness_fin_two (c : EuclideanSpace ℝ (Fin 2)) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 1]
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ F.toEuclideanLin y + c
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    A₀ᵀ * A₀ = M₀ ∧ A₁ᵀ * A₁ = M₁ ∧ IsUnit A₀ ∧ M₀.PosDef ∧ M₁.PosDef ∧
      stretchingFactor A₀ A₁ F = 3 ∧ x ∈ weightedClosedBall M₀ 0 1 ∧
      φ '' weightedClosedBall M₀ 0 1 ⊆ weightedClosedBall M₁ (φ 0) 3 ∧
      weightedDist M₁ (φ 0) (φ x) = 3 ∧ ∀ r < (3 : ℝ), φ x ∉ weightedClosedBall M₁ (φ 0) r := by
  dsimp only
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 1]
  set F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ F.toEuclideanLin y + c
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hM₀ : A₀ᵀ * A₀ = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, M₀, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hM₁ : A₁ᵀ * A₁ = M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, M₁, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hPos₀ : M₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPos₁ : M₁.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₀ : IsUnit A₀ := (isUnit_iff_posDef_of_transpose_mul_self hM₀).mpr hPos₀
  have hconj : A₁ * F * A₀⁻¹ = Matrix.diagonal ![3, 2] := by
    have hinv : A₀⁻¹ = Matrix.diagonal ![1, (2 : ℝ)⁻¹] := Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, F, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hΛ : stretchingFactor A₀ A₁ F = 3 := by
    rw [stretchingFactor_def, hconj, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![(3 : ℝ), 2]) 0)
  have hφ_diff : Differentiable ℝ φ := fun _ ↦
    ((toEuclideanCLM (𝕜 := ℝ) F).hasFDerivAt.add_const c).differentiableAt
  have hφ_fderiv : ∀ z, toEuclideanLin.symm (fderiv ℝ φ z : _ →ₗ[ℝ] _) = F := fun z ↦ by
    have hf : fderiv ℝ φ z = toEuclideanCLM (𝕜 := ℝ) F :=
      ((toEuclideanCLM (𝕜 := ℝ) F).hasFDerivAt.add_const c).fderiv
    rw [hf]; exact toEuclideanLin.symm_apply_apply F
  have himg : φ '' weightedClosedBall M₀ 0 1 ⊆ weightedClosedBall M₁ (φ 0) 3 := by
    simpa only [mul_one] using image_subset_weightedClosedBall_of_stretchingFactor_le
      (x₀ := 0) (δ₀ := 1) (Λ := 3) hM₀ hM₁ hA₀ (by norm_num) hφ_diff.differentiableOn
      (fun z _ ↦ (hφ_fderiv z).symm ▸ hΛ.le)
  have hx_in : x ∈ weightedClosedBall M₀ 0 1 := by
    have h1 : ⟪x, M₀.toEuclideanLin x⟫_ℝ = 1 := by
      rw [inner_toEuclideanLin_eq_dotProduct]; simp [M₀, x, dotProduct, mulVec_diagonal]
    rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def, sub_zero,
      weightedNorm_def, h1, Real.sqrt_one]
  have hdist : weightedDist M₁ (φ 0) (φ x) = 3 := by
    have h9 : ⟪F.toEuclideanLin x, M₁.toEuclideanLin (F.toEuclideanLin x)⟫_ℝ = 9 := by
      rw [inner_toEuclideanLin_eq_dotProduct]; simp [M₁, F, x, dotProduct, mulVec_diagonal]
    rw [weightedDist_def, show φ 0 - φ x = -(F.toEuclideanLin x) by simp [φ], weightedNorm_neg,
      weightedNorm_def, h9, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hM₀, hM₁, hA₀, hPos₀, hPos₁, hΛ, hx_in, himg, hdist, fun r hr hmem ↦ ?_⟩
  rw [mem_weightedClosedBall_iff, hdist] at hmem; linarith

/-- Sharpness of the `IsUnit A₀` guard in the discrete-time MVT enclosure on `Fin 2`. -/
theorem discreteMVT_singular_counterexample_fin_two :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀ᵀ * A₀
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := A₁ᵀ * A₁
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ F.toEuclideanLin y
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
    ¬ IsUnit A₀ ∧ stretchingFactor A₀ A₁ F = 0 ∧
      x ∈ weightedClosedBall M₀ 0 1 ∧ φ x ∉ weightedClosedBall M₁ (φ 0) (0 * 1) := by
  dsimp only
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀ᵀ * A₀
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
  have hdet : A₀.det = 0 := by simp [A₀, det_diagonal]
  have hinv : A₀⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit A₀ (by simp [hdet])
  refine ⟨by rw [isUnit_iff_isUnit_det A₀, hdet]; exact not_isUnit_zero,
    by rw [stretchingFactor_def, hinv, Matrix.mul_zero, norm_zero], ?_, ?_⟩
  · have h0 : ⟪x, M₀.toEuclideanLin x⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_eq_dotProduct]; simp [M₀, A₀, x, dotProduct, mulVec_diagonal]
    rw [mem_weightedClosedBall_iff, weightedDist_comm, weightedDist_def, sub_zero,
      weightedNorm_def, h0, Real.sqrt_zero]; norm_num
  · rw [mem_weightedClosedBall_iff, transpose_one, Matrix.mul_one, map_zero, weightedDist_one,
      dist_zero_left, zero_mul, show ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x) = x by
        simp [toEuclideanLin, toLpLin_one]]
    simp [x, PiLp.norm_single]

/-- Active FTLE positivity witness on `Fin 2`. -/
theorem ftle_stretchingFactor_pos_fin_two :
    0 < ftle (stretchingFactor (Matrix.diagonal ![1, (2 : ℝ)])
      (Matrix.diagonal ![3, 1]) (Matrix.diagonal ![1, 4])) 2 := by
  rw [(discreteMVT_sharp_witness_fin_two 0).2.2.2.2.2.1]
  exact ftle_pos_of_one_lt (by norm_num) (by norm_num)

end Witnesses

end WeightedQuadraticNorm

end Matrix
