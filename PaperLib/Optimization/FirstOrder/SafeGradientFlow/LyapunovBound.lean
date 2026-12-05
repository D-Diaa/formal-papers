module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.TransientGrowth.Planar
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Optimization.FirstOrder.SafeGradientFlow.Stability

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous-Time Lyapunov Operators, Spectral Constants, and Perturbed Hurwitz Stability

Continuous-time quadratic Lyapunov operators and spectral decay constants for Hurwitz-stable
operators on finite-dimensional Euclidean spaces, exact square-root Lyapunov perturbed stability
bounds, and planar `EuclideanSpace ℝ (Fin 2)` witnesses under standard Lean axioms:

1. **Lyapunov operator & spectral constants**: `lyapunovMatrix`, `lyapunovOp`, `lyapunovRateMin`
   (`e₁ = (2 ‖P‖)⁻¹`), `lyapunovRateMax` (`e₂ = (2 λ_min(P))⁻¹`), positivity and ordering
   `0 < e₁ ≤ e₂`, algebraic Lyapunov identity `Aᵀ P + P A = -I`, Rayleigh-quotient sandwich, and
   self-adjoint specialization `P = -(1/2) A⁻¹` with `-e₂ ≤ λ ≤ -e₁`.
2. **Exact square-root Lyapunov perturbed stability bound**:
   `norm_sub_le_of_perturbed_hurwitz_lyapunov`, establishing forward basin trapping inside
   `Metric.ball uStar (min r₁ r₂)` and exponential decay at exact rate `e₁ * η * s` with
   ultimate error `(e₂ * ε) / (s * e₁ ^ 2)`.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: `exists_planar_sgf_hurwitz_stability_fin2` and
   `exists_nonsymm_hurwitz_transient_growth_fin2`.

## Main declarations

- `PaperLib.Optimization.lyapunovMatrix`, `PaperLib.Optimization.lyapunovOp`,
  `PaperLib.Optimization.lyapunovRateMin`, `PaperLib.Optimization.lyapunovRateMax`,
  `PaperLib.Optimization.lyapunovMatrix_posDef`,
  `PaperLib.Optimization.inner_lyapunovOp_eq_lyapunovBilinForm`,
  `PaperLib.Optimization.two_mul_inner_lyapunovOp_apply`,
  `PaperLib.Optimization.lyapunovRateMin_pos`, `PaperLib.Optimization.lyapunovRateMax_pos`,
  `PaperLib.Optimization.lyapunovRateMin_le_lyapunovRateMax`,
  `PaperLib.Optimization.lyapunovQuadratic_bounds_rate`,
  `PaperLib.Optimization.opNorm_lyapunovOp_eq`,
  `PaperLib.Optimization.lyapunovMatrix_eq_of_isSelfAdjoint`,
  `PaperLib.Optimization.eigenvalue_bounds_of_isSelfAdjoint_isHurwitzStable`,
  `PaperLib.Optimization.norm_sub_le_of_perturbed_hurwitz_lyapunov`.
- `PaperLib.Optimization.exists_planar_sgf_hurwitz_stability_fin2`,
  `PaperLib.Optimization.exists_nonsymm_hurwitz_transient_growth_fin2`.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser, 2003, DOI: 10.1007/978-3-0348-8081-7.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI: 10.1017/CBO9781139020411.
- A. Allibhoy and J. Cortés, *Control Barrier Function-Based Design of Gradient Flows for
  Constrained Nonlinear Programming*, IEEE Trans. Autom. Control 69(6) (2024), 3479–3494.
-/

public section

open Filter Matrix Set _root_.Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace PaperLib.Optimization

/-! ### 1. Continuous-Time Lyapunov Operator, Spectral Constants, and Perturbed Stability -/

section LyapunovPerturbed

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric matrix `lyapunovMatrix A` on `Matrix ι ι ℝ` representing the continuous-time
Lyapunov bilinear form `A.lyapunovBilinForm` via `⟪u, (lyapunovMatrix A).toEuclideanLin v⟫ =
A.lyapunovBilinForm u v`. -/
@[expose]
noncomputable def lyapunovMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    A.lyapunovBilinForm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem lyapunovMatrix_def (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovMatrix A = Matrix.of fun i j ↦
      A.lyapunovBilinForm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem lyapunovMatrix_apply (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (i j : ι) :
    lyapunovMatrix A i j =
      A.lyapunovBilinForm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Continuous linear Lyapunov operator `P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι`
representing `A.lyapunovBilinForm`. -/
@[expose]
noncomputable def lyapunovOp (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (lyapunovMatrix A)

theorem lyapunovOp_def (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovOp A = Matrix.toEuclideanCLM (𝕜 := ℝ) (lyapunovMatrix A) :=
  rfl

theorem isHermitian_lyapunovMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (lyapunovMatrix A).IsHermitian := by
  ext i j
  simp [lyapunovMatrix_apply, ContinuousLinearMap.lyapunovBilinForm_symm]

theorem isSymm_lyapunovMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (lyapunovMatrix A).IsSymm :=
  isHermitian_lyapunovMatrix A

theorem inner_lyapunovOp_eq_lyapunovBilinForm
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, lyapunovOp A v⟫_ℝ = A.lyapunovBilinForm u v := by
  have hu : u = ∑ i : ι, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hsingle : ∀ i j : ι,
      ⟪EuclideanSpace.single i (1 : ℝ),
          lyapunovOp A (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        lyapunovMatrix A i j := fun i j ↦ by
    rw [lyapunovOp_def, Matrix.toEuclideanCLM_apply]
    simp [Matrix.toLpLin_apply, EuclideanSpace.inner_single_left, mulVec_single]
  have hsum_left : ∀ f : ι → EuclideanSpace ℝ ι, ∀ (c : ι → ℝ) (w : EuclideanSpace ℝ ι),
      A.lyapunovBilinForm (∑ i, c i • f i) w = ∑ i, c i * A.lyapunovBilinForm (f i) w := by
    intro f c w
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hA.lyapunovBilinForm_add_left,
        ContinuousLinearMap.lyapunovBilinForm_smul_left, ih]
  have hsum_right : ∀ f : ι → EuclideanSpace ℝ ι, ∀ (c : ι → ℝ) (w : EuclideanSpace ℝ ι),
      A.lyapunovBilinForm w (∑ i, c i • f i) = ∑ i, c i * A.lyapunovBilinForm w (f i) := by
    intro f c w
    rw [ContinuousLinearMap.lyapunovBilinForm_symm, hsum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.lyapunovBilinForm_symm]
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  rw [sum_inner, hsum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, map_sum, inner_sum, hsum_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_right, hsingle i j, lyapunovMatrix_apply]

theorem lyapunovOp_eq_lyapunovBilinForm_op
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (u v : EuclideanSpace ℝ ι) :
    ⟪lyapunovOp A u, v⟫_ℝ = A.lyapunovBilinForm u v := by
  rw [real_inner_comm, inner_lyapunovOp_eq_lyapunovBilinForm hA,
    ContinuousLinearMap.lyapunovBilinForm_symm]

theorem isSelfAdjoint_lyapunovOp (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsSelfAdjoint (lyapunovOp A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, lyapunovOp_def,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact Matrix.isSymmetric_toEuclideanLin_iff.2 (isHermitian_lyapunovMatrix A)

theorem lyapunovMatrix_posDef
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    (lyapunovMatrix A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_lyapunovMatrix A) fun c hc ↦ ?_
  rw [star_trivial]
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have hv_ne : v ≠ 0 := fun h0 ↦ hc (congrArg WithLp.ofLp h0)
  have hinner : c ⬝ᵥ (lyapunovMatrix A *ᵥ c) = A.lyapunovQuadratic v := by
    rw [← Matrix.inner_toEuclideanCLM (lyapunovMatrix A) v v, ← lyapunovOp_def,
      inner_lyapunovOp_eq_lyapunovBilinForm hA, ContinuousLinearMap.lyapunovQuadratic_def]
  rw [hinner]
  have hcoerc := hA.le_lyapunovQuadratic v
  have hpos : 0 < (1 / (2 * (‖A‖ + 1))) * ‖v‖ ^ 2 := by
    positivity [norm_pos_iff.2 hv_ne]
  exact hpos.trans_le hcoerc

/-- Algebraic Lyapunov identity for `lyapunovOp A`:
`⟪A u, lyapunovOp A v⟫ + ⟪u, lyapunovOp A (A v)⟫ = -⟪u, v⟫` for all `u, v`. -/
theorem inner_apply_lyapunovOp_add
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (u v : EuclideanSpace ℝ ι) :
    ⟪A u, lyapunovOp A v⟫_ℝ + ⟪u, lyapunovOp A (A v)⟫_ℝ = -⟪u, v⟫_ℝ := by
  rw [inner_lyapunovOp_eq_lyapunovBilinForm hA (A u) v,
    inner_lyapunovOp_eq_lyapunovBilinForm hA u (A v),
    ContinuousLinearMap.lyapunovBilinForm_symm A (A u) v]
  have h1 := hA.two_mul_lyapunovBilinForm_apply (u + v)
  have h2 := hA.two_mul_lyapunovBilinForm_apply u
  have h3 := hA.two_mul_lyapunovBilinForm_apply v
  rw [map_add, hA.lyapunovBilinForm_add_left, hA.lyapunovBilinForm_add_right,
    hA.lyapunovBilinForm_add_right, norm_add_sq_real] at h1
  linarith

theorem two_mul_inner_lyapunovOp_apply
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (u : EuclideanSpace ℝ ι) :
    2 * ⟪u, lyapunovOp A (A u)⟫_ℝ = -(‖u‖ ^ 2) := by
  rw [inner_lyapunovOp_eq_lyapunovBilinForm hA]
  exact hA.two_mul_lyapunovBilinForm_apply u

theorem matrix_lyapunov_eq_neg_one
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    let M : Matrix ι ι ℝ := LinearMap.toMatrix
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
      (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    Mᵀ * lyapunovMatrix A + lyapunovMatrix A * M = -1 := by
  intro M
  have hAe : ∀ k j : ι, (A (EuclideanSpace.single j (1 : ℝ))).ofLp k = M k j := fun k j ↦ by
    have hbas : (EuclideanSpace.basisFun ι ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
      ext r; simp [EuclideanSpace.basisFun_apply]
    simp [M, LinearMap.toMatrix_apply, hbas, EuclideanSpace.basisFun_repr]
  have hPe : ∀ k j : ι, (lyapunovOp A (EuclideanSpace.single j (1 : ℝ))).ofLp k =
      lyapunovMatrix A k j := fun k j ↦ by
    rw [lyapunovOp_def, Matrix.toEuclideanCLM_apply]
    simp [Matrix.toLpLin_apply, EuclideanSpace.single]
  ext i j
  have h := inner_apply_lyapunovOp_add hA
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hlhs1 : ⟪A (EuclideanSpace.single i 1), lyapunovOp A (EuclideanSpace.single j 1)⟫_ℝ =
      (Mᵀ * lyapunovMatrix A) i j := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, hPe, hAe, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hlhs2 : ⟪EuclideanSpace.single i 1, lyapunovOp A (A (EuclideanSpace.single j 1))⟫_ℝ =
      (lyapunovMatrix A * M) i j := by
    have hadj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_lyapunovOp A)) (EuclideanSpace.single i (1 : ℝ))
      (A (EuclideanSpace.single j (1 : ℝ)))
    change ⟪lyapunovOp A (EuclideanSpace.single i 1), A (EuclideanSpace.single j 1)⟫_ℝ =
      ⟪EuclideanSpace.single i 1, lyapunovOp A (A (EuclideanSpace.single j 1))⟫_ℝ at hadj
    rw [← hadj, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, hAe, hPe, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, (isSymm_lyapunovMatrix A).apply k i]
  have hrhs : -⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      (-1 : Matrix ι ι ℝ) i j := by
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply]
  rw [Matrix.add_apply, ← hlhs1, ← hlhs2, h, hrhs]

/-- Lower spectral decay rate `e₁ = 1 / (2 * λ_max(P)) = 1 / (2 * ‖lyapunovOp A‖) > 0`
associated with a Hurwitz-stable operator `A` on a nonempty Euclidean space. -/
@[expose]
noncomputable def lyapunovRateMin [Nonempty ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : A.IsHurwitzStable) : ℝ :=
  1 / (2 * (lyapunovMatrix_posDef hA).isHermitian.maxEigenvalue)

/-- Upper spectral decay rate `e₂ = 1 / (2 * λ_min(P)) > 0` associated with a Hurwitz-stable
operator `A` on a nonempty Euclidean space. -/
@[expose]
noncomputable def lyapunovRateMax [Nonempty ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : A.IsHurwitzStable) : ℝ :=
  1 / (2 * (lyapunovMatrix_posDef hA).isHermitian.minEigenvalue)

theorem lyapunovRateMin_def [Nonempty ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : A.IsHurwitzStable) :
    lyapunovRateMin A hA = 1 / (2 * (lyapunovMatrix_posDef hA).isHermitian.maxEigenvalue) :=
  rfl

theorem lyapunovRateMax_def [Nonempty ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : A.IsHurwitzStable) :
    lyapunovRateMax A hA = 1 / (2 * (lyapunovMatrix_posDef hA).isHermitian.minEigenvalue) :=
  rfl

theorem lyapunovRateMax_pos [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    0 < lyapunovRateMax A hA := by
  have hmin := (lyapunovMatrix_posDef hA).minEigenvalue_pos
  rw [lyapunovRateMax_def]
  positivity

theorem lyapunovRateMin_le_lyapunovRateMax [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    lyapunovRateMin A hA ≤ lyapunovRateMax A hA := by
  have hmin := (lyapunovMatrix_posDef hA).minEigenvalue_pos
  have hle := (lyapunovMatrix_posDef hA).isHermitian.minEigenvalue_le_maxEigenvalue
  rw [lyapunovRateMin_def, lyapunovRateMax_def]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem lyapunovRateMin_pos [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    0 < lyapunovRateMin A hA := by
  have hmin := (lyapunovMatrix_posDef hA).minEigenvalue_pos
  have hmax := hmin.trans_le (lyapunovMatrix_posDef hA).isHermitian.minEigenvalue_le_maxEigenvalue
  rw [lyapunovRateMin_def]
  positivity

theorem opNorm_lyapunovOp_eq [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    ‖lyapunovOp A‖ = 1 / (2 * lyapunovRateMin A hA) := by
  have hpd := lyapunovMatrix_posDef hA
  have hmax_pos : 0 < hpd.isHermitian.maxEigenvalue :=
    hpd.minEigenvalue_pos.trans_le hpd.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [lyapunovOp_def, Matrix.l2_opNorm_toEuclideanCLM, hpd.posSemidef.l2_opNorm_eq_maxEigenvalue,
    lyapunovRateMin_def]
  field_simp [hmax_pos.ne']

theorem lyapunovRateMin_eq_inv_two_mul_opNorm [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    lyapunovRateMin A hA = 1 / (2 * ‖lyapunovOp A‖) := by
  rw [opNorm_lyapunovOp_eq hA]
  have he1 := lyapunovRateMin_pos hA
  field_simp [he1.ne']

theorem abs_lyapunovBilinForm_le_rate [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (u v : EuclideanSpace ℝ ι) :
    |A.lyapunovBilinForm u v| ≤ (1 / (2 * lyapunovRateMin A hA)) * ‖u‖ * ‖v‖ := by
  rw [← inner_lyapunovOp_eq_lyapunovBilinForm hA, ← opNorm_lyapunovOp_eq hA]
  calc |⟪u, lyapunovOp A v⟫_ℝ|
      ≤ ‖u‖ * ‖lyapunovOp A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖lyapunovOp A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((lyapunovOp A).le_opNorm v) (norm_nonneg u)
    _ = ‖lyapunovOp A‖ * ‖u‖ * ‖v‖ := by ring

theorem norm_lyapunovOp_apply_le [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (v : EuclideanSpace ℝ ι) :
    ‖lyapunovOp A v‖ ≤ (1 / (2 * lyapunovRateMin A hA)) * ‖v‖ := by
  rw [← opNorm_lyapunovOp_eq hA]
  exact (lyapunovOp A).le_opNorm v

/-- Two-sided Rayleigh-quotient sandwich for `A.lyapunovQuadratic`:
`(1 / (2 * e₂)) * ‖v‖ ^ 2 ≤ A.lyapunovQuadratic v ≤ (1 / (2 * e₁)) * ‖v‖ ^ 2`. -/
theorem lyapunovQuadratic_bounds_rate [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (v : EuclideanSpace ℝ ι) :
    (1 / (2 * lyapunovRateMax A hA)) * ‖v‖ ^ 2 ≤ A.lyapunovQuadratic v ∧
      A.lyapunovQuadratic v ≤ (1 / (2 * lyapunovRateMin A hA)) * ‖v‖ ^ 2 := by
  have hpd := lyapunovMatrix_posDef hA
  have hmin_pos : 0 < hpd.isHermitian.minEigenvalue := hpd.minEigenvalue_pos
  have hmax_pos : 0 < hpd.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hpd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hquad_eq : A.lyapunovQuadratic v = ⟪v, (lyapunovMatrix A).toEuclideanLin v⟫_ℝ := by
    rw [ContinuousLinearMap.lyapunovQuadratic_def, ← inner_lyapunovOp_eq_lyapunovBilinForm hA,
      lyapunovOp_def, Matrix.toEuclideanCLM_apply]
  have hlow := hpd.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
  have hup := hpd.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
  rw [RCLike.re_to_real, ← hquad_eq] at hlow hup
  have he2 : 1 / (2 * lyapunovRateMax A hA) = hpd.isHermitian.minEigenvalue := by
    rw [lyapunovRateMax_def]; field_simp [hmin_pos.ne']
  have he1 : 1 / (2 * lyapunovRateMin A hA) = hpd.isHermitian.maxEigenvalue := by
    rw [lyapunovRateMin_def]; field_simp [hmax_pos.ne']
  rw [he2, he1]
  exact ⟨hlow, hup⟩

/-- **Self-adjoint specialization of the Lyapunov matrix**: if `A` is Hurwitz stable and symmetric
(`IsSelfAdjoint A`), then `lyapunovMatrix A = -(1 / 2 : ℝ) • M⁻¹`, where `M` is the matrix of
`A` in the standard orthonormal basis. -/
theorem lyapunovMatrix_eq_of_isSelfAdjoint
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (hAsymm : IsSelfAdjoint A) :
    let M : Matrix ι ι ℝ := LinearMap.toMatrix
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
      (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    lyapunovMatrix A = -(1 / 2 : ℝ) • M⁻¹ := by
  intro M
  have hM_symm : M.IsSymm := by
    ext i j
    have hAdj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hAsymm)
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
    change ⟪A (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      ⟪EuclideanSpace.single j (1 : ℝ), A (EuclideanSpace.single i (1 : ℝ))⟫_ℝ at hAdj
    have hM_act : ∀ k : ι, A (EuclideanSpace.single k 1) =
        WithLp.toLp 2 (M.col k) := fun k ↦ by
      apply WithLp.ofLp_injective 2
      ext r
      simp [M, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rw [hM_act j, hM_act i, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right] at hAdj
    simpa [Matrix.transpose_apply] using hAdj.symm
  have hM_hur : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hM_cp : M.charpoly = (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly :=
      LinearMap.charpoly_toMatrix _ _
    exact (ContinuousLinearMap.isHurwitzStable_iff.1 hA) z (hM_cp ▸ hz)
  have hM_det : M.det ≠ 0 := by
    intro hdet
    have hz : Polynomial.aeval (0 : ℂ) M.charpoly = 0 := by
      have hae : Polynomial.aeval (0 : ℂ) M.charpoly =
          (M.charpoly.map (algebraMap ℝ ℂ)).eval 0 := by
        rw [Polynomial.eval_map_algebraMap]
      rw [hae, ← Matrix.charpoly_map, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
      change (-1) ^ Fintype.card ι * (RingHom.mapMatrix (algebraMap ℝ ℂ) M).det = 0
      rw [← RingHom.map_det, hdet, map_zero, mul_zero]
    have hlt := (Matrix.isHurwitzStable_iff.1 hM_hur) 0 hz
    norm_num at hlt
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.2 hM_det
  have hQ_eq : Mᵀ * (-(1 / 2 : ℝ) • M⁻¹) + (-(1 / 2 : ℝ) • M⁻¹) * M = -1 := by
    rw [hM_symm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv M hM_unit,
      Matrix.nonsing_inv_mul M hM_unit, ← add_smul,
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul]
  have hlyap := matrix_lyapunov_eq_neg_one hA
  have hM_tr : Mᵀ.IsHurwitzStable := hM_hur.transpose
  have hdiff : Mᵀ * (lyapunovMatrix A - (-(1 / 2 : ℝ) • M⁻¹)) +
      (lyapunovMatrix A - (-(1 / 2 : ℝ) • M⁻¹)) * Mᵀᵀ = 0 := by
    rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hlyap,
      hQ_eq, sub_self]
  exact sub_eq_zero.1 (hM_tr.eq_zero_of_mul_add_mul_transpose_eq_zero hdiff)

/-- **Self-adjoint eigenvalue sandwich**: when `A` is symmetric and Hurwitz stable on a nonempty
Euclidean space, `-lyapunovRateMax A hA ≤ λ ≤ -lyapunovRateMin A hA` for every eigenvalue `λ` of
the matrix of `A`. -/
theorem eigenvalue_bounds_of_isSelfAdjoint_isHurwitzStable [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (hAsymm : IsSelfAdjoint A) :
    let M : Matrix ι ι ℝ := LinearMap.toMatrix
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
      (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    ∀ i : ι, ∃ (hM_symm : M.IsHermitian),
      -lyapunovRateMax A hA ≤ hM_symm.eigenvalues i ∧
      hM_symm.eigenvalues i ≤ -lyapunovRateMin A hA := by
  intro M
  have hM_symm : M.IsHermitian := by
    ext i j
    have hAdj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hAsymm)
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
    change ⟪A (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      ⟪EuclideanSpace.single j (1 : ℝ), A (EuclideanSpace.single i (1 : ℝ))⟫_ℝ at hAdj
    have hM_act : ∀ k : ι, A (EuclideanSpace.single k 1) = WithLp.toLp 2 (M.col k) := fun k ↦ by
      apply WithLp.ofLp_injective 2; ext r
      simp [M, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rw [hM_act j, hM_act i, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right] at hAdj
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using hAdj.symm
  have hM_hur : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hM_cp : M.charpoly = (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly :=
      LinearMap.charpoly_toMatrix _ _
    exact (ContinuousLinearMap.isHurwitzStable_iff.1 hA) z (hM_cp ▸ hz)
  have hP_eq : lyapunovMatrix A = -(1 / 2 : ℝ) • M⁻¹ :=
    lyapunovMatrix_eq_of_isSelfAdjoint hA hAsymm
  have hnegM_pd : (-M).PosDef := by
    refine (hM_symm.neg).posDef_iff_eigenvalues_pos.2 fun i ↦ ?_
    let v : EuclideanSpace ℝ ι := hM_symm.neg.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv1 : ‖v‖ = 1 := hM_symm.neg.eigenvectorBasis.norm_eq_one i
      rw [h0, norm_zero] at hv1
      exact zero_ne_one hv1
    have hv_mv : (-M) *ᵥ v.ofLp = (hM_symm.neg.eigenvalues i) • v.ofLp :=
      hM_symm.neg.mulVec_eigenvectorBasis i
    have hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ (fun k ↦ (v.ofLp k : ℂ)) =
        (-(hM_symm.neg.eigenvalues i) : ℂ) • (fun k ↦ (v.ofLp k : ℂ)) := by
      ext k
      have hk := congr_fun hv_mv k
      simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk
      have hsum : ∑ j : ι, algebraMap ℝ ℂ (M k j) * (v.ofLp j : ℂ) =
          ((∑ j : ι, M k j * v.ofLp j : ℝ) : ℂ) := by
        simp [Complex.coe_algebraMap]
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by simp only [mulVec, dotProduct] at hk; linarith)
    have hvc_ne : (fun k ↦ (v.ofLp k : ℂ)) ≠ 0 := fun h0 ↦ hv_ne <| by
      apply WithLp.ofLp_injective 2
      ext k
      simpa using congrFun h0 k
    have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector M).1 hM_hur
      (-(hM_symm.neg.eigenvalues i) : ℂ) (fun k ↦ (v.ofLp k : ℂ)) hvc_ne hmv
    simp only [Complex.neg_re, Complex.ofReal_re] at hlt
    linarith
  have hP_pos_eig : lyapunovMatrix A = (1 / 2 : ℝ) • (-M)⁻¹ := by
    have hinv_eq : M⁻¹ = -((-M)⁻¹) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [show -((-M)⁻¹) * M = (-M)⁻¹ * (-M) by simp]
      exact Matrix.nonsing_inv_mul (-M) (isUnit_iff_ne_zero.2 hnegM_pd.det_pos.ne')
    rw [hP_eq, hinv_eq, smul_neg, neg_smul, neg_neg]
  intro i
  let v : EuclideanSpace ℝ ι := hM_symm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM_symm.eigenvectorBasis.norm_eq_one i
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hMv : M *ᵥ v.ofLp = (hM_symm.eigenvalues i) • v.ofLp :=
    hM_symm.mulVec_eigenvectorBasis i
  have hnegMv : (-M) *ᵥ v.ofLp = (-hM_symm.eigenvalues i) • v.ofLp := by
    rw [Matrix.neg_mulVec, hMv, neg_smul]
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [PiLp.inner_apply] at h1
    simpa only [RCLike.inner_apply, conj_trivial, dotProduct] using h1
  have hneg_pos : 0 < -hM_symm.eigenvalues i := by
    have hdot := hnegM_pd.dotProduct_mulVec_pos (fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0))
    rw [star_trivial, hnegMv, dotProduct_smul, smul_eq_mul, hvv, mul_one] at hdot
    exact hdot
  have hinv_v : (-M)⁻¹ *ᵥ v.ofLp = (-hM_symm.eigenvalues i)⁻¹ • v.ofLp := by
    have h1 := congrArg (fun w ↦ (-M)⁻¹ *ᵥ w) hnegMv
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (-M) (isUnit_iff_ne_zero.2 hnegM_pd.det_pos.ne'),
      one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun w ↦ (-hM_symm.eigenvalues i)⁻¹ • w) h1
    rw [smul_smul, inv_mul_cancel₀ hneg_pos.ne', one_smul] at h2
    exact h2.symm
  have hPv : (lyapunovMatrix A) *ᵥ v.ofLp =
      ((1 / 2 : ℝ) * (-hM_symm.eigenvalues i)⁻¹) • v.ofLp := by
    rw [hP_pos_eig, Matrix.smul_mulVec, hinv_v, smul_smul]
  have hquad_v : A.lyapunovQuadratic v = 1 / (2 * (-hM_symm.eigenvalues i)) := by
    rw [ContinuousLinearMap.lyapunovQuadratic_def, ← inner_lyapunovOp_eq_lyapunovBilinForm hA,
      lyapunovOp_def, Matrix.inner_toEuclideanCLM, hPv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    simp only [one_div, mul_inv]
  have hsand := lyapunovQuadratic_bounds_rate hA v
  simp only [hquad_v, hv_norm, one_pow, mul_one] at hsand
  refine ⟨hM_symm, ?_, ?_⟩
  · have hinv_ge : 1 / (2 * lyapunovRateMax A hA) ≤ 1 / (2 * (-hM_symm.eigenvalues i)) :=
      hsand.1
    have he2 : 0 < lyapunovRateMax A hA := lyapunovRateMax_pos hA
    have hle_e2 : -hM_symm.eigenvalues i ≤ lyapunovRateMax A hA := by
      have h1 := one_div_le_one_div_of_le (by positivity) hinv_ge
      simp only [one_div_one_div] at h1
      linarith
    linarith
  · have hinv_le : 1 / (2 * (-hM_symm.eigenvalues i)) ≤ 1 / (2 * lyapunovRateMin A hA) :=
      hsand.2
    have he1_le : lyapunovRateMin A hA ≤ -hM_symm.eigenvalues i := by
      have h1 := one_div_le_one_div_of_le (by positivity [lyapunovRateMin_pos hA]) hinv_le
      simp only [one_div_one_div] at h1
      linarith
    linarith

private lemma first_hit_nonneg_of_continuousOn {g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hg : ContinuousOn g (Icc a u)) (hga : g a < 0) (hgu : 0 ≤ g u) :
    ∃ tstar ∈ Ioc a u, g tstar = 0 ∧ ∀ s ∈ Ico a tstar, g s < 0 := by
  let S : Set ℝ := {s ∈ Icc a u | 0 ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨u, ⟨hau, le_rfl⟩, hgu⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Ico a tstar, g s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ 0 := by
    have hcont : ContinuousWithinAt g (Ico a tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩


private noncomputable def lyapunovSqrtOp
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.posSemidefRpow (1 / 2) (lyapunovMatrix A))

private lemma lyapunovSqrtOp_comp_self
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable) :
    (lyapunovSqrtOp A).comp (lyapunovSqrtOp A) = lyapunovOp A := by
  rw [lyapunovSqrtOp, lyapunovOp_def, ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1
  have hP := lyapunovMatrix_posDef hA
  calc Matrix.posSemidefRpow (1 / 2) (lyapunovMatrix A) *
          Matrix.posSemidefRpow (1 / 2) (lyapunovMatrix A)
      = Matrix.posSemidefRpow ((1 / 2 : ℝ) + (1 / 2 : ℝ)) (lyapunovMatrix A) :=
        Matrix.posSemidefRpow_mul_posSemidefRpow hP.posSemidef (1 / 2) (1 / 2)
    _ = Matrix.posSemidefRpow 1 (lyapunovMatrix A) := by norm_num
    _ = lyapunovMatrix A := Matrix.posSemidefRpow_one hP.isHermitian

private lemma isSelfAdjoint_lyapunovSqrtOp
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsSelfAdjoint (lyapunovSqrtOp A) := by
  rw [lyapunovSqrtOp, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change (Matrix.toEuclideanLin (Matrix.posSemidefRpow (1 / 2) (lyapunovMatrix A))).IsSymmetric
  exact Matrix.isSymmetric_toEuclideanLin_iff.2
    (Matrix.isHermitian_posSemidefRpow (1 / 2) (lyapunovMatrix A))

private lemma inner_lyapunovSqrtOp_right
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (x y : EuclideanSpace ℝ ι) :
    ⟪lyapunovSqrtOp A x, lyapunovSqrtOp A y⟫_ℝ = ⟪lyapunovOp A x, y⟫_ℝ := by
  have hadjS := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_lyapunovSqrtOp A)
  have hadjP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_lyapunovOp A)
  have h1 : ⟪lyapunovSqrtOp A x, lyapunovSqrtOp A y⟫_ℝ =
      ⟪x, (lyapunovSqrtOp A).comp (lyapunovSqrtOp A) y⟫_ℝ :=
    hadjS x (lyapunovSqrtOp A y)
  rw [h1, lyapunovSqrtOp_comp_self hA]
  exact (hadjP x y).symm

private lemma norm_sq_lyapunovSqrtOp
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (v : EuclideanSpace ℝ ι) :
    ‖lyapunovSqrtOp A v‖ ^ 2 = A.lyapunovQuadratic v := by
  rw [← real_inner_self_eq_norm_sq, inner_lyapunovSqrtOp_right hA,
    lyapunovOp_eq_lyapunovBilinForm_op hA, ContinuousLinearMap.lyapunovQuadratic_def]

private lemma lyapunovSqrtOp_bounds [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (v : EuclideanSpace ℝ ι) :
    (1 / Real.sqrt (2 * lyapunovRateMax A hA)) * ‖v‖ ≤ ‖lyapunovSqrtOp A v‖ ∧
      ‖lyapunovSqrtOp A v‖ ≤ (1 / Real.sqrt (2 * lyapunovRateMin A hA)) * ‖v‖ := by
  have he1 : 0 < lyapunovRateMin A hA := lyapunovRateMin_pos hA
  have he2 : 0 < lyapunovRateMax A hA := lyapunovRateMax_pos hA
  have hbounds := lyapunovQuadratic_bounds_rate hA v
  have hlow_sq : ((1 / Real.sqrt (2 * lyapunovRateMax A hA)) * ‖v‖) ^ 2 ≤
      ‖lyapunovSqrtOp A v‖ ^ 2 := by
    rw [norm_sq_lyapunovSqrtOp hA, mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity)]
    simpa [one_div] using hbounds.1
  have hup_sq : ‖lyapunovSqrtOp A v‖ ^ 2 ≤
      ((1 / Real.sqrt (2 * lyapunovRateMin A hA)) * ‖v‖) ^ 2 := by
    rw [norm_sq_lyapunovSqrtOp hA, mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity)]
    simpa [one_div] using hbounds.2
  exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hlow_sq,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hup_sq⟩

private lemma norm_le_sqrt_mul_lyapunovSqrtOp [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ Real.sqrt (2 * lyapunovRateMax A hA) * ‖lyapunovSqrtOp A v‖ := by
  have he2 : 0 < lyapunovRateMax A hA := lyapunovRateMax_pos hA
  have hpos : 0 < Real.sqrt (2 * lyapunovRateMax A hA) := Real.sqrt_pos.2 (by positivity)
  have h1 := (lyapunovSqrtOp_bounds hA v).1
  calc ‖v‖ = Real.sqrt (2 * lyapunovRateMax A hA) *
        ((1 / Real.sqrt (2 * lyapunovRateMax A hA)) * ‖v‖) := by
        field_simp [hpos.ne']
    _ ≤ Real.sqrt (2 * lyapunovRateMax A hA) * ‖lyapunovSqrtOp A v‖ :=
        mul_le_mul_of_nonneg_left h1 hpos.le

private lemma perturbed_hurwitz_deriv_le [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    (F₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (uStar : EuclideanSpace ℝ ι)
    {r₁ r₂ L η ε s : ℝ} (hL : 0 < L) (hη : 0 < η) (hε : 0 ≤ ε)
    (hs_pos : 0 < s)
    (hrem : ∀ u ∈ Metric.ball uStar r₂, ‖F₀ u - A (u - uStar)‖ ≤ L * ‖u - uStar‖ ^ 2)
    (hrad : (lyapunovRateMin A hA / L) * (1 - s) < min r₁ r₂)
    (uval δval : EuclideanSpace ℝ ι)
    (hδval : uval ∈ Metric.ball uStar r₁ → ‖δval‖ ≤ ε)
    (hVt : ‖lyapunovSqrtOp A (uval - uStar)‖ ≤
      (1 / Real.sqrt (2 * lyapunovRateMax A hA)) * ((lyapunovRateMin A hA / L) * (1 - s))) :
    NormedSpace.normTangentPos (lyapunovSqrtOp A (uval - uStar))
        (lyapunovSqrtOp A (η • (F₀ uval + δval))) ≤
      -(lyapunovRateMin A hA * η * s) * ‖lyapunovSqrtOp A (uval - uStar)‖ +
        (η * Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) * ε := by
  have he1 : 0 < lyapunovRateMin A hA := lyapunovRateMin_pos hA
  have he2 : 0 < lyapunovRateMax A hA := lyapunovRateMax_pos hA
  have he12 : lyapunovRateMin A hA ≤ lyapunovRateMax A hA := lyapunovRateMin_le_lyapunovRateMax hA
  have hnorm_le : ‖uval - uStar‖ ≤ (lyapunovRateMin A hA / L) * (1 - s) := by
    have h1 := norm_le_sqrt_mul_lyapunovSqrtOp hA (uval - uStar)
    have hpos : 0 < Real.sqrt (2 * lyapunovRateMax A hA) := Real.sqrt_pos.2 (by positivity)
    calc ‖uval - uStar‖
        ≤ Real.sqrt (2 * lyapunovRateMax A hA) * ‖lyapunovSqrtOp A (uval - uStar)‖ := h1
      _ ≤ Real.sqrt (2 * lyapunovRateMax A hA) *
            ((1 / Real.sqrt (2 * lyapunovRateMax A hA)) *
              ((lyapunovRateMin A hA / L) * (1 - s))) :=
          mul_le_mul_of_nonneg_left hVt hpos.le
      _ = (lyapunovRateMin A hA / L) * (1 - s) := by field_simp [hpos.ne']
  have hut_ball : uval ∈ Metric.ball uStar (min r₁ r₂) :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hnorm_le.trans_lt hrad)
  have hut_r1 : uval ∈ Metric.ball uStar r₁ := Metric.ball_subset_ball (min_le_left r₁ r₂) hut_ball
  have hut_r2 : uval ∈ Metric.ball uStar r₂ := Metric.ball_subset_ball (min_le_right r₁ r₂) hut_ball
  have hδt : ‖δval‖ ≤ ε := hδval hut_r1
  have hRt : ‖F₀ uval - A (uval - uStar)‖ ≤ L * ‖uval - uStar‖ ^ 2 := hrem uval hut_r2
  by_cases he0 : lyapunovSqrtOp A (uval - uStar) = 0
  · have hu_eq : uval = uStar := by
      have h0 : ‖uval - uStar‖ ≤ 0 := by
        simpa [he0] using norm_le_sqrt_mul_lyapunovSqrtOp hA (uval - uStar)
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
    have hF0 : F₀ uval = 0 := by
      have hzero : ‖F₀ uval‖ ≤ 0 := by simpa [hu_eq] using hrem uval hut_r2
      exact norm_eq_zero.1 (le_antisymm hzero (norm_nonneg _))
    simp only [he0, NormedSpace.normTangentPos_zero_left, hF0, zero_add, norm_zero, mul_zero,
      map_smul, norm_smul, Real.norm_of_nonneg hη.le]
    have hSδ : ‖lyapunovSqrtOp A δval‖ ≤
        (1 / Real.sqrt (2 * lyapunovRateMin A hA)) * ε :=
      (lyapunovSqrtOp_bounds hA δval).2.trans (mul_le_mul_of_nonneg_left hδt (by positivity))
    have hcoef : (1 / Real.sqrt (2 * lyapunovRateMin A hA)) ≤
        Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA) := by
      have h1 : Real.sqrt (2 * lyapunovRateMin A hA) ≤ Real.sqrt (2 * lyapunovRateMax A hA) :=
        Real.sqrt_le_sqrt (by linarith)
      have h2 : 1 / Real.sqrt (2 * lyapunovRateMin A hA) =
          Real.sqrt (2 * lyapunovRateMin A hA) / (2 * lyapunovRateMin A hA) := by
        rw [div_eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne' (by positivity), one_mul,
          Real.mul_self_sqrt (by positivity)]
      rw [h2]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    calc η * ‖lyapunovSqrtOp A δval‖
        ≤ η * ((1 / Real.sqrt (2 * lyapunovRateMin A hA)) * ε) :=
          mul_le_mul_of_nonneg_left hSδ hη.le
      _ ≤ η * ((Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hε) hη.le
      _ = (η * Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) * ε := by
          ring
  · have hVpos : 0 < ‖lyapunovSqrtOp A (uval - uStar)‖ := norm_pos_iff.2 he0
    rw [ODE.normTangentPos_eq_inner_div_norm he0]
    have hPerr : ⟪lyapunovSqrtOp A (uval - uStar), lyapunovSqrtOp A (η • (F₀ uval + δval))⟫_ℝ =
        η * (⟪lyapunovOp A (uval - uStar), A (uval - uStar)⟫_ℝ +
          ⟪lyapunovOp A (uval - uStar), F₀ uval - A (uval - uStar)⟫_ℝ +
          ⟪lyapunovOp A (uval - uStar), δval⟫_ℝ) := by
      have hsplit : F₀ uval + δval =
          A (uval - uStar) + (F₀ uval - A (uval - uStar)) + δval := by abel
      rw [map_smul, real_inner_smul_right, inner_lyapunovSqrtOp_right hA, hsplit,
        inner_add_right, inner_add_right]
    have hlyap_diag : ⟪lyapunovOp A (uval - uStar), A (uval - uStar)⟫_ℝ =
        -(1 / 2 : ℝ) * ‖uval - uStar‖ ^ 2 := by
      have hadj := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (isSelfAdjoint_lyapunovOp A)) (uval - uStar) (A (uval - uStar))
      change ⟪lyapunovOp A (uval - uStar), A (uval - uStar)⟫_ℝ =
        ⟪uval - uStar, lyapunovOp A (A (uval - uStar))⟫_ℝ at hadj
      linarith [two_mul_inner_lyapunovOp_apply hA (uval - uStar)]
    have hP_norm : ‖lyapunovOp A (uval - uStar)‖ ≤
        (1 / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖ :=
      norm_lyapunovOp_apply_le hA (uval - uStar)
    have hP_R : ⟪lyapunovOp A (uval - uStar), F₀ uval - A (uval - uStar)⟫_ℝ ≤
        (L / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖ ^ 3 := by
      calc ⟪lyapunovOp A (uval - uStar), F₀ uval - A (uval - uStar)⟫_ℝ
          ≤ ‖lyapunovOp A (uval - uStar)‖ * ‖F₀ uval - A (uval - uStar)‖ :=
            real_inner_le_norm _ _
        _ ≤ ((1 / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖) * (L * ‖uval - uStar‖ ^ 2) :=
            mul_le_mul hP_norm hRt (norm_nonneg _) (by positivity)
        _ = (L / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖ ^ 3 := by ring
    have hP_norm_V : ‖lyapunovOp A (uval - uStar)‖ ≤
        (Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) *
          ‖lyapunovSqrtOp A (uval - uStar)‖ := by
      have herr_le := norm_le_sqrt_mul_lyapunovSqrtOp hA (uval - uStar)
      calc ‖lyapunovOp A (uval - uStar)‖
          ≤ (1 / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖ := hP_norm
        _ ≤ (1 / (2 * lyapunovRateMin A hA)) *
              (Real.sqrt (2 * lyapunovRateMax A hA) * ‖lyapunovSqrtOp A (uval - uStar)‖) :=
            mul_le_mul_of_nonneg_left herr_le (by positivity)
        _ = (Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) *
              ‖lyapunovSqrtOp A (uval - uStar)‖ := by ring
    have hP_δ : ⟪lyapunovOp A (uval - uStar), δval⟫_ℝ ≤
        (Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) *
          ε * ‖lyapunovSqrtOp A (uval - uStar)‖ := by
      calc ⟪lyapunovOp A (uval - uStar), δval⟫_ℝ
          ≤ ‖lyapunovOp A (uval - uStar)‖ * ‖δval‖ := real_inner_le_norm _ _
        _ ≤ ((Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) *
              ‖lyapunovSqrtOp A (uval - uStar)‖) * ε :=
            mul_le_mul hP_norm_V hδt (norm_nonneg _) (by positivity)
        _ = (Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) *
              ε * ‖lyapunovSqrtOp A (uval - uStar)‖ := by ring
    have hs_le_fac : s ≤ 1 - (L / lyapunovRateMin A hA) * ‖uval - uStar‖ := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_le (div_pos hL he1).le
      have hEq : (L / lyapunovRateMin A hA) * ((lyapunovRateMin A hA / L) * (1 - s)) = 1 - s := by
        field_simp [he1.ne', hL.ne']
      linarith
    have herr_low : 2 * lyapunovRateMin A hA * ‖lyapunovSqrtOp A (uval - uStar)‖ ^ 2 ≤
        ‖uval - uStar‖ ^ 2 := by
      have h2 := (lyapunovQuadratic_bounds_rate hA (uval - uStar)).2
      rw [← norm_sq_lyapunovSqrtOp hA] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * lyapunovRateMin A hA)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * lyapunovRateMin A hA ≠ 0),
        one_mul] at h3
    have hquad_main : -(1 / 2 : ℝ) * ‖uval - uStar‖ ^ 2 +
        (L / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖ ^ 3 ≤
        -(lyapunovRateMin A hA * s) * ‖lyapunovSqrtOp A (uval - uStar)‖ ^ 2 := by
      have hstep1 : s * ‖uval - uStar‖ ^ 2 ≤
          (1 - (L / lyapunovRateMin A hA) * ‖uval - uStar‖) * ‖uval - uStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hs_le_fac (sq_nonneg _)
      have hstep2 : s * (2 * lyapunovRateMin A hA * ‖lyapunovSqrtOp A (uval - uStar)‖ ^ 2) ≤
          s * ‖uval - uStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_left herr_low hs_pos.le
      have hrew : -(1 / 2 : ℝ) * ‖uval - uStar‖ ^ 2 +
            (L / (2 * lyapunovRateMin A hA)) * ‖uval - uStar‖ ^ 3 =
          -(1 / 2 : ℝ) * ((1 - (L / lyapunovRateMin A hA) * ‖uval - uStar‖) *
            ‖uval - uStar‖ ^ 2) := by
        field_simp [he1.ne']; ring
      rw [hrew]
      linarith
    calc ⟪lyapunovSqrtOp A (uval - uStar), lyapunovSqrtOp A (η • (F₀ uval + δval))⟫_ℝ /
          ‖lyapunovSqrtOp A (uval - uStar)‖
        = (η * (⟪lyapunovOp A (uval - uStar), A (uval - uStar)⟫_ℝ +
            ⟪lyapunovOp A (uval - uStar), F₀ uval - A (uval - uStar)⟫_ℝ +
            ⟪lyapunovOp A (uval - uStar), δval⟫_ℝ)) /
            ‖lyapunovSqrtOp A (uval - uStar)‖ := by rw [hPerr]
      _ ≤ (η * (-(lyapunovRateMin A hA * s) * ‖lyapunovSqrtOp A (uval - uStar)‖ ^ 2 +
            (Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) *
              ε * ‖lyapunovSqrtOp A (uval - uStar)‖)) /
            ‖lyapunovSqrtOp A (uval - uStar)‖ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hlyap_diag, hP_R, hquad_main, hP_δ]) hη.le)
            hVpos.le
      _ = -(lyapunovRateMin A hA * η * s) * ‖lyapunovSqrtOp A (uval - uStar)‖ +
            (η * Real.sqrt (2 * lyapunovRateMax A hA) / (2 * lyapunovRateMin A hA)) * ε := by
          field_simp [hVpos.ne']

/-- **Exact Square-Root Lyapunov Perturbed Hurwitz Stability Theorem**:
let `[Nonempty ι]`, `hA : A.IsHurwitzStable`, `e₁ := lyapunovRateMin A hA`, and
`e₂ := lyapunovRateMax A hA`. Suppose `F₀` has quadratic Taylor remainder `‖F₀ u - A (u - uStar)‖ ≤
L * ‖u - uStar‖ ^ 2` on `Metric.ball uStar r₂`, `s > max 0 (1 - r * L / e₁)` (`r := min r₁ r₂`)
satisfies `e₁⁻¹ ^ 3 * e₂ * L * ε < s - s ^ 2`, and `u : ℝ → EuclideanSpace ℝ ι` is continuous on
`[t₀, ∞)` with right-hand derivative `η • (F₀ (u t) + δ t)` and conditional disturbance bound
`u t ∈ Metric.ball uStar r₁ → ‖δ t‖ ≤ ε`. Then for any initial state satisfying
`‖u t₀ - uStar‖ ≤ Real.sqrt (e₁ / e₂) * (e₁ / L) * (1 - s)`, every `t ≥ t₀` satisfies:
1. `‖u t - uStar‖ ≤ (e₁ / L) * (1 - s)` and `u t ∈ Metric.ball uStar r`,
2. `‖u t - uStar‖ ≤ Real.sqrt (e₂ / e₁) * Real.exp (-e₁ * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
   (e₂ * ε) / (s * e₁ ^ 2) * (1 - Real.exp (-e₁ * η * s * (t - t₀)))`,
3. `‖u t - uStar‖ ≤ Real.sqrt (e₂ / e₁) * Real.exp (-e₁ * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
   (e₂ * ε) / (s * e₁ ^ 2)`. -/
theorem norm_sub_le_of_perturbed_hurwitz_lyapunov [Nonempty ι]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : A.IsHurwitzStable)
    {F₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {uStar : EuclideanSpace ℝ ι}
    {r₁ r₂ L η ε s t₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hL : 0 < L)
    (hη : 0 < η) (hε : 0 ≤ ε)
    (hrem : ∀ u ∈ Metric.ball uStar r₂, ‖F₀ u - A (u - uStar)‖ ≤ L * ‖u - uStar‖ ^ 2)
    (hs_gt : max 0 (1 - min r₁ r₂ * L / lyapunovRateMin A hA) < s)
    (hs_basin :
      (lyapunovRateMin A hA)⁻¹ ^ 3 * lyapunovRateMax A hA * L * ε < s - s ^ 2)
    {u δ : ℝ → EuclideanSpace ℝ ι}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hu_deriv : ∀ t ≥ t₀, HasDerivWithinAt u (η • (F₀ (u t) + δ t)) (Set.Ici t) t)
    (hδ : ∀ t ≥ t₀, u t ∈ Metric.ball uStar r₁ → ‖δ t‖ ≤ ε)
    (hu₀ : ‖u t₀ - uStar‖ ≤
      Real.sqrt (lyapunovRateMin A hA / lyapunovRateMax A hA) *
        (lyapunovRateMin A hA / L) * (1 - s)) :
    ∀ t ≥ t₀,
      (‖u t - uStar‖ ≤ (lyapunovRateMin A hA / L) * (1 - s) ∧
        u t ∈ Metric.ball uStar (min r₁ r₂)) ∧
      ‖u t - uStar‖ ≤
        Real.sqrt (lyapunovRateMax A hA / lyapunovRateMin A hA) *
          Real.exp (-lyapunovRateMin A hA * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
          (lyapunovRateMax A hA * ε) / (s * (lyapunovRateMin A hA) ^ 2) *
            (1 - Real.exp (-lyapunovRateMin A hA * η * s * (t - t₀))) ∧
      ‖u t - uStar‖ ≤
        Real.sqrt (lyapunovRateMax A hA / lyapunovRateMin A hA) *
          Real.exp (-lyapunovRateMin A hA * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
          (lyapunovRateMax A hA * ε) / (s * (lyapunovRateMin A hA) ^ 2) := by
  classical
  set e₁ : ℝ := lyapunovRateMin A hA
  set e₂ : ℝ := lyapunovRateMax A hA
  have he₁ : 0 < e₁ := lyapunovRateMin_pos hA
  have he₂ : 0 < e₂ := lyapunovRateMax_pos hA
  have hs_pos : 0 < s := (le_max_left 0 _).trans_lt hs_gt
  have hs_lt_one : s < 1 := by
    have hs_sub : 0 < s - s ^ 2 := lt_of_le_of_lt (by positivity) hs_basin
    have hs_fac : 0 < s * (1 - s) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right hs_fac hs_pos.le)
  have hrad_lt : (e₁ / L) * (1 - s) < min r₁ r₂ := by
    have h1 : 1 - min r₁ r₂ * L / e₁ < s := (le_max_right 0 _).trans_lt hs_gt
    have h2 : 1 - s < min r₁ r₂ * L / e₁ := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 (div_pos he₁ hL)
    have hEq : (e₁ / L) * (min r₁ r₂ * L / e₁) = min r₁ r₂ := by field_simp [he₁.ne', hL.ne']
    rwa [hEq] at h3
  let V₂ : ℝ → ℝ := fun t ↦ ‖lyapunovSqrtOp A (u t - uStar)‖
  let V₂' : ℝ → ℝ := fun t ↦
    NormedSpace.normTangentPos (lyapunovSqrtOp A (u t - uStar))
      (lyapunovSqrtOp A (η • (F₀ (u t) + δ t)))
  have hV₂_cont : ContinuousOn V₂ (Set.Ici t₀) :=
    ((lyapunovSqrtOp A).continuous.comp_continuousOn (hu_cont.sub continuousOn_const)).norm
  have hV₂_deriv : ∀ t ≥ t₀, HasDerivWithinAt V₂ (V₂' t) (Set.Ici t) t := fun t ht ↦ by
    have hu' : HasDerivWithinAt (fun τ ↦ u τ - uStar) (η • (F₀ (u t) + δ t)) (Set.Ici t) t :=
      (hu_deriv t ht).sub_const uStar
    exact ODE.hasDerivWithinAt_norm ((lyapunovSqrtOp A).hasFDerivAt.comp_hasDerivWithinAt t hu')
  let cMax : ℝ := (1 / Real.sqrt (2 * e₂)) * ((e₁ / L) * (1 - s))
  let b : ℝ := e₁ * η * s
  let a : ℝ := (η * Real.sqrt (2 * e₂) / (2 * e₁)) * ε
  have hb : 0 < b := by positivity
  have hab_lt : a / b < cMax := by
    have hrew_ab : a / b = (Real.sqrt (2 * e₂) * ε) / (2 * s * e₁ ^ 2) := by
      dsimp [a, b]; field_simp [he₁.ne', hs_pos.ne', hη.ne']
    have hrew_c : cMax = (e₁ * (1 - s)) / (L * Real.sqrt (2 * e₂)) := by
      dsimp [cMax]; field_simp [hL.ne', (Real.sqrt_pos.2 (by positivity : 0 < 2 * e₂)).ne']
    rw [hrew_ab, hrew_c, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq2 : Real.sqrt (2 * e₂) * Real.sqrt (2 * e₂) = 2 * e₂ :=
      Real.mul_self_sqrt (by positivity)
    have h1 : Real.sqrt (2 * e₂) * ε * (L * Real.sqrt (2 * e₂)) = 2 * (e₂ * L * ε) := by
      calc Real.sqrt (2 * e₂) * ε * (L * Real.sqrt (2 * e₂))
          = (Real.sqrt (2 * e₂) * Real.sqrt (2 * e₂)) * (L * ε) := by ring
        _ = (2 * e₂) * (L * ε) := by rw [hsq2]
        _ = 2 * (e₂ * L * ε) := by ring
    have h2 : e₁ * (1 - s) * (2 * s * e₁ ^ 2) = 2 * (e₁ ^ 3 * (s - s ^ 2)) := by ring
    rw [h1, h2]
    have hbasin' : e₂ * L * ε < e₁ ^ 3 * (s - s ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left hs_basin (pow_pos he₁ 3)
      have hEq : e₁ ^ 3 * (e₁⁻¹ ^ 3 * e₂ * L * ε) = e₂ * L * ε := by
        rw [← mul_assoc (e₁ ^ 3), ← mul_assoc (e₁ ^ 3), ← mul_assoc (e₁ ^ 3),
          ← mul_pow, mul_inv_cancel₀ he₁.ne', one_pow, one_mul]
      rwa [hEq] at hmul
    linarith
  have hV₂_t₀ : V₂ t₀ ≤ cMax := by
    have h1 := (lyapunovSqrtOp_bounds hA (u t₀ - uStar)).2
    have h2 : (1 / Real.sqrt (2 * e₁)) * ‖u t₀ - uStar‖ ≤ cMax := by
      calc (1 / Real.sqrt (2 * e₁)) * ‖u t₀ - uStar‖
          ≤ (1 / Real.sqrt (2 * e₁)) * (Real.sqrt (e₁ / e₂) * (e₁ / L) * (1 - s)) :=
            mul_le_mul_of_nonneg_left hu₀ (by positivity)
        _ = ((1 / Real.sqrt (2 * e₁)) * Real.sqrt (e₁ / e₂)) * ((e₁ / L) * (1 - s)) := by ring
        _ = cMax := by
            congr 1
            rw [one_div, Real.sqrt_div he₁.le, ← one_div, mul_comm (1 / Real.sqrt (2 * e₁)),
              ← div_eq_mul_one_div, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
            field_simp [(Real.sqrt_pos.2 he₁).ne']
    exact h1.trans h2
  have hnorm_of_V₂_le : ∀ {t : ℝ}, V₂ t ≤ cMax →
      ‖u t - uStar‖ ≤ (e₁ / L) * (1 - s) ∧ u t ∈ Metric.ball uStar (min r₁ r₂) := by
    intro t htV
    have hle : ‖u t - uStar‖ ≤ (e₁ / L) * (1 - s) := by
      calc ‖u t - uStar‖ ≤ Real.sqrt (2 * e₂) * V₂ t := norm_le_sqrt_mul_lyapunovSqrtOp hA _
        _ ≤ Real.sqrt (2 * e₂) * cMax := mul_le_mul_of_nonneg_left htV (Real.sqrt_nonneg _)
        _ = (e₁ / L) * (1 - s) := by
            dsimp [cMax]; field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * e₂)).ne']
    exact ⟨hle, Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hle.trans_lt hrad_lt)⟩
  have hderiv_le : ∀ t ≥ t₀, V₂ t ≤ cMax → V₂' t ≤ -b * V₂ t + a := fun t ht hVt ↦
    perturbed_hurwitz_deriv_le hA F₀ uStar hL hη hε hs_pos hrem hrad_lt (u t) (δ t)
      (hδ t ht) hVt
  have hV₂_barrier : ∀ t ≥ t₀, V₂ t ≤ cMax := by
    have hstrict_case : ∀ {t₁ : ℝ}, t₀ ≤ t₁ → V₂ t₁ < cMax → ∀ t ≥ t₁, V₂ t < cMax := by
      intro t₁ ht₁ hVt₁ t ht
      by_contra hnot
      have hg : ContinuousOn (fun τ ↦ V₂ τ - cMax) (Icc t₁ t) :=
        (hV₂_cont.mono (fun _ (hτ : _ ∈ Icc t₁ t) ↦ ht₁.trans hτ.1)).sub continuousOn_const
      obtain ⟨tstar, htstar, htstar_eq, hneg⟩ :=
        first_hit_nonneg_of_continuousOn ht hg (by linarith) (by linarith [not_lt.mp hnot])
      have hle_Ico : ∀ τ ∈ Ico t₁ tstar, V₂' τ ≤ -b * V₂ τ + a := fun τ hτ ↦
        hderiv_le τ (ht₁.trans hτ.1) (by linarith [hneg τ hτ])
      have haff : ∀ {τ : ℝ}, τ ∈ Ico t₁ tstar →
          V₂ τ ≤ V₂ t₁ * Real.exp (-b * (τ - t₁)) + (a / b) * (1 - Real.exp (-b * (τ - t₁))) :=
        fun {τ} hτ ↦ ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico (a := t₁) (T := tstar) (μ := b)
          (c := a) hb (hV₂_cont.mono (fun _ hτ' ↦ ht₁.trans hτ'.1))
          (fun τ' hτ' ↦ hV₂_deriv τ' (ht₁.trans hτ'.1)) hle_Ico hτ
      have hIco_bound : ∀ τ ∈ Ico t₁ tstar, V₂ τ ≤ max (V₂ t₁) (a / b) := fun τ hτ ↦ by
        have h1 := haff hτ
        have hexp_pos : 0 < Real.exp (-b * (τ - t₁)) := Real.exp_pos _
        have hexp_le : Real.exp (-b * (τ - t₁)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
        calc V₂ τ ≤ V₂ t₁ * Real.exp (-b * (τ - t₁)) + (a / b) * (1 - Real.exp (-b * (τ - t₁))) :=
              h1
          _ ≤ max (V₂ t₁) (a / b) * Real.exp (-b * (τ - t₁)) +
                max (V₂ t₁) (a / b) * (1 - Real.exp (-b * (τ - t₁))) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos.le)
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hexp_le))
          _ = max (V₂ t₁) (a / b) := by ring
      have hcont_tstar : ContinuousWithinAt V₂ (Ico t₁ tstar) tstar :=
        (hV₂_cont tstar (ht₁.trans htstar.1.le)).mono (fun _ hτ ↦ ht₁.trans hτ.1)
      have hne_Ico : (𝓝[Ico t₁ tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar.1]; infer_instance
      have htstar_le : V₂ tstar ≤ max (V₂ t₁) (a / b) :=
        le_of_tendsto hcont_tstar (eventually_nhdsWithin_of_forall hIco_bound)
      have hmax_lt : max (V₂ t₁) (a / b) < cMax := max_lt hVt₁ hab_lt
      linarith [htstar_eq]
    intro t ht
    rcases hV₂_t₀.lt_or_eq with hlt₀ | heq₀
    · exact (hstrict_case le_rfl hlt₀ t ht).le
    · rcases ht.eq_or_lt with rfl | ht_gt
      · exact hV₂_t₀
      · have hV'₀ : V₂' t₀ < 0 := by
          have hd := hderiv_le t₀ le_rfl hV₂_t₀
          rw [heq₀] at hd
          have hneg : -b * cMax + a < 0 := by
            have := mul_lt_mul_of_pos_left hab_lt hb
            rw [mul_div_cancel₀ a hb.ne'] at this
            linarith
          exact hd.trans_lt hneg
        have hslope : Tendsto (slope V₂ t₀) (𝓝[>] t₀) (𝓝 (V₂' t₀)) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp (hV₂_deriv t₀ le_rfl)).mono_left
            (nhdsWithin_mono t₀ fun _ (hτ : t₀ < _) ↦ ⟨hτ.le, hτ.ne'⟩)
        obtain ⟨t₁, ht₁_neg, ht₁_Ioo⟩ :=
          ((hslope.eventually (Iio_mem_nhds hV'₀)).and (Ioo_mem_nhdsGT ht_gt)).exists
        have hs0 : (V₂ t₁ - V₂ t₀) / (t₁ - t₀) < 0 := by simpa [slope_def_field] using ht₁_neg
        have hVt₁_lt : V₂ t₁ < cMax := by
          have hsub : V₂ t₁ - V₂ t₀ < 0 := (div_neg_iff.1 hs0).elim
            (fun h ↦ by linarith [sub_pos.2 ht₁_Ioo.1, h.2]) (·.1)
          linarith [heq₀]
        exact (hstrict_case ht₁_Ioo.1.le hVt₁_lt t ht₁_Ioo.2.le).le
  intro t ht
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le (a := t₀) (μ := b) (c := a) hb
    hV₂_cont (fun τ hτ ↦ hV₂_deriv τ hτ) (fun τ hτ ↦ hderiv_le τ hτ (hV₂_barrier τ hτ)) ht
  have hnorm_le_V₂ : ‖u t - uStar‖ ≤ Real.sqrt (2 * e₂) * V₂ t :=
    norm_le_sqrt_mul_lyapunovSqrtOp hA (u t - uStar)
  have hV₂₀_le : Real.sqrt (2 * e₂) * V₂ t₀ ≤ Real.sqrt (e₂ / e₁) * ‖u t₀ - uStar‖ := by
    have h1 := (lyapunovSqrtOp_bounds hA (u t₀ - uStar)).2
    calc Real.sqrt (2 * e₂) * V₂ t₀
        ≤ Real.sqrt (2 * e₂) * ((1 / Real.sqrt (2 * e₁)) * ‖u t₀ - uStar‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 * e₂) * (1 / Real.sqrt (2 * e₁))) * ‖u t₀ - uStar‖ := by ring
      _ = Real.sqrt (e₂ / e₁) * ‖u t₀ - uStar‖ := by
          congr 1
          rw [Real.sqrt_div he₂.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
          field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']
  have hab_coef : Real.sqrt (2 * e₂) * (a / b) = (e₂ * ε) / (s * e₁ ^ 2) := by
    dsimp [a, b]
    have hsq : Real.sqrt (2 * e₂) * Real.sqrt (2 * e₂) = 2 * e₂ :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (2 * e₂) * (η * Real.sqrt (2 * e₂) / (2 * e₁) * ε / (e₁ * η * s))
        = (Real.sqrt (2 * e₂) * Real.sqrt (2 * e₂)) * (η * ε) / (2 * s * η * e₁ ^ 2) := by ring
      _ = (2 * e₂) * (η * ε) / (2 * s * η * e₁ ^ 2) := by rw [hsq]
      _ = (e₂ * ε) / (s * e₁ ^ 2) := by field_simp [hη.ne', hs_pos.ne', he₁.ne']
  have hbound₂ : ‖u t - uStar‖ ≤
      Real.sqrt (e₂ / e₁) * Real.exp (-e₁ * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
        (e₂ * ε) / (s * e₁ ^ 2) * (1 - Real.exp (-e₁ * η * s * (t - t₀))) := by
    calc ‖u t - uStar‖
        ≤ Real.sqrt (2 * e₂) * V₂ t := hnorm_le_V₂
      _ ≤ Real.sqrt (2 * e₂) *
            (V₂ t₀ * Real.exp (-b * (t - t₀)) + (a / b) * (1 - Real.exp (-b * (t - t₀)))) :=
          mul_le_mul_of_nonneg_left haff (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 * e₂) * V₂ t₀) * Real.exp (-b * (t - t₀)) +
            (Real.sqrt (2 * e₂) * (a / b)) * (1 - Real.exp (-b * (t - t₀))) := by ring
      _ ≤ (Real.sqrt (e₂ / e₁) * ‖u t₀ - uStar‖) * Real.exp (-b * (t - t₀)) +
            (e₂ * ε) / (s * e₁ ^ 2) * (1 - Real.exp (-b * (t - t₀))) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hV₂₀_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right (hab_coef ▸ le_rfl)
              (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [ht, hb]))))
      _ = Real.sqrt (e₂ / e₁) * Real.exp (-e₁ * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
            (e₂ * ε) / (s * e₁ ^ 2) * (1 - Real.exp (-e₁ * η * s * (t - t₀))) := by
          have hnegb : -b * (t - t₀) = -e₁ * η * s * (t - t₀) := by dsimp [b]; ring
          rw [hnegb]; ring
  have hbound₃ : ‖u t - uStar‖ ≤
      Real.sqrt (e₂ / e₁) * Real.exp (-e₁ * η * s * (t - t₀)) * ‖u t₀ - uStar‖ +
        (e₂ * ε) / (s * e₁ ^ 2) := by
    have h1m : 1 - Real.exp (-e₁ * η * s * (t - t₀)) ≤ 1 := by
      linarith [Real.exp_pos (-e₁ * η * s * (t - t₀))]
    have hcoef_nn : 0 ≤ (e₂ * ε) / (s * e₁ ^ 2) := by positivity
    exact hbound₂.trans (add_le_add le_rfl (mul_le_of_le_one_right hcoef_nn h1m))
  exact ⟨hnorm_of_V₂_le (hV₂_barrier t ht), hbound₂, hbound₃⟩

end LyapunovPerturbed

/-! ### 2. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev sgfStabE0 : R2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable abbrev sgfStabE1 : R2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma hasFDerivAt_coord_stab (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma contDiff_coord_stab (i : Fin 2) {k : ℕ∞ω} :
    ContDiff ℝ k (fun y : R2 ↦ y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private noncomputable def planarSGFWitnessNLP : NonlinearProgram R2 (Fin 1) (Fin 1) where
  obj y := y 0 + (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2)
  eqCon _ y := y 1
  ineqCon _ y := y 0

private lemma hasGradientAt_planarSGFWitness_obj (x : R2) :
    HasGradientAt planarSGFWitnessNLP.obj ((x 0 + 1) • sgfStabE0 + x 1 • sgfStabE1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hsq0 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    simpa [pow_one] using h0.pow 2
  have hsq1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    simpa [pow_one] using h1.pow 2
  refine (h0.fun_add ((hsq0.fun_add hsq1).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp [sgfStabE0, sgfStabE1, EuclideanSpace.inner_single_left]
  ring

private lemma hasGradientAt_planarSGFWitness_coord (i : Fin 2) (x : R2) :
    HasGradientAt (fun y : R2 ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ R2 (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v; simp [EuclideanSpace.inner_single_left]
  rw [hdual]
  exact hasFDerivAt_coord_stab i x

/-- **Planar Hurwitz SGF Witness**: on `EuclideanSpace ℝ (Fin 2)`, the program
`min {x₀ + 1/2 (x₀² + x₁²) | x₁ = 0, x₀ ≥ 0}` with `β = 2` at `xStar = 0`, `μStar = 0`,
`lamStar = 1` satisfies KKT, LICQ, strict complementarity, and SSOSC; `activeKernel` is `{0}`,
`safeGradientFlow 2 x = -2 • x` on `Metric.ball 0 1`, `sgfJacobian = -2 • id` is Hurwitz with
`e₁ = e₂ = 2` and `lyapunovMatrix = (1 / 4) • 1`. -/
theorem exists_planar_sgf_hurwitz_stability_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      P.IsKKTPoint xStar μStar lamStar ∧ P.HasLICQ xStar ∧
      P.HasStrictComplementarity xStar lamStar ∧ P.HasSSOSC xStar μStar lamStar ∧
      P.activeKernel xStar = ⊥ ∧
      (∀ x ∈ Metric.ball xStar 1,
        NonlinearProgram.safeGradientFlow P 2 x = (-2 : ℝ) • x) ∧
      (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar).IsHurwitzStable ∧
      NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar =
        (-2 : ℝ) • ContinuousLinearMap.id ℝ _ ∧
      lyapunovMatrix (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ hJ : (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar).IsHurwitzStable,
        lyapunovRateMin (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) hJ = 2 ∧
        lyapunovRateMax (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) hJ = 2 := by
  let P := planarSGFWitnessNLP
  let xStar : R2 := 0
  let μStar : Fin 1 → ℝ := fun _ ↦ 0
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  have hf_cd : ContDiff ℝ 2 P.obj :=
    (contDiff_coord_stab 0).add
      (contDiff_const.mul (((contDiff_coord_stab 0).pow 2).add ((contDiff_coord_stab 1).pow 2)))
  have hEq_cd : ∀ i : Fin 1, ContDiff ℝ 2 (P.eqCon i) := fun _ ↦ contDiff_coord_stab 1
  have hIneq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ contDiff_coord_stab 0
  have hgrad_obj : ∀ x, ∇ P.obj x = (x 0 + 1) • sgfStabE0 + x 1 • sgfStabE1 :=
    fun x ↦ (hasGradientAt_planarSGFWitness_obj x).gradient
  have hgrad_eq : ∀ i x, ∇ (P.eqCon i) x = sgfStabE1 :=
    fun _ x ↦ (hasGradientAt_planarSGFWitness_coord 1 x).gradient
  have hgrad_ineq : ∀ j x, ∇ (P.ineqCon j) x = sgfStabE0 :=
    fun _ x ↦ (hasGradientAt_planarSGFWitness_coord 0 x).gradient
  have hfeas0 : P.IsFeasible xStar := by
    rw [P.isFeasible_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [P, planarSGFWitnessNLP, xStar]
  have hkkt : P.IsKKTPoint xStar μStar lamStar := by
    rw [P.isKKTPoint_iff_gradient]
    refine ⟨hfeas0, fun _ ↦ zero_le_one, fun _ ↦ ?_, ?_⟩
    · dsimp [P, planarSGFWitnessNLP, xStar]; simp
    · rw [hgrad_obj xStar]
      ext k
      fin_cases k <;> simp [hgrad_eq, hgrad_ineq, xStar, μStar, lamStar, sgfStabE0, sgfStabE1]
  have hlicq : P.HasLICQ xStar := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero xStar]
    intro μ lam _ hsum
    have hf1 : ∀ i : Fin 1, fderiv ℝ (P.eqCon i) xStar = EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.fderiv
    have hf0 : ∀ j : Fin 1, fderiv ℝ (P.ineqCon j) xStar = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.fderiv
    have hμ0 : μ 0 = 0 := by
      have h := congr_arg (fun L : StrongDual ℝ R2 ↦ L sgfStabE1) hsum
      simpa [hf1, hf0, sgfStabE1] using h
    have hlam0 : lam 0 = 0 := by
      have h := congr_arg (fun L : StrongDual ℝ R2 ↦ L sgfStabE0) hsum
      simpa [hf1, hf0, sgfStabE0] using h
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hstrict : P.HasStrictComplementarity xStar lamStar := fun _ _ ↦ zero_lt_one
  have hker : P.activeKernel xStar = ⊥ := by
    ext v
    rw [P.mem_activeKernel_iff_gradient, Submodule.mem_bot]
    refine ⟨fun ⟨heq, hineq⟩ ↦ ?_, fun hv ↦ by subst hv; simp⟩
    have hv1 : v 1 = 0 := by
      simpa [hgrad_eq, sgfStabE1, EuclideanSpace.inner_single_left] using heq 0
    have hv0 : v 0 = 0 := by
      have hineq0 := hineq 0 (by dsimp [P, planarSGFWitnessNLP, xStar]; simp)
      simpa [hgrad_ineq, sgfStabE0, EuclideanSpace.inner_single_left] using hineq0
    ext k; fin_cases k <;> assumption
  have hssosc : P.HasSSOSC xStar μStar lamStar := fun p hp hne ↦ by
    rw [hker, Submodule.mem_bot] at hp
    exact absurd hp hne
  have hflow_ball :
      ∀ x ∈ Metric.ball xStar 1, NonlinearProgram.safeGradientFlow P 2 x = (-2 : ℝ) • x := by
    intro x hx
    have hx0_lt : x 0 < 1 := by
      have hnorm : ‖x‖ < 1 := by simpa [xStar, dist_eq_norm] using Metric.mem_ball.1 hx
      have hle := PiLp.norm_apply_le x (0 : Fin 2)
      rw [Real.norm_eq_abs] at hle
      exact (abs_lt.1 (hle.trans_lt hnorm)).2
    have hz_mem : (-2 : ℝ) • x ∈ NonlinearProgram.safeGradientSet P 2 x := by
      rw [NonlinearProgram.mem_safeGradientSet_iff P]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [hgrad_eq, inner_smul_right, sgfStabE1, EuclideanSpace.inner_single_left]
        dsimp [P, planarSGFWitnessNLP]; simp
      · rw [hgrad_ineq, inner_neg_left, inner_smul_right, sgfStabE0,
          EuclideanSpace.inner_single_left]
        dsimp [P, planarSGFWitnessNLP]; simp
    symm
    refine (NonlinearProgram.eq_safeGradientFlow_iff_exists_kkt hz_mem).2
      ⟨fun _ ↦ x 1, fun _ ↦ 1 - x 0, fun _ ↦ by linarith, fun _ ↦ ?_, ?_⟩
    · rw [hgrad_ineq, inner_neg_left, inner_smul_right, sgfStabE0,
        EuclideanSpace.inner_single_left]
      dsimp [P, planarSGFWitnessNLP]; simp
    · rw [hgrad_obj]
      ext k
      fin_cases k <;> simp [hgrad_eq, hgrad_ineq, sgfStabE0, sgfStabE1] <;> ring
  have hJ_eq :
      NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar =
        (-2 : ℝ) • ContinuousLinearMap.id ℝ R2 := by
    ext v
    have hproj : Submodule.starProjection (P.activeKernel xStar) = 0 := by
      rw [hker]; ext w; simp
    simp [NonlinearProgram.sgfJacobian_apply, hproj]
  have hJ_hur : (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar).IsHurwitzStable :=
    NonlinearProgram.isHurwitzStable_sgfJacobian_of_ssosc P zero_lt_two hf_cd.contDiffAt
      (fun i ↦ (hEq_cd i).contDiffAt) (fun j ↦ (hIneq_cd j).contDiffAt) hssosc
  have hJ_symm : IsSelfAdjoint (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) := by
    rw [hJ_eq, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp [inner_smul_left, inner_smul_right]
  have hP_eq : lyapunovMatrix (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hM_lyap := lyapunovMatrix_eq_of_isSelfAdjoint hJ_hur hJ_symm
    dsimp only at hM_lyap
    have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        ((NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar : R2 →L[ℝ] R2) :
          R2 →ₗ[ℝ] R2) =
        (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp [hJ_eq, LinearMap.toMatrix_apply, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    have hM_inv : ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (-2 : ℝ)⁻¹ • 1 := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, inv_mul_cancel₀ (by norm_num),
        one_smul]
    rw [hM, hM_inv, smul_smul] at hM_lyap
    rw [show -(1 / 2 : ℝ) * (-2 : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at hM_lyap
    exact hM_lyap
  have hrates : lyapunovRateMin (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) hJ_hur = 2 ∧
      lyapunovRateMax (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) hJ_hur = 2 := by
    have hpd := lyapunovMatrix_posDef hJ_hur
    have hquad_one : ∀ v : R2,
        (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar).lyapunovQuadratic v =
          (1 / 4 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
      rw [ContinuousLinearMap.lyapunovQuadratic_def,
        ← inner_lyapunovOp_eq_lyapunovBilinForm hJ_hur, lyapunovOp_def, hP_eq,
        Matrix.toEuclideanCLM_apply]
      have hlin : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v =
          (1 / 4 : ℝ) • v := by
        apply WithLp.ofLp_injective 2; ext k; simp
      rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hmin_eq : hpd.isHermitian.minEigenvalue = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · have h1 := (lyapunovQuadratic_bounds_rate hJ_hur sgfStabE0).1
        rw [hquad_one, show ‖sgfStabE0‖ = 1 by simp [sgfStabE0], one_pow, mul_one] at h1
        have hrew :
            1 / (2 * lyapunovRateMax
              (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) hJ_hur) =
              hpd.isHermitian.minEigenvalue := by
          rw [lyapunovRateMax_def]; field_simp [hpd.minEigenvalue_pos.ne']
        linarith
      · obtain ⟨i, hi⟩ := hpd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
        let w := hpd.isHermitian.eigenvectorBasis i
        have hw1 : ‖w‖ = 1 := hpd.isHermitian.eigenvectorBasis.norm_eq_one i
        have hw_eig := hpd.isHermitian.mulVec_eigenvectorBasis i
        have hdot : w.ofLp ⬝ᵥ
            (lyapunovMatrix (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) *ᵥ w.ofLp) =
            (1 / 4 : ℝ) := by
          rw [← Matrix.inner_toEuclideanCLM, ← lyapunovOp_def,
            inner_lyapunovOp_eq_lyapunovBilinForm hJ_hur,
            ← ContinuousLinearMap.lyapunovQuadratic_def, hquad_one w, hw1, one_pow, mul_one]
        have hww : w.ofLp ⬝ᵥ w.ofLp = 1 := by
          have h1 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw1, one_pow]
          rw [PiLp.inner_apply] at h1
          simpa only [RCLike.inner_apply, conj_trivial, dotProduct] using h1
        rw [hw_eig, dotProduct_smul, smul_eq_mul, hww, mul_one, hi] at hdot
        linarith
    have hmax_eq : hpd.isHermitian.maxEigenvalue = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · obtain ⟨i, hi⟩ := hpd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
        let w := hpd.isHermitian.eigenvectorBasis i
        have hw1 : ‖w‖ = 1 := hpd.isHermitian.eigenvectorBasis.norm_eq_one i
        have hw_eig := hpd.isHermitian.mulVec_eigenvectorBasis i
        have hdot : w.ofLp ⬝ᵥ
            (lyapunovMatrix (NonlinearProgram.sgfJacobian P 2 xStar μStar lamStar) *ᵥ w.ofLp) =
            (1 / 4 : ℝ) := by
          rw [← Matrix.inner_toEuclideanCLM, ← lyapunovOp_def,
            inner_lyapunovOp_eq_lyapunovBilinForm hJ_hur,
            ← ContinuousLinearMap.lyapunovQuadratic_def, hquad_one w, hw1, one_pow, mul_one]
        have hww : w.ofLp ⬝ᵥ w.ofLp = 1 := by
          have h1 : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw1, one_pow]
          rw [PiLp.inner_apply] at h1
          simpa only [RCLike.inner_apply, conj_trivial, dotProduct] using h1
        rw [hw_eig, dotProduct_smul, smul_eq_mul, hww, mul_one, hi] at hdot
        linarith
      · exact hmin_eq ▸ hpd.isHermitian.minEigenvalue_le_maxEigenvalue
    rw [lyapunovRateMin_def, lyapunovRateMax_def, hmax_eq, hmin_eq]
    norm_num
  exact ⟨P, xStar, μStar, lamStar, hkkt, hlicq, hstrict, hssosc, hker, hflow_ball,
    hJ_hur, hJ_eq, hP_eq, hJ_hur, hrates⟩

/-- **Non-Symmetric Hurwitz Jordan-Block Sharpness Witness**: for every shear `b > 2`, the
upper-triangular operator `A_b = [[-1, b], [0, -1]]` on `EuclideanSpace ℝ (Fin 2)` has sole
eigenvalue `-1` and is Hurwitz stable, yet exhibits strict transient Euclidean norm growth
(`‖exp (t • A_b) u₀‖ > ‖u₀‖` for small `t > 0` at `u₀ = (1, 1)`) and strict spectral Lyapunov
condition gap `lyapunovRateMin A_b hA < lyapunovRateMax A_b hA`. -/
theorem exists_nonsymm_hurwitz_transient_growth_fin2 {b : ℝ} (hb : 2 < b) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.upperTriangularFinTwo (-1) b (-1)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) M
    (∀ z : ℂ, Polynomial.aeval z
        (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0 →
      z = -1) ∧
    ∃ hA : A.IsHurwitzStable,
      (∃ u₀ : EuclideanSpace ℝ (Fin 2), ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        ‖u₀‖ < ‖NormedSpace.exp (t • A) u₀‖) ∧
      lyapunovRateMin A hA < lyapunovRateMax A hA := by
  intro M A
  have hcp : (A : R2 →ₗ[ℝ] R2).charpoly = (Polynomial.X + 1) ^ 2 := by
    rw [Matrix.charpoly_toEuclideanCLM M, Matrix.charpoly_fin_two,
      Matrix.trace_upperTriangularFinTwo, Matrix.det_upperTriangularFinTwo]
    simp only [map_neg, map_add, map_mul, map_one]
    ring
  have hroot : ∀ z : ℂ, Polynomial.aeval z (A : R2 →ₗ[ℝ] R2).charpoly = 0 → z = -1 := fun z hz ↦ by
    rw [hcp, map_pow, map_add, Polynomial.aeval_X, map_one, pow_eq_zero_iff (by norm_num)] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hA : A.IsHurwitzStable := by
    rw [ContinuousLinearMap.isHurwitzStable_iff]
    intro z hz
    rw [hroot z hz]
    norm_num
  let u₀ : R2 := WithLp.toLp 2 ![1, 1]
  have hsmul0 : (0 : ℝ) • A = 0 := by ext v; simp
  have hexp0 : NormedSpace.exp ((0 : ℝ) • A) u₀ = u₀ := by
    rw [hsmul0, NormedSpace.exp_zero, one_apply_eq_self]
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ ‖NormedSpace.exp (t • A) u₀‖ ^ 2)
      (2 * (b - 2)) 0 := by
    let φ : ℝ → R2 := fun t ↦ NormedSpace.exp (t • A) u₀
    have hφ : ∀ t : ℝ, HasDerivAt φ (A (φ t)) t := fun t ↦ by
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t u₀)
    have hsq : HasDerivAt (fun t : ℝ ↦ ⟪φ t, φ t⟫_ℝ) (2 * (b - 2)) 0 :=
      ((hφ 0).inner ℝ (hφ 0)).congr_deriv ?_
    · simpa [φ, real_inner_self_eq_norm_sq] using hsq
    · have hφ0 : φ 0 = u₀ := hexp0
      have hinner : ⟪u₀, A u₀⟫_ℝ = b - 2 := by
        dsimp only [A]
        rw [Matrix.inner_toEuclideanCLM]
        simp [M, u₀, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hφ0]
      linarith [real_inner_comm u₀ (A u₀), hinner]
  have hgrowth : ∃ u₀ : R2, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      ‖u₀‖ < ‖NormedSpace.exp (t • A) u₀‖ := by
    have hslope : Tendsto (slope (fun t : ℝ ↦ ‖NormedSpace.exp (t • A) u₀‖ ^ 2) 0)
        (𝓝[>] 0) (𝓝 (2 * (b - 2))) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv0).mono_left
        (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ne_of_gt ht)
    obtain ⟨t₀, ht₀_pos, hball⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hslope.eventually (Ioi_mem_nhds (by linarith : 0 < 2 * (b - 2))))
    refine ⟨u₀, t₀, ht₀_pos, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) t₀ ∩ Set.Ioi 0 :=
      ⟨by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
    have hsl : 0 < slope (fun t : ℝ ↦ ‖NormedSpace.exp (t • A) u₀‖ ^ 2) 0 t := hball hmem
    rw [slope_def_field, sub_zero, hexp0] at hsl
    have hsq_lt : ‖u₀‖ ^ 2 < ‖NormedSpace.exp (t • A) u₀‖ ^ 2 := by
      have := (div_pos_iff_of_pos_right ht.1).1 hsl
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
  have hgap : lyapunovRateMin A hA < lyapunovRateMax A hA := by
    refine lt_of_le_of_ne (lyapunovRateMin_le_lyapunovRateMax hA) fun heq ↦ ?_
    have hpd := lyapunovMatrix_posDef hA
    have hmin_eq_max : hpd.isHermitian.minEigenvalue = hpd.isHermitian.maxEigenvalue := by
      have he12 : 1 / (2 * lyapunovRateMin A hA) = 1 / (2 * lyapunovRateMax A hA) := by rw [heq]
      rw [lyapunovRateMin_def, lyapunovRateMax_def] at he12
      have hmin_pos := hpd.minEigenvalue_pos
      have hmax_pos := hmin_pos.trans_le hpd.isHermitian.minEigenvalue_le_maxEigenvalue
      field_simp [hmin_pos.ne', hmax_pos.ne'] at he12
      linarith
    let P := lyapunovMatrix A
    have hP_diag : P = hpd.isHermitian.maxEigenvalue • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hmin_le : ∀ w : R2,
          hpd.isHermitian.maxEigenvalue * ‖w‖ ^ 2 ≤ ⟪w, P.toEuclideanLin w⟫_ℝ := fun w ↦ by
        rw [← hmin_eq_max]
        exact hpd.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner w
      have hmax_ge : ∀ w : R2,
          ⟪w, P.toEuclideanLin w⟫_ℝ ≤ hpd.isHermitian.maxEigenvalue * ‖w‖ ^ 2 :=
        fun w ↦ hpd.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq w
      have hone_lin : ∀ w : R2,
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w = w := fun w ↦ by
        apply WithLp.ofLp_injective 2; ext k; simp
      have hdiff_zero : ∀ w : R2,
          ⟪w, (P - hpd.isHermitian.maxEigenvalue •
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin w⟫_ℝ = 0 := fun w ↦ by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone_lin,
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [hmin_le w, hmax_ge w]
      have hsymm_diff : (P - hpd.isHermitian.maxEigenvalue •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
        hpd.isHermitian.sub ((Matrix.isHermitian_one).smul (star_trivial _))
      have hmat_zero :
          (P - hpd.isHermitian.maxEigenvalue • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
        have hsymm_op := Matrix.isSymmetric_toEuclideanLin_iff.2 hsymm_diff
        have hzero_lin :
            (P - hpd.isHermitian.maxEigenvalue •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin = 0 :=
          hsymm_op.inner_map_self_eq_zero.mp fun w ↦ by
            rw [real_inner_comm]
            exact hdiff_zero w
        exact Matrix.toEuclideanLin.injective (hzero_lin.trans (map_zero _).symm)
      exact sub_eq_zero.1 hmat_zero
    have hM_eq : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (A : R2 →ₗ[ℝ] R2) = M := by
      ext i j
      simp [A, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, Matrix.toEuclideanCLM_apply,
        Matrix.toLpLin_apply, mulVec_single]
    have hlyap := matrix_lyapunov_eq_neg_one hA
    dsimp only at hlyap
    rw [hM_eq] at hlyap
    change Mᵀ * P + P * M = -1 at hlyap
    rw [hP_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      ← smul_add] at hlyap
    have h01 := congrFun (congrFun hlyap 0) 1
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.neg_apply, Matrix.one_apply, hne01, ↓reduceIte, neg_zero] at h01
    have hmax_pos : 0 < hpd.isHermitian.maxEigenvalue :=
      hpd.minEigenvalue_pos.trans_le hpd.isHermitian.minEigenvalue_le_maxEigenvalue
    have hb0 : M 1 0 + M 0 1 = 0 := by
      have : hpd.isHermitian.maxEigenvalue * (M 1 0 + M 0 1) = 0 := by simpa using h01
      exact (mul_eq_zero.1 this).resolve_left hmax_pos.ne'
    simp [M] at hb0
    linarith
  exact ⟨hroot, hA, hgrowth, hgap⟩

end Witnesses

end PaperLib.Optimization
