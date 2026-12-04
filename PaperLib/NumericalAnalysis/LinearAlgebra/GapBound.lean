module

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Hermitian Eigenpair Gap Bounds and Automatic Orthogonality

This module develops Parlett's Hermitian eigenpair $\sin\theta$ gap theorem and its consequences
for approximate eigenvector orthogonality over `RCLike` fields (`ℝ` and `ℂ`):

1. **Spectral gap (`Matrix.IsHermitian.eigengap`)**: for a Hermitian matrix $T$ on a nontrivial
   finite index type `n`, a real shift $\mu$, and a target eigenindex $i \in n$, the gap
   $\mathrm{gap}_T(\mu, i) = \min_{j \neq i} |\mu - \lambda_j|$ with its nonnegativity,
   characterization lemmas (`eigengap_le`, `le_eigengap_iff`), positivity criterion
   (`eigengap_pos_iff`), and vanishing criterion (`eigengap_eq_zero_iff`).
2. **General orthonormal eigenbasis $\sin\theta$ gap bound**: for any matrix $T$ admitting an
   orthonormal basis of eigenvectors $b_j$ with real eigenvalues $\lambda_j$, any nonzero vector
   $v$, and any $\delta \le |\mu - \lambda_j|$ ($j \neq i$),
   $\delta \|v\| \sin\theta(v, b_i) \le \|T v - \mu v\|$, together with its unit-vector and
   divided forms (guarded by $0 < \delta$).
3. **Hermitian specialization and real angle bridge**: specialization to `hT.eigenvectorBasis`
   and `hT.eigengap`, together with the real-space bridge
   `Real.sin (InnerProductGeometry.angle x y) = Real.sin (Submodule.vecAngle ℝ x y)` and the
   resulting `InnerProductGeometry.angle` gap bounds for real symmetric matrices.
4. **Angle-to-orthogonality and relative-gap corollaries**: for unit vectors $w_1, w_2$ near
   orthonormal vectors $u_1, u_2$ in any `RCLike` inner product space,
   $\|\langle w_1, w_2 \rangle\| \le \sin\theta(w_1, u_1) +
   \cos\theta(w_1, u_1) \sin\theta(w_2, u_2) \le \sin\theta(w_1, u_1) + \sin\theta(w_2, u_2)$,
   yielding both absolute-gap and relative-gap automatic orthogonality bounds for approximate
   Hermitian eigenvectors.
5. **Sharpness and `[Nontrivial]` witnesses**: concrete witnesses on `EuclideanSpace ℝ (Fin 2)`
   with `Matrix.diagonal ![0, 1]` attaining exact equality in Parlett's bound with
   $\sin\theta = 1 / \sqrt{2} > 0$, as well as positive and vanishing eigengap witnesses.

## Main declarations

* `Matrix.IsHermitian.eigengap`, `Matrix.IsHermitian.eigengap_def`,
  `Matrix.IsHermitian.eigengap_nonneg`, `Matrix.IsHermitian.eigengap_le`,
  `Matrix.IsHermitian.le_eigengap_iff`, `Matrix.IsHermitian.eigengap_pos_iff`,
  `Matrix.IsHermitian.eigengap_eq_zero_iff`.
* `Matrix.mul_norm_mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal`,
  `Matrix.mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal`,
  `Matrix.sin_vecAngle_le_norm_sub_smul_div_of_orthonormal`.
* `Matrix.IsHermitian.eigengap_mul_norm_mul_sin_vecAngle_le`,
  `Matrix.IsHermitian.eigengap_mul_sin_vecAngle_le`,
  `Matrix.IsHermitian.sin_vecAngle_le_norm_residual_div_eigengap`,
  `Submodule.sin_innerProductGeometry_angle_eq_sin_vecAngle`,
  `Matrix.IsHermitian.eigengap_mul_sin_angle_le`,
  `Matrix.IsHermitian.sin_angle_le_norm_residual_div_eigengap`.
* `Submodule.norm_inner_le_sin_vecAngle_add_cos_mul_sin`,
  `Submodule.norm_inner_le_sin_vecAngle_add`,
  `Matrix.IsHermitian.norm_inner_le_of_eigengap`,
  `Matrix.IsHermitian.sin_vecAngle_le_of_relGap`,
  `Matrix.IsHermitian.norm_inner_le_of_relGap`.
* `Matrix.IsHermitian.eigengap_mul_sin_vecAngle_sharp_finTwo`,
  `Matrix.IsHermitian.eigengap_pos_and_zero_finTwo`.
-/

@[expose] public section

open scoped InnerProductSpace

/-! ### Private trigonometric and spectral helpers -/

private lemma ne_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {v : E} (hv : ‖v‖ = 1) :
    v ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv

private lemma sin_vecAngle_nonneg {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x u : E) : 0 ≤ Real.sin (Submodule.vecAngle 𝕜 x u) := by
  rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
  exact Submodule.projectionGap_nonneg _ _

private lemma cos_vecAngle_nonneg {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x u : E) : 0 ≤ Real.cos (Submodule.vecAngle 𝕜 x u) := by
  rw [Submodule.vecAngle_def, Submodule.cos_maxPrincipalAngle]
  exact Real.sqrt_nonneg _

private lemma toEuclideanLin_eigenvectorBasis {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {T : Matrix n n 𝕜} (hT : T.IsHermitian) (j : n) :
    Matrix.toEuclideanLin T (hT.eigenvectorBasis j) =
      (hT.eigenvalues j : 𝕜) • hT.eigenvectorBasis j := by
  ext k
  have h := congrFun (hT.mulVec_eigenvectorBasis j) k
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.smul_apply,
    Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using h

/-! ### Spectral gap for Hermitian matrices -/

namespace Matrix

namespace IsHermitian

section Eigengap

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [RCLike 𝕜]
variable {T : Matrix n n 𝕜}

/-- The spectral gap $\min_{j \neq i} |\mu - \lambda_j|$ separating a real shift `μ` from all
eigenvalues of a Hermitian matrix `T` other than the `i`-th eigenvalue. -/
noncomputable def eigengap (hT : T.IsHermitian) (μ : ℝ) (i : n) : ℝ :=
  (Finset.univ.erase i).inf'
    (let ⟨j, hj⟩ := exists_ne i; ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
    fun j ↦ |μ - hT.eigenvalues j|

/-- Definitional expansion of `Matrix.IsHermitian.eigengap`. -/
theorem eigengap_def (hT : T.IsHermitian) (μ : ℝ) (i : n) :
    hT.eigengap μ i = (Finset.univ.erase i).inf'
      (let ⟨j, hj⟩ := exists_ne i; ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
      fun j ↦ |μ - hT.eigenvalues j| :=
  rfl

/-- The spectral gap of a Hermitian matrix is nonnegative. -/
theorem eigengap_nonneg (hT : T.IsHermitian) (μ : ℝ) (i : n) : 0 ≤ hT.eigengap μ i :=
  Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _

/-- The spectral gap `hT.eigengap μ i` is at most `|μ - hT.eigenvalues j|` for every `j ≠ i`. -/
theorem eigengap_le (hT : T.IsHermitian) (μ : ℝ) (i : n) {j : n} (hj : j ≠ i) :
    hT.eigengap μ i ≤ |μ - hT.eigenvalues j| :=
  Finset.inf'_le (fun k ↦ |μ - hT.eigenvalues k|) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- A real number `δ` is at most `hT.eigengap μ i` if and only if `δ ≤ |μ - hT.eigenvalues j|`
for every `j ≠ i`. -/
theorem le_eigengap_iff (hT : T.IsHermitian) (μ : ℝ) (i : n) (δ : ℝ) :
    δ ≤ hT.eigengap μ i ↔ ∀ j ≠ i, δ ≤ |μ - hT.eigenvalues j| := by
  rw [eigengap_def, Finset.le_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- The spectral gap `hT.eigengap μ i` is strictly positive if and only if `μ` differs from every
eigenvalue `hT.eigenvalues j` with `j ≠ i`. -/
theorem eigengap_pos_iff (hT : T.IsHermitian) (μ : ℝ) (i : n) :
    0 < hT.eigengap μ i ↔ ∀ j ≠ i, μ ≠ hT.eigenvalues j := by
  rw [eigengap_def, Finset.lt_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, abs_pos, sub_ne_zero]

/-- The spectral gap `hT.eigengap μ i` vanishes if and only if `μ` coincides with some eigenvalue
`hT.eigenvalues j` with `j ≠ i`. -/
theorem eigengap_eq_zero_iff (hT : T.IsHermitian) (μ : ℝ) (i : n) :
    hT.eigengap μ i = 0 ↔ ∃ j ≠ i, μ = hT.eigenvalues j := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact (ne_of_gt ((hT.eigengap_pos_iff μ i).2 hne)) h0
  · rintro ⟨j, hj, rfl⟩
    exact le_antisymm ((hT.eigengap_le _ i hj).trans (by simp)) (hT.eigengap_nonneg _ i)

end Eigengap

end IsHermitian

/-! ### General orthonormal eigenbasis $\sin\theta$ gap theorem -/

section OrthonormalGap

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Unnormalized Parlett $\sin\theta$ gap theorem (orthonormal eigenbasis)**: if `b` is an
orthonormal eigenbasis of `Matrix.toEuclideanLin T` with real eigenvalues `lam`, `v ≠ 0`, and
`δ ≤ |μ - lam j|` for all `j ≠ i`, then
`δ * ‖v‖ * Real.sin (Submodule.vecAngle 𝕜 v (b i)) ≤ ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖`. -/
theorem mul_norm_mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal
    (T : Matrix n n 𝕜) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (lam : n → ℝ)
    (hTb : ∀ j, Matrix.toEuclideanLin T (b j) = (lam j : 𝕜) • b j)
    {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0) (i : n) (μ δ : ℝ)
    (hδ : ∀ j ≠ i, δ ≤ |μ - lam j|) :
    δ * ‖v‖ * Real.sin (Submodule.vecAngle 𝕜 v (b i)) ≤
      ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ := by
  by_cases hδ_nonneg : 0 ≤ δ
  · have hTv : Matrix.toEuclideanLin T v = ∑ k, ((lam k : 𝕜) * ⟪b k, v⟫_𝕜) • b k := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hTb k, smul_smul, mul_comm]
    have hinner_res : ∀ j : n,
        ⟪b j, Matrix.toEuclideanLin T v - (μ : 𝕜) • v⟫_𝕜 =
          ((lam j - μ : ℝ) : 𝕜) * ⟪b j, v⟫_𝕜 := by
      intro j
      rw [inner_sub_right, inner_smul_right, hTv, inner_sum]
      have hsum : ∑ k : n, ⟪b j, ((lam k : 𝕜) * ⟪b k, v⟫_𝕜) • b k⟫_𝕜 =
          (lam j : 𝕜) * ⟪b j, v⟫_𝕜 := by
        simp_rw [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hsum, RCLike.ofReal_sub]
      ring
    have hres_sq : ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ ^ 2 =
        ∑ j : n, |μ - lam j| ^ 2 * ‖⟪b j, v⟫_𝕜‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinner_res j, norm_mul, RCLike.norm_ofReal, abs_sub_comm, mul_pow]
    let p : EuclideanSpace 𝕜 n := (Submodule.span 𝕜 {b i}).starProjection v
    have hp : p = ⟪b i, v⟫_𝕜 • b i :=
      Submodule.starProjection_unit_singleton 𝕜 (b.norm_eq_one i) v
    have hperp_sq : ‖v - p‖ ^ 2 = ∑ j ∈ Finset.univ.erase i, ‖⟪b j, v⟫_𝕜‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi0 : ‖⟪b i, v - p⟫_𝕜‖ ^ 2 = 0 := by
        rw [hp, inner_sub_right, inner_smul_right, b.inner_eq_one, mul_one, sub_self,
          norm_zero, zero_pow two_ne_zero]
      rw [hi0, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      rw [hp, inner_sub_right, inner_smul_right, b.inner_eq_zero hji, mul_zero, sub_zero]
    have hsq_le : (δ * ‖v - p‖) ^ 2 ≤ ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ ^ 2 := by
      rw [mul_pow, hperp_sq, hres_sq, Finset.mul_sum]
      calc
        ∑ j ∈ Finset.univ.erase i, δ ^ 2 * ‖⟪b j, v⟫_𝕜‖ ^ 2
            ≤ ∑ j ∈ Finset.univ.erase i, |μ - lam j| ^ 2 * ‖⟪b j, v⟫_𝕜‖ ^ 2 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hji : j ≠ i := (Finset.mem_erase.1 hj).1
              have hle : δ ^ 2 ≤ |μ - lam j| ^ 2 :=
                (sq_le_sq₀ hδ_nonneg (abs_nonneg _)).2 (hδ j hji)
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ ≤ ∑ j : n, |μ - lam j| ^ 2 * ‖⟪b j, v⟫_𝕜‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hle : δ * ‖v - p‖ ≤ ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ :=
      (sq_le_sq₀ (mul_nonneg hδ_nonneg (norm_nonneg _)) (norm_nonneg _)).1 hsq_le
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsin : ‖v‖ * Real.sin (Submodule.vecAngle 𝕜 v (b i)) = ‖v - p‖ := by
      rw [Submodule.sin_vecAngle_eq 𝕜 hv (b.orthonormal.ne_zero i), mul_div_cancel₀ _ hv_pos.ne']
    rwa [mul_assoc, hsin]
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hδ_nonneg) (norm_nonneg v))
      (sin_vecAngle_nonneg v (b i))).trans (norm_nonneg _)

/-- **Parlett $\sin\theta$ gap theorem (orthonormal eigenbasis, unit vector)**: if `b` is an
orthonormal eigenbasis of `Matrix.toEuclideanLin T` with real eigenvalues `lam`, `‖v‖ = 1`, and
`δ ≤ |μ - lam j|` for all `j ≠ i`, then
`δ * Real.sin (Submodule.vecAngle 𝕜 v (b i)) ≤ ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖`. -/
theorem mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal
    (T : Matrix n n 𝕜) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (lam : n → ℝ)
    (hTb : ∀ j, Matrix.toEuclideanLin T (b j) = (lam j : 𝕜) • b j)
    {v : EuclideanSpace 𝕜 n} (hv : ‖v‖ = 1) (i : n) (μ δ : ℝ)
    (hδ : ∀ j ≠ i, δ ≤ |μ - lam j|) :
    δ * Real.sin (Submodule.vecAngle 𝕜 v (b i)) ≤
      ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ := by
  have h := mul_norm_mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal T b lam hTb
    (ne_zero_of_norm_eq_one hv) i μ δ hδ
  rwa [hv, mul_one] at h

/-- **Divided Parlett $\sin\theta$ gap theorem (orthonormal eigenbasis)**: under the hypotheses
of `Matrix.mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal` with `0 < δ`,
`Real.sin (Submodule.vecAngle 𝕜 v (b i)) ≤ ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ / δ`. -/
theorem sin_vecAngle_le_norm_sub_smul_div_of_orthonormal
    (T : Matrix n n 𝕜) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (lam : n → ℝ)
    (hTb : ∀ j, Matrix.toEuclideanLin T (b j) = (lam j : 𝕜) • b j)
    {v : EuclideanSpace 𝕜 n} (hv : ‖v‖ = 1) (i : n) (μ δ : ℝ) (hδ_pos : 0 < δ)
    (hδ : ∀ j ≠ i, δ ≤ |μ - lam j|) :
    Real.sin (Submodule.vecAngle 𝕜 v (b i)) ≤
      ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ / δ :=
  (le_div_iff₀' hδ_pos).2
    (mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal T b lam hTb hv i μ δ hδ)

end OrthonormalGap

/-! ### Hermitian specialization of Parlett's $\sin\theta$ gap theorem -/

namespace IsHermitian

section HermitianGap

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [RCLike 𝕜]
variable {T : Matrix n n 𝕜}

/-- **Unnormalized Hermitian Parlett $\sin\theta$ gap theorem**: for any nonzero vector `v`,
`hT.eigengap μ i * ‖v‖ * Real.sin (Submodule.vecAngle 𝕜 v (hT.eigenvectorBasis i)) ≤
‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖`. -/
theorem eigengap_mul_norm_mul_sin_vecAngle_le (hT : T.IsHermitian)
    {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0) (μ : ℝ) (i : n) :
    hT.eigengap μ i * ‖v‖ * Real.sin (Submodule.vecAngle 𝕜 v (hT.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ :=
  Matrix.mul_norm_mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal T hT.eigenvectorBasis
    hT.eigenvalues (toEuclideanLin_eigenvectorBasis hT) hv i μ (hT.eigengap μ i)
    fun _ hj ↦ hT.eigengap_le μ i hj

/-- **Hermitian Parlett $\sin\theta$ gap theorem**: for any unit vector `v`,
`hT.eigengap μ i * Real.sin (Submodule.vecAngle 𝕜 v (hT.eigenvectorBasis i)) ≤
‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖`. -/
theorem eigengap_mul_sin_vecAngle_le (hT : T.IsHermitian)
    {v : EuclideanSpace 𝕜 n} (hv : ‖v‖ = 1) (μ : ℝ) (i : n) :
    hT.eigengap μ i * Real.sin (Submodule.vecAngle 𝕜 v (hT.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ :=
  Matrix.mul_sin_vecAngle_le_norm_sub_smul_of_orthonormal T hT.eigenvectorBasis
    hT.eigenvalues (toEuclideanLin_eigenvectorBasis hT) hv i μ (hT.eigengap μ i)
    fun _ hj ↦ hT.eigengap_le μ i hj

/-- **Divided Hermitian Parlett $\sin\theta$ gap theorem**: for any unit vector `v` and strictly
positive spectral gap `0 < hT.eigengap μ i`,
`Real.sin (Submodule.vecAngle 𝕜 v (hT.eigenvectorBasis i)) ≤
‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ / hT.eigengap μ i`. -/
theorem sin_vecAngle_le_norm_residual_div_eigengap (hT : T.IsHermitian)
    {v : EuclideanSpace 𝕜 n} (hv : ‖v‖ = 1) (μ : ℝ) (i : n) (hgap : 0 < hT.eigengap μ i) :
    Real.sin (Submodule.vecAngle 𝕜 v (hT.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanLin T v - (μ : 𝕜) • v‖ / hT.eigengap μ i :=
  (le_div_iff₀' hgap).2 (hT.eigengap_mul_sin_vecAngle_le hv μ i)

end HermitianGap

end IsHermitian

end Matrix

/-! ### Real `InnerProductGeometry.angle` bridge and angle-to-orthogonality bounds -/

namespace Submodule

section RealAngleBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, the sine of the unoriented vector angle
`InnerProductGeometry.angle x y` coincides with the sine of the one-dimensional subspace angle
`Submodule.vecAngle ℝ x y` for all nonzero vectors `x` and `y`. -/
theorem sin_innerProductGeometry_angle_eq_sin_vecAngle {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.sin (InnerProductGeometry.angle x y) = Real.sin (Submodule.vecAngle ℝ x y) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine (sq_eq_sq₀ (InnerProductGeometry.sin_angle_nonneg x y) (sin_vecAngle_nonneg x y)).1 ?_
  rw [InnerProductGeometry.sin_angle hx hy, Submodule.sin_vecAngle_eq ℝ hx hy, div_pow, div_pow]
  have hcs : 0 ≤ ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq, ← mul_pow]
    have habs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have hsq : ⟪x, y⟫_ℝ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs
    linarith
  rw [Real.sq_sqrt hcs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hproj : (Submodule.span ℝ {y}).starProjection x = (⟪y, x⟫_ℝ / ‖y‖ ^ 2) • y :=
    Submodule.starProjection_singleton ℝ x
  have hsub_sq : ‖x - (Submodule.span ℝ {y}).starProjection x‖ ^ 2 =
      ‖x‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
    rw [hproj, norm_sub_sq_real, inner_smul_right, real_inner_comm y x, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hy_pos.ne']
    ring
  rw [hsub_sq]
  field_simp [hx_pos.ne', hy_pos.ne']

end RealAngleBridge

section AngleOrthogonality

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Sharp angle-to-orthogonality bound**: if `u₁, u₂` are orthogonal unit vectors and `w₁, w₂`
are unit vectors in an `RCLike` inner product space, then
`‖⟪w₁, w₂⟫_𝕜‖ ≤ Real.sin (Submodule.vecAngle 𝕜 w₁ u₁) +
Real.cos (Submodule.vecAngle 𝕜 w₁ u₁) * Real.sin (Submodule.vecAngle 𝕜 w₂ u₂)`. -/
theorem norm_inner_le_sin_vecAngle_add_cos_mul_sin {u₁ u₂ w₁ w₂ : E}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (h12 : ⟪u₁, u₂⟫_𝕜 = 0)
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    ‖⟪w₁, w₂⟫_𝕜‖ ≤ Real.sin (Submodule.vecAngle 𝕜 w₁ u₁) +
      Real.cos (Submodule.vecAngle 𝕜 w₁ u₁) * Real.sin (Submodule.vecAngle 𝕜 w₂ u₂) := by
  let p₁ : E := (Submodule.span 𝕜 {u₁}).starProjection w₁
  let p₂ : E := (Submodule.span 𝕜 {u₂}).starProjection w₂
  let r₁ : E := w₁ - p₁
  let r₂ : E := w₂ - p₂
  have hp₁ : p₁ = ⟪u₁, w₁⟫_𝕜 • u₁ := Submodule.starProjection_unit_singleton 𝕜 hu₁ w₁
  have hp₂ : p₂ = ⟪u₂, w₂⟫_𝕜 • u₂ := Submodule.starProjection_unit_singleton 𝕜 hu₂ w₂
  have hp12 : ⟪p₁, p₂⟫_𝕜 = 0 := by
    rw [hp₁, hp₂, inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero]
  have hinner_decomp : ⟪w₁, w₂⟫_𝕜 = ⟪r₁, w₂⟫_𝕜 + ⟪p₁, r₂⟫_𝕜 := by
    have hw₁_eq : w₁ = r₁ + p₁ := (sub_add_cancel w₁ p₁).symm
    have hw₂_eq : w₂ = r₂ + p₂ := (sub_add_cancel w₂ p₂).symm
    calc
      ⟪w₁, w₂⟫_𝕜 = ⟪r₁ + p₁, w₂⟫_𝕜 := by rw [← hw₁_eq]
      _ = ⟪r₁, w₂⟫_𝕜 + ⟪p₁, w₂⟫_𝕜 := inner_add_left r₁ p₁ w₂
      _ = ⟪r₁, w₂⟫_𝕜 + ⟪p₁, r₂ + p₂⟫_𝕜 := by rw [← hw₂_eq]
      _ = ⟪r₁, w₂⟫_𝕜 + (⟪p₁, r₂⟫_𝕜 + ⟪p₁, p₂⟫_𝕜) := by rw [inner_add_right]
      _ = ⟪r₁, w₂⟫_𝕜 + ⟪p₁, r₂⟫_𝕜 := by rw [hp12, add_zero]
  have hr₁_norm : ‖r₁‖ = Real.sin (Submodule.vecAngle 𝕜 w₁ u₁) := by
    rw [Submodule.sin_vecAngle_eq 𝕜 (ne_zero_of_norm_eq_one hw₁) (ne_zero_of_norm_eq_one hu₁),
      hw₁, div_one]
  have hr₂_norm : ‖r₂‖ = Real.sin (Submodule.vecAngle 𝕜 w₂ u₂) := by
    rw [Submodule.sin_vecAngle_eq 𝕜 (ne_zero_of_norm_eq_one hw₂) (ne_zero_of_norm_eq_one hu₂),
      hw₂, div_one]
  have hp₁_norm : ‖p₁‖ = Real.cos (Submodule.vecAngle 𝕜 w₁ u₁) := by
    have hpr : ⟪p₁, r₁⟫_𝕜 = 0 := by
      have hu₁_self : ⟪u₁, u₁⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu₁, RCLike.ofReal_one, one_pow]
      dsimp only [r₁]
      rw [hp₁, inner_smul_left, inner_sub_right, inner_smul_right, hu₁_self, mul_one, sub_self,
        mul_zero]
    have hpyth : ‖w₁‖ ^ 2 = ‖p₁‖ ^ 2 + ‖r₁‖ ^ 2 := by
      have hw₁_eq : p₁ + r₁ = w₁ := add_sub_cancel p₁ w₁
      rw [← hw₁_eq, sq, sq, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) p₁ r₁ hpr]
    have hsq : ‖p₁‖ ^ 2 = Real.cos (Submodule.vecAngle 𝕜 w₁ u₁) ^ 2 := by
      rw [Real.cos_sq', ← hr₁_norm]
      rw [hw₁, one_pow] at hpyth
      linarith
    exact (sq_eq_sq₀ (norm_nonneg p₁) (cos_vecAngle_nonneg w₁ u₁)).1 hsq
  calc
    ‖⟪w₁, w₂⟫_𝕜‖ = ‖⟪r₁, w₂⟫_𝕜 + ⟪p₁, r₂⟫_𝕜‖ := by rw [hinner_decomp]
    _ ≤ ‖⟪r₁, w₂⟫_𝕜‖ + ‖⟪p₁, r₂⟫_𝕜‖ := norm_add_le _ _
    _ ≤ ‖r₁‖ * ‖w₂‖ + ‖p₁‖ * ‖r₂‖ :=
      add_le_add (norm_inner_le_norm r₁ w₂) (norm_inner_le_norm p₁ r₂)
    _ = Real.sin (Submodule.vecAngle 𝕜 w₁ u₁) +
        Real.cos (Submodule.vecAngle 𝕜 w₁ u₁) * Real.sin (Submodule.vecAngle 𝕜 w₂ u₂) := by
      rw [hr₁_norm, hr₂_norm, hp₁_norm, hw₂, mul_one]

/-- **Additive angle-to-orthogonality bound**: if `u₁, u₂` are orthogonal unit vectors and `w₁, w₂`
are unit vectors in an `RCLike` inner product space, then
`‖⟪w₁, w₂⟫_𝕜‖ ≤ Real.sin (Submodule.vecAngle 𝕜 w₁ u₁) + Real.sin (Submodule.vecAngle 𝕜 w₂ u₂)`. -/
theorem norm_inner_le_sin_vecAngle_add {u₁ u₂ w₁ w₂ : E}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (h12 : ⟪u₁, u₂⟫_𝕜 = 0)
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    ‖⟪w₁, w₂⟫_𝕜‖ ≤
      Real.sin (Submodule.vecAngle 𝕜 w₁ u₁) + Real.sin (Submodule.vecAngle 𝕜 w₂ u₂) := by
  have h := norm_inner_le_sin_vecAngle_add_cos_mul_sin hu₁ hu₂ h12 hw₁ hw₂
  have hmul : Real.cos (Submodule.vecAngle 𝕜 w₁ u₁) * Real.sin (Submodule.vecAngle 𝕜 w₂ u₂) ≤
      Real.sin (Submodule.vecAngle 𝕜 w₂ u₂) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Real.cos_le_one _) (sin_vecAngle_nonneg w₂ u₂)
  linarith

end AngleOrthogonality

end Submodule

/-! ### Real symmetric `InnerProductGeometry.angle` bounds and relative-gap corollaries -/

namespace Matrix

namespace IsHermitian

section RealAngleGap

variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
variable {T : Matrix n n ℝ}

/-- **Real symmetric Parlett $\sin\theta$ gap theorem** stated with `InnerProductGeometry.angle`:
for any unit vector `v : EuclideanSpace ℝ n`,
`hT.eigengap μ i * Real.sin (InnerProductGeometry.angle v (hT.eigenvectorBasis i)) ≤
‖Matrix.toEuclideanLin T v - μ • v‖`. -/
theorem eigengap_mul_sin_angle_le (hT : T.IsHermitian)
    {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) (μ : ℝ) (i : n) :
    hT.eigengap μ i * Real.sin (InnerProductGeometry.angle v (hT.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanLin T v - μ • v‖ := by
  rw [Submodule.sin_innerProductGeometry_angle_eq_sin_vecAngle (ne_zero_of_norm_eq_one hv)
    (hT.eigenvectorBasis.orthonormal.ne_zero i)]
  exact hT.eigengap_mul_sin_vecAngle_le hv μ i

/-- **Divided real symmetric Parlett $\sin\theta$ gap theorem** stated with
`InnerProductGeometry.angle`: for any unit vector `v` and strictly positive gap
`0 < hT.eigengap μ i`,
`Real.sin (InnerProductGeometry.angle v (hT.eigenvectorBasis i)) ≤
‖Matrix.toEuclideanLin T v - μ • v‖ / hT.eigengap μ i`. -/
theorem sin_angle_le_norm_residual_div_eigengap (hT : T.IsHermitian)
    {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) (μ : ℝ) (i : n) (hgap : 0 < hT.eigengap μ i) :
    Real.sin (InnerProductGeometry.angle v (hT.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanLin T v - μ • v‖ / hT.eigengap μ i :=
  (le_div_iff₀' hgap).2 (hT.eigengap_mul_sin_angle_le hv μ i)

end RealAngleGap

section AutomaticOrthogonality

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [RCLike 𝕜]
variable {T : Matrix n n 𝕜}

/-- **Automatic orthogonality from absolute spectral gaps**: if `w₁, w₂` are unit vectors
approximating eigenvectors `hT.eigenvectorBasis i₁` and `hT.eigenvectorBasis i₂` (`i₁ ≠ i₂`)
with strictly positive spectral gaps `hT.eigengap μ₁ i₁` and `hT.eigengap μ₂ i₂`, then
`‖⟪w₁, w₂⟫_𝕜‖ ≤ ‖T w₁ - μ₁ w₁‖ / gap₁ + ‖T w₂ - μ₂ w₂‖ / gap₂`. -/
theorem norm_inner_le_of_eigengap (hT : T.IsHermitian)
    {w₁ w₂ : EuclideanSpace 𝕜 n} {μ₁ μ₂ : ℝ} {i₁ i₂ : n} (hi : i₁ ≠ i₂)
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hgap₁ : 0 < hT.eigengap μ₁ i₁) (hgap₂ : 0 < hT.eigengap μ₂ i₂) :
    ‖⟪w₁, w₂⟫_𝕜‖ ≤
      ‖Matrix.toEuclideanLin T w₁ - (μ₁ : 𝕜) • w₁‖ / hT.eigengap μ₁ i₁ +
        ‖Matrix.toEuclideanLin T w₂ - (μ₂ : 𝕜) • w₂‖ / hT.eigengap μ₂ i₂ := by
  have horth := Submodule.norm_inner_le_sin_vecAngle_add
    (hT.eigenvectorBasis.norm_eq_one i₁) (hT.eigenvectorBasis.norm_eq_one i₂)
    (hT.eigenvectorBasis.inner_eq_zero hi) hw₁ hw₂
  have h1 := hT.sin_vecAngle_le_norm_residual_div_eigengap hw₁ μ₁ i₁ hgap₁
  have h2 := hT.sin_vecAngle_le_norm_residual_div_eigengap hw₂ μ₂ i₂ hgap₂
  exact horth.trans (add_le_add h1 h2)

/-- **Relative-gap $\sin\theta$ bound**: if `hT.eigenvalues i ≠ 0`, `‖w‖ = 1`, the residual
satisfies `‖T w - μ w‖ ≤ η * |hT.eigenvalues i|`, and `0 < relgap ≤ hT.eigengap μ i / |λ_i|`,
then `Real.sin (Submodule.vecAngle 𝕜 w (hT.eigenvectorBasis i)) ≤ η / relgap`. -/
theorem sin_vecAngle_le_of_relGap (hT : T.IsHermitian)
    {w : EuclideanSpace 𝕜 n} {μ η relgap : ℝ} {i : n}
    (hw : ‖w‖ = 1) (hlam : hT.eigenvalues i ≠ 0)
    (hres : ‖Matrix.toEuclideanLin T w - (μ : 𝕜) • w‖ ≤ η * |hT.eigenvalues i|)
    (hrel_pos : 0 < relgap) (hrel : relgap ≤ hT.eigengap μ i / |hT.eigenvalues i|) :
    Real.sin (Submodule.vecAngle 𝕜 w (hT.eigenvectorBasis i)) ≤ η / relgap := by
  have hlam_pos : 0 < |hT.eigenvalues i| := abs_pos.2 hlam
  have hgap_ge : relgap * |hT.eigenvalues i| ≤ hT.eigengap μ i := (le_div_iff₀ hlam_pos).1 hrel
  have hmul : relgap * Real.sin (Submodule.vecAngle 𝕜 w (hT.eigenvectorBasis i)) *
      |hT.eigenvalues i| ≤ η * |hT.eigenvalues i| := by
    calc
      relgap * Real.sin (Submodule.vecAngle 𝕜 w (hT.eigenvectorBasis i)) * |hT.eigenvalues i|
          = (relgap * |hT.eigenvalues i|) *
              Real.sin (Submodule.vecAngle 𝕜 w (hT.eigenvectorBasis i)) := by ring
      _ ≤ hT.eigengap μ i * Real.sin (Submodule.vecAngle 𝕜 w (hT.eigenvectorBasis i)) :=
            mul_le_mul_of_nonneg_right hgap_ge (sin_vecAngle_nonneg w _)
      _ ≤ ‖Matrix.toEuclideanLin T w - (μ : 𝕜) • w‖ := hT.eigengap_mul_sin_vecAngle_le hw μ i
      _ ≤ η * |hT.eigenvalues i| := hres
  exact (le_div_iff₀' hrel_pos).2 (le_of_mul_le_mul_right hmul hlam_pos)

/-- **Automatic orthogonality from relative spectral gaps**: if `w₁, w₂` are unit approximate
eigenvectors for distinct nonzero eigenvalues `hT.eigenvalues i₁` and `hT.eigenvalues i₂`
(`i₁ ≠ i₂`) with relative residuals at most `η₁, η₂` and positive relative gaps at least
`relgap₁, relgap₂`, then `‖⟪w₁, w₂⟫_𝕜‖ ≤ η₁ / relgap₁ + η₂ / relgap₂`. -/
theorem norm_inner_le_of_relGap (hT : T.IsHermitian)
    {w₁ w₂ : EuclideanSpace 𝕜 n} {μ₁ μ₂ η₁ η₂ relgap₁ relgap₂ : ℝ} {i₁ i₂ : n}
    (hi : i₁ ≠ i₂) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hlam₁ : hT.eigenvalues i₁ ≠ 0) (hlam₂ : hT.eigenvalues i₂ ≠ 0)
    (hres₁ : ‖Matrix.toEuclideanLin T w₁ - (μ₁ : 𝕜) • w₁‖ ≤ η₁ * |hT.eigenvalues i₁|)
    (hres₂ : ‖Matrix.toEuclideanLin T w₂ - (μ₂ : 𝕜) • w₂‖ ≤ η₂ * |hT.eigenvalues i₂|)
    (hrel₁_pos : 0 < relgap₁) (hrel₂_pos : 0 < relgap₂)
    (hrel₁ : relgap₁ ≤ hT.eigengap μ₁ i₁ / |hT.eigenvalues i₁|)
    (hrel₂ : relgap₂ ≤ hT.eigengap μ₂ i₂ / |hT.eigenvalues i₂|) :
    ‖⟪w₁, w₂⟫_𝕜‖ ≤ η₁ / relgap₁ + η₂ / relgap₂ := by
  have horth := Submodule.norm_inner_le_sin_vecAngle_add
    (hT.eigenvectorBasis.norm_eq_one i₁) (hT.eigenvectorBasis.norm_eq_one i₂)
    (hT.eigenvectorBasis.inner_eq_zero hi) hw₁ hw₂
  have h1 := hT.sin_vecAngle_le_of_relGap hw₁ hlam₁ hres₁ hrel₁_pos hrel₁
  have h2 := hT.sin_vecAngle_le_of_relGap hw₂ hlam₂ hres₂ hrel₂_pos hrel₂
  exact horth.trans (add_le_add h1 h2)

end AutomaticOrthogonality

/-! ### Sharpness and `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma diagonal_finTwo_isHermitian_and_eigenpair :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    ∃ (hT : T.IsHermitian) (i j : Fin 2),
      j ≠ i ∧ Finset.univ.erase i = {j} ∧ hT.eigenvalues i = 0 ∧ hT.eigenvalues j = 1 := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hT : T.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [T, Matrix.conjTranspose, Matrix.diagonal, Function.swap]
  have htrace : hT.eigenvalues 0 + hT.eigenvalues 1 = 1 := by
    simpa [T, Matrix.trace, Matrix.diag, Fin.sum_univ_two, eq_comm] using
      hT.trace_eq_sum_eigenvalues
  have hdet : hT.eigenvalues 0 = 0 ∨ hT.eigenvalues 1 = 0 := by
    simpa [T, Matrix.det_diagonal, Fin.prod_univ_two] using hT.det_eq_prod_eigenvalues.symm
  rcases hdet with h0 | h1
  · refine ⟨hT, 0, 1, by decide, by decide, h0, by linarith⟩
  · refine ⟨hT, 1, 0, by decide, by decide, h1, by linarith⟩

/-- Sharp equality witness on `EuclideanSpace ℝ (Fin 2)` for `T = Matrix.diagonal ![0, 1]`:
Parlett's $\sin\theta$ bound is attained with exact equality at `μ = 0` and
`sin θ = 1 / √2 > 0`. -/
theorem eigengap_mul_sin_vecAngle_sharp_finTwo :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    ∃ (hT : T.IsHermitian) (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      ‖v‖ = 1 ∧
      0 < hT.eigengap 0 i ∧
      Real.sin (Submodule.vecAngle ℝ v (hT.eigenvectorBasis i)) = 1 / √2 ∧
      0 < Real.sin (Submodule.vecAngle ℝ v (hT.eigenvectorBasis i)) ∧
      hT.eigengap 0 i * Real.sin (Submodule.vecAngle ℝ v (hT.eigenvectorBasis i)) =
        ‖Matrix.toEuclideanLin T v - (0 : ℝ) • v‖ := by
  dsimp only
  obtain ⟨hT, i, j, hji, herase, hi0, hj1⟩ := diagonal_finTwo_isHermitian_and_eigenpair
  let b := hT.eigenvectorBasis
  let c : ℝ := 1 / √2
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp [c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let v : EuclideanSpace ℝ (Fin 2) := c • b i + c • b j
  have hij : i ≠ j := hji.symm
  have hv_norm : ‖v‖ = 1 := by
    have horth : ⟪c • b i, c • b j⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, b.inner_eq_zero hij, mul_zero, mul_zero]
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth,
        norm_smul, norm_smul, b.norm_eq_one i, b.norm_eq_one j, mul_one,
        Real.norm_eq_abs, abs_of_pos hc_pos, ← sq, hc_sq]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).1 hsq
  have hgap : hT.eigengap 0 i = 1 := by rw [eigengap_def]; simp [herase, hj1]
  have hsin : Real.sin (Submodule.vecAngle ℝ v (b i)) = 1 / √2 := by
    have hproj : (Submodule.span ℝ {b i}).starProjection v = c • b i := by
      rw [Submodule.starProjection_unit_singleton ℝ (b.norm_eq_one i) v]
      have hinner : ⟪b i, v⟫_ℝ = c := by
        simp [v, inner_add_right, inner_smul_right, b.inner_eq_zero hij]
      rw [hinner]
    rw [Submodule.sin_vecAngle_eq ℝ (ne_zero_of_norm_eq_one hv_norm) (b.orthonormal.ne_zero i),
      hproj, hv_norm, div_one]
    simp [v, norm_smul, b.norm_eq_one j, Real.norm_eq_abs, c]
  have hres : ‖Matrix.toEuclideanLin (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)) v - (0 : ℝ) • v‖ =
      1 / √2 := by
    have hTv : Matrix.toEuclideanLin (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)) v = c • b j := by
      dsimp only [v, b]
      rw [map_add, map_smul, map_smul, toEuclideanLin_eigenvectorBasis hT i,
        toEuclideanLin_eigenvectorBasis hT j, hi0, hj1]
      simp
    rw [zero_smul, sub_zero, hTv, norm_smul, b.norm_eq_one j, mul_one, Real.norm_eq_abs,
      abs_of_pos hc_pos]
  exact ⟨hT, i, v, hv_norm, by rw [hgap]; exact zero_lt_one, hsin,
    by rw [hsin]; exact hc_pos, by rw [hgap, one_mul, hsin, hres]⟩

/-- Positive and negative spectral gap witnesses on `EuclideanSpace ℝ (Fin 2)` for
`T = Matrix.diagonal ![0, 1]`: `0 < hT.eigengap 0 i` when `μ = 0` is separated from the other
eigenvalue `1`, whereas `hT.eigengap 1 i = 0` when `μ = 1` collides with it. -/
theorem eigengap_pos_and_zero_finTwo :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    ∃ (hT : T.IsHermitian) (i : Fin 2),
      0 < hT.eigengap 0 i ∧ hT.eigengap 1 i = 0 := by
  dsimp only
  obtain ⟨hT, i, j, _, herase, _, hj1⟩ := diagonal_finTwo_isHermitian_and_eigenpair
  exact ⟨hT, i, by rw [eigengap_def]; simp [herase, hj1],
    by rw [eigengap_def]; simp [herase, hj1]⟩

end Witnesses

end IsHermitian

end Matrix
