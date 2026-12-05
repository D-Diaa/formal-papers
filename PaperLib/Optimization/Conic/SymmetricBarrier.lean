module

public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.Analysis.Matrix.Realify

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Conic Logarithmic Barriers, Nesterov--Todd Scaling, and Realification

Foundational barrier, Jordan-algebraic, scaling, realification, and matrix-splitting machinery for
symmetric conic interior-point methods (SDP and LP): relative interior (`intrinsicInterior`)
utilities, symmetrized SDP and coordinatewise LP Jordan products (with `Fin 2` non-symmetric
counterexamples), SDP and LP logarithmic barriers with sharp Fenchel--Young duality and exact
attainment, Nesterov--Todd scaling via `TauCeti.geometricMean` and `CFC.sqrt`, realification trace
doubling, isolated-diagonal SDP splitting, permutation similarity, matrix bandwidth, and concrete
`Fin 2` / `Fin 3` witnesses.

## Main declarations

- `Set.intrinsicInterior_singleton_zero`, `Set.interior_singleton_zero_eq_empty`,
  `Set.affineSpan_eq_top_of_nonempty_interior`,
  `Set.intrinsicInterior_eq_interior_of_nonempty_interior`.
- `Matrix.symmJordanMul`, `Matrix.symmJordanMul_eq_half_mul_add_mul_of_isSymm`,
  `Matrix.symmJordanMul_one_of_isSymm`, `Matrix.symmJordanMul_inv_of_isSymm`,
  `Matrix.symmJordanMul_jordan_identity_of_isSymm`,
  `Matrix.exists_symmJordanMul_ne_half_mul_add_mul`, `Matrix.exists_not_symmJordanMul_one`,
  `Matrix.exists_not_symmJordanMul_jordan_identity`.
- `ProperCone.lpJordanMul`, `ProperCone.lpJordanOne`, `ProperCone.lpJordanInv`,
  `ProperCone.lpJordanMul_eq_diagonal_mulVec`, `ProperCone.lpJordanMul_inv`.
- `Matrix.sdpLogBarrier`, `Matrix.sdpDualLogBarrier`,
  `Matrix.sdpDualLogBarrier_le_trace_add_sdpLogBarrier`,
  `Matrix.trace_add_sdpLogBarrier_smul_inv`, `Matrix.unbounded_trace_sub_sdpLogBarrier`.
- `ProperCone.lpLogBarrier`, `ProperCone.lpDualLogBarrier`,
  `ProperCone.lpDualLogBarrier_le_dotProduct_add_lpLogBarrier`,
  `ProperCone.dotProduct_add_lpLogBarrier_smul_lpJordanInv`,
  `ProperCone.unbounded_dotProduct_sub_lpLogBarrier`.
- `Matrix.sdpNtMatrixW`, `Matrix.sdpNtScalingG`, `Matrix.sdpNtMatrixW_posDef`,
  `Matrix.sdpNtMatrixW_mul_mul_sdpNtMatrixW`,
  `Matrix.sdpNtMatrixW_eq_sqrt_mul_inv_sqrt_mul_sqrt`, `Matrix.sdpNtScalingG_posDef`,
  `Matrix.sdpNtScalingG_inv_mul_inv`, `Matrix.sdpNtScalingG_inv_mul_z_mul_inv_eq`.
- `Matrix.trace_realify`, `Matrix.trace_transpose_mul_realify`,
  `Matrix.half_trace_transpose_mul_realify`,
  `Matrix.trace_transpose_mul_realify_eq_re_trace_iff`.
- `Matrix.insertIsolatedDiag`, `Matrix.isSymm_insertIsolatedDiag_iff`,
  `Matrix.posSemidef_insertIsolatedDiag_iff`, `Matrix.posDef_insertIsolatedDiag_iff`,
  `Matrix.trace_mul_insertIsolatedDiag`, `Matrix.permuteMatrix`,
  `Matrix.isSymm_permuteMatrix_iff`, `Matrix.posSemidef_permuteMatrix_iff`,
  `Matrix.posDef_permuteMatrix_iff`, `Matrix.trace_permuteMatrix_mul`,
  `Matrix.bandwidth`, `Matrix.bandwidth_le_iff`, `Matrix.bandwidth_zero`.
-/

@[expose] public section

/-! ### 1. Relative interior (`intrinsicInterior`) utilities -/

namespace Set

section IntrinsicInterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic (relative) interior of `{0}` in a real normed space is `{0}`. -/
theorem intrinsicInterior_singleton_zero :
    intrinsicInterior ℝ ({0} : Set E) = {0} :=
  _root_.intrinsicInterior_singleton (0 : E)

/-- In a nontrivial real normed space, the topological interior of `{0}` is empty. -/
theorem interior_singleton_zero_eq_empty [Nontrivial E] :
    interior ({0} : Set E) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  have hx0 : x = 0 := mem_singleton_iff.mp (interior_subset hx)
  subst hx0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hmem : t • v ∈ ({0} : Set E) := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    have htv : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp
    linarith)
  exact (smul_eq_zero.mp (mem_singleton_iff.mp hmem)).elim ht.ne' hv

/-- A subset of a real normed space with nonempty topological interior has full affine span `⊤`. -/
theorem affineSpan_eq_top_of_nonempty_interior {S : Set E} (hS : (interior S).Nonempty) :
    affineSpan ℝ S = ⊤ :=
  _root_.affineSpan_eq_top_of_nonempty_interior (hS.mono (interior_mono (subset_convexHull ℝ S)))

/-- Whenever a subset `S` of a real normed space has nonempty topological interior, its intrinsic
interior coincides with its topological interior. -/
theorem intrinsicInterior_eq_interior_of_nonempty_interior {S : Set E}
    (hS : (interior S).Nonempty) :
    intrinsicInterior ℝ S = interior S := by
  refine subset_antisymm ?_ interior_subset_intrinsicInterior
  have htop : affineSpan ℝ S = ⊤ := affineSpan_eq_top_of_nonempty_interior hS
  intro x hx
  rcases mem_intrinsicInterior.mp hx with ⟨y, hy, rfl⟩
  rcases mem_interior.mp hy with ⟨U, hUS, hUopen, hyU⟩
  rcases isOpen_induced_iff.mp hUopen with ⟨V, hVopen, rfl⟩
  refine mem_interior.mpr ⟨V, fun z hz ↦ ?_, hVopen, hyU⟩
  have hzspan : z ∈ affineSpan ℝ S := by rw [htop]; trivial
  exact hUS (show (⟨z, hzspan⟩ : affineSpan ℝ S) ∈ (↑) ⁻¹' V from hz)

end IntrinsicInterior

end Set

/-! ### 2. SDP and LP Jordan products -/

namespace Matrix

section SymmJordanMul
variable {n : Type*} [Fintype n]

/-- The symmetrized real matrix Jordan product
$\frac{1}{2}(X Z^\top + Z X^\top)$ on `Matrix n n ℝ`. On symmetric matrices this agrees with the
standard Euclidean Jordan algebra product $\frac{1}{2}(X Z + Z X)$. -/
noncomputable def symmJordanMul (X Z : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (X * Zᵀ + Z * Xᵀ)

/-- Definitional formula for `Matrix.symmJordanMul`. -/
lemma symmJordanMul_def (X Z : Matrix n n ℝ) :
    symmJordanMul X Z = (1 / 2 : ℝ) • (X * Zᵀ + Z * Xᵀ) := rfl

@[simp, grind =] lemma symmJordanMul_apply (X Z : Matrix n n ℝ) (i j : n) :
    symmJordanMul X Z i j = (1 / 2 : ℝ) * ((X * Zᵀ) i j + (Z * Xᵀ) i j) := rfl

/-- `Matrix.symmJordanMul X Z` is always symmetric, even for non-symmetric `X` and `Z`. -/
theorem symmJordanMul_isSymm (X Z : Matrix n n ℝ) : (symmJordanMul X Z).IsSymm := by
  rw [IsSymm, symmJordanMul_def, transpose_smul, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, add_comm]

/-- `Matrix.symmJordanMul` is commutative. -/
theorem symmJordanMul_comm (X Z : Matrix n n ℝ) : symmJordanMul X Z = symmJordanMul Z X := by
  rw [symmJordanMul_def, symmJordanMul_def, add_comm]

/-- On symmetric matrices, `Matrix.symmJordanMul X Z` equals `(1 / 2 : ℝ) • (X * Z + Z * X)`. -/
theorem symmJordanMul_eq_half_mul_add_mul_of_isSymm {X Z : Matrix n n ℝ}
    (hX : X.IsSymm) (hZ : Z.IsSymm) :
    symmJordanMul X Z = (1 / 2 : ℝ) • (X * Z + Z * X) := by
  rw [symmJordanMul_def, hX.eq, hZ.eq]

/-- The identity matrix is a unit for `Matrix.symmJordanMul` on symmetric matrices. -/
theorem symmJordanMul_one_of_isSymm [DecidableEq n] {X : Matrix n n ℝ} (hX : X.IsSymm) :
    symmJordanMul X 1 = X := by
  rw [symmJordanMul_eq_half_mul_add_mul_of_isSymm hX isSymm_one, Matrix.mul_one, Matrix.one_mul,
    ← two_smul ℝ X, smul_smul]
  norm_num

/-- For a nonsingular symmetric matrix `Z`, `Matrix.symmJordanMul Z Z⁻¹ = 1`. -/
theorem symmJordanMul_inv_of_isSymm [DecidableEq n] {Z : Matrix n n ℝ}
    (hZ : Z.IsSymm) (hdet : IsUnit Z.det) :
    symmJordanMul Z Z⁻¹ = 1 := by
  have hZinv : Z⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hZ.eq]
  rw [symmJordanMul_eq_half_mul_add_mul_of_isSymm hZ hZinv, mul_nonsing_inv Z hdet,
    nonsing_inv_mul Z hdet, ← two_smul ℝ (1 : Matrix n n ℝ), smul_smul]
  norm_num

/-- On symmetric matrices, `Matrix.symmJordanMul` satisfies the Jordan identity
`(X ∘ Z) ∘ (X ∘ X) = X ∘ (Z ∘ (X ∘ X))`. -/
theorem symmJordanMul_jordan_identity_of_isSymm {X Z : Matrix n n ℝ}
    (hX : X.IsSymm) (hZ : Z.IsSymm) :
    symmJordanMul (symmJordanMul X Z) (symmJordanMul X X) =
      symmJordanMul X (symmJordanMul Z (symmJordanMul X X)) := by
  have hXX : symmJordanMul X X = X * X := by
    rw [symmJordanMul_eq_half_mul_add_mul_of_isSymm hX hX, ← two_smul ℝ (X * X), smul_smul]
    norm_num
  have hXXs : (X * X).IsSymm := by rw [IsSymm, transpose_mul, hX.eq]
  rw [hXX, symmJordanMul_eq_half_mul_add_mul_of_isSymm (symmJordanMul_isSymm X Z) hXXs,
    symmJordanMul_eq_half_mul_add_mul_of_isSymm hX (symmJordanMul_isSymm Z (X * X)),
    symmJordanMul_eq_half_mul_add_mul_of_isSymm hX hZ,
    symmJordanMul_eq_half_mul_add_mul_of_isSymm hZ hXXs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  congr 1; abel

private def fin2E01 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def fin2E10 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Non-symmetric `Fin 2` counterexample showing `symmJordanMul X Z ≠ (1 / 2) • (X * Z + Z * X)`
in general. -/
theorem exists_symmJordanMul_ne_half_mul_add_mul :
    ∃ X Z : Matrix (Fin 2) (Fin 2) ℝ, symmJordanMul X Z ≠ (1 / 2 : ℝ) • (X * Z + Z * X) := by
  refine ⟨fin2E01, fin2E10, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [symmJordanMul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    transpose_apply, Fin.sum_univ_two, fin2E01, fin2E10, Matrix.of_apply, smul_eq_mul] at h00
  norm_num at h00

/-- Non-symmetric `Fin 2` counterexample showing `symmJordanMul X 1 ≠ X` in general. -/
theorem exists_not_symmJordanMul_one :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, symmJordanMul X 1 ≠ X := by
  refine ⟨fin2E01, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun h 1) 0
  simp only [symmJordanMul_apply, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
    Fin.sum_univ_two, fin2E01, Matrix.of_apply] at h10
  norm_num at h10

/-- Non-symmetric `Fin 2` counterexample showing `symmJordanMul` fails the Jordan identity without
symmetry hypotheses. -/
theorem exists_not_symmJordanMul_jordan_identity :
    ∃ X Z : Matrix (Fin 2) (Fin 2) ℝ,
      symmJordanMul (symmJordanMul X Z) (symmJordanMul X X) ≠
        symmJordanMul X (symmJordanMul Z (symmJordanMul X X)) := by
  refine ⟨fin2E01, fin2E10, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [symmJordanMul_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, fin2E01,
    fin2E10, Matrix.of_apply] at h00
  norm_num at h00

end SymmJordanMul

end Matrix

namespace ProperCone

section LpJordan
open scoped Matrix
variable {ι : Type*}

/-- Coordinatewise (Hadamard) Jordan product on `ι → ℝ` for the nonnegative orthant LP cone. -/
def lpJordanMul (x z : ι → ℝ) : ι → ℝ := fun i ↦ x i * z i

lemma lpJordanMul_def (x z : ι → ℝ) : lpJordanMul x z = fun i ↦ x i * z i := rfl

@[simp, grind =] lemma lpJordanMul_apply (x z : ι → ℝ) (i : ι) :
    lpJordanMul x z i = x i * z i := rfl

/-- Jordan identity element `fun _ ↦ 1` on `ι → ℝ` for the nonnegative orthant LP cone. -/
def lpJordanOne (ι : Type*) : ι → ℝ := fun _ ↦ 1

lemma lpJordanOne_def (ι : Type*) : lpJordanOne ι = fun _ ↦ 1 := rfl

@[simp, grind =] lemma lpJordanOne_apply (i : ι) : lpJordanOne ι i = 1 := rfl

/-- Coordinatewise Jordan inverse `fun i ↦ (z i)⁻¹` on `ι → ℝ`. -/
noncomputable def lpJordanInv (z : ι → ℝ) : ι → ℝ := fun i ↦ (z i)⁻¹

lemma lpJordanInv_def (z : ι → ℝ) : lpJordanInv z = fun i ↦ (z i)⁻¹ := rfl

@[simp, grind =] lemma lpJordanInv_apply (z : ι → ℝ) (i : ι) :
    lpJordanInv z i = (z i)⁻¹ := rfl

/-- `ProperCone.lpJordanMul x z` equals the diagonal matrix-vector product `diagonal x *ᵥ z`. -/
theorem lpJordanMul_eq_diagonal_mulVec [Fintype ι] [DecidableEq ι] (x z : ι → ℝ) :
    lpJordanMul x z = Matrix.diagonal x *ᵥ z := by
  ext i; simp [Matrix.mulVec_diagonal]

/-- `ProperCone.lpJordanMul` is commutative. -/
theorem lpJordanMul_comm (x z : ι → ℝ) : lpJordanMul x z = lpJordanMul z x :=
  funext fun i ↦ mul_comm (x i) (z i)

/-- `ProperCone.lpJordanOne ι` is a right unit for `ProperCone.lpJordanMul`. -/
@[simp] theorem lpJordanMul_one (x : ι → ℝ) : lpJordanMul x (lpJordanOne ι) = x := by
  ext i; simp

/-- For coordinatewise nonzero `z`, `lpJordanMul z (lpJordanInv z) = lpJordanOne ι`. -/
theorem lpJordanMul_inv {z : ι → ℝ} (hz : ∀ i, z i ≠ 0) :
    lpJordanMul z (lpJordanInv z) = lpJordanOne ι := by
  ext i; simp [mul_inv_cancel₀ (hz i)]

end LpJordan

end ProperCone

/-! ### 3. Logarithmic barriers and sharp variational duality for SDP and LP -/

namespace Matrix

section SdpBarrier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Primal logarithmic barrier $-\nu \log \det(X)$ for the positive semidefinite cone. -/
noncomputable def sdpLogBarrier (ν : ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  -ν * Real.log X.det

/-- Definitional formula for `Matrix.sdpLogBarrier`. -/
lemma sdpLogBarrier_def (ν : ℝ) (X : Matrix ι ι ℝ) :
    sdpLogBarrier ν X = -ν * Real.log X.det := rfl

/-- Dual logarithmic barrier $\nu \log \det(Z) + |\iota| \nu (1 - \log \nu)$ for the positive
semidefinite cone (the negative Fenchel conjugate of `sdpLogBarrier ν`). -/
noncomputable def sdpDualLogBarrier (ν : ℝ) (Z : Matrix ι ι ℝ) : ℝ :=
  ν * Real.log Z.det + (Fintype.card ι : ℝ) * ν * (1 - Real.log ν)

/-- Definitional formula for `Matrix.sdpDualLogBarrier`. -/
lemma sdpDualLogBarrier_def (ν : ℝ) (Z : Matrix ι ι ℝ) :
    sdpDualLogBarrier ν Z = ν * Real.log Z.det + (Fintype.card ι : ℝ) * ν * (1 - Real.log ν) :=
  rfl

/-- **Sharp variational duality for the SDP logarithmic barrier**: for `X.PosDef`, `Z.PosDef`, and
`0 < ν`, `sdpDualLogBarrier ν Z ≤ (Zᵀ * X).trace + sdpLogBarrier ν X`. -/
theorem sdpDualLogBarrier_le_trace_add_sdpLogBarrier {ν : ℝ} {X Z : Matrix ι ι ℝ}
    (hX : X.PosDef) (hZ : Z.PosDef) (hν : 0 < ν) :
    sdpDualLogBarrier ν Z ≤ (Zᵀ * X).trace + sdpLogBarrier ν X := by
  open scoped MatrixOrder in
  let R : Matrix ι ι ℝ := CFC.sqrt Z
  let M : Matrix ι ι ℝ := R * X * R
  have hR_star : star R = R := by
    rw [Matrix.star_eq_conjTranspose, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z)).isHermitian.eq]
  have hM : M.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := X)
      (hZ.isStrictlyPositive.isUnit_cfcSqrt Z)).mpr hX
    rwa [hR_star] at h
  have hM_trace : M.trace = (Zᵀ * X).trace := by
    rw [(isHermitian_iff_isSymm.mp hZ.isHermitian).eq, trace_mul_comm Z X]
    exact hZ.posSemidef.trace_sqrt_mul_mul_sqrt X
  have hM_det : M.det = Z.det * X.det := by
    calc M.det = R.det * X.det * R.det := by simp [M, det_mul]
      _ = (R * R).det * X.det := by rw [det_mul]; ring
      _ = Z.det * X.det := by rw [CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg]
  have hlog_det :
      Real.log Z.det + Real.log X.det = ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i) := by
    rw [← Real.log_mul hZ.det_pos.ne' hX.det_pos.ne', ← hM_det,
      hM.isHermitian.det_eq_prod_eigenvalues]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne'
  have hterm : ∀ i : ι,
      ν * Real.log (hM.isHermitian.eigenvalues i) + ν * (1 - Real.log ν) ≤
        hM.isHermitian.eigenvalues i := fun i ↦ by
    have hi : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
    have hle := Real.log_le_sub_one_of_pos (div_pos hi hν)
    rw [Real.log_div hi.ne' hν.ne'] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hν.le
    have hdiv : ν * (hM.isHermitian.eigenvalues i / ν - 1) = hM.isHermitian.eigenvalues i - ν := by
      field_simp
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hlhs :
      ∑ i : ι, (ν * Real.log (hM.isHermitian.eigenvalues i) + ν * (1 - Real.log ν)) =
        ν * (Real.log Z.det + Real.log X.det) + (Fintype.card ι : ℝ) * ν * (1 - Real.log ν) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hlog_det, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hrhs : ∑ i : ι, hM.isHermitian.eigenvalues i = (Zᵀ * X).trace := by
    rw [← hM_trace, hM.isHermitian.trace_eq_sum_eigenvalues]; simp
  rw [sdpDualLogBarrier_def, sdpLogBarrier_def]; linarith

/-- **Exact attainment for the SDP logarithmic barrier**: for `Z.PosDef` and `0 < ν`, the primal
point `X = ν • Z⁻¹` achieves equality in `Matrix.sdpDualLogBarrier_le_trace_add_sdpLogBarrier`. -/
theorem trace_add_sdpLogBarrier_smul_inv {ν : ℝ} {Z : Matrix ι ι ℝ}
    (hZ : Z.PosDef) (hν : 0 < ν) :
    (Zᵀ * (ν • Z⁻¹)).trace + sdpLogBarrier ν (ν • Z⁻¹) = sdpDualLogBarrier ν Z := by
  have hZ_det_pos : 0 < Z.det := hZ.det_pos
  have htr : (Zᵀ * (ν • Z⁻¹)).trace = (Fintype.card ι : ℝ) * ν := by
    rw [(isHermitian_iff_isSymm.mp hZ.isHermitian).eq, Matrix.mul_smul,
      mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ_det_pos.ne'), trace_smul, trace_one,
      smul_eq_mul, mul_comm]
  have hlog : Real.log (ν • Z⁻¹).det = (Fintype.card ι : ℝ) * Real.log ν - Real.log Z.det := by
    rw [det_smul, det_nonsing_inv, Ring.inverse_eq_inv',
      Real.log_mul (pow_ne_zero _ hν.ne') (inv_ne_zero hZ_det_pos.ne'),
      Real.log_pow, Real.log_inv]
    ring
  rw [sdpLogBarrier_def, sdpDualLogBarrier_def, htr, hlog]; ring

/-- **Unboundedness of the opposite-sign SDP barrier objective**: on any nonempty finite index type,
for `Z.PosDef` and `0 < ν`, `(Zᵀ * X).trace - sdpLogBarrier ν X` is unbounded above on
`{X | X.PosDef}`. -/
theorem unbounded_trace_sub_sdpLogBarrier [Nonempty ι] {ν : ℝ} {Z : Matrix ι ι ℝ}
    (hZ : Z.PosDef) (hν : 0 < ν) :
    ∀ M : ℝ, ∃ X : Matrix ι ι ℝ, X.PosDef ∧ M < (Zᵀ * X).trace - sdpLogBarrier ν X := by
  intro M
  have hZ_tr_pos : 0 < Z.trace := by
    rw [hZ.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.sum_pos (fun i _ ↦ hZ.eigenvalues_pos i) Finset.univ_nonempty
  let t : ℝ := max 1 (M / Z.trace + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  refine ⟨t • (1 : Matrix ι ι ℝ), PosDef.one.smul (lt_of_lt_of_le zero_lt_one ht1), ?_⟩
  have htr : (Zᵀ * (t • (1 : Matrix ι ι ℝ))).trace = t * Z.trace := by
    rw [(isHermitian_iff_isSymm.mp hZ.isHermitian).eq, Matrix.mul_smul, Matrix.mul_one,
      trace_smul, smul_eq_mul]
  have hbar : 0 ≤ -sdpLogBarrier ν (t • (1 : Matrix ι ι ℝ)) := by
    rw [sdpLogBarrier_def, neg_mul, neg_neg, det_smul, det_one, mul_one, Real.log_pow]
    exact mul_nonneg hν.le (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ht1))
  have hMt : M < t * Z.trace := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (M / Z.trace + 1)) hZ_tr_pos.le
    rw [add_mul, div_mul_cancel₀ M hZ_tr_pos.ne', one_mul] at hmul; linarith
  rw [sub_eq_add_neg, htr]; linarith

end SdpBarrier

end Matrix

namespace ProperCone

section LpBarrier
variable {ι : Type*} [Fintype ι]

/-- Primal logarithmic barrier $-\sum_i \nu \log(x_i)$ for the nonnegative orthant LP cone. -/
noncomputable def lpLogBarrier (ν : ℝ) (x : ι → ℝ) : ℝ :=
  -∑ i, ν * Real.log (x i)

/-- Definitional formula for `ProperCone.lpLogBarrier`. -/
lemma lpLogBarrier_def (ν : ℝ) (x : ι → ℝ) :
    lpLogBarrier ν x = -∑ i, ν * Real.log (x i) := rfl

/-- Dual logarithmic barrier $\sum_i (\nu \log(z_i) + \nu (1 - \log \nu))$ for the nonnegative
orthant LP cone. -/
noncomputable def lpDualLogBarrier (ν : ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, (ν * Real.log (z i) + ν * (1 - Real.log ν))

/-- Definitional formula for `ProperCone.lpDualLogBarrier`. -/
lemma lpDualLogBarrier_def (ν : ℝ) (z : ι → ℝ) :
    lpDualLogBarrier ν z = ∑ i, (ν * Real.log (z i) + ν * (1 - Real.log ν)) := rfl

/-- **Sharp variational duality for the LP logarithmic barrier**: for coordinatewise positive `x, z`
and `0 < ν`, `lpDualLogBarrier ν z ≤ z ⬝ᵥ x + lpLogBarrier ν x`. -/
theorem lpDualLogBarrier_le_dotProduct_add_lpLogBarrier {ν : ℝ} {x z : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) (hν : 0 < ν) :
    lpDualLogBarrier ν z ≤ z ⬝ᵥ x + lpLogBarrier ν x := by
  rw [lpDualLogBarrier_def, lpLogBarrier_def, dotProduct, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hz i) (hx i)) hν)
  rw [Real.log_div (mul_pos (hz i) (hx i)).ne' hν.ne', Real.log_mul (hz i).ne' (hx i).ne'] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hν.le
  have hdiv : ν * (z i * x i / ν - 1) = z i * x i - ν := by field_simp
  linarith

/-- **Exact attainment for the LP logarithmic barrier**: for coordinatewise positive `z` and
`0 < ν`, `x = ν • lpJordanInv z` attains equality in
`ProperCone.lpDualLogBarrier_le_dotProduct_add_lpLogBarrier`. -/
theorem dotProduct_add_lpLogBarrier_smul_lpJordanInv {ν : ℝ} {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) (hν : 0 < ν) :
    z ⬝ᵥ (ν • lpJordanInv z) + lpLogBarrier ν (ν • lpJordanInv z) = lpDualLogBarrier ν z := by
  rw [lpLogBarrier_def, lpDualLogBarrier_def, dotProduct, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, lpJordanInv_apply, smul_eq_mul]
  rw [Real.log_mul hν.ne' (inv_ne_zero (hz i).ne'), Real.log_inv]
  have hzx : z i * (ν * (z i)⁻¹) = ν := by field_simp [(hz i).ne']
  rw [hzx]; ring

/-- **Unboundedness of the opposite-sign LP barrier objective**: on any nonempty finite index type,
for coordinatewise positive `z` and `0 < ν`, `z ⬝ᵥ x - lpLogBarrier ν x` is unbounded above on
`{x | ∀ i, 0 < x i}`. -/
theorem unbounded_dotProduct_sub_lpLogBarrier [Nonempty ι] {ν : ℝ} {z : ι → ℝ}
    (hz : ∀ i, 0 < z i) (hν : 0 < ν) :
    ∀ M : ℝ, ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ M < z ⬝ᵥ x - lpLogBarrier ν x := by
  intro M
  have hsum_pos : 0 < ∑ i : ι, z i := Finset.sum_pos (fun i _ ↦ hz i) Finset.univ_nonempty
  let t : ℝ := max 1 (M / (∑ i : ι, z i) + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  refine ⟨fun _ ↦ t, fun _ ↦ lt_of_lt_of_le zero_lt_one ht1, ?_⟩
  have hdot : z ⬝ᵥ (fun _ : ι ↦ t) = t * ∑ i : ι, z i := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hbar : 0 ≤ -lpLogBarrier ν (fun _ : ι ↦ t) := by
    rw [lpLogBarrier_def, neg_neg]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hν.le (Real.log_nonneg ht1)
  have hMt : M < t * ∑ i : ι, z i := by
    have hmul := mul_le_mul_of_nonneg_right
      (le_max_right (1 : ℝ) (M / (∑ i : ι, z i) + 1)) hsum_pos.le
    rw [add_mul, div_mul_cancel₀ M hsum_pos.ne', one_mul] at hmul; linarith
  rw [sub_eq_add_neg, hdot]; linarith

end LpBarrier

end ProperCone

/-! ### 4. SDP Nesterov--Todd scaling via `TauCeti.geometricMean` and `CFC.sqrt` -/

namespace Matrix

section NesterovTodd
open Ring
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Nesterov--Todd scaling matrix $W = Z^{-1} \# X$ satisfying $W Z W = X$ for positive
definite `X, Z`, defined directly via `TauCeti.geometricMean`. -/
noncomputable def sdpNtMatrixW (X Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  TauCeti.geometricMean Z⁻¹ʳ X

/-- Definitional formula for `Matrix.sdpNtMatrixW`. -/
lemma sdpNtMatrixW_def (X Z : Matrix ι ι ℝ) :
    sdpNtMatrixW X Z = TauCeti.geometricMean Z⁻¹ʳ X := rfl

/-- The symmetric Nesterov--Todd scaling factor $G = (X^{-1} \# Z)^{1/2} = W^{-1/2}$ satisfying
$G^{-1} Z G^{-\top} = G X G^\top$. -/
noncomputable def sdpNtScalingG (X Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (TauCeti.geometricMean X⁻¹ʳ Z)

/-- Definitional formula for `Matrix.sdpNtScalingG`. -/
lemma sdpNtScalingG_def (X Z : Matrix ι ι ℝ) :
    sdpNtScalingG X Z = CFC.sqrt (TauCeti.geometricMean X⁻¹ʳ Z) := rfl

/-- The Nesterov--Todd matrix `sdpNtMatrixW X Z` is always symmetric. -/
theorem sdpNtMatrixW_isSymm (X Z : Matrix ι ι ℝ) : (sdpNtMatrixW X Z).IsSymm :=
  isHermitian_iff_isSymm.mp Matrix.isHermitian_geometricMean

/-- For positive definite `X` and `Z`, `sdpNtMatrixW X Z` is positive definite. -/
theorem sdpNtMatrixW_posDef {X Z : Matrix ι ι ℝ} (hX : X.PosDef) (hZ : Z.PosDef) :
    (sdpNtMatrixW X Z).PosDef :=
  hZ.posDef_geometricMean_ringInverse hX

/-- The Nesterov--Todd transport equation $W Z W = X$ for positive definite `X, Z`. -/
theorem sdpNtMatrixW_mul_mul_sdpNtMatrixW {X Z : Matrix ι ι ℝ} (hX : X.PosDef) (hZ : Z.PosDef) :
    sdpNtMatrixW X Z * Z * sdpNtMatrixW X Z = X := by
  have h := hZ.mul_mul_conjTranspose_geometricMean hX.posSemidef
  rwa [Matrix.isHermitian_geometricMean.eq] at h

/-- Explicit symmetric square-root formula for the Nesterov--Todd scaling matrix:
$W = X^{1/2}(X^{1/2} Z X^{1/2})^{-1/2} X^{1/2}$. -/
theorem sdpNtMatrixW_eq_sqrt_mul_inv_sqrt_mul_sqrt {X Z : Matrix ι ι ℝ}
    (hX : X.PosDef) (hZ : Z.PosDef) :
    sdpNtMatrixW X Z =
      CFC.sqrt X * (CFC.sqrt (CFC.sqrt X * Z * CFC.sqrt X))⁻¹ * CFC.sqrt X := by
  set Q : Matrix ι ι ℝ := CFC.sqrt X
  set R : Matrix ι ι ℝ := CFC.sqrt (Q * Z * Q)
  have hQ_unit : IsUnit Q := hX.isStrictlyPositive.isUnit_cfcSqrt X
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ_unit
  have hQ_star : star Q = Q := by
    rw [Matrix.star_eq_conjTranspose, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian.eq]
  have hQZQ : (Q * Z * Q).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := Z) hQ_unit).mpr hZ
    rwa [hQ_star] at h
  have hR_det : IsUnit R.det :=
    (isUnit_iff_isUnit_det R).mp (hQZQ.isStrictlyPositive.isUnit_cfcSqrt (Q * Z * Q))
  rw [sdpNtMatrixW_def, (hX.inv_geometricMean_ringInverse hZ).symm,
    hX.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
  change (Q⁻¹ * R * Q⁻¹)⁻¹ = Q * R⁻¹ * Q
  refine Matrix.inv_eq_right_inv ?_
  calc (Q⁻¹ * R * Q⁻¹) * (Q * R⁻¹ * Q)
    _ = Q⁻¹ * R * (Q⁻¹ * Q) * R⁻¹ * Q := by simp only [Matrix.mul_assoc]
    _ = Q⁻¹ * (R * R⁻¹) * Q := by
        rw [nonsing_inv_mul Q hQ_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv R hR_det, Matrix.mul_one, nonsing_inv_mul Q hQ_det]

/-- The Nesterov--Todd scaling factor `sdpNtScalingG X Z` is always symmetric. -/
theorem sdpNtScalingG_isSymm (X Z : Matrix ι ι ℝ) : (sdpNtScalingG X Z).IsSymm :=
  isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian

/-- For positive definite `X` and `Z`, `sdpNtScalingG X Z` is positive definite. -/
theorem sdpNtScalingG_posDef {X Z : Matrix ι ι ℝ} (hX : X.PosDef) (hZ : Z.PosDef) :
    (sdpNtScalingG X Z).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    (hX.posDef_geometricMean_ringInverse hZ).isStrictlyPositive.sqrt

/-- Squared inverse identity $G^{-1} G^{-1} = W$ for positive definite `X, Z`. -/
theorem sdpNtScalingG_inv_mul_inv {X Z : Matrix ι ι ℝ} (hX : X.PosDef) (hZ : Z.PosDef) :
    (sdpNtScalingG X Z)⁻¹ * (sdpNtScalingG X Z)⁻¹ = sdpNtMatrixW X Z := by
  set V : Matrix ι ι ℝ := TauCeti.geometricMean X⁻¹ʳ Z
  set G : Matrix ι ι ℝ := sdpNtScalingG X Z
  have hGG : G * G = V :=
    CFC.sqrt_mul_sqrt_self V (hX.posDef_geometricMean_ringInverse hZ).posSemidef.nonneg
  have hG_det : IsUnit G.det := (isUnit_iff_isUnit_det G).mp (sdpNtScalingG_posDef hX hZ).isUnit
  have hinv : V⁻¹ = G⁻¹ * G⁻¹ := Matrix.inv_eq_right_inv <| by
    calc V * (G⁻¹ * G⁻¹) = G * (G * G⁻¹) * G⁻¹ := by rw [← hGG]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv G hG_det, Matrix.mul_one, mul_nonsing_inv G hG_det]
  rw [← hinv]; exact hX.inv_geometricMean_ringInverse hZ

/-- **Symmetric Nesterov--Todd scaling identity**: for positive definite `X, Z`,
$G^{-1} Z G^{-\top} = G X G^\top$. -/
theorem sdpNtScalingG_inv_mul_z_mul_inv_eq {X Z : Matrix ι ι ℝ} (hX : X.PosDef) (hZ : Z.PosDef) :
    (sdpNtScalingG X Z)⁻¹ * Z * (sdpNtScalingG X Z)⁻¹ᵀ =
      sdpNtScalingG X Z * X * (sdpNtScalingG X Z)ᵀ := by
  set G : Matrix ι ι ℝ := sdpNtScalingG X Z
  have hG_symm : G.IsSymm := sdpNtScalingG_isSymm X Z
  have hG_inv_symm : G⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hG_symm.eq]
  have hG_det : IsUnit G.det := (isUnit_iff_isUnit_det G).mp (sdpNtScalingG_posDef hX hZ).isUnit
  rw [hG_symm.eq, hG_inv_symm.eq, ← sdpNtMatrixW_mul_mul_sdpNtMatrixW hX hZ,
    ← sdpNtScalingG_inv_mul_inv hX hZ]
  calc G⁻¹ * Z * G⁻¹
    _ = (G * G⁻¹) * G⁻¹ * Z * G⁻¹ * (G⁻¹ * G) := by
        rw [mul_nonsing_inv G hG_det, nonsing_inv_mul G hG_det, Matrix.one_mul, Matrix.mul_one]
    _ = G * (G⁻¹ * G⁻¹ * Z * (G⁻¹ * G⁻¹)) * G := by simp only [Matrix.mul_assoc]

end NesterovTodd

end Matrix

/-! ### 5. Realification trace doubling -/

namespace Matrix

section RealifyTrace
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The trace of the realification `A.realify` of a square complex matrix `A` is twice the real
part of `A.trace`. -/
theorem trace_realify (A : Matrix n n ℂ) : A.realify.trace = 2 * A.trace.re := by
  simp only [trace, diag_apply, Fintype.sum_sum_type, realify_apply_inl_inl, realify_apply_inr_inr,
    RCLike.re_to_complex, Complex.re_sum]
  ring

/-- **Realification trace doubling**: for complex `m × n` matrices `A` and `B`,
`(A.realifyᵀ * B.realify).trace = 2 * ((Aᴴ * B).trace).re`. -/
theorem trace_transpose_mul_realify (A B : Matrix m n ℂ) :
    (A.realifyᵀ * B.realify).trace = 2 * ((Aᴴ * B).trace).re := by
  rw [← realify_conjTranspose, ← realify_mul, trace_realify]

/-- Half the realified Frobenius inner product recovers `((Aᴴ * B).trace).re`. -/
theorem half_trace_transpose_mul_realify (A B : Matrix m n ℂ) :
    (1 / 2 : ℝ) * (A.realifyᵀ * B.realify).trace = ((Aᴴ * B).trace).re := by
  rw [trace_transpose_mul_realify]; ring

/-- The realified trace `(A.realifyᵀ * B.realify).trace` equals `((Aᴴ * B).trace).re` if and only
if `((Aᴴ * B).trace).re = 0`. -/
theorem trace_transpose_mul_realify_eq_re_trace_iff (A B : Matrix m n ℂ) :
    (A.realifyᵀ * B.realify).trace = ((Aᴴ * B).trace).re ↔ ((Aᴴ * B).trace).re = 0 := by
  rw [trace_transpose_mul_realify]; constructor <;> intro h <;> linarith

end RealifyTrace

/-! ### 6. Isolated-diagonal SDP splitting, permutation similarity, and matrix bandwidth -/

section IsolatedDiag
variable {n : ℕ}

/-- Inserts an isolated diagonal entry `d` at row and column `i : Fin (n + 1)` into an `n × n`
real matrix `Xbar`, with zero off-diagonal entries in row and column `i`. -/
def insertIsolatedDiag (i : Fin (n + 1)) (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of <| Fin.insertNth i (Fin.insertNth i d fun _ ↦ 0)
    fun a ↦ Fin.insertNth i 0 fun b ↦ Xbar a b

lemma insertIsolatedDiag_def (i : Fin (n + 1)) (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    insertIsolatedDiag i Xbar d =
      Matrix.of (Fin.insertNth i (Fin.insertNth i d fun _ ↦ 0)
        fun a ↦ Fin.insertNth i 0 fun b ↦ Xbar a b) := rfl

@[simp, grind =] lemma insertIsolatedDiag_self (i : Fin (n + 1))
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    insertIsolatedDiag i Xbar d i i = d := by simp [insertIsolatedDiag_def]

@[simp, grind =] lemma insertIsolatedDiag_left_succAbove (i : Fin (n + 1))
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (b : Fin n) :
    insertIsolatedDiag i Xbar d i (i.succAbove b) = 0 := by simp [insertIsolatedDiag_def]

@[simp, grind =] lemma insertIsolatedDiag_succAbove_right (i : Fin (n + 1))
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (a : Fin n) :
    insertIsolatedDiag i Xbar d (i.succAbove a) i = 0 := by simp [insertIsolatedDiag_def]

@[simp, grind =] lemma insertIsolatedDiag_succAbove (i : Fin (n + 1))
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (a b : Fin n) :
    insertIsolatedDiag i Xbar d (i.succAbove a) (i.succAbove b) = Xbar a b := by
  simp [insertIsolatedDiag_def]

/-- Deleting row and column `i` from `insertIsolatedDiag i Xbar d` recovers `Xbar`. -/
@[simp] theorem submatrix_insertIsolatedDiag (i : Fin (n + 1))
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    (insertIsolatedDiag i Xbar d).submatrix i.succAbove i.succAbove = Xbar := by
  ext a b; simp

/-- `insertIsolatedDiag i Xbar d` is symmetric if and only if `Xbar` is symmetric. -/
theorem isSymm_insertIsolatedDiag_iff (i : Fin (n + 1)) (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    (insertIsolatedDiag i Xbar d).IsSymm ↔ Xbar.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext a b
    simpa only [transpose_apply, insertIsolatedDiag_succAbove] using
      congrFun (congrFun h (i.succAbove a)) (i.succAbove b)
  · ext r c
    induction r using i.succAboveCases <;> induction c using i.succAboveCases <;> simp [h.apply]

/-- Quadratic form splitting for `Matrix.insertIsolatedDiag`:
`v ⬝ᵥ (insertIsolatedDiag i Xbar d *ᵥ v)` equals
`d * v i ^ 2 + (v ∘ i.succAbove) ⬝ᵥ (Xbar *ᵥ (v ∘ i.succAbove))`. -/
theorem dotProduct_insertIsolatedDiag_mulVec (i : Fin (n + 1)) (Xbar : Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ) (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (insertIsolatedDiag i Xbar d *ᵥ v) =
      d * v i ^ 2 + (v ∘ i.succAbove) ⬝ᵥ (Xbar *ᵥ (v ∘ i.succAbove)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ i, insertIsolatedDiag_self,
    insertIsolatedDiag_left_succAbove, insertIsolatedDiag_succAbove_right,
    insertIsolatedDiag_succAbove, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Function.comp_apply]
  ring

private lemma dotProduct_insertIsolatedDiag_single (i : Fin (n + 1))
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ⬝ᵥ
        (insertIsolatedDiag i Xbar d *ᵥ Pi.single i (1 : ℝ)) = d := by
  rw [dotProduct_insertIsolatedDiag_mulVec]
  have hcomp : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ∘ i.succAbove = 0 := by
    ext a; simp [Fin.succAbove_ne]
  rw [hcomp]; simp

/-- **Isolated-diagonal SDP splitting**: `insertIsolatedDiag i Xbar d` is positive semidefinite
if and only if `Xbar` is positive semidefinite and `0 ≤ d`. -/
theorem posSemidef_insertIsolatedDiag_iff (i : Fin (n + 1)) (Xbar : Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ) :
    (insertIsolatedDiag i Xbar d).PosSemidef ↔ Xbar.PosSemidef ∧ 0 ≤ d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hX, hd⟩ ↦ ?_⟩
  · simpa only [submatrix_insertIsolatedDiag] using h.submatrix i.succAbove
  · have hv := h.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
    rwa [star_trivial, dotProduct_insertIsolatedDiag_single] at hv
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_insertIsolatedDiag_iff i Xbar d).mpr
        (isHermitian_iff_isSymm.mp hX.isHermitian))) fun v ↦ ?_
    rw [star_trivial, dotProduct_insertIsolatedDiag_mulVec]
    have h2 : 0 ≤ (v ∘ i.succAbove) ⬝ᵥ (Xbar *ᵥ (v ∘ i.succAbove)) := by
      simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (v ∘ i.succAbove)
    linarith [mul_nonneg hd (sq_nonneg (v i))]

/-- **Isolated-diagonal positive-definite splitting**: `insertIsolatedDiag i Xbar d` is positive
definite if and only if `Xbar` is positive definite and `0 < d`. -/
theorem posDef_insertIsolatedDiag_iff (i : Fin (n + 1)) (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    (insertIsolatedDiag i Xbar d).PosDef ↔ Xbar.PosDef ∧ 0 < d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hX, hd⟩ ↦ ?_⟩
  · simpa only [submatrix_insertIsolatedDiag] using
      h.submatrix (Fin.succAbove_right_injective (p := i))
  · have hne : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 i; simp at hi
    have hv := h.dotProduct_mulVec_pos hne
    rwa [star_trivial, dotProduct_insertIsolatedDiag_single] at hv
  · refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr ((isSymm_insertIsolatedDiag_iff i Xbar d).mpr
        (isHermitian_iff_isSymm.mp hX.isHermitian))) fun v hv ↦ ?_
    rw [star_trivial, dotProduct_insertIsolatedDiag_mulVec]
    rcases eq_or_ne (v i) 0 with hvi | hvi
    · have hcomp_ne : v ∘ i.succAbove ≠ 0 := fun h0 ↦ hv <| by
        ext r; induction r using i.succAboveCases
        · exact hvi
        · exact congrFun h0 _
      have hpos : 0 < (v ∘ i.succAbove) ⬝ᵥ (Xbar *ᵥ (v ∘ i.succAbove)) := by
        simpa only [star_trivial] using hX.dotProduct_mulVec_pos hcomp_ne
      rw [hvi]; linarith
    · have h2 : 0 ≤ (v ∘ i.succAbove) ⬝ᵥ (Xbar *ᵥ (v ∘ i.succAbove)) := by
        simpa only [star_trivial] using hX.posSemidef.dotProduct_mulVec_nonneg (v ∘ i.succAbove)
      linarith [mul_pos hd (sq_pos_of_ne_zero hvi)]

/-- Trace splitting against `Matrix.insertIsolatedDiag`: for any matrix `A`,
`(A * insertIsolatedDiag i Xbar d).trace` equals
`(A.submatrix i.succAbove i.succAbove * Xbar).trace + A i i * d` (holding unconditionally,
including when `A` has zero off-diagonal entries in row and column `i`). -/
theorem trace_mul_insertIsolatedDiag (i : Fin (n + 1)) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Xbar : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    (A * insertIsolatedDiag i Xbar d).trace =
      (A.submatrix i.succAbove i.succAbove * Xbar).trace + A i i * d := by
  simp only [trace, diag_apply, Matrix.mul_apply, submatrix_apply, Fin.sum_univ_succAbove _ i,
    insertIsolatedDiag_self, insertIsolatedDiag_left_succAbove,
    insertIsolatedDiag_succAbove_right, insertIsolatedDiag_succAbove, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

end IsolatedDiag

section Permute
variable {n : Type*}

/-- Symmetric row-and-column permutation `(permuteMatrix σ A) i j = A (σ i) (σ j)`. -/
def permuteMatrix (σ : Equiv.Perm n) (A : Matrix n n ℝ) : Matrix n n ℝ := A.submatrix σ σ

lemma permuteMatrix_def (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    permuteMatrix σ A = A.submatrix σ σ := rfl

@[simp, grind =] lemma permuteMatrix_apply (σ : Equiv.Perm n) (A : Matrix n n ℝ) (i j : n) :
    permuteMatrix σ A i j = A (σ i) (σ j) := rfl

/-- `Matrix.permuteMatrix σ` commutes with matrix multiplication. -/
@[simp] theorem permuteMatrix_mul [Fintype n] (σ : Equiv.Perm n) (A B : Matrix n n ℝ) :
    permuteMatrix σ A * permuteMatrix σ B = permuteMatrix σ (A * B) := by
  ext i j; simp only [Matrix.mul_apply, permuteMatrix_apply]
  exact Equiv.sum_comp σ fun k ↦ A (σ i) k * B k (σ j)

/-- `Matrix.permuteMatrix σ` preserves matrix trace. -/
@[simp] theorem trace_permuteMatrix [Fintype n] (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    (permuteMatrix σ A).trace = A.trace := by
  simp only [trace, diag_apply, permuteMatrix_apply]; exact Equiv.sum_comp σ fun k ↦ A k k

/-- `permuteMatrix σ A` is symmetric if and only if `A` is symmetric. -/
theorem isSymm_permuteMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    (permuteMatrix σ A).IsSymm ↔ A.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i j; exact h.apply (σ i) (σ j)⟩
  ext i j
  simpa only [transpose_apply, permuteMatrix_apply, Equiv.apply_symm_apply] using
    congrFun (congrFun h (σ.symm i)) (σ.symm j)

/-- `permuteMatrix σ A` is positive semidefinite if and only if `A` is positive semidefinite. -/
theorem posSemidef_permuteMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    (permuteMatrix σ A).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix σ⟩
  have hback : (permuteMatrix σ A).submatrix σ.symm σ.symm = A := by ext i j; simp
  simpa only [hback] using h.submatrix σ.symm

/-- `permuteMatrix σ A` is positive definite if and only if `A` is positive definite. -/
theorem posDef_permuteMatrix_iff (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    (permuteMatrix σ A).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix σ.injective⟩
  have hback : (permuteMatrix σ A).submatrix σ.symm σ.symm = A := by ext i j; simp
  simpa only [hback] using h.submatrix σ.symm.injective

/-- Simultaneous permutation preserves the Frobenius trace product:
`(permuteMatrix σ A * permuteMatrix σ B).trace = (A * B).trace`. -/
theorem trace_permuteMatrix_mul [Fintype n] (σ : Equiv.Perm n) (A B : Matrix n n ℝ) :
    (permuteMatrix σ A * permuteMatrix σ B).trace = (A * B).trace := by
  rw [permuteMatrix_mul, trace_permuteMatrix]

end Permute

section Bandwidth
variable {n : ℕ}

/-- Bandwidth of an `n × n` real matrix: the maximum index distance $|i - j|$ over nonzero entries
`A i j ≠ 0` (and `0` for diagonal or zero matrices). -/
noncomputable def bandwidth (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  let _ := Classical.propDecidable
  Finset.univ.sup fun p : Fin n × Fin n ↦
    if A p.1 p.2 ≠ 0 then Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) else 0

lemma bandwidth_def (A : Matrix (Fin n) (Fin n) ℝ) :
    let _ := Classical.propDecidable
    A.bandwidth = Finset.univ.sup fun p : Fin n × Fin n ↦
      if A p.1 p.2 ≠ 0 then Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) else 0 := rfl

/-- Characterization of `Matrix.bandwidth A ≤ k`: every nonzero entry `A i j ≠ 0` satisfies
`|i - j| ≤ k`. -/
theorem bandwidth_le_iff {A : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} :
    A.bandwidth ≤ k ↔ ∀ i j : Fin n, A i j ≠ 0 → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ k := by
  classical
  rw [bandwidth_def, Finset.sup_le_iff]
  refine ⟨fun h i j hij ↦ by simpa [hij] using h (i, j) (Finset.mem_univ _), fun h p _ ↦ ?_⟩
  split_ifs with hp
  · exact h p.1 p.2 hp
  · exact Nat.zero_le k

/-- The zero matrix has bandwidth `0`. -/
@[simp] theorem bandwidth_zero : (0 : Matrix (Fin n) (Fin n) ℝ).bandwidth = 0 :=
  Nat.eq_zero_of_le_zero <| bandwidth_le_iff.mpr fun _ _ h ↦ False.elim (h rfl)

/-- A matrix has bandwidth `0` if and only if all of its off-diagonal entries vanish. -/
theorem bandwidth_eq_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A.bandwidth = 0 ↔ ∀ i j : Fin n, i ≠ j → A i j = 0 := by
  rw [← Nat.le_zero, bandwidth_le_iff]
  refine ⟨fun h i j hij ↦ by_contra fun hne ↦ hij ?_, fun h i j hne ↦ ?_⟩
  · exact Fin.ext (Int.ofNat.inj (sub_eq_zero.mp
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (h i j hne)))))
  · have heq : i = j := by_contra fun hij ↦ hne (h i j hij)
    simp [heq]

private lemma bandwidth_transpose_le (A : Matrix (Fin n) (Fin n) ℝ) :
    Aᵀ.bandwidth ≤ A.bandwidth :=
  bandwidth_le_iff.mpr fun i j hij ↦ by
    rw [← Int.natAbs_neg, neg_sub]
    exact bandwidth_le_iff.mp le_rfl j i hij

/-- Transposing a matrix preserves its bandwidth. -/
@[simp] theorem bandwidth_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    Aᵀ.bandwidth = A.bandwidth :=
  le_antisymm (bandwidth_transpose_le A) <| by
    simpa only [transpose_transpose] using bandwidth_transpose_le Aᵀ

end Bandwidth

end Matrix

/-! ### 7. Nontrivial concrete witnesses -/

namespace Matrix

/-- Concrete `Fin 2` witness for `Matrix.sdpLogBarrier` and `Matrix.sdpDualLogBarrier`: at `ν = 1`
and `Z = 1`, `X* = 1` attains `sdpDualLogBarrier 1 Z = 2`, while `X = 2 • 1` has strictly larger
primal-barrier value. -/
theorem exists_sdpLogBarrier_witness_fin_two :
    ∃ X Z : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ Z.PosDef ∧
      sdpDualLogBarrier 1 Z < (Zᵀ * X).trace + sdpLogBarrier 1 X ∧
      (Zᵀ * ((1 : ℝ) • Z⁻¹)).trace + sdpLogBarrier 1 ((1 : ℝ) • Z⁻¹) =
        sdpDualLogBarrier 1 Z := by
  refine ⟨(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1, PosDef.one.smul zero_lt_two, PosDef.one,
    ?_, trace_add_sdpLogBarrier_smul_inv PosDef.one zero_lt_one⟩
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
  rw [sdpDualLogBarrier_def, sdpLogBarrier_def]
  simp only [transpose_one, Matrix.one_mul, trace_smul, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, det_one, det_smul, mul_one, Real.log_one, Real.log_pow]
  linarith

/-- Concrete `Fin 2` Nesterov--Todd scaling witness with `X = 4 • 1` and `Z = 1`, where
`sdpNtMatrixW X Z ≠ 1` and `G⁻¹ * Z * G⁻¹ᵀ = G * X * Gᵀ`. -/
theorem exists_sdpNtScaling_witness_fin_two :
    ∃ X Z : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ Z.PosDef ∧ sdpNtMatrixW X Z ≠ 1 ∧
      sdpNtMatrixW X Z * Z * sdpNtMatrixW X Z = X ∧
      (sdpNtScalingG X Z)⁻¹ * Z * (sdpNtScalingG X Z)⁻¹ᵀ =
        sdpNtScalingG X Z * X * (sdpNtScalingG X Z)ᵀ := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  have hX : X.PosDef := PosDef.one.smul (by norm_num)
  have hWZW := sdpNtMatrixW_mul_mul_sdpNtMatrixW hX PosDef.one
  have hne : sdpNtMatrixW X 1 ≠ 1 := fun h1 ↦ by
    rw [h1] at hWZW; have h00 := congrFun (congrFun hWZW 0) 0; simp [X] at h00
  exact ⟨X, 1, hX, PosDef.one, hne, hWZW, sdpNtScalingG_inv_mul_z_mul_inv_eq hX PosDef.one⟩

/-- Concrete `Fin 3` witness for `Matrix.insertIsolatedDiag`: inserting `d = 2 > 0` into `1` yields
a positive definite `3 × 3` matrix, whereas inserting `d = -1` destroys positive
semidefiniteness. -/
theorem exists_insertIsolatedDiag_witness_fin_three :
    ∃ (i : Fin 3) (Xbar : Matrix (Fin 2) (Fin 2) ℝ),
      (insertIsolatedDiag i Xbar 2).PosDef ∧ ¬ (insertIsolatedDiag i Xbar (-1)).PosSemidef := by
  refine ⟨1, 1, (posDef_insertIsolatedDiag_iff 1 1 2).mpr ⟨PosDef.one, by norm_num⟩, ?_⟩
  rw [posSemidef_insertIsolatedDiag_iff]; rintro ⟨_, hneg⟩; linarith

/-- Concrete `Fin 3` witness showing that symmetric permutation can strictly reduce matrix
bandwidth: an entry at `(0, 2)` gives bandwidth `2`, while swapping indices `1` and `2` reduces
bandwidth to `1`. -/
theorem exists_bandwidth_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)),
      A.IsSymm ∧ A.bandwidth = 2 ∧ (permuteMatrix σ A).bandwidth = 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hsymm : A.IsSymm := by
    ext i j; simp only [transpose_apply, A, Matrix.of_apply]; refine if_congr ?_ rfl rfl; tauto
  have hbwA : A.bandwidth = 2 := by
    refine le_antisymm ?_ ?_
    · refine bandwidth_le_iff.mpr fun i j hij ↦ ?_
      simp only [A, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Classical.not_not] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have h02 : A 0 2 ≠ 0 := by simp [A]
      exact bandwidth_le_iff.mp le_rfl 0 2 h02
  have hbwP : (permuteMatrix σ A).bandwidth = 1 := by
    refine le_antisymm ?_ ?_
    · refine bandwidth_le_iff.mpr fun i j hij ↦ ?_
      simp only [permuteMatrix_apply, A, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, Classical.not_not] at hij
      fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢
    · have h01 : permuteMatrix σ A 0 1 ≠ 0 := by
        have hσ0 : σ 0 = 0 := by decide
        have hσ1 : σ 1 = 2 := by decide
        simp [permuteMatrix_apply, hσ0, hσ1, A]
      exact bandwidth_le_iff.mp le_rfl 0 1 h01
  exact ⟨A, σ, hsymm, hbwA, hbwP⟩

end Matrix

namespace ProperCone

/-- Concrete `Fin 2` witness for `ProperCone.lpLogBarrier` and `ProperCone.lpDualLogBarrier`:
strict inequality at `x = fun _ ↦ 2`, `z = fun _ ↦ 1`, `ν = 1`, and attainment at
`1 • lpJordanInv z`. -/
theorem exists_lpLogBarrier_witness_fin_two :
    ∃ x z : Fin 2 → ℝ,
      (∀ i, 0 < x i) ∧ (∀ i, 0 < z i) ∧
      lpDualLogBarrier 1 z < z ⬝ᵥ x + lpLogBarrier 1 x ∧
      z ⬝ᵥ ((1 : ℝ) • lpJordanInv z) + lpLogBarrier 1 ((1 : ℝ) • lpJordanInv z) =
        lpDualLogBarrier 1 z := by
  refine ⟨fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ zero_lt_two, fun _ ↦ zero_lt_one, ?_,
    dotProduct_add_lpLogBarrier_smul_lpJordanInv (fun _ ↦ zero_lt_one) zero_lt_one⟩
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
  rw [lpDualLogBarrier_def, lpLogBarrier_def, dotProduct]
  simp only [Fin.sum_univ_two, Real.log_one]
  linarith

end ProperCone
