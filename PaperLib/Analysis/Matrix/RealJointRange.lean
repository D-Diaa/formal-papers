module

public import PaperLib.Analysis.Matrix.KyFan
public import PaperLib.LinearAlgebra.Matrix.StiefelKyFan
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRangeTwo
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Real and Complex Joint Numerical Ranges of Real Matrices

For real square matrices $S, T \in M_n(\mathbb{R})$ and rank $r \le n$, this module develops the
rank-$r$ real joint numerical range
$$W_r(S, T) = \bigl\{\bigl(\mathrm{tr}(U^{\top} S U),\, \mathrm{tr}(U^{\top} T U)\bigr)
  : U \in \mathbb{R}^{n \times r},\; U^{\top} U = I_r\bigr\}$$
and the complex joint numerical range
$$W_{\mathbb{C}}(S, T) = \bigl\{\bigl(\mathrm{Re}\langle u, S u\rangle,\,
  \mathrm{Re}\langle u, T u\rangle\bigr) : u \in \mathbb{C}^n,\; \|u\|_2 = 1\bigr\}.$$

## Main declarations

- `Matrix.realJointNumericalRange`, `Matrix.complexJointNumericalRange`, and their `_def` /
  `mem_*_iff`, nonemptiness, compactness, inclusion ($W_1 \subseteq W_{\mathbb{C}}$), and
  Toeplitz–Hausdorff convexity theorems.
- `Matrix.IsHermitian.isGreatest_linear_realJointNumericalRange`,
  `Matrix.IsHermitian.isLeast_linear_realJointNumericalRange`: Ky Fan support extrema.
- `Matrix.IsHermitian.convex_realJointNumericalRange_one`: 3D Brickman convexity (`r = 1`).
- `Matrix.IsHermitian.convex_realJointNumericalRange`: Au-Yeung–Tsing convexity (`r ≤ n`).
- `Matrix.realJointCenter`, `Matrix.realJointLinear`,
  `Matrix.realJointNumericalRange_fin_two_one_eq_image_sphere`,
  `Matrix.complexJointNumericalRange_fin_two_eq_image_closedBall`,
  `Matrix.convexHull_realJointNumericalRange_fin_two_one_eq_complex`,
  `Matrix.exists_isGLB_max_realJointNumericalRange_fin_two_one`: `Fin 2` circle/disk
  parameterizations, convex-hull identity, and minimax boundary attainment.
- `Matrix.realJointNumericalRange_fin_two_nonconvex_witness`: `Fin 2` non-convexity witness.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Real and Complex Joint Numerical Ranges -/

section DefsAndCompactness

/-- The rank-`r` real joint numerical range of two real `ι × ι` matrices `S` and `T`:
`{(tr(Uᵀ S U), tr(Uᵀ T U)) | U ∈ stiefelMatrixSet ι (Fin r)}`. -/
def realJointNumericalRange {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ) (r : ℕ) :
    Set (ℝ × ℝ) :=
  {y | ∃ U ∈ stiefelMatrixSet ι (Fin r), (Uᵀ * S * U).trace = y.1 ∧ (Uᵀ * T * U).trace = y.2}

/-- Definitional expansion of `Matrix.realJointNumericalRange`. -/
theorem realJointNumericalRange_def {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ) (r : ℕ) :
    realJointNumericalRange S T r =
      {y | ∃ U ∈ stiefelMatrixSet ι (Fin r),
        (Uᵀ * S * U).trace = y.1 ∧ (Uᵀ * T * U).trace = y.2} := by rfl

/-- Membership characterization for `Matrix.realJointNumericalRange`. -/
@[simp, grind =]
theorem mem_realJointNumericalRange_iff {ι : Type*} [Fintype ι] {S T : Matrix ι ι ℝ}
    {r : ℕ} {y : ℝ × ℝ} :
    y ∈ realJointNumericalRange S T r ↔
      ∃ U : Matrix ι (Fin r) ℝ,
        U.IsOrthonormalCols ∧ (Uᵀ * S * U).trace = y.1 ∧ (Uᵀ * T * U).trace = y.2 := by
  simp only [realJointNumericalRange_def, Set.mem_ofPred_eq, mem_stiefelMatrixSet_iff]

private lemma realJointNumericalRange_eq_image {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ)
    (r : ℕ) :
    realJointNumericalRange S T r =
      (fun U : Matrix ι (Fin r) ℝ ↦ ((Uᵀ * S * U).trace, (Uᵀ * T * U).trace)) ''
        stiefelMatrixSet ι (Fin r) := by ext y; simp [Prod.ext_iff]

/-- `Matrix.realJointNumericalRange S T r` is nonempty if and only if `r ≤ Fintype.card ι`. -/
theorem realJointNumericalRange_nonempty_iff {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ)
    (r : ℕ) : (realJointNumericalRange S T r).Nonempty ↔ r ≤ Fintype.card ι := by
  rw [realJointNumericalRange_eq_image, Set.image_nonempty, stiefelMatrixSet_nonempty_iff,
    Fintype.card_fin]

/-- `Matrix.realJointNumericalRange S T r` is compact. -/
theorem isCompact_realJointNumericalRange {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ)
    (r : ℕ) : IsCompact (realJointNumericalRange S T r) := by
  rw [realJointNumericalRange_eq_image]
  have hc (M : Matrix ι ι ℝ) : Continuous fun U : Matrix ι (Fin r) ℝ ↦ (Uᵀ * M * U).trace := by
    change Continuous fun U : Matrix ι (Fin r) ℝ ↦ ∑ j : Fin r, (Uᵀ * M * U) j j; fun_prop
  exact (isCompact_stiefelMatrixSet ι (Fin r)).image ((hc S).prodMk (hc T))

/-- `Matrix.realJointNumericalRange S T r` is closed. -/
theorem isClosed_realJointNumericalRange {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ)
    (r : ℕ) : IsClosed (realJointNumericalRange S T r) :=
  (isCompact_realJointNumericalRange S T r).isClosed

/-- `Matrix.realJointNumericalRange S T r` is bounded. -/
theorem isBounded_realJointNumericalRange {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℝ)
    (r : ℕ) : Bornology.IsBounded (realJointNumericalRange S T r) :=
  (isCompact_realJointNumericalRange S T r).isBounded

/-- The complex joint numerical range of two real `ι × ι` matrices `S` and `T`:
`{(Re ⟪u, S u⟫_ℂ, Re ⟪u, T u⟫_ℂ) | ‖u‖ = 1}` over `u : EuclideanSpace ℂ ι`. -/
def complexJointNumericalRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) : Set (ℝ × ℝ) :=
  {y | ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧
    (⟪u, (S.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re = y.1 ∧
    (⟪u, (T.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re = y.2}

/-- Definitional expansion of `Matrix.complexJointNumericalRange`. -/
theorem complexJointNumericalRange_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) :
    complexJointNumericalRange S T =
      {y | ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧
        (⟪u, (S.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re = y.1 ∧
        (⟪u, (T.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re = y.2} := by rfl

/-- Membership characterization for `Matrix.complexJointNumericalRange`. -/
@[simp, grind =]
theorem mem_complexJointNumericalRange_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} {y : ℝ × ℝ} :
    y ∈ complexJointNumericalRange S T ↔
      ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧
        (⟪u, (S.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re = y.1 ∧
        (⟪u, (T.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re = y.2 := by
  rw [complexJointNumericalRange_def, Set.mem_ofPred_eq]

private lemma inner_symmetrized_realMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : EuclideanSpace ℂ ι) :
    ⟪u, (((1 / 2 : ℝ) • (M + Mᵀ)).map Complex.ofRealHom).toEuclideanLin u⟫_ℂ =
      ((⟪u, (M.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re : ℂ) := by
  set M₀ : Matrix ι ι ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
  have hM₀H : (M₀.map Complex.ofRealHom).IsHermitian := by
    ext i j; simp [M₀, Complex.conj_ofReal, add_comm]
  have h1 : M₀.map Complex.ofRealHom =
      (1 / 2 : ℂ) • (M.map Complex.ofRealHom + (M.map Complex.ofRealHom)ᴴ) := by
    ext i j; simp [M₀, Complex.conj_ofReal]; ring
  have hadj : ⟪u, (M₀.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ =
      star ⟪u, (M₀.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ := by
    conv_lhs => rw [← hM₀H.eq]
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
      inner_conj_symm]
  exact Complex.ext (by rw [h1]; exact (re_inner_hermitianPart _ u).symm)
    (Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hadj.symm))

private lemma complexJointNumericalRange_eq_image_numericalRange {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S T : Matrix ι ι ℝ) :
    complexJointNumericalRange S T =
      (fun z : ℂ ↦ (z.re, z.im)) ''
        (((1 / 2 : ℝ) • (S + Sᵀ)).map Complex.ofRealHom +
          Complex.I • ((1 / 2 : ℝ) • (T + Tᵀ)).map Complex.ofRealHom).numericalRange := by
  let A : Matrix ι ι ℂ := ((1 / 2 : ℝ) • (S + Sᵀ)).map Complex.ofRealHom +
    Complex.I • ((1 / 2 : ℝ) • (T + Tᵀ)).map Complex.ofRealHom
  have hA (u : EuclideanSpace ℂ ι) : ⟪u, A.toEuclideanLin u⟫_ℂ =
      ((⟪u, (S.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re : ℂ) +
        Complex.I * ((⟪u, (T.map Complex.ofRealHom).toEuclideanLin u⟫_ℂ).re : ℂ) := by
    simp only [A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, inner_symmetrized_realMatrix_eq]
  ext y; simp only [mem_complexJointNumericalRange_iff, Set.mem_image, mem_numericalRange_iff]
  constructor
  · rintro ⟨u, hu, h1, h2⟩; exact ⟨_, ⟨u, hu, rfl⟩, by rw [hA, h1, h2]; ext <;> simp⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by rw [hA]; simp, by rw [hA]; simp⟩

private lemma matrix_transpose_mul_mul_entry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (u : κ → EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) (i j : κ) :
    ((Matrix.of fun a k ↦ u k a)ᵀ * M * (Matrix.of fun a k ↦ u k a)) i j =
      ⟪u i, M.toEuclideanLin (u j)⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
    toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma orthonormal_matrix_isOrthonormalCols {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (u : κ → EuclideanSpace ℝ ι) (hu : Orthonormal ℝ u) :
    (Matrix.of fun i j ↦ u j i).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext j₁ j₂
  simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    mul_comm] using (orthonormal_iff_ite.mp hu) j₁ j₂

private lemma mem_realJointNumericalRange_one_iff_euclidean {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S T : Matrix ι ι ℝ} {y : ℝ × ℝ} :
    y ∈ realJointNumericalRange S T 1 ↔ ∃ u : EuclideanSpace ℝ ι,
      ‖u‖ = 1 ∧ ⟪u, S.toEuclideanLin u⟫_ℝ = y.1 ∧ ⟪u, T.toEuclideanLin u⟫_ℝ = y.2 := by
  rw [mem_realJointNumericalRange_iff]
  have htr (u : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) : ((Matrix.of fun i (_ : Fin 1) ↦ u i)ᵀ *
      M * (Matrix.of fun i (_ : Fin 1) ↦ u i)).trace = ⟪u, M.toEuclideanLin u⟫_ℝ := by
    simpa [Matrix.trace, Matrix.diag_apply] using
      matrix_transpose_mul_mul_entry (fun _ : Fin 1 ↦ u) M 0 0
  refine ⟨fun ⟨U, hU, h1, h2⟩ ↦ ?_, fun ⟨u, hu, h1, h2⟩ ↦ ⟨Matrix.of fun i _ ↦ u i,
    orthonormal_matrix_isOrthonormalCols _
      ⟨fun _ ↦ hu, fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim⟩,
    (htr u S).trans h1, (htr u T).trans h2⟩⟩
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ U i 0
  have hsq : ‖u‖ ^ 2 = 1 := by
    have h00 : ∑ i : ι, U i 0 * U i 0 = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (isOrthonormalCols_iff.mp hU) 0) 0
    rw [EuclideanSpace.norm_sq_eq]; simpa [u, sq] using h00
  have hU_eq : (Matrix.of fun i (_ : Fin 1) ↦ u i) = U := by ext i j; fin_cases j; rfl
  exact ⟨u, by nlinarith [norm_nonneg u], (htr u S).symm.trans (hU_eq ▸ h1),
    (htr u T).symm.trans (hU_eq ▸ h2)⟩

/-- The rank-`1` real joint numerical range is contained in the complex joint numerical range. -/
theorem realJointNumericalRange_one_subset_complexJointNumericalRange {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S T : Matrix ι ι ℝ) :
    realJointNumericalRange S T 1 ⊆ complexJointNumericalRange S T := by
  rintro y hy; obtain ⟨u, hu, h1, h2⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp hy
  let uℂ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ (u i : ℂ)
  have huℂ : ‖uℂ‖ = 1 := by
    have hsq : ‖uℂ‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, uℂ]; congr 1; ext i; simp [Complex.norm_real]
    rw [hu, one_pow] at hsq; nlinarith [norm_nonneg uℂ]
  have hform (M : Matrix ι ι ℝ) :
      (⟪uℂ, (M.map Complex.ofRealHom).toEuclideanLin uℂ⟫_ℂ).re = ⟪u, M.toEuclideanLin u⟫_ℝ := by
    rw [show ⟪uℂ, (M.map Complex.ofRealHom).toEuclideanLin uℂ⟫_ℂ =
        ((⟪u, M.toEuclideanLin u⟫_ℝ : ℝ) : ℂ) by
      simp only [uℂ, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, Complex.conj_ofReal,
        mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, conj_trivial]
      push_cast; rfl, Complex.ofReal_re]
  exact mem_complexJointNumericalRange_iff.mpr ⟨uℂ, huℂ, (hform S).trans h1, (hform T).trans h2⟩

/-- `Matrix.complexJointNumericalRange S T` is nonempty if and only if `ι` is nonempty. -/
theorem complexJointNumericalRange_nonempty_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) : (complexJointNumericalRange S T).Nonempty ↔ Nonempty ι := by
  rw [complexJointNumericalRange_eq_image_numericalRange, Set.image_nonempty,
    numericalRange_nonempty_iff]

/-- On a nonempty index type `ι`, `Matrix.complexJointNumericalRange S T` is nonempty. -/
theorem complexJointNumericalRange_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S T : Matrix ι ι ℝ) : (complexJointNumericalRange S T).Nonempty :=
  (complexJointNumericalRange_nonempty_iff S T).mpr inferInstance

/-- `Matrix.complexJointNumericalRange S T` is compact. -/
theorem isCompact_complexJointNumericalRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) : IsCompact (complexJointNumericalRange S T) := by
  rw [complexJointNumericalRange_eq_image_numericalRange]
  exact (isCompact_numericalRange _).image (Complex.continuous_re.prodMk Complex.continuous_im)

/-- `Matrix.complexJointNumericalRange S T` is closed. -/
theorem isClosed_complexJointNumericalRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) : IsClosed (complexJointNumericalRange S T) :=
  (isCompact_complexJointNumericalRange S T).isClosed

/-- `Matrix.complexJointNumericalRange S T` is bounded. -/
theorem isBounded_complexJointNumericalRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) : Bornology.IsBounded (complexJointNumericalRange S T) :=
  (isCompact_complexJointNumericalRange S T).isBounded

/-- For every finite index type `ι` and every pair of real matrices `S, T : Matrix ι ι ℝ`,
`Matrix.complexJointNumericalRange S T` is convex over `ℝ`. -/
theorem convex_complexJointNumericalRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) : Convex ℝ (complexJointNumericalRange S T) := by
  rw [complexJointNumericalRange_eq_image_numericalRange]
  exact (convex_numericalRange _).linear_image
    ⟨⟨fun z ↦ (z.re, z.im), fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

end DefsAndCompactness

/-! ### 2. Outer-Normal Supporting Hyperplane and Ky Fan Boundary Formula -/

section KyFanSupport

private lemma linear_trace_transpose_mul {n r : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    a * (Uᵀ * S * U).trace + b * (Uᵀ * T * U).trace = (Uᵀ * (a • S + b • T) * U).trace := by
  rw [show Uᵀ * (a • S + b • T) * U = a • (Uᵀ * S * U) + b • (Uᵀ * T * U) by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]]
  simp [Matrix.trace_add, Matrix.trace_smul]

/-- **Ky Fan outer-normal supporting hyperplane (upper)**: for real symmetric `n × n` matrices
`S` and `T`, rank `r ≤ n`, and normal `(a, b) : ℝ × ℝ`, the linear functional
`(y.1, y.2) ↦ a * y.1 + b * y.2` attains its maximum on `realJointNumericalRange S T r` at the
sum of the `r` largest eigenvalues of `a • S + b • T`, realized by
`stiefelTopEigenvectors (a • S + b • T) _ r hr`. -/
theorem IsHermitian.isGreatest_linear_realJointNumericalRange {n r : ℕ}
    {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hr : r ≤ n) (a b : ℝ) :
    IsGreatest ((fun y : ℝ × ℝ ↦ a * y.1 + b * y.2) '' realJointNumericalRange S T r)
      (∑ j : Fin r,
        ((hS.smul (IsSelfAdjoint.all a)).add (hT.smul (IsSelfAdjoint.all b))).eigenvalues₀
          ((⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin n).cast (Fintype.card_fin n).symm)) := by
  let H := a • S + b • T
  have hH : H.IsHermitian := (hS.smul (IsSelfAdjoint.all a)).add (hT.smul (IsSelfAdjoint.all b))
  let U := stiefelTopEigenvectors H hH r hr
  refine ⟨⟨((Uᵀ * S * U).trace, (Uᵀ * T * U).trace), mem_realJointNumericalRange_iff.mpr
    ⟨U, isOrthonormalCols_stiefelTopEigenvectors H hH r hr, rfl, rfl⟩, by
      dsimp only; rw [linear_trace_transpose_mul]
      exact trace_transpose_mul_stiefelTopEigenvectors H hH r hr⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨V, hV, h1, h2⟩ := mem_realJointNumericalRange_iff.mp hy
  dsimp only; rw [← h1, ← h2, linear_trace_transpose_mul]
  exact trace_transpose_mul_le_sum_eigenvalues₀_of_le hH hV hr

/-- **Ky Fan outer-normal supporting hyperplane (lower)**: for real symmetric `n × n` matrices
`S` and `T`, rank `r ≤ n`, and normal `(a, b) : ℝ × ℝ`, the linear functional
`(y.1, y.2) ↦ a * y.1 + b * y.2` attains its minimum on `realJointNumericalRange S T r` at the
sum of the `r` smallest eigenvalues of `a • S + b • T`, realized by
`stiefelBottomEigenvectors (a • S + b • T) _ r hr`. -/
theorem IsHermitian.isLeast_linear_realJointNumericalRange {n r : ℕ}
    {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hr : r ≤ n) (a b : ℝ) :
    IsLeast ((fun y : ℝ × ℝ ↦ a * y.1 + b * y.2) '' realJointNumericalRange S T r)
      (∑ j : Fin r,
        smallestEigenvalue (a • S + b • T)
          ((hS.smul (IsSelfAdjoint.all a)).add (hT.smul (IsSelfAdjoint.all b)))
          ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  let H := a • S + b • T
  have hH : H.IsHermitian := (hS.smul (IsSelfAdjoint.all a)).add (hT.smul (IsSelfAdjoint.all b))
  let U := stiefelBottomEigenvectors H hH r hr
  refine ⟨⟨((Uᵀ * S * U).trace, (Uᵀ * T * U).trace), mem_realJointNumericalRange_iff.mpr
    ⟨U, isOrthonormalCols_stiefelBottomEigenvectors H hH r hr, rfl, rfl⟩, by
      dsimp only; rw [linear_trace_transpose_mul]
      exact trace_transpose_mul_stiefelBottomEigenvectors H hH r hr⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨V, hV, h1, h2⟩ := mem_realJointNumericalRange_iff.mp hy
  dsimp only; rw [← h1, ← h2, linear_trace_transpose_mul]
  exact sum_smallestEigenvalue_le_trace_transpose_mul hH hV hr

end KyFanSupport

/-! ### 3. Three-Dimensional Brickman Convexity (`r = 1`, `3 ≤ n`) -/

section BrickmanThreeDim

private def zeroQuadSet {n : ℕ} (μ : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∑ i : Fin n, μ i * x i ^ 2 = 0}

private lemma mem_zeroQuadSet_iff {n : ℕ} {μ : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroQuadSet μ ↔ (∑ i : Fin n, x i ^ 2 = 1) ∧ ∑ i : Fin n, μ i * x i ^ 2 = 0 := by
  have h := EuclideanSpace.norm_sq_eq x; simp only [Real.norm_eq_abs, sq_abs] at h
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h, h1, one_pow], h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [h1] at h; nlinarith [norm_nonneg x], h2⟩⟩

private lemma neg_mem_zeroQuadSet {n : ℕ} {μ : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ zeroQuadSet μ) : -x ∈ zeroQuadSet μ :=
  ⟨by simpa using hx.1, by simpa [neg_sq] using hx.2⟩

private lemma joinedIn_zeroQuadSet_neg {n : ℕ} {μ : Fin n → ℝ} {x z : EuclideanSpace ℝ (Fin n)}
    (h : JoinedIn (zeroQuadSet μ) x z) : JoinedIn (zeroQuadSet μ) (-x) (-z) :=
  (h.map (f := (-·)) continuous_neg.continuousOn).mono fun _ ⟨_, hv, he⟩ ↦
    he ▸ neg_mem_zeroQuadSet hv

private lemma zeroQuadSet_neg_mu {n : ℕ} (μ : Fin n → ℝ) : zeroQuadSet (-μ) = zeroQuadSet μ := by
  ext x; simp [zeroQuadSet, neg_mul]

private def sgnUnit (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

private lemma sgnUnit_sq (r : ℝ) : sgnUnit r ^ 2 = 1 := by dsimp [sgnUnit]; split_ifs <;> norm_num

private lemma mul_sgnUnit_nonneg (r : ℝ) : 0 ≤ r * sgnUnit r := by
  dsimp [sgnUnit]; split_ifs <;> nlinarith

private lemma sgnUnit_mul_abs (r : ℝ) : sgnUnit r * |r| = r := by
  dsimp [sgnUnit]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
    rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]]

private lemma joinedIn_zeroQuadSet_of_nonneg_mul {n : ℕ} {μ : Fin n → ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ zeroQuadSet μ) (hv : v ∈ zeroQuadSet μ)
    (huv : ∀ i, 0 ≤ u i * v i) : JoinedIn (zeroQuadSet μ) u v := by
  let σ : Fin n → ℝ := fun i ↦ if u i = 0 then sgnUnit (v i) else sgnUnit (u i)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ WithLp.toLp 2 fun i ↦ σ i * Real.sqrt ((1 - t) * u i ^ 2 + t * v i ^ 2)
  have hσ_sq (i) : σ i ^ 2 = 1 := by dsimp [σ]; split_ifs <;> exact sgnUnit_sq _
  have hγ0 : γ 0 = u := by
    ext i; dsimp [γ]; rw [sub_zero, one_mul, zero_mul, add_zero, Real.sqrt_sq_eq_abs]
    by_cases h0 : u i = 0 <;> simp [σ, h0, sgnUnit_mul_abs]
  have hγ1 : γ 1 = v := by
    ext i; dsimp [γ]; rw [sub_self, zero_mul, one_mul, zero_add, Real.sqrt_sq_eq_abs]
    by_cases h0 : u i = 0
    · simp [σ, h0, sgnUnit_mul_abs]
    · have hi := huv i; by_cases hu0 : 0 ≤ u i
      · have hv0 : 0 ≤ v i := by
          by_contra hlt; nlinarith [lt_of_le_of_ne hu0 (Ne.symm h0), not_le.mp hlt]
        simp [σ, sgnUnit, h0, hu0, abs_of_nonneg hv0]
      · have hv0 : v i ≤ 0 := by by_contra hgt; nlinarith [not_le.mp hu0, not_le.mp hgt]
        simp [σ, sgnUnit, h0, hu0, abs_of_nonpos hv0]
  have hγ_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : γ t ∈ zeroQuadSet μ := by
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsq (i : Fin n) : γ t i ^ 2 = (1 - t) * u i ^ 2 + t * v i ^ 2 := by
      dsimp [γ]; rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt (by positivity)]
    obtain ⟨hu1, hu2⟩ := mem_zeroQuadSet_iff.mp hu
    obtain ⟨hv1, hv2⟩ := mem_zeroQuadSet_iff.mp hv
    refine mem_zeroQuadSet_iff.mpr
      ⟨by simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hv1]; ring, ?_⟩
    simp_rw [hsq, mul_add, Finset.sum_add_distrib,
      show ∀ i, μ i * ((1 - t) * u i ^ 2) = (1 - t) * (μ i * u i ^ 2) from fun _ ↦ by ring,
      show ∀ i, μ i * (t * v i ^ 2) = t * (μ i * v i ^ 2) from fun _ ↦ by ring,
      ← Finset.mul_sum, hu2, hv2, mul_zero, add_zero]
  have hγ_cont : Continuous γ :=
    (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp <| continuous_pi fun i ↦
      continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))
  exact ⟨⟨⟨fun t ↦ γ t.1, hγ_cont.comp continuous_subtype_val⟩,
    by simp [hγ0], by simp [hγ1]⟩, fun t ↦ hγ_mem t.2.1 t.2.2⟩

private lemma fin_three_univ_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} :=
  (Finset.eq_univ_of_card {a, b, c} (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem
      (by simp [hbc]), Finset.card_singleton, Fintype.card_fin])).symm

private lemma fin_three_mem {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : Fin 3) : i = a ∨ i = b ∨ i = c := by
  simpa [Finset.mem_insert, Finset.mem_singleton] using
    (fin_three_univ_eq hab hac hbc ▸ Finset.mem_univ i : i ∈ ({a, b, c} : Finset (Fin 3)))

private lemma zeroQuadSet_fin_three_flip {μ : Fin 3 → ℝ} (j : Fin 3)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ zeroQuadSet μ) :
    (WithLp.toLp 2 fun i ↦ if i = j then -w i else w i) ∈ zeroQuadSet μ := by
  have hsq (i : Fin 3) : (if i = j then -w i else w i) ^ 2 = w i ^ 2 := by split_ifs <;> simp
  rw [mem_zeroQuadSet_iff] at hw ⊢
  exact ⟨(Finset.sum_congr rfl fun i _ ↦ by simp [hsq i]).trans hw.1,
    (Finset.sum_congr rfl fun i _ ↦ by simp [hsq i]).trans hw.2⟩

private lemma joinedIn_zeroQuadSet_flip {μ : Fin 3 → ℝ} {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hb : 0 < μ b) (hc : μ c < 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ zeroQuadSet μ) :
    JoinedIn (zeroQuadSet μ) w (WithLp.toLp 2 fun i ↦ if i = a then -w i else w i) := by
  have hd : 0 < μ b - μ c := by linarith
  let q₀ := Real.sqrt ((-μ c) / (μ b - μ c)); let q₁ := Real.sqrt (μ b / (μ b - μ c))
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦
    if i = a then 0 else if i = b then sgnUnit (w b) * q₀ else sgnUnit (w c) * q₁
  have hsum (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f a + f b + f c := by
    rw [fin_three_univ_eq hab hac hbc, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]
  have hq : q ∈ zeroQuadSet μ := by
    rw [mem_zeroQuadSet_iff, hsum, hsum, show q a = 0 by simp [q],
      show q b = sgnUnit (w b) * q₀ by simp [q, hab.symm],
      show q c = sgnUnit (w c) * q₁ by simp [q, hac.symm, hbc.symm],
      mul_pow, mul_pow, sgnUnit_sq, sgnUnit_sq, one_mul, one_mul,
      Real.sq_sqrt (div_nonneg (by linarith) hd.le), Real.sq_sqrt (div_nonneg hb.le hd.le)]
    exact ⟨by field_simp [hd.ne']; ring, by field_simp [hd.ne']; ring⟩
  have hmul (i : Fin 3) : 0 ≤ w i * q i := by
    dsimp [q]; split_ifs with h1 h2
    · simp
    · rw [h2, ← mul_assoc]; exact mul_nonneg (mul_sgnUnit_nonneg (w b)) (Real.sqrt_nonneg _)
    · rw [(or_iff_right h2).mp ((or_iff_right h1).mp (fin_three_mem hab hac hbc i)), ← mul_assoc]
      exact mul_nonneg (mul_sgnUnit_nonneg (w c)) (Real.sqrt_nonneg _)
  exact (joinedIn_zeroQuadSet_of_nonneg_mul hw hq hmul).trans
    (joinedIn_zeroQuadSet_of_nonneg_mul (zeroQuadSet_fin_three_flip a hw) hq fun i ↦ by
      by_cases hia : i = a <;> [simp [q, hia]; simpa [hia] using hmul i]).symm

private lemma joinedIn_zeroQuadSet_match_coord {μ : Fin 3 → ℝ} {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hb : 0 < μ b) (hc : μ c < 0)
    (x : EuclideanSpace ℝ (Fin 3)) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ zeroQuadSet μ) :
    ∃ w' ∈ zeroQuadSet μ,
      JoinedIn (zeroQuadSet μ) w w' ∧ 0 ≤ x a * w' a ∧ ∀ j, j ≠ a → w' j = w j := by
  by_cases hxa : 0 ≤ x a * w a
  · exact ⟨w, hw, JoinedIn.refl hw, hxa, fun _ _ ↦ rfl⟩
  · exact ⟨_, zeroQuadSet_fin_three_flip a hw, joinedIn_zeroQuadSet_flip hab hac hbc hb hc hw,
      by simpa using neg_nonneg.mpr (not_le.mp hxa).le, fun j hj ↦ by simp [hj]⟩

private lemma joinedIn_zeroQuadSet_two_pos {μ : Fin 3 → ℝ} {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : 0 < μ a) (hb : 0 < μ b) (hc : μ c < 0)
    {x z : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ zeroQuadSet μ) (hz : z ∈ zeroQuadSet μ) :
    JoinedIn (zeroQuadSet μ) x z ∨ JoinedIn (zeroQuadSet μ) x (-z) := by
  let z₀ := if 0 ≤ x c * z c then z else -z
  have hz₀ : z₀ ∈ zeroQuadSet μ := by
    dsimp [z₀]; split_ifs <;> [exact hz; exact neg_mem_zeroQuadSet hz]
  have hzc : 0 ≤ x c * z₀ c := by
    dsimp [z₀]; split_ifs with h <;> [exact h; simpa using neg_nonneg.mpr (not_le.mp h).le]
  obtain ⟨z₁, hz₁, hj01, _, hz₁eq⟩ := joinedIn_zeroQuadSet_match_coord hab hac hbc hb hc x hz₀
  obtain ⟨z₂, hz₂, hj12, _, hz₂eq⟩ :=
    joinedIn_zeroQuadSet_match_coord hab.symm hbc hac ha hc x hz₁
  have hmul (i : Fin 3) : 0 ≤ x i * z₂ i := by
    rcases fin_three_mem hab hac hbc i with hia | hib | hic
    · rwa [hia, hz₂eq a hab]
    · rwa [hib]
    · rwa [hic, hz₂eq c hbc.symm, hz₁eq c hac.symm]
  have hjx := (joinedIn_zeroQuadSet_of_nonneg_mul hx hz₂ hmul).trans (hj01.trans hj12).symm
  dsimp [z₀] at hjx; split_ifs at hjx <;> [exact .inl hjx; exact .inr hjx]

private lemma joinedIn_zeroQuadSet_fin_three (μ : Fin 3 → ℝ)
    {x z : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ zeroQuadSet μ) (hz : z ∈ zeroQuadSet μ) :
    JoinedIn (zeroQuadSet μ) x z ∨ JoinedIn (zeroQuadSet μ) x (-z) := by
  by_cases hzero : ∃ k : Fin 3, μ k = 0
  · obtain ⟨k, hk⟩ := hzero; let e := EuclideanSpace.single k (1 : ℝ)
    have he : e ∈ zeroQuadSet μ := by rw [mem_zeroQuadSet_iff]; simp [e, hk]
    have to_e {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ zeroQuadSet μ) :
        JoinedIn (zeroQuadSet μ) w e ∨ JoinedIn (zeroQuadSet μ) w (-e) := by
      by_cases hwk : 0 ≤ w k
      · exact .inl (joinedIn_zeroQuadSet_of_nonneg_mul hw he fun i ↦ by
          by_cases hi : i = k <;> simp [e, hi, hwk])
      · exact .inr (joinedIn_zeroQuadSet_of_nonneg_mul hw (neg_mem_zeroQuadSet he) fun i ↦ by
          by_cases hi : i = k <;> simp [e, hi, (not_le.mp hwk).le])
    rcases to_e hx with hx1 | hx2 <;> rcases to_e hz with hz1 | hz2
    · exact .inl (hx1.trans hz1.symm)
    · exact .inr (hx1.trans (JoinedIn.symm (by simpa using joinedIn_zeroQuadSet_neg hz2)))
    · exact .inr (hx2.trans (joinedIn_zeroQuadSet_neg hz1).symm)
    · exact .inl (hx2.trans hz2.symm)
  · push Not at hzero
    have no_all (ν : Fin 3 → ℝ) (hν : x ∈ zeroQuadSet ν) (hn0 : ∀ i, ν i ≠ 0)
        (hle : ∀ i, 0 ≤ ν i) : False := by
      obtain ⟨hx1, hx2⟩ := mem_zeroQuadSet_iff.mp hν
      have h_all (i : Fin 3) : ν i * x i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hle j) (sq_nonneg _)).mp hx2 i (Finset.mem_univ i)
      simp [fun i ↦ (mul_eq_zero.mp (h_all i)).resolve_left (hn0 i)] at hx1
    obtain ⟨ip, hip⟩ : ∃ i : Fin 3, 0 < μ i := by
      by_contra h; push Not at h
      exact no_all (-μ) (zeroQuadSet_neg_mu μ ▸ hx) (fun i ↦ neg_ne_zero.mpr (hzero i))
        (fun i ↦ neg_nonneg.mpr (h i))
    obtain ⟨im, him⟩ : ∃ i : Fin 3, μ i < 0 := by
      by_contra h; push Not at h; exact no_all μ hx hzero h
    have hipm : ip ≠ im := fun h ↦ by subst h; linarith
    obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({ip, im} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card by
        rw [Finset.card_pair hipm, Finset.card_univ, Fintype.card_fin]; norm_num)
    obtain ⟨hkip, hkim⟩ : k ≠ ip ∧ k ≠ im := by simpa using hk_not
    rcases lt_or_gt_of_ne (hzero k) with hk_lt | hk_gt
    · have h := joinedIn_zeroQuadSet_two_pos (μ := -μ) hkim.symm hipm.symm hkip
        (by simpa using him) (by simpa using hk_lt) (by simpa using hip)
        (zeroQuadSet_neg_mu μ ▸ hx) (zeroQuadSet_neg_mu μ ▸ hz)
      rwa [zeroQuadSet_neg_mu] at h
    · exact joinedIn_zeroQuadSet_two_pos hkip.symm hipm hkim hip hk_gt him hx hz

private lemma exists_mem_zeroQuadSet_convex_comb {μ : Fin 3 → ℝ}
    {x z : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ zeroQuadSet μ) (hz : z ∈ zeroQuadSet μ)
    (q : EuclideanSpace ℝ (Fin 3) → ℝ) (hq : Continuous q) (hq_neg : q (-z) = q z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ w ∈ zeroQuadSet μ, q w = a * q x + b * q z := by
  have go {wEnd : EuclideanSpace ℝ (Fin 3)} (hw : q wEnd = q z)
      (hp : JoinedIn (zeroQuadSet μ) x wEnd) : ∃ w ∈ zeroQuadSet μ, q w = a * q x + b * q z := by
    obtain ⟨γ⟩ := hp.joined_subtype
    let f : ℝ → ℝ := fun t ↦ q (γ.extend t : EuclideanSpace ℝ (Fin 3))
    have hmem : a * q x + b * q z ∈ Set.uIcc (f 0) (f 1) := by
      rw [show f 0 = q x by simp [f, γ.extend_zero], show f 1 = q z by simp [f, γ.extend_one, hw]]
      simpa only [smul_eq_mul] using
        convex_uIcc (q x) (q z) Set.left_mem_uIcc Set.right_mem_uIcc ha hb hab
    obtain ⟨t, ht, hft⟩ :=
      intermediate_value_uIcc (hq.comp γ.extend.continuous.subtype_val).continuousOn hmem
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨(γ ⟨t, ht'⟩ : EuclideanSpace ℝ (Fin 3)), (γ ⟨t, ht'⟩).2,
      by simpa [f, Path.extend_apply, ht'] using hft⟩
  exact (joinedIn_zeroQuadSet_fin_three μ hx hz).elim (go rfl) (go hq_neg)

private lemma convex_realJointNumericalRange_one_fin_three {S T : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.IsHermitian) (hT : T.IsHermitian) : Convex ℝ (realJointNumericalRange S T 1) := by
  rintro y₀ hy₀ y₁ hy₁ a b ha hb hab
  by_cases hy : y₀ = y₁
  · subst hy; rwa [show a • y₀ + b • y₀ = y₀ by rw [← add_smul, hab, one_smul]]
  · obtain ⟨u₀, hu₀, hu₀_S, hu₀_T⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp hy₀
    obtain ⟨u₁, hu₁, hu₁_S, hu₁_T⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp hy₁
    let α := -(y₁.2 - y₀.2); let β := y₁.1 - y₀.1; let c := α * y₀.1 + β * y₀.2
    have hdet : α ^ 2 + β ^ 2 ≠ 0 := fun h0 ↦ hy (Prod.ext
      (by nlinarith [sq_nonneg α, sq_nonneg β]) (by nlinarith [sq_nonneg α, sq_nonneg β]))
    have hc₁ : α * y₁.1 + β * y₁.2 = c := by dsimp only [α, β, c]; ring
    let S' : Matrix (Fin 3) (Fin 3) ℝ := α • S + β • T - c • 1
    let T' : Matrix (Fin 3) (Fin 3) ℝ := (-β) • S + α • T
    have hS' : S'.IsHermitian := ((hS.smul (IsSelfAdjoint.all α)).add
      (hT.smul (IsSelfAdjoint.all β))).sub (isHermitian_one.smul (IsSelfAdjoint.all c))
    have hS'_quad (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) : ⟪u, S'.toEuclideanLin u⟫_ℝ =
        α * ⟪u, S.toEuclideanLin u⟫_ℝ + β * ⟪u, T.toEuclideanLin u⟫_ℝ - c := by
      simp only [S', map_sub, map_add, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    have hT'_quad (u : EuclideanSpace ℝ (Fin 3)) : ⟪u, T'.toEuclideanLin u⟫_ℝ =
        (-β) * ⟪u, S.toEuclideanLin u⟫_ℝ + α * ⟪u, T.toEuclideanLin u⟫_ℝ := by
      simp only [T', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right]
    have hSym := isSymmetric_toEuclideanLin_iff.mpr hS'
    let bEig := hSym.eigenvectorBasis finrank_euclideanSpace_fin
    let μ := hSym.eigenvalues finrank_euclideanSpace_fin
    let x := bEig.repr u₀; let z := bEig.repr u₁
    have hS'_eig (w : EuclideanSpace ℝ (Fin 3)) :
        ⟪bEig.repr.symm w, S'.toEuclideanLin (bEig.repr.symm w)⟫_ℝ =
          ∑ i : Fin 3, μ i * w i ^ 2 := by
      rw [real_inner_comm]
      have h := hSym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace_fin
        (bEig.repr.symm w)
      simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at h; rw [h]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change μ i * (bEig.repr (bEig.repr.symm w)).ofLp i ^ 2 = _
        rw [bEig.repr.apply_symm_apply]
    have hx_mem : x ∈ zeroQuadSet μ := ⟨by dsimp [x]; rw [bEig.repr.norm_map, hu₀], by
      have h := hS'_eig x; simp only [x, LinearIsometryEquiv.symm_apply_apply] at h
      rw [← h, hS'_quad u₀ hu₀, hu₀_S, hu₀_T]; dsimp [c]; ring⟩
    have hz_mem : z ∈ zeroQuadSet μ := ⟨by dsimp [z]; rw [bEig.repr.norm_map, hu₁], by
      have h := hS'_eig z; simp only [z, LinearIsometryEquiv.symm_apply_apply] at h
      rw [← h, hS'_quad u₁ hu₁, hu₁_S, hu₁_T, hc₁, sub_self]⟩
    let q : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun w ↦ ⟪bEig.repr.symm w, T'.toEuclideanLin (bEig.repr.symm w)⟫_ℝ
    obtain ⟨w, hw_mem, hw_T'⟩ := exists_mem_zeroQuadSet_convex_comb hx_mem hz_mem q
      (bEig.repr.symm.continuous.inner
        (T'.toEuclideanLin.continuous_of_finiteDimensional.comp bEig.repr.symm.continuous))
      (by dsimp only [q]; rw [map_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg])
      ha hb hab
    let u := bEig.repr.symm w
    have hu : ‖u‖ = 1 := by dsimp [u]; rw [bEig.repr.symm.norm_map, hw_mem.1]
    have hu_S' : α * ⟪u, S.toEuclideanLin u⟫_ℝ + β * ⟪u, T.toEuclideanLin u⟫_ℝ = c := by
      have h0 : ⟪u, S'.toEuclideanLin u⟫_ℝ = 0 := (hS'_eig w).trans hw_mem.2
      rw [hS'_quad u hu] at h0; linarith
    have hu_T' : (-β) * ⟪u, S.toEuclideanLin u⟫_ℝ + α * ⟪u, T.toEuclideanLin u⟫_ℝ =
        (-β) * (a * y₀.1 + b * y₁.1) + α * (a * y₀.2 + b * y₁.2) := by
      rw [← hT'_quad u]; change q w = _
      rw [hw_T', show q x = (-β) * y₀.1 + α * y₀.2 by
          dsimp [q, x]; rw [bEig.repr.symm_apply_apply, hT'_quad, hu₀_S, hu₀_T],
        show q z = (-β) * y₁.1 + α * y₁.2 by
          dsimp [q, z]; rw [bEig.repr.symm_apply_apply, hT'_quad, hu₁_S, hu₁_T]]
      ring
    have hu_S2 : α * ⟪u, S.toEuclideanLin u⟫_ℝ + β * ⟪u, T.toEuclideanLin u⟫_ℝ =
        α * (a * y₀.1 + b * y₁.1) + β * (a * y₀.2 + b * y₁.2) := by
      dsimp only [c] at hu_S' hc₁
      linear_combination hu_S' - (α * y₀.1 + β * y₀.2) * hab - b * hc₁
    refine mem_realJointNumericalRange_one_iff_euclidean.mpr ⟨u, hu, ?_, ?_⟩ <;>
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        apply mul_left_cancel₀ hdet
        first | linear_combination α * hu_S2 - β * hu_T'
              | linear_combination β * hu_S2 + α * hu_T'

private lemma inner_transpose_mul_mul_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ κ) :
    ⟪v, (Wᵀ * A * W).toEuclideanLin v⟫_ℝ =
      ⟪W.toEuclideanLin v, A.toEuclideanLin (W.toEuclideanLin v)⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  change ⟪v, (toLpLin 2 2 (Wᴴ * (A * W))) v⟫_ℝ = _
  rw [toLpLin_mul_same, LinearMap.comp_apply, show toLpLin 2 2 Wᴴ =
      LinearMap.adjoint W.toEuclideanLin from toEuclideanLin_conjTranspose_eq_adjoint W,
    LinearMap.adjoint_inner_right, toLpLin_mul_same, LinearMap.comp_apply]

private lemma orthonormal_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {κ : Type*} (u : κ → W) (hu : Orthonormal ℝ u) :
    Orthonormal ℝ fun j ↦ (u j : E) :=
  ⟨fun j ↦ (Submodule.norm_coe (u j)).trans (hu.1 j),
    fun _ _ hj ↦ (Submodule.coe_inner W _ _).symm.trans (hu.2 hj)⟩

private lemma realJointNumericalRange_transpose_mul_subset {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (S T : Matrix ι ι ℝ) {W : Matrix ι κ ℝ}
    (hW : W.IsOrthonormalCols) (r : ℕ) :
    realJointNumericalRange (Wᵀ * S * W) (Wᵀ * T * W) r ⊆ realJointNumericalRange S T r := by
  classical
  rintro y hy; obtain ⟨U, hU, h1, h2⟩ := mem_realJointNumericalRange_iff.mp hy
  have hWU : (W * U).IsOrthonormalCols := by
    rw [isOrthonormalCols_iff] at hW hU ⊢; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᵀ W U, hW, Matrix.one_mul, hU]
  have htr (M : Matrix ι ι ℝ) :
      ((W * U)ᵀ * M * (W * U)).trace = (Uᵀ * (Wᵀ * M * W) * U).trace := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  exact mem_realJointNumericalRange_iff.mpr ⟨W * U, hWU, (htr S).trans h1, (htr T).trans h2⟩

/-- **Brickman's convexity theorem (`r = 1`, `n ≥ 3`)**: for real symmetric matrices `S` and `T`
on an index type `ι` with `3 ≤ Fintype.card ι`, the rank-`1` real joint numerical range
`Matrix.realJointNumericalRange S T 1` is convex over `ℝ`. -/
theorem IsHermitian.convex_realJointNumericalRange_one {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℝ} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hcard : 3 ≤ Fintype.card ι) : Convex ℝ (realJointNumericalRange S T 1) := by
  classical
  rintro y₀ hy₀ y₁ hy₁ a b ha hb hab
  obtain ⟨u₀, hu₀, hu₀_S, hu₀_T⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp hy₀
  obtain ⟨u₁, hu₁, hu₁_S, hu₁_T⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp hy₁
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {u₀, u₁}
  have hu₀K : u₀ ∈ K := Submodule.subset_span (by simp)
  have hu₁K : u₁ ∈ K := Submodule.subset_span (by simp)
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀
  by_cases hdim : Module.finrank ℝ K ≤ 1
  · have hspan : Submodule.span ℝ {u₀} = K := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀K)) (by
        have := finrank_span_singleton (K := ℝ) hu₀_ne
        have : 0 < Module.finrank ℝ K := Module.finrank_pos_iff.mpr
          ⟨⟨⟨u₀, hu₀K⟩, 0, fun h ↦ hu₀_ne (congrArg Subtype.val h)⟩⟩; omega)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hu₁K)
    have hc_sq : c ^ 2 = 1 := by
      have hn := congrArg norm hc
      rw [norm_smul, Real.norm_eq_abs, hu₀, hu₁, mul_one] at hn; rw [← sq_abs, hn, one_pow]
    have hform (M : Matrix ι ι ℝ) :
        ⟪u₁, M.toEuclideanLin u₁⟫_ℝ = ⟪u₀, M.toEuclideanLin u₀⟫_ℝ := by
      rw [← hc, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      linear_combination ⟪u₀, M.toEuclideanLin u₀⟫_ℝ * hc_sq
    rw [Prod.ext (hu₁_S.symm.trans ((hform S).trans hu₀_S))
      (hu₁_T.symm.trans ((hform T).trans hu₀_T)), ← add_smul, hab, one_smul]; exact hy₀
  · have hK_eq : Module.finrank ℝ K = 2 := by
      have hle : Module.finrank ℝ K ≤ 2 :=
        (finrank_span_le_card (R := ℝ) ({u₀, u₁} : Set (EuclideanSpace ℝ ι))).trans
          (by simpa using Finset.card_le_two)
      omega
    have : Nontrivial Kᗮ := Module.finrank_pos_iff (R := ℝ).mp (by
      have := Submodule.finrank_add_finrank_orthogonal K
      rw [finrank_euclideanSpace, hK_eq] at this; omega)
    obtain ⟨⟨w, hwK⟩, hw0⟩ := exists_ne (0 : Kᗮ)
    have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    let M : Submodule ℝ (EuclideanSpace ℝ ι) := K ⊔ Submodule.span ℝ {w}
    have hinf : K ⊓ Submodule.span ℝ {w} = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left K (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr hwK))).trans K.inf_orthogonal_eq_bot.le)
    have hM_fin : Module.finrank ℝ M = 3 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span ℝ {w})
      rwa [hinf, finrank_bot, add_zero, hK_eq, finrank_span_singleton (K := ℝ) hw_ne] at h
    let b : OrthonormalBasis (Fin 3) ℝ M := (stdOrthonormalBasis ℝ M).reindex (finCongr hM_fin)
    let W : Matrix ι (Fin 3) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ ι) i
    have hW : W.IsOrthonormalCols :=
      orthonormal_matrix_isOrthonormalCols _ (orthonormal_coe b b.orthonormal)
    have hW_apply (c : EuclideanSpace ℝ (Fin 3)) :
        W.toEuclideanLin c = (b.repr.symm c : EuclideanSpace ℝ ι) := by
      have hsymm : b.repr.symm c = ∑ j : Fin 3, c j • b j := by
        simpa [b.repr.apply_symm_apply] using (b.sum_repr (b.repr.symm c)).symm
      ext i; simp [W, toLpLin_apply, mulVec, dotProduct, hsymm, mul_comm]
    have lift_pt {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (huK : u ∈ K) {y : ℝ × ℝ}
        (hS_u : ⟪u, S.toEuclideanLin u⟫_ℝ = y.1) (hT_u : ⟪u, T.toEuclideanLin u⟫_ℝ = y.2) :
        y ∈ realJointNumericalRange (Wᵀ * S * W) (Wᵀ * T * W) 1 := by
      let v : EuclideanSpace ℝ (Fin 3) := b.repr ⟨u, Submodule.mem_sup_left huK⟩
      have hform (A : Matrix ι ι ℝ) :
          ⟪v, (Wᵀ * A * W).toEuclideanLin v⟫_ℝ = ⟪u, A.toEuclideanLin u⟫_ℝ := by
        rw [inner_transpose_mul_mul_toEuclideanLin W A v, hW_apply]; simp [v]
      exact mem_realJointNumericalRange_one_iff_euclidean.mpr
        ⟨v, by rw [b.repr.norm_map]; simpa using hu, (hform S).trans hS_u, (hform T).trans hT_u⟩
    exact realJointNumericalRange_transpose_mul_subset S T hW 1
      (convex_realJointNumericalRange_one_fin_three (hS.transpose_mul_mul W)
        (hT.transpose_mul_mul W) (lift_pt hu₀ hu₀K hu₀_S hu₀_T)
        (lift_pt hu₁ hu₁K hu₁_S hu₁_T) ha hb hab)

end BrickmanThreeDim

/-! ### 4. Au-Yeung–Tsing Convexity (`r ≤ n`, `3 ≤ n`) -/

section AuYeungTsing

private lemma inner_mul_transpose_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {U : Matrix ι (Fin r) ℝ} (hU : U.IsOrthonormalCols) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ ∧ ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  let y := Uᵀ.toEuclideanLin x; let w := U.toEuclideanLin y
  have hUU : (U * Uᵀ).toEuclideanLin x = w := by
    change (toLpLin 2 2 (U * Uᵀ)) x = w; rw [toLpLin_mul_same, LinearMap.comp_apply]
  have hxw : ⟪x, w⟫_ℝ = ‖y‖ ^ 2 := by
    change ⟪x, U.toEuclideanLin y⟫_ℝ = _
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq]
  have hww : ‖w‖ ^ 2 = ‖y‖ ^ 2 := by
    have h1 := inner_transpose_mul_mul_toEuclideanLin U 1 y
    simp only [Matrix.mul_one, isOrthonormalCols_iff.mp hU, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq] at h1
    exact h1.symm
  have hsub : 0 ≤ ‖x - w‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hxw, hww] at hsub; rw [hUU, hxw]; exact ⟨sq_nonneg _, by linarith⟩

private lemma exists_stiefel_of_orthonormal_plus_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n r l : ℕ} (v : Fin n → EuclideanSpace ℝ ι) (hv : Orthonormal ℝ v)
    (S T : Matrix ι ι ℝ) (J I₁ : Finset (Fin n)) (hdisj : Disjoint I₁ J)
    (hsum : l + I₁.card = r) (s : Fin l → EuclideanSpace ℝ ι) (hs : Orthonormal ℝ s)
    (hsJ : ∀ a, s a ∈ Submodule.span ℝ (v '' (J : Set (Fin n)))) :
    ∃ U ∈ stiefelMatrixSet ι (Fin r),
      (Uᵀ * S * U).trace = (∑ a : Fin l, ⟪s a, S.toEuclideanLin (s a)⟫_ℝ) +
        ∑ i ∈ I₁, ⟪v i, S.toEuclideanLin (v i)⟫_ℝ ∧
      (Uᵀ * T * U).trace = (∑ a : Fin l, ⟪s a, T.toEuclideanLin (s a)⟫_ℝ) +
        ∑ i ∈ I₁, ⟪v i, T.toEuclideanLin (v i)⟫_ℝ := by
  have horth (a : Fin l) {i : Fin n} (hi : i ∈ I₁) : ⟪s a, v i⟫_ℝ = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, conj_trivial, hx, mul_zero]) (hsJ a)
    rintro _ ⟨j, hj, rfl⟩; exact hv.2 fun hji ↦ Finset.disjoint_left.mp hdisj hi (hji ▸ hj)
  let eI : Fin I₁.card ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
  let eR : Fin l ⊕ Fin I₁.card ≃ Fin r := finSumFinEquiv.trans (finCongr hsum)
  let u : Fin r → EuclideanSpace ℝ ι := fun k ↦ Sum.elim s (fun b ↦ v (eI b)) (eR.symm k)
  have hu : Orthonormal ℝ u := ⟨fun k ↦ by
      dsimp only [u]; rcases eR.symm k with a | b <;> [exact hs.1 a; exact hv.1 (eI b)],
    fun j₁ j₂ hj ↦ by
      have hne : eR.symm j₁ ≠ eR.symm j₂ := fun h ↦ hj (eR.symm.injective h)
      dsimp only [u]; rcases h₁ : eR.symm j₁ with a₁ | b₁ <;> rcases h₂ : eR.symm j₂ with a₂ | b₂
      · exact hs.2 fun h ↦ hne (by rw [h₁, h₂, h])
      · exact horth a₁ (eI b₂).2
      · rw [real_inner_comm]; exact horth a₂ (eI b₁).2
      · exact hv.2 fun h ↦ hne (by rw [h₁, h₂, congrArg Sum.inr (eI.injective (Subtype.ext h))])⟩
  let U : Matrix ι (Fin r) ℝ := Matrix.of fun a j ↦ u j a
  have htr (M : Matrix ι ι ℝ) : (Uᵀ * M * U).trace =
      (∑ a : Fin l, ⟪s a, M.toEuclideanLin (s a)⟫_ℝ) +
        ∑ i ∈ I₁, ⟪v i, M.toEuclideanLin (v i)⟫_ℝ := by
    change ∑ j : Fin r, (Uᵀ * M * U) j j = _
    simp_rw [U, matrix_transpose_mul_mul_entry u M]; rw [← eR.sum_comp, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [u]) ?_
    simp_rw [show ∀ b, u (eR (.inr b)) = v (eI b) from fun b ↦ by simp [u]]
    rw [eI.sum_comp (fun x : I₁ ↦ ⟪v x.1, M.toEuclideanLin (v x.1)⟫_ℝ),
      Finset.sum_coe_sort I₁ fun i ↦ ⟪v i, M.toEuclideanLin (v i)⟫_ℝ]
  exact ⟨U, mem_stiefelMatrixSet_iff.mpr (orthonormal_matrix_isOrthonormalCols u hu),
    htr S, htr T⟩

private lemma auYeungTsing_reduce_ge_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (v : Fin n → EuclideanSpace ℝ ι) (S T : Matrix ι ι ℝ) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hk4 : 4 ≤ (Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1).card) :
    ∃ p' : Fin n → ℝ, (∀ i, 0 ≤ p' i ∧ p' i ≤ 1) ∧ ∑ i, p' i = ∑ i, p i ∧
      ∑ i, p' i * ⟪v i, S.toEuclideanLin (v i)⟫_ℝ = ∑ i, p i * ⟪v i, S.toEuclideanLin (v i)⟫_ℝ ∧
      ∑ i, p' i * ⟪v i, T.toEuclideanLin (v i)⟫_ℝ = ∑ i, p i * ⟪v i, T.toEuclideanLin (v i)⟫_ℝ ∧
      (Finset.univ.filter fun i ↦ 0 < p' i ∧ p' i < 1).card <
        (Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1).card := by
  let F := Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1
  obtain ⟨A, hAF, hA_card⟩ := Finset.exists_subset_card_eq hk4
  let L : (A → ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun δ ↦ (∑ a : A, δ a, ∑ a : A, δ a * ⟪v a.1, S.toEuclideanLin (v a.1)⟫_ℝ,
        ∑ a : A, δ a * ⟪v a.1, T.toEuclideanLin (v a.1)⟫_ℝ)
      map_add' := fun _ _ ↦ by ext <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ by ext <;> simp [Finset.mul_sum, smul_eq_mul, mul_assoc] }
  have : Nontrivial (LinearMap.ker L) := Module.finrank_pos_iff (R := ℝ).mp (by
    have := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ 3 := by
      simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le L.range
    have hdom : Module.finrank ℝ (A → ℝ) = 4 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hA_card]
    omega)
  obtain ⟨⟨δ, hδ_ker⟩, hδ_ne⟩ := exists_ne (0 : LinearMap.ker L)
  have hLδ : L δ = 0 := LinearMap.mem_ker.mp hδ_ker
  let Ane : Finset A := Finset.univ.filter fun a : A ↦ δ a ≠ 0
  have hAne : Ane.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hmt ↦ hδ_ne <| Subtype.ext <|
    funext fun a ↦ by_contra fun hnz ↦
      Finset.notMem_empty a (hmt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnz⟩)
  let step (a : A) : ℝ := if 0 < δ a then (1 - p a.1) / δ a else (-p a.1) / δ a
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image Ane step hAne
  have ht₀_pos : 0 < step a₀ := by
    have hpa := (Finset.mem_filter.mp (hAF a₀.2)).2
    have hne : δ a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
    dsimp only [step]; split_ifs with hgt
    exacts [div_pos (by linarith) hgt,
      div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp hgt) hne)]
  let t₀ := step a₀
  let p' : Fin n → ℝ := fun i ↦ if hi : i ∈ A then p i + t₀ * δ ⟨i, hi⟩ else p i
  have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i ↦ by
    dsimp only [p']; split_ifs with hi
    · have hpa := (Finset.mem_filter.mp (hAF hi)).2
      by_cases hδ0 : δ ⟨i, hi⟩ = 0
      · simp [hδ0, hpa.1.le, hpa.2.le]
      · have hle : t₀ ≤ step ⟨i, hi⟩ :=
          ha₀_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ0⟩)
        by_cases hgt : 0 < δ ⟨i, hi⟩
        · have := (le_div_iff₀ hgt).mp (by simpa [step, hgt] using hle)
          exact ⟨by nlinarith [ht₀_pos, hpa.1], by linarith⟩
        · have := (le_div_iff_of_neg (lt_of_le_of_ne (not_lt.mp hgt) hδ0)).mp
            (by simpa [step, hgt] using hle)
          exact ⟨by linarith, by nlinarith [ht₀_pos, hpa.2]⟩
    · exact hp i
  have hsum_p' (f : Fin n → ℝ) (hf : ∑ a : A, δ a * f a.1 = 0) :
      ∑ i, p' i * f i = ∑ i, p i * f i := by
    let g : Fin n → ℝ := fun i ↦ if hi : i ∈ A then t₀ * (δ ⟨i, hi⟩ * f i) else 0
    have hmain : ∑ i ∈ A, g i = 0 := by
      rw [← Finset.sum_coe_sort A g, show ∑ a : A, g a.1 = ∑ a : A, t₀ * (δ a * f a.1) from
        Finset.sum_congr rfl fun a _ ↦ by simp [g, a.2], ← Finset.mul_sum, hf, mul_zero]
    have hcompl : ∑ i ∈ Aᶜ, g i = 0 := Finset.sum_eq_zero fun i hi ↦
      dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hi)
    have hsplit (i) : p' i * f i = p i * f i + g i := by dsimp [p', g]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_add_sum_compl A g, hmain, hcompl,
      add_zero]
  have hF'F : (Finset.univ.filter fun i ↦ 0 < p' i ∧ p' i < 1) ⊆ F.erase a₀.1 := fun i hi ↦ by
    have hi_bnd := (Finset.mem_filter.mp hi).2; refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl; have hp'a0 : p' a₀.1 = p a₀.1 + step a₀ * δ a₀ := by simp [p', t₀, a₀.2]
      dsimp only [step] at hp'a0; split_ifs at hp'a0 with hgt
      · rw [div_mul_cancel₀ _ hgt.ne'] at hp'a0; linarith [hi_bnd.2]
      · rw [div_mul_cancel₀ _ (Finset.mem_filter.mp ha₀_mem).2] at hp'a0; linarith [hi_bnd.1]
    · by_cases hA : i ∈ A <;> [exact hAF hA; simpa [F, p', hA] using hi_bnd]
  exact ⟨p', hp', by simpa using hsum_p' (fun _ ↦ 1) (by simpa [L] using congrArg Prod.fst hLδ),
    hsum_p' _ (congrArg (fun q ↦ q.2.1) hLδ), hsum_p' _ (congrArg (fun q ↦ q.2.2) hLδ),
    (Finset.card_le_card hF'F).trans_lt (Finset.card_erase_lt_of_mem (hAF a₀.2))⟩

private lemma not_mem_frac_eq_zero_or_one {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {i : Fin n}
    (hi : i ∉ Finset.univ.filter fun j ↦ 0 < p j ∧ p j < 1) : p i = 0 ∨ p i = 1 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
  exact (hp i).1.eq_or_lt.elim (fun h ↦ .inl h.symm) fun h ↦ .inr (le_antisymm (hp i).2 (hi h))

private lemma auYeungTsing_reduce_two_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n r : ℕ} (hcard : 3 ≤ n) (v : Fin n → EuclideanSpace ℝ ι) (hv : Orthonormal ℝ v)
    {S T : Matrix ι ι ℝ} (hS : S.IsHermitian) (hT : T.IsHermitian)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hsum_r : ∑ i, p i = (r : ℝ))
    (hk23 : (Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1).card = 2 ∨
      (Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1).card = 3) :
    ∃ U ∈ stiefelMatrixSet ι (Fin r),
      (Uᵀ * S * U).trace = ∑ i, p i * ⟪v i, S.toEuclideanLin (v i)⟫_ℝ ∧
      (Uᵀ * T * U).trace = ∑ i, p i * ⟪v i, T.toEuclideanLin (v i)⟫_ℝ := by
  let F := Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1
  change F.card = 2 ∨ F.card = 3 at hk23
  obtain ⟨J, hFJ, hJ_card⟩ :=
    Finset.exists_superset_card_eq (by omega : F.card ≤ 3) (by simpa using hcard)
  let I₁ := Jᶜ.filter fun i ↦ p i = 1
  have hcompl_M (f : Fin n → ℝ) : ∑ i ∈ Jᶜ, p i * f i = ∑ i ∈ I₁, f i := by
    simp only [I₁, Finset.sum_filter]; exact Finset.sum_congr rfl fun i hi ↦ by
      rcases not_mem_frac_eq_zero_or_one hp fun hF ↦ (Finset.mem_compl.mp hi) (hFJ hF) with
        h | h <;> simp [h]
  have hJ_sum : ∑ i ∈ J, p i + (I₁.card : ℝ) = (r : ℝ) := by
    have h1 := hcompl_M (fun _ ↦ 1); simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← h1, Finset.sum_add_sum_compl J p, hsum_r]
  obtain ⟨i₀, hi₀F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hi₀ := (Finset.mem_filter.mp hi₀F).2
  have hJ_pos : 0 < ∑ i ∈ J, p i :=
    lt_of_lt_of_le hi₀.1 (Finset.single_le_sum (fun i _ ↦ (hp i).1) (hFJ hi₀F))
  have hJ_lt : ∑ i ∈ J, p i < 3 := by
    simpa [hJ_card] using Finset.sum_lt_sum (fun i _ ↦ (hp i).2) ⟨i₀, hFJ hi₀F, hi₀.2⟩
  let eJ : Fin 3 ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ_card])).symm
  let W : Matrix ι (Fin 3) ℝ := Matrix.of fun a j ↦ v (eJ j) a
  have hW : W.IsOrthonormalCols := orthonormal_matrix_isOrthonormalCols (fun j ↦ v (eJ j))
    ⟨fun j ↦ hv.1 (eJ j), fun _ _ hj ↦ hv.2 fun h ↦ hj (eJ.injective (Subtype.ext h))⟩
  have hW_inner (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) :
      ⟪W.toEuclideanLin c₁, W.toEuclideanLin c₂⟫_ℝ = ⟪c₁, c₂⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    change ⟪c₁, (toLpLin 2 2 Wᵀ ∘ₗ toLpLin 2 2 W) c₂⟫_ℝ = _
    rw [← toLpLin_mul_same, isOrthonormalCols_iff.mp hW, toLpLin_one, LinearMap.id_apply]
  have hW_ej (j : Fin 3) : W.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) = v (eJ j) := by
    ext a; simp [W, toLpLin_apply]
  have hW_span (c : EuclideanSpace ℝ (Fin 3)) :
      W.toEuclideanLin c ∈ Submodule.span ℝ (v '' (J : Set (Fin n))) := by
    rw [show W.toEuclideanLin c = ∑ j : Fin 3, c j • v (eJ j) by
      ext a; simp [W, toLpLin_apply, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ j).1, (eJ j).2, rfl⟩)
  have hJ_sum_fin : ∑ j : Fin 3, p (eJ j) = ∑ i ∈ J, p i := by
    rw [eJ.sum_comp (fun x : J ↦ p x.1), Finset.sum_coe_sort J p]
  have hy_mem (j : Fin 3) : (⟪v (eJ j), S.toEuclideanLin (v (eJ j))⟫_ℝ,
      ⟪v (eJ j), T.toEuclideanLin (v (eJ j))⟫_ℝ) ∈
        realJointNumericalRange (Wᵀ * S * W) (Wᵀ * T * W) 1 :=
    mem_realJointNumericalRange_one_iff_euclidean.mpr ⟨EuclideanSpace.single j (1 : ℝ), by simp,
      by rw [inner_transpose_mul_mul_toEuclideanLin, hW_ej],
      by rw [inner_transpose_mul_mul_toEuclideanLin, hW_ej]⟩
  have hdisj : Disjoint I₁ J :=
    Finset.disjoint_left.mpr fun _ hi ↦ Finset.mem_compl.mp (Finset.mem_filter.mp hi).1
  have hfin_split (M : Matrix ι ι ℝ) : ∑ i, p i * ⟪v i, M.toEuclideanLin (v i)⟫_ℝ =
      (∑ j : Fin 3, p (eJ j) * ⟪v (eJ j), M.toEuclideanLin (v (eJ j))⟫_ℝ) +
        ∑ i ∈ I₁, ⟪v i, M.toEuclideanLin (v i)⟫_ℝ := by
    rw [← Finset.sum_add_sum_compl J (fun i ↦ p i * ⟪v i, M.toEuclideanLin (v i)⟫_ℝ),
      eJ.sum_comp (fun x : J ↦ p x.1 * ⟪v x.1, M.toEuclideanLin (v x.1)⟫_ℝ),
      Finset.sum_coe_sort J (fun i ↦ p i * ⟪v i, M.toEuclideanLin (v i)⟫_ℝ), hcompl_M]
  have hm1 : I₁.card < r := by exact_mod_cast (by linarith : (I₁.card : ℝ) < r)
  have hm2 : r < I₁.card + 3 := by exact_mod_cast (by linarith : (r : ℝ) < I₁.card + 3)
  rcases (by omega : r - I₁.card = 1 ∨ r - I₁.card = 2) with hr1 | hr2
  · have hq_sum : ∑ j : Fin 3, p (eJ j) = 1 := by
      have : (r : ℝ) - I₁.card = 1 := by rw [show r = I₁.card + 1 by omega]; push_cast; ring
      linarith [hJ_sum, hJ_sum_fin]
    obtain ⟨c, hc, hcS, hcT⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp
      ((convex_realJointNumericalRange_one_fin_three (hS.transpose_mul_mul W)
        (hT.transpose_mul_mul W)).sum_mem (fun j _ ↦ (hp (eJ j)).1) hq_sum fun j _ ↦ hy_mem j)
    have hs_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ W.toEuclideanLin c) :=
      orthonormal_iff_ite.mpr fun a b ↦ by
        rw [Subsingleton.elim a b, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          hW_inner, real_inner_self_eq_norm_sq, hc, one_pow]
    obtain ⟨U, hU, hU_S, hU_T⟩ := exists_stiefel_of_orthonormal_plus_finset v hv S T J I₁
      hdisj (by omega : 1 + I₁.card = r) (fun _ ↦ W.toEuclideanLin c) hs_orth fun _ ↦ hW_span c
    rw [← inner_transpose_mul_mul_toEuclideanLin] at hU_S hU_T
    exact ⟨U, hU, by rw [hU_S, hcS, Prod.fst_sum, hfin_split]; simp [smul_eq_mul],
      by rw [hU_T, hcT, Prod.snd_sum, hfin_split]; simp [smul_eq_mul]⟩
  · have hq_sum : ∑ j : Fin 3, (1 - p (eJ j)) = 1 := by
      have : (r : ℝ) - I₁.card = 2 := by rw [show r = I₁.card + 2 by omega]; push_cast; ring
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, mul_one, hJ_sum_fin]; linarith [hJ_sum]
    obtain ⟨c₀, hc₀, hc₀S, hc₀T⟩ := mem_realJointNumericalRange_one_iff_euclidean.mp
      ((convex_realJointNumericalRange_one_fin_three (hS.transpose_mul_mul W)
        (hT.transpose_mul_mul W)).sum_mem (fun j _ ↦ sub_nonneg.mpr (hp (eJ j)).2) hq_sum
        fun j _ ↦ hy_mem j)
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {c₀}
    have hKp : Module.finrank ℝ Kᗮ = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal K
      rw [finrank_euclideanSpace_fin, finrank_span_singleton (K := ℝ)
        fun h ↦ by rw [h, norm_zero] at hc₀; exact zero_ne_one hc₀] at hsum; omega
    let b' : OrthonormalBasis (Fin 2) ℝ Kᗮ := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hKp)
    have hsb := orthonormal_coe b' b'.orthonormal
    let c : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      Fin.cases c₀ fun k ↦ (b' k : EuclideanSpace ℝ (Fin 3))
    have hc_orth : Orthonormal ℝ c := orthonormal_iff_ite.mpr fun j₁ j₂ ↦ by
      have hk (k : Fin 2) : ⟪c₀, (b' k : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton c₀)) (b' k).2
      rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨k₁, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨k₂, rfl⟩
      · simp [c, hc₀]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero k₂)]; exact hk k₂
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero k₁), real_inner_comm]
        exact hk k₁
      · simpa [c, Fin.succ_inj] using orthonormal_iff_ite.mp hsb k₁ k₂
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a j ↦ c j a
    have hQQ : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin 3) (Fin 3) ℝ rfl).mp
      (isOrthonormalCols_iff.mp (orthonormal_matrix_isOrthonormalCols c hc_orth))
    let s : Fin 2 → EuclideanSpace ℝ ι := fun k ↦ W.toEuclideanLin (b' k)
    have hs_orth : Orthonormal ℝ s := orthonormal_iff_ite.mpr fun k₁ k₂ ↦ by
      dsimp only [s]; rw [hW_inner]; exact orthonormal_iff_ite.mp hsb k₁ k₂
    have hM_sum (M : Matrix ι ι ℝ) (hcM : ⟪c₀, (Wᵀ * M * W).toEuclideanLin c₀⟫_ℝ =
        ∑ j : Fin 3, (1 - p (eJ j)) * ⟪v (eJ j), M.toEuclideanLin (v (eJ j))⟫_ℝ) :
        ∑ k : Fin 2, ⟪s k, M.toEuclideanLin (s k)⟫_ℝ =
          ∑ j : Fin 3, p (eJ j) * ⟪v (eJ j), M.toEuclideanLin (v (eJ j))⟫_ℝ := by
      have htr : ∑ j : Fin 3, ⟪c j, (Wᵀ * M * W).toEuclideanLin (c j)⟫_ℝ =
          ∑ j : Fin 3, ⟪v (eJ j), M.toEuclideanLin (v (eJ j))⟫_ℝ := by
        have hQ : ∑ j : Fin 3, ⟪c j, (Wᵀ * M * W).toEuclideanLin (c j)⟫_ℝ =
            (Qᵀ * (Wᵀ * M * W) * Q).trace := by
          change _ = ∑ j : Fin 3, (Qᵀ * (Wᵀ * M * W) * Q) j j
          simp_rw [Q, matrix_transpose_mul_mul_entry c (Wᵀ * M * W)]
        rw [hQ, Matrix.mul_assoc Qᵀ, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc, hQQ, Matrix.mul_one]; rw [← Matrix.mul_assoc Wᵀ M W]
        change ∑ j : Fin 3, (Wᵀ * M * W) j j = _
        simp_rw [W, matrix_transpose_mul_mul_entry (fun j ↦ v (eJ j)) M]
      rw [Fin.sum_univ_succ] at htr
      simp_rw [c, Fin.cases_zero, Fin.cases_succ, inner_transpose_mul_mul_toEuclideanLin] at htr
      rw [inner_transpose_mul_mul_toEuclideanLin] at hcM
      simp_rw [s]; simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib] at hcM; linarith
    obtain ⟨U, hU, hU_S, hU_T⟩ := exists_stiefel_of_orthonormal_plus_finset v hv S T J I₁
      hdisj (by omega : 2 + I₁.card = r) s hs_orth (fun k ↦ hW_span (b' k))
    exact ⟨U, hU,
      by rw [hU_S, hM_sum S (by rw [hc₀S, Prod.fst_sum]; simp [smul_eq_mul]), hfin_split],
      by rw [hU_T, hM_sum T (by rw [hc₀T, Prod.snd_sum]; simp [smul_eq_mul]), hfin_split]⟩

private lemma auYeungTsing_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n r : ℕ} (hcard : 3 ≤ n) (v : Fin n → EuclideanSpace ℝ ι) (hv : Orthonormal ℝ v)
    {S T : Matrix ι ι ℝ} (hS : S.IsHermitian) (hT : T.IsHermitian) :
    ∀ k (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → ∑ i, p i = (r : ℝ) →
      (Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1).card = k →
      ∃ U ∈ stiefelMatrixSet ι (Fin r),
        (Uᵀ * S * U).trace = ∑ i, p i * ⟪v i, S.toEuclideanLin (v i)⟫_ℝ ∧
        (Uᵀ * T * U).trace = ∑ i, p i * ⟪v i, T.toEuclideanLin (v i)⟫_ℝ := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro p hp hsum_r hcard_k
  by_cases hk0 : k = 0
  · subst hk0
    have hF : (Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1) = ∅ := Finset.card_eq_zero.mp hcard_k
    let I₁ := Finset.univ.filter fun i ↦ p i = 1
    have hsum_I₁ (f : Fin n → ℝ) : ∑ i ∈ I₁, f i = ∑ i, p i * f i := by
      simp only [I₁, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
        rcases not_mem_frac_eq_zero_or_one hp (hF ▸ Finset.notMem_empty i) with h | h <;> simp [h]
    have hI_nat : 0 + I₁.card = r := by
      rw [zero_add]; exact_mod_cast (by
        have h := hsum_I₁ (fun _ ↦ 1); simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
        linarith : (I₁.card : ℝ) = r)
    obtain ⟨U, hU, hS_tr, hT_tr⟩ := exists_stiefel_of_orthonormal_plus_finset v hv S T ∅ I₁
      (Finset.disjoint_empty_right I₁) hI_nat Fin.elim0 ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩
      (fun a ↦ a.elim0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hS_tr hT_tr
    exact ⟨U, hU, hS_tr.trans (hsum_I₁ _), hT_tr.trans (hsum_I₁ _)⟩
  · by_cases hk1 : k = 1
    · subst hk1; obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard_k
      let I₁ := (Finset.univ.erase i₀).filter fun i ↦ p i = 1
      have hrest : ∑ i ∈ Finset.univ.erase i₀, p i = (I₁.card : ℝ) := by
        simp only [I₁, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rcases not_mem_frac_eq_zero_or_one hp fun hiF ↦ (Finset.mem_erase.mp hi).1
            (by rw [← Finset.mem_singleton, ← hi₀]; exact hiF) with h | h <;> simp [h]
      have hpi₀ := (Finset.mem_filter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).2
      have hsum_split : p i₀ + I₁.card = (r : ℝ) := by
        rw [← hrest, Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)]; exact hsum_r
      have h1 : I₁.card < r := by exact_mod_cast (by linarith [hpi₀.1] : (I₁.card : ℝ) < r)
      have h2 : r < I₁.card + 1 := by
        exact_mod_cast (by linarith [hpi₀.2] : (r : ℝ) < I₁.card + 1)
      omega
    · by_cases hk4 : 4 ≤ k
      · obtain ⟨p', hp', hsum', hS', hT', hk'⟩ :=
          auYeungTsing_reduce_ge_four v S T hp (hcard_k ▸ hk4)
        obtain ⟨U, hU, hUS, hUT⟩ := ih _ (hcard_k ▸ hk') p' hp' (hsum'.trans hsum_r) rfl
        exact ⟨U, hU, hUS.trans hS', hUT.trans hT'⟩
      · exact auYeungTsing_reduce_two_three hcard v hv hS hT hp hsum_r (by omega)

/-- **Au-Yeung–Tsing convexity theorem (`3 ≤ n`)**: for real symmetric matrices `S` and `T` on an
index type `ι` with `3 ≤ Fintype.card ι` and any rank `r : ℕ`, the rank-`r` real joint numerical
range `Matrix.realJointNumericalRange S T r` is convex over `ℝ`. -/
theorem IsHermitian.convex_realJointNumericalRange {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℝ} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hcard : 3 ≤ Fintype.card ι) (r : ℕ) :
    Convex ℝ (realJointNumericalRange S T r) := by
  classical
  rintro y₀ hy₀ y₁ hy₁ a b ha hb hab
  obtain ⟨U₀, hU₀, h0S, h0T⟩ := mem_realJointNumericalRange_iff.mp hy₀
  obtain ⟨U₁, hU₁, h1S, h1T⟩ := mem_realJointNumericalRange_iff.mp hy₁
  let P : Matrix ι ι ℝ := a • (U₀ * U₀ᵀ) + b • (U₁ * U₁ᵀ)
  have hP : P.IsHermitian := by ext i j; simp [P, Matrix.mul_apply, mul_comm]
  have hSym := isSymmetric_toEuclideanLin_iff.mpr hP
  let bEig := hSym.eigenvectorBasis finrank_euclideanSpace
  let p₀ : Fin (Fintype.card ι) → ℝ := fun i ↦ hSym.eigenvalues finrank_euclideanSpace i
  have hp₀ : ∀ i, 0 ≤ p₀ i ∧ p₀ i ≤ 1 := fun i ↦ by
    have hval : p₀ i = ⟪bEig i, P.toEuclideanLin (bEig i)⟫_ℝ := by
      rw [hSym.apply_eigenvectorBasis finrank_euclideanSpace i, inner_smul_right,
        real_inner_self_eq_norm_sq, bEig.orthonormal.1 i, one_pow, mul_one]; rfl
    have hb0 := inner_mul_transpose_bounds hU₀ (bEig i)
    have hb1 := inner_mul_transpose_bounds hU₁ (bEig i)
    rw [bEig.orthonormal.1 i, one_pow] at hb0 hb1
    simp only [P, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right] at hval
    rw [hval]; exact ⟨by nlinarith [hb0.1, hb1.1], by nlinarith [hb0.2, hb1.2, hab]⟩
  let V : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun x i ↦ (bEig i) x
  have hVV : V * Vᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq ι (Fin (Fintype.card ι)) ℝ (Fintype.card_fin _).symm).mpr
      (isOrthonormalCols_iff.mp (orthonormal_matrix_isOrthonormalCols bEig bEig.orthonormal))
  have hVPV : Vᵀ * P * V = diagonal p₀ := by
    ext i j; dsimp only [V]
    rw [matrix_transpose_mul_mul_entry bEig P,
      hSym.apply_eigenvectorBasis finrank_euclideanSpace j, inner_smul_right, diagonal_apply,
      show ⟪bEig i, hSym.eigenvectorBasis finrank_euclideanSpace j⟫_ℝ = ⟪bEig i, bEig j⟫_ℝ from
        rfl, orthonormal_iff_ite.mp bEig.orthonormal i j]
    split_ifs with hij <;> simp [hij, p₀]
  have hPM (M : Matrix ι ι ℝ) :
      (P * M).trace = ∑ i, p₀ i * ⟪bEig i, M.toEuclideanLin (bEig i)⟫_ℝ := by
    have hV_eq : V * Vᵀ * P * (V * Vᵀ) * M = V * ((Vᵀ * P * V) * (Vᵀ * M)) := by
      simp only [Matrix.mul_assoc]
    calc (P * M).trace = ((V * Vᵀ) * P * (V * Vᵀ) * M).trace := by
          rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = (diagonal p₀ * (Vᵀ * M * V)).trace := by
          rw [hV_eq, hVPV, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i, p₀ i * ⟪bEig i, M.toEuclideanLin (bEig i)⟫_ℝ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun i _ ↦
            congrArg (p₀ i * ·) (matrix_transpose_mul_mul_entry bEig M i i)
  have hU_tr (U : Matrix ι (Fin r) ℝ) (M : Matrix ι ι ℝ) :
      ((U * Uᵀ) * M).trace = (Uᵀ * M * U).trace := by
    rw [Matrix.mul_assoc U Uᵀ M]; exact Matrix.trace_mul_comm _ _
  have hP_tr : P.trace = (r : ℝ) := by
    have h0 : (U₀ * U₀ᵀ).trace = (r : ℝ) := by
      simpa [Matrix.mul_one, isOrthonormalCols_iff.mp hU₀, Matrix.trace_one] using hU_tr U₀ 1
    have h1 : (U₁ * U₁ᵀ).trace = (r : ℝ) := by
      simpa [Matrix.mul_one, isOrthonormalCols_iff.mp hU₁, Matrix.trace_one] using hU_tr U₁ 1
    simp only [P, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h0, h1]
    linear_combination (r : ℝ) * hab
  have hsum_r : ∑ i, p₀ i = (r : ℝ) := by
    have h1 := hPM 1; rw [Matrix.mul_one, hP_tr] at h1
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1.symm
    rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      bEig.orthonormal.1 i, one_pow, mul_one]
  obtain ⟨U, hU, hUS, hUT⟩ :=
    auYeungTsing_step hcard bEig bEig.orthonormal hS hT _ p₀ hp₀ hsum_r rfl
  have hP_eval (M : Matrix ι ι ℝ) :
      (P * M).trace = a * (U₀ᵀ * M * U₀).trace + b * (U₁ᵀ * M * U₁).trace := by
    simp only [P, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hU_tr U₀ M, hU_tr U₁ M]
  exact mem_realJointNumericalRange_iff.mpr ⟨U, mem_stiefelMatrixSet_iff.mp hU,
    hUS.trans ((hPM S).symm.trans (by rw [hP_eval S, h0S, h1S]; simp [smul_eq_mul])),
    hUT.trans ((hPM T).symm.trans (by rw [hP_eval T, h0T, h1T]; simp [smul_eq_mul]))⟩

end AuYeungTsing

/-! ### 5. Two-Dimensional Characterization and Minimax Boundary Reduction -/

section FinTwoMinimax

/-- The center `(tr S / 2, tr T / 2)` of the `2 × 2` real and complex joint numerical ranges. -/
def realJointCenter (S T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ := (S.trace / 2, T.trace / 2)

/-- Definitional expansion of `Matrix.realJointCenter`. -/
theorem realJointCenter_def (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    realJointCenter S T = (S.trace / 2, T.trace / 2) := by rfl

/-- The `ℝ`-linear map `ℝ² →ₗ[ℝ] ℝ²` mapping Bloch circle/disk coordinates to the affine
real/complex joint numerical range of `S, T : Matrix (Fin 2) (Fin 2) ℝ`. -/
def realJointLinear (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ where
  toFun v :=
    (((S 0 0 - S 1 1) / 2) * v 0 + ((S 0 1 + S 1 0) / 2) * v 1,
      ((T 0 0 - T 1 1) / 2) * v 0 + ((T 0 1 + T 1 0) / 2) * v 1)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

/-- Definitional expansion of `Matrix.realJointLinear`. -/
theorem realJointLinear_def (S T : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    realJointLinear S T v =
      (((S 0 0 - S 1 1) / 2) * v 0 + ((S 0 1 + S 1 0) / 2) * v 1,
        ((T 0 0 - T 1 1) / 2) * v 0 + ((T 0 1 + T 1 0) / 2) * v 1) := by rfl

/-- Evaluation formula for `Matrix.realJointLinear`. -/
@[simp, grind =]
theorem realJointLinear_apply (S T : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    realJointLinear S T v =
      (((S 0 0 - S 1 1) / 2) * v 0 + ((S 0 1 + S 1 0) / 2) * v 1,
        ((T 0 0 - T 1 1) / 2) * v 0 + ((T 0 1 + T 1 0) / 2) * v 1) := by rfl

private lemma fin_two_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq p; rw [Fin.sum_univ_two] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma fin_two_sphere_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact ⟨fun _ ↦ by nlinarith [fin_two_norm_sq p],
    fun _ ↦ by nlinarith [fin_two_norm_sq p, norm_nonneg p]⟩

private lemma fin_two_closedBall_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun _ ↦ by nlinarith [fin_two_norm_sq p, norm_nonneg p],
    fun _ ↦ by nlinarith [fin_two_norm_sq p, norm_nonneg p]⟩

private lemma inner_fin_two_eq_center_add_linear (S T : Matrix (Fin 2) (Fin 2) ℝ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (⟪u, S.toEuclideanLin u⟫_ℝ, ⟪u, T.toEuclideanLin u⟫_ℝ) =
      realJointCenter S T + realJointLinear S T !₂[u 0 ^ 2 - u 1 ^ 2, 2 * u 0 * u 1] := by
  have hu_sq := (fin_two_sphere_iff u).mp (by simpa [dist_zero_right] using hu)
  have hquad (M : Matrix (Fin 2) (Fin 2) ℝ) : ⟪u, M.toEuclideanLin u⟫_ℝ = M.trace / 2 +
      (((M 0 0 - M 1 1) / 2) * (u 0 ^ 2 - u 1 ^ 2) +
        ((M 0 1 + M 1 0) / 2) * (2 * u 0 * u 1)) := by
    rw [PiLp.inner_apply, toLpLin_apply]; simp only [RCLike.inner_apply, conj_trivial, mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply]
    linear_combination ((M 0 0 + M 1 1) / 2) * hu_sq
  ext <;> simpa [realJointCenter, realJointLinear_apply] using hquad _

/-- **Two-dimensional Brickman circle parameterization**: for `S, T : Matrix (Fin 2) (Fin 2) ℝ`,
the rank-`1` real joint numerical range equals the affine image of the unit circle `S¹ ⊂ ℝ²` under
`v ↦ realJointCenter S T + realJointLinear S T v`. -/
theorem realJointNumericalRange_fin_two_one_eq_image_sphere (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    realJointNumericalRange S T 1 =
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ realJointCenter S T + realJointLinear S T v) ''
        Metric.sphere 0 1 := by
  ext y; rw [mem_realJointNumericalRange_one_iff_euclidean, Set.mem_image]; constructor
  · rintro ⟨u, hu, hS_u, hT_u⟩
    have hu_sq := (fin_two_sphere_iff u).mp (by simpa [dist_zero_right] using hu)
    exact ⟨!₂[u 0 ^ 2 - u 1 ^ 2, 2 * u 0 * u 1], (fin_two_sphere_iff _).mpr (by
      change (u 0 ^ 2 - u 1 ^ 2) ^ 2 + (2 * u 0 * u 1) ^ 2 = 1
      linear_combination (u 0 ^ 2 + u 1 ^ 2 + 1) * hu_sq),
      (inner_fin_two_eq_center_add_linear S T hu).symm.trans (Prod.ext hS_u hT_u)⟩
  · rintro ⟨v, hv, hy⟩; have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := (fin_two_sphere_iff v).mp hv
    have hp : 0 ≤ (1 + v 0) / 2 := by nlinarith [sq_nonneg (v 1)]
    have hm : 0 ≤ (1 - v 0) / 2 := by nlinarith [sq_nonneg (v 1)]
    let r₀ := Real.sqrt ((1 + v 0) / 2); let r₁ := Real.sqrt ((1 - v 0) / 2)
    have hr₀ : r₀ ^ 2 = (1 + v 0) / 2 := Real.sq_sqrt hp
    have hr₁ : r₁ ^ 2 = (1 - v 0) / 2 := Real.sq_sqrt hm
    let u : EuclideanSpace ℝ (Fin 2) := !₂[r₀, sgnUnit (v 1) * r₁]
    have hu : ‖u‖ = 1 := (dist_zero_right u).symm.trans (Metric.mem_sphere.mp
      ((fin_two_sphere_iff u).mpr <| by
        change r₀ ^ 2 + (sgnUnit (v 1) * r₁) ^ 2 = 1
        rw [mul_pow, sgnUnit_sq, one_mul, hr₀, hr₁]; ring))
    have hvec : (!₂[u 0 ^ 2 - u 1 ^ 2, 2 * u 0 * u 1] : EuclideanSpace ℝ (Fin 2)) = v := by
      ext i; fin_cases i
      · change r₀ ^ 2 - (sgnUnit (v 1) * r₁) ^ 2 = v 0
        rw [mul_pow, sgnUnit_sq, one_mul, hr₀, hr₁]; ring
      · have habs : 2 * r₀ * r₁ = |v 1| := by
          rw [← Real.sqrt_sq_eq_abs (v 1), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * r₀ * r₁)]
          congr 1; rw [mul_pow, mul_pow, hr₀, hr₁]; linarith
        calc 2 * u 0 * u 1 = sgnUnit (v 1) * (2 * r₀ * r₁) := by dsimp [u]; ring
          _ = v 1 := by rw [habs, sgnUnit_mul_abs]
    have heq := (inner_fin_two_eq_center_add_linear S T hu).trans (by rw [hvec, hy])
    exact ⟨u, hu, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- **Two-dimensional complex disk parameterization**: for `S, T : Matrix (Fin 2) (Fin 2) ℝ`,
the complex joint numerical range equals the affine image of the closed unit disk
`closedBall 0 1 ⊆ ℝ²` under `v ↦ realJointCenter S T + realJointLinear S T v`. -/
theorem complexJointNumericalRange_fin_two_eq_image_closedBall (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    complexJointNumericalRange S T =
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ realJointCenter S T + realJointLinear S T v) ''
        Metric.closedBall 0 1 := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (S + Sᵀ)
  let T₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (T + Tᵀ)
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    S₀.map Complex.ofRealHom + Complex.I • T₀.map Complex.ofRealHom
  have hmap (r : EuclideanSpace ℝ (Fin 3)) :
      ((A.trace / 2 + blochLinear A r).re, (A.trace / 2 + blochLinear A r).im) =
        realJointCenter S T + realJointLinear S T !₂[r 0, r 1] := by
    rw [blochLinear_apply]; ext <;>
      simp [A, S₀, T₀, Matrix.trace, realJointCenter, realJointLinear_apply] <;> ring
  rw [complexJointNumericalRange_eq_image_numericalRange]
  change (fun z : ℂ ↦ (z.re, z.im)) '' A.numericalRange = _
  rw [numericalRange_eq_image_blochLinear_sphere A, ← Set.image_comp]
  ext y; simp only [Set.mem_image, Function.comp_apply, Metric.mem_sphere, dist_zero_right,
    fin_two_closedBall_iff]; constructor
  · rintro ⟨r, hr, hy⟩; have h := EuclideanSpace.norm_sq_eq r
    rw [hr, one_pow, Fin.sum_univ_three] at h; simp only [Real.norm_eq_abs, sq_abs] at h
    exact ⟨!₂[r 0, r 1], by change r 0 ^ 2 + r 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (r 2)],
      (hmap r).symm.trans hy⟩
  · rintro ⟨v, hv, hy⟩
    let r : EuclideanSpace ℝ (Fin 3) := !₂[v 0, v 1, Real.sqrt (1 - v 0 ^ 2 - v 1 ^ 2)]
    have hr : ‖r‖ = 1 := by
      have hsq : ‖r‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖Real.sqrt (1 - v 0 ^ 2 - v 1 ^ 2)‖ ^ 2 = 1
        simp only [Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by linarith : 0 ≤ 1 - v 0 ^ 2 - v 1 ^ 2)]; ring
      nlinarith [norm_nonneg r]
    exact ⟨r, hr, (hmap r).trans <| by
      rw [show (!₂[r 0, r 1] : EuclideanSpace ℝ (Fin 2)) = v by ext i; fin_cases i <;> rfl]
      exact hy⟩

/-- **Two-dimensional Brickman hull identity**: the convex hull of `realJointNumericalRange S T 1`
equals `complexJointNumericalRange S T` for all `S, T : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem convexHull_realJointNumericalRange_fin_two_one_eq_complex
    (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    convexHull ℝ (realJointNumericalRange S T 1) = complexJointNumericalRange S T := by
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ × ℝ :=
    (realJointLinear S T).toAffineMap + AffineMap.const ℝ _ (realJointCenter S T)
  have hf_eq (v) : f v = realJointCenter S T + realJointLinear S T v := by simp [f, add_comm]
  rw [realJointNumericalRange_fin_two_one_eq_image_sphere,
    complexJointNumericalRange_fin_two_eq_image_closedBall]; simp_rw [← hf_eq]
  rw [← AffineMap.image_convexHull,
    _root_.convexHull_sphere_eq_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1]

private lemma exists_ne_zero_nonpos_realJointLinear (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ d : EuclideanSpace ℝ (Fin 2),
      d ≠ 0 ∧ (realJointLinear S T d).1 ≤ 0 ∧ (realJointLinear S T d).2 ≤ 0 := by
  let A := realJointLinear S T
  by_cases hsur : LinearMap.range A = ⊤
  · obtain ⟨d, hd⟩ := LinearMap.mem_range.mp
      (hsur.symm ▸ Submodule.mem_top : ((-1, -1) : ℝ × ℝ) ∈ LinearMap.range A)
    exact ⟨d, fun h0 ↦ by
      rw [h0, map_zero] at hd; exact absurd (congrArg Prod.fst hd) (by norm_num),
      by rw [hd]; norm_num, by rw [hd]; norm_num⟩
  · have hlt : Module.finrank ℝ (LinearMap.range A) < 2 := by
      have hle := Submodule.finrank_le (LinearMap.range A)
      rw [Module.finrank_prod, Module.finrank_self] at hle
      exact lt_of_le_of_ne hle fun heq ↦ hsur (Submodule.eq_top_of_finrank_eq
        (by rw [heq, Module.finrank_prod, Module.finrank_self]))
    have : Nontrivial (LinearMap.ker A) := Module.finrank_pos_iff (R := ℝ).mp (by
      have := LinearMap.finrank_range_add_finrank_ker A
      rw [finrank_euclideanSpace_fin] at this; omega)
    obtain ⟨⟨d, hd⟩, hd0⟩ := exists_ne (0 : LinearMap.ker A)
    have hAd : A d = 0 := LinearMap.mem_ker.mp hd
    exact ⟨d, fun h ↦ hd0 (Subtype.ext h), (congrArg Prod.fst hAd).le, (congrArg Prod.snd hAd).le⟩

/-- **Minimax boundary attainment in dimension `2`**: for `2 × 2` real matrices `S` and `T`, the
coordinate-maximum objective `(y.1, y.2) ↦ max y.1 y.2` attains the same global minimum on
`realJointNumericalRange S T 1` and on its convex hull
`convexHull ℝ (realJointNumericalRange S T 1)` at some boundary point
`ystar ∈ realJointNumericalRange S T 1`. -/
theorem exists_isGLB_max_realJointNumericalRange_fin_two_one
    (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ ystar ∈ realJointNumericalRange S T 1,
      IsGLB ((fun y : ℝ × ℝ ↦ max y.1 y.2) '' realJointNumericalRange S T 1)
        (max ystar.1 ystar.2) ∧
      IsGLB ((fun y : ℝ × ℝ ↦ max y.1 y.2) '' convexHull ℝ (realJointNumericalRange S T 1))
        (max ystar.1 ystar.2) := by
  have hK_eq := convexHull_realJointNumericalRange_fin_two_one_eq_complex S T
  obtain ⟨y₀, hy₀K, hy₀_min⟩ := (hK_eq ▸ isCompact_complexJointNumericalRange S T).exists_isMinOn
    (hK_eq ▸ complexJointNumericalRange_nonempty S T)
    (continuous_fst.max continuous_snd).continuousOn
  have hy₀C := hK_eq ▸ hy₀K
  rw [complexJointNumericalRange_fin_two_eq_image_closedBall] at hy₀C
  obtain ⟨v₀, hv₀, rfl⟩ := hy₀C; rw [Metric.mem_closedBall, dist_zero_right] at hv₀
  obtain ⟨vstar, hvstar_sph, hvstar_le⟩ :
      ∃ vstar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        max (realJointCenter S T + realJointLinear S T vstar).1
            (realJointCenter S T + realJointLinear S T vstar).2 ≤
          max (realJointCenter S T + realJointLinear S T v₀).1
            (realJointCenter S T + realJointLinear S T v₀).2 := by
    rcases hv₀.eq_or_lt with h1 | hlt
    · exact ⟨v₀, by simpa [Metric.mem_sphere, dist_zero_right] using h1, le_rfl⟩
    · obtain ⟨d, hd, hd1, hd2⟩ := exists_ne_zero_nonpos_realJointLinear S T
      let tmax : ℝ := (1 + ‖v₀‖) / ‖d‖
      have hφ1 : 1 ≤ ‖v₀ + tmax • d‖ := by
        have htri := norm_sub_le (v₀ + tmax • d) v₀
        have hnt : ‖tmax • d‖ = 1 + ‖v₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (norm_pos_iff.mpr hd).ne']
        simp only [add_sub_cancel_left] at htri; linarith
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc (by positivity : 0 ≤ tmax)
        (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
        ⟨by simpa using hlt.le, hφ1⟩
      refine ⟨v₀ + t • d, by simpa [Metric.mem_sphere, dist_zero_right] using hφt, ?_⟩
      refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
      · simp only [Prod.fst_add, map_add, map_smul, Prod.smul_fst, smul_eq_mul]
        nlinarith [ht.1, hd1]
      · simp only [Prod.snd_add, map_add, map_smul, Prod.smul_snd, smul_eq_mul]
        nlinarith [ht.1, hd2]
  let ystar := realJointCenter S T + realJointLinear S T vstar
  have hystar_W1 : ystar ∈ realJointNumericalRange S T 1 :=
    (realJointNumericalRange_fin_two_one_eq_image_sphere S T).symm ▸ ⟨vstar, hvstar_sph, rfl⟩
  have hystar_min_K : ∀ y ∈ convexHull ℝ (realJointNumericalRange S T 1),
      max ystar.1 ystar.2 ≤ max y.1 y.2 := fun y hy ↦ le_trans hvstar_le (hy₀_min hy)
  exact ⟨ystar, hystar_W1,
    IsLeast.isGLB ⟨⟨ystar, hystar_W1, rfl⟩,
      fun _ ⟨y, hy, h⟩ ↦ h ▸ hystar_min_K y (subset_convexHull ℝ _ hy)⟩,
    IsLeast.isGLB ⟨⟨ystar, subset_convexHull ℝ _ hystar_W1, rfl⟩,
      fun _ ⟨y, hy, h⟩ ↦ h ▸ hystar_min_K y hy⟩⟩

end FinTwoMinimax

/-! ### 6. Two-Dimensional Circle Non-Convexity Witness -/

section FinTwoWitness

/-- **Circle non-convexity witness in dimension `2`**: for the real symmetric matrices
`S = Matrix.of ![![1, 0], ![0, -1]]` and `T = Matrix.of ![![0, 1], ![1, 0]]`,
`realJointNumericalRange S T 1` is the unit circle `{y | y.1 ^ 2 + y.2 ^ 2 = 1}` (hence not
convex), whereas `complexJointNumericalRange S T` is the closed unit disk
`{y | y.1 ^ 2 + y.2 ^ 2 ≤ 1}` (convex). -/
theorem realJointNumericalRange_fin_two_nonconvex_witness :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℝ, S.IsHermitian ∧ T.IsHermitian ∧
      realJointNumericalRange S T 1 = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 = 1} ∧
      complexJointNumericalRange S T = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ 1} ∧
      ¬ Convex ℝ (realJointNumericalRange S T 1) ∧
      Convex ℝ (complexJointNumericalRange S T) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have haff (v : EuclideanSpace ℝ (Fin 2)) :
      realJointCenter S T + realJointLinear S T v = (v 0, v 1) := by
    ext <;> simp [realJointCenter, Matrix.trace, realJointLinear_apply, S, T]
  have hW1 : realJointNumericalRange S T 1 = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 = 1} := by
    rw [realJointNumericalRange_fin_two_one_eq_image_sphere]; ext y
    simp only [Set.mem_image, haff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, hy⟩ ↦ hy ▸ (fin_two_sphere_iff v).mp hv,
      fun hy ↦ ⟨!₂[y.1, y.2], (fin_two_sphere_iff _).mpr hy, rfl⟩⟩
  have hWC : complexJointNumericalRange S T = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ 1} := by
    rw [complexJointNumericalRange_fin_two_eq_image_closedBall]; ext y
    simp only [Set.mem_image, haff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, hy⟩ ↦ hy ▸ (fin_two_closedBall_iff v).mp hv,
      fun hy ↦ ⟨!₂[y.1, y.2], (fin_two_closedBall_iff _).mpr hy, rfl⟩⟩
  have hnc : ¬ Convex ℝ (realJointNumericalRange S T 1) := fun hcv ↦ by
    rw [hW1] at hcv
    have hmid := hcv (show ((1 : ℝ), (0 : ℝ)) ∈ {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 = 1} by norm_num)
      (show ((-1 : ℝ), (0 : ℝ)) ∈ {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 = 1} by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hmid
  exact ⟨S, T, by ext i j; fin_cases i <;> fin_cases j <;> simp [S],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [T],
    hW1, hWC, hnc, convex_complexJointNumericalRange S T⟩

end FinTwoWitness

end Matrix

