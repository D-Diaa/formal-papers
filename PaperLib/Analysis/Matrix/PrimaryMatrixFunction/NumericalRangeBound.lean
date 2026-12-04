module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.PrimaryMatrixFunction.Frechet
public import PaperLib.Analysis.Matrix.SpectralSet

import PaperLib.Analysis.CrouzeixPalencia.SpectralSet
import PaperLib.Analysis.CrouzeixTheorem.CrouzeixConjecture
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal

/-!
# Frobenius-Norm Numerical Range Bounds for Primary Matrix Function Derivatives

For complex matrices $A_1 \in M_m(\mathbb{C})$, $A_2 \in M_n(\mathbb{C})$, and
$B \in M_{m \times n}(\mathbb{C})$, this module establishes Frobenius-norm perturbation and
Fréchet derivative bounds in terms of the numerical ranges $W(A_1)$, $W(A_2)$ and the supremum of
$|f'|$ (Crouzeix–Kressner, 2025; Beckermann–Cortinovis–Kressner–Schweitzer, 2021):

1. **Frobenius Hilbert-space multiplication operators**: `PaperLib.Matrix.frobeniusLeftMulCLM` and
   `PaperLib.Matrix.frobeniusRightMulCLM` on `EuclideanSpace ℂ (m × n)`, their numerical-range
   inclusions (`PaperLib.Matrix.frobeniusLeftMulCLM_numericalRange_subset`,
   `PaperLib.Matrix.frobeniusRightMulCLM_numericalRange_subset`), and preservation of normality
   (`PaperLib.Matrix.isStarNormal_frobeniusLeftMulCLM`,
   `PaperLib.Matrix.isStarNormal_frobeniusRightMulCLM`).
2. **Convex divided-difference derivative bound**: `PaperLib.Matrix.norm_dslope_le_supDistOn_deriv`,
   bounding `‖dslope f z₁ z₂‖` on a compact convex subset `K ⊆ U` by
   `Polynomial.supDistOn K (deriv f) 0`.
3. **Block upper-triangular and Fréchet derivative Frobenius bounds**:
   `PaperLib.Matrix.frobeniusNorm_fromBlocks_primaryFun_le_crouzeixPalencia` and
   `PaperLib.Matrix.frobeniusNorm_primaryFunDeriv_le_crouzeixPalencia` with constant
   $(1 + \sqrt{2})^2$, together with the sharp constant-$1$ bounds
   `PaperLib.Matrix.frobeniusNorm_fromBlocks_primaryFun_le_of_isStarNormal` and
   `PaperLib.Matrix.frobeniusNorm_primaryFunDeriv_le_of_isStarNormal` for normal matrices.

## Main declarations

* `PaperLib.Matrix.frobeniusLeftMulCLM`, `PaperLib.Matrix.frobeniusLeftMulCLM_apply`,
  `PaperLib.Matrix.frobeniusRightMulCLM`, `PaperLib.Matrix.frobeniusRightMulCLM_apply`.
* `PaperLib.Matrix.frobeniusLeftMulCLM_numericalRange_subset`,
  `PaperLib.Matrix.frobeniusRightMulCLM_numericalRange_subset`,
  `PaperLib.Matrix.isStarNormal_frobeniusLeftMulCLM`,
  `PaperLib.Matrix.isStarNormal_frobeniusRightMulCLM`.
* `PaperLib.Matrix.norm_dslope_le_supDistOn_deriv`.
* `PaperLib.Matrix.frobeniusNorm_fromBlocks_primaryFun_le_crouzeixPalencia`,
  `PaperLib.Matrix.frobeniusNorm_fromBlocks_primaryFun_le_of_isStarNormal`,
  `PaperLib.Matrix.frobeniusNorm_primaryFunDeriv_le_crouzeixPalencia`,
  `PaperLib.Matrix.frobeniusNorm_primaryFunDeriv_le_of_isStarNormal`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set Topology TauCeti.Contour
open scoped InnerProductSpace Interval Matrix Real

namespace PaperLib.Matrix

/-! ## Frobenius Hilbert-space left and right multiplication operators -/

section FrobeniusMulAlg

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Left matrix multiplication by `A : Matrix m m ℂ` acting on the Frobenius Hilbert space
`EuclideanSpace ℂ (m × n)`. -/
def frobeniusLeftMulCLM (A : Matrix m m ℂ) :
    EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (fun p : m × n ↦ ∑ k, A p.1 k * X.ofLp (k, p.2))
      map_add' := fun X Y ↦ by ext ⟨i, j⟩; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext ⟨i, j⟩
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }

/-- Coordinate evaluation of `PaperLib.Matrix.frobeniusLeftMulCLM`. -/
@[simp, grind =]
theorem frobeniusLeftMulCLM_apply (A : Matrix m m ℂ) (X : EuclideanSpace ℂ (m × n)) (p : m × n) :
    (frobeniusLeftMulCLM (n := n) A X).ofLp p = ∑ k, A p.1 k * X.ofLp (k, p.2) := by
  rw [frobeniusLeftMulCLM]; rfl

/-- Right matrix multiplication by `B : Matrix n n ℂ` acting on the Frobenius Hilbert space
`EuclideanSpace ℂ (m × n)`. -/
def frobeniusRightMulCLM (B : Matrix n n ℂ) :
    EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (fun p : m × n ↦ ∑ k, X.ofLp (p.1, k) * B k p.2)
      map_add' := fun X Y ↦ by ext ⟨i, j⟩; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext ⟨i, j⟩
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }

/-- Coordinate evaluation of `PaperLib.Matrix.frobeniusRightMulCLM`. -/
@[simp, grind =]
theorem frobeniusRightMulCLM_apply (B : Matrix n n ℂ) (X : EuclideanSpace ℂ (m × n)) (p : m × n) :
    (frobeniusRightMulCLM (m := m) B X).ofLp p = ∑ k, X.ofLp (p.1, k) * B k p.2 := by
  rw [frobeniusRightMulCLM]; rfl

private theorem frobeniusLeftMulCLM_mul (A₁ A₂ : Matrix m m ℂ) :
    frobeniusLeftMulCLM (n := n) (A₁ * A₂) =
      frobeniusLeftMulCLM (n := n) A₁ * frobeniusLeftMulCLM (n := n) A₂ := by
  ext X ⟨i, j⟩
  simp only [mul_apply_eq_comp, frobeniusLeftMulCLM_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private theorem frobeniusRightMulCLM_mul (B₁ B₂ : Matrix n n ℂ) :
    frobeniusRightMulCLM (m := m) (B₁ * B₂) =
      frobeniusRightMulCLM (m := m) B₂ * frobeniusRightMulCLM (m := m) B₁ := by
  ext X ⟨i, j⟩
  simp only [mul_apply_eq_comp, frobeniusRightMulCLM_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private theorem commute_frobeniusLeftMulCLM_frobeniusRightMulCLM
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Commute (frobeniusLeftMulCLM (n := n) A) (frobeniusRightMulCLM (m := m) B) := by
  ext X ⟨i, j⟩
  simp only [mul_apply_eq_comp, frobeniusLeftMulCLM_apply, frobeniusRightMulCLM_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private theorem adjoint_frobeniusLeftMulCLM (A : Matrix m m ℂ) :
    (frobeniusLeftMulCLM (n := n) A).adjoint = frobeniusLeftMulCLM (n := n) Aᴴ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro X Y
  simp only [PiLp.inner_apply, frobeniusLeftMulCLM_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    map_sum, map_mul, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
    RCLike.star_def, starRingEnd_self_apply]
  have hswap_inner : ∀ i : m,
      (∑ x : n, ∑ y : m, Y.ofLp (i, x) * (A y i * starRingEnd ℂ (X.ofLp (y, x)))) =
        ∑ y : m, ∑ x : n, Y.ofLp (i, x) * (A y i * starRingEnd ℂ (X.ofLp (y, x))) :=
    fun _ ↦ Finset.sum_comm
  have hswap_outer :
      (∑ i : m, ∑ y : m, ∑ x : n, Y.ofLp (i, x) * (A y i * starRingEnd ℂ (X.ofLp (y, x)))) =
        ∑ y : m, ∑ i : m, ∑ x : n, Y.ofLp (i, x) * (A y i * starRingEnd ℂ (X.ofLp (y, x))) :=
    Finset.sum_comm
  have hswap_inner2 : ∀ y : m,
      (∑ i : m, ∑ x : n, Y.ofLp (i, x) * (A y i * starRingEnd ℂ (X.ofLp (y, x)))) =
        ∑ x : n, ∑ i : m, Y.ofLp (i, x) * (A y i * starRingEnd ℂ (X.ofLp (y, x))) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap_inner]; rw [hswap_outer]; simp_rw [hswap_inner2]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

private theorem adjoint_frobeniusRightMulCLM (B : Matrix n n ℂ) :
    (frobeniusRightMulCLM (m := m) B).adjoint = frobeniusRightMulCLM (m := m) Bᴴ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro X Y
  simp only [PiLp.inner_apply, frobeniusRightMulCLM_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, map_sum, map_mul, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum, RCLike.star_def, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Left matrix multiplication on `EuclideanSpace ℂ (m × n)` preserves normality. -/
theorem isStarNormal_frobeniusLeftMulCLM (A : Matrix m m ℂ) [IsStarNormal A] :
    IsStarNormal (frobeniusLeftMulCLM (n := n) A) := by
  rw [isStarNormal_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_frobeniusLeftMulCLM]
  have hcomm : Aᴴ * A = A * Aᴴ := by simpa [star_eq_conjTranspose] using star_comm_self' A
  rw [Commute, SemiconjBy, ← frobeniusLeftMulCLM_mul, ← frobeniusLeftMulCLM_mul, hcomm]

/-- Right matrix multiplication on `EuclideanSpace ℂ (m × n)` preserves normality. -/
theorem isStarNormal_frobeniusRightMulCLM (B : Matrix n n ℂ) [IsStarNormal B] :
    IsStarNormal (frobeniusRightMulCLM (m := m) B) := by
  rw [isStarNormal_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_frobeniusRightMulCLM]
  have hcomm : Bᴴ * B = B * Bᴴ := by simpa [star_eq_conjTranspose] using star_comm_self' B
  rw [Commute, SemiconjBy, ← frobeniusRightMulCLM_mul, ← frobeniusRightMulCLM_mul, hcomm]

end FrobeniusMulAlg

section FrobeniusMulNumericalRange

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem inner_frobeniusLeftMulCLM_eq_sum_col (A : Matrix m m ℂ)
    (X : EuclideanSpace ℂ (m × n)) :
    ⟪X, frobeniusLeftMulCLM (n := n) A X⟫_ℂ =
      ∑ j : n, ⟪WithLp.toLp 2 (fun i : m ↦ X.ofLp (i, j)),
        A.toEuclideanLin (WithLp.toLp 2 (fun i : m ↦ X.ofLp (i, j)))⟫_ℂ := by
  simp only [PiLp.inner_apply, frobeniusLeftMulCLM_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    toLpLin_apply, mulVec, dotProduct]
  rw [Finset.sum_comm]

private theorem inner_transpose_mem_numericalRange (B : Matrix n n ℂ)
    {y : EuclideanSpace ℂ n} (hy : ‖y‖ = 1) :
    ⟪y, Bᵀ.toEuclideanLin y⟫_ℂ ∈ B.numericalRange := by
  let yc : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j : n ↦ star (y.ofLp j))
  have hyc : ‖yc‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hy_sq := EuclideanSpace.norm_sq_eq y
    rw [hy, one_pow] at hy_sq
    simpa [yc, EuclideanSpace.norm_sq_eq] using hy_sq.symm
  rw [Matrix.mem_numericalRange_iff]
  refine ⟨yc, hyc, ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct, yc,
    Matrix.transpose_apply, Finset.sum_mul, RCLike.star_def, starRingEnd_self_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq m] in
private theorem inner_frobeniusRightMulCLM_eq_sum_row (B : Matrix n n ℂ)
    (X : EuclideanSpace ℂ (m × n)) :
    ⟪X, frobeniusRightMulCLM (m := m) B X⟫_ℂ =
      ∑ i : m, ⟪WithLp.toLp 2 (fun j : n ↦ X.ofLp (i, j)),
        Bᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ X.ofLp (i, j)))⟫_ℂ := by
  simp only [PiLp.inner_apply, frobeniusRightMulCLM_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, toLpLin_apply, mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem weighted_quad_eq_norm_sq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (z₀ : ℂ) :
    ⟪v, M.toEuclideanLin v⟫_ℂ =
      ‖v‖ ^ 2 • (if _hv : v = 0 then z₀ else
        ⟪(‖v‖ : ℂ)⁻¹ • v, M.toEuclideanLin ((‖v‖ : ℂ)⁻¹ • v)⟫_ℂ) := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [dite_eq_right fun h ↦ absurd h hv]
    have hnorm : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      Complex.real_smul]
    push_cast
    field_simp [hnorm]

private theorem norm_inv_norm_smul {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

omit [DecidableEq n] in
/-- The numerical range of left matrix multiplication on `EuclideanSpace ℂ (m × n)` is contained
in the numerical range of the multiplying matrix. -/
theorem frobeniusLeftMulCLM_numericalRange_subset (A : Matrix m m ℂ) :
    (frobeniusLeftMulCLM (n := n) A).numericalRange ⊆ A.numericalRange := by
  rintro z ⟨X, hX, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hX
  let col : n → EuclideanSpace ℂ m := fun j ↦ WithLp.toLp 2 (fun i : m ↦ X.ofLp (i, j))
  have hsum_w : ∑ j : n, ‖col j‖ ^ 2 = 1 := by
    have hX_sq := EuclideanSpace.norm_sq_eq X
    rw [hX, one_pow, Fintype.sum_prod_type, Finset.sum_comm] at hX_sq
    simpa [col, EuclideanSpace.norm_sq_eq] using hX_sq.symm
  have hex : ∃ j₀ : n, col j₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hsum_w
  obtain ⟨j₀, hj₀⟩ := hex
  let z₀ : ℂ := ⟪(‖col j₀‖ : ℂ)⁻¹ • col j₀, A.toEuclideanLin ((‖col j₀‖ : ℂ)⁻¹ • col j₀)⟫_ℂ
  have hz₀ : z₀ ∈ A.numericalRange :=
    Matrix.mem_numericalRange_iff.mpr ⟨_, norm_inv_norm_smul hj₀, rfl⟩
  dsimp only; rw [inner_frobeniusLeftMulCLM_eq_sum_col]
  have hdecomp : ∑ j : n, ⟪col j, A.toEuclideanLin (col j)⟫_ℂ =
      ∑ j : n, ‖col j‖ ^ 2 • (if _hv : col j = 0 then z₀ else
        ⟪(‖col j‖ : ℂ)⁻¹ • col j, A.toEuclideanLin ((‖col j‖ : ℂ)⁻¹ • col j)⟫_ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ weighted_quad_eq_norm_sq_smul A (col j) z₀
  rw [hdecomp]
  refine A.convex_numericalRange.sum_mem (fun j _ ↦ sq_nonneg _) hsum_w fun j _ ↦ ?_
  split_ifs with hv
  · exact hz₀
  · exact Matrix.mem_numericalRange_iff.mpr ⟨_, norm_inv_norm_smul hv, rfl⟩

omit [DecidableEq m] in
/-- The numerical range of right matrix multiplication on `EuclideanSpace ℂ (m × n)` is contained
in the numerical range of the multiplying matrix. -/
theorem frobeniusRightMulCLM_numericalRange_subset (B : Matrix n n ℂ) :
    (frobeniusRightMulCLM (m := m) B).numericalRange ⊆ B.numericalRange := by
  rintro z ⟨X, hX, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hX
  let row : m → EuclideanSpace ℂ n := fun i ↦ WithLp.toLp 2 (fun j : n ↦ X.ofLp (i, j))
  have hsum_w : ∑ i : m, ‖row i‖ ^ 2 = 1 := by
    have hX_sq := EuclideanSpace.norm_sq_eq X
    rw [hX, one_pow, Fintype.sum_prod_type] at hX_sq
    simpa [row, EuclideanSpace.norm_sq_eq] using hX_sq.symm
  have hex : ∃ i₀ : m, row i₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hsum_w
  obtain ⟨i₀, hi₀⟩ := hex
  let z₀ : ℂ := ⟪(‖row i₀‖ : ℂ)⁻¹ • row i₀, Bᵀ.toEuclideanLin ((‖row i₀‖ : ℂ)⁻¹ • row i₀)⟫_ℂ
  have hz₀ : z₀ ∈ B.numericalRange :=
    inner_transpose_mem_numericalRange B (norm_inv_norm_smul hi₀)
  dsimp only; rw [inner_frobeniusRightMulCLM_eq_sum_row]
  have hdecomp : ∑ i : m, ⟪row i, Bᵀ.toEuclideanLin (row i)⟫_ℂ =
      ∑ i : m, ‖row i‖ ^ 2 • (if _hv : row i = 0 then z₀ else
        ⟪(‖row i‖ : ℂ)⁻¹ • row i, Bᵀ.toEuclideanLin ((‖row i‖ : ℂ)⁻¹ • row i)⟫_ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ weighted_quad_eq_norm_sq_smul Bᵀ (row i) z₀
  rw [hdecomp]
  refine B.convex_numericalRange.sum_mem (fun i _ ↦ sq_nonneg _) hsum_w fun i _ ↦ ?_
  split_ifs with hv
  · exact hz₀
  · exact inner_transpose_mem_numericalRange B (norm_inv_norm_smul hv)

end FrobeniusMulNumericalRange

/-! ## Divided-difference derivative bound on convex domains -/

section DSlopeBound

/-- **Convex divided-difference bound:** if `f` is holomorphic on an open set `U` containing a
compact convex set `K`, then `‖dslope f z₁ z₂‖ ≤ Polynomial.supDistOn K (deriv f) 0` for all
`z₁, z₂ ∈ K`. -/
theorem norm_dslope_le_supDistOn_deriv {U K : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hKU : K ⊆ U)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    ‖dslope f z₁ z₂‖ ≤ Polynomial.supDistOn K (deriv f) 0 := by
  have hderiv_cont : ContinuousOn (deriv f) K :=
    (hf.analyticOnNhd hU).deriv.continuousOn.mono hKU
  have hbdd : BddAbove ((fun z ↦ ‖deriv f z - (0 : ℂ → ℂ) z‖) '' K) :=
    Polynomial.bddAbove_norm_sub_image_of_isCompact hK_compact hderiv_cont continuousOn_const
  set C : ℝ := Polynomial.supDistOn K (deriv f) 0
  have hderiv_le : ∀ z ∈ K, ‖deriv f z‖ ≤ C := fun z hz ↦ by
    simpa [C] using Polynomial.norm_sub_le_supDistOn hbdd hz
  rcases eq_or_ne z₂ z₁ with rfl | hne
  · rw [dslope_same]
    exact hderiv_le z₂ hz₂
  · rw [dslope_of_ne f hne, slope_def_field, norm_div]
    have hdiff_at : ∀ z ∈ K, DifferentiableAt ℂ f z := fun z hz ↦
      hf.differentiableAt (hU.mem_nhds (hKU hz))
    have hlip := hK_convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hderiv_le hz₁ hz₂
    have hpos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    calc ‖f z₂ - f z₁‖ / ‖z₂ - z₁‖
        ≤ (C * ‖z₂ - z₁‖) / ‖z₂ - z₁‖ := div_le_div_of_nonneg_right hlip hpos.le
      _ = C := mul_div_cancel_right₀ C hpos.ne'

end DSlopeBound

/-! ## Block upper-triangular and Fréchet derivative Frobenius bounds -/

section BlockTriangularBounds

private def toFrobeniusVec {m n : Type*} (B : Matrix m n ℂ) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 (fun p : m × n ↦ B p.1 p.2)

private theorem norm_toFrobeniusVec {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) :
    ‖toFrobeniusVec B‖ = open scoped Matrix.Norms.Frobenius in ‖B‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1; rw [Fintype.sum_prod_type]; simp [toFrobeniusVec]

private theorem frobeniusLeftMulCLM_toFrobeniusVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) :
    frobeniusLeftMulCLM (n := n) A (toFrobeniusVec B) = toFrobeniusVec (A * B) := by
  ext ⟨i, j⟩; simp [toFrobeniusVec, Matrix.mul_apply]

private theorem frobeniusRightMulCLM_toFrobeniusVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℂ) (B : Matrix m n ℂ) :
    frobeniusRightMulCLM (m := m) A (toFrobeniusVec B) = toFrobeniusVec (B * A) := by
  ext ⟨i, j⟩; simp [toFrobeniusVec, Matrix.mul_apply]

private theorem frobeniusLeftMulCLM_sub_algebraMap {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m m ℂ) (s : ℂ) :
    algebraMap ℂ (EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)) s -
      frobeniusLeftMulCLM (n := n) A =
      frobeniusLeftMulCLM (n := n) (algebraMap ℂ (Matrix m m ℂ) s - A) := by
  ext X ⟨i, j⟩
  simp [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul]

private theorem frobeniusLeftMulCLM_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] :
    frobeniusLeftMulCLM (n := n) (1 : Matrix m m ℂ) = 1 := by
  ext X ⟨i, j⟩; simp [Matrix.one_apply, ite_mul]

private theorem frobeniusRightMulCLM_sub_algebraMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (s : ℂ) :
    algebraMap ℂ (EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)) s -
      frobeniusRightMulCLM (m := m) B =
      frobeniusRightMulCLM (m := m) (algebraMap ℂ (Matrix n n ℂ) s - B) := by
  ext X ⟨i, j⟩
  simp [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite,
    mul_comm s]

private theorem frobeniusRightMulCLM_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    frobeniusRightMulCLM (m := m) (1 : Matrix n n ℂ) = 1 := by
  ext X ⟨i, j⟩; simp [Matrix.one_apply, mul_ite]

private theorem isUnit_frobeniusLeftMulCLM_sub {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m m ℂ) {s : ℂ}
    (hs : s ∉ spectrum ℂ A) :
    IsUnit (algebraMap ℂ (EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)) s -
      frobeniusLeftMulCLM (n := n) A) ∧
    _root_.resolvent (frobeniusLeftMulCLM (n := n) A) s =
      frobeniusLeftMulCLM (n := n) (_root_.resolvent A s) := by
  have hu := _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs)
  rw [frobeniusLeftMulCLM_sub_algebraMap]
  have hr : frobeniusLeftMulCLM (n := n) (algebraMap ℂ (Matrix m m ℂ) s - A) *
      frobeniusLeftMulCLM (n := n) (_root_.resolvent A s) = 1 := by
    rw [← frobeniusLeftMulCLM_mul, _root_.resolvent, Ring.mul_inverse_cancel _ hu,
      frobeniusLeftMulCLM_one]
  have hl : frobeniusLeftMulCLM (n := n) (_root_.resolvent A s) *
      frobeniusLeftMulCLM (n := n) (algebraMap ℂ (Matrix m m ℂ) s - A) = 1 := by
    rw [← frobeniusLeftMulCLM_mul, _root_.resolvent, Ring.inverse_mul_cancel _ hu,
      frobeniusLeftMulCLM_one]
  refine ⟨⟨⟨_, _, hr, hl⟩, rfl⟩, ?_⟩
  rw [_root_.resolvent, frobeniusLeftMulCLM_sub_algebraMap]; exact Ring.inverse_unit ⟨_, _, hr, hl⟩

private theorem isUnit_frobeniusRightMulCLM_sub {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) {s : ℂ}
    (hs : s ∉ spectrum ℂ B) :
    IsUnit (algebraMap ℂ (EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)) s -
      frobeniusRightMulCLM (m := m) B) ∧
    _root_.resolvent (frobeniusRightMulCLM (m := m) B) s =
      frobeniusRightMulCLM (m := m) (_root_.resolvent B s) := by
  have hu := _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs)
  rw [frobeniusRightMulCLM_sub_algebraMap]
  have hr : frobeniusRightMulCLM (m := m) (algebraMap ℂ (Matrix n n ℂ) s - B) *
      frobeniusRightMulCLM (m := m) (_root_.resolvent B s) = 1 := by
    rw [← frobeniusRightMulCLM_mul, _root_.resolvent, Ring.inverse_mul_cancel _ hu,
      frobeniusRightMulCLM_one]
  have hl : frobeniusRightMulCLM (m := m) (_root_.resolvent B s) *
      frobeniusRightMulCLM (m := m) (algebraMap ℂ (Matrix n n ℂ) s - B) = 1 := by
    rw [← frobeniusRightMulCLM_mul, _root_.resolvent, Ring.mul_inverse_cancel _ hu,
      frobeniusRightMulCLM_one]
  refine ⟨⟨⟨_, _, hr, hl⟩, rfl⟩, ?_⟩
  rw [_root_.resolvent, frobeniusRightMulCLM_sub_algebraMap]; exact Ring.inverse_unit ⟨_, _, hr, hl⟩

private theorem spectrum_frobeniusLeftMulCLM_subset {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m m ℂ) :
    spectrum ℂ (frobeniusLeftMulCLM (n := n) A) ⊆ spectrum ℂ A := fun s hs ↦ by
  by_contra hsA
  exact _root_.spectrum.mem_iff.mp hs (isUnit_frobeniusLeftMulCLM_sub (n := n) A hsA).1

private theorem spectrum_frobeniusRightMulCLM_subset {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    spectrum ℂ (frobeniusRightMulCLM (m := m) B) ⊆ spectrum ℂ B := fun s hs ↦ by
  by_contra hsB
  exact _root_.spectrum.mem_iff.mp hs (isUnit_frobeniusRightMulCLM_sub (m := m) B hsB).1

private theorem resolvent_frobeniusLeftMulCLM {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m m ℂ) {s : ℂ}
    (hs : s ∉ spectrum ℂ A) :
    _root_.resolvent (frobeniusLeftMulCLM (n := n) A) s =
      frobeniusLeftMulCLM (n := n) (_root_.resolvent A s) :=
  (isUnit_frobeniusLeftMulCLM_sub (n := n) A hs).2

private theorem resolvent_frobeniusRightMulCLM {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) {s : ℂ}
    (hs : s ∉ spectrum ℂ B) :
    _root_.resolvent (frobeniusRightMulCLM (m := m) B) s =
      frobeniusRightMulCLM (m := m) (_root_.resolvent B s) :=
  (isUnit_frobeniusRightMulCLM_sub (m := m) B hs).2

private theorem fromBlocks_zero₂₁_resolvent_mul_eq_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₁ : Matrix m m ℂ) (B : Matrix m n ℂ) (A₂ : Matrix n n ℂ) {s : ℂ}
    (hs₁ : s ∉ spectrum ℂ A₁) (hs₂ : s ∉ spectrum ℂ A₂) :
    (algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s - fromBlocks A₁ B 0 A₂) *
      fromBlocks (_root_.resolvent A₁ s)
        (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s) 0 (_root_.resolvent A₂ s) = 1 ∧
    fromBlocks (_root_.resolvent A₁ s)
        (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s) 0 (_root_.resolvent A₂ s) *
      (algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s - fromBlocks A₁ B 0 A₂) = 1 := by
  have hu₁ := _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs₁)
  have hu₂ := _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs₂)
  have h1r : (algebraMap ℂ (Matrix m m ℂ) s - A₁) * _root_.resolvent A₁ s = 1 :=
    Ring.mul_inverse_cancel _ hu₁
  have h1l : _root_.resolvent A₁ s * (algebraMap ℂ (Matrix m m ℂ) s - A₁) = 1 :=
    Ring.inverse_mul_cancel _ hu₁
  have h2r : (algebraMap ℂ (Matrix n n ℂ) s - A₂) * _root_.resolvent A₂ s = 1 :=
    Ring.mul_inverse_cancel _ hu₂
  have h2l : _root_.resolvent A₂ s * (algebraMap ℂ (Matrix n n ℂ) s - A₂) = 1 :=
    Ring.inverse_mul_cancel _ hu₂
  have hsub : algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s - fromBlocks A₁ B 0 A₂ =
      fromBlocks (algebraMap ℂ (Matrix m m ℂ) s - A₁) (-B) 0
        (algebraMap ℂ (Matrix n n ℂ) s - A₂) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]
    ext (i | i) (j | j) <;> simp
  rw [hsub]
  refine ⟨?_, ?_⟩
  · have h12 : (algebraMap ℂ (Matrix m m ℂ) s - A₁) *
        (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s) + (-B) * _root_.resolvent A₂ s = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1r, Matrix.one_mul, Matrix.neg_mul,
        add_neg_cancel]
    rw [fromBlocks_multiply, h1r, h2r, h12]
    simp [Matrix.zero_mul, Matrix.mul_zero, ← fromBlocks_one]
  · have h12 : _root_.resolvent A₁ s * (-B) +
        (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s) *
          (algebraMap ℂ (Matrix n n ℂ) s - A₂) = 0 := by
      rw [Matrix.mul_assoc (_root_.resolvent A₁ s * B), h2l, Matrix.mul_one, Matrix.mul_neg,
        neg_add_cancel]
    rw [fromBlocks_multiply, h1l, h2l, h12]
    simp [Matrix.zero_mul, Matrix.mul_zero, ← fromBlocks_one]

private theorem spectrum_fromBlocks_zero₂₁_subset {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₁ : Matrix m m ℂ) (B : Matrix m n ℂ) (A₂ : Matrix n n ℂ) :
    spectrum ℂ (fromBlocks A₁ B 0 A₂) ⊆ spectrum ℂ A₁ ∪ spectrum ℂ A₂ := fun s hs ↦ by
  by_contra hnot
  rw [mem_union, not_or] at hnot
  obtain ⟨hr, hl⟩ := fromBlocks_zero₂₁_resolvent_mul_eq_one A₁ B A₂ hnot.1 hnot.2
  exact _root_.spectrum.mem_iff.mp hs ⟨⟨_, _, hr, hl⟩, rfl⟩

private theorem resolvent_fromBlocks_zero₂₁_toBlocks₁₂ {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₁ : Matrix m m ℂ) (B : Matrix m n ℂ) (A₂ : Matrix n n ℂ) {s : ℂ}
    (hs₁ : s ∉ spectrum ℂ A₁) (hs₂ : s ∉ spectrum ℂ A₂) :
    (_root_.resolvent (fromBlocks A₁ B 0 A₂) s).toBlocks₁₂ =
      _root_.resolvent A₁ s * B * _root_.resolvent A₂ s := by
  obtain ⟨hr, hl⟩ := fromBlocks_zero₂₁_resolvent_mul_eq_one A₁ B A₂ hs₁ hs₂
  exact congrArg Matrix.toBlocks₁₂ (Ring.inverse_unit ⟨_, _, hr, hl⟩)

private theorem isSpectralCycle_of_spectrum_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} {K U : Set ℂ} {C : Cycle}
    (hTK : spectrum ℂ T ⊆ K) (hC_in : C.IsIn (U \ K))
    (hw : ∀ z ∈ K, Cycle.windingNumber z C = 1) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C where
  isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
    rw [T.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
      ← _root_.spectrum.notMem_iff]
    exact fun hzT ↦ (Cycle.isIn_iff.mp hC_in hz).2 (hTK hzT)
  subset_spectrum := by rw [T.spectrum_toPMap_top]
  isCompact := _root_.spectrum.isCompact T
  isClosed_sdiff := by rw [T.spectrum_toPMap_top, sdiff_self]; exact isClosed_empty
  windingNumber_eq_one z hz := hw z (hTK hz)
  windingNumber_eq_zero s hs := by rw [T.spectrum_toPMap_top, sdiff_self] at hs; exact hs.elim

private theorem continuousOn_resolvent_clm_of_notMem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) {S : Set ℂ} (hS : ∀ s ∈ S, s ∉ spectrum ℂ T) :
    ContinuousOn (fun s ↦ _root_.resolvent T s) S := by
  intro s hs
  have hsR : s ∈ _root_.resolventSet ℂ T := _root_.spectrum.notMem_iff.mp (hS s hs)
  have han : AnalyticAt ℂ (T.toLinearMap.toPMap ⊤).resolvent s :=
    (T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent s
      ((T.mem_resolventSet_toPMap_top_iff s).mpr hsR)
  have hcont := han.continuousAt.congr
    (Filter.eventually_of_mem ((_root_.spectrum.isOpen_resolventSet T).mem_nhds hsR)
      fun w hw ↦ T.resolvent_toPMap_top hw)
  exact hcont.continuousWithinAt

private theorem inner_single_toEuclideanCLM_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℂ) (a b : ι) :
    ⟪WithLp.toLp 2 (Pi.single a (1 : ℂ)),
      toEuclideanCLM (n := ι) (𝕜 := ℂ) N (WithLp.toLp 2 (Pi.single b (1 : ℂ)))⟫_ℂ = N a b := by
  rw [toEuclideanCLM_toLp, PiLp.inner_apply, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
  · simp

private theorem toEuclideanCLM_resolvent_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℂ) {s : ℂ} (hs : s ∉ spectrum ℂ N) :
    toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent N s) =
      _root_.resolvent (toEuclideanCLM (n := ι) (𝕜 := ℂ) N) s := by
  have huN := _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs)
  have hmap : toEuclideanCLM (n := ι) (𝕜 := ℂ) (algebraMap ℂ (Matrix ι ι ℂ) s - N) =
      algebraMap ℂ _ s - toEuclideanCLM (n := ι) (𝕜 := ℂ) N := by
    rw [map_sub, AlgHomClass.commutes]
  have hmul : (algebraMap ℂ _ s - toEuclideanCLM (n := ι) (𝕜 := ℂ) N) *
      toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent N s) = 1 := by
    rw [← hmap, ← map_mul, _root_.resolvent, Ring.mul_inverse_cancel _ huN, map_one]
  have hmul' : toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent N s) *
      (algebraMap ℂ _ s - toEuclideanCLM (n := ι) (𝕜 := ℂ) N) = 1 := by
    rw [← hmap, ← map_mul, _root_.resolvent, Ring.inverse_mul_cancel _ huN, map_one]
  exact (Ring.inverse_unit ⟨_, _, hmul, hmul'⟩).symm

private theorem cycleIntegral_clm_apply_inner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (u : F) (v : E) (g : ℂ → E →L[ℂ] F) (C : Cycle)
    (hg : ContinuousOn g C.trace) :
    ⟪u, (Cycle.integral g C) v⟫_ℂ = Cycle.integral (fun s ↦ ⟪u, g s v⟫_ℂ) C := by
  let φ : (E →L[ℂ] F) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ F v)
  change φ (Cycle.integral g C) = Cycle.integral (fun s ↦ φ (g s)) C
  exact (Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hg hγ) φ).symm

private theorem inner_rieszIntegral_frobeniusMul {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U K : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (B : Matrix m n ℂ) (hf : DifferentiableOn ℂ f U)
    (hA₁K : A₁.numericalRange ⊆ K) (hA₂K : A₂.numericalRange ⊆ K)
    {C : Cycle} (hC_in : C.IsIn (U \ K)) (i : m) (j : n) :
    (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
        (fun s ↦ f s •
          (_root_.resolvent (frobeniusLeftMulCLM (n := n) A₁) s *
            _root_.resolvent (frobeniusRightMulCLM (m := m) A₂) s)) C)
      (toFrobeniusVec B)).ofLp (i, j) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral
        (fun s ↦ f s * ((_root_.resolvent A₁ s * B * _root_.resolvent A₂ s) i j)) C := by
  let L₁ := frobeniusLeftMulCLM (n := n) A₁
  let R₂ := frobeniusRightMulCLM (m := m) A₂
  have hCU : C.IsIn U := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hC_in).trans sdiff_subset)
  have hA₁_spec : spectrum ℂ A₁ ⊆ K := A₁.spectrum_subset_numericalRange.trans hA₁K
  have hA₂_spec : spectrum ℂ A₂ ⊆ K := A₂.spectrum_subset_numericalRange.trans hA₂K
  have hL₁_spec : spectrum ℂ L₁ ⊆ K := (spectrum_frobeniusLeftMulCLM_subset A₁).trans hA₁_spec
  have hR₂_spec : spectrum ℂ R₂ ⊆ K := (spectrum_frobeniusRightMulCLM_subset A₂).trans hA₂_spec
  have htr_not_K : ∀ s ∈ C.trace, s ∉ K := fun s hs ↦ (Cycle.isIn_iff.mp hC_in hs).2
  have hintLR_cont : ContinuousOn
      (fun s ↦ f s • (_root_.resolvent L₁ s * _root_.resolvent R₂ s)) C.trace :=
    (hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
      ((continuousOn_resolvent_clm_of_notMem L₁ fun s hs hsp ↦ htr_not_K s hs (hL₁_spec hsp)).mul
        (continuousOn_resolvent_clm_of_notMem R₂ fun s hs hsp ↦ htr_not_K s hs (hR₂_spec hsp)))
  have hevalH : ∀ X : EuclideanSpace ℂ (m × n),
      ⟪WithLp.toLp 2 (Pi.single (i, j) (1 : ℂ)), X⟫_ℂ = X.ofLp (i, j) := fun X ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single (i, j)] <;> simp +contextual [Pi.single_eq_of_ne]
  rw [← hevalH, smul_apply, inner_smul_right, cycleIntegral_clm_apply_inner _ _ _ C hintLR_cont]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  rw [hevalH, smul_apply]
  dsimp only [L₁, R₂]
  rw [resolvent_frobeniusLeftMulCLM A₁ (fun h1 ↦ htr_not_K s hs (hA₁_spec h1)),
    resolvent_frobeniusRightMulCLM A₂ (fun h2 ↦ htr_not_K s hs (hA₂_spec h2))]
  change (f s • frobeniusLeftMulCLM (n := n) (_root_.resolvent A₁ s)
    (frobeniusRightMulCLM (m := m) (_root_.resolvent A₂ s) (toFrobeniusVec B))).ofLp (i, j) = _
  rw [frobeniusRightMulCLM_toFrobeniusVec, frobeniusLeftMulCLM_toFrobeniusVec, PiLp.smul_apply,
    smul_eq_mul, ← Matrix.mul_assoc]
  rfl

private theorem toFrobeniusVec_fromBlocks_primaryFun_toBlocks₁₂ {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U K : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (B : Matrix m n ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hA₁K : A₁.numericalRange ⊆ K) (hA₂K : A₂.numericalRange ⊆ K)
    {C : Cycle} (hC_in : C.IsIn (U \ K)) (hnull : C.IsNullHomologous U)
    (hw : ∀ z ∈ K, Cycle.windingNumber z C = 1) :
    toFrobeniusVec ((primaryFun U f (fromBlocks A₁ B 0 A₂)).toBlocks₁₂) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
        (fun s ↦ f s •
          (_root_.resolvent (frobeniusLeftMulCLM (n := n) A₁) s *
            _root_.resolvent (frobeniusRightMulCLM (m := m) A₂) s)) C)
        (toFrobeniusVec B) := by
  let M : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks A₁ B 0 A₂
  let TM := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ) M
  have hA₁_spec : spectrum ℂ A₁ ⊆ K := A₁.spectrum_subset_numericalRange.trans hA₁K
  have hA₂_spec : spectrum ℂ A₂ ⊆ K := A₂.spectrum_subset_numericalRange.trans hA₂K
  have hM_spec : spectrum ℂ M ⊆ K :=
    (spectrum_fromBlocks_zero₂₁_subset A₁ B A₂).trans (union_subset hA₁_spec hA₂_spec)
  have hTM_spec : spectrum ℂ TM ⊆ K := by simpa [TM, spectrum_toEuclideanCLM] using hM_spec
  have hCM : (TM.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ TM) C :=
    isSpectralCycle_of_spectrum_subset hTM_spec hC_in hw
  have hCU : C.IsIn U := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hC_in).trans sdiff_subset)
  have htr_not_K : ∀ s ∈ C.trace, s ∉ K := fun s hs ↦ (Cycle.isIn_iff.mp hC_in hs).2
  have hintM_cont : ContinuousOn (fun s ↦ f s • _root_.resolvent TM s) C.trace :=
    (hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
      (continuousOn_resolvent_clm_of_notMem TM fun s hs hsp ↦ htr_not_K s hs (hTM_spec hsp))
  ext ⟨i, j⟩
  rw [inner_rieszIntegral_frobeniusMul B hf hA₁K hA₂K hC_in i j]
  change primaryFun U f M (Sum.inl i) (Sum.inr j) = _
  rw [← inner_single_toEuclideanCLM_single (primaryFun U f M) (Sum.inl i) (Sum.inr j),
    toEuclideanCLM_primaryFun,
    ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hf hCM hCU hnull,
    LinearPMap.rieszIntegral_def, smul_apply, inner_smul_right,
    cycleIntegral_clm_apply_inner _ _ _ C
      (hintM_cont.congr fun s hs ↦ by
        rw [TM.resolvent_toPMap_top ((TM.mem_resolventSet_toPMap_top_iff s).mp
          (Cycle.isIn_iff.mp hCM.isIn_resolventSet hs))])]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  have hsR := (TM.mem_resolventSet_toPMap_top_iff s).mp
    (Cycle.isIn_iff.mp hCM.isIn_resolventSet hs)
  rw [TM.resolvent_toPMap_top hsR,
    ← toEuclideanCLM_resolvent_mat M fun hsm ↦ htr_not_K s hs (hM_spec hsm),
    ← map_smul, inner_single_toEuclideanCLM_single, Matrix.smul_apply, smul_eq_mul]
  change f s * (_root_.resolvent (fromBlocks A₁ B 0 A₂) s).toBlocks₁₂ i j = _
  rw [resolvent_fromBlocks_zero₂₁_toBlocks₁₂ A₁ B A₂
    (fun h1 ↦ htr_not_K s hs (hA₁_spec h1)) (fun h2 ↦ htr_not_K s hs (hA₂_spec h2))]

private theorem holoCalc_deriv_eq_rieszIntegral_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} {f : ℂ → ℂ} {T : E →L[ℂ] E} {C : Cycle}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    ContinuousLinearMap.holoCalc U (deriv f) T =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun s ↦ f s • (_root_.resolvent T s * _root_.resolvent T s)) C := by
  have hTU : spectrum ℂ T ⊆ U := fun s hs ↦ by
    by_contra hsU
    exact one_ne_zero
      (hC.windingNumber_eq_one s hs ▸ Cycle.isNullHomologous_iff.mp hnull s hsU)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    (Cycle.isCompact_trace C).exists_thickening_subset_open hU (Cycle.isIn_iff.mp hCU)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    (_root_.spectrum.isCompact T).exists_thickening_subset_open hU hTU
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let δ : NNReal := ⟨r / 2, by positivity⟩
  have hcthick_sub : Metric.cthickening δ C.trace ⊆ U :=
    (Metric.cthickening_subset_thickening (δ₁ := δ) (δ₂ := r₁)
      ((half_lt_self hr_pos).trans_le (min_le_left _ _)) C.trace).trans hr₁_sub
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hf2_cont : ContinuousOn (deriv (deriv f)) (Metric.cthickening δ C.trace) :=
    hf_an.deriv.deriv.continuousOn.mono hcthick_sub
  obtain ⟨M₂, hM₂⟩ := (Cycle.isCompact_trace C).cthickening.exists_bound_of_continuousOn hf2_cont
  let M₂' : ℝ := max M₂ 0
  have hres_cont : ContinuousOn (fun w ↦ _root_.resolvent T w) C.trace :=
    continuousOn_resolvent_clm_of_notMem T fun w hw hwT ↦
      _root_.spectrum.mem_iff.mp hwT ((T.mem_resolventSet_toPMap_top_iff w).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet hw))
  obtain ⟨MR, hMR⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn hres_cont
  let MR' : ℝ := max MR 0
  let L : ℝ := (2 * Real.pi)⁻¹ * (∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ u in Ι γ.a γ.b, ‖deriv γ u‖)
  let Kconst : ℝ := L * M₂' * MR'
  have hK_nn : 0 ≤ Kconst := by positivity
  have hderiv_holo : DifferentiableOn ℂ (deriv f) U := hf_an.deriv.differentiableOn
  have hd_shift : HasDerivAt (fun t : ℂ ↦ ContinuousLinearMap.holoCalc U f (T + t • 1))
      (ContinuousLinearMap.holoCalc U (deriv f) T) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hquad : ∀ t ∈ Metric.ball (0 : ℂ) (r / 2),
        ‖ContinuousLinearMap.holoCalc U f (T + t • 1) -
          ContinuousLinearMap.holoCalc U f T -
          t • ContinuousLinearMap.holoCalc U (deriv f) T‖ ≤ Kconst * ‖t‖ ^ 2 := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      let V : Set ℂ := {z ∈ U | z + t ∈ U}
      have hV_open : IsOpen V := hU.inter (hU.preimage (continuous_id.add continuous_const))
      have hTV : spectrum ℂ T ⊆ V := fun z hz ↦ by
        refine ⟨hTU hz, hr₂_sub ?_⟩
        rw [Metric.mem_thickening_iff]
        refine ⟨z, hz, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left]
        exact ht.trans_le ((half_lt_self hr_pos).le.trans (min_le_right _ _))
      have hCV : C.IsIn V := Cycle.isIn_iff.mpr fun w hw ↦
        ⟨Cycle.isIn_iff.mp hCU hw, hcthick_sub (Metric.mem_cthickening_iff.mpr
          ((Metric.infEDist_le_edist_of_mem hw).trans (by
            rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
            exact ENNReal.ofReal_le_ofReal ht.le)))⟩
      have hnull_V : C.IsNullHomologous V := Cycle.isNullHomologous_iff.mpr fun z hzV ↦ by
        by_cases hzU : z ∈ U
        · have hztU : z + t ∉ U := fun h ↦ hzV ⟨hzU, h⟩
          have hball_compl : Metric.closedBall (z + t) ‖t‖ ⊆ C.traceᶜ := fun y hy hyC ↦ by
            have hr1_le : r₁ ≤ dist (z + t) y := by
              by_contra hlt
              push Not at hlt
              exact hztU (hr₁_sub (Metric.mem_thickening_iff.mpr ⟨y, hyC, hlt⟩))
            rw [Metric.mem_closedBall, dist_comm] at hy
            have htr1 : ‖t‖ < r₁ := ht.trans_le ((half_lt_self hr_pos).le.trans (min_le_left _ _))
            linarith
          have hz_conn : z ∈ connectedComponentIn C.traceᶜ (z + t) :=
            (convex_closedBall (z + t) ‖t‖).isPreconnected.subset_connectedComponentIn
              (Metric.mem_closedBall_self (norm_nonneg t)) hball_compl
              (by rw [Metric.mem_closedBall, dist_eq_norm, sub_add_cancel_left, norm_neg])
          rw [Cycle.windingNumber_eq_of_mem_connectedComponentIn hz_conn]
          exact Cycle.isNullHomologous_iff.mp hnull (z + t) hztU
        · exact Cycle.isNullHomologous_iff.mp hnull z hzU
      have hmaps : Set.MapsTo (fun z : ℂ ↦ z + t) V U := fun _ hz ↦ hz.2
      have hshift_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z + t) V := fun z _ ↦
        (differentiableAt_id.add (differentiableAt_const t)).differentiableWithinAt
      have hcomp := ContinuousLinearMap.holoCalc_comp hV_open hU hTV hshift_diff hmaps hf
      have hshift_op : ContinuousLinearMap.holoCalc V (fun z ↦ z + t) T = T + t • 1 := by
        have h1 := ContinuousLinearMap.holoCalc_add hV_open hTV
          (fun z _ ↦ differentiableAt_id.differentiableWithinAt)
          (fun z _ ↦ (differentiableAt_const t).differentiableWithinAt)
        rw [ContinuousLinearMap.holoCalc_id hV_open hTV,
          ContinuousLinearMap.holoCalc_const t hV_open hTV] at h1
        exact h1
      have hres_top : ∀ w ∈ C.trace, (T.toLinearMap.toPMap ⊤).resolvent w = _root_.resolvent T w :=
        fun w hw ↦ T.resolvent_toPMap_top ((T.mem_resolventSet_toPMap_top_iff w).mp
          (Cycle.isIn_iff.mp hC.isIn_resolventSet hw))
      have hV_val : ContinuousLinearMap.holoCalc U f (T + t • 1) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            Cycle.integral (fun w ↦ f (w + t) • _root_.resolvent T w) C := by
        rw [← hshift_op, ← hcomp.2, ContinuousLinearMap.holoCalc_eq_rieszIntegral hV_open
            (hf.comp hshift_diff hmaps) hC hCV hnull_V, LinearPMap.rieszIntegral_def]
        exact congrArg _ (Cycle.integral_congr fun w hw ↦ by rw [hres_top w hw]; rfl)
      have h0_val : ContinuousLinearMap.holoCalc U f T =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            Cycle.integral (fun w ↦ f w • _root_.resolvent T w) C := by
        rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hf hC hCU hnull,
          LinearPMap.rieszIntegral_def]
        exact congrArg _ (Cycle.integral_congr fun w hw ↦ by rw [hres_top w hw])
      have hd_val : ContinuousLinearMap.holoCalc U (deriv f) T =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            Cycle.integral (fun w ↦ deriv f w • _root_.resolvent T w) C := by
        rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hderiv_holo hC hCU hnull,
          LinearPMap.rieszIntegral_def]
        exact congrArg _ (Cycle.integral_congr fun w hw ↦ by rw [hres_top w hw])
      have hφ_shift_cont : ContinuousOn (fun w ↦ f (w + t)) C.trace :=
        hf.continuousOn.comp (continuousOn_id.add continuousOn_const) fun w hw ↦
          (Cycle.isIn_iff.mp hCV hw).2
      have hc1 : ContinuousOn (fun w ↦ f (w + t) • _root_.resolvent T w) C.trace :=
        hφ_shift_cont.smul hres_cont
      have hc0 : ContinuousOn (fun w ↦ f w • _root_.resolvent T w) C.trace :=
        (hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul hres_cont
      have hcd : ContinuousOn (fun w ↦ deriv f w • _root_.resolvent T w) C.trace :=
        (hderiv_holo.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul hres_cont
      have hcd_t : ContinuousOn (fun w ↦ t • (deriv f w • _root_.resolvent T w)) C.trace :=
        (continuousOn_const (c := t)).smul hcd
      have hsub_eq : Cycle.integral
          (fun w ↦ f (w + t) • _root_.resolvent T w - f w • _root_.resolvent T w) C =
          Cycle.integral
            ((fun w ↦ f (w + t) • _root_.resolvent T w) - fun w ↦ f w • _root_.resolvent T w) C :=
        rfl
      rw [hV_val, h0_val, hd_val, ← smul_sub, ← Cycle.integral_sub hc1 hc0,
        smul_comm t (2 * (Real.pi : ℂ) * Complex.I)⁻¹,
        ← Cycle.integral_smul t (fun w ↦ deriv f w • _root_.resolvent T w),
        ← smul_sub, hsub_eq, ← Cycle.integral_sub (hc1.sub hc0) hcd_t,
        norm_smul, norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hpt : ∀ w ∈ C.trace,
          ‖(f (w + t) • _root_.resolvent T w - f w • _root_.resolvent T w) -
            t • (deriv f w • _root_.resolvent T w)‖ ≤ M₂' * MR' * ‖t‖ ^ 2 := fun w hw ↦ by
        have hball_U : Metric.closedBall w (r / 2) ⊆ U := fun y hy ↦
          hcthick_sub (Metric.mem_cthickening_iff.mpr
            ((Metric.infEDist_le_edist_of_mem hw).trans
              (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hy)))
        have hwt_mem : w + t ∈ Metric.closedBall w (r / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact ht.le
        have hseg_sub : segment ℝ w (w + t) ⊆ Metric.closedBall w (r / 2) :=
          (convex_closedBall w (r / 2)).segment_subset
            (Metric.mem_closedBall_self (by positivity)) hwt_mem
        let g : ℂ → ℂ := fun z ↦ f z - deriv f w * z
        have hg_diff : ∀ z ∈ segment ℝ w (w + t), DifferentiableAt ℂ g z := fun z hz ↦
          (hf.differentiableAt (hU.mem_nhds (hball_U (hseg_sub hz)))).sub
            (differentiableAt_id.const_mul _)
        have hg_deriv : ∀ z ∈ segment ℝ w (w + t), ‖deriv g z‖ ≤ M₂' * ‖t‖ := by
          intro z hz
          have hdg : deriv g z = deriv f z - deriv f w := by
            have hd1 := ((hf.differentiableAt (hU.mem_nhds (hball_U (hseg_sub hz)))).hasDerivAt.sub
              ((hasDerivAt_id z).const_mul (deriv f w))).deriv
            simpa [g, Pi.sub_def] using hd1
          rw [hdg]
          have hdf_diff : ∀ y ∈ Metric.closedBall w (r / 2), DifferentiableAt ℂ (deriv f) y :=
            fun y hy ↦ (hderiv_holo.differentiableAt (hU.mem_nhds (hball_U hy)))
          have hdf_bound : ∀ y ∈ Metric.closedBall w (r / 2), ‖deriv (deriv f) y‖ ≤ M₂' :=
            fun y hy ↦ (hM₂ y (Metric.mem_cthickening_iff.mpr
              ((Metric.infEDist_le_edist_of_mem hw).trans
                (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hy)))).trans (le_max_left _ _)
          have hlip2 := (convex_closedBall w (r / 2)).norm_image_sub_le_of_norm_deriv_le
            hdf_diff hdf_bound (Metric.mem_closedBall_self (by positivity)) (hseg_sub hz)
          have hzw : ‖z - w‖ ≤ ‖t‖ := by
            rw [segment_eq_image'] at hz; obtain ⟨s, hs, rfl⟩ := hz
            rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg t) hs.2
          exact hlip2.trans (mul_le_mul_of_nonneg_left hzw (le_max_right _ _))
        have hlip1 := (convex_segment w (w + t)).norm_image_sub_le_of_norm_deriv_le
          hg_diff hg_deriv (left_mem_segment ℝ w (w + t)) (right_mem_segment ℝ w (w + t))
        have hg_diff_eq : g (w + t) - g w = (f (w + t) - f w) - t * deriv f w := by
          dsimp only [g]; ring
        rw [hg_diff_eq, add_sub_cancel_left] at hlip1
        have hvec : (f (w + t) • _root_.resolvent T w - f w • _root_.resolvent T w) -
            t • (deriv f w • _root_.resolvent T w) =
            ((f (w + t) - f w) - t * deriv f w) • _root_.resolvent T w := by
          rw [sub_smul, sub_smul, mul_smul]
        rw [hvec, norm_smul]
        calc ‖(f (w + t) - f w) - t * deriv f w‖ * ‖_root_.resolvent T w‖
            ≤ (M₂' * ‖t‖ * ‖t‖) * MR' :=
              mul_le_mul hlip1 ((hMR w hw).trans (le_max_left _ _)) (norm_nonneg _)
                (by positivity)
          _ = M₂' * MR' * ‖t‖ ^ 2 := by ring
      exact (mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const hpt)
        (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by simp only [L, Kconst]; ring)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr_pos),
      Metric.ball_mem_nhds (0 : ℂ) (div_pos hc (by positivity : 0 < Kconst + 1))] with t ht1 ht2
    rw [Metric.mem_ball, dist_zero_right] at ht2
    have hKdiv : Kconst * ‖t‖ ≤ c := calc
      Kconst * ‖t‖ ≤ Kconst * (c / (Kconst + 1)) := mul_le_mul_of_nonneg_left ht2.le hK_nn
      _ = c * (Kconst / (Kconst + 1)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hc.le
      _ = c := mul_one c
    have hT0 : T + (0 : ℂ) • (1 : E →L[ℂ] E) = T := by simp
    simp only [zero_add, hT0]
    calc ‖ContinuousLinearMap.holoCalc U f (T + t • 1) -
          ContinuousLinearMap.holoCalc U f T -
          t • ContinuousLinearMap.holoCalc U (deriv f) T‖
        ≤ Kconst * ‖t‖ ^ 2 := hquad t ht1
      _ = (Kconst * ‖t‖) * ‖t‖ := by ring
      _ ≤ c * ‖t‖ := mul_le_mul_of_nonneg_right hKdiv (norm_nonneg _)
  have hd_chain : HasDerivAt (fun t : ℂ ↦ ContinuousLinearMap.holoCalc U f (T + t • 1))
      (ContinuousLinearMap.holoCalcDeriv U f T 1) 0 := by
    have hline : HasDerivAt (fun t : ℂ ↦ T + t • (1 : E →L[ℂ] E)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (1 : E →L[ℂ] E)).const_add T
    have hfderiv_T0 : HasFDerivAt (ContinuousLinearMap.holoCalc U f)
        (ContinuousLinearMap.holoCalcDeriv U f T) (T + (0 : ℂ) • (1 : E →L[ℂ] E)) := by
      rw [show T + (0 : ℂ) • (1 : E →L[ℂ] E) = T by simp]
      exact ContinuousLinearMap.hasFDerivAt_holoCalc hU hTU hf
    simpa [Function.comp_def] using hfderiv_T0.comp_hasDerivAt 0 hline
  rw [hd_shift.unique hd_chain]
  simpa using ContinuousLinearMap.holoCalcDeriv_eq_integral hU hf hC hCU hnull 1

private theorem resolvent_mul_resolvent_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {L₁ R₂ : E →L[ℂ] E} (hcomm : Commute L₁ R₂) {s : ℂ}
    (hres : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s ∉ spectrum ℂ ((t : ℂ) • L₁ + ((1 - t : ℝ) : ℂ) • R₂)) :
    ∫ t in (0 : ℝ)..1,
      (_root_.resolvent ((t : ℂ) • L₁ + ((1 - t : ℝ) : ℂ) • R₂) s *
        _root_.resolvent ((t : ℂ) • L₁ + ((1 - t : ℝ) : ℂ) • R₂) s) =
      _root_.resolvent L₁ s * _root_.resolvent R₂ s := by
  let T : ℝ → E →L[ℂ] E := fun t ↦ (t : ℂ) • L₁ + ((1 - t : ℝ) : ℂ) • R₂
  let G : ℝ → E →L[ℂ] E := fun t ↦ (t : ℂ) • (_root_.resolvent (T t) s * _root_.resolvent R₂ s)
  have hT_deriv : ∀ t : ℝ, HasDerivAt T (L₁ - R₂) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) • L₁) L₁ t := by
      convert (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const L₁ using 1
      · ext x; rfl
      · change L₁ = ((1 : ℝ) : ℂ) • L₁; simp
    have h2 : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) • R₂) (-R₂) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · ext x; rfl
        · norm_num
      convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsub).smul_const R₂ using 1
      · ext x; rfl
      · change -R₂ = ((-1 : ℝ) : ℂ) • R₂; simp
    convert h1.add h2 using 1
    exact sub_eq_add_neg L₁ R₂
  let A_op : ℝ → E →L[ℂ] E := fun x ↦ algebraMap ℂ (E →L[ℂ] E) s - T x
  have hA_cont : Continuous A_op :=
    continuous_const.sub (continuous_iff_continuousAt.mpr fun x ↦ (hT_deriv x).continuousAt)
  have hsub_open : IsOpen {x : ℝ | s ∈ _root_.resolventSet ℂ (T x)} := by
    simpa [A_op, _root_.spectrum.mem_resolventSet_iff] using Units.isOpen.preimage hA_cont
  have hres_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ _root_.resolvent (T x) s)
        (_root_.resolvent (T t) s * (L₁ - R₂) * _root_.resolvent (T t) s) t := by
    intro t ht
    have hsT : s ∈ _root_.resolventSet ℂ (T t) := _root_.spectrum.notMem_iff.mp (hres t ht)
    have hcont : ContinuousAt (fun x : ℝ ↦ _root_.resolvent (T x) s) t := by
      obtain ⟨u, hu⟩ := _root_.spectrum.mem_resolventSet_iff.mp hsT
      have hinv : ContinuousAt Ring.inverse (algebraMap ℂ (E →L[ℂ] E) s - T t) := by
        rw [← hu]; exact NormedRing.inverse_continuousAt u
      have hA_at : ContinuousAt (fun x : ℝ ↦ algebraMap ℂ (E →L[ℂ] E) s - T x) t :=
        hA_cont.continuousAt
      exact hinv.comp (x := t) hA_at
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : (fun x : ℝ ↦ _root_.resolvent (T x) s * (L₁ - R₂) * _root_.resolvent (T t) s)
        =ᶠ[𝓝[≠] t] slope (fun y : ℝ ↦ _root_.resolvent (T y) s) t := by
      filter_upwards [nhdsWithin_le_nhds (hsub_open.mem_nhds hsT),
        self_mem_nhdsWithin] with x hx hxt
      have hdiff : _root_.resolvent (T x) s - _root_.resolvent (T t) s =
          _root_.resolvent (T x) s * (T x - T t) * _root_.resolvent (T t) s := by
        simpa [sub_sub_sub_cancel_left] using _root_.spectrum.resolvent_sub_resolvent hx hsT
      have hTdiff : T x - T t = ((x - t : ℝ) : ℂ) • (L₁ - R₂) := by
        dsimp only [T]
        rw [← sub_add_sub_comm, ← sub_smul, ← sub_smul]
        have h1 : (x : ℂ) - (t : ℂ) = ((x - t : ℝ) : ℂ) := by push_cast; ring
        have h2 : ((1 - x : ℝ) : ℂ) - ((1 - t : ℝ) : ℂ) = -((x - t : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, h2, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      symm
      change (x - t)⁻¹ • (_root_.resolvent (T x) s - _root_.resolvent (T t) s) = _
      rw [hdiff, hTdiff, mul_smul_comm, smul_mul_assoc]
      change (x - t)⁻¹ • (algebraMap ℝ ℂ (x - t)) •
        (_root_.resolvent (T x) s * (L₁ - R₂) * _root_.resolvent (T t) s) = _
      rw [IsScalarTower.algebraMap_smul ℂ (x - t), smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hxt), one_smul]
    exact (tendsto_nhdsWithin_of_tendsto_nhds ((hcont.mul_const _).mul_const _)).congr' hev
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G (_root_.resolvent (T t) s * _root_.resolvent (T t) s) t := by
    intro t ht
    have hR₂_mem : s ∈ _root_.resolventSet ℂ R₂ := by
      have h0 : s ∉ spectrum ℂ R₂ := by
        simpa [T] using hres 0 (Set.left_mem_Icc.mpr zero_le_one)
      exact _root_.spectrum.mem_resolventSet_iff.mpr (_root_.spectrum.notMem_iff.mp h0)
    have hT_mem : s ∈ _root_.resolventSet ℂ (T t) := _root_.spectrum.notMem_iff.mp (hres t ht)
    have hprod := (hres_deriv t ht).mul_const (_root_.resolvent R₂ s)
    have hG_at : HasDerivAt G
        (_root_.resolvent (T t) s * _root_.resolvent R₂ s +
          (t : ℂ) • (_root_.resolvent (T t) s * (L₁ - R₂) * _root_.resolvent (T t) s *
            _root_.resolvent R₂ s)) t := by
      convert (Complex.ofRealCLM.hasDerivAt (x := t)).smul hprod using 1
      · ext y; rfl
      · change _root_.resolvent (T t) s * _root_.resolvent R₂ s +
            (t : ℂ) • (_root_.resolvent (T t) s * (L₁ - R₂) * _root_.resolvent (T t) s *
              _root_.resolvent R₂ s) =
          ((t : ℝ) : ℂ) • (_root_.resolvent (T t) s * (L₁ - R₂) * _root_.resolvent (T t) s *
              _root_.resolvent R₂ s) +
            ((1 : ℝ) : ℂ) • (_root_.resolvent (T t) s * _root_.resolvent R₂ s)
        simp [add_comm]
    have hcent : Commute (L₁ - R₂) (algebraMap ℂ (E →L[ℂ] E) s) :=
      (Algebra.commutes s (L₁ - R₂)).symm
    have hcomm_LR_T : Commute (L₁ - R₂) (algebraMap ℂ (E →L[ℂ] E) s - T t) := by
      refine hcent.sub_right ?_
      dsimp only [T]
      exact ((Commute.refl L₁).smul_right _ |>.add_right (hcomm.smul_right _)).sub_left
        ((hcomm.symm.smul_right _).add_right ((Commute.refl R₂).smul_right _))
    have huT := _root_.spectrum.mem_resolventSet_iff.mp hT_mem
    have huR₂ := _root_.spectrum.mem_resolventSet_iff.mp hR₂_mem
    have hTr : (algebraMap ℂ (E →L[ℂ] E) s - T t) * _root_.resolvent (T t) s = 1 :=
      Ring.mul_inverse_cancel _ huT
    have hTl : _root_.resolvent (T t) s * (algebraMap ℂ (E →L[ℂ] E) s - T t) = 1 :=
      Ring.inverse_mul_cancel _ huT
    have hR₂r : (algebraMap ℂ (E →L[ℂ] E) s - R₂) * _root_.resolvent R₂ s = 1 :=
      Ring.mul_inverse_cancel _ huR₂
    have hcomm_LR_res : Commute (L₁ - R₂) (_root_.resolvent (T t) s) := by
      rw [Commute, SemiconjBy]
      calc (L₁ - R₂) * _root_.resolvent (T t) s
          = (_root_.resolvent (T t) s * (algebraMap ℂ _ s - T t)) *
              ((L₁ - R₂) * _root_.resolvent (T t) s) := by rw [hTl, one_mul]
        _ = _root_.resolvent (T t) s *
              (((algebraMap ℂ _ s - T t) * (L₁ - R₂)) * _root_.resolvent (T t) s) := by
            simp only [mul_assoc]
        _ = _root_.resolvent (T t) s * (L₁ - R₂) := by
            rw [← hcomm_LR_T.eq]; simp only [mul_assoc, hTr, mul_one]
    have halg : _root_.resolvent (T t) s * _root_.resolvent R₂ s +
        (t : ℂ) • (_root_.resolvent (T t) s * (L₁ - R₂) * _root_.resolvent (T t) s *
          _root_.resolvent R₂ s) =
        _root_.resolvent (T t) s * _root_.resolvent (T t) s := by
      have hfactor1 : _root_.resolvent (T t) s * _root_.resolvent R₂ s =
          (_root_.resolvent (T t) s * _root_.resolvent (T t) s) *
            ((algebraMap ℂ _ s - T t) * _root_.resolvent R₂ s) := by
        calc _root_.resolvent (T t) s * _root_.resolvent R₂ s
            = _root_.resolvent (T t) s *
                ((_root_.resolvent (T t) s *
                  (algebraMap ℂ _ s - T t)) * _root_.resolvent R₂ s) := by rw [hTl, one_mul]
          _ = (_root_.resolvent (T t) s * _root_.resolvent (T t) s) *
                ((algebraMap ℂ _ s - T t) * _root_.resolvent R₂ s) := by simp only [mul_assoc]
      have hfactor2 : (t : ℂ) • (_root_.resolvent (T t) s * (L₁ - R₂) * _root_.resolvent (T t) s *
            _root_.resolvent R₂ s) =
          (_root_.resolvent (T t) s * _root_.resolvent (T t) s) *
            (((t : ℂ) • (L₁ - R₂)) * _root_.resolvent R₂ s) := by
        rw [mul_assoc (_root_.resolvent (T t) s) (L₁ - R₂) (_root_.resolvent (T t) s),
          hcomm_LR_res.eq, ← mul_assoc, smul_mul_assoc, mul_smul_comm]
        simp only [mul_assoc]
      rw [hfactor1, hfactor2, ← mul_add, ← add_mul]
      have hsum_op : (algebraMap ℂ _ s - T t) + (t : ℂ) • (L₁ - R₂) = algebraMap ℂ _ s - R₂ := by
        dsimp only [T]
        have hc : ((1 - t : ℝ) : ℂ) + (t : ℂ) = 1 := by push_cast; ring
        have hR : ((1 - t : ℝ) : ℂ) • R₂ + (t : ℂ) • R₂ = R₂ := by rw [← add_smul, hc, one_smul]
        calc (algebraMap ℂ _ s - ((t : ℂ) • L₁ + ((1 - t : ℝ) : ℂ) • R₂)) +
              (t : ℂ) • (L₁ - R₂)
            = algebraMap ℂ _ s - (((1 - t : ℝ) : ℂ) • R₂ + (t : ℂ) • R₂) := by
                rw [smul_sub]; abel
          _ = algebraMap ℂ _ s - R₂ := by rw [hR]
      rw [hsum_op, hR₂r, mul_one]
    rwa [halg] at hG_at
  have hcont_res : ContinuousOn (fun t : ℝ ↦ _root_.resolvent (T t) s) (Set.Icc 0 1) :=
    fun t ht ↦ (hres_deriv t ht).continuousAt.continuousWithinAt
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ _root_.resolvent (T t) s * _root_.resolvent (T t) s) (Set.Icc 0 1) :=
    hcont_res.mul hcont_res
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hG_deriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
    (hint_cont.intervalIntegrable_of_Icc zero_le_one)
  have hG1 : G 1 = _root_.resolvent L₁ s * _root_.resolvent R₂ s := by simp [G, T]
  have hG0 : G 0 = 0 := by simp [G]
  rwa [hG1, hG0, sub_zero] at hftc

private theorem norm_holoCalc_le_of_isStarNormal_matrix_space {ι : Type*}
    [Fintype ι] (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    [IsStarNormal T] {U : Set ℂ} (hU : IsOpen U) (hT : closure T.numericalRange ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ‖ContinuousLinearMap.holoCalc U f T‖ ≤
      Complex.uniformNormOn f (closure T.numericalRange) := by
  classical
  let M : Matrix ι ι ℂ := (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm T
  have hTM : toEuclideanCLM (n := ι) (𝕜 := ℂ) M = T :=
    (toEuclideanCLM (n := ι) (𝕜 := ℂ)).apply_symm_apply T
  have hM_norm : IsStarNormal M := by
    rw [isStarNormal_iff]
    refine EquivLike.injective (toEuclideanCLM (n := ι) (𝕜 := ℂ)) ?_
    rw [map_mul, map_mul, map_star, hTM]; exact star_comm_self' T
  obtain ⟨W, hW_unitary, d, hd_eq⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal M
  let uW : unitary (Matrix ι ι ℂ) := ⟨W, hW_unitary⟩
  have hW_unit : IsUnit W := Unitary.isUnit_coe (U := uW)
  have hW_mul_star : W * star W = 1 := Unitary.coe_mul_star_self uW
  have hW_inv : W⁻¹ = star W := Matrix.inv_eq_right_inv hW_mul_star
  have hM_diag : M = W * diagonal d * W⁻¹ := by
    rw [hW_inv, ← hd_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hW_mul_star, Matrix.one_mul, Matrix.mul_assoc, hW_mul_star, Matrix.mul_one]
  have hspec_M : spectrum ℂ M = Set.range d := by
    have hconj := spectrum.units_conjugate (R := ℂ) (a := diagonal d) (u := hW_unit.unit)
    have hinv_u : ((hW_unit.unit⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = W⁻¹ := by
      simp [Matrix.nonsing_inv_eq_ringInverse]
    rw [hinv_u, IsUnit.unit_spec, ← hM_diag] at hconj; rw [hconj, spectrum_diagonal]
  have hd_mem_cl : ∀ i : ι, d i ∈ closure T.numericalRange := fun i ↦
    T.spectrum_subset_closure_numericalRange
      (by rw [← hTM, spectrum_toEuclideanCLM, hspec_M]; exact ⟨i, rfl⟩)
  have hpf := primaryFun_eq_conj_diagonal hW_unit hM_diag hU (fun i ↦ hT (hd_mem_cl i)) hf
  have hcalc_eq : ContinuousLinearMap.holoCalc U f T =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) (W * diagonal (f ∘ d) * W⁻¹) := by
    rw [← hTM, ← toEuclideanCLM_primaryFun, hpf]
  open scoped Matrix.Norms.L2Operator in
  rw [hcalc_eq, l2_opNorm_toEuclideanCLM, hW_inv]
  have hnorm_unit :
      ‖(uW : Matrix ι ι ℂ) * (diagonal (f ∘ d) * (star uW : unitary (Matrix ι ι ℂ)))‖ =
        ‖diagonal (f ∘ d)‖ := by
    rw [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]
  have hdiag_norm : ‖diagonal (f ∘ d)‖ ≤ Complex.uniformNormOn f (closure T.numericalRange) := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (Complex.uniformNormOn_nonneg _ _)).mpr fun i ↦
      Complex.norm_le_uniformNormOn_of_isCompact
        T.isBounded_numericalRange.isCompact_closure (hf.continuousOn.mono hT) (hd_mem_cl i)
  simpa [uW, Matrix.mul_assoc] using hnorm_unit.trans_le hdiag_norm

private theorem intervalIntegrable_finset_sum {ι V : Type*} [NormedAddCommGroup V]
    (s : Finset ι) {g : ι → ℝ → V} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_of_integrable {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) {g : ι → ℝ → V} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hs : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum s hs), ih hs]

private theorem fromBlocks_primaryFun_le_of_spectral_const {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U K : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (B : Matrix m n ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hKU : K ⊆ U)
    (hA₁ : A₁.numericalRange ⊆ K) (hA₂ : A₂.numericalRange ⊆ K)
    {Cconst : ℝ} (hC_nn : 0 ≤ Cconst)
    (hbound_op : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let Tt := (t : ℂ) • frobeniusLeftMulCLM (n := n) A₁ +
        ((1 - t : ℝ) : ℂ) • frobeniusRightMulCLM (m := m) A₂
      closure Tt.numericalRange ⊆ K →
      ‖ContinuousLinearMap.holoCalc U (deriv f) Tt‖ ≤
        Cconst * Complex.uniformNormOn (deriv f) (closure Tt.numericalRange)) :
    open scoped Matrix.Norms.Frobenius in
    ‖(primaryFun U f (fromBlocks A₁ B 0 A₂)).toBlocks₁₂‖ ≤
      Cconst * ‖B‖ * Polynomial.supDistOn K (deriv f) 0 := by
  open scoped Matrix.Norms.Frobenius in
  by_cases hm : Nonempty m
  · by_cases hn : Nonempty n
    · obtain ⟨C, hC_in, hnull, hw⟩ := hK_compact.exists_cycle_windingNumber_eq_one hU hKU
      have hCU : C.IsIn U := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hC_in).trans sdiff_subset)
      let L₁ := frobeniusLeftMulCLM (n := n) A₁
      let R₂ := frobeniusRightMulCLM (m := m) A₂
      let T : ℝ → EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n) :=
        fun t ↦ (t : ℂ) • L₁ + ((1 - t : ℝ) : ℂ) • R₂
      have hT_num : ∀ t ∈ Set.Icc (0 : ℝ) 1, (T t).numericalRange ⊆ K := by
        rintro t ht _ ⟨X, hX, rfl⟩
        dsimp only [T]
        rw [add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
          inner_smul_right, ← Complex.real_smul, ← Complex.real_smul]
        exact hK_convex ((frobeniusLeftMulCLM_numericalRange_subset A₁).trans hA₁ ⟨X, hX, rfl⟩)
          ((frobeniusRightMulCLM_numericalRange_subset A₂).trans hA₂ ⟨X, hX, rfl⟩)
          ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
      have hT_cl : ∀ t ∈ Set.Icc (0 : ℝ) 1, closure (T t).numericalRange ⊆ K := fun t ht ↦
        closure_minimal (hT_num t ht) hK_compact.isClosed
      have hT_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1, spectrum ℂ (T t) ⊆ K := fun t ht ↦
        (T t).spectrum_subset_closure_numericalRange.trans (hT_cl t ht)
      have htr_not_K : ∀ s ∈ C.trace, s ∉ K := fun s hs ↦ (Cycle.isIn_iff.mp hC_in hs).2
      have hvec := toFrobeniusVec_fromBlocks_primaryFun_toBlocks₁₂ B hU hf hA₁ hA₂ hC_in hnull hw
      have hswap : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
            (fun s ↦ f s • (_root_.resolvent L₁ s * _root_.resolvent R₂ s)) C) =
          ∫ t in (0 : ℝ)..1, ContinuousLinearMap.holoCalc U (deriv f) (T t) := by
        have hstep1 : Cycle.integral
              (fun s ↦ f s • (_root_.resolvent L₁ s * _root_.resolvent R₂ s)) C =
            Cycle.integral
              (fun s ↦ ∫ t in (0 : ℝ)..1,
                f s • (_root_.resolvent (T t) s * _root_.resolvent (T t) s)) C := by
          refine Cycle.integral_congr fun s hs ↦ ?_
          rw [← resolvent_mul_resolvent_eq_intervalIntegral
            (commute_frobeniusLeftMulCLM_frobeniusRightMulCLM A₁ A₂)
            (fun t ht hsp ↦ htr_not_K s hs (hT_spec t ht hsp)),
            intervalIntegral.integral_smul]
        have hF_cont : ContinuousOn
            (fun p : ℂ × ℝ ↦ f p.1 • (_root_.resolvent (T p.2) p.1 * _root_.resolvent (T p.2) p.1))
            (C.trace ×ˢ Set.Icc 0 1) := by
          have hf_fst : ContinuousOn (fun p : ℂ × ℝ ↦ f p.1) (C.trace ×ˢ Set.Icc 0 1) :=
            (hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)).comp continuousOn_fst
              fun _ hp ↦ hp.1
          have hT_cont : Continuous T := by
            dsimp only [T]
            exact (Complex.continuous_ofReal.smul continuous_const).add
              ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
                continuous_const)
          have hres_joint : ContinuousOn
              (fun p : ℂ × ℝ ↦ _root_.resolvent (T p.2) p.1) (C.trace ×ˢ Set.Icc 0 1) := by
            intro p hp
            have hsp : p.1 ∈ _root_.resolventSet ℂ (T p.2) :=
              _root_.spectrum.notMem_iff.mp fun h ↦ htr_not_K p.1 hp.1 (hT_spec p.2 hp.2 h)
            obtain ⟨u, hu⟩ := _root_.spectrum.mem_resolventSet_iff.mp hsp
            have hinv : ContinuousAt Ring.inverse (algebraMap ℂ _ p.1 - T p.2) := by
              rw [← hu]; exact NormedRing.inverse_continuousAt u
            have hpair : Continuous (fun q : ℂ × ℝ ↦ algebraMap ℂ _ q.1 - T q.2) :=
              ((Algebra.linearMap ℂ _).continuous_of_finiteDimensional.comp continuous_fst).sub
                (hT_cont.comp continuous_snd)
            exact (hinv.comp (x := p) hpair.continuousAt).continuousWithinAt
          exact hf_fst.smul (hres_joint.mul hres_joint)
        have hint_prod : ∀ γ ∈ FreeAbelianGroup.support C, IntegrableOn
            (fun q : ℝ × ℝ ↦ deriv (⇑γ) q.1 •
              (f (γ q.1) • (_root_.resolvent (T q.2) (γ q.1) *
                _root_.resolvent (T q.2) (γ q.1))))
            (Ι γ.a γ.b ×ˢ Ι (0 : ℝ) 1) := by
          intro γ hγ
          have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (γ q.1, q.2))
              (uIcc γ.a γ.b ×ˢ uIcc (0 : ℝ) 1) (C.trace ×ˢ Set.Icc 0 1) := fun q hq ↦
            ⟨Cycle.mem_trace_iff.mpr ⟨γ, hγ, q.1, hq.1, rfl⟩,
              by simpa [Set.uIcc_of_le zero_le_one] using hq.2⟩
          have hderiv_int : IntegrableOn (fun q : ℝ × ℝ ↦ deriv (⇑γ) q.1)
              (Ι γ.a γ.b ×ˢ Ι (0 : ℝ) 1) := by
            rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
            have hd_int : Integrable (fun u ↦ deriv (⇑γ) u) (volume.restrict (Ι γ.a γ.b)) :=
              γ.intervalIntegrable_deriv.def'
            have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ι (0 : ℝ) 1)) :=
              (intervalIntegrable_const (c := (1 : ℂ))).def'
            exact (hd_int.mul_prod h1_int).congr (Filter.Eventually.of_forall fun _ ↦ mul_one _)
          have hcomp_cont : ContinuousOn
              (fun q : ℝ × ℝ ↦ f (γ q.1) • (_root_.resolvent (T q.2) (γ q.1) *
                _root_.resolvent (T q.2) (γ q.1)))
              (uIcc γ.a γ.b ×ˢ uIcc (0 : ℝ) 1) :=
            hF_cont.comp ((γ.continuousOn.comp continuousOn_fst
              fun _ hq ↦ (mem_prod.mp hq).1).prodMk continuousOn_snd) hmaps
          exact hderiv_int.smul_continuousOn_of_subset hcomp_cont
            (measurableSet_uIoc.prod measurableSet_uIoc) (isCompact_uIcc.prod isCompact_uIcc)
            (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
        have hint_prod_meas : ∀ γ ∈ FreeAbelianGroup.support C, Integrable
            (Function.uncurry fun u t : ℝ ↦
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
                ((FreeAbelianGroup.coeff γ C : ℂ) • (deriv (⇑γ) u •
                  (f (γ u) • (_root_.resolvent (T t) (γ u) *
                    _root_.resolvent (T t) (γ u))))))
            ((volume.restrict (Ι γ.a γ.b)).prod (volume.restrict (Ι (0 : ℝ) 1))) := by
          intro γ hγ
          have h0 := MeasureTheory.Integrable.mono_measure (hint_prod γ hγ)
            (le_of_eq (by rw [Measure.volume_eq_prod, ← Measure.prod_restrict]))
          exact MeasureTheory.Integrable.smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
            (MeasureTheory.Integrable.smul (FreeAbelianGroup.coeff γ C : ℂ) h0)
        have h_fubini : ∀ γ ∈ FreeAbelianGroup.support C,
            (∫ u in γ.a..γ.b, ∫ t in (0 : ℝ)..1,
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ((FreeAbelianGroup.coeff γ C : ℂ) •
                (deriv (⇑γ) u • (f (γ u) • (_root_.resolvent (T t) (γ u) *
                  _root_.resolvent (T t) (γ u)))))) =
            (∫ t in (0 : ℝ)..1, ∫ u in γ.a..γ.b,
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ((FreeAbelianGroup.coeff γ C : ℂ) •
                (deriv (⇑γ) u • (f (γ u) • (_root_.resolvent (T t) (γ u) *
                  _root_.resolvent (T t) (γ u)))))) ∧
            IntervalIntegrable (fun t ↦ ∫ u in γ.a..γ.b,
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ((FreeAbelianGroup.coeff γ C : ℂ) •
                (deriv (⇑γ) u • (f (γ u) • (_root_.resolvent (T t) (γ u) *
                  _root_.resolvent (T t) (γ u)))))) volume 0 1 := by
          intro γ hγ
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          by_cases hab : γ.a ≤ γ.b
          · have hmeas := MeasureTheory.Integrable.mono_measure (hint_prod_meas γ hγ)
              (le_of_eq (by rw [Set.uIoc_of_le hab, Set.uIoc_of_le zero_le_one]))
            simp only [intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le hab]
            refine ⟨MeasureTheory.integral_integral_swap hmeas,
              MeasureTheory.Integrable.congr
                (MeasureTheory.Integrable.integral_prod_right hmeas)
                (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
          · have hab' : γ.b ≤ γ.a := le_of_not_ge hab
            have hmeas := MeasureTheory.Integrable.mono_measure (hint_prod_meas γ hγ)
              (le_of_eq (by rw [Set.uIoc_of_ge hab', Set.uIoc_of_le zero_le_one]))
            simp only [intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_ge hab', MeasureTheory.integral_neg]
            refine ⟨congrArg Neg.neg (MeasureTheory.integral_integral_swap hmeas),
              MeasureTheory.Integrable.congr
                (MeasureTheory.Integrable.neg
                  (MeasureTheory.Integrable.integral_prod_right hmeas))
                (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
        rw [hstep1, Cycle.integral_eq_sum_support, Finset.smul_sum]
        have hsum_eq :
            (∑ γ ∈ FreeAbelianGroup.support C,
              (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
                (FreeAbelianGroup.coeff γ C •
                  ∫ u in γ.a..γ.b, deriv (⇑γ) u • ∫ t in (0 : ℝ)..1,
                    f (γ u) • (_root_.resolvent (T t) (γ u) * _root_.resolvent (T t) (γ u)))) =
            ∑ γ ∈ FreeAbelianGroup.support C,
              ∫ t in (0 : ℝ)..1,
                (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
                  ((FreeAbelianGroup.coeff γ C : ℂ) •
                    ∫ u in γ.a..γ.b, deriv (⇑γ) u •
                      (f (γ u) • (_root_.resolvent (T t) (γ u) *
                        _root_.resolvent (T t) (γ u)))) := by
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          simp only [← Int.cast_smul_eq_zsmul ℂ, ← intervalIntegral.integral_smul]
          exact (h_fubini γ hγ).1
        rw [hsum_eq]
        simp only [← intervalIntegral.integral_smul]
        rw [← intervalIntegral_finset_sum_of_integrable (FreeAbelianGroup.support C)
          fun γ hγ ↦ (h_fubini γ hγ).2]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
        have hCT : ((T t).toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ (T t)) C :=
          isSpectralCycle_of_spectrum_subset (hT_spec t ht01) hC_in hw
        rw [holoCalc_deriv_eq_rieszIntegral_sq hU hf hCT hCU hnull,
          Cycle.integral_eq_sum_support, Finset.smul_sum]
        simp only [← Int.cast_smul_eq_zsmul ℂ, ← intervalIntegral.integral_smul]
      rw [← norm_toFrobeniusVec, hvec, hswap]
      have hbdd_K : BddAbove ((fun z ↦ ‖deriv f z - (0 : ℂ → ℂ) z‖) '' K) :=
        Polynomial.bddAbove_norm_sub_image_of_isCompact hK_compact
          ((hf.analyticOnNhd hU).deriv.continuousOn.mono hKU) continuousOn_const
      have hsup_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Complex.uniformNormOn (deriv f) (closure (T t).numericalRange) ≤
            Polynomial.supDistOn K (deriv f) 0 := fun t ht ↦
        (Complex.uniformNormOn_mono (hT_cl t ht) (by simpa using hbdd_K)).trans
          (by simp [Complex.uniformNormOn_def, Polynomial.supDistOn_def])
      have hint_bound : ‖∫ t in (0 : ℝ)..1, ContinuousLinearMap.holoCalc U (deriv f) (T t)‖ ≤
          Cconst * Polynomial.supDistOn K (deriv f) 0 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Cconst *
            Polynomial.supDistOn K (deriv f) 0) fun t ht ↦ ?_).trans_eq (by simp)
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        exact (hbound_op t ht01 (hT_cl t ht01)).trans
          (mul_le_mul_of_nonneg_left (hsup_le t ht01) hC_nn)
      calc ‖(∫ t in (0 : ℝ)..1, ContinuousLinearMap.holoCalc U (deriv f) (T t))
            (toFrobeniusVec B)‖
          ≤ ‖∫ t in (0 : ℝ)..1, ContinuousLinearMap.holoCalc U (deriv f) (T t)‖ *
              ‖toFrobeniusVec B‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Cconst * Polynomial.supDistOn K (deriv f) 0) * ‖B‖ := by
              rw [norm_toFrobeniusVec]; exact mul_le_mul_of_nonneg_right hint_bound (norm_nonneg B)
        _ = Cconst * ‖B‖ * Polynomial.supDistOn K (deriv f) 0 := by ring
    · have : IsEmpty n := not_nonempty_iff.mp hn
      rw [Subsingleton.elim B 0,
        Subsingleton.elim (primaryFun U f (fromBlocks A₁ 0 0 A₂)).toBlocks₁₂ 0,
        norm_zero, mul_zero, zero_mul]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    rw [Subsingleton.elim B 0,
      Subsingleton.elim (primaryFun U f (fromBlocks A₁ 0 0 A₂)).toBlocks₁₂ 0,
      norm_zero, mul_zero, zero_mul]

private theorem fromBlocks_primaryFun_toBlocks₁₂_eq_primaryFunDeriv {n : Type*}
    [Fintype n] [DecidableEq n] {U : Set ℂ} {f : ℂ → ℂ}
    {A : Matrix n n ℂ} (E : Matrix n n ℂ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hAU : A.numericalRange ⊆ U) :
    (primaryFun U f (fromBlocks A E 0 A)).toBlocks₁₂ = primaryFunDeriv U f A E := by
  let K := A.numericalRange
  obtain ⟨C, hC_in, hnull, hw⟩ :=
    A.isCompact_numericalRange.exists_cycle_windingNumber_eq_one hU hAU
  have hCU : C.IsIn U := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hC_in).trans sdiff_subset)
  let TA := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let TE := toEuclideanCLM (n := n) (𝕜 := ℂ) E
  have hA_spec : spectrum ℂ A ⊆ K := A.spectrum_subset_numericalRange
  have hTA_spec : spectrum ℂ TA ⊆ K := by simpa [TA, spectrum_toEuclideanCLM] using hA_spec
  have hCA : (TA.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ TA) C :=
    isSpectralCycle_of_spectrum_subset hTA_spec hC_in hw
  have htr_not_K : ∀ s ∈ C.trace, s ∉ K := fun s hs ↦ (Cycle.isIn_iff.mp hC_in hs).2
  have hresA_cont : ContinuousOn (fun s ↦ _root_.resolvent TA s) C.trace :=
    continuousOn_resolvent_clm_of_notMem TA fun s hs hsp ↦ htr_not_K s hs (hTA_spec hsp)
  have hint_cont : ContinuousOn
      (fun s ↦ f s • (_root_.resolvent TA s * TE * _root_.resolvent TA s)) C.trace :=
    (hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
      ((hresA_cont.mul continuousOn_const).mul hresA_cont)
  have hvec := toFrobeniusVec_fromBlocks_primaryFun_toBlocks₁₂ E hU hf subset_rfl subset_rfl
    hC_in hnull hw
  ext i j
  have hLHS : (primaryFun U f (fromBlocks A E 0 A)).toBlocks₁₂ i j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral
        (fun s ↦ f s * ((_root_.resolvent A s * E * _root_.resolvent A s) i j)) C := by
    have hcoord := congrFun (congrArg WithLp.ofLp hvec) (i, j)
    change (primaryFun U f (fromBlocks A E 0 A)).toBlocks₁₂ i j = _ at hcoord
    exact hcoord.trans
      (inner_rieszIntegral_frobeniusMul E hf subset_rfl subset_rfl hC_in i j)
  rw [hLHS, ← inner_single_toEuclideanCLM_single (primaryFunDeriv U f A E) i j,
    toEuclideanCLM_primaryFunDeriv,
    ContinuousLinearMap.holoCalcDeriv_eq_integral hU hf hCA hCU hnull TE,
    smul_apply, inner_smul_right, cycleIntegral_clm_apply_inner _ _ _ C hint_cont]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  have hsA : s ∉ spectrum ℂ A := fun h ↦ htr_not_K s hs (hA_spec h)
  rw [← toEuclideanCLM_resolvent_mat A hsA, ← map_mul, ← map_mul, ← map_smul]
  exact (inner_single_toEuclideanCLM_single
    (f s • (_root_.resolvent A s * E * _root_.resolvent A s)) i j).symm

open scoped Matrix.Norms.Frobenius

/-- **Crouzeix–Kressner block upper-triangular Frobenius bound:** if `f` is holomorphic on an
open set `U` containing a compact convex set `K` with `A₁.numericalRange ⊆ K` and
`A₂.numericalRange ⊆ K`, then the off-diagonal `(1, 2)` block of
`primaryFun U f (fromBlocks A₁ B 0 A₂)` satisfies
`‖(primaryFun U f (fromBlocks A₁ B 0 A₂)).toBlocks₁₂‖ ≤ (1 + √2)^2 * ‖B‖ * sup_{z ∈ K} |f'(z)|`. -/
theorem frobeniusNorm_fromBlocks_primaryFun_le_crouzeixPalencia {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U K : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (B : Matrix m n ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hKU : K ⊆ U)
    (hA₁ : A₁.numericalRange ⊆ K) (hA₂ : A₂.numericalRange ⊆ K) :
    ‖(primaryFun U f (fromBlocks A₁ B 0 A₂)).toBlocks₁₂‖ ≤
      (1 + Real.sqrt 2) ^ 2 * ‖B‖ * Polynomial.supDistOn K (deriv f) 0 := by
  have h1 := fromBlocks_primaryFun_le_of_spectral_const B hU hf hK_compact hK_convex hKU hA₁ hA₂
    (Cconst := 1 + Real.sqrt 2) (by positivity) fun t _ hTcl ↦ by
    let Tt := (t : ℂ) • frobeniusLeftMulCLM (n := n) A₁ +
      ((1 - t : ℝ) : ℂ) • frobeniusRightMulCLM (m := m) A₂
    have hW_U : closure Tt.numericalRange ⊆ U := hTcl.trans hKU
    have hderiv_holo : DifferentiableOn ℂ (deriv f) U :=
      (hf.analyticOnNhd hU).deriv.differentiableOn
    rw [ContinuousLinearMap.holoCalc_eq_evalOnOpen Tt hU hW_U hderiv_holo]
    exact ContinuousLinearMap.norm_evalOnOpen_le_crouzeixPalencia Tt hU hW_U hderiv_holo
  have hsup_nn : 0 ≤ Polynomial.supDistOn K (deriv f) 0 := by
    rw [Polynomial.supDistOn_def]
    exact Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) (norm_nonneg B)) hsup_nn)

/-- **Normal block upper-triangular Frobenius bound:** if `A₁` and `A₂` are normal, the
off-diagonal `(1, 2)` block of `primaryFun U f (fromBlocks A₁ B 0 A₂)` satisfies
`‖(primaryFun U f (fromBlocks A₁ B 0 A₂)).toBlocks₁₂‖ ≤ ‖B‖ * sup_{z ∈ K} |f'(z)|`. -/
theorem frobeniusNorm_fromBlocks_primaryFun_le_of_isStarNormal {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U K : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (B : Matrix m n ℂ) [IsStarNormal A₁] [IsStarNormal A₂]
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hKU : K ⊆ U)
    (hA₁ : A₁.numericalRange ⊆ K) (hA₂ : A₂.numericalRange ⊆ K) :
    ‖(primaryFun U f (fromBlocks A₁ B 0 A₂)).toBlocks₁₂‖ ≤
      ‖B‖ * Polynomial.supDistOn K (deriv f) 0 := by
  have hL₁_norm := isStarNormal_frobeniusLeftMulCLM (n := n) A₁
  have hR₂_norm := isStarNormal_frobeniusRightMulCLM (m := m) A₂
  have h1 := fromBlocks_primaryFun_le_of_spectral_const B hU hf hK_compact hK_convex hKU hA₁ hA₂
    (Cconst := 1) zero_le_one fun t _ hTcl ↦ by
    let Tt := (t : ℂ) • frobeniusLeftMulCLM (n := n) A₁ +
      ((1 - t : ℝ) : ℂ) • frobeniusRightMulCLM (m := m) A₂
    have hTt_norm : IsStarNormal Tt := by
      refine ⟨?_⟩
      let L₁ := frobeniusLeftMulCLM (n := n) A₁
      let R₂ := frobeniusRightMulCLM (m := m) A₂
      have happly : ∀ {P Q : EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)},
          P * Q = Q * P → ∀ y, P (Q y) = Q (P y) := fun hPQ y ↦ by
        simpa [mul_apply_eq_comp, comp_apply] using congrArg (fun M ↦ M y) hPQ
      have hcomm3 : star L₁ * R₂ = R₂ * star L₁ := by
        rw [ContinuousLinearMap.star_eq_adjoint, adjoint_frobeniusLeftMulCLM]
        exact (commute_frobeniusLeftMulCLM_frobeniusRightMulCLM A₁ᴴ A₂).eq
      have hcomm4 : star R₂ * L₁ = L₁ * star R₂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, adjoint_frobeniusRightMulCLM]
        exact (commute_frobeniusLeftMulCLM_frobeniusRightMulCLM A₁ A₂ᴴ).eq.symm
      have hstar : star Tt = (t : ℂ) • star L₁ + ((1 - t : ℝ) : ℂ) • star R₂ := by
        dsimp only [Tt, L₁, R₂]
        rw [ContinuousLinearMap.star_eq_adjoint, map_add, map_smulₛₗ, map_smulₛₗ,
          Complex.conj_ofReal, Complex.conj_ofReal,
          ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
      change star Tt * Tt = Tt * star Tt
      rw [hstar]; dsimp only [Tt]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [mul_apply_eq_comp, add_apply, smul_apply, map_add, map_smul, smul_add, smul_smul]
      rw [happly (star_comm_self' L₁) x, happly (star_comm_self' R₂) x,
        happly hcomm3 x, happly hcomm4 x, mul_comm (t : ℂ) ((1 - t : ℝ) : ℂ)]
      dsimp only [L₁, R₂]
      abel_nf
    simpa [Tt] using norm_holoCalc_le_of_isStarNormal_matrix_space Tt hU (hTcl.trans hKU)
      (hf.analyticOnNhd hU).deriv.differentiableOn
  simpa using h1

/-- **Crouzeix–Kressner Fréchet derivative Frobenius bound:** for `f` holomorphic on an open
neighborhood `U` of `A.numericalRange`,
`‖primaryFunDeriv U f A E‖ ≤ (1 + √2)^2 * ‖E‖ * sup_{z ∈ W(A)} |f'(z)|`. -/
theorem frobeniusNorm_primaryFunDeriv_le_crouzeixPalencia {n : Type*}
    [Fintype n] [DecidableEq n] {U : Set ℂ} {f : ℂ → ℂ}
    {A : Matrix n n ℂ} (E : Matrix n n ℂ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hAU : A.numericalRange ⊆ U) :
    ‖primaryFunDeriv U f A E‖ ≤
      (1 + Real.sqrt 2) ^ 2 * ‖E‖ * Polynomial.supDistOn A.numericalRange (deriv f) 0 :=
  fromBlocks_primaryFun_toBlocks₁₂_eq_primaryFunDeriv E hU hf hAU ▸
    frobeniusNorm_fromBlocks_primaryFun_le_crouzeixPalencia E hU hf
      A.isCompact_numericalRange A.convex_numericalRange hAU subset_rfl subset_rfl

/-- **Normal Fréchet derivative Frobenius bound:** if `A` is normal and `f` is holomorphic on an
open neighborhood `U` of `A.numericalRange`,
`‖primaryFunDeriv U f A E‖ ≤ ‖E‖ * sup_{z ∈ W(A)} |f'(z)|`. -/
theorem frobeniusNorm_primaryFunDeriv_le_of_isStarNormal {n : Type*}
    [Fintype n] [DecidableEq n] {U : Set ℂ} {f : ℂ → ℂ}
    {A : Matrix n n ℂ} (E : Matrix n n ℂ) [IsStarNormal A]
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hAU : A.numericalRange ⊆ U) :
    ‖primaryFunDeriv U f A E‖ ≤
      ‖E‖ * Polynomial.supDistOn A.numericalRange (deriv f) 0 :=
  fromBlocks_primaryFun_toBlocks₁₂_eq_primaryFunDeriv E hU hf hAU ▸
    frobeniusNorm_fromBlocks_primaryFun_le_of_isStarNormal E hU hf
      A.isCompact_numericalRange A.convex_numericalRange hAU subset_rfl subset_rfl

end BlockTriangularBounds

end PaperLib.Matrix

end
