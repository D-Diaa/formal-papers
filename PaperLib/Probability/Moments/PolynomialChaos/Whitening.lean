module

public import PaperLib.Probability.Moments.PolynomialChaos.MultiIndex
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Cholesky Polynomial Whitening and Moment Gram Positive Definiteness

This module develops lower-triangular Cholesky whitening for positive-definite monomial moment
matrices and establishes measure-consistent polynomial orthonormalization in $L^2(\mu)$:

1. **Lower-triangular Cholesky whitening (`PaperLib.Matrix.choleskyLowerFactor`,
   `PaperLib.Matrix.choleskyLowerWhiten`)**: for a positive-definite real matrix $G$ indexed by a
   finite linear order with locally finite lower intervals, constructs the unique lower-triangular
   positive-diagonal Cholesky factor $L$ with $L L^{\top} = G$ and its inverse whitening matrix
   $W = L^{-1}$ satisfying $W^{-1} W^{-\top} = G$, $W G W^{\top} = I$, lower triangularity,
   positive diagonal, and $W_{\perp, j} = \delta_{\perp, j}$ when $G_{\perp, \perp} = 1$.
2. **`L²` moment Gram matrices and whitened bases (`PaperLib.MeasureTheory.momentGram`,
   `PaperLib.MeasureTheory.whitenedFamily`)**: symmetry, positive semidefiniteness, exact positive
   definiteness characterization via almost-everywhere linear independence, `L²`-orthonormality
   $\int \psi_i \psi_j\,d\mu = \delta_{ij}$, unit-constant mean property $\int \psi_i\,d\mu =
   \delta_{i, \perp}$, span preservation, and algebraic multivariate polynomial representation
   `PaperLib.MvPolynomial.whitenedPolyFamily`.
3. **Multivariate polynomial zero-set nullity and Gram positive definiteness**: proves by Fubini
   induction (`PaperLib.MeasureTheory.volume_setOf_mvPolynomial_eval_eq_zero`) that nonzero real
   multivariate polynomials vanish on Lebesgue-null sets, hence any nonzero measure absolutely
   continuous with respect to Lebesgue measure with finite polynomial moments yields strictly
   positive-definite monomial moment Gram matrices
   (`PaperLib.MeasureTheory.posDef_momentGram_monomial`).

## Main definitions

* `PaperLib.Matrix.choleskyLowerFactor`, `PaperLib.Matrix.choleskyLowerWhiten`.
* `PaperLib.MeasureTheory.momentGram`, `PaperLib.MeasureTheory.whitenedFamily`.
* `PaperLib.MvPolynomial.whitenedPolyFamily`.

## Main results

* `PaperLib.Matrix.choleskyLowerFactor_mul_transpose`,
  `PaperLib.Matrix.eq_choleskyLowerFactor_iff`,
  `PaperLib.Matrix.choleskyLowerWhiten_inv_mul_inv_transpose`,
  `PaperLib.Matrix.choleskyLowerWhiten_mul_self_transpose`,
  `PaperLib.Matrix.eq_choleskyLowerWhiten_iff`,
  `PaperLib.Matrix.choleskyLowerWhiten_bot_eq_single`.
* `PaperLib.MeasureTheory.isSymm_momentGram`, `PaperLib.MeasureTheory.posSemidef_momentGram`,
  `PaperLib.MeasureTheory.posDef_momentGram_iff`,
  `PaperLib.MeasureTheory.memLp_whitenedFamily`,
  `PaperLib.MeasureTheory.orthonormal_whitenedFamilyLp`,
  `PaperLib.MeasureTheory.integral_whitenedFamily_mul`,
  `PaperLib.MeasureTheory.integral_whitenedFamily`,
  `PaperLib.MeasureTheory.span_whitenedFamilyLp_eq`.
* `PaperLib.MvPolynomial.eval_whitenedPolyFamily`,
  `PaperLib.MvPolynomial.whitenedPolyFamily_mem_span`.
* `PaperLib.MeasureTheory.volume_setOf_mvPolynomial_eval_eq_zero`,
  `PaperLib.MeasureTheory.mvPolynomial_eval_eq_zero_ae_iff`,
  `PaperLib.MeasureTheory.posDef_momentGram_monomial`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* D. Xiu, *Numerical Methods for Stochastic Computations*, Princeton University Press, 2010,
  `doi:10.1515/9781400835348`.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics,
  Springer, 2015, `doi:10.1007/978-3-319-23395-6`.
* O. G. Ernst, A. Mugler, H.-J. Starkloff, and E. Ullmann, *On the convergence of generalized
  polynomial chaos expansions*, ESAIM Math. Model. Numer. Anal. 46 (2012), 317–339,
  `doi:10.1051/m2an/2011045`.
* S. Rahman, *A polynomial chaos expansion in dependent random variables*, J. Math. Anal. Appl.
  464 (2018), 749–775, `doi:10.1016/j.jmaa.2018.04.032`.
* J. D. Jakeman, F. Franzelin, A. Narayan, M. Eldred, and D. Pflüger, *Polynomial chaos
  expansions for dependent random variables*, Comput. Methods Appl. Mech. Engrg. 351 (2019),
  643–666, `doi:10.1016/j.cma.2019.03.049`.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section LowerCholeskyWhitening

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]

/-- The unique lower-triangular positive-diagonal Cholesky factor `L` of a positive-definite real
matrix `G` satisfying `L * Lᵀ = G`. -/
@[expose]
noncomputable def choleskyLowerFactor {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    _root_.Matrix κ κ ℝ :=
  LDL.lower hG * _root_.Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hG i)

/-- Definitional formula for `PaperLib.Matrix.choleskyLowerFactor`. -/
theorem choleskyLowerFactor_def {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    choleskyLowerFactor hG =
      LDL.lower hG * _root_.Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hG i) :=
  rfl

/-- `PaperLib.Matrix.choleskyLowerFactor hG` is lower triangular. -/
theorem isLowerTriangular_choleskyLowerFactor {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    (choleskyLowerFactor hG).IsLowerTriangular :=
  (LDL.isLowerTriangular_lower hG).mul (blockTriangular_diagonal _)

/-- Every diagonal entry of `PaperLib.Matrix.choleskyLowerFactor hG` is strictly positive. -/
theorem choleskyLowerFactor_diag_pos {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) (i : κ) :
    0 < choleskyLowerFactor hG i i := by
  rw [choleskyLowerFactor_def, _root_.Matrix.mul_diagonal]
  simpa [LDL.lower_apply_diag hG i] using Real.sqrt_pos.mpr (LDL.diagEntries_pos hG i)

/-- Cholesky reconstruction identity:
`choleskyLowerFactor hG * (choleskyLowerFactor hG)ᵀ = G`. -/
theorem choleskyLowerFactor_mul_transpose {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    choleskyLowerFactor hG * (choleskyLowerFactor hG)ᵀ = G := by
  have hdsq : _root_.Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hG i)) *
      _root_.Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hG i)) = LDL.diag hG := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [LDL.diag, Real.mul_self_sqrt (LDL.diagEntries_pos hG i).le]
    · simp [LDL.diag, hij]
  calc choleskyLowerFactor hG * (choleskyLowerFactor hG)ᵀ
      = LDL.lower hG *
          (_root_.Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hG i)) *
            _root_.Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hG i))) *
          (LDL.lower hG)ᵀ := by
        simp only [choleskyLowerFactor_def, transpose_mul, _root_.Matrix.diagonal_transpose,
          _root_.Matrix.mul_assoc]
    _ = G := by
        rw [hdsq]
        simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hG

/-- Uniqueness characterization of `PaperLib.Matrix.choleskyLowerFactor hG` among lower-triangular
positive-diagonal matrices `L` satisfying `L * Lᵀ = G`. -/
theorem eq_choleskyLowerFactor_iff {G L : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    L = choleskyLowerFactor hG ↔
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = G := by
  constructor
  · rintro rfl
    exact ⟨isLowerTriangular_choleskyLowerFactor hG, choleskyLowerFactor_diag_pos hG,
      choleskyLowerFactor_mul_transpose hG⟩
  · rintro ⟨hLtri, hLpos, hLL⟩
    exact hLtri.eq_of_mul_transpose_self_eq (isLowerTriangular_choleskyLowerFactor hG)
      hLpos (choleskyLowerFactor_diag_pos hG)
      (hLL.trans (choleskyLowerFactor_mul_transpose hG).symm)

private lemma isUnit_det_choleskyLowerFactor {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    IsUnit (choleskyLowerFactor hG).det := by
  rw [det_of_isLowerTriangular (choleskyLowerFactor hG) (isLowerTriangular_choleskyLowerFactor hG),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (choleskyLowerFactor_diag_pos hG i).ne'

/-- Lower-triangular polynomial-chaos whitening matrix `W = L⁻¹`, where `L * Lᵀ = G` is
`PaperLib.Matrix.choleskyLowerFactor hG`, so `W⁻¹ * (W⁻¹)ᵀ = G` and `W * G * Wᵀ = 1`. -/
@[expose]
noncomputable def choleskyLowerWhiten {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    _root_.Matrix κ κ ℝ :=
  (choleskyLowerFactor hG)⁻¹

/-- Definitional formula for `PaperLib.Matrix.choleskyLowerWhiten`. -/
theorem choleskyLowerWhiten_def {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    choleskyLowerWhiten hG = (choleskyLowerFactor hG)⁻¹ :=
  rfl

/-- `PaperLib.Matrix.choleskyLowerWhiten hG` is invertible, with determinant a unit. -/
theorem isUnit_det_choleskyLowerWhiten {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    IsUnit (choleskyLowerWhiten hG).det := by
  have hL : IsUnit (choleskyLowerFactor hG).det := isUnit_det_choleskyLowerFactor hG
  rw [choleskyLowerWhiten_def, det_nonsing_inv, Ring.inverse_eq_inv']
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero hL.ne_zero)

/-- `PaperLib.Matrix.choleskyLowerWhiten hG` is lower triangular. -/
theorem isLowerTriangular_choleskyLowerWhiten {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    (choleskyLowerWhiten hG).IsLowerTriangular := by
  let _ : Invertible (choleskyLowerFactor hG) :=
    invertibleOfIsUnitDet (choleskyLowerFactor hG) (isUnit_det_choleskyLowerFactor hG)
  rw [choleskyLowerWhiten_def]
  exact blockTriangular_inv_of_blockTriangular (isLowerTriangular_choleskyLowerFactor hG)

/-- Every diagonal entry of `PaperLib.Matrix.choleskyLowerWhiten hG` is strictly positive. -/
theorem choleskyLowerWhiten_diag_pos {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) (i : κ) :
    0 < choleskyLowerWhiten hG i i := by
  have hWL : choleskyLowerWhiten hG * choleskyLowerFactor hG = 1 := by
    rw [choleskyLowerWhiten_def]
    exact nonsing_inv_mul _ (isUnit_det_choleskyLowerFactor hG)
  have hprod : 1 = choleskyLowerWhiten hG i i * choleskyLowerFactor hG i i := by
    have h1 := mul_apply_diag_of_isLowerTriangular (isLowerTriangular_choleskyLowerWhiten hG)
      (isLowerTriangular_choleskyLowerFactor hG) i
    rwa [hWL, one_apply_eq] at h1
  nlinarith [choleskyLowerFactor_diag_pos hG i]

/-- Inverse of `PaperLib.Matrix.choleskyLowerWhiten hG` recovers
`PaperLib.Matrix.choleskyLowerFactor hG`. -/
@[simp]
theorem inv_choleskyLowerWhiten {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    (choleskyLowerWhiten hG)⁻¹ = choleskyLowerFactor hG := by
  have hLdet := isUnit_det_choleskyLowerFactor hG
  rw [choleskyLowerWhiten_def, nonsing_inv_nonsing_inv _ hLdet]

/-- Whitening Cholesky equation `W⁻¹ * (W⁻¹)ᵀ = G`. -/
theorem choleskyLowerWhiten_inv_mul_inv_transpose {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    (choleskyLowerWhiten hG)⁻¹ * ((choleskyLowerWhiten hG)⁻¹)ᵀ = G := by
  rw [inv_choleskyLowerWhiten hG]
  exact choleskyLowerFactor_mul_transpose hG

/-- Exact sphering identity `W * G * Wᵀ = 1` for `W = PaperLib.Matrix.choleskyLowerWhiten hG`. -/
theorem choleskyLowerWhiten_mul_self_transpose {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    choleskyLowerWhiten hG * G * (choleskyLowerWhiten hG)ᵀ = 1 := by
  let L := choleskyLowerFactor hG
  have hLdet : IsUnit L.det := isUnit_det_choleskyLowerFactor hG
  have hLtdet : IsUnit Lᵀ.det := by simpa [det_transpose] using hLdet
  calc choleskyLowerWhiten hG * G * (choleskyLowerWhiten hG)ᵀ
      = L⁻¹ * (L * Lᵀ) * (L⁻¹)ᵀ := by
        rw [choleskyLowerWhiten_def, choleskyLowerFactor_mul_transpose hG]
    _ = (L⁻¹ * L) * (Lᵀ * (Lᵀ)⁻¹) := by
        rw [transpose_nonsing_inv]
        simp only [_root_.Matrix.mul_assoc]
    _ = 1 := by
        rw [nonsing_inv_mul _ hLdet, mul_nonsing_inv _ hLtdet, one_mul]

/-- Uniqueness characterization of `PaperLib.Matrix.choleskyLowerWhiten hG` among lower-triangular
positive-diagonal matrices `W` satisfying `W * G * Wᵀ = 1`. -/
theorem eq_choleskyLowerWhiten_iff {G W : _root_.Matrix κ κ ℝ} (hG : G.PosDef) :
    W = choleskyLowerWhiten hG ↔
      W.IsLowerTriangular ∧ (∀ i, 0 < W i i) ∧ W * G * Wᵀ = 1 := by
  constructor
  · rintro rfl
    exact ⟨isLowerTriangular_choleskyLowerWhiten hG, choleskyLowerWhiten_diag_pos hG,
      choleskyLowerWhiten_mul_self_transpose hG⟩
  · rintro ⟨hWtri, hWpos, hWGW⟩
    have hWdet : IsUnit W.det := by
      rw [det_of_isLowerTriangular W hWtri, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hWpos i).ne'
    let _ : Invertible W := invertibleOfIsUnitDet W hWdet
    let L := W⁻¹
    have hLtri : L.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hWtri
    have hLpos : ∀ i, 0 < L i i := fun i ↦ by
      have hp : (W * L) i i = W i i * L i i := mul_apply_diag_of_isLowerTriangular hWtri hLtri i
      rw [mul_nonsing_inv _ hWdet, one_apply_eq] at hp
      nlinarith [hWpos i]
    have hWtdet : IsUnit Wᵀ.det := by simpa [det_transpose] using hWdet
    have hLL : L * Lᵀ = G := by
      calc L * Lᵀ
          = W⁻¹ * (Wᵀ)⁻¹ := by rw [transpose_nonsing_inv]
        _ = W⁻¹ * (W * G * Wᵀ) * (Wᵀ)⁻¹ := by rw [hWGW, mul_one]
        _ = (W⁻¹ * W) * G * (Wᵀ * (Wᵀ)⁻¹) := by simp only [_root_.Matrix.mul_assoc]
        _ = G := by rw [nonsing_inv_mul _ hWdet, mul_nonsing_inv _ hWtdet, one_mul, mul_one]
    have hLeq : L = choleskyLowerFactor hG :=
      (eq_choleskyLowerFactor_iff hG).mpr ⟨hLtri, hLpos, hLL⟩
    have hW_eq : W = L⁻¹ := (nonsing_inv_nonsing_inv W hWdet).symm
    rw [hW_eq, hLeq, choleskyLowerWhiten_def]

/-- The first row of `choleskyLowerWhiten hG` at the least index `⊥` is the standard unit basis
vector at `⊥` whenever `G ⊥ ⊥ = 1`. -/
theorem choleskyLowerWhiten_bot_eq_single [OrderBot κ] {G : _root_.Matrix κ κ ℝ} (hG : G.PosDef)
    (hG0 : G ⊥ ⊥ = 1) (j : κ) : choleskyLowerWhiten hG ⊥ j = if j = ⊥ then 1 else 0 := by
  let L := choleskyLowerFactor hG
  let W := choleskyLowerWhiten hG
  have hLtri : L.IsLowerTriangular := isLowerTriangular_choleskyLowerFactor hG
  have hWtri : W.IsLowerTriangular := isLowerTriangular_choleskyLowerWhiten hG
  have hLLt : (L * Lᵀ) ⊥ ⊥ = L ⊥ ⊥ * L ⊥ ⊥ := by
    rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (⊥ : κ)]
    · simp [_root_.Matrix.transpose_apply]
    · intro k _ hk
      have hlt : (⊥ : κ) < k := bot_lt_iff_ne_bot.mpr hk
      have hLk : L (⊥ : κ) k = 0 := hLtri hlt
      rw [hLk, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ (⊥ : κ)) h
  have hL0sq : L ⊥ ⊥ * L ⊥ ⊥ = 1 := by
    rw [← hLLt, choleskyLowerFactor_mul_transpose hG, hG0]
  have hL0 : L ⊥ ⊥ = 1 := by
    have hpos : 0 < L ⊥ ⊥ := choleskyLowerFactor_diag_pos hG ⊥
    nlinarith
  have hWL0 : (W * L) ⊥ ⊥ = W ⊥ ⊥ * L ⊥ ⊥ :=
    mul_apply_diag_of_isLowerTriangular hWtri hLtri ⊥
  have hWL_one : (W * L) ⊥ ⊥ = 1 := by
    rw [show W * L = 1 from nonsing_inv_mul _ (isUnit_det_choleskyLowerFactor hG), one_apply_eq]
  have hW0 : W ⊥ ⊥ = 1 := by
    rw [hWL_one, hL0, mul_one] at hWL0
    exact hWL0.symm
  by_cases hj : j = ⊥
  · subst hj
    simpa using hW0
  · have hWj : W (⊥ : κ) j = 0 := hWtri (bot_lt_iff_ne_bot.mpr hj : (⊥ : κ) < j)
    simp [W, hj, hWj]

end LowerCholeskyWhitening

end PaperLib.Matrix

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section MomentGramAndWhitening

/-- Monomial/basis moment Gram matrix `(momentGram μ φ) i j = ∫ x, φ i x * φ j x ∂μ`. -/
@[expose]
noncomputable def momentGram {α κ : Type*} [MeasurableSpace α] (μ : Measure α) (φ : κ → α → ℝ) :
    _root_.Matrix κ κ ℝ :=
  _root_.Matrix.of fun i j ↦ ∫ x, φ i x * φ j x ∂μ

/-- Definitional formula for `PaperLib.MeasureTheory.momentGram`. -/
theorem momentGram_def {α κ : Type*} [MeasurableSpace α] (μ : Measure α) (φ : κ → α → ℝ) :
    momentGram μ φ = _root_.Matrix.of fun i j ↦ ∫ x, φ i x * φ j x ∂μ :=
  rfl

/-- Pointwise entry formula for `PaperLib.MeasureTheory.momentGram`. -/
@[grind =]
theorem momentGram_apply {α κ : Type*} [MeasurableSpace α] (μ : Measure α) (φ : κ → α → ℝ)
    (i j : κ) : momentGram μ φ i j = ∫ x, φ i x * φ j x ∂μ :=
  rfl

/-- Every `PaperLib.MeasureTheory.momentGram` matrix is symmetric. -/
theorem isSymm_momentGram {α κ : Type*} [MeasurableSpace α] (μ : Measure α) (φ : κ → α → ℝ) :
    (momentGram μ φ).IsSymm := by
  ext i j
  simp [momentGram_apply, mul_comm]

private lemma dotProduct_mulVec_momentGram {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {φ : κ → α → ℝ} (hφ : ∀ i, MemLp (φ i) 2 μ) (v : κ → ℝ) :
    v ⬝ᵥ (momentGram μ φ *ᵥ v) = ∫ x, (∑ i, v i * φ i x) ^ 2 ∂μ := by
  have hint_prod : ∀ i j : κ, Integrable (fun x ↦ v i * v j * (φ i x * φ j x)) μ :=
    fun i j ↦ ((hφ i).integrable_mul (hφ j)).const_mul (v i * v j)
  calc v ⬝ᵥ (momentGram μ φ *ᵥ v)
      = ∑ i, ∑ j, v i * v j * ∫ x, φ i x * φ j x ∂μ := by
        simp only [dotProduct, _root_.Matrix.mulVec, momentGram_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, ∫ x, v i * v j * (φ i x * φ j x) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]
    _ = ∑ i, ∫ x, ∑ j, v i * v j * (φ i x * φ j x) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_finsetSum _ fun j _ ↦ hint_prod i j]
    _ = ∫ x, ∑ i, ∑ j, v i * v j * (φ i x * φ j x) ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hint_prod i j]
    _ = ∫ x, (∑ i, v i * φ i x) ^ 2 ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- When every basis function `φ i` lies in `L²(μ)`, `momentGram μ φ` is positive semidefinite.
-/
theorem posSemidef_momentGram {α κ : Type*} [MeasurableSpace α] [Finite κ] {μ : Measure α}
    {φ : κ → α → ℝ} (hφ : ∀ i, MemLp (φ i) 2 μ) : (momentGram μ φ).PosSemidef := by
  let _ := Fintype.ofFinite κ
  refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (_root_.Matrix.isHermitian_iff_isSymm.mpr (isSymm_momentGram μ φ)) fun v ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_mulVec_momentGram hφ]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- `momentGram μ φ` is positive definite if and only if no nontrivial real linear combination of
`φ` vanishes `μ`-almost everywhere. -/
theorem posDef_momentGram_iff {α κ : Type*} [MeasurableSpace α] [Fintype κ] {μ : Measure α}
    {φ : κ → α → ℝ} (hφ : ∀ i, MemLp (φ i) 2 μ) :
    (momentGram μ φ).PosDef ↔
      ∀ v : κ → ℝ, (fun x ↦ ∑ i, v i * φ i x) =ᵐ[μ] 0 → v = 0 := by
  constructor
  · intro hG v hv
    by_contra hne
    have hpos := hG.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    rw [dotProduct_mulVec_momentGram hφ] at hpos
    have hzero : (fun x ↦ (∑ i, v i * φ i x) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hv] with x hx
      simp [hx]
    rw [integral_congr_ae hzero] at hpos
    simp at hpos
  · intro hlin
    refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos
      (_root_.Matrix.isHermitian_iff_isSymm.mpr (isSymm_momentGram μ φ)) fun v hv ↦ ?_
    simp only [star_trivial]
    rw [dotProduct_mulVec_momentGram hφ]
    have hmem : MemLp (fun x ↦ ∑ i, v i * φ i x) 2 μ := by
      convert memLp_finsetSum' Finset.univ fun i _ ↦ (hφ i).const_mul (v i) using 1
      ext x
      simp
    have hsq_int : Integrable (fun x ↦ (∑ i, v i * φ i x) ^ 2) μ :=
      hmem.integrable_sq
    have hnn : 0 ≤ᵐ[μ] fun x ↦ (∑ i, v i * φ i x) ^ 2 := ae_of_all _ fun x ↦ sq_nonneg _
    have hne0 : ∫ x, (∑ i, v i * φ i x) ^ 2 ∂μ ≠ 0 := by
      intro heq
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hsq_int).mp heq
      have hae1 : (fun x ↦ ∑ i, v i * φ i x) =ᵐ[μ] 0 := by
        filter_upwards [hae] with x hx
        exact sq_eq_zero_iff.mp hx
      exact hv (hlin v hae1)
    exact lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg _) hne0.symm

/-- Measure-consistent orthonormal family obtained by applying the lower-triangular Cholesky
whitening matrix `PaperLib.Matrix.choleskyLowerWhiten hG` to `φ : κ → α → ℝ`. -/
@[expose]
noncomputable def whitenedFamily {α κ : Type*} [MeasurableSpace α] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : Measure α) (φ : κ → α → ℝ)
    (hG : (momentGram μ φ).PosDef) (i : κ) (x : α) : ℝ :=
  ∑ j, PaperLib.Matrix.choleskyLowerWhiten hG i j * φ j x

/-- Definitional formula for `PaperLib.MeasureTheory.whitenedFamily`. -/
theorem whitenedFamily_def {α κ : Type*} [MeasurableSpace α] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : Measure α) (φ : κ → α → ℝ)
    (hG : (momentGram μ φ).PosDef) (i : κ) :
    whitenedFamily μ φ hG i = fun x ↦ ∑ j, PaperLib.Matrix.choleskyLowerWhiten hG i j * φ j x :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.whitenedFamily`. -/
@[grind =]
theorem whitenedFamily_apply {α κ : Type*} [MeasurableSpace α] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : Measure α) (φ : κ → α → ℝ)
    (hG : (momentGram μ φ).PosDef) (i : κ) (x : α) :
    whitenedFamily μ φ hG i x = ∑ j, PaperLib.Matrix.choleskyLowerWhiten hG i j * φ j x :=
  rfl

private lemma coeFn_sum_smul_lp {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) {f : κ → Lp ℝ 2 μ} (c : κ → ℝ) :
    ⇑(∑ j, c j • f j) =ᵐ[μ] fun x ↦ ∑ j, c j * f j x := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • f j) (∑ k ∈ s, c k • f k),
      Lp.coeFn_smul (c j) (f j), ih] with x hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum]

section WhitenedProperties

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [LinearOrder κ]
  [LocallyFiniteOrderBot κ] {μ : Measure α} {φ : κ → α → ℝ}

/-- Every whitened basis function belongs to `L²(μ)` when each `φ j` does. -/
theorem memLp_whitenedFamily (hφ : ∀ j, MemLp (φ j) 2 μ) (hG : (momentGram μ φ).PosDef)
    (i : κ) : MemLp (whitenedFamily μ φ hG i) 2 μ := by
  have hsum : whitenedFamily μ φ hG i =
      ∑ j, fun x ↦ PaperLib.Matrix.choleskyLowerWhiten hG i j * φ j x := by
    ext x
    simp [whitenedFamily_apply]
  rw [hsum]
  exact memLp_finsetSum' _ fun j _ ↦ (hφ j).const_mul _

/-- Orthonormality in integral form: `∫ x, ψ i x * ψ k x ∂μ = if i = k then 1 else 0`. -/
theorem integral_whitenedFamily_mul (hφ : ∀ j, MemLp (φ j) 2 μ)
    (hG : (momentGram μ φ).PosDef) (i k : κ) :
    ∫ x, whitenedFamily μ φ hG i x * whitenedFamily μ φ hG k x ∂μ = if i = k then 1 else 0 := by
  classical
  let W := PaperLib.Matrix.choleskyLowerWhiten hG
  have hint : ∀ j l : κ, Integrable (fun x ↦ W i j * W k l * (φ j x * φ l x)) μ :=
    fun j l ↦ ((hφ j).integrable_mul (hφ l)).const_mul _
  have hexp : (fun x ↦ whitenedFamily μ φ hG i x * whitenedFamily μ φ hG k x) =
      fun x ↦ ∑ j, ∑ l, W i j * W k l * (φ j x * φ l x) := by
    ext x
    simp only [whitenedFamily_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [W]
    ring
  rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint j l]
  have hsum : (∑ j, ∫ x, ∑ l, W i j * W k l * (φ j x * φ l x) ∂μ) =
      ∑ j, ∑ l, W i j * momentGram μ φ j l * (Wᵀ) l k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint j l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, momentGram_apply, _root_.Matrix.transpose_apply]
    ring
  rw [hsum]
  have hmat : (∑ j, ∑ l, W i j * momentGram μ φ j l * (Wᵀ) l k) =
      (W * momentGram μ φ * Wᵀ) i k := by
    rw [_root_.Matrix.mul_apply]
    simp_rw [_root_.Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hmat, PaperLib.Matrix.choleskyLowerWhiten_mul_self_transpose hG]
  simp [_root_.Matrix.one_apply]

/-- Orthonormality of `PaperLib.MeasureTheory.whitenedFamily` as vectors in `Lp ℝ 2 μ`. -/
theorem orthonormal_whitenedFamilyLp (hφ : ∀ j, MemLp (φ j) 2 μ)
    (hG : (momentGram μ φ).PosDef) :
    Orthonormal ℝ (fun i ↦ (memLp_whitenedFamily hφ hG i).toLp _) := by
  classical
  rw [orthonormal_iff_ite]
  intro i k
  rw [_root_.MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ inner ℝ (((memLp_whitenedFamily hφ hG i).toLp _) x)
      (((memLp_whitenedFamily hφ hG k).toLp _) x)) =ᵐ[μ]
      fun x ↦ whitenedFamily μ φ hG i x * whitenedFamily μ φ hG k x := by
    filter_upwards [(memLp_whitenedFamily hφ hG i).coeFn_toLp,
      (memLp_whitenedFamily hφ hG k).coeFn_toLp] with x hi hk
    rw [hi, hk, Real.inner_apply]
  rw [integral_congr_ae hae, integral_whitenedFamily_mul hφ hG i k]

/-- When `[IsProbabilityMeasure μ]`, `[OrderBot κ]`, and `φ ⊥ = 1`, the zeroth whitened polynomial
is identically `1`. -/
theorem whitenedFamily_bot_eq_one [IsProbabilityMeasure μ] [OrderBot κ]
    (hG : (momentGram μ φ).PosDef) (hbot : ∀ x, φ ⊥ x = 1) (x : α) :
    whitenedFamily μ φ hG ⊥ x = 1 := by
  have hG0 : momentGram μ φ ⊥ ⊥ = 1 := by
    simp [momentGram_apply, hbot]
  rw [whitenedFamily_apply]
  rw [Finset.sum_eq_single (⊥ : κ)]
  · simp [PaperLib.Matrix.choleskyLowerWhiten_bot_eq_single hG hG0 ⊥, hbot x]
  · intro j _ hj
    simp [PaperLib.Matrix.choleskyLowerWhiten_bot_eq_single hG hG0 j, hj]
  · exact fun h ↦ absurd (Finset.mem_univ (⊥ : κ)) h

/-- First-moment property of `PaperLib.MeasureTheory.whitenedFamily`: under
`[IsProbabilityMeasure μ]`, `[OrderBot κ]`, and `φ ⊥ = 1`,
`∫ x, ψ i x ∂μ = if i = ⊥ then 1 else 0`. -/
theorem integral_whitenedFamily [IsProbabilityMeasure μ] [OrderBot κ]
    (hφ : ∀ j, MemLp (φ j) 2 μ) (hG : (momentGram μ φ).PosDef) (hbot : ∀ x, φ ⊥ x = 1)
    (i : κ) : ∫ x, whitenedFamily μ φ hG i x ∂μ = if i = ⊥ then 1 else 0 := by
  have hmul : (fun x ↦ whitenedFamily μ φ hG i x) =
      fun x ↦ whitenedFamily μ φ hG i x * whitenedFamily μ φ hG ⊥ x := by
    ext x
    rw [whitenedFamily_bot_eq_one hG hbot x, mul_one]
  rw [hmul]
  exact integral_whitenedFamily_mul hφ hG i ⊥

/-- Because `PaperLib.Matrix.choleskyLowerWhiten hG` is invertible, the whitened `L²(μ)` family
spans the exact same finite-dimensional subspace as the original family `φ`. -/
theorem span_whitenedFamilyLp_eq (hφ : ∀ j, MemLp (φ j) 2 μ) (hG : (momentGram μ φ).PosDef) :
    Submodule.span ℝ (Set.range fun i ↦ (memLp_whitenedFamily hφ hG i).toLp _) =
      Submodule.span ℝ (Set.range fun j ↦ (hφ j).toLp _) := by
  classical
  let ψLp : κ → Lp ℝ 2 μ := fun i ↦ (memLp_whitenedFamily hφ hG i).toLp _
  let φLp : κ → Lp ℝ 2 μ := fun j ↦ (hφ j).toLp _
  let W := PaperLib.Matrix.choleskyLowerWhiten hG
  let L := PaperLib.Matrix.choleskyLowerFactor hG
  have hψ_eq : ∀ i, ψLp i = ∑ j, W i j • φLp j := fun i ↦ by
    apply Lp.ext
    have hsum_ae : ⇑(∑ j, W i j • φLp j) =ᵐ[μ] fun x ↦ ∑ j, W i j * φ j x := by
      have h1 := coeFn_sum_smul_lp μ (f := φLp) (W i)
      have hall : ∀ᵐ x ∂μ, ∀ j, φLp j x = φ j x :=
        ae_all_iff.mpr fun j ↦ (hφ j).coeFn_toLp
      filter_upwards [h1, hall] with x hx1 hxall
      rw [hx1]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (W i j * ·) (hxall j)
    filter_upwards [(memLp_whitenedFamily hφ hG i).coeFn_toLp, hsum_ae] with x h1 h2
    rw [h1, h2, whitenedFamily_apply]
  have hLW : L * W = 1 :=
    _root_.Matrix.mul_nonsing_inv L (PaperLib.Matrix.isUnit_det_choleskyLowerFactor hG)
  have hφ_eq : ∀ j, φLp j = ∑ i, L j i • ψLp i := fun j ↦ by
    have hcalc : ∑ i, L j i • ψLp i = ∑ i, L j i • ∑ l, W i l • φLp l := by
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (L j i • ·) (hψ_eq i)
    rw [hcalc]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ l, (∑ i, (L j i * W i l) • φLp l) = if l = j then φLp j else 0 := fun l ↦ by
      rw [← Finset.sum_smul]
      have hmul : ∑ i, L j i * W i l = (L * W) j l := rfl
      rw [hmul, hLW, _root_.Matrix.one_apply]
      by_cases hlj : l = j
      · subst hlj; simp
      · have hjl : j ≠ l := Ne.symm hlj
        simp [hlj, hjl]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    change ψLp i ∈ _
    rw [hψ_eq i]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    change φLp j ∈ _
    rw [hφ_eq j]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end WhitenedProperties

end MomentGramAndWhitening

end PaperLib.MeasureTheory

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section WhitenedPolynomials

/-- Algebraic multivariate polynomial family obtained by Cholesky-whitening the monomial vector
indexed by `e : κ → ι →₀ ℕ`. -/
@[expose]
noncomputable def whitenedPolyFamily {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : _root_.MeasureTheory.Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (PaperLib.MeasureTheory.momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef) (i : κ) :
    _root_.MvPolynomial ι ℝ :=
  ∑ j, PaperLib.Matrix.choleskyLowerWhiten hG i j • monomial (e j) (1 : ℝ)

/-- Definitional formula for `PaperLib.MvPolynomial.whitenedPolyFamily`. -/
theorem whitenedPolyFamily_def {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : _root_.MeasureTheory.Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (PaperLib.MeasureTheory.momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef) (i : κ) :
    whitenedPolyFamily μ e hG i =
      ∑ j, PaperLib.Matrix.choleskyLowerWhiten hG i j • monomial (e j) (1 : ℝ) :=
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.whitenedPolyFamily` agrees everywhere with
`PaperLib.MeasureTheory.whitenedFamily` on monomials. -/
theorem eval_whitenedPolyFamily {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : _root_.MeasureTheory.Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (PaperLib.MeasureTheory.momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef) (i : κ)
    (x : ι → ℝ) :
    eval x (whitenedPolyFamily μ e hG i) =
      PaperLib.MeasureTheory.whitenedFamily μ (fun j y ↦ ∏ d, y d ^ e j d) hG i x := by
  rw [whitenedPolyFamily_def, PaperLib.MeasureTheory.whitenedFamily_apply]
  simp only [map_sum, smul_eval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial, one_mul, _root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]

/-- Each `PaperLib.MvPolynomial.whitenedPolyFamily` polynomial lies in the submodule spanned by
the monomials `monomial (e j) 1`. -/
theorem whitenedPolyFamily_mem_span {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (μ : _root_.MeasureTheory.Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (PaperLib.MeasureTheory.momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef) (i : κ) :
    whitenedPolyFamily μ e hG i ∈
      Submodule.span ℝ (Set.range fun j ↦ monomial (e j) (1 : ℝ)) := by
  rw [whitenedPolyFamily_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end WhitenedPolynomials

end PaperLib.MvPolynomial

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ZeroSetNullityAndPosDef

private lemma volume_setOf_mvPolynomial_fin_eval_eq_zero :
    ∀ {n : ℕ} (p : _root_.MvPolynomial (Fin n) ℝ), p ≠ 0 →
      volume {x : Fin n → ℝ | _root_.MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have hset : {x : Fin 0 → ℝ | _root_.MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hx0 : x = Fin.elim0 := funext fun i ↦ i.elim0
      have hpC : p = _root_.MvPolynomial.C (p.coeff 0) := by
        ext α
        have hα : α = 0 := by ext i; exact i.elim0
        subst hα
        simp [_root_.MvPolynomial.coeff_C]
      have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp (by rw [hpC, h, map_zero])
      rw [hx0, hpC, _root_.MvPolynomial.eval_C]
      exact hc0
    rw [hset, measure_empty]
  | n + 1, p, hp => by
    let q := _root_.MvPolynomial.finSuccEquiv ℝ n p
    have hq0 : q ≠ 0 :=
      fun h ↦ hp ((_root_.MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [q] using h))
    have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hih : volume {s : Fin n → ℝ | _root_.MvPolynomial.eval s q.leadingCoeff = 0} = 0 :=
      volume_setOf_mvPolynomial_fin_eval_eq_zero q.leadingCoeff hlc0
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0
    let S : Set (Fin (n + 1) → ℝ) := {x | _root_.MvPolynomial.eval x p = 0}
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun (_root_.MvPolynomial.continuous_eval p).measurable measurable_const
    have he_symm_apply : ∀ y : ℝ, ∀ s : Fin n → ℝ, e.symm (y, s) = Fin.cons y s :=
      fun y s ↦ Fin.insertNth_zero' y s
    have hS_eq : volume S = (volume.prod volume) (e.symm ⁻¹' S) := by
      rw [← he_mp.symm.map_eq, Measure.map_apply e.symm.measurable hSm]
    rw [show {x : Fin (n + 1) → ℝ | _root_.MvPolynomial.eval x p = 0} = S from rfl, hS_eq,
      Measure.prod_apply_symm (e.symm.measurable hSm)]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_right (e.symm.measurable hSm))).mpr ?_
    have hae : ∀ᵐ s : Fin n → ℝ ∂volume, _root_.MvPolynomial.eval s q.leadingCoeff ≠ 0 := by
      simpa only [ae_iff, not_not] using hih
    filter_upwards [hae] with s hs
    have hcoeff_ne : (Polynomial.map (_root_.MvPolynomial.eval s) q).coeff q.natDegree ≠ 0 := by
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
      exact hs
    have hpoly_ne : Polynomial.map (_root_.MvPolynomial.eval s) q ≠ 0 :=
      fun h0 ↦ hcoeff_ne (by simp [h0])
    have hsub : ((fun y : ℝ ↦ (y, s)) ⁻¹' (e.symm ⁻¹' S)) ⊆
        ((Polynomial.map (_root_.MvPolynomial.eval s) q).roots.toFinset : Set ℝ) := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, he_symm_apply, S] at hy
      rw [_root_.MvPolynomial.eval_eq_eval_mv_eval'] at hy
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot.def]
      exact hy
    exact measure_mono_null hsub ((Polynomial.roots _).toFinset.finite_toSet.measure_zero volume)

/-- Every nonzero multivariate real polynomial on a finite product `ι → ℝ` vanishes on a set of
Lebesgue measure zero. -/
theorem volume_setOf_mvPolynomial_eval_eq_zero {ι : Type*} [Fintype ι]
    (p : _root_.MvPolynomial ι ℝ) (hp : p ≠ 0) :
    volume {x : ι → ℝ | _root_.MvPolynomial.eval x p = 0} = 0 := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ
  have he_mp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ
  let q : _root_.MvPolynomial (Fin (Fintype.card ι)) ℝ := _root_.MvPolynomial.rename σ p
  have hq : q ≠ 0 :=
    fun h0 ↦ hp (_root_.MvPolynomial.rename_injective σ σ.injective (by simpa [q] using h0))
  have he_pre : {x : ι → ℝ | _root_.MvPolynomial.eval x p = 0} =
      e ⁻¹' {y : Fin (Fintype.card ι) → ℝ | _root_.MvPolynomial.eval y q = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, q, _root_.MvPolynomial.eval_rename]
    have hcomp : ((e x : Fin (Fintype.card ι) → ℝ) ∘ σ) = x := by
      ext i
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hcomp]
  rw [he_pre, he_mp.measure_preimage]
  · exact volume_setOf_mvPolynomial_fin_eval_eq_zero q hq
  · exact (measurableSet_eq_fun (_root_.MvPolynomial.continuous_eval q).measurable
      measurable_const).nullMeasurableSet

/-- For any nonzero Borel measure `μ` on `ι → ℝ` that is absolutely continuous with respect to
Lebesgue measure (`μ ≪ volume`), a multivariate polynomial vanishes `μ`-almost everywhere iff it
is the zero polynomial. -/
theorem mvPolynomial_eval_eq_zero_ae_iff {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hμ_ne : μ ≠ 0) (hμ_ac : μ ≪ volume) (p : _root_.MvPolynomial ι ℝ) :
    (fun x ↦ _root_.MvPolynomial.eval x p) =ᵐ[μ] 0 ↔ p = 0 := by
  constructor
  · intro hae
    by_contra hp
    have hvol : volume {x : ι → ℝ | _root_.MvPolynomial.eval x p = 0} = 0 :=
      volume_setOf_mvPolynomial_eval_eq_zero p hp
    have hμ_null : μ {x : ι → ℝ | _root_.MvPolynomial.eval x p = 0} = 0 := hμ_ac hvol
    have hμ_compl : μ {x : ι → ℝ | _root_.MvPolynomial.eval x p = 0}ᶜ = 0 := by
      have hae' : ∀ᵐ x ∂μ, _root_.MvPolynomial.eval x p = 0 := hae.mono fun _ hx ↦ hx
      simpa only [ae_iff, Set.compl_ofPred] using hae'
    have huniv : μ Set.univ = 0 := by
      rw [← Set.union_compl_self {x : ι → ℝ | _root_.MvPolynomial.eval x p = 0}]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hμ_null, hμ_compl, add_zero]))
        bot_le
    exact hμ_ne (Measure.measure_univ_eq_zero.mp huniv)
  · rintro rfl
    exact ae_of_all _ fun _ ↦ map_zero _

/-- **Positive definiteness of monomial moment Gram matrices.** Whenever `μ ≠ 0`, `μ ≪ volume`,
`e : κ → ι →₀ ℕ` is injective, and every monomial `x ↦ ∏ d, x d ^ e j d` lies in `L²(μ)`, the
monomial moment Gram matrix `momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)` is strictly positive
definite. -/
theorem posDef_momentGram_monomial {ι κ : Type*} [Fintype ι] [Finite κ]
    {μ : Measure (ι → ℝ)} (hμ_ne : μ ≠ 0) (hμ_ac : μ ≪ volume)
    (e : κ → ι →₀ ℕ) (he : Function.Injective e)
    (hmem : ∀ j, MemLp (fun x : ι → ℝ ↦ ∏ d, x d ^ e j d) 2 μ) :
    (momentGram μ (fun j (x : ι → ℝ) ↦ ∏ d, x d ^ e j d)).PosDef := by
  classical
  let _ := Fintype.ofFinite κ
  rw [posDef_momentGram_iff hmem]
  intro v hv_ae
  let p : _root_.MvPolynomial ι ℝ := ∑ j, v j • _root_.MvPolynomial.monomial (e j) (1 : ℝ)
  have hp_eval : ∀ x : ι → ℝ, _root_.MvPolynomial.eval x p = ∑ j, v j * ∏ d, x d ^ e j d := by
    intro x
    simp only [p, map_sum, _root_.MvPolynomial.smul_eval, _root_.MvPolynomial.eval_monomial,
      one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hp_ae : (fun x ↦ _root_.MvPolynomial.eval x p) =ᵐ[μ] 0 :=
    Filter.EventuallyEq.trans (ae_of_all _ fun x ↦ hp_eval x) hv_ae
  have hp0 : p = 0 := (mvPolynomial_eval_eq_zero_ae_iff hμ_ne hμ_ac p).mp hp_ae
  have hli := PaperLib.MvPolynomial.linearIndependent_monomial_one e he
  exact funext (Fintype.linearIndependent_iff.mp hli v hp0)

/-- Non-vacuity and sharpness witnesses for `PaperLib.MeasureTheory.posDef_momentGram_monomial`:
on the unit square `[0, 1]²` with Lebesgue measure, the linear monomials `(1, x₀, x₁)` have a
positive-definite moment Gram matrix, whereas for the Dirac measure at `0`, the same Gram matrix
is singular (not positive definite). -/
theorem posDef_momentGram_unitSquare_and_not_dirac :
    let μsq : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
    let φ : Fin 3 → (Fin 2 → ℝ) → ℝ := fun
      | 0, _ => 1
      | 1, x => x 0
      | 2, x => x 1
    (momentGram μsq φ).PosDef ∧ ¬ (momentGram (Measure.dirac (0 : Fin 2 → ℝ)) φ).PosDef := by
  intro μsq φ
  have hsq1 : μsq (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.pi_pi]
    simp [Measure.restrict_apply measurableSet_Icc]
  have huniv : μsq Set.univ = 1 := by
    have hpi : (Set.univ.pi fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
    rw [← hpi, Measure.pi_pi]
    simp
  have hμ_ne : μsq ≠ 0 := by
    intro h0
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at hsq1
    exact zero_ne_one hsq1
  have hμ_ac : μsq ≪ volume := by
    rw [show μsq = (volume : Measure (Fin 2 → ℝ)).restrict
      (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) from
      (Measure.restrict_pi_pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (fun _ ↦ Set.Icc (0 : ℝ) 1)).symm]
    exact Measure.restrict_le_self.absolutelyContinuous
  let e : Fin 3 → (Fin 2 →₀ ℕ) := fun
    | 0 => 0
    | 1 => _root_.Finsupp.single 0 1
    | 2 => _root_.Finsupp.single 1 1
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [e, _root_.Finsupp.ext_iff, _root_.Finsupp.single_apply,
        _root_.Finsupp.coe_zero, Pi.zero_apply] at hab
    all_goals first | rfl | (have h0 := hab 0; have h1 := hab 1; simp at h0 h1)
  have hφ_eq : φ = fun j (x : Fin 2 → ℝ) ↦ ∏ d, x d ^ e j d := by
    ext j x
    fin_cases j <;> simp [φ, e, Fin.prod_univ_two]
  have hmem : ∀ j, MemLp (fun x : Fin 2 → ℝ ↦ ∏ d, x d ^ e j d) 2 μsq := by
    intro j
    have hφ_j : (fun x : Fin 2 → ℝ ↦ ∏ d, x d ^ e j d) = φ j := congrFun hφ_eq.symm j
    rw [hφ_j]
    have hconst : ∀ᵐ x ∂μsq, |φ j x| ≤ 1 := by
      have hset : μsq (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        have hm : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        rw [measure_compl hm (by rw [hsq1]; exact ENNReal.one_ne_top), huniv, hsq1, tsub_self]
      filter_upwards [ae_iff.mpr hset] with x hx
      have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
      have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
      fin_cases j
      · simp [φ]
      · exact abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩
      · exact abs_le.mpr ⟨by linarith [hx1.1], hx1.2⟩
    have hfin : IsFiniteMeasure μsq := ⟨by simp [huniv]⟩
    have hmeas : AEStronglyMeasurable (φ j) μsq := by
      fin_cases j
      · exact continuous_const.aestronglyMeasurable
      · exact (continuous_apply 0).aestronglyMeasurable
      · exact (continuous_apply 1).aestronglyMeasurable
    exact MemLp.of_bound hmeas 1 (hconst.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  refine ⟨?_, ?_⟩
  · rw [hφ_eq]
    exact posDef_momentGram_monomial hμ_ne hμ_ac e he hmem
  · intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1, 0]) (by
      intro h0
      have h1 := congrFun h0 1
      simp at h1)
    have hm : ∀ i j, momentGram (Measure.dirac (0 : Fin 2 → ℝ)) φ i j = φ i 0 * φ j 0 := by
      intro i j
      rw [momentGram_apply, integral_dirac]
    simp only [star_trivial, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm, φ] at hpos
    norm_num at hpos

end ZeroSetNullityAndPosDef

end PaperLib.MeasureTheory

