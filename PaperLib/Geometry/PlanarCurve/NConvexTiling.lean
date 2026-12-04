module

public import PaperLib.Topology.EMetricSpace.RectifiableCurve
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Matrix Curve-Length Bounds and `n`-Convex Curves

Quantitative planar rectifiability and convexity infrastructure in `EuclideanSpace ℝ (Fin 2)` on
top of `PaperLib.Topology.EMetricSpace.RectifiableCurve`:

1. **Planar matrix curve-length bounds**: Frobenius determinant and operator-norm bounds,
   curve-length and `1`-Hausdorff measure bounds for linear and orthogonal-column maps, and
   exact rank-1 Hausdorff trace and parametric length relations.
2. **`n`-convex planar curves**: `Geometry.IsConvexCurveArc` and `Geometry.IsNConvexCurve` with
   affine/linear invariance, concatenation, and epigraph/hypograph `1`-convexity.
3. **Coordinate monotonicity on convex arcs**: subdivision of a continuous injective convex arc
   into at most `5` subintervals on which both Cartesian coordinates are monotone, giving
   rectifiability.

## Main declarations

* `Geometry.sqrt_two_mul_abs_det_le_frobeniusNorm`,
  `Geometry.norm_toEuclideanLin_apply_le_frobeniusNorm`,
  `Geometry.curveLength_comp_matrix_le_frobeniusNorm`,
  `Geometry.curveLength_comp_matrix_orthogonal`,
  `Geometry.hausdorffMeasure_image_matrix_orthogonal`,
  `Geometry.toReal_hausdorffMeasure_image_matrix_rankOne`,
  `Geometry.projLength_le_curveLength_comp_matrix_rankOne`,
  `Geometry.curveLength_comp_matrix_rankOne_eq_of_monotoneOn`,
  `Geometry.curveLength_comp_matrix_rankOne_eq_of_antitoneOn`
* `Geometry.IsConvexCurveArc`, `Geometry.IsNConvexCurve`,
  `Geometry.isNConvexCurve_one_of_convexOn`, `Geometry.isNConvexCurve_one_of_concaveOn`,
  `Geometry.isNConvexCurve_one_swap_of_convexOn`, `Geometry.isNConvexCurve_one_swap_of_concaveOn`
* `Geometry.exists_subdivision_coord_monotone_of_isConvexCurveArc`,
  `Geometry.isRectifiableCurve_domRestrict_of_isConvexCurveArc`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Geometry

/-! ### Part 1: Planar Matrix Curve-Length Bounds -/

section MatrixBounds

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo]; ring

private lemma frobeniusNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]

/-- Under the Frobenius norm, every `2 × 2` real matrix `A` satisfies `√(2 |det A|) ≤ ‖A‖`. -/
theorem sqrt_two_mul_abs_det_le_frobeniusNorm (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt (2 * |A.det|) ≤ ‖A‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg A, ?_⟩
  rw [frobeniusNorm_sq_eq_sum, Matrix.det_fin_two]; simp only [Fin.sum_univ_two]
  have h1 : 2 * |A 0 0 * A 1 1 - A 0 1 * A 1 0| ≤
      2 * (|A 0 0| * |A 1 1| + |A 0 1| * |A 1 0|) := by
    gcongr; simpa [abs_mul] using abs_sub (A 0 0 * A 1 1) (A 0 1 * A 1 0)
  have h2 : 2 * |A 0 0| * |A 1 1| ≤ A 0 0 ^ 2 + A 1 1 ^ 2 := by
    nlinarith [sq_nonneg (|A 0 0| - |A 1 1|), sq_abs (A 0 0), sq_abs (A 1 1)]
  have h3 : 2 * |A 0 1| * |A 1 0| ≤ A 0 1 ^ 2 + A 1 0 ^ 2 := by
    nlinarith [sq_nonneg (|A 0 1| - |A 1 0|), sq_abs (A 0 1), sq_abs (A 1 0)]
  linarith

/-- Frobenius operator-norm bound: `‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖`. -/
theorem norm_toEuclideanLin_apply_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x)), mul_pow,
    frobeniusNorm_sq_eq_sum]
  have hxsq : ‖x‖ ^ 2 = ∑ j : n, x j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  have hAxsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        sq]
  rw [hAxsq, hxsq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (A i) x

/-- Every real matrix `A` induces a `‖A‖₊`-Lipschitz linear map `Matrix.toEuclideanLin A`. -/
theorem lipschitzWith_toEuclideanLin_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    LipschitzWith ‖A‖₊ (Matrix.toEuclideanLin A) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, coe_nnNorm]
  exact norm_toEuclideanLin_apply_le_frobeniusNorm A (x - y)

/-- Postcomposing a curve on `[a, b]` with `Matrix.toEuclideanLin A` scales its `curveLength` by
at most `ENNReal.ofReal ‖A‖` (Frobenius norm). -/
theorem curveLength_comp_matrix_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (a b : ℝ) (β : ℝ → EuclideanSpace ℝ n) :
    curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) ≤
      ENNReal.ofReal ‖A‖ * curveLength ((Icc a b).domRestrict β) := by
  have hlip := (lipschitzWith_toEuclideanLin_frobeniusNorm A).curveLength_comp_le
    ((Icc a b).domRestrict β)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hlip
  exact hlip

/-- Postcomposing a planar set `s` with `Matrix.toEuclideanLin A` scales its `1`-dimensional
Hausdorff measure by at most `ENNReal.ofReal ‖A‖` (Frobenius norm). -/
theorem hausdorffMeasure_image_matrix_le_frobeniusNorm (A : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μH[1] (Matrix.toEuclideanLin A '' s) ≤ ENNReal.ofReal ‖A‖ * μH[1] s := by
  have hle := (lipschitzWith_toEuclideanLin_frobeniusNorm A).hausdorffMeasure_image_le zero_le_one s
  rw [ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle; exact hle

/-- Norm bounds for a `2 × 2` matrix with orthogonal image basis vectors `A e₀ ⊥ A e₁`. -/
theorem norm_toEuclideanLin_of_orthogonal (A : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : ⟪Matrix.toEuclideanLin A (EuclideanSpace.single 0 1),
      Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)⟫ = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    min ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
        ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖ * ‖x‖ ≤
        ‖Matrix.toEuclideanLin A x‖ ∧
      ‖Matrix.toEuclideanLin A x‖ ≤
        max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
          ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖ * ‖x‖ := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : x = x 0 • e₀ + x 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  have hAx_sq : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      x 0 ^ 2 * ‖Matrix.toEuclideanLin A e₀‖ ^ 2 +
        x 1 ^ 2 * ‖Matrix.toEuclideanLin A e₁‖ ^ 2 := by
    have hAx : Matrix.toEuclideanLin A x =
        x 0 • Matrix.toEuclideanLin A e₀ + x 1 • Matrix.toEuclideanLin A e₁ := by
      conv_lhs => rw [hx]; simp
    rw [hAx, norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  set mA := min ‖Matrix.toEuclideanLin A e₀‖ ‖Matrix.toEuclideanLin A e₁‖
  set MA := max ‖Matrix.toEuclideanLin A e₀‖ ‖Matrix.toEuclideanLin A e₁‖
  have hm_nn : 0 ≤ mA := le_min (norm_nonneg _) (norm_nonneg _)
  have hM_nn : 0 ≤ MA := le_max_of_le_left (norm_nonneg _)
  constructor
  · rw [← sq_le_sq₀ (mul_nonneg hm_nn (norm_nonneg x)) (norm_nonneg _), mul_pow, hAx_sq,
      norm_sq_finTwo x]
    have h0 := sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin A e₀)])
      (min_le_left ‖Matrix.toEuclideanLin A e₀‖ ‖Matrix.toEuclideanLin A e₁‖)
    have h1 := sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin A e₁)])
      (min_le_right ‖Matrix.toEuclideanLin A e₀‖ ‖Matrix.toEuclideanLin A e₁‖)
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg x)), mul_pow, hAx_sq,
      norm_sq_finTwo x]
    have h0 := sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin A e₀)])
      (le_max_left ‖Matrix.toEuclideanLin A e₀‖ ‖Matrix.toEuclideanLin A e₁‖)
    have h1 := sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin A e₁)])
      (le_max_right ‖Matrix.toEuclideanLin A e₀‖ ‖Matrix.toEuclideanLin A e₁‖)
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma lipschitzWith_of_orthogonal (A : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : ⟪Matrix.toEuclideanLin A (EuclideanSpace.single 0 1),
      Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)⟫ = 0) :
    LipschitzWith (max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
      ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖).toNNReal
      (Matrix.toEuclideanLin A) := by
  have hM : 0 ≤ max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
      ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖ := le_max_of_le_left (norm_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ hM]
  exact (norm_toEuclideanLin_of_orthogonal A horth (x - y)).2

/-- Parametric curve-length bounds for a `2 × 2` matrix with orthogonal columns `A e₀ ⊥ A e₁`. -/
theorem curveLength_comp_matrix_orthogonal (A : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : ⟪Matrix.toEuclideanLin A (EuclideanSpace.single 0 1),
      Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)⟫ = 0)
    (a b : ℝ) (β : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (min ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
        ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖) *
        curveLength ((Icc a b).domRestrict β) ≤
        curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) ∧
      curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) ≤
        ENNReal.ofReal (max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
          ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖) *
          curveLength ((Icc a b).domRestrict β) := by
  set mA := min ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
    ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖
  set MA := max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
    ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖
  have hm_nn : 0 ≤ mA := le_min (norm_nonneg _) (norm_nonneg _)
  have hM_nn : 0 ≤ MA := le_max_of_le_left (norm_nonneg _)
  have hupper : curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) ≤
      ENNReal.ofReal MA * curveLength ((Icc a b).domRestrict β) := by
    have hle := (lipschitzWith_of_orthogonal A horth).curveLength_comp_le ((Icc a b).domRestrict β)
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hM_nn] at hle
    exact hle
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
  · simp [← hm0]
  · have hm_ne0 : ENNReal.ofReal mA ≠ 0 := by simp [hmpos]
    rw [curveLength_eq_iSup_monotone, mul_comm,
      ← ENNReal.le_div_iff_mul_le (Or.inl hm_ne0) (Or.inl ENNReal.ofReal_ne_top)]
    refine iSup₂_le fun k t ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hm_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have hchain : ENNReal.ofReal mA * ediscreteChainLength ((Icc a b).domRestrict β) t.1 ≤
        ediscreteChainLength
          ((Icc a b).domRestrict (fun s ↦ Matrix.toEuclideanLin A (β s))) t.1 := by
      rw [ediscreteChainLength_apply, ediscreteChainLength_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hm_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm]
      simpa only [domRestrict_apply, map_sub] using
        (norm_toEuclideanLin_of_orthogonal A horth (β (t.1 i.castSucc) - β (t.1 i.succ))).1
    exact hchain.trans (ediscreteChainLength_le_curveLength t.2)

/-- One-dimensional Hausdorff trace bounds for a `2 × 2` matrix with orthogonal columns. -/
theorem hausdorffMeasure_image_matrix_orthogonal (A : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : ⟪Matrix.toEuclideanLin A (EuclideanSpace.single 0 1),
      Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)⟫ = 0)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    ENNReal.ofReal (min ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
        ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖) * μH[1] s ≤
        μH[1] (Matrix.toEuclideanLin A '' s) ∧
      μH[1] (Matrix.toEuclideanLin A '' s) ≤
        ENNReal.ofReal (max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
          ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖) * μH[1] s := by
  set mA := min ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
    ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖
  set MA := max ‖Matrix.toEuclideanLin A (EuclideanSpace.single 0 1)‖
    ‖Matrix.toEuclideanLin A (EuclideanSpace.single 1 1)‖
  have hm_nn : 0 ≤ mA := le_min (norm_nonneg _) (norm_nonneg _)
  have hM_nn : 0 ≤ MA := le_max_of_le_left (norm_nonneg _)
  have hupper : μH[1] (Matrix.toEuclideanLin A '' s) ≤ ENNReal.ofReal MA * μH[1] s := by
    have hle := (lipschitzWith_of_orthogonal A horth).hausdorffMeasure_image_le zero_le_one s
    rw [ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hM_nn] at hle
    exact hle
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
  · simp [← hm0]
  · have hanti : AntilipschitzWith mA⁻¹.toNNReal (Matrix.toEuclideanLin A) := by
      refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hmpos.le),
        inv_mul_eq_div, le_div_iff₀ hmpos, mul_comm]
      exact (norm_toEuclideanLin_of_orthogonal A horth (x - y)).1
    have hle := hanti.le_hausdorffMeasure_image zero_le_one s
    have hmul : ENNReal.ofReal mA * (mA⁻¹.toNNReal : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hmpos.le,
        Real.coe_toNNReal _ (inv_nonneg.mpr hmpos.le), mul_inv_cancel₀ hmpos.ne',
        ENNReal.ofReal_one]
    calc ENNReal.ofReal mA * μH[1] s
        ≤ ENNReal.ofReal mA * ((mA⁻¹.toNNReal : ℝ≥0∞) ^ (1 : ℝ) *
            μH[1] (Matrix.toEuclideanLin A '' s)) := by gcongr
      _ = (ENNReal.ofReal mA * (mA⁻¹.toNNReal : ℝ≥0∞)) *
            μH[1] (Matrix.toEuclideanLin A '' s) := by rw [ENNReal.rpow_one, mul_assoc]
      _ = μH[1] (Matrix.toEuclideanLin A '' s) := by rw [hmul, one_mul]

/-- Characterization of rank `1` for `2 × 2` real matrices:
`Matrix.rank A = 1 ↔ A.det = 0 ∧ A ≠ 0`. -/
theorem rank_eq_one_iff_det_eq_zero_and_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.rank A = 1 ↔ A.det = 0 ∧ A ≠ 0 := by
  have hle2 : Matrix.rank A ≤ 2 := by
    simpa [Matrix.rank, Fintype.card_fin] using A.rank_le_height
  constructor
  · intro hr; refine ⟨?_, fun h0 ↦ by simp [h0] at hr⟩
    by_contra hdet
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))
    have hfull : Matrix.rank A = 2 := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]; simp
    omega
  · rintro ⟨hdet, hne⟩
    have hpos : 0 < Matrix.rank A := by
      rw [pos_iff_ne_zero]; intro hr0; apply hne
      have hrange : LinearMap.range A.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using hr0)
      ext i j
      have hcol : A.mulVecLin (Pi.single j 1) = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← hrange]; exact LinearMap.mem_range_self _ _
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congr_fun hcol i
    have hlt2 : Matrix.rank A < 2 := by
      refine lt_of_le_of_ne hle2 fun hr2 ↦ ?_
      have htop : LinearMap.range A.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, Module.finrank_pi_fintype] using hr2)
      have hinj : Function.Injective A.mulVec :=
        LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop)
      exact ((Matrix.isUnit_iff_isUnit_det A).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet
    omega

/-- Any singular `2 × 2` real matrix `A` with unit vector `v ∈ (ker A)ᗮ` factors as
`A x = ⟪x, v⟫ • A v`. -/
theorem toEuclideanLin_eq_inner_smul_of_det_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hv_orth : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin A x = ⟪x, v⟫ • Matrix.toEuclideanLin A v := by
  let vperp : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0]
  have hvsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_finTwo, hv, one_pow]
  have hdecomp (w : EuclideanSpace ℝ (Fin 2)) : w = ⟪w, v⟫ • v + ⟪w, vperp⟫ • vperp := by
    ext i; fin_cases i
    · dsimp; rw [inner_finTwo, inner_finTwo]
      simp only [vperp, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc w 0 = w 0 * (v 0 ^ 2 + v 1 ^ 2) := by rw [hvsq, mul_one]
        _ = _ := by ring
    · dsimp; rw [inner_finTwo, inner_finTwo]
      simp only [vperp, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc w 1 = w 1 * (v 0 ^ 2 + v 1 ^ 2) := by rw [hvsq, mul_one]
        _ = _ := by ring
  have hv_perp_ker : Matrix.toEuclideanLin A vperp = 0 := by
    have hex_ker : ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ Matrix.toEuclideanLin A w = 0 := by
      by_cases h0 : A 0 0 = 0 ∧ A 0 1 = 0
      · by_cases h1 : A 1 0 = 0 ∧ A 1 1 = 0
        · refine ⟨vperp, fun h ↦ ?_, by ext i; fin_cases i <;> dsimp <;>
            simp [Matrix.mulVec, dotProduct, h0.1, h0.2, h1.1, h1.2]⟩
          have h0c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
          have h1c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
          simp [vperp] at h0c h1c; nlinarith
        · have hk : Matrix.toEuclideanLin A !₂[-A 1 1, A 1 0] = 0 := by
            ext i; fin_cases i <;> dsimp <;>
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]; ring
          exact ⟨!₂[-A 1 1, A 1 0], fun h ↦ h1 ⟨by
              simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h,
            by
              simpa using neg_eq_zero.mp
                (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)⟩, hk⟩
      · have hk : Matrix.toEuclideanLin A !₂[-A 0 1, A 0 0] = 0 := by
          ext i; fin_cases i <;> dsimp
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
              simpa [Matrix.det_fin_two] using hdet
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            change A 1 0 * -A 0 1 + A 1 1 * A 0 0 = 0; linarith
        exact ⟨!₂[-A 0 1, A 0 0], fun h ↦ h0 ⟨by
            simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h,
          by simpa using neg_eq_zero.mp (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)⟩, hk⟩
    obtain ⟨w, hw_ne, hw_ker⟩ := hex_ker
    have hw_orth : ⟪w, v⟫ = 0 := hv_orth w (LinearMap.mem_ker.mpr hw_ker)
    have hw_eq : w = ⟪w, vperp⟫ • vperp := by
      conv_lhs => rw [hdecomp w, hw_orth, zero_smul, zero_add]
    have hc_ne : ⟪w, vperp⟫ ≠ 0 := fun hc0 ↦ hw_ne (by rw [hw_eq, hc0, zero_smul])
    exact (smul_eq_zero.mp (by rw [← map_smul, ← hw_eq, hw_ker])).resolve_left hc_ne
  conv_lhs => rw [hdecomp x]
  simp [map_add, map_smul, hv_perp_ker]

private lemma proj_inner_image_Icc {v : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hβ : ContinuousOn β (Icc a b)) :
    ∃ tmin tmax : ℝ, tmin ∈ Icc a b ∧ tmax ∈ Icc a b ∧ ⟪β tmin, v⟫ ≤ ⟪β tmax, v⟫ ∧
      (fun t ↦ ⟪β t, v⟫) '' Icc a b = Icc ⟪β tmin, v⟫ ⟪β tmax, v⟫ ∧
      sInf ((fun t ↦ ⟪β t, v⟫) '' Icc a b) = ⟪β tmin, v⟫ ∧
      sSup ((fun t ↦ ⟪β t, v⟫) '' Icc a b) = ⟪β tmax, v⟫ := by
  have hg_cont : ContinuousOn (fun t ↦ ⟪β t, v⟫) (Icc a b) := hβ.inner continuousOn_const
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hg_cont
  obtain ⟨tmax, htmax_mem, htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hg_cont
  have hle : ⟪β tmin, v⟫ ≤ ⟪β tmax, v⟫ := htmin htmax_mem
  have himg : (fun t ↦ ⟪β t, v⟫) '' Icc a b = Icc ⟪β tmin, v⟫ ⟪β tmax, v⟫ :=
    subset_antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ⟨htmin ht, htmax ht⟩)
      ((isPreconnected_Icc.image _ hg_cont).Icc_subset
        ⟨tmin, htmin_mem, rfl⟩ ⟨tmax, htmax_mem, rfl⟩)
  exact ⟨tmin, tmax, htmin_mem, htmax_mem, hle, himg, by rw [himg, csInf_Icc hle],
    by rw [himg, csSup_Icc hle]⟩

/-- One-dimensional Hausdorff trace identity for a continuous curve under a singular (rank-1)
`2 × 2` matrix projection along unit vector `v ∈ (ker A)ᗮ`. -/
theorem hausdorffMeasure_image_matrix_rankOne (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det = 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hv_orth : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ)
    {a b : ℝ} (hab : a ≤ b) {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hβ : ContinuousOn β (Icc a b)) :
    μH[1] ((fun t ↦ Matrix.toEuclideanLin A (β t)) '' Icc a b) =
      ENNReal.ofReal (‖Matrix.toEuclideanLin A v‖ *
        (sSup ((fun t ↦ ⟪β t, v⟫) '' Icc a b) -
          sInf ((fun t ↦ ⟪β t, v⟫) '' Icc a b))) := by
  obtain ⟨tmin, tmax, _, _, _, himg_g, hsInf, hsSup⟩ := proj_inner_image_Icc hab hβ
  have himg_A : (fun t ↦ Matrix.toEuclideanLin A (β t)) '' Icc a b =
      (fun r : ℝ ↦ r • Matrix.toEuclideanLin A v) '' Icc ⟪β tmin, v⟫ ⟪β tmax, v⟫ := by
    rw [← himg_g, Set.image_image]
    exact Set.image_congr fun t _ ↦
      toEuclideanLin_eq_inner_smul_of_det_eq_zero A hdet hv hv_orth (β t)
  rw [himg_A, hausdorffMeasure_smul_right_image, hausdorffMeasure_real, Real.volume_Icc,
    ENNReal.smul_def, smul_eq_mul, hsSup, hsInf, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]

/-- Real-valued one-dimensional Hausdorff trace identity for a continuous curve under a singular
(rank-1) `2 × 2` matrix projection along unit vector `v ∈ (ker A)ᗮ`. -/
theorem toReal_hausdorffMeasure_image_matrix_rankOne (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hv_orth : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ)
    {a b : ℝ} (hab : a ≤ b) {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hβ : ContinuousOn β (Icc a b)) :
    (μH[1] ((fun t ↦ Matrix.toEuclideanLin A (β t)) '' Icc a b)).toReal =
      ‖Matrix.toEuclideanLin A v‖ *
        (sSup ((fun t ↦ ⟪β t, v⟫) '' Icc a b) -
          sInf ((fun t ↦ ⟪β t, v⟫) '' Icc a b)) := by
  obtain ⟨_, _, _, _, hle, _, hsInf, hsSup⟩ := proj_inner_image_Icc hab hβ
  rw [hausdorffMeasure_image_matrix_rankOne A hdet hv hv_orth hab hβ, hsSup, hsInf,
    ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hle))]

/-- Parametric lower bound for the curve length of a rank-1 projection along unit `v ∈ (ker A)ᗮ`.
-/
theorem projLength_le_curveLength_comp_matrix_rankOne (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hv_orth : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ)
    {a b : ℝ} (hab : a ≤ b) {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hβ : ContinuousOn β (Icc a b)) :
    ENNReal.ofReal (‖Matrix.toEuclideanLin A v‖ *
        (sSup ((fun t ↦ ⟪β t, v⟫) '' Icc a b) -
          sInf ((fun t ↦ ⟪β t, v⟫) '' Icc a b))) ≤
      curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) := by
  obtain ⟨tmin, tmax, htmin, htmax, hle, _, hsInf, hsSup⟩ := proj_inner_image_Icc hab hβ
  rw [hsSup, hsInf, curveLength_domRestrict]
  have hed := eVariationOn.edist_le (fun t ↦ Matrix.toEuclideanLin A (β t)) htmin htmax
  have hdist : ENNReal.ofReal (‖Matrix.toEuclideanLin A v‖ * (⟪β tmax, v⟫ - ⟪β tmin, v⟫)) =
      edist (Matrix.toEuclideanLin A (β tmin)) (Matrix.toEuclideanLin A (β tmax)) := by
    rw [edist_dist, dist_eq_norm,
      toEuclideanLin_eq_inner_smul_of_det_eq_zero A hdet hv hv_orth (β tmin),
      toEuclideanLin_eq_inner_smul_of_det_eq_zero A hdet hv hv_orth (β tmax), ← sub_smul,
      norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), mul_comm]
  exact hdist ▸ hed

private lemma curveLength_smul_vec_of_monotoneOn {w : EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hg : MonotoneOn g (Icc a b)) :
    curveLength ((Icc a b).domRestrict (fun t ↦ g t • w)) =
      ENNReal.ofReal (‖w‖ * (g b - g a)) := by
  rw [curveLength_domRestrict]
  refine le_antisymm (iSup_le fun ⟨m, u, hu, hus⟩ ↦ ?_) ?_
  · calc ∑ i ∈ Finset.range m, edist (g (u (i + 1)) • w) (g (u i) • w)
        = ∑ i ∈ Finset.range m, ENNReal.ofReal (‖w‖ * (g (u (i + 1)) - g (u i))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edist_dist, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hg (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))),
            mul_comm]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range m, ‖w‖ * (g (u (i + 1)) - g (u i))) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (norm_nonneg w)
            (sub_nonneg.mpr (hg (hus i) (hus (i + 1)) (hu (Nat.le_succ i))))).symm
      _ = ENNReal.ofReal (‖w‖ * (g (u m) - g (u 0))) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ g (u k))]
      _ ≤ ENNReal.ofReal (‖w‖ * (g b - g a)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg w))
          linarith [(hus 0).1, (hus m).2, hg (left_mem_Icc.mpr hab) (hus 0) (hus 0).1,
            hg (hus m) (right_mem_Icc.mpr hab) (hus m).2]
  · have hed := eVariationOn.edist_le (fun t ↦ g t • w)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rwa [edist_dist, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)),
      mul_comm] at hed

/-- Parametric equality for the curve length of a rank-1 projection when `t ↦ ⟪β t, v⟫` is
nondecreasing on `[a, b]`. -/
theorem curveLength_comp_matrix_rankOne_eq_of_monotoneOn (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hv_orth : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ)
    {a b : ℝ} (hab : a ≤ b) {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hmono : MonotoneOn (fun t ↦ ⟪β t, v⟫) (Icc a b)) :
    curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) =
      ENNReal.ofReal (‖Matrix.toEuclideanLin A v‖ *
        (sSup ((fun t ↦ ⟪β t, v⟫) '' Icc a b) -
          sInf ((fun t ↦ ⟪β t, v⟫) '' Icc a b))) := by
  let g : ℝ → ℝ := fun t ↦ ⟪β t, v⟫
  have heq : (Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t)) =
      (Icc a b).domRestrict (fun t ↦ g t • Matrix.toEuclideanLin A v) :=
    funext fun ⟨t, _⟩ ↦ toEuclideanLin_eq_inner_smul_of_det_eq_zero A hdet hv hv_orth (β t)
  have hmax : IsGreatest (g '' Icc a b) (g b) :=
    ⟨⟨b, right_mem_Icc.mpr hab, rfl⟩, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmono ht (right_mem_Icc.mpr hab) ht.2⟩
  have hmin : IsLeast (g '' Icc a b) (g a) :=
    ⟨⟨a, left_mem_Icc.mpr hab, rfl⟩, fun _ ⟨t, ht, h⟩ ↦ h ▸ hmono (left_mem_Icc.mpr hab) ht ht.1⟩
  rw [heq, curveLength_smul_vec_of_monotoneOn hab hmono, hmax.csSup_eq, hmin.csInf_eq]

/-- Parametric equality for the curve length of a rank-1 projection when `t ↦ ⟪β t, v⟫` is
nonincreasing on `[a, b]`. -/
theorem curveLength_comp_matrix_rankOne_eq_of_antitoneOn (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hv_orth : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ)
    {a b : ℝ} (hab : a ≤ b) {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hanti : AntitoneOn (fun t ↦ ⟪β t, v⟫) (Icc a b)) :
    curveLength ((Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t))) =
      ENNReal.ofReal (‖Matrix.toEuclideanLin A v‖ *
        (sSup ((fun t ↦ ⟪β t, v⟫) '' Icc a b) -
          sInf ((fun t ↦ ⟪β t, v⟫) '' Icc a b))) := by
  let g : ℝ → ℝ := fun t ↦ ⟪β t, v⟫
  have hneg_mono : MonotoneOn (fun t ↦ -g t) (Icc a b) :=
    fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy)
  have heq : (Icc a b).domRestrict (fun t ↦ Matrix.toEuclideanLin A (β t)) =
      (Icc a b).domRestrict (fun t ↦ (-g t) • (-Matrix.toEuclideanLin A v)) :=
    funext fun ⟨t, _⟩ ↦ by
      simpa [neg_smul_neg] using toEuclideanLin_eq_inner_smul_of_det_eq_zero A hdet hv hv_orth (β t)
  have hmax : IsGreatest (g '' Icc a b) (g a) :=
    ⟨⟨a, left_mem_Icc.mpr hab, rfl⟩, fun _ ⟨t, ht, h⟩ ↦ h ▸ hanti (left_mem_Icc.mpr hab) ht ht.1⟩
  have hmin : IsLeast (g '' Icc a b) (g b) :=
    ⟨⟨b, right_mem_Icc.mpr hab, rfl⟩, fun _ ⟨t, ht, h⟩ ↦ h ▸ hanti ht (right_mem_Icc.mpr hab) ht.2⟩
  rw [heq, curveLength_smul_vec_of_monotoneOn hab hneg_mono, norm_neg, hmax.csSup_eq, hmin.csInf_eq]
  congr 2; ring

end MatrixBounds

/-! ### Part 2: `n`-Convex Planar Curves -/

section NConvexCurves

/-- A subset `s` of the Euclidean plane is a *convex curve arc* if it lies in the topological
frontier of some convex set `K ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def IsConvexCurveArc (s : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K ∧ s ⊆ frontier K

theorem isConvexCurveArc_def (s : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConvexCurveArc s =
      ∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K ∧ s ⊆ frontier K := rfl

theorem isConvexCurveArc_iff {s : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConvexCurveArc s ↔
      ∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K ∧ s ⊆ frontier K := Iff.rfl

@[simp]
theorem isConvexCurveArc_empty : IsConvexCurveArc (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨∅, convex_empty, empty_subset _⟩

@[simp]
theorem isConvexCurveArc_singleton (x : EuclideanSpace ℝ (Fin 2)) : IsConvexCurveArc {x} := by
  refine ⟨{x}, convex_singleton x, fun y hy ↦ ?_⟩
  rw [mem_singleton_iff.mp hy]
  refine ⟨subset_closure (mem_singleton x), fun hint ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  have hmem : x + !₂[r / 2, 0] ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖(!₂[r / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (r / 2) ^ 2 := by
      rw [norm_sq_finTwo]; simp
    have hnorm : ‖(!₂[r / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = r / 2 := by
      nlinarith [norm_nonneg (!₂[r / 2, 0] : EuclideanSpace ℝ (Fin 2))]
    rw [hnorm]; linarith
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (mem_singleton_iff.mp (interior_subset (hr_ball hmem)))
  simp only [PiLp.add_apply, Matrix.cons_val_zero] at h0
  linarith

theorem IsConvexCurveArc.mono {s t : Set (EuclideanSpace ℝ (Fin 2))} (hst : s ⊆ t)
    (ht : IsConvexCurveArc t) : IsConvexCurveArc s :=
  let ⟨K, hK, hsub⟩ := ht; ⟨K, hK, hst.trans hsub⟩

/-- An invertible affine transformation preserves convex curve arcs. -/
theorem IsConvexCurveArc.comp_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsConvexCurveArc s) :
    IsConvexCurveArc (e '' s) := by
  obtain ⟨K, hK, hsub⟩ := hs
  let e_lin : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.linear.toContinuousLinearEquiv
  let e_homeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    e_lin.toHomeomorph.trans (Homeomorph.addRight (e 0))
  have he_coe : (e_homeo : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = e :=
    funext fun x ↦ by
      have h := (e.map_vadd 0 x).symm
      change e.linear x + e 0 = e x
      simpa [vadd_eq_add] using h
  refine ⟨e '' K, hK.affine_image e.toAffineMap, ?_⟩
  rw [← he_coe, ← e_homeo.image_frontier]; exact Set.image_mono hsub

/-- An invertible linear transformation preserves convex curve arcs. -/
theorem IsConvexCurveArc.comp_linearEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsConvexCurveArc s) :
    IsConvexCurveArc (e '' s) :=
  hs.comp_affineEquiv e.toAffineEquiv

/-- Translating a convex curve arc by a constant vector yields a convex curve arc. -/
theorem IsConvexCurveArc.comp_add_const (c : EuclideanSpace ℝ (Fin 2))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsConvexCurveArc s) :
    IsConvexCurveArc ((fun x ↦ x + c) '' s) := by
  have he : (AffineEquiv.vaddConst ℝ c :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun x ↦ x + c :=
    funext fun x ↦ by simp [add_comm]
  simpa only [← he] using hs.comp_affineEquiv (AffineEquiv.vaddConst ℝ c)

/-- The graph of a convex function on `[a, b]` forms a convex curve arc via its epigraph. -/
theorem isConvexCurveArc_graph_of_convexOn {a b : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc a b) f) :
    IsConvexCurveArc ((fun t ↦ !₂[t, f t]) '' Icc a b) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc a b ∧ f (p 0) ≤ p 1}
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ :=
    ⟨⟨fun p ↦ (p 0, p 1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨K, hf.convex_epigraph.linear_preimage L, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨subset_closure ⟨by simp [ht], by simp⟩, fun hint ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  have hmem : !₂[t, f t - r / 2] ∈ Metric.ball !₂[t, f t] r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : !₂[t, f t - r / 2] - !₂[t, f t] = !₂[0, -(r / 2)] := by
      ext i; fin_cases i <;> simp [sub_eq_add_neg]
    have hsq : ‖(!₂[0, -(r / 2)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (r / 2) ^ 2 := by
      rw [norm_sq_finTwo]; simp
    have hnorm : ‖(!₂[0, -(r / 2)] : EuclideanSpace ℝ (Fin 2))‖ = r / 2 := by
      nlinarith [norm_nonneg (!₂[0, -(r / 2)] : EuclideanSpace ℝ (Fin 2))]
    rw [hdiff, hnorm]; linarith
  have hKmem := interior_subset (hr_ball hmem)
  simp only [K, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hKmem
  linarith [hKmem.2]

private def swapCoordsEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 1, p 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun p := !₂[p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

/-- The graph of a concave function on `[a, b]` forms a convex curve arc via its hypograph. -/
theorem isConvexCurveArc_graph_of_concaveOn {a b : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc a b) f) :
    IsConvexCurveArc ((fun t ↦ !₂[t, f t]) '' Icc a b) := by
  let S : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ !₂[p 0, -p 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      invFun := fun p ↦ !₂[p 0, -p 1]
      left_inv := fun p ↦ by ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by ext i; fin_cases i <;> simp }
  have himg : (fun t ↦ !₂[t, f t]) '' Icc a b = S '' ((fun t ↦ !₂[t, -f t]) '' Icc a b) := by
    rw [Set.image_image]; refine Set.image_congr fun t _ ↦ ?_; ext i; fin_cases i <;> simp [S]
  rw [himg]; exact (isConvexCurveArc_graph_of_convexOn hf.neg).comp_linearEquiv S

/-- The swapped graph `t ↦ !₂[f t, t]` of a convex function on `[a, b]` forms a convex arc. -/
theorem isConvexCurveArc_swapGraph_of_convexOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) :
    IsConvexCurveArc ((fun t ↦ !₂[f t, t]) '' Icc a b) := by
  have himg : (fun t ↦ !₂[f t, t]) '' Icc a b =
      swapCoordsEquiv '' ((fun t ↦ !₂[t, f t]) '' Icc a b) := by
    rw [Set.image_image]
    exact Set.image_congr fun t _ ↦ by ext i; fin_cases i <;> simp [swapCoordsEquiv]
  rw [himg]; exact (isConvexCurveArc_graph_of_convexOn hf).comp_linearEquiv swapCoordsEquiv

/-- The swapped graph `t ↦ !₂[f t, t]` of a concave function on `[a, b]` forms a convex arc. -/
theorem isConvexCurveArc_swapGraph_of_concaveOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) :
    IsConvexCurveArc ((fun t ↦ !₂[f t, t]) '' Icc a b) := by
  have himg : (fun t ↦ !₂[f t, t]) '' Icc a b =
      swapCoordsEquiv '' ((fun t ↦ !₂[t, f t]) '' Icc a b) := by
    rw [Set.image_image]
    exact Set.image_congr fun t _ ↦ by ext i; fin_cases i <;> simp [swapCoordsEquiv]
  rw [himg]; exact (isConvexCurveArc_graph_of_concaveOn hf).comp_linearEquiv swapCoordsEquiv

/-- A continuous planar curve `β : ℝ → EuclideanSpace ℝ (Fin 2)` on `[a, b]` (`a < b`) is
*`n`-convex* if `[a, b]` admits a partition into `n` subintervals `[t_j, t_{j+1}]` whose images
`β '' Icc (t j.castSucc) (t j.succ)` are convex curve arcs. -/
def IsNConvexCurve (n : ℕ) (a b : ℝ) (β : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  a < b ∧ ContinuousOn β (Icc a b) ∧
    ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ j : Fin n, IsConvexCurveArc (β '' Icc (t j.castSucc) (t j.succ))

theorem isNConvexCurve_def (n : ℕ) (a b : ℝ) (β : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsNConvexCurve n a b β =
      (a < b ∧ ContinuousOn β (Icc a b) ∧
        ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
          ∀ j : Fin n, IsConvexCurveArc (β '' Icc (t j.castSucc) (t j.succ))) := rfl

theorem isNConvexCurve_iff {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsNConvexCurve n a b β ↔
      a < b ∧ ContinuousOn β (Icc a b) ∧
        ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
          ∀ j : Fin n, IsConvexCurveArc (β '' Icc (t j.castSucc) (t j.succ)) := Iff.rfl

@[simp]
theorem not_isNConvexCurve_zero (a b : ℝ) (β : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsNConvexCurve 0 a b β := by
  rintro ⟨hab, _, t, _, ht0, htn, _⟩
  linarith [ht0, htn, show t 0 = t (Fin.last 0) from rfl]

theorem IsNConvexCurve.lt {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) : a < b := h.1

theorem IsNConvexCurve.continuousOn {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) : ContinuousOn β (Icc a b) := h.2.1

theorem IsNConvexCurve.pos {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) : 0 < n := by
  by_contra hn0; have hn : n = 0 := by omega
  subst hn; exact not_isNConvexCurve_zero a b β h

/-- Any `1`-convex curve is obtained from `a < b`, continuity, and a convex curve arc image. -/
theorem isNConvexCurve_one_iff {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsNConvexCurve 1 a b β ↔
      a < b ∧ ContinuousOn β (Icc a b) ∧ IsConvexCurveArc (β '' Icc a b) := by
  constructor
  · rintro ⟨hab, hcont, t, _, ht0, htn, harc⟩
    have hc : t (0 : Fin 1).castSucc = a := ht0
    have hs : t (0 : Fin 1).succ = b := htn
    exact ⟨hab, hcont, hc ▸ hs ▸ harc 0⟩
  · rintro ⟨hab, hcont, harc⟩
    refine ⟨hab, hcont, ![a, b], fun i j hij ↦ ?_, rfl, rfl, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases j; simpa using harc

/-- Any `m`-convex curve is also `n`-convex whenever `m ≤ n`. -/
theorem IsNConvexCurve.mono_nat {m n : ℕ} (hmn : m ≤ n) {a b : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsNConvexCurve m a b β) :
    IsNConvexCurve n a b β := by
  induction hmn with
  | refl => exact h
  | @step k _ ih =>
    have hk_pos : 0 < k := ih.pos
    rcases ih with ⟨hab, hcont, t, ht_mono, ht0, htk, harc⟩
    let k0 : Fin k := ⟨0, hk_pos⟩
    let f1 : Fin (k + 1) := ⟨1, by omega⟩
    let mid : ℝ := (t 0 + t f1) / 2
    have h01 : t 0 < t f1 := ht_mono (Fin.mk_lt_mk.mpr (by dsimp [f1]; omega))
    have hmid_gt : t 0 < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < t f1 := by dsimp [mid]; linarith
    let t' : Fin (k + 2) → ℝ := fun i ↦
      if i.1 = 0 then t 0 else if i.1 = 1 then mid else t ⟨i.1 - 1, by omega⟩
    have ht'_0 : t' 0 = t 0 := by dsimp only [t']; split_ifs <;> simp_all
    have ht'_1 : t' ⟨1, by omega⟩ = mid := by dsimp only [t']; split_ifs <;> simp_all
    have ht'_ge2 : ∀ (i : Fin (k + 2)), 2 ≤ i.1 → t' i = t ⟨i.1 - 1, by omega⟩ := fun i hi ↦ by
      dsimp only [t']; split_ifs <;> [omega; omega; rfl]
    refine ⟨hab, hcont, t', ?_, by rw [ht'_0, ht0], ?_, fun j ↦ ?_⟩
    · intro i j hij
      have hij' : i.1 < j.1 := hij
      have hiL := i.isLt; have hjL := j.isLt
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, ht'_0]
        by_cases hj1 : j.1 = 1
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq, ht'_1]; exact hmid_gt
        · rw [ht'_ge2 j (by omega)]; exact ht_mono (Fin.mk_lt_mk.mpr (by simp; omega))
      · by_cases hi1 : i.1 = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi_eq, ht'_1, ht'_ge2 j (by omega)]
          by_cases hj2 : j.1 = 2
          · rw [show (⟨j.1 - 1, by omega⟩ : Fin (k + 1)) = f1 from Fin.ext (by simp [f1, hj2])]
            exact hmid_lt
          · exact hmid_lt.trans (ht_mono (Fin.mk_lt_mk.mpr (by omega)))
        · rw [ht'_ge2 i (by omega), ht'_ge2 j (by omega)]
          exact ht_mono (Fin.mk_lt_mk.mpr (by omega))
    · rw [ht'_ge2 (Fin.last (k + 1)) (by simp; omega)]
      rwa [show (⟨(Fin.last (k + 1)).1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k from
        Fin.ext (by simp)]
    · by_cases hj0 : j.1 = 0
      · have hc : j.castSucc = 0 := Fin.ext (by simp [hj0])
        have hs : j.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hj0])
        rw [hc, hs, ht'_0, ht'_1]
        exact (harc k0).mono (Set.image_mono (Icc_subset_Icc le_rfl hmid_lt.le))
      · by_cases hj1 : j.1 = 1
        · have hc : j.castSucc = ⟨1, by omega⟩ := Fin.ext (by simp [hj1])
          have hs : t' j.succ = t k0.succ := by
            rw [ht'_ge2 j.succ (by simp [hj1])]; congr 1; exact Fin.ext (by simp [k0, hj1])
          rw [hc, ht'_1, hs]
          exact (harc k0).mono (Set.image_mono (Icc_subset_Icc hmid_gt.le le_rfl))
        · have hjL := j.isLt
          let j' : Fin k := ⟨j.1 - 1, by omega⟩
          have hc : t' j.castSucc = t j'.castSucc := by
            rw [ht'_ge2 j.castSucc (by simp; omega)]; congr 1
          have hs : t' j.succ = t j'.succ := by
            rw [ht'_ge2 j.succ (by simp; omega)]; congr 1; exact Fin.ext (by simp [j']; omega)
          rw [hc, hs]; exact harc j'

/-- Postcomposing an `n`-convex curve with an invertible linear map yields an `n`-convex curve. -/
theorem IsNConvexCurve.comp_linearEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsNConvexCurve n a b β) :
    IsNConvexCurve n a b (fun t ↦ e (β t)) := by
  rcases h with ⟨hab, hcont, t, ht_mono, ht0, htn, harc⟩
  refine ⟨hab, e.toContinuousLinearEquiv.continuous.comp_continuousOn hcont, t, ht_mono, ht0,
    htn, fun j ↦ ?_⟩
  rw [← Set.image_image (fun x ↦ e x) β (Icc (t j.castSucc) (t j.succ))]
  exact (harc j).comp_linearEquiv e

/-- Translating an `n`-convex curve by a constant vector yields an `n`-convex curve. -/
theorem IsNConvexCurve.comp_add_const (c : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsNConvexCurve n a b β) :
    IsNConvexCurve n a b (fun t ↦ β t + c) := by
  rcases h with ⟨hab, hcont, t, ht_mono, ht0, htn, harc⟩
  refine ⟨hab, hcont.add continuousOn_const, t, ht_mono, ht0, htn, fun j ↦ ?_⟩
  rw [← Set.image_image (fun x ↦ x + c) β (Icc (t j.castSucc) (t j.succ))]
  exact (harc j).comp_add_const c

/-- Concatenating an `m`-convex curve on `[a, c]` and an `n`-convex curve on `[c, b]` yields an
`(m + n)`-convex curve on `[a, b]`. -/
theorem IsNConvexCurve.append {m n : ℕ} {a c b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : IsNConvexCurve m a c β) (h₂ : IsNConvexCurve n c b β) :
    IsNConvexCurve (m + n) a b β := by
  have hpos2 : 0 < n := h₂.pos
  rcases h₁ with ⟨hac, hcont₁, t₁, ht₁_mono, ht₁0, ht₁m, harc₁⟩
  rcases h₂ with ⟨hcb, hcont₂, t₂, ht₂_mono, ht₂0, ht₂n, harc₂⟩
  have hcont : ContinuousOn β (Icc a b) := by
    rw [← Icc_union_Icc_eq_Icc hac.le hcb.le]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hcont₁, hcont₂⟩
  let t : Fin (m + n + 1) → ℝ := fun i ↦
    if h : i.1 ≤ m then t₁ ⟨i.1, by omega⟩ else t₂ ⟨i.1 - m, by have := i.isLt; omega⟩
  have ht_mono : StrictMono t := fun i j hij ↦ by
    have hiL := i.isLt; have hjL := j.isLt
    dsimp only [t]; split_ifs with hi hj hj
    · exact ht₁_mono (Fin.mk_lt_mk.mpr hij)
    · have h1 : t₁ ⟨i.1, by omega⟩ ≤ t₁ (Fin.last m) := ht₁_mono.monotone (by simp [Fin.le_last])
      have h2 : t₂ 0 < t₂ ⟨j.1 - m, by omega⟩ := ht₂_mono (Fin.mk_lt_mk.mpr (by simp; omega))
      linarith [ht₁m, ht₂0]
    · omega
    · exact ht₂_mono (Fin.mk_lt_mk.mpr (by omega))
  have ht0' : t 0 = a := by
    dsimp only [t]; split_ifs with h
    · exact ht₁0
    · exfalso; exact h (Nat.zero_le m)
  refine ⟨hac.trans hcb, hcont, t, ht_mono, ht0', ?_, fun j ↦ ?_⟩
  · dsimp only [t]; split_ifs with h
    · exfalso; simp at h; omega
    · exact (congrArg t₂ (Fin.ext (by simp))).trans ht₂n
  · have hjL := j.isLt
    by_cases hj : j.1 + 1 ≤ m
    · have hc : t j.castSucc = t₁ (⟨j.1, by omega⟩ : Fin m).castSucc := by
        dsimp only [t]; split_ifs with h <;> [rfl; (exfalso; simp at h; omega)]
      have hs : t j.succ = t₁ (⟨j.1, by omega⟩ : Fin m).succ := by
        dsimp only [t]; split_ifs with h <;> [rfl; (exfalso; simp at h; omega)]
      rw [hc, hs]; exact harc₁ ⟨j.1, by omega⟩
    · have hj0 : m ≤ j.1 := by omega
      rcases eq_or_lt_of_le hj0 with hjeq | hjgt
      · have hc : t j.castSucc = t₂ (⟨0, hpos2⟩ : Fin n).castSucc := by
          dsimp only [t]; split_ifs with h
          · exact (congrArg t₁ (Fin.ext (by simp [← hjeq]))).trans (ht₁m.trans ht₂0.symm)
          · exfalso; simp [← hjeq] at h
        have hs : t j.succ = t₂ (⟨0, hpos2⟩ : Fin n).succ := by
          dsimp only [t]; split_ifs with h
          · exfalso; simp [← hjeq] at h
          · congr 1; exact Fin.ext (by simp [← hjeq])
        rw [hc, hs]; exact harc₂ ⟨0, hpos2⟩
      · let j' : Fin n := ⟨j.1 - m, by omega⟩
        have hc : t j.castSucc = t₂ j'.castSucc := by
          dsimp only [t]; split_ifs with h <;> [(exfalso; simp at h; omega); rfl]
        have hs : t j.succ = t₂ j'.succ := by
          dsimp only [t]; split_ifs with h
          · exfalso; simp at h; omega
          · congr 1; exact Fin.ext (by simp [j']; omega)
        rw [hc, hs]; exact harc₂ j'

private lemma continuousOn_finTwo_pair {a b : ℝ} {g₀ g₁ : ℝ → ℝ}
    (h₀ : ContinuousOn g₀ (Icc a b)) (h₁ : ContinuousOn g₁ (Icc a b)) :
    ContinuousOn (fun t ↦ !₂[g₀ t, g₁ t]) (Icc a b) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›)

/-- The graph `t ↦ !₂[t, f t]` of a continuous convex function on `[a, b]` (`a < b`) is `1`-convex.
-/
theorem isNConvexCurve_one_of_convexOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_conv : ConvexOn ℝ (Icc a b) f) :
    IsNConvexCurve 1 a b (fun t ↦ !₂[t, f t]) :=
  isNConvexCurve_one_iff.mpr ⟨hab, continuousOn_finTwo_pair continuousOn_id hf_cont,
    isConvexCurveArc_graph_of_convexOn hf_conv⟩

/-- The graph `t ↦ !₂[t, f t]` of a continuous concave function on `[a, b]` (`a < b`) is
`1`-convex. -/
theorem isNConvexCurve_one_of_concaveOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_conc : ConcaveOn ℝ (Icc a b) f) :
    IsNConvexCurve 1 a b (fun t ↦ !₂[t, f t]) :=
  isNConvexCurve_one_iff.mpr ⟨hab, continuousOn_finTwo_pair continuousOn_id hf_cont,
    isConvexCurveArc_graph_of_concaveOn hf_conc⟩

/-- The swapped graph `t ↦ !₂[f t, t]` of a continuous convex function on `[a, b]` (`a < b`) is
`1`-convex. -/
theorem isNConvexCurve_one_swap_of_convexOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_conv : ConvexOn ℝ (Icc a b) f) :
    IsNConvexCurve 1 a b (fun t ↦ !₂[f t, t]) :=
  isNConvexCurve_one_iff.mpr ⟨hab, continuousOn_finTwo_pair hf_cont continuousOn_id,
    isConvexCurveArc_swapGraph_of_convexOn hf_conv⟩

/-- The swapped graph `t ↦ !₂[f t, t]` of a continuous concave function on `[a, b]` (`a < b`) is
`1`-convex. -/
theorem isNConvexCurve_one_swap_of_concaveOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_conc : ConcaveOn ℝ (Icc a b) f) :
    IsNConvexCurve 1 a b (fun t ↦ !₂[f t, t]) :=
  isNConvexCurve_one_iff.mpr ⟨hab, continuousOn_finTwo_pair hf_cont continuousOn_id,
    isConvexCurveArc_swapGraph_of_concaveOn hf_conc⟩

end NConvexCurves

/-! ### Part 3: Coordinate Monotonicity on Convex Arcs -/

section CoordinateMonotonicity

private lemma exists_triple_peak_or_trough {f : ℝ → ℝ} {S : Set ℝ}
    (h1 : ¬ MonotoneOn f S) (h2 : ¬ AntitoneOn f S) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, ∃ s₃ ∈ S, s₁ < s₂ ∧ s₂ < s₃ ∧
      ((f s₁ < f s₂ ∧ f s₃ < f s₂) ∨ (f s₂ < f s₁ ∧ f s₂ < f s₃)) := by
  simp only [MonotoneOn, AntitoneOn, not_forall, not_le] at h1 h2
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_le, hfp⟩ := h1
  obtain ⟨q₁, hq₁, q₂, hq₂, hq_le, hfq⟩ := h2
  have hp_lt : p₁ < p₂ := lt_of_le_of_ne hp_le fun h ↦ by subst h; linarith
  have hq_lt : q₁ < q₂ := lt_of_le_of_ne hq_le fun h ↦ by subst h; linarith
  by_contra! H
  have np {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
      (h : f x < f y) : f y ≤ f z := (H x hx y hy z hz hxy hyz).1 h
  have nt {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
      (h : f y < f x) : f z ≤ f y := (H x hx y hy z hz hxy hyz).2 h
  rcases lt_trichotomy p₁ q₁ with hpq₁ | hpq₁ | hqp₁
  · rcases lt_trichotomy p₂ q₁ with hp₂q₁ | hp₂q₁ | hq₁p₂
    · have := nt hp₁ hp₂ hq₁ hp_lt hp₂q₁ hfp
      have := nt hp₁ hq₁ hq₂ (hp_lt.trans hp₂q₁) hq_lt (by linarith); linarith
    · have := nt hp₁ hp₂ hq₂ hp_lt (hp₂q₁ ▸ hq_lt) hfp; rw [hp₂q₁] at this; linarith
    · rcases lt_trichotomy (f p₁) (f q₁) with hfpq | hfpq | hfqp
      · rcases lt_trichotomy p₂ q₂ with hpq₂ | hpq₂ | hqp₂
        · have := np hp₁ hq₁ hp₂ hpq₁ hq₁p₂ hfpq; linarith
        · have := np hp₁ hq₁ hp₂ hpq₁ hq₁p₂ hfpq; linarith
        · have := np hp₁ hq₁ hq₂ hpq₁ hq_lt hfpq
          have := np hq₁ hq₂ hp₂ hq_lt hqp₂ hfq; linarith
      · rcases lt_trichotomy p₂ q₂ with hpq₂ | hpq₂ | hqp₂
        · have := nt hq₁ hp₂ hq₂ hq₁p₂ hpq₂ (by linarith); linarith
        · rw [hpq₂] at hfp; linarith
        · have := np hq₁ hq₂ hp₂ hq_lt hqp₂ hfq; linarith
      · have := nt hp₁ hq₁ hq₂ hpq₁ hq_lt hfqp; linarith
  · rcases lt_trichotomy p₂ q₂ with hpq₂ | hpq₂ | hqp₂
    · have := nt hp₁ hp₂ hq₂ hp_lt hpq₂ hfp; rw [hpq₁] at hfp; linarith
    · rw [hpq₁, hpq₂] at hfp; linarith
    · have := np hq₁ hq₂ hp₂ hq_lt hqp₂ hfq; rw [hpq₁] at hfp; linarith
  · rcases lt_trichotomy q₂ p₁ with hq₂p₁ | hq₂p₁ | hp₁q₂
    · have := np hq₁ hq₂ hp₁ hq_lt hq₂p₁ hfq
      have := np hq₁ hp₁ hp₂ (hq_lt.trans hq₂p₁) hp_lt (by linarith); linarith
    · have := np hq₁ hq₂ hp₂ hq_lt (hq₂p₁ ▸ hp_lt) hfq; rw [hq₂p₁] at this; linarith
    · rcases lt_trichotomy (f p₁) (f q₁) with hfpq | hfpq | hfqp
      · have := nt hq₁ hp₁ hq₂ hqp₁ hp₁q₂ hfpq; linarith
      · rcases lt_trichotomy p₂ q₂ with hpq₂ | hpq₂ | hqp₂
        · have := nt hp₁ hp₂ hq₂ hp_lt hpq₂ hfp; linarith
        · rw [hpq₂] at hfp; linarith
        · have := np hp₁ hq₂ hp₂ hp₁q₂ hqp₂ (by linarith); linarith
      · have := np hq₁ hp₁ hp₂ hqp₁ hp_lt hfqp; linarith

private lemma ivt_Ioo {f : ℝ → ℝ} {a b x y d : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
    (hd : (f x < d ∧ d < f y) ∨ (f y < d ∧ d < f x)) :
    ∃ r ∈ Ioo x y, f r = d := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  rcases hd with ⟨hxd, hdy⟩ | ⟨hyd, hdx⟩
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hxy.le (hcont.mono hsub) ⟨hxd.le, hdy.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hfr⟩
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hxy.le (hcont.mono hsub) ⟨hyd.le, hdx.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hfr⟩

private lemma exists_three_eq_of_peak {f : ℝ → ℝ} {a b u v tmax : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (htmax : tmax ∈ Icc a b) (hmax : IsMaxOn f (Icc a b) tmax) (htmax_not : tmax ∉ Ioo u v)
    (hu : a ≤ u) (hv : v ≤ b)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc u v) (hs₂ : s₂ ∈ Icc u v) (hs₃ : s₃ ∈ Icc u v)
    (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h1 : f s₁ < f s₂) (h3 : f s₃ < f s₂) :
    ∃ d : ℝ, (∃ xlo ∈ Icc a b, ∃ xhi ∈ Icc a b, f xlo < d ∧ d < f xhi) ∧
      ∃ r₁ r₂ r₃ : ℝ, r₁ ∈ Ioo a b ∧ r₂ ∈ Ioo a b ∧ r₃ ∈ Ioo a b ∧
        r₁ < r₂ ∧ r₂ < r₃ ∧ f r₁ = d ∧ f r₂ = d ∧ f r₃ = d := by
  have hs₁_ab : s₁ ∈ Icc a b := ⟨hu.trans hs₁.1, hs₁.2.trans hv⟩
  have hs₂_ab : s₂ ∈ Icc a b := ⟨hu.trans hs₂.1, hs₂.2.trans hv⟩
  have hs₃_ab : s₃ ∈ Icc a b := ⟨hu.trans hs₃.1, hs₃.2.trans hv⟩
  set c := max (f s₁) (f s₃)
  set d := (c + f s₂) / 2
  have hcd : c < d := by dsimp [d, c]; linarith [max_lt h1 h3]
  have hds₂ : d < f s₂ := by dsimp [d, c]; linarith [max_lt h1 h3]
  have hf1_d : f s₁ < d := (le_max_left _ _).trans_lt hcd
  have hf3_d : f s₃ < d := (le_max_right _ _).trans_lt hcd
  obtain ⟨r₂, hr₂, hfr₂⟩ := ivt_Ioo hcont hs₁_ab hs₂_ab h12 (Or.inl ⟨hf1_d, hds₂⟩)
  obtain ⟨r₃, hr₃, hfr₃⟩ := ivt_Ioo hcont hs₂_ab hs₃_ab h23 (Or.inr ⟨hf3_d, hds₂⟩)
  have hmax_ge : f s₂ ≤ f tmax := hmax hs₂_ab
  have htmax_cases : tmax ≤ u ∨ v ≤ tmax := by
    by_contra h; push Not at h; exact htmax_not ⟨h.1, h.2⟩
  rcases htmax_cases with hleft | hright
  · have ht_lt : tmax < s₁ :=
      lt_of_le_of_ne (hleft.trans hs₁.1) fun heq ↦ by rw [heq] at hmax_ge; linarith
    obtain ⟨r₁, hr₁, hfr₁⟩ :=
      ivt_Ioo hcont htmax hs₁_ab ht_lt (Or.inr ⟨hf1_d, hds₂.trans_le hmax_ge⟩)
    exact ⟨d, ⟨s₁, hs₁_ab, s₂, hs₂_ab, hf1_d, hds₂⟩, r₁, r₂, r₃,
      ⟨htmax.1.trans_lt hr₁.1, hr₁.2.trans_le hs₁_ab.2⟩,
      ⟨hs₁_ab.1.trans_lt hr₂.1, hr₂.2.trans_le hs₂_ab.2⟩,
      ⟨hs₂_ab.1.trans_lt hr₃.1, hr₃.2.trans_le hs₃_ab.2⟩,
      hr₁.2.trans hr₂.1, hr₂.2.trans hr₃.1, hfr₁, hfr₂, hfr₃⟩
  · have ht_gt : s₃ < tmax :=
      lt_of_le_of_ne (hs₃.2.trans hright) fun heq ↦ by rw [← heq] at hmax_ge; linarith
    obtain ⟨r₄, hr₄, hfr₄⟩ :=
      ivt_Ioo hcont hs₃_ab htmax ht_gt (Or.inl ⟨hf3_d, hds₂.trans_le hmax_ge⟩)
    exact ⟨d, ⟨s₁, hs₁_ab, s₂, hs₂_ab, hf1_d, hds₂⟩, r₂, r₃, r₄,
      ⟨hs₁_ab.1.trans_lt hr₂.1, hr₂.2.trans_le hs₂_ab.2⟩,
      ⟨hs₂_ab.1.trans_lt hr₃.1, hr₃.2.trans_le hs₃_ab.2⟩,
      ⟨hs₃_ab.1.trans_lt hr₄.1, hr₄.2.trans_le htmax.2⟩,
      hr₂.2.trans hr₃.1, hr₃.2.trans hr₄.1, hfr₂, hfr₃, hfr₄⟩

private lemma exists_three_eq_of_peak_or_trough {f : ℝ → ℝ} {a b u v tmin tmax : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (htmin : tmin ∈ Icc a b) (hmin : IsMinOn f (Icc a b) tmin) (htmin_not : tmin ∉ Ioo u v)
    (htmax : tmax ∈ Icc a b) (hmax : IsMaxOn f (Icc a b) tmax) (htmax_not : tmax ∉ Ioo u v)
    (hu : a ≤ u) (hv : v ≤ b)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc u v) (hs₂ : s₂ ∈ Icc u v) (hs₃ : s₃ ∈ Icc u v)
    (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (hpt : (f s₁ < f s₂ ∧ f s₃ < f s₂) ∨ (f s₂ < f s₁ ∧ f s₂ < f s₃)) :
    ∃ d : ℝ, (∃ xlo ∈ Icc a b, ∃ xhi ∈ Icc a b, f xlo < d ∧ d < f xhi) ∧
      ∃ r₁ r₂ r₃ : ℝ, r₁ ∈ Ioo a b ∧ r₂ ∈ Ioo a b ∧ r₃ ∈ Ioo a b ∧
        r₁ < r₂ ∧ r₂ < r₃ ∧ f r₁ = d ∧ f r₂ = d ∧ f r₃ = d := by
  rcases hpt with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact exists_three_eq_of_peak hcont htmax hmax htmax_not hu hv hs₁ hs₂ hs₃ h12 h23 h1 h3
  · have hmax_neg : IsMaxOn (-f) (Icc a b) tmin := fun t ht ↦ neg_le_neg (hmin ht)
    obtain ⟨d, ⟨xlo, hxlo, xhi, hxhi, hlo, hhi⟩, r₁, r₂, r₃, hr₁, hr₂, hr₃, hr12, hr23,
      hf1, hf2, hf3⟩ := exists_three_eq_of_peak hcont.neg htmin hmax_neg htmin_not hu hv hs₁ hs₂
        hs₃ h12 h23 (neg_lt_neg h1) (neg_lt_neg h3)
    simp only [Pi.neg_apply] at hlo hhi hf1 hf2 hf3
    exact ⟨-d, ⟨xhi, hxhi, xlo, hxlo, by linarith, by linarith⟩, r₁, r₂, r₃, hr₁, hr₂, hr₃,
      hr12, hr23, by linarith, by linarith, by linarith⟩

private lemma exists_interior_coord_lt {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {q₀ q_lt : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ interior K) (hq_lt : q_lt ∈ closure K)
    {d : ℝ} (hlt : q_lt 0 < d) : ∃ r ∈ interior K, r 0 < d := by
  by_cases h : q₀ 0 < d
  · exact ⟨q₀, hq₀, h⟩
  · have hden : 0 < q₀ 0 - q_lt 0 := by linarith
    set t : ℝ := (d - q_lt 0) / (2 * (q₀ 0 - q_lt 0))
    have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
    have ht_lt1 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
    refine ⟨t • q₀ + (1 - t) • q_lt, hK.combo_interior_closure_mem_interior hq₀ hq_lt
      ht_pos (sub_nonneg.mpr ht_lt1.le) (add_sub_cancel _ _), ?_⟩
    have hval : t * (q₀ 0 - q_lt 0) = (d - q_lt 0) / 2 := by dsimp [t]; field_simp [hden.ne']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

private lemma exists_interior_coord_gt {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {q₀ q_gt : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ interior K) (hq_gt : q_gt ∈ closure K)
    {d : ℝ} (hgt : d < q_gt 0) : ∃ r ∈ interior K, d < r 0 := by
  by_cases h : d < q₀ 0
  · exact ⟨q₀, hq₀, h⟩
  · have hden : 0 < q_gt 0 - q₀ 0 := by linarith
    set t : ℝ := (q_gt 0 - d) / (2 * (q_gt 0 - q₀ 0))
    have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
    have ht_lt1 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
    refine ⟨t • q₀ + (1 - t) • q_gt, hK.combo_interior_closure_mem_interior hq₀ hq_gt
      ht_pos (sub_nonneg.mpr ht_lt1.le) (add_sub_cancel _ _), ?_⟩
    have hval : t * (q_gt 0 - q₀ 0) = (q_gt 0 - d) / 2 := by dsimp [t]; field_simp [hden.ne']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

private lemma false_of_three_collinear_frontier_convex
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K) (hKint : (interior K).Nonempty)
    {d : ℝ} {p₁ p₂ p₃ q_lt q_gt : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ frontier K) (hp₂ : p₂ ∈ frontier K) (hp₃ : p₃ ∈ frontier K)
    (hp₁0 : p₁ 0 = d) (hp₂0 : p₂ 0 = d) (hp₃0 : p₃ 0 = d)
    (hp12 : p₁ 1 < p₂ 1) (hp23 : p₂ 1 < p₃ 1)
    (hq_lt : q_lt ∈ closure K) (hq_lt0 : q_lt 0 < d)
    (hq_gt : q_gt ∈ closure K) (hq_gt0 : d < q_gt 0) : False := by
  obtain ⟨q₀, hq₀⟩ := hKint
  obtain ⟨r_lt, hr_lt, hr_lt0⟩ := exists_interior_coord_lt hK hq₀ hq_lt hq_lt0
  obtain ⟨r_gt, hr_gt, hr_gt0⟩ := exists_interior_coord_gt hK hq₀ hq_gt hq_gt0
  have hden : 0 < r_gt 0 - r_lt 0 := by linarith
  set lam : ℝ := (d - r_lt 0) / (r_gt 0 - r_lt 0)
  set r : EuclideanSpace ℝ (Fin 2) := (1 - lam) • r_lt + lam • r_gt
  have hr_int : r ∈ interior K := hK.interior hr_lt hr_gt
    (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hden.le)) (div_nonneg (by linarith) hden.le)
    (sub_add_cancel _ _)
  have hr0 : r 0 = d := by
    have hval : lam * (r_gt 0 - r_lt 0) = d - r_lt 0 := by dsimp [lam]; field_simp [hden.ne']
    simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hcombo (p : EuclideanSpace ℝ (Fin 2)) (hpcl : p ∈ closure K) (hp0 : p 0 = d)
      (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h1eq : μ * r 1 + (1 - μ) * p 1 = p₂ 1) :
      p₂ ∈ interior K := by
    have hp₂_eq : μ • r + (1 - μ) • p = p₂ := by
      ext i; fin_cases i <;> dsimp
      · rw [hr0, hp0, hp₂0]; ring
      · exact h1eq
    exact hp₂_eq ▸ hK.combo_interior_closure_mem_interior hr_int hpcl hμ0
      (sub_nonneg.mpr hμ1.le) (add_sub_cancel _ _)
  rcases lt_trichotomy (r 1) (p₂ 1) with hr_lt1 | hr_eq1 | hr_gt1
  · have hden1 : 0 < p₃ 1 - r 1 := by linarith
    set μ : ℝ := (p₃ 1 - p₂ 1) / (p₃ 1 - r 1)
    have hval : μ * (p₃ 1 - r 1) = p₃ 1 - p₂ 1 := by dsimp [μ]; field_simp [hden1.ne']
    exact hp₂.2 (hcombo p₃ hp₃.1 hp₃0 μ (div_pos (by linarith) hden1)
      (by rw [div_lt_one hden1]; linarith) (by linarith))
  · have hp₂_eq : r = p₂ := by ext i; fin_cases i <;> dsimp; exacts [hr0.trans hp₂0.symm, hr_eq1]
    exact hp₂.2 (hp₂_eq ▸ hr_int)
  · have hden1 : 0 < r 1 - p₁ 1 := by linarith
    set μ : ℝ := (p₂ 1 - p₁ 1) / (r 1 - p₁ 1)
    have hval : μ * (r 1 - p₁ 1) = p₂ 1 - p₁ 1 := by dsimp [μ]; field_simp [hden1.ne']
    exact hp₂.2 (hcombo p₁ hp₁.1 hp₁0 μ (div_pos (by linarith) hden1)
      (by rw [div_lt_one hden1]; linarith) (by linarith))

private lemma exists_line_of_convex_interior_empty
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K) (hK_empty : interior K = ∅)
    (hK_ne : K.Nonempty) :
    ∃ x₀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ ∀ y ∈ K, ∃ r : ℝ, y = x₀ + r • u := by
  obtain ⟨p₀, hp₀⟩ := hK_ne
  by_cases hsub : ∀ p₁ ∈ K, p₁ = p₀
  · exact ⟨p₀, !₂[1, 0], fun h ↦ by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
      fun y hy ↦ ⟨0, by simp [hsub y hy]⟩⟩
  · push Not at hsub
    obtain ⟨p₁, hp₁, hp₁_ne⟩ := hsub
    set u : EuclideanSpace ℝ (Fin 2) := p₁ - p₀
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hp₁_ne
    by_cases hline : ∀ p₂ ∈ K, ∃ r : ℝ, p₂ = p₀ + r • u
    · exact ⟨p₀, u, hu_ne, hline⟩
    · push Not at hline
      obtain ⟨p₂, hp₂, hp₂_not⟩ := hline
      set v : EuclideanSpace ℝ (Fin 2) := p₂ - p₀
      let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun z ↦ z 0 • u + z 1 • v
          map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            smul_add, smul_smul] }
      have hL_inj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        have hsum : z 0 • u + z 1 • v = 0 := hz
        by_cases hz1 : z 1 = 0
        · rw [hz1, zero_smul, add_zero] at hsum
          have hz0 := (smul_eq_zero.mp hsum).resolve_right hu_ne
          ext i; fin_cases i <;> simpa using ‹_›
        · exfalso; apply hp₂_not (-z 0 / z 1)
          have hzv : z 1 • v = -(z 0 • u) := eq_neg_of_add_eq_zero_right hsum
          have hv_eq : v = (-z 0 / z 1) • u := by
            calc v = (z 1)⁻¹ • (z 1 • v) := (inv_smul_smul₀ hz1 v).symm
              _ = (z 1)⁻¹ • (-(z 0 • u)) := by rw [hzv]
              _ = (-z 0 / z 1) • u := by rw [smul_neg, smul_smul, neg_div, neg_smul]; ring_nf
          dsimp only [v] at hv_eq; exact eq_add_of_sub_eq' hv_eq
      let e_lin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
      let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
        e_lin.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft p₀)
      let T : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}
      have hT_open : IsOpen T :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
              (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const))
      have hT_sub : e '' T ⊆ K := by
        rintro _ ⟨z, hz, rfl⟩
        have hez : e z = (1 - z 0 - z 1) • p₀ + z 0 • p₁ + z 1 • p₂ := by
          change p₀ + (z 0 • (p₁ - p₀) + z 1 • (p₂ - p₀)) = _; module
        have h12 : 0 < 1 - z 0 - z 1 := by linarith [hz.2.2]
        have hne1 : 1 - z 1 ≠ 0 := by linarith [hz.1, hz.2.2]
        have hconv1 : ((1 - z 0 - z 1) / (1 - z 1)) • p₀ + (z 0 / (1 - z 1)) • p₁ ∈ K := by
          refine hK hp₀ hp₁ (div_nonneg h12.le (by linarith [hz.1, hz.2.2]))
            (div_nonneg hz.1.le (by linarith [hz.1, hz.2.2])) ?_
          field_simp [hne1]; ring
        have hconv2 := hK hconv1 hp₂ (by linarith [hz.1, hz.2.2]) hz.2.1.le (sub_add_cancel _ _)
        rwa [hez, ← show (1 - z 1) • (((1 - z 0 - z 1) / (1 - z 1)) • p₀ +
            (z 0 / (1 - z 1)) • p₁) + z 1 • p₂ = (1 - z 0 - z 1) • p₀ + z 0 • p₁ + z 1 • p₂ by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne1, mul_div_cancel₀ _ hne1]]
      have hne_int : e !₂[(1 / 4 : ℝ), 1 / 4] ∈ interior K :=
        interior_maximal hT_sub (e.isOpenMap T hT_open) ⟨!₂[1 / 4, 1 / 4], by
          simp only [T, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num, rfl⟩
      rw [hK_empty] at hne_int; exact hne_int.elim

private lemma monotoneOn_or_antitoneOn_of_continuousOn_injOn_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hinj : InjOn f (Ioo a b)) :
    MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
  by_contra h; push Not at h
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h23, hpt⟩ := exists_triple_peak_or_trough h.1 h.2
  rcases hpt with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · set d := (max (f s₁) (f s₃) + f s₂) / 2
    have hmax : max (f s₁) (f s₃) < f s₂ := max_lt h1 h3
    have h1d : f s₁ < d := by dsimp [d]; linarith [le_max_left (f s₁) (f s₃)]
    have h3d : f s₃ < d := by dsimp [d]; linarith [le_max_right (f s₁) (f s₃)]
    have hd2 : d < f s₂ := by dsimp [d]; linarith
    obtain ⟨r₁, hr₁, hfr₁⟩ := ivt_Ioo hcont hs₁ hs₂ h12 (Or.inl ⟨h1d, hd2⟩)
    obtain ⟨r₂, hr₂, hfr₂⟩ := ivt_Ioo hcont hs₂ hs₃ h23 (Or.inr ⟨h3d, hd2⟩)
    exact (hr₁.2.trans hr₂.1).ne (hinj ⟨hs₁.1.trans_lt hr₁.1, hr₁.2.trans_le hs₂.2⟩
      ⟨hs₂.1.trans_lt hr₂.1, hr₂.2.trans_le hs₃.2⟩ (hfr₁.trans hfr₂.symm))
  · set d := (f s₂ + min (f s₁) (f s₃)) / 2
    have hmin : f s₂ < min (f s₁) (f s₃) := lt_min h1 h3
    have hd1 : d < f s₁ := by dsimp [d]; linarith [min_le_left (f s₁) (f s₃)]
    have hd3 : d < f s₃ := by dsimp [d]; linarith [min_le_right (f s₁) (f s₃)]
    have h2d : f s₂ < d := by dsimp [d]; linarith
    obtain ⟨r₁, hr₁, hfr₁⟩ := ivt_Ioo hcont hs₁ hs₂ h12 (Or.inr ⟨h2d, hd1⟩)
    obtain ⟨r₂, hr₂, hfr₂⟩ := ivt_Ioo hcont hs₂ hs₃ h23 (Or.inl ⟨h2d, hd3⟩)
    exact (hr₁.2.trans hr₂.1).ne (hinj ⟨hs₁.1.trans_lt hr₁.1, hr₁.2.trans_le hs₂.2⟩
      ⟨hs₂.1.trans_lt hr₂.1, hr₂.2.trans_le hs₃.2⟩ (hfr₁.trans hfr₂.symm))

private lemma ordered_triple_of_ne {K : Set (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ frontier K) (hb : b ∈ frontier K)
    (hc : c ∈ frontier K) (ha0 : a 0 = d) (hb0 : b 0 = d) (hc0 : c 0 = d)
    (hab : a 1 ≠ b 1) (hac : a 1 ≠ c 1) (hbc : b 1 ≠ c 1) :
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2), p₁ ∈ frontier K ∧ p₂ ∈ frontier K ∧ p₃ ∈ frontier K ∧
      p₁ 0 = d ∧ p₂ 0 = d ∧ p₃ 0 = d ∧ p₁ 1 < p₂ 1 ∧ p₂ 1 < p₃ 1 := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, ha, hb, hc, ha0, hb0, hc0, h1, h3⟩
  · exact ⟨a, c, b, ha, hc, hb, ha0, hc0, hb0, h2, h3⟩
  · exfalso; linarith
  · exact ⟨c, a, b, hc, ha, hb, hc0, ha0, hb0, h2, h1⟩
  · exact ⟨b, a, c, hb, ha, hc, hb0, ha0, hc0, h1, h2⟩
  · exfalso; linarith
  · exact ⟨b, c, a, hb, hc, ha, hb0, hc0, ha0, h3, h2⟩
  · exact ⟨c, b, a, hc, hb, ha, hc0, hb0, ha0, h3, h1⟩

private lemma monotoneOn_or_antitoneOn_zero_coord {a b u v tmin tmax : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hab : a < b) (hcont : ContinuousOn β (Icc a b))
    (hinj : InjOn β (Ioo a b)) (harc : IsConvexCurveArc (β '' Icc a b))
    (htmin : tmin ∈ Icc a b) (hmin : IsMinOn (fun t ↦ (β t) 0) (Icc a b) tmin)
    (htmin_not : tmin ∉ Ioo u v)
    (htmax : tmax ∈ Icc a b) (hmax : IsMaxOn (fun t ↦ (β t) 0) (Icc a b) tmax)
    (htmax_not : tmax ∉ Ioo u v) (hu : a ≤ u) (hv : v ≤ b) :
    MonotoneOn (fun t ↦ (β t) 0) (Icc u v) ∨ AntitoneOn (fun t ↦ (β t) 0) (Icc u v) := by
  obtain ⟨K, hK, hsub⟩ := harc
  by_cases hKint : (interior K).Nonempty
  · by_contra h; push Not at h
    obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h23, hpt⟩ := exists_triple_peak_or_trough h.1 h.2
    have hcont0 : ContinuousOn (fun t ↦ (β t) 0) (Icc a b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hcont
    obtain ⟨d, ⟨xlo, hxlo, xhi, hxhi, hlo_lt, hhi_gt⟩, r₁, r₂, r₃, hr₁, hr₂, hr₃, hr12, hr23,
      hfr₁, hfr₂, hfr₃⟩ := exists_three_eq_of_peak_or_trough hcont0 htmin hmin htmin_not
        htmax hmax htmax_not hu hv hs₁ hs₂ hs₃ h12 h23 hpt
    have hy_ne (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
        (hfx : (β x) 0 = d) (hfy : (β y) 0 = d) : (β x) 1 ≠ (β y) 1 := fun heq ↦ hxy.ne <|
      hinj hx hy (by ext i; fin_cases i <;> dsimp; exacts [hfx.trans hfy.symm, heq])
    obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁0, hp₂0, hp₃0, hp12, hp23⟩ := ordered_triple_of_ne
      (hsub ⟨r₁, Ioo_subset_Icc_self hr₁, rfl⟩) (hsub ⟨r₂, Ioo_subset_Icc_self hr₂, rfl⟩)
      (hsub ⟨r₃, Ioo_subset_Icc_self hr₃, rfl⟩) hfr₁ hfr₂ hfr₃
      (hy_ne r₁ r₂ hr₁ hr₂ hr12 hfr₁ hfr₂) (hy_ne r₁ r₃ hr₁ hr₃ (hr12.trans hr23) hfr₁ hfr₃)
      (hy_ne r₂ r₃ hr₂ hr₃ hr23 hfr₂ hfr₃)
    exact false_of_three_collinear_frontier_convex hK hKint hp₁ hp₂ hp₃ hp₁0 hp₂0 hp₃0 hp12 hp23
      (hsub ⟨xlo, hxlo, rfl⟩).1 hlo_lt (hsub ⟨xhi, hxhi, rfl⟩).1 hhi_gt
  · rw [not_nonempty_iff_eq_empty] at hKint
    have hK_ne : K.Nonempty := by
      have hba : β a ∈ frontier K := hsub ⟨a, left_mem_Icc.mpr hab.le, rfl⟩
      by_contra hKe; rw [not_nonempty_iff_eq_empty.mp hKe, frontier_empty] at hba; exact hba
    obtain ⟨x₀, w, hw_ne, hline⟩ := exists_line_of_convex_interior_empty hK hKint hK_ne
    let L : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun y ↦ y - x₀) ⁻¹' ((Submodule.span ℝ {w} : Submodule ℝ _) : Set _)
    have hL_closed : IsClosed L :=
      (Submodule.span ℝ {w}).isClosed_of_finiteDimensional.preimage
        (continuous_id.sub continuous_const)
    have hK_sub : K ⊆ L := fun y hy ↦ by
      obtain ⟨r, rfl⟩ := hline y hy
      simp only [L, mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton,
        add_sub_cancel_left]
      exact ⟨r, rfl⟩
    have hfr_sub : frontier K ⊆ L :=
      frontier_subset_closure.trans (closure_minimal hK_sub hL_closed)
    let r : ℝ → ℝ := fun t ↦ ⟪β t - x₀, w⟫ / ‖w‖ ^ 2
    have hr_eq : ∀ t ∈ Icc a b, β t = x₀ + r t • w := by
      intro t ht
      have hmem := hfr_sub (hsub ⟨t, ht, rfl⟩)
      simp only [L, mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hbc : β t = x₀ + c • w := eq_add_of_sub_eq' hc.symm
      have hrc : r t = c := by
        dsimp [r]; rw [hbc, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))]
      rwa [hrc]
    have hr_cont : ContinuousOn r (Icc a b) := by
      have hc : ContinuousOn (fun t ↦ ⟪β t - x₀, w⟫ / ‖w‖ ^ 2) (Icc a b) :=
        ((hcont.sub continuousOn_const).inner continuousOn_const).div_const _
      exact hc
    have hr_inj : InjOn r (Ioo a b) := fun t₁ ht₁ t₂ ht₂ heq ↦ hinj ht₁ ht₂ (by
      rw [hr_eq t₁ (Ioo_subset_Icc_self ht₁), hr_eq t₂ (Ioo_subset_Icc_self ht₂), heq])
    have hmono_r := monotoneOn_or_antitoneOn_of_continuousOn_injOn_Ioo hr_cont hr_inj
    have hsub_uv : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    have hcoord (t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Icc u v) (ht₂ : t₂ ∈ Icc u v) :
        (β t₁) 0 - (β t₂) 0 = (r t₁ - r t₂) * w 0 := by
      rw [hr_eq t₁ (hsub_uv ht₁), hr_eq t₂ (hsub_uv ht₂)]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rcases le_total (w 0) 0 with hw0_le | hw0_ge <;> rcases hmono_r with hr_m | hr_a
    · exact Or.inr fun t₁ ht₁ t₂ ht₂ h12 ↦ by
        have hrm := hr_m (hsub_uv ht₁) (hsub_uv ht₂) h12
        dsimp only; nlinarith [hcoord t₁ t₂ ht₁ ht₂]
    · exact Or.inl fun t₁ ht₁ t₂ ht₂ h12 ↦ by
        have hra := hr_a (hsub_uv ht₁) (hsub_uv ht₂) h12
        dsimp only; nlinarith [hcoord t₁ t₂ ht₁ ht₂]
    · exact Or.inl fun t₁ ht₁ t₂ ht₂ h12 ↦ by
        have hrm := hr_m (hsub_uv ht₁) (hsub_uv ht₂) h12
        dsimp only; nlinarith [hcoord t₁ t₂ ht₁ ht₂]
    · exact Or.inr fun t₁ ht₁ t₂ ht₂ h12 ↦ by
        have hra := hr_a (hsub_uv ht₁) (hsub_uv ht₂) h12
        dsimp only; nlinarith [hcoord t₁ t₂ ht₁ ht₂]

/-- On a convex curve arc `β : [a, b] → ℝ²` injective on `(a, b)`, any coordinate `i : Fin 2`
is monotone (nondecreasing or nonincreasing) on every subinterval `[u, v] ⊆ [a, b]` whose open
interior `(u, v)` avoids a global minimum and a global maximum of `(β ·) i` on `[a, b]`. -/
theorem monotoneOn_or_antitoneOn_coord_of_isConvexCurveArc {a b u v tmin tmax : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hab : a < b) (hcont : ContinuousOn β (Icc a b))
    (hinj : InjOn β (Ioo a b)) (harc : IsConvexCurveArc (β '' Icc a b)) (i : Fin 2)
    (htmin : tmin ∈ Icc a b) (hmin : IsMinOn (fun t ↦ (β t) i) (Icc a b) tmin)
    (htmin_not : tmin ∉ Ioo u v)
    (htmax : tmax ∈ Icc a b) (hmax : IsMaxOn (fun t ↦ (β t) i) (Icc a b) tmax)
    (htmax_not : tmax ∉ Ioo u v) (hu : a ≤ u) (hv : v ≤ b) :
    MonotoneOn (fun t ↦ (β t) i) (Icc u v) ∨ AntitoneOn (fun t ↦ (β t) i) (Icc u v) := by
  fin_cases i
  · exact monotoneOn_or_antitoneOn_zero_coord hab hcont hinj harc htmin hmin htmin_not
      htmax hmax htmax_not hu hv
  · let β' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ swapCoordsEquiv (β t)
    have hcont' : ContinuousOn β' (Icc a b) :=
      swapCoordsEquiv.toContinuousLinearEquiv.continuous.comp_continuousOn hcont
    have hinj' : InjOn β' (Ioo a b) := fun x hx y hy heq ↦
      hinj hx hy (swapCoordsEquiv.injective heq)
    have harc' : IsConvexCurveArc (β' '' Icc a b) := by
      have himg : β' '' Icc a b = swapCoordsEquiv '' (β '' Icc a b) := (Set.image_image _ _ _).symm
      rw [himg]; exact harc.comp_linearEquiv swapCoordsEquiv
    exact monotoneOn_or_antitoneOn_zero_coord hab hcont' hinj' harc' htmin hmin htmin_not
      htmax hmax htmax_not hu hv

/-- **Coordinate monotonicity subdivision on convex arcs**: if `a < b`, `β` is continuous on
`[a, b]`, injective on `(a, b)`, and `β '' Icc a b` is a convex curve arc, then `[a, b]` admits
a partition into `m` subintervals (`1 ≤ m ≤ 5`) on each of which both coordinates `(β ·) 0` and
`(β ·) 1` are monotone (nondecreasing or nonincreasing). -/
theorem exists_subdivision_coord_monotone_of_isConvexCurveArc {a b : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hab : a < b) (hcont : ContinuousOn β (Icc a b))
    (hinj : InjOn β (Ioo a b)) (harc : IsConvexCurveArc (β '' Icc a b)) :
    ∃ (m : ℕ), 1 ≤ m ∧ m ≤ 5 ∧
      ∃ τ : Fin (m + 1) → ℝ, StrictMono τ ∧ τ 0 = a ∧ τ (Fin.last m) = b ∧
        ∀ j : Fin m, ∀ i : Fin 2,
          MonotoneOn (fun t ↦ (β t) i) (Icc (τ j.castSucc) (τ j.succ)) ∨
            AntitoneOn (fun t ↦ (β t) i) (Icc (τ j.castSucc) (τ j.succ)) := by
  classical
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  have hc0 : ContinuousOn (fun t ↦ (β t) 0) (Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hcont
  have hc1 : ContinuousOn (fun t ↦ (β t) 1) (Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hcont
  obtain ⟨t0_min, ht0_min, h0_min⟩ := isCompact_Icc.exists_isMinOn hne hc0
  obtain ⟨t0_max, ht0_max, h0_max⟩ := isCompact_Icc.exists_isMaxOn hne hc0
  obtain ⟨t1_min, ht1_min, h1_min⟩ := isCompact_Icc.exists_isMinOn hne hc1
  obtain ⟨t1_max, ht1_max, h1_max⟩ := isCompact_Icc.exists_isMaxOn hne hc1
  let P : Finset ℝ := {a, b, t0_min, t0_max, t1_min, t1_max}
  have hP_sub : ∀ x ∈ P, x ∈ Icc a b := by
    intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [left_mem_Icc.mpr hab.le, right_mem_Icc.mpr hab.le, ht0_min, ht0_max, ht1_min, ht1_max]
  have ha_mem : a ∈ P := by simp [P]
  have hb_mem : b ∈ P := by simp [P]
  have hcard_ge : 2 ≤ P.card := by
    have h2 : ({a, b} : Finset ℝ) ⊆ P := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha_mem
      · rw [Finset.mem_singleton.mp hx']; exact hb_mem
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ P.card := Finset.card_le_card h2
  have hcard_le : P.card ≤ 6 :=
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans (by simp)
  set m : ℕ := P.card - 1
  have hm_eq : P.card = m + 1 := by omega
  let τ : Fin (m + 1) → ℝ := fun k ↦ P.orderEmbOfFin hm_eq k
  have hτ_mono : StrictMono τ := (P.orderEmbOfFin hm_eq).strictMono
  have hτ_mem : ∀ k, τ k ∈ P := fun k ↦ P.orderEmbOfFin_mem hm_eq k
  have hτ_range : Set.range τ = (P : Set ℝ) := P.range_orderEmbOfFin hm_eq
  have hτ0 : τ 0 = a := by
    obtain ⟨k, hk⟩ : a ∈ Set.range τ := hτ_range.symm ▸ Finset.mem_coe.mpr ha_mem
    exact le_antisymm (hk ▸ hτ_mono.monotone (Fin.zero_le k)) (hP_sub _ (hτ_mem 0)).1
  have hτm : τ (Fin.last m) = b := by
    obtain ⟨k, hk⟩ : b ∈ Set.range τ := hτ_range.symm ▸ Finset.mem_coe.mpr hb_mem
    exact le_antisymm (hP_sub _ (hτ_mem (Fin.last m))).2 (hk ▸ hτ_mono.monotone (Fin.le_last k))
  have havoid : ∀ j : Fin m, ∀ z ∈ P, z ∉ Ioo (τ j.castSucc) (τ j.succ) := by
    intro j z hzP ⟨hz1, hz2⟩
    obtain ⟨k, rfl⟩ : z ∈ Set.range τ := hτ_range.symm ▸ Finset.mem_coe.mpr hzP
    have hv1 : j.1 < k.1 := hτ_mono.lt_iff_lt.mp hz1
    have hv2 : k.1 < j.1 + 1 := hτ_mono.lt_iff_lt.mp hz2
    omega
  refine ⟨m, by omega, by omega, τ, hτ_mono, hτ0, hτm, fun j i ↦ ?_⟩
  have hu : a ≤ τ j.castSucc := (hP_sub _ (hτ_mem j.castSucc)).1
  have hv : τ j.succ ≤ b := (hP_sub _ (hτ_mem j.succ)).2
  fin_cases i
  · exact monotoneOn_or_antitoneOn_coord_of_isConvexCurveArc hab hcont hinj harc 0
      ht0_min h0_min (havoid j t0_min (by simp [P]))
      ht0_max h0_max (havoid j t0_max (by simp [P])) hu hv
  · exact monotoneOn_or_antitoneOn_coord_of_isConvexCurveArc hab hcont hinj harc 1
      ht1_min h1_min (havoid j t1_min (by simp [P]))
      ht1_max h1_max (havoid j t1_max (by simp [P])) hu hv

private lemma sum_abs_sub_le_of_monotoneOn_or_antitoneOn {u v : ℝ} (huv : u ≤ v)
    {f : ℝ → ℝ} (hm : MonotoneOn f (Icc u v) ∨ AntitoneOn f (Icc u v))
    {k : ℕ} {s : ℕ → ℝ} (hs_mono : Monotone s) (hs_mem : ∀ i, s i ∈ Icc u v) :
    ∑ i ∈ Finset.range k, |f (s (i + 1)) - f (s i)| ≤ |f v - f u| := by
  rcases hm with hmon | hant
  · have hterm (i : ℕ) : |f (s (i + 1)) - f (s i)| = f (s (i + 1)) - f (s i) :=
      abs_of_nonneg (sub_nonneg.mpr (hmon (hs_mem i) (hs_mem (i + 1)) (hs_mono (Nat.le_succ i))))
    simp_rw [hterm, Finset.sum_range_sub (fun j ↦ f (s j))]
    exact (sub_le_sub (hmon (hs_mem k) (right_mem_Icc.mpr huv) (hs_mem k).2)
      (hmon (left_mem_Icc.mpr huv) (hs_mem 0) (hs_mem 0).1)).trans (le_abs_self _)
  · have hterm (i : ℕ) : |f (s (i + 1)) - f (s i)| = f (s i) - f (s (i + 1)) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (hant (hs_mem i) (hs_mem (i + 1))
        (hs_mono (Nat.le_succ i))))
    simp_rw [hterm]
    have hsub : ∀ n : ℕ, ∑ i ∈ Finset.range n, (f (s i) - f (s (i + 1))) = f (s 0) - f (s n) := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsub k, abs_sub_comm]
    exact (sub_le_sub (hant (left_mem_Icc.mpr huv) (hs_mem 0) (hs_mem 0).1)
      (hant (hs_mem k) (right_mem_Icc.mpr huv) (hs_mem k).2)).trans (le_abs_self _)

/-- A planar curve on `[u, v]` whose Cartesian coordinates are both monotone (nondecreasing or
nonincreasing) has finite total variation bounded by `|Δx| + |Δy|`. -/
theorem curveLength_domRestrict_le_of_coord_monotone {u v : ℝ} (huv : u ≤ v)
    {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm0 : MonotoneOn (fun t ↦ (β t) 0) (Icc u v) ∨
      AntitoneOn (fun t ↦ (β t) 0) (Icc u v))
    (hm1 : MonotoneOn (fun t ↦ (β t) 1) (Icc u v) ∨
      AntitoneOn (fun t ↦ (β t) 1) (Icc u v)) :
    curveLength ((Icc u v).domRestrict β) ≤
      ENNReal.ofReal (|(β v) 0 - (β u) 0| + |(β v) 1 - (β u) 1|) := by
  rw [curveLength_domRestrict, eVariationOn]
  refine iSup_le fun ⟨k, s, hs_mono, hs_mem⟩ ↦ ?_
  have hstep (i : Fin k) :
      edist (β (s (i.1 + 1))) (β (s i.1)) ≤
        ENNReal.ofReal (|(β (s (i.1 + 1))) 0 - (β (s i.1)) 0| +
          |(β (s (i.1 + 1))) 1 - (β (s i.1)) 1|) := by
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_finTwo]
    simp only [PiLp.sub_apply]
    nlinarith [abs_nonneg ((β (s (i.1 + 1))) 0 - (β (s i.1)) 0),
      abs_nonneg ((β (s (i.1 + 1))) 1 - (β (s i.1)) 1),
      sq_abs ((β (s (i.1 + 1))) 0 - (β (s i.1)) 0),
      sq_abs ((β (s (i.1 + 1))) 1 - (β (s i.1)) 1)]
  calc ∑ i ∈ Finset.range k, edist (β (s (i + 1))) (β (s i))
      ≤ ∑ i ∈ Finset.range k,
          ENNReal.ofReal (|(β (s (i + 1))) 0 - (β (s i)) 0| +
            |(β (s (i + 1))) 1 - (β (s i)) 1|) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_le_sum fun i _ ↦ hstep i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range k,
          (|(β (s (i + 1))) 0 - (β (s i)) 0| + |(β (s (i + 1))) 1 - (β (s i)) 1|)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
    _ = ENNReal.ofReal ((∑ i ∈ Finset.range k, |(β (s (i + 1))) 0 - (β (s i)) 0|) +
          ∑ i ∈ Finset.range k, |(β (s (i + 1))) 1 - (β (s i)) 1|) := by rw [Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal (|(β v) 0 - (β u) 0| + |(β v) 1 - (β u) 1|) :=
        ENNReal.ofReal_le_ofReal (add_le_add
          (sum_abs_sub_le_of_monotoneOn_or_antitoneOn huv hm0 hs_mono hs_mem)
          (sum_abs_sub_le_of_monotoneOn_or_antitoneOn huv hm1 hs_mono hs_mem))

/-- Every continuous convex curve arc injective on `(a, b)` is rectifiable. -/
theorem isRectifiableCurve_domRestrict_of_isConvexCurveArc {a b : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hab : a < b) (hcont : ContinuousOn β (Icc a b))
    (hinj : InjOn β (Ioo a b)) (harc : IsConvexCurveArc (β '' Icc a b)) :
    IsRectifiableCurve ((Icc a b).domRestrict β) := by
  obtain ⟨m, _, _, τ, hτ_mono, hτ0, hτm, hcoord⟩ :=
    exists_subdivision_coord_monotone_of_isConvexCurveArc hab hcont hinj harc
  rw [isRectifiableCurve_iff, curveLength_domRestrict]
  let τ' : ℕ → ℝ := fun k ↦ if h : k < m + 1 then τ ⟨k, h⟩ else b
  have hτ'_mono : Monotone τ' := fun i j hij ↦ by
    dsimp only [τ']; split_ifs with hi hj hj
    · exact hτ_mono.monotone (Fin.mk_le_mk.mpr hij)
    · rw [← hτm]; exact hτ_mono.monotone (Fin.le_last _)
    · omega
    · exact le_rfl
  have hsum : eVariationOn β (Icc a b) =
      ∑ k ∈ Finset.range m, eVariationOn β (Icc (τ' k) (τ' (k + 1))) := by
    have h0 : τ' 0 = a := by dsimp only [τ']; split_ifs <;> [exact hτ0; omega]
    have hm : τ' m = b := by
      dsimp only [τ']; split_ifs with h
      · exact (congrArg τ (Fin.ext rfl)).trans hτm
      · omega
    rw [← h0, ← hm]; exact (eVariationOn.sum' β hτ'_mono).symm
  rw [hsum]
  refine ENNReal.sum_lt_top.mpr fun k hk ↦ ?_
  have hk_lt : k < m := Finset.mem_range.mp hk
  let j : Fin m := ⟨k, hk_lt⟩
  have hk0 : τ' k = τ j.castSucc := by dsimp only [τ']; split_ifs with h <;> [rfl; omega]
  have hk1 : τ' (k + 1) = τ j.succ := by dsimp only [τ']; split_ifs with h <;> [rfl; omega]
  rw [hk0, hk1, ← curveLength_domRestrict]
  exact (curveLength_domRestrict_le_of_coord_monotone (hτ_mono j.castSucc_lt_succ).le
    (hcoord j 0) (hcoord j 1)).trans_lt ENNReal.ofReal_lt_top

end CoordinateMonotonicity

end Geometry

end
