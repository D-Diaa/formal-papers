module

public import PaperLib.Probability.SpikedSampleCovariance.EntryTruncation
public import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
public import PaperLib.Probability.SpikedSampleCovariance.QuadraticMoment
public import PaperLib.Probability.SpikedSampleCovariance.BbpResolventAlgebra
public import PaperLib.Probability.SpikedSampleCovariance.ResolventConcentration
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinStability

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Scaled Square-Root Sample Resolvents and Column-Level Variance Bounds

This module provides the shared probabilistic setup for the scaled square-root sample matrix
`scaledSqrtMul B Z = n⁻¹/² B¹/² Z`:

1. **Matrix setup, clamping, and measurability**:
   `ProbabilityTheory.scaledSqrtMul`, `ProbabilityTheory.clampVec`, `ProbabilityTheory.clampCols`,
   exact norm identities `l2_opNorm_cfc_sqrt_eq` and `l2_opNorm_map_ofReal_eq`, quadratic-form and
   trace norm bounds, and measurability of `gramRes`, `compRes`, `looBeta`, and weighted traces on
   column space.
2. **Weighted Silverstein master trace identity and column conditioning**:
   `silverstein_weighted_trace_identity`, `integral_coordExpect_complex`,
   `integral_norm_quadForm_col_sub_trace_pow_two_pow_le`, and `integral_quadForm_col_eq_trace`.
3. **Column-level resolvent variances and mean Stieltjes properties**:
   `sq_integral_mul_le_mul_integral_sq`,
   `variance_resolventTransform_companionSampleCovariance_le`, `variance_trace_gramRes_mul_le`,
   and `mean_companionStieltjes_props`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Scaled square-root matrices, clamping, and measurability -/

section ScaledMatrixSetup

/-- The scaled square-root sample matrix `n⁻¹/² B¹/² Z` whose Gram matrix is
`anisotropicSampleCovariance B Z` and whose companion matrix is
`companionSampleCovariance B Z`. -/
def scaledSqrtMul {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt B * Z)

theorem scaledSqrtMul_def {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) :
    scaledSqrtMul B Z = (Real.sqrt (n : ℝ))⁻¹ • (CFC.sqrt B * Z) := by rfl

@[simp]
theorem scaledSqrtMul_zero_right {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    scaledSqrtMul B (0 : Matrix (Fin p) (Fin n) ℝ) = 0 := by
  rw [scaledSqrtMul_def, Matrix.mul_zero, smul_zero]

/-- Coordinatewise clamping of a real vector to `[-B, B]`. -/
def clampVec {p : ℕ} (B : ℝ) (u : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ max (-B) (min B (u i))

theorem clampVec_def {p : ℕ} (B : ℝ) (u : Fin p → ℝ) :
    clampVec B u = fun i ↦ max (-B) (min B (u i)) := by rfl

@[simp]
theorem clampVec_apply {p : ℕ} (B : ℝ) (u : Fin p → ℝ) (i : Fin p) :
    clampVec B u i = max (-B) (min B (u i)) := by rfl

/-- Columnwise clamping of a tuple of column vectors to `[-B, B]`. -/
def clampCols {p n : ℕ} (B : ℝ) (Y : Fin n → Fin p → ℝ) : Fin n → Fin p → ℝ :=
  fun j ↦ clampVec B (Y j)

theorem clampCols_def {p n : ℕ} (B : ℝ) (Y : Fin n → Fin p → ℝ) :
    clampCols B Y = fun j ↦ clampVec B (Y j) := by rfl

@[simp]
theorem clampCols_apply {p n : ℕ} (B : ℝ) (Y : Fin n → Fin p → ℝ) (j : Fin n) :
    clampCols B Y j = clampVec B (Y j) := by rfl

theorem abs_clampVec_le {p : ℕ} {B : ℝ} (hB : 0 ≤ B) (u : Fin p → ℝ) (i : Fin p) :
    |clampVec B u i| ≤ B := by
  rw [clampVec_apply, abs_le]
  exact ⟨le_max_left (-B) _, max_le (by linarith) (min_le_left B _)⟩

theorem clampVec_eq_self {p : ℕ} {B : ℝ} {u : Fin p → ℝ} (hu : ∀ i, |u i| ≤ B) :
    clampVec B u = u := by
  funext i
  rw [clampVec_apply, min_eq_right (abs_le.mp (hu i)).2, max_eq_right (abs_le.mp (hu i)).1]

theorem clampCols_eq_self {p n : ℕ} {B : ℝ} {Y : Fin n → Fin p → ℝ}
    (hY : ∀ j i, |Y j i| ≤ B) : clampCols B Y = Y :=
  funext fun j ↦ clampVec_eq_self (hY j)

theorem measurable_clampVec {p : ℕ} (B : ℝ) : Measurable (clampVec (p := p) B) :=
  measurable_pi_iff.2 fun i ↦
    measurable_const.max (measurable_const.min (measurable_pi_apply i))

theorem measurable_clampCols {p n : ℕ} (B : ℝ) :
    Measurable (clampCols (p := p) (n := n) B) :=
  measurable_pi_iff.2 fun j ↦ (measurable_clampVec B).comp (measurable_pi_apply j)

theorem compRes_scaledSqrtMul_eq {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (Z : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    compRes (scaledSqrtMul B Z) z =
      ((Matrix.companionSampleCovariance B Z).map Complex.ofReal - z • 1)⁻¹ := by
  rw [compRes_def, Matrix.companionSampleCovariance_map_ofReal_eq hB Z, scaledSqrtMul_def]

theorem resolventTransform_companionSampleCovariance_eq_trace_compRes {p n : ℕ}
    [Nonempty (Fin n)] {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((Matrix.companionSampleCovariance B Z).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB Z) : Measure ℝ) z =
      ((n : ℂ)⁻¹) * (compRes (scaledSqrtMul B Z) z).trace := by
  rw [Matrix.resolventTransform_spectralMeasure_real _ hz, Fintype.card_fin,
    compRes_scaledSqrtMul_eq hB Z z]

theorem zeroCol_scaledSqrtMul_eq {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → ℝ) (j : Fin n) :
    zeroCol (scaledSqrtMul B (matrixOfCols Y)) j =
      scaledSqrtMul B (matrixOfCols (Function.update Y j 0)) := by
  ext i l
  by_cases hlj : l = j
  · subst hlj
    simp only [zeroCol_apply_same, scaledSqrtMul_def, Matrix.smul_apply, Matrix.mul_apply,
      matrixOfCols_apply, Function.update_self, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, smul_zero]
  · simp only [zeroCol_apply_ne _ _ hlj, scaledSqrtMul_def, Matrix.smul_apply,
      Matrix.mul_apply, matrixOfCols_apply, Function.update_of_ne hlj]

theorem colVecC_scaledSqrtMul_eq {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    colVecC (scaledSqrtMul B Z) j =
      ((Real.sqrt (n : ℝ))⁻¹ : ℂ) •
        ((CFC.sqrt B).map Complex.ofReal *ᵥ fun i ↦ (Z i j : ℂ)) := by
  ext i
  simp only [colVecC_apply, scaledSqrtMul_def, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sum]

theorem l2_opNorm_cfc_sqrt_eq {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) :
    ‖CFC.sqrt B‖ = Real.sqrt ‖B‖ := by
  have hS_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  have hS_T : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hnorm_sq : ‖CFC.sqrt B‖ * ‖CFC.sqrt B‖ = ‖B‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt B)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_T, hS_sq] at h1
    exact h1.symm
  rw [← hnorm_sq, Real.sqrt_mul_self (norm_nonneg _)]

theorem l2_opNorm_map_ofReal_eq {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (M.map Complex.ofReal)
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self M
  have hmat : (M.map Complex.ofReal)ᴴ * M.map Complex.ofReal =
      (Mᵀ * M).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hH : (Mᵀ * M).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
  have hHc : ((Mᵀ * M).map Complex.ofReal).IsHermitian := Matrix.bbpHerm_map_ofReal hH
  have hpsd_r : (Mᵀ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hpsd_c : ((Mᵀ * M).map Complex.ofReal).PosSemidef := by
    rw [← hmat]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsq : ‖M.map Complex.ofReal‖ * ‖M.map Complex.ofReal‖ = ‖M‖ * ‖M‖ := by
    rw [← h1, ← h2, hmat, Matrix.conjTranspose_eq_transpose_of_trivial]
    by_cases hn : Nonempty (Fin n)
    · rw [Matrix.PosSemidef.l2_opNorm_eq_eigenvalues₀_zero hpsd_c,
        Matrix.PosSemidef.l2_opNorm_eq_eigenvalues₀_zero hpsd_r]
      have hchar : ((Mᵀ * M).map Complex.ofReal).charpoly =
          (Mᵀ * M).charpoly.map Complex.ofRealHom :=
        Matrix.charpoly_map (Mᵀ * M) Complex.ofRealHom
      have hsplits : (Mᵀ * M).charpoly.Splits := by
        rw [hH.charpoly_eq]
        exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
      have hroots : ((Mᵀ * M).map Complex.ofReal).charpoly.roots =
          (Mᵀ * M).charpoly.roots.map Complex.ofReal := by
        rw [hchar]; exact hsplits.roots_map Complex.ofRealHom
      have hsort : List.ofFn hHc.eigenvalues₀ = List.ofFn hH.eigenvalues₀ := by
        rw [← hHc.sort_roots_charpoly_eq_eigenvalues₀,
          ← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots]
        simp [Multiset.map_map]
      exact congrFun (List.ofFn_inj.mp hsort) ⟨0, Fintype.card_pos⟩
    · have h0 : M = 0 := by ext i j; exact (hn ⟨j⟩).elim
      simp [h0]
  nlinarith [norm_nonneg (M.map Complex.ofReal), norm_nonneg M]

/-- Operator-norm bound on complex quadratic forms:
`‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ ‖A‖ * ∑ i, ‖u i‖²`. -/
theorem norm_quadForm_le_l2_opNorm_mul_sum_sq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ)
    (u : Fin p → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ ‖A‖ * ∑ i : Fin p, ‖u i‖ ^ 2 := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 (A *ᵥ u))
  have hinner : @inner ℂ _ _ (WithLp.toLp 2 u) (WithLp.toLp 2 (A *ᵥ u)) =
      star u ⬝ᵥ (A *ᵥ u) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner] at hcs
  have h2 : ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ :=
    Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 u)
  have h4 : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : Fin p, ‖u i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ‖star u ⬝ᵥ (A *ᵥ u)‖
      ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (A *ᵥ u)‖ := hcs
    _ ≤ ‖WithLp.toLp 2 u‖ * (‖A‖ * ‖WithLp.toLp 2 u‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖A‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
    _ = ‖A‖ * ∑ i : Fin p, ‖u i‖ ^ 2 := by rw [h4]

/-- Deterministic trace bound for weighted Gram resolvents:
`‖(gramRes Y z * W).trace‖ ≤ p * (‖W‖ / z.im)`. -/
theorem norm_trace_gramRes_mul_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ)
    {z : ℂ} (hz : 0 < z.im) (W : Matrix (Fin p) (Fin p) ℂ) :
    ‖(gramRes Y z * W).trace‖ ≤ (p : ℝ) * (‖W‖ / z.im) := by
  by_cases hp : Nonempty (Fin p)
  · have h1 := Matrix.norm_normalized_trace_le_l2_opNorm (gramRes Y z * W)
    rw [Fintype.card_fin, norm_mul, norm_inv, Complex.norm_natCast] at h1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr hp)
    have h2 : ‖(gramRes Y z * W).trace‖ ≤ (p : ℝ) * ‖gramRes Y z * W‖ :=
      (inv_mul_le_iff₀ hp_pos).mp h1
    refine h2.trans (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans ?_) hp_pos.le)
    have hD := l2_opNorm_gramRes_le Y hz.ne'
    rw [abs_of_pos hz] at hD
    exact (mul_le_mul_of_nonneg_right hD (norm_nonneg W)).trans_eq (by ring)
  · have htr0 : (gramRes Y z * W).trace = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hp ⟨i⟩).elim
    rw [htr0, norm_zero]
    positivity

theorem measurable_gramRes_matrixOfCols {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (z : ℂ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      gramRes (scaledSqrtMul B (matrixOfCols Y)) z) := by
  have hmY : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (scaledSqrtMul B (matrixOfCols Y)).map Complex.ofReal) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [scaledSqrtMul_def, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply,
      matrixOfCols_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_pi_apply l).comp (measurable_pi_apply j))))
  have hmG : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (scaledSqrtMul B (matrixOfCols Y)).map Complex.ofReal *
        ((scaledSqrtMul B (matrixOfCols Y)).map Complex.ofReal)ᴴ - z • 1) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply]
    refine (Finset.measurable_sum _ fun l _ ↦ ?_).sub measurable_const
    exact (Matrix.measurable_apply.comp hmY).mul
      (Complex.continuous_conj.measurable.comp (Matrix.measurable_apply.comp hmY))
  have hfun : (fun Y : Fin n → Fin p → ℝ ↦ gramRes (scaledSqrtMul B (matrixOfCols Y)) z) =
      Inv.inv ∘ fun Y ↦ (scaledSqrtMul B (matrixOfCols Y)).map Complex.ofReal *
        ((scaledSqrtMul B (matrixOfCols Y)).map Complex.ofReal)ᴴ - z • 1 := by
    funext Y; exact gramRes_def _ z
  rw [hfun]
  exact measurable_inv.comp hmG

theorem measurable_gramRes_zeroCol_matrixOfCols {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (j : Fin n) (z : ℂ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z) := by
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦
        gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z) =
      fun Y ↦ gramRes (scaledSqrtMul B (matrixOfCols (Function.update Y j 0))) z := by
    funext Y; rw [zeroCol_scaledSqrtMul_eq]
  rw [hrew]
  refine (measurable_gramRes_matrixOfCols B z).comp (measurable_pi_iff.2 fun l ↦ ?_)
  by_cases hlj : l = j
  · subst hlj; simp [measurable_const]
  · simp [Function.update_of_ne hlj, measurable_pi_apply l]

theorem measurable_compRes_matrixOfCols {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (z : ℂ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      compRes (scaledSqrtMul B (matrixOfCols Y)) z) := by
  have hmY : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (Matrix.companionSampleCovariance B (matrixOfCols Y)).map Complex.ofReal - z • 1) := by
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    simp only [Matrix.sub_apply, Matrix.map_apply]
    exact (Complex.measurable_ofReal.comp (Matrix.measurable_apply.comp
      (measurable_companionSampleCovariance_matrixOfCols B))).sub measurable_const
  have hfun : (fun Y : Fin n → Fin p → ℝ ↦ compRes (scaledSqrtMul B (matrixOfCols Y)) z) =
      Inv.inv ∘ fun Y ↦
        (Matrix.companionSampleCovariance B (matrixOfCols Y)).map Complex.ofReal - z • 1 := by
    funext Y; exact compRes_scaledSqrtMul_eq hB _ z
  rw [hfun]
  exact measurable_inv.comp hmY

theorem measurable_looBeta_matrixOfCols {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (j : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      looBeta (scaledSqrtMul B (matrixOfCols Y)) j z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦
        looBeta (scaledSqrtMul B (matrixOfCols Y)) j z) =
      fun Y ↦ -z * compRes (scaledSqrtMul B (matrixOfCols Y)) z j j := by
    funext Y
    have h := compRes_apply_self (scaledSqrtMul B (matrixOfCols Y)) j hz
    rw [h]; field_simp [hz0]
  rw [hrew]
  exact measurable_const.mul (Matrix.measurable_apply.comp (measurable_compRes_matrixOfCols hB z))

theorem measurable_trace_gramRes_mul {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℂ) (z : ℂ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (gramRes (scaledSqrtMul B (matrixOfCols Y)) z * M).trace) := by
  have hm := measurable_gramRes_matrixOfCols (n := n) B z
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
    (Matrix.measurable_apply.comp hm).mul measurable_const

/-- **Weighted Silverstein master trace identity**: for any right-multiplier matrix
`M : Matrix (Fin p) (Fin p) ℂ`, expands `((R₀ - D) * M).trace` into the leave-one-out sum plus
`(z * m) * (D * Bℂ * R₀ * M).trace`. -/
theorem silverstein_weighted_trace_identity {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (Y : Matrix (Fin p) (Fin n) ℝ) {z m : ℂ} (hz : z.im ≠ 0)
    (hinv : IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)))
    (M : Matrix (Fin p) (Fin p) ℂ) :
    let R₀ := silversteinApproxInv B z m
    let D := gramRes Y z
    ((R₀ - D) * M).trace =
      (∑ j : Fin n, looBeta Y j z *
        (star (colVecC Y j) ⬝ᵥ
          ((R₀ * M * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j))) +
      (z * m) * (D * B.map Complex.ofReal * R₀ * M).trace := by
  intro R₀ D
  have hD_left : D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) = 1 :=
    gramRes_mul_sub_smul_one Y hz
  have hR₀_right :
      (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) * R₀ = 1 := by
    dsimp only [R₀]; rw [silversteinApproxInv_def]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv)
  have hR₀_sub_D :
      R₀ - D = D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ +
          (z * m) • (D * B.map Complex.ofReal * R₀) := by
    have hdiff_inv :
        (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) -
          (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) =
          Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ + (z * m) • B.map Complex.ofReal := by
      rw [smul_add, smul_smul, neg_smul, neg_mul, neg_smul]; abel
    calc R₀ - D
        = (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1)) * R₀ -
            D * ((-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal)) * R₀) := by
            rw [hD_left, Matrix.one_mul, hR₀_right, Matrix.mul_one]
      _ = D * ((Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) -
            (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))) * R₀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ +
            (z * m) • (D * B.map Complex.ofReal * R₀) := by
            rw [hdiff_inv]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hS_sum :
      Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ =
        ∑ j : Fin n, Matrix.vecMulVec (colVecC Y j) (star (colVecC Y j)) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, colVecC_apply,
      star_colVecC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
  have htr_S :
      (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ * M).trace =
        ∑ j : Fin n, looBeta Y j z *
          (star (colVecC Y j) ⬝ᵥ ((R₀ * M * gramRes (zeroCol Y j) z) *ᵥ colVecC Y j)) := by
    have hcyc : (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ * M).trace =
        ((R₀ * M * D) * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ)).trace := by
      rw [show D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ) * R₀ * M =
          (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ)) * (R₀ * M) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, hS_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmv : (R₀ * M * D) * Matrix.vecMulVec (colVecC Y j) (star (colVecC Y j)) =
        Matrix.vecMulVec ((R₀ * M * D) *ᵥ colVecC Y j) (star (colVecC Y j)) := by
      ext i k; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmv, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.mulVec_mulVec,
      gramRes_mulVec_colVecC Y j hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_mulVec]
  rw [hR₀_sub_D, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, htr_S]

/-- Complex coordinate-expectation tower identity on `Measure.pi μ`: for bounded measurable
`f : (Fin n → E) → ℂ`, integrating out coordinate `j` first leaves the total integral unchanged. -/
theorem integral_coordExpect_complex {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n)
    {f : (Fin n → E) → ℂ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, ‖f y‖ ≤ Cf) :
    ∫ y, (∫ u, f (Function.update y j u) ∂(μ j)) ∂Measure.pi μ = ∫ y, f y ∂Measure.pi μ := by
  have hre_meas : Measurable (fun y ↦ (f y).re) := Complex.continuous_re.measurable.comp hf
  have him_meas : Measurable (fun y ↦ (f y).im) := Complex.continuous_im.measurable.comp hf
  have hre_bdd (y : Fin n → E) : |(f y).re| ≤ Cf :=
    (Complex.abs_re_le_norm (f y)).trans (hf_bdd y)
  have him_bdd (y : Fin n → E) : |(f y).im| ≤ Cf :=
    (Complex.abs_im_le_norm (f y)).trans (hf_bdd y)
  have hinner_int (y : Fin n → E) : Integrable (fun u ↦ f (Function.update y j u)) (μ j) :=
    Integrable.of_bound (hf.comp ((measurePreserving_update μ j).measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable Cf
      (ae_of_all _ fun _ ↦ hf_bdd _)
  have houter_re (y : Fin n → E) :
      (∫ u, f (Function.update y j u) ∂(μ j)).re =
        coordExpect μ j (fun z ↦ (f z).re) y := by
    rw [coordExpect_def]
    simpa using (Complex.reCLM.integral_comp_comm (hinner_int y)).symm
  have houter_im (y : Fin n → E) :
      (∫ u, f (Function.update y j u) ∂(μ j)).im =
        coordExpect μ j (fun z ↦ (f z).im) y := by
    rw [coordExpect_def]
    simpa using (Complex.imCLM.integral_comp_comm (hinner_int y)).symm
  have houter_meas : Measurable (fun y ↦ ∫ u, f (Function.update y j u) ∂(μ j)) := by
    have hre_m : Measurable (fun y ↦ (∫ u, f (Function.update y j u) ∂(μ j)).re) := by
      simp_rw [houter_re]; exact measurable_coordExpect μ j hre_meas
    have him_m : Measurable (fun y ↦ (∫ u, f (Function.update y j u) ∂(μ j)).im) := by
      simp_rw [houter_im]; exact measurable_coordExpect μ j him_meas
    have hdecomp : (fun y ↦ ∫ u, f (Function.update y j u) ∂(μ j)) =
        fun y ↦ ((∫ u, f (Function.update y j u) ∂(μ j)).re : ℂ) +
          ((∫ u, f (Function.update y j u) ∂(μ j)).im : ℂ) * Complex.I := by
      funext y; exact (Complex.re_add_im _).symm
    rw [hdecomp]
    exact (Complex.measurable_ofReal.comp hre_m).add
      ((Complex.measurable_ofReal.comp him_m).mul measurable_const)
  have houter_int :
      Integrable (fun y ↦ ∫ u, f (Function.update y j u) ∂(μ j)) (Measure.pi μ) :=
    Integrable.of_bound houter_meas.aestronglyMeasurable (max 0 Cf) (ae_of_all _ fun y ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hinner_int y).norm (integrable_const (max 0 Cf)) fun u ↦
        (hf_bdd _).trans (le_max_right 0 Cf)).trans_eq ?_
      simp)
  have hf_int : Integrable f (Measure.pi μ) :=
    Integrable.of_bound hf.aestronglyMeasurable Cf (ae_of_all _ hf_bdd)
  apply Complex.ext
  · rw [show (∫ y, (∫ u, f (Function.update y j u) ∂(μ j)) ∂Measure.pi μ).re =
        ∫ y, (∫ u, f (Function.update y j u) ∂(μ j)).re ∂Measure.pi μ by
        simpa using (Complex.reCLM.integral_comp_comm houter_int).symm,
      show (∫ y, f y ∂Measure.pi μ).re = ∫ y, (f y).re ∂Measure.pi μ by
        simpa using (Complex.reCLM.integral_comp_comm hf_int).symm]
    simp_rw [houter_re]
    exact integral_coordExpect μ j hre_meas hre_bdd
  · rw [show (∫ y, (∫ u, f (Function.update y j u) ∂(μ j)) ∂Measure.pi μ).im =
        ∫ y, (∫ u, f (Function.update y j u) ∂(μ j)).im ∂Measure.pi μ by
        simpa using (Complex.imCLM.integral_comp_comm houter_int).symm,
      show (∫ y, f y ∂Measure.pi μ).im = ∫ y, (f y).im ∂Measure.pi μ by
        simpa using (Complex.imCLM.integral_comp_comm hf_int).symm]
    simp_rw [houter_im]
    exact integral_coordExpect μ j him_meas him_bdd

/-- Single-column wrapper for Bai–Silverstein Lemma 2.7 (`QuadraticMoment`) applied to column `j`
of a standardized bounded random matrix `Z`, expressed as an integral against the column law
`μ j = P.map (fun ω i ↦ Z ω i j)`. -/
theorem integral_norm_quadForm_col_sub_trace_pow_two_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    (j : Fin n) (k : ℕ) (A : Matrix (Fin p) (Fin p) ℂ) :
    let q := 2 ^ (k + 1)
    let μj : Measure (Fin p → ℝ) := P.map (fun ω i ↦ Z ω i j)
    ∫ u, ‖star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ)) - A.trace‖ ^ q ∂μj ≤
      (2 : ℝ) ^ (2 ^ k) * quadMomentConst k * M4 ^ (2 ^ k) *
        (Matrix.frobeniusSqC A ^ (2 ^ k) +
          B_ent ^ (2 * q - 4) * ‖A‖ ^ (q - 2) * Matrix.frobeniusSqC A) := by
  intro q μj
  have hcol_meas : AEMeasurable (fun ω i ↦ Z ω i j) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry j
  have hfn_meas : Measurable (fun u : Fin p → ℝ ↦
      ‖star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ)) - A.trace‖ ^ q) := by
    have hq_m : Measurable (fun u : Fin p → ℝ ↦
        star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal]
      exact Finset.measurable_sum _ fun i _ ↦
        (Complex.measurable_ofReal.comp (measurable_pi_apply i)).mul
          (Finset.measurable_sum _ fun l _ ↦
            measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply l)))
    exact (hq_m.sub measurable_const).norm.pow_const q
  rw [integral_map hcol_meas hfn_meas.aestronglyMeasurable]
  have hind_col : iIndepFun (fun i : Fin p ↦ fun ω ↦ Z ω i j) P :=
    hZ.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1
  exact integral_norm_quadForm_sub_trace_pow_two_pow_le_complex
    (fun i ↦ hZ.aemeasurable_entry i j) hind_col
    (fun i ↦ hZ.integral_entry i j) (fun i ↦ hZ.integral_sq_entry i j)
    (fun i ↦ hZ.integral_pow_four_entry_le i j)
    (fun i ↦ ae_of_all _ fun ω ↦ hZ_bdd ω i j) hB1 hM4 k A

/-- For a standardized column `u` distributed as `P.map (fun ω i ↦ Z ω i j)` and any complex
matrix `A`, the expectation of the quadratic form `uᴴ A u` equals `A.trace`. -/
theorem integral_quadForm_col_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {M4 B_ent : ℝ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (j : Fin n) (A : Matrix (Fin p) (Fin p) ℂ) :
    ∫ u, star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ))
        ∂(P.map (fun ω i ↦ Z ω i j)) = A.trace := by
  have hcol_meas : AEMeasurable (fun ω i ↦ Z ω i j) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry j
  have hq_m : Measurable (fun u : Fin p → ℝ ↦
      star (fun i ↦ (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (u i : ℂ))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
      Complex.conj_ofReal]
    exact Finset.measurable_sum _ fun i _ ↦
      (Complex.measurable_ofReal.comp (measurable_pi_apply i)).mul
        (Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply l)))
  rw [integral_map hcol_meas hq_m.aestronglyMeasurable]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
    Finset.mul_sum]
  have hterm_int (i l : Fin p) :
      Integrable (fun ω ↦ (Z ω i j : ℂ) * (A i l * (Z ω l j : ℂ))) P := by
    have hm : AEMeasurable (fun ω ↦ (Z ω i j : ℂ) * (A i l * (Z ω l j : ℂ))) P :=
      (Complex.measurable_ofReal.comp_aemeasurable (hZ.aemeasurable_entry i j)).mul
        (aemeasurable_const.mul
          (Complex.measurable_ofReal.comp_aemeasurable (hZ.aemeasurable_entry l j)))
    refine Integrable.of_bound hm.aestronglyMeasurable (max 0 B_ent * (‖A i l‖ * max 0 B_ent))
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hi : |Z ω i j| ≤ max 0 B_ent := (hZ_bdd ω i j).trans (le_max_right 0 B_ent)
    have hl : |Z ω l j| ≤ max 0 B_ent := (hZ_bdd ω l j).trans (le_max_right 0 B_ent)
    exact mul_le_mul hi (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (le_max_left 0 B_ent)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int i l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hterm_int _ l]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hrew : (fun ω ↦ (Z ω i j : ℂ) * (A i i * (Z ω i j : ℂ))) =
        fun ω ↦ A i i * (((Z ω i j) ^ 2 : ℝ) : ℂ) := by
      funext ω; push_cast; ring
    have hsq_int : Integrable (fun ω ↦ (Z ω i j) ^ 2) P :=
      Integrable.of_bound ((hZ.aemeasurable_entry i j).pow_const 2).aestronglyMeasurable
        ((max 0 B_ent) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((hZ_bdd ω i j).trans (le_max_right 0 B_ent)) 2)
    have hcomm : (∫ ω, (((Z ω i j) ^ 2 : ℝ) : ℂ) ∂P) = ((∫ ω, (Z ω i j) ^ 2 ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hsq_int
    rw [hrew, integral_const_mul, hcomm, hZ.integral_sq_entry i j]
    simp [Matrix.diag_apply]
  · intro l _ hli
    have hrew : (fun ω ↦ (Z ω i j : ℂ) * (A i l * (Z ω l j : ℂ))) =
        fun ω ↦ A i l * (((Z ω i j * Z ω l j : ℝ)) : ℂ) := by
      funext ω; push_cast; ring
    have hprod_int : Integrable (fun ω ↦ Z ω i j * Z ω l j) P :=
      Integrable.of_bound
        ((hZ.aemeasurable_entry i j).mul (hZ.aemeasurable_entry l j)).aestronglyMeasurable
        ((max 0 B_ent) * (max 0 B_ent)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hZ_bdd ω i j).trans (le_max_right 0 B_ent))
            ((hZ_bdd ω l j).trans (le_max_right 0 B_ent)) (abs_nonneg _) (le_max_left 0 B_ent))
    have hind : IndepFun (fun ω ↦ Z ω i j) (fun ω ↦ Z ω l j) P :=
      hZ.iIndepFun.indepFun (show ((i, j) : Fin p × Fin n) ≠ (l, j) from fun h ↦
        hli (Prod.mk.inj h).1.symm)
    have hzero : ∫ ω, Z ω i j * Z ω l j ∂P = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral (hZ.aemeasurable_entry i j).aestronglyMeasurable
        (hZ.aemeasurable_entry l j).aestronglyMeasurable, hZ.integral_entry i j, zero_mul]
    have hcomm : (∫ ω, ((Z ω i j * Z ω l j : ℝ) : ℂ) ∂P) =
        ((∫ ω, Z ω i j * Z ω l j ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hprod_int
    rw [hrew, integral_const_mul, hcomm, hzero]
    simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

end ScaledMatrixSetup

/-! ### Section 2: Column-level resolvent variance bounds and mean Stieltjes properties -/

section ResolventVariances

/-- Elementary Cauchy–Schwarz inequality for Bochner integrals on any measure space. -/
theorem sq_integral_mul_le_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ (f ω) ^ 2) P)
    (hg : Integrable (fun ω ↦ (g ω) ^ 2) P) (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P) := by
  have hquad (a : ℝ) : 0 ≤ a ^ 2 * (∫ ω, (f ω) ^ 2 ∂P) +
      2 * a * (∫ ω, f ω * g ω ∂P) + (∫ ω, (g ω) ^ 2 ∂P) := by
    have h1 : 0 ≤ ∫ ω, (a * f ω + g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : ∫ ω, (a * f ω + g ω) ^ 2 ∂P =
        a ^ 2 * (∫ ω, (f ω) ^ 2 ∂P) + 2 * a * (∫ ω, f ω * g ω ∂P) +
          (∫ ω, (g ω) ^ 2 ∂P) := by
      have hpt : (fun ω ↦ (a * f ω + g ω) ^ 2) =
          fun ω ↦ a ^ 2 * (f ω) ^ 2 + (2 * a * (f ω * g ω) + (g ω) ^ 2) := by
        funext ω; ring
      have hadd : Integrable (fun ω ↦ 2 * a * (f ω * g ω) + (g ω) ^ 2) P :=
        (hfg.const_mul (2 * a)).add hg
      rw [hpt, integral_add (hf.const_mul (a ^ 2)) hadd, integral_add (hfg.const_mul (2 * a)) hg,
        integral_const_mul, integral_const_mul]
      ring
    linarith
  by_cases hA0 : ∫ ω, (f ω) ^ 2 ∂P = 0
  · have hlin : ∀ a : ℝ, 0 ≤ 2 * a * (∫ ω, f ω * g ω ∂P) + (∫ ω, (g ω) ^ 2 ∂P) := fun a ↦ by
      have := hquad a; rw [hA0, mul_zero, zero_add] at this; exact this
    have hfg0 : ∫ ω, f ω * g ω ∂P = 0 := by
      by_contra hne
      have := hlin (-((∫ ω, (g ω) ^ 2 ∂P) + 1) / (2 * ∫ ω, f ω * g ω ∂P))
      have h2ne : 2 * ∫ ω, f ω * g ω ∂P ≠ 0 := mul_ne_zero two_ne_zero hne
      field_simp [h2ne] at this; linarith
    rw [hfg0, zero_pow two_ne_zero, hA0, zero_mul]
  · have hApos : 0 < ∫ ω, (f ω) ^ 2 ∂P :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
    have hq := mul_nonneg hApos.le (hquad (-(∫ ω, f ω * g ω ∂P) / (∫ ω, (f ω) ^ 2 ∂P)))
    have heq : (∫ ω, (f ω) ^ 2 ∂P) *
        ((-(∫ ω, f ω * g ω ∂P) / (∫ ω, (f ω) ^ 2 ∂P)) ^ 2 * (∫ ω, (f ω) ^ 2 ∂P) +
          2 * (-(∫ ω, f ω * g ω ∂P) / (∫ ω, (f ω) ^ 2 ∂P)) * (∫ ω, f ω * g ω ∂P) +
          ∫ ω, (g ω) ^ 2 ∂P) =
        (∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P) - (∫ ω, f ω * g ω ∂P) ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- **Column-level variance bound for bounded leave-one-out functionals**: if `F` and `G j` are
measurable bounded column functions with `G j` independent of column `j` and `‖F - G j‖ ≤ Δ`,
then `E[‖F - E[F]‖²] ≤ 16 * burkholderEvenConst 1 * n * Δ²`. -/
theorem variance_le_of_uniform_leaveOneOut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {F : (Fin n → Fin p → ℝ) → ℂ} (hF_meas : Measurable F) {CF : ℝ}
    (hF_bdd : ∀ Y, ‖F Y‖ ≤ CF)
    (G : Fin n → (Fin n → Fin p → ℝ) → ℂ) (hG_meas : ∀ j, Measurable (G j))
    (hG_bdd : ∀ j Y, ‖G j Y‖ ≤ CF)
    (hG_indep : ∀ j Y u, G j (Function.update Y j u) = G j Y)
    {Δ : ℝ} (hΔ_nn : 0 ≤ Δ) (hΔ : ∀ j Y, ‖F Y - G j Y‖ ≤ Δ) :
    ∫ ω, ‖F (fun j i ↦ Z ω i j) - ∫ ω', F (fun j i ↦ Z ω' i j) ∂P‖ ^ 2 ∂P ≤
      16 * burkholderEvenConst 1 * (n : ℝ) * Δ ^ 2 := by
  have hbr := integral_norm_sub_mean_pow_two_mul_le_of_leaveOneOut
    (aemeasurable_cols_of_entries hZ_meas) (iIndepFun_cols_of_iIndepFun_entries hZ_meas hZ_indep)
    hF_meas hF_bdd G hG_meas hG_bdd hG_indep (m := 1) le_rfl
  let μ : Fin n → Measure (Fin p → ℝ) := fun j ↦ P.map (fun ω i ↦ Z ω i j)
  have hΔ_sq (j : Fin n) (Y : Fin n → Fin p → ℝ) : ‖F Y - G j Y‖ ^ 2 ≤ Δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hΔ j Y) 2
  have hterm1 (j : Fin n) :
      ∫ Y, (coordExpect μ j (fun Z' ↦ ‖F Z' - G j Z'‖ ^ 2) Y) ^ 1 ∂Measure.pi μ ≤ Δ ^ 2 := by
    simp only [pow_one]
    have hce_le (Y : Fin n → Fin p → ℝ) :
        coordExpect μ j (fun Z' ↦ ‖F Z' - G j Z'‖ ^ 2) Y ≤ Δ ^ 2 := by
      rw [coordExpect_def]
      have hint :
          Integrable (fun u ↦ ‖F (Function.update Y j u) - G j (Function.update Y j u)‖ ^ 2)
            (μ j) :=
        Integrable.of_bound ((((hF_meas.sub (hG_meas j)).norm.pow_const 2).comp
          ((measurePreserving_update μ j).measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (Δ ^ 2) (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hΔ_sq j _)
      exact (integral_mono hint (integrable_const _) fun u ↦ hΔ_sq j _).trans_eq (by simp)
    have hce_int :
        Integrable (coordExpect μ j (fun Z' ↦ ‖F Z' - G j Z'‖ ^ 2)) (Measure.pi μ) :=
      Integrable.of_bound
        (measurable_coordExpect μ j
          ((hF_meas.sub (hG_meas j)).norm.pow_const 2)).aestronglyMeasurable
        (Δ ^ 2) (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (by
            rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hce_le Y)
    exact (integral_mono hce_int (integrable_const _) hce_le).trans_eq (by simp)
  have hterm2 (j : Fin n) : ∫ Y, ‖F Y - G j Y‖ ^ 2 ∂Measure.pi μ ≤ Δ ^ 2 := by
    have hint : Integrable (fun Y ↦ ‖F Y - G j Y‖ ^ 2) (Measure.pi μ) :=
      Integrable.of_bound ((hF_meas.sub (hG_meas j)).norm.pow_const 2).aestronglyMeasurable
        (Δ ^ 2) (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hΔ_sq j Y)
    exact (integral_mono hint (integrable_const _) fun Y ↦ hΔ_sq j Y).trans_eq (by simp)
  have hsum1 : ∑ j : Fin n, ∫ Y, (coordExpect μ j (fun Z' ↦ ‖F Z' - G j Z'‖ ^ 2) Y) ^ 1
      ∂Measure.pi μ ≤ (n : ℝ) * Δ ^ 2 := by
    calc ∑ j : Fin n, ∫ Y, (coordExpect μ j (fun Z' ↦ ‖F Z' - G j Z'‖ ^ 2) Y) ^ 1
            ∂Measure.pi μ
        ≤ ∑ _ : Fin n, Δ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm1 j
      _ = (n : ℝ) * Δ ^ 2 := by simp
  have hsum2 : ∑ j : Fin n, ∫ Y, ‖F Y - G j Y‖ ^ 2 ∂Measure.pi μ ≤ (n : ℝ) * Δ ^ 2 := by
    calc ∑ j : Fin n, ∫ Y, ‖F Y - G j Y‖ ^ 2 ∂Measure.pi μ
        ≤ ∑ _ : Fin n, Δ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm2 j
      _ = (n : ℝ) * Δ ^ 2 := by simp
  refine hbr.trans ?_
  calc (2 : ℝ) ^ (3 * 1) * burkholderEvenConst 1 *
          ((n : ℝ) ^ (1 - 1) *
              ∑ j : Fin n,
                ∫ Y, (coordExpect μ j (fun Z' ↦ ‖F Z' - G j Z'‖ ^ 2) Y) ^ 1 ∂Measure.pi μ +
            ∑ j : Fin n, ∫ Y, ‖F Y - G j Y‖ ^ 2 ∂Measure.pi μ)
      ≤ (2 : ℝ) ^ (3 * 1) * burkholderEvenConst 1 *
          ((n : ℝ) ^ (1 - 1) * ((n : ℝ) * Δ ^ 2) + (n : ℝ) * Δ ^ 2) := by
        gcongr
        exact mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le
    _ = 16 * burkholderEvenConst 1 * (n : ℝ) * Δ ^ 2 := by
        have _ := hΔ_nn; ring

/-- **Column-level variance bound for the companion Stieltjes transform**:
`∫ ‖m_n(ω) - E[m_n]‖² ≤ 64 * burkholderEvenConst 1 / (n * v²)`. -/
theorem variance_resolventTransform_companionSampleCovariance_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 ∂P ≤
      64 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2) := by
  intro m
  let F : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ resolventTransform
    ((Matrix.companionSampleCovariance B (matrixOfCols Y)).spectralMeasure
      (Matrix.isHermitian_companionSampleCovariance hB (matrixOfCols Y)) : Measure ℝ) z
  let G : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ F (Function.update Y j 0)
  have hF_meas : Measurable F :=
    measurable_resolventTransform_companionSampleCovariance_matrixOfCols hB hz.ne'
  have hF_bdd (Y : Fin n → Fin p → ℝ) : ‖F Y‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz] using Matrix.norm_resolventTransform_spectralMeasure_real_le
      (Matrix.isHermitian_companionSampleCovariance hB (matrixOfCols Y)) hz.ne'
  have hG_meas (j : Fin n) : Measurable (G j) := by
    refine hF_meas.comp (measurable_pi_iff.2 fun l ↦ ?_)
    by_cases hlj : l = j
    · subst hlj; simp [measurable_const]
    · simp [Function.update_of_ne hlj, measurable_pi_apply l]
  have hΔ (j : Fin n) (Y : Fin n → Fin p → ℝ) : ‖F Y - G j Y‖ ≤ 2 / ((n : ℝ) * z.im) := by
    simpa [F, G, abs_of_pos hz] using
      norm_resolventTransform_companionSampleCovariance_sub_le hB j Y (Function.update Y j 0)
        (fun l hlj ↦ (Function.update_of_ne hlj 0 Y).symm) hz.ne'
  have hvar := variance_le_of_uniform_leaveOneOut hZ_meas hZ_indep hF_meas hF_bdd G hG_meas
    (fun _ _ ↦ hF_bdd _) (fun _ _ _ ↦ by simp [G]) (by positivity) hΔ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hsimp : 16 * burkholderEvenConst 1 * (n : ℝ) * (2 / ((n : ℝ) * z.im)) ^ 2 =
      64 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2) := by
    field_simp [hn_pos.ne', hz.ne']; ring
  simpa [F, m, matrixOfCols_cols, hsimp] using hvar

/-- **Column-level variance bound for weighted Gram resolvent traces**: for any complex matrix `M`,
`∫ ‖n⁻¹ tr(D(ω) * M) - E[n⁻¹ tr(D * M)]‖² ≤ 16 * burkholderEvenConst 1 * ‖M‖² / (n * v²)`. -/
theorem variance_trace_gramRes_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    (B : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin p) (Fin p) ℂ)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    {z : ℂ} (hz : 0 < z.im) :
    let f : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (Z ω)) z * M).trace
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P ≤
      16 * burkholderEvenConst 1 * ‖M‖ ^ 2 / ((n : ℝ) * z.im ^ 2) := by
  intro f
  let F : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (matrixOfCols Y)) z * M).trace
  let G : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ F (Function.update Y j 0)
  have hF_meas : Measurable F := measurable_const.mul (measurable_trace_gramRes_mul B M z)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hF_bdd (Y : Fin n → Fin p → ℝ) :
      ‖F Y‖ ≤ ((p : ℝ) / (n : ℝ)) * (‖M‖ / z.im) := by
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖(gramRes (scaledSqrtMul B (matrixOfCols Y)) z * M).trace‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖M‖ / z.im)) :=
          mul_le_mul_of_nonneg_left (norm_trace_gramRes_mul_le _ hz M) (inv_nonneg.mpr hn_pos.le)
      _ = ((p : ℝ) / (n : ℝ)) * (‖M‖ / z.im) := by ring
  have hG_meas (j : Fin n) : Measurable (G j) := by
    refine hF_meas.comp (measurable_pi_iff.2 fun l ↦ ?_)
    by_cases hlj : l = j
    · subst hlj; simp [measurable_const]
    · simp [Function.update_of_ne hlj, measurable_pi_apply l]
  have hΔ (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖F Y - G j Y‖ ≤ ‖M‖ / ((n : ℝ) * z.im) := by
    dsimp only [F, G]
    rw [← zeroCol_scaledSqrtMul_eq B Y j, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul,
      norm_mul, norm_inv, Complex.norm_natCast]
    have htr := norm_trace_gramRes_sub_loo_mul_le (scaledSqrtMul B (matrixOfCols Y)) j hz M
    calc (n : ℝ)⁻¹ * ‖((gramRes (scaledSqrtMul B (matrixOfCols Y)) z -
            gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z) * M).trace‖
        ≤ (n : ℝ)⁻¹ * (‖M‖ / z.im) := mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hn_pos.le)
      _ = ‖M‖ / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']
  have hvar := variance_le_of_uniform_leaveOneOut hZ_meas hZ_indep hF_meas hF_bdd G hG_meas
    (fun _ _ ↦ hF_bdd _) (fun _ _ _ ↦ by simp [G]) (by positivity) hΔ
  have hsimp : 16 * burkholderEvenConst 1 * (n : ℝ) * (‖M‖ / ((n : ℝ) * z.im)) ^ 2 =
      16 * burkholderEvenConst 1 * ‖M‖ ^ 2 / ((n : ℝ) * z.im ^ 2) := by
    field_simp [hn_pos.ne', hz.ne']
  simpa [F, f, matrixOfCols_cols, hsimp] using hvar

/-- The mean companion Stieltjes transform `m̄ = E[m_n(z)]` satisfies `0 ≤ (z * m̄).im`,
`0 < m̄.im`, and `‖m̄‖ ≤ v⁻¹` whenever `z.im > 0`. -/
theorem mean_companionStieltjes_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)] {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_meas : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P) {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    0 ≤ (z * mbar).im ∧ 0 < mbar.im ∧ ‖mbar‖ ≤ z.im⁻¹ := by
  intro m mbar
  have hm_int := integrable_resolventTransform_companionSampleCovariance hB hZ_meas hz.ne'
  have hnorm : ‖mbar‖ ≤ z.im⁻¹ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hm_int.norm (integrable_const z.im⁻¹) fun ω ↦ ?_).trans_eq (by simp)
    simpa [abs_of_pos hz] using Matrix.norm_resolventTransform_spectralMeasure_real_le
      (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) hz.ne'
  have hzm_nn : 0 ≤ (z * mbar).im := by
    have hswap : (z * mbar).im = ∫ ω, (z * m ω).im ∂P := by
      have h1 : z * mbar = ∫ ω, z * m ω ∂P := (integral_const_mul z m).symm
      rw [h1]
      simpa using (Complex.imCLM.integral_comp_comm (hm_int.const_mul z)).symm
    rw [hswap]
    refine integral_nonneg fun ω ↦ ?_
    have htr := im_mul_trace_compRes_nonneg (scaledSqrtMul B (Z ω)) hz
    have hm_eq := resolventTransform_companionSampleCovariance_eq_trace_compRes hB (Z ω) hz.ne'
    have hmul : z * m ω =
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * (z * (compRes (scaledSqrtMul B (Z ω)) z).trace) := by
      dsimp only [m]; rw [hm_eq, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) htr
  have hm_im_pos : 0 < mbar.im := by
    have hswap : mbar.im = ∫ ω, (m ω).im ∂P := by
      simpa using (Complex.imCLM.integral_comp_comm hm_int).symm
    rw [hswap]
    have hpt_pos : ∀ ω, 0 < (m ω).im := fun ω ↦ by
      dsimp only [m]
      exact MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
    have hint_im : Integrable (fun ω ↦ (m ω).im) P := by
      simpa using Complex.imCLM.integrable_comp hm_int
    refine lt_of_le_of_ne (integral_nonneg fun ω ↦ (hpt_pos ω).le) (Ne.symm fun h0 ↦ ?_)
    have hae : ∀ᵐ ω ∂P, (m ω).im = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hpt_pos ω).le) hint_im).mp h0
    obtain ⟨ω, hω⟩ := hae.exists
    exact (hpt_pos ω).ne' hω
  exact ⟨hzm_nn, hm_im_pos, hnorm⟩

end ResolventVariances

end ProbabilityTheory
