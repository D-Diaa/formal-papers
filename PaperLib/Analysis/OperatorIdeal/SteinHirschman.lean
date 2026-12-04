module

public import PaperLib.Analysis.Complex.HirschmanStrip
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Hadamard
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.OperatorIdeal.RussoHausdorffYoung
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Stein–Hirschman Complex Interpolation for Schatten Operators

This module establishes the Stein–Hirschman complex interpolation theorem for Schatten-class
operators on arbitrary (not necessarily separable) complex Hilbert spaces `H₁ →L[ℂ] H₂`, as well
as its specialization to finite-dimensional complex matrices `Matrix m n ℂ`.

## Main declarations

- **Interpolated Schatten exponent**: `ENNReal.interpSchattenExp` (`_def`, `_zero`, `_one`,
  `_top_top`, `_self`, `inv_interpSchattenExp`, `one_le_interpSchattenExp`,
  `interpSchattenExp_lt_top`, `inv_toReal_interpSchattenExp`).
- **Extended-real Schatten norm**: `ContinuousLinearMap.schattenENorm` (`_def`, `_top`,
  `_of_ne_top`, `_zero`, `_smul`, `_neg`, `_adjoint`, `_comp_comp_le`, `enorm_le_schattenENorm`,
  `lowerSemicontinuous_schattenENorm`, `schattenENorm_eq_gauge_schatten`).
- **Matrix bridge**: `Matrix.schattenNormTop` (`_def`, `_top`, `_of_ne_top`, `_toReal_of_ne_top`,
  `_ne_top`, `schattenNormTop_eq_toContinuousLinearMap`, `l2_enorm_le_schattenNormTop`),
  `Matrix.schattenNorm_diagonal`.
- **Stein–Hirschman interpolation**: `ContinuousLinearMap.steinHirschman_eps`,
  `ContinuousLinearMap.log_schattenENorm_le_hirschman`,
  `ContinuousLinearMap.steinHirschman_interpolation`,
  `ContinuousLinearMap.steinHirschman_rpow_le`, `Matrix.log_schattenNorm_le_hirschman`,
  `Matrix.steinHirschman_interpolation`, `Matrix.steinHirschman_rpow_le`.
- **Non-degenerate sharpness witness**: `ContinuousLinearMap.exists_steinHirschman_eq_fin_two`,
  `Matrix.exists_steinHirschman_eq_fin_two`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace Matrix.Norms.L2Operator

/-! ### Interpolated Schatten exponent in `ℝ≥0∞` -/

namespace ENNReal

/-- Interpolated Schatten exponent $p_\theta \in [0, \infty]$ satisfying
$p_\theta^{-1} = (1 - \theta) p_0^{-1} + \theta p_1^{-1}$ for $\theta \in [0, 1]$, defined via
extended non-negative arithmetic so endpoint evaluations at $\theta = 0, 1$ are unconditional. -/
def interpSchattenExp (p₀ p₁ : ℝ≥0∞) (θ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)⁻¹

theorem interpSchattenExp_def (p₀ p₁ : ℝ≥0∞) (θ : ℝ) :
    interpSchattenExp p₀ p₁ θ = (ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)⁻¹ :=
  by rw [interpSchattenExp]

theorem inv_interpSchattenExp (p₀ p₁ : ℝ≥0∞) (θ : ℝ) :
    (interpSchattenExp p₀ p₁ θ)⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
  rw [interpSchattenExp_def, inv_inv]

@[simp, grind =]
theorem interpSchattenExp_zero (p₀ p₁ : ℝ≥0∞) : interpSchattenExp p₀ p₁ 0 = p₀ := by
  simp [interpSchattenExp_def]

@[simp, grind =]
theorem interpSchattenExp_one (p₀ p₁ : ℝ≥0∞) : interpSchattenExp p₀ p₁ 1 = p₁ := by
  simp [interpSchattenExp_def]

@[simp, grind =]
theorem interpSchattenExp_top_top (θ : ℝ) : interpSchattenExp ⊤ ⊤ θ = ⊤ := by
  simp [interpSchattenExp_def]

theorem interpSchattenExp_self (p : ℝ≥0∞) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    interpSchattenExp p p θ = p := by
  rw [interpSchattenExp_def, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ.2) hθ.1,
    sub_add_cancel, ENNReal.ofReal_one, one_mul, inv_inv]

theorem one_le_interpSchattenExp {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) : 1 ≤ interpSchattenExp p₀ p₁ θ := by
  rw [← ENNReal.inv_le_one, inv_interpSchattenExp]
  exact (show ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ ≤
      ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 by
    gcongr <;> [exact ENNReal.inv_le_one.mpr hp₀; exact ENNReal.inv_le_one.mpr hp₁]).trans_eq
    (by rw [mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ.2) hθ.1]; norm_num)

theorem interpSchattenExp_lt_top {p₀ p₁ : ℝ≥0∞} (hp : p₀ < ⊤ ∨ p₁ < ⊤) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) : interpSchattenExp p₀ p₁ θ < ⊤ := by
  rw [lt_top_iff_ne_top, ← ENNReal.inv_pos, inv_interpSchattenExp]
  rcases hp with hp₀ | hp₁
  · exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hθ.2)).ne'
      (ENNReal.inv_pos.mpr hp₀.ne).ne') le_self_add
  · exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hθ.1).ne'
      (ENNReal.inv_pos.mpr hp₁.ne).ne') le_add_self

theorem interpSchattenExp_ne_top {p₀ p₁ : ℝ≥0∞} (hp : p₀ ≠ ⊤ ∨ p₁ ≠ ⊤) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) : interpSchattenExp p₀ p₁ θ ≠ ⊤ :=
  (interpSchattenExp_lt_top (by simpa only [lt_top_iff_ne_top] using hp) hθ).ne

theorem interpSchattenExp_eq_top_iff {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    interpSchattenExp p₀ p₁ θ = ⊤ ↔ p₀ = ⊤ ∧ p₁ = ⊤ :=
  ⟨fun h ↦ by by_contra hne; rw [not_and_or] at hne; exact interpSchattenExp_ne_top hne hθ h,
    fun ⟨h₀, h₁⟩ ↦ by rw [h₀, h₁, interpSchattenExp_top_top]⟩

theorem inv_toReal_interpSchattenExp {p₀ p₁ : ℝ≥0∞} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) :
    (interpSchattenExp p₀ p₁ θ).toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ := by
  rw [← ENNReal.toReal_inv, inv_interpSchattenExp,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₀))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₁)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2),
    ENNReal.toReal_ofReal hθ.1, ENNReal.toReal_inv, ENNReal.toReal_inv]

end ENNReal

/-! ### Extended-real Schatten norm `ContinuousLinearMap.schattenENorm` -/

namespace ContinuousLinearMap

section SchattenENorm

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Extended-real Schatten `p`-norm (or quasinorm for `0 < p < 1`) on bounded operators, uniting
`ContinuousLinearMap.schattenQuasiGauge p.toReal` for `p < ⊤` with the extended operator norm
`‖T‖ₑ` at `p = ⊤`. -/
def schattenENorm (p : ℝ≥0∞) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if p = ⊤ then ‖T‖ₑ else T.schattenQuasiGauge p.toReal

theorem schattenENorm_def (p : ℝ≥0∞) (T : E →L[𝕜] F) :
    T.schattenENorm p = if p = ⊤ then ‖T‖ₑ else T.schattenQuasiGauge p.toReal := by
  rw [schattenENorm]

@[simp, grind =]
theorem schattenENorm_top (T : E →L[𝕜] F) : T.schattenENorm ⊤ = ‖T‖ₑ := by
  rw [schattenENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem schattenENorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (T : E →L[𝕜] F) :
    T.schattenENorm p = T.schattenQuasiGauge p.toReal := by
  rw [schattenENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

@[simp, grind =]
theorem schattenENorm_zero {p : ℝ≥0∞} (hp : 0 < p) : (0 : E →L[𝕜] F).schattenENorm p = 0 := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp [schattenENorm_top, eNorm_eq_nnNorm]
  · rw [schattenENorm_of_ne_top htop, schattenQuasiGauge_zero (ENNReal.toReal_pos hp.ne' htop)]

theorem enorm_le_schattenENorm (p : ℝ≥0∞) (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.schattenENorm p := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp
  · rw [schattenENorm_of_ne_top htop]; exact enorm_le_schattenQuasiGauge p.toReal T

theorem schattenENorm_smul {p : ℝ≥0∞} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).schattenENorm p = ‖c‖ₑ * T.schattenENorm p := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp [eNorm_smul]
  · rw [schattenENorm_of_ne_top htop, schattenENorm_of_ne_top htop,
      schattenQuasiGauge_smul (ENNReal.toReal_pos hp.ne' htop)]

@[simp, grind =]
theorem schattenENorm_neg (p : ℝ≥0∞) (T : E →L[𝕜] F) :
    (-T).schattenENorm p = T.schattenENorm p := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp
  · rw [schattenENorm_of_ne_top htop, schattenENorm_of_ne_top htop, schattenQuasiGauge_neg]

theorem schattenENorm_comp_le_left {p : ℝ≥0∞} (hp : 0 < p) (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A.comp T).schattenENorm p ≤ ‖A‖ₑ * T.schattenENorm p := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simpa only [schattenENorm_top] using opENorm_comp_le A T
  · rw [schattenENorm_of_ne_top htop, schattenENorm_of_ne_top htop]
    exact schattenQuasiGauge_comp_le_left (ENNReal.toReal_pos hp.ne' htop) A T

theorem schattenENorm_comp_le_right {p : ℝ≥0∞} (hp : 0 < p) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T.comp B).schattenENorm p ≤ T.schattenENorm p * ‖B‖ₑ := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simpa only [schattenENorm_top] using opENorm_comp_le T B
  · rw [schattenENorm_of_ne_top htop, schattenENorm_of_ne_top htop]
    exact schattenQuasiGauge_comp_le_right (ENNReal.toReal_pos hp.ne' htop) T B

theorem schattenENorm_comp_comp_le {p : ℝ≥0∞} (hp : 0 < p) (A : G →L[𝕜] H) (T : F →L[𝕜] G)
    (B : E →L[𝕜] F) : (A.comp (T.comp B)).schattenENorm p ≤ ‖A‖ₑ * T.schattenENorm p * ‖B‖ₑ := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simpa only [schattenENorm_top] using ((opENorm_comp_le A (T.comp B)).trans
      (mul_le_mul_right (opENorm_comp_le T B) _)).trans_eq (mul_assoc _ _ _).symm
  · rw [schattenENorm_of_ne_top htop, schattenENorm_of_ne_top htop]
    exact schattenQuasiGauge_comp_comp_le (ENNReal.toReal_pos hp.ne' htop) A T B

theorem lowerSemicontinuous_schattenENorm {p : ℝ≥0∞} (hp : 0 < p) :
    LowerSemicontinuous (schattenENorm p : (E →L[𝕜] F) → ℝ≥0∞) := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simpa only [show (schattenENorm ⊤ : (E →L[𝕜] F) → ℝ≥0∞) = (‖·‖ₑ) from
      funext schattenENorm_top] using continuous_eNorm.lowerSemicontinuous
  · rw [show (schattenENorm p : (E →L[𝕜] F) → ℝ≥0∞) = schattenQuasiGauge p.toReal from
      funext (schattenENorm_of_ne_top htop)]
    exact lowerSemicontinuous_schattenQuasiGauge (ENNReal.toReal_pos hp.ne' htop)

end SchattenENorm

section SchattenENormHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

theorem schattenENorm_eq_gauge_schatten {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (T : E →L[𝕜] F) :
    T.schattenENorm p = (TauCeti.OperatorIdealFamily.schatten 𝕜 p.toReal
      (by simpa using ENNReal.toReal_mono hp hp1)).gauge T := by
  rw [schattenENorm_of_ne_top hp, schattenQuasiGauge_eq_gauge_schatten]

@[simp, grind =]
theorem schattenENorm_adjoint (p : ℝ≥0∞) (T : E →L[𝕜] F) :
    (T†).schattenENorm p = T.schattenENorm p := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp [eNorm_eq_nnNorm]
  · rw [schattenENorm_of_ne_top htop, schattenENorm_of_ne_top htop, schattenQuasiGauge_adjoint]

end SchattenENormHilbert

end ContinuousLinearMap

/-! ### Matrix `schattenNormTop` and diagonal formula -/

namespace Matrix

section SchattenNormTop

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Extended-real Schatten `p`-norm (or quasinorm for `0 < p < 1`) on finite complex or real
matrices equipped with the `ℓ²` operator norm, matching `Matrix.schattenNorm p.toReal A` for
`p < ⊤` and `‖A‖ₑ` at `p = ⊤`. -/
def schattenNormTop (p : ℝ≥0∞) (A : Matrix m n 𝕜) : ℝ≥0∞ :=
  if p = ⊤ then ‖A‖ₑ else ENNReal.ofReal (Matrix.schattenNorm p.toReal A)

theorem schattenNormTop_def (p : ℝ≥0∞) (A : Matrix m n 𝕜) :
    schattenNormTop p A =
      if p = ⊤ then ‖A‖ₑ else ENNReal.ofReal (Matrix.schattenNorm p.toReal A) := by
  rw [schattenNormTop]

@[simp, grind =]
theorem schattenNormTop_top (A : Matrix m n 𝕜) : schattenNormTop ⊤ A = ‖A‖ₑ := by
  rw [schattenNormTop_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem schattenNormTop_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (A : Matrix m n 𝕜) :
    schattenNormTop p A = ENNReal.ofReal (Matrix.schattenNorm p.toReal A) := by
  rw [schattenNormTop_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

theorem schattenNormTop_toReal_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (A : Matrix m n 𝕜) :
    (schattenNormTop p A).toReal = Matrix.schattenNorm p.toReal A := by
  rw [schattenNormTop_of_ne_top hp, ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg _ _)]

theorem schattenNormTop_ne_top (p : ℝ≥0∞) (A : Matrix m n 𝕜) : schattenNormTop p A ≠ ⊤ := by
  by_cases htop : p = ⊤
  · subst htop; simp [eNorm_ne_top]
  · rw [schattenNormTop_of_ne_top htop]; exact ENNReal.ofReal_ne_top

theorem schattenNormTop_eq_toContinuousLinearMap {p : ℝ≥0∞} (hp : 0 < p) (A : Matrix m n 𝕜) :
    schattenNormTop p A = (LinearMap.toContinuousLinearMap A.toEuclideanLin).schattenENorm p := by
  by_cases htop : p = ⊤
  · subst htop
    rw [schattenNormTop_top, ContinuousLinearMap.schattenENorm_top, eNorm_eq_nnNorm,
      eNorm_eq_nnNorm, l2_opNNNorm_def]; rfl
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    rw [schattenNormTop_of_ne_top htop, ContinuousLinearMap.schattenENorm_of_ne_top htop,
      ContinuousLinearMap.schattenQuasiGauge_of_pos hp0]
    let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
    have hterm (k : ℕ) : (T.singularValue k : ℝ≥0∞) ^ p.toReal =
        ENNReal.ofReal ((A.toEuclideanLin.singularValues k) ^ p.toReal) := by
      have hsv : (T.singularValue k : ℝ) = A.toEuclideanLin.singularValues k := by
        simpa [T] using T.singularValue_eq_linearMap_singularValues k
      rw [← hsv, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp0.le]
    have htsum : ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p.toReal = ENNReal.ofReal
        (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p.toReal) := by
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.range (Fintype.card n))]
      · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) p.toReal,
          ← Fin.sum_univ_eq_sum_range]
      · intro k hk
        rw [A.toEuclideanLin.singularValues_of_finrank_le (by
          rw [finrank_euclideanSpace]; exact not_lt.mp (by simpa [Finset.mem_range] using hk)),
          Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
    rw [htsum, schattenNorm_def]
    exact (ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg _) p.toReal)
      (one_div_pos.mpr hp0).le).symm

theorem l2_enorm_le_schattenNormTop {p : ℝ≥0∞} (hp : 0 < p) (A : Matrix m n 𝕜) :
    ‖A‖ₑ ≤ schattenNormTop p A := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · rw [schattenNormTop_of_ne_top htop, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (l2_opNorm_le_schattenNorm (ENNReal.toReal_pos hp.ne' htop) A)

theorem schattenNorm_diagonal [DecidableEq m] (p : ℝ) (d : m → 𝕜) :
    Matrix.schattenNorm p (Matrix.diagonal d) = (∑ i : m, ‖d i‖ ^ p) ^ (1 / p) := by
  let e := Fintype.equivFin m
  let d' := d ∘ e.symm
  let π := Tuple.sortDesc (fun k ↦ ‖d' k‖)
  let U : EuclideanSpace 𝕜 m ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (Fintype.card m)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e
  have hconj : (Matrix.diagonal d).toEuclideanLin = (U.symm : _ →ₗ[𝕜] _) ∘ₗ
      (Matrix.diagonal d').toEuclideanLin ∘ₗ (U : _ →ₗ[𝕜] _) := by
    ext x i; simp [U, d', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Matrix.mulVec_diagonal]
  rw [schattenNorm_def, hconj, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]; congr 1
  have hsv (k : Fin (Fintype.card m)) :
      (Matrix.diagonal d').toEuclideanLin.singularValues k = ‖d' (π k)‖ := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun _ 𝕜) d' π
      (Tuple.antitone_sortDesc (fun k ↦ ‖d' k‖)) k
  simp_rw [hsv]
  exact (Equiv.sum_comp π (fun k ↦ ‖d' k‖ ^ p)).trans
    (Equiv.sum_comp e.symm (fun i ↦ ‖d i‖ ^ p))

end SchattenNormTop

end Matrix

/-! ### Hilbert-space Stein–Hirschman Complex Interpolation -/

namespace ContinuousLinearMap

section SteinHirschmanHelpers

private lemma continuousOn_verticalClosedStrip_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1)) :
    ContinuousOn F (Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  rw [Complex.HadamardThreeLines.verticalClosedStrip, ← closure_Ioo zero_ne_one,
    ← closure_preimage_re, ← Complex.HadamardThreeLines.verticalStrip]
  exact hd.continuousOn

private lemma continuous_clm_verticalLine {E : Type*} [TopologicalSpace E] {F : ℂ → E}
    (hF : ContinuousOn F (Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Continuous fun s : ℝ ↦ F ((x : ℂ) + Complex.I * s) :=
  hF.comp_continuous (by fun_prop) fun s ↦ by
    simpa [Complex.HadamardThreeLines.verticalClosedStrip] using hx

private lemma integrable_hirschmanDensity_mul_log_add_eps_of_meas {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hf_meas : Measurable f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s + ε)) := by
  refine ((Real.integrable_hirschmanDensity hα).const_mul
      (max |Real.log ε| |Real.log (M + ε)|)).mono'
      ((Real.continuous_hirschmanDensity hα).measurable.mul
        (Real.measurable_log.comp (hf_meas.add measurable_const))).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.hirschmanDensity_nonneg hα), mul_comm]
  have h1 := Real.log_le_log hε (by linarith [hf_nonneg s] : ε ≤ f s + ε)
  have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) hε)
    (by linarith [hf_bdd s] : f s + ε ≤ M + ε)
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h1),
      h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩) (Real.hirschmanDensity_nonneg hα)

private lemma integral_hirschmanDensity_mul_sub_log_of_meas {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (_hε1 : ε ≤ 1) (hf_meas : Measurable f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    (0 ≤ ∫ s : ℝ, Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s + ε))) ∧
    ∫ s : ℝ, Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s + ε)) =
      Real.log (M + 1) - ∫ s : ℝ, Real.hirschmanDensity α s * Real.log (f s + ε) := by
  refine ⟨integral_nonneg fun s ↦ mul_nonneg (Real.hirschmanDensity_nonneg hα)
    (sub_nonneg.mpr (Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) hε)
      (by linarith [hf_bdd s]))), ?_⟩
  rw [show (fun s : ℝ ↦ Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s + ε))) =
        fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s -
          Real.hirschmanDensity α s * Real.log (f s + ε) from by ext s; ring,
    integral_sub ((Real.integrable_hirschmanDensity hα).const_mul _)
      (integrable_hirschmanDensity_mul_log_add_eps_of_meas hα hε hf_meas hf_nonneg hf_bdd),
    integral_const_mul, Real.integral_hirschmanDensity hα, mul_one]

private lemma log_measurable_integrable_and_limit {f : ℝ → ℝ} {α M C : ℝ}
    (hα : α ∈ Ioo 0 1) (hf_meas : Measurable f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M)
    (h_eps_bound : ∀ n : ℕ, ∫ s : ℝ, Real.hirschmanDensity α s *
      (Real.log (M + 1) - Real.log (f s + 1 / ((n : ℝ) + 1))) ≤ C) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s)) ∧
    Tendsto (fun n : ℕ ↦ ∫ s : ℝ, Real.hirschmanDensity α s *
      Real.log (f s + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (∫ s : ℝ, Real.hirschmanDensity α s * Real.log (f s))) := by
  have hM_nonneg : 0 ≤ M := (hf_nonneg 0).trans (hf_bdd 0)
  let u : ℕ → ℝ → ℝ := fun n s ↦ Real.hirschmanDensity α s *
    (Real.log (M + 1) - Real.log (f s + 1 / ((n : ℝ) + 1)))
  let uLim : ℝ → ℝ := fun s ↦ Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s))
  have hε_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hu_nonneg (n : ℕ) (s : ℝ) : 0 ≤ u n s := by
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact mul_nonneg (Real.hirschmanDensity_nonneg hα)
      (sub_nonneg.mpr (Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) (hε_pos n))
        (by linarith [hf_bdd s, hdiv])))
  have hu_mono (s : ℝ) : Monotone (fun n ↦ u n s) := fun m n hmn ↦ by
    have hle_div : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) (hε_pos n))
        (add_le_add le_rfl hle_div)) _) (Real.hirschmanDensity_nonneg hα)
  have hu_meas (n : ℕ) : Measurable (u n) := (Real.continuous_hirschmanDensity hα).measurable.mul
    (measurable_const.sub (Real.measurable_log.comp (hf_meas.add measurable_const)))
  have hu_int (n : ℕ) : Integrable (u n) := by
    refine ((Real.integrable_hirschmanDensity hα).mul_const
      (Real.log (M + 1) - Real.log (1 / ((n : ℝ) + 1)))).mono'
      (hu_meas n).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hu_nonneg n s)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log (hε_pos n)
      (by linarith [hf_nonneg s])) _) (Real.hirschmanDensity_nonneg hα)
  let G : ℕ → ℝ → ENNReal := fun n s ↦ ENNReal.ofReal (u n s)
  have hG_meas (n : ℕ) : Measurable (G n) := (hu_meas n).ennreal_ofReal
  have h_lint_lt_top : ∫⁻ s : ℝ, (⨆ n, G n s) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    rw [MeasureTheory.lintegral_iSup hG_meas
      fun _ _ hmn s ↦ ENNReal.ofReal_le_ofReal (hu_mono s hmn)]
    exact iSup_le fun n ↦ (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_int n)
      (Eventually.of_forall (hu_nonneg n))) ▸ ENNReal.ofReal_le_ofReal (h_eps_bound n)
  have h_ae_pos : ∀ᵐ s ∂volume, 0 < f s := by
    filter_upwards [MeasureTheory.ae_lt_top (Measurable.iSup hG_meas) h_lint_lt_top.ne] with s hs
    refine lt_of_le_of_ne (hf_nonneg s) fun h0 ↦ ?_
    have h_u_eq : (fun n : ℕ ↦ u n s) = fun n : ℕ ↦
        Real.hirschmanDensity α s * (Real.log ((n : ℝ) + 1) + Real.log (M + 1)) := by
      ext n; simp only [u, ← h0, zero_add, one_div, Real.log_inv, sub_neg_eq_add, add_comm]
    have h_atTop : Tendsto (fun n ↦ u n s) atTop atTop := h_u_eq ▸
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds)).atTop_add tendsto_const_nhds).const_mul_atTop
          (Real.hirschmanDensity_pos hα)
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp h_atTop ((⨆ n, G n s).toReal + 1)).exists
    have hB_le : (⨆ n, G n s).toReal + 1 ≤ (⨆ m, G m s).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
      exact (ENNReal.ofReal_le_ofReal hn).trans
        ((le_iSup (fun m ↦ G m s) n).trans_eq (ENNReal.ofReal_toReal hs.ne).symm)
    linarith
  have huLim_nonneg (s : ℝ) : 0 ≤ uLim s := by
    refine mul_nonneg (Real.hirschmanDensity_nonneg hα) (sub_nonneg.mpr ?_)
    by_cases h0 : f s = 0
    · rw [h0, Real.log_zero]; exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (lt_of_le_of_ne (hf_nonneg s) (Ne.symm h0)) (by linarith [hf_bdd s])
  have hu_lim_pt (s : ℝ) (hs : 0 < f s) : Tendsto (fun n : ℕ ↦ u n s) atTop (𝓝 (uLim s)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub ((Real.continuousAt_log hs.ne').tendsto.comp
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))))
  have huLim_int : Integrable uLim := by
    refine ⟨((Real.continuous_hirschmanDensity hα).measurable.mul
      (measurable_const.sub (Real.measurable_log.comp hf_meas))).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono_ae ?_) h_lint_lt_top⟩
    filter_upwards [h_ae_pos] with s hs
    rw [Real.eNorm_of_nonneg (huLim_nonneg s)]
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu_lim_pt s hs))
      (Eventually.of_forall fun n ↦ le_iSup (fun m ↦ G m s) n)
  have h_base_int : Integrable (fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s) :=
    (Real.integrable_hirschmanDensity hα).const_mul _
  have h_flog_eq : (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s)) =
      fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s - uLim s := by
    ext s; dsimp only [uLim]; ring
  refine ⟨h_flog_eq ▸ h_base_int.sub huLim_int, ?_⟩
  have h_lim_u : Tendsto (fun n : ℕ ↦ ∫ s : ℝ, u n s) atTop (𝓝 (∫ s : ℝ, uLim s)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence uLim
      (fun n ↦ (hu_meas n).aestronglyMeasurable) huLim_int (fun n ↦ ?_) ?_
    · filter_upwards [h_ae_pos] with s hs
      rw [Real.norm_of_nonneg (hu_nonneg n s)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hs
        (by linarith [hε_pos n])) _) (Real.hirschmanDensity_nonneg hα)
    · filter_upwards [h_ae_pos] with s hs; exact hu_lim_pt s hs
  have h_int_un (n : ℕ) : ∫ s : ℝ, Real.hirschmanDensity α s *
      Real.log (f s + 1 / ((n : ℝ) + 1)) =
      (∫ s : ℝ, Real.log (M + 1) * Real.hirschmanDensity α s) - ∫ s : ℝ, u n s := by
    rw [show (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s + 1 / ((n : ℝ) + 1))) =
        fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s - u n s by
        ext s; dsimp only [u]; ring,
      integral_sub h_base_int (hu_int n)]
  simp_rw [h_int_un]; rw [h_flog_eq, integral_sub h_base_int huLim_int]
  exact tendsto_const_nhds.sub h_lim_u

private lemma gramMatrix_eq_adjoint_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {r : ℕ} {eV : Fin r → H₁} (heV : Orthonormal ℂ eV)
    {eU : Fin r → H₂} (heU : Orthonormal ℂ eU) (T : H₁ →L[ℂ] H₂) :
    LinearMap.toContinuousLinearMap
        (Matrix.of fun i j ↦ ⟪eU i, T (eV j)⟫_ℂ).toEuclideanLin =
      (heU.synthesisMapIsometry.toContinuousLinearMap)† ∘L
        T ∘L heV.synthesisMapIsometry.toContinuousLinearMap := by
  have hadj (y : H₂) (i : Fin r) :
      WithLp.ofLp (adjoint heU.synthesisMapIsometry.toContinuousLinearMap y) i = ⟪eU i, y⟫_ℂ :=
    heU.adjoint_synthesisMapIsometry_apply y i
  ext x i
  simp only [coe_comp, Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, heV.synthesisMapIsometry_apply, map_sum,
    map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    hadj, mul_comm]

private lemma gramMatrix_schattenNormTop_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {r : ℕ} {eV : Fin r → H₁} (heV : Orthonormal ℂ eV)
    {eU : Fin r → H₂} (heU : Orthonormal ℂ eU) {p : ℝ≥0∞} (hp : 0 < p) (T : H₁ →L[ℂ] H₂) :
    Matrix.schattenNormTop p (Matrix.of fun i j ↦ ⟪eU i, T (eV j)⟫_ℂ) ≤ T.schattenENorm p := by
  have hEV : ‖heV.synthesisMapIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact heV.synthesisMapIsometry.norm_toContinuousLinearMap_le
  have hEU : ‖(heU.synthesisMapIsometry.toContinuousLinearMap)†‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm,
      adjoint.norm_map]
    exact heU.synthesisMapIsometry.norm_toContinuousLinearMap_le
  rw [Matrix.schattenNormTop_eq_toContinuousLinearMap hp, gramMatrix_eq_adjoint_comp heV heU T]
  exact ((schattenENorm_comp_comp_le hp _ T _).trans
    (mul_le_mul' (mul_le_mul' hEU le_rfl) hEV)).trans_eq (by rw [one_mul, mul_one])

private lemma norm_trace_mul_diagonal_le {r : ℕ} {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    {pθ S : ℝ} (hpθ_pos : 0 < pθ) (hS_pos : 0 < S) (σ : Fin r → ℝ≥0)
    (hS_eq : S = ∑ k : Fin r, (σ k : ℝ) ^ pθ) {w : ℂ}
    (hw_re : w.re = pθ * (1 - p₀.toReal⁻¹)) {B : ℝ} (hB_nonneg : 0 ≤ B)
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : Matrix.schattenNormTop p₀ M ≤ ENNReal.ofReal B) :
    ‖(M * Matrix.diagonal fun k ↦ if σ k = 0 then (0 : ℂ) else
      Complex.exp (w * (Real.log ((σ k : ℝ) / S ^ (1 / pθ)) : ℂ))).trace‖ ≤ B := by
  let u : Fin r → ℝ := fun k ↦ (σ k : ℝ) / S ^ (1 / pθ)
  let d : Fin r → ℂ := fun k ↦
    if σ k = 0 then 0 else Complex.exp (w * (Real.log (u k) : ℂ))
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal d
  have hS_rpow_pos : 0 < S ^ (1 / pθ) := Real.rpow_pos_of_pos hS_pos _
  have hu_pos (k : Fin r) (hk : σ k ≠ 0) : 0 < u k :=
    div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk)) hS_rpow_pos
  have hd_norm (k : Fin r) (hk : σ k ≠ 0) : ‖d k‖ = (u k) ^ w.re := by
    simp only [d, hk, ↓reduceIte, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero]
    rw [mul_comm, ← Real.rpow_def_of_pos (hu_pos k hk)]
  have h_sum_u : ∑ k : Fin r, (if σ k = 0 then (0 : ℝ) else (u k) ^ pθ) = 1 := by
    have hterm (k : Fin r) : (if σ k = 0 then (0 : ℝ) else (u k) ^ pθ) = (σ k : ℝ) ^ pθ / S := by
      split_ifs with hk
      · rw [hk, NNReal.coe_zero, Real.zero_rpow hpθ_pos.ne', zero_div]
      · dsimp only [u]; rw [Real.div_rpow (NNReal.coe_nonneg _) hS_rpow_pos.le,
          ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hpθ_pos.ne', Real.rpow_one]
    simp_rw [hterm, ← Finset.sum_div, ← hS_eq, div_self hS_pos.ne']
  have htrace_le := Matrix.norm_trace_le_schattenNorm_one (M * D)
  by_cases htop : p₀ = ⊤
  · subst htop
    have hD1 : Matrix.schattenNorm 1 D = 1 := by
      rw [Matrix.schattenNorm_diagonal 1]; simp only [Real.rpow_one, div_one]
      have hd_pow (k : Fin r) : ‖d k‖ = if σ k = 0 then 0 else (u k) ^ pθ := by
        by_cases hk : σ k = 0
        · simp [d, hk]
        · simp only [hk, ↓reduceIte, hd_norm k hk, show w.re = pθ by simpa using hw_re]
      simp_rw [hd_pow, h_sum_u]
    rw [Matrix.schattenNormTop_top, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ENNReal.ofReal_le_ofReal_iff hB_nonneg] at hM
    exact htrace_le.trans ((Matrix.schattenNorm_mul_le_l2_opNorm_mul one_pos M D).trans
      (by rw [hD1, mul_one]; exact hM))
  · have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos (one_pos.trans_le hp₀).ne' htop
    have hM_schatten : Matrix.schattenNorm p₀.toReal M ≤ B := by
      rwa [Matrix.schattenNormTop_of_ne_top htop, ENNReal.ofReal_le_ofReal_iff hB_nonneg] at hM
    rcases eq_or_lt_of_le hp₀ with rfl | hp₀_gt
    · have hw_eq : w.re = 0 := by simpa using hw_re
      have hD_op : ‖D‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; by_cases hk : σ k = 0 <;>
          [simp [d, hk]; rw [hd_norm k hk, hw_eq, Real.rpow_zero]]
      exact htrace_le.trans ((Matrix.schattenNorm_mul_le_mul_l2_opNorm one_pos M D).trans
        ((mul_le_mul (by simpa using hM_schatten) hD_op (norm_nonneg D) hB_nonneg).trans_eq
          (mul_one B)))
    · have hp₀_gt1 : 1 < p₀.toReal := by simpa using ENNReal.toReal_strict_mono htop hp₀_gt
      let q₀ : ℝ := (1 - p₀.toReal⁻¹)⁻¹
      have hq₀_pos : 0 < q₀ := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp₀_gt1))
      have hconj : 1 / (1 : ℝ) = 1 / p₀.toReal + 1 / q₀ := by simp [q₀]
      have hDq : Matrix.schattenNorm q₀ D = 1 := by
        rw [Matrix.schattenNorm_diagonal q₀]
        have hterm (k : Fin r) : ‖d k‖ ^ q₀ = if σ k = 0 then 0 else (u k) ^ pθ := by
          split_ifs with hk
          · simp [d, hk, Real.zero_rpow hq₀_pos.ne']
          · rw [hd_norm k hk, show w.re = pθ / q₀ by rw [hw_re, div_eq_mul_inv, inv_inv],
              ← Real.rpow_mul (hu_pos k hk).le, div_mul_cancel₀ _ hq₀_pos.ne']
        simp_rw [hterm, h_sum_u, Real.one_rpow]
      exact htrace_le.trans ((Matrix.schattenNorm_mul_le hp₀_pos hq₀_pos one_pos hconj M D).trans
        (by rw [hDq, mul_one]; exact hM_schatten))

private lemma norm_le_of_schattenENorm_bdd
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂]
    {p₀ p₁ : ℝ≥0∞} {F : ℂ → H₁ →L[ℂ] H₂} {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C)
    (z : ℂ) (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) : ‖F z‖ ≤ C := by
  have hle := (enorm_le_schattenENorm _ (F z)).trans (hC_bdd z hz)
  rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_le_ofReal_iff hC_nonneg] at hle

private lemma measurable_schattenENorm_verticalLine
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {F : ℂ → H₁ →L[ℂ] H₂} (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    {p : ℝ≥0∞} (hp : 0 < p) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Measurable fun s : ℝ ↦ ((F ((x : ℂ) + Complex.I * s)).schattenENorm p).toReal := by
  have hline := continuous_clm_verticalLine (continuousOn_verticalClosedStrip_clm hd) hx
  have hlsc : LowerSemicontinuous fun s : ℝ ↦ (F ((x : ℂ) + Complex.I * s)).schattenENorm p :=
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦
      hline.isOpen_preimage _ ((lowerSemicontinuous_schattenENorm hp).isOpen_preimage y)
  exact ENNReal.measurable_toReal.comp hlsc.measurable

private lemma boundary_schatten_meas_bdd {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {p₀ p₁ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C) :
    (Measurable fun s : ℝ ↦ ((F (Complex.I * s)).schattenENorm p₀).toReal) ∧
    (Measurable fun s : ℝ ↦ ((F (1 + Complex.I * s)).schattenENorm p₁).toReal) ∧
    (∀ s : ℝ, ((F (Complex.I * s)).schattenENorm p₀).toReal ≤ C) ∧
    (∀ s : ℝ, ((F (1 + Complex.I * s)).schattenENorm p₁).toReal ≤ C) :=
  ⟨by simpa using measurable_schattenENorm_verticalLine hd hp₀ ⟨le_rfl, zero_le_one⟩,
    by simpa using measurable_schattenENorm_verticalLine hd hp₁ ⟨zero_le_one, le_rfl⟩,
    fun s ↦ ENNReal.toReal_le_of_le_ofReal hC_nonneg (by
      simpa [ENNReal.interpSchattenExp_zero] using hC_bdd (Complex.I * s)
        (by simp [Complex.HadamardThreeLines.verticalClosedStrip])),
    fun s ↦ ENNReal.toReal_le_of_le_ofReal hC_nonneg (by
      simpa [ENNReal.interpSchattenExp_one] using hC_bdd (1 + Complex.I * s)
        (by simp [Complex.HadamardThreeLines.verticalClosedStrip]))⟩

private lemma norm_hirschman_eps_le_of_boundary_le
    {f₀ f₁ : ℝ → ℝ} {θ M ε : ℝ} (hθ : θ ∈ Ioo 0 1) (hε : 0 < ε)
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nonneg : ∀ s, 0 ≤ f₀ s) (hf₁_nonneg : ∀ s, 0 ≤ f₁ s)
    (hf₀_bdd : ∀ s, f₀ s ≤ M) (hf₁_bdd : ∀ s, f₁ s ≤ M)
    {g : ℂ → ℂ} (hg_diff : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hg_bdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hg₀ : ∀ s : ℝ, ‖g (Complex.I * s)‖ ≤ f₀ s)
    (hg₁ : ∀ s : ℝ, ‖g (1 + Complex.I * s)‖ ≤ f₁ s) :
    ‖g θ‖ ≤ Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s * Real.log (f₀ s + ε)) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s * Real.log (f₁ s + ε))) := by
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩
  have hcl := continuousOn_verticalClosedStrip_clm hg_diff
  have hmono {α : ℝ} (hα : α ∈ Ioo 0 1) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
      (hu0 : ∀ s, 0 ≤ u s) (hv0 : ∀ s, 0 ≤ v s) (hvM : ∀ s, v s ≤ M) (huv : ∀ s, u s ≤ v s) :
      ∫ s : ℝ, Real.hirschmanDensity α s * Real.log (u s + ε) ≤
        ∫ s : ℝ, Real.hirschmanDensity α s * Real.log (v s + ε) :=
    integral_mono
      (integrable_hirschmanDensity_mul_log_add_eps_of_meas hα hε hu hu0 fun s ↦
        (huv s).trans (hvM s))
      (integrable_hirschmanDensity_mul_log_add_eps_of_meas hα hε hv hv0 hvM)
      fun s ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log (add_pos_of_nonneg_of_pos (hu0 s) hε) (add_le_add_left (huv s) ε))
        (Real.hirschmanDensity_nonneg hα)
  refine (Complex.norm_le_exp_hirschman_eps hg_diff hg_bdd hθ hε).trans (Real.exp_le_exp.mpr
    (add_le_add
      (mul_le_mul_of_nonneg_left (hmono h1θ (by
          simpa using (continuous_clm_verticalLine hcl ⟨le_rfl, zero_le_one⟩).norm.measurable)
        hf₀_meas (fun _ ↦ norm_nonneg _) hf₀_nonneg hf₀_bdd hg₀) h1θ.1.le)
      (mul_le_mul_of_nonneg_left (hmono hθ (by
          simpa using (continuous_clm_verticalLine hcl ⟨zero_le_one, le_rfl⟩).norm.measurable)
        hf₁_meas (fun _ ↦ norm_nonneg _) hf₁_nonneg hf₁_bdd hg₁) hθ.1.le)))

private lemma integral_hirschmanDensity_mul_log_add_eps_le {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hf_meas : Measurable f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    ∫ s : ℝ, Real.hirschmanDensity α s * Real.log (f s + ε) ≤ Real.log (M + ε) := by
  refine (integral_mono (integrable_hirschmanDensity_mul_log_add_eps_of_meas hα hε hf_meas
      hf_nonneg hf_bdd) ((Real.integrable_hirschmanDensity hα).mul_const (Real.log (M + ε)))
    fun s ↦ mul_le_mul_of_nonneg_left (Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) hε)
      (by linarith [hf_bdd s])) (Real.hirschmanDensity_nonneg hα)).trans_eq ?_
  rw [integral_mul_const, Real.integral_hirschmanDensity hα, one_mul]

private lemma steinHirschman_eps_top_top
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp ⊤ ⊤ z.re) ≤ ENNReal.ofReal C)
    {ε : ℝ} (hε : 0 < ε) :
    (F θ).schattenENorm ⊤ ≤ ENNReal.ofReal (Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (((F (Complex.I * s)).schattenENorm ⊤).toReal + ε)) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (((F (1 + Complex.I * s)).schattenENorm ⊤).toReal + ε)))) := by
  have hF_norm := norm_le_of_schattenENorm_bdd hC_nonneg hC_bdd
  obtain ⟨hF_meas0, hF_meas1, hF_bdd0, hF_bdd1⟩ :=
    boundary_schatten_meas_bdd (p₀ := ⊤) (p₁ := ⊤) (by simp) (by simp) hd hC_nonneg hC_bdd
  rw [schattenENorm_top, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
  refine opNorm_le_bound _ (Real.exp_pos _).le fun x ↦ ?_
  by_cases hx : F θ x = 0
  · rw [hx, norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg x)
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  let v : H₁ := (‖x‖⁻¹ : ℂ) • x
  let u : H₂ := (‖F θ x‖⁻¹ : ℂ) • F θ x
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let L : (H₁ →L[ℂ] H₂) →L[ℂ] ℂ := (innerSL ℂ u).comp (apply ℂ H₂ v)
  let g : ℂ → ℂ := fun z ↦ L (F z)
  have hg_norm (z : ℂ) : ‖g z‖ ≤ ‖F z‖ :=
    (norm_inner_le_norm u _).trans (by
      rw [hu, one_mul]; exact ((F z).le_opNorm v).trans_eq (by rw [hv, mul_one]))
  have hgθ_le := norm_hirschman_eps_le_of_boundary_le hθ hε hF_meas0 hF_meas1
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hF_bdd0 hF_bdd1
    ⟨fun z hz ↦ L.differentiableAt.comp_differentiableWithinAt z (hd.differentiableOn z hz),
      L.continuous.comp_continuousOn hd.continuousOn⟩
    ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact (hg_norm z).trans (hF_norm z hz)⟩
    (fun s ↦ by simpa [schattenENorm_top] using hg_norm (Complex.I * s))
    (fun s ↦ by simpa [schattenENorm_top] using hg_norm (1 + Complex.I * s))
  have hgθ_eq : ‖(L ∘ F) θ‖ = ‖F θ x‖ / ‖x‖ := by
    rw [show (L ∘ F) θ = ((‖F θ x‖ / ‖x‖ : ℝ) : ℂ) by
      change ⟪u, F θ v⟫_ℂ = _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
      push_cast; field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hx0],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rwa [hgθ_eq, div_le_iff₀ (norm_pos_iff.mpr hx0)] at hgθ_le

private lemma steinHirschman_eps_finite
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hfin : p₀ < ⊤ ∨ p₁ < ⊤)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C)
    {ε : ℝ} (hε : 0 < ε) :
    (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≤ ENNReal.ofReal (Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (((F (Complex.I * s)).schattenENorm p₀).toReal + ε)) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (((F (1 + Complex.I * s)).schattenENorm p₁).toReal + ε)))) := by
  set pθ : ℝ≥0∞ := ENNReal.interpSchattenExp p₀ p₁ θ
  have hpθ_ge1 : 1 ≤ pθ := ENNReal.one_le_interpSchattenExp hp₀ hp₁ ⟨hθ.1.le, hθ.2.le⟩
  have hpθ_ne : pθ ≠ ⊤ := (ENNReal.interpSchattenExp_lt_top hfin hθ).ne
  have hpθ_real_ge1 : 1 ≤ pθ.toReal := by simpa using ENNReal.toReal_mono hpθ_ne hpθ_ge1
  have hpθ_real_pos : 0 < pθ.toReal := zero_lt_one.trans_le hpθ_real_ge1
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hpθ_pos : 0 < pθ := zero_lt_one.trans_le hpθ_ge1
  have hF_norm := norm_le_of_schattenENorm_bdd hC_nonneg hC_bdd
  obtain ⟨hF_meas0, hF_meas1, hF_bdd0, hF_bdd1⟩ :=
    boundary_schatten_meas_bdd hp₀_pos hp₁_pos hd hC_nonneg hC_bdd
  rw [schattenENorm_eq_gauge_schatten hpθ_ge1 hpθ_ne]
  refine TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_finiteDimensional_starProjection
    hpθ_real_ge1 (F θ) fun U _ V _ ↦ ?_
  rw [← schattenQuasiGauge_eq_gauge_schatten, ← schattenENorm_of_ne_top hpθ_ne]
  let T₀ : V →L[ℂ] U := U.orthogonalProjectionOnto ∘L F θ ∘L V.subtypeL
  have hproj_le : (U.starProjection ∘L F θ ∘L V.starProjection).schattenENorm pθ ≤
      T₀.schattenENorm pθ := by
    rw [show U.starProjection ∘L F θ ∘L V.starProjection =
        U.subtypeL ∘L T₀ ∘L V.orthogonalProjectionOnto by
      ext x; simp [T₀, Submodule.coe_orthogonalProjectionOnto_apply]]
    exact ((schattenENorm_comp_comp_le hpθ_pos _ T₀ _).trans (mul_le_mul' (mul_le_mul'
      (show ‖U.subtypeL‖ₑ ≤ 1 by
        simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using U.norm_subtypeL_le) le_rfl)
      (show ‖V.orthogonalProjectionOnto‖ₑ ≤ 1 by
        simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using
          V.orthogonalProjectionOnto_norm_le))).trans_eq (by rw [one_mul, mul_one])
  refine hproj_le.trans ?_
  by_cases hT₀ : T₀ = 0
  · rw [hT₀, schattenENorm_zero hpθ_pos]; exact bot_le
  let r : ℕ := min (Module.finrank ℂ V) (Module.finrank ℂ U)
  let σ : Fin r → ℝ≥0 := fun k ↦ T₀.singularValue k
  have hσ_eq (k : Fin r) : (σ k : ℝ) = (T₀ : V →ₗ[ℂ] U).singularValues k :=
    T₀.singularValue_eq_linearMap_singularValues k
  let S : ℝ := ∑ k : Fin r, (σ k : ℝ) ^ pθ.toReal
  have hT₀_norm : T₀.schattenENorm pθ = ENNReal.ofReal (S ^ (1 / pθ.toReal)) := by
    rw [schattenENorm_of_ne_top hpθ_ne, schattenQuasiGauge_of_pos hpθ_real_pos]
    have htsum : ∑' k : ℕ, (T₀.singularValue k : ℝ≥0∞) ^ pθ.toReal = ENNReal.ofReal S := by
      simp_rw [fun k : ℕ ↦ show (T₀.singularValue k : ℝ≥0∞) ^ pθ.toReal =
          ENNReal.ofReal ((T₀.singularValue k : ℝ) ^ pθ.toReal) by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hpθ_real_pos.le]]
      rw [tsum_eq_sum (s := Finset.range r)]
      · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              Real.rpow_nonneg (NNReal.coe_nonneg _) pθ.toReal, ← Fin.sum_univ_eq_sum_range]
      · intro k hk
        have hsv0 : (T₀ : V →ₗ[ℂ] U).singularValues k = 0 :=
          (min_le_iff.mp (not_lt.mp (by simpa [r, Finset.mem_range] using hk))).elim
            (T₀ : V →ₗ[ℂ] U).singularValues_of_finrank_le
            (T₀ : V →ₗ[ℂ] U).singularValues_of_finrank_le_right
        rw [← T₀.singularValue_eq_linearMap_singularValues k] at hsv0
        rw [hsv0, Real.zero_rpow hpθ_real_pos.ne', ENNReal.ofReal_zero]
    rw [htsum, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) pθ.toReal)
      (one_div_pos.mpr hpθ_real_pos).le]
  have hS_pos : 0 < S := by
    refine lt_of_le_of_ne
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) pθ.toReal) fun h0 ↦ ?_
    have h1 := (enorm_le_schattenENorm pθ T₀).trans_eq hT₀_norm
    rw [← h0, Real.zero_rpow (one_div_pos.mpr hpθ_real_pos).ne', ENNReal.ofReal_zero] at h1
    exact hT₀ (norm_eq_zero.mp (by simpa [eNorm_eq_nnNorm] using h1))
  obtain ⟨v, w, hv, hw, hT₀_svd⟩ :=
    (T₀ : V →ₗ[ℂ] U).exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let eV : Fin r → H₁ := fun i ↦ (v i : H₁)
  let eU : Fin r → H₂ := fun i ↦ (w i : H₂)
  have heV : Orthonormal ℂ eV := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [eV, Submodule.coe_inner] using orthonormal_iff_ite.mp hv i j
  have heU : Orthonormal ℂ eU := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [eU, Submodule.coe_inner] using orthonormal_iff_ite.mp hw i j
  have h1_sub {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - p.toReal⁻¹ := by
    by_cases htop : p = ⊤
    · subst htop; norm_num
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono htop hp))
  let u : Fin r → ℝ := fun k ↦ (σ k : ℝ) / S ^ (1 / pθ.toReal)
  let w_exp : ℂ → ℂ := fun z ↦
    (pθ.toReal : ℂ) * ((1 - z) * ((1 - p₀.toReal⁻¹ : ℝ) : ℂ) + z * ((1 - p₁.toReal⁻¹ : ℝ) : ℂ))
  let d : ℂ → Fin r → ℂ := fun z k ↦
    if σ k = 0 then 0 else Complex.exp (w_exp z * (Real.log (u k) : ℂ))
  let M : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z ↦ Matrix.of fun i j ↦ ⟪eU i, F z (eV j)⟫_ℂ
  let g : ℂ → ℂ := fun z ↦ (M z * Matrix.diagonal (d z)).trace
  have hg_sum (z : ℂ) : g z = ∑ k : Fin r, ⟪eU k, F z (eV k)⟫_ℂ * d z k := by
    simp [g, M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hw_re (z : ℂ) :
      (w_exp z).re = pθ.toReal * ((1 - z.re) * (1 - p₀.toReal⁻¹) + z.re * (1 - p₁.toReal⁻¹)) := by
    simp [w_exp, mul_re, sub_re, one_re, ofReal_re, ofReal_im]
  have hg_diff : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    let L (k : Fin r) : (H₁ →L[ℂ] H₂) →L[ℂ] ℂ := (innerSL ℂ (eU k)).comp (apply ℂ H₂ (eV k))
    rw [show g = fun z ↦ ∑ k : Fin r, L k (F z) * d z k from funext hg_sum]
    have hd_diff (k : Fin r) : Differentiable ℂ (fun z ↦ d z k) := by
      by_cases hk : σ k = 0 <;> simp only [d, hk, ↓reduceIte]
      · exact differentiable_const 0
      · exact ((by fun_prop : Differentiable ℂ w_exp).mul_const _).cexp
    exact ⟨DifferentiableOn.fun_sum fun k _ ↦ DifferentiableOn.mul
        (fun z hz ↦ (L k).differentiableAt.comp_differentiableWithinAt z
          (hd.differentiableOn z hz)) (hd_diff k).differentiableOn,
      continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.mul
        ((L k).continuous.comp_continuousOn hd.continuousOn) (hd_diff k).continuous.continuousOn⟩
  have hS_rpow_pos : 0 < S ^ (1 / pθ.toReal) := Real.rpow_pos_of_pos hS_pos _
  have hu_pos (k : Fin r) (hk : σ k ≠ 0) : 0 < u k :=
    div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk)) hS_rpow_pos
  have hu_le_one (k : Fin r) : u k ≤ 1 := by
    have hle_sum : (σ k : ℝ) ^ pθ.toReal ≤ S := Finset.single_le_sum
      (fun j _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) pθ.toReal) (Finset.mem_univ k)
    refine (div_le_one hS_rpow_pos).mpr (le_trans ?_ (Real.rpow_le_rpow
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hle_sum (one_div_pos.mpr hpθ_real_pos).le))
    rw [← Real.rpow_mul (NNReal.coe_nonneg _), mul_one_div_cancel hpθ_real_pos.ne', Real.rpow_one]
  have hd_norm_le_one {z : ℂ} (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1)
      (k : Fin r) : ‖d z k‖ ≤ 1 := by
    by_cases hk : σ k = 0
    · simp [d, hk]
    · have hw_nonneg : 0 ≤ (w_exp z).re := by
        rw [hw_re]; exact mul_nonneg hpθ_real_pos.le (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hz.2) (h1_sub hp₀)) (mul_nonneg hz.1 (h1_sub hp₁)))
      simp only [d, hk, ↓reduceIte, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw_nonneg
        (Real.log_nonpos (hu_pos k hk).le (hu_le_one k)))
  have hg_bdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨(r : ℝ) * C, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    rw [Function.comp_apply, hg_sum]
    have hterm (k : Fin r) : ‖⟪eU k, F z (eV k)⟫_ℂ * d z k‖ ≤ C := by
      have hMkk : ‖⟪eU k, F z (eV k)⟫_ℂ‖ ≤ C :=
        ((norm_inner_le_norm (eU k) _).trans_eq (by rw [heU.norm_eq_one k, one_mul])).trans
          ((((F z).le_opNorm (eV k)).trans_eq (by rw [heV.norm_eq_one k, mul_one])).trans
            (hF_norm z hz))
      rw [norm_mul]
      exact (mul_le_mul hMkk (hd_norm_le_one hz k) (norm_nonneg _) hC_nonneg).trans_eq (mul_one C)
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hg_line {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
      (hp_eq : ENNReal.interpSchattenExp p₀ p₁ x = p)
      (hwx : ∀ s : ℝ, (w_exp ((x : ℂ) + Complex.I * s)).re = pθ.toReal * (1 - p.toReal⁻¹))
      (s : ℝ) :
      ‖g ((x : ℂ) + Complex.I * s)‖ ≤ ((F ((x : ℂ) + Complex.I * s)).schattenENorm p).toReal := by
    have hz : (x : ℂ) + Complex.I * s ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
      simpa [Complex.HadamardThreeLines.verticalClosedStrip] using hx
    have hle : (F ((x : ℂ) + Complex.I * s)).schattenENorm p ≤ ENNReal.ofReal C := by
      simpa [hp_eq] using hC_bdd ((x : ℂ) + Complex.I * s) hz
    exact norm_trace_mul_diagonal_le hp1 hpθ_real_pos hS_pos σ rfl (hwx s) ENNReal.toReal_nonneg
      ((gramMatrix_schattenNormTop_le heV heU (zero_lt_one.trans_le hp1) _).trans_eq
        (ENNReal.ofReal_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne).symm)
  have hgθ_le := norm_hirschman_eps_le_of_boundary_le hθ hε hF_meas0 hF_meas1
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hF_bdd0 hF_bdd1 hg_diff hg_bdd
    (fun s ↦ by
      simpa using hg_line (x := 0) ⟨le_rfl, zero_le_one⟩ hp₀
        (ENNReal.interpSchattenExp_zero p₀ p₁) (fun t ↦ by rw [hw_re]; simp) s)
    (fun s ↦ hg_line (x := 1) ⟨zero_le_one, le_rfl⟩ hp₁
      (ENNReal.interpSchattenExp_one p₀ p₁) (fun t ↦ by rw [hw_re]; simp) s)
  have hgθ_eq : g θ = ((S ^ (1 / pθ.toReal) : ℝ) : ℂ) := by
    have hMθ (k : Fin r) : ⟪eU k, F θ (eV k)⟫_ℂ = (σ k : ℂ) := by
      have horth : ⟪(w k : H₂), F θ (eV k) - U.starProjection (F θ (eV k))⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp
          (Submodule.sub_starProjection_mem_orthogonal (F θ (eV k))) (w k).1 (w k).2
      have hinner_proj : ⟪eU k, F θ (eV k)⟫_ℂ = ⟪w k, T₀ (v k)⟫_ℂ := by
        have hdecomp : F θ (eV k) =
            (T₀ (v k) : H₂) + (F θ (eV k) - U.starProjection (F θ (eV k))) := by
          rw [show (T₀ (v k) : H₂) = U.starProjection (F θ (eV k)) by
            simp [T₀, eV, Submodule.coe_orthogonalProjectionOnto_apply], add_sub_cancel]
        change ⟪(w k : H₂), F θ (eV k)⟫_ℂ = ⟪w k, T₀ (v k)⟫_ℂ
        rw [hdecomp, inner_add_right, horth, add_zero]; rfl
      have hT₀_vk : T₀ (v k) = (σ k : ℂ) • w k := by
        have h_apply := LinearMap.congr_fun hT₀_svd (v k)
        simp only [coe_coe, LinearMap.sum_apply, LinearMap.smul_apply,
          InnerProductSpace.rankOne_apply] at h_apply
        rw [h_apply]
        refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
          (fun hk ↦ absurd (Finset.mem_univ _) hk)).trans ?_
        · simp [orthonormal_iff_ite.mp hv j k, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        · have hvk : ⟪v k, v k⟫_ℂ = 1 := (orthonormal_iff_ite.mp hv k k).trans (by simp)
          simp only [hvk, one_smul, hσ_eq k]; rfl
      have hwk : ⟪w k, w k⟫_ℂ = 1 := (orthonormal_iff_ite.mp hw k k).trans (by simp)
      simp only [hinner_proj, hT₀_vk, inner_smul_right, hwk, mul_one]
    have hwθ : w_exp θ = ((pθ.toReal - 1 : ℝ) : ℂ) := by
      have hreal : pθ.toReal * ((1 - θ) * (1 - p₀.toReal⁻¹) + θ * (1 - p₁.toReal⁻¹)) =
          pθ.toReal - 1 := by
        rw [show (1 - θ) * (1 - p₀.toReal⁻¹) + θ * (1 - p₁.toReal⁻¹) =
            1 - ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) by ring,
          ← ENNReal.inv_toReal_interpSchattenExp hp₀_pos.ne' hp₁_pos.ne' ⟨hθ.1.le, hθ.2.le⟩,
          mul_sub, mul_one, mul_inv_cancel₀ hpθ_real_pos.ne']
      simp only [w_exp, ← hreal]; push_cast; rfl
    have hterm (k : Fin r) : ⟪eU k, F θ (eV k)⟫_ℂ * d θ k =
        (((σ k : ℝ) ^ pθ.toReal / S * S ^ (1 / pθ.toReal) : ℝ) : ℂ) := by
      rw [hMθ k]
      by_cases hk : σ k = 0
      · simp [d, hk, Real.zero_rpow hpθ_real_pos.ne']
      · have hexp_re : d θ k = (((u k) ^ (pθ.toReal - 1) : ℝ) : ℂ) := by
          simp only [d, hk, ↓reduceIte, hwθ, ← ofReal_mul, ← Complex.ofReal_exp]
          rw [mul_comm, ← Real.rpow_def_of_pos (hu_pos k hk)]
        rw [hexp_re, ← ofReal_mul]; congr 1
        nth_rw 1 [show (σ k : ℝ) = S ^ (1 / pθ.toReal) * u k by
          dsimp only [u]; rw [mul_div_cancel₀ _ hS_rpow_pos.ne']]
        rw [mul_assoc, ← Real.rpow_one_add' (hu_pos k hk).le (by linarith [hpθ_real_ge1]),
          add_sub_cancel]
        dsimp only [u]
        rw [Real.div_rpow (NNReal.coe_nonneg _) hS_rpow_pos.le, ← Real.rpow_mul hS_pos.le,
          one_div_mul_cancel hpθ_real_pos.ne', Real.rpow_one, mul_comm]
    rw [hg_sum]; simp_rw [hterm, ← ofReal_sum]; congr 1
    rw [← Finset.sum_mul, ← Finset.sum_div]; dsimp only [S]; rw [div_self hS_pos.ne', one_mul]
  rw [hgθ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_rpow_pos.le] at hgθ_le
  exact hT₀_norm.trans_le (ENNReal.ofReal_le_ofReal hgθ_le)

end SteinHirschmanHelpers

section SteinHirschmanMain

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma toReal_schattenENorm_pos {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {F : ℂ → H₁ →L[ℂ] H₂}
    (hB : ∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C)
    (hFθ : F θ ≠ 0) :
    (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≠ ⊤ ∧
      0 < ((F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ)).toReal := by
  obtain ⟨C, hC⟩ := hB
  have hne : (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≠ ⊤ := by
    have hle := hC θ (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ.1.le, hθ.2.le])
    simp only [ofReal_re] at hle; exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨hne, ENNReal.toReal_pos (lt_of_lt_of_le (by simp [eNorm_eq_nnNorm, hFθ])
    (enorm_le_schattenENorm _ (F θ))).ne' hne⟩

/-- Epsilon-regularized Stein–Hirschman complex interpolation inequality for bounded
operator-valued holomorphic families on the vertical strip `0 < Re z < 1`. -/
theorem steinHirschman_eps {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : ∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C)
    {ε : ℝ} (hε : 0 < ε) :
    (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≤ ENNReal.ofReal (Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (((F (Complex.I * s)).schattenENorm p₀).toReal + ε)) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (((F (1 + Complex.I * s)).schattenENorm p₁).toReal + ε)))) := by
  obtain ⟨C₀, hC₀⟩ := hB
  have hC_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal (max C₀ 0) :=
    fun z hz ↦ (hC₀ z hz).trans (ENNReal.ofReal_le_ofReal (le_max_left C₀ 0))
  by_cases htop : p₀ = ⊤ ∧ p₁ = ⊤
  · rcases htop with ⟨rfl, rfl⟩; simpa only [ENNReal.interpSchattenExp_top_top] using
      steinHirschman_eps_top_top hθ hd (le_max_right C₀ 0) hC_bdd hε
  · exact steinHirschman_eps_finite hp₀ hp₁
      (by simp only [lt_top_iff_ne_top, ← not_and_or]; exact htop) hθ hd (le_max_right C₀ 0)
      hC_bdd hε

/-- **Logarithmic Stein–Hirschman complex interpolation inequality** on arbitrary complex Hilbert
spaces: if `F` is continuous on `verticalClosedStrip 0 1`, holomorphic on `verticalStrip 0 1`,
uniformly bounded in the interpolating Schatten gauge, and `F θ ≠ 0` (`θ ∈ (0, 1)`), then both
boundary log-Schatten densities are integrable and `log ‖F θ‖_{pθ}` is bounded by their
Poisson–Hirschman convex combination. -/
theorem log_schattenENorm_le_hirschman {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : ∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C)
    (hFθ : F θ ≠ 0) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity (1 - θ) s *
        Real.log ((F (Complex.I * s)).schattenENorm p₀).toReal) ∧
      Integrable (fun s : ℝ ↦ Real.hirschmanDensity θ s *
        Real.log ((F (1 + Complex.I * s)).schattenENorm p₁).toReal) ∧
      Real.log ((F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ)).toReal ≤
        (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
            Real.log ((F (Complex.I * s)).schattenENorm p₀).toReal) +
          θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
            Real.log ((F (1 + Complex.I * s)).schattenENorm p₁).toReal) := by
  obtain ⟨C₀, hC₀⟩ := hB
  let M : ℝ := max C₀ 0
  have hM_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal M :=
    fun z hz ↦ (hC₀ z hz).trans (ENNReal.ofReal_le_ofReal (le_max_left C₀ 0))
  set pθ : ℝ≥0∞ := ENNReal.interpSchattenExp p₀ p₁ θ
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩
  obtain ⟨hF_meas0, hF_meas1, hF_bdd0, hF_bdd1⟩ := boundary_schatten_meas_bdd
    (zero_lt_one.trans_le hp₀) (zero_lt_one.trans_le hp₁) hd (le_max_right C₀ 0) hM_bdd
  obtain ⟨hFθ_ne_top, hFθ_pos⟩ := toReal_schattenENorm_pos hθ ⟨M, hM_bdd⟩ hFθ
  have h_eps_log (n : ℕ) : Real.log ((F θ).schattenENorm pθ).toReal ≤
      (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (((F (Complex.I * s)).schattenENorm p₀).toReal + 1 / ((n : ℝ) + 1))) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (((F (1 + Complex.I * s)).schattenENorm p₁).toReal + 1 / ((n : ℝ) + 1))) := by
    have heps := steinHirschman_eps hp₀ hp₁ hθ hd ⟨M, hM_bdd⟩
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    rw [← ENNReal.ofReal_toReal hFθ_ne_top,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at heps
    exact (Real.log_le_log hFθ_pos heps).trans_eq (Real.log_exp _)
  have hJ0 (n : ℕ) := integral_hirschmanDensity_mul_sub_log_of_meas (ε := 1 / ((n : ℝ) + 1))
    h1θ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    hF_meas0 (fun _ ↦ ENNReal.toReal_nonneg) hF_bdd0
  have hJ1 (n : ℕ) := integral_hirschmanDensity_mul_sub_log_of_meas (ε := 1 / ((n : ℝ) + 1))
    hθ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    hF_meas1 (fun _ ↦ ENNReal.toReal_nonneg) hF_bdd1
  have h_sum_diff (n : ℕ) :
      (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s * (Real.log (M + 1) -
          Real.log (((F (Complex.I * s)).schattenENorm p₀).toReal + 1 / ((n : ℝ) + 1)))) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s * (Real.log (M + 1) -
          Real.log (((F (1 + Complex.I * s)).schattenENorm p₁).toReal + 1 / ((n : ℝ) + 1)))) ≤
        Real.log (M + 1) - Real.log ((F θ).schattenENorm pθ).toReal := by
    rw [(hJ0 n).2, (hJ1 n).2]; linarith [h_eps_log n]
  obtain ⟨hInt0, hLim0⟩ := log_measurable_integrable_and_limit
    (C := (Real.log (M + 1) - Real.log ((F θ).schattenENorm pθ).toReal) / (1 - θ))
    h1θ hF_meas0 (fun _ ↦ ENNReal.toReal_nonneg) hF_bdd0 fun n ↦ by
      rw [le_div_iff₀ h1θ.1, mul_comm]; linarith [h_sum_diff n, mul_nonneg hθ.1.le (hJ1 n).1]
  obtain ⟨hInt1, hLim1⟩ := log_measurable_integrable_and_limit
    (C := (Real.log (M + 1) - Real.log ((F θ).schattenENorm pθ).toReal) / θ)
    hθ hF_meas1 (fun _ ↦ ENNReal.toReal_nonneg) hF_bdd1 fun n ↦ by
      rw [le_div_iff₀ hθ.1, mul_comm]; linarith [h_sum_diff n, mul_nonneg h1θ.1.le (hJ0 n).1]
  exact ⟨hInt0, hInt1, ge_of_tendsto ((hLim0.const_mul (1 - θ)).add (hLim1.const_mul θ))
    (Eventually.of_forall h_eps_log)⟩

/-- **Stein–Hirschman complex interpolation theorem** for Schatten operators on arbitrary complex
Hilbert spaces: for `1 ≤ p₀, p₁ ≤ ∞` and `θ ∈ (0, 1)`, any strip-holomorphic bounded-Schatten
family satisfies the Hirschman log-convexity norm inequality unconditionally (including when
`F θ = 0`). -/
theorem steinHirschman_interpolation {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : ∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C) :
    (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≤ ENNReal.ofReal (Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log ((F (Complex.I * s)).schattenENorm p₀).toReal) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log ((F (1 + Complex.I * s)).schattenENorm p₁).toReal))) := by
  by_cases hFθ : F θ = 0
  · rw [hFθ, schattenENorm_zero (zero_lt_one.trans_le
      (ENNReal.one_le_interpSchattenExp hp₀ hp₁ ⟨hθ.1.le, hθ.2.le⟩))]; exact bot_le
  · obtain ⟨hne, hpos⟩ := toReal_schattenENorm_pos hθ hB hFθ
    obtain ⟨_, _, hlog⟩ := log_schattenENorm_le_hirschman hp₀ hp₁ hθ hd hB hFθ
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal ((Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hlog))

/-- Constant-boundary three-lines Schatten interpolation corollary: if the boundary Schatten norms
are uniformly bounded by `M₀` on `Re z = 0` and `M₁` on `Re z = 1`, then
`‖F θ‖_{pθ} ≤ M₀^(1 - θ) * M₁^θ`. -/
theorem steinHirschman_rpow_le {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {F : ℂ → H₁ →L[ℂ] H₂}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : ∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      (F z).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C)
    {M₀ M₁ : ℝ} (hM₀_nonneg : 0 ≤ M₀) (hM₁_nonneg : 0 ≤ M₁)
    (hM₀ : ∀ s : ℝ, (F (Complex.I * s)).schattenENorm p₀ ≤ ENNReal.ofReal M₀)
    (hM₁ : ∀ s : ℝ, (F (1 + Complex.I * s)).schattenENorm p₁ ≤ ENNReal.ofReal M₁) :
    (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩
  have h_meas0 : Measurable fun s : ℝ ↦ ((F (Complex.I * s)).schattenENorm p₀).toReal := by
    simpa using
      measurable_schattenENorm_verticalLine hd (zero_lt_one.trans_le hp₀) ⟨le_rfl, zero_le_one⟩
  have h_meas1 : Measurable fun s : ℝ ↦ ((F (1 + Complex.I * s)).schattenENorm p₁).toReal := by
    simpa using
      measurable_schattenENorm_verticalLine hd (zero_lt_one.trans_le hp₁) ⟨zero_le_one, le_rfl⟩
  have h_eps (ε : ℝ) (hε : 0 < ε) :
      (F θ).schattenENorm (ENNReal.interpSchattenExp p₀ p₁ θ) ≤
        ENNReal.ofReal ((M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ) := by
    have hI0 := integral_hirschmanDensity_mul_log_add_eps_le h1θ hε h_meas0
      (fun _ ↦ ENNReal.toReal_nonneg) fun s ↦ ENNReal.toReal_le_of_le_ofReal hM₀_nonneg (hM₀ s)
    have hI1 := integral_hirschmanDensity_mul_log_add_eps_le hθ hε h_meas1
      (fun _ ↦ ENNReal.toReal_nonneg) fun s ↦ ENNReal.toReal_le_of_le_ofReal hM₁_nonneg (hM₁ s)
    refine (steinHirschman_eps hp₀ hp₁ hθ hd hB hε).trans (ENNReal.ofReal_le_ofReal
      ((Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hI0 h1θ.1.le)
        (mul_le_mul_of_nonneg_left hI1 hθ.1.le))).trans_eq ?_))
    rw [Real.exp_add, mul_comm (1 - θ), mul_comm θ,
      ← Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos hM₀_nonneg hε),
      ← Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos hM₁_nonneg hε)]
  have hcont : Continuous fun ε : ℝ ↦ (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ :=
    ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr h1θ.1.le).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hθ.1.le)
  exact ge_of_tendsto (by
    simpa [Function.comp_def] using
      ((ENNReal.continuous_ofReal.comp hcont).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h_eps))

end SteinHirschmanMain

end ContinuousLinearMap

/-! ### Matrix Stein–Hirschman Complex Interpolation -/

namespace Matrix

section SteinHirschman

private def l2OpEquiv (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    Matrix m n ℂ ≃ₗᵢ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) where
  toLinearEquiv :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap
  norm_map' A := (Matrix.l2_opNorm_def A).symm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma diffContOnCl_toEuclideanCLM {A : ℂ → Matrix m n ℂ}
    (hd : DiffContOnCl ℂ A (Complex.HadamardThreeLines.verticalStrip 0 1)) :
    DiffContOnCl ℂ (fun z ↦ (l2OpEquiv m n).toLinearIsometry.toContinuousLinearMap (A z))
      (Complex.HadamardThreeLines.verticalStrip 0 1) :=
  let Φ := (l2OpEquiv m n).toLinearIsometry.toContinuousLinearMap
  ⟨fun z hz ↦ Φ.differentiableAt.comp_differentiableWithinAt z (hd.differentiableOn z hz),
    Φ.continuous.comp_continuousOn hd.continuousOn⟩

private lemma schattenNormTop_bdd_of_l2_opNorm_bdd {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {A : ℂ → Matrix m n ℂ}
    (hB : BddAbove ((norm ∘ A) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1)) :
    ∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ((l2OpEquiv m n).toLinearIsometry.toContinuousLinearMap (A z)).schattenENorm
        (ENNReal.interpSchattenExp p₀ p₁ z.re) ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀⟩ := hB
  let K : ℝ := max (Fintype.card n : ℝ) 1
  have hK : 1 ≤ K := le_max_right _ 1
  have hnorm (z : ℂ) (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
      ‖A z‖ ≤ max C₀ 0 := (hC₀ ⟨z, hz, rfl⟩).trans (le_max_left C₀ 0)
  refine ⟨K * max C₀ 0, fun z hz ↦ ?_⟩
  have hp_ge1 : 1 ≤ ENNReal.interpSchattenExp p₀ p₁ z.re :=
    ENNReal.one_le_interpSchattenExp hp₀ hp₁ hz
  change (LinearMap.toContinuousLinearMap (A z).toEuclideanLin).schattenENorm _ ≤ _
  rw [← schattenNormTop_eq_toContinuousLinearMap (zero_lt_one.trans_le hp_ge1)]
  by_cases htop : ENNReal.interpSchattenExp p₀ p₁ z.re = ⊤
  · rw [htop, schattenNormTop_top, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal
      ((hnorm z hz).trans (le_mul_of_one_le_left (le_max_right _ 0) hK))
  · rw [schattenNormTop_of_ne_top htop]
    have hp_r1 : 1 ≤ (ENNReal.interpSchattenExp p₀ p₁ z.re).toReal := by
      simpa using ENNReal.toReal_mono htop hp_ge1
    have hp_rp : 0 < (ENNReal.interpSchattenExp p₀ p₁ z.re).toReal := zero_lt_one.trans_le hp_r1
    have hcard :
        (Fintype.card n : ℝ) ^ (1 / (ENNReal.interpSchattenExp p₀ p₁ z.re).toReal) ≤ K := by
      rcases Nat.eq_zero_or_pos (Fintype.card n) with hn0 | hn_pos
      · rw [hn0, Nat.cast_zero, Real.zero_rpow (one_div_pos.mpr hp_rp).ne']
        exact zero_le_one.trans hK
      · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos)
          (div_le_one_of_le₀ hp_r1 hp_rp.le)).trans ((Real.rpow_one _).le.trans (le_max_left _ 1))
    exact ENNReal.ofReal_le_ofReal ((Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp_rp
      (A z)).trans (mul_le_mul hcard (hnorm z hz) (norm_nonneg _) (zero_le_one.trans hK)))

private lemma schattenENorm_toEuclideanCLM_eq {p : ℝ≥0∞} (hp : 0 < p) (M : Matrix m n ℂ) :
    ((l2OpEquiv m n).toLinearIsometry.toContinuousLinearMap M).schattenENorm p =
      schattenNormTop p M :=
  (schattenNormTop_eq_toContinuousLinearMap hp M).symm

/-- **Logarithmic Stein–Hirschman complex interpolation inequality** for matrix-valued families:
if `A : ℂ → Matrix m n ℂ` is continuous on `verticalClosedStrip 0 1`, holomorphic on
`verticalStrip 0 1`, uniformly bounded in `‖A z‖`, and `A θ ≠ 0` (`θ ∈ (0, 1)`), then the
boundary log-Schatten densities are integrable and `log (schattenNormTop pθ (A θ)).toReal` is
bounded by their Poisson–Hirschman convex combination. -/
theorem log_schattenNorm_le_hirschman {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {A : ℂ → Matrix m n ℂ}
    (hd : DiffContOnCl ℂ A (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ A) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hAθ : A θ ≠ 0) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity (1 - θ) s *
        Real.log (schattenNormTop p₀ (A (Complex.I * s))).toReal) ∧
      Integrable (fun s : ℝ ↦ Real.hirschmanDensity θ s *
        Real.log (schattenNormTop p₁ (A (1 + Complex.I * s))).toReal) ∧
      Real.log (schattenNormTop (ENNReal.interpSchattenExp p₀ p₁ θ) (A θ)).toReal ≤
        (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
            Real.log (schattenNormTop p₀ (A (Complex.I * s))).toReal) +
          θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
            Real.log (schattenNormTop p₁ (A (1 + Complex.I * s))).toReal) := by
  simpa only [schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le hp₀),
    schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le hp₁),
    schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le
      (ENNReal.one_le_interpSchattenExp hp₀ hp₁ ⟨hθ.1.le, hθ.2.le⟩))] using
    ContinuousLinearMap.log_schattenENorm_le_hirschman hp₀ hp₁ hθ
      (diffContOnCl_toEuclideanCLM hd) (schattenNormTop_bdd_of_l2_opNorm_bdd hp₀ hp₁ hB)
      fun h ↦ hAθ ((l2OpEquiv m n).map_eq_zero_iff.mp h)

/-- **Stein–Hirschman complex interpolation theorem** for complex matrices `Matrix m n ℂ`
(unconditional on `A θ = 0`, covering all `1 ≤ p₀, p₁ ≤ ∞`). -/
theorem steinHirschman_interpolation {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {A : ℂ → Matrix m n ℂ}
    (hd : DiffContOnCl ℂ A (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ A) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1)) :
    schattenNormTop (ENNReal.interpSchattenExp p₀ p₁ θ) (A θ) ≤ ENNReal.ofReal (Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (schattenNormTop p₀ (A (Complex.I * s))).toReal) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (schattenNormTop p₁ (A (1 + Complex.I * s))).toReal))) := by
  simpa only [schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le hp₀),
    schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le hp₁),
    schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le
      (ENNReal.one_le_interpSchattenExp hp₀ hp₁ ⟨hθ.1.le, hθ.2.le⟩))] using
    ContinuousLinearMap.steinHirschman_interpolation hp₀ hp₁ hθ
      (diffContOnCl_toEuclideanCLM hd) (schattenNormTop_bdd_of_l2_opNorm_bdd hp₀ hp₁ hB)

/-- Constant-boundary three-lines Schatten interpolation corollary for matrices `Matrix m n ℂ`. -/
theorem steinHirschman_rpow_le {p₀ p₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {A : ℂ → Matrix m n ℂ}
    (hd : DiffContOnCl ℂ A (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ A) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {M₀ M₁ : ℝ} (hM₀_nonneg : 0 ≤ M₀) (hM₁_nonneg : 0 ≤ M₁)
    (hM₀ : ∀ s : ℝ, schattenNormTop p₀ (A (Complex.I * s)) ≤ ENNReal.ofReal M₀)
    (hM₁ : ∀ s : ℝ, schattenNormTop p₁ (A (1 + Complex.I * s)) ≤ ENNReal.ofReal M₁) :
    schattenNormTop (ENNReal.interpSchattenExp p₀ p₁ θ) (A θ) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  simpa only [schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le
    (ENNReal.one_le_interpSchattenExp hp₀ hp₁ ⟨hθ.1.le, hθ.2.le⟩))] using
    ContinuousLinearMap.steinHirschman_rpow_le hp₀ hp₁ hθ (diffContOnCl_toEuclideanCLM hd)
      (schattenNormTop_bdd_of_l2_opNorm_bdd hp₀ hp₁ hB) hM₀_nonneg hM₁_nonneg
      (fun s ↦ (schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le hp₀)
        (A (Complex.I * s))).symm ▸ hM₀ s)
      (fun s ↦ (schattenENorm_toEuclideanCLM_eq (zero_lt_one.trans_le hp₁)
        (A (1 + Complex.I * s))).symm ▸ hM₁ s)

/-! ### Non-degenerate `Fin 2` Sharpness Witnesses -/

/-- Non-degenerate `2 × 2` matrix family saturating the Stein–Hirschman interpolation inequality
between `p₀ = 2` and `p₁ = ∞` at `θ = 1 / 2` (`pθ = 4`), with distinct singular values `2 ≠ 1`
and `1 < 17^(1/4)`. -/
theorem exists_steinHirschman_eq_fin_two :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DiffContOnCl ℂ A (Complex.HadamardThreeLines.verticalStrip 0 1) ∧
      BddAbove ((norm ∘ A) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) ∧
      A (1 / 2 : ℂ) ≠ 0 ∧ A (1 / 2 : ℂ) 0 0 ≠ A (1 / 2 : ℂ) 1 1 ∧
      schattenNormTop (ENNReal.interpSchattenExp 2 ⊤ (1 / 2)) (A (1 / 2 : ℂ)) =
        ENNReal.ofReal (Real.exp
          ((1 - 1 / 2 : ℝ) * (∫ s : ℝ, Real.hirschmanDensity (1 - 1 / 2) s *
              Real.log (schattenNormTop 2 (A (Complex.I * s))).toReal) +
            (1 / 2 : ℝ) * (∫ s : ℝ, Real.hirschmanDensity (1 / 2) s *
              Real.log (schattenNormTop ⊤ (A (1 + Complex.I * s))).toReal))) ∧
      schattenNormTop (ENNReal.interpSchattenExp 2 ⊤ (1 / 2)) (A (1 / 2 : ℂ)) =
        ENNReal.ofReal ((17 : ℝ) ^ (1 / 4 : ℝ)) ∧ (1 : ℝ) < (17 : ℝ) ^ (1 / 4 : ℝ) := by
  let A : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z ↦ Matrix.diagonal ![Complex.exp ((1 - z) * (Real.log 4 : ℂ)), (1 : ℂ)]
  have h_exp_norm (z : ℂ) :
      ‖Complex.exp ((1 - z) * (Real.log 4 : ℂ))‖ = Real.exp ((1 - z.re) * Real.log 4) := by
    rw [Complex.norm_exp, mul_re, sub_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have h_log4 : (1 - (1 / 2 : ℂ).re) * Real.log 4 = Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; simp; ring
  have hA_diff : Differentiable ℂ A := by
    rw [show A = fun z ↦ Complex.exp ((1 - z) * (Real.log 4 : ℂ)) •
        Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 1 (1 : ℂ) by
      ext z i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal, Matrix.single]]
    fun_prop
  have hB : BddAbove ((norm ∘ A) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨4, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    dsimp only [Function.comp_apply, A]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change ‖Complex.exp ((1 - z) * (Real.log 4 : ℂ))‖ ≤ 4
      rw [h_exp_norm]; nth_rw 2 [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      exact Real.exp_le_exp.mpr (by nlinarith [hz.1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
    · simp
  have hA_ne : A (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by simpa [A] using congr_fun (congr_fun h0 1) 1
  have hA_diag_ne : A (1 / 2 : ℂ) 0 0 ≠ A (1 / 2 : ℂ) 1 1 := fun heq ↦ by
    have hnorm := congrArg norm heq
    simp only [A, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_one, h_exp_norm, h_log4, Real.exp_log two_pos] at hnorm
    norm_num at hnorm
  have hp_exp : ENNReal.interpSchattenExp 2 ⊤ (1 / 2) = 4 := by
    rw [ENNReal.interpSchattenExp_def, ENNReal.inv_top, mul_zero, add_zero,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h_line0 (s : ℝ) :
      schattenNormTop 2 (A (Complex.I * s)) = ENNReal.ofReal ((17 : ℝ) ^ (1 / 2 : ℝ)) := by
    have h0 : ‖Complex.exp ((1 - Complex.I * s) * (Real.log 4 : ℂ))‖ = 4 := by
      rw [h_exp_norm]; simp [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    dsimp only [A]
    rw [schattenNormTop_of_ne_top (by simp), ENNReal.toReal_ofNat, Matrix.schattenNorm_diagonal 2]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_one, Real.one_rpow]; rw [h0]; norm_num
  have h_line1 (s : ℝ) : schattenNormTop ⊤ (A (1 + Complex.I * s)) = 1 := by
    rw [schattenNormTop_top, eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_inj,
      ← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]
    refine le_antisymm ?_ ?_
    · dsimp only [A]; rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      · change ‖Complex.exp ((1 - (1 + Complex.I * s)) * (Real.log 4 : ℂ))‖ ≤ 1
        rw [h_exp_norm]; simp
      · simp
    · simpa [A, Matrix.l2_opNorm_diagonal] using
        norm_le_pi_norm ![Complex.exp ((1 - (1 + Complex.I * s)) * (Real.log 4 : ℂ)), (1 : ℂ)] 1
  have h_val : schattenNormTop (ENNReal.interpSchattenExp 2 ⊤ (1 / 2)) (A (1 / 2 : ℂ)) =
      ENNReal.ofReal ((17 : ℝ) ^ (1 / 4 : ℝ)) := by
    have h0 : ‖Complex.exp ((1 - (1 / 2 : ℂ)) * (Real.log 4 : ℂ))‖ = 2 := by
      rw [h_exp_norm, h_log4, Real.exp_log two_pos]
    dsimp only [A]
    rw [hp_exp, schattenNormTop_of_ne_top (by simp), ENNReal.toReal_ofNat,
      Matrix.schattenNorm_diagonal 4]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_one, Real.one_rpow]; rw [h0]; norm_num
  have h_rhs : ENNReal.ofReal (Real.exp
      ((1 - 1 / 2 : ℝ) * (∫ s : ℝ, Real.hirschmanDensity (1 - 1 / 2) s *
          Real.log (schattenNormTop 2 (A (Complex.I * s))).toReal) +
        (1 / 2 : ℝ) * (∫ s : ℝ, Real.hirschmanDensity (1 / 2) s *
          Real.log (schattenNormTop ⊤ (A (1 + Complex.I * s))).toReal))) =
      ENNReal.ofReal ((17 : ℝ) ^ (1 / 4 : ℝ)) := by
    have h_int0 : ∫ s : ℝ, Real.hirschmanDensity (1 - 1 / 2) s *
        Real.log (schattenNormTop 2 (A (Complex.I * s))).toReal =
        Real.log ((17 : ℝ) ^ (1 / 2 : ℝ)) := by
      simp_rw [h_line0, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 17) _),
        integral_mul_const]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.integral_hirschmanDensity (by norm_num),
        one_mul]
    rw [h_int0, show ∫ s : ℝ, Real.hirschmanDensity (1 / 2) s *
          Real.log (schattenNormTop ⊤ (A (1 + Complex.I * s))).toReal = 0 by simp [h_line1],
      mul_zero, add_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_comm,
      ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  exact ⟨A, hA_diff.diffContOnCl, hB, hA_ne, hA_diag_ne, h_val.trans h_rhs.symm, h_val,
    Real.one_lt_rpow (by norm_num) (by norm_num)⟩

end SteinHirschman

end Matrix

namespace ContinuousLinearMap

/-- Non-degenerate Hilbert-space operator family on `EuclideanSpace ℂ (Fin 2)` saturating the
Stein–Hirschman interpolation inequality between `p₀ = 2` and `p₁ = ∞` at `θ = 1 / 2`
(`pθ = 4`), with `1 < 17^(1/4)`. -/
theorem exists_steinHirschman_eq_fin_two :
    ∃ F : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) ∧
      (∃ C : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
        (F z).schattenENorm (ENNReal.interpSchattenExp 2 ⊤ z.re) ≤ ENNReal.ofReal C) ∧
      F (1 / 2 : ℂ) ≠ 0 ∧
      (F (1 / 2 : ℂ)).schattenENorm (ENNReal.interpSchattenExp 2 ⊤ (1 / 2)) =
        ENNReal.ofReal (Real.exp
          ((1 - 1 / 2 : ℝ) * (∫ s : ℝ, Real.hirschmanDensity (1 - 1 / 2) s *
              Real.log (((F (Complex.I * s)).schattenENorm 2).toReal)) +
            (1 / 2 : ℝ) * (∫ s : ℝ, Real.hirschmanDensity (1 / 2) s *
              Real.log (((F (1 + Complex.I * s)).schattenENorm ⊤).toReal)))) ∧
      (F (1 / 2 : ℂ)).schattenENorm (ENNReal.interpSchattenExp 2 ⊤ (1 / 2)) =
        ENNReal.ofReal ((17 : ℝ) ^ (1 / 4 : ℝ)) ∧ (1 : ℝ) < (17 : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨A, hd, hB, hA0, _, h_eq, h_val, h_gt⟩ := Matrix.exists_steinHirschman_eq_fin_two
  have hpθ_pos : 0 < ENNReal.interpSchattenExp 2 ⊤ (1 / 2) :=
    zero_lt_one.trans_le (ENNReal.one_le_interpSchattenExp (by norm_num) le_top (by norm_num))
  refine ⟨fun z ↦ LinearMap.toContinuousLinearMap (A z).toEuclideanLin,
    Matrix.diffContOnCl_toEuclideanCLM hd,
    Matrix.schattenNormTop_bdd_of_l2_opNorm_bdd (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_top hB,
    fun h ↦ hA0 (Matrix.toEuclideanLin.map_eq_zero_iff.mp
      (LinearMap.toContinuousLinearMap.map_eq_zero_iff.mp h)), ?_, ?_, h_gt⟩
  · simpa only [← Matrix.schattenNormTop_eq_toContinuousLinearMap two_pos,
      ← Matrix.schattenNormTop_eq_toContinuousLinearMap (by simp : (0 : ℝ≥0∞) < ⊤),
      ← Matrix.schattenNormTop_eq_toContinuousLinearMap hpθ_pos] using h_eq
  · simpa only [← Matrix.schattenNormTop_eq_toContinuousLinearMap hpθ_pos] using h_val

end ContinuousLinearMap
