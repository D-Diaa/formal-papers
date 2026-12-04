module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeGreenComparison.GoeCoordCumulants
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeGreenComparison.GoeInterpBridge

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# GOE Edge Green Function Interpolation Derivative and Comparison Engine

Under standard Lean axioms, main real-symmetric (`β = 1`) Wigner--GOE comparison theorem for
smoothed spectral-edge
indicator test functions:

1. **Real-symmetric interpolation derivative**: `hasDerivAt_integral_edgeProductTest_interp_goe`,
   differentiating `θ ↦ E[edgeProductTest k (smoothedEdgeCount (interpRealWignerGoe A θ))]` into
   diagonal and strictly upper-triangular `Matrix.symmElementary` directional derivatives.
2. **Main GOE edge comparison theorem**: `goeEdgeComparisonConst`, `goeEdgeComparisonConst_def`,
   `goeEdgeComparisonConst_nonneg`, and `abs_integral_edgeProductTest_sub_le_goe`, summing the
   single-coordinate `L = 4` off-diagonal (with `GreenUpgrade` at `κ_3`) and `L = 2` diagonal
   cumulant bounds from `GoeCoordCumulants` and applying the mean value theorem on `[0, π / 2]`.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_edgeProductTest_interp_goe`.
* `ProbabilityTheory.goeEdgeComparisonConst`, `ProbabilityTheory.goeEdgeComparisonConst_def`,
  `ProbabilityTheory.goeEdgeComparisonConst_nonneg`.
* `ProbabilityTheory.abs_integral_edgeProductTest_sub_le_goe`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexGGD (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

section GoeEdgeComparisonMain

private lemma integrable_abs_of_map_gaussianReal_ggd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) {v : ℝ≥0}
    (hlaw : P.map X = ProbabilityTheory.gaussianReal 0 v) :
    Integrable (fun ω ↦ |X ω|) P := by
  have h1 : Integrable id (ProbabilityTheory.gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [← hlaw] at h1
  exact ((integrable_map_measure h1.aestronglyMeasurable hXm.aemeasurable).mp h1).norm

/-- Exact derivative of the expected edge product test functional along the trigonometric
real-symmetric (`β = 1`) Wigner--GOE interpolation path `θ ↦ cos θ • A + sin θ • G`, expanded into
diagonal and strictly upper-triangular `Matrix.symmElementary` directional derivatives. -/
theorem hasDerivAt_integral_edgeProductTest_interp_goe {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA_herm : ∀ ω, (A ω).IsHermitian) (hG_herm : ∀ ω, (G ω).IsHermitian)
    (hA_real : IsRealSymmetricEnsemble A) (hG_real : IsRealSymmetricEnsemble G)
    (hA_meas : ∀ i j, Measurable fun ω ↦ A ω i j) (hG_meas : ∀ i j, Measurable fun ω ↦ G ω i j)
    (hA_int : ∀ i j, Integrable (fun ω ↦ ‖A ω i j‖) P)
    (hG_int : ∀ i j, Integrable (fun ω ↦ ‖G ω i j‖) P)
    (E₁ E₂ : Fin k → ℝ) {η : ℝ} (hη : 0 < η) (θ : ℝ) :
    let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
      edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
    let M : ℝ → Ω → Matrix (Fin N) (Fin N) ℂ :=
      fun u ω ↦ Real.cos u • A ω + Real.sin u • G ω
    let M' : ℝ → Ω → Matrix (Fin N) (Fin N) ℂ :=
      fun u ω ↦ (-Real.sin u) • A ω + Real.cos u • G ω
    HasDerivAt (fun u : ℝ ↦ ∫ ω, H (M u ω) ∂P)
      ((∑ a : Fin N, ∫ ω, (M' θ ω a a).re *
          deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a a)) 0 ∂P) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          ∫ ω, (M' θ ω p.1 p.2).re *
            deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary p.1 p.2)) 0 ∂P) θ := by
  intro H M M'
  have hM_herm (u : ℝ) (ω : Ω) : (M u ω).IsHermitian :=
    ((hA_herm ω).smul (by simp [IsSelfAdjoint])).add ((hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM'_herm (u : ℝ) (ω : Ω) : (M' u ω).IsHermitian :=
    ((hA_herm ω).smul (by simp [IsSelfAdjoint])).add ((hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM'_im (u : ℝ) (ω : Ω) (i l : Fin N) : (M' u ω i l).im = 0 := by
    have hA := (isRealSymmetricEnsemble_def A).mp hA_real ω i l
    have hG := (isRealSymmetricEnsemble_def G).mp hG_real ω i l
    simp [M', Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hA, hG]
  have hM_meas (u : ℝ) : Measurable (M u) := by
    change Measurable fun ω (i l : Fin N) ↦ (Real.cos u • A ω + Real.sin u • G ω) i l
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun l ↦ ?_
    have heq : (fun ω ↦ (Real.cos u • A ω + Real.sin u • G ω) i l) =
        fun ω ↦ Real.cos u • A ω i l + Real.sin u • G ω i l := funext fun ω ↦ by simp
    rw [heq]
    exact ((measurable_const (a := Real.cos u)).smul (hA_meas i l)).add
      ((measurable_const (a := Real.sin u)).smul (hG_meas i l))
  have hM'_meas (u : ℝ) (i l : Fin N) : Measurable (fun ω ↦ M' u ω i l) := by
    have heq : (fun ω ↦ M' u ω i l) =
        fun ω ↦ (-Real.sin u) • A ω i l + Real.cos u • G ω i l := funext fun ω ↦ by simp [M']
    rw [heq]
    exact ((measurable_const (a := -Real.sin u)).smul (hA_meas i l)).add
      ((measurable_const (a := Real.cos u)).smul (hG_meas i l))
  have hM'_norm_int (u : ℝ) (i l : Fin N) : Integrable (fun ω ↦ ‖M' u ω i l‖) P := by
    refine ((hA_int i l).add (hG_int i l)).mono' (hM'_meas u i l).norm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 : M' u ω i l = (-Real.sin u) • A ω i l + Real.cos u • G ω i l := by simp [M']
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one u)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one u)
  let F' : ℝ → Ω → ℝ := fun u ω ↦
    ∑ r : Fin k, edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M u ω) (E₁ q) (E₂ q) η) *
      ((-1 / Real.pi) *
        (((M u ω - ((E₂ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * M' u ω).trace -
         ((M u ω - ((E₁ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * M' u ω).trace).im)
  have hderiv_pt (ω : Ω) (u : ℝ) : HasDerivAt (fun s : ℝ ↦ H (M s ω)) (F' u ω) u := by
    have heq : (fun s : ℝ ↦ H (M s ω)) =
        fun s ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (M s ω) (E₁ r) (E₂ r) η) :=
      funext fun s ↦ by dsimp only [H]; rw [hermPart_eq_self (hM_herm s ω)]
    rw [heq]
    have hcoord (r : Fin k) : HasDerivAt
        (fun s : ℝ ↦ smoothedEdgeCount (M s ω) (E₁ r) (E₂ r) η)
        ((-1 / Real.pi) *
          (((M u ω - ((E₂ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * M' u ω).trace -
           ((M u ω - ((E₁ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * M' u ω).trace).im) u :=
      hasDerivAt_smoothedEdgeCount_interp (hA_herm ω) (hG_herm ω) (E₁ r) (E₂ r) hη u
    have hdiff : DifferentiableAt ℝ
        (fun s : ℝ ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (M s ω) (E₁ r) (E₂ r) η)) u :=
      ((contDiff_edgeProductTest k).differentiable (by simp) _).comp u
        (differentiableAt_pi.mpr fun r ↦ (hcoord r).differentiableAt)
    have hd_eq : deriv
        (fun s : ℝ ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (M s ω) (E₁ r) (E₂ r) η)) u =
        F' u ω := by
      rw [deriv_edgeProductTest_comp fun r ↦ (hcoord r).differentiableAt]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [(hcoord r).deriv]
    rw [← hd_eq]; exact hdiff.hasDerivAt
  have hderiv_elem (u : ℝ) (ω : Ω) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) :
      deriv (fun t : ℝ ↦ H (M u ω + t • B)) 0 =
        ∑ r : Fin k, edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (M u ω) (E₁ q) (E₂ q) η) *
          ((-1 / Real.pi) *
            (((M u ω - ((E₂ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B).trace -
             ((M u ω - ((E₁ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B).trace).im) := by
    have heq : (fun t : ℝ ↦ H (M u ω + t • B)) = fun t ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (M u ω + t • B) (E₁ q) (E₂ q) η) := funext fun t ↦ by
      dsimp only [H]; rw [hermPart_eq_self ((hM_herm u ω).add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq]
    have hd_all : ∀ q, DifferentiableAt ℝ
        (fun t : ℝ ↦ smoothedEdgeCount (M u ω + t • B) (E₁ q) (E₂ q) η) 0 := fun q ↦
      (contDiff_smoothedEdgeCount_add_smul (hM_herm u ω) hB (E₁ q) (E₂ q) hη).differentiable
        (by simp) 0
    rw [deriv_edgeProductTest_comp hd_all]
    simp only [zero_smul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← iteratedDeriv_one,
      iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (hM_herm u ω) hB (E₁ r) (E₂ r) hη le_rfl 0]
    simp only [zero_smul, add_zero, pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      mul_one]
  have hF'_expand (u : ℝ) (ω : Ω) :
      F' u ω = (∑ a : Fin N, (M' u ω a a).re *
          deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary a a)) 0) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (M' u ω p.1 p.2).re *
            deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary p.1 p.2)) 0 := by
    let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
      ∑ r : Fin k,
        (edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M u ω) (E₁ q) (E₂ q) η) *
          (-1 / Real.pi)) •
        (Complex.imLm.comp (((Matrix.traceLinearMap (Fin N) ℝ ℂ).comp
          (LinearMap.mulLeft ℝ ((M u ω - ((E₂ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹))) -
          ((Matrix.traceLinearMap (Fin N) ℝ ℂ).comp
          (LinearMap.mulLeft ℝ ((M u ω - ((E₁ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹)))))
    have hL_apply (B : Matrix (Fin N) (Fin N) ℂ) :
        L B = ∑ r : Fin k, edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (M u ω) (E₁ q) (E₂ q) η) *
          ((-1 / Real.pi) *
            (((M u ω - ((E₂ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B).trace -
             ((M u ω - ((E₁ r : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ * B).trace).im) := by
      simp only [L, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.sub_apply, Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply,
        Complex.imLm_coe, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h1 : F' u ω = L (M' u ω) := (hL_apply (M' u ω)).symm
    rw [h1]
    conv_lhs => rw [realSymmetric_eq_sum_symmElementary (hM'_herm u ω) (hM'_im u ω)]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hL_apply, hderiv_elem u ω (Matrix.isHermitian_symmElementary a a)]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hL_apply, hderiv_elem u ω (Matrix.isHermitian_symmElementary p.1 p.2)]
  set Bbound : ℝ := 2 * edgeFdbConst k 1 le_rfl * 32 * η⁻¹
  have hBbound_nn : 0 ≤ Bbound := by have := edgeFdbConst_nonneg k 1 le_rfl; positivity
  have hderiv_elem_bd (u : ℝ) (ω : Ω) (a j : Fin N) :
      |deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary a j)) 0| ≤ Bbound := by
    have hS := Matrix.isHermitian_symmElementary a j
    have heq : (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary a j)) = fun t ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (M u ω + t • Matrix.symmElementary a j) (E₁ q) (E₂ q) η) :=
      funext fun t ↦ by
        dsimp only [H]
        rw [hermPart_eq_self ((hM_herm u ω).add (hS.smul (by simp [IsSelfAdjoint])))]
    rw [heq, ← iteratedDeriv_one]
    simpa [Bbound] using (abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη (Or.inl rfl)
      (hM_herm u ω) (m := 1) le_rfl (by omega) 0).2
  have hderiv_elem_meas (u : ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) :
      Measurable (fun ω ↦ deriv (fun t : ℝ ↦ H (M u ω + t • B)) 0) := by
    have heq : (fun ω ↦ deriv (fun t : ℝ ↦ H (M u ω + t • B)) 0) = fun ω ↦
        iteratedDeriv 1 (fun t : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (hermPart (M u ω) + t • B) (E₁ q) (E₂ q) η)) 0 :=
      funext fun ω ↦ by
        rw [iteratedDeriv_one]; congr 1; funext t; dsimp only [H]
        rw [hermPart_eq_self (hM_herm u ω),
          hermPart_eq_self ((hM_herm u ω).add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq]
    exact (continuous_iteratedDeriv_comp_pi
      (fun y q ↦ contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart y) hB (E₁ q) (E₂ q) hη)
      (fun q i ↦ continuous_iteratedDeriv_smoothedEdgeCount_hermPart hB (E₁ q) (E₂ q) hη i)
      1 (edgeProductTest k) (contDiff_edgeProductTest k)).measurable.comp (hM_meas u)
  let bound : Ω → ℝ := fun ω ↦
    Bbound * (∑ a : Fin N, (‖A ω a a‖ + ‖G ω a a‖) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (‖A ω p.1 p.2‖ + ‖G ω p.1 p.2‖))
  have hbound_int : Integrable bound P :=
    ((integrable_finsetSum _ fun a _ ↦ (hA_int a a).add (hG_int a a)).add
      (integrable_finsetSum _ fun p _ ↦ (hA_int p.1 p.2).add (hG_int p.1 p.2))).const_mul Bbound
  have hM'_le_AG (u : ℝ) (ω : Ω) (i l : Fin N) : ‖M' u ω i l‖ ≤ ‖A ω i l‖ + ‖G ω i l‖ := by
    have h1 : M' u ω i l = (-Real.sin u) • A ω i l + Real.cos u • G ω i l := by simp [M']
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one u)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one u)
  have hF'_le (u : ℝ) (ω : Ω) : ‖F' u ω‖ ≤ bound ω := by
    rw [Real.norm_eq_abs, hF'_expand u ω]
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ a : Fin N, (M' u ω a a).re *
        deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary a a)) 0| ≤
        Bbound * ∑ a : Fin N, (‖A ω a a‖ + ‖G ω a a‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_; rw [abs_mul]
      calc _ ≤ (‖A ω a a‖ + ‖G ω a a‖) * Bbound := mul_le_mul
            ((Complex.abs_re_le_norm _).trans (hM'_le_AG u ω a a))
            (hderiv_elem_bd u ω a a) (abs_nonneg _) (by positivity)
        _ = Bbound * (‖A ω a a‖ + ‖G ω a a‖) := mul_comm _ _
    have h2 : |∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (M' u ω p.1 p.2).re *
          deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary p.1 p.2)) 0| ≤
        Bbound * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (‖A ω p.1 p.2‖ + ‖G ω p.1 p.2‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_; rw [abs_mul]
      calc _ ≤ (‖A ω p.1 p.2‖ + ‖G ω p.1 p.2‖) * Bbound := mul_le_mul
            ((Complex.abs_re_le_norm _).trans (hM'_le_AG u ω p.1 p.2))
            (hderiv_elem_bd u ω p.1 p.2) (abs_nonneg _) (by positivity)
        _ = Bbound * (‖A ω p.1 p.2‖ + ‖G ω p.1 p.2‖) := mul_comm _ _
    dsimp only [bound]; linarith
  have hH_meas (u : ℝ) : Measurable (fun ω ↦ H (M u ω)) := by
    have heq : (fun ω ↦ H (M u ω)) = fun ω ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (hermPart (M u ω)) (E₁ q) (E₂ q) η) := rfl
    rw [heq]
    exact ((contDiff_edgeProductTest k).continuous.comp (continuous_pi fun q ↦
      (continuous_smoothedEdgeCount_hermitian (N := N) (E₁ q) (E₂ q) hη).comp
        (continuous_hermPart.subtype_mk isHermitian_hermPart))).measurable.comp (hM_meas u)
  have hH_int (u : ℝ) : Integrable (fun ω ↦ H (M u ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hH_meas u).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (edgeProductTest_nonneg k _)]
      exact edgeProductTest_le_one k _)
  have hF'_meas : Measurable (F' θ) := by
    rw [funext (hF'_expand θ)]
    refine (Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_re.measurable.comp (hM'_meas θ a a)).mul
        (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary a a))).add
      (Finset.measurable_sum _ fun p _ ↦
        (Complex.continuous_re.measurable.comp (hM'_meas θ p.1 p.2)).mul
          (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary p.1 p.2)))
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun u ω ↦ H (M u ω)) (F' := F') (x₀ := θ) (s := Metric.ball θ 1)
    (Metric.ball_mem_nhds θ one_pos)
    (Eventually.of_forall fun u ↦ (hH_meas u).aestronglyMeasurable) (hH_int θ)
    hF'_meas.aestronglyMeasurable (Eventually.of_forall fun ω u _ ↦ hF'_le u ω) hbound_int
    (Eventually.of_forall fun ω u _ ↦ hderiv_pt ω u)).2
  have hint_elem (a j : Fin N) : Integrable (fun ω ↦ (M' θ ω a j).re *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0) P :=
    ((hM'_norm_int θ a j).const_mul Bbound).mono'
      ((Complex.continuous_re.measurable.comp (hM'_meas θ a j)).mul
        (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary a j))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Complex.abs_re_le_norm _) (hderiv_elem_bd θ ω a j)
          (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  refine hdom.congr_deriv ?_
  have h1 : Integrable (fun ω ↦ ∑ a : Fin N, (M' θ ω a a).re *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a a)) 0) P :=
    integrable_finsetSum Finset.univ fun a _ ↦ hint_elem a a
  have h2 : Integrable (fun ω ↦ ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      (M' θ ω p.1 p.2).re *
        deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary p.1 p.2)) 0) P :=
    integrable_finsetSum _ fun p _ ↦ hint_elem p.1 p.2
  rw [funext (hF'_expand θ), integral_add h1 h2,
    integral_finsetSum Finset.univ fun a _ ↦ hint_elem a a,
    integral_finsetSum _ fun p _ ↦ hint_elem p.1 p.2]

/-- Explicit `N, η, δ_G, p_bad`-free comparison constant for
`abs_integral_edgeProductTest_sub_le_goe`. -/
def goeEdgeComparisonConst (k : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  (Real.pi / 2) *
    (momentCumulantBound μ 3 * goeEdgeOffDiagK3 k c₂ μ +
     momentCumulantBound μ 4 * goeEdgeOffDiagK4 k +
     cumulantRemConst 4 μ * goeEdgeOffDiagK5 k +
     (c₂ + 2) * goeEdgeDiagK2 k +
     cumulantRemConst 2 μ * goeEdgeDiagK3 k)

/-- Definitional unfolding of `ProbabilityTheory.goeEdgeComparisonConst`. -/
theorem goeEdgeComparisonConst_def (k : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) :
    goeEdgeComparisonConst k c₂ μ =
      (Real.pi / 2) *
        (momentCumulantBound μ 3 * goeEdgeOffDiagK3 k c₂ μ +
         momentCumulantBound μ 4 * goeEdgeOffDiagK4 k +
         cumulantRemConst 4 μ * goeEdgeOffDiagK5 k +
         (c₂ + 2) * goeEdgeDiagK2 k +
         cumulantRemConst 2 μ * goeEdgeDiagK3 k) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.goeEdgeComparisonConst`. -/
theorem goeEdgeComparisonConst_nonneg (k : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) : 0 ≤ goeEdgeComparisonConst k c₂ μ := by
  rw [goeEdgeComparisonConst_def]
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hmc3 := momentCumulantBound_nonneg (B := μ) (L := 3) (fun r _ ↦ hμ r) le_rfl
  have hmc4 := momentCumulantBound_nonneg (B := μ) (L := 4) (fun r _ ↦ hμ r) le_rfl
  have hcr4 := cumulantRemConst_nonneg 4 hμ
  have hcr2 := cumulantRemConst_nonneg 2 hμ
  have hK3 := goeEdgeOffDiagK3_nonneg k hc₂ hμ
  have hK4 := goeEdgeOffDiagK4_nonneg k; have hK5 := goeEdgeOffDiagK5_nonneg k
  have hD2 := goeEdgeDiagK2_nonneg k; have hD3 := goeEdgeDiagK3_nonneg k
  positivity

/-- **Main Real-Symmetric (`β = 1`) Edge Green Function Comparison Theorem**: for any normalized
truncated real-symmetric Wigner matrix `A` with `|(A ω i j).re| ≤ 2 * N^(-1/2 + τ) ≤ 1 / 32`, any
spectral-edge intervals `[E₁ r, E₂ r]` with `E₁ r, E₂ r ≥ 3 / 2`, any smoothing scale `0 < η ≤ 1`,
and any uniform resolvent-good probability bound `p_bad` along the trigonometric Wigner--GOE
interpolation path `θ ∈ [0, π / 2]`, the expected smoothed edge product test functional differs
from its GOE counterpart by at most
`goeEdgeComparisonConst k c₂ μ * (√N * δ_G^2 + (√N * η)⁻¹ * δ_G + δ_G + (√N)⁻¹ +`
`√N * η⁻¹^7 * p_bad)`. -/
theorem abs_integral_edgeProductTest_sub_le_goe {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ τ : ℝ} {μ : ℕ → ℝ}
    (hc₂ : 0 ≤ c₂) (hμ : ∀ r, 0 ≤ μ r)
    (hA : IsNormalizedTruncRealWigner A P c₂ τ)
    (hAmom : ∀ r (i j : Fin N), ∫ ω, |Real.sqrt N * (A ω i j).re| ^ r ∂P ≤ μ r)
    (hR_small : 32 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) ≤ 1)
    {E₁ E₂ : Fin k → ℝ} (hE₁ : ∀ r, (3 / 2 : ℝ) ≤ E₁ r) (hE₂ : ∀ r, (3 / 2 : ℝ) ≤ E₂ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4) (hp0 : 0 ≤ p_bad)
    (hbad : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (P.prod (gaussianMatrixMeasure N)).real
        {p | interpRealWignerGoe A θ p ∉ edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad) :
    |(∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (A ω) (E₁ r) (E₂ r) η) ∂P) -
      (∫ g, edgeProductTest k (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N g) (E₁ r) (E₂ r) η)
        ∂(gaussianMatrixMeasure N))| ≤
      goeEdgeComparisonConst k c₂ μ *
        (Real.sqrt N * δ_G ^ 2 + (Real.sqrt N * η)⁻¹ * δ_G + δ_G + (Real.sqrt N)⁻¹ +
          Real.sqrt N * η⁻¹ ^ 7 * p_bad) := by
  let μG : Measure (Fin N × Fin N → ℝ) := gaussianMatrixMeasure N
  let Q : Measure (Ω × (Fin N × Fin N → ℝ)) := P.prod μG
  let A' : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun p ↦ A p.1
  let G' : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun p ↦ gaussianEnsemble 1 N p.2
  let R : ℝ := 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
  let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
    edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
  let Φ : ℝ → ℝ := fun θ ↦ ∫ p, H (Real.cos θ • A' p + Real.sin θ • G' p) ∂Q
  have hdata (θ : ℝ) : IsInterpolatedRealWigner Q A' G' θ c₂ R μ :=
    hA.isInterpolatedRealWigner hN hμ hAmom θ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  have hη_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hA'_int (i j : Fin N) : Integrable (fun p ↦ ‖A' p i j‖) Q :=
    (integrable_const R).mono' ((hdata 0).hA_meas i j).norm.aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have him := (isRealSymmetricEnsemble_def A').mp (hdata 0).hA_real p i j
        have hre : A' p i j = ((A' p i j).re : ℂ) := Complex.ext rfl (by simpa using him)
        rw [hre, Complex.norm_real, Real.norm_eq_abs]
        exact (hdata 0).hA_re_bound p i j)
  have hG'_int (i j : Fin N) : Integrable (fun p ↦ ‖G' p i j‖) Q := by
    have hre_int : Integrable (fun p ↦ |(G' p i j).re|) Q := by
      by_cases hij : i = j
      · subst hij
        exact integrable_abs_of_map_gaussianReal_ggd
          (Complex.continuous_re.measurable.comp ((hdata 0).hG_meas i i))
          ((hdata 0).hG_re_law_diag i)
      · exact integrable_abs_of_map_gaussianReal_ggd
          (Complex.continuous_re.measurable.comp ((hdata 0).hG_meas i j))
          ((hdata 0).hG_re_law_off i j hij)
    refine hre_int.mono' ((hdata 0).hG_meas i j).norm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have him := (isRealSymmetricEnsemble_def G').mp (hdata 0).hG_real p i j
    have hre : G' p i j = ((G' p i j).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hre]; simp [Complex.norm_real]
  set E_err : ℝ := Real.sqrt N * δ_G ^ 2 + (Real.sqrt N * η)⁻¹ * δ_G + δ_G +
    (Real.sqrt N)⁻¹ + Real.sqrt N * η⁻¹ ^ 7 * p_bad
  set D_bound : ℝ :=
    (momentCumulantBound μ 3 * goeEdgeOffDiagK3 k c₂ μ +
     momentCumulantBound μ 4 * goeEdgeOffDiagK4 k +
     cumulantRemConst 4 μ * goeEdgeOffDiagK5 k +
     (c₂ + 2) * goeEdgeDiagK2 k +
     cumulantRemConst 2 μ * goeEdgeDiagK3 k) * E_err
  have hΦ_diff (θ : ℝ) : DifferentiableAt ℝ Φ θ :=
    (hasDerivAt_integral_edgeProductTest_interp_goe (hdata 0).hA_herm (hdata 0).hG_herm
      (hdata 0).hA_real (hdata 0).hG_real (hdata 0).hA_meas (hdata 0).hG_meas
      hA'_int hG'_int E₁ E₂ hη θ).differentiableAt
  have hΦ_deriv_le (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
      ‖deriv Φ θ‖ ≤ D_bound := by
    rw [Real.norm_eq_abs]
    have hhd := hasDerivAt_integral_edgeProductTest_interp_goe (hdata θ).hA_herm (hdata θ).hG_herm
      (hdata θ).hA_real (hdata θ).hG_real (hdata θ).hA_meas (hdata θ).hG_meas
      hA'_int hG'_int E₁ E₂ hη θ
    rw [hhd.deriv]
    have hbadθ : Q.real {p | Real.cos θ • A' p + Real.sin θ • G' p ∉
        edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad := by
      have heq : ∀ p, Real.cos θ • A' p + Real.sin θ • G' p = interpRealWignerGoe A θ p :=
        fun p ↦ by rw [interpRealWignerGoe_def]
      simpa only [heq] using hbad θ hθ
    have hdiag_term (a : Fin N) :
        |∫ p, (((-Real.sin θ) • A' p + Real.cos θ • G' p) a a).re *
            deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
              t • Matrix.symmElementary a a)) 0 ∂Q| ≤
          (c₂ + 2) * goeEdgeDiagK2 k * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) +
          cumulantRemConst 2 μ * goeEdgeDiagK3 k * (Real.sqrt N)⁻¹ ^ 3 * (1 + η⁻¹ ^ 3 * p_bad) :=
      abs_integral_diag_coord_le_goe hN (hdata θ) hR_small E₁ E₂ hη hδ0 hδ1 hp0 hbadθ a
    have hoff_term (p : Fin N × Fin N)
        (hp : p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)) :
        |∫ q, (((-Real.sin θ) • A' q + Real.cos θ • G' q) p.1 p.2).re *
            deriv (fun t : ℝ ↦ H (Real.cos θ • A' q + Real.sin θ • G' q +
              t • Matrix.symmElementary p.1 p.2)) 0 ∂Q| ≤
          momentCumulantBound μ 3 * goeEdgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
            (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
              η⁻¹ ^ 7 * p_bad) +
          momentCumulantBound μ 4 * goeEdgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
            (δ_G + η⁻¹ ^ 4 * p_bad) +
          cumulantRemConst 4 μ * goeEdgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 *
            (1 + η⁻¹ ^ 5 * p_bad) :=
      abs_integral_offDiag_coord_le_goe hN (hdata θ) hR_small hE₁ hE₂ hη hη1 hδ0 hδ1 hp0 hbadθ
        (ne_of_lt (Finset.mem_filter.mp hp).2)
    have hcard_pairs : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card : ℝ) ≤
        (N : ℝ) ^ 2 := by
      have hle : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card ≤ N * N := by
        calc _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
          _ = N * N := by simp
      have hr : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card : ℝ) ≤
          (N : ℝ) * (N : ℝ) := by exact_mod_cast hle
      linarith
    have hdiag_sum : |∑ a : Fin N, ∫ p, (((-Real.sin θ) • A' p + Real.cos θ • G' p) a a).re *
          deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
            t • Matrix.symmElementary a a)) 0 ∂Q| ≤
        (N : ℝ) * ((c₂ + 2) * goeEdgeDiagK2 k * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) +
          cumulantRemConst 2 μ * goeEdgeDiagK3 k * (Real.sqrt N)⁻¹ ^ 3 *
            (1 + η⁻¹ ^ 3 * p_bad)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ ↦ hdiag_term a).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hoff_sum : |∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          ∫ q, (((-Real.sin θ) • A' q + Real.cos θ • G' q) p.1 p.2).re *
            deriv (fun t : ℝ ↦ H (Real.cos θ • A' q + Real.sin θ • G' q +
              t • Matrix.symmElementary p.1 p.2)) 0 ∂Q| ≤
        (N : ℝ) ^ 2 *
          (momentCumulantBound μ 3 * goeEdgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
            (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
              η⁻¹ ^ 7 * p_bad) +
           momentCumulantBound μ 4 * goeEdgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
            (δ_G + η⁻¹ ^ 4 * p_bad) +
           cumulantRemConst 4 μ * goeEdgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 *
            (1 + η⁻¹ ^ 5 * p_bad)) := by
      set B_off : ℝ :=
        momentCumulantBound μ 3 * goeEdgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
          (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
            η⁻¹ ^ 7 * p_bad) +
        momentCumulantBound μ 4 * goeEdgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
          (δ_G + η⁻¹ ^ 4 * p_bad) +
        cumulantRemConst 4 μ * goeEdgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 * (1 + η⁻¹ ^ 5 * p_bad)
      have hBoff_nn : 0 ≤ B_off := by
        have := momentCumulantBound_nonneg (B := μ) (L := 3) (fun r _ ↦ hμ r) le_rfl
        have := momentCumulantBound_nonneg (B := μ) (L := 4) (fun r _ ↦ hμ r) le_rfl
        have := cumulantRemConst_nonneg 4 hμ
        have := goeEdgeOffDiagK3_nonneg k hc₂ hμ
        have := goeEdgeOffDiagK4_nonneg k; have := goeEdgeOffDiagK5_nonneg k; positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine ((Finset.sum_le_sum fun p hp ↦ hoff_term p hp).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
      exact mul_le_mul_of_nonneg_right hcard_pairs hBoff_nn
    have hsq_sq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hN2_3 : (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ 3 = Real.sqrt N := by
      have h : (N : ℝ) ^ 2 = Real.sqrt N ^ 4 := by
        calc (N : ℝ) ^ 2 = (Real.sqrt N ^ 2) ^ 2 := by rw [hsq_sq]
          _ = Real.sqrt N ^ 4 := by ring
      rw [h, inv_pow]; field_simp [hsqN_pos.ne']
    have hN2_4 : (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ 4 = 1 := by
      have h : (N : ℝ) ^ 2 = Real.sqrt N ^ 4 := by
        calc (N : ℝ) ^ 2 = (Real.sqrt N ^ 2) ^ 2 := by rw [hsq_sq]
          _ = Real.sqrt N ^ 4 := by ring
      rw [h, inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 hsqN_pos.ne')]
    have hN2_5 : (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ 5 = (Real.sqrt N)⁻¹ := by
      have h : (N : ℝ) ^ 2 = Real.sqrt N ^ 4 := by
        calc (N : ℝ) ^ 2 = (Real.sqrt N ^ 2) ^ 2 := by rw [hsq_sq]
          _ = Real.sqrt N ^ 4 := by ring
      rw [h, inv_pow]; field_simp [hsqN_pos.ne']
    have hN1_3 : (N : ℝ) * (Real.sqrt N)⁻¹ ^ 3 = (Real.sqrt N)⁻¹ := by
      have hmul : Real.sqrt N * (Real.sqrt N)⁻¹ = 1 := mul_inv_cancel₀ hsqN_pos.ne'
      calc (N : ℝ) * (Real.sqrt N)⁻¹ ^ 3
          = Real.sqrt N ^ 2 * (Real.sqrt N)⁻¹ ^ 3 := congrArg (· * _) hsq_sq.symm
        _ = (Real.sqrt N * (Real.sqrt N)⁻¹) * (Real.sqrt N * (Real.sqrt N)⁻¹) *
              (Real.sqrt N)⁻¹ := by ring
        _ = (Real.sqrt N)⁻¹ := by rw [hmul, one_mul, one_mul]
    have hinv_le (a b : ℕ) (hab : a ≤ b) : η⁻¹ ^ a ≤ η⁻¹ ^ b := pow_le_pow_right₀ hη_ge1 hab
    have h_e3 : (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ 3 *
        (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) ≤ E_err := by
      rw [hN2_3]
      have hmul : Real.sqrt N * (Real.sqrt N)⁻¹ = 1 := mul_inv_cancel₀ hsqN_pos.ne'
      have h1 : Real.sqrt N * (((N : ℝ) * η)⁻¹ * δ_G) = (Real.sqrt N * η)⁻¹ * δ_G := by
        have hNη : (N : ℝ) * η = Real.sqrt N * (Real.sqrt N * η) :=
          (congrArg (· * η) hsq_sq.symm).trans (by ring)
        calc Real.sqrt N * (((N : ℝ) * η)⁻¹ * δ_G)
            = Real.sqrt N * ((Real.sqrt N * (Real.sqrt N * η))⁻¹ * δ_G) := by rw [hNη]
          _ = (Real.sqrt N * (Real.sqrt N)⁻¹) * ((Real.sqrt N * η)⁻¹ * δ_G) := by
                rw [mul_inv_rev]; ring
          _ = (Real.sqrt N * η)⁻¹ * δ_G := by rw [hmul, one_mul]
      have h2 : Real.sqrt N * ((Real.sqrt N)⁻¹ * δ_G) = δ_G := by
        rw [← mul_assoc, hmul, one_mul]
      have h3 : Real.sqrt N * (N : ℝ)⁻¹ = (Real.sqrt N)⁻¹ := by
        calc Real.sqrt N * (N : ℝ)⁻¹
            = Real.sqrt N * (Real.sqrt N * Real.sqrt N)⁻¹ := by congr 2; rw [← sq, hsq_sq]
          _ = (Real.sqrt N * (Real.sqrt N)⁻¹) * (Real.sqrt N)⁻¹ := by rw [mul_inv_rev]; ring
          _ = (Real.sqrt N)⁻¹ := by rw [hmul, one_mul]
      dsimp only [E_err]
      calc Real.sqrt N * (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
              η⁻¹ ^ 7 * p_bad)
          = Real.sqrt N * δ_G ^ 2 + Real.sqrt N * (((N : ℝ) * η)⁻¹ * δ_G) +
              Real.sqrt N * ((Real.sqrt N)⁻¹ * δ_G) + Real.sqrt N * (N : ℝ)⁻¹ +
              Real.sqrt N * η⁻¹ ^ 7 * p_bad := by ring
        _ = E_err := by rw [h1, h2, h3]
        _ ≤ E_err := le_rfl
    have h_e4 : (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ 4 * (δ_G + η⁻¹ ^ 4 * p_bad) ≤ E_err := by
      rw [hN2_4, one_mul]
      have h1 : η⁻¹ ^ 4 * p_bad ≤ Real.sqrt N * η⁻¹ ^ 7 * p_bad := by
        have h2 : η⁻¹ ^ 4 ≤ Real.sqrt N * η⁻¹ ^ 7 := by
          calc η⁻¹ ^ 4 ≤ 1 * η⁻¹ ^ 7 := by rw [one_mul]; exact hinv_le 4 7 (by omega)
            _ ≤ Real.sqrt N * η⁻¹ ^ 7 := by gcongr
        exact mul_le_mul_of_nonneg_right h2 hp0
      have hnn1 : 0 ≤ Real.sqrt N * δ_G ^ 2 := by positivity
      have hnn2 : 0 ≤ (Real.sqrt N * η)⁻¹ * δ_G := by positivity
      have hnn3 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
      dsimp only [E_err]; linarith
    have h_e5 : (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ 5 * (1 + η⁻¹ ^ 5 * p_bad) ≤ E_err := by
      rw [hN2_5]
      have h1 : (Real.sqrt N)⁻¹ * (η⁻¹ ^ 5 * p_bad) ≤ Real.sqrt N * η⁻¹ ^ 7 * p_bad := by
        have h2 : (Real.sqrt N)⁻¹ ≤ Real.sqrt N :=
          (inv_le_one_of_one_le₀ hsqN_ge1).trans hsqN_ge1
        have h3 : (Real.sqrt N)⁻¹ * η⁻¹ ^ 5 ≤ Real.sqrt N * η⁻¹ ^ 7 :=
          mul_le_mul h2 (hinv_le 5 7 (by omega)) (by positivity) hsqN_pos.le
        calc _ = (Real.sqrt N)⁻¹ * η⁻¹ ^ 5 * p_bad := by ring
          _ ≤ Real.sqrt N * η⁻¹ ^ 7 * p_bad := mul_le_mul_of_nonneg_right h3 hp0
      have hnn1 : 0 ≤ Real.sqrt N * δ_G ^ 2 := by positivity
      have hnn2 : 0 ≤ (Real.sqrt N * η)⁻¹ * δ_G := by positivity
      dsimp only [E_err]; linarith
    have h_d2 : (N : ℝ) * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) ≤ E_err := by
      rw [mul_inv_cancel₀ hN_pos.ne', one_mul]
      have h1 : η⁻¹ ^ 2 * p_bad ≤ Real.sqrt N * η⁻¹ ^ 7 * p_bad := by
        have h2 : η⁻¹ ^ 2 ≤ Real.sqrt N * η⁻¹ ^ 7 := by
          calc η⁻¹ ^ 2 ≤ 1 * η⁻¹ ^ 7 := by rw [one_mul]; exact hinv_le 2 7 (by omega)
            _ ≤ Real.sqrt N * η⁻¹ ^ 7 := by gcongr
        exact mul_le_mul_of_nonneg_right h2 hp0
      have hnn1 : 0 ≤ Real.sqrt N * δ_G ^ 2 := by positivity
      have hnn2 : 0 ≤ (Real.sqrt N * η)⁻¹ * δ_G := by positivity
      have hnn3 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
      dsimp only [E_err]; linarith
    have h_d3 : (N : ℝ) * (Real.sqrt N)⁻¹ ^ 3 * (1 + η⁻¹ ^ 3 * p_bad) ≤ E_err := by
      rw [hN1_3]
      have h1 : (Real.sqrt N)⁻¹ * (η⁻¹ ^ 3 * p_bad) ≤ Real.sqrt N * η⁻¹ ^ 7 * p_bad := by
        have h2 : (Real.sqrt N)⁻¹ ≤ Real.sqrt N :=
          (inv_le_one_of_one_le₀ hsqN_ge1).trans hsqN_ge1
        have h3 : (Real.sqrt N)⁻¹ * η⁻¹ ^ 3 ≤ Real.sqrt N * η⁻¹ ^ 7 :=
          mul_le_mul h2 (hinv_le 3 7 (by omega)) (by positivity) hsqN_pos.le
        calc _ = (Real.sqrt N)⁻¹ * η⁻¹ ^ 3 * p_bad := by ring
          _ ≤ Real.sqrt N * η⁻¹ ^ 7 * p_bad := mul_le_mul_of_nonneg_right h3 hp0
      have hnn1 : 0 ≤ Real.sqrt N * δ_G ^ 2 := by positivity
      have hnn2 : 0 ≤ (Real.sqrt N * η)⁻¹ * δ_G := by positivity
      dsimp only [E_err]; linarith
    refine (abs_add_le _ _).trans ((add_le_add hdiag_sum hoff_sum).trans ?_)
    have hmc3 := momentCumulantBound_nonneg (B := μ) (L := 3) (fun r _ ↦ hμ r) le_rfl
    have hmc4 := momentCumulantBound_nonneg (B := μ) (L := 4) (fun r _ ↦ hμ r) le_rfl
    have hcr4 := cumulantRemConst_nonneg 4 hμ
    have hcr2 := cumulantRemConst_nonneg 2 hμ
    have hK3 := goeEdgeOffDiagK3_nonneg k hc₂ hμ
    have hK4 := goeEdgeOffDiagK4_nonneg k; have hK5 := goeEdgeOffDiagK5_nonneg k
    have hD2 := goeEdgeDiagK2_nonneg k; have hD3 := goeEdgeDiagK3_nonneg k
    have h1 := mul_le_mul_of_nonneg_left h_e3 (mul_nonneg hmc3 hK3)
    have h2 := mul_le_mul_of_nonneg_left h_e4 (mul_nonneg hmc4 hK4)
    have h3 := mul_le_mul_of_nonneg_left h_e5 (mul_nonneg hcr4 hK5)
    have h4 := mul_le_mul_of_nonneg_left h_d2 (mul_nonneg (by linarith : (0 : ℝ) ≤ c₂ + 2) hD2)
    have h5 := mul_le_mul_of_nonneg_left h_d3 (mul_nonneg hcr2 hD3)
    dsimp only [D_bound]; linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Φ) (s := Set.Icc 0 (Real.pi / 2))
    (fun θ _ ↦ hΦ_diff θ) hΦ_deriv_le (convex_Icc 0 (Real.pi / 2))
    (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos]))
    (Set.right_mem_Icc.mpr (by linarith [Real.pi_pos]))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    show |Real.pi / 2| = Real.pi / 2 from abs_of_pos (by positivity), abs_sub_comm] at hmvt
  have hH_meas : Measurable H :=
    ((contDiff_edgeProductTest k).continuous.comp (continuous_pi fun r ↦
      (continuous_smoothedEdgeCount_hermitian (N := N) (E₁ r) (E₂ r) hη).comp
        (continuous_hermPart.subtype_mk isHermitian_hermPart))).measurable
  have hΦ0 : Φ 0 = ∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (A ω) (E₁ r) (E₂ r) η) ∂P := by
    have h1 : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        H (Real.cos 0 • A' p + Real.sin 0 • G' p)) =
        fun p ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η) :=
      funext fun p ↦ by
        simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, H, A']
        rw [hermPart_eq_self (hA.isHermitian p.1)]
    dsimp only [Φ, Q]; rw [h1]
    have hA_m : Measurable (fun p : Ω × (Fin N × Fin N → ℝ) ↦ A p.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (hA.measurable_entry i j).comp measurable_fst
    have hm : Measurable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η)) := by
      have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
          edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η)) =
          fun p ↦ H (A p.1) :=
        funext fun p ↦ by dsimp only [H]; simp_rw [hermPart_eq_self (hA.isHermitian p.1)]
      rw [heq]; exact hH_meas.comp hA_m
    have hint : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η)) (P.prod μG) :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (edgeProductTest_nonneg k _)]
        exact edgeProductTest_le_one k _)
    rw [MeasureTheory.integral_prod _ hint]; simp [integral_const, probReal_univ]
  have hΦpi : Φ (Real.pi / 2) =
      ∫ g, edgeProductTest k (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N g) (E₁ r) (E₂ r) η)
        ∂μG := by
    have h1 : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        H (Real.cos (Real.pi / 2) • A' p + Real.sin (Real.pi / 2) • G' p)) =
        fun p ↦ edgeProductTest k
          (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N p.2) (E₁ r) (E₂ r) η) :=
      funext fun p ↦ by
        simp only [Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add, H, G']
        rw [hermPart_eq_self ((hdata 0).hG_herm p)]
    dsimp only [Φ, Q]; rw [h1]
    have hG_m : Measurable G' :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ (hdata 0).hG_meas i j
    have hm : Measurable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k
          (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N p.2) (E₁ r) (E₂ r) η)) := by
      have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
          edgeProductTest k
            (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N p.2) (E₁ r) (E₂ r) η)) =
          fun p ↦ H (G' p) :=
        funext fun p ↦ by
          dsimp only [H]
          have hGh : (gaussianEnsemble 1 N p.2).IsHermitian := (hdata 0).hG_herm p
          change edgeProductTest k
              (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N p.2) _ _ _) =
            edgeProductTest k
              (fun r ↦ smoothedEdgeCount (hermPart (gaussianEnsemble 1 N p.2)) _ _ _)
          simp_rw [hermPart_eq_self hGh]
      rw [heq]; exact hH_meas.comp hG_m
    have hint : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k (fun r ↦ smoothedEdgeCount (gaussianEnsemble 1 N p.2) (E₁ r) (E₂ r) η))
        (P.prod μG) :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (edgeProductTest_nonneg k _)]
          exact edgeProductTest_le_one k _)
    rw [MeasureTheory.integral_prod_symm _ hint]; simp [integral_const, probReal_univ]
  rw [← hΦ0, ← hΦpi]
  exact hmvt.trans_eq (by rw [goeEdgeComparisonConst_def]; dsimp only [D_bound, E_err]; ring)

end GoeEdgeComparisonMain

end ProbabilityTheory
