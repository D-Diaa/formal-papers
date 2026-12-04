module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeCoordCumulants
public import PaperLib.Probability.RandomMatrixUniversality.TruncWignerInterp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Edge Green Function Interpolation Derivative and Comparison Engine

Under standard Lean axioms, main Wigner--GUE comparison theorem for smoothed spectral-edge
indicator test functions:

1. **Hermitian basis decomposition & interpolation derivative**: `hermitian_eq_sum_elementary` and
   `hasDerivAt_integral_edgeProductTest_interp`, differentiating
   `θ ↦ E[edgeProductTest k (smoothedEdgeCount (interpWignerGue A θ))]` into diagonal and
   off-diagonal elementary directional derivatives.
2. **Main edge comparison theorem**: `edgeComparisonConst`, `edgeComparisonConst_nonneg`, and
   `abs_integral_edgeProductTest_sub_le`, summing the single-coordinate `L = 4` off-diagonal
   (with `EdgeGreenUpgrade` at `κ_3`) and `L = 2` diagonal cumulant bounds from
   `EdgeCoordCumulants` and applying the mean value theorem on `[0, π / 2]`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator Nat NNReal

private lemma integrable_abs_of_map_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) {v : ℝ≥0}
    (hlaw : P.map X = ProbabilityTheory.gaussianReal 0 v) :
    Integrable (fun ω ↦ |X ω|) P := by
  have h1 : Integrable id (ProbabilityTheory.gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [← hlaw] at h1
  exact ((integrable_map_measure h1.aestronglyMeasurable hXm.aemeasurable).mp h1).norm

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexEGD (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

section EdgeComparisonMain

/-- Decomposition of any Hermitian matrix into real combinations of `symmElementary` and
`skewHermitianElementary` basis matrices. -/
theorem hermitian_eq_sum_elementary {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) :
    W = (∑ a : Fin N, (W a a).re • Matrix.symmElementary a a) +
      ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        ((W a j).re • Matrix.symmElementary a j +
          (W a j).im • Matrix.skewHermitianElementary a j) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  have hdiag : (∑ a : Fin N, ((W a a).re : ℂ) * Matrix.symmElementary a a p q) =
      if p = q then W p q else 0 := by
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single p]
      · rw [Matrix.symmElementary_self, Matrix.single_apply]
        simp only [and_self, ↓reduceIte, mul_one]
        have him : (W p p).im = 0 := by
          have h := congrArg Complex.im (hW.apply p p); simp at h; linarith
        exact Complex.ext rfl (by simp [him])
      · intro a _ hap
        rw [Matrix.symmElementary_self, Matrix.single_apply]
        simp [hap]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have h0 : Matrix.symmElementary a a p q = 0 := by
        have hnot : ¬(a = p ∧ a = q) := fun h ↦ hpq (h.1.symm.trans h.2)
        rw [Matrix.symmElementary_self, Matrix.single_apply]
        simp only [hnot, ↓reduceIte]
      rw [h0, mul_zero]
  have hoff : (∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        (((W a j).re : ℂ) * Matrix.symmElementary a j p q +
         ((W a j).im : ℂ) * Matrix.skewHermitianElementary a j p q)) =
      if p = q then 0 else W p q := by
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have haj : a ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      have hnot1 : ¬(a = p ∧ j = p) := fun h ↦ haj (h.1.trans h.2.symm)
      have hnot2 : ¬(j = p ∧ a = p) := fun h ↦ haj (h.2.trans h.1.symm)
      have h1 : Matrix.symmElementary a j p p = 0 := by
        rw [Matrix.symmElementary_of_ne haj, Matrix.add_apply, Matrix.single_apply,
          Matrix.single_apply]
        simp only [hnot1, hnot2, ↓reduceIte, add_zero]
      have h2 : Matrix.skewHermitianElementary a j p p = 0 := by
        rw [Matrix.skewHermitianElementary_of_ne haj, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.single_apply, Matrix.single_apply]
        simp only [hnot1, hnot2, ↓reduceIte, sub_self, smul_zero]
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    · simp only [hpq, ↓reduceIte]
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · have hnot : ¬(q = p ∧ p = q) := fun h ↦ hpq h.2
            rw [Matrix.symmElementary_of_ne hpq, Matrix.skewHermitianElementary_of_ne hpq,
              Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
              Matrix.single_apply]
            simp only [and_self, ↓reduceIte, hnot, add_zero, sub_zero, smul_eq_mul, mul_one]
            exact Complex.re_add_im (W p q)
          · intro j hj hjq
            have hjp : p ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
            rw [Matrix.symmElementary_of_ne hjp, Matrix.skewHermitianElementary_of_ne hjp,
              Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
              Matrix.single_apply]
            simp [hjq, hpq]
          · intro hq; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩) hq
        · intro a _ hap
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have haj : a < j := (Finset.mem_filter.mp hj).2
          have hnot1 : ¬(a = p ∧ j = q) := fun h ↦ hap h.1
          have hnot2 : ¬(j = p ∧ a = q) := fun h ↦ lt_asymm (h.1 ▸ h.2 ▸ haj) hlt
          rw [Matrix.symmElementary_of_ne (ne_of_lt haj),
            Matrix.skewHermitianElementary_of_ne (ne_of_lt haj), Matrix.add_apply,
            Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
          simp only [hnot1, hnot2, ↓reduceIte, add_zero, sub_self, smul_zero, mul_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · have hqp : q ≠ p := Ne.symm hpq
            have hnot : ¬(q = p ∧ p = q) := fun h ↦ hqp h.1
            rw [Matrix.symmElementary_of_ne hqp, Matrix.skewHermitianElementary_of_ne hqp,
              Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
              Matrix.single_apply]
            simp only [and_self, ↓reduceIte, hnot, zero_add, zero_sub, smul_eq_mul, mul_one,
              mul_neg]
            rw [← Matrix.IsHermitian.apply hW p q]
            apply Complex.ext <;> simp
          · intro j hj hjp
            have hjq : q ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
            rw [Matrix.symmElementary_of_ne hjq, Matrix.skewHermitianElementary_of_ne hjq,
              Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
              Matrix.single_apply]
            simp [hjp, Ne.symm hpq]
          · intro hp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgt⟩) hp
        · intro a _ haq
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have haj : a < j := (Finset.mem_filter.mp hj).2
          have hnot1 : ¬(a = p ∧ j = q) := fun h ↦ lt_asymm (h.1 ▸ h.2 ▸ haj) hgt
          have hnot2 : ¬(j = p ∧ a = q) := fun h ↦ haq h.2
          rw [Matrix.symmElementary_of_ne (ne_of_lt haj),
            Matrix.skewHermitianElementary_of_ne (ne_of_lt haj), Matrix.add_apply,
            Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
          simp only [hnot1, hnot2, ↓reduceIte, add_zero, sub_self, smul_zero, mul_zero]
        · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hdiag, hoff]; split_ifs <;> simp

/-- Exact derivative of the expected edge product test functional along the trigonometric
Wigner--GUE interpolation path `θ ↦ cos θ • A + sin θ • G`, expanded into elementary diagonal and
off-diagonal directional derivatives. -/
theorem hasDerivAt_integral_edgeProductTest_interp {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA_herm : ∀ ω, (A ω).IsHermitian) (hG_herm : ∀ ω, (G ω).IsHermitian)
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
        ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
          ((∫ ω, (M' θ ω a j).re *
              deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0 ∂P) +
           (∫ ω, (M' θ ω a j).im *
              deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0 ∂P))) θ := by
  intro H M M'
  have hM_herm (u : ℝ) (ω : Ω) : (M u ω).IsHermitian :=
    ((hA_herm ω).smul (by simp [IsSelfAdjoint])).add ((hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM'_herm (u : ℝ) (ω : Ω) : (M' u ω).IsHermitian :=
    ((hA_herm ω).smul (by simp [IsSelfAdjoint])).add ((hG_herm ω).smul (by simp [IsSelfAdjoint]))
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
        ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
          ((M' u ω a j).re * deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary a j)) 0 +
           (M' u ω a j).im *
             deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.skewHermitianElementary a j)) 0) := by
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
    conv_lhs => rw [hermitian_eq_sum_elementary (hM'_herm u ω)]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hL_apply, hderiv_elem u ω (Matrix.isHermitian_symmElementary a a)]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hL_apply, hL_apply, hderiv_elem u ω (Matrix.isHermitian_symmElementary a j),
        hderiv_elem u ω (Matrix.isHermitian_skewHermitianElementary a j)]
  set Bbound : ℝ := 2 * edgeFdbConst k 1 le_rfl * 32 * η⁻¹
  have hBbound_nn : 0 ≤ Bbound := by have := edgeFdbConst_nonneg k 1 le_rfl; positivity
  have hderiv_elem_bd (u : ℝ) (ω : Ω) {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
      (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
      |deriv (fun t : ℝ ↦ H (M u ω + t • B)) 0| ≤ Bbound := by
    have hB := isHermitian_of_elem hB_elem
    have heq : (fun t : ℝ ↦ H (M u ω + t • B)) = fun t ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (M u ω + t • B) (E₁ q) (E₂ q) η) := funext fun t ↦ by
      dsimp only [H]; rw [hermPart_eq_self ((hM_herm u ω).add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq, ← iteratedDeriv_one]
    simpa [Bbound] using (abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη hB_elem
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
      ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        2 * (‖A ω a j‖ + ‖G ω a j‖))
  have hbound_int : Integrable bound P :=
    ((integrable_finsetSum _ fun a _ ↦ (hA_int a a).add (hG_int a a)).add
      (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hA_int a j).add (hG_int a j)).const_mul 2)).const_mul Bbound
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
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [abs_mul]
      calc _ ≤ (‖A ω a a‖ + ‖G ω a a‖) * Bbound := mul_le_mul
            ((Complex.abs_re_le_norm _).trans (hM'_le_AG u ω a a))
            (hderiv_elem_bd u ω (Or.inl rfl)) (abs_nonneg _) (by positivity)
        _ = Bbound * (‖A ω a a‖ + ‖G ω a a‖) := mul_comm _ _
    have h2 : |∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        ((M' u ω a j).re * deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.symmElementary a j)) 0 +
         (M' u ω a j).im *
           deriv (fun t : ℝ ↦ H (M u ω + t • Matrix.skewHermitianElementary a j)) 0)| ≤
        Bbound * ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
          2 * (‖A ω a j‖ + ‖G ω a j‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha := mul_le_mul ((Complex.abs_re_le_norm _).trans (hM'_le_AG u ω a j))
        (hderiv_elem_bd u ω (a := a) (j := j) (B := Matrix.symmElementary a j) (Or.inl rfl))
        (abs_nonneg _) (by positivity)
      have hb := mul_le_mul ((Complex.abs_im_le_norm _).trans (hM'_le_AG u ω a j))
        (hderiv_elem_bd u ω (a := a) (j := j) (B := Matrix.skewHermitianElementary a j)
          (Or.inr rfl))
        (abs_nonneg _) (by positivity)
      linarith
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
    have heq : F' θ = fun ω ↦ (∑ a : Fin N, (M' θ ω a a).re *
          deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a a)) 0) +
        ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
          ((M' θ ω a j).re * deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0 +
           (M' θ ω a j).im *
             deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0) :=
      funext (hF'_expand θ)
    rw [heq]
    refine (Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_re.measurable.comp (hM'_meas θ a a)).mul
        (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary a a))).add
      (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun j _ ↦
        ((Complex.continuous_re.measurable.comp (hM'_meas θ a j)).mul
          (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary a j))).add
        ((Complex.continuous_im.measurable.comp (hM'_meas θ a j)).mul
          (hderiv_elem_meas θ (Matrix.isHermitian_skewHermitianElementary a j))))
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun u ω ↦ H (M u ω)) (F' := F') (x₀ := θ) (s := Metric.ball θ 1)
    (Metric.ball_mem_nhds θ one_pos)
    (Eventually.of_forall fun u ↦ (hH_meas u).aestronglyMeasurable) (hH_int θ)
    hF'_meas.aestronglyMeasurable (Eventually.of_forall fun ω u _ ↦ hF'_le u ω) hbound_int
    (Eventually.of_forall fun ω u _ ↦ hderiv_pt ω u)).2
  have hint_diag (a : Fin N) : Integrable (fun ω ↦ (M' θ ω a a).re *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a a)) 0) P :=
    ((hM'_norm_int θ a a).const_mul Bbound).mono'
      ((Complex.continuous_re.measurable.comp (hM'_meas θ a a)).mul
        (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary a a))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Complex.abs_re_le_norm _) (hderiv_elem_bd θ ω (Or.inl rfl))
          (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hint_off_re (a j : Fin N) : Integrable (fun ω ↦ (M' θ ω a j).re *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0) P :=
    ((hM'_norm_int θ a j).const_mul Bbound).mono'
      ((Complex.continuous_re.measurable.comp (hM'_meas θ a j)).mul
        (hderiv_elem_meas θ (Matrix.isHermitian_symmElementary a j))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Complex.abs_re_le_norm _) (hderiv_elem_bd θ ω (Or.inl rfl))
          (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hint_off_im (a j : Fin N) : Integrable (fun ω ↦ (M' θ ω a j).im *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0) P :=
    ((hM'_norm_int θ a j).const_mul Bbound).mono'
      ((Complex.continuous_im.measurable.comp (hM'_meas θ a j)).mul
        (hderiv_elem_meas θ (Matrix.isHermitian_skewHermitianElementary a j))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Complex.abs_im_le_norm _) (hderiv_elem_bd θ ω (Or.inr rfl))
          (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  refine hdom.congr_deriv ?_
  have h1 : Integrable (fun ω ↦ ∑ a : Fin N, (M' θ ω a a).re *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a a)) 0) P :=
    integrable_finsetSum Finset.univ fun a _ ↦ hint_diag a
  have h2 : Integrable (fun ω ↦ ∑ a : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        ((M' θ ω a j).re * deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0 +
         (M' θ ω a j).im *
           deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0)) P :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_off_re a j).add (hint_off_im a j)
  have heq_f : F' θ = fun ω ↦ (∑ a : Fin N, (M' θ ω a a).re *
      deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a a)) 0) +
      ∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        ((M' θ ω a j).re * deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0 +
         (M' θ ω a j).im *
           deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0) :=
    funext (hF'_expand θ)
  have hint_off_sum (a j : Fin N) : Integrable (fun ω ↦
      (M' θ ω a j).re * deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0 +
      (M' θ ω a j).im *
        deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0) P :=
    (hint_off_re a j).add (hint_off_im a j)
  have hint_off_inner (a : Fin N) : Integrable (fun ω ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
        ((M' θ ω a j).re * deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.symmElementary a j)) 0 +
         (M' θ ω a j).im *
           deriv (fun t : ℝ ↦ H (M θ ω + t • Matrix.skewHermitianElementary a j)) 0)) P :=
    integrable_finsetSum _ fun j _ ↦ hint_off_sum a j
  rw [heq_f, integral_add h1 h2, integral_finsetSum Finset.univ fun a _ ↦ hint_diag a]
  congr 1
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_off_inner a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum (Finset.univ.filter (fun j : Fin N ↦ a < j)) fun j _ ↦ hint_off_sum a j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_add (hint_off_re a j) (hint_off_im a j)

/-- Explicit `N, η, δ_G, p_bad`-free comparison constant for
`abs_integral_edgeProductTest_sub_le`. -/
def edgeComparisonConst (k : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  (Real.pi / 2) *
    (momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ +
     momentCumulantBound μ 4 * edgeOffDiagK4 k +
     cumulantRemConst 4 μ * edgeOffDiagK5 k +
     (c₂ + 1) * edgeDiagK2 k +
     cumulantRemConst 2 μ * edgeDiagK3 k)

theorem edgeComparisonConst_nonneg (k : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) : 0 ≤ edgeComparisonConst k c₂ μ := by
  unfold edgeComparisonConst
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hmc3 := momentCumulantBound_nonneg (B := μ) (L := 3) (fun r _ ↦ hμ r) le_rfl
  have hmc4 := momentCumulantBound_nonneg (B := μ) (L := 4) (fun r _ ↦ hμ r) le_rfl
  have hcr4 := cumulantRemConst_nonneg 4 hμ
  have hcr2 := cumulantRemConst_nonneg 2 hμ
  have hK3 := edgeOffDiagK3_nonneg k hc₂ hμ
  have hK4 := edgeOffDiagK4_nonneg k
  have hK5 := edgeOffDiagK5_nonneg k
  have hD2 := edgeDiagK2_nonneg k
  have hD3 := edgeDiagK3_nonneg k
  positivity

/-- **Main Edge Green Function Comparison Theorem**: for any truncated Hermitian Wigner matrix `A`
with `|A_{ij}| ≤ R ≤ 1 / 32`, any spectral-edge intervals `[E₁ r, E₂ r]` with `E₁ r, E₂ r ≥ 3 / 2`,
any smoothing scale `0 < η ≤ 1`, and any uniform resolvent-good probability bound `p_bad` along the
trigonometric Wigner--GUE interpolation path `θ ∈ [0, π / 2]`, the expected smoothed edge product
test functional differs from its GUE counterpart by at most
```
edgeComparisonConst k c₂ μ *
  (√N * δ_G^2 + (√N * η)⁻¹ * δ_G + δ_G + (√N)⁻¹ + √N * η⁻¹^7 * p_bad).
```
At the edge scale `η = N^{-2/3 - ε}`, `δ_G = N^{-1/3 + ε'}`, this error is `O(N^{-1/6 + O(ε)}) → 0`
as `N → ∞`. -/
theorem abs_integral_edgeProductTest_sub_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ τ : ℝ} {μ : ℕ → ℝ}
    (hc₂ : 0 ≤ c₂) (hμ : ∀ r, 0 ≤ μ r)
    (hA : IsNormalizedTruncWigner A P c₂ τ)
    (hAmom : ∀ r q, ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ r ∂P ≤ μ r)
    (hR_small : 32 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) ≤ 1)
    {E₁ E₂ : Fin k → ℝ} (hE₁ : ∀ r, (3 / 2 : ℝ) ≤ E₁ r) (hE₂ : ∀ r, (3 / 2 : ℝ) ≤ E₂ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4) (hp0 : 0 ≤ p_bad)
    (hbad : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (P.prod (gaussianMatrixMeasure N)).real
        {p | interpWignerGue A θ p ∉ edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad) :
    |(∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (A ω) (E₁ r) (E₂ r) η) ∂P) -
      (∫ g, edgeProductTest k (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N g) (E₁ r) (E₂ r) η)
        ∂(gaussianMatrixMeasure N))| ≤
      edgeComparisonConst k c₂ μ *
        (Real.sqrt N * δ_G ^ 2 + (Real.sqrt N * η)⁻¹ * δ_G + δ_G + (Real.sqrt N)⁻¹ +
          Real.sqrt N * η⁻¹ ^ 7 * p_bad) := by
  let μG : Measure (Fin N × Fin N → ℝ) := gaussianMatrixMeasure N
  let Q : Measure (Ω × (Fin N × Fin N → ℝ)) := P.prod μG
  let A' : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun p ↦ A p.1
  let G' : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun p ↦ gaussianEnsemble 2 N p.2
  let R : ℝ := 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
  let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
    edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
  let Φ : ℝ → ℝ := fun θ ↦ ∫ p, H (Real.cos θ • A' p + Real.sin θ • G' p) ∂Q
  have hdata (θ : ℝ) : IsInterpolatedWigner Q A' G' θ c₂ R μ :=
    hA.isInterpolatedWigner hN hμ hAmom θ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  have hη_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hA'_int (i j : Fin N) : Integrable (fun p ↦ ‖A' p i j‖) Q :=
    (integrable_const (2 * R)).mono' ((hdata 0).hA_meas i j).norm.aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hre := (hdata 0).hA_re_bound p i j
        have him := (hdata 0).hA_im_bound p i j
        have hre_im : A' p i j = ((A' p i j).re : ℂ) + ((A' p i j).im : ℂ) * Complex.I :=
          (Complex.re_add_im _).symm
        rw [hre_im]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
        linarith)
  have hG'_int (i j : Fin N) : Integrable (fun p ↦ ‖G' p i j‖) Q := by
    have hre_int : Integrable (fun p ↦ |(G' p i j).re|) Q := by
      by_cases hij : i = j
      · subst hij
        exact integrable_abs_of_map_gaussianReal
          (Complex.continuous_re.measurable.comp ((hdata 0).hG_meas i i))
          ((hdata 0).hG_re_law_diag i)
      · exact integrable_abs_of_map_gaussianReal
          (Complex.continuous_re.measurable.comp ((hdata 0).hG_meas i j))
          ((hdata 0).hG_re_law_off i j hij)
    have him_int : Integrable (fun p ↦ |(G' p i j).im|) Q := by
      by_cases hij : i = j
      · subst hij
        have h0 : (fun p ↦ |(G' p i i).im|) = 0 := funext fun p ↦ by
          have him : (G' p i i).im = 0 := by
            have h := congrArg Complex.im (((hdata 0).hG_herm p).apply i i); simp at h; linarith
          simp [him]
        rw [h0]; exact integrable_zero _ _ _
      · exact integrable_abs_of_map_gaussianReal
          (Complex.continuous_im.measurable.comp ((hdata 0).hG_meas i j))
          ((hdata 0).hG_im_law_off i j hij)
    refine (hre_int.add him_int).mono' ((hdata 0).hG_meas i j).norm.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hre_im : G' p i j = ((G' p i j).re : ℂ) + ((G' p i j).im : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [hre_im]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_rfl
  set E_err : ℝ := Real.sqrt N * δ_G ^ 2 + (Real.sqrt N * η)⁻¹ * δ_G + δ_G +
    (Real.sqrt N)⁻¹ + Real.sqrt N * η⁻¹ ^ 7 * p_bad
  set D_bound : ℝ :=
    (momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ +
     momentCumulantBound μ 4 * edgeOffDiagK4 k +
     cumulantRemConst 4 μ * edgeOffDiagK5 k +
     (c₂ + 1) * edgeDiagK2 k +
     cumulantRemConst 2 μ * edgeDiagK3 k) * E_err
  have hΦ_diff (θ : ℝ) : DifferentiableAt ℝ Φ θ :=
    (hasDerivAt_integral_edgeProductTest_interp (hdata 0).hA_herm (hdata 0).hG_herm
      (hdata 0).hA_meas (hdata 0).hG_meas hA'_int hG'_int E₁ E₂ hη θ).differentiableAt
  have hΦ_deriv_le (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
      ‖deriv Φ θ‖ ≤ D_bound := by
    rw [Real.norm_eq_abs]
    have hhd := hasDerivAt_integral_edgeProductTest_interp (hdata θ).hA_herm (hdata θ).hG_herm
      (hdata θ).hA_meas (hdata θ).hG_meas hA'_int hG'_int E₁ E₂ hη θ
    rw [hhd.deriv]
    have hbadθ : Q.real {p | Real.cos θ • A' p + Real.sin θ • G' p ∉
        edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad := by
      have heq : ∀ p, Real.cos θ • A' p + Real.sin θ • G' p = interpWignerGue A θ p := fun p ↦ by
        ext u v; simp [interpWignerGue_def, A', G', Complex.real_smul]
      simpa only [heq] using hbad θ hθ
    -- Sum of `N` diagonal terms
    have hdiag_term (a : Fin N) :
        |∫ p, ((-Real.sin θ • A' p + Real.cos θ • G' p) a a).re *
            deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
              t • Matrix.symmElementary a a)) 0 ∂Q| ≤
          (c₂ + 1) * edgeDiagK2 k * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) +
          cumulantRemConst 2 μ * edgeDiagK3 k * (Real.sqrt N)⁻¹ ^ 3 * (1 + η⁻¹ ^ 3 * p_bad) :=
      abs_integral_diag_coord_le hN (hdata θ) hR_small E₁ E₂ hη hδ0 hδ1 hp0 hbadθ a
    -- Sum of `N(N-1)/2` off-diagonal pairs (real + imaginary)
    have hoff_term (a j : Fin N) (haj : a < j) :
        |∫ p, ((-Real.sin θ • A' p + Real.cos θ • G' p) a j).re *
            deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
              t • Matrix.symmElementary a j)) 0 ∂Q| +
        |∫ p, ((-Real.sin θ • A' p + Real.cos θ • G' p) a j).im *
            deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
              t • Matrix.skewHermitianElementary a j)) 0 ∂Q| ≤
          2 * (momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
                (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
                  η⁻¹ ^ 7 * p_bad) +
               momentCumulantBound μ 4 * edgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
                (δ_G + η⁻¹ ^ 4 * p_bad) +
               cumulantRemConst 4 μ * edgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 *
                (1 + η⁻¹ ^ 5 * p_bad)) := by
      have hre := abs_integral_offDiag_coord_le hN (hdata θ) hR_small hE₁ hE₂ hη hη1 hδ0 hδ1 hp0
        hbadθ (ne_of_lt haj) (Or.inl rfl)
        (Complex.continuous_re.measurable.comp ((hdata θ).hA_meas a j))
        (Complex.continuous_re.measurable.comp ((hdata θ).hG_meas a j))
        ((hdata θ).hA_re_indep a j) ((hdata θ).hG_re_indep a j)
        ((hdata θ).hA_re_mean a j) ((hdata θ).hA_re_var_off a j (ne_of_lt haj))
        (fun p ↦ (hdata θ).hA_re_bound p a j) (fun r ↦ (hdata θ).hA_re_mom r a j)
        ((hdata θ).hG_re_law_off a j (ne_of_lt haj))
      have him := abs_integral_offDiag_coord_le hN (hdata θ) hR_small hE₁ hE₂ hη hη1 hδ0 hδ1 hp0
        hbadθ (ne_of_lt haj) (Or.inr rfl)
        (Complex.continuous_im.measurable.comp ((hdata θ).hA_meas a j))
        (Complex.continuous_im.measurable.comp ((hdata θ).hG_meas a j))
        ((hdata θ).hA_im_indep a j (ne_of_lt haj)) ((hdata θ).hG_im_indep a j (ne_of_lt haj))
        ((hdata θ).hA_im_mean a j) ((hdata θ).hA_im_var_off a j (ne_of_lt haj))
        (fun p ↦ (hdata θ).hA_im_bound p a j) (fun r ↦ (hdata θ).hA_im_mom r a j)
        ((hdata θ).hG_im_law_off a j (ne_of_lt haj))
      have hre_eq (p : Ω × (Fin N × Fin N → ℝ)) :
          ((-Real.sin θ • A' p + Real.cos θ • G' p) a j).re =
            -Real.sin θ * (A' p a j).re + Real.cos θ * (G' p a j).re := by
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
      have him_eq (p : Ω × (Fin N × Fin N → ℝ)) :
          ((-Real.sin θ • A' p + Real.cos θ • G' p) a j).im =
            -Real.sin θ * (A' p a j).im + Real.cos θ * (G' p a j).im := by
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.add_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, neg_mul]
      dsimp only [Function.comp] at hre him
      simp_rw [hre_eq, him_eq]; linarith
    have hcard_pairs : (∑ a : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ a < j)).card : ℝ)) ≤
        (N : ℝ) ^ 2 / 2 := by
      have h2 : 2 * ∑ a : Fin N, (Finset.univ.filter (fun j : Fin N ↦ a < j)).card ≤ N * N := by
        let Slt : Finset (Fin N × Fin N) :=
          (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2)
        let Sgt : Finset (Fin N × Fin N) :=
          (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.2 < p.1)
        have hlt : ∑ a : Fin N, (Finset.univ.filter (fun j : Fin N ↦ a < j)).card = Slt.card := by
          dsimp only [Slt]
          rw [Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.card_filter]
        have hgt : ∑ a : Fin N, (Finset.univ.filter (fun j : Fin N ↦ a < j)).card = Sgt.card := by
          rw [hlt]
          exact Finset.card_bij (fun p _ ↦ (p.2, p.1))
            (fun p hp ↦ by simpa [Slt, Sgt] using hp)
            (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp ↦ ⟨(p.2, p.1), by simpa [Slt, Sgt] using hp, rfl⟩)
        have hdisj : Disjoint Slt Sgt :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
        have hle := Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset (fun p : Fin N × Fin N ↦ p.1 < p.2) (Finset.univ ×ˢ Finset.univ))
          (Finset.filter_subset (fun p : Fin N × Fin N ↦ p.2 < p.1) (Finset.univ ×ˢ Finset.univ)))
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_univ,
          Fintype.card_fin] at hle
        omega
      have h2r : 2 * ∑ a : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ a < j)).card : ℝ) ≤
          (N : ℝ) * (N : ℝ) := by exact_mod_cast h2
      linarith
    have hdiag_sum : |∑ a : Fin N, ∫ p, ((-Real.sin θ • A' p + Real.cos θ • G' p) a a).re *
          deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
            t • Matrix.symmElementary a a)) 0 ∂Q| ≤
        (N : ℝ) * ((c₂ + 1) * edgeDiagK2 k * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) +
          cumulantRemConst 2 μ * edgeDiagK3 k * (Real.sqrt N)⁻¹ ^ 3 * (1 + η⁻¹ ^ 3 * p_bad)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ ↦ hdiag_term a).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hoff_sum : |∑ a : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a < j),
          ((∫ p, ((-Real.sin θ • A' p + Real.cos θ • G' p) a j).re *
              deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
                t • Matrix.symmElementary a j)) 0 ∂Q) +
           (∫ p, ((-Real.sin θ • A' p + Real.cos θ • G' p) a j).im *
              deriv (fun t : ℝ ↦ H (Real.cos θ • A' p + Real.sin θ • G' p +
                t • Matrix.skewHermitianElementary a j)) 0 ∂Q))| ≤
        (N : ℝ) ^ 2 *
          (momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
            (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
              η⁻¹ ^ 7 * p_bad) +
           momentCumulantBound μ 4 * edgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
            (δ_G + η⁻¹ ^ 4 * p_bad) +
           cumulantRemConst 4 μ * edgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 *
            (1 + η⁻¹ ^ 5 * p_bad)) := by
      set B_off : ℝ :=
        momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
          (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
            η⁻¹ ^ 7 * p_bad) +
        momentCumulantBound μ 4 * edgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
          (δ_G + η⁻¹ ^ 4 * p_bad) +
        cumulantRemConst 4 μ * edgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 * (1 + η⁻¹ ^ 5 * p_bad)
      have hBoff_nn : 0 ≤ B_off := by
        have := momentCumulantBound_nonneg (B := μ) (L := 3) (fun r _ ↦ hμ r) le_rfl
        have := momentCumulantBound_nonneg (B := μ) (L := 4) (fun r _ ↦ hμ r) le_rfl
        have := cumulantRemConst_nonneg 4 hμ
        have := edgeOffDiagK3_nonneg k hc₂ hμ
        have := edgeOffDiagK4_nonneg k; have := edgeOffDiagK5_nonneg k; positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun a ↦
          ((Finset.univ.filter (fun j : Fin N ↦ a < j)).card : ℝ) * (2 * B_off)) fun a _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j hj ↦ (abs_add_le _ _).trans
            (hoff_term a j (Finset.mem_filter.mp hj).2)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
      rw [← Finset.sum_mul]
      calc _ ≤ ((N : ℝ) ^ 2 / 2) * (2 * B_off) :=
            mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
        _ = (N : ℝ) ^ 2 * B_off := by ring
    -- Simplify all powers of `N` and `η⁻¹` into `E_err`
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
    have hK3 := edgeOffDiagK3_nonneg k hc₂ hμ
    have hK4 := edgeOffDiagK4_nonneg k; have hK5 := edgeOffDiagK5_nonneg k
    have hD2 := edgeDiagK2_nonneg k; have hD3 := edgeDiagK3_nonneg k
    have h1 := mul_le_mul_of_nonneg_left h_e3 (mul_nonneg hmc3 hK3)
    have h2 := mul_le_mul_of_nonneg_left h_e4 (mul_nonneg hmc4 hK4)
    have h3 := mul_le_mul_of_nonneg_left h_e5 (mul_nonneg hcr4 hK5)
    have h4 := mul_le_mul_of_nonneg_left h_d2 (mul_nonneg (by linarith : (0 : ℝ) ≤ c₂ + 1) hD2)
    have h5 := mul_le_mul_of_nonneg_left h_d3 (mul_nonneg hcr2 hD3)
    dsimp only [D_bound]; linarith
  -- Mean value theorem on `[0, π / 2]`
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Φ) (s := Set.Icc 0 (Real.pi / 2))
    (fun θ _ ↦ hΦ_diff θ) hΦ_deriv_le (convex_Icc 0 (Real.pi / 2))
    (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos]))
    (Set.right_mem_Icc.mpr (by linarith [Real.pi_pos]))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    show |Real.pi / 2| = Real.pi / 2 from abs_of_pos (by positivity), abs_sub_comm] at hmvt
  have hΦ0 : Φ 0 = ∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (A ω) (E₁ r) (E₂ r) η) ∂P := by
    have h1 : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        H (Real.cos 0 • A' p + Real.sin 0 • G' p)) =
        fun p ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η) :=
      funext fun p ↦ by
        simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, H, A']
        rw [hermPart_eq_self (hA.isHermitian p.1)]
    dsimp only [Φ, Q]; rw [h1]
    have hH_meas : Measurable H :=
      ((contDiff_edgeProductTest k).continuous.comp (continuous_pi fun r ↦
        (continuous_smoothedEdgeCount_hermitian (N := N) (E₁ r) (E₂ r) hη).comp
          (continuous_hermPart.subtype_mk isHermitian_hermPart))).measurable
    have hint : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η)) (P.prod μG) := by
      have hA_m : Measurable (fun p : Ω × (Fin N × Fin N → ℝ) ↦ A p.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          (hA.measurable_apply i j).comp measurable_fst
      have hm : Measurable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
          edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η)) := by
        have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
            edgeProductTest k (fun r ↦ smoothedEdgeCount (A p.1) (E₁ r) (E₂ r) η)) =
            fun p ↦ H (A p.1) :=
          funext fun p ↦ by dsimp only [H]; simp_rw [hermPart_eq_self (hA.isHermitian p.1)]
        rw [heq]; exact hH_meas.comp hA_m
      exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (edgeProductTest_nonneg k _)]
        exact edgeProductTest_le_one k _)
    rw [MeasureTheory.integral_prod _ hint]
    simp [integral_const, probReal_univ]
  have hΦpi : Φ (Real.pi / 2) =
      ∫ g, edgeProductTest k (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N g) (E₁ r) (E₂ r) η)
        ∂μG := by
    have h1 : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        H (Real.cos (Real.pi / 2) • A' p + Real.sin (Real.pi / 2) • G' p)) =
        fun p ↦ edgeProductTest k
          (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N p.2) (E₁ r) (E₂ r) η) :=
      funext fun p ↦ by
        simp only [Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add, H, G']
        rw [hermPart_eq_self ((hdata 0).hG_herm p)]
    dsimp only [Φ, Q]; rw [h1]
    have hH_meas : Measurable H :=
      ((contDiff_edgeProductTest k).continuous.comp (continuous_pi fun r ↦
        (continuous_smoothedEdgeCount_hermitian (N := N) (E₁ r) (E₂ r) hη).comp
          (continuous_hermPart.subtype_mk isHermitian_hermPart))).measurable
    have hG_m : Measurable G' :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ (hdata 0).hG_meas i j
    have hm : Measurable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k
          (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N p.2) (E₁ r) (E₂ r) η)) := by
      have heq : (fun p : Ω × (Fin N × Fin N → ℝ) ↦
          edgeProductTest k
            (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N p.2) (E₁ r) (E₂ r) η)) =
          fun p ↦ H (G' p) :=
        funext fun p ↦ by
          dsimp only [H]
          have hGh : (gaussianEnsemble 2 N p.2).IsHermitian := (hdata 0).hG_herm p
          change edgeProductTest k
              (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N p.2) _ _ _) =
            edgeProductTest k
              (fun r ↦ smoothedEdgeCount (hermPart (gaussianEnsemble 2 N p.2)) _ _ _)
          simp_rw [hermPart_eq_self hGh]
      rw [heq]; exact hH_meas.comp hG_m
    have hint : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        edgeProductTest k (fun r ↦ smoothedEdgeCount (gaussianEnsemble 2 N p.2) (E₁ r) (E₂ r) η))
        (P.prod μG) :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (edgeProductTest_nonneg k _)]
          exact edgeProductTest_le_one k _)
    rw [MeasureTheory.integral_prod_symm _ hint]
    simp [integral_const, probReal_univ]
  rw [← hΦ0, ← hΦpi]
  exact hmvt.trans_eq (by unfold edgeComparisonConst; dsimp only [D_bound, E_err]; ring)

end EdgeComparisonMain

end ProbabilityTheory
