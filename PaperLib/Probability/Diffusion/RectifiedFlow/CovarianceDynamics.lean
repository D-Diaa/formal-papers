module

public import PaperLib.Probability.Diffusion.RectifiedFlow.Defs
public import PaperLib.Probability.Diffusion.RectifiedFlow.FokkerPlanck
public import PaperLib.Probability.Diffusion.RectifiedFlow.TiltCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Covariance

/-!
# Eldan Covariance Dynamics and Rectified Flow Trace-Cube Bounds

This module proves Eldan's differential equations for the expected posterior covariance
`∫ u, tiltCov P u s ∂(slLaw P s)` at `s > 0` and `s = 0⁺`, their exact reparametrization along the
Rectified Flow channel `rectifiedFlowLaw P t` on `[0, 1)`, the Frobenius norm squared differential
identity and trace-cube lower bound, and an explicit symmetric two-point Rademacher example on
`EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `PaperLib.ProbabilityTheory.hasDerivAt_integral_tiltCov`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_integral_tiltCov_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_integral_trace_tiltCov`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_integral_trace_tiltCov_zero`:
  Eldan's covariance derivative identities on `(0, ∞)` and at `s = 0⁺`.
- `PaperLib.ProbabilityTheory.integral_rectifiedFlowCondCov_eq_slLaw`,
  `PaperLib.ProbabilityTheory.hasDerivAt_integral_rectifiedFlowCondCov`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_integral_rectifiedFlowCondCov_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_integral_trace_rectifiedFlowCondCov`,
  `PaperLib.ProbabilityTheory.hasDerivWithinAt_integral_trace_rectifiedFlowCondCov_zero`:
  Rectified Flow posterior covariance dynamics on `[0, 1)`.
- `PaperLib.ProbabilityTheory.hasDerivAt_integral_frobenius_sq_tiltCov`,
  `PaperLib.ProbabilityTheory.deriv_integral_frobenius_sq_tiltCov_ge`,
  `PaperLib.ProbabilityTheory.hasDerivAt_integral_frobenius_sq_rectifiedFlowCondCov`,
  `PaperLib.ProbabilityTheory.deriv_integral_frobenius_sq_rectifiedFlowCondCov_ge`:
  Frobenius norm squared derivative identities and trace-cube lower bounds.
- `PaperLib.ProbabilityTheory.exists_nontrivial_eldan_covariance_dynamics`:
  explicit symmetric two-point Rademacher example on `EuclideanSpace ℝ (Fin 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Real Topology

namespace PaperLib.ProbabilityTheory

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm (hb.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

private lemma abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma abs_sum_le_card_mul {ι : Type*} [Fintype ι] {f : ι → ℝ} {C : ℝ}
    (h : ∀ k, |f k| ≤ C) : |∑ k : ι, f k| ≤ (Fintype.card ι : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ : ι ↦ C) fun k _ ↦ h k).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

private lemma cont_coord {ι : Type*} (i : ι) : Continuous (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i

private lemma cont_slMap {ι : Type*} [Finite ι] (r : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ r • p.1 + √r • p.2) := by
  have := Fintype.ofFinite ι; fun_prop

private lemma eucCoordPartial_comp_affine {ι : Type*} [Finite ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℝ ι → ℝ} {a z : EuclideanSpace ℝ ι} {c : ℝ} (i : ι)
    (hψ : DifferentiableAt ℝ ψ (a + c • z)) :
    eucCoordPartial i (fun w ↦ ψ (a + c • w)) z = c * eucCoordPartial i ψ (a + c • z) := by
  have := Fintype.ofFinite ι
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ a + c • w)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) z := by
    simpa only [Pi.smul_def, id_eq] using ((hasFDerivAt_id z).const_smul c).const_add a
  rw [eucCoordPartial_def, show (fun w ↦ ψ (a + c • w)) = ψ ∘ fun w ↦ a + c • w from rfl,
    (hψ.hasFDerivAt.comp z hlin).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, eucCoordPartial_def]


section AuxTiltBounds

variable {ι : Type*} [Fintype ι]

private lemma nonneg_of_ae_norm_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) : 0 ≤ R :=
  let ⟨x, hx⟩ := hsupp.exists; (norm_nonneg x).trans hx


private lemma ae_expQuadLinearTilt_of_ae {P : Measure (EuclideanSpace ℝ ι)}
    {p : EuclideanSpace ℝ ι → Prop} (hp : ∀ᵐ x ∂P, p x) (u : EuclideanSpace ℝ ι) (s : ℝ) :
    ∀ᵐ x ∂(expQuadLinearTilt P u s), p x := by
  rw [expQuadLinearTilt_def]
  exact (Measure.ae_le_iff_absolutelyContinuous.mpr (tilted_absolutelyContinuous P _)) hp

private lemma norm_tiltMean_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    ‖tiltMean P u s‖ ≤ R := by
  have := isProbabilityMeasure_expQuadLinearTilt P u hs; rw [tiltMean_def]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (integrable_id_expQuadLinearTilt P u hs).norm (integrable_const R)
      (ae_expQuadLinearTilt_of_ae hsupp u s)).trans_eq (by simp)

private lemma tiltRatio_abs_le_of_bounded {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {h : EuclideanSpace ℝ ι → ℝ} (hh_int : Integrable h P)
    {M : ℝ} (hhM : ∀ᵐ x ∂P, |h x| ≤ M) (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    |tiltRatio P h u s| ≤ M := by
  have := isProbabilityMeasure_expQuadLinearTilt P u hs
  have hmem := ae_expQuadLinearTilt_of_ae hhM u s
  have hint := integrable_of_bounded (show AEStronglyMeasurable h (expQuadLinearTilt P u s) from by
    rw [expQuadLinearTilt_def]
    exact hh_int.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous P _)) hmem
  rw [tiltRatio_eq_integral]
  exact abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hint.abs (integrable_const M) hmem).trans_eq (by simp)

private lemma tiltCov_entry_abs_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    |tiltCov P u s i j| ≤ 4 * R ^ 2 := by
  have hm := norm_tiltMean_le hsupp u hs
  have hb : ∀ᵐ x ∂P, |x i * x j| ≤ R ^ 2 := hsupp.mono fun x hx ↦ by
    rw [sq]; exact abs_mul_le_mul ((PiLp.norm_apply_le x i).trans hx)
      ((PiLp.norm_apply_le x j).trans hx)
  rw [tiltCov_apply_eq_tiltRatio_sub P u hs i j]
  have h1 := tiltRatio_abs_le_of_bounded (integrable_of_bounded (f := fun x ↦ x i * x j)
    ((cont_coord i).mul (cont_coord j)).aestronglyMeasurable hb) hb u hs
  have h2 : |tiltMean P u s i * tiltMean P u s j| ≤ R ^ 2 := by
    rw [sq]; exact abs_mul_le_mul ((PiLp.norm_apply_le _ i).trans hm)
      ((PiLp.norm_apply_le _ j).trans hm)
  nlinarith [abs_sub (tiltRatio P (fun x ↦ x i * x j) u s) (tiltMean P u s i * tiltMean P u s j),
    sq_nonneg R]

end AuxTiltBounds

section TiltCovBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eucCoordPartial_tiltCov_abs_le {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j k : ι) :
    |eucCoordPartial k (fun y ↦ tiltCov P y s i j) u| ≤ 8 * R ^ 3 := by
  let μ := expQuadLinearTilt P u s
  have := isProbabilityMeasure_expQuadLinearTilt P u hs; have hm := norm_tiltMean_le hsupp u hs
  have h_ae : ∀ᵐ x ∂μ, |(x i - tiltMean P u s i) * (x j - tiltMean P u s j) *
      (x k - tiltMean P u s k)| ≤ 8 * R ^ 3 := (ae_expQuadLinearTilt_of_ae hsupp u s).mono
    fun x hx ↦ by
      have hd (a : ι) : |x a - tiltMean P u s a| ≤ 2 * R := by
        have h1 : |x a| ≤ R := (PiLp.norm_apply_le x a).trans hx
        have h2 : |tiltMean P u s a| ≤ R := (PiLp.norm_apply_le _ a).trans hm
        linarith [abs_sub (x a) (tiltMean P u s a)]
      exact (abs_mul_le_mul (abs_mul_le_mul (hd i) (hd j)) (hd k)).trans_eq (by ring)
  have hint_sub (a : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦ x a - tiltMean P u s a) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (integrable_id_expQuadLinearTilt P u hs)).sub
      (integrable_const _)
  rw [eucCoordPartial_tiltCov P u hs i j k]
  exact abs_integral_le_integral_abs.trans <| (integral_mono_ae (integrable_of_bounded
    (((hint_sub i).aestronglyMeasurable.mul (hint_sub j).aestronglyMeasurable).mul
      (hint_sub k).aestronglyMeasurable) h_ae).abs (integrable_const _) h_ae).trans_eq (by simp)


end TiltCovBound

/-! ### Section 3: Eldan's Covariance Derivative Identity (`s > 0` and `s = 0⁺`) -/

section EldanCovarianceDynamics

variable {ι : Type*} [Fintype ι]

private lemma continuous_tiltCov_apply (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) (i j : ι) : Continuous (fun u ↦ tiltCov P u s i j) :=
  Differentiable.continuous fun u ↦ differentiableAt_tiltCov_apply P u hs i j

private lemma continuous_tiltCov (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) : Continuous (fun u ↦ tiltCov P u s) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_tiltCov_apply P hs i j

omit [Fintype ι] in
private lemma continuous_matrix_entry (i j : ι) : Continuous (fun M : Matrix ι ι ℝ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matrix_trace : Continuous (fun M : Matrix ι ι ℝ ↦ M.trace) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_matrix_entry i i

private lemma continuous_matrix_frobenius_sq :
    Continuous (fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, M i j ^ 2) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_matrix_entry i j).pow 2

private lemma continuous_matrix_sq_entry [DecidableEq ι] (i j : ι) :
    Continuous (fun M : Matrix ι ι ℝ ↦ (M ^ 2) i j) := by
  simp_rw [sq, Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦
    (continuous_matrix_entry i k).mul (continuous_matrix_entry k j)

private lemma continuous_matrix_trace_pow3 [DecidableEq ι] :
    Continuous (fun M : Matrix ι ι ℝ ↦ (M ^ 3).trace) :=
  continuous_matrix_trace.comp (continuous_pow 3)

private lemma tiltCov_sq_entry_abs_le [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    |(tiltCov P u s ^ 2) i j| ≤ 16 * (Fintype.card ι : ℝ) * R ^ 4 := by
  rw [sq, Matrix.mul_apply]
  exact (abs_sum_le_card_mul (C := 16 * R ^ 4) fun k ↦
    (abs_mul_le_mul (tiltCov_entry_abs_le hsupp u hs i k)
      (tiltCov_entry_abs_le hsupp u hs k j)).trans_eq (by ring)).trans_eq (by ring)

private lemma coord_mul_poly_bound (i j : ι) (x : EuclideanSpace ℝ ι) :
    |x i * x j| ≤ 1 * (1 + ‖x‖) ^ 2 := by
  rw [one_mul, sq]
  exact abs_mul_le_mul ((PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one))
    ((PiLp.norm_apply_le x j).trans (le_add_of_nonneg_left zero_le_one))

private lemma coord_mul3_poly_bound (i j k : ι) (x : EuclideanSpace ℝ ι) :
    |x i * x j * x k| ≤ 1 * (1 + ‖x‖) ^ 3 := by
  rw [one_mul, pow_succ]
  have h2 := coord_mul_poly_bound i j x; rw [one_mul] at h2
  exact abs_mul_le_mul h2 ((PiLp.norm_apply_le x k).trans (le_add_of_nonneg_left zero_le_one))

private lemma tiltRatio_coord_prod_abs_le {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j k : ι) :
    |tiltRatio P (fun x ↦ x i * x j) u s| ≤ R ^ 2 ∧
    |tiltRatio P (fun x ↦ x i * x j * x k) u s| ≤ R ^ 3 ∧
    |tiltRatio P (fun x ↦ x i * x j * x k * x k) u s| ≤ R ^ 4 := by
  have hstep {f : EuclideanSpace ℝ ι → ℝ} {n : ℕ} (hf : ∀ᵐ x ∂P, |f x| ≤ R ^ n) (a : ι) :
      ∀ᵐ x ∂P, |f x * x a| ≤ R ^ (n + 1) := (hsupp.and hf).mono fun x ⟨hx, hfx⟩ ↦ by
    rw [pow_succ]; exact abs_mul_le_mul hfx ((PiLp.norm_apply_le x a).trans hx)
  have hb2 := hstep (hsupp.mono fun x hx ↦ by
    simpa [pow_one] using (PiLp.norm_apply_le x i).trans hx : ∀ᵐ x ∂P, |x i| ≤ R ^ 1) j
  have hb3 := hstep hb2 k; have hb4 := hstep hb3 k
  exact ⟨tiltRatio_abs_le_of_bounded (integrable_of_bounded (f := fun x ↦ x i * x j)
      ((cont_coord i).mul (cont_coord j)).aestronglyMeasurable hb2) hb2 u hs,
    tiltRatio_abs_le_of_bounded (integrable_of_bounded (f := fun x ↦ x i * x j * x k)
      (((cont_coord i).mul (cont_coord j)).mul (cont_coord k)).aestronglyMeasurable hb3) hb3 u hs,
    tiltRatio_abs_le_of_bounded (integrable_of_bounded (f := fun x ↦ x i * x j * x k * x k)
      ((((cont_coord i).mul (cont_coord j)).mul (cont_coord k)).mul
        (cont_coord k)).aestronglyMeasurable hb4) hb4 u hs⟩

private lemma eucCoordPartial_sq_tiltCov_abs_le [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j k : ι) :
    |eucCoordPartial k (eucCoordPartial k (fun y ↦ tiltCov P y s i j)) u| ≤ 64 * R ^ 4 := by
  let E := EuclideanSpace ℝ ι
  have hm2 : AEStronglyMeasurable (fun x : E ↦ x i * x j) P :=
    ((cont_coord i).mul (cont_coord j)).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun x : E ↦ x i * x j * x k) P :=
    (((cont_coord i).mul (cont_coord j)).mul (cont_coord k)).aestronglyMeasurable
  let Q₂ : E → ℝ := fun y ↦ tiltRatio P (fun x ↦ x i * x j) y s
  let Q₃ : E → ℝ := fun y ↦ tiltRatio P (fun x ↦ x i * x j * x k) y s
  let M : ι → E → ℝ := fun a y ↦ tiltMean P y s a
  have hQ₂_d (y : E) := differentiableAt_tiltRatio P y hs hm2 zero_le_one (coord_mul_poly_bound i j)
  have hQ₃_d (y : E) :=
    differentiableAt_tiltRatio P y hs hm3 zero_le_one (coord_mul3_poly_bound i j k)
  have hM_d (a : ι) (y : E) := differentiableAt_tiltMean_apply P y hs a
  have hC_d (a b : ι) (y : E) := differentiableAt_tiltCov_apply P y hs a b
  rw [show eucCoordPartial k (fun y ↦ tiltCov P y s i j) = fun y ↦
        (Q₃ y - Q₂ y * M k y) - (tiltCov P y s i k * M j y + M i y * tiltCov P y s j k) from
      funext fun y ↦ by
        rw [show (fun z ↦ tiltCov P z s i j) = fun z ↦ Q₂ z - M i z * M j z from
            funext fun z ↦ tiltCov_apply_eq_tiltRatio_sub P z hs i j,
          eucCoordPartial_sub k (hQ₂_d y) ((hM_d i y).fun_mul (hM_d j y)),
          eucCoordPartial_mul k (hM_d i y) (hM_d j y),
          eucCoordPartial_tiltRatio P y hs hm2 zero_le_one (coord_mul_poly_bound i j) k,
          eucCoordPartial_tiltMean P y hs i k, eucCoordPartial_tiltMean P y hs j k],
    eucCoordPartial_sub k ((hQ₃_d u).fun_sub ((hQ₂_d u).fun_mul (hM_d k u)))
      (((hC_d i k u).fun_mul (hM_d j u)).fun_add ((hM_d i u).fun_mul (hC_d j k u))),
    eucCoordPartial_sub k (hQ₃_d u) ((hQ₂_d u).fun_mul (hM_d k u)),
    eucCoordPartial_add k ((hC_d i k u).fun_mul (hM_d j u)) ((hM_d i u).fun_mul (hC_d j k u)),
    eucCoordPartial_mul k (hQ₂_d u) (hM_d k u), eucCoordPartial_mul k (hC_d i k u) (hM_d j u),
    eucCoordPartial_mul k (hM_d i u) (hC_d j k u),
    eucCoordPartial_tiltRatio P u hs hm3 zero_le_one (coord_mul3_poly_bound i j k) k,
    eucCoordPartial_tiltRatio P u hs hm2 zero_le_one (coord_mul_poly_bound i j) k,
    eucCoordPartial_tiltMean P u hs k k, eucCoordPartial_tiltMean P u hs j k,
    eucCoordPartial_tiltMean P u hs i k]
  obtain ⟨hq2, hq3, hq4⟩ := tiltRatio_coord_prod_abs_le hsupp u hs i j k
  have hm_a (a : ι) : |M a u| ≤ R := (PiLp.norm_apply_le _ a).trans (norm_tiltMean_le hsupp u hs)
  have hc_ab (a b : ι) := tiltCov_entry_abs_le hsupp u hs a b
  have hcp_ab (a b : ι) := eucCoordPartial_tiltCov_abs_le hsupp u hs a b k
  have hab {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
    (abs_add_le a b).trans (add_le_add ha hb)
  have hsb {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
    (abs_sub a b).trans (add_le_add ha hb)
  refine (hsb (hsb (hsb hq4 (abs_mul_le_mul hq3 (hm_a k)))
      (hab (abs_mul_le_mul (hsb hq3 (abs_mul_le_mul hq2 (hm_a k))) (hm_a k))
        (abs_mul_le_mul hq2 (hc_ab k k))))
    (hab (hab (abs_mul_le_mul (hcp_ab i k) (hm_a j)) (abs_mul_le_mul (hc_ab i k) (hc_ab j k)))
      (hab (abs_mul_le_mul (hc_ab i k) (hc_ab j k))
        (abs_mul_le_mul (hm_a i) (hcp_ab j k))))).trans ?_
  nlinarith [sq_nonneg (R ^ 2)]

private lemma deriv_tiltCov_abs_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) (i j : ι) :
    |deriv (fun r ↦ tiltCov P u r i j) s| ≤ 56 * (Fintype.card ι : ℝ) * R ^ 4 := by
  classical
  have hgen := generator_tiltCov_apply P u hs i j
  rw [show deriv (fun r ↦ tiltCov P u r i j) s = -((tiltCov P u s ^ 2) i j +
      ⟪tiltMean P u s, ∇ (fun y ↦ tiltCov P y s i j) u⟫_ℝ +
      (1 / 2) * laplacian (fun y ↦ tiltCov P y s i j) u) by linarith, abs_neg]
  have h1 := tiltCov_sq_entry_abs_le hsupp u hs i j
  have h2 : |⟪tiltMean P u s, ∇ (fun y ↦ tiltCov P y s i j) u⟫_ℝ| ≤
      8 * (Fintype.card ι : ℝ) * R ^ 4 := by
    rw [inner_gradient_eq_sum_eucCoordPartial]
    exact (abs_sum_le_card_mul (C := 8 * R ^ 4) fun k ↦
      (abs_mul_le_mul ((PiLp.norm_apply_le _ k).trans (norm_tiltMean_le hsupp u hs))
        (eucCoordPartial_tiltCov_abs_le hsupp u hs i j k)).trans_eq (by ring)).trans_eq (by ring)
  have h3 : |(1 / 2) * laplacian (fun y ↦ tiltCov P y s i j) u| ≤
      32 * (Fintype.card ι : ℝ) * R ^ 4 := by
    rw [laplacian_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith
      [(abs_sum_le_card_mul fun k ↦ eucCoordPartial_sq_tiltCov_abs_le hsupp u hs i j k).trans_eq
      (by ring : (Fintype.card ι : ℝ) * (64 * R ^ 4) = 64 * (Fintype.card ι : ℝ) * R ^ 4)]
  linarith [abs_add_le
      ((tiltCov P u s ^ 2) i j + ⟪tiltMean P u s, ∇ (fun y ↦ tiltCov P y s i j) u⟫_ℝ)
      ((1 / 2) * laplacian (fun y ↦ tiltCov P y s i j) u),
    abs_add_le ((tiltCov P u s ^ 2) i j) (⟪tiltMean P u s, ∇ (fun y ↦ tiltCov P y s i j) u⟫_ℝ)]

/-- **Eldan's covariance derivative identity (`s > 0`)**: for bounded-support `P` and `s > 0`,
`d/ds ∫ u, tiltCov P u s i j ∂(slLaw P s) = -∫ u, (tiltCov P u s ^ 2) i j ∂(slLaw P s)`. -/
theorem hasDerivAt_integral_tiltCov [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) (i j : ι) :
    HasDerivAt (fun r ↦ ∫ u, tiltCov P u r i j ∂(slLaw P r))
      (-(∫ u, (tiltCov P u s ^ 2) i j ∂(slLaw P s))) s := by
  have hR := nonneg_of_ae_norm_le hsupp
  let M : ℝ := 8 * R ^ 3 + 64 * R ^ 4 + 56 * (Fintype.card ι : ℝ) * R ^ 4
  simp_rw [← slExpectation_def (g := fun u r ↦ tiltCov P u r i j)]
  refine (hasDerivAt_slExpectation hsupp (fun u r ↦ tiltCov P u r i j) hs
    (fun r hr u ↦ differentiableAt_tiltCov_apply P u (lt_trans (by linarith) hr.1) i j)
    (fun k u ↦ differentiableAt_eucCoordPartial_tiltCov P u hs i j k)
    (fun u r hr ↦ (differentiableAt_tiltCov_time P u (lt_trans (by linarith) hr.1) i j).hasDerivAt)
    (M := M)
    (fun u r hr ↦ (deriv_tiltCov_abs_le hsupp u (lt_trans (by linarith) hr.1) i j).trans
      (le_add_of_nonneg_left (by positivity)))
    (fun u k ↦ (eucCoordPartial_tiltCov_abs_le hsupp u hs i j k).trans (by
      have : 0 ≤ 64 * R ^ 4 + 56 * (Fintype.card ι : ℝ) * R ^ 4 := by positivity
      dsimp only [M]; linarith))
    (fun u k ↦ (eucCoordPartial_sq_tiltCov_abs_le hsupp u hs i j k).trans (by
      have : 0 ≤ 8 * R ^ 3 + 56 * (Fintype.card ι : ℝ) * R ^ 4 := by positivity
      dsimp only [M]; linarith))).congr_deriv ?_
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun u ↦ generator_tiltCov_apply P u hs i j)

private lemma tendsto_tiltRatio_zero {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : Continuous h) {C : ℝ}
    (hh_bound : ∀ᵐ x ∂P, |h x| ≤ C) :
    Tendsto (fun r ↦ tiltRatio P h (r • p.1 + √r • p.2) r) (𝓝[>] 0) (𝓝 (∫ x, h x ∂P)) := by
  let E := EuclideanSpace ℝ ι
  let u : ℝ → E := fun r ↦ r • p.1 + √r • p.2
  have h_unnorm {f : E → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ᵐ x ∂P, |f x| ≤ B) :
      Tendsto (fun r ↦ tiltUnnorm P f (u r) r) (𝓝[>] 0) (𝓝 (∫ x, f x ∂P)) := by
    simp_rw [tiltUnnorm_def]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : E ↦ B * Real.exp ((‖p.1‖ + ‖p.2‖) * R))
      (Eventually.of_forall fun r ↦ (hf.mul (Real.continuous_exp.comp
        (continuous_expQuadLinearWeight (u r) r))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦
        (hsupp.and hB).mono fun x ⟨hx, hfx⟩ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          refine mul_le_mul hfx (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            ((abs_nonneg _).trans hfx)
          rw [expQuadLinearWeight_def]
          have hur : ‖u r‖ ≤ ‖p.1‖ + ‖p.2‖ := (norm_add_le _ _).trans <| by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1.le,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            nlinarith [show √r ≤ 1 by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr.2.le,
              norm_nonneg p.1, norm_nonneg p.2, hr.2]
          have h1 := (real_inner_le_norm (u r) x).trans
            (mul_le_mul hur hx (norm_nonneg x) (by positivity))
          have hr0 : 0 < r := hr.1
          linarith [show 0 ≤ (r / 2) * ‖x‖ ^ 2 by positivity])
      (integrable_const _) (ae_of_all P fun x ↦ by
        have hc : Continuous fun r : ℝ ↦ Real.exp (⟪u r, x⟫_ℝ - (r / 2) * ‖x‖ ^ 2) := by
          dsimp only [u]; fun_prop
        have ht : Tendsto (fun r ↦ Real.exp (expQuadLinearWeight (u r) r x)) (𝓝[>] 0) (𝓝 1) := by
          simpa [expQuadLinearWeight_def, u] using
            (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [mul_one] using tendsto_const_nhds.mul ht)
  have hden : Tendsto (fun r ↦ expQuadPartition P (u r) r) (𝓝[>] 0) (𝓝 1) := by
    simpa [expQuadPartition_def, tiltUnnorm_def] using
      h_unnorm (f := fun _ ↦ (1 : ℝ)) continuous_const (B := 1) (ae_of_all _ fun _ ↦ by norm_num)
  simp_rw [tiltRatio_def]
  simpa only [Pi.div_def, div_one] using (h_unnorm hh_cont hh_bound).div hden one_ne_zero

private lemma tendsto_tiltCov_zero {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i j : ι) :
    Tendsto (fun r ↦ tiltCov P (r • p.1 + √r • p.2) r i j) (𝓝[>] 0)
      (𝓝 (TauCeti.covMatrix P i j)) := by
  have hmemLp (a : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x a) 2 P :=
    (memLp_const R).mono' (cont_coord a).aestronglyMeasurable
      (hsupp.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le x a).trans hx)
  rw [show TauCeti.covMatrix P i j = (∫ x, x i * x j ∂P) - (∫ x, x i ∂P) * (∫ x, x j ∂P) from by
      rw [TauCeti.covMatrix_apply, covariance_eq_sub (hmemLp i) (hmemLp j)]; rfl,
    tendsto_congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [tiltCov_apply_eq_tiltRatio_sub P _ hr i j, tiltMean_apply_eq_tiltRatio P _ hr i,
        tiltMean_apply_eq_tiltRatio P _ hr j] : (fun r ↦ tiltCov P (r • p.1 + √r • p.2) r i j)
        =ᶠ[𝓝[>] 0] _)]
  exact (tendsto_tiltRatio_zero hsupp p (h := fun x ↦ x i * x j) ((cont_coord i).mul (cont_coord j))
    (C := R ^ 2) (hsupp.mono fun x hx ↦ by
      rw [sq]; exact abs_mul_le_mul ((PiLp.norm_apply_le x i).trans hx)
        ((PiLp.norm_apply_le x j).trans hx))).sub
    ((tendsto_tiltRatio_zero hsupp p (cont_coord i) (C := R)
      (hsupp.mono fun x hx ↦ (PiLp.norm_apply_le x i).trans hx)).mul
      (tendsto_tiltRatio_zero hsupp p (cont_coord j) (C := R)
        (hsupp.mono fun x hx ↦ (PiLp.norm_apply_le x j).trans hx)))

private lemma tendsto_integral_comp_tiltCov_zero {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    {Φ : Matrix ι ι ℝ → ℝ} (hΦ : Continuous Φ) {C : ℝ}
    (hC : ∀ u r, 0 < r → |Φ (tiltCov P u r)| ≤ C) :
    Tendsto (fun r ↦ ∫ u, Φ (tiltCov P u r) ∂(slLaw P r)) (𝓝[>] 0)
      (𝓝 (Φ (TauCeti.covMatrix P))) := by
  let E := EuclideanSpace ℝ ι
  rw [show (fun r ↦ ∫ u, Φ (tiltCov P u r) ∂(slLaw P r)) =
      fun r ↦ slExpectation P (fun u t ↦ Φ (tiltCov P u t)) r from
    funext fun r ↦ (slExpectation_def P (fun u t ↦ Φ (tiltCov P u t)) r).symm]
  rw [tendsto_congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦
    slExpectation_eq_integral_prod P (fun u t ↦ Φ (tiltCov P u t)) r
      (hΦ.comp (continuous_tiltCov P hr)).aestronglyMeasurable)]
  simpa only [integral_const, probReal_univ, one_smul] using
    tendsto_integral_filter_of_dominated_convergence
      (F := fun r (p : E × E) ↦ Φ (tiltCov P (r • p.1 + √r • p.2) r))
      (μ := P.prod (stdGaussian E)) (fun _ : E × E ↦ C)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦
        ((hΦ.comp (continuous_tiltCov P hr)).comp (cont_slMap r)).aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hC _ r hr)
      (integrable_const C)
      (ae_of_all _ fun p ↦ hΦ.continuousAt.tendsto.comp <|
        tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tendsto_tiltCov_zero hsupp p a b)

/-- **Eldan's covariance right-derivative at `s = 0`**: for any bounded-support probability
measure `P`, the right-derivative of `r ↦ ∫ u, tiltCov P u r i j ∂(slLaw P r)` at `0` equals
`-((TauCeti.covMatrix P ^ 2) i j)`. -/
theorem hasDerivWithinAt_integral_tiltCov_zero [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (i j : ι) :
    HasDerivWithinAt (fun r ↦ ∫ u, tiltCov P u r i j ∂(slLaw P r))
      (-((TauCeti.covMatrix P ^ 2) i j)) (Ici 0) 0 := by
  let F : ℝ → ℝ := fun r ↦ ∫ u, tiltCov P u r i j ∂(slLaw P r)
  let G : ℝ → ℝ := fun r ↦ -(∫ u, (tiltCov P u r ^ 2) i j ∂(slLaw P r))
  have hIci_diff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    rw [show F 0 = TauCeti.covMatrix P i j by
      simp only [F, slLaw_zero, integral_dirac, tiltCov_def, expQuadLinearTilt_zero_zero]]
    exact tendsto_integral_comp_tiltCov_zero hsupp (continuous_matrix_entry i j)
      (fun u _ hr ↦ tiltCov_entry_abs_le hsupp u hr i j)
  rw [hasDerivWithinAt_iff_tendsto_slope, hIci_diff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_integral_comp_tiltCov_zero hsupp (continuous_matrix_sq_entry i j)
      (fun u _ hr ↦ tiltCov_sq_entry_abs_le hsupp u hr i j)).neg) ε hε
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun r hr ↦ ?_
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F G hr.1 (fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (continuousWithinAt_sdiff_self.mp (by rw [hIci_diff]; exact hF_tend)).mono
        Icc_subset_Ici_self
    · exact (hasDerivAt_integral_tiltCov hsupp hx_pos i j).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_integral_tiltCov hsupp hx.1 i j)
  rw [slope_def_field]; change dist ((F r - F 0) / (r - 0)) _ < ε; rw [← hc_eq]
  exact hδ hc_mem.1 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; exact hc_mem.2.trans hr.2)

private lemma trace_sq_of_isHermitian [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i : ι, (A ^ 2) i i = ∑ i : ι, ∑ j : ι, A i j ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [sq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(Matrix.isHermitian_iff_isSymm.mp hA).apply i j, sq]

/-- **Eldan's trace covariance derivative (`s > 0`)**:
`d/ds ∫ u, (tiltCov P u s).trace ∂(slLaw P s) = -∫ u, ‖tiltCov P u s‖_F^2 ∂(slLaw P s)`. -/
theorem hasDerivAt_integral_trace_tiltCov {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ∫ u, (tiltCov P u r).trace ∂(slLaw P r))
      (-(∫ u, ∑ i : ι, ∑ j : ι, (tiltCov P u s i j) ^ 2 ∂(slLaw P s))) s := by
  classical
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivAt_integral_tiltCov hsupp hs i i).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp_rw [Matrix.trace, Matrix.diag_apply]
      exact integral_finsetSum _ fun i _ ↦ integrable_of_bounded
        (continuous_tiltCov_apply P hr i i).aestronglyMeasurable
        (ae_of_all _ fun u ↦ tiltCov_entry_abs_le hsupp u hr i i)).congr_deriv ?_
  have hint_sq (i : ι) : Integrable (fun u ↦ (tiltCov P u s ^ 2) i i) (slLaw P s) :=
    integrable_of_bounded
      ((continuous_matrix_sq_entry i i).comp (continuous_tiltCov P hs)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ tiltCov_sq_entry_abs_le hsupp u hs i i)
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_sq i]
  exact congrArg Neg.neg <| integral_congr_ae (ae_of_all _ fun u ↦
    trace_sq_of_isHermitian (isHermitian_tiltCov P u s))

/-- **Eldan's trace covariance right-derivative at `s = 0`**:
the right-derivative of `r ↦ ∫ u, (tiltCov P u r).trace ∂(slLaw P r)` at `0` equals
`-∑ i, ∑ j, (TauCeti.covMatrix P i j) ^ 2`. -/
theorem hasDerivWithinAt_integral_trace_tiltCov_zero {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) :
    HasDerivWithinAt (fun r ↦ ∫ u, (tiltCov P u r).trace ∂(slLaw P r))
      (-(∑ i : ι, ∑ j : ι, (TauCeti.covMatrix P i j) ^ 2)) (Ici 0) 0 := by
  classical
  have heq : EqOn (fun r ↦ ∫ u, (tiltCov P u r).trace ∂(slLaw P r))
      (fun r ↦ ∑ i : ι, ∫ u, tiltCov P u r i i ∂(slLaw P r)) (Ici 0) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp only [slLaw_zero, integral_dirac, Matrix.trace, Matrix.diag_apply]
    · simp_rw [Matrix.trace, Matrix.diag_apply]
      exact integral_finsetSum _ fun i _ ↦ integrable_of_bounded
        (continuous_tiltCov_apply P hr_pos i i).aestronglyMeasurable
        (ae_of_all _ fun u ↦ tiltCov_entry_abs_le hsupp u hr_pos i i)
  refine ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivWithinAt_integral_tiltCov_zero hsupp i i).congr heq
      (heq (le_rfl : (0 : ℝ) ∈ Ici 0))).congr_deriv ?_
  rw [Finset.sum_neg_distrib, trace_sq_of_isHermitian (TauCeti.isHermitian_covMatrix P)]

end EldanCovarianceDynamics

/-! ### Section 4: Rectified Flow Reparametrization -/

section RectifiedFlowReparametrization

private lemma map_smul_rectifiedFlowLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    (rectifiedFlowLaw P t).map (fun x ↦ (t / (1 - t) ^ 2) • x) =
      slLaw P (t ^ 2 / (1 - t) ^ 2) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  rw [rectifiedFlowLaw_def, slLaw_def,
    Measure.map_map (by fun_prop) (measurable_rectifiedFlowInterp t)]
  congr 1; ext p i
  simp only [Function.comp_apply, rectifiedFlowInterp_def, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [← div_pow, Real.sqrt_sq (div_nonneg ht₀.le h1t.le)]; field_simp [h1t.ne']

private lemma integral_comp_rectifiedFlowCondCov_eq_slLaw {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Continuous F) :
    ∫ x, F (rectifiedFlowCondCov P t x) ∂(rectifiedFlowLaw P t) =
      ∫ u, F (tiltCov P u (t ^ 2 / (1 - t) ^ 2)) ∂(slLaw P (t ^ 2 / (1 - t) ^ 2)) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simp [rectifiedFlowCondCov_zero, tiltCov_def, expQuadLinearTilt_zero_zero]
  · have hs : 0 < t ^ 2 / (1 - t) ^ 2 :=
      div_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos (sub_pos.mpr ht₁))
    rw [← map_smul_rectifiedFlowLaw P ht_pos ht₁,
      integral_map (f := fun u ↦ F (tiltCov P u (t ^ 2 / (1 - t) ^ 2)))
        (show Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
          (t / (1 - t) ^ 2) • x) by fun_prop).aemeasurable
        (hF.comp (continuous_tiltCov P hs)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg F <| by
      rw [rectifiedFlowCondCov_def, rectifiedFlowPosterior_eq_expQuadLinearTilt P ht_pos ht₁ x,
        tiltCov_def])

/-- Bridge identity between Rectified Flow posterior covariance expectation and stochastic
localization covariance expectation for `t ∈ [0, 1)`. -/
theorem integral_rectifiedFlowCondCov_eq_slLaw {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (i j : Fin d) :
    ∫ x, rectifiedFlowCondCov P t x i j ∂(rectifiedFlowLaw P t) =
      ∫ u, tiltCov P u (t ^ 2 / (1 - t) ^ 2) i j ∂(slLaw P (t ^ 2 / (1 - t) ^ 2)) :=
  integral_comp_rectifiedFlowCondCov_eq_slLaw P ht₀ ht₁ (continuous_matrix_entry i j)

private lemma hasDerivAt_rfTimeScale {t : ℝ} (ht₁ : t < 1) :
    HasDerivAt (fun r : ℝ ↦ r ^ 2 / (1 - r) ^ 2) (2 * t / (1 - t) ^ 3) t := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht₁).ne'
  refine ((by simpa [pow_one] using hasDerivAt_pow 2 t :
      HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t).div
    (by simpa [pow_one] using ((hasDerivAt_id t).const_sub 1).fun_pow 2 :
      HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) (2 * (1 - t) * (-1)) t)
    (pow_ne_zero 2 h1t)).congr_deriv ?_
  field_simp [h1t]; ring

private lemma hasDerivAt_rf_of_tiltCov {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Continuous F)
    {t D : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : HasDerivAt (fun r ↦ ∫ u, F (tiltCov P u r) ∂(slLaw P r)) D (t ^ 2 / (1 - t) ^ 2)) :
    HasDerivAt (fun r ↦ ∫ x, F (rectifiedFlowCondCov P r x) ∂(rectifiedFlowLaw P r))
      (D * (2 * t / (1 - t) ^ 3)) t :=
  (h.comp t (hasDerivAt_rfTimeScale ht₁)).congr_of_eventuallyEq <| by
    filter_upwards [Ioo_mem_nhds ht₀ ht₁] with r hr
    exact integral_comp_rectifiedFlowCondCov_eq_slLaw P hr.1.le hr.2 hF

private lemma hasDerivWithinAt_rf_zero_of_tiltCov {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Continuous F) {D : ℝ}
    (h0 : HasDerivWithinAt (fun r ↦ ∫ u, F (tiltCov P u r) ∂(slLaw P r)) D (Ici 0) 0) :
    HasDerivWithinAt (fun r ↦ ∫ x, F (rectifiedFlowCondCov P r x) ∂(rectifiedFlowLaw P r))
      0 (Ici 0) 0 := by
  have hφ0 : HasDerivWithinAt (fun r : ℝ ↦ r ^ 2 / (1 - r) ^ 2) 0 (Ico 0 1) 0 := by
    simpa using (hasDerivAt_rfTimeScale (t := 0) zero_lt_one).hasDerivWithinAt
  have h0' : HasDerivWithinAt (fun r ↦ ∫ u, F (tiltCov P u r) ∂(slLaw P r)) D
      (Ici 0) ((0 : ℝ) ^ 2 / (1 - 0) ^ 2) := by
    simpa only [show (0 : ℝ) ^ 2 / (1 - 0) ^ 2 = 0 by norm_num] using h0
  exact (((h0'.comp 0 hφ0 (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))).congr_deriv
      (mul_zero D)).congr (fun r hr ↦ integral_comp_rectifiedFlowCondCov_eq_slLaw P hr.1 hr.2 hF)
    (integral_comp_rectifiedFlowCondCov_eq_slLaw P le_rfl zero_lt_one hF)).mono_of_mem_nhdsWithin
    (Ico_mem_nhdsGE zero_lt_one)

/-- **Rectified Flow covariance derivative on `(0, 1)`**: for bounded-support `P` and `t ∈ (0, 1)`,
`d/dt E[Cov_{1|t}(X_t)_{ij}] = -(2 t / (1 - t)^3) E[(Cov_{1|t}(X_t)^2)_{ij}]`. -/
theorem hasDerivAt_integral_rectifiedFlowCondCov {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (i j : Fin d) :
    HasDerivAt (fun r ↦ ∫ x, rectifiedFlowCondCov P r x i j ∂(rectifiedFlowLaw P r))
      (-(2 * t / (1 - t) ^ 3) *
        ∫ x, (rectifiedFlowCondCov P t x ^ 2) i j ∂(rectifiedFlowLaw P t)) t := by
  refine (hasDerivAt_rf_of_tiltCov P (continuous_matrix_entry i j) ht₀ ht₁
    (hasDerivAt_integral_tiltCov hsupp
      (div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos (sub_pos.mpr ht₁))) i j)).congr_deriv ?_
  rw [integral_comp_rectifiedFlowCondCov_eq_slLaw P ht₀.le ht₁ (continuous_matrix_sq_entry i j)]
  ring

/-- **Rectified Flow covariance right-derivative at `t = 0`**: vanishes identically. -/
theorem hasDerivWithinAt_integral_rectifiedFlowCondCov_zero {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (i j : Fin d) :
    HasDerivWithinAt (fun r ↦ ∫ x, rectifiedFlowCondCov P r x i j ∂(rectifiedFlowLaw P r))
      0 (Ici 0) 0 :=
  hasDerivWithinAt_rf_zero_of_tiltCov P (continuous_matrix_entry i j)
    (hasDerivWithinAt_integral_tiltCov_zero hsupp i j)

/-- **Rectified Flow trace covariance derivative on `(0, 1)`**:
`d/dt E[tr(Cov_{1|t}(X_t))] = -(2 t / (1 - t)^3) E[‖Cov_{1|t}(X_t)‖_F^2]`. -/
theorem hasDerivAt_integral_trace_rectifiedFlowCondCov {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun r ↦ ∫ x, (rectifiedFlowCondCov P r x).trace ∂(rectifiedFlowLaw P r))
      (-(2 * t / (1 - t) ^ 3) *
        ∫ x, ∑ i : Fin d, ∑ j : Fin d, (rectifiedFlowCondCov P t x i j) ^ 2
          ∂(rectifiedFlowLaw P t)) t := by
  refine (hasDerivAt_rf_of_tiltCov P continuous_matrix_trace ht₀ ht₁
    (hasDerivAt_integral_trace_tiltCov hsupp
      (div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos (sub_pos.mpr ht₁))))).congr_deriv ?_
  rw [integral_comp_rectifiedFlowCondCov_eq_slLaw P ht₀.le ht₁ continuous_matrix_frobenius_sq]
  ring

/-- **Rectified Flow trace covariance right-derivative at `t = 0`**: vanishes identically. -/
theorem hasDerivWithinAt_integral_trace_rectifiedFlowCondCov_zero {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) :
    HasDerivWithinAt (fun r ↦ ∫ x, (rectifiedFlowCondCov P r x).trace ∂(rectifiedFlowLaw P r))
      0 (Ici 0) 0 :=
  hasDerivWithinAt_rf_zero_of_tiltCov P continuous_matrix_trace
    (hasDerivWithinAt_integral_trace_tiltCov_zero hsupp)

end RectifiedFlowReparametrization

/-! ### Section 5: Frobenius Norm Squared Differential Identity and Trace-Cube Inequality -/

section FrobeniusDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasDerivAt_integral_tiltCov_sq {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) (i j : ι) :
    HasDerivAt (fun r ↦ ∫ u, (tiltCov P u r i j) ^ 2 ∂(slLaw P r))
      (∫ u, (-2 * tiltCov P u s i j * (tiltCov P u s ^ 2) i j +
        ∑ k : ι, (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2) ∂(slLaw P s)) s := by
  let E := EuclideanSpace ℝ ι
  let f : E → ℝ → ℝ := fun u r ↦ tiltCov P u r i j
  have hR := nonneg_of_ae_norm_le hsupp
  have hf_u (r : ℝ) (hr : 0 < r) (u : E) := differentiableAt_tiltCov_apply P u hr i j
  have hf_uu (k : ι) (u : E) := differentiableAt_eucCoordPartial_tiltCov P u hs i j k
  have hf_t (u : E) (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (f u) r :=
    differentiableAt_tiltCov_time P u hr i j
  have hcp_sq (r : ℝ) (hr : 0 < r) (k : ι) (u : E) :
      eucCoordPartial k (fun y ↦ f y r ^ 2) u =
        2 * f u r * eucCoordPartial k (fun y ↦ f y r) u := by
    rw [show (fun y ↦ f y r ^ 2) = fun y ↦ f y r * f y r from funext fun y ↦ sq _,
      eucCoordPartial_mul k (hf_u r hr u) (hf_u r hr u)]; ring
  have hcp2_sq (k : ι) (u : E) :
      eucCoordPartial k (eucCoordPartial k (fun y ↦ f y s ^ 2)) u =
        2 * (eucCoordPartial k (fun y ↦ f y s) u) ^ 2 +
          2 * f u s * eucCoordPartial k (eucCoordPartial k (fun y ↦ f y s)) u := by
    rw [show eucCoordPartial k (fun y ↦ f y s ^ 2) =
        fun y ↦ 2 * f y s * eucCoordPartial k (fun z ↦ f z s) y from funext (hcp_sq s hs k),
      eucCoordPartial_mul k ((hf_u s hs u).const_mul 2) (hf_uu k u),
      eucCoordPartial_const_mul k 2 (hf_u s hs u)]; ring
  have hdt_sq (u : E) (r : ℝ) (hr : 0 < r) :
      deriv (fun t ↦ f u t ^ 2) r = 2 * f u r * deriv (f u) r := by
    simpa [pow_one, mul_comm, mul_assoc] using ((hf_t u r hr).hasDerivAt.fun_pow 2).deriv
  have h2m {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |2 * a * b| ≤ 2 * A * B := by
    rw [mul_assoc, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_mul ha hb) zero_le_two
  let M : ℝ := 448 * (Fintype.card ι : ℝ) * R ^ 6 + 64 * R ^ 5 + 640 * R ^ 6
  rw [show (fun r ↦ ∫ u, (tiltCov P u r i j) ^ 2 ∂(slLaw P r)) =
      fun r ↦ slExpectation P (fun u r ↦ f u r ^ 2) r from
    funext fun r ↦ (slExpectation_def P (fun u r ↦ f u r ^ 2) r).symm]
  refine (hasDerivAt_slExpectation hsupp (fun u r ↦ f u r ^ 2) hs
    (fun r hr u ↦ (hf_u r (lt_trans (by linarith) hr.1) u).fun_pow 2)
    (fun k u ↦ by
      rw [show (fun y ↦ eucCoordPartial k (fun z ↦ f z s ^ 2) y) =
          fun y ↦ 2 * f y s * eucCoordPartial k (fun z ↦ f z s) y from funext (hcp_sq s hs k)]
      exact ((hf_u s hs u).const_mul 2).fun_mul (hf_uu k u))
    (fun u r hr ↦ ((hf_t u r (lt_trans (by linarith) hr.1)).fun_pow 2).hasDerivAt) (M := M)
    (fun u r hr ↦ by
      have hrp : 0 < r := lt_trans (by linarith) hr.1
      have := h2m (tiltCov_entry_abs_le hsupp u hrp i j) (deriv_tiltCov_abs_le hsupp u hrp i j)
      rw [hdt_sq u r hrp]; dsimp only [M]
      nlinarith [show 0 ≤ R ^ 5 by positivity, show 0 ≤ R ^ 6 by positivity])
    (fun u k ↦ by
      have := h2m (tiltCov_entry_abs_le hsupp u hs i j)
        (eucCoordPartial_tiltCov_abs_le hsupp u hs i j k)
      rw [hcp_sq s hs k u]; dsimp only [M]
      nlinarith [show 0 ≤ (Fintype.card ι : ℝ) * R ^ 6 by positivity, show 0 ≤ R ^ 6 by positivity])
    (fun u k ↦ by
      rw [hcp2_sq k u]
      have h1 : |2 * (eucCoordPartial k (fun y ↦ f y s) u) ^ 2| ≤ 128 * R ^ 6 := by
        rw [abs_mul, abs_of_nonneg zero_le_two, abs_pow]
        nlinarith
          [pow_le_pow_left₀ (abs_nonneg _) (eucCoordPartial_tiltCov_abs_le hsupp u hs i j k) 2]
      have h2 := h2m (tiltCov_entry_abs_le hsupp u hs i j)
        (eucCoordPartial_sq_tiltCov_abs_le hsupp u hs i j k)
      dsimp only [M]
      nlinarith [abs_add_le (2 * (eucCoordPartial k (fun y ↦ f y s) u) ^ 2)
        (2 * f u s * eucCoordPartial k (eucCoordPartial k (fun y ↦ f y s)) u),
        show 0 ≤ (Fintype.card ι : ℝ) * R ^ 6 by positivity, show 0 ≤ R ^ 5 by positivity])
    ).congr_deriv (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only; rw [hdt_sq u s hs, inner_gradient_eq_sum_eucCoordPartial, laplacian_def]
  simp_rw [hcp_sq s hs, hcp2_sq, Finset.sum_add_distrib]
  rw [show ∑ k : ι, tiltMean P u s k * (2 * f u s * eucCoordPartial k (fun y ↦ f y s) u) =
        2 * f u s * ⟪tiltMean P u s, ∇ (fun y ↦ f y s) u⟫_ℝ from by
      rw [inner_gradient_eq_sum_eucCoordPartial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (1 / 2) * (∑ k : ι, 2 * (eucCoordPartial k (fun y ↦ f y s) u) ^ 2 +
          ∑ k : ι, 2 * f u s * eucCoordPartial k (eucCoordPartial k (fun y ↦ f y s)) u) =
        (∑ k : ι, (eucCoordPartial k (fun y ↦ f y s) u) ^ 2) +
          2 * f u s * ((1 / 2) * laplacian (fun y ↦ f y s) u) from by
      rw [laplacian_def, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]; ring]
  have hgen : deriv (f u) s + ⟪tiltMean P u s, ∇ (fun y ↦ f y s) u⟫_ℝ +
      (1 / 2) * laplacian (fun y ↦ f y s) u = -(tiltCov P u s ^ 2) i j :=
    generator_tiltCov_apply P u hs i j
  linear_combination (2 * f u s) * hgen

private lemma integrable_eucCoordPartial_tiltCov_sq {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (i j k : ι) :
    Integrable (fun u ↦ (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2) (slLaw P s) :=
  integrable_of_bounded (C := 64 * R ^ 6)
    ((Differentiable.continuous fun u ↦
      differentiableAt_eucCoordPartial_tiltCov P u hs i j k).pow 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _)
        (eucCoordPartial_tiltCov_abs_le hsupp u hs i j k) 2).trans_eq (by ring))

/-- **Frobenius norm squared derivative identity for `tiltCov` (`s > 0`)**:
`d/ds E[‖tiltCov‖_F^2] = E[-2 tr(tiltCov^3) + ∑_{i,j,k} (∂_{u_k} tiltCov_{ij})^2]`. -/
theorem hasDerivAt_integral_frobenius_sq_tiltCov {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ∫ u, ∑ i : ι, ∑ j : ι, (tiltCov P u r i j) ^ 2 ∂(slLaw P r))
      (∫ u, (-2 * (tiltCov P u s ^ 3).trace +
        ∑ i : ι, ∑ j : ι, ∑ k : ι, (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2)
        ∂(slLaw P s)) s := by
  have hint_sq (r : ℝ) (hr : 0 < r) (i j : ι) :
      Integrable (fun u ↦ (tiltCov P u r i j) ^ 2) (slLaw P r) :=
    integrable_of_bounded (C := 16 * R ^ 4)
      ((continuous_tiltCov_apply P hr i j).pow 2).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _)
          (tiltCov_entry_abs_le hsupp u hr i j) 2).trans_eq (by ring))
  have hint_rhs (i j : ι) : Integrable (fun u ↦
      -2 * tiltCov P u s i j * (tiltCov P u s ^ 2) i j +
        ∑ k : ι, (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2) (slLaw P s) :=
    (integrable_of_bounded (f := fun u ↦ -2 * tiltCov P u s i j * (tiltCov P u s ^ 2) i j)
      (C := 2 * (4 * R ^ 2) * (16 * (Fintype.card ι : ℝ) * R ^ 4))
      (((continuous_const.mul (continuous_tiltCov_apply P hs i j)).mul
        ((continuous_matrix_sq_entry i j).comp (continuous_tiltCov P hs))).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ abs_mul_le_mul (by
          rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]
          exact mul_le_mul_of_nonneg_left (tiltCov_entry_abs_le hsupp u hs i j) zero_le_two)
        (tiltCov_sq_entry_abs_le hsupp u hs i j))).add
      (integrable_finsetSum _ fun k _ ↦ integrable_eucCoordPartial_tiltCov_sq hsupp hs i j k)
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      hasDerivAt_integral_tiltCov_sq hsupp hs i j).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hs] with r hr
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_sq r hr i j]
        exact Finset.sum_congr rfl fun i _ ↦
          integral_finsetSum _ fun j _ ↦ hint_sq r hr i j).congr_deriv ?_
  rw [show (∑ i : ι, ∑ j : ι, ∫ u, (-2 * tiltCov P u s i j * (tiltCov P u s ^ 2) i j +
      ∑ k : ι, (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2) ∂(slLaw P s)) =
      ∫ u, ∑ i : ι, ∑ j : ι, (-2 * tiltCov P u s i j * (tiltCov P u s ^ 2) i j +
        ∑ k : ι, (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2) ∂(slLaw P s) from by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_rhs i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_rhs i j).symm]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp_rw [Finset.sum_add_distrib]; congr 1
  rw [show (tiltCov P u s ^ 3).trace =
      ∑ i : ι, ∑ j : ι, tiltCov P u s i j * (tiltCov P u s ^ 2) i j from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.diag_apply, pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [(Matrix.isHermitian_iff_isSymm.mp (isHermitian_tiltCov P u s)).apply i j, mul_comm],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Trace-cube differential lower bound for `tiltCov` (`s > 0`)**:
`-2 * E[tr(tiltCov^3)] ≤ d/ds E[‖tiltCov‖_F^2]`. -/
theorem deriv_integral_frobenius_sq_tiltCov_ge {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    -2 * ∫ u, (tiltCov P u s ^ 3).trace ∂(slLaw P s) ≤
      deriv (fun r ↦ ∫ u, ∑ i : ι, ∑ j : ι, (tiltCov P u r i j) ^ 2 ∂(slLaw P r)) s := by
  rw [(hasDerivAt_integral_frobenius_sq_tiltCov hsupp hs).deriv, ← integral_const_mul]
  have hint_tr3 : Integrable (fun u ↦ -2 * (tiltCov P u s ^ 3).trace) (slLaw P s) :=
    integrable_of_bounded (C := 2 * (4 * (Fintype.card ι : ℝ) * R ^ 2) ^ 3)
      (continuous_const.mul
        (continuous_matrix_trace_pow3.comp (continuous_tiltCov P hs))).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        have hpsd := posSemidef_tiltCov P u hs
        obtain ⟨h0, hle⟩ := trace_pow_three_bounds_of_posSemidef hpsd
        have htr_le : (tiltCov P u s).trace ≤ 4 * (Fintype.card ι : ℝ) * R ^ 2 :=
          ((le_abs_self _).trans <| abs_sum_le_card_mul fun i ↦
            tiltCov_entry_abs_le hsupp u hs i i).trans_eq (by ring)
        rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left
          (hle.trans (pow_le_pow_left₀ hpsd.trace_nonneg htr_le 3)) zero_le_two)
  exact integral_mono hint_tr3 (hint_tr3.add <| integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_eucCoordPartial_tiltCov_sq hsupp hs i j k) fun _ ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Frobenius norm squared derivative identity for `rectifiedFlowCondCov` (`t ∈ (0, 1)`)**:
`d/dt E[‖Cov_{1|t}‖_F^2] = E[-(4t/(1-t)^3) tr(Cov_{1|t}^3) + (2(1-t)/t) ∑_{i,j,k} (∂_k Cov)^2]`. -/
theorem hasDerivAt_integral_frobenius_sq_rectifiedFlowCondCov {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt
      (fun r ↦ ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        (rectifiedFlowCondCov P r x i j) ^ 2 ∂(rectifiedFlowLaw P r))
      (∫ x, (-(4 * t / (1 - t) ^ 3) * (rectifiedFlowCondCov P t x ^ 3).trace +
        (2 * (1 - t) / t) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (eucCoordPartial k (fun y ↦ rectifiedFlowCondCov P t y i j) x) ^ 2)
        ∂(rectifiedFlowLaw P t)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  let s : ℝ := t ^ 2 / (1 - t) ^ 2
  have hs : 0 < s := div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos h1t)
  let c : ℝ := t / (1 - t) ^ 2
  refine (hasDerivAt_rf_of_tiltCov P continuous_matrix_frobenius_sq ht₀ ht₁
    (hasDerivAt_integral_frobenius_sq_tiltCov hsupp hs)).congr_deriv ?_
  have hcp_scale (i j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      eucCoordPartial k (fun y ↦ rectifiedFlowCondCov P t y i j) x =
        c * eucCoordPartial k (fun u ↦ tiltCov P u s i j) (c • x) := by
    rw [show (fun y ↦ rectifiedFlowCondCov P t y i j) =
        fun y ↦ tiltCov P (0 + c • y) s i j from funext fun y ↦ by
      rw [zero_add, rectifiedFlowCondCov_def,
        rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ y, tiltCov_def]]
    simpa only [zero_add] using eucCoordPartial_comp_affine k (a := 0) (c := c) (z := x)
      (by simpa only [zero_add] using differentiableAt_tiltCov_apply P (c • x) hs i j)
  rw [mul_comm, ← integral_const_mul, ← map_smul_rectifiedFlowLaw P ht₀ ht₁,
    integral_map (f := fun u ↦ (2 * t / (1 - t) ^ 3) * (-2 * (tiltCov P u s ^ 3).trace +
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (eucCoordPartial k (fun y ↦ tiltCov P y s i j) u) ^ 2))
      (show Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (t / (1 - t) ^ 2) • x) by
        fun_prop).aemeasurable
      ((continuous_const.mul <|
        (continuous_const.mul (continuous_matrix_trace_pow3.comp (continuous_tiltCov P hs))).add
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_finsetSum _ fun k _ ↦ (Differentiable.continuous fun u ↦
            differentiableAt_eucCoordPartial_tiltCov P u hs i j k).pow 2)).aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show tiltCov P ((t / (1 - t) ^ 2) • x) s = rectifiedFlowCondCov P t x from by
      rw [rectifiedFlowCondCov_def, rectifiedFlowPosterior_eq_expQuadLinearTilt P ht₀ ht₁ x,
        tiltCov_def],
    show ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        (eucCoordPartial k (fun y ↦ rectifiedFlowCondCov P t y i j) x) ^ 2 =
      c ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        (eucCoordPartial k (fun u ↦ tiltCov P u s i j) (c • x)) ^ 2 from by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by rw [hcp_scale i j k x, mul_pow],
    ← mul_assoc, show (2 * (1 - t) / t) * c ^ 2 = 2 * t / (1 - t) ^ 3 by
      dsimp only [c]; field_simp [ht₀.ne', h1t.ne']]
  ring

/-- **Trace-cube differential lower bound for `rectifiedFlowCondCov` (`t ∈ (0, 1)`)**:
`-(4 t / (1 - t)^3) * E[tr(Cov_{1|t}^3)] ≤ d/dt E[‖Cov_{1|t}‖_F^2]`. -/
theorem deriv_integral_frobenius_sq_rectifiedFlowCondCov_ge {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    -(4 * t / (1 - t) ^ 3) *
        ∫ x, (rectifiedFlowCondCov P t x ^ 3).trace ∂(rectifiedFlowLaw P t) ≤
      deriv (fun r ↦ ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        (rectifiedFlowCondCov P r x i j) ^ 2 ∂(rectifiedFlowLaw P r)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hs : 0 < t ^ 2 / (1 - t) ^ 2 := div_pos (sq_pos_of_pos ht₀) (sq_pos_of_pos h1t)
  rw [(hasDerivAt_rf_of_tiltCov P continuous_matrix_frobenius_sq ht₀ ht₁
      (hasDerivAt_integral_frobenius_sq_tiltCov hsupp hs)).deriv,
    ← (hasDerivAt_integral_frobenius_sq_tiltCov hsupp hs).deriv,
    integral_comp_rectifiedFlowCondCov_eq_slLaw P ht₀.le ht₁ continuous_matrix_trace_pow3,
    mul_comm]
  have hge := mul_le_mul_of_nonneg_left (deriv_integral_frobenius_sq_tiltCov_ge hsupp hs)
    (show 0 ≤ 2 * t / (1 - t) ^ 3 by positivity)
  linarith [show -(4 * t / (1 - t) ^ 3) *
      ∫ u, (tiltCov P u (t ^ 2 / (1 - t) ^ 2) ^ 3).trace ∂(slLaw P (t ^ 2 / (1 - t) ^ 2)) =
      2 * t / (1 - t) ^ 3 * (-2 * ∫ u, (tiltCov P u (t ^ 2 / (1 - t) ^ 2) ^ 3).trace
        ∂(slLaw P (t ^ 2 / (1 - t) ^ 2))) by ring]

end FrobeniusDynamics

/-! ### Section 6: Explicit Two-Point Rademacher Example -/

section NonVacuityWitness

/-- Explicit symmetric two-point Rademacher example on `ℝ¹`:
satisfies `IsProbabilityMeasure`, bounded support `‖x‖ ≤ 1`, unit covariance `covMatrix = 1`,
and instantiates Eldan's covariance derivative at `s > 0`, at `s = 0⁺` (with derivative `-1`),
and the Rectified Flow covariance derivative on `(0, 1)`. -/
theorem exists_nontrivial_eldan_covariance_dynamics :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))), IsProbabilityMeasure P ∧
      (∀ᵐ x ∂P, ‖x‖ ≤ 1) ∧ TauCeti.covMatrix P 0 0 = 1 ∧
      HasDerivWithinAt (fun r ↦ ∫ u, tiltCov P u r 0 0 ∂(slLaw P r)) (-1) (Ici 0) 0 ∧
      (∀ s > 0, HasDerivAt (fun r ↦ ∫ u, tiltCov P u r 0 0 ∂(slLaw P r))
        (-(∫ u, (tiltCov P u s ^ 2) 0 0 ∂(slLaw P s))) s) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun r ↦ ∫ x, rectifiedFlowCondCov P r x 0 0 ∂(rectifiedFlowLaw P r))
          (-(2 * t / (1 - t) ^ 3) *
            ∫ x, (rectifiedFlowCondCov P t x ^ 2) 0 0 ∂(rectifiedFlowLaw P t)) t) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac e₀) + ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-e₀))
  have hP_prob : IsProbabilityMeasure P := ⟨by dsimp only [P]; simp [ENNReal.inv_two_add_inv_two]⟩
  have hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ 1 := by
    rw [ae_iff]; dsimp only [P]; simp [show ‖e₀‖ = 1 by simp [e₀]]
  have hcov : TauCeti.covMatrix P 0 0 = 1 := by
    have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2 P :=
      (memLp_const (1 : ℝ)).mono' (cont_coord 0).aestronglyMeasurable
        (hsupp.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le x 0).trans hx)
    have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have hint_P (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
        ∫ x, g x ∂P = (2 : ℝ)⁻¹ * g e₀ + (2 : ℝ)⁻¹ * g (-e₀) := by
      dsimp only [P]
      rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hne)
          ((integrable_dirac eNorm_lt_top).smul_measure hne),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [smul_eq_mul]
    rw [TauCeti.covMatrix_apply, covariance_eq_sub hmem hmem]
    change (∫ x, x 0 * x 0 ∂P) - (∫ x, x 0 ∂P) * (∫ x, x 0 ∂P) = 1
    rw [hint_P, hint_P]; simp [e₀]; norm_num
  have hzero := hasDerivWithinAt_integral_tiltCov_zero hsupp 0 0
  rw [show (TauCeti.covMatrix P ^ 2) 0 0 = 1 by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_one, hcov]; norm_num] at hzero
  exact ⟨P, hP_prob, hsupp, hcov, hzero, fun s hs ↦ hasDerivAt_integral_tiltCov hsupp hs 0 0,
    fun t ht ↦ hasDerivAt_integral_rectifiedFlowCondCov hsupp ht.1 ht.2 0 0⟩

end NonVacuityWitness

end PaperLib.ProbabilityTheory
