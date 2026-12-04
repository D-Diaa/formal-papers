module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.ConvexDistanceMollifier

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.SteinInterpolation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bentkus's Multivariate Berry–Esseen Theorem over Convex Sets

This module proves Bentkus's multivariate Berry–Esseen theorem over measurable convex sets in
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), assembling the Ball–Nazarov Gaussian surface area bounds, the
`C^{1,1}` radial convex distance mollifier, and the Ornstein–Uhlenbeck–Stein leave-one-out
interpolation into a strong induction on the number of summands.

## Main definitions

* `secondMomentMatrix`: the `d × d` second-moment matrix of an `ℝ^d`-valued random vector.

## Main results

* `integral_norm_sq_pow_three_le`: `(E[‖Y‖^2])^3 ≤ (E[‖Y‖^3])^2`.
* `opNorm_inv_sqrt_le_of_quad_ge`: Hermitian matrices with quadratic lower bound `c ‖v‖^2` (`c > 0`)
  are positive definite with `‖(CFC.sqrt M)⁻¹‖_op ≤ (√c)⁻¹`.
* `abs_measureReal_sub_stdGaussian_le_of_convexMollifier`: two-sided convex-set discrepancy bound
  from uniform `convexMollifier` comparison and Gaussian surface area bounds.
* `bentkus_convex_berryEsseen_std`: Bentkus's multivariate Berry–Esseen bound
  `|P(∑ X_i ∈ A) - γ_d(A)| ≤ 400 d^{1/4} ∑ E[‖X_i‖^3]` for independent centered `L^3` summands
  with identity total covariance.
* `bentkus_convex_sup_berryEsseen`: supremum form over all measurable convex sets `A ⊆ ℝ^d`.
* `bentkus_convex_berryEsseen`: general positive-definite covariance form
  `|P(∑ X_i ∈ A) - N(0, S)(A)| ≤ 400 d^{1/4} ∑ E[‖(S^{1/2})^{-1} X_i‖^3]`.

## References

* V. Bentkus, *On the dependence of the Berry-Esseen bound on dimension*, J. Statist. Plann.
  Inference **113**(2) (2003), 385–402, DOI `10.1016/s0378-3758(02)00094-0`.
* M. Raič, *A multivariate Berry-Esseen theorem with explicit constants*, Bernoulli **25**(4A)
  (2019), 2824–2853, DOI `10.3150/18-bej1072`.
* R. N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*, SIAM,
  Philadelphia (2010), DOI `10.1137/1.9780898719895`.
-/

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.BentkusConvexCapstone

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix MatrixOrder
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.ConvexDistanceMollifier
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.SteinInterpolation

/-! ### Section 1: Second-Moment Matrix and Spectral Operator Norm Bounds -/

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp))
      (integrable_finset_sum_real s fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

/-- The `d × d` second-moment matrix of a random vector `Y : Ω → EuclideanSpace ℝ (Fin d)`
under a measure `P`. -/
@[expose] noncomputable def secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => ∫ ω, Y ω j * Y ω k ∂P

private lemma integrable_norm_sq_of_cube {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) P) :
    Integrable (fun ω => ‖Y ω‖ ^ 2) P := by
  refine ((integrable_const (1 : ℝ)).add hY_int).mono'
    (hY_meas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  have h0 : 0 ≤ ‖Y ω‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖Y ω‖ - 1)]

private lemma integrable_coord_mul_of_cube {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) P) (j k : Fin d) :
    Integrable (fun ω => Y ω j * Y ω k) P := by
  have hsq := integrable_norm_sq_of_cube hY_meas hY_int
  have hjm : Measurable (fun ω => Y ω j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hY_meas
  have hkm : Measurable (fun ω => Y ω k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hY_meas
  refine hsq.mono' (hjm.mul hkm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hj : |Y ω j| ≤ ‖Y ω‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y ω) j
  have hk : |Y ω k| ≤ ‖Y ω‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y ω) k
  nlinarith [abs_nonneg (Y ω j), abs_nonneg (Y ω k)]

/-- Cubic moment domination: `(E[‖Y‖^2])^3 ≤ (E[‖Y‖^3])^2` on a probability space. -/
theorem integral_norm_sq_pow_three_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) P) :
    (∫ ω, ‖Y ω‖ ^ 2 ∂P) ^ 3 ≤ (∫ ω, ‖Y ω‖ ^ 3 ∂P) ^ 2 := by
  set s2 : ℝ := ∫ ω, ‖Y ω‖ ^ 2 ∂P
  set s3 : ℝ := ∫ ω, ‖Y ω‖ ^ 3 ∂P
  have hs2_nn : 0 ≤ s2 := integral_nonneg fun _ => sq_nonneg _
  have hsq_int : Integrable (fun ω => ‖Y ω‖ ^ 2) P := integrable_norm_sq_of_cube hY_meas hY_int
  set r : ℝ := √s2
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg s2
  have hr_sq : r ^ 2 = s2 := Real.sq_sqrt hs2_nn
  have hpt : ∀ ω, 3 * r * ‖Y ω‖ ^ 2 ≤ 2 * ‖Y ω‖ ^ 3 + r ^ 3 := fun ω => by
    have h0 : 0 ≤ ‖Y ω‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖Y ω‖ - r),
      mul_nonneg (sq_nonneg (‖Y ω‖ - r)) (by linarith : 0 ≤ 2 * ‖Y ω‖ + r)]
  have h2_int : Integrable (fun ω => 2 * ‖Y ω‖ ^ 3 + r ^ 3) P :=
    (hY_int.const_mul 2).add (integrable_const (r ^ 3))
  have hint := integral_mono (hsq_int.const_mul (3 * r)) h2_int hpt
  rw [integral_const_mul, integral_add (hY_int.const_mul 2) (integrable_const (r ^ 3)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  have hstep : r ^ 3 ≤ s3 := by
    have : 3 * r * s2 = 3 * r ^ 3 := by rw [← hr_sq]; ring
    linarith
  calc s2 ^ 3 = (r ^ 2) ^ 3 := by rw [hr_sq]
    _ = (r ^ 3) ^ 2 := by ring
    _ ≤ s3 ^ 2 := by nlinarith [pow_nonneg hr_nn 3]

private lemma toEuclideanCLM_sqrt_mul_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹ x) = x ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) x) = x := by
  have hsq : (CFC.sqrt M).PosDef := by
    have hmul : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
    have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    exact hpsd.posDef_iff_det_ne_zero.mpr fun h0 =>
      hM.det_pos.ne' (by rw [← hmul, Matrix.det_mul, h0, zero_mul])
  have hunit : IsUnit (CFC.sqrt M).det := isUnit_iff_ne_zero.mpr hsq.det_pos.ne'
  constructor
  · change (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹) x = x
    rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]; rfl
  · change (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹ *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)) x = x
    rw [← map_mul, Matrix.nonsing_inv_mul _ hunit, map_one]; rfl

/-- If a Hermitian matrix `M` satisfies `c ‖v‖^2 ≤ vᵀ M v` for all `v` (`c > 0`), then `M` is
positive definite and `‖(CFC.sqrt M)⁻¹‖_op ≤ (√c)⁻¹`. -/
theorem opNorm_inv_sqrt_le_of_quad_ge {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hH : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ M *ᵥ v.ofLp) :
    M.PosDef ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹‖ ≤ (√c)⁻¹ := by
  have hM : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v hv => ?_⟩
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h0 => hv (by simpa [w] using congr_arg WithLp.ofLp h0)
    have hpos : 0 < c * ‖w‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hw) 2)
    simpa [w] using hpos.trans_le (hquad w)
  refine ⟨hM, ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr (Real.sqrt_nonneg c)) fun y => ?_⟩
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)
  let Ainv := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹
  let x := Ainv y
  have hAx : A x = y := (toEuclideanCLM_sqrt_mul_inv hM y).1
  have hsqrt_H : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hsq_eq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hAx_ofLp : (A x).ofLp = (CFC.sqrt M) *ᵥ x.ofLp := by
    simp [A, Matrix.toEuclideanCLM_apply]
  have hT : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    ext j k
    simpa [Matrix.conjTranspose_apply, star_trivial] using (congr_fun (congr_fun hsqrt_H k) j).symm
  have hnorm_sq : ‖y‖ ^ 2 = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
    calc ‖y‖ ^ 2 = ‖A x‖ ^ 2 := by rw [hAx]
      _ = ⟪A x, A x⟫_ℝ := (real_inner_self_eq_norm_sq (A x)).symm
      _ = (A x).ofLp ⬝ᵥ (A x).ofLp := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      _ = ((CFC.sqrt M) *ᵥ x.ofLp) ⬝ᵥ ((CFC.sqrt M) *ᵥ x.ofLp) := by rw [hAx_ofLp]
      _ = ((CFC.sqrt M)ᵀ.vecMul x.ofLp) ⬝ᵥ ((CFC.sqrt M) *ᵥ x.ofLp) := by
          rw [Matrix.vecMul_transpose]
      _ = x.ofLp ⬝ᵥ ((CFC.sqrt M)ᵀ * (CFC.sqrt M)) *ᵥ x.ofLp := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by rw [hT, hsq_eq]
  have hcx : c * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := hnorm_sq ▸ hquad x
  have hdiv : ‖x‖ ^ 2 ≤ ((√c)⁻¹ * ‖y‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le]
    have : ‖x‖ ^ 2 ≤ c⁻¹ * ‖y‖ ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      linarith
    exact this
  have hdiff : ‖x‖ ≤ (√c)⁻¹ * ‖y‖ := by
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ (√c)⁻¹ * ‖y‖ := by positivity
    nlinarith [mul_self_lt_mul_self hnn hlt]
  exact hdiff

/-! ### Section 2: Convex-Set Discrepancy Sandwich via Radial Distance Mollifiers -/

private lemma convex_innerShrinking {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex ℝ A) (ε : ℝ) : Convex ℝ (innerShrinking A ε) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hA hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  have hdist : ‖z - (a • x + b • y)‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  let v := z - (a • x + b • y)
  have hxv : x + v ∈ A := hx.2 (by simpa [Metric.mem_closedBall, dist_eq_norm, v] using hdist)
  have hyv : y + v ∈ A := hy.2 (by simpa [Metric.mem_closedBall, dist_eq_norm, v] using hdist)
  have hcomb : a • (x + v) + b • (y + v) = z := by
    calc a • (x + v) + b • (y + v) = (a • x + b • y) + (a + b) • v := by
          simp [smul_add, add_smul]; abel
      _ = (a • x + b • y) + v := by rw [hab, one_smul]
      _ = z := by simp [v]
  rw [← hcomb]
  exact hA hxv hyv ha hb hab

private lemma thickening_closure_innerShrinking_subset {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} :
    Metric.thickening ε (closure (innerShrinking A ε)) ⊆ A := by
  intro x hx
  rw [Metric.thickening_closure] at hx
  rcases (Metric.mem_thickening_iff.mp hx) with ⟨b, hb, hxb⟩
  exact hb.2 (Metric.mem_closedBall.mpr hxb.le)

private lemma measureReal_preimage_eq_integral_indicator {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) {S : Ω → E}
    (hS : Measurable S) {A : Set E} (hA : MeasurableSet A) :
    P.real {ω | S ω ∈ A} = ∫ ω, A.indicator (fun _ => (1 : ℝ)) (S ω) ∂P := by
  rw [show {ω | S ω ∈ A} = S ⁻¹' A from rfl, ← integral_indicator_one (hS hA)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases h : S ω ∈ A <;> simp [Set.indicator, h]

/-- Two-sided convex-set discrepancy bound from uniform `convexMollifier` comparison and
Ball–Nazarov Gaussian surface area bounds. -/
theorem abs_measureReal_sub_stdGaussian_le_of_convexMollifier
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → EuclideanSpace ℝ (Fin d)} (hS_meas : Measurable S)
    {ε E : ℝ} (hε : 0 < ε) (hE : 0 ≤ E)
    (hmoll : ∀ K : Set (EuclideanSpace ℝ (Fin d)), K.Nonempty → IsClosed K → Convex ℝ K →
      |∫ ω, convexMollifier K ε (S ω) ∂P -
        ∫ z, convexMollifier K ε z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤ E)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) :
    |P.real {ω | S ω ∈ A} - (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε + E := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hshell_nn : 0 ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by positivity
  have hInt_A : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) (S ω)) P :=
    ((integrable_const (1 : ℝ)).indicator (hS_meas hA_meas)).congr
      (Filter.Eventually.of_forall fun ω => by by_cases h : S ω ∈ A <;> simp [Set.indicator, h])
  rw [abs_sub_le_iff]
  constructor
  · by_cases hAne : A.Nonempty
    · let K := closure A
      have hK_ne : K.Nonempty := hAne.closure
      have hK_cl : IsClosed K := isClosed_closure
      have hK_cv : Convex ℝ K := hA_conv.closure
      have hm := (abs_le.mp (hmoll K hK_ne hK_cl hK_cv)).2
      have hInt_moll_P : Integrable (fun ω => convexMollifier K ε (S ω)) P :=
        Integrable.of_bound
          ((continuous_convexMollifier K ε).measurable.comp hS_meas).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (convexMollifier_mem_Icc K ε _).1]
            exact (convexMollifier_mem_Icc K ε _).2)
      have hInt_moll_γ : Integrable (convexMollifier K ε) γ :=
        Integrable.of_bound (continuous_convexMollifier K ε).measurable.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (convexMollifier_mem_Icc K ε _).1]
            exact (convexMollifier_mem_Icc K ε _).2)
      have hP_le : P.real {ω | S ω ∈ A} ≤ ∫ ω, convexMollifier K ε (S ω) ∂P := by
        rw [measureReal_preimage_eq_integral_indicator P hS_meas hA_meas]
        exact integral_mono hInt_A hInt_moll_P fun ω =>
          le_trans (Set.indicator_le_indicator_of_subset subset_closure (fun _ => zero_le_one) _)
            (indicator_le_convexMollifier K ε (S ω))
      have hγ_le : ∫ z, convexMollifier K ε z ∂γ ≤ γ.real (Metric.thickening ε A) := by
        have hth_meas : MeasurableSet (Metric.thickening ε A) :=
          Metric.isOpen_thickening.measurableSet
        rw [← integral_indicator_one hth_meas]
        exact integral_mono hInt_moll_γ ((integrable_const (1 : ℝ)).indicator hth_meas) fun z => by
          rw [← Metric.thickening_closure]
          exact convexMollifier_le_indicator_thickening hK_ne hε z
      have hth_diff :
          γ.real (Metric.thickening ε A) ≤ γ.real A + 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε := by
        have hsub : Metric.thickening ε A ⊆ (Metric.thickening ε A \ A) ∪ A := fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
        have h1 : γ.real (Metric.thickening ε A) ≤
            γ.real (Metric.thickening ε A \ A) + γ.real A :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
        linarith [gaussian_outer_shell_le A hA_conv hε.le]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hAne]
      simp only [mem_empty_iff_false, Set.ofPred_false, measureReal_empty, sub_self]
      linarith
  · let B := innerShrinking A ε
    have hγ_sub : γ.real A ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε + γ.real B := by
      have hsub : A ⊆ (A \ B) ∪ B := fun x hx => by
        by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · exact Or.inl ⟨hx, hxB⟩
      have h1 : γ.real A ≤ γ.real (A \ B) + γ.real B :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith [gaussian_inner_shell_le A hA_conv hε.le]
    by_cases hBne : B.Nonempty
    · let K := closure B
      have hK_ne : K.Nonempty := hBne.closure
      have hK_cl : IsClosed K := isClosed_closure
      have hK_cv : Convex ℝ K := (convex_innerShrinking hA_conv ε).closure
      have hm := (abs_le.mp (hmoll K hK_ne hK_cl hK_cv)).1
      have hInt_moll_P : Integrable (fun ω => convexMollifier K ε (S ω)) P :=
        Integrable.of_bound
          ((continuous_convexMollifier K ε).measurable.comp hS_meas).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (convexMollifier_mem_Icc K ε _).1]
            exact (convexMollifier_mem_Icc K ε _).2)
      have hInt_moll_γ : Integrable (convexMollifier K ε) γ :=
        Integrable.of_bound (continuous_convexMollifier K ε).measurable.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (convexMollifier_mem_Icc K ε _).1]
            exact (convexMollifier_mem_Icc K ε _).2)
      have hγB_le : γ.real B ≤ ∫ z, convexMollifier K ε z ∂γ := by
        have h1 : γ.real B ≤ γ.real K := measureReal_mono subset_closure
        have h2 : γ.real K ≤ ∫ z, convexMollifier K ε z ∂γ := by
          rw [← integral_indicator_one hK_cl.measurableSet]
          exact integral_mono ((integrable_const (1 : ℝ)).indicator hK_cl.measurableSet) hInt_moll_γ
            fun z => indicator_le_convexMollifier K ε z
        linarith
      have hP_ge : ∫ ω, convexMollifier K ε (S ω) ∂P ≤ P.real {ω | S ω ∈ A} := by
        rw [measureReal_preimage_eq_integral_indicator P hS_meas hA_meas]
        exact integral_mono hInt_moll_P hInt_A fun ω =>
          le_trans (convexMollifier_le_indicator_thickening hK_ne hε (S ω))
            (Set.indicator_le_indicator_of_subset
              thickening_closure_innerShrinking_subset (fun _ => zero_le_one) _)
      linarith
    · have hB0 : γ.real B = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hBne, measureReal_empty]
      have hP0 : 0 ≤ P.real {ω | S ω ∈ A} := measureReal_nonneg
      linarith

/-! ### Section 3: Strong Induction for Identity Covariance -/

private lemma secondMomentMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) :
    (secondMomentMatrix P Y).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, secondMomentMatrix, Matrix.of_apply,
    mul_comm]

private lemma secondMomentMatrix_quad_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) P)
    (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ secondMomentMatrix P Y *ᵥ v.ofLp ≤ (∫ ω, ‖Y ω‖ ^ 2 ∂P) * ‖v‖ ^ 2 := by
  have hsq_int : Integrable (fun ω => ‖Y ω‖ ^ 2) P := integrable_norm_sq_of_cube hY_meas hY_int
  have hcm : ∀ j k : Fin d, Integrable (fun ω => Y ω j * Y ω k) P :=
    integrable_coord_mul_of_cube hY_meas hY_int
  have hquad_eq : v.ofLp ⬝ᵥ secondMomentMatrix P Y *ᵥ v.ofLp =
      ∫ ω, ⟪v, Y ω⟫_ℝ ^ 2 ∂P := by
    have hinner_sq : ∀ ω, ⟪v, Y ω⟫_ℝ ^ 2 =
        ∑ j : Fin d, ∑ k : Fin d, (v j * v k) * (Y ω j * Y ω k) := fun ω => by
      have h1 : ⟪v, Y ω⟫_ℝ = ∑ j : Fin d, v j * Y ω j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hinner_sq]
    rw [integral_finset_sum_real _ fun j _ =>
      integrable_finset_sum_real _ fun k _ => (hcm j k).const_mul (v j * v k)]
    simp_rw [integral_finset_sum_real _ fun k _ => (hcm _ k).const_mul _, integral_const_mul]
    simp only [dotProduct, Matrix.mulVec, secondMomentMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hquad_eq, ← integral_mul_const]
  refine integral_mono ?_ (hsq_int.mul_const (‖v‖ ^ 2)) fun ω => ?_
  · have hcont : Measurable (fun ω => ⟪v, Y ω⟫_ℝ ^ 2) :=
      ((continuous_const.inner continuous_id).measurable.comp hY_meas).pow_const 2
    exact (hsq_int.mul_const (‖v‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := abs_real_inner_le_norm v (Y ω)
        nlinarith [abs_nonneg ⟪v, Y ω⟫_ℝ, norm_nonneg v, norm_nonneg (Y ω),
          sq_abs ⟪v, Y ω⟫_ℝ])
  · have hcs := abs_real_inner_le_norm v (Y ω)
    nlinarith [abs_nonneg ⟪v, Y ω⟫_ℝ, norm_nonneg v, norm_nonneg (Y ω), sq_abs ⟪v, Y ω⟫_ℝ]

private lemma trace_secondMomentMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) P) :
    ∑ j : Fin d, secondMomentMatrix P Y j j = ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  simp only [secondMomentMatrix, Matrix.of_apply]
  rw [← integral_finset_sum_real _ fun j _ => integrable_coord_mul_of_cube hY_meas hY_int j j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq]

private lemma linear_whitened_cov_eq_one {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_int : ∀ j, Integrable (fun ω => ‖Z j ω‖ ^ 3) P)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hcov : ∀ j k : Fin d, S j k = ∑ i : Fin m, ∫ ω, Z i ω j * Z i ω k ∂P) :
    ∀ j k : Fin d,
      (∑ i : Fin m, ∫ ω,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (Z i ω)) j *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (Z i ω)) k ∂P) =
      (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
  set M : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt S)⁻¹
  have hM_H : M.IsHermitian := by
    have hsq_H : (CFC.sqrt S).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    exact Matrix.IsHermitian.inv hsq_H
  have hM_T : Mᵀ = M := by
    ext j k
    simpa [Matrix.conjTranspose_apply, star_trivial] using (congr_fun (congr_fun hM_H k) j).symm
  have hsq_pos : (CFC.sqrt S).PosDef := by
    have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
    exact hpsd.posDef_iff_det_ne_zero.mpr fun h0 =>
      hS.det_pos.ne' (by rw [← hmul, Matrix.det_mul, h0, zero_mul])
  have hunit : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr hsq_pos.det_pos.ne'
  have hMSM : M * S * Mᵀ = 1 := by
    rw [hM_T, ← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    calc M * (CFC.sqrt S * CFC.sqrt S) * M
        = (M * CFC.sqrt S) * (CFC.sqrt S * M) := by simp [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit]
      _ = 1 := Matrix.one_mul 1
  intro j k
  have hterm : ∀ i : Fin m,
      ∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) M (Z i ω)) j *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (Z i ω)) k ∂P =
      ∑ a : Fin d, ∑ b : Fin d, M j a * M k b * ∫ ω, Z i ω a * Z i ω b ∂P := fun i => by
    have hpt : ∀ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) M (Z i ω)) j *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (Z i ω)) k =
        ∑ a : Fin d, ∑ b : Fin d, (M j a * M k b) * (Z i ω a * Z i ω b) := fun ω => by
      have hcoord : ∀ r : Fin d, (Matrix.toEuclideanCLM (𝕜 := ℝ) M (Z i ω)) r =
          ∑ a : Fin d, M r a * Z i ω a := fun r => by
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
      rw [hcoord j, hcoord k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hpt]
    rw [integral_finset_sum_real _ fun a _ =>
      integrable_finset_sum_real _ fun b _ =>
        (integrable_coord_mul_of_cube (hZ_meas i) (hZ_int i) a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum_real _ fun b _ =>
      (integrable_coord_mul_of_cube (hZ_meas i) (hZ_int i) a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  simp_rw [hterm]
  calc ∑ i : Fin m, ∑ a : Fin d, ∑ b : Fin d, M j a * M k b * ∫ ω, Z i ω a * Z i ω b ∂P
      = ∑ a : Fin d, ∑ b : Fin d, M j a * M k b * ∑ i : Fin m, ∫ ω, Z i ω a * Z i ω b ∂P := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a : Fin d, ∑ b : Fin d, M j a * M k b * S a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [← hcov a b]
    _ = (M * S * Mᵀ) j k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = (1 : Matrix (Fin d) (Fin d) ℝ) j k := by rw [hMSM]

private lemma bentkus_convex_berryEsseen_std_measurable.{u} {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) →
      (∀ i, ∫ ω, X i ω ∂P = 0) →
      (∀ j k : Fin d,
        (∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k) →
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, Convex ℝ A → MeasurableSet A →
        |P.real {ω | (∑ i, X i ω) ∈ A} - (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
          400 * (d : ℝ) ^ ((1 : ℝ) / 4) * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 3 ∂P := by
  intro n
  induction n with
  | zero =>
    intro Ω _ P _ X _ _ _ _ h_cov A _ _
    exfalso
    have h0 : Fin d := ⟨0, hd⟩
    have h1 := h_cov h0 h0
    simp at h1
  | succ m ih =>
    intro Ω _ P _ X hX_meas h_indep hX_int h_mean h_cov A hA_conv hA_meas
    set β : ℝ := ∑ i : Fin (m + 1), ∫ ω, ‖X i ω‖ ^ 3 ∂P
    have hβ_nn : 0 ≤ β :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun ω => pow_nonneg (norm_nonneg _) 3
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_rpow_ge : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow hd_ge_one (by norm_num)
    by_cases hbig : 1 ≤ 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * β
    · have hP1 : P.real {ω | (∑ i, X i ω) ∈ A} ≤ 1 := by
        calc P.real {ω | (∑ i, X i ω) ∈ A} ≤ P.real Set.univ := measureReal_mono (subset_univ _)
          _ = 1 := probReal_univ
      have hγ1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real A ≤ 1 := by
        calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real A ≤
              (stdGaussian (EuclideanSpace ℝ (Fin d))).real Set.univ :=
            measureReal_mono (subset_univ _)
          _ = 1 := probReal_univ
      have habs : |P.real {ω | (∑ i, X i ω) ∈ A} -
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤ 1 :=
        abs_sub_le_iff.mpr
          ⟨by linarith [measureReal_nonneg (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (s := A)],
            by linarith [measureReal_nonneg (μ := P) (s := {ω | (∑ i, X i ω) ∈ A})]⟩
      exact habs.trans hbig
    push Not at hbig
    have hβ_lt : β < 1 / 400 := by
      have : 400 * 1 * β ≤ 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * β := by nlinarith
      linarith
    have hβ_pos : 0 < β := by
      have htr : ∑ i : Fin (m + 1), ∫ ω, ‖X i ω‖ ^ 2 ∂P = (d : ℝ) := by
        calc ∑ i : Fin (m + 1), ∫ ω, ‖X i ω‖ ^ 2 ∂P
            = ∑ i : Fin (m + 1), ∑ j : Fin d, secondMomentMatrix P (X i) j j :=
              Finset.sum_congr rfl fun i _ =>
                (trace_secondMomentMatrix_eq (hX_meas i) (hX_int i)).symm
          _ = ∑ j : Fin d, ∑ i : Fin (m + 1), ∫ ω, X i ω j * X i ω j ∂P := by
              rw [Finset.sum_comm]; rfl
          _ = ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j j :=
              Finset.sum_congr rfl fun j _ => h_cov j j
          _ = (d : ℝ) := by simp
      by_contra hle
      push Not at hle
      have hβ0 : β = 0 := le_antisymm hle hβ_nn
      have hzero : ∀ i : Fin (m + 1), ∫ ω, ‖X i ω‖ ^ 2 ∂P = 0 := fun i => by
        have h3 : ∫ ω, ‖X i ω‖ ^ 3 ∂P = 0 := by
          have hle_i : ∫ ω, ‖X i ω‖ ^ 3 ∂P ≤ β :=
            Finset.single_le_sum (fun j _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3)
              (Finset.mem_univ i)
          exact le_antisymm (hβ0 ▸ hle_i) (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3)
        have hpow := integral_norm_sq_pow_three_le (hX_meas i) (hX_int i)
        rw [h3, zero_pow (by norm_num)] at hpow
        have hnn : 0 ≤ ∫ ω, ‖X i ω‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
        exact eq_zero_of_pow_eq_zero (le_antisymm hpow (pow_nonneg hnn 3))
      have htr0 : ∑ i : Fin (m + 1), ∫ ω, ‖X i ω‖ ^ 2 ∂P = 0 :=
        Finset.sum_eq_zero fun i _ => hzero i
      linarith
    set ε : ℝ := 36 * β
    set σ₀ : ℝ := 15 * β
    set α₀ : ℝ := 1011 / 1000
    set D_max : ℝ := 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * α₀ ^ 3 * β
    have hε_pos : 0 < ε := by positivity
    have hσ₀_mem : σ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    have hα₀_nn : 0 ≤ α₀ := by norm_num [α₀]
    have hD_nn : 0 ≤ D_max := by positivity
    let S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ := fun i => 1 - secondMomentMatrix P (X i)
    have hB_sq_lt : ∀ i : Fin (m + 1), ∫ ω, ‖X i ω‖ ^ 2 ∂P < 1 / 50 := fun i => by
      have h3_le : ∫ ω, ‖X i ω‖ ^ 3 ∂P ≤ β :=
        Finset.single_le_sum (fun j _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3)
          (Finset.mem_univ i)
      have h3_nn : 0 ≤ ∫ ω, ‖X i ω‖ ^ 3 ∂P := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3
      have hpow := integral_norm_sq_pow_three_le (hX_meas i) (hX_int i)
      have hcube : (∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ 3 < (1 / 50 : ℝ) ^ 3 := by
        calc (∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ 3 ≤ (∫ ω, ‖X i ω‖ ^ 3 ∂P) ^ 2 := hpow
          _ ≤ β ^ 2 := by nlinarith
          _ < (1 / 400 : ℝ) ^ 2 := by nlinarith
          _ < (1 / 50 : ℝ) ^ 3 := by norm_num
      by_contra hge
      push Not at hge
      have hcubed : (1 / 50 : ℝ) ^ 3 ≤ (∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hinv_le_α₀ : (√(49 / 50 : ℝ))⁻¹ ≤ α₀ := by
      have hsqrt_pos : 0 < √(49 / 50 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      rw [inv_le_iff_one_le_mul₀ hsqrt_pos]
      have hsq : (1 : ℝ) ^ 2 ≤ (α₀ * √(49 / 50 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [α₀]
      nlinarith [mul_nonneg hα₀_nn hsqrt_pos.le]
    have hS_props : ∀ i : Fin (m + 1),
        (S i).PosDef ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖ ≤ α₀ := fun i => by
      have hH : (S i).IsHermitian :=
        Matrix.isHermitian_one.sub (secondMomentMatrix_isHermitian P (X i))
      have hq : ∀ v : EuclideanSpace ℝ (Fin d),
          (49 / 50 : ℝ) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ S i *ᵥ v.ofLp := fun v => by
        have h1 : v.ofLp ⬝ᵥ S i *ᵥ v.ofLp =
            ‖v‖ ^ 2 - v.ofLp ⬝ᵥ secondMomentMatrix P (X i) *ᵥ v.ofLp := by
          simp only [S, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
          have hv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hv]
        rw [h1]
        have h2 := secondMomentMatrix_quad_le (hX_meas i) (hX_int i) v
        have h3 := hB_sq_lt i
        nlinarith [sq_nonneg ‖v‖]
      obtain ⟨hpd, hnorm⟩ := opNorm_inv_sqrt_le_of_quad_ge hH (by norm_num) hq
      exact ⟨hpd, hnorm.trans hinv_le_α₀⟩
    have hα_interp : ∀ i : Fin (m + 1), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (t • S i + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹‖ ≤ α₀ :=
      fun i t ht => by
      have heq : t • S i + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) =
          1 - t • secondMomentMatrix P (X i) := by
        ext j k; simp [S]; ring
      rw [heq]
      have hH : (1 - t • secondMomentMatrix P (X i)).IsHermitian := by
        ext j k
        simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, star_trivial, secondMomentMatrix, Matrix.of_apply,
          eq_comm, mul_comm]
      have hq : ∀ v : EuclideanSpace ℝ (Fin d),
          (49 / 50 : ℝ) * ‖v‖ ^ 2 ≤
            v.ofLp ⬝ᵥ (1 - t • secondMomentMatrix P (X i)) *ᵥ v.ofLp := fun v => by
        have h1 : v.ofLp ⬝ᵥ (1 - t • secondMomentMatrix P (X i)) *ᵥ v.ofLp =
            ‖v‖ ^ 2 - t * (v.ofLp ⬝ᵥ secondMomentMatrix P (X i) *ᵥ v.ofLp) := by
          simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul]
          have hv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hv]
        rw [h1]
        have h2 := secondMomentMatrix_quad_le (hX_meas i) (hX_int i) v
        have h3 := hB_sq_lt i
        have h5 : t * (v.ofLp ⬝ᵥ secondMomentMatrix P (X i) *ᵥ v.ofLp) ≤
            1 * ((1 / 50 : ℝ) * ‖v‖ ^ 2) := by
          have h2' : v.ofLp ⬝ᵥ secondMomentMatrix P (X i) *ᵥ v.ofLp ≤ (1 / 50 : ℝ) * ‖v‖ ^ 2 := by
            nlinarith [sq_nonneg ‖v‖]
          by_cases hq_nn : 0 ≤ v.ofLp ⬝ᵥ secondMomentMatrix P (X i) *ᵥ v.ofLp
          · exact mul_le_mul ht.2.le h2' hq_nn zero_le_one
          · have : t * (v.ofLp ⬝ᵥ secondMomentMatrix P (X i) *ᵥ v.ofLp) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht.1.le (le_of_not_ge hq_nn)
            linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 50) (sq_nonneg ‖v‖)]
        linarith
      exact (opNorm_inv_sqrt_le_of_quad_ge hH (by norm_num) hq).2.trans hinv_le_α₀
    have hΔ : ∀ i : Fin (m + 1), ∀ C : Set (EuclideanSpace ℝ (Fin d)),
        Convex ℝ C → MeasurableSet C →
        |(P.map (leaveOneOutSum X i)).real C - (multivariateGaussian 0 (S i)).real C| ≤ D_max := by
      intro i C hC_conv hC_meas
      have hSi_pos : (S i).PosDef := (hS_props i).1
      let L_inv := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹
      let L_fwd := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))
      let Z : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun j => X (i.succAbove j)
      let Y : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun j ω => L_inv (Z j ω)
      have hZ_meas : ∀ j, Measurable (Z j) := fun j => hX_meas (i.succAbove j)
      have hZ_int : ∀ j, Integrable (fun ω => ‖Z j ω‖ ^ 3) P := fun j => hX_int (i.succAbove j)
      have hY_meas : ∀ j, Measurable (Y j) := fun j => L_inv.continuous.measurable.comp (hZ_meas j)
      have hY_indep : iIndepFun Y P := by
        have h1 : iIndepFun Z P := h_indep.precomp (Fin.succAbove_right_injective (p := i))
        exact h1.comp (fun _ => L_inv) (fun _ => L_inv.continuous.measurable)
      have hY_int : ∀ j, Integrable (fun ω => ‖Y j ω‖ ^ 3) P := fun j =>
        ((hZ_int j).const_mul (‖L_inv‖ ^ 3)).mono'
          ((hY_meas j).norm.pow_const 3).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
            have hle := L_inv.le_opNorm (Z j ω)
            calc ‖L_inv (Z j ω)‖ ^ 3 ≤ (‖L_inv‖ * ‖Z j ω‖) ^ 3 :=
                  pow_le_pow_left₀ (norm_nonneg _) hle 3
              _ = ‖L_inv‖ ^ 3 * ‖Z j ω‖ ^ 3 := mul_pow _ _ 3)
      have hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0 := fun j => by
        have hZ1 : Integrable (Z j) P := by
          refine ((integrable_const (1 : ℝ)).add (hZ_int j)).mono'
            (hZ_meas j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
          dsimp only [Pi.add_apply]
          have h0 : 0 ≤ ‖Z j ω‖ := norm_nonneg _
          nlinarith [sq_nonneg (‖Z j ω‖ - 1)]
        rw [show (fun ω => Y j ω) = fun ω => L_inv (Z j ω) from rfl,
          L_inv.integral_comp_comm hZ1, h_mean (i.succAbove j), map_zero]
      have hZ_cov : ∀ r s : Fin d, S i r s = ∑ j : Fin m, ∫ ω, Z j ω r * Z j ω s ∂P := fun r s => by
        have hfull := h_cov r s
        rw [Fin.sum_univ_succAbove _ i] at hfull
        simp only [S, Matrix.sub_apply, secondMomentMatrix, Matrix.of_apply, Z]
        linarith
      have hY_cov : ∀ r s : Fin d,
          (∑ j : Fin m, ∫ ω, Y j ω r * Y j ω s ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) r s :=
        linear_whitened_cov_eq_one hZ_meas hZ_int hSi_pos hZ_cov
      let C' : Set (EuclideanSpace ℝ (Fin d)) := L_fwd ⁻¹' C
      have hC'_conv : Convex ℝ C' := hC_conv.linear_preimage L_fwd.toLinearMap
      have hC'_meas : MeasurableSet C' := L_fwd.continuous.measurable hC_meas
      have hsum_eq : ∀ ω, ∑ j : Fin m, Y j ω = L_inv (leaveOneOutSum X i ω) := fun ω => by
        rw [← map_sum]
        congr 1
        change ∑ j : Fin m, X (i.succAbove j) ω = ∑ j ∈ Finset.univ.erase i, X j ω
        have h1 := Fin.sum_univ_succAbove (fun k : Fin (m + 1) => X k ω) i
        have h2 :=
          Finset.add_sum_erase Finset.univ (fun k : Fin (m + 1) => X k ω) (Finset.mem_univ i)
        have h3 : X i ω + ∑ j : Fin m, X (i.succAbove j) ω =
            X i ω + ∑ j ∈ Finset.univ.erase i, X j ω := h1.symm.trans h2.symm
        exact add_left_cancel h3
      have hP_eq :
          (P.map (leaveOneOutSum X i)).real C = P.real {ω | (∑ j : Fin m, Y j ω) ∈ C'} := by
        have hW_meas : Measurable (leaveOneOutSum X i) :=
          Finset.measurable_sum _ fun j _ => hX_meas j
        rw [Measure.real, Measure.map_apply hW_meas hC_meas, Measure.real]
        congr 2
        ext ω
        have hinv := (toEuclideanCLM_sqrt_mul_inv hSi_pos (leaveOneOutSum X i ω)).1
        change leaveOneOutSum X i ω ∈ C ↔ ∑ j : Fin m, Y j ω ∈ C'
        rw [show (∑ j : Fin m, Y j ω ∈ C') = (L_fwd (L_inv (leaveOneOutSum X i ω)) ∈ C) by
          simp only [C', hsum_eq ω, mem_preimage]]
        rw [hinv]
      have hγ_eq : (multivariateGaussian 0 (S i)).real C =
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real C' := by
        simp only [Measure.real, multivariateGaussian, zero_add]
        rw [Measure.map_apply L_fwd.continuous.measurable hC_meas]
      rw [hP_eq, hγ_eq]
      have hih := ih P hY_meas hY_indep hY_int hY_mean hY_cov hC'_conv hC'_meas
      have hsum_Y_le : ∑ j : Fin m, ∫ ω, ‖Y j ω‖ ^ 3 ∂P ≤ α₀ ^ 3 * β := by
        have h1 : ∑ j : Fin m, ∫ ω, ‖Y j ω‖ ^ 3 ∂P ≤
            α₀ ^ 3 * ∑ j : Fin m, ∫ ω, ‖Z j ω‖ ^ 3 ∂P := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← integral_const_mul]
          refine integral_mono (hY_int j) ((hZ_int j).const_mul (α₀ ^ 3)) fun ω => ?_
          have hle1 : ‖L_inv (Z j ω)‖ ≤ ‖L_inv‖ * ‖Z j ω‖ := L_inv.le_opNorm (Z j ω)
          have hle2 : ‖L_inv‖ * ‖Z j ω‖ ≤ α₀ * ‖Z j ω‖ :=
            mul_le_mul_of_nonneg_right (hS_props i).2 (norm_nonneg _)
          calc ‖Y j ω‖ ^ 3 ≤ (α₀ * ‖Z j ω‖) ^ 3 :=
                pow_le_pow_left₀ (norm_nonneg _) (hle1.trans hle2) 3
            _ = α₀ ^ 3 * ‖Z j ω‖ ^ 3 := mul_pow _ _ 3
        have h2 : ∑ j : Fin m, ∫ ω, ‖Z j ω‖ ^ 3 ∂P ≤ β := by
          have hsplit := Fin.sum_univ_succAbove (fun k : Fin (m + 1) => ∫ ω, ‖X k ω‖ ^ 3 ∂P) i
          have hnn : 0 ≤ ∫ ω, ‖X i ω‖ ^ 3 ∂P :=
            integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hα₀_nn 3))
      calc |P.real {ω | (∑ j : Fin m, Y j ω) ∈ C'} -
            (stdGaussian (EuclideanSpace ℝ (Fin d))).real C'|
          ≤ 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * ∑ j : Fin m, ∫ ω, ‖Y j ω‖ ^ 3 ∂P := hih
        _ ≤ 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * (α₀ ^ 3 * β) :=
            mul_le_mul_of_nonneg_left hsum_Y_le (by positivity)
        _ = D_max := by ring
    set E : ℝ :=
      ((1 / 2 : ℝ) * √6 * α₀ ^ 3 +
        (48 / 5 : ℝ) * (σ₀ / ε ^ 2) * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_max) +
        (3 / 2 : ℝ) * √6 * σ₀⁻¹ * D_max) * β
    have hE_nn : 0 ≤ E := by positivity
    have hmoll : ∀ K : Set (EuclideanSpace ℝ (Fin d)), K.Nonempty → IsClosed K → Convex ℝ K →
        |∫ ω, convexMollifier K ε (∑ i, X i ω) ∂P -
          ∫ z, convexMollifier K ε z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤ E :=
      fun K hK_ne hK_cl hK_cv =>
        abs_integral_convexMollifier_sub_stdGaussian_le hK_ne hK_cl hK_cv hε_pos hσ₀_mem
          hX_meas h_indep hX_int h_mean h_cov (fun i => (hS_props i).1) hα₀_nn hD_nn
          (fun i => (hS_props i).2) hα_interp hΔ
    have hS_meas : Measurable (fun ω => ∑ i : Fin (m + 1), X i ω) :=
      Finset.measurable_sum _ fun i _ => hX_meas i
    have hbound := abs_measureReal_sub_stdGaussian_le_of_convexMollifier hS_meas hε_pos hE_nn
      hmoll hA_conv hA_meas
    have hsqrt6 : √6 ≤ 49 / 20 := by
      have hsq : (√6) ^ 2 ≤ (49 / 20 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    have hE_calc : 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε + E ≤ 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * β := by
      have hterm1 : (1 / 2 : ℝ) * √6 * α₀ ^ 3 * β ≤
          (1 / 2 : ℝ) * (49 / 20 : ℝ) * α₀ ^ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * β := by
        have h1 : (1 / 2 : ℝ) * √6 * α₀ ^ 3 ≤ (1 / 2 : ℝ) * (49 / 20 : ℝ) * α₀ ^ 3 := by
          nlinarith [pow_nonneg hα₀_nn 3]
        have h2 : (1 / 2 : ℝ) * (49 / 20 : ℝ) * α₀ ^ 3 ≤
            (1 / 2 : ℝ) * (49 / 20 : ℝ) * α₀ ^ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) :=
          le_mul_of_one_le_right (by positivity) hd_rpow_ge
        exact mul_le_mul_of_nonneg_right (h1.trans h2) hβ_pos.le
      have hterm2 : (48 / 5 : ℝ) * (σ₀ / ε ^ 2) *
            (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_max) * β =
          ((48 / 5 : ℝ) * (15 / 36 ^ 2) * (5 * 36 * α₀ + 800 * α₀ ^ 3)) *
            (d : ℝ) ^ ((1 : ℝ) / 4) * β := by
        simp only [ε, σ₀, D_max]
        field_simp [hβ_pos.ne']
        ring
      have hterm3 : (3 / 2 : ℝ) * √6 * σ₀⁻¹ * D_max * β ≤
          ((3 / 2 : ℝ) * (49 / 20 : ℝ) * (400 / 15) * α₀ ^ 3) * (d : ℝ) ^ ((1 : ℝ) / 4) * β := by
        have hsimp : σ₀⁻¹ * D_max * β = (400 / 15 : ℝ) * α₀ ^ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * β := by
          simp only [σ₀, D_max]
          field_simp [hβ_pos.ne']
        calc (3 / 2 : ℝ) * √6 * σ₀⁻¹ * D_max * β
            = (3 / 2 : ℝ) * √6 * (σ₀⁻¹ * D_max * β) := by ring
          _ = (3 / 2 : ℝ) * √6 * ((400 / 15 : ℝ) * α₀ ^ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * β) := by
              rw [hsimp]
          _ ≤ (3 / 2 : ℝ) * (49 / 20 : ℝ) *
                ((400 / 15 : ℝ) * α₀ ^ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * β) := by
              gcongr
          _ = ((3 / 2 : ℝ) * (49 / 20 : ℝ) * (400 / 15) * α₀ ^ 3) *
                (d : ℝ) ^ ((1 : ℝ) / 4) * β := by ring
      have hnum : (5 * 36 : ℝ) + (1 / 2 : ℝ) * (49 / 20 : ℝ) * α₀ ^ 3 +
          (48 / 5 : ℝ) * (15 / 36 ^ 2) * (5 * 36 * α₀ + 800 * α₀ ^ 3) +
          (3 / 2 : ℝ) * (49 / 20 : ℝ) * (400 / 15) * α₀ ^ 3 ≤ 400 := by
        norm_num [α₀]
      have hE_split : E = (1 / 2 : ℝ) * √6 * α₀ ^ 3 * β +
          (48 / 5 : ℝ) * (σ₀ / ε ^ 2) * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_max) * β +
          (3 / 2 : ℝ) * √6 * σ₀⁻¹ * D_max * β := by
        simp only [E]; ring
      have h0 : 5 * (d : ℝ) ^ (1 / 4 : ℝ) * ε = (5 * 36 : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) * β := by
        simp only [ε]; ring
      rw [hE_split, h0, hterm2]
      have hcomb : ((5 * 36 : ℝ) + (1 / 2 : ℝ) * (49 / 20 : ℝ) * α₀ ^ 3 +
          (48 / 5 : ℝ) * (15 / 36 ^ 2) * (5 * 36 * α₀ + 800 * α₀ ^ 3) +
          (3 / 2 : ℝ) * (49 / 20 : ℝ) * (400 / 15) * α₀ ^ 3) *
          (d : ℝ) ^ ((1 : ℝ) / 4) * β ≤ 400 * (d : ℝ) ^ ((1 : ℝ) / 4) * β :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) hβ_pos.le
      linarith
    exact hbound.trans hE_calc

/-! ### Section 4: Headline Public Theorems -/

/-- **Bentkus's Multivariate Berry–Esseen Theorem (Identity Covariance)** (Bentkus 2003, Thm. 1.1):
for mutually independent centered `L^3` random vectors `X_1, …, X_n` in `ℝ^d` (`1 ≤ d`) with
identity total covariance, every measurable convex set `A ⊆ ℝ^d` satisfies
`|P(∑ X_i ∈ A) - γ_d(A)| ≤ 400 d^{1/4} ∑_i E[‖X_i‖^3]`. -/
theorem bentkus_convex_berryEsseen_std
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d n : ℕ} (hd : 1 ≤ d)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_cov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) :
    |P.real {ω | (∑ i, X i ω) ∈ A} - (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
      400 * (d : ℝ) ^ ((1 : ℝ) / 4) * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 3 ∂P := by
  let X' : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i => (h_lp i).aestronglyMeasurable.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i =>
    (h_lp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (h_lp i).aestronglyMeasurable.ae_eq_mk
  have hX'_indep : iIndepFun X' P := h_indep.congr hX'_ae
  have hX'_int : ∀ i, Integrable (fun ω => ‖X' i ω‖ ^ 3) P := fun i => by
    have h3 : Integrable (fun ω => ‖X i ω‖ ^ 3) P := (h_lp i).integrable_norm_pow (by norm_num)
    exact h3.congr ((hX'_ae i).mono fun ω hω => by simp [hω])
  have hX'_mean : ∀ i, ∫ ω, X' i ω ∂P = 0 := fun i =>
    (integral_congr_ae (hX'_ae i)).symm.trans (h_mean i)
  have hX'_cov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, X' i ω j * X' i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
    intro j k
    rw [← h_cov j k]
    refine Finset.sum_congr rfl fun i _ =>
      (integral_congr_ae ((hX'_ae i).mono fun ω hω => by simp [hω])).symm
  have hsum_ae : (fun ω => ∑ i : Fin n, X i ω) =ᵐ[P] fun ω => ∑ i : Fin n, X' i ω := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
    exact hall.mono fun ω hω => Finset.sum_congr rfl fun i _ => hω i
  have hP_eq : P.real {ω | (∑ i, X i ω) ∈ A} = P.real {ω | (∑ i, X' i ω) ∈ A} := by
    rw [Measure.real, Measure.real]
    congr 1
    refine measure_congr (hsum_ae.mono fun ω hω => ?_)
    change (∑ i, X i ω ∈ A) ↔ (∑ i, X' i ω ∈ A)
    dsimp only at hω
    rw [hω]
  have hβ_eq : ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 3 ∂P = ∑ i : Fin n, ∫ ω, ‖X' i ω‖ ^ 3 ∂P :=
    Finset.sum_congr rfl fun i _ => integral_congr_ae ((hX'_ae i).mono fun ω hω => by simp [hω])
  rw [hP_eq, hβ_eq]
  exact bentkus_convex_berryEsseen_std_measurable hd n P hX'_meas hX'_indep hX'_int hX'_mean
    hX'_cov hA_conv hA_meas

/-- **Supremum Form of Bentkus's Multivariate Berry–Esseen Theorem** (Bentkus 2003, Thm. 1.1):
the supremum over all measurable convex sets `A ⊆ ℝ^d` of `|P(∑ X_i ∈ A) - γ_d(A)|` is bounded
by `400 d^{1/4} ∑_i E[‖X_i‖^3]`. -/
theorem bentkus_convex_sup_berryEsseen
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d n : ℕ} (hd : 1 ≤ d)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_cov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k) :
    ⨆ (A : {A : Set (EuclideanSpace ℝ (Fin d)) // Convex ℝ A ∧ MeasurableSet A}),
      |P.real {ω | (∑ i, X i ω) ∈ (A : Set _)} -
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A : Set _)| ≤
      400 * (d : ℝ) ^ ((1 : ℝ) / 4) * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 3 ∂P := by
  have hne : Nonempty {A : Set (EuclideanSpace ℝ (Fin d)) // Convex ℝ A ∧ MeasurableSet A} :=
    ⟨⟨∅, convex_empty, MeasurableSet.empty⟩⟩
  exact ciSup_le fun A =>
    bentkus_convex_berryEsseen_std P hd h_indep h_lp h_mean h_cov A.2.1 A.2.2

/-- **Bentkus's Multivariate Berry–Esseen Theorem over Convex Sets** (Bentkus 2003, Thm. 1.1):
for mutually independent centered `L^3` random vectors `X_1, …, X_n` in `ℝ^d` (`1 ≤ d`) with
positive-definite total covariance matrix `S`, every measurable convex set `A ⊆ ℝ^d` satisfies
`|P(∑ X_i ∈ A) - N(0, S)(A)| ≤ 400 d^{1/4} ∑_i E[‖(CFC.sqrt S)⁻¹ X_i‖^3]`. -/
theorem bentkus_convex_berryEsseen
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d n : ℕ} (hd : 1 ≤ d)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_lp : ∀ i, MemLp (X i) 3 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (h_cov : ∀ j k : Fin d, S j k = ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) :
    |P.real {ω | (∑ i, X i ω) ∈ A} - (multivariateGaussian 0 S).real A| ≤
      400 * (d : ℝ) ^ ((1 : ℝ) / 4) *
        ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P := by
  let L_inv := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  let L_fwd := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let X' : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i => (h_lp i).aestronglyMeasurable.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i =>
    (h_lp i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (h_lp i).aestronglyMeasurable.ae_eq_mk
  have hX'_int : ∀ i, Integrable (fun ω => ‖X' i ω‖ ^ 3) P := fun i =>
    ((h_lp i).integrable_norm_pow (by norm_num)).congr ((hX'_ae i).mono fun ω hω => by simp [hω])
  let Y : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω => L_inv (X' i ω)
  have hY_meas : ∀ i, Measurable (Y i) := fun i => L_inv.continuous.measurable.comp (hX'_meas i)
  have hY_indep : iIndepFun Y P :=
    (h_indep.congr hX'_ae).comp (fun _ => L_inv) (fun _ => L_inv.continuous.measurable)
  have hY_lp : ∀ i, MemLp (Y i) 3 P := fun i => by
    refine MemLp.mono ((h_lp i).norm.const_mul ‖L_inv‖) (hY_meas i).aestronglyMeasurable ?_
    exact (hX'_ae i).mono fun ω hω => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (L_inv.le_opNorm (X' i ω)).trans_eq (by simp [hω])
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => by
    have h1 : Integrable (X' i) P :=
      (((h_lp i).integrable (by norm_num)).congr (hX'_ae i))
    rw [show Y i = fun ω => L_inv (X' i ω) from rfl, L_inv.integral_comp_comm h1,
      (integral_congr_ae (hX'_ae i)).symm.trans (h_mean i), map_zero]
  have hX'_cov : ∀ j k : Fin d, S j k = ∑ i : Fin n, ∫ ω, X' i ω j * X' i ω k ∂P := fun j k => by
    rw [h_cov j k]
    refine Finset.sum_congr rfl fun i _ =>
      integral_congr_ae ((hX'_ae i).mono fun ω hω => by simp [hω])
  have hY_cov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, Y i ω j * Y i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k :=
    linear_whitened_cov_eq_one hX'_meas hX'_int hS hX'_cov
  let A' : Set (EuclideanSpace ℝ (Fin d)) := L_fwd ⁻¹' A
  have hA'_conv : Convex ℝ A' := hA_conv.linear_preimage L_fwd.toLinearMap
  have hA'_meas : MeasurableSet A' := L_fwd.continuous.measurable hA_meas
  have hsum_ae : (fun ω => ∑ i : Fin n, X i ω) =ᵐ[P] fun ω => L_fwd (∑ i : Fin n, Y i ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
    exact hall.mono fun ω hω => by
      dsimp only
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hω i]
      exact (toEuclideanCLM_sqrt_mul_inv hS (X' i ω)).1.symm
  have hP_eq : P.real {ω | (∑ i, X i ω) ∈ A} = P.real {ω | (∑ i, Y i ω) ∈ A'} := by
    rw [Measure.real, Measure.real]
    congr 1
    refine measure_congr (hsum_ae.mono fun ω hω => ?_)
    change (∑ i, X i ω ∈ A) ↔ (L_fwd (∑ i, Y i ω) ∈ A)
    dsimp only at hω
    rw [hω]
  have hγ_eq : (multivariateGaussian 0 S).real A =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real A' := by
    simp only [Measure.real, multivariateGaussian, zero_add]
    rw [Measure.map_apply L_fwd.continuous.measurable hA_meas]
  have hβ_eq : ∑ i : Fin n, ∫ ω, ‖Matrix.toEuclideanLin (CFC.sqrt S)⁻¹ (X i ω)‖ ^ 3 ∂P =
      ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 3 ∂P :=
    Finset.sum_congr rfl fun i _ =>
      integral_congr_ae ((hX'_ae i).mono fun ω hω => by
        simp [Y, L_inv, Matrix.toEuclideanCLM_apply, hω])
  rw [hP_eq, hγ_eq, hβ_eq]
  exact bentkus_convex_berryEsseen_std P hd hY_indep hY_lp hY_mean hY_cov hA'_conv hA'_meas

/-! ### Private Non-Degenerate Joint-Hypothesis Witness -/

private example :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P)
      (X : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : Set (EuclideanSpace ℝ (Fin 1))),
      iIndepFun X P ∧ (∀ i, MemLp (X i) 3 P) ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ j k : Fin 1,
        (∑ i : Fin 1, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin 1) (Fin 1) ℝ) j k) ∧
      Convex ℝ A ∧ MeasurableSet A ∧
      |P.real {ω | (∑ i, X i ω) ∈ A} - (stdGaussian (EuclideanSpace ℝ (Fin 1))).real A| ≤
        400 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ∑ i : Fin 1, ∫ ω, ‖X i ω‖ ^ 3 ∂P := by
  let P := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x => x
  let A : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have h_indep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro K _ _
    rcases K.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hK : K = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Fin.eq_zero i₀ ▸ hi₀, fun j _ => Fin.eq_zero j⟩
      subst hK; simp
  have h_lp : ∀ i, MemLp (X i) 3 P := fun _ => IsGaussian.memLp_id P 3 (by simp)
  have h_mean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun _ => integral_id_stdGaussian
  have h_cov : ∀ j k : Fin 1,
      (∑ i : Fin 1, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin 1) (Fin 1) ℝ) j k := fun j k => by
    rw [Fin.sum_univ_one]
    have h1 : P = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      multivariateGaussian_zero_one.symm
    have hgc := covariance_eval_multivariateGaussian (μ := 0) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      Matrix.PosDef.one.posSemidef j k
    have hlj : MemLp (fun x : EuclideanSpace ℝ (Fin 1) => x j) 2 P :=
      IsGaussian.memLp_dual P (EuclideanSpace.proj (𝕜 := ℝ) j) 2 (by simp)
    have hlk : MemLp (fun x : EuclideanSpace ℝ (Fin 1) => x k) 2 P :=
      IsGaussian.memLp_dual P (EuclideanSpace.proj (𝕜 := ℝ) k) 2 (by simp)
    have hsub := covariance_eq_sub hlj hlk
    have hgm : ∫ x, x j ∂P = 0 := by
      rw [h1]; exact TauCeti.Probability.integral_eval_multivariateGaussian 0 1 j
    simp only [Pi.mul_apply, hgm, zero_mul, sub_zero] at hsub
    rw [← hsub, h1, hgc]
  exact ⟨P, inferInstance, X, A, h_indep, h_lp, h_mean, h_cov, convex_closedBall 0 1,
    Metric.isClosed_closedBall.measurableSet,
    bentkus_convex_berryEsseen_std P le_rfl h_indep h_lp h_mean h_cov (convex_closedBall 0 1)
      Metric.isClosed_closedBall.measurableSet⟩

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.BentkusConvexCapstone
