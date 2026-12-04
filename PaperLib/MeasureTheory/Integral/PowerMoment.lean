module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Signed-Measure Set Integrals, Positive-Ray Norm-Power Moments, and Tent-Power Resolvent Transforms

This module provides signed-measure set-integral calculus directly on Mathlib's canonical
vector-measure set integral `∫ᵛ x in s, f x ∂<•μ` (Jordan splitting, total-variation absolute-value
bounds, Fubini's theorem against an $s$-finite measure, dominated convergence for series, and
evaluation on scaled Dirac signed measures), followed by positive-ray norm-power moment transforms
`posRayPowerMoment` and `signedPosRayPowerMoment` on seminormed spaces, and the tent-power moment
`tentPowerMoment` and inverse tent-power signed moment `signedInvTentPowerMoment` together with
their positivity, monotonicity, constant-weight closed form, dominated integrability, radial
continuity on $[-1, 1]$, and resolvent integral identity.

## Main declarations

- `MeasureTheory.SignedMeasure.setIntegral_eq_posPart_sub_negPart`,
  `MeasureTheory.SignedMeasure.abs_setIntegral_le`,
  `MeasureTheory.SignedMeasure.setIntegral_setIntegral_swap`,
  `MeasureTheory.SignedMeasure.hasSum_setIntegral_of_dominated`,
  `MeasureTheory.SignedMeasure.setIntegral_smul_dirac_of_mem`,
  `MeasureTheory.SignedMeasure.totalVariation_smul_dirac`: signed-measure set-integral calculus
  built on `MeasureTheory.VectorMeasure.integral`.
- `MeasureTheory.posRayPowerMoment`, `MeasureTheory.signedPosRayPowerMoment`: positive-ray
  norm-power moment transforms $\int_{(0, \infty)} \lVert u \rVert^q \, \mathrm{d}\mu(q)$ for
  unsigned and signed measures on $\mathbb{R}$, with evaluation, radial continuity
  (`continuousOn_posRayPowerMoment_smul_Icc`, `continuousOn_signedPosRayPowerMoment_smul_Icc`),
  radial monotonicity (`monotoneOn_posRayPowerMoment_smul_Icc`), and radial total-variation bounds
  (`abs_signedPosRayPowerMoment_smul_le`).
- `MeasureTheory.tentPowerMoment`, `MeasureTheory.signedInvTentPowerMoment`: tent-power moment
  $\int_{[0, 1]} (1 - |1 - 2 t|^q) \rho(t) \, \mathrm{d}t$ and inverse tent-power signed moment
  transform, with positivity (`tentPowerMoment_pos`), monotonicity (`tentPowerMoment_mono`),
  constant-density closed form (`tentPowerMoment_const_one`), product integrability
  (`integrableOn_inv_tentPowerMoment_mul_rpow`), radial continuity
  (`continuousOn_signedInvTentPowerMoment_smul_Icc`), and resolvent identity
  (`setIntegral_signedInvTentPowerMoment_resolvent`).
-/

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Signed-measure set-integral calculus -/

section SignedMeasureSetIntegral

private lemma lsmul_flip_eq_mul :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.mul ℝ ℝ := by
  ext
  simp

private lemma restrict_smul_signedMeasure {α : Type*} [MeasurableSpace α]
    (a : ℝ) (μ : SignedMeasure α) (s : Set α) :
    (a • μ).restrict s = a • (μ.restrict s) := by
  by_cases hs : MeasurableSet s
  · ext t ht
    simp [VectorMeasure.restrict_apply, hs, ht]
  · simp [VectorMeasure.restrict_not_measurable _ hs]

private lemma posPart_le_totalVariation {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) :
    μ.toJordanDecomposition.posPart ≤ μ.totalVariation :=
  Measure.le_add_right le_rfl

private lemma negPart_le_totalVariation {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) :
    μ.toJordanDecomposition.negPart ≤ μ.totalVariation :=
  Measure.le_add_left le_rfl

/-- Jordan decomposition formula for the signed-measure set integral of an integrable real-valued
function over a measurable set `s`. -/
public theorem SignedMeasure.setIntegral_eq_posPart_sub_negPart
    {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) {s : Set α} {f : α → ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s μ.totalVariation) :
    ∫ᵛ x in s, f x ∂<•μ =
      (∫ x in s, f x ∂μ.toJordanDecomposition.posPart) -
        (∫ x in s, f x ∂μ.toJordanDecomposition.negPart) := by
  have hind : μ.Integrable (s.indicator f) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact (integrable_indicator_iff hs).mpr hf
  calc
    ∫ᵛ x in s, f x ∂<•μ
        = ∫ᵛ x, s.indicator f x ∂<•μ := (VectorMeasure.integral_indicator hs).symm
    _ = ∫ᵛ x, s.indicator f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
        rw [lsmul_flip_eq_mul]
    _ = (∫ x, s.indicator f x ∂μ.toJordanDecomposition.posPart) -
          (∫ x, s.indicator f x ∂μ.toJordanDecomposition.negPart) :=
        VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ hind
    _ = (∫ x in s, f x ∂μ.toJordanDecomposition.posPart) -
          (∫ x in s, f x ∂μ.toJordanDecomposition.negPart) := by
        rw [integral_indicator hs, integral_indicator hs]

/-- The absolute value of a signed-measure set integral is bounded by the Bochner integral of
`|f|` against the total variation measure `μ.totalVariation`. -/
public theorem SignedMeasure.abs_setIntegral_le
    {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) {s : Set α} {f : α → ℝ} :
    |∫ᵛ x in s, f x ∂<•μ| ≤ ∫ x in s, |f x| ∂μ.totalVariation := by
  by_cases hs : MeasurableSet s
  · have hnorm : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
      rw [lsmul_flip_eq_mul]
      exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    calc
      |∫ᵛ x in s, f x ∂<•μ|
          = ‖∫ᵛ x in s, f x ∂<•μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
            ∫ x, ‖f x‖ ∂(μ.restrict s).variation :=
          VectorMeasure.norm_integral_le_integral_norm
      _ ≤ 1 * ∫ x, ‖f x‖ ∂(μ.restrict s).variation := by
          gcongr
      _ = ∫ x in s, |f x| ∂μ.totalVariation := by
          rw [one_mul, VectorMeasure.variation_restrict hs,
            SignedMeasure.totalVariation_eq_variation]
          simp [Real.norm_eq_abs]
  · rw [VectorMeasure.setIntegral_eq_zero_of_not_measurableSet hs, abs_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _

/-- Fubini's theorem swapping a Bochner set integral against an `s`-finite restricted measure
`ν.restrict T` with a signed-measure set integral over a measurable set `S`. -/
public theorem SignedMeasure.setIntegral_setIntegral_swap
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : SignedMeasure α) (ν : Measure β) {S : Set α} {T : Set β} {F : α → β → ℝ}
    (hS : MeasurableSet S) [SFinite (ν.restrict T)]
    (hF : Integrable (Function.uncurry F)
      ((μ.totalVariation.restrict S).prod (ν.restrict T))) :
    ∫ t in T, (∫ᵛ q in S, F q t ∂<•μ) ∂ν =
      ∫ᵛ q in S, (∫ t in T, F q t ∂ν) ∂<•μ := by
  let μp : Measure α := μ.toJordanDecomposition.posPart
  let μn : Measure α := μ.toJordanDecomposition.negPart
  have hFp : Integrable (Function.uncurry F) ((μp.restrict S).prod (ν.restrict T)) :=
    hF.mono_measure <|
      Measure.prod_mono (Measure.restrict_mono_measure (posPart_le_totalVariation μ) S) le_rfl
  have hFn : Integrable (Function.uncurry F) ((μn.restrict S).prod (ν.restrict T)) :=
    hF.mono_measure <|
      Measure.prod_mono (Measure.restrict_mono_measure (negPart_le_totalVariation μ) S) le_rfl
  have hsplit : ∀ᵐ t ∂ν.restrict T,
      (∫ᵛ q in S, F q t ∂<•μ) = (∫ q in S, F q t ∂μp) - (∫ q in S, F q t ∂μn) := by
    filter_upwards [hF.prod_left_ae] with t ht
    exact μ.setIntegral_eq_posPart_sub_negPart hS ht
  calc
    ∫ t in T, (∫ᵛ q in S, F q t ∂<•μ) ∂ν
        = ∫ t in T, ((∫ q in S, F q t ∂μp) - (∫ q in S, F q t ∂μn)) ∂ν :=
        integral_congr_ae hsplit
    _ = (∫ t in T, ∫ q in S, F q t ∂μp ∂ν) - (∫ t in T, ∫ q in S, F q t ∂μn ∂ν) :=
        integral_sub hFp.integral_prod_right hFn.integral_prod_right
    _ = (∫ q in S, ∫ t in T, F q t ∂ν ∂μp) - (∫ q in S, ∫ t in T, F q t ∂ν ∂μn) := by
        rw [integral_integral_swap hFp, integral_integral_swap hFn]
    _ = ∫ᵛ q in S, (∫ t in T, F q t ∂ν) ∂<•μ :=
        (μ.setIntegral_eq_posPart_sub_negPart hS hF.integral_prod_left).symm

/-- Dominated convergence for countable series of signed-measure set integrals over a measurable
set `S`. -/
public theorem SignedMeasure.hasSum_setIntegral_of_dominated
    {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : SignedMeasure α) {S : Set α} {G B : ι → α → ℝ}
    (hS : MeasurableSet S)
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) (μ.totalVariation.restrict S))
    (hG_bound : ∀ n, ∀ᵐ q ∂μ.totalVariation.restrict S, |G n q| ≤ B n q)
    (hB_sum : ∀ᵐ q ∂μ.totalVariation.restrict S, Summable fun n ↦ B n q)
    (hB_int : IntegrableOn (fun q ↦ ∑' n, B n q) S μ.totalVariation) :
    HasSum (fun n ↦ ∫ᵛ q in S, G n q ∂<•μ) (∫ᵛ q in S, (∑' n, G n q) ∂<•μ) := by
  have hvar : (μ.restrict S).variation = μ.totalVariation.restrict S := by
    rw [VectorMeasure.variation_restrict hS, SignedMeasure.totalVariation_eq_variation]
  have hlim : ∀ᵐ q ∂(μ.restrict S).variation, HasSum (fun n ↦ G n q) (∑' n, G n q) := by
    rw [hvar]
    filter_upwards [ae_all_iff.mpr hG_bound, hB_sum] with q hq hBq
    exact (Summable.of_norm_bounded hBq fun n ↦ by simpa [Real.norm_eq_abs] using hq n).hasSum
  exact VectorMeasure.hasSum_integral_of_dominated_convergence B
    (fun n ↦ hvar ▸ hG_meas n)
    (fun n ↦ by
      rw [hvar]
      filter_upwards [hG_bound n] with q hq
      simpa [Real.norm_eq_abs] using hq)
    (hvar ▸ hB_sum)
    (hvar ▸ hB_int)
    hlim

/-- Evaluating the signed-measure set integral against a scaled Dirac signed measure
`a • (Measure.dirac q).toSignedMeasure` over a measurable set containing `q`. -/
public theorem SignedMeasure.setIntegral_smul_dirac_of_mem
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : ℝ) {q : α} {S : Set α} (hS : MeasurableSet S) (hq : q ∈ S) (f : α → ℝ) :
    ∫ᵛ r in S, f r ∂<•(a • (Measure.dirac q).toSignedMeasure) = a * f q := by
  classical
  rw [restrict_smul_signedMeasure, VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.setIntegral_toSignedMeasure hS, smul_eq_mul,
    restrict_dirac' hS]
  simp [hq]

/-- The total variation of a scaled Dirac signed measure `a • (Measure.dirac q).toSignedMeasure`
is `‖a‖₊ • Measure.dirac q`. -/
@[simp]
public theorem SignedMeasure.totalVariation_smul_dirac
    {α : Type*} [MeasurableSpace α] (a : ℝ) (q : α) :
    (a • (Measure.dirac q).toSignedMeasure).totalVariation = ‖a‖₊ • Measure.dirac q := by
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
    Measure.variation_toSignedMeasure]

end SignedMeasureSetIntegral

/-! ### Positive-ray norm-power moments -/

section PosRayPowerMomentBasic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The positive-ray norm-power moment $\int_{(0, \infty)} \lVert u \rVert^q \, \mathrm{d}\mu(q)$
of a vector `u` with respect to an unsigned measure `μ` on `ℝ`. -/
noncomputable def posRayPowerMoment (μ : Measure ℝ) (u : E) : ℝ :=
  ∫ q in Ioi (0 : ℝ), ‖u‖ ^ q ∂μ

/-- The positive-ray norm-power moment $\int_{(0, \infty)} \lVert u \rVert^q \, \mathrm{d}\mu(q)$
of a vector `u` with respect to a signed measure `μ` on `ℝ`, defined via Mathlib's canonical
vector-measure set integral. -/
noncomputable def signedPosRayPowerMoment (μ : SignedMeasure ℝ) (u : E) : ℝ :=
  ∫ᵛ q in Ioi (0 : ℝ), ‖u‖ ^ q ∂<•μ

theorem posRayPowerMoment_def (μ : Measure ℝ) (u : E) :
    posRayPowerMoment μ u = ∫ q in Ioi (0 : ℝ), ‖u‖ ^ q ∂μ :=
  rfl

theorem signedPosRayPowerMoment_def (μ : SignedMeasure ℝ) (u : E) :
    signedPosRayPowerMoment μ u = ∫ᵛ q in Ioi (0 : ℝ), ‖u‖ ^ q ∂<•μ :=
  rfl

@[simp]
theorem posRayPowerMoment_zero (μ : Measure ℝ) :
    posRayPowerMoment μ (0 : E) = 0 := by
  rw [posRayPowerMoment_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
  rw [norm_zero, Real.zero_rpow (ne_of_gt hq)]

@[simp]
theorem signedPosRayPowerMoment_zero (μ : SignedMeasure ℝ) :
    signedPosRayPowerMoment μ (0 : E) = 0 := by
  rw [signedPosRayPowerMoment_def]
  refine VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
  rw [norm_zero, Real.zero_rpow (ne_of_gt hq)]

@[simp]
theorem posRayPowerMoment_neg (μ : Measure ℝ) (u : E) :
    posRayPowerMoment μ (-u) = posRayPowerMoment μ u := by
  simp [posRayPowerMoment_def]

@[simp]
theorem signedPosRayPowerMoment_neg (μ : SignedMeasure ℝ) (u : E) :
    signedPosRayPowerMoment μ (-u) = signedPosRayPowerMoment μ u := by
  simp [signedPosRayPowerMoment_def]

@[simp]
theorem posRayPowerMoment_zero_measure (u : E) :
    posRayPowerMoment (0 : Measure ℝ) u = 0 := by
  simp [posRayPowerMoment_def]

@[simp]
theorem signedPosRayPowerMoment_zero_measure (u : E) :
    signedPosRayPowerMoment (0 : SignedMeasure ℝ) u = 0 := by
  simp [signedPosRayPowerMoment_def]

/-- The positive-ray norm-power moment against any unsigned measure is nonnegative. -/
theorem posRayPowerMoment_nonneg (μ : Measure ℝ) (u : E) :
    0 ≤ posRayPowerMoment μ u :=
  integral_nonneg fun q ↦ Real.rpow_nonneg (norm_nonneg u) q

/-- Evaluation of `posRayPowerMoment` on a scaled Dirac measure supported at `q > 0`. -/
theorem posRayPowerMoment_smul_dirac {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (u : E) :
    posRayPowerMoment (ENNReal.ofReal a • Measure.dirac q) u = a * ‖u‖ ^ q := by
  classical
  rw [posRayPowerMoment_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal ha, smul_eq_mul, restrict_dirac' measurableSet_Ioi]
  simp [hq]

/-- Evaluation of `signedPosRayPowerMoment` on a scaled Dirac signed measure supported at
`q > 0`. -/
theorem signedPosRayPowerMoment_smul_dirac {a q : ℝ} (hq : 0 < q) (u : E) :
    signedPosRayPowerMoment (a • (Measure.dirac q).toSignedMeasure) u = a * ‖u‖ ^ q :=
  SignedMeasure.setIntegral_smul_dirac_of_mem a measurableSet_Ioi hq _

/-- For a finite unsigned measure `μ`, the signed positive-ray power moment of `μ.toSignedMeasure`
agrees with the unsigned positive-ray power moment `posRayPowerMoment μ`. -/
@[simp]
theorem signedPosRayPowerMoment_toSignedMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (u : E) :
    signedPosRayPowerMoment μ.toSignedMeasure u = posRayPowerMoment μ u :=
  VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioi

end PosRayPowerMomentBasic

section PosRayPowerMomentRadial

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_smul_rpow_eq (s : ℝ) (u : E) (q : ℝ) :
    ‖s • u‖ ^ q = |s| ^ q * ‖u‖ ^ q := by
  rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg s) (norm_nonneg u)]

private lemma norm_smul_rpow_le {s : ℝ} (hs : |s| ≤ 1) (u : E) {q : ℝ} (hq : 0 < q) :
    ‖s • u‖ ^ q ≤ ‖u‖ ^ q := by
  rw [norm_smul_rpow_eq]
  have h1 : |s| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs hq.le
  calc
    |s| ^ q * ‖u‖ ^ q ≤ 1 * ‖u‖ ^ q :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg u) q)
    _ = ‖u‖ ^ q := one_mul _

private lemma integrableOn_norm_smul_rpow {ν : Measure ℝ} {u : E} {s : ℝ} (hs : |s| ≤ 1)
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) ν) :
    IntegrableOn (fun q ↦ ‖s • u‖ ^ q) (Ioi (0 : ℝ)) ν := by
  refine hu.mono' (measurable_const.pow measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact norm_smul_rpow_le hs u hq

/-- Radial continuity of `s ↦ posRayPowerMoment μ (s • u)` on `[-1, 1]` whenever
`q ↦ ‖u‖ ^ q` is integrable on `(0, ∞)` with respect to `μ`. -/
theorem continuousOn_posRayPowerMoment_smul_Icc {μ : Measure ℝ} {u : E}
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) μ) :
    ContinuousOn (fun s : ℝ ↦ posRayPowerMoment μ (s • u)) (Icc (-1) 1) := by
  simp_rw [posRayPowerMoment_def]
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun q ↦ ‖u‖ ^ q)
    (fun s _ ↦ (measurable_const.pow measurable_id).aestronglyMeasurable)
    (fun s hs ↦ ?_) hu ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact norm_smul_rpow_le (abs_le.mpr hs) u hq
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact (((continuous_id.smul continuous_const).norm).rpow_const
      fun _ ↦ Or.inr hq.le).continuousOn

/-- Radial continuity of `s ↦ signedPosRayPowerMoment μ (s • u)` on `[-1, 1]` whenever
`q ↦ ‖u‖ ^ q` is integrable on `(0, ∞)` with respect to `μ.totalVariation`. -/
theorem continuousOn_signedPosRayPowerMoment_smul_Icc {μ : SignedMeasure ℝ} {u : E}
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation) :
    ContinuousOn (fun s : ℝ ↦ signedPosRayPowerMoment μ (s • u)) (Icc (-1) 1) := by
  have hvar : (μ.restrict (Ioi (0 : ℝ))).variation = μ.totalVariation.restrict (Ioi (0 : ℝ)) := by
    rw [VectorMeasure.variation_restrict measurableSet_Ioi,
      SignedMeasure.totalVariation_eq_variation]
  simp_rw [signedPosRayPowerMoment_def]
  refine VectorMeasure.continuousOn_of_dominated
    (bound := fun q ↦ ‖u‖ ^ q)
    (fun s _ ↦ (measurable_const.pow measurable_id).aestronglyMeasurable)
    (fun s hs ↦ ?_) (hvar ▸ hu) ?_
  · rw [hvar]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact norm_smul_rpow_le (abs_le.mpr hs) u hq
  · rw [hvar]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact (((continuous_id.smul continuous_const).norm).rpow_const
      fun _ ↦ Or.inr hq.le).continuousOn

/-- Radial monotonicity of `s ↦ posRayPowerMoment μ (s • u)` on `[0, 1]` whenever
`q ↦ ‖u‖ ^ q` is integrable on `(0, ∞)` with respect to `μ`. -/
theorem monotoneOn_posRayPowerMoment_smul_Icc {μ : Measure ℝ} {u : E}
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) μ) :
    MonotoneOn (fun s : ℝ ↦ posRayPowerMoment μ (s • u)) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ h₁₂
  dsimp only
  rw [posRayPowerMoment_def, posRayPowerMoment_def]
  have hs₁' : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have hs₂' : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  refine setIntegral_mono_on (integrableOn_norm_smul_rpow hs₁' hu)
    (integrableOn_norm_smul_rpow hs₂' hu) measurableSet_Ioi fun q hq ↦ ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁.1, Real.norm_of_nonneg hs₂.1]
  exact mul_le_mul_of_nonneg_right h₁₂ (norm_nonneg u)

/-- For `|s| ≤ 1`, the absolute value of `signedPosRayPowerMoment μ (s • u)` is bounded by
`∫ q in Ioi 0, ‖u‖ ^ q ∂μ.totalVariation`. -/
theorem abs_signedPosRayPowerMoment_smul_le {μ : SignedMeasure ℝ} {u : E} {s : ℝ}
    (hs : |s| ≤ 1) (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation) :
    |signedPosRayPowerMoment μ (s • u)| ≤ ∫ q in Ioi (0 : ℝ), ‖u‖ ^ q ∂μ.totalVariation := by
  rw [signedPosRayPowerMoment_def]
  refine (SignedMeasure.abs_setIntegral_le μ).trans ?_
  refine setIntegral_mono_on (integrableOn_norm_smul_rpow hs hu).abs hu measurableSet_Ioi
    fun q hq ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact norm_smul_rpow_le hs u hq

end PosRayPowerMomentRadial

/-! ### Tent-power moments and inverse tent-power signed moments -/

section TentPowerMoment

/-- The tent-power moment $\int_{[0, 1]} (1 - |1 - 2 t|^q) \rho(t) \, \mathrm{d}t$ of a weight
function `ρ : ℝ → ℝ` at exponent `q`. -/
noncomputable def tentPowerMoment (ρ : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (1 - |1 - 2 * t| ^ q) * ρ t

theorem tentPowerMoment_def (ρ : ℝ → ℝ) (q : ℝ) :
    tentPowerMoment ρ q = ∫ t in Icc (0 : ℝ) 1, (1 - |1 - 2 * t| ^ q) * ρ t :=
  rfl

private lemma abs_one_sub_two_mul_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |1 - 2 * t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma abs_one_sub_two_mul_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |1 - 2 * t| < 1 :=
  abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma integrableOn_tent_rpow_mul {ρ : ℝ → ℝ} {q : ℝ}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume) (hq : 0 < q) :
    IntegrableOn (fun t ↦ |1 - 2 * t| ^ q * ρ t) (Icc (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun t : ℝ ↦ |1 - 2 * t| ^ q) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).abs).rpow_const
      fun _ ↦ Or.inr hq.le
  refine hρ_int.norm.mono' (hcont.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  calc
    |1 - 2 * t| ^ q * ‖ρ t‖ ≤ 1 * ‖ρ t‖ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_one (abs_nonneg _) (abs_one_sub_two_mul_le_one ht) hq.le)
        (norm_nonneg _)
    _ = ‖ρ t‖ := one_mul _

private lemma integrableOn_one_sub_tent_rpow_mul {ρ : ℝ → ℝ} {q : ℝ}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume) (hq : 0 < q) :
    IntegrableOn (fun t ↦ (1 - |1 - 2 * t| ^ q) * ρ t) (Icc (0 : ℝ) 1) volume := by
  have hsub : (fun t ↦ (1 - |1 - 2 * t| ^ q) * ρ t) =
      fun t ↦ ρ t - |1 - 2 * t| ^ q * ρ t := by
    ext t
    ring
  rw [hsub]
  exact hρ_int.sub (integrableOn_tent_rpow_mul hρ_int hq)

/-- Positivity of `tentPowerMoment ρ q` for `q > 0` whenever `ρ` is integrable, almost everywhere
nonnegative on `[0, 1]`, and has strictly positive integral over `[0, 1]`. -/
theorem tentPowerMoment_pos {ρ : ℝ → ℝ} {q : ℝ}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume)
    (hρ_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t)
    (hρ_pos : 0 < ∫ t in Icc (0 : ℝ) 1, ρ t) (hq : 0 < q) :
    0 < tentPowerMoment ρ q := by
  rw [tentPowerMoment_def]
  have hnonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ (1 - |1 - 2 * t| ^ q) * ρ t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hρ_nonneg] with t ht hρt
    have hle : |1 - 2 * t| ^ q ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (abs_one_sub_two_mul_le_one ht) hq.le
    exact mul_nonneg (sub_nonneg.mpr hle) hρt
  have hge : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (1 - |1 - 2 * t| ^ q) * ρ t :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  have hae_zero :
      (fun t ↦ (1 - |1 - 2 * t| ^ q) * ρ t) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg
      (integrableOn_one_sub_tent_rpow_mul hρ_int hq)).mp hzero.symm
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hρ_ae_zero : ρ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    filter_upwards [hae_zero, hae_Ioo] with t ht_zero ht_Ioo
    have hpos : 0 < 1 - |1 - 2 * t| ^ q :=
      sub_pos.mpr (Real.rpow_lt_one (abs_nonneg _) (abs_one_sub_two_mul_lt_one ht_Ioo) hq)
    exact (mul_eq_zero.mp ht_zero).resolve_left hpos.ne'
  have hρ_int_zero : ∫ t in Icc (0 : ℝ) 1, ρ t = 0 := by
    rw [integral_congr_ae hρ_ae_zero, Pi.zero_def, integral_zero]
  linarith

/-- Monotonicity of `q ↦ tentPowerMoment ρ q` for `0 < q₁ ≤ q₂` under an integrable a.e.
nonnegative weight `ρ` on `[0, 1]`. -/
theorem tentPowerMoment_mono {ρ : ℝ → ℝ} {q₁ q₂ : ℝ}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume)
    (hρ_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    tentPowerMoment ρ q₁ ≤ tentPowerMoment ρ q₂ := by
  rw [tentPowerMoment_def, tentPowerMoment_def]
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  refine integral_mono_ae (integrableOn_one_sub_tent_rpow_mul hρ_int hq₁)
    (integrableOn_one_sub_tent_rpow_mul hρ_int hq₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hρ_nonneg] with t ht hρt
  have hpow : |1 - 2 * t| ^ q₂ ≤ |1 - 2 * t| ^ q₁ := by
    rcases eq_or_lt_of_le (abs_nonneg (1 - 2 * t)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hq₂.ne', Real.zero_rpow hq₁.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos (abs_one_sub_two_mul_le_one ht) hq
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hpow 1) hρt

/-- Closed-form evaluation of the tent-power moment for the constant density `ρ ≡ 1`:
`tentPowerMoment (fun _ ↦ 1) q = q / (q + 1)` for every `q > 0`. -/
theorem tentPowerMoment_const_one {q : ℝ} (hq : 0 < q) :
    tentPowerMoment (fun _ ↦ 1) q = q / (q + 1) := by
  rw [tentPowerMoment_def]
  simp_rw [mul_one]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun t : ℝ ↦ |1 - 2 * t| ^ q) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).abs).rpow_const
      fun _ ↦ Or.inr hq.le
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hhalf_left : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |1 - 2 * t| ^ q = 1 / (2 * (q + 1)) := by
    have hcongr : EqOn (fun t : ℝ ↦ |1 - 2 * t| ^ q) (fun t : ℝ ↦ (1 - 2 * t) ^ q)
        (uIcc (0 : ℝ) (1 / 2)) := by
      intro t ht
      dsimp only
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      rw [abs_of_nonneg (by linarith [ht.2])]
    rw [intervalIntegral.integral_congr hcongr]
    have hsub :=
      intervalIntegral.integral_comp_mul_sub (f := fun u : ℝ ↦ u ^ q)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (-2 : ℝ)) (d := (-1 : ℝ)) (by norm_num)
    have hrewrite :
        (fun x : ℝ ↦ (-2 * x - (-1)) ^ q) = fun x : ℝ ↦ (1 - 2 * x) ^ q := by
      ext x; ring_nf
    rw [hrewrite] at hsub
    have h1 : (-2 : ℝ) * (1 / 2) - (-1) = 0 := by norm_num
    have h0 : (-2 : ℝ) * 0 - (-1) = 1 := by norm_num
    rw [h0, h1, smul_eq_mul, integral_rpow (Or.inl (by linarith : -1 < q)),
      Real.zero_rpow (by linarith : q + 1 ≠ 0), Real.one_rpow] at hsub
    have hq1 : q + 1 ≠ 0 := by linarith
    rw [hsub]
    field_simp [hq1]
    ring
  have hhalf_right : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), |1 - 2 * t| ^ q = 1 / (2 * (q + 1)) := by
    have hcongr : EqOn (fun t : ℝ ↦ |1 - 2 * t| ^ q) (fun t : ℝ ↦ (2 * t - 1) ^ q)
        (uIcc (1 / 2 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      rw [abs_of_nonpos (by linarith [ht.1]), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hsub :=
      intervalIntegral.integral_comp_mul_sub (f := fun u : ℝ ↦ u ^ q)
        (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) (c := (2 : ℝ)) (d := (1 : ℝ)) (by norm_num)
    have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [h0, h1, smul_eq_mul, integral_rpow (Or.inl (by linarith : -1 < q)),
      Real.zero_rpow (by linarith : q + 1 ≠ 0), Real.one_rpow] at hsub
    have hq1 : q + 1 ≠ 0 := by linarith
    rw [hsub]
    field_simp [hq1]
    ring
  have htotal : ∫ t in (0 : ℝ)..(1 : ℝ), |1 - 2 * t| ^ q = 1 / (q + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
      hhalf_left, hhalf_right]
    have hq1 : q + 1 ≠ 0 := by linarith
    field_simp [hq1]
    ring
  rw [htotal]
  have hq1 : q + 1 ≠ 0 := by linarith
  field_simp [hq1]
  ring

end TentPowerMoment

section SignedInvTentPowerMomentBasic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The inverse tent-power signed moment
$\int_{(0, \infty)} (\mathrm{tentPowerMoment}(\rho, q))^{-1} \lVert u \rVert^q \, \mathrm{d}\mu(q)$
associated with a weight `ρ : ℝ → ℝ` and a signed measure `μ` on `ℝ`. -/
noncomputable def signedInvTentPowerMoment (ρ : ℝ → ℝ) (μ : SignedMeasure ℝ) (u : E) : ℝ :=
  ∫ᵛ q in Ioi (0 : ℝ), (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q ∂<•μ

theorem signedInvTentPowerMoment_def (ρ : ℝ → ℝ) (μ : SignedMeasure ℝ) (u : E) :
    signedInvTentPowerMoment ρ μ u =
      ∫ᵛ q in Ioi (0 : ℝ), (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q ∂<•μ :=
  rfl

@[simp]
theorem signedInvTentPowerMoment_zero (ρ : ℝ → ℝ) (μ : SignedMeasure ℝ) :
    signedInvTentPowerMoment ρ μ (0 : E) = 0 := by
  rw [signedInvTentPowerMoment_def]
  refine VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
  rw [norm_zero, Real.zero_rpow (ne_of_gt hq), mul_zero]

@[simp]
theorem signedInvTentPowerMoment_neg (ρ : ℝ → ℝ) (μ : SignedMeasure ℝ) (u : E) :
    signedInvTentPowerMoment ρ μ (-u) = signedInvTentPowerMoment ρ μ u := by
  simp [signedInvTentPowerMoment_def]

@[simp]
theorem signedInvTentPowerMoment_zero_measure (ρ : ℝ → ℝ) (u : E) :
    signedInvTentPowerMoment ρ (0 : SignedMeasure ℝ) u = 0 := by
  simp [signedInvTentPowerMoment_def]

/-- Evaluation of `signedInvTentPowerMoment` on a scaled Dirac signed measure supported at
`q > 0`. -/
theorem signedInvTentPowerMoment_smul_dirac (ρ : ℝ → ℝ) {a q : ℝ} (hq : 0 < q) (u : E) :
    signedInvTentPowerMoment ρ (a • (Measure.dirac q).toSignedMeasure) u =
      a * (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q := by
  rw [signedInvTentPowerMoment_def,
    SignedMeasure.setIntegral_smul_dirac_of_mem a measurableSet_Ioi hq, mul_assoc]

/-- Under integrability of both `q ↦ ‖u‖ ^ q` and `q ↦ (tentPowerMoment ρ q)⁻¹` on `(0, ∞)`,
their product `q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q` is integrable on `(0, ∞)` whenever `ρ` is
integrable, a.e. nonnegative, and has positive integral on `[0, 1]`. -/
theorem integrableOn_inv_tentPowerMoment_mul_rpow {ρ : ℝ → ℝ} {ν : Measure ℝ} {u : E}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume)
    (hρ_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t)
    (hρ_pos : 0 < ∫ t in Icc (0 : ℝ) 1, ρ t)
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) ν)
    (hρ_inv : IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹) (Ioi (0 : ℝ)) ν) :
    IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q) (Ioi (0 : ℝ)) ν := by
  have hdom : IntegrableOn
      (fun q ↦ max 1 ‖u‖ * (tentPowerMoment ρ q)⁻¹ + (tentPowerMoment ρ 1)⁻¹ * ‖u‖ ^ q)
      (Ioi (0 : ℝ)) ν :=
    (hρ_inv.const_mul (max 1 ‖u‖)).add (hu.const_mul (tentPowerMoment ρ 1)⁻¹)
  refine hdom.mono'
    (hρ_inv.aestronglyMeasurable.mul (measurable_const.pow measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  have hpos_q : 0 < tentPowerMoment ρ q := tentPowerMoment_pos hρ_int hρ_nonneg hρ_pos hq
  have hpos_1 : 0 < tentPowerMoment ρ 1 := tentPowerMoment_pos hρ_int hρ_nonneg hρ_pos zero_lt_one
  have hinv_q_nonneg : 0 ≤ (tentPowerMoment ρ q)⁻¹ := inv_nonneg.mpr hpos_q.le
  have hinv_1_nonneg : 0 ≤ (tentPowerMoment ρ 1)⁻¹ := inv_nonneg.mpr hpos_1.le
  have hpow_nonneg : 0 ≤ ‖u‖ ^ q := Real.rpow_nonneg (norm_nonneg u) q
  rw [Real.norm_of_nonneg (mul_nonneg hinv_q_nonneg hpow_nonneg)]
  rcases le_or_gt q 1 with hq1 | hq1
  · have hpow_le : ‖u‖ ^ q ≤ max 1 ‖u‖ := by
      rcases le_total ‖u‖ 1 with hu1 | hu1
      · exact (Real.rpow_le_one (norm_nonneg u) hu1 hq.le).trans (le_max_left 1 ‖u‖)
      · calc
          ‖u‖ ^ q ≤ ‖u‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hq1
          _ = ‖u‖ := Real.rpow_one ‖u‖
          _ ≤ max 1 ‖u‖ := le_max_right 1 ‖u‖
    have hfirst : (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q ≤ max 1 ‖u‖ * (tentPowerMoment ρ q)⁻¹ := by
      rw [mul_comm (max 1 ‖u‖)]
      exact mul_le_mul_of_nonneg_left hpow_le hinv_q_nonneg
    linarith [mul_nonneg hinv_1_nonneg hpow_nonneg]
  · have hmono : tentPowerMoment ρ 1 ≤ tentPowerMoment ρ q :=
      tentPowerMoment_mono hρ_int hρ_nonneg zero_lt_one hq1.le
    have hinv_le : (tentPowerMoment ρ q)⁻¹ ≤ (tentPowerMoment ρ 1)⁻¹ :=
      inv_anti₀ hpos_1 hmono
    have hsecond : (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q ≤ (tentPowerMoment ρ 1)⁻¹ * ‖u‖ ^ q :=
      mul_le_mul_of_nonneg_right hinv_le hpow_nonneg
    have hmax_nonneg : 0 ≤ max 1 ‖u‖ := le_trans zero_le_one (le_max_left 1 ‖u‖)
    linarith [mul_nonneg hmax_nonneg hinv_q_nonneg]

end SignedInvTentPowerMomentBasic

section SignedInvTentPowerMomentRadial

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial continuity of `s ↦ signedInvTentPowerMoment ρ μ (s • u)` on `[-1, 1]`. -/
theorem continuousOn_signedInvTentPowerMoment_smul_Icc {ρ : ℝ → ℝ} {μ : SignedMeasure ℝ} {u : E}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume)
    (hρ_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t)
    (hρ_pos : 0 < ∫ t in Icc (0 : ℝ) 1, ρ t)
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation)
    (hρ_inv : IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹) (Ioi (0 : ℝ)) μ.totalVariation) :
    ContinuousOn (fun s : ℝ ↦ signedInvTentPowerMoment ρ μ (s • u)) (Icc (-1) 1) := by
  have hvar : (μ.restrict (Ioi (0 : ℝ))).variation = μ.totalVariation.restrict (Ioi (0 : ℝ)) := by
    rw [VectorMeasure.variation_restrict measurableSet_Ioi,
      SignedMeasure.totalVariation_eq_variation]
  have hbound_int :
      IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation :=
    integrableOn_inv_tentPowerMoment_mul_rpow hρ_int hρ_nonneg hρ_pos hu hρ_inv
  simp_rw [signedInvTentPowerMoment_def]
  refine VectorMeasure.continuousOn_of_dominated
    (bound := fun q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q)
    (fun s _ ↦ ?_) (fun s hs ↦ ?_) (hvar ▸ hbound_int) ?_
  · rw [hvar]
    exact hρ_inv.aestronglyMeasurable.mul
      (measurable_const.pow measurable_id).aestronglyMeasurable
  · rw [hvar]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hinv_nonneg : 0 ≤ (tentPowerMoment ρ q)⁻¹ :=
      inv_nonneg.mpr (tentPowerMoment_pos hρ_int hρ_nonneg hρ_pos hq).le
    rw [Real.norm_of_nonneg (mul_nonneg hinv_nonneg (Real.rpow_nonneg (norm_nonneg _) q))]
    exact mul_le_mul_of_nonneg_left (norm_smul_rpow_le (abs_le.mpr hs) u hq) hinv_nonneg
  · rw [hvar]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact (continuous_const.mul
      (((continuous_id.smul continuous_const).norm).rpow_const fun _ ↦ Or.inr hq.le)).continuousOn

/-- Resolvent integral identity relating the tent-weighted average of `signedInvTentPowerMoment`
along `|1 - 2 t| • u` to `signedPosRayPowerMoment` for a normalized density `ρ` on `[0, 1]`. -/
theorem setIntegral_signedInvTentPowerMoment_resolvent {ρ : ℝ → ℝ} {μ : SignedMeasure ℝ} {u : E}
    (hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume)
    (hρ_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t)
    (hρ_one : ∫ t in Icc (0 : ℝ) 1, ρ t = 1)
    (hu : IntegrableOn (fun q ↦ ‖u‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation)
    (hρ_inv : IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹) (Ioi (0 : ℝ)) μ.totalVariation) :
    (∫ t in Icc (0 : ℝ) 1, signedInvTentPowerMoment ρ μ (|1 - 2 * t| • u) * ρ t) +
      signedPosRayPowerMoment μ u = signedInvTentPowerMoment ρ μ u := by
  have hρ_pos : 0 < ∫ t in Icc (0 : ℝ) 1, ρ t := by linarith
  have hprod_int :
      IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation :=
    integrableOn_inv_tentPowerMoment_mul_rpow hρ_int hρ_nonneg hρ_pos hu hρ_inv
  let F : ℝ → ℝ → ℝ := fun q t ↦ ((tentPowerMoment ρ q)⁻¹ * ‖|1 - 2 * t| • u‖ ^ q) * ρ t
  have hF_eq : ∀ q t, F q t = ((tentPowerMoment ρ q)⁻¹ * (|1 - 2 * t| ^ q * ‖u‖ ^ q)) * ρ t := by
    intro q t
    simp only [F, norm_smul_rpow_eq, abs_abs]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have hfun : Function.uncurry F = fun p : ℝ × ℝ ↦
        ((tentPowerMoment ρ p.1)⁻¹ * (|1 - 2 * p.2| ^ p.1 * ‖u‖ ^ p.1)) * ρ p.2 := by
      ext ⟨q, t⟩
      exact hF_eq q t
    rw [hfun]
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (tentPowerMoment ρ p.1)⁻¹)
        ((μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      hρ_inv.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |1 - 2 * p.2| ^ p.1)
        ((μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      ((continuous_abs.measurable.comp
        (measurable_const.sub (measurable_const.mul measurable_snd))).pow
        measurable_fst).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖u‖ ^ p.1)
        ((μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      (measurable_const.pow measurable_fst).aestronglyMeasurable
    have h4 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ρ p.2)
        ((μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      hρ_int.aestronglyMeasurable.comp_snd
    exact (h1.mul (h2.mul h3)).mul h4
  have hF_int : Integrable (Function.uncurry F)
      ((μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    refine (hprod_int.mul_prod hρ_int.norm).mono' hF_meas ?_
    have hmem : ∀ᵐ p : ℝ × ℝ
        ∂(μ.totalVariation.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1)),
        p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Icc)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ⟨hq, ht⟩
    filter_upwards [hmem] with ⟨q, t⟩ ⟨hq, ht⟩
    simp only [Function.uncurry_apply_pair, hF_eq q t, Real.norm_eq_abs, abs_mul]
    have hinv_nonneg : 0 ≤ (tentPowerMoment ρ q)⁻¹ :=
      inv_nonneg.mpr (tentPowerMoment_pos hρ_int hρ_nonneg hρ_pos hq).le
    have htent_le : |1 - 2 * t| ^ q ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (abs_one_sub_two_mul_le_one ht) hq.le
    have htent_nonneg : 0 ≤ |1 - 2 * t| ^ q := Real.rpow_nonneg (abs_nonneg _) q
    have hpow_nonneg : 0 ≤ ‖u‖ ^ q := Real.rpow_nonneg (norm_nonneg u) q
    rw [abs_of_nonneg hinv_nonneg, abs_of_nonneg htent_nonneg, abs_of_nonneg hpow_nonneg]
    have hle : (tentPowerMoment ρ q)⁻¹ * (|1 - 2 * t| ^ q * ‖u‖ ^ q) ≤
        (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q := by
      refine mul_le_mul_of_nonneg_left ?_ hinv_nonneg
      calc
        |1 - 2 * t| ^ q * ‖u‖ ^ q ≤ 1 * ‖u‖ ^ q :=
          mul_le_mul_of_nonneg_right htent_le hpow_nonneg
        _ = ‖u‖ ^ q := one_mul _
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have houter :
      (∫ t in Icc (0 : ℝ) 1, signedInvTentPowerMoment ρ μ (|1 - 2 * t| • u) * ρ t) =
        ∫ t in Icc (0 : ℝ) 1, (∫ᵛ q in Ioi (0 : ℝ), F q t ∂<•μ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [signedInvTentPowerMoment_def, mul_comm, ← smul_eq_mul, ← VectorMeasure.integral_fun_smul]
    simp_rw [smul_eq_mul, mul_comm (ρ t), F]
  have hinner : EqOn (fun q ↦ ∫ t in Icc (0 : ℝ) 1, F q t)
      (fun q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q - ‖u‖ ^ q) (Ioi (0 : ℝ)) := by
    intro q hq
    dsimp only
    have hpull : (fun t ↦ F q t) =
        fun t ↦ ((tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q) * (|1 - 2 * t| ^ q * ρ t) := by
      ext t
      rw [hF_eq q t]
      ring
    rw [hpull, integral_const_mul]
    have htent_eq : tentPowerMoment ρ q =
        (∫ t in Icc (0 : ℝ) 1, ρ t) - (∫ t in Icc (0 : ℝ) 1, |1 - 2 * t| ^ q * ρ t) := by
      rw [tentPowerMoment_def, ← integral_sub hρ_int (integrableOn_tent_rpow_mul hρ_int hq)]
      congr 1
      ext t
      ring
    have hint_tent : ∫ t in Icc (0 : ℝ) 1, |1 - 2 * t| ^ q * ρ t = 1 - tentPowerMoment ρ q := by
      linarith [htent_eq, hρ_one]
    rw [hint_tent]
    have hne : tentPowerMoment ρ q ≠ 0 := (tentPowerMoment_pos hρ_int hρ_nonneg hρ_pos hq).ne'
    field_simp [hne]
  have hvar : (μ.restrict (Ioi (0 : ℝ))).variation = μ.totalVariation.restrict (Ioi (0 : ℝ)) := by
    rw [VectorMeasure.variation_restrict measurableSet_Ioi,
      SignedMeasure.totalVariation_eq_variation]
  have hprod_int' : (μ.restrict (Ioi (0 : ℝ))).Integrable
      fun q ↦ (tentPowerMoment ρ q)⁻¹ * ‖u‖ ^ q := by
    rwa [VectorMeasure.Integrable, hvar]
  have hu' : (μ.restrict (Ioi (0 : ℝ))).Integrable fun q ↦ ‖u‖ ^ q := by
    rwa [VectorMeasure.Integrable, hvar]
  have hswap :
      (∫ t in Icc (0 : ℝ) 1, signedInvTentPowerMoment ρ μ (|1 - 2 * t| • u) * ρ t) =
        signedInvTentPowerMoment ρ μ u - signedPosRayPowerMoment μ u := by
    rw [houter, SignedMeasure.setIntegral_setIntegral_swap μ volume measurableSet_Ioi hF_int,
      VectorMeasure.setIntegral_congr_fun hinner,
      VectorMeasure.integral_fun_sub hprod_int' hu',
      signedInvTentPowerMoment_def, signedPosRayPowerMoment_def]
  linarith

end SignedInvTentPowerMomentRadial

/-! ### Non-vacuity witnesses on `ℝ` -/

section Witnesses

/-- Concrete evaluation `tentPowerMoment (fun _ ↦ 1) 2 = 2 / 3`. -/
theorem tentPowerMoment_const_one_two :
    tentPowerMoment (fun _ ↦ 1) (2 : ℝ) = 2 / 3 := by
  rw [tentPowerMoment_const_one (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Nontrivial positive witness on `ℝ` using the Dirac signed measure at `q = 2` and constant
density `ρ ≡ 1`, showing all hypotheses of `setIntegral_signedInvTentPowerMoment_resolvent` are
jointly satisfied with explicit nonzero moment values. -/
theorem signedInvTentPowerMoment_dirac_two_witness :
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let μ : SignedMeasure ℝ := (1 : ℝ) • (Measure.dirac (2 : ℝ)).toSignedMeasure
    IntegrableOn ρ (Icc (0 : ℝ) 1) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t) ∧
      (∫ t in Icc (0 : ℝ) 1, ρ t) = 1 ∧
      IntegrableOn (fun q ↦ ‖(2 : ℝ)‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation ∧
      IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹) (Ioi (0 : ℝ)) μ.totalVariation ∧
      signedPosRayPowerMoment μ (2 : ℝ) = 4 ∧
      signedInvTentPowerMoment ρ μ (2 : ℝ) = 6 := by
  intro ρ μ
  classical
  have hρ_int : IntegrableOn ρ (Icc (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hρ_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ t :=
    Eventually.of_forall fun _ ↦ zero_le_one
  have hρ_one : ∫ t in Icc (0 : ℝ) 1, ρ t = 1 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have htv : μ.totalVariation = Measure.dirac (2 : ℝ) := by
    dsimp only [μ]
    rw [SignedMeasure.totalVariation_smul_dirac]
    simp
  have hdirac : (Measure.dirac (2 : ℝ)).restrict (Ioi (0 : ℝ)) = Measure.dirac (2 : ℝ) := by
    rw [restrict_dirac' measurableSet_Ioi]
    simp [mem_Ioi]
  have hu : IntegrableOn (fun q ↦ ‖(2 : ℝ)‖ ^ q) (Ioi (0 : ℝ)) μ.totalVariation := by
    rw [IntegrableOn, htv, hdirac]
    exact integrable_dirac eNorm_lt_top
  have hρ_inv : IntegrableOn (fun q ↦ (tentPowerMoment ρ q)⁻¹) (Ioi (0 : ℝ)) μ.totalVariation := by
    rw [IntegrableOn, htv, hdirac]
    exact integrable_dirac eNorm_lt_top
  have hpos : signedPosRayPowerMoment μ (2 : ℝ) = 4 := by
    rw [signedPosRayPowerMoment_smul_dirac (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hinv : signedInvTentPowerMoment ρ μ (2 : ℝ) = 6 := by
    rw [signedInvTentPowerMoment_smul_dirac ρ (by norm_num : (0 : ℝ) < 2),
      tentPowerMoment_const_one_two]
    norm_num
  exact ⟨hρ_int, hρ_nonneg, hρ_one, hu, hρ_inv, hpos, hinv⟩

/-- Negative-weight Dirac witness on `ℝ` distinguishing `signedPosRayPowerMoment` (which can take
strictly negative values) from the nonnegative unsigned transform `posRayPowerMoment`. -/
theorem signedPosRayPowerMoment_neg_dirac_two_witness :
    signedPosRayPowerMoment ((-1 : ℝ) • (Measure.dirac (2 : ℝ)).toSignedMeasure) (2 : ℝ) = -4 := by
  rw [signedPosRayPowerMoment_smul_dirac (by norm_num : (0 : ℝ) < 2)]
  norm_num

end Witnesses

end MeasureTheory
