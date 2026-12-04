module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.RadialMajorant
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Pointwise Muckenhoupt $A_1$ Weights, Power Compression, and Radial Mollification

This module develops the pointwise Muckenhoupt $A_1$ classes `IsPointwiseA1With`, `IsPointwiseA1`,
and lower-semicontinuous `IsPointwiseA1Star` on pseudometric measure spaces together with the
pointwise characteristic `pointwiseA1Const`. We establish characterization equivalences on balls
and ball infima, inclusion into `IsMuckenhouptOne`, local finiteness of `μ.withDensity w`, the
unit lower bound `1 ≤ pointwiseA1Const μ w`, and fractional power compression (`0 ≤ δ ≤ 1`).

On finite-dimensional real inner product spaces equipped with Lebesgue measure, we construct the
explicit $C^\infty$ compactly supported radially decreasing bump `explicitRadialBump` and
normalized mollifier `explicitRadialMollifier`, prove pointwise radial-majorant domination at
every point, weighted $L^1(w)$ approximate-identity convergence, the global decay lower bound
$w(x) \ge c (\|x\| + 1)^{-\dim E}$, and strict separation witnesses for
$A_1^* \subsetneq A_1^{\mathrm{pt}} \subsetneq A_1$.

## Main declarations

* `MeasureTheory.IsPointwiseA1With`, `MeasureTheory.pointwiseA1Const`,
  `MeasureTheory.IsPointwiseA1`, `MeasureTheory.IsPointwiseA1Star`: pointwise $A_1$ predicates and
  characteristic with `_def`, `_iff`, ball/infimum characterizations, and `withDensity` local
  finiteness.
* `MeasureTheory.uncenteredMaximalFunction_le_pointwiseA1Const_mul`,
  `MeasureTheory.one_le_pointwiseA1Const`,
  `MeasureTheory.IsPointwiseA1Star.one_le_pointwiseA1Const`,
  `MeasureTheory.IsPointwiseA1.isMuckenhouptOne`: attainment, unit lower bound, and inclusion into
  almost-everywhere $A_1$.
* `MeasureTheory.IsPointwiseA1With.rpow`, `MeasureTheory.pointwiseA1Const_rpow_le`,
  `MeasureTheory.IsPointwiseA1.rpow`, `MeasureTheory.IsPointwiseA1Star.rpow`: fractional power
  compression for `0 ≤ δ ≤ 1`.
* `MeasureTheory.explicitRadialBump`, `MeasureTheory.explicitRadialMollifier`,
  `MeasureTheory.lintegral_radialAntitone_mul_le_pointwiseA1`,
  `MeasureTheory.tendsto_lintegral_enorm_convolution_sub_mul_weight`,
  `MeasureTheory.tendsto_lintegral_enorm_explicitRadialMollifier_convolution_sub_mul_weight`,
  `MeasureTheory.exists_const_mul_norm_add_one_pow_neg_le_of_isPointwiseA1With`,
  `MeasureTheory.IsPointwiseA1.exists_const_mul_norm_add_one_pow_neg_le`: explicit smooth radial
  mollifier, everywhere convolution bound, weighted $L^1(w)$ approximate identity, and global
  polynomial decay lower bound.
* `MeasureTheory.exists_isPointwiseA1_and_not_isPointwiseA1Star_real`,
  `MeasureTheory.exists_isMuckenhouptOne_and_not_isPointwiseA1_real`: concrete separation
  witnesses on `ℝ` under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Pointwise $A_1$ Definitions and Basic API -/

section PointwiseA1Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A weight `w : X → ℝ≥0∞` satisfies the pointwise Muckenhoupt $A_1$ condition with constant
`C : ℝ≥0` with respect to `μ` if `uncenteredMaximalFunction μ w x ≤ C * w x` for every `x : X`. -/
def IsPointwiseA1With (C : ℝ≥0) (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ (C : ℝ≥0∞) * w x

/-- Definitional unfolding of `MeasureTheory.IsPointwiseA1With`. -/
theorem isPointwiseA1With_def (C : ℝ≥0) (μ : Measure X) (w : X → ℝ≥0∞) :
    IsPointwiseA1With C μ w =
      (∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ (C : ℝ≥0∞) * w x) := (rfl)

@[simp, grind =]
theorem isPointwiseA1With_iff {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1With C μ w ↔
      ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ (C : ℝ≥0∞) * w x := (Iff.rfl)

/-- The pointwise Muckenhoupt $A_1(\mu)$ characteristic of `w : X → ℝ≥0∞`. -/
noncomputable def pointwiseA1Const (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x}

/-- Definitional unfolding of `MeasureTheory.pointwiseA1Const`. -/
theorem pointwiseA1Const_def (μ : Measure X) (w : X → ℝ≥0∞) :
    pointwiseA1Const μ w =
      sInf {K : ℝ≥0∞ | ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x} := (rfl)

/-- A weight `w : X → ℝ≥0∞` is a pointwise Muckenhoupt $A_1(\mu)$ weight if it is
`μ`-almost everywhere measurable, integrable on every open ball, everywhere positive, and
satisfies `IsPointwiseA1With C μ w` for some `C : ℝ≥0`. -/
def IsPointwiseA1 (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) ∧
    (∀ x : X, 0 < w x) ∧ ∃ C : ℝ≥0, IsPointwiseA1With C μ w

/-- Definitional unfolding of `MeasureTheory.IsPointwiseA1`. -/
theorem isPointwiseA1_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsPointwiseA1 μ w =
      (AEMeasurable w μ ∧ (∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) ∧
        (∀ x : X, 0 < w x) ∧ ∃ C : ℝ≥0, IsPointwiseA1With C μ w) := (rfl)

@[simp, grind =]
theorem isPointwiseA1_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1 μ w ↔
      AEMeasurable w μ ∧ (∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) ∧
        (∀ x : X, 0 < w x) ∧ ∃ C : ℝ≥0, IsPointwiseA1With C μ w := (Iff.rfl)

/-- A weight `w : X → ℝ≥0∞` belongs to the lower-semicontinuous pointwise Muckenhoupt class
$A_1^*(\mu)$ if it is lower semicontinuous and satisfies `IsPointwiseA1 μ w`. -/
def IsPointwiseA1Star (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  LowerSemicontinuous w ∧ IsPointwiseA1 μ w

/-- Definitional unfolding of `MeasureTheory.IsPointwiseA1Star`. -/
theorem isPointwiseA1Star_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsPointwiseA1Star μ w = (LowerSemicontinuous w ∧ IsPointwiseA1 μ w) := (rfl)

@[simp, grind =]
theorem isPointwiseA1Star_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1Star μ w ↔ LowerSemicontinuous w ∧ IsPointwiseA1 μ w := (Iff.rfl)

end PointwiseA1Defs

section PointwiseA1API

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ae_lt_top_of_lintegral_ball {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ)
    (hw_loc : ∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) :
    ∀ᵐ x ∂μ, w x < ∞ := by
  rcases isEmpty_or_nonempty X with hE | hne
  · exact .of_forall fun x ↦ isEmptyElim x
  obtain ⟨x₀⟩ := hne
  let u : X → ℝ≥0∞ := hw_meas.mk w
  have hu_meas : Measurable u := hw_meas.measurable_mk
  have hu_ae : w =ᵐ[μ] u := hw_meas.ae_eq_mk
  let S : Set X := {y : X | u y = ∞}
  have hS_meas : MeasurableSet S := hu_meas (measurableSet_singleton ∞)
  have hS_ball : ∀ n : ℕ, μ (S ∩ ball x₀ (n + 1 : ℝ)) = 0 := by
    intro n
    have hr : (0 : ℝ) < n + 1 := by positivity
    have hu_int : ∫⁻ y in ball x₀ (n + 1 : ℝ), u y ∂μ < ∞ := by
      rw [lintegral_congr_ae (ae_restrict_of_ae hu_ae.symm)]
      exact hw_loc x₀ hr
    have hmul_le : ∞ * (μ.restrict (ball x₀ (n + 1 : ℝ))) S ≤
        ∫⁻ y in ball x₀ (n + 1 : ℝ), u y ∂μ :=
      calc ∞ * (μ.restrict (ball x₀ (n + 1 : ℝ))) S
          = ∫⁻ _ in S, ∞ ∂(μ.restrict (ball x₀ (n + 1 : ℝ))) :=
            (setLIntegral_const S ∞).symm
        _ ≤ ∫⁻ y in S, u y ∂(μ.restrict (ball x₀ (n + 1 : ℝ))) :=
            setLIntegral_mono_ae' hS_meas (.of_forall fun y hy ↦ by
              change u y = ∞ at hy; rw [hy])
        _ ≤ ∫⁻ y in ball x₀ (n + 1 : ℝ), u y ∂μ := setLIntegral_le_lintegral _ _
    have hzero : (μ.restrict (ball x₀ (n + 1 : ℝ))) S = 0 := by
      by_contra hne'
      rw [ENNReal.top_mul hne'] at hmul_le
      exact lt_irrefl ∞ (hmul_le.trans_lt hu_int)
    rwa [Measure.restrict_apply hS_meas] at hzero
  have hS_eq : S = ⋃ n : ℕ, (S ∩ ball x₀ (n + 1 : ℝ)) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_ball]
    refine ⟨fun hy ↦ ?_, fun ⟨_, hy, _⟩ ↦ hy⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
    exact ⟨n, hy, hn.trans (by linarith)⟩
  have hS_null : μ S = 0 := by
    rw [hS_eq]
    exact measure_iUnion_null hS_ball
  have hu_lt : ∀ᵐ y ∂μ, u y < ∞ := by
    rw [ae_iff]
    simpa only [S, not_lt, top_le_iff] using hS_null
  filter_upwards [hu_ae, hu_lt] with y hy hy_lt
  rwa [hy]

omit [PseudoMetricSpace X] in
private lemma setLIntegral_ball_pos_of_aemeasurable_pos {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ x : X, 0 < w x) {s : Set X} (hs0 : μ s ≠ 0) :
    0 < ∫⁻ y in s, w y ∂μ := by
  by_contra hle
  have hint0 : ∫⁻ y in s, w y ∂μ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  let u : X → ℝ≥0∞ := hw_meas.mk w
  have hu_meas : Measurable u := hw_meas.measurable_mk
  have hu_ae : w =ᵐ[μ] u := hw_meas.ae_eq_mk
  have hu_int0 : ∫⁻ y in s, u y ∂μ = 0 := by
    rwa [lintegral_congr_ae (ae_restrict_of_ae hu_ae.symm)]
  have hu_ae0 : ∀ᵐ y ∂(μ.restrict s), u y = 0 := (lintegral_eq_zero_iff hu_meas).mp hu_int0
  have hZ_meas : MeasurableSet {y : X | u y ≠ 0} := (hu_meas (measurableSet_singleton 0)).compl
  have hZ_null : μ ({y : X | u y ≠ 0} ∩ s) = 0 := by
    rw [← Measure.restrict_apply hZ_meas]
    simpa [ae_iff] using hu_ae0
  have hsub : s ⊆ {y : X | w y ≠ u y} ∪ ({y : X | u y ≠ 0} ∩ s) := fun y hy ↦ by
    by_cases heq : w y = u y
    · right
      exact ⟨show u y ≠ 0 from by rw [← heq]; exact (hw_pos y).ne', hy⟩
    · left; exact heq
  exact hs0 (measure_mono_null hsub (measure_union_null (ae_iff.mp hu_ae) hZ_null))

private lemma forall_uncenteredMaximalFunction_le_iff_ball (K : ℝ≥0∞) (μ : Measure X)
    (w : X → ℝ≥0∞) :
    (∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x) ↔
      ∀ (c : X) (r : ℝ), 0 < r → ∀ x ∈ ball c r, ⨍⁻ y in ball c r, w y ∂μ ≤ K * w x := by
  refine ⟨fun h c _ _ x hx ↦ ?_, fun h x ↦ TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_⟩
  · simpa only [eNorm_eq_self] using
      (TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hx).trans (h x)
  · simpa only [eNorm_eq_self] using h c r (pos_of_mem_ball hx) x hx

/-- Ball-average characterization of `IsPointwiseA1With`. -/
theorem isPointwiseA1With_iff_ball {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1With C μ w ↔
      ∀ (c : X) (r : ℝ), 0 < r → ∀ x ∈ ball c r, ⨍⁻ y in ball c r, w y ∂μ ≤ (C : ℝ≥0∞) * w x :=
  isPointwiseA1With_iff.trans (forall_uncenteredMaximalFunction_le_iff_ball C μ w)

/-- Infimum characterization of `IsPointwiseA1With`. -/
theorem isPointwiseA1With_iff_iInf {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1With C μ w ↔
      ∀ (c : X) (r : ℝ), 0 < r → ⨍⁻ y in ball c r, w y ∂μ ≤ (C : ℝ≥0∞) * ⨅ x ∈ ball c r, w x := by
  rw [isPointwiseA1With_iff_ball]
  refine ⟨fun h c r hr ↦ ?_, fun h c r hr x hx ↦ ?_⟩
  · have hmul : (C : ℝ≥0∞) * ⨅ x ∈ ball c r, w x = ⨅ x ∈ ball c r, (C : ℝ≥0∞) * w x := by
      let _ : Nonempty (ball c r) := ⟨⟨c, mem_ball_self hr⟩⟩
      simp_rw [iInf_subtype']
      exact ENNReal.mul_iInf fun htop _ ↦ (ENNReal.coe_ne_top htop).elim
    rw [hmul]
    exact le_iInf fun x ↦ le_iInf fun hx ↦ h c r hr x hx
  · exact (h c r hr).trans (mul_le_mul_right (iInf₂_le x hx) _)

/-- Monotonicity of `IsPointwiseA1With` in the constant (`C₁ ≤ C₂`). -/
theorem IsPointwiseA1With.mono {C₁ C₂ : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsPointwiseA1With C₁ μ w) (hC : C₁ ≤ C₂) : IsPointwiseA1With C₂ μ w :=
  fun x ↦ (h x).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) (w x))

/-- Every pointwise $A_1$ bound implies the almost-everywhere `IsMuckenhouptOneWith` bound. -/
theorem IsPointwiseA1With.isMuckenhouptOneWith {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsPointwiseA1With C μ w) : IsMuckenhouptOneWith C μ w :=
  isMuckenhouptOneWith_iff.mpr (.of_forall h)

/-- Every constant function `fun _ ↦ c` (`c : ℝ≥0∞`) satisfies `IsPointwiseA1With 1 μ`. -/
theorem isPointwiseA1With_one_const (μ : Measure X) (c : ℝ≥0∞) :
    IsPointwiseA1With 1 μ (fun _ ↦ c) := fun x ↦ by
  rw [ENNReal.coe_one, one_mul]
  exact (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ (fun _ ↦ c) x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ ↦ by simp))

/-- Scalar multiplication stability of `IsPointwiseA1With` for finite `c : ℝ≥0∞`. -/
theorem IsPointwiseA1With.const_mul {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1With C μ w) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsPointwiseA1With C μ (fun x ↦ c * w x) := fun x ↦ by
  have hc_coe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc
  have hsmul : (fun y ↦ c * w y) = c.toNNReal • w := by
    ext y; simp [Pi.smul_apply, ENNReal.smul_def, hc_coe]
  rw [hsmul, TauCeti.uncenteredMaximalFunction_const_smul]
  simp only [Pi.smul_apply, ENNReal.smul_def, hc_coe]
  have hle : ‖c.toNNReal‖ₑ = c := by simp [hc_coe]
  rw [hle]
  calc c * TauCeti.uncenteredMaximalFunction μ w x
      ≤ c * ((C : ℝ≥0∞) * w x) := mul_le_mul_right (hw x) c
    _ = (C : ℝ≥0∞) * (c * w x) := mul_left_comm c C (w x)

/-- Attainment of `pointwiseA1Const` at every `x : X` when `0 < w x` everywhere and `w < ∞`
`μ`-almost everywhere. -/
theorem uncenteredMaximalFunction_le_pointwiseA1Const_mul {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_pos : ∀ x : X, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x < ∞) (x : X) :
    TauCeti.uncenteredMaximalFunction μ w x ≤ pointwiseA1Const μ w * w x := by
  let S : Set ℝ≥0∞ := {K : ℝ≥0∞ | ∀ y : X, TauCeti.uncenteredMaximalFunction μ w y ≤ K * w y}
  rcases eq_or_ne (pointwiseA1Const μ w) ∞ with htop | hfin
  · simp [htop, ENNReal.top_mul (hw_pos x).ne']
  rcases eq_or_ne (pointwiseA1Const μ w) 0 with h0 | hpos
  · rw [h0, zero_mul]
    by_contra! hgt
    obtain ⟨y, r, hx, havg_pos⟩ := TauCeti.lt_uncenteredMaximalFunction_iff.mp hgt
    have hμ0 : μ (ball y r) ≠ 0 := by
      intro hzero
      rw [setLAverage_eq, setLIntegral_measure_zero _ _ hzero, ENNReal.zero_div] at havg_pos
      exact not_lt_zero havg_pos
    have hz_ex : ∃ z ∈ ball y r, w z < ∞ := by
      by_contra! hinf
      have hsub : ball y r ⊆ {z : X | ¬ w z < ∞} := fun z hz ↦ not_lt.mpr (hinf z hz)
      exact hμ0 (measure_mono_null hsub (ae_iff.mp hw_top))
    obtain ⟨z, hzB, hz_top⟩ := hz_ex
    have htend_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * w z) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht0 (.inr hz_top.ne)
    have havg_le_zero : ⨍⁻ u in ball y r, ‖w u‖ₑ ∂μ ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_zero fun n ↦ ?_
      have hlt : pointwiseA1Const μ w < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [h0]
        exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
      obtain ⟨K, hKS, hKlt⟩ := sInf_lt_iff.mp (pointwiseA1Const_def μ w ▸ hlt)
      calc ⨍⁻ u in ball y r, ‖w u‖ₑ ∂μ
          ≤ TauCeti.uncenteredMaximalFunction μ w z :=
            TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hzB
        _ ≤ K * w z := hKS z
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * w z := mul_le_mul_left hKlt.le (w z)
    exact not_lt_of_ge havg_le_zero havg_pos
  · rcases eq_or_ne (w x) ∞ with hx_top | hx_fin
    · simp [hx_top, ENNReal.mul_top hpos]
    have hseq : ∀ n : ℕ, ∃ K ∈ S, K ≤ pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
      have hlt : pointwiseA1Const μ w < pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.lt_add_right hfin (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
      obtain ⟨K, hKS, hKlt⟩ := sInf_lt_iff.mp (pointwiseA1Const_def μ w ▸ hlt)
      exact ⟨K, hKS, hKlt.le⟩
    choose K hKS hKle using hseq
    have htend0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have htendK : Tendsto (fun n : ℕ ↦ pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        atTop (𝓝 (pointwiseA1Const μ w)) := by
      simpa only [add_zero] using tendsto_const_nhds.add htend0
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.Tendsto.mul_const htendK (.inr hx_fin))
      fun n ↦ (hKS n x).trans (mul_le_mul_left (hKle n) (w x))

/-- Universal bound characterization of `MeasureTheory.pointwiseA1Const`. -/
theorem pointwiseA1Const_le_iff {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_pos : ∀ x : X, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x < ∞) {K : ℝ≥0∞} :
    pointwiseA1Const μ w ≤ K ↔
      ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x :=
  ⟨fun hle x ↦ (uncenteredMaximalFunction_le_pointwiseA1Const_mul hw_pos hw_top x).trans
    (mul_le_mul_left hle (w x)), fun hK ↦ sInf_le hK⟩

/-- Ball-average characterization of `pointwiseA1Const μ w ≤ K`. -/
theorem pointwiseA1Const_le_iff_ball {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_pos : ∀ x : X, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x < ∞) {K : ℝ≥0∞} :
    pointwiseA1Const μ w ≤ K ↔
      ∀ (c : X) (r : ℝ), 0 < r → ∀ x ∈ ball c r, ⨍⁻ y in ball c r, w y ∂μ ≤ K * w x :=
  (pointwiseA1Const_le_iff hw_pos hw_top).trans
    (forall_uncenteredMaximalFunction_le_iff_ball K μ w)

/-- Infimum characterization of `pointwiseA1Const μ w ≤ K` for finite `K : ℝ≥0∞`. -/
theorem pointwiseA1Const_le_iff_iInf {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_pos : ∀ x : X, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x < ∞) {K : ℝ≥0∞} (hK : K ≠ ∞) :
    pointwiseA1Const μ w ≤ K ↔
      ∀ (c : X) (r : ℝ), 0 < r → ⨍⁻ y in ball c r, w y ∂μ ≤ K * ⨅ x ∈ ball c r, w x := by
  rw [pointwiseA1Const_le_iff_ball hw_pos hw_top]
  refine ⟨fun h c r hr ↦ ?_, fun h c r hr x hx ↦ ?_⟩
  · have hmul : K * ⨅ x ∈ ball c r, w x = ⨅ x ∈ ball c r, K * w x := by
      let _ : Nonempty (ball c r) := ⟨⟨c, mem_ball_self hr⟩⟩
      simp_rw [iInf_subtype']
      exact ENNReal.mul_iInf fun htop _ ↦ (hK htop).elim
    rw [hmul]
    exact le_iInf fun x ↦ le_iInf fun hx ↦ h c r hr x hx
  · exact (h c r hr).trans (mul_le_mul_right (iInf₂_le x hx) _)

/-- The almost-everywhere $A_1$ characteristic is bounded above by `pointwiseA1Const`. -/
theorem muckenhouptOneConst_le_pointwiseA1Const (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptOneConst μ w ≤ pointwiseA1Const μ w := by
  rw [muckenhouptOneConst_def, pointwiseA1Const_def]
  exact sInf_le_sInf fun K (hK : ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x) ↦
    (.of_forall hK : ∀ᵐ x ∂μ, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x)

/-- Positive scalar invariance of `pointwiseA1Const` for `0 < c < ∞`. -/
theorem pointwiseA1Const_const_mul (μ : Measure X) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞)
    (w : X → ℝ≥0∞) :
    pointwiseA1Const μ (fun x ↦ c * w x) = pointwiseA1Const μ w := by
  have hM : ∀ x, TauCeti.uncenteredMaximalFunction μ (fun y ↦ c * w y) x =
      c * TauCeti.uncenteredMaximalFunction μ w x := fun x ↦ by
    have hc_coe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc_top.ne
    have hsmul : (fun y ↦ c * w y) = c.toNNReal • w := by
      ext y; simp [Pi.smul_apply, ENNReal.smul_def, hc_coe]
    rw [hsmul, TauCeti.uncenteredMaximalFunction_const_smul]; simp [hc_coe]
  rw [pointwiseA1Const_def, pointwiseA1Const_def]
  congr 1; ext K; simp only [mem_ofPred_eq]; refine ⟨fun hK x ↦ ?_, fun hK x ↦ ?_⟩
  · exact (ENNReal.mul_le_mul_iff_right hc₀.ne' hc_top.ne).mp
      (by simpa only [← hM x, mul_left_comm c K (w x)] using hK x)
  · rw [hM x, mul_left_comm K c (w x)]; exact mul_le_mul_right (hK x) c

/-- A pointwise $A_1$ weight is `μ`-almost everywhere measurable. -/
theorem IsPointwiseA1.aemeasurable {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) :
    AEMeasurable w μ := hw.1

/-- A pointwise $A_1$ weight is integrable on every open ball. -/
theorem IsPointwiseA1.lintegral_ball_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1 μ w) (x : X) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, w y ∂μ < ∞ := hw.2.1 x hr

/-- A pointwise $A_1$ weight is strictly positive everywhere. -/
theorem IsPointwiseA1.pos {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) (x : X) :
    0 < w x := hw.2.2.1 x

/-- A pointwise $A_1$ weight is finite `μ`-almost everywhere. -/
theorem IsPointwiseA1.ae_lt_top {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) :
    ∀ᵐ x ∂μ, w x < ∞ :=
  ae_lt_top_of_lintegral_ball hw.1 hw.2.1

/-- Every pointwise $A_1(\mu)$ weight belongs to `IsMuckenhouptOne μ w`. -/
theorem IsPointwiseA1.isMuckenhouptOne {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) :
    IsMuckenhouptOne μ w := by
  rcases hw with ⟨hm, hloc, hpos, C, hC⟩
  refine isMuckenhouptOne_iff.mpr ⟨hm, ?_, C, hC.isMuckenhouptOneWith⟩
  filter_upwards [ae_lt_top_of_lintegral_ball hm hloc] with x hx_top
  exact ⟨hpos x, hx_top⟩

/-- Every pointwise $A_1(\mu)$ weight has finite `pointwiseA1Const`. -/
theorem IsPointwiseA1.pointwiseA1Const_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1 μ w) : pointwiseA1Const μ w < ∞ := by
  obtain ⟨C, hC⟩ := hw.2.2.2
  exact (sInf_le hC : pointwiseA1Const μ w ≤ C).trans_lt ENNReal.coe_lt_top

/-- Characterization of `IsPointwiseA1` via finiteness of `pointwiseA1Const`. -/
theorem isPointwiseA1_iff_pointwiseA1Const_lt_top {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1 μ w ↔
      AEMeasurable w μ ∧ (∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) ∧
        (∀ x : X, 0 < w x) ∧ pointwiseA1Const μ w < ∞ := by
  rw [isPointwiseA1_iff]
  refine ⟨fun ⟨hm, hloc, hpos, C, hC⟩ ↦ ⟨hm, hloc, hpos,
      (sInf_le hC : pointwiseA1Const μ w ≤ C).trans_lt ENNReal.coe_lt_top⟩,
    fun ⟨hm, hloc, hpos, hlt⟩ ↦ ⟨hm, hloc, hpos, (pointwiseA1Const μ w).toNNReal, ?_⟩⟩
  rw [isPointwiseA1With_iff, ENNReal.coe_toNNReal hlt.ne]
  exact uncenteredMaximalFunction_le_pointwiseA1Const_mul hpos
    (ae_lt_top_of_lintegral_ball hm hloc)

/-- Attainment of `(pointwiseA1Const μ w).toNNReal` for any `IsPointwiseA1 μ w`. -/
theorem IsPointwiseA1.isPointwiseA1With_pointwiseA1Const {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1 μ w) : IsPointwiseA1With (pointwiseA1Const μ w).toNNReal μ w := by
  rw [isPointwiseA1With_iff, ENNReal.coe_toNNReal hw.pointwiseA1Const_lt_top.ne]
  exact uncenteredMaximalFunction_le_pointwiseA1Const_mul hw.pos hw.ae_lt_top

/-- Positive scalar stability of `IsPointwiseA1` (`0 < c < ∞`). -/
theorem IsPointwiseA1.const_mul {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) : IsPointwiseA1 μ (fun x ↦ c * w x) := by
  rcases hw with ⟨hm, hloc, hpos, C, hC⟩
  refine ⟨aemeasurable_const.mul hm, fun x r hr ↦ ?_,
    fun x ↦ ENNReal.mul_pos hc₀.ne' (hpos x).ne', C, hC.const_mul hc_top.ne⟩
  rw [lintegral_const_mul' _ _ hc_top.ne]
  exact ENNReal.mul_lt_top hc_top (hloc x hr)

/-- Every positive finite constant `c : ℝ≥0∞` defines a pointwise $A_1(\mu)$ weight when every
open ball has finite `μ`-measure. -/
theorem isPointwiseA1_const {μ : Measure X}
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsPointwiseA1 μ (fun _ ↦ c) := by
  refine ⟨aemeasurable_const, fun x r hr ↦ ?_, fun _ ↦ hc₀, 1, isPointwiseA1With_one_const μ c⟩
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hc_top (hball x hr)

/-- For any `IsPointwiseA1 μ w` on an opens-measurable pseudometric space, the weighted measure
`μ.withDensity w` is locally finite. -/
theorem IsPointwiseA1.isLocallyFiniteMeasure_withDensity [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) :
    IsLocallyFiniteMeasure (μ.withDensity w) :=
  ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x zero_lt_one, by
    rw [withDensity_apply w measurableSet_ball]
    exact hw.lintegral_ball_lt_top x zero_lt_one⟩⟩

/-- Unit lower bound `1 ≤ pointwiseA1Const μ w` given a ball of positive finite `μ`-measure on
which `w` has finite integral. -/
theorem one_le_pointwiseA1Const_of_ball [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ x : X, 0 < w x) {x₀ : X} {r₀ : ℝ}
    (hB₀ : 0 < μ (ball x₀ r₀)) (hB_top : μ (ball x₀ r₀) < ∞)
    (hw_int : ∫⁻ y in ball x₀ r₀, w y ∂μ < ∞) :
    1 ≤ pointwiseA1Const μ w := by
  let B : Set X := ball x₀ r₀
  let I : ℝ≥0∞ := ∫⁻ y in B, w y ∂μ
  have hI₀ : 0 < I := setLIntegral_ball_pos_of_aemeasurable_pos hw_meas hw_pos hB₀.ne'
  refine le_sInf fun K hK ↦ ?_
  rcases eq_or_ne K ∞ with rfl | hK_top
  · exact le_top
  have hpt : ∀ x ∈ B, ⨍⁻ y in B, w y ∂μ ≤ K * w x := fun x hx ↦ by
    simpa only [eNorm_eq_self] using
      (TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hx).trans (hK x)
  have hle_int : I ≤ K * I := by
    calc I = μ B * ⨍⁻ y in B, w y ∂μ := (measure_mul_setLAverage w hB_top.ne).symm
      _ = (⨍⁻ y in B, w y ∂μ) * μ B := mul_comm _ _
      _ = ∫⁻ _ in B, (⨍⁻ y in B, w y ∂μ) ∂μ := (setLIntegral_const B _).symm
      _ ≤ ∫⁻ x in B, K * w x ∂μ := setLIntegral_mono_ae' measurableSet_ball (.of_forall hpt)
      _ = K * I := lintegral_const_mul' _ _ hK_top
  exact (ENNReal.mul_le_mul_iff_left hI₀.ne' hw_int.ne).mp (by simpa only [one_mul] using hle_int)

/-- Unit lower bound `1 ≤ pointwiseA1Const μ w` for any `IsPointwiseA1 μ w` on a nonempty
opens-measurable space equipped with an open-positive locally finite measure. -/
theorem one_le_pointwiseA1Const [Nonempty X] [OpensMeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) :
    1 ≤ pointwiseA1Const μ w := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨r₀, hr₀, hB₀_top⟩ := (μ.finiteAt_nhds x₀).exists_mem_basis Metric.nhds_basis_ball
  exact one_le_pointwiseA1Const_of_ball hw.aemeasurable hw.pos
    (isOpen_ball.measure_pos μ ⟨x₀, mem_ball_self hr₀⟩)
    hB₀_top (hw.lintegral_ball_lt_top x₀ hr₀)

/-- Lower semicontinuity component of `IsPointwiseA1Star`. -/
theorem IsPointwiseA1Star.lowerSemicontinuous {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1Star μ w) : LowerSemicontinuous w := hw.1

/-- Pointwise $A_1$ component of `IsPointwiseA1Star`. -/
theorem IsPointwiseA1Star.isPointwiseA1 {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1Star μ w) : IsPointwiseA1 μ w := hw.2

/-- Positive scalar stability of `IsPointwiseA1Star` (`0 < c < ∞`). -/
theorem IsPointwiseA1Star.const_mul {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1Star μ w)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) : IsPointwiseA1Star μ (fun x ↦ c * w x) :=
  ⟨(ENNReal.continuous_const_mul hc_top.ne).comp_lowerSemicontinuous hw.1
      fun _ _ h ↦ mul_le_mul_right h c,
    hw.2.const_mul hc₀ hc_top⟩

/-- Characterization of `IsPointwiseA1Star` via finiteness of `pointwiseA1Const`. -/
theorem isPointwiseA1Star_iff_pointwiseA1Const_lt_top {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1Star μ w ↔
      LowerSemicontinuous w ∧ AEMeasurable w μ ∧
        (∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) ∧
        (∀ x : X, 0 < w x) ∧ pointwiseA1Const μ w < ∞ := by
  rw [isPointwiseA1Star_iff, isPointwiseA1_iff_pointwiseA1Const_lt_top]

/-- Characterization of `IsPointwiseA1Star` on opens-measurable spaces (measurability follows from
lower semicontinuity). -/
theorem isPointwiseA1Star_iff_pointwiseA1Const_lt_top_of_opensMeasurable [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} :
    IsPointwiseA1Star μ w ↔
      LowerSemicontinuous w ∧ (∀ (x : X) {r : ℝ}, 0 < r → ∫⁻ y in ball x r, w y ∂μ < ∞) ∧
        (∀ x : X, 0 < w x) ∧ pointwiseA1Const μ w < ∞ := by
  rw [isPointwiseA1Star_iff_pointwiseA1Const_lt_top]
  exact ⟨fun ⟨hl, _, hloc, hpos, hlt⟩ ↦ ⟨hl, hloc, hpos, hlt⟩,
    fun ⟨hl, hloc, hpos, hlt⟩ ↦ ⟨hl, hl.measurable.aemeasurable, hloc, hpos, hlt⟩⟩

/-- For any `IsPointwiseA1Star μ w` on an opens-measurable space, `μ.withDensity w` is locally
finite. -/
theorem IsPointwiseA1Star.isLocallyFiniteMeasure_withDensity [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} (hw : IsPointwiseA1Star μ w) :
    IsLocallyFiniteMeasure (μ.withDensity w) :=
  hw.isPointwiseA1.isLocallyFiniteMeasure_withDensity

/-- Every lower-semicontinuous `w : X → ℝ≥0∞` on an opens-measurable space with an open-positive
locally finite measure is bounded pointwise at every `x : X` by `uncenteredMaximalFunction μ w x`.
-/
theorem LowerSemicontinuous.le_uncenteredMaximalFunction [OpensMeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] {w : X → ℝ≥0∞}
    (hw : LowerSemicontinuous w) (x : X) :
    w x ≤ TauCeti.uncenteredMaximalFunction μ w x := by
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨t', htt', ht'w⟩ := exists_between ht
  obtain ⟨r₀, hr₀, hB₀_top⟩ := (μ.finiteAt_nhds x).exists_mem_basis Metric.nhds_basis_ball
  obtain ⟨r₁, hr₁, hr₁w⟩ := Metric.mem_nhds_iff.mp (hw x t' ht'w)
  let r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hB_pos : 0 < μ (ball x r) := isOpen_ball.measure_pos μ ⟨x, mem_ball_self hr⟩
  have hB_top : μ (ball x r) < ∞ :=
    (measure_mono (ball_subset_ball (min_le_left r₀ r₁))).trans_lt hB₀_top
  have havg_ge : t' ≤ ⨍⁻ y in ball x r, w y ∂μ := by
    rw [setLAverage_eq]
    have hle : t' * μ (ball x r) ≤ ∫⁻ y in ball x r, w y ∂μ := by
      rw [← setLIntegral_const (ball x r) t']
      exact setLIntegral_mono_ae' measurableSet_ball
        (.of_forall fun y hy ↦ (hr₁w (ball_subset_ball (min_le_right r₀ r₁) hy)).le)
    exact (ENNReal.le_div_iff_mul_le (.inl hB_pos.ne') (.inl hB_top.ne)).mpr hle
  exact htt'.trans_le (havg_ge.trans (by simpa only [eNorm_eq_self] using
    TauCeti.setLAverage_le_uncenteredMaximalFunction μ w (mem_ball_self hr)))

/-- Unit lower bound `1 ≤ pointwiseA1Const μ w` for `IsPointwiseA1Star μ w`. -/
theorem IsPointwiseA1Star.one_le_pointwiseA1Const [Nonempty X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1Star μ w) : 1 ≤ pointwiseA1Const μ w :=
  MeasureTheory.one_le_pointwiseA1Const hw.isPointwiseA1

/-- Every positive finite constant `c : ℝ≥0∞` defines a weight in `IsPointwiseA1Star μ` when
every open ball has finite `μ`-measure. -/
theorem isPointwiseA1Star_const {μ : Measure X}
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsPointwiseA1Star μ (fun _ ↦ c) :=
  ⟨continuous_const.lowerSemicontinuous, isPointwiseA1_const hball hc₀ hc_top⟩

end PointwiseA1API

/-! ### 2. Fractional Power Preservation (`0 ≤ δ ≤ 1`) -/

section PowerCompression

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] in
private lemma setLAverage_rpow_le_rpow_setLAverage {μ : Measure X} {w : X → ℝ≥0∞}
    {s : Set X} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ⨍⁻ z in s, w z ^ δ ∂μ ≤ (⨍⁻ z in s, w z ∂μ) ^ δ := by
  have hjensen : (⨍⁻ z in s, w z ^ δ ∂μ) ^ (1 / δ) ≤ ⨍⁻ z in s, w z ∂μ :=
    (TauCeti.rpow_laverage_le_laverage_rpow ((one_le_div hδ₀).mpr hδ₁)).trans_eq <|
      laverage_congr (.of_forall fun z ↦ by
        dsimp; rw [← ENNReal.rpow_mul, mul_one_div_cancel hδ₀.ne', ENNReal.rpow_one])
  calc ⨍⁻ z in s, w z ^ δ ∂μ
      = ((⨍⁻ z in s, w z ^ δ ∂μ) ^ (1 / δ)) ^ δ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hδ₀.ne', ENNReal.rpow_one]
    _ ≤ (⨍⁻ z in s, w z ∂μ) ^ δ := ENNReal.rpow_le_rpow hjensen hδ₀.le

/-- Fractional power compression for `IsPointwiseA1With` (`0 ≤ δ ≤ 1`). -/
theorem IsPointwiseA1With.rpow {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1With C μ w) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsPointwiseA1With (C ^ δ) μ (fun x ↦ w x ^ δ) := by
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · simpa only [ENNReal.rpow_zero, NNReal.rpow_zero] using isPointwiseA1With_one_const μ 1
  intro x
  refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
  simp only [eNorm_eq_self]
  calc ⨍⁻ z in ball y r, w z ^ δ ∂μ
      ≤ (⨍⁻ z in ball y r, w z ∂μ) ^ δ := setLAverage_rpow_le_rpow_setLAverage hδ_pos hδ₁
    _ ≤ TauCeti.uncenteredMaximalFunction μ w x ^ δ :=
        ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using
          TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hxy) hδ_pos.le
    _ ≤ ((C : ℝ≥0∞) * w x) ^ δ := ENNReal.rpow_le_rpow (hw x) hδ_pos.le
    _ = ((C ^ δ : ℝ≥0) : ℝ≥0∞) * (w x ^ δ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hδ_pos.le, ENNReal.coe_rpow_of_nonneg _ hδ_pos.le]

/-- Quantitative power compression for `pointwiseA1Const` (`0 < δ ≤ 1`):
`pointwiseA1Const μ (fun x ↦ w x ^ δ) ≤ pointwiseA1Const μ w ^ δ`. -/
theorem pointwiseA1Const_rpow_le (μ : Measure X) (w : X → ℝ≥0∞) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    pointwiseA1Const μ (fun x ↦ w x ^ δ) ≤ pointwiseA1Const μ w ^ δ := by
  let S : Set ℝ≥0∞ := {K : ℝ≥0∞ | ∀ x : X, TauCeti.uncenteredMaximalFunction μ w x ≤ K * w x}
  have hmem : ∀ K ∈ S, ∀ x : X,
      TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ δ) x ≤ K ^ δ * w x ^ δ := by
    intro K hK x
    refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
    simp only [eNorm_eq_self]
    calc ⨍⁻ z in ball y r, w z ^ δ ∂μ
        ≤ (⨍⁻ z in ball y r, w z ∂μ) ^ δ := setLAverage_rpow_le_rpow_setLAverage hδ₀ hδ₁
      _ ≤ TauCeti.uncenteredMaximalFunction μ w x ^ δ :=
          ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hxy) hδ₀.le
      _ ≤ (K * w x) ^ δ := ENNReal.rpow_le_rpow (hK x) hδ₀.le
      _ = K ^ δ * w x ^ δ := ENNReal.mul_rpow_of_nonneg _ _ hδ₀.le
  rcases eq_or_ne (pointwiseA1Const μ w) ∞ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos hδ₀]; exact le_top
  have hseq : ∀ n : ℕ, ∃ K ∈ S, K ≤ pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    have hlt : pointwiseA1Const μ w < pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hfin (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
    obtain ⟨K, hKS, hKlt⟩ := sInf_lt_iff.mp (pointwiseA1Const_def μ w ▸ hlt)
    exact ⟨K, hKS, hKlt.le⟩
  choose K hKS hKle using hseq
  have htend0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have htendK : Tendsto (fun n : ℕ ↦ pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 (pointwiseA1Const μ w)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htend0
  have htendPow : Tendsto (fun n : ℕ ↦ (pointwiseA1Const μ w + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ δ)
      atTop (𝓝 (pointwiseA1Const μ w ^ δ)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp htendK
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htendPow fun n ↦ ?_
  exact (sInf_le (hmem (K n) (hKS n))).trans (ENNReal.rpow_le_rpow (hKle n) hδ₀.le)

/-- Power compression for `IsPointwiseA1` (`0 ≤ δ ≤ 1`) when open balls have finite `μ`-measure.
-/
theorem IsPointwiseA1.rpow_of_measure_ball_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1 μ w) (hball : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : IsPointwiseA1 μ (fun x ↦ w x ^ δ) := by
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · simpa only [ENNReal.rpow_zero] using isPointwiseA1_const hball zero_lt_one ENNReal.one_lt_top
  rcases hw with ⟨hm, hloc, hpos, C, hC⟩
  refine ⟨hm.pow_const δ, fun x r hr ↦ ?_, fun x ↦ ?_, C ^ δ, hC.rpow hδ₀ hδ₁⟩
  · have hμB : μ (ball x r) < ∞ := hball x hr
    have havg_lt : ⨍⁻ y in ball x r, w y ^ δ ∂μ < ∞ := by
      rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
      · rw [setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_div]
        exact ENNReal.zero_lt_top
      have havg_w_lt : ⨍⁻ y in ball x r, w y ∂μ < ∞ := by
        rw [setLAverage_eq]; exact ENNReal.div_lt_top (hloc x hr).ne h0
      exact (setLAverage_rpow_le_rpow_setLAverage hδ_pos hδ₁).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg hδ_pos.le havg_w_lt.ne)
    rw [← measure_mul_setLAverage _ hμB.ne]
    exact ENNReal.mul_lt_top hμB havg_lt
  · rcases eq_or_ne (w x) ∞ with htop | hfin
    · simp [htop, hδ_pos]
    · exact ENNReal.rpow_pos (hpos x) hfin

/-- Power compression for `IsPointwiseA1` (`0 ≤ δ ≤ 1`) on proper locally finite spaces. -/
theorem IsPointwiseA1.rpow [ProperSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {w : X → ℝ≥0∞} (hw : IsPointwiseA1 μ w) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsPointwiseA1 μ (fun x ↦ w x ^ δ) :=
  hw.rpow_of_measure_ball_lt_top (fun _ _ _ ↦ measure_ball_lt_top) hδ₀ hδ₁

/-- Power compression for `IsPointwiseA1Star` (`0 ≤ δ ≤ 1`) when open balls have finite
`μ`-measure. -/
theorem IsPointwiseA1Star.rpow_of_measure_ball_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsPointwiseA1Star μ w) (hball : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : IsPointwiseA1Star μ (fun x ↦ w x ^ δ) :=
  ⟨ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hw.1
      (fun _ _ h ↦ ENNReal.rpow_le_rpow h hδ₀),
    hw.2.rpow_of_measure_ball_lt_top hball hδ₀ hδ₁⟩

/-- Power compression for `IsPointwiseA1Star` (`0 ≤ δ ≤ 1`) on proper locally finite spaces. -/
theorem IsPointwiseA1Star.rpow [ProperSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {w : X → ℝ≥0∞} (hw : IsPointwiseA1Star μ w) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsPointwiseA1Star μ (fun x ↦ w x ^ δ) :=
  hw.rpow_of_measure_ball_lt_top (fun _ _ _ ↦ measure_ball_lt_top) hδ₀ hδ₁

end PowerCompression

/-! ### 3. Explicit Smooth Radial Mollifier, Approximate Identity, and Global Decay -/

section ExplicitRadialBumpBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Explicit smooth radially decreasing bump `x ↦ Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2)` on
a normed group `E`. -/
noncomputable def explicitRadialBump (r : ℝ) (x : E) : ℝ :=
  Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2)

/-- Definitional unfolding of `MeasureTheory.explicitRadialBump`. -/
theorem explicitRadialBump_def (r : ℝ) :
    explicitRadialBump r = fun x : E ↦ Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2) := (rfl)

@[simp, grind =]
theorem explicitRadialBump_apply (r : ℝ) (x : E) :
    explicitRadialBump r x = Real.smoothTransition (1 - ‖x‖ ^ 2 / r ^ 2) := (rfl)

/-- Nonnegativity of `explicitRadialBump`. -/
theorem explicitRadialBump_nonneg (r : ℝ) (x : E) : 0 ≤ explicitRadialBump r x := by
  rw [explicitRadialBump_apply]
  exact Real.smoothTransition.nonneg _

/-- Upper bound `explicitRadialBump r x ≤ 1`. -/
theorem explicitRadialBump_le_one (r : ℝ) (x : E) : explicitRadialBump r x ≤ 1 := by
  rw [explicitRadialBump_apply]
  exact Real.smoothTransition.le_one _

/-- Value at the origin: `explicitRadialBump r 0 = 1`. -/
theorem explicitRadialBump_zero (r : ℝ) : explicitRadialBump r (0 : E) = 1 := by
  simp [explicitRadialBump_apply]

/-- Exact open-ball support of `explicitRadialBump r` for `0 < r`. -/
theorem support_explicitRadialBump {r : ℝ} (hr : 0 < r) :
    Function.support (explicitRadialBump (E := E) r) = ball 0 r := by
  ext x
  rw [Function.mem_support, explicitRadialBump_apply, Ne, Real.smoothTransition.zero_iff_nonpos,
    not_le, sub_pos, div_lt_one (sq_pos_of_pos hr), sq_lt_sq, abs_of_nonneg (norm_nonneg x),
    abs_of_pos hr, mem_ball, dist_zero_right]

/-- Topological support of `explicitRadialBump r` lies in `closedBall 0 r` for `0 < r`. -/
theorem tsupport_explicitRadialBump_subset {r : ℝ} (hr : 0 < r) :
    tsupport (explicitRadialBump (E := E) r) ⊆ closedBall 0 r := by
  rw [tsupport, support_explicitRadialBump hr]
  exact closure_ball_subset_closedBall

/-- Radial radially-nonincreasing property of `x ↦ ENNReal.ofReal (explicitRadialBump r x)`. -/
theorem isRadialAntitone_explicitRadialBump (r : ℝ) :
    IsRadialAntitone (fun x : E ↦ ENNReal.ofReal (explicitRadialBump r x)) := by
  refine ⟨fun t ↦ ENNReal.ofReal (Real.smoothTransition (1 - t ^ 2 / r ^ 2)),
    fun _ ↦ by simp only [explicitRadialBump_apply], ?_, ?_⟩
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
    apply ENNReal.ofReal_le_ofReal
    apply Real.smoothTransition.monotone
    refine sub_le_sub_left ?_ 1
    exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hab) (sq_nonneg r)
  · refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_pow 2).div_const (r ^ 2)))).measurable

end ExplicitRadialBumpBasic

section ExplicitRadialBumpSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infinite smoothness of `explicitRadialBump r` on `E`. -/
theorem contDiff_explicitRadialBump (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (explicitRadialBump (E := E) r) := by
  rw [explicitRadialBump_def]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (r ^ 2)))

/-- Continuity of `explicitRadialBump r` on `E`. -/
theorem continuous_explicitRadialBump (r : ℝ) :
    Continuous (explicitRadialBump (E := E) r) :=
  (contDiff_explicitRadialBump r).continuous

end ExplicitRadialBumpSmooth

section ExplicitRadialBumpCompact

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- Compact support of `explicitRadialBump r` for `0 < r`. -/
theorem hasCompactSupport_explicitRadialBump {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (explicitRadialBump (E := E) r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    ((support_explicitRadialBump hr).subset.trans ball_subset_closedBall)

end ExplicitRadialBumpCompact

section ExplicitRadialMollifier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `explicitRadialBump r` for `0 < r`. -/
theorem integrable_explicitRadialBump {r : ℝ} (hr : 0 < r) :
    Integrable (explicitRadialBump (E := E) r) volume :=
  (continuous_explicitRadialBump r).integrable_of_hasCompactSupport
    (hasCompactSupport_explicitRadialBump hr)

/-- Strictly positive integral of `explicitRadialBump r` for `0 < r`. -/
theorem integral_explicitRadialBump_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ y : E, explicitRadialBump r y ∂volume := by
  have hint : Integrable (explicitRadialBump (E := E) r) volume :=
    integrable_explicitRadialBump hr
  exact (integral_pos_iff_support_of_nonneg (explicitRadialBump_nonneg r) hint).mpr <| by
    rw [support_explicitRadialBump hr]
    exact Metric.measure_ball_pos volume (0 : E) hr

/-- Explicit $C^\infty$ compactly supported radially decreasing mollifier on `E`, normalized to
have Lebesgue integral `1` for `0 < r`. -/
noncomputable def explicitRadialMollifier (r : ℝ) (x : E) : ℝ :=
  (∫ y : E, explicitRadialBump r y ∂volume)⁻¹ * explicitRadialBump r x

/-- Definitional unfolding of `MeasureTheory.explicitRadialMollifier`. -/
theorem explicitRadialMollifier_def (r : ℝ) :
    explicitRadialMollifier r =
      fun x : E ↦ (∫ y : E, explicitRadialBump r y ∂volume)⁻¹ * explicitRadialBump r x := (rfl)

@[simp, grind =]
theorem explicitRadialMollifier_apply (r : ℝ) (x : E) :
    explicitRadialMollifier r x =
      (∫ y : E, explicitRadialBump r y ∂volume)⁻¹ * explicitRadialBump r x := (rfl)

/-- Nonnegativity of `explicitRadialMollifier`. -/
theorem explicitRadialMollifier_nonneg (r : ℝ) (x : E) :
    0 ≤ explicitRadialMollifier r x := by
  rw [explicitRadialMollifier_apply]
  refine mul_nonneg (inv_nonneg.mpr ?_) (explicitRadialBump_nonneg r x)
  exact integral_nonneg (explicitRadialBump_nonneg r)

/-- Infinite smoothness of `explicitRadialMollifier r` on `E`. -/
theorem contDiff_explicitRadialMollifier (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (explicitRadialMollifier (E := E) r) := by
  rw [explicitRadialMollifier_def]
  exact contDiff_const.mul (contDiff_explicitRadialBump r)

/-- Continuity of `explicitRadialMollifier r` on `E`. -/
theorem continuous_explicitRadialMollifier (r : ℝ) :
    Continuous (explicitRadialMollifier (E := E) r) :=
  (contDiff_explicitRadialMollifier r).continuous

/-- Support of `explicitRadialMollifier r` lies in `ball 0 r` for `0 < r`. -/
theorem support_explicitRadialMollifier_subset {r : ℝ} (hr : 0 < r) :
    Function.support (explicitRadialMollifier (E := E) r) ⊆ ball 0 r := by
  rw [explicitRadialMollifier_def, ← support_explicitRadialBump hr]
  exact Function.support_mul_subset_right _ _

/-- Topological support of `explicitRadialMollifier r` lies in `closedBall 0 r` for `0 < r`. -/
theorem tsupport_explicitRadialMollifier_subset {r : ℝ} (hr : 0 < r) :
    tsupport (explicitRadialMollifier (E := E) r) ⊆ closedBall 0 r :=
  (closure_mono (support_explicitRadialMollifier_subset hr)).trans closure_ball_subset_closedBall

/-- Compact support of `explicitRadialMollifier r` for `0 < r`. -/
theorem hasCompactSupport_explicitRadialMollifier {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (explicitRadialMollifier (E := E) r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    ((support_explicitRadialMollifier_subset hr).trans ball_subset_closedBall)

/-- Integrability of `explicitRadialMollifier r` for `0 < r`. -/
theorem integrable_explicitRadialMollifier {r : ℝ} (hr : 0 < r) :
    Integrable (explicitRadialMollifier (E := E) r) volume :=
  (integrable_explicitRadialBump hr).const_mul _

/-- Normalization `∫ y, explicitRadialMollifier r y ∂volume = 1` for `0 < r`. -/
theorem integral_explicitRadialMollifier {r : ℝ} (hr : 0 < r) :
    ∫ y : E, explicitRadialMollifier r y ∂volume = 1 := by
  rw [explicitRadialMollifier_def, integral_const_mul]
  exact inv_mul_cancel₀ (integral_explicitRadialBump_pos hr).ne'

/-- Normalization in `ℝ≥0∞` for `0 < r`. -/
theorem lintegral_explicitRadialMollifier {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : E, ENNReal.ofReal (explicitRadialMollifier r y) ∂volume = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_explicitRadialMollifier hr)
    (.of_forall (explicitRadialMollifier_nonneg r)), integral_explicitRadialMollifier hr,
    ENNReal.ofReal_one]

/-- Radial radially-nonincreasing property of `x ↦ ENNReal.ofReal (explicitRadialMollifier r x)`.
-/
theorem isRadialAntitone_explicitRadialMollifier (r : ℝ) :
    IsRadialAntitone (fun x : E ↦ ENNReal.ofReal (explicitRadialMollifier r x)) := by
  obtain ⟨η, hrad, hanti, hη⟩ := isRadialAntitone_explicitRadialBump (E := E) r
  let c : ℝ≥0∞ := ENNReal.ofReal (∫ y : E, explicitRadialBump r y ∂volume)⁻¹
  refine ⟨fun t ↦ c * η t, fun x ↦ ?_, fun a ha b hb hab ↦ ?_, measurable_const.mul hη⟩
  · have hx := hrad x
    dsimp only at hx ⊢
    rw [explicitRadialMollifier_apply, ENNReal.ofReal_mul (inv_nonneg.mpr
      (integral_nonneg (explicitRadialBump_nonneg r))), hx]
  · exact mul_le_mul_right (hanti ha hb hab) c

end ExplicitRadialMollifier

section PointwiseA1Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Everywhere Pointwise $A_1$ Radial Convolution Bound**: if `ψ` is radial and radially
nonincreasing and `w` satisfies `IsPointwiseA1With C volume w`, then for EVERY `x : E`,
`∫⁻ y, ψ (x - y) * w y ∂volume ≤ (∫⁻ z, ψ z ∂volume) * C * w x`. -/
theorem lintegral_radialAntitone_mul_le_pointwiseA1 {ψ : E → ℝ≥0∞} (hψ : IsRadialAntitone ψ)
    {C : ℝ≥0} {w : E → ℝ≥0∞} (hw_meas : AEMeasurable w volume) (hw : IsPointwiseA1With C volume w)
    (x : E) :
    ∫⁻ y, ψ (x - y) * w y ∂volume ≤ (∫⁻ z, ψ z ∂volume) * (C : ℝ≥0∞) * w x :=
  calc ∫⁻ y, ψ (x - y) * w y ∂volume
      ≤ (∫⁻ z, ψ z ∂volume) * TauCeti.maximalFunction volume w x :=
        lintegral_radialAntitone_mul_le_maximalFunction hψ hw_meas x
    _ ≤ (∫⁻ z, ψ z ∂volume) * TauCeti.uncenteredMaximalFunction volume w x :=
        mul_le_mul_right (TauCeti.maximalFunction_le_uncenteredMaximalFunction volume w x) _
    _ ≤ (∫⁻ z, ψ z ∂volume) * ((C : ℝ≥0∞) * w x) := mul_le_mul_right (hw x) _
    _ = (∫⁻ z, ψ z ∂volume) * (C : ℝ≥0∞) * w x := (mul_assoc _ _ _).symm

/-- Explicit smooth radial mollifier specialization of
`lintegral_radialAntitone_mul_le_pointwiseA1`. -/
theorem lintegral_explicitRadialMollifier_mul_le_pointwiseA1 {r : ℝ} (hr : 0 < r)
    {C : ℝ≥0} {w : E → ℝ≥0∞} (hw_meas : AEMeasurable w volume) (hw : IsPointwiseA1With C volume w)
    (x : E) :
    ∫⁻ y, ENNReal.ofReal (explicitRadialMollifier r (x - y)) * w y ∂volume ≤
      (C : ℝ≥0∞) * w x := by
  have h := lintegral_radialAntitone_mul_le_pointwiseA1
    (isRadialAntitone_explicitRadialMollifier (E := E) r) hw_meas hw x
  rwa [lintegral_explicitRadialMollifier hr, one_mul] at h

/-- Any function in $L^1(w)$ with respect to a pointwise $A_1$ weight `w` on `E` is locally
integrable with respect to Lebesgue measure. -/
theorem IsPointwiseA1.locallyIntegrable_of_lintegral_enorm_mul_lt_top {F : Type*}
    [NormedAddCommGroup F] {w : E → ℝ≥0∞} (hw : IsPointwiseA1 volume w) {g : E → F}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : ∫⁻ x, ‖g x‖ₑ * w x ∂volume < ∞) :
    LocallyIntegrable g volume := by
  obtain ⟨C, hC⟩ := hw.2.2.2
  have hball_int : ∀ R : ℝ, 0 < R → ∫⁻ x in ball (0 : E) R, ‖g x‖ₑ ∂volume < ∞ := by
    intro R hR
    have hB_pos : (0 : ℝ≥0∞) < volume (ball (0 : E) R) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self hR⟩
    have hB_top : volume (ball (0 : E) R) < ∞ := measure_ball_lt_top
    have hI_pos : 0 < ∫⁻ y in ball (0 : E) R, w y ∂volume :=
      setLIntegral_ball_pos_of_aemeasurable_pos hw.aemeasurable hw.pos hB_pos.ne'
    have hI_top : ∫⁻ y in ball (0 : E) R, w y ∂volume < ∞ := hw.lintegral_ball_lt_top 0 hR
    let a : ℝ≥0∞ := ⨍⁻ y in ball (0 : E) R, w y ∂volume
    have ha_pos : 0 < a := by
      dsimp [a]; rw [setLAverage_eq]; exact ENNReal.div_pos hI_pos.ne' hB_top.ne
    have ha_top : a < ∞ := by
      dsimp [a]; rw [setLAverage_eq]; exact ENNReal.div_lt_top hI_top.ne hB_pos.ne'
    have hC_pos : 0 < C := by
      by_contra hC0
      have hC_eq : C = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hC0)
      have hw0_ex : ∃ z ∈ ball (0 : E) R, w z < ∞ := by
        by_contra! hinf
        have hsub : ball (0 : E) R ⊆ {z : E | ¬ w z < ∞} := fun z hz ↦ not_lt.mpr (hinf z hz)
        exact hB_pos.ne' (measure_mono_null hsub (ae_iff.mp hw.ae_lt_top))
      obtain ⟨z, hzB, hz_top⟩ := hw0_ex
      have ha_le : a ≤ (C : ℝ≥0∞) * w z := by
        simpa only [eNorm_eq_self] using
          (TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hzB).trans (hC z)
      rw [hC_eq, ENNReal.coe_zero, zero_mul] at ha_le
      exact not_lt_of_ge ha_le ha_pos
    have hlow : ∀ x ∈ ball (0 : E) R, a / (C : ℝ≥0∞) ≤ w x := fun x hx ↦ by
      have ha_le : a ≤ (C : ℝ≥0∞) * w x := by
        simpa only [eNorm_eq_self] using
          (TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hx).trans (hC x)
      exact ENNReal.div_le_of_le_mul' ha_le
    have hac_pos : 0 < a / (C : ℝ≥0∞) := ENNReal.div_pos ha_pos.ne' ENNReal.coe_ne_top
    have hmul_le : (a / (C : ℝ≥0∞)) * ∫⁻ x in ball (0 : E) R, ‖g x‖ₑ ∂volume ≤
        ∫⁻ x, ‖g x‖ₑ * w x ∂volume := by
      calc (a / (C : ℝ≥0∞)) * ∫⁻ x in ball (0 : E) R, ‖g x‖ₑ ∂volume
          = ∫⁻ x in ball (0 : E) R, (a / (C : ℝ≥0∞)) * ‖g x‖ₑ ∂volume := by
            rw [← lintegral_const_mul' _ _ (ENNReal.div_ne_top ha_top.ne
              (ENNReal.coe_ne_zero.mpr hC_pos.ne'))]
        _ = ∫⁻ x in ball (0 : E) R, ‖g x‖ₑ * (a / (C : ℝ≥0∞)) ∂volume :=
            lintegral_congr fun x ↦ mul_comm _ _
        _ ≤ ∫⁻ x in ball (0 : E) R, ‖g x‖ₑ * w x ∂volume :=
            setLIntegral_mono_ae' measurableSet_ball
              (.of_forall fun x hx ↦ mul_le_mul_right (hlow x hx) _)
        _ ≤ ∫⁻ x, ‖g x‖ₑ * w x ∂volume := setLIntegral_le_lintegral _ _
    have hmul_lt : (a / (C : ℝ≥0∞)) * ∫⁻ x in ball (0 : E) R, ‖g x‖ₑ ∂volume < ∞ :=
      hmul_le.trans_lt hg_int
    rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hfin⟩ | hac0 | hzero
    · exact hfin
    · exact (hac_pos.ne' hac0).elim
    · rw [hzero]; exact ENNReal.coe_lt_top
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  exact ⟨hg_meas.restrict, (lintegral_mono_set hKR).trans_lt (hball_int R hR)⟩

/-- Weighted $L^1(w)$ boundedness of convolution with a normalized radial antitone kernel for a
pointwise $A_1$ weight `w`. -/
theorem lintegral_enorm_convolution_mul_weight_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : E → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_int : ∫ x, ψ x ∂volume = 1)
    (hψ_rad : IsRadialAntitone (fun x ↦ ENNReal.ofReal (ψ x))) {C : ℝ≥0} {w : E → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) (hw : IsPointwiseA1With C volume w) {g : E → F}
    (hg_meas : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ * w x ∂volume ≤
      (C : ℝ≥0∞) * ∫⁻ y, ‖g y‖ₑ * w y ∂volume := by
  let u : E → ℝ≥0∞ := hg_meas.eNorm.mk (fun y ↦ ‖g y‖ₑ)
  have hu_meas : Measurable u := hg_meas.eNorm.measurable_mk
  have hu_ae : (fun y ↦ ‖g y‖ₑ) =ᵐ[volume] u := hg_meas.eNorm.ae_eq_mk
  let wm : E → ℝ≥0∞ := hw_meas.mk w
  have hwm_meas : Measurable wm := hw_meas.measurable_mk
  have hwm_ae : w =ᵐ[volume] wm := hw_meas.ae_eq_mk
  have hψ_lint : ∫⁻ z, ENNReal.ofReal (ψ z) ∂volume = 1 := by
    have hψ_i : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
    rw [← ofReal_integral_eq_lintegral_ofReal hψ_i (.of_forall hψ_nn), hψ_int, ENNReal.ofReal_one]
  have hconv_pt : ∀ x : E,
      ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (ψ (x - y)) * u y ∂volume := by
    intro x
    rw [convolution_lsmul_swap]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hu_ae] with y hy
    simp only [eNorm_smul, Real.eNorm_of_nonneg (hψ_nn (x - y)), hy, le_rfl]
  have hmeas_prod :
      Measurable (fun p : E × E ↦ ENNReal.ofReal (ψ (p.1 - p.2)) * u p.2 * wm p.1) :=
    ((ENNReal.continuous_ofReal.measurable.comp
      (hψ_cont.measurable.comp (measurable_fst.sub measurable_snd))).mul
      (hu_meas.comp measurable_snd)).mul (hwm_meas.comp measurable_fst)
  calc ∫⁻ x, ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ₑ * w x ∂volume
      ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ψ (x - y)) * u y ∂volume) * wm x ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hwm_ae] with x hxw
        rw [hxw]
        exact mul_le_mul_left (hconv_pt x) (wm x)
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ (x - y)) * u y * wm x ∂volume ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        exact (lintegral_mul_const _ ((ENNReal.continuous_ofReal.measurable.comp
          (hψ_cont.measurable.comp (measurable_const.sub measurable_id))).mul hu_meas)).symm
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (ψ (x - y)) * u y * wm x ∂volume ∂volume :=
        lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ y, u y * ∫⁻ x, ENNReal.ofReal (ψ (y - x)) * wm x ∂volume ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        calc ∫⁻ x, ENNReal.ofReal (ψ (x - y)) * u y * wm x ∂volume
            = ∫⁻ x, u y * (ENNReal.ofReal (ψ (y - x)) * wm x) ∂volume := by
              refine lintegral_congr fun x ↦ ?_
              have heven : ENNReal.ofReal (ψ (y - x)) = ENNReal.ofReal (ψ (x - y)) := by
                simpa only [neg_sub] using hψ_rad.even (x - y)
              rw [← heven]; ring
          _ = u y * ∫⁻ x, ENNReal.ofReal (ψ (y - x)) * wm x ∂volume :=
              lintegral_const_mul _ ((ENNReal.continuous_ofReal.measurable.comp
                (hψ_cont.measurable.comp (measurable_const.sub measurable_id))).mul hwm_meas)
    _ = ∫⁻ y, u y * ∫⁻ x, ENNReal.ofReal (ψ (y - x)) * w x ∂volume ∂volume := by
        refine lintegral_congr fun y ↦ ?_; congr 1
        refine lintegral_congr_ae ?_; filter_upwards [hwm_ae] with x hxw; rw [hxw]
    _ ≤ ∫⁻ y, u y * ((C : ℝ≥0∞) * w y) ∂volume := by
        refine lintegral_mono fun y ↦ ?_
        have hrad_y := lintegral_radialAntitone_mul_le_pointwiseA1 hψ_rad hw_meas hw y
        rw [hψ_lint, one_mul] at hrad_y
        exact mul_le_mul_right hrad_y (u y)
    _ = (C : ℝ≥0∞) * ∫⁻ y, u y * w y ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact lintegral_congr fun y ↦ by ring
    _ = (C : ℝ≥0∞) * ∫⁻ y, ‖g y‖ₑ * w y ∂volume := by
        congr 1; refine lintegral_congr_ae ?_; filter_upwards [hu_ae] with y hy; rw [hy]

/-- **Weighted $L^1(w)$ Approximate Identity**: if `w` is a pointwise $A_1$ weight on `E` and
`ψ i` is a filter family of continuous nonnegative radial-antitone kernels of integral `1` whose
supports shrink into `closedBall 0 (r i)` with `r i → 0`, then `ψ i ⋆ g → g` in $L^1(w)$ for
every `g : E → F` with `∫⁻ x, ‖g x‖ₑ * w x ∂volume < ∞`. -/
theorem tendsto_lintegral_enorm_convolution_sub_mul_weight {ι F : Type*} {l : Filter ι}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ψ : ι → E → ℝ} {r : ι → ℝ}
    (hr_tend : Tendsto r l (𝓝 0)) (hψ_cont : ∀ᶠ i in l, Continuous (ψ i))
    (hψ_supp : ∀ᶠ i in l, Function.support (ψ i) ⊆ closedBall 0 (r i))
    (hψ_nn : ∀ᶠ i in l, ∀ x, 0 ≤ ψ i x)
    (hψ_int : ∀ᶠ i in l, ∫ x, ψ i x ∂volume = 1)
    (hψ_rad : ∀ᶠ i in l, IsRadialAntitone (fun x ↦ ENNReal.ofReal (ψ i x)))
    {w : E → ℝ≥0∞} (hw : IsPointwiseA1 volume w) {g : E → F}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : ∫⁻ x, ‖g x‖ₑ * w x ∂volume < ∞) :
    Tendsto (fun i ↦ ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ₑ *
      w x ∂volume) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hw.2.2.2
  have hg_loc : LocallyIntegrable g volume :=
    hw.locallyIntegrable_of_lintegral_enorm_mul_lt_top hg_meas hg_int
  let ν : Measure E := volume.withDensity w
  have : IsLocallyFiniteMeasure ν := hw.isLocallyFiniteMeasure_withDensity
  have hg_ν : Integrable g ν := by
    refine ⟨hg_meas.mono_ac (withDensity_absolutelyContinuous volume w), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
      hg_meas.eNorm]
    simpa only [Pi.mul_apply, mul_comm] using hg_int
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let ε₀ : ℝ≥0∞ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_top : ε₀ ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  let δ : ℝ≥0∞ := ε₀ / (4 * ((C : ℝ≥0∞) + 1))
  have hδ_pos : δ ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨hε₀_pos.ne', ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_⟩
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
  obtain ⟨h, hh_supp, hh_sub, hh_cont, _⟩ := hg_ν.exists_hasCompactSupport_lintegral_sub_le hδ_pos
  have hh_w : ∫⁻ x, ‖g x - h x‖ₑ * w x ∂volume ≤ δ := by
    have hdiff_meas : AEStronglyMeasurable (fun x ↦ g x - h x) volume :=
      hg_meas.sub hh_cont.aestronglyMeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hdiff_meas.eNorm] at hh_sub
    simpa only [Pi.mul_apply, mul_comm] using hh_sub
  have hh_loc : LocallyIntegrable h volume := hh_cont.locallyIntegrable
  obtain ⟨R, hR_pos, hR_sub⟩ := hh_supp.isCompact.isBounded.subset_ball_lt 0 (0 : E)
  let B₀ : Set E := closedBall (0 : E) (R + 1)
  have hB₀_int : ∫⁻ x in B₀, w x ∂volume < ∞ :=
    (lintegral_mono_set (closedBall_subset_ball (by linarith : R + 1 < R + 2))).trans_lt
      (hw.lintegral_ball_lt_top 0 (by linarith))
  let W : ℝ≥0∞ := ∫⁻ x in B₀, w x ∂volume
  have h4W_pos : (4 * (W + 1) : ℝ≥0∞) ≠ 0 := by positivity
  have h4W_top : (4 * (W + 1) : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.mpr ⟨hB₀_int.ne, ENNReal.one_ne_top⟩)
  have hη_real_pos : 0 < (ε₀ / (4 * (W + 1))).toReal :=
    ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨hε₀_pos.ne', h4W_top⟩)
      (ENNReal.div_ne_top hε₀_top h4W_pos)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) (R + 2)).uniformContinuousOn_of_continuous
      hh_cont.continuousOn)
    ((ε₀ / (4 * (W + 1))).toReal) hη_real_pos
  have hε4_ofReal : ENNReal.ofReal ((ε₀ / (4 * (W + 1))).toReal) ≤ ε₀ / (4 * (W + 1)) :=
    ENNReal.ofReal_toReal_le
  have hle_div4 : ∀ (a b : ℝ≥0∞), a ≤ b → a * (ε₀ / (4 * b)) ≤ ε₀ / 4 := fun a b hab ↦
    calc a * (ε₀ / (4 * b)) ≤ b * (ε₀ / (4 * b)) := mul_le_mul_left hab _
      _ = b * ((ε₀ / 4) / b) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
          ring
      _ ≤ ε₀ / 4 := ENNReal.mul_div_le
  filter_upwards [hψ_cont, hψ_supp, hψ_nn, hψ_int, hψ_rad,
    hr_tend.eventually (gt_mem_nhds (lt_min hη_pos zero_lt_one))] with
      i hi_cont hi_supp hi_nn hi_int hi_rad hi_r
  have hi_csupp : HasCompactSupport (ψ i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r i)) hi_supp
  have hsub_conv : ∀ x : E,
      (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
        (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x =
        (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x := fun x ↦ by
    have hg_ex : Integrable (fun y ↦ ψ i (x - y) • g y) volume := by
      simpa only [ContinuousLinearMap.lsmul_apply] using
        (hi_csupp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          hi_cont hg_loc x).integrable_swap
    have hh_ex : Integrable (fun y ↦ ψ i (x - y) • h y) volume := by
      simpa only [ContinuousLinearMap.lsmul_apply] using
        (hi_csupp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          hi_cont hh_loc x).integrable_swap
    simp only [convolution_lsmul_swap]
    rw [← integral_sub hg_ex hh_ex]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [Pi.sub_apply, smul_sub])
  have htri : ∀ x : E,
      ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ₑ ≤
        ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x‖ₑ +
        (‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ + ‖h x - g x‖ₑ) := by
    intro x
    have hdecomp : (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x =
        (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x +
          (((ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x) + (h x - g x)) := by
      rw [← hsub_conv x]; abel
    rw [hdecomp]
    exact (eNorm_add_le _ _).trans (add_le_add_right (eNorm_add_le _ _) _)
  have hterm1 :
      ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x‖ₑ * w x ∂volume ≤
        (C : ℝ≥0∞) * δ :=
    (lintegral_enorm_convolution_mul_weight_le hi_cont hi_csupp hi_nn hi_int hi_rad
      hw.aemeasurable hC (hg_meas.sub hh_cont.aestronglyMeasurable)).trans
      (mul_le_mul_right hh_w C)
  have hterm3 : ∫⁻ x, ‖h x - g x‖ₑ * w x ∂volume ≤ δ := by
    simpa only [eNorm_sub_rev] using hh_w
  have hterm2_pt : ∀ x : E,
      ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ ≤
        B₀.indicator (fun _ ↦ ε₀ / (4 * (W + 1))) x := by
    intro x
    by_cases hxB : x ∈ B₀
    · rw [Set.indicator_of_mem hxB]
      have hx2 : x ∈ closedBall (0 : E) (R + 2) :=
        closedBall_subset_closedBall (by linarith) hxB
      have hψ_i : Integrable (ψ i) volume := hi_cont.integrable_of_hasCompactSupport hi_csupp
      have hh_ex : Integrable (fun t ↦ ψ i t • h (x - t)) volume := by
        simpa only [ContinuousLinearMap.lsmul_apply] using
          (hi_csupp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
            hi_cont hh_loc x).integrable
      have hdiff_eq : (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x =
          ∫ t, ψ i t • (h (x - t) - h x) ∂volume := by
        rw [convolution_lsmul]
        calc (∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ψ i t) (h (x - t)) ∂volume) - h x
            = (∫ t, ψ i t • h (x - t) ∂volume) - ∫ t, ψ i t • h x ∂volume := by
              simp only [ContinuousLinearMap.lsmul_apply]
              rw [integral_smul_const, hi_int, one_smul]
          _ = ∫ t, ψ i t • (h (x - t) - h x) ∂volume := by
              rw [← integral_sub hh_ex (hψ_i.smul_const (h x))]
              exact integral_congr_ae (.of_forall fun t ↦ by simp [smul_sub])
      rw [hdiff_eq]
      have hnorm_le : ‖∫ t, ψ i t • (h (x - t) - h x) ∂volume‖ ≤
          (ε₀ / (4 * (W + 1))).toReal := by
        have hint_sub : Integrable (fun t ↦ ψ i t • (h (x - t) - h x)) volume :=
          (hh_ex.sub (hψ_i.smul_const (h x))).congr (.of_forall fun t ↦ by simp [smul_sub])
        calc ‖∫ t, ψ i t • (h (x - t) - h x) ∂volume‖
            ≤ ∫ t, ‖ψ i t • (h (x - t) - h x)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ t, ψ i t * (ε₀ / (4 * (W + 1))).toReal ∂volume := by
              refine integral_mono hint_sub.norm (hψ_i.mul_const _) fun t ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hi_nn t)]
              by_cases ht : t ∈ Function.support (ψ i)
              · have ht_ball : ‖t‖ ≤ r i := by
                  simpa only [mem_closedBall, dist_zero_right] using hi_supp ht
                have hxt_ball : x - t ∈ closedBall (0 : E) (R + 2) := by
                  rw [mem_closedBall, dist_zero_right]
                  have hx1 : ‖x‖ ≤ R + 1 := by simpa [B₀, mem_closedBall] using hxB
                  calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
                    _ ≤ (R + 1) + r i := add_le_add hx1 ht_ball
                    _ ≤ R + 2 := by linarith [hi_r.trans_le (min_le_right η 1)]
                have hdist : dist (x - t) x < η := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                  exact ht_ball.trans_lt (hi_r.trans_le (min_le_left η 1))
                have hle := (hη_uc (x - t) hxt_ball x hx2 hdist).le
                rw [dist_eq_norm] at hle
                exact mul_le_mul_of_nonneg_left hle (hi_nn t)
              · rw [Function.notMem_support.mp ht, zero_mul, zero_mul]
          _ = (ε₀ / (4 * (W + 1))).toReal := by rw [integral_mul_const, hi_int, one_mul]
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hnorm_le).trans hε4_ofReal
    · rw [Set.indicator_of_notMem hxB]
      have hx_gt : R + 1 < ‖x‖ := by
        simpa [B₀, mem_closedBall, dist_zero_right, not_le] using hxB
      have hhx : h x = 0 := by
        by_contra hne
        have hmem := hR_sub (subset_tsupport h (Function.mem_support.mpr hne))
        rw [mem_ball, dist_zero_right] at hmem; linarith
      have hconv_zero : (ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x = 0 := by
        rw [convolution_lsmul]
        refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Function.support (ψ i)
        · have ht_ball : ‖t‖ ≤ r i := by
            simpa only [mem_closedBall, dist_zero_right] using hi_supp ht
          have hxt_gt : R < ‖x - t‖ := by
            have h1 := norm_sub_norm_le x t; linarith [hi_r.trans_le (min_le_right η 1)]
          have hhxt : h (x - t) = 0 := by
            by_contra hne
            have hmem := hR_sub (subset_tsupport h (Function.mem_support.mpr hne))
            rw [mem_ball, dist_zero_right] at hmem; linarith
          simp [hhxt]
        · simp [Function.notMem_support.mp ht]
      simp [hconv_zero, hhx]
  have hterm2 :
      ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ * w x ∂volume ≤
        W * (ε₀ / (4 * (W + 1))) := by
    calc ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ * w x ∂volume
        ≤ ∫⁻ x, B₀.indicator (fun _ ↦ ε₀ / (4 * (W + 1))) x * w x ∂volume :=
          lintegral_mono fun x ↦ mul_le_mul_left (hterm2_pt x) (w x)
      _ = ∫⁻ x in B₀, (ε₀ / (4 * (W + 1))) * w x ∂volume := by
          rw [← lintegral_indicator measurableSet_closedBall]
          exact lintegral_congr fun x ↦ by by_cases hx : x ∈ B₀ <;> simp [B₀, hx]
      _ = W * (ε₀ / (4 * (W + 1))) := by
          rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top hε₀_top h4W_pos), mul_comm]
  have hsum1 : (C : ℝ≥0∞) * δ + δ ≤ ε₀ / 4 := by
    calc (C : ℝ≥0∞) * δ + δ = ((C : ℝ≥0∞) + 1) * (ε₀ / (4 * ((C : ℝ≥0∞) + 1))) := by ring
      _ ≤ ε₀ / 4 := hle_div4 _ _ le_rfl
  have hm1 : AEMeasurable
      (fun x ↦ ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x‖ₑ * w x) volume :=
    (hi_csupp.continuous_convolution_left _ hi_cont (hg_loc.sub hh_loc)).eNorm.measurable
      |>.aemeasurable.mul hw.aemeasurable
  have hm2 : AEMeasurable
      (fun x ↦ ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ * w x) volume :=
    ((hi_csupp.continuous_convolution_left _ hi_cont hh_loc).sub hh_cont).eNorm.measurable
      |>.aemeasurable.mul hw.aemeasurable
  have htot :
      ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ₑ * w x ∂volume ≤
        ε₀ / 4 + ε₀ / 4 :=
    calc ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ₑ * w x ∂volume
        ≤ ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x‖ₑ * w x +
            (‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ * w x +
              ‖h x - g x‖ₑ * w x) ∂volume :=
          lintegral_mono fun x ↦ (mul_le_mul_left (htri x) (w x)).trans_eq (by ring)
      _ = ∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g - h)) x‖ₑ * w x ∂volume +
            (∫⁻ x, ‖(ψ i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ₑ * w x ∂volume +
              ∫⁻ x, ‖h x - g x‖ₑ * w x ∂volume) := by
          rw [lintegral_add_left' hm1, lintegral_add_left' hm2]
      _ ≤ (C : ℝ≥0∞) * δ + (W * (ε₀ / (4 * (W + 1))) + δ) :=
          add_le_add hterm1 (add_le_add hterm2 hterm3)
      _ = ((C : ℝ≥0∞) * δ + δ) + W * (ε₀ / (4 * (W + 1))) := by ac_rfl
      _ ≤ ε₀ / 4 + ε₀ / 4 := add_le_add hsum1 (hle_div4 W (W + 1) le_self_add)
  have hlt_eps0 : ε₀ / 4 + ε₀ / 4 < ε₀ := by
    calc ε₀ / 4 + ε₀ / 4 = (2 / 4 : ℝ≥0∞) * ε₀ := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ < 1 * ε₀ := ENNReal.mul_lt_mul_left hε₀_pos.ne' hε₀_top
          (by rw [ENNReal.div_lt_iff (.inl (by norm_num)) (.inl (by norm_num))]; norm_num)
      _ = ε₀ := one_mul ε₀
  exact htot.trans (hlt_eps0.le.trans hε₀_le)

/-- Weighted $L^1(w)$ approximate-identity convergence for `explicitRadialMollifier (r i)`. -/
theorem tendsto_lintegral_enorm_explicitRadialMollifier_convolution_sub_mul_weight
    {ι F : Type*} {l : Filter ι} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : ι → ℝ} (hr_pos : ∀ᶠ i in l, 0 < r i) (hr_tend : Tendsto r l (𝓝 0))
    {w : E → ℝ≥0∞} (hw : IsPointwiseA1 volume w) {g : E → F}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : ∫⁻ x, ‖g x‖ₑ * w x ∂volume < ∞) :
    Tendsto (fun i ↦ ∫⁻ x, ‖(explicitRadialMollifier (r i) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] g) x - g x‖ₑ * w x ∂volume) l (𝓝 0) :=
  tendsto_lintegral_enorm_convolution_sub_mul_weight hr_tend
    (.of_forall fun i ↦ continuous_explicitRadialMollifier (r i))
    (hr_pos.mono fun _ hi ↦
      (support_explicitRadialMollifier_subset hi).trans ball_subset_closedBall)
    (.of_forall fun i ↦ explicitRadialMollifier_nonneg (r i))
    (hr_pos.mono fun _ hi ↦ integral_explicitRadialMollifier hi)
    (.of_forall fun i ↦ isRadialAntitone_explicitRadialMollifier (r i))
    hw hg_meas hg_int

end PointwiseA1Convolution

section GlobalDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Global $A_1$ Polynomial Decay Lower Bound**: any pointwise $A_1$ weight on a
finite-dimensional real inner product space `E` with positive integral on the unit ball satisfies
`c * (‖x‖ + 1) ^ (-dim E) ≤ w x` for every `x : E` and some `c > 0`. -/
theorem exists_const_mul_norm_add_one_pow_neg_le_of_isPointwiseA1With {C : ℝ≥0}
    {w : E → ℝ≥0∞} (hw : IsPointwiseA1With C volume w)
    (hw_pos : 0 < ∫⁻ y in ball (0 : E) 1, w y ∂volume) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ x : E, (c : ℝ≥0∞) * ENNReal.ofReal ((‖x‖ + 1) ^ (-(Module.finrank ℝ E : ℝ))) ≤ w x := by
  let I₁ : ℝ≥0∞ := min (∫⁻ y in ball (0 : E) 1, w y ∂volume) 1
  have hI₁_pos : 0 < I₁ := lt_min hw_pos zero_lt_one
  have hI₁_top : I₁ < ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have hI₁_le : I₁ ≤ ∫⁻ y in ball (0 : E) 1, w y ∂volume := min_le_left _ _
  let V₀ : ℝ≥0∞ := volume (ball (0 : E) 1)
  have hV₀_pos : 0 < V₀ := isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hV₀_top : V₀ < ∞ := measure_ball_lt_top
  have hC_pos : 0 < C := by
    have hx0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
    have havg0 : ⨍⁻ y in ball (0 : E) 1, w y ∂volume ≤ (C : ℝ≥0∞) * w 0 := by
      simpa only [eNorm_eq_self] using
        (TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hx0).trans (hw 0)
    have havg0_pos : 0 < ⨍⁻ y in ball (0 : E) 1, w y ∂volume := by
      rw [setLAverage_eq]
      exact ENNReal.div_pos hw_pos.ne' hV₀_top.ne
    have hCw0 : 0 < (C : ℝ≥0∞) * w 0 := havg0_pos.trans_le havg0
    by_contra hle
    have hC0 : C = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    simp [hC0] at hCw0
  let c₀ : ℝ≥0∞ := I₁ / ((C : ℝ≥0∞) * V₀)
  have hCV_pos : (C : ℝ≥0∞) * V₀ ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.mpr hC_pos.ne') hV₀_pos.ne'
  have hCV_top : (C : ℝ≥0∞) * V₀ ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hV₀_top.ne
  have hc₀_pos : 0 < c₀ := ENNReal.div_pos hI₁_pos.ne' hCV_top
  have hc₀_top : c₀ < ∞ := ENNReal.div_lt_top hI₁_top.ne hCV_pos
  refine ⟨c₀.toNNReal, ENNReal.toNNReal_pos hc₀_pos.ne' hc₀_top.ne, fun x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hc₀_top.ne]
  let r : ℝ := ‖x‖ + 1
  have hr : 0 < r := by positivity
  have hB_sub : ball (0 : E) 1 ⊆ ball x r := fun y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ < 1 + ‖x‖ := add_lt_add_left hy ‖x‖
      _ = r := add_comm 1 ‖x‖
  have hvol : volume (ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * V₀ :=
    Measure.addHaar_ball_of_pos volume x hr
  have hrpow_pos : 0 < ENNReal.ofReal (r ^ Module.finrank ℝ E) :=
    ENNReal.ofReal_pos.mpr (pow_pos hr _)
  have havg_le : ⨍⁻ y in ball x r, w y ∂volume ≤ (C : ℝ≥0∞) * w x := by
    simpa only [eNorm_eq_self] using
      (TauCeti.setLAverage_le_uncenteredMaximalFunction volume w (mem_ball_self hr)).trans (hw x)
  have hmul_le : I₁ / (ENNReal.ofReal (r ^ Module.finrank ℝ E) * V₀) ≤ (C : ℝ≥0∞) * w x := by
    refine le_trans ?_ havg_le
    rw [setLAverage_eq, hvol]
    exact ENNReal.div_le_div_right (hI₁_le.trans (lintegral_mono_set hB_sub)) _
  have hr_neg : ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) =
      (ENNReal.ofReal (r ^ Module.finrank ℝ E))⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hr _)]
  rw [hr_neg]
  calc c₀ * (ENNReal.ofReal (r ^ Module.finrank ℝ E))⁻¹
      = (I₁ / (ENNReal.ofReal (r ^ Module.finrank ℝ E) * V₀)) / (C : ℝ≥0∞) := by
        dsimp only [c₀]
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl (ENNReal.coe_ne_zero.mpr hC_pos.ne')) (.inl ENNReal.coe_ne_top),
          ENNReal.mul_inv (.inl hrpow_pos.ne') (.inl ENNReal.ofReal_ne_top)]
        ring
    _ ≤ ((C : ℝ≥0∞) * w x) / (C : ℝ≥0∞) := ENNReal.div_le_div_right hmul_le _
    _ = w x := by
        rw [mul_comm (C : ℝ≥0∞) (w x),
          ENNReal.mul_div_cancel_right (ENNReal.coe_ne_zero.mpr hC_pos.ne') ENNReal.coe_ne_top]

/-- **Global $A_1$ Polynomial Decay Lower Bound** for any `IsPointwiseA1 volume w`. -/
theorem IsPointwiseA1.exists_const_mul_norm_add_one_pow_neg_le {w : E → ℝ≥0∞}
    (hw : IsPointwiseA1 volume w) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ x : E, (c : ℝ≥0∞) * ENNReal.ofReal ((‖x‖ + 1) ^ (-(Module.finrank ℝ E : ℝ))) ≤ w x := by
  obtain ⟨C, hC⟩ := hw.2.2.2
  have hB_pos : (volume (ball (0 : E) 1)) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
  exact exists_const_mul_norm_add_one_pow_neg_le_of_isPointwiseA1With hC
    (setLIntegral_ball_pos_of_aemeasurable_pos hw.aemeasurable hw.pos hB_pos)

end GlobalDecay

/-! ### 4. Strict Separation Witnesses on `ℝ` -/

section RealSeparations

/-- Every positive finite constant weight on `ℝ` belongs to `IsPointwiseA1Star volume` with
`pointwiseA1Const = 1`. -/
theorem isPointwiseA1Star_const_real {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsPointwiseA1Star (volume : Measure ℝ) (fun _ ↦ c) :=
  isPointwiseA1Star_const (fun _ _ _ ↦ measure_ball_lt_top) hc₀ hc_top

/-- Exact characteristic `pointwiseA1Const volume (fun _ ↦ c) = 1` on `ℝ` for `0 < c < ∞`. -/
theorem pointwiseA1Const_const_real {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    pointwiseA1Const (volume : Measure ℝ) (fun _ ↦ c) = 1 :=
  le_antisymm (sInf_le (isPointwiseA1With_one_const volume c))
    (MeasureTheory.one_le_pointwiseA1Const
      (isPointwiseA1Star_const_real hc₀ hc_top).isPointwiseA1)

/-- Strict separation `A_1^* ⊊ A_1^{\mathrm{pt}}`: modifying the constant weight `1` at the single
point `0` to `2` gives a pointwise $A_1$ weight on `ℝ` that is not lower semicontinuous. -/
theorem exists_isPointwiseA1_and_not_isPointwiseA1Star_real :
    ∃ w : ℝ → ℝ≥0∞, IsPointwiseA1 (volume : Measure ℝ) w ∧
      ¬ IsPointwiseA1Star (volume : Measure ℝ) w := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 2 else 1
  have hw_ae : w =ᵐ[volume] (fun _ ↦ (1 : ℝ≥0∞)) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := (0 : ℝ)))
    simpa [w] using hx
  have hw_meas : AEMeasurable w volume :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const).aemeasurable
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_ge1 : ∀ x : ℝ, (1 : ℝ≥0∞) ≤ w x := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hM_le1 : ∀ x : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) w x ≤ 1 := by
    intro x
    refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
    simp only [eNorm_eq_self]
    rw [laverage_congr (ae_restrict_of_ae hw_ae), setLAverage_eq, setLIntegral_const, one_mul]
    exact ENNReal.div_self_le_one
  have hw_A1 : IsPointwiseA1 (volume : Measure ℝ) w := by
    refine isPointwiseA1_iff.mpr ⟨hw_meas, fun x r hr ↦ ?_, hw_pos, 1, fun x ↦ ?_⟩
    · rw [lintegral_congr_ae (ae_restrict_of_ae hw_ae), setLIntegral_const, one_mul]
      exact measure_ball_lt_top
    · rw [ENNReal.coe_one, one_mul]
      exact (hM_le1 x).trans (hw_ge1 x)
  refine ⟨w, hw_A1, fun hstar ↦ ?_⟩
  have hle0 := hstar.lowerSemicontinuous.le_uncenteredMaximalFunction (μ := volume) 0
  have h0_le : w 0 ≤ 1 := hle0.trans (hM_le1 0)
  have h0_eq : w 0 = 2 := by simp [w]
  rw [h0_eq] at h0_le
  norm_num at h0_le

/-- Strict separation `A_1^{\mathrm{pt}} ⊊ A_1`: setting the constant weight `1` to `0` at the
origin gives a Muckenhoupt $A_1$ weight on `ℝ` that is not in pointwise $A_1$. -/
theorem exists_isMuckenhouptOne_and_not_isPointwiseA1_real :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptOne (volume : Measure ℝ) w ∧
      ¬ IsPointwiseA1 (volume : Measure ℝ) w := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then 0 else 1
  have hw_ae : w =ᵐ[volume] (fun _ ↦ (1 : ℝ≥0∞)) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := (0 : ℝ)))
    simpa [w] using hx
  have hw_meas : AEMeasurable w volume :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const).aemeasurable
  have hM_le1 : ∀ x : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) w x ≤ 1 := by
    intro x
    refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
    simp only [eNorm_eq_self]
    rw [laverage_congr (ae_restrict_of_ae hw_ae), setLAverage_eq, setLIntegral_const, one_mul]
    exact ENNReal.div_self_le_one
  have hw_M1 : IsMuckenhouptOne (volume : Measure ℝ) w := by
    refine isMuckenhouptOne_iff.mpr ⟨hw_meas, ?_, 1, isMuckenhouptOneWith_iff.mpr ?_⟩
    · filter_upwards [hw_ae] with x hx
      rw [hx]
      exact ⟨zero_lt_one, ENNReal.one_lt_top⟩
    · filter_upwards [hw_ae] with x hx
      rw [ENNReal.coe_one, hx, one_mul]
      exact hM_le1 x
  refine ⟨w, hw_M1, fun hpt ↦ ?_⟩
  have h0_pos := hpt.pos 0
  have h0_eq : w 0 = 0 := by simp [w]
  rw [h0_eq] at h0_pos
  exact lt_irrefl 0 h0_pos

end RealSeparations

end MeasureTheory

end
