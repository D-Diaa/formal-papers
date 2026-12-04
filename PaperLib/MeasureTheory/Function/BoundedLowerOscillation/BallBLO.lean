module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import PaperLib.MeasureTheory.Measure.MeasureTheory.PreciseRepresentative
import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Ball-Based Bounded Lower Oscillation and Coifman--Rochberg Characterization

This module develops the theory of functions of **bounded lower oscillation** ($\mathrm{BLO}$)
defined via open balls on pseudometric measure spaces and on Euclidean spaces
`EuclideanSpace ℝ (Fin n)`:

1. **Ball lower oscillation, seminorm, and membership**: the lower mean oscillation
   `MeasureTheory.ballBloOscillation` on open balls `Metric.ball x r`, the supremum seminorm
   `MeasureTheory.ballBloSeminorm`, the membership predicate `MeasureTheory.MemBallBLO`, the
   real-valued seminorm `MeasureTheory.ballBloNorm`, the `setAverage - essInf` identity, and
   essential lower-bound and membership criteria.
2. **Comparison with $\mathrm{BMO}$ and $L^\infty$ perturbations**: the sharp factor-`2`
   embedding `TauCeti.bmoSeminorm f μ ≤ 2 * ballBloSeminorm μ f`
   (`MeasureTheory.bmoSeminorm_le_two_mul_ballBloSeminorm`, `MeasureTheory.MemBallBLO.memBMO`)
   and stability under $L^\infty$ perturbations (`MeasureTheory.MemBallBLO.sub_of_memLp_top`).
3. **Euclidean doubling, Lebesgue differentiation, and Coifman--Rochberg $A_1$ equivalence**:
   dyadic concentric-ball bounds (`MeasureTheory.MemBallBLO.setAverage_sub_essInf_ball_two_pow_le`,
   `MeasureTheory.MemBallBLO.setAverage_ball_two_pow_sub_essInf_le`), the almost-everywhere
   ball-average domination bound (`MeasureTheory.MemBallBLO.ae_setAverage_sub_le`), and both
   directions of the Coifman--Rochberg theorem identifying $\mathrm{BLO}(\mathbb{R}^n)$ with
   logarithms of Muckenhoupt $A_1$ weights (`MeasureTheory.MemBallBLO.exists_isMuckenhouptOne` and
   `MeasureTheory.isMuckenhouptOne_exp_imp_memBallBLO`).

## Main declarations

* `MeasureTheory.ballBloOscillation`, `MeasureTheory.ballBloSeminorm`,
  `MeasureTheory.MemBallBLO`, `MeasureTheory.ballBloNorm`.
* `MeasureTheory.ballBloOscillation_eq_ofReal_setAverage_sub_essInf`,
  `MeasureTheory.MemBallBLO.bddBelow_ae_ball`,
  `MeasureTheory.MemBallBLO.setAverage_sub_essInf_le`,
  `MeasureTheory.memBallBLO_of_forall_setAverage_sub_essInf_le`.
* `MeasureTheory.bmoSeminorm_le_two_mul_ballBloSeminorm`, `MeasureTheory.MemBallBLO.memBMO`,
  `MeasureTheory.MemBallBLO.sub_of_memLp_top`.
* `MeasureTheory.MemBallBLO.setAverage_sub_essInf_ball_two_pow_le`,
  `MeasureTheory.MemBallBLO.setAverage_ball_two_pow_sub_essInf_le`,
  `MeasureTheory.MemBallBLO.ae_setAverage_sub_le`,
  `MeasureTheory.MemBallBLO.exists_isMuckenhouptOne`,
  `MeasureTheory.isMuckenhouptOne_exp_imp_memBallBLO`.
-/

public section

open Filter Function MeasureTheory Metric Set
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Ball Lower Oscillation, Seminorm, and Membership -/

section BallBLODefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma restrict_ne_zero_of_measure_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : 0 < μ s) : μ.restrict s ≠ 0 := fun h0 ↦
  hs.ne' (by simpa using congrArg (fun ν : Measure α ↦ ν univ) h0)

/-- Lower mean oscillation of `f : X → ℝ` on the open ball `Metric.ball x r` with respect to
`μ`. -/
@[expose]
noncomputable def ballBloOscillation (μ : Measure X) (f : X → ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  essSup (fun y ↦ ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) - f y))
    (μ.restrict (Metric.ball x r))

/-- Definitional unfolding of `MeasureTheory.ballBloOscillation`. -/
theorem ballBloOscillation_def (μ : Measure X) (f : X → ℝ) (x : X) (r : ℝ) :
    ballBloOscillation μ f x r =
      essSup (fun y ↦ ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) - f y))
        (μ.restrict (Metric.ball x r)) := rfl

/-- On a `μ`-null ball, `MeasureTheory.ballBloOscillation` vanishes. -/
@[simp]
theorem ballBloOscillation_of_measure_zero {μ : Measure X} {f : X → ℝ} {x : X} {r : ℝ}
    (hr : μ (Metric.ball x r) = 0) :
    ballBloOscillation μ f x r = 0 := by
  rw [ballBloOscillation_def, Measure.restrict_eq_zero.mpr hr, essSup_measure_zero]
  rfl

/-- `MeasureTheory.ballBloOscillation` depends only on the `μ.restrict (Metric.ball x r)`-a.e.
class of `f`. -/
theorem ballBloOscillation_congr_ae {μ : Measure X} {f g : X → ℝ} {x : X} {r : ℝ}
    (h : f =ᵐ[μ.restrict (Metric.ball x r)] g) :
    ballBloOscillation μ f x r = ballBloOscillation μ g x r := by
  rw [ballBloOscillation_def, ballBloOscillation_def]
  have havg : (⨍ z in Metric.ball x r, f z ∂μ) = ⨍ z in Metric.ball x r, g z ∂μ :=
    average_congr h
  exact essSup_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [havg, hy])

/-- On a ball `Metric.ball x r` of positive finite `μ`-measure where `f` is integrable and
essentially bounded below, `ballBloOscillation μ f x r` equals
`ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) - essInf f (μ.restrict (Metric.ball x r)))`. -/
theorem ballBloOscillation_eq_ofReal_setAverage_sub_essInf {μ : Measure X} {f : X → ℝ}
    {x : X} {r : ℝ} (hs₀ : 0 < μ (Metric.ball x r)) (hs_top : μ (Metric.ball x r) < ∞)
    (hf : IntegrableOn f (Metric.ball x r) μ)
    (hbdd : ∃ m, ∀ᵐ y ∂μ.restrict (Metric.ball x r), m ≤ f y) :
    ballBloOscillation μ f x r =
      ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) -
        essInf f (μ.restrict (Metric.ball x r))) := by
  rw [ballBloOscillation_def]
  let s : Set X := Metric.ball x r
  let A : ℝ := ⨍ z in s, f z ∂μ
  let m₀ : ℝ := essInf f (μ.restrict s)
  have hm₀A : m₀ ≤ A := essInf_le_setAverage hs₀.ne' hs_top.ne hf hbdd
  have hμs : μ.restrict s ≠ 0 := restrict_ne_zero_of_measure_pos hs₀
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le _ ((ae_essInf_le_of_bddBelow hbdd).mono fun y hy ↦
      ENNReal.ofReal_le_ofReal (by linarith))
  · rcases eq_or_lt_of_le (sub_nonneg.mpr hm₀A) with hzero | hpos
    · rw [← hzero, ENNReal.ofReal_zero]
      exact bot_le
    · refine le_of_forall_lt fun c hc ↦ ?_
      have hc_top : c ≠ ∞ := (hc.trans_le le_top).ne_top
      have hc_real : c.toReal < A - m₀ := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hc_top]
        exact hc
      let ε : ℝ := (A - m₀ - c.toReal) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hnot_ae : ¬ (∀ᵐ y ∂μ.restrict s, m₀ + ε ≤ f y) := fun hae ↦ by
        linarith [(le_essInf_iff_ae_le hμs hbdd).mpr hae]
      by_contra hlt
      push Not at hlt
      let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (A - f y)
      refine hnot_ae (((ENNReal.ae_le_essSup g).mono fun y hy ↦ hy.trans hlt).mono fun y hy ↦ ?_)
      have hAy : A - f y ≤ c.toReal := by
        rcases le_or_gt (A - f y) 0 with hnp | _
        · exact hnp.trans ENNReal.toReal_nonneg
        · rw [← ENNReal.ofReal_toReal hc_top] at hy
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hy
      dsimp [ε]
      linarith

/-- Ball-based $\mathrm{BLO}$ seminorm of `f : X → ℝ` with respect to `μ` in `ℝ≥0∞`. -/
@[expose]
noncomputable def ballBloSeminorm (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r), ballBloOscillation μ f x r

/-- Definitional unfolding of `MeasureTheory.ballBloSeminorm`. -/
theorem ballBloSeminorm_def (μ : Measure X) (f : X → ℝ) :
    ballBloSeminorm μ f = ⨆ (x : X) (r : ℝ) (_ : 0 < r), ballBloOscillation μ f x r := rfl

/-- On any open ball of positive radius, `ballBloOscillation μ f x r ≤ ballBloSeminorm μ f`. -/
theorem ballBloOscillation_le_ballBloSeminorm (μ : Measure X) (f : X → ℝ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ballBloOscillation μ f x r ≤ ballBloSeminorm μ f := by
  rw [ballBloSeminorm_def]
  exact le_iSup₂_of_le x r (le_iSup_of_le hr le_rfl)

/-- Universal ball-oscillation bound characterization of `MeasureTheory.ballBloSeminorm`. -/
theorem ballBloSeminorm_le_iff {μ : Measure X} {f : X → ℝ} {a : ℝ≥0∞} :
    ballBloSeminorm μ f ≤ a ↔ ∀ (x : X) {r : ℝ}, 0 < r → ballBloOscillation μ f x r ≤ a :=
  ⟨fun h x _ hr ↦ (ballBloOscillation_le_ballBloSeminorm μ f x hr).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- `MeasureTheory.ballBloSeminorm` depends only on the `μ`-almost-everywhere class of `f`. -/
theorem ballBloSeminorm_congr_ae {μ : Measure X} {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    ballBloSeminorm μ f = ballBloSeminorm μ g := by
  rw [ballBloSeminorm_def, ballBloSeminorm_def]
  exact iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦
    ballBloOscillation_congr_ae (ae_restrict_of_ae h)

/-- The ball-based $\mathrm{BLO}$ seminorm of a constant function vanishes on a proper pseudometric
space with a measure finite on compact sets. -/
@[simp]
theorem ballBloSeminorm_const [ProperSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (c : ℝ) :
    ballBloSeminorm μ (fun _ : X ↦ c) = 0 := by
  rw [ballBloSeminorm_def]
  refine iSup₂_eq_bot.mpr fun x r ↦ iSup_eq_bot.mpr fun _ ↦ ?_
  by_cases h0 : μ (Metric.ball x r) = 0
  · exact ballBloOscillation_of_measure_zero h0
  · rw [ballBloOscillation_def, setAverage_const h0 measure_ball_lt_top.ne]
    refine le_bot_iff.mp (essSup_le_of_ae_le _ (.of_forall fun _ ↦ ?_))
    simp

/-- The ball-based $\mathrm{BLO}$ seminorm of the zero function vanishes. -/
@[simp]
theorem ballBloSeminorm_zero (μ : Measure X) :
    ballBloSeminorm μ (0 : X → ℝ) = 0 := by
  rw [ballBloSeminorm_def]
  refine iSup₂_eq_bot.mpr fun x r ↦ iSup_eq_bot.mpr fun _ ↦ ?_
  by_cases h0 : μ (Metric.ball x r) = 0
  · exact ballBloOscillation_of_measure_zero h0
  · rw [ballBloOscillation_def]
    refine le_bot_iff.mp (essSup_le_of_ae_le _ (.of_forall fun _ ↦ ?_))
    simp

/-- Membership predicate for ball-based bounded lower oscillation with respect to `μ`. -/
@[expose]
def MemBallBLO (μ : Measure X) (f : X → ℝ) : Prop :=
  LocallyIntegrable f μ ∧ ballBloSeminorm μ f < ∞

/-- Definitional unfolding of `MeasureTheory.MemBallBLO`. -/
theorem memBallBLO_def (μ : Measure X) (f : X → ℝ) :
    MemBallBLO μ f = (LocallyIntegrable f μ ∧ ballBloSeminorm μ f < ∞) := rfl

/-- Characterization of `MeasureTheory.MemBallBLO`. -/
@[simp, grind =]
theorem memBallBLO_iff {μ : Measure X} {f : X → ℝ} :
    MemBallBLO μ f ↔ LocallyIntegrable f μ ∧ ballBloSeminorm μ f < ∞ := Iff.rfl

/-- Local integrability projection from `MeasureTheory.MemBallBLO`. -/
theorem MemBallBLO.locallyIntegrable {μ : Measure X} {f : X → ℝ} (hf : MemBallBLO μ f) :
    LocallyIntegrable f μ := hf.1

/-- Finiteness of `ballBloSeminorm` from `MeasureTheory.MemBallBLO`. -/
theorem MemBallBLO.ballBloSeminorm_lt_top {μ : Measure X} {f : X → ℝ} (hf : MemBallBLO μ f) :
    ballBloSeminorm μ f < ∞ := hf.2

/-- Non-infinity of `ballBloSeminorm` from `MeasureTheory.MemBallBLO`. -/
theorem MemBallBLO.ballBloSeminorm_ne_top {μ : Measure X} {f : X → ℝ} (hf : MemBallBLO μ f) :
    ballBloSeminorm μ f ≠ ∞ := hf.2.ne

/-- Almost-everywhere congruence of `MeasureTheory.MemBallBLO`. -/
theorem MemBallBLO.congr_ae {μ : Measure X} {f g : X → ℝ} (hf : MemBallBLO μ f)
    (h : f =ᵐ[μ] g) : MemBallBLO μ g :=
  ⟨hf.1.congr h, ballBloSeminorm_congr_ae h ▸ hf.2⟩

/-- Every constant function belongs to `MeasureTheory.MemBallBLO` on a proper pseudometric space
with a measure finite on compact sets. -/
theorem memBallBLO_const [ProperSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (c : ℝ) :
    MemBallBLO μ (fun _ : X ↦ c) :=
  ⟨locallyIntegrable_const c, by simp⟩

/-- The zero function belongs to `MeasureTheory.MemBallBLO`. -/
theorem memBallBLO_zero (μ : Measure X) : MemBallBLO μ (0 : X → ℝ) :=
  ⟨locallyIntegrable_zero, by simp⟩

/-- Real-valued ball-based $\mathrm{BLO}$ seminorm `(ballBloSeminorm μ f).toReal`. -/
@[expose]
noncomputable def ballBloNorm (μ : Measure X) (f : X → ℝ) : ℝ :=
  (ballBloSeminorm μ f).toReal

/-- Definitional unfolding of `MeasureTheory.ballBloNorm`. -/
theorem ballBloNorm_def (μ : Measure X) (f : X → ℝ) :
    ballBloNorm μ f = (ballBloSeminorm μ f).toReal := rfl

/-- Nonnegativity of `MeasureTheory.ballBloNorm`. -/
theorem ballBloNorm_nonneg (μ : Measure X) (f : X → ℝ) : 0 ≤ ballBloNorm μ f :=
  ENNReal.toReal_nonneg

/-- For `MemBallBLO μ f`, `ENNReal.ofReal (ballBloNorm μ f) = ballBloSeminorm μ f`. -/
theorem ofReal_ballBloNorm {μ : Measure X} {f : X → ℝ} (hf : MemBallBLO μ f) :
    ENNReal.ofReal (ballBloNorm μ f) = ballBloSeminorm μ f :=
  ENNReal.ofReal_toReal hf.2.ne

/-- Every `f` with `MemBallBLO μ f` is essentially bounded below on every open ball of positive
radius. -/
theorem MemBallBLO.bddBelow_ae_ball {μ : Measure X} {f : X → ℝ} (hf : MemBallBLO μ f)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℝ, ∀ᵐ y ∂μ.restrict (Metric.ball x r), m ≤ f y := by
  have hlt : ballBloOscillation μ f x r < ∞ :=
    (ballBloOscillation_le_ballBloSeminorm μ f x hr).trans_lt hf.2
  rw [ballBloOscillation_def] at hlt
  let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) - f y)
  let M : ℝ := (essSup g (μ.restrict (Metric.ball x r))).toReal
  refine ⟨(⨍ z in Metric.ball x r, f z ∂μ) - M, (ENNReal.ae_le_essSup g).mono fun y hy ↦ ?_⟩
  have hsub : (⨍ z in Metric.ball x r, f z ∂μ) - f y ≤ M := by
    rcases le_or_gt ((⨍ z in Metric.ball x r, f z ∂μ) - f y) 0 with hnp | _
    · exact hnp.trans ENNReal.toReal_nonneg
    · have hy' : ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) - f y) ≤ ENNReal.ofReal M :=
        hy.trans_eq (ENNReal.ofReal_toReal hlt.ne).symm
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hy'
  linarith

/-- Fundamental ball $\mathrm{BLO}$ inequality
`(⨍ z in Metric.ball x r, f z ∂μ) - essInf f (μ.restrict (Metric.ball x r)) ≤ ballBloNorm μ f` on
balls of positive finite measure where `f` is integrable. -/
theorem MemBallBLO.setAverage_sub_essInf_le {μ : Measure X} {f : X → ℝ} (hf : MemBallBLO μ f)
    {x : X} {r : ℝ} (hr : 0 < r) (hs₀ : 0 < μ (Metric.ball x r))
    (hs_top : μ (Metric.ball x r) < ∞) (hf_int : IntegrableOn f (Metric.ball x r) μ) :
    (⨍ z in Metric.ball x r, f z ∂μ) - essInf f (μ.restrict (Metric.ball x r)) ≤
      ballBloNorm μ f := by
  have hle : ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) -
      essInf f (μ.restrict (Metric.ball x r))) ≤ ENNReal.ofReal (ballBloNorm μ f) := by
    rw [← ballBloOscillation_eq_ofReal_setAverage_sub_essInf hs₀ hs_top hf_int
      (hf.bddBelow_ae_ball x hr), ofReal_ballBloNorm hf]
    exact ballBloOscillation_le_ballBloSeminorm μ f x hr
  exact (ENNReal.ofReal_le_ofReal_iff (ballBloNorm_nonneg μ f)).mp hle

/-- Fundamental ball $\mathrm{BLO}$ inequality on proper spaces with open-positive measures finite
on compact sets. -/
theorem MemBallBLO.setAverage_sub_essInf_le_of_proper [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : MemBallBLO μ f)
    (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍ z in Metric.ball x r, f z ∂μ) - essInf f (μ.restrict (Metric.ball x r)) ≤
      ballBloNorm μ f :=
  hf.setAverage_sub_essInf_le hr (Metric.measure_ball_pos μ x hr) measure_ball_lt_top
    ((hf.1.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall)

/-- Criterion establishing `MemBallBLO μ f` and `ballBloSeminorm μ f ≤ ENNReal.ofReal B` (`0 ≤ B`)
on a proper pseudometric space with a measure finite on compact sets. -/
theorem memBallBLO_of_forall_setAverage_sub_essInf_le [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} (hf_loc : LocallyIntegrable f μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) →
      (∃ m : ℝ, ∀ᵐ y ∂μ.restrict (Metric.ball x r), m ≤ f y) ∧
      (⨍ z in Metric.ball x r, f z ∂μ) - essInf f (μ.restrict (Metric.ball x r)) ≤ B) :
    MemBallBLO μ f ∧ ballBloSeminorm μ f ≤ ENNReal.ofReal B := by
  have hle : ballBloSeminorm μ f ≤ ENNReal.ofReal B := by
    rw [ballBloSeminorm_le_iff]
    intro x r hr
    rcases eq_or_ne (μ (Metric.ball x r)) 0 with h0 | hne
    · rw [ballBloOscillation_of_measure_zero h0]
      exact bot_le
    · obtain ⟨hm, hosc⟩ := hbdd x hr (pos_iff_ne_zero.mpr hne)
      have hf_int : IntegrableOn f (Metric.ball x r) μ :=
        (hf_loc.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
          Metric.ball_subset_closedBall
      rw [ballBloOscillation_eq_ofReal_setAverage_sub_essInf (pos_iff_ne_zero.mpr hne)
        measure_ball_lt_top hf_int hm]
      exact (ENNReal.ofReal_le_ofReal_iff hB).mpr hosc
  exact ⟨⟨hf_loc, hle.trans_lt ENNReal.ofReal_lt_top⟩, hle⟩

end BallBLODefs

/-! ### 2. BMO Embedding and `L^∞` Perturbations -/

section BMOAndLInfty

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma setLAverage_enorm_sub_setAverage_le_two_mul_ballBloOscillation
    {μ : Measure X} {f : X → ℝ} {x : X} {r : ℝ}
    (hs₀ : 0 < μ (Metric.ball x r)) (hs_top : μ (Metric.ball x r) < ∞)
    (hf : IntegrableOn f (Metric.ball x r) μ) (hosc_lt : ballBloOscillation μ f x r < ∞) :
    ⨍⁻ y in Metric.ball x r, ‖f y - ⨍ z in Metric.ball x r, f z ∂μ‖ₑ ∂μ ≤
      2 * ballBloOscillation μ f x r := by
  let s : Set X := Metric.ball x r
  have hbdd : ∃ m : ℝ, ∀ᵐ y ∂μ.restrict s, m ≤ f y := by
    rw [ballBloOscillation_def] at hosc_lt
    let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y)
    let M : ℝ := (essSup g (μ.restrict s)).toReal
    refine ⟨(⨍ z in s, f z ∂μ) - M, (ENNReal.ae_le_essSup g).mono fun y hy ↦ ?_⟩
    have hsub : (⨍ z in s, f z ∂μ) - f y ≤ M := by
      rcases le_or_gt ((⨍ z in s, f z ∂μ) - f y) 0 with hnp | _
      · exact hnp.trans ENNReal.toReal_nonneg
      · have hy' : ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y) ≤ ENNReal.ofReal M :=
          hy.trans_eq (ENNReal.ofReal_toReal hosc_lt.ne).symm
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hy'
    linarith
  let A : ℝ := ⨍ z in s, f z ∂μ
  let m₀ : ℝ := essInf f (μ.restrict s)
  have hm₀A : m₀ ≤ A := essInf_le_setAverage hs₀.ne' hs_top.ne hf hbdd
  have hdiff_int : IntegrableOn (fun y ↦ f y - A) s μ :=
    hf.sub (integrableOn_const hs_top.ne)
  have hrhs_int : IntegrableOn (fun y ↦ f y + (A - 2 * m₀)) s μ :=
    hf.add (integrableOn_const hs_top.ne)
  have hae_le : ∀ᵐ y ∂μ.restrict s, ‖f y - A‖ ≤ f y + (A - 2 * m₀) := by
    refine (ae_essInf_le_of_bddBelow hbdd).mono fun y hy ↦ ?_
    rw [Real.norm_eq_abs, show f y - A = (f y - m₀) - (A - m₀) by ring,
      show f y + (A - 2 * m₀) = (f y - m₀) + (A - m₀) by ring]
    exact (abs_sub (f y - m₀) (A - m₀)).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hm₀A)])
  have hint_le : (⨍ y in s, ‖f y - A‖ ∂μ) ≤ 2 * (A - m₀) := by
    have h1 := integral_mono_ae hdiff_int.norm hrhs_int hae_le
    have h2 : (⨍ y in s, (f y + (A - 2 * m₀)) ∂μ) = 2 * (A - m₀) := by
      rw [setAverage_eq, integral_add hf (integrableOn_const hs_top.ne), smul_add,
        ← setAverage_eq, ← setAverage_eq, setAverage_const hs₀.ne' hs_top.ne]
      dsimp [A]
      ring
    calc (⨍ y in s, ‖f y - A‖ ∂μ)
        = (μ.real s)⁻¹ * ∫ y in s, ‖f y - A‖ ∂μ := by rw [setAverage_eq, smul_eq_mul]
      _ ≤ (μ.real s)⁻¹ * ∫ y in s, (f y + (A - 2 * m₀)) ∂μ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr measureReal_nonneg)
      _ = ⨍ y in s, (f y + (A - 2 * m₀)) ∂μ := by rw [setAverage_eq, smul_eq_mul]
      _ = 2 * (A - m₀) := h2
  calc ⨍⁻ y in s, ‖f y - A‖ₑ ∂μ
      = ENNReal.ofReal (⨍ y in s, ‖f y - A‖ ∂μ) :=
        TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hdiff_int
    _ ≤ ENNReal.ofReal (2 * (A - m₀)) := ENNReal.ofReal_le_ofReal hint_le
    _ = 2 * ENNReal.ofReal (A - m₀) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ = 2 * ballBloOscillation μ f x r := by
        rw [ballBloOscillation_eq_ofReal_setAverage_sub_essInf hs₀ hs_top hf hbdd]

/-- **Sharp factor-`2` $\mathrm{BLO} \subseteq \mathrm{BMO}$ embedding**: for any locally
integrable `f : X → ℝ` on a proper pseudometric space with a measure finite on compact sets,
`TauCeti.bmoSeminorm f μ ≤ 2 * ballBloSeminorm μ f`. -/
theorem bmoSeminorm_le_two_mul_ballBloSeminorm [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} (hf : LocallyIntegrable f μ) :
    TauCeti.bmoSeminorm f μ ≤ 2 * ballBloSeminorm μ f := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · rcases eq_or_ne (μ (Metric.ball c r)) 0 with h0 | hne
    · simp [Measure.restrict_eq_zero.mpr h0]
    · rcases eq_top_or_lt_top (ballBloOscillation μ f c r) with htop | hlt
      · have htop_semi : ballBloSeminorm μ f = ∞ :=
          top_unique (htop ▸ ballBloOscillation_le_ballBloSeminorm μ f c hr)
        rw [htop_semi, ENNReal.mul_top two_ne_zero]
        exact le_top
      · have hf_int : IntegrableOn f (Metric.ball c r) μ :=
          (hf.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
            Metric.ball_subset_closedBall
        exact (setLAverage_enorm_sub_setAverage_le_two_mul_ballBloOscillation
          (pos_iff_ne_zero.mpr hne) measure_ball_lt_top hf_int hlt).trans
          (mul_le_mul_right (ballBloOscillation_le_ballBloSeminorm μ f c hr) 2)

/-- Every function in `MeasureTheory.MemBallBLO` on a proper pseudometric space with a measure
finite on compact sets belongs to `TauCeti.MemBMO`. -/
theorem MemBallBLO.memBMO [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : MemBallBLO μ f) : TauCeti.MemBMO f μ :=
  TauCeti.memBMO_iff.mpr ⟨hf.1, (bmoSeminorm_le_two_mul_ballBloSeminorm hf.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2)⟩

/-- Subtracting an essentially bounded function `g` (`MemLp g ⊤ μ`) preserves `MemBallBLO` and
increases `ballBloNorm` by at most `2 * (eLpNorm g ⊤ μ).toReal`. -/
theorem MemBallBLO.sub_of_memLp_top [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f g : X → ℝ} (hf : MemBallBLO μ f) (hg : MemLp g ⊤ μ) :
    MemBallBLO μ (f - g) ∧
      ballBloNorm μ (f - g) ≤ ballBloNorm μ f + 2 * (eLpNorm g ⊤ μ).toReal := by
  have hg_loc : LocallyIntegrable g μ := hg.locallyIntegrable le_top
  have hfg_loc : LocallyIntegrable (f - g) μ := hf.1.sub hg_loc
  let M : ℝ := (eLpNorm g ⊤ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_g : ∀ᵐ y ∂μ, ‖g y‖ ≤ M := by
    refine (ae_le_eLpNormEssSup (f := g) (μ := μ)).mono fun y hy ↦ ?_
    have hy' : ENNReal.ofReal ‖g y‖ ≤ ENNReal.ofReal M := by
      rw [ofReal_norm, ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]
      exact hy.trans eLpNormEssSup_le_eLpNorm_top
    exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hy'
  have hsemi : ballBloSeminorm μ (f - g) ≤ ballBloSeminorm μ f + ENNReal.ofReal (2 * M) := by
    rw [ballBloSeminorm_le_iff]
    intro x r hr
    rcases eq_or_ne (μ (Metric.ball x r)) 0 with h0 | hne
    · rw [ballBloOscillation_of_measure_zero h0]
      exact bot_le
    · have hs₀ : 0 < μ (Metric.ball x r) := pos_iff_ne_zero.mpr hne
      have hs_top : μ (Metric.ball x r) < ∞ := measure_ball_lt_top
      have hf_int : IntegrableOn f (Metric.ball x r) μ :=
        (hf.1.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
          Metric.ball_subset_closedBall
      have hg_int : IntegrableOn g (Metric.ball x r) μ :=
        (hg_loc.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
          Metric.ball_subset_closedBall
      have hae_gs : ∀ᵐ y ∂μ.restrict (Metric.ball x r), ‖g y‖ ≤ M := ae_restrict_of_ae hae_g
      have havg_g : ‖⨍ z in Metric.ball x r, g z ∂μ‖ ≤ M := by
        have hint_norm := integral_mono_ae hg_int.norm (integrableOn_const hs_top.ne) hae_gs
        calc ‖⨍ z in Metric.ball x r, g z ∂μ‖
            = (μ.real (Metric.ball x r))⁻¹ * ‖∫ z in Metric.ball x r, g z ∂μ‖ := by
              rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
          _ ≤ (μ.real (Metric.ball x r))⁻¹ * ∫ _z in Metric.ball x r, M ∂μ :=
              mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm g).trans hint_norm)
                (inv_nonneg.mpr measureReal_nonneg)
          _ = ⨍ _z in Metric.ball x r, M ∂μ := by rw [setAverage_eq, smul_eq_mul]
          _ = M := setAverage_const hs₀.ne' hs_top.ne M
      have havg_sub : (⨍ z in Metric.ball x r, (f - g) z ∂μ) =
          (⨍ z in Metric.ball x r, f z ∂μ) - (⨍ z in Metric.ball x r, g z ∂μ) :=
        setAverage_sub hf_int hg_int
      rw [ballBloOscillation_def]
      let m₀ : ℝ := essInf f (μ.restrict (Metric.ball x r))
      have hae_bound : ∀ᵐ y ∂μ.restrict (Metric.ball x r),
          ENNReal.ofReal ((⨍ z in Metric.ball x r, (f - g) z ∂μ) - (f - g) y) ≤
            ENNReal.ofReal (((⨍ z in Metric.ball x r, f z ∂μ) - m₀) + 2 * M) := by
        filter_upwards [ae_essInf_le_of_bddBelow (hf.bddBelow_ae_ball x hr), hae_gs] with y hym hyg
        rw [havg_sub, Pi.sub_apply, Real.norm_eq_abs] at *
        have h1 : g y ≤ M := (abs_le.mp hyg).2
        have h2 : -M ≤ ⨍ z in Metric.ball x r, g z ∂μ := (abs_le.mp havg_g).1
        exact ENNReal.ofReal_le_ofReal (by dsimp [m₀]; linarith)
      calc essSup (fun y ↦ ENNReal.ofReal ((⨍ z in Metric.ball x r, (f - g) z ∂μ) - (f - g) y))
              (μ.restrict (Metric.ball x r))
          ≤ ENNReal.ofReal (((⨍ z in Metric.ball x r, f z ∂μ) - m₀) + 2 * M) :=
            essSup_le_of_ae_le _ hae_bound
        _ = ENNReal.ofReal ((⨍ z in Metric.ball x r, f z ∂μ) - m₀) + ENNReal.ofReal (2 * M) :=
            ENNReal.ofReal_add (sub_nonneg.mpr (essInf_le_setAverage hs₀.ne' hs_top.ne hf_int
              (hf.bddBelow_ae_ball x hr))) (by positivity)
        _ = ballBloOscillation μ f x r + ENNReal.ofReal (2 * M) := by
            rw [ballBloOscillation_eq_ofReal_setAverage_sub_essInf hs₀ hs_top hf_int
              (hf.bddBelow_ae_ball x hr)]
        _ ≤ ballBloSeminorm μ f + ENNReal.ofReal (2 * M) :=
            add_le_add_left (ballBloOscillation_le_ballBloSeminorm μ f x hr) _
  have hmem : MemBallBLO μ (f - g) :=
    ⟨hfg_loc, hsemi.trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨hmem, ?_⟩
  have hnorm_le : ENNReal.ofReal (ballBloNorm μ (f - g)) ≤
      ENNReal.ofReal (ballBloNorm μ f + 2 * M) := by
    rw [ofReal_ballBloNorm hmem, ENNReal.ofReal_add (ballBloNorm_nonneg μ f) (by positivity),
      ofReal_ballBloNorm hf]
    exact hsemi
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (ballBloNorm_nonneg μ f) (by positivity))).mp
    hnorm_le

end BMOAndLInfty

/-! ### 3. Euclidean Doubling Telescoping, Lebesgue Points, and Coifman--Rochberg -/

section EuclideanCoifmanRochberg

private lemma volumeReal_ball_two_mul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}
    (_hρ : 0 < ρ) :
    volume.real (Metric.ball x (2 * ρ)) = (2 : ℝ) ^ n * volume.real (Metric.ball x ρ) := by
  have hvol : volume (Metric.ball x (2 * ρ)) =
      ENNReal.ofReal ((2 : ℝ) ^ n) * volume (Metric.ball x ρ) := by
    rw [volume.addHaar_ball_mul_of_pos x two_pos, volume.addHaar_ball_center x,
      finrank_euclideanSpace_fin, ← volume.addHaar_ball_center x]
  rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def]

private lemma setAverage_sub_essInf_ball_two_mul_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemBallBLO volume f)
    (x : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    (⨍ y in Metric.ball x ρ, f y) - essInf f (volume.restrict (Metric.ball x (2 * ρ))) ≤
      (2 : ℝ) ^ n * ballBloNorm volume f := by
  have h2ρ : 0 < 2 * ρ := by positivity
  let s₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x ρ
  let s₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x (2 * ρ)
  let m₂ : ℝ := essInf f (volume.restrict s₂)
  have hsub : s₁ ⊆ s₂ := Metric.ball_subset_ball (by linarith)
  have hs₁_pos : 0 < volume.real s₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
  have hs₂_pos : 0 < volume.real s₂ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x h2ρ).ne' measure_ball_lt_top.ne
  have hf₁ : IntegrableOn f s₁ volume :=
    (hf.1.integrableOn_isCompact (isCompact_closedBall x ρ)).mono_set Metric.ball_subset_closedBall
  have hf₂ : IntegrableOn f s₂ volume :=
    (hf.1.integrableOn_isCompact (isCompact_closedBall x (2 * ρ))).mono_set
      Metric.ball_subset_closedBall
  have hnonneg : ∀ᵐ y ∂volume.restrict s₂, 0 ≤ f y - m₂ :=
    (ae_essInf_le_of_bddBelow (hf.bddBelow_ae_ball x h2ρ)).mono fun _ hy ↦ sub_nonneg.mpr hy
  have hint_mono : ∫ y in s₁, (f y - m₂) ≤ ∫ y in s₂, (f y - m₂) :=
    setIntegral_mono_set (hf₂.sub (integrableOn_const (hs := measure_ball_lt_top.ne))) hnonneg
      (Eventually.of_forall hsub)
  have havg₁ : (⨍ y in s₁, (f y - m₂)) = (⨍ y in s₁, f y) - m₂ := by
    rw [setAverage_eq, setAverage_eq,
      integral_sub hf₁ (integrableOn_const (hs := measure_ball_lt_top.ne)),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hs₁_pos.ne']
  have havg₂ : (⨍ y in s₂, (f y - m₂)) = (⨍ y in s₂, f y) - m₂ := by
    rw [setAverage_eq, setAverage_eq,
      integral_sub hf₂ (integrableOn_const (hs := measure_ball_lt_top.ne)),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hs₂_pos.ne']
  calc (⨍ y in s₁, f y) - m₂
      = (volume.real s₁)⁻¹ * ∫ y in s₁, (f y - m₂) := by
        rw [← havg₁, setAverage_eq, smul_eq_mul]
    _ ≤ (volume.real s₁)⁻¹ * ∫ y in s₂, (f y - m₂) :=
        mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr measureReal_nonneg)
    _ = ((volume.real s₁)⁻¹ * volume.real s₂) * ((volume.real s₂)⁻¹ * ∫ y in s₂, (f y - m₂)) := by
        rw [mul_assoc, ← mul_assoc (volume.real s₂), mul_inv_cancel₀ hs₂_pos.ne', one_mul]
    _ = (2 : ℝ) ^ n * ((⨍ y in s₂, f y) - m₂) := by
        rw [← havg₂, setAverage_eq, smul_eq_mul]
        dsimp [s₁, s₂]
        rw [volumeReal_ball_two_mul x hρ]
        field_simp [hs₁_pos.ne']
    _ ≤ (2 : ℝ) ^ n * ballBloNorm volume f :=
        mul_le_mul_of_nonneg_left (hf.setAverage_sub_essInf_le_of_proper x h2ρ) (by positivity)

/-- **Dyadic concentric-ball telescoping bound**: for `f` with `MemBallBLO volume f` on
`EuclideanSpace ℝ (Fin n)`, `(⨍ y in Metric.ball x r, f y) - essInf f (volume.restrict
(Metric.ball x (2 ^ (k + 1) * r))) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ n * ballBloNorm volume f`. -/
theorem MemBallBLO.setAverage_sub_essInf_ball_two_pow_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemBallBLO volume f)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (⨍ y in Metric.ball x r, f y) -
      essInf f (volume.restrict (Metric.ball x (2 ^ (k + 1) * r))) ≤
      ((k : ℝ) + 1) * (2 : ℝ) ^ n * ballBloNorm volume f := by
  induction k with
  | zero =>
    simpa [pow_one] using setAverage_sub_essInf_ball_two_mul_le hf x hr
  | succ k ih =>
    have hρ : 0 < 2 ^ (k + 1) * r := by positivity
    have hstep := setAverage_sub_essInf_ball_two_mul_le hf x hρ
    have hpow : 2 * (2 ^ (k + 1) * r) = 2 ^ (k + 1 + 1) * r := by
      rw [pow_succ']
      ring
    rw [hpow] at hstep
    have hm : essInf f (volume.restrict (Metric.ball x (2 ^ (k + 1) * r))) ≤
        ⨍ y in Metric.ball x (2 ^ (k + 1) * r), f y :=
      essInf_le_setAverage (Metric.measure_ball_pos volume x hρ).ne' measure_ball_lt_top.ne
        ((hf.1.integrableOn_isCompact (isCompact_closedBall x (2 ^ (k + 1) * r))).mono_set
          Metric.ball_subset_closedBall)
        (hf.bddBelow_ae_ball x hρ)
    push_cast
    linarith

/-- **Dyadic outer-ball average bound**: for `f` with `MemBallBLO volume f` on
`EuclideanSpace ℝ (Fin n)`,
`(⨍ y in Metric.ball x (2 ^ (k + 1) * r), f y) - essInf f (volume.restrict (Metric.ball x r)) ≤
(1 + ((k : ℝ) + 1) * (2 : ℝ) ^ n) * ballBloNorm volume f`. -/
theorem MemBallBLO.setAverage_ball_two_pow_sub_essInf_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemBallBLO volume f)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (⨍ y in Metric.ball x (2 ^ (k + 1) * r), f y) -
      essInf f (volume.restrict (Metric.ball x r)) ≤
      (1 + ((k : ℝ) + 1) * (2 : ℝ) ^ n) * ballBloNorm volume f := by
  have hR : 0 < 2 ^ (k + 1) * r := by positivity
  have houter := hf.setAverage_sub_essInf_le_of_proper x hR
  have hsub : Metric.ball x r ⊆ Metric.ball x (2 ^ (k + 1) * r) := by
    refine Metric.ball_subset_ball ?_
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hm : essInf f (volume.restrict (Metric.ball x (2 ^ (k + 1) * r))) ≤
      essInf f (volume.restrict (Metric.ball x r)) :=
    essInf_mono_subset hsub (Metric.measure_ball_pos volume x hr).ne' (hf.bddBelow_ae_ball x hR)
  have hnonneg : 0 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ n * ballBloNorm volume f :=
    mul_nonneg (by positivity) (ballBloNorm_nonneg volume f)
  linarith

/-- **Almost-everywhere ball-average domination**: if `MemBallBLO volume f` on
`EuclideanSpace ℝ (Fin n)`, then for `volume`-almost every `x`, every open ball `Metric.ball x₀ r`
containing `x` satisfies
`(⨍ y in Metric.ball x₀ r, f y) - f x ≤ (2 : ℝ) ^ n * ballBloNorm volume f`. -/
theorem MemBallBLO.ae_setAverage_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemBallBLO volume f) :
    ∀ᵐ x ∂volume, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ},
      0 < r → x ∈ Metric.ball x₀ r →
      (⨍ y in Metric.ball x₀ r, f y) - f x ≤ (2 : ℝ) ^ n * ballBloNorm volume f := by
  filter_upwards [ae_isLebesguePoint volume hf.1, preciseRep_ae_eq volume hf.1] with
    x hleb_pt hrep_eq x₀ r hr hx
  have h2r : 0 < 2 * r := by positivity
  let s₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ r
  let s₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x (2 * r)
  let m₂ : ℝ := essInf f (volume.restrict s₂)
  have hleb : Tendsto (fun ρ : ℝ ↦ ⨍ y in Metric.ball x ρ, f y) (𝓝[>] 0) (𝓝 (f x)) := by
    have hlim := hleb_pt.tendsto_setAverage (hf.1 x)
    rwa [hrep_eq] at hlim
  have hm₂_le_fx : m₂ ≤ f x := by
    refine ge_of_tendsto hleb (Filter.Eventually.mono (Ioo_mem_nhdsGT hr) ?_)
    rintro ρ ⟨hρ_pos, hρ_lt⟩
    have hsub_ρ : Metric.ball x ρ ⊆ s₂ := Metric.ball_subset_ball (by linarith)
    exact (essInf_mono_subset hsub_ρ (Metric.measure_ball_pos volume x hρ_pos).ne'
      (hf.bddBelow_ae_ball x h2r)).trans
      (essInf_le_setAverage (Metric.measure_ball_pos volume x hρ_pos).ne' measure_ball_lt_top.ne
        ((hf.1.integrableOn_isCompact (isCompact_closedBall x ρ)).mono_set
          Metric.ball_subset_closedBall)
        (hf.bddBelow_ae_ball x hρ_pos))
  have hsub₀ : s₀ ⊆ s₂ := fun y hy ↦ by
    rw [Metric.mem_ball] at hx hy ⊢
    have := dist_triangle y x₀ x
    rw [dist_comm x₀ x] at this
    linarith
  have hs₀_pos : 0 < volume.real s₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hs₂_pos : 0 < volume.real s₂ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x h2r).ne' measure_ball_lt_top.ne
  have hf₀ : IntegrableOn f s₀ volume :=
    (hf.1.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set Metric.ball_subset_closedBall
  have hf₂ : IntegrableOn f s₂ volume :=
    (hf.1.integrableOn_isCompact (isCompact_closedBall x (2 * r))).mono_set
      Metric.ball_subset_closedBall
  have hnonneg : ∀ᵐ y ∂volume.restrict s₂, 0 ≤ f y - m₂ :=
    (ae_essInf_le_of_bddBelow (hf.bddBelow_ae_ball x h2r)).mono fun _ hy ↦ sub_nonneg.mpr hy
  have hint_mono : ∫ y in s₀, (f y - m₂) ≤ ∫ y in s₂, (f y - m₂) :=
    setIntegral_mono_set (hf₂.sub (integrableOn_const (hs := measure_ball_lt_top.ne)
      (hC := by simp))) hnonneg (Eventually.of_forall hsub₀)
  have havg₀ : (⨍ y in s₀, (f y - m₂)) = (⨍ y in s₀, f y) - m₂ := by
    rw [setAverage_eq, setAverage_eq,
      integral_sub hf₀ (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := by simp)),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hs₀_pos.ne']
  have havg₂ : (⨍ y in s₂, (f y - m₂)) = (⨍ y in s₂, f y) - m₂ := by
    rw [setAverage_eq, setAverage_eq,
      integral_sub hf₂ (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := by simp)),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hs₂_pos.ne']
  have hvol_eq : volume.real s₂ = (2 : ℝ) ^ n * volume.real s₀ := by
    have hcenter : volume.real s₀ = volume.real (Metric.ball x r) := by
      simp only [s₀, measureReal_def, volume.addHaar_ball_center x₀, volume.addHaar_ball_center x]
    rw [hcenter]
    exact volumeReal_ball_two_mul x hr
  have hosc₀ : (⨍ y in s₀, f y) - m₂ ≤ (2 : ℝ) ^ n * ballBloNorm volume f := by
    calc (⨍ y in s₀, f y) - m₂
        = (volume.real s₀)⁻¹ * ∫ y in s₀, (f y - m₂) := by
          rw [← havg₀, setAverage_eq, smul_eq_mul]
      _ ≤ (volume.real s₀)⁻¹ * ∫ y in s₂, (f y - m₂) :=
          mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr measureReal_nonneg)
      _ = ((volume.real s₀)⁻¹ * volume.real s₂) * ((volume.real s₂)⁻¹ * ∫ y in s₂, (f y - m₂)) := by
          rw [mul_assoc, ← mul_assoc (volume.real s₂), mul_inv_cancel₀ hs₂_pos.ne', one_mul]
      _ = (2 : ℝ) ^ n * ((⨍ y in s₂, f y) - m₂) := by
          rw [← havg₂, setAverage_eq, smul_eq_mul, hvol_eq]
          field_simp [hs₀_pos.ne']
      _ ≤ (2 : ℝ) ^ n * ballBloNorm volume f :=
          mul_le_mul_of_nonneg_left (hf.setAverage_sub_essInf_le_of_proper x h2r) (by positivity)
  linarith

/-- **Coifman--Rochberg theorem (forward direction)**: if `MemBallBLO volume f` on
`EuclideanSpace ℝ (Fin n)`, then there exists `ε > 0` such that `x ↦ ENNReal.ofReal (Real.exp
(ε * f x))` is a Muckenhoupt $A_1$ weight (`MeasureTheory.IsMuckenhouptOne`). -/
theorem MemBallBLO.exists_isMuckenhouptOne {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemBallBLO volume f) :
    ∃ ε : ℝ, 0 < ε ∧ IsMuckenhouptOne volume (fun x ↦ ENNReal.ofReal (Real.exp (ε * f x))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hfc : (fun x : EuclideanSpace ℝ (Fin 0) ↦ ENNReal.ofReal (Real.exp (1 * f x))) =
        fun _ ↦ ENNReal.ofReal (Real.exp (f 0)) :=
      funext fun x ↦ by rw [one_mul, Subsingleton.elim x 0]
    rw [hfc]
    exact isMuckenhouptOne_const volume
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top
  · obtain ⟨A, hA, C_JN, hJN⟩ :=
      TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le (ι := Fin n)
    let M : ℝ≥0 := (2 * ballBloSeminorm volume f).toNNReal
    have hM_coe : (M : ℝ≥0∞) = 2 * ballBloSeminorm volume f :=
      ENNReal.coe_toNNReal (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2).ne
    let ε : ℝ := A / ((M : ℝ) + 1)
    have hε : 0 < ε := div_pos hA (by positivity)
    have hεM : ε * (M : ℝ) ≤ A := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [M.coe_nonneg]
    let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (ε * f x))
    have hw_meas : AEMeasurable w volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.measurable_exp.comp_aemeasurable (hf.1.aestronglyMeasurable.aemeasurable.const_mul ε))
    have hw_pos_top : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞ :=
      .of_forall fun x ↦ ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
    let K : ℝ≥0 := (Real.exp (ε * (2 : ℝ) ^ n * ballBloNorm volume f)).toNNReal
    have hK_coe :
        (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp (ε * (2 : ℝ) ^ n * ballBloNorm volume f)) :=
      ENNReal.coe_toNNReal ENNReal.ofReal_lt_top.ne
    let C : ℝ≥0 := C_JN * K
    refine ⟨ε, hε, hw_meas, hw_pos_top, C, ?_⟩
    rw [isMuckenhouptOneWith_iff]
    filter_upwards [hf.ae_setAverage_sub_le] with x hx
    refine TauCeti.uncenteredMaximalFunction_le fun x₀ r hxr ↦ ?_
    have hr : 0 < r := by
      rw [Metric.mem_ball] at hxr
      exact dist_nonneg.trans_lt hxr
    have _hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    set s : ℝ := 2 * √(n : ℝ)
    have hs : 0 < s := by positivity
    have hR : s * r / (2 * √(Fintype.card (Fin n) : ℝ)) = r := by
      rw [Fintype.card_fin]
      dsimp [s]
      field_simp [hs.ne']
    have hjn := hJN (E := ℝ) (μ := volume) (f := f) (x₀ := x₀) (R := s * r) (M := M) (σ := ε)
      ((hf.1.integrableOn_isCompact (isCompact_closedBall x₀ (s * r))).mono_set
        Metric.ball_subset_closedBall)
      (fun y ρ _ ↦ (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume y ρ).trans
        ((bmoSeminorm_le_two_mul_ballBloSeminorm hf.1).trans_eq hM_coe.symm))
      hεM
    rw [hR] at hjn
    have _hball₀ : volume (Metric.ball x₀ r) ≠ 0 := (Metric.measure_ball_pos volume x₀ hr).ne'
    have _hball_top : volume (Metric.ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
    have hjn_avg :
        ⨍⁻ z in Metric.ball x₀ r,
          ENNReal.ofReal (Real.exp (ε * ‖f z - ⨍ y in Metric.ball x₀ r, f y‖)) ≤ C_JN := by
      rw [setLAverage_eq]
      exact ENNReal.div_le_of_le_mul' (hjn.trans_eq (mul_comm _ _))
    have hpt : ∀ z, w z ≤
        ENNReal.ofReal (Real.exp (ε * ‖f z - ⨍ y in Metric.ball x₀ r, f y‖)) *
          ((K : ℝ≥0∞) * w x) := fun z ↦ by
      rw [hK_coe]
      dsimp [w]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ε * (f z - ⨍ y in Metric.ball x₀ r, f y) ≤
          ε * |f z - ⨍ y in Metric.ball x₀ r, f y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
      have h2 : ε * ((⨍ y in Metric.ball x₀ r, f y) - f x) ≤
          ε * ((2 : ℝ) ^ n * ballBloNorm volume f) :=
        mul_le_mul_of_nonneg_left (hx x₀ hr hxr) hε.le
      rw [mul_sub] at h1 h2
      linarith
    have hmono :
        ⨍⁻ z in Metric.ball x₀ r, w z ≤
          ⨍⁻ z in Metric.ball x₀ r,
            ENNReal.ofReal (Real.exp (ε * ‖f z - ⨍ y in Metric.ball x₀ r, f y‖)) *
              ((K : ℝ≥0∞) * w x) := by
      rw [setLAverage_eq, setLAverage_eq]
      exact ENNReal.div_le_div_right (lintegral_mono hpt) _
    have hconst_out :
        ⨍⁻ z in Metric.ball x₀ r,
          ENNReal.ofReal (Real.exp (ε * ‖f z - ⨍ y in Metric.ball x₀ r, f y‖)) *
            ((K : ℝ≥0∞) * w x) =
          (⨍⁻ z in Metric.ball x₀ r,
            ENNReal.ofReal (Real.exp (ε * ‖f z - ⨍ y in Metric.ball x₀ r, f y‖))) *
            ((K : ℝ≥0∞) * w x) := by
      rw [setLAverage_eq, setLAverage_eq,
        lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_lt_top.ne),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
    calc ⨍⁻ z in Metric.ball x₀ r, w z
        ≤ (⨍⁻ z in Metric.ball x₀ r,
            ENNReal.ofReal (Real.exp (ε * ‖f z - ⨍ y in Metric.ball x₀ r, f y‖))) *
            ((K : ℝ≥0∞) * w x) := hmono.trans_eq hconst_out
      _ ≤ (C_JN : ℝ≥0∞) * ((K : ℝ≥0∞) * w x) := mul_le_mul_left hjn_avg _
      _ = (C : ℝ≥0∞) * w x := by simp only [C, ENNReal.coe_mul, mul_assoc]

/-- **Coifman--Rochberg theorem (reverse direction)**: if `0 < ε`, `LocallyIntegrable f volume`,
and `x ↦ ENNReal.ofReal (Real.exp (ε * f x))` is a Muckenhoupt $A_1$ weight on
`EuclideanSpace ℝ (Fin n)`, then `MemBallBLO volume f`. -/
theorem isMuckenhouptOne_exp_imp_memBallBLO {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hf_loc : LocallyIntegrable f volume)
    (hA1 : IsMuckenhouptOne volume (fun x ↦ ENNReal.ofReal (Real.exp (ε * f x)))) :
    MemBallBLO volume f := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (ε * f x))
  obtain ⟨hw_meas, _, C, hC⟩ := isMuckenhouptOne_iff.mp hA1
  rw [isMuckenhouptOneWith_iff] at hC
  have hC_pos : 0 < (C : ℝ) := by
    have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≠ 0 := fun h0 ↦ by
      have h1 : (volume : Measure (EuclideanSpace ℝ (Fin n))) univ = 0 :=
        congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν univ) h0
      exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
        (measure_mono_null (subset_univ _) h1)
    have hne_zero : (ae (volume : Measure (EuclideanSpace ℝ (Fin n)))).NeBot := ae_neBot.mpr hvol_ne
    obtain ⟨x₀, hx₀⟩ := hC.exists
    have hball_pos : 0 < volume (Metric.ball x₀ 1) := Metric.measure_ball_pos volume x₀ zero_lt_one
    have hlint_pos : 0 < ∫⁻ y in Metric.ball x₀ 1, w y := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      have hae0 : w =ᵐ[volume.restrict (Metric.ball x₀ 1)] 0 :=
        (lintegral_eq_zero_iff' hw_meas.restrict).mp h0
      have : (ae (volume.restrict (Metric.ball x₀ 1))).NeBot :=
        ae_neBot.mpr (restrict_ne_zero_of_measure_pos hball_pos)
      obtain ⟨y, hy⟩ := hae0.exists
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (ε * f y))).ne' hy
    have havg_pos : 0 < ⨍⁻ y in Metric.ball x₀ 1, w y := by
      rw [setLAverage_eq]
      exact ENNReal.div_pos hlint_pos.ne' measure_ball_lt_top.ne
    have hle := havg_pos.trans_le
      ((TauCeti.setLAverage_le_uncenteredMaximalFunction volume w (mem_ball_self zero_lt_one)).trans
        hx₀)
    have hC0 : C ≠ 0 := fun h0 ↦ by simp [h0] at hle
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
  let B : ℝ := max 0 (Real.log (C : ℝ) / ε)
  refine (memBallBLO_of_forall_setAverage_sub_essInf_le hf_loc (B := B) (le_max_left 0 _) ?_).1
  intro x₀ r _hr hball_pos
  have hball_top : volume (Metric.ball x₀ r) < ∞ := measure_ball_lt_top
  have hrestrict_ne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
    restrict_ne_zero_of_measure_pos hball_pos
  have hae_ball : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      ⨍⁻ y in Metric.ball x₀ r, w y ≤ (C : ℝ≥0∞) * w x := by
    filter_upwards [ae_restrict_of_ae hC, ae_restrict_mem measurableSet_ball] with x hx hx_mem
    exact (TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hx_mem).trans hx
  have havg_lt_top : ⨍⁻ y in Metric.ball x₀ r, w y < ∞ := by
    have : (ae (volume.restrict (Metric.ball x₀ r))).NeBot := ae_neBot.mpr hrestrict_ne
    obtain ⟨x₁, hx₁⟩ := hae_ball.exists
    exact hx₁.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hexp_int : IntegrableOn (fun y ↦ Real.exp (ε * f y)) (Metric.ball x₀ r) volume := by
    refine ⟨(Real.measurable_exp.comp_aemeasurable
      (hf_loc.aestronglyMeasurable.restrict.aemeasurable.const_mul ε)).aestronglyMeasurable, ?_⟩
    have hlint_lt : ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (Real.exp (ε * f y)) < ∞ := by
      have h1 : (volume (Metric.ball x₀ r))⁻¹ *
          ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (Real.exp (ε * f y)) < ∞ := by
        have h2 := havg_lt_top
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at h2
        exact h2
      by_contra htop
      push Not at htop
      rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hball_top.ne)] at h1
      exact lt_irrefl ∞ h1
    refine hlint_lt.trans_eq' (lintegral_congr fun y ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
  have hf_ball : IntegrableOn f (Metric.ball x₀ r) volume :=
    (hf_loc.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set
      Metric.ball_subset_closedBall
  have : Fact (volume (Metric.ball x₀ r) < ∞) := ⟨hball_top⟩
  have : NeZero (volume.restrict (Metric.ball x₀ r)) := ⟨hrestrict_ne⟩
  have hjensen :=
    ConvexOn.map_average_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ mem_univ _) (hf_ball.const_mul ε) hexp_int
  have havg_mul : (⨍ y in Metric.ball x₀ r, ε * f y) = ε * ⨍ y in Metric.ball x₀ r, f y := by
    rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [havg_mul] at hjensen
  have havg_eq_ofReal :
      (⨍⁻ y in Metric.ball x₀ r, w y) =
        ENNReal.ofReal (⨍ y in Metric.ball x₀ r, Real.exp (ε * f y)) := by
    have hvol_real_pos : 0 < volume.real (Metric.ball x₀ r) :=
      ENNReal.toReal_pos hball_pos.ne' hball_top.ne
    rw [setLAverage_eq, setAverage_eq, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
      ← ofReal_measureReal, ENNReal.ofReal_inv_of_pos hvol_real_pos, ENNReal.div_eq_inv_mul]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hae_osc : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
      (⨍ y in Metric.ball x₀ r, f y) - f x ≤ B := by
    filter_upwards [hae_ball] with x hx
    rw [havg_eq_ofReal] at hx
    have hcoe : (C : ℝ≥0∞) * w x = ENNReal.ofReal ((C : ℝ) * Real.exp (ε * f x)) := by
      dsimp [w]
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
    rw [hcoe] at hx
    have hreal : (⨍ y in Metric.ball x₀ r, Real.exp (ε * f y)) ≤ (C : ℝ) * Real.exp (ε * f x) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx
    have hexp_le : Real.exp (ε * ⨍ y in Metric.ball x₀ r, f y) ≤
        Real.exp (Real.log (C : ℝ) + ε * f x) := by
      rw [Real.exp_add, Real.exp_log hC_pos]
      exact hjensen.trans hreal
    have hlin : ε * ⨍ y in Metric.ball x₀ r, f y ≤ Real.log (C : ℝ) + ε * f x :=
      Real.exp_le_exp.mp hexp_le
    have hdiv : (⨍ y in Metric.ball x₀ r, f y) - f x ≤ Real.log (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    exact hdiv.trans (le_max_right 0 _)
  have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), m ≤ f x :=
    ⟨(⨍ y in Metric.ball x₀ r, f y) - B, hae_osc.mono fun _ hx ↦ by linarith⟩
  refine ⟨hbdd, ?_⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_essInf_iff_ae_le hrestrict_ne hbdd]
  exact hae_osc.mono fun _ hx ↦ by linarith

end EuclideanCoifmanRochberg

end MeasureTheory
