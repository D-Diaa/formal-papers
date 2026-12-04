module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Locally Doubling Measures, Truncated Maximal Operators, and Local Muckenhoupt Weights

This module develops locally doubling measures, truncated centered and uncentered Hardy–Littlewood
maximal operators, local Muckenhoupt $A_{1, \mathrm{loc}}(R)$ and $A_{p, \mathrm{loc}}(R)$
($1 < p < \infty$) weights, the local Fefferman–Stein weighted weak-type $(1, 1)$ maximal
inequality, and Kolmogorov's $L^q$ ($0 < q < 1$) inequality on pseudometric and measurable spaces.

## Main declarations

* `MeasureTheory.IsLocallyDoublingWith`: locally doubling measures up to radius `R` with volume
  comparison APIs (`.mono`, `.measure_closedBall_le_mul_ball`, `.measure_ball_two_mul_le`,
  `.measure_closedBall_four_mul_le_ball`, `.measure_closedBall_eight_mul_le_ball`,
  `.measure_ball_five_mul_le`).
* `MeasureTheory.truncatedMaximalFunction`, `MeasureTheory.truncatedUncenteredMaximalFunction`:
  truncated centered and uncentered Hardy–Littlewood maximal operators up to radius `R` with full
  monotonicity, sublinearity, $L^\infty$ endpoint, lower semicontinuity, rational-radius reduction,
  and measurability APIs.
* `MeasureTheory.IsLocalMuckenhouptOneWith`, `MeasureTheory.IsLocalMuckenhouptOne`,
  `MeasureTheory.localMuckenhouptConst`, `MeasureTheory.IsLocalMuckenhouptWeight`: local
  Muckenhoupt $A_{1, \mathrm{loc}}(R)$ and $A_{p, \mathrm{loc}}(R)$ weights with radius/exponent
  monotonicity, duality, $A_{1, \mathrm{loc}}(R) \subseteq A_{p, \mathrm{loc}}(R)$, ball
  positivity/finiteness, and subset concentration.
* `MeasureTheory.mul_withDensity_lt_truncatedMaximalFunction_le`: local Fefferman–Stein weighted
  weak-type $(1, 1)$ maximal inequality.
* `MeasureTheory.lintegral_rpow_le_of_weakOneOne`: Kolmogorov's $L^q$ ($0 < q < 1$) inequality.

## References

* C. Fefferman, E. M. Stein, *Some maximal inequalities*, Amer. J. Math. **93** (1971), 107–115.
* V. S. Rychkov, *Littlewood–Paley theory and function spaces with $A_p^{\mathrm{loc}}$ weights*,
  Math. Nachr. **224** (2001), 145–180.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Locally Doubling Measures -/

section LocallyDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` is *locally doubling with constant `C` up to radius `R`* if
`μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r)` for all `x : X` and `0 < r ≤ R`. -/
def IsLocallyDoublingWith (C : ℝ≥0) (R : ℝ) (μ : Measure X) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r → r ≤ R → μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r)

/-- Definitional unfolding of `MeasureTheory.IsLocallyDoublingWith`. -/
theorem isLocallyDoublingWith_def (C : ℝ≥0) (R : ℝ) (μ : Measure X) :
    IsLocallyDoublingWith C R μ =
      (∀ (x : X) {r : ℝ}, 0 < r → r ≤ R → μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r)) := rfl

/-- Equivalence characterization of `MeasureTheory.IsLocallyDoublingWith`. -/
theorem isLocallyDoublingWith_iff {C : ℝ≥0} {R : ℝ} {μ : Measure X} :
    IsLocallyDoublingWith C R μ ↔
      ∀ (x : X) {r : ℝ}, 0 < r → r ≤ R → μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r) :=
  Iff.rfl

/-- Monotonicity in `C` (`C₁ ≤ C₂`) and anti-monotonicity in `R` (`R₂ ≤ R₁`). -/
theorem IsLocallyDoublingWith.mono {C₁ C₂ : ℝ≥0} {R₁ R₂ : ℝ} {μ : Measure X}
    (h : IsLocallyDoublingWith C₁ R₁ μ) (hC : C₁ ≤ C₂) (hR : R₂ ≤ R₁) :
    IsLocallyDoublingWith C₂ R₂ μ :=
  fun x _ hr hrR ↦ (h x hr (hrR.trans hR)).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)

/-- Local closed-to-open ball bound: `μ (closedBall x r) ≤ C * μ (ball x r)` (`0 < r ≤ R`). -/
theorem IsLocallyDoublingWith.measure_closedBall_le_mul_ball {C : ℝ≥0} {R : ℝ} {μ : Measure X}
    (h : IsLocallyDoublingWith C R μ) (x : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ (closedBall x r) ≤ (C : ℝ≥0∞) * μ (ball x r) := calc
  μ (closedBall x r) = μ (closedBall x (2 * (r / 2))) := by rw [mul_div_cancel₀ r two_ne_zero]
  _ ≤ (C : ℝ≥0∞) * μ (closedBall x (r / 2)) := h x (half_pos hr) (by linarith)
  _ ≤ (C : ℝ≥0∞) * μ (ball x r) :=
    mul_le_mul_right (measure_mono (closedBall_subset_ball (half_lt_self hr))) _

/-- Local open-ball doubling: `μ (ball x (2 * r)) ≤ C ^ 2 * μ (ball x r)` (`0 < r ≤ R`). -/
theorem IsLocallyDoublingWith.measure_ball_two_mul_le {C : ℝ≥0} {R : ℝ} {μ : Measure X}
    (h : IsLocallyDoublingWith C R μ) (x : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ (ball x (2 * r)) ≤ (C : ℝ≥0∞) ^ 2 * μ (ball x r) := calc
  μ (ball x (2 * r)) ≤ μ (closedBall x (2 * r)) := measure_mono ball_subset_closedBall
  _ ≤ (C : ℝ≥0∞) * μ (closedBall x r) := h x hr hrR
  _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (ball x r)) :=
    mul_le_mul_right (h.measure_closedBall_le_mul_ball x hr hrR) _
  _ = (C : ℝ≥0∞) ^ 2 * μ (ball x r) := by rw [sq, mul_assoc]

/-- Local fourfold closed-to-open bound: `μ (closedBall x (4 * r)) ≤ C ^ 3 * μ (ball x r)`. -/
theorem IsLocallyDoublingWith.measure_closedBall_four_mul_le_ball {C : ℝ≥0} {R : ℝ} {μ : Measure X}
    (h : IsLocallyDoublingWith C R μ) (x : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) :
    μ (closedBall x (4 * r)) ≤ (C : ℝ≥0∞) ^ 3 * μ (ball x r) := calc
  μ (closedBall x (4 * r)) = μ (closedBall x (2 * (2 * r))) := by ring_nf
  _ ≤ (C : ℝ≥0∞) * μ (closedBall x (2 * r)) := h x (by positivity) (by linarith)
  _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (closedBall x r)) := mul_le_mul_right (h x hr (by linarith)) _
  _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (ball x r))) :=
    mul_le_mul_right (mul_le_mul_right (h.measure_closedBall_le_mul_ball x hr (by linarith)) _) _
  _ = (C : ℝ≥0∞) ^ 3 * μ (ball x r) := by ring

/-- Local eightfold closed-to-open bound: `μ (closedBall x (8 * r)) ≤ C ^ 4 * μ (ball x r)`. -/
theorem IsLocallyDoublingWith.measure_closedBall_eight_mul_le_ball {C : ℝ≥0} {R : ℝ}
    {μ : Measure X} (h : IsLocallyDoublingWith C R μ) (x : X) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R / 4) :
    μ (closedBall x (8 * r)) ≤ (C : ℝ≥0∞) ^ 4 * μ (ball x r) := calc
  μ (closedBall x (8 * r)) = μ (closedBall x (2 * (4 * r))) := by ring_nf
  _ ≤ (C : ℝ≥0∞) * μ (closedBall x (4 * r)) := h x (by positivity) (by linarith)
  _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ 3 * μ (ball x r)) :=
    mul_le_mul_right (h.measure_closedBall_four_mul_le_ball x hr (by linarith)) _
  _ = (C : ℝ≥0∞) ^ 4 * μ (ball x r) := by ring

/-- Local fivefold open-ball bound: `μ (ball x (5 * r)) ≤ C ^ 4 * μ (ball x r)` (`0 < r ≤ R / 4`).
-/
theorem IsLocallyDoublingWith.measure_ball_five_mul_le {C : ℝ≥0} {R : ℝ} {μ : Measure X}
    (h : IsLocallyDoublingWith C R μ) (x : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 4) :
    μ (ball x (5 * r)) ≤ (C : ℝ≥0∞) ^ 4 * μ (ball x r) :=
  (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))).trans
    (h.measure_closedBall_eight_mul_le_ball x hr hrR)

end LocallyDoubling

/-! ### 2. Truncated Centered and Uncentered Maximal Operators -/

section TruncatedMaximal

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']

/-- The *truncated centered Hardy–Littlewood maximal function* up to radius `R`: the supremum over
radii `0 < r ≤ R` of the average of `‖f‖ₑ` over `ball x r`. -/
noncomputable def truncatedMaximalFunction (R : ℝ) (μ : Measure X) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : r ≤ R), ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ

/-- Definitional unfolding of `MeasureTheory.truncatedMaximalFunction`. -/
theorem truncatedMaximalFunction_def (R : ℝ) (μ : Measure X) (f : X → F) (x : X) :
    truncatedMaximalFunction R μ f x =
      ⨆ (r : ℝ) (_ : 0 < r) (_ : r ≤ R), ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := rfl

/-- The *truncated uncentered Hardy–Littlewood maximal function* up to radius `R`: the supremum over
all open balls `ball z r` of radius `0 < r ≤ R` containing `x` of the average of `‖f‖ₑ`. -/
noncomputable def truncatedUncenteredMaximalFunction (R : ℝ) (μ : Measure X) (f : X → F)
    (x : X) : ℝ≥0∞ :=
  ⨆ (z : X) (r : ℝ) (_ : 0 < r) (_ : r ≤ R) (_ : x ∈ ball z r), ⨍⁻ y in ball z r, ‖f y‖ₑ ∂μ

/-- Definitional unfolding of `MeasureTheory.truncatedUncenteredMaximalFunction`. -/
theorem truncatedUncenteredMaximalFunction_def (R : ℝ) (μ : Measure X) (f : X → F) (x : X) :
    truncatedUncenteredMaximalFunction R μ f x =
      ⨆ (z : X) (r : ℝ) (_ : 0 < r) (_ : r ≤ R) (_ : x ∈ ball z r),
        ⨍⁻ y in ball z r, ‖f y‖ₑ ∂μ := rfl

variable {R : ℝ} {μ : Measure X} {f : X → F} {g : X → F'} {x z : X} {r : ℝ} {a t : ℝ≥0∞}

/-- Every centered ball average with `0 < r ≤ R` is at most `truncatedMaximalFunction R μ f x`. -/
theorem setLAverage_le_truncatedMaximalFunction (R : ℝ) (μ : Measure X) (f : X → F) (x : X)
    (hr : 0 < r) (hrR : r ≤ R) :
    ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ truncatedMaximalFunction R μ f x :=
  le_iSup₂_of_le r hr (le_iSup (fun _ : r ≤ R ↦ ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ) hrR)

/-- Elimination rule for `truncatedMaximalFunction`. -/
theorem truncatedMaximalFunction_le
    (h : ∀ r, 0 < r → r ≤ R → ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ a) :
    truncatedMaximalFunction R μ f x ≤ a := iSup₂_le fun r hr ↦ iSup_le (h r hr)

/-- Strict lower-bound characterization of `truncatedMaximalFunction`. -/
theorem lt_truncatedMaximalFunction_iff :
    t < truncatedMaximalFunction R μ f x ↔
      ∃ r, 0 < r ∧ r ≤ R ∧ t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
  simp only [truncatedMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- Every ball average over `ball z r` (`r ≤ R`, `x ∈ ball z r`) is bounded by
`truncatedUncenteredMaximalFunction R μ f x`. -/
theorem setLAverage_le_truncatedUncenteredMaximalFunction (R : ℝ) (μ : Measure X) (f : X → F)
    (hrR : r ≤ R) (hx : x ∈ ball z r) :
    ⨍⁻ y in ball z r, ‖f y‖ₑ ∂μ ≤ truncatedUncenteredMaximalFunction R μ f x :=
  le_iSup₂_of_le z r <| le_iSup₂_of_le (pos_of_mem_ball hx) hrR <|
    le_iSup (fun _ : x ∈ ball z r ↦ ⨍⁻ y in ball z r, ‖f y‖ₑ ∂μ) hx

/-- Elimination rule for `truncatedUncenteredMaximalFunction`. -/
theorem truncatedUncenteredMaximalFunction_le
    (h : ∀ z r, 0 < r → r ≤ R → x ∈ ball z r → ⨍⁻ y in ball z r, ‖f y‖ₑ ∂μ ≤ a) :
    truncatedUncenteredMaximalFunction R μ f x ≤ a :=
  iSup₂_le fun z r ↦ iSup₂_le fun hr hrR ↦ iSup_le (h z r hr hrR)

/-- Strict lower-bound characterization of `truncatedUncenteredMaximalFunction`. -/
theorem lt_truncatedUncenteredMaximalFunction_iff :
    t < truncatedUncenteredMaximalFunction R μ f x ↔
      ∃ z r, 0 < r ∧ r ≤ R ∧ x ∈ ball z r ∧ t < ⨍⁻ y in ball z r, ‖f y‖ₑ ∂μ := by
  simp only [truncatedUncenteredMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- Pointwise comparison with the global centered maximal function. -/
theorem truncatedMaximalFunction_le_maximalFunction (R : ℝ) (μ : Measure X) (f : X → F) (x : X) :
    truncatedMaximalFunction R μ f x ≤ TauCeti.maximalFunction μ f x :=
  truncatedMaximalFunction_le fun _ hr _ ↦ TauCeti.setLAverage_le_maximalFunction μ f x hr

/-- Pointwise comparison with the global uncentered maximal function. -/
theorem truncatedUncenteredMaximalFunction_le_uncenteredMaximalFunction (R : ℝ) (μ : Measure X)
    (f : X → F) (x : X) :
    truncatedUncenteredMaximalFunction R μ f x ≤ TauCeti.uncenteredMaximalFunction μ f x :=
  truncatedUncenteredMaximalFunction_le fun _ _ _ _ hx ↦
    TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hx

/-- Pointwise domination of the truncated centered maximal operator by the uncentered one. -/
theorem truncatedMaximalFunction_le_truncatedUncenteredMaximalFunction (R : ℝ) (μ : Measure X)
    (f : X → F) (x : X) :
    truncatedMaximalFunction R μ f x ≤ truncatedUncenteredMaximalFunction R μ f x :=
  truncatedMaximalFunction_le fun _ hr hrR ↦
    setLAverage_le_truncatedUncenteredMaximalFunction R μ f hrR (mem_ball_self hr)

/-- Radius monotonicity of `truncatedMaximalFunction` (`R₁ ≤ R₂`). -/
theorem truncatedMaximalFunction_mono_radius {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (μ : Measure X)
    (f : X → F) (x : X) :
    truncatedMaximalFunction R₁ μ f x ≤ truncatedMaximalFunction R₂ μ f x :=
  truncatedMaximalFunction_le fun _ hr hrR ↦
    setLAverage_le_truncatedMaximalFunction R₂ μ f x hr (hrR.trans hR)

/-- Radius monotonicity of `truncatedUncenteredMaximalFunction` (`R₁ ≤ R₂`). -/
theorem truncatedUncenteredMaximalFunction_mono_radius {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (μ : Measure X)
    (f : X → F) (x : X) :
    truncatedUncenteredMaximalFunction R₁ μ f x ≤ truncatedUncenteredMaximalFunction R₂ μ f x :=
  truncatedUncenteredMaximalFunction_le fun _ _ _ hrR hx ↦
    setLAverage_le_truncatedUncenteredMaximalFunction R₂ μ f (hrR.trans hR) hx

/-- Almost-everywhere monotonicity of `truncatedMaximalFunction`. -/
theorem truncatedMaximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    truncatedMaximalFunction R μ f x ≤ truncatedMaximalFunction R μ g x :=
  truncatedMaximalFunction_le fun _ hr hrR ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_le_truncatedMaximalFunction R μ g x hr hrR)

/-- Almost-everywhere monotonicity of `truncatedUncenteredMaximalFunction`. -/
theorem truncatedUncenteredMaximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    truncatedUncenteredMaximalFunction R μ f x ≤ truncatedUncenteredMaximalFunction R μ g x :=
  truncatedUncenteredMaximalFunction_le fun _ _ _ hrR hx ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_le_truncatedUncenteredMaximalFunction R μ g hrR hx)

/-- Almost-everywhere congruence of `truncatedMaximalFunction`. -/
theorem truncatedMaximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    truncatedMaximalFunction R μ f x = truncatedMaximalFunction R μ g x :=
  le_antisymm (truncatedMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.le))
    (truncatedMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- Almost-everywhere congruence of `truncatedUncenteredMaximalFunction`. -/
theorem truncatedUncenteredMaximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    truncatedUncenteredMaximalFunction R μ f x = truncatedUncenteredMaximalFunction R μ g x :=
  le_antisymm (truncatedUncenteredMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.le))
    (truncatedUncenteredMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- Replacing `f` by its extended norm leaves `truncatedMaximalFunction` unchanged. -/
@[simp]
theorem truncatedMaximalFunction_enorm (R : ℝ) (μ : Measure X) (f : X → F) :
    truncatedMaximalFunction R μ (fun y ↦ ‖f y‖ₑ) = truncatedMaximalFunction R μ f :=
  funext fun _ ↦ truncatedMaximalFunction_congr_ae (.of_forall fun _ ↦ by simp)

/-- Replacing `f` by its extended norm leaves `truncatedUncenteredMaximalFunction` unchanged. -/
@[simp]
theorem truncatedUncenteredMaximalFunction_enorm (R : ℝ) (μ : Measure X) (f : X → F) :
    truncatedUncenteredMaximalFunction R μ (fun y ↦ ‖f y‖ₑ) =
      truncatedUncenteredMaximalFunction R μ f :=
  funext fun _ ↦ truncatedUncenteredMaximalFunction_congr_ae (.of_forall fun _ ↦ by simp)

/-- Positive homogeneity of `truncatedMaximalFunction`. -/
@[simp]
theorem truncatedMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (R : ℝ) (μ : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    truncatedMaximalFunction R μ (c • f) x = ‖c‖ₑ * truncatedMaximalFunction R μ f x := by
  rw [truncatedMaximalFunction_def, truncatedMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

/-- Positive homogeneity of `truncatedUncenteredMaximalFunction`. -/
@[simp]
theorem truncatedUncenteredMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (R : ℝ) (μ : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    truncatedUncenteredMaximalFunction R μ (c • f) x =
      ‖c‖ₑ * truncatedUncenteredMaximalFunction R μ f x := by
  rw [truncatedUncenteredMaximalFunction_def, truncatedUncenteredMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ by rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

/-- Pointwise $L^\infty$ endpoint bound for `truncatedMaximalFunction`. -/
theorem truncatedMaximalFunction_le_eLpNormEssSup (R : ℝ) (μ : Measure X) (f : X → F) (x : X) :
    truncatedMaximalFunction R μ f x ≤ eLpNormEssSup f μ :=
  (truncatedMaximalFunction_le_maximalFunction R μ f x).trans
    (TauCeti.maximalFunction_le_eLpNormEssSup μ f x)

/-- Pointwise $L^\infty$ endpoint bound for `truncatedUncenteredMaximalFunction`. -/
theorem truncatedUncenteredMaximalFunction_le_eLpNormEssSup (R : ℝ) (μ : Measure X) (f : X → F)
    (x : X) : truncatedUncenteredMaximalFunction R μ f x ≤ eLpNormEssSup f μ := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact truncatedUncenteredMaximalFunction_le fun _ _ _ _ _ ↦ setLAverage_le_essSup _ _

section AddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {f₁ f₂ : X → G}

omit [PseudoMetricSpace X] in
private lemma setLAverage_enorm_add_le (s : Set X) (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) :
    ⨍⁻ y in s, ‖(f₁ + f₂) y‖ₑ ∂μ ≤ (⨍⁻ y in s, ‖f₁ y‖ₑ ∂μ) + ⨍⁻ y in s, ‖f₂ y‖ₑ ∂μ :=
  (setLAverage_mono_ae _ (.of_forall fun y ↦ eNorm_add_le (f₁ y) (f₂ y))).trans_eq <| by
    rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf₁.restrict,
      ENNReal.add_div]

/-- The truncated centered maximal function of `0` vanishes everywhere. -/
@[simp]
theorem truncatedMaximalFunction_zero (R : ℝ) (μ : Measure X) (x : X) :
    truncatedMaximalFunction R μ (0 : X → G) x = 0 :=
  le_antisymm (truncatedMaximalFunction_le fun _ _ _ ↦ by simp) zero_le

/-- The truncated uncentered maximal function of `0` vanishes everywhere. -/
@[simp]
theorem truncatedUncenteredMaximalFunction_zero (R : ℝ) (μ : Measure X) (x : X) :
    truncatedUncenteredMaximalFunction R μ (0 : X → G) x = 0 :=
  le_antisymm (truncatedUncenteredMaximalFunction_le fun _ _ _ _ _ ↦ by simp) zero_le

/-- Subadditivity of `truncatedMaximalFunction`. -/
theorem truncatedMaximalFunction_add_le (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (x : X) :
    truncatedMaximalFunction R μ (f₁ + f₂) x ≤
      truncatedMaximalFunction R μ f₁ x + truncatedMaximalFunction R μ f₂ x :=
  truncatedMaximalFunction_le fun r hr hrR ↦ (setLAverage_enorm_add_le (ball x r) hf₁).trans <|
    add_le_add (setLAverage_le_truncatedMaximalFunction R μ f₁ x hr hrR)
      (setLAverage_le_truncatedMaximalFunction R μ f₂ x hr hrR)

/-- Subadditivity of `truncatedUncenteredMaximalFunction`. -/
theorem truncatedUncenteredMaximalFunction_add_le (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (x : X) :
    truncatedUncenteredMaximalFunction R μ (f₁ + f₂) x ≤
      truncatedUncenteredMaximalFunction R μ f₁ x + truncatedUncenteredMaximalFunction R μ f₂ x :=
  truncatedUncenteredMaximalFunction_le fun z r _ hrR hx ↦
    (setLAverage_enorm_add_le (ball z r) hf₁).trans <|
      add_le_add (setLAverage_le_truncatedUncenteredMaximalFunction R μ f₁ hrR hx)
        (setLAverage_le_truncatedUncenteredMaximalFunction R μ f₂ hrR hx)

end AddMonoid

/-- Superlevel sets of `truncatedUncenteredMaximalFunction` are open (lower semicontinuity). -/
theorem lowerSemicontinuous_truncatedUncenteredMaximalFunction (R : ℝ) (μ : Measure X) (f : X → F) :
    LowerSemicontinuous (truncatedUncenteredMaximalFunction R μ f) := fun _ _ ht ↦ by
  obtain ⟨_, _, _, hrR, hx, hlt⟩ := lt_truncatedUncenteredMaximalFunction_iff.mp ht
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hlt.trans_le (setLAverage_le_truncatedUncenteredMaximalFunction R μ f hrR hy)

/-- Measurability of `truncatedUncenteredMaximalFunction` on any opens-measurable space. -/
@[fun_prop]
theorem measurable_truncatedUncenteredMaximalFunction [OpensMeasurableSpace X] (R : ℝ)
    (μ : Measure X) (f : X → F) : Measurable (truncatedUncenteredMaximalFunction R μ f) :=
  (lowerSemicontinuous_truncatedUncenteredMaximalFunction R μ f).measurable

/-- Rational-radius reduction of `truncatedMaximalFunction`: the supremum over `0 < r ≤ R`
equals the supremum over positive rationals `q : ℚ` with `(q : ℝ) ≤ R`. -/
theorem truncatedMaximalFunction_eq_iSup_rat (R : ℝ) (μ : Measure X) (f : X → F) (x : X) :
    truncatedMaximalFunction R μ f x =
      ⨆ (q : ℚ) (_ : 0 < q) (_ : (q : ℝ) ≤ R), ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ := by
  let S : ℝ≥0∞ := ⨆ (q : ℚ) (_ : 0 < q) (_ : (q : ℝ) ≤ R), ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_)
    (iSup₂_le fun q hq ↦ iSup_le fun hqR ↦
      setLAverage_le_truncatedMaximalFunction R μ f x (Rat.cast_pos.mpr hq) hqR)
  obtain ⟨r, hr, hrR, hSr⟩ := lt_truncatedMaximalFunction_iff.mp hlt
  rw [setLAverage_eq] at hSr
  have hμr_top : μ (ball x r) ≠ ∞ := fun htop ↦ by simp [htop] at hSr
  have hmul : S * μ (ball x r) < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := ENNReal.mul_lt_of_lt_div hSr
  let I := {q : ℚ // 0 < q ∧ (q : ℝ) < r}
  have hball : ball x r = ⋃ q : I, ball x (q.1 : ℝ) := by
    ext y; simp only [mem_ball, mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨q, hq⟩ ↦ hq.trans q.2.2⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hr hy)
    exact ⟨⟨q, Rat.cast_pos.mp ((le_max_left 0 _).trans_lt hq_lo), hq_hi⟩,
      (le_max_right 0 _).trans_lt hq_lo⟩
  have hdir : Directed (· ⊆ ·) (fun q : I ↦ ball x (q.1 : ℝ)) := fun q₁ q₂ ↦
    ⟨⟨max q₁.1 q₂.1, lt_max_of_lt_left q₁.2.1, by rw [Rat.cast_max]; exact max_lt q₁.2.2 q₂.2.2⟩,
      ball_subset_ball (by exact_mod_cast le_max_left q₁.1 q₂.1),
      ball_subset_ball (by exact_mod_cast le_max_right q₁.1 q₂.1)⟩
  obtain ⟨q, hq_int⟩ := lt_iSup_iff.mp
    (hmul.trans_eq (by rw [hball, setLIntegral_iUnion_of_directed _ hdir]))
  have hsub_q : ball x (q.1 : ℝ) ⊆ ball x r := ball_subset_ball q.2.2.le
  have hμq_top : μ (ball x (q.1 : ℝ)) ≠ ∞ := ne_top_of_le_ne_top hμr_top (measure_mono hsub_q)
  have hmul_q : S * μ (ball x (q.1 : ℝ)) < ∫⁻ y in ball x (q.1 : ℝ), ‖f y‖ₑ ∂μ :=
    (mul_le_mul_right (measure_mono hsub_q) S).trans_lt hq_int
  have hμq_zero : μ (ball x (q.1 : ℝ)) ≠ 0 := fun hzero ↦ by
    rw [setLIntegral_measure_zero _ _ hzero] at hmul_q; exact not_lt_zero hmul_q
  have hlt_avg : S < ⨍⁻ y in ball x (q.1 : ℝ), ‖f y‖ₑ ∂μ := by
    rw [setLAverage_eq]
    exact (ENNReal.lt_div_iff_mul_lt (.inl hμq_zero) (.inl hμq_top)).mpr hmul_q
  exact hlt_avg.not_ge (le_iSup₂_of_le q.1 q.2.1
    (le_iSup (fun _ : (q.1 : ℝ) ≤ R ↦ ⨍⁻ y in ball x (q.1 : ℝ), ‖f y‖ₑ ∂μ) (q.2.2.le.trans hrR)))

/-- Measurability of `truncatedMaximalFunction` on a second-countable opens-measurable space with
an $s$-finite measure `μ`, whenever `y ↦ ‖f y‖ₑ` is `μ`-almost everywhere measurable. -/
@[fun_prop]
theorem measurable_truncatedMaximalFunction_of_sFinite [SecondCountableTopology X]
    [OpensMeasurableSpace X] [SFinite μ] (R : ℝ) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) : Measurable (truncatedMaximalFunction R μ f) := by
  rw [show truncatedMaximalFunction R μ f = fun x ↦
      ⨆ (q : ℚ) (_ : 0 < q) (_ : (q : ℝ) ≤ R), ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ from
    funext fun x ↦ truncatedMaximalFunction_eq_iSup_rat R μ f x]
  refine Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun _ ↦ ?_
  rw [show (fun x ↦ ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ) =
      fun x ↦ (∫⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ) / (∫⁻ _ in ball x (q : ℝ), (1 : ℝ≥0∞) ∂μ) by
    ext x; simp [setLAverage_eq]]
  have hball : MeasurableSet {p : X × X | dist p.2 p.1 < (q : ℝ)} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact (TauCeti.measurable_setLIntegral_of_measurableSet hball hf).div
    (TauCeti.measurable_setLIntegral_of_measurableSet hball aemeasurable_const)

end TruncatedMaximal

/-! ### 3. Local Muckenhoupt $A_{1, \mathrm{loc}}(R)$ and $A_{p, \mathrm{loc}}(R)$ Weights -/

section LocalMuckenhouptHelpers

private lemma ae_pos_lt_top_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂μ, 0 < w x ^ (-s) ∧ w x ^ (-s) < ∞ :=
  hw.mono fun _ ⟨hx0, hxtop⟩ ↦ by
    rw [ENNReal.rpow_neg]
    exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs hxtop.ne),
      ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0 hxtop.ne)⟩

private lemma mul_rpow_sub_one_eq_rpow {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

private lemma withDensity_ball_pos_aux {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y) {x : X} {r : ℝ} (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity w) (ball x r) := by
  rw [withDensity_apply _ measurableSet_ball,
    lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
    lintegral_pos_iff_support hw_meas.measurable_mk]
  have hae : ∀ᵐ y ∂μ.restrict (ball x r), y ∈ Function.support (hw_meas.mk w) := by
    filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_of_ae hw_meas.ae_eq_mk] with y hy hmk
    exact Function.mem_support.mpr (hmk ▸ hy.ne')
  by_contra hle; apply hB₀.ne'
  rw [← Measure.restrict_apply_univ, ← union_compl_self (Function.support (hw_meas.mk w))]
  exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)

end LocalMuckenhouptHelpers

section LocalMuckenhouptDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A weight `w : X → ℝ≥0∞` satisfies $A_{1, \mathrm{loc}}(R)$ with constant `C : ℝ≥0` if
`truncatedUncenteredMaximalFunction R μ w x ≤ C * w x` for `μ`-almost every `x`. -/
def IsLocalMuckenhouptOneWith (R : ℝ) (C : ℝ≥0) (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  ∀ᵐ x ∂μ, truncatedUncenteredMaximalFunction R μ w x ≤ (C : ℝ≥0∞) * w x

/-- Definitional unfolding of `MeasureTheory.IsLocalMuckenhouptOneWith`. -/
theorem isLocalMuckenhouptOneWith_def (R : ℝ) (C : ℝ≥0) (μ : Measure X) (w : X → ℝ≥0∞) :
    IsLocalMuckenhouptOneWith R C μ w =
      (∀ᵐ x ∂μ, truncatedUncenteredMaximalFunction R μ w x ≤ (C : ℝ≥0∞) * w x) := rfl

/-- Equivalence characterization of `MeasureTheory.IsLocalMuckenhouptOneWith`. -/
theorem isLocalMuckenhouptOneWith_iff {R : ℝ} {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞} :
    IsLocalMuckenhouptOneWith R C μ w ↔
      ∀ᵐ x ∂μ, truncatedUncenteredMaximalFunction R μ w x ≤ (C : ℝ≥0∞) * w x := Iff.rfl

/-- Monotonicity of `IsLocalMuckenhouptOneWith` in `C` (`C₁ ≤ C₂`) and anti-monotonicity in `R`. -/
theorem IsLocalMuckenhouptOneWith.mono {R₁ R₂ : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsLocalMuckenhouptOneWith R₁ C₁ μ w) (hR : R₂ ≤ R₁) (hC : C₁ ≤ C₂) :
    IsLocalMuckenhouptOneWith R₂ C₂ μ w :=
  Eventually.mono h fun x hx ↦ (truncatedUncenteredMaximalFunction_mono_radius hR μ w x).trans
    (hx.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) (w x)))

/-- A weight `w : X → ℝ≥0∞` belongs to $A_{1, \mathrm{loc}}(R)$ if it is `μ`-a.e. measurable,
satisfies `0 < w x < ∞` `μ`-a.e., and obeys `IsLocalMuckenhouptOneWith R C μ w` for some `C`. -/
def IsLocalMuckenhouptOne (R : ℝ) (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ ∃ C : ℝ≥0, IsLocalMuckenhouptOneWith R C μ w

/-- Definitional unfolding of `MeasureTheory.IsLocalMuckenhouptOne`. -/
theorem isLocalMuckenhouptOne_def (R : ℝ) (μ : Measure X) (w : X → ℝ≥0∞) :
    IsLocalMuckenhouptOne R μ w = (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsLocalMuckenhouptOneWith R C μ w) := rfl

/-- Equivalence characterization of `MeasureTheory.IsLocalMuckenhouptOne`. -/
theorem isLocalMuckenhouptOne_iff {R : ℝ} {μ : Measure X} {w : X → ℝ≥0∞} :
    IsLocalMuckenhouptOne R μ w ↔ AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsLocalMuckenhouptOneWith R C μ w := Iff.rfl

/-- Anti-monotonicity of `IsLocalMuckenhouptOne` in the radius threshold (`R₂ ≤ R₁`). -/
theorem IsLocalMuckenhouptOne.mono_radius {R₁ R₂ : ℝ} {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsLocalMuckenhouptOne R₁ μ w) (hR : R₂ ≤ R₁) : IsLocalMuckenhouptOne R₂ μ w :=
  ⟨h.1, h.2.1, let ⟨C, hC⟩ := h.2.2; ⟨C, hC.mono hR le_rfl⟩⟩

/-- The local Muckenhoupt $A_{p, \mathrm{loc}}(R)$ characteristic over open balls `0 < r ≤ R`. -/
noncomputable def localMuckenhouptConst (R : ℝ) (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : r ≤ R),
    (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)

/-- Definitional unfolding of `MeasureTheory.localMuckenhouptConst`. -/
theorem localMuckenhouptConst_def (R : ℝ) (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    localMuckenhouptConst R μ p w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : r ≤ R),
        (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := rfl

/-- Every open ball `ball x r` (`0 < r ≤ R`) has $A_p$ product bounded by
`localMuckenhouptConst R μ p w`. -/
theorem mul_rpow_setLAverage_le_localMuckenhouptConst (R : ℝ) (μ : Measure X) (p : ℝ)
    (w : X → ℝ≥0∞) (x : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      localMuckenhouptConst R μ p w :=
  le_iSup₂_of_le x r <| le_iSup₂_of_le hr hrR le_rfl

/-- Universal ball-product bound characterization of `MeasureTheory.localMuckenhouptConst`. -/
theorem localMuckenhouptConst_le_iff {R : ℝ} {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} {K : ℝ≥0∞} :
    localMuckenhouptConst R μ p w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r → r ≤ R →
      (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤ K :=
  ⟨fun h x _ hr hrR ↦ (mul_rpow_setLAverage_le_localMuckenhouptConst R μ p w x hr hrR).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup₂_le fun hr hrR ↦ h x hr hrR⟩

/-- Radius monotonicity of `localMuckenhouptConst` (`R₁ ≤ R₂`). -/
theorem localMuckenhouptConst_mono_radius {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (μ : Measure X) (p : ℝ)
    (w : X → ℝ≥0∞) : localMuckenhouptConst R₁ μ p w ≤ localMuckenhouptConst R₂ μ p w :=
  localMuckenhouptConst_le_iff.mpr fun x _ hr hrR ↦
    mul_rpow_setLAverage_le_localMuckenhouptConst R₂ μ p w x hr (hrR.trans hR)

/-- Almost-everywhere congruence of `localMuckenhouptConst`. -/
theorem localMuckenhouptConst_congr_ae {R : ℝ} {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : w₁ =ᵐ[μ] w₂) : localMuckenhouptConst R μ p w₁ = localMuckenhouptConst R μ p w₂ := by
  rw [localMuckenhouptConst_def, localMuckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
  have hrp : (fun y ↦ w₁ y ^ (-(1 / (p - 1)))) =ᵐ[μ.restrict (ball x r)]
      (fun y ↦ w₂ y ^ (-(1 / (p - 1)))) := hr.mono fun y hy ↦ by dsimp; rw [hy]
  rw [laverage_congr hr, laverage_congr hrp]

/-- A weight `w : X → ℝ≥0∞` belongs to $A_{p, \mathrm{loc}}(R)$ if it is `μ`-a.e. measurable,
satisfies `0 < w x < ∞` `μ`-a.e., and has `localMuckenhouptConst R μ p w < ∞`. -/
def IsLocalMuckenhouptWeight (R : ℝ) (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ localMuckenhouptConst R μ p w < ∞

/-- Definitional unfolding of `MeasureTheory.IsLocalMuckenhouptWeight`. -/
theorem isLocalMuckenhouptWeight_def (R : ℝ) (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    IsLocalMuckenhouptWeight R μ p w =
      (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ localMuckenhouptConst R μ p w < ∞) := rfl

/-- Equivalence characterization of `MeasureTheory.IsLocalMuckenhouptWeight`. -/
theorem isLocalMuckenhouptWeight_iff {R : ℝ} {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} :
    IsLocalMuckenhouptWeight R μ p w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ localMuckenhouptConst R μ p w < ∞ := Iff.rfl

/-- Anti-monotonicity of `IsLocalMuckenhouptWeight` in the radius threshold (`R₂ ≤ R₁`). -/
theorem IsLocalMuckenhouptWeight.mono_radius {R₁ R₂ : ℝ} {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsLocalMuckenhouptWeight R₁ μ p w) (hR : R₂ ≤ R₁) : IsLocalMuckenhouptWeight R₂ μ p w :=
  ⟨hw.1, hw.2.1, (localMuckenhouptConst_mono_radius hR μ p w).trans_lt hw.2.2⟩

/-- Almost-everywhere congruence of `IsLocalMuckenhouptWeight`. -/
theorem IsLocalMuckenhouptWeight.congr_ae {R : ℝ} {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : IsLocalMuckenhouptWeight R μ p w₁) (heq : w₁ =ᵐ[μ] w₂) :
    IsLocalMuckenhouptWeight R μ p w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    localMuckenhouptConst_congr_ae heq ▸ h.2.2⟩

/-- Conjugate-exponent duality of `localMuckenhouptConst` (`hpq : p.HolderConjugate q`). -/
theorem localMuckenhouptConst_dual_eq {R : ℝ} {μ : Measure X} {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    localMuckenhouptConst R μ q (fun x ↦ w x ^ (-(1 / (p - 1)))) =
      localMuckenhouptConst R μ p w ^ (q - 1) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hmul1 : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  have hdual_inv : (fun y ↦ (w y ^ (-(1 / (p - 1)))) ^ (-(1 / (q - 1)))) =ᵐ[μ] w :=
    hw.mono fun y _ ↦ by
      dsimp; rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * -(1 / (q - 1)) = 1 by
        rw [neg_mul_neg, one_div_mul_one_div, hmul1, div_one], ENNReal.rpow_one]
  rw [localMuckenhouptConst_def, localMuckenhouptConst_def, ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]; refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]; refine iSup_congr fun _ ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq1]; refine iSup_congr fun _ ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae hdual_inv), ENNReal.mul_rpow_of_nonneg _ _ hq1.le,
    ← ENNReal.rpow_mul, hmul1, ENNReal.rpow_one, mul_comm]

/-- Conjugate-exponent duality of local Muckenhoupt weights (`hpq : p.HolderConjugate q`). -/
theorem isLocalMuckenhouptWeight_dual_iff {R : ℝ} {μ : Measure X} {p q : ℝ}
    (hpq : p.HolderConjugate q) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    IsLocalMuckenhouptWeight R μ q (fun x ↦ w x ^ (-(1 / (p - 1)))) ↔
      IsLocalMuckenhouptWeight R μ p w := by
  have hp1 : 0 < p - 1 := hpq.sub_one_pos
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  rw [isLocalMuckenhouptWeight_iff, isLocalMuckenhouptWeight_iff,
    localMuckenhouptConst_dual_eq hpq hw]
  refine ⟨fun ⟨_, _, hlt⟩ ↦ ⟨hw_meas, hw, ?_⟩, fun ⟨_, _, hlt⟩ ↦
    ⟨hw_meas.pow_const _, ae_pos_lt_top_rpow_neg hw (by positivity),
      ENNReal.rpow_lt_top_of_nonneg hq1.le hlt.ne⟩⟩
  by_contra hge; rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.top_rpow_of_pos hq1] at hlt; exact lt_irrefl ∞ hlt

/-- Antitonicity of `localMuckenhouptConst` in the exponent (`1 < p ≤ q`). -/
theorem localMuckenhouptConst_anti_exponent (R : ℝ) (μ : Measure X) {p q : ℝ} (hp : 1 < p)
    (hpq : p ≤ q) (w : X → ℝ≥0∞) :
    localMuckenhouptConst R μ q w ≤ localMuckenhouptConst R μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr (hp.trans_le hpq)
  have hr_ge : 1 ≤ (q - 1) / (p - 1) := (one_le_div hp1).mpr (sub_le_sub_right hpq 1)
  refine localMuckenhouptConst_le_iff.mpr fun x r hr hrR ↦ ?_
  have hjensen : (⨍⁻ y in ball x r, w y ^ (-(1 / (q - 1))) ∂μ) ^ ((q - 1) / (p - 1)) ≤
      ⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ :=
    (TauCeti.rpow_laverage_le_laverage_rpow hr_ge).trans_eq <| laverage_congr (.of_forall fun y ↦ by
      dsimp; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp1.ne', hq1.ne'])
  have hpow : (⨍⁻ y in ball x r, w y ^ (-(1 / (q - 1))) ∂μ) ^ (q - 1) ≤
      (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    (ENNReal.rpow_le_rpow hjensen hp1.le).trans_eq' <| by
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp1.ne']
  exact (mul_le_mul_right hpow _).trans
    (mul_rpow_setLAverage_le_localMuckenhouptConst R μ p w x hr hrR)

/-- Exponent monotonicity $A_{p, \mathrm{loc}}(R) \subseteq A_{q, \mathrm{loc}}(R)$ (`1 < p ≤ q`).
-/
theorem IsLocalMuckenhouptWeight.mono_exponent {R : ℝ} {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsLocalMuckenhouptWeight R μ p w) (hp : 1 < p) (hpq : p ≤ q) :
    IsLocalMuckenhouptWeight R μ q w :=
  ⟨hw.1, hw.2.1, (localMuckenhouptConst_anti_exponent R μ hp hpq w).trans_lt hw.2.2⟩

end LocalMuckenhouptDefs

section LocalMuckenhouptOpens

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Quantitative inclusion $A_{1, \mathrm{loc}}(R) \subseteq A_{p, \mathrm{loc}}(R)$ (`1 < p`). -/
theorem localMuckenhouptConst_le_of_isLocalMuckenhouptOneWith {R : ℝ} {C : ℝ≥0} {μ : Measure X}
    {w : X → ℝ≥0∞} (h1 : IsLocalMuckenhouptOneWith R C μ w) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {p : ℝ} (hp : 1 < p) :
    localMuckenhouptConst R μ p w ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine localMuckenhouptConst_le_iff.mpr fun x r _ hrR ↦ ?_
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div, zero_mul]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top, zero_mul]; exact zero_le
  let A : ℝ≥0∞ := ⨍⁻ y in ball x r, w y ∂μ
  have hB_ae : ∀ᵐ y ∂μ.restrict (ball x r), 0 < w y ∧ w y < ∞ ∧ A ≤ (C : ℝ≥0∞) * w y := by
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_of_ae h1, ae_restrict_mem measurableSet_ball]
      with y ⟨hy0, hytop⟩ hy1 hyB
    have havg : A ≤ truncatedUncenteredMaximalFunction R μ w y := by
      simpa only [eNorm_eq_self] using
        setLAverage_le_truncatedUncenteredMaximalFunction R μ w hrR hyB
    exact ⟨hy0, hytop, havg.trans hy1⟩
  obtain ⟨y₀, _, hy₀_top, hy₀_le⟩ :
      {y : X | 0 < w y ∧ w y < ∞ ∧ A ≤ (C : ℝ≥0∞) * w y}.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ.restrict (ball x r)) fun hnull ↦ hB0 ?_
    rw [← Measure.restrict_apply_univ,
      ← union_compl_self {y | 0 < w y ∧ w y < ∞ ∧ A ≤ (C : ℝ≥0∞) * w y}]
    exact measure_union_null hnull (ae_iff.mp hB_ae)
  have hA_top : A ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hy₀_top.ne) hy₀_le
  rcases eq_or_ne A 0 with hA0 | hA0
  · change A * _ ≤ _; rw [hA0, zero_mul]; exact zero_le
  have hpt : ∀ᵐ y ∂μ.restrict (ball x r),
      w y ^ (-(1 / (p - 1))) ≤ ((C : ℝ≥0∞) / A) ^ (1 / (p - 1)) := by
    filter_upwards [hB_ae] with y ⟨hy0, hytop, hyA⟩
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [ENNReal.div_eq_inv_mul]
    calc (w y)⁻¹ = (A⁻¹ * A) * (w y)⁻¹ := by rw [ENNReal.inv_mul_cancel hA0 hA_top, one_mul]
      _ ≤ (A⁻¹ * ((C : ℝ≥0∞) * w y)) * (w y)⁻¹ := mul_le_mul_left (mul_le_mul_right hyA _) _
      _ = A⁻¹ * (C : ℝ≥0∞) := by
        rw [show (A⁻¹ * (↑C * w y)) * (w y)⁻¹ = A⁻¹ * ↑C * (w y * (w y)⁻¹) by ring,
          ENNReal.mul_inv_cancel hy0.ne' hytop.ne, mul_one]
  have havg_dual :
      ⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ ≤ ((C : ℝ≥0∞) / A) ^ (1 / (p - 1)) := by
    rw [setLAverage_eq]
    exact (ENNReal.div_le_div_right (lintegral_mono_ae hpt) _).trans_eq
      (by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hB0 hBtop])
  exact (mul_le_mul_right (ENNReal.rpow_le_rpow havg_dual hp1.le) A).trans_eq <| by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one,
      ENNReal.mul_div_cancel hA0 hA_top]

/-- Inclusion $A_{1, \mathrm{loc}}(R) \subseteq A_{p, \mathrm{loc}}(R)$ for every `1 < p`. -/
theorem IsLocalMuckenhouptOne.isLocalMuckenhouptWeight {R : ℝ} {μ : Measure X} {w : X → ℝ≥0∞}
    (h : IsLocalMuckenhouptOne R μ w) {p : ℝ} (hp : 1 < p) : IsLocalMuckenhouptWeight R μ p w :=
  ⟨h.1, h.2.1, let ⟨_, hC⟩ := h.2.2;
    (localMuckenhouptConst_le_of_isLocalMuckenhouptOneWith hC h.2.1 hp).trans_lt ENNReal.coe_lt_top⟩

/-- For `w ∈ A_{p, \mathrm{loc}}(R)`, every open ball of positive `μ`-measure has positive
`μ.withDensity w` measure. -/
theorem IsLocalMuckenhouptWeight.withDensity_ball_pos {R : ℝ} {μ : Measure X} {p : ℝ}
    {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight R μ p w) {x : X} {r : ℝ}
    (hB₀ : 0 < μ (ball x r)) : 0 < (μ.withDensity w) (ball x r) :=
  withDensity_ball_pos_aux hw.1 (hw.2.1.mono fun _ h ↦ h.1) hB₀

/-- For `w ∈ A_{p, \mathrm{loc}}(R)` (`1 < p`), every open ball `ball x r` (`0 < r ≤ R`) of finite
`μ`-measure has finite `μ.withDensity w` measure. -/
theorem IsLocalMuckenhouptWeight.withDensity_ball_lt_top {R : ℝ} {μ : Measure X} {p : ℝ}
    {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight R μ p w) (hp : 1 < p) {x : X} {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hB_top : μ (ball x r) < ∞) : (μ.withDensity w) (ball x r) < ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [withDensity_apply _ measurableSet_ball, setLIntegral_measure_zero _ _ hB0]
    exact ENNReal.zero_lt_top
  · let σ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
    have hlam_pos : 0 < ∫⁻ y in ball x r, σ y ∂μ := by
      rw [← withDensity_apply _ measurableSet_ball]
      exact withDensity_ball_pos_aux (hw.1.pow_const _)
        ((ae_pos_lt_top_rpow_neg hw.2.1 (by positivity)).mono fun _ h ↦ h.1)
        (pos_iff_ne_zero.mpr hB0)
    have havg_σ_pos : 0 < ⨍⁻ y in ball x r, σ y ∂μ := by
      rw [setLAverage_eq]; exact ENNReal.div_pos hlam_pos.ne' hB_top.ne
    have hprod_lt : (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1) < ∞ :=
      (mul_rpow_setLAverage_le_localMuckenhouptConst R μ p w x hr hrR).trans_lt hw.2.2
    have havg_σ_top : ⨍⁻ y in ball x r, σ y ∂μ < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      have hw_pos_int : 0 < ∫⁻ y in ball x r, w y ∂μ := by
        rw [← withDensity_apply _ measurableSet_ball]
        exact hw.withDensity_ball_pos (pos_iff_ne_zero.mpr hB0)
      have havg_w_pos : ⨍⁻ y in ball x r, w y ∂μ ≠ 0 := by
        rw [setLAverage_eq]; exact (ENNReal.div_pos hw_pos_int.ne' hB_top.ne).ne'
      rw [htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top havg_w_pos] at hprod_lt
      exact lt_irrefl ∞ hprod_lt
    have havg_w_lt : ⨍⁻ y in ball x r, w y ∂μ < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul (ENNReal.rpow_pos havg_σ_pos havg_σ_top.ne).ne'] at hprod_lt
      exact lt_irrefl ∞ hprod_lt
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hB_top.ne]
    exact ENNReal.mul_lt_top hB_top havg_w_lt

/-- Subset concentration inequality for `w ∈ A_{p, \mathrm{loc}}(R)` (`1 < p`) on open balls
`ball x r` (`0 < r ≤ R`) with `0 < μ (ball x r) < ∞` and measurable `S ⊆ ball x r`. -/
theorem IsLocalMuckenhouptWeight.rpow_div_measure_mul_withDensity_ball_le {R : ℝ} {μ : Measure X}
    {p : ℝ} {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight R μ p w) (hp : 1 < p) {x : X} {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hB₀ : 0 < μ (ball x r)) (hB_top : μ (ball x r) ≠ ∞)
    {S : Set X} (hSm : MeasurableSet S) (hSB : S ⊆ ball x r) :
    (μ S / μ (ball x r)) ^ p * (μ.withDensity w) (ball x r) ≤
      localMuckenhouptConst R μ p w * (μ.withDensity w) S := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let B := ball x r
  let g₁ : X → ℝ≥0∞ := fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * w y ^ (1 / p)
  let g₂ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1 : μ S = ∫⁻ y in B, g₁ y * g₂ y ∂μ := by
    rw [← inter_eq_left.mpr hSB, ← setLIntegral_one (S ∩ B), ← setLIntegral_indicator hSm]
    refine lintegral_congr_ae <| (ae_restrict_of_ae hw.2.1).mono fun y ⟨hy0, hytop⟩ ↦ ?_
    dsimp [g₁, g₂]; rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel,
      ENNReal.rpow_zero, mul_one]
  have hg₁_meas : AEMeasurable g₁ (μ.restrict B) :=
    (measurable_const.indicator hSm).aemeasurable.restrict.mul (hw.1.restrict.pow_const _)
  have hg₁p : ∫⁻ y in B, g₁ y ^ p ∂μ = (μ.withDensity w) S := by
    have hfun : (fun y ↦ g₁ y ^ p) = S.indicator w := by
      ext y; dsimp [g₁]; by_cases hy : y ∈ S
      · simp [hy, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne']
      · simp [hy, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hfun, setLIntegral_indicator hSm, inter_eq_left.mpr hSB, withDensity_apply w hSm]
  have hg₂q : ∀ y, g₂ y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']
  have hhold : μ S ^ p ≤
      (μ.withDensity w) S * (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := calc
    μ S ^ p ≤ ((∫⁻ y in B, g₁ y ^ p ∂μ) ^ (1 / p) *
        (∫⁻ y in B, g₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1)))) ^ p :=
      h1 ▸ ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq hg₁_meas
        (hw.1.restrict.pow_const _)) hp_pos.le
    _ = (μ.withDensity w) S * (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
      simp_rw [hg₂q, one_div_div, hg₁p]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]
  rw [ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, ENNReal.div_eq_inv_mul]
  calc ((μ B ^ p)⁻¹ * μ S ^ p) * (μ.withDensity w) B
    _ ≤ ((μ B ^ p)⁻¹ * ((μ.withDensity w) S *
          (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1))) * (μ.withDensity w) B :=
      mul_le_mul_left (mul_le_mul_right hhold _) _
    _ = ((μ B ^ p)⁻¹ * μ B ^ p) * (((⨍⁻ y in B, w y ∂μ) *
          (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) * (μ.withDensity w) S) := by
      rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage w hB_top,
        ← measure_mul_setLAverage (fun y ↦ w y ^ (-(1 / (p - 1)))) hB_top,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← mul_rpow_sub_one_eq_rpow hB₀.ne' hB_top p]; ring
    _ ≤ localMuckenhouptConst R μ p w * (μ.withDensity w) S := by
      rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos hB₀ hB_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hB_top), one_mul]
      exact mul_le_mul_left (mul_rpow_setLAverage_le_localMuckenhouptConst R μ p w x hr hrR) _

end LocalMuckenhouptOpens

/-! ### 4. Local Fefferman–Stein Weak-Type `(1, 1)` Inequality -/

section LocalFeffermanStein

variable {X F : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]

/-- **Local Fefferman–Stein weighted weak-type `(1, 1)` inequality**: on a separable
opens-measurable pseudometric space with `IsLocallyDoublingWith D (4 * R) μ`, for every weight
`w : X → ℝ≥0∞`, `f : X → F`, and `t : ℝ≥0∞`,
`t * (μ.withDensity w) {x | t < truncatedMaximalFunction R μ f x} ≤
  D ^ 4 * ∫⁻ y, ‖f y‖ₑ * truncatedMaximalFunction (5 * R) μ w y ∂μ`. -/
theorem mul_withDensity_lt_truncatedMaximalFunction_le {D : ℝ≥0} {R : ℝ} {μ : Measure X}
    (hD : IsLocallyDoublingWith D (4 * R) μ) (w : X → ℝ≥0∞) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < truncatedMaximalFunction R μ f x} ≤
      (D : ℝ≥0∞) ^ 4 * ∫⁻ y, ‖f y‖ₑ * truncatedMaximalFunction (5 * R) μ w y ∂μ := by
  have hD4_top : (D : ℝ≥0∞) ^ 4 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  rw [← lintegral_const_mul' _ _ hD4_top]
  refine TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (μ := μ) (ν := μ.withDensity w)
    (R := R) fun x hx ↦ ?_
  obtain ⟨r, hr, hrR, hlt⟩ := lt_truncatedMaximalFunction_iff.mp hx
  refine ⟨r, ⟨hr, hrR⟩, ?_⟩
  rw [setLAverage_eq] at hlt
  have hB0 : μ (ball x r) ≠ 0 := fun h0 ↦ by
    rw [setLIntegral_measure_zero _ _ h0, ENNReal.zero_div] at hlt; exact not_lt_zero hlt
  have hBtop : μ (ball x r) ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.div_top] at hlt; exact not_lt_zero hlt
  have hpoint : ∀ y ∈ ball x r, ∫⁻ z in closedBall x (4 * r), w z ∂μ ≤
      (D : ℝ≥0∞) ^ 4 * μ (ball x r) * truncatedMaximalFunction (5 * R) μ w y := fun y hy ↦ by
    have hsub₁ : closedBall x (4 * r) ⊆ ball y (5 * r) := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [mem_ball] at hy ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    have hsub₂ : ball y (5 * r) ⊆ closedBall x (8 * r) := fun z hz ↦ by
      rw [mem_ball] at hy hz; rw [mem_closedBall]; linarith [dist_triangle z y x]
    have hvol : μ (ball y (5 * r)) ≤ (D : ℝ≥0∞) ^ 4 * μ (ball x r) :=
      (measure_mono hsub₂).trans (hD.measure_closedBall_eight_mul_le_ball x hr (by linarith))
    have hBy_top : μ (ball y (5 * r)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hD4_top hBtop) hvol
    calc ∫⁻ z in closedBall x (4 * r), w z ∂μ
      _ ≤ ∫⁻ z in ball y (5 * r), w z ∂μ := lintegral_mono_set hsub₁
      _ = μ (ball y (5 * r)) * ⨍⁻ z in ball y (5 * r), w z ∂μ :=
        (measure_mul_setLAverage _ hBy_top).symm
      _ ≤ (D : ℝ≥0∞) ^ 4 * μ (ball x r) * truncatedMaximalFunction (5 * R) μ w y :=
        mul_le_mul hvol (by simpa only [eNorm_eq_self] using
          setLAverage_le_truncatedMaximalFunction (5 * R) μ w y (by positivity) (by linarith))
          zero_le zero_le
  rw [withDensity_apply w measurableSet_closedBall, ← ENNReal.mul_le_mul_iff_left hB0 hBtop]
  let I := ∫⁻ z in closedBall x (4 * r), w z ∂μ
  calc t * I * μ (ball x r) = t * μ (ball x r) * I := by ring
    _ ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) * I := mul_le_mul_left (ENNReal.mul_lt_of_lt_div hlt).le _
    _ ≤ ∫⁻ y in ball x r, ‖f y‖ₑ * I ∂μ := lintegral_mul_const_le _ _
    _ ≤ ∫⁻ y in ball x r, μ (ball x r) *
          ((D : ℝ≥0∞) ^ 4 * (‖f y‖ₑ * truncatedMaximalFunction (5 * R) μ w y)) ∂μ :=
      setLIntegral_mono' measurableSet_ball fun y hy ↦
        (mul_le_mul_right (hpoint y hy) _).trans_eq (by ring)
    _ = (∫⁻ y in ball x r, (D : ℝ≥0∞) ^ 4 * (‖f y‖ₑ * truncatedMaximalFunction (5 * R) μ w y) ∂μ) *
          μ (ball x r) := by rw [lintegral_const_mul' _ _ hBtop, mul_comm]

end LocalFeffermanStein

/-! ### 5. Kolmogorov's Inequality -/

section Kolmogorov

/-- **Kolmogorov's inequality**: if `g : α → ℝ≥0∞` is `μ`-almost everywhere measurable and obeys
`ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} ≤ A` for every `t > 0`, then for every
`0 < q < 1` and `E : Set α`,
`∫⁻ x in E, g x ^ q ∂μ ≤ ENNReal.ofReal (1 / (1 - q)) * A ^ q * (μ E) ^ (1 - q)`. -/
theorem lintegral_rpow_le_of_weakOneOne {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (E : Set α)
    {A : ℝ≥0∞}
    (hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} ≤ A) :
    ∫⁻ x in E, g x ^ q ∂μ ≤ ENNReal.ofReal (1 / (1 - q)) * A ^ q * (μ E) ^ (1 - q) := by
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hK_pos : 0 < ENNReal.ofReal (1 / (1 - q)) := ENNReal.ofReal_pos.mpr (by positivity)
  rcases eq_or_ne (μ E) 0 with hE0 | hE0
  · rw [setLIntegral_measure_zero _ _ hE0]; exact zero_le
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (μ.restrict E) hg.restrict hq0]
    have hzero : ∀ t ∈ Ioi (0 : ℝ),
        (μ.restrict E) {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (q - 1)) = 0 := by
      intro t ht
      have hle := hweak t ht; rw [hA0, nonpos_iff_eq_zero, mul_eq_zero] at hle
      have hres0 : (μ.restrict E) {x | ENNReal.ofReal t < g x} = 0 := nonpos_iff_eq_zero.mp <|
        (Measure.restrict_le_self _).trans_eq (hle.resolve_left (ENNReal.ofReal_pos.mpr ht).ne')
      rw [hres0, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero, mul_zero]; exact zero_le
  rcases eq_or_ne (μ E) ∞ with hEtop | hEtop
  · rw [hEtop, ENNReal.top_rpow_of_pos hq1_pos, ENNReal.mul_top
      (mul_ne_zero hK_pos.ne' (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hA0) hq0.le).ne')]
    exact le_top
  rcases eq_or_ne A ∞ with hAtop | hAtop
  · rw [hAtop, ENNReal.top_rpow_of_pos hq0, ENNReal.mul_top hK_pos.ne',
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hE0) hEtop).ne']; exact le_top
  let a : ℝ := A.toReal; let b : ℝ := (μ E).toReal; let L : ℝ := a / b
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAtop
  have hb : 0 < b := ENNReal.toReal_pos hE0 hEtop
  have hL : 0 < L := div_pos ha hb
  have hA_eq : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAtop).symm
  have hE_eq : μ E = ENNReal.ofReal b := (ENNReal.ofReal_toReal hEtop).symm
  let F : ℝ → ℝ≥0∞ := fun t ↦
    (μ.restrict E) {x | ENNReal.ofReal t < g x} * ENNReal.ofReal (t ^ (q - 1))
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), F t ≤ (∫⁻ t in Ioo 0 L, F t) + ∫⁻ t in Ioi L, F t := by
    have hsub : Ioi (0 : ℝ) ⊆ Ioo 0 L ∪ Ici L := fun t ht ↦ (lt_or_ge t L).imp (⟨ht, ·⟩) id
    exact (lintegral_mono_set hsub).trans
      ((lintegral_union_le F _ _).trans_eq (by rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]))
  have hlow : ∫⁻ t in Ioo 0 L, F t ≤ μ E * ENNReal.ofReal (L ^ q / q) := calc
    ∫⁻ t in Ioo 0 L, F t ≤ ∫⁻ t in Ioo 0 L, μ E * ENNReal.ofReal (t ^ (q - 1)) :=
      lintegral_mono fun _ ↦ mul_le_mul_left
        ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ E)) _
    _ = μ E * ENNReal.ofReal (L ^ q / q) := by
      rw [lintegral_const_mul' _ _ hEtop, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hL.le,
        sub_add_cancel]
  have hhigh : ∫⁻ t in Ioi L, F t ≤ A * ENNReal.ofReal (-(L ^ (q - 1)) / (q - 1)) := calc
    ∫⁻ t in Ioi L, F t ≤ ∫⁻ t in Ioi L, A * ENNReal.ofReal (t ^ (q - 2)) :=
      setLIntegral_mono' measurableSet_Ioi fun t htL ↦ by
        have ht : 0 < t := hL.trans htL
        have hmeas_le : (μ.restrict E) {x | ENNReal.ofReal t < g x} ≤ A / ENNReal.ofReal t :=
          (Measure.restrict_le_self _).trans <|
            (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ht).ne')
              (.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hweak t ht)
        refine (mul_le_mul_left hmeas_le _).trans_eq ?_
        rw [ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal t)⁻¹, mul_assoc,
          ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
          ← Real.rpow_neg_one, ← Real.rpow_add ht, show (-1 : ℝ) + (q - 1) = q - 2 by ring]
    _ = A * ENNReal.ofReal (-(L ^ (q - 1)) / (q - 1)) := by
      rw [lintegral_const_mul' _ _ hAtop, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hL,
        show q - 2 + 1 = q - 1 by ring]
  have hreal_id : q * (b * (L ^ q / q) + a * (-(L ^ (q - 1)) / (q - 1))) =
      1 / (1 - q) * a ^ q * b ^ (1 - q) := by
    have hL1 : b * L ^ q = a ^ q * b ^ (1 - q) := by
      dsimp [L]; rw [Real.div_rpow ha.le hb.le, Real.rpow_sub hb, Real.rpow_one]; ring
    have hL2 : a * L ^ (q - 1) = a ^ q * b ^ (1 - q) := by
      dsimp [L]; rw [Real.div_rpow ha.le hb.le, Real.rpow_sub ha, Real.rpow_one,
        show b ^ (q - 1) = (b ^ (1 - q))⁻¹ by rw [← Real.rpow_neg hb.le]; congr 1; ring]
      field_simp [ha.ne', (Real.rpow_pos_of_pos hb _).ne']
    have hq1_ne : q - 1 ≠ 0 := by linarith
    have h1 : q * (b * (L ^ q / q)) = a ^ q * b ^ (1 - q) := by rw [← hL1]; field_simp [hq0.ne']
    have h2 : q * (a * (-(L ^ (q - 1)) / (q - 1))) = q / (1 - q) * (a ^ q * b ^ (1 - q)) := by
      rw [← hL2]; field_simp [hq1_ne, hq1_pos.ne']; ring
    rw [mul_add, h1, h2]; field_simp [hq1_pos.ne']; ring
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (μ.restrict E) hg.restrict hq0]
  calc ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), F t
    _ ≤ ENNReal.ofReal q * (μ E * ENNReal.ofReal (L ^ q / q) +
          A * ENNReal.ofReal (-(L ^ (q - 1)) / (q - 1))) :=
      mul_le_mul_right (hsplit.trans (add_le_add hlow hhigh)) _
    _ = ENNReal.ofReal (q * (b * (L ^ q / q) + a * (-(L ^ (q - 1)) / (q - 1)))) := by
      have h2nn : 0 ≤ a * (-(L ^ (q - 1)) / (q - 1)) :=
        mul_nonneg ha.le (div_nonneg_of_nonpos (neg_nonpos.mpr (Real.rpow_nonneg hL.le _))
          (by linarith))
      rw [hE_eq, hA_eq, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_add (by positivity) h2nn, ← ENNReal.ofReal_mul hq0.le]
    _ = ENNReal.ofReal (1 / (1 - q)) * A ^ q * (μ E) ^ (1 - q) := by
      rw [hreal_id, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        hA_eq, hE_eq, ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hb]

end Kolmogorov

end MeasureTheory

end
