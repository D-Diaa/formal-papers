module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth Quantile Selectors and Soft Quantiles of Probability Measures

Paper-independent probability and analysis theory for smooth quantile selection rules
`ψ : ℝ → ℝ` and soft `β`-quantiles `q_{β,τ}^L[ρ]` solving the smoothed cumulative
distribution equation
$$\int \psi\!\left(\frac{q - L(x)}{\tau}\right) d\rho(x) = \beta.$$

## Main declarations

- **Smooth selectors and left-tail asymptotics**: `PaperLib.ProbabilityTheory.SoftSelector`,
  `PaperLib.ProbabilityTheory.softSelector_def`, `PaperLib.ProbabilityTheory.softSelector_iff`,
  `PaperLib.ProbabilityTheory.SoftSelector.continuous`,
  `PaperLib.ProbabilityTheory.SoftSelector.differentiable`,
  `PaperLib.ProbabilityTheory.SoftSelector.continuous_deriv`,
  `PaperLib.ProbabilityTheory.HasLeftExpTail`, `PaperLib.ProbabilityTheory.hasLeftExpTail_def`,
  `PaperLib.ProbabilityTheory.hasLeftExpTail_iff`, `PaperLib.ProbabilityTheory.softSelectorInv`,
  `PaperLib.ProbabilityTheory.softSelectorInv_def`,
  `PaperLib.ProbabilityTheory.existsUnique_softSelector_eq`,
  `PaperLib.ProbabilityTheory.softSelector_softSelectorInv`,
  `PaperLib.ProbabilityTheory.softSelectorInv_apply`,
  `PaperLib.ProbabilityTheory.softSelectorInv_le_iff`,
  `PaperLib.ProbabilityTheory.le_softSelectorInv_iff`.
- **Soft quantile cumulative function and quantile functional**:
  `PaperLib.ProbabilityTheory.softQuantileCDF`, `PaperLib.ProbabilityTheory.softQuantileCDF_def`,
  `PaperLib.ProbabilityTheory.softQuantileGap`, `PaperLib.ProbabilityTheory.softQuantileGap_def`,
  `PaperLib.ProbabilityTheory.softQuantile`, `PaperLib.ProbabilityTheory.softQuantile_def`,
  `PaperLib.ProbabilityTheory.softQuantileCDF_strictMono`,
  `PaperLib.ProbabilityTheory.continuous_softQuantileCDF`,
  `PaperLib.ProbabilityTheory.tendsto_softQuantileCDF_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_softQuantileCDF_atBot`,
  `PaperLib.ProbabilityTheory.existsUnique_softQuantileCDF_eq`,
  `PaperLib.ProbabilityTheory.softQuantileCDF_softQuantile`,
  `PaperLib.ProbabilityTheory.softQuantileGap_eq_zero`,
  `PaperLib.ProbabilityTheory.softQuantile_eq_iff`,
  `PaperLib.ProbabilityTheory.hasDerivAt_softQuantileCDF`,
  `PaperLib.ProbabilityTheory.hasDerivAt_softQuantileGap`.
- **Localization, strong monotonicity, and inverse stability**:
  `PaperLib.ProbabilityTheory.le_softQuantile_of_le`,
  `PaperLib.ProbabilityTheory.softQuantile_le_of_le`,
  `PaperLib.ProbabilityTheory.softQuantile_dirac`,
  `PaperLib.ProbabilityTheory.softQuantileSlope`,
  `PaperLib.ProbabilityTheory.softQuantileSlope_def`,
  `PaperLib.ProbabilityTheory.softQuantileSlope_pos`,
  `PaperLib.ProbabilityTheory.softQuantileGap_strong_mono`,
  `PaperLib.ProbabilityTheory.abs_softQuantile_sub_le`,
  `PaperLib.ProbabilityTheory.abs_softQuantile_empiricalMeasureOfFintype_sub_le`.
- **Concrete witnesses**:
  `PaperLib.ProbabilityTheory.softSelector_sigmoid`,
  `PaperLib.ProbabilityTheory.hasLeftExpTail_sigmoid`,
  `PaperLib.ProbabilityTheory.softSelectorInv_sigmoid_half`,
  `PaperLib.ProbabilityTheory.softSelectorInv_sigmoid_eq`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Smooth Quantile Selectors and Inverse Map -/

section Selector

/-- A smooth quantile selector `ψ : ℝ → ℝ` with range in `(0, 1)`, positive derivative, global
Lipschitz constant `L_ψ > 0`, and canonical limits `0` at `-∞` and `1` at `+∞`. -/
structure SoftSelector (ψ : ℝ → ℝ) (L_ψ : ℝ) : Prop where
  /-- Positivity of the selector values. -/
  pos : ∀ z : ℝ, 0 < ψ z
  /-- Strict upper bound `ψ z < 1`. -/
  lt_one : ∀ z : ℝ, ψ z < 1
  /-- Continuous differentiability of class `C¹`. -/
  contDiff : ContDiff ℝ 1 ψ
  /-- Strict positivity of the derivative everywhere on `ℝ`. -/
  deriv_pos : ∀ z : ℝ, 0 < deriv ψ z
  /-- Global strict monotonicity on `ℝ`. -/
  strictMono : StrictMono ψ
  /-- Positivity of the global Lipschitz constant. -/
  L_pos : 0 < L_ψ
  /-- Global `L_ψ`-Lipschitz bound on `ℝ`. -/
  lipschitz : ∀ u v : ℝ, |ψ u - ψ v| ≤ L_ψ * |u - v|
  /-- Right asymptotic limit `lim_{u → +∞} ψ(u) = 1`. -/
  tendsto_atTop : Tendsto ψ atTop (𝓝 1)
  /-- Left asymptotic limit `lim_{u → -∞} ψ(u) = 0`. -/
  tendsto_atBot : Tendsto ψ atBot (𝓝 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.SoftSelector`. -/
theorem softSelector_def (ψ : ℝ → ℝ) (L_ψ : ℝ) :
    SoftSelector ψ L_ψ =
      ((∀ z : ℝ, 0 < ψ z) ∧ (∀ z : ℝ, ψ z < 1) ∧ ContDiff ℝ 1 ψ ∧
        (∀ z : ℝ, 0 < deriv ψ z) ∧ StrictMono ψ ∧ 0 < L_ψ ∧
        (∀ u v : ℝ, |ψ u - ψ v| ≤ L_ψ * |u - v|) ∧
        Tendsto ψ atTop (𝓝 1) ∧ Tendsto ψ atBot (𝓝 0)) := by
  exact propext ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

@[grind =]
theorem softSelector_iff {ψ : ℝ → ℝ} {L_ψ : ℝ} :
    SoftSelector ψ L_ψ ↔
      (∀ z : ℝ, 0 < ψ z) ∧ (∀ z : ℝ, ψ z < 1) ∧ ContDiff ℝ 1 ψ ∧
        (∀ z : ℝ, 0 < deriv ψ z) ∧ StrictMono ψ ∧ 0 < L_ψ ∧
        (∀ u v : ℝ, |ψ u - ψ v| ≤ L_ψ * |u - v|) ∧
        Tendsto ψ atTop (𝓝 1) ∧ Tendsto ψ atBot (𝓝 0) :=
  Iff.of_eq (softSelector_def ψ L_ψ)

/-- A smooth quantile selector `ψ` is continuous everywhere on `ℝ`. -/
theorem SoftSelector.continuous {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ) :
    Continuous ψ :=
  hψ.contDiff.continuous

/-- A smooth quantile selector `ψ` is differentiable everywhere on `ℝ`. -/
theorem SoftSelector.differentiable {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ) :
    Differentiable ℝ ψ :=
  hψ.contDiff.differentiable one_ne_zero

/-- The derivative `deriv ψ` of a smooth quantile selector is continuous everywhere on `ℝ`. -/
theorem SoftSelector.continuous_deriv {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ) :
    Continuous (deriv ψ) :=
  hψ.contDiff.continuous_deriv le_rfl

/-- Exponential left-tail decay bounds `c_neg * exp (-z) ≤ ψ (-z) ≤ C_neg * exp (-z)` for `z ≥ 0`
with strictly positive constants `c_neg, C_neg > 0`. -/
@[expose] def HasLeftExpTail (ψ : ℝ → ℝ) (c_neg C_neg : ℝ) : Prop :=
  0 < c_neg ∧ 0 < C_neg ∧ ∀ z : ℝ, 0 ≤ z →
    c_neg * Real.exp (-z) ≤ ψ (-z) ∧ ψ (-z) ≤ C_neg * Real.exp (-z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasLeftExpTail`. -/
theorem hasLeftExpTail_def (ψ : ℝ → ℝ) (c_neg C_neg : ℝ) :
    HasLeftExpTail ψ c_neg C_neg =
      (0 < c_neg ∧ 0 < C_neg ∧ ∀ z : ℝ, 0 ≤ z →
        c_neg * Real.exp (-z) ≤ ψ (-z) ∧ ψ (-z) ≤ C_neg * Real.exp (-z)) := rfl

@[grind =]
theorem hasLeftExpTail_iff {ψ : ℝ → ℝ} {c_neg C_neg : ℝ} :
    HasLeftExpTail ψ c_neg C_neg ↔
      0 < c_neg ∧ 0 < C_neg ∧ ∀ z : ℝ, 0 ≤ z →
        c_neg * Real.exp (-z) ≤ ψ (-z) ∧ ψ (-z) ≤ C_neg * Real.exp (-z) := Iff.rfl

/-- For every `β ∈ (0, 1)` and smooth selector `ψ`, the equation `ψ z = β` has a unique solution
`z ∈ ℝ`. -/
theorem existsUnique_softSelector_eq {ψ : ℝ → ℝ} {L_ψ β : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ∃! z : ℝ, ψ z = β := by
  obtain ⟨z₁, hz₁⟩ := (hψ.tendsto_atBot.eventually (gt_mem_nhds hβ0)).exists
  obtain ⟨z₂, hz₂⟩ := (hψ.tendsto_atTop.eventually (lt_mem_nhds hβ1)).exists
  have hle : z₁ ≤ z₂ := by
    by_contra hgt
    exact (hz₂.trans (hψ.strictMono (lt_of_not_ge hgt))).not_gt hz₁
  have hmem : β ∈ ψ '' Icc z₁ z₂ :=
    intermediate_value_Icc hle hψ.continuous.continuousOn ⟨hz₁.le, hz₂.le⟩
  obtain ⟨z, _, hz⟩ := hmem
  exact ⟨z, hz, fun y hy ↦ hψ.strictMono.injective (hy.trans hz.symm)⟩

/-- Totalized inverse `ψ⁻¹(β)` of a smooth quantile selector, returning `0` if `β` is not in the
range of `ψ`. -/
@[expose] noncomputable def softSelectorInv (ψ : ℝ → ℝ) (β : ℝ) : ℝ := by
  classical
  exact if h : ∃ z : ℝ, ψ z = β then Classical.choose h else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.softSelectorInv`. -/
theorem softSelectorInv_def (ψ : ℝ → ℝ) (β : ℝ) :
    softSelectorInv ψ β =
      by classical exact if h : ∃ z : ℝ, ψ z = β then Classical.choose h else 0 := rfl

/-- Evaluation of `ψ` at `softSelectorInv ψ β` recovers `β` for every `β ∈ (0, 1)`. -/
theorem softSelector_softSelectorInv {ψ : ℝ → ℝ} {L_ψ β : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ψ (softSelectorInv ψ β) = β := by
  classical
  obtain ⟨z, hz, _⟩ := existsUnique_softSelector_eq hψ hβ0 hβ1
  have h : ∃ z : ℝ, ψ z = β := ⟨z, hz⟩
  rw [softSelectorInv_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- Left-inverse identity `softSelectorInv ψ (ψ z) = z`. -/
theorem softSelectorInv_apply {ψ : ℝ → ℝ} {L_ψ : ℝ} (hψ : SoftSelector ψ L_ψ) (z : ℝ) :
    softSelectorInv ψ (ψ z) = z := by
  have hz := softSelector_softSelectorInv hψ (hψ.pos z) (hψ.lt_one z)
  exact hψ.strictMono.injective hz

/-- Monotonicity equivalence `softSelectorInv ψ β ≤ z ↔ β ≤ ψ z` for `β ∈ (0, 1)`. -/
theorem softSelectorInv_le_iff {ψ : ℝ → ℝ} {L_ψ β : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℝ} :
    softSelectorInv ψ β ≤ z ↔ β ≤ ψ z := by
  rw [← hψ.strictMono.le_iff_le, softSelector_softSelectorInv hψ hβ0 hβ1]

/-- Monotonicity equivalence `z ≤ softSelectorInv ψ β ↔ ψ z ≤ β` for `β ∈ (0, 1)`. -/
theorem le_softSelectorInv_iff {ψ : ℝ → ℝ} {L_ψ β : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℝ} :
    z ≤ softSelectorInv ψ β ↔ ψ z ≤ β := by
  rw [← hψ.strictMono.le_iff_le, softSelector_softSelectorInv hψ hβ0 hβ1]

end Selector

/-! ### Soft Cumulative Distribution Function and Quantile Functional -/

section SoftQuantileCore

variable {X : Type*} [MeasurableSpace X]

/-- Smoothed cumulative level integral
$H_\rho(q) = \int \psi\left(\frac{q - L(x)}{\tau}\right) d\rho(x)$. -/
@[expose] noncomputable def softQuantileCDF (ψ : ℝ → ℝ) (τ : ℝ) (L : X → ℝ) (ρ : Measure X)
    (q : ℝ) : ℝ :=
  ∫ x, ψ ((q - L x) / τ) ∂ρ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.softQuantileCDF`. -/
theorem softQuantileCDF_def (ψ : ℝ → ℝ) (τ : ℝ) (L : X → ℝ) (ρ : Measure X) (q : ℝ) :
    softQuantileCDF ψ τ L ρ q = ∫ x, ψ ((q - L x) / τ) ∂ρ := rfl

/-- Zero-root discrepancy $F_\rho(q) = H_\rho(q) - \beta$ defining the soft quantile. -/
@[expose] noncomputable def softQuantileGap (ψ : ℝ → ℝ) (β τ : ℝ) (L : X → ℝ) (ρ : Measure X)
    (q : ℝ) : ℝ :=
  softQuantileCDF ψ τ L ρ q - β

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.softQuantileGap`. -/
theorem softQuantileGap_def (ψ : ℝ → ℝ) (β τ : ℝ) (L : X → ℝ) (ρ : Measure X) (q : ℝ) :
    softQuantileGap ψ β τ L ρ q = softQuantileCDF ψ τ L ρ q - β := rfl

/-- The soft `β`-quantile `q_{β,τ}^L[ρ]` solving `softQuantileCDF ψ τ L ρ q = β`, defaulting to
`0` if no solution exists. -/
@[expose] noncomputable def softQuantile (ψ : ℝ → ℝ) (β τ : ℝ) (L : X → ℝ)
    (ρ : Measure X) : ℝ := by
  classical
  exact if h : ∃ q : ℝ, softQuantileCDF ψ τ L ρ q = β then Classical.choose h else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.softQuantile`. -/
theorem softQuantile_def (ψ : ℝ → ℝ) (β τ : ℝ) (L : X → ℝ) (ρ : Measure X) :
    softQuantile ψ β τ L ρ =
      by classical
        exact if h : ∃ q : ℝ, softQuantileCDF ψ τ L ρ q = β then Classical.choose h else 0 :=
  rfl

private lemma integrable_selector_comp {ψ : ℝ → ℝ} {L_ψ τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsFiniteMeasure ρ] (q : ℝ) :
    Integrable (fun x ↦ ψ ((q - L x) / τ)) ρ := by
  have hm : Measurable (fun x ↦ ψ ((q - L x) / τ)) :=
    hψ.continuous.measurable.comp (((measurable_const.sub hL).div_const τ))
  refine (integrable_const (1 : ℝ)).mono hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hψ.pos _).le, norm_one]
  exact (hψ.lt_one _).le

/-- Strict monotonicity of `softQuantileCDF` in `q` for `τ > 0` and any probability measure `ρ`. -/
theorem softQuantileCDF_strictMono {ψ : ℝ → ℝ} {L_ψ τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsProbabilityMeasure ρ] :
    StrictMono (softQuantileCDF ψ τ L ρ) := by
  intro q₁ q₂ hq
  simp only [softQuantileCDF_def]
  have hint1 := integrable_selector_comp hψ (τ := τ) hL (ρ := ρ) q₁
  have hint2 := integrable_selector_comp hψ (τ := τ) hL (ρ := ρ) q₂
  rw [← sub_pos, ← integral_sub hint2 hint1]
  have hpos : ∀ x : X, 0 < ψ ((q₂ - L x) / τ) - ψ ((q₁ - L x) / τ) := fun x ↦
    sub_pos.mpr (hψ.strictMono (div_lt_div_of_pos_right (sub_lt_sub_right hq (L x)) hτ))
  have hsupp : Function.support (fun x ↦ ψ ((q₂ - L x) / τ) - ψ ((q₁ - L x) / τ)) = Set.univ := by
    ext x
    simp [(hpos x).ne']
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all ρ fun x ↦ (hpos x).le) (hint2.sub hint1), hsupp, measure_univ]
  exact zero_lt_one

/-- Continuity of `q ↦ softQuantileCDF ψ τ L ρ q` by dominated convergence. -/
theorem continuous_softQuantileCDF {ψ : ℝ → ℝ} {L_ψ τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsFiniteMeasure ρ] :
    Continuous (softQuantileCDF ψ τ L ρ) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  refine continuousAt_of_dominated
    (F := fun q x ↦ ψ ((q - L x) / τ)) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Eventually.of_forall fun q ↦ ?_
    exact (hψ.continuous.measurable.comp
      ((measurable_const.sub hL).div_const τ)).aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (hψ.pos _).le]
    exact (hψ.lt_one _).le
  · refine Eventually.of_forall fun x ↦ ?_
    exact (hψ.continuous.continuousAt.comp
      (((continuousAt_id.sub continuousAt_const).div_const τ))).tendsto

/-- Right asymptotic limit `lim_{q → +∞} softQuantileCDF ψ τ L ρ q = 1` for `τ > 0` and any
probability measure `ρ`. -/
theorem tendsto_softQuantileCDF_atTop {ψ : ℝ → ℝ} {L_ψ τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsProbabilityMeasure ρ] :
    Tendsto (softQuantileCDF ψ τ L ρ) atTop (𝓝 1) := by
  have h1 : (1 : ℝ) = ∫ _ : X, (1 : ℝ) ∂ρ := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · refine Eventually.of_forall fun q ↦ ?_
    exact (hψ.continuous.measurable.comp
      ((measurable_const.sub hL).div_const τ)).aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (hψ.pos _).le]
    exact (hψ.lt_one _).le
  · refine Eventually.of_forall fun x ↦ ?_
    have hlin : Tendsto (fun q : ℝ ↦ (q - L x) / τ) atTop atTop := by
      simp_rw [sub_eq_add_neg]
      exact (tendsto_id.atTop_add (tendsto_const_nhds (x := -L x))).atTop_div_const hτ
    exact hψ.tendsto_atTop.comp hlin

/-- Left asymptotic limit `lim_{q → -∞} softQuantileCDF ψ τ L ρ q = 0` for `τ > 0` and any
probability measure `ρ`. -/
theorem tendsto_softQuantileCDF_atBot {ψ : ℝ → ℝ} {L_ψ τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsProbabilityMeasure ρ] :
    Tendsto (softQuantileCDF ψ τ L ρ) atBot (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂ρ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · refine Eventually.of_forall fun q ↦ ?_
    exact (hψ.continuous.measurable.comp
      ((measurable_const.sub hL).div_const τ)).aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (hψ.pos _).le]
    exact (hψ.lt_one _).le
  · refine Eventually.of_forall fun x ↦ ?_
    have hlin : Tendsto (fun q : ℝ ↦ (q - L x) / τ) atBot atBot := by
      have hsub : Tendsto (fun q : ℝ ↦ q - L x) atBot atBot := by
        simp_rw [sub_eq_add_neg]
        exact tendsto_id.atBot_add (tendsto_const_nhds (x := -L x))
      have hdiv : Tendsto (fun q : ℝ ↦ (q - L x) * τ⁻¹) atBot atBot :=
        (Filter.Tendsto.atBot_mul_const (inv_pos.mpr hτ) tendsto_id).comp hsub
      simpa only [div_eq_mul_inv] using hdiv
    exact hψ.tendsto_atBot.comp hlin

/-- Existence and uniqueness of the soft `β`-quantile for `β ∈ (0, 1)`, `τ > 0`, measurable `L`,
and any probability measure `ρ`. -/
theorem existsUnique_softQuantileCDF_eq {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    {ρ : Measure X} [IsProbabilityMeasure ρ] :
    ∃! q : ℝ, softQuantileCDF ψ τ L ρ q = β := by
  have hmono := softQuantileCDF_strictMono hψ hτ hL (ρ := ρ)
  have hcont := continuous_softQuantileCDF hψ (τ := τ) hL (ρ := ρ)
  have htop := tendsto_softQuantileCDF_atTop hψ hτ hL (ρ := ρ)
  have hbot := tendsto_softQuantileCDF_atBot hψ hτ hL (ρ := ρ)
  obtain ⟨q₁, hq₁⟩ := (hbot.eventually (gt_mem_nhds hβ0)).exists
  obtain ⟨q₂, hq₂⟩ := (htop.eventually (lt_mem_nhds hβ1)).exists
  have hle : q₁ ≤ q₂ := by
    by_contra hgt
    exact (hq₂.trans (hmono (lt_of_not_ge hgt))).not_gt hq₁
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hq₁.le, hq₂.le⟩
  exact ⟨q, hq, fun r hr ↦ hmono.injective (hr.trans hq.symm)⟩

/-- Defining identity `softQuantileCDF ψ τ L ρ (softQuantile ψ β τ L ρ) = β`. -/
theorem softQuantileCDF_softQuantile {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    {ρ : Measure X} [IsProbabilityMeasure ρ] :
    softQuantileCDF ψ τ L ρ (softQuantile ψ β τ L ρ) = β := by
  classical
  obtain ⟨q, hq, _⟩ := existsUnique_softQuantileCDF_eq hψ hβ0 hβ1 hτ hL (ρ := ρ)
  have h : ∃ q : ℝ, softQuantileCDF ψ τ L ρ q = β := ⟨q, hq⟩
  rw [softQuantile_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- Equivalent form `softQuantileGap ψ β τ L ρ (softQuantile ψ β τ L ρ) = 0`. -/
theorem softQuantileGap_eq_zero {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    {ρ : Measure X} [IsProbabilityMeasure ρ] :
    softQuantileGap ψ β τ L ρ (softQuantile ψ β τ L ρ) = 0 := by
  rw [softQuantileGap_def, softQuantileCDF_softQuantile hψ hβ0 hβ1 hτ hL, sub_self]

/-- Characterization `softQuantile ψ β τ L ρ = q ↔ softQuantileCDF ψ τ L ρ q = β`. -/
theorem softQuantile_eq_iff {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    {ρ : Measure X} [IsProbabilityMeasure ρ] (q : ℝ) :
    softQuantile ψ β τ L ρ = q ↔ softQuantileCDF ψ τ L ρ q = β := by
  have hmono := softQuantileCDF_strictMono hψ hτ hL (ρ := ρ)
  constructor
  · rintro rfl
    exact softQuantileCDF_softQuantile hψ hβ0 hβ1 hτ hL
  · intro hq
    exact hmono.injective ((softQuantileCDF_softQuantile hψ hβ0 hβ1 hτ hL).trans hq.symm)

/-- Differentiation under the integral sign for `softQuantileCDF` and `softQuantileGap`. -/
theorem hasDerivAt_softQuantileCDF {ψ : ℝ → ℝ} {L_ψ τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsFiniteMeasure ρ]
    (q₀ : ℝ) :
    HasDerivAt (softQuantileCDF ψ τ L ρ)
      (τ⁻¹ * ∫ x, deriv ψ ((q₀ - L x) / τ) ∂ρ) q₀ := by
  have hF_meas : ∀ q : ℝ, AEStronglyMeasurable (fun x ↦ ψ ((q - L x) / τ)) ρ := fun q ↦
    (hψ.continuous.measurable.comp ((measurable_const.sub hL).div_const τ)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun x ↦ τ⁻¹ * deriv ψ ((q₀ - L x) / τ)) ρ :=
    (measurable_const.mul (hψ.continuous_deriv.measurable.comp
      ((measurable_const.sub hL).div_const τ))).aestronglyMeasurable
  have h_lip : ∀ᵐ x ∂ρ,
      LipschitzOnWith (Real.nnabs (L_ψ / τ)) (fun q ↦ ψ ((q - L x) / τ)) Set.univ := by
    refine ae_of_all ρ fun x ↦ ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro q₁ _ q₂ _
    rw [Real.coe_nnabs, abs_of_pos (div_pos hψ.L_pos hτ), Real.dist_eq, Real.dist_eq]
    calc
      |ψ ((q₁ - L x) / τ) - ψ ((q₂ - L x) / τ)|
          ≤ L_ψ * |(q₁ - L x) / τ - (q₂ - L x) / τ| := hψ.lipschitz _ _
      _ = (L_ψ / τ) * |q₁ - q₂| := by
        have hsub : (q₁ - L x) / τ - (q₂ - L x) / τ = (q₁ - q₂) / τ := by ring
        rw [hsub, abs_div, abs_of_pos hτ]
        ring
  have h_diff : ∀ᵐ x ∂ρ,
      HasDerivAt (fun q ↦ ψ ((q - L x) / τ)) (τ⁻¹ * deriv ψ ((q₀ - L x) / τ)) q₀ := by
    refine ae_of_all ρ fun x ↦ ?_
    have h1 : HasDerivAt (fun q : ℝ ↦ (q - L x) / τ) τ⁻¹ q₀ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id q₀ |>.sub_const (L x)).mul_const τ⁻¹
    have h2 : HasDerivAt ψ (deriv ψ ((q₀ - L x) / τ)) ((q₀ - L x) / τ) :=
      (hψ.differentiable ((q₀ - L x) / τ)).hasDerivAt
    have hcomp : HasDerivAt (fun q ↦ ψ ((q - L x) / τ))
        (deriv ψ ((q₀ - L x) / τ) * τ⁻¹) q₀ := h2.comp q₀ h1
    rwa [mul_comm]
  have hres := hasDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem
    (Eventually.of_forall hF_meas) (integrable_selector_comp hψ hL q₀) hF'_meas h_lip
    (integrable_const (L_ψ / τ)) h_diff
  have hmain := hres.2
  rw [integral_const_mul] at hmain
  exact hmain

/-- Derivative of the zero-root discrepancy `softQuantileGap`. -/
theorem hasDerivAt_softQuantileGap {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L) {ρ : Measure X} [IsFiniteMeasure ρ]
    (q₀ : ℝ) :
    HasDerivAt (softQuantileGap ψ β τ L ρ)
      (τ⁻¹ * ∫ x, deriv ψ ((q₀ - L x) / τ) ∂ρ) q₀ := by
  have hd := (hasDerivAt_softQuantileCDF hψ hτ hL (ρ := ρ) q₀).sub_const β
  convert hd using 1
  funext q
  exact (softQuantileGap_def ψ β τ L ρ q).symm

end SoftQuantileCore

/-! ### Quantile Localization, Strong Monotonicity, and Inverse Stability -/

section LocalizationAndStability

variable {X : Type*} [MeasurableSpace X]

/-- Lower localization bound: if `L_min ≤ L x` for all `x`, then
`L_min + τ * softSelectorInv ψ β ≤ softQuantile ψ β τ L ρ`. -/
theorem le_softQuantile_of_le {ψ : ℝ → ℝ} {L_ψ β τ L_min : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    (hL_min : ∀ x : X, L_min ≤ L x) {ρ : Measure X} [IsProbabilityMeasure ρ] :
    L_min + τ * softSelectorInv ψ β ≤ softQuantile ψ β τ L ρ := by
  set q := softQuantile ψ β τ L ρ
  have hq : softQuantileCDF ψ τ L ρ q = β := softQuantileCDF_softQuantile hψ hβ0 hβ1 hτ hL
  have hint_le : softQuantileCDF ψ τ L ρ q ≤ ψ ((q - L_min) / τ) := by
    rw [softQuantileCDF_def]
    calc
      ∫ x, ψ ((q - L x) / τ) ∂ρ
          ≤ ∫ _ : X, ψ ((q - L_min) / τ) ∂ρ := by
            refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
            · exact ae_of_all ρ fun x ↦ (hψ.pos _).le
            · refine ae_of_all ρ fun x ↦ hψ.strictMono.monotone ?_
              exact div_le_div_of_nonneg_right (sub_le_sub_left (hL_min x) q) hτ.le
      _ = ψ ((q - L_min) / τ) := by simp
  rw [hq] at hint_le
  have hinv := (softSelectorInv_le_iff hψ hβ0 hβ1).mpr hint_le
  have hmul : τ * softSelectorInv ψ β ≤ q - L_min := (le_div_iff₀' hτ).mp hinv
  linarith

/-- Upper localization bound: if `L x ≤ L_max` for all `x`, then
`softQuantile ψ β τ L ρ ≤ L_max + τ * softSelectorInv ψ β`. -/
theorem softQuantile_le_of_le {ψ : ℝ → ℝ} {L_ψ β τ L_max : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    (hL_max : ∀ x : X, L x ≤ L_max) {ρ : Measure X} [IsProbabilityMeasure ρ] :
    softQuantile ψ β τ L ρ ≤ L_max + τ * softSelectorInv ψ β := by
  set q := softQuantile ψ β τ L ρ
  have hq : softQuantileCDF ψ τ L ρ q = β := softQuantileCDF_softQuantile hψ hβ0 hβ1 hτ hL
  have hint_ge : ψ ((q - L_max) / τ) ≤ softQuantileCDF ψ τ L ρ q := by
    rw [softQuantileCDF_def]
    calc
      ψ ((q - L_max) / τ) = ∫ _ : X, ψ ((q - L_max) / τ) ∂ρ := by simp
      _ ≤ ∫ x, ψ ((q - L x) / τ) ∂ρ := by
            refine integral_mono (integrable_const _) (integrable_selector_comp hψ hL q) ?_
            intro x
            exact hψ.strictMono.monotone
              (div_le_div_of_nonneg_right (sub_le_sub_left (hL_max x) q) hτ.le)
  rw [hq] at hint_ge
  have hinv := (le_softSelectorInv_iff hψ hβ0 hβ1).mpr hint_ge
  have hmul : q - L_max ≤ τ * softSelectorInv ψ β := (div_le_iff₀' hτ).mp hinv
  linarith

/-- On a Dirac mass `Measure.dirac x₀`, the soft quantile evaluates explicitly to
`L x₀ + τ * softSelectorInv ψ β`. -/
theorem softQuantile_dirac {ψ : ℝ → ℝ} {L_ψ β τ : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ) {L : X → ℝ} (hL : Measurable L)
    (x₀ : X) :
    softQuantile ψ β τ L (Measure.dirac x₀) = L x₀ + τ * softSelectorInv ψ β := by
  rw [softQuantile_eq_iff hψ hβ0 hβ1 hτ hL]
  have hm_dirac :
      StronglyMeasurable (fun x : X ↦ ψ ((L x₀ + τ * softSelectorInv ψ β - L x) / τ)) :=
    (hψ.continuous.measurable.comp ((measurable_const.sub hL).div_const τ)).stronglyMeasurable
  rw [softQuantileCDF_def, MeasureTheory.integral_dirac' _ x₀ hm_dirac]
  have heq : (L x₀ + τ * softSelectorInv ψ β - L x₀) / τ = softSelectorInv ψ β := by
    field_simp [hτ.ne']
    ring
  rw [heq]
  exact softSelector_softSelectorInv hψ hβ0 hβ1

/-- Lower derivative bound `c_ψ = sInf (deriv ψ '' [z_β - Δ, z_β + Δ])` where
`Δ = (L_max - L_min) / τ`. -/
@[expose] noncomputable def softQuantileSlope (ψ : ℝ → ℝ) (β τ L_min L_max : ℝ) : ℝ :=
  sInf (deriv ψ '' Icc (softSelectorInv ψ β - (L_max - L_min) / τ)
    (softSelectorInv ψ β + (L_max - L_min) / τ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.softQuantileSlope`. -/
theorem softQuantileSlope_def (ψ : ℝ → ℝ) (β τ L_min L_max : ℝ) :
    softQuantileSlope ψ β τ L_min L_max =
      sInf (deriv ψ '' Icc (softSelectorInv ψ β - (L_max - L_min) / τ)
        (softSelectorInv ψ β + (L_max - L_min) / τ)) := rfl

private lemma softQuantileSlope_le_deriv {ψ : ℝ → ℝ} {L_ψ β τ L_min L_max : ℝ}
    (hψ : SoftSelector ψ L_ψ) {z : ℝ}
    (hz : z ∈ Icc (softSelectorInv ψ β - (L_max - L_min) / τ)
      (softSelectorInv ψ β + (L_max - L_min) / τ)) :
    softQuantileSlope ψ β τ L_min L_max ≤ deriv ψ z := by
  rw [softQuantileSlope_def]
  have hcomp : IsCompact (Icc (softSelectorInv ψ β - (L_max - L_min) / τ)
      (softSelectorInv ψ β + (L_max - L_min) / τ)) := isCompact_Icc
  have hbdd : BddBelow (deriv ψ '' Icc (softSelectorInv ψ β - (L_max - L_min) / τ)
      (softSelectorInv ψ β + (L_max - L_min) / τ)) :=
    (hcomp.image hψ.continuous_deriv).bddBelow
  exact csInf_le hbdd ⟨z, hz, rfl⟩

/-- Positivity of `softQuantileSlope ψ β τ L_min L_max` whenever `L_min ≤ L_max` and `τ > 0`. -/
theorem softQuantileSlope_pos {ψ : ℝ → ℝ} {L_ψ β τ L_min L_max : ℝ} (hψ : SoftSelector ψ L_ψ)
    (hτ : 0 < τ) (hL_minmax : L_min ≤ L_max) :
    0 < softQuantileSlope ψ β τ L_min L_max := by
  set a : ℝ := softSelectorInv ψ β - (L_max - L_min) / τ
  set b : ℝ := softSelectorInv ψ β + (L_max - L_min) / τ
  have hab : a ≤ b := by
    have hnn : 0 ≤ (L_max - L_min) / τ := div_nonneg (sub_nonneg.mpr hL_minmax) hτ.le
    dsimp [a, b]
    linarith
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨z, _, hz_min⟩ := isCompact_Icc.exists_isMinOn hne hψ.continuous_deriv.continuousOn
  have hle : deriv ψ z ≤ softQuantileSlope ψ β τ L_min L_max := by
    rw [softQuantileSlope_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hz_min hw
  exact (hψ.deriv_pos z).trans_le hle

/-- **Strong monotonicity of the soft-quantile gap** on the interval spanned by two measures'
soft quantiles: `(F_ν(q) - F_ν(q_ν)) * (q - q_ν) ≥ κ * |q - q_ν| ^ 2` where
`κ = softQuantileSlope ψ β τ L_min L_max / τ`. -/
theorem softQuantileGap_strong_mono {ψ : ℝ → ℝ} {L_ψ β τ L_min L_max : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L : X → ℝ} (hL : Measurable L) (hL_bounds : ∀ x : X, L_min ≤ L x ∧ L x ≤ L_max)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ}
    (hq : q ∈ uIcc (softQuantile ψ β τ L ν) (softQuantile ψ β τ L μ)) :
    (softQuantileSlope ψ β τ L_min L_max / τ) * |q - softQuantile ψ β τ L ν| ^ 2 ≤
      (softQuantileGap ψ β τ L ν q -
        softQuantileGap ψ β τ L ν (softQuantile ψ β τ L ν)) *
        (q - softQuantile ψ β τ L ν) := by
  set qν := softQuantile ψ β τ L ν
  set qμ := softQuantile ψ β τ L μ
  set c_ψ := softQuantileSlope ψ β τ L_min L_max
  have hloc_ν : L_min + τ * softSelectorInv ψ β ≤ qν ∧
      qν ≤ L_max + τ * softSelectorInv ψ β :=
    ⟨le_softQuantile_of_le hψ hβ0 hβ1 hτ hL (fun x ↦ (hL_bounds x).1),
     softQuantile_le_of_le hψ hβ0 hβ1 hτ hL (fun x ↦ (hL_bounds x).2)⟩
  have hloc_μ : L_min + τ * softSelectorInv ψ β ≤ qμ ∧
      qμ ≤ L_max + τ * softSelectorInv ψ β :=
    ⟨le_softQuantile_of_le hψ hβ0 hβ1 hτ hL (fun x ↦ (hL_bounds x).1),
     softQuantile_le_of_le hψ hβ0 hβ1 hτ hL (fun x ↦ (hL_bounds x).2)⟩
  have hinterval_bound : ∀ r ∈ uIcc qν qμ,
      L_min + τ * softSelectorInv ψ β ≤ r ∧ r ≤ L_max + τ * softSelectorInv ψ β := by
    intro r hr
    rcases hr with ⟨hr_lo, hr_hi⟩
    exact ⟨(le_min hloc_ν.1 hloc_μ.1).trans hr_lo, hr_hi.trans (max_le hloc_ν.2 hloc_μ.2)⟩
  have hderiv_ge : ∀ r ∈ uIcc qν qμ,
      c_ψ / τ ≤ τ⁻¹ * ∫ x, deriv ψ ((r - L x) / τ) ∂ν := by
    intro r hr
    obtain ⟨hr_lo, hr_hi⟩ := hinterval_bound r hr
    have hpt : ∀ x : X, c_ψ ≤ deriv ψ ((r - L x) / τ) := by
      intro x
      refine softQuantileSlope_le_deriv hψ ⟨?_, ?_⟩
      · have h1 : L_min - L_max + τ * softSelectorInv ψ β ≤ r - L x := by
          linarith [(hL_bounds x).2]
        rw [sub_le_iff_le_add]
        have hdiv := div_le_div_of_nonneg_right h1 hτ.le
        have hcalc : (L_min - L_max + τ * softSelectorInv ψ β) / τ =
            softSelectorInv ψ β - (L_max - L_min) / τ := by
          field_simp [hτ.ne']
          ring
        linarith
      · have h2 : r - L x ≤ L_max - L_min + τ * softSelectorInv ψ β := by
          linarith [(hL_bounds x).1]
        have hdiv := div_le_div_of_nonneg_right h2 hτ.le
        have hcalc : (L_max - L_min + τ * softSelectorInv ψ β) / τ =
            softSelectorInv ψ β + (L_max - L_min) / τ := by
          field_simp [hτ.ne']
          ring
        linarith
    have hint_ge : c_ψ ≤ ∫ x, deriv ψ ((r - L x) / τ) ∂ν := by
      have hint_d : Integrable (fun x ↦ deriv ψ ((r - L x) / τ)) ν := by
        have hm : Measurable (fun x ↦ deriv ψ ((r - L x) / τ)) :=
          hψ.continuous_deriv.measurable.comp ((measurable_const.sub hL).div_const τ)
        have hle_lip : ∀ z : ℝ, |deriv ψ z| ≤ L_ψ := fun z ↦ by
          refine abs_le.mpr ?_
          have hdz : HasDerivAt ψ (deriv ψ z) z := (hψ.differentiable z).hasDerivAt
          have hnorm : ‖deriv ψ z‖ ≤ L_ψ := by
            refine le_of_tendsto hdz.tendsto_slope.norm ?_
            filter_upwards [self_mem_nhdsWithin] with y hy
            rw [slope_def_field, norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
            exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy))).mpr (hψ.lipschitz y z)
          simpa only [Real.norm_eq_abs] using abs_le.mp hnorm
        refine (integrable_const L_ψ).mono hm.aestronglyMeasurable
          (ae_of_all ν fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hψ.L_pos]
        exact hle_lip _
      calc
        c_ψ = ∫ _ : X, c_ψ ∂ν := by simp
        _ ≤ ∫ x, deriv ψ ((r - L x) / τ) ∂ν :=
            integral_mono (integrable_const c_ψ) hint_d hpt
    have hmul := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hτ.le)
    rwa [div_eq_mul_inv, mul_comm c_ψ τ⁻¹]
  rcases lt_trichotomy q qν with hlt | rfl | hgt
  · have hdiff : qν - q > 0 := sub_pos.mpr hlt
    have hmvt := exists_hasDerivAt_eq_slope (softQuantileGap ψ β τ L ν)
      (fun r ↦ τ⁻¹ * ∫ x, deriv ψ ((r - L x) / τ) ∂ν) hlt
      (fun r _ ↦ (hasDerivAt_softQuantileGap hψ hτ hL r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hasDerivAt_softQuantileGap hψ hτ hL r)
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_uIcc : c ∈ uIcc qν qμ :=
      Set.uIcc_subset_uIcc hq left_mem_uIcc (Set.Icc_subset_uIcc ⟨hc_mem.1.le, hc_mem.2.le⟩)
    have hslope : c_ψ / τ ≤ (softQuantileGap ψ β τ L ν qν - softQuantileGap ψ β τ L ν q) /
        (qν - q) := by
      simpa [hc_eq] using hderiv_ge c hc_uIcc
    have hmul : (c_ψ / τ) * (qν - q) ≤ softQuantileGap ψ β τ L ν qν - softQuantileGap ψ β τ L ν q :=
      (le_div_iff₀ hdiff).mp hslope
    have hsq : |q - qν| ^ 2 = (qν - q) * (qν - q) := by
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      ring
    rw [hsq]
    nlinarith
  · simp
  · have hdiff : q - qν > 0 := sub_pos.mpr hgt
    have hmvt := exists_hasDerivAt_eq_slope (softQuantileGap ψ β τ L ν)
      (fun r ↦ τ⁻¹ * ∫ x, deriv ψ ((r - L x) / τ) ∂ν) hgt
      (fun r _ ↦ (hasDerivAt_softQuantileGap hψ hτ hL r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hasDerivAt_softQuantileGap hψ hτ hL r)
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_uIcc : c ∈ uIcc qν qμ :=
      Set.uIcc_subset_uIcc left_mem_uIcc hq (Set.Icc_subset_uIcc ⟨hc_mem.1.le, hc_mem.2.le⟩)
    have hslope : c_ψ / τ ≤ (softQuantileGap ψ β τ L ν q - softQuantileGap ψ β τ L ν qν) /
        (q - qν) := by
      simpa [hc_eq] using hderiv_ge c hc_uIcc
    have hmul : (c_ψ / τ) * (q - qν) ≤ softQuantileGap ψ β τ L ν q - softQuantileGap ψ β τ L ν qν :=
      (le_div_iff₀ hdiff).mp hslope
    have hsq : |q - qν| ^ 2 = (q - qν) * (q - qν) := by
      rw [abs_of_pos hdiff]
      ring
    rw [hsq]
    nlinarith

/-- **Inverse stability of the soft quantile**: for bounded measurable `L`,
`|q_μ - q_ν| ≤ κ⁻¹ * |F_μ(q_ν) - F_ν(q_ν)|`. -/
theorem abs_softQuantile_sub_le {ψ : ℝ → ℝ} {L_ψ β τ L_min L_max : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L : X → ℝ} (hL : Measurable L) (hL_bounds : ∀ x : X, L_min ≤ L x ∧ L x ≤ L_max)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |softQuantile ψ β τ L μ - softQuantile ψ β τ L ν| ≤
      (softQuantileSlope ψ β τ L_min L_max / τ)⁻¹ *
        |softQuantileGap ψ β τ L μ (softQuantile ψ β τ L ν) -
          softQuantileGap ψ β τ L ν (softQuantile ψ β τ L ν)| := by
  set qμ := softQuantile ψ β τ L μ
  set qν := softQuantile ψ β τ L ν
  set κ := softQuantileSlope ψ β τ L_min L_max / τ
  have hL_minmax : L_min ≤ L_max := by
    obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
    exact (hL_bounds x₀).1.trans (hL_bounds x₀).2
  have hκ : 0 < κ := div_pos (softQuantileSlope_pos hψ hτ hL_minmax) hτ
  rw [softQuantileGap_eq_zero hψ hβ0 hβ1 hτ hL (ρ := ν), sub_zero]
  by_cases h_eq : qμ = qν
  · rw [h_eq, sub_self, abs_zero]
    positivity
  have hstrong := softQuantileGap_strong_mono hψ hβ0 hβ1 hτ hL hL_bounds (μ := ν) (ν := μ)
    (q := qν) (right_mem_uIcc)
  rw [softQuantileGap_eq_zero hψ hβ0 hβ1 hτ hL (ρ := μ), sub_zero] at hstrong
  have hpos : 0 < |qν - qμ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h_eq))
  have hmul : κ * |qν - qμ| ^ 2 ≤ |softQuantileGap ψ β τ L μ qν| * |qν - qμ| :=
    hstrong.trans (le_trans (le_abs_self _) (by rw [abs_mul]))
  have hlin : κ * |qν - qμ| ≤ |softQuantileGap ψ β τ L μ qν| := by
    have hcancel : (κ * |qν - qμ|) * |qν - qμ| ≤ |softQuantileGap ψ β τ L μ qν| * |qν - qμ| := by
      simpa [sq, mul_assoc] using hmul
    exact le_of_mul_le_mul_right hcancel hpos
  rw [abs_sub_comm qμ qν]
  exact (le_inv_mul_iff₀ hκ).mpr hlin

/-- Empirical soft-quantile Lipschitz stability: for `N`-point ensembles `x, y : Fin N → E`
(`N ≥ 1`) on a normed space `E`,
`|q(μ_x) - q(μ_y)| ≤ (L_ψ * L_L / (κ * τ * √N)) * √(∑ i, ‖x i - y i‖^2)`. -/
theorem abs_softQuantile_empiricalMeasureOfFintype_sub_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ψ : ℝ → ℝ} {L_ψ β τ L_min L_max L_L : ℝ}
    (hψ : SoftSelector ψ L_ψ) (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 < τ)
    {L : E → ℝ} (hL : Measurable L) (hL_bounds : ∀ z : E, L_min ≤ L z ∧ L z ≤ L_max)
    (hL_lip : ∀ z₁ z₂ : E, |L z₁ - L z₂| ≤ L_L * ‖z₁ - z₂‖)
    {N : ℕ} [NeZero N] (x y : Fin N → E) :
    |softQuantile ψ β τ L (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) -
      softQuantile ψ β τ L (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E)| ≤
      (L_ψ * L_L / ((softQuantileSlope ψ β τ L_min L_max / τ) * τ * Real.sqrt N)) *
        Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
  by_cases hxy_all : ∀ i : Fin N, x i = y i
  · have hxy : x = y := funext hxy_all
    subst hxy
    simp
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hxy_all
  have hL_L_nn : 0 ≤ L_L := by
    have hpos_n : 0 < ‖x i₀ - y i₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hi₀)
    have h := hL_lip (x i₀) (y i₀)
    nlinarith [abs_nonneg (L (x i₀) - L (y i₀))]
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  set μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
  set ν := (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E)
  set qν := softQuantile ψ β τ L ν
  set κ := softQuantileSlope ψ β τ L_min L_max / τ
  have hL_minmax : L_min ≤ L_max := (hL_bounds (x ⟨0, NeZero.pos N⟩)).1.trans
    (hL_bounds (x ⟨0, NeZero.pos N⟩)).2
  have hκ : 0 < κ := div_pos (softQuantileSlope_pos hψ hτ hL_minmax) hτ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hm_fun : StronglyMeasurable (fun z : E ↦ ψ ((qν - L z) / τ)) :=
    (hψ.continuous.measurable.comp ((measurable_const.sub hL).div_const τ)).stronglyMeasurable
  have hgap_diff :
      |softQuantileGap ψ β τ L μ qν - softQuantileGap ψ β τ L ν qν| ≤
        (L_ψ * L_L / (τ * Real.sqrt N)) * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
    rw [softQuantileGap_def, softQuantileGap_def, sub_sub_sub_cancel_right,
      softQuantileCDF_def, softQuantileCDF_def,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hm_fun,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hm_fun,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum_term : |∑ i : Fin N, (ψ ((qν - L (x i)) / τ) - ψ ((qν - L (y i)) / τ))| ≤
        (L_ψ * L_L / τ) * ∑ i : Fin N, ‖x i - y i‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        |ψ ((qν - L (x i)) / τ) - ψ ((qν - L (y i)) / τ)|
            ≤ L_ψ * |(qν - L (x i)) / τ - (qν - L (y i)) / τ| := hψ.lipschitz _ _
        _ = (L_ψ / τ) * |L (x i) - L (y i)| := by
          have hsub : (qν - L (x i)) / τ - (qν - L (y i)) / τ = (L (y i) - L (x i)) / τ := by
            ring
          rw [hsub, abs_div, abs_of_pos hτ, abs_sub_comm (L (y i)) (L (x i))]
          ring
        _ ≤ (L_ψ / τ) * (L_L * ‖x i - y i‖) :=
          mul_le_mul_of_nonneg_left (hL_lip (x i) (y i)) (div_nonneg hψ.L_pos.le hτ.le)
        _ = (L_ψ * L_L / τ) * ‖x i - y i‖ := by ring
    have hcs : ∑ i : Fin N, ‖x i - y i‖ ≤
        Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i - y i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsq
      rw [← Real.sqrt_mul hN_pos.le]
      exact Real.le_sqrt_of_sq_le hsq
    have hcs_mul : (L_ψ * L_L / τ) * ∑ i : Fin N, ‖x i - y i‖ ≤
        (L_ψ * L_L / τ) * (Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (div_nonneg (mul_nonneg hψ.L_pos.le hL_L_nn) hτ.le)
    have h1 := (mul_le_mul_of_nonneg_left (hsum_term.trans hcs_mul) (inv_nonneg.mpr hN_pos.le))
    have hsqN : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
    have hN_inv : (N : ℝ)⁻¹ * Real.sqrt N = (Real.sqrt N)⁻¹ := by
      calc
        (N : ℝ)⁻¹ * Real.sqrt N = (Real.sqrt N * Real.sqrt N)⁻¹ * Real.sqrt N := by rw [← hsqN]
        _ = (Real.sqrt N)⁻¹ := by field_simp [hsqrtN_pos.ne']
    have hsimp : (N : ℝ)⁻¹ * ((L_ψ * L_L / τ) *
        (Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2))) =
        (L_ψ * L_L / (τ * Real.sqrt N)) * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
      calc
        (N : ℝ)⁻¹ * ((L_ψ * L_L / τ) * (Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2)))
            = (L_ψ * L_L / τ) * ((N : ℝ)⁻¹ * Real.sqrt N) *
                Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by ring
        _ = (L_ψ * L_L / (τ * Real.sqrt N)) * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
              rw [hN_inv]
              ring
    exact h1.trans_eq hsimp
  have hstab := abs_softQuantile_sub_le hψ hβ0 hβ1 hτ hL hL_bounds μ ν
  refine hstab.trans ?_
  calc
    κ⁻¹ * |softQuantileGap ψ β τ L μ qν - softQuantileGap ψ β τ L ν qν|
        ≤ κ⁻¹ * ((L_ψ * L_L / (τ * Real.sqrt N)) * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hgap_diff (inv_nonneg.mpr hκ.le)
    _ = (L_ψ * L_L / (κ * τ * Real.sqrt N)) * Real.sqrt (∑ i : Fin N, ‖x i - y i‖ ^ 2) := by
          field_simp [hκ.ne', hτ.ne', hsqrtN_pos.ne']

end LocalizationAndStability

/-! ### Concrete Smooth Selector Witness: Logistic Sigmoid -/

section SigmoidWitness

/-- The logistic sigmoid `Real.sigmoid` satisfies `SoftSelector Real.sigmoid (1 / 4)`. -/
theorem softSelector_sigmoid : SoftSelector Real.sigmoid (1 / 4) := by
  refine ⟨Real.sigmoid_pos, Real.sigmoid_lt_one, contDiff_sigmoid.of_le le_top, ?_,
    Real.sigmoid_strictMono, by norm_num, ?_, Real.tendsto_sigmoid_atTop,
    Real.tendsto_sigmoid_atBot⟩
  · intro z
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))
  · intro u v
    have hbound : ∀ z : ℝ, ‖deriv Real.sigmoid z‖ ≤ (1 / 4 : ℝ) := fun z ↦ by
      rw [Real.deriv_sigmoid, Real.norm_of_nonneg
        (mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z)))]
      nlinarith [sq_nonneg (Real.sigmoid z - (1 / 2 : ℝ))]
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ differentiable_sigmoid x)
        (fun x _ ↦ by simpa [norm_deriv_eq_norm_fderiv] using hbound x)
        (mem_univ v) (mem_univ u)

/-- Sharp left-tail decay for `Real.sigmoid`: for all `z ≥ 0`,
`(1 / 2) * exp (-z) ≤ Real.sigmoid (-z) ≤ 1 * exp (-z)`. -/
theorem hasLeftExpTail_sigmoid : HasLeftExpTail Real.sigmoid (1 / 2) 1 := by
  refine ⟨by norm_num, one_pos, fun z hz ↦ ?_⟩
  rw [Real.sigmoid_def, neg_neg, one_mul]
  have hexp_ge : 1 ≤ Real.exp z := Real.one_le_exp hz
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  constructor
  · have hsum_le : 1 + Real.exp z ≤ 2 * Real.exp z := by linarith
    have hinv : (2 * Real.exp z)⁻¹ ≤ (1 + Real.exp z)⁻¹ :=
      inv_anti₀ (by linarith) hsum_le
    simpa [Real.exp_neg, mul_comm, mul_inv_rev] using hinv
  · have hsum_ge : Real.exp z ≤ 1 + Real.exp z := by linarith
    have hinv : (1 + Real.exp z)⁻¹ ≤ (Real.exp z)⁻¹ := inv_anti₀ hexp_pos hsum_ge
    simpa [Real.exp_neg] using hinv

/-- Exact inverse value at the median `β = 1 / 2`: `softSelectorInv Real.sigmoid (1 / 2) = 0`. -/
theorem softSelectorInv_sigmoid_half : softSelectorInv Real.sigmoid (1 / 2) = 0 := by
  have hz := softSelector_sigmoid.strictMono.injective
  refine hz ?_
  rw [softSelector_softSelectorInv softSelector_sigmoid (by norm_num) (by norm_num),
    Real.sigmoid_zero]
  norm_num

/-- Explicit logit formula `softSelectorInv Real.sigmoid β = -Real.log (β⁻¹ - 1)` for
`β ∈ (0, 1)`. -/
theorem softSelectorInv_sigmoid_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    softSelectorInv Real.sigmoid β = -Real.log (β⁻¹ - 1) := by
  refine softSelector_sigmoid.strictMono.injective ?_
  rw [softSelector_softSelectorInv softSelector_sigmoid hβ0 hβ1, Real.sigmoid_def, neg_neg]
  have hpos : 0 < β⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hβ0).mpr hβ1)
  rw [Real.exp_log hpos]
  field_simp [hβ0.ne']
  ring

end SigmoidWitness

end PaperLib.ProbabilityTheory
