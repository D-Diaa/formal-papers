module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Decision.TradeOff.Basic
public import PaperLib.Probability.Distributions.StdNormal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Gaussian Differential Privacy ($f$-DP) and Trade-Off Domination

This module develops Dong, Roth, and Su's $f$-differential privacy (`IsTradeOffPrivate`),
Gaussian differential privacy (`gaussianTradeOff`, `IsGaussianDP`), closed-form Gaussian
trade-off evaluation, the Gaussian-to-Gaussian-tail calculus, $f$-DP post-processing, and
dominating-pair characterization:

1. **Trade-off function dominance and $f$-differential privacy**:
   `ProbabilityTheory.IsTradeOffPrivate`, `ProbabilityTheory.IsTradeOffPrivate.mono`,
   `ProbabilityTheory.IsTradeOffPrivate.postProcess`,
   `ProbabilityTheory.IsTradeOffPrivate.map`, and
   `ProbabilityTheory.IsTradeOffPrivate.tvDist_le`.
2. **Gaussian trade-off function $G_\mu(\alpha) = \Phi(\Phi^{-1}(1 - \alpha) - \mu)$**:
   `ProbabilityTheory.gaussianTradeOff` (using `cdf (gaussianReal 0 1)` and
   `ProbabilityTheory.stdNormalQuantile` from `PaperLib.Probability.Cdf.QuantileConvergence`),
   `ProbabilityTheory.gaussianTradeOff_zero`,
   `ProbabilityTheory.gaussianTradeOff_zero_level`, `ProbabilityTheory.gaussianTradeOff_one`,
   `ProbabilityTheory.antitoneOn_gaussianTradeOff`, `ProbabilityTheory.convexOn_gaussianTradeOff`,
   `ProbabilityTheory.continuousOn_gaussianTradeOff`,
   `ProbabilityTheory.gaussianTradeOff_comp_self`, and
   `ProbabilityTheory.gaussianTradeOff_le_iff`.
3. **Exact Gaussian experiment trade-off identity**:
   `ProbabilityTheory.tradeOff_gaussianReal_eq_gaussianTradeOff` proving that for any `μ₁, μ₂ : ℝ`
   and `σ > 0`, `tradeOff (gaussianReal μ₁ σ^2) (gaussianReal μ₂ σ^2) α =
   gaussianTradeOff (|μ₁ - μ₂| / σ) α` for all `α ∈ [0, 1]`.
4. **Gaussian differential privacy (`μ`-GDP) and mechanism closure**:
   `ProbabilityTheory.IsGaussianDP`, `ProbabilityTheory.isGaussianDP_gaussianMechanism`,
   `ProbabilityTheory.isGaussianDP_mono`, `ProbabilityTheory.isGaussianDP_postProcess`, and
   `ProbabilityTheory.exists_not_isGaussianDP_bool`.

## Main declarations

- `ProbabilityTheory.IsTradeOffPrivate`: a randomized mechanism `M` is $f$-differentially private
  with respect to an adjacency relation `Adj` if `f ≤ tradeOff (M D) (M D')` on `[0, 1]` whenever
  `Adj D D'`.
- `ProbabilityTheory.gaussianTradeOff`: the Gaussian trade-off function $G_\mu(\alpha)$.
- `ProbabilityTheory.IsGaussianDP`: $\mu$-Gaussian differential privacy (`IsTradeOffPrivate` for
  `gaussianTradeOff μ`).
- `ProbabilityTheory.tradeOff_gaussianReal_eq_gaussianTradeOff`: exact Gaussian trade-off theorem.
- `ProbabilityTheory.isGaussianDP_gaussianMechanism`: sensitivity-scaled Gaussian mechanism
  satisfies `(Δ / σ)`-GDP.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

/-! ### $f$-Differential Privacy (`IsTradeOffPrivate`) and post-processing -/

section FDP

/-- A randomized mechanism `M : D → Measure Y` is **$f$-differentially private**
(`IsTradeOffPrivate`) with respect to adjacency `Adj : D → D → Prop` if for all adjacent datasets
`d, d'` and every significance level `α ∈ [0, 1]`, `f α ≤ tradeOff (M d) (M d') α`. -/
def IsTradeOffPrivate {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (f : ℝ → ℝ) (M : D → Measure Y) : Prop :=
  ∀ d d', Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff (M d) (M d') α

/-- Definitional unfolding of `ProbabilityTheory.IsTradeOffPrivate`. -/
lemma isTradeOffPrivate_def {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (f : ℝ → ℝ) (M : D → Measure Y) :
    IsTradeOffPrivate Adj f M =
      ∀ d d', Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff (M d) (M d') α := rfl

/-- Characterization of `ProbabilityTheory.IsTradeOffPrivate`. -/
@[simp, grind =] lemma isTradeOffPrivate_iff {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} :
    IsTradeOffPrivate Adj f M ↔
      ∀ d d', Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff (M d) (M d') α := Iff.rfl

/-- Monotonicity of `IsTradeOffPrivate` in the trade-off lower bound `f`: if `f' ≤ f` on `[0, 1]`,
then $f$-DP implies $f'$-DP. -/
lemma IsTradeOffPrivate.mono {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {f f' : ℝ → ℝ} {M : D → Measure Y}
    (hM : IsTradeOffPrivate Adj f M) (hle : ∀ α ∈ Icc (0 : ℝ) 1, f' α ≤ f α) :
    IsTradeOffPrivate Adj f' M :=
  fun d d' hAdj α hα ↦ (hle α hα).trans (hM d d' hAdj α hα)

/-- **Post-processing theorem for $f$-DP (Markov kernels)**: if `M : D → Measure Y` is $f$-DP and
every `M d` is a probability measure, then `fun d ↦ K ∘ₘ M d` is $f$-DP for any Markov kernel
`K : Kernel Y Z`. -/
theorem IsTradeOffPrivate.postProcess {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsTradeOffPrivate Adj f M) (K : Kernel Y Z) [IsMarkovKernel K] :
    IsTradeOffPrivate Adj f (fun d ↦ K ∘ₘ M d) :=
  fun d d' hAdj α hα ↦ (hM d d' hAdj α hα).trans (tradeOff_le_tradeOff_comp (M d) (M d') K α)

/-- **Post-processing theorem for $f$-DP (measurable maps)**: pushing an $f$-DP mechanism forward
along a measurable map preserves $f$-DP. -/
theorem IsTradeOffPrivate.map {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsTradeOffPrivate Adj f M) {T : Y → Z} (hT : Measurable T) :
    IsTradeOffPrivate Adj f (fun d ↦ (M d).map T) :=
  fun d d' hAdj α hα ↦ (hM d d' hAdj α hα).trans (tradeOff_le_tradeOff_map (M d) (M d') hT α)

/-- **Total-variation bound implied by $f$-DP**: if `M` is $f$-DP, then for all adjacent `d, d'`,
`tvDist (M d) (M d') ≤ 2 * sSup ((fun α ↦ 1 - α - f α) '' Icc 0 1)`. -/
theorem IsTradeOffPrivate.tvDist_le {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {f : ℝ → ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsTradeOffPrivate Adj f M) {d d' : D} (hAdj : Adj d d')
    (hf_bdd : BddAbove ((fun α ↦ 1 - α - f α) '' Icc 0 1)) :
    tvDist (M d) (M d') ≤ 2 * sSup ((fun α ↦ 1 - α - f α) '' Icc 0 1) := by
  rw [tvDist_eq_two_mul_sSup_sub_tradeOff]
  refine mul_le_mul_of_nonneg_left (csSup_le
    ⟨1 - 0 - tradeOff (M d) (M d') 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_) (by norm_num)
  rintro _ ⟨α, hα, rfl⟩
  have h1 := hM d d' hAdj α hα
  have h2 := le_csSup hf_bdd ⟨α, hα, rfl⟩
  linarith

end FDP

/-! ### Standard normal CDF, quantile, and Gaussian trade-off function $G_\mu$ -/

section GaussianTradeOff

/-- **Gaussian trade-off function** $G_\mu(\alpha) = \Phi(\Phi^{-1}(1 - \alpha) - \mu)$ for
$\alpha \in (0, 1)$, extended continuously to $1$ at $\alpha \le 0$ and $0$ at $\alpha \ge 1$. -/
noncomputable def gaussianTradeOff (μ α : ℝ) : ℝ :=
  if α ≤ 0 then 1 else if 1 ≤ α then 0 else stdNormalCDF (stdNormalQuantile (1 - α) - μ)

/-- Definitional unfolding of `ProbabilityTheory.gaussianTradeOff`. -/
lemma gaussianTradeOff_def (μ α : ℝ) :
    gaussianTradeOff μ α =
      if α ≤ 0 then 1 else if 1 ≤ α then 0 else stdNormalCDF (stdNormalQuantile (1 - α) - μ) := rfl

/-- **$\mu$-Gaussian Differential Privacy (`IsGaussianDP`)**: `M` is `μ`-GDP if it is
`(gaussianTradeOff μ)`-DP. -/
def IsGaussianDP {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (μ : ℝ) (M : D → Measure Y) : Prop :=
  IsTradeOffPrivate Adj (gaussianTradeOff μ) M

/-- Definitional unfolding of `ProbabilityTheory.IsGaussianDP`. -/
lemma isGaussianDP_def {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (μ : ℝ) (M : D → Measure Y) :
    IsGaussianDP Adj μ M = IsTradeOffPrivate Adj (gaussianTradeOff μ) M := rfl

/-- Characterization of `ProbabilityTheory.IsGaussianDP`. -/
@[simp, grind =] lemma isGaussianDP_iff {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {μ : ℝ} {M : D → Measure Y} :
    IsGaussianDP Adj μ M ↔ IsTradeOffPrivate Adj (gaussianTradeOff μ) M := Iff.rfl

private lemma antitoneOn_gaussianTradeOff_Ioo (μ : ℝ) :
    AntitoneOn (gaussianTradeOff μ) (Ioo (0 : ℝ) 1) := by
  intro α hα β hβ hle
  rw [gaussianTradeOff_def, gaussianTradeOff_def,
    ite_eq_right (not_le.mpr hα.1), ite_eq_right (not_le.mpr hα.2),
    ite_eq_right (not_le.mpr hβ.1), ite_eq_right (not_le.mpr hβ.2)]
  have h1 : 1 - β ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have h2 : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  exact strictMono_stdNormalCDF.monotone
    (sub_le_sub_right (strictMonoOn_stdNormalQuantile.monotoneOn h1 h2 (sub_le_sub_left hle 1)) μ)

/-- At zero privacy parameter `μ = 0`, `gaussianTradeOff 0 α = 1 - α` on `[0, 1]`. -/
@[simp] theorem gaussianTradeOff_zero {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff 0 α = 1 - α := by
  rw [gaussianTradeOff_def]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp
  rw [ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1), sub_zero]
  exact stdNormalCDF_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)

/-- At `α ≤ 0`, `gaussianTradeOff μ α = 1`. -/
@[simp] theorem gaussianTradeOff_zero_level (μ : ℝ) : gaussianTradeOff μ 0 = 1 := by
  simp [gaussianTradeOff_def]

/-- At `α ≥ 1`, `gaussianTradeOff μ α = 0`. -/
@[simp] theorem gaussianTradeOff_one (μ : ℝ) : gaussianTradeOff μ 1 = 0 := by
  simp [gaussianTradeOff_def]

/-- Range localization: `gaussianTradeOff μ α ∈ [0, 1]` for all `μ, α : ℝ`. -/
lemma gaussianTradeOff_mem_Icc (μ α : ℝ) : gaussianTradeOff μ α ∈ Icc (0 : ℝ) 1 := by
  rw [gaussianTradeOff_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(stdNormalCDF_pos _).le, (stdNormalCDF_lt_one _).le⟩

/-- For every `μ : ℝ` and `α ∈ (0, 1)`, `gaussianTradeOff μ α` lies strictly in `(0, 1)`. -/
lemma gaussianTradeOff_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeOff μ α ∈ Ioo (0 : ℝ) 1 := by
  rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hα.1), ite_eq_right (not_le.mpr hα.2)]
  exact ⟨stdNormalCDF_pos _, stdNormalCDF_lt_one _⟩

/-- `gaussianTradeOff μ` is nonincreasing on `ℝ`. -/
theorem antitone_gaussianTradeOff (μ : ℝ) : Antitone (gaussianTradeOff μ) := by
  intro α β hle
  rcases le_or_gt α 0 with hα0 | hα0
  · have hα_val : gaussianTradeOff μ α = 1 := by rw [gaussianTradeOff_def, ite_eq_left hα0]
    rw [hα_val]
    exact (gaussianTradeOff_mem_Icc μ β).2
  rcases le_or_gt 1 β with hβ1 | hβ1
  · have hβ_val : gaussianTradeOff μ β = 0 := by
      rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr (hα0.trans_le hle)), ite_eq_left hβ1]
    rw [hβ_val]
    exact (gaussianTradeOff_mem_Icc μ α).1
  rcases le_or_gt 1 α with hα1 | hα1
  · exact absurd (hα1.trans hle) (not_le.mpr hβ1)
  rcases le_or_gt β 0 with hβ0 | hβ0
  · exact absurd (hα0.trans_le hle) (not_lt.mpr hβ0)
  exact antitoneOn_gaussianTradeOff_Ioo μ ⟨hα0, hα1⟩ ⟨hβ0, hβ1⟩ hle

/-- `gaussianTradeOff μ` is nonincreasing on `[0, 1]`. -/
theorem antitoneOn_gaussianTradeOff (μ : ℝ) : AntitoneOn (gaussianTradeOff μ) (Icc (0 : ℝ) 1) :=
  (antitone_gaussianTradeOff μ).antitoneOn _

/-- **Self-inverse symmetry of `gaussianTradeOff μ`**:
for all `μ : ℝ` and `α ∈ [0, 1]`, `gaussianTradeOff μ (gaussianTradeOff μ α) = α`. -/
theorem gaussianTradeOff_comp_self (μ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff μ (gaussianTradeOff μ α) = α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp
  have hg_mem := gaussianTradeOff_mem_Ioo μ ⟨hα0, hα1⟩
  rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hg_mem.1),
    ite_eq_right (not_le.mpr hg_mem.2), gaussianTradeOff_def,
    ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1)]
  set z : ℝ := stdNormalQuantile (1 - α) - μ
  have h1 : 1 - stdNormalCDF z = stdNormalCDF (-z) := (stdNormalCDF_neg z).symm
  rw [h1, stdNormalQuantile_stdNormalCDF]
  have h2 : -z - μ = -stdNormalQuantile (1 - α) := by dsimp [z]; ring
  rw [h2, stdNormalCDF_neg, stdNormalCDF_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
  ring

/-- **Galois / involution equivalence**: `gaussianTradeOff μ α ≤ β ↔ gaussianTradeOff μ β ≤ α`
for all `α, β ∈ [0, 1]`. -/
theorem gaussianTradeOff_le_iff (μ : ℝ) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff μ α ≤ β ↔ gaussianTradeOff μ β ≤ α := by
  have fwd : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      gaussianTradeOff μ a ≤ b → gaussianTradeOff μ b ≤ a := by
    intro a b ha hb hle
    have hanti := antitone_gaussianTradeOff μ hle
    rwa [gaussianTradeOff_comp_self μ ha] at hanti
  exact ⟨fwd hα hβ, fwd hβ hα⟩

/-- Continuity of `gaussianTradeOff μ` on `[0, 1]` (via `tendsto` at endpoints from standard
normal support/CDF limits). -/
theorem continuousOn_gaussianTradeOff (μ : ℝ) :
    ContinuousOn (gaussianTradeOff μ) (Icc (0 : ℝ) 1) := by
  have hcont_Ioo : ContinuousOn (gaussianTradeOff μ) (Ioo (0 : ℝ) 1) := by
    have h1sub : MapsTo (fun α : ℝ ↦ 1 - α) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) :=
      fun _ hα ↦ ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    have hq : ContinuousOn (fun α : ℝ ↦ stdNormalCDF (stdNormalQuantile (1 - α) - μ))
        (Ioo (0 : ℝ) 1) :=
      continuous_stdNormalCDF.comp_continuousOn
        ((continuousOn_stdNormalQuantile.comp (continuous_const.sub continuous_id).continuousOn
          h1sub).sub continuousOn_const)
    refine hq.congr fun α hα ↦ ?_
    rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hα.1), ite_eq_right (not_le.mpr hα.2)]
  have htend0 : Tendsto (gaussianTradeOff μ) (𝓝[>] 0) (𝓝 1) := by
    have hq_bot : Tendsto (fun t ↦ (stdNormalQuantile t : EReal)) (𝓝[<] 1) (𝓝 ⊤) := by
      simpa [stdNormalQuantile_eq_quantile] using
        TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1
    have hlevel : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝[<] 1) := by
      have hmap := (Filter.map_subLeft_nhdsGT (c := (1 : ℝ)) (a := 0)).le
      rwa [sub_zero] at hmap
    have hq_real : Tendsto (fun α : ℝ ↦ stdNormalQuantile (1 - α) - μ) (𝓝[>] 0) atTop := by
      have h_atTop : Tendsto (fun α : ℝ ↦ stdNormalQuantile (1 - α)) (𝓝[>] 0) atTop := by
        exact EReal.tendsto_coe_nhds_top_iff.mp (hq_bot.comp hlevel)
      exact tendsto_atTop_add_const_right (𝓝[>] 0) (-μ) h_atTop
    have hcdf_top : Tendsto stdNormalCDF atTop (𝓝 1) := by
      simpa only [funext stdNormalCDF_def] using tendsto_cdf_atTop (gaussianReal 0 1)
    refine (hcdf_top.comp hq_real).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    rw [Function.comp_apply, gaussianTradeOff_def, ite_eq_right (not_le.mpr hα.1),
      ite_eq_right (not_le.mpr hα.2)]
  have htend1 : Tendsto (gaussianTradeOff μ) (𝓝[<] 1) (𝓝 0) := by
    have hq_bot : Tendsto (fun t ↦ (stdNormalQuantile t : EReal)) (𝓝[>] 0) (𝓝 ⊥) := by
      simpa [stdNormalQuantile_eq_quantile] using
        TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
    have hlevel : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
      have hmap := (Filter.map_subLeft_nhdsLT (c := (1 : ℝ)) (a := 1)).le
      rwa [sub_self] at hmap
    have hq_real : Tendsto (fun α : ℝ ↦ stdNormalQuantile (1 - α) - μ) (𝓝[<] 1) atBot := by
      have h_atBot : Tendsto (fun α : ℝ ↦ stdNormalQuantile (1 - α)) (𝓝[<] 1) atBot := by
        exact EReal.tendsto_coe_nhds_bot_iff.mp (hq_bot.comp hlevel)
      exact tendsto_atBot_add_const_right (𝓝[<] 1) (-μ) h_atBot
    have hcdf_bot : Tendsto stdNormalCDF atBot (𝓝 0) := by
      simpa only [funext stdNormalCDF_def] using tendsto_cdf_atBot (gaussianReal 0 1)
    refine (hcdf_bot.comp hq_real).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    rw [Function.comp_apply, gaussianTradeOff_def, ite_eq_right (not_le.mpr hα.1),
      ite_eq_right (not_le.mpr hα.2)]
  intro α hα
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    change Tendsto (gaussianTradeOff μ) (𝓝[Ici 0] 0) (𝓝 (gaussianTradeOff μ 0))
    rw [gaussianTradeOff_zero_level,
      show 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 by rw [← insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨by simpa using tendsto_pure_nhds (gaussianTradeOff μ) 0, htend0⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
    change Tendsto (gaussianTradeOff μ) (𝓝[Iic 1] 1) (𝓝 (gaussianTradeOff μ 1))
    rw [gaussianTradeOff_one,
      show 𝓝[Iic (1 : ℝ)] 1 = pure 1 ⊔ 𝓝[<] 1 by rw [← insert_Iio, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨by simpa using tendsto_pure_nhds (gaussianTradeOff μ) 1, htend1⟩
  exact ((hcont_Ioo.continuousAt (Ioo_mem_nhds hα0 hα1)).continuousWithinAt)

/-- **Strict monotonicity characterization of `gaussianTradeOff`**: pointwise domination on
`[0, 1]` (`gaussianTradeOff μ₂ ≤ gaussianTradeOff μ₁`) holds if and only if `μ₁ ≤ μ₂`. -/
theorem gaussianTradeOff_le_iff_le {μ₁ μ₂ : ℝ} :
    (∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff μ₂ α ≤ gaussianTradeOff μ₁ α) ↔ μ₁ ≤ μ₂ := by
  constructor
  · intro hle
    have hhalf := hle (1 / 2) ⟨by norm_num, by norm_num⟩
    have hcdf0 : stdNormalCDF 0 = 1 / 2 := by
      have h := stdNormalCDF_neg 0
      rw [neg_zero] at h
      linarith
    have hq : stdNormalQuantile (1 - (1 / 2 : ℝ)) = 0 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← hcdf0, stdNormalQuantile_stdNormalCDF]
    rw [gaussianTradeOff_def, gaussianTradeOff_def] at hhalf
    norm_num [hq] at hhalf
    have hneg := strictMono_stdNormalCDF.le_iff_le.mp hhalf
    linarith
  · intro hle α _
    rw [gaussianTradeOff_def, gaussianTradeOff_def]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact strictMono_stdNormalCDF.monotone (sub_le_sub_left hle _)

/-- **Infimum closure of `gaussianTradeOff`**: for any nonempty bounded-above family `c : ι → ℝ`,
`⨅ i, gaussianTradeOff (c i) α = gaussianTradeOff (⨆ i, c i) α` for all `α : ℝ`. -/
theorem iInf_gaussianTradeOff {ι : Type*} [Nonempty ι] {c : ι → ℝ}
    (hc : BddAbove (Set.range c)) (α : ℝ) :
    (⨅ i, gaussianTradeOff (c i) α) = gaussianTradeOff (⨆ i, c i) α := by
  rcases le_or_gt α 0 with hα0 | hα0
  · have hconst : ∀ i, gaussianTradeOff (c i) α = 1 := fun i ↦ by
      rw [gaussianTradeOff_def, ite_eq_left hα0]
    simp_rw [hconst, ciInf_const]
    rw [gaussianTradeOff_def, ite_eq_left hα0]
  rcases le_or_gt 1 α with hα1 | hα1
  · have hconst : ∀ i, gaussianTradeOff (c i) α = 0 := fun i ↦ by
      rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hα0), ite_eq_left hα1]
    simp_rw [hconst, ciInf_const]
    rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hα0), ite_eq_left hα1]
  have hval (x : ℝ) : gaussianTradeOff x α = stdNormalCDF (stdNormalQuantile (1 - α) - x) := by
    rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1)]
  simp_rw [hval]
  set z : ℝ := stdNormalQuantile (1 - α)
  set S : ℝ := ⨆ i, c i
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont : Continuous (fun x : ℝ ↦ stdNormalCDF (z - x)) :=
      continuous_stdNormalCDF.comp (continuous_const.sub continuous_id)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := S)) ε hε
    obtain ⟨y, ⟨i, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup (Set.range_nonempty c) (sub_lt_self S hδ_pos)
    have hle_S : c i ≤ S := le_ciSup hc i
    have hdist : dist (c i) S < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_S)]
      linarith
    have hbd : BddBelow (Set.range fun j : ι ↦ stdNormalCDF (z - c j)) :=
      ⟨0, by rintro _ ⟨j, rfl⟩; exact (stdNormalCDF_pos _).le⟩
    have hlt := (Real.dist_eq _ _ ▸ hδ hdist)
    have hci : stdNormalCDF (z - c i) < stdNormalCDF (z - S) + ε := by
      linarith [le_abs_self (stdNormalCDF (z - c i) - stdNormalCDF (z - S))]
    exact (ciInf_le hbd i).trans_lt hci
  · exact le_ciInf fun i ↦ strictMono_stdNormalCDF.monotone (sub_le_sub_left (le_ciSup hc i) z)

/-- **Infimum closure for nonnegative magnitudes `|c i|`**:
`⨅ i, gaussianTradeOff |c i| α = gaussianTradeOff (⨆ i, |c i|) α`. -/
theorem iInf_gaussianTradeOff_abs {ι : Type*} [Nonempty ι] {c : ι → ℝ}
    (hc : BddAbove (Set.range fun i ↦ |c i|)) (α : ℝ) :
    (⨅ i, gaussianTradeOff |c i| α) = gaussianTradeOff (⨆ i, |c i|) α :=
  iInf_gaussianTradeOff hc α

end GaussianTradeOff

/-! ### Exact Gaussian experiment trade-off theorem -/

section ExactGaussianTradeOff

private lemma gaussianReal_Ioi_eq_one_sub_stdNormalCDF {m : ℝ} {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Ioi t) =
      1 - stdNormalCDF ((t - m) / σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hmap : gaussianReal m v = (gaussianReal 0 1).map (fun x ↦ σ * x + m) := by
    have h1 : (gaussianReal 0 (1 : ℝ≥0)).map (σ * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]
    have h2 : (gaussianReal 0 v).map (· + m) = gaussianReal m v := by
      rw [gaussianReal_map_add_const m, zero_add]
    rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hpre : (fun x : ℝ ↦ σ * x + m) ⁻¹' Ioi t = Ioi ((t - m) / σ) := by
    ext x; simp only [mem_preimage, mem_Ioi, div_lt_iff₀' hσ]; constructor <;> intro h <;> linarith
  rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
    Measure.measureReal_Ioi_eq_one_sub_cdf, stdNormalCDF_def]

private lemma gaussianReal_Iic_eq_stdNormalCDF {m : ℝ} {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Iic t) =
      stdNormalCDF ((t - m) / σ) := by
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
    gaussianReal_Ioi_eq_one_sub_stdNormalCDF hσ t]
  ring

private lemma gaussianReal_Iio_eq_stdNormalCDF {m : ℝ} {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Iio t) =
      stdNormalCDF ((t - m) / σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv_ne : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (sq_pos_of_pos hσ).ne'
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv_ne
  rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton t)),
    ← gaussianReal_Iic_eq_stdNormalCDF hσ t]

/-- **Exact Gaussian trade-off theorem (canonical `(0, μ)` pair with `μ ≥ 0`)**:
for `μ ≥ 0` and `α ∈ [0, 1]`,
`tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α = gaussianTradeOff μ α`. -/
theorem tradeOff_gaussianReal_zero_one {μ α : ℝ} (hμ : 0 ≤ μ) (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α = gaussianTradeOff μ α := by
  let P₀ : Measure ℝ := gaussianReal 0 1
  let P₁ : Measure ℝ := gaussianReal μ 1
  have h1_eq : (1 : ℝ≥0) = NNReal.mk (1 ^ 2) (sq_nonneg 1) := by ext; simp
  have hP₀_Ioi : ∀ t, P₀.real (Ioi t) = 1 - stdNormalCDF t := fun t ↦ by
    have h := gaussianReal_Ioi_eq_one_sub_stdNormalCDF (m := 0) (σ := 1) zero_lt_one t
    rwa [← h1_eq, sub_zero, div_one] at h
  have hP₁_Iic : ∀ t, P₁.real (Iic t) = stdNormalCDF (t - μ) := fun t ↦ by
    have h := gaussianReal_Iic_eq_stdNormalCDF (m := μ) (σ := 1) zero_lt_one t
    rwa [← h1_eq, div_one] at h
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [tradeOff_self (gaussianReal 0 1) hα, gaussianTradeOff_zero hα]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [gaussianTradeOff_zero_level]
    have hP₁_eq : P₁ ≪ P₀ := (gaussianReal_absolutelyContinuous μ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
    have hT0 : tradeOff P₀ P₁ 0 = 1 := by
      refine le_antisymm (tradeOff_le_one P₀ P₁ 0) ?_
      have hne : ((fun φ ↦ 1 - testPower φ P₁) ''
          {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ 0}).Nonempty :=
        ⟨1 - testPower (0 : ℝ → ℝ) P₁, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
          by simp [testPower_zero_left]⟩, rfl⟩
      refine le_csInf hne ?_
      rintro _ ⟨φ, ⟨hφ, hle⟩, rfl⟩
      have h0 : testPower φ P₀ = 0 := le_antisymm hle (hφ.testPower_nonneg P₀)
      have hφ_ae0 : φ =ᵐ[P₀] 0 := by
        rw [testPower_def] at h0
        exact (integral_eq_zero_iff_of_nonneg hφ.nonneg (hφ.integrable P₀)).1 h0
      have hφ_ae1 : φ =ᵐ[P₁] 0 := hP₁_eq.ae_eq hφ_ae0
      have h1 : testPower φ P₁ = 0 := by
        rw [testPower_def]
        exact (integral_congr_ae hφ_ae1).trans (integral_zero (G := ℝ) (μ := P₁))
      linarith
    exact hT0
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp
  let t : ℝ := stdNormalQuantile (1 - α)
  let φ : ℝ → ℝ := (Ioi t).indicator 1
  have hφ_rand : IsRandomizedTest φ := isRandomizedTest_indicator_one measurableSet_Ioi
  have hφ_P₀ : testPower φ P₀ = α := by
    rw [testPower_indicator_one measurableSet_Ioi, hP₀_Ioi t]
    simp only [t, stdNormalCDF_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
    ring
  have hφ_P₁ : 1 - testPower φ P₁ = gaussianTradeOff μ α := by
    rw [testPower_indicator_one measurableSet_Ioi, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, hP₁_Iic t, gaussianTradeOff_def,
      ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1)]
    ring
  have hmp : IsMostPowerfulTest P₀ P₁ α φ := by
    rw [isMostPowerfulTest_iff]
    let k : ℝ := Real.exp (μ * t - μ ^ 2 / 2)
    have hk_nn : 0 ≤ k := (Real.exp_pos _).le
    refine ⟨hφ_rand, hφ_P₀.le, fun ψ hψ hψ_P₀ ↦ ?_⟩
    have hint_φ0 : Integrable (fun x ↦ gaussianPDFReal 0 1 x * φ x) volume := by
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero (μ := 0) (g := φ)).mp (hφ_rand.integrable P₀)
      simpa [smul_eq_mul] using h
    have hint_φ1 : Integrable (fun x ↦ gaussianPDFReal μ 1 x * φ x) volume := by
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero (μ := μ) (g := φ)).mp (hφ_rand.integrable P₁)
      simpa [smul_eq_mul] using h
    have hint_ψ0 : Integrable (fun x ↦ gaussianPDFReal 0 1 x * ψ x) volume := by
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero (μ := 0) (g := ψ)).mp (hψ.integrable P₀)
      simpa [smul_eq_mul] using h
    have hint_ψ1 : Integrable (fun x ↦ gaussianPDFReal μ 1 x * ψ x) volume := by
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero (μ := μ) (g := ψ)).mp (hψ.integrable P₁)
      simpa [smul_eq_mul] using h
    have hpow_0 (g : ℝ → ℝ) : testPower g P₀ = ∫ x, gaussianPDFReal 0 1 x * g x := by
      rw [testPower_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp [smul_eq_mul]
    have hpow_1 (g : ℝ → ℝ) : testPower g P₁ = ∫ x, gaussianPDFReal μ 1 x * g x := by
      rw [testPower_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp [smul_eq_mul]
    have hratio (x : ℝ) :
        gaussianPDFReal μ 1 x - k * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 x *
          (Real.exp (μ * x - μ ^ 2 / 2) - Real.exp (μ * t - μ ^ 2 / 2)) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, k]
      have hexp : -(x - μ) ^ 2 / 2 = -x ^ 2 / 2 + (μ * x - μ ^ 2 / 2) := by ring
      rw [hexp, Real.exp_add]
      ring
    have hpt (x : ℝ) : 0 ≤ (φ x - ψ x) * (gaussianPDFReal μ 1 x - k * gaussianPDFReal 0 1 x) := by
      rw [hratio x]
      have hg0 : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
      rcases lt_or_ge t x with htx | hxt
      · have hφ1 : φ x = 1 := by simp [φ, htx]
        have hdiff1 : 0 ≤ φ x - ψ x := by linarith [hψ.le_one x]
        have hdiff2 : 0 ≤ Real.exp (μ * x - μ ^ 2 / 2) - Real.exp (μ * t - μ ^ 2 / 2) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
        exact mul_nonneg hdiff1 (mul_nonneg hg0 hdiff2)
      · have hφ0 : φ x = 0 := by simp [φ, not_lt.mpr hxt]
        have hdiff1 : φ x - ψ x ≤ 0 := by linarith [hψ.nonneg x]
        have hdiff2 : Real.exp (μ * x - μ ^ 2 / 2) - Real.exp (μ * t - μ ^ 2 / 2) ≤ 0 :=
          sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
        exact mul_nonneg_of_nonpos_of_nonpos hdiff1 (mul_nonpos_of_nonneg_of_nonpos hg0 hdiff2)
    have hgap : ∫ x, (φ x - ψ x) * (gaussianPDFReal μ 1 x - k * gaussianPDFReal 0 1 x) =
        (testPower φ P₁ - testPower ψ P₁) - k * (testPower φ P₀ - testPower ψ P₀) := by
      have hi1 : Integrable (fun x ↦ gaussianPDFReal μ 1 x * φ x - gaussianPDFReal μ 1 x * ψ x)
          volume := hint_φ1.sub hint_ψ1
      have hi0 : Integrable (fun x ↦ gaussianPDFReal 0 1 x * φ x - gaussianPDFReal 0 1 x * ψ x)
          volume := hint_φ0.sub hint_ψ0
      have hcongr : (fun x ↦ (φ x - ψ x) * (gaussianPDFReal μ 1 x - k * gaussianPDFReal 0 1 x)) =
          fun x ↦ (gaussianPDFReal μ 1 x * φ x - gaussianPDFReal μ 1 x * ψ x) -
            k * (gaussianPDFReal 0 1 x * φ x - gaussianPDFReal 0 1 x * ψ x) := by
        ext x; ring
      rw [hcongr, integral_sub hi1 (hi0.const_mul k), integral_sub hint_φ1 hint_ψ1,
        integral_const_mul, integral_sub hint_φ0 hint_ψ0, ← hpow_1 φ, ← hpow_1 ψ,
        ← hpow_0 φ, ← hpow_0 ψ]
    have hnonneg : 0 ≤ ∫ x, (φ x - ψ x) * (gaussianPDFReal μ 1 x - k * gaussianPDFReal 0 1 x) :=
      integral_nonneg hpt
    rw [hgap] at hnonneg
    linarith [mul_nonneg hk_nn (show 0 ≤ testPower φ P₀ - testPower ψ P₀ by linarith)]
  rw [tradeOff_eq_one_sub_of_isMostPowerfulTest P₀ P₁ hmp, hφ_P₁]

/-- **Exact Gaussian trade-off theorem (general `(μ₁, μ₂, σ)` pair)**:
for any `μ₁, μ₂ : ℝ`, `σ > 0`, and `α ∈ [0, 1]`, writing `v = NNReal.mk (σ ^ 2) (sq_nonneg σ)`,
`tradeOff (gaussianReal μ₁ v) (gaussianReal μ₂ v) α = gaussianTradeOff (|μ₁ - μ₂| / σ) α`. -/
theorem tradeOff_gaussianReal_eq_gaussianTradeOff {μ₁ μ₂ σ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) α =
      gaussianTradeOff (|μ₁ - μ₂| / σ) α := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hpush (s : ℝ) (hs_sq : s ^ 2 = 1) (m : ℝ) :
      (gaussianReal m v).map (fun x ↦ s * ((x - μ₁) / σ)) =
        gaussianReal (s * ((m - μ₁) / σ)) 1 := by
    let T₁ : ℝ → ℝ := fun x ↦ x - μ₁
    let T₂ : ℝ → ℝ := fun x ↦ x / σ
    let T₃ : ℝ → ℝ := fun x ↦ s * x
    have hcomp : (fun x ↦ s * ((x - μ₁) / σ)) = T₃ ∘ T₂ ∘ T₁ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_sub_const μ₁, gaussianReal_map_div_const σ, gaussianReal_map_const_mul s]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, hs_sq, one_mul, NNReal.coe_one, v]
    field_simp [hσ.ne']
  have hinv (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (fun y : ℝ ↦ σ * (s * y) + μ₁) ∘ (fun x : ℝ ↦ s * ((x - μ₁) / σ)) = id ∧
        (fun x : ℝ ↦ s * ((x - μ₁) / σ)) ∘ (fun y : ℝ ↦ σ * (s * y) + μ₁) = id := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨funext fun x ↦ ?_, funext fun y ↦ ?_⟩
    · simp only [Function.comp_apply, id_eq]
      calc σ * (s * (s * ((x - μ₁) / σ))) + μ₁
          = σ * ((s * s) * ((x - μ₁) / σ)) + μ₁ := by ring
        _ = x := by rw [hs2, one_mul, mul_div_cancel₀ _ hσ.ne']; ring
    · simp only [Function.comp_apply, id_eq]
      calc s * ((σ * (s * y) + μ₁ - μ₁) / σ)
          = s * ((σ * (s * y)) / σ) := by ring_nf
        _ = (s * s) * y := by rw [mul_div_cancel_left₀ _ hσ.ne']; ring
        _ = y := by rw [hs2, one_mul]
  have tradeOff_map_equiv {f : ℝ → ℝ} {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hfg : g ∘ f = id)
      (Q₀ Q₁ : Measure ℝ) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] :
      tradeOff (Q₀.map f) (Q₁.map f) α = tradeOff Q₀ Q₁ α := by
    refine le_antisymm ?_ (tradeOff_le_tradeOff_map Q₀ Q₁ hf α)
    have h := tradeOff_le_tradeOff_map (Q₀.map f) (Q₁.map f) hg α
    rwa [Measure.map_map hg hf, hfg, Measure.map_id,
      Measure.map_map hg hf, hfg, Measure.map_id] at h
  rcases le_or_gt μ₁ μ₂ with hle | hlt
  · have hpush0 : (gaussianReal μ₁ v).map (fun x ↦ (1 : ℝ) * ((x - μ₁) / σ)) =
        gaussianReal 0 1 := by
      simpa using hpush 1 (by norm_num) μ₁
    have hpush1 : (gaussianReal μ₂ v).map (fun x ↦ (1 : ℝ) * ((x - μ₁) / σ)) =
        gaussianReal ((μ₂ - μ₁) / σ) 1 := by
      simpa using hpush 1 (by norm_num) μ₂
    obtain ⟨h1, _⟩ := hinv 1 (Or.inl rfl)
    have heq := tradeOff_map_equiv (f := fun x ↦ (1 : ℝ) * ((x - μ₁) / σ))
      (g := fun y ↦ σ * ((1 : ℝ) * y) + μ₁) (by fun_prop) (by fun_prop) h1
      (gaussianReal μ₁ v) (gaussianReal μ₂ v)
    rw [hpush0, hpush1,
      tradeOff_gaussianReal_zero_one (div_nonneg (sub_nonneg.mpr hle) hσ.le) hα] at heq
    have habs : |μ₁ - μ₂| = μ₂ - μ₁ := abs_sub_comm μ₁ μ₂ ▸ abs_of_nonneg (sub_nonneg.mpr hle)
    rw [habs, ← heq]
  · have hpush0 : (gaussianReal μ₁ v).map (fun x ↦ (-1 : ℝ) * ((x - μ₁) / σ)) =
        gaussianReal 0 1 := by
      simpa using hpush (-1) (by norm_num) μ₁
    have hpush1 : (gaussianReal μ₂ v).map (fun x ↦ (-1 : ℝ) * ((x - μ₁) / σ)) =
        gaussianReal (-(μ₂ - μ₁) / σ) 1 := by
      have h := hpush (-1) (by norm_num) μ₂
      rw [show (-1 : ℝ) * ((μ₂ - μ₁) / σ) = -(μ₂ - μ₁) / σ from by ring] at h
      exact h
    obtain ⟨h1, _⟩ := hinv (-1) (Or.inr rfl)
    have heq := tradeOff_map_equiv (f := fun x ↦ (-1 : ℝ) * ((x - μ₁) / σ))
      (g := fun y ↦ σ * ((-1 : ℝ) * y) + μ₁) (by fun_prop) (by fun_prop) h1
      (gaussianReal μ₁ v) (gaussianReal μ₂ v)
    have hnn : 0 ≤ -(μ₂ - μ₁) / σ := div_nonneg (by linarith) hσ.le
    rw [hpush0, hpush1, tradeOff_gaussianReal_zero_one hnn hα] at heq
    have habs : |μ₁ - μ₂| = -(μ₂ - μ₁) := by rw [abs_of_pos (sub_pos.mpr hlt)]; ring
    rw [habs, ← heq]

/-- **Convexity of `gaussianTradeOff μ` on `[0, 1]`**, inherited from `convexOn_tradeOff` via
the exact Gaussian trade-off representation `tradeOff_gaussianReal_zero_one`. -/
theorem convexOn_gaussianTradeOff {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (gaussianTradeOff μ) := by
  have hconv := convexOn_tradeOff_Icc (gaussianReal 0 1) (gaussianReal μ 1)
  refine ⟨convex_Icc 0 1, fun α hα β hβ a b ha hb hab ↦ ?_⟩
  have h1 := hconv.2 hα hβ ha hb hab
  have hcomb : a • α + b • β ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hα hβ ha hb hab
  rwa [tradeOff_gaussianReal_zero_one hμ hα, tradeOff_gaussianReal_zero_one hμ hβ,
    tradeOff_gaussianReal_zero_one hμ hcomb] at h1

/-- **Symmetry of homoscedastic Gaussian trade-off functions**:
`IsSymmetricTradeOff (gaussianReal μ₁ v) (gaussianReal μ₂ v)` on `[0, 1]` holds for all
`μ₁, μ₂ : ℝ` and `σ > 0` (`tradeOff (gaussianReal μ₁ v) (gaussianReal μ₂ v) α =
tradeOff (gaussianReal μ₂ v) (gaussianReal μ₁ v) α` for all `α ∈ [0, 1]`). -/
theorem tradeOff_gaussianReal_symm {μ₁ μ₂ σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) α =
      tradeOff (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) α := by
  rw [tradeOff_gaussianReal_eq_gaussianTradeOff hσ hα,
    tradeOff_gaussianReal_eq_gaussianTradeOff hσ hα, abs_sub_comm]

/-- **Exact total variation distance between `gaussianReal 0 1` and `gaussianReal μ 1`**:
under Mathlib's total-variation normalization (`tvDist ∈ [0, 2]`),
`tvDist (gaussianReal 0 1) (gaussianReal μ 1) = 2 * (2 * stdNormalCDF (|μ| / 2) - 1)`. -/
theorem tvDist_gaussianReal_zero_one (μ : ℝ) :
    tvDist (gaussianReal 0 1) (gaussianReal μ 1) = 2 * (2 * stdNormalCDF (|μ| / 2) - 1) := by
  let m : ℝ := |μ|
  have hm : 0 ≤ m := abs_nonneg μ
  let f : ℝ → ℝ := fun z ↦ stdNormalCDF z - stdNormalCDF (z - m)
  have hf_deriv : ∀ z : ℝ,
      HasDerivAt f (gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 (z - m)) z := fun z ↦ by
    have h1 : HasDerivAt stdNormalCDF (gaussianPDFReal 0 1 z) z := by
      simpa only [funext stdNormalCDF_def] using
        TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
    have h2 : HasDerivAt (fun x : ℝ ↦ stdNormalCDF (x - m))
        (gaussianPDFReal 0 1 (z - m)) z := by
      simpa only [funext stdNormalCDF_def] using
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (z - m)).comp_sub_const z m
    exact h1.sub h2
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_deriv z).differentiableAt
  have hf_mono : MonotoneOn f (Iic (m / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (m / 2)) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun z hz ↦ ?_
    rw [(hf_deriv z).deriv]
    have hz' : z ≤ m / 2 := (interior_subset hz : z ≤ m / 2)
    have hsq : z ^ 2 ≤ (z - m) ^ 2 := by nlinarith
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, sub_nonneg]
    gcongr
  have hf_anti : AntitoneOn f (Ici (m / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (m / 2)) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun z hz ↦ ?_
    rw [(hf_deriv z).deriv]
    have hz' : m / 2 ≤ z := (interior_subset hz : m / 2 ≤ z)
    have hsq : (z - m) ^ 2 ≤ z ^ 2 := by nlinarith
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, sub_nonpos]
    gcongr
  have hf_max : ∀ z : ℝ, f z ≤ 2 * stdNormalCDF (m / 2) - 1 := by
    intro z
    have hfm : f (m / 2) = 2 * stdNormalCDF (m / 2) - 1 := by
      dsimp [f]
      rw [show m / 2 - m = -(m / 2) by ring, stdNormalCDF_neg]
      ring
    rw [← hfm]
    rcases le_total z (m / 2) with hz | hz
    · exact hf_mono hz (mem_Iic.mpr le_rfl) hz
    · exact hf_anti (mem_Ici.mpr le_rfl) hz hz
  have hcdf0 : stdNormalCDF 0 = 1 / 2 := by
    have h := stdNormalCDF_neg 0
    rw [neg_zero] at h
    linarith
  have hnonneg : 0 ≤ 2 * stdNormalCDF (m / 2) - 1 := by
    have h := strictMono_stdNormalCDF.monotone (show (0 : ℝ) ≤ m / 2 by positivity)
    linarith
  have htv := tvDist_eq_two_mul_sSup_sub_tradeOff (gaussianReal 0 1) (gaussianReal μ 1)
  have hsup : sSup ((fun α ↦ 1 - α - tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α) ''
      Icc 0 1) = 2 * stdNormalCDF (m / 2) - 1 := by
    have hne : ((fun α ↦ 1 - α - tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α) ''
        Icc 0 1).Nonempty :=
      ⟨1 - 0 - tradeOff (gaussianReal 0 1) (gaussianReal μ 1) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    refine le_antisymm (csSup_le hne ?_) ?_
    · rintro _ ⟨α, hα, rfl⟩
      dsimp only
      have htr : tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α = gaussianTradeOff m α := by
        simpa [m] using tradeOff_gaussianReal_eq_gaussianTradeOff (μ₁ := 0) (μ₂ := μ)
          zero_lt_one hα
      rw [htr]
      rcases eq_or_lt_of_le hα.1 with rfl | hα0
      · simpa using hnonneg
      rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · simpa using hnonneg
      rw [gaussianTradeOff_def, ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1)]
      have h1a : 1 - α = stdNormalCDF (stdNormalQuantile (1 - α)) :=
        (stdNormalCDF_stdNormalQuantile (sub_pos.mpr hα1) (sub_lt_self 1 hα0)).symm
      nth_rw 1 [h1a]
      exact hf_max (stdNormalQuantile (1 - α))
    · have hbdd : BddAbove ((fun α ↦ 1 - α -
          tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α) '' Icc 0 1) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨α, hα, rfl⟩
        linarith [hα.1, tradeOff_nonneg (gaussianReal 0 1) (gaussianReal μ 1) α]
      let α₀ : ℝ := 1 - stdNormalCDF (m / 2)
      have hα₀_mem : α₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨sub_pos.mpr (stdNormalCDF_lt_one _), sub_lt_self 1 (stdNormalCDF_pos _)⟩
      have hα₀_Icc : α₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hα₀_mem
      refine le_trans ?_ (le_csSup hbdd ⟨α₀, hα₀_Icc, rfl⟩)
      dsimp only
      have htr : tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α₀ = gaussianTradeOff m α₀ := by
        simpa [m] using tradeOff_gaussianReal_eq_gaussianTradeOff (μ₁ := 0) (μ₂ := μ)
          zero_lt_one hα₀_Icc
      rw [htr, gaussianTradeOff_def, ite_eq_right (not_le.mpr hα₀_mem.1),
        ite_eq_right (not_le.mpr hα₀_mem.2)]
      have hq : stdNormalQuantile (1 - α₀) = m / 2 := by
        dsimp [α₀]
        rw [sub_sub_cancel, stdNormalQuantile_stdNormalCDF]
      rw [hq, show m / 2 - m = -(m / 2) by ring, stdNormalCDF_neg]
      dsimp [α₀]
      ring_nf
      exact le_rfl
  rw [htv, hsup]

/-- **Statistical total variation distance (`tvDist / 2`) between `gaussianReal 0 1` and
`gaussianReal μ 1`**: `tvDist (gaussianReal 0 1) (gaussianReal μ 1) / 2 =
2 * stdNormalCDF (|μ| / 2) - 1`. -/
theorem half_tvDist_gaussianReal_zero_one (μ : ℝ) :
    tvDist (gaussianReal 0 1) (gaussianReal μ 1) / 2 = 2 * stdNormalCDF (|μ| / 2) - 1 := by
  rw [tvDist_gaussianReal_zero_one]
  ring

end ExactGaussianTradeOff

/-! ### Gaussian mechanism privacy, monotonicity, post-processing, and witness -/

section GaussianMechanism

/-- Monotonicity of `gaussianTradeOff` in the privacy budget `μ`: smaller `μ` gives larger
trade-off function (stronger privacy). -/
lemma gaussianTradeOff_le_gaussianTradeOff_of_le {μ₁ μ₂ : ℝ} (hle : μ₁ ≤ μ₂) (α : ℝ) :
    gaussianTradeOff μ₂ α ≤ gaussianTradeOff μ₁ α := by
  rw [gaussianTradeOff_def, gaussianTradeOff_def]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact strictMono_stdNormalCDF.monotone (sub_le_sub_left hle _)

/-- Monotonicity of `IsGaussianDP`: if `μ₁ ≤ μ₂`, then `μ₁`-GDP implies `μ₂`-GDP. -/
theorem isGaussianDP_mono {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {μ₁ μ₂ : ℝ} (hle : μ₁ ≤ μ₂) {M : D → Measure Y}
    (hM : IsGaussianDP Adj μ₁ M) : IsGaussianDP Adj μ₂ M :=
  hM.mono fun α _ ↦ gaussianTradeOff_le_gaussianTradeOff_of_le hle α

/-- Post-processing invariance of `IsGaussianDP` under Markov kernels. -/
theorem isGaussianDP_postProcess {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {μ : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsGaussianDP Adj μ M) (K : Kernel Y Z) [IsMarkovKernel K] :
    IsGaussianDP Adj μ (fun d ↦ K ∘ₘ M d) :=
  hM.postProcess K

/-- Post-processing invariance of `IsGaussianDP` under measurable maps. -/
theorem isGaussianDP_map {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {μ : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : IsGaussianDP Adj μ M) {T : Y → Z} (hT : Measurable T) :
    IsGaussianDP Adj μ (fun d ↦ (M d).map T) :=
  hM.map hT

/-- **Privacy of the Gaussian mechanism**: if a deterministic query `q : D → ℝ` has global
sensitivity at most `Δ` under `Adj` (meaning `|q d - q d'| ≤ Δ` whenever `Adj d d'`), then the
additive Gaussian mechanism `d ↦ gaussianReal (q d) (NNReal.mk (σ^2) (sq_nonneg σ))` with
noise scale `σ > 0` satisfies `(Δ / σ)`-Gaussian differential privacy. -/
theorem isGaussianDP_gaussianMechanism {D : Type*} {Adj : D → D → Prop}
    {q : D → ℝ} {Δ σ : ℝ} (hσ : 0 < σ)
    (hΔ : ∀ d d', Adj d d' → |q d - q d'| ≤ Δ) :
    IsGaussianDP Adj (Δ / σ)
      (fun d ↦ gaussianReal (q d) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  intro d d' hAdj α hα
  rw [tradeOff_gaussianReal_eq_gaussianTradeOff hσ hα]
  exact gaussianTradeOff_le_gaussianTradeOff_of_le
    (div_le_div_of_nonneg_right (hΔ d d' hAdj) hσ.le) α

/-- **Sharpness / non-vacuity witness on `Bool`**: the trivial noiseless mechanism
`b ↦ Measure.dirac b` on `Bool` (with `Adj b b' ↔ b ≠ b'`) is NOT `μ`-GDP for any `μ : ℝ`,
because `tradeOff (dirac false) (dirac true) 0 = 0 < 1 = gaussianTradeOff μ 0`. -/
theorem exists_not_isGaussianDP_bool (μ : ℝ) :
    ¬ IsGaussianDP (fun b b' : Bool ↦ b ≠ b') μ (fun b ↦ Measure.dirac b) := by
  intro hgdp
  have h0 := hgdp false true Bool.false_ne_true 0 ⟨le_rfl, zero_le_one⟩
  rw [gaussianTradeOff_zero_level] at h0
  have hdir : tradeOff (Measure.dirac false) (Measure.dirac true) 0 = 0 := by
    refine le_antisymm ?_ (tradeOff_nonneg _ _ 0)
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hφ_rand : IsRandomizedTest φ := by
      rw [isRandomizedTest_iff]
      exact ⟨Measurable.of_discrete, fun b ↦ by cases b <;> simp [φ]⟩
    have hφ_P₀ : testPower φ (Measure.dirac false) ≤ 0 := by
      rw [testPower_def, integral_dirac]
      simp [φ]
    have hle := tradeOff_le_one_sub_testPower (Measure.dirac false) (Measure.dirac true)
      hφ_rand hφ_P₀
    rw [testPower_def, integral_dirac] at hle
    simpa [φ] using hle
  linarith

end GaussianMechanism

end ProbabilityTheory
