module

public import PaperLib.Statistics.ExponentialFamily.SingleParameter

/-!
# Chernoff Information Index and Order-Reversal Minimization for 1D Exponential Families

Weighted midpoint, weighted Chernoff information index, and Kullback–Leibler ratio for canonical
single-parameter exponential families (SPEFs) on $\mathbb{R}$, building on
`PaperLib.Statistics.ExponentialFamily.SingleParameter`.

All results are proved under standard Lean axioms.

## Main declarations

- Weighted midpoint: `ProbabilityTheory.spefWeightedMidpoint`,
  `ProbabilityTheory.spefWeightedMidpoint_comm`, `ProbabilityTheory.spefWeightedMidpoint_self`,
  `ProbabilityTheory.spefWeightedMidpoint_zero_left`,
  `ProbabilityTheory.spefWeightedMidpoint_zero_right`,
  `ProbabilityTheory.spefWeightedMidpoint_smul`, `ProbabilityTheory.spefWeightedMidpoint_mem_Ioo`,
  `ProbabilityTheory.spefWeightedMidpoint_mem_Icc`,
  `ProbabilityTheory.spefWeightedMidpoint_mem_spefMeanDomain`,
  `ProbabilityTheory.hasDerivAt_spefWeightedMidpoint_left`,
  `ProbabilityTheory.hasDerivAt_spefWeightedMidpoint_right`,
  `ProbabilityTheory.strictMonoOn_spefWeightedMidpoint_left`,
  `ProbabilityTheory.strictAntiOn_spefWeightedMidpoint_left`,
  `ProbabilityTheory.strictAntiOn_spefWeightedMidpoint_right`,
  `ProbabilityTheory.strictMonoOn_spefWeightedMidpoint_right`.
- Weighted Chernoff index and KL ratio: `ProbabilityTheory.spefChernoffIndex`,
  `ProbabilityTheory.spefChernoffIndex_comm`, `ProbabilityTheory.spefChernoffIndex_self`,
  `ProbabilityTheory.spefChernoffIndex_zero_left`,
  `ProbabilityTheory.spefChernoffIndex_zero_right`, `ProbabilityTheory.spefChernoffIndex_smul`,
  `ProbabilityTheory.spefChernoffIndex_nonneg`, `ProbabilityTheory.spefChernoffIndex_pos_iff`,
  `ProbabilityTheory.spefKLRatio`, `ProbabilityTheory.spefKLRatio_smul`,
  `ProbabilityTheory.spefKLRatio_pos`.
- Variational minimization and order-reversal infima:
  `ProbabilityTheory.weighted_spefKL_gt_spefChernoffIndex`,
  `ProbabilityTheory.weighted_spefKL_ge_spefChernoffIndex`,
  `ProbabilityTheory.isMinOn_weighted_spefKL_weightedMidpoint`,
  `ProbabilityTheory.eq_spefWeightedMidpoint_of_isMinOn_weighted_spefKL`,
  `ProbabilityTheory.spefChernoffIndex_le_weighted_spefKL_of_le`,
  `ProbabilityTheory.sInf_weighted_spefKL_of_lt_eq_spefChernoffIndex`,
  `ProbabilityTheory.sInf_weighted_spefKL_of_le_eq_spefChernoffIndex`.
- Envelope derivatives, monotonicity, and concavity:
  `ProbabilityTheory.hasDerivAt_spefChernoffIndex_left`,
  `ProbabilityTheory.hasDerivAt_spefChernoffIndex_right`,
  `ProbabilityTheory.strictMonoOn_spefChernoffIndex_left`,
  `ProbabilityTheory.strictMonoOn_spefChernoffIndex_right`,
  `ProbabilityTheory.strictAntiOn_spefKLRatio_left`,
  `ProbabilityTheory.strictMonoOn_spefKLRatio_right`,
  `ProbabilityTheory.tendsto_spefKLRatio_left_zero_atTop`,
  `ProbabilityTheory.concaveOn_spefChernoffIndex`,
  `ProbabilityTheory.concaveOn_spefChernoffIndex_pos`.
- Unit-variance Gaussian location witness: `ProbabilityTheory.spefChernoffIndex_gaussianLoc`,
  `ProbabilityTheory.spefKLRatio_gaussianLoc`.
-/

public section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Weighted midpoint, Chernoff index, and KL ratio -/

section CoreDefinitions

/-- Weighted mean midpoint `(w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)` of two mean parameters `μ₁`, `μ₂`
with weights `w₁`, `w₂`. -/
noncomputable def spefWeightedMidpoint (μ₁ μ₂ w₁ w₂ : ℝ) : ℝ :=
  (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)

lemma spefWeightedMidpoint_def :
    spefWeightedMidpoint = fun μ₁ μ₂ w₁ w₂ ↦ (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) := by rfl

@[simp, grind =]
lemma spefWeightedMidpoint_apply (μ₁ μ₂ w₁ w₂ : ℝ) :
    spefWeightedMidpoint μ₁ μ₂ w₁ w₂ = (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) := by rfl

/-- Symmetry of `spefWeightedMidpoint` under swapping both means and weights. -/
lemma spefWeightedMidpoint_comm (μ₁ μ₂ w₁ w₂ : ℝ) :
    spefWeightedMidpoint μ₁ μ₂ w₁ w₂ = spefWeightedMidpoint μ₂ μ₁ w₂ w₁ := by
  simp only [spefWeightedMidpoint_apply]
  ring

/-- Idempotence of `spefWeightedMidpoint` on equal means when `w₁ + w₂ ≠ 0`. -/
lemma spefWeightedMidpoint_self (μ w₁ w₂ : ℝ) (hw : w₁ + w₂ ≠ 0) :
    spefWeightedMidpoint μ μ w₁ w₂ = μ := by
  rw [spefWeightedMidpoint_apply, ← add_mul, mul_div_cancel_left₀ _ hw]

/-- Left boundary specialization of `spefWeightedMidpoint` at `w₁ = 0` when `w₂ ≠ 0`. -/
lemma spefWeightedMidpoint_zero_left (μ₁ μ₂ w₂ : ℝ) (hw₂ : w₂ ≠ 0) :
    spefWeightedMidpoint μ₁ μ₂ 0 w₂ = μ₂ := by
  rw [spefWeightedMidpoint_apply, zero_mul, zero_add, zero_add, mul_div_cancel_left₀ _ hw₂]

/-- Right boundary specialization of `spefWeightedMidpoint` at `w₂ = 0` when `w₁ ≠ 0`. -/
lemma spefWeightedMidpoint_zero_right (μ₁ μ₂ w₁ : ℝ) (hw₁ : w₁ ≠ 0) :
    spefWeightedMidpoint μ₁ μ₂ w₁ 0 = μ₁ := by
  rw [spefWeightedMidpoint_comm, spefWeightedMidpoint_zero_left _ _ _ hw₁]

/-- Scale invariance of `spefWeightedMidpoint` under nonzero rescaling of the weights. -/
lemma spefWeightedMidpoint_smul (μ₁ μ₂ w₁ w₂ c : ℝ) (hc : c ≠ 0) :
    spefWeightedMidpoint μ₁ μ₂ (c * w₁) (c * w₂) = spefWeightedMidpoint μ₁ μ₂ w₁ w₂ := by
  simp only [spefWeightedMidpoint_apply]
  rw [show c * w₁ * μ₁ + c * w₂ * μ₂ = c * (w₁ * μ₁ + w₂ * μ₂) by ring,
    show c * w₁ + c * w₂ = c * (w₁ + w₂) by ring, mul_div_mul_left _ _ hc]

/-- When `0 < w₁`, `0 < w₂`, and `μ₂ < μ₁`, the weighted midpoint lies strictly between `μ₂`
and `μ₁`. -/
lemma spefWeightedMidpoint_mem_Ioo {μ₁ μ₂ w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hμ : μ₂ < μ₁) : spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ∈ Set.Ioo μ₂ μ₁ := by
  have hw : 0 < w₁ + w₂ := add_pos hw₁ hw₂
  rw [Set.mem_Ioo, spefWeightedMidpoint_apply, lt_div_iff₀ hw, div_lt_iff₀ hw]
  exact ⟨by nlinarith, by nlinarith⟩

/-- When `0 ≤ w₁`, `0 ≤ w₂`, `0 < w₁ + w₂`, and `μ₂ ≤ μ₁`, the weighted midpoint lies in the
closed interval `[μ₂, μ₁]`. -/
lemma spefWeightedMidpoint_mem_Icc {μ₁ μ₂ w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : 0 < w₁ + w₂) (hμ : μ₂ ≤ μ₁) :
    spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ∈ Set.Icc μ₂ μ₁ := by
  rw [Set.mem_Icc, spefWeightedMidpoint_apply, le_div_iff₀ hw, div_le_iff₀ hw]
  exact ⟨by nlinarith, by nlinarith⟩

/-- When `Θ` is open and convex and `μ₁, μ₂ ∈ spefMeanDomain ν a Θ`, the weighted midpoint with
nonnegative weights summing to a positive value belongs to `spefMeanDomain ν a Θ`. -/
theorem spefWeightedMidpoint_mem_spefMeanDomain {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {μ₁ μ₂ w₁ w₂ : ℝ}
    (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : 0 < w₁ + w₂) :
    spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ∈ spefMeanDomain ν a Θ := by
  have hconv := convex_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
  have hu : 0 ≤ w₁ / (w₁ + w₂) := div_nonneg hw₁ hw.le
  have hv : 0 ≤ w₂ / (w₁ + w₂) := div_nonneg hw₂ hw.le
  have huv : w₁ / (w₁ + w₂) + w₂ / (w₁ + w₂) = 1 := by
    rw [← add_div, div_self hw.ne']
  have hmem := hconv hμ₁ hμ₂ hu hv huv
  simpa only [smul_eq_mul, spefWeightedMidpoint_apply, div_mul_eq_mul_div, ← add_div] using hmem

/-- Derivative of `t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂` at `w₁` when `w₁ + w₂ ≠ 0`. -/
lemma hasDerivAt_spefWeightedMidpoint_left {μ₁ μ₂ w₁ w₂ : ℝ} (hw : w₁ + w₂ ≠ 0) :
    HasDerivAt (fun t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂)
      (w₂ * (μ₁ - μ₂) / (w₁ + w₂) ^ 2) w₁ := by
  have hf : HasDerivAt (fun t : ℝ ↦ t * μ₁ + w₂ * μ₂) μ₁ w₁ := by
    simpa using ((hasDerivAt_id w₁).mul_const μ₁).add_const (w₂ * μ₂)
  have hg : HasDerivAt (fun t : ℝ ↦ t + w₂) 1 w₁ := (hasDerivAt_id w₁).add_const w₂
  have hdiv := hf.div hg hw
  have h_eq : (fun t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂) =
      fun t ↦ (t * μ₁ + w₂ * μ₂) / (t + w₂) :=
    funext fun t ↦ spefWeightedMidpoint_apply μ₁ μ₂ t w₂
  rw [h_eq]
  refine hdiv.congr_deriv ?_
  ring

/-- Derivative of `t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t` at `w₂` when `w₁ + w₂ ≠ 0`. -/
lemma hasDerivAt_spefWeightedMidpoint_right {μ₁ μ₂ w₁ w₂ : ℝ} (hw : w₁ + w₂ ≠ 0) :
    HasDerivAt (fun t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t)
      (w₁ * (μ₂ - μ₁) / (w₁ + w₂) ^ 2) w₂ := by
  have h_eq : (fun t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t) =
      fun t ↦ spefWeightedMidpoint μ₂ μ₁ t w₁ :=
    funext fun t ↦ spefWeightedMidpoint_comm μ₁ μ₂ w₁ t
  rw [h_eq]
  simpa only [add_comm w₂ w₁] using
    hasDerivAt_spefWeightedMidpoint_left (μ₁ := μ₂) (μ₂ := μ₁) (w₁ := w₂) (w₂ := w₁)
      (by rwa [add_comm])

private lemma spefWeightedMidpoint_sub_left (μ₁ μ₂ w₂ t₁ t₂ : ℝ)
    (h₁ : t₁ + w₂ ≠ 0) (h₂ : t₂ + w₂ ≠ 0) :
    spefWeightedMidpoint μ₁ μ₂ t₂ w₂ - spefWeightedMidpoint μ₁ μ₂ t₁ w₂ =
      (t₂ - t₁) * w₂ * (μ₁ - μ₂) / ((t₂ + w₂) * (t₁ + w₂)) := by
  simp only [spefWeightedMidpoint_apply]
  field_simp [h₁, h₂]
  ring

/-- When `0 < w₂` and `μ₂ < μ₁`, `t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂` is strictly increasing on
`Set.Ici 0`. -/
lemma strictMonoOn_spefWeightedMidpoint_left {μ₁ μ₂ w₂ : ℝ} (hw₂ : 0 < w₂) (hμ : μ₂ < μ₁) :
    StrictMonoOn (fun t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h₁ : t₁ + w₂ ≠ 0 := by linarith [Set.mem_Ici.mp ht₁]
  have h₂ : t₂ + w₂ ≠ 0 := by linarith [Set.mem_Ici.mp ht₂]
  rw [← sub_pos, spefWeightedMidpoint_sub_left _ _ _ _ _ h₁ h₂]
  have hden : 0 < (t₂ + w₂) * (t₁ + w₂) :=
    mul_pos (by linarith [Set.mem_Ici.mp ht₂]) (by linarith [Set.mem_Ici.mp ht₁])
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hlt) hw₂) (sub_pos.mpr hμ)) hden

/-- When `0 < w₂` and `μ₁ < μ₂`, `t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂` is strictly decreasing on
`Set.Ici 0`. -/
lemma strictAntiOn_spefWeightedMidpoint_left {μ₁ μ₂ w₂ : ℝ} (hw₂ : 0 < w₂) (hμ : μ₁ < μ₂) :
    StrictAntiOn (fun t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h₁ : t₁ + w₂ ≠ 0 := by linarith [Set.mem_Ici.mp ht₁]
  have h₂ : t₂ + w₂ ≠ 0 := by linarith [Set.mem_Ici.mp ht₂]
  rw [← sub_pos, spefWeightedMidpoint_sub_left _ _ _ _ _ h₂ h₁]
  have hden : 0 < (t₁ + w₂) * (t₂ + w₂) :=
    mul_pos (by linarith [Set.mem_Ici.mp ht₁]) (by linarith [Set.mem_Ici.mp ht₂])
  rw [show (t₁ - t₂) * w₂ * (μ₁ - μ₂) = (t₂ - t₁) * w₂ * (μ₂ - μ₁) by ring]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hlt) hw₂) (sub_pos.mpr hμ)) hden

/-- When `0 < w₁` and `μ₂ < μ₁`, `t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t` is strictly decreasing on
`Set.Ici 0`. -/
lemma strictAntiOn_spefWeightedMidpoint_right {μ₁ μ₂ w₁ : ℝ} (hw₁ : 0 < w₁) (hμ : μ₂ < μ₁) :
    StrictAntiOn (fun t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [spefWeightedMidpoint_comm μ₁ μ₂ w₁ t₂, spefWeightedMidpoint_comm μ₁ μ₂ w₁ t₁]
  exact strictAntiOn_spefWeightedMidpoint_left hw₁ hμ ht₁ ht₂ hlt

/-- When `0 < w₁` and `μ₁ < μ₂`, `t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t` is strictly increasing on
`Set.Ici 0`. -/
lemma strictMonoOn_spefWeightedMidpoint_right {μ₁ μ₂ w₁ : ℝ} (hw₁ : 0 < w₁) (hμ : μ₁ < μ₂) :
    StrictMonoOn (fun t ↦ spefWeightedMidpoint μ₁ μ₂ w₁ t) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [spefWeightedMidpoint_comm μ₁ μ₂ w₁ t₁, spefWeightedMidpoint_comm μ₁ μ₂ w₁ t₂]
  exact strictMonoOn_spefWeightedMidpoint_left hw₁ hμ ht₁ ht₂ hlt

/-- Weighted Chernoff information index
`w₁ * spefKL ν a Θ μ₁ x* + w₂ * spefKL ν a Θ μ₂ x*` where
`x* = spefWeightedMidpoint μ₁ μ₂ w₁ w₂`. -/
noncomputable def spefChernoffIndex (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ w₂ : ℝ) : ℝ :=
  w₁ * spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) +
    w₂ * spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂)

lemma spefChernoffIndex_def (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    spefChernoffIndex ν a Θ = fun μ₁ μ₂ w₁ w₂ ↦
      w₁ * spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) +
        w₂ * spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) := by rfl

lemma spefChernoffIndex_apply (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ w₂ : ℝ) :
    spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ =
      w₁ * spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) +
        w₂ * spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) := by rfl

/-- Symmetry of `spefChernoffIndex` under swapping `(μ₁, w₁)` and `(μ₂, w₂)`. -/
lemma spefChernoffIndex_comm (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ w₂ : ℝ) :
    spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ = spefChernoffIndex ν a Θ μ₂ μ₁ w₂ w₁ := by
  simp only [spefChernoffIndex_apply, spefWeightedMidpoint_comm]
  ring

/-- `spefChernoffIndex ν a Θ μ μ w₁ w₂ = 0`. -/
@[simp]
lemma spefChernoffIndex_self (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ w₁ w₂ : ℝ) :
    spefChernoffIndex ν a Θ μ μ w₁ w₂ = 0 := by
  by_cases hw : w₁ + w₂ = 0
  · rw [spefChernoffIndex_apply, ← add_mul, hw, zero_mul]
  · simp only [spefChernoffIndex_apply, spefWeightedMidpoint_self μ w₁ w₂ hw, spefKL_self,
      mul_zero, add_zero]

/-- Left zero-weight boundary evaluation `spefChernoffIndex ν a Θ μ₁ μ₂ 0 w₂ = 0`. -/
@[simp]
lemma spefChernoffIndex_zero_left (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₂ : ℝ) : spefChernoffIndex ν a Θ μ₁ μ₂ 0 w₂ = 0 := by
  by_cases hw : w₂ = 0
  · simp [spefChernoffIndex_apply, hw]
  · rw [spefChernoffIndex_apply, spefWeightedMidpoint_zero_left μ₁ μ₂ w₂ hw,
      zero_mul, zero_add, spefKL_self, mul_zero]

/-- Right zero-weight boundary evaluation `spefChernoffIndex ν a Θ μ₁ μ₂ w₁ 0 = 0`. -/
@[simp]
lemma spefChernoffIndex_zero_right (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ : ℝ) : spefChernoffIndex ν a Θ μ₁ μ₂ w₁ 0 = 0 := by
  rw [spefChernoffIndex_comm, spefChernoffIndex_zero_left]

/-- Positive homogeneity of `spefChernoffIndex` in the weight pair `(w₁, w₂)`. -/
lemma spefChernoffIndex_smul (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ w₂ c : ℝ) :
    spefChernoffIndex ν a Θ μ₁ μ₂ (c * w₁) (c * w₂) =
      c * spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by
  by_cases hc : c = 0
  · simp [hc, spefChernoffIndex_apply]
  · simp only [spefChernoffIndex_apply, spefWeightedMidpoint_smul μ₁ μ₂ w₁ w₂ c hc]
    ring

/-- Nonnegativity of `spefChernoffIndex` on `spefMeanDomain ν a Θ` for nonnegative weights. -/
theorem spefChernoffIndex_nonneg {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {μ₁ μ₂ w₁ w₂ : ℝ}
    (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    0 ≤ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by
  by_cases hw : w₁ + w₂ = 0
  · have h₁ : w₁ = 0 := by linarith
    simp [h₁, show w₂ = 0 by linarith]
  · have hw_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hw)
    have hx := spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
      hμ₁ hμ₂ hw₁ hw₂ hw_pos
    rw [spefChernoffIndex_apply]
    exact add_nonneg
      (mul_nonneg hw₁ (spefKL_nonneg ha_meas ha_nn hΘ_open hΘ_sub hμ₁ hx))
      (mul_nonneg hw₂ (spefKL_nonneg ha_meas ha_nn hΘ_open hΘ_sub hμ₂ hx))

private lemma spefWeightedMidpoint_ne_left {μ₁ μ₂ w₁ w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (hw : w₁ + w₂ ≠ 0) (hμ : μ₁ ≠ μ₂) : spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ≠ μ₁ := by
  intro heq
  rw [spefWeightedMidpoint_apply, div_eq_iff hw] at heq
  have hmul : w₂ * (μ₂ - μ₁) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · exact hw₂ h
  · exact hμ (sub_eq_zero.mp h).symm

private lemma spefWeightedMidpoint_ne_right {μ₁ μ₂ w₁ w₂ : ℝ} (hw₁ : w₁ ≠ 0)
    (hw : w₁ + w₂ ≠ 0) (hμ : μ₁ ≠ μ₂) : spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ≠ μ₂ := by
  rw [spefWeightedMidpoint_comm]
  exact spefWeightedMidpoint_ne_left hw₁ (by rwa [add_comm]) hμ.symm

/-- Strict positivity characterization of `spefChernoffIndex` for positive weights on a minimal
open convex SPEF: `0 < spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ↔ μ₁ ≠ μ₂`. -/
theorem spefChernoffIndex_pos_iff {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    0 < spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ↔ μ₁ ≠ μ₂ := by
  constructor
  · intro hpos heq
    subst heq
    simp at hpos
  · intro hne
    have hw_pos : 0 < w₁ + w₂ := add_pos hw₁ hw₂
    have hx := spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
      hμ₁ hμ₂ hw₁.le hw₂.le hw_pos
    have hx_ne₁ : spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ≠ μ₁ :=
      spefWeightedMidpoint_ne_left hw₂.ne' hw_pos.ne' hne
    have hx_ne₂ : spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ≠ μ₂ :=
      spefWeightedMidpoint_ne_right hw₁.ne' hw_pos.ne' hne
    have hkl₁ : 0 < spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) :=
      (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hx).mpr hx_ne₁.symm
    have hkl₂ : 0 < spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) :=
      (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hx).mpr hx_ne₂.symm
    rw [spefChernoffIndex_apply]
    exact add_pos (mul_pos hw₁ hkl₁) (mul_pos hw₂ hkl₂)

/-- Ratio `spefKL ν a Θ μ₁ x* / spefKL ν a Θ μ₂ x*` of the two KL terms at the weighted
midpoint `x* = spefWeightedMidpoint μ₁ μ₂ w₁ w₂`. -/
noncomputable def spefKLRatio (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ w₂ : ℝ) : ℝ :=
  spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) /
    spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂)

lemma spefKLRatio_def (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    spefKLRatio ν a Θ = fun μ₁ μ₂ w₁ w₂ ↦
      spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) /
        spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) := by rfl

lemma spefKLRatio_apply (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ₁ μ₂ w₁ w₂ : ℝ) :
    spefKLRatio ν a Θ μ₁ μ₂ w₁ w₂ =
      spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) /
        spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) := by rfl

/-- Scale invariance of `spefKLRatio` under nonzero rescaling of the weights. -/
lemma spefKLRatio_smul (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ)
    (μ₁ μ₂ w₁ w₂ c : ℝ) (hc : c ≠ 0) :
    spefKLRatio ν a Θ μ₁ μ₂ (c * w₁) (c * w₂) = spefKLRatio ν a Θ μ₁ μ₂ w₁ w₂ := by
  simp only [spefKLRatio_apply, spefWeightedMidpoint_smul μ₁ μ₂ w₁ w₂ c hc]

/-- Positivity of `spefKLRatio` for positive weights and distinct means `μ₁ ≠ μ₂`. -/
theorem spefKLRatio_pos {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hne : μ₁ ≠ μ₂) :
    0 < spefKLRatio ν a Θ μ₁ μ₂ w₁ w₂ := by
  have hw_pos : 0 < w₁ + w₂ := add_pos hw₁ hw₂
  have hx := spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
    hμ₁ hμ₂ hw₁.le hw₂.le hw_pos
  have hkl₁ : 0 < spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) :=
    (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hx).mpr
      (spefWeightedMidpoint_ne_left hw₂.ne' hw_pos.ne' hne).symm
  have hkl₂ : 0 < spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) :=
    (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hx).mpr
      (spefWeightedMidpoint_ne_right hw₁.ne' hw_pos.ne' hne).symm
  rw [spefKLRatio_apply]
  exact div_pos hkl₁ hkl₂

end CoreDefinitions

/-! ### Variational minimization and order-reversal infima -/

section VariationalAndInfima

private lemma hasDerivAt_weighted_spefKL {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (w₁ w₂ : ℝ) {x : ℝ} (hx : x ∈ spefMeanDomain ν a Θ) :
    HasDerivAt (fun y ↦ w₁ * spefKL ν a Θ μ₁ y + w₂ * spefKL ν a Θ μ₂ y)
      ((w₁ * (x - μ₁) + w₂ * (x - μ₂)) / spefVar ν a (spefThetaOfMean ν a Θ x)) x := by
  have hd₁ := (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hx).const_mul w₁
  have hd₂ := (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hx).const_mul w₂
  refine (hd₁.add hd₂).congr_deriv ?_
  ring

/-- Strict global optimality of `spefWeightedMidpoint μ₁ μ₂ w₁ w₂` for the weighted KL objective
`x ↦ w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x` on `spefMeanDomain ν a Θ`. -/
theorem weighted_spefKL_gt_spefChernoffIndex {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : 0 < w₁ + w₂)
    {x : ℝ} (hx : x ∈ spefMeanDomain ν a Θ) (hx_ne : x ≠ spefWeightedMidpoint μ₁ μ₂ w₁ w₂) :
    spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ < w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x := by
  set xstar := spefWeightedMidpoint μ₁ μ₂ w₁ w₂
  set F : ℝ → ℝ := fun y ↦ w₁ * spefKL ν a Θ μ₁ y + w₂ * spefKL ν a Θ μ₂ y
  set F' : ℝ → ℝ :=
    fun y ↦ (w₁ * (y - μ₁) + w₂ * (y - μ₂)) / spefVar ν a (spefThetaOfMean ν a Θ y)
  have hxstar : xstar ∈ spefMeanDomain ν a Θ :=
    spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
      hμ₁ hμ₂ hw₁ hw₂ hw
  have hconv := convex_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
  have hF_deriv : ∀ y ∈ spefMeanDomain ν a Θ, HasDerivAt F (F' y) y := fun y hy ↦
    hasDerivAt_weighted_spefKL ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hμ₂ w₁ w₂ hy
  have hF_cont : ContinuousOn F (spefMeanDomain ν a Θ) := fun y hy ↦
    (hF_deriv y hy).continuousAt.continuousWithinAt
  have hlin (y : ℝ) : w₁ * (y - μ₁) + w₂ * (y - μ₂) = (w₁ + w₂) * (y - xstar) := by
    dsimp only [xstar]
    rw [spefWeightedMidpoint_apply]
    field_simp [hw.ne']
    ring
  suffices h : F xstar < F x by
    dsimp only [F, xstar] at h
    rwa [← spefChernoffIndex_apply] at h
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · have hIcc : Set.Icc x xstar ⊆ spefMeanDomain ν a Θ := hconv.ordConnected.out hx hxstar
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt
      (hF_cont.mono hIcc) (fun y hy ↦ hF_deriv y (hIcc (Set.Ioo_subset_Icc_self hy)))
    have hc_mem : c ∈ spefMeanDomain ν a Θ := hIcc (Set.Ioo_subset_Icc_self hc)
    have hV_pos : 0 < spefVar ν a (spefThetaOfMean ν a Θ c) :=
      spefVar_pos ha_meas ha_nn hΘ_open hΘ_sub hmin (spefThetaOfMean_mem hc_mem)
    have hF'c_neg : F' c < 0 := by
      dsimp only [F']
      rw [hlin]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw (sub_neg.mpr hc.2)) hV_pos
    rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_neg] at hF'c_neg
    exact hF'c_neg
  · have hIcc : Set.Icc xstar x ⊆ spefMeanDomain ν a Θ := hconv.ordConnected.out hxstar hx
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hgt
      (hF_cont.mono hIcc) (fun y hy ↦ hF_deriv y (hIcc (Set.Ioo_subset_Icc_self hy)))
    have hc_mem : c ∈ spefMeanDomain ν a Θ := hIcc (Set.Ioo_subset_Icc_self hc)
    have hV_pos : 0 < spefVar ν a (spefThetaOfMean ν a Θ c) :=
      spefVar_pos ha_meas ha_nn hΘ_open hΘ_sub hmin (spefThetaOfMean_mem hc_mem)
    have hF'c_pos : 0 < F' c := by
      dsimp only [F']
      rw [hlin]
      exact div_pos (mul_pos hw (sub_pos.mpr hc.1)) hV_pos
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_pos] at hF'c_pos
    exact hF'c_pos

/-- Non-strict lower bound: for any nonnegative weights `w₁, w₂` and any `x ∈ spefMeanDomain`,
`spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤ w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x`. -/
theorem weighted_spefKL_ge_spefChernoffIndex {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) {x : ℝ} (hx : x ∈ spefMeanDomain ν a Θ) :
    spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤ w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x := by
  by_cases hw : w₁ + w₂ = 0
  · have h₁ : w₁ = 0 := by linarith
    have h₂ : w₂ = 0 := by linarith
    simp [h₁, h₂]
  · have hw_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hw)
    by_cases hxeq : x = spefWeightedMidpoint μ₁ μ₂ w₁ w₂
    · rw [hxeq, spefChernoffIndex_apply]
    · exact (weighted_spefKL_gt_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
        hμ₁ hμ₂ hw₁ hw₂ hw_pos hx hxeq).le

/-- The weighted KL objective `x ↦ w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x` attains its
global minimum on `spefMeanDomain ν a Θ` at `spefWeightedMidpoint μ₁ μ₂ w₁ w₂`. -/
theorem isMinOn_weighted_spefKL_weightedMidpoint {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    IsMinOn (fun x ↦ w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x)
      (spefMeanDomain ν a Θ) (spefWeightedMidpoint μ₁ μ₂ w₁ w₂) := by
  rw [isMinOn_iff]
  intro x hx
  rw [← spefChernoffIndex_apply]
  exact weighted_spefKL_ge_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
    hμ₁ hμ₂ hw₁ hw₂ hx

/-- Uniqueness of the global minimizer on `spefMeanDomain ν a Θ` for `w₁ + w₂ > 0`. -/
theorem eq_spefWeightedMidpoint_of_isMinOn_weighted_spefKL {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : 0 < w₁ + w₂) {x : ℝ}
    (hx : x ∈ spefMeanDomain ν a Θ)
    (hxmin : IsMinOn (fun y ↦ w₁ * spefKL ν a Θ μ₁ y + w₂ * spefKL ν a Θ μ₂ y)
      (spefMeanDomain ν a Θ) x) :
    x = spefWeightedMidpoint μ₁ μ₂ w₁ w₂ := by
  by_contra hx_ne
  have hxstar : spefWeightedMidpoint μ₁ μ₂ w₁ w₂ ∈ spefMeanDomain ν a Θ :=
    spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
      hμ₁ hμ₂ hw₁ hw₂ hw
  have hgt := weighted_spefKL_gt_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
    hμ₁ hμ₂ hw₁ hw₂ hw hx hx_ne
  have hle : w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x ≤
      spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by
    rw [spefChernoffIndex_apply]
    exact hxmin hxstar
  linarith

/-- Order-reversal lower bound: when `μ₂ ≤ μ₁` and `0 ≤ w₁, 0 ≤ w₂`, for any
`m₁, m₂ ∈ spefMeanDomain ν a Θ` satisfying `m₁ ≤ m₂`,
`spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤ w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂`. -/
theorem spefChernoffIndex_le_weighted_spefKL_of_le {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hμ : μ₂ ≤ μ₁) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {m₁ m₂ : ℝ} (hm₁ : m₁ ∈ spefMeanDomain ν a Θ) (hm₂ : m₂ ∈ spefMeanDomain ν a Θ)
    (hm : m₁ ≤ m₂) :
    spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤ w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂ := by
  have hanti₁ := strictAntiOn_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁
  have hmono₂ := strictMonoOn_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂
  have hstep : ∀ {x : ℝ}, x ∈ spefMeanDomain ν a Θ →
      spefKL ν a Θ μ₁ x ≤ spefKL ν a Θ μ₁ m₁ →
      spefKL ν a Θ μ₂ x ≤ spefKL ν a Θ μ₂ m₂ →
      spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤
        w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂ := by
    intro x hx h1 h2
    calc spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂
        ≤ w₁ * spefKL ν a Θ μ₁ x + w₂ * spefKL ν a Θ μ₂ x :=
          weighted_spefKL_ge_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
            hμ₁ hμ₂ hw₁ hw₂ hx
      _ ≤ w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hw₁) (mul_le_mul_of_nonneg_left h2 hw₂)
  by_cases hm₂_le : m₂ ≤ μ₁
  · exact hstep hm₂ (hanti₁.antitoneOn ⟨hm₁, hm.trans hm₂_le⟩ ⟨hm₂, hm₂_le⟩ hm) le_rfl
  · have hμ₁_lt : μ₁ < m₂ := lt_of_not_ge hm₂_le
    by_cases hμ₁_le : μ₁ ≤ m₁
    · exact hstep hm₁ le_rfl (hmono₂.monotoneOn ⟨hm₁, hμ.trans hμ₁_le⟩
        ⟨hm₂, hμ.trans hμ₁_lt.le⟩ hm)
    · have hm₁_lt : m₁ < μ₁ := lt_of_not_ge hμ₁_le
      have hkl₁ : spefKL ν a Θ μ₁ μ₁ ≤ spefKL ν a Θ μ₁ m₁ := by
        rw [spefKL_self]
        exact spefKL_nonneg ha_meas ha_nn hΘ_open hΘ_sub hμ₁ hm₁
      exact hstep hμ₁ hkl₁ (hmono₂.monotoneOn ⟨hμ₁, hμ⟩ ⟨hm₂, hμ.trans hμ₁_lt.le⟩ hμ₁_lt.le)

/-- Exact KKT infimum over the strict order-reversal halfspace `{m₁ < m₂}`:
when `μ₂ ≤ μ₁` and `0 ≤ w₁, 0 ≤ w₂`, the infimum of `w₁ * spefKL μ₁ m₁ + w₂ * spefKL μ₂ m₂`
over `m₁, m₂ ∈ spefMeanDomain` with `m₁ < m₂` equals `spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂`. -/
theorem sInf_weighted_spefKL_of_lt_eq_spefChernoffIndex {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hμ : μ₂ ≤ μ₁) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    sInf {v : ℝ | ∃ m₁ ∈ spefMeanDomain ν a Θ, ∃ m₂ ∈ spefMeanDomain ν a Θ,
      m₁ < m₂ ∧ v = w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂} =
      spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by
  set S : Set ℝ := {v : ℝ | ∃ m₁ ∈ spefMeanDomain ν a Θ, ∃ m₂ ∈ spefMeanDomain ν a Θ,
    m₁ < m₂ ∧ v = w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂}
  have h_lb : ∀ v ∈ S, spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤ v := by
    rintro v ⟨m₁, hm₁, m₂, hm₂, hlt, rfl⟩
    exact spefChernoffIndex_le_weighted_spefKL_of_le ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
      hμ₁ hμ₂ hμ hw₁ hw₂ hm₁ hm₂ hlt.le
  have hm_open : IsOpen (spefMeanDomain ν a Θ) :=
    isOpen_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_sub hmin
  by_cases hw : w₁ + w₂ = 0
  · have h₁ : w₁ = 0 := by linarith
    have h₂ : w₂ = 0 := by linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hm_open μ₁ hμ₁
    have hm_left : μ₁ - r / 2 ∈ spefMeanDomain ν a Θ := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hm_right : μ₁ + r / 2 ∈ spefMeanDomain ν a Θ := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h0_mem : (0 : ℝ) ∈ S := ⟨μ₁ - r / 2, hm_left, μ₁ + r / 2, hm_right,
      by linarith, by simp [h₁, h₂]⟩
    have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
    refine le_antisymm ?_ (le_csInf hS_ne h_lb)
    calc sInf S ≤ 0 := csInf_le ⟨spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂, h_lb⟩ h0_mem
      _ = spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by simp [h₁, h₂]
  · have hw_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hw)
    set xstar := spefWeightedMidpoint μ₁ μ₂ w₁ w₂
    have hxstar : xstar ∈ spefMeanDomain ν a Θ :=
      spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
        hμ₁ hμ₂ hw₁ hw₂ hw_pos
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hm_open xstar hxstar
    have hS_ne : S.Nonempty := by
      have hm_left : xstar - δ₀ / 2 ∈ spefMeanDomain ν a Θ := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hm_right : xstar + δ₀ / 2 ∈ spefMeanDomain ν a Θ := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact ⟨_, ⟨xstar - δ₀ / 2, hm_left, xstar + δ₀ / 2, hm_right, by linarith, rfl⟩⟩
    refine le_antisymm ?_ (le_csInf hS_ne h_lb)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set h : ℝ → ℝ :=
      fun t ↦ w₁ * spefKL ν a Θ μ₁ (xstar - t) + w₂ * spefKL ν a Θ μ₂ (xstar + t)
    have hcont₁ : ContinuousAt (fun t ↦ spefKL ν a Θ μ₁ (xstar - t)) 0 := by
      have hc := (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin
        hμ₁ hxstar).continuousAt
      have hsub : ContinuousAt (fun t : ℝ ↦ xstar - t) 0 := continuousAt_const.sub continuousAt_id
      have hc' : ContinuousAt (fun y ↦ spefKL ν a Θ μ₁ y) ((fun t : ℝ ↦ xstar - t) 0) := by
        simpa only [sub_zero] using hc
      exact hc'.comp hsub
    have hcont₂ : ContinuousAt (fun t ↦ spefKL ν a Θ μ₂ (xstar + t)) 0 := by
      have hc := (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin
        hμ₂ hxstar).continuousAt
      have hadd : ContinuousAt (fun t : ℝ ↦ xstar + t) 0 := continuousAt_const.add continuousAt_id
      have hc' : ContinuousAt (fun y ↦ spefKL ν a Θ μ₂ y) ((fun t : ℝ ↦ xstar + t) 0) := by
        simpa only [add_zero] using hc
      exact hc'.comp hadd
    have hcont : ContinuousAt h 0 :=
      (continuousAt_const.mul hcont₁).add (continuousAt_const.mul hcont₂)
    have h0 : h 0 = spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by
      simp [h, spefChernoffIndex_apply, xstar]
    obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
    set t : ℝ := min (δ₀ / 2) (δ₁ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ₀) (half_pos hδ₁)
    have ht_lt₀ : t < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    have ht_lt₁ : t < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
    have hm_left : xstar - t ∈ spefMeanDomain ν a Θ := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hm_right : xstar + t ∈ spefMeanDomain ν a Θ := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h_mem : h t ∈ S := ⟨xstar - t, hm_left, xstar + t, hm_right, by linarith, rfl⟩
    have h_dist : dist (h t) (h 0) < ε := hclose <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt₁
    rw [Real.dist_eq, h0, abs_lt] at h_dist
    have h_le : sInf S ≤ h t := csInf_le ⟨spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂, h_lb⟩ h_mem
    linarith [h_dist.2]

/-- Exact KKT infimum over the non-strict order-reversal halfspace `{m₁ ≤ m₂}`:
when `μ₂ ≤ μ₁` and `0 ≤ w₁, 0 ≤ w₂`, the infimum of `w₁ * spefKL μ₁ m₁ + w₂ * spefKL μ₂ m₂`
over `m₁, m₂ ∈ spefMeanDomain` with `m₁ ≤ m₂` equals `spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂`. -/
theorem sInf_weighted_spefKL_of_le_eq_spefChernoffIndex {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hμ : μ₂ ≤ μ₁) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    sInf {v : ℝ | ∃ m₁ ∈ spefMeanDomain ν a Θ, ∃ m₂ ∈ spefMeanDomain ν a Θ,
      m₁ ≤ m₂ ∧ v = w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂} =
      spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ := by
  set S : Set ℝ := {v : ℝ | ∃ m₁ ∈ spefMeanDomain ν a Θ, ∃ m₂ ∈ spefMeanDomain ν a Θ,
    m₁ ≤ m₂ ∧ v = w₁ * spefKL ν a Θ μ₁ m₁ + w₂ * spefKL ν a Θ μ₂ m₂}
  have h_lb : ∀ v ∈ S, spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ≤ v := by
    rintro v ⟨m₁, hm₁, m₂, hm₂, hle, rfl⟩
    exact spefChernoffIndex_le_weighted_spefKL_of_le ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
      hμ₁ hμ₂ hμ hw₁ hw₂ hm₁ hm₂ hle
  have h_mem : spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ ∈ S := by
    by_cases hw : w₁ + w₂ = 0
    · have h₁ : w₁ = 0 := by linarith
      have h₂ : w₂ = 0 := by linarith
      exact ⟨μ₁, hμ₁, μ₁, hμ₁, le_rfl, by simp [h₁, h₂]⟩
    · have hw_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hw)
      have hx := spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
        hμ₁ hμ₂ hw₁ hw₂ hw_pos
      exact ⟨_, hx, _, hx, le_rfl, spefChernoffIndex_apply ν a Θ μ₁ μ₂ w₁ w₂⟩
  exact le_antisymm (csInf_le ⟨_, h_lb⟩ h_mem) (le_csInf ⟨_, h_mem⟩ h_lb)

end VariationalAndInfima

/-! ### Envelope derivatives, monotonicity, ratio monotonicity, and concavity -/

section EnvelopeAndConcavity

/-- Left envelope derivative of `spefChernoffIndex`:
`∂/∂w₁ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ = spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂)`. -/
theorem hasDerivAt_spefChernoffIndex_left {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : 0 < w₁ + w₂) :
    HasDerivAt (fun t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ t w₂)
      (spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂)) w₁ := by
  set xstar := spefWeightedMidpoint μ₁ μ₂ w₁ w₂
  have hxstar : xstar ∈ spefMeanDomain ν a Θ :=
    spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
      hμ₁ hμ₂ hw₁ hw₂ hw
  have hx_deriv := hasDerivAt_spefWeightedMidpoint_left (μ₁ := μ₁) (μ₂ := μ₂) hw.ne'
  have hd₁ := (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hxstar).comp w₁
    hx_deriv
  have hd₂ := (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hxstar).comp w₁
    hx_deriv
  have hcomb := ((hasDerivAt_id w₁).mul hd₁).add (hd₂.const_mul w₂)
  have h_eq : (fun t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ t w₂) =
      fun t ↦ id t * spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ t w₂) +
        w₂ * spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ t w₂) :=
    funext fun t ↦ spefChernoffIndex_apply ν a Θ μ₁ μ₂ t w₂
  rw [h_eq]
  refine hcomb.congr_deriv ?_
  have hzero : w₁ * (xstar - μ₁) + w₂ * (xstar - μ₂) = 0 := by
    dsimp only [xstar]
    rw [spefWeightedMidpoint_apply]
    field_simp [hw.ne']
    ring
  calc 1 * spefKL ν a Θ μ₁ xstar +
        w₁ * ((xstar - μ₁) / spefVar ν a (spefThetaOfMean ν a Θ xstar) *
          (w₂ * (μ₁ - μ₂) / (w₁ + w₂) ^ 2)) +
        w₂ * ((xstar - μ₂) / spefVar ν a (spefThetaOfMean ν a Θ xstar) *
          (w₂ * (μ₁ - μ₂) / (w₁ + w₂) ^ 2))
      = spefKL ν a Θ μ₁ xstar + (w₁ * (xstar - μ₁) + w₂ * (xstar - μ₂)) *
          ((w₂ * (μ₁ - μ₂) / (w₁ + w₂) ^ 2) / spefVar ν a (spefThetaOfMean ν a Θ xstar)) := by
        ring
    _ = spefKL ν a Θ μ₁ xstar := by rw [hzero, zero_mul, add_zero]

/-- Right envelope derivative of `spefChernoffIndex`:
`∂/∂w₂ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂ = spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂)`. -/
theorem hasDerivAt_spefChernoffIndex_right {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : 0 < w₁ + w₂) :
    HasDerivAt (fun t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ t)
      (spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ w₁ w₂)) w₂ := by
  have h_eq : (fun t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ t) =
      fun t ↦ spefChernoffIndex ν a Θ μ₂ μ₁ t w₁ :=
    funext fun t ↦ spefChernoffIndex_comm ν a Θ μ₁ μ₂ w₁ t
  rw [h_eq, spefWeightedMidpoint_comm]
  exact hasDerivAt_spefChernoffIndex_left ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
    hμ₂ hμ₁ hw₂ hw₁ (by linarith)

/-- Strict monotonicity of `t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ t w₂` on `Set.Ici 0` when
`0 < w₂` and `μ₁ ≠ μ₂`. -/
theorem strictMonoOn_spefChernoffIndex_left {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₂ : 0 < w₂) (hne : μ₁ ≠ μ₂) :
    StrictMonoOn (fun t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ t w₂) (Set.Ici 0) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u ↦ spefChernoffIndex ν a Θ μ₁ μ₂ u w₂)
      (spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ t w₂)) t := fun t ht ↦
    hasDerivAt_spefChernoffIndex_left ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
      hμ₁ hμ₂ ht hw₂.le (by linarith [Set.mem_Ici.mp ht])
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  have ht' : 0 < t := by simpa [interior_Ici] using ht
  have hw_pos : 0 < t + w₂ := add_pos ht' hw₂
  have hx := spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
    hμ₁ hμ₂ ht'.le hw₂.le hw_pos
  exact (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hx).mpr
    (spefWeightedMidpoint_ne_left hw₂.ne' hw_pos.ne' hne).symm

/-- Strict monotonicity of `t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ t` on `Set.Ici 0` when
`0 < w₁` and `μ₁ ≠ μ₂`. -/
theorem strictMonoOn_spefChernoffIndex_right {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 < w₁) (hne : μ₁ ≠ μ₂) :
    StrictMonoOn (fun t ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ t) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [spefChernoffIndex_comm ν a Θ μ₁ μ₂ w₁ t₁, spefChernoffIndex_comm ν a Θ μ₁ μ₂ w₁ t₂]
  exact strictMonoOn_spefChernoffIndex_left ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
    hμ₂ hμ₁ hw₁ hne.symm ht₁ ht₂ hlt

/-- Strict antitonicity of `t ↦ spefKLRatio ν a Θ μ₁ μ₂ t w₂` on `Set.Ioi 0` when `0 < w₂`
and `μ₁ ≠ μ₂`. -/
theorem strictAntiOn_spefKLRatio_left {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₂ : 0 < w₂) (hne : μ₁ ≠ μ₂) :
    StrictAntiOn (fun t ↦ spefKLRatio ν a Θ μ₁ μ₂ t w₂) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : 0 < t₂ := ht₂
  set x₁ := spefWeightedMidpoint μ₁ μ₂ t₁ w₂
  set x₂ := spefWeightedMidpoint μ₁ μ₂ t₂ w₂
  have hx₁ : x₁ ∈ spefMeanDomain ν a Θ := spefWeightedMidpoint_mem_spefMeanDomain
    ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hμ₁ hμ₂ ht₁'.le hw₂.le (add_pos ht₁' hw₂)
  have hx₂ : x₂ ∈ spefMeanDomain ν a Θ := spefWeightedMidpoint_mem_spefMeanDomain
    ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hμ₁ hμ₂ ht₂'.le hw₂.le (add_pos ht₂' hw₂)
  have hnum_pos : 0 < spefKL ν a Θ μ₁ x₂ :=
    (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hx₂).mpr
      (spefWeightedMidpoint_ne_left hw₂.ne' (add_pos ht₂' hw₂).ne' hne).symm
  have hden_pos : 0 < spefKL ν a Θ μ₂ x₁ :=
    (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hx₁).mpr
      (spefWeightedMidpoint_ne_right ht₁'.ne' (add_pos ht₁' hw₂).ne' hne).symm
  have hnum_lt : spefKL ν a Θ μ₁ x₂ < spefKL ν a Θ μ₁ x₁ := by
    rcases lt_or_gt_of_ne hne with hμ | hμ
    · have hI₁ := spefWeightedMidpoint_mem_Ioo hw₂ ht₁' hμ
      have hI₂ := spefWeightedMidpoint_mem_Ioo hw₂ ht₂' hμ
      rw [spefWeightedMidpoint_comm] at hI₁ hI₂
      have hx_gt : x₂ < x₁ :=
        strictAntiOn_spefWeightedMidpoint_left hw₂ hμ (ht₁'.le) (ht₂'.le) hlt
      exact strictMonoOn_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁
        ⟨hx₂, hI₂.1.le⟩ ⟨hx₁, hI₁.1.le⟩ hx_gt
    · have hI₁ := spefWeightedMidpoint_mem_Ioo ht₁' hw₂ hμ
      have hI₂ := spefWeightedMidpoint_mem_Ioo ht₂' hw₂ hμ
      have hx_lt : x₁ < x₂ :=
        strictMonoOn_spefWeightedMidpoint_left hw₂ hμ (ht₁'.le) (ht₂'.le) hlt
      exact strictAntiOn_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁
        ⟨hx₁, hI₁.2.le⟩ ⟨hx₂, hI₂.2.le⟩ hx_lt
  have hden_lt : spefKL ν a Θ μ₂ x₁ < spefKL ν a Θ μ₂ x₂ := by
    rcases lt_or_gt_of_ne hne with hμ | hμ
    · have hI₁ := spefWeightedMidpoint_mem_Ioo hw₂ ht₁' hμ
      have hI₂ := spefWeightedMidpoint_mem_Ioo hw₂ ht₂' hμ
      rw [spefWeightedMidpoint_comm] at hI₁ hI₂
      have hx_gt : x₂ < x₁ :=
        strictAntiOn_spefWeightedMidpoint_left hw₂ hμ (ht₁'.le) (ht₂'.le) hlt
      exact strictAntiOn_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂
        ⟨hx₂, hI₂.2.le⟩ ⟨hx₁, hI₁.2.le⟩ hx_gt
    · have hI₁ := spefWeightedMidpoint_mem_Ioo ht₁' hw₂ hμ
      have hI₂ := spefWeightedMidpoint_mem_Ioo ht₂' hw₂ hμ
      have hx_lt : x₁ < x₂ :=
        strictMonoOn_spefWeightedMidpoint_left hw₂ hμ (ht₁'.le) (ht₂'.le) hlt
      exact strictMonoOn_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂
        ⟨hx₁, hI₁.1.le⟩ ⟨hx₂, hI₂.1.le⟩ hx_lt
  simp only [spefKLRatio_apply]
  exact div_lt_div₀ hnum_lt hden_lt.le (hnum_pos.trans hnum_lt).le hden_pos

/-- Strict monotonicity of `t ↦ spefKLRatio ν a Θ μ₁ μ₂ w₁ t` on `Set.Ioi 0` when `0 < w₁`
and `μ₁ ≠ μ₂`. -/
theorem strictMonoOn_spefKLRatio_right {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₁ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hw₁ : 0 < w₁) (hne : μ₁ ≠ μ₂) :
    StrictMonoOn (fun t ↦ spefKLRatio ν a Θ μ₁ μ₂ w₁ t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  have hanti : spefKLRatio ν a Θ μ₂ μ₁ t₂ w₁ < spefKLRatio ν a Θ μ₂ μ₁ t₁ w₁ :=
    strictAntiOn_spefKLRatio_left ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
      hμ₂ hμ₁ hw₁ hne.symm ht₁ ht₂ hlt
  have hpos₁ : 0 < spefKLRatio ν a Θ μ₂ μ₁ t₁ w₁ :=
    spefKLRatio_pos ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin hμ₂ hμ₁ ht₁ hw₁ hne.symm
  have hpos₂ : 0 < spefKLRatio ν a Θ μ₂ μ₁ t₂ w₁ :=
    spefKLRatio_pos ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin hμ₂ hμ₁ ht₂ hw₁ hne.symm
  have hinv_eq (t : ℝ) : spefKLRatio ν a Θ μ₁ μ₂ w₁ t = (spefKLRatio ν a Θ μ₂ μ₁ t w₁)⁻¹ := by
    simp only [spefKLRatio_apply, spefWeightedMidpoint_comm, inv_div]
  rw [hinv_eq t₁, hinv_eq t₂]
  exact (inv_lt_inv₀ hpos₁ hpos₂).mpr hanti

/-- Asymptotic vanishing of the KL ratio as `w₁ → ∞`: for `0 < w₂` and `μ₁ ≠ μ₂`,
`spefKLRatio ν a Θ μ₁ μ₂ t w₂ → 0` as `t → Filter.atTop`. -/
theorem tendsto_spefKLRatio_left_zero_atTop {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ w₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ)
    (hne : μ₁ ≠ μ₂) :
    Tendsto (fun t ↦ spefKLRatio ν a Θ μ₁ μ₂ t w₂) atTop (𝓝 0) := by
  have hmid : Tendsto (fun t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂) atTop (𝓝 μ₁) := by
    have h_ev : (fun t ↦ spefWeightedMidpoint μ₁ μ₂ t w₂) =ᶠ[atTop]
        fun t ↦ (μ₁ + (w₂ * μ₂) / t) / (1 + w₂ / t) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [spefWeightedMidpoint_apply]
      field_simp [ht.ne']
    have hnum : Tendsto (fun t : ℝ ↦ μ₁ + (w₂ * μ₂) / t) atTop (𝓝 (μ₁ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hden : Tendsto (fun t : ℝ ↦ 1 + w₂ / t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hlim : Tendsto (fun t : ℝ ↦ (μ₁ + (w₂ * μ₂) / t) / (1 + w₂ / t)) atTop
        (𝓝 ((μ₁ + 0) / (1 + 0))) := hnum.div hden (by norm_num)
    simpa only [add_zero, div_one] using hlim.congr' h_ev.symm
  have hcont₁ : ContinuousAt (fun y ↦ spefKL ν a Θ μ₁ y) μ₁ :=
    (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hμ₁).continuousAt
  have hcont₂ : ContinuousAt (fun y ↦ spefKL ν a Θ μ₂ y) μ₁ :=
    (hasDerivAt_spefKL_right ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hμ₁).continuousAt
  have ht₁ : Tendsto (fun t ↦ spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ t w₂)) atTop (𝓝 0) := by
    have h := hcont₁.tendsto.comp hmid
    dsimp only [Function.comp_def] at h
    rwa [spefKL_self] at h
  have ht₂ : Tendsto (fun t ↦ spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ t w₂)) atTop
      (𝓝 (spefKL ν a Θ μ₂ μ₁)) := hcont₂.tendsto.comp hmid
  have hne₂ : spefKL ν a Θ μ₂ μ₁ ≠ 0 :=
    ((spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂ hμ₁).mpr hne.symm).ne'
  have hdiv := ht₁.div ht₂ hne₂
  rw [zero_div] at hdiv
  have h_eq : (fun t ↦ spefKLRatio ν a Θ μ₁ μ₂ t w₂) =
      (fun t ↦ spefKL ν a Θ μ₁ (spefWeightedMidpoint μ₁ μ₂ t w₂)) /
        (fun t ↦ spefKL ν a Θ μ₂ (spefWeightedMidpoint μ₁ μ₂ t w₂)) :=
    funext fun t ↦ spefKLRatio_apply ν a Θ μ₁ μ₂ t w₂
  rwa [h_eq]

/-- Joint concavity of `(w₁, w₂) ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂` on the nonnegative
quadrant `Set.Ici 0 ×ˢ Set.Ici 0`. -/
theorem concaveOn_spefChernoffIndex {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun w : ℝ × ℝ ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w.1 w.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  intro u hu v hv a' b' ha' hb' _hab
  have hu₁ : 0 ≤ u.1 := hu.1
  have hu₂ : 0 ≤ u.2 := hu.2
  have hv₁ : 0 ≤ v.1 := hv.1
  have hv₂ : 0 ≤ v.2 := hv.2
  set w : ℝ × ℝ := a' • u + b' • v
  have hw₁ : 0 ≤ w.1 := add_nonneg (mul_nonneg ha' hu₁) (mul_nonneg hb' hv₁)
  have hw₂ : 0 ≤ w.2 := add_nonneg (mul_nonneg ha' hu₂) (mul_nonneg hb' hv₂)
  by_cases hw0 : w.1 + w.2 = 0
  · have hw1_0 : w.1 = 0 := by linarith
    have hw2_0 : w.2 = 0 := by linarith
    have hau₁ : a' * u.1 = 0 := by
      have h : a' * u.1 + b' * v.1 = 0 := hw1_0
      linarith [mul_nonneg ha' hu₁, mul_nonneg hb' hv₁]
    have hau₂ : a' * u.2 = 0 := by
      have h : a' * u.2 + b' * v.2 = 0 := hw2_0
      linarith [mul_nonneg ha' hu₂, mul_nonneg hb' hv₂]
    have hbv₁ : b' * v.1 = 0 := by
      have h : a' * u.1 + b' * v.1 = 0 := hw1_0
      linarith [mul_nonneg ha' hu₁, mul_nonneg hb' hv₁]
    have hbv₂ : b' * v.2 = 0 := by
      have h : a' * u.2 + b' * v.2 = 0 := hw2_0
      linarith [mul_nonneg ha' hu₂, mul_nonneg hb' hv₂]
    have hL : a' * spefChernoffIndex ν a Θ μ₁ μ₂ u.1 u.2 +
        b' * spefChernoffIndex ν a Θ μ₁ μ₂ v.1 v.2 = 0 := by
      rw [← spefChernoffIndex_smul, ← spefChernoffIndex_smul, hau₁, hau₂, hbv₁, hbv₂]
      simp
    have hR : spefChernoffIndex ν a Θ μ₁ μ₂ w.1 w.2 = 0 := by
      rw [hw1_0, hw2_0, spefChernoffIndex_zero_left]
    simp only [smul_eq_mul]
    change a' * spefChernoffIndex ν a Θ μ₁ μ₂ u.1 u.2 +
        b' * spefChernoffIndex ν a Θ μ₁ μ₂ v.1 v.2 ≤
      spefChernoffIndex ν a Θ μ₁ μ₂ w.1 w.2
    linarith
  · have hw_pos : 0 < w.1 + w.2 := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hw0)
    set xstar := spefWeightedMidpoint μ₁ μ₂ w.1 w.2
    have hxstar : xstar ∈ spefMeanDomain ν a Θ :=
      spefWeightedMidpoint_mem_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub
        hμ₁ hμ₂ hw₁ hw₂ hw_pos
    have hle_u := weighted_spefKL_ge_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
      hμ₁ hμ₂ hu₁ hu₂ hxstar
    have hle_v := weighted_spefKL_ge_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin
      hμ₁ hμ₂ hv₁ hv₂ hxstar
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hle_u ha')
      (mul_le_mul_of_nonneg_left hle_v hb')
    have hR : a' * (u.1 * spefKL ν a Θ μ₁ xstar + u.2 * spefKL ν a Θ μ₂ xstar) +
        b' * (v.1 * spefKL ν a Θ μ₁ xstar + v.2 * spefKL ν a Θ μ₂ xstar) =
        spefChernoffIndex ν a Θ μ₁ μ₂ w.1 w.2 := by
      rw [spefChernoffIndex_apply]
      change _ = (a' * u.1 + b' * v.1) * spefKL ν a Θ μ₁ xstar +
        (a' * u.2 + b' * v.2) * spefKL ν a Θ μ₂ xstar
      ring
    simpa only [smul_eq_mul, ← hR] using hcomb

/-- Joint concavity of `(w₁, w₂) ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w₁ w₂` on the positive
quadrant `{w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2}`. -/
theorem concaveOn_spefChernoffIndex_pos {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ) :
    ConcaveOn ℝ {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2}
      (fun w : ℝ × ℝ ↦ spefChernoffIndex ν a Θ μ₁ μ₂ w.1 w.2) := by
  have hconv : Convex ℝ {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2} := by
    have h_eq : {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2} = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      ext w; rfl
    rw [h_eq]
    exact (convex_Ioi 0).prod (convex_Ioi 0)
  have hsub : {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2} ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩
  exact (concaveOn_spefChernoffIndex ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hmin hμ₁ hμ₂).subset
    hsub hconv

end EnvelopeAndConcavity

/-! ### Unit-variance Gaussian location Chernoff witness -/

section GaussianWitness

/-- Exact closed form of `spefChernoffIndex` for the unit-variance Gaussian location family:
`(w₁ * w₂ / (w₁ + w₂)) * (μ₁ - μ₂) ^ 2 / 2` whenever `w₁ + w₂ ≠ 0`. -/
theorem spefChernoffIndex_gaussianLoc {μ₁ μ₂ w₁ w₂ : ℝ} (hw : w₁ + w₂ ≠ 0) :
    spefChernoffIndex volume gaussianLocCarrier Set.univ μ₁ μ₂ w₁ w₂ =
      (w₁ * w₂ / (w₁ + w₂)) * (μ₁ - μ₂) ^ 2 / 2 := by
  rw [spefChernoffIndex_apply, spefKL_gaussianLoc, spefKL_gaussianLoc, spefWeightedMidpoint_apply]
  field_simp [hw]
  ring

/-- Exact closed form of `spefKLRatio` for the unit-variance Gaussian location family:
`(w₂ / w₁) ^ 2` whenever `w₁ ≠ 0`, `w₁ + w₂ ≠ 0`, and `μ₁ ≠ μ₂`. -/
theorem spefKLRatio_gaussianLoc {μ₁ μ₂ w₁ w₂ : ℝ} (hw₁ : w₁ ≠ 0) (hw : w₁ + w₂ ≠ 0)
    (hμ : μ₁ ≠ μ₂) :
    spefKLRatio volume gaussianLocCarrier Set.univ μ₁ μ₂ w₁ w₂ = (w₂ / w₁) ^ 2 := by
  rw [spefKLRatio_apply, spefKL_gaussianLoc, spefKL_gaussianLoc, spefWeightedMidpoint_apply]
  have h1 : μ₁ - (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) = w₂ * (μ₁ - μ₂) / (w₁ + w₂) := by
    field_simp [hw]
    ring
  have h2 : μ₂ - (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) = -w₁ * (μ₁ - μ₂) / (w₁ + w₂) := by
    field_simp [hw]
    ring
  rw [h1, h2]
  have hne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ
  field_simp [hw₁, hw, hne]

end GaussianWitness

end ProbabilityTheory
