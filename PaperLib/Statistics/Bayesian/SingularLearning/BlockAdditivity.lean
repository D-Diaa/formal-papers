module

public import PaperLib.Statistics.Bayesian.SingularLearning.Basic

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Disjoint-Block Additivity of Local Learning Coefficients

This module proves the disjoint-block additivity theorem for Watanabe's local learning
coefficients on product coordinate spaces:

1. **Binary disjoint-block additivity (`hasLocalRLCTAt_add_blocks`)**: if `K₁ : (ι → ℝ) → ℝ` has
   local RLCT `(lam₁, m₁)` at `x₀` and `K₂ : (κ → ℝ) → ℝ` has local RLCT `(lam₂, m₂)` at `y₀`,
   with `K₁ ≥ 0` near `x₀` and `K₂ ≥ 0` near `y₀`, then the separated sum
   `z ↦ K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr)` on `ι ⊕ κ → ℝ` has local RLCT
   `(lam₁ + lam₂, m₁ + m₂ - 1)` at `Sum.elim x₀ y₀`.
   The proof is completely elementary and (under standard Lean axioms): on small `L∞`-balls
   `Metric.ball x₀ r × Metric.ball y₀ r`, nonnegativity yields the two-sided inclusion
   `{K₁ < ε / 2} ×ˢ {K₂ < ε / 2} ⊆ {K₁ + K₂ < ε} ⊆ {K₁ < ε} ×ˢ {K₂ < ε}`, so the sublevel volume
   satisfies `V₁(ε / 2) * V₂(ε / 2) ≤ V(ε) ≤ V₁(ε) * V₂(ε)`.
2. **Weighted binary additivity (`hasWeightedLocalRLCTAt_add_blocks`)**: for measurable nonnegative
   weights `w₁, w₂` near `x₀, y₀`, the product weight `w₁ (z ∘ Sum.inl) * w₂ (z ∘ Sum.inr)` obeys
   the same additivity law `(lam₁ + lam₂, m₁ + m₂ - 1)`.
3. **Finite indexed block additivity (`hasLocalRLCTAt_fin_sum_blocks`)**: for `n ≥ 1` disjoint
   blocks indexed by `i : Fin n` with coordinate types `κ i`, if each `K i` is nonnegative near
   `x₀ i` and has local RLCT `(lam i, m i)`, then `z ↦ ∑ i, K i (fun a ↦ z ⟨i, a⟩)` on
   `(Σ i : Fin n, κ i) → ℝ` has local RLCT `(∑ i, lam i, (∑ i, m i) - n + 1)`.
4. **Ambient `Finset` disjoint-subset additivity and empty-block consistency**:
   for `B : Fin n → Finset ι` pairwise disjoint inside a finite ambient coordinate type `ι`
   (allowing unused ambient coordinates and empty/zero blocks assigned `(0, 1)`),
   `hasLocalRLCTAt_finset_disjoint_blocks`, `hasLocalRLCTAt_finset_disjoint_blocks_of_two_le`,
   and `hasLocalRLCTAt_finset_disjoint_blocks_filter` establish the same additivity formula.

## Main declarations

- `PaperLib.ProbabilityTheory.hasWeightedLocalRLCTAt_add_blocks`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_add_blocks`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_fin_sum_blocks`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_finset_disjoint_blocks`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_finset_disjoint_blocks_of_two_le`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_empty_block`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_finset_disjoint_blocks_filter`
- `PaperLib.ProbabilityTheory.exists_blockAdditivity_and_not_fin2`
- `PaperLib.ProbabilityTheory.exists_finset_disjoint_blocks_and_not_fin3`
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section BlockAdditivity

/-- Two-sided binary disjoint-block additivity for weighted local RLCT: if `K₁, K₂` are measurable
and nonnegative near `x₀, y₀`, `w₁, w₂` are measurable and nonnegative near `x₀, y₀`, and
`HasWeightedLocalRLCTAt K₁ w₁ x₀ lam₁ m₁` and `HasWeightedLocalRLCTAt K₂ w₂ y₀ lam₂ m₂`, then
`K₁ ⊕ K₂` with product weight `w₁ ⊗ w₂` on `ι ⊕ κ → ℝ` has weighted local RLCT
`(lam₁ + lam₂, m₁ + m₂ - 1)` at `Sum.elim x₀ y₀`. -/
theorem hasWeightedLocalRLCTAt_add_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K₁ w₁ : (ι → ℝ) → ℝ} {K₂ w₂ : (κ → ℝ) → ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ}
    {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    (hw₁m : Measurable w₁) (hw₂m : Measurable w₂)
    (hK₁_nn : ∀ᶠ x in 𝓝 x₀, 0 ≤ K₁ x) (hK₂_nn : ∀ᶠ y in 𝓝 y₀, 0 ≤ K₂ y)
    (hw₁_nn : ∀ᶠ x in 𝓝 x₀, 0 ≤ w₁ x) (hw₂_nn : ∀ᶠ y in 𝓝 y₀, 0 ≤ w₂ y)
    (h₁ : HasWeightedLocalRLCTAt K₁ w₁ x₀ lam₁ m₁)
    (h₂ : HasWeightedLocalRLCTAt K₂ w₂ y₀ lam₂ m₂) :
    HasWeightedLocalRLCTAt
      (fun z : ι ⊕ κ → ℝ ↦ K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr))
      (fun z : ι ⊕ κ → ℝ ↦ w₁ (z ∘ Sum.inl) * w₂ (z ∘ Sum.inr))
      (Sum.elim x₀ y₀) (lam₁ + lam₂) (m₁ + m₂ - 1) := by
  rcases hasWeightedLocalRLCTAt_iff.mp h₁ with ⟨hlam₁, hm₁, U₁, hU₁, hb₁⟩
  rcases hasWeightedLocalRLCTAt_iff.mp h₂ with ⟨hlam₂, hm₂, U₂, hU₂, hb₂⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ (Filter.inter_mem hK₁_nn hw₁_nn))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hU₂ (Filter.inter_mem hK₂_nn hw₂_nn))
  set r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hlam : 0 ≤ lam₁ + lam₂ := add_nonneg hlam₁ hlam₂
  have hm : 1 ≤ m₁ + m₂ - 1 := by omega
  have hm_sub : (m₁ + m₂ - 1) - 1 = (m₁ - 1) + (m₂ - 1) := by omega
  let ψ : ((ι → ℝ) × (κ → ℝ)) ≃ᵐ (ι ⊕ κ → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm
  have hmp : MeasurePreserving ψ (volume.prod volume) volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ ↦ ℝ)
  have hhalf_tendsto :
      Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝 (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      exact mul_pos (by norm_num) hε
  refine hasWeightedLocalRLCTAt_of_ball hlam hm hr₀ fun r hr hrr₀ ↦ ?_
  have hr_sub₁ : Metric.ball x₀ r ⊆ U₁ :=
    (Metric.ball_subset_ball (hrr₀.trans (min_le_left r₁ r₂))).trans
      (hr₁_sub.trans inter_subset_left)
  have hr_nn₁ : ∀ x ∈ Metric.ball x₀ r, 0 ≤ K₁ x := fun x hx ↦
    (hr₁_sub (Metric.ball_subset_ball (hrr₀.trans (min_le_left r₁ r₂)) hx)).2.1
  have hr_wnn₁ : ∀ x ∈ Metric.ball x₀ r, 0 ≤ w₁ x := fun x hx ↦
    (hr₁_sub (Metric.ball_subset_ball (hrr₀.trans (min_le_left r₁ r₂)) hx)).2.2
  have hr_sub₂ : Metric.ball y₀ r ⊆ U₂ :=
    (Metric.ball_subset_ball (hrr₀.trans (min_le_right r₁ r₂))).trans
      (hr₂_sub.trans inter_subset_left)
  have hr_nn₂ : ∀ y ∈ Metric.ball y₀ r, 0 ≤ K₂ y := fun y hy ↦
    (hr₂_sub (Metric.ball_subset_ball (hrr₀.trans (min_le_right r₁ r₂)) hy)).2.1
  have hr_wnn₂ : ∀ y ∈ Metric.ball y₀ r, 0 ≤ w₂ y := fun y hy ↦
    (hr₂_sub (Metric.ball_subset_ball (hrr₀.trans (min_le_right r₁ r₂)) hy)).2.2
  rcases hb₁ (Metric.ball x₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr) hr_sub₁ with
    ⟨c₁, C₁, hc₁, hC₁, hbound₁⟩
  rcases hb₂ (Metric.ball y₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr) hr_sub₂ with
    ⟨c₂, C₂, hc₂, hC₂, hbound₂⟩
  have hbound₁_half := (hhalf_tendsto.eventually hbound₁).mono fun ε hε ↦ hε.1
  have hbound₂_half := (hhalf_tendsto.eventually hbound₂).mono fun ε hε ↦ hε.1
  have hsc₁ := eventually_rescale_rpow_neg_log_pow (lam := lam₁) (a := (1 / 2 : ℝ))
    (by norm_num) (m₁ - 1)
  have hsc₂ := eventually_rescale_rpow_neg_log_pow (lam := lam₂) (a := (1 / 2 : ℝ))
    (by norm_num) (m₂ - 1)
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  set c : ℝ := c₁ * ((1 / 2 : ℝ) ^ lam₁ / 2) * (c₂ * ((1 / 2 : ℝ) ^ lam₂ / 2))
  set C : ℝ := C₁ * C₂
  refine ⟨c, C, by positivity, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlt1, hbound₁, hbound₂, hbound₁_half, hbound₂_half,
    hsc₁, hsc₂] with ε (hε0 : (0 : ℝ) < ε) hε1 hb1 hb2 hb1h hb2h hs1 hs2
  set E := {z ∈ Metric.ball (Sum.elim x₀ y₀) r | K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr) < ε}
  have hvol_eq : weightedSublevelVolume
      (fun z : ι ⊕ κ → ℝ ↦ K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr))
      (fun z : ι ⊕ κ → ℝ ↦ w₁ (z ∘ Sum.inl) * w₂ (z ∘ Sum.inr))
      (Metric.ball (Sum.elim x₀ y₀) r) ε =
      ∫⁻ p in ψ ⁻¹' E, ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume) := by
    rw [weightedSublevelVolume_def]
    have hpre := hmp.setLIntegral_comp_emb ψ.measurableEmbedding
      (fun z ↦ ENNReal.ofReal (w₁ (z ∘ Sum.inl) * w₂ (z ∘ Sum.inr))) (ψ ⁻¹' E)
    rw [ψ.image_preimage E] at hpre
    rw [← hpre]
    rfl
  have hprod_lint : ∀ (A : Set (ι → ℝ)) (B : Set (κ → ℝ)),
      MeasurableSet A → MeasurableSet B → A ⊆ Metric.ball x₀ r → B ⊆ Metric.ball y₀ r →
      ∫⁻ p in A ×ˢ B, ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume) =
        (∫⁻ x in A, ENNReal.ofReal (w₁ x)) * (∫⁻ y in B, ENNReal.ofReal (w₂ y)) := by
    intro A B hAm hBm hAsub hBsub
    have hcongr : ∫⁻ p in A ×ˢ B, ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume) =
        ∫⁻ p in A ×ˢ B, ENNReal.ofReal (w₁ p.1) * ENNReal.ofReal (w₂ p.2)
          ∂(volume.prod volume) := by
      refine setLIntegral_congr_fun (hAm.prod hBm) fun p hp ↦ ?_
      exact ENNReal.ofReal_mul (hr_wnn₁ p.1 (hAsub hp.1))
    rw [hcongr, ← Measure.prod_restrict,
      lintegral_prod_mul (hw₁m.ennreal_ofReal.aemeasurable) (hw₂m.ennreal_ofReal.aemeasurable)]
  have hsub_lo :
      {x ∈ Metric.ball x₀ r | K₁ x < (1 / 2 : ℝ) * ε} ×ˢ
        {y ∈ Metric.ball y₀ r | K₂ y < (1 / 2 : ℝ) * ε} ⊆ ψ ⁻¹' E := by
    rintro ⟨x, y⟩ ⟨⟨hx, hKx⟩, ⟨hy, hKy⟩⟩
    simp only [E, mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff hr, Sum.forall,
      ψ, MeasurableEquiv.sumPiEquivProdPi] at hx hy ⊢
    refine ⟨⟨hx, hy⟩, ?_⟩
    change K₁ x + K₂ y < ε
    linarith
  have hsub_hi :
      ψ ⁻¹' E ⊆ {x ∈ Metric.ball x₀ r | K₁ x < ε} ×ˢ {y ∈ Metric.ball y₀ r | K₂ y < ε} := by
    rintro ⟨x, y⟩ hxy
    simp only [E, mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff hr, Sum.forall,
      ψ, MeasurableEquiv.sumPiEquivProdPi] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hsum⟩
    have hx_ball : x ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; exact hx
    have hy_ball : y ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; exact hy
    have h1 : 0 ≤ K₁ x := hr_nn₁ x hx_ball
    have h2 : 0 ≤ K₂ y := hr_nn₂ y hy_ball
    change K₁ x + K₂ y < ε at hsum
    exact ⟨⟨hx_ball, by linarith⟩, ⟨hy_ball, by linarith⟩⟩
  have hrpow_add : ε ^ (lam₁ + lam₂) * (-Real.log ε) ^ (m₁ + m₂ - 1 - 1) =
      (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)) := by
    rw [Real.rpow_add hε0, hm_sub, pow_add]
    ring
  rw [hvol_eq]
  constructor
  · have hpos₁ : 0 ≤ c₁ * (((1 / 2 : ℝ) ^ lam₁ / 2) * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1))) :=
      mul_nonneg hc₁.le (mul_nonneg (by positivity) (rpow_mul_neg_log_pow_pos hε0 hε1).le)
    have hle₁ : c₁ * (((1 / 2 : ℝ) ^ lam₁ / 2) * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1))) ≤
        c₁ * (((1 / 2 : ℝ) * ε) ^ lam₁ * (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₁ - 1)) :=
      mul_le_mul_of_nonneg_left hs1.1 hc₁.le
    have hle₂ : c₂ * (((1 / 2 : ℝ) ^ lam₂ / 2) * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1))) ≤
        c₂ * (((1 / 2 : ℝ) * ε) ^ lam₂ * (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₂ - 1)) :=
      mul_le_mul_of_nonneg_left hs2.1 hc₂.le
    have hA_meas : MeasurableSet {x ∈ Metric.ball x₀ r | K₁ x < (1 / 2 : ℝ) * ε} :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_lt hK₁m measurable_const)
    have hB_meas : MeasurableSet {y ∈ Metric.ball y₀ r | K₂ y < (1 / 2 : ℝ) * ε} :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_lt hK₂m measurable_const)
    calc ENNReal.ofReal (c * (ε ^ (lam₁ + lam₂) * (-Real.log ε) ^ (m₁ + m₂ - 1 - 1)))
        = ENNReal.ofReal (c₁ * (((1 / 2 : ℝ) ^ lam₁ / 2) *
            (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)))) *
          ENNReal.ofReal (c₂ * (((1 / 2 : ℝ) ^ lam₂ / 2) *
            (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)))) := by
          rw [← ENNReal.ofReal_mul hpos₁, hrpow_add]
          congr 1; dsimp [c]; ring
      _ ≤ ENNReal.ofReal (c₁ * (((1 / 2 : ℝ) * ε) ^ lam₁ *
            (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₁ - 1))) *
          ENNReal.ofReal (c₂ * (((1 / 2 : ℝ) * ε) ^ lam₂ *
            (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₂ - 1))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hle₁) (ENNReal.ofReal_le_ofReal hle₂)
      _ ≤ weightedSublevelVolume K₁ w₁ (Metric.ball x₀ r) ((1 / 2 : ℝ) * ε) *
          weightedSublevelVolume K₂ w₂ (Metric.ball y₀ r) ((1 / 2 : ℝ) * ε) :=
          mul_le_mul' hb1h hb2h
      _ = ∫⁻ p in {x ∈ Metric.ball x₀ r | K₁ x < (1 / 2 : ℝ) * ε} ×ˢ
              {y ∈ Metric.ball y₀ r | K₂ y < (1 / 2 : ℝ) * ε},
            ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume) := by
          rw [weightedSublevelVolume_def, weightedSublevelVolume_def]
          exact (hprod_lint _ _ hA_meas hB_meas (sep_subset _ _) (sep_subset _ _)).symm
      _ ≤ ∫⁻ p in ψ ⁻¹' E, ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume) :=
          lintegral_mono_set hsub_lo
  · have hpos₁ : 0 ≤ C₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) :=
      mul_nonneg hC₁.le (rpow_mul_neg_log_pow_pos hε0 hε1).le
    have hA_meas : MeasurableSet {x ∈ Metric.ball x₀ r | K₁ x < ε} :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_lt hK₁m measurable_const)
    have hB_meas : MeasurableSet {y ∈ Metric.ball y₀ r | K₂ y < ε} :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_lt hK₂m measurable_const)
    calc ∫⁻ p in ψ ⁻¹' E, ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume)
        ≤ ∫⁻ p in {x ∈ Metric.ball x₀ r | K₁ x < ε} ×ˢ {y ∈ Metric.ball y₀ r | K₂ y < ε},
            ENNReal.ofReal (w₁ p.1 * w₂ p.2) ∂(volume.prod volume) :=
          lintegral_mono_set hsub_hi
      _ = weightedSublevelVolume K₁ w₁ (Metric.ball x₀ r) ε *
          weightedSublevelVolume K₂ w₂ (Metric.ball y₀ r) ε := by
          rw [weightedSublevelVolume_def, weightedSublevelVolume_def]
          exact hprod_lint _ _ hA_meas hB_meas (sep_subset _ _) (sep_subset _ _)
      _ ≤ ENNReal.ofReal (C₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1))) *
          ENNReal.ofReal (C₂ * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1))) :=
          mul_le_mul' hb1.2 hb2.2
      _ = ENNReal.ofReal (C * (ε ^ (lam₁ + lam₂) * (-Real.log ε) ^ (m₁ + m₂ - 1 - 1))) := by
          rw [← ENNReal.ofReal_mul hpos₁, hrpow_add]
          congr 1; dsimp [C]; ring

/-- Disjoint-block additivity for unweighted local RLCT:
if `K₁ : (ι → ℝ) → ℝ` is nonnegative near `x₀` with local RLCT `(lam₁, m₁)` and
`K₂ : (κ → ℝ) → ℝ` is nonnegative near `y₀` with local RLCT `(lam₂, m₂)`, then
`z ↦ K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr)` on `ι ⊕ κ → ℝ` has local RLCT
`(lam₁ + lam₂, m₁ + m₂ - 1)` at `Sum.elim x₀ y₀` (with no measurability side conditions). -/
theorem hasLocalRLCTAt_add_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K₁ : (ι → ℝ) → ℝ} {K₂ : (κ → ℝ) → ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ}
    {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (hK₁_nn : ∀ᶠ x in 𝓝 x₀, 0 ≤ K₁ x) (hK₂_nn : ∀ᶠ y in 𝓝 y₀, 0 ≤ K₂ y)
    (h₁ : HasLocalRLCTAt K₁ x₀ lam₁ m₁) (h₂ : HasLocalRLCTAt K₂ y₀ lam₂ m₂) :
    HasLocalRLCTAt (fun z : ι ⊕ κ → ℝ ↦ K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr))
      (Sum.elim x₀ y₀) (lam₁ + lam₂) (m₁ + m₂ - 1) := by
  rw [hasLocalRLCTAt_iff] at h₁ h₂
  rcases h₁ with ⟨hlam₁, hm₁, U₁, hU₁, hb₁⟩
  rcases h₂ with ⟨hlam₂, hm₂, U₂, hU₂, hb₂⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hK₁_nn)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₂ hK₂_nn)
  set r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hlam : 0 ≤ lam₁ + lam₂ := add_nonneg hlam₁ hlam₂
  have hm : 1 ≤ m₁ + m₂ - 1 := by omega
  have hm_sub : (m₁ + m₂ - 1) - 1 = (m₁ - 1) + (m₂ - 1) := by omega
  let ψ : ((ι → ℝ) × (κ → ℝ)) ≃ᵐ (ι ⊕ κ → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm
  have hmp : MeasurePreserving ψ (volume.prod volume) volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ ↦ ℝ)
  have hhalf_tendsto :
      Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝 (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      exact mul_pos (by norm_num) hε
  refine hasLocalRLCTAt_of_ball hlam hm hr₀ fun r hr hrr₀ ↦ ?_
  have hr_sub₁ : Metric.ball x₀ r ⊆ U₁ :=
    (Metric.ball_subset_ball (hrr₀.trans (min_le_left r₁ r₂))).trans
      (hr₁_sub.trans inter_subset_left)
  have hr_nn₁ : ∀ x ∈ Metric.ball x₀ r, 0 ≤ K₁ x := fun x hx ↦
    (hr₁_sub (Metric.ball_subset_ball (hrr₀.trans (min_le_left r₁ r₂)) hx)).2
  have hr_sub₂ : Metric.ball y₀ r ⊆ U₂ :=
    (Metric.ball_subset_ball (hrr₀.trans (min_le_right r₁ r₂))).trans
      (hr₂_sub.trans inter_subset_left)
  have hr_nn₂ : ∀ y ∈ Metric.ball y₀ r, 0 ≤ K₂ y := fun y hy ↦
    (hr₂_sub (Metric.ball_subset_ball (hrr₀.trans (min_le_right r₁ r₂)) hy)).2
  rcases hb₁ (Metric.ball x₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr) hr_sub₁ with
    ⟨c₁, C₁, hc₁, hC₁, hbound₁⟩
  rcases hb₂ (Metric.ball y₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr) hr_sub₂ with
    ⟨c₂, C₂, hc₂, hC₂, hbound₂⟩
  have hbound₁_half := (hhalf_tendsto.eventually hbound₁).mono fun ε hε ↦ hε.1
  have hbound₂_half := (hhalf_tendsto.eventually hbound₂).mono fun ε hε ↦ hε.1
  have hsc₁ := eventually_rescale_rpow_neg_log_pow (lam := lam₁) (a := (1 / 2 : ℝ))
    (by norm_num) (m₁ - 1)
  have hsc₂ := eventually_rescale_rpow_neg_log_pow (lam := lam₂) (a := (1 / 2 : ℝ))
    (by norm_num) (m₂ - 1)
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  set c : ℝ := c₁ * ((1 / 2 : ℝ) ^ lam₁ / 2) * (c₂ * ((1 / 2 : ℝ) ^ lam₂ / 2))
  set C : ℝ := C₁ * C₂
  refine ⟨c, C, by positivity, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlt1, hbound₁, hbound₂, hbound₁_half, hbound₂_half,
    hsc₁, hsc₂] with ε (hε0 : (0 : ℝ) < ε) hε1 hb1 hb2 hb1h hb2h hs1 hs2
  set E := {z ∈ Metric.ball (Sum.elim x₀ y₀) r | K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr) < ε}
  have hvol_eq : sublevelVolume (fun z : ι ⊕ κ → ℝ ↦ K₁ (z ∘ Sum.inl) + K₂ (z ∘ Sum.inr))
      (Metric.ball (Sum.elim x₀ y₀) r) ε = (volume.prod volume) (ψ ⁻¹' E) := by
    rw [sublevelVolume_def, ← hmp.measure_preimage_emb ψ.measurableEmbedding]
  have hsub_lo :
      {x ∈ Metric.ball x₀ r | K₁ x < (1 / 2 : ℝ) * ε} ×ˢ
        {y ∈ Metric.ball y₀ r | K₂ y < (1 / 2 : ℝ) * ε} ⊆ ψ ⁻¹' E := by
    rintro ⟨x, y⟩ ⟨⟨hx, hKx⟩, ⟨hy, hKy⟩⟩
    simp only [E, mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff hr, Sum.forall,
      ψ, MeasurableEquiv.sumPiEquivProdPi] at hx hy ⊢
    refine ⟨⟨hx, hy⟩, ?_⟩
    change K₁ x + K₂ y < ε
    linarith
  have hsub_hi :
      ψ ⁻¹' E ⊆ {x ∈ Metric.ball x₀ r | K₁ x < ε} ×ˢ {y ∈ Metric.ball y₀ r | K₂ y < ε} := by
    rintro ⟨x, y⟩ hxy
    simp only [E, mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff hr, Sum.forall,
      ψ, MeasurableEquiv.sumPiEquivProdPi] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hsum⟩
    have hx_ball : x ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; exact hx
    have hy_ball : y ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; exact hy
    have h1 : 0 ≤ K₁ x := hr_nn₁ x hx_ball
    have h2 : 0 ≤ K₂ y := hr_nn₂ y hy_ball
    change K₁ x + K₂ y < ε at hsum
    exact ⟨⟨hx_ball, by linarith⟩, ⟨hy_ball, by linarith⟩⟩
  have hrpow_add : ε ^ (lam₁ + lam₂) * (-Real.log ε) ^ (m₁ + m₂ - 1 - 1) =
      (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)) := by
    rw [Real.rpow_add hε0, hm_sub, pow_add]
    ring
  rw [hvol_eq]
  constructor
  · have hpos₁ : 0 ≤ c₁ * (((1 / 2 : ℝ) ^ lam₁ / 2) * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1))) :=
      mul_nonneg hc₁.le (mul_nonneg (by positivity) (rpow_mul_neg_log_pow_pos hε0 hε1).le)
    have hle₁ : c₁ * (((1 / 2 : ℝ) ^ lam₁ / 2) * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1))) ≤
        c₁ * (((1 / 2 : ℝ) * ε) ^ lam₁ * (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₁ - 1)) :=
      mul_le_mul_of_nonneg_left hs1.1 hc₁.le
    have hle₂ : c₂ * (((1 / 2 : ℝ) ^ lam₂ / 2) * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1))) ≤
        c₂ * (((1 / 2 : ℝ) * ε) ^ lam₂ * (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₂ - 1)) :=
      mul_le_mul_of_nonneg_left hs2.1 hc₂.le
    calc ENNReal.ofReal (c * (ε ^ (lam₁ + lam₂) * (-Real.log ε) ^ (m₁ + m₂ - 1 - 1)))
        = ENNReal.ofReal (c₁ * (((1 / 2 : ℝ) ^ lam₁ / 2) *
            (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)))) *
          ENNReal.ofReal (c₂ * (((1 / 2 : ℝ) ^ lam₂ / 2) *
            (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)))) := by
          rw [← ENNReal.ofReal_mul hpos₁, hrpow_add]
          congr 1; dsimp [c]; ring
      _ ≤ ENNReal.ofReal (c₁ * (((1 / 2 : ℝ) * ε) ^ lam₁ *
            (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₁ - 1))) *
          ENNReal.ofReal (c₂ * (((1 / 2 : ℝ) * ε) ^ lam₂ *
            (-Real.log ((1 / 2 : ℝ) * ε)) ^ (m₂ - 1))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hle₁) (ENNReal.ofReal_le_ofReal hle₂)
      _ ≤ sublevelVolume K₁ (Metric.ball x₀ r) ((1 / 2 : ℝ) * ε) *
          sublevelVolume K₂ (Metric.ball y₀ r) ((1 / 2 : ℝ) * ε) :=
          mul_le_mul' hb1h hb2h
      _ = (volume.prod volume)
            ({x ∈ Metric.ball x₀ r | K₁ x < (1 / 2 : ℝ) * ε} ×ˢ
              {y ∈ Metric.ball y₀ r | K₂ y < (1 / 2 : ℝ) * ε}) := by
          rw [sublevelVolume_def, sublevelVolume_def, Measure.prod_prod]
      _ ≤ (volume.prod volume) (ψ ⁻¹' E) := measure_mono hsub_lo
  · have hpos₁ : 0 ≤ C₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) :=
      mul_nonneg hC₁.le (rpow_mul_neg_log_pow_pos hε0 hε1).le
    calc (volume.prod volume) (ψ ⁻¹' E)
        ≤ (volume.prod volume)
            ({x ∈ Metric.ball x₀ r | K₁ x < ε} ×ˢ {y ∈ Metric.ball y₀ r | K₂ y < ε}) :=
          measure_mono hsub_hi
      _ = sublevelVolume K₁ (Metric.ball x₀ r) ε * sublevelVolume K₂ (Metric.ball y₀ r) ε := by
          rw [sublevelVolume_def, sublevelVolume_def, Measure.prod_prod]
      _ ≤ ENNReal.ofReal (C₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1))) *
          ENNReal.ofReal (C₂ * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1))) :=
          mul_le_mul' hb1.2 hb2.2
      _ = ENNReal.ofReal (C * (ε ^ (lam₁ + lam₂) * (-Real.log ε) ^ (m₁ + m₂ - 1 - 1))) := by
          rw [← ENNReal.ofReal_mul hpos₁, hrpow_add]
          congr 1; dsimp [C]; ring

/-- Finite indexed disjoint-block additivity: for `n ≥ 1` blocks indexed by
`i : Fin n` on finite coordinate types `κ i`, if each `K i` is nonnegative near `x₀ i` and has
local RLCT `(lam i, m i)` at `x₀ i`, then the separated sum
`z ↦ ∑ i, K i (fun a ↦ z ⟨i, a⟩)` on `(Σ i : Fin n, κ i) → ℝ` has local RLCT
`(∑ i, lam i, (∑ i, m i) - n + 1)` at `fun ⟨i, a⟩ ↦ x₀ i a`. -/
theorem hasLocalRLCTAt_fin_sum_blocks :
    ∀ {n : ℕ}, 1 ≤ n →
      ∀ {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
        {K : ∀ i : Fin n, (κ i → ℝ) → ℝ}
        {x₀ : ∀ i : Fin n, κ i → ℝ}
        {lam : Fin n → ℝ} {m : Fin n → ℕ},
        (∀ i : Fin n, ∀ᶠ x in 𝓝 (x₀ i), 0 ≤ K i x) →
        (∀ i : Fin n, HasLocalRLCTAt (K i) (x₀ i) (lam i) (m i)) →
        HasLocalRLCTAt (fun z : (Σ i : Fin n, κ i) → ℝ ↦ ∑ i : Fin n, K i (fun a ↦ z ⟨i, a⟩))
          (fun p : Σ i : Fin n, κ i ↦ x₀ p.1 p.2)
          (∑ i : Fin n, lam i) ((∑ i : Fin n, m i) - n + 1)
  | 0, hn, _, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, _, κ, _, K, x₀, lam, m, _, hK => by
    let e : (Σ i : Fin 1, κ i) ≃ κ 0 :=
      { toFun := fun ⟨i, a⟩ ↦ (Fin.eq_zero i) ▸ a
        invFun := fun a ↦ ⟨0, a⟩
        left_inv := fun ⟨i, a⟩ ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hcomp := (hK 0).comp_equiv e
    have hm0 : 1 ≤ m 0 := (hasLocalRLCTAt_iff.mp (hK 0)).2.1
    have hmeq : (∑ i : Fin 1, m i) - 1 + 1 = m 0 := by simp; omega
    have hlameq : ∑ i : Fin 1, lam i = lam 0 := by simp
    rw [hmeq, hlameq]
    have hx₀_eq : (fun p : Σ i : Fin 1, κ i ↦ x₀ p.1 p.2) = x₀ 0 ∘ e := by
      funext ⟨i, a⟩; fin_cases i; rfl
    rw [hx₀_eq]
    refine hcomp.congr_asympEquiv
      (localAsympEquivAt_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_))
    simp only [Fin.sum_univ_one]
    rfl
  | n + 2, _, κ, _, K, x₀, lam, m, hnn, hK => by
    let κ' : Fin (n + 1) → Type _ := fun i ↦ κ i.castSucc
    let K' : ∀ i : Fin (n + 1), (κ' i → ℝ) → ℝ := fun i ↦ K i.castSucc
    let x₀' : ∀ i : Fin (n + 1), κ' i → ℝ := fun i ↦ x₀ i.castSucc
    let lam' : Fin (n + 1) → ℝ := fun i ↦ lam i.castSucc
    let m' : Fin (n + 1) → ℕ := fun i ↦ m i.castSucc
    have ih := hasLocalRLCTAt_fin_sum_blocks (n := n + 1) (by omega)
      (κ := κ') (K := K') (x₀ := x₀') (lam := lam') (m := m')
      (fun i ↦ hnn i.castSucc) (fun i ↦ hK i.castSucc)
    have hlast := hK (Fin.last (n + 1))
    have hnn_ih : ∀ᶠ z in 𝓝 (fun p : Σ i : Fin (n + 1), κ' i ↦ x₀' p.1 p.2),
        0 ≤ ∑ i : Fin (n + 1), K' i (fun a ↦ z ⟨i, a⟩) := by
      have hall : ∀ i : Fin (n + 1),
          ∀ᶠ z in 𝓝 (fun p : Σ j : Fin (n + 1), κ' j ↦ x₀' p.1 p.2),
            0 ≤ K' i (fun a ↦ z ⟨i, a⟩) := fun i ↦ by
        have hcont : Continuous (fun z : (Σ j : Fin (n + 1), κ' j) → ℝ ↦
            fun a : κ' i ↦ z ⟨i, a⟩) :=
          continuous_pi fun a ↦ continuous_apply (Sigma.mk (α := Fin (n + 1)) (β := κ') i a)
        exact (hcont.continuousAt (x := fun p : Σ j : Fin (n + 1), κ' j ↦ x₀' p.1 p.2)).eventually
          (hnn i.castSucc)
      filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦ hall i] with z hz
      exact Finset.sum_nonneg fun i _ ↦ hz i (Finset.mem_univ i)
    have hadd := hasLocalRLCTAt_add_blocks hnn_ih (hnn (Fin.last (n + 1))) ih hlast
    let toF : (Σ i : Fin (n + 2), κ i) → (Σ i : Fin (n + 1), κ' i) ⊕ κ (Fin.last (n + 1)) :=
      fun ⟨i, a⟩ ↦
        Fin.lastCases (motive := fun j ↦ κ j → (Σ i : Fin (n + 1), κ' i) ⊕ κ (Fin.last (n + 1)))
          (fun b ↦ Sum.inr b)
          (fun j b ↦ Sum.inl (Sigma.mk (α := Fin (n + 1)) (β := κ') j b)) i a
    let invF : ((Σ i : Fin (n + 1), κ' i) ⊕ κ (Fin.last (n + 1))) → (Σ i : Fin (n + 2), κ i) :=
      fun s ↦ match s with
        | Sum.inl ⟨j, b⟩ => ⟨j.castSucc, b⟩
        | Sum.inr b => ⟨Fin.last (n + 1), b⟩
    let e : (Σ i : Fin (n + 2), κ i) ≃ (Σ i : Fin (n + 1), κ' i) ⊕ κ (Fin.last (n + 1)) :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨i, a⟩ ↦ by
          refine Fin.lastCases (motive := fun j ↦ ∀ b : κ j, invF (toF ⟨j, b⟩) = ⟨j, b⟩)
            ?_ ?_ i a
          · intro b; simp [toF, invF]
          · intro j b; simp [toF, invF]
        right_inv := fun s ↦ by
          rcases s with ⟨j, b⟩ | b
          · simp [toF, invF]
          · simp [toF, invF] }
    have hcomp := hadd.comp_equiv e
    have hsum_lam :
        ∑ i : Fin (n + 2), lam i = (∑ i : Fin (n + 1), lam' i) + lam (Fin.last (n + 1)) :=
      Fin.sum_univ_castSucc lam
    have hsum_m_ge : n + 1 ≤ ∑ i : Fin (n + 1), m' i := by
      have h1 : ∑ _i : Fin (n + 1), (1 : ℕ) ≤ ∑ i : Fin (n + 1), m' i :=
        Finset.sum_le_sum fun i _ ↦ (hasLocalRLCTAt_iff.mp (hK i.castSucc)).2.1
      simpa using h1
    have hsum_m_eq : ∑ i : Fin (n + 1), m i.castSucc = ∑ i : Fin (n + 1), m' i := rfl
    have hsum_m : (∑ i : Fin (n + 2), m i) - (n + 2) + 1 =
        ((∑ i : Fin (n + 1), m' i) - (n + 1) + 1) + m (Fin.last (n + 1)) - 1 := by
      rw [Fin.sum_univ_castSucc m, hsum_m_eq]
      have hm_last : 1 ≤ m (Fin.last (n + 1)) := (hasLocalRLCTAt_iff.mp hlast).2.1
      omega
    have hx₀_eq : (fun p : Σ i : Fin (n + 2), κ i ↦ x₀ p.1 p.2) =
        Sum.elim (fun p : Σ i : Fin (n + 1), κ' i ↦ x₀' p.1 p.2) (x₀ (Fin.last (n + 1))) ∘ e := by
      funext ⟨i, a⟩
      refine Fin.lastCases
        (motive := fun j ↦ ∀ b : κ j,
          x₀ j b = Sum.elim (fun p : Σ k : Fin (n + 1), κ' k ↦ x₀' p.1 p.2)
            (x₀ (Fin.last (n + 1))) (e ⟨j, b⟩))
        ?_ ?_ i a
      · intro b; simp [e, toF]
      · intro j b; simp [e, toF, x₀']
    rw [hsum_lam, hsum_m, hx₀_eq]
    refine hcomp.congr_asympEquiv
      (localAsympEquivAt_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_))
    dsimp only
    rw [Fin.sum_univ_castSucc (fun i : Fin (n + 2) ↦ K i (fun a ↦ z ⟨i, a⟩))]
    rfl

/-- Ambient `Finset` disjoint-subset block additivity: for pairwise disjoint subsets
`B : Fin n → Finset ι` (`1 ≤ n`) of an ambient finite coordinate type `ι`, if `K` is locally
asymptotically equivalent at `x₀` to `x ↦ ∑ i, K_blk i (fun a : B i ↦ x a.1)` where each block
`K_blk i` is nonnegative near `fun a ↦ x₀ a.1` and has local RLCT `(lam i, m i)`, then `K` has
local RLCT `(∑ i, lam i, (∑ i, m i) - n + 1)` at `x₀` (even when `⋃ i, B i ≠ univ` or some `B i`
are empty). -/
theorem hasLocalRLCTAt_finset_disjoint_blocks {n : ℕ} {ι : Type*} [Fintype ι]
    {B : Fin n → Finset ι} (hn : 1 ≤ n)
    (hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (B i) (B j)))
    {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {K_blk : ∀ i : Fin n, (B i → ℝ) → ℝ} {lam : Fin n → ℝ} {m : Fin n → ℕ}
    (hK_equiv : LocalAsympEquivAt K (fun x ↦ ∑ i : Fin n, K_blk i (fun a ↦ x a.1)) x₀)
    (hnn : ∀ i : Fin n, ∀ᶠ u in 𝓝 (fun a : B i ↦ x₀ a.1), 0 ≤ K_blk i u)
    (hK_blk : ∀ i : Fin n, HasLocalRLCTAt (K_blk i) (fun a : B i ↦ x₀ a.1) (lam i) (m i)) :
    HasLocalRLCTAt K x₀ (∑ i : Fin n, lam i) ((∑ i : Fin n, m i) - n + 1) := by
  classical
  let U : Finset ι := Finset.univ.biUnion B
  let toSum : ι → (Σ i : Fin n, B i) ⊕ {a : ι // a ∉ U} := fun a ↦
    if ha : a ∈ U then
      let h := Finset.mem_biUnion.mp ha
      Sum.inl ⟨Classical.choose h, ⟨a, (Classical.choose_spec h).2⟩⟩
    else Sum.inr ⟨a, ha⟩
  let ofSum : ((Σ i : Fin n, B i) ⊕ {a : ι // a ∉ U}) → ι
    | Sum.inl ⟨_, b⟩ => b.1
    | Sum.inr b => b.1
  have hleft : Function.LeftInverse ofSum toSum := fun a ↦ by
    dsimp [toSum]
    split_ifs <;> rfl
  have hright : Function.RightInverse ofSum toSum := fun s ↦ by
    rcases s with ⟨i, ⟨a, hai⟩⟩ | ⟨a, ha⟩
    · have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hai⟩
      have hj : Classical.choose (Finset.mem_biUnion.mp haU) = i := by
        by_contra hne
        have hdisj_ji := hdisj hne
        exact Finset.disjoint_left.mp hdisj_ji
          (Classical.choose_spec (Finset.mem_biUnion.mp haU)).2 hai
      dsimp [ofSum, toSum]
      simp only [haU, ↓reduceDIte]
      congr 1
      cases hj
      rfl
    · dsimp [ofSum, toSum]
      simp only [ha, ↓reduceDIte]
  let e : ι ≃ (Σ i : Fin n, B i) ⊕ {a : ι // a ∉ U} :=
    { toFun := toSum
      invFun := ofSum
      left_inv := hleft
      right_inv := hright }
  have hsum := hasLocalRLCTAt_fin_sum_blocks hn hnn hK_blk
  have hext := hsum.sum_inl (fun b : {a : ι // a ∉ U} ↦ x₀ b.1)
  have hcomp := hext.comp_equiv e
  have hx₀_eq : Sum.elim (fun p : Σ i : Fin n, B i ↦ x₀ p.2.1)
      (fun b : {a : ι // a ∉ U} ↦ x₀ b.1) ∘ e = x₀ := by
    funext a
    change Sum.elim (fun p : Σ i : Fin n, B i ↦ x₀ p.2.1)
      (fun b : {a : ι // a ∉ U} ↦ x₀ b.1) (toSum a) = x₀ a
    dsimp [toSum]
    split_ifs <;> rfl
  rw [hx₀_eq] at hcomp
  exact hcomp.congr_asympEquiv hK_equiv

/-- Two-or-more-block specialization of `hasLocalRLCTAt_finset_disjoint_blocks`. -/
theorem hasLocalRLCTAt_finset_disjoint_blocks_of_two_le {n : ℕ} {ι : Type*} [Fintype ι]
    {B : Fin n → Finset ι} (hn : 2 ≤ n)
    (hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (B i) (B j)))
    {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {K_blk : ∀ i : Fin n, (B i → ℝ) → ℝ} {lam : Fin n → ℝ} {m : Fin n → ℕ}
    (hK_equiv : LocalAsympEquivAt K (fun x ↦ ∑ i : Fin n, K_blk i (fun a ↦ x a.1)) x₀)
    (hnn : ∀ i : Fin n, ∀ᶠ u in 𝓝 (fun a : B i ↦ x₀ a.1), 0 ≤ K_blk i u)
    (hK_blk : ∀ i : Fin n, HasLocalRLCTAt (K_blk i) (fun a : B i ↦ x₀ a.1) (lam i) (m i)) :
    HasLocalRLCTAt K x₀ (∑ i : Fin n, lam i) ((∑ i : Fin n, m i) - n + 1) :=
  hasLocalRLCTAt_finset_disjoint_blocks (by omega) hdisj hK_equiv hnn hK_blk

/-- An empty coordinate block `B = ∅` on which `K_blk` vanishes has local RLCT `(0, 1)`. -/
theorem hasLocalRLCTAt_empty_block {ι : Type*} {B : Finset ι}
    (hB : B = ∅) {K_blk : (B → ℝ) → ℝ} {u₀ : B → ℝ} (hK0 : K_blk u₀ = 0) :
    HasLocalRLCTAt K_blk u₀ 0 1 := by
  have : IsEmpty B := ⟨fun a ↦ by simpa [hB] using a.2⟩
  have hzero : K_blk = fun _ : B → ℝ ↦ 0 := by
    funext u; rw [Subsingleton.elim u u₀, hK0]
  rw [hzero]
  exact hasLocalRLCTAt_const_zero u₀

/-- Sum of `lam` over `Fin n` equals the sum over a subset `s` when `lam` vanishes outside `s`. -/
lemma sum_lam_filter_eq {n : ℕ} {s : Finset (Fin n)} {lam : Fin n → ℝ}
    (hzero : ∀ i ∉ s, lam i = 0) :
    ∑ i : Fin n, lam i = ∑ i ∈ s, lam i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  intro i _ hi
  exact hzero i hi

/-- Multiplicity formula `(∑ i, m i) - n + 1` is invariant under omitting `m i = 1` blocks
outside a nonempty subset `s`. -/
lemma sum_m_filter_sub_eq {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {m : Fin n → ℕ}
    (hm : ∀ i ∈ s, 1 ≤ m i) (hone : ∀ i ∉ s, m i = 1) :
    (∑ i : Fin n, m i) - n + 1 = (∑ i ∈ s, m i) - s.card + 1 := by
  classical
  have hsplit := Finset.sum_sdiff (s₁ := s) (s₂ := (Finset.univ : Finset (Fin n)))
    (Finset.subset_univ s) (f := m)
  have hsdiff : ∑ i ∈ Finset.univ \ s, m i = n - s.card := by
    have hconst : ∑ i ∈ Finset.univ \ s, m i = ∑ _i ∈ Finset.univ \ s, (1 : ℕ) :=
      Finset.sum_congr rfl fun i hi ↦ hone i (Finset.mem_sdiff.mp hi).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  have hs_le : s.card ≤ ∑ i ∈ s, m i := by
    calc s.card = ∑ _i ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ s, m i := Finset.sum_le_sum fun i hi ↦ hm i hi
  have hscard_le : s.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ s
  have hspos : 1 ≤ s.card := Finset.Nonempty.card_pos hs
  rw [← hsplit, hsdiff]
  omega

/-- Ambient `Finset` disjoint-block additivity with omitted zero/empty blocks: if active blocks
`i ∈ s` (`s.Nonempty`) have local RLCTs `(lam i, m i)` and inactive blocks `i ∉ s` have
`K_blk i = 0` (formally assigned `(0, 1)`), then `K` has local RLCT
`(∑ i ∈ s, lam i, (∑ i ∈ s, m i) - s.card + 1)`. -/
theorem hasLocalRLCTAt_finset_disjoint_blocks_filter {n : ℕ} {ι : Type*} [Fintype ι]
    {B : Fin n → Finset ι} {s : Finset (Fin n)} (hs : s.Nonempty)
    (hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (B i) (B j)))
    {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {K_blk : ∀ i : Fin n, (B i → ℝ) → ℝ} {lam : Fin n → ℝ} {m : Fin n → ℕ}
    (hK_equiv : LocalAsympEquivAt K (fun x ↦ ∑ i : Fin n, K_blk i (fun a ↦ x a.1)) x₀)
    (hnn : ∀ i ∈ s, ∀ᶠ u in 𝓝 (fun a : B i ↦ x₀ a.1), 0 ≤ K_blk i u)
    (hK_blk : ∀ i ∈ s, HasLocalRLCTAt (K_blk i) (fun a : B i ↦ x₀ a.1) (lam i) (m i))
    (hzero : ∀ i ∉ s, K_blk i = fun _ ↦ 0) :
    HasLocalRLCTAt K x₀ (∑ i ∈ s, lam i) ((∑ i ∈ s, m i) - s.card + 1) := by
  classical
  have hn : 1 ≤ n := by
    rcases hs with ⟨i, _⟩
    exact Fin.pos i
  let lam' : Fin n → ℝ := fun i ↦ if i ∈ s then lam i else 0
  let m' : Fin n → ℕ := fun i ↦ if i ∈ s then m i else 1
  have hnn' : ∀ i : Fin n, ∀ᶠ u in 𝓝 (fun a : B i ↦ x₀ a.1), 0 ≤ K_blk i u := fun i ↦ by
    by_cases hi : i ∈ s
    · exact hnn i hi
    · rw [hzero i hi]
      exact Eventually.of_forall fun _ ↦ le_rfl
  have hK_blk' : ∀ i : Fin n,
      HasLocalRLCTAt (K_blk i) (fun a : B i ↦ x₀ a.1) (lam' i) (m' i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [lam', m', hi] using hK_blk i hi
    · simp only [lam', m', hi, ↓reduceIte]
      rw [hzero i hi]
      exact hasLocalRLCTAt_const_zero _
  have hmain := hasLocalRLCTAt_finset_disjoint_blocks hn hdisj hK_equiv hnn' hK_blk'
  have hlam_eq : ∑ i : Fin n, lam' i = ∑ i ∈ s, lam i := by
    rw [sum_lam_filter_eq (s := s) (fun i hi ↦ by simp [lam', hi])]
    refine Finset.sum_congr rfl fun i hi ↦ by simp [lam', hi]
  have hm_eq : (∑ i : Fin n, m' i) - n + 1 = (∑ i ∈ s, m i) - s.card + 1 := by
    have hsum_m := sum_m_filter_sub_eq (m := m') hs
      (fun i hi ↦ by simpa [m', hi] using (hasLocalRLCTAt_iff.mp (hK_blk i hi)).2.1)
      (fun i hi ↦ by simp [m', hi])
    rw [hsum_m]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ by simp [m', hi]
  rwa [hlam_eq, hm_eq] at hmain

private lemma hasLocalRLCTAt_sq_fin1 :
    HasLocalRLCTAt (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) 0 (1 / 2) 1 := by
  refine hasLocalRLCTAt_of_ball (by norm_num) le_rfl one_pos fun r hr _ ↦ ?_
  refine ⟨2, 2, two_pos, two_pos, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < r ^ 2 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sq_pos_of_pos hr))
  let φ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving φ volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε0 : (0 : ℝ) < ε) hεr2
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hs_lt_r : Real.sqrt ε < r := by
    have : (Real.sqrt ε) ^ 2 < r ^ 2 := by rw [Real.sq_sqrt hε0.le]; exact hεr2
    nlinarith [hs_pos, hr]
  have hset : φ ⁻¹' Ioo (-Real.sqrt ε) (Real.sqrt ε) =
      {x ∈ Metric.ball (0 : Fin 1 → ℝ) r | (x 0) ^ 2 < ε} := by
    ext x
    simp only [φ, MeasurableEquiv.funUnique, mem_preimage, mem_Ioo, mem_ofPred_eq,
      Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_one, Pi.zero_apply, Real.dist_eq,
      sub_zero]
    constructor
    · intro hx
      have habs : |x 0| < Real.sqrt ε := abs_lt.mpr hx
      refine ⟨habs.trans hs_lt_r, ?_⟩
      have hsq' : (x 0) ^ 2 < (Real.sqrt ε) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
      rwa [Real.sq_sqrt hε0.le] at hsq'
    · rintro ⟨_, hxk⟩
      have habs : |x 0| < Real.sqrt ε := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hxk
      exact abs_lt.mp habs
  have hvol : sublevelVolume (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) (Metric.ball 0 r) ε =
      ENNReal.ofReal (2 * (ε ^ (1 / 2 : ℝ) * (-Real.log ε) ^ (1 - 1))) := by
    rw [sublevelVolume_def, ← hset, hmp.measure_preimage_emb φ.measurableEmbedding,
      Real.volume_Ioo, Nat.sub_self, pow_zero, mul_one, ← Real.sqrt_eq_rpow]
    congr 1; ring
  exact ⟨hvol.ge, hvol.le⟩

/-- Non-vacuity and sharpness witness on `Fin 1 ⊕ Fin 1 → ℝ`: the separated sum of two squares
has local RLCT `(1 / 2 + 1 / 2, 1 + 1 - 1) = (1, 1)`, whereas dropping the second block yields
`(1 / 2, 1) ≠ (1, 1)`. -/
theorem exists_blockAdditivity_and_not_fin2 :
    HasLocalRLCTAt (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ (z (Sum.inl 0)) ^ 2 + (z (Sum.inr 0)) ^ 2) 0 1 1 ∧
      ¬ HasLocalRLCTAt (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ (z (Sum.inl 0)) ^ 2) 0 1 1 := by
  have hadd := hasLocalRLCTAt_add_blocks
    (Eventually.of_forall fun x : Fin 1 → ℝ ↦ sq_nonneg (x 0))
    (Eventually.of_forall fun y : Fin 1 → ℝ ↦ sq_nonneg (y 0))
    hasLocalRLCTAt_sq_fin1 hasLocalRLCTAt_sq_fin1
  have hzero_elim : (Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)) = 0 := by
    funext s; rcases s with i | i <;> rfl
  have hadd' : HasLocalRLCTAt
      (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ (z (Sum.inl 0)) ^ 2 + (z (Sum.inr 0)) ^ 2) 0 1 1 := by
    have hlam : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hm : (1 : ℕ) + 1 - 1 = 1 := rfl
    rwa [hzero_elim, hlam, hm] at hadd
  refine ⟨hadd', fun hbad ↦ ?_⟩
  have h1 := hasLocalRLCTAt_sq_fin1.sum_inl (0 : Fin 1 → ℝ)
  rw [hzero_elim] at h1
  have := (h1.unique hbad).1
  norm_num at this

/-- Non-vacuity and sharpness witness for ambient `Finset` disjoint-block additivity on
`Fin 3 → ℝ`: taking `B 0 = {0}`, `B 1 = {1}`, and empty block `B 2 = ∅` leaves coordinate `2`
outside all blocks, yet `(x 0) ^ 2 + (x 1) ^ 2` has local RLCT `(1, 1)`, whereas omitting the
second block yields `(1 / 2, 1) ≠ (1, 1)`. -/
theorem exists_finset_disjoint_blocks_and_not_fin3 :
    HasLocalRLCTAt (fun x : Fin 3 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2) 0 1 1 ∧
      ¬ HasLocalRLCTAt (fun x : Fin 3 → ℝ ↦ (x 0) ^ 2) 0 1 1 := by
  let B : Fin 3 → Finset (Fin 3) := ![({0} : Finset (Fin 3)), {1}, ∅]
  have hdisj : Pairwise (fun i j : Fin 3 ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B]
  let K_blk : ∀ i : Fin 3, (B i → ℝ) → ℝ := fun i u ↦
    match i with
    | 0 => (u ⟨0, by simp [B]⟩) ^ 2
    | 1 => (u ⟨1, by simp [B]⟩) ^ 2
    | 2 => 0
  let s : Finset (Fin 3) := {0, 1}
  have hK_equiv : LocalAsympEquivAt (fun x : Fin 3 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2)
      (fun x ↦ ∑ i : Fin 3, K_blk i (fun a ↦ x a.1)) 0 := by
    refine localAsympEquivAt_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    simp [Fin.sum_univ_three, K_blk, add_zero]
  have hnn : ∀ i ∈ s, ∀ᶠ u in 𝓝 (fun a : B i ↦ (0 : Fin 3 → ℝ) a.1), 0 ≤ K_blk i u := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · exact Eventually.of_forall fun u ↦ sq_nonneg _
    · rcases Finset.mem_singleton.mp hi1 with rfl
      exact Eventually.of_forall fun u ↦ sq_nonneg _
  have hK_blk : ∀ i ∈ s,
      HasLocalRLCTAt (K_blk i) (fun a : B i ↦ (0 : Fin 3 → ℝ) a.1) (1 / 2) 1 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · let e0 : B 0 ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨0, by simp [B]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have : x = 0 := by simpa [B] using hx
            subst this; rfl
          right_inv := fun j ↦ by fin_cases j; rfl }
      refine (hasLocalRLCTAt_sq_fin1.comp_equiv e0).congr_asympEquiv
        (localAsympEquivAt_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_))
      dsimp [K_blk, e0]
    · rcases Finset.mem_singleton.mp hi1 with rfl
      let e1 : B 1 ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨1, by simp [B]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have : x = 1 := by simpa [B] using hx
            subst this; rfl
          right_inv := fun j ↦ by fin_cases j; rfl }
      refine (hasLocalRLCTAt_sq_fin1.comp_equiv e1).congr_asympEquiv
        (localAsympEquivAt_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_))
      dsimp [K_blk, e1]
  have hmain := hasLocalRLCTAt_finset_disjoint_blocks_filter (B := B)
    (hs := ⟨0, by simp [s]⟩) (s := s) hdisj hK_equiv hnn hK_blk (fun i hi ↦ by
      fin_cases i <;> simp [s, K_blk] at hi ⊢)
  have hlam : (∑ _i ∈ s, (1 / 2 : ℝ)) = 1 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp [s, Finset.sum_pair h01]
    norm_num
  have hm : (∑ _i ∈ s, (1 : ℕ)) - s.card + 1 = 1 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp [s, Finset.card_pair h01]
  rw [hlam, hm] at hmain
  refine ⟨hmain, fun hbad ↦ ?_⟩
  let e3 : Fin 3 ≃ Fin 1 ⊕ Fin 2 :=
    { toFun := fun i ↦ match i with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1
      invFun := fun s ↦ match s with | Sum.inl _ => 0 | Sum.inr 0 => 1 | Sum.inr 1 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with i | j
        · fin_cases i; rfl
        · fin_cases j <;> rfl }
  have h0 : HasLocalRLCTAt (fun x : Fin 3 → ℝ ↦ (x 0) ^ 2) 0 (1 / 2) 1 := by
    have hs1 := (hasLocalRLCTAt_sq_fin1.sum_inl (0 : Fin 2 → ℝ)).comp_equiv e3
    have hz : Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) ∘ e3 = 0 := by
      funext i; fin_cases i <;> rfl
    rw [hz] at hs1
    refine hs1.congr_asympEquiv
      (localAsympEquivAt_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_))
    simp [e3]
  have := (h0.unique hbad).1
  norm_num at this

end BlockAdditivity

end PaperLib.ProbabilityTheory
