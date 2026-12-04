module

public import PaperLib.Probability.ContactProcessPhaseTransition.EdgeSpeed
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonMerge

/-!
# Superposition Paths and Hybrid Edge Interpolation

This module establishes deterministic path properties of the Poisson-stream superposition
`ProbabilityTheory.superposeSample` and defines the hybrid interpolated contact process
`ProbabilityTheory.hybridInfected` / `ProbabilityTheory.hybridRightEdge`, which runs at rate
`rate₁ + δ` on `[0, k]` and at rate `rate₁` on `[k, n]`.

## Main declarations
* `ProbabilityTheory.tendsto_streamPartialSum_mergeStream`,
  `ProbabilityTheory.hasActiveArrow_superposeSample_iff`,
  `ProbabilityTheory.hasOpenPath_superposeSample_of_fst`.
* `ProbabilityTheory.halfLineRightEdge_superpose_truncate_fst`,
  `ProbabilityTheory.halfLineRightEdge_superpose_truncate_both`.
* `ProbabilityTheory.hybridInfected`, `ProbabilityTheory.hybridRightEdge`,
  `ProbabilityTheory.ae_hybridRightEdge_bounds`, `ProbabilityTheory.integrable_hybridRightEdge`,
  `ProbabilityTheory.ae_hybridRightEdge_zero_eq`, `ProbabilityTheory.ae_hybridRightEdge_self_eq`,
  `ProbabilityTheory.ae_hybridRightEdge_le_succ`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Deterministic divergence and superposition path properties -/

section SuperpositionPaths

private theorem nextPair_step_invariant {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w₁ w₂ : ℕ → ℝ} (h₁ : ∀ k, 0 ≤ w₁ k) (h₂ : ∀ k, 0 ≤ w₂ k) (n : ℕ) :
    let z := (nextPair p)^[n] (w₁, w₂)
    let S := streamPartialSum n (mergeStream p (w₁, w₂))
    ∃ c₁ c₂ : ℕ, c₁ + c₂ = n ∧
      0 ≤ z.1 0 ∧ z.1 0 ≤ w₁ c₁ ∧ (∀ k, z.1 (k + 1) = w₁ (c₁ + 1 + k)) ∧
      p * S + z.1 0 = streamPartialSum (c₁ + 1) w₁ ∧
      0 ≤ z.2 0 ∧ z.2 0 ≤ w₂ c₂ ∧ (∀ k, z.2 (k + 1) = w₂ (c₂ + 1 + k)) ∧
      (1 - p) * S + z.2 0 = streamPartialSum (c₂ + 1) w₂ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  induction n with
  | zero =>
    refine ⟨0, 0, rfl, h₁ 0, le_rfl, fun k ↦ by simp [Nat.add_comm], ?_,
      h₂ 0, le_rfl, fun k ↦ by simp [Nat.add_comm], ?_⟩
    · simp [streamPartialSum_succ, max_eq_left (h₁ 0)]
    · simp [streamPartialSum_succ, max_eq_left (h₂ 0)]
  | succ n ih =>
    rcases ih with ⟨c₁, c₂, hsum, h10, h1le, h1tail, h1eq, h20, h2le, h2tail, h2eq⟩
    let z := (nextPair p)^[n] (w₁, w₂)
    let S := streamPartialSum n (mergeStream p (w₁, w₂))
    have hstep_val : mergeStream p (w₁, w₂) n = min (z.1 0 / p) (z.2 0 / (1 - p)) := by
      change min (max (z.1 0) 0 / p) (max (z.2 0) 0 / (1 - p)) = _
      rw [max_eq_left h10, max_eq_left h20]
    have hstep_nn : 0 ≤ mergeStream p (w₁, w₂) n := by
      rw [hstep_val]
      exact le_min (div_nonneg h10 hp0.le) (div_nonneg h20 h1p.le)
    have hS_succ : streamPartialSum (n + 1) (mergeStream p (w₁, w₂)) =
        S + min (z.1 0 / p) (z.2 0 / (1 - p)) := by
      rw [streamPartialSum_succ, max_eq_left hstep_nn, hstep_val]
    have hz_succ : (nextPair p)^[n + 1] (w₁, w₂) = nextPair p z :=
      Function.iterate_succ_apply' _ _ _
    by_cases hcmp : z.1 0 / p ≤ z.2 0 / (1 - p)
    · have hmin : min (z.1 0 / p) (z.2 0 / (1 - p)) = z.1 0 / p := min_eq_left hcmp
      have hnp : nextPair p z = (fun k ↦ z.1 (k + 1),
          consStream (z.2 0 - ((1 - p) / p) * z.1 0, fun k ↦ z.2 (k + 1))) := by
        change (if max (z.1 0) 0 / p ≤ max (z.2 0) 0 / (1 - p) then _ else _) = _
        rw [max_eq_left h10, max_eq_left h20, ite_eq_left hcmp]
      refine ⟨c₁ + 1, c₂, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hz_succ, hnp]; exact (h1tail 0).symm ▸ h₁ (c₁ + 1)
      · rw [hz_succ, hnp]; exact (h1tail 0).le
      · intro k; rw [hz_succ, hnp]; exact (h1tail (k + 1)).trans (by congr 1; omega)
      · rw [hz_succ, hnp, hS_succ, hmin]
        change p * (S + z.1 0 / p) + z.1 1 = streamPartialSum (c₁ + 1 + 1) w₁
        rw [h1tail 0, streamPartialSum_succ, max_eq_left (h₁ (c₁ + 1)), ← h1eq]
        field_simp [hp0.ne']
        rfl
      · rw [hz_succ, hnp]
        change 0 ≤ z.2 0 - ((1 - p) / p) * z.1 0
        have hmul : ((1 - p) / p) * z.1 0 ≤ z.2 0 := by
          have := (le_div_iff₀ h1p).mp hcmp
          calc ((1 - p) / p) * z.1 0 = (z.1 0 / p) * (1 - p) := by ring
            _ ≤ z.2 0 := this
        linarith
      · rw [hz_succ, hnp]
        change z.2 0 - ((1 - p) / p) * z.1 0 ≤ w₂ c₂
        have hnn : 0 ≤ ((1 - p) / p) * z.1 0 := mul_nonneg (div_nonneg h1p.le hp0.le) h10
        linarith
      · intro k; rw [hz_succ, hnp]; exact h2tail k
      · rw [hz_succ, hnp, hS_succ, hmin]
        change (1 - p) * (S + z.1 0 / p) + (z.2 0 - ((1 - p) / p) * z.1 0) =
          streamPartialSum (c₂ + 1) w₂
        rw [← h2eq]; ring
    · have hmin : min (z.1 0 / p) (z.2 0 / (1 - p)) = z.2 0 / (1 - p) :=
        min_eq_right (le_of_not_ge hcmp)
      have hnp : nextPair p z = (consStream (z.1 0 - (p / (1 - p)) * z.2 0,
          fun k ↦ z.1 (k + 1)), fun k ↦ z.2 (k + 1)) := by
        change (if max (z.1 0) 0 / p ≤ max (z.2 0) 0 / (1 - p) then _ else _) = _
        rw [max_eq_left h10, max_eq_left h20, ite_eq_right hcmp]
      refine ⟨c₁, c₂ + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hz_succ, hnp]
        change 0 ≤ z.1 0 - (p / (1 - p)) * z.2 0
        have hlt : z.2 0 / (1 - p) < z.1 0 / p := lt_of_not_ge hcmp
        have hmul : (p / (1 - p)) * z.2 0 ≤ z.1 0 := by
          have := (le_div_iff₀ hp0).mp hlt.le
          calc (p / (1 - p)) * z.2 0 = (z.2 0 / (1 - p)) * p := by ring
            _ ≤ z.1 0 := this
        linarith
      · rw [hz_succ, hnp]
        change z.1 0 - (p / (1 - p)) * z.2 0 ≤ w₁ c₁
        have hnn : 0 ≤ (p / (1 - p)) * z.2 0 := mul_nonneg (div_nonneg hp0.le h1p.le) h20
        linarith
      · intro k; rw [hz_succ, hnp]; exact h1tail k
      · rw [hz_succ, hnp, hS_succ, hmin]
        change p * (S + z.2 0 / (1 - p)) + (z.1 0 - (p / (1 - p)) * z.2 0) =
          streamPartialSum (c₁ + 1) w₁
        rw [← h1eq]; ring
      · rw [hz_succ, hnp]; exact (h2tail 0).symm ▸ h₂ (c₂ + 1)
      · rw [hz_succ, hnp]; exact (h2tail 0).le
      · intro k; rw [hz_succ, hnp]; exact (h2tail (k + 1)).trans (by congr 1; omega)
      · rw [hz_succ, hnp, hS_succ, hmin]
        change (1 - p) * (S + z.2 0 / (1 - p)) + z.2 1 = streamPartialSum (c₂ + 1 + 1) w₂
        rw [h2tail 0, streamPartialSum_succ, max_eq_left (h₂ (c₂ + 1)), ← h2eq]
        field_simp [h1p.ne']
        rfl

theorem tendsto_streamPartialSum_mergeStream {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w₁ w₂ : ℕ → ℝ} (h₁ : ∀ k, 0 ≤ w₁ k) (h₂ : ∀ k, 0 ≤ w₂ k)
    (hdiv₁ : Tendsto (fun n ↦ streamPartialSum n w₁) atTop atTop)
    (hdiv₂ : Tendsto (fun n ↦ streamPartialSum n w₂) atTop atTop) :
    Tendsto (fun n ↦ streamPartialSum n (mergeStream p (w₁, w₂))) atTop atTop := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmono : ∀ (w : ℕ → ℝ) {a b : ℕ},
      a ≤ b → streamPartialSum a w ≤ streamPartialSum b w := by
    intro w a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      exact ih.trans (by
        rw [← add_assoc, streamPartialSum_succ]
        exact le_add_of_nonneg_right (le_max_right _ 0))
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    exact ⟨2 * B, fun n hn ↦ by omega⟩
  have hmin_tend : Tendsto (fun n : ℕ ↦
      min (streamPartialSum (n / 2) w₁ / p) (streamPartialSum (n / 2) w₂ / (1 - p)))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp ((hdiv₁.comp hhalf).atTop_div_const hp0) B
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp ((hdiv₂.comp hhalf).atTop_div_const h1p) B
    exact ⟨max N₁ N₂, fun n hn ↦
      le_min (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))⟩
  refine tendsto_atTop_mono (fun n ↦ ?_) hmin_tend
  rcases nextPair_step_invariant hp0 hp1 h₁ h₂ n with
    ⟨c₁, c₂, hsum, _, h1le, _, h1eq, _, h2le, _, h2eq⟩
  have hge1 : streamPartialSum c₁ w₁ / p ≤
      streamPartialSum n (mergeStream p (w₁, w₂)) := by
    rw [div_le_iff₀ hp0, mul_comm]
    rw [streamPartialSum_succ, max_eq_left (h₁ c₁)] at h1eq
    linarith
  have hge2 : streamPartialSum c₂ w₂ / (1 - p) ≤
      streamPartialSum n (mergeStream p (w₁, w₂)) := by
    rw [div_le_iff₀ h1p, mul_comm]
    rw [streamPartialSum_succ, max_eq_left (h₂ c₂)] at h2eq
    linarith
  rcases le_or_gt (n / 2) c₁ with hc1 | hc1
  · exact (min_le_left _ _).trans
      ((div_le_div_of_nonneg_right (hmono w₁ hc1) hp0.le).trans hge1)
  · have hc2 : n / 2 ≤ c₂ := by omega
    exact (min_le_right _ _).trans
      ((div_le_div_of_nonneg_right (hmono w₂ hc2) h1p.le).trans hge2)

private theorem truncateStream_nonneg (t : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) :
    0 ≤ truncateStream t w k := by
  change 0 ≤ if k < streamCount t w then max (w k) 0 else (t : ℝ) + 1
  split_ifs
  · exact le_max_right _ 0
  · positivity

private theorem tendsto_streamPartialSum_truncateStream (t : ℝ≥0) (w : ℕ → ℝ) :
    Tendsto (fun n ↦ streamPartialSum n (truncateStream t w)) atTop atTop := by
  let c := streamCount t w
  have hge : ∀ n : ℕ,
      ((n - c : ℕ) : ℝ) ≤ streamPartialSum n (truncateStream t w) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [streamPartialSum_succ, max_eq_left (truncateStream_nonneg t w n)]
      by_cases hn : n < c
      · have hsub : n + 1 - c = 0 := by omega
        rw [hsub, Nat.cast_zero]
        exact add_nonneg (streamPartialSum_nonneg _ _) (truncateStream_nonneg t w n)
      · have hval : truncateStream t w n = (t : ℝ) + 1 := by
          change (if n < streamCount t w then max (w n) 0 else (t : ℝ) + 1) = (t : ℝ) + 1
          rw [ite_eq_right hn]
        have hsub : ((n + 1 - c : ℕ) : ℝ) = ((n - c : ℕ) : ℝ) + 1 := by
          have : n + 1 - c = (n - c) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hval, hsub]
        linarith [t.coe_nonneg]
  have ht : Tendsto (fun n : ℕ ↦ ((n - c : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_ge B
    refine ⟨M + c, fun n hn ↦ hM.trans ?_⟩
    exact_mod_cast (show M ≤ n - c by omega)
  exact tendsto_atTop_mono hge ht

theorem tendsto_streamPartialSum_of_mem_goodGraphicalSet {V : Type*}
    {ω : ContactGraphicalSample V} (h : ω ∈ goodGraphicalSet V) (i : ContactStreamIndex V) :
    Tendsto (fun n ↦ streamPartialSum n (ω i)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (h i).2 (Real.toNNReal B)
  refine ⟨N, fun n hn ↦ (Real.le_coe_toNNReal B).trans ?_⟩
  rw [← arrival_streamNNReal_eq_streamPartialSum]
  exact_mod_cast hN n hn

private theorem superposeSample_inl {V : Type*} (rate₁ δ : ℝ)
    (ω₁ ω₂ : ContactGraphicalSample V) (u : V) :
    superposeSample rate₁ δ ω₁ ω₂ (.inl u) = ω₁ (.inl u) := rfl

private theorem superposeSample_inr {V : Type*} (rate₁ δ : ℝ)
    (ω₁ ω₂ : ContactGraphicalSample V) (e : V × V) :
    superposeSample rate₁ δ ω₁ ω₂ (.inr e) =
      mergeStream (rate₁ / (rate₁ + δ)) (ω₁ (.inr e), ω₂ (.inr e)) := rfl

theorem hasActiveArrow_superposeSample_iff {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {ω₁ ω₂ : ContactGraphicalSample ℤ}
    (h1nn : ∀ i k, 0 ≤ ω₁ i k) (h2nn : ∀ i k, 0 ≤ ω₂ i k)
    (h1div : ∀ i, Tendsto (fun n ↦ streamPartialSum n (ω₁ i)) atTop atTop)
    (h2div : ∀ i, Tendsto (fun n ↦ streamPartialSum n (ω₂ i)) atTop atTop)
    {u v : ℤ} {τ : ℝ} :
    (canonicalHarrisEnv (rate₁ + δ) (superposeSample rate₁ δ ω₁ ω₂)).HasActiveArrow
        intLineGraph (rate₁ + δ) u v τ ↔
      (canonicalHarrisEnv rate₁ ω₁).HasActiveArrow intLineGraph rate₁ u v τ ∨
        (canonicalHarrisEnv δ ω₂).HasActiveArrow intLineGraph δ u v τ := by
  have hr₂ : 0 < rate₁ + δ := add_pos hr₁ hδ
  have hp0 : 0 < rate₁ / (rate₁ + δ) := div_pos hr₁ hr₂
  have hp1 : rate₁ / (rate₁ + δ) < 1 := (div_lt_one hr₂).mpr (by linarith)
  simp only [hasActiveArrow_canonicalHarrisEnv_iff, superposeSample_inr, hr₂, hr₁, hδ,
    true_and]
  have hm := mem_range_streamArrival_mergeStream_iff hr₁ hδ (h1nn (.inr (u, v)))
    (h2nn (.inr (u, v))) (tendsto_streamPartialSum_mergeStream hp0 hp1 (h1nn (.inr (u, v)))
      (h2nn (.inr (u, v))) (h1div (.inr (u, v))) (h2div (.inr (u, v)))) τ
  rw [hm]
  tauto

theorem hasOpenPath_superposeSample_of_fst {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {ω₁ ω₂ : ContactGraphicalSample ℤ} (h₁ : ω₁ ∈ goodGraphicalSet ℤ)
    (h₂ : ω₂ ∈ goodGraphicalSet ℤ) {s t : ℝ} {u v : ℤ}
    (hp : (canonicalHarrisEnv rate₁ ω₁).HasOpenPath intLineGraph rate₁ s u t v) :
    (canonicalHarrisEnv (rate₁ + δ) (superposeSample rate₁ δ ω₁ ω₂)).HasOpenPath
      intLineGraph (rate₁ + δ) s u t v := by
  have h1nn : ∀ i k, 0 ≤ ω₁ i k := fun i k ↦ (h₁ i).1 k |>.le
  have h2nn : ∀ i k, 0 ≤ ω₂ i k := fun i k ↦ (h₂ i).1 k |>.le
  have h1div := tendsto_streamPartialSum_of_mem_goodGraphicalSet h₁
  have h2div := tendsto_streamPartialSum_of_mem_goodGraphicalSet h₂
  have hrec : ∀ x τ,
      τ ∈ (canonicalHarrisEnv (rate₁ + δ)
          (superposeSample rate₁ δ ω₁ ω₂)).recoveries x ↔
        τ ∈ (canonicalHarrisEnv rate₁ ω₁).recoveries x := fun x τ ↦ by
    simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, superposeSample_inl]
  induction hp with
  | @residence a b x hab hfree =>
    refine .residence hab ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
    rw [hrec]
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
  | @arrowStep a m b x y z ham hmb hfree harrow _ ih =>
    refine .arrowStep ham hmb ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
      ((hasActiveArrow_superposeSample_iff hr₁ hδ h1nn h2nn h1div h2div).mpr (Or.inl harrow)) ih
    rw [hrec]
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ

private theorem hasOpenPath_of_recoveries_arrows_le {E₁ E₂ : HarrisEnv ℤ} {rate T : ℝ}
    (hrec : ∀ x τ, τ ≤ T → (τ ∈ E₁.recoveries x ↔ τ ∈ E₂.recoveries x))
    (harr : ∀ x y τ, τ ≤ T →
      (E₁.HasActiveArrow intLineGraph rate x y τ ↔
        E₂.HasActiveArrow intLineGraph rate x y τ))
    {s t : ℝ} (ht : t ≤ T) {u v : ℤ}
    (hp : E₁.HasOpenPath intLineGraph rate s u t v) :
    E₂.HasOpenPath intLineGraph rate s u t v := by
  induction hp with
  | @residence a b x hab hfree =>
    refine .residence hab ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
    rw [← hrec x τ (hτ.2.trans ht)]
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
  | @arrowStep a m b x y z ham hmb hfree ha _ ih =>
    refine .arrowStep ham hmb ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
      ((harr x y m (hmb.trans ht)).mp ha) (ih ht)
    rw [← hrec x τ (hτ.2.trans (hmb.trans ht))]
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ

private theorem hasOpenPath_superposeSample_congr_le {rate₁ δ : ℝ}
    (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {ω₁ ω₂ ω₁' ω₂' : ContactGraphicalSample ℤ} {T : ℝ}
    (h1nn : ∀ i k, 0 ≤ ω₁ i k) (h2nn : ∀ i k, 0 ≤ ω₂ i k)
    (h1div : ∀ i, Tendsto (fun n ↦ streamPartialSum n (ω₁ i)) atTop atTop)
    (h2div : ∀ i, Tendsto (fun n ↦ streamPartialSum n (ω₂ i)) atTop atTop)
    (h1nn' : ∀ i k, 0 ≤ ω₁' i k) (h2nn' : ∀ i k, 0 ≤ ω₂' i k)
    (h1div' : ∀ i, Tendsto (fun n ↦ streamPartialSum n (ω₁' i)) atTop atTop)
    (h2div' : ∀ i, Tendsto (fun n ↦ streamPartialSum n (ω₂' i)) atTop atTop)
    (hrec : ∀ x τ, τ ≤ T →
      ((∃ n, streamArrival 1 n (ω₁ (.inl x)) = τ) ↔
        (∃ n, streamArrival 1 n (ω₁' (.inl x)) = τ)))
    (harr1 : ∀ x y τ, τ ≤ T →
      ((∃ n, streamArrival rate₁ n (ω₁ (.inr (x, y))) = τ) ↔
        (∃ n, streamArrival rate₁ n (ω₁' (.inr (x, y))) = τ)))
    (harr2 : ∀ x y τ, τ ≤ T →
      ((∃ n, streamArrival δ n (ω₂ (.inr (x, y))) = τ) ↔
        (∃ n, streamArrival δ n (ω₂' (.inr (x, y))) = τ)))
    {s t : ℝ} (ht : t ≤ T) {u v : ℤ} :
    (canonicalHarrisEnv (rate₁ + δ) (superposeSample rate₁ δ ω₁ ω₂)).HasOpenPath
        intLineGraph (rate₁ + δ) s u t v ↔
      (canonicalHarrisEnv (rate₁ + δ) (superposeSample rate₁ δ ω₁' ω₂')).HasOpenPath
        intLineGraph (rate₁ + δ) s u t v := by
  have hrec' : ∀ x τ, τ ≤ T →
      (τ ∈ (canonicalHarrisEnv (rate₁ + δ)
          (superposeSample rate₁ δ ω₁ ω₂)).recoveries x ↔
        τ ∈ (canonicalHarrisEnv (rate₁ + δ)
          (superposeSample rate₁ δ ω₁' ω₂')).recoveries x) :=
    fun x τ hτ ↦ by
      simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, superposeSample_inl]
      exact hrec x τ hτ
  have harr' : ∀ x y τ, τ ≤ T →
      ((canonicalHarrisEnv (rate₁ + δ)
            (superposeSample rate₁ δ ω₁ ω₂)).HasActiveArrow
          intLineGraph (rate₁ + δ) x y τ ↔
        (canonicalHarrisEnv (rate₁ + δ)
            (superposeSample rate₁ δ ω₁' ω₂')).HasActiveArrow
          intLineGraph (rate₁ + δ) x y τ) := fun x y τ hτ ↦ by
    rw [hasActiveArrow_superposeSample_iff hr₁ hδ h1nn h2nn h1div h2div,
      hasActiveArrow_superposeSample_iff hr₁ hδ h1nn' h2nn' h1div' h2div']
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, hr₁, hδ, true_and]
    rw [harr1 x y τ hτ, harr2 x y τ hτ]
  exact ⟨hasOpenPath_of_recoveries_arrows_le hrec' harr' ht,
    hasOpenPath_of_recoveries_arrows_le (fun x τ hτ ↦ (hrec' x τ hτ).symm)
      (fun x y τ hτ ↦ (harr' x y τ hτ).symm) ht⟩

theorem halfLineRightEdge_superpose_truncate_fst {rate₁ δ : ℝ}
    (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {ω₁ ω₂ : ContactGraphicalSample ℤ} (h₁ : ω₁ ∈ goodGraphicalSet ℤ)
    (h₂ : ω₂ ∈ goodGraphicalSet ℤ) {k t : ℕ} (hkt : k ≤ t) (x : ℤ) :
    halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) x
        (superposeSample rate₁ δ (truncateSample rate₁ (t : ℝ≥0) ω₁) ω₂) =
      halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) x (superposeSample rate₁ δ ω₁ ω₂) := by
  have hset : halfLineInfected (rate₁ + δ) 0 (k : ℝ) x
        (superposeSample rate₁ δ (truncateSample rate₁ (t : ℝ≥0) ω₁) ω₂) =
      halfLineInfected (rate₁ + δ) 0 (k : ℝ) x (superposeSample rate₁ δ ω₁ ω₂) := by
    ext v
    simp only [mem_halfLineInfected_iff]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦
      hasOpenPath_superposeSample_congr_le hr₁ hδ
        (fun i j ↦ by cases i <;> exact truncateStream_nonneg _ _ j)
        (fun i j ↦ (h₂ i).1 j |>.le)
        (fun i ↦ by cases i <;> exact tendsto_streamPartialSum_truncateStream _ _)
        (tendsto_streamPartialSum_of_mem_goodGraphicalSet h₂)
        (fun i j ↦ (h₁ i).1 j |>.le) (fun i j ↦ (h₂ i).1 j |>.le)
        (tendsto_streamPartialSum_of_mem_goodGraphicalSet h₁)
        (tendsto_streamPartialSum_of_mem_goodGraphicalSet h₂)
        (fun z τ hτ ↦ by
          rw [truncateSample_inl]
          simpa only [Real.toNNReal_one, one_mul] using
            mem_range_streamArrival_truncateStream_iff (h₁ (.inl z)).2 one_pos (t : ℝ≥0) hτ)
        (fun y z τ hτ ↦ by
          rw [truncateSample_inr]
          exact mem_range_streamArrival_truncateStream_iff
            (h₁ (.inr (y, z))).2 hr₁ (t : ℝ≥0) hτ)
        (fun _ _ _ _ ↦ Iff.rfl) (by exact_mod_cast hkt)
  rw [halfLineRightEdge_def, halfLineRightEdge_def, hset]

theorem halfLineRightEdge_superpose_truncate_both {rate₁ δ : ℝ}
    (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {ω₁ ω₂ : ContactGraphicalSample ℤ} (h₁ : ω₁ ∈ goodGraphicalSet ℤ)
    (h₂ : ω₂ ∈ goodGraphicalSet ℤ) (k : ℕ) (x : ℤ) :
    halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) x
        (superposeSample rate₁ δ (truncateSample rate₁ (k : ℝ≥0) ω₁)
          (truncateSample δ (k : ℝ≥0) ω₂)) =
      halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) x (superposeSample rate₁ δ ω₁ ω₂) := by
  have hset : halfLineInfected (rate₁ + δ) 0 (k : ℝ) x
        (superposeSample rate₁ δ (truncateSample rate₁ (k : ℝ≥0) ω₁)
          (truncateSample δ (k : ℝ≥0) ω₂)) =
      halfLineInfected (rate₁ + δ) 0 (k : ℝ) x (superposeSample rate₁ δ ω₁ ω₂) := by
    ext v
    simp only [mem_halfLineInfected_iff]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦
      hasOpenPath_superposeSample_congr_le hr₁ hδ
        (fun i j ↦ by cases i <;> exact truncateStream_nonneg _ _ j)
        (fun i j ↦ by cases i <;> exact truncateStream_nonneg _ _ j)
        (fun i ↦ by cases i <;> exact tendsto_streamPartialSum_truncateStream _ _)
        (fun i ↦ by cases i <;> exact tendsto_streamPartialSum_truncateStream _ _)
        (fun i j ↦ (h₁ i).1 j |>.le) (fun i j ↦ (h₂ i).1 j |>.le)
        (tendsto_streamPartialSum_of_mem_goodGraphicalSet h₁)
        (tendsto_streamPartialSum_of_mem_goodGraphicalSet h₂)
        (fun z τ hτ ↦ by
          rw [truncateSample_inl]
          simpa only [Real.toNNReal_one, one_mul] using
            mem_range_streamArrival_truncateStream_iff (h₁ (.inl z)).2 one_pos (k : ℝ≥0) hτ)
        (fun y z τ hτ ↦ by
          rw [truncateSample_inr]
          exact mem_range_streamArrival_truncateStream_iff
            (h₁ (.inr (y, z))).2 hr₁ (k : ℝ≥0) hτ)
        (fun y z τ hτ ↦ by
          rw [truncateSample_inr]
          exact mem_range_streamArrival_truncateStream_iff
            (h₂ (.inr (y, z))).2 hδ (k : ℝ≥0) hτ)
        le_rfl
  rw [halfLineRightEdge_def, halfLineRightEdge_def, hset]

end SuperpositionPaths

/-! ### Hybrid interpolation between rate `rate₁` and rate `rate₁ + δ` -/

section HybridInterpolation

/-- Hybrid infected set using rate `rate₁ + δ` on `[0, k]` and rate `rate₁` on `[k, n]`. -/
def hybridInfected (rate₁ δ : ℝ) (n k : ℕ)
    (p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) : Set ℤ :=
  {v | ∃ w ∈ halfLineInfected (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2),
    (canonicalHarrisEnv rate₁ p.1).HasOpenPath intLineGraph rate₁ (k : ℝ) w (n : ℝ) v}

@[simp] theorem mem_hybridInfected_iff {rate₁ δ : ℝ} {n k : ℕ}
    {p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ} {v : ℤ} :
    v ∈ hybridInfected rate₁ δ n k p ↔
      ∃ w ∈ halfLineInfected (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2),
        (canonicalHarrisEnv rate₁ p.1).HasOpenPath intLineGraph rate₁ (k : ℝ) w (n : ℝ) v :=
  Iff.rfl

/-- Guarded right edge of `hybridInfected rate₁ δ n k p`. -/
def hybridRightEdge (rate₁ δ : ℝ) (n k : ℕ)
    (p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) : ℤ :=
  @ite _ ((hybridInfected rate₁ δ n k p).Nonempty ∧ BddAbove (hybridInfected rate₁ δ n k p))
    (Classical.propDecidable _) (sSup (hybridInfected rate₁ δ n k p)) 0

theorem hybridRightEdge_of_nonempty_bddAbove {rate₁ δ : ℝ} {n k : ℕ}
    {p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ}
    (hne : (hybridInfected rate₁ δ n k p).Nonempty)
    (hbdd : BddAbove (hybridInfected rate₁ δ n k p)) :
    hybridRightEdge rate₁ δ n k p = sSup (hybridInfected rate₁ δ n k p) :=
  ite_eq_left ⟨hne, hbdd⟩

theorem measurableSet_mem_hybridInfected (rate₁ δ : ℝ) (n k : ℕ) (v : ℤ) :
    MeasurableSet {p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ |
      v ∈ hybridInfected rate₁ δ n k p} := by
  have heq : {p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ |
      v ∈ hybridInfected rate₁ δ n k p} =
      ⋃ w : ℤ,
        ((fun p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
          superposeSample rate₁ δ p.1 p.2) ⁻¹'
            {ω | w ∈ halfLineInfected (rate₁ + δ) 0 (k : ℝ) 0 ω})
        ∩ (Prod.fst ⁻¹' {ω |
          (canonicalHarrisEnv rate₁ ω).HasOpenPath
            intLineGraph rate₁ (k : ℝ) w (n : ℝ) v}) := by
    ext p
    simp [Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun w ↦
    ((measurableSet_mem_halfLineInfected (rate₁ + δ) 0 (k : ℝ) 0 w).preimage
      (measurable_superposeSample rate₁ δ)).inter
    ((measurableSet_hasOpenPath intLineGraph rate₁ w v measurable_const measurable_const).preimage
      measurable_fst)

theorem measurable_hybridRightEdge (rate₁ δ : ℝ) (n k : ℕ) :
    Measurable (hybridRightEdge rate₁ δ n k) := by
  classical
  refine measurable_to_countable' fun z ↦ ?_
  let ξ_mem : ℤ → Set (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) := fun y ↦
    {p | y ∈ hybridInfected rate₁ δ n k p}
  have hm_ξ (y : ℤ) : MeasurableSet (ξ_mem y) :=
    measurableSet_mem_hybridInfected rate₁ δ n k y
  let Good : Set (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) :=
    (⋃ y : ℤ, ξ_mem y) ∩ (⋃ B : ℤ, ⋂ y : {y : ℤ // B < y}, (ξ_mem y.1)ᶜ)
  have hGood_eq : Good = {p | (hybridInfected rate₁ δ n k p).Nonempty ∧
      BddAbove (hybridInfected rate₁ δ n k p)} := by
    ext p
    simp only [Good, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff,
      Subtype.forall, ξ_mem, Set.mem_ofPred_eq, Set.Nonempty, BddAbove, upperBounds]
    refine and_congr Iff.rfl
      ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun y hy ↦ not_lt.mp fun hlt ↦ hB y hlt hy⟩,
        fun ⟨B, hB⟩ ↦ ⟨B, fun y hlt hy ↦ not_le_of_gt hlt (hB hy)⟩⟩
  have hm_Good : MeasurableSet Good :=
    (MeasurableSet.iUnion hm_ξ).inter
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun y ↦ (hm_ξ y.1).compl)
  let SupEq : ℤ → Set (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) := fun m ↦
    Good ∩ ξ_mem m ∩ (⋂ y : {y : ℤ // m < y}, (ξ_mem y.1)ᶜ)
  have hm_SupEq (m : ℤ) : MeasurableSet (SupEq m) :=
    (hm_Good.inter (hm_ξ m)).inter (MeasurableSet.iInter fun y ↦ (hm_ξ y.1).compl)
  have hpre : hybridRightEdge rate₁ δ n k ⁻¹' {z} =
      if z = 0 then SupEq 0 ∪ Goodᶜ else SupEq z := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hG : p ∈ Good
    · have hG' : (hybridInfected rate₁ δ n k p).Nonempty ∧
          BddAbove (hybridInfected rate₁ δ n k p) := by rw [hGood_eq] at hG; exact hG
      have hval : hybridRightEdge rate₁ δ n k p = sSup (hybridInfected rate₁ δ n k p) :=
        hybridRightEdge_of_nonempty_bddAbove hG'.1 hG'.2
      have hSup_iff : ∀ m : ℤ,
          p ∈ SupEq m ↔ sSup (hybridInfected rate₁ δ n k p) = m := fun m ↦ by
        simp only [SupEq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall,
          ξ_mem, Set.mem_ofPred_eq, hG, true_and]
        constructor
        · rintro ⟨hm, hgt⟩
          exact le_antisymm (csSup_le hG'.1 fun y hy ↦ not_lt.mp fun hlt ↦ hgt y hlt hy)
            (le_csSup hG'.2 hm)
        · rintro rfl
          exact ⟨Int.csSup_mem hG'.1 hG'.2,
            fun y hlt hy ↦ not_le_of_gt hlt (le_csSup hG'.2 hy)⟩
      split_ifs with hz0
      · subst hz0
        simp only [Set.mem_union, Set.mem_compl_iff, hG, not_true_eq_false, or_false, hSup_iff,
          hval]
      · simp only [hSup_iff, hval]
    · have hG' : ¬ ((hybridInfected rate₁ δ n k p).Nonempty ∧
          BddAbove (hybridInfected rate₁ δ n k p)) := by rw [hGood_eq] at hG; exact hG
      have hval : hybridRightEdge rate₁ δ n k p = 0 := ite_eq_right hG'
      split_ifs with hz0
      · subst hz0; simp [hval, hG]
      · simp only [hval, eq_comm (a := (0 : ℤ)), hz0, SupEq, Set.mem_inter_iff, hG, false_and]
  rw [hpre]
  split_ifs
  · exact (hm_SupEq 0).union hm_Good.compl
  · exact hm_SupEq z

theorem ae_hybridRightEdge_bounds {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {n k : ℕ} (hkn : k ≤ n) :
    ∀ᵐ p ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)),
      (hybridInfected rate₁ δ n k p).Nonempty ∧
      BddAbove (hybridInfected rate₁ δ n k p) ∧
      -(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ) ≤ hybridRightEdge rate₁ δ n k p ∧
      hybridRightEdge rate₁ δ n k p ≤
        (dryRightDistIn (rate₁ + δ) 0 (n : ℝ) 0
          (superposeSample rate₁ δ p.1 p.2) : ℤ) := by
  let P := contactGraphicalMeasure ℤ
  have hmp1 : MeasurePreserving
      (Prod.fst : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → _) (P.prod P) P :=
    MeasureTheory.measurePreserving_fst
  have hmp2 : MeasurePreserving
      (Prod.snd : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → _) (P.prod P) P :=
    MeasureTheory.measurePreserving_snd
  have hmpsup := measurePreserving_superposeSample (V := ℤ) hr₁ hδ
  filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp2.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp1.quasiMeasurePreserving.ae (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate₁ le_rfl),
    hmp1.quasiMeasurePreserving.ae (ae_exists_not_hasRecovIn (Nat.cast_nonneg n) 0),
    hmpsup.quasiMeasurePreserving.ae
      (ae_hasOpenPath_le_add_dryRightDistIn (add_pos hr₁ hδ) (Nat.cast_nonneg n) 0)]
      with p h1 h2 hno0 hexL hright
  have hmemL : -(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ) ∈ hybridInfected rate₁ δ n k p := by
    have hfree_all : (canonicalHarrisEnv rate₁ p.1).IsRecoveryFree
        (-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ)) 0 (n : ℝ) := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro τ hτ hrec
      rw [mem_recoveries_canonicalHarrisEnv_iff] at hrec
      rcases hrec with ⟨m, hm⟩
      rcases hτ.1.eq_or_lt with rfl | hpos
      · exact hno0.1 _ ⟨m, hm⟩
      · have hcur : ¬ hasRecovIn (n : ℝ) (0 - (dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ)) p.1 :=
          Nat.sInf_mem (s := {j : ℕ | ¬ hasRecovIn (n : ℝ) (0 - (j : ℤ)) p.1}) hexL
        rw [zero_sub] at hcur
        rw [recoveryArrival_def] at hm
        exact hcur ⟨m, hm.symm ▸ hpos, hm.symm ▸ hτ.2⟩
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hp1 : (canonicalHarrisEnv rate₁ p.1).HasOpenPath intLineGraph rate₁ 0
        (-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ)) (k : ℝ)
        (-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ)) :=
      .residence (Nat.cast_nonneg k) (hfree_all.mono le_rfl hk_le_n)
    have hp2 : (canonicalHarrisEnv rate₁ p.1).HasOpenPath intLineGraph rate₁ (k : ℝ)
        (-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ)) (n : ℝ)
        (-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ)) :=
      .residence hk_le_n (hfree_all.mono (Nat.cast_nonneg k) le_rfl)
    exact ⟨-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ),
      ⟨-(dryLeftRecovDist (n : ℝ) 0 p.1 : ℤ), by omega,
        hasOpenPath_superposeSample_of_fst hr₁ hδ h1 h2 hp1⟩, hp2⟩
  have hne : (hybridInfected rate₁ δ n k p).Nonempty := ⟨_, hmemL⟩
  have hup : ∀ v ∈ hybridInfected rate₁ δ n k p,
      v ≤ (dryRightDistIn (rate₁ + δ) 0 (n : ℝ) 0
        (superposeSample rate₁ δ p.1 p.2) : ℤ) := by
    rintro v ⟨w, ⟨u, hu, h0w⟩, hwn⟩
    have h0v : (canonicalHarrisEnv (rate₁ + δ) (superposeSample rate₁ δ p.1 p.2)).HasOpenPath
        intLineGraph (rate₁ + δ) 0 u (n : ℝ) v :=
      h0w.trans (hasOpenPath_superposeSample_of_fst hr₁ hδ h1 h2 hwn)
    simpa only [zero_add] using hright (n : ℝ) ⟨Nat.cast_nonneg n, le_rfl⟩ u hu v h0v
  have hbdd : BddAbove (hybridInfected rate₁ δ n k p) := ⟨_, hup⟩
  refine ⟨hne, hbdd, ?_, ?_⟩
  · rw [hybridRightEdge_of_nonempty_bddAbove hne hbdd]
    exact le_csSup hbdd hmemL
  · rw [hybridRightEdge_of_nonempty_bddAbove hne hbdd]
    exact csSup_le hne hup

theorem integrable_hybridRightEdge {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {n k : ℕ} (hkn : k ≤ n) :
    Integrable (fun p ↦ (hybridRightEdge rate₁ δ n k p : ℝ))
      ((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)) := by
  let P := contactGraphicalMeasure ℤ
  have hL : Integrable (fun p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
      (dryLeftRecovDist (n : ℝ) 0 p.1 : ℝ)) (P.prod P) :=
    MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable
      (integrable_natCast_of_lintegral_exp_le (measurable_dryLeftRecovDist (n : ℝ) 0)
        (barrierExpRate_pos 1 (n : ℝ)) ENNReal.ofNat_ne_top
        (lintegral_exp_mul_dryLeftRecovDist_le (Nat.cast_nonneg n) 0))
  have hR : Integrable (fun p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
      (dryRightDistIn (rate₁ + δ) 0 (n : ℝ) 0
        (superposeSample rate₁ δ p.1 p.2) : ℝ)) (P.prod P) :=
    (measurePreserving_superposeSample hr₁ hδ).integrable_comp_of_integrable
      (integrable_natCast_of_lintegral_exp_le
        (measurable_dryRightDistIn (rate₁ + δ) 0 (n : ℝ) 0)
        (barrierExpRate_pos (rate₁ + δ) (n : ℝ)) ENNReal.ofNat_ne_top
        (lintegral_exp_mul_dryRightDistIn_le (add_pos hr₁ hδ) (Nat.cast_nonneg n) 0))
  refine (hL.add hR).mono' (((measurable_of_countable _).comp
    (measurable_hybridRightEdge rate₁ δ n k)).aestronglyMeasurable) ?_
  filter_upwards [ae_hybridRightEdge_bounds hr₁ hδ hkn] with p ⟨_, _, hlo, hhi⟩
  rw [Real.norm_eq_abs, abs_le]
  have hloR : -(dryLeftRecovDist (n : ℝ) 0 p.1 : ℝ) ≤
      (hybridRightEdge rate₁ δ n k p : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (hybridRightEdge rate₁ δ n k p : ℝ) ≤
      (dryRightDistIn (rate₁ + δ) 0 (n : ℝ) 0 (superposeSample rate₁ δ p.1 p.2) : ℝ) := by
    exact_mod_cast hhi
  simp only [Pi.add_apply]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (dryLeftRecovDist (n : ℝ) 0 p.1),
    Nat.cast_nonneg (α := ℝ)
      (dryRightDistIn (rate₁ + δ) 0 (n : ℝ) 0 (superposeSample rate₁ δ p.1 p.2))]

theorem ae_hybridRightEdge_zero_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    (n : ℕ) :
    ∀ᵐ p ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)),
      hybridRightEdge rate₁ δ n 0 p = halfLineRightEdge rate₁ 0 (n : ℝ) 0 p.1 := by
  let P := contactGraphicalMeasure ℤ
  have hmpsup := measurePreserving_superposeSample (V := ℤ) hr₁ hδ
  have hmp1 : MeasurePreserving
      (Prod.fst : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → _) (P.prod P) P :=
    MeasureTheory.measurePreserving_fst
  filter_upwards [hmpsup.quasiMeasurePreserving.ae
      (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) (rate₁ + δ) le_rfl),
    hmp1.quasiMeasurePreserving.ae (ae_halfLineRightEdge_bounds hr₁ (Nat.cast_nonneg n) 0),
    ae_hybridRightEdge_bounds hr₁ hδ (Nat.zero_le n)] with p hno0 hR hH
  have hset0 :
      halfLineInfected (rate₁ + δ) 0 0 0 (superposeSample rate₁ δ p.1 p.2) = Set.Iic 0 := by
    ext w
    simp only [mem_halfLineInfected_iff, Set.mem_Iic]
    constructor
    · rintro ⟨u, hu, hp⟩
      cases hp with
      | residence => exact hu
      | @arrowStep _ m _ _ y _ h0m hm0 _ harrow _ =>
        have hm : m = 0 := le_antisymm hm0 h0m
        subst hm
        rw [hasActiveArrow_canonicalHarrisEnv_iff] at harrow
        rcases harrow with ⟨_, _, l, hl⟩
        exact False.elim (hno0.2 u y ⟨l, by
          dsimp only
          rw [arrowArrival_def]
          exact Prod.ext hl rfl⟩)
    · intro hw
      refine ⟨w, hw, .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ hτ hmem ↦ ?_)⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      exact hno0.1 w hmem
  have hset : hybridInfected rate₁ δ n 0 p = halfLineInfected rate₁ 0 (n : ℝ) 0 p.1 := by
    ext v
    simp only [mem_hybridInfected_iff, Nat.cast_zero, hset0, Set.mem_Iic, mem_halfLineInfected_iff]
  rw [hybridRightEdge_of_nonempty_bddAbove hH.1 hH.2.1,
    halfLineRightEdge_of_nonempty_bddAbove hR.1 hR.2.1, hset]

theorem ae_hybridRightEdge_self_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    (n : ℕ) :
    ∀ᵐ p ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)),
      hybridRightEdge rate₁ δ n n p =
        halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0 (superposeSample rate₁ δ p.1 p.2) := by
  let P := contactGraphicalMeasure ℤ
  have hmpsup := measurePreserving_superposeSample (V := ℤ) hr₁ hδ
  have hmp1 : MeasurePreserving
      (Prod.fst : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → _) (P.prod P) P :=
    MeasureTheory.measurePreserving_fst
  filter_upwards [hmp1.quasiMeasurePreserving.ae
      (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate₁ (Nat.cast_nonneg n)),
    hmpsup.quasiMeasurePreserving.ae
      (ae_halfLineRightEdge_bounds (add_pos hr₁ hδ) (Nat.cast_nonneg n) 0),
    ae_hybridRightEdge_bounds hr₁ hδ le_rfl] with p hnon hR hH
  have hset : hybridInfected rate₁ δ n n p =
      halfLineInfected (rate₁ + δ) 0 (n : ℝ) 0 (superposeSample rate₁ δ p.1 p.2) := by
    ext v
    simp only [mem_hybridInfected_iff]
    constructor
    · rintro ⟨w, hw, hp⟩
      cases hp with
      | residence => exact hw
      | @arrowStep _ m _ _ y _ hnm hmn _ harrow _ =>
        have hm : m = (n : ℝ) := le_antisymm hmn hnm
        subst hm
        rw [hasActiveArrow_canonicalHarrisEnv_iff] at harrow
        rcases harrow with ⟨_, _, l, hl⟩
        exact False.elim (hnon.2 w y ⟨l, by
          dsimp only
          rw [arrowArrival_def]
          exact Prod.ext hl rfl⟩)
    · intro hv
      refine ⟨v, hv, .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun τ hτ hmem ↦ ?_)⟩
      have hτn : τ = (n : ℝ) := le_antisymm hτ.2 hτ.1
      subst hτn
      exact hnon.1 v hmem
  rw [hybridRightEdge_of_nonempty_bddAbove hH.1 hH.2.1,
    halfLineRightEdge_of_nonempty_bddAbove hR.1 hR.2.1, hset]

theorem ae_hybridRightEdge_le_succ {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {n k : ℕ} (hkn : k < n) :
    ∀ᵐ p ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)),
      hybridRightEdge rate₁ δ n k p ≤ hybridRightEdge rate₁ δ n (k + 1) p := by
  let P := contactGraphicalMeasure ℤ
  have hmp1 : MeasurePreserving
      (Prod.fst : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → _) (P.prod P) P :=
    MeasureTheory.measurePreserving_fst
  have hmp2 : MeasurePreserving
      (Prod.snd : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → _) (P.prod P) P :=
    MeasureTheory.measurePreserving_snd
  filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp2.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    ae_hybridRightEdge_bounds hr₁ hδ hkn.le,
    ae_hybridRightEdge_bounds hr₁ hδ hkn] with p h1 h2 hHk hHk1
  rw [hybridRightEdge_of_nonempty_bddAbove hHk.1 hHk.2.1,
    hybridRightEdge_of_nonempty_bddAbove hHk1.1 hHk1.2.1]
  refine csSup_le hHk.1 fun v ⟨w, ⟨u, hu, h0w⟩, hwn⟩ ↦ ?_
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  obtain ⟨z, hkz, hzn⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hk_le hk1_le).mp hwn
  have hz_mem : z ∈ halfLineInfected (rate₁ + δ) 0 ((k + 1 : ℕ) : ℝ) 0
      (superposeSample rate₁ δ p.1 p.2) :=
    ⟨u, hu, h0w.trans (hasOpenPath_superposeSample_of_fst hr₁ hδ h1 h2 hkz)⟩
  exact le_csSup hHk1.2.1 ⟨z, hz_mem, hzn⟩

end HybridInterpolation

end ProbabilityTheory
