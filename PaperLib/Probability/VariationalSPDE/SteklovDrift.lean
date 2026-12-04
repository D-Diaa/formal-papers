module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic Steklov Averaging Limits for Variational SPDE Drift Terms

This module establishes the pathwise deterministic Steklov averaging limits needed for the
variational Itô difference-energy identity:

* `ProbabilityTheory.aestronglyMeasurable_strongDual_apply` and
  `ProbabilityTheory.aemeasurable_norm_strongDual`: measurability of dual-norm and weak pairings
  for separable Banach spaces `V`.
* `ProbabilityTheory.exists_delta_eLpNorm_translate_le` and
  `ProbabilityTheory.tendsto_integral_norm_rpow_translate_zero`: continuity of translations in
  `L^p(ℝ; V)` for `1 ≤ p < ∞`.
* `ProbabilityTheory.tendsto_steklov_telescoping`: Steklov telescoping limit
  `h⁻¹ ∫_0^{t-h} (g (r + h) - g r) dr → g t - g 0` for continuous `g` on `[0, t]`.
* `ProbabilityTheory.tendsto_steklov_drift` and `ProbabilityTheory.tendsto_steklov_drift_error`:
  convergence of Steklov drift averages `h⁻¹ ∫_0^{t-h} ⟪Y(r + α h), b(r + h) - b(r)⟫ dr`
  to `∫_0^t Ystar_s (w_s) ds` for every `α ∈ [0, 1]`, and convergence of the drift difference
  error `h⁻¹ ∫_0^{t-h} ⟪Y(r + h) - Y(r), b(r + h) - b(r)⟫ dr` to `0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Section 1: Measurability of dual norms and pairings on separable Banach spaces -/

section DualMeasurability

/-- Weak-to-strong measurability for pairing a weakly measurable `StrongDual ℝ V`-valued map with
a strongly measurable `V`-valued map. -/
theorem aestronglyMeasurable_strongDual_apply
    {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : α → StrongDual ℝ V} {w : α → V}
    (hφ : ∀ v : V, AEStronglyMeasurable (fun a ↦ φ a v) μ)
    (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun a ↦ φ a (w a)) μ := by
  let w' : α → V := hw.mk w
  have hw'_sm : StronglyMeasurable w' := hw.stronglyMeasurable_mk
  have hw'_ae : w =ᵐ[μ] w' := hw.ae_eq_mk
  have happrox_sm (n : ℕ) :
      AEStronglyMeasurable (fun a ↦ φ a (hw'_sm.approx n a)) μ := by
    let g := hw'_sm.approx n
    have heq : (fun a ↦ φ a (g a)) = fun a ↦
        ∑ v ∈ g.range, (g ⁻¹' {v}).indicator (fun a ↦ φ a v) a := by
      ext a
      rw [Finset.sum_eq_single (g a)]
      · simp [Set.indicator_of_mem]
      · intro v _ hne
        simp [Set.indicator_of_notMem, show g a ≠ v from hne.symm]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self g a) hnot
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum g.range fun v _ ↦ ?_
    exact (hφ v).indicator (g.measurableSet_fiber v)
  have hlim : ∀ᵐ a ∂μ,
      Tendsto (fun n ↦ φ a (hw'_sm.approx n a)) atTop (𝓝 (φ a (w a))) := by
    filter_upwards [hw'_ae] with a ha
    rw [ha]
    exact (φ a).continuous.tendsto (w' a) |>.comp (hw'_sm.tendsto_approx a)
  exact aestronglyMeasurable_of_tendsto_ae atTop happrox_sm hlim

/-- Operator norm of a weakly measurable `StrongDual ℝ V`-valued map is `AEMeasurable` when `V`
is separable. -/
theorem aemeasurable_norm_strongDual
    {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    {φ : α → StrongDual ℝ V}
    (hφ : ∀ v : V, AEStronglyMeasurable (fun a ↦ φ a v) μ) :
    AEMeasurable (fun a ↦ ‖φ a‖) μ := by
  obtain ⟨D, hD_dense⟩ := TopologicalSpace.exists_dense_seq V
  have hofReal_eq (ψ : StrongDual ℝ V) :
      ENNReal.ofReal ‖ψ‖ =
        ⨆ n : ℕ, ENNReal.ofReal
          (if ‖D n‖ = 0 then (0 : ℝ) else |ψ (D n)| / ‖D n‖) := by
    set S : ℝ≥0∞ :=
      ⨆ n : ℕ, ENNReal.ofReal (if ‖D n‖ = 0 then (0 : ℝ) else |ψ (D n)| / ‖D n‖)
    have hS_le : S ≤ ENNReal.ofReal ‖ψ‖ := by
      refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
      by_cases hn : ‖D n‖ = 0
      · simp [hn, norm_nonneg]
      · simp only [hn, ↓reduceIte]
        have hpos : 0 < ‖D n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
        rw [div_le_iff₀ hpos]
        simpa only [Real.norm_eq_abs] using ψ.le_opNorm (D n)
    refine le_antisymm ?_ hS_le
    have hS_ne_top : S ≠ ⊤ := (hS_le.trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hS_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound ψ ENNReal.toReal_nonneg fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [Real.norm_eq_abs, ← div_le_iff₀ hv_pos]
      have hex_idx (k : ℕ) : ∃ n : ℕ, dist (D n) v < 1 / ((k : ℝ) + 1) := by
        obtain ⟨y, ⟨n, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hD_dense v)
          (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨n, by rwa [dist_comm]⟩
      choose idx hidx using hex_idx
      have hD_lim : Tendsto (fun k ↦ D (idx k)) atTop (𝓝 v) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine ⟨K, fun k hk ↦ (hidx k).trans (lt_of_le_of_lt ?_ hK)⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hquot_lim : Tendsto (fun k ↦ |ψ (D (idx k))| / ‖D (idx k)‖) atTop
          (𝓝 (|ψ v| / ‖v‖)) :=
        ((continuous_abs.comp ψ.continuous).tendsto v |>.comp hD_lim).div
          (continuous_norm.tendsto v |>.comp hD_lim) hv_pos.ne'
      have hnorm_lim : Tendsto (fun k ↦ ‖D (idx k)‖) atTop (𝓝 ‖v‖) :=
        continuous_norm.tendsto v |>.comp hD_lim
      have hev_pos : ∀ᶠ k in atTop, 0 < ‖D (idx k)‖ :=
        hnorm_lim.eventually (Ioi_mem_nhds hv_pos)
      refine le_of_tendsto hquot_lim ?_
      filter_upwards [hev_pos] with k hk
      have hle_S : ENNReal.ofReal (|ψ (D (idx k))| / ‖D (idx k)‖) ≤ S := by
        have hne : ‖D (idx k)‖ ≠ 0 := hk.ne'
        simpa only [hne, ↓reduceIte] using
          le_iSup (fun n : ℕ ↦
            ENNReal.ofReal (if ‖D n‖ = 0 then (0 : ℝ) else |ψ (D n)| / ‖D n‖)) (idx k)
      rw [← ENNReal.ofReal_toReal hS_ne_top] at hle_S
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_S
  have hofReal_am : AEMeasurable (fun a ↦ ENNReal.ofReal ‖φ a‖) μ := by
    have heq : (fun a ↦ ENNReal.ofReal ‖φ a‖) = fun a ↦
        ⨆ n : ℕ, ENNReal.ofReal
          (if ‖D n‖ = 0 then (0 : ℝ) else |φ a (D n)| / ‖D n‖) := by
      ext a; exact hofReal_eq (φ a)
    rw [heq]
    refine AEMeasurable.iSup fun n ↦ ?_
    by_cases hn : ‖D n‖ = 0
    · simp only [hn, ↓reduceIte, ENNReal.ofReal_zero]; exact aemeasurable_const
    · simp only [hn, ↓reduceIte]
      exact (((hφ (D n)).aemeasurable.norm.div_const ‖D n‖).ennreal_ofReal).congr
        (Eventually.of_forall fun a ↦ by simp [Real.norm_eq_abs])
  refine hofReal_am.ennreal_toReal.congr (Eventually.of_forall fun a ↦ ?_)
  exact ENNReal.toReal_ofReal (norm_nonneg (φ a))

end DualMeasurability

/-! ### Section 2: Continuity of translations in `L^p(ℝ; V)` -/

section LpTranslation

/-- Continuity of translations in `L^p(ℝ; V)` for `1 ≤ p < ∞`, expressed with `eLpNorm`. -/
theorem exists_delta_eLpNorm_translate_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → V} (hf : MemLp f (ENNReal.ofReal p) volume)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d| ≤ δ →
      eLpNorm (fun x : ℝ ↦ f (x + d) - f x) (ENNReal.ofReal p) volume ≤ ε := by
  by_cases hε_top : ε = ⊤
  · exact ⟨1, one_pos, fun _ _ ↦ hε_top ▸ le_top⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hp_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set η : ℝ≥0∞ := ε / 3
  have hη_ne0 : η ≠ 0 := by
    intro h0
    have hε0 : ε = 0 := by
      have := ENNReal.div_eq_zero_iff.mp h0
      rcases this with h | h
      · exact h
      · exact absurd h (by norm_num)
    exact hε hε0
  have hη_ne_top : η ≠ ⊤ := ENNReal.div_ne_top hε_top (by norm_num)
  have hη_pos_real : 0 < η.toReal := ENNReal.toReal_pos hη_ne0 hη_ne_top
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hη_ne0
  obtain ⟨R, hR_sub⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  set K : Set ℝ := Set.Icc (-M) M
  have hvolK : volume K = ENNReal.ofReal (2 * M) := by
    rw [Real.volume_Icc]; congr 1; ring
  have h2M_pos : 0 < 2 * M := by linarith
  set c : ℝ := η.toReal / (2 * M) ^ (1 / p)
  have hc_pos : 0 < c := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.uniformContinuous_iff.mp (hg_supp.uniformContinuous_of_continuous hg_cont) c hc_pos
  set δ : ℝ := min 1 (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min one_pos (half_pos hδ₀_pos)
  refine ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
  have hd1 : |d| ≤ 1 := hd.trans (min_le_left _ _)
  have hd0 : |d| < δ₀ := (hd.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀_pos)
  have hmp := measurePreserving_add_right (volume : Measure ℝ) d
  have hterm1 :
      eLpNorm (fun x : ℝ ↦ f (x + d) - g (x + d)) (ENNReal.ofReal p) volume ≤ η := by
    have hrew : (fun x : ℝ ↦ f (x + d) - g (x + d)) = (f - g) ∘ (· + d) := rfl
    rw [hrew, eLpNorm_comp_measurePreserving (hf.sub hg_mem).aestronglyMeasurable hmp]
    exact hg_dist
  have hterm3 : eLpNorm (fun x : ℝ ↦ g x - f x) (ENNReal.ofReal p) volume ≤ η := by
    have hrew : (fun x : ℝ ↦ g x - f x) = -(f - g) := by ext x; simp
    rw [hrew, eLpNorm_neg]
    exact hg_dist
  have hterm2 : eLpNorm (fun x : ℝ ↦ g (x + d) - g x) (ENNReal.ofReal p) volume ≤ η := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ g (x + d) - g x) volume :=
      ((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top hsm, ENNReal.toReal_ofReal hp_pos.le]
    have hpt (x : ℝ) :
        ‖g (x + d) - g x‖ₑ ^ p ≤ K.indicator (fun _ ↦ ENNReal.ofReal c ^ p) x := by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        have hlt : ‖g (x + d) - g x‖ < c := by
          have hdist : dist (x + d) x < δ₀ := by
            simpa only [Real.dist_eq, add_sub_cancel_left] using hd0
          simpa only [dist_eq_norm, add_sub_cancel_left] using hδ₀ hdist
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hlt.le
      · rw [Set.indicator_of_notMem hx]
        have hx_gt : M < |x| := by
          by_contra hle
          have hle' : |x| ≤ M := le_of_not_gt hle
          exact hx (abs_le.mp hle')
        have hg1 : g x = 0 := by
          by_contra hne
          have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR_sub (subset_tsupport g hne)
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
          have hRM : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
          linarith
        have hg2 : g (x + d) = 0 := by
          by_contra hne
          have hmem : x + d ∈ Metric.closedBall (0 : ℝ) R := hR_sub (subset_tsupport g hne)
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
          have htri : |x| - |d| ≤ |x + d| := by
            have := abs_add_le (x + d) (-d)
            rw [add_neg_cancel_right, abs_neg] at this
            linarith
          have hRM : R + 1 ≤ M := by simp [M]
          linarith
        rw [hg1, hg2, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
    have hlint :
        ∫⁻ x : ℝ, ‖g (x + d) - g x‖ₑ ^ p ≤ ENNReal.ofReal c ^ p * volume K := by
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    refine (ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, hvolK,
      ENNReal.ofReal_rpow_of_pos h2M_pos, ← ENNReal.ofReal_mul hc_pos.le,
      show c * (2 * M) ^ (1 / p) = η.toReal from div_mul_cancel₀ _ (by positivity),
      ENNReal.ofReal_toReal hη_ne_top]
  have hsplit : (fun x : ℝ ↦ f (x + d) - f x) =
      (fun x : ℝ ↦ (f (x + d) - g (x + d)) + (g (x + d) - g x)) +
        (fun x : ℝ ↦ g x - f x) := by
    ext x; simp only [Pi.add_apply]; abel
  rw [hsplit]
  refine (eLpNorm_add_le hp1).trans ?_
  refine (add_le_add (eLpNorm_add_le hp1) le_rfl).trans ?_
  refine (add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq ?_
  have h3 : η + η + η = 3 * η := by
    rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  rw [h3, show 3 * (ε / 3) = ε from ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Continuity of translations in `L^p(ℝ; V)` for `1 ≤ p < ∞`, expressed as a real Bochner
integral bound. -/
theorem tendsto_integral_norm_rpow_translate_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → V} (hf : MemLp f (ENNReal.ofReal p) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d| ≤ δ →
      (∫ x : ℝ, ‖f (x + d) - f x‖ ^ p) ^ (1 / p) ≤ ε := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_eLpNorm_translate_le hp hf (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
  have hmp := measurePreserving_add_right (volume : Measure ℝ) d
  have hmem_d : MemLp (fun x : ℝ ↦ f (x + d)) (ENNReal.ofReal p) volume :=
    hf.comp_measurePreserving hmp
  have hmem_sub : MemLp (fun x : ℝ ↦ f (x + d) - f x) (ENNReal.ofReal p) volume :=
    hmem_d.sub hf
  have hint : Integrable (fun x : ℝ ↦ ‖f (x + d) - f x‖ ^ p) volume := by
    have h := hmem_sub.integrable_norm_rpow hp_zero hp_top
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using h
  have hnn : 0 ≤ ∫ x : ℝ, ‖f (x + d) - f x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hofReal : ENNReal.ofReal ((∫ x : ℝ, ‖f (x + d) - f x‖ ^ p) ^ (1 / p)) =
      eLpNorm (fun x : ℝ ↦ f (x + d) - f x) (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_zero hp_top hmem_sub.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hofReal.le.trans (hδ d hd))

end LpTranslation

/-! ### Section 3: Deterministic Steklov telescoping limit -/

section SteklovTelescoping

/-- Steklov telescoping limit for any real-valued function `g` continuous on `[0, t]` (`t > 0`):
`h⁻¹ ∫_0^{t - h} (g (r + h) - g r) dr → g t - g 0` as `h → 0⁺`. -/
theorem tendsto_steklov_telescoping
    {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hg : ContinuousOn g (Set.Icc 0 t)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ r in Set.Icc (0 : ℝ) (t - h), (g (r + h) - g r))
      (𝓝[>] (0 : ℝ)) (𝓝 (g t - g 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hg t ⟨ht.le, le_rfl⟩) (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hg 0 ⟨le_rfl, ht.le⟩) (ε / 3) (by positivity)
  set δ : ℝ := min t (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min ht (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨δ, hδ_pos, fun h hh_pos hh_dist ↦ ?_⟩
  have hh0 : 0 < h := hh_pos
  have hh_lt : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hh_dist
    exact hh_dist
  have hht : h < t := hh_lt.trans_le (min_le_left _ _)
  have hh1 : h < δ₁ := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : h < δ₂ := hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h0_le_th : 0 ≤ t - h := sub_nonneg.mpr hht.le
  have hint_g :
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable g volume a b :=
    fun a b ha hab hbt ↦
      (hg.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hbt)).intervalIntegrable
  have hrew : ∫ r in Set.Icc (0 : ℝ) (t - h), (g (r + h) - g r) =
      (∫ r in (t - h)..t, g r) - ∫ r in (0 : ℝ)..h, g r := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le h0_le_th]
    have hshift_int : IntervalIntegrable (fun r ↦ g (r + h)) volume 0 (t - h) := by
      have hc : ContinuousOn (fun r ↦ g (r + h)) (Set.uIcc 0 (t - h)) := by
        rw [Set.uIcc_of_le h0_le_th]
        exact hg.comp (continuousOn_id.add continuousOn_const) fun r hr ↦
          ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_sub hshift_int (hint_g 0 (t - h) le_rfl h0_le_th (by linarith)),
      intervalIntegral.integral_comp_add_right g h, zero_add, sub_add_cancel]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g 0 h le_rfl hh0.le hht.le) (hint_g h t hh0.le hht.le le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g 0 (t - h) le_rfl h0_le_th (by linarith))
      (hint_g (t - h) t h0_le_th (by linarith) le_rfl)
    linarith
  have hright : |h⁻¹ * (∫ r in (t - h)..t, g r) - g t| ≤ ε / 3 := by
    have heq : h⁻¹ * (∫ r in (t - h)..t, g r) - g t =
        h⁻¹ * ∫ r in (t - h)..t, (g r - g t) := by
      rw [intervalIntegral.integral_sub (hint_g (t - h) t h0_le_th (by linarith) le_rfl)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hh0.ne']; ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
    have hbd : |∫ r in (t - h)..t, (g r - g t)| ≤ (ε / 3) * |t - (t - h)| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      rw [Set.uIoc_of_le (by linarith : t - h ≤ t)] at hr
      have hr_mem : r ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hr.1], hr.2⟩
      have hr_dist : dist r t < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
        linarith [hr.1]
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ₁ hr_mem hr_dist).le
    have hlen : |t - (t - h)| = h := by
      rw [show t - (t - h) = h by ring, abs_of_pos hh0]
    rw [hlen] at hbd
    calc h⁻¹ * |∫ r in (t - h)..t, (g r - g t)| ≤ h⁻¹ * (ε / 3 * h) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)
      _ = ε / 3 := by field_simp [hh0.ne']
  have hleft : |h⁻¹ * (∫ r in (0 : ℝ)..h, g r) - g 0| ≤ ε / 3 := by
    have heq : h⁻¹ * (∫ r in (0 : ℝ)..h, g r) - g 0 =
        h⁻¹ * ∫ r in (0 : ℝ)..h, (g r - g 0) := by
      rw [intervalIntegral.integral_sub (hint_g 0 h le_rfl hh0.le hht.le)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hh0.ne']; ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
    have hbd : |∫ r in (0 : ℝ)..h, (g r - g 0)| ≤ (ε / 3) * |h - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      rw [Set.uIoc_of_le hh0.le] at hr
      have hr_mem : r ∈ Set.Icc (0 : ℝ) t := ⟨hr.1.le, hr.2.trans hht.le⟩
      have hr_dist : dist r 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2.trans_lt hh2
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ₂ hr_mem hr_dist).le
    rw [sub_zero, abs_of_pos hh0] at hbd
    calc h⁻¹ * |∫ r in (0 : ℝ)..h, (g r - g 0)| ≤ h⁻¹ * (ε / 3 * h) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)
      _ = ε / 3 := by field_simp [hh0.ne']
  rw [Real.dist_eq, hrew, mul_sub]
  have hsplit :
      (h⁻¹ * ∫ r in (t - h)..t, g r) - (h⁻¹ * ∫ r in (0 : ℝ)..h, g r) - (g t - g 0) =
      (h⁻¹ * (∫ r in (t - h)..t, g r) - g t) -
        (h⁻¹ * (∫ r in (0 : ℝ)..h, g r) - g 0) := by
    ring
  rw [hsplit]
  have htri := abs_sub (h⁻¹ * (∫ r in (t - h)..t, g r) - g t)
    (h⁻¹ * (∫ r in (0 : ℝ)..h, g r) - g 0)
  linarith

end SteklovTelescoping

/-! ### Section 4: Deterministic Steklov drift limits via rectangle Fubini -/

section SteklovDrift

/-- Integrability of the dual pairing `s ↦ Ystar s (w s)` on `[0, t]` under conjugate `L^p / L^q`
bounds. -/
theorem integrableOn_strongDual_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p q : ℝ} (hpq : p.HolderConjugate q) {t : ℝ}
    {w : ℝ → V} {Ystar : ℝ → StrongDual ℝ V}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict (Set.Icc 0 t)))
    (hYstar_weak : ∀ v : V,
      AEStronglyMeasurable (fun s : ℝ ↦ Ystar s v) (volume.restrict (Set.Icc 0 t)))
    (hYstar_norm : MemLp (fun s : ℝ ↦ ‖Ystar s‖) (ENNReal.ofReal q)
      (volume.restrict (Set.Icc 0 t))) :
    IntegrableOn (fun s : ℝ ↦ Ystar s (w s)) (Set.Icc 0 t) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hsm := aestronglyMeasurable_strongDual_apply hYstar_weak hw.aestronglyMeasurable
  have hw_int : Integrable (fun s : ℝ ↦ ‖w s‖ ^ p) (volume.restrict (Set.Icc 0 t)) := by
    have h := hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using h
  have hY_int : Integrable (fun s : ℝ ↦ ‖Ystar s‖ ^ q) (volume.restrict (Set.Icc 0 t)) := by
    have h := hYstar_norm.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq_pos.le, norm_norm] using h
  refine ((hw_int.div_const p).add (hY_int.div_const q)).mono' hsm
    (Eventually.of_forall fun s ↦ ?_)
  have hle : ‖Ystar s (w s)‖ ≤ ‖w s‖ * ‖Ystar s‖ := by
    rw [mul_comm]; exact (Ystar s).le_opNorm (w s)
  exact hle.trans (Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq)

private lemma steklov_drift_fubini
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p q : ℝ} (hpq : p.HolderConjugate q) {t h α : ℝ} (hh : 0 < h) (hht : h < t)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {ι : V →L[ℝ] H} {w : ℝ → V} {Ystar : ℝ → StrongDual ℝ V} {Y b : ℝ → H}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict (Set.Icc 0 t)))
    (hYstar_weak : ∀ v : V,
      AEStronglyMeasurable (fun s : ℝ ↦ Ystar s v) (volume.restrict (Set.Icc 0 t)))
    (hYstar_norm : MemLp (fun s : ℝ ↦ ‖Ystar s‖) (ENNReal.ofReal q)
      (volume.restrict (Set.Icc 0 t)))
    (hY_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), Y s = ι (w s))
    (hweak : ∀ v : V, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ t →
      ⟪ι v, b s - b r⟫_ℝ = ∫ u in Set.Icc r s, Ystar u v) :
    IntegrableOn (fun r : ℝ ↦ ⟪Y (r + α * h), b (r + h) - b r⟫_ℝ) (Set.Icc 0 (t - h)) ∧
    IntegrableOn (fun u : ℝ ↦
        ∫ s in Set.Icc u (t - h + u),
          ((Set.Icc (0 : ℝ) t).indicator Ystar s)
            ((Set.Icc (0 : ℝ) t).indicator w (s + (α * h - u))))
      (Set.Icc 0 h) ∧
    ∫ r in Set.Icc (0 : ℝ) (t - h), ⟪Y (r + α * h), b (r + h) - b r⟫_ℝ =
      ∫ u in Set.Icc (0 : ℝ) h,
        ∫ s in Set.Icc u (t - h + u),
          ((Set.Icc (0 : ℝ) t).indicator Ystar s)
            ((Set.Icc (0 : ℝ) t).indicator w (s + (α * h - u))) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have h0_le_th : 0 ≤ t - h := sub_nonneg.mpr hht.le
  let w₀ : ℝ → V := (Set.Icc (0 : ℝ) t).indicator w
  let Ystar₀ : ℝ → StrongDual ℝ V := (Set.Icc (0 : ℝ) t).indicator Ystar
  have hw₀ : MemLp w₀ (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hw
  have hYstar₀_norm : MemLp (fun s : ℝ ↦ ‖Ystar₀ s‖) (ENNReal.ofReal q) volume := by
    have heq : (fun s : ℝ ↦ ‖Ystar₀ s‖) =
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖Ystar s‖) := by
      ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Ystar₀, hs]
    rw [heq]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hYstar_norm
  have hYstar₀_weak (v : V) : AEStronglyMeasurable (fun s : ℝ ↦ Ystar₀ s v) volume := by
    have heq :
        (fun s : ℝ ↦ Ystar₀ s v) = (Set.Icc (0 : ℝ) t).indicator (fun s ↦ Ystar s v) := by
      ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Ystar₀, hs]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hYstar_weak v)
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc 0 (t - h))
  let μ₂ : Measure ℝ := volume.restrict (Set.Icc 0 h)
  let F : ℝ × ℝ → ℝ := fun z ↦ Ystar₀ (z.1 + z.2) (w₀ (z.1 + α * h))
  have hle_prod : μ₁.prod μ₂ ≤ (volume : Measure ℝ).prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hF_sm : AEStronglyMeasurable F (μ₁.prod μ₂) := by
    refine aestronglyMeasurable_strongDual_apply (fun v ↦ ?_) ?_
    · exact ((hYstar₀_weak v).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add (volume : Measure ℝ) volume)).mono_measure hle_prod
    · have hqmp : QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ z.1 + α * h)
          ((volume : Measure ℝ).prod volume) volume :=
        (measurePreserving_add_right (volume : Measure ℝ) (α * h)).quasiMeasurePreserving.comp
          Measure.quasiMeasurePreserving_fst
      exact (hw₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).mono_measure hle_prod
  have hw₀_int : Integrable (fun s : ℝ ↦ ‖w₀ s‖ ^ p) volume := by
    have h := hw₀.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using h
  have hY₀_int : Integrable (fun s : ℝ ↦ ‖Ystar₀ s‖ ^ q) volume := by
    have h := hYstar₀_norm.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq_pos.le, norm_norm] using h
  have hdom1 :
      Integrable (fun z : ℝ × ℝ ↦ ‖w₀ (z.1 + α * h)‖ ^ p / p) (μ₁.prod μ₂) := by
    have h1 : Integrable (fun r : ℝ ↦ ‖w₀ (r + α * h)‖ ^ p / p) μ₁ :=
      (((measurePreserving_add_right (volume : Measure ℝ) (α * h)).integrable_comp_of_integrable
        hw₀_int).div_const p).integrableOn
    have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ₂ := integrable_const 1
    simpa only [mul_one] using h1.mul_prod h2
  have hdom2 :
      Integrable (fun z : ℝ × ℝ ↦ ‖Ystar₀ (z.1 + z.2)‖ ^ q / q) (μ₁.prod μ₂) := by
    have hsm :
        AEStronglyMeasurable (fun z : ℝ × ℝ ↦ ‖Ystar₀ (z.1 + z.2)‖ ^ q / q) (μ₁.prod μ₂) :=
      ((hY₀_int.div_const q).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add (volume : Measure ℝ) volume)).mono_measure hle_prod
    rw [integrable_prod_iff' hsm]
    refine ⟨Eventually.of_forall fun u ↦
        (((measurePreserving_add_right (volume : Measure ℝ) u).integrable_comp_of_integrable
          hY₀_int).div_const q).integrableOn, ?_⟩
    refine (integrable_const (∫ s : ℝ, ‖Ystar₀ s‖ ^ q / q)).mono'
      (hsm.norm.prod_swap.integral_prod_right') (Eventually.of_forall fun u ↦ ?_)
    have hnn : 0 ≤ ∫ r, ‖‖Ystar₀ (r + u)‖ ^ q / q‖ ∂μ₁ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hrew : (fun r : ℝ ↦ ‖‖Ystar₀ (r + u)‖ ^ q / q‖) =
        fun r : ℝ ↦ ‖Ystar₀ (r + u)‖ ^ q / q := by
      ext r; exact Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le)
    rw [hrew]
    have hmp_u := measurePreserving_add_right (volume : Measure ℝ) u
    refine (setIntegral_le_integral ((hmp_u.integrable_comp_of_integrable hY₀_int).div_const q)
      (Eventually.of_forall fun _ ↦
        div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le)).trans_eq ?_
    exact MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight u)
      hmp_u (fun s : ℝ ↦ ‖Ystar₀ s‖ ^ q / q)
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    refine (hdom1.add hdom2).mono' hF_sm (Eventually.of_forall fun z ↦ ?_)
    have hle : ‖F z‖ ≤ ‖w₀ (z.1 + α * h)‖ * ‖Ystar₀ (z.1 + z.2)‖ := by
      rw [mul_comm]; exact (Ystar₀ (z.1 + z.2)).le_opNorm (w₀ (z.1 + α * h))
    exact hle.trans (Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq)
  have hshift_ae : ∀ᵐ r ∂μ₁, Y (r + α * h) = ι (w (r + α * h)) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (α * h)
    have hpre : Set.Icc (0 : ℝ) (t - h) ⊆ (fun r : ℝ ↦ r + α * h) ⁻¹' Set.Icc 0 t :=
      fun r hr ↦ ⟨by nlinarith [hr.1, hα.1, hh.le], by nlinarith [hr.2, hα.2, hh.le]⟩
    have hnull : volume {s | s ∈ Set.Icc (0 : ℝ) t ∧ Y s ≠ ι (w s)} = 0 := by
      have h1 : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) t → Y s = ι (w s) :=
        (ae_restrict_iff' measurableSet_Icc).mp hY_ae
      have hnot : ∀ᵐ s ∂volume, ¬(s ∈ Set.Icc (0 : ℝ) t ∧ Y s ≠ ι (w s)) :=
        h1.mono fun s hs hbad ↦ hbad.2 (hs hbad.1)
      simpa only [not_not] using ae_iff.mp hnot
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_iff.mpr (measure_mono_null (t := (fun r : ℝ ↦ r + α * h) ⁻¹'
        {s | s ∈ Set.Icc (0 : ℝ) t ∧ Y s ≠ ι (w s)}) (fun r hr ↦ ?_)
      (hmp.quasiMeasurePreserving.preimage_null hnull))
    simp only [Set.mem_ofPred_eq, not_imp] at hr
    exact ⟨hpre hr.1, hr.2⟩
  have hae_eq : (fun r : ℝ ↦ ⟪Y (r + α * h), b (r + h) - b r⟫_ℝ) =ᵐ[μ₁]
      fun r : ℝ ↦ ∫ u, F (r, u) ∂μ₂ := by
    filter_upwards [hshift_ae, ae_restrict_mem measurableSet_Icc] with r hrY hr
    have hrα : r + α * h ∈ Set.Icc (0 : ℝ) t :=
      ⟨by nlinarith [hr.1, hα.1, hh.le], by nlinarith [hr.2, hα.2, hh.le]⟩
    rw [hrY, hweak (w (r + α * h)) r (r + h) hr.1 (by linarith) (by linarith [hr.2])]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : r ≤ r + h)]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun s : ℝ ↦ Ystar s (w (r + α * h))) r (a := 0) (b := h)
    rw [add_zero] at hshift
    rw [← hshift, intervalIntegral.integral_of_le hh.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have hru : r + u ∈ Set.Icc (0 : ℝ) t :=
      ⟨by linarith [hr.1, hu.1], by linarith [hr.2, hu.2]⟩
    simp only [F, Ystar₀, w₀, Set.indicator_of_mem hru, Set.indicator_of_mem hrα]
  have hinner_eq (u : ℝ) : ∫ r, F (r, u) ∂μ₁ =
      ∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + (α * h - u))) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0_le_th]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ Ystar₀ s (w₀ (s + (α * h - u)))) u (a := 0) (b := t - h)
    rw [zero_add] at hshift
    have hcongr : ∫ r in (0 : ℝ)..(t - h), F (r, u) =
        ∫ r in (0 : ℝ)..(t - h), Ystar₀ (r + u) (w₀ (r + u + (α * h - u))) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [F, add_add_sub_cancel]
    rw [hcongr, hshift, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
  refine ⟨hF_int.integral_prod_left.congr hae_eq.symm,
    hF_int.integral_prod_right.congr (Eventually.of_forall hinner_eq), ?_⟩
  rw [integral_congr_ae hae_eq, integral_integral_swap hF_int]
  exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ hinner_eq u

/-- Deterministic Steklov drift limit: for any `α ∈ [0, 1]`,
`h⁻¹ ∫_0^{t - h} ⟪Y (r + α h), b (r + h) - b r⟫ dr` tends to
`∫_0^t Ystar s (w s) ds` as `h → 0⁺`. -/
theorem tendsto_steklov_drift
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p q : ℝ} (hpq : p.HolderConjugate q) {t : ℝ} (ht : 0 < t)
    {ι : V →L[ℝ] H} {w : ℝ → V} {Ystar : ℝ → StrongDual ℝ V} {Y b : ℝ → H}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict (Set.Icc 0 t)))
    (hYstar_weak : ∀ v : V,
      AEStronglyMeasurable (fun s : ℝ ↦ Ystar s v) (volume.restrict (Set.Icc 0 t)))
    (hYstar_norm : MemLp (fun s : ℝ ↦ ‖Ystar s‖) (ENNReal.ofReal q)
      (volume.restrict (Set.Icc 0 t)))
    (hY_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), Y s = ι (w s))
    (hweak : ∀ v : V, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ t →
      ⟪ι v, b s - b r⟫_ℝ = ∫ u in Set.Icc r s, Ystar u v)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦
        h⁻¹ * ∫ r in Set.Icc (0 : ℝ) (t - h), ⟪Y (r + α * h), b (r + h) - b r⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Set.Icc (0 : ℝ) t, Ystar s (w s))) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  let w₀ : ℝ → V := (Set.Icc (0 : ℝ) t).indicator w
  let Ystar₀ : ℝ → StrongDual ℝ V := (Set.Icc (0 : ℝ) t).indicator Ystar
  have hw₀ : MemLp w₀ (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hw
  have hYstar₀_norm : MemLp (fun s : ℝ ↦ ‖Ystar₀ s‖) (ENNReal.ofReal q) volume := by
    have heq : (fun s : ℝ ↦ ‖Ystar₀ s‖) =
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖Ystar s‖) := by
      ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Ystar₀, hs]
    rw [heq]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hYstar_norm
  have hYstar₀_weak (v : V) : AEStronglyMeasurable (fun s : ℝ ↦ Ystar₀ s v) volume := by
    have heq :
        (fun s : ℝ ↦ Ystar₀ s v) = (Set.Icc (0 : ℝ) t).indicator (fun s ↦ Ystar s v) := by
      ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Ystar₀, hs]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hYstar_weak v)
  let g : ℝ → ℝ := fun s ↦ Ystar s (w s)
  have hg_int : IntegrableOn g (Set.Icc 0 t) :=
    integrableOn_strongDual_apply hpq hw hYstar_weak hYstar_norm
  have hg_abs : IntegrableOn (fun s ↦ |g s|) (Set.Icc 0 t) := hg_int.abs
  set L : ℝ := ∫ s in Set.Icc (0 : ℝ) t, g s
  set Cq : ℝ := (∫ s : ℝ, ‖Ystar₀ s‖ ^ q) ^ (1 / q)
  have hCq_nn : 0 ≤ Cq :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    tendsto_integral_norm_rpow_translate_zero (Real.holderConjugate_iff.mp hpq).1.le hw₀
      (show (0 : ℝ) < ε / (3 * (Cq + 1)) by positivity)
  have hprim_cont :
      ContinuousOn (fun x : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) x, |g s|) (Set.Icc 0 t) :=
    intervalIntegral.continuousOn_primitive_Icc hg_abs
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hprim_cont 0 ⟨le_rfl, ht.le⟩) (ε / 6) (by positivity)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ :=
    Metric.continuousWithinAt_iff.mp (hprim_cont t ⟨ht.le, le_rfl⟩) (ε / 6) (by positivity)
  set δ : ℝ := min t (min δ₁ (min δ₂ δ₃))
  have hδ_pos : 0 < δ := lt_min ht (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos))
  refine ⟨δ, hδ_pos, fun h hh_pos hh_dist ↦ ?_⟩
  have hh0 : 0 < h := hh_pos
  have hh_lt : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hh_dist
    exact hh_dist
  have hht : h < t := hh_lt.trans_le (min_le_left _ _)
  have hh1 : h < δ₁ := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : h < δ₂ :=
    hh_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh3 : h < δ₃ :=
    hh_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hfub := steklov_drift_fubini hpq hh0 hht hα hw hYstar_weak hYstar_norm hY_ae hweak
  let Iu : ℝ → ℝ := fun u ↦
    ∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + (α * h - u)))
  have hIu_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) h) : |Iu u - L| ≤ 2 * ε / 3 := by
    set d : ℝ := α * h - u
    have hd_abs : |d| ≤ h := by
      rw [abs_le]
      exact ⟨by nlinarith [hα.1, hu.2, hh0.le], by nlinarith [hα.2, hu.1, hh0.le]⟩
    have hsub_Icc : Set.Icc u (t - h + u) ⊆ Set.Icc (0 : ℝ) t :=
      Set.Icc_subset_Icc hu.1 (by linarith [hu.2])
    have hw_sub : MemLp (fun s : ℝ ↦ w₀ (s + d) - w₀ s) (ENNReal.ofReal p) volume :=
      (hw₀.comp_measurePreserving (measurePreserving_add_right volume d)).sub hw₀
    have hdiff_int : Integrable (fun s : ℝ ↦ Ystar₀ s (w₀ (s + d) - w₀ s)) volume := by
      have hsm := aestronglyMeasurable_strongDual_apply hYstar₀_weak hw_sub.aestronglyMeasurable
      have h1 : Integrable (fun s : ℝ ↦ ‖w₀ (s + d) - w₀ s‖ ^ p) volume := by
        have h' := hw_sub.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
        simpa only [ENNReal.toReal_ofReal hp_pos.le] using h'
      have h2 : Integrable (fun s : ℝ ↦ ‖Ystar₀ s‖ ^ q) volume := by
        have h' := hYstar₀_norm.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
        simpa only [ENNReal.toReal_ofReal hq_pos.le, norm_norm] using h'
      refine ((h1.div_const p).add (h2.div_const q)).mono' hsm (Eventually.of_forall fun s ↦ ?_)
      have hle :
          ‖Ystar₀ s (w₀ (s + d) - w₀ s)‖ ≤ ‖w₀ (s + d) - w₀ s‖ * ‖Ystar₀ s‖ := by
        rw [mul_comm]; exact (Ystar₀ s).le_opNorm _
      exact hle.trans (Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq)
    have hmain_int :
        IntegrableOn (fun s : ℝ ↦ Ystar₀ s (w₀ s)) (Set.Icc u (t - h + u)) := by
      refine (hg_int.mono_set hsub_Icc).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
      have hst := hsub_Icc hs
      simp only [g, Ystar₀, w₀, Set.indicator_of_mem hst]
    have hsplit_Iu : Iu u - L =
        (∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + d) - w₀ s)) +
          ((∫ s in Set.Icc u (t - h + u), g s) - L) := by
      have hadd : Iu u = (∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + d) - w₀ s)) +
          ∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ s) := by
        rw [← integral_add hdiff_int.integrableOn hmain_int]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        simp only [d, map_sub, sub_add_cancel]
      have hcongr : ∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ s) =
          ∫ s in Set.Icc u (t - h + u), g s :=
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          have hst := hsub_Icc hs
          simp only [g, Ystar₀, w₀, Set.indicator_of_mem hst]
      linarith
    have hpart1 :
        |∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + d) - w₀ s)| ≤ ε / 3 := by
      have hmul_int :
          Integrable (fun s : ℝ ↦ ‖Ystar₀ s‖ * ‖w₀ (s + d) - w₀ s‖) volume := by
        have h1 : Integrable (fun s : ℝ ↦ ‖w₀ (s + d) - w₀ s‖ ^ p) volume := by
          have h' := hw_sub.integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
          simpa only [ENNReal.toReal_ofReal hp_pos.le] using h'
        have h2 : Integrable (fun s : ℝ ↦ ‖Ystar₀ s‖ ^ q) volume := by
          have h' := hYstar₀_norm.integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
          simpa only [ENNReal.toReal_ofReal hq_pos.le, norm_norm] using h'
        refine ((h1.div_const p).add (h2.div_const q)).mono'
          (hYstar₀_norm.aestronglyMeasurable.mul hw_sub.aestronglyMeasurable.norm)
          (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
        exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq
      have hstep1 : |∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + d) - w₀ s)| ≤
          ∫ s : ℝ, ‖Ystar₀ s‖ * ‖w₀ (s + d) - w₀ s‖ := by
        refine abs_integral_le_integral_abs.trans ?_
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hmul_int.integrableOn (Eventually.of_forall fun s ↦ ?_)).trans
          (setIntegral_le_integral hmul_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        simpa only [Real.norm_eq_abs] using (Ystar₀ s).le_opNorm (w₀ (s + d) - w₀ s)
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hYstar₀_norm hw_sub.norm
      have htrans := hδ₁ d (hd_abs.trans hh1.le)
      have hpos_eps : (0 : ℝ) < ε / (3 * (Cq + 1)) := by positivity
      calc |∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + d) - w₀ s)|
          ≤ Cq * (∫ s : ℝ, ‖w₀ (s + d) - w₀ s‖ ^ p) ^ (1 / p) := hstep1.trans hholder
        _ ≤ Cq * (ε / (3 * (Cq + 1))) := mul_le_mul_of_nonneg_left htrans hCq_nn
        _ ≤ (Cq + 1) * (ε / (3 * (Cq + 1))) := by nlinarith
        _ = ε / 3 := by field_simp [show (Cq + 1 : ℝ) ≠ 0 by positivity]
    have hpart2 : |(∫ s in Set.Icc u (t - h + u), g s) - L| ≤ ε / 3 := by
      have hint_iv (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
          IntervalIntegrable g volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact hg_int.mono_set (Set.Icc_subset_Icc ha hbt)
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_iv 0 u le_rfl hu.1 (hu.2.trans hht.le))
        (hint_iv u (t - h + u) hu.1 (by linarith) (by linarith [hu.2]))
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_iv 0 (t - h + u) le_rfl (by linarith [hu.1]) (by linarith [hu.2]))
        (hint_iv (t - h + u) t (by linarith [hu.1]) (by linarith [hu.2]) le_rfl)
      have hL_eq : L = ∫ s in (0 : ℝ)..t, g s := by
        simp only [L, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.le]
      have hmid_eq : ∫ s in Set.Icc u (t - h + u), g s = ∫ s in u..(t - h + u), g s := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
      have hsub_eq : (∫ s in Set.Icc u (t - h + u), g s) - L =
          -((∫ s in (0 : ℝ)..u, g s) + (∫ s in (t - h + u)..t, g s)) := by
        linarith
      rw [hsub_eq, abs_neg]
      have h1 : |∫ s in (0 : ℝ)..u, g s| ≤ ∫ s in Set.Icc (0 : ℝ) h, |g s| := by
        rw [intervalIntegral.integral_of_le hu.1, ← integral_Icc_eq_integral_Ioc]
        exact abs_integral_le_integral_abs.trans
          (setIntegral_mono_set (hg_abs.mono_set (Set.Icc_subset_Icc_right hht.le))
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans hu.2⟩))
      have h2 : |∫ s in (t - h + u)..t, g s| ≤ ∫ s in Set.Icc (t - h) t, |g s| := by
        rw [intervalIntegral.integral_of_le (by linarith [hu.2]), ← integral_Icc_eq_integral_Ioc]
        exact abs_integral_le_integral_abs.trans
          (setIntegral_mono_set
            (hg_abs.mono_set (Set.Icc_subset_Icc_left (sub_nonneg.mpr hht.le)))
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hx ↦ ⟨by linarith [hx.1, hu.1], hx.2⟩))
      have hleft_lt : ∫ s in Set.Icc (0 : ℝ) h, |g s| < ε / 6 := by
        have hzero : ∫ s in Set.Icc (0 : ℝ) 0, |g s| = 0 := by
          rw [integral_Icc_eq_integral_Ioc, Set.Ioc_self, setIntegral_empty]
        have hdist : dist h 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact hh2
        have hlt := hδ₂ ⟨hh0.le, hht.le⟩ hdist
        rw [Real.dist_eq, hzero, sub_zero,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)] at hlt
        exact hlt
      have hright_lt : ∫ s in Set.Icc (t - h) t, |g s| < ε / 6 := by
        have hhint : IntervalIntegrable (fun s ↦ |g s|) volume 0 (t - h) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hht.le)]
          exact hg_abs.mono_set (Set.Icc_subset_Icc_right (by linarith))
        have hhint2 : IntervalIntegrable (fun s ↦ |g s|) volume (t - h) t := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
          exact hg_abs.mono_set (Set.Icc_subset_Icc_left (sub_nonneg.mpr hht.le))
        have hdiff_eq : ∫ s in Set.Icc (t - h) t, |g s| =
            (∫ s in Set.Icc (0 : ℝ) t, |g s|) - ∫ s in Set.Icc (0 : ℝ) (t - h), |g s| := by
          have ha := intervalIntegral.integral_add_adjacent_intervals hhint hhint2
          simp only [intervalIntegral.integral_of_le (sub_nonneg.mpr hht.le),
            intervalIntegral.integral_of_le (by linarith : t - h ≤ t),
            intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc] at ha
          linarith
        have hdist : dist (t - h) t < δ₃ := by
          rw [Real.dist_eq, show t - h - t = -h by ring, abs_neg, abs_of_pos hh0]; exact hh3
        have hlt := hδ₃ ⟨sub_nonneg.mpr hht.le, by linarith⟩ hdist
        rw [Real.dist_eq, abs_sub_comm, ← hdiff_eq,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)] at hlt
        exact hlt
      linarith [abs_add_le (∫ s in (0 : ℝ)..u, g s) (∫ s in (t - h + u)..t, g s)]
    rw [hsplit_Iu]
    linarith [abs_add_le (∫ s in Set.Icc u (t - h + u), Ystar₀ s (w₀ (s + d) - w₀ s))
      ((∫ s in Set.Icc u (t - h + u), g s) - L)]
  rw [Real.dist_eq, hfub.2.2]
  have hIu_eq : ∫ u in Set.Icc (0 : ℝ) h, Iu u = ∫ u in (0 : ℝ)..h, Iu u := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hh0.le]
  have hIu_int : IntervalIntegrable Iu volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh0.le).mpr hfub.2.1
  have hsub_avg : h⁻¹ * (∫ u in Set.Icc (0 : ℝ) h, Iu u) - L =
      h⁻¹ * ∫ u in (0 : ℝ)..h, (Iu u - L) := by
    rw [hIu_eq, intervalIntegral.integral_sub hIu_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hh0.ne']; ring
  rw [hsub_avg, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
  have hbd : |∫ u in (0 : ℝ)..h, (Iu u - L)| ≤ (2 * ε / 3) * |h - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le hh0.le] at hu
    simpa only [Real.norm_eq_abs] using hIu_bd u ⟨hu.1.le, hu.2⟩
  rw [sub_zero, abs_of_pos hh0] at hbd
  have hle : h⁻¹ * |∫ u in (0 : ℝ)..h, (Iu u - L)| ≤ 2 * ε / 3 := by
    calc h⁻¹ * |∫ u in (0 : ℝ)..h, (Iu u - L)| ≤ h⁻¹ * ((2 * ε / 3) * h) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)
      _ = 2 * ε / 3 := by field_simp [hh0.ne']
  linarith

/-- Deterministic Steklov drift difference error converges to `0` as `h → 0⁺`:
`h⁻¹ ∫_0^{t - h} ⟪Y (r + h) - Y r, b (r + h) - b r⟫ dr → 0`. -/
theorem tendsto_steklov_drift_error
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p q : ℝ} (hpq : p.HolderConjugate q) {t : ℝ} (ht : 0 < t)
    {ι : V →L[ℝ] H} {w : ℝ → V} {Ystar : ℝ → StrongDual ℝ V} {Y b : ℝ → H}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict (Set.Icc 0 t)))
    (hYstar_weak : ∀ v : V,
      AEStronglyMeasurable (fun s : ℝ ↦ Ystar s v) (volume.restrict (Set.Icc 0 t)))
    (hYstar_norm : MemLp (fun s : ℝ ↦ ‖Ystar s‖) (ENNReal.ofReal q)
      (volume.restrict (Set.Icc 0 t)))
    (hY_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), Y s = ι (w s))
    (hweak : ∀ v : V, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ t →
      ⟪ι v, b s - b r⟫_ℝ = ∫ u in Set.Icc r s, Ystar u v) :
    Tendsto (fun h : ℝ ↦
        h⁻¹ * ∫ r in Set.Icc (0 : ℝ) (t - h), ⟪Y (r + h) - Y r, b (r + h) - b r⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := tendsto_steklov_drift hpq ht hw hYstar_weak hYstar_norm hY_ae hweak
    (α := 1) ⟨zero_le_one, le_rfl⟩
  have h0 := tendsto_steklov_drift hpq ht hw hYstar_weak hYstar_norm hY_ae hweak
    (α := 0) ⟨le_rfl, zero_le_one⟩
  have hdiff : Tendsto (fun h : ℝ ↦
      h⁻¹ * (∫ r in Set.Icc (0 : ℝ) (t - h), ⟪Y (r + 1 * h), b (r + h) - b r⟫_ℝ) -
      h⁻¹ * (∫ r in Set.Icc (0 : ℝ) (t - h), ⟪Y (r + 0 * h), b (r + h) - b r⟫_ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using h1.sub h0
  refine hdiff.congr' ?_
  have hev : Set.Ioo (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht
  filter_upwards [hev] with h hh
  have hint1 := (steklov_drift_fubini hpq hh.1 hh.2 ⟨zero_le_one, le_rfl⟩
    hw hYstar_weak hYstar_norm hY_ae hweak).1
  have hint0 := (steklov_drift_fubini hpq hh.1 hh.2 ⟨le_rfl, zero_le_one⟩
    hw hYstar_weak hYstar_norm hY_ae hweak).1
  rw [← mul_sub, ← integral_sub hint1 hint0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
  rw [one_mul, zero_mul, add_zero, inner_sub_left]

end SteklovDrift

end ProbabilityTheory
