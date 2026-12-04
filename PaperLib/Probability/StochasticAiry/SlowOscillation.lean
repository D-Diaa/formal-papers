module

public import PaperLib.Probability.StochasticAiry.ReflectedBridge

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Slow Rational Oscillation of Brownian Sample Paths

Defines unit-interval oscillation `saoOscOnUnit` and slow rational oscillation `HasSlowRatOsc`
for real processes on `ℝ≥0`, proves measurability (`measurableSet_hasSlowRatOsc`), congruence
under sample-path continuity, linear and square-root growth bounds, zero-process base case, and
almost-sure validity (`IsBrownianReal.ae_hasSlowRatOsc`) for any standard real Brownian motion.

## Main declarations

* `ProbabilityTheory.saoOscOnUnit`, `ProbabilityTheory.saoOscOnUnit_def`,
  `ProbabilityTheory.saoOscOnUnit_nonneg`,
  `ProbabilityTheory.abs_reflectedContMod_sub_le_saoOscOnUnit`,
  `ProbabilityTheory.abs_reflectedContMod_nat_succ_sub_le`: unit-interval oscillation of
  `reflectedContMod`.
* `ProbabilityTheory.HasSlowRatOsc`, `ProbabilityTheory.hasSlowRatOsc_def`,
  `ProbabilityTheory.hasSlowRatOsc_zero`, `ProbabilityTheory.measurableSet_hasSlowRatOsc`,
  `ProbabilityTheory.hasSlowRatOsc_congr_of_continuous`,
  `ProbabilityTheory.hasSlowRatOsc_linear_bound`, `ProbabilityTheory.hasSlowRatOsc_sqrt_bound`,
  `ProbabilityTheory.IsBrownianReal.ae_hasSlowRatOsc`: slow rational oscillation predicate,
  growth estimates, measurability, and almost-sure validity under `IsBrownianReal`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma continuous_abs_reflectedContMod_sub {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    Continuous fun x : ℝ ↦ |reflectedContMod W x.toNNReal ω -
      reflectedContMod W (n : ℝ≥0) ω| :=
  continuous_abs.comp (((continuous_reflectedContMod W ω).comp
    continuous_real_toNNReal).sub continuous_const)

/-- Unit-interval maximum oscillation of `reflectedContMod W · ω` over `[n, n + 1]`. -/
def saoOscOnUnit {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun x : ℝ ↦ |reflectedContMod W x.toNNReal ω -
    reflectedContMod W (n : ℝ≥0) ω|) '' Set.Icc (n : ℝ) ((n : ℝ) + 1))

/-- Definitional expansion of `ProbabilityTheory.saoOscOnUnit`. -/
theorem saoOscOnUnit_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    saoOscOnUnit W n ω =
      sSup ((fun x : ℝ ↦ |reflectedContMod W x.toNNReal ω -
        reflectedContMod W (n : ℝ≥0) ω|) '' Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by rfl

/-- Nonnegativity `0 ≤ saoOscOnUnit W n ω`. -/
theorem saoOscOnUnit_nonneg {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ saoOscOnUnit W n ω := by
  rw [saoOscOnUnit_def]
  refine le_csSup (isCompact_Icc.bddAbove_image
    (continuous_abs_reflectedContMod_sub W n ω).continuousOn) ⟨n, ⟨le_rfl, by linarith⟩, ?_⟩
  dsimp only; rw [Real.toNNReal_natCast, sub_self, abs_zero]

@[simp]
theorem saoOscOnUnit_zero_process {Ω : Type*} (n : ℕ) (ω : Ω) :
    saoOscOnUnit (0 : ℝ≥0 → Ω → ℝ) n ω = 0 := by
  have hrefl (s : ℝ≥0) : reflectedContMod (0 : ℝ≥0 → Ω → ℝ) s ω = 0 :=
    reflectedContMod_eq_of_continuous (W := 0) (ω := ω) continuous_const rfl s
  have hne : (Set.Icc (n : ℝ) ((n : ℝ) + 1)).Nonempty := ⟨n, le_rfl, by linarith⟩
  simp_rw [saoOscOnUnit_def, hrefl, sub_self, abs_zero]
  rw [hne.image_const, csSup_singleton]

/-- Upper bound on increments from `n` to any `x ∈ [n, n + 1]` via `saoOscOnUnit`. -/
theorem abs_reflectedContMod_sub_le_saoOscOnUnit {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) {x : ℝ} (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    |reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω| ≤
      saoOscOnUnit W n ω := by
  rw [saoOscOnUnit_def]
  exact le_csSup (isCompact_Icc.bddAbove_image
    (continuous_abs_reflectedContMod_sub W n ω).continuousOn) ⟨x, hx, rfl⟩

/-- Integer step increment bound via `saoOscOnUnit`. -/
theorem abs_reflectedContMod_nat_succ_sub_le {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    |reflectedContMod W ((n + 1 : ℕ) : ℝ≥0) ω - reflectedContMod W (n : ℝ≥0) ω| ≤
      saoOscOnUnit W n ω := by
  have h := abs_reflectedContMod_sub_le_saoOscOnUnit W n ω (x := (n : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have heq : (((n : ℝ) + 1).toNNReal) = ((n + 1 : ℕ) : ℝ≥0) := by
    ext; rw [Real.coe_toNNReal _ (by positivity)]; push_cast; rfl
  rwa [heq] at h

/-- Slow rational oscillation of a sample path `ω` of `W`: `W 0 ω = 0`, uniform continuity on
bounded nonnegative rationals, and sub-`√(n + 1)` unit-interval oscillation of
`reflectedContMod`. -/
def HasSlowRatOsc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  W 0 ω = 0 ∧
    (∀ N : ℕ, UniformContinuousOn (fun q : ℚ ↦ W (q : ℝ).toNNReal ω) {q : ℚ | 0 ≤ q ∧ q ≤ N}) ∧
    Tendsto (fun n : ℕ ↦ (1 / Real.sqrt ((n : ℝ) + 1)) * saoOscOnUnit W n ω) atTop (𝓝 0)

/-- Definitional expansion of `ProbabilityTheory.HasSlowRatOsc`. -/
theorem hasSlowRatOsc_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    HasSlowRatOsc W ω ↔
      W 0 ω = 0 ∧
        (∀ N : ℕ, UniformContinuousOn (fun q : ℚ ↦ W (q : ℝ).toNNReal ω)
          {q : ℚ | 0 ≤ q ∧ q ≤ N}) ∧
        Tendsto (fun n : ℕ ↦ (1 / Real.sqrt ((n : ℝ) + 1)) * saoOscOnUnit W n ω)
          atTop (𝓝 0) := by exact Iff.rfl

/-- The identically zero process satisfies `HasSlowRatOsc` at every sample point. -/
@[simp]
theorem hasSlowRatOsc_zero {Ω : Type*} (ω : Ω) : HasSlowRatOsc (0 : ℝ≥0 → Ω → ℝ) ω := by
  refine ⟨rfl, fun _ ↦ uniformContinuous_const.uniformContinuousOn, ?_⟩
  simp_rw [saoOscOnUnit_zero_process, mul_zero]
  exact tendsto_const_nhds

/-- Borel measurability of `{ω | HasSlowRatOsc W ω}` when every evaluation `W s` is measurable. -/
theorem measurableSet_hasSlowRatOsc {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ s : ℝ≥0, Measurable (W s)) :
    MeasurableSet {ω | HasSlowRatOsc W ω} := by
  have h0 : MeasurableSet {ω | W 0 ω = 0} := measurableSet_eq_fun (hW 0) measurable_const
  have huc : MeasurableSet {ω | ∀ N : ℕ, UniformContinuousOn
      (fun q : ℚ ↦ W (q : ℝ).toNNReal ω) {q : ℚ | 0 ≤ q ∧ q ≤ N}} := by
    have heq : {ω | ∀ N : ℕ, UniformContinuousOn
        (fun q : ℚ ↦ W (q : ℝ).toNNReal ω) {q : ℚ | 0 ≤ q ∧ q ≤ N}} =
        ⋂ (N : ℕ) (m : ℕ), ⋃ k : ℕ,
          ⋂ (q₁ : {q : ℚ // 0 ≤ q ∧ q ≤ N}) (q₂ : {q : ℚ // 0 ≤ q ∧ q ≤ N})
            (_ : dist q₁.1 q₂.1 < 1 / ((k : ℝ) + 1)),
            {ω | |W (q₁.1 : ℝ).toNNReal ω - W (q₂.1 : ℝ).toNNReal ω| ≤ 1 / ((m : ℝ) + 1)} := by
      ext ω
      simp only [Metric.uniformContinuousOn_iff, Real.dist_eq, mem_ofPred_eq, mem_iInter,
        mem_iUnion, Subtype.forall]
      refine ⟨fun H N m ↦ ?_, fun H N ε hε ↦ ?_⟩
      · obtain ⟨δ, hδ, h⟩ := H N (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        exact ⟨k, fun q₁ hq₁ q₂ hq₂ hdist ↦ (h q₁ hq₁ q₂ hq₂ (hdist.trans hk)).le⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨k, hk⟩ := H N m
        exact ⟨1 / ((k : ℝ) + 1), by positivity, fun q₁ hq₁ q₂ hq₂ hdist ↦
          (hk q₁ hq₁ q₂ hq₂ hdist).trans_lt hm⟩
    rw [heq]
    exact .iInter fun _ ↦ .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun _ ↦ .iInter fun _ ↦
      .iInter fun _ ↦ measurableSet_le
        (continuous_abs.measurable.comp ((hW _).sub (hW _))) measurable_const
  have hosc_meas (n : ℕ) : Measurable (saoOscOnUnit W n) := by
    let Qn := {q : ℚ // (n : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (n : ℝ) + 1}
    refine measurable_of_Iic fun c ↦ ?_
    have heq : saoOscOnUnit W n ⁻¹' Iic c =
        if 0 ≤ c then ⋂ q : Qn, {ω | |reflectedContMod W (q.1 : ℝ).toNNReal ω -
          reflectedContMod W (n : ℝ≥0) ω| ≤ c} else ∅ := by
      ext ω; split_ifs with hc
      · simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
        refine ⟨fun h q ↦ (abs_reflectedContMod_sub_le_saoOscOnUnit W n ω q.2).trans h,
          fun h ↦ ?_⟩
        rw [saoOscOnUnit_def]
        refine csSup_le ⟨0, ⟨n, ⟨le_rfl, by linarith⟩, ?_⟩⟩ ?_
        · dsimp only; rw [Real.toNNReal_natCast, sub_self, abs_zero]
        rintro _ ⟨x, hx, rfl⟩
        have hcl : x ∈ closure (Set.range fun q : Qn ↦ (q.1 : ℝ)) := by
          rw [Metric.mem_closure_iff]; intro ε hε
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (n : ℝ) (x - ε / 2) <
            min ((n : ℝ) + 1) (x + ε / 2) from max_lt (lt_min (by linarith) (by linarith [hx.1]))
              (lt_min (by linarith [hx.2]) (by linarith)))
          refine ⟨q, ⟨⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, rfl⟩,
            ?_⟩
          rw [Real.dist_eq, abs_lt]
          have h1 := (le_max_right (n : ℝ) (x - ε / 2)).trans_lt hq1
          have h2 := hq2.trans_le (min_le_right ((n : ℝ) + 1) (x + ε / 2))
          constructor <;> linarith
        exact closure_minimal (by rintro _ ⟨q, rfl⟩; exact h q)
          (isClosed_le (continuous_abs_reflectedContMod_sub W n ω) continuous_const) hcl
      · simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact fun h ↦ hc ((saoOscOnUnit_nonneg W n ω).trans h)
    rw [heq]; split_ifs
    · exact .iInter fun _ ↦ measurableSet_le (continuous_abs.measurable.comp
        ((measurable_reflectedContMod hW _).sub
          (measurable_reflectedContMod hW _))) measurable_const
    · exact MeasurableSet.empty
  exact h0.inter (huc.inter (measurableSet_tendsto (𝓝 0)
    fun n ↦ measurable_const.mul (hosc_meas n)))

/-- Congruence of `saoOscOnUnit` and `HasSlowRatOsc` under continuous pointwise equality. -/
theorem hasSlowRatOsc_congr_of_continuous {Ω : Type*} {W₁ W₂ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h1c : Continuous (W₁ · ω)) (h10 : W₁ 0 ω = 0)
    (h2c : Continuous (W₂ · ω)) (h20 : W₂ 0 ω = 0)
    (heq : ∀ s : ℝ≥0, W₁ s ω = W₂ s ω) :
    HasSlowRatOsc W₁ ω ↔ HasSlowRatOsc W₂ ω := by
  have hrefl (s : ℝ≥0) : reflectedContMod W₁ s ω = reflectedContMod W₂ s ω := by
    rw [reflectedContMod_eq_of_continuous h1c h10 s,
      reflectedContMod_eq_of_continuous h2c h20 s, heq s]
  have huc_eq :
      (∀ N : ℕ, UniformContinuousOn (fun q : ℚ ↦ W₁ (q : ℝ).toNNReal ω)
        {q : ℚ | 0 ≤ q ∧ q ≤ N}) ↔
      (∀ N : ℕ, UniformContinuousOn (fun q : ℚ ↦ W₂ (q : ℝ).toNNReal ω)
        {q : ℚ | 0 ≤ q ∧ q ≤ N}) := by
    simp_rw [heq]
  have hosc_eq (n : ℕ) : saoOscOnUnit W₁ n ω = saoOscOnUnit W₂ n ω := by
    simp only [saoOscOnUnit_def, hrefl]
  simp only [hasSlowRatOsc_def, heq 0, huc_eq, hosc_eq]

/-- Small-slope linear-in-`√(n + 1)` bound from slow rational oscillation. -/
theorem hasSlowRatOsc_linear_bound {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hosc : HasSlowRatOsc W ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, saoOscOnUnit W n ω ≤ δ * Real.sqrt ((n : ℝ) + 1) + K := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hasSlowRatOsc_def W ω).mp hosc).2.2 δ hδ
  let K : ℝ := ∑ i ∈ Finset.range N, saoOscOnUnit W i ω
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ saoOscOnUnit_nonneg W i ω
  refine ⟨K, hK, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : saoOscOnUnit W n ω ≤ K :=
      Finset.single_le_sum (fun i _ ↦ saoOscOnUnit_nonneg W i ω) (Finset.mem_range.mpr hn)
    linarith [mul_nonneg hδ.le (Real.sqrt_nonneg ((n : ℝ) + 1))]
  · have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hlt := hN n (not_lt.mp hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (one_div_nonneg.mpr hsq_pos.le) (saoOscOnUnit_nonneg W n ω)),
      one_div, inv_mul_lt_iff₀ hsq_pos] at hlt
    linarith [hlt.le]

/-- Global `O(√(n + 1))` growth bound from slow rational oscillation. -/
theorem hasSlowRatOsc_sqrt_bound {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hosc : HasSlowRatOsc W ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, saoOscOnUnit W n ω ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨K, hK, hbd⟩ := hasSlowRatOsc_linear_bound hosc one_pos
  refine ⟨1 + K, by linarith, fun n ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc saoOscOnUnit W n ω ≤ 1 * Real.sqrt ((n : ℝ) + 1) + K := hbd n
    _ ≤ 1 * Real.sqrt ((n : ℝ) + 1) + K * Real.sqrt ((n : ℝ) + 1) := by gcongr; nlinarith
    _ = (1 + K) * Real.sqrt ((n : ℝ) + 1) := by ring

/-- Almost-sure slow rational oscillation of any standard real Brownian motion `W`. -/
theorem IsBrownianReal.ae_hasSlowRatOsc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, HasSlowRatOsc W ω := by
  obtain ⟨W', hW', hW'_meas, hW'_cont, hae⟩ := hW.exists_measurable_modification
  have _ : IsProbabilityMeasure P := hW'.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have htail (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ s, Measurable (B s))
      (hBc : ∀ ω, Continuous (B · ω)) {a : ℝ} (ha : 0 < a) :
      P {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
    have hfilt := hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
      (fun t ↦ (hBm t).stronglyMeasurable)
    have hrc : ∀ᵐ ω ∂P, ∀ t < (1 : ℝ≥0),
        ContinuousWithinAt (fun u ↦ exponentialMartingale a B u ω) (Ioi t) t :=
      Eventually.of_forall fun ω _ _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hBc ω).const_mul a).sub
          ((NNReal.continuous_coe.const_mul _).div_const 2)).rexp).continuousWithinAt
    let ε : ℝ≥0 := (Real.exp (a ^ 2 / 2)).toNNReal
    have hε_coe : (ε : ℝ) = Real.exp (a ^ 2 / 2) := Real.coe_toNNReal _ (Real.exp_pos _).le
    have hdoob :=
      Submartingale.mul_measure_exists_le_lt_le
        (hfilt.martingale_exponentialMartingale a).submartingale
        (fun t ω ↦ (exponentialMartingale_pos a B t ω).le) hrc ε
    rw [hB.toIsPreBrownianReal.integral_exponentialMartingale a 1, ENNReal.ofReal_one] at hdoob
    have hsub_ev : {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω} ⊆
        {ω | ∃ s ≤ (1 : ℝ≥0), (ε : ℝ) < exponentialMartingale a B s ω} := by
      rintro ω ⟨s, hs1, has⟩; refine ⟨s, hs1, ?_⟩; rw [hε_coe, exponentialMartingale_def]
      exact Real.exp_lt_exp.mpr (by
        have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
        nlinarith [sq_nonneg a])
    have hle : (ε : ℝ≥0∞) * P {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω} ≤ 1 :=
      (by gcongr : (ε : ℝ≥0∞) * P _ ≤ _).trans hdoob
    have hε_ne0 : (ε : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (Subtype.coe_ne_coe.mp (hε_coe.trans_ne (Real.exp_pos _).ne'))
    calc P {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω}
        ≤ 1 / (ε : ℝ≥0∞) := (ENNReal.le_div_iff_mul_le (Or.inl hε_ne0)
          (Or.inl ENNReal.coe_ne_top)).mpr (by rwa [mul_comm])
      _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
          rw [one_div, ← ENNReal.ofReal_coe_nnreal, hε_coe,
            ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  have hbc (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      saoOscOnUnit W' n ω ≤ (1 / ((k : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) := by
    let εk : ℝ := 1 / ((k : ℝ) + 1)
    have hεk : 0 < εk := by dsimp only [εk]; positivity
    let A (n : ℕ) : Set Ω := {ω | (εk / 2) * Real.sqrt ((n : ℝ) + 1) < saoOscOnUnit W' n ω}
    suffices hsum_ne : (∑' n, P (A n)) ≠ ⊤ by
      have hlim0 := measure_limsup_atTop_eq_zero hsum_ne
      rw [ae_iff]; refine le_antisymm ?_ bot_le; rw [← hlim0]; refine measure_mono fun ω hω ↦ ?_
      have hnot : ¬ ∀ᶠ n in atTop,
          saoOscOnUnit W' n ω ≤ (1 / ((k : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) := hω
      rw [Filter.not_eventually] at hnot; rw [limsup_eq_iInf_iSup_of_nat]
      simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]; intro N
      obtain ⟨n, hn, hgt⟩ := Filter.frequently_atTop.mp hnot N
      refine ⟨n, hn, ?_⟩; dsimp only [A]; rw [mem_ofPred_eq]
      have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      linarith [not_le.mp hgt, mul_pos hεk hsq_pos]
    have hAn_le (n : ℕ) : P (A n) ≤
        2 * ENNReal.ofReal (Real.exp (-(εk ^ 2 / 8) * ((n : ℝ) + 1))) := by
      let Bn : ℝ≥0 → Ω → ℝ := fun s ω ↦ W' ((n : ℝ≥0) + s) ω - W' (n : ℝ≥0) ω
      have hBn : IsBrownianReal Bn P := hW'.shift (n : ℝ≥0)
      have hBnm (s : ℝ≥0) : Measurable (Bn s) := (hW'_meas _).sub (hW'_meas _)
      have hBnc (ω : Ω) : Continuous (Bn · ω) :=
        ((hW'_cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
      let an : ℝ := (εk / 2) * Real.sqrt ((n : ℝ) + 1)
      have han : 0 < an := mul_pos (half_pos hεk) (Real.sqrt_pos.mpr (by positivity))
      have hsub_union : A n ⊆ ({ω | W' 0 ω = 0}ᶜ) ∪
          ({ω | ∃ s ≤ (1 : ℝ≥0), an < Bn s ω} ∪ {ω | ∃ s ≤ (1 : ℝ≥0), an < (-Bn) s ω}) := by
        intro ω hω; by_cases h0ω : W' 0 ω = 0
        · right; rw [mem_ofPred_eq] at hω
          have hex : ∃ x ∈ Icc (n : ℝ) ((n : ℝ) + 1),
              an < |ProbabilityTheory.reflectedContMod W' x.toNNReal ω -
                ProbabilityTheory.reflectedContMod W' (n : ℝ≥0) ω| := by
            by_contra hall; push Not at hall
            rw [saoOscOnUnit_def] at hω
            refine not_le.mpr hω (csSup_le ⟨0, ⟨n, ⟨le_rfl, by linarith⟩, ?_⟩⟩
              fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hall x hx)
            dsimp only; rw [Real.toNNReal_natCast, sub_self, abs_zero]
          obtain ⟨x, hx, hlt⟩ := hex
          rw [reflectedContMod_eq_of_continuous (hW'_cont ω) h0ω,
            reflectedContMod_eq_of_continuous (hW'_cont ω) h0ω] at hlt
          let s : ℝ≥0 := (x - n).toNNReal
          have hs1 : s ≤ 1 := by dsimp only [s]; rw [Real.toNNReal_le_one]; linarith [hx.2]
          have hns : (n : ℝ≥0) + s = x.toNNReal := by
            ext; dsimp only [s]
            rw [NNReal.coe_add, NNReal.coe_natCast, Real.coe_toNNReal _ (by linarith [hx.1]),
              Real.coe_toNNReal _ (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])]; ring
          rw [← hns] at hlt
          rcases lt_abs.mp hlt with hpos | hneg
          · exact Or.inl ⟨s, hs1, hpos⟩
          · exact Or.inr ⟨s, hs1, hneg⟩
        · exact Or.inl h0ω
      have h0_null : P ({ω | W' 0 ω = 0}ᶜ) = 0 :=
        ae_iff.mp hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero
      have h1 := htail Bn hBn hBnm hBnc han
      have h2 := htail (-Bn) hBn.neg (fun s ↦ (hBnm s).neg) (fun ω ↦ (hBnc ω).neg) han
      have han_sq : -(an ^ 2 / 2) = -(εk ^ 2 / 8) * ((n : ℝ) + 1) := by
        dsimp only [an]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [han_sq] at h1 h2
      calc P (A n)
          ≤ P ({ω | W' 0 ω = 0}ᶜ) + (P {ω | ∃ s ≤ (1 : ℝ≥0), an < Bn s ω} +
              P {ω | ∃ s ≤ (1 : ℝ≥0), an < (-Bn) s ω}) :=
            (measure_mono hsub_union).trans ((measure_union_le _ _).trans
              (add_le_add le_rfl (measure_union_le _ _)))
        _ = P {ω | ∃ s ≤ (1 : ℝ≥0), an < Bn s ω} +
              P {ω | ∃ s ≤ (1 : ℝ≥0), an < (-Bn) s ω} := by rw [h0_null, zero_add]
        _ ≤ 2 * ENNReal.ofReal (Real.exp (-(εk ^ 2 / 8) * ((n : ℝ) + 1))) := by
            rw [two_mul]; exact add_le_add h1 h2
    have hsum_real : Summable fun n : ℕ ↦ 2 * Real.exp (-(εk ^ 2 / 8) * ((n : ℝ) + 1)) := by
      have hc_pos : 0 < εk ^ 2 / 8 := by positivity
      have hrew (n : ℕ) : 2 * Real.exp (-(εk ^ 2 / 8) * ((n : ℝ) + 1)) =
          (2 * Real.exp (-(εk ^ 2 / 8))) * (Real.exp (-(εk ^ 2 / 8))) ^ n := by
        rw [← Real.exp_nat_mul, mul_assoc 2, ← Real.exp_add]; congr 2; ring
      simp_rw [hrew]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hAn_le) ?_)
    have heq_ofReal (n : ℕ) :
        2 * ENNReal.ofReal (Real.exp (-(εk ^ 2 / 8) * ((n : ℝ) + 1))) =
          ENNReal.ofReal (2 * Real.exp (-(εk ^ 2 / 8) * ((n : ℝ) + 1))) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    simp_rw [heq_ofReal]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  filter_upwards [hae, hW'.toIsPreBrownianReal.eval_zero_ae_eq_zero, ae_all_iff.mpr hbc] with ω
    hω_eq hω0 hω_osc
  have hW_cont : Continuous (W · ω) := (funext hω_eq) ▸ hW'_cont ω
  have hW0 : W 0 ω = 0 := (hω_eq 0).symm.trans hω0
  have hrefl_eq (s : ℝ≥0) :
      ProbabilityTheory.reflectedContMod W s ω = ProbabilityTheory.reflectedContMod W' s ω := by
    rw [reflectedContMod_eq_of_continuous hW_cont hW0 s,
      reflectedContMod_eq_of_continuous (hW'_cont ω) hω0 s, hω_eq s]
  refine ⟨hW0, fun N ↦ ?_, ?_⟩
  · have huc_Icc : UniformContinuousOn (W · ω) (Icc 0 (N : ℝ≥0)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hW_cont.continuousOn
    have huc_toNN : UniformContinuous fun q : ℚ ↦ (q : ℝ).toNNReal := by
      rw [Metric.uniformContinuous_iff]; intro ε hε; refine ⟨ε, hε, fun q₁ q₂ h ↦ ?_⟩
      change |((q₁ : ℝ).toNNReal : ℝ) - ((q₂ : ℝ).toNNReal : ℝ)| < ε
      have hq : |(q₁ : ℝ) - (q₂ : ℝ)| < ε := by simpa only [Rat.dist_eq] using h
      refine lt_of_le_of_lt ?_ hq; simp only [Real.coe_toNNReal']
      cases le_total 0 (q₁ : ℝ) <;> cases le_total 0 (q₂ : ℝ) <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        cases abs_cases ((q₁ : ℝ) - (q₂ : ℝ)) <;> rw [abs_le] <;> constructor <;> linarith
    refine huc_Icc.comp huc_toNN.uniformContinuousOn fun q hq ↦ ⟨bot_le, ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast,
      Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq.1)]
    exact_mod_cast hq.2
  · have hosc_eq (n : ℕ) : saoOscOnUnit W n ω = saoOscOnUnit W' n ω := by
      simp only [saoOscOnUnit_def, hrefl_eq]
    simp_rw [hosc_eq]; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := (hω_osc k).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hnn : 0 ≤ (1 / Real.sqrt ((n : ℝ) + 1)) * saoOscOnUnit W' n ω :=
      mul_nonneg (one_div_nonneg.mpr hsq_pos.le) (saoOscOnUnit_nonneg W' n ω)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hle := mul_le_mul_of_nonneg_left (hN n hn) (one_div_nonneg.mpr hsq_pos.le)
    have hrhs : (1 / Real.sqrt ((n : ℝ) + 1)) *
        ((1 / ((k : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp [hsq_pos.ne']
    exact (hle.trans_eq hrhs).trans_lt hk

end ProbabilityTheory
