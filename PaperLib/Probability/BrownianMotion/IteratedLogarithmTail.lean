module

public import PaperLib.Probability.BrownianMotion.IteratedLogarithm
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tail Normalized Envelopes and Upper Rate in Khintchine's LIL

This module defines the tail normalized extremal envelopes `ProbabilityTheory.lilTailSup` and
`ProbabilityTheory.lilTailInf` for real-valued stochastic processes, establishes their basic
symmetry, domination, and almost-sure monotonicity properties for standard Brownian motion, and
proves the upper convergence-rate bound `(log (log t) / log (log (log t))) * (lilTailSup W t - 1)
≤ 3 / 4 + δ` (Khoshnevisan–Levin–Shi 2005, upper half of Theorem 1.2) under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.lilTailSup`, `ProbabilityTheory.lilTailSup_def`,
  `ProbabilityTheory.lilTailSup_apply`, `ProbabilityTheory.lilTailInf`,
  `ProbabilityTheory.lilTailInf_def`, `ProbabilityTheory.lilTailInf_apply`: tail normalized
  extremal envelopes.
* `ProbabilityTheory.lilTailInf_eq_neg_lilTailSup_neg`, `ProbabilityTheory.le_lilTailSup`,
  `ProbabilityTheory.lilTailInf_le`, `ProbabilityTheory.IsBrownianReal.ae_le_lilTailSup`,
  `ProbabilityTheory.IsBrownianReal.ae_lilTailInf_le`,
  `ProbabilityTheory.IsBrownianReal.ae_antitoneOn_lilTailSup`,
  `ProbabilityTheory.IsBrownianReal.ae_monotoneOn_lilTailInf`,
  `ProbabilityTheory.IsBrownianReal.ae_bddAbove_lilTailSet`: symmetry, domination, and
  monotonicity properties of the tail envelopes.
* `ProbabilityTheory.nonempty_lilTailIndex`, `ProbabilityTheory.antitoneOn_log_div_Ici_exp`,
  `ProbabilityTheory.IsBrownianReal.ae_eventually_lilTailSup_rate_le`: helper geometry and the
  Khoshnevisan–Levin–Shi upper convergence-rate bound.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Tail Normalized Suprema and Infima -/

section TailEnvelopes

/-- The tail normalized supremum `sup_{s ≥ t} W_s(ω) / lilScale(s)` of a real process `W`. -/
def lilTailSup {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)})

/-- Defining formula for `ProbabilityTheory.lilTailSup`. -/
theorem lilTailSup_def {Ω : Type*} :
    (lilTailSup : (ℝ≥0 → Ω → ℝ) → ℝ → Ω → ℝ) =
      fun W t ω ↦ sSup ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.lilTailSup`. -/
@[simp]
theorem lilTailSup_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    lilTailSup W t ω =
      sSup ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}) := by
  rfl

/-- The tail normalized infimum `inf_{s ≥ t} W_s(ω) / lilScale(s)` of a real process `W`. -/
def lilTailInf {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  sInf ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)})

/-- Defining formula for `ProbabilityTheory.lilTailInf`. -/
theorem lilTailInf_def {Ω : Type*} :
    (lilTailInf : (ℝ≥0 → Ω → ℝ) → ℝ → Ω → ℝ) =
      fun W t ω ↦ sInf ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.lilTailInf`. -/
@[simp]
theorem lilTailInf_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    lilTailInf W t ω =
      sInf ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}) := by
  rfl

/-- Reflection symmetry between `lilTailInf` and `lilTailSup`:
`lilTailInf W t ω = -lilTailSup (-W) t ω`. -/
theorem lilTailInf_eq_neg_lilTailSup_neg {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    lilTailInf W t ω = -lilTailSup (-W) t ω := by
  rw [lilTailInf_apply, lilTailSup_apply, ← Real.sInf_neg]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_neg, Pi.neg_apply, neg_div]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by linarith⟩⟩

/-- Pointwise upper domination by `lilTailSup` whenever the tail normalized values are bounded
above. -/
theorem le_lilTailSup {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hbdd : BddAbove ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}))
    {s : ℝ≥0} (hts : t ≤ (s : ℝ)) :
    W s ω / lilScale (s : ℝ) ≤ lilTailSup W t ω := by
  rw [lilTailSup_apply]; exact le_csSup hbdd ⟨s, hts, rfl⟩

/-- Pointwise lower domination by `lilTailInf` whenever the tail normalized values are bounded
below. -/
theorem lilTailInf_le {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hbdd : BddBelow ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}))
    {s : ℝ≥0} (hts : t ≤ (s : ℝ)) :
    lilTailInf W t ω ≤ W s ω / lilScale (s : ℝ) := by
  rw [lilTailInf_apply]; exact csInf_le hbdd ⟨s, hts, rfl⟩

/-- The tail index set `{s : ℝ≥0 | t ≤ (s : ℝ)}` is nonempty for every `t : ℝ`. -/
theorem nonempty_lilTailIndex (t : ℝ) : {s : ℝ≥0 | t ≤ (s : ℝ)}.Nonempty :=
  ⟨⟨max t 0, le_max_right _ _⟩, Set.mem_ofPred_eq.mpr (le_max_left _ _)⟩

/-- Almost surely, the tail normalized ratio set `{W_s(ω) / lilScale(s) | s ≥ t}` is bounded
above simultaneously for every `t > exp 1`. -/
theorem IsBrownianReal.ae_bddAbove_lilTailSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t > Real.exp 1,
      BddAbove ((fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) '' {s : ℝ≥0 | t ≤ (s : ℝ)}) := by
  filter_upwards [hW.cont, hW.ae_eventually_lt_mul_lilScale zero_lt_one] with ω hcont hev
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  intro t ht
  let t₀ : ℝ≥0 := ⟨t, (Real.exp_pos 1).le.trans ht.le⟩
  have hcont_seg : ContinuousOn (fun s : ℝ≥0 ↦ W s ω / lilScale (s : ℝ)) (Icc t₀ T₀) :=
    ContinuousOn.div hcont.continuousOn
      (continuousOn_lilScale.comp NNReal.continuous_coe.continuousOn fun _ hs ↦
        ht.trans_le (NNReal.coe_le_coe.mpr hs.1))
      fun _ hs ↦ (lilScale_pos (ht.trans_le (NNReal.coe_le_coe.mpr hs.1))).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont_seg
  refine ⟨max M 2, ?_⟩
  rintro y ⟨s, hts, rfl⟩
  rcases le_total s T₀ with hsT₀ | hT₀s
  · exact (hM ⟨s, ⟨NNReal.coe_le_coe.mp hts, hsT₀⟩, rfl⟩).trans (le_max_left _ _)
  · have hlt : W s ω < 2 * lilScale (s : ℝ) := by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hT₀ s hT₀s
    exact ((div_lt_iff₀ (lilScale_pos (ht.trans_le hts))).mpr hlt).le.trans (le_max_right _ _)

/-- Almost surely, `W s ω / lilScale s ≤ lilTailSup W t ω` simultaneously for all `t > exp 1`
and `s ≥ t`. -/
theorem IsBrownianReal.ae_le_lilTailSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t > Real.exp 1, ∀ s : ℝ≥0, t ≤ (s : ℝ) →
      W s ω / lilScale (s : ℝ) ≤ lilTailSup W t ω := by
  filter_upwards [hW.ae_bddAbove_lilTailSet] with ω hbdd t ht _ hts
  exact le_lilTailSup (hbdd t ht) hts

/-- Almost surely, `lilTailInf W t ω ≤ W s ω / lilScale s` simultaneously for all `t > exp 1`
and `s ≥ t`. -/
theorem IsBrownianReal.ae_lilTailInf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t > Real.exp 1, ∀ s : ℝ≥0, t ≤ (s : ℝ) →
      lilTailInf W t ω ≤ W s ω / lilScale (s : ℝ) := by
  filter_upwards [hW.neg.ae_le_lilTailSup] with ω hω t ht s hts
  rw [lilTailInf_eq_neg_lilTailSup_neg]
  have h := hω t ht s hts
  change -W s ω / lilScale (s : ℝ) ≤ lilTailSup (-W) t ω at h
  rw [neg_div] at h; linarith

/-- Almost surely, `t ↦ lilTailSup W t ω` is antitone on `(exp 1, ∞)`. -/
theorem IsBrownianReal.ae_antitoneOn_lilTailSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, AntitoneOn (fun t : ℝ ↦ lilTailSup W t ω) (Ioi (Real.exp 1)) := by
  filter_upwards [hW.ae_bddAbove_lilTailSet] with ω hbdd t₁ ht₁ t₂ _ h12
  dsimp only; rw [lilTailSup_apply, lilTailSup_apply]
  exact csSup_le_csSup (hbdd t₁ ht₁) ((nonempty_lilTailIndex t₂).image _)
    (Set.image_mono fun _ hs ↦ h12.trans hs)

/-- Almost surely, `t ↦ lilTailInf W t ω` is monotone on `(exp 1, ∞)`. -/
theorem IsBrownianReal.ae_monotoneOn_lilTailInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, MonotoneOn (fun t : ℝ ↦ lilTailInf W t ω) (Ioi (Real.exp 1)) := by
  filter_upwards [hW.neg.ae_antitoneOn_lilTailSup] with ω hω t₁ ht₁ t₂ ht₂ h12
  dsimp only; rw [lilTailInf_eq_neg_lilTailSup_neg, lilTailInf_eq_neg_lilTailSup_neg]
  exact neg_le_neg (hω ht₁ ht₂ h12)

end TailEnvelopes

/-! ### 2. Analytic, Reflection, and Upper Rate Bound -/

section UpperRateBound

/-- `u ↦ Real.log u / u` is antitone on `[exp 1, ∞)`. -/
theorem antitoneOn_log_div_Ici_exp :
    AntitoneOn (fun u : ℝ ↦ Real.log u / u) (Ici (Real.exp 1)) := by
  intro u₁ hu₁ u₂ _ h12
  rw [mem_Ici] at hu₁
  have hu₁_pos : 0 < u₁ := (Real.exp_pos 1).trans_le hu₁
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans_le h12
  have hlog₁ : 1 ≤ Real.log u₁ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu₁
  have hlog_step : Real.log u₂ - Real.log u₁ ≤ u₂ / u₁ - 1 := by
    rw [← Real.log_div hu₂_pos.ne' hu₁_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu₂_pos hu₁_pos)
  have h1 := mul_le_mul_of_nonneg_left hlog_step hu₁_pos.le
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hu₁_pos.ne'] at h1
  have h2 := le_mul_of_one_le_right (sub_nonneg.mpr h12) hlog₁
  exact (div_le_div_iff₀ hu₂_pos hu₁_pos).mpr (by nlinarith)

private lemma telescoping_inv_grid_sum {m K : ℕ} (hm : 4 ≤ m)
    (hK : ∀ j < K, Real.exp m + (j : ℝ) / m < Real.exp (m + 1)) :
    ∑ j ∈ Finset.range K, (Real.exp m + (j : ℝ) / m)⁻¹ ≤ 2 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let u : ℕ → ℝ := fun j ↦ Real.exp m + (j : ℝ) / m
  have hu_pos : ∀ j, 0 < u j := fun j ↦ by dsimp [u]; positivity
  rcases eq_or_ne K 0 with rfl | hK0
  · simp
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK0
  have hstep : ∀ i : ℕ, (u (i + 1))⁻¹ ≤ (m : ℝ) * (Real.log (u (i + 1)) - Real.log (u i)) := by
    intro i
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos (hu_pos (i + 1)) (hu_pos i))
    rw [inv_div, Real.log_div (hu_pos _).ne' (hu_pos _).ne'] at hlog
    have hdiff : u (i + 1) - u i = (m : ℝ)⁻¹ := by dsimp [u]; push_cast; ring
    have heq : 1 - u i / u (i + 1) = (m : ℝ)⁻¹ / u (i + 1) := by
      rw [← hdiff]; field_simp [(hu_pos _).ne']
    have h2 := mul_le_mul_of_nonneg_left (heq ▸ hlog) hm_pos.le
    rwa [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h2
  have huK_lt : u K' < Real.exp ((m : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hK K' (Nat.lt_succ_self K')
  have hlogK : Real.log (u K') < (m : ℝ) + 1 := by
    rw [← Real.log_exp ((m : ℝ) + 1)]; exact Real.log_lt_log (hu_pos K') huK_lt
  have hlog0 : Real.log (u 0) = (m : ℝ) := by simp [u]
  have hsum_tail : ∑ i ∈ Finset.range K', (u (i + 1))⁻¹ ≤ (m : ℝ) := by
    calc ∑ i ∈ Finset.range K', (u (i + 1))⁻¹
        ≤ (m : ℝ) * ∑ i ∈ Finset.range K', (Real.log (u (i + 1)) - Real.log (u i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (m : ℝ) * (Real.log (u K') - Real.log (u 0)) := by
          rw [Finset.sum_range_sub (fun i ↦ Real.log (u i)) K']
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
      _ = (m : ℝ) := mul_one _
  have hu0_le : (u 0)⁻¹ ≤ 1 := by
    simp only [u, Nat.cast_zero, zero_div, add_zero, ← Real.exp_neg]
    exact Real.exp_le_one_iff.mpr (by linarith [show (4 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
  rw [Finset.sum_range_succ']
  change (∑ i ∈ Finset.range K', (u (i + 1))⁻¹) + (u 0)⁻¹ ≤ 2 * (m : ℝ)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

section ReflectionBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma supVal_unitIntervalRestrict_smul {Ω' : Type*} {X : ℝ≥0 → Ω' → ℝ}
    (hX : ∀ ω, Continuous (X · ω)) {T : ℝ≥0} (hT : 0 < T) (ω : Ω') :
    √(T : ℝ) *
      (unitIntervalRestrict (fun t ω' ↦ (√(T : ℝ))⁻¹ * X (T * t) ω')
        (fun ω' ↦ continuous_const.mul ((hX ω').comp (continuous_const.mul continuous_id)))
        ω).supVal = processRunningMax X T ω := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hsq_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let γ := unitIntervalRestrict (fun t ω' ↦ (√(T : ℝ))⁻¹ * X (T * t) ω')
    (fun ω' ↦ continuous_const.mul ((hX ω').comp (continuous_const.mul continuous_id))) ω
  rw [← ContinuousMap.supVal_smul_of_nonneg γ hsq_pos.le, ContinuousMap.supVal_def,
    processRunningMax_def]
  congr 1; ext y
  simp only [mem_range, ContinuousMap.smul_apply, smul_eq_mul, unitIntervalRestrict_apply, γ,
    ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mem_image, mem_Icc]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨T * ⟨u.1, u.2.1⟩, ⟨bot_le,
      (mul_le_mul_of_nonneg_left (show (⟨u.1, u.2.1⟩ : ℝ≥0) ≤ 1 from u.2.2) T.2).trans_eq
        (mul_one T)⟩, hu⟩,
    fun ⟨s, ⟨_, hsT⟩, hy⟩ ↦ ⟨⟨(s : ℝ) / (T : ℝ), div_nonneg s.2 T.2,
      (div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr hsT)⟩, by
      rw [← hy]; congr 1; exact NNReal.eq (mul_div_cancel₀ _ hT_pos.ne')⟩⟩

private lemma hasLaw_processRunningMax_foldedNormal (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (processRunningMax W T) (TauCeti.Probability.foldedNormalMeasure 0 √(T : ℝ)) P := by
  classical
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (W · ω) then W t ω else 0
  have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦ by
    by_cases h : Continuous (W · ω) <;> simp [W', h, continuous_const]
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ (√(T : ℝ))⁻¹ * W' (T * t) ω
  have hU_cont : ∀ ω, Continuous (U · ω) := fun ω ↦
    continuous_const.mul ((hW'_cont ω).comp (continuous_const.mul continuous_id))
  have hU_law := hasLaw_unitIntervalRestrict_stdWienerMeasure
    ((hW.toIsPreBrownianReal.congr fun t ↦ hW.cont.mono fun ω hω ↦ by simp [W', hω]).smul hT.ne')
    hU_cont
  let G : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ (√(T : ℝ))⁻¹ * gluedWienerProcess (T * t) ω
  have hG_cont : ∀ ω, Continuous (G · ω) := fun ω ↦
    continuous_const.mul
      ((continuous_gluedWienerProcess ω).comp (continuous_const.mul continuous_id))
  have hG_law := hasLaw_unitIntervalRestrict_stdWienerMeasure
    (isPreBrownianReal_gluedWienerProcess.smul hT.ne') hG_cont
  have hglued_law :=
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    ).hasLaw_processRunningMax_foldedNormalMeasure
      continuous_gluedWienerProcess gluedWienerProcess_zero hT
  let f : C(unitInterval, ℝ) → ℝ := fun γ ↦ √(T : ℝ) * γ.supVal
  have hf_meas : Measurable f := measurable_const.mul ContinuousMap.measurable_supVal
  have hf_G : f ∘ unitIntervalRestrict G hG_cont = processRunningMax gluedWienerProcess T :=
    funext (supVal_unitIntervalRestrict_smul continuous_gluedWienerProcess hT)
  have hf_W' : f ∘ unitIntervalRestrict U hU_cont = processRunningMax W' T :=
    funext (supVal_unitIntervalRestrict_smul hW'_cont hT)
  have hW_ae_eq : processRunningMax W T =ᵐ[P] f ∘ unitIntervalRestrict U hU_cont :=
    hW.cont.mono fun ω hω ↦ by rw [hf_W']; simp [processRunningMax_def, W', hω]
  have hmap : P.map (f ∘ unitIntervalRestrict U hU_cont) =
      TauCeti.Probability.foldedNormalMeasure 0 √(T : ℝ) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hU_law.aemeasurable,
      hU_law.map_eq, ← hG_law.map_eq,
      AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hG_law.aemeasurable,
      hf_G, hglued_law.map_eq]
  exact (⟨hf_meas.comp_aemeasurable hU_law.aemeasurable, hmap⟩ : HasLaw _ _ P).congr hW_ae_eq

private lemma measureReal_Ici_gaussianReal_eq_gaussianQ {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    (gaussianReal 0 v).real (Ici a) = gaussianQ (a / √(v : ℝ)) := by
  have hsingleton : (gaussianReal 0 v).real {a} = 0 := by
    have h0 : gaussianReal 0 v {a} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 hv.ne']
      exact MeasureTheory.withDensity_absolutelyContinuous _ _ (measure_singleton a)
    simp [measureReal_def, h0]
  rw [show Ici a = {a} ∪ Ioi a from by ext x; simp [le_iff_eq_or_lt],
    measureReal_union (disjoint_singleton_left.mpr (lt_irrefl a)) measurableSet_Ioi,
    hsingleton, zero_add, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv.ne' a,
    zero_sub, neg_div, gaussianQ_eq_cdf_neg]

private lemma measureReal_exists_Icc_ge_le_two_mul_gaussianQ (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} :
    P.real {ω | ∃ t ∈ Icc 0 T, a ≤ W t ω} ≤ 2 * gaussianQ (a / √(T : ℝ)) := by
  have hM_law := hasLaw_processRunningMax_foldedNormal hW hT
  have hset : {ω | ∃ t ∈ Icc 0 T, a ≤ W t ω} =ᵐ[P] processRunningMax W T ⁻¹' Ici a :=
    hW.cont.mono fun ω hω ↦
      ⟨fun ⟨_, ht, hta⟩ ↦ hta.trans (le_processRunningMax_of_mem_Icc hω ht),
       fun hM ↦ by obtain ⟨t, ht, hteq⟩ := exists_mem_Icc_eq_processRunningMax hω T
                   exact ⟨t, ht, hteq.symm ▸ hM⟩⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [measureReal_congr hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hM_law.aemeasurable measurableSet_Ici, hM_law.map_eq,
    TauCeti.Probability.foldedNormalMeasure_of_scale_pos (Real.sqrt_pos.mpr hT_pos),
    show (√(T : ℝ) ^ 2).toNNReal = T by
      ext; rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt hT_pos.le],
    Measure.map_apply continuous_abs.measurable measurableSet_Ici]
  have hsub : (|·| : ℝ → ℝ) ⁻¹' Ici a ⊆ Ici a ∪ Iic (-a) := fun y hy ↦ by
    rcases le_total 0 y with h0 | h0
    · left; rwa [mem_preimage, mem_Ici, abs_of_nonneg h0] at hy
    · right; rw [mem_preimage, mem_Ici, abs_of_nonpos h0] at hy; exact mem_Iic.mpr (by linarith)
  have hneg_eq : (gaussianReal 0 T).real (Iic (-a)) = (gaussianReal 0 T).real (Ici a) := by
    have hsym : (gaussianReal 0 T).map Neg.neg = gaussianReal 0 T := by
      simpa using gaussianReal_map_neg (μ := 0) (v := T)
    rw [← hsym, map_measureReal_apply measurable_neg measurableSet_Iic, hsym,
      show Neg.neg ⁻¹' Iic (-a) = Ici a from Set.ext fun _ ↦ neg_le_neg_iff]
  calc ((gaussianReal 0 T) ((|·| : ℝ → ℝ) ⁻¹' Ici a)).toReal
      ≤ (gaussianReal 0 T).real (Ici a ∪ Iic (-a)) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 T).real (Ici a) + (gaussianReal 0 T).real (Iic (-a)) :=
        measureReal_union_le _ _
    _ = 2 * gaussianQ (a / √(T : ℝ)) := by
        rw [hneg_eq, measureReal_Ici_gaussianReal_eq_gaussianQ hT, two_mul]

end ReflectionBounds

private lemma gaussianQ_lt_inv_mul_exp {x : ℝ} (hx : 0 < x) :
    gaussianQ x < (x * √(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have hmg := mul_gaussianQ_lt_gaussianPDFReal x
  rw [gaussianPDFReal_def] at hmg
  simp only [NNReal.coe_one, mul_one, sub_zero] at hmg
  calc gaussianQ x < (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) / x := (lt_div_iff₀' hx).mpr hmg
    _ = (x * √(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by rw [div_eq_mul_inv, mul_inv]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma ae_eventually_div_lilScale_le_rate (hW : IsBrownianReal W P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ s : ℝ≥0 in atTop,
      W s ω / lilScale (s : ℝ) ≤
        1 + (3 / 4 + δ / 2) *
          (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c₁ : ℝ := 3 / 4 + δ / 4; let c₂ : ℝ := 3 / 4 + δ / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_lt : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁_lt
  obtain ⟨m₀, hm₀⟩ :
      ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m ≥ m₀, c₁ ≤ c₂ * ((m : ℝ) / ((m : ℝ) + 2)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 + 2 / (m : ℝ))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
      (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
    have hdiv : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      rw [add_zero, inv_one] at h0
      refine h0.congr' (eventually_ge_atTop 1 |>.mono fun m hm ↦ ?_)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      field_simp [hm_pos.ne']
    have hlim : Tendsto (fun m : ℕ ↦ c₂ * ((m : ℝ) / ((m : ℝ) + 2))) atTop (𝓝 c₂) := by
      simpa [mul_one] using (tendsto_const_nhds (x := c₂)).mul hdiv
    obtain ⟨m₁, hm₁⟩ := (hlim.eventually (lt_mem_nhds hc₁_lt)).exists_forall_of_atTop
    exact ⟨max m₁ 4, le_max_right _ _, fun m hm ↦ (hm₁ m ((le_max_left _ _).trans hm)).le⟩
  let K : ℕ → ℕ := fun m ↦ ⌈(m : ℝ) * (Real.exp (m + 1) - Real.exp m)⌉₊
  let u : ℕ → ℕ → ℝ := fun m j ↦ Real.exp m + (j : ℝ) / (m : ℝ)
  let sPt : ℕ → ℕ → ℝ≥0 := fun m j ↦ ⟨Real.exp (u m j), (Real.exp_pos _).le⟩
  let bPt : ℕ → ℕ → ℝ := fun m j ↦ lilScale (sPt m j : ℝ) * (1 + c₁ * Real.log (m : ℝ) / (m : ℝ))
  let E : ℕ → Set Ω := fun m ↦
    ⋃ j ∈ Finset.range (K m), {ω | ∃ t ∈ Icc 0 (sPt m (j + 1)), bPt m j ≤ W t ω}
  have hu_lt : ∀ m ≥ 4, ∀ j < K m, u m j < Real.exp (m + 1) := fun m hm j hj ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiff_pos : 0 < (m : ℝ) * (Real.exp (m + 1) - Real.exp m) :=
      mul_pos hm_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    have hj_lt_ceil : (j : ℝ) + 1 ≤ (K m : ℝ) := by exact_mod_cast (hj : j + 1 ≤ K m)
    have hceil_lt : (K m : ℝ) < (m : ℝ) * (Real.exp (m + 1) - Real.exp m) + 1 :=
      Nat.ceil_lt_add_one hdiff_pos.le
    have hdiv_lt : (j : ℝ) / (m : ℝ) < Real.exp (m + 1) - Real.exp m :=
      (div_lt_iff₀ hm_pos).mpr (by linarith)
    dsimp [u]; linarith
  let C : ℝ := 4 * Real.exp (2 + 4 * c₁); let pExp : ℝ := 2 * c₁ - 1 / 2
  have hpExp_gt : 1 < pExp := by dsimp [pExp, c₁]; linarith
  have hE_bound : ∀ m ≥ 4, P.real (E m) ≤ C * (((m : ℝ) ^ pExp)⁻¹) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hcell : ∀ j ∈ Finset.range (K m),
        P.real {ω | ∃ t ∈ Icc 0 (sPt m (j + 1)), bPt m j ≤ W t ω} ≤
          2 * Real.exp (2 + 4 * c₁) / √(m : ℝ) * (u m j)⁻¹ * (m : ℝ) ^ (-2 * c₁) := by
      intro j hj
      have hum_ge : Real.exp m ≤ u m j := by
        dsimp [u]; linarith [div_nonneg (Nat.cast_nonneg j) hm_pos.le]
      have hum_lt : u m j < Real.exp (m + 1) := hu_lt m hm j (Finset.mem_range.mp hj)
      have hum_pos : 0 < u m j := (Real.exp_pos m).trans_le hum_ge
      have hL_ge : (m : ℝ) ≤ Real.log (u m j) := by
        rw [← Real.log_exp m]; exact Real.log_le_log (Real.exp_pos m) hum_ge
      have hL_lt : Real.log (u m j) < (m : ℝ) + 1 := by
        rw [← Real.log_exp ((m : ℝ) + 1)]
        exact Real.log_lt_log hum_pos (by simpa [Nat.cast_add, Nat.cast_one] using hum_lt)
      have hs_pos : 0 < sPt m (j + 1) := by rw [← NNReal.coe_pos]; exact Real.exp_pos _
      have hrefl := measureReal_exists_Icc_ge_le_two_mul_gaussianQ (T := sPt m (j + 1)) hW hs_pos
        (a := bPt m j)
      let x : ℝ := bPt m j / √(sPt m (j + 1) : ℝ)
      have hratio_s : (sPt m j : ℝ) / (sPt m (j + 1) : ℝ) = Real.exp (-1 / (m : ℝ)) := by
        change Real.exp (u m j) / Real.exp (u m (j + 1)) = Real.exp (-1 / (m : ℝ))
        rw [← Real.exp_sub]; congr 1; dsimp [u]; push_cast; field_simp [hm_pos.ne']; ring
      have hL_pos : 0 < Real.log (u m j) := hm_pos.trans_le hL_ge
      have hx_eq : x = √(2 * Real.exp (-1 / (m : ℝ)) * Real.log (u m j)) *
          (1 + c₁ * Real.log (m : ℝ) / (m : ℝ)) := by
        dsimp [x, bPt]
        rw [lilScale_apply, div_eq_mul_inv, mul_assoc,
          mul_comm (1 + c₁ * Real.log (m : ℝ) / (m : ℝ)), ← mul_assoc, ← div_eq_mul_inv,
          ← Real.sqrt_div (by change 0 ≤ 2 * (sPt m j : ℝ) * Real.log (Real.log (Real.exp (u m j)))
                              rw [Real.log_exp]; positivity)]
        congr 1
        change √(2 * (sPt m j : ℝ) * Real.log (Real.log (Real.exp (u m j))) /
            (sPt m (j + 1) : ℝ)) = √(2 * Real.exp (-1 / (m : ℝ)) * Real.log (u m j))
        rw [Real.log_exp]; congr 1; rw [mul_div_right_comm, mul_assoc, ← hratio_s]; ring
      have he_neg_ge : (1 / 4 : ℝ) ≤ Real.exp (-1 / (m : ℝ)) := by
        have h1 : (-1 : ℝ) ≤ -1 / (m : ℝ) := by
          rw [neg_div, neg_le_neg_iff]; exact (div_le_one hm_pos).mpr hm1
        have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        exact h2.trans (Real.exp_le_exp.mpr h1)
      have hx_lb : √((m : ℝ) / 2) ≤ x := by
        rw [hx_eq]
        have hmul_lb : (m : ℝ) / 2 ≤ 2 * Real.exp (-1 / (m : ℝ)) * Real.log (u m j) :=
          (show (m : ℝ) / 2 = (1 / 2) * (m : ℝ) by ring).trans_le
            (mul_le_mul (by linarith) hL_ge hm_pos.le (by positivity))
        exact (Real.sqrt_le_sqrt hmul_lb).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
          (by linarith [show 0 ≤ c₁ * Real.log (m : ℝ) / (m : ℝ) by positivity]))
      have hx_pos : 0 < x := (Real.sqrt_pos.mpr (by positivity)).trans_le hx_lb
      have hpre_le : 2 * (x * √(2 * Real.pi))⁻¹ ≤ 2 / √(m : ℝ) := by
        have hsqrt_le : √(m : ℝ) ≤ x * √(2 * Real.pi) := by
          have h1 : √(m : ℝ) ≤ √((m : ℝ) * Real.pi) :=
            Real.sqrt_le_sqrt (le_mul_of_one_le_right hm_pos.le (by linarith [Real.pi_gt_three]))
          have h2 : √((m : ℝ) * Real.pi) = √((m : ℝ) / 2) * √(2 * Real.pi) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
          exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hx_lb (Real.sqrt_nonneg _))
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr hm_pos) hsqrt_le) zero_le_two
      have hx2_lb : Real.log (u m j) + 2 * c₁ * Real.log (m : ℝ) - (2 + 4 * c₁) ≤ x ^ 2 / 2 := by
        rw [hx_eq, mul_pow, Real.sq_sqrt (by positivity)]
        have hexp_ge : 1 - 1 / (m : ℝ) ≤ Real.exp (-1 / (m : ℝ)) := by
          rw [neg_div]; linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
        have hsq_ge : 1 + 2 * c₁ * Real.log (m : ℝ) / (m : ℝ) ≤
            (1 + c₁ * Real.log (m : ℝ) / (m : ℝ)) ^ 2 := by
          linarith [sq_nonneg (c₁ * Real.log (m : ℝ) / (m : ℝ)),
            show (1 + c₁ * Real.log (m : ℝ) / (m : ℝ)) ^ 2 = 1 + 2 * c₁ * Real.log (m : ℝ) /
              (m : ℝ) + (c₁ * Real.log (m : ℝ) / (m : ℝ)) ^ 2 by ring]
        have hprod_ge := mul_le_mul (mul_le_mul_of_nonneg_right hexp_ge hL_pos.le) hsq_ge
          (by positivity) (by positivity)
        have hLm_le2 : Real.log (u m j) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
        have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hm_pos]
        have hcross :
            2 * c₁ * (Real.log (u m j) / (m : ℝ)) * (Real.log (m : ℝ) / (m : ℝ)) ≤ 4 * c₁ := by
          have h1 := mul_le_mul hLm_le2 ((div_le_one hm_pos).mpr hlogm_le)
            (by positivity) (by norm_num)
          nlinarith [hc₁_pos]
        have hmain : 2 * c₁ * Real.log (m : ℝ) ≤
            2 * c₁ * (Real.log (u m j) / (m : ℝ)) * Real.log (m : ℝ) := by
          nlinarith [mul_pos hc₁_pos hlogm_pos, (one_le_div hm_pos).mpr hL_ge]
        have hident :
            (1 - 1 / (m : ℝ)) * Real.log (u m j) * (1 + 2 * c₁ * Real.log (m : ℝ) / (m : ℝ)) =
            Real.log (u m j) + 2 * c₁ * (Real.log (u m j) / (m : ℝ)) * Real.log (m : ℝ) -
              Real.log (u m j) / (m : ℝ) -
              2 * c₁ * (Real.log (u m j) / (m : ℝ)) * (Real.log (m : ℝ) / (m : ℝ)) := by
          field_simp [hm_pos.ne']; ring
        linarith
      have hexp_le :
          Real.exp (-x ^ 2 / 2) ≤ Real.exp (2 + 4 * c₁) * (u m j)⁻¹ * (m : ℝ) ^ (-2 * c₁) := by
        calc Real.exp (-x ^ 2 / 2)
            ≤ Real.exp ((2 + 4 * c₁) + (-Real.log (u m j)) + (-2 * c₁ * Real.log (m : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (2 + 4 * c₁) * (u m j)⁻¹ * (m : ℝ) ^ (-2 * c₁) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hum_pos,
                mul_comm (-2 * c₁), Real.rpow_def_of_pos hm_pos]
      calc P.real {ω | ∃ t ∈ Icc 0 (sPt m (j + 1)), bPt m j ≤ W t ω} ≤ 2 * gaussianQ x := hrefl
        _ ≤ (2 * (x * √(2 * Real.pi))⁻¹) * Real.exp (-x ^ 2 / 2) := by
            linarith [mul_le_mul_of_nonneg_left (gaussianQ_lt_inv_mul_exp hx_pos).le zero_le_two]
        _ ≤ (2 / √(m : ℝ)) * (Real.exp (2 + 4 * c₁) * (u m j)⁻¹ * (m : ℝ) ^ (-2 * c₁)) :=
            mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = 2 * Real.exp (2 + 4 * c₁) / √(m : ℝ) * (u m j)⁻¹ * (m : ℝ) ^ (-2 * c₁) := by ring
    calc P.real (E m)
        ≤ ∑ j ∈ Finset.range (K m), P.real {ω | ∃ t ∈ Icc 0 (sPt m (j + 1)), bPt m j ≤ W t ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (K m),
            (2 * Real.exp (2 + 4 * c₁) / √(m : ℝ) * (u m j)⁻¹ * (m : ℝ) ^ (-2 * c₁)) :=
          Finset.sum_le_sum hcell
      _ = (2 * Real.exp (2 + 4 * c₁) / √(m : ℝ) * (m : ℝ) ^ (-2 * c₁)) *
            ∑ j ∈ Finset.range (K m), (u m j)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 * Real.exp (2 + 4 * c₁) / √(m : ℝ) * (m : ℝ) ^ (-2 * c₁)) * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (telescoping_inv_grid_sum hm (hu_lt m hm)) (by positivity)
      _ = C * (((m : ℝ) ^ pExp)⁻¹) := by
          dsimp [C, pExp]
          rw [← Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow (m : ℝ), div_eq_mul_inv,
            ← Real.rpow_neg hm_pos.le]
          have hpow : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-2 * c₁) * (m : ℝ) =
              (m : ℝ) ^ (-(2 * c₁ - 1 / 2)) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring
          calc 2 * Real.exp (2 + 4 * c₁) * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (m : ℝ) ^ (-2 * c₁) * (2 * (m : ℝ))
              = 4 * Real.exp (2 + 4 * c₁) *
                  ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-2 * c₁) * (m : ℝ)) := by ring
            _ = 4 * Real.exp (2 + 4 * c₁) * (m : ℝ) ^ (-(2 * c₁ - 1 / 2)) := by rw [hpow]
  have hsum : Summable (fun m : ℕ ↦ P.real (E m)) :=
    (summable_nat_add_iff 4).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hE_bound (k + 4) (Nat.le_add_left 4 k))
      (((summable_nat_add_iff 4).mpr (Real.summable_nat_rpow_inv.mpr hpExp_gt)).mul_left C))
  filter_upwards [ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum)] with ω hω
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hω
  let M₀ : ℕ := max M₁ m₀
  refine eventually_atTop.mpr ⟨⟨Real.exp (Real.exp (M₀ : ℝ)), (Real.exp_pos _).le⟩, fun s hs ↦ ?_⟩
  have hs_ge : Real.exp (Real.exp (M₀ : ℝ)) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs
  have hs_pos : 0 < (s : ℝ) := (Real.exp_pos _).trans_le hs_ge
  have hlogs_ge : Real.exp (M₀ : ℝ) ≤ Real.log (s : ℝ) := by
    rw [← Real.log_exp (Real.exp (M₀ : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hs_ge
  have hlogs_pos : 0 < Real.log (s : ℝ) := (Real.exp_pos _).trans_le hlogs_ge
  have hllogs_ge : (M₀ : ℝ) ≤ Real.log (Real.log (s : ℝ)) := by
    rw [← Real.log_exp (M₀ : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hlogs_ge
  let m : ℕ := ⌊Real.log (Real.log (s : ℝ))⌋₊
  have hm_ge_M₀ : M₀ ≤ m := Nat.le_floor hllogs_ge
  have hm_ge_4 : 4 ≤ m := (hm₀.1.trans (le_max_right M₁ m₀)).trans hm_ge_M₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogs_ge_em : Real.exp (m : ℝ) ≤ Real.log (s : ℝ) :=
    (Real.exp_le_exp.mpr (Nat.floor_le (by linarith [hllogs_ge]))).trans_eq (Real.exp_log hlogs_pos)
  have hlogs_lt_em1 : Real.log (s : ℝ) < Real.exp ((m : ℝ) + 1) :=
    (Real.exp_log hlogs_pos).symm ▸ Real.exp_lt_exp.mpr (Nat.lt_floor_add_one _)
  let j : ℕ := ⌊(m : ℝ) * (Real.log (s : ℝ) - Real.exp (m : ℝ))⌋₊
  have hj_lt_K : j < K m := by
    have h1 := mul_lt_mul_of_pos_left (by linarith :
      Real.log (s : ℝ) - Real.exp (m : ℝ) < Real.exp ((m : ℝ) + 1) - Real.exp (m : ℝ)) hm_pos
    exact Nat.cast_lt.mp ((Nat.floor_le (mul_nonneg hm_pos.le
      (sub_nonneg.mpr hlogs_ge_em))).trans_lt (h1.trans_le (Nat.le_ceil _)))
  have hs_ge_sPt : sPt m j ≤ s := by
    change Real.exp (Real.exp (m : ℝ) + (j : ℝ) / (m : ℝ)) ≤ (s : ℝ)
    rw [← Real.exp_log hs_pos]
    have hj_le := (div_le_iff₀' hm_pos).mpr
      (Nat.floor_le (mul_nonneg hm_pos.le (sub_nonneg.mpr hlogs_ge_em)))
    exact Real.exp_le_exp.mpr (by linarith)
  have hs_le_sPt1 : s ≤ sPt m (j + 1) := by
    change (s : ℝ) ≤ Real.exp (Real.exp (m : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ))
    rw [← Real.exp_log hs_pos]
    have hj_lt : (m : ℝ) * (Real.log (s : ℝ) - Real.exp (m : ℝ)) < ((j + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one _
    exact Real.exp_le_exp.mpr (by linarith [(lt_div_iff₀' hm_pos).mpr hj_lt])
  have hW_lt_bPt : W s ω < bPt m j := by
    by_contra hge
    exact hM₁ m ((le_max_left M₁ m₀).trans hm_ge_M₀)
      (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_K, ⟨s, ⟨bot_le, hs_le_sPt1⟩, not_lt.mp hge⟩⟩)
  have hm_exp : Real.exp 1 < (m : ℝ) :=
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans_le (by exact_mod_cast hm_ge_4)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).trans hm_exp
  have hsPt_exp : Real.exp 1 < (sPt m j : ℝ) :=
    (Real.exp_lt_exp.mpr (one_lt_exp_iff.mpr hm_pos)).trans_le (Real.exp_le_exp.mpr
      (by dsimp [u]; linarith [div_nonneg (Nat.cast_nonneg j) hm_pos.le]))
  have hs_exp : Real.exp 1 < (s : ℝ) := hsPt_exp.trans_le (NNReal.coe_le_coe.mpr hs_ge_sPt)
  have hlil_le : lilScale (sPt m j : ℝ) ≤ lilScale (s : ℝ) :=
    strictMonoOn_lilScale.monotoneOn hsPt_exp hs_exp (NNReal.coe_le_coe.mpr hs_ge_sPt)
  have hL_lt : Real.log (Real.log (s : ℝ)) < (m : ℝ) + 1 := by
    rw [← Real.log_exp ((m : ℝ) + 1)]
    exact Real.log_lt_log hlogs_pos (by simpa [add_comm] using hlogs_lt_em1)
  have hL_ge : (m : ℝ) ≤ Real.log (Real.log (s : ℝ)) :=
    Nat.floor_le (by linarith [hm_exp, Real.exp_pos 1])
  have hlogm_le_L : Real.log (m : ℝ) / ((m : ℝ) + 2) ≤
      Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ)) :=
    (div_le_div_of_nonneg_right (Real.log_le_log hm_pos (by linarith)) (by positivity)).trans
      (antitoneOn_log_div_Ici_exp (mem_Ici.mpr (hm_exp.le.trans hL_ge))
        (mem_Ici.mpr (hm_exp.le.trans (by linarith))) (by linarith))
  have hc_step : c₁ * Real.log (m : ℝ) / (m : ℝ) ≤
      c₂ * (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) := by
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos hm_gt1).le
    have hc2_ge := hm₀.2 m ((le_max_right M₁ m₀).trans hm_ge_M₀)
    have h1 : c₁ * Real.log (m : ℝ) / (m : ℝ) ≤ c₂ * (Real.log (m : ℝ) / ((m : ℝ) + 2)) :=
      calc c₁ * Real.log (m : ℝ) / (m : ℝ) = c₁ * (Real.log (m : ℝ) / (m : ℝ)) := by ring
        _ ≤ c₂ * ((m : ℝ) / ((m : ℝ) + 2)) * (Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hc2_ge (by positivity)
        _ = c₂ * (Real.log (m : ℝ) / ((m : ℝ) + 2)) := by field_simp [hm_pos.ne']
    exact h1.trans (mul_le_mul_of_nonneg_left hlogm_le_L hc₂_pos.le)
  have hW_lt : W s ω <
      (1 + c₂ * (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ)))) *
        lilScale (s : ℝ) :=
    hW_lt_bPt.trans_le ((mul_le_mul_of_nonneg_right hlil_le (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (lilScale_pos hs_exp).le).trans_eq (mul_comm _ _)))
  exact ((div_lt_iff₀ (lilScale_pos hs_exp)).mpr hW_lt).le

/-- Khoshnevisan–Levin–Shi upper convergence-rate bound: for every `δ > 0`, almost surely
`(log (log t) / log (log (log t))) * (lilTailSup W t ω - 1) ≤ 3 / 4 + δ` eventually as
`t → ∞`. -/
theorem IsBrownianReal.ae_eventually_lilTailSup_rate_le (hW : IsBrownianReal W P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ in atTop,
      (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) * (lilTailSup W t ω - 1) ≤
        3 / 4 + δ := by
  filter_upwards [ae_eventually_div_lilScale_le_rate hW hδ] with ω hω
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hω
  let c₂ : ℝ := 3 / 4 + δ / 2
  have hc₂_pos : 0 < c₂ := by positivity
  refine eventually_atTop.mpr ⟨max (T₀ : ℝ) (Real.exp (Real.exp (Real.exp 1)) + 1), fun t ht ↦ ?_⟩
  have ht_exp3 : Real.exp (Real.exp (Real.exp 1)) < t :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans ht)
  have hlogt_exp2 : Real.exp (Real.exp 1) < Real.log t := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_lt_log (Real.exp_pos _) ht_exp3
  have hlogt_pos : 0 < Real.log t := (Real.exp_pos _).trans hlogt_exp2
  have hllt_exp : Real.exp 1 < Real.log (Real.log t) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hlogt_exp2
  have hlllt_pos : 0 < Real.log (Real.log (Real.log t)) :=
    zero_lt_one.trans (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hllt_exp)
  have hllt_pos : 0 < Real.log (Real.log t) := (Real.exp_pos 1).trans hllt_exp
  have hsup_le : lilTailSup W t ω ≤
      1 + c₂ * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) := by
    rw [lilTailSup_apply]
    refine csSup_le ((nonempty_lilTailIndex t).image _) ?_
    rintro _ ⟨s, hts, rfl⟩
    have hs_exp3 : Real.exp (Real.exp (Real.exp 1)) < (s : ℝ) := ht_exp3.trans_le hts
    have hlogs_exp2 : Real.exp (Real.exp 1) < Real.log (s : ℝ) := by
      rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_lt_log (Real.exp_pos _) hs_exp3
    have hlls_exp : Real.exp 1 < Real.log (Real.log (s : ℝ)) := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hlogs_exp2
    have hratio := antitoneOn_log_div_Ici_exp (mem_Ici.mpr hllt_exp.le) (mem_Ici.mpr hlls_exp.le)
      (Real.log_le_log hlogt_pos (Real.log_le_log ((Real.exp_pos _).trans ht_exp3) hts))
    have hWs := hT₀ s (NNReal.coe_le_coe.mp (((le_max_left _ _).trans ht).trans hts))
    change W s ω / lilScale (s : ℝ) ≤
      1 + c₂ * (Real.log (Real.log (Real.log (s : ℝ))) / Real.log (Real.log (s : ℝ))) at hWs
    exact hWs.trans (by linarith [mul_le_mul_of_nonneg_left hratio hc₂_pos.le])
  have h1 := mul_le_mul_of_nonneg_left (show lilTailSup W t ω - 1 ≤
    c₂ * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) by linarith)
    (div_nonneg hllt_pos.le hlllt_pos.le)
  have heq : (Real.log (Real.log t) / Real.log (Real.log (Real.log t))) *
      (c₂ * (Real.log (Real.log (Real.log t)) / Real.log (Real.log t))) = c₂ := by
    field_simp [hllt_pos.ne', hlllt_pos.ne']
  exact (h1.trans_eq heq).trans (by dsimp [c₂]; linarith)

end UpperRateBound

end ProbabilityTheory

end
