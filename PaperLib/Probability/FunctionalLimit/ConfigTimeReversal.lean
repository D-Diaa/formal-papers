module

import PaperLib.Probability.FunctionalLimit.ConfigBorel
public import PaperLib.Probability.InteractingParticleSystem.ExclusionProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Càdlàg Time Reversal and Finite-Dimensional Law Uniqueness on Configuration Paths

Develops the càdlàg time-reversal operator on configuration-valued Skorokhod paths
`ProbabilityTheory.SkorokhodIcc T (S → Bool)` together with its Borel measurability,
Lebesgue interval-integral invariance, and finite-dimensional uniqueness theorems for
probability measures on `SkorokhodIcc T (S → Bool)`, under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.SkorokhodIcc.timeRevConfig`: the càdlàg time-reversal operator
  sending $X \in D([0, T], S \to \mathrm{Bool})$ to $t \mapsto \lim_{s \uparrow T - t} X_s$
  for $t < T$ and $X_0$ at $t = T$.

## Main results

- `PaperLib.ProbabilityTheory.SkorokhodIcc.timeRevConfig_end`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.tendsto_nhdsLT_timeRevConfig`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.timeRevConfig_apply_of_tendsto_nhdsLT`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.timeRevConfig_apply_of_eq_leftLimit`: boundary and
  left-limit characterizations of `timeRevConfig`.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.measurable_timeRevConfig`: Borel measurability of
  `timeRevConfig` for any countable site type `S` and horizon `T > 0`.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.integral_timeRevConfig_eq`: time-reversal change of
  variables for interval integrals of continuous observables along `timeRevConfig`.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.measure_ext_config_of_finDim`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.measure_ext_config_of_finDim_integral`: uniqueness of
  Borel probability measures on `SkorokhodIcc T (S → Bool)`.

## References

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 3.
- C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*, Springer, 1999,
  Appendix 1.6.
-/

public section

open Filter Set MeasureTheory TopologicalSpace ProbabilityTheory
open scoped Topology

namespace PaperLib.ProbabilityTheory

namespace SkorokhodIcc

open _root_.ProbabilityTheory.SkorokhodIcc

/-! ### Part 1: Càdlàg Time Reversal on Configuration Paths -/

private def revIcc {T : ℝ} (t : Set.Icc (0 : ℝ) T) : Set.Icc (0 : ℝ) T :=
  ⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩

private lemma revIcc_coe {T : ℝ} (t : Set.Icc (0 : ℝ) T) :
    (revIcc t : ℝ) = T - (t : ℝ) :=
  rfl

private lemma revIcc_revIcc {T : ℝ} (t : Set.Icc (0 : ℝ) T) :
    revIcc (revIcc t) = t := by
  ext
  simp [revIcc]

private lemma exists_pos_eq_of_tendsto_nhdsLT_bool {T : ℝ}
    {f : Set.Icc (0 : ℝ) T → Bool} {u : Set.Icc (0 : ℝ) T} {b : Bool}
    (hf : Tendsto f (𝓝[<] u) (𝓝 b)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set.Icc (0 : ℝ) T, (u : ℝ) - δ < (s : ℝ) → (s : ℝ) < (u : ℝ) → f s = b := by
  have hmem : f ⁻¹' {b} ∈ 𝓝[<] u := hf (isOpen_discrete {b} |>.mem_nhds rfl)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun s h1 h2 ↦ ?_⟩
  have hball : s ∈ Metric.ball u δ := by
    rw [Metric.mem_ball]
    change |(s : ℝ) - (u : ℝ)| < δ
    rw [abs_of_neg (sub_neg.mpr h2)]
    linarith
  exact hsub ⟨hball, h2⟩

private lemma exists_pos_eq_of_isRightContinuous_bool {T : ℝ}
    {f : Set.Icc (0 : ℝ) T → Bool} (hf : IsRightContinuous f) (u : Set.Icc (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set.Icc (0 : ℝ) T, (u : ℝ) ≤ (s : ℝ) → (s : ℝ) < (u : ℝ) + δ → f s = f u := by
  have hmem : f ⁻¹' {f u} ∈ 𝓝[>] u :=
    (hf u) (isOpen_discrete {f u} |>.mem_nhds rfl)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun s h1 h2 ↦ ?_⟩
  rcases eq_or_lt_of_le h1 with heq | hlt
  · exact congrArg f (Subtype.ext heq.symm)
  · have hball : s ∈ Metric.ball u δ := by
      rw [Metric.mem_ball]
      change |(s : ℝ) - (u : ℝ)| < δ
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
    exact hsub ⟨hball, hlt⟩

private noncomputable def timeRevBool {T : ℝ} (hT : 0 < T)
    (f : Set.Icc (0 : ℝ) T → Bool) (hf : IsCadlag f) (t : Set.Icc (0 : ℝ) T) : Bool :=
  @ite Bool ((t : ℝ) < T) (Classical.propDecidable _)
    (Classical.choose (hf.2 (revIcc t))) (f ⟨0, le_rfl, hT.le⟩)

private lemma tendsto_nhdsLT_timeRevBool {T : ℝ} (hT : 0 < T)
    {f : Set.Icc (0 : ℝ) T → Bool} (hf : IsCadlag f)
    {t : Set.Icc (0 : ℝ) T} (ht : (t : ℝ) < T) :
    Tendsto f (𝓝[<] (revIcc t)) (𝓝 (timeRevBool hT f hf t)) := by
  classical
  simp only [timeRevBool, ht, ↓reduceIte]
  exact Classical.choose_spec (hf.2 (revIcc t))

private lemma timeRevBool_eq_of_tendsto_nhdsLT {T : ℝ} (hT : 0 < T)
    {f : Set.Icc (0 : ℝ) T → Bool} (hf : IsCadlag f)
    {t : Set.Icc (0 : ℝ) T} (ht : (t : ℝ) < T) {b : Bool}
    (hb : Tendsto f (𝓝[<] (revIcc t)) (𝓝 b)) :
    timeRevBool hT f hf t = b := by
  have hne : (𝓝[<] (revIcc t)).NeBot :=
    nhdsLT_icc_neBot_of_pos (by simp [revIcc, sub_pos, ht])
  exact tendsto_nhds_unique (tendsto_nhdsLT_timeRevBool hT hf ht) hb

private lemma isCadlag_timeRevBool {T : ℝ} (hT : 0 < T)
    {f : Set.Icc (0 : ℝ) T → Bool} (hf : IsCadlag f) :
    IsCadlag (timeRevBool hT f hf) := by
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · change Tendsto (timeRevBool hT f hf) (𝓝[>] t₀) (𝓝 (timeRevBool hT f hf t₀))
    by_cases ht₀ : (t₀ : ℝ) < T
    · obtain ⟨δ, hδ, hconst⟩ :=
        exists_pos_eq_of_tendsto_nhdsLT_bool (tendsto_nhdsLT_timeRevBool hT hf ht₀)
      let δ' : ℝ := min δ (T - (t₀ : ℝ))
      have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr ht₀)
      have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | (s : ℝ) < (t₀ : ℝ) + δ'} :=
        isOpen_lt continuous_subtype_val continuous_const
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (t₀ : ℝ) < (t₀ : ℝ) +
        δ' by linarith)),
        self_mem_nhdsWithin] with s hs_lt hs_gt
      have hs_lt_T : (s : ℝ) < T := by
        have h1 : δ' ≤ T - (t₀ : ℝ) := min_le_right _ _
        linarith
      have hrev_gt : (revIcc t₀ : ℝ) - δ < (revIcc s : ℝ) := by
        have h1 : δ' ≤ δ := min_le_left _ _
        simp only [revIcc_coe]
        linarith
      have hrev_lt : (revIcc s : ℝ) < (revIcc t₀ : ℝ) := by
        have hgt : (t₀ : ℝ) < (s : ℝ) := hs_gt
        simp only [revIcc_coe]
        linarith
      have hlim_s : Tendsto f (𝓝[<] (revIcc s)) (𝓝 (timeRevBool hT f hf t₀)) := by
        have hU : IsOpen {r : Set.Icc (0 : ℝ) T | (revIcc t₀ : ℝ) - δ < (r : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hrev_gt),
          self_mem_nhdsWithin] with r hr1 hr2
        exact (hconst r hr1 ((show (r : ℝ) < (revIcc s : ℝ) from hr2).trans hrev_lt)).symm
      exact (timeRevBool_eq_of_tendsto_nhdsLT hT hf hs_lt_T hlim_s).symm
    · have hempty : Ioi t₀ = ∅ := by
        ext s
        simp only [mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.mk_le_mk.mpr (s.2.2.trans (not_lt.mp ht₀))
      rw [hempty, nhdsWithin_empty]
      exact tendsto_bot
  · refine ⟨f (revIcc t₀), ?_⟩
    by_cases ht₀ : 0 < (t₀ : ℝ)
    · obtain ⟨δ, hδ, hconst⟩ :=
        exists_pos_eq_of_isRightContinuous_bool hf.isRightContinuous (revIcc t₀)
      have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | (t₀ : ℝ) - δ < (s : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (t₀ : ℝ) -
        δ < (t₀ : ℝ) by linarith)),
        self_mem_nhdsWithin] with s hs_gt hs_lt
      have hs_lt_t₀ : (s : ℝ) < (t₀ : ℝ) := hs_lt
      have hs_lt_T : (s : ℝ) < T := hs_lt_t₀.trans_le t₀.2.2
      have hrev_gt : (revIcc t₀ : ℝ) < (revIcc s : ℝ) := by
        simp only [revIcc_coe]; linarith
      have hrev_lt : (revIcc s : ℝ) < (revIcc t₀ : ℝ) + δ := by
        simp only [revIcc_coe]; linarith
      have hlim_s : Tendsto f (𝓝[<] (revIcc s)) (𝓝 (f (revIcc t₀))) := by
        have hV : IsOpen {r : Set.Icc (0 : ℝ) T | (revIcc t₀ : ℝ) < (r : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hrev_gt),
          self_mem_nhdsWithin] with r hr1 hr2
        have hr_lt : (r : ℝ) < (revIcc s : ℝ) := hr2
        exact (hconst r hr1.le (hr_lt.trans hrev_lt)).symm
      exact (timeRevBool_eq_of_tendsto_nhdsLT hT hf hs_lt_T hlim_s).symm
    · have hempty : Iio t₀ = ∅ := by
        ext s
        simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.mk_le_mk.mpr ((not_lt.mp ht₀).trans s.2.1)
      rw [hempty, nhdsWithin_empty]
      exact tendsto_bot

/-- Càdlàg time-reversal operator on `SkorokhodIcc T (S → Bool)`: for $t \in [0, T)$,
`timeRevConfig hT X t` is the unique left limit $\lim_{s \uparrow T - t} X_s$, and at $t = T$
it equals $X_0$. -/
noncomputable def timeRevConfig {S : Type*} {T : ℝ} (hT : 0 < T)
    (X : SkorokhodIcc T (S → Bool)) : SkorokhodIcc T (S → Bool) :=
  ⟨fun t x ↦ timeRevBool hT (fun s ↦ X s x) (isCadlag_config_iff.mp X.isCadlag x) t,
    isCadlag_config_iff.mpr fun x ↦
      isCadlag_timeRevBool hT (isCadlag_config_iff.mp X.isCadlag x)⟩

/-- At the terminal time $t = T$, the time-reversed path `timeRevConfig hT X` equals $X_0$. -/
@[simp]
theorem timeRevConfig_end {S : Type*} {T : ℝ} (hT : 0 < T)
    (X : SkorokhodIcc T (S → Bool)) :
    timeRevConfig hT X ⟨T, hT.le, le_rfl⟩ = X ⟨0, le_rfl, hT.le⟩ := by
  funext x
  simp [timeRevConfig, timeRevBool]

/-- For every $t \in [0, T)$, `timeRevConfig hT X t` is the left limit of $X$ at $T - t$. -/
theorem tendsto_nhdsLT_timeRevConfig {S : Type*} {T : ℝ} (hT : 0 < T)
    (X : SkorokhodIcc T (S → Bool)) {t : Set.Icc (0 : ℝ) T} (ht : (t : ℝ) < T) :
    Filter.Tendsto (fun s ↦ X s)
      (𝓝[<] (⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ : Set.Icc (0 : ℝ) T))
      (𝓝 (timeRevConfig hT X t)) := by
  refine tendsto_pi_nhds.mpr fun x ↦ ?_
  exact tendsto_nhdsLT_timeRevBool hT (isCadlag_config_iff.mp X.isCadlag x) ht

/-- Characterization of `timeRevConfig hT X t` for $t < T$ as the unique left limit of $X$ at
$T - t$. -/
theorem timeRevConfig_apply_of_tendsto_nhdsLT {S : Type*} {T : ℝ} (hT : 0 < T)
    (X : SkorokhodIcc T (S → Bool)) {t : Set.Icc (0 : ℝ) T} (ht : (t : ℝ) < T)
    {η_minus : S → Bool}
    (hlim : Filter.Tendsto (fun s ↦ X s)
      (𝓝[<] (⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ : Set.Icc (0 : ℝ) T))
      (𝓝 η_minus)) :
    timeRevConfig hT X t = η_minus := by
  have hne :
      (𝓝[<] (⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ :
        Set.Icc (0 : ℝ) T)).NeBot :=
    nhdsLT_icc_neBot_of_pos (sub_pos.mpr ht)
  exact tendsto_nhds_unique (tendsto_nhdsLT_timeRevConfig hT X ht) hlim

/-- At any $t < T$ such that $X$ is left-continuous at $T - t$, `timeRevConfig hT X t` agrees
with $X_{T - t}$. -/
theorem timeRevConfig_apply_of_eq_leftLimit {S : Type*} {T : ℝ} (hT : 0 < T)
    (X : SkorokhodIcc T (S → Bool)) {t : Set.Icc (0 : ℝ) T} (ht : (t : ℝ) < T)
    (hlim : Filter.Tendsto (fun s ↦ X s)
      (𝓝[<] (⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ : Set.Icc (0 : ℝ) T))
      (𝓝 (X ⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩))) :
    timeRevConfig hT X t =
      X ⟨T - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ :=
  timeRevConfig_apply_of_tendsto_nhdsLT hT X ht hlim

/-! ### Part 2: Borel Measurability of Time Reversal -/

private lemma measurable_eval_config {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    (t : Set.Icc (0 : ℝ) T) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t) := by
  have hms :
      (SkorokhodIcc.instMeasurableSpace : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
        SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) :=
    instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT
  rw [measurable_iff_comap_le, hms, cylindricalMeasurableSpace_def]
  exact le_iSup (fun s : Set.Icc (0 : ℝ) T ↦
    MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) t

private lemma measurable_eval_config_site {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    (t : Set.Icc (0 : ℝ) T) (x : S) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t x) :=
  (measurable_pi_apply x).comp (measurable_eval_config hT t)

private noncomputable def approxLeftSeq {T : ℝ} (u : Set.Icc (0 : ℝ) T) (n : ℕ) :
    Set.Icc (0 : ℝ) T :=
  ⟨(u : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 2), by
    have hu : 0 ≤ (u : ℝ) := u.2.1
    positivity, by
    have h1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc (u : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 2)
        = (u : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by ring
      _ ≤ (u : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 u.2.1
      _ = (u : ℝ) := mul_one _
      _ ≤ T := u.2.2⟩

private lemma approxLeftSeq_lt {T : ℝ} {u : Set.Icc (0 : ℝ) T} (hu : 0 < (u : ℝ)) (n : ℕ) :
    approxLeftSeq u n < u := by
  change (u : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 2) < (u : ℝ)
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith

private lemma tendsto_approxLeftSeq {T : ℝ} {u : Set.Icc (0 : ℝ) T} (hu : 0 < (u : ℝ)) :
    Tendsto (approxLeftSeq u) atTop (𝓝[<] u) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ approxLeftSeq_lt hu n⟩
  rw [tendsto_subtype_rng, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((u : ℝ) / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsub :
      (approxLeftSeq u n : ℝ) - (u : ℝ) = -(u : ℝ) / ((n : ℝ) + 2) := by
    simp only [approxLeftSeq]
    field_simp [hpos.ne']
    ring
  rw [hsub, neg_div, abs_neg, abs_of_pos (div_pos hu hpos), div_lt_iff₀ hpos]
  have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hu_lt : (u : ℝ) < ε * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp hN
    linarith
  nlinarith

/-- For any countable site type `S` and horizon `T > 0`, the time-reversal operator
`timeRevConfig hT` is Borel measurable on `SkorokhodIcc T (S → Bool)`. -/
@[fun_prop]
theorem measurable_timeRevConfig {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T) :
    Measurable (timeRevConfig (S := S) hT) := by
  refine measurable_config_of_eval hT fun t x ↦ ?_
  by_cases ht : (t : ℝ) < T
  · let u : Set.Icc (0 : ℝ) T := revIcc t
    have hu : 0 < (u : ℝ) := sub_pos.mpr ht
    have hchar : ∀ (X : SkorokhodIcc T (S → Bool)) (b : Bool),
        timeRevConfig hT X t x = b ↔
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → X (approxLeftSeq u n) x = b := by
      intro X b
      constructor
      · intro hEq
        have hlim : Tendsto (fun n ↦ X (approxLeftSeq u n) x) atTop (𝓝 b) := by
          have h1 : Tendsto (fun s ↦ X s x) (𝓝[<] u) (𝓝 b) := by
            rw [← hEq]
            exact tendsto_nhdsLT_timeRevBool hT (isCadlag_config_iff.mp X.isCadlag x) ht
          exact h1.comp (tendsto_approxLeftSeq hu)
        have hev : ∀ᶠ n in atTop, X (approxLeftSeq u n) x = b :=
          hlim (isOpen_discrete {b} |>.mem_nhds rfl)
        exact Filter.eventually_atTop.mp hev
      · rintro ⟨N, hN⟩
        have h1 : Tendsto (fun s ↦ X s x) (𝓝[<] u) (𝓝 (timeRevConfig hT X t x)) :=
          tendsto_nhdsLT_timeRevBool hT (isCadlag_config_iff.mp X.isCadlag x) ht
        have hev : ∀ᶠ n in atTop, X (approxLeftSeq u n) x = timeRevConfig hT X t x :=
          (h1.comp (tendsto_approxLeftSeq hu))
            (isOpen_discrete {timeRevConfig hT X t x} |>.mem_nhds rfl)
        rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
        exact (hN₀ (max N N₀) (le_max_right N N₀)).symm.trans
          (hN (max N N₀) (le_max_left N N₀))
    intro A _
    have hpre :
        (fun X : SkorokhodIcc T (S → Bool) ↦ timeRevConfig hT X t x) ⁻¹' A =
          ⋃ (b : Bool) (_ : b ∈ A), ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
            (fun X : SkorokhodIcc T (S → Bool) ↦ X (approxLeftSeq u n) x) ⁻¹' {b} := by
      ext X
      simp only [mem_preimage, mem_iUnion, mem_iInter, mem_singleton_iff]
      constructor
      · intro hX
        exact ⟨timeRevConfig hT X t x, hX, (hchar X (timeRevConfig hT X t x)).mp rfl⟩
      · rintro ⟨b, hb, hseq⟩
        rw [(hchar X b).mpr hseq]
        exact hb
    rw [hpre]
    refine MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
        MeasurableSet.iInter fun _ ↦ ?_
    exact measurable_eval_config_site hT (approxLeftSeq u n) x (MeasurableSet.singleton b)
  · have hEq :
        (fun X : SkorokhodIcc T (S → Bool) ↦ timeRevConfig hT X t x) =
          fun X : SkorokhodIcc T (S → Bool) ↦ X ⟨0, le_rfl, hT.le⟩ x := by
      funext X
      have htT : t = ⟨T, hT.le, le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [htT, timeRevConfig_end]
    rw [hEq]
    exact measurable_eval_config_site hT ⟨0, le_rfl, hT.le⟩ x

/-! ### Part 3: Countable Jump Set and Time-Reversal Interval Integral Identity -/

private lemma countable_jump_set_cadlag_real {T : ℝ}
    {g : Set.Icc (0 : ℝ) T → ℝ} (hg : IsCadlag g) :
    {u : ℝ | ∃ hu : u ∈ Ioo 0 T,
      ¬ Tendsto g (𝓝[<] (⟨u, hu.1.le, hu.2.le⟩ : Set.Icc (0 : ℝ) T))
        (𝓝 (g ⟨u, hu.1.le, hu.2.le⟩))}.Countable := by
  classical
  let leftL : Set.Icc (0 : ℝ) T → ℝ := fun p ↦ Classical.choose (hg.2 p)
  have hleftL : ∀ p, Tendsto g (𝓝[<] p) (𝓝 (leftL p)) :=
    fun p ↦ Classical.choose_spec (hg.2 p)
  let J : ℕ → Set ℝ := fun n ↦
    {u : ℝ | ∃ hu : u ∈ Ioo 0 T,
      (1 : ℝ) / ((n : ℝ) + 1) < |g ⟨u, hu.1.le, hu.2.le⟩ - leftL ⟨u, hu.1.le, hu.2.le⟩|}
  have hsub :
      {u : ℝ | ∃ hu : u ∈ Ioo 0 T,
        ¬ Tendsto g (𝓝[<] (⟨u, hu.1.le, hu.2.le⟩ : Set.Icc (0 : ℝ) T))
          (𝓝 (g ⟨u, hu.1.le, hu.2.le⟩))} ⊆ ⋃ n : ℕ, J n := by
    rintro u ⟨hu, hnot⟩
    let p : Set.Icc (0 : ℝ) T := ⟨u, hu.1.le, hu.2.le⟩
    have hne : g p ≠ leftL p := fun heq ↦ hnot (heq ▸ hleftL p)
    have hpos : 0 < |g p - leftL p| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.mpr ⟨n, hu, hn⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hbox : ∀ u : J n, ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < (u : ℝ) ∧ (u : ℝ) < (q.2 : ℝ) ∧
      (∀ r : Set.Icc (0 : ℝ) T, (q.1 : ℝ) < (r : ℝ) → (r : ℝ) < (u : ℝ) →
        |g r - leftL ⟨u.1, u.2.choose.1.le, u.2.choose.2.le⟩| < ε / 4) ∧
      (∀ r : Set.Icc (0 : ℝ) T, (u : ℝ) < (r : ℝ) → (r : ℝ) < (q.2 : ℝ) →
        |g r - g ⟨u.1, u.2.choose.1.le, u.2.choose.2.le⟩| < ε / 4) := by
    rintro ⟨u, hu, _⟩
    let p : Set.Icc (0 : ℝ) T := ⟨u, hu.1.le, hu.2.le⟩
    have hLmem : g ⁻¹' Metric.ball (leftL p) (ε / 4) ∈ 𝓝[<] p :=
      (hleftL p) (Metric.ball_mem_nhds _ (by positivity))
    rcases Metric.mem_nhdsWithin_iff.mp hLmem with ⟨δL, hδL, hLsub⟩
    have hRmem : g ⁻¹' Metric.ball (g p) (ε / 4) ∈ 𝓝[>] p :=
      (hg.1 p) (Metric.ball_mem_nhds _ (by positivity))
    rcases Metric.mem_nhdsWithin_iff.mp hRmem with ⟨δR, hδR, hRsub⟩
    obtain ⟨q₁, hq₁a, hq₁b⟩ :=
      exists_rat_btwn (show max 0 (u - δL) < u from max_lt hu.1 (by linarith))
    obtain ⟨q₂, hq₂a, hq₂b⟩ :=
      exists_rat_btwn (show u < min T (u + δR) from lt_min hu.2 (by linarith))
    refine ⟨(q₁, q₂), hq₁b, hq₂a, fun r hr1 hr2 ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
    · have hball : r ∈ Metric.ball p δL := by
        rw [Metric.mem_ball]
        change |(r : ℝ) - u| < δL
        rw [abs_of_neg (sub_neg.mpr hr2)]
        have : u - δL < (q₁ : ℝ) := (le_max_right 0 (u - δL)).trans_lt hq₁a
        linarith
      simpa [Real.dist_eq] using hLsub ⟨hball, hr2⟩
    · have hball : r ∈ Metric.ball p δR := by
        rw [Metric.mem_ball]
        change |(r : ℝ) - u| < δR
        rw [abs_of_pos (sub_pos.mpr hr1)]
        have : (q₂ : ℝ) < u + δR := hq₂b.trans_le (min_le_right T (u + δR))
        linarith
      simpa [Real.dist_eq] using hRsub ⟨hball, hr1⟩
  choose φ hφ using hbox
  have hinj : Function.Injective φ := by
    intro u v huv
    by_contra hne
    have hne_val : (u : ℝ) ≠ (v : ℝ) := fun h ↦ hne (Subtype.ext h)
    obtain ⟨hq1u, hq2u, hLu, hRu⟩ := hφ u
    obtain ⟨hq1v, hq2v, _, _⟩ := hφ v
    rw [← huv] at hq1v hq2v
    let pu : Set.Icc (0 : ℝ) T := ⟨u.1, u.2.choose.1.le, u.2.choose.2.le⟩
    let pv : Set.Icc (0 : ℝ) T := ⟨v.1, v.2.choose.1.le, v.2.choose.2.le⟩
    have hv_jump : ε < |g pv - leftL pv| := v.2.choose_spec
    have hneBot_v : (𝓝[<] pv).NeBot := nhdsLT_icc_neBot_of_pos v.2.choose.1
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hgv : |g pv - g pu| < ε / 4 := hRu pv hlt hq2v
      have hLv : |leftL pv - g pu| ≤ ε / 4 := by
        have hU : IsOpen {r : Set.Icc (0 : ℝ) T | (u : ℝ) < (r : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        have hV : IsOpen {r : Set.Icc (0 : ℝ) T | (r : ℝ) < ((φ u).2 : ℝ)} :=
          isOpen_lt continuous_subtype_val continuous_const
        have hlim_abs :
            Tendsto (fun r ↦ |g r - g pu|) (𝓝[<] pv) (𝓝 |leftL pv - g pu|) :=
          ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp
            (hleftL pv)
        refine le_of_tendsto hlim_abs ?_
        filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hlt),
          nhdsWithin_le_nhds (hV.mem_nhds hq2v)] with r hr1 hr2
        exact (hRu r hr1 hr2).le
      have htri : |g pv - leftL pv| ≤ |g pv - g pu| + |leftL pv - g pu| := by
        calc |g pv - leftL pv|
            = |(g pv - g pu) - (leftL pv - g pu)| := by ring_nf
          _ ≤ |g pv - g pu| + |leftL pv - g pu| := abs_sub _ _
      linarith
    · have hgv : |g pv - leftL pu| < ε / 4 := hLu pv hq1v hgt
      have hLv : |leftL pv - leftL pu| ≤ ε / 4 := by
        have hU : IsOpen {r : Set.Icc (0 : ℝ) T | ((φ u).1 : ℝ) < (r : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        have hV : IsOpen {r : Set.Icc (0 : ℝ) T | (r : ℝ) < (u : ℝ)} :=
          isOpen_lt continuous_subtype_val continuous_const
        have hlim_abs :
            Tendsto (fun r ↦ |g r - leftL pu|) (𝓝[<] pv) (𝓝 |leftL pv - leftL pu|) :=
          ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp
            (hleftL pv)
        refine le_of_tendsto hlim_abs ?_
        filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hq1v),
          nhdsWithin_le_nhds (hV.mem_nhds hgt)] with r hr1 hr2
        exact (hLu r hr1 hr2).le
      have htri : |g pv - leftL pv| ≤ |g pv - leftL pu| + |leftL pv - leftL pu| := by
        calc |g pv - leftL pv|
            = |(g pv - leftL pu) - (leftL pv - leftL pu)| := by ring_nf
          _ ≤ |g pv - leftL pu| + |leftL pv - leftL pu| := abs_sub _ _
      linarith
  have : Countable (J n) := Function.Injective.countable hinj
  exact Set.to_countable (J n)

/-- Time-reversal change of variables for Lebesgue interval integrals: for any continuous
observable $f : (S \to \mathrm{Bool}) \to \mathbb{R}$, càdlàg path $X$, and $t \in [0, T]$,
$\int_{T - t}^T f(\mathcal{R} X_s)\,ds = \int_0^t f(X_s)\,ds$. -/
theorem integral_timeRevConfig_eq {S : Type*} {T : ℝ} (hT : 0 < T)
    {f : (S → Bool) → ℝ} (hf : Continuous f) (X : SkorokhodIcc T (S → Bool))
    (t : Set.Icc (0 : ℝ) T) :
    ∫ s in (T - (t : ℝ))..T, f (timeRevConfig hT X (clampTimeIcc hT.le s)) =
      ∫ s in (0 : ℝ)..(t : ℝ), f (X (clampTimeIcc hT.le s)) := by
  have hcomp :
      ∫ u in (0 : ℝ)..(t : ℝ),
          f (timeRevConfig hT X (clampTimeIcc hT.le (T - u))) =
        ∫ s in (T - (t : ℝ))..T,
          f (timeRevConfig hT X (clampTimeIcc hT.le s)) := by
    simpa [sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (fun s ↦ f (timeRevConfig hT X (clampTimeIcc hT.le s))) T
        (a := (0 : ℝ)) (b := (t : ℝ)))
  rw [← hcomp]
  let g : Set.Icc (0 : ℝ) T → ℝ := fun p ↦ f (X p)
  have hg : IsCadlag g := X.isCadlag.continuous_comp hf
  let E : Set ℝ :=
    {u : ℝ | ∃ hu : u ∈ Ioo 0 T,
      ¬ Tendsto g (𝓝[<] (⟨u, hu.1.le, hu.2.le⟩ : Set.Icc (0 : ℝ) T))
        (𝓝 (g ⟨u, hu.1.le, hu.2.le⟩))} ∪ {T}
  have hE_count : E.Countable :=
    (countable_jump_set_cadlag_real hg).union (Set.countable_singleton T)
  have hE_zero : volume E = 0 := hE_count.measure_zero volume
  have hae : ∀ᵐ u ∂volume, u ∉ E := by
    rw [ae_iff]
    simpa [not_not] using hE_zero
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with u huE hu_mem
  rw [Set.uIoc_of_le t.2.1] at hu_mem
  have hu_pos : 0 < u := hu_mem.1
  have hu_le_T : u ≤ T := hu_mem.2.trans t.2.2
  have hu_ne_T : u ≠ T := fun h ↦ huE (Or.inr h)
  have hu_lt_T : u < T := lt_of_le_of_ne hu_le_T hu_ne_T
  have hu_ioo : u ∈ Ioo 0 T := ⟨hu_pos, hu_lt_T⟩
  have hcont_left :
      Tendsto g (𝓝[<] (⟨u, hu_pos.le, hu_le_T⟩ : Set.Icc (0 : ℝ) T))
        (𝓝 (g ⟨u, hu_pos.le, hu_le_T⟩)) := by
    by_contra hnot
    exact huE (Or.inl ⟨hu_ioo, hnot⟩)
  let p : Set.Icc (0 : ℝ) T := ⟨u, hu_pos.le, hu_le_T⟩
  have hclamp_u : clampTimeIcc hT.le u = p :=
    clampTimeIcc_of_mem hT.le ⟨hu_pos.le, hu_le_T⟩
  have hclamp_rev : clampTimeIcc hT.le (T - u) = revIcc p :=
    clampTimeIcc_of_mem hT.le ⟨sub_nonneg.mpr hu_le_T, sub_le_self T hu_pos.le⟩
  rw [hclamp_u, hclamp_rev]
  have hrev_lt : (revIcc p : ℝ) < T := by
    simp only [revIcc_coe, p]
    linarith
  have hrev_eq :
      (⟨T - (revIcc p : ℝ), sub_nonneg.mpr (revIcc p).2.2, sub_le_self T (revIcc p).2.1⟩ :
        Set.Icc (0 : ℝ) T) = p := by
    ext
    simp [revIcc]
  have hlim_X : Tendsto (fun s ↦ X s) (𝓝[<] p) (𝓝 (timeRevConfig hT X (revIcc p))) := by
    have h0 := tendsto_nhdsLT_timeRevConfig hT X hrev_lt
    rwa [hrev_eq] at h0
  have hlim_f : Tendsto g (𝓝[<] p) (𝓝 (f (timeRevConfig hT X (revIcc p)))) :=
    (hf.tendsto _).comp hlim_X
  have hneBot : (𝓝[<] p).NeBot := nhdsLT_icc_neBot_of_pos hu_pos
  exact tendsto_nhds_unique hlim_f hcont_left

/-! ### Part 4: Finite-Dimensional Uniqueness of Probability Measures -/

private def configRectCylinders (S : Type*) (T : ℝ) : Set (Set (SkorokhodIcc T (S → Bool))) :=
  {E | ∃ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) T) (_ : StrictMono t)
    (A : Fin k → Set (S → Bool)),
    (∀ j, MeasurableSet (A j)) ∧ E = {X | ∀ j, X (t j) ∈ A j}}

private lemma isPiSystem_configRectCylinders (S : Type*) (T : ℝ) :
    IsPiSystem (configRectCylinders S T) := by
  classical
  rintro E₁ ⟨k₁, t₁, _, A₁, hA₁, rfl⟩ E₂ ⟨k₂, t₂, _, A₂, hA₂, rfl⟩ _
  let F : Finset (Set.Icc (0 : ℝ) T) := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  let u : Fin F.card ≃o F := F.orderIsoOfFin rfl
  let A : Fin F.card → Set (S → Bool) := fun m ↦
    (⋂ (i : Fin k₁) (_ : t₁ i = (u m).1), A₁ i) ∩
      (⋂ (j : Fin k₂) (_ : t₂ j = (u m).1), A₂ j)
  refine ⟨F.card, fun m ↦ (u m).1, fun _ _ h ↦ u.strictMono h, A, fun m ↦ ?_, ?_⟩
  · exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hA₁ i).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ hA₂ j)
  · ext X
    simp only [mem_inter_iff, mem_ofPred_eq, A, mem_iInter]
    constructor
    · rintro ⟨h₁, h₂⟩ m
      exact ⟨fun i hi ↦ hi ▸ h₁ i, fun j hj ↦ hj ▸ h₂ j⟩
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hmem : t₁ i ∈ F :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem t₁ (Finset.mem_univ i))
        let m : Fin F.card := u.symm ⟨t₁ i, hmem⟩
        have hm : t₁ i = (u m).1 :=
          (congrArg Subtype.val (u.apply_symm_apply ⟨t₁ i, hmem⟩)).symm
        have := (h m).1 i hm
        rwa [← hm] at this
      · have hmem : t₂ j ∈ F :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem t₂ (Finset.mem_univ j))
        let m : Fin F.card := u.symm ⟨t₂ j, hmem⟩
        have hm : t₂ j = (u m).1 :=
          (congrArg Subtype.val (u.apply_symm_apply ⟨t₂ j, hmem⟩)).symm
        have := (h m).2 j hm
        rwa [← hm] at this

private lemma generateFrom_configRectCylinders_eq_cylindrical (S : Type*) (T : ℝ) :
    MeasurableSpace.generateFrom (configRectCylinders S T) =
      cylindricalMeasurableSpace T (S → Bool) := by
  let mC : MeasurableSpace (SkorokhodIcc T (S → Bool)) :=
    cylindricalMeasurableSpace T (S → Bool)
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨k, t, _, A, hA, rfl⟩
    have heq : {X : SkorokhodIcc T (S → Bool) | ∀ j : Fin k, X (t j) ∈ A j} =
        ⋂ j : Fin k, (fun X : SkorokhodIcc T (S → Bool) ↦ X (t j)) ⁻¹' (A j) := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hm :
        @Measurable (SkorokhodIcc T (S → Bool)) (S → Bool) mC inferInstance
          (fun X ↦ X (t j)) :=
      Measurable.of_comap_le (le_iSup (fun s : Set.Icc (0 : ℝ) T ↦
        MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) (t j))
    exact hm (hA j)
  · rw [cylindricalMeasurableSpace_def]
    refine iSup_le fun t₀ ↦ ?_
    rintro _ ⟨A₀, hA₀, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨1, fun _ ↦ t₀, fun i j hij ↦ (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim,
        fun _ ↦ A₀, fun _ ↦ hA₀, ?_⟩
    ext X
    simp only [mem_preimage, mem_ofPred_eq, Fin.forall_fin_one]

/-- Finite-dimensional uniqueness of Borel probability measures on `SkorokhodIcc T (S → Bool)`:
for countable `S` and `T > 0`, two probability measures agreeing on all finite-dimensional
rectangular cylinder sets over strictly increasing time grids are equal. -/
theorem measure_ext_config_of_finDim {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    {μ₁ μ₂ : Measure (SkorokhodIcc T (S → Bool))} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h : ∀ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) T), StrictMono t →
      ∀ (A : Fin k → Set (S → Bool)), (∀ j, MeasurableSet (A j)) →
        μ₁ {X | ∀ j, X (t j) ∈ A j} = μ₂ {X | ∀ j, X (t j) ∈ A j}) :
    μ₁ = μ₂ := by
  refine ext_of_generate_finite (configRectCylinders S T)
    ((instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT).trans
      (generateFrom_configRectCylinders_eq_cylindrical S T).symm)
    (isPiSystem_configRectCylinders S T) ?_ (by simp)
  rintro _ ⟨k, t, ht, A, hA, rfl⟩
  exact h k t ht A hA

/-- Finite-dimensional uniqueness of Borel probability measures on `SkorokhodIcc T (S → Bool)`
from equality of bounded measurable product expectations over strictly increasing time grids. -/
theorem measure_ext_config_of_finDim_integral {S : Type*} [Countable S] {T : ℝ} (hT : 0 < T)
    {μ₁ μ₂ : Measure (SkorokhodIcc T (S → Bool))} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h : ∀ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) T), StrictMono t →
      ∀ (g : Fin k → (S → Bool) → ℝ), (∀ j, Measurable (g j)) →
        (∀ j, ∃ M : ℝ, ∀ η, |g j η| ≤ M) →
          ∫ X, (∏ j : Fin k, g j (X (t j))) ∂μ₁ =
            ∫ X, (∏ j : Fin k, g j (X (t j))) ∂μ₂) :
    μ₁ = μ₂ := by
  classical
  refine measure_ext_config_of_finDim hT fun k t ht A hA ↦ ?_
  let g : Fin k → (S → Bool) → ℝ := fun j ↦ (A j).indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ measurable_const.indicator (hA j)
  have hg_bdd : ∀ j, ∃ M : ℝ, ∀ η, |g j η| ≤ M := fun j ↦
    ⟨1, fun η ↦ by
      by_cases hη : η ∈ A j
      · simp [g, hη]
      · simp [g, hη]⟩
  let E : Set (SkorokhodIcc T (S → Bool)) := {X | ∀ j : Fin k, X (t j) ∈ A j}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ j : Fin k, (fun X : SkorokhodIcc T (S → Bool) ↦ X (t j)) ⁻¹' (A j) := by
      ext X
      simp only [E, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurable_eval_config hT (t j) (hA j)
  have hprod :
      (fun X : SkorokhodIcc T (S → Bool) ↦ ∏ j : Fin k, g j (X (t j))) =
        E.indicator (1 : SkorokhodIcc T (S → Bool) → ℝ) := by
    funext X
    by_cases hX : X ∈ E
    · rw [Set.indicator_of_mem hX]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      simp [g, hX j]
    · rw [Set.indicator_of_notMem hX]
      simp only [E, mem_ofPred_eq, not_forall] at hX
      rcases hX with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])
  have hint := h k t ht g hg_meas hg_bdd
  have h1 : ∫ X, (∏ j : Fin k, g j (X (t j))) ∂μ₁ = μ₁.real E := by
    simpa [hprod] using integral_indicator_one (μ := μ₁) hE_meas
  have h2 : ∫ X, (∏ j : Fin k, g j (X (t j))) ∂μ₂ = μ₂.real E := by
    simpa [hprod] using integral_indicator_one (μ := μ₂) hE_meas
  rw [h1, h2] at hint
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ E) (measure_ne_top μ₂ E)).mp hint

/-! ### Part 5: Non-Vacuity Witness -/

-- Non-vacuity witness: on `Bool → Bool` for every $T > 0$, a one-jump step path jumping at
-- $T / 2$ is strictly moved by `timeRevConfig hT`.
example {T : ℝ} (hT : 0 < T) :
    ∃ X : SkorokhodIcc T (Bool → Bool), timeRevConfig hT X ≠ X := by
  classical
  let step : Set.Icc (0 : ℝ) T → Bool := fun t ↦ decide (T / 2 ≤ (t : ℝ))
  have hstep : IsCadlag step := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change Tendsto step (𝓝[>] t) (𝓝 (step t))
      dsimp only [step]
      by_cases ht : T / 2 ≤ (t : ℝ)
      · simp only [ht, decide_true]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hts : T / 2 ≤ (s : ℝ) := ht.trans (show (t : ℝ) < (s : ℝ) from hs).le
        simp [hts]
      · simp only [ht, decide_false]
        have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | (s : ℝ) < T / 2} :=
          isOpen_lt continuous_subtype_val continuous_const
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (not_le.mp ht))] with s hs
        have hns : ¬ T / 2 ≤ (s : ℝ) := not_le.mpr hs
        simp [hns]
    · by_cases ht : T / 2 < (t : ℝ)
      · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | T / 2 < (s : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        refine ⟨true, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
        simp [step, hs.le]
      · refine ⟨false, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ T / 2 ≤ (s : ℝ) :=
          not_le.mpr ((show (s : ℝ) < (t : ℝ) from hs).trans_le (not_lt.mp ht))
        simp [step, hns]
  let X : SkorokhodIcc T (Bool → Bool) :=
    ⟨fun t _ ↦ step t, isCadlag_config_iff.mpr fun _ ↦ hstep⟩
  refine ⟨X, fun hEq ↦ ?_⟩
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hlim :
      Filter.Tendsto (fun s ↦ X s)
        (𝓝[<] (⟨T - (t₀ : ℝ), sub_nonneg.mpr t₀.2.2, sub_le_self T t₀.2.1⟩ :
          Set.Icc (0 : ℝ) T))
        (𝓝 (fun _ : Bool ↦ true)) := by
    have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | T / 2 < (s : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp [t₀]; linarith))] with s hs
    funext _
    simp [X, step, hs.le]
  have hrev0 : timeRevConfig hT X t₀ = fun _ ↦ true :=
    timeRevConfig_apply_of_tendsto_nhdsLT hT X (by simp [t₀, hT]) hlim
  have hval : timeRevConfig hT X t₀ true = X t₀ true :=
    congrFun (DFunLike.congr_fun hEq t₀) true
  rw [hrev0] at hval
  have hX0 : X t₀ true = false := by
    have hlt : ¬ T / 2 ≤ (0 : ℝ) := not_le.mpr (by linarith)
    simp [X, step, t₀, hlt]
  rw [hX0] at hval
  exact Bool.noConfusion hval

end SkorokhodIcc

end PaperLib.ProbabilityTheory
