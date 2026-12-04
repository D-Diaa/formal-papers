module

public import PaperLib.Probability.StochasticProcess.AccessibleStopping
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Single-Jump and Countable Accessible-Jump Explicit Predictable Compensators

Single-jump and countable accessible-jump explicit predictable compensators via `strictlyPriorSigma`
(Dellacherie–Meyer VI-76), pathwise double-series decomposition along pairwise-disjoint predictable
enveloping sequences, `L¹`-summable compensator martingale theorems, monotonicity and jump-support
properties, and a non-disjoint overcounting sharpness counterexample.

## Main declarations

* `MeasureTheory.Filtration.measurableSet_le_strictlyPriorSigma`,
  `MeasureTheory.IsAnnouncedStoppingTime.measurable_strictlyPriorSigma`,
  `MeasureTheory.singleJumpProcess`, `MeasureTheory.singleJumpCompensator`,
  `MeasureTheory.isPredictable_singleJumpProcess`,
  `MeasureTheory.isPredictable_singleJumpCompensator`,
  `MeasureTheory.martingale_singleJumpProcess_sub_compensator`,
  `MeasureTheory.doubleJumpCompensator`, `MeasureTheory.isPredictable_doubleJumpCompensator`,
  `MeasureTheory.eq_double_tsum_of_pairwiseDisjoint_enveloping`,
  `MeasureTheory.martingale_sub_doubleJumpCompensator`,
  `MeasureTheory.ae_monotone_doubleJumpCompensator_of_nonneg`,
  `MeasureTheory.ae_jumpProcess_doubleJumpCompensator_eq_zero_of_forall_ne`,
  `MeasureTheory.exists_doubleJump_overcount_without_disjoint`.
-/

@[expose] public section

noncomputable section

open Filter MeasurableSpace ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### 1. Single-jump and countable accessible-jump predictable compensators -/

section SingleJumpCompensator
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `{ω | ζ ω ≤ t}` is measurable in `𝒜.strictlyPriorSigma ζ` for every random time `ζ`. -/
theorem Filtration.measurableSet_le_strictlyPriorSigma (𝒜 : Filtration ℝ≥0 mΩ)
    (ζ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    MeasurableSet[𝒜.strictlyPriorSigma ζ] {ω | ζ ω ≤ (t : WithTop ℝ≥0)} := by
  have heq : {ω | ζ ω ≤ (t : WithTop ℝ≥0)} = (Set.univ ∩ {ω | (t : WithTop ℝ≥0) < ζ ω})ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_univ, true_and, not_lt]
  rw [heq]; exact (𝒜.measurableSet_inter_lt_strictlyPriorSigma ζ MeasurableSet.univ).compl

/-- **Strictly-prior measurability of announced stopping times**: for any `𝒜`-announced stopping
time `ζ : Ω → WithTop ℝ≥0` and `t : ℝ≥0`, `{ω | ζ ω ≤ t}` is `𝒜.strictlyPriorSigma ζ`-measurable. -/
theorem IsAnnouncedStoppingTime.measurable_strictlyPriorSigma {𝒜 : Filtration ℝ≥0 mΩ}
    {ζ : Ω → WithTop ℝ≥0} (hζ : IsAnnouncedStoppingTime 𝒜 ζ) (t : ℝ≥0) :
    MeasurableSet[𝒜.strictlyPriorSigma ζ] {ω | ζ ω ≤ (t : WithTop ℝ≥0)} := by
  have hζ_st := hζ.isStoppingTime; obtain ⟨σ, hσ_st, _, hσ_lt, hσ_tend⟩ := hζ
  have h0 : MeasurableSet[𝒜.strictlyPriorSigma ζ] {ω | ζ ω = ((0 : ℝ≥0) : WithTop ℝ≥0)} := by
    rw [show {ω | ζ ω = ((0 : ℝ≥0) : WithTop ℝ≥0)} = {ω | ζ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} by
      ext ω; simp only [mem_ofPred_eq, WithTop.coe_zero]
      exact ⟨le_of_eq, fun h ↦ le_antisymm h (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)⟩]
    exact 𝒜.le_strictlyPriorSigma_bot ζ _ (hζ_st 0)
  have hpos : MeasurableSet[𝒜.strictlyPriorSigma ζ] {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω} := by
    rw [show {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω} = {ω | ζ ω = ((0 : ℝ≥0) : WithTop ℝ≥0)}ᶜ by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff]
      exact ⟨ne_of_gt, fun h ↦
        lt_of_le_of_ne (bot_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ζ ω) (Ne.symm h)⟩]
    exact h0.compl
  rw [show {ω | ζ ω ≤ (t : WithTop ℝ≥0)} =
      {ω | ζ ω = ((0 : ℝ≥0) : WithTop ℝ≥0)} ∪ ({ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω} ∩
        ⋂ k : ℕ, ⋃ (d : ℕ) (_ : denseSeq ℝ≥0 d < t),
          ({ω | σ k ω ≤ (denseSeq ℝ≥0 d : WithTop ℝ≥0)} ∩
            {ω | (denseSeq ℝ≥0 d : WithTop ℝ≥0) < ζ ω})) by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
    refine ⟨fun hle ↦ ?_, fun h ↦ h.elim (fun hz ↦ hz.le.trans (WithTop.coe_le_coe.mpr zero_le))
      fun ⟨_, hall⟩ ↦ le_of_tendsto' (hσ_tend ω) fun k ↦
        let ⟨d, hdt, hle_d, _⟩ := hall k; hle_d.trans (WithTop.coe_le_coe.mpr hdt.le)⟩
    by_cases hz : ζ ω = ((0 : ℝ≥0) : WithTop ℝ≥0); · exact Or.inl hz
    have hgt := lt_of_le_of_ne (bot_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ζ ω) (Ne.symm hz)
    refine Or.inr ⟨hgt, fun k ↦ ?_⟩
    have hlt_k := hσ_lt k ω hgt; have hlt_t := hlt_k.trans_le hle
    cases hσk : σ k ω with
    | top => exact False.elim (not_top_lt (hσk ▸ hlt_t))
    | coe a =>
      cases hζω : ζ ω with
      | top => exact False.elim ((WithTop.coe_lt_top t).not_ge (hζω ▸ hle))
      | coe b =>
        obtain ⟨d, hd⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
          (nonempty_Ioo.mpr (WithTop.coe_lt_coe.mp (hσk ▸ hζω ▸ hlt_k)))
        exact ⟨d, hd.2.trans_le (WithTop.coe_le_coe.mp (hζω ▸ hle)),
          WithTop.coe_le_coe.mpr hd.1.le, WithTop.coe_lt_coe.mpr hd.2⟩]
  exact h0.union (hpos.inter (.iInter fun k ↦ .iUnion fun d ↦ .iUnion fun _ ↦
    𝒜.measurableSet_inter_lt_strictlyPriorSigma ζ (hσ_st k (denseSeq ℝ≥0 d))))

/-- Single-jump step process `t ↦ ω ↦ if ζ ω ≤ t then ξ ω else 0`. -/
def singleJumpProcess (ζ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ζ ω ≤ (t : WithTop ℝ≥0) then ξ ω else 0

theorem singleJumpProcess_def (ζ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) :
    singleJumpProcess ζ ξ = fun (t : ℝ≥0) ω ↦ if ζ ω ≤ (t : WithTop ℝ≥0) then ξ ω else 0 := rfl

@[simp, grind =] theorem singleJumpProcess_apply (ζ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : singleJumpProcess ζ ξ t ω = if ζ ω ≤ (t : WithTop ℝ≥0) then ξ ω else 0 := rfl

theorem singleJumpProcess_of_le {ζ : Ω → WithTop ℝ≥0} {ξ : Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h : ζ ω ≤ (t : WithTop ℝ≥0)) : singleJumpProcess ζ ξ t ω = ξ ω := by
  rw [singleJumpProcess_apply, ite_eq_left h]

theorem singleJumpProcess_of_lt {ζ : Ω → WithTop ℝ≥0} {ξ : Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h : (t : WithTop ℝ≥0) < ζ ω) : singleJumpProcess ζ ξ t ω = 0 := by
  rw [singleJumpProcess_apply, ite_eq_right (not_le.mpr h)]

private lemma singleJumpProcess_eq_indicator (ζ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (t : ℝ≥0) :
    singleJumpProcess ζ ξ t = {ω | ζ ω ≤ (t : WithTop ℝ≥0)}.indicator ξ := by
  ext ω; by_cases h : ζ ω ≤ (t : WithTop ℝ≥0)
  · rw [singleJumpProcess_of_le h, Set.indicator_of_mem h]
  · rw [singleJumpProcess_apply, ite_eq_right h, Set.indicator_of_notMem h]

/-- Nonnegative jump size makes `t ↦ singleJumpProcess ζ ξ t ω` monotone. -/
theorem singleJumpProcess_monotone_of_nonneg {ζ : Ω → WithTop ℝ≥0} {ξ : Ω → ℝ} {ω : Ω}
    (hξ : 0 ≤ ξ ω) : Monotone (fun t ↦ singleJumpProcess ζ ξ t ω) := fun _ _ hst ↦ by
  simp only [singleJumpProcess_apply]; split_ifs with hs ht ht
  exacts [le_rfl, False.elim (ht (hs.trans (WithTop.coe_le_coe.mpr hst))), hξ, le_rfl]

/-- Every sample path `t ↦ singleJumpProcess ζ ξ t ω` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_singleJumpProcess (ζ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (ω : Ω) :
    IsCadlag (fun t ↦ singleJumpProcess ζ ξ t ω) := by
  cases hζ : ζ ω with
  | top =>
    rw [show (fun t ↦ singleJumpProcess ζ ξ t ω) = fun _ ↦ 0 from funext fun t ↦
      singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_top t)]
    exact continuous_const.isCadlag
  | coe c =>
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases hct : c ≤ t
      · rw [ContinuousWithinAt, singleJumpProcess_of_le (hζ ▸ WithTop.coe_le_coe.mpr hct)]
        exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : t < s) ↦
          (singleJumpProcess_of_le (hζ ▸ WithTop.coe_le_coe.mpr (hct.trans hs.le))).symm)
      · push Not at hct
        rw [ContinuousWithinAt, singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_coe.mpr hct)]
        exact tendsto_const_nhds.congr' (eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hct))
          fun s (hs : s < c) ↦ (singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_coe.mpr hs)).symm)
    · by_cases hct : c < t
      · exact ⟨ξ ω, tendsto_const_nhds.congr' (eventually_of_mem
          (nhdsWithin_le_nhds (Ioi_mem_nhds hct)) fun s (hs : c < s) ↦
            (singleJumpProcess_of_le (hζ ▸ WithTop.coe_le_coe.mpr hs.le)).symm)⟩
      · push Not at hct
        exact ⟨0, tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
          fun s (hs : s < t) ↦
            (singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_coe.mpr (hs.trans_le hct))).symm)⟩

/-- Jump process of `singleJumpProcess ζ ξ` when `0 < ζ ω`: it jumps by `ξ ω` precisely at `ζ ω`. -/
theorem jumpProcess_singleJumpProcess_eq_ite {ζ : Ω → WithTop ℝ≥0} {ξ : Ω → ℝ} {ω : Ω}
    (hpos : ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω) (t : ℝ≥0) :
    jumpProcess (singleJumpProcess ζ ξ) t ω = if ζ ω = (t : WithTop ℝ≥0) then ξ ω else 0 := by
  by_cases ht : t = 0
  · subst ht; rw [show jumpProcess (singleJumpProcess ζ ξ) (0 : ℝ≥0) ω = 0 from
      jumpProcess_bot (singleJumpProcess ζ ξ) ω, ite_eq_right (ne_of_gt hpos)]
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr ht⟩
    have hlim0 {t₀ : ℝ≥0} [_h : (𝓝[<] t₀).NeBot]
        (hlt : ∀ᶠ s : ℝ≥0 in 𝓝[<] t₀, (s : WithTop ℝ≥0) < ζ ω) :
        Function.leftLim (fun s ↦ singleJumpProcess ζ ξ s ω) t₀ = 0 :=
      leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
        (hlt.mono fun s hs ↦ (singleJumpProcess_of_lt hs).symm))
    cases hζ : ζ ω with
    | top =>
      rw [jumpProcess_apply, leftLimProcess_apply,
        hlim0 (.of_forall fun s ↦ hζ ▸ WithTop.coe_lt_top s),
        singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_top t), sub_self,
        ite_eq_right (WithTop.top_ne_coe (a := t))]
    | coe c =>
      rcases lt_trichotomy c t with hlt | rfl | hgt
      · have hev : (fun s : ℝ≥0 ↦ singleJumpProcess ζ ξ s ω) =ᶠ[𝓝[<] t] fun _ ↦ ξ ω :=
          eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlt)) fun s (hs : c < s) ↦
            singleJumpProcess_of_le (hζ ▸ WithTop.coe_le_coe.mpr hs.le)
        rw [jumpProcess_apply, leftLimProcess_apply,
          leftLim_eq_of_tendsto (tendsto_const_nhds.congr' hev.symm),
          singleJumpProcess_of_le (hζ ▸ WithTop.coe_le_coe.mpr hlt.le), sub_self,
          ite_eq_right (fun heq ↦ hlt.ne (WithTop.coe_eq_coe.mp heq))]
      · rw [jumpProcess_apply, leftLimProcess_apply,
          hlim0 (eventually_of_mem self_mem_nhdsWithin fun s (hs : s < c) ↦
            hζ ▸ WithTop.coe_lt_coe.mpr hs),
          singleJumpProcess_of_le (hζ ▸ le_rfl), sub_zero, ite_eq_left rfl]
      · rw [jumpProcess_apply, leftLimProcess_apply,
          hlim0 (eventually_of_mem self_mem_nhdsWithin fun s (hs : s < t) ↦
            hζ ▸ WithTop.coe_lt_coe.mpr (hs.trans hgt)),
          singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_coe.mpr hgt), sub_self,
          ite_eq_right (fun heq ↦ hgt.ne' (WithTop.coe_eq_coe.mp heq))]

/-- Explicit predictable compensator `1_{⟦ζ, ∞⟦} · R[ξ | 𝒜_{ζ-}]` of a single jump at `ζ`. -/
def singleJumpCompensator (𝒜 : Filtration ℝ≥0 mΩ) (R : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  singleJumpProcess ζ (R[ξ | 𝒜.strictlyPriorSigma ζ]) t ω

theorem singleJumpCompensator_def (𝒜 : Filtration ℝ≥0 mΩ) (R : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (ξ : Ω → ℝ) :
    singleJumpCompensator 𝒜 R ζ ξ = singleJumpProcess ζ (R[ξ | 𝒜.strictlyPriorSigma ζ]) := rfl

@[simp, grind =] theorem singleJumpCompensator_apply (𝒜 : Filtration ℝ≥0 mΩ) (R : Measure Ω)
    (ζ : Ω → WithTop ℝ≥0) (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    singleJumpCompensator 𝒜 R ζ ξ t ω =
      if ζ ω ≤ (t : WithTop ℝ≥0) then R[ξ | 𝒜.strictlyPriorSigma ζ] ω else 0 := rfl

private lemma measurableSet_predictable_stochasticIntervalIci_inter_strictlyPriorSigma
    {𝒜 : Filtration ℝ≥0 mΩ} {ζ : Ω → WithTop ℝ≥0} (hζ : IsPredictableStoppingTime 𝒜 ζ)
    {E : Set Ω} (hE : MeasurableSet[𝒜.strictlyPriorSigma ζ] E) :
    MeasurableSet[𝒜.predictable] (stochasticIntervalIci ζ ∩ (Set.univ ×ˢ E)) := by
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦
        MeasurableSet[𝒜.predictable] (stochasticIntervalIci ζ ∩ (Set.univ ×ˢ A))
      measurableSet_empty := by simp
      measurableSet_compl := fun A hA ↦ by
        rw [show stochasticIntervalIci ζ ∩ (Set.univ ×ˢ Aᶜ) =
            stochasticIntervalIci ζ \ (stochasticIntervalIci ζ ∩ (Set.univ ×ˢ A)) by
          ext ⟨t, ω⟩; simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_compl_iff,
            Set.mem_sdiff]; tauto]
        exact hζ.measurableSet_predictable_stochasticIntervalIci.diff hA
      measurableSet_iUnion := fun f hf ↦ by
        rw [show stochasticIntervalIci ζ ∩ (Set.univ ×ˢ ⋃ n, f n) =
            ⋃ n, stochasticIntervalIci ζ ∩ (Set.univ ×ˢ f n) by
          ext ⟨t, ω⟩; simp [mem_inter_iff, mem_prod, mem_iUnion]]
        exact MeasurableSet.iUnion hf }
  refine (sup_le (fun A hA ↦ ?_) (MeasurableSpace.generateFrom_le ?_) :
    𝒜.strictlyPriorSigma ζ ≤ m') E hE
  · change MeasurableSet[𝒜.predictable] (stochasticIntervalIci ζ ∩ (Set.univ ×ˢ A))
    rw [show (Set.univ : Set ℝ≥0) ×ˢ A = ({(0 : ℝ≥0)} ×ˢ A) ∪ (Ioi (0 : ℝ≥0) ×ˢ A) by
      ext ⟨t, ω⟩; simp only [mem_prod, mem_univ, true_and, mem_union, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h ↦ (eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t)).imp
        (fun ht ↦ ⟨ht.symm, h⟩) (fun ht ↦ ⟨ht, h⟩), fun h ↦ h.elim And.right And.right⟩]
    exact hζ.measurableSet_predictable_stochasticIntervalIci.inter
      ((measurableSet_predictable_singleton_bot_prod hA).union
        (measurableSet_predictable_Ioi_prod hA))
  · rintro _ ⟨s, C, hC, rfl⟩
    have hgt : MeasurableSet[𝒜 s] {ω | (s : WithTop ℝ≥0) < ζ ω} := by
      simpa only [compl_ofPred, not_le] using (hζ.isStoppingTime s).compl
    change MeasurableSet[𝒜.predictable]
      (stochasticIntervalIci ζ ∩ (Set.univ ×ˢ (C ∩ {ω | (s : WithTop ℝ≥0) < ζ ω})))
    rw [show stochasticIntervalIci ζ ∩ (Set.univ ×ˢ (C ∩ {ω | (s : WithTop ℝ≥0) < ζ ω})) =
        stochasticIntervalIci ζ ∩ (Ioi s ×ˢ (C ∩ {ω | (s : WithTop ℝ≥0) < ζ ω})) by
      ext ⟨t, ω⟩; simp only [mem_inter_iff, mem_stochasticIntervalIci, mem_prod, mem_univ,
        true_and, mem_Ioi, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, WithTop.coe_lt_coe.mp (h3.trans_le h1), h2, h3⟩,
        fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact hζ.measurableSet_predictable_stochasticIntervalIci.inter
      (measurableSet_predictable_Ioi_prod (hC.inter hgt))

/-- **Predictability of strictly-prior-weighted step processes**: if `ζ` is an `𝒜`-predictable
stopping time and `ξ` is strongly `𝒜_{ζ-}`-measurable, then `singleJumpProcess ζ ξ` is
`𝒜`-predictable. -/
theorem isPredictable_singleJumpProcess {𝒜 : Filtration ℝ≥0 mΩ} {ζ : Ω → WithTop ℝ≥0}
    {ξ : Ω → ℝ} (hζ : IsPredictableStoppingTime 𝒜 ζ)
    (hξ : StronglyMeasurable[𝒜.strictlyPriorSigma ζ] ξ) :
    𝒜.IsPredictable (singleJumpProcess ζ ξ) := by
  classical
  rw [Filtration.isPredictable_iff]; intro B hB
  rw [show Function.uncurry (singleJumpProcess ζ ξ) ⁻¹' B =
      (stochasticIntervalIci ζ ∩ (Set.univ ×ˢ (ξ ⁻¹' B))) ∪
        (if (0 : ℝ) ∈ B then (stochasticIntervalIci ζ)ᶜ else ∅) by
    ext ⟨t, ω⟩
    by_cases hle : ζ ω ≤ (t : WithTop ℝ≥0) <;> by_cases h0 : (0 : ℝ) ∈ B
    · rw [ite_eq_left h0]
      simp only [mem_preimage, Function.uncurry, singleJumpProcess_of_le hle, mem_union,
        mem_inter_iff, mem_stochasticIntervalIci, mem_prod, mem_univ, true_and, mem_compl_iff]
      exact ⟨fun hBω ↦ Or.inl ⟨hle, hBω⟩, fun h ↦ h.elim And.right fun hc ↦ False.elim (hc hle)⟩
    · rw [ite_eq_right h0, union_empty]
      simp only [mem_preimage, Function.uncurry, singleJumpProcess_of_le hle, mem_inter_iff,
        mem_stochasticIntervalIci, mem_prod, mem_univ, true_and]
      exact ⟨fun hBω ↦ ⟨hle, hBω⟩, And.right⟩
    · rw [ite_eq_left h0]
      simp only [mem_preimage, Function.uncurry, singleJumpProcess_apply, ite_eq_right hle,
        mem_union, mem_inter_iff, mem_stochasticIntervalIci, mem_prod, mem_univ, true_and,
        mem_compl_iff]
      exact ⟨fun _ ↦ Or.inr hle, fun _ ↦ h0⟩
    · rw [ite_eq_right h0, union_empty]
      simp only [mem_preimage, Function.uncurry, singleJumpProcess_apply, ite_eq_right hle,
        mem_inter_iff, mem_stochasticIntervalIci, mem_prod, mem_univ, true_and]
      exact ⟨fun hB0 ↦ False.elim (h0 hB0), fun h ↦ False.elim (hle h.1)⟩]
  refine (measurableSet_predictable_stochasticIntervalIci_inter_strictlyPriorSigma hζ
    (hξ.measurable hB)).union ?_
  by_cases h0 : (0 : ℝ) ∈ B
  · rw [ite_eq_left h0]; exact hζ.measurableSet_predictable_stochasticIntervalIci.compl
  · rw [ite_eq_right h0]; exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝒜.predictable

/-- **Predictability of `singleJumpCompensator`**: for every `𝒜`-predictable stopping time `ζ`,
`singleJumpCompensator 𝒜 R ζ ξ` is `𝒜`-predictable. -/
theorem isPredictable_singleJumpCompensator {𝒜 : Filtration ℝ≥0 mΩ} (R : Measure Ω)
    {ζ : Ω → WithTop ℝ≥0} (ξ : Ω → ℝ) (hζ : IsPredictableStoppingTime 𝒜 ζ) :
    𝒜.IsPredictable (singleJumpCompensator 𝒜 R ζ ξ) :=
  isPredictable_singleJumpProcess hζ stronglyMeasurable_condExp

/-- **Single-jump explicit compensator martingale theorem (Dellacherie–Meyer VI-76)**:
for an `𝒜`-announced stopping time `ζ` and `ξ ∈ L¹(R)` with strongly `𝒜`-adapted
`singleJumpProcess ζ ξ`, `singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ` is an
`(𝒜, R)`-martingale. -/
theorem martingale_singleJumpProcess_sub_compensator {𝒜 : Filtration ℝ≥0 mΩ} {R : Measure Ω}
    [IsProbabilityMeasure R] {ζ : Ω → WithTop ℝ≥0} {ξ : Ω → ℝ}
    (hζ : IsAnnouncedStoppingTime 𝒜 ζ) (hξ_adp : StronglyAdapted 𝒜 (singleJumpProcess ζ ξ))
    (hξ_int : Integrable ξ R) :
    Martingale (singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) 𝒜 R := by
  have hζ_st := hζ.isStoppingTime
  have hle_mΩ : 𝒜.strictlyPriorSigma ζ ≤ mΩ := 𝒜.strictlyPriorSigma_le hζ_st
  have hcomp_pred := isPredictable_singleJumpCompensator R ξ hζ.isPredictableStoppingTime
  have hadp : StronglyAdapted 𝒜 (singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) :=
    fun t ↦ (hξ_adp t).sub (((hcomp_pred.comp (show Measurable[𝒜 t, 𝒜.predictable] (Prod.mk t) by
      intro s hs; exact measurableSet_slice_of_predictable hs t))).stronglyMeasurable)
  have hint (t : ℝ≥0) :
      Integrable ((singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) t) R := by
    have h1 : Integrable (singleJumpProcess ζ ξ t) R := by
      rw [singleJumpProcess_eq_indicator]; exact hξ_int.indicator (𝒜.le t _ (hζ_st t))
    have h2 : Integrable (singleJumpCompensator 𝒜 R ζ ξ t) R := by
      rw [singleJumpCompensator_def, singleJumpProcess_eq_indicator]
      exact integrable_condExp.indicator (𝒜.le t _ (hζ_st t))
    exact h1.sub h2
  rw [hadp.martingale_iff_setIntegral_eq hint]; intro u t hut E hE
  suffices hzero : ∫ ω in E,
      ((singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) t ω -
        (singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) u ω) ∂R = 0 by
    have hsub := integral_sub (hint t).integrableOn (hint u).integrableOn (μ := R.restrict E)
    change ∫ ω in E, ((singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) t ω -
        (singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) u ω) ∂R = _ - _ at hsub
    linarith
  let A : Set Ω := (E ∩ {ω | (u : WithTop ℝ≥0) < ζ ω}) ∩ {ω | ζ ω ≤ (t : WithTop ℝ≥0)}
  have hA_prior : MeasurableSet[𝒜.strictlyPriorSigma ζ] A :=
    (𝒜.measurableSet_inter_lt_strictlyPriorSigma ζ hE).inter (hζ.measurable_strictlyPriorSigma t)
  have hpt : E.indicator (fun ω ↦
      (singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) t ω -
        (singleJumpProcess ζ ξ - singleJumpCompensator 𝒜 R ζ ξ) u ω) =
      A.indicator (fun ω ↦ ξ ω - R[ξ | 𝒜.strictlyPriorSigma ζ] ω) := by
    ext ω; by_cases hωE : ω ∈ E
    · rw [Set.indicator_of_mem hωE]
      simp only [Pi.sub_apply, singleJumpProcess_apply, singleJumpCompensator_apply]
      by_cases hu : ζ ω ≤ (u : WithTop ℝ≥0)
      · have ht : ζ ω ≤ (t : WithTop ℝ≥0) := hu.trans (WithTop.coe_le_coe.mpr hut)
        rw [Set.indicator_of_notMem (fun h : ω ∈ A ↦ (not_le.mpr h.1.2) hu), ite_eq_left ht,
          ite_eq_left ht, ite_eq_left hu, ite_eq_left hu, sub_self]
      · by_cases ht : ζ ω ≤ (t : WithTop ℝ≥0)
        · have hmemA : ω ∈ A := ⟨⟨hωE, lt_of_not_ge hu⟩, ht⟩
          rw [Set.indicator_of_mem hmemA, ite_eq_left ht, ite_eq_left ht,
            ite_eq_right hu, ite_eq_right hu, sub_self, sub_zero]
        · rw [Set.indicator_of_notMem (fun h : ω ∈ A ↦ ht h.2), ite_eq_right ht, ite_eq_right ht,
            ite_eq_right hu, ite_eq_right hu, sub_self]
    · rw [Set.indicator_of_notMem hωE, Set.indicator_of_notMem (fun h : ω ∈ A ↦ hωE h.1.1)]
  rw [← integral_indicator (𝒜.le u E hE), hpt, integral_indicator (hle_mΩ A hA_prior),
    integral_sub hξ_int.integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp hle_mΩ hξ_int hA_prior, sub_self]

/-- Double-indexed accessible-jump predictable compensator across an enveloping array `ζEnv`. -/
def doubleJumpCompensator (𝒜 : Filtration ℝ≥0 mΩ) (R : Measure Ω)
    (ζ : ℕ → Ω → WithTop ℝ≥0) (ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0)
    (ΔZ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n : ℕ, ∑' m : ℕ, singleJumpCompensator 𝒜 R (ζEnv n m)
    (fun ω' ↦ if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)
    t ω

theorem doubleJumpCompensator_def (𝒜 : Filtration ℝ≥0 mΩ) (R : Measure Ω)
    (ζ : ℕ → Ω → WithTop ℝ≥0) (ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0) (ΔZ : ℝ≥0 → Ω → ℝ) :
    doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ = fun t ω ↦
      ∑' n : ℕ, ∑' m : ℕ, singleJumpCompensator 𝒜 R (ζEnv n m)
        (fun ω' ↦
          if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)
        t ω := rfl

@[simp, grind =] theorem doubleJumpCompensator_apply (𝒜 : Filtration ℝ≥0 mΩ) (R : Measure Ω)
    (ζ : ℕ → Ω → WithTop ℝ≥0) (ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0) (ΔZ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ t ω =
      ∑' n : ℕ, ∑' m : ℕ, singleJumpCompensator 𝒜 R (ζEnv n m)
        (fun ω' ↦
          if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)
        t ω := rfl

/-- **Predictability of `doubleJumpCompensator`**: if every `ζEnv n m` is `𝒜`-predictable, then
`doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ` is `𝒜`-predictable. -/
theorem isPredictable_doubleJumpCompensator {𝒜 : Filtration ℝ≥0 mΩ} (R : Measure Ω)
    {ζ : ℕ → Ω → WithTop ℝ≥0} {ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0} {ΔZ : ℝ≥0 → Ω → ℝ}
    (hEnv : ∀ n m, IsPredictableStoppingTime 𝒜 (ζEnv n m)) :
    𝒜.IsPredictable (doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) := by
  rw [Filtration.isPredictable_iff]
  exact @Measurable.tsum (ℝ≥0 × Ω) ℝ ℕ 𝒜.predictable _ _ _ _ _ _ _ _ _ _ _ _ fun n ↦
    @Measurable.tsum (ℝ≥0 × Ω) ℝ ℕ 𝒜.predictable _ _ _ _ _ _ _ _ _ _ _ _ fun m ↦
      isPredictable_singleJumpCompensator R _ (hEnv n m)

/-- **Exact pathwise double-series identity**: if `Z t ω = ∑' s, if s ≤ t then ΔZ s ω else 0`,
`{s | ΔZ s ω ≠ 0}` is enumerated without repetition by `ζ n ω`, and `ζEnv n m` has pairwise
disjoint finite graphs covering `{ζ n < ⊤}`, then `Z t ω` equals the double sum of
`singleJumpProcess` along `ζEnv n m`. -/
theorem eq_double_tsum_of_pairwiseDisjoint_enveloping {Z ΔZ : ℝ≥0 → Ω → ℝ}
    {ζ : ℕ → Ω → WithTop ℝ≥0} {ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hZ : Z t ω = ∑' s : ℝ≥0, if s ≤ t then ΔZ s ω else 0)
    (hsum : Summable fun s : ℝ≥0 ↦ if s ≤ t then ΔZ s ω else 0)
    (hcov : ∀ s : ℝ≥0, ΔZ s ω ≠ 0 → ∃ n, ζ n ω = (s : WithTop ℝ≥0))
    (hdisj_ζ : ∀ n₁ n₂, n₁ ≠ n₂ → ζ n₁ ω = ζ n₂ ω → ζ n₁ ω = ⊤)
    (hdisj_env : ∀ n m₁ m₂, m₁ ≠ m₂ → ζEnv n m₁ ω = ζEnv n m₂ ω → ζEnv n m₁ ω = ⊤)
    (henv : ∀ n, ζ n ω < ⊤ → ∃ m, ζ n ω = ζEnv n m ω) :
    Z t ω = ∑' n : ℕ, ∑' m : ℕ, singleJumpProcess (ζEnv n m)
      (fun ω' ↦ if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)
      t ω := by
  let g : ℕ × ℕ → ℝ := fun p ↦ singleJumpProcess (ζEnv p.1 p.2)
    (fun ω' ↦ if ζ p.1 ω' = ζEnv p.1 p.2 ω' ∧ ζEnv p.1 p.2 ω' < ⊤ then
      ΔZ (ζEnv p.1 p.2 ω').untopA ω' else 0) t ω
  let f : ℝ≥0 → ℝ := fun s ↦ if s ≤ t then ΔZ s ω else 0
  have hg_nz (p : ℕ × ℕ) (hp : g p ≠ 0) :
      ζ p.1 ω = ζEnv p.1 p.2 ω ∧ ζEnv p.1 p.2 ω ≤ (t : WithTop ℝ≥0) ∧
        ζEnv p.1 p.2 ω < ⊤ ∧ g p = f (ζEnv p.1 p.2 ω).untopA := by
    by_cases hle : ζEnv p.1 p.2 ω ≤ (t : WithTop ℝ≥0)
    · by_cases hcond : ζ p.1 ω = ζEnv p.1 p.2 ω ∧ ζEnv p.1 p.2 ω < ⊤
      · have hcoe : ((ζEnv p.1 p.2 ω).untopA : WithTop ℝ≥0) = ζEnv p.1 p.2 ω := by
          rw [WithTop.untopA_eq_untop hcond.2.ne, WithTop.coe_untop]
        exact ⟨hcond.1, hle, hcond.2, by
          simp only [g, f, singleJumpProcess_apply, ite_eq_left hle, ite_eq_left hcond,
            ite_eq_left (WithTop.coe_le_coe.mp (hcoe.trans_le hle))]⟩
      · exact False.elim (hp (by
          simp only [g, singleJumpProcess_apply, ite_eq_left hle, ite_eq_right hcond]))
    · exact False.elim (hp (by simp only [g, singleJumpProcess_apply, ite_eq_right hle]))
  let idx : Function.support g → ℝ≥0 := fun p ↦ (ζEnv p.1.1 p.1.2 ω).untopA
  have hidx_inj : Function.Injective idx := by
    rintro ⟨⟨n₁, m₁⟩, hp₁⟩ ⟨⟨n₂, m₂⟩, hp₂⟩ heq
    have h1 := hg_nz (n₁, m₁) hp₁; have h2 := hg_nz (n₂, m₂) hp₂
    have hcoe₁ : ((ζEnv n₁ m₁ ω).untopA : WithTop ℝ≥0) = ζEnv n₁ m₁ ω := by
      rw [WithTop.untopA_eq_untop h1.2.2.1.ne, WithTop.coe_untop]
    have hcoe₂ : ((ζEnv n₂ m₂ ω).untopA : WithTop ℝ≥0) = ζEnv n₂ m₂ ω := by
      rw [WithTop.untopA_eq_untop h2.2.2.1.ne, WithTop.coe_untop]
    have henv_eq := hcoe₁.symm.trans ((congrArg _ heq).trans hcoe₂)
    have hn : n₁ = n₂ := by
      by_contra hne
      exact h1.2.2.1.ne (h1.1.symm.trans (hdisj_ζ n₁ n₂ hne (h1.1.trans (henv_eq.trans h2.1.symm))))
    subst hn
    have hm : m₁ = m₂ := by by_contra hne; exact h1.2.2.1.ne (hdisj_env n₁ m₁ m₂ hne henv_eq)
    subst hm; rfl
  have hsupp_f : Function.support f ⊆ Set.range idx := fun s hs ↦ by
    have hst : s ≤ t := by by_contra h; exact hs (by simp [f, h])
    have hΔ : ΔZ s ω ≠ 0 := by intro h; exact hs (by simp [f, hst, h])
    obtain ⟨n, hn⟩ := hcov s hΔ; obtain ⟨m, hm⟩ := henv n (hn ▸ WithTop.coe_lt_top s)
    have hnm : ζEnv n m ω = (s : WithTop ℝ≥0) := hm.symm.trans hn
    have hgp : g (n, m) = ΔZ s ω := by
      change singleJumpProcess (ζEnv n m) _ t ω = ΔZ s ω
      rw [singleJumpProcess_of_le (hnm ▸ WithTop.coe_le_coe.mpr hst)]; dsimp only
      rw [ite_eq_left ⟨hm, hnm ▸ WithTop.coe_lt_top s⟩, hnm, WithTop.untopA, WithTop.untopD_coe]
    exact ⟨⟨(n, m), by rw [Function.mem_support, hgp]; exact hΔ⟩,
      by simp only [idx, hnm, WithTop.untopA, WithTop.untopD_coe]⟩
  have hfg : ∀ p : Function.support g, f (idx p) = g p.1 := fun p ↦ (hg_nz p.1 p.2).2.2.2.symm
  have hsum_g :=
    ((hasSum_iff_hasSum_of_ne_zero_bij idx hidx_inj hsupp_f hfg).mp hsum.hasSum).summable
  rw [hZ, ← hsum_g.tsum_prod]; exact tsum_eq_tsum_of_ne_zero_bij idx hidx_inj hsupp_f hfg

/-- **Countable accessible-jump compensator martingale theorem**: under `L¹`-summability of the
enveloped jump variables along announced stopping times `ζEnv n m`,
`Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ` is an `(𝒜, R)`-martingale. -/
theorem martingale_sub_doubleJumpCompensator {𝒜 : Filtration ℝ≥0 mΩ} {R : Measure Ω}
    [IsProbabilityMeasure R] {Z ΔZ : ℝ≥0 → Ω → ℝ}
    {ζ : ℕ → Ω → WithTop ℝ≥0} {ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0}
    (hEnv : ∀ n m, IsAnnouncedStoppingTime 𝒜 (ζEnv n m)) (hZ_adp : StronglyAdapted 𝒜 Z)
    (hξ_adp : ∀ n m, StronglyAdapted 𝒜 (singleJumpProcess (ζEnv n m)
      (fun ω' ↦ if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)))
    (hξ_int : ∀ n m, Integrable
      (fun ω' ↦ if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)
      R)
    (hsum_L1 : Summable fun p : ℕ × ℕ ↦
      ∫ ω, ‖if ζ p.1 ω = ζEnv p.1 p.2 ω ∧ ζEnv p.1 p.2 ω < ⊤ then
        ΔZ (ζEnv p.1 p.2 ω).untopA ω else 0‖ ∂R)
    (hZ_eq : ∀ t ω, Z t ω = ∑' n : ℕ, ∑' m : ℕ, singleJumpProcess (ζEnv n m)
      (fun ω' ↦ if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0)
      t ω)
    (hsum_Z_pw : ∀ t ω, Summable fun p : ℕ × ℕ ↦ singleJumpProcess (ζEnv p.1 p.2)
      (fun ω' ↦ if ζ p.1 ω' = ζEnv p.1 p.2 ω' ∧ ζEnv p.1 p.2 ω' < ⊤ then
        ΔZ (ζEnv p.1 p.2 ω').untopA ω' else 0) t ω)
    (hsum_A_pw : ∀ t ω, Summable fun p : ℕ × ℕ ↦ singleJumpCompensator 𝒜 R (ζEnv p.1 p.2)
      (fun ω' ↦ if ζ p.1 ω' = ζEnv p.1 p.2 ω' ∧ ζEnv p.1 p.2 ω' < ⊤ then
        ΔZ (ζEnv p.1 p.2 ω').untopA ω' else 0) t ω) :
    Martingale (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) 𝒜 R := by
  let ξ : ℕ → ℕ → Ω → ℝ := fun n m ω' ↦
    if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0
  let M : ℕ × ℕ → ℝ≥0 → Ω → ℝ := fun p ↦
    singleJumpProcess (ζEnv p.1 p.2) (ξ p.1 p.2) -
      singleJumpCompensator 𝒜 R (ζEnv p.1 p.2) (ξ p.1 p.2)
  have hM_mg (p : ℕ × ℕ) : Martingale (M p) 𝒜 R :=
    martingale_singleJumpProcess_sub_compensator (hEnv p.1 p.2) (hξ_adp p.1 p.2) (hξ_int p.1 p.2)
  have hA_pred := isPredictable_doubleJumpCompensator (ΔZ := ΔZ) (ζ := ζ) R
    (fun n m ↦ (hEnv n m).isPredictableStoppingTime)
  have hadp : StronglyAdapted 𝒜 (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) := fun t ↦
    (hZ_adp t).sub (((hA_pred.comp (show Measurable[𝒜 t, 𝒜.predictable] (Prod.mk t) by
      intro s hs; exact measurableSet_slice_of_predictable hs t))).stronglyMeasurable)
  have hM_eq (t : ℝ≥0) (ω : Ω) :
      (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) t ω = ∑' p : ℕ × ℕ, M p t ω := by
    change Z t ω - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ t ω = _
    rw [hZ_eq t ω, doubleJumpCompensator_apply, ← (hsum_Z_pw t ω).tsum_prod,
      ← (hsum_A_pw t ω).tsum_prod, ← (hsum_Z_pw t ω).tsum_sub (hsum_A_pw t ω)]; rfl
  have hM_sum_int (t : ℝ≥0) : Summable fun p : ℕ × ℕ ↦ ∫ ω, ‖M p t ω‖ ∂R := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) (hsum_L1.mul_left 2)
    have h1 : ∫ ω, ‖singleJumpProcess (ζEnv p.1 p.2) (ξ p.1 p.2) t ω‖ ∂R ≤ ∫ ω, ‖ξ p.1 p.2 ω‖ ∂R :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hξ_int p.1 p.2).norm
        (.of_forall fun _ ↦ by simp only [singleJumpProcess_apply]; split_ifs <;> simp)
    have h2 : ∫ ω, ‖singleJumpCompensator 𝒜 R (ζEnv p.1 p.2) (ξ p.1 p.2) t ω‖ ∂R ≤
        ∫ ω, ‖ξ p.1 p.2 ω‖ ∂R :=
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) integrable_condExp.norm
        (.of_forall fun _ ↦ by simp only [singleJumpCompensator_apply]; split_ifs <;> simp)).trans
        (integral_norm_condExp_le (m := 𝒜.strictlyPriorSigma (ζEnv p.1 p.2)) (ξ p.1 p.2))
    have hp_int : Integrable (singleJumpProcess (ζEnv p.1 p.2) (ξ p.1 p.2) t) R := by
      rw [singleJumpProcess_eq_indicator]
      exact (hξ_int p.1 p.2).indicator (𝒜.le t _ ((hEnv p.1 p.2).isStoppingTime t))
    have hc_int : Integrable (singleJumpCompensator 𝒜 R (ζEnv p.1 p.2) (ξ p.1 p.2) t) R := by
      rw [singleJumpCompensator_def, singleJumpProcess_eq_indicator]
      exact integrable_condExp.indicator (𝒜.le t _ ((hEnv p.1 p.2).isStoppingTime t))
    calc ∫ ω, ‖M p t ω‖ ∂R
      _ ≤ ∫ ω, (‖singleJumpProcess (ζEnv p.1 p.2) (ξ p.1 p.2) t ω‖ +
            ‖singleJumpCompensator 𝒜 R (ζEnv p.1 p.2) (ξ p.1 p.2) t ω‖) ∂R :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hp_int.norm.add hc_int.norm) (.of_forall fun ω ↦ norm_sub_le _ _)
      _ = ∫ ω, ‖singleJumpProcess (ζEnv p.1 p.2) (ξ p.1 p.2) t ω‖ ∂R +
            ∫ ω, ‖singleJumpCompensator 𝒜 R (ζEnv p.1 p.2) (ξ p.1 p.2) t ω‖ ∂R :=
          integral_add hp_int.norm hc_int.norm
      _ ≤ 2 * ∫ ω, ‖ξ p.1 p.2 ω‖ ∂R := by linarith
  have hint (t : ℝ≥0) : Integrable ((Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) t) R := by
    rw [show (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) t = fun ω ↦ ∑' p : ℕ × ℕ, M p t ω from
      funext (hM_eq t)]
    refine ⟨AEStronglyMeasurable.tsum fun p ↦ ((hM_mg p).integrable t).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt ((lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
      (lintegral_tsum fun p ↦ ((hM_mg p).integrable t).aestronglyMeasurable.eNorm))
      (by rw [show (fun p ↦ ∫⁻ ω, ‖M p t ω‖ₑ ∂R) =
            fun p ↦ ENNReal.ofReal (∫ ω, ‖M p t ω‖ ∂R) from
          funext fun p ↦ (ofReal_integral_norm_eq_lintegral_eNorm ((hM_mg p).integrable t)).symm]
          exact (hM_sum_int t).tsum_ofReal_lt_top)
  rw [hadp.martingale_iff_setIntegral_eq hint]; intro u t hut E hE
  have hcongr (r : ℝ≥0) : ∫ ω in E, (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) r ω ∂R =
      ∑' p : ℕ × ℕ, ∫ ω in E, M p r ω ∂R := by
    rw [show (fun ω ↦ (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) r ω) =
        fun ω ↦ ∑' p : ℕ × ℕ, M p r ω from funext (hM_eq r),
      ← integral_tsum_of_summable_integral_norm (fun p ↦ ((hM_mg p).integrable r).integrableOn)
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun p ↦ setIntegral_le_integral ((hM_mg p).integrable r).norm
            (.of_forall fun _ ↦ norm_nonneg _)) (hM_sum_int r))]
  rw [hcongr u, hcongr t]; exact tsum_congr fun p ↦ (hM_mg p).setIntegral_eq hut hE

/-- When `ΔZ ≥ 0` a.e., `doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ` is `R`-a.s. nondecreasing in `t`. -/
theorem ae_monotone_doubleJumpCompensator_of_nonneg {𝒜 : Filtration ℝ≥0 mΩ} {R : Measure Ω}
    {ζ : ℕ → Ω → WithTop ℝ≥0} {ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0}
    {ΔZ : ℝ≥0 → Ω → ℝ} (hΔZ_nn : ∀ᵐ ω ∂R, ∀ s : ℝ≥0, 0 ≤ ΔZ s ω)
    (hsum_A_pw : ∀ t ω, Summable fun p : ℕ × ℕ ↦ singleJumpCompensator 𝒜 R (ζEnv p.1 p.2)
      (fun ω' ↦ if ζ p.1 ω' = ζEnv p.1 p.2 ω' ∧ ζEnv p.1 p.2 ω' < ⊤ then
        ΔZ (ζEnv p.1 p.2 ω').untopA ω' else 0) t ω) :
    ∀ᵐ ω ∂R, Monotone (fun t ↦ doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ t ω) := by
  let ξ : ℕ → ℕ → Ω → ℝ := fun n m ω' ↦
    if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0
  have hce_nn (p : ℕ × ℕ) : ∀ᵐ ω ∂R, 0 ≤ R[ξ p.1 p.2 | 𝒜.strictlyPriorSigma (ζEnv p.1 p.2)] ω :=
    condExp_nonneg (hΔZ_nn.mono fun ω hω ↦ by dsimp only [ξ]; split_ifs; exacts [hω _, le_rfl])
  filter_upwards [ae_all_iff.mpr hce_nn] with ω hω s t hst
  dsimp only; rw [doubleJumpCompensator_apply, doubleJumpCompensator_apply,
    ← (hsum_A_pw s ω).tsum_prod, ← (hsum_A_pw t ω).tsum_prod]
  exact (hsum_A_pw s ω).tsum_le_tsum
    (fun p ↦ singleJumpProcess_monotone_of_nonneg (hω p) hst) (hsum_A_pw t ω)

/-- When `ΔZ ≥ 0` a.e., the jumps of `doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ` on `(0, ∞)` are `R`-a.s.
supported on `{s | ∃ n m, ζEnv n m ω = s}`. -/
theorem ae_jumpProcess_doubleJumpCompensator_eq_zero_of_forall_ne
    {𝒜 : Filtration ℝ≥0 mΩ} {R : Measure Ω}
    {ζ : ℕ → Ω → WithTop ℝ≥0} {ζEnv : ℕ → ℕ → Ω → WithTop ℝ≥0} {ΔZ : ℝ≥0 → Ω → ℝ}
    (hΔZ_nn : ∀ᵐ ω ∂R, ∀ s : ℝ≥0, 0 ≤ ΔZ s ω)
    (hsum_A_pw : ∀ t ω, Summable fun p : ℕ × ℕ ↦ singleJumpCompensator 𝒜 R (ζEnv p.1 p.2)
      (fun ω' ↦ if ζ p.1 ω' = ζEnv p.1 p.2 ω' ∧ ζEnv p.1 p.2 ω' < ⊤ then
        ΔZ (ζEnv p.1 p.2 ω').untopA ω' else 0) t ω) :
    ∀ᵐ ω ∂R, ∀ s : ℝ≥0, 0 < s → (∀ n m, ζEnv n m ω ≠ (s : WithTop ℝ≥0)) →
      jumpProcess (doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) s ω = 0 := by
  let ξ : ℕ → ℕ → Ω → ℝ := fun n m ω' ↦
    if ζ n ω' = ζEnv n m ω' ∧ ζEnv n m ω' < ⊤ then ΔZ (ζEnv n m ω').untopA ω' else 0
  let F : ℕ × ℕ → ℝ≥0 → Ω → ℝ := fun p ↦ singleJumpCompensator 𝒜 R (ζEnv p.1 p.2) (ξ p.1 p.2)
  have hce_nn (p : ℕ × ℕ) : ∀ᵐ ω ∂R, 0 ≤ R[ξ p.1 p.2 | 𝒜.strictlyPriorSigma (ζEnv p.1 p.2)] ω :=
    condExp_nonneg (hΔZ_nn.mono fun ω hω ↦ by dsimp only [ξ]; split_ifs; exacts [hω _, le_rfl])
  filter_upwards [ae_all_iff.mpr hce_nn,
      ae_monotone_doubleJumpCompensator_of_nonneg hΔZ_nn hsum_A_pw] with ω hω hmono s hs hne
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hcont_p (p : ℕ × ℕ) : ContinuousAt (fun r ↦ F p r ω) s := by
    cases hζ : ζEnv p.1 p.2 ω with
    | top =>
      rw [show (fun r ↦ F p r ω) = fun _ ↦ 0 from funext fun r ↦
        singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_top r)]
      exact continuousAt_const
    | coe c =>
      rcases lt_trichotomy c s with hlt | rfl | hgt
      · refine (continuousAt_const :
            ContinuousAt (fun _ : ℝ≥0 ↦ R[ξ p.1 p.2 | 𝒜.strictlyPriorSigma (ζEnv p.1 p.2)] ω)
              s).congr (eventually_of_mem (Ioi_mem_nhds hlt) fun r (hr : c < r) ↦ ?_)
        exact (singleJumpProcess_of_le (hζ ▸ WithTop.coe_le_coe.mpr hr.le)).symm
      · exact False.elim (hne p.1 p.2 hζ)
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 ↦ (0 : ℝ)) s).congr
          (eventually_of_mem (Iio_mem_nhds hgt) fun r (hr : r < c) ↦ ?_)
        exact (singleJumpProcess_of_lt (hζ ▸ WithTop.coe_lt_coe.mpr hr)).symm
  have htend_nhds : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 s) := by
    simpa only [tsub_zero] using (tendsto_const_nhds (x := s)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have htend_seq : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ≥0) + 1)) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_nhds
      (.of_forall fun k ↦ tsub_lt_self hs (by positivity))
  have hlim_seq : Tendsto (fun k : ℕ ↦ doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ
      (s - 1 / ((k : ℝ≥0) + 1)) ω) atTop (𝓝 (doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ s ω)) := by
    have heq_sum (r : ℝ≥0) : doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ r ω = ∑' p, F p r ω := by
      rw [doubleJumpCompensator_apply, ← (hsum_A_pw r ω).tsum_prod]
    simp_rw [heq_sum]
    exact tendsto_tsum_of_dominated_convergence (hsum_A_pw s ω).norm
      (fun p ↦ (hcont_p p).tendsto.comp htend_nhds) (.of_forall fun k p ↦ by
        have hnn : 0 ≤ F p (s - 1 / ((k : ℝ≥0) + 1)) ω := by
          simp only [F, singleJumpCompensator_apply]; split_ifs; exacts [hω p, le_rfl]
        have hle : F p (s - 1 / ((k : ℝ≥0) + 1)) ω ≤ F p s ω :=
          singleJumpProcess_monotone_of_nonneg (hω p) tsub_le_self
        change ‖F p (s - 1 / ((k : ℝ≥0) + 1)) ω‖ ≤ ‖F p s ω‖
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]; exact hle)
  rw [jumpProcess_apply, leftLimProcess_apply,
    tendsto_nhds_unique ((hmono.tendsto_leftLim s).comp htend_seq) hlim_seq, sub_self]

/-- **Sharpness counterexample for pairwise disjointness**: on `Bool` with fair Bernoulli measure,
a deterministic unit-jump submartingale `Z_t = 1_{1 ≤ t}` satisfies every remaining hypothesis
(pure-jump sum, accessible pairwise-disjoint jump cover `ζ`, announced enveloping sequence `ζEnv`),
yet repeating `ζEnv 0 0 = ζEnv 0 1 = 1` gives `doubleJumpCompensator 1 = 2 ≠ 1` and destroys the
martingale property of `Z - doubleJumpCompensator`. -/
theorem exists_doubleJump_overcount_without_disjoint :
    ∃ (𝒜 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool)) (R : Measure Bool)
      (Z ΔZ : ℝ≥0 → Bool → ℝ) (ζ : ℕ → Bool → WithTop ℝ≥0)
      (ζEnv : ℕ → ℕ → Bool → WithTop ℝ≥0),
      IsProbabilityMeasure R ∧ Submartingale Z 𝒜 R ∧
      (∀ t b, ΔZ t b = jumpProcess Z t b) ∧
      (∀ t b, Z t b = ∑' s : ℝ≥0, if s ≤ t then ΔZ s b else 0) ∧
      (∀ n, IsAccessibleStoppingTime 𝒜 R (ζ n)) ∧
      (∀ n₁ n₂ b, n₁ ≠ n₂ → ζ n₁ b = ζ n₂ b → ζ n₁ b = ⊤) ∧
      (∀ s b, ΔZ s b ≠ 0 → ∃ n, ζ n b = (s : WithTop ℝ≥0)) ∧
      (∀ n m, IsAnnouncedStoppingTime 𝒜 (ζEnv n m)) ∧
      (∀ n b, ζ n b < ⊤ → ∃ m, ζ n b = ζEnv n m b) ∧
      (∀ b, Z 1 b = 1) ∧ (∀ b, doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ 1 b = 2) ∧
      ¬ Martingale (Z - doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ) 𝒜 R := by
  let 𝒜 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    Filtration.const (ι := ℝ≥0) (⊥ : MeasurableSpace Bool) bot_le
  let R : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let Z : ℝ≥0 → Bool → ℝ := fun t _ ↦ if (1 : ℝ≥0) ≤ t then 1 else 0
  let ΔZ : ℝ≥0 → Bool → ℝ := fun s _ ↦ if s = 1 then 1 else 0
  let ζ : ℕ → Bool → WithTop ℝ≥0 := fun n _ ↦ if n = 0 then (1 : ℝ≥0) else ⊤
  let ζEnv : ℕ → ℕ → Bool → WithTop ℝ≥0 := fun n m _ ↦
    if n = 0 ∧ (m = 0 ∨ m = 1) then (1 : ℝ≥0) else ⊤
  have hEnv : ∀ n m, IsAnnouncedStoppingTime 𝒜 (ζEnv n m) := fun n m ↦ by
    dsimp only [ζEnv]; split_ifs
    exacts [isAnnouncedStoppingTime_const_nnreal 𝒜 1, isAnnouncedStoppingTime_top_nnreal 𝒜]
  have hZ_sub : Submartingale Z 𝒜 R := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun s t hst ↦ ?_, fun _ ↦ integrable_const _⟩
    rw [condExp_const (𝒜.le s)]
    exact .of_forall fun _ ↦ by
      dsimp only [Z]; split_ifs with h1 h2
      exacts [le_rfl, absurd (h1.trans hst) h2, zero_le_one, le_rfl]
  have hΔZ_eq (t : ℝ≥0) (b : Bool) : ΔZ t b = jumpProcess Z t b := by
    have hZ_eq : Z = singleJumpProcess (fun _ : Bool ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) (fun _ ↦ 1) := by
      ext r ω; simp only [Z, singleJumpProcess_apply, WithTop.coe_le_coe]
    rw [hZ_eq, jumpProcess_singleJumpProcess_eq_ite (ζ := fun _ : Bool ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
      (WithTop.coe_lt_coe.mpr zero_lt_one) t]
    simp only [ΔZ, WithTop.coe_eq_coe, eq_comm]
  have hZ_tsum (t : ℝ≥0) (b : Bool) : Z t b = ∑' s : ℝ≥0, if s ≤ t then ΔZ s b else 0 := by
    rw [tsum_eq_single (1 : ℝ≥0) fun s hs ↦ by simp [ΔZ, hs]]; simp [Z, ΔZ]
  have hζ_acc (n : ℕ) : IsAccessibleStoppingTime 𝒜 R (ζ n) := by
    by_cases hn : n = 0
    · rw [show ζ n = fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0) from funext fun _ ↦ by simp [ζ, hn]]
      exact isAccessibleStoppingTime_const_nnreal 𝒜 R 1
    · rw [show ζ n = fun _ ↦ (⊤ : WithTop ℝ≥0) from funext fun _ ↦ by simp [ζ, hn]]
      exact isAccessibleStoppingTime_top 𝒜 R
  have hζ_disj (n₁ n₂ : ℕ) (b : Bool) (hne : n₁ ≠ n₂) (heq : ζ n₁ b = ζ n₂ b) : ζ n₁ b = ⊤ := by
    by_cases h1 : n₁ = 0
    · subst h1; simp [ζ, hne.symm] at heq
    · simp [ζ, h1]
  have hζ_cov (s : ℝ≥0) (b : Bool) (hne : ΔZ s b ≠ 0) : ∃ n, ζ n b = (s : WithTop ℝ≥0) := by
    have hs : s = 1 := by by_contra h; exact hne (by simp [ΔZ, h])
    exact ⟨0, by simp [ζ, hs]⟩
  have hζ_env (n : ℕ) (b : Bool) (hlt : ζ n b < ⊤) : ∃ m, ζ n b = ζEnv n m b := by
    have hn : n = 0 := by by_contra h; simp [ζ, h] at hlt
    exact ⟨0, by simp [ζ, ζEnv, hn]⟩
  have hcomp_val (t : ℝ≥0) (b : Bool) :
      doubleJumpCompensator 𝒜 R ζ ζEnv ΔZ t b = if (1 : ℝ≥0) ≤ t then 2 else 0 := by
    rw [doubleJumpCompensator_apply, tsum_eq_single 0 fun n hn ↦ (tsum_congr fun m ↦ by
      rw [show ζEnv n m = fun _ ↦ (⊤ : WithTop ℝ≥0) from funext fun _ ↦ by simp [ζEnv, hn],
        singleJumpCompensator_apply, ite_eq_right (WithTop.coe_lt_top t).not_ge]).trans tsum_zero]
    have h01 (m : ℕ) (hm : m = 0 ∨ m = 1) :
        singleJumpCompensator 𝒜 R (ζEnv 0 m)
          (fun ω' ↦ if ζ 0 ω' = ζEnv 0 m ω' ∧ ζEnv 0 m ω' < ⊤ then
            ΔZ (ζEnv 0 m ω').untopA ω' else 0) t b = if (1 : ℝ≥0) ≤ t then 1 else 0 := by
      have h1 : ζEnv 0 m = fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0) := funext fun _ ↦ by simp [ζEnv, hm]
      rw [show (fun ω' : Bool ↦ if ζ 0 ω' = ζEnv 0 m ω' ∧ ζEnv 0 m ω' < ⊤ then
          ΔZ (ζEnv 0 m ω').untopA ω' else 0) = fun _ ↦ (1 : ℝ) by
            ext ω'; simp [ζ, h1, ΔZ, WithTop.untopA],
        singleJumpCompensator_apply,
        condExp_const (𝒜.strictlyPriorSigma_le (hEnv 0 m).isStoppingTime) (1 : ℝ), h1]
      simp only [WithTop.coe_le_coe]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun m hm ↦ by
      have hm' : m ≠ 0 ∧ m ≠ 1 := by simpa using hm
      have htop : ζEnv 0 m = fun _ ↦ (⊤ : WithTop ℝ≥0) :=
        funext fun _ ↦ by simp [ζEnv, hm'.1, hm'.2]
      rw [htop, singleJumpCompensator_apply, ite_eq_right (WithTop.coe_lt_top t).not_ge]),
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), h01 0 (Or.inl rfl), h01 1 (Or.inr rfl)]
    split_ifs <;> norm_num
  refine ⟨𝒜, R, Z, ΔZ, ζ, ζEnv, inferInstance, hZ_sub, hΔZ_eq, hZ_tsum, hζ_acc, hζ_disj,
    hζ_cov, hEnv, hζ_env, fun _ ↦ by simp [Z],
    fun b ↦ by rw [hcomp_val 1 b, ite_eq_left le_rfl], fun hmg ↦ ?_⟩
  have heq := hmg.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ, Pi.sub_apply, hcomp_val, Z, R,
    ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul] at heq; norm_num at heq

end SingleJumpCompensator

end MeasureTheory
