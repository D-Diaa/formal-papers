module

public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.WaldIdentity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SumIntegralExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# CUSUM Regeneration Times, Renewal Age, and Final Zero-Reset Moments

This module develops the regeneration and renewal-age theory of Page's CUSUM process
`cusumProcess` from `PaperLib.Statistics.Sequential.ChangePoint`:

- **Last and final zero-reset times** `cusumLastReset` (`R(n)`) and `cusumFinalReset` (`R(∞)`),
  their characterizations, domination, and measurability/adaptation.
- **First positive-excursion regeneration time** `cusumFirstRegen` (`η`), stopping property,
  equivalence with positive partial sums, conditional-MGF geometric decay, i.i.d. LLR rate
  `cusumRegenRate`, and factorial and exponential moment bounds.
- **Renewal age `ν - cusumLastReset Z ν`**: shifted CUSUM identity, block-sigma independence via
  `TauCeti.Probability.indepFun_of_measurable_blockSigma`, shift invariance, and exponential MGF and
  tail bounds.
- **Final reset & positive-drift LLRs**: geometric tail decay, a.s. finiteness, all polynomial
  moments of `cusumFinalReset`, one-sided MGF and negative-part power integrability, reset-window
  sum domination, and a `[Nontrivial]` infinite-horizon Bernoulli witness on `ℕ → Bool`.

## Main declarations

- `cusumLastReset` (`cusumLastReset_def`, `cusumLastReset_zero`, `cusumLastReset_le`,
  `cusumProcess_cusumLastReset`, `pos_cusumProcess_of_cusumLastReset_lt`, `cusumLastReset_succ`,
  `eq_cusumLastReset_iff`, `adapted_cusumLastReset`, `measurable_cusumLastReset`).
- `cusumFinalReset` (`cusumFinalReset_def`, `coe_le_cusumFinalReset_iff`,
  `cusumLastReset_le_cusumFinalReset`, `measurable_cusumFinalReset`).
- `cusumFirstRegen` (`cusumFirstRegen_def`, `cusumFirstRegen_le_iff`,
  `cusumFirstRegen_eq_top_iff`, `one_le_cusumFirstRegen`, `isStoppingTime_cusumFirstRegen`,
  `measurable_cusumFirstRegen`, `lt_cusumFirstRegen_iff_forall_pos_cusum`,
  `lt_cusumFirstRegen_iff_forall_pos_partialSum`, `coe_lt_cusumFirstRegen_subset_pos_partialSum`).
- Exponential tails & moments of `cusumFirstRegen`: `measureReal_lt_cusumFirstRegen_le_pow`,
  `ae_ne_top_cusumFirstRegen_of_condExp_exp_le`, `cusumRegenRate`, `cusumRegenRate_def`,
  `integrable_exp_mul_and_lt_one_of_neg_mean`, `cusumRegenRate_pos_and_bddAbove`,
  `measureReal_lt_cusumFirstRegen_le_exp`, `lintegral_cusumFirstRegen_pow_le`,
  `lintegral_exp_cusumFirstRegen_le`, `ae_ne_top_cusumFirstRegen_of_llr`.
- Renewal age `ν - cusumLastReset Z ν`: `cusumProcess_add_of_eq_zero`, `setOf_cusumLastReset_eq`,
  `measureReal_cusumLastReset_eq_le`, `lintegral_exp_sub_cusumLastReset_le`,
  `measureReal_le_sub_cusumLastReset_le`.
- Final reset & positive-drift LLRs: `exists_geom_tail_cusumFinalReset`,
  `ae_ne_top_cusumFinalReset`, `integrable_untopA_cusumFinalReset_pow`,
  `integrable_rpow_max_neg_zero`, `exists_mgf_neg_lt_one_and_integrable_rpow_neg_part`,
  `sum_range_sub_sum_range_abs_cusumLastReset_le`, `exists_nontrivial_cusum_regeneration_witness`.
-/
@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory
/-! ### Last zero-reset time, final zero-reset time, and first regeneration time -/
section Definitions
variable {Ω : Type*}
private lemma cusum_zero_mem_filter (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (0 : ℕ) ∈
      (by classical exact (Finset.range (n + 1)).filter fun k ↦ cusumProcess Z k ω = 0) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), cusumProcess_zero Z ω⟩

/-- Last zero-reset time `R(n) = max {k ≤ n : W_k(ω) = 0}` of Page's CUSUM process. -/
noncomputable def cusumLastReset (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ := by
  classical exact ((Finset.range (n + 1)).filter fun k ↦ cusumProcess Z k ω = 0).sup id

/-- Definitional formula for `cusumLastReset`. -/
theorem cusumLastReset_def (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumLastReset Z n ω =
      (by classical exact ((Finset.range (n + 1)).filter fun k ↦ cusumProcess Z k ω = 0).sup id) :=
  rfl

/-- At horizon `0`, `cusumLastReset Z 0 ω` equals `0`. -/
@[simp, grind =]
theorem cusumLastReset_zero (Z : ℕ → Ω → ℝ) (ω : Ω) : cusumLastReset Z 0 ω = 0 := by
  classical
  rw [cusumLastReset_def]
  exact le_antisymm (Finset.sup_le fun k hk ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) (Nat.zero_le _)

/-- `cusumLastReset Z n ω` is at most `n`. -/
theorem cusumLastReset_le (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : cusumLastReset Z n ω ≤ n := by
  classical
  rw [cusumLastReset_def]
  exact Finset.sup_le fun k hk ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

private lemma cusumLastReset_mem_filter (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumLastReset Z n ω ∈
      (by classical exact (Finset.range (n + 1)).filter fun k ↦ cusumProcess Z k ω = 0) := by
  classical
  let s := (Finset.range (n + 1)).filter fun k ↦ cusumProcess Z k ω = 0
  have hs : s.Nonempty := ⟨0, cusum_zero_mem_filter Z n ω⟩
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup' hs id
  rw [cusumLastReset_def, ← Finset.sup'_eq_sup hs id, hsup]
  exact hk

/-- Page's CUSUM process vanishes at its last zero-reset time `cusumLastReset Z n ω`. -/
@[simp, grind =]
theorem cusumProcess_cusumLastReset (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumProcess Z (cusumLastReset Z n ω) ω = 0 := by
  classical exact (Finset.mem_filter.mp (cusumLastReset_mem_filter Z n ω)).2

/-- Strictly after `cusumLastReset Z n ω` up to `n`, `cusumProcess` stays strictly positive. -/
theorem pos_cusumProcess_of_cusumLastReset_lt {Z : ℕ → Ω → ℝ} {n k : ℕ} {ω : Ω}
    (hk1 : cusumLastReset Z n ω < k) (hk2 : k ≤ n) : 0 < cusumProcess Z k ω := by
  classical
  refine lt_of_le_of_ne (cusumProcess_nonneg Z k ω) fun h0 ↦ hk1.not_ge (Finset.le_sup (f := id) ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk2), h0.symm⟩

/-- One-step recursion for `cusumLastReset`. -/
theorem cusumLastReset_succ (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumLastReset Z (n + 1) ω =
      if cusumProcess Z (n + 1) ω = 0 then n + 1 else cusumLastReset Z n ω := by
  classical
  rw [cusumLastReset_def, cusumLastReset_def]
  split_ifs with h0
  · exact le_antisymm
      (Finset.sup_le fun k hk ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
      (Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), h0⟩))
  · have hfilt : ((Finset.range (n + 2)).filter fun k ↦ cusumProcess Z k ω = 0) =
        ((Finset.range (n + 1)).filter fun k ↦ cusumProcess Z k ω = 0) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hk, hk0⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hk).resolve_right fun h ↦ h0 (h ▸ hk0),
        hk0⟩, fun ⟨hk, hk0⟩ ↦ ⟨hk.trans (Nat.lt_succ_self _), hk0⟩⟩
    rw [hfilt]

/-- Characterization of `k = cusumLastReset Z n ω`. -/
theorem eq_cusumLastReset_iff {Z : ℕ → Ω → ℝ} {n k : ℕ} {ω : Ω} :
    k = cusumLastReset Z n ω ↔
      k ≤ n ∧ cusumProcess Z k ω = 0 ∧ ∀ j, k < j → j ≤ n → 0 < cusumProcess Z j ω := by
  refine ⟨fun hk ↦ ?_, fun ⟨hkn, hk0, hpos⟩ ↦ ?_⟩
  · subst hk
    exact ⟨cusumLastReset_le Z n ω, cusumProcess_cusumLastReset Z n ω,
      fun _ hj1 hj2 ↦ pos_cusumProcess_of_cusumLastReset_lt hj1 hj2⟩
  · classical
    have hle : k ≤ cusumLastReset Z n ω := by
      rw [cusumLastReset_def]
      exact Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hk0⟩)
    refine le_antisymm hle ?_
    by_contra! hlt
    exact (hpos (cusumLastReset Z n ω) hlt (cusumLastReset_le Z n ω)).ne'
      (cusumProcess_cusumLastReset Z n ω)

/-- If each `Z k` is `ℱ (k + 1)`-strongly measurable, `cusumLastReset Z` is `ℱ`-adapted. -/
theorem adapted_cusumLastReset {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k)) :
    Adapted ℱ (cusumLastReset Z) := by
  intro n
  let _ : MeasurableSpace Ω := ℱ n
  induction n with
  | zero =>
    rw [show cusumLastReset Z 0 = fun _ ↦ 0 from funext (cusumLastReset_zero Z)]
    exact measurable_const
  | succ n ih =>
    have ih' : Measurable[ℱ (n + 1)] (cusumLastReset Z n) := ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl
    have hW : Measurable[ℱ (n + 1)] (cusumProcess Z (n + 1)) :=
      (stronglyAdapted_cusumProcess hZ (n + 1)).measurable
    rw [show cusumLastReset Z (n + 1) =
        fun ω ↦ if cusumProcess Z (n + 1) ω = 0 then n + 1 else cusumLastReset Z n ω from
      funext (cusumLastReset_succ Z n)]
    exact Measurable.ite (hW (measurableSet_singleton 0)) measurable_const ih'

/-- When every increment `Z k` is measurable, `cusumLastReset Z n` is measurable. -/
@[fun_prop]
theorem measurable_cusumLastReset {m0 : MeasurableSpace Ω} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable (Z k)) (n : ℕ) : Measurable (cusumLastReset Z n) :=
  adapted_cusumLastReset (ℱ := ⟨fun _ ↦ m0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩)
    (fun k ↦ (hZ k).stronglyMeasurable) n

/-- Final zero-reset time `R(∞) = sup {n ∈ ℕ : W_n(ω) = 0}` in `WithTop ℕ`. -/
noncomputable def cusumFinalReset (Z : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  sSup ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | cusumProcess Z n ω = 0})

/-- Definitional formula for `cusumFinalReset`. -/
theorem cusumFinalReset_def (Z : ℕ → Ω → ℝ) (ω : Ω) :
    cusumFinalReset Z ω =
      sSup ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | cusumProcess Z n ω = 0}) := rfl

/-- `(m : WithTop ℕ) ≤ cusumFinalReset Z ω` iff there is a reset at or after time `m`. -/
theorem coe_le_cusumFinalReset_iff {Z : ℕ → Ω → ℝ} {m : ℕ} {ω : Ω} :
    (m : WithTop ℕ) ≤ cusumFinalReset Z ω ↔ ∃ n ≥ m, cusumProcess Z n ω = 0 := by
  rw [cusumFinalReset_def]
  refine ⟨fun hle ↦ ?_, fun ⟨n, hnm, hn0⟩ ↦ (WithTop.coe_le_coe.mpr hnm).trans
    (le_sSup ⟨n, hn0, rfl⟩)⟩
  by_contra! hnone
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm ↦ hnone 0 hm.le (cusumProcess_zero Z ω)
  have hsup : sSup ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | cusumProcess Z n ω = 0}) ≤
      ((m - 1 : ℕ) : WithTop ℕ) := sSup_le fun _ ⟨n, hn0, hn_eq⟩ ↦ hn_eq ▸
    WithTop.coe_le_coe.mpr (Nat.le_sub_one_of_lt (by by_contra! hmn; exact hnone n hmn hn0))
  have hcontra : m ≤ m - 1 := WithTop.coe_le_coe.mp (hle.trans hsup)
  omega

/-- `cusumFinalReset` dominates `cusumLastReset` at every finite horizon `n`. -/
theorem cusumLastReset_le_cusumFinalReset (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (cusumLastReset Z n ω : WithTop ℕ) ≤ cusumFinalReset Z ω :=
  coe_le_cusumFinalReset_iff.mpr ⟨cusumLastReset Z n ω, le_rfl, cusumProcess_cusumLastReset Z n ω⟩

/-- When every increment `Z k` is measurable, `cusumFinalReset Z` is measurable. -/
@[fun_prop]
theorem measurable_cusumFinalReset {m0 : MeasurableSpace Ω} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable (Z k)) : Measurable (cusumFinalReset Z) := by
  let ℱ : Filtration ℕ m0 := ⟨fun _ ↦ m0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hW : ∀ n, Measurable (cusumProcess Z n) := fun n ↦
    (stronglyAdapted_cusumProcess (ℱ := ℱ) (fun k ↦ (hZ k).stronglyMeasurable) n).measurable
  have hge : ∀ m : ℕ, MeasurableSet {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} := fun m ↦ by
    have heq : {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} =
        ⋃ n ∈ Set.Ici m, {ω | cusumProcess Z n ω = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, coe_le_cusumFinalReset_iff, Set.mem_iUnion, Set.mem_Ici,
        exists_prop]
    exact heq ▸ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
      (hW n) (measurableSet_singleton 0)
  intro s _; rw [← Set.biUnion_preimage_singleton (cusumFinalReset Z) s]
  refine MeasurableSet.biUnion (Set.to_countable s) fun t _ ↦ ?_
  induction t using WithTop.recTopCoe with
  | top =>
    have htop : (cusumFinalReset Z) ⁻¹' {⊤} =
        ⋂ m : ℕ, {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h m ↦ h ▸ le_top, fun h ↦ ?_⟩
      cases hval : cusumFinalReset Z ω with
      | top => rfl
      | coe k =>
        have hlt : k + 1 ≤ k := Nat.cast_le.mp (hval ▸ h (k + 1))
        omega
    exact htop ▸ MeasurableSet.iInter hge
  | coe m =>
    have hcoe : (cusumFinalReset Z) ⁻¹' {(m : WithTop ℕ)} =
        {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} \
          {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ cusumFinalReset Z ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        not_le]
      refine ⟨fun h ↦ by rw [h]; exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self m)⟩,
        fun ⟨hle, hlt⟩ ↦ ?_⟩
      cases hval : cusumFinalReset Z ω with
      | top => rw [hval] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe k =>
        rw [hval] at hle hlt
        have h1 : m ≤ k := Nat.cast_le.mp hle
        have h2 : k < m + 1 := Nat.cast_lt.mp hlt
        exact congrArg Nat.cast (by omega)
    exact hcoe ▸ (hge m).diff (hge (m + 1))

/-- First positive-excursion regeneration time `η = inf {n ≥ 1 : W_n(ω) = 0}` in `WithTop ℕ`. -/
noncomputable def cusumFirstRegen (Z : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  hittingAfter (cusumProcess Z) {0} 1 ω

/-- Definitional formula for `cusumFirstRegen`. -/
theorem cusumFirstRegen_def (Z : ℕ → Ω → ℝ) (ω : Ω) :
    cusumFirstRegen Z ω = hittingAfter (cusumProcess Z) {0} 1 ω := rfl

/-- `cusumFirstRegen Z ω ≤ n` iff `cusumProcess Z` resets to `0` at some time `1 ≤ k ≤ n`. -/
theorem cusumFirstRegen_le_iff {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    cusumFirstRegen Z ω ≤ (n : WithTop ℕ) ↔ ∃ k ∈ Set.Icc 1 n, cusumProcess Z k ω = 0 :=
  cusumFirstRegen_def Z ω ▸ hittingAfter_le_iff

/-- `cusumFirstRegen Z ω = ⊤` iff `cusumProcess Z n ω` stays strictly positive for all `n ≥ 1`. -/
theorem cusumFirstRegen_eq_top_iff {Z : ℕ → Ω → ℝ} {ω : Ω} :
    cusumFirstRegen Z ω = ⊤ ↔ ∀ n, 1 ≤ n → 0 < cusumProcess Z n ω := by
  rw [cusumFirstRegen_def, hittingAfter_eq_top_iff]
  exact ⟨fun h n hn ↦ lt_of_le_of_ne (cusumProcess_nonneg Z n ω) fun h0 ↦
      h n hn (Set.mem_singleton_iff.mpr h0.symm),
    fun h n hn heq ↦ (h n hn).ne' (Set.mem_singleton_iff.mp heq)⟩

/-- `cusumFirstRegen Z ω` is at least `1`. -/
theorem one_le_cusumFirstRegen (Z : ℕ → Ω → ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ cusumFirstRegen Z ω :=
  cusumFirstRegen_def Z ω ▸ le_hittingAfter ω

/-- `cusumFirstRegen Z` is an `ℱ`-stopping time when each `Z n` is `ℱ (n + 1)`-measurable. -/
theorem isStoppingTime_cusumFirstRegen {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) :
    IsStoppingTime ℱ (cusumFirstRegen Z) := by
  rw [show cusumFirstRegen Z = hittingAfter (cusumProcess Z) {0} 1 from
    funext (cusumFirstRegen_def Z)]
  exact (stronglyAdapted_cusumProcess hZ).adapted.isStoppingTime_hittingAfter
    (measurableSet_singleton 0)

/-- When every increment `Z k` is measurable, `cusumFirstRegen Z` is measurable. -/
@[fun_prop]
theorem measurable_cusumFirstRegen {m0 : MeasurableSpace Ω} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable (Z k)) : Measurable (cusumFirstRegen Z) :=
  (isStoppingTime_cusumFirstRegen (ℱ := ⟨fun _ ↦ m0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩)
    fun k ↦ (hZ k).stronglyMeasurable).measurable'

/-- `(n : WithTop ℕ) < cusumFirstRegen Z ω` iff `cusumProcess Z k ω > 0` for all `1 ≤ k ≤ n`. -/
theorem lt_cusumFirstRegen_iff_forall_pos_cusum {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    (n : WithTop ℕ) < cusumFirstRegen Z ω ↔ ∀ k, 1 ≤ k → k ≤ n → 0 < cusumProcess Z k ω := by
  refine ⟨fun hlt k hk1 hkn ↦ ?_, fun hpos ↦ ?_⟩
  · have hnot := notMem_of_lt_hittingAfter
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hkn) (cusumFirstRegen_def Z ω ▸ hlt)) hk1
    exact lt_of_le_of_ne (cusumProcess_nonneg Z k ω) fun h0 ↦
      hnot (Set.mem_singleton_iff.mpr h0.symm)
  · by_contra! hle
    obtain ⟨k, ⟨hk1, hkn⟩, hk0⟩ := cusumFirstRegen_le_iff.mp hle
    exact (hpos k hk1 hkn).ne' hk0

private lemma cusumProcess_eq_partialSumProcess_of_forall_pos {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hpos : ∀ k, 1 ≤ k → k ≤ n → 0 < cusumProcess Z k ω) :
    ∀ k, k ≤ n → cusumProcess Z k ω = partialSumProcess Z k ω := by
  intro k hk
  induction k with
  | zero => rw [cusumProcess_zero, partialSumProcess_zero]
  | succ m ih =>
    have hpos_m1 := hpos (m + 1) (Nat.succ_pos m) hk
    rw [cusumProcess_succ] at hpos_m1 ⊢
    rw [partialSumProcess_succ, ← ih (Nat.le_of_succ_le hk)]
    exact max_eq_left (lt_max_iff.mp hpos_m1 |>.resolve_right (lt_irrefl 0)).le

/-- `(n : WithTop ℕ) < cusumFirstRegen Z ω` iff `partialSumProcess Z k ω > 0` for all
`1 ≤ k ≤ n`. -/
theorem lt_cusumFirstRegen_iff_forall_pos_partialSum {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    (n : WithTop ℕ) < cusumFirstRegen Z ω ↔
      ∀ k, 1 ≤ k → k ≤ n → 0 < partialSumProcess Z k ω := by
  rw [lt_cusumFirstRegen_iff_forall_pos_cusum]
  exact ⟨fun hpos k hk1 hkn ↦ cusumProcess_eq_partialSumProcess_of_forall_pos hpos k hkn ▸
      hpos k hk1 hkn,
    fun hpos k hk1 hkn ↦ lt_of_lt_of_le (hpos k hk1 hkn)
      (by rw [partialSumProcess_def]; exact sum_range_le_cusumProcess Z k ω)⟩

/-- For `1 ≤ n`, `{ω | (n : WithTop ℕ) < cusumFirstRegen Z ω}` is contained in
`{ω | 0 < partialSumProcess Z n ω}`. -/
theorem coe_lt_cusumFirstRegen_subset_pos_partialSum (Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ⊆ {ω | 0 < partialSumProcess Z n ω} :=
  fun _ hω ↦ lt_cusumFirstRegen_iff_forall_pos_partialSum.mp hω n hn le_rfl
end Definitions
/-! ### Exponential tail and moments of `cusumFirstRegen` -/
section FirstRegenMoments
variable {Ω : Type*}
private lemma sm_const_local {m : MeasurableSpace Ω} (c : ℝ) :
    StronglyMeasurable[m] (fun _ : Ω ↦ c) := @stronglyMeasurable_const _ _ m _ c

private lemma sm_min_local {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω ↦ min (f ω) (g ω)) := by
  let _ : MeasurableSpace Ω := m; exact hf.inf hg

private lemma integrable_and_integral_exp_partialSum_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} {θ ρ : ℝ}
    (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k)) (hρ0 : 0 ≤ ρ)
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * Z k ω)) P)
    (h_cond : ∀ k, P[fun ω ↦ Real.exp (θ * Z k ω) | ℱ k] ≤ᵐ[P] fun _ ↦ ρ) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (θ * partialSumProcess Z n ω)) P ∧
      ∫ ω, Real.exp (θ * partialSumProcess Z n ω) ∂P ≤ ρ ^ n := by
  induction n with
  | zero =>
    rw [show (fun ω : Ω ↦ Real.exp (θ * partialSumProcess Z 0 ω)) = fun _ ↦ 1 from
      funext fun ω ↦ by simp [partialSumProcess_zero]]
    exact ⟨integrable_const 1, by simp⟩
  | succ k ih =>
    let M : Ω → ℝ := fun ω ↦ Real.exp (θ * partialSumProcess Z k ω)
    let E : Ω → ℝ := fun ω ↦ Real.exp (θ * Z k ω)
    have hM_sm : StronglyMeasurable[ℱ k] M := Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyAdapted_partialSumProcess hZ k).const_mul θ)
    have hE_sm : StronglyMeasurable[ℱ (k + 1)] E :=
      Real.continuous_exp.comp_stronglyMeasurable ((hZ k).const_mul θ)
    let gm : ℕ → Ω → ℝ := fun m ω ↦ min (M ω) (m : ℝ)
    have hgm_sm (m : ℕ) : StronglyMeasurable[ℱ k] (gm m) :=
      sm_min_local hM_sm (sm_const_local (m : ℝ))
    have hgm_nn (m : ℕ) (ω : Ω) : 0 ≤ gm m ω := le_min (Real.exp_pos _).le (Nat.cast_nonneg m)
    have hgmE_int (m : ℕ) : Integrable (gm m * E) P :=
      (h_int k).bdd_mul ((hgm_sm m).mono (ℱ.le k)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦
          (Real.norm_of_nonneg (hgm_nn m ω)).trans_le (min_le_right _ _))
    have hgm_lint (m : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((gm m * E) ω) ∂P ≤ ENNReal.ofReal (ρ * ∫ ω, M ω ∂P) := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (hgm_sm m) (hgmE_int m) (h_int k)
      have hce_le : P[gm m * E | ℱ k] ≤ᵐ[P] fun ω ↦ ρ * M ω := by
        filter_upwards [hpull, h_cond k] with ω hω hcondω
        rw [hω, Pi.mul_apply]
        calc gm m ω * P[E | ℱ k] ω ≤ gm m ω * ρ := mul_le_mul_of_nonneg_left hcondω (hgm_nn m ω)
          _ ≤ M ω * ρ := mul_le_mul_of_nonneg_right (min_le_left _ _) hρ0
          _ = ρ * M ω := mul_comm _ _
      rw [← ofReal_integral_eq_lintegral_ofReal (hgmE_int m)
        (Eventually.of_forall fun ω ↦ mul_nonneg (hgm_nn m ω) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_condExp (ℱ.le k), ← integral_const_mul]
      exact integral_mono_ae integrable_condExp (ih.1.const_mul ρ) hce_le
    have hprod_eq : (fun ω ↦ Real.exp (θ * partialSumProcess Z (k + 1) ω)) = M * E := by
      ext ω; simp only [M, E, Pi.mul_apply, partialSumProcess_succ, mul_add, Real.exp_add]
    have hiSup_eq : (fun ω : Ω ↦ ENNReal.ofReal ((M * E) ω)) =
        fun ω ↦ ⨆ m : ℕ, ENNReal.ofReal ((gm m * E) ω) := funext fun ω ↦ le_antisymm
      (let ⟨m, hm⟩ := exists_nat_ge (M ω); le_iSup_of_le m (by simp [gm, min_eq_left hm]))
      (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le))
    have hm_meas (m : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal ((gm m * E) ω)) :=
      (((hgm_sm m).mono (ℱ.le k)).mul ((hE_sm).mono (ℱ.le (k + 1)))).measurable.ennreal_ofReal
    have hME_lint : ∫⁻ ω, ENNReal.ofReal ((M * E) ω) ∂P ≤ ENNReal.ofReal (ρ * ∫ ω, M ω ∂P) := by
      rw [lintegral_congr (congrFun hiSup_eq), lintegral_iSup hm_meas fun _ _ hij ω ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (min_le_min_left _ (Nat.cast_le.mpr hij)) (Real.exp_pos _).le)]
      exact iSup_le hgm_lint
    have hME_int : Integrable (M * E) P :=
      ⟨((hM_sm.mono (ℱ.le k)).mul (hE_sm.mono (ℱ.le (k + 1)))).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr
            (hME_lint.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [hprod_eq]
    refine ⟨hME_int, ?_⟩
    have hint_le : ∫ ω, (M * E) ω ∂P ≤ ρ * ∫ ω, M ω ∂P := by
      rw [← ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hρ0 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)),
        ofReal_integral_eq_lintegral_ofReal hME_int
          (Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact hME_lint
    exact hint_le.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih.2 hρ0)

/-- **General conditional-MGF geometric tail for `cusumFirstRegen`**: if `0 < θ`, `0 ≤ ρ`,
`exp (θ * Z k) ∈ L¹(P)`, and `P[exp (θ * Z k) | ℱ k] ≤ᵐ[P] ρ`, then
`P.real {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ≤ ρ ^ n` for all `n : ℕ`. -/
theorem measureReal_lt_cusumFirstRegen_le_pow {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} {θ ρ : ℝ}
    (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k)) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ)
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * Z k ω)) P)
    (h_cond : ∀ k, P[fun ω ↦ Real.exp (θ * Z k ω) | ℱ k] ≤ᵐ[P] fun _ ↦ ρ) (n : ℕ) :
    P.real {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ≤ ρ ^ n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · obtain ⟨hS_int, hS_le⟩ := integrable_and_integral_exp_partialSum_le hZ hρ0 h_int h_cond n
    have hsub : {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ⊆
        {ω | (1 : ℝ) ≤ Real.exp (θ * partialSumProcess Z n ω)} := fun ω hω ↦
      Real.one_le_exp_iff.mpr
        (mul_pos hθ (coe_lt_cusumFirstRegen_subset_pos_partialSum Z hn hω)).le
    have hmarkov : P.real {ω | (1 : ℝ) ≤ Real.exp (θ * partialSumProcess Z n ω)} ≤
        ∫ ω, Real.exp (θ * partialSumProcess Z n ω) ∂P := by
      simpa only [one_mul] using mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hS_int 1
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (hmarkov.trans hS_le)

/-- When `ρ < 1` in `measureReal_lt_cusumFirstRegen_le_pow`, `cusumFirstRegen Z` is `P`-a.e.
finite. -/
theorem ae_ne_top_cusumFirstRegen_of_condExp_exp_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} {θ ρ : ℝ}
    (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k)) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * Z k ω)) P)
    (h_cond : ∀ k, P[fun ω ↦ Real.exp (θ * Z k ω) | ℱ k] ≤ᵐ[P] fun _ ↦ ρ) :
    ∀ᵐ ω ∂P, cusumFirstRegen Z ω ≠ ⊤ := by
  have htail := measureReal_lt_cusumFirstRegen_le_pow hZ hθ hρ0 h_int h_cond
  have htop_sub : ∀ n : ℕ, {ω | cusumFirstRegen Z ω = ⊤} ⊆
      {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} := fun n ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; exact WithTop.coe_lt_top n
  have hreal0 : P.real {ω | cusumFirstRegen Z ω = ⊤} = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
      (Eventually.of_forall fun n ↦
        (measureReal_mono (htop_sub n) (measure_ne_top P _)).trans (htail n)))
    measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
  exact mem_ae_iff.mpr
    (by simpa [Set.compl_ofPred] using hreal0.resolve_right (measure_ne_top P _))

/-- Exponential regeneration rate `a = sup_{θ ∈ (0, 1)} (-log E[exp(θ * ℓ)])`. -/
noncomputable def cusumRegenRate {m0 : MeasurableSpace Ω} (ℓ : Ω → ℝ) (P : Measure Ω) : ℝ :=
  sSup ((fun θ ↦ -Real.log (∫ ω, Real.exp (θ * ℓ ω) ∂P)) '' Set.Ioo 0 1)

/-- Definitional formula for `cusumRegenRate`. -/
theorem cusumRegenRate_def {m0 : MeasurableSpace Ω} (ℓ : Ω → ℝ) (P : Measure Ω) :
    cusumRegenRate ℓ P =
      sSup ((fun θ ↦ -Real.log (∫ ω, Real.exp (θ * ℓ ω) ∂P)) '' Set.Ioo 0 1) := rfl

/-- Under negative drift `∫ X ∂P < 0` and `∫ exp X ∂P ≤ 1`, for every `θ ∈ Set.Ioo 0 1`,
`exp (θ * X)` is integrable with `0 < ∫ exp (θ * X) ∂P < 1`. -/
theorem integrable_exp_mul_and_lt_one_of_neg_mean {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P < 0)
    (hX_exp_int : Integrable (fun ω ↦ Real.exp (X ω)) P)
    (hX_exp_le : ∫ ω, Real.exp (X ω) ∂P ≤ 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    Integrable (fun ω ↦ Real.exp (θ * X ω)) P ∧
      0 < ∫ ω, Real.exp (θ * X ω) ∂P ∧ ∫ ω, Real.exp (θ * X ω) ∂P < 1 := by
  have h_aesm : AEStronglyMeasurable (fun ω ↦ Real.exp (θ * X ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hX_int.aestronglyMeasurable
  have hθ_int : Integrable (fun ω ↦ Real.exp (θ * X ω)) P := by
    refine ((integrable_const 1).add hX_exp_int).mono' h_aesm (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt (X ω) 0 with hx | hx
    · linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.1.le hx),
        Real.exp_pos (X ω)]
    · linarith [Real.exp_le_exp.mpr (by nlinarith [hθ.2, hx] : θ * X ω ≤ X ω)]
  have hpos : 0 < ∫ ω, Real.exp (θ * X ω) ∂P := mgf_pos hθ_int
  let diff : Ω → ℝ := fun ω ↦ (1 - θ) + θ * Real.exp (X ω) - Real.exp (θ * X ω)
  have hdiff_int : Integrable diff P :=
    ((integrable_const (1 - θ)).add (hX_exp_int.const_mul θ)).sub hθ_int
  have hdiff_nn : ∀ ω, 0 ≤ diff ω := fun ω ↦ by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (X ω))
      (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    dsimp only [diff]; linarith
  have hsupp_pos : 0 < P (Function.support diff) := by
    by_contra! hle
    have hcompl : {ω | diff ω = 0}ᶜ = Function.support diff := by ext ω; simp [Function.mem_support]
    have hdiff_ae : ∀ᵐ ω ∂P, diff ω = 0 := mem_ae_iff.mpr (hcompl ▸ nonpos_iff_eq_zero.mp hle)
    have hX_ae : ∀ᵐ ω ∂P, X ω = 0 := by
      filter_upwards [hdiff_ae] with ω hω
      by_contra hx0
      have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (X ω))
        (Ne.symm hx0) (sub_pos.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hsc
      have hpos_d : 0 < diff ω := by dsimp only [diff]; linarith
      exact hpos_d.ne' hω
    linarith [(integral_congr_ae hX_ae).trans (by simp : ∫ _ : Ω, (0 : ℝ) ∂P = 0)]
  have hdiff_pos : 0 < ∫ ω, diff ω ∂P :=
    (integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int).mpr hsupp_pos
  have hdiff_eq : ∫ ω, diff ω ∂P =
      (1 - θ) + θ * ∫ ω, Real.exp (X ω) ∂P - ∫ ω, Real.exp (θ * X ω) ∂P := by
    change ∫ ω, ((1 - θ) + θ * Real.exp (X ω) - Real.exp (θ * X ω)) ∂P = _
    rw [integral_sub (f := fun ω ↦ (1 - θ) + θ * Real.exp (X ω))
        (g := fun ω ↦ Real.exp (θ * X ω))
        ((integrable_const _).add (hX_exp_int.const_mul θ)) hθ_int,
      integral_add (f := fun _ ↦ 1 - θ) (g := fun ω ↦ θ * Real.exp (X ω))
        (integrable_const _) (hX_exp_int.const_mul θ),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  exact ⟨hθ_int, hpos, by linarith [hdiff_pos, hdiff_eq,
    show (1 - θ) + θ * ∫ ω, Real.exp (X ω) ∂P ≤ 1 by nlinarith [hθ.1, hX_exp_le]]⟩

/-- Under negative drift `∫ X ∂P < 0` and `∫ exp X ∂P ≤ 1`, `cusumRegenRate X P` is strictly
positive and the defining set is bounded above. -/
theorem cusumRegenRate_pos_and_bddAbove {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P < 0)
    (hX_exp_int : Integrable (fun ω ↦ Real.exp (X ω)) P)
    (hX_exp_le : ∫ ω, Real.exp (X ω) ∂P ≤ 1) :
    0 < cusumRegenRate X P ∧
      BddAbove ((fun θ ↦ -Real.log (∫ ω, Real.exp (θ * X ω) ∂P)) '' Set.Ioo 0 1) := by
  let S : Set ℝ := (fun θ ↦ -Real.log (∫ ω, Real.exp (θ * X ω) ∂P)) '' Set.Ioo 0 1
  let μ := ∫ ω, X ω ∂P
  have hbdd : BddAbove S := by
    refine ⟨-μ, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨hθ_int, _, _⟩ :=
      integrable_exp_mul_and_lt_one_of_neg_mean hX_int hX_mean hX_exp_int hX_exp_le hθ
    have hint1 : Integrable (fun ω ↦ 1 + (θ * X ω - θ * μ)) P :=
      (integrable_const 1).add ((hX_int.const_mul θ).sub (integrable_const (θ * μ)))
    have hmon := integral_mono hint1 (hθ_int.const_mul (Real.exp (-(θ * μ)))) fun ω ↦ by
      calc 1 + (θ * X ω - θ * μ) ≤ Real.exp (θ * X ω - θ * μ) := by
            linarith [Real.add_one_le_exp (θ * X ω - θ * μ)]
        _ = Real.exp (-(θ * μ)) * Real.exp (θ * X ω) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
    have hlhs : ∫ ω, (1 + (θ * X ω - θ * μ)) ∂P = 1 := by
      rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ θ * X ω - θ * μ)
          (integrable_const 1) ((hX_int.const_mul θ).sub (integrable_const (θ * μ))),
        integral_const, probReal_univ, one_smul,
        integral_sub (f := fun ω ↦ θ * X ω) (g := fun _ ↦ θ * μ)
          (hX_int.const_mul θ) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      simp [μ]
    rw [hlhs, integral_const_mul] at hmon
    have hexp_le : Real.exp (θ * μ) ≤ ∫ ω, Real.exp (θ * X ω) ∂P := calc
      Real.exp (θ * μ) = Real.exp (θ * μ) * 1 := (mul_one _).symm
      _ ≤ Real.exp (θ * μ) * (Real.exp (-(θ * μ)) * ∫ ω, Real.exp (θ * X ω) ∂P) :=
          mul_le_mul_of_nonneg_left hmon (Real.exp_pos _).le
      _ = ∫ ω, Real.exp (θ * X ω) ∂P := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hlog : μ ≤ Real.log (∫ ω, Real.exp (θ * X ω) ∂P) := by
      rw [← Real.log_exp μ]
      exact Real.log_le_log (Real.exp_pos μ)
        ((Real.exp_le_exp.mpr (by nlinarith [hθ.2, hX_mean])).trans hexp_le)
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨_, hpos_half, hlt_half⟩ :=
    integrable_exp_mul_and_lt_one_of_neg_mean hX_int hX_mean hX_exp_int hX_exp_le hhalf
  exact ⟨(neg_pos.mpr (Real.log_neg hpos_half hlt_half)).trans_le
    (le_csSup hbdd ⟨1 / 2, hhalf, rfl⟩), hbdd⟩

/-- Exponential tail decay of `cusumFirstRegen ℓ` at rate `cusumRegenRate (ℓ 0) P` for i.i.d.
negative-drift LLR increments. -/
theorem measureReal_lt_cusumFirstRegen_le_exp {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : ℕ → Ω → ℝ}
    (hℓ_int : Integrable (ℓ 0) P) (hℓ_mean : ∫ ω, ℓ 0 ω ∂P < 0)
    (hℓ_exp_int : Integrable (fun ω ↦ Real.exp (ℓ 0 ω)) P)
    (hℓ_exp_le : ∫ ω, Real.exp (ℓ 0 ω) ∂P ≤ 1)
    (hindep : iIndepFun ℓ P) (hident : ∀ k, IdentDistrib (ℓ k) (ℓ 0) P P)
    (hℓ_meas : ∀ k, Measurable (ℓ k)) (n : ℕ) :
    P.real {ω | (n : WithTop ℕ) < cusumFirstRegen ℓ ω} ≤
      Real.exp (-(cusumRegenRate (ℓ 0) P) * n) := by
  let a := cusumRegenRate (ℓ 0) P
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · let p := P.real {ω | (n : WithTop ℕ) < cusumFirstRegen ℓ ω}
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ p) with hp0 | hp_pos
    · rw [← hp0]; positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsup_le : a ≤ -Real.log p / n := by
        refine csSup_le ⟨-Real.log (∫ ω, Real.exp ((1 / 2 : ℝ) * ℓ 0 ω) ∂P),
          ⟨1 / 2, by constructor <;> norm_num, rfl⟩⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        obtain ⟨hθ_int, _, _⟩ :=
          integrable_exp_mul_and_lt_one_of_neg_mean hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le hθ
        have htail_θ := measureReal_lt_cusumFirstRegen_le_pow
          (fun j ↦ (measurable_prefixFiltration_succ ℓ hℓ_meas j).stronglyMeasurable)
          hθ.1 (mgf_pos hθ_int).le
          (fun k ↦ ((hident k).symm.comp (measurable_const_mul θ).exp).integrable_snd hθ_int)
          (fun k ↦ by
            filter_upwards [condExp_comp_of_indep
              (fun j ↦ (measurable_prefixFiltration_succ ℓ hℓ_meas j).stronglyMeasurable)
              (hindep.indep_prefixFiltration hℓ_meas) (fun x ↦ Real.exp (θ * x))
              (measurable_const_mul θ).exp k] with ω hω
            rw [hω]; exact ((hident k).comp (measurable_const_mul θ).exp).integral_eq.le) n
        have hlog_p : Real.log p ≤ (n : ℝ) * Real.log (∫ ω, Real.exp (θ * ℓ 0 ω) ∂P) := by
          rw [← Real.log_pow _ n]; exact Real.log_le_log hp_pos htail_θ
        rw [le_div_iff₀ hn_pos]; linarith
      calc p = Real.exp (Real.log p) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp (-a * n) := Real.exp_le_exp.mpr (by linarith [(le_div_iff₀ hn_pos).mp hsup_le])

private lemma sum_diff_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) * Real.exp (-a * n) ≤
      Real.exp a * (Nat.factorial m : ℝ) / a ^ m := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hint_exp (u v : ℝ) : IntervalIntegrable (fun x : ℝ ↦ x ^ (m - 1) * Real.exp (-a * x))
      volume u v :=
    ((continuous_pow (m - 1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable u v
  have hstep (n : ℕ) : (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) * Real.exp (-a * n) ≤
      Real.exp a * (m : ℝ) *
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (m - 1) * Real.exp (-a * x) := by
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1)) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (continuous_const.mul (continuous_pow (m - 1))).intervalIntegrable _ _
    have hpow_int : (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) =
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (m : ℝ) * x ^ (m - 1) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_pow m x) hint1).symm
    rw [hpow_int, ← intervalIntegral.integral_mul_const]
    refine (intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ n) (hint1.mul_const _)
      ((hint_exp _ _).const_mul (Real.exp a * (m : ℝ))) fun x hx ↦ ?_).trans_eq
        (intervalIntegral.integral_const_mul _ _)
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
    have hx1 : x ≤ (n : ℝ) + 1 := by simpa using hx.2
    have hexp_le : Real.exp (-a * (n : ℝ)) ≤ Real.exp a * Real.exp (-a * x) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    calc (m : ℝ) * x ^ (m - 1) * Real.exp (-a * (n : ℝ))
        ≤ (m : ℝ) * x ^ (m - 1) * (Real.exp a * Real.exp (-a * x)) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hx0 _))
      _ = Real.exp a * (m : ℝ) * (x ^ (m - 1) * Real.exp (-a * x)) := by ring
  have hsum_int :
      ∑ n ∈ Finset.range N,
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (m - 1) * Real.exp (-a * x) =
        ∫ x in (0 : ℝ)..(N : ℝ), x ^ (m - 1) * Real.exp (-a * x) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih,
        intervalIntegral.integral_add_adjacent_intervals (hint_exp _ _) (hint_exp _ _)]
  have hint_bd : ∫ x in (0 : ℝ)..(N : ℝ), x ^ (m - 1) * Real.exp (-a * x) ≤
      (Nat.factorial (m - 1) : ℝ) / a ^ ((m - 1) + 1) := by
    simpa only [neg_mul] using intervalIntegral_pow_mul_exp_neg_le (Nat.cast_nonneg N) ha
  have hfac : (m : ℝ) * (Nat.factorial (m - 1) : ℝ) = (Nat.factorial m : ℝ) := by
    conv_rhs => rw [← hm1, Nat.factorial_succ, Nat.cast_mul, hm1]
  have hfinal : Real.exp a * (m : ℝ) * ((Nat.factorial (m - 1) : ℝ) / a ^ ((m - 1) + 1)) =
      Real.exp a * (Nat.factorial m : ℝ) / a ^ m := by rw [hm1, ← hfac]; ring
  calc ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) * Real.exp (-a * n)
      ≤ ∑ n ∈ Finset.range N, Real.exp a * (m : ℝ) *
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (m - 1) * Real.exp (-a * x) :=
        Finset.sum_le_sum fun n _ ↦ hstep n
    _ = Real.exp a * (m : ℝ) * ∫ x in (0 : ℝ)..(N : ℝ), x ^ (m - 1) * Real.exp (-a * x) := by
        rw [← Finset.mul_sum, hsum_int]
    _ ≤ Real.exp a * (m : ℝ) * ((Nat.factorial (m - 1) : ℝ) / a ^ ((m - 1) + 1)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = Real.exp a * (Nat.factorial m : ℝ) / a ^ m := hfinal

private lemma toENNReal_pow_eq_tsum_lt {m : ℕ} (hm : 1 ≤ m) (t : WithTop ℕ) :
    (ENat.toENNReal t) ^ m = ∑' n : ℕ, {t' : WithTop ℕ | (n : WithTop ℕ) < t'}.indicator
      (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) t := by
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  cases t with
  | top =>
    have htop_lhs : (ENat.toENNReal (⊤ : WithTop ℕ)) ^ m = ⊤ := by
      change (ENat.toENNReal (⊤ : ENat)) ^ m = ⊤
      rw [ENat.toENNReal_top, ENNReal.top_pow hm_ne]
    rw [htop_lhs]
    have hle : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ {t' : WithTop ℕ | (n : WithTop ℕ) < t'}.indicator
        (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) ⊤ := fun n ↦ by
      have hlt : (n : WithTop ℕ) < ⊤ := WithTop.coe_lt_top n
      rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hlt)]
      exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self n) hm_ne)
    exact (top_unique ((by simp : (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞)).trans_le
      (tsum_le_tsum hle))).symm
  | coe k =>
    have htele : ∑ n ∈ Finset.range k, ((n + 1) ^ m - n ^ m) = k ^ m := by
      induction k with
      | zero => simp [zero_pow hm_ne]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel' (Nat.pow_le_pow_left (Nat.le_succ k) m)]
    have hcoe_lhs : (ENat.toENNReal (WithTop.some k : WithTop ℕ)) ^ m = (k ^ m : ℝ≥0∞) := by
      change (ENat.toENNReal (k : ENat)) ^ m = (k ^ m : ℝ≥0∞)
      rw [ENat.toENNReal_coe, ← Nat.cast_pow]
    have hmem_iff (n : ℕ) : (n : WithTop ℕ) < (WithTop.some k : WithTop ℕ) ↔ n < k :=
      WithTop.coe_lt_coe
    have hsum_eq : ∑ n ∈ Finset.range k, {t' : WithTop ℕ | (n : WithTop ℕ) < t'}.indicator
          (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) (WithTop.some k) =
        ∑ n ∈ Finset.range k, (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞) :=
      Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem
        (show (n : WithTop ℕ) < WithTop.some k from (hmem_iff n).mpr (Finset.mem_range.mp hn)) _
    rw [hcoe_lhs, tsum_eq_sum (s := Finset.range k) fun n hn ↦ Set.indicator_of_notMem
      (show ¬ (n : WithTop ℕ) < WithTop.some k from
        (hmem_iff n).not.mpr (Finset.mem_range.not.mp hn)) _, hsum_eq]
    exact_mod_cast htele.symm

private lemma lintegral_pow_le_of_measureReal_lt_le_exp {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {a : ℝ} (ha : 0 < a)
    (htail : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ Real.exp (-a * n))
    {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ ω, (ENat.toENNReal (τ ω)) ^ m ∂P ≤
      ENNReal.ofReal (Real.exp a * (Nat.factorial m : ℝ) / a ^ m) := by
  have hind (n : ℕ) : (fun ω ↦ {t' : WithTop ℕ | (n : WithTop ℕ) < t'}.indicator
        (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) (τ ω)) =
      {ω | (n : WithTop ℕ) < τ ω}.indicator (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) := by
    ext ω; by_cases hω : (n : WithTop ℕ) < τ ω <;> simp [hω]
  have hmeas (n : ℕ) : Measurable (fun ω ↦ {t' : WithTop ℕ | (n : WithTop ℕ) < t'}.indicator
      (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) (τ ω)) := by
    rw [hind n]; exact measurable_const.indicator (measurableSet_Ioi.preimage hτ)
  simp_rw [toENNReal_pow_eq_tsum_lt hm]
  rw [lintegral_tsum fun n ↦ (hmeas n).aemeasurable]
  have hterm (n : ℕ) :
      ∫⁻ ω, {t' : WithTop ℕ | (n : WithTop ℕ) < t'}.indicator
          (fun _ ↦ (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞)) (τ ω) ∂P ≤
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) * Real.exp (-a * n)) := by
    have hset : MeasurableSet {ω | (n : WithTop ℕ) < τ ω} := measurableSet_Ioi.preimage hτ
    rw [hind n, lintegral_indicator_const hset]
    have hcast : (((n + 1) ^ m - n ^ m : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m)) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ n) m),
        Nat.cast_pow, Nat.cast_pow]
    have hdiff_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) :=
      sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) m)
    rw [hcast, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      ← ENNReal.ofReal_mul hdiff_nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (htail n) hdiff_nn)
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) m))
    (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (sum_diff_pow_mul_exp_neg_le ha hm N)

private lemma ae_ne_top_of_measureReal_lt_le_exp {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {a : ℝ} (ha : 0 < a)
    (htail : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ Real.exp (-a * n)) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
  have h1 : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤ := by
    have hle := lintegral_pow_le_of_measureReal_lt_le_exp hτ ha htail (m := 1) le_rfl
    simp only [pow_one] at hle; exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_lt_top ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    hτ) h1] with ω hω htop
  exact hω.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)

private lemma lintegral_exp_mul_untopA_le_of_measureReal_lt_le_exp {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (h1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) {a : ℝ} (ha : 0 < a)
    (htail : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} ≤ Real.exp (-a * n))
    {θ : ℝ} (hθ : θ < a) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((τ ω).untopA : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp θ / (1 - Real.exp (θ - a))) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ)}
  have hEm (k : ℕ) : MeasurableSet (E k) := (measurableSet_singleton _).preimage hτ
  have hdisj : Pairwise (Disjoint on E) := fun _ _ hij ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (by
    simp only [E, Set.mem_ofPred_eq] at h1 h2
    exact Nat.succ.inj (WithTop.coe_inj.mp (h1.symm.trans h2)))
  have hUnion_ae : (fun ω : Ω ↦ ENNReal.ofReal (Real.exp (θ * ((τ ω).untopA : ℝ)))) =ᵐ[P]
      (⋃ k : ℕ, E k).indicator
        (fun ω ↦ ENNReal.ofReal (Real.exp (θ * ((τ ω).untopA : ℝ)))) := by
    filter_upwards [ae_ne_top_of_measureReal_lt_le_exp hτ ha htail] with ω hfin
    refine (Set.indicator_of_mem ?_
      (fun ω ↦ ENNReal.ofReal (Real.exp (θ * ((τ ω).untopA : ℝ))))).symm
    lift τ ω to ℕ using hfin with n hn
    have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp (hn ▸ h1 ω)
    have hsucc : ((n - 1 : ℕ) : WithTop ℕ) + 1 = (n : WithTop ℕ) := by
      conv_lhs => rhs; rw [← Nat.cast_one]
      rw [← Nat.cast_add, Nat.sub_add_cancel hn1]
    exact Set.mem_iUnion.mpr ⟨n - 1, by simp [E, ← hn, hsucc]⟩
  rw [lintegral_congr_ae hUnion_ae, lintegral_indicator (MeasurableSet.iUnion hEm),
    lintegral_iUnion hEm hdisj]
  have hterm (k : ℕ) :
      ∫⁻ ω in E k, ENNReal.ofReal (Real.exp (θ * ((τ ω).untopA : ℝ))) ∂P ≤
        ENNReal.ofReal (Real.exp θ) * (ENNReal.ofReal (Real.exp (θ - a))) ^ k := by
    have hcongr : Set.EqOn (fun ω ↦ ENNReal.ofReal (Real.exp (θ * ((τ ω).untopA : ℝ))))
        (fun _ ↦ ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ)))) (E k) := fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq] at hω; dsimp only; rw [hω]; rfl
    rw [setLIntegral_congr_fun (hEm k) hcongr, lintegral_const, Measure.restrict_apply_univ]
    have hEk_sub : E k ⊆ {ω | (k : WithTop ℕ) < τ ω} := fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq] at hω ⊢; rw [hω]
      exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)
    have hPEk : P (E k) ≤ ENNReal.ofReal (Real.exp (-a * k)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal
        ((measureReal_mono hEk_sub (measure_ne_top P _)).trans (htail k))
    have hexp_eq : Real.exp (θ * ((k + 1 : ℕ) : ℝ)) * Real.exp (-a * k) =
        Real.exp θ * (Real.exp (θ - a)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    calc ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ))) * P (E k)
        ≤ ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ))) * ENNReal.ofReal (Real.exp (-a * k)) :=
          by gcongr
      _ = ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) * Real.exp (-a * k)) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (Real.exp θ) * (ENNReal.ofReal (Real.exp (θ - a))) ^ k := by
          rw [hexp_eq, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine (tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hθ))),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, div_eq_mul_inv]

/-- **Geometric moment bound for `cusumFirstRegen`**: for every `m ≥ 1`,
`∫⁻ ω, (ENat.toENNReal (cusumFirstRegen ℓ ω)) ^ m ∂P ≤`
`ENNReal.ofReal (Real.exp a * m! / a ^ m)` where `a = cusumRegenRate (ℓ 0) P`. -/
theorem lintegral_cusumFirstRegen_pow_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : ℕ → Ω → ℝ}
    (hℓ_int : Integrable (ℓ 0) P) (hℓ_mean : ∫ ω, ℓ 0 ω ∂P < 0)
    (hℓ_exp_int : Integrable (fun ω ↦ Real.exp (ℓ 0 ω)) P)
    (hℓ_exp_le : ∫ ω, Real.exp (ℓ 0 ω) ∂P ≤ 1)
    (hindep : iIndepFun ℓ P) (hident : ∀ k, IdentDistrib (ℓ k) (ℓ 0) P P)
    (hℓ_meas : ∀ k, Measurable (ℓ k)) {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ ω, (ENat.toENNReal (cusumFirstRegen ℓ ω)) ^ m ∂P ≤
      ENNReal.ofReal (Real.exp (cusumRegenRate (ℓ 0) P) * (Nat.factorial m : ℝ) /
        (cusumRegenRate (ℓ 0) P) ^ m) :=
  lintegral_pow_le_of_measureReal_lt_le_exp (measurable_cusumFirstRegen hℓ_meas)
    (cusumRegenRate_pos_and_bddAbove hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le).1
    (measureReal_lt_cusumFirstRegen_le_exp
      hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le hindep hident hℓ_meas) hm

/-- **Exponential moment bound for `cusumFirstRegen`**: for all `θ < cusumRegenRate (ℓ 0) P`,
`∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((cusumFirstRegen ℓ ω).untopA : ℝ))) ∂P ≤`
`ENNReal.ofReal (Real.exp θ / (1 - Real.exp (θ - cusumRegenRate (ℓ 0) P)))`. -/
theorem lintegral_exp_cusumFirstRegen_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : ℕ → Ω → ℝ}
    (hℓ_int : Integrable (ℓ 0) P) (hℓ_mean : ∫ ω, ℓ 0 ω ∂P < 0)
    (hℓ_exp_int : Integrable (fun ω ↦ Real.exp (ℓ 0 ω)) P)
    (hℓ_exp_le : ∫ ω, Real.exp (ℓ 0 ω) ∂P ≤ 1)
    (hindep : iIndepFun ℓ P) (hident : ∀ k, IdentDistrib (ℓ k) (ℓ 0) P P)
    (hℓ_meas : ∀ k, Measurable (ℓ k)) {θ : ℝ} (hθ : θ < cusumRegenRate (ℓ 0) P) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((cusumFirstRegen ℓ ω).untopA : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp θ / (1 - Real.exp (θ - cusumRegenRate (ℓ 0) P))) :=
  lintegral_exp_mul_untopA_le_of_measureReal_lt_le_exp (measurable_cusumFirstRegen hℓ_meas)
    (one_le_cusumFirstRegen ℓ)
    (cusumRegenRate_pos_and_bddAbove hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le).1
    (measureReal_lt_cusumFirstRegen_le_exp
      hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le hindep hident hℓ_meas) hθ

/-- Under i.i.d. negative-drift LLR increments, `cusumFirstRegen ℓ` is `P`-a.e. finite. -/
theorem ae_ne_top_cusumFirstRegen_of_llr {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ : ℕ → Ω → ℝ}
    (hℓ_int : Integrable (ℓ 0) P) (hℓ_mean : ∫ ω, ℓ 0 ω ∂P < 0)
    (hℓ_exp_int : Integrable (fun ω ↦ Real.exp (ℓ 0 ω)) P)
    (hℓ_exp_le : ∫ ω, Real.exp (ℓ 0 ω) ∂P ≤ 1)
    (hindep : iIndepFun ℓ P) (hident : ∀ k, IdentDistrib (ℓ k) (ℓ 0) P P)
    (hℓ_meas : ∀ k, Measurable (ℓ k)) :
    ∀ᵐ ω ∂P, cusumFirstRegen ℓ ω ≠ ⊤ :=
  ae_ne_top_of_measureReal_lt_le_exp (measurable_cusumFirstRegen hℓ_meas)
    (cusumRegenRate_pos_and_bddAbove hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le).1
    (measureReal_lt_cusumFirstRegen_le_exp
      hℓ_int hℓ_mean hℓ_exp_int hℓ_exp_le hindep hident hℓ_meas)
end FirstRegenMoments
/-! ### Renewal age `ν - cusumLastReset Z ν` tail and exponential moment -/
section RenewalAge
variable {Ω : Type*}

/-- **Pathwise shifted CUSUM identity**: whenever `cusumProcess Z k ω = 0`,
`cusumProcess Z (k + m) ω = cusumProcess (fun j ω' ↦ Z (k + j) ω') m ω` for all `m : ℕ`. -/
theorem cusumProcess_add_of_eq_zero {Z : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hk : cusumProcess Z k ω = 0) (m : ℕ) :
    cusumProcess Z (k + m) ω = cusumProcess (fun j ω' ↦ Z (k + j) ω') m ω := by
  induction m with
  | zero => simp [hk]
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by ring, cusumProcess_succ, cusumProcess_succ, ih]

/-- **Event identity for `cusumLastReset`** at `k ≤ ν`: `{ω | cusumLastReset Z ν ω = k}` equals
`{ω | cusumProcess Z k ω = 0} ∩ {ω | (ν - k : WithTop ℕ) < cusumFirstRegen (Z (k + ·)) ω}`. -/
theorem setOf_cusumLastReset_eq (Z : ℕ → Ω → ℝ) {k ν : ℕ} (hk : k ≤ ν) :
    {ω | cusumLastReset Z ν ω = k} =
      {ω | cusumProcess Z k ω = 0} ∩
        {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen (fun j ω' ↦ Z (k + j) ω') ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [eq_comm, eq_cusumLastReset_iff, lt_cusumFirstRegen_iff_forall_pos_cusum]
  refine ⟨fun ⟨_, hk0, hpos⟩ ↦ ⟨hk0, fun m hm1 hm2 ↦ ?_⟩,
    fun ⟨hk0, hpos⟩ ↦ ⟨hk, hk0, fun j hj1 hj2 ↦ ?_⟩⟩
  · rw [← cusumProcess_add_of_eq_zero hk0 m]; exact hpos (k + m) (by omega) (by omega)
  · rw [← Nat.add_sub_of_le hj1.le, cusumProcess_add_of_eq_zero hk0 (j - k)]
    exact hpos (j - k) (by omega) (by omega)

private lemma measurable_blockSigma_cusumProcess {Z : ℕ → Ω → ℝ} {k n : ℕ} (hn : n ≤ k) :
    Measurable[TauCeti.Probability.blockSigma Z (Set.Iio k)] (cusumProcess Z n) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma Z (Set.Iio k)
  induction n with
  | zero =>
    rw [show cusumProcess Z 0 = fun _ ↦ 0 from funext (cusumProcess_zero Z)]; exact measurable_const
  | succ m ih =>
    have hm := ih (Nat.le_of_succ_le hn)
    have hZm : Measurable[TauCeti.Probability.blockSigma Z (Set.Iio k)] (Z m) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_of_succ_le hn)
    rw [show cusumProcess Z (m + 1) = fun ω ↦ max (cusumProcess Z m ω + Z m ω) 0 from
      funext (cusumProcess_succ Z m)]
    exact (hm.add hZm).max measurable_const

private lemma measurable_blockSigma_cusumFirstRegen_shift {Z : ℕ → Ω → ℝ} (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma Z (Set.Ici k)]
      (cusumFirstRegen (fun j ω' ↦ Z (k + j) ω')) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma Z (Set.Ici k)
  exact measurable_cusumFirstRegen fun j ↦ TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := Z) (Set.mem_Ici.mpr (Nat.le_add_right k j))

private lemma identDistrib_cusumFirstRegen_shift {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P) (k : ℕ) :
    IdentDistrib (cusumFirstRegen (fun j ω' ↦ Z (k + j) ω')) (cusumFirstRegen Z) P P := by
  let μ : Measure ℝ := P.map (Z 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).mpr inferInstance
  let evalZ : Ω → ℕ → ℝ := fun ω j ↦ Z j ω
  let evalShift : Ω → ℕ → ℝ := fun ω j ↦ Z (k + j) ω
  have hevalZ_meas : Measurable evalZ := measurable_pi_iff.mpr hZ
  have hevalS_meas : Measurable evalShift := measurable_pi_iff.mpr fun j ↦ hZ (k + j)
  have hlawZ : HasLaw evalZ (Measure.infinitePi fun _ ↦ μ) P := hindep.hasLaw_infinitePi
    (fun j ↦ ⟨(hZ j).aemeasurable, (hident j).map_eq⟩) hevalZ_meas.aemeasurable
  have hlawS : HasLaw evalShift (Measure.infinitePi fun _ ↦ μ) P :=
    (hindep.precomp (add_right_injective k)).hasLaw_infinitePi
      (fun j ↦ ⟨(hZ (k + j)).aemeasurable, (hident (k + j)).map_eq⟩) hevalS_meas.aemeasurable
  have hId_seq : IdentDistrib evalShift evalZ P P :=
    ⟨hevalS_meas.aemeasurable, hevalZ_meas.aemeasurable, hlawS.map_eq.trans hlawZ.map_eq.symm⟩
  let F : (ℕ → ℝ) → WithTop ℕ := cusumFirstRegen (fun j (y : ℕ → ℝ) ↦ y j)
  have hcusum_comp : ∀ (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω),
      cusumProcess Y n ω = cusumProcess (fun j (y : ℕ → ℝ) ↦ y j) n (fun j ↦ Y j ω) :=
    fun Y n ω ↦ by
      induction n with
      | zero => simp [cusumProcess_zero]
      | succ m ih => simp [cusumProcess_succ, ih]
  have hregen_comp : ∀ (Y : ℕ → Ω → ℝ) (ω : Ω), cusumFirstRegen Y ω = F (fun j ↦ Y j ω) :=
    fun Y ω ↦ by
      have hset : {i : ℕ | 1 ≤ i ∧ cusumProcess Y i ω ∈ ({0} : Set ℝ)} =
          {i : ℕ | 1 ≤ i ∧ cusumProcess (fun j (y : ℕ → ℝ) ↦ y j) i (fun j ↦ Y j ω) ∈
            ({0} : Set ℝ)} := by
        ext i; simp only [Set.mem_ofPred_eq, hcusum_comp Y i ω]
      have hcond : (∃ j, 1 ≤ j ∧ cusumProcess Y j ω ∈ ({0} : Set ℝ)) ↔
          (∃ j, 1 ≤ j ∧ cusumProcess (fun j (y : ℕ → ℝ) ↦ y j) j (fun j ↦ Y j ω) ∈
            ({0} : Set ℝ)) :=
        exists_congr fun j ↦ and_congr_right fun _ ↦ by rw [hcusum_comp Y j ω]
      simp only [F, cusumFirstRegen_def, hittingAfter_def, hset]
      split_ifs
      · rfl
      · exact absurd (hcond.mp ‹_›) ‹_›
      · exact absurd (hcond.mpr ‹_›) ‹_›
      · rfl
  rw [show cusumFirstRegen (fun j ω' ↦ Z (k + j) ω') = F ∘ evalShift from
      funext (hregen_comp (fun j ω' ↦ Z (k + j) ω')),
    show cusumFirstRegen Z = F ∘ evalZ from funext (hregen_comp Z)]
  exact hId_seq.comp (measurable_cusumFirstRegen measurable_pi_apply)

/-- **Renewal-age block independence bound**: for `k ≤ ν` and i.i.d. increments `Z`,
`P.real {ω | cusumLastReset Z ν ω = k} ≤`
`P.real {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen Z ω}`. -/
theorem measureReal_cusumLastReset_eq_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    {k ν : ℕ} (hk : k ≤ ν) :
    P.real {ω | cusumLastReset Z ν ω = k} ≤
      P.real {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen Z ω} := by
  let Zshift : ℕ → Ω → ℝ := fun j ω' ↦ Z (k + j) ω'
  have hind_blocks : IndepFun (cusumProcess Z k) (cusumFirstRegen Zshift) P :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma (S := Set.Iio k) (T := Set.Ici k)
      (Z := Z) (hindep.precomp Subtype.val_injective) (fun i _ ↦ hZ i)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2))
      (measurable_blockSigma_cusumProcess (le_rfl : k ≤ k))
      (measurable_blockSigma_cusumFirstRegen_shift k)
  have hmul : P ({ω | cusumProcess Z k ω = 0} ∩
        {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen Zshift ω}) =
      P {ω | cusumProcess Z k ω = 0} *
        P {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen Zshift ω} :=
    hind_blocks.measure_inter_preimage_eq_mul {0} (Set.Ioi ((ν - k : ℕ) : WithTop ℕ))
      (measurableSet_singleton 0) measurableSet_Ioi
  have hshift_eq : P {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen Zshift ω} =
      P {ω | ((ν - k : ℕ) : WithTop ℕ) < cusumFirstRegen Z ω} :=
    (identDistrib_cusumFirstRegen_shift hZ hindep hident k).measure_mem_eq measurableSet_Ioi
  rw [setOf_cusumLastReset_eq Z hk, measureReal_def, hmul, hshift_eq, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  exact mul_le_of_le_one_left measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ)

/-- **Exponential MGF bound for the renewal age `ν - cusumLastReset Z ν`**: if
`P.real {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ≤ Real.exp (-a * n)` for all `n : ℕ`, then
for every `θ < a`,
`∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))) ∂P ≤`
`ENNReal.ofReal ((1 - Real.exp (θ - a))⁻¹)`. -/
theorem lintegral_exp_sub_cusumLastReset_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {a : ℝ} (hZ : ∀ j, Measurable (Z j))
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (htail : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ≤ Real.exp (-a * n))
    (ν : ℕ) {θ : ℝ} (hθ : θ < a) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))) ∂P ≤
      ENNReal.ofReal ((1 - Real.exp (θ - a))⁻¹) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | cusumLastReset Z ν ω = k}
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_singleton k).preimage (measurable_cusumLastReset hZ ν)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (ν + 1))) E := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.symm.trans h2)
  have huniv : (⋃ k ∈ Finset.range (ν + 1), E k) = Set.univ := by
    ext ω
    simp only [E, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨cusumLastReset Z ν ω, Nat.lt_succ_of_le (cusumLastReset_le Z ν ω), rfl⟩
  rw [← setLIntegral_univ, ← huniv, lintegral_biUnion_finset hdisj (fun k _ ↦ hEm k)]
  have hstep : ∀ k ∈ Finset.range (ν + 1),
      ∫⁻ ω in E k, ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))) ∂P ≤
        (ENNReal.ofReal (Real.exp (θ - a))) ^ (ν - k) := fun k hk ↦ by
    have hkn : k ≤ ν := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hcongr : Set.EqOn
        (fun ω ↦ ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))))
        (fun _ ↦ ENNReal.ofReal (Real.exp (θ * ((ν - k : ℕ) : ℝ)))) (E k) := fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq] at hω; dsimp only; rw [hω]
    rw [setLIntegral_congr_fun (hEm k) hcongr, lintegral_const, Measure.restrict_apply_univ]
    have hPEk : P (E k) ≤ ENNReal.ofReal (Real.exp (-a * ((ν - k : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal
        ((measureReal_cusumLastReset_eq_le hZ hindep hident hkn).trans (htail (ν - k)))
    have hexp_eq : Real.exp (θ * ((ν - k : ℕ) : ℝ)) * Real.exp (-a * ((ν - k : ℕ) : ℝ)) =
        (Real.exp (θ - a)) ^ (ν - k) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc ENNReal.ofReal (Real.exp (θ * ((ν - k : ℕ) : ℝ))) * P (E k)
        ≤ ENNReal.ofReal (Real.exp (θ * ((ν - k : ℕ) : ℝ))) *
            ENNReal.ofReal (Real.exp (-a * ((ν - k : ℕ) : ℝ))) := by gcongr
      _ = ENNReal.ofReal (Real.exp (θ * ((ν - k : ℕ) : ℝ)) *
            Real.exp (-a * ((ν - k : ℕ) : ℝ))) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ = (ENNReal.ofReal (Real.exp (θ - a))) ^ (ν - k) := by
          rw [hexp_eq, ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine (Finset.sum_le_sum hstep).trans ?_
  have hsub : ∀ i ∈ Finset.range (ν + 1), ENNReal.ofReal (Real.exp (θ - a)) ^ (ν - i) =
      ENNReal.ofReal (Real.exp (θ - a)) ^ (ν + 1 - 1 - i) := fun _ _ ↦ by
    simp only [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hsub,
    Finset.sum_range_reflect (fun m ↦ (ENNReal.ofReal (Real.exp (θ - a))) ^ m) (ν + 1)]
  refine (sum_le_tsum (Finset.range (ν + 1))).trans_eq ?_
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hθ)))]

/-- **Exponential tail bound for the renewal age `ν - cusumLastReset Z ν`**: for `0 < θ < a` and
every `x : ℝ`, `P.real {ω | x ≤ ((ν - cusumLastReset Z ν ω : ℕ) : ℝ)} ≤`
`(1 - Real.exp (θ - a))⁻¹ * Real.exp (-θ * x)`. -/
theorem measureReal_le_sub_cusumLastReset_le {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {a : ℝ} (hZ : ∀ j, Measurable (Z j))
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (htail : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ≤ Real.exp (-a * n))
    (ν : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθa : θ < a) (x : ℝ) :
    P.real {ω | x ≤ ((ν - cusumLastReset Z ν ω : ℕ) : ℝ)} ≤
      (1 - Real.exp (θ - a))⁻¹ * Real.exp (-θ * x) := by
  let A : Set Ω := {ω | x ≤ ((ν - cusumLastReset Z ν ω : ℕ) : ℝ)}
  have hmarkov : ENNReal.ofReal (Real.exp (θ * x)) * P A ≤
      ENNReal.ofReal ((1 - Real.exp (θ - a))⁻¹) := calc
    ENNReal.ofReal (Real.exp (θ * x)) * P A
        = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (θ * x)) ∂P := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))) ∂P :=
          setLIntegral_mono_ae ((ENNReal.measurable_ofReal.comp ((measurable_of_countable
            (fun n : ℕ ↦ Real.exp (θ * ((ν - n : ℕ) : ℝ)))).comp
              (measurable_cusumLastReset hZ ν))).aemeasurable)
            (Eventually.of_forall fun ω hω ↦
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ0.le)))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))) ∂P :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal ((1 - Real.exp (θ - a))⁻¹) :=
          lintegral_exp_sub_cusumLastReset_le hZ hindep hident htail ν hθa
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (sub_neg.mpr hθa))).le)] at hreal
  calc P.real A = (Real.exp (θ * x) * P.real A) * Real.exp (-θ * x) := by
        rw [mul_assoc, mul_comm (P.real A), ← mul_assoc, ← Real.exp_add]; simp
    _ ≤ (1 - Real.exp (θ - a))⁻¹ * Real.exp (-θ * x) :=
        mul_le_mul_of_nonneg_right hreal (Real.exp_pos _).le
end RenewalAge
/-! ### Final regeneration time `cusumFinalReset` tails, positive-drift LLRs, and reset windows -/
section FinalResetAndLLR
variable {Ω : Type*}

/-- **Geometric tail decay of `cusumFinalReset Z`**: under i.i.d. increments with
`∫ ω, Real.exp (-θ * Z 0 ω) ∂P < 1` for some `θ > 0`, there exists `ρ ∈ [0, 1)` such that
`P.real {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} ≤ ρ ^ m / (1 - ρ)` for all `m : ℕ`. -/
theorem exists_geom_tail_cusumFinalReset {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ : ∀ k, Measurable (Z k))
    (hmgf : ∃ θ > 0, Integrable (fun ω ↦ Real.exp (-θ * Z 0 ω)) P ∧
      ∫ ω, Real.exp (-θ * Z 0 ω) ∂P < 1) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ m : ℕ,
      P.real {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} ≤ ρ ^ m / (1 - ρ) := by
  obtain ⟨θ, hθ_pos, hθ_int, hθ_lt1⟩ := hmgf
  let ρ : ℝ := ∫ ω, Real.exp (-θ * Z 0 ω) ∂P
  have hρ0 : 0 < ρ := mgf_pos hθ_int
  refine ⟨ρ, ⟨hρ0.le, hθ_lt1⟩, fun m ↦ ?_⟩
  have hstep (n : ℕ) : P {ω | cusumProcess Z n ω = 0} ≤ ENNReal.ofReal (ρ ^ n) := by
    have hsub : {ω | cusumProcess Z n ω = 0} ⊆
        {ω | (1 : ℝ) ≤ Real.exp (-θ * partialSumProcess Z n ω)} := fun ω hω ↦
      Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hθ_pos.le)
        (by rw [partialSumProcess_def]; exact (sum_range_le_cusumProcess Z n ω).trans hω.le))
    have hS_int : Integrable (fun ω ↦ Real.exp (-θ * partialSumProcess Z n ω)) P := by
      rw [show (fun ω ↦ Real.exp (-θ * partialSumProcess Z n ω)) =
          fun ω ↦ Real.exp ((-θ) * (∑ k ∈ Finset.range n, Z k) ω) by
        ext ω; simp [partialSumProcess_def]]
      exact hindep.integrable_exp_mul_sum hZ fun k _ ↦
        ((hident k).symm.comp (measurable_const_mul (-θ)).exp).integrable_snd hθ_int
    have hS_mgf : ∫ ω, Real.exp (-θ * partialSumProcess Z n ω) ∂P = ρ ^ n := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp [partialSumProcess_zero]
      · simpa [mgf, partialSumProcess_def, Finset.card_range, ρ] using
          mgf_sum_of_identDistrib hZ hindep (fun i _ j _ ↦ (hident i).trans (hident j).symm)
            (Finset.mem_range.mpr hn) (-θ)
    have hmarkov : P.real {ω | (1 : ℝ) ≤ Real.exp (-θ * partialSumProcess Z n ω)} ≤ ρ ^ n := by
      simpa only [one_mul, hS_mgf] using mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hS_int 1
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub (measure_ne_top P _)).trans hmarkov)
  have hunion : {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} =
      ⋃ k : ℕ, {ω | cusumProcess Z (m + k) ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, coe_le_cusumFinalReset_iff, Set.mem_iUnion]
    exact ⟨fun ⟨n, hmn, hn0⟩ ↦ ⟨n - m, by rwa [Nat.add_sub_of_le hmn]⟩,
      fun ⟨k, hk0⟩ ↦ ⟨m + k, Nat.le_add_right m k, hk0⟩⟩
  have hP_le : P {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} ≤ ENNReal.ofReal (ρ ^ m / (1 - ρ)) :=
    calc P {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω}
        = P (⋃ k : ℕ, {ω | cusumProcess Z (m + k) ω = 0}) := by rw [hunion]
      _ ≤ ∑' k : ℕ, P {ω | cusumProcess Z (m + k) ω = 0} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (ρ ^ (m + k)) := tsum_le_tsum fun k ↦ hstep (m + k)
      _ = ENNReal.ofReal (ρ ^ m) * ∑' k : ℕ, (ENNReal.ofReal ρ) ^ k := by
          simp_rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hρ0.le m), ENNReal.ofReal_pow hρ0.le]
          exact ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (ρ ^ m / (1 - ρ)) := by
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hρ0.le,
            ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hθ_lt1),
            ← ENNReal.ofReal_mul (pow_nonneg hρ0.le m), div_eq_mul_inv]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
  rwa [← measureReal_def,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hρ0.le m) (sub_pos.mpr hθ_lt1).le)] at hreal

/-- **Almost-sure finiteness of `cusumFinalReset Z`**: under i.i.d. increments with
`∫ ω, Real.exp (-θ * Z 0 ω) ∂P < 1` for some `θ > 0`, `cusumFinalReset Z ω ≠ ⊤` `P`-a.e. -/
theorem ae_ne_top_cusumFinalReset {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ : ∀ k, Measurable (Z k))
    (hmgf : ∃ θ > 0, Integrable (fun ω ↦ Real.exp (-θ * Z 0 ω)) P ∧
      ∫ ω, Real.exp (-θ * Z 0 ω) ∂P < 1) :
    ∀ᵐ ω ∂P, cusumFinalReset Z ω ≠ ⊤ := by
  obtain ⟨ρ, hρ, htail⟩ := exists_geom_tail_cusumFinalReset hindep hident hZ hmgf
  have htop_sub : ∀ m : ℕ, {ω | cusumFinalReset Z ω = ⊤} ⊆
      {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} := fun m ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; exact le_top
  have hgeom : Tendsto (fun m : ℕ ↦ ρ ^ m / (1 - ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).div_const (1 - ρ)
  have hnull_real : P.real {ω | cusumFinalReset Z ω = ⊤} = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hgeom (Eventually.of_forall fun m ↦
      (measureReal_mono (htop_sub m) (measure_ne_top P _)).trans (htail m)))
    measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hnull_real
  exact mem_ae_iff.mpr
    (by simpa [Set.compl_ofPred] using hnull_real.resolve_right (measure_ne_top P _))

/-- **Finite polynomial moments of `cusumFinalReset Z`**: under i.i.d. increments with
`∫ ω, Real.exp (-θ * Z 0 ω) ∂P < 1` for some `θ > 0`, `(((cusumFinalReset Z ω).untopA : ℕ) : ℝ) ^ p`
is `P`-integrable for every `p : ℕ`. -/
theorem integrable_untopA_cusumFinalReset_pow {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ : ∀ k, Measurable (Z k))
    (hmgf : ∃ θ > 0, Integrable (fun ω ↦ Real.exp (-θ * Z 0 ω)) P ∧
      ∫ ω, Real.exp (-θ * Z 0 ω) ∂P < 1) (p : ℕ) :
    Integrable (fun ω ↦ (((cusumFinalReset Z ω).untopA : ℕ) : ℝ) ^ p) P := by
  obtain ⟨ρ, hρ, htail⟩ := exists_geom_tail_cusumFinalReset hindep hident hZ hmgf
  have hae := ae_ne_top_cusumFinalReset hindep hident hZ hmgf
  have hτ_meas := measurable_cusumFinalReset hZ
  refine ⟨((measurable_from_nat.comp hτ_meas.untopA).pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
  let A : ℕ → Set Ω := fun j ↦ {ω | (j : WithTop ℕ) ≤ cusumFinalReset Z ω}
  have hA_meas (j : ℕ) : MeasurableSet (A j) := measurableSet_Ici.preimage hτ_meas
  let g : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ (A j).indicator (fun _ ↦ ENNReal.ofReal ((j : ℝ) ^ p)) ω
  have hdom : ∀ᵐ ω ∂P,
      ENNReal.ofReal ((((cusumFinalReset Z ω).untopA : ℕ) : ℝ) ^ p) ≤ ∑' j : ℕ, g j ω := by
    filter_upwards [hae] with ω hfin
    lift cusumFinalReset Z ω to ℕ using hfin with n hn
    have hmem : ω ∈ A n := by simp [A, ← hn]
    have huntop : (((n : WithTop ℕ).untopA : ℝ)) = (n : ℝ) := rfl
    calc ENNReal.ofReal ((((n : WithTop ℕ).untopA : ℝ)) ^ p)
        = g n ω := by simp [g, hmem, huntop]
      _ ≤ ∑' j : ℕ, g j ω := le_tsum (fun j ↦ g j ω) n
  have hsum_real : Summable (fun j : ℕ ↦ (j : ℝ) ^ p * (ρ ^ j / (1 - ρ))) := by
    have hnorm : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg hρ.1]; exact hρ.2
    simpa only [mul_assoc, div_eq_mul_inv] using
      (summable_pow_mul_geometric_of_norm_lt_one p hnorm).mul_right (1 - ρ)⁻¹
  calc ∫⁻ ω, ENNReal.ofReal ((((cusumFinalReset Z ω).untopA : ℕ) : ℝ) ^ p) ∂P
      ≤ ∑' j : ℕ, ∫⁻ ω, g j ω ∂P := (lintegral_mono_ae hdom).trans_eq
        (lintegral_tsum fun j ↦ (measurable_const.indicator (hA_meas j)).aemeasurable)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((j : ℝ) ^ p * (ρ ^ j / (1 - ρ))) := tsum_le_tsum fun j ↦ by
        rw [lintegral_indicator_const (hA_meas j),
          ← ENNReal.ofReal_toReal (measure_ne_top P (A j)), ← measureReal_def,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (htail j) (by positivity))
    _ < ⊤ := (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (by positivity)
        (div_nonneg (pow_nonneg hρ.1 j) (sub_pos.mpr hρ.2).le)) hsum_real).symm.trans_lt
        ENNReal.ofReal_lt_top

/-- If `X ∈ L¹(P)` and `exp (-X) ∈ L¹(P)` on a probability space, then `(max (-X ω) 0) ^ r` is
`P`-integrable for every `r ≥ 0`. -/
theorem integrable_rpow_max_neg_zero {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX_exp_int : Integrable (fun ω ↦ Real.exp (-X ω)) P)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ω ↦ (max (-X ω) 0) ^ r) P := by
  let N : ℕ := max 1 (Nat.ceil r)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (le_max_left 1 (Nat.ceil r) : 1 ≤ N)
  have hrN : r ≤ N := (Nat.le_ceil r).trans (by exact_mod_cast le_max_right 1 (Nat.ceil r))
  let C : ℝ := 1 + (N : ℝ) ^ N
  refine (((integrable_const 1).add hX_exp_int).const_mul C).mono'
    ((hX_int.aemeasurable.neg.sup aemeasurable_const).pow_const r).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  let u : ℝ := max (-X ω) 0
  have hu0 : 0 ≤ u := le_max_right _ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0 r)]
  have hexp_u : Real.exp u ≤ 1 + Real.exp (-X ω) := by
    rcases max_choice (-X ω) 0 with h | h
    · rw [show u = -X ω from h]; linarith
    · rw [show u = 0 from h, Real.exp_zero]; linarith [Real.exp_pos (-X ω)]
  have hu_pow : u ^ r ≤ 1 + (N : ℝ) ^ N * Real.exp u := by
    rcases le_or_gt u 1 with hu1 | hu1
    · linarith [Real.rpow_le_one hu0 hu1 hr,
        mul_nonneg (by positivity : 0 ≤ (N : ℝ) ^ N) (Real.exp_pos u).le]
    · have hN_le : u ^ r ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hrN
      have hpow_div : (u / N) ^ N ≤ (Real.exp (u / N)) ^ N :=
        pow_le_pow_left₀ (div_nonneg hu0 hN_pos.le) (by linarith [Real.add_one_le_exp (u / N)]) N
      rw [← Real.exp_nat_mul, mul_div_cancel₀ u hN_pos.ne', div_pow,
        div_le_iff₀ (pow_pos hN_pos N)] at hpow_div
      rw [Real.rpow_natCast] at hN_le; linarith [hN_le, hpow_div]
  calc u ^ r ≤ 1 + (N : ℝ) ^ N * Real.exp u := hu_pow
    _ ≤ 1 * (1 + Real.exp (-X ω)) + (N : ℝ) ^ N * (1 + Real.exp (-X ω)) := add_le_add
        (by linarith [Real.exp_pos (-X ω)]) (mul_le_mul_of_nonneg_left hexp_u (by positivity))
    _ = C * (1 + Real.exp (-X ω)) := by dsimp only [C]; ring

/-- **General LLR positive-drift one-sided MGF and negative-part moment lemma**: if `X ∈ L¹(P)`
satisfies `0 < ∫ X ∂P`, `exp (-X) ∈ L¹(P)`, and `∫ exp (-X) ∂P ≤ 1`, then there exists
`θ ∈ (0, 1)` with `exp (-θ * X) ∈ L¹(P)` and `∫ exp (-θ * X) ∂P < 1`, and `(max (-X) 0) ^ r` is
`P`-integrable for all `r ≥ 0`. -/
theorem exists_mgf_neg_lt_one_and_integrable_rpow_neg_part {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX_mean : 0 < ∫ ω, X ω ∂P)
    (hX_exp_int : Integrable (fun ω ↦ Real.exp (-X ω)) P)
    (hX_exp_le : ∫ ω, Real.exp (-X ω) ∂P ≤ 1) :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ Real.exp (-θ * X ω)) P ∧
      ∫ ω, Real.exp (-θ * X ω) ∂P < 1) ∧
      ∀ r : ℝ, 0 ≤ r → Integrable (fun ω ↦ (max (-X ω) 0) ^ r) P := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hneg_mean : ∫ ω, (-X ω) ∂P < 0 := by rw [integral_neg]; linarith
  obtain ⟨hθ_int, _, hθ_lt1⟩ := integrable_exp_mul_and_lt_one_of_neg_mean
    hX_int.neg hneg_mean hX_exp_int hX_exp_le hhalf
  have heq : (fun ω ↦ Real.exp ((1 / 2 : ℝ) * (-X) ω)) = fun ω ↦ Real.exp (-(1 / 2 : ℝ) * X ω) :=
    funext fun ω ↦ by simp [neg_mul]
  rw [heq] at hθ_int hθ_lt1
  exact ⟨⟨1 / 2, hhalf, hθ_int, hθ_lt1⟩,
    fun r hr ↦ integrable_rpow_max_neg_zero hX_int hX_exp_int hr⟩

/-- **Reset-window sum domination**: subtracting the pre-reset absolute partial sum from the full
sum is bounded above by the supremum of suffix sums over `[cusumLastReset Z n ω, n]`. -/
theorem sum_range_sub_sum_range_abs_cusumLastReset_le (Z W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range n, W j ω - ∑ j ∈ Finset.range (cusumLastReset Z n ω), |W j ω| ≤
      (Finset.Icc (cusumLastReset Z n ω) n).sup'
        ⟨n, Finset.mem_Icc.mpr ⟨cusumLastReset_le Z n ω, le_rfl⟩⟩
        (fun k ↦ ∑ j ∈ Finset.Ico k n, W j ω) := by
  let r := cusumLastReset Z n ω
  have hrn : r ≤ n := cusumLastReset_le Z n ω
  have hsplit := (Finset.sum_range_add_sum_Ico (fun j ↦ W j ω) hrn).symm
  have habs : ∑ j ∈ Finset.range r, W j ω ≤ ∑ j ∈ Finset.range r, |W j ω| :=
    Finset.sum_le_sum fun j _ ↦ le_abs_self (W j ω)
  have hle_sup := Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.Ico k n, W j ω)
    (Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩)
  linarith
end FinalResetAndLLR
/-! ### Nontrivial `[Nontrivial]` witness on `ℕ → Bool` -/
section Witness
private noncomputable def regenBernoulli (p q : ℝ≥0) : Measure Bool :=
  (p : ℝ≥0∞) • Measure.dirac true + (q : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_regenBernoulli {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (regenBernoulli p q) :=
  ⟨by simp [regenBernoulli, ← ENNReal.coe_add, hpq]⟩

private lemma integral_coord0_regenBernoulli {p q : ℝ≥0} (hpq : p + q = 1) (f : Bool → ℝ) :
    ∫ ω : ℕ → Bool, f (ω 0) ∂Measure.infinitePi (fun _ : ℕ ↦ regenBernoulli p q) =
      (p : ℝ) * f true + (q : ℝ) * f false := by
  let ν := regenBernoulli p q
  let _ := isProbabilityMeasure_regenBernoulli hpq
  have heq : ∫ ω : ℕ → Bool, f (ω 0) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) = ∫ b, f b ∂ν := by
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0]
    exact (integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
  dsimp only [ν] at heq
  rw [heq, regenBernoulli,
    integral_add_measure (Integrable.of_finite.smul_measure ENNReal.coe_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]

private lemma identDistrib_coord_regenBernoulli (ν : Measure Bool) [IsProbabilityMeasure ν]
    (g : Bool → ℝ) (hg : Measurable g) (k : ℕ) :
    IdentDistrib (fun ω : ℕ → Bool ↦ g (ω k)) (fun ω : ℕ → Bool ↦ g (ω 0))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (IdentDistrib.mk (measurable_pi_apply k).aemeasurable (measurable_pi_apply 0).aemeasurable
    ((Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k).trans
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0).symm)).comp hg

private lemma exists_paths_cusum_regeneration :
    ∃ ω₁ ω₂ ω₃ : ℕ → Bool,
      let Z : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if ω k then Real.log 3 else -Real.log 3
      cusumFirstRegen Z ω₁ = 1 ∧ cusumFirstRegen Z ω₂ = 2 ∧ cusumFirstRegen Z ω₃ = ⊤ ∧
      cusumLastReset Z 1 ω₂ = 0 ∧ cusumLastReset Z 2 ω₂ = 2 ∧
      cusumFinalReset Z ω₃ = 0 ∧ cusumFinalReset Z ω₁ = ⊤ := by
  let gZ (b : Bool) : ℝ := if b then Real.log 3 else -Real.log 3
  let Z (k : ℕ) (ω : ℕ → Bool) : ℝ := gZ (ω k)
  let ω₁ : ℕ → Bool := fun _ ↦ false
  let ω₂ : ℕ → Bool := fun k ↦ decide (k = 0)
  let ω₃ : ℕ → Bool := fun _ ↦ true
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hW1_all (k : ℕ) : cusumProcess Z k ω₁ = 0 := by
    induction k with
    | zero => exact cusumProcess_zero Z ω₁
    | succ k ih => rw [cusumProcess_succ, ih, zero_add]; simp [Z, gZ, ω₁]; linarith
  have hW2_1 : cusumProcess Z 1 ω₂ = Real.log 3 := by
    rw [cusumProcess_succ, cusumProcess_zero, zero_add]; simp [Z, gZ, ω₂, max_eq_left hlog3_pos.le]
  have hW2_2 : cusumProcess Z 2 ω₂ = 0 := by rw [cusumProcess_succ, hW2_1]; simp [Z, gZ, ω₂]
  have hW3_all (k : ℕ) : cusumProcess Z k ω₃ = k * Real.log 3 := by
    induction k with
    | zero => simp [cusumProcess_zero]
    | succ k ih =>
      rw [cusumProcess_succ, ih]; simp only [Z, gZ, ω₃, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [max_eq_left (by positivity : 0 ≤ (k : ℝ) * Real.log 3 + Real.log 3)]; ring
  have hη2 : cusumFirstRegen Z ω₂ = 2 := by
    refine le_antisymm (cusumFirstRegen_le_iff.mpr ⟨2, ⟨by omega, le_rfl⟩, hW2_2⟩) ?_
    by_contra! hlt; lift cusumFirstRegen Z ω₂ to ℕ using ne_top_of_lt hlt with k hk
    have hle1 : cusumFirstRegen Z ω₂ ≤ ((1 : ℕ) : WithTop ℕ) := by
      rw [← hk]; exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt))
    obtain ⟨j, hj, hj0⟩ := cusumFirstRegen_le_iff.mp hle1
    have hj1 : j = 1 := le_antisymm (Set.mem_Icc.mp hj).2 (Set.mem_Icc.mp hj).1
    rw [hj1, hW2_1] at hj0; linarith
  have hR2_1 : cusumLastReset Z 1 ω₂ = 0 := by
    symm; rw [eq_cusumLastReset_iff]
    refine ⟨Nat.zero_le 1, cusumProcess_zero Z ω₂, fun j hj1 hj2 ↦ ?_⟩
    have hj : j = 1 := by omega
    rw [hj, hW2_1]; exact hlog3_pos
  have hRinf3 : cusumFinalReset Z ω₃ = 0 := by
    refine le_antisymm ?_ (coe_le_cusumFinalReset_iff.mpr ⟨0, le_rfl, cusumProcess_zero Z ω₃⟩)
    by_contra! hgt
    have h1 : ((1 : ℕ) : WithTop ℕ) ≤ cusumFinalReset Z ω₃ := by
      cases hval : cusumFinalReset Z ω₃ with
      | top => exact le_top
      | coe k => rw [hval] at hgt; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hgt)
    obtain ⟨n, hn1, hn0⟩ := coe_le_cusumFinalReset_iff.mp h1
    rw [hW3_all n] at hn0; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; nlinarith
  have hRinf1 : cusumFinalReset Z ω₁ = ⊤ := by
    rw [eq_top_iff]; by_contra! hne
    cases hval : cusumFinalReset Z ω₁ with
    | top => rw [hval] at hne; exact lt_irrefl _ hne
    | coe k =>
      have hle := (coe_le_cusumFinalReset_iff (m := k + 1)).mpr ⟨k + 1, le_rfl, hW1_all (k + 1)⟩
      rw [hval] at hle; have hlt_k : k + 1 ≤ k := Nat.cast_le.mp hle; omega
  exact ⟨ω₁, ω₂, ω₃, le_antisymm (cusumFirstRegen_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hW1_all 1⟩)
    (one_le_cusumFirstRegen Z ω₁), hη2,
    cusumFirstRegen_eq_top_iff.mpr fun n _ ↦ by rw [hW3_all n]; positivity,
    hR2_1, (eq_cusumLastReset_iff.mpr ⟨le_rfl, hW2_2, fun j hj1 hj2 ↦
      absurd (hj1.trans_le hj2) (lt_irrefl _)⟩).symm, hRinf3, hRinf1⟩

/-- **Nontrivial infinite-horizon Bernoulli witness** on `ℕ → Bool`: using symmetric log-likelihood
increments `Z k ω = ± Real.log 3` under pre-change i.i.d. `Bernoulli(1/4)` law `P₀` and
post-change i.i.d. `Bernoulli(3/4)` law `P₁`, exercises `cusumFirstRegen` (taking values `1`, `2`,
and `⊤`), `cusumLastReset` (values `0` and `2`), `cusumFinalReset` (values `0` and `⊤`), strict
positivity of `cusumRegenRate`, the exponential tail and renewal-age MGF bounds under `P₀`, and the
one-sided MGF bound, negative-part power integrability, geometric tail, almost-sure finiteness, and
all polynomial moments of `cusumFinalReset` under `P₁`. -/
theorem exists_nontrivial_cusum_regeneration_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (P₀ P₁ : Measure (ℕ → Bool)) (Z : ℕ → (ℕ → Bool) → ℝ),
        IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        (∀ k, Measurable (Z k)) ∧
        iIndepFun Z P₀ ∧ (∀ k, IdentDistrib (Z k) (Z 0) P₀ P₀) ∧
        iIndepFun Z P₁ ∧ (∀ k, IdentDistrib (Z k) (Z 0) P₁ P₁) ∧
        (∃ ω₁ ω₂ ω₃ : ℕ → Bool,
          cusumFirstRegen Z ω₁ = 1 ∧ cusumFirstRegen Z ω₂ = 2 ∧ cusumFirstRegen Z ω₃ = ⊤ ∧
          cusumLastReset Z 1 ω₂ = 0 ∧ cusumLastReset Z 2 ω₂ = 2 ∧
          cusumFinalReset Z ω₃ = 0 ∧ cusumFinalReset Z ω₁ = ⊤) ∧
        0 < cusumRegenRate (Z 0) P₀ ∧
        (∀ n : ℕ, P₀.real {ω | (n : WithTop ℕ) < cusumFirstRegen Z ω} ≤
          Real.exp (-(cusumRegenRate (Z 0) P₀) * n)) ∧
        (∀ᵐ ω ∂P₀, cusumFirstRegen Z ω ≠ ⊤) ∧
        (∀ (ν : ℕ) {θ : ℝ}, θ < cusumRegenRate (Z 0) P₀ →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((ν - cusumLastReset Z ν ω : ℕ) : ℝ))) ∂P₀ ≤
            ENNReal.ofReal ((1 - Real.exp (θ - cusumRegenRate (Z 0) P₀))⁻¹)) ∧
        (∃ θ ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω ↦ Real.exp (-θ * Z 0 ω)) P₁ ∧
          ∫ ω, Real.exp (-θ * Z 0 ω) ∂P₁ < 1) ∧
        (∀ r : ℝ, 0 ≤ r → Integrable (fun ω ↦ (max (-Z 0 ω) 0) ^ r) P₁) ∧
        (∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ m : ℕ,
          P₁.real {ω | (m : WithTop ℕ) ≤ cusumFinalReset Z ω} ≤ ρ ^ m / (1 - ρ)) ∧
        (∀ᵐ ω ∂P₁, cusumFinalReset Z ω ≠ ⊤) ∧
        (∀ p : ℕ, Integrable (fun ω ↦ (((cusumFinalReset Z ω).untopA : ℕ) : ℝ) ^ p) P₁) := by
  have hpq₀ : (1 / 4 : ℝ≥0) + 3 / 4 = 1 := by ext; norm_num
  have hpq₁ : (3 / 4 : ℝ≥0) + 1 / 4 = 1 := by ext; norm_num
  let ν₀ := regenBernoulli (1 / 4) (3 / 4)
  let ν₁ := regenBernoulli (3 / 4) (1 / 4)
  let _ := isProbabilityMeasure_regenBernoulli hpq₀
  let _ := isProbabilityMeasure_regenBernoulli hpq₁
  let P₀ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν₀)
  let P₁ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν₁)
  let gZ (b : Bool) : ℝ := if b then Real.log 3 else -Real.log 3
  have hgZ_meas : Measurable gZ := Measurable.of_discrete
  let Z (k : ℕ) (ω : ℕ → Bool) : ℝ := gZ (ω k)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ hgZ_meas.comp (measurable_pi_apply k)
  have hindep₀ : iIndepFun Z P₀ := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₀) (fun _ ↦ hgZ_meas)
  have hindep₁ : iIndepFun Z P₁ := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₁) (fun _ ↦ hgZ_meas)
  have hident₀ := identDistrib_coord_regenBernoulli ν₀ gZ hgZ_meas
  have hident₁ := identDistrib_coord_regenBernoulli ν₁ gZ hgZ_meas
  have hint_bool (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (f : Bool → ℝ) :
      Integrable (fun ω : ℕ → Bool ↦ f (ω 0)) μ :=
    Integrable.of_bound ((Measurable.of_discrete.comp (measurable_pi_apply 0)).aestronglyMeasurable)
      (max ‖f true‖ ‖f false‖) (Eventually.of_forall fun ω ↦ by cases ω 0 <;> simp)
  have hmean₀ : ∫ ω, Z 0 ω ∂P₀ < 0 := by
    rw [show ∫ ω, Z 0 ω ∂P₀ = ∫ ω, gZ (ω 0) ∂P₀ from rfl, integral_coord0_regenBernoulli hpq₀ gZ]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    simp [gZ]; linarith
  have hexp_le₀ : ∫ ω, Real.exp (Z 0 ω) ∂P₀ ≤ 1 := by
    rw [show ∫ ω, Real.exp (Z 0 ω) ∂P₀ = ∫ ω, Real.exp (gZ (ω 0)) ∂P₀ from rfl,
      integral_coord0_regenBernoulli hpq₀ (fun b ↦ Real.exp (gZ b))]
    simp [gZ, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 3)]; norm_num
  have hmean₁ : 0 < ∫ ω, Z 0 ω ∂P₁ := by
    rw [show ∫ ω, Z 0 ω ∂P₁ = ∫ ω, gZ (ω 0) ∂P₁ from rfl, integral_coord0_regenBernoulli hpq₁ gZ]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    simp [gZ]; linarith
  have hexp_le₁ : ∫ ω, Real.exp (-Z 0 ω) ∂P₁ ≤ 1 := by
    rw [show ∫ ω, Real.exp (-Z 0 ω) ∂P₁ = ∫ ω, Real.exp (-gZ (ω 0)) ∂P₁ from rfl,
      integral_coord0_regenBernoulli hpq₁ (fun b ↦ Real.exp (-gZ b))]
    simp [gZ, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 3)]; norm_num
  obtain ⟨hmgf₁, hrpow₁⟩ := exists_mgf_neg_lt_one_and_integrable_rpow_neg_part
    (hint_bool P₁ gZ) hmean₁ (hint_bool P₁ (fun b ↦ Real.exp (-gZ b))) hexp_le₁
  have hmgf₁' : ∃ θ > 0, Integrable (fun ω ↦ Real.exp (-θ * Z 0 ω)) P₁ ∧
      ∫ ω, Real.exp (-θ * Z 0 ω) ∂P₁ < 1 := let ⟨θ, hθ, h1, h2⟩ := hmgf₁; ⟨θ, hθ.1, h1, h2⟩
  have htail₀ := measureReal_lt_cusumFirstRegen_le_exp
    (hint_bool P₀ gZ) hmean₀ (hint_bool P₀ (fun b ↦ Real.exp (gZ b))) hexp_le₀ hindep₀ hident₀
    hZ_meas
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P₀, P₁, Z, inferInstance, inferInstance, hZ_meas, hindep₀, hident₀, hindep₁, hident₁,
    exists_paths_cusum_regeneration,
    (cusumRegenRate_pos_and_bddAbove (hint_bool P₀ gZ) hmean₀
      (hint_bool P₀ (fun b ↦ Real.exp (gZ b))) hexp_le₀).1, htail₀,
    ae_ne_top_cusumFirstRegen_of_llr (hint_bool P₀ gZ) hmean₀
      (hint_bool P₀ (fun b ↦ Real.exp (gZ b))) hexp_le₀ hindep₀ hident₀ hZ_meas,
    fun ν {_} hθ ↦ lintegral_exp_sub_cusumLastReset_le hZ_meas hindep₀ hident₀ htail₀ ν hθ,
    hmgf₁, hrpow₁, exists_geom_tail_cusumFinalReset hindep₁ hident₁ hZ_meas hmgf₁',
    ae_ne_top_cusumFinalReset hindep₁ hident₁ hZ_meas hmgf₁',
    integrable_untopA_cusumFinalReset_pow hindep₁ hident₁ hZ_meas hmgf₁'⟩
end Witness
end ProbabilityTheory
