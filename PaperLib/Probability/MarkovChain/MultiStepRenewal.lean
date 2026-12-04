/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.MultiStepSplitting

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Multi-Step Nummelin Regeneration: Tail-Strip Renewal and Spaced Blocks

Strong Markov renewal and spaced-block independence for the `m`-step Nummelin split Markov chain
(`ProbabilityTheory.multiSplitKernel`) on `(Fin m → S) × Bool` (`1 ≤ m`) when `κ ^ m` satisfies
small-set minorization on a countably generated measurable space `(S, 𝒮)`
(Nummelin 1978, 1984; Meyn–Tweedie 2009; Adamczak 2008):

1. **Skeleton minorization reduction**:
   `ProbabilityTheory.IsAccessibleSmallSetMinorized.delta_le_one`
   and `ProbabilityTheory.isAccessibleSmallSetMinorized_pow` reduce `m`-step accessible small-set
   minorization of `κ` to `1`-step accessible small-set minorization of `κ ^ m`.
2. **Tail-strip factorization and multi-step block sums**: `ProbabilityTheory.multiSplitTailStrip`
   collapses `V 0` to `blockProj hm (V 0)` while keeping `shift _ V`, with canonical section
   `ProbabilityTheory.multiSplitTailLift`. `ProbabilityTheory.multiSplitBlockSum` sums `m`
   flattened state evaluations per split block and matches interior flattened intervals via
   `ProbabilityTheory.sum_Ico_flattenBlock_eq_multiSplitBlockSum`.
3. **Strong Markov renewal and spaced i.i.d. blocks**:
   `ProbabilityTheory.markovChainLaw_multiSplitKernel_map_tailStrip_eq`,
   `ProbabilityTheory.markovChainLaw_multiSplitKernel_restrict_map_tailStrip_postRegen`,
   `ProbabilityTheory.hasLaw_multiSplit_regenBlock`, and mutual independence of spaced blocks
   `σ i + 2 ≤ σ (i + 1)` (`ProbabilityTheory.iIndepFun_multiSplit_regenBlock_spaced`, with
   even/odd specializations).

Kac's regenerative integration formula and Foster–Lyapunov drift moments for `multiSplitKernel` are
developed in `PaperLib.Probability.MarkovChain.MultiStepKac`.

## Main declarations

* `ProbabilityTheory.IsAccessibleSmallSetMinorized.delta_le_one`,
  `ProbabilityTheory.isAccessibleSmallSetMinorized_pow`.
* `ProbabilityTheory.multiSplitTailStrip`, `ProbabilityTheory.multiSplitTailLift`,
  `ProbabilityTheory.multiSplitBlockSum`,
  `ProbabilityTheory.multiSplitBlockSum_comp_tailLift_strip`,
  `ProbabilityTheory.abs_multiSplitBlockSum_le`,
  `ProbabilityTheory.sum_Ico_flattenBlock_eq_multiSplitBlockSum`.
* `ProbabilityTheory.isStoppingTime_splitRegenTime`,
  `ProbabilityTheory.measurableSet_preimage_multiSplitBlockSum_stopping`,
  `ProbabilityTheory.measurableSet_preimage_postRegen_splitVisit_add_two`.
* `ProbabilityTheory.markovChainLaw_multiSplitKernel_map_tailStrip_eq`,
  `ProbabilityTheory.markovChainLaw_multiSplitKernel_restrict_map_tailStrip_postRegen`,
  `ProbabilityTheory.hasLaw_multiSplit_regenBlock`,
  `ProbabilityTheory.iIndepFun_multiSplit_regenBlock_spaced`,
  `ProbabilityTheory.iIndepFun_multiSplit_regenBlock_even`,
  `ProbabilityTheory.iIndepFun_multiSplit_regenBlock_odd`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Accessible Small-Set Helpers -/

section AccessiblePow

/-- Under accessible small-set minorization `IsAccessibleSmallSetMinorized κ m C δ ν` of a Markov
kernel `κ`, `ν` being a probability measure forces `S` nonempty, accessibility yields `C.Nonempty`,
and hence `δ ≤ 1`. -/
theorem IsAccessibleSmallSetMinorized.delta_le_one
    {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {m : ℕ} {C : Set S}
    {δ : ℝ} {ν : Measure S} (hacc : IsAccessibleSmallSetMinorized κ m C δ ν) : δ ≤ 1 := by
  have := hacc.isProbabilityMeasure
  have hneS : Nonempty S := by
    by_contra h
    have hu := measure_univ (μ := ν)
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at hu
    exact zero_ne_one hu
  obtain ⟨k, hk⟩ := hacc.accessible hneS.some
  have hCne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hk
    exact lt_irrefl 0 hk
  exact hacc.smallSetDoeblin.eps_le_one hCne

/-- Reduction of `m`-step accessible small-set minorization for `κ` to `1`-step accessible
small-set minorization for the skeleton kernel `κ ^ m`. -/
theorem isAccessibleSmallSetMinorized_pow {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {m : ℕ} {C : Set S} {δ : ℝ} {ν : Measure S}
    (hacc : IsAccessibleSmallSetMinorized κ m C δ ν) :
    IsAccessibleSmallSetMinorized (κ ^ m) 1 C δ ν := by
  refine ⟨zero_lt_one, hacc.delta_pos, hacc.measurableSet, ?_, fun x ↦ ?_⟩
  · rw [pow_one]; exact hacc.smallSetDoeblin
  · obtain ⟨n, hn⟩ := hacc.accessible x
    refine ⟨n, ?_⟩
    rwa [mul_one, ← pow_mul, mul_comm m n]

end AccessiblePow

/-! ### 2. Tail-Strip Renewal, Multi-Step Block Sums, and Spaced i.i.d. Blocks -/

section TailStripAndBlocks
variable {S : Type*}

private abbrev blockHit (S : Type*) (m : ℕ) : (ℕ → (Fin m → S) × Bool) → WithTop ℕ :=
  hittingAfter (fun n (v : ℕ → (Fin m → S) × Bool) ↦ (v n).2) {true} 0

/-- If two `α × Bool` and `β × Bool` trajectories agree pointwise on their boolean flags, their
`k`-th atom visit times coincide. -/
theorem splitVisit_eq_of_snd_eq {α β : Type*} (k : ℕ)
    {V : ℕ → α × Bool} {W : ℕ → β × Bool} (hsnd : ∀ q : ℕ, (V q).2 = (W q).2) :
    splitVisit (S := α) k V = splitVisit (S := β) k W := by
  simp only [splitVisit_def]
  apply WithTop.eq_of_forall_le_coe_iff; intro n
  simp only [← Nat.cast_withTop, successiveVisit_le_iff]
  rw [show (fun i : ℕ ↦ (V i).2) = fun i : ℕ ↦ (W i).2 from funext hsnd]

/-- `splitRegenTime w` coincides with `splitVisit 0 w + 1`. -/
theorem splitRegenTime_eq_splitVisit_zero_add_one {α : Type*} (w : ℕ → α × Bool) :
    splitRegenTime (S := α) w = splitVisit (S := α) 0 w + 1 := by
  rw [splitRegenTime_def, splitVisit_def, successiveVisit_zero]

/-- If two trajectories agree pointwise on their boolean flags, their first regeneration times
coincide. -/
theorem splitRegenTime_eq_of_snd_eq {α β : Type*}
    {V : ℕ → α × Bool} {W : ℕ → β × Bool} (hsnd : ∀ q : ℕ, (V q).2 = (W q).2) :
    splitRegenTime (S := α) V = splitRegenTime (S := β) W := by
  rw [splitRegenTime_eq_splitVisit_zero_add_one, splitRegenTime_eq_splitVisit_zero_add_one,
    splitVisit_eq_of_snd_eq 0 hsnd]

/-- Shifting an `α × Bool` trajectory by `q` translates `hittingAfter (·.2) {true} p` by `q`. -/
theorem hittingAfter_snd_true_add {α : Type*} (w : ℕ → α × Bool) (p q : ℕ) :
    hittingAfter (fun i (v : ℕ → α × Bool) ↦ (v i).2) {true} (p + q) w =
      hittingAfter (fun i (v : ℕ → α × Bool) ↦ (v i).2) {true} p
        ((shift (α × Bool))^[q] w) + (q : WithTop ℕ) := by
  apply WithTop.eq_of_forall_le_coe_iff; intro N
  rw [Nat.cast_withTop]
  constructor
  · intro hle
    obtain ⟨i, ⟨hi1, hi2⟩, htr⟩ := hittingAfter_le_iff.mp hle
    have hqN : q ≤ N := by omega
    have hh : hittingAfter (fun i (v : ℕ → α × Bool) ↦ (v i).2) {true} p
        ((shift (α × Bool))^[q] w) ≤ WithTop.some (N - q) :=
      hittingAfter_le_iff.mpr ⟨i - q, ⟨by omega, Nat.sub_le_sub_right hi2 q⟩, by
        simpa only [shift_iterate_apply, Nat.sub_add_cancel (by omega : q ≤ i)] using htr⟩
    have hEq : WithTop.some (N - q) + WithTop.some q = WithTop.some N := by
      rw [← WithTop.coe_add, Nat.sub_add_cancel hqN]
    exact (add_le_add hh le_rfl).trans_eq hEq
  · intro hle
    have hf' : hittingAfter (fun i (v : ℕ → α × Bool) ↦ (v i).2) {true} p
        ((shift (α × Bool))^[q] w) ≠ ⊤ := fun ht' ↦ by
      rw [ht', WithTop.top_add] at hle; exact WithTop.top_ne_coe (top_le_iff.mp hle).symm
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hf'
    have hvN : v + q ≤ N := by
      rw [← hv, ← WithTop.coe_add] at hle
      exact WithTop.coe_le_coe.mp hle
    obtain ⟨i, ⟨hi1, hi2⟩, htr⟩ := hittingAfter_le_iff.mp (le_of_eq hv.symm)
    exact hittingAfter_le_iff.mpr ⟨i + q, ⟨by omega, by omega⟩, by
      simpa only [shift_iterate_apply] using htr⟩

/-- When `splitVisit k w = r₀`, adding `r₀` to `splitRegenTime (nummelinPostRegen k w)` equals
`splitVisit (k + 1) w`. -/
theorem splitRegenTime_nummelinPostRegen_add_eq {α : Type*} {k r₀ : ℕ} {w : ℕ → α × Bool}
    (hr₀ : splitVisit (S := α) k w = (r₀ : WithTop ℕ)) :
    splitRegenTime (nummelinPostRegen k w) + (r₀ : WithTop ℕ) =
      splitVisit (S := α) (k + 1) w := by
  have hsv0 : successiveVisit (fun i (v : ℕ → α × Bool) ↦ (v i).2) true k w =
      (r₀ : WithTop ℕ) := by rwa [← splitVisit_def]
  have h1 : splitVisit (S := α) (k + 1) w =
      hittingAfter (fun i (v : ℕ → α × Bool) ↦ (v i).2) {true} (0 + (r₀ + 1)) w := by
    rw [zero_add, splitVisit_def, successiveVisit_succ_eq_hittingAfter hsv0]
  have hadd : ((r₀ + 1 : ℕ) : WithTop ℕ) = (1 : WithTop ℕ) + (r₀ : WithTop ℕ) := by
    exact_mod_cast (by omega : r₀ + 1 = 1 + r₀)
  rw [h1, hittingAfter_snd_true_add, ← nummelinPostRegen_eq_shift_of_eq hr₀, hadd, ← add_assoc,
    ← splitRegenTime_def]

/-- Tail-strip projection retaining `(blockLast hm (V 0).1, (V 0).2)` and the shifted trajectory
`shift ((Fin m → S) × Bool) V` (`q ↦ V (q + 1)`). -/
@[expose] def multiSplitTailStrip {m : ℕ} (hm : 0 < m) (V : ℕ → (Fin m → S) × Bool) :
    (S × Bool) × (ℕ → (Fin m → S) × Bool) :=
  (blockProj hm (V 0), shift ((Fin m → S) × Bool) V)

/-- Definitional expansion of `ProbabilityTheory.multiSplitTailStrip`. -/
theorem multiSplitTailStrip_def {m : ℕ} (hm : 0 < m) (V : ℕ → (Fin m → S) × Bool) :
    multiSplitTailStrip hm V = (blockProj hm (V 0), shift ((Fin m → S) × Bool) V) := rfl

@[simp, grind =] theorem multiSplitTailStrip_fst {m : ℕ} (hm : 0 < m)
    (V : ℕ → (Fin m → S) × Bool) : (multiSplitTailStrip hm V).1 = blockProj hm (V 0) := rfl

@[simp, grind =] theorem multiSplitTailStrip_snd {m : ℕ} (hm : 0 < m)
    (V : ℕ → (Fin m → S) × Bool) :
    (multiSplitTailStrip hm V).2 = shift ((Fin m → S) × Bool) V := rfl

/-- Canonical section of `multiSplitTailStrip hm`: lifts `(q, W)` back to `ℕ → (Fin m → S) × Bool`
by filling the initial `m - 1` discarded coordinates with `constBlock m q.1`. -/
@[expose] def multiSplitTailLift (m : ℕ) (z : (S × Bool) × (ℕ → (Fin m → S) × Bool)) :
    ℕ → (Fin m → S) × Bool
  | 0 => (constBlock m z.1.1, z.1.2)
  | q + 1 => z.2 q

/-- Definitional expansion of `ProbabilityTheory.multiSplitTailLift`. -/
theorem multiSplitTailLift_def (m : ℕ) (z : (S × Bool) × (ℕ → (Fin m → S) × Bool)) :
    multiSplitTailLift m z = fun q ↦ match q with
      | 0 => (constBlock m z.1.1, z.1.2)
      | q + 1 => z.2 q := rfl

@[simp, grind =] theorem multiSplitTailLift_zero (m : ℕ)
    (z : (S × Bool) × (ℕ → (Fin m → S) × Bool)) :
    multiSplitTailLift m z 0 = (constBlock m z.1.1, z.1.2) := rfl

@[simp, grind =] theorem multiSplitTailLift_succ (m : ℕ)
    (z : (S × Bool) × (ℕ → (Fin m → S) × Bool)) (q : ℕ) :
    multiSplitTailLift m z (q + 1) = z.2 q := rfl

@[simp, grind =] theorem multiSplitTailStrip_comp_tailLift {m : ℕ} (hm : 0 < m)
    (z : (S × Bool) × (ℕ → (Fin m → S) × Bool)) :
    multiSplitTailStrip hm (multiSplitTailLift m z) = z :=
  Prod.ext (Prod.ext (blockLast_constBlock hm z.1.1) rfl) rfl

/-- **Pre-regeneration multi-step block sum functional**: sums `m` consecutive flattened state
evaluations per block up to `splitRegenTime V`, depending on `V` solely through
`multiSplitTailStrip hm V`. -/
@[expose] def multiSplitBlockSum {m : ℕ} (hm : 0 < m) (f : S → ℝ)
    (V : ℕ → (Fin m → S) × Bool) : ℝ :=
  ∑ q ∈ Finset.range ((splitRegenTime V).untopD 0),
    (f (blockLast hm (V q).1) +
      ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩))

/-- Definitional expansion of `ProbabilityTheory.multiSplitBlockSum`. -/
theorem multiSplitBlockSum_def {m : ℕ} (hm : 0 < m) (f : S → ℝ) (V : ℕ → (Fin m → S) × Bool) :
    multiSplitBlockSum hm f V = ∑ q ∈ Finset.range ((splitRegenTime V).untopD 0),
      (f (blockLast hm (V q).1) +
        ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)) := rfl

@[simp, grind =] theorem multiSplitBlockSum_zero {m : ℕ} (hm : 0 < m)
    (V : ℕ → (Fin m → S) × Bool) : multiSplitBlockSum hm (0 : S → ℝ) V = 0 := by
  simp [multiSplitBlockSum_def]

/-- Composing `multiSplitTailLift m ∘ multiSplitTailStrip hm` preserves every `splitVisit k`. -/
@[simp, grind =] theorem splitVisit_comp_tailLift_strip {m : ℕ} (hm : 0 < m) (k : ℕ)
    (V : ℕ → (Fin m → S) × Bool) :
    splitVisit (S := Fin m → S) k (multiSplitTailLift m (multiSplitTailStrip hm V)) =
      splitVisit (S := Fin m → S) k V :=
  splitVisit_eq_of_snd_eq k fun q ↦ by cases q <;> rfl

/-- `multiSplitBlockSum hm f` factors strictly through `multiSplitTailStrip hm`. -/
theorem multiSplitBlockSum_comp_tailLift_strip {m : ℕ} (hm : 0 < m) (f : S → ℝ)
    (V : ℕ → (Fin m → S) × Bool) :
    multiSplitBlockSum hm f (multiSplitTailLift m (multiSplitTailStrip hm V)) =
      multiSplitBlockSum hm f V := by
  have hreg : splitRegenTime (multiSplitTailLift m (multiSplitTailStrip hm V)) =
      splitRegenTime V :=
    splitRegenTime_eq_of_snd_eq fun q ↦ by cases q <;> rfl
  have hlast (q : ℕ) :
      blockLast hm (multiSplitTailLift m (multiSplitTailStrip hm V) q).1 =
        blockLast hm (V q).1 := by
    cases q with
    | zero => exact blockLast_constBlock hm _
    | succ q => rfl
  simp only [multiSplitBlockSum_def, hreg]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hlast q]
  rfl

/-- Pointwise bound on `|multiSplitBlockSum hm f V|` in terms of `m`, `a`, and
`(splitRegenTime V).untopD 0`. -/
theorem abs_multiSplitBlockSum_le {m : ℕ} (hm : 0 < m) {f : S → ℝ} {a : ℝ}
    (hbdd : ∀ x, |f x| ≤ a) (V : ℕ → (Fin m → S) × Bool) :
    |multiSplitBlockSum hm f V| ≤ (m : ℝ) * a * (((splitRegenTime V).untopD 0 : ℕ) : ℝ) := by
  rw [multiSplitBlockSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep (q : ℕ) : |f (blockLast hm (V q).1) +
      ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)| ≤ (m : ℝ) * a := by
    have h1 := hbdd (blockLast hm (V q).1)
    have h2 : |∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)| ≤
        ((m - 1 : ℕ) : ℝ) * a :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ hbdd _).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hm1 : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (by omega : 1 + (m - 1) = m)
    calc |f (blockLast hm (V q).1) +
            ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)|
        ≤ |f (blockLast hm (V q).1)| +
            |∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)| :=
          abs_add_le _ _
      _ ≤ a + ((m - 1 : ℕ) : ℝ) * a := add_le_add h1 h2
      _ = (1 + ((m - 1 : ℕ) : ℝ)) * a := by ring
      _ = (m : ℝ) * a := by rw [hm1]
  refine (Finset.sum_le_sum fun q _ ↦ hstep q).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Pointwise identification of an interior block sum on flattened trajectories `flattenBlock hm V`
with `nummelinRegenBlock (multiSplitBlockSum hm f) k V`. -/
theorem sum_Ico_flattenBlock_eq_multiSplitBlockSum {m : ℕ} (hm : 0 < m) (f : S → ℝ) {k : ℕ}
    {V : ℕ → (Fin m → S) × Bool} {r₀ r₁ : ℕ}
    (hr₀ : splitVisit (S := Fin m → S) k V = (r₀ : WithTop ℕ))
    (hr₁ : splitVisit (S := Fin m → S) (k + 1) V = (r₁ : WithTop ℕ)) :
    ∑ i ∈ Finset.Ico (m * (r₀ + 1) + m - 1) (m * (r₁ + 1) + m - 1), f (flattenBlock hm V i) =
      nummelinRegenBlock (multiSplitBlockSum hm f) k V := by
  have hr₀' : splitVisit (S := Fin m → S) k V = WithTop.some r₀ := by
    simpa only [Nat.cast_withTop] using hr₀
  have hr₁' : splitVisit (S := Fin m → S) (k + 1) V = WithTop.some r₁ := by
    simpa only [Nat.cast_withTop] using hr₁
  have hlt : r₀ < r₁ := WithTop.coe_lt_coe.mp <| by
    rw [← hr₀', ← hr₁', splitVisit_def, splitVisit_def]
    exact successiveVisit_lt_succ (by rw [← splitVisit_def, hr₀']; exact WithTop.coe_ne_top)
  have hpost : nummelinPostRegen k V = (shift ((Fin m → S) × Bool))^[r₀ + 1] V :=
    nummelinPostRegen_eq_shift_of_eq hr₀
  have hlen : (splitRegenTime (nummelinPostRegen k V)).untopD 0 = r₁ - r₀ := by
    have hsum := splitRegenTime_nummelinPostRegen_add_eq hr₀
    rw [hr₁', Nat.cast_withTop] at hsum
    have hne : splitRegenTime (nummelinPostRegen k V) ≠ ⊤ := fun ht' ↦ by
      rw [ht', WithTop.top_add] at hsum; exact WithTop.coe_ne_top hsum.symm
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hs, ← WithTop.coe_add] at hsum
    have hs_eq : s + r₀ = r₁ := WithTop.coe_eq_coe.mp hsum
    rw [← hs, WithTop.untopD_coe]; omega
  rw [nummelinRegenBlock_def, multiSplitBlockSum_def, hlen, hpost]
  have hL : ∀ L : ℕ,
      ∑ i ∈ Finset.Ico (m * (r₀ + 1) + m - 1) (m * (r₀ + 1 + L) + m - 1),
          f (flattenBlock hm V i) =
        ∑ q ∈ Finset.range L,
          (f (blockLast hm (((shift ((Fin m → S) × Bool))^[r₀ + 1] V q).1)) +
            ∑ l : Fin (m - 1),
              f ((((shift ((Fin m → S) × Bool))^[r₀ + 1] V (q + 1)).1)
                ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)) := by
    intro L; induction L with
    | zero => simp
    | succ L ih =>
      set q := r₀ + 1 + L
      have ha_le_b : m * (r₀ + 1) + m - 1 ≤ m * q + m - 1 := by
        have hmul : m * (r₀ + 1) ≤ m * q := Nat.mul_le_mul_left m (Nat.le_add_right _ L)
        omega
      have hb_le_c : m * q + m - 1 ≤ m * (q + 1) + m - 1 := by
        rw [Nat.mul_succ]; omega
      have hico_len : m * (q + 1) + m - 1 - (m * q + m - 1) = (m - 1) + 1 := by
        rw [Nat.mul_succ]; omega
      rw [show r₀ + 1 + (L + 1) = q + 1 by omega,
        ← Finset.sum_Ico_consecutive _ ha_le_b hb_le_c, ih, Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_Ico_eq_sum_range, hico_len, Finset.sum_range_succ', add_comm]
      simp only [add_zero, shift_iterate_apply]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_bij
          (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin (m - 1)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun l _ ↦ ⟨l.1, Finset.mem_range.mpr l.isLt, rfl⟩) fun k hk ↦ ?_)
      · have h0 : m * q + m - 1 = q * m + (m - 1) := by rw [Nat.mul_comm m q]; omega
        rw [h0, show L + (r₀ + 1) = q by omega]
        simpa [blockLast_def] using
          congrArg f (flattenBlock_mul_add hm V q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      · have hk_lt : k < m - 1 := Finset.mem_range.mp hk
        have hk_eq : m * q + m - 1 + (k + 1) = (q + 1) * m + k := by
          rw [Nat.succ_mul, Nat.mul_comm m q]; omega
        rw [hk_eq, show L + 1 + (r₀ + 1) = q + 1 by omega]
        exact congrArg f (flattenBlock_mul_add hm V (q + 1) ⟨k, Nat.lt_of_lt_pred hk_lt⟩)
  have hL_spec := hL (r₁ - r₀)
  rwa [show r₀ + 1 + (r₁ - r₀) = r₁ + 1 by omega] at hL_spec

section MeasurableTail
variable [MeasurableSpace S]

/-- Measurability of `multiSplitTailStrip hm`. -/
@[fun_prop] theorem measurable_multiSplitTailStrip {m : ℕ} (hm : 0 < m) :
    Measurable (multiSplitTailStrip (S := S) hm) :=
  ((measurable_blockProj hm).comp (measurable_pi_apply 0)).prodMk measurable_shift

/-- Measurability of `multiSplitTailLift m`. -/
@[fun_prop] theorem measurable_multiSplitTailLift (m : ℕ) :
    Measurable (multiSplitTailLift (S := S) m) := by
  refine measurable_pi_iff.mpr fun q ↦ ?_
  cases q with
  | zero =>
    exact ((measurable_constBlock m).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
  | succ q => exact (measurable_pi_apply q).comp measurable_snd

/-- Measurability of `multiSplitBlockSum hm f` whenever `f` is measurable. -/
@[fun_prop] theorem measurable_multiSplitBlockSum {m : ℕ} (hm : 0 < m) {f : S → ℝ}
    (hf : Measurable f) : Measurable (multiSplitBlockSum hm f) := by
  have hm_len : Measurable fun V : ℕ → (Fin m → S) × Bool ↦ (splitRegenTime V).untopD 0 :=
    (measurable_of_countable (f := fun t : WithTop ℕ ↦ t.untopD 0)).comp measurable_splitRegenTime
  intro B hB
  have hpre : multiSplitBlockSum hm f ⁻¹' B =
      ⋃ r : ℕ, ({V : ℕ → (Fin m → S) × Bool | (splitRegenTime V).untopD 0 = r} ∩
        (fun V ↦ ∑ q ∈ Finset.range r, (f (blockLast hm (V q).1) +
          ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩))) ⁻¹' B) := by
    ext V; simp [multiSplitBlockSum_def]
  rw [hpre]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.inter
    ((measurableSet_singleton r).preimage hm_len) (hB.preimage ?_)
  exact Finset.measurable_sum _ fun q _ ↦
    (hf.comp ((measurable_blockLast hm).comp (measurable_fst.comp (measurable_pi_apply q)))).add
      (Finset.measurable_sum _ fun l _ ↦
        hf.comp ((measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply (q + 1)))))

/-- `splitRegenTime` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_splitRegenTime {m : ℕ} :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool))
      (splitRegenTime (S := Fin m → S)) := by
  intro n
  cases n with
  | zero =>
    have hempty : {V : ℕ → (Fin m → S) × Bool | splitRegenTime V ≤ WithTop.some 0} = ∅ := by
      ext V; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      change (0 : WithTop ℕ) < blockHit S m V + 1
      cases blockHit S m V with
      | top => simp
      | coe r => exact WithTop.coe_lt_coe.mpr (Nat.succ_pos r)
    rw [hempty]; exact @MeasurableSet.empty _ (Filtration.piLE 0)
  | succ n =>
    have hEq : {V : ℕ → (Fin m → S) × Bool | splitRegenTime V ≤ WithTop.some (n + 1)} =
        {V | blockHit S m V ≤ WithTop.some n} := by
      ext V; simp only [mem_ofPred_eq]
      change blockHit S m V + 1 ≤ WithTop.some (n + 1) ↔ blockHit S m V ≤ WithTop.some n
      cases blockHit S m V with
      | top => simp
      | coe r =>
        change WithTop.some (r + 1) ≤ WithTop.some (n + 1) ↔
          WithTop.some r ≤ WithTop.some n
        exact ⟨fun h ↦ WithTop.coe_le_coe.mpr (Nat.le_of_succ_le_succ (WithTop.coe_le_coe.mp h)),
          fun h ↦ WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp h))⟩
    rw [hEq]
    exact Filtration.mono _ (Nat.le_succ n) _
      ((adapted_snd_piLE (S := Fin m → S).isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton true)).measurableSet_le n)

/-- `multiSplitBlockSum hm f` is measurable with respect to the stopping-time σ-algebra
`ℱ_{splitRegenTime}`. -/
theorem measurableSet_preimage_multiSplitBlockSum_stopping {m : ℕ} (hm : 0 < m) {f : S → ℝ}
    (hf : Measurable f) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet[(isStoppingTime_splitRegenTime (S := S) (m := m)).measurableSpace]
      (multiSplitBlockSum hm f ⁻¹' B) := by
  have hH := isStoppingTime_splitRegenTime (S := S) (m := m)
  have hHit := adapted_snd_piLE (S := Fin m → S).isStoppingTime_hittingAfter (n := 0)
    (measurableSet_singleton true)
  have hiSup_eq :
      (⨆ t, Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) t) = MeasurableSpace.pi :=
    le_antisymm (iSup_le (Filtration.le _)) (iSup_le fun n ↦
      MeasurableSpace.comap_le_iff_le_map.mpr fun _ hs ↦ le_iSup
        (Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool)) n _
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) n hs))
  rw [IsStoppingTime.measurableSet, hiSup_eq]
  refine ⟨hB.preimage (measurable_multiSplitBlockSum hm hf), fun n ↦ ?_⟩
  have hdecomp : multiSplitBlockSum hm f ⁻¹' B ∩ {V | splitRegenTime V ≤ (n : WithTop ℕ)} =
      ⋃ r ∈ Finset.range n,
        ({V | blockHit S m V = (r : WithTop ℕ)} ∩
          (fun V ↦ ∑ q ∈ Finset.range (r + 1), (f (blockLast hm (V q).1) +
            ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩))) ⁻¹' B) := by
    ext V; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hVB, hle⟩
      have hne : blockHit S m V ≠ ⊤ := fun htop ↦ by
        have htop' : splitRegenTime V = ⊤ := by
          change blockHit S m V + 1 = ⊤; rw [htop]; rfl
        rw [htop'] at hle; exact WithTop.top_ne_coe (top_le_iff.mp hle).symm
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hreg : splitRegenTime V = ((r + 1 : ℕ) : WithTop ℕ) := by
        change blockHit S m V + 1 = _; rw [← hr]; rfl
      have hrn : r < n := by
        rw [hreg] at hle; exact Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hle)
      have hlen : (splitRegenTime V).untopD 0 = r + 1 := by rw [hreg]; rfl
      refine ⟨r, hrn, hr.symm, ?_⟩
      simpa [multiSplitBlockSum_def, hlen] using hVB
    · rintro ⟨r, hrn, hr, hVB⟩
      have hreg : splitRegenTime V = ((r + 1 : ℕ) : WithTop ℕ) := by
        change blockHit S m V + 1 = _; rw [hr]; rfl
      have hlen : (splitRegenTime V).untopD 0 = r + 1 := by rw [hreg]; rfl
      refine ⟨?_, hreg ▸ WithTop.coe_le_coe.mpr hrn⟩
      simpa [multiSplitBlockSum_def, hlen] using hVB
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) n]
    (multiSplitBlockSum hm f ⁻¹' B ∩ {V | splitRegenTime V ≤ (n : WithTop ℕ)})
  rw [hdecomp]
  refine Finset.measurableSet_biUnion _ fun r hr ↦ MeasurableSet.inter
    (Filtration.mono _ (Finset.mem_range.mp hr).le _ (hHit.measurableSet_eq_of_countable r)) ?_
  have hrn := Finset.mem_range.mp hr
  have hsum_m : @Measurable (ℕ → (Fin m → S) × Bool) ℝ
      (Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) n) inferInstance
      (fun V ↦ ∑ q ∈ Finset.range (r + 1), (f (blockLast hm (V q).1) +
        ∑ l : Fin (m - 1), f ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩))) :=
    Finset.measurable_sum _ fun q hq ↦
      have hq1 : q + 1 ≤ n := by have := Finset.mem_range.mp hq; omega
      have hm_at (t : ℕ) (ht : t ≤ n) :
          @Measurable (ℕ → (Fin m → S) × Bool) ((Fin m → S) × Bool)
            (Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) n) inferInstance
            (fun V ↦ V t) :=
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) t).mono
          (Filtration.mono _ ht) le_rfl
      (hf.comp ((measurable_blockLast hm).comp (measurable_fst.comp (hm_at q (by omega))))).add
        (Finset.measurable_sum _ fun l _ ↦
          hf.comp ((measurable_pi_apply _).comp (measurable_fst.comp (hm_at (q + 1) hq1))))
  exact hsum_m hB

/-- Any `ℱ_{splitRegenTime}`-measurable event shifts via `nummelinPostRegen k` into
`ℱ_{splitVisit (k + 2)}`, enabling mutual independence of spaced blocks `σ i + 2 ≤ σ (i + 1)`. -/
theorem measurableSet_preimage_postRegen_splitVisit_add_two {m k : ℕ}
    {G : Set (ℕ → (Fin m → S) × Bool)}
    (hG : MeasurableSet[(isStoppingTime_splitRegenTime (S := S) (m := m)).measurableSpace] G) :
    MeasurableSet[(isStoppingTime_splitVisit (S := Fin m → S) (k + 2)).measurableSpace]
      (nummelinPostRegen k ⁻¹' G) := by
  have hH := isStoppingTime_splitRegenTime (S := S) (m := m)
  have hτk := isStoppingTime_splitVisit (S := Fin m → S) k
  have hτk2 := isStoppingTime_splitVisit (S := Fin m → S) (k + 2)
  have hiSup_eq :
      (⨆ t, Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) t) = MeasurableSpace.pi :=
    le_antisymm (iSup_le (Filtration.le _)) (iSup_le fun n ↦
      MeasurableSpace.comap_le_iff_le_map.mpr fun _ hs ↦ le_iSup
        (Filtration.piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool)) n _
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ (Fin m → S) × Bool) n hs))
  rw [IsStoppingTime.measurableSet, hiSup_eq]
  refine ⟨(hH.measurableSpace_le _ hG).preimage (measurable_nummelinPostRegen k), fun n ↦ ?_⟩
  have hdecomp :
      nummelinPostRegen k ⁻¹' G ∩ {V | splitVisit (S := Fin m → S) (k + 2) V ≤ (n : WithTop ℕ)} =
        (⋃ j ∈ Finset.range n, ({V | splitVisit (S := Fin m → S) k V = (j : WithTop ℕ)} ∩
          ((shift ((Fin m → S) × Bool))^[j + 1] ⁻¹'
            (G ∩ {W | splitRegenTime W ≤ ((n - (j + 1) : ℕ) : WithTop ℕ)})))) ∩
          {V | splitVisit (S := Fin m → S) (k + 2) V ≤ (n : WithTop ℕ)} := by
    ext V; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hVG, hle2⟩
      have hfin1 : splitVisit (S := Fin m → S) (k + 1) V ≠ ⊤ :=
        ne_top_of_le_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hle2)
          (successiveVisit_monotone _ true V (Nat.le_succ (k + 1)))
      have hfin0 : splitVisit (S := Fin m → S) k V ≠ ⊤ :=
        ne_top_of_le_ne_top hfin1 (successiveVisit_monotone _ true V (Nat.le_succ k))
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hfin0
      obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp hfin1
      have hjr₁ : j < r₁ := WithTop.coe_lt_coe.mp <| by
        rw [hj, hr₁, splitVisit_def, splitVisit_def]; exact successiveVisit_lt_succ hfin0
      have hr₁n : r₁ < n := WithTop.coe_lt_coe.mp <|
        lt_of_lt_of_le (by rw [hr₁, splitVisit_def]; exact successiveVisit_lt_succ hfin1) hle2
      have hjn : j < n := lt_trans hjr₁ hr₁n
      refine ⟨⟨j, hjn, hj.symm, (nummelinPostRegen_eq_shift_of_eq hj.symm) ▸ hVG, ?_⟩, hle2⟩
      have hsum := splitRegenTime_nummelinPostRegen_add_eq hj.symm
      rw [← hr₁] at hsum
      have hne : splitRegenTime (nummelinPostRegen k V) ≠ ⊤ := fun ht' ↦ by
        rw [ht', WithTop.top_add] at hsum; exact WithTop.top_ne_coe hsum
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hne
      have hu' : (u : WithTop ℕ) = splitRegenTime (nummelinPostRegen k V) := by
        simpa only [Nat.cast_withTop] using hu
      have hsum' : splitRegenTime (nummelinPostRegen k V) + (j : WithTop ℕ) = (r₁ : WithTop ℕ) := by
        simpa only [← Nat.cast_withTop] using hsum
      rw [← hu', ← Nat.cast_add] at hsum'
      have hu_eq : u + j = r₁ := Nat.cast_inj.mp hsum'
      rw [nummelinPostRegen_eq_shift_of_eq hj.symm] at hu'
      rw [← hu']
      exact Nat.cast_le.mpr (by omega)
    · rintro ⟨⟨j, _, hj, hVG, _⟩, hle2⟩
      exact ⟨(nummelinPostRegen_eq_shift_of_eq hj).symm ▸ hVG, hle2⟩
  have hmeas_union : MeasurableSet[Filtration.piLE n]
      (⋃ j ∈ Finset.range n, ({V | splitVisit (S := Fin m → S) k V = (j : WithTop ℕ)} ∩
        ((shift ((Fin m → S) × Bool))^[j + 1] ⁻¹'
          (G ∩ {W | splitRegenTime W ≤ ((n - (j + 1) : ℕ) : WithTop ℕ)})))) := by
    refine Finset.measurableSet_biUnion _ fun j hj ↦ MeasurableSet.inter
      (Filtration.mono _ (Finset.mem_range.mp hj).le _ (hτk.measurableSet_eq_of_countable j)) ?_
    have hjn := Finset.mem_range.mp hj
    have hGm := ((hH.measurableSet G).mp hG).2 (n - (j + 1))
    rw [Filtration.piLE_eq_comap_prefix] at hGm ⊢
    obtain ⟨B, hB, hBeq⟩ := hGm
    let proj : (Fin (n + 1) → (Fin m → S) × Bool) →
        (Fin (n - (j + 1) + 1) → (Fin m → S) × Bool) :=
      fun w i ↦ w ⟨i.1 + (j + 1), by omega⟩
    refine ⟨proj ⁻¹' B, hB.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), ?_⟩
    have hpre_eq : (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' (proj ⁻¹' B) =
        (shift ((Fin m → S) × Bool))^[j + 1] ⁻¹'
          ((fun x (i : Fin (n - (j + 1) + 1)) ↦ x i.1) ⁻¹' B) := by
      ext V; simp only [mem_preimage, proj, shift_iterate_apply]
    exact hpre_eq.trans (congrArg _ hBeq)
  exact hdecomp.symm ▸ (hmeas_union.inter (hτk2.measurableSet_le n))

end MeasurableTail

section TailStripStrongMarkov
variable {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
  (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m)
  {C : Set S} (hC : MeasurableSet C) {δ : ℝ} {ν : Measure S}
  [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]

/-- **`multiSplitTailStrip` law depends only on the `blockProj` marginal**: if two finite initial
laws `η₁, η₂` have the same `blockProj hm` pushforward, then the laws of `multiSplitTailStrip hm`
under `markovChainLaw η₁ Ksplit` and `markovChainLaw η₂ Ksplit` agree identically. -/
theorem markovChainLaw_multiSplitKernel_map_tailStrip_eq
    (η₁ η₂ : Measure ((Fin m → S) × Bool)) [IsFiniteMeasure η₁] [IsFiniteMeasure η₂]
    (hproj : η₁.map (blockProj hm) = η₂.map (blockProj hm)) :
    (markovChainLaw η₁ (multiSplitKernel κ hm hC δ ν)).map (multiSplitTailStrip hm) =
      (markovChainLaw η₂ (multiSplitKernel κ hm hC δ ν)).map (multiSplitTailStrip hm) := by
  set Ksplit := multiSplitKernel κ hm hC δ ν
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  let H : Set (Fin 2 → (Fin m → S) × Bool) := {w | w 0 ∈ blockProj hm ⁻¹' A}
  have hH : MeasurableSet H :=
    (hA.preimage (measurable_blockProj hm)).preimage (measurable_pi_apply 0)
  have hstep (η : Measure ((Fin m → S) × Bool)) [IsFiniteMeasure η] :
      (markovChainLaw η Ksplit).map (multiSplitTailStrip hm) (A ×ˢ B) =
        markovChainLaw (((markovChainLaw η Ksplit).restrict
          ((fun V (i : Fin 2) ↦ V i.1) ⁻¹' H)).map fun V ↦ V 1) Ksplit B := by
    rw [Measure.map_apply (measurable_multiSplitTailStrip hm) (hA.prod hB),
      show multiSplitTailStrip hm ⁻¹' (A ×ˢ B) =
          (shift ((Fin m → S) × Bool)) ⁻¹' B ∩ (fun V (i : Fin 2) ↦ V i.1) ⁻¹' H by
        ext V; simp [multiSplitTailStrip_def, H, and_comm],
      ← Measure.restrict_apply (hB.preimage measurable_shift),
      ← Measure.map_apply measurable_shift hB,
      show shift ((Fin m → S) × Bool) = (shift ((Fin m → S) × Bool))^[1] from rfl,
      Measure.markovChainLaw_restrict_map_shift_iterate η Ksplit 1 hH]
  have hbase_eq :
      ((markovChainLaw η₁ Ksplit).restrict ((fun V (i : Fin 2) ↦ V i.1) ⁻¹' H)).map
          (fun V ↦ V 1) =
        ((markovChainLaw η₂ Ksplit).restrict ((fun V (i : Fin 2) ↦ V i.1) ⁻¹' H)).map
          (fun V ↦ V 1) := by
    refine Measure.ext fun E hE ↦ ?_
    let hK_fac : Kernel (S × Bool) ((Fin m → S) × Bool) :=
      Ksplit.comap (fun q : S × Bool ↦ (constBlock m q.1, q.2))
        ((measurable_constBlock m).comp measurable_fst |>.prodMk measurable_snd)
    have heval (η : Measure ((Fin m → S) × Bool)) [IsFiniteMeasure η] :
        ((markovChainLaw η Ksplit).restrict ((fun V (i : Fin 2) ↦ V i.1) ⁻¹' H)).map
            (fun V ↦ V 1) E =
          ∫⁻ q in A, hK_fac q E ∂(η.map (blockProj hm)) := by
      have hpi0 : MeasurableSet[Filtration.piLE 0]
          ((fun (V : ℕ → (Fin m → S) × Bool) (i : Fin 2) ↦ V i.1) ⁻¹' H) := by
        rw [show (fun (V : ℕ → (Fin m → S) × Bool) (i : Fin 2) ↦ V i.1) ⁻¹' H =
            (fun (V : ℕ → (Fin m → S) × Bool) (i : Fin 1) ↦ V i.1) ⁻¹'
              {w : Fin 1 → (Fin m → S) × Bool | w 0 ∈ blockProj hm ⁻¹' A} by ext V; rfl,
          Filtration.piLE_eq_comap_prefix]
        exact ⟨_, (hA.preimage (measurable_blockProj hm)).preimage (measurable_pi_apply 0), rfl⟩
      rw [Measure.map_apply (measurable_pi_apply 1) hE,
        Measure.restrict_apply (hE.preimage (measurable_pi_apply 1)), Set.inter_comm,
        Measure.markovChainLaw_inter_preimage_eval_succ η Ksplit 0 hpi0 hE,
        show (fun V (i : Fin 2) ↦ V i.1) ⁻¹' H =
            (fun V : ℕ → (Fin m → S) × Bool ↦ V 0) ⁻¹' (blockProj hm ⁻¹' A) by ext V; rfl,
        ← setLIntegral_map (hA.preimage (measurable_blockProj hm))
          (Ksplit.measurable_coe hE) (measurable_pi_apply 0),
        markovChainLaw_map_eval_zero,
        setLIntegral_map hA (hK_fac.measurable_coe hE) (measurable_blockProj hm)]
      refine setLIntegral_congr_fun (hA.preimage (measurable_blockProj hm)) fun p _ ↦ ?_
      have hcom := congrArg (fun k : Kernel ((Fin m → S) × Bool) ((Fin m → S) × Bool) ↦ k p E)
        (multiSplitKernel_eq_comap_blockProj κ hm hC (δ := δ) (ν := ν))
      simpa only [Ksplit, hK_fac, Kernel.comap_apply] using hcom
    rw [heval η₁, heval η₂, hproj]
  rw [hstep η₁, hstep η₂, hbase_eq]

/-- **Strong Markov renewal for `multiSplitTailStrip` at `splitVisit k`**: given any event
`A ∈ ℱ_{splitVisit k}` on `splitVisit k ≠ ⊤`, pushing forward by
`multiSplitTailStrip hm ∘ nummelinPostRegen k` equals `P(A ∩ {splitVisit k ≠ ⊤})` times the law of
`multiSplitTailStrip hm` started from `refBlockNuMeasure hC hm δ ν`. -/
theorem markovChainLaw_multiSplitKernel_restrict_map_tailStrip_postRegen
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsFiniteMeasure μ₀] (k : ℕ)
    {A : Set (ℕ → (Fin m → S) × Bool)}
    (hA : MeasurableSet[(isStoppingTime_splitVisit (S := Fin m → S) k).measurableSpace] A) :
    ((markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)).restrict
        (A ∩ {V | splitVisit (S := Fin m → S) k V ≠ ⊤})).map
        (multiSplitTailStrip hm ∘ nummelinPostRegen k) =
      markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)
        (A ∩ {V | splitVisit (S := Fin m → S) k V ≠ ⊤}) •
        ((markovChainLaw (refBlockNuMeasure hC hm δ ν)
          (multiSplitKernel κ hm hC δ ν)).map (multiSplitTailStrip hm)) := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  set K := multiSplitKernel κ hm hC δ ν
  set P := markovChainLaw μ₀ K
  have hτ := isStoppingTime_splitVisit (S := Fin m → S) k
  set Sev : Set (ℕ → (Fin m → S) × Bool) := A ∩ {V | splitVisit (S := Fin m → S) k V ≠ ⊤}
  have hS : MeasurableSet Sev :=
    (hτ.measurableSpace_le _ hA).inter ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  have hθ : Measurable
      (stoppedValue (fun n ↦ (shift ((Fin m → S) × Bool))^[n]) (splitVisit k)) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hshift_eq : ∀ V ∈ Sev, nummelinPostRegen k V =
      (shift ((Fin m → S) × Bool) ∘
        stoppedValue (fun n ↦ (shift ((Fin m → S) × Bool))^[n]) (splitVisit k)) V := by
    intro V hV; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hV.2
    rw [nummelinPostRegen_eq_shift_of_eq hn.symm]
    have hu : (splitVisit (S := Fin m → S) k V).untopA = n := by rw [← hn]; rfl
    simp only [Function.comp_apply, stoppedValue, hu]
    funext j; simp [shift_apply, shift_iterate_apply]; congr 1; omega
  have hpost_eq : (P.restrict Sev).map (nummelinPostRegen k) =
      markovChainLaw (K ∘ₘ ((P.restrict Sev).map
        (stoppedValue (fun n (w : ℕ → (Fin m → S) × Bool) ↦ w n) (splitVisit k)))) K := by
    set ρ := (P.restrict Sev).map
      (stoppedValue (fun n (w : ℕ → (Fin m → S) × Bool) ↦ w n) (splitVisit k))
    have : IsFiniteMeasure ρ := inferInstance
    rw [Measure.map_congr (ae_restrict_of_forall_mem hS hshift_eq),
      ← Measure.map_map (measurable_shift (α := (Fin m → S) × Bool)) hθ,
      Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate μ₀ K hτ hA,
      show (markovChainLaw ρ K).map (shift ((Fin m → S) × Bool)) = markovChainLaw (K ∘ₘ ρ) K by
        simpa [Function.iterate_one, pow_one] using Measure.markovChainLaw_map_shift_iterate ρ K 1]
  set ρ := (P.restrict Sev).map
    (stoppedValue (fun n (w : ℕ → (Fin m → S) × Bool) ↦ w n) (splitVisit k))
  have : IsFiniteMeasure ρ := inferInstance
  have : IsFiniteMeasure (K ∘ₘ ρ) := inferInstance
  have : IsFiniteMeasure (P Sev • refBlockNuMeasure hC hm δ ν) := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top P Sev⟩
  have hproj_eq : (K ∘ₘ ρ).map (blockProj hm) =
      (P Sev • refBlockNuMeasure hC hm δ ν).map (blockProj hm) := by
    have hY : Measurable
        (stoppedValue (fun n (w : ℕ → (Fin m → S) × Bool) ↦ w n) (splitVisit k)) :=
      (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    have hρ_true : ∀ᵐ p ∂ρ, p.2 = true :=
      (ae_map_iff hY.aemeasurable ((measurableSet_singleton true).preimage measurable_snd)).mpr
        (ae_restrict_of_forall_mem hS fun V hV ↦ by
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hV.2
          have hu : (splitVisit (S := Fin m → S) k V).untopA = n := by rw [← hn]; rfl
          simpa [stoppedValue, hu] using (successiveVisit_eq_coe_iff.mp hn.symm).1)
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_comp _ _ (measurable_blockProj hm),
      Measure.bind_apply hE (Kernel.aemeasurable _),
      Measure.map_smul _ (measurable_blockProj hm).aemeasurable, _root_.smul_apply, smul_eq_mul,
      refBlockNuMeasure_map_blockProj]
    have hker_ae : ∀ᵐ p ∂ρ, (K.map (blockProj hm)) p E =
        (fun _ ↦ nummelinLiftMeasure ν hC δ E) p :=
      hρ_true.mono fun p hp ↦ by
        rw [Kernel.map_apply _ (measurable_blockProj hm), show p = (p.1, true) from Prod.ext rfl hp,
          multiSplitKernel_apply_true_map_blockProj κ hm hC hmin hδ0 p.1]
    rw [lintegral_congr_ae hker_ae, lintegral_const,
      Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
      mul_comm]
  rw [← Measure.map_map (measurable_multiSplitTailStrip hm) (measurable_nummelinPostRegen k),
    hpost_eq, markovChainLaw_multiSplitKernel_map_tailStrip_eq κ hm hC _ _ hproj_eq,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_smul _ _ K.markovChainKernel.measurable.aemeasurable,
    ← Measure.markovChainLaw_eq_comp,
    Measure.map_smul _ (measurable_multiSplitTailStrip hm).aemeasurable]

/-- **Common law of post-initial blocks factoring through `multiSplitTailStrip hm`**. -/
theorem hasLaw_multiSplit_regenBlock (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    {α : Type*} [MeasurableSpace α] {F : (ℕ → (Fin m → S) × Bool) → α}
    (hF : Measurable F)
    (hF_strip : ∀ V, F (multiSplitTailLift m (multiSplitTailStrip hm V)) = F V) {k : ℕ}
    (hfin : ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤) :
    HasLaw (nummelinRegenBlock F k)
      ((markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν)).map F)
      (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)) := by
  set K := multiSplitKernel κ hm hC δ ν
  set P := markovChainLaw μ₀ K
  set Pν := markovChainLaw (refBlockNuMeasure hC hm δ ν) K
  have hP1 : P {V | splitVisit (S := Fin m → S) k V ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff ((measurableSet_singleton ⊤).compl.preimage
      (measurable_splitVisit k))).mp (ae_iff.mp hfin)
  have hstrip : P.map (multiSplitTailStrip hm ∘ nummelinPostRegen k) =
      Pν.map (multiSplitTailStrip hm) := by
    have h := markovChainLaw_multiSplitKernel_restrict_map_tailStrip_postRegen
      κ hm hC hδ0 hδ1 hmin μ₀ k (A := univ) MeasurableSet.univ
    rwa [univ_inter, Measure.restrict_eq_self_of_ae_mem hfin, hP1, one_smul] at h
  have hlift : Measurable (F ∘ multiSplitTailLift m) := hF.comp (measurable_multiSplitTailLift m)
  refine ⟨(hF.comp (measurable_nummelinPostRegen k)).aemeasurable, ?_⟩
  have hL : P.map (nummelinRegenBlock F k) =
      P.map ((F ∘ multiSplitTailLift m) ∘ (multiSplitTailStrip hm ∘ nummelinPostRegen k)) :=
    congrArg (P.map ·) (funext fun V ↦ (hF_strip (nummelinPostRegen k V)).symm)
  have hR : Pν.map F = Pν.map ((F ∘ multiSplitTailLift m) ∘ multiSplitTailStrip hm) :=
    congrArg (Pν.map ·) (funext fun V ↦ (hF_strip V).symm)
  rw [hL, hR, ← Measure.map_map hlift
      ((measurable_multiSplitTailStrip hm).comp (measurable_nummelinPostRegen k)),
    ← Measure.map_map hlift (measurable_multiSplitTailStrip hm), hstrip]

/-- **Mutual independence of spaced post-initial blocks** (`σ i + 2 ≤ σ (i + 1)`) factoring
through `multiSplitTailStrip hm` and measurable with respect to `ℱ_{splitRegenTime}`. -/
theorem iIndepFun_multiSplit_regenBlock_spaced (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    {α : Type*} [MeasurableSpace α] {F : (ℕ → (Fin m → S) × Bool) → α}
    (hF : Measurable F)
    (hF_strip : ∀ V, F (multiSplitTailLift m (multiSplitTailStrip hm V)) = F V)
    (hF_stop : ∀ {s : Set α}, MeasurableSet s →
      MeasurableSet[(isStoppingTime_splitRegenTime (S := S) (m := m)).measurableSpace] (F ⁻¹' s))
    (hfin : ∀ k, ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤)
    {σ : ℕ → ℕ} (hσ : ∀ i, σ i + 2 ≤ σ (i + 1)) :
    iIndepFun (fun i ↦ nummelinRegenBlock F (σ i))
      (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)) := by
  set K := multiSplitKernel κ hm hC δ ν
  set P := markovChainLaw μ₀ K
  set Pν := markovChainLaw (refBlockNuMeasure hC hm δ ν) K
  have hσ_step : ∀ i d : ℕ, σ i + 2 ≤ σ (i + 1 + d) := fun i d ↦ by
    induction d with
    | zero => exact hσ i
    | succ d ih =>
      have := hσ (i + 1 + d)
      rw [← add_assoc]
      omega
  have hσ_mono : ∀ {i j : ℕ}, i < j → σ i + 2 ≤ σ j := fun {i j} hij ↦ by
    have h := hσ_step i (j - i - 1)
    rwa [show i + 1 + (j - i - 1) = j by omega] at h
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro t₀ f hf₀
  suffices hrec : ∀ N : ℕ, ∀ t : Finset ℕ, (∀ i ∈ t, i < N) → (∀ i ∈ t, MeasurableSet (f i)) →
      P (⋂ i ∈ t, nummelinRegenBlock F (σ i) ⁻¹' f i) =
        ∏ i ∈ t, P (nummelinRegenBlock F (σ i) ⁻¹' f i) from
    hrec (t₀.sup id + 1) t₀ (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hf₀
  intro N; induction N with
  | zero =>
    intro t ht _; simp [Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero i (ht i hi)]
  | succ N ih =>
    intro t ht hf
    by_cases hmem : N ∈ t
    · set t' := t.erase N
      have ht' : ∀ i ∈ t', i < N := fun i hi ↦ by
        have := ht i (Finset.mem_of_mem_erase hi); have := Finset.ne_of_mem_erase hi; omega
      have hft' : ∀ i ∈ t', MeasurableSet (f i) := fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
      rw [← Finset.insert_erase hmem, Finset.prod_insert (Finset.notMem_erase N t)]
      set A := ⋂ i ∈ t', nummelinRegenBlock F (σ i) ⁻¹' f i
      have hA_stop :
          MeasurableSet[(isStoppingTime_splitVisit (S := Fin m → S) (σ N)).measurableSpace] A :=
        Finset.measurableSet_biInter t' fun i hi ↦
          ((isStoppingTime_splitVisit (S := Fin m → S) (σ i + 2)).measurableSpace_mono
            (isStoppingTime_splitVisit (S := Fin m → S) (σ N))
            (fun V ↦ successiveVisit_monotone _ true V (hσ_mono (ht' i hi)))) _
            (measurableSet_preimage_postRegen_splitVisit_add_two (hF_stop (hft' i hi)))
      rw [show (⋂ i ∈ insert N t', nummelinRegenBlock F (σ i) ⁻¹' f i) =
          (nummelinPostRegen (σ N) ⁻¹' (F ⁻¹' f N)) ∩ A by ext V; simp [A]]
      have hdrop : P ((nummelinPostRegen (σ N) ⁻¹' (F ⁻¹' f N)) ∩ A) =
          P ((nummelinPostRegen (σ N) ⁻¹' (F ⁻¹' f N)) ∩
            (A ∩ {V | splitVisit (S := Fin m → S) (σ N) V ≠ ⊤})) :=
        measure_congr ((hfin (σ N)).mono fun _ hV ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hV⟩,
          fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩)
      have hdropA : P (A ∩ {V | splitVisit (S := Fin m → S) (σ N) V ≠ ⊤}) = P A :=
        measure_congr ((hfin (σ N)).mono fun _ hV ↦ ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hV⟩⟩)
      set E : Set ((S × Bool) × (ℕ → (Fin m → S) × Bool)) :=
        multiSplitTailLift m ⁻¹' (F ⁻¹' f N)
      have hE_m : MeasurableSet E :=
        (hF (hf N hmem)).preimage (measurable_multiSplitTailLift m)
      have hpre_strip : ∀ W : ℕ → (Fin m → S) × Bool,
          (multiSplitTailStrip hm W ∈ E) ↔ (W ∈ F ⁻¹' f N) := fun W ↦ by
        simp [E, hF_strip W]
      have hpre_post : (multiSplitTailStrip hm ∘ nummelinPostRegen (σ N)) ⁻¹' E =
          nummelinPostRegen (σ N) ⁻¹' (F ⁻¹' f N) := by
        ext V; exact hpre_strip (nummelinPostRegen (σ N) V)
      have hstrip_eq : multiSplitTailStrip hm ⁻¹' E = F ⁻¹' f N := by
        ext W; exact hpre_strip W
      have hsm := congrArg (fun m : Measure ((S × Bool) × (ℕ → (Fin m → S) × Bool)) ↦ m E)
        (markovChainLaw_multiSplitKernel_restrict_map_tailStrip_postRegen
          κ hm hC hδ0 hδ1 hmin μ₀ (σ N) hA_stop)
      rw [Measure.map_apply
            ((measurable_multiSplitTailStrip hm).comp (measurable_nummelinPostRegen (σ N))) hE_m,
        Measure.restrict_apply (hE_m.preimage
          ((measurable_multiSplitTailStrip hm).comp (measurable_nummelinPostRegen (σ N)))),
        hpre_post, _root_.smul_apply, smul_eq_mul, hdropA,
        Measure.map_apply (measurable_multiSplitTailStrip hm) hE_m, hstrip_eq] at hsm
      have hPN : P (nummelinRegenBlock F (σ N) ⁻¹' f N) = Pν (F ⁻¹' f N) := by
        have hmap := congrArg (fun m : Measure α ↦ m (f N))
          (hasLaw_multiSplit_regenBlock κ hm hC hδ0 hδ1 hmin μ₀ hF hF_strip (hfin (σ N))).map_eq
        have hmN : Measurable (nummelinRegenBlock F (σ N)) :=
          hF.comp (measurable_nummelinPostRegen (σ N))
        rwa [Measure.map_apply hmN (hf N hmem), Measure.map_apply hF (hf N hmem)] at hmap
      rw [hdrop, hsm, mul_comm, ← hPN, ih t' ht' hft']
    · exact ih t (fun i hi ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp (ht i hi)) fun e ↦ hmem (e ▸ hi))
        hf

/-- **Even-indexed spaced blocks are mutually independent**. -/
theorem iIndepFun_multiSplit_regenBlock_even (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    {α : Type*} [MeasurableSpace α] {F : (ℕ → (Fin m → S) × Bool) → α}
    (hF : Measurable F)
    (hF_strip : ∀ V, F (multiSplitTailLift m (multiSplitTailStrip hm V)) = F V)
    (hF_stop : ∀ {s : Set α}, MeasurableSet s →
      MeasurableSet[(isStoppingTime_splitRegenTime (S := S) (m := m)).measurableSpace] (F ⁻¹' s))
    (hfin : ∀ k, ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤) :
    iIndepFun (fun i ↦ nummelinRegenBlock F (2 * i))
      (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)) :=
  iIndepFun_multiSplit_regenBlock_spaced κ hm hC hδ0 hδ1 hmin μ₀ hF hF_strip hF_stop hfin
    fun i ↦ by omega

/-- **Odd-indexed spaced blocks are mutually independent**. -/
theorem iIndepFun_multiSplit_regenBlock_odd (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    {α : Type*} [MeasurableSpace α] {F : (ℕ → (Fin m → S) × Bool) → α}
    (hF : Measurable F)
    (hF_strip : ∀ V, F (multiSplitTailLift m (multiSplitTailStrip hm V)) = F V)
    (hF_stop : ∀ {s : Set α}, MeasurableSet s →
      MeasurableSet[(isStoppingTime_splitRegenTime (S := S) (m := m)).measurableSpace] (F ⁻¹' s))
    (hfin : ∀ k, ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤) :
    iIndepFun (fun i ↦ nummelinRegenBlock F (2 * i + 1))
      (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)) :=
  iIndepFun_multiSplit_regenBlock_spaced κ hm hC hδ0 hδ1 hmin μ₀ hF hF_strip hF_stop hfin
    fun i ↦ by omega

end TailStripStrongMarkov
end TailStripAndBlocks

end ProbabilityTheory
