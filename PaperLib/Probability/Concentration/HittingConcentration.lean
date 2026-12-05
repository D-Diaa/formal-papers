module

public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Stationary

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Hitting-Time Exponential Tails and Stationary Last-Visit Concentration

For a Markov kernel `κ : Kernel S S`, combining tail submultiplicativity (`κ.maxHittingTail A n`)
with Markov's inequality at block length `m = ⌊e * τ⌋₊ + 1` yields Roch's exponential tail bound
`κ.maxHittingTail A n ≤ exp (-x / (1 + e * τ) + 1)` (`0 ≤ x < n + 1`) whenever `∀ z, 𝔼_z[τ_A] ≤ τ`.
For `ω : ℕ → S` and `i : S`, we define integer last-visit indices `lastVisitBefore ω i k` (before
`k`, defaulting to `-1`) and `lastVisit ω i k := lastVisitBefore ω i (k + 1)`, establish recursion,
bounds, measurability, and delay-to-hitting shift inclusions, and use stationarity
(`Invariant.measurePreserving_shift_markovChainLaw`) for uniform-in-`k` exponential tail bounds and
fixed/simultaneous `1 - ε` concentration envelopes on finite irreducible chains (`hasSum_zeta_two`).
Explicit `Fin 2` witnesses verify the symmetric bound and show via an asymmetric `2`-state chain
that `⨆ z, κ.meanHittingTime z i` cannot be replaced by `∫⁻ z, κ.meanHittingTime z i ∂π` or
`(π {i})⁻¹`.

## Main declarations

- `PaperLib.ProbabilityTheory.lastVisitBefore`, `PaperLib.ProbabilityTheory.lastVisit`,
  `PaperLib.ProbabilityTheory.measurable_lastVisitBefore`,
  `PaperLib.ProbabilityTheory.measurable_lastVisit`,
  `PaperLib.ProbabilityTheory.setOf_lastVisitDelay_gt_eq_empty`,
  `PaperLib.ProbabilityTheory.hittingAfter_ge_of_lastVisitDelay_gt`,
  `PaperLib.ProbabilityTheory.hittingAfter_shift_ge_of_lastVisitDelay_gt`.
- `PaperLib.ProbabilityTheory.Kernel.maxHittingTail_le_exp_of_le`,
  `PaperLib.ProbabilityTheory.Kernel.markovChainLaw_hittingAfter_ge_le_maxHittingTail`,
  `PaperLib.ProbabilityTheory.Kernel.markovChainLaw_hittingAfter_ge_le_exp`.
- `PaperLib.ProbabilityTheory.Kernel.Invariant.markovChainLaw_lastVisitDelay_gt_le_exp`,
  `PaperLib.ProbabilityTheory.Kernel.Invariant.markovChainLaw_lastVisit_delay_gt_le_exp`,
  `PaperLib.ProbabilityTheory.Kernel.Invariant.markovChainLaw_forall_lastVisitDelay_le`,
  `PaperLib.ProbabilityTheory.Kernel.Invariant.markovChainLaw_real_forall_lastVisitDelay_le`,
  `PaperLib.ProbabilityTheory.Kernel.Invariant.markovChainLaw_forall_forall_lastVisitDelay_le`,
  `PaperLib.ProbabilityTheory.Kernel.Invariant.markovChainLaw_real_forall_forall_lastVisitDelay_le`.
- `PaperLib.ProbabilityTheory.Kernel.symTwoState_lastVisitDelay_le_exp_one`,
  `PaperLib.ProbabilityTheory.Kernel.asymTwoStateKernel`,
  `PaperLib.ProbabilityTheory.Kernel.asymTwoStateMeasure`,
  `PaperLib.ProbabilityTheory.Kernel.asymTwoState_lastVisitDelay_sharpness`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Last-visit indices and delay-to-hitting shift inclusions -/

section LastVisitDefs

/-- The **strict last-visit index before time `k`**: the largest `ℓ < k` with `ω ℓ = i` cast to
`ℤ`, or `-1` if `i` is not visited strictly before `k`. -/
noncomputable def lastVisitBefore {S : Type*} (ω : ℕ → S) (i : S) (k : ℕ) : ℤ := by
  classical
  exact if h : ∃ ℓ < k, ω ℓ = i then (((Finset.range k).filter fun ℓ ↦ ω ℓ = i).max'
    (let ⟨ℓ, hℓ, hω⟩ := h; ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ, hω⟩⟩) : ℤ) else -1

/-- The **inclusive last-visit index up to time `k`**, defined as `lastVisitBefore ω i (k + 1)`. -/
noncomputable def lastVisit {S : Type*} (ω : ℕ → S) (i : S) (k : ℕ) : ℤ :=
  lastVisitBefore ω i (k + 1)

/-- Definitional expansion of `lastVisitBefore`. -/
theorem lastVisitBefore_def {S : Type*} (ω : ℕ → S) (i : S) (k : ℕ) : lastVisitBefore ω i k = by
    classical
    exact if h : ∃ ℓ < k, ω ℓ = i then (((Finset.range k).filter fun ℓ ↦ ω ℓ = i).max'
      (let ⟨ℓ, hℓ, hω⟩ := h; ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ, hω⟩⟩) : ℤ)
    else -1 := by rfl

/-- Definitional expansion of `lastVisit`. -/
theorem lastVisit_def {S : Type*} (ω : ℕ → S) (i : S) (k : ℕ) :
    lastVisit ω i k = lastVisitBefore ω i (k + 1) := by rfl

/-- Before time `0`, no visit has occurred, so `lastVisitBefore ω i 0 = -1`. -/
@[simp, grind =] theorem lastVisitBefore_zero {S : Type*} (ω : ℕ → S) (i : S) :
    lastVisitBefore ω i 0 = -1 := by
  classical
  rw [lastVisitBefore_def]; simp

/-- If `ω k = i`, then the strict last-visit index before `k + 1` equals `k`. -/
theorem lastVisitBefore_succ_of_eq {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} (hk : ω k = i) :
    lastVisitBefore ω i (k + 1) = (k : ℤ) := by
  classical
  rw [lastVisitBefore_def, dite_eq_left_of_eq_true (eq_true ⟨k, Nat.lt_succ_self k, hk⟩)]
  exact congrArg (Nat.cast : ℕ → ℤ) (le_antisymm (Finset.max'_le _ _ _ fun ℓ hℓ ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1))
    (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩)))

/-- If `ω k ≠ i`, then the strict last-visit index before `k + 1` agrees with that before `k`. -/
theorem lastVisitBefore_succ_of_ne {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} (hk : ω k ≠ i) :
    lastVisitBefore ω i (k + 1) = lastVisitBefore ω i k := by
  classical
  rw [lastVisitBefore_def, lastVisitBefore_def]
  have heq : (∃ ℓ < k + 1, ω ℓ = i) ↔ (∃ ℓ < k, ω ℓ = i) :=
    ⟨fun ⟨ℓ, hℓ, hω⟩ ↦ ⟨ℓ, (Nat.lt_succ_iff_lt_or_eq.mp hℓ).resolve_right
      fun hlk ↦ hk (hlk ▸ hω), hω⟩, fun ⟨ℓ, hℓ, hω⟩ ↦ ⟨ℓ, Nat.lt_succ_of_lt hℓ, hω⟩⟩
  by_cases h : ∃ ℓ < k, ω ℓ = i
  · have hfilt : (Finset.range (k + 1)).filter (fun ℓ ↦ ω ℓ = i) =
        (Finset.range k).filter (fun ℓ ↦ ω ℓ = i) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hℓ, hω⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hℓ).resolve_right
        fun hlk ↦ hk (hlk ▸ hω), hω⟩, fun ⟨hℓ, hω⟩ ↦ ⟨Nat.lt_succ_of_lt hℓ, hω⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true (heq.mpr h)), dite_eq_left_of_eq_true (eq_true h)]; congr 2
  · rw [dite_eq_right_of_eq_false (eq_false (fun h' ↦ h (heq.mp h'))),
      dite_eq_right_of_eq_false (eq_false h)]

/-- If `ω k = i`, then `lastVisit ω i k = k`. -/
theorem lastVisit_eq_self_of_eq {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} (hk : ω k = i) :
    lastVisit ω i k = (k : ℤ) := lastVisitBefore_succ_of_eq hk

/-- If `ω k ≠ i`, then `lastVisit ω i k = lastVisitBefore ω i k`. -/
theorem lastVisit_eq_lastVisitBefore_of_ne {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ}
    (hk : ω k ≠ i) : lastVisit ω i k = lastVisitBefore ω i k := lastVisitBefore_succ_of_ne hk

/-- The strict last-visit index `lastVisitBefore ω i k` is always at least `-1`. -/
theorem lastVisitBefore_ge_neg_one {S : Type*} (ω : ℕ → S) (i : S) (k : ℕ) :
    -1 ≤ lastVisitBefore ω i k := by
  classical
  rw [lastVisitBefore_def]; split_ifs with h
  · exact le_trans (by decide : (-1 : ℤ) ≤ 0) (Int.natCast_nonneg _)
  · exact le_rfl

/-- The strict last-visit index `lastVisitBefore ω i k` is strictly less than `k`. -/
theorem lastVisitBefore_lt {S : Type*} (ω : ℕ → S) (i : S) (k : ℕ) :
    lastVisitBefore ω i k < (k : ℤ) := by
  classical
  rw [lastVisitBefore_def]; split_ifs with h
  · exact Int.ofNat_lt.mpr (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _
      (let ⟨ℓ, hℓ, hω⟩ := h; ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ, hω⟩⟩))).1)
  · exact lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (Int.natCast_nonneg k)

/-- When singletons in `S` are measurable, `ω ↦ lastVisitBefore ω i k` is measurable. -/
@[fun_prop] theorem measurable_lastVisitBefore {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (i : S) (k : ℕ) :
    Measurable (fun ω : ℕ → S ↦ lastVisitBefore ω i k) := by
  classical
  induction k with
  | zero => simp only [lastVisitBefore_zero]; exact measurable_const
  | succ k ih =>
    rw [show (fun ω : ℕ → S ↦ lastVisitBefore ω i (k + 1)) = fun ω ↦ if ω k = i then (k : ℤ)
        else lastVisitBefore ω i k from funext fun ω ↦ by
      by_cases hk : ω k = i <;> simp [hk, lastVisitBefore_succ_of_eq, lastVisitBefore_succ_of_ne]]
    exact Measurable.ite ((measurableSet_singleton i).preimage (measurable_pi_apply k))
      measurable_const ih

/-- When singletons in `S` are measurable, `ω ↦ lastVisit ω i k` is measurable. -/
@[fun_prop] theorem measurable_lastVisit {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (i : S) (k : ℕ) :
    Measurable (fun ω : ℕ → S ↦ lastVisit ω i k) := measurable_lastVisitBefore i (k + 1)

end LastVisitDefs

section DelayInclusions

private lemma hittingAfter_coord_ge_iff {S : Type*} (A : Set S) (r : ℕ) (w : ℕ → S) :
    (r : WithTop ℕ) ≤ hittingAfter (fun j u ↦ u j) A 0 w ↔ ∀ j < r, w j ∉ A := by
  rw [← not_lt]; simpa only [Nat.cast_withTop, Set.mem_Ico, Nat.zero_le, true_and, not_exists,
    not_and] using (hittingAfter_lt_iff (u := fun j (u : ℕ → S) ↦ u j) (s := A) (n := 0) (i := r)
      (ω := w)).not

private lemma lt_intCast_iff_floor_lt {x : ℝ} (hx : 0 ≤ x) (n : ℤ) :
    x < (n : ℝ) ↔ (⌊x⌋₊ : ℤ) < n := by
  refine ⟨fun h ↦ (Int.cast_lt (R := ℝ)).mp ?_, fun h ↦ (Nat.lt_floor_add_one x).trans_le ?_⟩
  · simpa only [Int.cast_natCast] using ((Nat.floor_le hx).trans_lt h : ((⌊x⌋₊ : ℕ) : ℝ) < (n : ℝ))
  · have h1 : (((⌊x⌋₊ : ℤ) + 1 : ℤ) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr (Int.add_one_le_iff.mpr h)
    rwa [Int.cast_add, Int.cast_natCast, Int.cast_one] at h1

/-- When `x ≥ k + 1`, the delay event `k - lastVisitBefore ω i k > x` is empty. -/
theorem setOf_lastVisitDelay_gt_eq_empty {S : Type*} {i : S} {k : ℕ} {x : ℝ}
    (hx : (k : ℝ) + 1 ≤ x) : {ω : ℕ → S | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} = ∅ := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  exact (show ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast
    (show (k : ℤ) - lastVisitBefore ω i k ≤ (k : ℤ) + 1 by
      linarith [lastVisitBefore_ge_neg_one ω i k])).trans hx

/-- When `k ≤ x` and `k - lastVisitBefore ω i k > x`, state `i` was never visited before `k`. -/
theorem forall_lt_ne_of_lastVisitDelay_gt {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} {x : ℝ}
    (hx : (k : ℝ) ≤ x) (hω : x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)) : ∀ ℓ < k, ω ℓ ≠ i := by
  classical
  have hlt_int : (k : ℤ) < (k : ℤ) - lastVisitBefore ω i k := by exact_mod_cast hx.trans_lt hω
  have hneg : lastVisitBefore ω i k < 0 := by omega
  intro ℓ hℓ hℓi; rw [lastVisitBefore_def, dite_eq_left_of_eq_true (eq_true ⟨ℓ, hℓ, hℓi⟩)] at hneg
  exact absurd hneg (not_lt.mpr (Int.natCast_nonneg _))

/-- When `k ≤ x`, `k - lastVisitBefore ω i k > x` implies `k ≤ hittingAfter ... {i} 0 ω`. -/
theorem hittingAfter_ge_of_lastVisitDelay_gt {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} {x : ℝ}
    (hx : (k : ℝ) ≤ x) (hω : x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)) :
    (k : WithTop ℕ) ≤ hittingAfter (fun j w ↦ w j) {i} 0 ω :=
  (hittingAfter_coord_ge_iff {i} k ω).mpr fun ℓ hℓ hmem ↦
    forall_lt_ne_of_lastVisitDelay_gt hx hω ℓ hℓ (Set.mem_singleton_iff.mp hmem)

/-- When `0 ≤ x < k`, `x < k - lastVisitBefore ω i k` iff `ω` avoids `i` on `[k - ⌊x⌋₊, k)`. -/
theorem lastVisitDelay_gt_iff_forall_Ico_ne {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hxk : x < (k : ℝ)) :
    x < ((k : ℤ) - lastVisitBefore ω i k : ℝ) ↔ ∀ ℓ ∈ Finset.Ico (k - ⌊x⌋₊) k, ω ℓ ≠ i := by
  classical
  have hmk : ⌊x⌋₊ < k := Nat.cast_lt (α := ℝ).mp ((Nat.floor_le hx0).trans_lt hxk)
  have hsub : ((k - ⌊x⌋₊ : ℕ) : ℤ) = (k : ℤ) - (⌊x⌋₊ : ℤ) := Int.ofNat_sub hmk.le
  rw [show ((k : ℤ) : ℝ) - (lastVisitBefore ω i k : ℝ) =
      (((k : ℤ) - lastVisitBefore ω i k : ℤ) : ℝ) by push_cast; rfl, lt_intCast_iff_floor_lt hx0]
  refine ⟨fun hlt ℓ hℓ hℓi ↦ ?_, fun hIco ↦ ?_⟩
  · rw [Finset.mem_Ico] at hℓ
    have hlt_lv : lastVisitBefore ω i k < ((k - ⌊x⌋₊ : ℕ) : ℤ) := by omega
    rw [lastVisitBefore_def, dite_eq_left_of_eq_true (eq_true ⟨ℓ, hℓ.2, hℓi⟩)] at hlt_lv
    have hle_max := Finset.le_max' ((Finset.range k).filter fun m ↦ ω m = i) ℓ
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ.2, hℓi⟩)
    have hle_int : ((k - ⌊x⌋₊ : ℕ) : ℤ) ≤ (ℓ : ℤ) := Int.ofNat_le.mpr hℓ.1
    omega
  · have hlt_lv : lastVisitBefore ω i k < ((k - ⌊x⌋₊ : ℕ) : ℤ) := by
      rw [lastVisitBefore_def]; split_ifs with h
      · rw [Int.ofNat_lt, Finset.max'_lt_iff]
        intro ℓ hℓ; obtain ⟨hℓk, hℓi⟩ := Finset.mem_filter.mp hℓ; rw [Finset.mem_range] at hℓk
        by_contra! hge; exact hIco ℓ (Finset.mem_Ico.mpr ⟨hge, hℓk⟩) hℓi
      · exact lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (Int.natCast_nonneg _)
    omega

/-- When `0 ≤ x < k` and `x < k - lastVisitBefore ω i k`, `ω` avoids `i` on `[k - ⌊x⌋₊, k)`. -/
theorem forall_Ico_ne_of_lastVisitDelay_gt {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hxk : x < (k : ℝ)) (hω : x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)) :
    ∀ ℓ ∈ Finset.Ico (k - ⌊x⌋₊) k, ω ℓ ≠ i := (lastVisitDelay_gt_iff_forall_Ico_ne hx0 hxk).mp hω

/-- When `0 ≤ x < k`, `x < k - lastVisitBefore ω i k` implies that the `(k - ⌊x⌋₊)`-shifted path
avoids `i` for at least `⌊x⌋₊` steps. -/
theorem hittingAfter_shift_ge_of_lastVisitDelay_gt {S : Type*} {ω : ℕ → S} {i : S} {k : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hxk : x < (k : ℝ)) (hω : x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)) :
    (⌊x⌋₊ : WithTop ℕ) ≤ hittingAfter (fun n w ↦ w n) {i} 0 ((shift S)^[k - ⌊x⌋₊] ω) := by
  have hmk : ⌊x⌋₊ ≤ k := Nat.cast_le (α := ℝ).mp ((Nat.floor_le hx0).trans hxk.le)
  rw [hittingAfter_coord_ge_iff]; intro j hj hmem
  rw [shift_iterate_apply, Set.mem_singleton_iff] at hmem
  exact forall_Ico_ne_of_lastVisitDelay_gt hx0 hxk hω (j + (k - ⌊x⌋₊))
    (Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by omega⟩) hmem

end DelayInclusions

/-! ### Roch's exponential hitting-time tail bound -/

namespace Kernel
open _root_.ProbabilityTheory.Kernel

section ExponentialTail

/-- **Roch's exponential hitting-time tail bound.** If a Markov kernel `κ` hits a measurable set
`A` with expected time at most `τ ≥ 0` from every starting state, then for every `n : ℕ` and
`0 ≤ x < n + 1`,
`κ.maxHittingTail A n ≤ ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1))`. -/
theorem maxHittingTail_le_exp_of_le {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A) {τ : ℝ} (hτ_nonneg : 0 ≤ τ)
    (hτ : ∀ z : S, κ.meanSetHittingTime A z ≤ ENNReal.ofReal τ) {n : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hxn : x < (n : ℝ) + 1) :
    κ.maxHittingTail A n ≤ ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [κ.maxHittingTail_of_isEmpty A n]; exact zero_le
  · let m : ℕ := ⌊Real.exp 1 * τ⌋₊ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_gt : Real.exp 1 * τ < (m : ℝ) := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.exp 1 * τ)
    have hm_le : (m : ℝ) ≤ 1 + Real.exp 1 * τ := by
      have hf := Nat.floor_le (mul_nonneg (Real.exp_pos 1).le hτ_nonneg)
      linarith [show (m : ℝ) = (⌊Real.exp 1 * τ⌋₊ : ℝ) + 1 by simp [m]]
    have htail_m : κ.maxHittingTail A m ≤ ENNReal.ofReal (Real.exp (-1)) := by
      have hdiv : κ.maxHittingTail A m ≤ ENNReal.ofReal τ / (m : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hm_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top m)), mul_comm]
        exact (κ.mul_maxHittingTail_le_iSup_meanSetHittingTime hA m).trans (iSup_le hτ)
      refine hdiv.trans ?_
      rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_div_of_pos hm_posR]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.exp_neg, div_le_iff₀ hm_posR, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos 1)]
      exact hm_gt.le
    set r : ℕ := n / m
    have hn_lt : n < (r + 1) * m := by
      have hdiv : r * m + n % m = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
      have hrem := Nat.mod_lt n hm_pos; rw [Nat.add_mul, Nat.one_mul]; omega
    have hn1_le : (n : ℝ) + 1 ≤ ((r : ℝ) + 1) * (m : ℝ) := by
      have hreal : ((n + 1 : ℕ) : ℝ) ≤ (((r + 1) * m : ℕ) : ℝ) := Nat.cast_le.mpr hn_lt
      push_cast at hreal; exact hreal
    have hdiv_lt : x / (1 + Real.exp 1 * τ) < (r : ℝ) + 1 :=
      (div_le_div_of_nonneg_left hx0 hm_posR hm_le).trans_lt
        ((div_lt_iff₀ hm_posR).mpr (hxn.trans_le hn1_le))
    have hexp_le : Real.exp (-(r : ℝ)) ≤ Real.exp (-x / (1 + Real.exp 1 * τ) + 1) :=
      Real.exp_le_exp.mpr (by
        linarith [show -x / (1 + Real.exp 1 * τ) = -(x / (1 + Real.exp 1 * τ)) from neg_div _ _])
    calc κ.maxHittingTail A n ≤ κ.maxHittingTail A (r * m) :=
          κ.maxHittingTail_antitone A (Nat.div_mul_le_self n m)
      _ ≤ κ.maxHittingTail A m ^ r := κ.maxHittingTail_mul_le hA r m
      _ ≤ (ENNReal.ofReal (Real.exp (-1))) ^ r := pow_le_pow_left' htail_m r
      _ = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_neg_one]
      _ ≤ ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1)) :=
          ENNReal.ofReal_le_ofReal hexp_le

/-- For any probability measure `ν` and measurable target set `A`, the hitting-time survival
probability under `markovChainLaw ν κ` is bounded above by `κ.maxHittingTail A n`. -/
theorem markovChainLaw_hittingAfter_ge_le_maxHittingTail {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) (n : ℕ) :
    markovChainLaw ν κ {ω | (n : WithTop ℕ) ≤ hittingAfter (fun j w ↦ w j) A 0 ω} ≤
      κ.maxHittingTail A n := by
  set E : Set (ℕ → S) := {ω | (n : WithTop ℕ) ≤ hittingAfter (fun j w ↦ w j) A 0 ω}
  have hE : MeasurableSet E :=
    (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  calc markovChainLaw ν κ E = ∫⁻ x, κ.markovChainKernel x E ∂ν := by
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hE κ.markovChainKernel.measurable.aemeasurable]
    _ ≤ ∫⁻ _x, κ.maxHittingTail A n ∂ν := lintegral_mono fun x ↦ by
        rw [markovChainKernel_apply]; exact κ.le_maxHittingTail A n x
    _ = κ.maxHittingTail A n := by rw [MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- **Roch's exponential hitting-time tail bound for arbitrary initial probability measures.** If
`∀ z, κ.meanSetHittingTime A z ≤ ENNReal.ofReal τ` (`0 ≤ τ`), then for any probability measure
`ν`, `n : ℕ`, and `0 ≤ x < n + 1`,
`markovChainLaw ν κ {ω | (n : WithTop ℕ) ≤ hittingAfter (fun j w ↦ w j) A 0 ω}` is at most
`ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1))`. -/
theorem markovChainLaw_hittingAfter_ge_le_exp {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) {τ : ℝ} (hτ_nonneg : 0 ≤ τ)
    (hτ : ∀ z : S, κ.meanSetHittingTime A z ≤ ENNReal.ofReal τ) {n : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hxn : x < (n : ℝ) + 1) :
    markovChainLaw ν κ {ω | (n : WithTop ℕ) ≤ hittingAfter (fun j w ↦ w j) A 0 ω} ≤
      ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1)) :=
  (markovChainLaw_hittingAfter_ge_le_maxHittingTail ν κ hA n).trans
    (maxHittingTail_le_exp_of_le κ hA hτ_nonneg hτ hx0 hxn)

end ExponentialTail

/-! ### Stationary last-visit delay tail bounds and union-bound concentration -/

section StationaryLastVisit

private lemma stationary_lastVisitDelay_gt_le_of_hitting
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i : S) {B : ℝ → ℝ≥0∞}
    (hbound : ∀ (m : ℕ) (y : ℝ), 0 ≤ y → y < (m : ℝ) + 1 →
      markovChainLaw π κ {w | (m : WithTop ℕ) ≤ hittingAfter (fun j u ↦ u j) {i} 0 w} ≤ B y)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    markovChainLaw π κ {ω | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} ≤ B x := by
  rcases le_or_gt ((k : ℝ) + 1) x with hk1_le | hlt_k1
  · rw [setOf_lastVisitDelay_gt_eq_empty hk1_le, measure_empty]; exact zero_le
  · rcases le_or_gt (k : ℝ) x with hk_le | hlt_k
    · exact (measure_mono fun _ hω ↦ hittingAfter_ge_of_lastVisitDelay_gt hk_le hω).trans
        (hbound k x hx hlt_k1)
    · let m : ℕ := ⌊x⌋₊
      set E : Set (ℕ → S) := {w | (m : WithTop ℕ) ≤ hittingAfter (fun j u ↦ u j) {i} 0 w}
      have hE : MeasurableSet E := (measurableSet_Ici : MeasurableSet (Set.Ici (m : WithTop ℕ)))
        |>.preimage (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
          (measurableSet_singleton i)).measurable'
      have hmp := hπ.measurePreserving_shift_markovChainLaw.iterate (k - m)
      calc markovChainLaw π κ {ω | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)}
          ≤ markovChainLaw π κ ((shift S)^[k - m] ⁻¹' E) :=
            measure_mono fun _ hω ↦ hittingAfter_shift_ge_of_lastVisitDelay_gt hx hlt_k hω
        _ = markovChainLaw π κ E := hmp.measure_preimage hE.nullMeasurableSet
        _ ≤ B x := hbound m x hx (Nat.lt_floor_add_one x)

/-- **Stationary last-visit delay exponential tail bound.** If `κ.Invariant π` for a probability
measure `π` and every starting state hits `i` in expected time at most `τ ≥ 0`, then for all
`k : ℕ` and `x ≥ 0`, `markovChainLaw π κ {ω | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)}` is at
most `ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1))`. -/
theorem Invariant.markovChainLaw_lastVisitDelay_gt_le_exp
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i : S) {τ : ℝ} (hτ_nonneg : 0 ≤ τ)
    (hτ : ∀ z : S, κ.meanHittingTime z i ≤ ENNReal.ofReal τ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    markovChainLaw π κ {ω | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * τ) + 1)) :=
  stationary_lastVisitDelay_gt_le_of_hitting hπ i
    (B := fun y ↦ ENNReal.ofReal (Real.exp (-y / (1 + Real.exp 1 * τ) + 1)))
    (fun _ _ hy0 hym ↦ markovChainLaw_hittingAfter_ge_le_exp π κ (measurableSet_singleton i)
      hτ_nonneg (fun z ↦ (meanSetHittingTime_singleton κ z i).symm ▸ hτ z) hy0 hym) k hx

/-- Stationary exponential tail bound for the inclusive last-visit delay `k - lastVisit ω i k`. -/
theorem Invariant.markovChainLaw_lastVisit_delay_gt_le_exp
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i : S) {τ : ℝ} (hτ_nonneg : 0 ≤ τ)
    (hτ : ∀ z : S, κ.meanHittingTime z i ≤ ENNReal.ofReal τ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    markovChainLaw π κ {ω | x < ((k : ℤ) - lastVisit ω i k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(x + 1) / (1 + Real.exp 1 * τ) + 1)) := by
  rw [show {ω : ℕ → S | x < ((k : ℤ) - lastVisit ω i k : ℝ)} =
      {ω : ℕ → S | x + 1 < (((k + 1 : ℕ) : ℤ) - lastVisitBefore ω i (k + 1) : ℝ)} by
    ext ω; simp only [Set.mem_ofPred_eq, lastVisit_def]; push_cast
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact Invariant.markovChainLaw_lastVisitDelay_gt_le_exp hπ i hτ_nonneg hτ (k + 1) (by linarith)

private lemma meanHittingTime_le_ofReal_iSup_toReal
    {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ] (z i : S) :
    κ.meanHittingTime z i ≤ ENNReal.ofReal (⨆ w : S, κ.meanHittingTime w i).toReal := by
  have hlt := (iSup_le fun w ↦ le_iSup (fun p : S × S ↦ κ.meanHittingTime p.1 p.2) (w, i)).trans_lt
    κ.iSup_meanHittingTime_lt_top_of_isIrreducible
  rw [ENNReal.ofReal_toReal hlt.ne]; exact le_iSup (fun w : S ↦ κ.meanHittingTime w i) z

private lemma measurableSet_lastVisitDelay_le
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (i : S) (k : ℕ) (r : ℝ) :
    MeasurableSet {ω : ℕ → S | ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤ r} :=
  (measurableSet_Iic : MeasurableSet (Set.Iic r)).preimage
    (measurable_const.sub (measurable_from_top.comp (measurable_lastVisitBefore i k)))

private lemma card_pos_of_isProbabilityMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {π : Measure S} [IsProbabilityMeasure π] : 0 < Fintype.card S := by
  by_contra! hle
  have hu := Set.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle))
  exact absurd (by simpa [hu] using (measure_univ (μ := π)).symm) (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)

private lemma measureReal_ge_one_sub_of_ennreal_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {ε : ℝ} (hε : 0 ≤ ε)
    (h : 1 - ENNReal.ofReal ε ≤ μ E) : 1 - ε ≤ μ.real E := by
  rcases le_or_gt 1 ε with h1ε | hε1
  · exact le_trans (by linarith) measureReal_nonneg
  · have hto := ENNReal.toReal_mono (measure_ne_top μ E) h
    rwa [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hε1.le) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hε] at hto

private lemma sum_lastVisitDelay_gt_le_of_le_one
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (k : ℕ) {B : ℝ}
    (hB_ge : 1 ≤ B) : markovChainLaw π κ (⋃ i : S, {ω : ℕ → S |
      (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) * (1 + Real.log B) <
        ((k : ℤ) - lastVisitBefore ω i k : ℝ)}) ≤ ENNReal.ofReal ((Fintype.card S : ℝ) * B⁻¹) := by
  let τ : S → ℝ := fun i ↦ (⨆ z : S, κ.meanHittingTime z i).toReal
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB_ge
  calc markovChainLaw π κ (⋃ i : S, {ω |
          (1 + Real.exp 1 * τ i) * (1 + Real.log B) < ((k : ℤ) - lastVisitBefore ω i k : ℝ)})
      ≤ ∑ i : S, markovChainLaw π κ {ω |
          (1 + Real.exp 1 * τ i) * (1 + Real.log B) < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : S, ENNReal.ofReal (Real.exp (-((1 + Real.exp 1 * τ i) * (1 + Real.log B)) /
          (1 + Real.exp 1 * τ i) + 1)) := Finset.sum_le_sum fun i _ ↦
        Invariant.markovChainLaw_lastVisitDelay_gt_le_exp hπ i ENNReal.toReal_nonneg
          (fun z ↦ meanHittingTime_le_ofReal_iSup_toReal κ z i) k (by positivity)
    _ = ∑ _i : S, ENNReal.ofReal (B⁻¹) := Finset.sum_congr rfl fun i _ ↦ by
        have hτi : 0 ≤ τ i := ENNReal.toReal_nonneg
        have hden : 0 < 1 + Real.exp 1 * τ i := by positivity
        rw [neg_mul_eq_mul_neg, mul_div_cancel_left₀ _ hden.ne',
          show -(1 + Real.log B) + 1 = -Real.log B by ring, Real.exp_neg, Real.exp_log hB_pos]
    _ = ENNReal.ofReal ((Fintype.card S : ℝ) * B⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private lemma ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Set Ω} (hG : MeasurableSet G) {ε : ℝ}
    (hGc : P Gᶜ ≤ ENNReal.ofReal ε) : 1 - ENNReal.ofReal ε ≤ P G := by
  rw [← compl_compl G, measure_compl hG.compl (measure_ne_top P _), measure_univ]
  exact tsub_le_tsub_left hGc 1

/-- **Fixed-time `1 - ε` stationary last-visit delay concentration.** On a finite irreducible
stationary chain, for fixed `k ≥ 1` and `ε > 0`, with `markovChainLaw π κ`-probability at least
`1 - ENNReal.ofReal ε`, every state `i : S` has delay at most
`(1 + Real.exp 1 * (⨆ z, κ.meanHittingTime z i).toReal) * (1 + Real.log (card S * k^2 / ε))`. -/
theorem Invariant.markovChainLaw_forall_lastVisitDelay_le
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    1 - ENNReal.ofReal ε ≤ markovChainLaw π κ {ω | ∀ i : S,
      ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤
        (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) *
          (1 + Real.log ((Fintype.card S : ℝ) * (k : ℝ) ^ 2 / ε))} := by
  rcases le_or_gt 1 ε with h1ε | hε1
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1ε)]; exact zero_le
  · let A : ℝ := (Fintype.card S : ℝ) * (k : ℝ) ^ 2 / ε
    let x : S → ℝ := fun i ↦
      (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) * (1 + Real.log A)
    have hcard := card_pos_of_isProbabilityMeasure (π := π)
    have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr hcard
    have hk2_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hk)
    have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have hA_ge : 1 ≤ A := (le_div_iff₀ hε).mpr (by
      simpa only [one_mul] using
        hε1.le.trans (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hcard) hk2_ge))
    let G : Set (ℕ → S) := {ω | ∀ i : S, ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤ x i}
    have hG_meas : MeasurableSet G := by
      rw [show G = ⋂ i : S, {ω | ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤ x i} by ext ω; simp [G]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lastVisitDelay_le i k (x i)
    refine ge_one_sub_of_compl_le hG_meas ?_
    rw [show Gᶜ = ⋃ i : S, {ω | x i < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} by
      ext ω
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]]
    refine (sum_lastVisitDelay_gt_le_of_le_one hπ k hA_ge).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (Fintype.card S : ℝ) * A⁻¹ = ε / (k : ℝ) ^ 2 by
      dsimp only [A]; field_simp [hcard_pos.ne', hk2_pos.ne', hε.ne']]
    exact div_le_self hε.le hk2_ge

/-- Real-valued form of `Invariant.markovChainLaw_forall_lastVisitDelay_le`. -/
theorem Invariant.markovChainLaw_real_forall_lastVisitDelay_le
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ (markovChainLaw π κ).real {ω | ∀ i : S,
      ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤
        (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) *
          (1 + Real.log ((Fintype.card S : ℝ) * (k : ℝ) ^ 2 / ε))} :=
  measureReal_ge_one_sub_of_ennreal_ge hε.le
    (Invariant.markovChainLaw_forall_lastVisitDelay_le hπ hk hε)

/-- **Simultaneous `1 - ε` stationary last-visit delay concentration.** On a finite irreducible
stationary chain, for every `ε > 0`, with `markovChainLaw π κ`-probability at least
`1 - ENNReal.ofReal ε`, simultaneously for all `k ≥ 1` and `i : S`,
`((k : ℤ) - lastVisitBefore ω i k : ℝ)` is bounded by
`(1 + Real.exp 1 * (⨆ z, κ.meanHittingTime z i).toReal) *`
`(1 + Real.log ((Real.pi ^ 2 / 6) * Fintype.card S * k^2 / ε))`. -/
theorem Invariant.markovChainLaw_forall_forall_lastVisitDelay_le
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {ε : ℝ} (hε : 0 < ε) :
    1 - ENNReal.ofReal ε ≤ markovChainLaw π κ {ω | ∀ k : ℕ, 1 ≤ k → ∀ i : S,
      ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤
        (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) *
          (1 + Real.log ((Real.pi ^ 2 / 6) * (Fintype.card S : ℝ) * (k : ℝ) ^ 2 / ε))} := by
  rcases le_or_gt 1 ε with h1ε | hε1
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1ε)]; exact zero_le
  · let c : ℝ := Real.pi ^ 2 / 6
    have hc_gt : 1 < c := by have hpi := Real.pi_gt_three; dsimp only [c]; nlinarith
    have hc_pos : 0 < c := zero_lt_one.trans hc_gt
    let B : ℕ → ℝ := fun k ↦ c * (Fintype.card S : ℝ) * (k : ℝ) ^ 2 / ε
    let x : ℕ → S → ℝ := fun k i ↦
      (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) * (1 + Real.log (B k))
    have hcard := card_pos_of_isProbabilityMeasure (π := π)
    have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr hcard
    have hB_ge : ∀ k : ℕ, 1 ≤ k → 1 ≤ B k := fun k hk ↦ (le_div_iff₀ hε).mpr (by
      simpa only [one_mul] using hε1.le.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hc_gt.le (Nat.one_le_cast.mpr hcard))
        (one_le_pow₀ (Nat.one_le_cast.mpr hk))))
    let G : Set (ℕ → S) := {ω | ∀ k : ℕ, 1 ≤ k → ∀ i : S,
      ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤ x k i}
    have hG_meas : MeasurableSet G := by
      rw [show G = ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), ⋂ i : S,
          {ω | ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤ x k i} by ext ω; simp [G]]
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun i ↦ measurableSet_lastVisitDelay_le i k (x k i)
    refine ge_one_sub_of_compl_le hG_meas ?_
    rw [show Gᶜ = ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), ⋃ i : S,
        {ω | x k i < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} by
      ext ω
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]]
    have hterm_le : ∀ k : ℕ, markovChainLaw π κ (⋃ (_ : 1 ≤ k), ⋃ i : S,
          {ω | x k i < ((k : ℤ) - lastVisitBefore ω i k : ℝ)}) ≤
          ENNReal.ofReal ((ε / c) * ((1 : ℝ) / (k : ℝ) ^ 2)) := fun k ↦ by
      by_cases hk : 1 ≤ k
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        simp only [hk, Set.iUnion_true]
        refine (sum_lastVisitDelay_gt_le_of_le_one hπ k (hB_ge k hk)).trans_eq ?_
        congr 1; dsimp only [B]; field_simp [hcard_pos.ne', hc_pos.ne', hk_pos.ne', hε.ne']
      · simp only [hk, Set.iUnion_of_empty, measure_empty, zero_le]
    have hsum : HasSum (fun k : ℕ ↦ (ε / c) * ((1 : ℝ) / (k : ℝ) ^ 2)) ε := by
      have hmul := hasSum_zeta_two.mul_left (ε / c)
      rwa [show (ε / c) * (Real.pi ^ 2 / 6) = ε by dsimp only [c]; field_simp [hc_pos.ne']] at hmul
    calc markovChainLaw π κ (⋃ k : ℕ, ⋃ (_ : 1 ≤ k), ⋃ i : S,
            {ω | x k i < ((k : ℤ) - lastVisitBefore ω i k : ℝ)})
        ≤ ∑' k : ℕ, markovChainLaw π κ (⋃ (_ : 1 ≤ k), ⋃ i : S,
            {ω | x k i < ((k : ℤ) - lastVisitBefore ω i k : ℝ)}) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((ε / c) * ((1 : ℝ) / (k : ℝ) ^ 2)) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]

/-- Real-valued form of `Invariant.markovChainLaw_forall_forall_lastVisitDelay_le`. -/
theorem Invariant.markovChainLaw_real_forall_forall_lastVisitDelay_le
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ (markovChainLaw π κ).real {ω | ∀ k : ℕ, 1 ≤ k → ∀ i : S,
      ((k : ℤ) - lastVisitBefore ω i k : ℝ) ≤
        (1 + Real.exp 1 * (⨆ z : S, κ.meanHittingTime z i).toReal) *
          (1 + Real.log ((Real.pi ^ 2 / 6) * (Fintype.card S : ℝ) * (k : ℝ) ^ 2 / ε))} :=
  measureReal_ge_one_sub_of_ennreal_ge hε.le
    (Invariant.markovChainLaw_forall_forall_lastVisitDelay_le hπ hε)

end StationaryLastVisit

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section TwoStateWitnesses

private lemma lintegral_fintype_fin_two (f : Fin 2 → ℝ≥0∞) (μ : Measure (Fin 2)) :
    ∫⁻ z : Fin 2, f z ∂μ = f 0 * μ {0} + f 1 * μ {1} := by
  rw [lintegral_fintype, Fin.sum_univ_two]

private lemma fin_two_meanHittingTime_of_ne {κ : Kernel (Fin 2) (Fin 2)} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {x y : Fin 2} (hxy : x ≠ y) {q : ℝ≥0} (hq0 : 0 < q)
    (hqx : κ x {y} = (q : ℝ≥0∞)) : κ.meanHittingTime x y = ((q⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hfin := κ.meanHittingTime_ne_top_of_isIrreducible x y
  have hstep : κ.meanHittingTime x y = 1 + ∫⁻ z : Fin 2, κ.meanHittingTime z y ∂(κ x) := by
    simpa only [meanHittingTime_def] using κ.meanSetHittingTime_eq_one_add_lintegral
      (measurableSet_singleton y) (Set.mem_singleton_iff.not.mpr hxy)
  have hsum : κ x {x} + κ x {y} = 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr hxy) (measurableSet_singleton y),
      show ({x} : Set (Fin 2)) ∪ {y} = Set.univ by
        ext z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all, measure_univ]
  rw [show ∫⁻ z : Fin 2, κ.meanHittingTime z y ∂(κ x) = κ.meanHittingTime x y * κ x {x} by
    rw [lintegral_fintype_fin_two]
    fin_cases x <;> fin_cases y <;> simp_all [meanHittingTime_self, add_comm]] at hstep
  have hmul : κ.meanHittingTime x y * (q : ℝ≥0∞) = 1 :=
    (ENNReal.add_right_inj (ENNReal.mul_ne_top hfin (measure_ne_top _ _))).mp (by
      rw [← mul_add, ← hqx, hsum, mul_one]; nth_rw 1 [hstep]; rw [add_comm])
  calc κ.meanHittingTime x y = (κ.meanHittingTime x y * (q : ℝ≥0∞)) * ((q⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hq0.ne', ENNReal.coe_one, mul_one]
    _ = ((q⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [hmul, one_mul]

private lemma markovChainLaw_const_seq_measure {π : Measure (Fin 2)}
    {κ : Kernel (Fin 2) (Fin 2)} [IsMarkovKernel κ] (a : Fin 2) (m : ℕ) :
    markovChainLaw π κ {w : ℕ → Fin 2 | ∀ j < m + 1, w j = a} = π {a} * (κ a {a}) ^ m := by
  let w0 : Fin (m + 1) → Fin 2 := fun _ ↦ a
  rw [show {w : ℕ → Fin 2 | ∀ j < m + 1, w j = a} =
      (fun (w : ℕ → Fin 2) (j : Fin (m + 1)) ↦ w j.1) ⁻¹' {w0} by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w0]
    exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩,
    ← Measure.map_apply (by fun_prop) (measurableSet_singleton w0),
    markovChainLaw_map_prefix_apply_singleton]; simp [w0]

private lemma fin_two_ne_iff_eq_add_one (a b : Fin 2) : a ≠ b ↔ a = b + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma symTwoState_invariant :
    (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))).Invariant
      (uniformOn (Set.univ : Set (Fin 2))) := by
  rw [ProbabilityTheory.Kernel.Invariant]; ext s hs
  rw [Measure.bind_apply hs (Kernel.const _ _).aemeasurable]; simp [measure_univ]

private lemma symTwoState_isIrreducible :
    IsIrreducible Measure.count (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))) := by
  rw [isIrreducible_count_iff_forall_reaches]; intro i j; rw [Kernel.reaches_def]
  exact ⟨1, by simp [pow_one, uniformOn_univ]⟩

private lemma symTwoState_meanHittingTime_of_ne {z i : Fin 2} (hzi : z ≠ i) :
    (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))).meanHittingTime z i = 2 := by
  have hirr := symTwoState_isIrreducible
  simpa using fin_two_meanHittingTime_of_ne hzi (q := (1 / 2 : ℝ≥0)) (by norm_num)
    (by rw [Kernel.const_apply, uniformOn_univ]; simp)

/-- On the symmetric `2`-state uniform chain on `Fin 2`, the worst-case mean hitting time into any
state `i` equals `2`. -/
theorem symTwoState_iSup_meanHittingTime (i : Fin 2) :
    (⨆ z : Fin 2,
      (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))).meanHittingTime z i) = 2 := by
  refine le_antisymm (iSup_le fun z ↦ ?_) ?_
  · by_cases hzi : z = i
    · rw [hzi, meanHittingTime_self]; exact zero_le
    · rw [symTwoState_meanHittingTime_of_ne hzi]
  · have hne : i + 1 ≠ i := by fin_cases i <;> decide
    exact (symTwoState_meanHittingTime_of_ne hne).symm.le.trans (le_iSup (fun z : Fin 2 ↦
      (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))).meanHittingTime z i) (i + 1))

/-- On the symmetric `2`-state uniform chain on `Fin 2` with uniform stationary law `π`, the
stationary average hitting time `∫⁻ z, κ.meanHittingTime z i ∂π` equals `1`. -/
theorem symTwoState_lintegral_meanHittingTime (i : Fin 2) :
    ∫⁻ z : Fin 2, (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))).meanHittingTime z i
      ∂uniformOn (Set.univ : Set (Fin 2)) = 1 := by
  rw [lintegral_fintype_fin_two]
  have h01 : ∀ x : Fin 2, uniformOn (Set.univ : Set (Fin 2)) {x} = (2 : ℝ≥0∞)⁻¹ := fun x ↦ by
    simp [uniformOn_univ]
  fin_cases i <;> dsimp
  · rw [meanHittingTime_self, symTwoState_meanHittingTime_of_ne (by decide), h01 1, zero_mul,
      zero_add, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  · rw [symTwoState_meanHittingTime_of_ne (by decide), meanHittingTime_self, h01 0, zero_mul,
      add_zero, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- **Positive symmetric `2`-state witness (with `τ = 2`).** For `P = [[1/2, 1/2], [1/2, 1/2]]`
and `π = uniform`, the stationary last-visit delay tail bound holds with `τ = 2`. -/
theorem symTwoState_lastVisitDelay_le_exp_two (i : Fin 2) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
        (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2))))
        {ω | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * 2) + 1)) :=
  Invariant.markovChainLaw_lastVisitDelay_gt_le_exp symTwoState_invariant i (by norm_num)
    (fun z ↦ (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num) ▸
      ((le_iSup (fun w : Fin 2 ↦ (Kernel.const (Fin 2)
        (uniformOn (Set.univ : Set (Fin 2)))).meanHittingTime w i) z).trans_eq
        (symTwoState_iSup_meanHittingTime i))) k hx

/-- **Positive symmetric `2`-state witness (even with `τ = 1`).** For
`P = [[1/2, 1/2], [1/2, 1/2]]`, the exponential tail bound holds even with `τ = 1` for all
`k : ℕ` and `x ≥ 0`. -/
theorem symTwoState_lastVisitDelay_le_exp_one (i : Fin 2) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    markovChainLaw (uniformOn (Set.univ : Set (Fin 2)))
        (Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2))))
        {ω | x < ((k : ℤ) - lastVisitBefore ω i k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x / (1 + Real.exp 1 * 1) + 1)) := by
  set κ := Kernel.const (Fin 2) (uniformOn (Set.univ : Set (Fin 2)))
  set π := uniformOn (Set.univ : Set (Fin 2))
  have hlog2 : 1 / (1 + Real.exp 1) < Real.log 2 := by
    have he2 := Real.exp_one_gt_two
    have hl2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith [show 1 / (1 + Real.exp 1) < 1 / 3 by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith]
  refine stationary_lastVisitDelay_gt_le_of_hitting symTwoState_invariant i
    (B := fun y ↦ ENNReal.ofReal (Real.exp (-y / (1 + Real.exp 1 * 1) + 1)))
    (fun m y hy0 hym ↦ ?_) k hx
  cases m with
  | zero =>
    refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr ?_))
    have hdiv : y / (1 + Real.exp 1 * 1) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith [Real.exp_one_gt_two, show y < 1 by simpa using hym])
    linarith [show -y / (1 + Real.exp 1 * 1) = -(y / (1 + Real.exp 1 * 1)) from neg_div _ _]
  | succ m =>
    rw [show {w : ℕ → Fin 2 | ((m + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun j u ↦ u j) {i} 0 w} =
          {w | ∀ j < m + 1, w j = i + 1} by
        ext w; simp only [Set.mem_ofPred_eq, hittingAfter_coord_ge_iff, Set.mem_singleton_iff,
          fin_two_ne_iff_eq_add_one],
      show markovChainLaw π κ {w | ∀ j < m + 1, w j = i + 1} = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) by
        rw [markovChainLaw_const_seq_measure]; simp [π, κ, uniformOn_univ, pow_succ'],
      show ((2 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (2 : ℝ)⁻¹ by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_inv_of_pos (by norm_num)],
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_exp : (2 : ℝ)⁻¹ ^ (m + 1) = Real.exp (-((m + 1 : ℕ) : ℝ) * Real.log 2) := by
      calc (2 : ℝ)⁻¹ ^ (m + 1) = (Real.exp (-Real.log 2)) ^ (m + 1) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (-Real.log 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((m + 1 : ℕ) : ℝ) * Real.log 2) := by ring_nf
    rw [hpow_exp, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg (m + 1))
    have h2 : y / (1 + Real.exp 1 * 1) < (((m + 1 : ℕ) : ℝ) + 1) / (1 + Real.exp 1) := by
      rw [mul_one]; exact div_lt_div_of_pos_right hym (by positivity)
    have h3 : (1 : ℝ) / (1 + Real.exp 1) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [Real.exp_one_gt_two])
    linarith [show -y / (1 + Real.exp 1 * 1) = -(y / (1 + Real.exp 1 * 1)) from neg_div _ _,
      show ((m + 1 : ℕ) : ℝ) / (1 + Real.exp 1) = ((m + 1 : ℕ) : ℝ) * (1 / (1 + Real.exp 1))
        from div_eq_mul_one_div _ _,
      show (((m + 1 : ℕ) : ℝ) + 1) / (1 + Real.exp 1) =
        ((m + 1 : ℕ) : ℝ) / (1 + Real.exp 1) + 1 / (1 + Real.exp 1) from add_div _ _ _]

/-- Asymmetric `2`-state Markov kernel on `Fin 2` with transition matrix
`[[1 - 1/10000, 1/10000], [1/100, 1 - 1/100]]`. -/
noncomputable def asymTwoStateKernel : Kernel (Fin 2) (Fin 2) :=
  Kernel.ofPMF fun i : Fin 2 ↦ PMF.ofFintype (fun j : Fin 2 ↦
    ((if i = 0 then (if j = 0 then (9999 : ℝ≥0) / 10000 else 1 / 10000)
      else (if j = 0 then (1 : ℝ≥0) / 100 else 99 / 100) : ℝ≥0))) (by
    fin_cases i <;> simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
      (rw [← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num))

/-- Stationary probability measure `(100/101, 1/101)` on `Fin 2` for `asymTwoStateKernel`. -/
noncomputable def asymTwoStateMeasure : Measure (Fin 2) :=
  (PMF.ofFintype (fun j : Fin 2 ↦ ((if j = 0 then (100 : ℝ≥0) / 101 else 1 / 101 : ℝ≥0))) (by
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num)).toMeasure

/-- Definitional expansion of `asymTwoStateKernel`. -/
theorem asymTwoStateKernel_def : asymTwoStateKernel = Kernel.ofPMF fun i : Fin 2 ↦
    PMF.ofFintype (fun j : Fin 2 ↦ ((if i = 0 then (if j = 0 then (9999 : ℝ≥0) / 10000 else
      1 / 10000) else (if j = 0 then (1 : ℝ≥0) / 100 else 99 / 100) : ℝ≥0))) (by
      fin_cases i <;> simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
        (rw [← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num)) := by rfl

/-- Definitional expansion of `asymTwoStateMeasure`. -/
theorem asymTwoStateMeasure_def : asymTwoStateMeasure = (PMF.ofFintype (fun j : Fin 2 ↦
    ((if j = 0 then (100 : ℝ≥0) / 101 else 1 / 101 : ℝ≥0))) (by
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num)).toMeasure := by rfl

instance : IsMarkovKernel asymTwoStateKernel := inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

instance : IsProbabilityMeasure asymTwoStateMeasure :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Transition probabilities of `asymTwoStateKernel`. -/
@[simp, grind =] theorem asymTwoStateKernel_apply_singleton (i j : Fin 2) :
    asymTwoStateKernel i {j} = ((if i = 0 then (if j = 0 then (9999 : ℝ≥0) / 10000 else 1 / 10000)
      else (if j = 0 then (1 : ℝ≥0) / 100 else 99 / 100) : ℝ≥0) : ℝ≥0∞) := by
  simp [asymTwoStateKernel_def, PMF.ofFintype_apply]

/-- Stationary singleton masses of `asymTwoStateMeasure`. -/
@[simp, grind =] theorem asymTwoStateMeasure_apply_singleton (j : Fin 2) :
    asymTwoStateMeasure {j} = ((if j = 0 then (100 : ℝ≥0) / 101 else 1 / 101 : ℝ≥0) : ℝ≥0∞) := by
  rw [asymTwoStateMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.ofFintype_apply]

/-- `asymTwoStateMeasure` is invariant for `asymTwoStateKernel`. -/
theorem asymTwoStateKernel_invariant : asymTwoStateKernel.Invariant asymTwoStateMeasure := by
  rw [ProbabilityTheory.Kernel.Invariant]; refine Measure.ext_iff_singleton.mpr fun j ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton j) asymTwoStateKernel.aemeasurable,
    lintegral_fintype_fin_two]
  fin_cases j <;> simp only [asymTwoStateKernel_apply_singleton,
    asymTwoStateMeasure_apply_singleton, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
    (norm_cast; norm_num)

/-- `asymTwoStateKernel` is irreducible with respect to `Measure.count`. -/
theorem asymTwoStateKernel_isIrreducible : IsIrreducible Measure.count asymTwoStateKernel := by
  rw [isIrreducible_count_iff_forall_reaches]; intro i j; rw [Kernel.reaches_def]
  refine ⟨1, ?_⟩; rw [pow_one]; fin_cases i <;> fin_cases j <;> simp

/-- From state `1`, the expected hitting time of state `0` under `asymTwoStateKernel` is `100`. -/
theorem asymTwoStateKernel_meanHittingTime_one_zero :
    asymTwoStateKernel.meanHittingTime 1 0 = 100 := by
  have hirr := asymTwoStateKernel_isIrreducible
  rw [fin_two_meanHittingTime_of_ne (by decide : (1 : Fin 2) ≠ 0) (q := (1 / 100 : ℝ≥0))
    (by norm_num) (by simp)]; norm_cast; norm_num

/-- The stationary average hitting time of state `0` under `asymTwoStateMeasure` is `< 1`. -/
theorem asymTwoState_lintegral_meanHittingTime_lt_one :
    ∫⁻ z : Fin 2, asymTwoStateKernel.meanHittingTime z 0 ∂asymTwoStateMeasure < 1 := by
  rw [lintegral_fintype_fin_two, meanHittingTime_self, zero_mul, zero_add,
    asymTwoStateKernel_meanHittingTime_one_zero, asymTwoStateMeasure_apply_singleton]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_cast; norm_num

/-- The inverse stationary probability `(asymTwoStateMeasure {0})⁻¹` is strictly less than `2`. -/
theorem asymTwoState_inv_measure_zero_lt_two : (asymTwoStateMeasure {0})⁻¹ < 2 := by
  simp only [asymTwoStateMeasure_apply_singleton, ↓reduceIte]
  rw [← ENNReal.coe_inv (by norm_num)]; norm_cast; norm_num

/-- **Sharpness counterexample (`Fin 2` asymmetric chain).** At `k = 100` and `x = 90`,
`markovChainLaw asymTwoStateMeasure asymTwoStateKernel` gives `{90 < 100 - lastVisitBefore ω 0 100}`
probability `(1 / 101) * (99 / 100) ^ 89 > exp (-90 / (1 + 2 * exp 1) + 1)`, showing worst-case
`⨆ z, κ.meanHittingTime z i` cannot be replaced by the stationary mean (`< 1`) or `(π {i})⁻¹`
(`< 2`). -/
theorem asymTwoState_lastVisitDelay_sharpness :
    ENNReal.ofReal (Real.exp (-90 / (1 + 2 * Real.exp 1) + 1)) <
      markovChainLaw asymTwoStateMeasure asymTwoStateKernel
        {ω | (90 : ℝ) < ((100 : ℤ) - lastVisitBefore ω 0 100 : ℝ)} := by
  have hshift_eq : {ω : ℕ → Fin 2 | (90 : ℝ) < ((100 : ℤ) - lastVisitBefore ω 0 100 : ℝ)} =
      (shift (Fin 2))^[10] ⁻¹' {w : ℕ → Fin 2 | ∀ j < 90, w j = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show (100 : ℤ) = ((100 : ℕ) : ℤ) from rfl,
      lastVisitDelay_gt_iff_forall_Ico_ne (k := 100) (by norm_num : (0 : ℝ) ≤ 90)
        (by norm_num : (90 : ℝ) < ((100 : ℕ) : ℝ)),
      show ⌊(90 : ℝ)⌋₊ = 90 by norm_num, show 100 - 90 = 10 by norm_num]
    refine ⟨fun h j hj ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
    · have hne := h (j + 10) (Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, Nat.add_lt_of_lt_sub hj⟩)
      rw [shift_iterate_apply]
      rcases (by have hv := (ω (j + 10)).isLt; omega :
          (ω (j + 10)).val = 0 ∨ (ω (j + 10)).val = 1) with h0 | h1
      · exact absurd (Fin.ext h0) hne
      · exact Fin.ext h1
    · rw [Finset.mem_Ico] at hℓ
      have h1 := h (ℓ - 10) (Nat.sub_lt_left_of_lt_add hℓ.1 hℓ.2)
      rw [shift_iterate_apply, Nat.sub_add_cancel hℓ.1] at h1; rw [h1]; decide
  have hB : MeasurableSet {w : ℕ → Fin 2 | ∀ j < 90, w j = 1} := by
    rw [show {w : ℕ → Fin 2 | ∀ j < 90, w j = 1} =
        ⋂ j : ℕ, ⋂ (_ : j < 90), (fun w : ℕ → Fin 2 ↦ w j) ⁻¹' {1} by ext w; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton 1).preimage (measurable_pi_apply j)
  have hmp := asymTwoStateKernel_invariant.measurePreserving_shift_markovChainLaw.iterate 10
  rw [hshift_eq, hmp.measure_preimage hB.nullMeasurableSet, show (90 : ℕ) = 89 + 1 from rfl,
    markovChainLaw_const_seq_measure, asymTwoStateMeasure_apply_singleton,
    asymTwoStateKernel_apply_singleton]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ← ENNReal.coe_pow, ← ENNReal.coe_mul]
  have hbern : (11 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ 89 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / 100 by norm_num) 89; norm_num at h1 ⊢
  have hLHS : ENNReal.ofReal (1 / 1000 : ℝ) <
      (((1 / 101 : ℝ≥0) * (99 / 100 : ℝ≥0) ^ 89 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (1 / 1000 : ℝ) = ((1 / 1000 : ℝ≥0) : ℝ) by norm_num,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; push_cast; linarith
  have hRHS : Real.exp (-90 / (1 + 2 * Real.exp 1) + 1) < (1 / 1000 : ℝ) := by
    have he2 := Real.exp_one_gt_two; have he3 := Real.exp_one_lt_three
    have harg : -90 / (1 + 2 * Real.exp 1) + 1 < -11 := by
      have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 90)
        (by positivity : (0 : ℝ) < 1 + 2 * Real.exp 1) (by linarith : 1 + 2 * Real.exp 1 < 7)
      linarith [show -90 / (1 + 2 * Real.exp 1) = -(90 / (1 + 2 * Real.exp 1)) from neg_div _ _]
    have h11 : Real.exp (-11 : ℝ) = Real.exp (-1 : ℝ) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    have hh := pow_lt_pow_left₀ Real.exp_neg_one_lt_half (Real.exp_nonneg _) (by norm_num : 11 ≠ 0)
    exact (Real.exp_lt_exp.mpr harg).trans
      (by linarith [show (1 / 2 : ℝ) ^ 11 < 1 / 1000 by norm_num])
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hRHS).trans hLHS

end TwoStateWitnesses
end Kernel
end PaperLib.ProbabilityTheory
end
