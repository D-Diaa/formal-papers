/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Interval.Finset.Fin
public import PaperLib.Logic.Temporal.Basic

import Mathlib.Algebra.Order.Group.MinMax

/-!
# Quantitative Robustness Semantics and Dynamic-Programming Scans for Signal Temporal Logic

This module develops Donzé–Maler quantitative robustness semantics for bounded-horizon Signal
Temporal Logic (`STLFormula`) together with linear-time dynamic-programming scan operators on
finite discrete horizons `Fin (N + 1)`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Quantitative robustness `STLFormula.robustness` over locally finite bounded linearly ordered time
  domains `T` and linearly ordered abelian groups `R`, complete `@[simp, grind =]` evaluation
  APIs, quantitative derived-connective identities (`imp`, `iff`, `xor`, `«until»`, `untilFull`),
  the sign-product bi-implication formula over strict ordered commutative rings, and quantitative
  Boolean and temporal De Morgan dualities.
- Universal Donzé–Maler soundness (`STLFormula.satisfies_of_robustness_pos`,
  `STLFormula.not_satisfies_of_robustness_neg`), exactness on the positive fragment and on
  nonzero-margin signals, zero-margin boundary sharpness, and $1$-Lipschitz stability
  (`STLFormula.abs_robustness_sub_le`).
- Forward and backward dynamic-programming scans (`TemporalScan.prefixScan`,
  `TemporalScan.suffixScan`, `TemporalScan.windowedForwardScan`,
  `TemporalScan.windowedBackwardScan`) on `Fin (N + 1)`, recurrence uniqueness characterizations,
  extremal exactness, causal prefix collapse (`TemporalScan.prefixScan_max_prefixScan_min_eq_zero`),
  and forward-of-backward persistence exactness
  (`TemporalScan.prefixScan_max_suffixScan_min_last_eq_robustness`).

## Main definitions

- `STLFormula.robustness`: quantitative Donzé–Maler robustness degree `ρ(μ, φ, t) ∈ R`.
- `TemporalScan.prefixScan`, `TemporalScan.suffixScan`: causal forward prefix scan and
  anticausal backward suffix scan on `Fin (N + 1)`.
- `TemporalScan.windowedForwardScan`, `TemporalScan.windowedBackwardScan`: windowed forward and
  backward dynamic-programming scans across an interval window `I : IntervalWindow (Fin (N + 1))`.

## Main results

- `STLFormula.robustness_imp`, `STLFormula.robustness_iff`, `STLFormula.robustness_xor`,
  `STLFormula.robustness_until`, `STLFormula.robustness_untilFull`,
  `STLFormula.robustness_xor_eq_neg_robustness_iff`, `STLFormula.robustness_mapAtom`,
  `STLFormula.robustness_iff_eq_ite_mul_nonneg`: quantitative derived-connective, pullback, and
  sign-product identities.
- `STLFormula.robustness_neg_neg`, `STLFormula.robustness_neg_conj`,
  `STLFormula.robustness_neg_disj`, `STLFormula.robustness_neg_eventually`,
  `STLFormula.robustness_neg_always`, `STLFormula.robustness_neg_alwaysBefore`,
  `STLFormula.robustness_neg_alwaysAfter`, `STLFormula.robustness_neg_eventuallyBefore`,
  `STLFormula.robustness_neg_eventuallyAfter`: quantitative Boolean and temporal De Morgan
  dualities.
- `STLFormula.satisfies_of_robustness_pos`, `STLFormula.not_satisfies_of_robustness_neg`,
  `STLFormula.robustness_pos_iff_satisfies_of_isPositive`,
  `STLFormula.robustness_nonneg_iff_satisfiesNonneg_of_isPositive`,
  `STLFormula.robustness_ne_zero_of_ne_zero`, `STLFormula.robustness_pos_iff_satisfies_of_ne_zero`,
  `STLFormula.satisfies_neg_atom_of_eq_zero`, `STLFormula.satisfies_neg_atom_zero_margin`,
  `STLFormula.abs_robustness_sub_le`: Donzé–Maler soundness, positive and nonzero-margin exactness,
  zero-margin boundary sharpness, and $1$-Lipschitz uniform stability.
- `TemporalScan.eq_prefixScan_iff`, `TemporalScan.eq_suffixScan_iff`,
  `TemporalScan.eq_windowedForwardScan_iff`, `TemporalScan.eq_windowedBackwardScan_iff`:
  recurrence uniqueness characterizations for dynamic-programming scans.
- `TemporalScan.prefixScan_min_eq_inf'`, `TemporalScan.prefixScan_max_eq_sup'`,
  `TemporalScan.suffixScan_min_eq_inf'`, `TemporalScan.suffixScan_max_eq_sup'`,
  `TemporalScan.windowedForwardScan_min_last_eq_inf'`,
  `TemporalScan.windowedForwardScan_max_last_eq_sup'`,
  `TemporalScan.windowedBackwardScan_min_zero_eq_inf'`,
  `TemporalScan.windowedBackwardScan_max_zero_eq_sup'`,
  `TemporalScan.prefixScan_max_prefixScan_min_eq_zero`,
  `TemporalScan.prefixScan_max_suffixScan_min_last_eq_robustness`: extremal exactness, antitone
  prefix collapse, and forward-of-backward persistence exactness.

## References

- A. Donzé and O. Maler, *Robust satisfaction of temporal logic over real-valued signals*,
  Formal Modeling and Analysis of Timed Systems (FORMATS 2010), Lecture Notes in Comput. Sci.
  **6246**, Springer, 2010, 92–106, `doi:10.1007/978-3-642-15297-9_9`.
- N. Mehdipour, C.-I. Vasile, and C. A. Belta, *Arithmetic-geometric mean robustness for control
  from signal temporal logic specifications*, Proc. American Control Conference (ACC), 2019,
  `doi:10.23919/acc.2019.8814487`.
- Y. Gilpin, V. Kurtz, and H. Lin, *A smooth robustness measure of signal temporal logic for
  symbolic control*, IEEE Control Syst. Lett. **5** (2021), no. 1, 241–246,
  `doi:10.1109/lcsys.2020.3001875`.

## Tags

signal temporal logic, quantitative robustness, Donzé-Maler soundness, Lipschitz stability,
dynamic programming scan
-/

public section

namespace STLFormula

section OrderedAddGroupHelpers

variable {ι R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma neg_sup'_eq_inf'_neg (s : Finset ι) (hs : s.Nonempty) (f : ι → R) :
    -s.sup' hs f = s.inf' hs (fun k ↦ -f k) :=
  OrderDual.ofDual_inj.mp
    (Finset.apply_sup'_eq_sup'_comp hs (fun x : R ↦ OrderDual.toDual (-x))
      fun _ _ ↦ congrArg OrderDual.toDual (neg_sup _ _))

private lemma neg_inf'_eq_sup'_neg (s : Finset ι) (hs : s.Nonempty) (f : ι → R) :
    -s.inf' hs f = s.sup' hs (fun k ↦ -f k) :=
  OrderDual.ofDual_inj.mp
    (Finset.apply_inf'_eq_inf'_comp hs (fun x : R ↦ OrderDual.toDual (-x))
      fun _ _ ↦ congrArg OrderDual.toDual (neg_inf _ _))

private lemma abs_sup'_sub_sup'_le (s : Finset ι) (hs : s.Nonempty) (f g : ι → R) {ε : R}
    (hfg : ∀ k ∈ s, |f k - g k| ≤ ε) : |s.sup' hs f - s.sup' hs g| ≤ ε := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add']
    exact Finset.sup'_le hs _ fun k hk ↦
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hfg k hk)).1).trans
        (add_le_add_left (Finset.le_sup' g hk) ε)
  · rw [sub_le_iff_le_add']
    exact Finset.sup'_le hs _ fun k hk ↦
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hfg k hk)).2).trans
        (add_le_add_left (Finset.le_sup' f hk) ε)

private lemma abs_inf'_sub_inf'_le (s : Finset ι) (hs : s.Nonempty) (f g : ι → R) {ε : R}
    (hfg : ∀ k ∈ s, |f k - g k| ≤ ε) : |s.inf' hs f - s.inf' hs g| ≤ ε := by
  have hneg : ∀ k ∈ s, |(-f k) - (-g k)| ≤ ε := fun k hk ↦ by
    simpa only [neg_sub_neg, abs_sub_comm] using hfg k hk
  rw [← neg_neg (s.inf' hs f), ← neg_neg (s.inf' hs g), neg_inf'_eq_sup'_neg,
    neg_inf'_eq_sup'_neg, neg_sub_neg, abs_sub_comm]
  exact abs_sup'_sub_sup'_le s hs (fun k ↦ -f k) (fun k ↦ -g k) hneg

end OrderedAddGroupHelpers

section RobustnessDefsAndPositiveExactness

variable {P Q T R : Type*} [LinearOrder T] [LocallyFiniteOrder T] [OrderBot T] [OrderTop T]
  [AddCommGroup R] [LinearOrder R]

/-- Quantitative Donzé–Maler robustness degree `ρ(μ, φ, t) ∈ R` of `φ : STLFormula P T` at instant
`t : T` for signal `μ : P → T → R`. -/
@[expose] def robustness (μ : P → T → R) : STLFormula P T → T → R
  | atom p, t => μ p t
  | neg φ, t => -robustness μ φ t
  | conj φ ψ, t => min (robustness μ φ t) (robustness μ ψ t)
  | disj φ ψ, t => max (robustness μ φ t) (robustness μ ψ t)
  | eventually I φ, _ => I.toFinset.sup' I.toFinset_nonempty (fun k ↦ robustness μ φ k)
  | always I φ, _ => I.toFinset.inf' I.toFinset_nonempty (fun k ↦ robustness μ φ k)
  | alwaysBefore φ, t =>
      (Finset.Icc ⊥ t).inf' (Finset.nonempty_Icc.2 bot_le) (fun k ↦ robustness μ φ k)
  | alwaysAfter φ, t =>
      (Finset.Icc t ⊤).inf' (Finset.nonempty_Icc.2 le_top) (fun k ↦ robustness μ φ k)
  | eventuallyBefore φ, t =>
      (Finset.Icc ⊥ t).sup' (Finset.nonempty_Icc.2 bot_le) (fun k ↦ robustness μ φ k)
  | eventuallyAfter φ, t =>
      (Finset.Icc t ⊤).sup' (Finset.nonempty_Icc.2 le_top) (fun k ↦ robustness μ φ k)

/-- Structural match expansion of `STLFormula.robustness`. -/
lemma robustness_def (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.robustness μ t = match φ with
      | atom p => μ p t | neg ψ => -ψ.robustness μ t
      | conj ψ χ => min (ψ.robustness μ t) (χ.robustness μ t)
      | disj ψ χ => max (ψ.robustness μ t) (χ.robustness μ t)
      | eventually I ψ => I.toFinset.sup' I.toFinset_nonempty (fun k ↦ ψ.robustness μ k)
      | always I ψ => I.toFinset.inf' I.toFinset_nonempty (fun k ↦ ψ.robustness μ k)
      | alwaysBefore ψ =>
          (Finset.Icc ⊥ t).inf' (Finset.nonempty_Icc.2 bot_le) (fun k ↦ ψ.robustness μ k)
      | alwaysAfter ψ =>
          (Finset.Icc t ⊤).inf' (Finset.nonempty_Icc.2 le_top) (fun k ↦ ψ.robustness μ k)
      | eventuallyBefore ψ =>
          (Finset.Icc ⊥ t).sup' (Finset.nonempty_Icc.2 bot_le) (fun k ↦ ψ.robustness μ k)
      | eventuallyAfter ψ =>
          (Finset.Icc t ⊤).sup' (Finset.nonempty_Icc.2 le_top) (fun k ↦ ψ.robustness μ k) := by
  cases φ <;> rfl

/-- Quantitative robustness of an atomic proposition `atom p`. -/
@[simp, grind =] theorem robustness_atom (μ : P → T → R) (p : P) (t : T) :
    (atom p : STLFormula P T).robustness μ t = μ p t := rfl

/-- Quantitative robustness of Boolean negation `φ.neg`. -/
@[simp, grind =] theorem robustness_neg (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.neg.robustness μ t = -φ.robustness μ t := rfl

/-- Quantitative robustness of Boolean conjunction `φ.conj ψ`. -/
@[simp, grind =] theorem robustness_conj (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.conj ψ).robustness μ t = min (φ.robustness μ t) (ψ.robustness μ t) := rfl

/-- Quantitative robustness of Boolean disjunction `φ.disj ψ`. -/
@[simp, grind =] theorem robustness_disj (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.disj ψ).robustness μ t = max (φ.robustness μ t) (ψ.robustness μ t) := rfl

/-- Quantitative robustness of windowed eventuality `eventually I φ`. -/
@[simp, grind =] theorem robustness_eventually (μ : P → T → R) (I : IntervalWindow T)
    (φ : STLFormula P T) (t : T) :
    (eventually I φ).robustness μ t =
      I.toFinset.sup' I.toFinset_nonempty (fun k ↦ φ.robustness μ k) := rfl

/-- Quantitative robustness of windowed universality `always I φ`. -/
@[simp, grind =] theorem robustness_always (μ : P → T → R) (I : IntervalWindow T)
    (φ : STLFormula P T) (t : T) :
    (always I φ).robustness μ t =
      I.toFinset.inf' I.toFinset_nonempty (fun k ↦ φ.robustness μ k) := rfl

/-- Quantitative robustness of causal-prefix universality `φ.alwaysBefore`. -/
@[simp, grind =] theorem robustness_alwaysBefore (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.alwaysBefore.robustness μ t =
      (Finset.Icc ⊥ t).inf' (Finset.nonempty_Icc.2 bot_le) (fun k ↦ φ.robustness μ k) := rfl

/-- Quantitative robustness of future-suffix universality `φ.alwaysAfter`. -/
@[simp, grind =] theorem robustness_alwaysAfter (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.alwaysAfter.robustness μ t =
      (Finset.Icc t ⊤).inf' (Finset.nonempty_Icc.2 le_top) (fun k ↦ φ.robustness μ k) := rfl

/-- Quantitative robustness of causal-prefix eventuality `φ.eventuallyBefore`. -/
@[simp, grind =] theorem robustness_eventuallyBefore (μ : P → T → R) (φ : STLFormula P T)
    (t : T) :
    φ.eventuallyBefore.robustness μ t =
      (Finset.Icc ⊥ t).sup' (Finset.nonempty_Icc.2 bot_le) (fun k ↦ φ.robustness μ k) := rfl

/-- Quantitative robustness of future-suffix eventuality `φ.eventuallyAfter`. -/
@[simp, grind =] theorem robustness_eventuallyAfter (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.eventuallyAfter.robustness μ t =
      (Finset.Icc t ⊤).sup' (Finset.nonempty_Icc.2 le_top) (fun k ↦ φ.robustness μ k) := rfl

/-- Pullback invariance of `STLFormula.robustness` along `STLFormula.mapAtom`. -/
@[simp, grind =] theorem robustness_mapAtom (ν : Q → T → R) (f : P → Q) (φ : STLFormula P T)
    (t : T) : (φ.mapAtom f).robustness ν t = φ.robustness (fun p s ↦ ν (f p) s) t := by
  induction φ generalizing t <;> simp [*]

/-- Quantitative robustness of material implication `φ.imp ψ`. -/
@[simp, grind =] theorem robustness_imp (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.imp ψ).robustness μ t = max (-φ.robustness μ t) (ψ.robustness μ t) := by
  rw [imp_def, robustness_disj, robustness_neg]

/-- Quantitative robustness of logical bi-implication `φ.iff ψ`. -/
@[simp, grind =] theorem robustness_iff (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.iff ψ).robustness μ t =
      min (max (-φ.robustness μ t) (ψ.robustness μ t))
        (max (-ψ.robustness μ t) (φ.robustness μ t)) := by
  rw [iff_def, robustness_conj, robustness_imp, robustness_imp]

/-- Quantitative robustness of exclusive disjunction `φ.xor ψ`. -/
@[simp, grind =] theorem robustness_xor (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.xor ψ).robustness μ t =
      max (min (φ.robustness μ t) (-ψ.robustness μ t))
        (min (-φ.robustness μ t) (ψ.robustness μ t)) := by
  rw [xor_def, robustness_disj, robustness_conj, robustness_conj, robustness_neg, robustness_neg]

/-- Quantitative robustness of windowed until `STLFormula.«until» I φ ψ`. -/
@[simp, grind =] theorem robustness_until (μ : P → T → R) (I : IntervalWindow T)
    (φ ψ : STLFormula P T) (t : T) :
    («until» I φ ψ).robustness μ t =
      I.toFinset.sup' I.toFinset_nonempty fun k ↦
        min (ψ.robustness μ k)
          ((Finset.Icc ⊥ k).inf' (Finset.nonempty_Icc.2 bot_le) fun s ↦ φ.robustness μ s) := by
  rw [until_def, robustness_eventually]; rfl

/-- Quantitative robustness of full-horizon until `STLFormula.untilFull φ ψ`. -/
@[simp, grind =] theorem robustness_untilFull (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (untilFull φ ψ).robustness μ t =
      (IntervalWindow.full : IntervalWindow T).toFinset.sup'
        IntervalWindow.full.toFinset_nonempty fun k ↦
          min (ψ.robustness μ k)
            ((Finset.Icc ⊥ k).inf' (Finset.nonempty_Icc.2 bot_le) fun s ↦ φ.robustness μ s) := by
  rw [untilFull_def, robustness_until]

/-- Quantitative double-negation involution `ρ(μ, ¬¬φ, t) = ρ(μ, φ, t)`. -/
theorem robustness_neg_neg (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.neg.neg.robustness μ t = φ.robustness μ t :=
  neg_neg (φ.robustness μ t)

/-- Positive-fragment strict exactness: for any positive formula `φ`, `0 < φ.robustness μ t` is
equivalent to `φ.Satisfies μ t`. -/
theorem robustness_pos_iff_satisfies_of_isPositive {μ : P → T → R} {φ : STLFormula P T} {t : T}
    (hpos : φ.IsPositive) : 0 < φ.robustness μ t ↔ φ.Satisfies μ t := by
  induction φ generalizing t with
  | atom _ => rfl
  | neg _ => exact False.elim hpos
  | conj φ ψ ihφ ihψ => rw [robustness_conj, satisfies_conj, lt_min_iff, ihφ hpos.1, ihψ hpos.2]
  | disj φ ψ ihφ ihψ => rw [robustness_disj, satisfies_disj, lt_max_iff, ihφ hpos.1, ihψ hpos.2]
  | eventually I φ ih => simp [Finset.lt_sup'_iff, ih hpos]
  | always I φ ih => simp [Finset.lt_inf'_iff, ih hpos]
  | alwaysBefore φ ih => simp [Finset.lt_inf'_iff, ih hpos]
  | alwaysAfter φ ih => simp [Finset.lt_inf'_iff, ih hpos]
  | eventuallyBefore φ ih => simp [Finset.lt_sup'_iff, ih hpos]
  | eventuallyAfter φ ih => simp [Finset.lt_sup'_iff, ih hpos]

/-- Positive-fragment nonnegative exactness: for any positive formula `φ`, `0 ≤ φ.robustness μ t`
is equivalent to `φ.SatisfiesNonneg μ t`. -/
theorem robustness_nonneg_iff_satisfiesNonneg_of_isPositive {μ : P → T → R} {φ : STLFormula P T}
    {t : T} (hpos : φ.IsPositive) : 0 ≤ φ.robustness μ t ↔ φ.SatisfiesNonneg μ t := by
  induction φ generalizing t with
  | atom _ => rfl
  | neg _ => exact False.elim hpos
  | conj φ ψ ihφ ihψ =>
    rw [robustness_conj, satisfiesNonneg_conj, le_min_iff, ihφ hpos.1, ihψ hpos.2]
  | disj φ ψ ihφ ihψ =>
    rw [robustness_disj, satisfiesNonneg_disj, le_max_iff, ihφ hpos.1, ihψ hpos.2]
  | eventually I φ ih => simp [Finset.le_sup'_iff, ih hpos]
  | always I φ ih => simp [Finset.le_inf'_iff, ih hpos]
  | alwaysBefore φ ih => simp [Finset.le_inf'_iff, ih hpos]
  | alwaysAfter φ ih => simp [Finset.le_inf'_iff, ih hpos]
  | eventuallyBefore φ ih => simp [Finset.le_sup'_iff, ih hpos]
  | eventuallyAfter φ ih => simp [Finset.le_sup'_iff, ih hpos]

private lemma sup'_ne_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → R)
    (hf : ∀ k, f k ≠ 0) : s.sup' hs f ≠ 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hs f; exact hk ▸ hf k

private lemma inf'_ne_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → R)
    (hf : ∀ k, f k ≠ 0) : s.inf' hs f ≠ 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hs f; exact hk ▸ hf k

/-- Nonzero atomic margins propagate through every `STLFormula`: if `μ p s ≠ 0` everywhere, then
`φ.robustness μ t ≠ 0`. -/
theorem robustness_ne_zero_of_ne_zero {μ : P → T → R} (hne : ∀ p s, μ p s ≠ 0)
    (φ : STLFormula P T) (t : T) : φ.robustness μ t ≠ 0 := by
  induction φ generalizing t with
  | atom p => exact hne p t
  | neg φ ih => exact neg_ne_zero.mpr (ih t)
  | conj φ ψ ihφ ihψ =>
    rcases min_choice (φ.robustness μ t) (ψ.robustness μ t) with h | h <;>
      simpa only [robustness_conj, h] using (by first | exact ihφ t | exact ihψ t)
  | disj φ ψ ihφ ihψ =>
    rcases max_choice (φ.robustness μ t) (ψ.robustness μ t) with h | h <;>
      simpa only [robustness_disj, h] using (by first | exact ihφ t | exact ihψ t)
  | eventually I φ ih => exact sup'_ne_zero _ _ _ ih
  | always I φ ih => exact inf'_ne_zero _ _ _ ih
  | alwaysBefore φ ih => exact inf'_ne_zero _ _ _ ih
  | alwaysAfter φ ih => exact inf'_ne_zero _ _ _ ih
  | eventuallyBefore φ ih => exact sup'_ne_zero _ _ _ ih
  | eventuallyAfter φ ih => exact sup'_ne_zero _ _ _ ih

end RobustnessDefsAndPositiveExactness

section RobustnessOrderedGroup

variable {P T R : Type*} [LinearOrder T] [LocallyFiniteOrder T] [OrderBot T] [OrderTop T]
  [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Quantitative equivalence between `φ.xor ψ` and `(φ.iff ψ).neg`. -/
theorem robustness_xor_eq_neg_robustness_iff (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.xor ψ).robustness μ t = (φ.iff ψ).neg.robustness μ t := by
  simp only [robustness_xor, robustness_neg, robustness_iff, ← max_neg_neg, ← min_neg_neg, neg_neg,
    min_comm]

/-- Quantitative De Morgan duality for `¬(φ ∧ ψ)`. -/
theorem robustness_neg_conj (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.conj ψ).neg.robustness μ t = (φ.neg.disj ψ.neg).robustness μ t := by
  simp only [robustness_neg, robustness_conj, robustness_disj, max_neg_neg]

/-- Quantitative De Morgan duality for `¬(φ ∨ ψ)`. -/
theorem robustness_neg_disj (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.disj ψ).neg.robustness μ t = (φ.neg.conj ψ.neg).robustness μ t := by
  simp only [robustness_neg, robustness_disj, robustness_conj, min_neg_neg]

/-- Quantitative De Morgan duality for `¬(◇_I φ)`. -/
theorem robustness_neg_eventually (μ : P → T → R) (I : IntervalWindow T) (φ : STLFormula P T)
    (t : T) : (eventually I φ).neg.robustness μ t = (always I φ.neg).robustness μ t := by
  rw [robustness_neg, robustness_eventually, robustness_always, neg_sup'_eq_inf'_neg]; rfl

/-- Quantitative De Morgan duality for `¬(□_I φ)`. -/
theorem robustness_neg_always (μ : P → T → R) (I : IntervalWindow T) (φ : STLFormula P T)
    (t : T) : (always I φ).neg.robustness μ t = (eventually I φ.neg).robustness μ t := by
  rw [robustness_neg, robustness_always, robustness_eventually, neg_inf'_eq_sup'_neg]; rfl

/-- Quantitative De Morgan duality for `¬(□_{≤} φ)`. -/
theorem robustness_neg_alwaysBefore (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.alwaysBefore.neg.robustness μ t = φ.neg.eventuallyBefore.robustness μ t := by
  rw [robustness_neg, robustness_alwaysBefore, robustness_eventuallyBefore, neg_inf'_eq_sup'_neg]
  rfl

/-- Quantitative De Morgan duality for `¬(□_{≥} φ)`. -/
theorem robustness_neg_alwaysAfter (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.alwaysAfter.neg.robustness μ t = φ.neg.eventuallyAfter.robustness μ t := by
  rw [robustness_neg, robustness_alwaysAfter, robustness_eventuallyAfter, neg_inf'_eq_sup'_neg]; rfl

/-- Quantitative De Morgan duality for `¬(◇_{≤} φ)`. -/
theorem robustness_neg_eventuallyBefore (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.eventuallyBefore.neg.robustness μ t = φ.neg.alwaysBefore.robustness μ t := by
  rw [robustness_neg, robustness_eventuallyBefore, robustness_alwaysBefore, neg_sup'_eq_inf'_neg]
  rfl

/-- Quantitative De Morgan duality for `¬(◇_{≥} φ)`. -/
theorem robustness_neg_eventuallyAfter (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.eventuallyAfter.neg.robustness μ t = φ.neg.alwaysAfter.robustness μ t := by
  rw [robustness_neg, robustness_eventuallyAfter, robustness_alwaysAfter, neg_sup'_eq_inf'_neg]; rfl

private lemma sound_sup' {ι S : Type*} [Zero S] [LinearOrder S] {s : Finset ι} (hs : s.Nonempty)
    {Q : ι → Prop} {g : ι → S} {P_sat : ι → Prop} (hmem : ∀ k, k ∈ s ↔ Q k)
    (ih : ∀ k, (0 < g k → P_sat k) ∧ (g k < 0 → ¬ P_sat k)) :
    (0 < s.sup' hs g → ∃ k, Q k ∧ P_sat k) ∧ (s.sup' hs g < 0 → ¬ ∃ k, Q k ∧ P_sat k) := by
  rw [Finset.lt_sup'_iff, Finset.sup'_lt_iff]
  exact ⟨fun ⟨k, hk, hp⟩ ↦ ⟨k, (hmem k).1 hk, (ih k).1 hp⟩,
    fun hall ⟨k, hq, hs_k⟩ ↦ (ih k).2 (hall k ((hmem k).2 hq)) hs_k⟩

private lemma sound_inf' {ι S : Type*} [Zero S] [LinearOrder S] {s : Finset ι} (hs : s.Nonempty)
    {Q : ι → Prop} {g : ι → S} {P_sat : ι → Prop} (hmem : ∀ k, k ∈ s ↔ Q k)
    (ih : ∀ k, (0 < g k → P_sat k) ∧ (g k < 0 → ¬ P_sat k)) :
    (0 < s.inf' hs g → ∀ k, Q k → P_sat k) ∧ (s.inf' hs g < 0 → ¬ ∀ k, Q k → P_sat k) := by
  rw [Finset.lt_inf'_iff, Finset.inf'_lt_iff]
  exact ⟨fun hall k hq ↦ (ih k).1 (hall k ((hmem k).2 hq)),
    fun ⟨k, hk, hn⟩ hall ↦ (ih k).2 hn (hall k ((hmem k).1 hk))⟩

private lemma sound_pos_and_neg (μ : P → T → R) (φ : STLFormula P T) :
    ∀ t : T, (0 < φ.robustness μ t → φ.Satisfies μ t) ∧
      (φ.robustness μ t < 0 → ¬ φ.Satisfies μ t) := by
  induction φ with
  | atom p => exact fun t ↦ ⟨id, fun hlt hgt ↦ lt_asymm hlt hgt⟩
  | neg φ ih =>
    exact fun t ↦ ⟨fun h ↦ (ih t).2 (neg_pos.mp h), fun h hnot ↦ hnot ((ih t).1 (neg_lt_zero.mp h))⟩
  | conj φ ψ ihφ ihψ =>
    intro t; rw [robustness_conj, satisfies_conj, lt_min_iff, min_lt_iff]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(ihφ t).1 h₁, (ihψ t).1 h₂⟩,
      fun h ⟨h₁, h₂⟩ ↦ h.elim (fun ha ↦ (ihφ t).2 ha h₁) fun hb ↦ (ihψ t).2 hb h₂⟩
  | disj φ ψ ihφ ihψ =>
    intro t; rw [robustness_disj, satisfies_disj, lt_max_iff, max_lt_iff]
    exact ⟨fun h ↦ h.elim (fun ha ↦ Or.inl ((ihφ t).1 ha)) fun hb ↦ Or.inr ((ihψ t).1 hb),
      fun ⟨ha, hb⟩ h ↦ h.elim ((ihφ t).2 ha) ((ihψ t).2 hb)⟩
  | eventually I φ ih => exact fun _ ↦ sound_sup' _ (fun _ ↦ IntervalWindow.mem_toFinset) ih
  | always I φ ih => exact fun _ ↦ sound_inf' _ (fun _ ↦ IntervalWindow.mem_toFinset) ih
  | alwaysBefore φ ih => exact fun _ ↦ sound_inf' _ (fun _ ↦ by simp) ih
  | alwaysAfter φ ih => exact fun _ ↦ sound_inf' _ (fun _ ↦ by simp) ih
  | eventuallyBefore φ ih => exact fun _ ↦ sound_sup' _ (fun _ ↦ by simp) ih
  | eventuallyAfter φ ih => exact fun _ ↦ sound_sup' _ (fun _ ↦ by simp) ih

/-- Donzé–Maler positive soundness: strict positive robustness certifies signal satisfaction for
every `STLFormula`. -/
theorem satisfies_of_robustness_pos {μ : P → T → R} {φ : STLFormula P T} {t : T}
    (h : 0 < φ.robustness μ t) : φ.Satisfies μ t :=
  (sound_pos_and_neg μ φ t).1 h

/-- Donzé–Maler negative soundness: strict negative robustness certifies signal refutation for
every `STLFormula`. -/
theorem not_satisfies_of_robustness_neg {μ : P → T → R} {φ : STLFormula P T} {t : T}
    (h : φ.robustness μ t < 0) : ¬ φ.Satisfies μ t :=
  (sound_pos_and_neg μ φ t).2 h

/-- Nonzero-margin exactness: if `μ p s ≠ 0` everywhere, then `0 < φ.robustness μ t` is equivalent
to `φ.Satisfies μ t` for every formula `φ` (including formulas with negation). -/
theorem robustness_pos_iff_satisfies_of_ne_zero {μ : P → T → R} (hne : ∀ p s, μ p s ≠ 0)
    (φ : STLFormula P T) (t : T) : 0 < φ.robustness μ t ↔ φ.Satisfies μ t := by
  refine ⟨satisfies_of_robustness_pos, fun hsat ↦ ?_⟩
  rcases lt_or_gt_of_ne (robustness_ne_zero_of_ne_zero hne φ t) with hlt | hgt
  · exact False.elim (not_satisfies_of_robustness_neg hlt hsat)
  · exact hgt

/-- Non-expansiveness ($1$-Lipschitz stability) of quantitative robustness in the uniform signal
metric: pointwise signal perturbations bounded by `ε` perturb `φ.robustness` by at most `ε`. -/
theorem abs_robustness_sub_le {μ₁ μ₂ : P → T → R} {ε : R}
    (hμ : ∀ p s, |μ₁ p s - μ₂ p s| ≤ ε) (φ : STLFormula P T) (t : T) :
    |φ.robustness μ₁ t - φ.robustness μ₂ t| ≤ ε := by
  induction φ generalizing t with
  | atom p => exact hμ p t
  | neg φ ih => simpa only [robustness_neg, neg_sub_neg, abs_sub_comm] using ih t
  | conj φ ψ ihφ ihψ =>
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (ihφ t) (ihψ t))
  | disj φ ψ ihφ ihψ =>
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (ihφ t) (ihψ t))
  | eventually I φ ih => exact abs_sup'_sub_sup'_le _ _ _ _ fun k _ ↦ ih k
  | always I φ ih => exact abs_inf'_sub_inf'_le _ _ _ _ fun k _ ↦ ih k
  | alwaysBefore φ ih => exact abs_inf'_sub_inf'_le _ _ _ _ fun k _ ↦ ih k
  | alwaysAfter φ ih => exact abs_inf'_sub_inf'_le _ _ _ _ fun k _ ↦ ih k
  | eventuallyBefore φ ih => exact abs_sup'_sub_sup'_le _ _ _ _ fun k _ ↦ ih k
  | eventuallyAfter φ ih => exact abs_sup'_sub_sup'_le _ _ _ _ fun k _ ↦ ih k

end RobustnessOrderedGroup

section SignProductBiImplication

variable {P T R : Type*} [LinearOrder T] [LocallyFiniteOrder T] [OrderBot T] [OrderTop T]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma min_max_neg_eq_ite_mul_nonneg (a b : R) :
    min (max (-a) b) (max (-b) a) = if 0 ≤ a * b then min |a| |b| else -min |a| |b| := by
  have step : ∀ {x y : R} (_ : x ≤ 0) (_ : 0 ≤ y),
      min (max (-x) y) (max (-y) x) =
        if 0 ≤ x * y then min |x| |y| else -min |x| |y| := by
    intro x y hx hy
    rw [abs_of_nonpos hx, abs_of_nonneg hy]
    rcases eq_or_lt_of_le hx with rfl | hx'
    · simp [hy, neg_nonpos.mpr hy]
    rcases eq_or_lt_of_le hy with rfl | hy'
    · simp [hx'.le]
    have hab : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_neg_of_pos hx' hy')
    have hle : max (-y) x ≤ max (-x) y :=
      (max_lt (neg_lt_zero.mpr hy') hx').le.trans (hy'.le.trans (le_max_right _ _))
    rw [ite_eq_right hab, min_eq_right hle, ← max_neg_neg, neg_neg, max_comm]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [ite_eq_left (mul_nonneg_of_nonpos_of_nonpos ha hb), abs_of_nonpos ha, abs_of_nonpos hb,
      max_eq_left (hb.trans (neg_nonneg.mpr ha)), max_eq_left (ha.trans (neg_nonneg.mpr hb))]
  · exact step ha hb
  · simpa only [min_comm, mul_comm] using step hb ha
  · rw [ite_eq_left (mul_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb,
      max_eq_right ((neg_nonpos.mpr ha).trans hb), max_eq_right ((neg_nonpos.mpr hb).trans ha),
      min_comm]

/-- Sign-product characterization of `φ.iff ψ` robustness over any linearly ordered strict ordered
commutative ring `R`. -/
theorem robustness_iff_eq_ite_mul_nonneg (μ : P → T → R) (φ ψ : STLFormula P T) (t : T) :
    (φ.iff ψ).robustness μ t =
      if 0 ≤ φ.robustness μ t * ψ.robustness μ t then
        min |φ.robustness μ t| |ψ.robustness μ t|
      else
        -min |φ.robustness μ t| |ψ.robustness μ t| := by
  rw [robustness_iff, min_max_neg_eq_ite_mul_nonneg]

end SignProductBiImplication

section ZeroMarginSharpness

/-- Zero-margin boundary sharpness for any horizon `Fin (N + 1)`: whenever `μ () 0 = (0 : ℤ)`,
`(neg (atom ())).Satisfies μ 0` holds while `0 < (neg (atom ())).robustness μ 0` fails. -/
theorem satisfies_neg_atom_of_eq_zero {N : ℕ} {μ : Unit → Fin (N + 1) → ℤ} (hμ : μ () 0 = 0) :
    (neg (atom () : STLFormula Unit (Fin (N + 1)))).Satisfies μ 0 ∧
      ¬ 0 < (neg (atom () : STLFormula Unit (Fin (N + 1)))).robustness μ 0 := by
  simp [hμ]

/-- Concrete zero-margin witness at `μ () 0 = (0 : ℤ)` on `Fin 1` showing that positivity and
nonzero-margin hypotheses in Donzé–Maler exactness cannot be omitted. -/
theorem satisfies_neg_atom_zero_margin :
    let μ : Unit → Fin 1 → ℤ := fun _ _ ↦ 0
    μ () 0 = 0 ∧
      (neg (atom () : STLFormula Unit (Fin 1))).Satisfies μ 0 ∧
      ¬ 0 < (neg (atom () : STLFormula Unit (Fin 1))).robustness μ 0 :=
  ⟨rfl, satisfies_neg_atom_of_eq_zero rfl⟩

end ZeroMarginSharpness

end STLFormula

namespace TemporalScan

section ScanRecurrences

variable {N : ℕ} {α : Type*}

/-- Causal forward prefix scan on `Fin (N + 1)`: `0 ↦ v 0` and
`k.succ ↦ χ (prefixScan χ v k.castSucc) (v k.succ)`. -/
@[expose] def prefixScan (χ : α → α → α) (v : Fin (N + 1) → α) : Fin (N + 1) → α :=
  Fin.induction (v 0) fun k acc ↦ χ acc (v k.succ)

/-- Definitional formula for `TemporalScan.prefixScan`. -/
lemma prefixScan_def (χ : α → α → α) (v : Fin (N + 1) → α) :
    prefixScan χ v = Fin.induction (v 0) (fun k acc ↦ χ acc (v k.succ)) := rfl

/-- Initial value of `TemporalScan.prefixScan` at `0`. -/
@[simp, grind =] theorem prefixScan_zero (χ : α → α → α) (v : Fin (N + 1) → α) :
    prefixScan χ v 0 = v 0 := Fin.induction_zero _ _

/-- Step recurrence of `TemporalScan.prefixScan` at `k.succ`. -/
@[simp, grind =] theorem prefixScan_succ (χ : α → α → α) (v : Fin (N + 1) → α) (k : Fin N) :
    prefixScan χ v k.succ = χ (prefixScan χ v k.castSucc) (v k.succ) := Fin.induction_succ _ _ k

/-- Uniqueness characterization of `TemporalScan.prefixScan` by its initial and step equations. -/
theorem eq_prefixScan_iff {χ : α → α → α} {v w : Fin (N + 1) → α} :
    w = prefixScan χ v ↔
      w 0 = v 0 ∧ ∀ k : Fin N, w k.succ = χ (w k.castSucc) (v k.succ) := by
  refine ⟨fun h ↦ h ▸ ⟨prefixScan_zero χ v, prefixScan_succ χ v⟩, fun ⟨h0, hstep⟩ ↦ ?_⟩
  funext k; induction k using Fin.induction with
  | zero => exact h0.trans (prefixScan_zero χ v).symm
  | succ j ih => rw [hstep j, ih, prefixScan_succ]

/-- Anticausal backward suffix scan on `Fin (N + 1)`: `Fin.last N ↦ v (Fin.last N)` and
`k.castSucc ↦ χ (suffixScan χ v k.succ) (v k.castSucc)`. -/
@[expose] def suffixScan (χ : α → α → α) (v : Fin (N + 1) → α) : Fin (N + 1) → α :=
  Fin.reverseInduction (v (Fin.last N)) fun k acc ↦ χ acc (v k.castSucc)

/-- Definitional formula for `TemporalScan.suffixScan`. -/
lemma suffixScan_def (χ : α → α → α) (v : Fin (N + 1) → α) :
    suffixScan χ v = Fin.reverseInduction (v (Fin.last N)) (fun k acc ↦ χ acc (v k.castSucc)) :=
  rfl

/-- Terminal value of `TemporalScan.suffixScan` at `Fin.last N`. -/
@[simp, grind =] theorem suffixScan_last (χ : α → α → α) (v : Fin (N + 1) → α) :
    suffixScan χ v (Fin.last N) = v (Fin.last N) := Fin.reverseInduction_last

/-- Backward step recurrence of `TemporalScan.suffixScan` at `k.castSucc`. -/
@[simp, grind =] theorem suffixScan_castSucc (χ : α → α → α) (v : Fin (N + 1) → α) (k : Fin N) :
    suffixScan χ v k.castSucc = χ (suffixScan χ v k.succ) (v k.castSucc) :=
  Fin.reverseInduction_castSucc k

/-- Uniqueness characterization of `TemporalScan.suffixScan` by its terminal and backward-step
equations. -/
theorem eq_suffixScan_iff {χ : α → α → α} {v w : Fin (N + 1) → α} :
    w = suffixScan χ v ↔
      w (Fin.last N) = v (Fin.last N) ∧
        ∀ k : Fin N, w k.castSucc = χ (w k.succ) (v k.castSucc) := by
  refine ⟨fun h ↦ h ▸ ⟨suffixScan_last χ v, suffixScan_castSucc χ v⟩, fun ⟨hN, hstep⟩ ↦ ?_⟩
  funext k; induction k using Fin.reverseInduction with
  | last => exact hN.trans (suffixScan_last χ v).symm
  | cast j ih => rw [hstep j, ih, suffixScan_castSucc]

/-- Windowed forward dynamic-programming scan across `I : IntervalWindow (Fin (N + 1))`, holding
`v I.lower` on `[0, I.lower]`, aggregating across `(I.lower, I.upper]`, and clamping above
`I.upper`. -/
@[expose] def windowedForwardScan (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) : Fin (N + 1) → α :=
  Fin.induction (v I.lower) fun k acc ↦
    if I.lower ≤ k.castSucc ∧ k.castSucc < I.upper then χ acc (v k.succ) else acc

/-- Definitional formula for `TemporalScan.windowedForwardScan`. -/
lemma windowedForwardScan_def (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) :
    windowedForwardScan χ I v = Fin.induction (v I.lower) (fun k acc ↦
      if I.lower ≤ k.castSucc ∧ k.castSucc < I.upper then χ acc (v k.succ) else acc) := rfl

/-- Initial value of `TemporalScan.windowedForwardScan` at `0`. -/
@[simp, grind =] theorem windowedForwardScan_zero (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) : windowedForwardScan χ I v 0 = v I.lower := Fin.induction_zero _ _

/-- Raw step equation of `TemporalScan.windowedForwardScan` at `k.succ`. -/
theorem windowedForwardScan_succ (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) (k : Fin N) :
    windowedForwardScan χ I v k.succ =
      if I.lower ≤ k.castSucc ∧ k.castSucc < I.upper then
        χ (windowedForwardScan χ I v k.castSucc) (v k.succ)
      else windowedForwardScan χ I v k.castSucc :=
  Fin.induction_succ _ _ k

/-- Pre-window initialization clause: `windowedForwardScan χ I v k = v I.lower` for all
`k ≤ I.lower`. -/
theorem windowedForwardScan_eq_of_le_lower (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) {k : Fin (N + 1)} (hk : k ≤ I.lower) :
    windowedForwardScan χ I v k = v I.lower := by
  induction k using Fin.induction with
  | zero => exact windowedForwardScan_zero χ I v
  | succ j ih =>
    have hjlt : j.castSucc < I.lower := j.castSucc_lt_succ.trans_le hk
    rw [windowedForwardScan_succ, ite_eq_right (fun h ↦ not_le_of_gt hjlt h.1)]; exact ih hjlt.le

/-- Active-window propagation clause for `TemporalScan.windowedForwardScan`. -/
theorem windowedForwardScan_succ_of_mem (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) (k : Fin N) (hlow : I.lower ≤ k.castSucc)
    (hup : k.castSucc < I.upper) :
    windowedForwardScan χ I v k.succ = χ (windowedForwardScan χ I v k.castSucc) (v k.succ) := by
  rw [windowedForwardScan_succ, ite_eq_left ⟨hlow, hup⟩]

/-- Post-window clamping clause: `windowedForwardScan χ I v k = windowedForwardScan χ I v I.upper`
for all `k > I.upper`. -/
theorem windowedForwardScan_eq_of_upper_lt (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) {k : Fin (N + 1)} (hk : I.upper < k) :
    windowedForwardScan χ I v k = windowedForwardScan χ I v I.upper := by
  induction k using Fin.induction with
  | zero => exact absurd hk (not_lt_of_ge (Fin.zero_le I.upper))
  | succ j ih =>
    have hjge : I.upper ≤ j.castSucc := Fin.le_castSucc_iff.mpr hk
    rw [windowedForwardScan_succ, ite_eq_right (fun h ↦ not_lt_of_ge hjge h.2)]
    exact (eq_or_lt_of_le hjge).elim (fun h ↦ by rw [h]) ih

/-- Uniqueness characterization of `TemporalScan.windowedForwardScan`: a trajectory `w` satisfies
the pre-window, active-window, and post-window clauses if and only if
`w = windowedForwardScan χ I v`. -/
theorem eq_windowedForwardScan_iff {χ : α → α → α} {I : IntervalWindow (Fin (N + 1))}
    {v w : Fin (N + 1) → α} :
    ((∀ k ≤ I.lower, w k = v I.lower) ∧
      (∀ k : Fin N, I.lower ≤ k.castSucc → k.castSucc < I.upper →
        w k.succ = χ (w k.castSucc) (v k.succ)) ∧
      (∀ k, I.upper < k → w k = w I.upper)) ↔
      w = windowedForwardScan χ I v := by
  refine ⟨fun ⟨hlow, hmid, hup⟩ ↦ ?_, fun h ↦ ?_⟩
  · funext k; induction k using Fin.induction with
    | zero => rw [hlow 0 (Fin.zero_le I.lower), windowedForwardScan_zero]
    | succ j ih =>
      by_cases hjlow : j.castSucc < I.lower
      · have hjsucc : j.succ ≤ I.lower := Fin.castSucc_lt_iff_succ_le.mp hjlow
        rw [hlow j.succ hjsucc, windowedForwardScan_eq_of_le_lower χ I v hjsucc]
      · have hjge : I.lower ≤ j.castSucc := not_lt.mp hjlow
        by_cases hjup : j.castSucc < I.upper
        · rw [hmid j hjge hjup, ih, windowedForwardScan_succ_of_mem χ I v j hjge hjup]
        · have hjup_le : I.upper ≤ j.castSucc := not_lt.mp hjup
          have hw : w j.succ = w j.castSucc := by
            rw [hup j.succ (hjup_le.trans_lt j.castSucc_lt_succ)]
            rcases eq_or_lt_of_le hjup_le with heq | hlt
            · rw [heq]
            · rw [hup j.castSucc hlt]
          rw [hw, ih, windowedForwardScan_succ, ite_eq_right (fun hc ↦ hjup hc.2)]
  · subst h
    exact ⟨fun _ hk ↦ windowedForwardScan_eq_of_le_lower χ I v hk,
      windowedForwardScan_succ_of_mem χ I v, fun _ hk ↦ windowedForwardScan_eq_of_upper_lt χ I v hk⟩

/-- Windowed backward dynamic-programming scan across `I : IntervalWindow (Fin (N + 1))`, holding
`v I.upper` on `[I.upper, N]`, aggregating backward across `[I.lower, I.upper)`, and clamping
below `I.lower`. -/
@[expose] def windowedBackwardScan (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) : Fin (N + 1) → α :=
  Fin.reverseInduction (v I.upper) fun k acc ↦
    if I.lower ≤ k.castSucc ∧ k.castSucc < I.upper then χ acc (v k.castSucc) else acc

/-- Definitional formula for `TemporalScan.windowedBackwardScan`. -/
lemma windowedBackwardScan_def (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) :
    windowedBackwardScan χ I v = Fin.reverseInduction (v I.upper) (fun k acc ↦
      if I.lower ≤ k.castSucc ∧ k.castSucc < I.upper then χ acc (v k.castSucc) else acc) := rfl

/-- Terminal value of `TemporalScan.windowedBackwardScan` at `Fin.last N`. -/
@[simp, grind =] theorem windowedBackwardScan_last (χ : α → α → α)
    (I : IntervalWindow (Fin (N + 1))) (v : Fin (N + 1) → α) :
    windowedBackwardScan χ I v (Fin.last N) = v I.upper := Fin.reverseInduction_last

/-- Raw backward step equation of `TemporalScan.windowedBackwardScan` at `k.castSucc`. -/
theorem windowedBackwardScan_castSucc (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) (k : Fin N) :
    windowedBackwardScan χ I v k.castSucc =
      if I.lower ≤ k.castSucc ∧ k.castSucc < I.upper then
        χ (windowedBackwardScan χ I v k.succ) (v k.castSucc)
      else windowedBackwardScan χ I v k.succ :=
  Fin.reverseInduction_castSucc k

/-- Post-window initialization clause: `windowedBackwardScan χ I v k = v I.upper` for all
`I.upper ≤ k`. -/
theorem windowedBackwardScan_eq_of_upper_le (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) {k : Fin (N + 1)} (hk : I.upper ≤ k) :
    windowedBackwardScan χ I v k = v I.upper := by
  induction k using Fin.reverseInduction with
  | last => exact windowedBackwardScan_last χ I v
  | cast j ih =>
    rw [windowedBackwardScan_castSucc, ite_eq_right (fun h ↦ not_lt_of_ge hk h.2)]
    exact ih (hk.trans j.castSucc_lt_succ.le)

/-- Active-window backward propagation clause for `TemporalScan.windowedBackwardScan`. -/
theorem windowedBackwardScan_castSucc_of_mem (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) (k : Fin N) (hlow : I.lower ≤ k.castSucc)
    (hup : k.castSucc < I.upper) :
    windowedBackwardScan χ I v k.castSucc =
      χ (windowedBackwardScan χ I v k.succ) (v k.castSucc) := by
  rw [windowedBackwardScan_castSucc, ite_eq_left ⟨hlow, hup⟩]

/-- Pre-window clamping clause:
`windowedBackwardScan χ I v k = windowedBackwardScan χ I v I.lower` for all `k < I.lower`. -/
theorem windowedBackwardScan_eq_of_lt_lower (χ : α → α → α) (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) {k : Fin (N + 1)} (hk : k < I.lower) :
    windowedBackwardScan χ I v k = windowedBackwardScan χ I v I.lower := by
  induction k using Fin.reverseInduction with
  | last => exact absurd hk (not_lt_of_ge (Fin.le_last I.lower))
  | cast j ih =>
    rw [windowedBackwardScan_castSucc, ite_eq_right (fun h ↦ not_le_of_gt hk h.1)]
    exact (eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.mp hk)).elim (fun h ↦ by rw [h]) ih

/-- Uniqueness characterization of `TemporalScan.windowedBackwardScan`: a trajectory `w` satisfies
the post-window, active-window, and pre-window clauses if and only if
`w = windowedBackwardScan χ I v`. -/
theorem eq_windowedBackwardScan_iff {χ : α → α → α} {I : IntervalWindow (Fin (N + 1))}
    {v w : Fin (N + 1) → α} :
    ((∀ k, I.upper ≤ k → w k = v I.upper) ∧
      (∀ k : Fin N, I.lower ≤ k.castSucc → k.castSucc < I.upper →
        w k.castSucc = χ (w k.succ) (v k.castSucc)) ∧
      (∀ k < I.lower, w k = w I.lower)) ↔
      w = windowedBackwardScan χ I v := by
  refine ⟨fun ⟨hup, hmid, hlow⟩ ↦ ?_, fun h ↦ ?_⟩
  · funext k; induction k using Fin.reverseInduction with
    | last => rw [hup (Fin.last N) (Fin.le_last I.upper), windowedBackwardScan_last]
    | cast j ih =>
      by_cases hjup : I.upper ≤ j.castSucc
      · rw [hup j.castSucc hjup, windowedBackwardScan_eq_of_upper_le χ I v hjup]
      · have hjlt : j.castSucc < I.upper := not_le.mp hjup
        by_cases hjlow : I.lower ≤ j.castSucc
        · rw [hmid j hjlow hjlt, ih, windowedBackwardScan_castSucc_of_mem χ I v j hjlow hjlt]
        · have hjlt_low : j.castSucc < I.lower := not_le.mp hjlow
          have hw : w j.castSucc = w j.succ := by
            rw [hlow j.castSucc hjlt_low]
            rcases eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.mp hjlt_low) with heq | hlt
            · rw [heq]
            · rw [hlow j.succ hlt]
          rw [hw, ih, windowedBackwardScan_castSucc, ite_eq_right (fun hc ↦ hjlow hc.1)]
  · subst h
    exact ⟨fun _ hk ↦ windowedBackwardScan_eq_of_upper_le χ I v hk,
      windowedBackwardScan_castSucc_of_mem χ I v,
      fun _ hk ↦ windowedBackwardScan_eq_of_lt_lower χ I v hk⟩

end ScanRecurrences

section LinearOrderExactness

variable {N : ℕ} {α : Type*} [LinearOrder α]

private lemma Icc_lower_succ_eq_insert {a : Fin (N + 1)} {j : Fin N} (haj : a ≤ j.castSucc) :
    Finset.Icc a j.succ = insert j.succ (Finset.Icc a j.castSucc) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; refine ⟨fun ⟨hax, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hax, Fin.le_castSucc_iff.mpr hlt⟩
  · rcases h with rfl | ⟨hax, hx⟩
    · exact ⟨haj.trans j.castSucc_lt_succ.le, le_rfl⟩
    · exact ⟨hax, hx.trans j.castSucc_lt_succ.le⟩

private lemma Icc_castSucc_upper_eq_insert {b : Fin (N + 1)} {j : Fin N} (hjb : j.castSucc < b) :
    Finset.Icc j.castSucc b = insert j.castSucc (Finset.Icc j.succ b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; refine ⟨fun ⟨hjx, hxb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hjx with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr ⟨Fin.castSucc_lt_iff_succ_le.mp hlt, hxb⟩
  · rcases h with rfl | ⟨hjx, hxb⟩
    · exact ⟨le_rfl, hjb.le⟩
    · exact ⟨j.castSucc_lt_succ.le.trans hjx, hxb⟩

/-- Exactness of `prefixScan min`: equals the finite prefix infimum over `Finset.Icc 0 k`. -/
theorem prefixScan_min_eq_inf' (v : Fin (N + 1) → α) (k : Fin (N + 1)) :
    prefixScan min v k =
      (Finset.Icc 0 k).inf' ⟨0, Finset.mem_Icc.2 ⟨le_rfl, Fin.zero_le k⟩⟩ v := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [prefixScan_succ, ih]
    simp only [Icc_lower_succ_eq_insert (Fin.zero_le j.castSucc),
      Finset.inf'_insert ⟨0, Finset.mem_Icc.2 ⟨le_rfl, Fin.zero_le j.castSucc⟩⟩]
    exact min_comm _ _

/-- Exactness of `prefixScan max`: equals the finite prefix supremum over `Finset.Icc 0 k`. -/
theorem prefixScan_max_eq_sup' (v : Fin (N + 1) → α) (k : Fin (N + 1)) :
    prefixScan max v k =
      (Finset.Icc 0 k).sup' ⟨0, Finset.mem_Icc.2 ⟨le_rfl, Fin.zero_le k⟩⟩ v :=
  @prefixScan_min_eq_inf' N αᵒᵈ _ v k

/-- Exactness of `suffixScan min`: equals the finite suffix infimum over
`Finset.Icc k (Fin.last N)`. -/
theorem suffixScan_min_eq_inf' (v : Fin (N + 1) → α) (k : Fin (N + 1)) :
    suffixScan min v k =
      (Finset.Icc k (Fin.last N)).inf' ⟨k, Finset.mem_Icc.2 ⟨le_rfl, Fin.le_last k⟩⟩ v := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    have hjb : j.castSucc < Fin.last N := j.castSucc_lt_succ.trans_le (Fin.le_last j.succ)
    rw [suffixScan_castSucc, ih]
    simp only [Icc_castSucc_upper_eq_insert hjb,
      Finset.inf'_insert ⟨j.succ, Finset.mem_Icc.2 ⟨le_rfl, Fin.le_last j.succ⟩⟩]
    exact min_comm _ _

/-- Exactness of `suffixScan max`: equals the finite suffix supremum over
`Finset.Icc k (Fin.last N)`. -/
theorem suffixScan_max_eq_sup' (v : Fin (N + 1) → α) (k : Fin (N + 1)) :
    suffixScan max v k =
      (Finset.Icc k (Fin.last N)).sup' ⟨k, Finset.mem_Icc.2 ⟨le_rfl, Fin.le_last k⟩⟩ v :=
  @suffixScan_min_eq_inf' N αᵒᵈ _ v k

private lemma windowedForwardScan_min_eq_inf'_of_mem (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) {k : Fin (N + 1)} (hlow : I.lower ≤ k) (hup : k ≤ I.upper) :
    windowedForwardScan min I v k =
      (Finset.Icc I.lower k).inf' ⟨I.lower, Finset.mem_Icc.2 ⟨le_rfl, hlow⟩⟩ v := by
  induction k using Fin.induction with
  | zero => simp [Fin.le_zero_iff.mp hlow]
  | succ j ih =>
    rcases eq_or_lt_of_le hlow with heq | hlt
    · simp [← heq, windowedForwardScan_eq_of_le_lower min I v le_rfl]
    · have hjlow : I.lower ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hjup : j.castSucc < I.upper := j.castSucc_lt_succ.trans_le hup
      rw [windowedForwardScan_succ_of_mem min I v j hjlow hjup, ih hjlow hjup.le]
      simp only [Icc_lower_succ_eq_insert hjlow,
        Finset.inf'_insert ⟨I.lower, Finset.mem_Icc.2 ⟨le_rfl, hjlow⟩⟩]
      exact min_comm _ _

/-- Terminal exactness of `windowedForwardScan min` at `Fin.last N`. -/
theorem windowedForwardScan_min_last_eq_inf' (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) :
    windowedForwardScan min I v (Fin.last N) = I.toFinset.inf' I.toFinset_nonempty v := by
  have hclamp : windowedForwardScan min I v (Fin.last N) = windowedForwardScan min I v I.upper :=
    (eq_or_lt_of_le (Fin.le_last I.upper)).elim (fun h ↦ by rw [h])
      (windowedForwardScan_eq_of_upper_lt min I v)
  rw [hclamp, windowedForwardScan_min_eq_inf'_of_mem I v I.lower_le_upper le_rfl]; rfl

/-- Terminal exactness of `windowedForwardScan max` at `Fin.last N`. -/
theorem windowedForwardScan_max_last_eq_sup' (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) :
    windowedForwardScan max I v (Fin.last N) = I.toFinset.sup' I.toFinset_nonempty v :=
  @windowedForwardScan_min_last_eq_inf' N αᵒᵈ _ I v

private lemma windowedBackwardScan_min_eq_inf'_of_mem (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) {k : Fin (N + 1)} (hlow : I.lower ≤ k) (hup : k ≤ I.upper) :
    windowedBackwardScan min I v k =
      (Finset.Icc k I.upper).inf' ⟨k, Finset.mem_Icc.2 ⟨le_rfl, hup⟩⟩ v := by
  induction k using Fin.reverseInduction with
  | last => simp [le_antisymm (Fin.le_last I.upper) hup]
  | cast j ih =>
    rcases eq_or_lt_of_le hup with heq | hlt
    · simp [heq, windowedBackwardScan_eq_of_upper_le min I v le_rfl]
    · have hjsucc_up : j.succ ≤ I.upper := Fin.castSucc_lt_iff_succ_le.mp hlt
      rw [windowedBackwardScan_castSucc_of_mem min I v j hlow hlt,
        ih (hlow.trans j.castSucc_lt_succ.le) hjsucc_up]
      simp only [Icc_castSucc_upper_eq_insert hlt,
        Finset.inf'_insert ⟨j.succ, Finset.mem_Icc.2 ⟨le_rfl, hjsucc_up⟩⟩]
      exact min_comm _ _

/-- Terminal exactness of `windowedBackwardScan min` at `0`. -/
theorem windowedBackwardScan_min_zero_eq_inf' (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) :
    windowedBackwardScan min I v 0 = I.toFinset.inf' I.toFinset_nonempty v := by
  have hclamp : windowedBackwardScan min I v 0 = windowedBackwardScan min I v I.lower :=
    (eq_or_lt_of_le (Fin.zero_le I.lower)).elim (fun h ↦ by rw [← h])
      (windowedBackwardScan_eq_of_lt_lower min I v)
  rw [hclamp, windowedBackwardScan_min_eq_inf'_of_mem I v le_rfl I.lower_le_upper]; rfl

/-- Terminal exactness of `windowedBackwardScan max` at `0`. -/
theorem windowedBackwardScan_max_zero_eq_sup' (I : IntervalWindow (Fin (N + 1)))
    (v : Fin (N + 1) → α) :
    windowedBackwardScan max I v 0 = I.toFinset.sup' I.toFinset_nonempty v :=
  @windowedBackwardScan_min_zero_eq_inf' N αᵒᵈ _ I v

/-- Antitone collapse theorem: composing causal `prefixScan max` after `prefixScan min` collapses
identically to `v 0` at every index `k : Fin (N + 1)`. -/
theorem prefixScan_max_prefixScan_min_eq_zero (v : Fin (N + 1) → α) (k : Fin (N + 1)) :
    prefixScan max (prefixScan min v) k = v 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [prefixScan_succ, ih, prefixScan_min_eq_inf']
    exact max_eq_left (Finset.inf'_le v (Finset.mem_Icc.2 ⟨le_rfl, Fin.zero_le j.succ⟩))

end LinearOrderExactness

section RobustnessBridge

variable {N : ℕ} {P R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Forward-of-backward exactness: composing `prefixScan max` with `suffixScan min` on channel
`μ p` evaluates at `Fin.last N` to the exact quantitative robustness of the persistence formula
`◇_{[0, N]} □_{≥} (atom p)`. -/
theorem prefixScan_max_suffixScan_min_last_eq_robustness (μ : P → Fin (N + 1) → R) (p : P)
    (t : Fin (N + 1)) :
    prefixScan max (suffixScan min (μ p)) (Fin.last N) =
      (STLFormula.eventually IntervalWindow.full
        (STLFormula.alwaysAfter (STLFormula.atom p))).robustness μ t := by
  rw [prefixScan_max_eq_sup', STLFormula.robustness_eventually]
  have hfin : Finset.Icc (0 : Fin (N + 1)) (Fin.last N) =
      (IntervalWindow.full : IntervalWindow (Fin (N + 1))).toFinset := by
    rw [IntervalWindow.toFinset_def, IntervalWindow.full_lower, IntervalWindow.full_upper]; rfl
  refine Finset.sup'_congr _ hfin fun k _ ↦ ?_
  rw [suffixScan_min_eq_inf', STLFormula.robustness_alwaysAfter]; rfl

end RobustnessBridge

end TemporalScan
