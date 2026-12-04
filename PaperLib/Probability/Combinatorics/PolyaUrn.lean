/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pólya–Eggenberger Urn Process and Exact Moments

This module constructs the discrete-time Pólya–Eggenberger urn process over Boolean trajectories
`Fin n → Bool` (`true` for a white draw, `false` for a blue draw) starting from `W₀` white balls
and `B₀` blue balls (`1 ≤ W₀ + B₀`) with reinforcement increment `s`, and proves Mahmoud's exact
first and second moment formulas and variance (Mahmoud 2008, Section 5.1, Corollary 5.1.1), together
with their specialization to subtree sizes in random recursive trees.

## Main definitions

- `PaperLib.ProbabilityTheory.polyaUrnWhiteCount`: white-ball count after `k` rounds along a
  trajectory `ω : Fin n → Bool`.
- `PaperLib.ProbabilityTheory.polyaUrnStepMeasure`: one-step Pólya–Eggenberger transition
  probability measure extending a length-`n` trajectory to length `n + 1`.
- `PaperLib.ProbabilityTheory.polyaUrnTrajMeasure`: inductive `n`-round Pólya–Eggenberger
  trajectory probability measure on `Fin n → Bool`.

## Main results

- `PaperLib.ProbabilityTheory.polyaUrnWhiteCount_zero`,
  `PaperLib.ProbabilityTheory.polyaUrnWhiteCount_le`,
  `PaperLib.ProbabilityTheory.polyaUrnWhiteCount_le_total`,
  `PaperLib.ProbabilityTheory.polyaUrnWhiteCount_snoc_of_le`,
  `PaperLib.ProbabilityTheory.polyaUrnWhiteCount_snoc_true`,
  `PaperLib.ProbabilityTheory.polyaUrnWhiteCount_snoc_false`: boundary, upper-bound, and
  `Fin.snoc` recurrence laws for `polyaUrnWhiteCount`.
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_polyaUrnStepMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_polyaUrnTrajMeasure`: probability-measure
  theorems for the one-step kernel and inductive trajectory law.
- `PaperLib.ProbabilityTheory.integral_polyaUrnStepMeasure`,
  `PaperLib.ProbabilityTheory.integral_polyaUrnTrajMeasure_succ`,
  `PaperLib.ProbabilityTheory.integral_comp_polyaUrnWhiteCount_succ`: expectation step laws and
  horizon-extension invariance for functions of `polyaUrnWhiteCount`.
- `PaperLib.ProbabilityTheory.integral_polyaUrnWhiteCount_succ_self`,
  `PaperLib.ProbabilityTheory.integral_polyaUrnWhiteCount_sq_succ_self`,
  `PaperLib.ProbabilityTheory.integral_polyaUrnWhiteCount`,
  `PaperLib.ProbabilityTheory.integral_polyaUrnWhiteCount_sq`,
  `PaperLib.ProbabilityTheory.variance_polyaUrnWhiteCount`: one-step moment recurrences and exact
  first moment, second moment, and variance of `polyaUrnWhiteCount` at any round `k ≤ n`.
- `PaperLib.ProbabilityTheory.integral_polyaUrnWhiteCount_subtree`,
  `PaperLib.ProbabilityTheory.integral_polyaUrnWhiteCount_subtree_sq_le`: specialization to
  `W₀ = 1`, `B₀ = m - 1`, `s = 1`, `k = n - m` (`1 ≤ m ≤ n`) giving exact mean `n / m` and
  second-moment upper bound `2 * n ^ 2 / m ^ 2`.

## References

- F. Eggenberger and G. Pólya, *Über die Statistik verketteter Vorgänge*,
  Z. Angew. Math. Mech. **3** (1923), no. 4, 279–289, doi:10.1002/zamm.19230030407.
- H. Mahmoud, *Pólya Urn Models*, Chapman & Hall/CRC, Boca Raton, FL, 2008, Section 5.1,
  Corollary 5.1.1, doi:10.1201/9781420059847.
- R. Pemantle, *A survey of random processes with reinforcement*,
  Probab. Surv. **4** (2007), 1–79, doi:10.1214/07-PS094.
- M. Drmota, *Random Trees: An Interplay between Combinatorics and Probability*,
  Springer, Vienna, 2009, doi:10.1007/978-3-211-75357-6.

## Tags

Pólya urn, Eggenberger, reinforcement process, trajectory measure, moments, variance,
random recursive tree
-/

public section

namespace PaperLib.ProbabilityTheory

open MeasureTheory
open _root_.ProbabilityTheory (variance variance_eq_sub)
open scoped ENNReal Finset

section WhiteBallCount

/-- Number of white balls in a Pólya–Eggenberger urn after the first `k` draws along a
trajectory `ω : Fin n → Bool`, starting with `W₀` white balls and adding `s` white balls on
each `true` (white) draw. -/
@[expose]
def polyaUrnWhiteCount (W₀ s : ℕ) {n : ℕ} (ω : Fin n → Bool) (k : ℕ) : ℕ :=
  W₀ + s * (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ ω i = true).card

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.polyaUrnWhiteCount`. -/
theorem polyaUrnWhiteCount_def (W₀ s : ℕ) {n : ℕ} (ω : Fin n → Bool) (k : ℕ) :
    polyaUrnWhiteCount W₀ s ω k =
      W₀ + s * (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ ω i = true).card :=
  rfl

/-- Before any draws (`k = 0`), the white-ball count equals the initial count `W₀`. -/
@[simp, grind =]
theorem polyaUrnWhiteCount_zero (W₀ s : ℕ) {n : ℕ} (ω : Fin n → Bool) :
    polyaUrnWhiteCount W₀ s ω 0 = W₀ := by
  simp [polyaUrnWhiteCount_def]

/-- For `k ≤ n`, at most `k` white draws occur in the first `k` rounds, so the white-ball count
is at most `W₀ + s * k`. -/
theorem polyaUrnWhiteCount_le (W₀ s : ℕ) {n k : ℕ} (hk : k ≤ n) (ω : Fin n → Bool) :
    polyaUrnWhiteCount W₀ s ω k ≤ W₀ + s * k := by
  rw [polyaUrnWhiteCount_def]
  have hsub :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ ω i = true) ⊆
        Finset.univ.filter fun i : Fin n ↦ i.1 < k := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_castLEEmb, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hle : (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ ω i = true).card ≤ k := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [hfilter, Finset.card_map, Finset.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left s hle) W₀

/-- For `k ≤ n`, the white-ball count after `k` rounds is at most the total ball count
`W₀ + B₀ + s * k`. -/
theorem polyaUrnWhiteCount_le_total (W₀ B₀ s : ℕ) {n k : ℕ} (hk : k ≤ n) (ω : Fin n → Bool) :
    polyaUrnWhiteCount W₀ s ω k ≤ W₀ + B₀ + s * k := by
  have h1 := polyaUrnWhiteCount_le W₀ s hk ω
  omega

/-- Appending a `(n + 1)`-st draw via `Fin.snoc` does not change `polyaUrnWhiteCount` at any
earlier round `k ≤ n`. -/
theorem polyaUrnWhiteCount_snoc_of_le (W₀ s : ℕ) {n k : ℕ} (hk : k ≤ n) (ω : Fin n → Bool)
    (b : Bool) :
    polyaUrnWhiteCount W₀ s (Fin.snoc ω b) k = polyaUrnWhiteCount W₀ s ω k := by
  have hfilter :
      (Finset.univ.filter fun i : Fin (n + 1) ↦
          i.1 < k ∧ (Fin.snoc ω b : Fin (n + 1) → Bool) i = true) =
        (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true).map Fin.castSuccEmb := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [Nat.not_lt_of_ge hk]
    | cast j => simp
  rw [polyaUrnWhiteCount_def, polyaUrnWhiteCount_def, hfilter, Finset.card_map]

private lemma filter_snoc_eq_true {n : ℕ} (ω : Fin n → Bool) (b : Bool) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
        i.1 < n + 1 ∧ (Fin.snoc ω b : Fin (n + 1) → Bool) i = true) =
      (Finset.univ.filter fun j : Fin n ↦ j.1 < n ∧ ω j = true).map Fin.castSuccEmb ∪
        (if b = true then {Fin.last n} else ∅) := by
  ext i
  cases i using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, lt_add_iff_pos_right,
      zero_lt_one, Fin.snoc_last, true_and, Finset.mem_union, Finset.mem_map,
      Fin.coe_castSuccEmb]
    constructor
    · intro hb
      exact Or.inr (by simp [hb])
    · rintro (⟨j, _, hj⟩ | hb)
      · exact absurd (congrArg Fin.val hj) (Nat.ne_of_lt j.2)
      · split_ifs at hb with hbt
        · exact hbt
        · simp at hb
  | cast j =>
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, Fin.snoc_castSucc,
      true_and, Finset.mem_union, Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro hj
      exact Or.inl ⟨j, ⟨j.isLt, hj.2⟩, rfl⟩
    · rintro (⟨j', hj', hjj'⟩ | hlast)
      · cases Fin.castSucc_injective n hjj'
        exact ⟨Nat.lt_succ_of_lt hj'.1, hj'.2⟩
      · split_ifs at hlast with hbt
        · simp only [Finset.mem_singleton] at hlast
          exact absurd (congrArg Fin.val hlast) (Nat.ne_of_lt j.2)
        · simp at hlast

/-- Drawing a white ball (`true`) at round `n + 1` increases the white-ball count by `s`. -/
@[simp, grind =]
theorem polyaUrnWhiteCount_snoc_true (W₀ s : ℕ) {n : ℕ} (ω : Fin n → Bool) :
    polyaUrnWhiteCount W₀ s (Fin.snoc ω true : Fin (n + 1) → Bool) (n + 1) =
      polyaUrnWhiteCount W₀ s ω n + s := by
  rw [polyaUrnWhiteCount_def, polyaUrnWhiteCount_def, filter_snoc_eq_true]
  simp only [↓reduceIte]
  have hdisj :
      Disjoint
        ((Finset.univ.filter fun j : Fin n ↦ j.1 < n ∧ ω j = true).map Fin.castSuccEmb)
        {Fin.last n} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro j _ h
    exact Nat.ne_of_lt j.2 (congrArg Fin.val h)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton]
  ring

/-- Drawing a blue ball (`false`) at round `n + 1` leaves the white-ball count unchanged. -/
@[simp, grind =]
theorem polyaUrnWhiteCount_snoc_false (W₀ s : ℕ) {n : ℕ} (ω : Fin n → Bool) :
    polyaUrnWhiteCount W₀ s (Fin.snoc ω false : Fin (n + 1) → Bool) (n + 1) =
      polyaUrnWhiteCount W₀ s ω n := by
  rw [polyaUrnWhiteCount_def, polyaUrnWhiteCount_def, filter_snoc_eq_true]
  simp

end WhiteBallCount

section TrajMeasure

private lemma polyaUrn_cast_total_sub {W₀ B₀ s n : ℕ} {ω : Fin n → Bool}
    (hw_le : polyaUrnWhiteCount W₀ s ω n ≤ W₀ + B₀ + s * n) :
    (((W₀ + B₀ + s * n) - polyaUrnWhiteCount W₀ s ω n : ℕ) : ℝ) =
      (W₀ : ℝ) + (B₀ : ℝ) + ((s * n : ℕ) : ℝ) - (polyaUrnWhiteCount W₀ s ω n : ℝ) := by
  rw [Nat.cast_sub hw_le]
  push_cast
  ring

private lemma polyaUrn_total_pos {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ) :
    (0 : ℝ) < (W₀ : ℝ) + (B₀ : ℝ) + ((s * n : ℕ) : ℝ) := by
  have : 0 < W₀ + B₀ + s * n := by omega
  exact_mod_cast this

private lemma polyaUrn_step_weights_add_one {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ)
    (ω : Fin n → Bool) :
    (polyaUrnWhiteCount W₀ s ω n : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ) +
      (((W₀ + B₀ + s * n) - polyaUrnWhiteCount W₀ s ω n : ℕ) : ℝ) /
        ((W₀ + B₀ + s * n : ℕ) : ℝ) = 1 := by
  have hw_le : polyaUrnWhiteCount W₀ s ω n ≤ W₀ + B₀ + s * n :=
    polyaUrnWhiteCount_le_total W₀ B₀ s le_rfl ω
  have htot_pos : (0 : ℝ) < ((W₀ + B₀ + s * n : ℕ) : ℝ) := by
    have : 0 < W₀ + B₀ + s * n := by omega
    exact Nat.cast_pos.mpr this
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hw_le, div_self htot_pos.ne']

/-- One-step Pólya–Eggenberger transition measure extending a length-`n` trajectory `ω` by drawing
`true` (white) with probability `w / (w + b)` and `false` (blue) with probability `b / (w + b)`,
where `w = polyaUrnWhiteCount W₀ s ω n` and `w + b = W₀ + B₀ + s * n`. -/
noncomputable def polyaUrnStepMeasure (W₀ B₀ s n : ℕ) (ω : Fin n → Bool) :
    Measure (Fin (n + 1) → Bool) :=
  let w : ℕ := polyaUrnWhiteCount W₀ s ω n
  let total : ℕ := W₀ + B₀ + s * n
  let b : ℕ := total - w
  ENNReal.ofReal ((w : ℝ) / (total : ℝ)) • Measure.dirac (Fin.snoc ω true) +
    ENNReal.ofReal ((b : ℝ) / (total : ℝ)) • Measure.dirac (Fin.snoc ω false)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.polyaUrnStepMeasure`. -/
theorem polyaUrnStepMeasure_def (W₀ B₀ s n : ℕ) (ω : Fin n → Bool) :
    polyaUrnStepMeasure W₀ B₀ s n ω =
      ENNReal.ofReal ((polyaUrnWhiteCount W₀ s ω n : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)) •
          Measure.dirac (Fin.snoc ω true) +
        ENNReal.ofReal
          ((((W₀ + B₀ + s * n) - polyaUrnWhiteCount W₀ s ω n : ℕ) : ℝ) /
            ((W₀ + B₀ + s * n : ℕ) : ℝ)) •
          Measure.dirac (Fin.snoc ω false) := by
  rw [polyaUrnStepMeasure]

/-- Whenever `1 ≤ W₀ + B₀`, each one-step transition measure `polyaUrnStepMeasure W₀ B₀ s n ω`
is a probability measure. -/
theorem isProbabilityMeasure_polyaUrnStepMeasure {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ)
    (ω : Fin n → Bool) :
    IsProbabilityMeasure (polyaUrnStepMeasure W₀ B₀ s n ω) := by
  refine ⟨?_⟩
  rw [polyaUrnStepMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    polyaUrn_step_weights_add_one h n ω, ENNReal.ofReal_one]

/-- Inductive `n`-round Pólya–Eggenberger trajectory measure on `Fin n → Bool`, starting from
`Measure.dirac Fin.elim0` at `n = 0` and extending at each round via `Measure.bind` and
`polyaUrnStepMeasure`. -/
noncomputable def polyaUrnTrajMeasure (W₀ B₀ s : ℕ) : (n : ℕ) → Measure (Fin n → Bool)
  | 0 => Measure.dirac Fin.elim0
  | n + 1 => (polyaUrnTrajMeasure W₀ B₀ s n).bind (polyaUrnStepMeasure W₀ B₀ s n)

/-- At `n = 0`, `polyaUrnTrajMeasure W₀ B₀ s 0` is the Dirac mass at the empty trajectory. -/
@[simp, grind =]
theorem polyaUrnTrajMeasure_zero (W₀ B₀ s : ℕ) :
    polyaUrnTrajMeasure W₀ B₀ s 0 = Measure.dirac Fin.elim0 := by
  rw [polyaUrnTrajMeasure]

/-- At `n + 1`, `polyaUrnTrajMeasure W₀ B₀ s (n + 1)` is the Giry bind of
`polyaUrnTrajMeasure W₀ B₀ s n` along `polyaUrnStepMeasure W₀ B₀ s n`. -/
@[simp, grind =]
theorem polyaUrnTrajMeasure_succ (W₀ B₀ s n : ℕ) :
    polyaUrnTrajMeasure W₀ B₀ s (n + 1) =
      (polyaUrnTrajMeasure W₀ B₀ s n).bind (polyaUrnStepMeasure W₀ B₀ s n) := by
  rw [polyaUrnTrajMeasure]

/-- Whenever `1 ≤ W₀ + B₀`, `polyaUrnTrajMeasure W₀ B₀ s n` is a probability measure for every
horizon `n`. -/
theorem isProbabilityMeasure_polyaUrnTrajMeasure {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ) :
    IsProbabilityMeasure (polyaUrnTrajMeasure W₀ B₀ s n) := by
  induction n with
  | zero =>
    rw [polyaUrnTrajMeasure_zero]
    infer_instance
  | succ n ih =>
    rw [polyaUrnTrajMeasure_succ]
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete).aemeasurable]
    have h1 : ∀ ω : Fin n → Bool, polyaUrnStepMeasure W₀ B₀ s n ω Set.univ = 1 :=
      fun ω ↦ (isProbabilityMeasure_polyaUrnStepMeasure h n ω).measure_univ
    simp [h1]

/-- Bochner expectation under the one-step transition measure `polyaUrnStepMeasure W₀ B₀ s n ω`. -/
theorem integral_polyaUrnStepMeasure (W₀ B₀ s n : ℕ) (ω : Fin n → Bool)
    (g : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ω', g ω' ∂polyaUrnStepMeasure W₀ B₀ s n ω =
      ((polyaUrnWhiteCount W₀ s ω n : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
          g (Fin.snoc ω true) +
        ((((W₀ + B₀ + s * n) - polyaUrnWhiteCount W₀ s ω n : ℕ) : ℝ) /
            ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
          g (Fin.snoc ω false) := by
  rw [polyaUrnStepMeasure_def]
  set p : ℝ := (polyaUrnWhiteCount W₀ s ω n : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)
  set q : ℝ :=
    (((W₀ + B₀ + s * n) - polyaUrnWhiteCount W₀ s ω n : ℕ) : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)
  have hfin1 : IsFiniteMeasure
      (ENNReal.ofReal p • Measure.dirac (Fin.snoc ω true : Fin (n + 1) → Bool)) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure
      (ENNReal.ofReal q • Measure.dirac (Fin.snoc ω false : Fin (n + 1) → Bool)) := ⟨by simp⟩
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, smul_eq_mul]

/-- Tower identity expressing expectation under `polyaUrnTrajMeasure W₀ B₀ s (n + 1)` as the
iterated expectation of `polyaUrnStepMeasure W₀ B₀ s n` under `polyaUrnTrajMeasure W₀ B₀ s n`. -/
theorem integral_polyaUrnTrajMeasure_succ {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ)
    (g : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ω', g ω' ∂polyaUrnTrajMeasure W₀ B₀ s (n + 1) =
      ∫ ω, (∫ ω', g ω' ∂polyaUrnStepMeasure W₀ B₀ s n ω) ∂polyaUrnTrajMeasure W₀ B₀ s n := by
  have hprob_n : IsProbabilityMeasure (polyaUrnTrajMeasure W₀ B₀ s n) :=
    isProbabilityMeasure_polyaUrnTrajMeasure h n
  have hprob_succ : IsProbabilityMeasure (polyaUrnTrajMeasure W₀ B₀ s (n + 1)) :=
    isProbabilityMeasure_polyaUrnTrajMeasure h (n + 1)
  rw [integral_fintype (Integrable.of_finite), integral_fintype (Integrable.of_finite)]
  have hmass :
      ∀ ω' : Fin (n + 1) → Bool,
        (polyaUrnTrajMeasure W₀ B₀ s (n + 1)).real {ω'} =
          ∑ ω : Fin n → Bool,
            (polyaUrnTrajMeasure W₀ B₀ s n).real {ω} *
              (polyaUrnStepMeasure W₀ B₀ s n ω).real {ω'} := by
    intro ω'
    rw [measureReal_def, polyaUrnTrajMeasure_succ,
      Measure.bind_apply (MeasurableSet.singleton ω') (Measurable.of_discrete).aemeasurable,
      lintegral_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [ENNReal.toReal_mul, measureReal_def, measureReal_def, mul_comm]
    · intro ω _
      have hprob_step : IsProbabilityMeasure (polyaUrnStepMeasure W₀ B₀ s n ω) :=
        isProbabilityMeasure_polyaUrnStepMeasure (B₀ := B₀) h n ω
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  simp_rw [hmass, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hprob_step : IsProbabilityMeasure (polyaUrnStepMeasure W₀ B₀ s n ω) :=
    isProbabilityMeasure_polyaUrnStepMeasure h n ω
  rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Extending the horizon from `n` to `n + 1` preserves the distribution of `W_k` for every
earlier round `k ≤ n`: for any `f : ℕ → ℝ`, the expectation of `f (W_k)` under
`polyaUrnTrajMeasure W₀ B₀ s (n + 1)` equals its expectation under
`polyaUrnTrajMeasure W₀ B₀ s n`. -/
theorem integral_comp_polyaUrnWhiteCount_succ {W₀ B₀ s n k : ℕ} (h : 1 ≤ W₀ + B₀)
    (hk : k ≤ n) (f : ℕ → ℝ) :
    ∫ ω', f (polyaUrnWhiteCount W₀ s ω' k) ∂polyaUrnTrajMeasure W₀ B₀ s (n + 1) =
      ∫ ω, f (polyaUrnWhiteCount W₀ s ω k) ∂polyaUrnTrajMeasure W₀ B₀ s n := by
  rw [integral_polyaUrnTrajMeasure_succ h n]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [integral_polyaUrnStepMeasure, polyaUrnWhiteCount_snoc_of_le W₀ s hk ω true,
    polyaUrnWhiteCount_snoc_of_le W₀ s hk ω false, ← add_mul,
    polyaUrn_step_weights_add_one h n ω, one_mul]

end TrajMeasure

section MomentsAndVariance

/-- One-step first-moment recurrence for the terminal white-ball count in a Pólya–Eggenberger
urn: $\mathbb{E}[W_{n+1}] = (1 + s / (W_0 + B_0 + s n))\,\mathbb{E}[W_n]$. -/
theorem integral_polyaUrnWhiteCount_succ_self {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ) :
    ∫ ω', (polyaUrnWhiteCount W₀ s ω' (n + 1) : ℝ) ∂polyaUrnTrajMeasure W₀ B₀ s (n + 1) =
      (1 + (s : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
        ∫ ω, (polyaUrnWhiteCount W₀ s ω n : ℝ) ∂polyaUrnTrajMeasure W₀ B₀ s n := by
  rw [integral_polyaUrnTrajMeasure_succ h n]
  have hstep :
      (fun ω : Fin n → Bool ↦
        ∫ ω', (polyaUrnWhiteCount W₀ s ω' (n + 1) : ℝ) ∂polyaUrnStepMeasure W₀ B₀ s n ω) =
        fun ω : Fin n → Bool ↦
          (1 + (s : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
            (polyaUrnWhiteCount W₀ s ω n : ℝ) := by
    ext ω
    rw [integral_polyaUrnStepMeasure]
    simp only [polyaUrnWhiteCount_snoc_true, polyaUrnWhiteCount_snoc_false, Nat.cast_add]
    have hw_le := polyaUrnWhiteCount_le_total W₀ B₀ s le_rfl ω
    have htot_pos := polyaUrn_total_pos (s := s) h n
    rw [polyaUrn_cast_total_sub hw_le]
    field_simp
    push_cast
    ring
  rw [hstep, integral_const_mul]

/-- One-step second-moment recurrence for the terminal white-ball count in a Pólya–Eggenberger
urn: $\mathbb{E}[W_{n+1}^2] = (1 + 2 s / T_n)\,\mathbb{E}[W_n^2] + (s^2 / T_n)\,\mathbb{E}[W_n]$,
where $T_n = W_0 + B_0 + s n$. -/
theorem integral_polyaUrnWhiteCount_sq_succ_self {W₀ B₀ s : ℕ} (h : 1 ≤ W₀ + B₀) (n : ℕ) :
    ∫ ω', (polyaUrnWhiteCount W₀ s ω' (n + 1) : ℝ) ^ 2 ∂polyaUrnTrajMeasure W₀ B₀ s (n + 1) =
      (1 + 2 * (s : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
          (∫ ω, (polyaUrnWhiteCount W₀ s ω n : ℝ) ^ 2 ∂polyaUrnTrajMeasure W₀ B₀ s n) +
        ((s : ℝ) ^ 2 / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
          (∫ ω, (polyaUrnWhiteCount W₀ s ω n : ℝ) ∂polyaUrnTrajMeasure W₀ B₀ s n) := by
  have hprob_n : IsProbabilityMeasure (polyaUrnTrajMeasure W₀ B₀ s n) :=
    isProbabilityMeasure_polyaUrnTrajMeasure h n
  rw [integral_polyaUrnTrajMeasure_succ h n]
  have hstep :
      (fun ω : Fin n → Bool ↦
        ∫ ω', (polyaUrnWhiteCount W₀ s ω' (n + 1) : ℝ) ^ 2 ∂polyaUrnStepMeasure W₀ B₀ s n ω) =
        fun ω : Fin n → Bool ↦
          (1 + 2 * (s : ℝ) / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
              (polyaUrnWhiteCount W₀ s ω n : ℝ) ^ 2 +
            ((s : ℝ) ^ 2 / ((W₀ + B₀ + s * n : ℕ) : ℝ)) *
              (polyaUrnWhiteCount W₀ s ω n : ℝ) := by
    ext ω
    rw [integral_polyaUrnStepMeasure]
    simp only [polyaUrnWhiteCount_snoc_true, polyaUrnWhiteCount_snoc_false, Nat.cast_add]
    have hw_le := polyaUrnWhiteCount_le_total W₀ B₀ s le_rfl ω
    have htot_pos := polyaUrn_total_pos (s := s) h n
    rw [polyaUrn_cast_total_sub hw_le]
    field_simp
    push_cast
    ring
  rw [hstep, integral_add (Integrable.of_finite) (Integrable.of_finite),
    integral_const_mul, integral_const_mul]

/-- Exact expected white-ball count after `k ≤ n` rounds in a Pólya–Eggenberger urn
(Mahmoud 2008, Section 5.1, Corollary 5.1.1):
$\mathbb{E}[W_k] = \frac{W_0}{W_0 + B_0} s k + W_0$. -/
theorem integral_polyaUrnWhiteCount {W₀ B₀ s n k : ℕ} (h : 1 ≤ W₀ + B₀) (hk : k ≤ n) :
    ∫ ω, (polyaUrnWhiteCount W₀ s ω k : ℝ) ∂polyaUrnTrajMeasure W₀ B₀ s n =
      (W₀ : ℝ) / (W₀ + B₀ : ℝ) * (s * k : ℝ) + W₀ := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    rcases Nat.of_le_succ hk with hkn | rfl
    · rw [integral_comp_polyaUrnWhiteCount_succ h hkn (fun m ↦ (m : ℝ)), ih hkn]
    · rw [integral_polyaUrnWhiteCount_succ_self h n, ih le_rfl]
      have hA_pos : (0 : ℝ) < (W₀ : ℝ) + (B₀ : ℝ) := by exact_mod_cast h
      have htot_pos := polyaUrn_total_pos (s := s) h n
      push_cast
      field_simp [hA_pos.ne', htot_pos.ne']
      ring

/-- Exact second moment of the white-ball count after `k ≤ n` rounds in a Pólya–Eggenberger urn
(Mahmoud 2008, Section 5.1, Corollary 5.1.1). -/
theorem integral_polyaUrnWhiteCount_sq {W₀ B₀ s n k : ℕ} (h : 1 ≤ W₀ + B₀) (hk : k ≤ n) :
    ∫ ω, (polyaUrnWhiteCount W₀ s ω k : ℝ) ^ 2 ∂polyaUrnTrajMeasure W₀ B₀ s n =
      ((W₀ : ℝ) * B₀ * s ^ 2 * k * (s * k + (W₀ + B₀))) /
          ((W₀ + B₀ : ℝ) ^ 2 * ((W₀ + B₀ : ℝ) + s)) +
        ((W₀ : ℝ) / (W₀ + B₀ : ℝ) * (s * k : ℝ) + W₀) ^ 2 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    rcases Nat.of_le_succ hk with hkn | rfl
    · rw [integral_comp_polyaUrnWhiteCount_succ h hkn (fun m ↦ (m : ℝ) ^ 2), ih hkn]
    · rw [integral_polyaUrnWhiteCount_sq_succ_self h n, ih le_rfl,
        integral_polyaUrnWhiteCount h le_rfl]
      have hA_pos : (0 : ℝ) < (W₀ : ℝ) + (B₀ : ℝ) := by exact_mod_cast h
      have hAs_pos : (0 : ℝ) < (W₀ : ℝ) + (B₀ : ℝ) + (s : ℝ) := by positivity
      have htot_pos := polyaUrn_total_pos (s := s) h n
      push_cast
      field_simp [hA_pos.ne', hAs_pos.ne', htot_pos.ne']
      ring

/-- Exact variance of the white-ball count after `k ≤ n` rounds in a Pólya–Eggenberger urn
(Mahmoud 2008, Section 5.1, Corollary 5.1.1):
$\mathrm{Var}(W_k) = \frac{W_0 B_0 s^2 k (s k + W_0 + B_0)}{(W_0 + B_0)^2 (W_0 + B_0 + s)}$. -/
theorem variance_polyaUrnWhiteCount {W₀ B₀ s n k : ℕ} (h : 1 ≤ W₀ + B₀) (hk : k ≤ n) :
    variance (fun ω ↦ (polyaUrnWhiteCount W₀ s ω k : ℝ)) (polyaUrnTrajMeasure W₀ B₀ s n) =
      ((W₀ : ℝ) * B₀ * s ^ 2 * k * (s * k + (W₀ + B₀))) /
        ((W₀ + B₀ : ℝ) ^ 2 * ((W₀ + B₀ : ℝ) + s)) := by
  have hprob : IsProbabilityMeasure (polyaUrnTrajMeasure W₀ B₀ s n) :=
    isProbabilityMeasure_polyaUrnTrajMeasure h n
  have hmem :
      MemLp (fun ω ↦ (polyaUrnWhiteCount W₀ s ω k : ℝ)) 2 (polyaUrnTrajMeasure W₀ B₀ s n) :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable
      ((W₀ + s * k : ℕ) : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (polyaUrnWhiteCount_le W₀ s hk ω))
  rw [variance_eq_sub hmem]
  dsimp only [Pi.pow_apply]
  rw [integral_polyaUrnWhiteCount_sq h hk, integral_polyaUrnWhiteCount h hk]
  ring

end MomentsAndVariance

section SubtreeSpecialization

/-- Expected subtree size `W_{n-m}` in a random recursive tree of size `n` at insertion rank `m`
(`1 ≤ m ≤ n`), obtained from the Pólya–Eggenberger urn with `W₀ = 1`, `B₀ = m - 1`, `s = 1`, and
`k = n - m`: $\mathbb{E}[W_{n-m}] = n / m$. -/
theorem integral_polyaUrnWhiteCount_subtree {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, (polyaUrnWhiteCount 1 1 ω (n - m) : ℝ) ∂polyaUrnTrajMeasure 1 (m - 1) 1 (n - m) =
      (n : ℝ) / m := by
  have h0 : 1 ≤ 1 + (m - 1) := by omega
  rw [integral_polyaUrnWhiteCount h0 le_rfl, Nat.cast_sub hm, Nat.cast_sub hmn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  push_cast
  field_simp [hm_pos.ne']
  ring

/-- Second-moment upper bound for the subtree size `W_{n-m}` (`1 ≤ m ≤ n`) in a random recursive
tree: $\mathbb{E}[W_{n-m}^2] \le 2 n^2 / m^2$. -/
theorem integral_polyaUrnWhiteCount_subtree_sq_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, (polyaUrnWhiteCount 1 1 ω (n - m) : ℝ) ^ 2 ∂polyaUrnTrajMeasure 1 (m - 1) 1 (n - m) ≤
      2 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
  have h0 : 1 ≤ 1 + (m - 1) := by omega
  rw [integral_polyaUrnWhiteCount_sq h0 le_rfl, Nat.cast_sub hm, Nat.cast_sub hmn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_nonneg : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have hm_sub_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  push_cast
  have hident :
      ((1 : ℝ) * ((m : ℝ) - 1) * (1 : ℝ) ^ 2 * ((n : ℝ) - (m : ℝ)) *
          ((1 : ℝ) * ((n : ℝ) - (m : ℝ)) + ((1 : ℝ) + ((m : ℝ) - 1)))) /
          (((1 : ℝ) + ((m : ℝ) - 1)) ^ 2 * (((1 : ℝ) + ((m : ℝ) - 1)) + (1 : ℝ))) +
        ((1 : ℝ) / ((1 : ℝ) + ((m : ℝ) - 1)) * ((1 : ℝ) * ((n : ℝ) - (m : ℝ))) + (1 : ℝ)) ^ 2 =
        (((m : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) * (n : ℝ)) / ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) +
          (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hident]
  have hnum_le :
      ((m : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) * (n : ℝ) ≤ ((m : ℝ) + 1) * (n : ℝ) ^ 2 := by
    have h1 : ((m : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) ≤ ((m : ℝ) + 1) * (n : ℝ) := by
      nlinarith [hm_pos, hnm_nonneg, hm_sub_nonneg]
    nlinarith [h1]
  have hdiv_le :
      (((m : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) * (n : ℝ)) / ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) ≤
        (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hnum_le, sq_nonneg (m : ℝ)]
  linarith [show (n : ℝ) ^ 2 / (m : ℝ) ^ 2 + (n : ℝ) ^ 2 / (m : ℝ) ^ 2 =
    2 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 by ring]

end SubtreeSpecialization

end PaperLib.ProbabilityTheory
