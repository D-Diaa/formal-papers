/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.CountableMarkovGurevich
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable Topological Markov Shifts: Entropy at Infinity and Hausdorff Dimension

Entropy at infinity, strong positive recurrence, points escaping on average, the dyadic cylinder
metric on one-sided countable topological Markov shifts, and upper bounds on Hausdorff dimension
for initial-symbol cylinders, the full shift space, the recurrent locus, and the intersection of
escaping-on-average and recurrent points.

All results are proved under standard Lean axioms.

## Main definitions
* `PaperLib.Dynamics.escapeCylinderCount`, `PaperLib.Dynamics.entropyAtInfinity`,
  `PaperLib.Dynamics.IsStronglyPositiveRecurrentGraph`: escape cylinder counts, topological entropy
  at infinity, and strong positive recurrence for countable Markov transition graphs on `ℕ`.
* `PaperLib.Dynamics.escapeOnAverageSet`, `PaperLib.Dynamics.dyadicShiftMetricSpace`: points
  escaping on average and the dyadic cylinder metric on `Dynamics.OneSidedMarkovSpace T`.

## Main results
* `PaperLib.Dynamics.entropyAtInfinity_ge_of_escapeCylinderCount_ge`,
  `PaperLib.Dynamics.escapeCylinderCount_eq_zero_of_bounded`,
  `PaperLib.Dynamics.entropyAtInfinity_eq_bot_of_bounded`,
  `PaperLib.Dynamics.isStronglyPositiveRecurrentGraph_of_bounded_of_selfLoop`: lower bounds and
  bounded-support vanishing of entropy at infinity, plus strong positive recurrence with a
  self-loop.
* `PaperLib.Dynamics.mem_escapeOnAverageSet_iff_finset`: decidable `Finset.filter`
  characterization of points escaping on average.
* `PaperLib.Dynamics.dyadicShiftMetricSpace_dist_eq_of_ne`: explicit dyadic cylinder distance
  formula.
* `PaperLib.Dynamics.dimH_cylinder_zero_le_of_outDegree_le`,
  `PaperLib.Dynamics.dimH_oneSidedMarkovSpace_le_of_outDegree_le`,
  `PaperLib.Dynamics.dimH_recurrentSet_le_of_outDegree_le`,
  `PaperLib.Dynamics.dimH_escapeOnAverage_inter_recurrentSet_le_of_outDegree_le`: upper Hausdorff
  dimension bounds `log d / log 2` under uniform out-degree bound `d ≥ 2`.

## References
* O. M. Sarig, *Phase Transitions for Countable Markov Shifts*, Comm. Math. Phys. **217** (2001),
  555–577, doi:10.1007/s002200100367.
* R. D. Mauldin and M. Urbański, *Gibbs states on the symbolic space over an infinite alphabet*,
  Israel J. Math. **125** (2001), 93–130, doi:10.1007/bf02773377.
* R. D. Mauldin and M. Urbański, *Graph Directed Markov Systems: Geometry and Dynamics of Limit
  Sets*, Cambridge Univ. Press (2003), doi:10.1017/cbo9780511543050.
* R. Bowen, *Topological entropy for noncompact sets*, Trans. Amer. Math. Soc. **184** (1973),
  125–136, doi:10.1090/s0002-9947-1973-0338317-x.
* L. Barreira and J. Schmeling, *Sets of "Non-typical" points have full topological entropy and
  full Hausdorff dimension*, Israel J. Math. **116** (2000), 29–70, doi:10.1007/bf02773211.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal MeasureTheory
open _root_.Dynamics

namespace PaperLib.Dynamics

section EntropyAtInfinity

/-- Number of `T`-admissible words of step length `n + 1` anchored at both ends in `[0, q]` that
spend at most `(n + 2) / M` visits inside `[0, q]`, valued in `ℕ∞` so infinite excursion sets
evaluate to `⊤`. -/
@[expose] noncomputable def escapeCylinderCount (T : ℕ → ℕ → Prop) (M q n : ℕ) : ℕ∞ :=
  ENat.card {w : Fin (n + 2) → ℕ |
    IsMarkovWord T w ∧ w 0 ≤ q ∧ w (Fin.last (n + 1)) ≤ q ∧
      (Finset.univ.filter fun i : Fin (n + 2) ↦ w i ≤ q).card * M ≤ n + 2}

/-- Definitional unfolding of `PaperLib.Dynamics.escapeCylinderCount`. -/
theorem escapeCylinderCount_def (T : ℕ → ℕ → Prop) (M q n : ℕ) :
    escapeCylinderCount T M q n =
      ENat.card {w : Fin (n + 2) → ℕ |
        IsMarkovWord T w ∧ w 0 ≤ q ∧ w (Fin.last (n + 1)) ≤ q ∧
          (Finset.univ.filter fun i : Fin (n + 2) ↦ w i ≤ q).card * M ≤ n + 2} := rfl

/-- Topological entropy at infinity `h_∞(T)` measuring the upper exponential growth rate of
excursions spending arbitrarily small asymptotic frequency in finite vertex sets `{0, ..., q}`,
with the extended logarithm conventions `log 0 = ⊥` and `log ⊤ = ⊤`. -/
@[expose] noncomputable def entropyAtInfinity (T : ℕ → ℕ → Prop) : EReal :=
  Filter.liminf (fun q : ℕ ↦ Filter.liminf (fun M : ℕ ↦ Filter.limsup (fun n : ℕ ↦
    if escapeCylinderCount T M q n = 0 then (⊥ : EReal)
    else if escapeCylinderCount T M q n = ⊤ then (⊤ : EReal)
    else (((1 / (n : ℝ)) * Real.log ((escapeCylinderCount T M q n).toNat : ℝ) : ℝ) : EReal))
    Filter.atTop) Filter.atTop) Filter.atTop

/-- Definitional unfolding of `PaperLib.Dynamics.entropyAtInfinity`. -/
theorem entropyAtInfinity_def (T : ℕ → ℕ → Prop) :
    entropyAtInfinity T =
      Filter.liminf (fun q : ℕ ↦ Filter.liminf (fun M : ℕ ↦ Filter.limsup (fun n : ℕ ↦
        if escapeCylinderCount T M q n = 0 then (⊥ : EReal)
        else if escapeCylinderCount T M q n = ⊤ then (⊤ : EReal)
        else (((1 / (n : ℝ)) * Real.log ((escapeCylinderCount T M q n).toNat : ℝ) : ℝ) : EReal))
        Filter.atTop) Filter.atTop) Filter.atTop := rfl

/-- A countable transition graph on `ℕ` is strongly positive recurrent (SPR) if its entropy at
infinity is strictly smaller than its Gurevich topological entropy. -/
@[expose] def IsStronglyPositiveRecurrentGraph (T : ℕ → ℕ → Prop) : Prop :=
  entropyAtInfinity T < gurevichEntropy T

/-- Definitional unfolding of `PaperLib.Dynamics.IsStronglyPositiveRecurrentGraph`. -/
theorem isStronglyPositiveRecurrentGraph_def (T : ℕ → ℕ → Prop) :
    IsStronglyPositiveRecurrentGraph T = (entropyAtInfinity T < gurevichEntropy T) := rfl

/-- Characterization of `PaperLib.Dynamics.IsStronglyPositiveRecurrentGraph`. -/
@[grind =]
theorem isStronglyPositiveRecurrentGraph_iff {T : ℕ → ℕ → Prop} :
    IsStronglyPositiveRecurrentGraph T ↔ entropyAtInfinity T < gurevichEntropy T :=
  Iff.rfl

/-- Lower bound on `PaperLib.Dynamics.entropyAtInfinity`: if for every cutoff `q` and every
frequency parameter `M ≥ 1` the upper exponential growth rate of `escapeCylinderCount T M q n` is
at least `c`, then `c ≤ entropyAtInfinity T`. -/
theorem entropyAtInfinity_ge_of_escapeCylinderCount_ge {T : ℕ → ℕ → Prop} {c : EReal}
    (hc : ∀ q M : ℕ, 1 ≤ M →
      c ≤ Filter.limsup (fun n : ℕ ↦
        if escapeCylinderCount T M q n = 0 then (⊥ : EReal)
        else if escapeCylinderCount T M q n = ⊤ then (⊤ : EReal)
        else (((1 / (n : ℝ)) * Real.log ((escapeCylinderCount T M q n).toNat : ℝ) : ℝ) : EReal))
        Filter.atTop) :
    c ≤ entropyAtInfinity T := by
  rw [entropyAtInfinity_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  refine Filter.Eventually.of_forall fun q ↦ ?_
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact hc q M hM

/-- If every transition of `T` stays within `{0, ..., Q}`, then for every `q ≥ Q`, `M ≥ 2`, and
`n : ℕ`, no admissible word of length `n + 1` can spend at most `(n + 2) / M` visits in
`{0, ..., q}`, so `escapeCylinderCount T M q n = 0`. -/
theorem escapeCylinderCount_eq_zero_of_bounded {T : ℕ → ℕ → Prop} {Q : ℕ}
    (hQ : ∀ u v : ℕ, T u v → u ≤ Q ∧ v ≤ Q) {q M : ℕ} (hq : Q ≤ q) (hM : 2 ≤ M) (n : ℕ) :
    escapeCylinderCount T M q n = 0 := by
  rw [escapeCylinderCount_def, ENat.card_eq_zero_iff_empty]
  refine ⟨fun ⟨w, hw, _, _, hcard⟩ ↦ ?_⟩
  have hall : ∀ i : Fin (n + 2), w i ≤ q := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hstep := hw (Fin.last n)
      rw [Fin.succ_last] at hstep
      exact (hQ _ _ hstep).2.trans hq
    · exact (hQ _ _ (hw j)).1.trans hq
  have hfilt : (Finset.univ.filter fun i : Fin (n + 2) ↦ w i ≤ q) = Finset.univ := by
    ext i; simp [hall i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard
  have hge : (n + 2) * 2 ≤ (n + 2) * M := Nat.mul_le_mul_left (n + 2) hM
  omega

/-- A transition graph supported on a finite vertex prefix `{0, ..., Q}` has entropy at infinity
equal to `⊥`. -/
theorem entropyAtInfinity_eq_bot_of_bounded {T : ℕ → ℕ → Prop} {Q : ℕ}
    (hQ : ∀ u v : ℕ, T u v → u ≤ Q ∧ v ≤ Q) :
    entropyAtInfinity T = ⊥ := by
  rw [entropyAtInfinity_def]
  have houter : (fun q : ℕ ↦ Filter.liminf (fun M : ℕ ↦ Filter.limsup (fun n : ℕ ↦
      if escapeCylinderCount T M q n = 0 then (⊥ : EReal)
      else if escapeCylinderCount T M q n = ⊤ then (⊤ : EReal)
      else (((1 / (n : ℝ)) * Real.log ((escapeCylinderCount T M q n).toNat : ℝ) : ℝ) : EReal))
      Filter.atTop) Filter.atTop) =ᶠ[Filter.atTop] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop Q] with q hq
    have hev : (fun M : ℕ ↦ Filter.limsup (fun n : ℕ ↦
        if escapeCylinderCount T M q n = 0 then (⊥ : EReal)
        else if escapeCylinderCount T M q n = ⊤ then (⊤ : EReal)
        else (((1 / (n : ℝ)) * Real.log ((escapeCylinderCount T M q n).toNat : ℝ) : ℝ) : EReal))
        Filter.atTop) =ᶠ[Filter.atTop] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      simp only [escapeCylinderCount_eq_zero_of_bounded hQ hq hM, ↓reduceIte,
        Filter.limsup_const]
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  rw [Filter.liminf_congr houter, Filter.liminf_const]

/-- Any transition graph supported on `{0, ..., Q}` that admits at least one self-loop `T a a` has
non-negative Gurevich entropy and `⊥` entropy at infinity, hence is strongly positive
recurrent. -/
theorem isStronglyPositiveRecurrentGraph_of_bounded_of_selfLoop {T : ℕ → ℕ → Prop} {Q a : ℕ}
    (hQ : ∀ u v : ℕ, T u v → u ≤ Q ∧ v ≤ Q) (hloop : T a a) :
    IsStronglyPositiveRecurrentGraph T := by
  rw [isStronglyPositiveRecurrentGraph_iff, entropyAtInfinity_eq_bot_of_bounded hQ]
  have hnonneg : (0 : EReal) ≤ vertexGurevichEntropy T a := by
    rw [vertexGurevichEntropy_def]
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine Filter.Frequently.of_forall fun n ↦ ?_
    -- Step 1: Bound all out-neighborhoods by `Q + 1` so prefix and return path sets are finite.
    have hout : ∀ v : ℕ, Finite {u : ℕ | T v u} ∧ Nat.card {u : ℕ | T v u} ≤ Q + 1 := fun v ↦ by
      have hsub : {u : ℕ | T v u} ⊆ Set.Iic Q := fun _ hu ↦ (hQ v _ hu).2
      refine ⟨((Set.finite_Iic Q).subset hsub).to_subtype, ?_⟩
      have hle := Nat.card_le_card_of_injective
        (f := fun u : {u : ℕ | T v u} ↦ (⟨u.1, Nat.lt_succ_of_le (hQ v u.1 u.2).2⟩ : Fin (Q + 1)))
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
      simpa [Nat.card_eq_fintype_card] using hle
    have _ : Finite {w : Fin (n + 1) → ℕ | IsMarkovWord T w ∧ w 0 = a} :=
      (finite_and_card_prefixWords_le hout n a).1
    have hfin : Finite {w : Fin (n + 1) → ℕ |
        IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = a} :=
      Finite.of_injective
        (f := fun w : {w : Fin (n + 1) → ℕ | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = a} ↦
          (⟨w.1, w.2.1, w.2.2.1⟩ : {w : Fin (n + 1) → ℕ | IsMarkovWord T w ∧ w 0 = a}))
        fun _ _ h ↦ Subtype.ext
          (congrArg (fun z : {w : Fin (n + 1) → ℕ | IsMarkovWord T w ∧ w 0 = a} ↦ z.1) h)
    -- Step 2: The constant path `i ↦ a` witnesses `1 ≤ markovPathCount T n a a < ⊤`.
    have _ := hfin
    have hne_zero : markovPathCount T n a a ≠ 0 := by
      rw [markovPathCount_def, ne_eq, ENat.card_eq_zero_iff_empty, not_isEmpty_iff]
      exact ⟨⟨fun _ ↦ a, ⟨fun _ ↦ hloop, rfl, rfl⟩⟩⟩
    have hne_top : markovPathCount T n a a ≠ ⊤ := by
      rw [markovPathCount_def]
      exact ENat.card_lt_top_of_finite.ne
    have hpos : 0 < (markovPathCount T n a a).toNat :=
      ENat.toNat_pos hne_zero hne_top
    have hge1 : (1 : ℝ) ≤ ((markovPathCount T n a a).toNat : ℝ) := by exact_mod_cast hpos
    simp only [hne_zero, hne_top, ↓reduceIte]
    exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (Real.log_nonneg hge1))
  exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
    (hnonneg.trans (vertexGurevichEntropy_le_gurevichEntropy T a))

/-- Any transition graph containing an isolated infinite-component full subshift above every cutoff
`q` (or unrestricted on `{v | 2 ≤ v}`) has `entropyAtInfinity T = ⊤` and is not strongly
positive recurrent. -/
private lemma entropyAtInfinity_disjoint_infinite_eq_top :
    let T : ℕ → ℕ → Prop := fun u v ↦ (u ≤ 1 ∧ v ≤ 1) ∨ (2 ≤ u ∧ 2 ≤ v)
    entropyAtInfinity T = ⊤ ∧ ¬ IsStronglyPositiveRecurrentGraph T := by
  intro T
  have htop : entropyAtInfinity T = ⊤ := by
    rw [entropyAtInfinity_def, eq_top_iff]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with q hq
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with M _
    have hev : (fun n : ℕ ↦
        if escapeCylinderCount T M q n = 0 then (⊥ : EReal)
        else if escapeCylinderCount T M q n = ⊤ then (⊤ : EReal)
        else (((1 / (n : ℝ)) * Real.log ((escapeCylinderCount T M q n).toNat : ℝ) : ℝ) :
          EReal)) =ᶠ[Filter.atTop] fun _ ↦ (⊤ : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * M))] with n hn
      have hn1 : 1 ≤ n := (le_max_left 1 (2 * M)).trans hn
      have hnM : 2 * M ≤ n + 2 := ((le_max_right 1 (2 * M)).trans hn).trans (Nat.le_add_right _ 2)
      let idx : Fin (n + 2) := ⟨1, by omega⟩
      have hne0 : idx ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h
        change 1 = 0 at hv
        exact Nat.one_ne_zero hv
      have hneLast : idx ≠ Fin.last (n + 1) := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [idx, Fin.val_last] at hv
        omega
      let emb : ℕ → {w : Fin (n + 2) → ℕ |
          IsMarkovWord T w ∧ w 0 ≤ q ∧ w (Fin.last (n + 1)) ≤ q ∧
            (Finset.univ.filter fun i : Fin (n + 2) ↦ w i ≤ q).card * M ≤ n + 2} :=
        fun k ↦ ⟨fun i ↦ if i = 0 ∨ i = Fin.last (n + 1) then 2 else k + q + 2, by
          refine ⟨fun j ↦ ?_, by simp [hq], by simp [hq], ?_⟩
          · dsimp only
            have h2a : 2 ≤ (if j.castSucc = 0 ∨ j.castSucc = Fin.last (n + 1)
                then 2 else k + q + 2) := by split_ifs <;> omega
            have h2b : 2 ≤ (if j.succ = 0 ∨ j.succ = Fin.last (n + 1)
                then 2 else k + q + 2) := by split_ifs <;> omega
            exact Or.inr ⟨h2a, h2b⟩
          · have hsub : (Finset.univ.filter fun i : Fin (n + 2) ↦
                (if i = 0 ∨ i = Fin.last (n + 1) then 2 else k + q + 2) ≤ q) ⊆
                ({0, Fin.last (n + 1)} : Finset (Fin (n + 2))) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton] at hi ⊢
              by_contra hne
              simp only [hne, ↓reduceIte] at hi
              omega
            have hcard : (Finset.univ.filter fun i : Fin (n + 2) ↦
                (if i = 0 ∨ i = Fin.last (n + 1) then 2 else k + q + 2) ≤ q).card ≤ 2 :=
              (Finset.card_le_card hsub).trans Finset.card_le_two
            exact (Nat.mul_le_mul_right M hcard).trans hnM⟩
      have hinj : Function.Injective emb := fun k₁ k₂ hk ↦ by
        have hi := congrFun (congrArg Subtype.val hk) idx
        simp only [emb, hne0, hneLast, or_self, ↓reduceIte] at hi
        omega
      have _ : Infinite {w : Fin (n + 2) → ℕ |
          IsMarkovWord T w ∧ w 0 ≤ q ∧ w (Fin.last (n + 1)) ≤ q ∧
            (Finset.univ.filter fun i : Fin (n + 2) ↦ w i ≤ q).card * M ≤ n + 2} :=
        Infinite.of_injective emb hinj
      have hcnt : escapeCylinderCount T M q n = ⊤ := ENat.card_eq_top_of_infinite
      simp [hcnt]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  exact ⟨htop, by simp [isStronglyPositiveRecurrentGraph_iff, htop]⟩

end EntropyAtInfinity

section EscapeAndHausdorffDimension

/-- Set of points escaping on average: every vertex `a` is visited with asymptotic frequency `0`
along the forward orbit. -/
@[expose] noncomputable def escapeOnAverageSet {V : Type*} (T : V → V → Prop) :
    Set (OneSidedMarkovSpace T) :=
  {x | ∀ a : V,
    Filter.Tendsto
      (fun n : ℕ ↦ (Set.ncard {i : ℕ | i < n ∧ ((oneSidedMarkovShift T)^[i] x).1 0 = a} : ℝ) /
        (n : ℝ))
      Filter.atTop (𝓝 0)}

/-- Definitional unfolding of `PaperLib.Dynamics.escapeOnAverageSet`. -/
theorem escapeOnAverageSet_def {V : Type*} (T : V → V → Prop) :
    escapeOnAverageSet T =
      {x | ∀ a : V,
        Filter.Tendsto
          (fun n : ℕ ↦
            (Set.ncard {i : ℕ | i < n ∧ ((oneSidedMarkovShift T)^[i] x).1 0 = a} : ℝ) /
              (n : ℝ))
          Filter.atTop (𝓝 0)} := rfl

/-- Membership characterization for `PaperLib.Dynamics.escapeOnAverageSet`. -/
theorem mem_escapeOnAverageSet_iff {V : Type*} {T : V → V → Prop} {x : OneSidedMarkovSpace T} :
    x ∈ escapeOnAverageSet T ↔
      ∀ a : V,
        Filter.Tendsto
          (fun n : ℕ ↦
            (Set.ncard {i : ℕ | i < n ∧ ((oneSidedMarkovShift T)^[i] x).1 0 = a} : ℝ) /
              (n : ℝ))
          Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalent `Finset.filter` characterization of `PaperLib.Dynamics.escapeOnAverageSet` when `V`
has decidable equality. -/
theorem mem_escapeOnAverageSet_iff_finset {V : Type*} [DecidableEq V] {T : V → V → Prop}
    {x : OneSidedMarkovSpace T} :
    x ∈ escapeOnAverageSet T ↔
      ∀ a : V,
        Filter.Tendsto
          (fun n : ℕ ↦
            ((Finset.range n).filter fun i ↦ ((oneSidedMarkovShift T)^[i] x).1 0 = a).card /
              (n : ℝ))
          Filter.atTop (𝓝 0) := by
  refine mem_escapeOnAverageSet_iff.trans (forall_congr' fun a ↦ iff_of_eq ?_)
  congr 1
  ext n
  have hset : {i : ℕ | i < n ∧ ((oneSidedMarkovShift T)^[i] x).1 0 = a} =
      (((Finset.range n).filter fun i ↦ ((oneSidedMarkovShift T)^[i] x).1 0 = a) : Set ℕ) := by
    ext i
    simp [Finset.mem_range]
  rw [hset, Set.ncard_coe_finset]

/-- The dyadic cylinder metric space on `Dynamics.OneSidedMarkovSpace T`, with distance
`(1 / 2) ^ n` when `n` is the first differing coordinate and `0` on equal sequences. -/
@[expose, instance_reducible]
noncomputable def dyadicShiftMetricSpace {V : Type*} (T : V → V → Prop) :
    MetricSpace (OneSidedMarkovSpace T) :=
  let _ : TopologicalSpace V := ⊥
  let _ : DiscreteTopology V := ⟨rfl⟩
  let _ : MetricSpace (ℕ → V) := PiNat.metricSpace
  Subtype.metricSpace

/-- Explicit distance formula for `PaperLib.Dynamics.dyadicShiftMetricSpace` on distinct
points. -/
theorem dyadicShiftMetricSpace_dist_eq_of_ne {V : Type*} (T : V → V → Prop)
    {x y : OneSidedMarkovSpace T} (hxy : x ≠ y) :
    @dist _ (dyadicShiftMetricSpace T).toDist x y =
      (1 / 2 : ℝ) ^ PiNat.firstDiff x.1 y.1 := by
  let _ : TopologicalSpace V := ⊥
  let _ : DiscreteTopology V := ⟨rfl⟩
  exact PiNat.dist_eq_of_ne fun h ↦ hxy (Subtype.ext h)

private lemma dyadicShiftMetricSpace_ediam_cylinder_le {V : Type*} (T : V → V → Prop)
    (n : ℕ) (w : Fin (n + 1) → V) :
    @Metric.ediam (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEDist
      {x : OneSidedMarkovSpace T | ∀ j : Fin (n + 1), x.1 j.1 = w j} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  let _ : MetricSpace (OneSidedMarkovSpace T) := dyadicShiftMetricSpace T
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hxy_val : (x.1 : ℕ → V) ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hfd_ge : n ≤ PiNat.firstDiff x.1 y.1 := by
      by_contra! hlt
      let idx : Fin (n + 1) := ⟨PiNat.firstDiff x.1 y.1, Nat.lt_succ_of_lt hlt⟩
      exact PiNat.apply_firstDiff_ne hxy_val ((hx idx).trans (hy idx).symm)
    rw [dyadicShiftMetricSpace_dist_eq_of_ne T hxy]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hfd_ge

private lemma ofReal_half_pow_rpow_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ^ (Real.log (d : ℝ) / Real.log 2) =
      ((d : ℝ≥0∞)⁻¹) ^ n := by
  have hd_pos : (0 : ℝ) < d := by
    have : 0 < d := lt_of_lt_of_le (by norm_num) hd
    exact_mod_cast this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  let s₀ : ℝ := Real.log (d : ℝ) / Real.log 2
  have hrpow : ((1 / 2 : ℝ) ^ n) ^ s₀ = ((d : ℝ)⁻¹) ^ n := by
    have h2pow : (2 : ℝ) ^ s₀ = (d : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have hmul : Real.log 2 * s₀ = Real.log (d : ℝ) := by
        simp only [s₀]; field_simp [hlog2_pos.ne']
      rw [hmul, Real.exp_log hd_pos]
    calc ((1 / 2 : ℝ) ^ n) ^ s₀
        = ((1 / 2 : ℝ) ^ s₀) ^ n := by
            rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ s₀) n,
              ← Real.rpow_natCast (1 / 2 : ℝ) n,
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
      _ = (((2 : ℝ) ^ s₀)⁻¹) ^ n := by rw [one_div, Real.inv_rpow (by positivity)]
      _ = ((d : ℝ)⁻¹) ^ n := by rw [h2pow]
  change (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ^ s₀ = ((d : ℝ≥0∞)⁻¹) ^ n
  rw [ENNReal.ofReal_rpow_of_pos hhalf_pos, hrpow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos hd_pos]
  simp

/-- If every vertex has out-degree at most `d` (`2 ≤ d`), every initial-symbol cylinder
`{x | x.1 0 = a}` has Hausdorff dimension at most `log d / log 2` in the dyadic cylinder
metric. -/
theorem dimH_cylinder_zero_le_of_outDegree_le {V : Type*} {T : V → V → Prop} {d : ℕ}
    (hd : 2 ≤ d) (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d)
    (a : V) :
    @dimH (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEMetricSpace
      {x : OneSidedMarkovSpace T | x.1 0 = a} ≤
      ENNReal.ofReal (Real.log (d : ℝ) / Real.log 2) := by
  let _ : MetricSpace (OneSidedMarkovSpace T) := dyadicShiftMetricSpace T
  let _ : MeasurableSpace (OneSidedMarkovSpace T) := borel (OneSidedMarkovSpace T)
  have _ : BorelSpace (OneSidedMarkovSpace T) := ⟨rfl⟩
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s₀ : ℝ := Real.log (d : ℝ) / Real.log 2
  have hs₀_pos : 0 < s₀ :=
    div_pos (lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hd2)) hlog2_pos
  let t : ℝ≥0 := Real.toNNReal s₀
  have ht_coe : (t : ℝ) = s₀ := Real.coe_toNNReal s₀ hs₀_pos.le
  rw [show ENNReal.ofReal (Real.log (d : ℝ) / Real.log 2) = (t : ℝ≥0∞) by
    rw [← ENNReal.ofReal_coe_nnreal, ht_coe]]
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  have hμ_le : μH[(t : ℝ)] {x : OneSidedMarkovSpace T | x.1 0 = a} ≤ 1 := by
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ?_
    -- Step 1: Choose a prefix depth `n` whose cylinder mesh `(1 / 2) ^ n` fits below `r`.
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (ht0.eventually (Iio_mem_nhds hr))
    have hn_le : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ r := le_of_lt (hn n le_rfl)
    -- Step 2: Enumerate all `N ≤ d ^ n` admissible words of length `n` starting at `a`.
    rcases finite_and_card_prefixWords_le hout n a with ⟨hfin, hcard⟩
    have _ : Finite {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} := hfin
    let N := Nat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a}
    let e : Fin N ≃ {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} :=
      (Finite.equivFin _).symm
    let cov : ℕ → Set (OneSidedMarkovSpace T) := fun m ↦
      if hm : m < N then
        {x : OneSidedMarkovSpace T | ∀ j : Fin (n + 1), x.1 j.1 = (e ⟨m, hm⟩).1 j}
      else ∅
    have hcov_sub : {x : OneSidedMarkovSpace T | x.1 0 = a} ⊆ ⋃ m : ℕ, cov m := by
      intro x hx
      let w : Fin (n + 1) → V := fun j ↦ x.1 j.1
      have hw : IsMarkovWord T w ∧ w 0 = a := ⟨fun j ↦ x.2 j.1, hx⟩
      let idx := e.symm ⟨w, hw⟩
      refine Set.mem_iUnion.mpr ⟨idx.1, ?_⟩
      simp only [cov, idx.2, ↓reduceDIte]
      intro j
      change x.1 j.1 = (e (e.symm ⟨w, hw⟩)).1 j
      rw [Equiv.apply_symm_apply]
    have hcov_diam : ∀ m : ℕ, Metric.ediam (cov m) ≤ r := fun m ↦ by
      by_cases hm : m < N
      · simp only [cov, hm, ↓reduceDIte]
        exact (dyadicShiftMetricSpace_ediam_cylinder_le T n (e ⟨m, hm⟩).1).trans hn_le
      · simp only [cov, hm, ↓reduceDIte, Metric.ediam_empty, zero_le]
    -- Step 3: Bound the `t`-dimensional cylinder sum by `N * d⁻¹ ^ n ≤ 1`.
    refine (iInf₂_le cov hcov_sub).trans ((iInf_le _ hcov_diam).trans ?_)
    have htsum_eq :
        (∑' m : ℕ, ⨆ _ : (cov m).Nonempty, Metric.ediam (cov m) ^ (t : ℝ)) =
          ∑ m ∈ Finset.range N,
            ⨆ _ : (cov m).Nonempty, Metric.ediam (cov m) ^ (t : ℝ) := by
      refine tsum_eq_sum fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      have hnot : ¬ m < N := by omega
      simp [cov, hnot]
    rw [htsum_eq]
    have hterm_le : ∀ m ∈ Finset.range N,
        (⨆ _ : (cov m).Nonempty, Metric.ediam (cov m) ^ (t : ℝ)) ≤
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ^ (t : ℝ) := by
      intro m hm
      rw [Finset.mem_range] at hm
      refine iSup_le fun _ ↦ ?_
      have hdiam_m : Metric.ediam (cov m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        simp only [cov, hm, ↓reduceDIte]
        exact dyadicShiftMetricSpace_ediam_cylinder_le T n (e ⟨m, hm⟩).1
      exact ENNReal.rpow_le_rpow hdiam_m (NNReal.coe_nonneg t)
    calc ∑ m ∈ Finset.range N, ⨆ _ : (cov m).Nonempty, Metric.ediam (cov m) ^ (t : ℝ)
        ≤ ∑ _m ∈ Finset.range N, (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ^ (t : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = (N : ℝ≥0∞) * ((d : ℝ≥0∞)⁻¹) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht_coe,
            ofReal_half_pow_rpow_eq hd n]
      _ ≤ (d : ℝ≥0∞) ^ n * ((d : ℝ≥0∞)⁻¹) ^ n := by
          have hN_le : (N : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ n := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = 1 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top d),
            one_pow]
  exact ne_of_lt (lt_of_le_of_lt hμ_le ENNReal.one_lt_top)

/-- Over a countable state space `V` with uniform out-degree bound `d` (`2 ≤ d`), the entire
one-sided Markov shift space `Dynamics.OneSidedMarkovSpace T` has Hausdorff dimension at most
`log d / log 2` in the dyadic cylinder metric. -/
theorem dimH_oneSidedMarkovSpace_le_of_outDegree_le {V : Type*} [Countable V]
    {T : V → V → Prop} {d : ℕ} (hd : 2 ≤ d)
    (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d) :
    @dimH (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEMetricSpace Set.univ ≤
      ENNReal.ofReal (Real.log (d : ℝ) / Real.log 2) := by
  let _ : MetricSpace (OneSidedMarkovSpace T) := dyadicShiftMetricSpace T
  have huniv : (Set.univ : Set (OneSidedMarkovSpace T)) =
      ⋃ a : V, {x : OneSidedMarkovSpace T | x.1 0 = a} := by
    ext x; simp
  rw [huniv, dimH_iUnion]
  exact iSup_le fun a ↦ dimH_cylinder_zero_le_of_outDegree_le hd hout a

/-- Over a countable topological state space `V` with uniform out-degree bound `d` (`2 ≤ d`), the
recurrent locus `Dynamics.recurrentSet (oneSidedMarkovShift T)` has Hausdorff dimension at most
`log d / log 2` in the dyadic cylinder metric. -/
theorem dimH_recurrentSet_le_of_outDegree_le {V : Type*} [Countable V] [TopologicalSpace V]
    {T : V → V → Prop} {d : ℕ} (hd : 2 ≤ d)
    (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d) :
    @dimH (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEMetricSpace
      (recurrentSet (oneSidedMarkovShift T)) ≤
      ENNReal.ofReal (Real.log (d : ℝ) / Real.log 2) :=
  (@dimH_mono (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEMetricSpace
    (recurrentSet (oneSidedMarkovShift T)) Set.univ (Set.subset_univ _)).trans
    (dimH_oneSidedMarkovSpace_le_of_outDegree_le hd hout)

/-- Over a countable topological state space `V` with uniform out-degree bound `d` (`2 ≤ d`), the
intersection `PaperLib.Dynamics.escapeOnAverageSet T ∩ Dynamics.recurrentSet
(oneSidedMarkovShift T)` of points that are both recurrent and escaping on average has Hausdorff
dimension at most `log d / log 2` in the dyadic cylinder metric. -/
theorem dimH_escapeOnAverage_inter_recurrentSet_le_of_outDegree_le {V : Type*} [Countable V]
    [TopologicalSpace V] {T : V → V → Prop} {d : ℕ} (hd : 2 ≤ d)
    (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d) :
    @dimH (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEMetricSpace
      (escapeOnAverageSet T ∩ recurrentSet (oneSidedMarkovShift T)) ≤
      ENNReal.ofReal (Real.log (d : ℝ) / Real.log 2) :=
  (@dimH_mono (OneSidedMarkovSpace T) (dyadicShiftMetricSpace T).toEMetricSpace
    (escapeOnAverageSet T ∩ recurrentSet (oneSidedMarkovShift T)) Set.univ
    (Set.subset_univ _)).trans
    (dimH_oneSidedMarkovSpace_le_of_outDegree_le hd hout)

end EscapeAndHausdorffDimension

end PaperLib.Dynamics
