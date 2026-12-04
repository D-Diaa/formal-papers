module

public import PaperLib.Dynamics.Ergodic.NiceRecurrence.Basic

import PaperLib.Dynamics.Topological.MultipleRecurrence
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-!
# Sets of Topological and Chromatic Recurrence and Furstenberg's Equivalence

This module develops sets of topological recurrence (`Dynamics.IsTopRecurrenceSet`), sets of
topological $\ell$-power recurrence (`Dynamics.IsTopPowerRecurrenceSet`), chromatically recurrent
sets (`Dynamics.IsChromaticallyRecurrent`), and arithmetic-progression chromatically recurrent sets
(`Dynamics.IsAPChromaticallyRecurrent`) on $\mathbb{N}$:

1. **Sets of topological and power multiple recurrence**: metric `< ε` and `≤ ε` characterizations,
   inclusion monotonicity, `0`-invariance, nonemptiness, order antitonicity in $\ell$, Birkhoff and
   Furstenberg--Weiss recurrence on `Set.Ioi 0`, and divisibility/evenness witnesses.
2. **Chromatic and AP-chromatic recurrence**: inclusion monotonicity, `0`-invariance, equivalence
   with positive basepoint $x \ge 1$ via fresh recoloring of $0$, equivalence over arbitrary
   finite nonempty alphabets, and binary union partition regularity via product colorings.
3. **Furstenberg's topological--chromatic equivalence and symbolic shift obstruction**:
   total-boundedness ball-coloring forward transfer in every universe `u`, symbolic orbit-closure
   converse on `ULift.{u} (ℕ → Fin r)` equipped with the `PiNat` metric, universe invariance of
   `IsTopRecurrenceSet` and `IsTopPowerRecurrenceSet`, dynamical deduction of van der Waerden's
   theorem on `Set.Ioi 0`, and the $3$-AP finite-coloring obstruction to $2$-power recurrence.
4. **Measurable-to-topological bridge and sharpness benchmarks**: Krylov--Bogoliubov bridge from
   `PaperLib.MeasureTheory.IsRecurrenceSet` (and `PaperLib.MeasureTheory.IsNiceRecurrence`) to
   topological and chromatic recurrence, together with odd-integer refutations.

## Main declarations

- `Dynamics.IsTopRecurrenceSet`, `Dynamics.isTopRecurrenceSet_def`,
  `Dynamics.isTopRecurrenceSet_iff`, `Dynamics.isTopRecurrenceSet_iff_le`,
  `Dynamics.IsTopRecurrenceSet.mono`, `Dynamics.isTopRecurrenceSet_diff_zero_iff`,
  `Dynamics.IsTopRecurrenceSet.nonempty`, `Dynamics.not_isTopRecurrenceSet_empty`,
  `Dynamics.isTopRecurrenceSet_Ioi_zero`, `Dynamics.isTopRecurrenceSet_setOf_even`.
- `Dynamics.IsTopPowerRecurrenceSet`, `Dynamics.isTopPowerRecurrenceSet_def`,
  `Dynamics.isTopPowerRecurrenceSet_iff`, `Dynamics.isTopPowerRecurrenceSet_iff_le`,
  `Dynamics.isTopPowerRecurrenceSet_one_iff`, `Dynamics.IsTopPowerRecurrenceSet.anti_order`,
  `Dynamics.isTopPowerRecurrenceSet_Ioi_zero`, `Dynamics.isTopPowerRecurrenceSet_setOf_dvd`.
- `Dynamics.IsChromaticallyRecurrent`, `Dynamics.isChromaticallyRecurrent_iff_pos_base`,
  `Dynamics.isChromaticallyRecurrent_iff_finite`, `Dynamics.IsChromaticallyRecurrent.or_of_union`,
  `Dynamics.IsAPChromaticallyRecurrent`, `Dynamics.isAPChromaticallyRecurrent_one_iff`,
  `Dynamics.isAPChromaticallyRecurrent_iff_pos_base`,
  `Dynamics.isAPChromaticallyRecurrent_iff_finite`.
- `Dynamics.IsChromaticallyRecurrent.isTopRecurrenceSet`,
  `Dynamics.IsTopRecurrenceSet.isChromaticallyRecurrent`,
  `Dynamics.isTopRecurrenceSet_iff_isChromaticallyRecurrent`,
  `Dynamics.isTopRecurrenceSet_iff_ulift`, `Dynamics.IsTopRecurrenceSet.or_of_union`,
  `Dynamics.IsAPChromaticallyRecurrent.isTopPowerRecurrenceSet`,
  `Dynamics.IsTopPowerRecurrenceSet.isAPChromaticallyRecurrent`,
  `Dynamics.isTopPowerRecurrenceSet_iff_isAPChromaticallyRecurrent`,
  `Dynamics.isTopPowerRecurrenceSet_iff_ulift`, `Dynamics.isAPChromaticallyRecurrent_Ioi_zero`,
  `Dynamics.not_isAPChromaticallyRecurrent_two_of_coloring`,
  `Dynamics.not_isTopPowerRecurrenceSet_two_of_coloring`.
- `MeasureTheory.IsRecurrenceSet.isTopRecurrenceSet`,
  `MeasureTheory.IsRecurrenceSet.isChromaticallyRecurrent`,
  `Dynamics.not_isChromaticallyRecurrent_setOf_odd`,
  `Dynamics.not_isTopRecurrenceSet_setOf_odd`.
-/

@[expose] public section

open Set Function Filter Metric
open scoped Topology

namespace Dynamics

/-! ### Section 1: Sets of Topological Recurrence and Power Multiple Recurrence -/

section TopologicalRecurrenceSets

/-- A subset $S \subseteq \mathbb{N}$ is a *set of topological recurrence* (in universe `u`) if for
every nonempty compact metric space $X$ in `Type u`, every continuous self-map $T : X \to X$, and
every $\varepsilon > 0$, there exist $x \in X$ and $n \in S$ with $n > 0$ such that
$d(T^{[n]}(x), x) < \varepsilon$. -/
def IsTopRecurrenceSet.{u} (S : Set ℕ) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
    Continuous T → ∀ ε : ℝ, 0 < ε → ∃ x : X, ∃ n ∈ S, 0 < n ∧ dist (T^[n] x) x < ε

/-- Definitional unfolding of `Dynamics.IsTopRecurrenceSet`. -/
lemma isTopRecurrenceSet_def.{u} (S : Set ℕ) :
    IsTopRecurrenceSet.{u} S =
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
        Continuous T → ∀ ε : ℝ, 0 < ε → ∃ x : X, ∃ n ∈ S, 0 < n ∧ dist (T^[n] x) x < ε :=
  rfl

/-- Logical characterization of `Dynamics.IsTopRecurrenceSet`. -/
@[grind =]
lemma isTopRecurrenceSet_iff.{u} {S : Set ℕ} :
    IsTopRecurrenceSet.{u} S ↔
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
        Continuous T → ∀ ε : ℝ, 0 < ε → ∃ x : X, ∃ n ∈ S, 0 < n ∧ dist (T^[n] x) x < ε :=
  Iff.rfl

/-- Non-strict metric characterization of `Dynamics.IsTopRecurrenceSet`, replacing `< ε` by `≤ ε`
via halving the tolerance. -/
theorem isTopRecurrenceSet_iff_le.{u} {S : Set ℕ} :
    IsTopRecurrenceSet.{u} S ↔
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
        Continuous T → ∀ ε : ℝ, 0 < ε → ∃ x : X, ∃ n ∈ S, 0 < n ∧ dist (T^[n] x) x ≤ ε := by
  refine ⟨fun h X _ _ _ T hT ε hε ↦ ?_, fun h X _ _ _ T hT ε hε ↦ ?_⟩
  · obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT ε hε
    exact ⟨x, n, hn, hpos, hd.le⟩
  · obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT (ε / 2) (half_pos hε)
    exact ⟨x, n, hn, hpos, hd.trans_lt (half_lt_self hε)⟩

/-- Monotonicity of `Dynamics.IsTopRecurrenceSet` under set inclusion. -/
theorem IsTopRecurrenceSet.mono.{u} {S₁ S₂ : Set ℕ}
    (hS : IsTopRecurrenceSet.{u} S₁) (h : S₁ ⊆ S₂) :
    IsTopRecurrenceSet.{u} S₂ := by
  intro X _ _ _ T hT ε hε
  obtain ⟨x, n, hn, hpos, hd⟩ := hS X T hT ε hε
  exact ⟨x, n, h hn, hpos, hd⟩

/-- Removing $0$ from $S$ does not affect whether $S$ is a set of topological recurrence. -/
@[simp]
theorem isTopRecurrenceSet_diff_zero_iff.{u} {S : Set ℕ} :
    IsTopRecurrenceSet.{u} (S \ {0}) ↔ IsTopRecurrenceSet.{u} S := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h X _ _ _ T hT ε hε ↦ ?_⟩
  obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT ε hε
  exact ⟨x, n, ⟨hn, Nat.ne_of_gt hpos⟩, hpos, hd⟩

/-- Every set of topological recurrence contains at least one positive integer. -/
theorem IsTopRecurrenceSet.nonempty.{u} {S : Set ℕ} (hS : IsTopRecurrenceSet.{u} S) :
    (S ∩ Set.Ioi 0).Nonempty := by
  obtain ⟨_, n, hn, hpos, -⟩ := hS PUnit.{u + 1} id continuous_id 1 zero_lt_one
  exact ⟨n, hn, hpos⟩

/-- The empty set is not a set of topological recurrence. -/
@[simp]
theorem not_isTopRecurrenceSet_empty.{u} : ¬ IsTopRecurrenceSet.{u} ∅ := by
  intro h
  obtain ⟨n, hn, -⟩ := h.nonempty
  exact hn

/-- By Birkhoff's sequential recurrence theorem, the set of all positive integers is a set of
topological recurrence. -/
theorem isTopRecurrenceSet_Ioi_zero.{u} : IsTopRecurrenceSet.{u} (Set.Ioi 0) := by
  intro X _ _ _ T hT ε hε
  obtain ⟨x, n, -, hpos, htend⟩ := exists_birkhoff_recurrent hT
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact ⟨x, n K, hpos K, hpos K, hK K le_rfl⟩

/-- A subset $S \subseteq \mathbb{N}$ is a *set of topological $\ell$-power recurrence* (in universe
`u`) if for every nonempty compact metric space $X$ in `Type u`, every continuous self-map
$T : X \to X$, and every $\varepsilon > 0$, there exist $x \in X$ and $n \in S$ with $n > 0$ such
that $d(T^{[j n]}(x), x) < \varepsilon$ for all $1 \le j \le \ell$. -/
def IsTopPowerRecurrenceSet.{u} (ℓ : ℕ) (S : Set ℕ) : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
    Continuous T → ∀ ε : ℝ, 0 < ε →
      ∃ x : X, ∃ n ∈ S, 0 < n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → dist (T^[j * n] x) x < ε

/-- Definitional unfolding of `Dynamics.IsTopPowerRecurrenceSet`. -/
lemma isTopPowerRecurrenceSet_def.{u} (ℓ : ℕ) (S : Set ℕ) :
    IsTopPowerRecurrenceSet.{u} ℓ S =
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
        Continuous T → ∀ ε : ℝ, 0 < ε →
          ∃ x : X, ∃ n ∈ S, 0 < n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → dist (T^[j * n] x) x < ε :=
  rfl

/-- Logical characterization of `Dynamics.IsTopPowerRecurrenceSet`. -/
@[grind =]
lemma isTopPowerRecurrenceSet_iff.{u} {ℓ : ℕ} {S : Set ℕ} :
    IsTopPowerRecurrenceSet.{u} ℓ S ↔
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
        Continuous T → ∀ ε : ℝ, 0 < ε →
          ∃ x : X, ∃ n ∈ S, 0 < n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → dist (T^[j * n] x) x < ε :=
  Iff.rfl

/-- Non-strict metric characterization of `Dynamics.IsTopPowerRecurrenceSet`, replacing `< ε` by
`≤ ε` via halving the tolerance. -/
theorem isTopPowerRecurrenceSet_iff_le.{u} {ℓ : ℕ} {S : Set ℕ} :
    IsTopPowerRecurrenceSet.{u} ℓ S ↔
      ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
        Continuous T → ∀ ε : ℝ, 0 < ε →
          ∃ x : X, ∃ n ∈ S, 0 < n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → dist (T^[j * n] x) x ≤ ε := by
  refine ⟨fun h X _ _ _ T hT ε hε ↦ ?_, fun h X _ _ _ T hT ε hε ↦ ?_⟩
  · obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT ε hε
    exact ⟨x, n, hn, hpos, fun j hj₁ hj₂ ↦ (hd j hj₁ hj₂).le⟩
  · obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT (ε / 2) (half_pos hε)
    exact ⟨x, n, hn, hpos, fun j hj₁ hj₂ ↦ (hd j hj₁ hj₂).trans_lt (half_lt_self hε)⟩

/-- Monotonicity of `Dynamics.IsTopPowerRecurrenceSet` under set inclusion. -/
theorem IsTopPowerRecurrenceSet.mono.{u} {ℓ : ℕ} {S₁ S₂ : Set ℕ}
    (hS : IsTopPowerRecurrenceSet.{u} ℓ S₁) (h : S₁ ⊆ S₂) :
    IsTopPowerRecurrenceSet.{u} ℓ S₂ := by
  intro X _ _ _ T hT ε hε
  obtain ⟨x, n, hn, hpos, hd⟩ := hS X T hT ε hε
  exact ⟨x, n, h hn, hpos, hd⟩

/-- Removing $0$ from $S$ does not affect whether $S$ is a set of topological $\ell$-power
recurrence. -/
@[simp]
theorem isTopPowerRecurrenceSet_diff_zero_iff.{u} {ℓ : ℕ} {S : Set ℕ} :
    IsTopPowerRecurrenceSet.{u} ℓ (S \ {0}) ↔ IsTopPowerRecurrenceSet.{u} ℓ S := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h X _ _ _ T hT ε hε ↦ ?_⟩
  obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT ε hε
  exact ⟨x, n, ⟨hn, Nat.ne_of_gt hpos⟩, hpos, hd⟩

/-- Every set of topological $\ell$-power recurrence contains at least one positive integer. -/
theorem IsTopPowerRecurrenceSet.nonempty.{u} {ℓ : ℕ} {S : Set ℕ}
    (hS : IsTopPowerRecurrenceSet.{u} ℓ S) :
    (S ∩ Set.Ioi 0).Nonempty := by
  obtain ⟨_, n, hn, hpos, -⟩ := hS PUnit.{u + 1} id continuous_id 1 zero_lt_one
  exact ⟨n, hn, hpos⟩

/-- The empty set is not a set of topological $\ell$-power recurrence. -/
@[simp]
theorem not_isTopPowerRecurrenceSet_empty.{u} {ℓ : ℕ} :
    ¬ IsTopPowerRecurrenceSet.{u} ℓ ∅ := by
  intro h
  obtain ⟨n, hn, -⟩ := h.nonempty
  exact hn

/-- For $\ell = 1$, topological $1$-power recurrence coincides with
`Dynamics.IsTopRecurrenceSet`. -/
@[simp]
theorem isTopPowerRecurrenceSet_one_iff.{u} {S : Set ℕ} :
    IsTopPowerRecurrenceSet.{u} 1 S ↔ IsTopRecurrenceSet.{u} S := by
  refine ⟨fun h X _ _ _ T hT ε hε ↦ ?_, fun h X _ _ _ T hT ε hε ↦ ?_⟩
  · obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT ε hε
    exact ⟨x, n, hn, hpos, by simpa only [one_mul] using hd 1 le_rfl le_rfl⟩
  · obtain ⟨x, n, hn, hpos, hd⟩ := h X T hT ε hε
    refine ⟨x, n, hn, hpos, fun j hj₁ hj₂ ↦ ?_⟩
    obtain rfl : j = 1 := le_antisymm hj₂ hj₁
    simpa only [one_mul] using hd

/-- Antitonicity of `Dynamics.IsTopPowerRecurrenceSet` in the progression order $\ell$. -/
theorem IsTopPowerRecurrenceSet.anti_order.{u} {ℓ₁ ℓ₂ : ℕ} {S : Set ℕ}
    (hS : IsTopPowerRecurrenceSet.{u} ℓ₂ S) (hℓ : ℓ₁ ≤ ℓ₂) :
    IsTopPowerRecurrenceSet.{u} ℓ₁ S := by
  intro X _ _ _ T hT ε hε
  obtain ⟨x, n, hn, hpos, hd⟩ := hS X T hT ε hε
  exact ⟨x, n, hn, hpos, fun j hj₁ hj₂ ↦ hd j hj₁ (hj₂.trans hℓ)⟩

/-- Every set of topological $\ell$-power recurrence for $\ell \ge 1$ is a set of topological
recurrence. -/
theorem IsTopPowerRecurrenceSet.isTopRecurrenceSet.{u} {ℓ : ℕ} {S : Set ℕ}
    (hS : IsTopPowerRecurrenceSet.{u} ℓ S) (hℓ : 1 ≤ ℓ) :
    IsTopRecurrenceSet.{u} S :=
  isTopPowerRecurrenceSet_one_iff.mp (hS.anti_order hℓ)

/-- By the Furstenberg--Weiss topological multiple $\varepsilon$-recurrence theorem applied to the
commuting powers $T^{[1]}, \dots, T^{[\ell]}$, `Set.Ioi 0` is a set of topological $\ell$-power
recurrence for every $\ell \in \mathbb{N}$. -/
theorem isTopPowerRecurrenceSet_Ioi_zero.{u} (ℓ : ℕ) :
    IsTopPowerRecurrenceSet.{u} ℓ (Set.Ioi 0) := by
  intro X _ _ _ T hT ε hε
  let F : Fin ℓ → X → X := fun i ↦ T^[i.1 + 1]
  have hF_cont : ∀ i : Fin ℓ, Continuous (F i) := fun i ↦ hT.iterate (i.1 + 1)
  have hF_comm : ∀ i j : Fin ℓ, Function.Commute (F i) (F j) := fun i j ↦
    ((Function.Commute.refl T).iterate_left (i.1 + 1)).iterate_right (j.1 + 1)
  obtain ⟨x, n, hpos, hdist⟩ := exists_multiple_eps_recurrence hF_cont hF_comm hε
  refine ⟨x, n, hpos, hpos, fun j hj₁ hj₂ ↦ ?_⟩
  let idx : Fin ℓ := ⟨j - 1, by omega⟩
  have hidx : idx.1 + 1 = j := by dsimp [idx]; omega
  have hiter : (F idx)^[n] x = T^[j * n] x := by
    change (T^[idx.1 + 1])^[n] x = T^[j * n] x
    rw [hidx, ← Function.iterate_mul]
  simpa only [hiter] using hdist idx

/-- For every positive integer $k > 0$ and every $\ell \in \mathbb{N}$, the set of multiples
$\{n \in \mathbb{N} \mid k \mid n\}$ is a set of topological $\ell$-power recurrence. -/
theorem isTopPowerRecurrenceSet_setOf_dvd.{u} (ℓ : ℕ) {k : ℕ} (hk : 0 < k) :
    IsTopPowerRecurrenceSet.{u} ℓ {n : ℕ | k ∣ n} := by
  intro X _ _ _ T hT ε hε
  obtain ⟨x, m, -, hm_pos, hdist⟩ :=
    isTopPowerRecurrenceSet_Ioi_zero ℓ X (T^[k]) (hT.iterate k) ε hε
  refine ⟨x, k * m, ⟨m, rfl⟩, Nat.mul_pos hk hm_pos, fun j hj₁ hj₂ ↦ ?_⟩
  have hmul : j * (k * m) = k * (j * m) := Nat.mul_left_comm j k m
  rw [hmul, Function.iterate_mul]
  exact hdist j hj₁ hj₂

/-- The set of even natural numbers is a set of topological recurrence. -/
theorem isTopRecurrenceSet_setOf_even.{u} :
    IsTopRecurrenceSet.{u} {n : ℕ | Even n} := by
  have heq : {n : ℕ | Even n} = {n : ℕ | 2 ∣ n} := by
    ext n
    exact even_iff_two_dvd
  rw [heq, ← isTopPowerRecurrenceSet_one_iff]
  exact isTopPowerRecurrenceSet_setOf_dvd 1 Nat.two_pos

end TopologicalRecurrenceSets

/-! ### Section 2: Chromatic Recurrence and Arithmetic-Progression Chromatic Recurrence -/

section ChromaticRecurrenceSets

/-- A subset $S \subseteq \mathbb{N}$ is *chromatically recurrent* if for every finite number of
colors $r \ge 1$ and every coloring $c : \mathbb{N} \to \mathrm{Fin}\,r$, there exist $x \in
\mathbb{N}$ and $d \in S$ with $d > 0$ such that $c(x) = c(x + d)$. -/
def IsChromaticallyRecurrent (S : Set ℕ) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r, ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ c x = c (x + d)

/-- Definitional unfolding of `Dynamics.IsChromaticallyRecurrent`. -/
lemma isChromaticallyRecurrent_def (S : Set ℕ) :
    IsChromaticallyRecurrent S =
      ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r, ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ c x = c (x + d) :=
  rfl

/-- Logical characterization of `Dynamics.IsChromaticallyRecurrent`. -/
@[grind =]
lemma isChromaticallyRecurrent_iff {S : Set ℕ} :
    IsChromaticallyRecurrent S ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r, ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ c x = c (x + d) :=
  Iff.rfl

/-- Monotonicity of `Dynamics.IsChromaticallyRecurrent` under set inclusion. -/
theorem IsChromaticallyRecurrent.mono {S₁ S₂ : Set ℕ}
    (hS : IsChromaticallyRecurrent S₁) (h : S₁ ⊆ S₂) :
    IsChromaticallyRecurrent S₂ := by
  intro r hr c
  obtain ⟨x, d, hd, hpos, heq⟩ := hS r hr c
  exact ⟨x, d, h hd, hpos, heq⟩

/-- Removing $0$ from $S$ does not affect chromatic recurrence. -/
@[simp]
theorem isChromaticallyRecurrent_diff_zero_iff {S : Set ℕ} :
    IsChromaticallyRecurrent (S \ {0}) ↔ IsChromaticallyRecurrent S := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h r hr c ↦ ?_⟩
  obtain ⟨x, d, hd, hpos, heq⟩ := h r hr c
  exact ⟨x, d, ⟨hd, Nat.ne_of_gt hpos⟩, hpos, heq⟩

/-- Every chromatically recurrent set contains at least one positive integer. -/
theorem IsChromaticallyRecurrent.nonempty {S : Set ℕ} (hS : IsChromaticallyRecurrent S) :
    (S ∩ Set.Ioi 0).Nonempty := by
  obtain ⟨_, d, hd, hpos, -⟩ := hS 1 le_rfl (fun _ ↦ 0)
  exact ⟨d, hd, hpos⟩

/-- The empty set is not chromatically recurrent. -/
@[simp]
theorem not_isChromaticallyRecurrent_empty : ¬ IsChromaticallyRecurrent ∅ := by
  intro h
  obtain ⟨d, hd, -⟩ := h.nonempty
  exact hd

/-- Positive-basepoint characterization of `Dynamics.IsChromaticallyRecurrent`: isolating $0$ with a
fresh color in $\mathrm{Fin}(r + 1)$ upgrades $x \in \mathbb{N}$ to $x \ge 1$. -/
theorem isChromaticallyRecurrent_iff_pos_base {S : Set ℕ} :
    IsChromaticallyRecurrent S ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r,
        ∃ x : ℕ, 1 ≤ x ∧ ∃ d ∈ S, 0 < d ∧ c x = c (x + d) := by
  refine ⟨fun hS r _ c ↦ ?_, fun h r hr c ↦ ?_⟩
  · let c' : ℕ → Fin (r + 1) := fun n ↦ if n = 0 then Fin.last r else (c n).castSucc
    obtain ⟨x, d, hd, hpos, heq⟩ := hS (r + 1) (Nat.le_add_left 1 r) c'
    have hx_ne : x ≠ 0 := by
      rintro rfl
      have hd_ne : d ≠ 0 := Nat.ne_of_gt hpos
      have hval := congrArg Fin.val heq
      simp only [c', ↓reduceIte, zero_add, hd_ne, Fin.val_last, Fin.val_castSucc] at hval
      exact absurd hval (ne_of_gt (c d).isLt)
    have hxd_ne : x + d ≠ 0 := by omega
    simp only [c', hx_ne, hxd_ne, ↓reduceIte] at heq
    exact ⟨x, Nat.one_le_iff_ne_zero.mpr hx_ne, d, hd, hpos, Fin.castSucc_injective r heq⟩
  · obtain ⟨x, -, d, hd, hpos, heq⟩ := h r hr c
    exact ⟨x, d, hd, hpos, heq⟩

/-- Arbitrary-finite-alphabet characterization of `Dynamics.IsChromaticallyRecurrent`: chromatic
recurrence is equivalent to monochromatic difference existence across all finite nonempty types in
any universe `v`. -/
theorem isChromaticallyRecurrent_iff_finite.{v} {S : Set ℕ} :
    IsChromaticallyRecurrent S ↔
      ∀ (α : Type v) [Finite α] [Nonempty α] (c : ℕ → α),
        ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ c x = c (x + d) := by
  refine ⟨fun hS α _ _ c ↦ ?_, fun h r hr c ↦ ?_⟩
  · obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    have hne : Nonempty (Fin r) := Nonempty.map e inferInstance
    have hr : 1 ≤ r := Fin.pos hne.some
    obtain ⟨x, d, hd, hpos, heq⟩ := hS r hr (e ∘ c)
    exact ⟨x, d, hd, hpos, e.injective heq⟩
  · have : Nonempty (ULift.{v} (Fin r)) := ⟨ULift.up ⟨0, hr⟩⟩
    obtain ⟨x, d, hd, hpos, heq⟩ := h (ULift.{v} (Fin r)) (fun n ↦ ULift.up (c n))
    exact ⟨x, d, hd, hpos, ULift.up.inj heq⟩

/-- Chromatically recurrent sets are partition regular under binary unions, proved by passing to the
product coloring on $\mathrm{Fin}\,r_1 \times \mathrm{Fin}\,r_2$. -/
theorem IsChromaticallyRecurrent.or_of_union {S₁ S₂ : Set ℕ}
    (h : IsChromaticallyRecurrent (S₁ ∪ S₂)) :
    IsChromaticallyRecurrent S₁ ∨ IsChromaticallyRecurrent S₂ := by
  by_contra! hnot
  rcases hnot with ⟨h₁, h₂⟩
  simp only [isChromaticallyRecurrent_iff_finite.{0}] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨α₁, hfin₁, hne₁, c₁, hc₁⟩ := h₁
  obtain ⟨α₂, hfin₂, hne₂, c₂, hc₂⟩ := h₂
  obtain ⟨x, d, hd, hpos, heq⟩ :=
    (isChromaticallyRecurrent_iff_finite.{0}.mp h) (α₁ × α₂) (fun n ↦ (c₁ n, c₂ n))
  rcases hd with hd₁ | hd₂
  · exact hc₁ x d hd₁ hpos (congrArg Prod.fst heq)
  · exact hc₂ x d hd₂ hpos (congrArg Prod.snd heq)

/-- A subset $S \subseteq \mathbb{N}$ is *AP-chromatically $\ell$-recurrent* if for every finite
number of colors $r \ge 1$ and every coloring $c : \mathbb{N} \to \mathrm{Fin}\,r$, there exist
$x \in \mathbb{N}$ and $d \in S$ with $d > 0$ such that the $(\ell + 1)$-term arithmetic progression
$x, x + d, \dots, x + \ell d$ is monochromatic under $c$. -/
def IsAPChromaticallyRecurrent (ℓ : ℕ) (S : Set ℕ) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r,
    ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, j ≤ ℓ → c (x + j * d) = c x

/-- Definitional unfolding of `Dynamics.IsAPChromaticallyRecurrent`. -/
lemma isAPChromaticallyRecurrent_def (ℓ : ℕ) (S : Set ℕ) :
    IsAPChromaticallyRecurrent ℓ S =
      ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r,
        ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, j ≤ ℓ → c (x + j * d) = c x :=
  rfl

/-- Logical characterization of `Dynamics.IsAPChromaticallyRecurrent`. -/
@[grind =]
lemma isAPChromaticallyRecurrent_iff {ℓ : ℕ} {S : Set ℕ} :
    IsAPChromaticallyRecurrent ℓ S ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r,
        ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, j ≤ ℓ → c (x + j * d) = c x :=
  Iff.rfl

/-- Monotonicity of `Dynamics.IsAPChromaticallyRecurrent` under set inclusion. -/
theorem IsAPChromaticallyRecurrent.mono {ℓ : ℕ} {S₁ S₂ : Set ℕ}
    (hS : IsAPChromaticallyRecurrent ℓ S₁) (h : S₁ ⊆ S₂) :
    IsAPChromaticallyRecurrent ℓ S₂ := by
  intro r hr c
  obtain ⟨x, d, hd, hpos, hAP⟩ := hS r hr c
  exact ⟨x, d, h hd, hpos, hAP⟩

/-- Antitonicity of `Dynamics.IsAPChromaticallyRecurrent` in the progression length $\ell$. -/
theorem IsAPChromaticallyRecurrent.anti_order {ℓ₁ ℓ₂ : ℕ} {S : Set ℕ}
    (hS : IsAPChromaticallyRecurrent ℓ₂ S) (hℓ : ℓ₁ ≤ ℓ₂) :
    IsAPChromaticallyRecurrent ℓ₁ S := by
  intro r hr c
  obtain ⟨x, d, hd, hpos, hAP⟩ := hS r hr c
  exact ⟨x, d, hd, hpos, fun j hj ↦ hAP j (hj.trans hℓ)⟩

/-- Removing $0$ from $S$ does not affect AP-chromatic $\ell$-recurrence. -/
@[simp]
theorem isAPChromaticallyRecurrent_diff_zero_iff {ℓ : ℕ} {S : Set ℕ} :
    IsAPChromaticallyRecurrent ℓ (S \ {0}) ↔ IsAPChromaticallyRecurrent ℓ S := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h r hr c ↦ ?_⟩
  obtain ⟨x, d, hd, hpos, hAP⟩ := h r hr c
  exact ⟨x, d, ⟨hd, Nat.ne_of_gt hpos⟩, hpos, hAP⟩

/-- Every AP-chromatically $\ell$-recurrent set contains at least one positive integer. -/
theorem IsAPChromaticallyRecurrent.nonempty {ℓ : ℕ} {S : Set ℕ}
    (hS : IsAPChromaticallyRecurrent ℓ S) :
    (S ∩ Set.Ioi 0).Nonempty := by
  obtain ⟨_, d, hd, hpos, -⟩ := hS 1 le_rfl (fun _ ↦ 0)
  exact ⟨d, hd, hpos⟩

/-- The empty set is not AP-chromatically $\ell$-recurrent. -/
@[simp]
theorem not_isAPChromaticallyRecurrent_empty {ℓ : ℕ} :
    ¬ IsAPChromaticallyRecurrent ℓ ∅ := by
  intro h
  obtain ⟨d, hd, -⟩ := h.nonempty
  exact hd

/-- For $\ell = 1$, AP-chromatic $1$-recurrence coincides with `Dynamics.IsChromaticallyRecurrent`.
-/
@[simp]
theorem isAPChromaticallyRecurrent_one_iff {S : Set ℕ} :
    IsAPChromaticallyRecurrent 1 S ↔ IsChromaticallyRecurrent S := by
  refine ⟨fun h r hr c ↦ ?_, fun h r hr c ↦ ?_⟩
  · obtain ⟨x, d, hd, hpos, hAP⟩ := h r hr c
    have h1 := hAP 1 le_rfl
    rw [one_mul] at h1
    exact ⟨x, d, hd, hpos, h1.symm⟩
  · obtain ⟨x, d, hd, hpos, heq⟩ := h r hr c
    refine ⟨x, d, hd, hpos, fun j hj ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp
    · simpa only [one_mul] using heq.symm

/-- Positive-basepoint characterization of `Dynamics.IsAPChromaticallyRecurrent`: isolating $0$ with
a fresh color in $\mathrm{Fin}(r + 1)$ upgrades $x \in \mathbb{N}$ to $x \ge 1$. -/
theorem isAPChromaticallyRecurrent_iff_pos_base {ℓ : ℕ} {S : Set ℕ} :
    IsAPChromaticallyRecurrent ℓ S ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r,
        ∃ x : ℕ, 1 ≤ x ∧ ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, j ≤ ℓ → c (x + j * d) = c x := by
  refine ⟨fun hS r _ c ↦ ?_, fun h r hr c ↦ ?_⟩
  · cases ℓ with
    | zero =>
      obtain ⟨d, hd, hpos⟩ := hS.nonempty
      refine ⟨1, le_rfl, d, hd, hpos, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      simp
    | succ k =>
      let c' : ℕ → Fin (r + 1) := fun n ↦ if n = 0 then Fin.last r else (c n).castSucc
      obtain ⟨x, d, hd, hpos, hAP⟩ := hS (r + 1) (Nat.le_add_left 1 r) c'
      have hx_ne : x ≠ 0 := by
        rintro rfl
        have hd_ne : d ≠ 0 := Nat.ne_of_gt hpos
        have h1 := congrArg Fin.val (hAP 1 (Nat.succ_le_succ (Nat.zero_le k)))
        simp only [c', zero_add, one_mul, hd_ne, ↓reduceIte, Fin.val_castSucc, Fin.val_last] at h1
        exact absurd h1 (ne_of_lt (c d).isLt)
      refine ⟨x, Nat.one_le_iff_ne_zero.mpr hx_ne, d, hd, hpos, fun j hj ↦ ?_⟩
      have hxj_ne : x + j * d ≠ 0 := by omega
      have hstep := hAP j hj
      simp only [c', hx_ne, hxj_ne, ↓reduceIte] at hstep
      exact Fin.castSucc_injective r hstep
  · obtain ⟨x, -, d, hd, hpos, hAP⟩ := h r hr c
    exact ⟨x, d, hd, hpos, hAP⟩

/-- Arbitrary-finite-alphabet characterization of `Dynamics.IsAPChromaticallyRecurrent` across all
finite nonempty types in any universe `v`. -/
theorem isAPChromaticallyRecurrent_iff_finite.{v} {ℓ : ℕ} {S : Set ℕ} :
    IsAPChromaticallyRecurrent ℓ S ↔
      ∀ (α : Type v) [Finite α] [Nonempty α] (c : ℕ → α),
        ∃ x : ℕ, ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, j ≤ ℓ → c (x + j * d) = c x := by
  refine ⟨fun hS α _ _ c ↦ ?_, fun h r hr c ↦ ?_⟩
  · obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    have hne : Nonempty (Fin r) := Nonempty.map e inferInstance
    have hr : 1 ≤ r := Fin.pos hne.some
    obtain ⟨x, d, hd, hpos, hAP⟩ := hS r hr (e ∘ c)
    exact ⟨x, d, hd, hpos, fun j hj ↦ e.injective (hAP j hj)⟩
  · have : Nonempty (ULift.{v} (Fin r)) := ⟨ULift.up ⟨0, hr⟩⟩
    obtain ⟨x, d, hd, hpos, hAP⟩ := h (ULift.{v} (Fin r)) (fun n ↦ ULift.up (c n))
    exact ⟨x, d, hd, hpos, fun j hj ↦ ULift.up.inj (hAP j hj)⟩

end ChromaticRecurrenceSets

/-! ### Section 3: Furstenberg's Topological--Chromatic Equivalence and Symbolic Obstructions -/

section FurstenbergEquivalence

private lemma uliftShift_iterate_down {r : ℕ} (n : ℕ) (ω : ULift (ℕ → Fin r)) (k : ℕ) :
    (((fun w : ULift (ℕ → Fin r) ↦ ULift.up (fun i ↦ w.down (i + 1)))^[n] ω).down) k =
      ω.down (k + n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    exact congrArg ω.down (by omega)

/-- Forward topological--chromatic transfer for progressions: every AP-chromatically
$\ell$-recurrent set is a set of topological $\ell$-power recurrence in every universe `u`, proved
by coloring an orbit according to a finite open $(\varepsilon / 2)$-ball cover of the compact state
space. -/
theorem IsAPChromaticallyRecurrent.isTopPowerRecurrenceSet.{u} {ℓ : ℕ} {S : Set ℕ}
    (hS : IsAPChromaticallyRecurrent ℓ S) :
    IsTopPowerRecurrenceSet.{u} ℓ S := by
  intro X _ _ _ T _ ε hε
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hε)⟩)
  have hmem : ∀ y : X, ∃ z : F, dist y z.1 < ε / 2 := fun y ↦ by
    rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ y)) with ⟨z, hzF, hyz⟩
    exact ⟨⟨z, hzF⟩, Metric.mem_ball.mp hyz⟩
  choose col hcol using hmem
  let x₀ : X := Classical.arbitrary X
  have : Nonempty F := ⟨col x₀⟩
  obtain ⟨m, d, hd, hpos, hAP⟩ :=
    (isAPChromaticallyRecurrent_iff_finite.mp hS) F (fun k ↦ col (T^[k] x₀))
  refine ⟨T^[m] x₀, d, hd, hpos, fun j _ hj₂ ↦ ?_⟩
  have hiter : T^[j * d] (T^[m] x₀) = T^[m + j * d] x₀ := by
    rw [← Function.iterate_add_apply, add_comm]
  rw [hiter]
  have heq : col (T^[m + j * d] x₀) = col (T^[m] x₀) := hAP j hj₂
  have hd₁ : dist (T^[m + j * d] x₀) (col (T^[m] x₀)).1 < ε / 2 :=
    heq ▸ hcol (T^[m + j * d] x₀)
  have hd₂ : dist (col (T^[m] x₀)).1 (T^[m] x₀) < ε / 2 := by
    rw [dist_comm]
    exact hcol (T^[m] x₀)
  exact (dist_triangle _ (col (T^[m] x₀)).1 _).trans_lt
    ((add_lt_add hd₁ hd₂).trans_eq (add_halves ε))

/-- Forward direction of Furstenberg's topological--chromatic equivalence (in every universe `u`):
every chromatically recurrent set is a set of topological recurrence. -/
theorem IsChromaticallyRecurrent.isTopRecurrenceSet.{u} {S : Set ℕ}
    (hS : IsChromaticallyRecurrent S) :
    IsTopRecurrenceSet.{u} S :=
  isTopPowerRecurrenceSet_one_iff.mp
    ((isAPChromaticallyRecurrent_one_iff.mpr hS).isTopPowerRecurrenceSet)

/-- Converse symbolic orbit-closure transfer: if $S$ is a set of topological $\ell$-power recurrence
in universe `u`, then $S$ is AP-chromatically $\ell$-recurrent, proved via the shift-invariant orbit
closure of $c$ inside `ULift.{u} (ℕ → Fin r)` equipped with the lifted `PiNat` metric. -/
theorem IsTopPowerRecurrenceSet.isAPChromaticallyRecurrent.{u} {ℓ : ℕ} {S : Set ℕ}
    (hS : IsTopPowerRecurrenceSet.{u} ℓ S) :
    IsAPChromaticallyRecurrent ℓ S := by
  intro r _ c
  let _ : MetricSpace (ℕ → Fin r) := PiNat.metricSpace
  let σ : ULift.{u} (ℕ → Fin r) → ULift.{u} (ℕ → Fin r) :=
    fun ω ↦ ULift.up (fun k ↦ ω.down (k + 1))
  have hσ_cont : Continuous σ :=
    continuous_uliftUp.comp
      (continuous_pi fun k ↦ (continuous_apply (k + 1)).comp continuous_uliftDown)
  let orb : ℕ → ULift.{u} (ℕ → Fin r) := fun m ↦ ULift.up (fun k ↦ c (m + k))
  let K : Set (ULift.{u} (ℕ → Fin r)) := closure (Set.range orb)
  have hmaps_range : Set.MapsTo σ (Set.range orb) (Set.range orb) := by
    rintro _ ⟨m, rfl⟩
    refine ⟨m + 1, ?_⟩
    apply ULift.ext
    funext k
    exact congrArg c (by omega)
  have hmaps : Set.MapsTo σ K K := hmaps_range.closure hσ_cont
  have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have : Nonempty K := ⟨⟨orb 0, subset_closure ⟨0, rfl⟩⟩⟩
  let σK : K → K := fun y ↦ ⟨σ y.1, hmaps y.2⟩
  have hσK_cont : Continuous σK := (hσ_cont.comp continuous_subtype_val).subtype_mk _
  have hσK_iter : ∀ (n : ℕ) (y : K), (σK^[n] y).1 = σ^[n] y.1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change σ (σK^[n] y).1 = σ (σ^[n] y.1)
      rw [ih y]
  obtain ⟨y, d, hd, hpos, hdist⟩ := hS K σK hσK_cont 1 zero_lt_one
  obtain ⟨_, ⟨x, rfl⟩, hyx⟩ :=
    Metric.mem_closure_iff.mp y.2 ((1 / 2 : ℝ) ^ (ℓ * d)) (by positivity)
  have hdist_orb : dist (orb x).down y.1.down < (1 / 2 : ℝ) ^ (ℓ * d) := by
    rw [dist_comm]
    exact hyx
  have hmatch : ∀ j : ℕ, j ≤ ℓ → c (x + j * d) = y.1.down (j * d) := fun j hj ↦
    PiNat.apply_eq_of_dist_lt hdist_orb (Nat.mul_le_mul_right d hj)
  refine ⟨x, d, hd, hpos, fun j hj ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj_ne
  · simp
  · have hj₁ : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj_ne
    have hstep : dist (σ^[j * d] y.1).down y.1.down < (1 / 2 : ℝ) ^ 0 := by
      have hlt : dist (σK^[j * d] y).1.down y.1.down < 1 := hdist j hj₁ hj
      rwa [pow_zero, ← hσK_iter (j * d) y]
    have hy0 : (σ^[j * d] y.1).down 0 = y.1.down 0 :=
      PiNat.apply_eq_of_dist_lt hstep le_rfl
    rw [uliftShift_iterate_down, zero_add] at hy0
    have hx0 : c x = y.1.down 0 := by simpa using hmatch 0 (Nat.zero_le ℓ)
    rw [hmatch j hj, hy0, hx0]

/-- Converse direction of Furstenberg's topological--chromatic equivalence: every set of topological
recurrence in universe `u` is chromatically recurrent. -/
theorem IsTopRecurrenceSet.isChromaticallyRecurrent.{u} {S : Set ℕ}
    (hS : IsTopRecurrenceSet.{u} S) :
    IsChromaticallyRecurrent S :=
  isAPChromaticallyRecurrent_one_iff.mp
    ((isTopPowerRecurrenceSet_one_iff.mpr hS).isAPChromaticallyRecurrent)

/-- Universe-polymorphic topological--chromatic equivalence for $\ell$-power recurrence: a subset
$S \subseteq \mathbb{N}$ is a set of topological $\ell$-power recurrence in universe `u` if and only
if $S$ is AP-chromatically $\ell$-recurrent. -/
theorem isTopPowerRecurrenceSet_iff_isAPChromaticallyRecurrent.{u} {ℓ : ℕ} {S : Set ℕ} :
    IsTopPowerRecurrenceSet.{u} ℓ S ↔ IsAPChromaticallyRecurrent ℓ S :=
  ⟨IsTopPowerRecurrenceSet.isAPChromaticallyRecurrent,
    IsAPChromaticallyRecurrent.isTopPowerRecurrenceSet⟩

/-- **Furstenberg's Topological--Chromatic Recurrence Equivalence** (universe-polymorphic): a subset
$S \subseteq \mathbb{N}$ is a set of topological recurrence in universe `u` if and only if $S$ is
chromatically recurrent. -/
theorem isTopRecurrenceSet_iff_isChromaticallyRecurrent.{u} {S : Set ℕ} :
    IsTopRecurrenceSet.{u} S ↔ IsChromaticallyRecurrent S :=
  ⟨IsTopRecurrenceSet.isChromaticallyRecurrent, IsChromaticallyRecurrent.isTopRecurrenceSet⟩

/-- Universe invariance of `Dynamics.IsTopPowerRecurrenceSet`: topological $\ell$-power recurrence
in universe `u` is equivalent to topological $\ell$-power recurrence in `Type 0`. -/
theorem isTopPowerRecurrenceSet_iff_ulift.{u} {ℓ : ℕ} {S : Set ℕ} :
    IsTopPowerRecurrenceSet.{u} ℓ S ↔ IsTopPowerRecurrenceSet.{0} ℓ S := by
  rw [isTopPowerRecurrenceSet_iff_isAPChromaticallyRecurrent.{u},
    isTopPowerRecurrenceSet_iff_isAPChromaticallyRecurrent.{0}]

/-- Universe invariance of `Dynamics.IsTopRecurrenceSet`: topological recurrence in universe `u` is
equivalent to topological recurrence in `Type 0`. -/
theorem isTopRecurrenceSet_iff_ulift.{u} {S : Set ℕ} :
    IsTopRecurrenceSet.{u} S ↔ IsTopRecurrenceSet.{0} S := by
  rw [isTopRecurrenceSet_iff_isChromaticallyRecurrent.{u},
    isTopRecurrenceSet_iff_isChromaticallyRecurrent.{0}]

/-- Sets of topological recurrence are partition regular under binary unions. -/
theorem IsTopRecurrenceSet.or_of_union.{u} {S₁ S₂ : Set ℕ}
    (h : IsTopRecurrenceSet.{u} (S₁ ∪ S₂)) :
    IsTopRecurrenceSet.{u} S₁ ∨ IsTopRecurrenceSet.{u} S₂ := by
  rcases h.isChromaticallyRecurrent.or_of_union with h₁ | h₂
  · exact Or.inl h₁.isTopRecurrenceSet
  · exact Or.inr h₂.isTopRecurrenceSet

/-- **Van der Waerden's Theorem** (via Furstenberg--Weiss topological multiple recurrence): for
every $\ell \in \mathbb{N}$, `Set.Ioi 0` is AP-chromatically $\ell$-recurrent, so every finite
coloring of $\mathbb{N}$ contains monochromatic $(\ell + 1)$-term arithmetic progressions of
positive common difference. -/
theorem isAPChromaticallyRecurrent_Ioi_zero (ℓ : ℕ) :
    IsAPChromaticallyRecurrent ℓ (Set.Ioi 0) :=
  (isTopPowerRecurrenceSet_Ioi_zero.{0} ℓ).isAPChromaticallyRecurrent

/-- Every finite coloring of $\mathbb{N}$ admits a monochromatic pair at positive step (`Set.Ioi 0`
is chromatically recurrent). -/
theorem isChromaticallyRecurrent_Ioi_zero :
    IsChromaticallyRecurrent (Set.Ioi 0) :=
  isTopRecurrenceSet_Ioi_zero.{0}.isChromaticallyRecurrent

/-- Finite-coloring $3$-AP obstruction to AP-chromatic $2$-recurrence: if there exists a coloring
$c : \mathbb{N} \to \alpha$ into a finite type $\alpha$ avoiding monochromatic $3$-term progressions
$\{x, x + d, x + 2d\}$ with positive step $d \in S$, then $S$ is not AP-chromatically $2$-recurrent.
-/
theorem not_isAPChromaticallyRecurrent_two_of_coloring {α : Type*} [Finite α] {S : Set ℕ}
    (c : ℕ → α)
    (hc : ∀ x : ℕ, ∀ d ∈ S, 0 < d → ¬ (c x = c (x + d) ∧ c x = c (x + 2 * d))) :
    ¬ IsAPChromaticallyRecurrent 2 S := by
  intro hAP
  have : Nonempty α := ⟨c 0⟩
  obtain ⟨x, d, hd, hpos, hprog⟩ := (isAPChromaticallyRecurrent_iff_finite.mp hAP) α c
  have h1 : c x = c (x + d) := by simpa only [one_mul] using (hprog 1 (by omega)).symm
  have h2 : c x = c (x + 2 * d) := (hprog 2 le_rfl).symm
  exact hc x d hd hpos ⟨h1, h2⟩

/-- Finite-coloring $3$-AP obstruction to topological $2$-power recurrence: if there exists a
coloring $c : \mathbb{N} \to \alpha$ into a finite type $\alpha$ avoiding monochromatic $3$-term
progressions $\{x, x + d, x + 2d\}$ with positive step $d \in S$, then $S$ is not a set of
topological $2$-power recurrence in any universe `u`. -/
theorem not_isTopPowerRecurrenceSet_two_of_coloring.{u, v} {α : Type v} [Finite α] {S : Set ℕ}
    (c : ℕ → α)
    (hc : ∀ x : ℕ, ∀ d ∈ S, 0 < d → ¬ (c x = c (x + d) ∧ c x = c (x + 2 * d))) :
    ¬ IsTopPowerRecurrenceSet.{u} 2 S :=
  fun hTop ↦ not_isAPChromaticallyRecurrent_two_of_coloring c hc hTop.isAPChromaticallyRecurrent

end FurstenbergEquivalence

end Dynamics

/-! ### Section 4: Measurable-to-Topological Bridge and Sharpness Benchmarks -/

namespace MeasureTheory

/-- **Krylov--Bogoliubov Measurable-to-Topological Recurrence Bridge**: every set of measurable
recurrence (`PaperLib.MeasureTheory.IsRecurrenceSet`) is a set of topological recurrence in every
universe, proved by covering any compact metric system $(X, T)$ with finitely many open
$(\varepsilon / 2)$-balls and applying measurable recurrence to a positive-measure ball for a
Krylov--Bogoliubov invariant Borel probability measure. -/
theorem IsRecurrenceSet.isTopRecurrenceSet.{u, v} {S : Set ℕ}
    (hS : PaperLib.MeasureTheory.IsRecurrenceSet.{v} S) :
    Dynamics.IsTopRecurrenceSet.{u} S := by
  have hS_u : PaperLib.MeasureTheory.IsRecurrenceSet.{u} S :=
    PaperLib.MeasureTheory.isRecurrenceSet_iff_zero.mpr
      (PaperLib.MeasureTheory.isRecurrenceSet_iff_zero.mp hS)
  intro X _ _ _ T hT ε hε
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hmp, -, hprob⟩ := exists_measurePreserving_probabilityMeasure hT
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hε)⟩)
  have hex : ∃ z ∈ F, μ (Metric.ball z (ε / 2)) ≠ 0 := by
    by_contra! hzero
    have hunion_zero : μ (⋃ z ∈ F, Metric.ball z (ε / 2)) = 0 :=
      (measure_biUnion_null_iff F.countable_toSet).mpr hzero
    have huniv : (⋃ z ∈ F, Metric.ball z (ε / 2)) = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _) hF
    rw [huniv, measure_univ] at hunion_zero
    exact one_ne_zero hunion_zero
  obtain ⟨z, -, hμz⟩ := hex
  obtain ⟨n, hn, hpos, hret⟩ := hS_u μ hmp Metric.isOpen_ball.measurableSet hμz
  obtain ⟨x, hx₁, hx₂⟩ := nonempty_of_measure_ne_zero hret
  have hd₁ : dist (T^[n] x) z < ε / 2 := Metric.mem_ball.mp hx₂
  have hd₂ : dist z x < ε / 2 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₁
  exact ⟨x, n, hn, hpos,
    (dist_triangle _ z _).trans_lt ((add_lt_add hd₁ hd₂).trans_eq (add_halves ε))⟩

/-- Every set of measurable recurrence is chromatically recurrent. -/
theorem IsRecurrenceSet.isChromaticallyRecurrent.{u} {S : Set ℕ}
    (hS : PaperLib.MeasureTheory.IsRecurrenceSet.{u} S) :
    Dynamics.IsChromaticallyRecurrent S :=
  (IsRecurrenceSet.isTopRecurrenceSet.{0, u} hS).isChromaticallyRecurrent

/-- Every set of nice recurrence is a set of topological recurrence in every universe. -/
theorem IsNiceRecurrence.isTopRecurrenceSet.{u, v} {S : Set ℕ}
    (hS : PaperLib.MeasureTheory.IsNiceRecurrence.{v} S) :
    Dynamics.IsTopRecurrenceSet.{u} S :=
  IsRecurrenceSet.isTopRecurrenceSet hS.isRecurrenceSet

/-- Every set of nice recurrence is chromatically recurrent. -/
theorem IsNiceRecurrence.isChromaticallyRecurrent.{u} {S : Set ℕ}
    (hS : PaperLib.MeasureTheory.IsNiceRecurrence.{u} S) :
    Dynamics.IsChromaticallyRecurrent S :=
  IsRecurrenceSet.isChromaticallyRecurrent hS.isRecurrenceSet

end MeasureTheory

namespace Dynamics

/-- The set of odd natural numbers is not chromatically recurrent, witnessed by the parity coloring
$n \mapsto n \bmod 2$. -/
theorem not_isChromaticallyRecurrent_setOf_odd :
    ¬ IsChromaticallyRecurrent {n : ℕ | Odd n} := by
  intro hodd
  obtain ⟨x, d, hd, -, heq⟩ :=
    hodd 2 (by omega) (fun n ↦ ⟨n % 2, Nat.mod_lt n Nat.two_pos⟩)
  have hval := congrArg Fin.val heq
  dsimp only at hval
  obtain ⟨k, rfl⟩ := hd
  omega

/-- Concrete negative benchmark on compact metric dynamics: the set of odd natural numbers is not a
set of topological recurrence in any universe `u`. -/
theorem not_isTopRecurrenceSet_setOf_odd.{u} :
    ¬ IsTopRecurrenceSet.{u} {n : ℕ | Odd n} :=
  fun h ↦ not_isChromaticallyRecurrent_setOf_odd h.isChromaticallyRecurrent

/-- The set of odd natural numbers is not a set of topological $2$-power recurrence. -/
theorem not_isTopPowerRecurrenceSet_two_setOf_odd.{u} :
    ¬ IsTopPowerRecurrenceSet.{u} 2 {n : ℕ | Odd n} :=
  not_isTopPowerRecurrenceSet_two_of_coloring
    (fun n : ℕ ↦ (⟨n % 2, Nat.mod_lt n Nat.two_pos⟩ : Fin 2))
    (fun x d hd _ ⟨h1, _⟩ ↦ by
      have hval := congrArg Fin.val h1
      dsimp only at hval
      obtain ⟨k, rfl⟩ := hd
      omega)

end Dynamics
