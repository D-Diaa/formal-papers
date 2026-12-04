module

public import PaperLib.Optimization.IntegerProgramming.TransportationPolytope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# 3-Dimensional Monge Sequences and North-West-Up Optimality

This module formalizes Rudolf's necessary and sufficient characterization (1998) of
3-dimensional Monge sequences for the 3-way axial transportation problem and proves optimality
of the generalized 3D North-West-Up greedy algorithm (`Matrix.northWestUp`).

1. **Rudolf's 3-dimensional Monge sequence predicate**: `Matrix.IsThreeDimMongeSequence seq c`
   captures the 2-term corner-swap inequalities and 3-term 6-entry swap disjunction whenever a
   corner `(i₁, j₁, k₁)` precedes the remaining entries of the corresponding `2 × 2 × 2` or
   `3 × 3 × 3` sub-box along `seq`.
2. **Optimality characterization**: `Matrix.northWestUp_isMinOn_of_isThreeDimMongeSequence` proves
   that every 3-dimensional Monge sequence makes `Matrix.northWestUp seq a₁ a₂ a₃` an optimal
   solution for all nonnegative equal-sum 1-marginals `a₁, a₂, a₃`; conversely,
   `Matrix.isThreeDimMongeSequence_of_forall_northWestUp_isMinOn` proves necessity (already over
   small integer marginals), yielding
   `Matrix.isThreeDimMongeSequence_iff_forall_northWestUp_isMinOn`.

## Main declarations

- `Matrix.IsThreeDimMongeSequence`, `Matrix.isThreeDimMongeSequence_def`,
  `Matrix.isThreeDimMongeSequence_iff`: Rudolf's 3D Monge sequence predicate.
- `Matrix.northWestUp_isMinOn_of_isThreeDimMongeSequence`,
  `Matrix.isThreeDimMongeSequence_of_forall_northWestUp_isMinOn`,
  `Matrix.isThreeDimMongeSequence_iff_forall_northWestUp_isMinOn`: necessity and sufficiency
  characterizing optimality of generalized 3D North-West-Up.
-/

public section

namespace Matrix

/-! ### 1. Rudolf's 3-dimensional Monge sequence predicate -/

section MongeDef

variable {l m n : Type*}

/-- Rudolf's (1998) necessary and sufficient 3-dimensional Monge sequence condition for a list
`seq : List (l × m × n)` and cost array `c : l × m × n → ℝ`. Comparing positions by `seq.idxOf`,
each minimal corner `(i₁, j₁, k₁)` of any `2 × 2 × 2` box satisfies the three 2-term swap
inequalities, and each minimal corner `(i₁, j₁, k₁)` of any `3 × 3 × 3` box with
`i₂, i₃ ≠ i₁`, `j₂, j₃ ≠ j₁`, `k₂, k₃ ≠ k₁` satisfies at least one of the four 3-term swap
inequalities against `(i₁, j₂, k₂), (i₂, j₁, k₃), (i₃, j₃, k₁)`. -/
def IsThreeDimMongeSequence [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (seq : List (l × m × n)) (c : l × m × n → ℝ) : Prop :=
  (∀ i₁ i₂ : l, ∀ j₁ j₂ : m, ∀ k₁ k₂ : n,
    (∀ q : l × m × n, (q.1 = i₁ ∨ q.1 = i₂) → (q.2.1 = j₁ ∨ q.2.1 = j₂) →
        (q.2.2 = k₁ ∨ q.2.2 = k₂) → q ≠ (i₁, j₁, k₁) →
        seq.idxOf (i₁, j₁, k₁) < seq.idxOf q) →
      c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₁, j₁, k₂) + c (i₂, j₂, k₁) ∧
      c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₁, j₂, k₁) + c (i₂, j₁, k₂) ∧
      c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₂, j₁, k₁) + c (i₁, j₂, k₂)) ∧
  (∀ i₁ i₂ i₃ : l, ∀ j₁ j₂ j₃ : m, ∀ k₁ k₂ k₃ : n,
    i₂ ≠ i₁ → i₃ ≠ i₁ → j₂ ≠ j₁ → j₃ ≠ j₁ → k₂ ≠ k₁ → k₃ ≠ k₁ →
    (∀ q : l × m × n, (q.1 = i₁ ∨ q.1 = i₂ ∨ q.1 = i₃) →
        (q.2.1 = j₁ ∨ q.2.1 = j₂ ∨ q.2.1 = j₃) → (q.2.2 = k₁ ∨ q.2.2 = k₂ ∨ q.2.2 = k₃) →
        q ≠ (i₁, j₁, k₁) → seq.idxOf (i₁, j₁, k₁) < seq.idxOf q) →
      c (i₁, j₁, k₁) + c (i₂, j₂, k₂) + c (i₃, j₃, k₃) ≤
          c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
      c (i₁, j₁, k₁) + c (i₂, j₂, k₃) + c (i₃, j₃, k₂) ≤
          c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
      c (i₁, j₁, k₁) + c (i₂, j₃, k₂) + c (i₃, j₂, k₃) ≤
          c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
      c (i₁, j₁, k₁) + c (i₂, j₃, k₃) + c (i₃, j₂, k₂) ≤
          c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁))

/-- Definitional unfolding of `Matrix.IsThreeDimMongeSequence`. -/
lemma isThreeDimMongeSequence_def [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (seq : List (l × m × n)) (c : l × m × n → ℝ) :
    IsThreeDimMongeSequence seq c =
      ((∀ i₁ i₂ : l, ∀ j₁ j₂ : m, ∀ k₁ k₂ : n,
        (∀ q : l × m × n, (q.1 = i₁ ∨ q.1 = i₂) → (q.2.1 = j₁ ∨ q.2.1 = j₂) →
            (q.2.2 = k₁ ∨ q.2.2 = k₂) → q ≠ (i₁, j₁, k₁) →
            seq.idxOf (i₁, j₁, k₁) < seq.idxOf q) →
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₁, j₁, k₂) + c (i₂, j₂, k₁) ∧
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₁, j₂, k₁) + c (i₂, j₁, k₂) ∧
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₂, j₁, k₁) + c (i₁, j₂, k₂)) ∧
      (∀ i₁ i₂ i₃ : l, ∀ j₁ j₂ j₃ : m, ∀ k₁ k₂ k₃ : n,
        i₂ ≠ i₁ → i₃ ≠ i₁ → j₂ ≠ j₁ → j₃ ≠ j₁ → k₂ ≠ k₁ → k₃ ≠ k₁ →
        (∀ q : l × m × n, (q.1 = i₁ ∨ q.1 = i₂ ∨ q.1 = i₃) →
            (q.2.1 = j₁ ∨ q.2.1 = j₂ ∨ q.2.1 = j₃) →
            (q.2.2 = k₁ ∨ q.2.2 = k₂ ∨ q.2.2 = k₃) →
            q ≠ (i₁, j₁, k₁) → seq.idxOf (i₁, j₁, k₁) < seq.idxOf q) →
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) + c (i₃, j₃, k₃) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
          c (i₁, j₁, k₁) + c (i₂, j₂, k₃) + c (i₃, j₃, k₂) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
          c (i₁, j₁, k₁) + c (i₂, j₃, k₂) + c (i₃, j₂, k₃) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
          c (i₁, j₁, k₁) + c (i₂, j₃, k₃) + c (i₃, j₂, k₂) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁))) := by
  rfl

/-- Characterization of `Matrix.IsThreeDimMongeSequence`. -/
@[simp, grind =]
lemma isThreeDimMongeSequence_iff [DecidableEq l] [DecidableEq m] [DecidableEq n]
    {seq : List (l × m × n)} {c : l × m × n → ℝ} :
    IsThreeDimMongeSequence seq c ↔
      (∀ i₁ i₂ : l, ∀ j₁ j₂ : m, ∀ k₁ k₂ : n,
        (∀ q : l × m × n, (q.1 = i₁ ∨ q.1 = i₂) → (q.2.1 = j₁ ∨ q.2.1 = j₂) →
            (q.2.2 = k₁ ∨ q.2.2 = k₂) → q ≠ (i₁, j₁, k₁) →
            seq.idxOf (i₁, j₁, k₁) < seq.idxOf q) →
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₁, j₁, k₂) + c (i₂, j₂, k₁) ∧
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₁, j₂, k₁) + c (i₂, j₁, k₂) ∧
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) ≤ c (i₂, j₁, k₁) + c (i₁, j₂, k₂)) ∧
      (∀ i₁ i₂ i₃ : l, ∀ j₁ j₂ j₃ : m, ∀ k₁ k₂ k₃ : n,
        i₂ ≠ i₁ → i₃ ≠ i₁ → j₂ ≠ j₁ → j₃ ≠ j₁ → k₂ ≠ k₁ → k₃ ≠ k₁ →
        (∀ q : l × m × n, (q.1 = i₁ ∨ q.1 = i₂ ∨ q.1 = i₃) →
            (q.2.1 = j₁ ∨ q.2.1 = j₂ ∨ q.2.1 = j₃) →
            (q.2.2 = k₁ ∨ q.2.2 = k₂ ∨ q.2.2 = k₃) →
            q ≠ (i₁, j₁, k₁) → seq.idxOf (i₁, j₁, k₁) < seq.idxOf q) →
          c (i₁, j₁, k₁) + c (i₂, j₂, k₂) + c (i₃, j₃, k₃) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
          c (i₁, j₁, k₁) + c (i₂, j₂, k₃) + c (i₃, j₃, k₂) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
          c (i₁, j₁, k₁) + c (i₂, j₃, k₂) + c (i₃, j₂, k₃) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁) ∨
          c (i₁, j₁, k₁) + c (i₂, j₃, k₃) + c (i₃, j₂, k₂) ≤
              c (i₁, j₂, k₂) + c (i₂, j₁, k₃) + c (i₃, j₃, k₁)) := by
  rw [isThreeDimMongeSequence_def]

end MongeDef

/-! ### 2. Sufficiency and necessity for North-West-Up optimality -/

section Optimality

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq l] [DecidableEq m] [DecidableEq n]

private lemma idxOf_append_lt {α : Type*} [DecidableEq α] {pref tail : List α} {p q : α}
    (hn : (pref ++ p :: tail).Nodup) (hq : q ∈ tail) :
    (pref ++ p :: tail).idxOf p < (pref ++ p :: tail).idxOf q := by
  induction pref with
  | nil =>
    have hnp : p ∉ tail := (List.nodup_cons.1 hn).1
    have hqp : q ≠ p := fun heq ↦ hnp (heq ▸ hq)
    simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hqp.symm]
  | cons a pref ih =>
    have hnd := List.nodup_cons.1 hn
    have hap : a ≠ p := fun heq ↦ hnd.1 (heq ▸ by simp)
    have haq : a ≠ q := fun heq ↦ hnd.1 (heq ▸ by simp [hq])
    simp only [List.cons_append, List.idxOf_cons_ne _ hap, List.idxOf_cons_ne _ haq]
    exact Nat.succ_lt_succ (ih hnd.2)

private lemma continuous_sum_univ_monge {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have aux : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact aux Finset.univ

omit [Fintype l] in
private lemma sum_ite_eq_fst (t : l × m × n) (ε : ℝ) (i : l) :
    ∑ j : m, ∑ k : n, (if (i, j, k) = t then ε else 0) = if t.1 = i then ε else 0 := by
  trans ∑ bc : m × n, (if (i, bc) = t then ε else 0)
  · exact (Fintype.sum_prod_type (fun bc : m × n ↦ if (i, bc) = t then ε else 0)).symm
  by_cases hti : t.1 = i
  · rw [ite_eq_left hti, Finset.sum_eq_single t.2]
    · have heq : (i, t.2) = t := Prod.ext hti.symm rfl
      exact ite_eq_left heq
    · intro bc _ hne; exact ite_eq_right fun h ↦ hne (congrArg Prod.snd h)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hti]
    exact Finset.sum_eq_zero fun bc _ ↦ ite_eq_right fun h ↦ hti (congrArg Prod.fst h).symm

omit [Fintype m] in
private lemma sum_ite_eq_snd₁ (t : l × m × n) (ε : ℝ) (j : m) :
    ∑ i : l, ∑ k : n, (if (i, j, k) = t then ε else 0) = if t.2.1 = j then ε else 0 := by
  trans ∑ ac : l × n, (if (ac.1, j, ac.2) = t then ε else 0)
  · exact (Fintype.sum_prod_type (fun ac : l × n ↦ if (ac.1, j, ac.2) = t then ε else 0)).symm
  by_cases htj : t.2.1 = j
  · rw [ite_eq_left htj, Finset.sum_eq_single (t.1, t.2.2)]
    · have heq : (t.1, j, t.2.2) = t := Prod.ext rfl (Prod.ext htj.symm rfl)
      exact ite_eq_left heq
    · intro ac _ hne
      exact ite_eq_right fun (h : (ac.1, j, ac.2) = t) ↦ hne (by cases h; rfl)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right htj]
    exact Finset.sum_eq_zero fun ac _ ↦ ite_eq_right fun h ↦ htj (congrArg (·.2.1) h).symm

omit [Fintype n] in
private lemma sum_ite_eq_snd₂ (t : l × m × n) (ε : ℝ) (k : n) :
    ∑ i : l, ∑ j : m, (if (i, j, k) = t then ε else 0) = if t.2.2 = k then ε else 0 := by
  trans ∑ ab : l × m, (if (ab.1, ab.2, k) = t then ε else 0)
  · exact (Fintype.sum_prod_type (fun ab : l × m ↦ if (ab.1, ab.2, k) = t then ε else 0)).symm
  by_cases htk : t.2.2 = k
  · rw [ite_eq_left htk, Finset.sum_eq_single (t.1, t.2.1)]
    · have heq : (t.1, t.2.1, k) = t := Prod.ext rfl (Prod.ext rfl htk.symm)
      exact ite_eq_left heq
    · intro ab _ hne
      exact ite_eq_right fun (h : (ab.1, ab.2, k) = t) ↦ hne (by cases h; rfl)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right htk]
    exact Finset.sum_eq_zero fun ab _ ↦ ite_eq_right fun h ↦ htk (congrArg (·.2.2) h).symm

private lemma sum_mul_ite_eq (c : l × m × n → ℝ) (t : l × m × n) (ε : ℝ) :
    ∑ s : l × m × n, c s * (if s = t then ε else 0) = c t * ε := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

omit [DecidableEq l] [DecidableEq m] [DecidableEq n] in
private lemma entry_le_marginal₁ {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    {y : l × m × n → ℝ} (hy : y ∈ threeWayTransportationPolytope a₁ a₂ a₃) (q : l × m × n) :
    y q ≤ a₁ q.1 := by
  calc y q ≤ ∑ k : n, y (q.1, q.2.1, k) :=
        Finset.single_le_sum (fun k _ ↦ hy.1 (q.1, q.2.1, k)) (Finset.mem_univ q.2.2)
    _ ≤ ∑ j : m, ∑ k : n, y (q.1, j, k) :=
        Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hy.1 (q.1, j, k))
          (Finset.mem_univ q.2.1)
    _ = a₁ q.1 := hy.2.1 q.1

omit [DecidableEq l] [DecidableEq m] [DecidableEq n] in
private lemma entry_le_marginal₂ {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    {y : l × m × n → ℝ} (hy : y ∈ threeWayTransportationPolytope a₁ a₂ a₃) (q : l × m × n) :
    y q ≤ a₂ q.2.1 := by
  calc y q ≤ ∑ k : n, y (q.1, q.2.1, k) :=
        Finset.single_le_sum (fun k _ ↦ hy.1 (q.1, q.2.1, k)) (Finset.mem_univ q.2.2)
    _ ≤ ∑ i : l, ∑ k : n, y (i, q.2.1, k) :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hy.1 (i, q.2.1, k))
          (Finset.mem_univ q.1)
    _ = a₂ q.2.1 := hy.2.2.1 q.2.1

omit [DecidableEq l] [DecidableEq m] [DecidableEq n] in
private lemma entry_le_marginal₃ {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    {y : l × m × n → ℝ} (hy : y ∈ threeWayTransportationPolytope a₁ a₂ a₃) (q : l × m × n) :
    y q ≤ a₃ q.2.2 := by
  calc y q ≤ ∑ j : m, y (q.1, j, q.2.2) :=
        Finset.single_le_sum (fun j _ ↦ hy.1 (q.1, j, q.2.2)) (Finset.mem_univ q.2.1)
    _ ≤ ∑ i : l, ∑ j : m, y (i, j, q.2.2) :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hy.1 (i, j, q.2.2))
          (Finset.mem_univ q.1)
    _ = a₃ q.2.2 := hy.2.2.2 q.2.2

private lemma swap2_feasible {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    {y : l × m × n → ℝ} (hy : y ∈ threeWayTransportationPolytope a₁ a₂ a₃)
    {p r q₁ q₂ : l × m × n}
    (hp1 : p.1 = q₁.1) (hr1 : r.1 = q₂.1)
    (hsum2 : (p.2.1 = q₁.2.1 ∧ r.2.1 = q₂.2.1) ∨ (p.2.1 = q₂.2.1 ∧ r.2.1 = q₁.2.1))
    (hsum3 : (p.2.2 = q₁.2.2 ∧ r.2.2 = q₂.2.2) ∨ (p.2.2 = q₂.2.2 ∧ r.2.2 = q₁.2.2))
    (hq_ne : q₁ ≠ q₂) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ y q₁) (hε2 : ε ≤ y q₂) :
    let y' : l × m × n → ℝ := fun s ↦
      y s + (if s = p then ε else 0) + (if s = r then ε else 0) -
        (if s = q₁ then ε else 0) - (if s = q₂ then ε else 0)
    y' ∈ threeWayTransportationPolytope a₁ a₂ a₃ := by
  intro y'
  refine ⟨fun s ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hys := hy.1 s
    dsimp [y']
    by_cases h1 : s = q₁
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hq_ne]; split_ifs <;> linarith
    · rw [ite_eq_right h1]
      by_cases h2 : s = q₂
      · subst h2; rw [ite_eq_left rfl]; split_ifs <;> linarith
      · rw [ite_eq_right h2]; split_ifs <;> linarith
  · have hyi := hy.2.1 i
    simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_eq_fst, hp1, hr1]
    linarith
  · have hyj := hy.2.2.1 j
    rcases hsum2 with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
      simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_eq_snd₁, hj1, hj2] <;>
      linarith
  · have hyk := hy.2.2.2 k
    rcases hsum3 with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
      simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_eq_snd₂, hk1, hk2] <;>
      linarith

private lemma swap2_cost (c y : l × m × n → ℝ) (p r q₁ q₂ : l × m × n) (ε : ℝ) :
    let y' : l × m × n → ℝ := fun s ↦
      y s + (if s = p then ε else 0) + (if s = r then ε else 0) -
        (if s = q₁ then ε else 0) - (if s = q₂ then ε else 0)
    ∑ s, c s * y' s = (∑ s, c s * y s) + ε * (c p + c r - c q₁ - c q₂) := by
  intro y'
  have hadd :
      ∑ s, c s * y' s =
        (∑ s, c s * y s) + (∑ s, c s * (if s = p then ε else 0)) +
          (∑ s, c s * (if s = r then ε else 0)) -
          (∑ s, c s * (if s = q₁ then ε else 0)) -
          (∑ s, c s * (if s = q₂ then ε else 0)) := by
    calc ∑ s, c s * y' s
        = ∑ s, (c s * y s + c s * (if s = p then ε else 0) + c s * (if s = r then ε else 0) -
            c s * (if s = q₁ then ε else 0) - c s * (if s = q₂ then ε else 0)) :=
          Finset.sum_congr rfl fun s _ ↦ by dsimp [y']; ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hadd, sum_mul_ite_eq, sum_mul_ite_eq, sum_mul_ite_eq, sum_mul_ite_eq]
  ring

private lemma swap3_feasible {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    {y : l × m × n → ℝ} (hy : y ∈ threeWayTransportationPolytope a₁ a₂ a₃)
    {i₁ i₂ i₃ : l} {j₁ j₂ j₃ : m} {k₁ k₂ k₃ : n} {r₁ r₂ : l × m × n}
    (hr : (r₁ = (i₂, j₂, k₂) ∧ r₂ = (i₃, j₃, k₃)) ∨
      (r₁ = (i₂, j₂, k₃) ∧ r₂ = (i₃, j₃, k₂)) ∨
      (r₁ = (i₂, j₃, k₂) ∧ r₂ = (i₃, j₂, k₃)) ∨
      (r₁ = (i₂, j₃, k₃) ∧ r₂ = (i₃, j₂, k₂)))
    (hi21 : i₂ ≠ i₁) (hi31 : i₃ ≠ i₁) (hj31 : j₃ ≠ j₁) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ y (i₁, j₂, k₂)) (hε2 : ε ≤ y (i₂, j₁, k₃)) (hε3 : ε ≤ y (i₃, j₃, k₁)) :
    let y' : l × m × n → ℝ := fun s ↦
      y s + (if s = (i₁, j₁, k₁) then ε else 0) + (if s = r₁ then ε else 0) +
        (if s = r₂ then ε else 0) - (if s = (i₁, j₂, k₂) then ε else 0) -
        (if s = (i₂, j₁, k₃) then ε else 0) - (if s = (i₃, j₃, k₁) then ε else 0)
    y' ∈ threeWayTransportationPolytope a₁ a₂ a₃ := by
  intro y'
  have hq12 : (i₁, j₂, k₂) ≠ (i₂, j₁, k₃) := fun h ↦ hi21 (congrArg Prod.fst h).symm
  have hq13 : (i₁, j₂, k₂) ≠ (i₃, j₃, k₁) := fun h ↦ hi31 (congrArg Prod.fst h).symm
  have hq23 : (i₂, j₁, k₃) ≠ (i₃, j₃, k₁) := fun h ↦ hj31 (congrArg (·.2.1) h).symm
  refine ⟨fun s ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hys := hy.1 s
    dsimp [y']
    by_cases h1 : s = (i₁, j₂, k₂)
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hq12, ite_eq_right hq13]; split_ifs <;> linarith
    · rw [ite_eq_right h1]
      by_cases h2 : s = (i₂, j₁, k₃)
      · subst h2; rw [ite_eq_left rfl, ite_eq_right hq23]; split_ifs <;> linarith
      · rw [ite_eq_right h2]
        by_cases h3 : s = (i₃, j₃, k₁)
        · subst h3; rw [ite_eq_left rfl]; split_ifs <;> linarith
        · rw [ite_eq_right h3]; split_ifs <;> linarith
  · have hyi := hy.2.1 i
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_eq_fst]; linarith
  · have hyj := hy.2.2.1 j
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_eq_snd₁]; linarith
  · have hyk := hy.2.2.2 k
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_eq_snd₂]; linarith

private lemma swap3_cost (c y : l × m × n → ℝ) (p r₁ r₂ q₁ q₂ q₃ : l × m × n) (ε : ℝ) :
    let y' : l × m × n → ℝ := fun s ↦
      y s + (if s = p then ε else 0) + (if s = r₁ then ε else 0) +
        (if s = r₂ then ε else 0) - (if s = q₁ then ε else 0) -
        (if s = q₂ then ε else 0) - (if s = q₃ then ε else 0)
    ∑ s, c s * y' s = (∑ s, c s * y s) + ε * (c p + c r₁ + c r₂ - c q₁ - c q₂ - c q₃) := by
  intro y'
  have hadd :
      ∑ s, c s * y' s =
        (∑ s, c s * y s) + (∑ s, c s * (if s = p then ε else 0)) +
          (∑ s, c s * (if s = r₁ then ε else 0)) +
          (∑ s, c s * (if s = r₂ then ε else 0)) -
          (∑ s, c s * (if s = q₁ then ε else 0)) -
          (∑ s, c s * (if s = q₂ then ε else 0)) -
          (∑ s, c s * (if s = q₃ then ε else 0)) := by
    calc ∑ s, c s * y' s
        = ∑ s, (c s * y s + c s * (if s = p then ε else 0) + c s * (if s = r₁ then ε else 0) +
            c s * (if s = r₂ then ε else 0) - c s * (if s = q₁ then ε else 0) -
            c s * (if s = q₂ then ε else 0) - c s * (if s = q₃ then ε else 0)) :=
          Finset.sum_congr rfl fun s _ ↦ by dsimp [y']; ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hadd, sum_mul_ite_eq, sum_mul_ite_eq, sum_mul_ite_eq,
    sum_mul_ite_eq, sum_mul_ite_eq, sum_mul_ite_eq]
  ring

private lemma northWestUp_isMinOn_aux (seq : List (l × m × n)) (hmem : ∀ p, p ∈ seq)
    (c : l × m × n → ℝ) (hM : IsThreeDimMongeSequence seq c) :
    ∀ (tail pref : List (l × m × n)), seq = pref ++ tail → seq.Nodup →
      ∀ (r₁ : l → ℝ) (r₂ : m → ℝ) (r₃ : n → ℝ),
        (∀ i, 0 ≤ r₁ i) → (∀ j, 0 ≤ r₂ j) → (∀ k, 0 ≤ r₃ k) →
        (∑ i, r₁ i = ∑ j, r₂ j) → (∑ i, r₁ i = ∑ k, r₃ k) →
        (∀ q ∈ pref, min (r₁ q.1) (min (r₂ q.2.1) (r₃ q.2.2)) = 0) →
        IsMinOn (fun x : l × m × n → ℝ ↦ ∑ p, c p * x p)
          (threeWayTransportationPolytope r₁ r₂ r₃) (northWestUp tail r₁ r₂ r₃) := by
  intro tail
  induction tail with
  | nil =>
    intro pref hseq _ r₁ r₂ r₃ hr₁ hr₂ hr₃ hsum12 hsum13 hpref y hy
    have hx_mem : northWestUp ([] : List (l × m × n)) r₁ r₂ r₃ ∈
        threeWayTransportationPolytope r₁ r₂ r₃ :=
      northWestUp_mem_threeWayTransportationPolytope_of_nodup [] List.nodup_nil hr₁ hr₂ hr₃
        hsum12 hsum13 fun q _ ↦ hpref q (by simpa [hseq] using hmem q)
    have hx0 : ∀ q, northWestUp ([] : List (l × m × n)) r₁ r₂ r₃ q = 0 := fun q ↦
      northWestUp_eq_zero_of_notMem [] r₁ r₂ r₃ (by simp)
    have hr1_0 : ∀ i, r₁ i = 0 := fun i ↦ by
      have := hx_mem.2.1 i
      simp only [hx0, Finset.sum_const_zero] at this
      exact this.symm
    have hy0 : ∀ q, y q = 0 := fun q ↦
      le_antisymm ((entry_le_marginal₁ hy q).trans_eq (hr1_0 q.1)) (hy.1 q)
    simp [hx0, hy0]
  | cons p tail' ih =>
    intro pref hseq hnodup r₁ r₂ r₃ hr₁ hr₂ hr₃ hsum12 hsum13 hpref y₀ hy₀
    rcases p with ⟨i₁, j₁, k₁⟩
    set p : l × m × n := (i₁, j₁, k₁)
    set T := threeWayTransportationPolytope r₁ r₂ r₃
    set obj : (l × m × n → ℝ) → ℝ := fun x ↦ ∑ q, c q * x q
    have hcont_obj : Continuous obj :=
      continuous_sum_univ_monge fun q ↦ continuous_const.mul (continuous_apply q)
    set S : Set (l × m × n → ℝ) := {y ∈ T | obj y ≤ obj y₀}
    have hS_closed : IsClosed S :=
      (isClosed_threeWayTransportationPolytope r₁ r₂ r₃).inter
        (isClosed_le hcont_obj continuous_const)
    have hS_compact : IsCompact S :=
      (isCompact_threeWayTransportationPolytope r₁ r₂ r₃).of_isClosed_subset hS_closed
        fun _ hx ↦ hx.1
    obtain ⟨y, hyS, hy_max⟩ :=
      hS_compact.exists_isMaxOn ⟨y₀, hy₀, le_rfl⟩ (continuous_apply p).continuousOn
    have hyT : y ∈ T := hyS.1
    have hy_cost : obj y ≤ obj y₀ := hyS.2
    let d : ℝ := min (r₁ i₁) (min (r₂ j₁) (r₃ k₁))
    have hyp_le_d : y p ≤ d :=
      le_min (entry_le_marginal₁ hyT p)
        (le_min (entry_le_marginal₂ hyT p) (entry_le_marginal₃ hyT p))
    have hyp_eq_d : y p = d := by
      by_contra hne
      have hyp_lt_d : y p < d := lt_of_le_of_ne hyp_le_d hne
      have hp_lt_1 : y p < r₁ i₁ := lt_of_lt_of_le hyp_lt_d (min_le_left _ _)
      have hp_lt_2 : y p < r₂ j₁ :=
        lt_of_lt_of_le hyp_lt_d ((min_le_right _ _).trans (min_le_left _ _))
      have hp_lt_3 : y p < r₃ k₁ :=
        lt_of_lt_of_le hyp_lt_d ((min_le_right _ _).trans (min_le_right _ _))
      have hq1_ex : ∃ q₁ : l × m × n, q₁.1 = i₁ ∧ q₁ ≠ p ∧ 0 < y q₁ := by
        by_contra hall; push Not at hall
        have hsum_eq : ∑ j : m, ∑ k : n, y (i₁, j, k) = y p := by
          have hprod : ∑ j : m, ∑ k : n, y (i₁, j, k) =
              ∑ jk : m × n, y (i₁, jk.1, jk.2) :=
            (Fintype.sum_prod_type (fun jk : m × n ↦ y (i₁, jk.1, jk.2))).symm
          rw [hprod, Finset.sum_eq_single (j₁, k₁)]
          · intro ⟨j, k⟩ _ hjk
            exact le_antisymm (hall (i₁, j, k) rfl fun h ↦ hjk (congrArg Prod.snd h))
              (hyT.1 (i₁, j, k))
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        linarith [hyT.2.1 i₁]
      obtain ⟨⟨i_q1, j', k'⟩, hi_q1, hq1_ne, hq1_pos⟩ := hq1_ex
      change i_q1 = i₁ at hi_q1
      rw [hi_q1] at hq1_ne hq1_pos
      have hq2_ex : ∃ q₂ : l × m × n, q₂.2.1 = j₁ ∧ q₂ ≠ p ∧ 0 < y q₂ := by
        by_contra hall; push Not at hall
        have hsum_eq : ∑ i : l, ∑ k : n, y (i, j₁, k) = y p := by
          have hprod : ∑ i : l, ∑ k : n, y (i, j₁, k) =
              ∑ ik : l × n, y (ik.1, j₁, ik.2) :=
            (Fintype.sum_prod_type (fun ik : l × n ↦ y (ik.1, j₁, ik.2))).symm
          rw [hprod, Finset.sum_eq_single (i₁, k₁)]
          · intro ⟨i, k⟩ _ hik
            exact le_antisymm
              (hall (i, j₁, k) rfl fun h ↦ hik (congrArg (fun q : l × m × n ↦ (q.1, q.2.2)) h))
              (hyT.1 (i, j₁, k))
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        linarith [hyT.2.2.1 j₁]
      obtain ⟨⟨i'', j_q2, k''⟩, hj_q2, hq2_ne, hq2_pos⟩ := hq2_ex
      change j_q2 = j₁ at hj_q2
      rw [hj_q2] at hq2_ne hq2_pos
      have hq3_ex : ∃ q₃ : l × m × n, q₃.2.2 = k₁ ∧ q₃ ≠ p ∧ 0 < y q₃ := by
        by_contra hall; push Not at hall
        have hsum_eq : ∑ i : l, ∑ j : m, y (i, j, k₁) = y p := by
          have hprod : ∑ i : l, ∑ j : m, y (i, j, k₁) =
              ∑ ij : l × m, y (ij.1, ij.2, k₁) :=
            (Fintype.sum_prod_type (fun ij : l × m ↦ y (ij.1, ij.2, k₁))).symm
          rw [hprod, Finset.sum_eq_single (i₁, j₁)]
          · intro ⟨i, j⟩ _ hij
            exact le_antisymm
              (hall (i, j, k₁) rfl fun h ↦ hij (congrArg (fun q : l × m × n ↦ (q.1, q.2.1)) h))
              (hyT.1 (i, j, k₁))
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        linarith [hyT.2.2.2 k₁]
      obtain ⟨⟨i''', j''', k_q3⟩, hk_q3, hq3_ne, hq3_pos⟩ := hq3_ex
      change k_q3 = k₁ at hk_q3
      rw [hk_q3] at hq3_ne hq3_pos
      have hr_pos_of_y {q : l × m × n} (hqy : 0 < y q) :
          0 < r₁ q.1 ∧ 0 < r₂ q.2.1 ∧ 0 < r₃ q.2.2 :=
        ⟨hqy.trans_le (entry_le_marginal₁ hyT q), hqy.trans_le (entry_le_marginal₂ hyT q),
          hqy.trans_le (entry_le_marginal₃ hyT q)⟩
      have hidx_gt {q : l × m × n} (hq1 : 0 < r₁ q.1) (hq2 : 0 < r₂ q.2.1)
          (hq3 : 0 < r₃ q.2.2) (hq_ne : q ≠ p) :
          seq.idxOf p < seq.idxOf q := by
        have hq_not_pref : q ∉ pref := fun hqp ↦ by
          have hm := hpref q hqp
          have hmpos : 0 < min (r₁ q.1) (min (r₂ q.2.1) (r₃ q.2.2)) :=
            lt_min hq1 (lt_min hq2 hq3)
          linarith
        have hq_mem : q ∈ pref ++ p :: tail' := hseq ▸ hmem q
        rw [List.mem_append, List.mem_cons] at hq_mem
        have hq_tail : q ∈ tail' := by
          rcases hq_mem with hqp | rfl | hqt
          · exact absurd hqp hq_not_pref
          · exact absurd rfl hq_ne
          · exact hqt
        rw [hseq]
        exact idxOf_append_lt (hseq ▸ hnodup) hq_tail
      have hr1 := hr_pos_of_y hq1_pos
      have hr2 := hr_pos_of_y hq2_pos
      have hr3 := hr_pos_of_y hq3_pos
      have hp1 := hr1.1
      have hp2 := hr2.2.1
      have hp3 := hr3.2.2
      have improve2 (qa qb r : l × m × n) (hqa_pos : 0 < y qa) (hqb_pos : 0 < y qb)
          (hq_ne : qa ≠ qb) (hqa_ne : qa ≠ p) (hqb_ne : qb ≠ p)
          (hp_i : p.1 = qa.1) (hr_i : r.1 = qb.1)
          (hsum_j : (p.2.1 = qa.2.1 ∧ r.2.1 = qb.2.1) ∨ (p.2.1 = qb.2.1 ∧ r.2.1 = qa.2.1))
          (hsum_k : (p.2.2 = qa.2.2 ∧ r.2.2 = qb.2.2) ∨ (p.2.2 = qb.2.2 ∧ r.2.2 = qa.2.2))
          (hcost : c p + c r ≤ c qa + c qb) : False := by
        let ε := min (y qa) (y qb)
        have hε0 : 0 < ε := lt_min hqa_pos hqb_pos
        let y' : l × m × n → ℝ := fun s ↦
          y s + (if s = p then ε else 0) + (if s = r then ε else 0) -
            (if s = qa then ε else 0) - (if s = qb then ε else 0)
        have hy'T : y' ∈ T :=
          swap2_feasible hyT hp_i hr_i hsum_j hsum_k hq_ne hε0.le
            (min_le_left _ _) (min_le_right _ _)
        have hy'c : obj y' ≤ obj y₀ := by
          have hc := swap2_cost c y p r qa qb ε
          change obj y' = obj y + ε * (c p + c r - c qa - c qb) at hc
          nlinarith
        have hy'p : y' p ≥ y p + ε := by
          dsimp [y']
          rw [ite_eq_left rfl, ite_eq_right hqa_ne.symm, ite_eq_right hqb_ne.symm]
          split_ifs <;> linarith
        have hmax : y' p ≤ y p := hy_max ⟨hy'T, hy'c⟩
        linarith
      by_cases hj' : j' = j₁
      · rw [hj'] at hq1_ne hq1_pos
        have hk' : k' ≠ k₁ := fun hk ↦ hq1_ne (by simp [hk, p])
        have h2 := hM.1 i₁ i''' j₁ j''' k₁ k' fun q hqi hqj hqk hqp ↦
          hidx_gt
            (by cases hqi with | inl h => rw [h]; exact hp1 | inr h => rw [h]; exact hr3.1)
            (by cases hqj with | inl h => rw [h]; exact hp2 | inr h => rw [h]; exact hr3.2.1)
            (by cases hqk with | inl h => rw [h]; exact hp3 | inr h => rw [h]; exact hr1.2.2)
            hqp
        exact improve2 (i₁, j₁, k') (i''', j''', k₁) (i''', j''', k') hq1_pos hq3_pos
          (fun h ↦ hk' (congrArg (·.2.2) h)) hq1_ne hq3_ne rfl rfl
          (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h2.1
      · by_cases hk' : k' = k₁
        · rw [hk'] at hq1_ne hq1_pos
          have h2 := hM.1 i₁ i'' j₁ j' k₁ k'' fun q hqi hqj hqk hqp ↦
            hidx_gt
              (by cases hqi with | inl h => rw [h]; exact hp1 | inr h => rw [h]; exact hr2.1)
              (by cases hqj with | inl h => rw [h]; exact hp2 | inr h => rw [h]; exact hr1.2.1)
              (by cases hqk with | inl h => rw [h]; exact hp3 | inr h => rw [h]; exact hr2.2.2)
              hqp
          exact improve2 (i₁, j', k₁) (i'', j₁, k'') (i'', j', k'') hq1_pos hq2_pos
            (fun h ↦ hj' (congrArg (·.2.1) h)) hq1_ne hq2_ne rfl rfl
            (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h2.2.1
        · by_cases hi'' : i'' = i₁
          · rw [hi''] at hq2_ne hq2_pos
            have hk'' : k'' ≠ k₁ := fun hk ↦ hq2_ne (by simp [hk, p])
            have h2 := hM.1 i₁ i''' j₁ j''' k₁ k'' fun q hqi hqj hqk hqp ↦
              hidx_gt
                (by cases hqi with | inl h => rw [h]; exact hp1 | inr h => rw [h]; exact hr3.1)
                (by cases hqj with
                  | inl h => rw [h]; exact hp2
                  | inr h => rw [h]; exact hr3.2.1)
                (by cases hqk with
                  | inl h => rw [h]; exact hp3
                  | inr h => rw [h]; exact hr2.2.2)
                hqp
            exact improve2 (i₁, j₁, k'') (i''', j''', k₁) (i''', j''', k'') hq2_pos hq3_pos
              (fun h ↦ hk'' (congrArg (·.2.2) h)) hq2_ne hq3_ne rfl rfl
              (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h2.1
          · by_cases hk'' : k'' = k₁
            · rw [hk''] at hq2_ne hq2_pos
              have h2 := hM.1 i₁ i'' j₁ j' k₁ k' fun q hqi hqj hqk hqp ↦
                hidx_gt
                  (by cases hqi with
                    | inl h => rw [h]; exact hp1
                    | inr h => rw [h]; exact hr2.1)
                  (by cases hqj with
                    | inl h => rw [h]; exact hp2
                    | inr h => rw [h]; exact hr1.2.1)
                  (by cases hqk with
                    | inl h => rw [h]; exact hp3
                    | inr h => rw [h]; exact hr1.2.2)
                  hqp
              exact improve2 (i₁, j', k') (i'', j₁, k₁) (i'', j', k') hq1_pos hq2_pos
                (fun h ↦ hi'' (congrArg Prod.fst h).symm) hq1_ne hq2_ne rfl rfl
                (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (h2.2.2.trans_eq (add_comm _ _))
            · by_cases hi''' : i''' = i₁
              · rw [hi'''] at hq3_ne hq3_pos
                have hj''' : j''' ≠ j₁ := fun hj ↦ hq3_ne (by simp [hj, p])
                have h2 := hM.1 i₁ i'' j₁ j''' k₁ k'' fun q hqi hqj hqk hqp ↦
                  hidx_gt
                    (by cases hqi with
                      | inl h => rw [h]; exact hp1
                      | inr h => rw [h]; exact hr2.1)
                    (by cases hqj with
                      | inl h => rw [h]; exact hp2
                      | inr h => rw [h]; exact hr3.2.1)
                    (by cases hqk with
                      | inl h => rw [h]; exact hp3
                      | inr h => rw [h]; exact hr2.2.2)
                    hqp
                exact improve2 (i₁, j''', k₁) (i'', j₁, k'') (i'', j''', k'') hq3_pos hq2_pos
                  (fun h ↦ hj''' (congrArg (·.2.1) h)) hq3_ne hq2_ne rfl rfl
                  (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h2.2.1
              · by_cases hj''' : j''' = j₁
                · rw [hj'''] at hq3_ne hq3_pos
                  have h2 := hM.1 i₁ i''' j₁ j' k₁ k' fun q hqi hqj hqk hqp ↦
                    hidx_gt
                      (by cases hqi with
                        | inl h => rw [h]; exact hp1
                        | inr h => rw [h]; exact hr3.1)
                      (by cases hqj with
                        | inl h => rw [h]; exact hp2
                        | inr h => rw [h]; exact hr1.2.1)
                      (by cases hqk with
                        | inl h => rw [h]; exact hp3
                        | inr h => rw [h]; exact hr1.2.2)
                      hqp
                  exact improve2 (i₁, j', k') (i''', j₁, k₁) (i''', j', k') hq1_pos hq3_pos
                    (fun h ↦ hi''' (congrArg Prod.fst h).symm) hq1_ne hq3_ne rfl rfl
                    (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (h2.2.2.trans_eq (add_comm _ _))
                · have h3 := hM.2 i₁ i'' i''' j₁ j' j''' k₁ k' k''
                    hi'' hi''' hj' hj''' hk' hk'' fun q hqi hqj hqk hqp ↦
                    hidx_gt
                      (by rcases hqi with h | h | h
                          · rw [h]; exact hp1
                          · rw [h]; exact hr2.1
                          · rw [h]; exact hr3.1)
                      (by rcases hqj with h | h | h
                          · rw [h]; exact hp2
                          · rw [h]; exact hr1.2.1
                          · rw [h]; exact hr3.2.1)
                      (by rcases hqk with h | h | h
                          · rw [h]; exact hp3
                          · rw [h]; exact hr1.2.2
                          · rw [h]; exact hr2.2.2) hqp
                  let ε := min (y (i₁, j', k')) (min (y (i'', j₁, k'')) (y (i''', j''', k₁)))
                  have hε0 : 0 < ε := lt_min hq1_pos (lt_min hq2_pos hq3_pos)
                  have hε1 : ε ≤ y (i₁, j', k') := min_le_left _ _
                  have hε2 : ε ≤ y (i'', j₁, k'') := (min_le_right _ _).trans (min_le_left _ _)
                  have hε3 : ε ≤ y (i''', j''', k₁) := (min_le_right _ _).trans (min_le_right _ _)
                  have tryPair (s₁ s₂ : l × m × n)
                      (hs : (s₁ = (i'', j', k') ∧ s₂ = (i''', j''', k'')) ∨
                        (s₁ = (i'', j', k'') ∧ s₂ = (i''', j''', k')) ∨
                        (s₁ = (i'', j''', k') ∧ s₂ = (i''', j', k'')) ∨
                        (s₁ = (i'', j''', k'') ∧ s₂ = (i''', j', k')))
                      (hc_ineq : c p + c s₁ + c s₂ ≤
                        c (i₁, j', k') + c (i'', j₁, k'') + c (i''', j''', k₁)) : False := by
                    let y' : l × m × n → ℝ := fun s ↦
                      y s + (if s = p then ε else 0) + (if s = s₁ then ε else 0) +
                        (if s = s₂ then ε else 0) - (if s = (i₁, j', k') then ε else 0) -
                        (if s = (i'', j₁, k'') then ε else 0) -
                        (if s = (i''', j''', k₁) then ε else 0)
                    have hy'T : y' ∈ T :=
                      swap3_feasible hyT hs hi'' hi''' hj''' hε0.le hε1 hε2 hε3
                    have hy'c : obj y' ≤ obj y₀ := by
                      have hc := swap3_cost c y p s₁ s₂ (i₁, j', k') (i'', j₁, k'')
                        (i''', j''', k₁) ε
                      change obj y' = obj y + ε * (c p + c s₁ + c s₂ -
                        c (i₁, j', k') - c (i'', j₁, k'') - c (i''', j''', k₁)) at hc
                      nlinarith
                    have hy'p : y' p ≥ y p + ε := by
                      dsimp [y']
                      rw [ite_eq_left rfl, ite_eq_right hq1_ne.symm, ite_eq_right hq2_ne.symm,
                        ite_eq_right hq3_ne.symm]
                      split_ifs <;> linarith
                    have hmax : y' p ≤ y p := hy_max ⟨hy'T, hy'c⟩
                    linarith
                  rcases h3 with hc | hc | hc | hc
                  · exact tryPair (i'', j', k') (i''', j''', k'') (Or.inl ⟨rfl, rfl⟩) hc
                  · exact tryPair (i'', j', k'') (i''', j''', k')
                      (Or.inr (Or.inl ⟨rfl, rfl⟩)) hc
                  · exact tryPair (i'', j''', k') (i''', j', k'')
                      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hc
                  · exact tryPair (i'', j''', k'') (i''', j', k')
                      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hc
    let r₁' := Function.update r₁ i₁ (r₁ i₁ - d)
    let r₂' := Function.update r₂ j₁ (r₂ j₁ - d)
    let r₃' := Function.update r₃ k₁ (r₃ k₁ - d)
    let y_tail : l × m × n → ℝ := fun q ↦ if q = p then 0 else y q
    have hd0 : 0 ≤ d := le_min (hr₁ i₁) (le_min (hr₂ j₁) (hr₃ k₁))
    have hd1 : d ≤ r₁ i₁ := min_le_left _ _
    have hd2 : d ≤ r₂ j₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hd3 : d ≤ r₃ k₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hr1'0 : ∀ i, 0 ≤ r₁' i := fun i ↦ by
      dsimp [r₁']; by_cases hi : i = i₁
      · subst hi; rw [Function.update_self]; exact sub_nonneg.mpr hd1
      · rw [Function.update_of_ne hi]; exact hr₁ i
    have hr2'0 : ∀ j, 0 ≤ r₂' j := fun j ↦ by
      dsimp [r₂']; by_cases hj : j = j₁
      · subst hj; rw [Function.update_self]; exact sub_nonneg.mpr hd2
      · rw [Function.update_of_ne hj]; exact hr₂ j
    have hr3'0 : ∀ k, 0 ≤ r₃' k := fun k ↦ by
      dsimp [r₃']; by_cases hk : k = k₁
      · subst hk; rw [Function.update_self]; exact sub_nonneg.mpr hd3
      · rw [Function.update_of_ne hk]; exact hr₃ k
    have hsum12' : ∑ i, r₁' i = ∑ j, r₂' j := by
      dsimp [r₁', r₂']
      rw [Finset.sum_update_of_mem (Finset.mem_univ i₁),
        Finset.sum_update_of_mem (Finset.mem_univ j₁),
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase]
      have heq1 := Finset.sum_erase_add Finset.univ r₁ (Finset.mem_univ i₁)
      have heq2 := Finset.sum_erase_add Finset.univ r₂ (Finset.mem_univ j₁)
      linarith
    have hsum13' : ∑ i, r₁' i = ∑ k, r₃' k := by
      dsimp [r₁', r₃']
      rw [Finset.sum_update_of_mem (Finset.mem_univ i₁),
        Finset.sum_update_of_mem (Finset.mem_univ k₁),
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase]
      have heq1 := Finset.sum_erase_add Finset.univ r₁ (Finset.mem_univ i₁)
      have heq3 := Finset.sum_erase_add Finset.univ r₃ (Finset.mem_univ k₁)
      linarith
    have hpref' : ∀ q ∈ pref ++ [p], min (r₁' q.1) (min (r₂' q.2.1) (r₃' q.2.2)) = 0 := by
      intro q hq
      have hle1 : ∀ i, r₁' i ≤ r₁ i := fun i ↦ by
        dsimp [r₁']; by_cases hi : i = i₁
        · subst hi; rw [Function.update_self]; exact sub_le_self _ hd0
        · rw [Function.update_of_ne hi]
      have hle2 : ∀ j, r₂' j ≤ r₂ j := fun j ↦ by
        dsimp [r₂']; by_cases hj : j = j₁
        · subst hj; rw [Function.update_self]; exact sub_le_self _ hd0
        · rw [Function.update_of_ne hj]
      have hle3 : ∀ k, r₃' k ≤ r₃ k := fun k ↦ by
        dsimp [r₃']; by_cases hk : k = k₁
        · subst hk; rw [Function.update_self]; exact sub_le_self _ hd0
        · rw [Function.update_of_ne hk]
      have hnn := le_min (hr1'0 q.1) (le_min (hr2'0 q.2.1) (hr3'0 q.2.2))
      rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hqp | rfl
      · exact le_antisymm ((min_le_min (hle1 q.1) (min_le_min (hle2 q.2.1) (hle3 q.2.2))).trans_eq
          (hpref q hqp)) hnn
      · dsimp [p, r₁', r₂', r₃']
        simp only [Function.update_self]
        rcases le_total (r₁ i₁) (min (r₂ j₁) (r₃ k₁)) with h1 | h23
        · rw [show d = r₁ i₁ from min_eq_left h1, sub_self]
          exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min
            (sub_nonneg.mpr (min_eq_left h1 ▸ hd2)) (sub_nonneg.mpr (min_eq_left h1 ▸ hd3))))
        · rcases le_total (r₂ j₁) (r₃ k₁) with h2 | h3
          · have hdeq : d = r₂ j₁ := by dsimp [d]; rw [min_eq_right h23, min_eq_left h2]
            rw [hdeq, sub_self]
            exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) (le_min
              (sub_nonneg.mpr (hdeq ▸ hd1)) (le_min le_rfl (sub_nonneg.mpr (hdeq ▸ hd3))))
          · have hdeq : d = r₃ k₁ := by dsimp [d]; rw [min_eq_right h23, min_eq_right h3]
            rw [hdeq, sub_self]
            exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) (le_min
              (sub_nonneg.mpr (hdeq ▸ hd1)) (le_min (sub_nonneg.mpr (hdeq ▸ hd2)) le_rfl))
    have hy_tail_sub : ∀ s, y_tail s = y s - if s = p then d else 0 := fun s ↦ by
      dsimp [y_tail]
      by_cases hs : s = p
      · subst hs; simp [hyp_eq_d]
      · simp [hs]
    have hy_tail_mem : y_tail ∈ threeWayTransportationPolytope r₁' r₂' r₃' := by
      refine ⟨fun q ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
      · by_cases hqp : q = p <;> simp [y_tail, hqp, hyT.1 q]
      · simp only [hy_tail_sub, Finset.sum_sub_distrib, sum_ite_eq_fst, hyT.2.1 i, p, r₁',
          Function.update_apply]
        by_cases hi : i = i₁ <;> simp [hi, Ne.symm]
      · simp only [hy_tail_sub, Finset.sum_sub_distrib, sum_ite_eq_snd₁, hyT.2.2.1 j, p, r₂',
          Function.update_apply]
        by_cases hj : j = j₁ <;> simp [hj, Ne.symm]
      · simp only [hy_tail_sub, Finset.sum_sub_distrib, sum_ite_eq_snd₂, hyT.2.2.2 k, p, r₃',
          Function.update_apply]
        by_cases hk : k = k₁ <;> simp [hk, Ne.symm]
    have hp_not : p ∉ tail' :=
      (List.nodup_cons.1 (List.nodup_append.1 (hseq ▸ hnodup)).2.1).1
    have ih_min := ih (pref ++ [p]) (by simpa [List.append_assoc] using hseq) hnodup
      r₁' r₂' r₃' hr1'0 hr2'0 hr3'0 hsum12' hsum13' hpref' hy_tail_mem
    have hsplit_x :
        ∑ q, c q * northWestUp (p :: tail') r₁ r₂ r₃ q =
          c p * d + ∑ q, c q * northWestUp tail' r₁' r₂' r₃' q := by
      have hx_p0 : northWestUp tail' r₁' r₂' r₃' p = 0 :=
        northWestUp_eq_zero_of_notMem tail' r₁' r₂' r₃' hp_not
      have hx_eq : ∀ q, northWestUp (p :: tail') r₁ r₂ r₃ q =
          (if q = p then d else 0) + northWestUp tail' r₁' r₂' r₃' q := fun q ↦ by
        rw [northWestUp_cons_of_notMem hp_not]
        by_cases hq : q = p <;> simp [hq, hx_p0, p, r₁', r₂', r₃', d]
      calc ∑ q, c q * northWestUp (p :: tail') r₁ r₂ r₃ q
          = ∑ q, (c q * (if q = p then d else 0) + c q * northWestUp tail' r₁' r₂' r₃' q) :=
            Finset.sum_congr rfl fun q _ ↦ by rw [hx_eq q, mul_add]
        _ = (∑ q, c q * (if q = p then d else 0)) +
              ∑ q, c q * northWestUp tail' r₁' r₂' r₃' q := Finset.sum_add_distrib
        _ = c p * d + ∑ q, c q * northWestUp tail' r₁' r₂' r₃' q := by rw [sum_mul_ite_eq]
    have hsplit_y : obj y = c p * d + ∑ q, c q * y_tail q := by
      have hy_eq : ∀ q, y q = (if q = p then d else 0) + y_tail q := fun q ↦ by
        rw [hy_tail_sub q]; by_cases hq : q = p <;> simp [hq]
      calc obj y = ∑ q, (c q * (if q = p then d else 0) + c q * y_tail q) :=
            Finset.sum_congr rfl fun q _ ↦ by rw [hy_eq q, mul_add]
        _ = (∑ q, c q * (if q = p then d else 0)) + ∑ q, c q * y_tail q := Finset.sum_add_distrib
        _ = c p * d + ∑ q, c q * y_tail q := by rw [sum_mul_ite_eq]
    have hle_tail : ∑ q, c q * northWestUp tail' r₁' r₂' r₃' q ≤ ∑ q, c q * y_tail q := ih_min
    dsimp [obj] at hy_cost hsplit_y
    change ∑ q, c q * northWestUp (p :: tail') r₁ r₂ r₃ q ≤ ∑ q, c q * y₀ q
    calc ∑ q, c q * northWestUp (p :: tail') r₁ r₂ r₃ q
        = c p * d + ∑ q, c q * northWestUp tail' r₁' r₂' r₃' q := hsplit_x
      _ ≤ c p * d + ∑ q, c q * y_tail q := add_le_add_right hle_tail (c p * d)
      _ = ∑ q, c q * y q := hsplit_y.symm
      _ ≤ ∑ q, c q * y₀ q := hy_cost

/-- **Rudolf's 3D Monge optimality theorem (sufficiency).** If `seq : List (l × m × n)` is a
complete duplicate-free enumeration satisfying `IsThreeDimMongeSequence seq c`, then for all
nonnegative marginals `a₁, a₂, a₃` of equal total sum, `northWestUp seq a₁ a₂ a₃` minimizes
`∑ p, c p * x p` over `threeWayTransportationPolytope a₁ a₂ a₃`. -/
theorem northWestUp_isMinOn_of_isThreeDimMongeSequence
    (seq : List (l × m × n)) (hnodup : seq.Nodup) (hmem : ∀ p, p ∈ seq)
    (c : l × m × n → ℝ) (hM : IsThreeDimMongeSequence seq c)
    {a₁ : l → ℝ} {a₂ : m → ℝ} {a₃ : n → ℝ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (hsum12 : ∑ i, a₁ i = ∑ j, a₂ j) (hsum13 : ∑ i, a₁ i = ∑ k, a₃ k) :
    IsMinOn (fun x : l × m × n → ℝ ↦ ∑ p, c p * x p)
      (threeWayTransportationPolytope a₁ a₂ a₃) (northWestUp seq a₁ a₂ a₃) :=
  northWestUp_isMinOn_aux seq hmem c hM seq [] rfl hnodup a₁ a₂ a₃ ha₁ ha₂ ha₃
    hsum12 hsum13 (fun _ h ↦ by simp at h)

private lemma single_mem_threeWay (t : l × m × n) :
    (Pi.single t (1 : ℝ)) ∈ threeWayTransportationPolytope
      (Pi.single t.1 (1 : ℝ)) (Pi.single t.2.1 (1 : ℝ)) (Pi.single t.2.2 (1 : ℝ)) := by
  refine ⟨fun s ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num,
    fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · simp only [Pi.single_apply]; rw [sum_ite_eq_fst]; congr 1; exact propext eq_comm
  · simp only [Pi.single_apply]; rw [sum_ite_eq_snd₁]; congr 1; exact propext eq_comm
  · simp only [Pi.single_apply]; rw [sum_ite_eq_snd₂]; congr 1; exact propext eq_comm

private lemma eq_single_of_mem_threeWay_single {i : l} {j : m} {k : n}
    {x : l × m × n → ℝ}
    (hx : x ∈ threeWayTransportationPolytope
      (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ))) :
    x = Pi.single (i, j, k) (1 : ℝ) := by
  ext p
  by_cases hp : p = (i, j, k)
  · subst hp; rw [Pi.single_eq_same]
    have hzero : ∀ j' k', (j', k') ≠ (j, k) → x (i, j', k') = 0 := fun j' k' hjk ↦ by
      rcases ne_or_eq j j' with hj' | rfl
      · exact le_antisymm ((entry_le_marginal₂ hx (i, j', k')).trans_eq
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hj'.symm (1 : ℝ))) (hx.1 _)
      · have hk' : k ≠ k' := fun heq ↦ hjk (Prod.ext rfl heq.symm)
        exact le_antisymm ((entry_le_marginal₃ hx (i, j, k')).trans_eq
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hk'.symm (1 : ℝ))) (hx.1 _)
    have hsum : ∑ j' : m, ∑ k' : n, x (i, j', k') = 1 := by simpa using hx.2.1 i
    have hprod : ∑ j' : m, ∑ k' : n, x (i, j', k') = ∑ jk : m × n, x (i, jk.1, jk.2) :=
      (Fintype.sum_prod_type (fun jk : m × n ↦ x (i, jk.1, jk.2))).symm
    rw [← hsum, hprod]
    symm
    exact Finset.sum_eq_single (j, k) (fun ⟨j', k'⟩ _ hjk ↦ hzero j' k' hjk)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
  · rw [Pi.single_eq_of_ne hp]
    have h0 : x p ≤ 0 := by
      by_cases hp1 : p.1 = i
      · by_cases hp2 : p.2.1 = j
        · exact (entry_le_marginal₃ hx p).trans_eq
            (Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
              (fun hk ↦ hp (Prod.ext hp1 (Prod.ext hp2 hk))) (1 : ℝ))
        · exact (entry_le_marginal₂ hx p).trans_eq
            (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hp2 (1 : ℝ))
      · exact (entry_le_marginal₁ hx p).trans_eq
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hp1 (1 : ℝ))
    exact le_antisymm h0 (hx.1 p)

private lemma split_at_idxOf {α : Type*} (seq : List α) {p : α} (hp : p ∈ seq) :
    ∃ pref tail : List α, seq = pref ++ p :: tail ∧ p ∉ pref := by
  classical
  induction seq with
  | nil => simp at hp
  | cons a s ih =>
    by_cases hpa : a = p
    · subst hpa; exact ⟨[], s, rfl, by simp⟩
    · have hp_s : p ∈ s := (List.mem_cons.1 hp).resolve_left (Ne.symm hpa)
      obtain ⟨pref, tail, rfl, hnot⟩ := ih hp_s
      refine ⟨a :: pref, tail, rfl, fun hmem ↦ ?_⟩
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · exact hpa rfl
      · exact hnot hmem'

private lemma idxOf_append_self_of_notMem {α : Type*} [DecidableEq α] (pref tail : List α) (p : α)
    (hp_not : p ∉ pref) : (pref ++ p :: tail).idxOf p = pref.length := by
  induction pref with
  | nil => simp
  | cons a pref ih =>
    simp only [List.mem_cons, not_or] at hp_not
    rw [List.cons_append, List.idxOf_cons_ne _ (Ne.symm hp_not.1)]
    exact congrArg Nat.succ (ih hp_not.2)

private lemma idxOf_append_eq_idxOf_of_mem {α : Type*} [DecidableEq α] (pref tail : List α) {q : α}
    (hqp : q ∈ pref) : (pref ++ tail).idxOf q = pref.idxOf q := by
  induction pref with
  | nil => simp at hqp
  | cons a pref ih =>
    by_cases haq : a = q
    · simp [haq]
    · have hqp' : q ∈ pref := (List.mem_cons.1 hqp).resolve_left (Ne.symm haq)
      simp only [List.cons_append, List.idxOf_cons_ne _ haq]
      exact congrArg Nat.succ (ih hqp')

private lemma idxOf_split_lt_imp {α : Type*} [DecidableEq α] {seq pref tail : List α} {p q : α}
    (hseq : seq = pref ++ p :: tail) (hp_not : p ∉ pref)
    (hlt : seq.idxOf p < seq.idxOf q) : q ∉ pref := by
  intro hqp
  subst hseq
  have h1 := idxOf_append_self_of_notMem pref tail p hp_not
  have h2 := idxOf_append_eq_idxOf_of_mem pref (p :: tail) hqp
  have h3 : pref.idxOf q < pref.length := List.idxOf_lt_length_iff.mpr hqp
  omega

private lemma single_add_single_mem_threeWay (p₁ p₂ : l × m × n) :
    (fun s ↦ Pi.single (M := fun _ ↦ ℝ) p₁ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) p₂ (1 : ℝ) s) ∈
      threeWayTransportationPolytope
        (fun i ↦ Pi.single (M := fun _ ↦ ℝ) p₁.1 (1 : ℝ) i +
          Pi.single (M := fun _ ↦ ℝ) p₂.1 (1 : ℝ) i)
        (fun j ↦ Pi.single (M := fun _ ↦ ℝ) p₁.2.1 (1 : ℝ) j +
          Pi.single (M := fun _ ↦ ℝ) p₂.2.1 (1 : ℝ) j)
        (fun k ↦ Pi.single (M := fun _ ↦ ℝ) p₁.2.2 (1 : ℝ) k +
          Pi.single (M := fun _ ↦ ℝ) p₂.2.2 (1 : ℝ) k) := by
  have h1 := single_mem_threeWay p₁
  have h2 := single_mem_threeWay p₂
  refine ⟨fun s ↦ add_nonneg (h1.1 s) (h2.1 s), fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · simp only [Finset.sum_add_distrib, h1.2.1 i, h2.2.1 i]
  · simp only [Finset.sum_add_distrib, h1.2.2.1 j, h2.2.2.1 j]
  · simp only [Finset.sum_add_distrib, h1.2.2.2 k, h2.2.2.2 k]

private lemma single_add_three_mem_threeWay (p₁ p₂ p₃ : l × m × n) :
    (fun s ↦ Pi.single (M := fun _ ↦ ℝ) p₁ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) p₂ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) p₃ (1 : ℝ) s) ∈
      threeWayTransportationPolytope
        (fun i ↦ Pi.single (M := fun _ ↦ ℝ) p₁.1 (1 : ℝ) i +
          Pi.single (M := fun _ ↦ ℝ) p₂.1 (1 : ℝ) i +
          Pi.single (M := fun _ ↦ ℝ) p₃.1 (1 : ℝ) i)
        (fun j ↦ Pi.single (M := fun _ ↦ ℝ) p₁.2.1 (1 : ℝ) j +
          Pi.single (M := fun _ ↦ ℝ) p₂.2.1 (1 : ℝ) j +
          Pi.single (M := fun _ ↦ ℝ) p₃.2.1 (1 : ℝ) j)
        (fun k ↦ Pi.single (M := fun _ ↦ ℝ) p₁.2.2 (1 : ℝ) k +
          Pi.single (M := fun _ ↦ ℝ) p₂.2.2 (1 : ℝ) k +
          Pi.single (M := fun _ ↦ ℝ) p₃.2.2 (1 : ℝ) k) := by
  have h12 := single_add_single_mem_threeWay p₁ p₂
  have h3 := single_mem_threeWay p₃
  refine ⟨fun s ↦ add_nonneg (h12.1 s) (h3.1 s), fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hi12 := h12.2.1 i
    simp only [Finset.sum_add_distrib] at hi12 ⊢
    rw [hi12, h3.2.1 i]
  · have hj12 := h12.2.2.1 j
    simp only [Finset.sum_add_distrib] at hj12 ⊢
    rw [hj12, h3.2.2.1 j]
  · have hk12 := h12.2.2.2 k
    simp only [Finset.sum_add_distrib] at hk12 ⊢
    rw [hk12, h3.2.2.2 k]

private lemma sum_cost_single (c : l × m × n → ℝ) (t : l × m × n) :
    ∑ s, c s * Pi.single (M := fun _ ↦ ℝ) t (1 : ℝ) s = c t := by
  simp [Pi.single_apply]

private lemma sum_cost_single_add_single (c : l × m × n → ℝ) (p₁ p₂ : l × m × n) :
    ∑ s, c s * (Pi.single (M := fun _ ↦ ℝ) p₁ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) p₂ (1 : ℝ) s) = c p₁ + c p₂ := by
  simp only [mul_add, Finset.sum_add_distrib, sum_cost_single]

private lemma sum_cost_single_add_three (c : l × m × n → ℝ) (p₁ p₂ p₃ : l × m × n) :
    ∑ s, c s * (Pi.single (M := fun _ ↦ ℝ) p₁ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) p₂ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) p₃ (1 : ℝ) s) = c p₁ + c p₂ + c p₃ := by
  simp only [mul_add, Finset.sum_add_distrib, sum_cost_single]

private lemma decompose_two_unit_threeWay {i₂ i₃ : l} {j₂ j₃ : m} {k₂ k₃ : n}
    {x : l × m × n → ℝ} (hx_int : x ∈ intPoints (l × m × n))
    (hx : x ∈ threeWayTransportationPolytope
      (fun i ↦ Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i +
        Pi.single (M := fun _ ↦ ℝ) i₃ (1 : ℝ) i)
      (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j +
        Pi.single (M := fun _ ↦ ℝ) j₃ (1 : ℝ) j)
      (fun k ↦ Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k +
        Pi.single (M := fun _ ↦ ℝ) k₃ (1 : ℝ) k)) :
    ∃ r₁ r₂ : l × m × n,
      ((r₁ = (i₂, j₂, k₂) ∧ r₂ = (i₃, j₃, k₃)) ∨
        (r₁ = (i₂, j₂, k₃) ∧ r₂ = (i₃, j₃, k₂)) ∨
        (r₁ = (i₂, j₃, k₂) ∧ r₂ = (i₃, j₂, k₃)) ∨
        (r₁ = (i₂, j₃, k₃) ∧ r₂ = (i₃, j₂, k₂))) ∧
      x = fun s ↦ Pi.single (M := fun _ ↦ ℝ) r₁ (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) r₂ (1 : ℝ) s := by
  rw [intPoints_def] at hx_int
  obtain ⟨z, hz⟩ := hx_int
  have hxz : ∀ q, x q = (z q : ℝ) := fun q ↦ congrFun hz.symm q
  have hex_i2 : ∃ j k, 0 < z (i₂, j, k) := by
    by_contra hall; push Not at hall
    have hle : ∑ j : m, ∑ k : n, x (i₂, j, k) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun k _ ↦ by
        rw [hxz]; exact_mod_cast hall j k
    have h1 := hx.2.1 i₂
    have hpos : 0 < Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i₂ +
        Pi.single (M := fun _ ↦ ℝ) i₃ (1 : ℝ) i₂ := by
      rw [Pi.single_eq_same, Pi.single_apply]; split_ifs <;> norm_num
    linarith
  obtain ⟨j_a, k_a, hza⟩ := hex_i2
  have hj_a : j_a = j₂ ∨ j_a = j₃ := by
    by_contra hnot; push Not at hnot
    have hle := entry_le_marginal₂ hx (i₂, j_a, k_a)
    rw [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, add_zero, hxz] at hle
    have : (1 : ℝ) ≤ z (i₂, j_a, k_a) := by exact_mod_cast hza
    linarith
  have hk_a : k_a = k₂ ∨ k_a = k₃ := by
    by_contra hnot; push Not at hnot
    have hle := entry_le_marginal₃ hx (i₂, j_a, k_a)
    rw [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2, add_zero, hxz] at hle
    have : (1 : ℝ) ≤ z (i₂, j_a, k_a) := by exact_mod_cast hza
    linarith
  let x' : l × m × n → ℝ := fun q ↦ x q - Pi.single (M := fun _ ↦ ℝ) (i₂, j_a, k_a) (1 : ℝ) q
  have hs := single_mem_threeWay (i₂, j_a, k_a)
  have hx' : x' ∈ threeWayTransportationPolytope
      (Pi.single i₃ (1 : ℝ))
      (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j +
        Pi.single (M := fun _ ↦ ℝ) j₃ (1 : ℝ) j -
        Pi.single (M := fun _ ↦ ℝ) j_a (1 : ℝ) j)
      (fun k ↦ Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k +
        Pi.single (M := fun _ ↦ ℝ) k₃ (1 : ℝ) k -
        Pi.single (M := fun _ ↦ ℝ) k_a (1 : ℝ) k) := by
    refine ⟨fun q ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
    · dsimp [x']
      by_cases hq : q = (i₂, j_a, k_a)
      · subst hq; rw [Pi.single_eq_same, hxz]; exact sub_nonneg.mpr
          (by exact_mod_cast show (1 : ℤ) ≤ z (i₂, j_a, k_a) by omega)
      · rw [Pi.single_eq_of_ne hq, sub_zero]; exact hx.1 q
    · simp only [x', Finset.sum_sub_distrib, hx.2.1 i, hs.2.1 i]; ring
    · simp only [x', Finset.sum_sub_distrib, hx.2.2.1 j, hs.2.2.1 j]
    · simp only [x', Finset.sum_sub_distrib, hx.2.2.2 k, hs.2.2.2 k]
  obtain ⟨j_b, hj_ab⟩ : ∃ j_b, (j_a = j₂ ∧ j_b = j₃ ∨ j_a = j₃ ∧ j_b = j₂) ∧
      (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j +
        Pi.single (M := fun _ ↦ ℝ) j₃ (1 : ℝ) j -
        Pi.single (M := fun _ ↦ ℝ) j_a (1 : ℝ) j) = Pi.single j_b (1 : ℝ) := by
    rcases hj_a with hj_eq | hj_eq
    · refine ⟨j₃, Or.inl ⟨hj_eq, rfl⟩, funext fun j ↦ ?_⟩; rw [hj_eq]; ring
    · refine ⟨j₂, Or.inr ⟨hj_eq, rfl⟩, funext fun j ↦ ?_⟩; rw [hj_eq]; ring
  obtain ⟨k_b, hk_ab⟩ : ∃ k_b, (k_a = k₂ ∧ k_b = k₃ ∨ k_a = k₃ ∧ k_b = k₂) ∧
      (fun k ↦ Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k +
        Pi.single (M := fun _ ↦ ℝ) k₃ (1 : ℝ) k -
        Pi.single (M := fun _ ↦ ℝ) k_a (1 : ℝ) k) = Pi.single k_b (1 : ℝ) := by
    rcases hk_a with hk_eq | hk_eq
    · refine ⟨k₃, Or.inl ⟨hk_eq, rfl⟩, funext fun k ↦ ?_⟩; rw [hk_eq]; ring
    · refine ⟨k₂, Or.inr ⟨hk_eq, rfl⟩, funext fun k ↦ ?_⟩; rw [hk_eq]; ring
  rw [hj_ab.2, hk_ab.2] at hx'
  have hx'_eq := eq_single_of_mem_threeWay_single hx'
  have hx_eq : x = fun s ↦ Pi.single (M := fun _ ↦ ℝ) (i₂, j_a, k_a) (1 : ℝ) s +
      Pi.single (M := fun _ ↦ ℝ) (i₃, j_b, k_b) (1 : ℝ) s := funext fun s ↦ by
    have h := congrFun hx'_eq s; dsimp [x'] at h; linarith
  rcases hj_ab.1 with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
    rcases hk_ab.1 with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · refine ⟨(i₂, j₂, k₂), (i₃, j₃, k₃), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rwa [← hj1, ← hj2, ← hk1, ← hk2]
  · refine ⟨(i₂, j₂, k₃), (i₃, j₃, k₂), Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rwa [← hj1, ← hj2, ← hk1, ← hk2]
  · refine ⟨(i₂, j₃, k₂), (i₃, j₂, k₃), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    rwa [← hj1, ← hj2, ← hk1, ← hk2]
  · refine ⟨(i₂, j₃, k₃), (i₃, j₂, k₂), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
    rwa [← hj1, ← hj2, ← hk1, ← hk2]

omit [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n] in
private lemma min_cast_eq_zero_of_zero {a₁ : l → ℤ} {a₂ : m → ℤ} {a₃ : n → ℤ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (q : l × m × n) (h0 : a₁ q.1 = 0 ∨ a₂ q.2.1 = 0 ∨ a₃ q.2.2 = 0) :
    min (a₁ q.1 : ℝ) (min (a₂ q.2.1 : ℝ) (a₃ q.2.2 : ℝ)) = 0 := by
  have h1 : (0 : ℝ) ≤ a₁ q.1 := Int.cast_nonneg (ha₁ q.1)
  have h2 : (0 : ℝ) ≤ a₂ q.2.1 := Int.cast_nonneg (ha₂ q.2.1)
  have h3 : (0 : ℝ) ≤ a₃ q.2.2 := Int.cast_nonneg (ha₃ q.2.2)
  rcases h0 with h | h | h
  · have h' : (a₁ q.1 : ℝ) = 0 := by exact_mod_cast h
    rw [h', min_eq_left (le_min h2 h3)]
  · have h' : (a₂ q.2.1 : ℝ) = 0 := by exact_mod_cast h
    rw [h', min_eq_left h3, min_eq_right h1]
  · have h' : (a₃ q.2.2 : ℝ) = 0 := by exact_mod_cast h
    rw [h', min_eq_right h2, min_eq_right h1]

omit [Fintype l] [Fintype m] [Fintype n] in
private lemma min_update_cast_eq_zero_of_notMem {seq pref tail : List (l × m × n)} {p : l × m × n}
    (hseq : seq = pref ++ p :: tail) (hmem : ∀ q, q ∈ seq)
    {a₁ : l → ℤ} {a₂ : m → ℤ} {a₃ : n → ℤ}
    (ha₁ : ∀ i, 0 ≤ a₁ i) (ha₂ : ∀ j, 0 ≤ a₂ j) (ha₃ : ∀ k, 0 ≤ a₃ k)
    (hmin_pref : ∀ q ∈ pref, min (a₁ q.1 : ℝ) (min (a₂ q.2.1 : ℝ) (a₃ q.2.2 : ℝ)) = 0)
    (hp_step : min (Function.update (fun i ↦ (a₁ i : ℝ)) p.1 ((a₁ p.1 : ℝ) - 1) p.1)
      (min (Function.update (fun j ↦ (a₂ j : ℝ)) p.2.1 ((a₂ p.2.1 : ℝ) - 1) p.2.1)
        (Function.update (fun k ↦ (a₃ k : ℝ)) p.2.2 ((a₃ p.2.2 : ℝ) - 1) p.2.2)) = 0)
    (ha1p : 1 ≤ a₁ p.1) (ha2p : 1 ≤ a₂ p.2.1) (ha3p : 1 ≤ a₃ p.2.2)
    (q : l × m × n) (hqt : q ∉ tail) :
    min (Function.update (fun i ↦ (a₁ i : ℝ)) p.1 ((a₁ p.1 : ℝ) - 1) q.1)
      (min (Function.update (fun j ↦ (a₂ j : ℝ)) p.2.1 ((a₂ p.2.1 : ℝ) - 1) q.2.1)
        (Function.update (fun k ↦ (a₃ k : ℝ)) p.2.2 ((a₃ p.2.2 : ℝ) - 1) q.2.2)) = 0 := by
  have hmem_q : q ∈ pref ++ p :: tail := hseq ▸ hmem q
  rw [List.mem_append, List.mem_cons] at hmem_q
  rcases hmem_q with hqp | rfl | hqt'
  · have hle1 : Function.update (fun i ↦ (a₁ i : ℝ)) p.1 ((a₁ p.1 : ℝ) - 1) q.1 ≤ a₁ q.1 := by
      by_cases h : q.1 = p.1
      · rw [h, Function.update_self]; linarith
      · rw [Function.update_of_ne h]
    have hle2 : Function.update (fun j ↦ (a₂ j : ℝ)) p.2.1 ((a₂ p.2.1 : ℝ) - 1) q.2.1 ≤
        a₂ q.2.1 := by
      by_cases h : q.2.1 = p.2.1
      · rw [h, Function.update_self]; linarith
      · rw [Function.update_of_ne h]
    have hle3 : Function.update (fun k ↦ (a₃ k : ℝ)) p.2.2 ((a₃ p.2.2 : ℝ) - 1) q.2.2 ≤
        a₃ q.2.2 := by
      by_cases h : q.2.2 = p.2.2
      · rw [h, Function.update_self]; linarith
      · rw [Function.update_of_ne h]
    have hnn1 : 0 ≤ Function.update (fun i ↦ (a₁ i : ℝ)) p.1 ((a₁ p.1 : ℝ) - 1) q.1 := by
      by_cases h : q.1 = p.1
      · rw [h, Function.update_self]
        have : (1 : ℝ) ≤ a₁ p.1 := by exact_mod_cast ha1p
        linarith
      · rw [Function.update_of_ne h]; exact Int.cast_nonneg (ha₁ q.1)
    have hnn2 : 0 ≤ Function.update (fun j ↦ (a₂ j : ℝ)) p.2.1 ((a₂ p.2.1 : ℝ) - 1) q.2.1 := by
      by_cases h : q.2.1 = p.2.1
      · rw [h, Function.update_self]
        have : (1 : ℝ) ≤ a₂ p.2.1 := by exact_mod_cast ha2p
        linarith
      · rw [Function.update_of_ne h]; exact Int.cast_nonneg (ha₂ q.2.1)
    have hnn3 : 0 ≤ Function.update (fun k ↦ (a₃ k : ℝ)) p.2.2 ((a₃ p.2.2 : ℝ) - 1) q.2.2 := by
      by_cases h : q.2.2 = p.2.2
      · rw [h, Function.update_self]
        have : (1 : ℝ) ≤ a₃ p.2.2 := by exact_mod_cast ha3p
        linarith
      · rw [Function.update_of_ne h]; exact Int.cast_nonneg (ha₃ q.2.2)
    exact le_antisymm ((min_le_min hle1 (min_le_min hle2 hle3)).trans_eq (hmin_pref q hqp))
      (le_min hnn1 (le_min hnn2 hnn3))
  · exact hp_step
  · exact absurd hqt' hqt

/-- **Rudolf's 3D Monge optimality theorem (necessity).** If `seq : List (l × m × n)` is a
complete duplicate-free enumeration such that `northWestUp seq a₁ a₂ a₃` minimizes
`∑ p, c p * x p` on `threeWayTransportationPolytope a₁ a₂ a₃` for all nonnegative equal-sum
integer marginals `a₁, a₂, a₃`, then `IsThreeDimMongeSequence seq c`. -/
theorem isThreeDimMongeSequence_of_forall_northWestUp_isMinOn
    (seq : List (l × m × n)) (hnodup : seq.Nodup) (hmem : ∀ p, p ∈ seq)
    (c : l × m × n → ℝ)
    (hopt : ∀ (a₁ : l → ℤ) (a₂ : m → ℤ) (a₃ : n → ℤ),
      (∀ i, 0 ≤ a₁ i) → (∀ j, 0 ≤ a₂ j) → (∀ k, 0 ≤ a₃ k) →
      (∑ i, a₁ i = ∑ j, a₂ j) → (∑ i, a₁ i = ∑ k, a₃ k) →
      IsMinOn (fun x : l × m × n → ℝ ↦ ∑ p, c p * x p)
        (threeWayTransportationPolytope
          (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ)))
        (northWestUp seq (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ)))) :
    IsThreeDimMongeSequence seq c := by
  constructor
  · intro i₁ i₂ j₁ j₂ k₁ k₂ hprec
    by_cases heq : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂
    · rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨le_rfl, le_rfl, le_rfl⟩
    obtain ⟨pref, tail, hseq, hp_not⟩ := split_at_idxOf seq (hmem (i₁, j₁, k₁))
    have htail : tail.Nodup := (List.nodup_cons.1 (List.nodup_append.1 (hseq ▸ hnodup)).2.1).2
    let a₁ : l → ℤ := fun i ↦ Pi.single (M := fun _ ↦ ℤ) i₁ (1 : ℤ) i +
      Pi.single (M := fun _ ↦ ℤ) i₂ (1 : ℤ) i
    let a₂ : m → ℤ := fun j ↦ Pi.single (M := fun _ ↦ ℤ) j₁ (1 : ℤ) j +
      Pi.single (M := fun _ ↦ ℤ) j₂ (1 : ℤ) j
    let a₃ : n → ℤ := fun k ↦ Pi.single (M := fun _ ↦ ℤ) k₁ (1 : ℤ) k +
      Pi.single (M := fun _ ↦ ℤ) k₂ (1 : ℤ) k
    have ha₁ : ∀ i, 0 ≤ a₁ i := fun i ↦ by dsimp [a₁]; rw [Pi.single_apply, Pi.single_apply]; omega
    have ha₂ : ∀ j, 0 ≤ a₂ j := fun j ↦ by dsimp [a₂]; rw [Pi.single_apply, Pi.single_apply]; omega
    have ha₃ : ∀ k, 0 ≤ a₃ k := fun k ↦ by dsimp [a₃]; rw [Pi.single_apply, Pi.single_apply]; omega
    have hsum12 : ∑ i, a₁ i = ∑ j, a₂ j := by simp [a₁, a₂, Finset.sum_add_distrib]
    have hsum13 : ∑ i, a₁ i = ∑ k, a₃ k := by simp [a₁, a₃, Finset.sum_add_distrib]
    have hmin_pref : ∀ q ∈ pref, min (a₁ q.1 : ℝ) (min (a₂ q.2.1 : ℝ) (a₃ q.2.2 : ℝ)) = 0 := by
      intro q hqp
      apply min_cast_eq_zero_of_zero ha₁ ha₂ ha₃
      by_contra hnot; push Not at hnot
      have h1 : q.1 = i₁ ∨ q.1 = i₂ := by
        dsimp [a₁] at hnot; simp only [Pi.single_apply] at hnot; by_contra h; push Not at h
        exact hnot.1 (by simp [h.1, h.2])
      have h2 : q.2.1 = j₁ ∨ q.2.1 = j₂ := by
        dsimp [a₂] at hnot; simp only [Pi.single_apply] at hnot; by_contra h; push Not at h
        exact hnot.2.1 (by simp [h.1, h.2])
      have h3 : q.2.2 = k₁ ∨ q.2.2 = k₂ := by
        dsimp [a₃] at hnot; simp only [Pi.single_apply] at hnot; by_contra h; push Not at h
        exact hnot.2.2 (by simp [h.1, h.2])
      exact idxOf_split_lt_imp hseq hp_not
        (hprec q h1 h2 h3 fun hq ↦ hp_not (hq ▸ hqp)) hqp
    let a₁R : l → ℝ := fun i ↦ (a₁ i : ℝ)
    let a₂R : m → ℝ := fun j ↦ (a₂ j : ℝ)
    let a₃R : n → ℝ := fun k ↦ (a₃ k : ℝ)
    have ha11 : a₁R i₁ = 1 ∨ a₁R i₁ = 2 := by
      dsimp [a₁R, a₁]; simp only [Int.cast_add, Pi.single_apply]; split_ifs <;> norm_num
    have ha21 : a₂R j₁ = 1 ∨ a₂R j₁ = 2 := by
      dsimp [a₂R, a₂]; simp only [Int.cast_add, Pi.single_apply]; split_ifs <;> norm_num
    have ha31 : a₃R k₁ = 1 ∨ a₃R k₁ = 2 := by
      dsimp [a₃R, a₃]; simp only [Int.cast_add, Pi.single_apply]; split_ifs <;> norm_num
    have hmin_eq_1 : min (a₁R i₁) (min (a₂R j₁) (a₃R k₁)) = 1 := by
      have hnot2 : ¬ (a₁R i₁ = 2 ∧ a₂R j₁ = 2 ∧ a₃R k₁ = 2) := by
        rintro ⟨h1, h2, h3⟩
        dsimp [a₁R, a₁, a₂R, a₂, a₃R, a₃] at h1 h2 h3
        simp only [Int.cast_add, Pi.single_apply] at h1 h2 h3
        apply heq; refine ⟨?_, ?_, ?_⟩ <;> by_contra hne <;> simp [hne] at h1 h2 h3
      rcases ha11 with h1 | h1 <;> rcases ha21 with h2 | h2 <;> rcases ha31 with h3 | h3
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · exact absurd ⟨h1, h2, h3⟩ hnot2
    have hupd1 : Function.update a₁R i₁ (a₁R i₁ - 1) = Pi.single i₂ (1 : ℝ) := by
      ext i; dsimp [a₁R, a₁]; rw [Function.update_apply]
      by_cases h1 : i = i₁
      · subst h1; simp [Pi.single_apply]
      · simp [h1, Pi.single_apply]
    have hupd2 : Function.update a₂R j₁ (a₂R j₁ - 1) = Pi.single j₂ (1 : ℝ) := by
      ext j; dsimp [a₂R, a₂]; rw [Function.update_apply]
      by_cases h1 : j = j₁
      · subst h1; simp [Pi.single_apply]
      · simp [h1, Pi.single_apply]
    have hupd3 : Function.update a₃R k₁ (a₃R k₁ - 1) = Pi.single k₂ (1 : ℝ) := by
      ext k; dsimp [a₃R, a₃]; rw [Function.update_apply]
      by_cases h1 : k = k₁
      · subst h1; simp [Pi.single_apply]
      · simp [h1, Pi.single_apply]
    have hp_step : min (Function.update a₁R i₁ (a₁R i₁ - 1) i₁)
        (min (Function.update a₂R j₁ (a₂R j₁ - 1) j₁)
          (Function.update a₃R k₁ (a₃R k₁ - 1) k₁)) = 0 := by
      rw [hupd1, hupd2, hupd3]
      have ha11_0 : Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i₁ = 0 ∨
          Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j₁ = 0 ∨
          Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k₁ = 0 := by
        by_contra h; push Not at h
        apply heq; refine ⟨?_, ?_, ?_⟩ <;> by_contra hne
        · exact h.1 (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne (1 : ℝ))
        · exact h.2.1 (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne (1 : ℝ))
        · exact h.2.2 (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne (1 : ℝ))
      have h10 : 0 ≤ Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i₁ := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have h20 : 0 ≤ Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j₁ := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have h30 : 0 ≤ Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k₁ := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      rcases ha11_0 with h | h | h
      · rw [h, min_eq_left (le_min h20 h30)]
      · rw [h, min_eq_left h30, min_eq_right h10]
      · rw [h, min_eq_right h20, min_eq_right h10]
    have hmiss_tail : ∀ q, q ∉ tail → min (Function.update a₁R i₁ (a₁R i₁ - 1) q.1)
        (min (Function.update a₂R j₁ (a₂R j₁ - 1) q.2.1)
          (Function.update a₃R k₁ (a₃R k₁ - 1) q.2.2)) = 0 :=
      min_update_cast_eq_zero_of_notMem hseq hmem ha₁ ha₂ ha₃ hmin_pref hp_step
        (by dsimp [a₁]; rw [Pi.single_eq_same, Pi.single_apply]; split_ifs <;> omega)
        (by dsimp [a₂]; rw [Pi.single_eq_same, Pi.single_apply]; split_ifs <;> omega)
        (by dsimp [a₃]; rw [Pi.single_eq_same, Pi.single_apply]; split_ifs <;> omega)
    have htail_mem : northWestUp tail (Pi.single i₂ (1 : ℝ)) (Pi.single j₂ (1 : ℝ))
          (Pi.single k₂ (1 : ℝ)) ∈
        threeWayTransportationPolytope (Pi.single i₂ (1 : ℝ)) (Pi.single j₂ (1 : ℝ))
          (Pi.single k₂ (1 : ℝ)) := by
      refine northWestUp_mem_threeWayTransportationPolytope_of_nodup tail htail
        (fun i ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num)
        (fun j ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num)
        (fun k ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num)
        (by simp) (by simp) fun q hq ↦ by simpa [hupd1, hupd2, hupd3] using hmiss_tail q hq
    have htail_eq := eq_single_of_mem_threeWay_single htail_mem
    have hskip : northWestUp seq a₁R a₂R a₃R =
        northWestUp ((i₁, j₁, k₁) :: tail) a₁R a₂R a₃R := by
      rw [hseq]; exact northWestUp_append_of_min_eq_zero _ _ _ _ _ hmin_pref
    have hne_p : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) := fun h ↦
      heq ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
    have hx_eq : northWestUp seq a₁R a₂R a₃R =
        fun s ↦ Pi.single (M := fun _ ↦ ℝ) (i₁, j₁, k₁) (1 : ℝ) s +
          Pi.single (M := fun _ ↦ ℝ) (i₂, j₂, k₂) (1 : ℝ) s := by
      ext q
      have hp_not_tail : (i₁, j₁, k₁) ∉ tail :=
        (List.nodup_cons.1 (List.nodup_append.1 (hseq ▸ hnodup)).2.1).1
      rw [hskip, northWestUp_cons_of_notMem hp_not_tail]
      dsimp only
      rw [hmin_eq_1, hupd1, hupd2, hupd3, htail_eq]
      by_cases hq : q = (i₁, j₁, k₁)
      · subst hq; rw [ite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_of_ne hne_p, add_zero]
      · rw [ite_eq_right hq, Pi.single_eq_of_ne hq, zero_add]
    have hopt_a := hopt a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum12 hsum13
    change IsMinOn (fun x ↦ ∑ s, c s * x s) (threeWayTransportationPolytope a₁R a₂R a₃R)
      (northWestUp seq a₁R a₂R a₃R) at hopt_a
    have hcost_x : ∑ s, c s * northWestUp seq a₁R a₂R a₃R s =
        c (i₁, j₁, k₁) + c (i₂, j₂, k₂) := by
      rw [hx_eq, sum_cost_single_add_single]
    have ha1_eq : (fun i ↦ Pi.single (M := fun _ ↦ ℝ) i₁ (1 : ℝ) i +
        Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i) = a₁R := funext fun i ↦ by
      dsimp [a₁R, a₁]; simp only [Int.cast_add, Pi.single_apply]; push_cast; rfl
    have ha2_eq : (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j₁ (1 : ℝ) j +
        Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j) = a₂R := funext fun j ↦ by
      dsimp [a₂R, a₂]; simp only [Int.cast_add, Pi.single_apply]; push_cast; rfl
    have ha3_eq : (fun k ↦ Pi.single (M := fun _ ↦ ℝ) k₁ (1 : ℝ) k +
        Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k) = a₃R := funext fun k ↦ by
      dsimp [a₃R, a₃]; simp only [Int.cast_add, Pi.single_apply]; push_cast; rfl
    have hc1 := hopt_a (by
      have hm := single_add_single_mem_threeWay (i₁, j₁, k₂) (i₂, j₂, k₁)
      have ha3_sw : (fun k ↦ Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k +
          Pi.single (M := fun _ ↦ ℝ) k₁ (1 : ℝ) k) = a₃R := by
        rw [← ha3_eq]; funext k; ring
      rw [ha1_eq, ha2_eq, ha3_sw] at hm; exact hm)
    have hc2 := hopt_a (by
      have hm := single_add_single_mem_threeWay (i₁, j₂, k₁) (i₂, j₁, k₂)
      have ha2_sw : (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j +
          Pi.single (M := fun _ ↦ ℝ) j₁ (1 : ℝ) j) = a₂R := by
        rw [← ha2_eq]; funext j; ring
      rw [ha1_eq, ha2_sw, ha3_eq] at hm; exact hm)
    have hc3 := hopt_a (by
      have hm := single_add_single_mem_threeWay (i₂, j₁, k₁) (i₁, j₂, k₂)
      have ha1_sw : (fun i ↦ Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i +
          Pi.single (M := fun _ ↦ ℝ) i₁ (1 : ℝ) i) = a₁R := by
        rw [← ha1_eq]; funext i; ring
      rw [ha1_sw, ha2_eq, ha3_eq] at hm; exact hm)
    dsimp [Set.mem_ofPred_eq] at hc1 hc2 hc3
    rw [hcost_x, sum_cost_single_add_single] at hc1 hc2 hc3
    exact ⟨hc1, hc2, hc3⟩
  · intro i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ hi21 hi31 hj21 hj31 hk21 hk31 hprec
    obtain ⟨pref, tail, hseq, hp_not⟩ := split_at_idxOf seq (hmem (i₁, j₁, k₁))
    have htail : tail.Nodup := (List.nodup_cons.1 (List.nodup_append.1 (hseq ▸ hnodup)).2.1).2
    let a₁ : l → ℤ := fun i ↦ Pi.single (M := fun _ ↦ ℤ) i₁ (1 : ℤ) i +
      Pi.single (M := fun _ ↦ ℤ) i₂ (1 : ℤ) i + Pi.single (M := fun _ ↦ ℤ) i₃ (1 : ℤ) i
    let a₂ : m → ℤ := fun j ↦ Pi.single (M := fun _ ↦ ℤ) j₁ (1 : ℤ) j +
      Pi.single (M := fun _ ↦ ℤ) j₂ (1 : ℤ) j + Pi.single (M := fun _ ↦ ℤ) j₃ (1 : ℤ) j
    let a₃ : n → ℤ := fun k ↦ Pi.single (M := fun _ ↦ ℤ) k₁ (1 : ℤ) k +
      Pi.single (M := fun _ ↦ ℤ) k₂ (1 : ℤ) k + Pi.single (M := fun _ ↦ ℤ) k₃ (1 : ℤ) k
    have ha₁ : ∀ i, 0 ≤ a₁ i := fun i ↦ by
      dsimp [a₁]; simp only [Pi.single_apply]; split_ifs <;> omega
    have ha₂ : ∀ j, 0 ≤ a₂ j := fun j ↦ by
      dsimp [a₂]; simp only [Pi.single_apply]; split_ifs <;> omega
    have ha₃ : ∀ k, 0 ≤ a₃ k := fun k ↦ by
      dsimp [a₃]; simp only [Pi.single_apply]; split_ifs <;> omega
    have hsum12 : ∑ i, a₁ i = ∑ j, a₂ j := by simp [a₁, a₂, Finset.sum_add_distrib]
    have hsum13 : ∑ i, a₁ i = ∑ k, a₃ k := by simp [a₁, a₃, Finset.sum_add_distrib]
    have hmin_pref : ∀ q ∈ pref, min (a₁ q.1 : ℝ) (min (a₂ q.2.1 : ℝ) (a₃ q.2.2 : ℝ)) = 0 := by
      intro q hqp
      apply min_cast_eq_zero_of_zero ha₁ ha₂ ha₃
      by_contra hnot; push Not at hnot
      have h1 : q.1 = i₁ ∨ q.1 = i₂ ∨ q.1 = i₃ := by
        dsimp [a₁] at hnot; simp only [Pi.single_apply] at hnot; by_contra h; push Not at h
        exact hnot.1 (by simp [h.1, h.2.1, h.2.2])
      have h2 : q.2.1 = j₁ ∨ q.2.1 = j₂ ∨ q.2.1 = j₃ := by
        dsimp [a₂] at hnot; simp only [Pi.single_apply] at hnot; by_contra h; push Not at h
        exact hnot.2.1 (by simp [h.1, h.2.1, h.2.2])
      have h3 : q.2.2 = k₁ ∨ q.2.2 = k₂ ∨ q.2.2 = k₃ := by
        dsimp [a₃] at hnot; simp only [Pi.single_apply] at hnot; by_contra h; push Not at h
        exact hnot.2.2 (by simp [h.1, h.2.1, h.2.2])
      exact idxOf_split_lt_imp hseq hp_not
        (hprec q h1 h2 h3 fun hq ↦ hp_not (hq ▸ hqp)) hqp
    let a₁R : l → ℝ := fun i ↦ (a₁ i : ℝ)
    let a₂R : m → ℝ := fun j ↦ (a₂ j : ℝ)
    let a₃R : n → ℝ := fun k ↦ (a₃ k : ℝ)
    have ha11 : a₁R i₁ = 1 := by
      dsimp [a₁R, a₁]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hi21.symm, Pi.single_eq_of_ne hi31.symm]
    have ha21 : a₂R j₁ = 1 := by
      dsimp [a₂R, a₂]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hj21.symm, Pi.single_eq_of_ne hj31.symm]
    have ha31 : a₃R k₁ = 1 := by
      dsimp [a₃R, a₃]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hk21.symm, Pi.single_eq_of_ne hk31.symm]
    let b₁ : l → ℤ := fun i ↦ Pi.single (M := fun _ ↦ ℤ) i₂ (1 : ℤ) i +
      Pi.single (M := fun _ ↦ ℤ) i₃ (1 : ℤ) i
    let b₂ : m → ℤ := fun j ↦ Pi.single (M := fun _ ↦ ℤ) j₂ (1 : ℤ) j +
      Pi.single (M := fun _ ↦ ℤ) j₃ (1 : ℤ) j
    let b₃ : n → ℤ := fun k ↦ Pi.single (M := fun _ ↦ ℤ) k₂ (1 : ℤ) k +
      Pi.single (M := fun _ ↦ ℤ) k₃ (1 : ℤ) k
    have hb₁ : ∀ i, 0 ≤ b₁ i := fun i ↦ by dsimp [b₁]; rw [Pi.single_apply, Pi.single_apply]; omega
    have hb₂ : ∀ j, 0 ≤ b₂ j := fun j ↦ by dsimp [b₂]; rw [Pi.single_apply, Pi.single_apply]; omega
    have hb₃ : ∀ k, 0 ≤ b₃ k := fun k ↦ by dsimp [b₃]; rw [Pi.single_apply, Pi.single_apply]; omega
    have hupd1 : Function.update a₁R i₁ (a₁R i₁ - 1) = fun i ↦ (b₁ i : ℝ) := by
      ext i; dsimp [a₁R, a₁, b₁]; rw [Function.update_apply]
      by_cases h1 : i = i₁
      · subst h1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hi21.symm,
          Pi.single_eq_of_ne hi31.symm]
      · simp [h1, Pi.single_apply]
    have hupd2 : Function.update a₂R j₁ (a₂R j₁ - 1) = fun j ↦ (b₂ j : ℝ) := by
      ext j; dsimp [a₂R, a₂, b₂]; rw [Function.update_apply]
      by_cases h1 : j = j₁
      · subst h1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hj21.symm,
          Pi.single_eq_of_ne hj31.symm]
      · simp [h1, Pi.single_apply]
    have hupd3 : Function.update a₃R k₁ (a₃R k₁ - 1) = fun k ↦ (b₃ k : ℝ) := by
      ext k; dsimp [a₃R, a₃, b₃]; rw [Function.update_apply]
      by_cases h1 : k = k₁
      · subst h1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hk21.symm,
          Pi.single_eq_of_ne hk31.symm]
      · simp [h1, Pi.single_apply]
    have hp_step : min (Function.update a₁R i₁ (a₁R i₁ - 1) i₁)
        (min (Function.update a₂R j₁ (a₂R j₁ - 1) j₁)
          (Function.update a₃R k₁ (a₃R k₁ - 1) k₁)) = 0 := by
      rw [hupd1, hupd2, hupd3]
      dsimp [b₁, b₂, b₃]
      simp [Pi.single_eq_of_ne hi21.symm, Pi.single_eq_of_ne hi31.symm,
        Pi.single_eq_of_ne hj21.symm, Pi.single_eq_of_ne hj31.symm,
        Pi.single_eq_of_ne hk21.symm, Pi.single_eq_of_ne hk31.symm]
    have hmiss_tail : ∀ q, q ∉ tail → min (b₁ q.1 : ℝ) (min (b₂ q.2.1 : ℝ) (b₃ q.2.2 : ℝ)) = 0 :=
      fun q hq ↦ by
        change min ((fun i ↦ (b₁ i : ℝ)) q.1)
          (min ((fun j ↦ (b₂ j : ℝ)) q.2.1) ((fun k ↦ (b₃ k : ℝ)) q.2.2)) = 0
        rw [← hupd1, ← hupd2, ← hupd3]
        exact min_update_cast_eq_zero_of_notMem hseq hmem
          ha₁ ha₂ ha₃ hmin_pref hp_step
          (by dsimp [a₁]; rw [Pi.single_eq_same, Pi.single_apply, Pi.single_apply]; omega)
          (by dsimp [a₂]; rw [Pi.single_eq_same, Pi.single_apply, Pi.single_apply]; omega)
          (by dsimp [a₃]; rw [Pi.single_eq_same, Pi.single_apply, Pi.single_apply]; omega) q hq
    have hmiss_tail_int : ∀ q, q ∉ tail → min (b₁ q.1) (min (b₂ q.2.1) (b₃ q.2.2)) = 0 :=
      fun q hq ↦ by exact_mod_cast (show min (b₁ q.1 : ℝ) (min (b₂ q.2.1 : ℝ) (b₃ q.2.2 : ℝ)) = 0
        from hmiss_tail q hq)
    have htail_mem := northWestUp_int_mem_of_nodup tail htail hb₁ hb₂ hb₃
      (by simp [b₁, b₂, Finset.sum_add_distrib]) (by simp [b₁, b₃, Finset.sum_add_distrib])
      hmiss_tail_int
    obtain ⟨r₁, r₂, hr_cases, htail_eq⟩ := decompose_two_unit_threeWay htail_mem.2 (by
      simpa [b₁, b₂, b₃, Int.cast_add, Pi.single_apply] using htail_mem.1)
    have hskip : northWestUp seq a₁R a₂R a₃R =
        northWestUp ((i₁, j₁, k₁) :: tail) a₁R a₂R a₃R := by
      rw [hseq]; exact northWestUp_append_of_min_eq_zero _ _ _ _ _ hmin_pref
    have hq_ne1 : (i₁, j₁, k₁) ≠ r₁ := fun h ↦ by
      rcases hr_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact hi21 (congrArg Prod.fst h).symm
    have hq_ne2 : (i₁, j₁, k₁) ≠ r₂ := fun h ↦ by
      rcases hr_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact hi31 (congrArg Prod.fst h).symm
    have hx_eq : northWestUp seq a₁R a₂R a₃R = fun s ↦
        Pi.single (M := fun _ ↦ ℝ) (i₁, j₁, k₁) (1 : ℝ) s +
          Pi.single (M := fun _ ↦ ℝ) r₁ (1 : ℝ) s + Pi.single (M := fun _ ↦ ℝ) r₂ (1 : ℝ) s := by
      ext q
      have hp_not_tail : (i₁, j₁, k₁) ∉ tail :=
        (List.nodup_cons.1 (List.nodup_append.1 (hseq ▸ hnodup)).2.1).1
      rw [hskip, northWestUp_cons_of_notMem hp_not_tail]
      dsimp only
      have hmin1 : min (a₁R i₁) (min (a₂R j₁) (a₃R k₁)) = 1 := by
        rw [ha11, ha21, ha31, min_self, min_self]
      rw [hmin1, hupd1, hupd2, hupd3, htail_eq]
      by_cases hq : q = (i₁, j₁, k₁)
      · subst hq
        rw [ite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_of_ne hq_ne1,
          Pi.single_eq_of_ne hq_ne2, add_zero, add_zero]
      · rw [ite_eq_right hq, Pi.single_eq_of_ne hq, zero_add]
    have hopt_a := hopt a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum12 hsum13
    change IsMinOn (fun x ↦ ∑ s, c s * x s) (threeWayTransportationPolytope a₁R a₂R a₃R)
      (northWestUp seq a₁R a₂R a₃R) at hopt_a
    have hcomp : (fun s ↦ Pi.single (M := fun _ ↦ ℝ) (i₁, j₂, k₂) (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) (i₂, j₁, k₃) (1 : ℝ) s +
        Pi.single (M := fun _ ↦ ℝ) (i₃, j₃, k₁) (1 : ℝ) s) ∈
        threeWayTransportationPolytope a₁R a₂R a₃R := by
      have hm := single_add_three_mem_threeWay (i₁, j₂, k₂) (i₂, j₁, k₃) (i₃, j₃, k₁)
      have ha1 : (fun i ↦ Pi.single (M := fun _ ↦ ℝ) i₁ (1 : ℝ) i +
          Pi.single (M := fun _ ↦ ℝ) i₂ (1 : ℝ) i +
          Pi.single (M := fun _ ↦ ℝ) i₃ (1 : ℝ) i) = a₁R := funext fun i ↦ by
        dsimp [a₁R, a₁]; simp only [Int.cast_add, Pi.single_apply]; push_cast; ring
      have ha2 : (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j₂ (1 : ℝ) j +
          Pi.single (M := fun _ ↦ ℝ) j₁ (1 : ℝ) j +
          Pi.single (M := fun _ ↦ ℝ) j₃ (1 : ℝ) j) = a₂R := funext fun j ↦ by
        dsimp [a₂R, a₂]; simp only [Int.cast_add, Pi.single_apply]; push_cast; ring
      have ha3 : (fun k ↦ Pi.single (M := fun _ ↦ ℝ) k₂ (1 : ℝ) k +
          Pi.single (M := fun _ ↦ ℝ) k₃ (1 : ℝ) k +
          Pi.single (M := fun _ ↦ ℝ) k₁ (1 : ℝ) k) = a₃R := funext fun k ↦ by
        dsimp [a₃R, a₃]; simp only [Int.cast_add, Pi.single_apply]; push_cast; ring
      rw [ha1, ha2, ha3] at hm
      exact hm
    have hc := hopt_a hcomp
    dsimp [Set.mem_ofPred_eq] at hc
    rw [hx_eq, sum_cost_single_add_three, sum_cost_single_add_three] at hc
    rcases hr_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))

/-- **Rudolf's 3D Monge optimality characterization.** For any complete duplicate-free enumeration
`seq : List (l × m × n)` and cost array `c : l × m × n → ℝ`, `IsThreeDimMongeSequence seq c` holds
if and only if `northWestUp seq` yields an optimal solution for every nonnegative equal-sum
integer-marginal instance. -/
theorem isThreeDimMongeSequence_iff_forall_northWestUp_isMinOn
    (seq : List (l × m × n)) (hnodup : seq.Nodup) (hmem : ∀ p, p ∈ seq)
    (c : l × m × n → ℝ) :
    IsThreeDimMongeSequence seq c ↔
      ∀ (a₁ : l → ℤ) (a₂ : m → ℤ) (a₃ : n → ℤ),
        (∀ i, 0 ≤ a₁ i) → (∀ j, 0 ≤ a₂ j) → (∀ k, 0 ≤ a₃ k) →
        (∑ i, a₁ i = ∑ j, a₂ j) → (∑ i, a₁ i = ∑ k, a₃ k) →
        IsMinOn (fun x : l × m × n → ℝ ↦ ∑ p, c p * x p)
          (threeWayTransportationPolytope
            (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ)))
          (northWestUp seq (fun i ↦ (a₁ i : ℝ)) (fun j ↦ (a₂ j : ℝ)) (fun k ↦ (a₃ k : ℝ))) :=
  ⟨fun hM a₁ a₂ a₃ ha₁ ha₂ ha₃ h12 h13 ↦
    northWestUp_isMinOn_of_isThreeDimMongeSequence seq hnodup hmem c hM
      (fun i ↦ Int.cast_nonneg (ha₁ i)) (fun j ↦ Int.cast_nonneg (ha₂ j))
      (fun k ↦ Int.cast_nonneg (ha₃ k)) (by exact_mod_cast h12) (by exact_mod_cast h13),
    isThreeDimMongeSequence_of_forall_northWestUp_isMinOn seq hnodup hmem c⟩

end Optimality

end Matrix
