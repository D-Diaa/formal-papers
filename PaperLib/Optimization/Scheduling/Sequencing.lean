module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Immediate-Precedence Flow Conservation, General-Precedence Sequencing, and Subadditive Dominance

Reusable Layer 3 combinatorial optimization theory comparing immediate-precedence directed path-flow
formulations against general-precedence disjunctive sequencing formulations over arbitrary finite
task types `J`:

1. **Immediate-precedence directed path flow on `Bool ⊕ J`**: source/sink endpoints (`sourceNode`,
   `sinkNode`), flow conservation (`IsImmediateFlow`) and its pure arc-flow reformulation
   (`outFlow`, `inFlow`, `IsPureArcFlow`), binary degree uniqueness, cut-based acyclic subtour
   elimination and single-chain path extraction (`chainNodes`, `IsChainArc`, `xOfChain`,
   `yOfChain`, `chainToFlow`, `IsImmediateFlow.exists_chain`), plus sharp `Fin 2` subtour and
   `Fin 3` figure-8 counterexamples.
2. **General-precedence disjunctive sequencing and subadditive transition dominance**:
   unconditional (`IsUncondGeneralPrec`), quadratic tight (`IsTightGeneralPrec`), and McCormick
   linearized (`IsTightGeneralPrecLinear`) formulations, exact binary equivalence, LP tightening
   and zero-forcing, induced chain precedence (`chainGeneralPrec`), exact transition counts
   (`m - 1` vs. `Nat.choose m 2`), triangle-subadditive timing equivalence
   (`IsTriangleSubadditive`), strict maneuver-cost overcounting for chains of length `≥ 3`, and a
   `Fin 3` sharpness counterexample when subadditivity fails.

## Main declarations

- **Immediate-precedence flows**: `Scheduling.sourceNode`, `Scheduling.sinkNode`,
  `Scheduling.sum_network`, `Scheduling.IsImmediateFlow`, `Scheduling.outFlow`, `Scheduling.inFlow`,
  `Scheduling.IsPureArcFlow`, `Scheduling.isPureArcFlow_iff_isImmediateFlow_outFlow`,
  `Scheduling.IsImmediateFlow.isBinary_x_of_le_one`,
  `Scheduling.IsImmediateFlow.existsUnique_out_sourceNode`,
  `Scheduling.IsImmediateFlow.existsUnique_in_sinkNode`,
  `Scheduling.IsImmediateFlow.existsUnique_out_task`,
  `Scheduling.IsImmediateFlow.existsUnique_in_task`.
- **Chain flows & acyclic extraction**: `Scheduling.chainNodes`, `Scheduling.IsChainArc`,
  `Scheduling.xOfChain`, `Scheduling.yOfChain`, `Scheduling.chainToFlow`,
  `Scheduling.isImmediateFlow_chainToFlow`, `Scheduling.IsImmediateFlow.isBinary_x_of_acyclic`,
  `Scheduling.IsImmediateFlow.exists_chain`, `Scheduling.IsImmediateFlow.exists_chainToFlow`.
- **General-precedence sequencing**: `Scheduling.IsUncondGeneralPrec`,
  `Scheduling.IsTightGeneralPrec`, `Scheduling.IsTightGeneralPrecLinear`,
  `Scheduling.isTightGeneralPrecLinear_iff_isTightGeneralPrec_of_nonneg`,
  `Scheduling.isTightGeneralPrecLinear_iff_isTightGeneralPrec`,
  `Scheduling.IsTightGeneralPrecLinear.add_le_one`,
  `Scheduling.IsTightGeneralPrecLinear.eq_zero_of_x_eq_zero`, `Scheduling.chainGeneralPrec`,
  `Scheduling.isTightGeneralPrec_chainGeneralPrec`,
  `Scheduling.isTightGeneralPrecLinear_chainGeneralPrec`,
  `Scheduling.isUncondGeneralPrec_chainGeneralPrec`.
- **Subadditive dominance & overcounting**: `Scheduling.IsTriangleSubadditive`,
  `Scheduling.isTriangleSubadditive_of_triangle_of_nonneg`,
  `Scheduling.allPairs_timing_iff_consecutive_of_isTriangleSubadditive`,
  `Scheduling.chainGeneralPrec_timing_iff_yOfChain_of_isTriangleSubadditive`,
  `Scheduling.sum_yOfChain_tasks`, `Scheduling.sum_chainGeneralPrec`,
  `Scheduling.immediateCost_le_generalPrecCost`,
  `Scheduling.immediateCost_eq_generalPrecCost_of_length_le_two`,
  `Scheduling.immediateCost_lt_generalPrecCost`.
- **Non-vacuity & sharpness witnesses**: `Scheduling.exists_isImmediateFlow_subtour_fin2`,
  `Scheduling.exists_isImmediateFlow_not_isBinary_x_fin3`, `Scheduling.generalPrec_witnesses_fin2`,
  `Scheduling.exists_triangleSubadditive_failure_fin3`.
-/

@[expose] public section

namespace Scheduling

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_ite)

/-! ### Auxiliary lemmas for sums of binary scalars -/

/-- The sum of binary scalars over `s` equals the cardinality of `{a ∈ s | f a = 1}`. -/
lemma sum_binary_eq_card_filter {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ∑ a ∈ s, f a = ((@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card : ℝ) := by
  classical
  have hrew : ∑ a ∈ s, f a = ∑ a ∈ s, (if f a = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rcases hf a ha with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [hrew, Finset.sum_boole]

/-- A sum of binary scalars over `s` equals `1` iff a unique element of `s` has value `1` and all
other elements of `s` have value `0`. -/
lemma sum_binary_eq_one_iff {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  rw [sum_binary_eq_card_filter s hf]
  have hnat : ((@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card : ℝ) = 1 ↔
      (@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card = 1 := by
    exact_mod_cast Iff.rfl
  rw [hnat, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha, ha1, hother⟩ ↦ ⟨a, Finset.ext fun b ↦ ?_⟩⟩
  · have haMem : a ∈ @Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s :=
      ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_filter] at haMem
    refine ⟨a, haMem.1, haMem.2, fun b hb hba ↦ (hf b hb).eq_zero_of_ne_one fun hb1 ↦ ?_⟩
    have hbMem : b ∈ @Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s :=
      Finset.mem_filter.mpr ⟨hb, hb1⟩
    rw [ha, Finset.mem_singleton] at hbMem; exact hba hbMem
  · simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hb, hb1⟩ ↦ by_contra fun hba ↦ by linarith [hother b hb hba],
      fun hEq ↦ hEq ▸ ⟨ha, ha1⟩⟩

/-- A binary family on a finite type whose sum equals `1` attains `1` at a unique index. -/
lemma existsUnique_of_sum_binary_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, IsBinary (f a)) (hsum : ∑ a : α, f a = 1) : ∃! a : α, f a = 1 := by
  obtain ⟨a, _, ha1, ha0⟩ := (sum_binary_eq_one_iff Finset.univ (fun a _ ↦ hf a)).mp hsum
  exact ⟨a, ha1, fun b hb ↦ by_contra fun hne ↦ by linarith [ha0 b (Finset.mem_univ b) hne]⟩

/-- Any sum of binary scalars bounded above by `1` is itself binary. -/
lemma isBinary_sum_of_le_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) (hle : ∑ a ∈ s, f a ≤ 1) : IsBinary (∑ a ∈ s, f a) := by
  rw [sum_binary_eq_card_filter s hf] at hle ⊢
  set c := (@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card
  have hc : c ≤ 1 := by exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1 <;>
    [simp [h0, Optimization.isBinary_iff]; simp [h1, Optimization.isBinary_iff]]

private lemma indicator_split_add {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hiff : P ↔ Q ∨ R) (hdisj : ¬ (Q ∧ R)) :
    (if P then (1 : ℝ) else 0) = (if Q then 1 else 0) + (if R then 1 else 0) := by
  by_cases hQ : Q
  · have hR : ¬ R := fun hr ↦ hdisj ⟨hQ, hr⟩
    have hP : P := hiff.mpr (Or.inl hQ)
    simp [hP, hQ, hR]
  · by_cases hR : R
    · have hP : P := hiff.mpr (Or.inr hR)
      simp [hP, hQ, hR]
    · have hP : ¬ P := fun hp ↦ (hiff.mp hp).elim hQ hR
      simp [hP, hQ, hR]

/-! ### Augmented network and immediate-precedence path flow -/

section ImmediateFlow

/-- Distinguished source node (`Sum.inl false`) in the augmented sequencing network `Bool ⊕ J`. -/
def sourceNode {J : Type*} : Bool ⊕ J := Sum.inl false

/-- Distinguished sink node (`Sum.inl true`) in the augmented sequencing network `Bool ⊕ J`. -/
def sinkNode {J : Type*} : Bool ⊕ J := Sum.inl true

lemma sourceNode_def {J : Type*} : (sourceNode : Bool ⊕ J) = Sum.inl false := rfl

lemma sinkNode_def {J : Type*} : (sinkNode : Bool ⊕ J) = Sum.inl true := rfl

@[simp] lemma sourceNode_ne_sinkNode {J : Type*} : (sourceNode : Bool ⊕ J) ≠ sinkNode := by
  intro h; cases h

@[simp] lemma sinkNode_ne_sourceNode {J : Type*} : (sinkNode : Bool ⊕ J) ≠ sourceNode :=
  sourceNode_ne_sinkNode.symm

@[simp] lemma sourceNode_ne_inr {J : Type*} (j : J) : (sourceNode : Bool ⊕ J) ≠ Sum.inr j :=
  Sum.inl_ne_inr

@[simp] lemma inr_ne_sourceNode {J : Type*} (j : J) : Sum.inr j ≠ (sourceNode : Bool ⊕ J) :=
  (sourceNode_ne_inr j).symm

@[simp] lemma sinkNode_ne_inr {J : Type*} (j : J) : (sinkNode : Bool ⊕ J) ≠ Sum.inr j :=
  Sum.inl_ne_inr

@[simp] lemma inr_ne_sinkNode {J : Type*} (j : J) : Sum.inr j ≠ (sinkNode : Bool ⊕ J) :=
  (sinkNode_ne_inr j).symm

/-- Exhaustive three-way case split for nodes of the augmented sequencing network `Bool ⊕ J`. -/
theorem eq_sourceNode_or_sinkNode_or_inr {J : Type*} (u : Bool ⊕ J) :
    u = sourceNode ∨ u = sinkNode ∨ ∃ j : J, u = Sum.inr j := by
  rcases u with b | j
  · cases b <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  · exact Or.inr (Or.inr ⟨j, rfl⟩)

/-- Decomposition of a sum over the augmented network `Bool ⊕ J` into source, sink, and tasks. -/
theorem sum_network {J R : Type*} [Fintype J] [AddCommMonoid R] (f : (Bool ⊕ J) → R) :
    (∑ u : Bool ⊕ J, f u) = f sourceNode + f sinkNode + ∑ j : J, f (Sum.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, add_comm (f (Sum.inl true))]; rfl

/-- Immediate-precedence directed path flow conservation on `Bool ⊕ J`: no self-loops, no incoming
arcs to `sourceNode`, no outgoing arcs from `sinkNode`, unit outflow from `sourceNode`, unit inflow
to `sinkNode`, and at each task `j : J` both outflow and inflow equal `x j`. -/
def IsImmediateFlow {J : Type*} [Fintype J] (x : J → ℝ)
    (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) : Prop :=
  (∀ u : Bool ⊕ J, y u u = 0) ∧ (∀ u : Bool ⊕ J, y u sourceNode = 0) ∧
  (∀ v : Bool ⊕ J, y sinkNode v = 0) ∧ (∑ v : Bool ⊕ J, y sourceNode v = 1) ∧
  (∑ u : Bool ⊕ J, y u sinkNode = 1) ∧
  (∀ j : J, (∑ v : Bool ⊕ J, y (Sum.inr j) v = x j) ∧ (∑ u : Bool ⊕ J, y u (Sum.inr j) = x j))

lemma isImmediateFlow_def {J : Type*} [Fintype J] (x : J → ℝ)
    (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) :
    IsImmediateFlow x y =
      ((∀ u : Bool ⊕ J, y u u = 0) ∧ (∀ u : Bool ⊕ J, y u sourceNode = 0) ∧
        (∀ v : Bool ⊕ J, y sinkNode v = 0) ∧ (∑ v : Bool ⊕ J, y sourceNode v = 1) ∧
        (∑ u : Bool ⊕ J, y u sinkNode = 1) ∧
        (∀ j : J, (∑ v : Bool ⊕ J, y (Sum.inr j) v = x j) ∧
          (∑ u : Bool ⊕ J, y u (Sum.inr j) = x j))) := rfl

@[simp, grind =] lemma isImmediateFlow_iff {J : Type*} [Fintype J] {x : J → ℝ}
    {y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ} :
    IsImmediateFlow x y ↔
      (∀ u : Bool ⊕ J, y u u = 0) ∧ (∀ u : Bool ⊕ J, y u sourceNode = 0) ∧
      (∀ v : Bool ⊕ J, y sinkNode v = 0) ∧ (∑ v : Bool ⊕ J, y sourceNode v = 1) ∧
      (∑ u : Bool ⊕ J, y u sinkNode = 1) ∧
      (∀ j : J, (∑ v : Bool ⊕ J, y (Sum.inr j) v = x j) ∧
        (∑ u : Bool ⊕ J, y u (Sum.inr j) = x j)) := Iff.rfl

/-- Total outgoing arc flow from task `j` in the augmented network `Bool ⊕ J`. -/
def outFlow {J : Type*} [Fintype J] (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) (j : J) : ℝ :=
  ∑ v : Bool ⊕ J, y (Sum.inr j) v

lemma outFlow_def {J : Type*} [Fintype J] (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) (j : J) :
    outFlow y j = ∑ v : Bool ⊕ J, y (Sum.inr j) v := rfl

@[simp, grind =] lemma outFlow_apply {J : Type*} [Fintype J]
    (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) (j : J) :
    outFlow y j = ∑ v : Bool ⊕ J, y (Sum.inr j) v := rfl

/-- Total incoming arc flow to task `j` in the augmented network `Bool ⊕ J`. -/
def inFlow {J : Type*} [Fintype J] (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) (j : J) : ℝ :=
  ∑ u : Bool ⊕ J, y u (Sum.inr j)

lemma inFlow_def {J : Type*} [Fintype J] (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) (j : J) :
    inFlow y j = ∑ u : Bool ⊕ J, y u (Sum.inr j) := rfl

@[simp, grind =] lemma inFlow_apply {J : Type*} [Fintype J]
    (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) (j : J) :
    inFlow y j = ∑ u : Bool ⊕ J, y u (Sum.inr j) := rfl

/-- Pure arc-flow conservation without auxiliary variables `x`: no self-loops, no incoming arcs to
`sourceNode`, no outgoing arcs from `sinkNode`, unit outflow from `sourceNode`, unit inflow to
`sinkNode`, and flow balance `outFlow y j = inFlow y j` at every task `j : J`. -/
def IsPureArcFlow {J : Type*} [Fintype J] (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) : Prop :=
  (∀ u : Bool ⊕ J, y u u = 0) ∧ (∀ u : Bool ⊕ J, y u sourceNode = 0) ∧
  (∀ v : Bool ⊕ J, y sinkNode v = 0) ∧ (∑ v : Bool ⊕ J, y sourceNode v = 1) ∧
  (∑ u : Bool ⊕ J, y u sinkNode = 1) ∧
  (∀ j : J, ∑ v : Bool ⊕ J, y (Sum.inr j) v = ∑ u : Bool ⊕ J, y u (Sum.inr j))

lemma isPureArcFlow_def {J : Type*} [Fintype J] (y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ) :
    IsPureArcFlow y =
      ((∀ u : Bool ⊕ J, y u u = 0) ∧ (∀ u : Bool ⊕ J, y u sourceNode = 0) ∧
        (∀ v : Bool ⊕ J, y sinkNode v = 0) ∧ (∑ v : Bool ⊕ J, y sourceNode v = 1) ∧
        (∑ u : Bool ⊕ J, y u sinkNode = 1) ∧
        (∀ j : J, ∑ v : Bool ⊕ J, y (Sum.inr j) v = ∑ u : Bool ⊕ J, y u (Sum.inr j))) := rfl

@[simp, grind =] lemma isPureArcFlow_iff {J : Type*} [Fintype J]
    {y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ} :
    IsPureArcFlow y ↔
      (∀ u : Bool ⊕ J, y u u = 0) ∧ (∀ u : Bool ⊕ J, y u sourceNode = 0) ∧
      (∀ v : Bool ⊕ J, y sinkNode v = 0) ∧ (∑ v : Bool ⊕ J, y sourceNode v = 1) ∧
      (∑ u : Bool ⊕ J, y u sinkNode = 1) ∧
      (∀ j : J, ∑ v : Bool ⊕ J, y (Sum.inr j) v = ∑ u : Bool ⊕ J, y u (Sum.inr j)) := Iff.rfl

/-- Pure arc-flow equivalence: `y` satisfies `IsPureArcFlow` iff `(outFlow y, y)` satisfies
`IsImmediateFlow`. -/
theorem isPureArcFlow_iff_isImmediateFlow_outFlow {J : Type*} [Fintype J]
    {y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ} : IsPureArcFlow y ↔ IsImmediateFlow (outFlow y) y := by
  simp only [isPureArcFlow_iff, isImmediateFlow_iff, outFlow_apply, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

section FlowProperties

variable {J : Type*} [Fintype J] {x : J → ℝ} {y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ}

lemma IsImmediateFlow.self_eq_zero (h : IsImmediateFlow x y) (u : Bool ⊕ J) : y u u = 0 := h.1 u

lemma IsImmediateFlow.in_sourceNode_eq_zero (h : IsImmediateFlow x y) (u : Bool ⊕ J) :
    y u sourceNode = 0 := h.2.1 u

lemma IsImmediateFlow.out_sinkNode_eq_zero (h : IsImmediateFlow x y) (v : Bool ⊕ J) :
    y sinkNode v = 0 := h.2.2.1 v

lemma IsImmediateFlow.sum_out_sourceNode (h : IsImmediateFlow x y) :
    ∑ v : Bool ⊕ J, y sourceNode v = 1 := h.2.2.2.1

lemma IsImmediateFlow.sum_in_sinkNode (h : IsImmediateFlow x y) :
    ∑ u : Bool ⊕ J, y u sinkNode = 1 := h.2.2.2.2.1

lemma IsImmediateFlow.sum_out_task (h : IsImmediateFlow x y) (j : J) :
    ∑ v : Bool ⊕ J, y (Sum.inr j) v = x j := (h.2.2.2.2.2 j).1

lemma IsImmediateFlow.sum_in_task (h : IsImmediateFlow x y) (j : J) :
    ∑ u : Bool ⊕ J, y u (Sum.inr j) = x j := (h.2.2.2.2.2 j).2

/-- Any immediate flow determines `x` uniquely as `outFlow y`. -/
theorem IsImmediateFlow.eq_outFlow (h : IsImmediateFlow x y) : x = outFlow y :=
  funext fun j ↦ (h.sum_out_task j).symm

/-- Any immediate flow determines `x` uniquely as `inFlow y`. -/
theorem IsImmediateFlow.eq_inFlow (h : IsImmediateFlow x y) : x = inFlow y :=
  funext fun j ↦ (h.sum_in_task j).symm

/-- Every immediate flow satisfies pure arc-flow conservation. -/
theorem IsImmediateFlow.isPureArcFlow (h : IsImmediateFlow x y) : IsPureArcFlow y := by
  rw [isPureArcFlow_iff_isImmediateFlow_outFlow, ← h.eq_outFlow]; exact h

/-- In a binary immediate flow, `sourceNode` has a unique outgoing arc with value `1`. -/
theorem IsImmediateFlow.existsUnique_out_sourceNode (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) : ∃! v : Bool ⊕ J, y sourceNode v = 1 :=
  existsUnique_of_sum_binary_eq_one (hy sourceNode) h.sum_out_sourceNode

/-- In a binary immediate flow, `sinkNode` has a unique incoming arc with value `1`. -/
theorem IsImmediateFlow.existsUnique_in_sinkNode (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) : ∃! u : Bool ⊕ J, y u sinkNode = 1 :=
  existsUnique_of_sum_binary_eq_one (fun u ↦ hy u sinkNode) h.sum_in_sinkNode

/-- In a binary immediate flow, every selected task (`x j = 1`) has a unique successor `v`. -/
theorem IsImmediateFlow.existsUnique_out_task (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) {j : J} (hxj : x j = 1) :
    ∃! v : Bool ⊕ J, y (Sum.inr j) v = 1 :=
  existsUnique_of_sum_binary_eq_one (hy (Sum.inr j)) ((h.sum_out_task j).trans hxj)

/-- In a binary immediate flow, every selected task (`x j = 1`) has a unique predecessor `u`. -/
theorem IsImmediateFlow.existsUnique_in_task (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) {j : J} (hxj : x j = 1) :
    ∃! u : Bool ⊕ J, y u (Sum.inr j) = 1 :=
  existsUnique_of_sum_binary_eq_one (fun u ↦ hy u (Sum.inr j)) ((h.sum_in_task j).trans hxj)

/-- In a binary immediate flow, every unselected task (`x j = 0`) has zero outgoing flow. -/
theorem IsImmediateFlow.out_eq_zero_of_x_eq_zero (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) {j : J} (hxj : x j = 0) (v : Bool ⊕ J) :
    y (Sum.inr j) v = 0 :=
  ((Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ (hy (Sum.inr j) v).nonneg).mp
    ((h.sum_out_task j).trans hxj)) v (Finset.mem_univ v)

/-- In a binary immediate flow, every unselected task (`x j = 0`) has zero incoming flow. -/
theorem IsImmediateFlow.in_eq_zero_of_x_eq_zero (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) {j : J} (hxj : x j = 0) (u : Bool ⊕ J) :
    y u (Sum.inr j) = 0 :=
  ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ (hy u (Sum.inr j)).nonneg).mp
    ((h.sum_in_task j).trans hxj)) u (Finset.mem_univ u)

/-- In a binary immediate flow with unit upper bounds `x j ≤ 1`, every `x j` is binary. (Without
`x j ≤ 1` or acyclicity, figure-8 subtours can yield `x j ≥ 2`; see
`exists_isImmediateFlow_not_isBinary_x_fin3`.) -/
theorem IsImmediateFlow.isBinary_x_of_le_one (hy : ∀ u v, IsBinary (y u v))
    (h : IsImmediateFlow x y) (hle : ∀ j : J, x j ≤ 1) (j : J) : IsBinary (x j) := by
  rw [← h.sum_out_task j]
  exact isBinary_sum_of_le_one Finset.univ (fun v _ ↦ hy (Sum.inr j) v)
    ((h.sum_out_task j).le.trans (hle j))

/-- Every cut `s` separating `sourceNode ∈ s` from `sinkNode ∉ s` has net outflow `1` under
`IsImmediateFlow`. -/
theorem IsImmediateFlow.cut_net_flow [DecidableEq J] (h : IsImmediateFlow x y)
    (s : Finset (Bool ⊕ J)) (hsrc : sourceNode ∈ s) (hsnk : sinkNode ∉ s) :
    (∑ u ∈ s, ∑ v ∈ sᶜ, y u v) - (∑ w ∈ sᶜ, ∑ u ∈ s, y w u) = 1 := by
  have hbal : ∑ u ∈ s, ((∑ v : Bool ⊕ J, y u v) - (∑ w : Bool ⊕ J, y w u)) = 1 := by
    rw [← Finset.add_sum_erase _ _ hsrc]
    have hsrcTerm : (∑ v : Bool ⊕ J, y sourceNode v) - (∑ w : Bool ⊕ J, y w sourceNode) = 1 := by
      rw [h.sum_out_sourceNode, Finset.sum_eq_zero (fun w _ ↦ h.in_sourceNode_eq_zero w), sub_zero]
    have hrest : ∑ u ∈ s.erase sourceNode,
        ((∑ v : Bool ⊕ J, y u v) - (∑ w : Bool ⊕ J, y w u)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
        · exact (Finset.ne_of_mem_erase hu rfl).elim
        · exact (hsnk (Finset.mem_of_mem_erase hu)).elim
        · rw [h.sum_out_task j, h.sum_in_task j, sub_self]
    rw [hsrcTerm, hrest, add_zero]
  have h1 : ∑ u ∈ s, ∑ v : Bool ⊕ J, y u v =
      (∑ u ∈ s, ∑ v ∈ s, y u v) + (∑ u ∈ s, ∑ v ∈ sᶜ, y u v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_sum_compl s (fun v ↦ y u v)).symm
  have h2 : ∑ u ∈ s, ∑ w : Bool ⊕ J, y w u =
      (∑ u ∈ s, ∑ w ∈ s, y w u) + (∑ u ∈ s, ∑ w ∈ sᶜ, y w u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_sum_compl s (fun w ↦ y w u)).symm
  rw [Finset.sum_sub_distrib, h1, h2] at hbal
  have hdiag : ∑ u ∈ s, ∑ v ∈ s, y u v = ∑ u ∈ s, ∑ w ∈ s, y w u := Finset.sum_comm
  have hcross : ∑ u ∈ s, ∑ w ∈ sᶜ, y w u = ∑ w ∈ sᶜ, ∑ u ∈ s, y w u := Finset.sum_comm
  linarith

end FlowProperties
end ImmediateFlow

/-! ### Chain flows and acyclic subtour elimination -/

section ChainFlows

/-- Augmented node sequence `[sourceNode, Sum.inr j₀, ..., Sum.inr j_{k-1}, sinkNode]`. -/
def chainNodes {J : Type*} (L : List J) : List (Bool ⊕ J) :=
  sourceNode :: (L.map Sum.inr ++ [sinkNode])

lemma chainNodes_def {J : Type*} (L : List J) :
    chainNodes L = sourceNode :: (L.map Sum.inr ++ [sinkNode]) := rfl

@[simp, grind =] lemma chainNodes_nil {J : Type*} :
    chainNodes ([] : List J) = [sourceNode, sinkNode] := rfl

@[simp, grind =] lemma length_chainNodes {J : Type*} (L : List J) :
    (chainNodes L).length = L.length + 2 := by simp [chainNodes_def]

@[simp, grind =] lemma mem_chainNodes_inr {J : Type*} {L : List J} {j : J} :
    Sum.inr j ∈ chainNodes L ↔ j ∈ L := by simp [chainNodes_def]

lemma sourceNode_notMem_tail_chainNodes {J : Type*} (L : List J) :
    sourceNode ∉ L.map Sum.inr ++ [sinkNode] := by simp

lemma sinkNode_notMem_init_chainNodes {J : Type*} (L : List J) :
    sinkNode ∉ sourceNode :: L.map Sum.inr := by simp

/-- If `L` is duplicate-free, then `chainNodes L` is duplicate-free. -/
theorem nodup_chainNodes {J : Type*} {L : List J} (hL : L.Nodup) : (chainNodes L).Nodup := by
  rw [chainNodes_def, List.nodup_cons]
  refine ⟨sourceNode_notMem_tail_chainNodes L, List.nodup_append.mpr ⟨hL.map Sum.inr_injective,
    List.nodup_singleton sinkNode, fun u hu v hv heq ↦ ?_⟩⟩
  rw [List.mem_singleton.mp hv] at heq
  rcases List.mem_map.mp hu with ⟨j, _, rfl⟩; exact inr_ne_sinkNode j heq

/-- `IsChainArc L u v` holds when `(u, v)` occurs consecutively in `chainNodes L`. -/
def IsChainArc {J : Type*} (L : List J) (u v : Bool ⊕ J) : Prop :=
  ∃ p q : List (Bool ⊕ J), chainNodes L = p ++ [u, v] ++ q

lemma isChainArc_def {J : Type*} (L : List J) (u v : Bool ⊕ J) :
    IsChainArc L u v = (∃ p q : List (Bool ⊕ J), chainNodes L = p ++ [u, v] ++ q) := rfl

@[simp, grind =] lemma isChainArc_iff {J : Type*} {L : List J} {u v : Bool ⊕ J} :
    IsChainArc L u v ↔ ∃ p q : List (Bool ⊕ J), chainNodes L = p ++ [u, v] ++ q := Iff.rfl

private lemma isChainArc_iff_getElem {J : Type*} {L : List J} {u v : Bool ⊕ J} :
    IsChainArc L u v ↔ ∃ (i : ℕ) (hi : i + 1 < (chainNodes L).length),
      (chainNodes L)[i] = u ∧ (chainNodes L)[i + 1] = v := by
  refine ⟨fun ⟨p, q, h⟩ ↦ ⟨p.length, by rw [h]; simp, by simp [h, List.append_assoc],
    by simp [h, List.append_assoc]⟩, fun ⟨i, hi, hu, hv⟩ ↦ ⟨(chainNodes L).take i,
    (chainNodes L).drop (i + 2), ?_⟩⟩
  have h1 := (List.take_succ_eq_append_getElem (l := chainNodes L) (i := i) (by omega)).symm
  have h2 := (List.take_succ_eq_append_getElem (l := chainNodes L) (i := i + 1) hi).symm
  rw [← hu, ← hv]
  calc chainNodes L = (chainNodes L).take (i + 2) ++ (chainNodes L).drop (i + 2) :=
        (List.take_append_drop _ _).symm
    _ = ((chainNodes L).take (i + 1) ++ [(chainNodes L)[i + 1]]) ++ _ := by rw [h2]
    _ = (((chainNodes L).take i ++ [(chainNodes L)[i]]) ++ [(chainNodes L)[i + 1]]) ++ _ := by
        rw [h1]
    _ = _ := by simp [List.append_assoc]

private lemma chainNodes_getElem_zero {J : Type*} (L : List J) :
    (chainNodes L)[0]'(by simp) = sourceNode := rfl

private lemma chainNodes_getElem_last {J : Type*} (L : List J) :
    (chainNodes L)[L.length + 1]'(by simp) = sinkNode := by
  simp [chainNodes_def, List.getElem_append_right]

private lemma chainNodes_getElem_task {J : Type*} (L : List J) {k : ℕ} (hk : k < L.length) :
    (chainNodes L)[k + 1]'(by simp; omega) = Sum.inr L[k] := by
  simp only [chainNodes_def, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hk])]
  simp

lemma isChainArc_nil_iff {J : Type*} {u v : Bool ⊕ J} :
    IsChainArc ([] : List J) u v ↔ u = sourceNode ∧ v = sinkNode := by
  rw [isChainArc_iff_getElem]
  constructor
  · rintro ⟨i, hi, hu, hv⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact ⟨hu.symm, hv.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp, rfl, rfl⟩

lemma not_isChainArc_sourceNode_right {J : Type*} (L : List J) (u : Bool ⊕ J) :
    ¬ IsChainArc L u sourceNode := by
  rw [isChainArc_iff_getElem]; rintro ⟨i, hi, _, hv⟩
  have hmem : sourceNode ∈ L.map Sum.inr ++ [sinkNode] := by
    rw [← hv]; simp only [chainNodes_def, List.getElem_cons_succ]; exact List.getElem_mem _
  exact sourceNode_notMem_tail_chainNodes L hmem

lemma not_isChainArc_sinkNode_left {J : Type*} (L : List J) (v : Bool ⊕ J) :
    ¬ IsChainArc L sinkNode v := by
  rw [isChainArc_iff_getElem]; rintro ⟨i, hi, hu, _⟩
  rw [length_chainNodes] at hi
  cases i with
  | zero => exact sourceNode_ne_sinkNode hu
  | succ k =>
    have htk := chainNodes_getElem_task L (k := k) (by omega)
    exact inr_ne_sinkNode _ (htk.symm.trans hu)

lemma isChainArc_sourceNode_cons_iff {J : Type*} {j : J} {js : List J} {v : Bool ⊕ J} :
    IsChainArc (j :: js) sourceNode v ↔ v = Sum.inr j := by
  rw [isChainArc_iff_getElem]
  refine ⟨fun ⟨i, hi, hu, hv⟩ ↦ ?_, fun h ↦ ⟨0, by simp, rfl, h.symm⟩⟩
  cases i with
  | zero => exact hv.symm
  | succ k =>
    exfalso
    have hmem : sourceNode ∈ (j :: js).map Sum.inr ++ [sinkNode] := by
      rw [← hu]; simp only [chainNodes_def, List.getElem_cons_succ]; exact List.getElem_mem _
    exact sourceNode_notMem_tail_chainNodes (j :: js) hmem

lemma isChainArc_sinkNode_iff_of_ne_nil {J : Type*} {L : List J} (hL : L ≠ []) {u : Bool ⊕ J} :
    IsChainArc L u sinkNode ↔ u = Sum.inr (L.getLast hL) := by
  rw [isChainArc_iff_getElem]
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  refine ⟨fun ⟨i, hi, hu, hv⟩ ↦ ?_, fun h ↦
    ⟨L.length, by simp, ?_, chainNodes_getElem_last L⟩⟩
  · rw [length_chainNodes] at hi
    by_cases hlt : i < L.length
    · exfalso
      exact inr_ne_sinkNode _ ((chainNodes_getElem_task L hlt).symm.trans hv)
    · have hiEq : i = L.length := by omega
      subst hiEq
      have htk := chainNodes_getElem_task L (k := L.length - 1) (by omega)
      have hidx : L.length - 1 + 1 = L.length := by omega
      simp only [hidx] at htk; rw [← hu, htk, List.getLast_eq_getElem]
  · rw [h, List.getLast_eq_getElem]
    have htk := chainNodes_getElem_task L (k := L.length - 1) (by omega)
    have hidx : L.length - 1 + 1 = L.length := by omega
    simpa [hidx] using htk

/-- Consecutive occurrence in `L` characterized by list indexing. -/
theorem isChainArc_inr_inr_iff_getElem {J : Type*} {L : List J} {a b : J} :
    IsChainArc L (Sum.inr a) (Sum.inr b) ↔
      ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = a ∧ L[i + 1] = b := by
  rw [isChainArc_iff_getElem]
  refine ⟨fun ⟨i, hi, hu, hv⟩ ↦ ?_, fun ⟨i, hi, ha, hb⟩ ↦
    ⟨i + 1, by simp; omega, by rw [chainNodes_getElem_task L (by omega), ha],
      by rw [chainNodes_getElem_task L hi, hb]⟩⟩
  rw [length_chainNodes] at hi
  cases i with
  | zero => exact (sourceNode_ne_inr a hu).elim
  | succ k =>
    by_cases hk : k + 1 < L.length
    · refine ⟨k, hk, Sum.inr.inj ((chainNodes_getElem_task L (by omega)).symm.trans hu),
        Sum.inr.inj ((chainNodes_getElem_task L hk).symm.trans hv)⟩
    · have hkEq : k + 1 = L.length := by omega
      have hsnk := chainNodes_getElem_last L
      have hidx : k + 1 + 1 = L.length + 1 := by omega
      simp only [hidx] at hv; exact (sinkNode_ne_inr b (hsnk.symm.trans hv)).elim

/-- Two task nodes are connected by a chain arc in `L` iff they occur consecutively in `L`. -/
theorem isChainArc_inr_inr_iff {J : Type*} {L : List J} {a b : J} :
    IsChainArc L (Sum.inr a) (Sum.inr b) ↔ ∃ l₁ l₂ : List J, L = l₁ ++ [a, b] ++ l₂ := by
  rw [isChainArc_inr_inr_iff_getElem]
  refine ⟨fun ⟨i, hi, ha, hb⟩ ↦ ⟨L.take i, L.drop (i + 2), ?_⟩,
    fun ⟨l₁, l₂, h⟩ ↦ ⟨l₁.length, by rw [h]; simp, by simp [h, List.append_assoc],
      by simp [h, List.append_assoc]⟩⟩
  have h1 := (List.take_succ_eq_append_getElem (l := L) (i := i) (by omega)).symm
  have h2 := (List.take_succ_eq_append_getElem (l := L) (i := i + 1) hi).symm
  rw [← ha, ← hb]
  calc L = L.take (i + 2) ++ L.drop (i + 2) := (List.take_append_drop (i + 2) L).symm
    _ = (L.take (i + 1) ++ [L[i + 1]]) ++ L.drop (i + 2) := by rw [h2]
    _ = ((L.take i ++ [L[i]]) ++ [L[i + 1]]) ++ L.drop (i + 2) := by rw [h1]
    _ = L.take i ++ [L[i], L[i + 1]] ++ L.drop (i + 2) := by simp [List.append_assoc]

/-- Every task-to-task chain arc in `L` induces precedence in `L`. -/
theorem Precedes.of_isChainArc {J : Type*} {L : List J} {a b : J}
    (h : IsChainArc L (Sum.inr a) (Sum.inr b)) : Precedes L a b := by
  obtain ⟨l₁, l₂, rfl⟩ := isChainArc_inr_inr_iff.mp h
  exact ⟨l₁, [], l₂, by simp [List.append_assoc]⟩

lemma IsChainArc.mem_left {J : Type*} {L : List J} {u v : Bool ⊕ J}
    (h : IsChainArc L u v) : u ∈ chainNodes L := by rcases h with ⟨p, q, heq⟩; rw [heq]; simp

lemma IsChainArc.mem_right {J : Type*} {L : List J} {u v : Bool ⊕ J}
    (h : IsChainArc L u v) : v ∈ chainNodes L := by rcases h with ⟨p, q, heq⟩; rw [heq]; simp

lemma not_isChainArc_self {J : Type*} {L : List J} (hL : L.Nodup) (u : Bool ⊕ J) :
    ¬ IsChainArc L u u := by
  rw [isChainArc_iff_getElem]; rintro ⟨i, hi, hu, hv⟩
  have := (List.Nodup.getElem_inj_iff (nodup_chainNodes hL)).mp (hu.trans hv.symm); omega

lemma IsChainArc.right_unique {J : Type*} {L : List J} (hL : L.Nodup) {u v₁ v₂ : Bool ⊕ J}
    (h1 : IsChainArc L u v₁) (h2 : IsChainArc L u v₂) : v₁ = v₂ := by
  obtain ⟨i₁, hi₁, hu₁, hv₁⟩ := isChainArc_iff_getElem.mp h1
  obtain ⟨i₂, hi₂, hu₂, hv₂⟩ := isChainArc_iff_getElem.mp h2
  have hidx := (List.Nodup.getElem_inj_iff (nodup_chainNodes hL)).mp (hu₁.trans hu₂.symm)
  subst hidx; exact hv₁.symm.trans hv₂

lemma IsChainArc.left_unique {J : Type*} {L : List J} (hL : L.Nodup) {u₁ u₂ v : Bool ⊕ J}
    (h1 : IsChainArc L u₁ v) (h2 : IsChainArc L u₂ v) : u₁ = u₂ := by
  obtain ⟨i₁, hi₁, hu₁, hv₁⟩ := isChainArc_iff_getElem.mp h1
  obtain ⟨i₂, hi₂, hu₂, hv₂⟩ := isChainArc_iff_getElem.mp h2
  have hidx : i₁ = i₂ := by
    have := (List.Nodup.getElem_inj_iff (nodup_chainNodes hL)).mp (hv₁.trans hv₂.symm); omega
  subst hidx; exact hu₁.symm.trans hu₂

/-- Binary task-selection indicator `xOfChain L j`: `1` if `j ∈ L` and `0` otherwise. -/
noncomputable def xOfChain {J : Type*} (L : List J) (j : J) : ℝ :=
  @ite ℝ (j ∈ L) (Classical.propDecidable _) 1 0

lemma xOfChain_def {J : Type*} (L : List J) (j : J) :
    xOfChain L j = @ite ℝ (j ∈ L) (Classical.propDecidable _) 1 0 := rfl

lemma isBinary_xOfChain {J : Type*} (L : List J) (j : J) : IsBinary (xOfChain L j) :=
  @isBinary_ite (j ∈ L) (Classical.propDecidable _)

@[simp, grind =] lemma xOfChain_eq_one_iff {J : Type*} {L : List J} {j : J} :
    xOfChain L j = 1 ↔ j ∈ L := by rw [xOfChain_def]; split_ifs with h <;> simp [h]

@[simp, grind =] lemma xOfChain_eq_zero_iff {J : Type*} {L : List J} {j : J} :
    xOfChain L j = 0 ↔ j ∉ L := by rw [xOfChain_def]; split_ifs with h <;> simp [h]

/-- Binary immediate-precedence arc flow `yOfChain L u v`: `1` if `IsChainArc L u v` else `0`. -/
noncomputable def yOfChain {J : Type*} (L : List J) (u v : Bool ⊕ J) : ℝ :=
  @ite ℝ (IsChainArc L u v) (Classical.propDecidable _) 1 0

lemma yOfChain_def {J : Type*} (L : List J) (u v : Bool ⊕ J) :
    yOfChain L u v = @ite ℝ (IsChainArc L u v) (Classical.propDecidable _) 1 0 := rfl

lemma isBinary_yOfChain {J : Type*} (L : List J) (u v : Bool ⊕ J) :
    IsBinary (yOfChain L u v) := @isBinary_ite (IsChainArc L u v) (Classical.propDecidable _)

@[simp, grind =] lemma yOfChain_eq_one_iff {J : Type*} {L : List J} {u v : Bool ⊕ J} :
    yOfChain L u v = 1 ↔ IsChainArc L u v := by
  rw [yOfChain_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun ha ↦ (h ha).elim⟩

@[simp, grind =] lemma yOfChain_eq_zero_iff {J : Type*} {L : List J} {u v : Bool ⊕ J} :
    yOfChain L u v = 0 ↔ ¬ IsChainArc L u v := by
  rw [yOfChain_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hna ↦ (hna h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Converse construction mapping a task chain `L : List J` to `(xOfChain L, yOfChain L)`. -/
noncomputable def chainToFlow {J : Type*} (L : List J) :
    (J → ℝ) × ((Bool ⊕ J) → (Bool ⊕ J) → ℝ) := (xOfChain L, yOfChain L)

lemma chainToFlow_def {J : Type*} (L : List J) :
    chainToFlow L = (xOfChain L, yOfChain L) := rfl

@[simp, grind =] lemma chainToFlow_fst {J : Type*} (L : List J) :
    (chainToFlow L).1 = xOfChain L := rfl

@[simp, grind =] lemma chainToFlow_snd {J : Type*} (L : List J) :
    (chainToFlow L).2 = yOfChain L := rfl

private lemma sum_yOfChain_eq_one_of_out {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup)
    {u v : Bool ⊕ J} (harc : IsChainArc L u v) : ∑ w : Bool ⊕ J, yOfChain L u w = 1 :=
  (sum_binary_eq_one_iff Finset.univ (fun w _ ↦ isBinary_yOfChain L u w)).mpr
    ⟨v, Finset.mem_univ _, yOfChain_eq_one_iff.mpr harc,
      fun _ _ hne ↦ yOfChain_eq_zero_iff.mpr fun h ↦ hne (harc.right_unique hL h).symm⟩

private lemma sum_yOfChain_eq_one_of_in {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup)
    {u v : Bool ⊕ J} (harc : IsChainArc L u v) : ∑ w : Bool ⊕ J, yOfChain L w v = 1 :=
  (sum_binary_eq_one_iff Finset.univ (fun w _ ↦ isBinary_yOfChain L w v)).mpr
    ⟨u, Finset.mem_univ _, yOfChain_eq_one_iff.mpr harc,
      fun _ _ hne ↦ yOfChain_eq_zero_iff.mpr fun h ↦ hne (harc.left_unique hL h).symm⟩

/-- For any duplicate-free task chain `L`, `(xOfChain L, yOfChain L)` satisfies
`IsImmediateFlow`. -/
theorem isImmediateFlow_xOfChain_yOfChain {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup) :
    IsImmediateFlow (xOfChain L) (yOfChain L) := by
  refine ⟨fun u ↦ yOfChain_eq_zero_iff.mpr (not_isChainArc_self hL u),
    fun u ↦ yOfChain_eq_zero_iff.mpr (not_isChainArc_sourceNode_right L u),
    fun v ↦ yOfChain_eq_zero_iff.mpr (not_isChainArc_sinkNode_left L v), ?_, ?_, fun j ↦ ?_⟩
  · exact sum_yOfChain_eq_one_of_out hL
      (isChainArc_iff_getElem.mpr ⟨0, by simp, chainNodes_getElem_zero L, rfl⟩)
  · exact sum_yOfChain_eq_one_of_in hL
      (isChainArc_iff_getElem.mpr ⟨L.length, by simp, rfl, chainNodes_getElem_last L⟩)
  · by_cases hj : j ∈ L
    · rw [xOfChain_eq_one_iff.mpr hj]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
      exact ⟨sum_yOfChain_eq_one_of_out hL
          (isChainArc_iff_getElem.mpr ⟨i + 1, by simp; omega, chainNodes_getElem_task L hi, rfl⟩),
        sum_yOfChain_eq_one_of_in hL
          (isChainArc_iff_getElem.mpr ⟨i, by simp; omega, rfl, chainNodes_getElem_task L hi⟩)⟩
    · rw [xOfChain_eq_zero_iff.mpr hj]
      exact ⟨Finset.sum_eq_zero fun v _ ↦ yOfChain_eq_zero_iff.mpr fun h ↦
          hj (mem_chainNodes_inr.mp h.mem_left),
        Finset.sum_eq_zero fun u _ ↦ yOfChain_eq_zero_iff.mpr fun h ↦
          hj (mem_chainNodes_inr.mp h.mem_right)⟩

/-- Converse construction theorem: for every duplicate-free task chain `L`, `chainToFlow L`
yields binary `(x, y)` satisfying `IsImmediateFlow`. -/
theorem isImmediateFlow_chainToFlow {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup) :
    (∀ j : J, IsBinary ((chainToFlow L).1 j)) ∧
    (∀ u v : Bool ⊕ J, IsBinary ((chainToFlow L).2 u v)) ∧
    IsImmediateFlow (chainToFlow L).1 (chainToFlow L).2 :=
  ⟨isBinary_xOfChain L, isBinary_yOfChain L, isImmediateFlow_xOfChain_yOfChain hL⟩

section AcyclicExtraction

variable {J : Type*} [Fintype J] {x : J → ℝ} {y : (Bool ⊕ J) → (Bool ⊕ J) → ℝ}
  {t : J → ℝ} {δ : J → J → ℝ}

private noncomputable def timeCut (t : J → ℝ) (τ : ℝ) : Finset (Bool ⊕ J) :=
  @Finset.filter (Bool ⊕ J)
    (fun u ↦ u = sourceNode ∨ ∃ j : J, u = Sum.inr j ∧ t j < τ)
    (Classical.decPred _) Finset.univ

private lemma sourceNode_mem_timeCut (t : J → ℝ) (τ : ℝ) : sourceNode ∈ timeCut t τ := by
  simp [timeCut]

private lemma sinkNode_notMem_timeCut (t : J → ℝ) (τ : ℝ) : sinkNode ∉ timeCut t τ := by
  simp [timeCut]

private lemma inr_mem_timeCut_iff (t : J → ℝ) (τ : ℝ) (j : J) :
    Sum.inr j ∈ timeCut t τ ↔ t j < τ := by simp [timeCut]

private lemma backward_arc_eq_zero_of_acyclic (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j')
    (τ : ℝ) {w u : Bool ⊕ J} (hw : w ∉ timeCut t τ) (hu : u ∈ timeCut t τ) : y w u = 0 := by
  rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
  · exact hflow.in_sourceNode_eq_zero w
  · exact (sinkNode_notMem_timeCut t τ hu).elim
  · have htj : t j < τ := (inr_mem_timeCut_iff t τ j).mp hu
    rcases eq_sourceNode_or_sinkNode_or_inr w with rfl | rfl | ⟨j', rfl⟩
    · exact (hw (sourceNode_mem_timeCut t τ)).elim
    · exact hflow.out_sinkNode_eq_zero (Sum.inr j)
    · have htj' : τ ≤ t j' := not_lt.mp fun hlt ↦ hw ((inr_mem_timeCut_iff t τ j').mpr hlt)
      have hne : j' ≠ j := fun hEq ↦ by linarith [hEq ▸ htj']
      exact (hy (Sum.inr j') (Sum.inr j)).eq_zero_of_ne_one fun h1 ↦ by
        linarith [ht j' j hne h1, hδ j' j hne]

private lemma timeCut_outflow_eq_one [DecidableEq J] (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j') (τ : ℝ) :
    ∑ u ∈ timeCut t τ, ∑ v ∈ (timeCut t τ)ᶜ, y u v = 1 := by
  have hnet := hflow.cut_net_flow (timeCut t τ)
    (sourceNode_mem_timeCut t τ) (sinkNode_notMem_timeCut t τ)
  have hback : ∑ w ∈ (timeCut t τ)ᶜ, ∑ u ∈ timeCut t τ, y w u = 0 :=
    Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun u hu ↦
      backward_arc_eq_zero_of_acyclic hy hflow hδ ht τ (Finset.mem_compl.mp hw) hu
  linarith

private lemma task_inflow_from_timeCut (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j')
    {j₀ : J} {τ : ℝ} (hτ : t j₀ = τ) : x j₀ = ∑ u ∈ timeCut t τ, y u (Sum.inr j₀) := by
  classical
  rw [← hflow.sum_in_task j₀, ← Finset.sum_add_sum_compl (timeCut t τ)]
  have hzero : ∑ u ∈ (timeCut t τ)ᶜ, y u (Sum.inr j₀) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hnot : u ∉ timeCut t τ := Finset.mem_compl.mp hu
    rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j', rfl⟩
    · exact (hnot (sourceNode_mem_timeCut t τ)).elim
    · exact hflow.out_sinkNode_eq_zero (Sum.inr j₀)
    · by_cases hEq : j' = j₀
      · subst hEq; exact hflow.self_eq_zero (Sum.inr j')
      · have htj' : τ ≤ t j' := not_lt.mp fun hlt ↦ hnot ((inr_mem_timeCut_iff t τ j').mpr hlt)
        exact (hy (Sum.inr j') (Sum.inr j₀)).eq_zero_of_ne_one fun h1 ↦ by
          linarith [ht j' j₀ hEq h1, hδ j' j₀ hEq]
  rw [hzero, add_zero]

/-- Acyclic timing automatically forces every task-selection variable `x j` of a binary immediate
flow to be binary (`0` or `1`), without assuming `x j ≤ 1`. -/
theorem IsImmediateFlow.isBinary_x_of_acyclic (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j')
    (j : J) : IsBinary (x j) := by
  classical
  refine hflow.isBinary_x_of_le_one hy (fun j₀ ↦ ?_) j
  rw [task_inflow_from_timeCut hy hflow hδ ht rfl]
  have hmem : Sum.inr j₀ ∈ (timeCut t (t j₀))ᶜ := by
    rw [Finset.mem_compl, inr_mem_timeCut_iff]; exact lt_irrefl _
  calc ∑ u ∈ timeCut t (t j₀), y u (Sum.inr j₀)
      ≤ ∑ v ∈ (timeCut t (t j₀))ᶜ, ∑ u ∈ timeCut t (t j₀), y u v :=
        Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun u _ ↦ (hy u v).nonneg) hmem
    _ = ∑ u ∈ timeCut t (t j₀), ∑ v ∈ (timeCut t (t j₀))ᶜ, y u v := Finset.sum_comm
    _ = 1 := timeCut_outflow_eq_one hy hflow hδ ht (t j₀)

private lemma injOn_time_selected (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j')
    {j₁ j₂ : J} (h1 : x j₁ = 1) (h2 : x j₂ = 1) (heq : t j₁ = t j₂) : j₁ = j₂ := by
  classical
  by_contra hne
  let s := timeCut t (t j₁)
  have hsub : ({Sum.inr j₁, Sum.inr j₂} : Finset (Bool ⊕ J)) ⊆ sᶜ := by
    intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
    · rw [Finset.mem_compl, inr_mem_timeCut_iff]; exact lt_irrefl _
    · rw [Finset.mem_singleton.mp hv', Finset.mem_compl, inr_mem_timeCut_iff, ← heq]
      exact lt_irrefl _
  have hpair := Finset.sum_pair (f := fun v ↦ ∑ u ∈ s, y u v) (fun h ↦ hne (Sum.inr.inj h))
  have hsum_le : (∑ u ∈ s, y u (Sum.inr j₁)) + (∑ u ∈ s, y u (Sum.inr j₂)) ≤
      ∑ v ∈ sᶜ, ∑ u ∈ s, y u v :=
    hpair ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ ↦ Finset.sum_nonneg fun u _ ↦ (hy u v).nonneg)
  have hcut : ∑ v ∈ sᶜ, ∑ u ∈ s, y u v = 1 := by
    rw [Finset.sum_comm]; exact timeCut_outflow_eq_one hy hflow hδ ht (t j₁)
  have hx1 := task_inflow_from_timeCut hy hflow hδ ht (j₀ := j₁) rfl
  have hx2 := task_inflow_from_timeCut hy hflow hδ ht (j₀ := j₂) heq.symm
  linarith

private lemma chain_step_arcs (hy : ∀ u v, IsBinary (y u v)) (hflow : IsImmediateFlow x y)
    (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j')
    {L : List J} (hLnodup : L.Nodup) (hLmem : ∀ j : J, j ∈ L ↔ x j = 1)
    (hLstrict : L.Pairwise (fun a b ↦ t a < t b)) :
    ∀ r : ℕ, (hr : r < L.length) →
      (r = 0 → y sourceNode (Sum.inr L[r]) = 1) ∧
      (∀ (r' : ℕ) (_ : r' < L.length), r = r' + 1 → y (Sum.inr L[r']) (Sum.inr L[r]) = 1) := by
  have hxbin := hflow.isBinary_x_of_acyclic hy hδ ht
  intro r; induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hcutIn : ∑ u ∈ timeCut t (t L[r]), y u (Sum.inr L[r]) = 1 := by
      rw [← task_inflow_from_timeCut hy hflow hδ ht rfl, (hLmem _).mp (List.getElem_mem hr)]
    obtain ⟨u, huCut, hu1, _⟩ := (sum_binary_eq_one_iff (timeCut t (t L[r]))
      (fun u _ ↦ hy u (Sum.inr L[r]))).mp hcutIn
    have huCase : (r = 0 ∧ u = sourceNode) ∨
        (∃ (r' : ℕ) (_ : r' < L.length), r = r' + 1 ∧ u = Sum.inr L[r']) := by
      rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
      · cases r with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ r' =>
          exfalso; have h0 := (ih 0 (Nat.zero_lt_succ r') (by omega)).1 rfl
          obtain ⟨_, _, huniq⟩ := hflow.existsUnique_out_sourceNode hy
          have := (List.Nodup.getElem_inj_iff hLnodup).mp
            (Sum.inr.inj ((huniq _ hu1).trans (huniq _ h0).symm)); omega
      · exact (sinkNode_notMem_timeCut t (t L[r]) huCut).elim
      · have htj : t j < t L[r] := (inr_mem_timeCut_iff t (t L[r]) j).mp huCut
        have hxj : x j = 1 := (hxbin j).eq_one_of_ne_zero fun h0 ↦ by
          linarith [hflow.out_eq_zero_of_x_eq_zero hy h0 (Sum.inr L[r])]
        obtain ⟨i, hi, hij⟩ := List.getElem_of_mem ((hLmem j).mpr hxj); subst hij
        have hir : i < r := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hri
          · exact lt_irrefl _ htj
          · exact lt_asymm htj (List.pairwise_iff_getElem.mp hLstrict r i hr hi hri)
        cases r with
        | zero => omega
        | succ r' =>
          by_cases hlt : i < r'
          · exfalso; have hnext := (ih (i + 1) (by omega) (by omega)).2 i hi rfl
            obtain ⟨_, _, huniq⟩ := hflow.existsUnique_out_task hy hxj
            have := (List.Nodup.getElem_inj_iff hLnodup).mp
              (Sum.inr.inj ((huniq _ hu1).trans (huniq _ hnext).symm)); omega
          · have hiEq : i = r' := by omega
            subst hiEq; exact Or.inr ⟨i, hi, rfl, rfl⟩
    refine ⟨fun hr0 ↦ ?_, fun r' _ hrEq ↦ ?_⟩
    · rcases huCase with ⟨_, rfl⟩ | ⟨_, _, hEq, _⟩ <;> [exact hu1; omega]
    · rcases huCase with ⟨hr0, _⟩ | ⟨r'', _, hEq, rfl⟩
      · omega
      · have hrr : r'' = r' := by omega
        subst hrr; exact hu1

private lemma chain_sink_arc (hy : ∀ u v, IsBinary (y u v)) (hflow : IsImmediateFlow x y)
    (hxbin : ∀ j : J, IsBinary (x j)) {L : List J} (hLmem : ∀ j : J, j ∈ L ↔ x j = 1)
    (hstep : ∀ r : ℕ, (hr : r < L.length) →
      (r = 0 → y sourceNode (Sum.inr L[r]) = 1) ∧
      (∀ (r' : ℕ) (_ : r' < L.length), r = r' + 1 → y (Sum.inr L[r']) (Sum.inr L[r]) = 1)) :
    y ((chainNodes L)[L.length]'(by simp)) sinkNode = 1 := by
  obtain ⟨u, hu1, _⟩ := hflow.existsUnique_in_sinkNode hy
  by_cases hnil : L = []
  · subst hnil
    rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
    · exact hu1
    · linarith [hflow.self_eq_zero sinkNode]
    · have hxj0 : x j = 0 := (hxbin j).eq_zero_of_ne_one fun h1 ↦ by
        have := (hLmem j).mpr h1; simp at this
      linarith [hflow.out_eq_zero_of_x_eq_zero hy hxj0 sinkNode]
  · have hpos : 0 < L.length := List.length_pos_of_ne_nil hnil
    have hsrc0 := (hstep 0 hpos).1 rfl
    rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
    · obtain ⟨_, _, huniq⟩ := hflow.existsUnique_out_sourceNode hy
      exact (sinkNode_ne_inr _ ((huniq _ hu1).trans (huniq _ hsrc0).symm)).elim
    · linarith [hflow.self_eq_zero sinkNode]
    · have hxj : x j = 1 := (hxbin j).eq_one_of_ne_zero fun h0 ↦ by
        linarith [hflow.out_eq_zero_of_x_eq_zero hy h0 sinkNode]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hLmem j).mpr hxj)
      by_cases hlast : i + 1 < L.length
      · have hnext := (hstep (i + 1) hlast).2 i hi rfl
        obtain ⟨_, _, huniq⟩ := hflow.existsUnique_out_task hy hxj
        exact (sinkNode_ne_inr _ ((huniq _ hu1).trans (huniq _ hnext).symm)).elim
      · have htk := chainNodes_getElem_task L hi
        have hidx : i + 1 = L.length := by omega
        have h1 : y ((chainNodes L)[i + 1]'(by simp; omega)) sinkNode = 1 := htk.symm ▸ hu1
        simpa [hidx] using h1

/-- Single-Chain Path Extraction Theorem (canonical `chainToFlow` form): any binary immediate flow
admitting strict timing separation coincides with `chainToFlow L` for a duplicate-free task chain
`L` ordered by strictly increasing start times `t`. -/
theorem IsImmediateFlow.exists_chainToFlow (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j') :
    ∃ L : List J, L.Nodup ∧ (x, y) = chainToFlow L ∧ L.Pairwise (fun a b ↦ t a < t b) := by
  classical
  let A : Finset J := Finset.univ.filter (fun j ↦ x j = 1)
  let L : List J := eddSort t A.toList
  have hLnodup : L.Nodup := nodup_eddSort_iff.mpr A.nodup_toList
  have hLmem : ∀ j : J, j ∈ L ↔ x j = 1 := fun j ↦ by simp [L, A]
  have hxbin := hflow.isBinary_x_of_acyclic hy hδ ht
  have hxEq : x = xOfChain L := funext fun j ↦ by
    rcases hxbin j with h0 | h1
    · rw [h0]; symm; rw [xOfChain_eq_zero_iff, hLmem]; linarith
    · rw [h1]; symm; exact xOfChain_eq_one_iff.mpr ((hLmem j).mpr h1)
  have hLstrict : L.Pairwise (fun a b ↦ t a < t b) := by
    have hedd := isEDD_eddSort t A.toList
    refine List.pairwise_iff_getElem.mpr fun i k hi hk hik ↦ lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hedd i k hi hk hik) fun hteq ↦
      Nat.ne_of_lt hik ((List.Nodup.getElem_inj_iff hLnodup).mp
        (injOn_time_selected hy hflow hδ ht ((hLmem _).mp (List.getElem_mem hi))
          ((hLmem _).mp (List.getElem_mem hk)) hteq))
  have hstep := chain_step_arcs hy hflow hδ ht hLnodup hLmem hLstrict
  have hsink := chain_sink_arc hy hflow hxbin hLmem hstep
  have harc_one : ∀ u v : Bool ⊕ J, IsChainArc L u v → y u v = 1 := by
    intro u v harc
    obtain ⟨i, hi, rfl, rfl⟩ := isChainArc_iff_getElem.mp harc
    rw [length_chainNodes] at hi
    by_cases hlast : i = L.length
    · subst hlast; rw [chainNodes_getElem_last L]; exact hsink
    · cases i with
      | zero =>
        rw [chainNodes_getElem_zero, chainNodes_getElem_task L (k := 0) (by omega)]
        exact (hstep 0 (by omega)).1 rfl
      | succ k =>
        rw [chainNodes_getElem_task L (k := k) (by omega),
          chainNodes_getElem_task L (k := k + 1) (by omega)]
        exact (hstep (k + 1) (by omega)).2 k (by omega) rfl
  have hyEq : y = yOfChain L := by
    funext u v
    by_cases harc : IsChainArc L u v
    · rw [harc_one u v harc, yOfChain_eq_one_iff.mpr harc]
    · rw [yOfChain_eq_zero_iff.mpr harc]
      rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨a, rfl⟩
      · have hv₀ : IsChainArc L sourceNode ((chainNodes L)[1]'(by simp)) :=
          isChainArc_iff_getElem.mpr ⟨0, by simp, chainNodes_getElem_zero L, rfl⟩
        obtain ⟨_, _, huniq⟩ := hflow.existsUnique_out_sourceNode hy
        exact (hy sourceNode v).eq_zero_of_ne_one fun h1 ↦
          harc (((huniq _ h1).trans (huniq _ (harc_one _ _ hv₀)).symm) ▸ hv₀)
      · exact hflow.out_sinkNode_eq_zero v
      · by_cases ha : a ∈ L
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          have hv₀ : IsChainArc L (Sum.inr L[i]) ((chainNodes L)[i + 2]'(by simp; omega)) :=
            isChainArc_iff_getElem.mpr ⟨i + 1, by simp; omega, chainNodes_getElem_task L hi, rfl⟩
          obtain ⟨_, _, huniq⟩ := hflow.existsUnique_out_task hy ((hLmem _).mp ha)
          exact (hy (Sum.inr L[i]) v).eq_zero_of_ne_one fun h1 ↦
            harc (((huniq _ h1).trans (huniq _ (harc_one _ _ hv₀)).symm) ▸ hv₀)
        · exact hflow.out_eq_zero_of_x_eq_zero hy
            ((hxbin a).eq_zero_of_ne_one fun h1 ↦ ha ((hLmem a).mpr h1)) v
  exact ⟨L, hLnodup, Prod.ext hxEq hyEq, hLstrict⟩

/-- Single-Chain Path Extraction Theorem (explicit arc-by-arc form): under binary arc flows,
`IsImmediateFlow x y`, and strict timing separation, there exists a duplicate-free task chain `L`
whose elements are exactly `{j | x j = 1}`, with `y = 1` on `sourceNode → head` (or
`sourceNode → sinkNode` if `L = []`), consecutive task pairs of `L`, and `last → sinkNode`, and
`y = 0` on every other pair of nodes. -/
theorem IsImmediateFlow.exists_chain (hy : ∀ u v, IsBinary (y u v))
    (hflow : IsImmediateFlow x y) (hδ : ∀ j j', j ≠ j' → 0 < δ j j')
    (ht : ∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j') :
    ∃ L : List J, L.Nodup ∧
      (∀ j : J, j ∈ L ↔ x j = 1) ∧
      (∀ u v : Bool ⊕ J, y u v = yOfChain L u v) ∧
      (match L with
        | [] => y sourceNode sinkNode = 1
        | j :: _ => y sourceNode (Sum.inr j) = 1) ∧
      (∀ (hL : L ≠ []), y (Sum.inr (L.getLast hL)) sinkNode = 1) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), y (Sum.inr L[i]) (Sum.inr L[i + 1]) = 1) ∧
      (∀ u v : Bool ⊕ J, ¬ IsChainArc L u v → y u v = 0) := by
  obtain ⟨L, hnodup, hEq, _⟩ := hflow.exists_chainToFlow hy hδ ht
  have hxEq : x = xOfChain L := congrArg Prod.fst hEq
  have hyEq : y = yOfChain L := congrArg Prod.snd hEq
  refine ⟨L, hnodup, fun j ↦ by rw [hxEq, xOfChain_eq_one_iff], fun u v ↦ by rw [hyEq], ?_, ?_,
    ?_, fun u v hnot ↦ by rw [hyEq, yOfChain_eq_zero_iff.mpr hnot]⟩
  · cases L with
    | nil => dsimp only; rw [hyEq, yOfChain_eq_one_iff, isChainArc_nil_iff]; exact ⟨rfl, rfl⟩
    | cons j js => dsimp only; rw [hyEq, yOfChain_eq_one_iff, isChainArc_sourceNode_cons_iff]
  · intro hL; rw [hyEq, yOfChain_eq_one_iff, isChainArc_sinkNode_iff_of_ne_nil hL]
  · intro i hi; rw [hyEq, yOfChain_eq_one_iff, isChainArc_inr_inr_iff_getElem]
    exact ⟨i, hi, rfl, rfl⟩

end AcyclicExtraction
end ChainFlows

/-! ### General-precedence disjunctive sequencing -/

section GeneralPrecedence

variable {J : Type*}

/-- Unconditional general-precedence sequencing: `y j j' + y j' j = 1` for all `j ≠ j'`. -/
def IsUncondGeneralPrec (y : J → J → ℝ) : Prop :=
  ∀ j j' : J, j ≠ j' → y j j' + y j' j = 1

lemma isUncondGeneralPrec_def (y : J → J → ℝ) :
    IsUncondGeneralPrec y = (∀ j j' : J, j ≠ j' → y j j' + y j' j = 1) := rfl

@[simp, grind =] lemma isUncondGeneralPrec_iff {y : J → J → ℝ} :
    IsUncondGeneralPrec y ↔ ∀ j j' : J, j ≠ j' → y j j' + y j' j = 1 := Iff.rfl

/-- Tight (bilinear) general-precedence sequencing: `y j j' + y j' j = x j * x j'` for `j ≠ j'`. -/
def IsTightGeneralPrec (x : J → ℝ) (y : J → J → ℝ) : Prop :=
  ∀ j j' : J, j ≠ j' → y j j' + y j' j = x j * x j'

lemma isTightGeneralPrec_def (x : J → ℝ) (y : J → J → ℝ) :
    IsTightGeneralPrec x y = (∀ j j' : J, j ≠ j' → y j j' + y j' j = x j * x j') := rfl

@[simp, grind =] lemma isTightGeneralPrec_iff {x : J → ℝ} {y : J → J → ℝ} :
    IsTightGeneralPrec x y ↔ ∀ j j' : J, j ≠ j' → y j j' + y j' j = x j * x j' := Iff.rfl

/-- McCormick–Fortet linearized tight general-precedence sequencing for distinct tasks `j ≠ j'`:
`y j j' + y j' j ≤ x j`, `y j j' + y j' j ≤ x j'`, and `x j + x j' - 1 ≤ y j j' + y j' j`. -/
def IsTightGeneralPrecLinear (x : J → ℝ) (y : J → J → ℝ) : Prop :=
  ∀ j j' : J, j ≠ j' →
    y j j' + y j' j ≤ x j ∧ y j j' + y j' j ≤ x j' ∧ x j + x j' - 1 ≤ y j j' + y j' j

lemma isTightGeneralPrecLinear_def (x : J → ℝ) (y : J → J → ℝ) :
    IsTightGeneralPrecLinear x y =
      (∀ j j' : J, j ≠ j' →
        y j j' + y j' j ≤ x j ∧ y j j' + y j' j ≤ x j' ∧ x j + x j' - 1 ≤ y j j' + y j' j) := rfl

@[simp, grind =] lemma isTightGeneralPrecLinear_iff {x : J → ℝ} {y : J → J → ℝ} :
    IsTightGeneralPrecLinear x y ↔
      ∀ j j' : J, j ≠ j' →
        y j j' + y j' j ≤ x j ∧ y j j' + y j' j ≤ x j' ∧ x j + x j' - 1 ≤ y j j' + y j' j :=
  Iff.rfl

/-- When `x ≡ 1`, tight general precedence collapses to unconditional general precedence. -/
theorem isTightGeneralPrec_one_iff {y : J → J → ℝ} :
    IsTightGeneralPrec (fun _ ↦ 1) y ↔ IsUncondGeneralPrec y := by simp

/-- Exact binary equivalence (sharp nonnegative form): for binary `x` and nonnegative `y` on
distinct pairs, `IsTightGeneralPrecLinear x y ↔ IsTightGeneralPrec x y`. -/
theorem isTightGeneralPrecLinear_iff_isTightGeneralPrec_of_nonneg {x : J → ℝ} {y : J → J → ℝ}
    (hx : ∀ j : J, IsBinary (x j)) (hy : ∀ j j' : J, j ≠ j' → 0 ≤ y j j') :
    IsTightGeneralPrecLinear x y ↔ IsTightGeneralPrec x y := by
  simp only [isTightGeneralPrecLinear_iff, isTightGeneralPrec_iff]
  refine forall_congr' fun j ↦ forall_congr' fun j' ↦ imp_congr_right fun hne ↦ ?_
  have hy1 := hy j j' hne; have hy2 := hy j' j hne.symm
  rcases hx j with hxj | hxj <;> rcases hx j' with hxj' | hxj' <;> rw [hxj, hxj']
  · exact ⟨fun ⟨h1, _, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, _, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨_, h2, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, _, h3⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Exact binary equivalence: for binary `x` and binary `y`, `IsTightGeneralPrecLinear x y` holds
if and only if `IsTightGeneralPrec x y` holds. -/
theorem isTightGeneralPrecLinear_iff_isTightGeneralPrec {x : J → ℝ} {y : J → J → ℝ}
    (hx : ∀ j : J, IsBinary (x j)) (hy : ∀ j j' : J, IsBinary (y j j')) :
    IsTightGeneralPrecLinear x y ↔ IsTightGeneralPrec x y :=
  isTightGeneralPrecLinear_iff_isTightGeneralPrec_of_nonneg hx (fun j j' _ ↦ (hy j j').nonneg)

/-- LP relaxation tightening: under `x j ≤ 1`, `IsTightGeneralPrecLinear x y` enforces
`y j j' + y j' j ≤ 1` for every distinct pair `j ≠ j'`. -/
theorem IsTightGeneralPrecLinear.add_le_one {x : J → ℝ} {y : J → J → ℝ}
    (h : IsTightGeneralPrecLinear x y) (hx : ∀ j : J, x j ≤ 1) {j j' : J} (hne : j ≠ j') :
    y j j' + y j' j ≤ 1 := (h j j' hne).1.trans (hx j)

/-- LP relaxation zero-forcing: under `0 ≤ y`, `IsTightGeneralPrecLinear x y` forces
`y j j' = 0 ∧ y j' j = 0` whenever `x j = 0 ∨ x j' = 0`. -/
theorem IsTightGeneralPrecLinear.eq_zero_of_x_eq_zero {x : J → ℝ} {y : J → J → ℝ}
    (h : IsTightGeneralPrecLinear x y) (hy : ∀ a b : J, 0 ≤ y a b) {j j' : J} (hne : j ≠ j')
    (hzero : x j = 0 ∨ x j' = 0) : y j j' = 0 ∧ y j' j = 0 := by
  obtain ⟨h1, h2, _⟩ := h j j' hne
  have hy1 := hy j j'; have hy2 := hy j' j
  rcases hzero with hxj | hxj' <;> exact ⟨by linarith, by linarith⟩

/-- General-precedence indicator induced by `L`: `1` if `Precedes L j j'` else `0`. -/
noncomputable def chainGeneralPrec (L : List J) (j j' : J) : ℝ :=
  @ite ℝ (Precedes L j j') (Classical.propDecidable _) 1 0

lemma chainGeneralPrec_def (L : List J) (j j' : J) :
    chainGeneralPrec L j j' = @ite ℝ (Precedes L j j') (Classical.propDecidable _) 1 0 := rfl

lemma isBinary_chainGeneralPrec (L : List J) (j j' : J) :
    IsBinary (chainGeneralPrec L j j') :=
  @isBinary_ite (Precedes L j j') (Classical.propDecidable _)

@[simp, grind =] lemma chainGeneralPrec_eq_one_iff {L : List J} {j j' : J} :
    chainGeneralPrec L j j' = 1 ↔ Precedes L j j' := by
  rw [chainGeneralPrec_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun hp ↦ (h hp).elim⟩

@[simp, grind =] lemma chainGeneralPrec_eq_zero_iff {L : List J} {j j' : J} :
    chainGeneralPrec L j j' = 0 ↔ ¬ Precedes L j j' := by
  rw [chainGeneralPrec_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hnp ↦ (hnp h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- For every duplicate-free chain `L`, `chainGeneralPrec L` satisfies `IsTightGeneralPrec` with
`xOfChain L`. -/
theorem isTightGeneralPrec_chainGeneralPrec {L : List J} (hL : L.Nodup) :
    IsTightGeneralPrec (xOfChain L) (chainGeneralPrec L) := by
  intro j j' hne
  by_cases hj : j ∈ L
  · by_cases hj' : j' ∈ L
    · rw [xOfChain_eq_one_iff.mpr hj, xOfChain_eq_one_iff.mpr hj', mul_one]
      rcases precedes_xor_of_nodup hL hj hj' hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [chainGeneralPrec_eq_one_iff.mpr h1, chainGeneralPrec_eq_zero_iff.mpr h2, add_zero]
      · rw [chainGeneralPrec_eq_zero_iff.mpr h2, chainGeneralPrec_eq_one_iff.mpr h1, zero_add]
    · rw [xOfChain_eq_zero_iff.mpr hj', mul_zero,
        chainGeneralPrec_eq_zero_iff.mpr (fun h ↦ hj' h.mem_right),
        chainGeneralPrec_eq_zero_iff.mpr (fun h ↦ hj' h.mem_left), add_zero]
  · rw [xOfChain_eq_zero_iff.mpr hj, zero_mul,
      chainGeneralPrec_eq_zero_iff.mpr (fun h ↦ hj h.mem_left),
      chainGeneralPrec_eq_zero_iff.mpr (fun h ↦ hj h.mem_right), add_zero]

/-- For every duplicate-free chain `L`, `chainGeneralPrec L` satisfies `IsTightGeneralPrecLinear`
with `xOfChain L`. -/
theorem isTightGeneralPrecLinear_chainGeneralPrec {L : List J} (hL : L.Nodup) :
    IsTightGeneralPrecLinear (xOfChain L) (chainGeneralPrec L) :=
  (isTightGeneralPrecLinear_iff_isTightGeneralPrec
    (isBinary_xOfChain L) (isBinary_chainGeneralPrec L)).mpr
    (isTightGeneralPrec_chainGeneralPrec hL)

/-- For a complete duplicate-free chain `L` covering `J`, `chainGeneralPrec L` satisfies
`IsUncondGeneralPrec`. -/
theorem isUncondGeneralPrec_chainGeneralPrec {L : List J} (hL : L.Nodup)
    (hcov : ∀ j : J, j ∈ L) : IsUncondGeneralPrec (chainGeneralPrec L) := by
  intro j j' hne
  have h := isTightGeneralPrec_chainGeneralPrec hL j j' hne
  rw [xOfChain_eq_one_iff.mpr (hcov j), xOfChain_eq_one_iff.mpr (hcov j'), mul_one] at h; exact h

/-- Pointwise dominance: every immediate task-to-task arc in `L` is a general-precedence pair. -/
theorem yOfChain_le_chainGeneralPrec (L : List J) (a b : J) :
    yOfChain L (Sum.inr a) (Sum.inr b) ≤ chainGeneralPrec L a b := by
  by_cases h : IsChainArc L (Sum.inr a) (Sum.inr b)
  · rw [yOfChain_eq_one_iff.mpr h, chainGeneralPrec_eq_one_iff.mpr (Precedes.of_isChainArc h)]
  · rw [yOfChain_eq_zero_iff.mpr h]; exact (isBinary_chainGeneralPrec L a b).nonneg

end GeneralPrecedence

/-! ### Triangle-subadditive timing equivalence and maneuver cost overcounting -/

section SubadditiveDominance

/-- Triangle-subadditivity of transition times `trans` relative to task durations `dur`:
`trans a c ≤ trans a b + dur b + trans b c` for all `a, b, c : J`. -/
def IsTriangleSubadditive {J : Type*} (dur : J → ℝ) (trans : J → J → ℝ) : Prop :=
  ∀ a b c : J, trans a c ≤ trans a b + dur b + trans b c

lemma isTriangleSubadditive_def {J : Type*} (dur : J → ℝ) (trans : J → J → ℝ) :
    IsTriangleSubadditive dur trans =
      (∀ a b c : J, trans a c ≤ trans a b + dur b + trans b c) := rfl

@[simp, grind =] lemma isTriangleSubadditive_iff {J : Type*} {dur : J → ℝ} {trans : J → J → ℝ} :
    IsTriangleSubadditive dur trans ↔
      ∀ a b c : J, trans a c ≤ trans a b + dur b + trans b c := Iff.rfl

/-- Ordinary triangle inequality for `trans` plus nonnegative `dur` implies
`IsTriangleSubadditive dur trans`. -/
theorem isTriangleSubadditive_of_triangle_of_nonneg {J : Type*} {dur : J → ℝ}
    {trans : J → J → ℝ} (hdur : ∀ b : J, 0 ≤ dur b)
    (htri : ∀ a b c : J, trans a c ≤ trans a b + trans b c) :
    IsTriangleSubadditive dur trans := fun a b c ↦ by linarith [htri a b c, hdur b]

private lemma precedes_iff_exists_getElem_lt {J : Type*} {L : List J} {a b : J} :
    Precedes L a b ↔ ∃ (i k : ℕ) (hi : i < L.length) (hk : k < L.length),
      i < k ∧ L[i] = a ∧ L[k] = b := by
  constructor
  · rintro ⟨l₁, l₂, l₃, rfl⟩
    refine ⟨l₁.length, (l₁ ++ [a] ++ l₂).length, by simp, by simp, by simp,
      by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · rintro ⟨i, k, hi, hk, hik, rfl, rfl⟩
    refine ⟨L.take i, (L.drop (i + 1)).take (k - i - 1), L.drop (k + 1), ?_⟩
    have h1 := (List.take_succ_eq_append_getElem hi).symm
    have h2 : L.take (i + 1) ++ (L.drop (i + 1)).take (k - i - 1) = L.take k := by
      have := (List.take_add (i := i + 1) (j := k - i - 1) (l := L)).symm
      rwa [show i + 1 + (k - i - 1) = k by omega] at this
    have h3 := (List.take_succ_eq_append_getElem hk).symm
    calc L = L.take (k + 1) ++ L.drop (k + 1) := (List.take_append_drop (k + 1) L).symm
      _ = (L.take k ++ [L[k]]) ++ L.drop (k + 1) := by rw [h3]
      _ = ((L.take (i + 1) ++ (L.drop (i + 1)).take (k - i - 1)) ++ [L[k]]) ++ _ := by rw [h2]
      _ = (((L.take i ++ [L[i]]) ++ _) ++ [L[k]]) ++ _ := by rw [h1]

/-- Triangle-Subadditive Timing Equivalence: under `IsTriangleSubadditive dur trans`, all-pairs
general-precedence timing feasibility along `L` is equivalent to consecutive immediate-precedence
timing feasibility along `L`. -/
theorem allPairs_timing_iff_consecutive_of_isTriangleSubadditive {J : Type*} {L : List J}
    {t dur : J → ℝ} {trans : J → J → ℝ} (hsub : IsTriangleSubadditive dur trans) :
    (∀ a b : J, Precedes L a b → t a + dur a + trans a b ≤ t b) ↔
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        t L[i] + dur L[i] + trans L[i] L[i + 1] ≤ t L[i + 1] := by
  refine ⟨fun hall i hi ↦ hall L[i] L[i + 1]
    (precedes_iff_exists_getElem_lt.mpr ⟨i, i + 1, by omega, hi, Nat.lt_succ_self i, rfl, rfl⟩),
    fun hconsec a b hprec ↦ ?_⟩
  obtain ⟨i, k, hi, hk, hik, rfl, rfl⟩ := precedes_iff_exists_getElem_lt.mp hprec
  have aux : ∀ d : ℕ, ∀ hk' : i + 1 + d < L.length,
      t L[i] + dur L[i] + trans L[i] L[i + 1 + d] ≤ t L[i + 1 + d] := by
    intro d; induction d with
    | zero => intro hk'; exact hconsec i hk'
    | succ d ih =>
      intro hk'
      have hprev := ih (by omega); have hstep := hconsec (i + 1 + d) (by omega)
      have htri := hsub L[i] L[i + 1 + d] L[i + 1 + d + 1]
      have heq : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
      simp only [heq]; linarith
  have hkeq : i + 1 + (k - i - 1) = k := by omega
  simpa [hkeq] using aux (k - i - 1) (by omega)

/-- Flow-variable form of triangle-subadditive timing equivalence: under
`IsTriangleSubadditive dur trans`, all-pairs timing enforced by `chainGeneralPrec L` is equivalent
to immediate-arc timing enforced by `yOfChain L`. -/
theorem chainGeneralPrec_timing_iff_yOfChain_of_isTriangleSubadditive {J : Type*} {L : List J}
    {t dur : J → ℝ} {trans : J → J → ℝ} (hsub : IsTriangleSubadditive dur trans) :
    (∀ a b : J, chainGeneralPrec L a b = 1 → t a + dur a + trans a b ≤ t b) ↔
      ∀ a b : J, yOfChain L (Sum.inr a) (Sum.inr b) = 1 → t a + dur a + trans a b ≤ t b := by
  simp only [chainGeneralPrec_eq_one_iff, yOfChain_eq_one_iff, isChainArc_inr_inr_iff_getElem]
  rw [allPairs_timing_iff_consecutive_of_isTriangleSubadditive hsub]
  exact ⟨fun hconsec a b ⟨i, hi, ha, hb⟩ ↦ by subst ha; subst hb; exact hconsec i hi,
    fun harc i hi ↦ harc L[i] L[i + 1] ⟨i, hi, rfl, rfl⟩⟩

/-- Exact immediate task-transition count along a duplicate-free chain `L`:
`∑ a, ∑ b, yOfChain L (Sum.inr a) (Sum.inr b) = L.length - 1`. -/
theorem sum_yOfChain_tasks {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup) :
    ∑ a : J, ∑ b : J, yOfChain L (Sum.inr a) (Sum.inr b) = ((L.length - 1 : ℕ) : ℝ) := by
  classical
  induction L with
  | nil =>
    have hz : ∀ a b : J, yOfChain ([] : List J) (Sum.inr a) (Sum.inr b) = 0 := fun a b ↦
      yOfChain_eq_zero_iff.mpr fun h ↦ inr_ne_sourceNode a (isChainArc_nil_iff.mp h).1
    simp [hz]
  | cons j rest ih =>
    cases rest with
    | nil =>
      have hz : ∀ a b : J, yOfChain [j] (Sum.inr a) (Sum.inr b) = 0 := fun a b ↦
        yOfChain_eq_zero_iff.mpr fun h ↦ by
          obtain ⟨i, hi, _, _⟩ := isChainArc_inr_inr_iff_getElem.mp h; simp at hi
      simp [hz]
    | cons k tail =>
      obtain ⟨hjNot, htailNodup⟩ := List.nodup_cons.mp hL
      have hsplit : ∀ a b : J,
          yOfChain (j :: k :: tail) (Sum.inr a) (Sum.inr b) =
            (if a = j ∧ b = k then (1 : ℝ) else 0) +
              yOfChain (k :: tail) (Sum.inr a) (Sum.inr b) := fun a b ↦ by
        have hiff : IsChainArc (j :: k :: tail) (Sum.inr a) (Sum.inr b) ↔
            (a = j ∧ b = k) ∨ IsChainArc (k :: tail) (Sum.inr a) (Sum.inr b) := by
          simp only [isChainArc_inr_inr_iff]
          refine ⟨fun ⟨l₁, l₂, h⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨[], tail, rfl⟩)
            (fun ⟨l₁, l₂, h⟩ ↦ ⟨j :: l₁, l₂, by simp [h]⟩)⟩
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
          | cons _ l₁' =>
            simp only [List.cons_append, List.cons.injEq] at h; exact Or.inr ⟨l₁', l₂, h.2⟩
        have hdisj : ¬ ((a = j ∧ b = k) ∧ IsChainArc (k :: tail) (Sum.inr a) (Sum.inr b)) :=
          fun ⟨⟨rfl, _⟩, harc⟩ ↦ hjNot (mem_chainNodes_inr.mp harc.mem_left)
        simpa only [yOfChain_def] using indicator_split_add hiff hdisj
      simp_rw [hsplit, Finset.sum_add_distrib]; rw [ih htailNodup]
      have hsingle : (∑ a : J, ∑ b : J, if a = j ∧ b = k then (1 : ℝ) else 0) = 1 := by
        simp [ite_and]
      rw [hsingle]; simp only [List.length_cons, Nat.add_sub_cancel]; push_cast; ring

/-- Exact general-precedence pair count along a duplicate-free chain `L`:
`∑ a, ∑ b, chainGeneralPrec L a b = Nat.choose L.length 2`. -/
theorem sum_chainGeneralPrec {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup) :
    ∑ a : J, ∑ b : J, chainGeneralPrec L a b = ((L.length.choose 2 : ℕ) : ℝ) := by
  classical
  induction L with
  | nil =>
    have hz : ∀ a b : J, chainGeneralPrec ([] : List J) a b = 0 := fun a b ↦
      chainGeneralPrec_eq_zero_iff.mpr (not_precedes_nil a b)
    simp [hz]
  | cons j rest ih =>
    obtain ⟨hjNot, hrestNodup⟩ := List.nodup_cons.mp hL
    have hsplit : ∀ a b : J,
        chainGeneralPrec (j :: rest) a b =
          (if a = j ∧ b ∈ rest then (1 : ℝ) else 0) + chainGeneralPrec rest a b := fun a b ↦ by
      have hiff : Precedes (j :: rest) a b ↔ (a = j ∧ b ∈ rest) ∨ Precedes rest a b := by
        rw [precedes_cons_iff, eq_comm]
      have hdisj : ¬ ((a = j ∧ b ∈ rest) ∧ Precedes rest a b) :=
        fun ⟨⟨rfl, _⟩, hprec⟩ ↦ hjNot hprec.mem_left
      simpa only [chainGeneralPrec_def] using indicator_split_add hiff hdisj
    simp_rw [hsplit, Finset.sum_add_distrib]; rw [ih hrestNodup]
    have hfirst : (∑ a : J, ∑ b : J, if a = j ∧ b ∈ rest then (1 : ℝ) else 0) =
        (rest.length : ℝ) := by
      have hre : (∑ a : J, ∑ b : J, if a = j ∧ b ∈ rest then (1 : ℝ) else 0) =
          ∑ b : J, if b ∈ rest then (1 : ℝ) else 0 := by simp [ite_and]
      rw [hre, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun b : J ↦ b ∈ rest)).card = rest.length := by
        have hfilt : Finset.univ.filter (fun b : J ↦ b ∈ rest) = rest.toFinset := by ext b; simp
        rw [hfilt, List.toFinset_card_of_nodup hrestNodup]
      exact_mod_cast hcard
    rw [hfirst, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

/-- Maneuver-cost overcounting (weak inequality): for nonnegative `c`, the general-precedence pair
cost along `L` is at least the immediate-precedence arc cost. -/
theorem immediateCost_le_generalPrecCost {J : Type*} [Fintype J] (L : List J)
    {c : J → J → ℝ} (hc : ∀ a b : J, 0 ≤ c a b) :
    ∑ a : J, ∑ b : J, c a b * yOfChain L (Sum.inr a) (Sum.inr b) ≤
      ∑ a : J, ∑ b : J, c a b * chainGeneralPrec L a b :=
  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_left (yOfChain_le_chainGeneralPrec L a b) (hc a b)

/-- On chains of length at most `2`, immediate-arc cost and general-precedence cost coincide. -/
theorem immediateCost_eq_generalPrecCost_of_length_le_two {J : Type*} [Fintype J] {L : List J}
    (hlen : L.length ≤ 2) (c : J → J → ℝ) :
    ∑ a : J, ∑ b : J, c a b * yOfChain L (Sum.inr a) (Sum.inr b) =
      ∑ a : J, ∑ b : J, c a b * chainGeneralPrec L a b := by
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg (c a b * ·) ?_
  by_cases h : Precedes L a b
  · rw [chainGeneralPrec_eq_one_iff.mpr h, yOfChain_eq_one_iff]
    obtain ⟨l₁, l₂, l₃, hL⟩ := h
    have hl2 : l₂ = [] := by
      have hlen' := congrArg List.length hL
      simp only [List.length_append, List.length_singleton] at hlen'
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hl2; exact isChainArc_inr_inr_iff.mpr ⟨l₁, l₃, by simpa [List.append_assoc] using hL⟩
  · rw [chainGeneralPrec_eq_zero_iff.mpr h, yOfChain_eq_zero_iff]
    exact fun harc ↦ h (Precedes.of_isChainArc harc)

/-- Maneuver-Cost Overcounting Theorem (strict inequality): along any duplicate-free chain `L` of
length at least `3`, if `c` is nonnegative and strictly positive on distinct pairs, then the
general-precedence cost strictly exceeds the immediate-precedence arc cost. -/
theorem immediateCost_lt_generalPrecCost {J : Type*} [Fintype J] {L : List J} (hL : L.Nodup)
    (hlen : 3 ≤ L.length) {c : J → J → ℝ} (hc : ∀ a b : J, 0 ≤ c a b)
    (hcPos : ∀ a b : J, a ≠ b → 0 < c a b) :
    ∑ a : J, ∑ b : J, c a b * yOfChain L (Sum.inr a) (Sum.inr b) <
      ∑ a : J, ∑ b : J, c a b * chainGeneralPrec L a b := by
  let a₀ : J := L[0]; let b₀ : J := L[2]
  have hab : a₀ ≠ b₀ := fun hEq ↦ by have := (List.Nodup.getElem_inj_iff hL).mp hEq; omega
  have hprec : Precedes L a₀ b₀ :=
    precedes_iff_exists_getElem_lt.mpr ⟨0, 2, by omega, by omega, by omega, rfl, rfl⟩
  have hnotArc : ¬ IsChainArc L (Sum.inr a₀) (Sum.inr b₀) := fun harc ↦ by
    have h01 : IsChainArc L (Sum.inr a₀) (Sum.inr L[1]) :=
      isChainArc_inr_inr_iff_getElem.mpr ⟨0, by omega, rfl, rfl⟩
    have := (List.Nodup.getElem_inj_iff hL).mp (Sum.inr.inj (h01.right_unique hL harc)); omega
  have hstrict :
      c a₀ b₀ * yOfChain L (Sum.inr a₀) (Sum.inr b₀) < c a₀ b₀ * chainGeneralPrec L a₀ b₀ := by
    rw [yOfChain_eq_zero_iff.mpr hnotArc, chainGeneralPrec_eq_one_iff.mpr hprec, mul_zero, mul_one]
    exact hcPos a₀ b₀ hab
  refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_left (yOfChain_le_chainGeneralPrec L a b) (hc a b))
    ⟨a₀, Finset.mem_univ a₀, Finset.sum_lt_sum (fun b _ ↦
      mul_le_mul_of_nonneg_left (yOfChain_le_chainGeneralPrec L a₀ b) (hc a₀ b))
      ⟨b₀, Finset.mem_univ b₀, hstrict⟩⟩

end SubadditiveDominance

/-! ### Non-vacuity and sharpness counterexamples -/

section Witnesses

private lemma mk_fin_flow_zero_conditions {n : ℕ} (y : (Bool ⊕ Fin n) → (Bool ⊕ Fin n) → ℝ)
    (hsrc : ∀ j : Fin n, y (Sum.inr j) sourceNode = 0)
    (hsnk : ∀ j : Fin n, y sinkNode (Sum.inr j) = 0)
    (hss : y sourceNode sourceNode = 0 ∧ y sinkNode sinkNode = 0 ∧ y sinkNode sourceNode = 0)
    (hdiag : ∀ j : Fin n, y (Sum.inr j) (Sum.inr j) = 0) :
    (∀ u, y u u = 0) ∧ (∀ u, y u sourceNode = 0) ∧ (∀ v, y sinkNode v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u; rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
    · exact hss.1
    · exact hss.2.1
    · exact hdiag j
  · intro u; rcases eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩
    · exact hss.1
    · exact hss.2.2
    · exact hsrc j
  · intro v; rcases eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨j, rfl⟩
    · exact hss.2.2
    · exact hss.2.1
    · exact hsnk j

/-- Subtour counterexample without timing separation on `Fin 2`: sending flow `1` from
`sourceNode` to `sinkNode` together with a disconnected 2-cycle `0 → 1 → 0` yields a binary
`IsImmediateFlow` with `x ≡ 1`, yet admits no single-chain representation (`yOfChain L`) and no
strict timing separation. -/
theorem exists_isImmediateFlow_subtour_fin2 :
    ∃ (x : Fin 2 → ℝ) (y : (Bool ⊕ Fin 2) → (Bool ⊕ Fin 2) → ℝ),
      (∀ j, IsBinary (x j)) ∧ (∀ u v, IsBinary (y u v)) ∧ IsImmediateFlow x y ∧
      y sourceNode sinkNode = 1 ∧
      y (Sum.inr 0) (Sum.inr 1) = 1 ∧ y (Sum.inr 1) (Sum.inr 0) = 1 ∧
      (∀ L : List (Fin 2), y ≠ yOfChain L) ∧
      (¬ ∃ (t : Fin 2 → ℝ) (δ : Fin 2 → Fin 2 → ℝ),
        (∀ j j', j ≠ j' → 0 < δ j j') ∧
        (∀ j j', j ≠ j' → y (Sum.inr j) (Sum.inr j') = 1 → t j + δ j j' ≤ t j')) := by
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : (Bool ⊕ Fin 2) → (Bool ⊕ Fin 2) → ℝ := fun u v ↦
    if (u = sourceNode ∧ v = sinkNode) ∨ (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨
        (u = Sum.inr 1 ∧ v = Sum.inr 0) then 1 else 0
  have hzc := mk_fin_flow_zero_conditions y (fun j ↦ by simp [y]) (fun j ↦ by simp [y])
    ⟨by simp [y], by simp [y], by simp [y]⟩ (fun j ↦ by fin_cases j <;> simp [y])
  refine ⟨x, y, fun _ ↦ isBinary_one, fun u v ↦ isBinary_ite _,
    ⟨hzc.1, hzc.2.1, hzc.2.2, by rw [sum_network]; simp [y], by rw [sum_network]; simp [y],
      fun j ↦ by fin_cases j <;> constructor <;> (rw [sum_network]; simp [x, y])⟩,
    by simp [y], by simp [y], by simp [y], ?_, ?_⟩
  · intro L hEq
    have hsrc : IsChainArc L sourceNode sinkNode := by
      have := congrFun (congrFun hEq sourceNode) sinkNode
      have hy1 : y sourceNode sinkNode = 1 := by simp [y]
      rw [hy1] at this; exact yOfChain_eq_one_iff.mp this.symm
    have h01 : IsChainArc L (Sum.inr 0) (Sum.inr 1) := by
      have := congrFun (congrFun hEq (Sum.inr 0)) (Sum.inr 1)
      have hy1 : y (Sum.inr 0) (Sum.inr 1) = 1 := by simp [y]
      rw [hy1] at this; exact yOfChain_eq_one_iff.mp this.symm
    cases L with
    | nil => exact inr_ne_sourceNode 0 (isChainArc_nil_iff.mp h01).1
    | cons a as => exact sinkNode_ne_inr a (isChainArc_sourceNode_cons_iff.mp hsrc)
  · rintro ⟨t, δ, hδ, ht⟩
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    linarith [ht 0 1 hne01 (by simp [y]), ht 1 0 hne01.symm (by simp [y]),
      hδ 0 1 hne01, hδ 1 0 hne01.symm]

/-- Figure-8 sharpness counterexample on `Fin 3`: without `x j ≤ 1` or acyclicity, a binary
`IsImmediateFlow` can have `x 0 = 2` (combining `0 → 1 → 0` and `0 → 2 → 0`), proving that the
upper bound in `IsImmediateFlow.isBinary_x_of_le_one` (or acyclicity in
`IsImmediateFlow.isBinary_x_of_acyclic`) is strictly necessary. -/
theorem exists_isImmediateFlow_not_isBinary_x_fin3 :
    ∃ (x : Fin 3 → ℝ) (y : (Bool ⊕ Fin 3) → (Bool ⊕ Fin 3) → ℝ),
      (∀ u v, IsBinary (y u v)) ∧ IsImmediateFlow x y ∧ x 0 = 2 ∧ ¬ IsBinary (x 0) := by
  let x : Fin 3 → ℝ := fun j ↦ if j = 0 then 2 else 1
  let y : (Bool ⊕ Fin 3) → (Bool ⊕ Fin 3) → ℝ := fun u v ↦
    if (u = sourceNode ∧ v = sinkNode) ∨
        (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inr 0) ∨
        (u = Sum.inr 0 ∧ v = Sum.inr 2) ∨ (u = Sum.inr 2 ∧ v = Sum.inr 0) then 1 else 0
  have hzc := mk_fin_flow_zero_conditions y (fun j ↦ by simp [y]) (fun j ↦ by simp [y])
    ⟨by simp [y], by simp [y], by simp [y]⟩ (fun j ↦ by fin_cases j <;> simp [y])
  refine ⟨x, y, fun u v ↦ isBinary_ite _,
    ⟨hzc.1, hzc.2.1, hzc.2.2, by rw [sum_network]; simp [y], by rw [sum_network]; simp [y], ?_⟩,
    by simp [x], by simp [x, Optimization.isBinary_iff]⟩
  intro j; fin_cases j
  · constructor <;> (rw [sum_network, Fin.sum_univ_three]; simp [x, y]; norm_num)
  · constructor <;> (rw [sum_network]; simp [x, y])
  · constructor <;> (rw [sum_network]; simp [x, y])

/-- Positive, negative, and LP-fractional-gap witnesses on `Fin 2` for `IsImmediateFlow`,
`IsPureArcFlow`, `IsUncondGeneralPrec`, `IsTightGeneralPrec`, and `IsTightGeneralPrecLinear`. -/
theorem generalPrec_witnesses_fin2 :
    (IsImmediateFlow (xOfChain [(0 : Fin 2), 1]) (yOfChain [(0 : Fin 2), 1]) ∧
      ¬ IsImmediateFlow (0 : Fin 2 → ℝ) (fun _ _ ↦ 0)) ∧
    (IsPureArcFlow (yOfChain [(0 : Fin 2), 1]) ∧ ¬ IsPureArcFlow (fun (_ _ : Bool ⊕ Fin 2) ↦ 0)) ∧
    (IsUncondGeneralPrec (chainGeneralPrec [(0 : Fin 2), 1]) ∧
      ¬ IsUncondGeneralPrec (fun (_ _ : Fin 2) ↦ 0)) ∧
    (IsTightGeneralPrec (xOfChain [(0 : Fin 2), 1]) (chainGeneralPrec [(0 : Fin 2), 1]) ∧
      ¬ IsTightGeneralPrec (fun (_ : Fin 2) ↦ 1) (fun _ _ ↦ 0)) ∧
    (IsTightGeneralPrecLinear (fun (_ : Fin 2) ↦ (1 / 2 : ℝ)) (fun _ _ ↦ 0) ∧
      ¬ IsTightGeneralPrec (fun (_ : Fin 2) ↦ (1 / 2 : ℝ)) (fun _ _ ↦ 0)) := by
  have hnd : ([(0 : Fin 2), 1]).Nodup := by decide
  have hflow := isImmediateFlow_xOfChain_yOfChain hnd
  refine ⟨⟨hflow, fun h ↦ by have := h.sum_out_sourceNode; simp at this⟩,
    ⟨hflow.isPureArcFlow, fun h ↦ by have := h.2.2.2.1; simp at this⟩,
    ⟨isUncondGeneralPrec_chainGeneralPrec hnd (fun j ↦ by fin_cases j <;> simp),
      fun h ↦ by have := h 0 1 (by decide); norm_num at this⟩,
    ⟨isTightGeneralPrec_chainGeneralPrec hnd,
      fun h ↦ by have := h 0 1 (by decide); norm_num at this⟩,
    ⟨fun j j' _ ↦ by norm_num, fun h ↦ by have := h 0 1 (by decide); norm_num at this⟩⟩

/-- Sharpness counterexample on `Fin 3` when `IsTriangleSubadditive` fails: with `dur ≡ 1` and
`trans 0 2 = 10` (`1` elsewhere), consecutive transitions along `[0, 1, 2]` are feasible at
`t = (0, 2, 4)`, yet `(0, 2)` strictly violates `t 0 + dur 0 + trans 0 2 ≤ t 2`. Also witnesses
positive `IsTriangleSubadditive` on `Fin 3`. -/
theorem exists_triangleSubadditive_failure_fin3 :
    IsTriangleSubadditive (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ _ ↦ 1) ∧
    ∃ (dur t : Fin 3 → ℝ) (trans : Fin 3 → Fin 3 → ℝ),
      (∀ j, 0 ≤ dur j) ∧ (∀ a b, 0 ≤ trans a b) ∧
      ¬ IsTriangleSubadditive dur trans ∧
      (∀ (i : ℕ) (hi : i + 1 < ([0, 1, 2] : List (Fin 3)).length),
        t ([0, 1, 2] : List (Fin 3))[i] + dur ([0, 1, 2] : List (Fin 3))[i] +
          trans ([0, 1, 2] : List (Fin 3))[i] ([0, 1, 2] : List (Fin 3))[i + 1] ≤
            t ([0, 1, 2] : List (Fin 3))[i + 1]) ∧
      Precedes ([0, 1, 2] : List (Fin 3)) 0 2 ∧
      t 2 < t 0 + dur 0 + trans 0 2 := by
  refine ⟨fun _ _ _ ↦ by norm_num,
    fun _ ↦ 1, fun i ↦ (2 * i.val : ℝ), fun a b ↦ if a = 0 ∧ b = 2 then 10 else 1,
    fun _ ↦ by norm_num, fun a b ↦ by dsimp only; split_ifs <;> norm_num,
    fun h ↦ by have := h 0 1 2; norm_num at this, ?_, ⟨[], [1], [], rfl⟩, by norm_num⟩
  intro i hi; have hi' : i < 2 := by simp at hi; omega
  dsimp only; interval_cases i <;> norm_num

end Witnesses

end Scheduling
