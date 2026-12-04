module

public import PaperLib.Order.SpecialMatching.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.List.Chain

/-!
# Saturated Chains, Chain Operations, and the Proper Part of a Bounded Poset

This module develops combinatorial and order-complex operations on finite saturated covering
chains in partially ordered sets, together with the proper part of a bounded poset.

## Main declarations

- `Order.ProperPart`: the subposet `{x : P // x ≠ ⊥ ∧ x ≠ ⊤}` of a bounded poset `P`, equipped
  with `PartialOrder`, `Fintype`, `DecidableEq`, and `@[ext]`.
- `Order.saturatedChainLength`: the step count `c.length - 1` of a finite chain `c`.
- `Order.saturatedChainConcat`: concatenation `c₁ ++ c₂.tail` of two chains sharing a common
  endpoint.
- `Order.saturatedChainInit`, `Order.saturatedChainTail`, `Order.saturatedChainSub`,
  `Order.saturatedChainDiff`: initial, terminal, interval, and difference subchains.
- `Order.IsSaturatedChain.strictMono`, `Order.IsSaturatedChain.nodup`,
  `Order.IsSaturatedChain.mem_orderComplex`: strict monotonicity, duplicate-freeness, and
  membership of the underlying finite set in `TauCeti.AbstractSimplicialComplex.orderComplex P`.
- `Order.IsSaturatedChain.concat`, `Order.IsSaturatedChain.length_concat`,
  `Order.IsSaturatedChain.init`, `Order.IsSaturatedChain.tail`, `Order.IsSaturatedChain.sub`,
  `Order.IsSaturatedChain.concat_init_tail`, `Order.IsSaturatedChain.concat_init_sub_tail`:
  closure and decomposition laws for saturated covering chains.
- `Order.IsMaximalChain.bot_mem`, `Order.IsMaximalChain.top_mem`,
  `Order.IsMaximalChain.properPartFinset`,
  `Order.IsMaximalChain.properPartFinset_mem_orderComplex`: endpoint membership and extraction of
  faces of `orderComplex (ProperPart P)` from maximal chains.
- Concrete non-degenerate witness on the boolean lattice `Finset (Fin 3)`.
-/

public section

namespace Order

/-! ### Proper Part of a Bounded Poset -/

section ProperPart

/-- The proper part of a bounded poset `P`, consisting of all elements distinct from `⊥` and
`⊤`. -/
@[expose] def ProperPart (P : Type*) [PartialOrder P] [BoundedOrder P] : Type _ :=
  {x : P // x ≠ ⊥ ∧ x ≠ ⊤}

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Two elements of `ProperPart P` are equal if their underlying elements in `P` are equal. -/
@[ext]
theorem ProperPart.ext {x y : ProperPart P} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

instance : PartialOrder (ProperPart P) :=
  Subtype.partialOrder _

instance [Fintype P] [DecidableEq P] : Fintype (ProperPart P) :=
  Subtype.fintype _

instance [DecidableEq P] : DecidableEq (ProperPart P) :=
  Subtype.instDecidableEq

@[simp]
theorem ProperPart.mk_val {x : P} (hx : x ≠ ⊥ ∧ x ≠ ⊤) : (⟨x, hx⟩ : ProperPart P).1 = x :=
  rfl

@[simp]
theorem ProperPart.le_iff {x y : ProperPart P} : x ≤ y ↔ x.1 ≤ y.1 :=
  Iff.rfl

@[simp]
theorem ProperPart.lt_iff {x y : ProperPart P} : x < y ↔ x.1 < y.1 :=
  Iff.rfl

/-- The canonical order embedding of `ProperPart P` into `P`. -/
@[expose] def ProperPart.orderEmbedding : ProperPart P ↪o P :=
  OrderEmbedding.subtype _

@[simp]
theorem ProperPart.orderEmbedding_apply (x : ProperPart P) : ProperPart.orderEmbedding x = x.1 :=
  rfl

end ProperPart

/-! ### Elementary Chain Operations -/

section ChainOperations

variable {P : Type*}

/-- The length (number of covering steps) of a finite chain `c`, defined as `c.length - 1`. -/
@[expose] def saturatedChainLength {P : Type*} (c : List P) : ℕ :=
  c.length - 1

theorem saturatedChainLength_def (c : List P) : saturatedChainLength c = c.length - 1 :=
  rfl

@[simp]
theorem saturatedChainLength_nil : saturatedChainLength ([] : List P) = 0 :=
  rfl

@[simp]
theorem saturatedChainLength_singleton (x : P) : saturatedChainLength [x] = 0 :=
  rfl

@[simp]
theorem saturatedChainLength_cons_cons (x y : P) (l : List P) :
    saturatedChainLength (x :: y :: l) = saturatedChainLength (y :: l) + 1 :=
  rfl

/-- The concatenation of two chains `c₁` and `c₂` sharing a common endpoint, obtained by
appending `c₂.tail` to `c₁`. -/
@[expose] def saturatedChainConcat {P : Type*} (c₁ c₂ : List P) : List P :=
  c₁ ++ c₂.tail

theorem saturatedChainConcat_def (c₁ c₂ : List P) :
    saturatedChainConcat c₁ c₂ = c₁ ++ c₂.tail :=
  rfl

@[simp]
theorem saturatedChainConcat_nil_left (c₂ : List P) :
    saturatedChainConcat [] c₂ = c₂.tail :=
  rfl

@[simp]
theorem saturatedChainConcat_nil_right (c₁ : List P) :
    saturatedChainConcat c₁ [] = c₁ :=
  List.append_nil c₁

theorem saturatedChainConcat_singleton_right (c₁ : List P) (x : P) :
    saturatedChainConcat c₁ [x] = c₁ :=
  List.append_nil c₁

@[simp]
theorem saturatedChainConcat_cons_right (c₁ : List P) (x : P) (l : List P) :
    saturatedChainConcat c₁ (x :: l) = c₁ ++ l :=
  rfl

@[simp]
theorem saturatedChainConcat_cons_left (x : P) (l c₂ : List P) :
    saturatedChainConcat (x :: l) c₂ = x :: saturatedChainConcat l c₂ :=
  rfl

private lemma saturatedChainConcat_assoc {l₁ l₂ l₃ : List P} (hl₂ : l₂ ≠ []) :
    saturatedChainConcat (saturatedChainConcat l₁ l₂) l₃ =
      saturatedChainConcat l₁ (saturatedChainConcat l₂ l₃) := by
  cases l₂ with
  | nil => exact (hl₂ rfl).elim
  | cons u us => simp [saturatedChainConcat, List.append_assoc]

/-- The initial segment of a chain `c` up to `x`, retaining all elements `z ∈ c` with `z ≤ x`. -/
@[expose] noncomputable def saturatedChainInit {P : Type*} [LE P] (c : List P) (x : P)
  : List P := by
  classical exact c.filter (· ≤ x)

theorem saturatedChainInit_def [LE P] (c : List P) (x : P) :
    saturatedChainInit c x = by classical exact c.filter (· ≤ x) :=
  rfl

theorem saturatedChainInit_eq_filter [LE P] (c : List P) (x : P) [DecidablePred (· ≤ x)] :
    saturatedChainInit c x = c.filter (· ≤ x) := by
  unfold saturatedChainInit
  congr 1
  ext z
  simp [decide_eq_decide]

@[simp]
theorem mem_saturatedChainInit [LE P] {c : List P} {x z : P} :
    z ∈ saturatedChainInit c x ↔ z ∈ c ∧ z ≤ x := by
  classical simp [saturatedChainInit]

@[simp]
theorem saturatedChainInit_nil [LE P] (x : P) :
    saturatedChainInit ([] : List P) x = [] :=
  rfl

/-- The terminal segment of a chain `c` starting from `x`, retaining all elements `z ∈ c` with
`x ≤ z`. -/
@[expose] noncomputable def saturatedChainTail {P : Type*} [LE P] (c : List P) (x : P)
  : List P := by
  classical exact c.filter (x ≤ ·)

theorem saturatedChainTail_def [LE P] (c : List P) (x : P) :
    saturatedChainTail c x = by classical exact c.filter (x ≤ ·) :=
  rfl

theorem saturatedChainTail_eq_filter [LE P] (c : List P) (x : P) [DecidablePred (x ≤ ·)] :
    saturatedChainTail c x = c.filter (x ≤ ·) := by
  unfold saturatedChainTail
  congr 1
  ext z
  simp [decide_eq_decide]

@[simp]
theorem mem_saturatedChainTail [LE P] {c : List P} {x z : P} :
    z ∈ saturatedChainTail c x ↔ z ∈ c ∧ x ≤ z := by
  classical simp [saturatedChainTail]

@[simp]
theorem saturatedChainTail_nil [LE P] (x : P) :
    saturatedChainTail ([] : List P) x = [] :=
  rfl

/-- The interval subchain of a chain `c` between `x` and `y`, retaining all elements `z ∈ c` with
`x ≤ z` and `z ≤ y`. -/
@[expose] noncomputable def saturatedChainSub {P : Type*} [LE P] (c : List P) (x y : P) :
    List P := by
  classical exact c.filter (fun z ↦ x ≤ z ∧ z ≤ y)

theorem saturatedChainSub_def [LE P] (c : List P) (x y : P) :
    saturatedChainSub c x y = by classical exact c.filter (fun z ↦ x ≤ z ∧ z ≤ y) :=
  rfl

theorem saturatedChainSub_eq_filter [LE P] (c : List P) (x y : P)
    [DecidablePred (fun z ↦ x ≤ z ∧ z ≤ y)] :
    saturatedChainSub c x y = c.filter (fun z ↦ x ≤ z ∧ z ≤ y) := by
  unfold saturatedChainSub
  congr 1
  ext z
  simp [decide_eq_decide]

@[simp]
theorem mem_saturatedChainSub [LE P] {c : List P} {x y z : P} :
    z ∈ saturatedChainSub c x y ↔ z ∈ c ∧ x ≤ z ∧ z ≤ y := by
  classical simp [saturatedChainSub]

@[simp]
theorem saturatedChainSub_nil [LE P] (x y : P) :
    saturatedChainSub ([] : List P) x y = [] :=
  rfl

/-- The difference of two chains `m` and `c`, retaining all elements of `m` not belonging to `c`. -/
@[expose] noncomputable def saturatedChainDiff {P : Type*} (m c : List P) : List P := by
  classical exact m.filter (· ∉ c)

theorem saturatedChainDiff_def (m c : List P) :
    saturatedChainDiff m c = by classical exact m.filter (· ∉ c) :=
  rfl

theorem saturatedChainDiff_eq_filter (m c : List P) [DecidablePred (· ∉ c)] :
    saturatedChainDiff m c = m.filter (· ∉ c) := by
  unfold saturatedChainDiff
  congr 1
  ext z
  simp [decide_eq_decide]

@[simp]
theorem mem_saturatedChainDiff {m c : List P} {z : P} :
    z ∈ saturatedChainDiff m c ↔ z ∈ m ∧ z ∉ c := by
  classical simp [saturatedChainDiff]

@[simp]
theorem saturatedChainDiff_nil_left (c : List P) :
    saturatedChainDiff ([] : List P) c = [] :=
  rfl

@[simp]
theorem saturatedChainDiff_self (c : List P) :
    saturatedChainDiff c c = [] := by
  classical
  simp [saturatedChainDiff, List.filter_eq_nil_iff]

theorem saturatedChainDiff_sublist (m c : List P) :
    (saturatedChainDiff m c).Sublist m := by
  classical
  exact List.filter_sublist

end ChainOperations

/-! ### Saturated Chain Properties and Operations -/

section SaturatedChainProperties

variable {P : Type*} [PartialOrder P]

/-- Every saturated covering chain is strictly increasing. -/
theorem IsSaturatedChain.strictMono {a b : P} {l : List P} (hl : IsSaturatedChain a b l) :
    l.IsChain (· < ·) :=
  hl.1.imp fun _ _ h ↦ h.lt

/-- Every saturated covering chain has no duplicate elements. -/
theorem IsSaturatedChain.nodup {a b : P} {l : List P} (hl : IsSaturatedChain a b l) :
    l.Nodup :=
  (List.isChain_iff_pairwise.mp hl.strictMono).nodup

private lemma pairwise_le_or_ge {l : List P} (h : l.Pairwise (· ≤ ·)) {x y : P}
    (hx : x ∈ l) (hy : y ∈ l) : x ≤ y ∨ y ≤ x := by
  induction h with
  | nil => simp at hx
  | @cons a l' ha hl' ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl le_rfl
      · exact Or.inl (ha y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (ha x hx')
      · exact ih hx' hy'

/-- The underlying finite set of any saturated covering chain is a simplex in the order complex
of `P`. -/
theorem IsSaturatedChain.mem_orderComplex [DecidableEq P] {a b : P} {l : List P}
    (hl : IsSaturatedChain a b l) :
    l.toFinset ∈ TauCeti.AbstractSimplicialComplex.orderComplex P := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl.ne_nil
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  · have hpair : l.Pairwise (· ≤ ·) :=
      List.isChain_iff_pairwise.mp (hl.1.imp fun _ _ h ↦ h.le)
    intro x hx y hy _
    rw [Finset.mem_coe, List.mem_toFinset] at hx hy
    exact pairwise_le_or_ge hpair hx hy

/-- Concatenating a saturated chain from `a` to `b` with a saturated chain from `b` to `d`
produces a saturated chain from `a` to `d`. -/
theorem IsSaturatedChain.concat {a b d : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b d c₂) :
    IsSaturatedChain a d (saturatedChainConcat c₁ c₂) := by
  cases c₂ with
  | nil => exact (h₂.ne_nil rfl).elim
  | cons x xs =>
    rcases h₂ with ⟨hch₂, hhead₂, hlast₂⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead₂
    subst hhead₂
    simp only [saturatedChainConcat_cons_right]
    rcases h₁ with ⟨hch₁, hhead₁, hlast₁⟩
    refine ⟨?_, ?_, ?_⟩
    · cases xs with
      | nil => simpa using hch₁
      | cons y ys =>
        rw [List.isChain_cons_cons] at hch₂
        rw [List.isChain_append]
        refine ⟨hch₁, hch₂.2, fun u hu v hv ↦ ?_⟩
        rw [hlast₁, Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hu; subst hv
        exact hch₂.1
    · rw [List.head?_append_of_ne_nil _ (by rintro rfl; simp at hhead₁), hhead₁]
    · cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
        simpa [hlast₂] using hlast₁
      | cons y ys =>
        rw [List.getLast?_cons_cons] at hlast₂
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys), hlast₂]

/-- The length of the concatenation of two saturated chains sharing an endpoint is the sum of
their lengths. -/
theorem IsSaturatedChain.length_concat {a b d : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b d c₂) :
    saturatedChainLength (saturatedChainConcat c₁ c₂) =
      saturatedChainLength c₁ + saturatedChainLength c₂ := by
  have hlen₁ : 1 ≤ c₁.length := List.length_pos_iff.mpr h₁.ne_nil
  have hlen₂ : 1 ≤ c₂.length := List.length_pos_iff.mpr h₂.ne_nil
  simp only [saturatedChainLength, saturatedChainConcat, List.length_append, List.length_tail]
  omega

private lemma IsSaturatedChain.exists_append_cons {a b x : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) :
    ∃ l₁ l₂ : List P, c = l₁ ++ x :: l₂ ∧
      IsSaturatedChain a x (l₁ ++ [x]) ∧
      IsSaturatedChain x b (x :: l₂) := by
  induction c generalizing a with
  | nil => simp at hx
  | cons u us ih =>
    have hua : u = a := by
      have := hc.2.1
      simp only [List.head?_cons, Option.some.injEq] at this
      exact this
    subst hua
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨[], us, rfl, isSaturatedChain_singleton.mpr rfl, hc⟩
    · cases us with
      | nil => simp at hx'
      | cons v vs =>
        obtain ⟨hav, hv⟩ := isSaturatedChain_cons_cons.mp hc
        obtain ⟨l₁, l₂, heq, h₁, h₂⟩ := ih hv hx'
        refine ⟨u :: l₁, l₂, by simp [heq], ?_, h₂⟩
        cases h1_eq : l₁ ++ [x] with
        | nil => exact (List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil x []) h1_eq).elim
        | cons w ws =>
          have hwv : w = v := by
            have hh := h₁.2.1
            rw [h1_eq, List.head?_cons, Option.some.injEq] at hh
            exact hh
          subst hwv
          rw [List.cons_append, h1_eq]
          exact isSaturatedChain_cons_cons.mpr ⟨hav, h1_eq ▸ h₁⟩

private lemma IsSaturatedChain.init_eq_append_singleton {a b x : P} {l₁ l₂ : List P}
    (h₁ : IsSaturatedChain a x (l₁ ++ [x]))
    (h₂ : IsSaturatedChain x b (x :: l₂)) :
    saturatedChainInit (l₁ ++ x :: l₂) x = l₁ ++ [x] := by
  classical
  have hsplit : l₁ ++ x :: l₂ = (l₁ ++ [x]) ++ l₂ := by simp
  rw [saturatedChainInit, hsplit, List.filter_append]
  have hleft : (l₁ ++ [x]).filter (fun z ↦ decide (z ≤ x)) = l₁ ++ [x] := by
    rw [List.filter_eq_self]
    intro z hz
    rw [decide_eq_true_iff]
    exact (h₁.mem_Icc z hz).2
  have hright : l₂.filter (fun z ↦ decide (z ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz hzx
    rw [decide_eq_true_iff] at hzx
    have hxz : x ≤ z := (h₂.mem_Icc z (List.mem_cons_of_mem x hz)).1
    have hnodup : (x :: l₂).Nodup := h₂.nodup
    rw [List.nodup_cons] at hnodup
    exact hnodup.1 (le_antisymm hzx hxz ▸ hz)
  rw [hleft, hright, List.append_nil]

private lemma IsSaturatedChain.tail_eq_cons {a b x : P} {l₁ l₂ : List P}
    (hc : IsSaturatedChain a b (l₁ ++ x :: l₂))
    (h₁ : IsSaturatedChain a x (l₁ ++ [x]))
    (h₂ : IsSaturatedChain x b (x :: l₂)) :
    saturatedChainTail (l₁ ++ x :: l₂) x = x :: l₂ := by
  classical
  rw [saturatedChainTail, List.filter_append]
  have hleft : l₁.filter (fun z ↦ decide (x ≤ z)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz hxz
    rw [decide_eq_true_iff] at hxz
    have hzx : z ≤ x := (h₁.mem_Icc z (List.mem_append_left [x] hz)).2
    have hnodup : ((l₁ ++ [x]) ++ l₂).Nodup := by simpa using hc.nodup
    have hnodup₁ : (l₁ ++ [x]).Nodup := hnodup.sublist (List.sublist_append_left _ _)
    rw [List.nodup_append] at hnodup₁
    exact hnodup₁.2.2 z hz x (List.mem_singleton.mpr rfl) (le_antisymm hzx hxz)
  have hright : (x :: l₂).filter (fun z ↦ decide (x ≤ z)) = x :: l₂ := by
    rw [List.filter_eq_self]
    intro z hz
    rw [decide_eq_true_iff]
    exact (h₂.mem_Icc z hz).1
  rw [hleft, hright, List.nil_append]

/-- The initial segment up to any element `x ∈ c` of a saturated chain `c` from `a` to `b` is a
saturated chain from `a` to `x`. -/
theorem IsSaturatedChain.init {a b x : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) :
    IsSaturatedChain a x (saturatedChainInit c x) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hc.exists_append_cons hx
  rw [init_eq_append_singleton h₁ h₂]
  exact h₁

/-- The terminal segment starting from any element `x ∈ c` of a saturated chain `c` from `a` to
`b` is a saturated chain from `x` to `b`. -/
theorem IsSaturatedChain.tail {a b x : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) :
    IsSaturatedChain x b (saturatedChainTail c x) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hc.exists_append_cons hx
  rw [hc.tail_eq_cons h₁ h₂]
  exact h₂

/-- Splitting a saturated chain `c` at `x ∈ c` into initial and terminal segments and
concatenating recovers `c`. -/
theorem IsSaturatedChain.concat_init_tail {a b x : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) :
    saturatedChainConcat (saturatedChainInit c x) (saturatedChainTail c x) = c := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hc.exists_append_cons hx
  rw [init_eq_append_singleton h₁ h₂, hc.tail_eq_cons h₁ h₂]
  simp [saturatedChainConcat]

private lemma saturatedChainSub_eq_init_tail (c : List P) (x y : P) :
    saturatedChainSub c x y = saturatedChainInit (saturatedChainTail c x) y := by
  classical
  simp only [saturatedChainSub, saturatedChainInit, saturatedChainTail, List.filter_filter]
  congr 1
  ext z
  simp [Bool.and_comm]

private lemma saturatedChainTail_tail_of_le (c : List P) {x y : P} (hxy : x ≤ y) :
    saturatedChainTail (saturatedChainTail c x) y = saturatedChainTail c y := by
  classical
  simp only [saturatedChainTail, List.filter_filter]
  congr 1
  ext z
  by_cases hyz : y ≤ z
  · simp [hyz, hxy.trans hyz]
  · simp [hyz]

/-- The interval subchain between any two elements `x, y ∈ c` with `x ≤ y` in a saturated chain
`c` is a saturated chain from `x` to `y`. -/
theorem IsSaturatedChain.sub {a b x y : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y) :
    IsSaturatedChain x y (saturatedChainSub c x y) := by
  rw [saturatedChainSub_eq_init_tail]
  exact (hc.tail hx).init (mem_saturatedChainTail.mpr ⟨hy, hxy⟩)

/-- Splitting a saturated chain `c` at `x ≤ y` in `c` into initial, interval, and terminal
segments and concatenating recovers `c`. -/
theorem IsSaturatedChain.concat_init_sub_tail {a b x y : P} {c : List P}
    (hc : IsSaturatedChain a b c) (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y) :
    saturatedChainConcat
        (saturatedChainConcat (saturatedChainInit c x) (saturatedChainSub c x y))
        (saturatedChainTail c y) = c := by
  have hsub_ne : saturatedChainSub c x y ≠ [] := (hc.sub hx hy hxy).ne_nil
  rw [saturatedChainConcat_assoc hsub_ne, saturatedChainSub_eq_init_tail,
    ← saturatedChainTail_tail_of_le c hxy,
    (hc.tail hx).concat_init_tail (mem_saturatedChainTail.mpr ⟨hy, hxy⟩),
    hc.concat_init_tail hx]

end SaturatedChainProperties

/-! ### Maximal Chains and Faces of the Proper Part Order Complex -/

section MaximalChains

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Every maximal chain in a bounded poset `P` contains `⊥`. -/
theorem IsMaximalChain.bot_mem {l : List P} (hl : IsMaximalChain l) : (⊥ : P) ∈ l :=
  List.mem_of_head? hl.2.1

/-- Every maximal chain in a bounded poset `P` contains `⊤`. -/
theorem IsMaximalChain.top_mem {l : List P} (hl : IsMaximalChain l) : (⊤ : P) ∈ l :=
  List.mem_of_getLast? hl.2.2

/-- The list of elements of `c` belonging to `ProperPart P`, preserving order. -/
@[expose] noncomputable def properPartList (c : List P) : List (ProperPart P) := by
  classical exact c.filterMap fun x ↦
    if hx : x ≠ ⊥ ∧ x ≠ ⊤ then some (⟨x, hx⟩ : ProperPart P) else none

theorem properPartList_def (c : List P) :
    properPartList c = by
      classical exact c.filterMap fun x ↦
        if hx : x ≠ ⊥ ∧ x ≠ ⊤ then some (⟨x, hx⟩ : ProperPart P) else none :=
  rfl

@[simp]
theorem mem_properPartList {c : List P} {z : ProperPart P} :
    z ∈ properPartList c ↔ z.1 ∈ c := by
  classical
  simp only [properPartList, List.mem_filterMap]
  constructor
  · rintro ⟨x, hxc, hx⟩
    by_cases hp : x ≠ ⊥ ∧ x ≠ ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hp)] at hx
      injection hx with hxz
      subst hxz
      exact hxc
    · rw [dite_eq_right_of_eq_false (eq_false hp)] at hx
      cases hx
  · intro hzc
    refine ⟨z.1, hzc, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true z.2)]
    exact congrArg some (ProperPart.ext rfl)

/-- The finite set of elements in `ProperPart P` belonging to a maximal chain `l`. -/
@[expose] noncomputable def IsMaximalChain.properPartFinset [DecidableEq P] {l : List P}
    (_hl : IsMaximalChain l) : Finset (ProperPart P) :=
  (properPartList l).toFinset

theorem IsMaximalChain.properPartFinset_def [DecidableEq P] {l : List P}
    (hl : IsMaximalChain l) :
    hl.properPartFinset = (properPartList l).toFinset :=
  rfl

@[simp]
theorem IsMaximalChain.mem_properPartFinset [DecidableEq P] {l : List P}
    (hl : IsMaximalChain l) {z : ProperPart P} :
    z ∈ hl.properPartFinset ↔ z.1 ∈ l := by
  simp [IsMaximalChain.properPartFinset]

/-- Any maximal chain of length greater than `2` (i.e., with at least three elements) has a
nonempty intersection with `ProperPart P`. -/
theorem IsMaximalChain.properPartFinset_nonempty_of_two_lt_length [DecidableEq P] {l : List P}
    (hl : IsMaximalChain l) (hlen : 2 < l.length) :
    hl.properPartFinset.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsub : l.toFinset ⊆ ({⊥, ⊤} : Finset P) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hbot : x = ⊥
    · simp [hbot]
    · by_cases htop : x = ⊤
      · simp [htop]
      · have hmem : (⟨x, ⟨hbot, htop⟩⟩ : ProperPart P) ∈ hl.properPartFinset :=
          hl.mem_properPartFinset.mpr hx
        rw [h] at hmem
        exact absurd hmem (Finset.notMem_empty _)
  have hcard1 : l.toFinset.card ≤ ({⊥, ⊤} : Finset P).card := Finset.card_le_card hsub
  have hcard2 : ({⊥, ⊤} : Finset P).card ≤ 2 := Finset.card_le_two
  have hcard3 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl.nodup
  omega

/-- Whenever `hl.properPartFinset` is nonempty, it defines a simplex in the order complex
`TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart P)`. -/
theorem IsMaximalChain.properPartFinset_mem_orderComplex [DecidableEq P] {l : List P}
    (hl : IsMaximalChain l) (hne : hl.properPartFinset.Nonempty) :
    hl.properPartFinset ∈ TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart P) := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
  refine ⟨hne, fun u hu v hv _ ↦ ?_⟩
  rw [Finset.mem_coe, hl.mem_properPartFinset] at hu hv
  have hu' : u.1 ∈ l.toFinset := List.mem_toFinset.mpr hu
  have hv' : v.1 ∈ l.toFinset := List.mem_toFinset.mpr hv
  exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hl.mem_orderComplex hu' hv'

/-- Any maximal chain of length greater than `2` yields a simplex in
`TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart P)`. -/
theorem IsMaximalChain.properPartFinset_mem_orderComplex_of_two_lt_length [DecidableEq P]
    {l : List P} (hl : IsMaximalChain l) (hlen : 2 < l.length) :
    hl.properPartFinset ∈ TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart P) :=
  hl.properPartFinset_mem_orderComplex (hl.properPartFinset_nonempty_of_two_lt_length hlen)

end MaximalChains

/-! ### Non-Degenerate Witness on the Boolean Lattice `Finset (Fin 3)` -/

section BooleanLatticeWitness

private lemma finset3_empty_covBy_singleton0 :
    (∅ : Finset (Fin 3)) ⋖ ({0} : Finset (Fin 3)) := by
  refine ⟨by decide, fun w h1 h2 ↦ ?_⟩
  have hc1 : (∅ : Finset (Fin 3)).card < w.card := Finset.card_lt_card h1
  have hc2 : w.card < ({0} : Finset (Fin 3)).card := Finset.card_lt_card h2
  simp only [Finset.card_empty, Finset.card_singleton] at hc1 hc2
  omega

private lemma finset3_singleton0_covBy_pair01 :
    ({0} : Finset (Fin 3)) ⋖ ({0, 1} : Finset (Fin 3)) := by
  refine ⟨by decide, fun w h1 h2 ↦ ?_⟩
  have hc1 : ({0} : Finset (Fin 3)).card < w.card := Finset.card_lt_card h1
  have hc2 : w.card < ({0, 1} : Finset (Fin 3)).card := Finset.card_lt_card h2
  simp at hc1 hc2
  omega

private lemma finset3_pair01_covBy_univ :
    ({0, 1} : Finset (Fin 3)) ⋖ (Finset.univ : Finset (Fin 3)) := by
  refine ⟨by decide, fun w h1 h2 ↦ ?_⟩
  have hc1 : ({0, 1} : Finset (Fin 3)).card < w.card := Finset.card_lt_card h1
  have hc2 : w.card < (Finset.univ : Finset (Fin 3)).card := Finset.card_lt_card h2
  simp at hc1 hc2
  omega

/-- Concrete non-degenerate witness on the boolean lattice `Finset (Fin 3)`: the chain
`[∅, {0}, {0, 1}, Finset.univ]` is a maximal chain of length `3`, splits cleanly at `{0, 1}` via
`saturatedChainInit`, `saturatedChainTail`, and `saturatedChainConcat`, and yields a `2`-element
simplex in `orderComplex (ProperPart (Finset (Fin 3)))`. -/
theorem witness_bool3_maximalChain :
    let c : List (Finset (Fin 3)) := [∅, {0}, {0, 1}, Finset.univ]
    ∃ hc : IsMaximalChain c,
      saturatedChainLength c = 3 ∧
      saturatedChainInit c {0, 1} = [∅, {0}, {0, 1}] ∧
      saturatedChainTail c {0, 1} = [{0, 1}, Finset.univ] ∧
      saturatedChainConcat (saturatedChainInit c {0, 1}) (saturatedChainTail c {0, 1}) = c ∧
      hc.properPartFinset.card = 2 ∧
      hc.properPartFinset ∈
        TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart (Finset (Fin 3))) := by
  intro c
  have hc : IsMaximalChain c := by
    rw [isMaximalChain_def, Finset.bot_eq_empty, Finset.top_eq_univ]
    refine isSaturatedChain_cons_cons.mpr ⟨finset3_empty_covBy_singleton0, ?_⟩
    refine isSaturatedChain_cons_cons.mpr ⟨finset3_singleton0_covBy_pair01, ?_⟩
    refine isSaturatedChain_cons_cons.mpr ⟨finset3_pair01_covBy_univ, ?_⟩
    exact isSaturatedChain_singleton.mpr rfl
  refine ⟨hc, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saturatedChainInit_eq_filter]
    decide
  · rw [saturatedChainTail_eq_filter]
    decide
  · exact hc.concat_init_tail (by decide)
  · have hp0 : ({0} : Finset (Fin 3)) ≠ ⊥ ∧ ({0} : Finset (Fin 3)) ≠ ⊤ := by
      rw [Finset.bot_eq_empty, Finset.top_eq_univ]
      decide
    have hp01 : ({0, 1} : Finset (Fin 3)) ≠ ⊥ ∧ ({0, 1} : Finset (Fin 3)) ≠ ⊤ := by
      rw [Finset.bot_eq_empty, Finset.top_eq_univ]
      decide
    let u0 : ProperPart (Finset (Fin 3)) := ⟨{0}, hp0⟩
    let u01 : ProperPart (Finset (Fin 3)) := ⟨{0, 1}, hp01⟩
    have hne : u0 ≠ u01 := by
      intro h
      have hv : ({0} : Finset (Fin 3)) = {0, 1} := congrArg Subtype.val h
      revert hv
      decide
    have heq : hc.properPartFinset = {u0, u01} := by
      ext z
      rw [IsMaximalChain.mem_properPartFinset, Finset.mem_insert, Finset.mem_singleton]
      have heq1 : z = u0 ↔ z.1 = {0} :=
        ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ ProperPart.ext h⟩
      have heq2 : z = u01 ↔ z.1 = {0, 1} :=
        ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ ProperPart.ext h⟩
      rw [heq1, heq2]
      have hzmem : z.1 ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))) ↔
          z.1 = ∅ ∨ z.1 = {0} ∨ z.1 = {0, 1} ∨ z.1 = Finset.univ := by
        simp
      have hsbot : z.1 ≠ ∅ := Finset.bot_eq_empty (α := Fin 3) ▸ z.2.1
      have hstop : z.1 ≠ Finset.univ := Finset.top_eq_univ (α := Fin 3) ▸ z.2.2
      change z.1 ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))) ↔
        z.1 = {0} ∨ z.1 = {0, 1}
      rw [hzmem]
      tauto
    rw [heq, Finset.card_pair hne]
  · exact hc.properPartFinset_mem_orderComplex_of_two_lt_length (by decide)

end BooleanLatticeWitness

end Order
