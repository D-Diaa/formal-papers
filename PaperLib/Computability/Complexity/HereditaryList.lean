module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hereditary Finite List Superstructures and Polynomial-Time Bit Encodings

This module formalizes the hereditary finite list superstructure `Computability.HWList α` over an
arbitrary urelement type `α : Type u`, together with structural operations (`isAtom`, `isList`,
`isNil`, `children`, `arity`, `headD`, `tail`, `cons`), inductive elimination
(`HWList.listInduction`), rank (`HWList.rank`) with strong rank induction
(`HWList.rank_induction`), subnode counts (`HWList.subnodeCount`), a balanced 2-bit-token
prefix-free encoding `Computability.encodeHWBits`, and the polynomial-time hereditary finite list
encoding interface `Computability.IsPolyHWListEncoding`.

## Main declarations

- **Carrier and structural API**: `Computability.HWList`, `Computability.instDecidableEqHWList`,
  `Computability.instInhabitedHWList`, `Computability.HWList.listInduction`,
  `Computability.HWList.isAtom`, `Computability.HWList.isList`, `Computability.HWList.isNil`,
  `Computability.HWList.children`, `Computability.HWList.arity`, `Computability.HWList.headD`,
  `Computability.HWList.tail`, `Computability.HWList.cons`.
- **Rank and size measures**: `Computability.HWList.rank`,
  `Computability.HWList.rank_add_one_le_of_mem`, `Computability.HWList.rank_lt_of_mem_children`,
  `Computability.HWList.rank_induction`, `Computability.HWList.subnodeCount`,
  `Computability.HWList.one_le_subnodeCount`.
- **Prefix-free 2-bit-token encoding**: `Computability.encodeAtomBits`,
  `Computability.encodeHWBits`, `Computability.four_le_length_encodeHWBits`,
  `Computability.length_encodeHWBits_list`, `Computability.sum_length_encodeHWBits_le_list`,
  `Computability.rank_le_length_encodeHWBits`,
  `Computability.subnodeCount_le_length_encodeHWBits`,
  `Computability.encodeHWBits_prefix_inj`, `Computability.encodeHWBits_injective`.
- **Polynomial-time encoding interface and instantiation**: `Computability.IsPolyHWListEncoding`,
  `Computability.isPolyHWListEncoding_encodeHWBits`, `Computability.hwList_witness`.
-/

public section

universe u

namespace Computability

/-! ### Section 1: Hereditary Finite List Carrier, Structural Operations, and Rank -/

/-- The hereditary finite list superstructure `HWList α` over urelements `α : Type u`, generated
inductively by atoms `.atom a` and finite lists `.list ws` of hereditary lists. -/
inductive HWList (α : Type u) : Type u
  | atom : α → HWList α
  | list : List (HWList α) → HWList α

/-- Canonical decidable equality instance on `HWList α` whenever `α` has decidable equality. -/
instance instDecidableEqHWList {α : Type u} [DecidableEq α] : DecidableEq (HWList α) :=
  let rec go : (p : (HWList α × HWList α) ⊕ (List (HWList α) × List (HWList α))) →
      Decidable (match p with | .inl (w₁, w₂) => w₁ = w₂ | .inr (xs, ys) => xs = ys)
    | .inl (.atom a, .atom b) =>
      if h : a = b then isTrue (congrArg HWList.atom h)
      else isFalse (fun heq ↦ h (HWList.atom.inj heq))
    | .inl (.atom _, .list _) => isFalse (fun h ↦ by cases h)
    | .inl (.list _, .atom _) => isFalse (fun h ↦ by cases h)
    | .inl (.list xs, .list ys) =>
      match go (.inr (xs, ys)) with
      | isTrue h => isTrue (congrArg HWList.list h)
      | isFalse h => isFalse (fun heq ↦ h (HWList.list.inj heq))
    | .inr ([], []) => isTrue rfl
    | .inr ([], _ :: _) => isFalse (fun h ↦ by cases h)
    | .inr (_ :: _, []) => isFalse (fun h ↦ by cases h)
    | .inr (x :: xs, y :: ys) =>
      match go (.inl (x, y)), go (.inr (xs, ys)) with
      | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hx, _ => isFalse (fun h ↦ hx (List.cons.inj h).1)
      | _, isFalse hxs => isFalse (fun h ↦ hxs (List.cons.inj h).2)
  termination_by p => match p with | .inl (w₁, _) => sizeOf w₁ | .inr (xs, _) => sizeOf xs
  fun w₁ w₂ ↦ go (.inl (w₁, w₂))

/-- Canonical inhabited instance on `HWList α`, given by the empty list `.list []`. -/
instance instInhabitedHWList {α : Type u} : Inhabited (HWList α) :=
  ⟨.list []⟩

namespace HWList

/-- Structural induction principle for `HWList α` with list-membership induction hypothesis. -/
@[elab_as_elim]
theorem listInduction {α : Type u} {P : HWList α → Prop}
    (atom : ∀ a : α, P (.atom a))
    (list : ∀ ws : List (HWList α), (∀ u ∈ ws, P u) → P (.list ws)) :
    ∀ w : HWList α, P w :=
  HWList.rec (motive_1 := P) (motive_2 := fun ws ↦ ∀ u ∈ ws, P u) atom list
    (fun _ hu ↦ nomatch hu)
    (fun hd _ ihd itl u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact ihd
      · exact itl u hmem)

/-- Boolean predicate testing whether a hereditary list is an atom. -/
def isAtom {α : Type u} : HWList α → Bool
  | .atom _ => true
  | .list _ => false

/-- Definitional unfolding of `Computability.HWList.isAtom`. -/
lemma isAtom_def {α : Type u} (w : HWList α) :
    w.isAtom = match w with | .atom _ => true | .list _ => false := by
  cases w <;> rfl

@[simp, grind =] lemma isAtom_atom {α : Type u} (a : α) : (HWList.atom a).isAtom = true := by rfl

@[simp, grind =] lemma isAtom_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).isAtom = false := by rfl

/-- Boolean predicate testing whether a hereditary list is a list node. -/
def isList {α : Type u} : HWList α → Bool
  | .atom _ => false
  | .list _ => true

/-- Definitional unfolding of `Computability.HWList.isList`. -/
lemma isList_def {α : Type u} (w : HWList α) :
    w.isList = match w with | .atom _ => false | .list _ => true := by
  cases w <;> rfl

@[simp, grind =] lemma isList_atom {α : Type u} (a : α) : (HWList.atom a).isList = false := by rfl

@[simp, grind =] lemma isList_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).isList = true := by rfl

/-- Boolean relation between `isAtom` and `isList`. -/
lemma isAtom_eq_not_isList {α : Type u} (w : HWList α) : w.isAtom = !w.isList := by
  cases w <;> rfl

/-- Boolean predicate testing whether a hereditary list is the empty list `.list []`. -/
def isNil {α : Type u} : HWList α → Bool
  | .list [] => true
  | _ => false

/-- Definitional unfolding of `Computability.HWList.isNil`. -/
lemma isNil_def {α : Type u} (w : HWList α) :
    w.isNil = match w with | .list [] => true | _ => false := by
  cases w with
  | atom _ => rfl
  | list ws => cases ws <;> rfl

@[simp, grind =] lemma isNil_atom {α : Type u} (a : α) : (HWList.atom a).isNil = false := by rfl

@[simp, grind =] lemma isNil_list_nil {α : Type u} :
    (HWList.list ([] : List (HWList α))).isNil = true := by rfl

@[simp, grind =] lemma isNil_list_cons {α : Type u} (x : HWList α) (xs : List (HWList α)) :
    (HWList.list (x :: xs)).isNil = false := by rfl

/-- `isNil` on a list node agrees with `List.isEmpty`. -/
lemma isNil_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).isNil = ws.isEmpty := by
  cases ws <;> rfl

/-- Immediate children of a hereditary list (`[]` for atoms, `ws` for `.list ws`). -/
def children {α : Type u} : HWList α → List (HWList α)
  | .atom _ => []
  | .list ws => ws

/-- Definitional unfolding of `Computability.HWList.children`. -/
lemma children_def {α : Type u} (w : HWList α) :
    w.children = match w with | .atom _ => [] | .list ws => ws := by
  cases w <;> rfl

@[simp, grind =] lemma children_atom {α : Type u} (a : α) :
    (HWList.atom a).children = [] := by rfl

@[simp, grind =] lemma children_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).children = ws := by rfl

/-- Number of immediate children of a hereditary list (`0` for atoms, `ws.length` for lists). -/
def arity {α : Type u} : HWList α → ℕ
  | .atom _ => 0
  | .list ws => ws.length

/-- Definitional unfolding of `Computability.HWList.arity`. -/
lemma arity_def {α : Type u} (w : HWList α) :
    w.arity = match w with | .atom _ => 0 | .list ws => ws.length := by
  cases w <;> rfl

@[simp, grind =] lemma arity_atom {α : Type u} (a : α) : (HWList.atom a).arity = 0 := by rfl

@[simp, grind =] lemma arity_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).arity = ws.length := by rfl

/-- `arity` coincides with the length of `children`. -/
lemma arity_eq_children_length {α : Type u} (w : HWList α) : w.arity = w.children.length := by
  cases w <;> rfl

/-- First element of a non-empty hereditary list, returning default `d` on atoms and `[]`. -/
def headD {α : Type u} (d : HWList α) : HWList α → HWList α
  | .list (x :: _) => x
  | _ => d

/-- Definitional unfolding of `Computability.HWList.headD`. -/
lemma headD_def {α : Type u} (d w : HWList α) :
    headD d w = match w with | .list (x :: _) => x | _ => d := by
  cases w with
  | atom _ => rfl
  | list ws => cases ws <;> rfl

@[simp, grind =] lemma headD_atom {α : Type u} (d : HWList α) (a : α) :
    headD d (HWList.atom a) = d := by rfl

@[simp, grind =] lemma headD_list_nil {α : Type u} (d : HWList α) :
    headD d (HWList.list []) = d := by rfl

@[simp, grind =] lemma headD_list_cons {α : Type u} (d x : HWList α) (xs : List (HWList α)) :
    headD d (HWList.list (x :: xs)) = x := by rfl

/-- Tail of a hereditary list, returning `.list []` on atoms and `.list []`. -/
def tail {α : Type u} : HWList α → HWList α
  | .list (_ :: xs) => .list xs
  | _ => .list []

/-- Definitional unfolding of `Computability.HWList.tail`. -/
lemma tail_def {α : Type u} (w : HWList α) :
    w.tail = match w with | .list (_ :: xs) => .list xs | _ => .list [] := by
  cases w with
  | atom _ => rfl
  | list ws => cases ws <;> rfl

@[simp, grind =] lemma tail_atom {α : Type u} (a : α) :
    (HWList.atom a).tail = HWList.list [] := by rfl

@[simp, grind =] lemma tail_list_nil {α : Type u} :
    (HWList.list ([] : List (HWList α))).tail = HWList.list [] := by rfl

@[simp, grind =] lemma tail_list_cons {α : Type u} (x : HWList α) (xs : List (HWList α)) :
    (HWList.list (x :: xs)).tail = HWList.list xs := by rfl

/-- Prepends `x` to the children of `w`, yielding `.list [x]` on atoms and `.list (x :: ws)` on
`.list ws`. -/
def cons {α : Type u} (x : HWList α) : HWList α → HWList α
  | .atom _ => .list [x]
  | .list ws => .list (x :: ws)

/-- Definitional unfolding of `Computability.HWList.cons`. -/
lemma cons_def {α : Type u} (x w : HWList α) :
    cons x w = match w with | .atom _ => .list [x] | .list ws => .list (x :: ws) := by
  cases w <;> rfl

@[simp, grind =] lemma cons_atom {α : Type u} (x : HWList α) (a : α) :
    cons x (HWList.atom a) = HWList.list [x] := by rfl

@[simp, grind =] lemma cons_list {α : Type u} (x : HWList α) (ws : List (HWList α)) :
    cons x (HWList.list ws) = HWList.list (x :: ws) := by rfl

@[simp, grind =] lemma isList_cons {α : Type u} (x w : HWList α) :
    (cons x w).isList = true := by
  cases w <;> rfl

@[simp, grind =] lemma isNil_cons {α : Type u} (x w : HWList α) :
    (cons x w).isNil = false := by
  cases w <;> rfl

@[simp, grind =] lemma headD_cons {α : Type u} (d x w : HWList α) :
    headD d (cons x w) = x := by
  cases w <;> rfl

/-- Taking the `tail` of `cons x w` recovers `w` whenever `w` is a list node. -/
lemma tail_cons_of_isList {α : Type u} {x w : HWList α} (hw : w.isList = true) :
    (cons x w).tail = w := by
  cases w with
  | atom _ => simp at hw
  | list ws => rfl

mutual
  private def rankAux {α : Type u} : HWList α → ℕ
    | .atom _ => 0
    | .list ws => rankListAux ws

  private def rankListAux {α : Type u} : List (HWList α) → ℕ
    | [] => 0
    | w :: ws => max (rankAux w + 1) (rankListAux ws)
end

/-- Structural rank (depth) of a hereditary list: `0` on atoms and `[]`, and
`1 + max_{u ∈ ws} rank u` on non-empty `.list ws`. -/
def rank {α : Type u} (w : HWList α) : ℕ :=
  rankAux w

private lemma rankListAux_eq_foldr {α : Type u} (ws : List (HWList α)) :
    rankListAux ws = ws.foldr (fun u m ↦ max (u.rank + 1) m) 0 := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    change max (u.rank + 1) (rankListAux us) = max (u.rank + 1) (us.foldr _ 0)
    rw [ih]

/-- Definitional unfolding of `Computability.HWList.rank`. -/
lemma rank_def {α : Type u} (w : HWList α) :
    w.rank = match w with
      | .atom _ => 0
      | .list ws => ws.foldr (fun u m ↦ max (u.rank + 1) m) 0 := by
  cases w with
  | atom _ => rfl
  | list ws => exact rankListAux_eq_foldr ws

@[simp, grind =] lemma rank_atom {α : Type u} (a : α) : (HWList.atom a).rank = 0 := by rfl

@[simp, grind =] lemma rank_list_nil {α : Type u} :
    (HWList.list ([] : List (HWList α))).rank = 0 := by rfl

@[simp, grind =] lemma rank_list_cons {α : Type u} (u : HWList α) (ws : List (HWList α)) :
    (HWList.list (u :: ws)).rank = max (u.rank + 1) (HWList.list ws).rank := by rfl

/-- Foldr formula for `rank` on a list node `.list ws`. -/
lemma rank_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).rank = ws.foldr (fun u m ↦ max (u.rank + 1) m) 0 :=
  rankListAux_eq_foldr ws

/-- Every immediate child `u ∈ ws` satisfies `u.rank + 1 ≤ (HWList.list ws).rank`. -/
theorem rank_add_one_le_of_mem {α : Type u} {u : HWList α} {ws : List (HWList α)}
    (hu : u ∈ ws) : u.rank + 1 ≤ (HWList.list ws).rank := by
  induction ws with
  | nil => cases hu
  | cons v vs ih =>
    rw [rank_list_cons]
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Every immediate child `u ∈ ws` has strictly smaller rank than `HWList.list ws`. -/
theorem rank_lt_of_mem_children {α : Type u} {u : HWList α} {ws : List (HWList α)}
    (hu : u ∈ ws) : u.rank < (HWList.list ws).rank :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self u.rank) (rank_add_one_le_of_mem hu)

/-- Strong induction principle on `HWList.rank`. -/
@[elab_as_elim]
theorem rank_induction {α : Type u} {P : HWList α → Prop}
    (h : ∀ w : HWList α, (∀ v : HWList α, v.rank < w.rank → P v) → P w) :
    ∀ w : HWList α, P w := by
  have hmain : ∀ n : ℕ, ∀ w : HWList α, w.rank ≤ n → P w := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw
      exact h w fun v hv ↦ ih v.rank (Nat.lt_of_lt_of_le hv hw) v le_rfl
  exact fun w ↦ hmain w.rank w le_rfl

mutual
  private def subnodeCountAux {α : Type u} : HWList α → ℕ
    | .atom _ => 1
    | .list ws => 1 + subnodeCountListAux ws

  private def subnodeCountListAux {α : Type u} : List (HWList α) → ℕ
    | [] => 0
    | w :: ws => subnodeCountAux w + subnodeCountListAux ws
end

/-- Total number of AST nodes (atoms and list constructors) in a hereditary list. -/
def subnodeCount {α : Type u} (w : HWList α) : ℕ :=
  subnodeCountAux w

private lemma subnodeCountListAux_eq_sum {α : Type u} (ws : List (HWList α)) :
    subnodeCountListAux ws = (ws.map subnodeCount).sum := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    change u.subnodeCount + subnodeCountListAux us = u.subnodeCount + (us.map subnodeCount).sum
    rw [ih]

/-- Definitional unfolding of `Computability.HWList.subnodeCount`. -/
lemma subnodeCount_def {α : Type u} (w : HWList α) :
    w.subnodeCount = match w with
      | .atom _ => 1
      | .list ws => 1 + (ws.map subnodeCount).sum := by
  cases w with
  | atom _ => rfl
  | list ws => exact congrArg (1 + ·) (subnodeCountListAux_eq_sum ws)

@[simp, grind =] lemma subnodeCount_atom {α : Type u} (a : α) :
    (HWList.atom a).subnodeCount = 1 := by rfl

@[simp, grind =] lemma subnodeCount_list_nil {α : Type u} :
    (HWList.list ([] : List (HWList α))).subnodeCount = 1 := by rfl

@[simp, grind =] lemma subnodeCount_list_cons {α : Type u} (u : HWList α) (ws : List (HWList α)) :
    (HWList.list (u :: ws)).subnodeCount = u.subnodeCount + (HWList.list ws).subnodeCount := by
  change 1 + (u.subnodeCount + subnodeCountListAux ws) =
    u.subnodeCount + (1 + subnodeCountListAux ws)
  omega

/-- Sum formula for `subnodeCount` on `.list ws`. -/
lemma subnodeCount_list {α : Type u} (ws : List (HWList α)) :
    (HWList.list ws).subnodeCount = 1 + (ws.map subnodeCount).sum :=
  congrArg (1 + ·) (subnodeCountListAux_eq_sum ws)

/-- Every hereditary list contains at least one AST node. -/
theorem one_le_subnodeCount {α : Type u} (w : HWList α) : 1 ≤ w.subnodeCount := by
  cases w <;> simp [subnodeCount_list]

end HWList

/-! ### Section 2: Balanced 2-Bit-Token Prefix-Free Encoding -/

/-- Encodes a bit string `bs` as an atom word `[true, false] ++ bs' ++ [true, true]`, escaping
each payload bit `b` as the 2-bit token `[false, b]`. -/
def encodeAtomBits (bs : List Bool) : List Bool :=
  [true, false] ++ bs.flatMap (fun b ↦ [false, b]) ++ [true, true]

/-- Definitional unfolding of `Computability.encodeAtomBits`. -/
lemma encodeAtomBits_def (bs : List Bool) :
    encodeAtomBits bs = [true, false] ++ bs.flatMap (fun b ↦ [false, b]) ++ [true, true] := by
  rfl

private lemma length_flatMap_pair (bs : List Bool) :
    (bs.flatMap fun b ↦ [false, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

/-- Exact length formula for `encodeAtomBits`. -/
@[simp, grind =]
lemma length_encodeAtomBits (bs : List Bool) :
    (encodeAtomBits bs).length = 2 * bs.length + 4 := by
  rw [encodeAtomBits_def, List.length_append, List.length_append, length_flatMap_pair]
  simp only [List.length_cons, List.length_nil]
  omega

mutual
  private def encodeHWBitsAux {α : Type u} (eAtom : α → List Bool) : HWList α → List Bool
    | .atom a => encodeAtomBits (eAtom a)
    | .list ws => [false, true] ++ encodeHWListAux eAtom ws ++ [false, false]

  private def encodeHWListAux {α : Type u} (eAtom : α → List Bool) :
      List (HWList α) → List Bool
    | [] => []
    | w :: ws => encodeHWBitsAux eAtom w ++ encodeHWListAux eAtom ws
end

/-- Balanced 2-bit-token prefix-free encoding of `HWList α` into `List Bool`, parameterized by an
atom encoder `eAtom : α → List Bool`. -/
def encodeHWBits {α : Type u} (eAtom : α → List Bool) (w : HWList α) : List Bool :=
  encodeHWBitsAux eAtom w

private lemma encodeHWListAux_eq_flatMap {α : Type u} (eAtom : α → List Bool)
    (ws : List (HWList α)) :
    encodeHWListAux eAtom ws = ws.flatMap (encodeHWBits eAtom) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change encodeHWBits eAtom w ++ encodeHWListAux eAtom ws =
      encodeHWBits eAtom w ++ ws.flatMap (encodeHWBits eAtom)
    rw [ih]

/-- Definitional unfolding of `Computability.encodeHWBits`. -/
lemma encodeHWBits_def {α : Type u} (eAtom : α → List Bool) (w : HWList α) :
    encodeHWBits eAtom w = match w with
      | .atom a => encodeAtomBits (eAtom a)
      | .list ws => [false, true] ++ ws.flatMap (encodeHWBits eAtom) ++ [false, false] := by
  cases w with
  | atom _ => rfl
  | list ws =>
    change [false, true] ++ encodeHWListAux eAtom ws ++ [false, false] = _
    rw [encodeHWListAux_eq_flatMap]

@[simp, grind =] lemma encodeHWBits_atom {α : Type u} (eAtom : α → List Bool) (a : α) :
    encodeHWBits eAtom (.atom a) = encodeAtomBits (eAtom a) := by
  rfl

@[simp, grind =] lemma encodeHWBits_list {α : Type u} (eAtom : α → List Bool)
    (ws : List (HWList α)) :
    encodeHWBits eAtom (.list ws) =
      [false, true] ++ ws.flatMap (encodeHWBits eAtom) ++ [false, false] := by
  change [false, true] ++ encodeHWListAux eAtom ws ++ [false, false] = _
  rw [encodeHWListAux_eq_flatMap]

private lemma length_flatMap_eq_sum_map {β : Type u} (f : β → List Bool) (xs : List β) :
    (xs.flatMap f).length = (xs.map fun x ↦ (f x).length).sum := by
  simp [List.length_flatMap]

/-- Exact bit-length of `encodeHWBits eAtom (.list ws)`. -/
theorem length_encodeHWBits_list {α : Type u} (eAtom : α → List Bool) (ws : List (HWList α)) :
    (encodeHWBits eAtom (.list ws)).length =
      4 + (ws.map fun u ↦ (encodeHWBits eAtom u).length).sum := by
  rw [encodeHWBits_list, List.length_append, List.length_append, length_flatMap_eq_sum_map]
  simp only [List.length_cons, List.length_nil]
  omega

/-- Every `encodeHWBits` codeword has length at least `4`. -/
theorem four_le_length_encodeHWBits {α : Type u} (eAtom : α → List Bool) (w : HWList α) :
    4 ≤ (encodeHWBits eAtom w).length := by
  cases w with
  | atom a => rw [encodeHWBits_atom, length_encodeAtomBits]; omega
  | list ws => rw [length_encodeHWBits_list]; omega

/-- Every `encodeHWBits` codeword is non-empty (length at least `1`). -/
theorem one_le_length_encodeHWBits {α : Type u} (eAtom : α → List Bool) (w : HWList α) :
    1 ≤ (encodeHWBits eAtom w).length :=
  Nat.le_trans (by decide) (four_le_length_encodeHWBits eAtom w)

/-- Every `encodeHWBits` codeword has even bit-length. -/
theorem length_encodeHWBits_even {α : Type u} (eAtom : α → List Bool) (w : HWList α) :
    (encodeHWBits eAtom w).length % 2 = 0 := by
  induction w using HWList.listInduction with
  | atom a => rw [encodeHWBits_atom, length_encodeAtomBits]; omega
  | list ws ih =>
    rw [length_encodeHWBits_list]
    have hsum : (ws.map fun u ↦ (encodeHWBits eAtom u).length).sum % 2 = 0 := by
      induction ws with
      | nil => simp
      | cons u us ihus =>
        have hu := ih u List.mem_cons_self
        have hus := ihus fun v hv ↦ ih v (List.mem_cons_of_mem u hv)
        simp only [List.map_cons, List.sum_cons]
        omega
    omega

/-- The sum of child codeword lengths is bounded by the parent list codeword length. -/
theorem sum_length_encodeHWBits_le_list {α : Type u} (eAtom : α → List Bool)
    (ws : List (HWList α)) :
    (ws.map fun u ↦ (encodeHWBits eAtom u).length).sum ≤
      (encodeHWBits eAtom (.list ws)).length := by
  rw [length_encodeHWBits_list]; omega

/-- Structural rank is bounded by bit-length under `encodeHWBits`. -/
theorem rank_le_length_encodeHWBits {α : Type u} (eAtom : α → List Bool) (w : HWList α) :
    w.rank ≤ (encodeHWBits eAtom w).length := by
  induction w using HWList.listInduction with
  | atom _ => simp [HWList.rank_atom]
  | list ws ih =>
    rw [HWList.rank_list, length_encodeHWBits_list]
    have hfold : ∀ us : List (HWList α), (∀ u ∈ us, u.rank ≤ (encodeHWBits eAtom u).length) →
        us.foldr (fun u m ↦ max (u.rank + 1) m) 0 ≤
          1 + (us.map fun u ↦ (encodeHWBits eAtom u).length).sum := by
      intro us hus
      induction us with
      | nil => simp
      | cons u vs ihvs =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hu := hus u List.mem_cons_self
        have hvs := ihvs fun v hv ↦ hus v (List.mem_cons_of_mem u hv)
        exact max_le (by omega) (by omega)
    exact (hfold ws ih).trans (by omega)

/-- Subnode count is bounded by bit-length under `encodeHWBits`. -/
theorem subnodeCount_le_length_encodeHWBits {α : Type u} (eAtom : α → List Bool) (w : HWList α) :
    w.subnodeCount ≤ (encodeHWBits eAtom w).length := by
  induction w using HWList.listInduction with
  | atom a =>
    rw [HWList.subnodeCount_atom, encodeHWBits_atom, length_encodeAtomBits]; omega
  | list ws ih =>
    rw [HWList.subnodeCount_list, length_encodeHWBits_list]
    have hsum : (ws.map HWList.subnodeCount).sum ≤
        (ws.map fun u ↦ (encodeHWBits eAtom u).length).sum := by
      induction ws with
      | nil => simp
      | cons u vs ihvs =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (ih u List.mem_cons_self)
          (ihvs fun v hv ↦ ih v (List.mem_cons_of_mem u hv))
    omega

private lemma encodeAtomBits_payload_prefix_inj {bs₁ bs₂ r₁ r₂ : List Bool}
    (h : bs₁.flatMap (fun b ↦ [false, b]) ++ [true, true] ++ r₁ =
      bs₂.flatMap (fun b ↦ [false, b]) ++ [true, true] ++ r₂) :
    bs₁ = bs₂ ∧ r₁ = r₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => simpa using h
    | cons _ _ => simp at h
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at h
    | cons b₂ bs₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨hbs, hr⟩ := ih ht
      exact ⟨congrArg (b₁ :: ·) hbs, hr⟩

/-- Self-delimiting prefix-freeness of `encodeHWBits`: whenever `eAtom` is injective, matching
prefixes `encodeHWBits eAtom w₁ ++ r₁ = encodeHWBits eAtom w₂ ++ r₂` force `w₁ = w₂` and
`r₁ = r₂`. -/
theorem encodeHWBits_prefix_inj {α : Type u} {eAtom : α → List Bool}
    (he : Function.Injective eAtom) {w₁ w₂ : HWList α} {r₁ r₂ : List Bool}
    (h : encodeHWBits eAtom w₁ ++ r₁ = encodeHWBits eAtom w₂ ++ r₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  induction w₁ using HWList.listInduction generalizing w₂ r₁ r₂ with
  | atom a₁ =>
    cases w₂ with
    | list _ => simp [encodeAtomBits_def] at h
    | atom a₂ =>
      simp only [encodeHWBits_atom, encodeAtomBits_def, List.append_assoc, List.cons_append,
        List.nil_append, List.cons.injEq, true_and] at h
      have h' : (eAtom a₁).flatMap (fun b ↦ [false, b]) ++ [true, true] ++ r₁ =
          (eAtom a₂).flatMap (fun b ↦ [false, b]) ++ [true, true] ++ r₂ := by
        simpa [List.append_assoc] using h
      obtain ⟨hbits, hr⟩ := encodeAtomBits_payload_prefix_inj h'
      exact ⟨congrArg HWList.atom (he hbits), hr⟩
  | list ws₁ ih =>
    cases w₂ with
    | atom _ => simp [encodeAtomBits_def] at h
    | list ws₂ =>
      simp only [encodeHWBits_list, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      have hlist : ∀ (us₁ us₂ : List (HWList α)) (s₁ s₂ : List Bool),
          (∀ u ∈ us₁, ∀ v s₁' s₂',
            encodeHWBits eAtom u ++ s₁' = encodeHWBits eAtom v ++ s₂' → u = v ∧ s₁' = s₂') →
          us₁.flatMap (encodeHWBits eAtom) ++ [false, false] ++ s₁ =
            us₂.flatMap (encodeHWBits eAtom) ++ [false, false] ++ s₂ →
          us₁ = us₂ ∧ s₁ = s₂ := by
        intro us₁
        induction us₁ with
        | nil =>
          intro us₂ s₁ s₂ _ heq
          cases us₂ with
          | nil => simpa using heq
          | cons v₂ _ => cases v₂ <;> simp [encodeAtomBits_def] at heq
        | cons u₁ us₁ ihus =>
          intro us₂ s₁ s₂ hus₁ heq
          cases us₂ with
          | nil => cases u₁ <;> simp [encodeAtomBits_def] at heq
          | cons v₂ vs₂ =>
            simp only [List.flatMap_cons, List.append_assoc] at heq
            have hhead := hus₁ u₁ List.mem_cons_self v₂
              (us₁.flatMap (encodeHWBits eAtom) ++ [false, false] ++ s₁)
              (vs₂.flatMap (encodeHWBits eAtom) ++ [false, false] ++ s₂)
              (by simpa [List.append_assoc] using heq)
            obtain ⟨rfl, hrest⟩ := hhead
            have htail := ihus vs₂ s₁ s₂ (fun w hw ↦ hus₁ w (List.mem_cons_of_mem u₁ hw))
              (by simpa [List.append_assoc] using hrest)
            exact ⟨congrArg (u₁ :: ·) htail.1, htail.2⟩
      have h' : ws₁.flatMap (encodeHWBits eAtom) ++ [false, false] ++ r₁ =
          ws₂.flatMap (encodeHWBits eAtom) ++ [false, false] ++ r₂ := by
        simpa [List.append_assoc] using h
      obtain ⟨hws, hr⟩ := hlist ws₁ ws₂ r₁ r₂ ih h'
      exact ⟨congrArg HWList.list hws, hr⟩

/-- Injectivity of `encodeHWBits eAtom` whenever `eAtom` is injective. -/
theorem encodeHWBits_injective {α : Type u} {eAtom : α → List Bool}
    (he : Function.Injective eAtom) : Function.Injective (encodeHWBits eAtom) := by
  intro w₁ w₂ h
  have h' : encodeHWBits eAtom w₁ ++ [] = encodeHWBits eAtom w₂ ++ [] := by simpa using h
  exact (encodeHWBits_prefix_inj he h').1

/-! ### Section 3: Polynomial-Time Hereditary List Encodings -/

/-- Typeclass capturing an injective, polynomially length-bounded encoding `e : HWList M → List Γ`
over a finite alphabet `Γ` supporting polynomial-time list inspection (`isList`, `isNil`) and
decomposition (`headD`, `tail`). -/
class IsPolyHWListEncoding {M Γ : Type} [Finite Γ] (e : HWList M → List Γ)
    (falseAtom : M) : Prop where
  /-- The encoding `e` is injective on `HWList M`. -/
  encode_injective : Function.Injective e
  /-- Every codeword has positive length (`≥ 1`). -/
  one_le_length : ∀ w : HWList M, 1 ≤ (e w).length
  /-- The parent list codeword length bounds the sum of its children's codeword lengths. -/
  sum_children_length_le : ∀ ws : List (HWList M),
    (ws.map fun u ↦ (e u).length).sum ≤ (e (.list ws)).length
  /-- Testing `HWList.isList` is computable in deterministic polynomial time under `e`. -/
  computable_isList : ComputableInPolyTime e encodeBool HWList.isList
  /-- Testing `HWList.isNil` is computable in deterministic polynomial time under `e`. -/
  computable_isNil : ComputableInPolyTime e encodeBool HWList.isNil
  /-- Extracting `HWList.headD (.atom falseAtom)` is computable in polynomial time under `e`. -/
  computable_headD : ComputableInPolyTime e e (HWList.headD (.atom falseAtom))
  /-- Extracting `HWList.tail` is computable in deterministic polynomial time under `e`. -/
  computable_tail : ComputableInPolyTime e e HWList.tail

section PolyHWListHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pheadD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).tail) := hf.comp computableInPolyTime_list_tail

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {hb : α → Bool} {hl : α → List Bool}
    (h1 : ComputableInPolyTime ea encodeBool hb) (h2 : ComputableInPolyTime ea id hl) :
    ComputableInPolyTime ea id (fun x ↦ hb x :: hl x) :=
  (h1.prodMk h2).comp computableInPolyTime_list_cons

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private def hwState (inAtom done : Bool) (depth outPairs : ℕ) : List Bool :=
  [inAtom, done] ++ List.replicate depth true ++ [false] ++ List.replicate outPairs true

private lemma length_hwState (inAtom done : Bool) (depth outPairs : ℕ) :
    (hwState inAtom done depth outPairs).length = 3 + depth + outPairs := by
  simp [hwState]; omega

private def hwStepPair (b₀ b₁ : Bool) (s : List Bool) : List Bool :=
  let inAtom := s.headD false
  let done := s.getD 1 false
  let dPos := s.getD 2 false
  let dGtOne := s.getD 3 false
  let rest := s.tail.tail
  let restInc := rest ++ [true]
  let restPopInc := rest.tail ++ [true]
  if done then s
  else if inAtom then
    if b₀ && b₁ then false :: (!dPos) :: restInc
    else true :: false :: restInc
  else if b₀ && !b₁ then true :: false :: restInc
  else if !b₀ && b₁ then false :: false :: (true :: restInc)
  else if !b₀ && !b₁ then
    if dPos then false :: (!dGtOne) :: restPopInc
    else false :: true :: restInc
  else s

private lemma hwStepPair_length (b₀ b₁ : Bool) {s : List Bool} (hs : 3 ≤ s.length) :
    3 ≤ (hwStepPair b₀ b₁ s).length ∧ (hwStepPair b₀ b₁ s).length ≤ s.length + 2 := by
  have htl : s.tail.tail.length = s.length - 2 := by simp; omega
  have htl3 : s.tail.tail.tail.length = s.length - 3 := by simp; omega
  dsimp only [hwStepPair]
  split_ifs <;> simp [htl] <;> omega

private lemma replicate_true_succ (n : ℕ) :
    List.replicate (n + 1) true = List.replicate n true ++ [true] := by
  rw [List.replicate_add]; rfl

private lemma hwStepPair_done (b₀ b₁ inAtom : Bool) (depth outPairs : ℕ) :
    hwStepPair b₀ b₁ (hwState inAtom true depth outPairs) =
      hwState inAtom true depth outPairs := by
  simp [hwStepPair, hwState]

private lemma hwStepPair_inAtom_close (depth outPairs : ℕ) :
    hwStepPair true true (hwState true false depth outPairs) =
      hwState false (decide (depth = 0)) depth (outPairs + 1) := by
  dsimp only [hwStepPair, hwState]
  simp only [List.cons_append, List.nil_append, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Bool.and_self, List.tail_cons,
    List.append_assoc]
  rw [replicate_true_succ (n := outPairs)]
  cases depth with
  | zero => simp
  | succ d => simp [List.replicate_succ]

private lemma hwStepPair_inAtom_bit (b : Bool) (depth outPairs : ℕ) :
    hwStepPair false b (hwState true false depth outPairs) =
      hwState true false depth (outPairs + 1) := by
  dsimp only [hwStepPair, hwState]
  simp only [List.cons_append, List.nil_append, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.tail_cons,
    List.append_assoc]
  rw [replicate_true_succ (n := outPairs)]

private lemma hwStepPair_openAtom (depth outPairs : ℕ) :
    hwStepPair true false (hwState false false depth outPairs) =
      hwState true false depth (outPairs + 1) := by
  dsimp only [hwStepPair, hwState]
  simp only [List.cons_append, List.nil_append, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self,
    List.tail_cons, List.append_assoc]
  rw [replicate_true_succ (n := outPairs)]

private lemma hwStepPair_openList (depth outPairs : ℕ) :
    hwStepPair false true (hwState false false depth outPairs) =
      hwState false false (depth + 1) (outPairs + 1) := by
  dsimp only [hwStepPair, hwState]
  simp only [List.cons_append, List.nil_append, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
    Bool.and_self, List.tail_cons, List.append_assoc]
  rw [List.replicate_succ (n := depth), replicate_true_succ (n := outPairs)]
  simp only [List.cons_append]

private lemma hwStepPair_closeList (d outPairs : ℕ) :
    hwStepPair false false (hwState false false (d + 1) outPairs) =
      hwState false (decide (d = 0)) d (outPairs + 1) := by
  cases d with
  | zero =>
    dsimp only [hwStepPair, hwState]
    rw [replicate_true_succ (n := outPairs)]
    simp
  | succ d =>
    dsimp only [hwStepPair, hwState]
    rw [List.replicate_succ (n := d + 1), List.replicate_succ (n := d),
      replicate_true_succ (n := outPairs)]
    simp [List.append_assoc]

private def runPairs (L : List Bool) (off : ℕ) : ℕ → List Bool → List Bool
  | 0, s => s
  | n + 1, s =>
    runPairs L (off + 2) n (hwStepPair (L.getD off false) (L.getD (off + 1) false) s)

private lemma runPairs_add (L : List Bool) (off a b : ℕ) (s : List Bool) :
    runPairs L off (a + b) s = runPairs L (off + 2 * a) b (runPairs L off a s) := by
  induction a generalizing off s with
  | zero => simp [runPairs]
  | succ a ih =>
    rw [Nat.succ_add, runPairs, ih (off + 2), show off + 2 + 2 * a = off + 2 * (a + 1) by omega]
    rfl

private lemma runPairs_done (L : List Bool) (off n : ℕ) (inAtom : Bool) (depth outPairs : ℕ) :
    runPairs L off n (hwState inAtom true depth outPairs) =
      hwState inAtom true depth outPairs := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => rw [runPairs, hwStepPair_done, ih]

private lemma getD_prefix_pair {pre A suf : List Bool} {i : ℕ} (hi : i < A.length) :
    (pre ++ A ++ suf).getD (pre.length + i) false = A.getD i false := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

private lemma getD_prefix_getElem {pre A suf : List Bool} {i : ℕ} (hi : i < A.length) :
    (pre ++ A ++ suf).getD (pre.length + i) false = A[i] := by
  rw [getD_prefix_pair hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private lemma runPairs_atomBits (pre bs suf : List Bool) (d p : ℕ) :
    runPairs (pre ++ bs.flatMap (fun b ↦ [false, b]) ++ suf) pre.length bs.length
        (hwState true false d p) =
      hwState true false d (p + bs.length) := by
  induction bs generalizing pre p with
  | nil => simp [runPairs]
  | cons b bs ih =>
    have hb0 : (pre ++ (b :: bs).flatMap (fun x ↦ [false, x]) ++ suf).getD pre.length false =
        false := by
      simp [List.getD_eq_getElem?_getD]
    have hb1 : (pre ++ (b :: bs).flatMap (fun x ↦ [false, x]) ++ suf).getD (pre.length + 1)
        false = b := by
      simp [List.getD_eq_getElem?_getD]
    rw [List.length_cons,
      show runPairs (pre ++ (b :: bs).flatMap (fun x ↦ [false, x]) ++ suf) pre.length
        (bs.length + 1) (hwState true false d p) =
        runPairs (pre ++ [false, b] ++ bs.flatMap (fun x ↦ [false, x]) ++ suf)
          (pre ++ [false, b]).length bs.length
          (hwStepPair false b (hwState true false d p)) by
        rw [runPairs, hb0, hb1]; simp [List.append_assoc]]
    rw [hwStepPair_inAtom_bit, ih (pre ++ [false, b]) (p + 1)]
    rw [Nat.add_assoc, Nat.add_comm 1 bs.length]

private lemma runPairs_hwBits {M : Type} (eAtom : M → List Bool) (u : HWList M)
    (pre suf : List Bool) (d p : ℕ) :
    runPairs (pre ++ encodeHWBits eAtom u ++ suf) pre.length ((encodeHWBits eAtom u).length / 2)
        (hwState false false d p) =
      hwState false (decide (d = 0)) d (p + (encodeHWBits eAtom u).length / 2) := by
  induction u using HWList.listInduction generalizing pre suf d p with
  | atom a =>
    set bs := eAtom a
    have hlen : (encodeHWBits eAtom (.atom a)).length / 2 = 1 + bs.length + 1 := by
      rw [encodeHWBits_atom, length_encodeAtomBits]; dsimp only [bs]; omega
    rw [hlen, runPairs_add, runPairs_add]
    have hopen0 : (pre ++ encodeHWBits eAtom (.atom a) ++ suf).getD pre.length false = true := by
      simp [encodeAtomBits_def, List.getD_eq_getElem?_getD]
    have hopen1 : (pre ++ encodeHWBits eAtom (.atom a) ++ suf).getD (pre.length + 1) false =
        false := by
      simp [encodeAtomBits_def, List.getD_eq_getElem?_getD]
    have hstep1 : runPairs (pre ++ encodeHWBits eAtom (.atom a) ++ suf) pre.length 1
        (hwState false false d p) = hwState true false d (p + 1) := by
      rw [runPairs, hopen0, hopen1]; exact hwStepPair_openAtom d p
    rw [hstep1]
    have heqL : pre ++ encodeHWBits eAtom (.atom a) ++ suf =
        (pre ++ [true, false]) ++ bs.flatMap (fun b ↦ [false, b]) ++
          ([true, true] ++ suf) := by
      simp [encodeHWBits_atom, encodeAtomBits_def, bs, List.append_assoc]
    have hpre1 : pre.length + 2 * 1 = (pre ++ [true, false]).length := by simp
    have hmid : runPairs (pre ++ encodeHWBits eAtom (.atom a) ++ suf) (pre.length + 2 * 1)
        bs.length (hwState true false d (p + 1)) = hwState true false d (p + 1 + bs.length) := by
      rw [heqL, hpre1]
      exact runPairs_atomBits (pre ++ [true, false]) bs ([true, true] ++ suf) d _
    rw [hmid]
    let P := pre ++ [true, false] ++ bs.flatMap (fun b ↦ [false, b])
    have hP_len : P.length = pre.length + 2 * (1 + bs.length) := by
      simp only [P, List.length_append, List.length_cons, List.length_nil, length_flatMap_pair]
      omega
    have heqP : pre ++ encodeHWBits eAtom (.atom a) ++ suf = P ++ [true, true] ++ suf := by
      simpa [P, List.append_assoc] using heqL
    have hcl0 : (pre ++ encodeHWBits eAtom (.atom a) ++ suf).getD
        (pre.length + 2 * (1 + bs.length)) false = true := by
      rw [heqP, ← hP_len]; simp
    have hcl1 : (pre ++ encodeHWBits eAtom (.atom a) ++ suf).getD
        (pre.length + 2 * (1 + bs.length) + 1) false = true := by
      rw [heqP, ← hP_len]; simp
    rw [runPairs, hcl0, hcl1, hwStepPair_inAtom_close]
    dsimp only [runPairs]; ring_nf
  | list ws ih =>
    let n := (ws.flatMap (encodeHWBits eAtom)).length / 2
    have hev_all : ∀ us : List (HWList M),
        (us.flatMap (encodeHWBits eAtom)).length % 2 = 0 := fun us ↦ by
      induction us with
      | nil => simp
      | cons u vs ihvs =>
        have hu := length_encodeHWBits_even eAtom u
        simp only [List.flatMap_cons, List.length_append]; omega
    have hlen : (encodeHWBits eAtom (.list ws)).length / 2 = 1 + n + 1 := by
      rw [encodeHWBits_list, List.length_append, List.length_append]
      have hev := hev_all ws
      simp only [List.length_cons, List.length_nil]
      omega
    rw [hlen, runPairs_add, runPairs_add]
    have hopen0 : (pre ++ encodeHWBits eAtom (.list ws) ++ suf).getD pre.length false =
        false := by
      simp [List.getD_eq_getElem?_getD]
    have hopen1 : (pre ++ encodeHWBits eAtom (.list ws) ++ suf).getD (pre.length + 1) false =
        true := by
      simp [List.getD_eq_getElem?_getD]
    have hstep1 : runPairs (pre ++ encodeHWBits eAtom (.list ws) ++ suf) pre.length 1
        (hwState false false d p) = hwState false false (d + 1) (p + 1) := by
      rw [runPairs, hopen0, hopen1]; exact hwStepPair_openList d p
    rw [hstep1]
    have hlist_run : ∀ (us : List (HWList M)) (pre' suf' : List Bool) (q : ℕ),
        (∀ u ∈ us, ∀ pre'' suf'' d' p',
          runPairs (pre'' ++ encodeHWBits eAtom u ++ suf'') pre''.length
              ((encodeHWBits eAtom u).length / 2) (hwState false false d' p') =
            hwState false (decide (d' = 0)) d' (p' + (encodeHWBits eAtom u).length / 2)) →
        runPairs (pre' ++ us.flatMap (encodeHWBits eAtom) ++ suf') pre'.length
            ((us.flatMap (encodeHWBits eAtom)).length / 2) (hwState false false (d + 1) q) =
          hwState false false (d + 1) (q + (us.flatMap (encodeHWBits eAtom)).length / 2) := by
      intro us
      induction us with
      | nil => intro pre' suf' q _; simp [runPairs]
      | cons u vs ihvs =>
        intro pre' suf' q hus
        have hu_even := length_encodeHWBits_even eAtom u
        have hvs_even := hev_all vs
        have hsplit : (List.flatMap (encodeHWBits eAtom) (u :: vs)).length / 2 =
            (encodeHWBits eAtom u).length / 2 + (vs.flatMap (encodeHWBits eAtom)).length / 2 := by
          simp only [List.flatMap_cons, List.length_append]; omega
        rw [hsplit, runPairs_add]
        have hu_res := hus u List.mem_cons_self pre'
          (vs.flatMap (encodeHWBits eAtom) ++ suf') (d + 1) q
        have heq1 : pre' ++ (u :: vs).flatMap (encodeHWBits eAtom) ++ suf' =
            pre' ++ encodeHWBits eAtom u ++ (vs.flatMap (encodeHWBits eAtom) ++ suf') := by
          simp [List.append_assoc]
        rw [heq1, hu_res]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
        have heq2 : pre' ++ encodeHWBits eAtom u ++ (vs.flatMap (encodeHWBits eAtom) ++ suf') =
            (pre' ++ encodeHWBits eAtom u) ++ vs.flatMap (encodeHWBits eAtom) ++ suf' := by
          simp [List.append_assoc]
        have hpre2 : pre'.length + 2 * ((encodeHWBits eAtom u).length / 2) =
            (pre' ++ encodeHWBits eAtom u).length := by
          rw [List.length_append]; omega
        rw [heq2, hpre2, ihvs (pre' ++ encodeHWBits eAtom u) suf'
          (q + (encodeHWBits eAtom u).length / 2) fun v hv ↦ hus v (List.mem_cons_of_mem u hv)]
        ring_nf
    have heqL : pre ++ encodeHWBits eAtom (.list ws) ++ suf =
        (pre ++ [false, true]) ++ ws.flatMap (encodeHWBits eAtom) ++
          ([false, false] ++ suf) := by
      simp [encodeHWBits_list, List.append_assoc]
    have hpre1 : pre.length + 2 * 1 = (pre ++ [false, true]).length := by simp
    have hmid : runPairs (pre ++ encodeHWBits eAtom (.list ws) ++ suf) (pre.length + 2 * 1) n
        (hwState false false (d + 1) (p + 1)) = hwState false false (d + 1) (p + 1 + n) := by
      rw [heqL, hpre1]
      exact hlist_run ws (pre ++ [false, true]) ([false, false] ++ suf) (p + 1) ih
    rw [hmid]
    let P := pre ++ [false, true] ++ ws.flatMap (encodeHWBits eAtom)
    have hev_ws : (ws.flatMap (encodeHWBits eAtom)).length = 2 * n := by
      have h0 := hev_all ws; dsimp only [n]; omega
    have hP_len : P.length = pre.length + 2 * (1 + n) := by
      simp only [P, List.length_append, List.length_cons, List.length_nil, hev_ws]
      omega
    have heqP : pre ++ encodeHWBits eAtom (.list ws) ++ suf = P ++ [false, false] ++ suf := by
      simp [P, List.append_assoc]
    have hcl0 : (pre ++ encodeHWBits eAtom (.list ws) ++ suf).getD
        (pre.length + 2 * (1 + n)) false = false := by
      rw [heqP, ← hP_len]; simp
    have hcl1 : (pre ++ encodeHWBits eAtom (.list ws) ++ suf).getD
        (pre.length + 2 * (1 + n) + 1) false = false := by
      rw [heqP, ← hP_len]; simp
    rw [runPairs, hcl0, hcl1, hwStepPair_closeList]
    dsimp only [runPairs]; ring_nf

private lemma hwStepPair_poly {α : Type} {ea : α → List Bool} :
    ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : (α × ℕ) × List Bool ↦
        hwStepPair ((ea q.1.1).getD (2 * (q.1.2 + 1)) false)
          ((ea q.1.1).getD (2 * (q.1.2 + 1) + 1) false) q.2) := by
  let enc := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hea : ComputableInPolyTime enc id (fun q : (α × ℕ) × List Bool ↦ ea q.1.1) :=
    (pfst.comp pfst).comp ((computableInPolyTime_id id).reencode fun _ ↦ rfl)
  have hk1 : ComputableInPolyTime enc unaryUnit (fun q : (α × ℕ) × List Bool ↦ q.1.2 + 1) :=
    (pfst.comp psnd).comp computableInPolyTime_succ_unary
  have hb0 : ComputableInPolyTime enc encodeBool
      (fun q : (α × ℕ) × List Bool ↦ (ea q.1.1).getD (2 * (q.1.2 + 1)) false) :=
    pgetD hea (pmul (pconst 2) hk1)
  have hb1 : ComputableInPolyTime enc encodeBool
      (fun q : (α × ℕ) × List Bool ↦ (ea q.1.1).getD (2 * (q.1.2 + 1) + 1) false) :=
    pgetD hea (padd (pmul (pconst 2) hk1) (pconst 1))
  have hs : ComputableInPolyTime enc id (fun q : (α × ℕ) × List Bool ↦ q.2) := psnd
  have hin : ComputableInPolyTime enc encodeBool
      (fun q : (α × ℕ) × List Bool ↦ q.2.headD false) := pheadD hs
  have hdn : ComputableInPolyTime enc encodeBool
      (fun q : (α × ℕ) × List Bool ↦ q.2.getD 1 false) := pgetD hs (pconst 1)
  have hdPos : ComputableInPolyTime enc encodeBool
      (fun q : (α × ℕ) × List Bool ↦ q.2.getD 2 false) := pgetD hs (pconst 2)
  have hdGt1 : ComputableInPolyTime enc encodeBool
      (fun q : (α × ℕ) × List Bool ↦ q.2.getD 3 false) := pgetD hs (pconst 3)
  have hrest : ComputableInPolyTime enc id (fun q : (α × ℕ) × List Bool ↦ q.2.tail.tail) :=
    ptail (ptail hs)
  have hrestInc : ComputableInPolyTime enc id
      (fun q : (α × ℕ) × List Bool ↦ q.2.tail.tail ++ [true]) :=
    pappend hrest (pconst [true])
  have hrestPopInc : ComputableInPolyTime enc id
      (fun q : (α × ℕ) × List Bool ↦ q.2.tail.tail.tail ++ [true]) :=
    pappend (ptail hrest) (pconst [true])
  have hcAtomClose := pcons (pconst false) (pcons hdPos.not hrestInc)
  have hcAtomBit := pcons (pconst true) (pcons (pconst false) hrestInc)
  have hcOpenList := pcons (pconst false) (pcons (pconst false) (pcons (pconst true) hrestInc))
  have hcClosePos := pcons (pconst false) (pcons hdGt1.not hrestPopInc)
  have hcCloseZero := pcons (pconst false) (pcons (pconst true) hrestInc)
  exact ComputableInPolyTime.ite hdn hs
    (ComputableInPolyTime.ite hin
      (ComputableInPolyTime.ite (hb0.and hb1) hcAtomClose hcAtomBit)
      (ComputableInPolyTime.ite (hb0.and hb1.not) hcAtomBit
        (ComputableInPolyTime.ite (hb0.not.and hb1) hcOpenList
          (ComputableInPolyTime.ite (hb0.not.and hb1.not)
            (ComputableInPolyTime.ite hdPos hcClosePos hcCloseZero) hs))))

private lemma iterUnary_hwStep_eq_runPairs (L : List Bool) (n : ℕ) :
    iterUnary (fun q : (List Bool × ℕ) × List Bool ↦
      hwStepPair (q.1.1.getD (2 * (q.1.2 + 1)) false)
        (q.1.1.getD (2 * (q.1.2 + 1) + 1) false) q.2)
      (fun _ ↦ [false, false, false]) L n = runPairs L 2 n (hwState false false 0 0) := by
  induction n with
  | zero => simp [hwState, runPairs]
  | succ n ih =>
    rw [iterUnary_succ, ih, runPairs_add]
    simp only [runPairs, show 2 * (n + 1) = 2 + 2 * n by omega]

private lemma iterUnary_hwStep_length (L : List Bool) (j : ℕ) :
    3 ≤ (runPairs L 2 j (hwState false false 0 0)).length ∧
      (runPairs L 2 j (hwState false false 0 0)).length ≤ 3 + 2 * j := by
  have hgen : ∀ (off : ℕ) (s : List Bool), 3 ≤ s.length →
      3 ≤ (runPairs L off j s).length ∧ (runPairs L off j s).length ≤ s.length + 2 * j := by
    induction j with
    | zero => intro off s hs; simp [runPairs, hs]
    | succ j ih =>
      intro off s hs
      have hs' := hwStepPair_length (L.getD off false) (L.getD (off + 1) false) hs
      have hrec := ih (off + 2) _ hs'.1
      exact ⟨hrec.1, hrec.2.trans (by omega)⟩
  simpa [hwState] using hgen 2 (hwState false false 0 0) (by simp [hwState])

private lemma runPairs_hwList_split {M : Type} (eAtom : M → List Bool)
    (x : HWList M) (xs : List (HWList M)) :
    let L := encodeHWBits eAtom (.list (x :: xs))
    runPairs L 2 (L.length / 2 - 1) (hwState false false 0 0) =
      hwState false true 0 ((encodeHWBits eAtom x).length / 2) := by
  intro L
  let mx := (encodeHWBits eAtom x).length / 2
  let mxs := (xs.flatMap (encodeHWBits eAtom)).length / 2
  have hx_even := length_encodeHWBits_even eAtom x
  have hxs_even : (xs.flatMap (encodeHWBits eAtom)).length % 2 = 0 := by
    induction xs with
    | nil => simp
    | cons u us ih =>
      have hu := length_encodeHWBits_even eAtom u
      simp only [List.flatMap_cons, List.length_append]; omega
  have hlenL : L.length / 2 - 1 = mx + (mxs + 1) := by
    dsimp only [L]
    rw [encodeHWBits_list, List.flatMap_cons, List.length_append, List.length_append,
      List.length_append]
    simp only [List.length_cons, List.length_nil]
    dsimp only [mx, mxs]
    omega
  rw [hlenL, runPairs_add]
  have heqL : L = [false, true] ++ encodeHWBits eAtom x ++
      (xs.flatMap (encodeHWBits eAtom) ++ [false, false]) := by
    simp [L, encodeHWBits_list, List.append_assoc]
  have h1 : runPairs L 2 mx (hwState false false 0 0) = hwState false true 0 mx := by
    rw [heqL]
    simpa [List.length_cons, List.length_nil] using
      runPairs_hwBits eAtom x [false, true]
        (xs.flatMap (encodeHWBits eAtom) ++ [false, false]) 0 0
  rw [h1, runPairs_done]

end PolyHWListHelpers

/-- Every `encodeHWBits eAtom` with injective `eAtom : M → List Bool` is a polynomial-time
hereditary finite list encoding (`IsPolyHWListEncoding (encodeHWBits eAtom) falseAtom`). -/
theorem isPolyHWListEncoding_encodeHWBits {M : Type} (eAtom : M → List Bool)
    (he : Function.Injective eAtom) (falseAtom : M) :
    IsPolyHWListEncoding (encodeHWBits eAtom) falseAtom := by
  let e : HWList M → List Bool := encodeHWBits eAtom
  have heId : ComputableInPolyTime e (id : List Bool → List Bool) e :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have heLen : ComputableInPolyTime e unaryUnit (fun w ↦ (e w).length) :=
    computableInPolyTime_length e
  have hisList : ComputableInPolyTime e encodeBool HWList.isList := by
    refine (pheadD heId).not.of_eq fun w ↦ ?_
    cases w with
    | atom a => simp [e, encodeHWBits_atom, encodeAtomBits_def]
    | list ws => simp [e, encodeHWBits_list]
  have hisNil : ComputableInPolyTime e encodeBool HWList.isNil := by
    refine ((peq heLen (pconst 4)).and (pgetD heId (pconst 0)).not).of_eq fun w ↦ ?_
    cases w with
    | atom a => simp [e, encodeHWBits_atom, encodeAtomBits_def]
    | list ws =>
      cases ws with
      | nil => simp [e, encodeHWBits_list]
      | cons x xs =>
        have hlen : (e (.list (x :: xs))).length ≠ 4 := by
          have := four_le_length_encodeHWBits eAtom x
          dsimp only [e]
          rw [length_encodeHWBits_list]
          simp only [List.map_cons, List.sum_cons]
          omega
        rw [HWList.isNil_list_cons, decide_eq_false hlen]; rfl
  let stepL : (List Bool × ℕ) × List Bool → List Bool := fun q ↦
    hwStepPair (q.1.1.getD (2 * (q.1.2 + 1)) false)
      (q.1.1.getD (2 * (q.1.2 + 1) + 1) false) q.2
  have hboundL : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L : List Bool ↦ L.length / 2 - 1) :=
    psub (pdiv (computableInPolyTime_length id) (pconst 2)) (pconst 1)
  have hscanL : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L : List Bool ↦
        iterUnary stepL (fun _ ↦ [false, false, false]) L (L.length / 2 - 1)) :=
    hboundL.iterate_unary (pconst [false, false, false]) hwStepPair_poly
      (Polynomial.X + Polynomial.C 3) fun L j hj ↦ by
        rw [iterUnary_hwStep_eq_runPairs]
        have hlen := (iterUnary_hwStep_length L j).2
        simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        omega
  let childLenL : List Bool → ℕ := fun L ↦
    2 * ((iterUnary stepL (fun _ ↦ [false, false, false]) L (L.length / 2 - 1)).length - 3)
  have hchildLen : ComputableInPolyTime e unaryUnit (childLenL ∘ e) := by
    have h1 : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit childLenL :=
      pmul (pconst 2) (psub (hscanL.comp (computableInPolyTime_length id)) (pconst 3))
    exact heId.comp h1
  have hchildLen_eq : ∀ (x : HWList M) (xs : List (HWList M)),
      childLenL (e (.list (x :: xs))) = (e x).length := fun x xs ↦ by
    dsimp only [childLenL]
    rw [iterUnary_hwStep_eq_runPairs, runPairs_hwList_split eAtom x xs, length_hwState]
    have hx_even := length_encodeHWBits_even eAtom x
    dsimp only [e]
    omega
  have hguard : ComputableInPolyTime e encodeBool (fun w ↦ !w.isList || w.isNil) :=
    hisList.not.or hisNil
  have hheadD : ComputableInPolyTime e e (HWList.headD (.atom falseAtom)) := by
    have hslice : ComputableInPolyTime e id
        (fun w ↦ (List.range (childLenL (e w))).map fun i ↦ (e w).getD (2 + i) false) :=
      hchildLen.build_bool_list (pgetD (pfst.comp heId) (padd (pconst 2) psnd))
    refine reencode_target
      (ComputableInPolyTime.ite hguard (pconst (e (.atom falseAtom))) hslice) fun w ↦ ?_
    cases w with
    | atom _ => simp [e]
    | list ws =>
      cases ws with
      | nil => simp [e]
      | cons x xs =>
        simp only [HWList.isList_list, Bool.not_true, HWList.isNil_list_cons, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, HWList.headD_list_cons, hchildLen_eq x xs]
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        rw [List.getElem_map, List.getElem_range]
        dsimp only [e]
        have heq_list : encodeHWBits eAtom (.list (x :: xs)) =
            [false, true] ++ encodeHWBits eAtom x ++
              (xs.flatMap (encodeHWBits eAtom) ++ [false, false]) := by
          simp [encodeHWBits_list, List.append_assoc]
        rw [heq_list]
        exact (getD_prefix_getElem (pre := [false, true]) (A := encodeHWBits eAtom x)
          (suf := xs.flatMap (encodeHWBits eAtom) ++ [false, false]) (i := i) hi).symm
  have htail : ComputableInPolyTime e e HWList.tail := by
    let tailBodyLen : HWList M → ℕ := fun w ↦ (e w).length - (2 + childLenL (e w)) - 2
    have htailBodyLen : ComputableInPolyTime e unaryUnit tailBodyLen :=
      psub (psub heLen (padd (pconst 2) hchildLen)) (pconst 2)
    have hslice : ComputableInPolyTime e id
        (fun w ↦ (List.range (tailBodyLen w)).map
          fun i ↦ (e w).getD ((2 + childLenL (e w)) + i) false) :=
      htailBodyLen.build_bool_list
        (pgetD (pfst.comp heId) (padd (padd (pconst 2) (pfst.comp hchildLen)) psnd))
    have hwrap : ComputableInPolyTime e id
        (fun w ↦ [false, true] ++
          ((List.range (tailBodyLen w)).map
            fun i ↦ (e w).getD ((2 + childLenL (e w)) + i) false) ++
          [false, false]) :=
      pappend (pappend (pconst [false, true]) hslice) (pconst [false, false])
    refine reencode_target
      (ComputableInPolyTime.ite hguard (pconst (e (.list []))) hwrap) fun w ↦ ?_
    cases w with
    | atom _ => simp [e]
    | list ws =>
      cases ws with
      | nil => simp [e]
      | cons x xs =>
        simp only [HWList.isList_list, Bool.not_true, HWList.isNil_list_cons, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, HWList.tail_list_cons]
        have hlen_body : tailBodyLen (.list (x :: xs)) =
            (xs.flatMap (encodeHWBits eAtom)).length := by
          dsimp only [tailBodyLen]
          rw [hchildLen_eq x xs]
          dsimp only [e]
          rw [encodeHWBits_list, List.flatMap_cons, List.length_append, List.length_append,
            List.length_append]
          simp only [List.length_cons, List.length_nil]
          omega
        have hslice_eq : (List.range (tailBodyLen (.list (x :: xs)))).map
            (fun i ↦ (e (.list (x :: xs))).getD
              ((2 + childLenL (e (.list (x :: xs)))) + i) false) =
            xs.flatMap (encodeHWBits eAtom) := by
          rw [hlen_body, hchildLen_eq x xs]
          refine List.ext_getElem (by simp) fun i _ hi ↦ ?_
          rw [List.getElem_map, List.getElem_range]
          dsimp only [e]
          have hpre_eq : [false, true] ++
              (encodeHWBits eAtom x ++ xs.flatMap (encodeHWBits eAtom)) ++ [false, false] =
              ([false, true] ++ encodeHWBits eAtom x) ++
                xs.flatMap (encodeHWBits eAtom) ++ [false, false] := by
            simp [List.append_assoc]
          have hlen_pre : ([false, true] ++ encodeHWBits eAtom x).length =
              2 + (encodeHWBits eAtom x).length := by
            simp; omega
          rw [encodeHWBits_list, List.flatMap_cons, hpre_eq, ← hlen_pre]
          exact getD_prefix_getElem (pre := [false, true] ++ encodeHWBits eAtom x)
            (A := xs.flatMap (encodeHWBits eAtom)) (suf := [false, false]) hi
        dsimp only [e] at hslice_eq ⊢
        rw [hslice_eq, ← encodeHWBits_list]
  exact
    { encode_injective := encodeHWBits_injective he
      one_le_length := one_le_length_encodeHWBits eAtom
      sum_children_length_le := sum_length_encodeHWBits_le_list eAtom
      computable_isList := hisList
      computable_isNil := hisNil
      computable_headD := hheadD
      computable_tail := htail }

/-! ### Section 4: Non-Vacuity Witness -/

/-- Non-vacuity witness instantiating `IsPolyHWListEncoding` on `HWList ℕ` under
`encodeHWBits encodeBinaryNat` together with concrete structural, rank, subnode, and bit-length
evaluations on a depth-2 hereditary list. -/
theorem hwList_witness :
    IsPolyHWListEncoding (encodeHWBits encodeBinaryNat) 0 ∧
    let w : HWList ℕ := .list [.atom 3, .list [.atom 0, .atom 5]]
    w.isList = true ∧
    w.isNil = false ∧
    w.arity = 2 ∧
    w.rank = 2 ∧
    w.subnodeCount = 5 ∧
    HWList.headD (.atom 0) w = .atom 3 ∧
    w.tail = .list [.list [.atom 0, .atom 5]] ∧
    w.rank ≤ (encodeHWBits encodeBinaryNat w).length ∧
    w.subnodeCount ≤ (encodeHWBits encodeBinaryNat w).length := by
  refine ⟨isPolyHWListEncoding_encodeHWBits encodeBinaryNat encodeBinaryNat_injective 0, ?_⟩
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rank_le_length_encodeHWBits encodeBinaryNat _,
    subnodeCount_le_length_encodeHWBits encodeBinaryNat _⟩

end Computability
