module

public import PaperLib.Algebra.NonAssociative.Truss.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Odd-Length Bracketings, Cancellation, and Reshuffling in Abelian Heaps

This module develops odd-length iterated ternary operations on a `PaperLib.AbelianHeap A`,
establishing independence of bracketing via ternary expression trees
(`PaperLib.AbelianHeap.HeapExpr`), evaluation in a group retract
(`PaperLib.AbelianHeap.toRetract_heapList_eq_sum`), parity-preserving reshuffling
(`PaperLib.AbelianHeap.heapList_reshuffle`), opposite-parity pair removal
(`PaperLib.AbelianHeap.heapList_remove_opposite_parity`), and adjacent pair cancellation
(`PaperLib.AbelianHeap.heapList_cancel_adj`), under standard Lean axioms.

## Main declarations

- `PaperLib.AbelianHeap.heapList`: canonical $(2n+1)$-ary abelian heap evaluation.
- `PaperLib.AbelianHeap.toRetract_heapList_eq_sum`: alternating-sum formula in
  `PaperLib.AbelianHeap.Retract o`.
- `PaperLib.AbelianHeap.HeapExpr`: ternary parenthesization trees and
  `PaperLib.AbelianHeap.HeapExpr.eval_eq_heapList`.
- `PaperLib.AbelianHeap.heapList_reshuffle`: invariance under independent permutations of even and
  odd indices.
- `PaperLib.AbelianHeap.heapList_remove_opposite_parity`: removal of equal elements at opposite
  parities.
- `PaperLib.AbelianHeap.heapList_cancel_adj`: adjacent equal-pair cancellation.
-/

public section

namespace PaperLib

namespace AbelianHeap

section OddLengthOps

variable {A : Type*} [AbelianHeap A]

/-- Canonical $(2n+1)$-ary heap evaluation $\langle a_0, a_1, \dots, a_{2n} \rangle$ on a tuple
`f : Fin (2 * n + 1) → A`, evaluated right-nested as
$\langle f(0), f(1), \langle f(2), f(3), \dots \rangle \rangle$. -/
@[expose]
def heapList : {n : ℕ} → (Fin (2 * n + 1) → A) → A
  | 0, f => f 0
  | n + 1, f => heapOp (f 0) (f 1) (heapList (n := n) (fun i ↦ f ⟨i.1 + 2, by omega⟩))

/-- Base case `n = 0` of `heapList`. -/
@[simp, grind =]
theorem heapList_zero (f : Fin 1 → A) : heapList (n := 0) f = f 0 := rfl

/-- Recursive step `n + 1` of `heapList`. -/
@[simp, grind =]
theorem heapList_succ {n : ℕ} (f : Fin (2 * (n + 1) + 1) → A) :
    heapList (n := n + 1) f =
      heapOp (f 0) (f 1) (heapList (n := n) (fun i ↦ f ⟨i.1 + 2, by omega⟩)) := rfl

/-- Evaluation of `heapList` in `AbelianHeap.Retract o` equals the sum of even-indexed (0-based)
entries minus the sum of odd-indexed entries. -/
theorem toRetract_heapList_eq_sum {n : ℕ} (o : A) (f : Fin (2 * n + 1) → A) :
    toRetract o (heapList f) =
      (∑ i : Fin (n + 1), toRetract o (f ⟨2 * i.1, by omega⟩)) -
        ∑ j : Fin n, toRetract o (f ⟨2 * j.1 + 1, by omega⟩) := by
  induction n with
  | zero =>
    rw [heapList_zero, Fin.sum_univ_one, Fin.sum_univ_zero, sub_zero]
    rfl
  | succ n ih =>
    rw [heapList_succ, toRetract_heapOp, ih]
    let eFin : Fin (n + 2) → Retract o := fun i ↦ toRetract o (f ⟨2 * i.1, by omega⟩)
    let oFin : Fin (n + 1) → Retract o := fun j ↦ toRetract o (f ⟨2 * j.1 + 1, by omega⟩)
    have heven :
        (∑ i : Fin (n + 2), eFin i) =
          eFin 0 + ∑ i : Fin (n + 1), toRetract o (f ⟨2 * i.1 + 2, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      refine congrArg (eFin 0 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hidx : (⟨2 * i.succ.1, by omega⟩ : Fin (2 * (n + 1) + 1)) =
          ⟨2 * i.1 + 2, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
      exact congrArg (toRetract o) (congrArg f hidx)
    have hodd :
        (∑ j : Fin (n + 1), oFin j) =
          oFin 0 + ∑ j : Fin n, toRetract o (f ⟨2 * j.1 + 1 + 2, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      refine congrArg (oFin 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hidx : (⟨2 * j.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1) + 1)) =
          ⟨2 * j.1 + 1 + 2, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
      exact congrArg (toRetract o) (congrArg f hidx)
    change eFin 0 - oFin 0 +
        ((∑ i : Fin (n + 1), toRetract o (f ⟨2 * i.1 + 2, by omega⟩)) -
          ∑ j : Fin n, toRetract o (f ⟨2 * j.1 + 1 + 2, by omega⟩)) =
      (∑ i : Fin (n + 2), eFin i) - ∑ j : Fin (n + 1), oFin j
    rw [heven, hodd]
    abel

end OddLengthOps

/-- Ternary tree of iterated heap bracketings on `A`. -/
inductive HeapExpr (A : Type*) where
  /-- Leaf element of `A`. -/
  | leaf : A → HeapExpr A
  /-- Ternary bracketing node `⟨t₁, t₂, t₃⟩`. -/
  | node : HeapExpr A → HeapExpr A → HeapExpr A → HeapExpr A

namespace HeapExpr

/-- Flattens a `HeapExpr A` into the list of its leaves in left-to-right order. -/
@[expose]
def flatten {A : Type*} : HeapExpr A → List A
  | leaf a => [a]
  | node t₁ t₂ t₃ => flatten t₁ ++ flatten t₂ ++ flatten t₃

/-- Flattening a leaf gives a singleton list. -/
@[simp, grind =]
theorem flatten_leaf {A : Type*} (a : A) : flatten (leaf a) = [a] := rfl

/-- Flattening a ternary node concatenates the flattened subtrees. -/
@[simp, grind =]
theorem flatten_node {A : Type*} (t₁ t₂ t₃ : HeapExpr A) :
    flatten (node t₁ t₂ t₃) = flatten t₁ ++ flatten t₂ ++ flatten t₃ := rfl

/-- Every `HeapExpr A` has an odd number of leaves. -/
theorem length_flatten_mod_two {A : Type*} (t : HeapExpr A) : t.flatten.length % 2 = 1 := by
  induction t with
  | leaf _ => simp
  | node _ _ _ h₁ h₂ h₃ => simp only [flatten_node, List.length_append]; omega

section Eval

variable {A : Type*} [AbelianHeap A]

/-- Evaluates a `HeapExpr A` inside an abelian heap `A`. -/
@[expose]
def eval : HeapExpr A → A
  | leaf a => a
  | node t₁ t₂ t₃ => heapOp (eval t₁) (eval t₂) (eval t₃)

/-- Evaluation of a leaf. -/
@[simp, grind =]
theorem eval_leaf (a : A) : eval (leaf a) = a := rfl

/-- Evaluation of a ternary node. -/
@[simp, grind =]
theorem eval_node (t₁ t₂ t₃ : HeapExpr A) :
    eval (node t₁ t₂ t₃) = heapOp (eval t₁) (eval t₂) (eval t₃) := rfl

/-- Alternating sum of a `List A` inside `AbelianHeap.Retract o`. -/
@[expose]
def altSum (o : A) : List A → Retract o
  | [] => 0
  | a :: l => toRetract o a - altSum o l

/-- Alternating sum of an empty list. -/
@[simp]
theorem altSum_nil (o : A) : altSum o [] = 0 := rfl

/-- Alternating sum of a cons list. -/
@[simp]
theorem altSum_cons (o a : A) (l : List A) :
    altSum o (a :: l) = toRetract o a - altSum o l := rfl

private theorem altSum_append_of_odd (o : A) {l₁ l₂ : List A} (h₁ : l₁.length % 2 = 1) :
    altSum o (l₁ ++ l₂) = altSum o l₁ - altSum o l₂ := by
  suffices h : ∀ n : ℕ, ∀ l₁ : List A, l₁.length = 2 * n + 1 →
      altSum o (l₁ ++ l₂) = altSum o l₁ - altSum o l₂ from
    h (l₁.length / 2) l₁ (by omega)
  intro n
  induction n with
  | zero =>
    intro l₁ hl₁
    match l₁ with
    | [a] => simp
  | succ n ih =>
    intro l₁ hl₁
    match l₁ with
    | a :: b :: l₁' =>
      have hl₁' : l₁'.length = 2 * n + 1 := by simp only [List.length_cons] at hl₁; omega
      rw [List.cons_append, List.cons_append, altSum_cons, altSum_cons,
        ih l₁' hl₁', altSum_cons, altSum_cons]
      abel

/-- In `AbelianHeap.Retract o`, `eval t` equals `altSum o t.flatten`. -/
theorem toRetract_eval_eq_altSum (o : A) (t : HeapExpr A) :
    toRetract o t.eval = altSum o t.flatten := by
  induction t with
  | leaf a => simp
  | node t₁ t₂ t₃ h₁ h₂ h₃ =>
    rw [eval_node, toRetract_heapOp, h₁, h₂, h₃, flatten_node, List.append_assoc,
      altSum_append_of_odd o (length_flatten_mod_two t₁),
      altSum_append_of_odd o (length_flatten_mod_two t₂)]
    abel

/-- Two arbitrary parenthesizations with the same flattened leaf sequence evaluate to the same
element in any abelian heap. -/
theorem eval_eq_of_flatten_eq {t₁ t₂ : HeapExpr A} (h : t₁.flatten = t₂.flatten) :
    t₁.eval = t₂.eval := by
  let o : A := t₁.eval
  apply (toRetract o).injective
  rw [toRetract_eval_eq_altSum, toRetract_eval_eq_altSum, h]

/-- `altSum o` of `List.ofFn f` agrees with `toRetract o (heapList f)`. -/
theorem altSum_ofFn (o : A) : ∀ {n : ℕ} (f : Fin (2 * n + 1) → A),
    altSum o (List.ofFn f) = toRetract o (heapList f)
  | 0, f => by simp [List.ofFn_succ]
  | n + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, altSum_cons, altSum_cons, heapList_succ, toRetract_heapOp]
    have hfun : (fun i : Fin (2 * n + 1) ↦ (f ∘ Fin.succ ∘ Fin.succ) i) =
        fun i : Fin (2 * n + 1) ↦ f ⟨i.1 + 2, by omega⟩ := by ext i; rfl
    change toRetract o (f 0) -
        (toRetract o (f (Fin.succ 0)) -
          altSum o (List.ofFn (fun i : Fin (2 * n + 1) ↦ (f ∘ Fin.succ ∘ Fin.succ) i))) =
      toRetract o (f 0) - toRetract o (f 1) +
        toRetract o (heapList fun i ↦ f ⟨i.1 + 2, by omega⟩)
    have h1 : (Fin.succ 0 : Fin (2 * (n + 1) + 1)) = 1 := rfl
    rw [h1, hfun, altSum_ofFn o (n := n)]
    abel

/-- Every `HeapExpr A` evaluates to `heapList` of its flattened leaf tuple. -/
theorem eval_eq_heapList (t : HeapExpr A) :
    t.eval = heapList (n := t.flatten.length / 2)
      (fun i ↦ t.flatten[i.1]'(by have := length_flatten_mod_two t; omega)) := by
  let o : A := t.eval
  apply (toRetract o).injective
  rw [toRetract_eval_eq_altSum, ← altSum_ofFn o]
  congr 1
  have hlen : 2 * (t.flatten.length / 2) + 1 = t.flatten.length := by
    have := length_flatten_mod_two t; omega
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]

end Eval

end HeapExpr

section Reshuffling

variable {A : Type*} [AbelianHeap A]

/-- **Reshuffling rule**: permuting the 0-based even indices by any `σ : Equiv.Perm (Fin (n + 1))`
and the 0-based odd indices by any `τ : Equiv.Perm (Fin n)` preserves `heapList`. -/
theorem heapList_reshuffle {n : ℕ} (f : Fin (2 * n + 1) → A)
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) :
    heapList (fun k : Fin (2 * n + 1) ↦
      if hk : k.1 % 2 = 0 then f ⟨2 * (σ ⟨k.1 / 2, by omega⟩).1, by omega⟩
      else f ⟨2 * (τ ⟨k.1 / 2, by omega⟩).1 + 1, by omega⟩) = heapList f := by
  let o : A := f 0
  apply (toRetract o).injective
  rw [toRetract_heapList_eq_sum, toRetract_heapList_eq_sum]
  have heven :
      (∑ i : Fin (n + 1),
          toRetract o (if hk : (2 * i.1) % 2 = 0 then
            f ⟨2 * (σ ⟨(2 * i.1) / 2, by omega⟩).1, by omega⟩
          else f ⟨2 * (τ ⟨(2 * i.1) / 2, by omega⟩).1 + 1, by omega⟩)) =
        ∑ i : Fin (n + 1), toRetract o (f ⟨2 * i.1, by omega⟩) := by
    calc (∑ i : Fin (n + 1), _)
        = ∑ i : Fin (n + 1), toRetract o (f ⟨2 * (σ i).1, by omega⟩) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : i.1 < n + 1 := i.isLt
            have hk : (2 * i.1) % 2 = 0 := by omega
            simp only [hk, ↓reduceDIte]
            have hidx : (⟨(2 * i.1) / 2, by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by dsimp; omega)
            have hf : f ⟨2 * (σ ⟨(2 * i.1) / 2, by omega⟩).1, by omega⟩ =
                f ⟨2 * (σ i).1, by omega⟩ :=
              congrArg f (Fin.ext (congrArg (fun x ↦ 2 * (σ x).1) hidx))
            rw [hf]
      _ = ∑ i : Fin (n + 1), toRetract o (f ⟨2 * i.1, by omega⟩) :=
            Equiv.sum_comp σ fun i ↦ toRetract o (f ⟨2 * i.1, by omega⟩)
  have hodd :
      (∑ j : Fin n,
          toRetract o (if hk : (2 * j.1 + 1) % 2 = 0 then
            f ⟨2 * (σ ⟨(2 * j.1 + 1) / 2, by omega⟩).1, by omega⟩
          else f ⟨2 * (τ ⟨(2 * j.1 + 1) / 2, by omega⟩).1 + 1, by omega⟩)) =
        ∑ j : Fin n, toRetract o (f ⟨2 * j.1 + 1, by omega⟩) := by
    calc (∑ j : Fin n, _)
        = ∑ j : Fin n, toRetract o (f ⟨2 * (τ j).1 + 1, by omega⟩) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj : j.1 < n := j.isLt
            have hk : (2 * j.1 + 1) % 2 ≠ 0 := by omega
            simp only [hk, ↓reduceDIte]
            have hidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j :=
              Fin.ext (by dsimp; omega)
            have hf : f ⟨2 * (τ ⟨(2 * j.1 + 1) / 2, by omega⟩).1 + 1, by omega⟩ =
                f ⟨2 * (τ j).1 + 1, by omega⟩ :=
              congrArg f (Fin.ext (congrArg (fun x ↦ 2 * (τ x).1 + 1) hidx))
            rw [hf]
      _ = ∑ j : Fin n, toRetract o (f ⟨2 * j.1 + 1, by omega⟩) :=
            Equiv.sum_comp τ fun j ↦ toRetract o (f ⟨2 * j.1 + 1, by omega⟩)
  rw [heven, hodd]

/-- **Opposite-parity cancellation rule**: removing an equal pair of entries at opposite parities
preserves `heapList`. -/
theorem heapList_remove_opposite_parity {n : ℕ} (f : Fin (2 * (n + 1) + 1) → A)
    (i₀ : Fin (n + 2)) (j₀ : Fin (n + 1))
    (heq : f ⟨2 * i₀.1, by omega⟩ = f ⟨2 * j₀.1 + 1, by omega⟩) :
    heapList f =
      heapList (n := n) (fun k : Fin (2 * n + 1) ↦
        if hk : k.1 % 2 = 0 then
          f ⟨2 * (i₀.succAbove ⟨k.1 / 2, by have := k.isLt; omega⟩).1, by omega⟩
        else
          f ⟨2 * (j₀.succAbove ⟨k.1 / 2, by have := k.isLt; omega⟩).1 + 1, by omega⟩) := by
  let o : A := f 0
  apply (toRetract o).injective
  rw [toRetract_heapList_eq_sum, toRetract_heapList_eq_sum]
  have heven_full :
      (∑ i : Fin (n + 2), toRetract o (f ⟨2 * i.1, by omega⟩)) =
        toRetract o (f ⟨2 * i₀.1, by omega⟩) +
          ∑ i : Fin (n + 1), toRetract o (f ⟨2 * (i₀.succAbove i).1, by omega⟩) :=
    Fin.sum_univ_succAbove (fun i : Fin (n + 2) ↦ toRetract o (f ⟨2 * i.1, by omega⟩)) i₀
  have hodd_full :
      (∑ j : Fin (n + 1), toRetract o (f ⟨2 * j.1 + 1, by omega⟩)) =
        toRetract o (f ⟨2 * j₀.1 + 1, by omega⟩) +
          ∑ j : Fin n, toRetract o (f ⟨2 * (j₀.succAbove j).1 + 1, by omega⟩) :=
    Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ toRetract o (f ⟨2 * j.1 + 1, by omega⟩)) j₀
  have heven_rhs :
      (∑ i : Fin (n + 1),
          toRetract o (if hk : (2 * i.1) % 2 = 0 then
            f ⟨2 * (i₀.succAbove ⟨(2 * i.1) / 2, by omega⟩).1, by omega⟩
          else f ⟨2 * (j₀.succAbove ⟨(2 * i.1) / 2, by omega⟩).1 + 1, by omega⟩)) =
        ∑ i : Fin (n + 1), toRetract o (f ⟨2 * (i₀.succAbove i).1, by omega⟩) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < n + 1 := i.isLt
    have hk : (2 * i.1) % 2 = 0 := by omega
    simp only [hk, ↓reduceDIte]
    have hidx : (⟨(2 * i.1) / 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
    have hf : f ⟨2 * (i₀.succAbove ⟨(2 * i.1) / 2, by omega⟩).1, by omega⟩ =
        f ⟨2 * (i₀.succAbove i).1, by omega⟩ :=
      congrArg f (Fin.ext (congrArg (fun x ↦ 2 * (i₀.succAbove x).1) hidx))
    rw [hf]
  have hodd_rhs :
      (∑ j : Fin n,
          toRetract o (if hk : (2 * j.1 + 1) % 2 = 0 then
            f ⟨2 * (i₀.succAbove ⟨(2 * j.1 + 1) / 2, by omega⟩).1, by omega⟩
          else f ⟨2 * (j₀.succAbove ⟨(2 * j.1 + 1) / 2, by omega⟩).1 + 1, by omega⟩)) =
        ∑ j : Fin n, toRetract o (f ⟨2 * (j₀.succAbove j).1 + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < n := j.isLt
    have hk : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    simp only [hk, ↓reduceDIte]
    have hidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    have hf : f ⟨2 * (j₀.succAbove ⟨(2 * j.1 + 1) / 2, by omega⟩).1 + 1, by omega⟩ =
        f ⟨2 * (j₀.succAbove j).1 + 1, by omega⟩ :=
      congrArg f (Fin.ext (congrArg (fun x ↦ 2 * (j₀.succAbove x).1 + 1) hidx))
    rw [hf]
  rw [heven_full, hodd_full, heq, heven_rhs, hodd_rhs]
  abel

/-- **Adjacent cancellation rule**: removing any pair of equal adjacent entries `(k, k + 1)`
preserves `heapList`. -/
theorem heapList_cancel_adj {n : ℕ} (f : Fin (2 * (n + 1) + 1) → A)
    (k : ℕ) (hk : k + 1 < 2 * (n + 1) + 1)
    (heq : f ⟨k, by omega⟩ = f ⟨k + 1, hk⟩) :
    heapList f =
      heapList (n := n) (fun m : Fin (2 * n + 1) ↦
        if m.1 < k then f ⟨m.1, by omega⟩ else f ⟨m.1 + 2, by omega⟩) := by
  let o : A := f 0
  apply (toRetract o).injective
  rw [← HeapExpr.altSum_ofFn o, ← HeapExpr.altSum_ofFn o]
  let rhsFn : Fin (2 * n + 1) → A := fun m ↦
    if m.1 < k then f ⟨m.1, by omega⟩ else f ⟨m.1 + 2, by omega⟩
  have htake : ((List.ofFn f).take k).length = k := by simp; omega
  have hrhs_eq : List.ofFn rhsFn = (List.ofFn f).take k ++ (List.ofFn f).drop (k + 2) := by
    refine List.ext_getElem (by simp [rhsFn]; omega) fun m hm₁ hm₂ ↦ ?_
    have hm_lt : m < 2 * n + 1 := by simp only [List.length_ofFn] at hm₁; exact hm₁
    rw [List.getElem_ofFn]; dsimp only [rhsFn]
    split_ifs with hlt
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
      congr 1; ext; dsimp; rw [htake]; omega
  have hlhs_eq : List.ofFn f =
      (List.ofFn f).take k ++ ([f ⟨k, by omega⟩, f ⟨k + 1, hk⟩] ++ (List.ofFn f).drop (k + 2)) := by
    refine List.ext_getElem (by simp; omega) fun m hm₁ hm₂ ↦ ?_
    have hm_lt : m < 2 * (n + 1) + 1 := by simp only [List.length_ofFn] at hm₁; exact hm₁
    rw [List.getElem_ofFn]
    by_cases hm1 : m < k
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    · rw [List.getElem_append_right (by omega)]
      rcases Nat.lt_trichotomy (m - k) 1 with h0 | h1 | hgt
      · have hmk : m - ((List.ofFn f).take k).length = 0 := by omega
        rw [List.getElem_append_left (by simp; omega)]
        simp only [hmk, List.getElem_cons_zero]; congr 1; ext; dsimp; omega
      · have hmk : m - ((List.ofFn f).take k).length = 1 := by omega
        rw [List.getElem_append_left (by simp; omega)]
        simp only [hmk, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; ext; dsimp; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, Nat.zero_add,
          List.getElem_drop, List.getElem_ofFn]
        congr 1; ext; dsimp; rw [htake]; omega
  have hcancel : ∀ pre suf : List A,
      HeapExpr.altSum o (pre ++ ([f ⟨k, by omega⟩, f ⟨k + 1, hk⟩] ++ suf)) =
        HeapExpr.altSum o (pre ++ suf) := by
    intro pre suf
    induction pre with
    | nil => simp [heq]
    | cons x xs ih =>
      change HeapExpr.altSum o (x :: (xs ++ ([f ⟨k, by omega⟩, f ⟨k + 1, hk⟩] ++ suf))) =
        HeapExpr.altSum o (x :: (xs ++ suf))
      rw [HeapExpr.altSum_cons, HeapExpr.altSum_cons, ih]
  rw [hrhs_eq]
  exact (congrArg (HeapExpr.altSum o) hlhs_eq).trans
    (hcancel ((List.ofFn f).take k) ((List.ofFn f).drop (k + 2)))

end Reshuffling

end AbelianHeap

end PaperLib
