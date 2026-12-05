module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Cyclic Arrangements, Edge Splicing, Path Expansion, and Reciprocal-Sum Reflection

This module develops the general combinatorial theory of linear and cyclic adjacent edges on lists
and permutations `Equiv.Perm (Fin n)`, 2-edge cycle-to-linear splicing, simultaneous edge-to-path
cyclic expansion, and LCM-based rational reciprocal-sum reflection.

## Main declarations

- `PaperLib.Combinatorics.linearDirEdges`, `PaperLib.Combinatorics.cyclicDirEdges`,
  `PaperLib.Combinatorics.linearUndirEdges`, `PaperLib.Combinatorics.cyclicUndirEdges`: directed
  lists and undirected `Multiset (Sym2 α)` edge profiles of linear and cyclic arrangements, with
  invariance under rotation and reversal, and unique undirected edge multiplicity
  (`PaperLib.Combinatorics.count_cyclicUndirEdges_le_one`) for `Nodup` cycles of length at least
  `3`.
- `PaperLib.Combinatorics.permOneBasedList`, `PaperLib.Combinatorics.permOfOneBasedList`,
  `PaperLib.Combinatorics.exists_perm_permOneBasedList_eq`,
  `PaperLib.Combinatorics.perm_range'_of_mergeSort_eq`,
  `PaperLib.Combinatorics.sum_fin_linear_eq_linearDirEdges`,
  `PaperLib.Combinatorics.sum_fin_cyclic_eq_cyclicDirEdges`: canonical bijection between
  `Equiv.Perm (Fin n)` and permutations of `List.range' 1 n`, exact sum bridges over linear and
  cyclic adjacencies, and a fast `mergeSort` permutation certificate.
- `PaperLib.Combinatorics.spliceCycleToLinear`,
  `PaperLib.Combinatorics.linearUndirEdges_spliceCycleToLinear`,
  `PaperLib.Combinatorics.sum_weight_spliceCycleToLinear`,
  `PaperLib.Combinatorics.exists_rotate_eq_spliceForm`,
  `PaperLib.Combinatorics.exists_spliceLinear_of_dirEdges`: 2-edge cycle-to-linear splicing, exact
  undirected-edge multiset balance, symmetric-weight preservation, and canonical rotation into
  splice form.
- `PaperLib.Combinatorics.expandCycle`, `PaperLib.Combinatorics.cyclicDirEdges_expandCycle`,
  `PaperLib.Combinatorics.cyclicUndirEdges_expandCycle`,
  `PaperLib.Combinatorics.nodup_expandCycle`: simultaneous edge-to-path expansion of a cyclic list
  with exact directed and undirected edge laws and duplicate-freeness preservation.
- `PaperLib.Combinatorics.lcmList`, `PaperLib.Combinatorics.checkRecipSumOne`,
  `PaperLib.Combinatorics.sum_inv_eq_one_of_lcm_check`,
  `PaperLib.Combinatorics.sum_inv_eq_one_of_checkRecipSumOne`: LCM-based integer verification for
  rational unit-fraction sums equal to `1`.
-/

public section

namespace PaperLib.Combinatorics

section LinearAndCyclicEdges

variable {α β : Type*}

/-- The list of directed adjacent pairs `(l[i], l[i + 1])` of a list `l`. -/
@[expose] def linearDirEdges (l : List α) : List (α × α) :=
  l.zip l.tail

/-- The list of cyclically adjacent directed pairs of a list `l`, wrapping the last element back
to the first. -/
@[expose] def cyclicDirEdges : List α → List (α × α)
  | [] => []
  | a :: t => (a :: t).zip (t ++ [a])

/-- The multiset of undirected adjacent edges `s(l[i], l[i + 1])` of a list `l`. -/
@[expose] def linearUndirEdges (l : List α) : Multiset (Sym2 α) :=
  ((linearDirEdges l).map (fun p ↦ s(p.1, p.2)) : Multiset (Sym2 α))

/-- The multiset of cyclically adjacent undirected edges of a list `l`. -/
@[expose] def cyclicUndirEdges (l : List α) : Multiset (Sym2 α) :=
  ((cyclicDirEdges l).map (fun p ↦ s(p.1, p.2)) : Multiset (Sym2 α))

lemma linearDirEdges_def (l : List α) : linearDirEdges l = l.zip l.tail := rfl

lemma cyclicDirEdges_def (l : List α) : cyclicDirEdges l = l.zip (l.rotate 1) := by
  cases l with
  | nil => rfl
  | cons a t => simp [cyclicDirEdges, List.rotate_cons_succ]

lemma linearUndirEdges_def (l : List α) :
    linearUndirEdges l = ((linearDirEdges l).map (fun p ↦ s(p.1, p.2)) : Multiset (Sym2 α)) :=
  rfl

lemma cyclicUndirEdges_def (l : List α) :
    cyclicUndirEdges l = ((cyclicDirEdges l).map (fun p ↦ s(p.1, p.2)) : Multiset (Sym2 α)) :=
  rfl

@[simp, grind =] lemma linearDirEdges_nil : linearDirEdges ([] : List α) = [] := rfl

@[simp, grind =] lemma linearDirEdges_singleton (a : α) : linearDirEdges [a] = [] := rfl

@[simp, grind =] lemma linearDirEdges_cons_cons (a b : α) (t : List α) :
    linearDirEdges (a :: b :: t) = (a, b) :: linearDirEdges (b :: t) := rfl

@[simp, grind =]
lemma length_linearDirEdges (l : List α) : (linearDirEdges l).length = l.length - 1 := by
  cases l <;> simp [linearDirEdges]

lemma linearDirEdges_getElem (l : List α) (i : ℕ) (hi : i < (linearDirEdges l).length) :
    (linearDirEdges l)[i] =
      (l[i]'(by rw [length_linearDirEdges] at hi; omega),
       l[i + 1]'(by rw [length_linearDirEdges] at hi; omega)) := by
  cases l with
  | nil => simp at hi
  | cons a t => simp only [linearDirEdges, List.tail_cons, List.getElem_zip]; rfl

@[simp, grind =] lemma linearUndirEdges_nil : linearUndirEdges ([] : List α) = 0 := rfl

@[simp, grind =] lemma linearUndirEdges_singleton (a : α) : linearUndirEdges [a] = 0 := rfl

@[simp, grind =] lemma linearUndirEdges_cons_cons (a b : α) (t : List α) :
    linearUndirEdges (a :: b :: t) = s(a, b) ::ₘ linearUndirEdges (b :: t) := rfl

@[simp, grind =] lemma card_linearUndirEdges (l : List α) :
    (linearUndirEdges l).card = l.length - 1 := by simp [linearUndirEdges]

@[simp, grind =] lemma cyclicDirEdges_nil : cyclicDirEdges ([] : List α) = [] := rfl

@[simp, grind =] lemma cyclicDirEdges_singleton (a : α) : cyclicDirEdges [a] = [(a, a)] := rfl

@[simp, grind =]
lemma length_cyclicDirEdges (l : List α) : (cyclicDirEdges l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a t => simp [cyclicDirEdges]

lemma cyclicDirEdges_getElem (l : List α) (i : ℕ) (hi : i < (cyclicDirEdges l).length) :
    (cyclicDirEdges l)[i] =
      (l[i]'(length_cyclicDirEdges l ▸ hi),
       l[(i + 1) % l.length]'(Nat.mod_lt _ (by rw [length_cyclicDirEdges] at hi; omega))) := by
  simp only [cyclicDirEdges_def, List.getElem_zip, List.getElem_rotate]

@[simp, grind =] lemma cyclicUndirEdges_nil : cyclicUndirEdges ([] : List α) = 0 := rfl

@[simp, grind =] lemma cyclicUndirEdges_singleton (a : α) :
    cyclicUndirEdges [a] = {s(a, a)} := rfl

@[simp, grind =] lemma card_cyclicUndirEdges (l : List α) :
    (cyclicUndirEdges l).card = l.length := by simp [cyclicUndirEdges]

/-- Linear directed edges of a concatenation of two nonempty lists decompose into the edges of
each factor together with the bridge edge `(l₁.getLast h₁, l₂.head h₂)`. -/
theorem linearDirEdges_append {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    linearDirEdges (l₁ ++ l₂) =
      linearDirEdges l₁ ++ [(l₁.getLast h₁, l₂.head h₂)] ++ linearDirEdges l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b s => simp [linearDirEdges_cons_cons]
    | cons b s =>
      simp only [List.cons_append, linearDirEdges_cons_cons, List.getLast_cons_cons]
      have hrec := ih (List.cons_ne_nil b s)
      simp only [List.cons_append] at hrec
      rw [hrec]

lemma linearDirEdges_append_singleton {l : List α} (h : l ≠ []) (x : α) :
    linearDirEdges (l ++ [x]) = linearDirEdges l ++ [(l.getLast h, x)] := by
  simpa using linearDirEdges_append h (List.cons_ne_nil x [])

/-- Undirected linear edges of a concatenation of two nonempty lists decompose into the undirected
edges of each factor plus the bridge edge `s(l₁.getLast h₁, l₂.head h₂)`. -/
theorem linearUndirEdges_append {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    linearUndirEdges (l₁ ++ l₂) =
      linearUndirEdges l₁ + {s(l₁.getLast h₁, l₂.head h₂)} + linearUndirEdges l₂ := by
  simp only [linearUndirEdges, linearDirEdges_append h₁ h₂, List.map_append, List.map_cons,
    List.map_nil]
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  rfl

/-- Reversing a list reverses its linear directed edge list and swaps each pair. -/
theorem linearDirEdges_reverse (l : List α) :
    linearDirEdges l.reverse = (linearDirEdges l).reverse.map Prod.swap := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b s =>
      have hne : (b :: s).reverse ≠ [] := by simp
      have hlast : (b :: s).reverse.getLast hne = b := by simp
      rw [List.reverse_cons, linearDirEdges_append_singleton hne a, hlast, ih,
        linearDirEdges_cons_cons, List.reverse_cons, List.map_append, List.map_singleton,
        Prod.swap_prod_mk]

/-- The multiset of undirected linear edges is invariant under list reversal. -/
@[simp, grind =]
theorem linearUndirEdges_reverse (l : List α) :
    linearUndirEdges l.reverse = linearUndirEdges l := by
  simp only [linearUndirEdges, linearDirEdges_reverse, List.map_map]
  have hfun : (fun p : α × α ↦ s(p.1, p.2)) ∘ Prod.swap = fun p ↦ s(p.1, p.2) := by
    funext ⟨x, y⟩; exact Sym2.eq_swap
  rw [hfun]
  exact Multiset.coe_eq_coe.mpr ((List.reverse_perm _).map _)

/-- Mapping a function over a list maps both coordinates of every linear directed edge. -/
@[simp, grind =]
theorem linearDirEdges_map (f : α → β) (l : List α) :
    linearDirEdges (l.map f) = (linearDirEdges l).map (Prod.map f f) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [linearDirEdges_getElem]

/-- Mapping a function over a list maps both coordinates of every cyclic directed edge. -/
@[simp, grind =]
theorem cyclicDirEdges_map (f : α → β) (l : List α) :
    cyclicDirEdges (l.map f) = (cyclicDirEdges l).map (Prod.map f f) := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [cyclicDirEdges_getElem]

/-- Mapping a function over a list maps every undirected linear edge via `Sym2.map f`. -/
@[simp, grind =]
theorem linearUndirEdges_map (f : α → β) (l : List α) :
    linearUndirEdges (l.map f) = (linearUndirEdges l).map (Sym2.map f) := by
  simp only [linearUndirEdges, linearDirEdges_map, Multiset.map_coe, List.map_map]; rfl

/-- Mapping a function over a list maps every undirected cyclic edge via `Sym2.map f`. -/
@[simp, grind =]
theorem cyclicUndirEdges_map (f : α → β) (l : List α) :
    cyclicUndirEdges (l.map f) = (cyclicUndirEdges l).map (Sym2.map f) := by
  simp only [cyclicUndirEdges, cyclicDirEdges_map, Multiset.map_coe, List.map_map]; rfl

/-- A directed pair `(a, b)` belongs to `linearDirEdges l` if and only if `l` splits as
`X ++ [a, b] ++ Y`. -/
theorem mem_linearDirEdges_iff_exists_append {l : List α} {a b : α} :
    (a, b) ∈ linearDirEdges l ↔ ∃ X Y : List α, l = X ++ [a, b] ++ Y := by
  constructor
  · intro h
    induction l with
    | nil => simp at h
    | cons x t ih =>
      cases t with
      | nil => simp at h
      | cons y s =>
        rw [linearDirEdges_cons_cons, List.mem_cons] at h
        rcases h with heq | hmem
        · cases heq; exact ⟨[], s, rfl⟩
        · rcases ih hmem with ⟨X, Y, hXY⟩
          exact ⟨x :: X, Y, by simp [hXY]⟩
  · rintro ⟨X, Y, rfl⟩
    induction X with
    | nil => simp [linearDirEdges_cons_cons]
    | cons x t ih =>
      cases t with
      | nil => simp [linearDirEdges_cons_cons]
      | cons y s => exact List.mem_cons_of_mem _ ih

/-- The cyclic directed edges of a nonempty list `a :: t` consist of its linear directed edges
followed by the wrap-around edge from the last element back to `a`. -/
theorem cyclicDirEdges_cons_eq_linearDirEdges_append (a : α) (t : List α) :
    cyclicDirEdges (a :: t) =
      linearDirEdges (a :: t) ++ [((a :: t).getLast (List.cons_ne_nil a t), a)] := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  have hi : i < t.length + 1 := by simpa using hi₁
  rw [cyclicDirEdges_getElem]
  by_cases hlt : i < t.length
  · rw [List.getElem_append_left (by simp [hlt]), linearDirEdges_getElem]
    simp only [List.length_cons, Nat.mod_eq_of_lt (show i + 1 < t.length + 1 by omega)]
  · have hi_eq : i = t.length := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_singleton, List.length_cons, hi_eq, Nat.mod_self,
      List.getElem_cons_zero, Prod.mk.injEq, and_true]
    rw [List.getLast_eq_getElem]
    congr 1

/-- The undirected cyclic edges of `a :: t` equal its undirected linear edges plus the wrap-around
edge `s((a :: t).getLast _, a)`. -/
theorem cyclicUndirEdges_cons (a : α) (t : List α) :
    cyclicUndirEdges (a :: t) =
      linearUndirEdges (a :: t) + {s((a :: t).getLast (List.cons_ne_nil a t), a)} := by
  simp only [cyclicUndirEdges, linearUndirEdges, cyclicDirEdges_cons_eq_linearDirEdges_append,
    List.map_append, List.map_singleton]
  rw [← Multiset.coe_add]
  rfl

/-- Projecting `cyclicDirEdges l` onto the first coordinate recovers `l`. -/
@[simp, grind =]
theorem cyclicDirEdges_map_fst (l : List α) : (cyclicDirEdges l).map Prod.fst = l := by
  rw [cyclicDirEdges_def, List.map_fst_zip (by simp)]

/-- Projecting `cyclicDirEdges l` onto the second coordinate recovers `l.rotate 1`. -/
@[simp, grind =]
theorem cyclicDirEdges_map_snd (l : List α) : (cyclicDirEdges l).map Prod.snd = l.rotate 1 := by
  rw [cyclicDirEdges_def, List.map_snd_zip (by simp)]

/-- Rotating `l` by `k` rotates its cyclic directed edge list by `k`. -/
@[simp, grind =]
theorem cyclicDirEdges_rotate (l : List α) (k : ℕ) :
    cyclicDirEdges (l.rotate k) = (cyclicDirEdges l).rotate k := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [cyclicDirEdges_getElem, List.getElem_rotate, List.length_rotate,
    length_cyclicDirEdges, Prod.mk.injEq, true_and]
  congr 1
  rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.mod_add_mod]

/-- Rotating a list permutes its cyclic directed edges. -/
theorem cyclicDirEdges_rotate_perm (l : List α) (k : ℕ) :
    (cyclicDirEdges (l.rotate k)).Perm (cyclicDirEdges l) := by
  rw [cyclicDirEdges_rotate]; exact List.rotate_perm _ _

/-- Membership in `cyclicDirEdges l` is invariant under list rotation. -/
theorem mem_cyclicDirEdges_rotate (l : List α) (k : ℕ) (e : α × α) :
    e ∈ cyclicDirEdges (l.rotate k) ↔ e ∈ cyclicDirEdges l :=
  (cyclicDirEdges_rotate_perm l k).mem_iff

/-- The multiset of undirected cyclic edges is invariant under list rotation. -/
@[simp, grind =]
theorem cyclicUndirEdges_rotate (l : List α) (k : ℕ) :
    cyclicUndirEdges (l.rotate k) = cyclicUndirEdges l := by
  simp only [cyclicUndirEdges]
  exact Multiset.coe_eq_coe.mpr ((cyclicDirEdges_rotate_perm l k).map _)

/-- Reversing a list reverses its cyclic directed edges, swaps each pair, and rotates by `1`. -/
theorem cyclicDirEdges_reverse (l : List α) :
    cyclicDirEdges l.reverse = ((cyclicDirEdges l).reverse.map Prod.swap).rotate 1 := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  have hi : i < l.length := by simpa using hi₁
  simp only [cyclicDirEdges_getElem, List.getElem_rotate, List.getElem_map, List.getElem_reverse,
    List.length_reverse, List.length_map, length_cyclicDirEdges, Prod.swap_prod_mk, Prod.mk.injEq,
    and_true]
  congr 1
  by_cases hlt : i + 1 < l.length
  · rw [Nat.mod_eq_of_lt hlt, show l.length - 1 - (i + 1) + 1 = l.length - 1 - i by omega,
      Nat.mod_eq_of_lt (by omega)]
  · have hi_last : i + 1 = l.length := by omega
    rw [hi_last, Nat.mod_self, Nat.sub_zero, show l.length - 1 + 1 = l.length by omega,
      Nat.mod_self]
    omega

/-- Reversing a list permutes its cyclic directed edges into the orientation-swapped edges. -/
theorem cyclicDirEdges_reverse_perm (l : List α) :
    (cyclicDirEdges l.reverse).Perm ((cyclicDirEdges l).map Prod.swap) := by
  rw [cyclicDirEdges_reverse]
  exact (List.rotate_perm _ 1).trans ((List.reverse_perm _).map Prod.swap)

/-- The multiset of undirected cyclic edges is invariant under list reversal. -/
@[simp, grind =]
theorem cyclicUndirEdges_reverse (l : List α) :
    cyclicUndirEdges l.reverse = cyclicUndirEdges l := by
  simp only [cyclicUndirEdges]
  have hperm := (cyclicDirEdges_reverse_perm l).map (fun p : α × α ↦ s(p.1, p.2))
  rw [List.map_map] at hperm
  have hfun : (fun p : α × α ↦ s(p.1, p.2)) ∘ Prod.swap = fun p ↦ s(p.1, p.2) := by
    funext ⟨x, y⟩; exact Sym2.eq_swap
  rw [hfun] at hperm
  exact Multiset.coe_eq_coe.mpr hperm

/-- Membership of `s(a, b)` in `linearUndirEdges l` holds if and only if `(a, b)` or `(b, a)`
is a directed linear edge of `l`. -/
@[simp, grind =]
theorem mem_linearUndirEdges_iff {l : List α} {a b : α} :
    s(a, b) ∈ linearUndirEdges l ↔
      (a, b) ∈ linearDirEdges l ∨ (b, a) ∈ linearDirEdges l := by
  simp only [linearUndirEdges, Multiset.mem_coe, List.mem_map, Prod.exists, Sym2.eq_iff]
  exact ⟨fun ⟨_, _, h, h'⟩ ↦ h'.imp (fun ⟨rfl, rfl⟩ ↦ h) (fun ⟨rfl, rfl⟩ ↦ h),
    fun h ↦ h.elim (fun h ↦ ⟨a, b, h, Or.inl ⟨rfl, rfl⟩⟩)
      (fun h ↦ ⟨b, a, h, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- Membership of `s(a, b)` in `cyclicUndirEdges l` holds if and only if `(a, b)` or `(b, a)`
is a directed cyclic edge of `l`. -/
@[simp, grind =]
theorem mem_cyclicUndirEdges_iff {l : List α} {a b : α} :
    s(a, b) ∈ cyclicUndirEdges l ↔
      (a, b) ∈ cyclicDirEdges l ∨ (b, a) ∈ cyclicDirEdges l := by
  simp only [cyclicUndirEdges, Multiset.mem_coe, List.mem_map, Prod.exists, Sym2.eq_iff]
  exact ⟨fun ⟨_, _, h, h'⟩ ↦ h'.imp (fun ⟨rfl, rfl⟩ ↦ h) (fun ⟨rfl, rfl⟩ ↦ h),
    fun h ↦ h.elim (fun h ↦ ⟨a, b, h, Or.inl ⟨rfl, rfl⟩⟩)
      (fun h ↦ ⟨b, a, h, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- If `l` has no duplicates, then its cyclic directed edge list has no duplicates. -/
theorem nodup_cyclicDirEdges {l : List α} (hnd : l.Nodup) : (cyclicDirEdges l).Nodup :=
  List.Nodup.of_map Prod.fst (by simpa [cyclicDirEdges_map_fst] using hnd)

/-- In a duplicate-free cyclic list, each vertex has at most one outgoing cyclic neighbor. -/
theorem mem_cyclicDirEdges_snd_unique {l : List α} (hnd : l.Nodup) {a b c : α}
    (hab : (a, b) ∈ cyclicDirEdges l) (hac : (a, c) ∈ cyclicDirEdges l) : b = c := by
  rw [List.mem_iff_getElem] at hab hac
  rcases hab with ⟨i, hi, hab⟩
  rcases hac with ⟨j, hj, hac⟩
  rw [cyclicDirEdges_getElem] at hab hac
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp
    ((congrArg Prod.fst hab).trans (congrArg Prod.fst hac).symm)
  subst hij
  exact (congrArg Prod.snd hab).symm.trans (congrArg Prod.snd hac)

/-- In a duplicate-free cyclic list, each vertex has at most one incoming cyclic neighbor. -/
theorem mem_cyclicDirEdges_fst_unique {l : List α} (hnd : l.Nodup) {a b c : α}
    (hac : (a, c) ∈ cyclicDirEdges l) (hbc : (b, c) ∈ cyclicDirEdges l) : a = b := by
  refine mem_cyclicDirEdges_snd_unique (a := c) (List.nodup_reverse.mpr hnd) ?_ ?_
  · exact (cyclicDirEdges_reverse_perm l).mem_iff.mpr (List.mem_map.mpr ⟨(a, c), hac, rfl⟩)
  · exact (cyclicDirEdges_reverse_perm l).mem_iff.mpr (List.mem_map.mpr ⟨(b, c), hbc, rfl⟩)

/-- In a duplicate-free cyclic list of length at least `3`, no directed cyclic edge appears
together with its reversal. -/
theorem not_mem_cyclicDirEdges_swap {l : List α} (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    {a b : α} (hab : (a, b) ∈ cyclicDirEdges l) : (b, a) ∉ cyclicDirEdges l := by
  intro hba
  rw [List.mem_iff_getElem] at hab hba
  rcases hab with ⟨i, hi, hab⟩
  rcases hba with ⟨j, hj, hba⟩
  rw [cyclicDirEdges_getElem] at hab hba
  have hi' : i < l.length := length_cyclicDirEdges l ▸ hi
  have hj_eq : j = (i + 1) % l.length :=
    (List.Nodup.getElem_inj_iff hnd).mp ((congrArg Prod.fst hba).trans (congrArg Prod.snd hab).symm)
  have hi_eq : i = (j + 1) % l.length :=
    (List.Nodup.getElem_inj_iff hnd).mp ((congrArg Prod.fst hab).trans (congrArg Prod.snd hba).symm)
  rw [hj_eq, Nat.mod_add_mod] at hi_eq
  by_cases hlt : i + 2 < l.length
  · rw [Nat.mod_eq_of_lt hlt] at hi_eq; omega
  · have hsub : (i + 1 + 1) % l.length = i + 2 - l.length := by
      have h1 : i + 1 + 1 = (i + 2 - l.length) + l.length := by omega
      conv_lhs => rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- In a duplicate-free cyclic list of length at least `3`, every undirected edge occurs with
multiplicity at most `1` in `cyclicUndirEdges l`. -/
theorem count_cyclicUndirEdges_le_one [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (hlen : 3 ≤ l.length) (e : Sym2 α) : (cyclicUndirEdges l).count e ≤ 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [cyclicUndirEdges_def, Multiset.coe_count, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter]
    have hnd_e : (cyclicDirEdges l).Nodup := nodup_cyclicDirEdges hnd
    set pred : α × α → Bool := (· == s(a, b)) ∘ (fun p ↦ s(p.1, p.2))
    cases hf : (cyclicDirEdges l).filter pred with
    | nil => simp
    | cons p₁ rest =>
      cases rest with
      | nil => simp
      | cons p₂ rest' =>
        exfalso
        have hnd_f : (p₁ :: p₂ :: rest').Nodup := hf ▸ hnd_e.filter pred
        have hne : p₁ ≠ p₂ := fun h ↦
          (List.nodup_cons.mp hnd_f).1 (h ▸ List.mem_cons_self)
        have hp₁ : p₁ ∈ (cyclicDirEdges l).filter pred := hf ▸ List.mem_cons_self
        have hp₂ : p₂ ∈ (cyclicDirEdges l).filter pred :=
          hf ▸ List.mem_cons_of_mem _ List.mem_cons_self
        rw [List.mem_filter] at hp₁ hp₂
        have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) :=
          (beq_iff_eq.mp hp₁.2).trans (beq_iff_eq.mp hp₂.2).symm
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (Prod.ext h1 h2)
        · have hswap : (p₁.2, p₁.1) = p₂ := Prod.ext h2 h1
          exact not_mem_cyclicDirEdges_swap hnd hlen hp₁.1 (hswap ▸ hp₂.1)

end LinearAndCyclicEdges

section PermutationBridge

/-- The 1-based list representation `[τ(0) + 1, τ(1) + 1, ..., τ(n - 1) + 1]` of a permutation
`τ : Equiv.Perm (Fin n)`. -/
@[expose] def permOneBasedList {n : ℕ} (τ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map (fun i ↦ (τ i : ℕ) + 1)

lemma permOneBasedList_def {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permOneBasedList τ = (List.finRange n).map (fun i ↦ (τ i : ℕ) + 1) := rfl

@[simp, grind =]
lemma length_permOneBasedList {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (permOneBasedList τ).length = n := by simp [permOneBasedList]

lemma permOneBasedList_getElem {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < (permOneBasedList τ).length) :
    (permOneBasedList τ)[i] = (τ ⟨i, length_permOneBasedList τ ▸ hi⟩ : ℕ) + 1 := by
  simp [permOneBasedList]

/-- The 1-based list of a permutation `τ : Equiv.Perm (Fin n)` has no duplicates. -/
theorem permOneBasedList_nodup {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (permOneBasedList τ).Nodup :=
  List.Nodup.map (fun _ _ h ↦ τ.injective (Fin.ext (Nat.succ.inj h))) (List.nodup_finRange n)

/-- The 1-based list of a permutation `τ : Equiv.Perm (Fin n)` is a permutation of
`List.range' 1 n`. -/
theorem permOneBasedList_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (permOneBasedList τ).Perm (List.range' 1 n) := by
  rw [List.perm_ext_iff_of_nodup (permOneBasedList_nodup τ) (List.nodup_range' (s := 1) (n := n))]
  intro x
  simp only [permOneBasedList, List.mem_map, List.mem_finRange, true_and, List.mem_range'_1]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨Nat.succ_pos _, by have := (τ i).isLt; omega⟩, ?_⟩
  rintro ⟨h1, h2⟩
  exact ⟨τ.symm ⟨x - 1, by omega⟩, by simp [Nat.sub_add_cancel h1]⟩

/-- `permOneBasedList` is injective on `Equiv.Perm (Fin n)`. -/
theorem permOneBasedList_injective (n : ℕ) : Function.Injective (@permOneBasedList n) := by
  intro τ₁ τ₂ h
  ext i
  have h1 : (permOneBasedList τ₁)[i.1]'(by rw [length_permOneBasedList]; exact i.isLt) =
      (permOneBasedList τ₂)[i.1]'(by rw [length_permOneBasedList]; exact i.isLt) := by simp [h]
  rw [permOneBasedList_getElem, permOneBasedList_getElem] at h1
  exact Nat.succ.inj h1

/-- Construct the permutation `Equiv.Perm (Fin n)` corresponding to a list `l` that is a
permutation of `List.range' 1 n`. -/
@[expose] noncomputable def permOfOneBasedList {n : ℕ} {l : List ℕ}
    (hl : l.Perm (List.range' 1 n)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦
      ⟨l[i.1]'(hl.length_eq.trans (List.length_range' ..) ▸ i.isLt) - 1, by
        have hi : i.1 < l.length := hl.length_eq.trans (List.length_range' ..) ▸ i.isLt
        have hmem := List.mem_range'_1.mp (hl.subset (List.getElem_mem hi))
        omega⟩)
    (Finite.injective_iff_bijective.mp <| by
      intro i j hij
      have hnd : l.Nodup := hl.nodup_iff.mpr (List.nodup_range' ..)
      have hi : i.1 < l.length := hl.length_eq.trans (List.length_range' ..) ▸ i.isLt
      have hj : j.1 < l.length := hl.length_eq.trans (List.length_range' ..) ▸ j.isLt
      have hmemi := List.mem_range'_1.mp (hl.subset (List.getElem_mem hi))
      have hmemj := List.mem_range'_1.mp (hl.subset (List.getElem_mem hj))
      have hsub := congrArg Fin.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by dsimp at hsub; omega)))

@[simp, grind =]
lemma permOfOneBasedList_apply {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range' 1 n))
    (i : Fin n) :
    (permOfOneBasedList hl i : ℕ) =
      l[i.1]'(hl.length_eq.trans (List.length_range' ..) ▸ i.isLt) - 1 := rfl

/-- Converting a 1-based permutation list to `Equiv.Perm (Fin n)` and back recovers the list. -/
@[simp, grind =]
theorem permOneBasedList_permOfOneBasedList {n : ℕ} {l : List ℕ}
    (hl : l.Perm (List.range' 1 n)) :
    permOneBasedList (permOfOneBasedList hl) = l := by
  apply List.ext_getElem (by rw [length_permOneBasedList, hl.length_eq, List.length_range'])
  intro i hi₁ hi₂
  rw [permOneBasedList_getElem, permOfOneBasedList_apply]
  exact Nat.sub_add_cancel (List.mem_range'_1.mp (hl.subset (List.getElem_mem hi₂))).1

/-- Converting `τ : Equiv.Perm (Fin n)` to its 1-based list and back recovers `τ`. -/
@[simp, grind =]
theorem permOfOneBasedList_permOneBasedList {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permOfOneBasedList (permOneBasedList_perm τ) = τ :=
  permOneBasedList_injective n (permOneBasedList_permOfOneBasedList _)

/-- Every permutation of `List.range' 1 n` arises as `permOneBasedList τ` for some
`τ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_permOneBasedList_eq {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range' 1 n)) :
    ∃ τ : Equiv.Perm (Fin n), permOneBasedList τ = l :=
  ⟨permOfOneBasedList hl, permOneBasedList_permOfOneBasedList hl⟩

/-- A fast `mergeSort` certificate for `l.Perm (List.range' 1 n)`. -/
theorem perm_range'_of_mergeSort_eq {n : ℕ} {l : List ℕ}
    (h : l.mergeSort (· ≤ ·) = List.range' 1 n) : l.Perm (List.range' 1 n) :=
  h ▸ (List.mergeSort_perm l (· ≤ ·)).symm

section SumBridges

variable {α β : Type*} [AddCommMonoid β]

/-- For a symmetric weight function `w`, the sum over linear directed edges equals the multiset
sum over `linearUndirEdges l`. -/
theorem sum_linearDirEdges_eq_sum_linearUndirEdges (l : List α) (w : α → α → β)
    (hw : ∀ x y, w x y = w y x) :
    ((linearDirEdges l).map (fun p ↦ w p.1 p.2)).sum =
      ((linearUndirEdges l).map (Sym2.lift ⟨w, hw⟩)).sum := by
  simp only [linearUndirEdges, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl

/-- For a symmetric weight function `w`, the sum over cyclic directed edges equals the multiset
sum over `cyclicUndirEdges l`. -/
theorem sum_cyclicDirEdges_eq_sum_cyclicUndirEdges (l : List α) (w : α → α → β)
    (hw : ∀ x y, w x y = w y x) :
    ((cyclicDirEdges l).map (fun p ↦ w p.1 p.2)).sum =
      ((cyclicUndirEdges l).map (Sym2.lift ⟨w, hw⟩)).sum := by
  simp only [cyclicUndirEdges, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl

/-- Exact sum bridge between linear adjacent pairs of `τ : Equiv.Perm (Fin n)` and
`linearDirEdges (permOneBasedList τ)`. -/
theorem sum_fin_linear_eq_linearDirEdges {n : ℕ} (τ : Equiv.Perm (Fin n))
    (w : ℕ → ℕ → β) :
    (∑ i : Fin (n - 1),
      w ((τ ⟨i.1, by omega⟩ : ℕ) + 1) ((τ ⟨i.1 + 1, by omega⟩ : ℕ) + 1)) =
      ((linearDirEdges (permOneBasedList τ)).map (fun p ↦ w p.1 p.2)).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [List.getElem_ofFn, List.getElem_map, linearDirEdges_getElem,
    permOneBasedList_getElem, permOneBasedList_getElem]

/-- Exact sum bridge between cyclic adjacent pairs of `τ : Equiv.Perm (Fin n)` and
`cyclicDirEdges (permOneBasedList τ)`. -/
theorem sum_fin_cyclic_eq_cyclicDirEdges {n : ℕ} (τ : Equiv.Perm (Fin n))
    (w : ℕ → ℕ → β) :
    (∑ i : Fin n,
      w ((τ i : ℕ) + 1) ((τ ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ : ℕ) + 1)) =
      ((cyclicDirEdges (permOneBasedList τ)).map (fun p ↦ w p.1 p.2)).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [List.getElem_ofFn, List.getElem_map, cyclicDirEdges_getElem,
    permOneBasedList_getElem, permOneBasedList_getElem]
  simp

/-- Exact sum bridge between linear adjacent pairs of `τ : Equiv.Perm (Fin n)` and
`linearUndirEdges (permOneBasedList τ)` for symmetric weights. -/
theorem sum_fin_linear_eq_linearUndirEdges {n : ℕ} (τ : Equiv.Perm (Fin n))
    (w : ℕ → ℕ → β) (hw : ∀ x y, w x y = w y x) :
    (∑ i : Fin (n - 1),
      w ((τ ⟨i.1, by omega⟩ : ℕ) + 1) ((τ ⟨i.1 + 1, by omega⟩ : ℕ) + 1)) =
      ((linearUndirEdges (permOneBasedList τ)).map (Sym2.lift ⟨w, hw⟩)).sum := by
  rw [sum_fin_linear_eq_linearDirEdges, sum_linearDirEdges_eq_sum_linearUndirEdges]

/-- Exact sum bridge between cyclic adjacent pairs of `τ : Equiv.Perm (Fin n)` and
`cyclicUndirEdges (permOneBasedList τ)` for symmetric weights. -/
theorem sum_fin_cyclic_eq_cyclicUndirEdges {n : ℕ} (τ : Equiv.Perm (Fin n))
    (w : ℕ → ℕ → β) (hw : ∀ x y, w x y = w y x) :
    (∑ i : Fin n,
      w ((τ i : ℕ) + 1) ((τ ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ : ℕ) + 1)) =
      ((cyclicUndirEdges (permOneBasedList τ)).map (Sym2.lift ⟨w, hw⟩)).sum := by
  rw [sum_fin_cyclic_eq_cyclicDirEdges, sum_cyclicDirEdges_eq_sum_cyclicUndirEdges]

end SumBridges

end PermutationBridge

section CycleSplicing

variable {α : Type*}

/-- Splice a cyclic arrangement `[a, b] ++ X ++ [c, d] ++ Y` at the two directed edges `(a, b)`
and `(c, d)` into the linear arrangement `[a] ++ Y.reverse ++ [d, b] ++ X ++ [c]`. -/
@[expose] def spliceCycleToLinear (a b c d : α) (X Y : List α) : List α :=
  [a] ++ Y.reverse ++ [d, b] ++ X ++ [c]

lemma spliceCycleToLinear_def (a b c d : α) (X Y : List α) :
    spliceCycleToLinear a b c d X Y = [a] ++ Y.reverse ++ [d, b] ++ X ++ [c] := rfl

@[simp, grind =]
lemma length_spliceCycleToLinear (a b c d : α) (X Y : List α) :
    (spliceCycleToLinear a b c d X Y).length = X.length + Y.length + 4 := by
  simp [spliceCycleToLinear]; omega

/-- The spliced linear list is a permutation of the original cyclic list
`[a, b] ++ X ++ [c, d] ++ Y`. -/
theorem spliceCycleToLinear_perm (a b c d : α) (X Y : List α) :
    (spliceCycleToLinear a b c d X Y).Perm ([a, b] ++ X ++ [c, d] ++ Y) := by
  rw [← Multiset.coe_eq_coe]
  simp only [spliceCycleToLinear, List.cons_append, List.nil_append, ← Multiset.cons_coe,
    ← Multiset.coe_add, Multiset.coe_reverse, ← Multiset.singleton_add]
  ac_rfl

/-- Exact undirected-edge multiset balance for 2-edge cycle-to-linear splicing: deleting `s(a, b)`
and `s(c, d)` from the cycle and inserting the bridge edge `s(b, d)` produces the linear edges of
`spliceCycleToLinear a b c d X Y`. -/
theorem linearUndirEdges_spliceCycleToLinear (a b c d : α) (X Y : List α) :
    linearUndirEdges (spliceCycleToLinear a b c d X Y) + {s(a, b), s(c, d)} =
      cyclicUndirEdges ([a, b] ++ X ++ [c, d] ++ Y) + {s(b, d)} := by
  have hL :
      spliceCycleToLinear a b c d X Y = ([d] ++ Y ++ [a]).reverse ++ ([b] ++ X ++ [c]) := by
    simp [spliceCycleToLinear]
  have h1 : ([d] ++ Y ++ [a]).reverse ≠ [] := by simp
  have h2 : [b] ++ X ++ [c] ≠ [] := by simp
  have hlin_splice :
      linearUndirEdges (spliceCycleToLinear a b c d X Y) =
        linearUndirEdges ([d] ++ Y ++ [a]) + {s(b, d)} + linearUndirEdges ([b] ++ X ++ [c]) := by
    rw [hL, linearUndirEdges_append h1 h2, linearUndirEdges_reverse]
    simp [Sym2.eq_swap]
  have hC : [a, b] ++ X ++ [c, d] ++ Y = a :: (([b] ++ X ++ [c]) ++ ([d] ++ Y)) := by simp
  have hne1 : [b] ++ X ++ [c] ≠ [] := by simp
  have hne2 : [d] ++ Y ≠ [] := by simp
  have hcyc :
      cyclicUndirEdges ([a, b] ++ X ++ [c, d] ++ Y) =
        {s(a, b)} + linearUndirEdges ([b] ++ X ++ [c]) + {s(c, d)} +
          linearUndirEdges ([d] ++ Y ++ [a]) := by
    rw [hC, cyclicUndirEdges_cons]
    have hlastC :
        (a :: (([b] ++ X ++ [c]) ++ ([d] ++ Y))).getLast (List.cons_ne_nil _ _) =
          ([d] ++ Y).getLast hne2 := by simp
    have hsplit_a :
        linearUndirEdges (a :: (([b] ++ X ++ [c]) ++ ([d] ++ Y))) =
          {s(a, b)} + linearUndirEdges (([b] ++ X ++ [c]) ++ ([d] ++ Y)) := by
      simp
    have hsplit_mid :
        linearUndirEdges (([b] ++ X ++ [c]) ++ ([d] ++ Y)) =
          linearUndirEdges ([b] ++ X ++ [c]) + {s(c, d)} + linearUndirEdges ([d] ++ Y) := by
      simpa using linearUndirEdges_append hne1 hne2
    have hsplit_end :
        linearUndirEdges ([d] ++ Y ++ [a]) =
          linearUndirEdges ([d] ++ Y) + {s(([d] ++ Y).getLast hne2, a)} := by
      simpa using linearUndirEdges_append (l₁ := [d] ++ Y) (l₂ := [a]) hne2 (by simp)
    rw [hlastC, hsplit_a, hsplit_mid, hsplit_end]
    ac_rfl
  rw [hlin_splice, hcyc]
  have hpair : ({s(a, b), s(c, d)} : Multiset (Sym2 α)) = {s(a, b)} + {s(c, d)} := rfl
  rw [hpair]
  ac_rfl

/-- For any symmetric weight function `w` into an additive commutative group satisfying
`w b d = w a b + w c d`, 2-edge cycle-to-linear splicing preserves the total adjacent edge
weight. -/
theorem sum_weight_spliceCycleToLinear {β : Type*} [AddCommGroup β] (a b c d : α)
    (X Y : List α) (w : α → α → β) (hw : ∀ x y, w x y = w y x)
    (hbal : w b d = w a b + w c d) :
    ((linearDirEdges (spliceCycleToLinear a b c d X Y)).map (fun p ↦ w p.1 p.2)).sum =
      ((cyclicDirEdges ([a, b] ++ X ++ [c, d] ++ Y)).map (fun p ↦ w p.1 p.2)).sum := by
  rw [sum_linearDirEdges_eq_sum_linearUndirEdges _ w hw,
    sum_cyclicDirEdges_eq_sum_cyclicUndirEdges _ w hw]
  have hsum := congrArg (fun m : Multiset (Sym2 α) ↦ (m.map (Sym2.lift ⟨w, hw⟩)).sum)
    (linearUndirEdges_spliceCycleToLinear a b c d X Y)
  have hpair : ({s(a, b), s(c, d)} : Multiset (Sym2 α)) = {s(a, b)} + {s(c, d)} := rfl
  rw [hpair] at hsum
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Sym2.lift_mk] at hsum
  rw [hbal] at hsum
  exact add_right_cancel hsum

/-- Canonical rotation into splice form: whenever `(a, b)` and `(c, d)` are directed cyclic edges
of `l` with `a ≠ c`, `a ≠ d`, and `b ≠ c`, some rotation of `l` has the form
`[a, b] ++ X ++ [c, d] ++ Y`. -/
theorem exists_rotate_eq_spliceForm {l : List α} {a b c d : α}
    (hab : (a, b) ∈ cyclicDirEdges l) (hcd : (c, d) ∈ cyclicDirEdges l)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) :
    ∃ (k : ℕ) (X Y : List α), l.rotate k = [a, b] ++ X ++ [c, d] ++ Y := by
  rw [List.mem_iff_getElem] at hab
  rcases hab with ⟨k, hk, hab_eq⟩
  rw [cyclicDirEdges_getElem] at hab_eq
  have hk' : k < l.length := length_cyclicDirEdges l ▸ hk
  have hlen2 : 2 ≤ l.length := by
    cases l with
    | nil => simp at hk'
    | cons x t =>
      cases t with
      | nil =>
        simp only [cyclicDirEdges_singleton, List.mem_singleton, Prod.mk.injEq] at hcd
        have hx : x = a := by simpa using congrArg Prod.fst hab_eq
        exact absurd (hx.symm.trans hcd.1.symm) hac
      | cons y s => simp
  have hrot_len : (l.rotate k).length = l.length := List.length_rotate l k
  have h0 : (l.rotate k)[0]'(by omega) = a := by
    rw [List.getElem_rotate]
    simpa [Nat.mod_eq_of_lt hk'] using congrArg Prod.fst hab_eq
  have h1 : (l.rotate k)[1]'(by omega) = b := by
    rw [List.getElem_rotate]
    simpa [Nat.add_comm] using congrArg Prod.snd hab_eq
  cases hrot : l.rotate k with
  | nil => simp [hrot] at hrot_len; omega
  | cons x t =>
    cases t with
    | nil => simp [hrot] at hrot_len; omega
    | cons y r =>
      have hx : x = a := by simpa [hrot] using h0
      have hy : y = b := by simpa [hrot] using h1
      subst x y
      have hcd_rot : (c, d) ∈ cyclicDirEdges (a :: b :: r) := by
        rw [← hrot, mem_cyclicDirEdges_rotate]; exact hcd
      rw [cyclicDirEdges_cons_eq_linearDirEdges_append, linearDirEdges_cons_cons,
        List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hcd_rot
      rcases hcd_rot with hEq1 | hMid | hLast
      · exact absurd (congrArg Prod.fst hEq1).symm hac
      · cases r with
        | nil => simp at hMid
        | cons u s =>
          rw [linearDirEdges_cons_cons, List.mem_cons] at hMid
          rcases hMid with hEq2 | hTail
          · exact absurd (congrArg Prod.fst hEq2).symm hbc
          · rcases mem_linearDirEdges_iff_exists_append.mp hTail with ⟨X, Y, hXY⟩
            refine ⟨k, X, Y, ?_⟩
            rw [hrot, hXY]
            simp [List.append_assoc]
      · exact absurd (congrArg Prod.snd hLast).symm had

/-- Given two directed cyclic edges `(a, b)` and `(c, d)` of `l` with `a ≠ c`, `a ≠ d`, and
`b ≠ c`, there exists a permutation `l'` of `l` satisfying the 2-edge cycle-to-linear balance
`linearUndirEdges l' + {s(a, b), s(c, d)} = cyclicUndirEdges l + {s(b, d)}`. -/
theorem exists_spliceLinear_of_dirEdges {l : List α} {a b c d : α}
    (hab : (a, b) ∈ cyclicDirEdges l) (hcd : (c, d) ∈ cyclicDirEdges l)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) :
    ∃ l' : List α, l'.Perm l ∧
      linearUndirEdges l' + {s(a, b), s(c, d)} = cyclicUndirEdges l + {s(b, d)} := by
  rcases exists_rotate_eq_spliceForm hab hcd hac had hbc with ⟨k, X, Y, hrot⟩
  refine ⟨spliceCycleToLinear a b c d X Y, ?_, ?_⟩
  · exact (spliceCycleToLinear_perm a b c d X Y).trans (hrot ▸ List.rotate_perm l k)
  · rw [linearUndirEdges_spliceCycleToLinear, ← hrot, cyclicUndirEdges_rotate]

end CycleSplicing

section CycleExpansion

variable {α : Type*}

/-- Simultaneous edge-to-path cyclic expansion: replace each cyclic directed edge `(u, v)` of `l`
by the path starting at `u` followed by `ins u v`. -/
@[expose] def expandCycle (ins : α → α → List α) (l : List α) : List α :=
  (cyclicDirEdges l).flatMap (fun e ↦ e.1 :: ins e.1 e.2)

lemma expandCycle_def (ins : α → α → List α) (l : List α) :
    expandCycle ins l = (cyclicDirEdges l).flatMap (fun e ↦ e.1 :: ins e.1 e.2) := rfl

@[simp, grind =]
lemma expandCycle_nil (ins : α → α → List α) : expandCycle ins [] = [] := rfl

private lemma coe_flatMap_cons {γ : Type*} (f : γ → α) (g : γ → List α) (xs : List γ) :
    ((xs.flatMap (fun x ↦ f x :: g x) : List α) : Multiset α) =
      ((xs.map f : List α) : Multiset α) + ((xs.flatMap g : List α) : Multiset α) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    rw [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.coe_add, ih]
    simp only [← Multiset.singleton_add]
    ac_rfl

/-- As a multiset, `expandCycle ins l` equals the original vertices `l` plus all inserted
interior vertices. -/
theorem coe_expandCycle (ins : α → α → List α) (l : List α) :
    (expandCycle ins l : Multiset α) =
      (l : Multiset α) + ((cyclicDirEdges l).flatMap (fun e ↦ ins e.1 e.2) : Multiset α) := by
  rw [expandCycle_def, coe_flatMap_cons, cyclicDirEdges_map_fst]

/-- The length of `expandCycle ins l` equals `l.length` plus the sum of the lengths of all
inserted edge paths. -/
@[simp, grind =]
theorem length_expandCycle (ins : α → α → List α) (l : List α) :
    (expandCycle ins l).length =
      l.length + ((cyclicDirEdges l).map (fun e ↦ (ins e.1 e.2).length)).sum := by
  simpa [List.length_flatMap] using congrArg Multiset.card (coe_expandCycle ins l)

private def IsChained : List (α × α) → α → Prop
  | [], _ => True
  | [e], z => e.2 = z
  | e₁ :: e₂ :: es, z => e₁.2 = e₂.1 ∧ IsChained (e₂ :: es) z

private lemma isChained_linearDirEdges_append_last (a : α) (t : List α) (z : α) :
    IsChained (linearDirEdges (a :: t) ++ [((a :: t).getLast (List.cons_ne_nil a t), z)]) z := by
  induction t generalizing a with
  | nil => simp [IsChained]
  | cons b s ih =>
    simp only [linearDirEdges_cons_cons, List.cons_append, List.getLast_cons_cons]
    cases s with
    | nil => simp [IsChained]
    | cons c r =>
      have hrec := ih b
      simp only [linearDirEdges_cons_cons, List.cons_append, List.getLast_cons_cons] at hrec ⊢
      exact ⟨rfl, hrec⟩

private lemma linearDirEdges_flatMap_append_of_isChained (ins : α → α → List α)
    (es : List (α × α)) (z : α) (hchain : IsChained es z) :
    linearDirEdges (es.flatMap (fun e ↦ e.1 :: ins e.1 e.2) ++ [z]) =
      es.flatMap (fun e ↦ linearDirEdges (e.1 :: ins e.1 e.2 ++ [e.2])) := by
  induction es with
  | nil => simp
  | cons e₁ rest ih =>
    cases rest with
    | nil =>
      simp only [IsChained] at hchain
      subst hchain
      simp
    | cons e₂ rest' =>
      rcases hchain with ⟨hlink, hrest⟩
      have hne1 : e₁.1 :: ins e₁.1 e₁.2 ≠ [] := List.cons_ne_nil _ _
      have hne2 :
          ((e₂ :: rest').flatMap (fun e ↦ e.1 :: ins e.1 e.2)) ++ [z] ≠ [] := by simp
      have hhead2 :
          (((e₂ :: rest').flatMap (fun e ↦ e.1 :: ins e.1 e.2)) ++ [z]).head hne2 = e₂.1 := by
        simp
      rw [List.flatMap_cons, List.append_assoc, linearDirEdges_append hne1 hne2, hhead2, ← hlink,
        ← linearDirEdges_append_singleton hne1 e₁.2, ih hrest]
      rfl

/-- Exact directed-edge expansion law: the cyclic directed edges of `expandCycle ins l` are the
concatenation of the linear directed edge lists of the expanded paths `e.1 :: ins e.1 e.2 ++ [e.2]`
over all `e ∈ cyclicDirEdges l`. -/
theorem cyclicDirEdges_expandCycle (ins : α → α → List α) (l : List α) :
    cyclicDirEdges (expandCycle ins l) =
      (cyclicDirEdges l).flatMap (fun e ↦ linearDirEdges (e.1 :: ins e.1 e.2 ++ [e.2])) := by
  cases l with
  | nil => rfl
  | cons a t =>
    have hhead_cyc : ∃ b rest, cyclicDirEdges (a :: t) = (a, b) :: rest := by
      cases t with
      | nil => exact ⟨a, [], rfl⟩
      | cons b s => exact ⟨b, (b :: s).zip (s ++ [a]), rfl⟩
    rcases hhead_cyc with ⟨b, rest, hcyc⟩
    have hexp :
        expandCycle ins (a :: t) =
          a :: (ins a b ++ rest.flatMap (fun e ↦ e.1 :: ins e.1 e.2)) := by
      simp [expandCycle, hcyc]
    rw [hexp, cyclicDirEdges_cons_eq_linearDirEdges_append,
      ← linearDirEdges_append_singleton (List.cons_ne_nil _ _) a, ← hexp, expandCycle_def]
    refine linearDirEdges_flatMap_append_of_isChained ins (cyclicDirEdges (a :: t)) a ?_
    rw [cyclicDirEdges_cons_eq_linearDirEdges_append]
    exact isChained_linearDirEdges_append_last a t a

private lemma coe_map_flatMap {γ δ ε : Type*} (f : γ → List δ) (g : δ → ε)
    (xs : List γ) :
    (((xs.flatMap f).map g : List ε) : Multiset ε) =
      (xs.map (fun x ↦ (((f x).map g : List ε) : Multiset ε))).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
    rw [← Multiset.coe_add, ih]

/-- Exact undirected-edge expansion law for `expandCycle ins l`. -/
theorem cyclicUndirEdges_expandCycle (ins : α → α → List α) (l : List α) :
    cyclicUndirEdges (expandCycle ins l) =
      ((cyclicDirEdges l).map (fun e ↦ linearUndirEdges (e.1 :: ins e.1 e.2 ++ [e.2]))).sum := by
  simp only [cyclicUndirEdges, linearUndirEdges, cyclicDirEdges_expandCycle]
  exact coe_map_flatMap (fun e ↦ linearDirEdges (e.1 :: ins e.1 e.2 ++ [e.2]))
    (fun p ↦ s(p.1, p.2)) (cyclicDirEdges l)

/-- A directed edge belongs to `cyclicDirEdges (expandCycle ins l)` if and only if it appears as
a linear edge in the expanded path of some cyclic edge of `l`. -/
theorem mem_cyclicDirEdges_expandCycle_iff {ins : α → α → List α} {l : List α}
    {e' : α × α} :
    e' ∈ cyclicDirEdges (expandCycle ins l) ↔
      ∃ e ∈ cyclicDirEdges l, e' ∈ linearDirEdges (e.1 :: ins e.1 e.2 ++ [e.2]) := by
  rw [cyclicDirEdges_expandCycle, List.mem_flatMap]

/-- Any cyclic edge `e` of `l` with empty insertion `ins e.1 e.2 = []` survives untouched in
`cyclicDirEdges (expandCycle ins l)`. -/
theorem mem_cyclicDirEdges_expandCycle_of_nil {ins : α → α → List α} {l : List α}
    {e : α × α} (he : e ∈ cyclicDirEdges l) (hins : ins e.1 e.2 = []) :
    e ∈ cyclicDirEdges (expandCycle ins l) := by
  rw [mem_cyclicDirEdges_expandCycle_iff]
  exact ⟨e, he, by simp [hins]⟩

/-- An undirected edge belongs to `cyclicUndirEdges (expandCycle ins l)` if and only if it belongs
to the undirected linear edges of the expanded path of some cyclic edge of `l`. -/
theorem mem_cyclicUndirEdges_expandCycle_iff {ins : α → α → List α} {l : List α}
    {u : Sym2 α} :
    u ∈ cyclicUndirEdges (expandCycle ins l) ↔
      ∃ e ∈ cyclicDirEdges l, u ∈ linearUndirEdges (e.1 :: ins e.1 e.2 ++ [e.2]) := by
  induction u using Sym2.ind with
  | _ a b =>
    simp only [mem_cyclicUndirEdges_iff, mem_linearUndirEdges_iff,
      mem_cyclicDirEdges_expandCycle_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨e, he, h⟩ ↦ ⟨e, he, Or.inl h⟩)
        (fun ⟨e, he, h⟩ ↦ ⟨e, he, Or.inr h⟩),
      fun ⟨e, he, h⟩ ↦ h.imp (fun h ↦ ⟨e, he, h⟩) (fun h ↦ ⟨e, he, h⟩)⟩

/-- If `l` is duplicate-free and the inserted vertices are duplicate-free and disjoint from `l`,
then `expandCycle ins l` is duplicate-free. -/
theorem nodup_expandCycle {ins : α → α → List α} {l : List α} (hl : l.Nodup)
    (hins : ((cyclicDirEdges l).flatMap (fun e ↦ ins e.1 e.2)).Nodup)
    (hdisj : List.Disjoint l ((cyclicDirEdges l).flatMap (fun e ↦ ins e.1 e.2))) :
    (expandCycle ins l).Nodup := by
  rw [← Multiset.coe_nodup, coe_expandCycle, Multiset.nodup_add]
  refine ⟨Multiset.coe_nodup.mpr hl, Multiset.coe_nodup.mpr hins, Multiset.disjoint_left.mpr ?_⟩
  intro x hx₁ hx₂
  exact hdisj (Multiset.mem_coe.mp hx₁) (Multiset.mem_coe.mp hx₂)

end CycleExpansion

section ReciprocalSumReflection

/-- The least common multiple of a list of natural numbers, with empty list defaulting to `1`. -/
@[expose] def lcmList (ds : List ℕ) : ℕ :=
  ds.foldl Nat.lcm 1

lemma lcmList_def (ds : List ℕ) : lcmList ds = ds.foldl Nat.lcm 1 := rfl

@[simp, grind =] lemma lcmList_nil : lcmList [] = 1 := rfl

private lemma foldl_lcm_eq (a : ℕ) (ds : List ℕ) :
    ds.foldl Nat.lcm a = Nat.lcm a (lcmList ds) := by
  induction ds generalizing a with
  | nil => simp [lcmList]
  | cons d rest ih =>
    rw [List.foldl_cons, ih (Nat.lcm a d)]
    conv_rhs => rw [lcmList_def, List.foldl_cons, Nat.lcm_one_left, ih d]
    rw [Nat.lcm_assoc]

@[simp, grind =]
lemma lcmList_cons (d : ℕ) (ds : List ℕ) : lcmList (d :: ds) = Nat.lcm d (lcmList ds) := by
  rw [lcmList_def, List.foldl_cons, Nat.lcm_one_left, foldl_lcm_eq]

/-- Every element of `ds` divides `lcmList ds`. -/
theorem dvd_lcmList {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) : d ∣ lcmList ds := by
  induction ds with
  | nil => simp at hd
  | cons a rest ih =>
    rw [lcmList_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hmem) (Nat.dvd_lcm_right _ _)

/-- If every element of `ds` is positive, then `lcmList ds` is positive. -/
theorem lcmList_pos {ds : List ℕ} (h : ∀ d ∈ ds, 0 < d) : 0 < lcmList ds := by
  induction ds with
  | nil => simp
  | cons a rest ih =>
    rw [lcmList_cons]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (h a List.mem_cons_self))
      (Nat.ne_of_gt (ih (fun d hd ↦ h d (List.mem_cons_of_mem a hd)))))

/-- LCM-based rational reciprocal-sum reflection: if a positive common multiple `L` of positive
denominators `ds` satisfies `(ds.map (fun d ↦ L / d)).sum = L` in `ℕ`, then the rational
reciprocal sum `(ds.map (fun d : ℕ ↦ (d : ℚ)⁻¹)).sum` equals `1`. -/
theorem sum_inv_eq_one_of_lcm_check (ds : List ℕ) (L : ℕ) (hL : 0 < L)
    (hd : ∀ d ∈ ds, 0 < d ∧ d ∣ L) (hsum : (ds.map (fun d ↦ L / d)).sum = L) :
    (ds.map (fun d : ℕ ↦ (d : ℚ)⁻¹)).sum = 1 := by
  have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  apply mul_left_cancel₀ hL_ne
  rw [mul_one]
  have hmul :
      (L : ℚ) * (ds.map (fun d : ℕ ↦ (d : ℚ)⁻¹)).sum =
        ((ds.map (fun d ↦ L / d)).sum : ℚ) := by
    clear hsum
    induction ds with
    | nil => simp
    | cons d rest ih =>
      have hd_self := hd d List.mem_cons_self
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_self.1)
      have hterm : (L : ℚ) * (d : ℚ)⁻¹ = ((L / d : ℕ) : ℚ) := by
        rw [mul_inv_eq_iff_eq_mul₀ hd_ne, ← Nat.cast_mul, Nat.div_mul_cancel hd_self.2]
      simp only [List.map_cons, List.sum_cons, mul_add, Nat.cast_add, hterm,
        ih (fun x hx ↦ hd x (List.mem_cons_of_mem d hx))]
  rw [hmul, hsum]

/-- Computable Boolean verifier checking that all denominators in `ds` are positive and that
their reciprocals sum to `1`, via exact `ℕ` arithmetic modulo `lcmList ds`. -/
@[expose] def checkRecipSumOne (ds : List ℕ) : Bool :=
  let L := lcmList ds
  ds.all (fun d ↦ decide (0 < d)) && decide ((ds.map (fun d ↦ L / d)).sum = L)

lemma checkRecipSumOne_def (ds : List ℕ) :
    checkRecipSumOne ds =
      (ds.all (fun d ↦ decide (0 < d)) &&
        decide ((ds.map (fun d ↦ lcmList ds / d)).sum = lcmList ds)) := rfl

/-- Soundness of `checkRecipSumOne`: whenever `checkRecipSumOne ds = true`, the rational
reciprocal sum of `ds` equals `1`. -/
theorem sum_inv_eq_one_of_checkRecipSumOne {ds : List ℕ} (h : checkRecipSumOne ds = true) :
    (ds.map (fun d : ℕ ↦ (d : ℚ)⁻¹)).sum = 1 := by
  rw [checkRecipSumOne_def, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd ↦ of_decide_eq_true (h.1 d hd)
  exact sum_inv_eq_one_of_lcm_check ds (lcmList ds) (lcmList_pos hpos)
    (fun d hd ↦ ⟨hpos d hd, dvd_lcmList hd⟩) h.2

end ReciprocalSumReflection

section Witnesses

/-- Non-vacuity witness for `spliceCycleToLinear` and `linearUndirEdges_spliceCycleToLinear` on
`[1, 2, 3, 4] : List ℕ`. -/
private theorem spliceCycleToLinear_witness :
    spliceCycleToLinear (1 : ℕ) 2 3 4 [] [] = [1, 4, 2, 3] ∧
      linearUndirEdges ([1, 4, 2, 3] : List ℕ) + {s(1, 2), s(3, 4)} =
        cyclicUndirEdges ([1, 2, 3, 4] : List ℕ) + {s(2, 4)} :=
  ⟨rfl, linearUndirEdges_spliceCycleToLinear (1 : ℕ) 2 3 4 [] []⟩

/-- Non-vacuity witness for `expandCycle`, `cyclicDirEdges_expandCycle`, and `nodup_expandCycle`
on `[1, 2, 3] : List ℕ`. -/
private theorem expandCycle_witness :
    let ins : ℕ → ℕ → List ℕ := fun u v ↦ if u = 1 ∧ v = 2 then [4] else []
    expandCycle ins [1, 2, 3] = [1, 4, 2, 3] ∧ (expandCycle ins [1, 2, 3]).Nodup := by
  refine ⟨rfl, nodup_expandCycle (by decide) (by decide) ?_⟩
  intro x hx₁ hx₂
  simp [cyclicDirEdges] at hx₁ hx₂
  omega

/-- Non-vacuity witness for `count_cyclicUndirEdges_le_one` on a `3`-cycle in `ℕ`. -/
private theorem count_cyclicUndirEdges_le_one_witness :
    (cyclicUndirEdges ([1, 2, 3] : List ℕ)).count s(1, 2) = 1 := by decide

/-- Sharpness counterexample for `count_cyclicUndirEdges_le_one`: on a duplicate-free `2`-cycle
`[1, 2]`, the undirected edge `s(1, 2)` has multiplicity `2`, showing `3 ≤ l.length` is sharp. -/
theorem count_cyclicUndirEdges_pair_sharp :
    ([1, 2] : List ℕ).Nodup ∧ (cyclicUndirEdges ([1, 2] : List ℕ)).count s(1, 2) = 2 := by
  decide

/-- Positive witness for `checkRecipSumOne` and `sum_inv_eq_one_of_checkRecipSumOne` on
`[2, 3, 6]`. -/
private theorem checkRecipSumOne_witness_pos :
    checkRecipSumOne [2, 3, 6] = true ∧
      (([2, 3, 6] : List ℕ).map (fun d : ℕ ↦ (d : ℚ)⁻¹)).sum = 1 :=
  ⟨rfl, sum_inv_eq_one_of_checkRecipSumOne rfl⟩

/-- Negative witness for `checkRecipSumOne` on `[2, 3]`. -/
private theorem checkRecipSumOne_witness_neg : checkRecipSumOne [2, 3] = false := rfl

end Witnesses

end PaperLib.Combinatorics
