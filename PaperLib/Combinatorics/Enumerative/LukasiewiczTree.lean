module

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.Combinatorics.RecursiveTree.LeafHeight

/-!
# Plane Trees and the Łukasiewicz Path Bijection

Combinatorial correspondence between Łukasiewicz lattice paths (`LukasiewiczPath ℓ`) of length `ℓ`
and unlabelled rooted ordered (plane) trees (`OrderedTree Unit`) with `ℓ + 1` vertices, together
with the left--right mirror involution (`OrderedTree.mirror`, `LukasiewiczPath.mirror`),
pre-order internal degree sequences (`OrderedTree.internalDegrees`), up-step profiles
(`LukasiewiczPath.profile`), profile-length balance, and Catalan enumeration
(`card_orderedTree_unit`).

## Main declarations

- `OrderedTree.mirror`, `OrderedTree.mirror_node`, `OrderedTree.mirror_mirror`,
  `OrderedTree.mirrorEquiv`, `OrderedTree.nodeCount_mirror`, `OrderedTree.numLeaves_mirror`,
  `OrderedTree.numNonleaves_mirror`: left--right reflection involution on ordered trees and count
  invariance.
- `OrderedTree.internalDegrees`, `OrderedTree.internalDegrees_node_of_ne_nil`,
  `OrderedTree.length_internalDegrees`, `OrderedTree.mem_internalDegrees_pos`,
  `OrderedTree.sum_internalDegrees_add_one`, `OrderedTree.internalDegrees_mirror_perm`,
  `OrderedTree.nonrootInternalDegrees_mirror_perm`: pre-order out-degrees of internal vertices and
  multiset preservation under reflection.
- `OrderedTree.toLukasiewiczList`, `OrderedTree.toLukasiewiczPath`,
  `OrderedTree.length_toLukasiewiczList`, `OrderedTree.sum_toLukasiewiczList`,
  `OrderedTree.getLast?_toLukasiewiczList`, `OrderedTree.toLukasiewiczList_prefix_nonneg`,
  `OrderedTree.toLukasiewiczList_eq_ofFn_steps_append`: pre-order transcription of plane trees into
  Łukasiewicz step sequences and paths.
- `LukasiewiczPath.upIndices`, `LukasiewiczPath.profile`,
  `LukasiewiczPath.count_profile_eq_upCount`, `LukasiewiczPath.sum_profile_eq_totalDownCount`,
  `LukasiewiczPath.sum_profile_add_length_profile`: up-step index lists, degree profiles, and
  profile-length balance.
- `OrderedTree.lukaStepStack`, `OrderedTree.ofLukasiewiczPath`, `LukasiewiczPath.equivOrderedTree`,
  `OrderedTree.instFintypeNodeCountEq`, `OrderedTree.card_orderedTree_unit`,
  `LukasiewiczPath.mirror`, `LukasiewiczPath.mirrorEquiv`, `LukasiewiczPath.profile_mirror_perm`,
  `LukasiewiczPath.steps_zero_mirror`: stack-based inverse bijection, profile conservation, Catalan
  counting, and induced path mirror involution.
- `OrderedTree.exists_mirror_ne_self`, `LukasiewiczPath.card_orderedTree_unit_three`: asymmetry
  and Catalan-count non-vacuity witnesses.
-/

@[expose] public section

open Finset

/-! ### 1. Left--Right Mirror Involution and Internal Degree Sequences on Ordered Trees -/

namespace OrderedTree

section MirrorAndDegrees

variable {α : Type*}

mutual
  /-- Left--right mirror reflection of a rooted ordered tree, recursively reversing child order at
  every vertex. -/
  def mirror : OrderedTree α → OrderedTree α
    | .node l cs => .node l (mirrorList cs).reverse

  /-- Componentwise mirror reflection across a list of ordered trees. -/
  def mirrorList : List (OrderedTree α) → List (OrderedTree α)
    | [] => []
    | c :: cs => mirror c :: mirrorList cs
end

private theorem mirrorList_eq_map (cs : List (OrderedTree α)) :
    mirrorList cs = cs.map mirror := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [mirrorList, List.map_cons, ih]

/-- Recursive unfolding of `OrderedTree.mirror` on `node l cs`. -/
@[simp, grind =]
theorem mirror_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).mirror = node l (cs.map mirror).reverse := by
  rw [mirror, mirrorList_eq_map]

/-- Reflecting a single-vertex leaf returns the same leaf. -/
theorem mirror_leaf (l : α) : (node l []).mirror = node l [] := rfl

/-- Reflecting an ordered tree preserves its root label. -/
@[simp]
theorem label_mirror (t : OrderedTree α) : t.mirror.label = t.label := by
  cases t; simp

/-- Reflecting an ordered tree reverses and reflects its direct child subtrees. -/
@[simp]
theorem children_mirror (t : OrderedTree α) :
    t.mirror.children = (t.children.map mirror).reverse := by
  cases t; simp

/-- Left--right reflection is an involution on ordered trees. -/
@[simp]
theorem mirror_mirror (t : OrderedTree α) : t.mirror.mirror = t := by
  induction t with
  | node l cs ih =>
    rw [mirror_node, mirror_node]
    congr 1
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    exact (List.map_congr_left (g := id) fun c hc ↦ ih c hc).trans (List.map_id cs)

/-- Left--right reflection is injective. -/
theorem mirror_injective : Function.Injective (mirror (α := α)) := fun _ _ h ↦ by
  have h' := congrArg mirror h
  simpa using h'

/-- Left--right reflection as an equivalence on `OrderedTree α`. -/
def mirrorEquiv (α : Type*) : OrderedTree α ≃ OrderedTree α where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror

/-- Forward application of `OrderedTree.mirrorEquiv` equals `OrderedTree.mirror`. -/
@[simp]
theorem mirrorEquiv_apply (t : OrderedTree α) : mirrorEquiv α t = t.mirror := rfl

/-- Inverse application of `OrderedTree.mirrorEquiv` equals `OrderedTree.mirror`. -/
@[simp]
theorem mirrorEquiv_symm_apply (t : OrderedTree α) : (mirrorEquiv α).symm t = t.mirror := rfl

private theorem sum_map_reverse {β : Type*} (f : β → ℕ) (l : List β) :
    (l.reverse.map f).sum = (l.map f).sum := by
  rw [List.map_reverse]
  exact (List.reverse_perm (l.map f)).sum_eq

/-- Mirroring preserves the total vertex count of an ordered tree. -/
@[simp]
theorem nodeCount_mirror (t : OrderedTree α) : t.mirror.nodeCount = t.nodeCount := by
  induction t with
  | node l cs ih =>
    rw [mirror_node, nodeCount_node, nodeCount_node, sum_map_reverse]
    congr 1
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun c hc ↦ ih c hc)

/-- Mirroring preserves the leaf predicate. -/
@[simp]
theorem isLeaf_mirror (t : OrderedTree α) : t.mirror.IsLeaf ↔ t.IsLeaf := by
  rw [isLeaf_iff_nodeCount_eq_one, nodeCount_mirror, isLeaf_iff_nodeCount_eq_one]

/-- Mirroring preserves the leaf count of an ordered tree. -/
@[simp]
theorem numLeaves_mirror (t : OrderedTree α) : t.mirror.numLeaves = t.numLeaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [mirror_node, numLeaves_node_of_ne_nil l (by simp),
        numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _), sum_map_reverse, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun d hd ↦ ih d hd)

/-- Mirroring preserves the internal-vertex count of an ordered tree. -/
@[simp]
theorem numNonleaves_mirror (t : OrderedTree α) : t.mirror.numNonleaves = t.numNonleaves := by
  have h1 := t.nodeCount_eq_numLeaves_add_numNonleaves
  have h2 := t.mirror.nodeCount_eq_numLeaves_add_numNonleaves
  rw [nodeCount_mirror, numLeaves_mirror] at h2
  omega

mutual
  /-- Depth-first pre-order list of out-degrees (child counts) of all internal (non-leaf)
  vertices in a rooted ordered tree. -/
  def internalDegrees : OrderedTree α → List ℕ
    | .node _ [] => []
    | .node _ (c :: cs) => (c :: cs).length :: (internalDegrees c ++ internalDegreesList cs)

  /-- Concatenated pre-order internal-degree lists across a list of child subtrees. -/
  def internalDegreesList : List (OrderedTree α) → List ℕ
    | [] => []
    | c :: cs => internalDegrees c ++ internalDegreesList cs
end

private theorem internalDegreesList_eq_flatten (cs : List (OrderedTree α)) :
    internalDegreesList cs = (cs.map internalDegrees).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [internalDegreesList, List.map_cons, List.flatten_cons, ih]

/-- A leaf has no internal vertices, so its internal degree list is empty. -/
@[simp, grind =]
theorem internalDegrees_leaf (l : α) : (node l []).internalDegrees = [] := rfl

/-- For an internal node `node l cs` (`cs ≠ []`), `internalDegrees` prepends `cs.length` to the
concatenated child internal degree lists. -/
theorem internalDegrees_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] →
      (node l cs).internalDegrees = cs.length :: (cs.map internalDegrees).flatten
  | [], hcs => absurd rfl hcs
  | c :: cs, _ => by
    simp only [internalDegrees, internalDegreesList_eq_flatten, List.map_cons, List.flatten_cons]

/-- The length of `t.internalDegrees` equals `t.numNonleaves`. -/
@[simp, grind =]
theorem length_internalDegrees (t : OrderedTree α) :
    t.internalDegrees.length = t.numNonleaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [internalDegrees_node_of_ne_nil l (List.cons_ne_nil _ _),
        numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _), List.length_cons,
        List.length_flatten, List.map_map, Nat.add_comm]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun d hd ↦ ih d hd)

/-- Every internal vertex recorded in `t.internalDegrees` has out-degree at least `1`. -/
theorem mem_internalDegrees_pos {t : OrderedTree α} {d : ℕ} (hd : d ∈ t.internalDegrees) :
    1 ≤ d := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp at hd
    | cons c cs =>
      rw [internalDegrees_node_of_ne_nil l (List.cons_ne_nil _ _), List.mem_cons] at hd
      rcases hd with rfl | hmem
      · simp
      · rcases List.mem_flatten.mp hmem with ⟨xs, hxs, hdx⟩
        rcases List.mem_map.mp hxs with ⟨e, he, rfl⟩
        exact ih e he hdx

/-- Every internal degree contributes its outgoing edges, so
`t.internalDegrees.sum + 1 = t.nodeCount`. -/
theorem sum_internalDegrees_add_one (t : OrderedTree α) :
    t.internalDegrees.sum + 1 = t.nodeCount := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [internalDegrees_node_of_ne_nil l (List.cons_ne_nil _ _), nodeCount_node,
        List.sum_cons, List.sum_flatten, List.map_map]
      have hmap : ((c :: cs).map fun e ↦ e.internalDegrees.sum + 1) =
          (c :: cs).map nodeCount :=
        List.map_congr_left fun e he ↦ ih e he
      have hsum_add : ((c :: cs).map fun e ↦ e.internalDegrees.sum + 1).sum =
          ((c :: cs).map (List.sum ∘ internalDegrees)).sum + (c :: cs).length := by
        clear hmap ih
        induction (c :: cs) with
        | nil => simp
        | cons x xs ihxs => simp only [List.map_cons, List.sum_cons, Function.comp_apply,
            List.length_cons, ihxs]; omega
      rw [hmap] at hsum_add
      omega

private theorem flatten_map_perm_of_perm {β γ : Type*} (f : β → List γ) :
    ∀ {xs ys : List β}, xs.Perm ys → (xs.map f).flatten.Perm (ys.map f).flatten
  | _, _, .nil => by simp
  | _, _, .cons x hperm => by
    simp only [List.map_cons, List.flatten_cons]
    exact (flatten_map_perm_of_perm f hperm).append_left (f x)
  | _, _, .swap x y l => by
    simp only [List.map_cons, List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | _, _, .trans h₁ h₂ =>
    (flatten_map_perm_of_perm f h₁).trans (flatten_map_perm_of_perm f h₂)

private theorem flatten_map_congr_perm {β γ : Type*} {f g : β → List γ}
    (xs : List β) (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.map f).flatten.Perm (xs.map g).flatten := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Reversing the child order preserves the multiset of non-root internal degrees. -/
theorem nonrootInternalDegrees_mirror_perm (t : OrderedTree α) :
    (t.mirror.children.map internalDegrees).flatten.Perm
      (t.children.map internalDegrees).flatten := by
  induction t with
  | node l cs ih =>
    rw [children_mirror, children_node]
    have hrev : ((cs.map mirror).reverse.map internalDegrees).flatten.Perm
        ((cs.map mirror).map internalDegrees).flatten :=
      flatten_map_perm_of_perm internalDegrees (List.reverse_perm _)
    refine hrev.trans ?_
    rw [List.map_map]
    refine flatten_map_congr_perm cs fun c hc ↦ ?_
    cases c with
    | node lc ccs =>
      cases ccs with
      | nil => simp
      | cons d ds =>
        change (node lc (d :: ds)).mirror.internalDegrees.Perm (node lc (d :: ds)).internalDegrees
        rw [mirror_node, internalDegrees_node_of_ne_nil lc (by simp),
          internalDegrees_node_of_ne_nil lc (List.cons_ne_nil _ _)]
        simp only [List.length_reverse, List.length_map]
        refine List.Perm.cons _ ?_
        have hchild := ih (node lc (d :: ds)) hc
        simpa [mirror_node] using hchild

/-- Left--right reflection preserves the multiset of all internal vertex out-degrees. -/
theorem internalDegrees_mirror_perm (t : OrderedTree α) :
    t.mirror.internalDegrees.Perm t.internalDegrees := by
  cases t with
  | node l cs =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [mirror_node, internalDegrees_node_of_ne_nil l (by simp),
        internalDegrees_node_of_ne_nil l (List.cons_ne_nil _ _)]
      simp only [List.length_reverse, List.length_map]
      refine List.Perm.cons _ ?_
      simpa [mirror_node] using (node l (c :: cs)).nonrootInternalDegrees_mirror_perm

end MirrorAndDegrees

/-! ### 2. Pre-Order Łukasiewicz Transcription of Ordered Trees -/

section TreeToLukasiewicz

variable {α : Type*}

mutual
  /-- Pre-order transcription of a rooted ordered tree into a `ℤ`-valued step sequence: leaves emit
  `-1` and internal vertices with `k + 1` children emit `k` followed by the transcriptions of their
  children from left to right. -/
  def toLukasiewiczList : OrderedTree α → List ℤ
    | .node _ [] => [-1]
    | .node _ (c :: cs) => (cs.length : ℤ) :: (toLukasiewiczList c ++ toLukasiewiczListList cs)

  /-- Concatenated pre-order Łukasiewicz step transcriptions across a list of child subtrees. -/
  def toLukasiewiczListList : List (OrderedTree α) → List ℤ
    | [] => []
    | c :: cs => toLukasiewiczList c ++ toLukasiewiczListList cs
end

private theorem toLukasiewiczListList_eq_flatten (cs : List (OrderedTree α)) :
    toLukasiewiczListList cs = (cs.map toLukasiewiczList).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [toLukasiewiczListList, List.map_cons, List.flatten_cons, ih]

/-- The transcription of a single-vertex leaf tree `node l []` is `[-1]`. -/
@[simp, grind =]
theorem toLukasiewiczList_leaf (l : α) : (node l []).toLukasiewiczList = [-1] := rfl

/-- Transcription recurrence for an internal node `node l cs` (`cs ≠ []`). -/
theorem toLukasiewiczList_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] →
      (node l cs).toLukasiewiczList =
        ((cs.length - 1 : ℕ) : ℤ) :: (cs.map toLukasiewiczList).flatten
  | [], hcs => absurd rfl hcs
  | c :: cs, _ => by
    simp only [toLukasiewiczList, toLukasiewiczListList_eq_flatten, List.length_cons,
      Nat.add_sub_cancel, List.map_cons, List.flatten_cons]

/-- The length of `t.toLukasiewiczList` equals `t.nodeCount`. -/
@[simp, grind =]
theorem length_toLukasiewiczList (t : OrderedTree α) :
    t.toLukasiewiczList.length = t.nodeCount := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [toLukasiewiczList_node_of_ne_nil l (List.cons_ne_nil _ _), nodeCount_node,
        List.length_cons, List.length_flatten, List.map_map, Nat.add_comm]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun d hd ↦ ih d hd)

/-- Every entry of `t.toLukasiewiczList` is at least `-1`. -/
theorem le_of_mem_toLukasiewiczList (t : OrderedTree α) :
    ∀ s ∈ t.toLukasiewiczList, -1 ≤ s := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => intro s hs; simp only [toLukasiewiczList_leaf, List.mem_singleton] at hs; omega
    | cons c cs =>
      intro s hs
      rw [toLukasiewiczList_node_of_ne_nil l (List.cons_ne_nil _ _), List.mem_cons] at hs
      rcases hs with rfl | hmem
      · omega
      · rcases List.mem_flatten.mp hmem with ⟨xs, hxs, hsx⟩
        rcases List.mem_map.mp hxs with ⟨d, hd, rfl⟩
        exact ih d hd s hsx

/-- The sum of entries in `t.toLukasiewiczList` is `-1`. -/
@[simp]
theorem sum_toLukasiewiczList (t : OrderedTree α) : t.toLukasiewiczList.sum = -1 := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [toLukasiewiczList_node_of_ne_nil l (List.cons_ne_nil _ _), List.sum_cons,
        List.sum_flatten, List.map_map]
      have hmap : ((c :: cs).map (List.sum ∘ toLukasiewiczList)) =
          (c :: cs).map fun _ ↦ (-1 : ℤ) :=
        List.map_congr_left fun d hd ↦ ih d hd
      have hconst : ((c :: cs).map fun _ ↦ (-1 : ℤ)).sum = -((c :: cs).length : ℤ) := by
        clear hmap ih
        induction (c :: cs) with
        | nil => simp
        | cons d ds ihd =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ihd]
          omega
      rw [hmap, hconst]
      simp only [List.length_cons]
      omega

private theorem getLast?_flatten_toLukasiewiczList :
    ∀ (cs : List (OrderedTree α)), cs ≠ [] →
      (∀ d ∈ cs, d.toLukasiewiczList.getLast? = some (-1)) →
      (cs.map toLukasiewiczList).flatten.getLast? = some (-1)
  | [], h, _ => absurd rfl h
  | [d], _, h => by simpa using h d List.mem_cons_self
  | d :: e :: es, _, h => by
    have hne : ((e :: es).map toLukasiewiczList).flatten ≠ [] := by
      intro hemp
      have hlen := congrArg List.length hemp
      simp only [List.length_flatten, List.map_map, length_toLukasiewiczList, List.map_cons,
        List.sum_cons, List.length_nil] at hlen
      have := e.nodeCount_pos
      omega
    rw [List.map_cons, List.flatten_cons, List.getLast?_append_of_ne_nil _ hne]
    exact getLast?_flatten_toLukasiewiczList (e :: es) (List.cons_ne_nil _ _)
      fun x hx ↦ h x (List.mem_cons_of_mem d hx)

/-- The last entry of `t.toLukasiewiczList` is always `-1`. -/
@[simp]
theorem getLast?_toLukasiewiczList (t : OrderedTree α) :
    t.toLukasiewiczList.getLast? = some (-1) := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [toLukasiewiczList_node_of_ne_nil l (List.cons_ne_nil _ _)]
      have hne_all : ((c :: cs).map toLukasiewiczList).flatten ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp only [List.length_flatten, List.map_map, length_toLukasiewiczList, List.map_cons,
          List.sum_cons, List.length_nil] at hlen
        have := c.nodeCount_pos
        omega
      rw [← List.singleton_append, List.getLast?_append_of_ne_nil _ hne_all]
      exact getLast?_flatten_toLukasiewiczList (c :: cs) (List.cons_ne_nil _ _) ih

private theorem forest_prefix_sum_lower_bound (ts : List (OrderedTree α))
    (ih : ∀ d ∈ ts, ∀ k < d.nodeCount, 0 ≤ ((d.toLukasiewiczList).take k).sum) :
    ∀ r < (ts.map toLukasiewiczList).flatten.length,
      1 ≤ (((ts.map toLukasiewiczList).flatten).take r).sum + (ts.length : ℤ) := by
  induction ts with
  | nil => intro r hr; simp at hr
  | cons d ds ihds =>
    intro r hr
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hr ⊢
    by_cases hrd : r < d.toLukasiewiczList.length
    · rw [List.take_append_of_le_length hrd.le, List.length_cons]
      have hd := ih d List.mem_cons_self r (by simpa [length_toLukasiewiczList] using hrd)
      omega
    · have hdr : d.toLukasiewiczList.length ≤ r := le_of_not_gt hrd
      rw [List.take_append, List.take_of_length_le hdr, List.sum_append, sum_toLukasiewiczList,
        List.length_cons]
      have hds := ihds (fun e he ↦ ih e (List.mem_cons_of_mem d he))
        (r - d.toLukasiewiczList.length) (by omega)
      omega

/-- Every strict prefix sum of `t.toLukasiewiczList` (length `k < t.nodeCount`) is nonnegative. -/
theorem toLukasiewiczList_prefix_nonneg (t : OrderedTree α) {k : ℕ} (hk : k < t.nodeCount) :
    0 ≤ (t.toLukasiewiczList.take k).sum := by
  induction t generalizing k with
  | node l cs ih =>
    cases cs with
    | nil =>
      rw [nodeCount_leaf] at hk
      obtain rfl : k = 0 := by omega
      simp
    | cons c cs =>
      cases k with
      | zero => simp
      | succ r =>
        rw [toLukasiewiczList_node_of_ne_nil l (List.cons_ne_nil _ _),
          List.take_succ_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        rw [nodeCount_node] at hk
        have hlen : ((c :: cs).map toLukasiewiczList).flatten.length =
            ((c :: cs).map nodeCount).sum := by
          rw [List.length_flatten, List.map_map]
          exact congrArg List.sum (List.map_congr_left fun d _ ↦ d.length_toLukasiewiczList)
        have hf := forest_prefix_sum_lower_bound (c :: cs)
          (fun d hd m hm ↦ ih d hd hm) r (by omega)
        simp only [List.length_cons] at hf
        omega

private theorem sum_take_list_int {m k : ℕ} (xs : List ℤ) (hlen : m ≤ xs.length) (hk : k ≤ m) :
    (∑ i : Fin m, if (i : ℕ) < k then xs[i.1]'(by omega) else 0) = (xs.take k).sum := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hrm : r < m := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.sum_append, List.sum_singleton, ← ih hrm.le]
    rw [show (∑ i : Fin m, if (i : ℕ) < r + 1 then xs[i.1]'(by omega) else 0) =
        (∑ i : Fin m, if (i : ℕ) < r then xs[i.1]'(by omega) else 0) +
          ∑ i : Fin m, if i = ⟨r, hrm⟩ then xs[i.1]'(by omega) else 0 from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy (i : ℕ) r with h1 | h2 | h3
      · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, Nat.ne_of_lt h1]
      · simp [h2, Fin.ext_iff]
      · simp [show ¬(i : ℕ) < r by omega, show ¬(i : ℕ) < r + 1 by omega, Fin.ext_iff,
          Nat.ne_of_gt h3]]
    simp

/-- The Łukasiewicz path of length `t.nodeCount - 1` associated to an ordered tree `t` by dropping
the trailing `-1` from `t.toLukasiewiczList`. -/
def toLukasiewiczPath (t : OrderedTree α) : LukasiewiczPath (t.nodeCount - 1) where
  steps i := t.toLukasiewiczList[i.1]'(by have := t.length_toLukasiewiczList; omega)
  step_ge i := t.le_of_mem_toLukasiewiczList _ (List.getElem_mem _)
  prefix_nonneg k hk := by
    have hpos : 1 ≤ t.nodeCount := t.one_le_nodeCount
    have hlen : t.nodeCount - 1 ≤ t.toLukasiewiczList.length := by
      rw [t.length_toLukasiewiczList]; omega
    by_cases hk0 : k = t.nodeCount - 1
    · rw [sum_take_list_int _ hlen hk]
      have hdrop : t.toLukasiewiczList.dropLast ++ [-1] = t.toLukasiewiczList := by
        have hne : t.toLukasiewiczList ≠ [] := by
          intro h; have hl := t.length_toLukasiewiczList; rw [h, List.length_nil] at hl; omega
        have hlast : t.toLukasiewiczList.getLast hne = -1 := by
          have := t.getLast?_toLukasiewiczList
          rw [List.getLast?_eq_some_getLast hne] at this
          exact Option.some.inj this
        simpa [hlast] using List.dropLast_append_getLast hne
      have htake : t.toLukasiewiczList.take (t.nodeCount - 1) = t.toLukasiewiczList.dropLast := by
        rw [List.dropLast_eq_take, t.length_toLukasiewiczList]
      have hsum := congrArg List.sum hdrop
      rw [List.sum_append, List.sum_singleton, t.sum_toLukasiewiczList] at hsum
      rw [hk0, htake]
      omega
    · have hk_strict : k < t.nodeCount := by omega
      rw [sum_take_list_int _ hlen hk]
      exact t.toLukasiewiczList_prefix_nonneg hk_strict
  final_zero := by
    have hpos : 1 ≤ t.nodeCount := t.one_le_nodeCount
    have hlen : t.nodeCount - 1 ≤ t.toLukasiewiczList.length := by
      rw [t.length_toLukasiewiczList]; omega
    have hsum := sum_take_list_int t.toLukasiewiczList hlen le_rfl
    have hdrop : t.toLukasiewiczList.dropLast ++ [-1] = t.toLukasiewiczList := by
      have hne : t.toLukasiewiczList ≠ [] := by
        intro h; have hl := t.length_toLukasiewiczList; rw [h, List.length_nil] at hl; omega
      have hlast : t.toLukasiewiczList.getLast hne = -1 := by
        have := t.getLast?_toLukasiewiczList
        rw [List.getLast?_eq_some_getLast hne] at this
        exact Option.some.inj this
      simpa [hlast] using List.dropLast_append_getLast hne
    have htake : t.toLukasiewiczList.take (t.nodeCount - 1) = t.toLukasiewiczList.dropLast := by
      rw [List.dropLast_eq_take, t.length_toLukasiewiczList]
    have hfull : (∑ i : Fin (t.nodeCount - 1),
        t.toLukasiewiczList[i.1]'(by have := t.length_toLukasiewiczList; omega)) =
        (t.toLukasiewiczList.take (t.nodeCount - 1)).sum := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hfull, htake]
    have hlsum := congrArg List.sum hdrop
    rw [List.sum_append, List.sum_singleton, t.sum_toLukasiewiczList] at hlsum
    omega

/-- Entrywise characterization of `t.toLukasiewiczPath.steps`. -/
theorem steps_toLukasiewiczPath (t : OrderedTree α) (i : Fin (t.nodeCount - 1)) :
    t.toLukasiewiczPath.steps i =
      t.toLukasiewiczList[i.1]'(by have := t.length_toLukasiewiczList; omega) := rfl

/-- Recovering `t.toLukasiewiczList` by appending `-1` to `t.toLukasiewiczPath`. -/
theorem toLukasiewiczList_eq_ofFn_steps_append (t : OrderedTree α) :
    t.toLukasiewiczList = List.ofFn t.toLukasiewiczPath.steps ++ [-1] := by
  have hpos : 1 ≤ t.nodeCount := t.one_le_nodeCount
  have hne : t.toLukasiewiczList ≠ [] := by
    intro h; have hlen := t.length_toLukasiewiczList; rw [h, List.length_nil] at hlen; omega
  have hdrop : t.toLukasiewiczList.dropLast ++ [-1] = t.toLukasiewiczList := by
    have hlast : t.toLukasiewiczList.getLast hne = -1 := by
      have := t.getLast?_toLukasiewiczList
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    simpa [hlast] using List.dropLast_append_getLast hne
  have hleft : List.ofFn t.toLukasiewiczPath.steps = t.toLukasiewiczList.dropLast := by
    refine List.ext_getElem (by simp [List.length_dropLast, t.length_toLukasiewiczList])
      fun i hi₁ hi₂ ↦ ?_
    simp [steps_toLukasiewiczPath, List.getElem_dropLast]
  rw [hleft, hdrop]

/-- A single-vertex leaf maps to the empty Łukasiewicz path. -/
@[simp]
theorem toLukasiewiczPath_leaf (l : α) :
    (node l []).toLukasiewiczPath = LukasiewiczPath.empty :=
  @Subsingleton.elim (LukasiewiczPath 0) _ _ _

end TreeToLukasiewicz

end OrderedTree

/-! ### 3. Up-Step Profiles, Stack Inversion, and the Bijection Equivalence -/

namespace LukasiewiczPath

section Profile

variable {ℓ ℓ₁ ℓ₂ : ℕ}

/-- Sorted list of step indices at which a Łukasiewicz path `p` makes a nonnegative step
(`0 ≤ p.steps i`). -/
def upIndices (p : LukasiewiczPath ℓ) : List (Fin ℓ) :=
  (List.finRange ℓ).filter fun i ↦ decide (0 ≤ p.steps i)

/-- Unfolding formula for `LukasiewiczPath.upIndices`. -/
theorem upIndices_def (p : LukasiewiczPath ℓ) :
    p.upIndices = (List.finRange ℓ).filter fun i ↦ decide (0 ≤ p.steps i) := rfl

/-- Membership characterization for `LukasiewiczPath.upIndices`. -/
@[simp]
theorem mem_upIndices_iff (p : LukasiewiczPath ℓ) (i : Fin ℓ) :
    i ∈ p.upIndices ↔ 0 ≤ p.steps i := by
  simp [upIndices_def]

/-- `p.upIndices` is strictly increasing. -/
theorem pairwise_lt_upIndices (p : LukasiewiczPath ℓ) : p.upIndices.Pairwise (· < ·) := by
  rw [upIndices_def]
  exact ((List.pairwise_lt_finRange ℓ)).filter _

/-- `p.upIndices` has no duplicate indices. -/
theorem nodup_upIndices (p : LukasiewiczPath ℓ) : p.upIndices.Nodup :=
  (p.pairwise_lt_upIndices).imp ne_of_lt

/-- The empty Łukasiewicz path has no up-step indices. -/
@[simp]
theorem upIndices_empty : empty.upIndices = [] := rfl

/-- The horizontal path `horizOne` has up-step index list `[0]`. -/
@[simp]
theorem upIndices_horizOne : horizOne.upIndices = [0] := by decide

/-- Pre-order sequence of up-step degrees (`(p.steps i).toNat` for `0 ≤ p.steps i`) of `p`. -/
def profile (p : LukasiewiczPath ℓ) : List ℕ :=
  p.upIndices.map fun i ↦ (p.steps i).toNat

/-- Unfolding formula for `LukasiewiczPath.profile`. -/
theorem profile_def (p : LukasiewiczPath ℓ) :
    p.profile = p.upIndices.map fun i ↦ (p.steps i).toNat := rfl

/-- The empty Łukasiewicz path has empty up-step profile. -/
@[simp]
theorem profile_empty : empty.profile = [] := rfl

/-- The horizontal path `horizOne` has up-step profile `[0]`. -/
@[simp]
theorem profile_horizOne : horizOne.profile = [0] := by decide

/-- Casting the length of a Łukasiewicz path preserves its up-step profile. -/
@[simp]
theorem profile_cast (h : ℓ₁ = ℓ₂) (p : LukasiewiczPath ℓ₁) :
    (p.cast h).profile = p.profile := by subst h; rfl

/-- Concatenating two Łukasiewicz paths appends their up-step profiles. -/
@[simp]
theorem profile_append (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) :
    (p.append q).profile = p.profile ++ q.profile := by
  have hup : (p.append q).upIndices =
      p.upIndices.map (Fin.castAdd ℓ₂) ++ q.upIndices.map (Fin.natAdd ℓ₁) := by
    rw [upIndices_def, upIndices_def, upIndices_def]
    rw [show List.finRange (ℓ₁ + ℓ₂) =
        (List.finRange ℓ₁).map (Fin.castAdd ℓ₂) ++ (List.finRange ℓ₂).map (Fin.natAdd ℓ₁) from by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      by_cases hi : i < ℓ₁
      · rw [List.getElem_append_left (by simpa), List.getElem_map, List.getElem_finRange,
          List.getElem_finRange]
        rfl
      · rw [List.getElem_append_right (by simpa using not_lt.mp hi), List.getElem_map,
          List.getElem_finRange, List.getElem_finRange]
        ext; simp; omega]
    rw [List.filter_append, List.filter_map, List.filter_map]
    congr 1
    · congr 1; ext a; simp [Function.comp_def]
    · congr 1; ext b; simp [Function.comp_def]
  rw [profile_def, hup, List.map_append, List.map_map, List.map_map]
  simp [profile_def, Function.comp_def]

private theorem count_map_eq_length_filter {α β : Type*} [BEq β] (f : α → β) (b : β) :
    ∀ xs : List α, (xs.map f).count b = (xs.filter fun a ↦ f a == b).length
  | [] => by simp
  | a :: xs => by
    have ih := count_map_eq_length_filter f b xs
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    by_cases h : (f a == b) = true
    · simp [h, ih]
    · simp [h, ih]

/-- Number of occurrences of `k` in `p.profile` equals `p.upCount k`. -/
theorem count_profile_eq_upCount (p : LukasiewiczPath ℓ) (k : ℕ) :
    p.profile.count k = p.upCount k := by
  classical
  rw [profile_def, upIndices_def, count_map_eq_length_filter, upCount_def]
  have hlen : (((List.finRange ℓ).filter fun i ↦ decide (0 ≤ p.steps i)).filter
      fun a ↦ ((p.steps a).toNat == k)).length =
      ((List.finRange ℓ).filter fun i ↦
        decide (0 ≤ p.steps i) && ((p.steps i).toNat == k)).length := by
    rw [List.filter_filter]
    congr 1
    exact List.filter_congr fun i _ ↦ Bool.and_comm _ _
  rw [hlen, ← List.toFinset_card_of_nodup ((List.nodup_finRange ℓ).filter _)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Finset.mem_filter, Finset.mem_univ]
  constructor
  · intro ⟨hnn, hk⟩; omega
  · intro hik; exact ⟨by omega, by omega⟩

private theorem count_upIndices (p : LukasiewiczPath ℓ) :
    p.upIndices.length = p.totalHorizCount + p.totalUpCount := by
  classical
  rw [upIndices_def, ← List.toFinset_card_of_nodup ((List.nodup_finRange ℓ).filter _),
    totalHorizCount_def, totalUpCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin ℓ ↦ p.steps i = 0)
      (Finset.univ.filter fun i : Fin ℓ ↦ 1 ≤ p.steps i) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ]
  omega

/-- The length of `p.upIndices` equals the total number of horizontal and strict up steps. -/
theorem length_upIndices (p : LukasiewiczPath ℓ) :
    p.upIndices.length = p.totalHorizCount + p.totalUpCount :=
  p.count_upIndices

/-- The length of `p.profile` equals `p.totalHorizCount + p.totalUpCount`. -/
theorem length_profile (p : LukasiewiczPath ℓ) :
    p.profile.length = p.totalHorizCount + p.totalUpCount := by
  rw [profile_def, List.length_map, p.length_upIndices]

private theorem list_sum_eq_sum_Icc_count :
    ∀ (l : List ℕ) (N : ℕ), (∀ x ∈ l, x ≤ N) →
      l.sum = ∑ k ∈ Finset.Icc 1 N, k * l.count k
  | [], _, _ => by simp
  | a :: l, N, hl => by
    have ih := list_sum_eq_sum_Icc_count l N fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    have haN : a ≤ N := hl a List.mem_cons_self
    rw [List.sum_cons, ih]
    have hsplit : ∑ k ∈ Finset.Icc 1 N, k * (a :: l).count k =
        (∑ k ∈ Finset.Icc 1 N, k * l.count k) +
          ∑ k ∈ Finset.Icc 1 N, (if k = a then k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.count_cons]
      by_cases hk : a == k
      · have hke : k = a := (beq_iff_eq.mp hk).symm
        simp [hke, Nat.mul_add]
      · have hne : k ≠ a := fun h ↦ hk (beq_iff_eq.mpr h.symm)
        simp [hk, hne]
    rw [hsplit, add_comm]
    congr 1
    by_cases ha0 : a = 0
    · subst ha0
      symm
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hk1 := (Finset.mem_Icc.mp hk).1
        simp [show k ≠ 0 by omega]
    · have ha_mem : a ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, haN⟩
      rw [Finset.sum_ite_eq']
      simp [ha_mem]

/-- The sum of entries in `p.profile` equals the total number of down steps `p.totalDownCount`. -/
theorem sum_profile_eq_totalDownCount (p : LukasiewiczPath ℓ) :
    p.profile.sum = p.totalDownCount := by
  rw [← p.sum_upCount_mul_eq_totalDownCount]
  have hle : ∀ x ∈ p.profile, x ≤ ℓ := by
    intro x hx
    rw [profile_def, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hlt := p.steps_lt_length i
    omega
  rw [list_sum_eq_sum_Icc_count p.profile ℓ hle]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [count_profile_eq_upCount]

/-- Sum and length of `p.profile` recover the total path length `ℓ`. -/
theorem sum_profile_add_length_profile (p : LukasiewiczPath ℓ) :
    p.profile.sum + p.profile.length = ℓ := by
  rw [sum_profile_eq_totalDownCount, length_profile]
  have h := p.totalHorizCount_add_totalUpCount_add_totalDownCount
  omega

private theorem filterMap_up_map {β : Type*} (f : β → ℤ) :
    ∀ xs : List β,
      ((xs.map f).filterMap fun s ↦ if 0 ≤ s then some s.toNat else none) =
        (xs.filter fun a ↦ decide (0 ≤ f a)).map fun a ↦ (f a).toNat
  | [] => by simp
  | a :: xs => by
    have ih := filterMap_up_map f xs
    rw [List.map_cons, List.filterMap_cons, List.filter_cons]
    by_cases h : 0 ≤ f a <;> simp [h, ih]

/-- The profile of `t.toLukasiewiczPath` equals `t.internalDegrees.map (· - 1)`. -/
theorem toLukasiewiczPath_internalDegrees {α : Type*} (t : OrderedTree α) :
    t.toLukasiewiczPath.profile = t.internalDegrees.map (· - 1) := by
  have hfilter : ((List.ofFn t.toLukasiewiczPath.steps).filterMap fun s ↦
      if 0 ≤ s then some s.toNat else none) = t.toLukasiewiczPath.profile := by
    rw [List.ofFn_eq_map, filterMap_up_map, profile_def, upIndices_def]
  have htree : ∀ u : OrderedTree α,
      (u.toLukasiewiczList.filterMap fun s ↦ if 0 ≤ s then some s.toNat else none) =
        u.internalDegrees.map (· - 1) := by
    intro u
    induction u with
    | node l cs ih =>
      cases cs with
      | nil => simp
      | cons c cs =>
        rw [OrderedTree.toLukasiewiczList_node_of_ne_nil l (List.cons_ne_nil _ _),
          OrderedTree.internalDegrees_node_of_ne_nil l (List.cons_ne_nil _ _)]
        have hhd : (if (0 : ℤ) ≤ (((c :: cs).length - 1 : ℕ) : ℤ) then
            some ((((c :: cs).length - 1 : ℕ) : ℤ).toNat) else none) =
            some ((c :: cs).length - 1) := by simp
        rw [List.filterMap_cons, hhd]
        dsimp only
        rw [List.map_cons (f := (· - 1)), List.filterMap_flatten, List.map_flatten,
          List.map_map, List.map_map]
        congr 1
        have hcongr : ((c :: cs).map ((List.filterMap fun s : ℤ ↦
            if 0 ≤ s then some s.toNat else none) ∘ OrderedTree.toLukasiewiczList)) =
            (c :: cs).map (List.map (· - 1) ∘ OrderedTree.internalDegrees) :=
          List.map_congr_left fun d hd ↦ ih d hd
        exact congrArg List.flatten hcongr
  rw [← hfilter, ← htree t, t.toLukasiewiczList_eq_ofFn_steps_append, List.filterMap_append]
  simp

end Profile

end LukasiewiczPath

namespace OrderedTree

section StackBijection

/-- Right-to-left stack transition reconstructing an unlabelled plane tree from a Łukasiewicz
step list ending in `-1`. -/
def lukaStepStack (s : ℤ) (stk : List (OrderedTree Unit)) : List (OrderedTree Unit) :=
  if 0 ≤ s then
    let k := s.toNat + 1
    OrderedTree.node () (stk.take k) :: stk.drop k
  else
    OrderedTree.node () [] :: stk

private theorem foldr_lukaStepStack_flatten :
    ∀ (cs : List (OrderedTree Unit)) (stk : List (OrderedTree Unit)),
      (∀ d ∈ cs, ∀ s, d.toLukasiewiczList.foldr lukaStepStack s = d :: s) →
      (cs.map toLukasiewiczList).flatten.foldr lukaStepStack stk = cs ++ stk
  | [], stk, _ => by simp
  | d :: ds, stk, h => by
    simp only [List.map_cons, List.flatten_cons, List.foldr_append, List.cons_append]
    rw [foldr_lukaStepStack_flatten ds stk fun e he ↦ h e (List.mem_cons_of_mem d he)]
    exact h d List.mem_cons_self _

private theorem foldr_lukaStepStack_toLukasiewiczList (t : OrderedTree Unit)
    (stk : List (OrderedTree Unit)) :
    t.toLukasiewiczList.foldr lukaStepStack stk = t :: stk := by
  induction t generalizing stk with
  | node l cs ih =>
    cases cs with
    | nil =>
      rcases l with ⟨⟩
      rfl
    | cons c cs =>
      rcases l with ⟨⟩
      rw [toLukasiewiczList_node_of_ne_nil () (List.cons_ne_nil _ _), List.foldr_cons,
        foldr_lukaStepStack_flatten (c :: cs) stk ih, lukaStepStack]
      simp only [List.length_cons, Nat.add_sub_cancel, Int.natCast_nonneg, ↓reduceIte,
        Int.toNat_natCast]
      rw [show cs.length + 1 = (c :: cs).length from rfl,
        List.take_left' rfl, List.drop_left' rfl]

private theorem foldr_lukaStepStack_spec :
    ∀ (xs : List ℤ), (∀ s ∈ xs, -1 ≤ s) →
      (∀ pref suff, xs = pref ++ suff → suff ≠ [] → suff.sum ≤ -1) →
      ((xs.foldr lukaStepStack []).length : ℤ) = -xs.sum ∧
        ((xs.foldr lukaStepStack []).map toLukasiewiczList).flatten = xs
  | [], _, _ => by simp
  | a :: xs, hge, hsuff => by
    have hge' : ∀ s ∈ xs, -1 ≤ s := fun s hs ↦ hge s (List.mem_cons_of_mem a hs)
    have hsuff' : ∀ pref suff, xs = pref ++ suff → suff ≠ [] → suff.sum ≤ -1 :=
      fun pref suff h hne ↦ hsuff (a :: pref) suff (by rw [h]; rfl) hne
    obtain ⟨ih_len, ih_flat⟩ := foldr_lukaStepStack_spec xs hge' hsuff'
    have hsum_le : a + xs.sum ≤ -1 := by
      simpa using hsuff [] (a :: xs) rfl (List.cons_ne_nil _ _)
    have ha_ge : -1 ≤ a := hge a List.mem_cons_self
    rw [List.foldr_cons]
    by_cases ha : 0 ≤ a
    · set stk := xs.foldr lukaStepStack []
      have hk_le : a.toNat + 1 ≤ stk.length := by omega
      have htake_ne : stk.take (a.toNat + 1) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        omega
      have htake_len : (stk.take (a.toNat + 1)).length = a.toNat + 1 := by
        rw [List.length_take]
        omega
      simp only [lukaStepStack, ha, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, List.length_drop, Nat.cast_add, Nat.cast_one]
        simp only [List.sum_cons]
        omega
      · simp only [List.map_cons, List.flatten_cons, toLukasiewiczList_node_of_ne_nil () htake_ne,
          htake_len, Nat.add_sub_cancel, Int.ofNat_toNat, max_eq_left ha, List.cons_append]
        congr 1
        rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
        exact ih_flat
    · obtain rfl : a = -1 := by omega
      have hnot : ¬ (0 : ℤ) ≤ -1 := by omega
      simp only [lukaStepStack, hnot, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]; omega
      · simp only [List.map_cons, List.flatten_cons, toLukasiewiczList_leaf, List.singleton_append,
          ih_flat]

/-- Unlabelled plane tree associated to a Łukasiewicz path `p` by right-to-left stack
reduction. -/
def ofLukasiewiczPath {ℓ : ℕ} (p : LukasiewiczPath ℓ) : OrderedTree Unit :=
  match ((List.ofFn p.steps ++ [-1]).foldr lukaStepStack []) with
  | [t] => t
  | _ => node () []

private theorem foldr_ofLukasiewiczPath_eq_singleton {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    ∃ t : OrderedTree Unit,
      (List.ofFn p.steps ++ [-1]).foldr lukaStepStack [] = [t] ∧
      t.toLukasiewiczList = List.ofFn p.steps ++ [-1] := by
  set xs := List.ofFn p.steps ++ [-1]
  have hge : ∀ s ∈ xs, -1 ≤ s := by
    intro s hs
    rw [List.mem_append] at hs
    rcases hs with hs1 | hs2
    · rcases List.mem_ofFn.mp hs1 with ⟨i, rfl⟩
      exact p.step_ge i
    · simp only [List.mem_singleton] at hs2; omega
  have hsum : xs.sum = -1 := by
    simp only [xs, List.sum_append, List.sum_singleton, List.sum_ofFn, p.final_zero, zero_add]
  have hxs_len : xs.length = ℓ + 1 := by simp [xs]
  have hsuff : ∀ pref suff, xs = pref ++ suff → suff ≠ [] → suff.sum ≤ -1 := by
    intro pref suff heq hne
    have htot := congrArg List.length heq
    rw [hxs_len, List.length_append] at htot
    have hspos : 0 < suff.length := List.length_pos_of_ne_nil hne
    have hp_le : pref.length ≤ ℓ := by omega
    have hpref_eq : pref = (List.ofFn p.steps).take pref.length := by
      have ht := congrArg (List.take pref.length) heq
      rw [List.take_left' rfl, List.take_append_of_le_length (by simp [hp_le])] at ht
      exact ht.symm
    have hpref_sum : 0 ≤ pref.sum := by
      rw [hpref_eq, ← sum_take_list_int (List.ofFn p.steps) (by simp) hp_le]
      have hnn := p.prefix_nonneg pref.length hp_le
      simpa using hnn
    have htot_sum : (-1 : ℤ) = pref.sum + suff.sum := by
      have hts := congrArg List.sum heq
      rw [hsum, List.sum_append] at hts
      exact hts
    omega
  obtain ⟨hlen, hflat⟩ := foldr_lukaStepStack_spec xs hge hsuff
  rw [hsum] at hlen
  have hstk_len : ((xs.foldr lukaStepStack []).length) = 1 := by omega
  rcases List.length_eq_one_iff.mp hstk_len with ⟨t, ht⟩
  refine ⟨t, ht, ?_⟩
  rw [ht] at hflat
  simpa using hflat

/-- Pre-order transcription of `OrderedTree.ofLukasiewiczPath p` equals `p`'s steps with `-1`. -/
theorem toLukasiewiczList_ofLukasiewiczPath {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    (ofLukasiewiczPath p).toLukasiewiczList = List.ofFn p.steps ++ [-1] := by
  obtain ⟨t, ht, hlist⟩ := foldr_ofLukasiewiczPath_eq_singleton p
  rw [ofLukasiewiczPath, ht]
  exact hlist

/-- Vertex count of `OrderedTree.ofLukasiewiczPath p` equals `ℓ + 1`. -/
@[simp]
theorem nodeCount_ofLukasiewiczPath {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    (ofLukasiewiczPath p).nodeCount = ℓ + 1 := by
  have h := (ofLukasiewiczPath p).length_toLukasiewiczList
  rw [toLukasiewiczList_ofLukasiewiczPath] at h
  simp only [List.length_append, List.length_ofFn, List.length_singleton] at h
  exact h.symm

/-- Round-trip recovery of an unlabelled ordered tree from its Łukasiewicz path. -/
theorem ofLukasiewiczPath_toLukasiewiczPath (t : OrderedTree Unit) :
    ofLukasiewiczPath t.toLukasiewiczPath = t := by
  rw [ofLukasiewiczPath, ← t.toLukasiewiczList_eq_ofFn_steps_append,
    foldr_lukaStepStack_toLukasiewiczList t []]

end StackBijection

end OrderedTree

namespace LukasiewiczPath

section TreeEquiv

/-- Explicit bijection between Łukasiewicz paths of length `ℓ` and unlabelled rooted ordered trees
with `ℓ + 1` vertices. -/
def equivOrderedTree (ℓ : ℕ) :
    LukasiewiczPath ℓ ≃ { t : OrderedTree Unit // t.nodeCount = ℓ + 1 } where
  toFun p := ⟨OrderedTree.ofLukasiewiczPath p, OrderedTree.nodeCount_ofLukasiewiczPath p⟩
  invFun t := t.1.toLukasiewiczPath.cast (by rw [t.2]; omega)
  left_inv p := by
    ext i
    dsimp only
    rw [cast_steps, OrderedTree.steps_toLukasiewiczPath]
    have hlist := OrderedTree.toLukasiewiczList_ofLukasiewiczPath p
    have hl : (OrderedTree.ofLukasiewiczPath p).toLukasiewiczList[i.1]'
        (by rw [hlist, List.length_append, List.length_ofFn]; omega) =
        (List.ofFn p.steps ++ [-1])[i.1]'
        (by rw [List.length_append, List.length_ofFn]; omega) := by
      congr 1
    simp only [Fin.val_cast] at hl ⊢
    rw [hl, List.getElem_append_left (by simp), List.getElem_ofFn]
  right_inv t := Subtype.ext <| by
    dsimp only
    have h := OrderedTree.ofLukasiewiczPath_toLukasiewiczPath t.1
    have hlen : t.1.nodeCount - 1 = ℓ := by rw [t.2]; omega
    suffices ∀ m (hm : m = ℓ) (q : LukasiewiczPath m),
        OrderedTree.ofLukasiewiczPath (q.cast hm) = OrderedTree.ofLukasiewiczPath q by
      rw [this _ hlen t.1.toLukasiewiczPath, h]
    rintro _ rfl q
    simp

/-- Coercion of `equivOrderedTree ℓ p` to `OrderedTree Unit` equals `ofLukasiewiczPath p`. -/
@[simp]
theorem equivOrderedTree_apply_coe {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    (equivOrderedTree ℓ p : OrderedTree Unit) = OrderedTree.ofLukasiewiczPath p := rfl

/-- Inverse application `(equivOrderedTree ℓ).symm t` equals `t.1.toLukasiewiczPath.cast _`. -/
@[simp]
theorem equivOrderedTree_symm_apply {ℓ : ℕ}
    (t : { t : OrderedTree Unit // t.nodeCount = ℓ + 1 }) :
    (equivOrderedTree ℓ).symm t = t.1.toLukasiewiczPath.cast (by rw [t.2]; omega) := rfl

/-- The up-step profile of `p` equals the pre-order shifted out-degrees of its associated tree. -/
theorem profile_eq_internalDegrees {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    p.profile = (equivOrderedTree ℓ p).1.internalDegrees.map (· - 1) := by
  have hp : p = (equivOrderedTree ℓ).symm (equivOrderedTree ℓ p) :=
    ((equivOrderedTree ℓ).left_inv p).symm
  conv_lhs => rw [hp]
  rw [equivOrderedTree_symm_apply, profile_cast, toLukasiewiczPath_internalDegrees]

/-- Mirror involution on Łukasiewicz paths of length `ℓ`, induced by conjugating left--right
tree reflection through `LukasiewiczPath.equivOrderedTree`. -/
def mirror {ℓ : ℕ} (p : LukasiewiczPath ℓ) : LukasiewiczPath ℓ :=
  (equivOrderedTree ℓ).symm ⟨(equivOrderedTree ℓ p).1.mirror, by
    rw [OrderedTree.nodeCount_mirror, (equivOrderedTree ℓ p).2]⟩

/-- Definitional characterization of `LukasiewiczPath.mirror`. -/
theorem mirror_def {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    p.mirror = (equivOrderedTree ℓ).symm ⟨(equivOrderedTree ℓ p).1.mirror, by
      rw [OrderedTree.nodeCount_mirror, (equivOrderedTree ℓ p).2]⟩ := rfl

/-- Transferring `p.mirror` to an ordered tree gives `(equivOrderedTree ℓ p).1.mirror`. -/
theorem equivOrderedTree_mirror {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    (equivOrderedTree ℓ p.mirror).1 = (equivOrderedTree ℓ p).1.mirror := by
  rw [mirror_def]
  exact congrArg Subtype.val ((equivOrderedTree ℓ).apply_symm_apply _)

/-- Transferring `p.mirror` via `OrderedTree.ofLukasiewiczPath` gives
`(OrderedTree.ofLukasiewiczPath p).mirror`. -/
@[simp]
theorem ofLukasiewiczPath_mirror {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    OrderedTree.ofLukasiewiczPath p.mirror = (OrderedTree.ofLukasiewiczPath p).mirror :=
  equivOrderedTree_mirror p

/-- Mirror conjugation is an involution on Łukasiewicz paths. -/
@[simp]
theorem mirror_mirror {ℓ : ℕ} (p : LukasiewiczPath ℓ) : p.mirror.mirror = p := by
  apply (equivOrderedTree ℓ).injective
  ext1
  rw [equivOrderedTree_mirror, equivOrderedTree_mirror, OrderedTree.mirror_mirror]

/-- Mirror conjugation as an equivalence on `LukasiewiczPath ℓ`. -/
def mirrorEquiv (ℓ : ℕ) : LukasiewiczPath ℓ ≃ LukasiewiczPath ℓ where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror

/-- Forward application of `LukasiewiczPath.mirrorEquiv` agrees with `LukasiewiczPath.mirror`. -/
@[simp]
theorem mirrorEquiv_apply {ℓ : ℕ} (p : LukasiewiczPath ℓ) : mirrorEquiv ℓ p = p.mirror := rfl

/-- Inverse application of `LukasiewiczPath.mirrorEquiv` agrees with `LukasiewiczPath.mirror`. -/
@[simp]
theorem mirrorEquiv_symm_apply {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    (mirrorEquiv ℓ).symm p = p.mirror := rfl

/-- Mirror conjugation permutes the up-step profile of a Łukasiewicz path. -/
theorem profile_mirror_perm {ℓ : ℕ} (p : LukasiewiczPath ℓ) :
    p.mirror.profile.Perm p.profile := by
  rw [profile_eq_internalDegrees, profile_eq_internalDegrees, equivOrderedTree_mirror]
  exact ((equivOrderedTree ℓ p).1.internalDegrees_mirror_perm).map (· - 1)

/-- Mirror conjugation preserves every step-size multiplicity `upCount k`. -/
@[simp]
theorem upCount_mirror {ℓ : ℕ} (p : LukasiewiczPath ℓ) (k : ℕ) :
    p.mirror.upCount k = p.upCount k := by
  rw [← count_profile_eq_upCount, ← count_profile_eq_upCount]
  exact (p.profile_mirror_perm).count_eq k

/-- For nonempty Łukasiewicz paths (`ℓ + 1 ≥ 1`), mirror conjugation fixes the initial step
(which equals the root degree minus `1`). -/
@[simp]
theorem steps_zero_mirror {ℓ : ℕ} (p : LukasiewiczPath (ℓ + 1)) :
    p.mirror.steps 0 = p.steps 0 := by
  have htree : ∀ (q : LukasiewiczPath (ℓ + 1)),
      q.steps 0 = (((equivOrderedTree (ℓ + 1) q).1.children.length - 1 : ℕ) : ℤ) := by
    intro q
    have hnc : (equivOrderedTree (ℓ + 1) q).1.nodeCount = ℓ + 2 := (equivOrderedTree (ℓ + 1) q).2
    rcases hq : OrderedTree.ofLukasiewiczPath q with ⟨⟨⟩, cs⟩
    cases cs with
    | nil =>
      have hl : (equivOrderedTree (ℓ + 1) q).1 = OrderedTree.node () [] := hq
      rw [hl, OrderedTree.nodeCount_leaf] at hnc
      omega
    | cons c cs =>
      have hlist := OrderedTree.toLukasiewiczList_ofLukasiewiczPath q
      rw [hq, OrderedTree.toLukasiewiczList_node_of_ne_nil () (List.cons_ne_nil _ _)] at hlist
      have h0 := congrArg (·[0]?) hlist
      have h0' : (((c :: cs).length - 1 : ℕ) : ℤ) = q.steps 0 := by
        simpa [List.getElem?_cons_zero] using h0
      have hlen : (equivOrderedTree (ℓ + 1) q).1.children.length = (c :: cs).length := by
        change (OrderedTree.ofLukasiewiczPath q).children.length = (c :: cs).length
        rw [hq, OrderedTree.children_node]
      rw [hlen]
      exact h0'.symm
  rw [htree p.mirror, htree p, equivOrderedTree_mirror, OrderedTree.children_mirror,
    List.length_reverse, List.length_map]

end TreeEquiv

end LukasiewiczPath

namespace OrderedTree

/-- Canonical finite type structure on unlabelled ordered trees with `n + 1` vertices, via
`LukasiewiczPath.equivOrderedTree`. -/
instance instFintypeNodeCountEq (n : ℕ) :
    Fintype { t : OrderedTree Unit // t.nodeCount = n + 1 } :=
  Fintype.ofEquiv (LukasiewiczPath n) (LukasiewiczPath.equivOrderedTree n)

/-- The number of unlabelled rooted ordered trees with `n + 1` vertices equals `catalan n`. -/
theorem card_orderedTree_unit (n : ℕ) :
    Fintype.card { t : OrderedTree Unit // t.nodeCount = n + 1 } = catalan n := by
  rw [← Fintype.card_congr (LukasiewiczPath.equivOrderedTree n), card_lukasiewiczPath n]

end OrderedTree

/-! ### 4. Non-Vacuity and Separation Witnesses -/

namespace OrderedTree

/-- Concrete asymmetry witness: a `7`-vertex ordered tree `t₀` with distinct left and right
subtrees has `t₀.mirror ≠ t₀`, and its up-step profile transforms from `[1, 0, 1]` to
`[1, 1, 0]`. -/
theorem exists_mirror_ne_self :
    ∃ t : OrderedTree Unit,
      t.mirror ≠ t ∧ t.toLukasiewiczPath.profile = [1, 0, 1] ∧
        t.mirror.toLukasiewiczPath.profile = [1, 1, 0] := by
  let t : OrderedTree Unit :=
    node () [node () [node () []], node () [node () [], node () []]]
  refine ⟨t, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg children h
    simp [t] at hc
  · simp [t, LukasiewiczPath.toLukasiewiczPath_internalDegrees, internalDegrees_node_of_ne_nil]
  · simp [t, LukasiewiczPath.toLukasiewiczPath_internalDegrees, internalDegrees_node_of_ne_nil]

end OrderedTree

namespace LukasiewiczPath

/-- Concrete Catalan check: there are `5` unlabelled rooted ordered trees with `4` vertices. -/
theorem card_orderedTree_unit_three :
    Fintype.card { t : OrderedTree Unit // t.nodeCount = 4 } = 5 := by
  simpa [catalan_three] using OrderedTree.card_orderedTree_unit 3

end LukasiewiczPath

end
