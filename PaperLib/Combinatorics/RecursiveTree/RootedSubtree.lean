module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.RingTheory.PowerSeries.Catalan

import PaperLib.Combinatorics.Analytic.LagrangeInversion

/-!
# Catalan Enumeration of Planar Trees, Rooted Subtrees, and Antichains

This module develops vertex addresses, rooted subtrees, the bijection with nonempty antichains
in the tree poset, Catalan enumeration of unlabeled planar (ordered) trees `OrderedTree Unit`,
and the recursive and closed-form enumeration of total rooted subtrees (`Nat.rootedSubtreeCount`,
the sequence $\mathfrak{A}_n$ of Ruskey and Klazar).

## Main declarations

- `OrderedTree.addresses`, `OrderedTree.addresses_node`, `OrderedTree.nil_mem_addresses`,
  `OrderedTree.card_addresses`, `OrderedTree.mem_addresses_of_prefix`: vertex address sets
  (paths of child indices from the root) on `OrderedTree α`, cardinality equality with
  `OrderedTree.nodeCount`, and prefix closure.
- `OrderedTree.RootedSubtree`, `OrderedTree.RootedSubtree.root`,
  `OrderedTree.RootedSubtree.whole`, `OrderedTree.RootedSubtree.equivNonemptyAntichain`,
  `OrderedTree.RootedSubtree.nodeConsEquiv`, `OrderedTree.RootedSubtree.card_node_cons`:
  bundled rooted subtrees of an ordered tree, explicit bijection with nonempty antichains under
  prefix order, and first-child decomposition.
- `OrderedTree.planeTreesOfNodeCount`, `OrderedTree.mem_planeTreesOfNodeCount`,
  `OrderedTree.card_planeTreesOfNodeCount`: finite sets of unlabeled planar trees of a given
  vertex count `n` and Catalan enumeration `catalan (n - 1)` for `1 ≤ n`.
- `Nat.rootedSubtreeCount`, `Nat.rootedSubtreeCount_zero`, `Nat.rootedSubtreeCount_one`,
  `Nat.rootedSubtreeCount_rec`, `PowerSeries.rootedSubtreeSeries`,
  `PowerSeries.rootedSubtreeSeries_eq`, `Nat.mul_rootedSubtreeCount_eq`,
  `Nat.rootedSubtreeCount_eq_div`: total rooted subtree count $\mathfrak{A}_n$, combinatorial
  recurrence, generating-series functional equation, closed-form evaluation via Lagrange–Bürmann
  inversion, and concrete values for `n = 1..6` (`1, 2, 7, 29, 131, 625`).
-/

@[expose] public section

namespace OrderedTree

/-! ### 1. Vertex Addresses and Prefix Closure -/

section Addresses

variable {α : Type*}

mutual
  /-- Finite set of tree addresses (paths of zero-based child indices from the root) of all
  vertices of an ordered tree `t`: the root has address `[]`, and a vertex at address `u` in the
  `i`-th child has address `i :: u`. -/
  def addresses : OrderedTree α → Finset (List ℕ)
    | .node _ cs => insert [] (addressesFrom 0 cs)

  /-- Auxiliary union of shifted address sets across a list of sibling subtrees starting at child
  index `k`. -/
  def addressesFrom (k : ℕ) : List (OrderedTree α) → Finset (List ℕ)
    | [] => ∅
    | c :: cs => c.addresses.image (k :: ·) ∪ addressesFrom (k + 1) cs
end

private theorem addressesFrom_eq_foldr (k : ℕ) (cs : List (OrderedTree α)) :
    addressesFrom k cs =
      (cs.zipIdx k).foldr (fun p s ↦ p.1.addresses.image (p.2 :: ·) ∪ s) ∅ := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => rw [addressesFrom, List.zipIdx_cons, List.foldr_cons, ih (k + 1)]

/-- Recursive formula for `OrderedTree.addresses` at a node via `List.zipIdx`. -/
@[grind =]
theorem addresses_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).addresses =
      insert [] (cs.zipIdx.foldr (fun p s ↦ p.1.addresses.image (p.2 :: ·) ∪ s) ∅) := by
  rw [addresses, addressesFrom_eq_foldr]

/-- Definitional characterization of `OrderedTree.addresses` in terms of `children`. -/
theorem addresses_def (t : OrderedTree α) :
    t.addresses = insert []
      (t.children.zipIdx.foldr (fun p s ↦ p.1.addresses.image (p.2 :: ·) ∪ s) ∅) := by
  cases t; exact addresses_node _ _

/-- A single-vertex leaf tree has address set `{[]}`. -/
@[simp] theorem addresses_leaf (l : α) : (node l []).addresses = {[]} := by simp [addresses_node]

/-- The root address `[]` belongs to `t.addresses` for every ordered tree `t`. -/
@[simp] theorem nil_mem_addresses (t : OrderedTree α) : [] ∈ t.addresses := by
  cases t; simp [addresses]

/-- Every ordered tree has a nonempty set of vertex addresses. -/
theorem addresses_nonempty (t : OrderedTree α) : t.addresses.Nonempty := ⟨[], t.nil_mem_addresses⟩

private theorem mem_addressesFrom_iff {k : ℕ} {cs : List (OrderedTree α)} {u : List ℕ} :
    u ∈ addressesFrom k cs ↔ ∃ (i : ℕ) (c : OrderedTree α) (v : List ℕ),
      (c, i) ∈ cs.zipIdx k ∧ v ∈ c.addresses ∧ u = i :: v := by
  induction cs generalizing k with
  | nil => simp [addressesFrom]
  | cons c cs ih =>
    simp only [addressesFrom, Finset.mem_union, Finset.mem_image, List.zipIdx_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (⟨v, hv, rfl⟩ | hcs)
      · exact ⟨k, c, v, Or.inl rfl, hv, rfl⟩
      · obtain ⟨i, d, v, hd, hv, rfl⟩ := (ih (k := k + 1)).mp hcs
        exact ⟨i, d, v, Or.inr hd, hv, rfl⟩
    · rintro ⟨i, d, v, hd | hd, hv, rfl⟩
      · cases hd; exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ((ih (k := k + 1)).mpr ⟨i, d, v, hd, hv, rfl⟩)

/-- Membership characterization for `OrderedTree.addresses` at a node. -/
theorem mem_addresses_node_iff {l : α} {cs : List (OrderedTree α)} {u : List ℕ} :
    u ∈ (node l cs).addresses ↔ u = [] ∨ ∃ (i : ℕ) (c : OrderedTree α) (v : List ℕ),
      cs[i]? = some c ∧ v ∈ c.addresses ∧ u = i :: v := by
  rw [addresses, Finset.mem_insert, mem_addressesFrom_iff]
  simp only [List.mk_mem_zipIdx_iff_getElem?]

/-- Nonempty address membership in `(node l cs).addresses`. -/
@[simp]
theorem cons_mem_addresses_node_iff {l : α} {cs : List (OrderedTree α)} {i : ℕ} {v : List ℕ} :
    (i :: v) ∈ (node l cs).addresses ↔ ∃ c, cs[i]? = some c ∧ v ∈ c.addresses := by
  rw [mem_addresses_node_iff]
  refine ⟨?_, fun ⟨c, hc, hv⟩ ↦ Or.inr ⟨i, c, v, hc, hv, rfl⟩⟩
  rintro (h | ⟨_, c, _, hc, hw, heq⟩)
  · cases h
  · cases heq; exact ⟨c, hc, hw⟩

/-- Nonempty address membership in `t.addresses`. -/
theorem cons_mem_addresses_iff {t : OrderedTree α} {i : ℕ} {v : List ℕ} :
    (i :: v) ∈ t.addresses ↔ ∃ c, t.children[i]? = some c ∧ v ∈ c.addresses := by
  cases t; exact cons_mem_addresses_node_iff

private theorem head_ge_of_mem_addressesFrom {k : ℕ} {cs : List (OrderedTree α)} {u : List ℕ}
    (hu : u ∈ addressesFrom k cs) : ∃ i v, k ≤ i ∧ u = i :: v := by
  induction cs generalizing k with
  | nil => simp [addressesFrom] at hu
  | cons c cs ih =>
    rcases Finset.mem_union.mp hu with hc | hcs
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc; exact ⟨k, v, le_rfl, rfl⟩
    · obtain ⟨i, v, hi, rfl⟩ := ih hcs; exact ⟨i, v, Nat.le_trans (Nat.le_succ k) hi, rfl⟩

private theorem card_addressesFrom (k : ℕ) (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, c.addresses.card = c.nodeCount) :
    (addressesFrom k cs).card = (cs.map nodeCount).sum := by
  induction cs generalizing k with
  | nil => simp [addressesFrom]
  | cons c cs ihcs =>
    have hdisj : Disjoint (c.addresses.image (k :: ·)) (addressesFrom (k + 1) cs) := by
      rw [Finset.disjoint_left]; intro u hu₁ hu₂
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨i, _, _, heq⟩ := head_ge_of_mem_addressesFrom hu₂; cases heq; omega
    rw [addressesFrom, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      ih c List.mem_cons_self, ihcs (k + 1) (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)),
      List.map_cons, List.sum_cons]

/-- The number of vertex addresses of an ordered tree `t` equals `t.nodeCount`. -/
@[simp, grind =] theorem card_addresses (t : OrderedTree α) : t.addresses.card = t.nodeCount := by
  induction t with
  | node l cs ih =>
    have hnil : [] ∉ addressesFrom 0 cs := fun h ↦ by
      obtain ⟨_, _, _, heq⟩ := head_ge_of_mem_addressesFrom h; cases heq
    rw [addresses, Finset.card_insert_of_notMem hnil, card_addressesFrom 0 cs ih, nodeCount_node,
      Nat.add_comm]

/-- The vertex address set `t.addresses` is closed under taking list prefixes (ancestors). -/
theorem mem_addresses_of_prefix {t : OrderedTree α} {u v : List ℕ}
    (huv : u <+: v) (hv : v ∈ t.addresses) : u ∈ t.addresses := by
  induction t generalizing u v with
  | node l cs ih =>
    cases u with
    | nil => exact nil_mem_addresses (node l cs)
    | cons i u' =>
      obtain ⟨r, hr⟩ := huv; rw [List.cons_append] at hr; subst hr
      rw [cons_mem_addresses_node_iff] at hv ⊢
      obtain ⟨c, hc, hvc⟩ := hv; exact ⟨c, hc, ih c (List.mem_of_getElem? hc) ⟨r, rfl⟩ hvc⟩

end Addresses

/-! ### 2. Rooted Subtrees and Nonempty Antichains -/

/-- A rooted subtree of an ordered tree `t`, represented as a prefix-closed finite set of vertex
addresses of `t` containing the root address `[]`. -/
@[ext]
structure RootedSubtree {α : Type*} (t : OrderedTree α) where
  /-- The finite set of vertex addresses belonging to the rooted subtree. -/
  carrier : Finset (List ℕ)
  /-- Every address in the subtree belongs to `t.addresses`. -/
  subset_addresses : carrier ⊆ t.addresses
  /-- The root address `[]` belongs to every rooted subtree. -/
  root_mem : [] ∈ carrier
  /-- Every ancestor (list prefix) of an address in the subtree also belongs to the subtree. -/
  prefix_closed : ∀ {u v}, u <+: v → v ∈ carrier → u ∈ carrier

namespace RootedSubtree

section Basic

variable {α : Type*}

/-- Decidable equality on `t.RootedSubtree` induced by `carrier`. -/
instance instDecidableEq (t : OrderedTree α) : DecidableEq t.RootedSubtree :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.carrier = s₂.carrier)
    ⟨fun h ↦ RootedSubtree.ext h, congrArg RootedSubtree.carrier⟩

/-- Fintype instance on `t.RootedSubtree` via prefix-closed subsets of `t.addresses`. -/
instance instFintype (t : OrderedTree α) : Fintype t.RootedSubtree :=
  let S : Finset (Finset (List ℕ)) :=
    t.addresses.powerset.filter fun A ↦ [] ∈ A ∧ ∀ v ∈ A, ∀ u ∈ v.inits, u ∈ A
  Fintype.ofEquiv S
    { toFun := fun A ↦ have h := Finset.mem_filter.mp A.2
        ⟨A.1, Finset.mem_powerset.mp h.1, h.2.1,
          fun {u v} huv hv ↦ h.2.2 v hv u ((List.mem_inits u v).mpr huv)⟩
      invFun := fun s ↦ ⟨s.carrier, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr s.subset_addresses, s.root_mem,
          fun v hv u huv ↦ s.prefix_closed ((List.mem_inits u v).mp huv) hv⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ by ext; rfl }

/-- The minimal rooted subtree of `t`, consisting solely of the root address `[]`. -/
def root (t : OrderedTree α) : t.RootedSubtree where
  carrier := {[]}
  subset_addresses := Finset.singleton_subset_iff.mpr t.nil_mem_addresses
  root_mem := Finset.mem_singleton_self []
  prefix_closed huv hv := by
    rw [Finset.mem_singleton] at hv ⊢; subst hv; exact List.eq_nil_of_prefix_nil huv

@[simp] theorem carrier_root (t : OrderedTree α) : (root t).carrier = {[]} := rfl

/-- Canonical inhabited instance for `t.RootedSubtree` given by the root-only subtree `{[]}`. -/
instance instInhabited (t : OrderedTree α) : Inhabited t.RootedSubtree := ⟨root t⟩

/-- The maximal rooted subtree of `t`, consisting of all vertex addresses `t.addresses`. -/
def whole (t : OrderedTree α) : t.RootedSubtree where
  carrier := t.addresses
  subset_addresses := Finset.Subset.rfl
  root_mem := t.nil_mem_addresses
  prefix_closed huv hv := mem_addresses_of_prefix huv hv

@[simp] theorem carrier_whole (t : OrderedTree α) : (whole t).carrier = t.addresses := rfl

/-- The set of prefix-maximal addresses of a rooted subtree `s`, forming a nonempty antichain in
the tree poset `(t.addresses, <+:)`. -/
def toAntichain {t : OrderedTree α} (s : t.RootedSubtree) : Finset t.addresses :=
  t.addresses.attach.filter fun a ↦ a.1 ∈ s.carrier ∧ ∀ b ∈ s.carrier, a.1 <+: b → a.1 = b

/-- Membership characterization of `OrderedTree.RootedSubtree.toAntichain`. -/
@[simp]
theorem mem_toAntichain_iff {t : OrderedTree α} {s : t.RootedSubtree} {a : t.addresses} :
    a ∈ s.toAntichain ↔ a.1 ∈ s.carrier ∧ ∀ b ∈ s.carrier, a.1 <+: b → a.1 = b := by
  simp [toAntichain]

/-- Every rooted subtree has at least one prefix-maximal address. -/
theorem toAntichain_nonempty {t : OrderedTree α} (s : t.RootedSubtree) :
    s.toAntichain.Nonempty := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s.carrier List.length ⟨[], s.root_mem⟩
  exact ⟨⟨m, s.subset_addresses hm⟩, mem_toAntichain_iff.mpr ⟨hm,
    fun b hb hmb ↦ hmb.eq_of_length (hmb.length_le.antisymm (hmax b hb))⟩⟩

/-- The prefix-maximal addresses of a rooted subtree form an antichain under `<+:`. -/
theorem toAntichain_isAntichain {t : OrderedTree α} (s : t.RootedSubtree) :
    IsAntichain (fun a b : t.addresses ↦ a.1 <+: b.1) (s.toAntichain : Set t.addresses) :=
  fun _ ha _ hb hne hab ↦ hne (Subtype.ext ((mem_toAntichain_iff.mp (Finset.mem_coe.mp ha)).2
    _ (mem_toAntichain_iff.mp (Finset.mem_coe.mp hb)).1 hab))

/-- The rooted subtree generated downwards by a nonempty finite set `A` of tree addresses,
consisting of all prefixes of elements of `A`. -/
def ofAntichain {t : OrderedTree α} (A : Finset t.addresses) (hA : A.Nonempty) :
    t.RootedSubtree where
  carrier := A.biUnion fun a ↦ a.1.inits.toFinset
  subset_addresses u hu := by
    obtain ⟨a, _, hua⟩ := Finset.mem_biUnion.mp hu; rw [List.mem_toFinset, List.mem_inits] at hua
    exact mem_addresses_of_prefix hua a.2
  root_mem := by obtain ⟨a, ha⟩ := hA; exact Finset.mem_biUnion.mpr ⟨a, ha, by simp⟩
  prefix_closed {u v} huv hv := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_inits] at hv ⊢
    obtain ⟨a, ha, hva⟩ := hv; exact ⟨a, ha, huv.trans hva⟩

/-- Membership characterization of `OrderedTree.RootedSubtree.ofAntichain`. -/
@[simp]
theorem mem_ofAntichain_iff {t : OrderedTree α} {A : Finset t.addresses} (hA : A.Nonempty)
    {u : List ℕ} : u ∈ (ofAntichain A hA).carrier ↔ ∃ a ∈ A, u <+: a.1 := by simp [ofAntichain]

/-- Explicit bijection between rooted subtrees of `t` and nonempty antichains of `t.addresses`
ordered by list prefix `<+:`. -/
def equivNonemptyAntichain (t : OrderedTree α) :
    t.RootedSubtree ≃
      { A : Finset t.addresses //
        A.Nonempty ∧ IsAntichain (fun a b : t.addresses ↦ a.1 <+: b.1) (A : Set t.addresses) } where
  toFun s := ⟨s.toAntichain, s.toAntichain_nonempty, s.toAntichain_isAntichain⟩
  invFun A := ofAntichain A.1 A.2.1
  left_inv s := by
    ext u; rw [mem_ofAntichain_iff]
    refine ⟨fun ⟨a, ha, hua⟩ ↦ s.prefix_closed hua (mem_toAntichain_iff.mp ha).1, fun hu ↦ ?_⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (s.carrier.filter (u <+: ·)) List.length
      ⟨u, Finset.mem_filter.mpr ⟨hu, List.prefix_rfl⟩⟩
    rw [Finset.mem_filter] at hm
    exact ⟨⟨m, s.subset_addresses hm.1⟩, mem_toAntichain_iff.mpr ⟨hm.1, fun b hb hmb ↦
      hmb.eq_of_length (hmb.length_le.antisymm
        (hmax b (Finset.mem_filter.mpr ⟨hb, hm.2.trans hmb⟩)))⟩, hm.2⟩
  right_inv A := by
    ext a; rw [mem_toAntichain_iff, mem_ofAntichain_iff]; constructor
    · rintro ⟨⟨b, hb, hab⟩, hmax⟩
      simpa [Subtype.ext (hmax b.1 ((mem_ofAntichain_iff A.2.1).mpr ⟨b, hb, List.prefix_rfl⟩) hab)]
        using hb
    · intro ha; refine ⟨⟨a, ha, List.prefix_rfl⟩, fun b hb hab ↦ ?_⟩
      obtain ⟨c, hc, hbc⟩ := (mem_ofAntichain_iff A.2.1).mp hb
      obtain rfl := A.2.2.eq ha hc (hab.trans hbc)
      exact hab.eq_of_length (hab.length_le.antisymm hbc.length_le)

@[simp]
theorem equivNonemptyAntichain_apply_val {t : OrderedTree α} (s : t.RootedSubtree) :
    (equivNonemptyAntichain t s).1 = s.toAntichain := rfl

@[simp]
theorem equivNonemptyAntichain_symm_apply {t : OrderedTree α}
    (A : { A : Finset t.addresses //
      A.Nonempty ∧ IsAntichain (fun a b : t.addresses ↦ a.1 <+: b.1) (A : Set t.addresses) }) :
    (equivNonemptyAntichain t).symm A = ofAntichain A.1 A.2.1 := rfl

end Basic

/-! ### 3. First-Child Decomposition of Rooted Subtrees -/

section FirstChild

variable {α : Type*}

/-- Shifts the leading child index of a nonempty address by `1`, fixing `[]`. -/
def shiftTail : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private theorem shiftTail_injective : Function.Injective shiftTail := fun u v h ↦ by
  cases u <;> cases v <;>
    simp only [shiftTail, reduceCtorEq, List.cons.injEq, Nat.add_right_cancel_iff] at h ⊢; exact h

private theorem shiftTail_prefix_iff {u v : List ℕ} : shiftTail u <+: shiftTail v ↔ u <+: v := by
  cases u <;> cases v <;> simp [shiftTail]

private theorem prefix_shiftTail_iff {w v : List ℕ} :
    w <+: shiftTail v ↔ ∃ u, u <+: v ∧ w = shiftTail u := by
  refine ⟨fun hw ↦ ?_, fun ⟨u, huv, hwu⟩ ↦ hwu ▸ shiftTail_prefix_iff.mpr huv⟩
  cases w with
  | nil => exact ⟨[], List.nil_prefix, rfl⟩
  | cons _ w =>
    cases v with
    | nil => simp [shiftTail] at hw
    | cons j v =>
      rcases List.cons_prefix_cons.mp (by simpa [shiftTail] using hw) with ⟨rfl, hwv⟩
      exact ⟨j :: w, List.cons_prefix_cons.mpr ⟨rfl, hwv⟩, rfl⟩

private theorem zero_cons_ne_shiftTail (u v : List ℕ) : (0 :: u) ≠ shiftTail v := by
  cases v <;> simp [shiftTail]

private theorem shiftTail_mem_node_cons_iff {r : α} {c : OrderedTree α} {cs : List (OrderedTree α)}
    {u : List ℕ} : shiftTail u ∈ (node r (c :: cs)).addresses ↔ u ∈ (node r cs).addresses := by
  cases u <;> simp [shiftTail]

/-- Restriction of a rooted subtree of `node r (c :: cs)` to `node r cs`. -/
def tailSubtree {r : α} {c : OrderedTree α} {cs : List (OrderedTree α)}
    (s : (node r (c :: cs)).RootedSubtree) : (node r cs).RootedSubtree where
  carrier := (node r cs).addresses.filter fun u ↦ shiftTail u ∈ s.carrier
  subset_addresses := Finset.filter_subset _ _
  root_mem := Finset.mem_filter.mpr ⟨nil_mem_addresses _, by simpa [shiftTail] using s.root_mem⟩
  prefix_closed huv hv := by rw [Finset.mem_filter] at hv ⊢; exact
    ⟨mem_addresses_of_prefix huv hv.1, s.prefix_closed (shiftTail_prefix_iff.mpr huv) hv.2⟩

/-- Restriction of a rooted subtree of `node r (c :: cs)` containing `[0]` to `c`. -/
def headSubtree {r : α} {c : OrderedTree α} {cs : List (OrderedTree α)}
    (s : (node r (c :: cs)).RootedSubtree) (h0 : [0] ∈ s.carrier) : c.RootedSubtree where
  carrier := c.addresses.filter fun u ↦ (0 :: u) ∈ s.carrier
  subset_addresses := Finset.filter_subset _ _
  root_mem := Finset.mem_filter.mpr ⟨nil_mem_addresses _, h0⟩
  prefix_closed huv hv := by rw [Finset.mem_filter] at hv ⊢; exact
    ⟨mem_addresses_of_prefix huv hv.1, s.prefix_closed (List.cons_prefix_cons.mpr ⟨rfl, huv⟩) hv.2⟩

/-- Gluing a rooted subtree of `node r cs` and a rooted subtree of `c` into a rooted subtree of
`node r (c :: cs)` containing `[0]`. -/
def graftPair {r : α} {c : OrderedTree α} {cs : List (OrderedTree α)}
    (st : (node r cs).RootedSubtree) (sc : c.RootedSubtree) :
    (node r (c :: cs)).RootedSubtree where
  carrier := st.carrier.image shiftTail ∪ sc.carrier.image (0 :: ·)
  subset_addresses w hw := by
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨_, hu, rfl⟩ := Finset.mem_image.mp h
      exact shiftTail_mem_node_cons_iff.mpr (st.subset_addresses hu)
    · obtain ⟨_, hu, rfl⟩ := Finset.mem_image.mp h; simpa using sc.subset_addresses hu
  root_mem := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨[], st.root_mem, rfl⟩)
  prefix_closed {w₁ w₂} h₁₂ hw₂ := by
    rcases Finset.mem_union.mp hw₂ with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u₁, hu₁, rfl⟩ := prefix_shiftTail_iff.mp h₁₂
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u₁, st.prefix_closed hu₁ hu, rfl⟩)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      cases w₁ with
      | nil => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨[], st.root_mem, rfl⟩)
      | cons _ w₁' =>
        rcases List.cons_prefix_cons.mp h₁₂ with ⟨rfl, hw⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w₁', sc.prefix_closed hw hu, rfl⟩)

/-- Embedding a rooted subtree of `node r cs` into `node r (c :: cs)` avoiding `[0]`. -/
def graftTail {r : α} {c : OrderedTree α} {cs : List (OrderedTree α)}
    (st : (node r cs).RootedSubtree) : (node r (c :: cs)).RootedSubtree where
  carrier := st.carrier.image shiftTail
  subset_addresses w hw := by
    obtain ⟨_, hu, rfl⟩ := Finset.mem_image.mp hw
    exact shiftTail_mem_node_cons_iff.mpr (st.subset_addresses hu)
  root_mem := Finset.mem_image.mpr ⟨[], st.root_mem, rfl⟩
  prefix_closed {w₁ w₂} h₁₂ hw₂ := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw₂
    obtain ⟨u₁, hu₁, rfl⟩ := prefix_shiftTail_iff.mp h₁₂
    exact Finset.mem_image.mpr ⟨u₁, st.prefix_closed hu₁ hu, rfl⟩

/-- Explicit first-child decomposition equivalence for rooted subtrees of `node r (c :: cs)`:
a rooted subtree either contains `[0]` (inducing rooted subtrees of `node r cs` and `c`) or omits
`[0]` (inducing a rooted subtree of `node r cs` alone). -/
def nodeConsEquiv (r : α) (c : OrderedTree α) (cs : List (OrderedTree α)) :
    (node r (c :: cs)).RootedSubtree ≃
      ((node r cs).RootedSubtree × c.RootedSubtree) ⊕ (node r cs).RootedSubtree where
  toFun s := if h0 : [0] ∈ s.carrier then Sum.inl (tailSubtree s, headSubtree s h0)
    else Sum.inr (tailSubtree s)
  invFun
    | Sum.inl (st, sc) => graftPair st sc
    | Sum.inr st => graftTail st
  left_inv s := by
    by_cases h0 : [0] ∈ s.carrier <;> simp only [h0, ↓reduceDIte] <;> ext w
    · simp only [graftPair, Finset.mem_union, Finset.mem_image, tailSubtree, headSubtree,
        Finset.mem_filter]
      refine ⟨by rintro (⟨_, ⟨_, hu⟩, rfl⟩ | ⟨_, ⟨_, hu⟩, rfl⟩) <;> exact hu, fun hw ↦ ?_⟩
      rcases w with _ | ⟨_ | i, w'⟩
      · exact Or.inl ⟨[], ⟨nil_mem_addresses _, by simpa [shiftTail] using hw⟩, rfl⟩
      · exact Or.inr ⟨w', ⟨by simpa using s.subset_addresses hw, hw⟩, rfl⟩
      · exact Or.inl ⟨i :: w', ⟨shiftTail_mem_node_cons_iff.mp (s.subset_addresses hw), hw⟩, rfl⟩
    · simp only [graftTail, Finset.mem_image, tailSubtree, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hu⟩, h⟩ ↦ h ▸ hu, fun hw ↦ ?_⟩
      rcases w with _ | ⟨_ | i, w'⟩
      · exact ⟨[], ⟨nil_mem_addresses _, by simpa [shiftTail] using hw⟩, rfl⟩
      · exact absurd (s.prefix_closed (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩) hw) h0
      · exact ⟨i :: w', ⟨shiftTail_mem_node_cons_iff.mp (s.subset_addresses hw), hw⟩, rfl⟩
  right_inv x := by
    rcases x with ⟨st, sc⟩ | st
    · have h0 : [0] ∈ (graftPair st sc).carrier :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨[], sc.root_mem, rfl⟩)
      dsimp only; simp only [h0, ↓reduceDIte]; congr 1; ext1
      · ext u
        simp only [tailSubtree, Finset.mem_filter, graftPair, Finset.mem_union, Finset.mem_image]
        refine ⟨?_, fun hu ↦ ⟨st.subset_addresses hu, Or.inl ⟨u, hu, rfl⟩⟩⟩
        rintro ⟨_, ⟨v, hv, heq⟩ | ⟨v, _, heq⟩⟩
        · exact (shiftTail_injective heq) ▸ hv
        · exact absurd heq (zero_cons_ne_shiftTail v u)
      · ext u
        simp only [headSubtree, Finset.mem_filter, graftPair, Finset.mem_union, Finset.mem_image]
        refine ⟨?_, fun hu ↦ ⟨sc.subset_addresses hu, Or.inr ⟨u, hu, rfl⟩⟩⟩
        rintro ⟨_, ⟨v, _, heq⟩ | ⟨v, hv, heq⟩⟩
        · exact absurd heq.symm (zero_cons_ne_shiftTail u v)
        · cases heq; exact hv
    · have h0 : [0] ∉ (graftTail (r := r) (c := c) (cs := cs) st).carrier := by
        simp only [graftTail, Finset.mem_image, not_exists, not_and]
        exact fun u _ heq ↦ zero_cons_ne_shiftTail [] u heq.symm
      dsimp only; simp only [h0, ↓reduceDIte]; congr 1; ext u
      simp only [tailSubtree, Finset.mem_filter, graftTail, Finset.mem_image]
      exact ⟨fun ⟨_, v, hv, heq⟩ ↦ (shiftTail_injective heq) ▸ hv,
        fun hu ↦ ⟨st.subset_addresses hu, u, hu, rfl⟩⟩

/-- First-child cardinality recurrence for the number of rooted subtrees of `node r (c :: cs)`. -/
theorem card_node_cons (r : α) (c : OrderedTree α) (cs : List (OrderedTree α)) :
    Fintype.card (node r (c :: cs)).RootedSubtree =
      Fintype.card (node r cs).RootedSubtree * Fintype.card c.RootedSubtree +
        Fintype.card (node r cs).RootedSubtree := by
  rw [Fintype.card_congr (nodeConsEquiv r c cs), Fintype.card_sum, Fintype.card_prod]

/-- A single-vertex leaf has exactly `1` rooted subtree. -/
theorem card_leaf (l : α) : Fintype.card (node l []).RootedSubtree = 1 := by
  rw [Fintype.card_eq_one_iff]; refine ⟨root (node l []), fun s ↦ ?_⟩
  ext u; rw [carrier_root, Finset.mem_singleton]
  exact ⟨fun hu ↦ by simpa [addresses_leaf] using s.subset_addresses hu, fun h ↦ h ▸ s.root_mem⟩

/-- Non-vacuity witness: the 3-vertex branching tree `node () [node () [], node () []]` admits `4`
distinct rooted subtrees, with `root` and `whole` mapping to `{[]}` and `{[0], [1]}` under
`equivNonemptyAntichain`. -/
theorem exists_rootedSubtree_nontrivial :
    let t : OrderedTree Unit := node () [node () [], node () []]
    Fintype.card t.RootedSubtree = 4 ∧ root t ≠ whole t ∧
      (equivNonemptyAntichain t (root t)).1.card = 1 ∧
      (equivNonemptyAntichain t (whole t)).1.card = 2 := by
  intro t
  have haddr : ∀ u : List ℕ, u ∈ t.addresses ↔ u = [] ∨ u = [0] ∨ u = [1] := fun u ↦ by
    rcases u with _ | ⟨_ | _ | i, _ | ⟨j, w⟩⟩ <;> simp [t]
  have h0 : [0] ∈ t.addresses := (haddr [0]).mpr (Or.inr (Or.inl rfl))
  have h1' : [1] ∈ t.addresses := (haddr [1]).mpr (Or.inr (Or.inr rfl))
  refine ⟨by simp [t, card_node_cons, card_leaf], fun h ↦ ?_, ?_, ?_⟩
  · have hmem : [0] ∈ (root t).carrier := (congrArg (fun s ↦ [0] ∈ s.carrier) h) ▸ (by simp [t])
    simp at hmem
  · have hset : (equivNonemptyAntichain t (root t)).1 = {⟨[], t.nil_mem_addresses⟩} := by
      ext ⟨a, _⟩; simp only [equivNonemptyAntichain_apply_val, mem_toAntichain_iff, carrier_root,
        Finset.mem_singleton, Subtype.mk.injEq]
      exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, fun b hb _ ↦ hb.symm⟩⟩
    rw [hset, Finset.card_singleton]
  · have hset : (equivNonemptyAntichain t (whole t)).1 = {⟨[0], h0⟩, ⟨[1], h1'⟩} := by
      ext ⟨a, ha⟩; simp only [equivNonemptyAntichain_apply_val, mem_toAntichain_iff, carrier_whole,
        Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
      rcases (haddr a).mp ha with rfl | rfl | rfl
      · refine ⟨fun h ↦ absurd (h.2 [0] h0 List.nil_prefix) (by decide), ?_⟩
        rintro (h | h) <;> cases h
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨h0, fun b hb ↦ by
          rcases (haddr b).mp hb with rfl | rfl | rfl <;> simp⟩⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨h1', fun b hb ↦ by
          rcases (haddr b).mp hb with rfl | rfl | rfl <;> simp⟩⟩
    rw [hset, Finset.card_pair (by simp)]

end FirstChild

end RootedSubtree

/-! ### 4. Planar Tree Catalan Enumeration -/

section PlaneTrees

/-- Attaches `c` as the leftmost child of `t'`. -/
def graftFirstChild (t' c : OrderedTree Unit) : OrderedTree Unit := node () (c :: t'.children)

/-- Injectivity of `graftFirstChild` on pairs `(t', c)`. -/
theorem graftFirstChild_injective :
    Function.Injective (fun p : OrderedTree Unit × OrderedTree Unit ↦ graftFirstChild p.1 p.2) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [graftFirstChild, node.injEq, List.cons.injEq, true_and] at h
    exact Prod.ext (OrderedTree.ext rfl h.2) h.1

private theorem nodeCount_graftFirstChild (t' c : OrderedTree Unit) :
    (graftFirstChild t' c).nodeCount = t'.nodeCount + c.nodeCount := by
  cases t'; simp only [graftFirstChild, nodeCount_node, List.map_cons, List.sum_cons, children_node]
  omega

/-- Finite set of all unlabeled planar (rooted ordered) trees `OrderedTree Unit` having exact
vertex count `n`. -/
def planeTreesOfNodeCount : ℕ → Finset (OrderedTree Unit)
  | 0 => ∅
  | 1 => {node () []}
  | n + 2 =>
    (Finset.Icc 1 (n + 1)).attach.biUnion fun ⟨j, hj⟩ ↦
      have hsub : n + 2 - j < n + 2 := by rw [Finset.mem_Icc] at hj; omega
      have hjlt : j < n + 2 := by rw [Finset.mem_Icc] at hj; omega
      (planeTreesOfNodeCount (n + 2 - j) ×ˢ planeTreesOfNodeCount j).map
        ⟨fun p ↦ graftFirstChild p.1 p.2, graftFirstChild_injective⟩

/-- At `n = 0`, there are no planar trees with `0` vertices. -/
@[simp] theorem planeTreesOfNodeCount_zero : planeTreesOfNodeCount 0 = ∅ := by
  rw [planeTreesOfNodeCount]

/-- At `n = 1`, the unique planar tree with `1` vertex is `node () []`. -/
@[simp] theorem planeTreesOfNodeCount_one : planeTreesOfNodeCount 1 = {node () []} := by
  rw [planeTreesOfNodeCount]

private theorem planeTreesOfNodeCount_add_two (n : ℕ) :
    planeTreesOfNodeCount (n + 2) = (Finset.Icc 1 (n + 1)).biUnion fun j ↦
      (planeTreesOfNodeCount (n + 2 - j) ×ˢ planeTreesOfNodeCount j).map
        ⟨fun p ↦ graftFirstChild p.1 p.2, graftFirstChild_injective⟩ := by
  rw [planeTreesOfNodeCount]; ext t; simp

/-- Membership characterization of `OrderedTree.planeTreesOfNodeCount`:
`t ∈ planeTreesOfNodeCount n` if and only if `t.nodeCount = n`. -/
@[simp]
theorem mem_planeTreesOfNodeCount {t : OrderedTree Unit} {n : ℕ} :
    t ∈ planeTreesOfNodeCount n ↔ t.nodeCount = n := by
  induction n using Nat.case_strong_induction_on generalizing t with
  | zero =>
    have hpos := t.one_le_nodeCount
    simp only [planeTreesOfNodeCount_zero, Finset.notMem_empty, false_iff]; omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.zero_add, planeTreesOfNodeCount_one, Finset.mem_singleton]
      exact ⟨fun h ↦ h ▸ rfl, fun ht ↦ by cases t with | node l cs =>
        cases l; have hcs := (nodeCount_eq_one_iff (node () cs)).mp ht; subst hcs; rfl⟩
    | succ m =>
      rw [planeTreesOfNodeCount_add_two]
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_product,
        Function.Embedding.coeFn_mk, Prod.exists]
      refine ⟨by rintro ⟨j, ⟨_, _⟩, t', c, ⟨ht', hc⟩, rfl⟩; rw [nodeCount_graftFirstChild,
        (ih _ (by omega)).mp ht', (ih _ (by omega)).mp hc]; omega, fun ht ↦ ?_⟩
      cases t with
      | node l cs =>
        cases l; cases cs with
        | nil => simp at ht
        | cons c cs =>
          let t' : OrderedTree Unit := node () cs
          have hct : c.nodeCount + t'.nodeCount = m + 2 := by
            rw [nodeCount_node, List.map_cons, List.sum_cons] at ht; simp only [t', nodeCount_node]
            omega
          have ht1 := t'.one_le_nodeCount; have hc1 := c.one_le_nodeCount
          exact ⟨c.nodeCount, ⟨hc1, by omega⟩, t', c,
            ⟨(ih (m + 2 - c.nodeCount) (by omega)).mpr (by omega),
             (ih c.nodeCount (by omega)).mpr rfl⟩, rfl⟩

private theorem pairwiseDisjoint_planeTreesOfNodeCount_branch (n : ℕ) :
    ((Finset.Icc 1 (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun j ↦
      (planeTreesOfNodeCount (n + 2 - j) ×ˢ planeTreesOfNodeCount j).map
        ⟨fun p ↦ graftFirstChild p.1 p.2, graftFirstChild_injective⟩ := by
  intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  simp only [Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk, Prod.exists]
    at ht₁ ht₂
  obtain ⟨_, c₁, ⟨_, hc₁⟩, rfl⟩ := ht₁; obtain ⟨_, c₂, ⟨_, hc₂⟩, heq⟩ := ht₂
  simp only [graftFirstChild, node.injEq, List.cons.injEq, true_and] at heq
  rw [mem_planeTreesOfNodeCount] at hc₁ hc₂; rw [← heq.1] at hc₁; exact hne (hc₁.symm.trans hc₂)

/-- Catalan enumeration of unlabeled planar trees: for every `1 ≤ n`, the number of planar trees
`OrderedTree Unit` with `n` vertices equals `catalan (n - 1)`. -/
theorem card_planeTreesOfNodeCount {n : ℕ} (hn : 1 ≤ n) :
    (planeTreesOfNodeCount n).card = catalan (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · simp [catalan_zero]
    · rw [planeTreesOfNodeCount_add_two,
        Finset.card_biUnion (pairwiseDisjoint_planeTreesOfNodeCount_branch m)]
      have hterm : ∀ j ∈ Finset.Icc 1 (m + 1),
          ((planeTreesOfNodeCount (m + 2 - j) ×ˢ planeTreesOfNodeCount j).map
            ⟨fun p ↦ graftFirstChild p.1 p.2, graftFirstChild_injective⟩).card =
            catalan (m + 1 - j) * catalan (j - 1) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [Finset.card_map, Finset.card_product, ih (m + 2 - j) (by omega) (by omega),
          ih j (by omega) (by omega)]; congr 2; omega
      have hsum : ∑ j ∈ Finset.Icc 1 (m + 1), catalan (m + 1 - j) * catalan (j - 1) =
          ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) := by
        rw [← Finset.sum_range_reflect (fun i ↦ catalan i * catalan (m - i)) (m + 1)]
        exact Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by
            rw [Finset.mem_range] at hi; omega⟩, by omega⟩)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 2 <;> omega)
      rw [Finset.sum_congr rfl hterm, hsum, Nat.add_sub_cancel, catalan_succ,
        ← Fin.sum_univ_eq_sum_range]

end PlaneTrees

end OrderedTree

/-! ### 5. Total Rooted Subtrees `\mathfrak{A}_n` and Combinatorial Recurrence -/

namespace Nat

/-- Total number $\mathfrak{A}_n$ of rooted subtrees across all unlabeled planar trees
`OrderedTree Unit` with `n` vertices. -/
def rootedSubtreeCount (n : ℕ) : ℕ :=
  ∑ t ∈ OrderedTree.planeTreesOfNodeCount n, Fintype.card t.RootedSubtree

/-- Definitional unfolding of `Nat.rootedSubtreeCount`. -/
theorem rootedSubtreeCount_def (n : ℕ) :
    rootedSubtreeCount n =
      ∑ t ∈ OrderedTree.planeTreesOfNodeCount n, Fintype.card t.RootedSubtree := rfl

/-- At `n = 0`, there are no planar trees, so `rootedSubtreeCount 0 = 0`. -/
@[simp] theorem rootedSubtreeCount_zero : rootedSubtreeCount 0 = 0 := by
  simp [rootedSubtreeCount_def]

/-- At `n = 1`, the unique 1-vertex planar tree has `1` rooted subtree, so
`rootedSubtreeCount 1 = 1`. -/
@[simp] theorem rootedSubtreeCount_one : rootedSubtreeCount 1 = 1 := by
  simp [rootedSubtreeCount_def, OrderedTree.RootedSubtree.card_leaf]

/-- Combinatorial recurrence for $\mathfrak{A}_n$ ($n \ge 2$): decomposing each $n$-vertex planar
tree at its first child of size $j \in \{1, \dots, n - 1\}$ yields
`rootedSubtreeCount n = ∑ j ∈ Finset.Icc 1 (n - 1), (rootedSubtreeCount (n - j) *
rootedSubtreeCount j + rootedSubtreeCount (n - j) * catalan (j - 1))`. -/
theorem rootedSubtreeCount_rec {n : ℕ} (hn : 2 ≤ n) :
    rootedSubtreeCount n = ∑ j ∈ Finset.Icc 1 (n - 1),
      (rootedSubtreeCount (n - j) * rootedSubtreeCount j +
        rootedSubtreeCount (n - j) * _root_.catalan (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rootedSubtreeCount_def, OrderedTree.planeTreesOfNodeCount_add_two,
    Finset.sum_biUnion (OrderedTree.pairwiseDisjoint_planeTreesOfNodeCount_branch m),
    show m + 2 - 1 = m + 1 from rfl]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj; rw [Finset.sum_map, Finset.sum_product]
  dsimp only [Function.Embedding.coeFn_mk]
  have hinner : ∀ t' ∈ OrderedTree.planeTreesOfNodeCount (m + 2 - j),
      ∑ c ∈ OrderedTree.planeTreesOfNodeCount j,
        Fintype.card (OrderedTree.graftFirstChild t' c).RootedSubtree =
          Fintype.card t'.RootedSubtree * rootedSubtreeCount j +
            Fintype.card t'.RootedSubtree * _root_.catalan (j - 1) := fun t' _ ↦ by
    have hterm : ∀ c ∈ OrderedTree.planeTreesOfNodeCount j,
        Fintype.card (OrderedTree.graftFirstChild t' c).RootedSubtree =
          Fintype.card t'.RootedSubtree * Fintype.card c.RootedSubtree +
            Fintype.card t'.RootedSubtree := fun c _ ↦ by
      cases t' with | node l cs => cases l; exact OrderedTree.RootedSubtree.card_node_cons () c cs
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      smul_eq_mul, mul_comm (OrderedTree.planeTreesOfNodeCount j).card,
      OrderedTree.card_planeTreesOfNodeCount hj.1, rootedSubtreeCount_def]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← rootedSubtreeCount_def]

end Nat

/-! ### 6. Generating Series, Lagrange–Bürmann Inversion, and Closed Form -/

namespace PowerSeries

open scoped PowerSeries

/-- Ordinary generating series $A(X) = \sum_{n=0}^\infty \mathfrak{A}_n X^n \in
\mathbb{N}\llbracket X \rrbracket$ of the total rooted subtree counts. -/
def rootedSubtreeSeries : PowerSeries ℕ := PowerSeries.mk Nat.rootedSubtreeCount

/-- Explicit unfolding of `PowerSeries.rootedSubtreeSeries`. -/
theorem rootedSubtreeSeries_def : rootedSubtreeSeries = PowerSeries.mk Nat.rootedSubtreeCount := rfl

/-- The `n`-th coefficient of `PowerSeries.rootedSubtreeSeries` is `Nat.rootedSubtreeCount n`. -/
@[simp, grind =] theorem coeff_rootedSubtreeSeries (n : ℕ) :
    coeff n rootedSubtreeSeries = Nat.rootedSubtreeCount n := coeff_mk n Nat.rootedSubtreeCount

/-- The constant coefficient of `PowerSeries.rootedSubtreeSeries` is `0`. -/
@[simp, grind =] theorem constantCoeff_rootedSubtreeSeries :
    constantCoeff rootedSubtreeSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rootedSubtreeSeries, Nat.rootedSubtreeCount_zero]

private theorem sum_antidiagonal_eq_sum_Icc {R : Type*} [Semiring R] {n : ℕ} (hn : 2 ≤ n)
    (f g : ℕ → R) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 = ∑ j ∈ Finset.Icc 1 (n - 1), f (n - j) * g j := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (n - 1)).image fun j ↦ (n - j, j)
  have hsub : S ⊆ Finset.antidiagonal n := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; rw [Finset.mem_Icc] at hj
    rw [Finset.mem_antidiagonal]; omega
  have hzero : ∀ p ∈ Finset.antidiagonal n, p ∉ S → f p.1 * g p.2 = 0 := by
    rintro ⟨a, b⟩ hab hpS; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a = 0
    · simp [ha, hf0]
    · by_cases hb : b = 0
      · simp [hb, hg0]
      · exact False.elim <| hpS <| Finset.mem_image.mpr
          ⟨b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext <;> simp; omega⟩
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]

/-- **Generating-series functional equation for total rooted subtrees.** In
$\mathbb{N}\llbracket X \rrbracket$, the series `rootedSubtreeSeries` satisfies
$A(X) = X + A(X) \cdot (X C(X)) + A(X)^2$. -/
theorem rootedSubtreeSeries_eq :
    rootedSubtreeSeries =
      X + rootedSubtreeSeries * (X * catalanSeries) + rootedSubtreeSeries ^ 2 := by
  ext n; rcases n with _ | _ | m
  · simp
  · rw [coeff_rootedSubtreeSeries, Nat.rootedSubtreeCount_one, map_add, map_add, coeff_one_X,
      sq, coeff_mul, coeff_mul, Finset.Nat.antidiagonal_succ]; simp
  · rw [coeff_rootedSubtreeSeries, Nat.rootedSubtreeCount_rec (by omega), map_add, map_add,
      show coeff (m + 2) (X : ℕ⟦X⟧) = 0 by simp [coeff_X], zero_add, sq, coeff_mul, coeff_mul,
      sum_antidiagonal_eq_sum_Icc (by omega) (fun k ↦ coeff k rootedSubtreeSeries)
        (fun k ↦ coeff k (X * catalanSeries))
        (by rw [coeff_rootedSubtreeSeries, Nat.rootedSubtreeCount_zero]) (by simp),
      sum_antidiagonal_eq_sum_Icc (by omega) (fun k ↦ coeff k rootedSubtreeSeries)
        (fun k ↦ coeff k rootedSubtreeSeries)
        (by rw [coeff_rootedSubtreeSeries, Nat.rootedSubtreeCount_zero])
        (by rw [coeff_rootedSubtreeSeries, Nat.rootedSubtreeCount_zero]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    rw [coeff_rootedSubtreeSeries, coeff_rootedSubtreeSeries, coeff_succ_X_mul,
      catalanSeries_coeff, Nat.add_sub_cancel, Nat.add_comm]

end PowerSeries

namespace Nat

open PowerSeries
open scoped PowerSeries

private theorem subst_one_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) :
    (1 : R⟦X⟧).subst a = 1 := by rw [← coe_substAlgHom ha, map_one]

private theorem add_one_mul_catalan_eq_choose (i : ℕ) :
    (2 * i + 1) * _root_.catalan i = (2 * i + 1).choose i := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
  calc
    (i + 1) * ((2 * i + 1) * _root_.catalan i)
      = (2 * i + 1) * ((i + 1) * _root_.catalan i) := by ring
    _ = (2 * i + 1) * (2 * i).choose i := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    _ = (2 * i + 1).choose (i + 1) * (i + 1) := Nat.add_one_mul_choose_eq (2 * i) i
    _ = (i + 1) * (2 * i + 1).choose i := by
      rw [mul_comm, Nat.choose_symm_of_eq_add (by omega : 2 * i + 1 = i + (i + 1))]

private theorem coeff_one_add_X_sq_pow (N m : ℕ) :
    PowerSeries.coeff m ((1 + (X : ℤ⟦X⟧) ^ 2) ^ N) =
      if 2 ∣ m then ((N.choose (m / 2) : ℕ) : ℤ) else 0 := by
  have hX2 : HasSubst ((X : ℤ⟦X⟧) ^ 2) := .X_pow (by decide : 2 ≠ 0)
  have hsubst : (1 + (X : ℤ⟦X⟧) ^ 2) ^ N = ((1 + (X : ℤ⟦X⟧)) ^ N).subst (X ^ 2) := by
    rw [subst_pow hX2, subst_add hX2, subst_one_eq hX2, subst_X hX2]
  rw [hsubst, coeff_subst_X_pow (by decide : 2 ≠ 0)]
  have h1X : ∀ k : ℕ, PowerSeries.coeff k ((1 + (X : ℤ⟦X⟧)) ^ N) = ((N.choose k : ℕ) : ℤ) :=
    fun k ↦ by
      have hpoly : (((1 + Polynomial.X : Polynomial ℤ) ^ N : Polynomial ℤ) : ℤ⟦X⟧) =
          (1 + (X : ℤ⟦X⟧)) ^ N := by simp
      rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ),
        Polynomial.coeff_X_add_one_pow]
  rw [h1X]; simp only [Algebra.algebraMap_self, RingHom.id_apply]

private theorem eq_of_quadratic_subst_eq {T S₁ S₂ : ℤ⟦X⟧}
    (hT0 : constantCoeff T = 0) (hS₁0 : constantCoeff S₁ = 0) (hS₂0 : constantCoeff S₂ = 0)
    (h₁ : S₁ = X ^ 2 + S₁ * T + S₁ ^ 2) (h₂ : S₂ = X ^ 2 + S₂ * T + S₂ ^ 2) : S₁ = S₂ := by
  ext k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp only [coeff_zero_eq_constantCoeff_apply, hS₁0, hS₂0]
    | succ m =>
      rw [h₁, h₂]; simp only [map_add, sq, coeff_mul]; congr 1
      · congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
        rcases eq_or_ne p.2 0 with hp2 | hp2
        · simp [hp2, coeff_zero_eq_constantCoeff_apply, hT0]
        · rw [ih p.1 (by omega)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
        rcases eq_or_ne p.1 0 with hp1 | hp1
        · simp [hp1, coeff_zero_eq_constantCoeff_apply, hS₁0, hS₂0]
        · rcases eq_or_ne p.2 0 with hp2 | hp2
          · simp [hp2, coeff_zero_eq_constantCoeff_apply, hS₁0, hS₂0]
          · rw [ih p.1 (by omega), ih p.2 (by omega)]

private noncomputable def catalanOddSeries : ℤ⟦X⟧ :=
  X * (catalanSeries.map (Nat.castRingHom ℤ)).subst (X ^ 2)

private theorem catalanOddSeries_eq : catalanOddSeries = X * (1 + catalanOddSeries ^ 2) := by
  have hX2 : HasSubst ((X : ℤ⟦X⟧) ^ 2) := .X_pow (by decide : 2 ≠ 0)
  let C_Z : ℤ⟦X⟧ := catalanSeries.map (Nat.castRingHom ℤ)
  have hCZ : C_Z = C_Z ^ 2 * X + 1 := by
    simpa [C_Z] using
      (congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one).symm
  have h1 := congrArg (substAlgHom hX2) hCZ
  rw [map_add, map_mul, map_pow, map_one, substAlgHom_X, coe_substAlgHom] at h1
  change C_Z.subst (X ^ 2) = (C_Z.subst (X ^ 2)) ^ 2 * (X : ℤ⟦X⟧) ^ 2 + (1 : ℤ⟦X⟧) at h1
  have hsub : C_Z.subst (X ^ 2) = 1 + catalanOddSeries ^ 2 := by
    rw [h1]; change (C_Z.subst (X ^ 2)) ^ 2 * (X : ℤ⟦X⟧) ^ 2 + (1 : ℤ⟦X⟧) =
      1 + (X * C_Z.subst (X ^ 2)) ^ 2; ring
  change (X : ℤ⟦X⟧) * C_Z.subst (X ^ 2) = X * (1 + catalanOddSeries ^ 2); rw [hsub]

private theorem coeff_catalanOddSeries (k : ℕ) :
    PowerSeries.coeff k catalanOddSeries =
      if k % 2 = 1 then ((_root_.catalan (k / 2) : ℕ) : ℤ) else 0 := by
  cases k with
  | zero => simp [catalanOddSeries]
  | succ m =>
    rw [catalanOddSeries, coeff_succ_X_mul, coeff_subst_X_pow (by decide : 2 ≠ 0)]
    simp only [coeff_map, catalanSeries_coeff, Nat.coe_castRingHom, Algebra.algebraMap_self,
      RingHom.id_apply]
    by_cases hm : 2 ∣ m
    · obtain ⟨i, rfl⟩ := hm
      simp [show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    · simp [hm, show (m + 1) % 2 ≠ 1 by omega]

private theorem coeff_derivative_catalanOddSeries (k : ℕ) :
    PowerSeries.coeff k (d⁄dX catalanOddSeries) =
      if 2 ∣ k then (((2 * (k / 2) + 1).choose (k / 2) : ℕ) : ℤ) else 0 := by
  rw [coeff_derivative, coeff_catalanOddSeries (k + 1)]
  by_cases hk : 2 ∣ k
  · obtain ⟨i, rfl⟩ := hk
    rw [ite_eq_left (by omega : (2 * i + 1) % 2 = 1), ite_eq_left (dvd_mul_right 2 i),
      show (2 * i + 1) / 2 = i by omega, show (2 * i) / 2 = i by omega, mul_comm]
    push_cast; exact_mod_cast add_one_mul_catalan_eq_choose i
  · rw [ite_eq_right (by omega : (k + 1) % 2 ≠ 1), ite_eq_right hk, zero_mul]

private theorem subst_X_sq_rootedSubtreeSeries_eq :
    (rootedSubtreeSeries.map (Nat.castRingHom ℤ)).subst ((X : ℤ⟦X⟧) ^ 2) =
      X * catalanOddSeries.subst catalanOddSeries := by
  have hX2 : HasSubst ((X : ℤ⟦X⟧) ^ 2) := .X_pow (by decide : 2 ≠ 0)
  have hUs : HasSubst catalanOddSeries := .of_constantCoeff_zero' (by simp [catalanOddSeries])
  let H : ℤ⟦X⟧ := catalanOddSeries.subst catalanOddSeries
  have hH_eq : H = catalanOddSeries * (1 + H ^ 2) := by
    calc H = (X * (1 + catalanOddSeries ^ 2)).subst catalanOddSeries := by
          dsimp [H]; conv_lhs => arg 2; rw [catalanOddSeries_eq]
      _ = catalanOddSeries * (1 + H ^ 2) := by
          rw [subst_mul hUs, subst_X hUs, subst_add hUs, subst_one_eq hUs, subst_pow hUs]
  have hAZ : rootedSubtreeSeries.map (Nat.castRingHom ℤ) =
      X + rootedSubtreeSeries.map (Nat.castRingHom ℤ) *
        (X * catalanSeries.map (Nat.castRingHom ℤ)) +
      (rootedSubtreeSeries.map (Nat.castRingHom ℤ)) ^ 2 := by
    simpa using congrArg (PowerSeries.map (Nat.castRingHom ℤ)) rootedSubtreeSeries_eq
  have hA2_eq : (rootedSubtreeSeries.map (Nat.castRingHom ℤ)).subst ((X : ℤ⟦X⟧) ^ 2) =
      X ^ 2 + (rootedSubtreeSeries.map (Nat.castRingHom ℤ)).subst ((X : ℤ⟦X⟧) ^ 2) *
        (X * catalanOddSeries) +
      ((rootedSubtreeSeries.map (Nat.castRingHom ℤ)).subst ((X : ℤ⟦X⟧) ^ 2)) ^ 2 := by
    have h1 := congrArg (PowerSeries.subst ((X : ℤ⟦X⟧) ^ 2)) hAZ
    rw [subst_add hX2, subst_add hX2, subst_X hX2, subst_mul hX2, subst_mul hX2, subst_X hX2,
      subst_pow hX2] at h1
    exact h1.trans (by
      rw [show (X : ℤ⟦X⟧) ^ 2 * (catalanSeries.map (Nat.castRingHom ℤ)).subst (X ^ 2) =
        X * catalanOddSeries by
          change (X : ℤ⟦X⟧) ^ 2 * (catalanSeries.map (Nat.castRingHom ℤ)).subst (X ^ 2) =
            X * (X * (catalanSeries.map (Nat.castRingHom ℤ)).subst (X ^ 2)); ring])
  have hXH_eq : X * H = X ^ 2 + (X * H) * (X * catalanOddSeries) + (X * H) ^ 2 := by
    have hrec : H = X + H * (X * catalanOddSeries) + X * H ^ 2 := by
      linear_combination (1 + H ^ 2) * catalanOddSeries_eq + (1 - X * catalanOddSeries) * hH_eq
    linear_combination X * hrec
  have hA2_zero : constantCoeff
      ((rootedSubtreeSeries.map (Nat.castRingHom ℤ)).subst ((X : ℤ⟦X⟧) ^ 2)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_X_pow (by decide : 2 ≠ 0),
      ite_eq_left (dvd_zero 2), Nat.zero_div, Algebra.algebraMap_self, RingHom.id_apply]; simp
  exact eq_of_quadratic_subst_eq (by simp) hA2_zero (by simp) hA2_eq hXH_eq

private theorem coeff_mul_catalanOddSeries_one_add_X_sq (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff (2 * n - 2) (d⁄dX catalanOddSeries * (1 + (X : ℤ⟦X⟧) ^ 2) ^ (2 * n - 1)) =
      ∑ i ∈ Finset.range n,
        (((2 * i + 1).choose i * (2 * n - 1).choose (n - i - 1) : ℕ) : ℤ) := by
  rw [coeff_mul]
  let S : Finset (ℕ × ℕ) := (Finset.range n).image fun i ↦ (2 * i, 2 * (n - i - 1))
  have hsub : S ⊆ Finset.antidiagonal (2 * n - 2) := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; rw [Finset.mem_range] at hi
    rw [Finset.mem_antidiagonal]; omega
  have hzero : ∀ p ∈ Finset.antidiagonal (2 * n - 2), p ∉ S →
      PowerSeries.coeff p.1 (d⁄dX catalanOddSeries) *
        PowerSeries.coeff p.2 ((1 + (X : ℤ⟦X⟧) ^ 2) ^ (2 * n - 1)) = 0 := by
    rintro ⟨a, b⟩ hab hpS; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : 2 ∣ a
    · obtain ⟨i, rfl⟩ := ha; exact False.elim <| hpS <| Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (by omega), by ext <;> simp; omega⟩
    · simp [coeff_derivative_catalanOddSeries a, ha]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun _ _ _ _ h ↦ by have := (Prod.mk.inj h).1; omega)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  rw [coeff_derivative_catalanOddSeries (2 * i), ite_eq_left (dvd_mul_right 2 i),
    coeff_one_add_X_sq_pow (2 * n - 1) (2 * (n - i - 1)), ite_eq_left (dvd_mul_right 2 _),
    show (2 * i) / 2 = i by omega, show (2 * (n - i - 1)) / 2 = n - i - 1 by omega]
  push_cast; rfl

/-- **Closed-form identity (numerator form) for $\mathfrak{A}_n$.** For every $n \ge 1$,
`(2 * n - 1) * rootedSubtreeCount n = ∑ i ∈ Finset.range n, (2 * i + 1).choose i *
(2 * n - 1).choose (n - i - 1)`. -/
theorem mul_rootedSubtreeCount_eq {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) * rootedSubtreeCount n =
      ∑ i ∈ Finset.range n, (2 * i + 1).choose i * (2 * n - 1).choose (n - i - 1) := by
  let φ : ℤ⟦X⟧ := 1 + X ^ 2
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  have hU0 : constantCoeff catalanOddSeries = 0 := by simp [catalanOddSeries]
  have hUs : HasSubst catalanOddSeries := .of_constantCoeff_zero' hU0
  have hU_lag : catalanOddSeries = lagrangeSeries φ hφ := (eq_lagrangeSeries_iff φ hφ).mpr
    ⟨hU0, by rw [show φ = 1 + X ^ 2 from rfl, subst_add hUs, subst_one_eq hUs, subst_pow hUs,
      subst_X hUs]; exact catalanOddSeries_eq⟩
  have hA_coeff : PowerSeries.coeff (2 * n)
      ((rootedSubtreeSeries.map (Nat.castRingHom ℤ)).subst ((X : ℤ⟦X⟧) ^ 2)) =
      (rootedSubtreeCount n : ℤ) := by
    rw [coeff_subst_X_pow (by decide : 2 ≠ 0), ite_eq_left (dvd_mul_right 2 n),
      Nat.mul_div_cancel_left n (by decide), Algebra.algebraMap_self, RingHom.id_apply]; simp
  have hH_coeff : PowerSeries.coeff (2 * n - 1) (catalanOddSeries.subst catalanOddSeries) =
      (rootedSubtreeCount n : ℤ) := by
    rw [← hA_coeff, subst_X_sq_rootedSubtreeSeries_eq,
      ← show (2 * n - 1) + 1 = 2 * n by omega, coeff_succ_X_mul, Nat.add_sub_cancel]
  have hlag := nsmul_coeff_succ_subst_lagrangeSeries φ catalanOddSeries hφ (2 * n - 2)
  rw [← hU_lag, show (2 * n - 2) + 1 = 2 * n - 1 by omega, nsmul_eq_mul, hH_coeff,
    coeff_mul_catalanOddSeries_one_add_X_sq n hn] at hlag
  have hz : (((2 * n - 1 : ℕ) : ℤ) * (rootedSubtreeCount n : ℤ)) =
      ((∑ i ∈ Finset.range n, (2 * i + 1).choose i * (2 * n - 1).choose (n - i - 1) : ℕ) : ℤ) :=
    by simpa [Nat.cast_sum] using hlag
  exact_mod_cast hz

/-- **Closed-form division formula for $\mathfrak{A}_n$.** For every $n \ge 1$,
`rootedSubtreeCount n = (∑ i ∈ Finset.range n, (2 * i + 1).choose i *
(2 * n - 1).choose (n - i - 1)) / (2 * n - 1)`. -/
theorem rootedSubtreeCount_eq_div {n : ℕ} (hn : 1 ≤ n) :
    rootedSubtreeCount n =
      (∑ i ∈ Finset.range n, (2 * i + 1).choose i * (2 * n - 1).choose (n - i - 1)) /
        (2 * n - 1) := by
  rw [← mul_rootedSubtreeCount_eq hn, Nat.mul_div_cancel_left _ (by omega)]

private theorem rootedSubtreeCount_eq_of_sum {n v : ℕ} (hn : 1 ≤ n)
    (h : ∑ i ∈ Finset.range n, (2 * i + 1).choose i * (2 * n - 1).choose (n - i - 1) =
      (2 * n - 1) * v) : rootedSubtreeCount n = v :=
  Nat.eq_of_mul_eq_mul_left (by omega) ((mul_rootedSubtreeCount_eq hn).trans h)

/-- Concrete evaluation at `n = 2`: `rootedSubtreeCount 2 = 2`. -/
theorem rootedSubtreeCount_two : rootedSubtreeCount 2 = 2 :=
  rootedSubtreeCount_eq_of_sum (by omega) (by norm_num [Finset.sum_range_succ])

/-- Concrete evaluation at `n = 3`: `rootedSubtreeCount 3 = 7`. -/
theorem rootedSubtreeCount_three : rootedSubtreeCount 3 = 7 :=
  rootedSubtreeCount_eq_of_sum (by omega) (by norm_num [Finset.sum_range_succ, Nat.choose])

/-- Concrete evaluation at `n = 4`: `rootedSubtreeCount 4 = 29`. -/
theorem rootedSubtreeCount_four : rootedSubtreeCount 4 = 29 :=
  rootedSubtreeCount_eq_of_sum (by omega) (by norm_num [Finset.sum_range_succ, Nat.choose])

/-- Concrete evaluation at `n = 5`: `rootedSubtreeCount 5 = 131`. -/
theorem rootedSubtreeCount_five : rootedSubtreeCount 5 = 131 :=
  rootedSubtreeCount_eq_of_sum (by omega) (by norm_num [Finset.sum_range_succ, Nat.choose])

/-- Concrete evaluation at `n = 6`: `rootedSubtreeCount 6 = 625`. -/
theorem rootedSubtreeCount_six : rootedSubtreeCount 6 = 625 :=
  rootedSubtreeCount_eq_of_sum (by omega) (by norm_num [Finset.sum_range_succ, Nat.choose])
end Nat

end
