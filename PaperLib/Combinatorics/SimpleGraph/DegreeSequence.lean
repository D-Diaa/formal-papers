module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphical Degree Sequences, Regular Circulants, and the Graphicality Switch Lemma

General theory of graphical degree sequences on finite vertex types, existence of regular simple
circulant graphs on `ZMod n` and `Fin n` for even order `n`, and the graphicality switch lemma
establishing that every degree sequence in an interval `[δ, Δ]` with mean `d` is graphical once
the gap condition `(2 * Δ + 3) * Δ < (n - 2 * Δ - 3) * δ` holds.

## Main declarations

* `SimpleGraph.IsGraphical`: predicate asserting that a degree sequence `d : V → ℕ` on a finite
  vertex type `V` is realized by a simple graph on `V`.
* `SimpleGraph.isGraphical_def`, `SimpleGraph.isGraphical_iff_exists_degree`,
  `SimpleGraph.isGraphical_iff_exists_ncard_neighborSet`: definitional and `DecidableRel`-free
  characterizations of `SimpleGraph.IsGraphical`.
* `SimpleGraph.isGraphical_comp_equiv`, `SimpleGraph.IsGraphical.even_sum`,
  `SimpleGraph.IsGraphical.lt_card`: transport along vertex equivalences, handshake parity, and
  strict degree upper bound.
* `SimpleGraph.regularCirculantOffsets`, `SimpleGraph.regularCirculantGraph`,
  `SimpleGraph.isRegularOfDegree_regularCirculantGraph`: explicit `d`-regular circulant graph on
  `ZMod n` for even `n` and `d < n`.
* `SimpleGraph.exists_isRegularOfDegree_of_even`, `SimpleGraph.isGraphical_const_of_even`:
  existence of `d`-regular simple graphs on `Fin n` for even `n` and `d < n`.
* `SimpleGraph.isGraphical_of_bounds_of_sum_eq`: the graphicality switch lemma for integer
  sequences on `Fin n` (`n` even) bounded in `[δ, Δ]` with sum `n * d`.
* Non-vacuity and non-tautology witnesses on `[Nontrivial]` finite types (`Fin 3`, `Fin 4`,
  `Fin 34`): `SimpleGraph.isGraphical_fin3_witness`, `SimpleGraph.not_isGraphical_fin3_odd_sum`,
  `SimpleGraph.not_isGraphical_fin4_witness`,
  `SimpleGraph.isGraphical_of_bounds_of_sum_eq_witness`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Graphical degree sequences -/

section IsGraphical

/-- A function `d : V → ℕ` on a vertex type `V` is *graphical* if there exists a simple
graph `G` on `V` whose vertex neighbor-set cardinalities equal `d`. -/
def IsGraphical {V : Type*} (d : V → ℕ) : Prop :=
  ∃ (G : SimpleGraph V), ∀ v, (G.neighborSet v).ncard = d v

theorem isGraphical_def {V : Type*} (d : V → ℕ) :
    IsGraphical d ↔ ∃ (G : SimpleGraph V), ∀ v, (G.neighborSet v).ncard = d v :=
  Iff.rfl

theorem isGraphical_iff_exists_ncard_neighborSet {V : Type*} (d : V → ℕ) :
    IsGraphical d ↔ ∃ (G : SimpleGraph V), ∀ v, (G.neighborSet v).ncard = d v :=
  Iff.rfl

/-- `IsGraphical d` is equivalent to the existence of a simple graph with a decidable adjacency
relation whose `SimpleGraph.degree` function equals `d`. -/
theorem isGraphical_iff_exists_degree {V : Type*} [Fintype V] (d : V → ℕ) :
    IsGraphical d ↔ ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), ∀ v, G.degree v = d v := by
  constructor
  · rintro ⟨G, hG⟩
    classical
    refine ⟨G, inferInstance, fun v ↦ ?_⟩
    rw [← G.ncard_neighborSet v, hG v]
  · rintro ⟨G, _, hG⟩
    refine ⟨G, fun v ↦ ?_⟩
    rw [G.ncard_neighborSet v, hG v]

/-- Any simple graph realizes its own degree sequence. -/
theorem isGraphical_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphical (fun v ↦ G.degree v) :=
  (isGraphical_iff_exists_degree (fun v ↦ G.degree v)).mpr ⟨G, ‹_›, fun _ ↦ rfl⟩

/-- Graphicality is invariant under relabeling vertices by an equivalence. -/
@[simp, grind =]
theorem isGraphical_comp_equiv {V W : Type*} (e : V ≃ W) (d : W → ℕ) :
    IsGraphical (d ∘ e) ↔ IsGraphical d := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.map e.toEmbedding, fun w ↦ ?_⟩
    have hset : (G.map e.toEmbedding).neighborSet w = e '' G.neighborSet (e.symm w) := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj, Equiv.toEmbedding_apply,
        Set.mem_image]
      exact ⟨fun ⟨a, b, hab, haw, hbu⟩ ↦ ⟨b, by simpa [← haw] using hab, hbu⟩,
        fun ⟨b, hwb, hbu⟩ ↦ ⟨e.symm w, b, hwb, e.apply_symm_apply w, hbu⟩⟩
    rw [hset, Set.ncard_image_of_injective _ e.injective, hG (e.symm w)]
    simp
  · rintro ⟨G, hG⟩
    refine ⟨G.comap e, fun v ↦ ?_⟩
    have hset : (G.comap e).neighborSet v = e.symm '' G.neighborSet (e v) := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e u, h, e.symm_apply_apply u⟩, fun ⟨w, hvw, hwu⟩ ↦ by simpa [← hwu] using hvw⟩
    rw [hset, Set.ncard_image_of_injective _ e.symm.injective, hG (e v)]
    rfl

/-- Handshaking lemma for graphical sequences: the sum of a graphical degree sequence is even. -/
theorem IsGraphical.even_sum {V : Type*} [Fintype V] {d : V → ℕ} (hd : IsGraphical d) :
    Even (∑ v, d v) := by
  rcases (isGraphical_iff_exists_degree d).mp hd with ⟨G, _, hG⟩
  refine ⟨#G.edgeFinset, ?_⟩
  have hsum : ∑ v, d v = ∑ v, G.degree v := Finset.sum_congr rfl fun v _ ↦ (hG v).symm
  rw [hsum, G.sum_degrees_eq_twice_card_edges, two_mul]

/-- Every entry of a graphical degree sequence on `V` is strictly less than `Fintype.card V`. -/
theorem IsGraphical.lt_card {V : Type*} [Fintype V] {d : V → ℕ} (hd : IsGraphical d) (v : V) :
    d v < Fintype.card V := by
  rcases (isGraphical_iff_exists_degree d).mp hd with ⟨G, _, hG⟩
  rw [← hG v]
  exact G.degree_lt_card_verts v

/-- The all-zero sequence on any type is graphical (realized by the empty graph). -/
@[simp]
theorem isGraphical_zero {V : Type*} : IsGraphical (0 : V → ℕ) :=
  ⟨⊥, fun _ ↦ by simp⟩

/-- The constant sequence `Fintype.card V - 1` is graphical (realized by the complete graph). -/
theorem isGraphical_const_card_sub_one {V : Type*} [Fintype V] :
    IsGraphical (fun _ : V ↦ Fintype.card V - 1) := by
  classical
  rw [isGraphical_iff_exists_degree]
  exact ⟨⊤, inferInstance, fun v ↦ by simp⟩

end IsGraphical

/-! ### Regular circulant graphs of even order -/

section RegularCirculant

/-- The symmetric jump set in `ZMod n` generating a `d`-regular circulant graph when `n` is even
and `d < n`: offsets `±1, ..., ±(d / 2)` when `d` is even, together with the antipodal offset
`n / 2` when `d` is odd. -/
def regularCirculantOffsets (n d : ℕ) : Set (ZMod n) :=
  {x : ZMod n |
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ d / 2 ∧ (x = (k : ZMod n) ∨ x = -(k : ZMod n))) ∨
    (Odd d ∧ x = ((n / 2 : ℕ) : ZMod n))}

theorem regularCirculantOffsets_def (n d : ℕ) :
    regularCirculantOffsets n d =
      {x : ZMod n |
        (∃ k : ℕ, 1 ≤ k ∧ k ≤ d / 2 ∧ (x = (k : ZMod n) ∨ x = -(k : ZMod n))) ∨
        (Odd d ∧ x = ((n / 2 : ℕ) : ZMod n))} :=
  rfl

@[simp, grind =]
theorem mem_regularCirculantOffsets {n d : ℕ} {x : ZMod n} :
    x ∈ regularCirculantOffsets n d ↔
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ d / 2 ∧ (x = (k : ZMod n) ∨ x = -(k : ZMod n))) ∨
      (Odd d ∧ x = ((n / 2 : ℕ) : ZMod n)) :=
  Iff.rfl

/-- The `d`-regular circulant simple graph on `ZMod n` generated by
`regularCirculantOffsets n d`. -/
def regularCirculantGraph (n d : ℕ) : SimpleGraph (ZMod n) :=
  circulantGraph (regularCirculantOffsets n d)

theorem regularCirculantGraph_def (n d : ℕ) :
    regularCirculantGraph n d = circulantGraph (regularCirculantOffsets n d) :=
  rfl

@[simp, grind =]
theorem regularCirculantGraph_adj {n d : ℕ} {u v : ZMod n} :
    (regularCirculantGraph n d).Adj u v ↔
      u ≠ v ∧ (u - v ∈ regularCirculantOffsets n d ∨ v - u ∈ regularCirculantOffsets n d) :=
  Iff.rfl

private lemma neg_mem_regularCirculantOffsets {n d : ℕ} (hn : Even n) {x : ZMod n}
    (hx : x ∈ regularCirculantOffsets n d) : -x ∈ regularCirculantOffsets n d := by
  rcases hx with ⟨k, hk1, hkd, rfl | rfl⟩ | ⟨hodd, rfl⟩
  · exact Or.inl ⟨k, hk1, hkd, Or.inr rfl⟩
  · exact Or.inl ⟨k, hk1, hkd, Or.inl (neg_neg _)⟩
  · refine Or.inr ⟨hodd, ?_⟩
    rcases hn with ⟨m, rfl⟩
    have htwo : ((m : ZMod (m + m)) + (m : ZMod (m + m))) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_self]
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    exact neg_eq_of_add_eq_zero_right htwo

private lemma zero_notMem_regularCirculantOffsets {n d : ℕ} (hn : Even n) (hd : d < n) :
    (0 : ZMod n) ∉ regularCirculantOffsets n d := by
  have : NeZero n := ⟨by omega⟩
  rintro (⟨k, hk1, hkd, hk0 | hk0⟩ | ⟨hodd, h0⟩)
  · have hval := congrArg ZMod.val hk0
    simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n)] at hval
    omega
  · have hk0' : (k : ZMod n) = 0 := by
      have := congrArg Neg.neg hk0
      simpa using this.symm
    have hval := congrArg ZMod.val hk0'
    simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n)] at hval
    omega
  · have hval := congrArg ZMod.val h0
    have hpos : 0 < n / 2 := by
      rcases hn with ⟨m, rfl⟩
      omega
    simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n / 2 < n)] at hval
    omega

private lemma regularCirculantOffsets_eq_image {n d : ℕ} :
    ((((Finset.Icc 1 (d / 2)).image (fun k : ℕ ↦ (k : ZMod n)) ∪
      (Finset.Icc 1 (d / 2)).image (fun k : ℕ ↦ -(k : ZMod n)) ∪
      (if Odd d then {((n / 2 : ℕ) : ZMod n)} else ∅)) : Finset (ZMod n)) : Set (ZMod n)) =
    regularCirculantOffsets n d := by
  ext x
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Set.mem_union, Set.mem_image,
    Set.mem_Icc, mem_regularCirculantOffsets]
  split_ifs with hodd
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨k, ⟨hk1, hkd⟩, rfl⟩ | ⟨k, ⟨hk1, hkd⟩, rfl⟩) | rfl)
      · exact Or.inl ⟨k, hk1, hkd, Or.inl rfl⟩
      · exact Or.inl ⟨k, hk1, hkd, Or.inr rfl⟩
      · exact Or.inr ⟨hodd, rfl⟩
    · rintro (⟨k, hk1, hkd, rfl | rfl⟩ | ⟨_, rfl⟩)
      · exact Or.inl (Or.inl ⟨k, ⟨hk1, hkd⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, ⟨hk1, hkd⟩, rfl⟩)
      · exact Or.inr rfl
  · simp only [Finset.coe_empty, Set.mem_empty_iff_false, or_false]
    constructor
    · rintro (⟨k, ⟨hk1, hkd⟩, rfl⟩ | ⟨k, ⟨hk1, hkd⟩, rfl⟩)
      · exact Or.inl ⟨k, hk1, hkd, Or.inl rfl⟩
      · exact Or.inl ⟨k, hk1, hkd, Or.inr rfl⟩
    · rintro (⟨k, hk1, hkd, rfl | rfl⟩ | ⟨hodd', _⟩)
      · exact Or.inl ⟨k, ⟨hk1, hkd⟩, rfl⟩
      · exact Or.inr ⟨k, ⟨hk1, hkd⟩, rfl⟩
      · exact False.elim (hodd hodd')

private lemma ncard_regularCirculantOffsets {n d : ℕ} (hn : Even n) (hd : d < n) :
    (regularCirculantOffsets n d).ncard = d := by
  have : NeZero n := ⟨by omega⟩
  set P : Finset (ZMod n) := (Finset.Icc 1 (d / 2)).image (fun k : ℕ ↦ (k : ZMod n))
  set N : Finset (ZMod n) := (Finset.Icc 1 (d / 2)).image (fun k : ℕ ↦ -(k : ZMod n))
  set A : Finset (ZMod n) := if Odd d then {((n / 2 : ℕ) : ZMod n)} else ∅
  have hS : ((P ∪ N ∪ A : Finset (ZMod n)) : Set (ZMod n)) = regularCirculantOffsets n d :=
    regularCirculantOffsets_eq_image
  rw [← hS, Set.ncard_coe_finset]
  have hval_cast : ∀ k, k < n → ((k : ZMod n)).val = k := fun k hk ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have hval_neg : ∀ k, 1 ≤ k → k < n → (-(k : ZMod n)).val = n - k := fun k hk1 hkn ↦ by
    have hne : (k : ZMod n) ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [hval_cast k hkn, ZMod.val_zero] at this
      omega
    have : NeZero (k : ZMod n) := ⟨hne⟩
    rw [ZMod.val_neg_of_ne_zero, hval_cast k hkn]
  have hinjP : Set.InjOn (fun k : ℕ ↦ (k : ZMod n)) (Finset.Icc 1 (d / 2) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have := congrArg ZMod.val hab
    rw [hval_cast a (by omega), hval_cast b (by omega)] at this
    exact this
  have hinjN : Set.InjOn (fun k : ℕ ↦ -(k : ZMod n)) (Finset.Icc 1 (d / 2) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have := congrArg ZMod.val hab
    rw [hval_neg a ha.1 (by omega), hval_neg b hb.1 (by omega)] at this
    omega
  have hcardP : P.card = d / 2 := by
    rw [Finset.card_image_of_injOn hinjP, Nat.card_Icc]
    omega
  have hcardN : N.card = d / 2 := by
    rw [Finset.card_image_of_injOn hinjN, Nat.card_Icc]
    omega
  have hdisjPN : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro x hxP hxN
    rcases Finset.mem_image.mp hxP with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hxN with ⟨b, hb, hab⟩
    simp only [Finset.mem_Icc] at ha hb
    have hval := congrArg ZMod.val hab
    rw [hval_neg b hb.1 (by omega), hval_cast a (by omega)] at hval
    rcases hn with ⟨m, rfl⟩
    omega
  have hdisjPNA : Disjoint (P ∪ N) A := by
    rw [Finset.disjoint_left]
    intro x hxPN hxA
    by_cases hodd : Odd d
    · have hA : A = {((n / 2 : ℕ) : ZMod n)} := by simp [A, hodd]
      rw [hA, Finset.mem_singleton] at hxA
      subst hxA
      rcases Finset.mem_union.mp hxPN with hxP | hxN
      · rcases Finset.mem_image.mp hxP with ⟨a, ha, hab⟩
        simp only [Finset.mem_Icc] at ha
        have hval := congrArg ZMod.val hab
        rw [hval_cast a (by omega), hval_cast (n / 2) (by omega)] at hval
        rcases hn with ⟨m, rfl⟩
        rcases hodd with ⟨q, rfl⟩
        omega
      · rcases Finset.mem_image.mp hxN with ⟨b, hb, hab⟩
        simp only [Finset.mem_Icc] at hb
        have hval := congrArg ZMod.val hab
        rw [hval_neg b hb.1 (by omega), hval_cast (n / 2) (by omega)] at hval
        rcases hn with ⟨m, rfl⟩
        rcases hodd with ⟨q, rfl⟩
        omega
    · have hA : A = ∅ := by simp [A, hodd]
      rw [hA] at hxA
      exact Finset.notMem_empty x hxA
  rw [Finset.card_union_of_disjoint hdisjPNA, Finset.card_union_of_disjoint hdisjPN,
    hcardP, hcardN]
  by_cases hodd : Odd d
  · have hA : A = {((n / 2 : ℕ) : ZMod n)} := by simp [A, hodd]
    rw [hA, Finset.card_singleton]
    rcases hodd with ⟨q, rfl⟩
    omega
  · have hA : A = ∅ := by simp [A, hodd]
    rw [hA, Finset.card_empty]
    have heven : Even d := Nat.not_odd_iff_even.mp hodd
    rcases heven with ⟨q, rfl⟩
    omega

/-- For even `n` and `d < n`, `regularCirculantGraph n d` is a `d`-regular simple graph on
`ZMod n`. -/
theorem isRegularOfDegree_regularCirculantGraph {n d : ℕ} (hn : Even n) (hd : d < n)
    [(regularCirculantGraph n d).LocallyFinite] :
    (regularCirculantGraph n d).IsRegularOfDegree d := by
  have : NeZero n := ⟨by omega⟩
  intro v
  rw [← SimpleGraph.ncard_neighborSet]
  have hset : (regularCirculantGraph n d).neighborSet v =
      (fun x : ZMod n ↦ v + x) '' regularCirculantOffsets n d := by
    ext w
    simp only [mem_neighborSet, regularCirculantGraph_adj, Set.mem_image]
    constructor
    · rintro ⟨hne, hmem | hmem⟩
      · refine ⟨w - v, ?_, add_sub_cancel v w⟩
        have hneg := neg_mem_regularCirculantOffsets hn hmem
        simpa [neg_sub] using hneg
      · exact ⟨w - v, hmem, add_sub_cancel v w⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, Or.inr (by simpa using hx)⟩
      intro heq
      have hx0 : x = 0 := by
        have := congrArg (fun y ↦ y - v) heq
        simpa using this.symm
      exact zero_notMem_regularCirculantOffsets hn hd (hx0 ▸ hx)
  rw [hset, Set.ncard_image_of_injective _ (add_right_injective v)]
  exact ncard_regularCirculantOffsets hn hd

/-- For every even `n` and every `d < n`, there exists a `d`-regular simple graph on `Fin n`. -/
theorem exists_isRegularOfDegree_of_even {n d : ℕ} (hn : Even n) (hd : d < n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree d := by
  have : NeZero n := ⟨by omega⟩
  classical
  have hreg := isRegularOfDegree_regularCirculantGraph (n := n) (d := d) hn hd
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  refine ⟨(regularCirculantGraph n d).comap e, inferInstance, fun v ↦ ?_⟩
  have hdeg := (Iso.comap e (regularCirculantGraph n d)).degree_eq v
  rw [← hdeg]
  exact hreg (e v)

/-- For every even `n` and every `d < n`, the constant sequence `d` on `Fin n` is graphical. -/
theorem isGraphical_const_of_even {n d : ℕ} (hn : Even n) (hd : d < n) :
    IsGraphical (fun _ : Fin n ↦ d) := by
  rw [isGraphical_iff_exists_degree]
  exact exists_isRegularOfDegree_of_even hn hd

end RegularCirculant

/-! ### Graphicality switch lemma -/

section SwitchLemma

private def singleSwitch {V : Type*} (G : SimpleGraph V) (u v x : V) : SimpleGraph V :=
  (G \ fromEdgeSet {s(v, x)}) ⊔ fromEdgeSet {s(u, x)}

private def doubleSwitch {V : Type*} (G : SimpleGraph V) (u v x y z : V) : SimpleGraph V :=
  (G \ fromEdgeSet {s(v, x), s(y, z)}) ⊔ fromEdgeSet {s(x, y), s(u, z)}

private lemma singleSwitch_adj {V : Type*} (G : SimpleGraph V) {u v x a b : V}
    (hux : u ≠ x) :
    (singleSwitch G u v x).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(v, x)) ∨ s(a, b) = s(u, x) := by
  simp only [singleSwitch, sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hab, hnot⟩ | ⟨heq, _⟩)
    · exact Or.inl ⟨hab, fun hs ↦ hnot ⟨hs, hab.ne⟩⟩
    · exact Or.inr heq
  · rintro (⟨hab, hne⟩ | heq)
    · exact Or.inl ⟨hab, fun h ↦ hne h.1⟩
    · refine Or.inr ⟨heq, fun h ↦ ?_⟩
      subst h
      have hdiag : (s(a, a) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [heq, Sym2.mk_isDiag_iff] at hdiag
      exact hux hdiag

private lemma doubleSwitch_adj {V : Type*} (G : SimpleGraph V) {u v x y z a b : V}
    (hxy : x ≠ y) (huz : u ≠ z) :
    (doubleSwitch G u v x y z).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(v, x) ∧ s(a, b) ≠ s(y, z)) ∨
        s(a, b) = s(x, y) ∨ s(a, b) = s(u, z) := by
  simp only [doubleSwitch, sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hab, hnot⟩ | ⟨heq | heq, _⟩)
    · exact Or.inl ⟨hab, fun hs ↦ hnot ⟨Or.inl hs, hab.ne⟩, fun hs ↦ hnot ⟨Or.inr hs, hab.ne⟩⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  · rintro (⟨hab, hne1, hne2⟩ | heq | heq)
    · refine Or.inl ⟨hab, ?_⟩
      rintro ⟨h1 | h2, _⟩
      · exact hne1 h1
      · exact hne2 h2
    · refine Or.inr ⟨Or.inl heq, fun h ↦ ?_⟩
      subst h
      have hdiag : (s(a, a) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [heq, Sym2.mk_isDiag_iff] at hdiag
      exact hxy hdiag
    · refine Or.inr ⟨Or.inr heq, fun h ↦ ?_⟩
      subst h
      have hdiag : (s(a, a) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [heq, Sym2.mk_isDiag_iff] at hdiag
      exact huz hdiag

private lemma singleSwitch_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V}
    (huv : u ≠ v) (hux : u ≠ x) (hvx : G.Adj v x) (hnux : ¬ G.Adj u x)
    [DecidableRel (singleSwitch G u v x).Adj] :
    (singleSwitch G u v x).degree u = G.degree u + 1 ∧
    (singleSwitch G u v x).degree v = G.degree v - 1 ∧
    ∀ w, w ≠ u → w ≠ v → (singleSwitch G u v x).degree w = G.degree w := by
  classical
  have hvx_ne : v ≠ x := hvx.ne
  have hNu : (singleSwitch G u v x).neighborFinset u = insert x (G.neighborFinset u) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, singleSwitch_adj G hux, ne_eq, Sym2.eq_iff]
    grind
  have hNv : (singleSwitch G u v x).neighborFinset v = (G.neighborFinset v).erase x := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_erase, singleSwitch_adj G hux, ne_eq, Sym2.eq_iff]
    grind
  have hNx : (singleSwitch G u v x).neighborFinset x =
      insert u ((G.neighborFinset x).erase v) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      singleSwitch_adj G hux, ne_eq, Sym2.eq_iff]
    grind
  refine ⟨?_, ?_, ?_⟩
  · simp only [← card_neighborFinset_eq_degree, hNu]
    rw [Finset.card_insert_of_notMem]
    simpa [mem_neighborFinset] using hnux
  · simp only [← card_neighborFinset_eq_degree, hNv]
    rw [Finset.card_erase_of_mem]
    simpa [mem_neighborFinset] using hvx
  · intro w hwu hwv
    by_cases hwx : w = x
    · subst hwx
      simp only [← card_neighborFinset_eq_degree, hNx]
      have hu_not : u ∉ (G.neighborFinset w).erase v := by
        simp only [Finset.mem_erase, mem_neighborFinset]
        exact fun h ↦ hnux h.2.symm
      have hv_mem : v ∈ G.neighborFinset w := by
        simpa [mem_neighborFinset] using hvx.symm
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hv_mem]
      have hpos : 0 < #(G.neighborFinset w) := Finset.card_pos.mpr ⟨v, hv_mem⟩
      omega
    · have hNw : (singleSwitch G u v x).neighborFinset w = G.neighborFinset w := by
        ext t
        simp only [mem_neighborFinset, singleSwitch_adj G hux, ne_eq, Sym2.eq_iff]
        grind
      simp only [← card_neighborFinset_eq_degree, hNw]

private lemma doubleSwitch_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y z : V}
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx_ne : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz_ne : y ≠ z)
    (hvx : G.Adj v x) (hyz : G.Adj y z)
    (hnxy : ¬ G.Adj x y) (hnuz : ¬ G.Adj u z)
    [DecidableRel (doubleSwitch G u v x y z).Adj] :
    (doubleSwitch G u v x y z).degree u = G.degree u + 1 ∧
    (doubleSwitch G u v x y z).degree v = G.degree v - 1 ∧
    ∀ w, w ≠ u → w ≠ v → (doubleSwitch G u v x y z).degree w = G.degree w := by
  classical
  have hNu : (doubleSwitch G u v x y z).neighborFinset u = insert z (G.neighborFinset u) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, doubleSwitch_adj G hxy huz, ne_eq,
      Sym2.eq_iff]
    grind
  have hNv : (doubleSwitch G u v x y z).neighborFinset v = (G.neighborFinset v).erase x := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_erase, doubleSwitch_adj G hxy huz, ne_eq,
      Sym2.eq_iff]
    grind
  have hNx : (doubleSwitch G u v x y z).neighborFinset x =
      insert y ((G.neighborFinset x).erase v) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      doubleSwitch_adj G hxy huz, ne_eq, Sym2.eq_iff]
    grind
  have hNy : (doubleSwitch G u v x y z).neighborFinset y =
      insert x ((G.neighborFinset y).erase z) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      doubleSwitch_adj G hxy huz, ne_eq, Sym2.eq_iff]
    grind
  have hNz : (doubleSwitch G u v x y z).neighborFinset z =
      insert u ((G.neighborFinset z).erase y) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      doubleSwitch_adj G hxy huz, ne_eq, Sym2.eq_iff]
    grind
  refine ⟨?_, ?_, ?_⟩
  · simp only [← card_neighborFinset_eq_degree, hNu]
    rw [Finset.card_insert_of_notMem]
    simpa [mem_neighborFinset] using hnuz
  · simp only [← card_neighborFinset_eq_degree, hNv]
    rw [Finset.card_erase_of_mem]
    simpa [mem_neighborFinset] using hvx
  · intro w hwu hwv
    by_cases hwx : w = x
    · subst hwx
      simp only [← card_neighborFinset_eq_degree, hNx]
      have hy_not : y ∉ (G.neighborFinset w).erase v := by
        simp only [Finset.mem_erase, mem_neighborFinset]
        exact fun h ↦ hnxy h.2
      have hv_mem : v ∈ G.neighborFinset w := by simpa [mem_neighborFinset] using hvx.symm
      rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hv_mem]
      have hpos : 0 < #(G.neighborFinset w) := Finset.card_pos.mpr ⟨v, hv_mem⟩
      omega
    · by_cases hwy : w = y
      · subst hwy
        simp only [← card_neighborFinset_eq_degree, hNy]
        have hx_not : x ∉ (G.neighborFinset w).erase z := by
          simp only [Finset.mem_erase, mem_neighborFinset]
          exact fun h ↦ hnxy h.2.symm
        have hz_mem : z ∈ G.neighborFinset w := by simpa [mem_neighborFinset] using hyz
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hz_mem]
        have hpos : 0 < #(G.neighborFinset w) := Finset.card_pos.mpr ⟨z, hz_mem⟩
        omega
      · by_cases hwz : w = z
        · subst hwz
          simp only [← card_neighborFinset_eq_degree, hNz]
          have hu_not : u ∉ (G.neighborFinset w).erase y := by
            simp only [Finset.mem_erase, mem_neighborFinset]
            exact fun h ↦ hnuz h.2.symm
          have hy_mem : y ∈ G.neighborFinset w := by simpa [mem_neighborFinset] using hyz.symm
          rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hy_mem]
          have hpos : 0 < #(G.neighborFinset w) := Finset.card_pos.mpr ⟨y, hy_mem⟩
          omega
        · have hNw : (doubleSwitch G u v x y z).neighborFinset w = G.neighborFinset w := by
            ext t
            simp only [mem_neighborFinset, doubleSwitch_adj G hxy huz, ne_eq, Sym2.eq_iff]
            grind
          simp only [← card_neighborFinset_eq_degree, hNw]

private lemma sum_sq_discrepancy_lt {V : Type*} [Fintype V]
    (f g s : V → ℕ) {u v : V} (huv : u ≠ v)
    (hu : f u < s u) (hv : s v < f v)
    (hgu : g u = f u + 1) (hgv : g v = f v - 1)
    (hgw : ∀ w, w ≠ u → w ≠ v → g w = f w) :
    ∑ i, ((g i : ℤ) - (s i : ℤ)) ^ 2 < ∑ i, ((f i : ℤ) - (s i : ℤ)) ^ 2 := by
  classical
  let D : (V → ℕ) → V → ℤ := fun h i ↦ ((h i : ℤ) - (s i : ℤ)) ^ 2
  have hsplit : ∀ h : V → ℕ,
      ∑ i, D h i = D h u + D h v + ∑ i ∈ (univ.erase u).erase v, D h i := by
    intro h
    have hv_mem : v ∈ univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ hv_mem, add_assoc]
  rw [hsplit g, hsplit f]
  have hrest : ∑ i ∈ (univ.erase u).erase v, D g i =
      ∑ i ∈ (univ.erase u).erase v, D f i := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_erase] at hw
    simp only [D, hgw w hw.2.1 hw.1]
  rw [hrest]
  have hterm : D g u + D g v < D f u + D f v := by
    simp only [D, hgu, hgv]
    have hfv1 : 1 ≤ f v := by omega
    have hcast_v : ((f v - 1 : ℕ) : ℤ) = (f v : ℤ) - 1 := by omega
    rw [Nat.cast_add, Nat.cast_one, hcast_v]
    have hdiff : ((f u : ℤ) + 1 - (s u : ℤ)) ^ 2 + ((f v : ℤ) - 1 - (s v : ℤ)) ^ 2 -
        (((f u : ℤ) - (s u : ℤ)) ^ 2 + ((f v : ℤ) - (s v : ℤ)) ^ 2) =
        2 * ((f u : ℤ) - (s u : ℤ)) - 2 * ((f v : ℤ) - (s v : ℤ)) + 2 := by ring
    have hu' : (f u : ℤ) + 1 ≤ (s u : ℤ) := by omega
    have hv' : (s v : ℤ) + 1 ≤ (f v : ℤ) := by omega
    linarith
  linarith

private lemma sum_eq_of_unit_transfer {V : Type*} [Fintype V]
    (f g : V → ℕ) {u v : V} (huv : u ≠ v) (hfv : 1 ≤ f v)
    (hgu : g u = f u + 1) (hgv : g v = f v - 1)
    (hgw : ∀ w, w ≠ u → w ≠ v → g w = f w) :
    ∑ i, g i = ∑ i, f i := by
  classical
  have hsplit : ∀ h : V → ℕ,
      ∑ i, h i = h u + h v + ∑ i ∈ (univ.erase u).erase v, h i := by
    intro h
    have hv_mem : v ∈ univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ hv_mem, add_assoc]
  rw [hsplit g, hsplit f]
  have hrest : ∑ i ∈ (univ.erase u).erase v, g i = ∑ i ∈ (univ.erase u).erase v, f i := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_erase] at hw
    exact hgw w hw.2.1 hw.1
  rw [hrest, hgu, hgv]
  omega

private lemma exists_edge_in_finset_of_degree_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) {δ Δ : ℕ}
    (hlow : ∀ w ∈ B, δ ≤ G.degree w)
    (hhigh : ∀ w ∈ Bᶜ, G.degree w ≤ Δ)
    (hstrict : #Bᶜ * Δ < #B * δ) :
    ∃ y ∈ B, ∃ z ∈ B, G.Adj y z := by
  by_contra hno
  push Not at hno
  have hcross : ∑ w ∈ B, G.degree w ≤ ∑ t ∈ Bᶜ, G.degree t := by
    have hcard_le : ∀ w ∈ B, G.degree w ≤ #(Bᶜ.filter (G.Adj w)) := by
      intro w hw
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun t ht ↦ ?_
      rw [mem_neighborFinset] at ht
      rw [Finset.mem_filter, Finset.mem_compl]
      exact ⟨fun htB ↦ hno w hw t htB ht, ht⟩
    calc
      ∑ w ∈ B, G.degree w
          ≤ ∑ w ∈ B, #(Bᶜ.filter (G.Adj w)) := Finset.sum_le_sum hcard_le
      _ = ∑ w ∈ B, ∑ t ∈ Bᶜ, if G.Adj w t then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ t ∈ Bᶜ, ∑ w ∈ B, if G.Adj w t then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ Bᶜ, #(B.filter (fun w ↦ G.Adj w t)) := by
            simp only [Finset.card_filter]
      _ ≤ ∑ t ∈ Bᶜ, G.degree t := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [← card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw ↦ ?_
            rw [Finset.mem_filter] at hw
            rw [mem_neighborFinset]
            exact hw.2.symm
  have h1 : #B * δ ≤ ∑ w ∈ B, G.degree w := by
    calc
      #B * δ = ∑ _w ∈ B, δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ B, G.degree w := Finset.sum_le_sum hlow
  have h2 : ∑ t ∈ Bᶜ, G.degree t ≤ #Bᶜ * Δ := by
    calc
      ∑ t ∈ Bᶜ, G.degree t ≤ ∑ _t ∈ Bᶜ, Δ := Finset.sum_le_sum hhigh
      _ = #Bᶜ * Δ := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- **Graphicality switch lemma**: Let `n` be even, let `d, r : ℕ` with `r ≤ d`, and put
`δ = d - r`, `Δ = d + r`. If `2 ≤ δ`, `2 * Δ + 3 ≤ n`, and
`(2 * Δ + 3) * Δ < (n - 2 * Δ - 3) * δ`, then every integer sequence `s : Fin n → ℕ` with
`δ ≤ s i ≤ Δ` for all `i` and `∑ i, s i = n * d` is graphical. -/
theorem isGraphical_of_bounds_of_sum_eq {n d r : ℕ} (hn : Even n) (hr : r ≤ d)
    (hδ : 2 ≤ d - r) (hn_ge : 2 * (d + r) + 3 ≤ n)
    (hgap : (2 * (d + r) + 3) * (d + r) < (n - 2 * (d + r) - 3) * (d - r))
    (s : Fin n → ℕ) (hbounds : ∀ i, d - r ≤ s i ∧ s i ≤ d + r) (hsum : ∑ i, s i = n * d) :
    IsGraphical s := by
  classical
  set δ := d - r
  set Δ := d + r
  let Admissible : SimpleGraph (Fin n) → Prop := fun G ↦
    (∑ i, G.degree i = n * d) ∧ ∀ i, δ ≤ G.degree i ∧ G.degree i ≤ Δ
  let disc : SimpleGraph (Fin n) → ℕ := fun G ↦
    (∑ i : Fin n, ((G.degree i : ℤ) - (s i : ℤ)) ^ 2).toNat
  have hdisc_cast : ∀ G : SimpleGraph (Fin n),
      (disc G : ℤ) = ∑ i : Fin n, ((G.degree i : ℤ) - (s i : ℤ)) ^ 2 := fun G ↦
    Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hex_adm : ∃ G : SimpleGraph (Fin n), Admissible G := by
    rcases (isGraphical_const_of_even hn (by omega : d < n)) with ⟨G₀, hG₀⟩
    have hdeg : ∀ i : Fin n, G₀.degree i = d := fun i ↦ by
      rw [← G₀.ncard_neighborSet i, hG₀ i]
    refine ⟨G₀, ?_, fun i ↦ ?_⟩
    · simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · rw [hdeg i]
      omega
  obtain ⟨G, hGadm, hGmin⟩ := Finset.exists_min_image (Finset.univ.filter Admissible) disc
    (by
      rcases hex_adm with ⟨G₀, hG₀⟩
      exact ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀⟩⟩)
  rw [Finset.mem_filter] at hGadm
  rcases hGadm with ⟨_, hGsum, hGbounds⟩
  by_cases hzero : ∀ i, G.degree i = s i
  · exact (isGraphical_iff_exists_degree s).mpr ⟨G, inferInstance, hzero⟩
  · exfalso
    have hex_def_surp : (∃ u, G.degree u < s u) ∧ (∃ v, s v < G.degree v) := by
      have hne : ∃ i, G.degree i ≠ s i := by
        push Not at hzero
        exact hzero
      rcases hne with ⟨i₀, hi₀⟩
      constructor
      · by_contra hno
        push Not at hno
        have hlt : ∃ j, s j < G.degree j := by
          refine ⟨i₀, ?_⟩
          have := hno i₀
          omega
        rcases hlt with ⟨j, hj⟩
        have hsum_lt : ∑ i, s i < ∑ i, G.degree i :=
          Finset.sum_lt_sum (fun i _ ↦ hno i) ⟨j, Finset.mem_univ j, hj⟩
        omega
      · by_contra hno
        push Not at hno
        have hlt : ∃ j, G.degree j < s j := by
          refine ⟨i₀, ?_⟩
          have := hno i₀
          omega
        rcases hlt with ⟨j, hj⟩
        have hsum_lt : ∑ i, G.degree i < ∑ i, s i :=
          Finset.sum_lt_sum (fun i _ ↦ hno i) ⟨j, Finset.mem_univ j, hj⟩
        omega
    rcases hex_def_surp with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have huv : u ≠ v := by
      intro heq
      subst heq
      omega
    have hv_ge2 : 2 ≤ G.degree v := by
      have := (hGbounds v).1
      omega
    have hcontra_of_switch : ∀ G' : SimpleGraph (Fin n),
        G'.degree u = G.degree u + 1 →
        G'.degree v = G.degree v - 1 →
        (∀ w, w ≠ u → w ≠ v → G'.degree w = G.degree w) → False := by
      intro G' hG'u hG'v hG'w
      have hG'sum : ∑ i, G'.degree i = n * d := by
        rw [sum_eq_of_unit_transfer (fun i ↦ G.degree i) (fun i ↦ G'.degree i) huv (by omega)
          hG'u hG'v hG'w, hGsum]
      have hG'bounds : ∀ i, δ ≤ G'.degree i ∧ G'.degree i ≤ Δ := by
        intro i
        by_cases hiu : i = u
        · subst hiu
          have := (hGbounds i).1
          have := (hbounds i).2
          omega
        · by_cases hiv : i = v
          · subst hiv
            have := (hGbounds i).2
            have := (hbounds i).1
            omega
          · rw [hG'w i hiu hiv]
            exact hGbounds i
      have hG'mem : G' ∈ Finset.univ.filter Admissible :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'sum, hG'bounds⟩
      have hle : disc G ≤ disc G' := hGmin G' hG'mem
      have hlt_int : (disc G' : ℤ) < (disc G : ℤ) := by
        rw [hdisc_cast G', hdisc_cast G]
        exact sum_sq_discrepancy_lt (fun i ↦ G.degree i) (fun i ↦ G'.degree i) s huv hu hv
          hG'u hG'v hG'w
      omega
    by_cases hcase1 : ∃ x, G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x
    · rcases hcase1 with ⟨x, hvx, hxu, hnux⟩
      obtain ⟨h1, h2, h3⟩ := singleSwitch_degree G huv hxu.symm hvx hnux
      exact hcontra_of_switch (singleSwitch G u v x) h1 h2 h3
    · push Not at hcase1
      have hNv_er : ((G.neighborFinset v).erase u).Nonempty := by
        have hcard : 0 < #((G.neighborFinset v).erase u) := by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := u)
          rw [card_neighborFinset_eq_degree] at this
          omega
        exact Finset.card_pos.mp hcard
      rcases hNv_er with ⟨x, hx⟩
      rw [Finset.mem_erase, mem_neighborFinset] at hx
      rcases hx with ⟨hxu, hvx⟩
      let S : Finset (Fin n) := G.neighborFinset u ∪ G.neighborFinset x ∪ {u, v, x}
      let B : Finset (Fin n) := Sᶜ
      have hScard : #S ≤ 2 * Δ + 3 := by
        have h1 : #S ≤
            #(G.neighborFinset u ∪ G.neighborFinset x) + #({u, v, x} : Finset (Fin n)) :=
          Finset.card_union_le _ _
        have h2 : #(G.neighborFinset u ∪ G.neighborFinset x) ≤
            #(G.neighborFinset u) + #(G.neighborFinset x) := Finset.card_union_le _ _
        have h3 : #({u, v, x} : Finset (Fin n)) ≤ 3 := by
          calc
            #({u, v, x} : Finset (Fin n)) ≤ #({v, x} : Finset (Fin n)) + 1 :=
              Finset.card_insert_le u {v, x}
            _ ≤ #({x} : Finset (Fin n)) + 1 + 1 := by
              have := Finset.card_insert_le v {x}
              omega
            _ = 3 := by simp
        have hdu : #(G.neighborFinset u) ≤ Δ := by
          rw [card_neighborFinset_eq_degree]
          exact (hGbounds u).2
        have hdx : #(G.neighborFinset x) ≤ Δ := by
          rw [card_neighborFinset_eq_degree]
          exact (hGbounds x).2
        omega
      have hBc_eq : Bᶜ = S := compl_compl S
      have hBcard : n - 2 * Δ - 3 ≤ #B := by
        have hsum_compl : #B + #S = n := by
          have := Finset.card_compl_add_card S
          simp [B]
        omega
      have hstrict : #Bᶜ * Δ < #B * δ := by
        rw [hBc_eq]
        have h1 : #S * Δ ≤ (2 * Δ + 3) * Δ := Nat.mul_le_mul_right Δ hScard
        have h2 : (n - 2 * Δ - 3) * δ ≤ #B * δ := Nat.mul_le_mul_right δ hBcard
        omega
      obtain ⟨y, hyB, z, hzB, hyz⟩ := exists_edge_in_finset_of_degree_bounds G B
        (fun w _ ↦ (hGbounds w).1) (fun w _ ↦ (hGbounds w).2) hstrict
      have hy_notS : y ∉ S := Finset.mem_compl.mp hyB
      have hz_notS : z ∉ S := Finset.mem_compl.mp hzB
      have hy_prop : ¬ G.Adj u y ∧ ¬ G.Adj x y ∧ y ≠ u ∧ y ≠ v ∧ y ≠ x := by
        simp only [S, Finset.mem_union, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy_notS
        exact ⟨hy_notS.1.1, hy_notS.1.2, hy_notS.2.1, hy_notS.2.2.1, hy_notS.2.2.2⟩
      have hz_prop : ¬ G.Adj u z ∧ ¬ G.Adj x z ∧ z ≠ u ∧ z ≠ v ∧ z ≠ x := by
        simp only [S, Finset.mem_union, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hz_notS
        exact ⟨hz_notS.1.1, hz_notS.1.2, hz_notS.2.1, hz_notS.2.2.1, hz_notS.2.2.2⟩
      obtain ⟨h1, h2, h3⟩ := doubleSwitch_degree G huv hxu.symm hy_prop.2.2.1.symm
        hz_prop.2.2.1.symm hvx.ne hy_prop.2.2.2.1.symm hz_prop.2.2.2.1.symm
        hy_prop.2.2.2.2.symm hz_prop.2.2.2.2.symm hyz.ne hvx hyz hy_prop.2.1 hz_prop.1
      exact hcontra_of_switch (doubleSwitch G u v x y z) h1 h2 h3

end SwitchLemma

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness on the nontrivial type `Fin 3`: the constant degree sequence `(2, 2, 2)` is
graphical (realized by the complete graph `K_3`). -/
theorem isGraphical_fin3_witness :
    Nontrivial (Fin 3) ∧ IsGraphical (fun _ : Fin 3 ↦ 2) :=
  ⟨inferInstance, isGraphical_const_card_sub_one (V := Fin 3)⟩

/-- Negative witness on the nontrivial type `Fin 3`: the degree sequence `(1, 0, 0)` has odd sum
and is therefore not graphical. -/
theorem not_isGraphical_fin3_odd_sum :
    Nontrivial (Fin 3) ∧ ¬ IsGraphical ![1, 0, 0] := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have heven := h.even_sum
  have hsum : ∑ v : Fin 3, (![1, 0, 0] : Fin 3 → ℕ) v = 1 := by decide
  rw [hsum] at heven
  exact Nat.not_even_one heven

/-- Negative witness on the nontrivial type `Fin 4` with even sum: the sequence `(3, 3, 2, 0)` is
not graphical because a vertex of degree `3` in a `4`-vertex simple graph must be adjacent to every
other vertex, contradicting the isolated vertex of degree `0`. -/
theorem not_isGraphical_fin4_witness :
    Nontrivial (Fin 4) ∧ ¬ IsGraphical ![3, 3, 2, 0] := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  rcases (isGraphical_iff_exists_degree _).mp h with ⟨G, _, hG⟩
  have h0 : G.degree 0 = 3 := hG 0
  have h3 : G.degree 3 = 0 := hG 3
  have hsub : G.neighborFinset 0 ⊆ (Finset.univ : Finset (Fin 4)).erase 0 := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
  have heq : G.neighborFinset 0 = (Finset.univ : Finset (Fin 4)).erase 0 := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_neighborFinset_eq_degree, h0]
    decide
  have h3mem : (3 : Fin 4) ∈ G.neighborFinset 0 := by
    rw [heq]
    decide
  have hadj : G.Adj 0 3 := (mem_neighborFinset G 0 3).mp h3mem
  have hpos : 0 < G.degree 3 := hadj.degree_pos_right
  omega

/-- Active witness for the graphicality switch lemma `isGraphical_of_bounds_of_sum_eq`:
on `Fin 34` with `d = 3`, `r = 1` (`δ = 2`, `Δ = 4`), the hypotheses hold (`2 * 4 + 3 = 11 ≤ 34`
and `11 * 4 = 44 < 23 * 2 = 46`), realizing the non-constant degree sequence taking value `4` at
`0`, `2` at `1`, and `3` elsewhere. -/
theorem isGraphical_of_bounds_of_sum_eq_witness :
    let s : Fin 34 → ℕ := fun i ↦ if i.val = 0 then 4 else if i.val = 1 then 2 else 3
    Nontrivial (Fin 34) ∧ IsGraphical s := by
  refine ⟨inferInstance, isGraphical_of_bounds_of_sum_eq (n := 34) (d := 3) (r := 1)
    ⟨17, rfl⟩ (by omega) (by omega) (by omega) (by omega) _ ?_ ?_⟩
  · intro i
    split_ifs <;> omega
  · decide

end Witnesses

end SimpleGraph
