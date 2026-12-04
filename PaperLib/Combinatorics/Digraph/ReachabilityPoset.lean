module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.RelClasses

/-!
# Reachability Sets, Induced Partial Orders, and Incomparable Pairs in Digraphs

This module develops finite reachable and inverse reachable vertex sets, their disjointness and
vertex-counting bounds on acyclic digraphs, the canonical partial order `Digraph.ReachabilityPoset`
induced on the vertex set of an acyclic digraph by directed reachability
`Relation.ReflTransGen D.Adj`, and the set of incomparable vertex pairs `Digraph.incompPairSet`.

## Main declarations

- `Digraph.reachableFinset`, `Digraph.invReachableFinset`,
  `Digraph.disjoint_reachableFinset_invReachableFinset`,
  `Digraph.card_reachableFinset_add_invReachableFinset_add_one_le`: finite sets of proper
  out-reachable and in-reachable vertices of a vertex in a digraph, together with disjointness and
  vertex-cardinality bounds under acyclicity.
- `Digraph.ReachabilityPoset`, `Digraph.ReachabilityPoset.toEquiv`,
  `Digraph.instPartialOrderReachabilityPoset`, `Digraph.ReachabilityPoset.le_iff`,
  `Digraph.ReachabilityPoset.lt_iff`: the partial order induced by an acyclic digraph `D` under
  `Relation.ReflTransGen D.Adj`.
- `Digraph.incompPairSet`, `Digraph.mem_incompPairSet_iff_not_le`,
  `Digraph.card_incompPairSet_pos_iff_not_total`: ordered incomparable pairs `(u, v)` with
  `u < v` under a linear order on vertices, and equivalence between nonemptiness of `incompPairSet`
  and non-totality of `Digraph.ReachabilityPoset D hD`.

## Source correspondence

- Standard finite digraph and order theory:
  - Reachability and inverse reachability sets in acyclic digraphs: `Digraph.reachableFinset`,
    `Digraph.invReachableFinset`, `Digraph.disjoint_reachableFinset_invReachableFinset`,
    `Digraph.card_reachableFinset_add_invReachableFinset_add_one_le`.
  - Partial order induced by an acyclic digraph: `Digraph.ReachabilityPoset`,
    `Digraph.instPartialOrderReachabilityPoset`, `Digraph.ReachabilityPoset.le_iff`,
    `Digraph.ReachabilityPoset.lt_iff`.
  - Incomparable pairs relative to a reference linear order: `Digraph.incompPairSet`,
    `Digraph.mem_incompPairSet_iff_not_le`, `Digraph.card_incompPairSet_pos_iff_not_total`.
- Concrete finite examples: `Digraph.reachabilityPoset_fin_three_witness`,
  `Digraph.reachableFinset_fin_three_witness`.

## Formalization notes

None.
-/

@[expose] public section

universe u

namespace Digraph

section ReachableFinsets

variable {V : Type u} [Fintype V]

/-- The finset of vertices `u ≠ v` reachable from `v` along at least one directed arc of `D`. -/
noncomputable def reachableFinset (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ u ≠ v ∧ Relation.TransGen D.Adj v u

/-- Definitional characterization of `Digraph.reachableFinset`. -/
lemma reachableFinset_def (D : Digraph V) (v : V) :
    D.reachableFinset v = @Finset.filter V (fun u ↦ u ≠ v ∧ Relation.TransGen D.Adj v u)
      (Classical.decPred _) Finset.univ := by
  classical
  ext u
  simp [reachableFinset]

/-- Membership characterization for `Digraph.reachableFinset`. -/
@[simp, grind =] theorem mem_reachableFinset_iff {D : Digraph V} {v u : V} :
    u ∈ D.reachableFinset v ↔ u ≠ v ∧ Relation.TransGen D.Adj v u := by
  classical
  simp [reachableFinset]

/-- No vertex belongs to its own `reachableFinset`. -/
theorem notMem_reachableFinset_self (D : Digraph V) (v : V) :
    v ∉ D.reachableFinset v :=
  fun h ↦ (mem_reachableFinset_iff.mp h).1 rfl

/-- The finset of vertices `u ≠ v` from which `v` can be reached along at least one directed arc of
`D`. -/
noncomputable def invReachableFinset (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ u ≠ v ∧ Relation.TransGen D.Adj u v

/-- Definitional characterization of `Digraph.invReachableFinset`. -/
lemma invReachableFinset_def (D : Digraph V) (v : V) :
    D.invReachableFinset v = @Finset.filter V (fun u ↦ u ≠ v ∧ Relation.TransGen D.Adj u v)
      (Classical.decPred _) Finset.univ := by
  classical
  ext u
  simp [invReachableFinset]

/-- Membership characterization for `Digraph.invReachableFinset`. -/
@[simp, grind =] theorem mem_invReachableFinset_iff {D : Digraph V} {v u : V} :
    u ∈ D.invReachableFinset v ↔ u ≠ v ∧ Relation.TransGen D.Adj u v := by
  classical
  simp [invReachableFinset]

/-- No vertex belongs to its own `invReachableFinset`. -/
theorem notMem_invReachableFinset_self (D : Digraph V) (v : V) :
    v ∉ D.invReachableFinset v :=
  fun h ↦ (mem_invReachableFinset_iff.mp h).1 rfl

/-- In an acyclic digraph, `D.reachableFinset v` and `D.invReachableFinset v` are disjoint. -/
theorem disjoint_reachableFinset_invReachableFinset {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    Disjoint (D.reachableFinset v) (D.invReachableFinset v) := by
  rw [Finset.disjoint_left]
  intro u huR huInv
  rw [mem_reachableFinset_iff] at huR
  rw [mem_invReachableFinset_iff] at huInv
  exact hD v (huR.2.trans huInv.2)

/-- The reachable finset of `v` in `D.reverse` equals `D.invReachableFinset v`. -/
theorem reachableFinset_reverse (D : Digraph V) (v : V) :
    D.reverse.reachableFinset v = D.invReachableFinset v := by
  ext u
  simp only [mem_reachableFinset_iff, mem_invReachableFinset_iff, Digraph.transGen_reverse_iff]

/-- The inverse reachable finset of `v` in `D.reverse` equals `D.reachableFinset v`. -/
theorem invReachableFinset_reverse (D : Digraph V) (v : V) :
    D.reverse.invReachableFinset v = D.reachableFinset v := by
  ext u
  simp only [mem_invReachableFinset_iff, mem_reachableFinset_iff, Digraph.transGen_reverse_iff]

/-- In an acyclic digraph, `u ∈ D.reachableFinset v` iff `Relation.TransGen D.Adj v u`. -/
theorem mem_reachableFinset_iff_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) {v u : V} :
    u ∈ D.reachableFinset v ↔ Relation.TransGen D.Adj v u := by
  rw [mem_reachableFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hD.ne_of_transGen h).symm, h⟩⟩

/-- In an acyclic digraph, `u ∈ D.invReachableFinset v` iff `Relation.TransGen D.Adj u v`. -/
theorem mem_invReachableFinset_iff_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) {v u : V} :
    u ∈ D.invReachableFinset v ↔ Relation.TransGen D.Adj u v := by
  rw [mem_invReachableFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hD.ne_of_transGen h, h⟩⟩

/-- In a finite acyclic digraph `D`, `|D.reachableFinset v| + |D.invReachableFinset v| + 1 ≤ |V|`
for every vertex `v : V`. -/
theorem card_reachableFinset_add_invReachableFinset_add_one_le {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) :
    (D.reachableFinset v).card + (D.invReachableFinset v).card + 1 ≤ Fintype.card V := by
  classical
  have hdisj : Disjoint (D.reachableFinset v) (D.invReachableFinset v) :=
    disjoint_reachableFinset_invReachableFinset hD v
  have hvNotMem : v ∉ D.reachableFinset v ∪ D.invReachableFinset v := by
    simp only [Finset.mem_union, mem_reachableFinset_iff, mem_invReachableFinset_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h rfl
  have hcard :
      (insert v (D.reachableFinset v ∪ D.invReachableFinset v)).card =
        (D.reachableFinset v).card + (D.invReachableFinset v).card + 1 := by
    rw [Finset.card_insert_of_notMem hvNotMem, Finset.card_union_of_disjoint hdisj]
  calc
    (D.reachableFinset v).card + (D.invReachableFinset v).card + 1
        = (insert v (D.reachableFinset v ∪ D.invReachableFinset v)).card := hcard.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

end ReachableFinsets

section ReachabilityPosetSection

/-- The partially ordered set induced by an acyclic digraph `D` on `V`, where `a ≤ b` holds
precisely when `b` is reachable from `a` along zero or more directed arcs of `D`. -/
@[ext]
structure ReachabilityPoset {V : Type u} (D : Digraph V) (hD : D.IsAcyclic) where
  /-- The underlying vertex in `V`. -/
  val : V

/-- Canonical bijection between `Digraph.ReachabilityPoset D hD` and `V`. -/
def ReachabilityPoset.toEquiv {V : Type u} {D : Digraph V} (hD : D.IsAcyclic) :
    D.ReachabilityPoset hD ≃ V where
  toFun := ReachabilityPoset.val
  invFun := ReachabilityPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Digraph.ReachabilityPoset.toEquiv`. -/
lemma ReachabilityPoset.toEquiv_apply {V : Type u} {D : Digraph V} {hD : D.IsAcyclic}
    (a : D.ReachabilityPoset hD) :
    ReachabilityPoset.toEquiv hD a = a.val := rfl

/-- Evaluation of `(ReachabilityPoset.toEquiv hD).symm` on a vertex `v : V`. -/
@[simp, grind =] lemma ReachabilityPoset.toEquiv_symm_apply {V : Type u} {D : Digraph V}
    {hD : D.IsAcyclic} (v : V) :
    (ReachabilityPoset.toEquiv (D := D) hD).symm v = ⟨v⟩ := rfl

/-- Finiteness of `Digraph.ReachabilityPoset D hD` transported from `V`. -/
instance instFiniteReachabilityPoset {V : Type u} [Finite V] (D : Digraph V)
    (hD : D.IsAcyclic) :
    Finite (D.ReachabilityPoset hD) :=
  Finite.of_equiv V (ReachabilityPoset.toEquiv (D := D) hD).symm

/-- Finite enumeration of `Digraph.ReachabilityPoset D hD` transported from `V`. -/
instance instFintypeReachabilityPoset {V : Type u} [Fintype V] (D : Digraph V)
    (hD : D.IsAcyclic) :
    Fintype (D.ReachabilityPoset hD) :=
  Fintype.ofEquiv V (ReachabilityPoset.toEquiv (D := D) hD).symm

/-- Decidable equality on `Digraph.ReachabilityPoset D hD`. -/
instance instDecidableEqReachabilityPoset {V : Type u} [DecidableEq V] (D : Digraph V)
    (hD : D.IsAcyclic) :
    DecidableEq (D.ReachabilityPoset hD) :=
  (ReachabilityPoset.toEquiv (D := D) hD).decidableEq

/-- The cardinality of `Digraph.ReachabilityPoset D hD` equals `Fintype.card V`. -/
@[simp] theorem card_reachabilityPoset {V : Type u} [Fintype V] (D : Digraph V)
    (hD : D.IsAcyclic) :
    Fintype.card (D.ReachabilityPoset hD) = Fintype.card V :=
  Fintype.card_congr (ReachabilityPoset.toEquiv (D := D) hD)

/-- Partial order instance on `Digraph.ReachabilityPoset D hD` given by directed reachability
`Relation.ReflTransGen D.Adj`. -/
instance instPartialOrderReachabilityPoset {V : Type u} (D : Digraph V)
    (hD : D.IsAcyclic) :
    PartialOrder (D.ReachabilityPoset hD) where
  le a b := Relation.ReflTransGen D.Adj a.val b.val
  le_refl a := hD.isPartialOrder_reflTransGen.refl a.val
  le_trans a b c hab hbc := hD.isPartialOrder_reflTransGen.trans a.val b.val c.val hab hbc
  le_antisymm a b hab hba :=
    ReachabilityPoset.ext (hD.isPartialOrder_reflTransGen.antisymm a.val b.val hab hba)

/-- Characterization of `≤` in `Digraph.ReachabilityPoset D hD` as zero-or-more-step reachability in
`D`. -/
@[simp, grind =] theorem ReachabilityPoset.le_iff {V : Type u} {D : Digraph V}
    {hD : D.IsAcyclic} {a b : D.ReachabilityPoset hD} :
    a ≤ b ↔ Relation.ReflTransGen D.Adj a.val b.val := Iff.rfl

/-- Characterization of `<` in `Digraph.ReachabilityPoset D hD` as positive-length reachability in
`D`. -/
@[simp, grind =] theorem ReachabilityPoset.lt_iff {V : Type u} {D : Digraph V}
    {hD : D.IsAcyclic} {a b : D.ReachabilityPoset hD} :
    a < b ↔ Relation.TransGen D.Adj a.val b.val := by
  rw [lt_iff_le_not_ge, ReachabilityPoset.le_iff, ReachabilityPoset.le_iff]
  constructor
  · rintro ⟨hab, hba⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with heq | htr
    · exact (hba (heq ▸ Relation.ReflTransGen.refl)).elim
    · exact htr
  · intro hab
    refine ⟨hab.to_reflTransGen, fun hba ↦ ?_⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with heq | hba'
    · exact hD a.val (heq ▸ hab)
    · exact hD a.val (hab.trans hba')

end ReachabilityPosetSection

section IncomparablePairs

/-- The finset of pairs `(u, v)` with `u < v` that are incomparable under directed reachability
in `D`. -/
noncomputable def incompPairSet {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ ¬ Relation.TransGen D.Adj p.1 p.2 ∧ ¬ Relation.TransGen D.Adj p.2 p.1

/-- Definitional characterization of `Digraph.incompPairSet`. -/
lemma incompPairSet_def {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V) :
    D.incompPairSet =
      @Finset.filter (V × V)
        (fun p ↦ p.1 < p.2 ∧ ¬ Relation.TransGen D.Adj p.1 p.2 ∧
          ¬ Relation.TransGen D.Adj p.2 p.1)
        (Classical.decPred _) Finset.univ := by
  classical
  ext p
  simp [incompPairSet]

/-- Membership characterization for `Digraph.incompPairSet`. -/
@[simp, grind =] theorem mem_incompPairSet_iff {V : Type u} [Fintype V] [LinearOrder V]
    {D : Digraph V} {p : V × V} :
    p ∈ D.incompPairSet ↔
      p.1 < p.2 ∧ ¬ Relation.TransGen D.Adj p.1 p.2 ∧ ¬ Relation.TransGen D.Adj p.2 p.1 := by
  classical
  simp [incompPairSet]

/-- Characterization of `(u, v) ∈ D.incompPairSet` directly via incomparability in
`D.ReachabilityPoset hD`. -/
theorem mem_incompPairSet_iff_not_le {V : Type u} [Fintype V] [LinearOrder V]
    {D : Digraph V} (hD : D.IsAcyclic) {u v : V} :
    (u, v) ∈ D.incompPairSet ↔
      u < v ∧ ¬ (⟨u⟩ : D.ReachabilityPoset hD) ≤ ⟨v⟩ ∧
        ¬ (⟨v⟩ : D.ReachabilityPoset hD) ≤ ⟨u⟩ := by
  rw [mem_incompPairSet_iff]
  refine and_congr_right fun huv ↦ ?_
  have hne : u ≠ v := huv.ne
  simp only [ReachabilityPoset.le_iff, Relation.reflTransGen_iff_eq_or_transGen,
    hne, hne.symm, false_or]

/-- `D.incompPairSet` is nonempty if and only if `D.ReachabilityPoset hD` is not a total order. -/
theorem card_incompPairSet_pos_iff_not_total {V : Type u} [Fintype V] [LinearOrder V]
    {D : Digraph V} (hD : D.IsAcyclic) :
    0 < D.incompPairSet.card ↔
      ¬ Std.Total ((· ≤ ·) : D.ReachabilityPoset hD → D.ReachabilityPoset hD → Prop) := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩ htot
    rw [mem_incompPairSet_iff_not_le hD] at huv
    rcases htot.total ⟨u⟩ ⟨v⟩ with hle | hle
    · exact huv.2.1 hle
    · exact huv.2.2 hle
  · intro hnot
    by_contra hemp
    apply hnot
    refine ⟨fun a b ↦ ?_⟩
    rcases le_total a.val b.val with hab | hba
    · rcases eq_or_lt_of_le hab with heq | hlt
      · exact .inl (le_of_eq (ReachabilityPoset.ext heq))
      · by_contra hcomp
        rcases not_or.mp hcomp with ⟨_, _⟩
        have ha : (⟨a.val⟩ : D.ReachabilityPoset hD) = a := rfl
        have hb : (⟨b.val⟩ : D.ReachabilityPoset hD) = b := rfl
        exact hemp ⟨(a.val, b.val), (mem_incompPairSet_iff_not_le hD).mpr
          ⟨hlt, by rwa [ha, hb], by rwa [ha, hb]⟩⟩
    · rcases eq_or_lt_of_le hba with heq | hlt
      · exact .inr (le_of_eq (ReachabilityPoset.ext heq))
      · by_contra hcomp
        rcases not_or.mp hcomp with ⟨_, _⟩
        have ha : (⟨a.val⟩ : D.ReachabilityPoset hD) = a := rfl
        have hb : (⟨b.val⟩ : D.ReachabilityPoset hD) = b := rfl
        exact hemp ⟨(b.val, a.val), (mem_incompPairSet_iff_not_le hD).mpr
          ⟨hlt, by rwa [ha, hb], by rwa [ha, hb]⟩⟩

end IncomparablePairs

section Witnesses

private def witnessVDigraph : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ (v = 1 ∨ v = 2)

@[simp] private theorem witnessVDigraph_adj (u v : Fin 3) :
    witnessVDigraph.Adj u v ↔ u = 0 ∧ (v = 1 ∨ v = 2) := .rfl

private theorem transGen_witnessVDigraph {u v : Fin 3} :
    Relation.TransGen witnessVDigraph.Adj u v ↔ witnessVDigraph.Adj u v := by
  refine ⟨fun h ↦ ?_, Relation.TransGen.single⟩
  induction h with
  | single hadj => exact hadj
  | @tail w z _ hwz ih =>
    rcases ih with ⟨_, rfl | rfl⟩ <;> rcases hwz with ⟨h0, _⟩ <;> exact absurd h0 (by decide)

private def witnessPathDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

@[simp] private theorem witnessPathDigraph_adj (u v : Fin 3) :
    witnessPathDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := .rfl

private theorem transGen_witnessPathDigraph {u v : Fin 3} :
    Relation.TransGen witnessPathDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := by
  constructor
  · intro h
    induction h with
    | single hadj =>
      rcases hadj with h01 | h12
      · exact .inl h01
      · exact .inr (.inl h12)
    | @tail w z _ hwz ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hwz with ⟨h0, h1⟩ | ⟨h1, h2⟩
      all_goals first
        | exact absurd h0 (by decide)
        | exact absurd h1 (by decide)
        | exact .inr (.inr ⟨rfl, h2⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Relation.TransGen.single (.inl ⟨rfl, rfl⟩)
    · exact Relation.TransGen.single (.inr ⟨rfl, rfl⟩)
    · exact (Relation.TransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)

/-- Concrete reachability-poset witness on `Fin 3` for the acyclic digraph with arcs `0 → 1` and
`0 → 2`, where `1` and `2` are incomparable in `D.ReachabilityPoset`. -/
theorem reachabilityPoset_fin_three_witness :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩
    ∃ hD : D.IsAcyclic,
      Fintype.card (D.ReachabilityPoset hD) = 3 ∧
      (⟨0⟩ : D.ReachabilityPoset hD) ≤ ⟨1⟩ ∧
      (⟨0⟩ : D.ReachabilityPoset hD) ≤ ⟨2⟩ ∧
      ¬ (⟨1⟩ : D.ReachabilityPoset hD) ≤ ⟨2⟩ ∧
      ¬ (⟨2⟩ : D.ReachabilityPoset hD) ≤ ⟨1⟩ ∧
      D.incompPairSet = {(1, 2)} := by
  change ∃ hD : witnessVDigraph.IsAcyclic,
    Fintype.card (witnessVDigraph.ReachabilityPoset hD) = 3 ∧
    (⟨0⟩ : witnessVDigraph.ReachabilityPoset hD) ≤ ⟨1⟩ ∧
    (⟨0⟩ : witnessVDigraph.ReachabilityPoset hD) ≤ ⟨2⟩ ∧
    ¬ (⟨1⟩ : witnessVDigraph.ReachabilityPoset hD) ≤ ⟨2⟩ ∧
    ¬ (⟨2⟩ : witnessVDigraph.ReachabilityPoset hD) ≤ ⟨1⟩ ∧
    witnessVDigraph.incompPairSet = {(1, 2)}
  have hD : witnessVDigraph.IsAcyclic := by
    intro v hv
    rw [transGen_witnessVDigraph, witnessVDigraph_adj] at hv
    rcases hv with ⟨rfl, h | h⟩ <;> exact absurd h (by decide)
  refine ⟨hD, card_reachabilityPoset witnessVDigraph hD,
    ReachabilityPoset.le_iff.mpr (.single ⟨rfl, .inl rfl⟩),
    ReachabilityPoset.le_iff.mpr (.single ⟨rfl, .inr rfl⟩), ?_, ?_, ?_⟩
  · rw [ReachabilityPoset.le_iff, Relation.reflTransGen_iff_eq_or_transGen,
      transGen_witnessVDigraph, witnessVDigraph_adj]
    intro h
    rcases h with h | ⟨h, _⟩ <;> simp at h
  · rw [ReachabilityPoset.le_iff, Relation.reflTransGen_iff_eq_or_transGen,
      transGen_witnessVDigraph, witnessVDigraph_adj]
    intro h
    rcases h with h | ⟨h, _⟩ <;> simp at h
  · ext ⟨u, v⟩
    simp only [mem_incompPairSet_iff, transGen_witnessVDigraph, witnessVDigraph_adj,
      Finset.mem_singleton, Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide

/-- Concrete reachable and inverse-reachable finset witness on `Fin 3` for the chain digraph
`0 → 1 → 2`. -/
theorem reachableFinset_fin_three_witness :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    ∃ _hD : D.IsAcyclic,
      D.reachableFinset 1 = {2} ∧
      D.invReachableFinset 1 = {0} ∧
      (D.reachableFinset 1).card + (D.invReachableFinset 1).card + 1 = Fintype.card (Fin 3) := by
  change ∃ hD : witnessPathDigraph.IsAcyclic,
    witnessPathDigraph.reachableFinset 1 = {2} ∧
    witnessPathDigraph.invReachableFinset 1 = {0} ∧
    (witnessPathDigraph.reachableFinset 1).card +
      (witnessPathDigraph.invReachableFinset 1).card + 1 = Fintype.card (Fin 3)
  have hD : witnessPathDigraph.IsAcyclic := by
    intro v hv
    rw [transGen_witnessPathDigraph] at hv
    rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  have hR : witnessPathDigraph.reachableFinset 1 = {2} := by
    ext u
    simp only [mem_reachableFinset_iff, transGen_witnessPathDigraph, Finset.mem_singleton]
    fin_cases u <;> decide
  have hI : witnessPathDigraph.invReachableFinset 1 = {0} := by
    ext u
    simp only [mem_invReachableFinset_iff, transGen_witnessPathDigraph, Finset.mem_singleton]
    fin_cases u <;> decide
  refine ⟨hD, hR, hI, ?_⟩
  rw [hR, hI]
  decide

end Witnesses

end Digraph
