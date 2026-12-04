module

public import PaperLib.Combinatorics.PlanarExtremal.GadgetExpansion
public import PaperLib.Combinatorics.PlanarExtremal.PlanarTuran

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Gadget Substitution into Plane Graphs of Degrees `2` and `3`

Formalizes **heterogeneous and uniform gadget substitution** (`SimpleGraph.gadgetSubstitute`) into
a finite plane graph whose vertices have degree `2` or `3`: starting from the expanded plane graph
`SimpleGraph.gadgetExpGraph` and outer-face port data `SimpleGraph.OuterFacePorts` from
`PaperLib.Combinatorics.PlanarExtremal.GadgetExpansion`, paired port vertices of adjacent
gadgets are identified via `SimpleGraph.gadgetSubSetoid` to form `SimpleGraph.GadgetSubVert` and
`SimpleGraph.gadgetSubstitute`.

Planarity is transferred purely combinatorially by realizing `SimpleGraph.gadgetSubstitute` as a
connected quotient (hence a minor) of `SimpleGraph.gadgetExpGraph`, yielding `IsMapPlanar`,
`IsWagnerPlanar`, and `IsTopologicallyPlanar`. Exact heterogeneous and uniform vertex/edge counts
and cycle-length exclusion are then established.

## Main declarations

* `SimpleGraph.gadgetSubSetoid`, `SimpleGraph.GadgetSubVert`, `SimpleGraph.gadgetSubstitute`,
  `SimpleGraph.gadgetSubstitute_eq_quotientGraph`,
  `SimpleGraph.isConnectedSetoid_gadgetSubSetoid`,
  `SimpleGraph.isMinor_gadgetSubstitute_gadgetExpGraph`:
  port-identification quotient construction and minor realization.
* `SimpleGraph.isMapPlanar_gadgetSubstitute`, `SimpleGraph.isWagnerPlanar_gadgetSubstitute`,
  `SimpleGraph.isTopologicallyPlanar_gadgetSubstitute`:
  planarity transfer to map, Wagner, and topological planarity.
* `SimpleGraph.card_gadgetSubVert_add_edgeSet`, `SimpleGraph.ncard_edgeSet_gadgetSubstitute`,
  `SimpleGraph.ncard_edgeSet_gadgetSubstitute_uniform`,
  `SimpleGraph.ncard_edgeSet_gadgetSubstitute_uniform_add`,
  `SimpleGraph.card_gadgetSubVert_uniform_real`,
  `SimpleGraph.card_gadgetSubVert_uniform_real_sub`:
  exact heterogeneous and uniform vertex and edge count formulas.
* `SimpleGraph.not_hasCycleOfLength_gadgetSubstitute`,
  `SimpleGraph.cycleGraph_free_gadgetSubstitute`,
  `SimpleGraph.exists_gadgetSubstitute_heterogeneous`,
  `SimpleGraph.exists_gadgetSubstitute_uniform`:
  cycle-length exclusion and end-to-end heterogeneous/uniform planar gadget-substitution theorems.
-/

public section

namespace SimpleGraph

section SubstitutedGraph

variable {V : Type*} {G : SimpleGraph V} {P : PlanarRotation G}
variable {W : V → Type*} {B : ∀ v : V, SimpleGraph (W v)} {PB : ∀ v : V, PlanarRotation (B v)}

/-- Equivalence relation on `Σ v : V, W v` identifying paired port vertices
`⟨d.fst, (O.port d).fst⟩` and `⟨d.snd, (O.port d.symm).fst⟩` across every dart `d` of `G`. -/
@[expose]
def gadgetSubSetoid (O : OuterFacePorts G P W B PB) : Setoid (Σ v : V, W v) where
  r p q := p = q ∨ ∃ d : G.Dart, p = ⟨d.fst, (O.port d).fst⟩ ∧ q = ⟨d.snd, (O.port d.symm).fst⟩
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
    · rcases h with rfl | ⟨d, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨d.symm, rfl, by
          have hss : d.symm.symm = d := Dart.symm_symm d
          exact congrArg (fun e : G.Dart ↦ (⟨e.fst, (O.port e).fst⟩ : Σ v : V, W v)) hss.symm⟩
    · rcases h₁ with rfl | ⟨d₁, rfl, rfl⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨d₂, hmid, rfl⟩
        · exact Or.inr ⟨d₁, rfl, rfl⟩
        · have hd : d₁.symm = d₂ := O.port_fst_inj hmid
          subst hd
          have hss : d₁.symm.symm = d₁ := Dart.symm_symm d₁
          exact Or.inl (congrArg (fun e : G.Dart ↦ (⟨e.fst, (O.port e).fst⟩ : Σ v : V, W v))
            hss.symm)

/-- Unfolding characterization of `SimpleGraph.gadgetSubSetoid`. -/
@[simp]
theorem gadgetSubSetoid_rel (O : OuterFacePorts G P W B PB) (p q : Σ v : V, W v) :
    (gadgetSubSetoid O).r p q ↔
      p = q ∨ ∃ d : G.Dart, p = ⟨d.fst, (O.port d).fst⟩ ∧ q = ⟨d.snd, (O.port d.symm).fst⟩ :=
  Iff.rfl

/-- Vertex type of the gadget-substituted graph: the quotient of `Σ v : V, W v` identifying paired
port vertices along edges of `G`. -/
abbrev GadgetSubVert (O : OuterFacePorts G P W B PB) : Type _ :=
  Quotient (gadgetSubSetoid O)

/-- Equality characterization for quotient vertices in `SimpleGraph.GadgetSubVert`. -/
@[simp]
theorem gadgetSubVert_mk_eq_iff (O : OuterFacePorts G P W B PB) (p q : Σ v : V, W v) :
    (Quotient.mk (gadgetSubSetoid O) p : GadgetSubVert O) = Quotient.mk (gadgetSubSetoid O) q ↔
      p = q ∨ ∃ d : G.Dart, p = ⟨d.fst, (O.port d).fst⟩ ∧ q = ⟨d.snd, (O.port d.symm).fst⟩ :=
  Quotient.eq

/-- Within any single gadget `B v`, the map `x ↦ ⟦⟨v, x⟩⟧` into `GadgetSubVert O` is injective. -/
theorem gadgetSubVert_mk_inj_same (O : OuterFacePorts G P W B PB) (v : V) {x y : W v}
    (h : (Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ : GadgetSubVert O) =
      Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩) : x = y := by
  rcases (gadgetSubVert_mk_eq_iff O _ _).mp h with heq | ⟨d, h1, h2⟩
  · exact eq_of_heq (Sigma.ext_iff.mp heq).2
  · exfalso
    exact d.adj.ne ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))

/-- The gadget-substituted graph $G'$ on `SimpleGraph.GadgetSubVert O`: two distinct quotient
vertices are adjacent if and only if they have representatives adjacent inside some gadget
`B v`. -/
@[expose]
def gadgetSubstitute (O : OuterFacePorts G P W B PB) : SimpleGraph (GadgetSubVert O) where
  Adj q₁ q₂ :=
    q₁ ≠ q₂ ∧ ∃ (v : V) (x y : W v),
      Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ = q₁ ∧
      Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ ∧
      (B v).Adj x y
  symm := ⟨fun _ _ ⟨hne, v, x, y, hx, hy, hxy⟩ ↦ ⟨hne.symm, v, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional adjacency characterization for `SimpleGraph.gadgetSubstitute`. -/
@[simp, grind =]
theorem gadgetSubstitute_adj (O : OuterFacePorts G P W B PB) (q₁ q₂ : GadgetSubVert O) :
    (gadgetSubstitute O).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ (v : V) (x y : W v),
        Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ = q₁ ∧
        Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ ∧
        (B v).Adj x y :=
  Iff.rfl

/-- `SimpleGraph.gadgetSubstitute O` coincides with the quotient graph of
`SimpleGraph.gadgetExpGraph O` by `SimpleGraph.gadgetSubSetoid O`. -/
theorem gadgetSubstitute_eq_quotientGraph (O : OuterFacePorts G P W B PB) :
    gadgetSubstitute O = (gadgetExpGraph O).quotientGraph (gadgetSubSetoid O) := by
  ext q₁ q₂
  rw [gadgetSubstitute_adj, quotientGraph_adj_iff]
  constructor
  · rintro ⟨hne, v, x, y, hx, hy, hxy⟩
    exact ⟨hne, ⟨v, x⟩, ⟨v, y⟩, (gadgetExpGraph_adj_mk_same O v x y).mpr hxy, hx, hy⟩
  · rintro ⟨hne, p, q, hpq, hp, hq⟩
    rcases (gadgetExpGraph_adj O p q).mp hpq with ⟨v, x, y, rfl, rfl, hxy⟩ | ⟨d, rfl, rfl⟩
    · exact ⟨hne, v, x, y, hp, hq, hxy⟩
    · exfalso; apply hne; rw [← hp, ← hq]; exact Quotient.sound (Or.inr ⟨d, rfl, rfl⟩)

/-- Every equivalence class of `SimpleGraph.gadgetSubSetoid O` induces a connected subgraph of
`SimpleGraph.gadgetExpGraph O` (either a singleton or a connector edge). -/
theorem isConnectedSetoid_gadgetSubSetoid (O : OuterFacePorts G P W B PB) :
    (gadgetExpGraph O).IsConnectedSetoid (gadgetSubSetoid O) := by
  rw [isConnectedSetoid_iff]
  intro p
  have _ : Nonempty {x : Σ v : V, W v | (gadgetSubSetoid O).r x p} := ⟨⟨p, Or.inl rfl⟩⟩
  refine Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  have hreach_p : ∀ (z : Σ v : V, W v) (hz : (gadgetSubSetoid O).r z p),
      ((gadgetExpGraph O).induce {x | (gadgetSubSetoid O).r x p}).Reachable
        ⟨z, hz⟩ ⟨p, Or.inl rfl⟩ := by
    intro z hz
    rcases hz with rfl | ⟨d, hz1, hp1⟩
    · exact Reachable.refl _
    · refine Adj.reachable ?_
      change (gadgetExpGraph O).Adj z p
      rw [hz1, hp1]; exact gadgetExpGraph_adj_port O d
  exact (hreach_p x hx).trans (hreach_p y hy).symm

/-- The gadget-substituted graph `SimpleGraph.gadgetSubstitute O` is a minor of the expanded
graph `SimpleGraph.gadgetExpGraph O`. -/
theorem isMinor_gadgetSubstitute_gadgetExpGraph (O : OuterFacePorts G P W B PB) :
    IsMinor (gadgetSubstitute O) (gadgetExpGraph O) := by
  rw [gadgetSubstitute_eq_quotientGraph O]
  exact (isConnectedSetoid_gadgetSubSetoid O).isMinor_quotientGraph

/-- The gadget-substituted graph `SimpleGraph.gadgetSubstitute O` is map-planar whenever `G` and
all gadgets `B v` are finite and connected. -/
theorem isMapPlanar_gadgetSubstitute [Finite V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB)
    (hG : G.Connected) (hB : ∀ v : V, (B v).Connected) :
    (gadgetSubstitute O).IsMapPlanar :=
  (isMapPlanar_gadgetExpGraph O hG hB).of_isMinor (isMinor_gadgetSubstitute_gadgetExpGraph O)

/-- The gadget-substituted graph `SimpleGraph.gadgetSubstitute O` is Wagner-planar whenever `G`
and all gadgets `B v` are finite and connected. -/
theorem isWagnerPlanar_gadgetSubstitute [Finite V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB)
    (hG : G.Connected) (hB : ∀ v : V, (B v).Connected) :
    (gadgetSubstitute O).IsWagnerPlanar :=
  (isMapPlanar_gadgetSubstitute O hG hB).isWagnerPlanar

/-- The gadget-substituted graph `SimpleGraph.gadgetSubstitute O` is topologically planar
whenever `G` and all gadgets `B v` are finite and connected. -/
theorem isTopologicallyPlanar_gadgetSubstitute [Finite V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB)
    (hG : G.Connected) (hB : ∀ v : V, (B v).Connected) :
    (gadgetSubstitute O).IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar _).mpr (isWagnerPlanar_gadgetSubstitute O hG hB)

/-- Every adjacent pair in `SimpleGraph.gadgetSubstitute O` arises from a unique gadget `v : V`
and a unique pair of adjacent vertices `x, y : W v`. -/
theorem gadgetSubstitute_adj_unique (O : OuterFacePorts G P W B PB)
    {v₁ v₂ : V} {x₁ y₁ : W v₁} {x₂ y₂ : W v₂}
    (hxy₁ : (B v₁).Adj x₁ y₁)
    (hx : (Quotient.mk (gadgetSubSetoid O) ⟨v₁, x₁⟩ : GadgetSubVert O) =
      Quotient.mk (gadgetSubSetoid O) ⟨v₂, x₂⟩)
    (hy : (Quotient.mk (gadgetSubSetoid O) ⟨v₁, y₁⟩ : GadgetSubVert O) =
      Quotient.mk (gadgetSubSetoid O) ⟨v₂, y₂⟩) :
    (⟨v₁, x₁⟩ : Σ v : V, W v) = ⟨v₂, x₂⟩ ∧ (⟨v₁, y₁⟩ : Σ v : V, W v) = ⟨v₂, y₂⟩ := by
  by_cases hv : v₁ = v₂
  · subst hv
    exact ⟨Sigma.ext rfl (heq_of_eq (gadgetSubVert_mk_inj_same O v₁ hx)),
      Sigma.ext rfl (heq_of_eq (gadgetSubVert_mk_inj_same O v₁ hy))⟩
  · exfalso
    rcases (gadgetSubVert_mk_eq_iff O _ _).mp hx with h | ⟨d₁, h1a, h1b⟩
    · exact hv (congrArg Sigma.fst h)
    rcases (gadgetSubVert_mk_eq_iff O _ _).mp hy with h | ⟨d₂, h2a, h2b⟩
    · exact hv (congrArg Sigma.fst h)
    have hd_eq : d₁ = d₂ := Dart.ext d₁ d₂ (Prod.ext
      ((congrArg Sigma.fst h1a).symm.trans (congrArg Sigma.fst h2a))
      ((congrArg Sigma.fst h1b).symm.trans (congrArg Sigma.fst h2b)))
    subst hd_eq
    exact hxy₁.ne (eq_of_heq (Sigma.ext_iff.mp (h1a.trans h2a.symm)).2)

end SubstitutedGraph

section Counting

variable {V : Type*} {G : SimpleGraph V} {P : PlanarRotation G}
variable {W : V → Type*} {B : ∀ v : V, SimpleGraph (W v)} {PB : ∀ v : V, PlanarRotation (B v)}

/-- Heterogeneous vertex-count identity: identifying the paired ports along each edge of `G`
reduces the total vertex count `∑ v, |W v|` by exactly `|E(G)|`. -/
theorem card_gadgetSubVert_add_edgeSet [Fintype V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB) :
    Nat.card (GadgetSubVert O) + G.edgeSet.ncard = ∑ v : V, Nat.card (W v) := by
  classical
  let _ : ∀ v, Fintype (W v) := fun v ↦ Fintype.ofFinite (W v)
  let _ : Fintype (GadgetSubVert O) := Fintype.ofFinite _
  let mkQ : (Σ v : V, W v) → GadgetSubVert O := Quotient.mk (gadgetSubSetoid O)
  let edgeToQ : G.edgeSet → GadgetSubVert O := fun e ↦
    Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then mkQ ⟨u, (O.port ⟨(u, v), h⟩).fst⟩ else
        mkQ ⟨(Quot.out e.1).1, (O.port ⟨Quot.out e.1, by
          have := e.2
          have hq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
          rw [← hq] at this
          exact G.mem_edgeSet.mp this⟩).fst⟩,
      fun u v ↦ by
        dsimp only
        by_cases h : G.Adj u v
        · rw [dite_eq_left h, dite_eq_left h.symm]
          exact Quotient.sound (Or.inr ⟨⟨(u, v), h⟩, rfl, rfl⟩)
        · have h' : ¬ G.Adj v u := fun hs ↦ h hs.symm
          rw [dite_eq_right h, dite_eq_right h']⟩ e.1
  have hedgeToQ_dart : ∀ d : G.Dart, edgeToQ ⟨s(d.fst, d.snd), d.adj⟩ =
      mkQ ⟨d.fst, (O.port d).fst⟩ := fun d ↦ by
    dsimp only [edgeToQ]; exact dite_eq_left d.adj
  have hedgeToQ_inj : Function.Injective edgeToQ := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    obtain ⟨u₁, v₁⟩ := e₁; obtain ⟨u₂, v₂⟩ := e₂
    let d₁ : G.Dart := ⟨(u₁, v₁), G.mem_edgeSet.mp he₁⟩
    let d₂ : G.Dart := ⟨(u₂, v₂), G.mem_edgeSet.mp he₂⟩
    have hq : mkQ ⟨d₁.fst, (O.port d₁).fst⟩ = mkQ ⟨d₂.fst, (O.port d₂).fst⟩ :=
      (hedgeToQ_dart d₁).symm.trans (h.trans (hedgeToQ_dart d₂))
    apply Subtype.ext
    rcases (gadgetSubVert_mk_eq_iff O _ _).mp hq with heq | ⟨d, h1, h2⟩
    · rcases Prod.ext_iff.mp (congrArg Dart.toProd (O.port_fst_inj heq)) with ⟨hu, hv⟩
      subst hu; subst hv; rfl
    · have hd1 : d₁ = d := O.port_fst_inj h1
      have h2' : (⟨d.symm.fst, (O.port d.symm).fst⟩ : Σ v : V, W v) =
          ⟨d₂.fst, (O.port d₂).fst⟩ := h2.symm
      have hd2 : d₂ = d.symm := (O.port_fst_inj h2').symm
      have hu1 : u₁ = d.fst := congrArg (fun x : G.Dart ↦ x.fst) hd1
      have hv1 : v₁ = d.snd := congrArg (fun x : G.Dart ↦ x.snd) hd1
      have hu2 : u₂ = d.snd := congrArg (fun x : G.Dart ↦ x.fst) hd2
      have hv2 : v₂ = d.fst := congrArg (fun x : G.Dart ↦ x.snd) hd2
      change s(u₁, v₁) = s(u₂, v₂); rw [hu1, hv1, hu2, hv2]; exact Sym2.eq_swap
  have hfiber_card : ∀ q : GadgetSubVert O,
      (Finset.univ.filter fun p : Σ v : V, W v ↦ mkQ p = q).card =
        1 + if q ∈ Set.range edgeToQ then 1 else 0 := by
    intro q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    by_cases hmem : mkQ p ∈ Set.range edgeToQ
    · rw [ite_eq_left hmem]
      obtain ⟨⟨e, he⟩, hqe⟩ := hmem
      obtain ⟨u, v⟩ := e
      let d : G.Dart := ⟨(u, v), G.mem_edgeSet.mp he⟩
      have hqd : mkQ ⟨d.fst, (O.port d).fst⟩ = mkQ p := (hedgeToQ_dart d).symm.trans hqe
      have hpair : (Finset.univ.filter fun x : Σ v : V, W v ↦ mkQ x = mkQ p) =
          {⟨d.fst, (O.port d).fst⟩, ⟨d.snd, (O.port d.symm).fst⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hqd, gadgetSubVert_mk_eq_iff]
        constructor
        · rintro (rfl | ⟨d', hx, hd'⟩)
          · exact Or.inl rfl
          · have hd's : (⟨d'.symm.fst, (O.port d'.symm).fst⟩ : Σ v : V, W v) =
                ⟨d.fst, (O.port d).fst⟩ := hd'.symm
            have hdd : d'.symm = d := O.port_fst_inj hd's
            have hd'eq : d' = d.symm := by rw [← hdd, Dart.symm_symm]
            subst hd'eq; exact Or.inr hx
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨d.symm, rfl, by
              have hss : d.symm.symm = d := Dart.symm_symm d
              exact congrArg (fun e : G.Dart ↦ (⟨e.fst, (O.port e).fst⟩ : Σ v : V, W v)) hss.symm⟩
      rw [hpair, Finset.card_pair]
      exact fun heq ↦ d.adj.ne (congrArg Sigma.fst heq)
    · rw [ite_eq_right hmem]
      have hsing : (Finset.univ.filter fun x : Σ v : V, W v ↦ mkQ x = mkQ p) = {p} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [gadgetSubVert_mk_eq_iff]
        constructor
        · rintro (rfl | ⟨d, rfl, hp⟩)
          · rfl
          · exfalso; apply hmem
            refine ⟨⟨s(d.fst, d.snd), d.adj⟩, ?_⟩
            rw [hedgeToQ_dart d, hp]; exact Quotient.sound (Or.inr ⟨d, rfl, rfl⟩)
        · rintro rfl; exact Or.inl rfl
      rw [hsing, Finset.card_singleton]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := mkQ) (s := (Finset.univ : Finset (Σ v : V, W v)))
    (t := (Finset.univ : Finset (GadgetSubVert O))) (fun _ _ ↦ Finset.mem_univ _)
  have hsum' : Fintype.card (Σ v : V, W v) =
      ∑ q : GadgetSubVert O, (1 + if q ∈ Set.range edgeToQ then 1 else 0) := by
    simpa only [Finset.card_univ, hfiber_card] using hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_boole] at hsum'
  have hrange_card : (Finset.univ.filter fun q : GadgetSubVert O ↦ q ∈ Set.range edgeToQ).card =
      G.edgeSet.ncard := by
    have h1 : (Finset.univ.filter fun q : GadgetSubVert O ↦ q ∈ Set.range edgeToQ).card =
        Nat.card (Set.range edgeToQ) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [h1, Nat.card_range_of_injective hedgeToQ_inj, Set.ncard_def, Nat.card_coe_set_eq]; rfl
  rw [hrange_card, Fintype.card_sigma] at hsum'
  rw [Nat.card_eq_fintype_card]
  have hW : ∑ v : V, Fintype.card (W v) = ∑ v : V, Nat.card (W v) :=
    Finset.sum_congr rfl fun v _ ↦ (Nat.card_eq_fintype_card).symm
  rw [← hW]
  exact hsum'.symm

/-- Heterogeneous edge-count identity: no edges are lost or merged under gadget substitution, so
`|E(G')| = ∑ v, |E(B v)|`. -/
theorem ncard_edgeSet_gadgetSubstitute [Fintype V] [∀ v, Finite (W v)]
    (O : OuterFacePorts G P W B PB) :
    (gadgetSubstitute O).edgeSet.ncard = ∑ v : V, (B v).edgeSet.ncard := by
  classical
  let _ : ∀ v, Fintype (W v) := fun v ↦ Fintype.ofFinite (W v)
  let _ : ∀ v, Fintype (B v).edgeSet := fun v ↦ Fintype.ofFinite _
  let _ : Fintype (gadgetSubstitute O).edgeSet := Fintype.ofFinite _
  let mkQ : (Σ v : V, W v) → GadgetSubVert O := Quotient.mk (gadgetSubSetoid O)
  let f : (Σ v : V, (B v).edgeSet) → (gadgetSubstitute O).edgeSet := fun ⟨v, ⟨e, he⟩⟩ ↦
    ⟨e.map (fun x ↦ mkQ ⟨v, x⟩), by
      obtain ⟨x, y⟩ := e
      have hadj : (B v).Adj x y := (B v).mem_edgeSet.mp he
      change (gadgetSubstitute O).Adj (mkQ ⟨v, x⟩) (mkQ ⟨v, y⟩)
      exact ⟨fun heq ↦ hadj.ne (gadgetSubVert_mk_inj_same O v heq), v, x, y, rfl, rfl, hadj⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v₁, ⟨e₁, he₁⟩⟩ ⟨v₂, ⟨e₂, he₂⟩⟩ heq
      obtain ⟨x₁, y₁⟩ := e₁; obtain ⟨x₂, y₂⟩ := e₂
      have hadj₁ : (B v₁).Adj x₁ y₁ := (B v₁).mem_edgeSet.mp he₁
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨h1, h2⟩ := gadgetSubstitute_adj_unique O hadj₁ hx hy
        have hv : v₁ = v₂ := congrArg Sigma.fst h1; subst hv
        have hx' : x₁ = x₂ := eq_of_heq (Sigma.ext_iff.mp h1).2
        have hy' : y₁ = y₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
        subst hx'; subst hy'; rfl
      · obtain ⟨h1, h2⟩ := gadgetSubstitute_adj_unique O hadj₁ hx hy
        have hv : v₁ = v₂ := congrArg Sigma.fst h1; subst hv
        have hx' : x₁ = y₂ := eq_of_heq (Sigma.ext_iff.mp h1).2
        have hy' : y₁ = x₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
        subst hx'; subst hy'
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap))
    · rintro ⟨e, he⟩
      obtain ⟨q₁, q₂⟩ := e
      obtain ⟨_, v, x, y, rfl, rfl, hadj⟩ := (gadgetSubstitute_adj O q₁ q₂).mp
        ((gadgetSubstitute O).mem_edgeSet.mp he)
      exact ⟨⟨v, ⟨s(x, y), hadj⟩⟩, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_sigma] at hcard
  rw [← hcard]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]

/-- Uniform edge-count formula: when every vertex `v : V` uses the same gadget `B₀` on `W₀`,
`|E(G')| = |V| * |E(B₀)|`. -/
theorem ncard_edgeSet_gadgetSubstitute_uniform [Finite V] {W₀ : Type*} [Finite W₀]
    {B₀ : SimpleGraph W₀} {PB₀ : PlanarRotation B₀}
    (O : OuterFacePorts G P (fun _ ↦ W₀) (fun _ ↦ B₀) (fun _ ↦ PB₀)) :
    (gadgetSubstitute O).edgeSet.ncard = Nat.card V * B₀.edgeSet.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [ncard_edgeSet_gadgetSubstitute O, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- Uniform edge-count formula in terms of degree-`2` and degree-`3` vertex counts
`n₂ = |{v | G.degree v = 2}|` and `n₃ = |{v | G.degree v = 3}|`. -/
theorem ncard_edgeSet_gadgetSubstitute_uniform_add [Fintype V] [DecidableRel G.Adj]
    {W₀ : Type*} [Finite W₀] {B₀ : SimpleGraph W₀} {PB₀ : PlanarRotation B₀}
    (O : OuterFacePorts G P (fun _ ↦ W₀) (fun _ ↦ B₀) (fun _ ↦ PB₀))
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3) :
    (gadgetSubstitute O).edgeSet.ncard =
      ((Finset.univ.filter fun v : V ↦ G.degree v = 2).card +
        (Finset.univ.filter fun v : V ↦ G.degree v = 3).card) * B₀.edgeSet.ncard := by
  classical
  rw [ncard_edgeSet_gadgetSubstitute_uniform O, Nat.card_eq_fintype_card]
  congr 1
  have hpart : (Finset.univ.filter fun v : V ↦ G.degree v = 2) ∪
      (Finset.univ.filter fun v : V ↦ G.degree v = 3) = Finset.univ := by
    ext v; simp [hdeg v]
  have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ G.degree v = 2)
      (Finset.univ.filter fun v : V ↦ G.degree v = 3) := by
    rw [Finset.disjoint_filter]; intro v _ h2 h3; omega
  rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ]

/-- Uniform real vertex-count formula: for a base graph with all vertex degrees in `{2, 3}`,
`|V(G')| = n₂ (|W₀| - 1) + n₃ (|W₀| - 3/2)`. -/
theorem card_gadgetSubVert_uniform_real [Fintype V] [DecidableRel G.Adj]
    {W₀ : Type*} [Finite W₀] {B₀ : SimpleGraph W₀} {PB₀ : PlanarRotation B₀}
    (O : OuterFacePorts G P (fun _ ↦ W₀) (fun _ ↦ B₀) (fun _ ↦ PB₀))
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3) :
    (Nat.card (GadgetSubVert O) : ℝ) =
      ((Finset.univ.filter fun v : V ↦ G.degree v = 2).card : ℝ) * ((Nat.card W₀ : ℝ) - 1) +
        ((Finset.univ.filter fun v : V ↦ G.degree v = 3).card : ℝ) *
          ((Nat.card W₀ : ℝ) - 3 / 2) := by
  classical
  set s₂ := Finset.univ.filter fun v : V ↦ G.degree v = 2
  set s₃ := Finset.univ.filter fun v : V ↦ G.degree v = 3
  have hpart : s₂ ∪ s₃ = Finset.univ := by ext v; simp [s₂, s₃, hdeg v]
  have hdisj : Disjoint s₂ s₃ := by rw [Finset.disjoint_filter]; intro v _ h2 h3; omega
  have hV : Fintype.card V = s₂.card + s₃.card := by
    rw [← Finset.card_univ, ← hpart, Finset.card_union_of_disjoint hdisj]
  have hhand : 2 * G.edgeSet.ncard = 2 * s₂.card + 3 * s₃.card := by
    have hE : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hE, ← G.sum_degrees_eq_twice_card_edges, ← hpart, Finset.sum_union hdisj]
    have hs2 : ∑ v ∈ s₂, G.degree v = 2 * s₂.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs3 : ∑ v ∈ s₃, G.degree v = 3 * s₃.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs2, hs3]
  have hcnt := card_gadgetSubVert_add_edgeSet O
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcnt
  have hcntR : (Nat.card (GadgetSubVert O) : ℝ) + (G.edgeSet.ncard : ℝ) =
      (Fintype.card V : ℝ) * (Nat.card W₀ : ℝ) := by exact_mod_cast hcnt
  have hVR : (Fintype.card V : ℝ) = (s₂.card : ℝ) + (s₃.card : ℝ) := by exact_mod_cast hV
  have hhandR : 2 * (G.edgeSet.ncard : ℝ) = 2 * (s₂.card : ℝ) + 3 * (s₃.card : ℝ) := by
    exact_mod_cast hhand
  rw [hVR] at hcntR
  linarith

/-- Uniform real vertex-count formula (subtracted degree-`3` form):
`|V(G')| = |V| (|W₀| - 1) - n₃ / 2`. -/
theorem card_gadgetSubVert_uniform_real_sub [Fintype V] [DecidableRel G.Adj]
    {W₀ : Type*} [Finite W₀] {B₀ : SimpleGraph W₀} {PB₀ : PlanarRotation B₀}
    (O : OuterFacePorts G P (fun _ ↦ W₀) (fun _ ↦ B₀) (fun _ ↦ PB₀))
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3) :
    (Nat.card (GadgetSubVert O) : ℝ) =
      (Nat.card V : ℝ) * ((Nat.card W₀ : ℝ) - 1) -
        ((Finset.univ.filter fun v : V ↦ G.degree v = 3).card : ℝ) / 2 := by
  classical
  have h1 := card_gadgetSubVert_uniform_real O hdeg
  set s₂ := Finset.univ.filter fun v : V ↦ G.degree v = 2
  set s₃ := Finset.univ.filter fun v : V ↦ G.degree v = 3
  have hpart : s₂ ∪ s₃ = Finset.univ := by ext v; simp [s₂, s₃, hdeg v]
  have hdisj : Disjoint s₂ s₃ := by rw [Finset.disjoint_filter]; intro v _ h2 h3; omega
  have hV : Nat.card V = s₂.card + s₃.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hpart, Finset.card_union_of_disjoint hdisj]
  have hVR : (Nat.card V : ℝ) = (s₂.card : ℝ) + (s₃.card : ℝ) := by exact_mod_cast hV
  rw [hVR]
  linarith

end Counting

section CyclePreservation

variable {V : Type*} {G : SimpleGraph V} {P : PlanarRotation G}
variable {W : V → Type*} {B : ∀ v : V, SimpleGraph (W v)} {PB : ∀ v : V, PlanarRotation (B v)}

private noncomputable def adjGadget (O : OuterFacePorts G P W B PB)
    {q₁ q₂ : GadgetSubVert O} (h : (gadgetSubstitute O).Adj q₁ q₂) : V :=
  (gadgetSubstitute_adj O q₁ q₂).mp h |>.2.choose

private lemma adjGadget_spec (O : OuterFacePorts G P W B PB)
    {q₁ q₂ : GadgetSubVert O} (h : (gadgetSubstitute O).Adj q₁ q₂) :
    ∃ x y : W (adjGadget O h),
      Quotient.mk (gadgetSubSetoid O) ⟨adjGadget O h, x⟩ = q₁ ∧
      Quotient.mk (gadgetSubSetoid O) ⟨adjGadget O h, y⟩ = q₂ ∧
      (B (adjGadget O h)).Adj x y :=
  (gadgetSubstitute_adj O q₁ q₂).mp h |>.2.choose_spec

private lemma adjGadget_eq_of_mk (O : OuterFacePorts G P W B PB)
    {q₁ q₂ : GadgetSubVert O} (h : (gadgetSubstitute O).Adj q₁ q₂)
    {v : V} {x y : W v}
    (hx : Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ = q₁)
    (hy : Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂)
    (hxy : (B v).Adj x y) : adjGadget O h = v := by
  obtain ⟨_, _, hx', hy', _⟩ := adjGadget_spec O h
  have hu := gadgetSubstitute_adj_unique O hxy (hx.trans hx'.symm) (hy.trans hy'.symm)
  exact (congrArg Sigma.fst hu.1).symm

private lemma adj_base_of_adjGadget_ne (O : OuterFacePorts G P W B PB)
    {q₁ q₂ q₃ : GadgetSubVert O}
    (h₁₂ : (gadgetSubstitute O).Adj q₁ q₂) (h₂₃ : (gadgetSubstitute O).Adj q₂ q₃)
    (hne : adjGadget O h₁₂ ≠ adjGadget O h₂₃) :
    G.Adj (adjGadget O h₁₂) (adjGadget O h₂₃) ∧
      ∃ d : G.Dart, d.fst = adjGadget O h₁₂ ∧ d.snd = adjGadget O h₂₃ ∧
        q₂ = Quotient.mk (gadgetSubSetoid O) ⟨d.fst, (O.port d).fst⟩ := by
  obtain ⟨_, y₁, _, hy₁, _⟩ := adjGadget_spec O h₁₂
  obtain ⟨x₂, _, hx₂, _, _⟩ := adjGadget_spec O h₂₃
  rcases (gadgetSubVert_mk_eq_iff O _ _).mp (hy₁.trans hx₂.symm) with h | ⟨d, h1, h2⟩
  · exact (hne (congrArg Sigma.fst h)).elim
  · have hd1 : d.fst = adjGadget O h₁₂ := (congrArg Sigma.fst h1).symm
    have hd2 : d.snd = adjGadget O h₂₃ := (congrArg Sigma.fst h2).symm
    exact ⟨hd1 ▸ hd2 ▸ d.adj, d, hd1, hd2, hy₁ ▸ congrArg (Quotient.mk (gadgetSubSetoid O)) h1⟩

private noncomputable def liftWalkSameGadget (O : OuterFacePorts G P W B PB) (v : V) :
    ∀ {q₁ q₂ : GadgetSubVert O} (p : (gadgetSubstitute O).Walk q₁ q₂),
      (∀ d ∈ p.darts, adjGadget O d.adj = v) →
      ∀ (x₁ : W v), Quotient.mk (gadgetSubSetoid O) ⟨v, x₁⟩ = q₁ →
      Σ y : W v, {b : (B v).Walk x₁ y //
        Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ ∧ b.length = p.length}
  | _, _, .nil, _, x₁, hx₁ => ⟨x₁, .nil, hx₁, rfl⟩
  | q₁, q₃, .cons (v := q₂) h p, hall, x₁, hx₁ =>
    have hv : adjGadget O h = v := hall ⟨(q₁, q₂), h⟩ (List.mem_cons_self ..)
    have hex : ∃ x y : W v,
        Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ = q₁ ∧
        Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ ∧ (B v).Adj x y := by
      subst hv; exact adjGadget_spec O h
    let x := hex.choose
    let y := hex.choose_spec.choose
    have hx : Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ = q₁ := hex.choose_spec.choose_spec.1
    have hy : Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ := hex.choose_spec.choose_spec.2.1
    have hxy : (B v).Adj x y := hex.choose_spec.choose_spec.2.2
    have hx_eq : x₁ = x := gadgetSubVert_mk_inj_same O v (hx₁.trans hx.symm)
    let ih := liftWalkSameGadget O v p (fun d hd ↦ hall d (List.mem_cons_of_mem _ hd)) y hy
    ⟨ih.1, .cons (hx_eq ▸ hxy) ih.2.1, ih.2.2.1, by simp [ih.2.2.2]⟩

private lemma liftWalkSameGadget_map_support (O : OuterFacePorts G P W B PB) (v : V)
    (f : B v →g gadgetSubstitute O)
    (hf : ∀ x : W v, f x = Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩) :
    ∀ {q₁ q₂ : GadgetSubVert O} (p : (gadgetSubstitute O).Walk q₁ q₂)
      (hp : ∀ d ∈ p.darts, adjGadget O d.adj = v)
      (x₁ : W v) (hx₁ : Quotient.mk (gadgetSubSetoid O) ⟨v, x₁⟩ = q₁),
      ((liftWalkSameGadget O v p hp x₁ hx₁).2.1.map f).support = p.support
  | _, _, .nil, _, x₁, hx₁ => by simp [liftWalkSameGadget, hf, hx₁]
  | q₁, _, .cons (v := q₂) h p, hp, x₁, hx₁ => by
    dsimp only [liftWalkSameGadget]
    have hv : adjGadget O h = v := hp ⟨(q₁, q₂), h⟩ (List.mem_cons_self ..)
    have hex : ∃ x y : W v,
        Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩ = q₁ ∧
        Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ ∧ (B v).Adj x y := by
      subst hv; exact adjGadget_spec O h
    let y := hex.choose_spec.choose
    have hy : Quotient.mk (gadgetSubSetoid O) ⟨v, y⟩ = q₂ := hex.choose_spec.choose_spec.2.1
    have ih := liftWalkSameGadget_map_support O v f hf p
      (fun d hd ↦ hp d (List.mem_cons_of_mem _ hd)) y hy
    rw [Walk.support_cons, Walk.support_map, Walk.support_cons]
    exact congrArg₂ List.cons ((hf x₁).trans hx₁) (by simpa only [Walk.support_map] using ih)

private lemma adjGadget_congr {O : OuterFacePorts G P W B PB} {a b a' b' : GadgetSubVert O}
    (ha : a = a') (hb : b = b') (h : (gadgetSubstitute O).Adj a b)
    (h' : (gadgetSubstitute O).Adj a' b') : adjGadget O h = adjGadget O h' := by
  subst ha; subst hb; rfl

private lemma compressWalkToBase (O : OuterFacePorts G P W B PB) :
    ∀ {q₁ q₂ : GadgetSubVert O} (p : (gadgetSubstitute O).Walk q₁ q₂) (vPrev : V),
      (∀ d₀ ∈ p.darts.head?,
        adjGadget O d₀.adj ≠ vPrev →
          ∃ dG : G.Dart, dG.fst = vPrev ∧ dG.snd = adjGadget O d₀.adj ∧
            q₁ = Quotient.mk (gadgetSubSetoid O) ⟨dG.fst, (O.port dG).fst⟩) →
      ∃ (vEnd : V) (w : G.Walk vPrev vEnd),
        w.length ≤ p.length ∧
        (∀ (dLast : (gadgetSubstitute O).Dart), p.darts.getLast? = some dLast →
          vEnd = adjGadget O dLast.adj) ∧
        (p.Nil → vEnd = vPrev ∧ w.Nil) ∧
        (∀ d₀ ∈ p.darts.head?, adjGadget O d₀.adj ≠ vPrev → ¬ w.Nil) ∧
        (∃ qs : List (GadgetSubVert O),
          qs.Sublist p.support.dropLast ∧
          ∃ hqslen : qs.length = w.edges.length,
          ∀ i (hi : i < w.edges.length),
            ∃ dG : G.Dart, s(dG.fst, dG.snd) = w.edges[i] ∧
              qs[i]'(hqslen.symm ▸ hi) =
                Quotient.mk (gadgetSubSetoid O) ⟨dG.fst, (O.port dG).fst⟩) := by
  intro q₁ q₂ p
  induction p with
  | nil =>
    intro vPrev _
    exact ⟨vPrev, .nil, Nat.zero_le _, by simp, fun _ ↦ ⟨rfl, Walk.Nil.nil⟩, by simp,
      ⟨[], by simp, rfl, fun i hi ↦ by simp at hi⟩⟩
  | @cons q₁ q₂ q₃ h₁₂ p ih =>
    intro vPrev hhead
    let d₁ : (gadgetSubstitute O).Dart := ⟨(q₁, q₂), h₁₂⟩
    let v₁ : V := adjGadget O h₁₂
    have hp_next : ∀ d₂ ∈ p.darts.head?,
        adjGadget O d₂.adj ≠ v₁ →
          ∃ dG : G.Dart, dG.fst = v₁ ∧ dG.snd = adjGadget O d₂.adj ∧
            q₂ = Quotient.mk (gadgetSubSetoid O) ⟨dG.fst, (O.port dG).fst⟩ := by
      intro d₂ hd₂ hne
      have hfst : d₂.fst = q₂ := by
        cases p with
        | nil => simp at hd₂
        | cons _ _ =>
          simp only [Walk.darts_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hd₂
          exact (congrArg (fun d : (gadgetSubstitute O).Dart ↦ d.fst) hd₂).symm
      have hadj₂ : (gadgetSubstitute O).Adj q₂ d₂.snd := hfst ▸ d₂.adj
      have heq₂ : adjGadget O d₂.adj = adjGadget O hadj₂ := adjGadget_congr hfst rfl d₂.adj hadj₂
      obtain ⟨_, dG, hd1, hd2, hq2⟩ :=
        adj_base_of_adjGadget_ne O h₁₂ hadj₂ (by rw [← heq₂]; exact hne.symm)
      exact ⟨dG, hd1, hd2.trans heq₂.symm, hq2⟩
    obtain ⟨vEnd, w, hlen, hlast, hnil, _, qs, hsub, hqslen, hqsedges⟩ := ih v₁ hp_next
    have hlast_cons : ∀ dLast : (gadgetSubstitute O).Dart,
        (Walk.cons h₁₂ p).darts.getLast? = some dLast → vEnd = adjGadget O dLast.adj := by
      intro dLast hdLast
      cases hp : p with
      | nil =>
        simp only [hp, Walk.darts_cons, Walk.darts_nil, List.getLast?_singleton,
          Option.some.injEq] at hdLast
        subst hdLast
        exact (hnil (hp ▸ Walk.Nil.nil)).1
      | cons h₂₃ p' =>
        have hc : p.darts ≠ [] := by simp [hp]
        have hd' : p.darts.getLast? = some dLast := by
          simpa only [Walk.darts_cons, List.getLast?_cons_of_ne_nil hc] using hdLast
        exact hlast dLast hd'
    by_cases hv : v₁ = vPrev
    · subst hv
      refine ⟨vEnd, w, Nat.le_succ_of_le hlen, hlast_cons, fun h0 ↦ absurd h0 Walk.not_nil_cons,
        fun d₀ hd₀ hne ↦ by
          simp only [Walk.darts_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hd₀
          exact (hne (by rw [← hd₀])).elim,
        ⟨qs, ?_, hqslen, hqsedges⟩⟩
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p)]
      exact hsub.trans (List.sublist_cons_self q₁ _)
    · obtain ⟨dG, hd1, hd2, hq1⟩ := hhead d₁ rfl hv
      have hd2' : dG.snd = v₁ := hd2
      have hadj : G.Adj vPrev v₁ := by rw [← hd1, ← hd2']; exact dG.adj
      refine ⟨vEnd, Walk.cons hadj w, Nat.succ_le_succ hlen, hlast_cons,
        fun h0 ↦ absurd h0 Walk.not_nil_cons, fun _ _ _ ↦ Walk.not_nil_cons,
        ⟨q₁ :: qs, ?_, by simpa using hqslen, ?_⟩⟩
      · rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p)]
        exact List.Sublist.cons_cons q₁ hsub
      · intro i hi
        rcases i with _ | i
        · exact ⟨dG, by simp [hd1, hd2'], hq1⟩
        · exact hqsedges i (by simpa using hi)

private lemma pair_mem_zip_tail {α : Type*} {xs : List α} {a b : α}
    (hmem : (a, b) ∈ xs.zip xs.tail) :
    ∃ i : ℕ, ∃ _ : i + 1 < xs.length, xs[i] = a ∧ xs[i + 1] = b := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    cases xs with
    | nil => simp at hmem
    | cons y ys =>
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · exact ⟨0, by simp, rfl, rfl⟩
      · obtain ⟨i, hi, ha, hb⟩ := ih hmem'
        exact ⟨i + 1, by simp at hi ⊢; omega, ha, hb⟩

private lemma cycle_dart_head_fst {α : Type*} {H : SimpleGraph α} {q : α} {c : H.Walk q q}
    (hne : c.darts ≠ []) : (c.darts.head hne).fst = q := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private lemma cycle_dart_getLast_snd {α : Type*} {H : SimpleGraph α} {q : α} {c : H.Walk q q}
    (hc : c.IsCycle) (hne : c.darts ≠ []) : (c.darts.getLast hne).snd = q := by
  have hs := c.map_snd_darts
  have hget : (c.darts.map (·.snd)).getLast? = c.support.tail.getLast? := by rw [hs]
  rw [List.getLast?_map, List.getLast?_eq_some_getLast hne] at hget
  have hs_last := c.getLast_support
  cases hsp : c.support with
  | nil => exact (c.support_ne_nil hsp).elim
  | cons x xs =>
    have hxs : xs ≠ [] := by
      intro hx_nil
      have hlen0 : c.length = 0 := by
        have hsl := c.length_support
        rw [hsp, hx_nil, List.length_singleton] at hsl; omega
      exact hc.not_nil (Walk.length_eq_zero_iff.mp hlen0)
    have h1 : xs.getLast hxs = q := by
      simpa only [hsp, List.getLast_cons hxs] using hs_last
    rw [hsp, List.tail_cons, List.getLast?_eq_some_getLast hxs] at hget
    exact (Option.some.inj hget).trans h1

/-- Cycle-length exclusion under gadget substitution: if `G` contains no cycles of length at most
`ℓ` and no gadget `B v` contains a cycle of length `ℓ`, then `gadgetSubstitute O` contains no cycle
of length `ℓ`. -/
theorem not_hasCycleOfLength_gadgetSubstitute (O : OuterFacePorts G P W B PB) (ℓ : ℕ)
    (hG : ∀ m : ℕ, m ≤ ℓ → ¬ G.HasCycleOfLength m)
    (hB : ∀ v : V, ¬ (B v).HasCycleOfLength ℓ) :
    ¬ (gadgetSubstitute O).HasCycleOfLength ℓ := by
  classical
  rintro ⟨q₀, c, hc, rfl⟩
  by_cases hsame : ∃ v : V, ∀ d ∈ c.darts, adjGadget O d.adj = v
  · obtain ⟨v, hv⟩ := hsame
    cases c with
    | nil => exact hc.not_nil Walk.Nil.nil
    | @cons _ q₂ _ h₁₂ p =>
      have hv₁₂ : adjGadget O h₁₂ = v := hv ⟨(q₀, q₂), h₁₂⟩ (List.mem_cons_self ..)
      have hex : ∃ x₀ : W v, Quotient.mk (gadgetSubSetoid O) ⟨v, x₀⟩ = q₀ := by
        obtain ⟨x, _, hx, _, _⟩ := adjGadget_spec O h₁₂
        subst hv₁₂; exact ⟨x, hx⟩
      obtain ⟨x₀, hx₀⟩ := hex
      set res := liftWalkSameGadget O v (.cons h₁₂ p) hv x₀ hx₀
      have hxy : res.1 = x₀ := gadgetSubVert_mk_inj_same O v (res.2.2.1.trans hx₀.symm)
      let b' : (B v).Walk x₀ x₀ := res.2.1.copy rfl hxy
      let f : B v →g gadgetSubstitute O :=
        { toFun := fun x ↦ Quotient.mk (gadgetSubSetoid O) ⟨v, x⟩
          map_rel' := fun hadj ↦ ⟨fun h ↦ hadj.ne (gadgetSubVert_mk_inj_same O v h), v, _, _,
            rfl, rfl, hadj⟩ }
      have hmap_supp := liftWalkSameGadget_map_support O v f (fun _ ↦ rfl) (.cons h₁₂ p) hv x₀ hx₀
      have hcopy_eq : (b'.map f).copy hx₀ hx₀ = Walk.cons h₁₂ p := by
        apply Walk.ext_support
        have hb' : (b'.map f).support = (res.2.1.map f).support := by
          dsimp [b']; rw [Walk.map_copy, Walk.support_copy]
        simpa [Walk.support_copy, hb'] using hmap_supp
      have hc_map : (b'.map f).IsCycle := by
        have hc' : ((b'.map f).copy hx₀ hx₀).IsCycle := hcopy_eq ▸ hc
        simpa [Walk.isCycle_copy] using hc'
      have hlen' : b'.length = (Walk.cons h₁₂ p).length := by
        dsimp [b']; rw [Walk.length_copy]; exact res.2.2.2
      exact hB v ⟨x₀, b', hc_map.of_map, hlen'⟩
  · push Not at hsame
    have hne_pair : ∃ d₁ ∈ c.darts, ∃ d₂ ∈ c.darts, adjGadget O d₁.adj ≠ adjGadget O d₂.adj := by
      cases c with
      | nil => exact absurd Walk.Nil.nil hc.not_nil
      | @cons _ q₂ _ h₁₂ p =>
        obtain ⟨d₂, hd₂, hne⟩ := hsame (adjGadget O h₁₂)
        exact ⟨⟨(q₀, q₂), h₁₂⟩, List.mem_cons_self .., d₂, hd₂, hne.symm⟩
    have hex_adj_diff : ∀ {q₁ q₂ : GadgetSubVert O} (p : (gadgetSubstitute O).Walk q₁ q₂),
        (∃ d₁ ∈ p.darts, ∃ d₂ ∈ p.darts, adjGadget O d₁.adj ≠ adjGadget O d₂.adj) →
        ∃ d₁ d₂, (d₁, d₂) ∈ p.darts.zip p.darts.tail ∧ adjGadget O d₁.adj ≠ adjGadget O d₂.adj := by
      intro q₁ q₂ p
      induction p with
      | nil => rintro ⟨d₁, hd₁, _⟩; simp at hd₁
      | @cons a b _ hab p ih =>
        rintro ⟨d₁, hd₁, d₂, hd₂, hne⟩
        cases p with
        | nil =>
          simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd₁ hd₂
          subst hd₁; subst hd₂; exact (hne rfl).elim
        | @cons b' c'' d'' hbc p' =>
          let da : (gadgetSubstitute O).Dart := ⟨(a, b), hab⟩
          let db : (gadgetSubstitute O).Dart := ⟨(b, c''), hbc⟩
          by_cases h12 : adjGadget O da.adj = adjGadget O db.adj
          · have hin : ∀ x ∈ (Walk.cons hab (Walk.cons hbc p')).darts,
                x = da ∨ x ∈ (Walk.cons hbc p').darts := by simp [da]
            have hd1' : ∃ d₁' ∈ (Walk.cons hbc p').darts,
                adjGadget O d₁'.adj = adjGadget O d₁.adj := by
              rcases hin d₁ hd₁ with rfl | hm
              · exact ⟨db, List.mem_cons_self .., h12.symm⟩
              · exact ⟨d₁, hm, rfl⟩
            have hd2' : ∃ d₂' ∈ (Walk.cons hbc p').darts,
                adjGadget O d₂'.adj = adjGadget O d₂.adj := by
              rcases hin d₂ hd₂ with rfl | hm
              · exact ⟨db, List.mem_cons_self .., h12.symm⟩
              · exact ⟨d₂, hm, rfl⟩
            obtain ⟨d₁', hm1, he1⟩ := hd1'
            obtain ⟨d₂', hm2, he2⟩ := hd2'
            obtain ⟨u, v, huv, hne'⟩ := ih ⟨d₁', hm1, d₂', hm2, by rw [he1, he2]; exact hne⟩
            exact ⟨u, v, List.mem_cons_of_mem _ huv, hne'⟩
          · exact ⟨da, db, List.mem_cons_self .., h12⟩
    obtain ⟨d₁, d₂, hzip, hne⟩ := hex_adj_diff c hne_pair
    obtain ⟨i, hi, hi1, hi2⟩ := pair_mem_zip_tail hzip
    have hd1_mem : d₁ ∈ c.darts := (List.of_mem_zip hzip).1
    have hd2_mem : d₂ ∈ c.darts := List.mem_of_mem_tail (List.of_mem_zip hzip).2
    have hfst2 : d₂.fst ∈ c.support := by
      rw [← c.map_fst_darts_append]
      exact List.mem_append_left _ (List.mem_map_of_mem hd2_mem)
    let q₁ := d₂.fst
    let c' := c.rotate q₁ hfst2
    have hc' : c'.IsCycle := hc.rotate hfst2
    have hlen' : c'.length = c.length := c.length_rotate q₁ hfst2
    have hc'_ne : c'.darts ≠ [] := by simp [Walk.darts_eq_nil, hc'.not_nil]
    let dFirst := c'.darts.head hc'_ne
    let dLast := c'.darts.getLast hc'_ne
    have hrot_adj : c'.darts ~r c.darts := c.rotate_darts q₁ hfst2
    have hfirst_fst : dFirst.fst = q₁ := cycle_dart_head_fst hc'_ne
    have hlast_snd : dLast.snd = q₁ := cycle_dart_getLast_snd hc' hc'_ne
    have hfst_nodup : (c.darts.map (·.fst)).Nodup := by
      rw [Walk.map_fst_darts]; exact hc.nodup_dropLast_support
    have hsnd_nodup : (c.darts.map (·.snd)).Nodup := by
      rw [Walk.map_snd_darts]; exact hc.support_nodup
    have hhead_eq : dFirst = d₂ := by
      have hm := hrot_adj.perm.mem_iff.mp (List.head_mem hc'_ne)
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hd2_mem
      have hmap : (c.darts.map (·.fst))[ia]'(by simpa using hia) =
          (c.darts.map (·.fst))[ib]'(by simpa using hib) := by
        simp only [List.getElem_map]; rw [haeq, hbeq, hfirst_fst]
      have hij := (List.nodup_iff_injective_getElem.mp hfst_nodup)
        (a₁ := ⟨ia, by simpa using hia⟩) (a₂ := ⟨ib, by simpa using hib⟩) hmap
      have hij' : ia = ib := congrArg Fin.val hij
      calc dFirst = c.darts[ia] := haeq.symm
        _ = c.darts[ib] := by congr 1
        _ = d₂ := hbeq
    have hd1_snd : d₁.snd = d₂.fst := by
      have hch := c.isChain_dartAdj_darts
      rw [List.isChain_iff_getElem] at hch
      have hadj := hch i (by omega)
      rw [hi1, hi2] at hadj
      exact hadj
    have hlast_eq : dLast = d₁ := by
      have hm := hrot_adj.perm.mem_iff.mp (List.getLast_mem hc'_ne)
      obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp hd1_mem
      have hmap : (c.darts.map (·.snd))[ia]'(by simpa using hia) =
          (c.darts.map (·.snd))[ib]'(by simpa using hib) := by
        simp only [List.getElem_map]; rw [haeq, hbeq, hlast_snd, hd1_snd]
      have hij := (List.nodup_iff_injective_getElem.mp hsnd_nodup)
        (a₁ := ⟨ia, by simpa using hia⟩) (a₂ := ⟨ib, by simpa using hib⟩) hmap
      have hij' : ia = ib := congrArg Fin.val hij
      calc dLast = c.darts[ia] := haeq.symm
        _ = c.darts[ib] := by congr 1
        _ = d₁ := hbeq
    let vStart : V := adjGadget O dLast.adj
    have hhead_cond : ∀ d₀ ∈ c'.darts.head?,
        adjGadget O d₀.adj ≠ vStart →
          ∃ dG : G.Dart, dG.fst = vStart ∧ dG.snd = adjGadget O d₀.adj ∧
            q₁ = Quotient.mk (gadgetSubSetoid O) ⟨dG.fst, (O.port dG).fst⟩ := by
      intro d₀ hd₀ hne₀
      have hd₀_eq : d₀ = dFirst := by
        cases hdl : c'.darts with
        | nil => exact (hc'_ne hdl).elim
        | cons x xs =>
          simp only [hdl, List.head?_cons, Option.mem_def, Option.some.injEq] at hd₀
          simpa only [dFirst, hdl, List.head_cons] using hd₀.symm
      subst hd₀_eq
      have hlast' : (gadgetSubstitute O).Adj dLast.fst q₁ := hlast_snd ▸ dLast.adj
      have hfirst' : (gadgetSubstitute O).Adj q₁ dFirst.snd := hfirst_fst ▸ dFirst.adj
      have e1 : adjGadget O dLast.adj = adjGadget O hlast' :=
        adjGadget_congr rfl hlast_snd dLast.adj hlast'
      have e2 : adjGadget O dFirst.adj = adjGadget O hfirst' :=
        adjGadget_congr hfirst_fst rfl dFirst.adj hfirst'
      have hne' : adjGadget O hlast' ≠ adjGadget O hfirst' := by
        rw [← e1, ← e2]; exact hne₀.symm
      obtain ⟨_, dG, hd1, hd2, hq1⟩ := adj_base_of_adjGadget_ne O hlast' hfirst' hne'
      exact ⟨dG, hd1.trans e1.symm, hd2.trans e2.symm, hq1⟩
    obtain ⟨vEnd, w, hlen_w, hvEnd_f, _, hnil_f, qs, hsub, hqslen, hqsedges⟩ :=
      compressWalkToBase O c' vStart hhead_cond
    have hvEnd : vEnd = vStart := hvEnd_f dLast (List.getLast?_eq_some_getLast hc'_ne)
    have hdiff_ends : adjGadget O dFirst.adj ≠ vStart := by
      rw [hhead_eq]
      change adjGadget O d₂.adj ≠ adjGadget O dLast.adj
      rw [hlast_eq]
      exact hne.symm
    have hw_ne_nil : ¬ w.Nil := hnil_f dFirst (List.head?_eq_some_head hc'_ne) hdiff_ends
    let w' : G.Walk vStart vStart := w.copy rfl hvEnd
    have hw'_ne_nil : ¬ w'.Nil := by simpa [w'] using hw_ne_nil
    have hw'_nodup : w'.edges.Nodup := by
      have hw_nodup : w.edges.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        have hi : i.1 < w.edges.length := i.isLt
        have hj : j.1 < w.edges.length := j.isLt
        obtain ⟨d₁', hd1e, hq1'⟩ := hqsedges i.1 hi
        obtain ⟨d₂', hd2e, hq2'⟩ := hqsedges j.1 hj
        have hsame_edge : s(d₁'.fst, d₁'.snd) = s(d₂'.fst, d₂'.snd) :=
          hd1e.trans (hij.trans hd2e.symm)
        have hq_eq : qs[i.1]'(hqslen.symm ▸ hi) = qs[j.1]'(hqslen.symm ▸ hj) := by
          rcases Sym2.eq_iff.mp hsame_edge with ⟨hf, hs⟩ | ⟨hf, hs⟩
          · have hd_eq : d₁' = d₂' := Dart.ext d₁' d₂' (Prod.ext hf hs)
            rw [hq1', hq2', hd_eq]
          · have hd_eq : d₁' = d₂'.symm := Dart.ext d₁' d₂'.symm (Prod.ext hf hs)
            rw [hq1', hq2', hd_eq]
            exact Quotient.sound (Or.inr ⟨d₂'.symm, rfl, by
              have hss : d₂'.symm.symm = d₂' := Dart.symm_symm d₂'
              exact congrArg (fun e : G.Dart ↦ (⟨e.fst, (O.port e).fst⟩ : Σ v : V, W v)) hss.symm⟩)
        have hqs_nodup : qs.Nodup := hsub.nodup hc'.nodup_dropLast_support
        have hfin := (List.nodup_iff_injective_getElem.mp hqs_nodup)
          (a₁ := ⟨i.1, hqslen.symm ▸ hi⟩) (a₂ := ⟨j.1, hqslen.symm ▸ hj⟩) hq_eq
        exact Fin.ext (congrArg (fun k : Fin qs.length ↦ k.val) hfin)
      simpa [w'] using hw_nodup
    have hw'_circ : w'.IsCircuit := ⟨⟨hw'_nodup⟩, fun h ↦ hw'_ne_nil (h ▸ Walk.Nil.nil)⟩
    have hw'_cyc := hw'_circ.isCycle_cycleBypass
    have hw'_cyc_len : w'.cycleBypass.length ≤ c.length :=
      (Walk.length_cycleBypass_le_length w').trans (by simpa [w', hlen'] using hlen_w)
    exact hG w'.cycleBypass.length hw'_cyc_len ⟨vStart, w'.cycleBypass, hw'_cyc, rfl⟩

/-- For `3 ≤ ℓ`, if `G` has no cycles of length at most `ℓ` and no gadget `B v` has a cycle of
length `ℓ`, then `gadgetSubstitute O` is `C_ℓ`-free (`(cycleGraph ℓ).Free`). -/
theorem cycleGraph_free_gadgetSubstitute (O : OuterFacePorts G P W B PB) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hG : ∀ m : ℕ, m ≤ ℓ → ¬ G.HasCycleOfLength m)
    (hB : ∀ v : V, ¬ (B v).HasCycleOfLength ℓ) :
    (cycleGraph ℓ).Free (gadgetSubstitute O) :=
  (cycleGraph_free_iff_not_hasCycleOfLength hℓ).mpr
    (not_hasCycleOfLength_gadgetSubstitute O ℓ hG hB)

/-- Heterogeneous planar gadget-substitution existence theorem: given a connected plane graph `G`
with all degrees in `{2, 3}` and for each `v : V` a connected plane gadget `B v` with a triangular
face `d₀ v`, there exists a topologically planar simple graph `G'` on `Fin n'` realizing the exact
heterogeneous vertex count, edge count, and `C_ℓ`-freeness. -/
theorem exists_gadgetSubstitute_heterogeneous {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : PlanarRotation G) (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3)
    (W : V → Type*) [∀ v, Finite (W v)]
    (B : ∀ v : V, SimpleGraph (W v)) (PB : ∀ v : V, PlanarRotation (B v))
    (hBconn : ∀ v : V, (B v).Connected)
    (d₀ : ∀ v : V, (B v).Dart)
    (htri : ∀ v : V, ((PB v).facePerm ^ 3) (d₀ v) = d₀ v)
    (hne₂ : ∀ v : V, ((PB v).facePerm (d₀ v)).fst ≠ (d₀ v).fst)
    (hne₃ : ∀ v : V, ((PB v).facePerm (d₀ v)).fst ≠ (d₀ v).snd)
    (ℓ : ℕ) (hGcyc : ∀ m : ℕ, m ≤ ℓ → ¬ G.HasCycleOfLength m)
    (hBcyc : ∀ v : V, ¬ (B v).HasCycleOfLength ℓ) :
    ∃ (n' : ℕ) (G' : SimpleGraph (Fin n')),
      G'.IsTopologicallyPlanar ∧
      n' + G.edgeSet.ncard = ∑ v : V, Nat.card (W v) ∧
      G'.edgeSet.ncard = ∑ v : V, (B v).edgeSet.ncard ∧
      ¬ G'.HasCycleOfLength ℓ ∧
      (3 ≤ ℓ → (cycleGraph ℓ).Free G') := by
  let O := OuterFacePorts.ofTriangularFace (P := P) (B := B) (PB := PB) hdeg d₀ htri hne₂ hne₃
  let _ : ∀ v, Fintype (W v) := fun v ↦ Fintype.ofFinite (W v)
  let _ : Fintype (GadgetSubVert O) := Fintype.ofFinite _
  let n' := Nat.card (GadgetSubVert O)
  let e : GadgetSubVert O ≃ Fin n' := Finite.equivFin (GadgetSubVert O)
  let G' : SimpleGraph (Fin n') := (gadgetSubstitute O).map e.toEmbedding
  let iso : gadgetSubstitute O ≃g G' := Iso.map e (gadgetSubstitute O)
  refine ⟨n', G', ?_, ?_, ?_, ?_, ?_⟩
  · exact iso.isTopologicallyPlanar_iff.mp (isTopologicallyPlanar_gadgetSubstitute O hconn hBconn)
  · exact card_gadgetSubVert_add_edgeSet O
  · rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq]
    exact ncard_edgeSet_gadgetSubstitute O
  · rw [← iso.hasCycleOfLength_iff]
    exact not_hasCycleOfLength_gadgetSubstitute O ℓ hGcyc hBcyc
  · intro hℓ
    exact (cycleGraph_free_iff_not_hasCycleOfLength hℓ).mpr
      (by
        rw [← iso.hasCycleOfLength_iff]
        exact not_hasCycleOfLength_gadgetSubstitute O ℓ hGcyc hBcyc)

/-- Uniform planar gadget-substitution existence theorem: when every vertex `v : V` uses the same
connected plane gadget `B₀` with triangular face `d₀`, there exists a topologically planar
`C_ℓ`-free graph `G' : SimpleGraph (Fin n')` with `|V(G')| = n₂(|W₀|-1) + n₃(|W₀|-3/2)` and
`|E(G')| = |V| * |E(B₀)|`. -/
theorem exists_gadgetSubstitute_uniform {V W₀ : Type*} [Fintype V] [Finite W₀]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : PlanarRotation G) (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3)
    (B₀ : SimpleGraph W₀) (PB₀ : PlanarRotation B₀) (hBconn : B₀.Connected)
    (d₀ : B₀.Dart) (htri : (PB₀.facePerm ^ 3) d₀ = d₀)
    (hne₂ : (PB₀.facePerm d₀).fst ≠ d₀.fst) (hne₃ : (PB₀.facePerm d₀).fst ≠ d₀.snd)
    (ℓ : ℕ) (hGcyc : ∀ m : ℕ, m ≤ ℓ → ¬ G.HasCycleOfLength m)
    (hBcyc : ¬ B₀.HasCycleOfLength ℓ) :
    ∃ (n' : ℕ) (G' : SimpleGraph (Fin n')),
      G'.IsTopologicallyPlanar ∧
      (n' : ℝ) = ((Finset.univ.filter fun v : V ↦ G.degree v = 2).card : ℝ) *
          ((Nat.card W₀ : ℝ) - 1) +
        ((Finset.univ.filter fun v : V ↦ G.degree v = 3).card : ℝ) *
          ((Nat.card W₀ : ℝ) - 3 / 2) ∧
      G'.edgeSet.ncard = Nat.card V * B₀.edgeSet.ncard ∧
      ¬ G'.HasCycleOfLength ℓ ∧
      (3 ≤ ℓ → (cycleGraph ℓ).Free G') := by
  let O := OuterFacePorts.ofTriangularFace (P := P) (B := fun _ ↦ B₀) (PB := fun _ ↦ PB₀)
    hdeg (fun _ ↦ d₀) (fun _ ↦ htri) (fun _ ↦ hne₂) (fun _ ↦ hne₃)
  let _ : Fintype (GadgetSubVert O) := Fintype.ofFinite _
  let n' := Nat.card (GadgetSubVert O)
  let e : GadgetSubVert O ≃ Fin n' := Finite.equivFin (GadgetSubVert O)
  let G' : SimpleGraph (Fin n') := (gadgetSubstitute O).map e.toEmbedding
  let iso : gadgetSubstitute O ≃g G' := Iso.map e (gadgetSubstitute O)
  refine ⟨n', G', ?_, ?_, ?_, ?_, ?_⟩
  · exact iso.isTopologicallyPlanar_iff.mp
      (isTopologicallyPlanar_gadgetSubstitute O hconn (fun _ ↦ hBconn))
  · exact card_gadgetSubVert_uniform_real O hdeg
  · rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq]
    exact ncard_edgeSet_gadgetSubstitute_uniform O
  · rw [← iso.hasCycleOfLength_iff]
    exact not_hasCycleOfLength_gadgetSubstitute O ℓ hGcyc (fun _ ↦ hBcyc)
  · intro hℓ
    exact (cycleGraph_free_iff_not_hasCycleOfLength hℓ).mpr
      (by
        rw [← iso.hasCycleOfLength_iff]
        exact not_hasCycleOfLength_gadgetSubstitute O ℓ hGcyc (fun _ ↦ hBcyc))

end CyclePreservation

end SimpleGraph
