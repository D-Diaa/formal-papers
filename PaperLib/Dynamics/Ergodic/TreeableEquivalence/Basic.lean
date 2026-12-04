module

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Dynamics.OrbitEquivalence.EssentiallyFree
import PaperLib.SetTheory.Descriptive.BorelGraph

/-!
# Borel Treeings and Treeable Countable Borel Equivalence Relations

This module develops Borel graphings (`PaperLib.Setoid.IsGraphing`), Borel treeings
(`PaperLib.Setoid.IsTreeing`), and treeable countable Borel equivalence relations
(`PaperLib.Setoid.IsTreeableBorel`), together with connected-fiber tree contractions
(`PaperLib.SimpleGraph.retractGraph`, `PaperLib.SimpleGraph.IsTree.retractGraph`), permanence
under measurable orbit equivalence, smoothness, measurable subtype restriction, and Borel
reducibility (`PaperLib.Setoid.BorelReducible.isTreeableBorel`), and concrete positive and negative
benchmarks (`Multiplicative ℤ` free actions, `TauCeti.eZero`, and `⊤` on `ℝ`) under standard
Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.retractGraph`, `PaperLib.SimpleGraph.IsAcyclic.retractGraph`,
  `PaperLib.SimpleGraph.IsTree.retractGraph`: quotient simple graph along a vertex map and
  preservation of acyclicity and tree structure under connected-fiber retractions.
- `PaperLib.Setoid.IsGraphing`, `PaperLib.Setoid.IsTreeing`,
  `PaperLib.Setoid.isTreeing_iff_forall_induce_isTree`, `PaperLib.Setoid.IsTreeableBorel`:
  Borel graphings, Borel treeings (characterized both globally via `SimpleGraph.IsAcyclic` and
  classwise via `SimpleGraph.IsTree`), and treeable countable Borel equivalence relations.
- `PaperLib.Setoid.isTreeableBorel_bot`,
  `PaperLib.Setoid.MeasurableOrbitEquiv.isTreeableBorel_iff`,
  `PaperLib.Setoid.IsSmooth.isTreeableBorel`, `PaperLib.Setoid.IsTreeableBorel.subtype`,
  `PaperLib.Setoid.BorelReducible.isTreeableBorel`,
  `PaperLib.Setoid.BorelBireducible.isTreeableBorel_iff`: permanence properties of treeability.
- `PaperLib.Setoid.isTreeableBorel_orbitRel_int`, `PaperLib.Setoid.isTreeableBorel_eZero`,
  `PaperLib.Setoid.not_isTreeableBorel_top_real`: positive and negative treeability benchmarks.

## References

- A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Springer, 2004,
  DOI `10.1007/b99421`.
- A. S. Kechris, *Global Aspects of Ergodic Group Actions*, American Mathematical Society, 2010,
  DOI `10.1090/surv/160`.
- S. Adams, "Trees and amenable equivalence relations", *Ergodic Theory and Dynamical Systems*,
  1990, DOI `10.1017/s0143385700005368`.
- S. Jackson, A. S. Kechris, and A. Louveau, "Countable Borel equivalence relations",
  *Journal of Mathematical Logic*, 2002, DOI `10.1142/s0219061302000138`.
-/

public section

open Descriptive Filter Function MeasureTheory Set

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section RetractGraph

variable {V W : Type*}

/-- Contraction `retractGraph G ρ` of a simple graph `G : SimpleGraph V` along a map `ρ : V → W`,
connecting distinct `a₁ ≠ a₂` in `W` whenever some `G`-edge connects `ρ ⁻¹' {a₁}` to
`ρ ⁻¹' {a₂}`. -/
@[expose] def retractGraph (G : SimpleGraph V) (ρ : V → W) : SimpleGraph W where
  Adj a₁ a₂ := a₁ ≠ a₂ ∧ ∃ u v : V, G.Adj u v ∧ ρ u = a₁ ∧ ρ v = a₂
  symm := ⟨fun _ _ ⟨hne, u, v, hadj, hu, hv⟩ ↦ ⟨hne.symm, v, u, hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma retractGraph_def (G : SimpleGraph V) (ρ : V → W) (a₁ a₂ : W) :
    (retractGraph G ρ).Adj a₁ a₂ =
      (a₁ ≠ a₂ ∧ ∃ u v : V, G.Adj u v ∧ ρ u = a₁ ∧ ρ v = a₂) := rfl

@[simp, grind =]
lemma retractGraph_adj {G : SimpleGraph V} {ρ : V → W} {a₁ a₂ : W} :
    (retractGraph G ρ).Adj a₁ a₂ ↔
      a₁ ≠ a₂ ∧ ∃ u v : V, G.Adj u v ∧ ρ u = a₁ ∧ ρ v = a₂ := Iff.rfl

private lemma reachable_retractGraph_of_walk {G : SimpleGraph V} (ρ : V → W) {x y : V}
    (w : G.Walk x y) : (retractGraph G ρ).Reachable (ρ x) (ρ y) := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x z y hadj _ ih =>
    by_cases hxz : ρ x = ρ z
    · rwa [hxz]
    · exact (Adj.reachable (retractGraph_adj.mpr ⟨hxz, x, z, hadj, rfl, rfl⟩)).trans ih

private lemma exists_fiber_walk_avoiding_edge {G : SimpleGraph V} {ρ : V → W}
    (hconn : ∀ b : W, (G.induce {v : V | ρ v = b}).Preconnected) {b₀ b₁ : W} (hb : b₀ ≠ b₁)
    {c : W} {u₁ u₂ : V} (hu₁ : ρ u₁ = c) (hu₂ : ρ u₂ = c) :
    ∃ q : G.Walk u₁ u₂, ∀ e ∈ q.edges, Sym2.map ρ e ≠ s(b₀, b₁) := by
  obtain ⟨q₀⟩ := hconn c ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  let hom : G.induce {v : V | ρ v = c} →g G := ⟨Subtype.val, fun h ↦ h⟩
  refine ⟨q₀.map hom, fun e he ↦ ?_⟩
  simp only [Walk.edges_map, List.mem_map] at he
  obtain ⟨e', _, rfl⟩ := he
  induction e' with
  | _ x y =>
    have hx : ρ (hom x) = c := x.2
    have hy : ρ (hom y) = c := y.2
    intro hmap
    simp only [Sym2.map_mk, hx, hy, Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hb rfl

private lemma exists_lift_walk_deleteEdge {G : SimpleGraph V} {ρ : V → W}
    (hconn : ∀ b : W, (G.induce {v : V | ρ v = b}).Preconnected) {b₀ b₁ : W} (hb : b₀ ≠ b₁)
    {c₁ c₂ : W} (p : ((retractGraph G ρ).deleteEdges {s(b₀, b₁)}).Walk c₁ c₂) :
    ∀ {u₁ u₂ : V}, ρ u₁ = c₁ → ρ u₂ = c₂ →
      ∃ q : G.Walk u₁ u₂, ∀ e ∈ q.edges, Sym2.map ρ e ≠ s(b₀, b₁) := by
  induction p with
  | @nil c =>
    intro u₁ u₂ hu₁ hu₂
    exact exists_fiber_walk_avoiding_edge hconn hb hu₁ hu₂
  | @cons c₁ c' c₂ hadj_del _ ih =>
    intro u₁ u₂ hu₁ hu₂
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
    obtain ⟨⟨_, x, y, hadj_xy, hx, hy⟩, hne_edge⟩ := hadj_del
    obtain ⟨q₁, hq₁⟩ := exists_fiber_walk_avoiding_edge hconn hb hu₁ hx
    obtain ⟨q₂, hq₂⟩ := ih hy hu₂
    refine ⟨q₁.append (Walk.cons hadj_xy q₂), fun e he ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he
    rcases he with he₁ | rfl | he₂
    · exact hq₁ e he₁
    · simpa [hx, hy] using hne_edge
    · exact hq₂ e he₂

/-- Contracting an acyclic graph `G` along any map `ρ : V → W` with preconnected fibers preserves
acyclicity. -/
theorem IsAcyclic.retractGraph {G : SimpleGraph V} (hG : G.IsAcyclic) {ρ : V → W}
    (hconn : ∀ b : W, (G.induce {v : V | ρ v = b}).Preconnected) :
    (retractGraph G ρ).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro b₀ b₁ ⟨hb, u₀, v₀, hadj_uv₀, hu₀, hv₀⟩
  rw [isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨W₀, hW₀⟩ := exists_lift_walk_deleteEdge hconn hb p hu₀ hv₀
  have hnotmem : s(u₀, v₀) ∉ W₀.edges := fun hmem ↦
    hW₀ s(u₀, v₀) hmem (by simp [hu₀, hv₀])
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hadj_uv₀)
    ⟨W₀.toDeleteEdge s(u₀, v₀) hnotmem⟩

/-- **Connected-fiber tree retraction**: if `G : SimpleGraph V` is a tree and `ρ : V → A` retracts
`V` onto `A : Set V` (`ρ a.1 = a`) so that every fiber `{v : V | ρ v = a}` induces a connected
subgraph of `G`, then `retractGraph G ρ` is a tree on `A`. -/
theorem IsTree.retractGraph {G : SimpleGraph V} (hG : G.IsTree) {A : Set V} {ρ : V → A}
    (hret : ∀ a : A, ρ a.1 = a) (hconn : ∀ a : A, (G.induce {v : V | ρ v = a}).Connected) :
    (retractGraph G ρ).IsTree := by
  have : Nonempty A := hG.connected.nonempty.map ρ
  refine ⟨⟨fun a₁ a₂ ↦ ?_⟩,
    IsAcyclic.retractGraph hG.isAcyclic fun a ↦ (hconn a).preconnected⟩
  obtain ⟨w⟩ := hG.connected a₁.1 a₂.1
  simpa [hret a₁, hret a₂] using reachable_retractGraph_of_walk ρ w

private lemma not_isCycle_of_isAcyclic_induce {G : SimpleGraph V} {s : Set V}
    (hs : (G.induce s).IsAcyclic) {x : V} {c : G.Walk x x}
    (hc_mem : ∀ z ∈ c.support, z ∈ s) (hc : c.IsCycle) : False := by
  let c' := c.induce s hc_mem
  let emb : G.induce s ↪g G := Embedding.induce s
  have hmap : c'.map emb.toHom = c := Walk.map_induce c hc_mem
  refine hs c' (Walk.isCycle_def _ |>.mpr ⟨⟨?_⟩, ?_, ?_⟩)
  · have hed : c.edges = c'.edges.map (Sym2.map emb.toHom) :=
      (congrArg Walk.edges hmap.symm).trans (Walk.edges_map emb.toHom c')
    exact List.Nodup.of_map _ (hed ▸ hc.edges_nodup)
  · rintro hnil
    rw [hnil] at hmap
    exact hc.ne_nil hmap.symm
  · have hsup0 : c.support = c'.support.map emb.toHom :=
      (congrArg Walk.support hmap.symm).trans (Walk.support_map emb.toHom c')
    have hsup : c.support.tail = c'.support.tail.map emb.toHom :=
      (congrArg List.tail hsup0).trans List.map_tail.symm
    exact List.Nodup.of_map _ (hsup ▸ hc.support_nodup)

private lemma isBridge_of_unique_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (hleaf : (∀ z, G.Adj u z → z = v) ∨ (∀ z, G.Adj v z → z = u)) : G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  rcases hleaf with hu_unique | hv_unique
  · cases p with
    | nil => exact hadj.ne rfl
    | @cons _ z _ hadj_del _ =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
      obtain rfl : z = v := hu_unique z hadj_del.1
      exact hadj_del.2 rfl
  · cases p.reverse with
    | nil => exact hadj.ne rfl
    | @cons _ z _ hadj_del _ =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
      obtain rfl : z = u := hv_unique z hadj_del.1
      exact hadj_del.2 Sym2.eq_swap

end RetractGraph

end PaperLib.SimpleGraph

namespace PaperLib.Setoid

open _root_.Setoid

section Defs

variable {X : Type*} [MeasurableSpace X]

/-- A simple graph `G : SimpleGraph X` is a **Borel graphing** (`IsGraphing R G`) of an
equivalence relation `R : Setoid X` if `R` is countable Borel, `G` is a Borel graph, and the
connected components of `G` coincide with the equivalence classes of `R`
(`G.reachableSetoid = R`). -/
@[expose] def IsGraphing (R : Setoid X) (G : SimpleGraph X) : Prop :=
  R.IsCountableBorel ∧ G.IsBorelGraph ∧ G.reachableSetoid = R

lemma isGraphing_def (R : Setoid X) (G : SimpleGraph X) :
    IsGraphing R G = (R.IsCountableBorel ∧ G.IsBorelGraph ∧ G.reachableSetoid = R) := rfl

@[grind =]
lemma isGraphing_iff {R : Setoid X} {G : SimpleGraph X} :
    IsGraphing R G ↔ R.IsCountableBorel ∧ G.IsBorelGraph ∧ G.reachableSetoid = R := Iff.rfl

/-- An equivalence relation admitting a Borel graphing is countable Borel. -/
lemma IsGraphing.isCountableBorel {R : Setoid X} {G : SimpleGraph X} (h : IsGraphing R G) :
    R.IsCountableBorel := h.1

/-- An equivalence relation admitting a Borel graphing is Borel. -/
lemma IsGraphing.isBorel {R : Setoid X} {G : SimpleGraph X} (h : IsGraphing R G) :
    R.IsBorel := h.1.isBorel

/-- A Borel graphing of `R` is a Borel graph. -/
lemma IsGraphing.isBorelGraph {R : Setoid X} {G : SimpleGraph X} (h : IsGraphing R G) :
    G.IsBorelGraph := h.2.1

/-- The connected-component setoid of a Borel graphing of `R` equals `R`. -/
lemma IsGraphing.reachableSetoid_eq {R : Setoid X} {G : SimpleGraph X} (h : IsGraphing R G) :
    G.reachableSetoid = R := h.2.2

/-- Two vertices are `G`-reachable under a Borel graphing `G` of `R` iff they are `R`-related. -/
lemma IsGraphing.reachable_iff {R : Setoid X} {G : SimpleGraph X} (h : IsGraphing R G)
    {x y : X} : G.Reachable x y ↔ R x y := by
  change G.reachableSetoid x y ↔ R x y
  rw [h.reachableSetoid_eq]

/-- Every edge of a Borel graphing of `R` stays inside a single `R`-equivalence class. -/
lemma IsGraphing.rel_of_adj {R : Setoid X} {G : SimpleGraph X} (h : IsGraphing R G)
    {x y : X} (hadj : G.Adj x y) : R x y :=
  h.reachable_iff.mp hadj.reachable

/-- A simple graph `G : SimpleGraph X` is a **Borel treeing** (`IsTreeing R G`) of `R : Setoid X`
if `G` is an acyclic Borel graphing of `R`. -/
@[expose] def IsTreeing (R : Setoid X) (G : SimpleGraph X) : Prop :=
  IsGraphing R G ∧ G.IsAcyclic

lemma isTreeing_def (R : Setoid X) (G : SimpleGraph X) :
    IsTreeing R G = (IsGraphing R G ∧ G.IsAcyclic) := rfl

@[grind =]
lemma isTreeing_iff {R : Setoid X} {G : SimpleGraph X} :
    IsTreeing R G ↔ IsGraphing R G ∧ G.IsAcyclic := Iff.rfl

/-- Every Borel treeing of `R` is a Borel graphing of `R`. -/
lemma IsTreeing.isGraphing {R : Setoid X} {G : SimpleGraph X} (h : IsTreeing R G) :
    IsGraphing R G := h.1

/-- Every Borel treeing is an acyclic simple graph. -/
lemma IsTreeing.isAcyclic {R : Setoid X} {G : SimpleGraph X} (h : IsTreeing R G) :
    G.IsAcyclic := h.2

/-- An equivalence relation admitting a Borel treeing is countable Borel. -/
lemma IsTreeing.isCountableBorel {R : Setoid X} {G : SimpleGraph X} (h : IsTreeing R G) :
    R.IsCountableBorel := h.1.isCountableBorel

/-- An equivalence relation admitting a Borel treeing is Borel. -/
lemma IsTreeing.isBorel {R : Setoid X} {G : SimpleGraph X} (h : IsTreeing R G) :
    R.IsBorel := h.1.isBorel

/-- A Borel treeing is a Borel graph. -/
lemma IsTreeing.isBorelGraph {R : Setoid X} {G : SimpleGraph X} (h : IsTreeing R G) :
    G.IsBorelGraph := h.1.isBorelGraph

/-- The connected-component setoid of a Borel treeing of `R` equals `R`. -/
lemma IsTreeing.reachableSetoid_eq {R : Setoid X} {G : SimpleGraph X} (h : IsTreeing R G) :
    G.reachableSetoid = R := h.1.reachableSetoid_eq

/-- Classwise tree characterization of `PaperLib.Setoid.IsTreeing`: `G` is a Borel treeing of `R`
if and only if `R` is countable Borel, `G` is a Borel graph with `G.reachableSetoid = R`, and `G`
induces a tree on every `R`-equivalence class `{y : X | R x y}`. -/
theorem isTreeing_iff_forall_induce_isTree {R : Setoid X} {G : SimpleGraph X} :
    IsTreeing R G ↔
      R.IsCountableBorel ∧ G.IsBorelGraph ∧ G.reachableSetoid = R ∧
        ∀ x : X, (G.induce {y : X | R x y}).IsTree := by
  refine ⟨fun ⟨hgr, hacyc⟩ ↦ ⟨hgr.isCountableBorel, hgr.isBorelGraph, hgr.reachableSetoid_eq,
    fun x ↦ ?_⟩, fun ⟨hcnt, hbg, hreach, htree⟩ ↦ ⟨⟨hcnt, hbg, hreach⟩, ?_⟩⟩
  · have : Nonempty {y : X | R x y} := ⟨⟨x, R.refl x⟩⟩
    refine ⟨⟨fun u v ↦ ?_⟩, hacyc.induce {y : X | R x y}⟩
    have huv : G.Reachable u.1 v.1 := hgr.reachable_iff.mpr (R.trans (R.symm u.2) v.2)
    obtain ⟨w⟩ := huv
    have hw : ∀ z ∈ w.support, z ∈ {y : X | R x y} := fun z hz ↦
      R.trans u.2 (hgr.reachable_iff.mp (w.reachable_of_mem_support w.start_mem_support hz))
    exact ⟨w.induce {y : X | R x y} hw⟩
  · intro x c hc
    have hgr : IsGraphing R G := ⟨hcnt, hbg, hreach⟩
    exact SimpleGraph.not_isCycle_of_isAcyclic_induce (htree x).isAcyclic
      (fun z hz ↦ hgr.reachable_iff.mp (c.reachable_of_mem_support c.start_mem_support hz)) hc

/-- An equivalence relation `R : Setoid X` on a measurable space `X` is **treeable Borel**
(`IsTreeableBorel R`) if it admits a Borel treeing `G : SimpleGraph X` (which in particular forces
`R` to be a countable Borel equivalence relation). -/
@[expose] def IsTreeableBorel (R : Setoid X) : Prop :=
  ∃ G : SimpleGraph X, IsTreeing R G

lemma isTreeableBorel_def (R : Setoid X) :
    IsTreeableBorel R = ∃ G : SimpleGraph X, IsTreeing R G := rfl

@[grind =]
lemma isTreeableBorel_iff {R : Setoid X} :
    IsTreeableBorel R ↔ ∃ G : SimpleGraph X, IsTreeing R G := Iff.rfl

/-- Every treeable Borel equivalence relation is countable Borel. -/
theorem IsTreeableBorel.isCountableBorel {R : Setoid X} (h : IsTreeableBorel R) :
    R.IsCountableBorel :=
  let ⟨_, hG⟩ := h; hG.isCountableBorel

/-- Every treeable Borel equivalence relation is Borel. -/
theorem IsTreeableBorel.isBorel {R : Setoid X} (h : IsTreeableBorel R) :
    R.IsBorel := h.isCountableBorel.isBorel

end Defs

section BasicPermanence

/-- In a measurable space with measurable diagonal, equality `⊥ : Setoid X` is treeable Borel,
treeed by the empty graph `⊥ : SimpleGraph X`. -/
theorem isTreeableBorel_bot {X : Type*} [MeasurableSpace X] [MeasurableEq X] :
    IsTreeableBorel (⊥ : Setoid X) := by
  refine ⟨⊥, ⟨⟨isFiniteBorel_bot.isCountableBorel, SimpleGraph.isBorelGraph_bot, ?_⟩,
    SimpleGraph.isAcyclic_bot⟩⟩
  ext x y
  exact SimpleGraph.reachable_bot

private lemma isTreeableBorel_of_measurableOrbitEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y} (Φ : MeasurableOrbitEquiv E F)
    (hE : IsTreeableBorel E) : IsTreeableBorel F := by
  obtain ⟨G, ⟨hcntE, hbgG, hreachG⟩, hacycG⟩ := hE
  let H : SimpleGraph Y := G.comap Φ.toMeasurableEquiv.symm.toEquiv
  have hcntF : F.IsCountableBorel := Φ.isCountableBorel_iff.mp hcntE
  have hbgH : H.IsBorelGraph := by
    have hpre : {p : Y × Y | H.Adj p.1 p.2} =
        Prod.map Φ.symm Φ.symm ⁻¹' {p : X × X | G.Adj p.1 p.2} := rfl
    rw [SimpleGraph.isBorelGraph_iff, hpre]
    exact hbgG.preimage
      (Φ.toMeasurableEquiv.symm.measurable.prodMap Φ.toMeasurableEquiv.symm.measurable)
  have hreachH : H.reachableSetoid = F := by
    let iso : H ≃g G := ⟨Φ.toMeasurableEquiv.symm.toEquiv, Iff.rfl⟩
    ext y₁ y₂
    change H.Reachable y₁ y₂ ↔ F y₁ y₂
    rw [← iso.reachable_iff]
    have h1 : G.Reachable (Φ.symm y₁) (Φ.symm y₂) ↔ E (Φ.symm y₁) (Φ.symm y₂) := by
      change G.reachableSetoid (Φ.symm y₁) (Φ.symm y₂) ↔ E (Φ.symm y₁) (Φ.symm y₂)
      rw [hreachG]
    exact h1.trans (Φ.symm.rel_iff' y₁ y₂).symm
  have hacycH : H.IsAcyclic :=
    hacycG.of_comap Φ.toMeasurableEquiv.symm.toEquiv.toEmbedding
  exact ⟨H, ⟨hcntF, hbgH, hreachH⟩, hacycH⟩

/-- A measurable orbit equivalence preserves and reflects `PaperLib.Setoid.IsTreeableBorel`. -/
theorem MeasurableOrbitEquiv.isTreeableBorel_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y} (Φ : MeasurableOrbitEquiv E F) :
    IsTreeableBorel E ↔ IsTreeableBorel F :=
  ⟨isTreeableBorel_of_measurableOrbitEquiv Φ, isTreeableBorel_of_measurableOrbitEquiv Φ.symm⟩

/-- Every smooth countable Borel equivalence relation on a standard Borel space is treeable Borel
(treeed by a Borel star forest centered at a Lusin–Novikov class selector). -/
theorem IsSmooth.isTreeableBorel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (hcnt : R.IsCountableBorel) (hS : R.IsSmooth) : IsTreeableBorel R := by
  by_cases hne : Nonempty X
  · obtain ⟨f, hf_meas, hf_iff⟩ := isSmooth_iff.mp hS
    let Γ : Set ((ℕ → Bool) × X) := fiberGraph f Set.univ
    have hΓ_meas : MeasurableSet Γ := hf_meas.measurableSet_fiberGraph MeasurableSet.univ
    have hΓ_cnt : ∀ y : ℕ → Bool, (verticalSection Γ y).Countable := fun y ↦ by
      rw [verticalSection_fiberGraph, Set.univ_inter]
      by_cases hy : (f ⁻¹' {y}).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hy
        refine (hcnt.countable_equivClass x₀).mono fun x hx ↦ ?_
        exact (hf_iff x₀ x).mpr (hx₀.trans hx.symm)
      · rw [Set.not_nonempty_iff_eq_empty.mp hy]
        exact Set.countable_empty
    obtain ⟨P, hP_meas, hP_sec, hP_union⟩ :=
      hΓ_meas.exists_countable_encard_verticalSection_le_one hΓ_cnt
    let sel : (ℕ → Bool) → X := countableUnionSelector P
    have hsel_meas : Measurable sel :=
      measurable_countableUnionSelector hP_meas (M := fun _ ↦ 1) hP_sec
    let c : X → X := fun x ↦ sel (f x)
    have hc_meas : Measurable c := hsel_meas.comp hf_meas
    have hfc : ∀ x : X, f (c x) = f x := fun x ↦ by
      have hx_mem : f x ∈ Prod.fst '' (⋃ n : ℕ, P n) := by
        rw [hP_union, fst_image_fiberGraph]
        exact ⟨x, Set.mem_univ x, rfl⟩
      have hmem := mem_iUnion_countableUnionSelector
        (fun n y ↦ Set.finite_of_encard_le_coe (hP_sec n y)) hx_mem
      rw [hP_union] at hmem
      exact hmem.2
    have hcc : ∀ x : X, c (c x) = c x := fun x ↦ congrArg sel (hfc x)
    have hrel_iff : ∀ x y : X, R x y ↔ c x = c y := fun x y ↦ by
      rw [hf_iff]
      exact ⟨fun h ↦ congrArg sel h, fun h ↦ (hfc x).symm.trans ((congrArg f h).trans (hfc y))⟩
    let G : SimpleGraph X :=
      { Adj := fun x y ↦ x ≠ y ∧ (x = c y ∨ y = c x)
        symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have hbgG : G.IsBorelGraph := by
      have heq : {p : X × X | G.Adj p.1 p.2} =
          {p : X × X | p.1 = p.2}ᶜ ∩
          ({p : X × X | p.1 = c p.2} ∪ {p : X × X | p.2 = c p.1}) := rfl
      rw [SimpleGraph.isBorelGraph_iff, heq]
      exact (Measurable.measurableSet_eq_of_standardBorel
          (measurable_fst (α := X) (β := X)) (measurable_snd (α := X) (β := X))).compl.inter
        ((Measurable.measurableSet_eq_of_standardBorel
            (measurable_fst (α := X) (β := X)) (hc_meas.comp measurable_snd)).union
          (Measurable.measurableSet_eq_of_standardBorel
            (measurable_snd (α := X) (β := X)) (hc_meas.comp measurable_fst)))
    have hadj_c : ∀ x : X, x ≠ c x → G.Adj x (c x) := fun x hne ↦ ⟨hne, Or.inr rfl⟩
    have hwalk_rel : ∀ {x y : X}, G.Walk x y → R x y := by
      intro x y w
      induction w with
      | nil => exact R.refl _
      | @cons u v z hadj _ ih =>
        have huv : R u v := by
          rcases hadj.2 with rfl | rfl
          · exact R.symm ((hrel_iff v (c v)).mpr (hcc v).symm)
          · exact (hrel_iff u (c u)).mpr (hcc u).symm
        exact R.trans huv ih
    have hreachG : G.reachableSetoid = R := by
      ext x y
      change G.Reachable x y ↔ R x y
      refine ⟨fun ⟨w⟩ ↦ hwalk_rel w, fun hxy ↦ ?_⟩
      have hcx : G.Reachable x (c x) := by
        by_cases hx : x = c x
        · rw [← hx]
        · exact (hadj_c x hx).reachable
      have hcy : G.Reachable y (c y) := by
        by_cases hy : y = c y
        · rw [← hy]
        · exact (hadj_c y hy).reachable
      rw [(hrel_iff x y).mp hxy] at hcx
      exact hcx.trans hcy.symm
    have hacycG : G.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      intro u v hadj
      refine SimpleGraph.isBridge_of_unique_adj hadj ?_
      rcases hadj with ⟨hne_uv, rfl | rfl⟩
      · right
        intro z ⟨_, hzc⟩
        rcases hzc with rfl | rfl
        · exact (hne_uv (hcc z)).elim
        · rfl
      · left
        intro z ⟨_, hzc⟩
        rcases hzc with rfl | rfl
        · exact (hne_uv (hcc z).symm).elim
        · rfl
    exact ⟨G, ⟨hcnt, hbgG, hreachG⟩, hacycG⟩
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    have : MeasurableEq X := ⟨by convert MeasurableSet.empty; ext p; exact hemp.elim p.1⟩
    have hbot : R = ⊥ := by ext x; exact hemp.elim x
    exact hbot ▸ isTreeableBorel_bot

end BasicPermanence

section SubtypeAndReducibility

private def retractDomainSeq {X : Type*} (G : SimpleGraph X) (g : ℕ → X → X) (A : Set X) :
    ℕ → Set X
  | 0 => A
  | k + 1 =>
    retractDomainSeq G g A k ∪
      ⋃ n : ℕ, {x : X | G.Adj x (g n x) ∧ g n x ∈ retractDomainSeq G g A k}

private noncomputable def retractStageSeq {X : Type*} (G : SimpleGraph X) (g : ℕ → X → X)
    (A : Set X) : ℕ → X → X
  | 0, x => x
  | k + 1, x =>
    @ite _ (x ∈ retractDomainSeq G g A k) (Classical.propDecidable _)
      (retractStageSeq G g A k x)
      (@dite _ (∃ n : ℕ, G.Adj x (g n x) ∧ g n x ∈ retractDomainSeq G g A k)
        (Classical.propDecidable _)
        (fun hex ↦ retractStageSeq G g A k (g (@Nat.find _ (Classical.decPred _) hex) x))
        (fun _ ↦ x))

private lemma retractDomainSeq_subset_succ {X : Type*} (G : SimpleGraph X) (g : ℕ → X → X)
    (A : Set X) (k : ℕ) :
    retractDomainSeq G g A k ⊆ retractDomainSeq G g A (k + 1) :=
  Set.subset_union_left

private lemma retractDomainSeq_mono {X : Type*} (G : SimpleGraph X) (g : ℕ → X → X)
    (A : Set X) : Monotone (retractDomainSeq G g A) :=
  monotone_nat_of_le_succ (retractDomainSeq_subset_succ G g A)

private lemma retractStageSeq_eq_of_mem {X : Type*} (G : SimpleGraph X) (g : ℕ → X → X)
    (A : Set X) {j k : ℕ} (hjk : j ≤ k) {x : X} (hx : x ∈ retractDomainSeq G g A j) :
    retractStageSeq G g A k x = retractStageSeq G g A j x := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    rfl
  | succ k ih =>
    rcases Nat.of_le_succ hjk with hle | rfl
    · have hxk : x ∈ retractDomainSeq G g A k := retractDomainSeq_mono G g A hle hx
      dsimp only [retractStageSeq]
      split_ifs
      exact ih hle
    · rfl

private lemma retractStageSeq_mem_and_walk {X : Type*} (G : SimpleGraph X) (g : ℕ → X → X)
    (A : Set X) (k : ℕ) :
    ∀ {x : X}, x ∈ retractDomainSeq G g A k →
      retractStageSeq G g A k x ∈ A ∧
        ∃ w : G.Walk x (retractStageSeq G g A k x),
          ∀ z ∈ w.support, z ∈ retractDomainSeq G g A k ∧
            retractStageSeq G g A k z = retractStageSeq G g A k x := by
  induction k with
  | zero =>
    intro x hx
    refine ⟨hx, SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
    change z ∈ [x] at hz
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨hx, rfl⟩
  | succ k ih =>
    intro x hx
    by_cases hxk : x ∈ retractDomainSeq G g A k
    · have hstx : retractStageSeq G g A (k + 1) x = retractStageSeq G g A k x :=
        retractStageSeq_eq_of_mem G g A (Nat.le_succ k) hxk
      obtain ⟨hA_mem, w, hw⟩ := ih hxk
      refine ⟨hstx ▸ hA_mem, w.copy rfl hstx.symm, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨hzk, hstz⟩ := hw z hz
      exact ⟨retractDomainSeq_subset_succ G g A k hzk,
        (retractStageSeq_eq_of_mem G g A (Nat.le_succ k) hzk).trans (hstz.trans hstx.symm)⟩
    · have hex : ∃ n : ℕ, G.Adj x (g n x) ∧ g n x ∈ retractDomainSeq G g A k := by
        rcases hx with hxk' | h_un
        · exact (hxk hxk').elim
        · exact Set.mem_iUnion.mp h_un
      let n₀ := @Nat.find _ (Classical.decPred _) hex
      obtain ⟨hadj₀, hmem₀⟩ := @Nat.find_spec _ (Classical.decPred _) hex
      have hstx : retractStageSeq G g A (k + 1) x = retractStageSeq G g A k (g n₀ x) := by
        dsimp only [retractStageSeq]
        split_ifs
        rfl
      obtain ⟨hA_mem, w, hw⟩ := ih hmem₀
      refine ⟨hstx ▸ hA_mem, SimpleGraph.Walk.cons hadj₀ (w.copy rfl hstx.symm), fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨hx, rfl⟩
      · rw [SimpleGraph.Walk.support_copy] at hz'
        obtain ⟨hzk, hstz⟩ := hw z hz'
        exact ⟨retractDomainSeq_subset_succ G g A k hzk,
          (retractStageSeq_eq_of_mem G g A (Nat.le_succ k) hzk).trans (hstz.trans hstx.symm)⟩

private lemma measurableSet_and_measurable_retractStageSeq {X : Type*} [MeasurableSpace X]
    {G : SimpleGraph X} (hbg : G.IsBorelGraph) {g : ℕ → X → X}
    (hg_meas : ∀ n : ℕ, Measurable (g n)) {A : Set X} (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet (retractDomainSeq G g A k) ∧ Measurable (retractStageSeq G g A k) := by
  induction k with
  | zero => exact ⟨hA, measurable_id⟩
  | succ k ih =>
    obtain ⟨hDk, hρk⟩ := ih
    let B : ℕ → Set X := fun n ↦
      {x : X | G.Adj x (g n x) ∧ g n x ∈ retractDomainSeq G g A k}
    have hB : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
      ((measurable_id.prodMk (hg_meas n)) hbg).inter ((hg_meas n) hDk)
    have hDsucc : MeasurableSet (retractDomainSeq G g A (k + 1)) :=
      hDk.union (MeasurableSet.iUnion hB)
    refine ⟨hDsucc, fun S hS ↦ ?_⟩
    let step : ℕ → Set X := fun n ↦
      (B n \ retractDomainSeq G g A k) \ ⋃ m < n, B m
    have hstep : ∀ n : ℕ, MeasurableSet (step n) := fun n ↦
      ((hB n).diff hDk).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hB m)
    have hpre : retractStageSeq G g A (k + 1) ⁻¹' S =
        (retractDomainSeq G g A k ∩ retractStageSeq G g A k ⁻¹' S) ∪
        (⋃ n : ℕ, step n ∩ (fun x ↦ retractStageSeq G g A k (g n x)) ⁻¹' S) ∪
        ((retractDomainSeq G g A (k + 1))ᶜ ∩ S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_compl_iff]
      by_cases hxk : x ∈ retractDomainSeq G g A k
      · have hval : retractStageSeq G g A (k + 1) x = retractStageSeq G g A k x := by
          dsimp only [retractStageSeq]; split_ifs; rfl
        have hnot_step : ∀ n, x ∉ step n := fun _ h ↦ h.1.2 hxk
        have hmem_succ : x ∈ retractDomainSeq G g A (k + 1) :=
          retractDomainSeq_subset_succ G g A k hxk
        simp [hval, hxk, hnot_step, hmem_succ]
      · by_cases hex : ∃ n : ℕ, G.Adj x (g n x) ∧ g n x ∈ retractDomainSeq G g A k
        · let n₀ := @Nat.find _ (Classical.decPred _) hex
          have hval : retractStageSeq G g A (k + 1) x = retractStageSeq G g A k (g n₀ x) := by
            dsimp only [retractStageSeq]; split_ifs; rfl
          have hmem_succ : x ∈ retractDomainSeq G g A (k + 1) :=
            Or.inr (Set.mem_iUnion.mpr hex)
          have hstep_iff : ∀ n : ℕ, x ∈ step n ↔ n = n₀ := fun n ↦ by
            simp only [step, Set.mem_sdiff, Set.mem_iUnion, not_exists]
            refine ⟨fun ⟨⟨hBn, _⟩, hlt⟩ ↦ le_antisymm
              (not_lt.mp fun h ↦ hlt n₀ h (@Nat.find_spec _ (Classical.decPred _) hex))
              (@Nat.find_min' _ (Classical.decPred _) hex _ hBn), ?_⟩
            rintro rfl
            exact ⟨⟨@Nat.find_spec _ (Classical.decPred _) hex, hxk⟩,
              fun m hm ↦ @Nat.find_min _ (Classical.decPred _) hex _ hm⟩
          simp [hval, hxk, hmem_succ, hstep_iff]
        · have hnot_succ : x ∉ retractDomainSeq G g A (k + 1) := by
            rintro (hxk' | hun)
            · exact hxk hxk'
            · exact hex (Set.mem_iUnion.mp hun)
          have hval : retractStageSeq G g A (k + 1) x = x := by
            dsimp only [retractStageSeq]; split_ifs; rfl
          have hnot_step : ∀ n, x ∉ step n := fun n h ↦ hex ⟨n, h.1.1⟩
          simp [hval, hxk, hnot_succ, hnot_step]
    rw [hpre]
    exact ((hDk.inter (hρk hS)).union
      (MeasurableSet.iUnion fun n ↦ (hstep n).inter ((hρk.comp (hg_meas n)) hS))).union
      (hDsucc.compl.inter hS)

private lemma exists_retractMap_of_isGraphing {X : Type*} [MeasurableSpace X]
    {R : Setoid X} {G : SimpleGraph X} (hgrG : IsGraphing R G) {g : ℕ → X → X}
    (hg_meas : ∀ n : ℕ, Measurable (g n)) (hg_iff : ∀ x y : X, R x y ↔ ∃ n : ℕ, y = g n x)
    {A : Set X} (hA : MeasurableSet A) (a_def : A) :
    ∃ ρ₀ : X → A, Measurable ρ₀ ∧ (∀ a : A, ρ₀ a.1 = a) ∧
      (∀ x : X, (∃ k : ℕ, x ∈ retractDomainSeq G g A k) ↔ ∃ a ∈ A, R x a) ∧
      (∀ ⦃k : ℕ⦄ ⦃x : X⦄, x ∈ retractDomainSeq G g A k →
        (ρ₀ x).1 = retractStageSeq G g A k x) ∧
      (∀ ⦃x : X⦄, (¬ ∃ k : ℕ, x ∈ retractDomainSeq G g A k) → ρ₀ x = a_def) := by
  classical
  let D := retractDomainSeq G g A
  let ρ_st := retractStageSeq G g A
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦
    (measurableSet_and_measurable_retractStageSeq hgrG.isBorelGraph hg_meas hA k).1
  have hρ_meas : ∀ k, Measurable (ρ_st k) := fun k ↦
    (measurableSet_and_measurable_retractStageSeq hgrG.isBorelGraph hg_meas hA k).2
  have hwalk_mem_D : ∀ {u a : X}, a ∈ A → G.Walk u a → ∃ k : ℕ, u ∈ D k := by
    intro u a ha w
    induction w with
    | nil => exact ⟨0, ha⟩
    | @cons x y _ hadj _ ih =>
      obtain ⟨k, hyk⟩ := ih ha
      obtain ⟨n, rfl⟩ := (hg_iff x y).mp (hgrG.rel_of_adj hadj)
      exact ⟨k + 1, Or.inr (Set.mem_iUnion.mpr ⟨n, hadj, hyk⟩)⟩
  have hmem_iUnion_iff : ∀ x : X, (∃ k : ℕ, x ∈ D k) ↔ ∃ a ∈ A, R x a := fun x ↦ by
    refine ⟨fun ⟨k, hxk⟩ ↦ ?_, fun ⟨a, ha, hxa⟩ ↦ ?_⟩
    · obtain ⟨hA_mem, w, _⟩ := retractStageSeq_mem_and_walk G g A k hxk
      exact ⟨ρ_st k x, hA_mem, hgrG.reachable_iff.mp w.reachable⟩
    · obtain ⟨w⟩ := hgrG.reachable_iff.mpr hxa
      exact hwalk_mem_D ha w
  let ρ₀ : X → A := fun x ↦
    if hex : ∃ k : ℕ, x ∈ D k then
      ⟨ρ_st (Nat.find hex) x, (retractStageSeq_mem_and_walk G g A _ (Nat.find_spec hex)).1⟩
    else a_def
  have hρ₀_eq_of_mem : ∀ {k : ℕ} {x : X}, x ∈ D k → (ρ₀ x).1 = ρ_st k x := by
    intro k x hxk
    have hex : ∃ m : ℕ, x ∈ D m := ⟨k, hxk⟩
    dsimp only [ρ₀]
    split_ifs
    exact (retractStageSeq_eq_of_mem G g A (Nat.find_min' hex hxk) (Nat.find_spec hex)).symm
  have hρ₀_ret : ∀ a : A, ρ₀ a.1 = a := fun a ↦ Subtype.ext (hρ₀_eq_of_mem (k := 0) a.2)
  have hρ₀_meas : Measurable ρ₀ := by
    refine Measurable.subtype_mk (fun S hS ↦ ?_)
    let shell : ℕ → Set X
      | 0 => D 0
      | k + 1 => D (k + 1) \ D k
    have hshell : ∀ k, MeasurableSet (shell k) := fun k ↦ by
      cases k with
      | zero => exact hD_meas 0
      | succ k => exact (hD_meas (k + 1)).diff (hD_meas k)
    have hpre : (fun x : X ↦ (ρ₀ x).1) ⁻¹' S =
        (⋃ k : ℕ, shell k ∩ ρ_st k ⁻¹' S) ∪ ((⋃ k : ℕ, D k)ᶜ ∩ {_x : X | a_def.1 ∈ S}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff]
      by_cases hex : ∃ k : ℕ, x ∈ D k
      · let k₀ := Nat.find hex
        have hxk₀ : x ∈ D k₀ := Nat.find_spec hex
        have hsh : x ∈ shell k₀ := by
          cases hk₀ : k₀ with
          | zero => simpa [shell, hk₀] using hxk₀
          | succ m =>
            refine ⟨by simpa [hk₀] using hxk₀, ?_⟩
            have hlt : m < k₀ := by omega
            exact Nat.find_min hex hlt
        refine ⟨fun hxS ↦ Or.inl ⟨k₀, hsh, ?_⟩, ?_⟩
        · rwa [← hρ₀_eq_of_mem hxk₀]
        · rintro (⟨k, hshk, hρS⟩ | ⟨hne_u, _⟩)
          · have hxk : x ∈ D k := by
              cases k with
              | zero => exact hshk
              | succ m => exact hshk.1
            rwa [hρ₀_eq_of_mem hxk]
          · exact (hne_u hex).elim
      · have hval : (ρ₀ x).1 = a_def.1 := by dsimp only [ρ₀]; split_ifs; rfl
        have hnot_sh : ∀ k, x ∉ shell k := fun k hsh ↦ hex ⟨k, by
          cases k with
          | zero => exact hsh
          | succ m => exact hsh.1⟩
        simp [hval, hex, hnot_sh]
    change MeasurableSet ((fun x : X ↦ (ρ₀ x).1) ⁻¹' S)
    rw [hpre]
    exact (MeasurableSet.iUnion fun k ↦ (hshell k).inter ((hρ_meas k) hS)).union
      ((MeasurableSet.iUnion hD_meas).compl.inter (MeasurableSet.const _))
  refine ⟨ρ₀, hρ₀_meas, hρ₀_ret, hmem_iUnion_iff, fun _ _ h ↦ hρ₀_eq_of_mem h, fun _ hnot ↦ ?_⟩
  dsimp only [ρ₀]
  split_ifs with hex
  · exact (hnot hex).elim
  · rfl

/-- **Restriction of a treeable Borel equivalence relation to a measurable subset**: if `R` is
treeable Borel on a standard Borel space `X` and `A : Set X` is measurable, then
`R.comap (Subtype.val : A → X)` is treeable Borel on `A`. -/
theorem IsTreeableBorel.subtype {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {R : Setoid X} (hR : IsTreeableBorel R) {A : Set X} (hA : MeasurableSet A) :
    IsTreeableBorel (R.comap (Subtype.val : A → X)) := by
  have instStdA : StandardBorelSpace A := hA.standardBorel
  by_cases hneA : Nonempty A
  · obtain ⟨a_def⟩ := hneA
    obtain ⟨G, htreeG⟩ := hR
    have hgrG : IsGraphing R G := htreeG.isGraphing
    have htree_cls := (isTreeing_iff_forall_induce_isTree.mp htreeG).2.2.2
    obtain ⟨g, _, hg_meas, hg_iff⟩ := hgrG.isCountableBorel.exists_measurable_generators_id
    obtain ⟨ρ₀, hρ₀_meas, hρ₀_ret, hmem_iUnion_iff, hρ₀_eq_of_mem, hρ₀_of_not_mem⟩ :=
      exists_retractMap_of_isGraphing hgrG hg_meas hg_iff hA a_def
    let D := retractDomainSeq G g A
    let ρ_st := retractStageSeq G g A
    let GA : SimpleGraph A := SimpleGraph.retractGraph G ρ₀
    have hGA_adj_gen : ∀ a₁ a₂ : A, GA.Adj a₁ a₂ ↔
        a₁ ≠ a₂ ∧ ∃ m n : ℕ, G.Adj (g m a₁.1) (g n a₁.1) ∧
          ρ₀ (g m a₁.1) = a₁ ∧ ρ₀ (g n a₁.1) = a₂ := by
      intro a₁ a₂
      rw [SimpleGraph.retractGraph_adj]
      refine and_congr_right fun hne ↦ ⟨?_, fun ⟨m, n, hadj, hm, hn⟩ ↦
        ⟨g m a₁.1, g n a₁.1, hadj, hm, hn⟩⟩
      rintro ⟨u, v, hadj, hu_eq, hv_eq⟩
      have hu_ex : ∃ k : ℕ, u ∈ D k := by
        by_contra hnot
        have hv_not : ¬ ∃ k : ℕ, v ∈ D k := by
          intro hv_ex
          obtain ⟨a, ha, hva⟩ := (hmem_iUnion_iff v).mp hv_ex
          exact hnot ((hmem_iUnion_iff u).mpr ⟨a, ha, R.trans (hgrG.rel_of_adj hadj) hva⟩)
        exact hne (hu_eq.symm.trans
          ((hρ₀_of_not_mem hnot).trans ((hρ₀_of_not_mem hv_not).symm.trans hv_eq)))
      obtain ⟨k, huk⟩ := hu_ex
      obtain ⟨_, w, _⟩ := retractStageSeq_mem_and_walk G g A k huk
      have hrel_u : R a₁.1 u := by
        rw [← hu_eq, hρ₀_eq_of_mem huk]
        exact R.symm (hgrG.reachable_iff.mp w.reachable)
      have hrel_v : R a₁.1 v := R.trans hrel_u (hgrG.rel_of_adj hadj)
      obtain ⟨m, hm⟩ := (hg_iff a₁.1 u).mp hrel_u
      obtain ⟨n, hn⟩ := (hg_iff a₁.1 v).mp hrel_v
      exact ⟨m, n, hm ▸ hn ▸ hadj, hm ▸ hu_eq, hn ▸ hv_eq⟩
    have hbgGA : GA.IsBorelGraph := by
      have heq : {p : A × A | GA.Adj p.1 p.2} =
          {p : A × A | p.1 = p.2}ᶜ ∩
          ⋃ m : ℕ, ⋃ n : ℕ,
            {p : A × A | G.Adj (g m p.1.1) (g n p.1.1)} ∩
            ({p : A × A | ρ₀ (g m p.1.1) = p.1} ∩ {p : A × A | ρ₀ (g n p.1.1) = p.2}) := by
        ext ⟨a₁, a₂⟩; simp [hGA_adj_gen]
      rw [SimpleGraph.isBorelGraph_iff, heq]
      refine (Measurable.measurableSet_eq_of_standardBorel
          (measurable_fst (α := A) (β := A)) (measurable_snd (α := A) (β := A))).compl.inter
        (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun n ↦ ?_)
      have hgm : Measurable (fun p : A × A ↦ g m p.1.1) :=
        (hg_meas m).comp (measurable_subtype_coe.comp measurable_fst)
      have hgn : Measurable (fun p : A × A ↦ g n p.1.1) :=
        (hg_meas n).comp (measurable_subtype_coe.comp measurable_fst)
      exact ((hgm.prodMk hgn) hgrG.isBorelGraph).inter
        (((hρ₀_meas.comp hgm).measurableSet_eq_of_standardBorel measurable_fst).inter
          ((hρ₀_meas.comp hgn).measurableSet_eq_of_standardBorel measurable_snd))
    have hclass_iso : ∀ a₀ : A, (GA.induce {a : A | R a₀.1 a.1}).IsTree := fun a₀ ↦ by
      let C : Set X := {x : X | R a₀.1 x}
      let AC : Set A := {a : A | R a₀.1 a.1}
      let A' : Set C := {x : C | x.1 ∈ A}
      have hC_rel : ∀ x : C, R a₀.1 (ρ₀ x.1).1 := fun x ↦ by
        obtain ⟨k, hxk⟩ := (hmem_iUnion_iff x.1).mpr ⟨a₀.1, a₀.2, R.symm x.2⟩
        obtain ⟨_, w, _⟩ := retractStageSeq_mem_and_walk G g A k hxk
        rw [hρ₀_eq_of_mem hxk]
        exact R.trans x.2 (hgrG.reachable_iff.mp w.reachable)
      let ρC : C → A' := fun x ↦ ⟨⟨(ρ₀ x.1).1, hC_rel x⟩, (ρ₀ x.1).2⟩
      have hρC_ret : ∀ b : A', ρC b.1 = b := fun b ↦ by
        apply Subtype.ext; apply Subtype.ext
        change (ρ₀ b.1.1).1 = b.1.1
        exact congrArg Subtype.val (hρ₀_ret ⟨b.1.1, b.2⟩)
      have hρC_conn : ∀ b : A', ((G.induce C).induce {x : C | ρC x = b}).Connected := fun b ↦ by
        have : Nonempty {x : C | ρC x = b} := ⟨⟨b.1, hρC_ret b⟩⟩
        have hto_b : ∀ x : {x : C | ρC x = b},
            ((G.induce C).induce {x : C | ρC x = b}).Reachable x ⟨b.1, hρC_ret b⟩ := fun x ↦ by
          obtain ⟨k, hxk⟩ := (hmem_iUnion_iff x.1.1).mpr ⟨a₀.1, a₀.2, R.symm x.1.2⟩
          obtain ⟨_, w, hw⟩ := retractStageSeq_mem_and_walk G g A k hxk
          have hρx : ρ₀ x.1.1 = ⟨b.1.1, b.2⟩ :=
            Subtype.ext (congrArg (fun q : A' ↦ q.1.1) x.2)
          have hend : ρ_st k x.1.1 = b.1.1 :=
            (hρ₀_eq_of_mem hxk).symm.trans (congrArg Subtype.val hρx)
          let w₀ : G.Walk x.1.1 b.1.1 := w.copy rfl hend
          have hwC : ∀ z ∈ w₀.support, z ∈ C := fun z hz ↦
            R.trans x.1.2 (hgrG.reachable_iff.mp
              (w₀.reachable_of_mem_support w₀.start_mem_support hz))
          let wC : (G.induce C).Walk x.1 b.1 := w₀.induce C hwC
          have hw_fib : ∀ y ∈ wC.support, y ∈ {x : C | ρC x = b} := fun y hy ↦ by
            have hy_sup : y.1 ∈ w.support := by
              let embC : G.induce C ↪g G := SimpleGraph.Embedding.induce C
              have hmapC : wC.map embC.toHom = w₀ := SimpleGraph.Walk.map_induce w₀ hwC
              have hsupC : (wC.map embC.toHom).support = w.support :=
                (congrArg SimpleGraph.Walk.support hmapC).trans
                  (SimpleGraph.Walk.support_copy w rfl hend)
              have hy0 : embC.toHom y ∈ (wC.map embC.toHom).support := by
                rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hy
              rwa [hsupC] at hy0
            obtain ⟨hyD, hy_eq⟩ := hw y.1 hy_sup
            apply Subtype.ext; apply Subtype.ext
            change (ρ₀ y.1).1 = b.1.1
            rw [hρ₀_eq_of_mem hyD]
            exact hy_eq.trans hend
          exact ⟨wC.induce {x : C | ρC x = b} hw_fib⟩
        exact ⟨fun x₁ x₂ ↦ (hto_b x₁).trans (hto_b x₂).symm⟩
      have htree_ret : (SimpleGraph.retractGraph (G.induce C) ρC).IsTree :=
        SimpleGraph.IsTree.retractGraph (htree_cls a₀.1) hρC_ret hρC_conn
      let eqv : A' ≃ AC :=
        { toFun := fun b ↦ ⟨⟨b.1.1, b.2⟩, b.1.2⟩
          invFun := fun a ↦ ⟨⟨a.1.1, a.2⟩, a.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let iso : SimpleGraph.retractGraph (G.induce C) ρC ≃g GA.induce AC :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro b₁ b₂
            have hlhs := hGA_adj_gen (eqv b₁).1 (eqv b₂).1
            change GA.Adj (eqv b₁).1 (eqv b₂).1 ↔
              (SimpleGraph.retractGraph (G.induce C) ρC).Adj b₁ b₂
            rw [hlhs, SimpleGraph.retractGraph_adj]
            refine ⟨?_, ?_⟩
            · rintro ⟨hne, m, n, hadj, hm, hn⟩
              have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg Subtype.val (congrArg eqv h))
              have hum : R a₀.1 (g m (eqv b₁).1.1) :=
                R.trans b₁.1.2 ((hg_iff b₁.1.1 _).mpr ⟨m, rfl⟩)
              have hun : R a₀.1 (g n (eqv b₁).1.1) :=
                R.trans b₁.1.2 ((hg_iff b₁.1.1 _).mpr ⟨n, rfl⟩)
              refine ⟨hb_ne, ⟨g m b₁.1.1, hum⟩, ⟨g n b₁.1.1, hun⟩, hadj, ?_, ?_⟩
              · apply Subtype.ext; apply Subtype.ext
                change (ρ₀ (g m (eqv b₁).1.1)).1 = (eqv b₁).1.1
                exact congrArg Subtype.val hm
              · apply Subtype.ext; apply Subtype.ext
                change (ρ₀ (g n (eqv b₁).1.1)).1 = (eqv b₂).1.1
                exact congrArg Subtype.val hn
            · rintro ⟨hb_ne, u, v, hadj, hu, hv⟩
              have hne : (eqv b₁).1 ≠ (eqv b₂).1 := fun h ↦ hb_ne (eqv.injective (Subtype.ext h))
              exact (hGA_adj_gen (eqv b₁).1 (eqv b₂).1).mp
                (SimpleGraph.retractGraph_adj.mpr
                  ⟨hne, u.1, v.1, hadj,
                    Subtype.ext (congrArg (fun q : A' ↦ q.1.1) hu),
                    Subtype.ext (congrArg (fun q : A' ↦ q.1.1) hv)⟩) }
      exact iso.isTree_iff.mp htree_ret
    have hwalk_rel_A : ∀ {a₁ a₂ : A}, GA.Walk a₁ a₂ → R a₁.1 a₂.1 := by
      intro a₁ a₂ w
      induction w with
      | nil => exact R.refl _
      | @cons b₁ b₂ _ hadj _ ih =>
        obtain ⟨_, _, n, _, _, hn⟩ := (hGA_adj_gen b₁ b₂).mp hadj
        have hrel_n : R b₁.1 (g n b₁.1) := (hg_iff b₁.1 _).mpr ⟨n, rfl⟩
        obtain ⟨k, hnk⟩ := (hmem_iUnion_iff (g n b₁.1)).mpr ⟨b₁.1, b₁.2, R.symm hrel_n⟩
        obtain ⟨_, wn, _⟩ := retractStageSeq_mem_and_walk G g A k hnk
        have hrel_b₂ : R (g n b₁.1) b₂.1 := by
          rw [← congrArg Subtype.val hn, hρ₀_eq_of_mem hnk]
          exact hgrG.reachable_iff.mp wn.reachable
        exact R.trans (R.trans hrel_n hrel_b₂) ih
    have hreachGA : GA.reachableSetoid = R.comap (Subtype.val : A → X) := by
      ext a₁ a₂
      change GA.Reachable a₁ a₂ ↔ R a₁.1 a₂.1
      refine ⟨fun ⟨w⟩ ↦ hwalk_rel_A w, fun hrel ↦ ?_⟩
      obtain ⟨wC⟩ := (hclass_iso a₁).connected ⟨a₁, R.refl a₁.1⟩ ⟨a₂, hrel⟩
      let hom : GA.induce {a : A | R a₁.1 a.1} →g GA := ⟨Subtype.val, fun h ↦ h⟩
      exact ⟨wC.map hom⟩
    exact ⟨GA, isTreeing_iff_forall_induce_isTree.mpr
      ⟨hgrG.isCountableBorel.subtype A, hbgGA, hreachGA, hclass_iso⟩⟩
  · have hemp : IsEmpty A := not_nonempty_iff.mp hneA
    have hbot : R.comap (Subtype.val : A → X) = ⊥ := by ext a; exact hemp.elim a
    exact hbot ▸ isTreeableBorel_bot

private lemma exists_measurable_section_of_borelReducible {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty X]
    {E : Setoid X} {F : Setoid Y} (hE : E.IsCountableBorel) {f : X → Y} (hf_meas : Measurable f)
    (hf_iff : ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)) :
    MeasurableSet (f '' Set.univ) ∧
      ∃ σ : (f '' Set.univ : Set Y) → X, Measurable σ ∧ ∀ a : (f '' Set.univ : Set Y),
        f (σ a) = a.1 := by
  have hf_cnt : ∀ y : Y, (Set.univ ∩ f ⁻¹' {y}).Countable := fun y ↦ by
    rw [Set.univ_inter]
    by_cases hy : (f ⁻¹' {y}).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hy
      refine (hE.countable_equivClass x₀).mono fun x hx ↦ ?_
      exact (hf_iff x₀ x).mpr (by rw [hx₀, hx])
    · rw [Set.not_nonempty_iff_eq_empty.mp hy]
      exact Set.countable_empty
  have hA_meas : MeasurableSet (f '' Set.univ) :=
    hf_meas.measurableSet_image_of_countable_preimage MeasurableSet.univ hf_cnt
  let Γ : Set (Y × X) := fiberGraph f Set.univ
  have hΓ_meas : MeasurableSet Γ := hf_meas.measurableSet_fiberGraph MeasurableSet.univ
  have hΓ_cnt : ∀ y : Y, (verticalSection Γ y).Countable := fun y ↦ by
    rw [verticalSection_fiberGraph]; exact hf_cnt y
  obtain ⟨P, hP_meas, hP_sec, hP_union⟩ :=
    hΓ_meas.exists_countable_encard_verticalSection_le_one hΓ_cnt
  let sel : Y → X := countableUnionSelector P
  have hsel_meas : Measurable sel :=
    measurable_countableUnionSelector hP_meas (M := fun _ ↦ 1) hP_sec
  refine ⟨hA_meas, fun a ↦ sel a.1, hsel_meas.comp measurable_subtype_coe, fun a ↦ ?_⟩
  have ha_mem : a.1 ∈ Prod.fst '' (⋃ n : ℕ, P n) := by
    rw [hP_union, fst_image_fiberGraph]; exact a.2
  have hmem := mem_iUnion_countableUnionSelector
    (fun n y ↦ Set.finite_of_encard_le_coe (hP_sec n y)) ha_mem
  rw [hP_union] at hmem
  exact hmem.2

/-- **Permanence of treeability under Borel reducibility** (Jackson–Kechris–Louveau / Gaboriau):
if `E` is a countable Borel equivalence relation on a standard Borel space `X`, `F` is a treeable
Borel equivalence relation on a standard Borel space `Y`, and `E` is Borel reducible to `F`, then
`E` is treeable Borel. -/
theorem BorelReducible.isTreeableBorel {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {E : Setoid X} {F : Setoid Y}
    (hE : E.IsCountableBorel) (hred : E.BorelReducible F) (hF : IsTreeableBorel F) :
    IsTreeableBorel E := by
  by_cases hne : Nonempty X
  · obtain ⟨f, hf_meas, hf_iff⟩ := borelReducible_iff.mp hred
    obtain ⟨hA_meas, σ, hσ_meas, hfσ⟩ :=
      exists_measurable_section_of_borelReducible hE hf_meas hf_iff
    let A : Set Y := f '' Set.univ
    let fA : X → A := fun x ↦ ⟨f x, ⟨x, Set.mem_univ x, rfl⟩⟩
    have hfA_meas : Measurable fA := hf_meas.subtype_mk
    have hfA_σ : ∀ a : A, fA (σ a) = a := fun a ↦ Subtype.ext (hfσ a)
    let c : X → X := fun x ↦ σ (fA x)
    have hc_meas : Measurable c := hσ_meas.comp hfA_meas
    have hfc : ∀ x : X, f (c x) = f x := fun x ↦ hfσ (fA x)
    have hfAc : ∀ x : X, fA (c x) = fA x := fun x ↦ Subtype.ext (hfc x)
    have hcc : ∀ x : X, c (c x) = c x := fun x ↦ congrArg σ (hfAc x)
    have hcσ : ∀ a : A, c (σ a) = σ a := fun a ↦ congrArg σ (hfA_σ a)
    obtain ⟨GA, ⟨_, hbgGA, hreachGA⟩, hacycGA⟩ := hF.subtype hA_meas
    have hGA_rel : ∀ {a₁ a₂ : A}, GA.Reachable a₁ a₂ ↔ F a₁.1 a₂.1 := by
      intro a₁ a₂
      change GA.reachableSetoid a₁ a₂ ↔ (F.comap (Subtype.val : A → Y)) a₁ a₂
      rw [hreachGA]
    let GX : SimpleGraph X :=
      { Adj := fun x y ↦
          (x ≠ y ∧ (x = c y ∨ y = c x)) ∨ (x = c x ∧ y = c y ∧ GA.Adj (fA x) (fA y))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hne, hor⟩ | ⟨hx, hy, hadj⟩
          · exact Or.inl ⟨hne.symm, hor.symm⟩
          · exact Or.inr ⟨hy, hx, hadj.symm⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨hne, _⟩ | ⟨_, _, hadj⟩
          · exact hne rfl
          · exact GA.loopless.irrefl _ hadj⟩ }
    have hbgGX : GX.IsBorelGraph := by
      have heq : {p : X × X | GX.Adj p.1 p.2} =
          ({p : X × X | p.1 = p.2}ᶜ ∩
            ({p : X × X | p.1 = c p.2} ∪ {p : X × X | p.2 = c p.1})) ∪
          ({p : X × X | p.1 = c p.1} ∩
            ({p : X × X | p.2 = c p.2} ∩ {p : X × X | GA.Adj (fA p.1) (fA p.2)})) := rfl
      rw [SimpleGraph.isBorelGraph_iff, heq]
      have hdiag := Measurable.measurableSet_eq_of_standardBorel
        (measurable_fst (α := X) (β := X)) (measurable_snd (α := X) (β := X))
      have h1 := Measurable.measurableSet_eq_of_standardBorel
        (measurable_fst (α := X) (β := X)) (hc_meas.comp measurable_snd)
      have h2 := Measurable.measurableSet_eq_of_standardBorel
        (measurable_snd (α := X) (β := X)) (hc_meas.comp measurable_fst)
      have hc1 := Measurable.measurableSet_eq_of_standardBorel
        (measurable_fst (α := X) (β := X)) (hc_meas.comp measurable_fst)
      have hc2 := Measurable.measurableSet_eq_of_standardBorel
        (measurable_snd (α := X) (β := X)) (hc_meas.comp measurable_snd)
      exact (hdiag.compl.inter (h1.union h2)).union
        (hc1.inter (hc2.inter ((hfA_meas.prodMap hfA_meas) hbgGA)))
    have hwalk_rel_X : ∀ {x y : X}, GX.Walk x y → E x y := by
      intro x y w
      induction w with
      | nil => exact E.refl _
      | @cons u v _ hadj _ ih =>
        have huv : E u v := by
          rcases hadj with ⟨_, rfl | rfl⟩ | ⟨_, _, hadjA⟩
          · exact E.symm ((hf_iff v (c v)).mpr (by rw [hfc v]))
          · exact (hf_iff u (c u)).mpr (by rw [hfc u])
          · exact (hf_iff u v).mpr (hGA_rel.mp hadjA.reachable)
        exact E.trans huv ih
    have hreachGX : GX.reachableSetoid = E := by
      ext x y
      change GX.Reachable x y ↔ E x y
      refine ⟨fun ⟨w⟩ ↦ hwalk_rel_X w, fun hxy ↦ ?_⟩
      have hcx : GX.Reachable x (c x) := by
        by_cases hx : x = c x
        · rw [← hx]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨hx, Or.inr rfl⟩)
      have hcy : GX.Reachable y (c y) := by
        by_cases hy : y = c y
        · rw [← hy]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨hy, Or.inr rfl⟩)
      let σHom : GA →g GX :=
        ⟨σ, fun {a₁ a₂} hadj ↦ Or.inr ⟨(hcσ a₁).symm, (hcσ a₂).symm, by
          rwa [hfA_σ a₁, hfA_σ a₂]⟩⟩
      obtain ⟨wA⟩ := (hGA_rel (a₁ := fA x) (a₂ := fA y)).mpr ((hf_iff x y).mp hxy)
      have hmid : GX.Reachable (c x) (c y) := ⟨wA.map σHom⟩
      exact hcx.trans (hmid.trans hcy.symm)
    have hacycGX : GX.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      intro u v hadj
      rcases hadj with hstar | ⟨hu_c, hv_c, hadj_uvA⟩
      · refine SimpleGraph.isBridge_of_unique_adj (Or.inl hstar) ?_
        rcases hstar with ⟨hne_uv, rfl | rfl⟩
        · right
          intro z hz
          rcases hz with ⟨_, rfl | rfl⟩ | ⟨hv_c, _, _⟩
          · exact (hne_uv (hcc z)).elim
          · rfl
          · exact (hne_uv hv_c.symm).elim
        · left
          intro z hz
          rcases hz with ⟨_, rfl | rfl⟩ | ⟨hu_c, _, _⟩
          · exact (hne_uv (hcc z).symm).elim
          · rfl
          · exact (hne_uv hu_c).elim
      · rw [SimpleGraph.isBridge_iff]
        rintro ⟨p⟩
        have hproj : ∀ {x y : X}, (GX.deleteEdges {s(u, v)}).Walk x y →
            (GA.deleteEdges {s(fA u, fA v)}).Reachable (fA x) (fA y) := by
          intro x y w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x z _ hadj_del _ ih =>
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
            obtain ⟨hadj_xz, hne_edge⟩ := hadj_del
            rcases hadj_xz with ⟨_, rfl | rfl⟩ | ⟨hx_c, hz_c, hadjA⟩
            · rwa [hfAc z]
            · rwa [← hfAc x]
            · have hneA : s(fA x, fA z) ≠ s(fA u, fA v) := by
                intro heqA
                apply hne_edge
                rw [Sym2.eq_iff] at heqA ⊢
                rcases heqA with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨hx_c.trans ((congrArg σ h1).trans hu_c.symm),
                    hz_c.trans ((congrArg σ h2).trans hv_c.symm)⟩
                · exact Or.inr ⟨hx_c.trans ((congrArg σ h1).trans hv_c.symm),
                    hz_c.trans ((congrArg σ h2).trans hu_c.symm)⟩
              exact (SimpleGraph.Adj.reachable
                (SimpleGraph.deleteEdges_adj.mpr ⟨hadjA, hneA⟩)).trans ih
        exact SimpleGraph.isBridge_iff.mp
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacycGA hadj_uvA) (hproj p)
    exact ⟨GX, ⟨hE, hbgGX, hreachGX⟩, hacycGX⟩
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    have : MeasurableEq X := ⟨by convert MeasurableSet.empty; ext p; exact hemp.elim p.1⟩
    have hbot : E = ⊥ := by ext x; exact hemp.elim x
    exact hbot ▸ isTreeableBorel_bot

/-- Borel bireducible countable Borel equivalence relations on standard Borel spaces are
simultaneously treeable Borel. -/
theorem BorelBireducible.isTreeableBorel_iff {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {E : Setoid X}
    {F : Setoid Y} (hE : E.IsCountableBorel) (hF : F.IsCountableBorel)
    (hEF : E.BorelBireducible F) :
    IsTreeableBorel E ↔ IsTreeableBorel F := by
  obtain ⟨h1, h2⟩ := borelBireducible_iff.mp hEF
  exact ⟨BorelReducible.isTreeableBorel hF h2, BorelReducible.isTreeableBorel hE h1⟩

end SubtypeAndReducibility

section Benchmarks

/-- Every free Borel `Multiplicative ℤ`-action on a measurable space with measurable diagonal
induces a treeable Borel orbit equivalence relation (treeed by its standard `±1` Schreier line
graph). -/
theorem isTreeableBorel_orbitRel_int {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MulAction (Multiplicative ℤ) X] [MeasurableConstSMul (Multiplicative ℤ) X]
    [IsCancelSMul (Multiplicative ℤ) X] :
    IsTreeableBorel (MulAction.orbitRel (Multiplicative ℤ) X) := by
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hg₁_no_fix : ∀ x : X, g₁ • x ≠ x := fun x h ↦ by
    have h1 : g₁ • x = (1 : Multiplicative ℤ) • x := by rwa [one_smul]
    have h2 : Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd 0 :=
      IsCancelSMul.right_cancel' g₁ 1 x h1
    exact absurd (Multiplicative.ofAdd.injective h2) (by decide)
  let G : SimpleGraph X :=
    { Adj := fun x y ↦ y = g₁ • x ∨ x = g₁ • y
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases h with h | h <;> exact hg₁_no_fix x h.symm⟩ }
  have hbgG : G.IsBorelGraph := by
    have heq : {p : X × X | G.Adj p.1 p.2} =
        {p : X × X | p.2 = g₁ • p.1} ∪ {p : X × X | p.1 = g₁ • p.2} := rfl
    rw [SimpleGraph.isBorelGraph_iff, heq]
    exact (measurableSet_eq_fun measurable_snd
        ((measurable_const_smul g₁).comp measurable_fst)).union
      (measurableSet_eq_fun measurable_fst
        ((measurable_const_smul g₁).comp measurable_snd))
  have hstep_add : ∀ (n : ℤ) (x : X),
      Multiplicative.ofAdd (n + 1) • x = g₁ • (Multiplicative.ofAdd n • x) := fun n x ↦ by
    rw [add_comm, ofAdd_add, mul_smul]
  have hhasse_pre : (SimpleGraph.hasse ℤ).Preconnected := by
    have h0 : ∀ n : ℤ, (SimpleGraph.hasse ℤ).Reachable 0 n := fun n ↦ by
      induction n using Int.induction_on with
      | zero => exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        refine ih.trans (SimpleGraph.Adj.reachable (Or.inl ?_))
        exact ⟨by omega, fun c h1 h2 ↦ by omega⟩
      | pred k ih =>
        refine ih.trans (SimpleGraph.Adj.reachable (Or.inr ?_))
        exact ⟨by omega, fun c h1 h2 ↦ by omega⟩
    exact fun a b ↦ (h0 a).symm.trans (h0 b)
  have hhasse_tree : (SimpleGraph.hasse ℤ).IsTree :=
    ⟨⟨hhasse_pre⟩, SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ⟩
  have hcls : ∀ x₀ : X,
      (G.induce {y : X | MulAction.orbitRel (Multiplicative ℤ) X x₀ y}).IsTree := fun x₀ ↦ by
    let C : Set X := {y : X | MulAction.orbitRel (Multiplicative ℤ) X x₀ y}
    let f : ℤ → C := fun n ↦
      ⟨Multiplicative.ofAdd n • x₀, ⟨(Multiplicative.ofAdd n)⁻¹, inv_smul_smul _ x₀⟩⟩
    have hf_inj : Function.Injective f := fun m n h ↦
      Multiplicative.ofAdd.injective
        (IsCancelSMul.right_cancel' _ _ x₀ (congrArg Subtype.val h))
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hrel⟩
      obtain ⟨γ, rfl⟩ := (MulAction.orbitRel (Multiplicative ℤ) X).symm hrel
      exact ⟨Multiplicative.toAdd γ, rfl⟩
    let iso : SimpleGraph.hasse ℤ ≃g G.induce C :=
      { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
        map_rel_iff' := by
          intro m n
          change (Multiplicative.ofAdd n • x₀ = g₁ • (Multiplicative.ofAdd m • x₀) ∨
              Multiplicative.ofAdd m • x₀ = g₁ • (Multiplicative.ofAdd n • x₀)) ↔
            m ⋖ n ∨ n ⋖ m
          rw [← hstep_add m x₀, ← hstep_add n x₀]
          have hinj_act : ∀ a b : ℤ,
              Multiplicative.ofAdd a • x₀ = Multiplicative.ofAdd b • x₀ ↔ a = b := fun a b ↦
            ⟨fun h ↦ Multiplicative.ofAdd.injective (IsCancelSMul.right_cancel' _ _ x₀ h),
              fun h ↦ h ▸ rfl⟩
          have hcov : ∀ a b : ℤ, a ⋖ b ↔ b = a + 1 := fun a b ↦
            ⟨fun ⟨hlt, hnc⟩ ↦ le_antisymm (not_lt.mp fun hgt ↦ hnc (by omega) hgt) (by omega),
              fun h ↦ ⟨by omega, fun c h1 h2 ↦ by omega⟩⟩
          rw [hinj_act, hinj_act, hcov, hcov] }
    exact iso.isTree_iff.mp hhasse_tree
  have hwalk_orb : ∀ {x y : X}, G.Walk x y →
      MulAction.orbitRel (Multiplicative ℤ) X x y := by
    intro x y w
    induction w with
    | nil => exact (MulAction.orbitRel (Multiplicative ℤ) X).refl _
    | @cons u v _ hadj _ ih =>
      have huv : MulAction.orbitRel (Multiplicative ℤ) X u v := by
        rcases hadj with rfl | rfl
        · exact (MulAction.orbitRel (Multiplicative ℤ) X).symm ⟨g₁, rfl⟩
        · exact ⟨g₁, rfl⟩
      exact (MulAction.orbitRel (Multiplicative ℤ) X).trans huv ih
  have hreachG : G.reachableSetoid = MulAction.orbitRel (Multiplicative ℤ) X := by
    ext x y
    change G.Reachable x y ↔ MulAction.orbitRel (Multiplicative ℤ) X x y
    refine ⟨fun ⟨w⟩ ↦ hwalk_orb w, fun hrel ↦ ?_⟩
    let C : Set X := {z : X | MulAction.orbitRel (Multiplicative ℤ) X x z}
    obtain ⟨wC⟩ := (hcls x).connected
      ⟨x, (MulAction.orbitRel (Multiplicative ℤ) X).refl x⟩ ⟨y, hrel⟩
    let hom : G.induce C →g G := ⟨Subtype.val, fun h ↦ h⟩
    exact ⟨wC.map hom⟩
  have hcnt_orb : (MulAction.orbitRel (Multiplicative ℤ) X).IsCountableBorel := by
    have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
    refine ⟨?_, fun x ↦ ?_⟩
    · have heq : {p : X × X | MulAction.orbitRel (Multiplicative ℤ) X p.1 p.2} =
          ⋃ γ : Multiplicative ℤ, {p : X × X | γ • p.2 = p.1} := by
        ext ⟨x, y⟩; simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      rw [heq]
      exact MeasurableSet.iUnion fun γ ↦
        measurableSet_eq_fun ((measurable_const_smul γ).comp measurable_snd) measurable_fst
    · refine (Set.countable_range fun γ : Multiplicative ℤ ↦ γ • x).mono fun y hy ↦ ?_
      exact (MulAction.orbitRel (Multiplicative ℤ) X).symm hy
  exact ⟨G, isTreeing_iff_forall_induce_isTree.mpr ⟨hcnt_orb, hbgG, hreachG, hcls⟩⟩

private def carrySuccRaw (x : ℕ → Bool) (n : ℕ) : Bool :=
  Bool.xor (x n) (decide (∀ i ∈ Finset.range n, x i = true))

private def prefixVal : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | N + 1, z => (if z N then 2 ^ N else 0) + prefixVal N z

private lemma prefixVal_lt (N : ℕ) (z : ℕ → Bool) : prefixVal N z < 2 ^ N := by
  induction N with
  | zero => simp [prefixVal]
  | succ N ih =>
    dsimp only [prefixVal]
    rw [pow_succ']
    split_ifs <;> omega

private lemma eq_of_prefixVal_eq_of_tail_eq {N : ℕ} {z₁ z₂ : ℕ → Bool}
    (hval : prefixVal N z₁ = prefixVal N z₂) (htail : ∀ n, N ≤ n → z₁ n = z₂ n) :
    z₁ = z₂ := by
  have hpre : ∀ i < N, z₁ i = z₂ i := by
    induction N with
    | zero => intro i hi; omega
    | succ N ih =>
      have hlt₁ := prefixVal_lt N z₁
      have hlt₂ := prefixVal_lt N z₂
      dsimp only [prefixVal] at hval
      have hN : z₁ N = z₂ N := by
        cases hz₁ : z₁ N <;> cases hz₂ : z₂ N <;> simp_all; omega
      have hval' : prefixVal N z₁ = prefixVal N z₂ := by
        rw [hN] at hval; omega
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (ih hval' fun n hn ↦ by
          rcases eq_or_lt_of_le hn with rfl | hgt
          · exact hN
          · exact htail n (by omega)) i hlt
      · exact hN
  ext n
  by_cases hn : n < N
  · exact hpre n hn
  · exact htail n (not_lt.mp hn)

private lemma prefixVal_eq_two_pow_sub_one_iff (N : ℕ) (z : ℕ → Bool) :
    prefixVal N z = 2 ^ N - 1 ↔ ∀ i < N, z i = true := by
  induction N with
  | zero => simp [prefixVal]
  | succ N ih =>
    have hlt := prefixVal_lt N z
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
    dsimp only [prefixVal]
    rw [pow_succ']
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
    · have hzN : z N = true := by
        cases hN : z N
        · simp [hN] at h; omega
        · rfl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_i | rfl
      · exact (ih.mp (by simp [hzN] at h; omega)) i hlt_i
      · exact hzN
    · have hzN : z N = true := h N (Nat.lt_succ_self N)
      have hprev : prefixVal N z = 2 ^ N - 1 := ih.mpr fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      simp [hzN, hprev]
      omega

private lemma prefixVal_zero_of_forall_false (N : ℕ) {z : ℕ → Bool}
    (hz : ∀ i < N, z i = false) : prefixVal N z = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    dsimp only [prefixVal]
    simp only [hz N (Nat.lt_succ_self N), Bool.false_eq_true, ↓reduceIte, zero_add]
    exact ih fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)

private lemma carrySuccRaw_lt {x : ℕ → Bool} {k₀ : ℕ}
    (hall : ∀ i < k₀, x i = true) {n : ℕ} (hn : n < k₀) : carrySuccRaw x n = false := by
  have hdec : decide (∀ i ∈ Finset.range n, x i = true) = true :=
    decide_eq_true (fun i hi ↦ hall i (lt_trans (Finset.mem_range.mp hi) hn))
  rw [carrySuccRaw, hall n hn, hdec]
  rfl

private lemma carrySuccRaw_eq {x : ℕ → Bool} {k₀ : ℕ} (hxk : x k₀ = false)
    (hall : ∀ i < k₀, x i = true) : carrySuccRaw x k₀ = true := by
  have hdec : decide (∀ i ∈ Finset.range k₀, x i = true) = true :=
    decide_eq_true (fun i hi ↦ hall i (Finset.mem_range.mp hi))
  rw [carrySuccRaw, hxk, hdec]
  rfl

private lemma carrySuccRaw_gt {x : ℕ → Bool} {k₀ : ℕ} (hxk : x k₀ = false)
    {n : ℕ} (hn : k₀ < n) : carrySuccRaw x n = x n := by
  have hdec : decide (∀ i ∈ Finset.range n, x i = true) = false :=
    decide_eq_false fun h ↦ by
      have := h k₀ (Finset.mem_range.mpr hn)
      rw [hxk] at this
      exact Bool.false_ne_true this
  rw [carrySuccRaw, hdec]
  cases x n <;> rfl

private lemma prefixVal_carrySuccRaw {x : ℕ → Bool} {k₀ N : ℕ} (hxk : x k₀ = false)
    (hall : ∀ i < k₀, x i = true) (hkN : k₀ < N) :
    prefixVal N (carrySuccRaw x) = prefixVal N x + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = k₀ + 1 + d := ⟨N - (k₀ + 1), by omega⟩
  clear hkN
  induction d with
  | zero =>
    change prefixVal (k₀ + 1) (carrySuccRaw x) = prefixVal (k₀ + 1) x + 1
    dsimp only [prefixVal]
    have hc_eq := carrySuccRaw_eq hxk hall
    have hc_zero := prefixVal_zero_of_forall_false k₀ fun i hi ↦ carrySuccRaw_lt hall hi
    have hx_sub := (prefixVal_eq_two_pow_sub_one_iff k₀ x).mpr hall
    have hpow : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
    simp [hc_eq, hxk, hc_zero, hx_sub]
    omega
  | succ d ih =>
    change prefixVal ((k₀ + 1 + d) + 1) (carrySuccRaw x) = prefixVal ((k₀ + 1 + d) + 1) x + 1
    dsimp only [prefixVal]
    rw [carrySuccRaw_gt hxk (by omega : k₀ < k₀ + 1 + d), ih]
    omega

private def eZeroCarryGraph : SimpleGraph (ℕ → Bool) where
  Adj x y :=
    ((∃ k : ℕ, x k = false) ∧ y = carrySuccRaw x) ∨
      ((∃ k : ℕ, y k = false) ∧ x = carrySuccRaw y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    have hx : (∃ k : ℕ, x k = false) ∧ x = carrySuccRaw x := by rcases h with h | h <;> exact h
    let k₀ := @Nat.find _ (Classical.decPred _) hx.1
    have hxk₀ : x k₀ = false := @Nat.find_spec _ (Classical.decPred _) hx.1
    have hall : ∀ i < k₀, x i = true := fun i hi ↦ by
      cases hxi : x i
      · exact (@Nat.find_min _ (Classical.decPred _) hx.1 i hi hxi).elim
      · rfl
    have h1 : x k₀ = carrySuccRaw x k₀ := congrFun hx.2 k₀
    rw [hxk₀, carrySuccRaw_eq hxk₀ hall] at h1
    exact Bool.false_ne_true h1⟩

private lemma isBorelGraph_eZeroCarryGraph : eZeroCarryGraph.IsBorelGraph := by
  let hasFalse : Set (ℕ → Bool) := {x | ∃ k : ℕ, x k = false}
  have hhasFalse_meas : MeasurableSet hasFalse := by
    have heq : hasFalse = ⋃ k : ℕ, (fun x : ℕ → Bool ↦ x k) ⁻¹' {false} := by
      ext x; simp [hasFalse]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ (measurable_pi_apply k) (measurableSet_singleton false)
  have hcarry_meas : Measurable carrySuccRaw :=
    measurable_pi_iff.mpr fun n ↦ by
      have hfin_meas : Measurable (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      let evalFn : Bool × (Fin n → Bool) → Bool :=
        fun p ↦ Bool.xor p.1 (decide (∀ i : Fin n, p.2 i = true))
      have heval_meas : Measurable evalFn := measurable_of_countable evalFn
      have hcomp_meas : Measurable (fun x : ℕ → Bool ↦
          evalFn (x n, fun i : Fin n ↦ x i.1)) :=
        heval_meas.comp ((measurable_pi_apply n).prodMk hfin_meas)
      have heq_fn : (fun x : ℕ → Bool ↦ carrySuccRaw x n) =
          (fun x : ℕ → Bool ↦ evalFn (x n, fun i : Fin n ↦ x i.1)) := by
        funext x
        dsimp only [carrySuccRaw, evalFn]
        congr 1; congr 1
        exact propext ⟨fun h i ↦ h i.1 (Finset.mem_range.mpr i.2),
          fun h i hi ↦ h ⟨i, Finset.mem_range.mp hi⟩⟩
      rwa [heq_fn]
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | eZeroCarryGraph.Adj p.1 p.2} =
      ({p : (ℕ → Bool) × (ℕ → Bool) | p.1 ∈ hasFalse} ∩ {p | p.2 = carrySuccRaw p.1}) ∪
      ({p | p.2 ∈ hasFalse} ∩ {p | p.1 = carrySuccRaw p.2}) := rfl
  rw [SimpleGraph.isBorelGraph_iff, heq]
  exact ((measurable_fst hhasFalse_meas).inter
      (Measurable.measurableSet_eq_of_standardBorel measurable_snd
        (hcarry_meas.comp measurable_fst))).union
    ((measurable_snd hhasFalse_meas).inter
      (Measurable.measurableSet_eq_of_standardBorel measurable_fst
        (hcarry_meas.comp measurable_snd)))

/-- **Non-smooth treeable benchmark (`E₀`)**: eventual equality `TauCeti.eZero` on Cantor space
`ℕ → Bool` is treeable Borel (treeed by the binary carry graph), separating
`PaperLib.Setoid.IsTreeableBorel` from `Setoid.IsSmooth`. -/
theorem isTreeableBorel_eZero : IsTreeableBorel TauCeti.eZero := by
  let hasFalse : Set (ℕ → Bool) := {x | ∃ k : ℕ, x k = false}
  have hadj_eZero : ∀ {x y : ℕ → Bool}, eZeroCarryGraph.Adj x y → TauCeti.eZero x y := by
    have hstep : ∀ {x : ℕ → Bool}, x ∈ hasFalse → TauCeti.eZero x (carrySuccRaw x) := by
      intro x hx
      let k₀ := @Nat.find _ (Classical.decPred _) hx
      have hxk₀ : x k₀ = false := @Nat.find_spec _ (Classical.decPred _) hx
      refine TauCeti.eZero_iff.mpr ((eventually_gt_atTop k₀).mono fun n hn ↦ ?_)
      exact (carrySuccRaw_gt hxk₀ hn).symm
    intro x y hadj
    rcases hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hstep hx
    · exact TauCeti.eZero.symm (hstep hy)
  let tailSet : ℕ → (ℕ → Bool) → Set (ℕ → Bool) := fun N u ↦ {z | ∀ n, N ≤ n → z n = u n}
  have hreach_top : ∀ (N : ℕ) (u : ℕ → Bool) {z : ℕ → Bool}, z ∈ tailSet N u →
      eZeroCarryGraph.Reachable z (fun n ↦ if n < N then true else u n) := by
    intro N u
    suffices ∀ m : ℕ, ∀ {z : ℕ → Bool}, z ∈ tailSet N u →
        2 ^ N - 1 - prefixVal N z = m →
        eZeroCarryGraph.Reachable z (fun n ↦ if n < N then true else u n) from
      fun {z} hz ↦ this _ hz rfl
    intro m
    induction m with
    | zero =>
      intro z hz hm
      have hlt := prefixVal_lt N z
      have hval : prefixVal N z = 2 ^ N - 1 := by omega
      have hall := (prefixVal_eq_two_pow_sub_one_iff N z).mp hval
      have heq : z = fun n ↦ if n < N then true else u n := by
        ext n
        split_ifs with hn
        · exact hall n hn
        · exact hz n (not_lt.mp hn)
      rw [heq]
    | succ m ih =>
      intro z hz hm
      have hnot_all : ¬ ∀ i < N, z i = true := by
        intro hall
        have hval := (prefixVal_eq_two_pow_sub_one_iff N z).mpr hall
        omega
      push Not at hnot_all
      obtain ⟨i₀, hi₀N, hzi₀⟩ := hnot_all
      have hzi₀_f : z i₀ = false := Bool.eq_false_iff.mpr hzi₀
      have hzf : z ∈ hasFalse := ⟨i₀, hzi₀_f⟩
      let k₀ := @Nat.find _ (Classical.decPred _) hzf
      have hzk₀ : z k₀ = false := @Nat.find_spec _ (Classical.decPred _) hzf
      have hk₀N : k₀ < N := lt_of_le_of_lt (@Nat.find_min' _ (Classical.decPred _) hzf _ hzi₀_f)
        hi₀N
      have hall : ∀ i < k₀, z i = true := fun i hi ↦ by
        cases hzi : z i
        · exact (@Nat.find_min _ (Classical.decPred _) hzf i hi hzi).elim
        · rfl
      have hnext_tail : carrySuccRaw z ∈ tailSet N u := fun n hn ↦ by
        rw [carrySuccRaw_gt hzk₀ (lt_of_lt_of_le hk₀N hn)]
        exact hz n hn
      have hval_next := prefixVal_carrySuccRaw hzk₀ hall hk₀N
      have hadj : eZeroCarryGraph.Adj z (carrySuccRaw z) := Or.inl ⟨hzf, rfl⟩
      exact hadj.reachable.trans (ih hnext_tail (by omega))
  have hwalk_eZero : ∀ {x y : ℕ → Bool}, eZeroCarryGraph.Walk x y → TauCeti.eZero x y := by
    intro x y w
    induction w with
    | nil => exact TauCeti.eZero.refl _
    | @cons a b _ hadj _ ih => exact TauCeti.eZero.trans (hadj_eZero hadj) ih
  have hreachG : eZeroCarryGraph.reachableSetoid = TauCeti.eZero := by
    ext x y
    change eZeroCarryGraph.Reachable x y ↔ TauCeti.eZero x y
    refine ⟨fun ⟨w⟩ ↦ hwalk_eZero w, fun hxy ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp hxy)
    have hx_tail : x ∈ tailSet N y := hN
    have hy_tail : y ∈ tailSet N y := fun _ _ ↦ rfl
    exact (hreach_top N y hx_tail).trans (hreach_top N y hy_tail).symm
  have hacyc_tail : ∀ (N : ℕ) (u : ℕ → Bool), (eZeroCarryGraph.induce (tailSet N u)).IsAcyclic := by
    intro N u
    let φ : eZeroCarryGraph.induce (tailSet N u) →g SimpleGraph.pathGraph (2 ^ N) :=
      { toFun := fun z ↦ ⟨prefixVal N z.1, prefixVal_lt N z.1⟩
        map_rel' := by
          intro z₁ z₂ hadj
          rw [SimpleGraph.pathGraph_adj]
          have hstep : ∀ {a b : ℕ → Bool}, a ∈ tailSet N u → b ∈ tailSet N u →
              a ∈ hasFalse → b = carrySuccRaw a → prefixVal N a + 1 = prefixVal N b := by
            intro a b ha hb haf hbc
            let k₀ := @Nat.find _ (Classical.decPred _) haf
            have hak₀ : a k₀ = false := @Nat.find_spec _ (Classical.decPred _) haf
            have hall : ∀ i < k₀, a i = true := fun i hi ↦ by
              cases hai : a i
              · exact (@Nat.find_min _ (Classical.decPred _) haf i hi hai).elim
              · rfl
            have hk₀N : k₀ < N := by
              by_contra hge
              have h1 : a k₀ = u k₀ := ha k₀ (not_lt.mp hge)
              have h2 : b k₀ = u k₀ := hb k₀ (not_lt.mp hge)
              rw [hbc, carrySuccRaw_eq hak₀ hall] at h2
              rw [hak₀] at h1
              exact Bool.false_ne_true (h1.trans h2.symm)
            rw [hbc, prefixVal_carrySuccRaw hak₀ hall hk₀N]
          rcases hadj with ⟨hz₁f, hz₂⟩ | ⟨hz₂f, hz₁⟩
          · exact Or.inl (hstep z₁.2 z₂.2 hz₁f hz₂)
          · exact Or.inr (hstep z₂.2 z₁.2 hz₂f hz₁) }
    have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦
      Subtype.ext (eq_of_prefixVal_eq_of_tail_eq (congrArg Fin.val h)
        fun n hn ↦ (z₁.2 n hn).trans (z₂.2 n hn).symm)
    exact (SimpleGraph.isAcyclic_pathGraph (2 ^ N)).comap φ hφ_inj
  have hlist_ev : ∀ (u : ℕ → Bool) (l : List (ℕ → Bool)),
      (∀ z ∈ l, ∀ᶠ n in atTop, z n = u n) → ∀ᶠ n in atTop, ∀ z ∈ l, z n = u n := by
    intro u l
    induction l with
    | nil => intro _; exact Eventually.of_forall fun _ z hz ↦ (List.not_mem_nil hz).elim
    | cons a l ih =>
      intro hl
      refine ((hl a List.mem_cons_self).and
        (ih fun z hz ↦ hl z (List.mem_cons_of_mem a hz))).mono fun n ⟨ha, hrest⟩ z hz ↦ ?_
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact ha
      · exact hrest z hzl
  have hacycG : eZeroCarryGraph.IsAcyclic := by
    intro u c hc
    have hall_ev : ∀ z ∈ c.support, ∀ᶠ n in atTop, z n = u n := fun z hz ↦
      TauCeti.eZero_iff.mp
        (TauCeti.eZero.symm (hwalk_eZero (c.reachable_of_mem_support c.start_mem_support hz).some))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlist_ev u c.support hall_ev)
    have hc_mem : ∀ z ∈ c.support, z ∈ tailSet N u := fun z hz n hn ↦ hN n hn z hz
    exact SimpleGraph.not_isCycle_of_isAcyclic_induce (hacyc_tail N u) hc_mem hc
  exact ⟨eZeroCarryGraph, ⟨inferInstance, isBorelGraph_eZeroCarryGraph, hreachG⟩, hacycG⟩

/-- **Negative benchmark**: the indiscrete equivalence relation `⊤ : Setoid ℝ` is not treeable
Borel because its single equivalence class `ℝ` is uncountable. -/
theorem not_isTreeableBorel_top_real : ¬ IsTreeableBorel (⊤ : Setoid ℝ) :=
  fun h ↦ not_isCountableBorel_top_real h.isCountableBorel

end Benchmarks

end PaperLib.Setoid
