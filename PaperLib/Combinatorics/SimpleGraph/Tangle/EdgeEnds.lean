module

public import PaperLib.Combinatorics.SimpleGraph.Tangle.EndsDirections
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Edge-Ends of Simple Graphs, Line-Graph Correspondence, and Edge-Domination

Under standard Lean axioms, infrastructure for edge-ends of simple graphs `G : SimpleGraph V`:
`G.EdgeComponentCompl F`, `G.InfEdgeComponentCompl F`, the canonical bijection with infinite
vertex-complement components of `G.lineGraph`, `G.EdgeRayEquiv`, the Hausdorff edge-end space
topology (`SimpleGraph.EdgeEnd`), `EdgeEnd.edgeDominates`, and concrete graph witnesses.

## Main declarations

* `SimpleGraph.EdgeComponentCompl`, `SimpleGraph.InfEdgeComponentCompl`,
  `SimpleGraph.finite_edgeComponentCompl_of_connected`, `SimpleGraph.Ray.toLineRay`,
  `SimpleGraph.infEdgeCompEquivInfLineComp`, `SimpleGraph.EdgeRayEquiv`, `SimpleGraph.EdgeEnd`,
  `SimpleGraph.EdgeEnd.toLineGraphEnd`, `SimpleGraph.EdgeEnd.edgeDominates`,
  `SimpleGraph.edgeEndCylinder`, `SimpleGraph.instTopologicalSpaceEdgeEnd`.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Edge-Complement Components -/

section EdgeComponentCompl

variable {V : Type u} {G : SimpleGraph V}

/-- Connected components of the edge-deleted graph `G \ F`. -/
abbrev EdgeComponentCompl (G : SimpleGraph V) (F : Set G.edgeSet) : Type u :=
  (G.deleteEdges (Subtype.val '' F)).ConnectedComponent

/-- If `F₁ ⊆ F₂`, every component of `G \ F₂` maps into a unique component of `G \ F₁`. -/
def EdgeComponentCompl.hom {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂)
    (C : G.EdgeComponentCompl F₂) : G.EdgeComponentCompl F₁ :=
  C.map (Hom.ofLE (deleteEdges_anti (Set.image_mono h)))

lemma EdgeComponentCompl.hom_def {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂)
    (C : G.EdgeComponentCompl F₂) :
    C.hom h = C.map (Hom.ofLE (deleteEdges_anti (Set.image_mono h))) := by rw [hom]

@[simp, grind =] theorem EdgeComponentCompl.hom_mk {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂) (v : V) :
    EdgeComponentCompl.hom h ((G.deleteEdges (Subtype.val '' F₂)).connectedComponentMk v) =
      (G.deleteEdges (Subtype.val '' F₁)).connectedComponentMk v := by
  rw [EdgeComponentCompl.hom_def, ConnectedComponent.map_mk]; rfl

theorem EdgeComponentCompl.hom_refl {F : Set G.edgeSet} (C : G.EdgeComponentCompl F) :
    C.hom (subset_refl F) = C := C.ind fun _ ↦ by rw [EdgeComponentCompl.hom_mk]

theorem EdgeComponentCompl.hom_trans {F₁ F₂ F₃ : Set G.edgeSet}
    (C : G.EdgeComponentCompl F₃) (h : F₂ ⊆ F₃) (h' : F₁ ⊆ F₂) :
    C.hom (h'.trans h) = (C.hom h).hom h' := C.ind fun _ ↦ by rw [hom_mk, hom_mk, hom_mk]

theorem EdgeComponentCompl.subset_hom {F₁ F₂ : Set G.edgeSet}
    (C : G.EdgeComponentCompl F₂) (h : F₁ ⊆ F₂) : (C : Set V) ⊆ (C.hom h : Set V) :=
  fun v (hv : _ = C) ↦ by rw [← hv, hom_mk]; rfl

theorem EdgeComponentCompl.hom_eq_iff_le {F₁ F₂ : Set G.edgeSet}
    (C : G.EdgeComponentCompl F₂) (h : F₁ ⊆ F₂) (D : G.EdgeComponentCompl F₁) :
    C.hom h = D ↔ (C : Set V) ⊆ (D : Set V) :=
  ⟨fun h' ↦ h' ▸ C.subset_hom h, C.ind fun _ hs ↦ hs ConnectedComponent.connectedComponentMk_mem⟩

theorem EdgeComponentCompl.hom_eq_iff_not_disjoint {F₁ F₂ : Set G.edgeSet}
    (C : G.EdgeComponentCompl F₂) (h : F₁ ⊆ F₂) (D : G.EdgeComponentCompl F₁) :
    C.hom h = D ↔ ¬ Disjoint (C : Set V) (D : Set V) := by
  rw [Set.not_disjoint_iff]
  exact ⟨fun heq ↦ let ⟨v, hv⟩ := C.nonempty_supp; ⟨v, hv, heq ▸ C.subset_hom h hv⟩,
    fun ⟨_, hvC, hvD⟩ ↦ ConnectedComponent.eq_of_common_vertex (C.subset_hom h hvC) hvD⟩

theorem EdgeComponentCompl.hom_infinite {F₁ F₂ : Set G.edgeSet}
    (C : G.EdgeComponentCompl F₂) (h : F₁ ⊆ F₂) (hC : (C : Set V).Infinite) :
    (C.hom h : Set V).Infinite := hC.mono (C.subset_hom h)

/-- Every component of `G \ F` induces a connected subgraph of `G \ F`. -/
theorem EdgeComponentCompl.connected_induce_supp {F : Set G.edgeSet}
    (C : G.EdgeComponentCompl F) :
    ((G.deleteEdges (Subtype.val '' F)).induce (C : Set V)).Connected :=
  C.connected_toSimpleGraph

/-- If `u ∈ C` and `G.Adj u v` via an edge not in `F`, then `v ∈ C`. -/
theorem EdgeComponentCompl.mem_of_adj {F : Set G.edgeSet} {C : G.EdgeComponentCompl F}
    {u v : V} (hu : u ∈ C) (hadj : G.Adj u v) (hnot : ⟨s(u, v), hadj⟩ ∉ F) : v ∈ C :=
  C.mem_supp_of_adj_mem_supp hu (deleteEdges_adj.mpr ⟨hadj, fun ⟨_, heF, heq⟩ ↦
    hnot ((Subtype.ext heq : _ = ⟨s(u, v), hadj⟩) ▸ heF)⟩)

/-- Any walk in `G` starting in `C` and avoiding `F` ends in `C`. -/
theorem EdgeComponentCompl.mem_of_walk_avoiding {F : Set G.edgeSet}
    {C : G.EdgeComponentCompl F} {u v : V} (hu : u ∈ C) (p : G.Walk u v)
    (hp : ∀ e ∈ F, e.1 ∉ p.edges) : v ∈ C := by
  induction p with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    exact ih (mem_of_adj hu hadj fun hF ↦ hp ⟨s(a, b), hadj⟩ hF (by simp))
      fun e hF hq ↦ hp e hF (by simp [hq])

/-- Any two vertices in `C` are joined by a walk staying in `C` and avoiding `F`. -/
theorem EdgeComponentCompl.exists_walk_mem_avoiding {F : Set G.edgeSet}
    {C : G.EdgeComponentCompl F} {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : G.Walk u v, (∀ x ∈ p.support, x ∈ C) ∧ ∀ e ∈ F, e.1 ∉ p.edges := by
  obtain ⟨q⟩ := C.connected_induce_supp ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨q.map ⟨Subtype.val, fun {a b} (h : (G.deleteEdges _).Adj a.1 b.1) ↦
    (deleteEdges_adj.mp h).1⟩, fun x hx ↦ ?_, fun e heF heq ↦ ?_⟩
  · rw [Walk.support_map] at hx; obtain ⟨⟨y, hy⟩, -, rfl⟩ := List.mem_map.mp hx; exact hy
  · rw [Walk.edges_map, List.mem_map] at heq; obtain ⟨⟨a, b⟩, he'q, he'eq⟩ := heq
    exact (deleteEdges_adj.mp (Walk.edges_subset_edgeSet q he'q)).2
      ⟨e, heF, (he'eq : s(a.1, b.1) = e.1).symm⟩

theorem EdgeComponentCompl.exists_walk_mem {F : Set G.edgeSet} {C : G.EdgeComponentCompl F}
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) : ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ C :=
  let ⟨p, hp, _⟩ := C.exists_walk_mem_avoiding hu hv; ⟨p, hp⟩

theorem EdgeComponentCompl.exists_walk_avoiding {F : Set G.edgeSet} {C : G.EdgeComponentCompl F}
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) : ∃ p : G.Walk u v, ∀ e ∈ F, e.1 ∉ p.edges :=
  let ⟨p, _, hp⟩ := C.exists_walk_mem_avoiding hu hv; ⟨p, hp⟩

private lemma finite_edgeEndpoints {F : Set G.edgeSet} (hF : F.Finite) :
    (⋃ e ∈ F, {v : V | v ∈ (e : Sym2 V)}).Finite :=
  hF.biUnion fun e _ ↦ by
    rcases e with ⟨⟨a, b⟩, _⟩
    exact ((Set.finite_singleton b).insert a).subset fun _ hx ↦ by simpa [Sym2.mem_iff] using hx

/-- Deleting finitely many edges from a connected graph leaves only finitely many components. -/
theorem finite_edgeComponentCompl_of_connected (hconn : G.Connected)
    {F : Set G.edgeSet} (hF : F.Finite) : Finite (G.EdgeComponentCompl F) := by
  classical
  let B : Set V := ⋃ e ∈ F, {v : V | v ∈ (e : Sym2 V)}
  have : Finite B := (finite_edgeEndpoints hF).to_subtype; obtain ⟨v₀⟩ := hconn.nonempty
  have hpick : ∀ C : G.EdgeComponentCompl F,
      ∃ o : Option B, match o with | none => v₀ ∈ C | some x => x.1 ∈ C := fun C ↦ by
    by_cases hv₀ : v₀ ∈ C; · exact ⟨none, hv₀⟩
    obtain ⟨w, hw⟩ := C.nonempty_supp; obtain ⟨p⟩ := hconn v₀ w
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart (C : Set V)ᶜ hv₀ (not_not.mpr hw)
    have hdF : ⟨d.edge, d.edge_mem⟩ ∈ F := by_contra fun hnot ↦ hd1 <|
      EdgeComponentCompl.mem_of_adj (not_not.mp hd2) d.adj.symm
        (by simpa [Sym2.eq_swap] using hnot)
    exact ⟨some ⟨d.snd, Set.mem_biUnion hdF (Sym2.mem_mk_right d.fst d.snd)⟩, not_not.mp hd2⟩
  refine Finite.of_injective (fun C ↦ (hpick C).choose) fun C₁ C₂ h ↦ ?_
  have h1 := (hpick C₁).choose_spec; have h2 := (hpick C₂).choose_spec; dsimp only at h
  cases h0 : (hpick C₁).choose <;>
    (rw [h0] at h1; rw [← h, h0] at h2; exact ConnectedComponent.eq_of_common_vertex h1 h2)

/-- Infinite connected components of `G \ F`. -/
@[expose] def InfEdgeComponentCompl (G : SimpleGraph V) (F : Set G.edgeSet) : Type u :=
  {C : G.EdgeComponentCompl F // (C.supp : Set V).Infinite}

lemma infEdgeComponentCompl_def (G : SimpleGraph V) (F : Set G.edgeSet) :
    G.InfEdgeComponentCompl F = {C : G.EdgeComponentCompl F // (C.supp : Set V).Infinite} := rfl

instance instSetLikeInfEdgeComponentCompl {F : Set G.edgeSet} :
    SetLike (G.InfEdgeComponentCompl F) V where
  coe C := (C.1 : Set V); coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

lemma InfEdgeComponentCompl.coe_def {F : Set G.edgeSet} (C : G.InfEdgeComponentCompl F) :
    (C : Set V) = (C.1 : Set V) := rfl

@[simp, grind =] lemma InfEdgeComponentCompl.mem_iff {F : Set G.edgeSet}
    {C : G.InfEdgeComponentCompl F} {v : V} : v ∈ C ↔ v ∈ C.1 := Iff.rfl

@[ext] theorem InfEdgeComponentCompl.ext {F : Set G.edgeSet}
    {C₁ C₂ : G.InfEdgeComponentCompl F} (h : C₁.1 = C₂.1) : C₁ = C₂ := Subtype.ext h

theorem InfEdgeComponentCompl.infinite {F : Set G.edgeSet} (C : G.InfEdgeComponentCompl F) :
    (C : Set V).Infinite := C.2

theorem InfEdgeComponentCompl.nonempty {F : Set G.edgeSet} (C : G.InfEdgeComponentCompl F) :
    (C : Set V).Nonempty := C.1.nonempty_supp

/-- Restriction map sending an infinite component of `G \ F₂` to that of `G \ F₁` (`F₁ ⊆ F₂`). -/
def InfEdgeComponentCompl.hom {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂)
    (C : G.InfEdgeComponentCompl F₂) : G.InfEdgeComponentCompl F₁ :=
  ⟨C.1.hom h, C.1.hom_infinite h C.2⟩

lemma InfEdgeComponentCompl.hom_def {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂)
    (C : G.InfEdgeComponentCompl F₂) :
    C.hom h = ⟨C.1.hom h, C.1.hom_infinite h C.2⟩ := by rw [hom]

@[simp, grind =] lemma InfEdgeComponentCompl.coe_hom {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂)
    (C : G.InfEdgeComponentCompl F₂) : (C.hom h).1 = C.1.hom h := by rw [hom_def]

theorem InfEdgeComponentCompl.hom_refl {F : Set G.edgeSet} (C : G.InfEdgeComponentCompl F) :
    C.hom (subset_refl F) = C :=
  InfEdgeComponentCompl.ext (by rw [coe_hom, EdgeComponentCompl.hom_refl])

theorem InfEdgeComponentCompl.hom_trans {F₁ F₂ F₃ : Set G.edgeSet}
    (C : G.InfEdgeComponentCompl F₃) (h : F₂ ⊆ F₃) (h' : F₁ ⊆ F₂) :
    C.hom (h'.trans h) = (C.hom h).hom h' :=
  InfEdgeComponentCompl.ext (by rw [coe_hom, coe_hom, coe_hom, EdgeComponentCompl.hom_trans])

theorem finite_infEdgeComponentCompl_of_connected (hconn : G.Connected)
    {F : Set G.edgeSet} (hF : F.Finite) : Finite (G.InfEdgeComponentCompl F) :=
  let _ : Finite (G.EdgeComponentCompl F) := finite_edgeComponentCompl_of_connected hconn hF
  Finite.of_injective Subtype.val Subtype.val_injective

/-! ### 2. Line-Graph Correspondence -/

/-- The canonical ray in `G.lineGraph` traced by consecutive edges of `r`. -/
def Ray.toLineRay (r : G.Ray) : G.lineGraph.Ray :=
  let f : ℕ → G.edgeSet := fun n ↦ ⟨s(r.1 n, r.1 (n + 1)), r.adj n⟩
  have hinj : Function.Injective f := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact r.injective h1
    · exfalso; have := r.injective h1; have := r.injective h2; omega
  ⟨f, hinj, fun n ↦ lineGraph_adj_iff_exists.mpr
    ⟨hinj.ne (Nat.ne_of_lt (Nat.lt_succ_self n)), r.1 (n + 1), by simp [f]⟩⟩

@[simp, grind =] lemma Ray.toLineRay_apply (r : G.Ray) (n : ℕ) :
    r.toLineRay.1 n = ⟨s(r.1 n, r.1 (n + 1)), r.adj n⟩ := by rw [Ray.toLineRay]

private lemma mem_edgeComp_of_edge_share {F : Set G.edgeSet} {C : G.EdgeComponentCompl F}
    {e : G.edgeSet} (heF : e ∉ F) {z w : V} (hz : z ∈ C)
    (hze : z ∈ (e : Sym2 V)) (hwe : w ∈ (e : Sym2 V)) : w ∈ C := by
  rcases eq_or_ne w z with rfl | hne; · exact hz
  obtain ⟨e', heG⟩ := e; induction e' using Sym2.ind with | _ u v =>
  rcases Sym2.mem_iff.mp hze with rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl
  · exact absurd rfl hne
  · exact EdgeComponentCompl.mem_of_adj hz heG heF
  · exact EdgeComponentCompl.mem_of_adj hz heG.symm fun hF ↦
      heF ((Subtype.ext Sym2.eq_swap : (⟨s(z, w), heG.symm⟩ : G.edgeSet) = ⟨s(w, z), heG⟩) ▸ hF)
  · exact absurd rfl hne

private lemma mem_edgeComp_of_lineGraph_walk {F : Set G.edgeSet} {C : G.EdgeComponentCompl F}
    {a b : (Fᶜ : Set G.edgeSet)} (q : (G.lineGraph.induce Fᶜ).Walk a b)
    (ha : ∀ x ∈ (a.1 : Sym2 V), x ∈ C) : ∀ x ∈ (b.1 : Sym2 V), x ∈ C := by
  induction q with
  | nil => exact ha
  | @cons _ y _ hadj _ ih => exact ih fun w hw ↦
    let ⟨_, z₀, hz₀x, hz₀y⟩ := lineGraph_adj_iff_exists.mp hadj
    mem_edgeComp_of_edge_share y.2 (ha z₀ hz₀x) hz₀y hw

private lemma exists_edge_in_infEdgeComp {F : Set G.edgeSet}
    (C : G.InfEdgeComponentCompl F) (u : V) (hu : u ∈ C.1) :
    ∃ e : G.edgeSet, e ∉ F ∧ u ∈ (e : Sym2 V) ∧ ∀ v ∈ (e : Sym2 V), v ∈ C.1 := by
  obtain ⟨w, hwC, hne⟩ := (C.2.sdiff (Set.finite_singleton u)).nonempty
  obtain ⟨p⟩ := C.1.connected_induce_supp ⟨u, hu⟩ ⟨w, hwC⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    rename_i y _; obtain ⟨hadjG, hnotS⟩ :=
      deleteEdges_adj.mp (hadj : (G.deleteEdges (Subtype.val '' F)).Adj u y.1)
    exact ⟨⟨s(u, y.1), hadjG⟩, fun hF ↦ hnotS ⟨_, hF, rfl⟩, by simp, fun v hv ↦
      (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ hu) fun h ↦ h ▸ y.2⟩

private lemma lineGraph_induce_reachable_of_walk {F : Set G.edgeSet}
    {e₁ e₂ : G.edgeSet} (he₁F : e₁ ∉ F) (he₂F : e₂ ∉ F)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (e₁ : Sym2 V)) (hu₂ : u₂ ∈ (e₂ : Sym2 V))
    (p : (G.deleteEdges (Subtype.val '' F)).Walk u₁ u₂) :
    (G.lineGraph.induce Fᶜ).Reachable ⟨e₁, he₁F⟩ ⟨e₂, he₂F⟩ := by
  have hsh : ∀ {a b : G.edgeSet} (ha : a ∉ F) (hb : b ∉ F) {x : V}, x ∈ (a : Sym2 V) →
      x ∈ (b : Sym2 V) → (G.lineGraph.induce Fᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun ha hb _ xa xb ↦
    (eq_or_ne _ _).elim (fun h ↦ by subst h; exact Reachable.refl _)
      fun hne ↦ Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨hne, _, xa, xb⟩)
  induction p generalizing e₁ with
  | nil => exact hsh he₁F he₂F hu₁ hu₂
  | @cons a b _ hadj _ ih =>
    obtain ⟨hadjG, hnotS⟩ := deleteEdges_adj.mp hadj
    let e' : G.edgeSet := ⟨s(a, b), hadjG⟩
    exact (hsh he₁F (fun hF ↦ hnotS ⟨e', hF, rfl⟩) hu₁ (by simp [e'])).trans
      (ih (fun hF ↦ hnotS ⟨e', hF, rfl⟩) (by simp [e']) hu₂)

private lemma exists_lineComp_of_infEdgeComp {F : Set G.edgeSet} (C : G.InfEdgeComponentCompl F) :
    ∃ D : {D : G.lineGraph.ComponentCompl F // (D : Set G.edgeSet).Infinite},
      ∀ e : G.edgeSet, e ∈ D.1 ↔ e ∉ F ∧ ∀ v ∈ (e : Sym2 V), v ∈ C.1 := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty
  obtain ⟨e₀, he₀F, -, he₀C⟩ := exists_edge_in_infEdgeComp C u₀ hu₀
  let D : G.lineGraph.ComponentCompl F := G.lineGraph.componentComplMk he₀F
  have hD_eq : ∀ e : G.edgeSet, e ∈ D ↔ e ∉ F ∧ ∀ v ∈ (e : Sym2 V), v ∈ C.1 := fun e ↦ by
    refine ⟨fun heD ↦ ⟨D.notMem_of_mem heD, fun v hv ↦ ?_⟩, fun ⟨heF, heC⟩ ↦ ?_⟩
    · obtain ⟨p⟩ := ConnectedComponent.exact heD.choose_spec
      exact mem_edgeComp_of_lineGraph_walk p.reverse he₀C v hv
    · rcases e with ⟨⟨a, b⟩, _⟩; rcases e₀ with ⟨⟨c, d⟩, _⟩
      obtain ⟨p⟩ := C.1.connected_induce_supp ⟨c, he₀C c (by simp)⟩ ⟨a, heC a (by simp)⟩
      exact ⟨heF, ConnectedComponent.eq.mpr (lineGraph_induce_reachable_of_walk heF he₀F
        (Sym2.mem_mk_left a b) (Sym2.mem_mk_left c d)
        (p.map { toFun := Subtype.val, map_rel' := id }).reverse)⟩
  refine ⟨⟨D, by_contra fun hfin ↦ C.2 ((finite_edgeEndpoints (Set.not_infinite.mp hfin)).subset
    fun v hv ↦ let ⟨e, heF, hve, heC⟩ := exists_edge_in_infEdgeComp C v hv
      Set.mem_biUnion ((hD_eq e).mpr ⟨heF, heC⟩) hve)⟩, hD_eq⟩

private lemma exists_edgeComp_of_infLineComp {F : Set G.edgeSet}
    (D : {D : G.lineGraph.ComponentCompl F // (D : Set G.edgeSet).Infinite}) :
    ∃ C : G.InfEdgeComponentCompl F,
      ∀ e : G.edgeSet, e ∈ D.1 ↔ e ∉ F ∧ ∀ v ∈ (e : Sym2 V), v ∈ C.1 := by
  obtain ⟨e₀, he₀D⟩ := D.1.nonempty; rcases e₀ with ⟨⟨u₀, v₀⟩, he₀G⟩
  let C : G.EdgeComponentCompl F := (G.deleteEdges (Subtype.val '' F)).connectedComponentMk u₀
  have hD_sub : ∀ e ∈ D.1, ∀ v ∈ (e : Sym2 V), v ∈ C := fun e heD v hv ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact (heD.choose_spec.trans he₀D.choose_spec.symm)
    exact mem_edgeComp_of_lineGraph_walk p.reverse (fun x hx ↦ mem_edgeComp_of_edge_share
      (D.1.notMem_of_mem he₀D) ConnectedComponent.connectedComponentMk_mem
      (Sym2.mem_mk_left u₀ v₀) hx) v hv
  have hC_inf : (C : Set V).Infinite := by_contra fun hfin ↦ by
    have : Finite C := (Set.not_infinite.mp hfin).to_subtype
    have hp : ∀ e : D.1, ∃ p : C × C, e.1.1 = s(p.1.1, p.2.1) := fun e ↦ by
      rcases e with ⟨e', heD⟩; rcases e' with ⟨⟨a, b⟩, _⟩
      exact ⟨⟨⟨a, hD_sub _ heD a (by simp)⟩, ⟨b, hD_sub _ heD b (by simp)⟩⟩, rfl⟩
    refine D.2 (Set.finite_coe_iff.mp
      (Finite.of_injective (fun e ↦ (hp e).choose) fun a b h ↦ ?_))
    ext1; ext1
    exact (hp a).choose_spec.trans ((congrArg (fun p : C × C ↦ s(p.1.1, p.2.1)) h).trans
      (hp b).choose_spec.symm)
  refine ⟨⟨C, hC_inf⟩, fun e ↦ ⟨fun heD ↦ ⟨D.1.notMem_of_mem heD, hD_sub e heD⟩, ?_⟩⟩
  rintro ⟨heF, heC⟩; obtain ⟨D', hD'_eq⟩ := exists_lineComp_of_infEdgeComp ⟨C, hC_inf⟩
  exact (ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr
    ⟨_, he₀D, (hD'_eq _).mpr ⟨D.1.notMem_of_mem he₀D, hD_sub _ he₀D⟩⟩)) ▸
    (hD'_eq e).mpr ⟨heF, heC⟩

/-- Canonical bijection between infinite components of `G \ F` and infinite components of
`L(G) \ F`. -/
noncomputable def infEdgeCompEquivInfLineComp (G : SimpleGraph V) (F : Set G.edgeSet) :
    G.InfEdgeComponentCompl F ≃
      {D : G.lineGraph.ComponentCompl F // (D : Set G.edgeSet).Infinite} where
  toFun C := (exists_lineComp_of_infEdgeComp C).choose
  invFun D := (exists_edgeComp_of_infLineComp D).choose
  left_inv C := by
    ext1; let D := (exists_lineComp_of_infEdgeComp C).choose
    obtain ⟨⟨e₀, he₀G⟩, he₀D⟩ := D.1.nonempty; induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have hD := (exists_edgeComp_of_infLineComp D).choose_spec ⟨s(u₀, v₀), he₀G⟩
    have hC := (exists_lineComp_of_infEdgeComp C).choose_spec ⟨s(u₀, v₀), he₀G⟩
    exact ConnectedComponent.eq_of_common_vertex
      ((hD.mp he₀D).2 u₀ (by simp)) ((hC.mp he₀D).2 u₀ (by simp))
  right_inv D := by
    ext1; apply ComponentCompl.pairwise_disjoint.eq; rw [Set.not_disjoint_iff]
    let C := (exists_edgeComp_of_infLineComp D).choose; obtain ⟨e₀, he₀D⟩ := D.1.nonempty
    exact ⟨e₀, ((exists_lineComp_of_infEdgeComp C).choose_spec e₀).mpr
      (((exists_edgeComp_of_infLineComp D).choose_spec e₀).mp he₀D), he₀D⟩

theorem mem_infEdgeCompEquivInfLineComp_iff {F : Set G.edgeSet}
    (C : G.InfEdgeComponentCompl F) (e : G.edgeSet) :
    e ∈ (infEdgeCompEquivInfLineComp G F C).1 ↔ e ∉ F ∧ ∀ v ∈ (e : Sym2 V), v ∈ C.1 := by
  rw [infEdgeCompEquivInfLineComp]; exact (exists_lineComp_of_infEdgeComp C).choose_spec e

theorem infEdgeCompEquivInfLineComp_hom {F₁ F₂ : Set G.edgeSet} (h : F₁ ⊆ F₂)
    (C : G.InfEdgeComponentCompl F₂) :
    (infEdgeCompEquivInfLineComp G F₂ C).1.hom h =
      (infEdgeCompEquivInfLineComp G F₁ (C.hom h)).1 := by
  rw [ComponentCompl.hom_eq_iff_le]; intro e he
  obtain ⟨heF₂, heC⟩ := (mem_infEdgeCompEquivInfLineComp_iff C e).mp he
  exact (mem_infEdgeCompEquivInfLineComp_iff (C.hom h) e).mpr
    ⟨fun heF₁ ↦ heF₂ (h heF₁), fun v hv ↦ C.1.subset_hom h (heC v hv)⟩

/-! ### 3. Edge-Ends and Injection into Line-Graph Ends -/

/-- Every ray eventually avoids any finite edge set `F`. -/
theorem Ray.eventually_edges_notMem_of_finite (r : G.Ray) {F : Set G.edgeSet} (hF : F.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, ⟨s(r.1 n, r.1 (n + 1)), r.adj n⟩ ∉ F :=
  r.toLineRay.eventually_notMem_of_finite hF

/-- The unique connected component of `G \ F` containing a tail of `r`, for finite `F`. -/
noncomputable def Ray.edgeEndComponent (r : G.Ray) {F : Set G.edgeSet} (hF : F.Finite) :
    G.EdgeComponentCompl F :=
  (G.deleteEdges (Subtype.val '' F)).connectedComponentMk
    (r.1 (r.eventually_edges_notMem_of_finite hF).choose)

/-- Every ray eventually stays in `r.edgeEndComponent hF`. -/
theorem Ray.eventually_mem_edgeEndComponent (r : G.Ray) {F : Set G.edgeSet} (hF : F.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ r.edgeEndComponent hF := by
  let N := (r.eventually_edges_notMem_of_finite hF).choose
  have hN := (r.eventually_edges_notMem_of_finite hF).choose_spec
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ConnectedComponent.connectedComponentMk_mem
  | succ d ih =>
    exact EdgeComponentCompl.mem_of_adj (ih (Nat.le_add_right N d)) (r.adj (N + d))
      (hN (N + d) (Nat.le_add_right N d))

/-- `r.edgeEndComponent hF = C` iff a tail of `r` lies in `C`. -/
theorem Ray.edgeEndComponent_eq_iff (r : G.Ray) {F : Set G.edgeSet} (hF : F.Finite)
    {C : G.EdgeComponentCompl F} : r.edgeEndComponent hF = C ↔ ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ C := by
  refine ⟨fun h ↦ h ▸ r.eventually_mem_edgeEndComponent hF, fun ⟨N₁, hN₁⟩ ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := r.eventually_mem_edgeEndComponent hF
  exact ConnectedComponent.eq_of_common_vertex
    (hN₂ _ (le_max_right N₁ N₂)) (hN₁ _ (le_max_left _ _))

/-- Every edge-end component of a ray is infinite. -/
theorem Ray.edgeEndComponent_infinite (r : G.Ray) {F : Set G.edgeSet} (hF : F.Finite) :
    (r.edgeEndComponent hF : Set V).Infinite := by
  obtain ⟨N, hN⟩ := r.eventually_mem_edgeEndComponent hF
  exact (Set.infinite_range_of_injective (fun i j h ↦ by
    have := r.injective h; omega : Function.Injective (fun k ↦ r.1 (N + k)))).mono
    (Set.range_subset_iff.mpr fun k ↦ hN (N + k) (Nat.le_add_right N k))

/-- Compatibility of `Ray.edgeEndComponent` under edge-set inclusion. -/
theorem Ray.hom_edgeEndComponent (r : G.Ray) {F₁ F₂ : Set G.edgeSet}
    (h : F₁ ⊆ F₂) (hF₂ : F₂.Finite) :
    (r.edgeEndComponent hF₂).hom h = r.edgeEndComponent (hF₂.subset h) := by
  rw [EdgeComponentCompl.hom_eq_iff_not_disjoint, Set.not_disjoint_iff]
  obtain ⟨N₁, hN₁⟩ := r.eventually_mem_edgeEndComponent hF₂
  obtain ⟨N₂, hN₂⟩ := r.eventually_mem_edgeEndComponent (hF₂.subset h)
  exact ⟨r.1 (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

/-- The line-graph component of `r.toLineRay` corresponds to `r.edgeEndComponent hF`. -/
theorem Ray.toLineRay_endComponent_eq (r : G.Ray) {F : Set G.edgeSet} (hF : F.Finite) :
    r.toLineRay.endComponent hF = (infEdgeCompEquivInfLineComp G F
      ⟨r.edgeEndComponent hF, r.edgeEndComponent_infinite hF⟩).1 := by
  rw [Ray.endComponent_eq_iff]; obtain ⟨N₁, hN₁⟩ := r.eventually_mem_edgeEndComponent hF
  obtain ⟨N₂, hN₂⟩ := r.eventually_edges_notMem_of_finite hF
  refine ⟨max N₁ N₂, fun n hn ↦ (mem_infEdgeCompEquivInfLineComp_iff _ _).mpr
    ⟨hN₂ n ((le_max_right N₁ N₂).trans hn), fun v hv ↦ ?_⟩⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hN₁ n ((le_max_left N₁ N₂).trans hn)
  · exact hN₁ (n + 1) ((le_max_left N₁ N₂).trans (Nat.le_succ_of_le hn))

/-- Two rays are edge-end equivalent if no finite edge set separates their tails. -/
def EdgeRayEquiv (G : SimpleGraph V) (r₁ r₂ : G.Ray) : Prop :=
  ∀ ⦃F : Set G.edgeSet⦄ (hF : F.Finite), r₁.edgeEndComponent hF = r₂.edgeEndComponent hF

@[simp, grind =] lemma edgeRayEquiv_iff {r₁ r₂ : G.Ray} :
    G.EdgeRayEquiv r₁ r₂ ↔
      ∀ ⦃F : Set G.edgeSet⦄ (hF : F.Finite), r₁.edgeEndComponent hF = r₂.edgeEndComponent hF :=
  Iff.rfl

@[refl] theorem EdgeRayEquiv.refl (r : G.Ray) : G.EdgeRayEquiv r r := fun _ _ ↦ rfl

@[symm] theorem EdgeRayEquiv.symm {r₁ r₂ : G.Ray} (h : G.EdgeRayEquiv r₁ r₂) :
    G.EdgeRayEquiv r₂ r₁ := fun _ hF ↦ (h hF).symm

@[trans] theorem EdgeRayEquiv.trans {r₁ r₂ r₃ : G.Ray} (h₁ : G.EdgeRayEquiv r₁ r₂)
    (h₂ : G.EdgeRayEquiv r₂ r₃) : G.EdgeRayEquiv r₁ r₃ := fun _ hF ↦ (h₁ hF).trans (h₂ hF)

/-- Setoid on `G.Ray` induced by `SimpleGraph.EdgeRayEquiv`. -/
def edgeRaySetoid (G : SimpleGraph V) : Setoid G.Ray :=
  ⟨G.EdgeRayEquiv, ⟨EdgeRayEquiv.refl, EdgeRayEquiv.symm, EdgeRayEquiv.trans⟩⟩

/-- Two rays in `G` are edge-end equivalent iff their line rays are vertex-end equivalent in
`G.lineGraph`. -/
theorem edgeRayEquiv_iff_lineGraph_rayEquiv {r₁ r₂ : G.Ray} :
    G.EdgeRayEquiv r₁ r₂ ↔ G.lineGraph.RayEquiv r₁.toLineRay r₂.toLineRay := by
  simp only [edgeRayEquiv_iff, rayEquiv_iff]; refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · rw [r₁.toLineRay_endComponent_eq hF, r₂.toLineRay_endComponent_eq hF]
    exact congrArg Subtype.val
      (congrArg (infEdgeCompEquivInfLineComp G F) (InfEdgeComponentCompl.ext (h hF)))
  · have heq := h hF; rw [r₁.toLineRay_endComponent_eq hF, r₂.toLineRay_endComponent_eq hF] at heq
    exact congrArg Subtype.val ((infEdgeCompEquivInfLineComp G F).injective (Subtype.ext heq))

/-- Edge-ends of a simple graph `G`, defined as rays modulo `SimpleGraph.EdgeRayEquiv`. -/
def EdgeEnd (G : SimpleGraph V) : Type u := Quotient (edgeRaySetoid G)

lemma edgeEnd_def (G : SimpleGraph V) : G.EdgeEnd = Quotient (edgeRaySetoid G) := by rw [EdgeEnd]

/-- The edge-end represented by a ray `r`. -/
def Ray.toEdgeEnd (r : G.Ray) : G.EdgeEnd := Quotient.mk (edgeRaySetoid G) r

@[simp, grind =] lemma Ray.toEdgeEnd_eq_iff {r₁ r₂ : G.Ray} :
    r₁.toEdgeEnd = r₂.toEdgeEnd ↔ G.EdgeRayEquiv r₁ r₂ := by
  rw [Ray.toEdgeEnd]; change Quotient.mk (edgeRaySetoid G) r₁ = Quotient.mk _ r₂ ↔ _
  exact Quotient.eq

theorem EdgeEnd.ind {motive : G.EdgeEnd → Prop}
    (h : ∀ r : G.Ray, motive r.toEdgeEnd) (e : G.EdgeEnd) : motive e := Quotient.ind h e

/-- The component of `G \ F` in which an edge-end `e` lives, for finite `F`. -/
noncomputable def EdgeEnd.edgeComponent (e : G.EdgeEnd) {F : Set G.edgeSet} (hF : F.Finite) :
    G.EdgeComponentCompl F :=
  Quotient.liftOn e (fun r ↦ r.edgeEndComponent hF) (fun _ _ h ↦ h hF)

@[simp, grind =] lemma EdgeEnd.edgeComponent_toEdgeEnd (r : G.Ray) {F : Set G.edgeSet}
    (hF : F.Finite) : r.toEdgeEnd.edgeComponent hF = r.edgeEndComponent hF := by
  rw [EdgeEnd.edgeComponent, Ray.toEdgeEnd]; rfl

theorem EdgeEnd.edgeComponent_infinite (e : G.EdgeEnd) {F : Set G.edgeSet} (hF : F.Finite) :
    (e.edgeComponent hF : Set V).Infinite := by
  induction e using EdgeEnd.ind with | h r =>
  rw [EdgeEnd.edgeComponent_toEdgeEnd]; exact r.edgeEndComponent_infinite hF

theorem EdgeEnd.hom_edgeComponent (e : G.EdgeEnd) {F₁ F₂ : Set G.edgeSet}
    (h : F₁ ⊆ F₂) (hF₂ : F₂.Finite) :
    (e.edgeComponent hF₂).hom h = e.edgeComponent (hF₂.subset h) := by
  induction e using EdgeEnd.ind with | h r =>
  simp only [EdgeEnd.edgeComponent_toEdgeEnd]; exact r.hom_edgeEndComponent h hF₂

theorem EdgeEnd.eq_iff_edgeComponent_eq {e₁ e₂ : G.EdgeEnd} :
    e₁ = e₂ ↔
      ∀ ⦃F : Set G.edgeSet⦄ (hF : F.Finite), e₁.edgeComponent hF = e₂.edgeComponent hF := by
  induction e₁ using EdgeEnd.ind with | h r₁ => induction e₂ using EdgeEnd.ind with | h r₂ =>
  simp only [Ray.toEdgeEnd_eq_iff, EdgeEnd.edgeComponent_toEdgeEnd, edgeRayEquiv_iff]

/-- The canonical injection from edge-ends of `G` to vertex-ends of `G.lineGraph`. -/
def EdgeEnd.toLineGraphEnd (e : G.EdgeEnd) : G.lineGraph.GraphEnd :=
  Quotient.liftOn e (fun r ↦ r.toLineRay.toEnd)
    (fun _ _ h ↦ Ray.toEnd_eq_iff.mpr (edgeRayEquiv_iff_lineGraph_rayEquiv.mp h))

@[simp, grind =] lemma EdgeEnd.toLineGraphEnd_toEdgeEnd (r : G.Ray) :
    r.toEdgeEnd.toLineGraphEnd = r.toLineRay.toEnd := by
  rw [EdgeEnd.toLineGraphEnd, Ray.toEdgeEnd]; rfl

theorem EdgeEnd.toLineGraphEnd_endComponent (e : G.EdgeEnd) {F : Set G.edgeSet} (hF : F.Finite) :
    e.toLineGraphEnd.endComponent hF = (infEdgeCompEquivInfLineComp G F
      ⟨e.edgeComponent hF, e.edgeComponent_infinite hF⟩).1 := by
  induction e using EdgeEnd.ind with | h r =>
  rw [EdgeEnd.toLineGraphEnd_toEdgeEnd, GraphEnd.endComponent_toEnd,
    r.toLineRay_endComponent_eq hF]; simp only [EdgeEnd.edgeComponent_toEdgeEnd]

theorem EdgeEnd.toLineGraphEnd_injective :
    Function.Injective (EdgeEnd.toLineGraphEnd (G := G)) := by
  intro e₁ e₂ h
  induction e₁ using EdgeEnd.ind with | h r₁ => induction e₂ using EdgeEnd.ind with | h r₂ =>
  rw [EdgeEnd.toLineGraphEnd_toEdgeEnd, EdgeEnd.toLineGraphEnd_toEdgeEnd] at h
  exact Ray.toEdgeEnd_eq_iff.mpr (edgeRayEquiv_iff_lineGraph_rayEquiv.mpr (Ray.toEnd_eq_iff.mp h))

/-! ### 4. Edge-Domination -/

/-- A vertex `v` *edge-dominates* `e` if `v` lies in `e.edgeComponent F` for all finite `F`. -/
def EdgeEnd.edgeDominates (e : G.EdgeEnd) (v : V) : Prop :=
  ∀ F : Finset G.edgeSet, v ∈ (e.edgeComponent F.finite_toSet).supp

lemma EdgeEnd.edgeDominates_def (e : G.EdgeEnd) (v : V) :
    e.edgeDominates v ↔ ∀ F : Finset G.edgeSet, v ∈ e.edgeComponent F.finite_toSet := Iff.rfl

@[simp, grind =] lemma EdgeEnd.edgeDominates_iff {e : G.EdgeEnd} {v : V} :
    e.edgeDominates v ↔ ∀ F : Finset G.edgeSet, v ∈ e.edgeComponent F.finite_toSet := Iff.rfl

theorem EdgeEnd.edgeDominates_iff_forall_finite {e : G.EdgeEnd} {v : V} :
    e.edgeDominates v ↔ ∀ ⦃F : Set G.edgeSet⦄ (hF : F.Finite), v ∈ e.edgeComponent hF := by
  refine ⟨fun h F hF ↦ ?_, fun h F ↦ h F.finite_toSet⟩
  have hcoe : (hF.toFinset : Set G.edgeSet) = F := hF.coe_toFinset
  have hv := h hF.toFinset; revert hv; generalize hF.toFinset = X at hcoe ⊢; subst hcoe; exact id

/-- Every vertex edge-dominating an edge-end has infinite degree in `G`. -/
theorem EdgeEnd.infinite_neighbors_of_edgeDominates {e : G.EdgeEnd} {v : V}
    (hv : e.edgeDominates v) : (G.neighborSet v).Infinite := by
  classical
  by_contra hfin; have : Finite (G.neighborSet v) := (Set.not_infinite.mp hfin).to_subtype
  have hS_fin : {a : G.edgeSet | v ∈ (a : Sym2 V)}.Finite :=
    (Set.finite_range fun w : G.neighborSet v ↦ (⟨s(v, w.1), w.2⟩ : G.edgeSet)).subset
      fun a ha ↦ by
        rcases a with ⟨⟨x, y⟩, hxy⟩; rcases Sym2.mem_iff.mp (ha : v ∈ s(x, y)) with rfl | rfl
        · exact ⟨⟨y, hxy⟩, rfl⟩
        · exact ⟨⟨x, hxy.symm⟩, Subtype.ext Sym2.eq_swap⟩
  let F := hS_fin.toFinset
  obtain ⟨w, hwC, hne⟩ :=
    ((e.edgeComponent_infinite F.finite_toSet).sdiff (Set.finite_singleton v)).nonempty
  obtain ⟨p⟩ := (e.edgeComponent F.finite_toSet).connected_induce_supp ⟨v, hv F⟩ ⟨w, hwC⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    rename_i y _; obtain ⟨hadjG, hnotS⟩ :=
      deleteEdges_adj.mp (hadj : (G.deleteEdges (Subtype.val '' (F : Set G.edgeSet))).Adj v y.1)
    exact hnotS ⟨⟨s(v, y.1), hadjG⟩, hS_fin.mem_toFinset.mpr (by simp : v ∈ s(v, y.1)), rfl⟩

private lemma same_side_of_walk_avoiding {F : Set G.edgeSet} {V₁ V₂ : Set V}
    (hcut : G.IsCut F V₁ V₂) {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ F, e.1 ∉ p.edges) :
    u ∈ V₁ ↔ v ∈ V₁ := by
  refine ⟨fun hu1 ↦ by_contra fun hv1 ↦ ?_, fun hv1 ↦ by_contra fun hu1 ↦ ?_⟩
  · have ⟨a, haF, hap⟩ :=
      hcut.exists_mem_of_walk hu1 ((hcut.mem_right_iff_notMem_left v).mpr hv1) p
    exact hp a haF hap
  · have ⟨a, haF, hap⟩ :=
      hcut.symm.exists_mem_of_walk ((hcut.mem_right_iff_notMem_left u).mpr hu1) hv1 p
    exact hp a haF hap

/-- If `v` edge-dominates `e = r.toEdgeEnd`, `v` and any tail of `r` lie on the same side of
every finite edge cut. -/
theorem EdgeEnd.eventually_same_side_of_edgeDominates {e : G.EdgeEnd} {v : V}
    (hv : e.edgeDominates v) {r : G.Ray} (hr : r.toEdgeEnd = e)
    {F : Set G.edgeSet} {V₁ V₂ : Set V} (hcut : G.IsCut F V₁ V₂) (hF : F.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, (v ∈ V₁ ↔ r.1 n ∈ V₁) := by
  have hvC : v ∈ r.edgeEndComponent hF := by
    rw [← EdgeEnd.edgeComponent_toEdgeEnd, hr]; exact edgeDominates_iff_forall_finite.mp hv hF
  obtain ⟨N, hN⟩ := r.eventually_mem_edgeEndComponent hF
  exact ⟨N, fun n hn ↦ let ⟨p, hp⟩ := (r.edgeEndComponent hF).exists_walk_avoiding hvC (hN n hn)
    same_side_of_walk_avoiding hcut p hp⟩

/-- A vertex edge-dominating `e = r.toEdgeEnd` is joined to `r` by infinitely many pairwise
edge-disjoint simple paths. -/
theorem EdgeEnd.exists_edge_disjoint_paths_of_edgeDominates {e : G.EdgeEnd} {v : V}
    (hv : e.edgeDominates v) {r : G.Ray} (hr : r.toEdgeEnd = e) :
    ∃ (idx : ℕ → ℕ) (P : ∀ k : ℕ, G.Walk v (r.1 (idx k))),
      StrictMono idx ∧ (∀ k, (P k).IsPath) ∧
      ∀ i j, i ≠ j → Disjoint {x | x ∈ (P i).edges} {x | x ∈ (P j).edges} := by
  classical
  have hnext : ∀ (nmin : ℕ) (S : Finset (Sym2 V)),
      ∃ (n : ℕ) (p : G.Walk v (r.1 n)), nmin ≤ n ∧ p.IsPath ∧ ∀ x ∈ p.edges, x ∉ S := by
    intro nmin S; let F : Set G.edgeSet := {a : G.edgeSet | a.1 ∈ S}
    have hF : F.Finite := S.finite_toSet.preimage Subtype.val_injective.injOn
    have hvC : v ∈ r.edgeEndComponent hF := by
      rw [← EdgeEnd.edgeComponent_toEdgeEnd, hr]; exact edgeDominates_iff_forall_finite.mp hv hF
    obtain ⟨N, hN⟩ := r.eventually_mem_edgeEndComponent hF
    obtain ⟨q, hq⟩ :=
      (r.edgeEndComponent hF).exists_walk_avoiding hvC (hN _ (le_max_right nmin N))
    exact ⟨max nmin N, q.toPath, le_max_left _ _, q.toPath.2, fun x hx hxS ↦ hq
      ⟨x, Walk.edges_subset_edgeSet q (Walk.edges_toPath_subset_edges q hx)⟩ hxS
      (Walk.edges_toPath_subset_edges q hx)⟩
  let acc : ℕ → Finset (Sym2 V) × ℕ := Nat.rec (∅, 0) fun _ p ↦
    let h := hnext p.2 p.1; (p.1 ∪ h.choose_spec.choose.edges.toFinset, h.choose + 1)
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → (acc a).1 ⊆ (acc b).1 := fun {a b} hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with | zero => rfl | succ _ ih => exact ih.trans Finset.subset_union_left
  refine ⟨fun k ↦ (hnext (acc k).2 (acc k).1).choose,
    fun k ↦ (hnext (acc k).2 (acc k).1).choose_spec.choose,
    strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hnext (acc (k + 1)).2 (acc (k + 1)).1).choose_spec.choose_spec.1,
    fun k ↦ (hnext (acc k).2 (acc k).1).choose_spec.choose_spec.2.1, fun i j hij ↦ ?_⟩
  have hdisj : ∀ {a b : ℕ}, a < b → Disjoint
      {x | x ∈ (hnext (acc a).2 (acc a).1).choose_spec.choose.edges}
      {x | x ∈ (hnext (acc b).2 (acc b).1).choose_spec.choose.edges} := fun {a b} hab ↦
    Set.disjoint_left.mpr fun x hxa hxb ↦ (hnext (acc b).2 (acc b).1).choose_spec.choose_spec.2.2
      x hxb (hS_mono (Nat.succ_le_of_lt hab)
        (Finset.mem_union_right _ (List.mem_toFinset.mpr hxa)))
  rcases lt_or_gt_of_ne hij with h | h <;> [exact hdisj h; exact (hdisj h).symm]

/-- Two vertices edge-dominating the same edge-end are joined by infinitely many pairwise
edge-disjoint simple paths. -/
theorem EdgeEnd.exists_edge_disjoint_paths_between_edgeDominates {e : G.EdgeEnd} {u v : V}
    (hu : e.edgeDominates u) (hv : e.edgeDominates v) :
    ∃ P : ℕ → G.Walk u v, (∀ n, (P n).IsPath) ∧
      ∀ i j, i ≠ j → Disjoint {x | x ∈ (P i).edges} {x | x ∈ (P j).edges} :=
  exists_edge_disjoint_paths_of_same_side_finite_cut fun _ _ _ hcut hF ↦
    let ⟨p, hp⟩ := (e.edgeComponent hF).exists_walk_avoiding
      (edgeDominates_iff_forall_finite.mp hu hF) (edgeDominates_iff_forall_finite.mp hv hF)
    same_side_of_walk_avoiding hcut p hp

/-! ### 5. Edge-End Space Topology and Witnesses -/

/-- Basic cylinder set `{e : G.EdgeEnd | e.edgeComponent F = C}` in `G.EdgeEnd`. -/
def edgeEndCylinder (G : SimpleGraph V) (F : Finset G.edgeSet)
    (C : G.EdgeComponentCompl (F : Set G.edgeSet)) : Set G.EdgeEnd :=
  {e : G.EdgeEnd | e.edgeComponent F.finite_toSet = C}

lemma edgeEndCylinder_def (G : SimpleGraph V) (F : Finset G.edgeSet)
    (C : G.EdgeComponentCompl (F : Set G.edgeSet)) :
    G.edgeEndCylinder F C = {e : G.EdgeEnd | e.edgeComponent F.finite_toSet = C} := by
  rw [edgeEndCylinder]

@[simp, grind =] theorem mem_edgeEndCylinder_iff {F : Finset G.edgeSet}
    {C : G.EdgeComponentCompl (F : Set G.edgeSet)} {e : G.EdgeEnd} :
    e ∈ G.edgeEndCylinder F C ↔ e.edgeComponent F.finite_toSet = C := by
  rw [edgeEndCylinder_def]; rfl

/-- The basis of cylinder sets for the edge-end topology on `G.EdgeEnd`. -/
def edgeEndSpaceBasis (G : SimpleGraph V) : Set (Set G.EdgeEnd) :=
  {s | ∃ (F : Finset G.edgeSet) (C : G.EdgeComponentCompl (F : Set G.edgeSet)),
    s = G.edgeEndCylinder F C}

lemma edgeEndSpaceBasis_def (G : SimpleGraph V) : G.edgeEndSpaceBasis =
    {s | ∃ (F : Finset G.edgeSet) (C : G.EdgeComponentCompl (F : Set G.edgeSet)),
      s = G.edgeEndCylinder F C} := by rw [edgeEndSpaceBasis]

/-- The canonical edge-end topology on `G.EdgeEnd`, generated by `G.edgeEndCylinder F C`. -/
instance instTopologicalSpaceEdgeEnd (G : SimpleGraph V) : TopologicalSpace G.EdgeEnd :=
  TopologicalSpace.generateFrom G.edgeEndSpaceBasis

theorem isOpen_edgeEndCylinder (G : SimpleGraph V) (F : Finset G.edgeSet)
    (C : G.EdgeComponentCompl (F : Set G.edgeSet)) : IsOpen (G.edgeEndCylinder F C) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by rw [edgeEndSpaceBasis_def]; exact ⟨F, C, rfl⟩)

theorem isTopologicalBasis_edgeEndSpaceBasis (G : SimpleGraph V) :
    TopologicalSpace.IsTopologicalBasis G.edgeEndSpaceBasis where
  exists_subset_inter := by
    classical
    rintro _ h₁ _ h₂ e ⟨he₁, he₂⟩; rw [edgeEndSpaceBasis_def] at h₁ h₂
    obtain ⟨F₁, C₁, rfl⟩ := h₁; obtain ⟨F₂, C₂, rfl⟩ := h₂
    rw [mem_edgeEndCylinder_iff] at he₁ he₂; let F := F₁ ∪ F₂
    refine ⟨G.edgeEndCylinder F (e.edgeComponent F.finite_toSet),
      by rw [edgeEndSpaceBasis_def]; exact ⟨F, _, rfl⟩, mem_edgeEndCylinder_iff.mpr rfl,
      fun e' he' ↦ ?_⟩
    rw [mem_edgeEndCylinder_iff] at he'
    have hm : ∀ {F₀ : Finset G.edgeSet} {C₀ : G.EdgeComponentCompl (F₀ : Set G.edgeSet)},
        F₀ ⊆ F → e.edgeComponent F₀.finite_toSet = C₀ → e' ∈ G.edgeEndCylinder F₀ C₀ :=
      fun hsub he₀ ↦ by
        rw [mem_edgeEndCylinder_iff, ← he₀, ← e'.hom_edgeComponent (Finset.coe_subset.mpr hsub)
          F.finite_toSet, he']
        exact e.hom_edgeComponent (Finset.coe_subset.mpr hsub) F.finite_toSet
    exact ⟨hm Finset.subset_union_left he₁, hm Finset.subset_union_right he₂⟩
  sUnion_eq := by
    ext e; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨G.edgeEndCylinder ∅ (e.edgeComponent (∅ : Finset G.edgeSet).finite_toSet),
      by rw [edgeEndSpaceBasis_def]; exact ⟨∅, _, rfl⟩, mem_edgeEndCylinder_iff.mpr rfl⟩
  eq_generateFrom := rfl

theorem isClosed_edgeEndCylinder (G : SimpleGraph V) (F : Finset G.edgeSet)
    (C : G.EdgeComponentCompl (F : Set G.edgeSet)) : IsClosed (G.edgeEndCylinder F C) := by
  rw [← isOpen_compl_iff]
  have hc : (G.edgeEndCylinder F C)ᶜ = ⋃ (D : G.EdgeComponentCompl (F : Set G.edgeSet)),
      ⋃ (_ : D ≠ C), G.edgeEndCylinder F D := by
    ext e; simp only [Set.mem_compl_iff, mem_edgeEndCylinder_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun hne ↦ ⟨_, hne, rfl⟩, fun ⟨_, hDC, heD⟩ heC ↦ hDC (heD.symm.trans heC)⟩
  rw [hc]; exact isOpen_iUnion fun D ↦ isOpen_iUnion fun _ ↦ G.isOpen_edgeEndCylinder F D

instance instT2SpaceEdgeEnd (G : SimpleGraph V) : T2Space G.EdgeEnd where
  t2 e₁ e₂ hne := by
    rw [ne_eq, EdgeEnd.eq_iff_edgeComponent_eq] at hne; push Not at hne
    obtain ⟨F, hF, hneF⟩ := hne; let X : Finset G.edgeSet := hF.toFinset
    have hcoe : (X : Set G.edgeSet) = F := hF.coe_toFinset
    have hneX : e₁.edgeComponent X.finite_toSet ≠ e₂.edgeComponent X.finite_toSet := by
      revert hneF; generalize X = Y at hcoe; subst hcoe; exact id
    refine ⟨G.edgeEndCylinder X _, G.edgeEndCylinder X _, G.isOpen_edgeEndCylinder X _,
      G.isOpen_edgeEndCylinder X _, mem_edgeEndCylinder_iff.mpr rfl,
      mem_edgeEndCylinder_iff.mpr rfl, Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_⟩
    rw [mem_edgeEndCylinder_iff] at he₁ he₂; exact hneX (he₁.symm.trans he₂)

end EdgeComponentCompl

section Witnesses

theorem isEmpty_edgeEnd_of_finite {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsEmpty G.EdgeEnd := ⟨fun e ↦ by
  induction e using EdgeEnd.ind with | h r =>
  have : Finite ℕ := Finite.of_injective r.1 r.injective; exact not_finite ℕ⟩

/-- Negative witness: the edgeless graph on any vertex type has empty edge-end space. -/
theorem isEmpty_edgeEnd_bot {V : Type u} : IsEmpty (⊥ : SimpleGraph V).EdgeEnd := ⟨fun e ↦ by
  induction e using EdgeEnd.ind with | h r => exact r.adj 0⟩

private lemma adj_hasse_nat_iff {m n : ℕ} : (hasse ℕ).Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  simp only [hasse_adj, covBy_iff_lt_and_eq_or_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, c⟩ ↦ .inl (by have := c (m + 1) (by omega) (by omega); omega))
      (fun ⟨_, c⟩ ↦ .inr (by have := c (n + 1) (by omega) (by omega); omega)),
    fun h ↦ h.elim (fun _ ↦ .inl ⟨by omega, fun _ _ _ ↦ by omega⟩)
      (fun _ ↦ .inr ⟨by omega, fun _ _ _ ↦ by omega⟩)⟩

private def hasseNatPosRay : (hasse ℕ).Ray :=
  ⟨id, Function.injective_id, fun _ ↦ adj_hasse_nat_iff.mpr (.inl rfl)⟩

/-- Positive witness: `SimpleGraph.hasse ℕ` has at least one edge-end. -/
theorem nonempty_edgeEnd_hasse_nat : Nonempty (hasse ℕ).EdgeEnd := ⟨hasseNatPosRay.toEdgeEnd⟩

theorem subsingleton_edgeEnd_hasse_nat : Subsingleton (hasse ℕ).EdgeEnd := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  induction e₁ using EdgeEnd.ind with | h r₁ => induction e₂ using EdgeEnd.ind with | h r₂ =>
  rw [Ray.toEdgeEnd_eq_iff]; intro F hF; classical
  have hS := finite_edgeEndpoints hF; let M := hS.toFinset.sup id + 1
  have htail : ∀ k ≥ M, ((hasse ℕ).deleteEdges (Subtype.val '' F)).Reachable M k := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction d with
    | zero => exact Reachable.refl M
    | succ d ih =>
      refine ih.trans (Adj.reachable (deleteEdges_adj.mpr ⟨adj_hasse_nat_iff.mpr (.inl rfl), ?_⟩))
      rintro ⟨a, haF, haeq⟩
      have hle : M + d ≤ hS.toFinset.sup id :=
        Finset.le_sup (f := id) (hS.mem_toFinset.mpr (Set.mem_biUnion haF (by rw [haeq]; simp)))
      omega
  have hcomp : ∀ r : (hasse ℕ).Ray, r.edgeEndComponent hF =
      ((hasse ℕ).deleteEdges (Subtype.val '' F)).connectedComponentMk M := fun r ↦ by
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_edgeEndComponent hF
    obtain ⟨N₂, hN₂⟩ := r.eventually_notMem_of_finite (Set.finite_lt_nat M)
    exact ConnectedComponent.eq_of_common_vertex (hN₁ _ (le_max_left N₁ N₂))
      (ConnectedComponent.eq.mpr (htail _ (Nat.le_of_not_lt (hN₂ _ (le_max_right N₁ N₂)))).symm)
  exact (hcomp r₁).trans (hcomp r₂).symm

/-- Positive witness: `SimpleGraph.hasse ℕ` has a unique edge-end. -/
theorem unique_edgeEnd_hasse_nat : Nonempty (Unique (hasse ℕ).EdgeEnd) :=
  ⟨⟨⟨hasseNatPosRay.toEdgeEnd⟩, fun _ ↦ subsingleton_edgeEnd_hasse_nat.elim _ _⟩⟩

/-- Witness with two distinct edge-ends in `hasse ℤ`. -/
theorem exists_two_distinct_edgeEnd_hasse_int : ∃ e₁ e₂ : (hasse ℤ).EdgeEnd, e₁ ≠ e₂ := by
  refine ⟨hasseIntPosRay.toEdgeEnd, hasseIntNegRay.toEdgeEnd, fun h ↦ ?_⟩
  let e₀ : (hasse ℤ).edgeSet := ⟨s((0 : ℤ), 1), adj_hasse_int_iff.mpr (.inl rfl)⟩
  have hcomp := (Ray.toEdgeEnd_eq_iff.mp h) (Set.finite_singleton e₀)
  obtain ⟨N₁, hN₁⟩ := hasseIntPosRay.eventually_mem_edgeEndComponent (Set.finite_singleton e₀)
  obtain ⟨N₂, hN₂⟩ := hasseIntNegRay.eventually_mem_edgeEndComponent (Set.finite_singleton e₀)
  let m := max (max N₁ N₂) 1
  have hm2 : ((hasse ℤ).deleteEdges (Subtype.val '' {e₀})).connectedComponentMk
      (hasseIntNegRay.1 m) = hasseIntPosRay.edgeEndComponent (Set.finite_singleton e₀) :=
    hcomp ▸ hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨p⟩ := ConnectedComponent.exact
    ((hN₁ m ((le_max_left _ _).trans (le_max_left _ _))).trans hm2.symm)
  have hm_ge : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max N₁ N₂) 1
  obtain ⟨d, _, hd1, hd2⟩ := p.reverse.exists_boundary_dart (Set.Iic (0 : ℤ))
    (by change -(m : ℤ) ≤ 0; omega) (by change ¬ (m : ℤ) ≤ 0; omega)
  have hd_eq : d.fst = 0 ∧ d.snd = 1 := by
    have hd_fst : d.fst ≤ 0 := hd1; have hd_snd : 0 < d.snd := Int.lt_of_not_ge hd2
    rcases adj_hasse_int_iff.mp (deleteEdges_adj.mp d.adj).1 with h1 | h1 <;> omega
  apply (deleteEdges_adj.mp d.adj).2; refine ⟨e₀, Set.mem_singleton e₀, ?_⟩
  symm; change s(d.fst, d.snd) = s((0 : ℤ), 1); rw [hd_eq.1, hd_eq.2]

/-- Positive domination witness: every vertex of `completeGraph ℕ` edge-dominates every
edge-end of `completeGraph ℕ`. -/
theorem edgeDominates_completeGraph_nat (e : (completeGraph ℕ).EdgeEnd) (v : ℕ) :
    e.edgeDominates v := by
  induction e using EdgeEnd.ind with | h r =>
  intro F; rw [EdgeEnd.edgeComponent_toEdgeEnd]
  obtain ⟨N₁, hN₁⟩ := r.eventually_mem_edgeEndComponent F.finite_toSet
  obtain ⟨N₂, hN₂⟩ := r.eventually_notMem_of_finite
    ((finite_edgeEndpoints F.finite_toSet).insert v)
  have hrn_not : r.1 (max N₁ N₂) ∉ insert v _ := hN₂ _ (le_max_right N₁ N₂)
  exact EdgeComponentCompl.mem_of_adj (hN₁ _ (le_max_left N₁ N₂))
    (fun h ↦ hrn_not (Or.inl h)) fun hmem ↦ hrn_not (Or.inr (Set.mem_biUnion hmem (by simp)))

/-- Negative domination witness: no integer vertex edge-dominates `hasseIntPosRay.toEdgeEnd`. -/
theorem not_edgeDominates_hasseIntPosRay (v : ℤ) :
    ¬ hasseIntPosRay.toEdgeEnd.edgeDominates v := fun hv ↦
  (EdgeEnd.infinite_neighbors_of_edgeDominates hv)
    (((Set.finite_singleton (v + 1)).insert (v - 1)).subset fun _ hw ↦ by
      rcases adj_hasse_int_iff.mp hw with h | h <;> simp <;> omega)

end Witnesses

end SimpleGraph
