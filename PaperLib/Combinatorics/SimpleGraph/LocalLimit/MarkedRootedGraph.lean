module

public import PaperLib.Combinatorics.SimpleGraph.ChordalMetric
public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Topology.Constructions

/-!
# Marked Rooted Locally Finite Graphs and Functorial Ball Truncations

Isomorphism classes of connected, locally finite simple graphs equipped with a distinguished root
vertex and vertex marks in a space `X`, together with functorial mark pushforwards, closed
combinatorial ball truncations, connected-component extraction, and Kőnig-compactness uniqueness of
ball towers, proved under standard Lean axioms.

Every connected locally finite simple graph has a countable vertex set
(`SimpleGraph.Connected.countable_of_locallyFinite`), so every model `(V, G, o, x)` in an arbitrary
universe transports canonically onto a subset of `ℕ`, yielding a small carrier
`SimpleGraph.LocalLimit.MarkedRootedGraphClass.{u} (X : Type u) : Type u` with zero universe bump
and its unmarked specialization `SimpleGraph.CountableRootedGraphClass : Type`.

## Main declarations

* `SimpleGraph.LocalLimit.MarkedRootedGraphClass`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.mk`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.mk_eq_iff`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.ind`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.exists_nat_rep`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.lift`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.lift₂`,
  `SimpleGraph.CountableRootedGraphClass`, `SimpleGraph.CountableRootedGraphClass.mk`,
  `SimpleGraph.CountableRootedGraphClass.mk_eq_iff`, `SimpleGraph.CountableRootedGraphClass.ind`.
* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.rootMark`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.rootDegree`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.IsFiniteGraph`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.HasBoundedDegree`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.ball`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.mapMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.forgetMarks`, `SimpleGraph.markedComponent`,
  `SimpleGraph.rootedComponent`.
* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.eq_iff_forall_ball_eq`,
  `SimpleGraph.CountableRootedGraphClass.eq_iff_forall_ball_eq`,
  `SimpleGraph.LocalLimit.instNontrivialMarkedRootedGraphClass`,
  `SimpleGraph.not_isFiniteGraph_intLineGraph`,
  `SimpleGraph.hasBoundedDegree_two_intLineGraph`.
-/

public section

universe u v v₁ v₂ w z

namespace SimpleGraph

/-! ### 1. Induced Ball and Component Helpers -/

section InduceHelpers
variable {V : Type v} {W : Type w}

/-- Any induced subgraph of a locally finite simple graph is locally finite. -/
noncomputable scoped instance instLocallyFiniteInduceOfLocallyFinite
    {G : SimpleGraph V} [G.LocallyFinite] (s : Set V) : (G.induce s).LocallyFinite := fun u ↦ by
  classical
  exact Fintype.ofFinset ((G.neighborFinset u.1).subtype (· ∈ s)) fun _ ↦ by
    simp [SimpleGraph.mem_neighborFinset]

private lemma walkLengthInduce {G : SimpleGraph V} {s : Set V} {x y : V}
    (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ s) : (p.induce s hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) (ih fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma walkSupportMemMetricBall {G : SimpleGraph V} {o y : V} {k : ℕ}
    (p : G.Walk o y) (hp : p.length ≤ k) {z : V} (hz : z ∈ p.support) : z ∈ G.metricBall o k := by
  classical
  exact mem_metricBall_iff_exists_walk.mpr
    ⟨p.takeUntil z hz, (p.length_takeUntil_le_length hz).trans hp⟩

/-- Vertices of the `k`-ball in the induced `n`-ball for `k ≤ n` coincide with `G.metricBall o k`.
-/
theorem mem_metricBall_induce_metricBall_iff {G : SimpleGraph V} {o : V} {k n : ℕ} (hkn : k ≤ n)
    (u : G.metricBall o n) :
    u ∈ (G.induce (G.metricBall o n)).metricBall ⟨o, G.self_mem_metricBall o n⟩ k ↔
      u.1 ∈ G.metricBall o k := by
  refine ⟨fun hu ↦ mem_metricBall_iff.mpr
    (((Embedding.induce (G := G) (G.metricBall o n)).toHom.edist_le _ u).trans
      (mem_metricBall_iff.mp hu)), fun hu ↦ ?_⟩
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hu
  refine mem_metricBall_iff_exists_walk.mpr ⟨p.induce (G.metricBall o n)
    (fun _ hz ↦ G.metricBall_mono hkn (walkSupportMemMetricBall p hp hz)), ?_⟩
  rwa [walkLengthInduce]

/-- Extended distance from the root inside the induced `k`-ball agrees with the ambient extended
distance in `G`. -/
theorem edist_induce_metricBall_eq {G : SimpleGraph V} {o : V} {k : ℕ} (u : G.metricBall o k) :
    (G.induce (G.metricBall o k)).edist ⟨o, G.self_mem_metricBall o k⟩ u = G.edist o u.1 := by
  refine le_antisymm ?_ ((Embedding.induce (G := G) (G.metricBall o k)).toHom.edist_le
    ⟨o, G.self_mem_metricBall o k⟩ u)
  have hu : G.edist o u.1 ≤ (k : ℕ∞) := mem_metricBall_iff.mp u.2
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hu)
  have hqle : q.length ≤ k := Nat.cast_le.mp (hq.le.trans hu)
  exact ((q.induce (G.metricBall o k) fun _ hz ↦
    walkSupportMemMetricBall q hqle hz).edist_le).trans_eq (by rw [walkLengthInduce, hq])

/-- For any simple graph `G` and vertex `v`, `G.induce {u | G.Reachable v u}` is connected. -/
theorem connected_induce_setOf_reachable (G : SimpleGraph V) (v : V) :
    (G.induce {u : V | G.Reachable v u}).Connected := by
  let o₀ : {u : V | G.Reachable v u} := ⟨v, Reachable.refl v⟩
  have hr : ∀ u : {u : V | G.Reachable v u},
      (G.induce {u : V | G.Reachable v u}).Reachable o₀ u := fun ⟨_, ⟨p⟩⟩ ↦ by
    classical exact ⟨p.induce {w : V | G.Reachable v w} fun z hz ↦ ⟨p.takeUntil z hz⟩⟩
  exact { preconnected := fun a b ↦ (hr a).symm.trans (hr b), nonempty := ⟨o₀⟩ }

/-- Restricts a graph isomorphism `φ : G₁ ≃g G₂` with `φ o₁ = o₂` to induced closed `k`-balls. -/
def isoInduceMetricBall {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂)
    {o₁ : V} {o₂ : W} (ho : φ o₁ = o₂) (k : ℕ) :
    G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k) where
  toFun u := ⟨φ u.1, mem_metricBall_iff.mpr ((ho ▸ φ.edist_eq o₁ u.1) ▸ mem_metricBall_iff.mp u.2)⟩
  invFun w := ⟨φ.symm w.1, by
    have ho' : φ.symm o₂ = o₁ := (RelIso.symm_apply_eq φ).mpr ho.symm
    exact mem_metricBall_iff.mpr ((ho' ▸ φ.symm.edist_eq o₂ w.1) ▸ mem_metricBall_iff.mp w.2)⟩
  left_inv u := Subtype.ext (RelIso.symm_apply_apply φ u.1)
  right_inv w := Subtype.ext (RelIso.apply_symm_apply φ w.1)
  map_rel_iff' := φ.map_rel_iff'

@[simp]
lemma isoInduceMetricBall_coe {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂)
    {o₁ : V} {o₂ : W} (ho : φ o₁ = o₂) (k : ℕ) (u : G₁.metricBall o₁ k) :
    (isoInduceMetricBall φ ho k u).1 = φ u.1 := by rfl

@[simp]
lemma isoInduceMetricBall_root {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂)
    {o₁ : V} {o₂ : W} (ho : φ o₁ = o₂) (k : ℕ) :
    isoInduceMetricBall φ ho k ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ =
      ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ := Subtype.ext ho

end InduceHelpers

/-! ### 2. Small Canonical Carrier `MarkedRootedGraphClass` -/

private structure SmallMarkedRootedGraph (X : Type u) : Type u where
  carrier : Set ℕ
  root : carrier
  graph : SimpleGraph carrier
  locallyFinite : graph.LocallyFinite
  connected : graph.Connected
  mark : carrier → X

private def SmallMarkedRootedGraph.IsIso {X : Type u} (R₁ R₂ : SmallMarkedRootedGraph X) : Prop :=
  ∃ φ : R₁.graph ≃g R₂.graph, φ R₁.root = R₂.root ∧ ∀ v : R₁.carrier, R₂.mark (φ v) = R₁.mark v

private def SmallMarkedRootedGraph.isoSetoid (X : Type u) : Setoid (SmallMarkedRootedGraph X) where
  r := SmallMarkedRootedGraph.IsIso
  iseqv :=
    ⟨fun _ ↦ ⟨Iso.refl, rfl, fun _ ↦ rfl⟩,
     fun ⟨φ, hr, hm⟩ ↦ ⟨φ.symm, (RelIso.symm_apply_eq φ).mpr hr.symm, fun w ↦ by
       have hw := hm (φ.symm w); rw [RelIso.apply_symm_apply] at hw; exact hw.symm⟩,
     fun ⟨φ₁, hr₁, hm₁⟩ ⟨φ₂, hr₂, hm₂⟩ ↦ ⟨φ₁.trans φ₂,
       by change φ₂ (φ₁ _) = _; rw [hr₁, hr₂],
       fun v ↦ by rw [RelIso.trans_apply, hm₂, hm₁]⟩⟩

namespace LocalLimit

/-- Isomorphism classes of connected, locally finite simple graphs equipped with a root vertex and
vertex marks in `X : Type u`, living in `Type u` with zero universe bump. -/
def MarkedRootedGraphClass (X : Type u) : Type u :=
  Quotient (SmallMarkedRootedGraph.isoSetoid X)

end LocalLimit

open LocalLimit

private def SmallMarkedRootedGraph.toClass {X : Type u} (R : SmallMarkedRootedGraph X) :
    MarkedRootedGraphClass X :=
  Quotient.mk (SmallMarkedRootedGraph.isoSetoid X) R

private def transportGraphIso {V : Type v} {W : Type w} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by simp

@[instance_reducible]
private noncomputable def transportLocallyFinite {V : Type v} {W : Type w}
    (G : SimpleGraph V) [G.LocallyFinite] (e : V ≃ W) : (G.comap e.symm).LocallyFinite := fun w ↦ by
  classical
  exact Fintype.ofFinset ((G.neighborFinset (e.symm w)).map e.toEmbedding) fun _ ↦ by
    simp [SimpleGraph.mem_neighborFinset]

private lemma transportConnected {V : Type v} {W : Type w} {G : SimpleGraph V}
    (hconn : G.Connected) (e : V ≃ W) : (G.comap e.symm).Connected := by
  obtain ⟨v₀⟩ := hconn.nonempty
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨e v₀⟩ }
  obtain ⟨p⟩ := hconn (e.symm a) (e.symm b)
  exact ⟨(p.map (transportGraphIso G e).toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩

private noncomputable def smallNatRange {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : Set ℕ :=
  let _ : Countable V := hconn.countable_of_locallyFinite
  Set.range (Classical.choose (exists_injective_nat V))

private noncomputable def smallNatEquiv {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : V ≃ smallNatRange hconn :=
  let _ : Countable V := hconn.countable_of_locallyFinite
  Equiv.ofInjective _ (Classical.choose_spec (exists_injective_nat V))

private noncomputable def toSmallMarkedRootedGraph {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    SmallMarkedRootedGraph X :=
  let e := smallNatEquiv hconn
  { carrier := smallNatRange hconn, root := e o, graph := G.comap e.symm,
    locallyFinite := transportLocallyFinite G e, connected := transportConnected hconn e,
    mark := fun a ↦ x (e.symm a) }

private noncomputable def toSmallMarkedRootedGraphIso {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    G ≃g (toSmallMarkedRootedGraph G hconn o x).graph :=
  transportGraphIso G (smallNatEquiv hconn)

private lemma toSmallMarkedRootedGraphIso_mark {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) (v : V) :
    (toSmallMarkedRootedGraph G hconn o x).mark (toSmallMarkedRootedGraphIso G hconn o x v) = x v :=
  congrArg x ((smallNatEquiv hconn).symm_apply_apply v)

/-- Constructs the rooted mark-preserving isomorphism class of a connected locally finite graph `G`
on an arbitrary vertex type `V : Type v`, rooted at `o : V` with vertex marks `x : V → X`. -/
noncomputable def LocalLimit.MarkedRootedGraphClass.mk {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    MarkedRootedGraphClass X :=
  (toSmallMarkedRootedGraph G hconn o x).toClass

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.mk_eq_iff {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁} {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X} :
    MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ = MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ ↔
      ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ ∀ v, x₂ (φ v) = x₁ v := by
  change Quotient.mk (SmallMarkedRootedGraph.isoSetoid X) _ =
      Quotient.mk (SmallMarkedRootedGraph.isoSetoid X) _ ↔ _
  rw [Quotient.eq]
  let e₁ := toSmallMarkedRootedGraphIso G₁ h₁ o₁ x₁
  let e₂ := toSmallMarkedRootedGraphIso G₂ h₂ o₂ x₂
  have hm₁ := toSmallMarkedRootedGraphIso_mark G₁ h₁ o₁ x₁
  have hm₂ := toSmallMarkedRootedGraphIso_mark G₂ h₂ o₂ x₂
  refine ⟨fun ⟨ψ, hr, hm⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm, ?_, fun v ↦ ?_⟩,
    fun ⟨φ, hr, hm⟩ ↦ ⟨(e₁.symm.trans φ).trans e₂, ?_, fun u ↦ ?_⟩⟩
  · change e₂.symm (ψ (e₁ o₁)) = o₂; exact (RelIso.symm_apply_eq e₂).mpr hr
  · have h2 := hm₂ (e₂.symm (ψ (e₁ v))); rw [RelIso.apply_symm_apply] at h2
    exact h2.symm.trans ((hm (e₁ v)).trans (hm₁ v))
  · change e₂ (φ (e₁.symm (e₁ o₁))) = e₂ o₂; rw [RelIso.symm_apply_apply, hr]
  · have h1 := hm₁ (e₁.symm u); rw [RelIso.apply_symm_apply] at h1
    exact (hm₂ (φ (e₁.symm u))).trans ((hm (e₁.symm u)).trans h1.symm)

private lemma toClass_eq_mk {X : Type u} (R : SmallMarkedRootedGraph X) :
    R.toClass =
      @MarkedRootedGraphClass.mk X R.carrier R.graph R.locallyFinite R.connected R.root R.mark := by
  let _ : R.graph.LocallyFinite := R.locallyFinite
  exact Quotient.sound ⟨toSmallMarkedRootedGraphIso R.graph R.connected R.root R.mark, rfl,
    toSmallMarkedRootedGraphIso_mark R.graph R.connected R.root R.mark⟩

/-- Every marked rooted graph class admits a concrete representative whose vertex set is a subset
of `ℕ`. -/
theorem LocalLimit.MarkedRootedGraphClass.exists_nat_rep {X : Type u} (q : MarkedRootedGraphClass X)
    :
    ∃ (S : Set ℕ) (G : SimpleGraph S) (hLF : G.LocallyFinite) (hconn : G.Connected)
      (o : S) (x : S → X),
      (let _ : G.LocallyFinite := hLF; MarkedRootedGraphClass.mk G hconn o x) = q := by
  obtain ⟨R, rfl⟩ := Quotient.exists_rep q
  exact ⟨R.carrier, R.graph, R.locallyFinite, R.connected, R.root, R.mark, (toClass_eq_mk R).symm⟩

/-- Induction principle for `MarkedRootedGraphClass X`: every class is represented by a countable
type `V : Type` with a connected locally finite graph. -/
theorem LocalLimit.MarkedRootedGraphClass.ind {X : Type u} {motive : MarkedRootedGraphClass X →
    Prop}
    (hmk : ∀ (V : Type) [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
      (hconn : G.Connected) (o : V) (x : V → X),
      motive (MarkedRootedGraphClass.mk G hconn o x))
    (q : MarkedRootedGraphClass X) : motive q := by
  refine Quotient.ind (fun R ↦ ?_) q
  change motive R.toClass; rw [toClass_eq_mk R]
  let _ : R.graph.LocallyFinite := R.locallyFinite
  have : Countable R.carrier := Subtype.countable
  exact hmk R.carrier R.graph R.connected R.root R.mark

/-- Lifts a universe-polymorphic mark-preserving rooted-isomorphism-invariant operation to
`MarkedRootedGraphClass X`. -/
def LocalLimit.MarkedRootedGraphClass.lift {X : Type u} {α : Sort w}
    (f : ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite], G.Connected → V → (V → X) → α)
    (hf : ∀ {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
      {x₁ : V₁ → X} {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂}
      {x₂ : V₂ → X}, (∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ ∀ v, x₂ (φ v) = x₁ v) →
      f G₁ h₁ o₁ x₁ = f G₂ h₂ o₂ x₂)
    (q : MarkedRootedGraphClass X) : α :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R ↦ @f R.carrier R.graph R.locallyFinite R.connected R.root R.mark)
    (fun R₁ R₂ h ↦ @hf R₁.carrier R₂.carrier R₁.graph R₁.locallyFinite R₁.connected R₁.root R₁.mark
      R₂.graph R₂.locallyFinite R₂.connected R₂.root R₂.mark h) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.lift_mk {X : Type u} {α : Sort w}
    (f : ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite], G.Connected → V → (V → X) → α)
    (hf : ∀ {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
      {x₁ : V₁ → X} {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂}
      {x₂ : V₂ → X}, (∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ ∀ v, x₂ (φ v) = x₁ v) →
      f G₁ h₁ o₁ x₁ = f G₂ h₂ o₂ x₂)
    {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    MarkedRootedGraphClass.lift f hf (MarkedRootedGraphClass.mk G hconn o x) = f G hconn o x := by
  let R := toSmallMarkedRootedGraph G hconn o x
  let _ : R.graph.LocallyFinite := R.locallyFinite
  exact (hf ⟨toSmallMarkedRootedGraphIso G hconn o x, rfl,
    toSmallMarkedRootedGraphIso_mark G hconn o x⟩).symm

/-- Binary lift of a rooted-isomorphism-invariant operation to
`MarkedRootedGraphClass X → MarkedRootedGraphClass Y → α`. -/
def LocalLimit.MarkedRootedGraphClass.lift₂ {X : Type u} {Y : Type z} {α : Sort w}
    (f : ∀ {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite], G₁.Connected → V₁ → (V₁ → X) →
      (G₂ : SimpleGraph V₂) → [G₂.LocallyFinite] → G₂.Connected → V₂ → (V₂ → Y) → α)
    (hf : ∀ {V₁ V₁' V₂ V₂' : Type}
      {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁} {x₁ : V₁ → X}
      {G₁' : SimpleGraph V₁'} [G₁'.LocallyFinite] {h₁' : G₁'.Connected} {o₁' : V₁'} {x₁' : V₁' → X}
      {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → Y}
      {G₂' : SimpleGraph V₂'} [G₂'.LocallyFinite] {h₂' : G₂'.Connected} {o₂' : V₂'} {x₂' : V₂' → Y},
      (∃ φ₁ : G₁ ≃g G₁', φ₁ o₁ = o₁' ∧ ∀ v, x₁' (φ₁ v) = x₁ v) →
      (∃ φ₂ : G₂ ≃g G₂', φ₂ o₂ = o₂' ∧ ∀ v, x₂' (φ₂ v) = x₂ v) →
      f G₁ h₁ o₁ x₁ G₂ h₂ o₂ x₂ = f G₁' h₁' o₁' x₁' G₂' h₂' o₂' x₂')
    (q₁ : MarkedRootedGraphClass X) (q₂ : MarkedRootedGraphClass Y) : α :=
  Quotient.lift₂ (s₁ := SmallMarkedRootedGraph.isoSetoid X)
    (s₂ := SmallMarkedRootedGraph.isoSetoid Y)
    (fun R₁ R₂ ↦ @f R₁.carrier R₂.carrier R₁.graph R₁.locallyFinite R₁.connected R₁.root R₁.mark
      R₂.graph R₂.locallyFinite R₂.connected R₂.root R₂.mark)
    (fun R₁ R₂ R₁' R₂' h₁ h₂ ↦ @hf R₁.carrier R₁'.carrier R₂.carrier R₂'.carrier
      R₁.graph R₁.locallyFinite R₁.connected R₁.root R₁.mark
      R₁'.graph R₁'.locallyFinite R₁'.connected R₁'.root R₁'.mark
      R₂.graph R₂.locallyFinite R₂.connected R₂.root R₂.mark
      R₂'.graph R₂'.locallyFinite R₂'.connected R₂'.root R₂'.mark h₁ h₂) q₁ q₂

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.lift₂_mk {X : Type u} {Y : Type z} {α : Sort w}
    (f : ∀ {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite], G₁.Connected → V₁ → (V₁ → X) →
      (G₂ : SimpleGraph V₂) → [G₂.LocallyFinite] → G₂.Connected → V₂ → (V₂ → Y) → α)
    (hf : ∀ {V₁ V₁' V₂ V₂' : Type}
      {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁} {x₁ : V₁ → X}
      {G₁' : SimpleGraph V₁'} [G₁'.LocallyFinite] {h₁' : G₁'.Connected} {o₁' : V₁'} {x₁' : V₁' → X}
      {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → Y}
      {G₂' : SimpleGraph V₂'} [G₂'.LocallyFinite] {h₂' : G₂'.Connected} {o₂' : V₂'} {x₂' : V₂' → Y},
      (∃ φ₁ : G₁ ≃g G₁', φ₁ o₁ = o₁' ∧ ∀ v, x₁' (φ₁ v) = x₁ v) →
      (∃ φ₂ : G₂ ≃g G₂', φ₂ o₂ = o₂' ∧ ∀ v, x₂' (φ₂ v) = x₂ v) →
      f G₁ h₁ o₁ x₁ G₂ h₂ o₂ x₂ = f G₁' h₁' o₁' x₁' G₂' h₂' o₂' x₂')
    {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ : V₁)
    (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ : V₂)
    (x₂ : V₂ → Y) :
    MarkedRootedGraphClass.lift₂ f hf
      (MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁) (MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂) =
      f G₁ h₁ o₁ x₁ G₂ h₂ o₂ x₂ := by
  let R₁ := toSmallMarkedRootedGraph G₁ h₁ o₁ x₁
  let R₂ := toSmallMarkedRootedGraph G₂ h₂ o₂ x₂
  let _ : R₁.graph.LocallyFinite := R₁.locallyFinite
  let _ : R₂.graph.LocallyFinite := R₂.locallyFinite
  exact (hf ⟨toSmallMarkedRootedGraphIso G₁ h₁ o₁ x₁, rfl,
      toSmallMarkedRootedGraphIso_mark G₁ h₁ o₁ x₁⟩
    ⟨toSmallMarkedRootedGraphIso G₂ h₂ o₂ x₂, rfl,
      toSmallMarkedRootedGraphIso_mark G₂ h₂ o₂ x₂⟩).symm

/-- Isomorphism classes of unmarked connected locally finite rooted simple graphs, defined as the
`Unit`-marked specialization of `MarkedRootedGraphClass`. -/
abbrev CountableRootedGraphClass : Type := MarkedRootedGraphClass Unit

/-- Constructs the rooted isomorphism class of an unmarked connected locally finite graph `G`
rooted at `o`. -/
noncomputable def CountableRootedGraphClass.mk {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    CountableRootedGraphClass :=
  MarkedRootedGraphClass.mk G hconn o (fun _ ↦ ())

/-- Definitional unfolding of `CountableRootedGraphClass.mk`. -/
theorem CountableRootedGraphClass.mk_def {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    CountableRootedGraphClass.mk G hconn o =
      MarkedRootedGraphClass.mk G hconn o (fun _ ↦ ()) := by rfl

@[simp]
theorem CountableRootedGraphClass.mk_eq_iff {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} :
    CountableRootedGraphClass.mk G₁ h₁ o₁ = CountableRootedGraphClass.mk G₂ h₂ o₂ ↔
      ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ := by simp [CountableRootedGraphClass.mk_def]

/-- Induction principle for `CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.ind {motive : CountableRootedGraphClass → Prop}
    (hmk : ∀ (V : Type) [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
      (hconn : G.Connected) (o : V),
      motive (CountableRootedGraphClass.mk G hconn o))
    (q : CountableRootedGraphClass) : motive q := by
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    rw [show x = fun _ ↦ () from funext fun _ ↦ Subsingleton.elim _ _,
      ← CountableRootedGraphClass.mk_def]
    exact hmk V G hconn o

/-! ### 3. Root Invariants, Balls, Functorial Maps, and Connected Components -/

section InvariantsAndFunctoriality

/-- Extracts the mark at the root vertex of a marked rooted graph class. -/
def LocalLimit.MarkedRootedGraphClass.rootMark {X : Type u} (q : MarkedRootedGraphClass X) : X :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R : SmallMarkedRootedGraph X ↦ R.mark R.root)
    (fun _ _ ⟨_, hr, hm⟩ ↦ (hm _).symm.trans (congrArg _ hr)) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.rootMark_mk {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).rootMark = x o :=
  toSmallMarkedRootedGraphIso_mark G hconn o x o

private lemma degree_eq_of_iso {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (φ : G₁ ≃g G₂) (o₁ : V₁) : G₁.degree o₁ = G₂.degree (φ o₁) := by
  rw [← G₁.card_neighborSet_eq_degree, ← G₂.card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun u ↦ ⟨φ u.1, φ.map_rel_iff'.mpr u.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, φ.map_rel_iff'.mp (by
        have hw : G₂.Adj (φ o₁) w.1 := w.2; rwa [← RelIso.apply_symm_apply φ w.1] at hw)⟩
      left_inv := fun u ↦ Subtype.ext (RelIso.symm_apply_apply φ u.1)
      right_inv := fun w ↦ Subtype.ext (RelIso.apply_symm_apply φ w.1) }

/-- Extracts the degree of the root vertex of a marked rooted graph class. -/
def LocalLimit.MarkedRootedGraphClass.rootDegree {X : Type u} (q : MarkedRootedGraphClass X) : ℕ :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R : SmallMarkedRootedGraph X ↦ @SimpleGraph.degree _ R.graph R.root (R.locallyFinite _))
    (fun R₁ R₂ ⟨φ, hr, _⟩ ↦ by
      let _ : R₁.graph.LocallyFinite := R₁.locallyFinite
      let _ : R₂.graph.LocallyFinite := R₂.locallyFinite
      change R₁.graph.degree R₁.root = R₂.graph.degree R₂.root
      rw [← hr]; exact degree_eq_of_iso φ R₁.root) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.rootDegree_mk {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).rootDegree = G.degree o := by
  let R := toSmallMarkedRootedGraph G hconn o x; let _ : R.graph.LocallyFinite := R.locallyFinite
  exact (degree_eq_of_iso (toSmallMarkedRootedGraphIso G hconn o x) o).symm

@[simp]
theorem CountableRootedGraphClass.rootDegree_mk {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    (CountableRootedGraphClass.mk G hconn o).rootDegree = G.degree o := by
  simp [CountableRootedGraphClass.mk_def]

/-- Predicate asserting that the underlying graph of a marked rooted graph class has finitely many
vertices. -/
def LocalLimit.MarkedRootedGraphClass.IsFiniteGraph {X : Type u} (q : MarkedRootedGraphClass X)
    : Prop :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R : SmallMarkedRootedGraph X ↦ Finite R.carrier)
    (fun R₁ R₂ ⟨φ, _, _⟩ ↦ propext ⟨fun _ ↦ Finite.of_equiv R₁.carrier φ.toEquiv,
      fun _ ↦ Finite.of_equiv R₂.carrier φ.symm.toEquiv⟩) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.isFiniteGraph_mk_iff {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).IsFiniteGraph ↔ Finite V :=
  (smallNatEquiv hconn).symm.finite_iff

@[simp]
theorem CountableRootedGraphClass.isFiniteGraph_mk_iff {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    (CountableRootedGraphClass.mk G hconn o).IsFiniteGraph ↔ Finite V := by
  simp [CountableRootedGraphClass.mk_def]

/-- Predicate asserting that every vertex of a marked rooted graph class has degree at most `D`. -/
def LocalLimit.MarkedRootedGraphClass.HasBoundedDegree {X : Type u} (D : ℕ)
    (q : MarkedRootedGraphClass X) : Prop :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R : SmallMarkedRootedGraph X ↦
      ∀ v : R.carrier, @SimpleGraph.degree _ R.graph v (R.locallyFinite v) ≤ D)
    (fun R₁ R₂ ⟨φ, _, _⟩ ↦ propext <| by
      let _ : R₁.graph.LocallyFinite := R₁.locallyFinite
      let _ : R₂.graph.LocallyFinite := R₂.locallyFinite
      change (∀ v : R₁.carrier, R₁.graph.degree v ≤ D) ↔ ∀ w : R₂.carrier, R₂.graph.degree w ≤ D
      exact ⟨fun h w ↦ by rw [← RelIso.apply_symm_apply φ w, ← degree_eq_of_iso φ]; exact h _,
        fun h v ↦ by rw [degree_eq_of_iso φ]; exact h _⟩) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.hasBoundedDegree_mk_iff {X : Type u} {V : Type v} (D : ℕ)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).HasBoundedDegree D ↔ ∀ v : V, G.degree v ≤ D := by
  let R := toSmallMarkedRootedGraph G hconn o x; let _ : R.graph.LocallyFinite := R.locallyFinite
  let φ := toSmallMarkedRootedGraphIso G hconn o x
  change (∀ w : R.carrier, R.graph.degree w ≤ D) ↔ ∀ v : V, G.degree v ≤ D
  exact ⟨fun h v ↦ by rw [degree_eq_of_iso φ]; exact h (φ v),
    fun h w ↦ by rw [← RelIso.apply_symm_apply φ w, ← degree_eq_of_iso φ]; exact h _⟩

@[simp]
theorem CountableRootedGraphClass.hasBoundedDegree_mk_iff {V : Type v} (D : ℕ)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    (CountableRootedGraphClass.mk G hconn o).HasBoundedDegree D ↔ ∀ v : V, G.degree v ≤ D := by
  simp [CountableRootedGraphClass.mk_def]

/-- Truncates a marked rooted graph class to the induced closed combinatorial ball of radius `k`
around its root. -/
noncomputable def LocalLimit.MarkedRootedGraphClass.ball {X : Type u} (k : ℕ)
    (q : MarkedRootedGraphClass X) : MarkedRootedGraphClass X :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R : SmallMarkedRootedGraph X ↦
      let _ : R.graph.LocallyFinite := R.locallyFinite
      MarkedRootedGraphClass.mk (R.graph.induce (R.graph.metricBall R.root k))
        (R.graph.connected_induce_metricBall R.root k)
        ⟨R.root, R.graph.self_mem_metricBall R.root k⟩ (fun v ↦ R.mark v.1))
    (fun R₁ R₂ ⟨φ, hr, hm⟩ ↦ by
      let _ : R₁.graph.LocallyFinite := R₁.locallyFinite
      let _ : R₂.graph.LocallyFinite := R₂.locallyFinite
      exact MarkedRootedGraphClass.mk_eq_iff.mpr
        ⟨isoInduceMetricBall φ hr k, isoInduceMetricBall_root φ hr k, fun v ↦ hm v.1⟩) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.ball_mk {X : Type u} {V : Type v} (k : ℕ)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).ball k =
      MarkedRootedGraphClass.mk (G.induce (G.metricBall o k))
        (G.connected_induce_metricBall o k) ⟨o, G.self_mem_metricBall o k⟩ (fun v ↦ x v.1) := by
  let R := toSmallMarkedRootedGraph G hconn o x; let _ : R.graph.LocallyFinite := R.locallyFinite
  let φ := (toSmallMarkedRootedGraphIso G hconn o x).symm
  have hr : φ R.root = o := RelIso.symm_apply_apply _ o
  refine MarkedRootedGraphClass.mk_eq_iff.mpr
    ⟨isoInduceMetricBall φ hr k, isoInduceMetricBall_root φ hr k, fun v ↦ ?_⟩
  have hm := toSmallMarkedRootedGraphIso_mark G hconn o x (φ v.1)
  change R.mark (toSmallMarkedRootedGraphIso G hconn o x (φ v.1)) = x (φ v.1) at hm
  rw [RelIso.apply_symm_apply] at hm; exact hm.symm

@[simp]
theorem CountableRootedGraphClass.ball_mk {V : Type v} (k : ℕ)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) :
    (CountableRootedGraphClass.mk G hconn o).ball k =
      CountableRootedGraphClass.mk (G.induce (G.metricBall o k))
        (G.connected_induce_metricBall o k) ⟨o, G.self_mem_metricBall o k⟩ := by
  simp [CountableRootedGraphClass.mk_def]

/-- Every finite-radius ball truncation of a locally finite rooted graph class is a finite graph. -/
@[simp]
theorem LocalLimit.MarkedRootedGraphClass.isFiniteGraph_ball {X : Type u} (k : ℕ)
    (q : MarkedRootedGraphClass X) : (q.ball k).IsFiniteGraph := by
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    simp only [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.isFiniteGraph_mk_iff]
    exact (G.finite_metricBall o k).to_subtype

/-- Iterated ball truncation: taking the `k`-ball inside the `n`-ball for `k ≤ n` yields the
`k`-ball. -/
theorem LocalLimit.MarkedRootedGraphClass.ball_ball_of_le {X : Type u} {k n : ℕ} (hkn : k ≤ n)
    (q : MarkedRootedGraphClass X) : (q.ball n).ball k = q.ball k := by
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    simp only [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.mk_eq_iff]
    exact ⟨{ toFun := fun u ↦ ⟨u.1.1, (mem_metricBall_induce_metricBall_iff hkn u.1).mp u.2⟩
             invFun := fun w ↦ ⟨⟨w.1, G.metricBall_mono hkn w.2⟩,
               (mem_metricBall_induce_metricBall_iff hkn
                 ⟨w.1, G.metricBall_mono hkn w.2⟩).mpr w.2⟩
             left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
             right_inv := fun _ ↦ Subtype.ext rfl, map_rel_iff' := Iff.rfl }, rfl, fun _ ↦ rfl⟩

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.ball_add_ball {X : Type u} (k m : ℕ)
    (q : MarkedRootedGraphClass X) : (q.ball (k + m)).ball k = q.ball k :=
  q.ball_ball_of_le (Nat.le_add_right k m)

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.ball_idem {X : Type u} (k : ℕ)
    (q : MarkedRootedGraphClass X) : (q.ball k).ball k = q.ball k := q.ball_ball_of_le le_rfl

/-- The empty simple graph on `Unit` is connected. -/
theorem connected_bot_unit : (⊥ : SimpleGraph Unit).Connected :=
  { preconnected := fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a, nonempty := ⟨()⟩ }

/-- The `0`-ball of any marked rooted graph class is the single-vertex graph marked by
`q.rootMark`. -/
theorem LocalLimit.MarkedRootedGraphClass.ball_zero_eq_mk {X : Type u}
    (q : MarkedRootedGraphClass X) :
    q.ball 0 = MarkedRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ()
      (fun _ ↦ q.rootMark) := by
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    rw [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.rootMark_mk,
      MarkedRootedGraphClass.mk_eq_iff]
    have hsub : ∀ u : G.metricBall o 0, u.1 = o := fun u ↦
      (edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (mem_metricBall_iff.mp u.2))).symm
    exact ⟨{ toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨o, G.self_mem_metricBall o 0⟩,
             left_inv := fun u ↦ Subtype.ext (hsub u).symm, right_inv := fun _ ↦ rfl,
             map_rel_iff' := @fun u w ↦ by
               simp only [bot_adj, false_iff]; intro hadj
               have h1 : G.Adj u.1 w.1 := hadj
               exact G.loopless.irrefl o (by rwa [hsub u, hsub w] at h1) },
           rfl, fun u ↦ congrArg x (hsub u).symm⟩

/-- Every two unmarked rooted graph classes have identical `0`-balls. -/
theorem CountableRootedGraphClass.ball_zero_eq (q₁ q₂ : CountableRootedGraphClass) :
    q₁.ball 0 = q₂.ball 0 := by
  rw [MarkedRootedGraphClass.ball_zero_eq_mk q₁, MarkedRootedGraphClass.ball_zero_eq_mk q₂]

/-- Functorial pushforward of vertex marks along a map `f : X → Y`. -/
def LocalLimit.MarkedRootedGraphClass.mapMarks {X : Type u} {Y : Type w} (f : X → Y)
    (q : MarkedRootedGraphClass X) : MarkedRootedGraphClass Y :=
  Quotient.lift (s := SmallMarkedRootedGraph.isoSetoid X)
    (fun R : SmallMarkedRootedGraph X ↦
      SmallMarkedRootedGraph.toClass { R with mark := f ∘ R.mark })
    (fun _ _ ⟨φ, hr, hm⟩ ↦ Quotient.sound ⟨φ, hr, fun v ↦ congrArg f (hm v)⟩) q

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.mapMarks_mk {X : Type u} {Y : Type w} {V : Type v}
    (f : X → Y)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).mapMarks f =
      MarkedRootedGraphClass.mk G hconn o (f ∘ x) := by rfl

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.mapMarks_id {X : Type u} (q : MarkedRootedGraphClass X) :
    q.mapMarks id = q := by induction q using MarkedRootedGraphClass.ind with | _ => simp

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.mapMarks_comp {X : Type u} {Y : Type w} {Z : Type z}
    (g : Y → Z) (f : X → Y) (q : MarkedRootedGraphClass X) :
    (q.mapMarks f).mapMarks g = q.mapMarks (g ∘ f) := by
  induction q using MarkedRootedGraphClass.ind with | _ => simp [Function.comp_assoc]

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.rootMark_mapMarks {X : Type u} {Y : Type w}
    (f : X → Y) (q : MarkedRootedGraphClass X) : (q.mapMarks f).rootMark = f q.rootMark := by
  induction q using MarkedRootedGraphClass.ind with | _ => simp

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.rootDegree_mapMarks {X : Type u} {Y : Type w}
    (f : X → Y) (q : MarkedRootedGraphClass X) : (q.mapMarks f).rootDegree = q.rootDegree := by
  induction q using MarkedRootedGraphClass.ind with | _ => simp

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.ball_mapMarks {X : Type u} {Y : Type w}
    (f : X → Y) (k : ℕ) (q : MarkedRootedGraphClass X) :
    (q.mapMarks f).ball k = (q.ball k).mapMarks f := by
  induction q using MarkedRootedGraphClass.ind with | _ => simp [Function.comp_def]

/-- Forgets the vertex marks of a `MarkedRootedGraphClass X`, yielding the underlying unmarked
`CountableRootedGraphClass`. -/
def LocalLimit.MarkedRootedGraphClass.forgetMarks {X : Type u} (q : MarkedRootedGraphClass X) :
    CountableRootedGraphClass := q.mapMarks (fun _ ↦ ())

/-- Definitional unfolding of `MarkedRootedGraphClass.forgetMarks`. -/
theorem LocalLimit.MarkedRootedGraphClass.forgetMarks_def {X : Type u}
    (q : MarkedRootedGraphClass X) :
    q.forgetMarks = q.mapMarks (fun _ ↦ ()) := by rfl

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.forgetMarks_mk {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    (MarkedRootedGraphClass.mk G hconn o x).forgetMarks = CountableRootedGraphClass.mk G hconn o :=
  by simp [MarkedRootedGraphClass.forgetMarks_def, CountableRootedGraphClass.mk_def,
    Function.comp_def]

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.ball_forgetMarks {X : Type u} (k : ℕ)
    (q : MarkedRootedGraphClass X) : q.forgetMarks.ball k = (q.ball k).forgetMarks := by
  simp [MarkedRootedGraphClass.forgetMarks_def]

/-- Extracts the rooted marked connected component of a vertex `v` in an arbitrary locally finite
simple graph `G` with marks `x : V → X`. -/
noncomputable def markedComponent {V : Type v} {X : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) (v : V) : MarkedRootedGraphClass X :=
  MarkedRootedGraphClass.mk (G.induce {u : V | G.Reachable v u})
    (G.connected_induce_setOf_reachable v) ⟨v, Reachable.refl v⟩ (fun u ↦ x u.1)

/-- Definitional unfolding of `SimpleGraph.markedComponent`. -/
theorem markedComponent_def {V : Type v} {X : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) (v : V) :
    G.markedComponent x v =
      MarkedRootedGraphClass.mk (G.induce {u : V | G.Reachable v u})
        (G.connected_induce_setOf_reachable v) ⟨v, Reachable.refl v⟩ (fun u ↦ x u.1) := by rfl

/-- When `G` is connected, `G.markedComponent x v` agrees with `MarkedRootedGraphClass.mk G _ v x`.
-/
theorem markedComponent_eq_mk_of_connected {V : Type v} {X : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (x : V → X) (v : V) :
    G.markedComponent x v = MarkedRootedGraphClass.mk G hconn v x := by
  rw [markedComponent_def, MarkedRootedGraphClass.mk_eq_iff]
  exact ⟨{ toFun := Subtype.val, invFun := fun u ↦ ⟨u, hconn v u⟩,
           left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl,
           map_rel_iff' := Iff.rfl }, rfl, fun _ ↦ rfl⟩

@[simp]
theorem rootMark_markedComponent {V : Type v} {X : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) (v : V) :
    (G.markedComponent x v).rootMark = x v := by simp [markedComponent_def]

@[simp]
theorem ball_markedComponent {V : Type v} {X : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) (v : V) (k : ℕ) :
    (G.markedComponent x v).ball k =
      MarkedRootedGraphClass.mk (G.induce (G.metricBall v k))
        (G.connected_induce_metricBall v k) ⟨v, G.self_mem_metricBall v k⟩ (fun u ↦ x u.1) := by
  rw [markedComponent_def, MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.mk_eq_iff]
  have hmem : ∀ u : {u : V | G.Reachable v u},
      u ∈ (G.induce {u : V | G.Reachable v u}).metricBall ⟨v, Reachable.refl v⟩ k ↔
        u.1 ∈ G.metricBall v k := fun u ↦ by
    refine ⟨fun hu ↦ mem_metricBall_iff.mpr
      (((Embedding.induce (G := G) {w | G.Reachable v w}).toHom.edist_le _ u).trans
        (mem_metricBall_iff.mp hu)), fun hu ↦ ?_⟩
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hu
    have hsupp : ∀ z ∈ p.support, z ∈ {w : V | G.Reachable v w} := fun z hz ↦ by
      classical exact ⟨p.takeUntil z hz⟩
    refine mem_metricBall_iff_exists_walk.mpr ⟨p.induce {w : V | G.Reachable v w} hsupp, ?_⟩
    rwa [walkLengthInduce]
  have hrb : ∀ w ∈ G.metricBall v k, G.Reachable v w := fun _ hw ↦
    let ⟨p, _⟩ := mem_metricBall_iff_exists_walk.mp hw; ⟨p⟩
  exact ⟨{ toFun := fun u ↦ ⟨u.1.1, (hmem u.1).mp u.2⟩
           invFun := fun w ↦ ⟨⟨w.1, hrb w.1 w.2⟩, (hmem ⟨w.1, hrb w.1 w.2⟩).mpr w.2⟩
           left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl,
           map_rel_iff' := Iff.rfl }, rfl, fun _ ↦ rfl⟩

/-- Extracts the unmarked rooted connected component of a vertex `v` in an arbitrary locally
finite simple graph `G`. -/
noncomputable def rootedComponent {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (v : V) : CountableRootedGraphClass :=
  G.markedComponent (fun _ ↦ ()) v

/-- Definitional unfolding of `SimpleGraph.rootedComponent`. -/
theorem rootedComponent_def {V : Type v} (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    G.rootedComponent v = G.markedComponent (fun _ ↦ ()) v := by rfl

/-- When `G` is connected, `G.rootedComponent v` agrees with `CountableRootedGraphClass.mk G _ v`.
-/
theorem rootedComponent_eq_mk_of_connected {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (v : V) :
    G.rootedComponent v = CountableRootedGraphClass.mk G hconn v := by
  rw [rootedComponent_def, CountableRootedGraphClass.mk_def]
  exact G.markedComponent_eq_mk_of_connected hconn _ v

@[simp]
theorem ball_rootedComponent {V : Type v} (G : SimpleGraph V) [G.LocallyFinite] (v : V) (k : ℕ) :
    (G.rootedComponent v).ball k =
      CountableRootedGraphClass.mk (G.induce (G.metricBall v k))
        (G.connected_induce_metricBall v k) ⟨v, G.self_mem_metricBall v k⟩ := by
  rw [rootedComponent_def, CountableRootedGraphClass.mk_def]; exact G.ball_markedComponent _ v k

end InvariantsAndFunctoriality

/-! ### 4. Kőnig Ball-Tower Uniqueness and Separating Witnesses -/

section BallUniquenessAndWitnesses

private abbrev RootedBallIsoSmall {X : Type u} (R₁ R₂ : SmallMarkedRootedGraph X) (k : ℕ) :=
  { φ : R₁.graph.induce (R₁.graph.metricBall R₁.root k) ≃g
      R₂.graph.induce (R₂.graph.metricBall R₂.root k) //
    φ ⟨R₁.root, R₁.graph.self_mem_metricBall R₁.root k⟩ =
      ⟨R₂.root, R₂.graph.self_mem_metricBall R₂.root k⟩ }

private lemma finite_rootedBallIsoSmall {X : Type u} (R₁ R₂ : SmallMarkedRootedGraph X) (k : ℕ) :
    Finite (RootedBallIsoSmall R₁ R₂ k) := by
  let _ : R₁.graph.LocallyFinite := R₁.locallyFinite
  let _ : R₂.graph.LocallyFinite := R₂.locallyFinite
  have := (R₁.graph.finite_metricBall R₁.root k).to_subtype
  have := (R₂.graph.finite_metricBall R₂.root k).to_subtype
  exact Finite.of_injective (fun φ : RootedBallIsoSmall R₁ R₂ k ↦ (φ.1 : _ → _))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ congrFun h v)

private def restrictRootedBallIsoSmall {X : Type u} {R₁ R₂ : SmallMarkedRootedGraph X} {k n : ℕ}
    (hkn : k ≤ n) (φ : RootedBallIsoSmall R₁ R₂ n) : RootedBallIsoSmall R₁ R₂ k :=
  let lift₁ (u : R₁.graph.metricBall R₁.root k) : R₁.graph.metricBall R₁.root n :=
    ⟨u.1, R₁.graph.metricBall_mono hkn u.2⟩
  let lift₂ (w : R₂.graph.metricBall R₂.root k) : R₂.graph.metricBall R₂.root n :=
    ⟨w.1, R₂.graph.metricBall_mono hkn w.2⟩
  let map₁ (u : R₁.graph.metricBall R₁.root k) : R₂.graph.metricBall R₂.root k :=
    ⟨(φ.1 (lift₁ u)).1, by
      have h := φ.1.edist_eq ⟨R₁.root, R₁.graph.self_mem_metricBall R₁.root n⟩ (lift₁ u)
      rw [φ.2, edist_induce_metricBall_eq, edist_induce_metricBall_eq] at h
      exact mem_metricBall_iff.mpr (h ▸ mem_metricBall_iff.mp u.2)⟩
  let map₂ (w : R₂.graph.metricBall R₂.root k) : R₁.graph.metricBall R₁.root k :=
    ⟨(φ.1.symm (lift₂ w)).1, by
      have h := φ.1.symm.edist_eq ⟨R₂.root, R₂.graph.self_mem_metricBall R₂.root n⟩ (lift₂ w)
      rw [(RelIso.symm_apply_eq φ.1).mpr φ.2.symm, edist_induce_metricBall_eq,
        edist_induce_metricBall_eq] at h
      exact mem_metricBall_iff.mpr (h ▸ mem_metricBall_iff.mp w.2)⟩
  ⟨{ toFun := map₁, invFun := map₂,
     left_inv := fun u ↦ by
       apply Subtype.ext; change (φ.1.symm (lift₂ (map₁ u))).1 = u.1
       have hEq : lift₂ (map₁ u) = φ.1 (lift₁ u) := Subtype.ext rfl
       rw [hEq, RelIso.symm_apply_apply],
     right_inv := fun w ↦ by
       apply Subtype.ext; change (φ.1 (lift₁ (map₂ w))).1 = w.1
       have hEq : lift₁ (map₂ w) = φ.1.symm (lift₂ w) := Subtype.ext rfl
       rw [hEq, RelIso.apply_symm_apply],
     map_rel_iff' := @fun u v ↦ φ.1.map_rel_iff' (a := lift₁ u) (b := lift₁ v) },
   by apply Subtype.ext; change (φ.1 ⟨R₁.root, _⟩).1 = R₂.root; exact congrArg Subtype.val φ.2⟩

private lemma small_isIso_of_forall_exact_ballIso {X : Type u}
    {R₁ R₂ : SmallMarkedRootedGraph X}
    (hex : ∀ k : ℕ, ∃ φ : RootedBallIsoSmall R₁ R₂ (k + 1),
      ∀ v : R₁.graph.metricBall R₁.root (k + 1), R₂.mark (φ.1 v).1 = R₁.mark v.1) :
    R₁.IsIso R₂ := by
  let J : ℕ → Type := fun k ↦
    { φ : RootedBallIsoSmall R₁ R₂ (k + 1) //
      ∀ v : R₁.graph.metricBall R₁.root (k + 1), R₂.mark (φ.1 v).1 = R₁.mark v.1 }
  let _ : ∀ k, TopologicalSpace (J k) := fun _ ↦ ⊥
  let _ : ∀ k, DiscreteTopology (J k) := fun _ ↦ ⟨rfl⟩
  have : ∀ k, Finite (J k) := fun k ↦ by
    have := finite_rootedBallIsoSmall R₁ R₂ (k + 1); exact Subtype.finite
  have : ∀ k, CompactSpace (J k) := fun _ ↦ Finite.compactSpace
  let C : ℕ → Set (∀ k, J k) := fun N ↦
    { f | ∀ k < N, restrictRootedBallIsoSmall (Nat.le_succ (k + 1)) (f (k + 1)).1 = (f k).1 }
  have hC_closed : ∀ N, IsClosed (C N) := fun N ↦ by
    have hEq : C N = ⋂ k : Fin N, { f : ∀ n, J n |
        restrictRootedBallIsoSmall (Nat.le_succ (k.1 + 1)) (f (k.1 + 1)).1 = (f k.1).1 } := by
      ext f; simp [C, Fin.forall_iff]
    rw [hEq]
    refine isClosed_iInter fun k ↦ ?_
    let _ : TopologicalSpace (RootedBallIsoSmall R₁ R₂ (k.1 + 1)) := ⊥
    let _ : DiscreteTopology (RootedBallIsoSmall R₁ R₂ (k.1 + 1)) := ⟨rfl⟩
    exact isClosed_eq
      ((continuous_of_discreteTopology (f := fun x : J (k.1 + 1) ↦
        restrictRootedBallIsoSmall (Nat.le_succ (k.1 + 1)) x.1)).comp (continuous_apply (k.1 + 1)))
      ((continuous_of_discreteTopology (f := fun x : J k.1 ↦ x.1)).comp (continuous_apply k.1))
  have hC_nonempty : ∀ N, (C N).Nonempty := fun N ↦ by
    obtain ⟨φN, hφN⟩ := hex N
    refine ⟨fun k ↦ if hk : k ≤ N then
      ⟨restrictRootedBallIsoSmall (Nat.add_le_add_right hk 1) φN, fun v ↦ hφN ⟨v.1, _⟩⟩
      else ⟨(hex k).choose, (hex k).choose_spec⟩, fun k hk ↦ ?_⟩
    dsimp only; split_ifs <;> try omega
    exact Subtype.ext (RelIso.ext fun _ ↦ Subtype.ext rfl)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun N f hf k hk ↦ hf k (lt_of_lt_of_le hk (Nat.le_succ N))) hC_nonempty
    (hC_closed 0).isCompact hC_closed
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n),
      restrictRootedBallIsoSmall (Nat.add_le_add_right hmn 1) (f n).1 = (f m).1 := by
    intro m n hmn; induction hmn with
    | refl => exact Subtype.ext (RelIso.ext fun _ ↦ Subtype.ext rfl)
    | @step n hmn ih =>
      rw [← ih, ← (Set.mem_iInter.mp hf (n + 1)) n (Nat.lt_succ_self n)]
      exact Subtype.ext (RelIso.ext fun _ ↦ Subtype.ext rfl)
  have hreach₁ : ∀ v : R₁.carrier, ∃ k : ℕ, v ∈ R₁.graph.metricBall R₁.root (k + 1) := fun v ↦
    let ⟨p⟩ := R₁.connected R₁.root v
    ⟨p.length, mem_metricBall_iff_exists_walk.mpr ⟨p, Nat.le_succ _⟩⟩
  have hreach₂ : ∀ w : R₂.carrier, ∃ k : ℕ, w ∈ R₂.graph.metricBall R₂.root (k + 1) := fun w ↦
    let ⟨p⟩ := R₂.connected R₂.root w
    ⟨p.length, mem_metricBall_iff_exists_walk.mpr ⟨p, Nat.le_succ _⟩⟩
  let toF : R₁.carrier → R₂.carrier := fun v ↦
    ((f (hreach₁ v).choose).1.1 ⟨v, (hreach₁ v).choose_spec⟩).1
  let invF : R₂.carrier → R₁.carrier := fun w ↦
    ((f (hreach₂ w).choose).1.1.symm ⟨w, (hreach₂ w).choose_spec⟩).1
  have hto_eq : ∀ {k : ℕ} (v : R₁.carrier) (hv : v ∈ R₁.graph.metricBall R₁.root (k + 1)),
      toF v = ((f k).1.1 ⟨v, hv⟩).1 := fun {k} v hv ↦
    (congrArg (fun ψ : RootedBallIsoSmall R₁ R₂ _ ↦ (ψ.1 ⟨v, (hreach₁ v).choose_spec⟩).1)
      (hcoh (le_max_left _ k))).symm.trans
      (congrArg (fun ψ : RootedBallIsoSmall R₁ R₂ _ ↦ (ψ.1 ⟨v, hv⟩).1) (hcoh (le_max_right _ k)))
  have hinv_eq : ∀ {k : ℕ} (w : R₂.carrier) (hw : w ∈ R₂.graph.metricBall R₂.root (k + 1)),
      invF w = ((f k).1.1.symm ⟨w, hw⟩).1 := fun {k} w hw ↦
    (congrArg (fun ψ : RootedBallIsoSmall R₁ R₂ _ ↦ (ψ.1.symm ⟨w, (hreach₂ w).choose_spec⟩).1)
      (hcoh (le_max_left _ k))).symm.trans
      (congrArg (fun ψ : RootedBallIsoSmall R₁ R₂ _ ↦ (ψ.1.symm ⟨w, hw⟩).1)
        (hcoh (le_max_right _ k)))
  refine ⟨{ toFun := toF, invFun := invF,
            left_inv := fun v ↦ by
              let k := (hreach₁ v).choose; have hv := (hreach₁ v).choose_spec
              have hfw := hto_eq v hv
              rw [hinv_eq (toF v) (hfw ▸ ((f k).1.1 ⟨v, hv⟩).2)]
              have heq : (⟨toF v, hfw ▸ ((f k).1.1 ⟨v, hv⟩).2⟩ :
                  R₂.graph.metricBall R₂.root (k + 1)) = (f k).1.1 ⟨v, hv⟩ := Subtype.ext hfw
              rw [heq, RelIso.symm_apply_apply],
            right_inv := fun w ↦ by
              let k := (hreach₂ w).choose; have hw := (hreach₂ w).choose_spec
              have hfv := hinv_eq w hw
              rw [hto_eq (invF w) (hfv ▸ ((f k).1.1.symm ⟨w, hw⟩).2)]
              have heq : (⟨invF w, hfv ▸ ((f k).1.1.symm ⟨w, hw⟩).2⟩ :
                  R₁.graph.metricBall R₁.root (k + 1)) = (f k).1.1.symm ⟨w, hw⟩ := Subtype.ext hfv
              rw [heq, RelIso.apply_symm_apply],
            map_rel_iff' := @fun u v ↦ by
              let k := max (hreach₁ u).choose (hreach₁ v).choose
              have hu : u ∈ R₁.graph.metricBall R₁.root (k + 1) :=
                R₁.graph.metricBall_mono
                  (Nat.add_le_add_right (le_max_left (hreach₁ u).choose (hreach₁ v).choose) 1)
                  (hreach₁ u).choose_spec
              have hv : v ∈ R₁.graph.metricBall R₁.root (k + 1) :=
                R₁.graph.metricBall_mono
                  (Nat.add_le_add_right (le_max_right (hreach₁ u).choose (hreach₁ v).choose) 1)
                  (hreach₁ v).choose_spec
              change R₂.graph.Adj (toF u) (toF v) ↔ R₁.graph.Adj u v
              rw [hto_eq u hu, hto_eq v hv]
              exact (f k).1.1.map_rel_iff' (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) },
          ?_, fun v ↦ ?_⟩
  · change toF R₁.root = R₂.root
    rw [hto_eq (k := 0) R₁.root (R₁.graph.self_mem_metricBall R₁.root 1)]
    exact congrArg Subtype.val (f 0).1.2
  · change R₂.mark (toF v) = R₁.mark v
    rw [hto_eq v (hreach₁ v).choose_spec]; exact (f (hreach₁ v).choose).2 ⟨v, _⟩

/-- Two marked rooted locally finite graph classes coincide if and only if all of their positive-
radius closed balls `ball (k + 1)` coincide. -/
theorem LocalLimit.MarkedRootedGraphClass.eq_iff_forall_ball_eq {X : Type u}
    (q₁ q₂ : MarkedRootedGraphClass X) :
    q₁ = q₂ ↔ ∀ k : ℕ, q₁.ball (k + 1) = q₂.ball (k + 1) := by
  refine ⟨fun h _ ↦ h ▸ rfl, Quotient.inductionOn₂ q₁ q₂ fun R₁ R₂ h ↦ ?_⟩
  refine Quotient.sound (small_isIso_of_forall_exact_ballIso fun k ↦ ?_)
  let _ : R₁.graph.LocallyFinite := R₁.locallyFinite
  let _ : R₂.graph.LocallyFinite := R₂.locallyFinite
  have hk := h k
  change MarkedRootedGraphClass.mk (R₁.graph.induce (R₁.graph.metricBall R₁.root (k + 1))) _ _ _ =
    MarkedRootedGraphClass.mk (R₂.graph.induce (R₂.graph.metricBall R₂.root (k + 1))) _ _ _ at hk
  obtain ⟨φ, hr, hm⟩ := MarkedRootedGraphClass.mk_eq_iff.mp hk
  exact ⟨⟨φ, hr⟩, hm⟩

/-- Two unmarked rooted locally finite graph classes coincide if and only if all of their closed
balls `ball k` coincide. -/
theorem CountableRootedGraphClass.eq_iff_forall_ball_eq (q₁ q₂ : CountableRootedGraphClass) :
    q₁ = q₂ ↔ ∀ k : ℕ, q₁.ball k = q₂.ball k :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦
    (MarkedRootedGraphClass.eq_iff_forall_ball_eq q₁ q₂).mpr fun k ↦ h (k + 1)⟩

/-- `MarkedRootedGraphClass X` is nontrivial whenever `X` is nonempty (witnessed by the
single-vertex graph and the integer line graph `SimpleGraph.intLineGraph`). -/
instance LocalLimit.instNontrivialMarkedRootedGraphClass {X : Type u} [Nonempty X] :
    Nontrivial (MarkedRootedGraphClass X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨MarkedRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit () (fun _ ↦ x₀),
    MarkedRootedGraphClass.mk intLineGraph connected_intLineGraph 0 (fun _ ↦ x₀), ?_⟩
  intro heq
  have hdeg := congrArg MarkedRootedGraphClass.rootDegree heq
  simp only [MarkedRootedGraphClass.rootDegree_mk, degree_intLineGraph] at hdeg
  have h0 : (⊥ : SimpleGraph Unit).degree () = 0 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]; simp
  omega

/-- The rooted integer line graph `SimpleGraph.intLineGraph` is an infinite rooted graph class. -/
theorem not_isFiniteGraph_intLineGraph :
    ¬ (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).IsFiniteGraph := by
  rw [CountableRootedGraphClass.isFiniteGraph_mk_iff]
  exact fun h ↦ Infinite.not_finite h

/-- The rooted integer line graph `SimpleGraph.intLineGraph` has vertex degree bounded by `2`. -/
theorem hasBoundedDegree_two_intLineGraph :
    (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).HasBoundedDegree 2 := by
  rw [CountableRootedGraphClass.hasBoundedDegree_mk_iff]
  intro v; rw [degree_intLineGraph]

end BallUniquenessAndWitnesses

end SimpleGraph

end
