module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.BiRootedBall
public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.MarkedRootedMetric

/-!
# Vertex-Edge-Marked Rooted Locally Finite Graphs and Local Metrization

Constructs the isomorphism-class space `SimpleGraph.VertexEdgeMarkedRootedGraphClass X Y` of
connected, locally finite simple graphs equipped with a distinguished root vertex, vertex marks in
`X : Type u`, and undirected edge marks in `Y : Type w` (living in `Type (max u w)` with no
universe bump from graph vertex types), equips it with a bounded Benjamini–Schramm–Lacker local
pseudometric (and metric when `X` and `Y` are metric spaces) and canonical Borel $\sigma$-algebra,
proves that metric convergence is equivalent to local convergence `TendstoLocally`, establishes
continuity and Borel measurability of mark pushforwards and edge-mark forgetting, and constructs
the canonical isometry equivalence `VertexEdgeMarkedRootedGraphClass X Unit ≃ᵢ`
`MarkedRootedGraphClass X` under standard Lean axioms.

## Main declarations

* `SimpleGraph.VertexEdgeMarkedRootedGraphClass`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mk`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ofSym2`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ofSym2_def`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mk_eq_iff`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.exists_nat_rep`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ind`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.lift`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.lift_mk`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.lift₂`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.lift₂_mk`.
* `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ball`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ball_mk`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mapMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mapMarks_mk`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mapMarks_id`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mapMarks_comp`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ofMarkedRooted`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_ofMarkedRooted`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_forgetEdgeMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mapMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mapMarks`.
* `SimpleGraph.VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy_nonneg`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy_le_one`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy_mono`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.localDist`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.localDist_def`,
  `SimpleGraph.instPseudoMetricSpaceVertexEdgeMarkedRootedGraphClass`,
  `SimpleGraph.instMeasurableSpaceVertexEdgeMarkedRootedGraphClass`,
  `SimpleGraph.instBorelSpaceVertexEdgeMarkedRootedGraphClass`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.dist_eq_tsum`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.mul_veBallDiscrepancy_le_dist`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.dist_le_of_veBallDiscrepancy_le`,
  `SimpleGraph.instMetricSpaceVertexEdgeMarkedRootedGraphClass`.
* `SimpleGraph.VertexEdgeMarkedRootedGraphClass.ApproxBallIso`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.approxBallIso_of_dist_lt`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.TendstoLocally`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.tendstoLocally_def`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.continuous_mapMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.measurable_mapMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.continuous_forgetEdgeMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.measurable_forgetEdgeMarks`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.isometryEquivMarkedRooted`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.continuous_ofMarkedRooted`,
  `SimpleGraph.VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted`.
-/

public section

universe u u' v v₁ v₂ w w' z

namespace SimpleGraph

open LocalLimit

/-! ### 1. Small Canonical Representative and Quotient Carrier -/

section VertexEdgeMarkedRooted

private structure SmallVEGraph (X : Type u) (Y : Type w) : Type (max u w) where
  carrier : Set ℕ
  root : carrier
  graph : SimpleGraph carrier
  locallyFinite : graph.LocallyFinite
  connected : graph.Connected
  vMark : carrier → X
  eMark : graph.edgeSet → Y

attribute [local instance] SmallVEGraph.locallyFinite

private noncomputable def smallNatCarrier {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : Set ℕ :=
  Set.range (let _ : Countable V := hconn.countable_of_locallyFinite
    Classical.choose (exists_injective_nat V))

private noncomputable def smallNatEquivVE {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : V ≃ smallNatCarrier hconn :=
  let _ : Countable V := hconn.countable_of_locallyFinite
  Equiv.ofInjective _ (Classical.choose_spec (exists_injective_nat V))

private def transportGraphIso {V : Type v} {W : Type w} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by simp

private noncomputable def toSmallVEGraph {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) : SmallVEGraph X Y :=
  let e := smallNatEquivVE hconn
  let φ := transportGraphIso G e
  { carrier := smallNatCarrier hconn, root := e o, graph := G.comap e.symm,
    locallyFinite := fun w ↦ by
      classical
      exact Fintype.ofFinset ((G.neighborFinset (e.symm w)).map e.toEmbedding) fun a ↦ by
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj],
    connected := by
      obtain ⟨v₀⟩ := hconn.nonempty
      refine { preconnected := fun a b ↦ ?_, nonempty := ⟨e v₀⟩ }
      obtain ⟨p⟩ := hconn (e.symm a) (e.symm b)
      exact ⟨(p.map φ.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩,
    vMark := fun a ↦ x (e.symm a), eMark := fun ed ↦ y (isoMapEdge φ.symm ed) }

private noncomputable def toSmallVEGraphIso {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) : G ≃g (toSmallVEGraph G hconn o x y).graph :=
  transportGraphIso G (smallNatEquivVE hconn)

private lemma toSmallVEGraphIso_root {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    toSmallVEGraphIso G hconn o x y o = (toSmallVEGraph G hconn o x y).root := rfl

private lemma toSmallVEGraphIso_vMark {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) (v : V) :
    (toSmallVEGraph G hconn o x y).vMark (toSmallVEGraphIso G hconn o x y v) = x v :=
  congrArg x ((smallNatEquivVE hconn).symm_apply_apply v)

private lemma toSmallVEGraphIso_eMark {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) (ed : G.edgeSet) :
    (toSmallVEGraph G hconn o x y).eMark
      (isoMapEdge (toSmallVEGraphIso G hconn o x y) ed) = y ed :=
  congrArg y (isoMapEdge_symm_apply (transportGraphIso G (smallNatEquivVE hconn)) ed)

private def SmallVEGraph.rootedSetoid (X : Type u) (Y : Type w) :
    Setoid (SmallVEGraph X Y) where
  r R₁ R₂ := ∃ φ : R₁.graph ≃g R₂.graph, φ R₁.root = R₂.root ∧
    (∀ v : R₁.carrier, R₂.vMark (φ v) = R₁.vMark v) ∧
    ∀ e : R₁.graph.edgeSet, R₂.eMark (isoMapEdge φ e) = R₁.eMark e
  iseqv :=
    ⟨fun _ ↦ ⟨Iso.refl, rfl, fun _ ↦ rfl, fun e ↦ by rw [isoMapEdge_id]⟩,
     fun ⟨φ, hr, hv, he⟩ ↦ ⟨φ.symm, (RelIso.symm_apply_eq φ).mpr hr.symm,
       fun w ↦ by have h := hv (φ.symm w); rw [RelIso.apply_symm_apply] at h; exact h.symm,
       fun e ↦ by
         have h := he (isoMapEdge φ.symm e); rw [isoMapEdge_apply_symm] at h; exact h.symm⟩,
     fun ⟨φ₁, hr₁, hv₁, he₁⟩ ⟨φ₂, hr₂, hv₂, he₂⟩ ↦ ⟨φ₁.trans φ₂,
       by change φ₂ (φ₁ _) = _; rw [hr₁, hr₂], fun v ↦ by rw [RelIso.trans_apply, hv₂, hv₁],
       fun e ↦ by rw [isoMapEdge_trans, he₂, he₁]⟩⟩

/-- Isomorphism classes of connected, locally finite simple graphs equipped with a root vertex,
vertex marks in `X : Type u`, and undirected edge marks in `Y : Type w`, living in
`Type (max u w)`. -/
def VertexEdgeMarkedRootedGraphClass (X : Type u) (Y : Type w) : Type (max u w) :=
  Quotient (SmallVEGraph.rootedSetoid X Y)

/-- Constructs the rooted vertex- and edge-mark-preserving isomorphism class of a connected
locally finite graph `G` rooted at `o : V` with vertex marks `x : V → X` and edge marks
`y : G.edgeSet → Y`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.mk {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) : VertexEdgeMarkedRootedGraphClass X Y :=
  Quotient.mk (SmallVEGraph.rootedSetoid X Y) (toSmallVEGraph G hconn o x y)

/-- Constructs a `VertexEdgeMarkedRootedGraphClass X Y` from an edge-mark function on `Sym2 V`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.ofSym2 {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : Sym2 V → Y) : VertexEdgeMarkedRootedGraphClass X Y :=
  VertexEdgeMarkedRootedGraphClass.mk G hconn o x (fun e ↦ y e.1)

/-- Definitional unfolding of `VertexEdgeMarkedRootedGraphClass.ofSym2`. -/
theorem VertexEdgeMarkedRootedGraphClass.ofSym2_def {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : Sym2 V → Y) :
    VertexEdgeMarkedRootedGraphClass.ofSym2 G hconn o x y =
      VertexEdgeMarkedRootedGraphClass.mk G hconn o x (fun e ↦ y e.1) := by rfl

/-- Characterization of equality in `VertexEdgeMarkedRootedGraphClass X Y` via rooted
mark-preserving graph isomorphisms. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.mk_eq_iff {X : Type u} {Y : Type w}
    {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
    {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂}
    {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y} :
    VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁ =
        VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂ ↔
      ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ (∀ v, x₂ (φ v) = x₁ v) ∧
        ∀ u v (h : G₁.Adj u v), y₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ = y₁ ⟨s(u, v), h⟩ := by
  change Quotient.mk (SmallVEGraph.rootedSetoid X Y) _ =
      Quotient.mk (SmallVEGraph.rootedSetoid X Y) _ ↔ _
  rw [Quotient.eq]
  let e₁ := toSmallVEGraphIso G₁ h₁ o₁ x₁ y₁
  let e₂ := toSmallVEGraphIso G₂ h₂ o₂ x₂ y₂
  have hr₁ := toSmallVEGraphIso_root G₁ h₁ o₁ x₁ y₁
  have hr₂ := toSmallVEGraphIso_root G₂ h₂ o₂ x₂ y₂
  have hv₁ := toSmallVEGraphIso_vMark G₁ h₁ o₁ x₁ y₁
  have hv₂ := toSmallVEGraphIso_vMark G₂ h₂ o₂ x₂ y₂
  have he₁ := toSmallVEGraphIso_eMark G₁ h₁ o₁ x₁ y₁
  have he₂ := toSmallVEGraphIso_eMark G₂ h₂ o₂ x₂ y₂
  refine ⟨fun ⟨ψ, hr, hv, he⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm, ?_, fun v ↦ ?_, ?_⟩,
    fun ⟨φ, hr, hv, he⟩ ↦ ?_⟩
  · change e₂.symm (ψ (e₁ o₁)) = o₂; rw [hr₁, hr, ← hr₂, RelIso.symm_apply_apply]
  · have h2 := hv₂ (e₂.symm (ψ (e₁ v))); rw [RelIso.apply_symm_apply] at h2
    exact h2.symm.trans ((hv (e₁ v)).trans (hv₁ v))
  · refine (forall_isoMapEdge_eq_iff _ y₁ y₂).mp fun ed ↦ ?_
    rw [isoMapEdge_trans, isoMapEdge_trans]
    have h2 := he₂ (isoMapEdge e₂.symm (isoMapEdge ψ (isoMapEdge e₁ ed)))
    rw [isoMapEdge_apply_symm] at h2
    exact h2.symm.trans ((he (isoMapEdge e₁ ed)).trans (he₁ ed))
  · have he' := (forall_isoMapEdge_eq_iff φ y₁ y₂).mpr he
    refine ⟨(e₁.symm.trans φ).trans e₂, ?_, fun u ↦ ?_, fun ed ↦ ?_⟩
    · change e₂ (φ (e₁.symm _)) = _; rw [← hr₁, RelIso.symm_apply_apply, hr, hr₂]
    · have h1 := hv₁ (e₁.symm u); rw [RelIso.apply_symm_apply] at h1
      exact (hv₂ (φ (e₁.symm u))).trans ((hv (e₁.symm u)).trans h1.symm)
    · rw [isoMapEdge_trans, isoMapEdge_trans]
      have h1 := he₁ (isoMapEdge e₁.symm ed); rw [isoMapEdge_apply_symm] at h1
      exact (he₂ _).trans ((he' _).trans h1.symm)

private lemma smallVERooted_toClass_eq_mk {X : Type u} {Y : Type w} (R : SmallVEGraph X Y) :
    Quotient.mk (SmallVEGraph.rootedSetoid X Y) R =
      VertexEdgeMarkedRootedGraphClass.mk R.graph R.connected R.root R.vMark R.eMark :=
  Quotient.sound ⟨toSmallVEGraphIso R.graph R.connected R.root R.vMark R.eMark,
    toSmallVEGraphIso_root R.graph R.connected R.root R.vMark R.eMark,
    toSmallVEGraphIso_vMark R.graph R.connected R.root R.vMark R.eMark,
    toSmallVEGraphIso_eMark R.graph R.connected R.root R.vMark R.eMark⟩

/-- Every vertex-edge-marked rooted graph class admits a representative supported on a subset of
`ℕ`. -/
theorem VertexEdgeMarkedRootedGraphClass.exists_nat_rep {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    ∃ (S : Set ℕ) (G : SimpleGraph S) (hLF : G.LocallyFinite) (hconn : G.Connected)
      (o : S) (x : S → X) (y : G.edgeSet → Y),
      (let _ : G.LocallyFinite := hLF;
        VertexEdgeMarkedRootedGraphClass.mk G hconn o x y) = q := by
  obtain ⟨R, rfl⟩ := Quotient.exists_rep q
  exact ⟨R.carrier, R.graph, R.locallyFinite, R.connected, R.root, R.vMark, R.eMark,
    (smallVERooted_toClass_eq_mk R).symm⟩

/-- Induction principle for `VertexEdgeMarkedRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedRootedGraphClass.ind {X : Type u} {Y : Type w}
    {motive : VertexEdgeMarkedRootedGraphClass X Y → Prop}
    (hmk : ∀ (V : Type) [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
      (hconn : G.Connected) (o : V) (x : V → X) (y : G.edgeSet → Y),
      motive (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y))
    (q : VertexEdgeMarkedRootedGraphClass X Y) : motive q := by
  refine Quotient.ind (fun R ↦ ?_) q
  rw [smallVERooted_toClass_eq_mk R]
  have : Countable R.carrier := Subtype.countable
  exact hmk R.carrier R.graph R.connected R.root R.vMark R.eMark

/-- Lifts a rooted mark-preserving isomorphism-invariant operation to
`VertexEdgeMarkedRootedGraphClass X Y`. -/
def VertexEdgeMarkedRootedGraphClass.lift {X : Type u} {Y : Type w} {α : Sort z}
    (f : ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → V → (V → X) → (G.edgeSet → Y) → α)
    (hf : ∀ {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
      {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y} {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
      {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y},
      (∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ (∀ v, x₂ (φ v) = x₁ v) ∧
        ∀ u v (h : G₁.Adj u v), y₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ = y₁ ⟨s(u, v), h⟩) →
      f G₁ h₁ o₁ x₁ y₁ = f G₂ h₂ o₂ x₂ y₂)
    (q : VertexEdgeMarkedRootedGraphClass X Y) : α :=
  Quotient.lift (s := SmallVEGraph.rootedSetoid X Y)
    (fun R ↦ f R.graph R.connected R.root R.vMark R.eMark)
    (fun R₁ R₂ ⟨φ, hr, hv, he⟩ ↦
      hf ⟨φ, hr, hv, (forall_isoMapEdge_eq_iff φ R₁.eMark R₂.eMark).mp he⟩) q

/-- Evaluation of `VertexEdgeMarkedRootedGraphClass.lift` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.lift_mk {X : Type u} {Y : Type w} {α : Sort z}
    (f : ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → V → (V → X) → (G.edgeSet → Y) → α)
    (hf : ∀ {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
      {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y} {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
      {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y},
      (∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ (∀ v, x₂ (φ v) = x₁ v) ∧
        ∀ u v (h : G₁.Adj u v), y₂ ⟨s(φ u, φ v), φ.map_rel_iff.mpr h⟩ = y₁ ⟨s(u, v), h⟩) →
      f G₁ h₁ o₁ x₁ y₁ = f G₂ h₂ o₂ x₂ y₂)
    {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    VertexEdgeMarkedRootedGraphClass.lift f hf
        (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y) = f G hconn o x y := by
  let R := toSmallVEGraph G hconn o x y
  exact (hf ⟨toSmallVEGraphIso G hconn o x y, toSmallVEGraphIso_root G hconn o x y,
    toSmallVEGraphIso_vMark G hconn o x y,
    (forall_isoMapEdge_eq_iff _ y R.eMark).mp (toSmallVEGraphIso_eMark G hconn o x y)⟩).symm

/-- Binary lift of a rooted mark-preserving isomorphism-invariant operation on
`VertexEdgeMarkedRootedGraphClass`. -/
def VertexEdgeMarkedRootedGraphClass.lift₂ {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} {α : Sort z}
    (f : ∀ {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite],
      G₁.Connected → V₁ → (V₁ → X) → (G₁.edgeSet → Y) →
      (G₂ : SimpleGraph V₂) → [G₂.LocallyFinite] → G₂.Connected → V₂ →
      (V₂ → X') → (G₂.edgeSet → Y') → α)
    (hf : ∀ {V₁ V₁' V₂ V₂' : Type}
      {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
      {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
      {G₁' : SimpleGraph V₁'} [G₁'.LocallyFinite] {h₁' : G₁'.Connected} {o₁' : V₁'}
      {x₁' : V₁' → X} {y₁' : G₁'.edgeSet → Y}
      {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂}
      {x₂ : V₂ → X'} {y₂ : G₂.edgeSet → Y'}
      {G₂' : SimpleGraph V₂'} [G₂'.LocallyFinite] {h₂' : G₂'.Connected} {o₂' : V₂'}
      {x₂' : V₂' → X'} {y₂' : G₂'.edgeSet → Y'},
      (∃ φ₁ : G₁ ≃g G₁', φ₁ o₁ = o₁' ∧ (∀ v, x₁' (φ₁ v) = x₁ v) ∧
        ∀ u v (h : G₁.Adj u v), y₁' ⟨s(φ₁ u, φ₁ v), φ₁.map_rel_iff.mpr h⟩ = y₁ ⟨s(u, v), h⟩) →
      (∃ φ₂ : G₂ ≃g G₂', φ₂ o₂ = o₂' ∧ (∀ v, x₂' (φ₂ v) = x₂ v) ∧
        ∀ u v (h : G₂.Adj u v), y₂' ⟨s(φ₂ u, φ₂ v), φ₂.map_rel_iff.mpr h⟩ = y₂ ⟨s(u, v), h⟩) →
      f G₁ h₁ o₁ x₁ y₁ G₂ h₂ o₂ x₂ y₂ = f G₁' h₁' o₁' x₁' y₁' G₂' h₂' o₂' x₂' y₂')
    (q₁ : VertexEdgeMarkedRootedGraphClass X Y)
    (q₂ : VertexEdgeMarkedRootedGraphClass X' Y') : α :=
  Quotient.lift₂ (s₁ := SmallVEGraph.rootedSetoid X Y) (s₂ := SmallVEGraph.rootedSetoid X' Y')
    (fun R₁ R₂ ↦ f R₁.graph R₁.connected R₁.root R₁.vMark R₁.eMark
      R₂.graph R₂.connected R₂.root R₂.vMark R₂.eMark)
    (fun R₁ R₂ R₁' R₂' ⟨φ₁, hr₁, hv₁, he₁⟩ ⟨φ₂, hr₂, hv₂, he₂⟩ ↦
      hf ⟨φ₁, hr₁, hv₁, (forall_isoMapEdge_eq_iff φ₁ R₁.eMark R₁'.eMark).mp he₁⟩
        ⟨φ₂, hr₂, hv₂, (forall_isoMapEdge_eq_iff φ₂ R₂.eMark R₂'.eMark).mp he₂⟩) q₁ q₂

/-- Evaluation of `VertexEdgeMarkedRootedGraphClass.lift₂` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.lift₂_mk {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} {α : Sort z}
    (f : ∀ {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite],
      G₁.Connected → V₁ → (V₁ → X) → (G₁.edgeSet → Y) →
      (G₂ : SimpleGraph V₂) → [G₂.LocallyFinite] → G₂.Connected → V₂ →
      (V₂ → X') → (G₂.edgeSet → Y') → α)
    (hf : ∀ {V₁ V₁' V₂ V₂' : Type}
      {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
      {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
      {G₁' : SimpleGraph V₁'} [G₁'.LocallyFinite] {h₁' : G₁'.Connected} {o₁' : V₁'}
      {x₁' : V₁' → X} {y₁' : G₁'.edgeSet → Y}
      {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂}
      {x₂ : V₂ → X'} {y₂ : G₂.edgeSet → Y'}
      {G₂' : SimpleGraph V₂'} [G₂'.LocallyFinite] {h₂' : G₂'.Connected} {o₂' : V₂'}
      {x₂' : V₂' → X'} {y₂' : G₂'.edgeSet → Y'},
      (∃ φ₁ : G₁ ≃g G₁', φ₁ o₁ = o₁' ∧ (∀ v, x₁' (φ₁ v) = x₁ v) ∧
        ∀ u v (h : G₁.Adj u v), y₁' ⟨s(φ₁ u, φ₁ v), φ₁.map_rel_iff.mpr h⟩ = y₁ ⟨s(u, v), h⟩) →
      (∃ φ₂ : G₂ ≃g G₂', φ₂ o₂ = o₂' ∧ (∀ v, x₂' (φ₂ v) = x₂ v) ∧
        ∀ u v (h : G₂.Adj u v), y₂' ⟨s(φ₂ u, φ₂ v), φ₂.map_rel_iff.mpr h⟩ = y₂ ⟨s(u, v), h⟩) →
      f G₁ h₁ o₁ x₁ y₁ G₂ h₂ o₂ x₂ y₂ = f G₁' h₁' o₁' x₁' y₁' G₂' h₂' o₂' x₂' y₂')
    {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ : V₁)
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ : V₂)
    (x₂ : V₂ → X') (y₂ : G₂.edgeSet → Y') :
    VertexEdgeMarkedRootedGraphClass.lift₂ f hf
        (VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁)
        (VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂) =
      f G₁ h₁ o₁ x₁ y₁ G₂ h₂ o₂ x₂ y₂ := by
  let R₁ := toSmallVEGraph G₁ h₁ o₁ x₁ y₁; let R₂ := toSmallVEGraph G₂ h₂ o₂ x₂ y₂
  exact (hf ⟨toSmallVEGraphIso G₁ h₁ o₁ x₁ y₁, toSmallVEGraphIso_root G₁ h₁ o₁ x₁ y₁,
      toSmallVEGraphIso_vMark G₁ h₁ o₁ x₁ y₁,
      (forall_isoMapEdge_eq_iff _ y₁ R₁.eMark).mp (toSmallVEGraphIso_eMark G₁ h₁ o₁ x₁ y₁)⟩
    ⟨toSmallVEGraphIso G₂ h₂ o₂ x₂ y₂, toSmallVEGraphIso_root G₂ h₂ o₂ x₂ y₂,
      toSmallVEGraphIso_vMark G₂ h₂ o₂ x₂ y₂,
      (forall_isoMapEdge_eq_iff _ y₂ R₂.eMark).mp
        (toSmallVEGraphIso_eMark G₂ h₂ o₂ x₂ y₂)⟩).symm

/-! ### 2. Functorial Ball Truncations, Mark Pushforwards, and Edge-Mark Forgetting -/

/-- Truncates a vertex-edge-marked rooted graph class to its induced closed `k`-ball. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.ball {X : Type u} {Y : Type w} (k : ℕ)
    (q : VertexEdgeMarkedRootedGraphClass X Y) : VertexEdgeMarkedRootedGraphClass X Y :=
  Quotient.lift (s := SmallVEGraph.rootedSetoid X Y)
    (fun R ↦ VertexEdgeMarkedRootedGraphClass.mk (R.graph.induce (R.graph.metricBall R.root k))
      (R.graph.connected_induce_metricBall R.root k)
      ⟨R.root, R.graph.self_mem_metricBall R.root k⟩
      (fun v ↦ R.vMark v.1) (fun e ↦ R.eMark (induceEdge e)))
    (fun R₁ R₂ ⟨φ, hr, hv, he⟩ ↦ by
      refine VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
        ⟨isoInduceMetricBall φ hr k, isoInduceMetricBall_root φ hr k,
          fun v ↦ by rw [isoInduceMetricBall_coe]; exact hv v.1, fun a b hab ↦ ?_⟩
      have he' := (forall_isoMapEdge_eq_iff φ R₁.eMark R₂.eMark).mp he a.1 b.1 hab
      have h1 : (⟨s((isoInduceMetricBall φ hr k a).1, (isoInduceMetricBall φ hr k b).1),
          (isoInduceMetricBall φ hr k).map_rel_iff.mpr hab⟩ : R₂.graph.edgeSet) =
          ⟨s(φ a.1, φ b.1), φ.map_rel_iff.mpr hab⟩ := by
        apply Subtype.ext
        change s((isoInduceMetricBall φ hr k a).1, (isoInduceMetricBall φ hr k b).1) =
          s(φ a.1, φ b.1)
        rw [isoInduceMetricBall_coe, isoInduceMetricBall_coe]
      rw [induceEdge_mk, induceEdge_mk]
      exact (congrArg R₂.eMark h1).trans he') q

/-- Evaluation of `VertexEdgeMarkedRootedGraphClass.ball` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.ball_mk {X : Type u} {Y : Type w} {V : Type v} (k : ℕ)
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y).ball k =
      VertexEdgeMarkedRootedGraphClass.mk (G.induce (G.metricBall o k))
        (G.connected_induce_metricBall o k) ⟨o, G.self_mem_metricBall o k⟩
        (fun v ↦ x v.1) (fun e ↦ y (induceEdge e)) := by
  let R := toSmallVEGraph G hconn o x y
  let φ := (toSmallVEGraphIso G hconn o x y).symm
  have hr : φ R.root = o :=
    (congrArg φ (toSmallVEGraphIso_root G hconn o x y).symm).trans (RelIso.symm_apply_apply _ o)
  refine VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
    ⟨isoInduceMetricBall φ hr k, isoInduceMetricBall_root φ hr k, fun v ↦ ?_, fun a b hab ↦ ?_⟩
  · have hm := toSmallVEGraphIso_vMark G hconn o x y (φ v.1)
    change R.vMark (toSmallVEGraphIso G hconn o x y (φ v.1)) = x (φ v.1) at hm
    rw [RelIso.apply_symm_apply] at hm; rw [isoInduceMetricBall_coe]; exact hm.symm
  · have hm := toSmallVEGraphIso_eMark G hconn o x y
      (isoMapEdge φ ⟨s(a.1, b.1), R.graph.mem_edgeSet.mpr hab⟩)
    change R.eMark (isoMapEdge (toSmallVEGraphIso G hconn o x y) (isoMapEdge φ _)) = _ at hm
    rw [isoMapEdge_apply_symm] at hm
    have hcoe : induceEdge ⟨s((isoInduceMetricBall φ hr k a), (isoInduceMetricBall φ hr k b)),
        (G.induce _).mem_edgeSet.mpr ((isoInduceMetricBall φ hr k).map_rel_iff.mpr hab)⟩ =
        isoMapEdge φ ⟨s(a.1, b.1), R.graph.mem_edgeSet.mpr hab⟩ := by
      apply Subtype.ext
      rw [induceEdge_coe, isoMapEdge_coe]
      change s((isoInduceMetricBall φ hr k a).1, (isoInduceMetricBall φ hr k b).1) = s(φ a.1, φ b.1)
      rw [isoInduceMetricBall_coe, isoInduceMetricBall_coe]
    have hcoe' : induceEdge ⟨s(a, b), (R.graph.induce _).mem_edgeSet.mpr hab⟩ =
        ⟨s(a.1, b.1), R.graph.mem_edgeSet.mpr hab⟩ :=
      Subtype.ext (by rw [induceEdge_coe]; rfl)
    rw [hcoe, hcoe']
    exact hm.symm

/-- Functorial pushforward of vertex marks along `fX : X → X'` and edge marks along `fY : Y → Y'`.
-/
def VertexEdgeMarkedRootedGraphClass.mapMarks {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} (fX : X → X') (fY : Y → Y')
    (q : VertexEdgeMarkedRootedGraphClass X Y) : VertexEdgeMarkedRootedGraphClass X' Y' :=
  Quotient.lift (s := SmallVEGraph.rootedSetoid X Y)
    (fun R ↦ Quotient.mk (SmallVEGraph.rootedSetoid X' Y')
      { R with vMark := fX ∘ R.vMark, eMark := fY ∘ R.eMark })
    (fun _ _ ⟨φ, hr, hv, he⟩ ↦
      Quotient.sound ⟨φ, hr, fun v ↦ congrArg fX (hv v), fun e ↦ congrArg fY (he e)⟩) q

/-- Evaluation of `VertexEdgeMarkedRootedGraphClass.mapMarks` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.mapMarks_mk {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} {V : Type v} (fX : X → X') (fY : Y → Y')
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y).mapMarks fX fY =
      VertexEdgeMarkedRootedGraphClass.mk G hconn o (fX ∘ x) (fY ∘ y) := by
  let R := toSmallVEGraph G hconn o x y
  let R' : SmallVEGraph X' Y' := { R with vMark := fX ∘ R.vMark, eMark := fY ∘ R.eMark }
  change Quotient.mk (SmallVEGraph.rootedSetoid X' Y') R' =
    VertexEdgeMarkedRootedGraphClass.mk G hconn o (fX ∘ x) (fY ∘ y)
  have h1 : Quotient.mk (SmallVEGraph.rootedSetoid X' Y') R' =
      VertexEdgeMarkedRootedGraphClass.mk R'.graph R'.connected R'.root R'.vMark R'.eMark :=
    smallVERooted_toClass_eq_mk R'
  rw [h1]
  let φ := (toSmallVEGraphIso G hconn o x y).symm
  exact VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
    ⟨φ, (congrArg φ (toSmallVEGraphIso_root G hconn o x y).symm).trans
        (RelIso.symm_apply_apply _ o),
      fun v ↦ congrArg fX (by
        have hv := toSmallVEGraphIso_vMark G hconn o x y (φ v)
        change R.vMark (toSmallVEGraphIso G hconn o x y (φ v)) = _ at hv
        rw [RelIso.apply_symm_apply] at hv; exact hv.symm),
      fun a b hab ↦ congrArg fY (by
        have he := toSmallVEGraphIso_eMark G hconn o x y
          (isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩)
        change R.eMark (isoMapEdge (toSmallVEGraphIso G hconn o x y)
          (isoMapEdge φ _)) = _ at he
        rw [isoMapEdge_apply_symm] at he
        have hcoe : (⟨s(φ a, φ b), φ.map_rel_iff.mpr hab⟩ : G.edgeSet) =
            isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩ :=
          Subtype.ext (by rw [isoMapEdge_coe]; rfl)
        exact (congrArg y hcoe).trans he.symm)⟩

/-- Identity mark maps act trivially under `VertexEdgeMarkedRootedGraphClass.mapMarks`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.mapMarks_id {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedRootedGraphClass X Y) : q.mapMarks id id = q := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ => simp

/-- Functoriality of `VertexEdgeMarkedRootedGraphClass.mapMarks` under composition. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.mapMarks_comp {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} {X'' : Type z} {Y'' : Type v}
    (gX : X' → X'') (gY : Y' → Y'') (fX : X → X') (fY : Y → Y')
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    (q.mapMarks fX fY).mapMarks gX gY = q.mapMarks (gX ∘ fX) (gY ∘ fY) := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ => simp [Function.comp_assoc]

/-- Forgets the edge marks of a `VertexEdgeMarkedRootedGraphClass X Y`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedRootedGraphClass X Y) : MarkedRootedGraphClass X :=
  Quotient.lift (s := SmallVEGraph.rootedSetoid X Y)
    (fun R ↦ MarkedRootedGraphClass.mk R.graph R.connected R.root R.vMark)
    (fun _ _ ⟨φ, hr, hv, _⟩ ↦ MarkedRootedGraphClass.mk_eq_iff.mpr ⟨φ, hr, hv⟩) q

/-- Evaluation of `VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedRootedGraphClass.mk G hconn o x y).forgetEdgeMarks =
      MarkedRootedGraphClass.mk G hconn o x := by
  let R := toSmallVEGraph G hconn o x y
  let φ := (toSmallVEGraphIso G hconn o x y).symm
  have hr : φ R.root = o :=
    (congrArg φ (toSmallVEGraphIso_root G hconn o x y).symm).trans (RelIso.symm_apply_apply _ o)
  exact MarkedRootedGraphClass.mk_eq_iff.mpr ⟨φ, hr, fun u ↦ by
    have h := toSmallVEGraphIso_vMark G hconn o x y (φ u)
    change R.vMark (toSmallVEGraphIso G hconn o x y (φ u)) = _ at h
    rw [RelIso.apply_symm_apply] at h; exact h.symm⟩

/-- Embeds `MarkedRootedGraphClass X` into `VertexEdgeMarkedRootedGraphClass X Unit`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.ofMarkedRooted {X : Type u}
    (q : MarkedRootedGraphClass X) : VertexEdgeMarkedRootedGraphClass X Unit :=
  MarkedRootedGraphClass.lift
    (fun G _ hconn o x ↦ VertexEdgeMarkedRootedGraphClass.mk G hconn o x (fun _ ↦ ()))
    (fun ⟨φ, hr, hv⟩ ↦
      VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr ⟨φ, hr, hv, fun _ _ _ ↦ rfl⟩) q

/-- Evaluation of `VertexEdgeMarkedRootedGraphClass.ofMarkedRooted` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mk {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    VertexEdgeMarkedRootedGraphClass.ofMarkedRooted (MarkedRootedGraphClass.mk G hconn o x) =
      VertexEdgeMarkedRootedGraphClass.mk G hconn o x (fun _ ↦ ()) := by
  obtain ⟨S, H, hLF, hc, r, x', heq⟩ := (MarkedRootedGraphClass.mk G hconn o x).exists_nat_rep
  let _ : H.LocallyFinite := hLF
  rw [← heq, VertexEdgeMarkedRootedGraphClass.ofMarkedRooted, MarkedRootedGraphClass.lift_mk]
  · obtain ⟨φ, hr, hv⟩ := MarkedRootedGraphClass.mk_eq_iff.mp heq
    exact VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr ⟨φ, hr, hv, fun _ _ _ ↦ rfl⟩
  · exact fun ⟨φ, hr, hv⟩ ↦ VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
      ⟨φ, hr, hv, fun _ _ _ ↦ rfl⟩

/-- `forgetEdgeMarks` is a left inverse to `ofMarkedRooted`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_ofMarkedRooted {X : Type u}
    (q : MarkedRootedGraphClass X) : (ofMarkedRooted q).forgetEdgeMarks = q := by
  induction q using MarkedRootedGraphClass.ind with | _ => simp

/-- `ofMarkedRooted` is a right inverse to `forgetEdgeMarks` when edge marks take values in
`Unit`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_forgetEdgeMarks {X : Type u}
    (q : VertexEdgeMarkedRootedGraphClass X Unit) : ofMarkedRooted q.forgetEdgeMarks = q := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    rw [forgetEdgeMarks_mk, ofMarkedRooted_mk,
      show y = fun _ ↦ () from funext fun _ ↦ Subsingleton.elim _ _]

/-- `forgetEdgeMarks` intertwines `VertexEdgeMarkedRootedGraphClass.mapMarks fX fY` with
`MarkedRootedGraphClass.mapMarks fX`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mapMarks {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} (fX : X → X') (fY : Y → Y')
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    (q.mapMarks fX fY).forgetEdgeMarks = q.forgetEdgeMarks.mapMarks fX := by
  induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ => simp

/-- `ofMarkedRooted` intertwines `MarkedRootedGraphClass.mapMarks f` with
`VertexEdgeMarkedRootedGraphClass.mapMarks f id`. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_mapMarks {X : Type u} {X' : Type u'}
    (f : X → X') (q : MarkedRootedGraphClass X) :
    VertexEdgeMarkedRootedGraphClass.ofMarkedRooted (q.mapMarks f) =
      (VertexEdgeMarkedRootedGraphClass.ofMarkedRooted q).mapMarks f id := by
  induction q using MarkedRootedGraphClass.ind with | _ => simp [Function.comp_def]

/-! ### 3. Local Pseudometric, Metric, and Borel Measurable Space Structure -/

/-- Truncated radius-`k` discrepancy on `VertexEdgeMarkedRootedGraphClass X Y`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) (k : ℕ) : ℝ :=
  Quotient.lift₂ (s₁ := SmallVEGraph.rootedSetoid X Y) (s₂ := SmallVEGraph.rootedSetoid X Y)
    (fun R₁ R₂ ↦ biBallDiscrepancy R₁.graph R₁.root R₁.root R₁.vMark R₁.eMark
      R₂.graph R₂.root R₂.root R₂.vMark R₂.eMark k)
    (fun _ _ _ _ ⟨φ₁, hr₁, hv₁, he₁⟩ ⟨φ₂, hr₂, hv₂, he₂⟩ ↦
      biBallDiscrepancy_congr φ₁ hr₁ hr₁ hv₁ he₁ φ₂ hr₂ hr₂ hv₂ he₂ k) q₁ q₂

private lemma veBallDiscrepancy_mk_eq {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ : V₁)
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ : V₂)
    (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) (k : ℕ) :
    (VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁).veBallDiscrepancy
        (VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂) k =
      biBallDiscrepancy G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ k :=
  (biBallDiscrepancy_congr (toSmallVEGraphIso G₁ h₁ o₁ x₁ y₁)
    (toSmallVEGraphIso_root G₁ h₁ o₁ x₁ y₁) (toSmallVEGraphIso_root G₁ h₁ o₁ x₁ y₁)
    (toSmallVEGraphIso_vMark G₁ h₁ o₁ x₁ y₁) (toSmallVEGraphIso_eMark G₁ h₁ o₁ x₁ y₁)
    (toSmallVEGraphIso G₂ h₂ o₂ x₂ y₂)
    (toSmallVEGraphIso_root G₂ h₂ o₂ x₂ y₂) (toSmallVEGraphIso_root G₂ h₂ o₂ x₂ y₂)
    (toSmallVEGraphIso_vMark G₂ h₂ o₂ x₂ y₂) (toSmallVEGraphIso_eMark G₂ h₂ o₂ x₂ y₂) k).symm

/-- Radius-`k` discrepancy on `VertexEdgeMarkedRootedGraphClass X Y` is nonnegative. -/
theorem VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy_nonneg {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) (k : ℕ) : 0 ≤ q₁.veBallDiscrepancy q₂ k := by
  induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
      rw [veBallDiscrepancy_mk_eq]
      exact biBallDiscrepancy_nonneg G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ k

/-- Radius-`k` discrepancy on `VertexEdgeMarkedRootedGraphClass X Y` is bounded above by `1`. -/
theorem VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy_le_one {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) (k : ℕ) : q₁.veBallDiscrepancy q₂ k ≤ 1 := by
  induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
      rw [veBallDiscrepancy_mk_eq]
      exact biBallDiscrepancy_le_one G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ k

/-- Radius-`k` discrepancy on `VertexEdgeMarkedRootedGraphClass X Y` is monotone in `k`. -/
theorem VertexEdgeMarkedRootedGraphClass.veBallDiscrepancy_mono {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) {k n : ℕ} (hkn : k ≤ n) :
    q₁.veBallDiscrepancy q₂ k ≤ q₁.veBallDiscrepancy q₂ n := by
  induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
      rw [veBallDiscrepancy_mk_eq, veBallDiscrepancy_mk_eq]
      exact biBallDiscrepancy_mono G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ hkn

private lemma summable_veBallDiscrepancy {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * q₁.veBallDiscrepancy q₂ (k + 1) :=
  summable_discrepancy_series (q₁.veBallDiscrepancy_nonneg q₂) (q₁.veBallDiscrepancy_le_one q₂)

/-- Benjamini–Schramm–Lacker local distance on `VertexEdgeMarkedRootedGraphClass X Y`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.localDist {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.veBallDiscrepancy q₂ (k + 1)

/-- Definitional unfolding of `VertexEdgeMarkedRootedGraphClass.localDist`. -/
theorem VertexEdgeMarkedRootedGraphClass.localDist_def {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) :
    q₁.localDist q₂ = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.veBallDiscrepancy q₂ (k + 1) := by rfl

/-- Pseudometric space structure on `VertexEdgeMarkedRootedGraphClass X Y`. -/
noncomputable instance instPseudoMetricSpaceVertexEdgeMarkedRootedGraphClass
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    PseudoMetricSpace (VertexEdgeMarkedRootedGraphClass X Y) where
  dist := VertexEdgeMarkedRootedGraphClass.localDist
  dist_self q := by
    have h0 : ∀ k : ℕ, q.veBallDiscrepancy q (k + 1) = 0 := fun k ↦ by
      induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hc o x y =>
        rw [veBallDiscrepancy_mk_eq]; exact biBallDiscrepancy_self G o o x y _
    simp [VertexEdgeMarkedRootedGraphClass.localDist_def, h0]
  dist_comm q₁ q₂ := by
    have hs : ∀ k : ℕ, q₁.veBallDiscrepancy q₂ (k + 1) = q₂.veBallDiscrepancy q₁ (k + 1) :=
      fun k ↦ by
        induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
          induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
            rw [veBallDiscrepancy_mk_eq, veBallDiscrepancy_mk_eq]
            exact biBallDiscrepancy_symm ..
    simp [VertexEdgeMarkedRootedGraphClass.localDist_def, hs]
  dist_triangle q₁ q₂ q₃ := by
    simp only [VertexEdgeMarkedRootedGraphClass.localDist_def]
    rw [← (summable_veBallDiscrepancy q₁ q₂).tsum_add (summable_veBallDiscrepancy q₂ q₃)]
    refine (summable_veBallDiscrepancy q₁ q₃).tsum_le_tsum (fun k ↦ ?_)
      ((summable_veBallDiscrepancy q₁ q₂).add (summable_veBallDiscrepancy q₂ q₃))
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
      induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
        induction q₃ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₃ G₃ h₃ o₃ x₃ y₃ =>
          simp only [veBallDiscrepancy_mk_eq]
          exact biBallDiscrepancy_triangle G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ G₃ o₃ o₃ x₃ y₃ (k + 1)

/-- Canonical Borel measurable space structure on `VertexEdgeMarkedRootedGraphClass X Y`. -/
noncomputable instance instMeasurableSpaceVertexEdgeMarkedRootedGraphClass
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    MeasurableSpace (VertexEdgeMarkedRootedGraphClass X Y) :=
  borel (VertexEdgeMarkedRootedGraphClass X Y)

/-- `VertexEdgeMarkedRootedGraphClass X Y` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceVertexEdgeMarkedRootedGraphClass
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    BorelSpace (VertexEdgeMarkedRootedGraphClass X Y) := ⟨rfl⟩

/-- Explicit series formula for `dist` on `VertexEdgeMarkedRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedRootedGraphClass.dist_eq_tsum {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) :
    Dist.dist q₁ q₂ = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.veBallDiscrepancy q₂ (k + 1) := by rfl

/-- Single-term lower bound on `dist` for `VertexEdgeMarkedRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedRootedGraphClass.mul_veBallDiscrepancy_le_dist {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ (k + 1) * q₁.veBallDiscrepancy q₂ (k + 1) ≤ Dist.dist q₁ q₂ :=
  (summable_veBallDiscrepancy q₁ q₂).le_tsum k fun _ _ ↦
    mul_nonneg (by positivity) (q₁.veBallDiscrepancy_nonneg q₂ _)

/-- Upper bound on `dist` on `VertexEdgeMarkedRootedGraphClass X Y` from a radius-`(N + 1)`
discrepancy bound. -/
theorem VertexEdgeMarkedRootedGraphClass.dist_le_of_veBallDiscrepancy_le {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y} {N : ℕ} {ε : ℝ}
    (hN : q₁.veBallDiscrepancy q₂ (N + 1) ≤ ε) : Dist.dist q₁ q₂ ≤ ε + (2 : ℝ)⁻¹ ^ (N + 1) :=
  dist_le_of_discrepancy_series_le (q₁.veBallDiscrepancy_nonneg q₂) (q₁.veBallDiscrepancy_le_one q₂)
    (fun h ↦ q₁.veBallDiscrepancy_mono q₂ h) hN

/-- Metric space structure on `VertexEdgeMarkedRootedGraphClass X Y` when `X` and `Y` are metric
spaces. -/
noncomputable instance instMetricSpaceVertexEdgeMarkedRootedGraphClass
    {X : Type u} {Y : Type w} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (VertexEdgeMarkedRootedGraphClass X Y) where
  eq_of_dist_eq_zero {q₁ q₂} h := by
    induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
      induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
        rw [VertexEdgeMarkedRootedGraphClass.dist_eq_tsum] at h
        have hsum : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) *
            biBallDiscrepancy G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ (k + 1) := by
          simpa only [← veBallDiscrepancy_mk_eq G₁ h₁ o₁ x₁ y₁ G₂ h₂ o₂ x₂ y₂] using
            summable_veBallDiscrepancy (VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁)
              (VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂)
        have hz : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) *
            biBallDiscrepancy G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ (k + 1) = 0 := by
          simpa only [← veBallDiscrepancy_mk_eq G₁ h₁ o₁ x₁ y₁ G₂ h₂ o₂ x₂ y₂] using h
        obtain ⟨ψ, ho, _, hx, he⟩ :=
          eq_of_tsum_biBallDiscrepancy_eq_zero h₁ o₁ o₁ x₁ y₁ h₂ o₂ o₂ x₂ y₂ hsum hz
        exact VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
          ⟨ψ, ho, hx, (forall_isoMapEdge_eq_iff ψ y₁ y₂).mp he⟩

/-! ### 4. Local Convergence Metrization and Continuity of Canonical Maps -/

private def metricBallEquivDiagBiBall {V : Type v} (G : SimpleGraph V) (o : V) (k : ℕ) :
    G.induce (G.metricBall o k) ≃g G.induce (G.biBallSet o o k) where
  toFun u := ⟨u.1, mem_biBallSet_iff.mpr (Or.inl u.2)⟩
  invFun u := ⟨u.1, (mem_biBallSet_iff.mp u.2).elim id id⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma veBallDiscrepancy_lt_raw_iff {X : Type u} [PseudoMetricSpace X]
    {Y : Type w} [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁} {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ : V₂} {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y}
    {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    biBallDiscrepancy G₁ o₁ o₁ x₁ y₁ G₂ o₂ o₂ x₂ y₂ k < ε ↔
      ∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
        φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
        (∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < ε) ∧
        ∀ u v (hadj : (G₁.induce (G₁.metricBall o₁ k)).Adj u v),
          Dist.dist (y₁ ⟨s(u.1, v.1), hadj⟩)
            (y₂ ⟨s((φ u).1, (φ v).1), φ.map_rel_iff.mpr hadj⟩) < ε := by
  let m₁ := metricBallEquivDiagBiBall G₁ o₁ k; let m₂ := metricBallEquivDiagBiBall G₂ o₂ k
  rw [biBallDiscrepancy_lt_iff hε0 hε1]
  constructor
  · rintro ⟨φ, hφv, hφe⟩
    refine ⟨(m₁.trans φ.1).trans m₂.symm, ?_, fun v ↦ hφv (m₁ v), fun u v hadj ↦ ?_⟩
    · apply Subtype.ext; change (m₂.symm (φ.1 (m₁ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩))).1 = o₂
      exact congrArg Subtype.val φ.2.1
    · have h := hφe ⟨s(m₁ u, m₁ v), (G₁.induce _).mem_edgeSet.mpr hadj⟩
      have he1 : induceEdge ⟨s(m₁ u, m₁ v), (G₁.induce _).mem_edgeSet.mpr hadj⟩ =
          ⟨s(u.1, v.1), hadj⟩ := Subtype.ext (by rw [induceEdge_coe]; rfl)
      have he2 : induceEdge (isoMapEdge φ.1 ⟨s(m₁ u, m₁ v), (G₁.induce _).mem_edgeSet.mpr hadj⟩) =
          ⟨s(((m₁.trans φ.1).trans m₂.symm u).1, ((m₁.trans φ.1).trans m₂.symm v).1),
            ((m₁.trans φ.1).trans m₂.symm).map_rel_iff.mpr hadj⟩ :=
        Subtype.ext (by rw [induceEdge_coe, isoMapEdge_coe]; rfl)
      rwa [he1, he2] at h
  · rintro ⟨φ, hφr, hφv, hφe⟩
    have hr' : ((m₁.symm.trans φ).trans m₂)
        ⟨o₁, mem_biBallSet_iff.mpr (Or.inl (G₁.self_mem_metricBall o₁ k))⟩ =
        ⟨o₂, mem_biBallSet_iff.mpr (Or.inl (G₂.self_mem_metricBall o₂ k))⟩ :=
      Subtype.ext (by change (m₂ (φ (m₁.symm _))).1 = o₂; exact congrArg Subtype.val hφr)
    have hr'' : ((m₁.symm.trans φ).trans m₂)
        ⟨o₁, mem_biBallSet_iff.mpr (Or.inr (G₁.self_mem_metricBall o₁ k))⟩ =
        ⟨o₂, mem_biBallSet_iff.mpr (Or.inr (G₂.self_mem_metricBall o₂ k))⟩ :=
      Subtype.ext (congrArg Subtype.val hr')
    refine ⟨⟨(m₁.symm.trans φ).trans m₂, hr', hr''⟩, fun u ↦ hφv (m₁.symm u), fun e ↦ ?_⟩
    obtain ⟨ev, he⟩ := e
    induction ev using Sym2.ind with
    | _ a b =>
      have hadj : (G₁.induce (G₁.metricBall o₁ k)).Adj (m₁.symm a) (m₁.symm b) :=
        (G₁.induce _).mem_edgeSet.mp he
      have he1 : induceEdge ⟨s(a, b), he⟩ = ⟨s((m₁.symm a).1, (m₁.symm b).1), hadj⟩ :=
        Subtype.ext (by rw [induceEdge_coe]; rfl)
      have he2 : induceEdge (isoMapEdge ((m₁.symm.trans φ).trans m₂) ⟨s(a, b), he⟩) =
          ⟨s((φ (m₁.symm a)).1, (φ (m₁.symm b)).1), φ.map_rel_iff.mpr hadj⟩ :=
        Subtype.ext (by rw [induceEdge_coe, isoMapEdge_coe]; rfl)
      rw [he1, he2]
      exact hφe (m₁.symm a) (m₁.symm b) hadj

/-- Predicate asserting that `q₁` and `q₂` admit a rooted `k`-ball isomorphism whose vertex-mark
and edge-mark discrepancies on the induced `k`-ball are strictly less than `ε`. -/
def VertexEdgeMarkedRootedGraphClass.ApproxBallIso {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y) (k : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ q₁.veBallDiscrepancy q₂ k < min ε 1

/-- Characterization of `ApproxBallIso` on representatives via rooted `k`-ball isomorphisms. -/
@[simp]
theorem VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁}
    {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂}
    {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y} {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁).ApproxBallIso
        (VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂) k ε ↔
      ∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
        φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
        (∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < min ε 1) ∧
        ∀ u v (hadj : (G₁.induce (G₁.metricBall o₁ k)).Adj u v),
          Dist.dist (y₁ ⟨s(u.1, v.1), hadj⟩)
            (y₂ ⟨s((φ u).1, (φ v).1), φ.map_rel_iff.mpr hadj⟩) < min ε 1 := by
  rw [VertexEdgeMarkedRootedGraphClass.ApproxBallIso, veBallDiscrepancy_mk_eq,
    and_iff_right hε, veBallDiscrepancy_lt_raw_iff (lt_min hε zero_lt_one) (min_le_right _ _)]

/-- Metric closeness `dist q₁ q₂ < 2⁻¹ ^ (k + 1) * min ε 1` implies `q₁.ApproxBallIso q₂ k ε`. -/
theorem VertexEdgeMarkedRootedGraphClass.approxBallIso_of_dist_lt {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {q₁ q₂ : VertexEdgeMarkedRootedGraphClass X Y} {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hdist : Dist.dist q₁ q₂ < (2 : ℝ)⁻¹ ^ (k + 1) * min ε 1) : q₁.ApproxBallIso q₂ k ε := by
  have hlt_k1 : q₁.veBallDiscrepancy q₂ (k + 1) < min ε 1 :=
    (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))).mp
      ((q₁.mul_veBallDiscrepancy_le_dist q₂ k).trans_lt hdist)
  exact ⟨hε, (q₁.veBallDiscrepancy_mono q₂ (Nat.le_succ k)).trans_lt hlt_k1⟩

/-- Local convergence of vertex-edge-marked rooted graphs along a filter `l`. -/
def VertexEdgeMarkedRootedGraphClass.TendstoLocally {ι : Type*} {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (qs : ι → VertexEdgeMarkedRootedGraphClass X Y) (l : Filter ι)
    (q : VertexEdgeMarkedRootedGraphClass X Y) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (qs i).ApproxBallIso q k ε

/-- Definitional unfolding of `VertexEdgeMarkedRootedGraphClass.TendstoLocally`. -/
theorem VertexEdgeMarkedRootedGraphClass.tendstoLocally_def {ι : Type*} {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (qs : ι → VertexEdgeMarkedRootedGraphClass X Y) (l : Filter ι)
    (q : VertexEdgeMarkedRootedGraphClass X Y) :
    VertexEdgeMarkedRootedGraphClass.TendstoLocally qs l q =
      (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (qs i).ApproxBallIso q k ε) := by rfl

/-- Metrization theorem: metric convergence in `VertexEdgeMarkedRootedGraphClass X Y` is
equivalent to local convergence `TendstoLocally`. -/
theorem VertexEdgeMarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally {ι : Type*}
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {qs : ι → VertexEdgeMarkedRootedGraphClass X Y} {l : Filter ι}
    {q : VertexEdgeMarkedRootedGraphClass X Y} :
    Filter.Tendsto qs l (nhds q) ↔ VertexEdgeMarkedRootedGraphClass.TendstoLocally qs l q := by
  rw [Metric.tendsto_nhds]; constructor
  · intro h k ε hε
    let δ : ℝ := min ε 1; have hδ : 0 < δ := lt_min hε zero_lt_one
    filter_upwards [h _ (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)) hδ)] with i hi
    exact VertexEdgeMarkedRootedGraphClass.approxBallIso_of_dist_lt hε hi
  · intro hloc ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let δ : ℝ := min (ε / 2) 1; have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
    filter_upwards [hloc (N + 1) δ hδ] with i hi
    have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
    have hdisc : (qs i).veBallDiscrepancy q (N + 1) ≤ ε / 2 :=
      hi.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith [VertexEdgeMarkedRootedGraphClass.dist_le_of_veBallDiscrepancy_le hdisc]

/-- Continuous maps `fX : X → X'` and `fY : Y → Y'` induce continuous mark pushforwards
`mapMarks fX fY` on `VertexEdgeMarkedRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedRootedGraphClass.continuous_mapMarks
    {X : Type u} {Y : Type w} {X' : Type u'} {Y' : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {fX : X → X'} {fY : Y → Y'} (hfX : Continuous fX) (hfY : Continuous fY) :
    Continuous (VertexEdgeMarkedRootedGraphClass.mapMarks fX fY) := by
  rw [continuous_iff_continuousAt]
  intro q; induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    rw [ContinuousAt, VertexEdgeMarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally]
    intro k ε hε
    obtain ⟨δ, hδ_pos, hmap⟩ :=
      exists_delta_biBallDiscrepancy_mapMarks_lt hfX hfY G o o x y k hε
    filter_upwards [(VertexEdgeMarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp
      Filter.tendsto_id) k δ hδ_pos] with q' hq'
    dsimp only [id] at hq'
    induction q' using VertexEdgeMarkedRootedGraphClass.ind with | _ V' G' hconn' o' x' y' =>
      rw [VertexEdgeMarkedRootedGraphClass.mapMarks_mk,
        VertexEdgeMarkedRootedGraphClass.mapMarks_mk,
        VertexEdgeMarkedRootedGraphClass.ApproxBallIso, veBallDiscrepancy_mk_eq]
      rw [VertexEdgeMarkedRootedGraphClass.ApproxBallIso, veBallDiscrepancy_mk_eq] at hq'
      exact ⟨hε, hmap hq'.2⟩

/-- Continuous mark pushforwards `mapMarks fX fY` are Borel measurable. -/
theorem VertexEdgeMarkedRootedGraphClass.measurable_mapMarks
    {X : Type u} {Y : Type w} {X' : Type u'} {Y' : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {fX : X → X'} {fY : Y → Y'} (hfX : Continuous fX) (hfY : Continuous fY) :
    Measurable (VertexEdgeMarkedRootedGraphClass.mapMarks fX fY) :=
  (VertexEdgeMarkedRootedGraphClass.continuous_mapMarks hfX hfY).measurable

/-- Forgetting edge marks is continuous from `VertexEdgeMarkedRootedGraphClass X Y` to
`MarkedRootedGraphClass X`. -/
theorem VertexEdgeMarkedRootedGraphClass.continuous_forgetEdgeMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Continuous (VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks (X := X) (Y := Y)) := by
  rw [continuous_iff_continuousAt]
  intro q; induction q using VertexEdgeMarkedRootedGraphClass.ind with | _ V G hconn o x y =>
    rw [ContinuousAt, MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally,
      MarkedRootedGraphClass.tendstoLocally_def]
    intro k ε hε
    filter_upwards [(VertexEdgeMarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp
      Filter.tendsto_id) k ε hε] with q' hq'
    dsimp only [id] at hq'
    induction q' using VertexEdgeMarkedRootedGraphClass.ind with | _ V' G' hconn' o' x' y' =>
      rw [VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk,
        VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk,
        MarkedRootedGraphClass.approxBallIso_mk_iff]
      obtain ⟨φ, hr, hdv, _⟩ :=
        (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff hε).mp hq'
      exact ⟨φ, hr, fun v ↦ (hdv v).trans_le (min_le_left _ _)⟩

/-- Forgetting edge marks is Borel measurable. -/
theorem VertexEdgeMarkedRootedGraphClass.measurable_forgetEdgeMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Measurable (VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks (X := X) (Y := Y)) :=
  VertexEdgeMarkedRootedGraphClass.continuous_forgetEdgeMarks.measurable

/-- Canonical isometry equivalence between `VertexEdgeMarkedRootedGraphClass X Unit` and
`MarkedRootedGraphClass X`. -/
noncomputable def VertexEdgeMarkedRootedGraphClass.isometryEquivMarkedRooted {X : Type u}
    [PseudoMetricSpace X] :
    VertexEdgeMarkedRootedGraphClass X Unit ≃ᵢ MarkedRootedGraphClass X where
  toFun := VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks
  invFun := VertexEdgeMarkedRootedGraphClass.ofMarkedRooted
  left_inv := VertexEdgeMarkedRootedGraphClass.ofMarkedRooted_forgetEdgeMarks
  right_inv := VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_ofMarkedRooted
  isometry_toFun q₁ q₂ := by
    rw [edist_dist, edist_dist]; congr 1
    induction q₁ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ x₁ y₁ =>
      induction q₂ using VertexEdgeMarkedRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ x₂ y₂ =>
        rw [VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk,
          VertexEdgeMarkedRootedGraphClass.forgetEdgeMarks_mk,
          MarkedRootedGraphClass.dist_eq_tsum, VertexEdgeMarkedRootedGraphClass.dist_eq_tsum]
        refine tsum_congr fun k ↦ congrArg ((2 : ℝ)⁻¹ ^ (k + 1) * ·) ?_
        let m := k + 1
        let mq₁ := MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁
        let mq₂ := MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂
        let vq₁ := VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁
        let vq₂ := VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂
        refine le_antisymm ?_ ?_
        · by_cases hm1 : vq₁.veBallDiscrepancy vq₂ m = 1
          · rw [hm1]; exact mq₁.ballDiscrepancy_le_one mq₂ m
          · have hlt := lt_of_le_of_ne (vq₁.veBallDiscrepancy_le_one vq₂ m) hm1
            refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
            let c : ℝ := min (vq₁.veBallDiscrepancy vq₂ m + δ) 1
            have hc0 : 0 < c := lt_min
              (add_pos_of_nonneg_of_pos (vq₁.veBallDiscrepancy_nonneg vq₂ m) hδ) zero_lt_one
            have hc1 : c ≤ 1 := min_le_right _ _
            have hvc : vq₁.veBallDiscrepancy vq₂ m < min c 1 := by
              rw [min_eq_left hc1]; exact lt_min (lt_add_of_pos_right _ hδ) hlt
            obtain ⟨φ, hr, hv, _⟩ :=
              (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff hc0).mp ⟨hc0, hvc⟩
            exact (((mq₁.ballDiscrepancy_lt_iff mq₂ m hc1).mpr
              ((MarkedRootedGraphClass.approxBallIso_mk_iff).mpr
                ⟨φ, hr, fun v ↦ (hv v).trans_le (min_le_left _ _)⟩)).le).trans
              (min_le_left _ _)
        · by_cases hm1 : mq₁.ballDiscrepancy mq₂ m = 1
          · rw [hm1]; exact vq₁.veBallDiscrepancy_le_one vq₂ m
          · have hlt := lt_of_le_of_ne (mq₁.ballDiscrepancy_le_one mq₂ m) hm1
            refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
            let c : ℝ := min (mq₁.ballDiscrepancy mq₂ m + δ) 1
            have hc0 : 0 < c := lt_min
              (add_pos_of_nonneg_of_pos (mq₁.ballDiscrepancy_nonneg mq₂ m) hδ) zero_lt_one
            have hc1 : c ≤ 1 := min_le_right _ _
            obtain ⟨φ, hr, hv⟩ := (MarkedRootedGraphClass.approxBallIso_mk_iff).mp
              ((mq₁.ballDiscrepancy_lt_iff mq₂ m hc1).mp (lt_min (lt_add_of_pos_right _ hδ) hlt))
            have hc' : min c 1 = c := min_eq_left hc1
            have hvq := (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff
              (h₁ := h₁) (h₂ := h₂) (o₁ := o₁) (x₁ := x₁) (y₁ := y₁)
              (o₂ := o₂) (x₂ := x₂) (y₂ := y₂) hc0).mpr
              ⟨φ, hr, fun v ↦ hc'.symm ▸ hv v, fun u v hadj ↦ by
                rw [dist_eq_zero.mpr (Subsingleton.elim _ _), hc']; exact hc0⟩
            exact (hvq.2.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)

/-- Embedding `MarkedRootedGraphClass X` into `VertexEdgeMarkedRootedGraphClass X Unit` is
continuous. -/
theorem VertexEdgeMarkedRootedGraphClass.continuous_ofMarkedRooted {X : Type u}
    [PseudoMetricSpace X] :
    Continuous (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
  VertexEdgeMarkedRootedGraphClass.isometryEquivMarkedRooted.symm.continuous

/-- Embedding `MarkedRootedGraphClass X` into `VertexEdgeMarkedRootedGraphClass X Unit` is
Borel measurable. -/
theorem VertexEdgeMarkedRootedGraphClass.measurable_ofMarkedRooted {X : Type u}
    [PseudoMetricSpace X] :
    Measurable (@VertexEdgeMarkedRootedGraphClass.ofMarkedRooted X) :=
  VertexEdgeMarkedRootedGraphClass.continuous_ofMarkedRooted.measurable

end VertexEdgeMarkedRooted

end SimpleGraph

end
