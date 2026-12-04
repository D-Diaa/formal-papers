module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.BiRootedBall
public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.EdgeMarkedGraph

/-!
# Doubly-Rooted Vertex-Edge-Marked Locally Finite Graphs and Local Metrization

Constructs the isomorphism-class space `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass X Y` of
connected, locally finite simple graphs equipped with two ordered root vertices, vertex marks in
`X : Type u`, and undirected edge marks in `Y : Type w` (along with vertex-marked and unmarked
specializations `MarkedBiRootedGraphClass X` and `CountableBiRootedGraphClass`), defines root
swapping (`swapRoots`), single-root projections (`firstRoot`, `secondRoot`), mark pushforwards
(`mapMarks`), and edge-mark forgetting (`forgetEdgeMarks`), equips the space with the doubly-rooted
Benjamini–Schramm–Lacker local pseudometric (and metric when `X` and `Y` are metric spaces) and
Borel $\sigma$-algebra, proves that `swapRoots` is a Borel-measurable isometry, characterizes open
sets via approximate doubly-rooted ball isomorphisms `ApproxBiBallIso`, and establishes continuity
and Borel measurability of `firstRoot`, `secondRoot`, `mapMarks`, and `forgetEdgeMarks` under
standard Lean axioms.

## Main declarations

* `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass`,
  `SimpleGraph.MarkedBiRootedGraphClass`,
  `SimpleGraph.CountableBiRootedGraphClass`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mk`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.ofSym2`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.ofSym2_def`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.exists_nat_rep`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.ind`,
  `SimpleGraph.MarkedBiRootedGraphClass.mk`,
  `SimpleGraph.CountableBiRootedGraphClass.mk`.
* `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.swapRoots`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.swapRoots_swapRoots`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.firstRoot`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.secondRoot`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.secondRoot_mk`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mapMarks`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mapMarks_mk`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mapMarks_id`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mapMarks_comp`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks_mk`.
* `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy_nonneg`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy_le_one`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy_mono`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.localDist`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.localDist_def`,
  `SimpleGraph.instPseudoMetricSpaceVertexEdgeMarkedBiRootedGraphClass`,
  `SimpleGraph.instMeasurableSpaceVertexEdgeMarkedBiRootedGraphClass`,
  `SimpleGraph.instBorelSpaceVertexEdgeMarkedBiRootedGraphClass`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.dist_eq_tsum`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.mul_biBallDiscrepancy_le_dist`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.dist_le_of_biBallDiscrepancy_le`,
  `SimpleGraph.instMetricSpaceVertexEdgeMarkedBiRootedGraphClass`.
* `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.isometry_swapRoots`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.measurable_swapRoots`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.ApproxBiBallIso`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_of_dist_lt`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.isOpen_iff_forall_exists_approxBiBallIso`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.continuous_firstRoot`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.measurable_firstRoot`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.continuous_secondRoot`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.measurable_secondRoot`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.continuous_mapMarks`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.measurable_mapMarks`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.continuous_forgetEdgeMarks`,
  `SimpleGraph.VertexEdgeMarkedBiRootedGraphClass.measurable_forgetEdgeMarks`.
-/

public section

universe u u' v v₁ v₂ w w' z

namespace SimpleGraph

/-! ### 1. Small Canonical Representative and Quotient Carrier -/

section VertexEdgeMarkedBiRooted

private structure SmallBiRootedVEGraph (X : Type u) (Y : Type w) : Type (max u w) where
  carrier : Set ℕ
  root₁ : carrier
  root₂ : carrier
  graph : SimpleGraph carrier
  locallyFinite : graph.LocallyFinite
  connected : graph.Connected
  vMark : carrier → X
  eMark : graph.edgeSet → Y

attribute [local instance] SmallBiRootedVEGraph.locallyFinite

private noncomputable def smallBiNatCarrier {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : Set ℕ :=
  Set.range (let _ : Countable V := hconn.countable_of_locallyFinite
    Classical.choose (exists_injective_nat V))

private noncomputable def smallBiNatEquiv {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : V ≃ smallBiNatCarrier hconn :=
  let _ : Countable V := hconn.countable_of_locallyFinite
  Equiv.ofInjective _ (Classical.choose_spec (exists_injective_nat V))

private def transportBiGraphIso {V : Type v} {W : Type w} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by simp

private noncomputable def toSmallBiRootedVEGraph {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) : SmallBiRootedVEGraph X Y :=
  let e := smallBiNatEquiv hconn
  let φ := transportBiGraphIso G e
  { carrier := smallBiNatCarrier hconn, root₁ := e o₁, root₂ := e o₂, graph := G.comap e.symm,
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

private noncomputable def toSmallBiRootedVEGraphIso {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) : G ≃g (toSmallBiRootedVEGraph G hconn o₁ o₂ x y).graph :=
  transportBiGraphIso G (smallBiNatEquiv hconn)

private lemma toSmallBiRootedVEGraphIso_root₁ {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y o₁ =
      (toSmallBiRootedVEGraph G hconn o₁ o₂ x y).root₁ := rfl

private lemma toSmallBiRootedVEGraphIso_root₂ {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y o₂ =
      (toSmallBiRootedVEGraph G hconn o₁ o₂ x y).root₂ := rfl

private lemma toSmallBiRootedVEGraphIso_vMark {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) (v : V) :
    (toSmallBiRootedVEGraph G hconn o₁ o₂ x y).vMark
      (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y v) = x v :=
  congrArg x ((smallBiNatEquiv hconn).symm_apply_apply v)

private lemma toSmallBiRootedVEGraphIso_eMark {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) (ed : G.edgeSet) :
    (toSmallBiRootedVEGraph G hconn o₁ o₂ x y).eMark
      (isoMapEdge (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y) ed) = y ed :=
  congrArg y (isoMapEdge_symm_apply (transportBiGraphIso G (smallBiNatEquiv hconn)) ed)

private def SmallBiRootedVEGraph.biRootedSetoid (X : Type u) (Y : Type w) :
    Setoid (SmallBiRootedVEGraph X Y) where
  r R₁ R₂ := ∃ φ : R₁.graph ≃g R₂.graph, φ R₁.root₁ = R₂.root₁ ∧ φ R₁.root₂ = R₂.root₂ ∧
    (∀ v : R₁.carrier, R₂.vMark (φ v) = R₁.vMark v) ∧
    ∀ e : R₁.graph.edgeSet, R₂.eMark (isoMapEdge φ e) = R₁.eMark e
  iseqv :=
    ⟨fun _ ↦ ⟨Iso.refl, rfl, rfl, fun _ ↦ rfl, fun e ↦ by rw [isoMapEdge_id]⟩,
     fun ⟨φ, h1, h2, hv, he⟩ ↦ ⟨φ.symm, (RelIso.symm_apply_eq φ).mpr h1.symm,
       (RelIso.symm_apply_eq φ).mpr h2.symm,
       fun w ↦ by have h := hv (φ.symm w); rw [RelIso.apply_symm_apply] at h; exact h.symm,
       fun e ↦ by
         have h := he (isoMapEdge φ.symm e); rw [isoMapEdge_apply_symm] at h; exact h.symm⟩,
     fun ⟨φ₁, h1a, h2a, hva, hea⟩ ⟨φ₂, h1b, h2b, hvb, heb⟩ ↦ ⟨φ₁.trans φ₂,
       by change φ₂ (φ₁ _) = _; rw [h1a, h1b], by change φ₂ (φ₁ _) = _; rw [h2a, h2b],
       fun v ↦ by rw [RelIso.trans_apply, hvb, hva],
       fun e ↦ by rw [isoMapEdge_trans, heb, hea]⟩⟩

/-- Isomorphism classes of connected, locally finite simple graphs equipped with two ordered root
vertices, vertex marks in `X : Type u`, and undirected edge marks in `Y : Type w`. -/
def VertexEdgeMarkedBiRootedGraphClass (X : Type u) (Y : Type w) : Type (max u w) :=
  Quotient (SmallBiRootedVEGraph.biRootedSetoid X Y)

/-- Isomorphism classes of doubly-rooted connected locally finite graphs carrying only vertex
marks in `X : Type u`. -/
abbrev MarkedBiRootedGraphClass (X : Type u) : Type u :=
  VertexEdgeMarkedBiRootedGraphClass X Unit

/-- Isomorphism classes of unmarked doubly-rooted connected locally finite graphs. -/
abbrev CountableBiRootedGraphClass : Type :=
  VertexEdgeMarkedBiRootedGraphClass Unit Unit

/-- Constructs the doubly-rooted mark-preserving isomorphism class of a connected locally finite
graph `G` with ordered roots `o₁ o₂ : V`, vertex marks `x : V → X`, and edge marks
`y : G.edgeSet → Y`. -/
noncomputable def VertexEdgeMarkedBiRootedGraphClass.mk {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) : VertexEdgeMarkedBiRootedGraphClass X Y :=
  Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X Y) (toSmallBiRootedVEGraph G hconn o₁ o₂ x y)

/-- Constructs a `VertexEdgeMarkedBiRootedGraphClass X Y` from edge marks on `Sym2 V`. -/
noncomputable def VertexEdgeMarkedBiRootedGraphClass.ofSym2 {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : Sym2 V → Y) : VertexEdgeMarkedBiRootedGraphClass X Y :=
  VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x (fun e ↦ y e.1)

/-- Definitional unfolding of `VertexEdgeMarkedBiRootedGraphClass.ofSym2`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.ofSym2_def {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : Sym2 V → Y) :
    VertexEdgeMarkedBiRootedGraphClass.ofSym2 G hconn o₁ o₂ x y =
      VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x (fun e ↦ y e.1) := by rfl

/-- Characterization of equality in `VertexEdgeMarkedBiRootedGraphClass X Y` via doubly-rooted
mark-preserving graph isomorphisms. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff {X : Type u} {Y : Type w}
    {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ v₁ : V₁}
    {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ v₂ : V₂}
    {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y} :
    VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v₁ x₁ y₁ =
        VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v₂ x₂ y₂ ↔
      ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ φ v₁ = v₂ ∧ (∀ u, x₂ (φ u) = x₁ u) ∧
        ∀ a b (h : G₁.Adj a b), y₂ ⟨s(φ a, φ b), φ.map_rel_iff.mpr h⟩ = y₁ ⟨s(a, b), h⟩ := by
  change Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X Y) _ =
      Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X Y) _ ↔ _
  rw [Quotient.eq]
  let e₁ := toSmallBiRootedVEGraphIso G₁ h₁ o₁ v₁ x₁ y₁
  let e₂ := toSmallBiRootedVEGraphIso G₂ h₂ o₂ v₂ x₂ y₂
  have hr₁a := toSmallBiRootedVEGraphIso_root₁ G₁ h₁ o₁ v₁ x₁ y₁
  have hr₁b := toSmallBiRootedVEGraphIso_root₂ G₁ h₁ o₁ v₁ x₁ y₁
  have hr₂a := toSmallBiRootedVEGraphIso_root₁ G₂ h₂ o₂ v₂ x₂ y₂
  have hr₂b := toSmallBiRootedVEGraphIso_root₂ G₂ h₂ o₂ v₂ x₂ y₂
  have hv₁ := toSmallBiRootedVEGraphIso_vMark G₁ h₁ o₁ v₁ x₁ y₁
  have hv₂ := toSmallBiRootedVEGraphIso_vMark G₂ h₂ o₂ v₂ x₂ y₂
  have he₁ := toSmallBiRootedVEGraphIso_eMark G₁ h₁ o₁ v₁ x₁ y₁
  have he₂ := toSmallBiRootedVEGraphIso_eMark G₂ h₂ o₂ v₂ x₂ y₂
  refine ⟨fun ⟨ψ, h1, h2, hv, he⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm, ?_, ?_, fun u ↦ ?_, ?_⟩,
    fun ⟨φ, h1, h2, hv, he⟩ ↦ ?_⟩
  · change e₂.symm (ψ (e₁ o₁)) = o₂; rw [hr₁a, h1, ← hr₂a, RelIso.symm_apply_apply]
  · change e₂.symm (ψ (e₁ v₁)) = v₂; rw [hr₁b, h2, ← hr₂b, RelIso.symm_apply_apply]
  · have hm := hv₂ (e₂.symm (ψ (e₁ u))); rw [RelIso.apply_symm_apply] at hm
    exact hm.symm.trans ((hv (e₁ u)).trans (hv₁ u))
  · refine (forall_isoMapEdge_eq_iff _ y₁ y₂).mp fun ed ↦ ?_
    rw [isoMapEdge_trans, isoMapEdge_trans]
    have hm := he₂ (isoMapEdge e₂.symm (isoMapEdge ψ (isoMapEdge e₁ ed)))
    rw [isoMapEdge_apply_symm] at hm
    exact hm.symm.trans ((he (isoMapEdge e₁ ed)).trans (he₁ ed))
  · have he' := (forall_isoMapEdge_eq_iff φ y₁ y₂).mpr he
    refine ⟨(e₁.symm.trans φ).trans e₂, ?_, ?_, fun u ↦ ?_, fun ed ↦ ?_⟩
    · change e₂ (φ (e₁.symm _)) = _; rw [← hr₁a, RelIso.symm_apply_apply, h1, hr₂a]
    · change e₂ (φ (e₁.symm _)) = _; rw [← hr₁b, RelIso.symm_apply_apply, h2, hr₂b]
    · have hm := hv₁ (e₁.symm u); rw [RelIso.apply_symm_apply] at hm
      exact (hv₂ (φ (e₁.symm u))).trans ((hv (e₁.symm u)).trans hm.symm)
    · rw [isoMapEdge_trans, isoMapEdge_trans]
      have hm := he₁ (isoMapEdge e₁.symm ed); rw [isoMapEdge_apply_symm] at hm
      exact (he₂ _).trans ((he' _).trans hm.symm)

private lemma smallVEBiRooted_toClass_eq_mk {X : Type u} {Y : Type w}
    (R : SmallBiRootedVEGraph X Y) :
    Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X Y) R =
      VertexEdgeMarkedBiRootedGraphClass.mk R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark :=
  Quotient.sound ⟨toSmallBiRootedVEGraphIso R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark,
    toSmallBiRootedVEGraphIso_root₁ R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark,
    toSmallBiRootedVEGraphIso_root₂ R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark,
    toSmallBiRootedVEGraphIso_vMark R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark,
    toSmallBiRootedVEGraphIso_eMark R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark⟩

/-- Every doubly-rooted graph class admits a representative supported on a subset of `ℕ`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.exists_nat_rep {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) :
    ∃ (S : Set ℕ) (G : SimpleGraph S) (hLF : G.LocallyFinite) (hconn : G.Connected)
      (o₁ o₂ : S) (x : S → X) (y : G.edgeSet → Y),
      (let _ : G.LocallyFinite := hLF;
        VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y) = q := by
  obtain ⟨R, rfl⟩ := Quotient.exists_rep q
  exact ⟨R.carrier, R.graph, R.locallyFinite, R.connected, R.root₁, R.root₂, R.vMark, R.eMark,
    (smallVEBiRooted_toClass_eq_mk R).symm⟩

/-- Induction principle for `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.ind {X : Type u} {Y : Type w}
    {motive : VertexEdgeMarkedBiRootedGraphClass X Y → Prop}
    (hmk : ∀ (V : Type) [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
      (hconn : G.Connected) (o₁ o₂ : V) (x : V → X) (y : G.edgeSet → Y),
      motive (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y))
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : motive q := by
  refine Quotient.ind (fun R ↦ ?_) q
  rw [smallVEBiRooted_toClass_eq_mk R]
  have : Countable R.carrier := Subtype.countable
  exact hmk R.carrier R.graph R.connected R.root₁ R.root₂ R.vMark R.eMark

/-- Constructs a `MarkedBiRootedGraphClass X` (doubly-rooted with vertex marks only). -/
noncomputable def MarkedBiRootedGraphClass.mk {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V) (x : V → X) :
    MarkedBiRootedGraphClass X :=
  VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x (fun _ ↦ ())

/-- Definitional unfolding of `MarkedBiRootedGraphClass.mk`. -/
@[simp]
theorem MarkedBiRootedGraphClass.mk_def {X : Type u} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V) (x : V → X) :
    MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x =
      VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x (fun _ ↦ ()) := by
  rfl

/-- Constructs an unmarked `CountableBiRootedGraphClass`. -/
noncomputable def CountableBiRootedGraphClass.mk {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V) :
    CountableBiRootedGraphClass :=
  VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ (fun _ ↦ ()) (fun _ ↦ ())

/-- Definitional unfolding of `CountableBiRootedGraphClass.mk`. -/
@[simp]
theorem CountableBiRootedGraphClass.mk_def {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V) :
    CountableBiRootedGraphClass.mk G hconn o₁ o₂ =
      VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ (fun _ ↦ ()) (fun _ ↦ ()) := by
  rfl

/-! ### 2. Root Swapping, Single-Root Projections, and Mark Pushforwards -/

/-- Swaps the two distinguished roots `(o₁, o₂) ↦ (o₂, o₁)` of a doubly-rooted graph class. -/
def VertexEdgeMarkedBiRootedGraphClass.swapRoots {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : VertexEdgeMarkedBiRootedGraphClass X Y :=
  Quotient.lift (s := SmallBiRootedVEGraph.biRootedSetoid X Y)
    (fun R ↦ Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X Y)
      { R with root₁ := R.root₂, root₂ := R.root₁ })
    (fun _ _ ⟨φ, h1, h2, hv, he⟩ ↦ Quotient.sound ⟨φ, h2, h1, hv, he⟩) q

/-- Evaluation of `VertexEdgeMarkedBiRootedGraphClass.swapRoots` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y).swapRoots =
      VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₂ o₁ x y := by
  let R := toSmallBiRootedVEGraph G hconn o₁ o₂ x y
  let R' : SmallBiRootedVEGraph X Y := { R with root₁ := R.root₂, root₂ := R.root₁ }
  change Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X Y) R' =
    VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₂ o₁ x y
  rw [smallVEBiRooted_toClass_eq_mk R']
  let φ := (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y).symm
  exact VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr
    ⟨φ, (congrArg φ (toSmallBiRootedVEGraphIso_root₂ G hconn o₁ o₂ x y).symm).trans
        (RelIso.symm_apply_apply _ o₂),
      (congrArg φ (toSmallBiRootedVEGraphIso_root₁ G hconn o₁ o₂ x y).symm).trans
        (RelIso.symm_apply_apply _ o₁),
      fun v ↦ by
        have hv := toSmallBiRootedVEGraphIso_vMark G hconn o₁ o₂ x y (φ v)
        change R.vMark (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y (φ v)) = _ at hv
        rw [RelIso.apply_symm_apply] at hv; exact hv.symm,
      fun a b hab ↦ by
        have he := toSmallBiRootedVEGraphIso_eMark G hconn o₁ o₂ x y
          (isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩)
        change R.eMark (isoMapEdge (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y)
          (isoMapEdge φ _)) = _ at he
        rw [isoMapEdge_apply_symm] at he
        have hcoe : (⟨s(φ a, φ b), φ.map_rel_iff.mpr hab⟩ : G.edgeSet) =
            isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩ :=
          Subtype.ext (by rw [isoMapEdge_coe]; rfl)
        exact (congrArg y hcoe).trans he.symm⟩

/-- `swapRoots` is an involution. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.swapRoots_swapRoots {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : q.swapRoots.swapRoots = q := by
  induction q using VertexEdgeMarkedBiRootedGraphClass.ind with | _ => simp

/-- Projects a doubly-rooted graph class onto the singly-rooted graph class rooted at its first
root. -/
noncomputable def VertexEdgeMarkedBiRootedGraphClass.firstRoot {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : VertexEdgeMarkedRootedGraphClass X Y :=
  Quotient.lift (s := SmallBiRootedVEGraph.biRootedSetoid X Y)
    (fun R ↦ VertexEdgeMarkedRootedGraphClass.mk R.graph R.connected R.root₁ R.vMark R.eMark)
    (fun R₁ R₂ ⟨φ, h1, _, hv, he⟩ ↦ VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
      ⟨φ, h1, hv, (forall_isoMapEdge_eq_iff φ R₁.eMark R₂.eMark).mp he⟩) q

/-- Evaluation of `VertexEdgeMarkedBiRootedGraphClass.firstRoot` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y).firstRoot =
      VertexEdgeMarkedRootedGraphClass.mk G hconn o₁ x y := by
  let R := toSmallBiRootedVEGraph G hconn o₁ o₂ x y
  let φ := (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y).symm
  have hr : φ R.root₁ = o₁ :=
    (congrArg φ (toSmallBiRootedVEGraphIso_root₁ G hconn o₁ o₂ x y).symm).trans
      (RelIso.symm_apply_apply _ o₁)
  exact VertexEdgeMarkedRootedGraphClass.mk_eq_iff.mpr
    ⟨φ, hr, fun u ↦ by
      have h := toSmallBiRootedVEGraphIso_vMark G hconn o₁ o₂ x y (φ u)
      change R.vMark (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y (φ u)) = _ at h
      rw [RelIso.apply_symm_apply] at h; exact h.symm, fun a b hab ↦ by
      have h := toSmallBiRootedVEGraphIso_eMark G hconn o₁ o₂ x y
        (isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩)
      change R.eMark (isoMapEdge (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y)
        (isoMapEdge φ _)) = _ at h
      rw [isoMapEdge_apply_symm] at h
      have hcoe : (⟨s(φ a, φ b), φ.map_rel_iff.mpr hab⟩ : G.edgeSet) =
          isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩ :=
        Subtype.ext (by rw [isoMapEdge_coe]; rfl)
      exact (congrArg y hcoe).trans h.symm⟩

/-- Projects a doubly-rooted graph class onto the singly-rooted graph class rooted at its second
root. -/
noncomputable def VertexEdgeMarkedBiRootedGraphClass.secondRoot {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : VertexEdgeMarkedRootedGraphClass X Y :=
  q.swapRoots.firstRoot

/-- Evaluation of `VertexEdgeMarkedBiRootedGraphClass.secondRoot` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.secondRoot_mk {X : Type u} {Y : Type w} {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y).secondRoot =
      VertexEdgeMarkedRootedGraphClass.mk G hconn o₂ x y := by
  rw [VertexEdgeMarkedBiRootedGraphClass.secondRoot,
    VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk,
    VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk]

/-- Functorial pushforward of vertex and edge marks on `VertexEdgeMarkedBiRootedGraphClass`. -/
def VertexEdgeMarkedBiRootedGraphClass.mapMarks {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} (fX : X → X') (fY : Y → Y')
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : VertexEdgeMarkedBiRootedGraphClass X' Y' :=
  Quotient.lift (s := SmallBiRootedVEGraph.biRootedSetoid X Y)
    (fun R ↦ Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X' Y')
      { R with vMark := fX ∘ R.vMark, eMark := fY ∘ R.eMark })
    (fun _ _ ⟨φ, h1, h2, hv, he⟩ ↦
      Quotient.sound ⟨φ, h1, h2, fun v ↦ congrArg fX (hv v), fun e ↦ congrArg fY (he e)⟩) q

/-- Evaluation of `VertexEdgeMarkedBiRootedGraphClass.mapMarks` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.mapMarks_mk {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} {V : Type v} (fX : X → X') (fY : Y → Y')
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y).mapMarks fX fY =
      VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ (fX ∘ x) (fY ∘ y) := by
  let R := toSmallBiRootedVEGraph G hconn o₁ o₂ x y
  let R' : SmallBiRootedVEGraph X' Y' := { R with vMark := fX ∘ R.vMark, eMark := fY ∘ R.eMark }
  change Quotient.mk (SmallBiRootedVEGraph.biRootedSetoid X' Y') R' =
    VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ (fX ∘ x) (fY ∘ y)
  rw [smallVEBiRooted_toClass_eq_mk R']
  let φ := (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y).symm
  exact VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr
    ⟨φ, (congrArg φ (toSmallBiRootedVEGraphIso_root₁ G hconn o₁ o₂ x y).symm).trans
        (RelIso.symm_apply_apply _ o₁),
      (congrArg φ (toSmallBiRootedVEGraphIso_root₂ G hconn o₁ o₂ x y).symm).trans
        (RelIso.symm_apply_apply _ o₂),
      fun v ↦ congrArg fX (by
        have hv := toSmallBiRootedVEGraphIso_vMark G hconn o₁ o₂ x y (φ v)
        change R.vMark (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y (φ v)) = _ at hv
        rw [RelIso.apply_symm_apply] at hv; exact hv.symm),
      fun a b hab ↦ congrArg fY (by
        have he := toSmallBiRootedVEGraphIso_eMark G hconn o₁ o₂ x y
          (isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩)
        change R.eMark (isoMapEdge (toSmallBiRootedVEGraphIso G hconn o₁ o₂ x y)
          (isoMapEdge φ _)) = _ at he
        rw [isoMapEdge_apply_symm] at he
        have hcoe : (⟨s(φ a, φ b), φ.map_rel_iff.mpr hab⟩ : G.edgeSet) =
            isoMapEdge φ ⟨s(a, b), R.graph.mem_edgeSet.mpr hab⟩ :=
          Subtype.ext (by rw [isoMapEdge_coe]; rfl)
        exact (congrArg y hcoe).trans he.symm)⟩

/-- Identity mark maps act trivially under `VertexEdgeMarkedBiRootedGraphClass.mapMarks`. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.mapMarks_id {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : q.mapMarks id id = q := by
  induction q using VertexEdgeMarkedBiRootedGraphClass.ind with | _ => simp

/-- Functoriality of `VertexEdgeMarkedBiRootedGraphClass.mapMarks` under composition. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.mapMarks_comp {X : Type u} {Y : Type w}
    {X' : Type u'} {Y' : Type w'} {X'' : Type z} {Y'' : Type v}
    (gX : X' → X'') (gY : Y' → Y'') (fX : X → X') (fY : Y → Y')
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) :
    (q.mapMarks fX fY).mapMarks gX gY = q.mapMarks (gX ∘ fX) (gY ∘ fY) := by
  induction q using VertexEdgeMarkedBiRootedGraphClass.ind with | _ => simp [Function.comp_assoc]

/-- Forgets edge marks on `VertexEdgeMarkedBiRootedGraphClass X Y`, yielding
`MarkedBiRootedGraphClass X`. -/
def VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks {X : Type u} {Y : Type w}
    (q : VertexEdgeMarkedBiRootedGraphClass X Y) : MarkedBiRootedGraphClass X :=
  q.mapMarks id (fun _ ↦ ())

/-- Evaluation of `VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks` on `mk`. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks_mk {X : Type u} {Y : Type w}
    {V : Type v} (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o₁ o₂ : V)
    (x : V → X) (y : G.edgeSet → Y) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G hconn o₁ o₂ x y).forgetEdgeMarks =
      MarkedBiRootedGraphClass.mk G hconn o₁ o₂ x := by
  simp [VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks, MarkedBiRootedGraphClass.mk,
    Function.comp_def]

/-! ### 3. Local Pseudometric, Metric, and Borel Measurable Space Structure -/

/-- Truncated radius-`k` doubly-rooted discrepancy on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
noncomputable def VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) (k : ℕ) : ℝ :=
  Quotient.lift₂ (s₁ := SmallBiRootedVEGraph.biRootedSetoid X Y)
    (s₂ := SmallBiRootedVEGraph.biRootedSetoid X Y)
    (fun R₁ R₂ ↦ _root_.SimpleGraph.biBallDiscrepancy R₁.graph R₁.root₁ R₁.root₂ R₁.vMark R₁.eMark
      R₂.graph R₂.root₁ R₂.root₂ R₂.vMark R₂.eMark k)
    (fun _ _ _ _ ⟨φ₁, h1a, h2a, hv₁, he₁⟩ ⟨φ₂, h1b, h2b, hv₂, he₂⟩ ↦
      biBallDiscrepancy_congr φ₁ h1a h2a hv₁ he₁ φ₂ h1b h2b hv₂ he₂ k) q₁ q₂

private lemma biBallDiscrepancy_mk_eq {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ v₁ : V₁)
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ v₂ : V₂)
    (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) (k : ℕ) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v₁ x₁ y₁).biBallDiscrepancy
        (VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v₂ x₂ y₂) k =
      _root_.SimpleGraph.biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k :=
  (biBallDiscrepancy_congr (toSmallBiRootedVEGraphIso G₁ h₁ o₁ v₁ x₁ y₁)
    (toSmallBiRootedVEGraphIso_root₁ G₁ h₁ o₁ v₁ x₁ y₁)
    (toSmallBiRootedVEGraphIso_root₂ G₁ h₁ o₁ v₁ x₁ y₁)
    (toSmallBiRootedVEGraphIso_vMark G₁ h₁ o₁ v₁ x₁ y₁)
    (toSmallBiRootedVEGraphIso_eMark G₁ h₁ o₁ v₁ x₁ y₁)
    (toSmallBiRootedVEGraphIso G₂ h₂ o₂ v₂ x₂ y₂)
    (toSmallBiRootedVEGraphIso_root₁ G₂ h₂ o₂ v₂ x₂ y₂)
    (toSmallBiRootedVEGraphIso_root₂ G₂ h₂ o₂ v₂ x₂ y₂)
    (toSmallBiRootedVEGraphIso_vMark G₂ h₂ o₂ v₂ x₂ y₂)
    (toSmallBiRootedVEGraphIso_eMark G₂ h₂ o₂ v₂ x₂ y₂) k).symm

/-- Radius-`k` doubly-rooted discrepancy is nonnegative. -/
theorem VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy_nonneg {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) (k : ℕ) : 0 ≤ q₁.biBallDiscrepancy q₂ k := by
  induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
      rw [biBallDiscrepancy_mk_eq]
      exact _root_.SimpleGraph.biBallDiscrepancy_nonneg G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k

/-- Radius-`k` doubly-rooted discrepancy is bounded above by `1`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy_le_one {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) (k : ℕ) : q₁.biBallDiscrepancy q₂ k ≤ 1 := by
  induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
      rw [biBallDiscrepancy_mk_eq]
      exact _root_.SimpleGraph.biBallDiscrepancy_le_one G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ k

/-- Radius-`k` doubly-rooted discrepancy is monotone in `k`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.biBallDiscrepancy_mono {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) {k n : ℕ} (hkn : k ≤ n) :
    q₁.biBallDiscrepancy q₂ k ≤ q₁.biBallDiscrepancy q₂ n := by
  induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
      rw [biBallDiscrepancy_mk_eq, biBallDiscrepancy_mk_eq]
      exact _root_.SimpleGraph.biBallDiscrepancy_mono G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ hkn

private lemma summable_biBallDiscrepancy {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * q₁.biBallDiscrepancy q₂ (k + 1) :=
  summable_discrepancy_series (q₁.biBallDiscrepancy_nonneg q₂) (q₁.biBallDiscrepancy_le_one q₂)

/-- Benjamini–Schramm–Lacker local distance on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
noncomputable def VertexEdgeMarkedBiRootedGraphClass.localDist {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.biBallDiscrepancy q₂ (k + 1)

/-- Definitional unfolding of `VertexEdgeMarkedBiRootedGraphClass.localDist`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.localDist_def {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) :
    q₁.localDist q₂ = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.biBallDiscrepancy q₂ (k + 1) := by rfl

/-- Pseudometric space structure on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
noncomputable instance instPseudoMetricSpaceVertexEdgeMarkedBiRootedGraphClass
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    PseudoMetricSpace (VertexEdgeMarkedBiRootedGraphClass X Y) where
  dist := VertexEdgeMarkedBiRootedGraphClass.localDist
  dist_self q := by
    have h0 : ∀ k : ℕ, q.biBallDiscrepancy q (k + 1) = 0 := fun k ↦ by
      induction q using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V G hc o v x y =>
        rw [biBallDiscrepancy_mk_eq]; exact biBallDiscrepancy_self G o v x y _
    simp [VertexEdgeMarkedBiRootedGraphClass.localDist_def, h0]
  dist_comm q₁ q₂ := by
    have hs : ∀ k : ℕ, q₁.biBallDiscrepancy q₂ (k + 1) = q₂.biBallDiscrepancy q₁ (k + 1) :=
      fun k ↦ by
        induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
          induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with
          | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
            rw [biBallDiscrepancy_mk_eq, biBallDiscrepancy_mk_eq]
            exact biBallDiscrepancy_symm G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (k + 1)
    simp [VertexEdgeMarkedBiRootedGraphClass.localDist_def, hs]
  dist_triangle q₁ q₂ q₃ := by
    simp only [VertexEdgeMarkedBiRootedGraphClass.localDist_def]
    rw [← (summable_biBallDiscrepancy q₁ q₂).tsum_add (summable_biBallDiscrepancy q₂ q₃)]
    refine (summable_biBallDiscrepancy q₁ q₃).tsum_le_tsum (fun k ↦ ?_)
      ((summable_biBallDiscrepancy q₁ q₂).add (summable_biBallDiscrepancy q₂ q₃))
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
      induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
        induction q₃ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₃ G₃ h₃ o₃ v₃ x₃ y₃ =>
          simp only [biBallDiscrepancy_mk_eq]
          exact biBallDiscrepancy_triangle G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ G₃ o₃ v₃ x₃ y₃ (k + 1)

/-- Canonical Borel measurable space structure on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
noncomputable instance instMeasurableSpaceVertexEdgeMarkedBiRootedGraphClass
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    MeasurableSpace (VertexEdgeMarkedBiRootedGraphClass X Y) :=
  borel (VertexEdgeMarkedBiRootedGraphClass X Y)

/-- `VertexEdgeMarkedBiRootedGraphClass X Y` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceVertexEdgeMarkedBiRootedGraphClass
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    BorelSpace (VertexEdgeMarkedBiRootedGraphClass X Y) := ⟨rfl⟩

/-- Explicit series formula for `dist` on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.dist_eq_tsum {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) :
    Dist.dist q₁ q₂ = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.biBallDiscrepancy q₂ (k + 1) := by rfl

/-- Single-term lower bound on `dist` for `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.mul_biBallDiscrepancy_le_dist {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ (k + 1) * q₁.biBallDiscrepancy q₂ (k + 1) ≤ Dist.dist q₁ q₂ :=
  (summable_biBallDiscrepancy q₁ q₂).le_tsum k fun _ _ ↦
    mul_nonneg (by positivity) (q₁.biBallDiscrepancy_nonneg q₂ _)

/-- Upper bound on `dist` on `VertexEdgeMarkedBiRootedGraphClass X Y` from a radius-`(N + 1)`
discrepancy bound. -/
theorem VertexEdgeMarkedBiRootedGraphClass.dist_le_of_biBallDiscrepancy_le
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y} {N : ℕ} {ε : ℝ}
    (hN : q₁.biBallDiscrepancy q₂ (N + 1) ≤ ε) : Dist.dist q₁ q₂ ≤ ε + (2 : ℝ)⁻¹ ^ (N + 1) :=
  dist_le_of_discrepancy_series_le (q₁.biBallDiscrepancy_nonneg q₂) (q₁.biBallDiscrepancy_le_one q₂)
    (fun h ↦ q₁.biBallDiscrepancy_mono q₂ h) hN

/-- Metric space structure on `VertexEdgeMarkedBiRootedGraphClass X Y` when `X` and `Y` are metric
spaces. -/
noncomputable instance instMetricSpaceVertexEdgeMarkedBiRootedGraphClass
    {X : Type u} {Y : Type w} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (VertexEdgeMarkedBiRootedGraphClass X Y) where
  eq_of_dist_eq_zero {q₁ q₂} h := by
    induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
      induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
        rw [VertexEdgeMarkedBiRootedGraphClass.dist_eq_tsum] at h
        have hsum : Summable fun k : ℕ ↦
            (2 : ℝ)⁻¹ ^ (k + 1) *
              biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (k + 1) := by
          simpa only [← biBallDiscrepancy_mk_eq G₁ h₁ o₁ v₁ x₁ y₁ G₂ h₂ o₂ v₂ x₂ y₂] using
            summable_biBallDiscrepancy (VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v₁ x₁ y₁)
              (VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v₂ x₂ y₂)
        have hz : ∑' k : ℕ,
            (2 : ℝ)⁻¹ ^ (k + 1) *
              biBallDiscrepancy G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (k + 1) = 0 := by
          simpa only [← biBallDiscrepancy_mk_eq G₁ h₁ o₁ v₁ x₁ y₁ G₂ h₂ o₂ v₂ x₂ y₂] using h
        obtain ⟨ψ, ho, hv, hx, he⟩ :=
          eq_of_tsum_biBallDiscrepancy_eq_zero h₁ o₁ v₁ x₁ y₁ h₂ o₂ v₂ x₂ y₂ hsum hz
        exact VertexEdgeMarkedBiRootedGraphClass.mk_eq_iff.mpr
          ⟨ψ, ho, hv, hx, (forall_isoMapEdge_eq_iff ψ y₁ y₂).mp he⟩

/-! ### 4. Isometry of `swapRoots`, Neighborhood Basis, and Continuity of Canonical Maps -/

/-- Root-swapping `swapRoots` is an isometry of `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.isometry_swapRoots {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Isometry (VertexEdgeMarkedBiRootedGraphClass.swapRoots (X := X) (Y := Y)) := by
  refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
  induction q₁ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₁ G₁ h₁ o₁ v₁ x₁ y₁ =>
    induction q₂ using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V₂ G₂ h₂ o₂ v₂ x₂ y₂ =>
      simp only [VertexEdgeMarkedBiRootedGraphClass.swapRoots_mk,
        VertexEdgeMarkedBiRootedGraphClass.dist_eq_tsum, biBallDiscrepancy_mk_eq]
      refine tsum_congr fun k ↦ congrArg ((2 : ℝ)⁻¹ ^ (k + 1) * ·) ?_
      exact le_antisymm (biBallDiscrepancy_swap_le G₁ o₁ v₁ x₁ y₁ G₂ o₂ v₂ x₂ y₂ (k + 1))
        (biBallDiscrepancy_swap_le G₁ v₁ o₁ x₁ y₁ G₂ v₂ o₂ x₂ y₂ (k + 1))

/-- Root-swapping `swapRoots` is Borel measurable. -/
theorem VertexEdgeMarkedBiRootedGraphClass.measurable_swapRoots {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Measurable (VertexEdgeMarkedBiRootedGraphClass.swapRoots (X := X) (Y := Y)) :=
  VertexEdgeMarkedBiRootedGraphClass.isometry_swapRoots.continuous.measurable

/-- Predicate asserting that `q₁` and `q₂` admit a doubly-rooted `k`-ball isomorphism whose
vertex-mark and edge-mark discrepancies on `biBallSet` are strictly less than `ε`. -/
def VertexEdgeMarkedBiRootedGraphClass.ApproxBiBallIso {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y) (k : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ q₁.biBallDiscrepancy q₂ k < min ε 1

/-- Characterization of `ApproxBiBallIso` on representatives via doubly-rooted `k`-ball
isomorphisms. -/
@[simp]
theorem VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ v₁ : V₁}
    {x₁ : V₁ → X} {y₁ : G₁.edgeSet → Y}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ v₂ : V₂}
    {x₂ : V₂ → X} {y₂ : G₂.edgeSet → Y} {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v₁ x₁ y₁).ApproxBiBallIso
        (VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v₂ x₂ y₂) k ε ↔
      ∃ φ : G₁.induce (G₁.biBallSet o₁ v₁ k) ≃g G₂.induce (G₂.biBallSet o₂ v₂ k),
        φ ⟨o₁, mem_biBallSet_iff.mpr (Or.inl (G₁.self_mem_metricBall o₁ k))⟩ =
          ⟨o₂, mem_biBallSet_iff.mpr (Or.inl (G₂.self_mem_metricBall o₂ k))⟩ ∧
        φ ⟨v₁, mem_biBallSet_iff.mpr (Or.inr (G₁.self_mem_metricBall v₁ k))⟩ =
          ⟨v₂, mem_biBallSet_iff.mpr (Or.inr (G₂.self_mem_metricBall v₂ k))⟩ ∧
        (∀ u : G₁.biBallSet o₁ v₁ k, Dist.dist (x₁ u.1) (x₂ (φ u).1) < min ε 1) ∧
        ∀ a b (hadj : (G₁.induce (G₁.biBallSet o₁ v₁ k)).Adj a b),
          Dist.dist (y₁ ⟨s(a.1, b.1), hadj⟩)
            (y₂ ⟨s((φ a).1, (φ b).1), φ.map_rel_iff.mpr hadj⟩) < min ε 1 := by
  rw [VertexEdgeMarkedBiRootedGraphClass.ApproxBiBallIso, biBallDiscrepancy_mk_eq,
    and_iff_right hε, biBallDiscrepancy_lt_iff (lt_min hε zero_lt_one) (min_le_right _ _)]
  constructor
  · rintro ⟨φ, hdv, hde⟩
    refine ⟨φ.1, φ.2.1, φ.2.2, hdv, fun a b hadj ↦ ?_⟩
    have h := hde ⟨s(a, b), (G₁.induce _).mem_edgeSet.mpr hadj⟩
    have he1 : induceEdge ⟨s(a, b), (G₁.induce _).mem_edgeSet.mpr hadj⟩ =
        ⟨s(a.1, b.1), hadj⟩ := Subtype.ext (by rw [induceEdge_coe]; rfl)
    have he2 : induceEdge (isoMapEdge φ.1 ⟨s(a, b), (G₁.induce _).mem_edgeSet.mpr hadj⟩) =
        ⟨s((φ.1 a).1, (φ.1 b).1), φ.1.map_rel_iff.mpr hadj⟩ :=
      Subtype.ext (by rw [induceEdge_coe, isoMapEdge_coe]; rfl)
    rwa [he1, he2] at h
  · rintro ⟨φ, h1, h2, hdv, hde⟩
    refine ⟨⟨φ, h1, h2⟩, hdv, fun e ↦ ?_⟩
    obtain ⟨ev, he⟩ := e
    induction ev using Sym2.ind with
    | _ a b =>
      have hadj : (G₁.induce (G₁.biBallSet o₁ v₁ k)).Adj a b :=
        (G₁.induce _).mem_edgeSet.mp he
      have he1 : induceEdge ⟨s(a, b), he⟩ = ⟨s(a.1, b.1), hadj⟩ :=
        Subtype.ext (by rw [induceEdge_coe]; rfl)
      have he2 : induceEdge (isoMapEdge φ ⟨s(a, b), he⟩) =
          ⟨s((φ a).1, (φ b).1), φ.map_rel_iff.mpr hadj⟩ :=
        Subtype.ext (by rw [induceEdge_coe, isoMapEdge_coe]; rfl)
      rw [he1, he2]
      exact hde a b hadj

/-- Metric closeness `dist q₁ q₂ < 2⁻¹ ^ (k + 1) * min ε 1` implies
`q₁.ApproxBiBallIso q₂ k ε`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_of_dist_lt {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {q₁ q₂ : VertexEdgeMarkedBiRootedGraphClass X Y} {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hdist : Dist.dist q₁ q₂ < (2 : ℝ)⁻¹ ^ (k + 1) * min ε 1) : q₁.ApproxBiBallIso q₂ k ε := by
  have hlt_k1 : q₁.biBallDiscrepancy q₂ (k + 1) < min ε 1 :=
    (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))).mp
      ((q₁.mul_biBallDiscrepancy_le_dist q₂ k).trans_lt hdist)
  exact ⟨hε, (q₁.biBallDiscrepancy_mono q₂ (Nat.le_succ k)).trans_lt hlt_k1⟩

/-- Neighborhood basis characterization of open sets in `VertexEdgeMarkedBiRootedGraphClass X Y`
in terms of approximate doubly-rooted ball isomorphisms `ApproxBiBallIso`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.isOpen_iff_forall_exists_approxBiBallIso
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {U : Set (VertexEdgeMarkedBiRootedGraphClass X Y)} :
    IsOpen U ↔ ∀ q ∈ U, ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ q', q'.ApproxBiBallIso q k ε → q' ∈ U := by
  rw [Metric.isOpen_iff]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨r, hr0, hrU⟩ := h q hq
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hr0) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let ε := min (r / 2) 1
    refine ⟨N + 1, ε, lt_min (half_pos hr0) zero_lt_one, fun q' hq' ↦ hrU ?_⟩
    have hdisc : q'.biBallDiscrepancy q (N + 1) ≤ r / 2 :=
      hq'.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [Metric.mem_ball]
    have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
    linarith [VertexEdgeMarkedBiRootedGraphClass.dist_le_of_biBallDiscrepancy_le hdisc]
  · obtain ⟨k, ε, hε, hU⟩ := h q hq
    refine ⟨(2 : ℝ)⁻¹ ^ (k + 1) * min ε 1, mul_pos (by positivity) (lt_min hε zero_lt_one),
      fun q' hq' ↦ hU q' (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_of_dist_lt
        hε (Metric.mem_ball.mp hq'))⟩

private lemma biRooted_restrict_firstRoot {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ v₁ : V₁)
    (x₁ : V₁ → X) (y₁ : G₁.edgeSet → Y)
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ v₂ : V₂)
    (x₂ : V₂ → X) (y₂ : G₂.edgeSet → Y) {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : (VertexEdgeMarkedBiRootedGraphClass.mk G₁ h₁ o₁ v₁ x₁ y₁).ApproxBiBallIso
      (VertexEdgeMarkedBiRootedGraphClass.mk G₂ h₂ o₂ v₂ x₂ y₂) k ε) :
    (VertexEdgeMarkedRootedGraphClass.mk G₁ h₁ o₁ x₁ y₁).ApproxBallIso
      (VertexEdgeMarkedRootedGraphClass.mk G₂ h₂ o₂ x₂ y₂) k ε := by
  obtain ⟨φ, h1, _, hdv, hde⟩ :=
    (VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_mk_iff hε).mp h
  have h1a : G₁.metricBall o₁ k ⊆ G₁.biBallSet o₁ v₁ k :=
    G₁.metricBall_subset_biBallSet_left o₁ v₁ k
  have h2a : G₂.metricBall o₂ k ⊆ G₂.biBallSet o₂ v₂ k :=
    G₂.metricBall_subset_biBallSet_left o₂ v₂ k
  have hmap₁ : ∀ u : G₁.metricBall o₁ k, (φ ⟨u.1, h1a u.2⟩).1 ∈ G₂.metricBall o₂ k := fun u ↦ by
    have hd := (edist_induce_le_iff_mem_metricBall h1a ⟨u.1, h1a u.2⟩).mpr u.2
    change (G₁.induce (G₁.biBallSet o₁ v₁ k)).edist _ _ ≤ k at hd
    rw [← φ.edist_eq, h1] at hd; exact (edist_induce_le_iff_mem_metricBall h2a _).mp hd
  have hmap₂ : ∀ w : G₂.metricBall o₂ k,
      (φ.symm ⟨w.1, h2a w.2⟩).1 ∈ G₁.metricBall o₁ k := fun w ↦ by
    have hd := (edist_induce_le_iff_mem_metricBall h2a ⟨w.1, h2a w.2⟩).mpr w.2
    change (G₂.induce (G₂.biBallSet o₂ v₂ k)).edist _ _ ≤ k at hd
    rw [← φ.symm.edist_eq, (RelIso.symm_apply_eq φ).mpr h1.symm] at hd
    exact (edist_induce_le_iff_mem_metricBall h1a _).mp hd
  let ψ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k) :=
    { toFun := fun u ↦ ⟨(φ ⟨u.1, h1a u.2⟩).1, hmap₁ u⟩
      invFun := fun w ↦ ⟨(φ.symm ⟨w.1, h2a w.2⟩).1, hmap₂ w⟩
      left_inv := fun u ↦ Subtype.ext <| by
        change (φ.symm ⟨(φ ⟨u.1, h1a u.2⟩).1, _⟩).1 = u.1
        rw [show (⟨(φ ⟨u.1, h1a u.2⟩).1, _⟩ : G₂.biBallSet o₂ v₂ k) = φ ⟨u.1, h1a u.2⟩ from
          Subtype.ext rfl, RelIso.symm_apply_apply],
      right_inv := fun w ↦ Subtype.ext <| by
        change (φ ⟨(φ.symm ⟨w.1, h2a w.2⟩).1, _⟩).1 = w.1
        rw [show (⟨(φ.symm ⟨w.1, h2a w.2⟩).1, _⟩ : G₁.biBallSet o₁ v₁ k) =
          φ.symm ⟨w.1, h2a w.2⟩ from Subtype.ext rfl, RelIso.apply_symm_apply],
      map_rel_iff' := @fun a b ↦ φ.map_rel_iff' (a := ⟨a.1, h1a a.2⟩) (b := ⟨b.1, h1a b.2⟩) }
  refine (VertexEdgeMarkedRootedGraphClass.approxBallIso_mk_iff hε).mpr
    ⟨ψ, Subtype.ext <| by change (φ ⟨o₁, _⟩).1 = o₂; exact congrArg Subtype.val h1,
      fun v ↦ hdv ⟨v.1, h1a v.2⟩, fun a b hadj ↦ hde ⟨a.1, h1a a.2⟩ ⟨b.1, h1a b.2⟩ hadj⟩

/-- Projecting a doubly-rooted graph class onto its first root is continuous. -/
theorem VertexEdgeMarkedBiRootedGraphClass.continuous_firstRoot {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Continuous (@VertexEdgeMarkedBiRootedGraphClass.firstRoot X Y) := by
  rw [continuous_iff_continuousAt]
  intro q; induction q using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V G hc o₁ o₂ x y =>
    rw [ContinuousAt, VertexEdgeMarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally,
      VertexEdgeMarkedRootedGraphClass.tendstoLocally_def]
    intro k ε hε
    filter_upwards [Metric.eventually_nhds_iff.mpr ⟨(2 : ℝ)⁻¹ ^ (k + 1) * min ε 1,
      mul_pos (by positivity) (lt_min hε zero_lt_one),
      fun _ hdist ↦ VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_of_dist_lt
        hε hdist⟩] with q' hq'
    induction q' using VertexEdgeMarkedBiRootedGraphClass.ind with
    | _ V' G' hc' o₁' o₂' x' y' =>
      rw [VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk,
        VertexEdgeMarkedBiRootedGraphClass.firstRoot_mk]
      exact biRooted_restrict_firstRoot hc' o₁' o₂' x' y' hc o₁ o₂ x y hε hq'

/-- Projecting a doubly-rooted graph class onto its first root is Borel measurable. -/
theorem VertexEdgeMarkedBiRootedGraphClass.measurable_firstRoot {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Measurable (@VertexEdgeMarkedBiRootedGraphClass.firstRoot X Y) :=
  VertexEdgeMarkedBiRootedGraphClass.continuous_firstRoot.measurable

/-- Projecting a doubly-rooted graph class onto its second root is continuous. -/
theorem VertexEdgeMarkedBiRootedGraphClass.continuous_secondRoot {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Continuous (@VertexEdgeMarkedBiRootedGraphClass.secondRoot X Y) :=
  VertexEdgeMarkedBiRootedGraphClass.continuous_firstRoot.comp
    VertexEdgeMarkedBiRootedGraphClass.isometry_swapRoots.continuous

/-- Projecting a doubly-rooted graph class onto its second root is Borel measurable. -/
theorem VertexEdgeMarkedBiRootedGraphClass.measurable_secondRoot {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Measurable (@VertexEdgeMarkedBiRootedGraphClass.secondRoot X Y) :=
  VertexEdgeMarkedBiRootedGraphClass.continuous_secondRoot.measurable

/-- Continuous maps `fX : X → X'` and `fY : Y → Y'` induce continuous mark pushforwards
`mapMarks fX fY` on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.continuous_mapMarks
    {X : Type u} {Y : Type w} {X' : Type u'} {Y' : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {fX : X → X'} {fY : Y → Y'} (hfX : Continuous fX) (hfY : Continuous fY) :
    Continuous (VertexEdgeMarkedBiRootedGraphClass.mapMarks fX fY) := by
  rw [continuous_iff_continuousAt]
  intro q; induction q using VertexEdgeMarkedBiRootedGraphClass.ind with | _ V G hc o₁ o₂ x y =>
    rw [ContinuousAt, Metric.tendsto_nhds]; intro η hη
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let k := N + 1
    obtain ⟨δ, hδ_pos, hmap⟩ :=
      exists_delta_biBallDiscrepancy_mapMarks_lt hfX hfY G o₁ o₂ x y k (half_pos hη)
    filter_upwards [Metric.eventually_nhds_iff.mpr ⟨(2 : ℝ)⁻¹ ^ (k + 1) * min δ 1,
      mul_pos (by positivity) (lt_min hδ_pos zero_lt_one), fun _ hdist ↦ hdist⟩] with q' hq'
    have happrox := VertexEdgeMarkedBiRootedGraphClass.approxBiBallIso_of_dist_lt hδ_pos hq'
    induction q' using VertexEdgeMarkedBiRootedGraphClass.ind with
    | _ V' G' hc' o₁' o₂' x' y' =>
      rw [VertexEdgeMarkedBiRootedGraphClass.ApproxBiBallIso, biBallDiscrepancy_mk_eq] at happrox
      have hdisc : ((VertexEdgeMarkedBiRootedGraphClass.mk G' hc' o₁' o₂' x' y').mapMarks fX
          fY).biBallDiscrepancy
          ((VertexEdgeMarkedBiRootedGraphClass.mk G hc o₁ o₂ x y).mapMarks fX fY) k ≤ η / 2 := by
        rw [VertexEdgeMarkedBiRootedGraphClass.mapMarks_mk,
          VertexEdgeMarkedBiRootedGraphClass.mapMarks_mk, biBallDiscrepancy_mk_eq]
        exact (hmap happrox.2).le.trans (min_le_left (η / 2) 1)
      have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ N :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
      linarith [VertexEdgeMarkedBiRootedGraphClass.dist_le_of_biBallDiscrepancy_le hdisc]

/-- Continuous mark pushforwards `mapMarks fX fY` are Borel measurable. -/
theorem VertexEdgeMarkedBiRootedGraphClass.measurable_mapMarks
    {X : Type u} {Y : Type w} {X' : Type u'} {Y' : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {fX : X → X'} {fY : Y → Y'} (hfX : Continuous fX) (hfY : Continuous fY) :
    Measurable (VertexEdgeMarkedBiRootedGraphClass.mapMarks fX fY) :=
  (VertexEdgeMarkedBiRootedGraphClass.continuous_mapMarks hfX hfY).measurable

/-- Forgetting edge marks is continuous on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.continuous_forgetEdgeMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Continuous (VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks (X := X) (Y := Y)) :=
  VertexEdgeMarkedBiRootedGraphClass.continuous_mapMarks continuous_id continuous_const

/-- Forgetting edge marks is Borel measurable on `VertexEdgeMarkedBiRootedGraphClass X Y`. -/
theorem VertexEdgeMarkedBiRootedGraphClass.measurable_forgetEdgeMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Measurable (VertexEdgeMarkedBiRootedGraphClass.forgetEdgeMarks (X := X) (Y := Y)) :=
  VertexEdgeMarkedBiRootedGraphClass.continuous_forgetEdgeMarks.measurable

end VertexEdgeMarkedBiRooted

end SimpleGraph

end
