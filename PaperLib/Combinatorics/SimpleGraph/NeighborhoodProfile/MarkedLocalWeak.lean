module

public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Marked Rooted Graphs, Neighborhood Metric, and Empirical Local-Weak Measures

Locally finite connected rooted simple graphs equipped with vertex marks in a type `M`,
root-and-mark-preserving graph isomorphisms, the quotient space of isomorphism classes
`PaperLib.SimpleGraph.MarkedRootedGraphClass`, component extraction from arbitrary simple graphs,
radius-`r` neighborhood isomorphisms, the Benjamini–Schramm–Aldous–Steele marked local-weak
metric and Borel measurable space when `[MetricSpace M]`, and empirical rooted neighborhood
probability measures on finite graphs.

## Main declarations

- `PaperLib.SimpleGraph.MarkedRootedGraph`, `PaperLib.SimpleGraph.MarkedRootedGraph.rootMark`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.isLocallyFinite`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.countable`.
- `PaperLib.SimpleGraph.MarkedRootedIso`, `PaperLib.SimpleGraph.MarkedRootedGraph.IsIso`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.isoSetoid`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.mk`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.ind`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.lift`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.exists_rep`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.rootMark`.
- `PaperLib.SimpleGraph.MarkedRootedGraphClass.ofComponent`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.ofComponent_mk`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.ofComponent_eq_of_iso`.
- `PaperLib.SimpleGraph.MarkedRootedGraph.closedBallSet`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.BallIso`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.BallIso`,
  `PaperLib.SimpleGraph.MarkedRootedGraphClass.ofComponent_ballIso`.
- `PaperLib.SimpleGraph.MarkedRootedGraph.ballApproxIso`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.ballDist`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.localWeakDist`,
  `PaperLib.SimpleGraph.instMetricSpaceMarkedRootedGraphClass`,
  `PaperLib.SimpleGraph.instMeasurableSpaceMarkedRootedGraphClass`,
  `PaperLib.SimpleGraph.instBorelSpaceMarkedRootedGraphClass`.
- `PaperLib.SimpleGraph.empiricalMarkedMeasure`,
  `PaperLib.SimpleGraph.coe_empiricalMarkedMeasure`,
  `PaperLib.SimpleGraph.empiricalMarkedMeasure_real_apply`,
  `PaperLib.SimpleGraph.empiricalMarkedMeasure_coe_apply`,
  `PaperLib.SimpleGraph.integral_empiricalMarkedMeasure`.
- `PaperLib.SimpleGraph.MarkedRootedGraph.exists_isIso_real_nontrivial`,
  `PaperLib.SimpleGraph.MarkedRootedGraph.exists_not_isIso_real_nontrivial`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped ENNReal

/-! ### Marked Rooted Locally Finite Connected Graphs -/

/-- A locally finite connected rooted simple graph on a `Type 0` vertex set equipped with vertex
marks in `M`. -/
structure MarkedRootedGraph (M : Type*) where
  /-- The underlying `Type 0` vertex set. -/
  V : Type
  /-- The simple graph structure on `V`. -/
  graph : SimpleGraph V
  /-- The distinguished root vertex. -/
  root : V
  /-- The vertex-marking function into `M`. -/
  mark : V → M
  /-- Connectedness of `graph`. -/
  connected : graph.Connected
  /-- Local finiteness of `graph`. -/
  locallyFinite : graph.LocallyFinite

namespace MarkedRootedGraph

/-- The mark at the distinguished root vertex of a `MarkedRootedGraph`. -/
@[expose] def rootMark {M : Type*} (H : MarkedRootedGraph M) : M := H.mark H.root

theorem rootMark_def {M : Type*} (H : MarkedRootedGraph M) : H.rootMark = H.mark H.root := rfl

/-- `Prop`-valued local finiteness of `H.graph`. -/
theorem isLocallyFinite {M : Type*} (H : MarkedRootedGraph M) : H.graph.IsLocallyFinite :=
  @IsLocallyFinite.of_locallyFinite H.V H.graph H.locallyFinite

/-- Countability of the vertex set of a `MarkedRootedGraph`. -/
theorem countable {M : Type*} (H : MarkedRootedGraph M) : Countable H.V :=
  H.connected.countable_of_isLocallyFinite H.isLocallyFinite

end MarkedRootedGraph

/-! ### Root-and-Mark-Preserving Isomorphisms and Quotient Classes -/

/-- A root-preserving and mark-preserving graph isomorphism between two `MarkedRootedGraph`s. -/
structure MarkedRootedIso {M : Type*} (H₁ H₂ : MarkedRootedGraph M) where
  /-- The underlying simple graph isomorphism. -/
  toIso : H₁.graph ≃g H₂.graph
  /-- The isomorphism sends `H₁.root` to `H₂.root`. -/
  map_root' : toIso H₁.root = H₂.root
  /-- The isomorphism preserves vertex marks. -/
  map_mark' : ∀ v : H₁.V, H₂.mark (toIso v) = H₁.mark v

namespace MarkedRootedIso
section Basic
variable {M : Type*}

/-- `FunLike` instance viewing a `MarkedRootedIso` as a function on vertex types. -/
instance instFunLike (H₁ H₂ : MarkedRootedGraph M) :
    FunLike (MarkedRootedIso H₁ H₂) H₁.V H₂.V where
  coe e := e.toIso
  coe_injective := by
    rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ h; have he : e₁ = e₂ := DFunLike.coe_injective h; subst he; rfl

@[ext] theorem ext {H₁ H₂ : MarkedRootedGraph M} {e₁ e₂ : MarkedRootedIso H₁ H₂}
    (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toIso {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) (v : H₁.V) :
    e.toIso v = e v := rfl

@[simp, grind =] theorem map_root {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) :
    e H₁.root = H₂.root := e.map_root'

@[simp, grind =] theorem map_mark {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂)
    (v : H₁.V) : H₂.mark (e v) = H₁.mark v := e.map_mark' v

@[simp] theorem map_adj_iff {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂)
    (u v : H₁.V) : H₂.graph.Adj (e u) (e v) ↔ H₁.graph.Adj u v := e.toIso.map_adj_iff

/-- Forget marks to obtain the underlying `PointedIso`. -/
@[expose] def toPointedIso {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) :
    PointedIso H₁.graph H₁.root H₂.graph H₂.root := ⟨e.toIso, e.map_root'⟩

@[simp, grind =] theorem toPointedIso_apply {H₁ H₂ : MarkedRootedGraph M}
    (e : MarkedRootedIso H₁ H₂) (v : H₁.V) : e.toPointedIso v = e v := rfl

/-- The identity marked rooted isomorphism on `H : MarkedRootedGraph M`. -/
@[expose] def refl (H : MarkedRootedGraph M) : MarkedRootedIso H H where
  toIso := (Iso.refl : H.graph ≃g H.graph); map_root' := rfl; map_mark' _ := rfl

@[simp, grind =] theorem refl_apply (H : MarkedRootedGraph M) (v : H.V) : refl H v = v := rfl

/-- The inverse of a marked rooted isomorphism. -/
@[expose] def symm {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) :
    MarkedRootedIso H₂ H₁ where
  toIso := e.toIso.symm
  map_root' := e.toIso.symm_apply_eq.mpr e.map_root'.symm
  map_mark' w := by
    have h := e.map_mark' (e.toIso.symm w); rw [e.toIso.apply_symm_apply] at h; exact h.symm

@[simp, grind =] theorem symm_apply_apply {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂)
    (v : H₁.V) : e.symm (e v) = v := e.toIso.symm_apply_apply v

@[simp, grind =] theorem apply_symm_apply {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂)
    (w : H₂.V) : e (e.symm w) = w := e.toIso.apply_symm_apply w

@[simp] theorem symm_symm {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) :
    e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of marked rooted isomorphisms. -/
@[expose] def trans {H₁ H₂ H₃ : MarkedRootedGraph M} (e₁ : MarkedRootedIso H₁ H₂)
    (e₂ : MarkedRootedIso H₂ H₃) : MarkedRootedIso H₁ H₃ where
  toIso := e₁.toIso.trans e₂.toIso
  map_root' := by change e₂.toIso (e₁.toIso H₁.root) = H₃.root; rw [e₁.map_root', e₂.map_root']
  map_mark' v := by change H₃.mark (e₂ (e₁ v)) = H₁.mark v; rw [e₂.map_mark, e₁.map_mark]

@[simp, grind =] theorem trans_apply {H₁ H₂ H₃ : MarkedRootedGraph M} (e₁ : MarkedRootedIso H₁ H₂)
    (e₂ : MarkedRootedIso H₂ H₃) (v : H₁.V) : (e₁.trans e₂) v = e₂ (e₁ v) := rfl

@[simp] theorem refl_trans {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) :
    (refl H₁).trans e = e := ext fun _ ↦ rfl

@[simp] theorem trans_refl {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) :
    e.trans (refl H₂) = e := ext fun _ ↦ rfl

end Basic
end MarkedRootedIso

namespace MarkedRootedGraph
section Iso
variable {M : Type*}

/-- Two `MarkedRootedGraph`s are isomorphic when `MarkedRootedIso H₁ H₂` is nonempty. -/
@[expose] def IsIso (H₁ H₂ : MarkedRootedGraph M) : Prop := Nonempty (MarkedRootedIso H₁ H₂)

theorem isIso_def (H₁ H₂ : MarkedRootedGraph M) :
    H₁.IsIso H₂ = Nonempty (MarkedRootedIso H₁ H₂) := rfl

theorem isIso_iff {H₁ H₂ : MarkedRootedGraph M} :
    H₁.IsIso H₂ ↔ Nonempty (MarkedRootedIso H₁ H₂) := Iff.rfl

/-- Lift an explicit marked rooted isomorphism to `MarkedRootedGraph.IsIso`. -/
theorem IsIso.of_iso {H₁ H₂ : MarkedRootedGraph M} (e : MarkedRootedIso H₁ H₂) : H₁.IsIso H₂ := ⟨e⟩

/-- Reflexivity of `MarkedRootedGraph.IsIso`. -/
@[refl] theorem IsIso.refl (H : MarkedRootedGraph M) : H.IsIso H := ⟨MarkedRootedIso.refl H⟩

/-- Symmetry of `MarkedRootedGraph.IsIso`. -/
@[symm] theorem IsIso.symm {H₁ H₂ : MarkedRootedGraph M} (h : H₁.IsIso H₂) : H₂.IsIso H₁ :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `MarkedRootedGraph.IsIso`. -/
@[trans] theorem IsIso.trans {H₁ H₂ H₃ : MarkedRootedGraph M} (h₁ : H₁.IsIso H₂)
    (h₂ : H₂.IsIso H₃) : H₁.IsIso H₃ := h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- `MarkedRootedGraph.IsIso` is an equivalence relation on `MarkedRootedGraph M`. -/
theorem IsIso.equivalence : Equivalence (IsIso (M := M)) :=
  ⟨IsIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Marked rooted isomorphism implies `IsPointedIso` of the underlying rooted graphs. -/
theorem IsIso.toPointedIso {H₁ H₂ : MarkedRootedGraph M} (h : H₁.IsIso H₂) :
    IsPointedIso H₁.graph H₁.root H₂.graph H₂.root := h.elim fun e ↦ ⟨e.toPointedIso⟩

/-- Isomorphic marked rooted graphs have equal root marks. -/
theorem IsIso.rootMark_eq {H₁ H₂ : MarkedRootedGraph M} (h : H₁.IsIso H₂) :
    H₁.rootMark = H₂.rootMark := by
  obtain ⟨e⟩ := h; rw [rootMark_def, rootMark_def, ← e.map_root, e.map_mark]

/-- Setoid of `MarkedRootedGraph M` under root-and-mark-preserving isomorphism. -/
@[expose] def isoSetoid : Setoid (MarkedRootedGraph M) := ⟨IsIso, IsIso.equivalence⟩

theorem isoSetoid_def : isoSetoid (M := M) = ⟨IsIso, IsIso.equivalence⟩ := rfl

@[simp, grind =] theorem isoSetoid_r_iff {H₁ H₂ : MarkedRootedGraph M} :
    isoSetoid.r H₁ H₂ ↔ H₁.IsIso H₂ := Iff.rfl

end Iso
end MarkedRootedGraph

/-- Isomorphism classes of locally finite connected rooted simple graphs with marks in `M`. -/
@[expose] def MarkedRootedGraphClass.{u} (M : Type u) : Type (max 1 u) :=
  Quotient (MarkedRootedGraph.isoSetoid (M := M))

namespace MarkedRootedGraphClass

section QuotientAPI
variable {M : Type*}

/-- Quotient map sending a `MarkedRootedGraph M` to its isomorphism class. -/
@[expose] def mk (H : MarkedRootedGraph M) : MarkedRootedGraphClass M :=
  Quotient.mk MarkedRootedGraph.isoSetoid H

theorem mk_def (H : MarkedRootedGraph M) : mk H = Quotient.mk MarkedRootedGraph.isoSetoid H := rfl

theorem mk_eq_iff {H₁ H₂ : MarkedRootedGraph M} : mk H₁ = mk H₂ ↔ H₁.IsIso H₂ :=
  Quotient.eq (r := MarkedRootedGraph.isoSetoid)

/-- Induction principle for `MarkedRootedGraphClass`. -/
theorem ind {p : MarkedRootedGraphClass M → Prop} (h : ∀ H : MarkedRootedGraph M, p (mk H))
    (q : MarkedRootedGraphClass M) : p q := Quotient.ind h q

/-- Lift an isomorphism-invariant function from `MarkedRootedGraph M` to
`MarkedRootedGraphClass M`. -/
@[expose] def lift {α : Sort*} (f : MarkedRootedGraph M → α)
    (hf : ∀ H₁ H₂, H₁.IsIso H₂ → f H₁ = f H₂) : MarkedRootedGraphClass M → α := Quotient.lift f hf

@[simp, grind =] theorem lift_mk {α : Sort*} (f : MarkedRootedGraph M → α)
    (hf : ∀ H₁ H₂, H₁.IsIso H₂ → f H₁ = f H₂) (H : MarkedRootedGraph M) :
    lift f hf (mk H) = f H := rfl

/-- Every isomorphism class has a representative `MarkedRootedGraph M`. -/
theorem exists_rep (q : MarkedRootedGraphClass M) : ∃ H : MarkedRootedGraph M, mk H = q :=
  Quotient.exists_rep q

/-- Extract the mark at the root vertex of a `MarkedRootedGraphClass M`. -/
@[expose] def rootMark : MarkedRootedGraphClass M → M :=
  lift MarkedRootedGraph.rootMark fun _ _ h ↦ h.rootMark_eq

theorem rootMark_def (q : MarkedRootedGraphClass M) :
    q.rootMark = lift MarkedRootedGraph.rootMark (fun _ _ h ↦ h.rootMark_eq) q := rfl

@[simp, grind =] theorem rootMark_mk (H : MarkedRootedGraph M) :
    (mk H).rootMark = H.rootMark := rfl

end QuotientAPI

/-! ### Component Extraction from Arbitrary Graphs -/

section Component
variable {M : Type*}

private noncomputable def componentRep {W : Type*} (G : SimpleGraph W) (o : W) (m : W → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) : MarkedRootedGraph M := by
  let C := G.connectedComponentMk o; let G_o := G.induce C.supp
  have hcnt : Countable C.supp := C.connected_toSimpleGraph.countable_of_isLocallyFinite
    (@IsLocallyFinite.of_locallyFinite C.supp G_o hlf)
  let f : C.supp → ℕ := (@exists_injective_nat C.supp hcnt).choose
  let e : C.supp ≃ Set.range f :=
    Equiv.ofInjective f (@exists_injective_nat C.supp hcnt).choose_spec
  let iso : G_o ≃g G_o.comap e.symm := ⟨e, fun {a b} ↦ by simp [comap_adj]⟩
  exact
    { V := Set.range f, graph := G_o.comap e.symm
      root := e ⟨o, ConnectedComponent.connectedComponentMk_mem⟩, mark := fun x ↦ m (e.symm x).1
      connected := by
        have _ : Nonempty (Set.range f) := ⟨e ⟨o, ConnectedComponent.connectedComponentMk_mem⟩⟩
        exact ⟨fun x y ↦ by
          simpa [iso] using (C.connected_toSimpleGraph (e.symm x) (e.symm y)).map iso.toHom⟩
      locallyFinite := fun x ↦ @Fintype.ofEquiv _ _ (hlf (e.symm x))
        { toFun := fun y ↦ ⟨e y.1, by
            change G_o.Adj (e.symm x) (e.symm (e y.1)); rw [e.symm_apply_apply]; exact y.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, y.2⟩
          left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) } }

private noncomputable def componentRepIso {W : Type*} (G : SimpleGraph W) (o : W) (m : W → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) :
    (G.induce (G.connectedComponentMk o).supp) ≃g (componentRep G o m hlf).graph := by
  let C := G.connectedComponentMk o; let G_o := G.induce C.supp
  have hcnt : Countable C.supp := C.connected_toSimpleGraph.countable_of_isLocallyFinite
    (@IsLocallyFinite.of_locallyFinite C.supp G_o hlf)
  let e : C.supp ≃ (componentRep G o m hlf).V :=
    Equiv.ofInjective _ (@exists_injective_nat C.supp hcnt).choose_spec
  exact ⟨e, fun {a b} ↦ by
    change G_o.Adj (e.symm (e a)) (e.symm (e b)) ↔ G_o.Adj a b
    rw [e.symm_apply_apply, e.symm_apply_apply]⟩

private lemma componentRepIso_root {W : Type*} (G : SimpleGraph W) (o : W) (m : W → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) :
    componentRepIso G o m hlf ⟨o, ConnectedComponent.connectedComponentMk_mem⟩ =
      (componentRep G o m hlf).root := rfl

private lemma componentRepIso_mark {W : Type*} (G : SimpleGraph W) (o : W) (m : W → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite)
    (u : (G.connectedComponentMk o).supp) :
    (componentRep G o m hlf).mark (componentRepIso G o m hlf u) = m u.1 := by
  let C := G.connectedComponentMk o
  have hcnt : Countable C.supp := C.connected_toSimpleGraph.countable_of_isLocallyFinite
    (@IsLocallyFinite.of_locallyFinite C.supp (G.induce C.supp) hlf)
  let e : C.supp ≃ (componentRep G o m hlf).V :=
    Equiv.ofInjective _ (@exists_injective_nat C.supp hcnt).choose_spec
  change m (e.symm (e u)).1 = m u.1; rw [e.symm_apply_apply]

/-- Extract the marked rooted isomorphism class of the connected component of `o` in an arbitrary
simple graph `G : SimpleGraph W` whenever that component is locally finite. -/
noncomputable def ofComponent {W : Type*} (G : SimpleGraph W) (o : W) (m : W → M)
    (hlf : (G.induce (G.connectedComponentMk o).supp).LocallyFinite) :
    MarkedRootedGraphClass M := mk (componentRep G o m hlf)

/-- On a connected locally finite graph in `Type 0`, `ofComponent` agrees with `mk`. -/
theorem ofComponent_mk {V : Type} (G : SimpleGraph V) (o : V) (m : V → M)
    (hconn : G.Connected) (hlf : G.LocallyFinite)
    (hlf' : (G.induce (G.connectedComponentMk o).supp).LocallyFinite := fun x ↦
      @Fintype.ofEquiv _ _ (hlf x.1)
        { toFun := fun y ↦ ⟨⟨y.1, ConnectedComponent.sound (hconn y.1 o)⟩, y.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }) :
    ofComponent G o m hlf' = mk ⟨V, G, o, m, hconn, hlf⟩ := by
  rw [ofComponent, mk_eq_iff, MarkedRootedGraph.isIso_iff]
  let eC : (G.induce (G.connectedComponentMk o).supp) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, ConnectedComponent.sound (hconn v o)⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine ⟨{ toIso := (componentRepIso G o m hlf').symm.trans eC
            map_root' := by
              change ((componentRepIso G o m hlf').symm (componentRep G o m hlf').root).1 = o
              rw [← componentRepIso_root G o m hlf', (componentRepIso G o m hlf').symm_apply_apply]
            map_mark' := fun x ↦ ?_ }⟩
  change m ((componentRepIso G o m hlf').symm x).1 = (componentRep G o m hlf').mark x
  have hm := componentRepIso_mark G o m hlf' ((componentRepIso G o m hlf').symm x)
  rw [(componentRepIso G o m hlf').apply_symm_apply] at hm; exact hm.symm

/-- `ofComponent` is invariant under mark-preserving graph isomorphisms. -/
theorem ofComponent_eq_of_iso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) {o₁ : W₁} {o₂ : W₂} (ho : φ o₁ = o₂)
    {m₁ : W₁ → M} {m₂ : W₂ → M} (hm : ∀ v, m₂ (φ v) = m₁ v)
    (hlf₁ : (G₁.induce (G₁.connectedComponentMk o₁).supp).LocallyFinite)
    (hlf₂ : (G₂.induce (G₂.connectedComponentMk o₂).supp).LocallyFinite) :
    ofComponent G₁ o₁ m₁ hlf₁ = ofComponent G₂ o₂ m₂ hlf₂ := by
  rw [ofComponent, ofComponent, mk_eq_iff, MarkedRootedGraph.isIso_iff]
  let eSupp : (G₁.induce (G₁.connectedComponentMk o₁).supp) ≃g
      (G₂.induce (G₂.connectedComponentMk o₂).supp) :=
    { toFun := fun u ↦ ⟨φ u.1, by
        rw [ConnectedComponent.mem_supp_iff, ← ho]
        exact ConnectedComponent.sound ((ConnectedComponent.exact u.2).map φ.toHom)⟩
      invFun := fun w ↦ ⟨φ.symm w.1, by
        rw [ConnectedComponent.mem_supp_iff, ← φ.symm_apply_apply o₁, congrArg φ.symm ho]
        exact ConnectedComponent.sound ((ConnectedComponent.exact w.2).map φ.symm.toHom)⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1)
      map_rel_iff' := φ.map_rel_iff }
  refine ⟨{ toIso := ((componentRepIso G₁ o₁ m₁ hlf₁).symm.trans eSupp).trans
              (componentRepIso G₂ o₂ m₂ hlf₂)
            map_root' := ?_, map_mark' := ?_ }⟩
  · change componentRepIso G₂ o₂ m₂ hlf₂
        (eSupp ((componentRepIso G₁ o₁ m₁ hlf₁).symm (componentRep G₁ o₁ m₁ hlf₁).root)) =
      (componentRep G₂ o₂ m₂ hlf₂).root
    rw [← componentRepIso_root G₁ o₁ m₁ hlf₁, (componentRepIso G₁ o₁ m₁ hlf₁).symm_apply_apply]
    have he : eSupp ⟨o₁, ConnectedComponent.connectedComponentMk_mem⟩ =
        ⟨o₂, ConnectedComponent.connectedComponentMk_mem⟩ := Subtype.ext ho
    rw [he, componentRepIso_root]
  · intro x
    change (componentRep G₂ o₂ m₂ hlf₂).mark
        (componentRepIso G₂ o₂ m₂ hlf₂ (eSupp ((componentRepIso G₁ o₁ m₁ hlf₁).symm x))) =
      (componentRep G₁ o₁ m₁ hlf₁).mark x
    rw [componentRepIso_mark]
    change m₂ (φ ((componentRepIso G₁ o₁ m₁ hlf₁).symm x).1) = (componentRep G₁ o₁ m₁ hlf₁).mark x
    rw [hm]
    have h1 := componentRepIso_mark G₁ o₁ m₁ hlf₁ ((componentRepIso G₁ o₁ m₁ hlf₁).symm x)
    rw [(componentRepIso G₁ o₁ m₁ hlf₁).apply_symm_apply] at h1; exact h1.symm

end Component
end MarkedRootedGraphClass

/-! ### Closed `r`-Ball Neighborhoods and Ball Isomorphism -/

namespace MarkedRootedGraph
section BallIso
variable {M : Type*}

/-- The closed radius-`r` ball around `H.root` in `H.graph`. -/
abbrev closedBallSet (H : MarkedRootedGraph M) (r : ℕ) : Set H.V :=
  H.graph.closedBallSet H.root r

theorem closedBallSet_def (H : MarkedRootedGraph M) (r : ℕ) :
    H.closedBallSet r = {v | H.graph.edist H.root v ≤ r} := rfl

theorem mem_closedBallSet {H : MarkedRootedGraph M} {r : ℕ} {v : H.V} :
    v ∈ H.closedBallSet r ↔ H.graph.edist H.root v ≤ r := Iff.rfl

theorem root_mem_closedBallSet (H : MarkedRootedGraph M) (r : ℕ) :
    H.root ∈ H.closedBallSet r := by simp [closedBallSet]

/-- Finiteness of `H.closedBallSet r`, guaranteed by `H.locallyFinite`. -/
theorem finite_closedBallSet (H : MarkedRootedGraph M) (r : ℕ) : (H.closedBallSet r).Finite :=
  H.isLocallyFinite.finite_closedBallSet H.root r

/-- Two `MarkedRootedGraph`s are `r`-ball isomorphic when their induced closed `r`-balls around the
roots admit a root-and-mark-preserving graph isomorphism. -/
@[expose] def BallIso (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) : Prop :=
  ∃ φ : (H₁.graph.induce (H₁.closedBallSet r)) ≃g (H₂.graph.induce (H₂.closedBallSet r)),
    φ ⟨H₁.root, H₁.root_mem_closedBallSet r⟩ = ⟨H₂.root, H₂.root_mem_closedBallSet r⟩ ∧
    ∀ v : H₁.closedBallSet r, H₂.mark (φ v).1 = H₁.mark v.1

theorem ballIso_def (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) :
    H₁.BallIso r H₂ =
      ∃ φ : (H₁.graph.induce (H₁.closedBallSet r)) ≃g (H₂.graph.induce (H₂.closedBallSet r)),
        φ ⟨H₁.root, H₁.root_mem_closedBallSet r⟩ = ⟨H₂.root, H₂.root_mem_closedBallSet r⟩ ∧
        ∀ v : H₁.closedBallSet r, H₂.mark (φ v).1 = H₁.mark v.1 := rfl

theorem ballIso_iff {r : ℕ} {H₁ H₂ : MarkedRootedGraph M} :
    H₁.BallIso r H₂ ↔
      ∃ φ : PointedIso (H₁.graph.closedBallGraph H₁.root r) (H₁.graph.closedBallRoot H₁.root r)
          (H₂.graph.closedBallGraph H₂.root r) (H₂.graph.closedBallRoot H₂.root r),
        ∀ v : H₁.closedBallSet r, H₂.mark (φ v).1 = H₁.mark v.1 :=
  ⟨fun ⟨φ, hroot, hmark⟩ ↦ ⟨⟨φ, hroot⟩, hmark⟩, fun ⟨φ, hmark⟩ ↦ ⟨φ.toIso, φ.map_root', hmark⟩⟩

/-- Reflexivity of `MarkedRootedGraph.BallIso`. -/
@[refl] theorem BallIso.refl (r : ℕ) (H : MarkedRootedGraph M) : H.BallIso r H :=
  ⟨(Iso.refl : (H.graph.induce (H.closedBallSet r)) ≃g (H.graph.induce (H.closedBallSet r))),
    rfl, fun _ ↦ rfl⟩

/-- Symmetry of `MarkedRootedGraph.BallIso`. -/
@[symm] theorem BallIso.symm {r : ℕ} {H₁ H₂ : MarkedRootedGraph M} (h : H₁.BallIso r H₂) :
    H₂.BallIso r H₁ := by
  obtain ⟨φ, hmark⟩ := ballIso_iff.mp h; refine ballIso_iff.mpr ⟨φ.symm, fun w ↦ ?_⟩
  have hm := hmark (φ.symm w); rw [φ.apply_symm_apply] at hm; exact hm.symm

/-- Transitivity of `MarkedRootedGraph.BallIso`. -/
@[trans] theorem BallIso.trans {r : ℕ} {H₁ H₂ H₃ : MarkedRootedGraph M}
    (h₁ : H₁.BallIso r H₂) (h₂ : H₂.BallIso r H₃) : H₁.BallIso r H₃ := by
  obtain ⟨φ₁, hm₁⟩ := ballIso_iff.mp h₁; obtain ⟨φ₂, hm₂⟩ := ballIso_iff.mp h₂
  refine ballIso_iff.mpr ⟨φ₁.trans φ₂, fun v ↦ ?_⟩
  change H₃.mark (φ₂ (φ₁ v)).1 = H₁.mark v.1; rw [hm₂, hm₁]

/-- Agreement of closed `r`-balls implies agreement of closed `k`-balls for all `k ≤ r`. -/
theorem BallIso.of_le {k r : ℕ} {H₁ H₂ : MarkedRootedGraph M} (h : H₁.BallIso r H₂) (hkr : k ≤ r) :
    H₁.BallIso k H₂ := by
  obtain ⟨φ, hmark⟩ := ballIso_iff.mp h
  let ψ := (nestedClosedBallPointedIso H₁.graph H₁.root hkr).symm.trans
    ((φ.restrictClosedBall k).trans (nestedClosedBallPointedIso H₂.graph H₂.root hkr))
  exact ballIso_iff.mpr ⟨ψ, fun v ↦ hmark ⟨v.1, closedBallSet_mono H₁.graph H₁.root hkr v.2⟩⟩

/-- Global marked rooted isomorphism implies `BallIso` at every radius `r`. -/
theorem IsIso.ballIso {H₁ H₂ : MarkedRootedGraph M} (h : H₁.IsIso H₂) (r : ℕ) :
    H₁.BallIso r H₂ := by
  obtain ⟨e⟩ := h
  exact ballIso_iff.mpr ⟨e.toPointedIso.restrictClosedBall r, fun v ↦ e.map_mark v.1⟩

end BallIso
end MarkedRootedGraph

namespace MarkedRootedGraphClass
section BallIso
variable {M : Type*}

/-- Lift `MarkedRootedGraph.BallIso r` to `MarkedRootedGraphClass M`. -/
@[expose] def BallIso (r : ℕ) : MarkedRootedGraphClass M → MarkedRootedGraphClass M → Prop :=
  Quotient.lift₂ (MarkedRootedGraph.BallIso r) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ (h₁.symm.ballIso r).trans (h.trans (h₂.ballIso r)),
      fun h ↦ (h₁.ballIso r).trans (h.trans (h₂.symm.ballIso r))⟩

theorem ballIso_def (r : ℕ) (q₁ q₂ : MarkedRootedGraphClass M) :
    q₁.BallIso r q₂ =
      Quotient.lift₂ (MarkedRootedGraph.BallIso r)
        (fun _ _ _ _ h₁ h₂ ↦
          propext ⟨fun h ↦ (h₁.symm.ballIso r).trans (h.trans (h₂.ballIso r)),
            fun h ↦ (h₁.ballIso r).trans (h.trans (h₂.symm.ballIso r))⟩) q₁ q₂ := rfl

@[simp, grind =] theorem ballIso_mk (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) :
    (mk H₁).BallIso r (mk H₂) ↔ H₁.BallIso r H₂ := Iff.rfl

/-- Reflexivity of `MarkedRootedGraphClass.BallIso`. -/
@[refl] theorem BallIso.refl (r : ℕ) (q : MarkedRootedGraphClass M) : q.BallIso r q :=
  ind (p := fun x ↦ x.BallIso r x) (MarkedRootedGraph.BallIso.refl r) q

/-- Symmetry of `MarkedRootedGraphClass.BallIso`. -/
@[symm] theorem BallIso.symm {r : ℕ} {q₁ q₂ : MarkedRootedGraphClass M} (h : q₁.BallIso r q₂) :
    q₂.BallIso r q₁ := by
  obtain ⟨H₁, rfl⟩ := exists_rep q₁; obtain ⟨H₂, rfl⟩ := exists_rep q₂
  exact ((ballIso_mk r H₁ H₂).mp h).symm

/-- Transitivity of `MarkedRootedGraphClass.BallIso`. -/
@[trans] theorem BallIso.trans {r : ℕ} {q₁ q₂ q₃ : MarkedRootedGraphClass M}
    (h₁ : q₁.BallIso r q₂) (h₂ : q₂.BallIso r q₃) : q₁.BallIso r q₃ := by
  obtain ⟨H₁, rfl⟩ := exists_rep q₁; obtain ⟨H₂, rfl⟩ := exists_rep q₂
  obtain ⟨H₃, rfl⟩ := exists_rep q₃
  exact ((ballIso_mk r H₁ H₂).mp h₁).trans ((ballIso_mk r H₂ H₃).mp h₂)

/-- Monotonicity of `MarkedRootedGraphClass.BallIso` in the radius. -/
theorem BallIso.of_le {k r : ℕ} {q₁ q₂ : MarkedRootedGraphClass M} (h : q₁.BallIso r q₂)
    (hkr : k ≤ r) : q₁.BallIso k q₂ := by
  obtain ⟨H₁, rfl⟩ := exists_rep q₁; obtain ⟨H₂, rfl⟩ := exists_rep q₂
  exact ((ballIso_mk r H₁ H₂).mp h).of_le hkr

private def liftWalkToInduce {W : Type*} {G : SimpleGraph W} {s : Set W} :
    ∀ {a b : W} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s),
      (G.induce s).Walk ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (induce_adj.mpr hadj) (liftWalkToInduce q fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

private lemma liftWalkToInduce_length {W : Type*} {G : SimpleGraph W} {s : Set W} {a b : W}
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s) :
    (liftWalkToInduce p hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)

private lemma edist_component_eq {W : Type*} (G : SimpleGraph W) (v : W)
    (u : (G.connectedComponentMk v).supp) :
    (G.induce (G.connectedComponentMk v).supp).edist
      ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ u = G.edist v u.1 := by
  classical
  let C := G.connectedComponentMk v
  refine le_antisymm ?_
    ((Embedding.induce C.supp).toHom.edist_le ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ u)
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by
    rw [← (ConnectedComponent.exact u.2.symm).coe_dist_eq_edist]; exact ENat.natCast_ne_top _)
  simpa [liftWalkToInduce_length, hp] using (liftWalkToInduce p fun w hw ↦
    ConnectedComponent.sound (p.takeUntil w hw).reachable.symm).edist_le

private lemma ofComponent_ballIso_single {W : Type*} (G : SimpleGraph W) (v : W) (m : W → M)
    (hlf : (G.induce (G.connectedComponentMk v).supp).LocallyFinite) (r : ℕ) :
    ∃ φ : ((componentRep G v m hlf).graph.induce ((componentRep G v m hlf).closedBallSet r)) ≃g
        (G.induce {w | G.edist v w ≤ r}),
      φ ⟨(componentRep G v m hlf).root, (componentRep G v m hlf).root_mem_closedBallSet r⟩ =
        ⟨v, by simp⟩ ∧ ∀ u, m (φ u).1 = (componentRep G v m hlf).mark u.1 := by
  let C := G.connectedComponentMk v; let G_v := G.induce C.supp
  let v' : C.supp := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  let e : PointedIso G_v v' (componentRep G v m hlf).graph (componentRep G v m hlf).root :=
    ⟨componentRepIso G v m hlf, componentRepIso_root G v m hlf⟩
  let eBall := (e.restrictClosedBall r).symm
  let eSub : (G_v.closedBallGraph v' r) ≃g (G.induce {w | G.edist v w ≤ r}) :=
    { toFun := fun u ↦ ⟨u.1.1, by
        have hu := u.2; rwa [SimpleGraph.mem_closedBallSet, edist_component_eq G v u.1] at hu⟩
      invFun := fun w ↦ ⟨⟨w.1, ConnectedComponent.sound
          (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) w.2)).symm⟩,
        by rw [SimpleGraph.mem_closedBallSet, edist_component_eq]; exact w.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl, map_rel_iff' := Iff.rfl }
  refine ⟨eBall.toIso.trans eSub, Subtype.ext ?_, fun u ↦ ?_⟩
  · change (eBall ((componentRep G v m hlf).graph.closedBallRoot
      (componentRep G v m hlf).root r)).1.1 = v
    rw [eBall.map_root]; rfl
  · change m (eBall u).1.1 = (componentRep G v m hlf).mark u.1
    have hm := componentRepIso_mark G v m hlf (eBall u).1
    have happ : componentRepIso G v m hlf (eBall u).1 = u.1 := by
      have h1 : (eBall u).1 = e.symm u.1 := PointedIso.restrictClosedBall_symm_apply_val e r u
      change e (eBall u).1 = u.1; rw [h1, e.apply_symm_apply]
    rw [happ] at hm; exact hm.symm

/-- Two `ofComponent` classes have `BallIso r` if and only if the closed `r`-balls around `v₁` and
`v₂` in `G₁` and `G₂` admit a root-and-mark-preserving graph isomorphism. -/
theorem ofComponent_ballIso {W₁ W₂ : Type*} (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂)
    (v₁ : W₁) (v₂ : W₂) (m₁ : W₁ → M) (m₂ : W₂ → M)
    (hlf₁ : (G₁.induce (G₁.connectedComponentMk v₁).supp).LocallyFinite)
    (hlf₂ : (G₂.induce (G₂.connectedComponentMk v₂).supp).LocallyFinite) (r : ℕ) :
    (ofComponent G₁ v₁ m₁ hlf₁).BallIso r (ofComponent G₂ v₂ m₂ hlf₂) ↔
      ∃ φ : (G₁.induce {w | G₁.edist v₁ w ≤ r}) ≃g (G₂.induce {w | G₂.edist v₂ w ≤ r}),
        φ ⟨v₁, by simp⟩ = ⟨v₂, by simp⟩ ∧ ∀ w, m₂ (φ w).1 = m₁ w.1 := by
  rw [ofComponent, ofComponent, ballIso_mk]
  obtain ⟨ψ₁, hr₁, hm₁⟩ := ofComponent_ballIso_single G₁ v₁ m₁ hlf₁ r
  obtain ⟨ψ₂, hr₂, hm₂⟩ := ofComponent_ballIso_single G₂ v₂ m₂ hlf₂ r
  refine ⟨fun ⟨φ, hroot, hmark⟩ ↦ ?_, fun ⟨φ, hroot, hmark⟩ ↦ ?_⟩
  · refine ⟨(ψ₁.symm.trans φ).trans ψ₂, ?_, fun w ↦ ?_⟩
    · change ψ₂ (φ (ψ₁.symm ⟨v₁, by simp⟩)) = ⟨v₂, by simp⟩
      rw [← hr₁, ψ₁.symm_apply_apply, hroot, hr₂]
    · change m₂ (ψ₂ (φ (ψ₁.symm w))).1 = m₁ w.1; rw [hm₂, hmark, ← hm₁, ψ₁.apply_symm_apply]
  · refine ⟨(ψ₁.trans φ).trans ψ₂.symm, ?_, fun u ↦ ?_⟩
    · change ψ₂.symm (φ (ψ₁ ⟨(componentRep G₁ v₁ m₁ hlf₁).root, _⟩)) =
        ⟨(componentRep G₂ v₂ m₂ hlf₂).root, _⟩
      rw [hr₁, hroot, ← hr₂, ψ₂.symm_apply_apply]
    · change (componentRep G₂ v₂ m₂ hlf₂).mark (ψ₂.symm (φ (ψ₁ u))).1 =
        (componentRep G₁ v₁ m₁ hlf₁).mark u.1
      have h2 := hm₂ (ψ₂.symm (φ (ψ₁ u))); rw [ψ₂.apply_symm_apply] at h2; rw [← h2, hmark, hm₁]

end BallIso
end MarkedRootedGraphClass

/-! ### Marked Neighborhood Metric and Borel Measurable Space -/

namespace MarkedRootedGraph
section Metric
variable {M : Type*} [MetricSpace M]

/-- Two `MarkedRootedGraph`s are `2 ^ (-r)`-approximately isomorphic on closed `r`-balls if there
exists a root-preserving graph isomorphism between their closed `r`-balls distorting vertex marks
by at most `(1 / 2) ^ r`. -/
@[expose] def ballApproxIso (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) : Prop :=
  ∃ φ : PointedIso (H₁.graph.closedBallGraph H₁.root r) (H₁.graph.closedBallRoot H₁.root r)
      (H₂.graph.closedBallGraph H₂.root r) (H₂.graph.closedBallRoot H₂.root r),
    ∀ v : H₁.closedBallSet r, Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1) ≤ (1 / 2 : ℝ) ^ r

theorem ballApproxIso_def (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) :
    H₁.ballApproxIso r H₂ =
      ∃ φ : PointedIso (H₁.graph.closedBallGraph H₁.root r) (H₁.graph.closedBallRoot H₁.root r)
          (H₂.graph.closedBallGraph H₂.root r) (H₂.graph.closedBallRoot H₂.root r),
        ∀ v : H₁.closedBallSet r, Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1) ≤ (1 / 2 : ℝ) ^ r :=
  rfl

/-- Reflexivity of `ballApproxIso`. -/
@[refl] theorem ballApproxIso_refl (r : ℕ) (H : MarkedRootedGraph M) : H.ballApproxIso r H :=
  ⟨PointedIso.refl _ _, fun _ ↦ by simp only [PointedIso.refl_apply, _root_.dist_self]; positivity⟩

/-- Symmetry of `ballApproxIso`. -/
@[symm] theorem ballApproxIso_symm {r : ℕ} {H₁ H₂ : MarkedRootedGraph M}
    (h : H₁.ballApproxIso r H₂) : H₂.ballApproxIso r H₁ := by
  obtain ⟨φ, hdist⟩ := h; refine ⟨φ.symm, fun w ↦ ?_⟩
  rw [_root_.dist_comm]; have hd := hdist (φ.symm w); rw [φ.apply_symm_apply] at hd; exact hd

/-- Monotonicity of `ballApproxIso` under shrinking the radius `k ≤ r`. -/
theorem ballApproxIso_of_le {k r : ℕ} {H₁ H₂ : MarkedRootedGraph M}
    (h : H₁.ballApproxIso r H₂) (hkr : k ≤ r) : H₁.ballApproxIso k H₂ := by
  obtain ⟨φ, hdist⟩ := h
  let ψ := (nestedClosedBallPointedIso H₁.graph H₁.root hkr).symm.trans
    ((φ.restrictClosedBall k).trans (nestedClosedBallPointedIso H₂.graph H₂.root hkr))
  exact ⟨ψ, fun v ↦ (hdist ⟨v.1, closedBallSet_mono H₁.graph H₁.root hkr v.2⟩).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkr)⟩

/-- Triangle step for `ballApproxIso`: approximate isomorphism at radius `r + 1` composes to
approximate isomorphism at radius `r`. -/
theorem ballApproxIso_triangle_succ {r : ℕ} {H₁ H₂ H₃ : MarkedRootedGraph M}
    (h₁ : H₁.ballApproxIso (r + 1) H₂) (h₂ : H₂.ballApproxIso (r + 1) H₃) :
    H₁.ballApproxIso r H₃ := by
  obtain ⟨φ₁, hd₁⟩ := h₁; obtain ⟨φ₂, hd₂⟩ := h₂
  let ψ := (nestedClosedBallPointedIso H₁.graph H₁.root (Nat.le_succ r)).symm.trans
    (((φ₁.trans φ₂).restrictClosedBall r).trans
      (nestedClosedBallPointedIso H₃.graph H₃.root (Nat.le_succ r)))
  refine ⟨ψ, fun v ↦ ?_⟩
  let v' : H₁.closedBallSet (r + 1) :=
    ⟨v.1, closedBallSet_mono H₁.graph H₁.root (Nat.le_succ r) v.2⟩
  calc Dist.dist (H₁.mark v.1) (H₃.mark (ψ v).1)
      ≤ Dist.dist (H₁.mark v'.1) (H₂.mark (φ₁ v').1) +
          Dist.dist (H₂.mark (φ₁ v').1) (H₃.mark (φ₂ (φ₁ v')).1) := dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) := add_le_add (hd₁ v') (hd₂ (φ₁ v'))
    _ = (1 / 2 : ℝ) ^ r := by ring

private def approxIter {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) (m : ℕ) :
    ∀ d : ℕ, X (m + d) → X m
  | 0, x => x
  | d + 1, x => approxIter π m d (π (m + d) x)

private lemma approxIter_add {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) (m d₁ d₂ : ℕ)
    (x : X (m + (d₁ + d₂))) :
    approxIter π m d₁ (approxIter π (m + d₁) d₂ (Nat.add_assoc m d₁ d₂ ▸ x)) =
      approxIter π m (d₁ + d₂) x := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    have hcast : ∀ {a b : ℕ} (h : b = a) (y : X (a + 1)),
        π b (congrArg (· + 1) h ▸ y) = h ▸ π a y := by rintro a _ rfl _; rfl
    change approxIter π m d₁ (approxIter π (m + d₁) d₂
      (π (m + d₁ + d₂) (congrArg (· + 1) (Nat.add_assoc m d₁ d₂) ▸ x))) =
      approxIter π m (d₁ + d₂) (π (m + (d₁ + d₂)) x)
    rw [hcast (Nat.add_assoc m d₁ d₂) x, ih (π (m + (d₁ + d₂)) x)]

private lemma exists_compatible_seq_finite {X : ℕ → Type*} [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] (π : ∀ n, X (n + 1) → X n) :
    ∃ x : ∀ n, X n, ∀ n, π n (x (n + 1)) = x n := by
  let Ext (n : ℕ) (a : X n) : Prop := ∀ d : ℕ, ∃ y : X (n + d), approxIter π n d y = a
  have h0 : ∃ a : X 0, Ext 0 a := by
    obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber
      (fun k ↦ approxIter π 0 k (Classical.arbitrary (X (0 + k))))
    refine ⟨a, fun d ↦ ?_⟩
    obtain ⟨m, hm, hdm⟩ := (Set.infinite_coe_iff.mp ha).exists_gt d
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hdm)
    exact ⟨approxIter π (0 + d) e (Nat.add_assoc 0 d e ▸ Classical.arbitrary (X (0 + (d + e)))),
      (approxIter_add π 0 d e _).trans hm⟩
  have hstep : ∀ (n : ℕ) (a : X n), Ext n a → ∃ b : X (n + 1), π n b = a ∧ Ext (n + 1) b := by
    intro n a ha
    let g : ℕ → X (n + 1) := fun d ↦
      approxIter π (n + 1) d (Nat.add_assoc n 1 d ▸ (ha (1 + d)).choose)
    obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber g
    refine ⟨b, ?_, fun d ↦ ?_⟩
    · obtain ⟨d, hd⟩ := (Set.infinite_coe_iff.mp hb).nonempty
      rw [← show g d = b from hd]
      exact (approxIter_add π n 1 d (ha (1 + d)).choose).trans (ha (1 + d)).choose_spec
    · obtain ⟨m, hm, hdm⟩ := (Set.infinite_coe_iff.mp hb).exists_gt d
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hdm)
      exact ⟨approxIter π (n + 1 + d) e
        (Nat.add_assoc (n + 1) d e ▸ Nat.add_assoc n 1 (d + e) ▸ (ha (1 + (d + e))).choose),
        (approxIter_add π (n + 1) d e _).trans hm⟩
  let seq : ∀ n, {a : X n // Ext n a} := Nat.rec ⟨h0.choose, h0.choose_spec⟩
    (fun n prev ↦ ⟨(hstep n prev.1 prev.2).choose, (hstep n prev.1 prev.2).choose_spec.2⟩)
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (hstep n (seq n).1 (seq n).2).choose_spec.1⟩

private lemma approx_ball_compat {V W : Type*} {G : SimpleGraph V} {v : V}
    (f : ∀ n, G.closedBallSet v n → W)
    (hstep : ∀ n (u : G.closedBallSet v n),
      f (n + 1) ⟨u.1, closedBallSet_mono G v (Nat.le_succ n) u.2⟩ = f n u)
    (m n : ℕ) (hmn : m ≤ n) (u : G.closedBallSet v m) :
    f n ⟨u.1, closedBallSet_mono G v hmn u.2⟩ = f m u := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hmn; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt; · rfl
    have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
    exact (hstep n ⟨u.1, closedBallSet_mono G v hmn' u.2⟩).trans (ih hmn')

omit [MetricSpace M] in
private lemma approx_mem_ball_dist (H : MarkedRootedGraph M) (u : H.V) :
    u ∈ H.closedBallSet (H.graph.dist H.root u) := by
  rw [mem_closedBallSet, (H.connected H.root u).coe_dist_eq_edist]

omit [MetricSpace M] in
private lemma approx_ball_glue (H : MarkedRootedGraph M) {W : Type*}
    (f : ∀ n, H.closedBallSet n → W)
    (hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (u : H.closedBallSet m),
      f n ⟨u.1, closedBallSet_mono H.graph H.root hmn u.2⟩ = f m u)
    (r : ℕ) (u : H.V) (hu : u ∈ H.closedBallSet r) :
    f (H.graph.dist H.root u) ⟨u, approx_mem_ball_dist H u⟩ = f r ⟨u, hu⟩ := by
  have hle : H.graph.dist H.root u ≤ r := by
    rw [mem_closedBallSet, ← (H.connected H.root u).coe_dist_eq_edist] at hu
    exact Nat.cast_le.mp hu
  exact (hcompat _ _ hle _).symm

/-- König compactness for marked rooted graphs: two locally finite connected marked rooted graphs
are isomorphic if and only if they are `2 ^ (-r)`-approximately isomorphic on `r`-balls for all
`r : ℕ`. -/
theorem forall_ballApproxIso_iff_isIso (H₁ H₂ : MarkedRootedGraph M) :
    (∀ r : ℕ, H₁.ballApproxIso r H₂) ↔ H₁.IsIso H₂ := by
  refine ⟨fun hball ↦ ?_, fun hiso r ↦ ?_⟩
  · let I (r : ℕ) :=
      {φ : PointedIso (H₁.graph.closedBallGraph H₁.root r) (H₁.graph.closedBallRoot H₁.root r)
        (H₂.graph.closedBallGraph H₂.root r) (H₂.graph.closedBallRoot H₂.root r) //
        ∀ v : H₁.closedBallSet r, Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1) ≤ (1 / 2 : ℝ) ^ r}
    have _ : ∀ r, Nonempty (I r) := fun r ↦ let ⟨φ, hφ⟩ := hball r; ⟨⟨φ, hφ⟩⟩
    have _ : ∀ r, Finite (I r) := fun r ↦ by
      have _ : Finite (H₁.graph.closedBallSet H₁.root r) := (H₁.finite_closedBallSet r).to_subtype
      have _ : Finite (H₂.graph.closedBallSet H₂.root r) := (H₂.finite_closedBallSet r).to_subtype
      exact Finite.of_injective (fun e : I r ↦ (e.1 : H₁.closedBallSet r → H₂.closedBallSet r))
        fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)
    obtain ⟨seq, hseq⟩ := exists_compatible_seq_finite (X := I) fun r e ↦
      ⟨(nestedClosedBallPointedIso H₁.graph H₁.root (Nat.le_succ r)).symm.trans
        ((e.1.restrictClosedBall r).trans
          (nestedClosedBallPointedIso H₂.graph H₂.root (Nat.le_succ r))),
        fun v ↦ (e.2 ⟨v.1, closedBallSet_mono H₁.graph H₁.root (Nat.le_succ r) v.2⟩).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r))⟩
    have hcompat := approx_ball_compat (fun r u ↦ ((seq r).1 u : H₂.V))
      (fun r u ↦ congrArg (fun e : I r ↦ (e.1 u : H₂.V)) (hseq r))
    have hcompat_symm : ∀ (m n : ℕ) (hmn : m ≤ n) (y : H₂.closedBallSet m),
        (((seq n).1).symm ⟨y.1, closedBallSet_mono H₂.graph H₂.root hmn y.2⟩ : H₁.V) =
          (((seq m).1).symm y : H₁.V) := by
      intro m n hmn y; let x := ((seq m).1).symm y
      have hfx' : (seq n).1 ⟨x.1, closedBallSet_mono H₁.graph H₁.root hmn x.2⟩ =
          ⟨y.1, closedBallSet_mono H₂.graph H₂.root hmn y.2⟩ :=
        Subtype.ext ((hcompat m n hmn x).trans
          (congrArg Subtype.val (((seq m).1).apply_symm_apply y)))
      have hinv := congrArg (fun z ↦ (((seq n).1).symm z : H₁.V)) hfx'.symm
      rw [((seq n).1).symm_apply_apply] at hinv; exact hinv
    let F : H₁.V → H₂.V := fun u ↦
      ((seq (H₁.graph.dist H₁.root u)).1 ⟨u, approx_mem_ball_dist H₁ u⟩ : H₂.V)
    let Ginv : H₂.V → H₁.V := fun y ↦
      (((seq (H₂.graph.dist H₂.root y)).1).symm ⟨y, approx_mem_ball_dist H₂ y⟩ : H₁.V)
    have hF_eq : ∀ r u (hu : u ∈ H₁.closedBallSet r), F u = ((seq r).1 ⟨u, hu⟩ : H₂.V) :=
      approx_ball_glue H₁ (fun r u ↦ ((seq r).1 u : H₂.V)) hcompat
    have hGinv_eq : ∀ r y (hy : y ∈ H₂.closedBallSet r),
        Ginv y = (((seq r).1).symm ⟨y, hy⟩ : H₁.V) :=
      approx_ball_glue H₂ (fun r y ↦ (((seq r).1).symm y : H₁.V)) hcompat_symm
    refine ⟨{ toIso := { toEquiv := ⟨F, Ginv, ?_, ?_⟩, map_rel_iff' := ?_ },
              map_root' := ?_, map_mark' := ?_ }⟩
    · intro u; let d₁ := H₁.graph.dist H₁.root u; let d₂ := H₂.graph.dist H₂.root (F u)
      have hFu := closedBallSet_mono H₂.graph H₂.root (le_max_right d₁ d₂)
        (approx_mem_ball_dist H₂ (F u))
      have hu := closedBallSet_mono H₁.graph H₁.root (le_max_left d₁ d₂)
        (approx_mem_ball_dist H₁ u)
      rw [hGinv_eq (max d₁ d₂) (F u) hFu]
      have hsub : (⟨F u, hFu⟩ : H₂.closedBallSet (max d₁ d₂)) = (seq (max d₁ d₂)).1 ⟨u, hu⟩ :=
        Subtype.ext (hF_eq (max d₁ d₂) u hu)
      rw [hsub, PointedIso.symm_apply_apply]
    · intro y; let d₁ := H₁.graph.dist H₁.root (Ginv y); let d₂ := H₂.graph.dist H₂.root y
      have hGy := closedBallSet_mono H₁.graph H₁.root (le_max_left d₁ d₂)
        (approx_mem_ball_dist H₁ (Ginv y))
      have hy := closedBallSet_mono H₂.graph H₂.root (le_max_right d₁ d₂)
        (approx_mem_ball_dist H₂ y)
      rw [hF_eq (max d₁ d₂) (Ginv y) hGy]
      have hsub : (⟨Ginv y, hGy⟩ : H₁.closedBallSet (max d₁ d₂)) =
          ((seq (max d₁ d₂)).1).symm ⟨y, hy⟩ := Subtype.ext (hGinv_eq (max d₁ d₂) y hy)
      rw [hsub, PointedIso.apply_symm_apply]
    · intro u₁ u₂; let d₁ := H₁.graph.dist H₁.root u₁; let d₂ := H₁.graph.dist H₁.root u₂
      change H₂.graph.Adj (F u₁) (F u₂) ↔ H₁.graph.Adj u₁ u₂
      rw [hF_eq (max d₁ d₂) u₁
            (closedBallSet_mono H₁.graph H₁.root (le_max_left d₁ d₂) (approx_mem_ball_dist H₁ u₁)),
          hF_eq (max d₁ d₂) u₂
            (closedBallSet_mono H₁.graph H₁.root (le_max_right d₁ d₂)
              (approx_mem_ball_dist H₁ u₂))]
      exact ((seq (max d₁ d₂)).1).map_adj_iff
    · change F H₁.root = H₂.root; rw [hF_eq 0 H₁.root (root_mem_closedBallSet H₁ 0)]
      exact congrArg Subtype.val ((seq 0).1).map_root
    · intro u; change H₂.mark (F u) = H₁.mark u; rw [eq_comm, ← dist_eq_zero]
      refine le_antisymm ?_ dist_nonneg
      refine ge_of_tendsto'
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        fun n ↦ ?_
      let d := H₁.graph.dist H₁.root u
      have hu := closedBallSet_mono H₁.graph H₁.root (Nat.le_add_right d n)
        (approx_mem_ball_dist H₁ u)
      rw [hF_eq (d + n) u hu]
      exact ((seq (d + n)).2 ⟨u, hu⟩).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left n d))
  · obtain ⟨e⟩ := hiso
    refine ⟨e.toPointedIso.restrictClosedBall r, fun v ↦ ?_⟩
    change Dist.dist (H₁.mark v.1) (H₂.mark (e v.1)) ≤ (1 / 2 : ℝ) ^ r
    rw [e.map_mark v.1, _root_.dist_self]; positivity

private abbrev BallPointedIso (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) :=
  PointedIso (H₁.graph.closedBallGraph H₁.root r) (H₁.graph.closedBallRoot H₁.root r)
    (H₂.graph.closedBallGraph H₂.root r) (H₂.graph.closedBallRoot H₂.root r)

private noncomputable instance instFintypeClosedBallSet (H : MarkedRootedGraph M) (r : ℕ) :
    Fintype (H.graph.closedBallSet H.root r) := (H.finite_closedBallSet r).fintype

private noncomputable instance instFintypeBallPointedIso (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) :
    Fintype (BallPointedIso r H₁ H₂) :=
  have _ : Finite (BallPointedIso r H₁ H₂) :=
    Finite.of_injective (fun φ : BallPointedIso r H₁ H₂ ↦
      (φ : H₁.graph.closedBallSet H₁.root r → H₂.graph.closedBallSet H₂.root r))
      DFunLike.coe_injective
  Fintype.ofFinite _

private noncomputable def isoCost (r : ℕ) (H₁ H₂ : MarkedRootedGraph M)
    (φ : BallPointedIso r H₁ H₂) : ℝ :=
  Finset.univ.sup' ⟨⟨H₁.root, H₁.root_mem_closedBallSet r⟩, Finset.mem_univ _⟩
    fun v ↦ min 1 (Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1))

private lemma isoCost_nonneg (r : ℕ) (H₁ H₂ : MarkedRootedGraph M)
    (φ : BallPointedIso r H₁ H₂) : 0 ≤ isoCost r H₁ H₂ φ :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨H₁.root, H₁.root_mem_closedBallSet r⟩)
    (le_min zero_le_one dist_nonneg)

private lemma isoCost_le_one (r : ℕ) (H₁ H₂ : MarkedRootedGraph M)
    (φ : BallPointedIso r H₁ H₂) : isoCost r H₁ H₂ φ ≤ 1 :=
  Finset.sup'_le _ _ fun _ _ ↦ min_le_left _ _

private lemma isoCost_refl (r : ℕ) (H : MarkedRootedGraph M) :
    isoCost r H H (PointedIso.refl _ _) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by
    change min 1 (Dist.dist (H.mark v.1) (H.mark v.1)) ≤ 0
    rw [_root_.dist_self]; exact min_le_right 1 0) (isoCost_nonneg r H H _)

private lemma isoCost_symm (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) (φ : BallPointedIso r H₁ H₂) :
    isoCost r H₂ H₁ φ.symm = isoCost r H₁ H₂ φ := by
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) (Finset.sup'_le _ _ fun w _ ↦ ?_)
  · have h1 : min 1 (Dist.dist (H₂.mark w.1) (H₁.mark (φ.symm w).1)) =
        min 1 (Dist.dist (H₁.mark (φ.symm w).1) (H₂.mark (φ (φ.symm w)).1)) := by
      rw [φ.apply_symm_apply, _root_.dist_comm]
    rw [h1]; exact Finset.le_sup' (fun v : H₁.graph.closedBallSet H₁.root r ↦
      min 1 (Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1))) (Finset.mem_univ (φ.symm w))
  · have h1 : min 1 (Dist.dist (H₁.mark w.1) (H₂.mark (φ w).1)) =
        min 1 (Dist.dist (H₂.mark (φ w).1) (H₁.mark (φ.symm (φ w)).1)) := by
      rw [φ.symm_apply_apply, _root_.dist_comm]
    rw [h1]; exact Finset.le_sup' (fun v : H₂.graph.closedBallSet H₂.root r ↦
      min 1 (Dist.dist (H₂.mark v.1) (H₁.mark (φ.symm v).1))) (Finset.mem_univ (φ w))

private lemma min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h1a | ha1
  · rw [min_eq_left h1a]
    exact (min_le_left 1 (a + b)).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  · rcases le_total 1 b with h1b | hb1
    · rw [min_eq_left h1b]
      exact (min_le_left 1 (a + b)).trans (le_add_of_nonneg_left (le_min zero_le_one ha))
    · rw [min_eq_right ha1, min_eq_right hb1]; exact min_le_right 1 (a + b)

private lemma isoCost_trans (r : ℕ) (H₁ H₂ H₃ : MarkedRootedGraph M)
    (φ₁ : BallPointedIso r H₁ H₂) (φ₂ : BallPointedIso r H₂ H₃) :
    isoCost r H₁ H₃ (φ₁.trans φ₂) ≤ isoCost r H₁ H₂ φ₁ + isoCost r H₂ H₃ φ₂ := by
  refine Finset.sup'_le _ _ fun v _ ↦ ?_
  calc min 1 (Dist.dist (H₁.mark v.1) (H₃.mark (φ₂ (φ₁ v)).1))
      ≤ min 1 (Dist.dist (H₁.mark v.1) (H₂.mark (φ₁ v).1) +
          Dist.dist (H₂.mark (φ₁ v).1) (H₃.mark (φ₂ (φ₁ v)).1)) :=
        min_le_min_left 1 (dist_triangle _ _ _)
    _ ≤ min 1 (Dist.dist (H₁.mark v.1) (H₂.mark (φ₁ v).1)) +
          min 1 (Dist.dist (H₂.mark (φ₁ v).1) (H₃.mark (φ₂ (φ₁ v)).1)) :=
        min_one_add_le dist_nonneg dist_nonneg
    _ ≤ _ := add_le_add
        (Finset.le_sup' (fun u : H₁.graph.closedBallSet H₁.root r ↦
          min 1 (Dist.dist (H₁.mark u.1) (H₂.mark (φ₁ u).1))) (Finset.mem_univ v))
        (Finset.le_sup' (fun w : H₂.graph.closedBallSet H₂.root r ↦
          min 1 (Dist.dist (H₂.mark w.1) (H₃.mark (φ₂ w).1))) (Finset.mem_univ (φ₁ v)))

/-- Clipped supremum-norm mark discrepancy on closed `r`-balls minimized over all root-preserving
`r`-ball graph isomorphisms (or `1` if the closed `r`-balls are not graph-isomorphic). -/
noncomputable def ballDist (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) : ℝ := by
  classical
  exact if h : Nonempty (BallPointedIso r H₁ H₂) then
    Finset.univ.inf' ⟨h.some, Finset.mem_univ _⟩ (isoCost r H₁ H₂)
  else 1

theorem ballDist_nonneg (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) : 0 ≤ ballDist r H₁ H₂ := by
  classical
  dsimp only [ballDist]; split_ifs with h
  · exact Finset.le_inf' _ _ fun φ _ ↦ isoCost_nonneg r H₁ H₂ φ
  · exact zero_le_one

theorem ballDist_le_one (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) : ballDist r H₁ H₂ ≤ 1 := by
  classical
  dsimp only [ballDist]; split_ifs with h
  · exact Finset.inf'_le_of_le _ (Finset.mem_univ h.some) (isoCost_le_one r H₁ H₂ h.some)
  · exact le_rfl

@[simp] theorem ballDist_self (r : ℕ) (H : MarkedRootedGraph M) : ballDist r H H = 0 := by
  refine le_antisymm ?_ (ballDist_nonneg r H H)
  classical
  have hne : Nonempty (BallPointedIso r H H) := ⟨PointedIso.refl _ _⟩
  dsimp only [ballDist]; split_ifs
  exact Finset.inf'_le_of_le _ (Finset.mem_univ (PointedIso.refl _ _)) (isoCost_refl r H).le

theorem ballDist_comm (r : ℕ) (H₁ H₂ : MarkedRootedGraph M) :
    ballDist r H₁ H₂ = ballDist r H₂ H₁ := by
  classical
  dsimp only [ballDist]; split_ifs with h12 h21 h21
  · refine le_antisymm (Finset.le_inf' _ _ fun ψ _ ↦ ?_) (Finset.le_inf' _ _ fun φ _ ↦ ?_)
    · rw [← isoCost_symm r H₂ H₁ ψ]; exact Finset.inf'_le _ (Finset.mem_univ ψ.symm)
    · rw [← isoCost_symm r H₁ H₂ φ]; exact Finset.inf'_le _ (Finset.mem_univ φ.symm)
  · exact absurd (h12.elim fun φ ↦ ⟨φ.symm⟩) h21
  · exact absurd (h21.elim fun φ ↦ ⟨φ.symm⟩) h12
  · rfl

theorem ballDist_triangle (r : ℕ) (H₁ H₂ H₃ : MarkedRootedGraph M) :
    ballDist r H₁ H₃ ≤ ballDist r H₁ H₂ + ballDist r H₂ H₃ := by
  classical
  dsimp only [ballDist]; split_ifs with h13 h12 h23 h23 h12 h23 h23
  · obtain ⟨φ₁, _, hφ₁⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (BallPointedIso r H₁ H₂))) ⟨h12.some, Finset.mem_univ _⟩
      (isoCost r H₁ H₂)
    obtain ⟨φ₂, _, hφ₂⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (BallPointedIso r H₂ H₃))) ⟨h23.some, Finset.mem_univ _⟩
      (isoCost r H₂ H₃)
    rw [hφ₁, hφ₂]
    exact (Finset.inf'_le _ (Finset.mem_univ (φ₁.trans φ₂))).trans
      (isoCost_trans r H₁ H₂ H₃ φ₁ φ₂)
  · exact (Finset.inf'_le_of_le _ (Finset.mem_univ h13.some)
      (isoCost_le_one r H₁ H₃ h13.some)).trans
      (le_add_of_nonneg_left (Finset.le_inf' _ _ fun φ _ ↦ isoCost_nonneg r H₁ H₂ φ))
  · exact (Finset.inf'_le_of_le _ (Finset.mem_univ h13.some)
      (isoCost_le_one r H₁ H₃ h13.some)).trans
      (le_add_of_nonneg_right (Finset.le_inf' _ _ fun φ _ ↦ isoCost_nonneg r H₂ H₃ φ))
  · have hle := Finset.inf'_le_of_le (s := (Finset.univ : Finset (BallPointedIso r H₁ H₃)))
      (f := isoCost r H₁ H₃) (Finset.mem_univ h13.some) (isoCost_le_one r H₁ H₃ h13.some)
    linarith
  · exact absurd ⟨h12.some.trans h23.some⟩ h13
  · exact le_add_of_nonneg_left (Finset.le_inf' _ _ fun φ _ ↦ isoCost_nonneg r H₁ H₂ φ)
  · exact le_add_of_nonneg_right (Finset.le_inf' _ _ fun φ _ ↦ isoCost_nonneg r H₂ H₃ φ)
  · norm_num

theorem ballDist_le_of_ballApproxIso {r : ℕ} {H₁ H₂ : MarkedRootedGraph M}
    (h : H₁.ballApproxIso r H₂) : ballDist r H₁ H₂ ≤ (1 / 2 : ℝ) ^ r := by
  obtain ⟨φ, hdist⟩ := h; classical
  have hne : Nonempty (BallPointedIso r H₁ H₂) := ⟨φ⟩
  dsimp only [ballDist]; split_ifs
  exact Finset.inf'_le_of_le _ (Finset.mem_univ φ)
    (Finset.sup'_le _ _ fun v _ ↦ (min_le_right _ _).trans (hdist v))

theorem ballApproxIso_of_ballDist_lt_one {r : ℕ} {H₁ H₂ : MarkedRootedGraph M}
    (h : ballDist r H₁ H₂ < 1) :
    ∃ φ : PointedIso (H₁.graph.closedBallGraph H₁.root r) (H₁.graph.closedBallRoot H₁.root r)
        (H₂.graph.closedBallGraph H₂.root r) (H₂.graph.closedBallRoot H₂.root r),
      ∀ v : H₁.closedBallSet r, Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1) ≤ ballDist r H₁ H₂ := by
  classical
  by_cases hne : Nonempty (BallPointedIso r H₁ H₂)
  · have hbd : ballDist r H₁ H₂ =
        Finset.univ.inf' ⟨hne.some, Finset.mem_univ _⟩ (isoCost r H₁ H₂) := by
      dsimp only [ballDist]; split_ifs; rfl
    obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (BallPointedIso r H₁ H₂))) ⟨hne.some, Finset.mem_univ _⟩
      (isoCost r H₁ H₂)
    refine ⟨φ, fun v ↦ ?_⟩
    have hv : min 1 (Dist.dist (H₁.mark v.1) (H₂.mark (φ v).1)) ≤ ballDist r H₁ H₂ := by
      rw [hbd, hφ]
      exact Finset.le_sup' (fun u : H₁.graph.closedBallSet H₁.root r ↦
        min 1 (Dist.dist (H₁.mark u.1) (H₂.mark (φ u).1))) (Finset.mem_univ v)
    have hlt1 := hv.trans_lt h
    rwa [min_eq_right (le_of_lt (lt_of_not_ge fun hge ↦ by simp [min_eq_left hge] at hlt1))] at hv
  · exfalso; dsimp only [ballDist] at h; split_ifs at h; exact lt_irrefl 1 h

/-- Marked Benjamini–Schramm–Aldous–Steele local-weak distance on `MarkedRootedGraph M`. -/
noncomputable def localWeakDist (H₁ H₂ : MarkedRootedGraph M) : ℝ :=
  ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * ballDist r H₁ H₂

private lemma summable_localWeakDist (H₁ H₂ : MarkedRootedGraph M) :
    Summable fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) * ballDist r H₁ H₂ :=
  Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (by positivity) (ballDist_nonneg r H₁ H₂))
    (fun r ↦ mul_le_of_le_one_right (by positivity) (ballDist_le_one r H₁ H₂))
    (by simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ)))

theorem localWeakDist_nonneg (H₁ H₂ : MarkedRootedGraph M) : 0 ≤ localWeakDist H₁ H₂ :=
  tsum_nonneg fun r ↦ mul_nonneg (by positivity) (ballDist_nonneg r H₁ H₂)

theorem localWeakDist_le_one (H₁ H₂ : MarkedRootedGraph M) : localWeakDist H₁ H₂ ≤ 1 := by
  have hsum : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
    have hshift : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = (1 / 2 : ℝ) * ∑' r : ℕ, (1 / 2 : ℝ) ^ r := by
      simp_rw [pow_succ']; exact tsum_mul_left
    rw [hshift, tsum_geometric_two]; norm_num
  calc localWeakDist H₁ H₂
      ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) := (summable_localWeakDist H₁ H₂).tsum_le_tsum
          (fun r ↦ mul_le_of_le_one_right (by positivity) (ballDist_le_one r H₁ H₂))
          (by simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ)))
    _ = 1 := hsum

@[simp] theorem localWeakDist_self (H : MarkedRootedGraph M) : localWeakDist H H = 0 := by
  simp [localWeakDist]

theorem localWeakDist_comm (H₁ H₂ : MarkedRootedGraph M) :
    localWeakDist H₁ H₂ = localWeakDist H₂ H₁ := by simp only [localWeakDist, ballDist_comm]

theorem localWeakDist_triangle (H₁ H₂ H₃ : MarkedRootedGraph M) :
    localWeakDist H₁ H₃ ≤ localWeakDist H₁ H₂ + localWeakDist H₂ H₃ := by
  calc localWeakDist H₁ H₃
      ≤ ∑' r : ℕ, ((1 / 2 : ℝ) ^ (r + 1) * ballDist r H₁ H₂ +
          (1 / 2 : ℝ) ^ (r + 1) * ballDist r H₂ H₃) :=
        (summable_localWeakDist H₁ H₃).tsum_le_tsum
          (fun r ↦ by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (ballDist_triangle r H₁ H₂ H₃) (by positivity))
          ((summable_localWeakDist H₁ H₂).add (summable_localWeakDist H₂ H₃))
    _ = localWeakDist H₁ H₂ + localWeakDist H₂ H₃ :=
        (summable_localWeakDist H₁ H₂).tsum_add (summable_localWeakDist H₂ H₃)

theorem localWeakDist_eq_zero_iff (H₁ H₂ : MarkedRootedGraph M) :
    localWeakDist H₁ H₂ = 0 ↔ H₁.IsIso H₂ := by
  refine ⟨fun h0 ↦ (forall_ballApproxIso_iff_isIso H₁ H₂).mp fun r ↦ ?_, fun hiso ↦ ?_⟩
  · have hle_sum : (1 / 2 : ℝ) ^ (r + 1) * ballDist r H₁ H₂ ≤ localWeakDist H₁ H₂ :=
      (summable_localWeakDist H₁ H₂).le_tsum r
        (fun k _ ↦ mul_nonneg (by positivity) (ballDist_nonneg k H₁ H₂))
    rw [h0] at hle_sum
    have hterm := le_antisymm hle_sum (mul_nonneg (by positivity) (ballDist_nonneg r H₁ H₂))
    have hb0 : ballDist r H₁ H₂ = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1)).ne'
    obtain ⟨φ, hφ⟩ := ballApproxIso_of_ballDist_lt_one (hb0.symm ▸ zero_lt_one)
    exact ⟨φ, fun v ↦ (hφ v).trans (hb0 ▸ pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r)⟩
  · obtain ⟨e⟩ := hiso
    have h0 : ∀ r : ℕ, ballDist r H₁ H₂ = 0 := fun r ↦ le_antisymm (by
      classical
      have hne : Nonempty (BallPointedIso r H₁ H₂) := ⟨e.toPointedIso.restrictClosedBall r⟩
      dsimp only [ballDist]; split_ifs
      exact Finset.inf'_le_of_le _ (Finset.mem_univ (e.toPointedIso.restrictClosedBall r))
        (Finset.sup'_le _ _ fun v _ ↦ by
          change min 1 (Dist.dist (H₁.mark v.1) (H₂.mark (e v.1))) ≤ 0
          rw [e.map_mark v.1, _root_.dist_self]; exact min_le_right 1 0)) (ballDist_nonneg r H₁ H₂)
    simp [localWeakDist, h0]

end Metric
end MarkedRootedGraph

section MetricAndBorel
variable {M : Type*} [MetricSpace M]

/-- Metric space structure on `MarkedRootedGraphClass M` induced by `localWeakDist`. -/
noncomputable instance instMetricSpaceMarkedRootedGraphClass :
    MetricSpace (MarkedRootedGraphClass M) where
  dist := Quotient.lift₂ MarkedRootedGraph.localWeakDist fun H₁ H₂ H₁' H₂' h₁ h₂ ↦ by
    have hd₁ := (MarkedRootedGraph.localWeakDist_eq_zero_iff H₁ H₁').mpr h₁
    have hd₂ := (MarkedRootedGraph.localWeakDist_eq_zero_iff H₂ H₂').mpr h₂
    refine le_antisymm ?_ ?_
    · calc MarkedRootedGraph.localWeakDist H₁ H₂
          ≤ MarkedRootedGraph.localWeakDist H₁ H₁' + MarkedRootedGraph.localWeakDist H₁' H₂ :=
            MarkedRootedGraph.localWeakDist_triangle H₁ H₁' H₂
        _ ≤ MarkedRootedGraph.localWeakDist H₁ H₁' + (MarkedRootedGraph.localWeakDist H₁' H₂' +
              MarkedRootedGraph.localWeakDist H₂' H₂) :=
            add_le_add_right (MarkedRootedGraph.localWeakDist_triangle H₁' H₂' H₂) _
        _ = MarkedRootedGraph.localWeakDist H₁' H₂' := by
            rw [hd₁, MarkedRootedGraph.localWeakDist_comm H₂' H₂, hd₂]; ring
    · calc MarkedRootedGraph.localWeakDist H₁' H₂'
          ≤ MarkedRootedGraph.localWeakDist H₁' H₁ + MarkedRootedGraph.localWeakDist H₁ H₂' :=
            MarkedRootedGraph.localWeakDist_triangle H₁' H₁ H₂'
        _ ≤ MarkedRootedGraph.localWeakDist H₁' H₁ + (MarkedRootedGraph.localWeakDist H₁ H₂ +
              MarkedRootedGraph.localWeakDist H₂ H₂') :=
            add_le_add_right (MarkedRootedGraph.localWeakDist_triangle H₁ H₂ H₂') _
        _ = MarkedRootedGraph.localWeakDist H₁ H₂ := by
            rw [MarkedRootedGraph.localWeakDist_comm H₁' H₁, hd₁, hd₂]; ring
  dist_self := MarkedRootedGraphClass.ind MarkedRootedGraph.localWeakDist_self
  dist_comm q₁ q₂ := by
    obtain ⟨H₁, rfl⟩ := MarkedRootedGraphClass.exists_rep q₁
    obtain ⟨H₂, rfl⟩ := MarkedRootedGraphClass.exists_rep q₂
    exact MarkedRootedGraph.localWeakDist_comm H₁ H₂
  dist_triangle q₁ q₂ q₃ := by
    obtain ⟨H₁, rfl⟩ := MarkedRootedGraphClass.exists_rep q₁
    obtain ⟨H₂, rfl⟩ := MarkedRootedGraphClass.exists_rep q₂
    obtain ⟨H₃, rfl⟩ := MarkedRootedGraphClass.exists_rep q₃
    exact MarkedRootedGraph.localWeakDist_triangle H₁ H₂ H₃
  eq_of_dist_eq_zero {q₁ q₂} h := by
    obtain ⟨H₁, rfl⟩ := MarkedRootedGraphClass.exists_rep q₁
    obtain ⟨H₂, rfl⟩ := MarkedRootedGraphClass.exists_rep q₂
    exact MarkedRootedGraphClass.mk_eq_iff.mpr
      ((MarkedRootedGraph.localWeakDist_eq_zero_iff H₁ H₂).mp h)

@[simp] theorem MarkedRootedGraphClass.dist_eq_localWeakDist (H₁ H₂ : MarkedRootedGraph M) :
    Dist.dist (MarkedRootedGraphClass.mk H₁) (MarkedRootedGraphClass.mk H₂) =
      MarkedRootedGraph.localWeakDist H₁ H₂ := rfl

/-- Borel `MeasurableSpace` instance on `MarkedRootedGraphClass M`. -/
noncomputable instance instMeasurableSpaceMarkedRootedGraphClass :
    MeasurableSpace (MarkedRootedGraphClass M) := borel (MarkedRootedGraphClass M)

/-- `BorelSpace` instance witnessing that `instMeasurableSpaceMarkedRootedGraphClass` equals the
Borel `σ`-algebra of the local-weak metric topology. -/
instance instBorelSpaceMarkedRootedGraphClass : BorelSpace (MarkedRootedGraphClass M) := ⟨rfl⟩

/-! ### Empirical Rooted Neighborhood Measure -/

/-- The empirical rooted neighborhood probability measure of a finite nonempty marked graph
`(G, m)`, assigning weight `1 / |V|` to the connected-component isomorphism class rooted at each
vertex `v : V`. -/
@[expose] noncomputable def empiricalMarkedMeasure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) :
    MeasureTheory.ProbabilityMeasure (MarkedRootedGraphClass M) where
  val := ((Fintype.card V : ℝ≥0∞)⁻¹) •
    ∑ v : V, MeasureTheory.Measure.dirac
      (MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _))
  property := ⟨by
    rw [← MeasureTheory.Measure.sum_fintype]
    simp only [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.sum_apply_of_countable,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

theorem coe_empiricalMarkedMeasure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) :
    (empiricalMarkedMeasure G m : MeasureTheory.Measure (MarkedRootedGraphClass M)) =
      ((Fintype.card V : ℝ≥0∞)⁻¹) •
        ∑ v : V, MeasureTheory.Measure.dirac
          (MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _)) := by
  rw [empiricalMarkedMeasure, MeasureTheory.ProbabilityMeasure.coe_mk]

theorem empiricalMarkedMeasure_real_apply {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) (A : Set (MarkedRootedGraphClass M)) :
    (empiricalMarkedMeasure G m : MeasureTheory.Measure (MarkedRootedGraphClass M)).real A =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ v : V, A.indicator 1
          (MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _)) := by
  rw [MeasureTheory.Measure.real, coe_empiricalMarkedMeasure, ← MeasureTheory.Measure.sum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.sum_apply_of_countable,
    MeasureTheory.Measure.dirac_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, tsum_fintype]
  rw [ENNReal.toReal_sum (fun v _ ↦ by
    by_cases hv : MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _) ∈ A <;>
      simp [hv])]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _) ∈ A <;>
    simp [hv]

@[simp] theorem empiricalMarkedMeasure_coe_apply {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : V → M) (A : Set (MarkedRootedGraphClass M)) :
    ((empiricalMarkedMeasure G m) A : ℝ) =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ v : V, A.indicator 1
          (MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _)) := by
  rw [← MeasureTheory.ProbabilityMeasure.measureReal_eq_coe_coeFn,
    empiricalMarkedMeasure_real_apply]

@[simp] theorem integral_empiricalMarkedMeasure {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G : SimpleGraph V) (m : V → M)
    (f : MarkedRootedGraphClass M → E) :
    ∫ q, f q ∂(empiricalMarkedMeasure G m :
        MeasureTheory.Measure (MarkedRootedGraphClass M)) =
      (Fintype.card V : ℝ)⁻¹ •
        ∑ v : V, f (MarkedRootedGraphClass.ofComponent G v m (fun _ ↦ Fintype.ofFinite _)) := by
  have : OpensMeasurableSpace (MarkedRootedGraphClass M) := BorelSpace.opensMeasurable
  have : MeasurableSingletonClass (MarkedRootedGraphClass M) :=
    OpensMeasurableSpace.toMeasurableSingletonClass
  rw [coe_empiricalMarkedMeasure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure (fun _ _ ↦ MeasureTheory.integrable_dirac (by simp))]
  simp [MeasureTheory.integral_dirac, ENNReal.toReal_inv]

end MetricAndBorel

/-! ### Non-Degenerate Witnesses on `MarkedRootedGraphClass ℝ` -/

namespace MarkedRootedGraph

/-- Positive `[Nontrivial]` witness on `Fin 2` with `ℝ` marks: swapping vertices of `⊤` together
with their real marks yields distinct graphs in the same isomorphism class and at local-weak
distance `0`. -/
theorem exists_isIso_real_nontrivial :
    ∃ H₁ H₂ : MarkedRootedGraph ℝ,
      Nontrivial H₁.V ∧ H₁ ≠ H₂ ∧ H₁.IsIso H₂ ∧
        MarkedRootedGraphClass.mk H₁ = MarkedRootedGraphClass.mk H₂ ∧
        Dist.dist (MarkedRootedGraphClass.mk H₁) (MarkedRootedGraphClass.mk H₂) = 0 := by
  let H₁ : MarkedRootedGraph ℝ :=
    { V := Fin 2, graph := (⊤ : SimpleGraph (Fin 2)), root := 0
      mark := fun v ↦ if v = 0 then 0 else 1
      connected := connected_top, locallyFinite := fun _ ↦ inferInstance }
  let H₂ : MarkedRootedGraph ℝ :=
    { V := Fin 2, graph := (⊤ : SimpleGraph (Fin 2)), root := 1
      mark := fun v ↦ if v = 1 then 0 else 1
      connected := connected_top, locallyFinite := fun _ ↦ inferInstance }
  have hiso : H₁.IsIso H₂ :=
    ⟨{ toIso :=
        { toEquiv := Equiv.swap (0 : Fin 2) 1
          map_rel_iff' := by
            intro a b
            change (⊤ : SimpleGraph (Fin 2)).Adj (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) ↔
              (⊤ : SimpleGraph (Fin 2)).Adj a b
            simp }
       map_root' := by change Equiv.swap (0 : Fin 2) 1 0 = 1; simp
       map_mark' := fun v ↦ by fin_cases v <;> simp [H₁, H₂] }⟩
  refine ⟨H₁, H₂, inferInstance, ?_, hiso, MarkedRootedGraphClass.mk_eq_iff.mpr hiso, ?_⟩
  · intro heq; exact zero_ne_one (eq_of_heq (by rw [heq] : HEq H₁.root H₂.root))
  · exact (MarkedRootedGraph.localWeakDist_eq_zero_iff H₁ H₂).mpr hiso

/-- Negative `[Nontrivial]` witness on `Fin 2` with `ℝ` marks: two distinct constant mark functions
on the same nontrivial rooted graph yield non-isomorphic graphs at strictly positive local-weak
distance. -/
theorem exists_not_isIso_real_nontrivial :
    ∃ H₁ H₂ : MarkedRootedGraph ℝ,
      Nontrivial H₁.V ∧ Nontrivial H₂.V ∧ ¬ H₁.IsIso H₂ ∧
        MarkedRootedGraphClass.mk H₁ ≠ MarkedRootedGraphClass.mk H₂ ∧
        0 < Dist.dist (MarkedRootedGraphClass.mk H₁) (MarkedRootedGraphClass.mk H₂) := by
  let H₁ : MarkedRootedGraph ℝ :=
    { V := Fin 2, graph := (⊤ : SimpleGraph (Fin 2)), root := 0, mark := fun _ ↦ 0
      connected := connected_top, locallyFinite := fun _ ↦ inferInstance }
  let H₂ : MarkedRootedGraph ℝ :=
    { V := Fin 2, graph := (⊤ : SimpleGraph (Fin 2)), root := 0, mark := fun _ ↦ 1
      connected := connected_top, locallyFinite := fun _ ↦ inferInstance }
  have hnot : ¬ H₁.IsIso H₂ := fun hiso ↦ by
    have hrm := hiso.rootMark_eq; change (0 : ℝ) = 1 at hrm; norm_num at hrm
  have hneq : MarkedRootedGraphClass.mk H₁ ≠ MarkedRootedGraphClass.mk H₂ := fun heq ↦
    hnot (MarkedRootedGraphClass.mk_eq_iff.mp heq)
  refine ⟨H₁, H₂, inferInstance, inferInstance, hnot, hneq, dist_pos.mpr hneq⟩

end MarkedRootedGraph

end PaperLib.SimpleGraph
