module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.MarkedRootedMetric
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Finite Marked Graph Classes, Unrooted Metric, and Empirical Measures

Constructs the universe-small isomorphism-class carrier `SimpleGraph.MarkedFiniteGraphClass X` of
nonempty finite simple graphs marked in `X` (and its unmarked specialization
`SimpleGraph.FiniteGraphClass`), equips it with its unrooted mark-discrepancy metric and Borel
$\sigma$-algebra, proves openness of `IsFiniteGraph` and continuity of root-forgetting `unroot`,
and defines empirical rooted-component averages, empirical neighborhood measures, and distinct-pair
averages under standard Lean axioms.

## Main declarations

* `SimpleGraph.MarkedFiniteGraphClass`, `SimpleGraph.MarkedFiniteGraphClass.mk`,
  `SimpleGraph.MarkedFiniteGraphClass.mk_eq_iff`,
  `SimpleGraph.MarkedFiniteGraphClass.mk_eq_comp_symm`,
  `SimpleGraph.MarkedFiniteGraphClass.ind`, `SimpleGraph.MarkedFiniteGraphClass.lift`,
  `SimpleGraph.MarkedFiniteGraphClass.lift_mk`, `SimpleGraph.MarkedFiniteGraphClass.lift₂`,
  `SimpleGraph.MarkedFiniteGraphClass.lift₂_mk`, `SimpleGraph.FiniteGraphClass`,
  `SimpleGraph.FiniteGraphClass.mk`, `SimpleGraph.FiniteGraphClass.mk_def`,
  `SimpleGraph.FiniteGraphClass.mk_eq_iff`, `SimpleGraph.FiniteGraphClass.ind`,
  `SimpleGraph.FiniteGraphClass.card_mk`, `SimpleGraph.MarkedFiniteGraphClass.card`,
  `SimpleGraph.MarkedFiniteGraphClass.card_mk`,
  `SimpleGraph.MarkedFiniteGraphClass.card_mk_fintype`,
  `SimpleGraph.MarkedFiniteGraphClass.card_pos`, `SimpleGraph.MarkedFiniteGraphClass.mapMarks`,
  `SimpleGraph.MarkedFiniteGraphClass.mapMarks_mk`,
  `SimpleGraph.MarkedFiniteGraphClass.mapMarks_id`,
  `SimpleGraph.MarkedFiniteGraphClass.mapMarks_comp`,
  `SimpleGraph.MarkedFiniteGraphClass.card_mapMarks`,
  `SimpleGraph.MarkedFiniteGraphClass.forgetMarks`,
  `SimpleGraph.MarkedFiniteGraphClass.forgetMarks_def`,
  `SimpleGraph.MarkedFiniteGraphClass.forgetMarks_mk`,
  `SimpleGraph.MarkedFiniteGraphClass.card_forgetMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.unroot`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.unroot_mk`.
* `SimpleGraph.MarkedFiniteGraphClass.finiteDist`,
  `SimpleGraph.instPseudoMetricSpaceMarkedFiniteGraphClass`,
  `SimpleGraph.instMetricSpaceMarkedFiniteGraphClass`,
  `SimpleGraph.instMeasurableSpaceMarkedFiniteGraphClass`,
  `SimpleGraph.instBorelSpaceMarkedFiniteGraphClass`,
  `SimpleGraph.MarkedFiniteGraphClass.dist_le_one`,
  `SimpleGraph.MarkedFiniteGraphClass.dist_mk_le_min_one`,
  `SimpleGraph.MarkedFiniteGraphClass.dist_mk_le_of_forall_dist_le`,
  `SimpleGraph.MarkedFiniteGraphClass.dist_lt_one_iff`,
  `SimpleGraph.MarkedFiniteGraphClass.continuous_card`,
  `SimpleGraph.MarkedFiniteGraphClass.continuous_mapMarks`,
  `SimpleGraph.MarkedFiniteGraphClass.continuous_forgetMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.isOpen_isFiniteGraph`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.continuous_unroot`.
* `SimpleGraph.MarkedFiniteGraphClass.empiricalAverage`,
  `SimpleGraph.MarkedFiniteGraphClass.empiricalAverage_mk`,
  `SimpleGraph.MarkedFiniteGraphClass.empiricalAverage_const`,
  `SimpleGraph.MarkedFiniteGraphClass.abs_empiricalAverage_le`,
  `SimpleGraph.MarkedFiniteGraphClass.empiricalAverage_comp_mapMarks`,
  `SimpleGraph.MarkedFiniteGraphClass.continuous_empiricalAverage`,
  `SimpleGraph.MarkedFiniteGraphClass.empiricalMeasure`,
  `SimpleGraph.MarkedFiniteGraphClass.empiricalMeasure_mk`,
  `SimpleGraph.MarkedFiniteGraphClass.instIsProbabilityMeasureEmpiricalMeasure`,
  `SimpleGraph.MarkedFiniteGraphClass.lintegral_empiricalMeasure`,
  `SimpleGraph.MarkedFiniteGraphClass.integral_empiricalMeasure`,
  `SimpleGraph.MarkedFiniteGraphClass.measurable_empiricalMeasure`,
  `SimpleGraph.MarkedFiniteGraphClass.distinctPairAverage`,
  `SimpleGraph.MarkedFiniteGraphClass.distinctPairAverage_mk`,
  `SimpleGraph.MarkedFiniteGraphClass.abs_distinctPairAverage_le`,
  `SimpleGraph.MarkedFiniteGraphClass.abs_distinctPairAverage_sub_mul_empiricalAverage_le`,
  `SimpleGraph.MarkedFiniteGraphClass.continuous_distinctPairAverage`.
-/

public section

universe u v v₁ v₂ w z

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace SimpleGraph

open LocalLimit

/-! ### 1. Canonical Finite Marked Graph Carrier and Metric -/

section FiniteCarrier

private structure SmallMarkedFiniteGraph (X : Type u) : Type u where
  predCard : ℕ
  graph : SimpleGraph (Fin (predCard + 1))
  mark : Fin (predCard + 1) → X

private def SmallMarkedFiniteGraph.isoSetoid (X : Type u) :
    Setoid (SmallMarkedFiniteGraph X) where
  r R₁ R₂ := ∃ φ : R₁.graph ≃g R₂.graph, ∀ v, R₂.mark (φ v) = R₁.mark v
  iseqv :=
    ⟨fun _ ↦ ⟨Iso.refl, fun _ ↦ rfl⟩,
     fun ⟨φ, hm⟩ ↦ ⟨φ.symm, fun w ↦ by
       have hw := hm (φ.symm w); rw [RelIso.apply_symm_apply] at hw; exact hw.symm⟩,
     fun ⟨φ₁, hm₁⟩ ⟨φ₂, hm₂⟩ ↦ ⟨φ₁.trans φ₂, fun v ↦ by rw [RelIso.trans_apply, hm₂, hm₁]⟩⟩

/-- Isomorphism classes of nonempty finite simple graphs with vertex marks in `X : Type u`. -/
def MarkedFiniteGraphClass (X : Type u) : Type u :=
  Quotient (SmallMarkedFiniteGraph.isoSetoid X)

private noncomputable def finPredEquiv {V : Type v} [Finite V] [Nonempty V] :
    V ≃ Fin (Nat.card V - 1 + 1) :=
  (Finite.equivFin V).trans (finCongr (Nat.sub_add_cancel Nat.card_pos).symm)

private noncomputable def toSmall {X : Type u} {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) : SmallMarkedFiniteGraph X :=
  let e := finPredEquiv (V := V)
  { predCard := Nat.card V - 1, graph := G.comap e.symm, mark := fun a ↦ x (e.symm a) }

private noncomputable def toSmallIso {X : Type u} {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) : G ≃g (toSmall G x).graph where
  toEquiv := finPredEquiv (V := V)
  map_rel_iff' := @fun _ _ ↦ by
    change G.Adj (finPredEquiv.symm (finPredEquiv _)) (finPredEquiv.symm (finPredEquiv _)) ↔ _
    simp

private lemma toSmallIso_mark {X : Type u} {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) (v : V) :
    (toSmall G x).mark (toSmallIso G x v) = x v :=
  congrArg x (finPredEquiv.symm_apply_apply v)

namespace MarkedFiniteGraphClass

/-- Constructs the unrooted mark-preserving isomorphism class of `(G, x)` on nonempty finite
`V`. -/
noncomputable def mk {X : Type u} {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) : MarkedFiniteGraphClass X :=
  Quotient.mk (SmallMarkedFiniteGraph.isoSetoid X) (toSmall G x)

@[simp]
theorem mk_eq_iff {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₂ : SimpleGraph V₂} {x₂ : V₂ → X} :
    mk G₁ x₁ = mk G₂ x₂ ↔ ∃ φ : G₁ ≃g G₂, ∀ v, x₂ (φ v) = x₁ v := by
  change Quotient.mk (SmallMarkedFiniteGraph.isoSetoid X) _ =
    Quotient.mk (SmallMarkedFiniteGraph.isoSetoid X) _ ↔ _
  rw [Quotient.eq]
  let e₁ := toSmallIso G₁ x₁; let e₂ := toSmallIso G₂ x₂
  have hm₁ := toSmallIso_mark G₁ x₁; have hm₂ := toSmallIso_mark G₂ x₂
  refine ⟨fun ⟨ψ, hm⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm, fun v ↦ ?_⟩,
    fun ⟨φ, hm⟩ ↦ ⟨(e₁.symm.trans φ).trans e₂, fun u ↦ ?_⟩⟩
  · have h2 := hm₂ (e₂.symm (ψ (e₁ v))); rw [RelIso.apply_symm_apply] at h2
    exact h2.symm.trans ((hm (e₁ v)).trans (hm₁ v))
  · have h1 := hm₁ (e₁.symm u); rw [RelIso.apply_symm_apply] at h1
    exact (hm₂ (φ (e₁.symm u))).trans ((hm (e₁.symm u)).trans h1.symm)

/-- Rewrites `mk G₁ x₁` along a graph isomorphism `φ : G₁ ≃g G₂` by pulling marks back along
`φ.symm`. -/
theorem mk_eq_comp_symm {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (x₁ : V₁ → X) (φ : G₁ ≃g G₂) :
    mk G₁ x₁ = mk G₂ (fun u ↦ x₁ (φ.symm u)) :=
  mk_eq_iff.mpr ⟨φ, fun v ↦ congrArg x₁ (φ.symm_apply_apply v)⟩

/-- Induction principle for `MarkedFiniteGraphClass X`, providing a `Fintype`, `DecidableEq`,
`Nonempty`, and `LocallyFinite` representative in `Type`. -/
theorem ind {X : Type u} {motive : MarkedFiniteGraphClass X → Prop}
    (hmk : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [G.LocallyFinite] (x : V → X), motive (mk G x))
    (g : MarkedFiniteGraphClass X) : motive g := by
  refine Quotient.ind (fun R ↦ ?_) g
  rw [show Quotient.mk (SmallMarkedFiniteGraph.isoSetoid X) R = mk R.graph R.mark from
    Quotient.sound ⟨toSmallIso R.graph R.mark, toSmallIso_mark R.graph R.mark⟩]
  let _ : DecidableRel R.graph.Adj := Classical.decRel R.graph.Adj
  exact hmk (Fin (R.predCard + 1)) R.graph R.mark

/-- Lifts an unrooted mark-preserving isomorphism-invariant map to `MarkedFiniteGraphClass X`. -/
def lift {X : Type u} {α : Sort w}
    (f : ∀ {V : Type} [Fintype V] [Nonempty V], SimpleGraph V → (V → X) → α)
    (hf : ∀ {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
      {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₂ : SimpleGraph V₂} {x₂ : V₂ → X},
      (∃ φ : G₁ ≃g G₂, ∀ v, x₂ (φ v) = x₁ v) → f G₁ x₁ = f G₂ x₂)
    (g : MarkedFiniteGraphClass X) : α :=
  Quotient.lift (s := SmallMarkedFiniteGraph.isoSetoid X)
    (fun R ↦ f R.graph R.mark) (fun _ _ h ↦ hf h) g

@[simp]
theorem lift_mk {X : Type u} {α : Sort w}
    (f : ∀ {V : Type} [Fintype V] [Nonempty V], SimpleGraph V → (V → X) → α)
    (hf : ∀ {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
      {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₂ : SimpleGraph V₂} {x₂ : V₂ → X},
      (∃ φ : G₁ ≃g G₂, ∀ v, x₂ (φ v) = x₁ v) → f G₁ x₁ = f G₂ x₂)
    {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (x : V → X) :
    lift f hf (mk G x) = f G x :=
  (hf ⟨toSmallIso G x, toSmallIso_mark G x⟩).symm

/-- Binary lift of an unrooted isomorphism-invariant operation on `MarkedFiniteGraphClass`. -/
def lift₂ {X : Type u} {Y : Type z} {α : Sort w}
    (f : ∀ {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂],
      SimpleGraph V₁ → (V₁ → X) → SimpleGraph V₂ → (V₂ → Y) → α)
    (hf : ∀ {V₁ V₁' V₂ V₂' : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₁'] [Nonempty V₁']
      [Fintype V₂] [Nonempty V₂] [Fintype V₂'] [Nonempty V₂']
      {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₁' : SimpleGraph V₁'} {x₁' : V₁' → X}
      {G₂ : SimpleGraph V₂} {x₂ : V₂ → Y} {G₂' : SimpleGraph V₂'} {x₂' : V₂' → Y},
      (∃ φ₁ : G₁ ≃g G₁', ∀ v, x₁' (φ₁ v) = x₁ v) →
      (∃ φ₂ : G₂ ≃g G₂', ∀ v, x₂' (φ₂ v) = x₂ v) → f G₁ x₁ G₂ x₂ = f G₁' x₁' G₂' x₂')
    (g₁ : MarkedFiniteGraphClass X) (g₂ : MarkedFiniteGraphClass Y) : α :=
  Quotient.lift₂ (s₁ := SmallMarkedFiniteGraph.isoSetoid X)
    (s₂ := SmallMarkedFiniteGraph.isoSetoid Y)
    (fun R₁ R₂ ↦ f R₁.graph R₁.mark R₂.graph R₂.mark) (fun _ _ _ _ h₁ h₂ ↦ hf h₁ h₂) g₁ g₂

@[simp]
theorem lift₂_mk {X : Type u} {Y : Type z} {α : Sort w}
    (f : ∀ {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂],
      SimpleGraph V₁ → (V₁ → X) → SimpleGraph V₂ → (V₂ → Y) → α)
    (hf : ∀ {V₁ V₁' V₂ V₂' : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₁'] [Nonempty V₁']
      [Fintype V₂] [Nonempty V₂] [Fintype V₂'] [Nonempty V₂']
      {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₁' : SimpleGraph V₁'} {x₁' : V₁' → X}
      {G₂ : SimpleGraph V₂} {x₂ : V₂ → Y} {G₂' : SimpleGraph V₂'} {x₂' : V₂' → Y},
      (∃ φ₁ : G₁ ≃g G₁', ∀ v, x₁' (φ₁ v) = x₁ v) →
      (∃ φ₂ : G₂ ≃g G₂', ∀ v, x₂' (φ₂ v) = x₂ v) → f G₁ x₁ G₂ x₂ = f G₁' x₁' G₂' x₂')
    {V₁ V₂ : Type} [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → Y) :
    lift₂ f hf (mk G₁ x₁) (mk G₂ x₂) = f G₁ x₁ G₂ x₂ :=
  (hf ⟨toSmallIso G₁ x₁, toSmallIso_mark G₁ x₁⟩ ⟨toSmallIso G₂ x₂, toSmallIso_mark G₂ x₂⟩).symm

/-- Number of vertices of a nonempty finite marked graph class. -/
def card {X : Type u} (g : MarkedFiniteGraphClass X) : ℕ :=
  Quotient.lift (s := SmallMarkedFiniteGraph.isoSetoid X) (fun R ↦ R.predCard + 1)
    (fun _ _ ⟨φ, _⟩ ↦ by simpa using Fintype.card_congr φ.toEquiv) g

@[simp]
theorem card_mk {X : Type u} {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) : (mk G x).card = Nat.card V :=
  Nat.sub_add_cancel Nat.card_pos

/-- Cardinality of `MarkedFiniteGraphClass.mk` on a `Fintype` vertex set. -/
theorem card_mk_fintype {X : Type u} {V : Type v} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) : (mk G x).card = Fintype.card V := by
  rw [card_mk, Nat.card_eq_fintype_card]

/-- Every `MarkedFiniteGraphClass` has positive vertex cardinality. -/
theorem card_pos {X : Type u} (g : MarkedFiniteGraphClass X) : 0 < g.card := by
  induction g using ind with | _ V G x => rw [card_mk]; exact Nat.card_pos

/-- Functorial pushforward of vertex marks on `MarkedFiniteGraphClass` along `f : X → Y`. -/
def mapMarks {X : Type u} {Y : Type w} (f : X → Y) (g : MarkedFiniteGraphClass X) :
    MarkedFiniteGraphClass Y :=
  Quotient.lift (s := SmallMarkedFiniteGraph.isoSetoid X)
    (fun R ↦ Quotient.mk (SmallMarkedFiniteGraph.isoSetoid Y) { R with mark := f ∘ R.mark })
    (fun _ _ ⟨φ, hm⟩ ↦ Quotient.sound ⟨φ, fun v ↦ congrArg f (hm v)⟩) g

@[simp] theorem mapMarks_mk {X : Type u} {Y : Type w} {V : Type v} [Finite V] [Nonempty V]
    (f : X → Y) (G : SimpleGraph V) (x : V → X) : (mk G x).mapMarks f = mk G (f ∘ x) := by rfl

@[simp] theorem mapMarks_id {X : Type u} (g : MarkedFiniteGraphClass X) : g.mapMarks id = g := by
  induction g using ind with | _ => simp

@[simp] theorem mapMarks_comp {X : Type u} {Y : Type w} {Z : Type z}
    (f₂ : Y → Z) (f₁ : X → Y) (g : MarkedFiniteGraphClass X) :
    (g.mapMarks f₁).mapMarks f₂ = g.mapMarks (f₂ ∘ f₁) := by
  induction g using ind with | _ => simp [Function.comp_assoc]

@[simp] theorem card_mapMarks {X : Type u} {Y : Type w} (f : X → Y) (g : MarkedFiniteGraphClass X) :
    (g.mapMarks f).card = g.card := by
  induction g using ind with | _ => simp

end MarkedFiniteGraphClass

/-- Isomorphism classes of nonempty finite unmarked simple graphs. -/
abbrev FiniteGraphClass : Type := MarkedFiniteGraphClass Unit

namespace FiniteGraphClass

/-- Constructs the isomorphism class of a nonempty finite unmarked simple graph `G`. -/
noncomputable def mk {V : Type v} [Finite V] [Nonempty V] (G : SimpleGraph V) : FiniteGraphClass :=
  MarkedFiniteGraphClass.mk G (fun _ ↦ ())

/-- Definitional unfolding of `FiniteGraphClass.mk`. -/
theorem mk_def {V : Type v} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    mk G = MarkedFiniteGraphClass.mk G (fun _ ↦ ()) := by rfl

@[simp] theorem mk_eq_iff {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    mk G₁ = mk G₂ ↔ Nonempty (G₁ ≃g G₂) := by
  rw [mk_def, mk_def, MarkedFiniteGraphClass.mk_eq_iff]
  exact ⟨fun ⟨φ, _⟩ ↦ ⟨φ⟩, fun ⟨φ⟩ ↦ ⟨φ, fun _ ↦ rfl⟩⟩

/-- Induction principle for `FiniteGraphClass`. -/
theorem ind {motive : FiniteGraphClass → Prop}
    (hmk : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [G.LocallyFinite], motive (mk G))
    (g : FiniteGraphClass) : motive g := by
  induction g using MarkedFiniteGraphClass.ind with | _ V G x =>
    rw [show x = fun _ ↦ () from funext fun _ ↦ Subsingleton.elim _ _, ← mk_def]; exact hmk V G

@[simp] theorem card_mk {V : Type v} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (mk G).card = Nat.card V :=
  MarkedFiniteGraphClass.card_mk G _

end FiniteGraphClass

namespace MarkedFiniteGraphClass

/-- Forgets the vertex marks of a `MarkedFiniteGraphClass X`, yielding `FiniteGraphClass`. -/
def forgetMarks {X : Type u} (g : MarkedFiniteGraphClass X) : FiniteGraphClass :=
  g.mapMarks (fun _ ↦ ())

/-- Definitional unfolding of `MarkedFiniteGraphClass.forgetMarks`. -/
theorem forgetMarks_def {X : Type u} (g : MarkedFiniteGraphClass X) :
    g.forgetMarks = g.mapMarks (fun _ ↦ ()) := by rfl

@[simp] theorem forgetMarks_mk {X : Type u} {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) : (mk G x).forgetMarks = FiniteGraphClass.mk G := by
  simp [forgetMarks_def, FiniteGraphClass.mk_def, Function.comp_def]

@[simp] theorem card_forgetMarks {X : Type u} (g : MarkedFiniteGraphClass X) :
    g.forgetMarks.card = g.card :=
  g.card_mapMarks _

end MarkedFiniteGraphClass

private noncomputable def unrootOptionRaw {X : Type u} {V : Type} (G : SimpleGraph V)
    [hLF : G.LocallyFinite] (hconn : G.Connected) (_ : V) (x : V → X) :
    Option (MarkedFiniteGraphClass X) :=
  let _ := hLF
  let _ := Classical.propDecidable
  if _ : Finite V then
    let _ : Nonempty V := hconn.nonempty
    some (MarkedFiniteGraphClass.mk G x)
  else none

private lemma unrootOptionRaw_congr {X : Type u} {V₁ V₂ : Type}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁} {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X}
    (h : ∃ φ : G₁ ≃g G₂, φ o₁ = o₂ ∧ ∀ v, x₂ (φ v) = x₁ v) :
    unrootOptionRaw G₁ h₁ o₁ x₁ = unrootOptionRaw G₂ h₂ o₂ x₂ := by
  obtain ⟨φ, _, hm⟩ := h
  classical
  dsimp only [unrootOptionRaw]
  by_cases hf₁ : Finite V₁
  · have : Finite V₂ := Finite.of_equiv V₁ φ.toEquiv
    let _ : Nonempty V₁ := h₁.nonempty; let _ : Nonempty V₂ := h₂.nonempty
    simp [hf₁, this, MarkedFiniteGraphClass.mk_eq_iff.mpr ⟨φ, hm⟩]
  · have : ¬ Finite V₂ := fun h2 ↦ hf₁ (Finite.of_equiv V₂ φ.symm.toEquiv)
    simp [hf₁, this]

private noncomputable def unrootOption {X : Type u} (q : MarkedRootedGraphClass X) :
    Option (MarkedFiniteGraphClass X) :=
  MarkedRootedGraphClass.lift unrootOptionRaw unrootOptionRaw_congr q

private lemma unrootOption_mk {X : Type u} {V : Type} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X) :
    unrootOption (MarkedRootedGraphClass.mk G hconn o x) =
      (let _ : Nonempty V := hconn.nonempty; some (MarkedFiniteGraphClass.mk G x)) := by
  refine (MarkedRootedGraphClass.lift_mk unrootOptionRaw unrootOptionRaw_congr G hconn o x).trans
    ?_
  classical
  simp [unrootOptionRaw, ‹Finite V›]

/-- Forgets the distinguished root of a finite marked rooted graph class, producing its unrooted
`MarkedFiniteGraphClass X`. -/
noncomputable def LocalLimit.MarkedRootedGraphClass.unroot {X : Type u}
    {q : MarkedRootedGraphClass X} (hq : q.IsFiniteGraph) : MarkedFiniteGraphClass X :=
  (unrootOption q).get <| by
    revert hq; induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
      intro hq; have : Finite V := (MarkedRootedGraphClass.isFiniteGraph_mk_iff G hconn o x).mp hq
      rw [unrootOption_mk]; rfl

@[simp]
theorem LocalLimit.MarkedRootedGraphClass.unroot_mk {X : Type u} {V : Type v} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X)
    (hq : (MarkedRootedGraphClass.mk G hconn o x).IsFiniteGraph) :
    (MarkedRootedGraphClass.mk G hconn o x).unroot hq =
      (let _ : Nonempty V := hconn.nonempty; MarkedFiniteGraphClass.mk G x) := by
  let _ : Nonempty V := hconn.nonempty
  obtain ⟨S, H, hLF, hc, r, y, heq⟩ := (MarkedRootedGraphClass.mk G hconn o x).exists_nat_rep
  let _ : H.LocallyFinite := hLF; obtain ⟨φ, _, hm⟩ := MarkedRootedGraphClass.mk_eq_iff.mp heq
  have : Finite S := Finite.of_equiv V φ.symm.toEquiv; let _ : Nonempty S := hc.nonempty
  refine Option.get_of_eq_some _ ?_; rw [← heq, unrootOption_mk]
  exact congrArg some (MarkedFiniteGraphClass.mk_eq_iff.mpr ⟨φ, hm⟩)

private lemma toSmall_pullback_iso {X : Type u} {V : Type v} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (x : V → X) :
    let R := toSmall G x; let φ := (toSmallIso G x).symm
    R.predCard + 1 = Fintype.card V ∧ ∀ w, x (φ w) = R.mark w := by
  intro R φ; refine ⟨by simpa [Fintype.card_fin] using Fintype.card_congr φ.toEquiv, fun w ↦ ?_⟩
  have h1 := toSmallIso_mark G x (φ w); change R.mark (toSmallIso G x (φ w)) = x (φ w) at h1
  rw [RelIso.apply_symm_apply] at h1; exact h1.symm

end FiniteCarrier

section FiniteMetric

variable {X : Type u} [PseudoMetricSpace X]

private noncomputable def isoFinCost {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (x₁ : V₁ → X) (x₂ : V₂ → X) (φ : G₁ ≃g G₂) : ℝ :=
  ⨆ v : V₁, Dist.dist (x₁ v) (x₂ (φ v))

private lemma isoFinCost_nonneg {V₁ : Type v₁} {V₂ : Type v₂} [Finite V₁] [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (x₁ : V₁ → X) (x₂ : V₂ → X) (φ : G₁ ≃g G₂) :
    0 ≤ isoFinCost x₁ x₂ φ :=
  le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary V₁) dist_nonneg

private noncomputable def rawFiniteDist {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X) : ℝ := by
  classical exact if Nonempty (G₁ ≃g G₂) then min 1 (⨅ φ : G₁ ≃g G₂, isoFinCost x₁ x₂ φ) else 1

private lemma exists_iso_eq_rawFiniteDist {V₁ : Type v₁} {V₂ : Type v₂} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (x₁ : V₁ → X) (x₂ : V₂ → X)
    (h : Nonempty (G₁ ≃g G₂)) :
    ∃ φ : G₁ ≃g G₂, min 1 (isoFinCost x₁ x₂ φ) = rawFiniteDist G₁ x₁ G₂ x₂ := by
  classical
  have : Finite (G₁ ≃g G₂) :=
    Finite.of_injective (fun φ : G₁ ≃g G₂ ↦ (φ : V₁ → V₂)) fun _ _ h ↦ RelIso.ext (congrFun h)
  obtain ⟨φ₀, hφ₀⟩ := Finite.exists_min (fun φ : G₁ ≃g G₂ ↦ isoFinCost x₁ x₂ φ)
  refine ⟨φ₀, ?_⟩; simp only [rawFiniteDist, h, ↓reduceIte]
  exact congrArg (min 1) (le_antisymm (le_ciInf hφ₀) (ciInf_le (Set.finite_range _).bddBelow φ₀))

private lemma rawFiniteDist_le_of_iso {V₁ : Type v₁} {V₂ : Type v₂} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (x₁ : V₁ → X) (x₂ : V₂ → X) (φ : G₁ ≃g G₂) :
    rawFiniteDist G₁ x₁ G₂ x₂ ≤ min 1 (isoFinCost x₁ x₂ φ) := by
  have : Finite (G₁ ≃g G₂) :=
    Finite.of_injective (fun φ : G₁ ≃g G₂ ↦ (φ : V₁ → V₂)) fun _ _ h ↦ RelIso.ext (congrFun h)
  classical unfold rawFiniteDist
  split_ifs with h
  · exact min_le_min_left 1 (ciInf_le (Set.finite_range _).bddBelow φ)
  · exact (h ⟨φ⟩).elim

private lemma rawFiniteDist_nonneg {V₁ : Type v₁} {V₂ : Type v₂} [Finite V₁] [Nonempty V₁]
    [Finite V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X) :
    0 ≤ rawFiniteDist G₁ x₁ G₂ x₂ := by
  by_cases h : Nonempty (G₁ ≃g G₂)
  · obtain ⟨φ₀, hφ₀⟩ := exists_iso_eq_rawFiniteDist x₁ x₂ h
    rw [← hφ₀]; exact le_min zero_le_one (isoFinCost_nonneg x₁ x₂ φ₀)
  · classical simp [rawFiniteDist, h]

private lemma rawFiniteDist_le_one {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X) :
    rawFiniteDist G₁ x₁ G₂ x₂ ≤ 1 := by
  classical unfold rawFiniteDist; split_ifs; exacts [min_le_left _ _, le_rfl]

private lemma rawFiniteDist_symm_le {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X) :
    rawFiniteDist G₁ x₁ G₂ x₂ ≤ rawFiniteDist G₂ x₂ G₁ x₁ := by
  by_cases h : Nonempty (G₂ ≃g G₁)
  · obtain ⟨φ, hφ⟩ := exists_iso_eq_rawFiniteDist x₂ x₁ h
    refine (rawFiniteDist_le_of_iso x₁ x₂ φ.symm).trans
      (hφ ▸ min_le_min_left 1 (ciSup_le fun v ↦ ?_))
    have heq : Dist.dist (x₁ v) (x₂ (φ.symm v)) = Dist.dist (x₂ (φ.symm v)) (x₁ (φ (φ.symm v))) :=
      by rw [RelIso.apply_symm_apply]; exact _root_.dist_comm _ _
    exact heq ▸ le_ciSup (f := fun w ↦ Dist.dist (x₂ w) (x₁ (φ w)))
      (Set.finite_range _).bddAbove (φ.symm v)
  · classical rw [show rawFiniteDist G₂ x₂ G₁ x₁ = 1 by simp [rawFiniteDist, h]]
    exact rawFiniteDist_le_one G₁ x₁ G₂ x₂

private lemma rawFiniteDist_symm {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X) :
    rawFiniteDist G₁ x₁ G₂ x₂ = rawFiniteDist G₂ x₂ G₁ x₁ :=
  le_antisymm (rawFiniteDist_symm_le G₁ x₁ G₂ x₂) (rawFiniteDist_symm_le G₂ x₂ G₁ x₁)

private lemma rawFiniteDist_triangle {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type w}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂] [Finite V₃]
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X)
    (G₃ : SimpleGraph V₃) (x₃ : V₃ → X) :
    rawFiniteDist G₁ x₁ G₃ x₃ ≤ rawFiniteDist G₁ x₁ G₂ x₂ + rawFiniteDist G₂ x₂ G₃ x₃ := by
  classical
  by_cases h₁₂ : Nonempty (G₁ ≃g G₂); swap
  · rw [show rawFiniteDist G₁ x₁ G₂ x₂ = 1 by simp [rawFiniteDist, h₁₂]]
    linarith [rawFiniteDist_le_one G₁ x₁ G₃ x₃, rawFiniteDist_nonneg G₂ x₂ G₃ x₃]
  by_cases h₂₃ : Nonempty (G₂ ≃g G₃); swap
  · rw [show rawFiniteDist G₂ x₂ G₃ x₃ = 1 by simp [rawFiniteDist, h₂₃]]
    linarith [rawFiniteDist_le_one G₁ x₁ G₃ x₃, rawFiniteDist_nonneg G₁ x₁ G₂ x₂]
  obtain ⟨φ₁, hφ₁⟩ := exists_iso_eq_rawFiniteDist x₁ x₂ h₁₂
  obtain ⟨φ₂, hφ₂⟩ := exists_iso_eq_rawFiniteDist x₂ x₃ h₂₃
  rw [← hφ₁, ← hφ₂]; refine (rawFiniteDist_le_of_iso x₁ x₃ (φ₁.trans φ₂)).trans ?_
  by_cases hc : 1 ≤ min 1 (isoFinCost x₁ x₂ φ₁) + min 1 (isoFinCost x₂ x₃ φ₂)
  · exact (min_le_left _ _).trans hc
  · push Not at hc
    have hc₁ : isoFinCost x₁ x₂ φ₁ < 1 := by
      by_contra h1; push Not at h1
      linarith [min_eq_left h1, le_min zero_le_one (isoFinCost_nonneg x₂ x₃ φ₂)]
    have hc₂ : isoFinCost x₂ x₃ φ₂ < 1 := by
      by_contra h2; push Not at h2
      linarith [min_eq_left h2, le_min zero_le_one (isoFinCost_nonneg x₁ x₂ φ₁)]
    rw [min_eq_right hc₁.le, min_eq_right hc₂.le]
    exact min_le_of_right_le (ciSup_le fun v ↦ (dist_triangle _ (x₂ (φ₁ v)) _).trans
      (add_le_add
        (le_ciSup (f := fun u ↦ Dist.dist (x₁ u) (x₂ (φ₁ u))) (Set.finite_range _).bddAbove v)
        (le_ciSup (f := fun w ↦ Dist.dist (x₂ w) (x₃ (φ₂ w)))
          (Set.finite_range _).bddAbove (φ₁ v))))

private lemma rawFiniteDist_zero_of_iso {W₁ : Type v₁} {W₂ : Type v₂}
    [Finite W₁] [Nonempty W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {y₁ : W₁ → X} {H₂ : SimpleGraph W₂} {y₂ : W₂ → X}
    (φ : H₁ ≃g H₂) (hm : ∀ v, y₂ (φ v) = y₁ v) : rawFiniteDist H₁ y₁ H₂ y₂ = 0 :=
  le_antisymm ((rawFiniteDist_le_of_iso y₁ y₂ φ).trans
    (min_le_of_right_le (ciSup_le fun v ↦ by rw [hm v]; exact (_root_.dist_self _).le)))
    (rawFiniteDist_nonneg H₁ y₁ H₂ y₂)

private lemma rawFiniteDist_congr {V₁ : Type v₁} {V₁' : Type v₂} {V₂ : Type w} {V₂' : Type z}
    [Finite V₁] [Nonempty V₁] [Finite V₁'] [Nonempty V₁']
    [Finite V₂] [Nonempty V₂] [Finite V₂'] [Nonempty V₂']
    {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₁' : SimpleGraph V₁'} {x₁' : V₁' → X}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → X} {G₂' : SimpleGraph V₂'} {x₂' : V₂' → X}
    (h₁ : ∃ φ₁ : G₁ ≃g G₁', ∀ v, x₁' (φ₁ v) = x₁ v)
    (h₂ : ∃ φ₂ : G₂ ≃g G₂', ∀ v, x₂' (φ₂ v) = x₂ v) :
    rawFiniteDist G₁ x₁ G₂ x₂ = rawFiniteDist G₁' x₁' G₂' x₂' := by
  obtain ⟨φ₁, hm₁⟩ := h₁; obtain ⟨φ₂, hm₂⟩ := h₂
  have e1 := rawFiniteDist_zero_of_iso φ₁ hm₁; have e2 := rawFiniteDist_zero_of_iso φ₂ hm₂
  have e1' : rawFiniteDist G₁' x₁' G₁ x₁ = 0 := by rw [rawFiniteDist_symm, e1]
  have e2' : rawFiniteDist G₂' x₂' G₂ x₂ = 0 := by rw [rawFiniteDist_symm, e2]
  linarith [rawFiniteDist_triangle G₁ x₁ G₁' x₁' G₂ x₂,
    rawFiniteDist_triangle G₁' x₁' G₂' x₂' G₂ x₂,
    rawFiniteDist_triangle G₁' x₁' G₁ x₁ G₂' x₂',
    rawFiniteDist_triangle G₁ x₁ G₂ x₂ G₂' x₂']

/-- Truncated unrooted isomorphism distance on `MarkedFiniteGraphClass X`. -/
noncomputable def MarkedFiniteGraphClass.finiteDist (g₁ g₂ : MarkedFiniteGraphClass X) : ℝ :=
  Quotient.lift₂ (s₁ := SmallMarkedFiniteGraph.isoSetoid X)
    (s₂ := SmallMarkedFiniteGraph.isoSetoid X)
    (fun R₁ R₂ ↦ rawFiniteDist R₁.graph R₁.mark R₂.graph R₂.mark)
    (fun _ _ _ _ h₁ h₂ ↦ rawFiniteDist_congr h₁ h₂) g₁ g₂

private lemma finiteDist_mk {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) (x₂ : V₂ → X) :
    (MarkedFiniteGraphClass.mk G₁ x₁).finiteDist (MarkedFiniteGraphClass.mk G₂ x₂) =
      rawFiniteDist G₁ x₁ G₂ x₂ :=
  (rawFiniteDist_congr
    ⟨toSmallIso G₁ x₁, toSmallIso_mark G₁ x₁⟩ ⟨toSmallIso G₂ x₂, toSmallIso_mark G₂ x₂⟩).symm

/-- Pseudometric space structure on `MarkedFiniteGraphClass X` given by `finiteDist`. -/
noncomputable instance instPseudoMetricSpaceMarkedFiniteGraphClass :
    PseudoMetricSpace (MarkedFiniteGraphClass X) where
  dist := MarkedFiniteGraphClass.finiteDist
  dist_self g := by
    induction g using MarkedFiniteGraphClass.ind with | _ V G x =>
      exact (finiteDist_mk G x G x).trans (rawFiniteDist_zero_of_iso Iso.refl fun _ ↦ rfl)
  dist_comm g₁ g₂ := by
    induction g₁ using MarkedFiniteGraphClass.ind with | _ V₁ G₁ x₁ =>
      induction g₂ using MarkedFiniteGraphClass.ind with | _ V₂ G₂ x₂ =>
        rw [finiteDist_mk, finiteDist_mk]; exact rawFiniteDist_symm G₁ x₁ G₂ x₂
  dist_triangle g₁ g₂ g₃ := by
    induction g₁ using MarkedFiniteGraphClass.ind with | _ V₁ G₁ x₁ =>
      induction g₂ using MarkedFiniteGraphClass.ind with | _ V₂ G₂ x₂ =>
        induction g₃ using MarkedFiniteGraphClass.ind with | _ V₃ G₃ x₃ =>
          rw [finiteDist_mk, finiteDist_mk, finiteDist_mk]
          exact rawFiniteDist_triangle G₁ x₁ G₂ x₂ G₃ x₃

end FiniteMetric

section FiniteMetricStrict

/-- Metric space structure on `MarkedFiniteGraphClass X` when `X` is a metric space. -/
noncomputable instance instMetricSpaceMarkedFiniteGraphClass {X : Type u} [MetricSpace X] :
    MetricSpace (MarkedFiniteGraphClass X) where
  eq_of_dist_eq_zero {g₁ g₂} h := by
    induction g₁ using MarkedFiniteGraphClass.ind with | _ V₁ G₁ x₁ =>
      induction g₂ using MarkedFiniteGraphClass.ind with | _ V₂ G₂ x₂ =>
        change (MarkedFiniteGraphClass.mk G₁ x₁).finiteDist
          (MarkedFiniteGraphClass.mk G₂ x₂) = 0 at h
        rw [finiteDist_mk] at h
        have hne : Nonempty (G₁ ≃g G₂) := by
          classical by_contra he; simp [rawFiniteDist, he] at h
        obtain ⟨φ, hφ⟩ := exists_iso_eq_rawFiniteDist x₁ x₂ hne; rw [← hφ] at h
        have hc0 : isoFinCost x₁ x₂ φ = 0 := by
          rcases min_cases 1 (isoFinCost x₁ x₂ φ) with ⟨_, _⟩ | ⟨h2, _⟩
          · linarith
          · exact le_antisymm (h2.symm.trans h).le (isoFinCost_nonneg x₁ x₂ φ)
        refine MarkedFiniteGraphClass.mk_eq_iff.mpr ⟨φ, fun v ↦ ?_⟩
        have hv : Dist.dist (x₁ v) (x₂ (φ v)) ≤ 0 :=
          (le_ciSup (f := fun u ↦ Dist.dist (x₁ u) (x₂ (φ u)))
            (Set.finite_range _).bddAbove v).trans hc0.le
        exact (dist_eq_zero.mp (le_antisymm hv dist_nonneg)).symm

end FiniteMetricStrict

section FiniteMetric

variable {X : Type u} [PseudoMetricSpace X]

/-- Canonical Borel measurable space structure on `MarkedFiniteGraphClass X`. -/
noncomputable instance instMeasurableSpaceMarkedFiniteGraphClass :
    MeasurableSpace (MarkedFiniteGraphClass X) :=
  borel (MarkedFiniteGraphClass X)

/-- `MarkedFiniteGraphClass X` carries the Borel σ-algebra of its metric topology. -/
instance instBorelSpaceMarkedFiniteGraphClass : BorelSpace (MarkedFiniteGraphClass X) := ⟨rfl⟩

private lemma min_finset_pos {α : Type*} [Fintype α] [Nonempty α]
    (r : α → ℝ) (hr : ∀ a, 0 < r a) :
    let S : Finset ℝ := Finset.univ.image r
    0 < min 1 (S.min' (Finset.image_nonempty.mpr Finset.univ_nonempty)) := by
  intro S; refine lt_min zero_lt_one ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.min'_mem S _)
  rw [← ha]; exact hr a

namespace MarkedFiniteGraphClass

/-- The metric on `MarkedFiniteGraphClass X` is bounded above by `1`. -/
theorem dist_le_one (g₁ g₂ : MarkedFiniteGraphClass X) : Dist.dist g₁ g₂ ≤ 1 := by
  induction g₁ using ind with | _ V₁ G₁ x₁ =>
    induction g₂ using ind with | _ V₂ G₂ x₂ =>
      change (mk G₁ x₁).finiteDist (mk G₂ x₂) ≤ 1
      rw [finiteDist_mk]; exact rawFiniteDist_le_one G₁ x₁ G₂ x₂

/-- Same-graph Lipschitz bound: if `∀ v, dist (x v) (y v) ≤ C`, then `dist ≤ min 1 C`. -/
theorem dist_mk_le_min_one {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x y : V → X) {C : ℝ} (hxy : ∀ v : V, Dist.dist (x v) (y v) ≤ C) :
    Dist.dist (mk G x) (mk G y) ≤ min 1 C := by
  change (mk G x).finiteDist (mk G y) ≤ min 1 C; rw [finiteDist_mk]
  exact (rawFiniteDist_le_of_iso x y Iso.refl).trans (min_le_min_left 1 (ciSup_le hxy))

/-- Same-graph Lipschitz bound: if `∀ v, dist (x v) (y v) ≤ C`, then `dist ≤ C`. -/
theorem dist_mk_le_of_forall_dist_le {V : Type v} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x y : V → X) {C : ℝ} (hxy : ∀ v : V, Dist.dist (x v) (y v) ≤ C) :
    Dist.dist (mk G x) (mk G y) ≤ C :=
  (dist_mk_le_min_one G x y hxy).trans (min_le_right 1 C)

/-- For `ε ≤ 1`, `dist (mk G₁ x₁) (mk G₂ x₂) < ε` holds if and only if there exists a graph
isomorphism `φ : G₁ ≃g G₂` with pointwise mark discrepancy `< ε`. -/
theorem dist_lt_one_iff {V₁ : Type v₁} {V₂ : Type v₂}
    [Finite V₁] [Nonempty V₁] [Finite V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {x₁ : V₁ → X} {G₂ : SimpleGraph V₂} {x₂ : V₂ → X}
    {ε : ℝ} (hε : ε ≤ 1) :
    Dist.dist (mk G₁ x₁) (mk G₂ x₂) < ε ↔
      ∃ φ : G₁ ≃g G₂, ∀ v : V₁, Dist.dist (x₁ v) (x₂ (φ v)) < ε := by
  change (mk G₁ x₁).finiteDist (mk G₂ x₂) < ε ↔ _; rw [finiteDist_mk]
  refine ⟨fun hlt ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · have hne : Nonempty (G₁ ≃g G₂) := by
      classical by_contra he; simp [rawFiniteDist, he] at hlt; linarith
    obtain ⟨φ, hφ⟩ := exists_iso_eq_rawFiniteDist x₁ x₂ hne; rw [← hφ, min_lt_iff] at hlt
    have hc : isoFinCost x₁ x₂ φ < ε := hlt.resolve_left (not_lt.mpr hε)
    exact ⟨φ, fun v ↦ (le_ciSup (f := fun u ↦ Dist.dist (x₁ u) (x₂ (φ u)))
      (Set.finite_range _).bddAbove v).trans_lt hc⟩
  · obtain ⟨v₀, hv₀⟩ := Finite.exists_max (fun v : V₁ ↦ Dist.dist (x₁ v) (x₂ (φ v)))
    exact (rawFiniteDist_le_of_iso x₁ x₂ φ).trans_lt
      (min_lt_of_right_lt ((ciSup_le hv₀).trans_lt (hφ v₀)))

/-- Vertex cardinality `card : MarkedFiniteGraphClass X → ℕ` is locally constant, hence
continuous. -/
theorem continuous_card : Continuous (@card X) := by
  rw [continuous_iff_continuousAt]; intro g; rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
  filter_upwards [Metric.ball_mem_nhds g zero_lt_one] with g' hg'
  induction g' using ind with | _ V' G' x' => induction g using ind with | _ V G x =>
    obtain ⟨φ, _⟩ := (dist_lt_one_iff le_rfl).mp hg'
    rw [card_mk_fintype, card_mk_fintype]; exact Fintype.card_congr φ.toEquiv

/-- Every continuous map `f : X → Y` induces a continuous pushforward `mapMarks f` on
`MarkedFiniteGraphClass`. -/
theorem continuous_mapMarks {Y : Type w} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Continuous f) : Continuous (mapMarks f) := by
  classical
  rw [continuous_iff_continuousAt]; intro g
  induction g using ind with | _ V G x =>
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hδ_ex : ∀ v : V, ∃ δ > 0, ∀ a : X, Dist.dist a (x v) < δ →
        Dist.dist (f a) (f (x v)) < min ε 1 :=
      fun _ ↦ Metric.continuousAt_iff.mp hf.continuousAt (min ε 1) (lt_min hε zero_lt_one)
    let S : Finset ℝ := Finset.univ.image fun v : V ↦ (hδ_ex v).choose
    filter_upwards [Metric.ball_mem_nhds (mk G x)
      (min_finset_pos _ fun v ↦ (hδ_ex v).choose_spec.1)] with g' hg'
    induction g' using ind with | _ V' G' x' =>
      obtain ⟨φ, hφ⟩ := (dist_lt_one_iff (min_le_left 1 (S.min' _))).mp hg'
      rw [mapMarks_mk, mapMarks_mk]
      refine ((dist_lt_one_iff (min_le_right ε 1)).mpr ⟨φ, fun u ↦ ?_⟩).trans_le
        (min_le_left ε 1)
      exact (hδ_ex (φ u)).choose_spec.2 (x' u) ((hφ u).trans_le ((min_le_right 1 _).trans
        (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ (φ u))))))

/-- Forgetting marks on `MarkedFiniteGraphClass X` is continuous. -/
theorem continuous_forgetMarks : Continuous (@forgetMarks X) := continuous_mapMarks continuous_const

end MarkedFiniteGraphClass

private lemma edist_lt_card_of_connected {V : Type v} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (o v : V) : G.edist o v < (Fintype.card V : ℕ∞) := by
  classical
  obtain ⟨p⟩ := hconn o v
  have hlen : p.bypass.length < Fintype.card V := by
    have hsup := p.bypass_isPath.support_nodup.length_le_card
    rw [Walk.length_support] at hsup; omega
  exact p.bypass.edist_le.trans_lt (Nat.cast_lt.mpr hlen)

private lemma globalIso_of_approxBallIso_card {V : Type v} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (x : V → X)
    {V' : Type w} {G' : SimpleGraph V'} [G'.LocallyFinite] (hconn' : G'.Connected)
    (o' : V') (x' : V' → X) {ε : ℝ}
    (hball : (MarkedRootedGraphClass.mk G' hconn' o' x').ApproxBallIso
      (MarkedRootedGraphClass.mk G hconn o x) (Fintype.card V) ε) :
    Finite V' ∧ ∃ ψ : G' ≃g G, ∀ z : V', Dist.dist (x' z) (x (ψ z)) < ε := by
  let N := Fintype.card V; rw [MarkedRootedGraphClass.approxBallIso_mk_iff] at hball
  obtain ⟨φ, hr, hd⟩ := hball
  have hltG' : ∀ u : G'.metricBall o' N, G'.edist o' u.1 < (N : ℕ∞) := fun u ↦ by
    have he := φ.edist_eq ⟨o', G'.self_mem_metricBall o' N⟩ u
    rw [hr, edist_induce_metricBall_eq, edist_induce_metricBall_eq] at he
    exact he.symm ▸ edist_lt_card_of_connected hconn o (φ u).1
  have hwalk : ∀ {a b : V'}, G'.Walk a b → a ∈ G'.metricBall o' N → b ∈ G'.metricBall o' N := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a c b hadj rest ih =>
      intro ha; refine ih (mem_metricBall_iff.mpr ?_)
      have ha' : G'.edist o' a + 1 ≤ (N : ℕ∞) := Order.add_one_le_of_lt (hltG' ⟨a, ha⟩)
      exact (G'.edist_triangle (v := a)).trans
        ((add_le_add_right (edist_eq_one_iff_adj.mpr hadj).le _).trans ha')
  have hall' : ∀ z : V', z ∈ G'.metricBall o' N := fun z ↦
    let ⟨p⟩ := hconn' o' z; hwalk p (G'.self_mem_metricBall o' N)
  have hall : ∀ v : V, v ∈ G.metricBall o N := fun v ↦
    mem_metricBall_iff.mpr (edist_lt_card_of_connected hconn o v).le
  have hfin' : Finite V' := by
    have := (G'.finite_metricBall o' N).to_subtype
    exact Finite.of_injective (fun z : V' ↦ (⟨z, hall' z⟩ : G'.metricBall o' N))
      fun _ _ h ↦ congrArg Subtype.val h
  let e' : G' ≃g G'.induce (G'.metricBall o' N) :=
    { toFun := fun z ↦ ⟨z, hall' z⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl, map_rel_iff' := Iff.rfl }
  let e : G.induce (G.metricBall o N) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hall v⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact ⟨hfin', (e'.trans φ).trans e, fun z ↦ hd ⟨z, hall' z⟩⟩

/-- The subset `{q : MarkedRootedGraphClass X | q.IsFiniteGraph}` of finite rooted graph classes
is open in the Benjamini–Schramm–Lacker local topology. -/
theorem LocalLimit.MarkedRootedGraphClass.isOpen_isFiniteGraph :
    IsOpen {q : MarkedRootedGraphClass X | q.IsFiniteGraph} := by
  rw [isOpen_iff_mem_nhds]; intro q hq; revert hq
  induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
    intro hq; have : Finite V := (MarkedRootedGraphClass.isFiniteGraph_mk_iff G hconn o x).mp hq
    let _ : Fintype V := Fintype.ofFinite V
    have hloc := MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp
      (Filter.tendsto_id (x := nhds (MarkedRootedGraphClass.mk G hconn o x)))
    rw [MarkedRootedGraphClass.tendstoLocally_def] at hloc
    filter_upwards [hloc (Fintype.card V) 1 zero_lt_one] with q' hq'
    induction q' using MarkedRootedGraphClass.ind with | _ V' G' hconn' o' x' =>
      exact (MarkedRootedGraphClass.isFiniteGraph_mk_iff G' hconn' o' x').mpr
        (globalIso_of_approxBallIso_card hconn o x hconn' o' x' hq').1

/-- Forgetting the root is continuous from the subtype `{q : MarkedRootedGraphClass X //
q.IsFiniteGraph}` into `MarkedFiniteGraphClass X`. -/
theorem LocalLimit.MarkedRootedGraphClass.continuous_unroot :
    Continuous (fun q : {q : MarkedRootedGraphClass X // q.IsFiniteGraph} ↦ q.1.unroot q.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨q, hq⟩; revert hq
  induction q using MarkedRootedGraphClass.ind with | _ V G hconn o x =>
    intro hq; have : Finite V := (MarkedRootedGraphClass.isFiniteGraph_mk_iff G hconn o x).mp hq
    let _ : Fintype V := Fintype.ofFinite V; let _ : Nonempty V := hconn.nonempty
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hloc := MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp
      (Filter.tendsto_id (x := nhds (MarkedRootedGraphClass.mk G hconn o x)))
    rw [MarkedRootedGraphClass.tendstoLocally_def] at hloc
    have hnhds : ∀ᶠ q' : {q : MarkedRootedGraphClass X // q.IsFiniteGraph} in
        nhds ⟨MarkedRootedGraphClass.mk G hconn o x, hq⟩,
        q'.1.ApproxBallIso (MarkedRootedGraphClass.mk G hconn o x) (Fintype.card V) (min ε 1) :=
      (continuous_subtype_val.tendsto ⟨MarkedRootedGraphClass.mk G hconn o x, hq⟩).eventually
        (hloc (Fintype.card V) (min ε 1) (lt_min hε zero_lt_one))
    filter_upwards [hnhds] with ⟨q', hq'⟩ hball; revert hq' hball
    induction q' using MarkedRootedGraphClass.ind with | _ V' G' hconn' o' x' =>
      intro hq' hball
      obtain ⟨_, ψ, hψ⟩ := globalIso_of_approxBallIso_card hconn o x hconn' o' x' hball
      let _ : Nonempty V' := hconn'.nonempty
      rw [MarkedRootedGraphClass.unroot_mk G' hconn' o' x' hq',
        MarkedRootedGraphClass.unroot_mk G hconn o x hq]
      exact ((MarkedFiniteGraphClass.dist_lt_one_iff (min_le_right ε 1)).mpr ⟨ψ, hψ⟩).trans_le
        (min_le_left ε 1)

end FiniteMetric

/-! ### 2. Empirical Rooted Component Averages, Measures, and Distinct Pairs -/

section EmpiricalMeasures

private lemma markedComponent_congr_iso {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {x₂ : V₂ → X}
    (φ : G₁ ≃g G₂) (hm : ∀ v, x₂ (φ v) = x₁ v) (v : V₁) :
    G₁.markedComponent x₁ v = G₂.markedComponent x₂ (φ v) := by
  rw [markedComponent_def, markedComponent_def, MarkedRootedGraphClass.mk_eq_iff]
  have hr : ∀ u : V₁, G₁.Reachable v u ↔ G₂.Reachable (φ v) (φ u) := fun u ↦
    ⟨fun ⟨p⟩ ↦ ⟨p.map φ.toHom⟩, fun ⟨q⟩ ↦
      ⟨(q.map φ.symm.toHom).copy (φ.symm_apply_apply v) (φ.symm_apply_apply u)⟩⟩
  refine ⟨{ toFun := fun u ↦ ⟨φ u.1, (hr u.1).mp u.2⟩
            invFun := fun w ↦ ⟨φ.symm w.1, by
              have h1 := (hr (φ.symm w.1)).mpr; rw [RelIso.apply_symm_apply] at h1; exact h1 w.2⟩
            left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
            right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1)
            map_rel_iff' := φ.map_rel_iff' }, Subtype.ext rfl, fun u ↦ hm u.1⟩

private lemma empAvg_congr {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Fintype V₁] [Fintype V₂] (h : MarkedRootedGraphClass X → ℝ)
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {x₂ : V₂ → X}
    (φ : G₁ ≃g G₂) (hm : ∀ v, x₂ (φ v) = x₁ v) :
    (Fintype.card V₁ : ℝ)⁻¹ * ∑ v : V₁, h (G₁.markedComponent x₁ v) =
      (Fintype.card V₂ : ℝ)⁻¹ * ∑ v : V₂, h (G₂.markedComponent x₂ v) := by
  rw [Fintype.card_congr φ.toEquiv]; congr 1
  exact Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ congrArg h (markedComponent_congr_iso φ hm v)

namespace MarkedFiniteGraphClass

/-- Empirical average of `h : MarkedRootedGraphClass X → ℝ` over the uniform root vertex. -/
noncomputable def empiricalAverage {X : Type u} (h : MarkedRootedGraphClass X → ℝ)
    (g : MarkedFiniteGraphClass X) : ℝ :=
  Quotient.lift (s := SmallMarkedFiniteGraph.isoSetoid X)
    (fun R ↦ by
      classical
      exact ((R.predCard + 1 : ℕ) : ℝ)⁻¹ * ∑ v, h (R.graph.markedComponent R.mark v))
    (fun _ _ ⟨φ, hm⟩ ↦ by classical simpa only [Fintype.card_fin] using empAvg_congr h φ hm) g

@[simp]
theorem empiricalAverage_mk {X : Type u} {V : Type v} (h : MarkedRootedGraphClass X → ℝ)
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) :
    (mk G x).empiricalAverage h =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, h (G.markedComponent x v) := by
  classical
  let R := toSmall G x; let φ := (toSmallIso G x).symm
  obtain ⟨hcard, hm⟩ := toSmall_pullback_iso G x
  change ((R.predCard + 1 : ℕ) : ℝ)⁻¹ * ∑ w, h (R.graph.markedComponent R.mark w) = _
  simpa only [Fintype.card_fin] using empAvg_congr h φ hm

/-- The empirical average of a constant function `c` equals `c`. -/
@[simp] theorem empiricalAverage_const {X : Type u} (c : ℝ) (g : MarkedFiniteGraphClass X) :
    g.empiricalAverage (fun _ ↦ c) = c := by
  induction g using ind with | _ V G x =>
    rw [empiricalAverage_mk]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]

/-- Pointwise bound on `|g.empiricalAverage h|` from a uniform bound on `|h|`. -/
theorem abs_empiricalAverage_le {X : Type u} (h : MarkedRootedGraphClass X → ℝ) {B : ℝ}
    (hB : ∀ q, |h q| ≤ B) (g : MarkedFiniteGraphClass X) : |g.empiricalAverage h| ≤ B := by
  induction g using ind with | _ V G x =>
    rw [empiricalAverage_mk, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
    calc (Fintype.card V : ℝ)⁻¹ * |∑ v : V, h (G.markedComponent x v)|
        ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, |h (G.markedComponent x v)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _ : V, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hB _) (by positivity)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]

/-- Functoriality of `empiricalAverage` under vertex-mark pushforwards `mapMarks f`. -/
theorem empiricalAverage_comp_mapMarks {X : Type u} {Y : Type w} (f : X → Y)
    (h : MarkedRootedGraphClass Y → ℝ) (g : MarkedFiniteGraphClass X) :
    (g.mapMarks f).empiricalAverage h =
      g.empiricalAverage (h ∘ MarkedRootedGraphClass.mapMarks f) := by
  induction g using ind with | _ V G x =>
    rw [mapMarks_mk, empiricalAverage_mk, empiricalAverage_mk]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ by
      change h (G.markedComponent (f ∘ x) v) = h ((G.markedComponent x v).mapMarks f)
      rw [markedComponent_def, markedComponent_def, MarkedRootedGraphClass.mapMarks_mk]; rfl

end MarkedFiniteGraphClass

private lemma continuous_markedComponent_of_isFinite {X : Type u} [PseudoMetricSpace X]
    {V : Type} [Finite V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    Continuous (fun x : V → X ↦ G.markedComponent x v) := by
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_all.mpr fun u ↦ (continuous_apply u).continuousAt.eventually
    (Metric.ball_mem_nhds (x u) (lt_min hε zero_lt_one))] with x' hx'
  have hcomp : ∀ y : V → X, G.markedComponent y v =
      MarkedRootedGraphClass.mk (G.induce {u : V | G.Reachable v u})
        (G.connected_induce_setOf_reachable v) ⟨v, Reachable.refl v⟩ (fun u ↦ y u.1) :=
    fun _ ↦ by rw [markedComponent_def]
  rw [hcomp x', hcomp x]
  have : Nonempty V := ⟨v⟩
  have hdist := MarkedRootedGraphClass.dist_mk_le_of_forall_dist_le
    (G.induce {u : V | G.Reachable v u}) (G.connected_induce_setOf_reachable v)
    ⟨v, Reachable.refl v⟩ (fun u ↦ x' u.1) (fun u ↦ x u.1)
    (C := ⨆ u : V, Dist.dist (x' u) (x u))
    (fun u ↦ le_ciSup (f := fun z : V ↦ Dist.dist (x' z) (x z)) (Set.finite_range _).bddAbove u.1)
  obtain ⟨u₀, hu₀⟩ := Finite.exists_max (fun u : V ↦ Dist.dist (x' u) (x u))
  exact hdist.trans_lt ((ciSup_le hu₀).trans_lt ((hx' u₀).trans_le (min_le_left ε 1)))

private lemma eventually_pullback_of_pi_nhds {X : Type u} [PseudoMetricSpace X]
    {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) (x : V → X)
    {α : Type*} [Finite α] [Nonempty α] (P : α → (V → X) → Prop)
    (hP : ∀ a, ∀ᶠ y in nhds x, P a y) :
    ∀ᶠ g' in nhds (MarkedFiniteGraphClass.mk G x),
      ∃ (V' : Type) (_ : Fintype V') (_ : Nonempty V') (G' : SimpleGraph V')
        (x' : V' → X) (φ : G' ≃g G),
        g' = MarkedFiniteGraphClass.mk G (fun u ↦ x' (φ.symm u)) ∧
        ∀ a, P a (fun u ↦ x' (φ.symm u)) := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype α := Fintype.ofFinite α
  have hδ_ex : ∀ a, ∃ δ > 0, ∀ y : V → X, (∀ u : V, Dist.dist (y u) (x u) < δ) → P a y := by
    intro a; have hUa : {y : V → X | P a y} ∈ nhds x := hP a
    rw [nhds_pi, Filter.mem_pi'] at hUa; obtain ⟨_, t, ht, hsub⟩ := hUa
    have hball := fun u : V ↦ Metric.mem_nhds_iff.mp (ht u)
    let Su : Finset ℝ := Finset.univ.image fun u ↦ (hball u).choose
    refine ⟨Su.min' (Finset.image_nonempty.mpr Finset.univ_nonempty), ?_,
      fun y hy ↦ hsub fun u _ ↦ ?_⟩
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.min'_mem Su _)
      rw [← hu]; exact (hball u).choose_spec.1
    · exact (hball u).choose_spec.2 ((hy u).trans_le
        (Finset.min'_le Su _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
  let S : Finset ℝ := Finset.univ.image fun a ↦ (hδ_ex a).choose
  filter_upwards [Metric.ball_mem_nhds (MarkedFiniteGraphClass.mk G x)
    (min_finset_pos _ fun a ↦ (hδ_ex a).choose_spec.1)] with g' hg'
  induction g' using MarkedFiniteGraphClass.ind with | _ V' G' x' =>
    have hg'' : Dist.dist (MarkedFiniteGraphClass.mk G' x') (MarkedFiniteGraphClass.mk G x) <
        min 1 (S.min' (Finset.image_nonempty.mpr Finset.univ_nonempty)) := hg'
    obtain ⟨φ, hφ⟩ := (MarkedFiniteGraphClass.dist_lt_one_iff (min_le_left 1 _)).mp hg''
    refine ⟨V', inferInstance, inferInstance, G', x', φ,
      MarkedFiniteGraphClass.mk_eq_comp_symm x' φ, fun a ↦ ?_⟩
    refine (hδ_ex a).choose_spec.2 _ fun u ↦ ?_
    have hu' := hφ (φ.symm u); rw [RelIso.apply_symm_apply] at hu'
    exact hu'.trans_le ((min_le_right 1 _).trans
      (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))

namespace MarkedFiniteGraphClass

/-- For any continuous observable `h : MarkedRootedGraphClass X → ℝ`, `g ↦ g.empiricalAverage h`
is continuous on `MarkedFiniteGraphClass X`. -/
theorem continuous_empiricalAverage {X : Type u} [PseudoMetricSpace X]
    {h : MarkedRootedGraphClass X → ℝ} (hh : Continuous h) :
    Continuous (empiricalAverage h) := by
  classical
  rw [continuous_iff_continuousAt]; intro g
  induction g using ind with | _ V G x =>
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hev := eventually_pullback_of_pi_nhds G x
      (fun v y ↦ |h (G.markedComponent y v) - h (G.markedComponent x v)| < ε) fun v ↦
        Metric.tendsto_nhds.mp ((hh.comp (continuous_markedComponent_of_isFinite G v)).tendsto x)
          ε hε
    filter_upwards [hev] with g' ⟨V', _, _, G', x', φ, hmk, hpt⟩
    rw [hmk, empiricalAverage_mk, empiricalAverage_mk, Real.dist_eq, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
    calc (Fintype.card V : ℝ)⁻¹ *
          |∑ v : V, (h (G.markedComponent (fun u ↦ x' (φ.symm u)) v) - h (G.markedComponent x v))|
        ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
            |h (G.markedComponent (fun u ↦ x' (φ.symm u)) v) - h (G.markedComponent x v)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ < (Fintype.card V : ℝ)⁻¹ * ∑ _ : V, ε :=
          mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun v _ ↦ hpt v) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]

end MarkedFiniteGraphClass

private lemma empMeas_congr {X : Type u} [PseudoMetricSpace X] {V₁ : Type v₁} {V₂ : Type v₂}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {x₂ : V₂ → X}
    (φ : G₁ ≃g G₂) (hm : ∀ v, x₂ (φ v) = x₁ v) :
    (Fintype.card V₁ : ℝ≥0∞)⁻¹ • ∑ v : V₁, Measure.dirac (G₁.markedComponent x₁ v) =
      (Fintype.card V₂ : ℝ≥0∞)⁻¹ • ∑ v : V₂, Measure.dirac (G₂.markedComponent x₂ v) := by
  rw [Fintype.card_congr φ.toEquiv]; congr 1
  exact Fintype.sum_equiv φ.toEquiv _ _ fun v ↦
    congrArg Measure.dirac (markedComponent_congr_iso φ hm v)

namespace MarkedFiniteGraphClass

/-- Empirical neighborhood distribution of `g : MarkedFiniteGraphClass X`. -/
noncomputable def empiricalMeasure {X : Type u} [PseudoMetricSpace X]
    (g : MarkedFiniteGraphClass X) : Measure (MarkedRootedGraphClass X) :=
  Quotient.lift (s := SmallMarkedFiniteGraph.isoSetoid X)
    (fun R ↦ by
      classical exact ((R.predCard + 1 : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ v, Measure.dirac (R.graph.markedComponent R.mark v))
    (fun _ _ ⟨φ, hm⟩ ↦ by classical simpa only [Fintype.card_fin] using empMeas_congr φ hm) g

@[simp]
theorem empiricalMeasure_mk {X : Type u} [PseudoMetricSpace X]
    {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) :
    (mk G x).empiricalMeasure =
      (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V, Measure.dirac (G.markedComponent x v) := by
  classical
  let R := toSmall G x; let φ := (toSmallIso G x).symm
  obtain ⟨hcard, hm⟩ := toSmall_pullback_iso G x
  change ((R.predCard + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ w, Measure.dirac (R.graph.markedComponent R.mark w) = _
  simpa only [Fintype.card_fin] using empMeas_congr φ hm

/-- The empirical neighborhood distribution `g.empiricalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEmpiricalMeasure {X : Type u} [PseudoMetricSpace X]
    (g : MarkedFiniteGraphClass X) : IsProbabilityMeasure g.empiricalMeasure := by
  refine ⟨?_⟩
  induction g using ind with | _ V G x =>
    rw [empiricalMeasure_mk, FunLike.coe_smul, Pi.smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul, tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _)

/-- Lebesgue integral against `g.empiricalMeasure` is the uniform average over vertices of `g`. -/
theorem lintegral_empiricalMeasure {X : Type u} [PseudoMetricSpace X]
    {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (x : V → X)
    {f : MarkedRootedGraphClass X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(mk G x).empiricalMeasure =
      (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ v : V, f (G.markedComponent x v) := by
  rw [empiricalMeasure_mk, lintegral_smul_measure, ← Measure.sum_fintype, lintegral_sum_measure,
    smul_eq_mul, tsum_fintype]
  exact congrArg (((Fintype.card V : ℝ≥0∞)⁻¹) * ·)
    (Finset.sum_congr rfl fun v _ ↦ lintegral_dirac' _ hf)

/-- Bochner integral of any continuous observable against `g.empiricalMeasure` equals
`g.empiricalAverage h`. -/
theorem integral_empiricalMeasure {X : Type u} [PseudoMetricSpace X]
    (g : MarkedFiniteGraphClass X) {h : MarkedRootedGraphClass X → ℝ} (hh : Continuous h) :
    ∫ q, h q ∂g.empiricalMeasure = g.empiricalAverage h := by
  induction g using ind with | _ V G x =>
    have hint : Integrable h (Measure.sum fun v : V ↦ Measure.dirac (G.markedComponent x v)) :=
      integrable_sum_measure (fun _ ↦ integrable_dirac' hh.stronglyMeasurable (by simp))
        (summable_of_ne_finset_zero (s := Finset.univ) fun v hv ↦ (hv (Finset.mem_univ v)).elim)
    rw [empiricalMeasure_mk, empiricalAverage_mk, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, ← Measure.sum_fintype, integral_sum_measure hint,
      tsum_fintype]
    exact congrArg (((Fintype.card V : ℝ)⁻¹) * ·) (Finset.sum_congr rfl fun v _ ↦
      integral_dirac' h (G.markedComponent x v) hh.stronglyMeasurable)

/-- The empirical measure map `g ↦ g.empiricalMeasure` is Borel measurable into the Giry space
`Measure (MarkedRootedGraphClass X)`. -/
theorem measurable_empiricalMeasure {X : Type u} [PseudoMetricSpace X] :
    Measurable (@empiricalMeasure X _) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set (MarkedRootedGraphClass X) | IsClosed s})
    borel_eq_generateFrom_isClosed (fun s hs t ht _ ↦ hs.inter ht) fun F hF ↦ ?_
  have hU_open : IsOpen Fᶜ := hF.isOpen_compl
  have hlsc : LowerSemicontinuous (fun g : MarkedFiniteGraphClass X ↦ g.empiricalMeasure Fᶜ) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro t; rw [isOpen_iff_mem_nhds]; intro g hg
    induction g using ind with | _ V G x =>
      change t < (mk G x).empiricalMeasure Fᶜ at hg
      rw [empiricalMeasure_mk, FunLike.coe_smul, Pi.smul_apply, ← Measure.sum_fintype,
        Measure.sum_apply _ hU_open.measurableSet, smul_eq_mul, tsum_fintype] at hg
      have hev := eventually_pullback_of_pi_nhds G x
        (fun v y ↦ G.markedComponent x v ∈ Fᶜ → G.markedComponent y v ∈ Fᶜ) fun v ↦ by
          by_cases hv : G.markedComponent x v ∈ Fᶜ
          · filter_upwards [(hU_open.preimage
              (continuous_markedComponent_of_isFinite G v)).mem_nhds hv] with y hy _ using hy
          · exact Filter.Eventually.of_forall fun _ h ↦ (hv h).elim
      filter_upwards [hev] with g' ⟨V', _, _, G', x', φ, hmk, hpt⟩
      change t < g'.empiricalMeasure Fᶜ
      rw [hmk, empiricalMeasure_mk, FunLike.coe_smul, Pi.smul_apply, ← Measure.sum_fintype,
        Measure.sum_apply _ hU_open.measurableSet, smul_eq_mul, tsum_fintype]
      refine hg.trans_le (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity))
      rw [Measure.dirac_apply' _ hU_open.measurableSet,
        Measure.dirac_apply' _ hU_open.measurableSet]
      change Fᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G.markedComponent x v) ≤
        Fᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G.markedComponent (fun u ↦ x' (φ.symm u)) v)
      by_cases hv : G.markedComponent x v ∈ Fᶜ
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hpt v hv)]
      · rw [Set.indicator_of_notMem hv]; exact bot_le
  have hcompl : (fun g : MarkedFiniteGraphClass X ↦ g.empiricalMeasure F) =
      fun g ↦ 1 - g.empiricalMeasure Fᶜ := funext fun g ↦ by
    have h1 := measure_compl hU_open.measurableSet (measure_ne_top g.empiricalMeasure Fᶜ)
    rwa [compl_compl, measure_univ] at h1
  rw [hcompl]; exact measurable_const.sub hlsc.measurable

end MarkedFiniteGraphClass

private lemma distinctPairSum_congr {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (f₁ f₂ : MarkedRootedGraphClass X → ℝ)
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {x₂ : V₂ → X}
    (φ : G₁ ≃g G₂) (hm : ∀ v, x₂ (φ v) = x₁ v) :
    ∑ u : V₁, ∑ v ∈ Finset.univ.erase u,
        f₁ (G₁.markedComponent x₁ u) * f₂ (G₁.markedComponent x₁ v) =
      ∑ u : V₂, ∑ v ∈ Finset.univ.erase u,
        f₁ (G₂.markedComponent x₂ u) * f₂ (G₂.markedComponent x₂ v) := by
  refine Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ Finset.sum_bij (fun v _ ↦ φ v)
    (fun v hv ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hv ⊢
      exact fun h ↦ hv (φ.injective h))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun w hw ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hw
      exact ⟨φ.symm w, Finset.mem_erase.mpr
        ⟨fun h ↦ hw ((φ.apply_symm_apply w).symm.trans (congrArg φ h)), Finset.mem_univ _⟩,
        φ.apply_symm_apply w⟩)
    (fun v _ ↦ by
      change f₁ (G₁.markedComponent x₁ u) * f₂ (G₁.markedComponent x₁ v) =
        f₁ (G₂.markedComponent x₂ (φ u)) * f₂ (G₂.markedComponent x₂ (φ v))
      rw [markedComponent_congr_iso φ hm u, markedComponent_congr_iso φ hm v])

namespace MarkedFiniteGraphClass

/-- Without-replacement distinct-pair average of `f₁, f₂` over ordered pairs of distinct vertices
(totalized to `0` when `g.card ≤ 1`). -/
noncomputable def distinctPairAverage {X : Type u} (f₁ f₂ : MarkedRootedGraphClass X → ℝ)
    (g : MarkedFiniteGraphClass X) : ℝ :=
  Quotient.lift (s := SmallMarkedFiniteGraph.isoSetoid X)
    (fun R ↦ by
      classical
      exact if R.predCard + 1 ≤ 1 then 0 else
        (((R.predCard + 1 : ℕ) : ℝ) * (((R.predCard + 1 : ℕ) : ℝ) - 1))⁻¹ *
          ∑ u, ∑ v ∈ Finset.univ.erase u,
            f₁ (R.graph.markedComponent R.mark u) * f₂ (R.graph.markedComponent R.mark v))
    (fun R₁ R₂ ⟨φ, hm⟩ ↦ by
      classical
      have hc : R₁.predCard + 1 = R₂.predCard + 1 := by
        simpa [Fintype.card_fin] using Fintype.card_congr φ.toEquiv
      by_cases h1 : R₁.predCard + 1 ≤ 1
      · simp [h1, show R₂.predCard + 1 ≤ 1 from hc ▸ h1]
      · simp only [show ¬ R₂.predCard + 1 ≤ 1 from fun h2 ↦ h1 (hc ▸ h2), ↓reduceIte, hc,
          distinctPairSum_congr f₁ f₂ φ hm]) g

@[simp]
theorem distinctPairAverage_mk {X : Type u} (f₁ f₂ : MarkedRootedGraphClass X → ℝ)
    {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → X) :
    (mk G x).distinctPairAverage f₁ f₂ = if Fintype.card V ≤ 1 then 0 else
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))⁻¹ *
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          f₁ (G.markedComponent x u) * f₂ (G.markedComponent x v) := by
  classical
  let R := toSmall G x; let φ := (toSmallIso G x).symm; obtain ⟨hc, hm⟩ := toSmall_pullback_iso G x
  change (if R.predCard + 1 ≤ 1 then 0 else _) = _
  by_cases h1 : Fintype.card V ≤ 1
  · simp [h1, show R.predCard + 1 ≤ 1 from hc.symm ▸ h1]
  · simp only [h1, show ¬ R.predCard + 1 ≤ 1 from fun h ↦ h1 (hc ▸ h), ↓reduceIte, hc,
      distinctPairSum_congr f₁ f₂ φ hm]

end MarkedFiniteGraphClass

private lemma abs_distinctPairSum_le {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V → V → ℝ) {B : ℝ} (hB : ∀ u v, |a u v - b u v| ≤ B) :
    |∑ u : V, ∑ v ∈ Finset.univ.erase u, (a u v - b u v)| ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * B := by
  by_cases h0 : Fintype.card V = 0
  · have := Fintype.card_eq_zero_iff.mp h0; simp
  calc |∑ u : V, ∑ v ∈ Finset.univ.erase u, (a u v - b u v)|
      ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, |a u v - b u v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ u : V, ∑ _ ∈ Finset.univ.erase u, B :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hB u v
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * B := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul]
        rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; push_cast; ring

namespace MarkedFiniteGraphClass

/-- Pointwise bound on `|g.distinctPairAverage f₁ f₂|` from uniform bounds `|fᵢ| ≤ Bᵢ` with
`0 ≤ Bᵢ`. -/
theorem abs_distinctPairAverage_le {X : Type u}
    (f₁ f₂ : MarkedRootedGraphClass X → ℝ) {B₁ B₂ : ℝ} (hB₁nn : 0 ≤ B₁) (hB₂nn : 0 ≤ B₂)
    (hB₁ : ∀ q, |f₁ q| ≤ B₁) (hB₂ : ∀ q, |f₂ q| ≤ B₂) (g : MarkedFiniteGraphClass X) :
    |g.distinctPairAverage f₁ f₂| ≤ B₁ * B₂ := by
  induction g using ind with | _ V G x =>
    rw [distinctPairAverage_mk]
    by_cases h1 : Fintype.card V ≤ 1
    · simp only [h1, ↓reduceIte, abs_zero]; exact mul_nonneg hB₁nn hB₂nn
    · simp only [h1, ↓reduceIte, abs_mul]
      let N : ℝ := Fintype.card V
      have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (by omega)
      have hN1 : 0 < N * (N - 1) := by nlinarith
      have hNm1 : N - 1 ≠ 0 := by linarith
      rw [abs_of_pos (inv_pos.mpr hN1)]
      have hsum := abs_distinctPairSum_le
        (fun u v ↦ f₁ (G.markedComponent x u) * f₂ (G.markedComponent x v)) 0
        (fun u v ↦ by
          simpa only [Pi.zero_apply, sub_zero, abs_mul] using
            mul_le_mul (hB₁ _) (hB₂ _) (abs_nonneg _) hB₁nn)
      simp only [Pi.zero_apply, sub_zero] at hsum
      calc (N * (N - 1))⁻¹ * |∑ u : V, ∑ v ∈ Finset.univ.erase u,
              f₁ (G.markedComponent x u) * f₂ (G.markedComponent x v)|
          ≤ (N * (N - 1))⁻¹ * (N * (N - 1) * (B₁ * B₂)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = B₁ * B₂ := by field_simp [hN1.ne', hNm1]

/-- Error bound between `distinctPairAverage` and the product of empirical averages: at most
`2 * B₁ * B₂ / g.card` when `2 ≤ g.card` and `|fᵢ| ≤ Bᵢ`. -/
theorem abs_distinctPairAverage_sub_mul_empiricalAverage_le {X : Type u}
    (f₁ f₂ : MarkedRootedGraphClass X → ℝ) {B₁ B₂ : ℝ} (hB₁ : ∀ q, |f₁ q| ≤ B₁)
    (hB₂ : ∀ q, |f₂ q| ≤ B₂) (g : MarkedFiniteGraphClass X) (hg : 2 ≤ g.card) :
    |g.distinctPairAverage f₁ f₂ - g.empiricalAverage f₁ * g.empiricalAverage f₂| ≤
      2 * B₁ * B₂ / (g.card : ℝ) := by
  induction g using ind with | _ V G x =>
    rw [card_mk_fintype] at hg ⊢
    rw [distinctPairAverage_mk, empiricalAverage_mk, empiricalAverage_mk]
    simp only [show ¬ Fintype.card V ≤ 1 by omega, ↓reduceIte]
    let N : ℝ := Fintype.card V; have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hg
    have hNpos : 0 < N := by linarith
    have hN1pos : 0 < N - 1 := by linarith
    let a : V → ℝ := fun u ↦ f₁ (G.markedComponent x u)
    let b : V → ℝ := fun u ↦ f₂ (G.markedComponent x u)
    let P : ℝ := ∑ u : V, ∑ v ∈ Finset.univ.erase u, a u * b v
    let D : ℝ := ∑ u : V, a u * b u
    have hprod : (∑ u : V, a u) * (∑ v : V, b v) = P + D := by
      have hsub : ∀ u : V, (∑ v : V, a u * b v) =
          (∑ v ∈ Finset.univ.erase u, a u * b v) + a u * b u := fun u ↦
        (Finset.sum_erase_add Finset.univ (fun v ↦ a u * b v) (Finset.mem_univ u)).symm
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, hsub, Finset.sum_add_distrib]; rfl
    have hdiff : (N * (N - 1))⁻¹ * P - (N⁻¹ * ∑ u : V, a u) * (N⁻¹ * ∑ v : V, b v) =
        (N ^ 2 * (N - 1))⁻¹ * P - (N ^ 2)⁻¹ * D := by
      rw [show (N⁻¹ * ∑ u : V, a u) * (N⁻¹ * ∑ v : V, b v) =
        (N ^ 2)⁻¹ * ((∑ u : V, a u) * (∑ v : V, b v)) by ring, hprod]
      field_simp [hNpos.ne', hN1pos.ne']; ring
    have hB₁nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ (G.markedComponent x (Classical.arbitrary V)))
    have hpt : ∀ u v : V, |a u * b v| ≤ B₁ * B₂ := fun u v ↦ by
      rw [abs_mul]; exact mul_le_mul (hB₁ _) (hB₂ _) (abs_nonneg _) hB₁nn
    have hP : |P| ≤ N * (N - 1) * (B₁ * B₂) := by
      simpa only [Pi.zero_apply, sub_zero] using
        abs_distinctPairSum_le (fun u v ↦ a u * b v) 0 (fun u v ↦ by simpa using hpt u v)
    have hD : |D| ≤ N * (B₁ * B₂) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦ hpt u u).trans_eq
        (by simp [N, Finset.sum_const, nsmul_eq_mul]))
    change |(N * (N - 1))⁻¹ * P - (N⁻¹ * ∑ u : V, a u) * (N⁻¹ * ∑ v : V, b v)| ≤
      2 * B₁ * B₂ / N
    rw [hdiff]
    calc |(N ^ 2 * (N - 1))⁻¹ * P - (N ^ 2)⁻¹ * D|
        ≤ |(N ^ 2 * (N - 1))⁻¹ * P| + |(N ^ 2)⁻¹ * D| := abs_sub _ _
      _ = (N ^ 2 * (N - 1))⁻¹ * |P| + (N ^ 2)⁻¹ * |D| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (pow_pos hNpos 2) hN1pos)),
            abs_of_pos (inv_pos.mpr (pow_pos hNpos 2))]
      _ ≤ (N ^ 2 * (N - 1))⁻¹ * (N * (N - 1) * (B₁ * B₂)) + (N ^ 2)⁻¹ * (N * (B₁ * B₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
            (mul_le_mul_of_nonneg_left hD (by positivity))
      _ = 2 * B₁ * B₂ / N := by field_simp [hNpos.ne', hN1pos.ne']; ring

/-- For any bounded continuous observables `f₁, f₂`, `g ↦ g.distinctPairAverage f₁ f₂` is
continuous on `MarkedFiniteGraphClass X`. -/
theorem continuous_distinctPairAverage {X : Type u} [PseudoMetricSpace X]
    (f₁ f₂ : MarkedRootedGraphClass X →ᵇ ℝ) :
    Continuous (distinctPairAverage f₁ f₂) := by
  classical
  rw [continuous_iff_continuousAt]; intro g
  induction g using ind with | _ V G x =>
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    by_cases h1 : Fintype.card V ≤ 1
    · filter_upwards [Metric.ball_mem_nhds (mk G x) zero_lt_one] with g' hg'
      induction g' using ind with | _ V' G' x' =>
        obtain ⟨φ, _⟩ := (dist_lt_one_iff le_rfl).mp hg'
        have h1' : Fintype.card V' ≤ 1 := (Fintype.card_congr φ.toEquiv).symm ▸ h1
        rw [distinctPairAverage_mk, distinctPairAverage_mk]; simp [h1, h1', hε]
    · have hcont : ∀ u v : V, Continuous
          (fun y : V → X ↦ f₁ (G.markedComponent y u) * f₂ (G.markedComponent y v)) :=
        fun u v ↦ (f₁.continuous.comp (continuous_markedComponent_of_isFinite G u)).mul
          (f₂.continuous.comp (continuous_markedComponent_of_isFinite G v))
      let N : ℝ := Fintype.card V
      have hN1 : (0 : ℝ) < N * (N - 1) := by
        have h2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (by omega : 2 ≤ Fintype.card V); nlinarith
      have hev := eventually_pullback_of_pi_nhds G x (fun (p : V × V) y ↦
          |f₁ (G.markedComponent y p.1) * f₂ (G.markedComponent y p.2) -
            f₁ (G.markedComponent x p.1) * f₂ (G.markedComponent x p.2)| < ε / 2)
        fun p ↦ Metric.tendsto_nhds.mp ((hcont p.1 p.2).tendsto x) (ε / 2) (half_pos hε)
      filter_upwards [hev] with g' ⟨V', _, _, G', x', φ, hmk, hpt⟩
      rw [hmk, distinctPairAverage_mk, distinctPairAverage_mk]
      simp only [h1, ↓reduceIte, Real.dist_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
      rw [abs_of_pos (inv_pos.mpr hN1)]
      have hsum_le := abs_distinctPairSum_le
        (fun u v ↦ f₁ (G.markedComponent (fun w ↦ x' (φ.symm w)) u) *
          f₂ (G.markedComponent (fun w ↦ x' (φ.symm w)) v))
        (fun u v ↦ f₁ (G.markedComponent x u) * f₂ (G.markedComponent x v))
        fun u v ↦ (hpt (u, v)).le
      have hlt : (N * (N - 1))⁻¹ * (N * (N - 1) * (ε / 2)) < ε := by
        rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]; exact half_lt_self hε
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_lt hlt

end MarkedFiniteGraphClass

end EmpiricalMeasures

end SimpleGraph

end
