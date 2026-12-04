/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Separation.LocallyHausdorff
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.WithTopology

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homeomorph.Quotient

/-!
# Universal Hausdorff Reflection and Maximal Hausdorff Quotient

This module constructs the universal Hausdorff reflection
(`PaperLib.TopologicalSpace.HausdorffQuotient`) of an arbitrary topological space
$X : \mathrm{Type}\ u$ without bumping the universe level, establishes its unconditional
Hausdorff ($T_2$) separation and quotient-map property, proves its universal property for
continuous maps into any Hausdorff space $Z : \mathrm{Type}\ v$ in an arbitrary universe, develops
functoriality, homeomorphism invariance, and topological permanence, and verifies canonical
benchmarks on `LineWithTwoOrigins` and indiscrete spaces, all under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.HausdorffQuotientIndex`,
  `PaperLib.TopologicalSpace.HausdorffQuotientIndex.setoid`,
  `PaperLib.TopologicalSpace.HausdorffQuotientIndex.topology`,
  `PaperLib.TopologicalSpace.HausdorffQuotientIndex.ofContinuousMap`:
  small indexing in $\mathrm{Type}\ u$ of Hausdorff quotients `(setoid, topology)` of $X$ and
  factoring of any continuous map $f : C(X, Z)$ ($Z : \mathrm{Type}\ v$ Hausdorff) through
  `Quotient (Setoid.ker f)`.
- `PaperLib.TopologicalSpace.hausdorffInseparableSetoid`:
  the Hausdorff inseparability equivalence relation on $X$.
- `PaperLib.TopologicalSpace.HausdorffQuotient`,
  `PaperLib.TopologicalSpace.hausdorffQuotientEval`,
  `PaperLib.TopologicalSpace.instTopologicalSpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMk`,
  `PaperLib.TopologicalSpace.hausdorffQuotientEquivT2Quotient`:
  the universal Hausdorff reflection $X_{\mathrm{H}}$ with the initial topology induced by the
  canonical evaluation into the product of all small Hausdorff quotients, and its homeomorphism
  with Mathlib's `T2Quotient X`.
- `PaperLib.TopologicalSpace.hausdorffQuotientLift`,
  `PaperLib.TopologicalSpace.hausdorffQuotientContinuousMapEquiv`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMap`,
  `PaperLib.TopologicalSpace.hausdorffQuotientHomeomorph`,
  `PaperLib.Homeomorph.hausdorffQuotientCongr`:
  universal lift, functoriality, homeomorphism transport, and canonical homeomorphism
  $X \simeq_t X_{\mathrm{H}}$ when $X$ is Hausdorff.
- `PaperLib.TopologicalSpace.lineWithTwoOriginsHausdorffQuotientHomeomorph`:
  explicit homeomorphism $L_{\mathrm{H}} \simeq_t \mathbb{R}$ for the line with two origins.
- `PaperLib.TopologicalSpace.homeoQuotientOfLift`:
  compact-to-Hausdorff quotient homeomorphism `Quotient s ≃ₜ Y` induced by a continuous
  surjection `f : X → Y` whose fibers equal the equivalence classes of `s`.

## Main results

- `PaperLib.TopologicalSpace.eq_of_hausdorffInseparableSetoid`,
  `PaperLib.TopologicalSpace.instT2SpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMk_surjective`,
  `PaperLib.TopologicalSpace.isQuotientMap_hausdorffQuotientMk`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMk_eq_iff`:
  unconditional $T_2$ separation, quotient-map property of `hausdorffQuotientMk`, and
  characterization of identified points.
- `PaperLib.TopologicalSpace.hausdorffQuotient_ext`,
  `PaperLib.TopologicalSpace.existsUnique_continuousMap_comp_hausdorffQuotientMk`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMap_id`,
  `PaperLib.TopologicalSpace.hausdorffQuotientMap_comp`:
  universal property for continuous maps into any Hausdorff space in any universe, epimorphism
  property, and functorial identities.
- `PaperLib.TopologicalSpace.instNonemptyHausdorffQuotient`,
  `PaperLib.TopologicalSpace.instCompactSpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.instPreconnectedSpaceHausdorffQuotient`,
  `PaperLib.TopologicalSpace.instConnectedSpaceHausdorffQuotient`:
  preservation of topological properties under `HausdorffQuotient`.
- `PaperLib.TopologicalSpace.lineWithTwoOrigins_hausdorffQuotientMk_origins`,
  `PaperLib.TopologicalSpace.subsingleton_hausdorffQuotient_top`:
  collapse of the two origins of `LineWithTwoOrigins` and subsingleton collapse on indiscrete
  spaces.
- `PaperLib.TopologicalSpace.homeoQuotientOfLift_mk`:
  evaluation of the compact-to-Hausdorff quotient homeomorphism on `Quotient.mk s x`.

## References

- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris / Addison-Wesley
  Publishing Co., Reading, MA, 1966, Zbl 0301.54001.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4, Zbl 0684.54001.
- R. Sharpe, M. Beattie, and J. Marsden, *A universal factorization theorem in topology*, Canad.
  Math. Bull. 9 (1966), no. 2, 201–207, doi:10.4153/cmb-1966-027-3.

## Tags

Hausdorff quotient, Hausdorff reflection, T2 quotient, universal property, separation
-/

public section

universe u v w

namespace PaperLib

namespace TopologicalSpace

open Set Topology

section SmallIndexing

variable (X : Type u) [TopologicalSpace X]

/-- Small index type in `Type u` parametrizing equivalence relations `quotSetoid` on `X` together
with a Hausdorff (`T2Space`) topology `quotTopology` on `Quotient quotSetoid` making
`Quotient.mk quotSetoid` continuous. -/
structure HausdorffQuotientIndex : Type u where
  /-- The underlying equivalence relation on `X`. -/
  quotSetoid : Setoid X
  /-- The underlying topology on `Quotient quotSetoid`. -/
  quotTopology : TopologicalSpace (Quotient quotSetoid)
  /-- Continuity of the quotient projection `Quotient.mk quotSetoid`. -/
  continuous_quotient_mk :
    @Continuous X (Quotient quotSetoid) _ quotTopology (Quotient.mk quotSetoid)
  /-- Hausdorffness of `Quotient quotSetoid` with respect to `quotTopology`. -/
  t2Space_quotient : @T2Space (Quotient quotSetoid) quotTopology

variable {X}

/-- The equivalence relation on `X` carried by a small Hausdorff quotient index `i`. -/
@[expose, instance_reducible] def HausdorffQuotientIndex.setoid
    (i : HausdorffQuotientIndex X) : Setoid X :=
  i.quotSetoid

/-- The Hausdorff topology on `Quotient i.setoid` carried by `i : HausdorffQuotientIndex X`. -/
@[expose, instance_reducible] def HausdorffQuotientIndex.topology
    (i : HausdorffQuotientIndex X) : TopologicalSpace (Quotient i.setoid) :=
  i.quotTopology

/-- Continuity of `Quotient.mk i.setoid` with respect to `i.topology`. -/
theorem HausdorffQuotientIndex.continuous_mk (i : HausdorffQuotientIndex X) :
    @Continuous X (Quotient i.setoid) _ i.topology (Quotient.mk i.setoid) :=
  i.continuous_quotient_mk

/-- Hausdorffness of `Quotient i.setoid` with respect to `i.topology`. -/
theorem HausdorffQuotientIndex.t2Space (i : HausdorffQuotientIndex X) :
    @T2Space (Quotient i.setoid) i.topology :=
  i.t2Space_quotient

/-- Factoring any continuous map `f : C(X, Z)` into an arbitrary-universe Hausdorff space
`Z : Type v` through `Quotient (Setoid.ker f)` with the topology induced by `Setoid.kerLift f`
produces a small Hausdorff quotient index in `HausdorffQuotientIndex X`. -/
def HausdorffQuotientIndex.ofContinuousMap {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) : HausdorffQuotientIndex X where
  quotSetoid := Setoid.ker f
  quotTopology := _root_.TopologicalSpace.induced (Setoid.kerLift f) inferInstance
  continuous_quotient_mk := continuous_induced_rng.mpr f.continuous
  t2Space_quotient :=
    let _ : TopologicalSpace (Quotient (Setoid.ker f)) :=
      _root_.TopologicalSpace.induced (Setoid.kerLift f) inferInstance
    T2Space.of_injective_continuous (Setoid.kerLift_injective f) continuous_induced_dom

/-- The equivalence relation of `HausdorffQuotientIndex.ofContinuousMap f` is `Setoid.ker f`. -/
@[simp, grind =]
theorem HausdorffQuotientIndex.ofContinuousMap_setoid {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) :
    (HausdorffQuotientIndex.ofContinuousMap f).setoid = Setoid.ker f := by
  rfl

variable (X)

/-- The Hausdorff inseparability equivalence relation on `X`: two points `x, y : X` are related
if and only if they have the same image in every small Hausdorff quotient of `X`. -/
@[instance_reducible] def hausdorffInseparableSetoid : Setoid X where
  r x y := ∀ i : HausdorffQuotientIndex X, Quotient.mk i.setoid x = Quotient.mk i.setoid y
  iseqv :=
    ⟨fun _ _ ↦ rfl, fun h i ↦ (h i).symm, fun h₁ h₂ i ↦ (h₁ i).trans (h₂ i)⟩

/-- Explicit unfolding of the relation of `hausdorffInseparableSetoid`. -/
theorem hausdorffInseparableSetoid_rel_def (x y : X) :
    (hausdorffInseparableSetoid X).r x y =
      (∀ i : HausdorffQuotientIndex X, Quotient.mk i.setoid x = Quotient.mk i.setoid y) := by
  rfl

/-- Characterization of the relation of `hausdorffInseparableSetoid`. -/
theorem hausdorffInseparableSetoid_r_iff (x y : X) :
    (hausdorffInseparableSetoid X).r x y ↔
      ∀ i : HausdorffQuotientIndex X, Quotient.mk i.setoid x = Quotient.mk i.setoid y := by
  rfl

variable {X}

/-- Any continuous map `f : C(X, Z)` into a Hausdorff space `Z : Type v` (in any universe `v`)
takes equal values on points related by `hausdorffInseparableSetoid X`. -/
theorem eq_of_hausdorffInseparableSetoid {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) {x y : X} (h : (hausdorffInseparableSetoid X).r x y) :
    f x = f y := by
  have hmk : Quotient.mk (Setoid.ker f) x = Quotient.mk (Setoid.ker f) y :=
    h (HausdorffQuotientIndex.ofContinuousMap f)
  simpa only [Setoid.kerLift_mk] using congrArg (Setoid.kerLift f) hmk

end SmallIndexing

section DefinitionAndBasic

variable (X : Type u) [TopologicalSpace X]

/-- The universal Hausdorff reflection (maximal Hausdorff quotient) $X_{\mathrm{H}}$ of a
topological space $X : \mathrm{Type}\ u$, living in the same universe $\mathrm{Type}\ u$. -/
@[expose] def HausdorffQuotient : Type u :=
  Quotient (hausdorffInseparableSetoid X)

variable {X}

/-- Canonical evaluation embedding from `HausdorffQuotient X` into the product of all small
Hausdorff quotients of `X`. -/
def hausdorffQuotientEval :
    HausdorffQuotient X →
      ∀ i : HausdorffQuotientIndex X, WithTopology (Quotient i.setoid) i.topology :=
  Quotient.lift
    (fun x i ↦ WithTopology.toTopology i.topology (Quotient.mk i.setoid x))
    fun _ _ h ↦ funext fun i ↦ congrArg (WithTopology.toTopology i.topology) (h i)

/-- The canonical evaluation map `hausdorffQuotientEval` is injective. -/
theorem hausdorffQuotientEval_injective :
    Function.Injective (hausdorffQuotientEval (X := X)) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ Quotient.sound fun i ↦ ?_) h
  exact WithTopology.toTopology_injective i.topology (congrFun hxy i)

private instance instT2SpaceWithTopologyFactor (i : HausdorffQuotientIndex X) :
    T2Space (WithTopology (Quotient i.setoid) i.topology) :=
  let _ : TopologicalSpace (Quotient i.setoid) := i.topology
  let _ : T2Space (Quotient i.setoid) := i.t2Space
  T2Space.of_injective_continuous (WithTopology.ofTopology_injective i.topology)
    (WithTopology.continuous_ofTopology i.topology)

/-- The initial topology on `HausdorffQuotient X` induced by `hausdorffQuotientEval` into the
product of all small Hausdorff quotients of `X`. -/
instance instTopologicalSpaceHausdorffQuotient : TopologicalSpace (HausdorffQuotient X) :=
  _root_.TopologicalSpace.induced (hausdorffQuotientEval (X := X)) inferInstance

/-- The evaluation map `hausdorffQuotientEval` is continuous. -/
@[fun_prop]
theorem continuous_hausdorffQuotientEval :
    Continuous (hausdorffQuotientEval (X := X)) :=
  continuous_induced_dom

/-- The universal Hausdorff reflection `HausdorffQuotient X` is unconditionally Hausdorff
(`T2Space`). -/
instance instT2SpaceHausdorffQuotient : T2Space (HausdorffQuotient X) :=
  T2Space.of_injective_continuous hausdorffQuotientEval_injective continuous_induced_dom

/-- Induction principle for `HausdorffQuotient X`. -/
@[elab_as_elim]
protected theorem HausdorffQuotient.inductionOn {motive : HausdorffQuotient X → Prop}
    (q : HausdorffQuotient X)
    (h : ∀ x : X, motive (Quotient.mk (hausdorffInseparableSetoid X) x)) :
    motive q :=
  Quotient.inductionOn q h

/-- The canonical continuous surjection $q_X : X \to X_{\mathrm{H}}$ from a topological space $X$
onto its universal Hausdorff reflection. -/
def hausdorffQuotientMk : C(X, HausdorffQuotient X) where
  toFun := Quotient.mk (hausdorffInseparableSetoid X)
  continuous_toFun := continuous_induced_rng.mpr <|
    continuous_pi fun i : HausdorffQuotientIndex X ↦
      continuous_def.mpr fun s hs ↦
        (continuous_def.mp i.continuous_mk) (WithTopology.toTopology i.topology ⁻¹' s)
          ((WithTopology.isOpen_iff i.topology).mp hs)

/-- Explicit unfolding of `hausdorffQuotientMk` as a quotient projection. -/
theorem hausdorffQuotientMk_def :
    (hausdorffQuotientMk (X := X) : X → HausdorffQuotient X) =
      Quotient.mk (hausdorffInseparableSetoid X) := by
  rfl

/-- The canonical map `hausdorffQuotientMk : X → HausdorffQuotient X` is surjective. -/
theorem hausdorffQuotientMk_surjective :
    Function.Surjective (hausdorffQuotientMk (X := X)) :=
  Quotient.mk_surjective

/-- Induction along `hausdorffQuotientMk` for `HausdorffQuotient X`. -/
@[elab_as_elim]
theorem hausdorffQuotient_ind {motive : HausdorffQuotient X → Prop}
    (h : ∀ x : X, motive (hausdorffQuotientMk x)) (q : HausdorffQuotient X) : motive q :=
  Quotient.inductionOn q h

/-- Any continuous map `f : C(X, Z)` into an arbitrary-universe Hausdorff space `Z : Type v`
agrees on points having equal image in `HausdorffQuotient X`. -/
theorem eq_of_hausdorffQuotientMk_eq {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) {x y : X} (h : hausdorffQuotientMk x = hausdorffQuotientMk y) :
    f x = f y :=
  eq_of_hausdorffInseparableSetoid f (Quotient.exact h)

/-- Two points `x, y : X` are identified in `HausdorffQuotient X` if and only if every continuous
map from `X` into a Hausdorff space `Z : Type u` agrees on `x` and `y`. -/
theorem hausdorffQuotientMk_eq_iff {x y : X} :
    hausdorffQuotientMk x = hausdorffQuotientMk y ↔
      ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)), f x = f y :=
  ⟨fun h _ _ _ f ↦ eq_of_hausdorffQuotientMk_eq f h,
    fun h ↦ h (HausdorffQuotient X) hausdorffQuotientMk⟩

end DefinitionAndBasic

section UniversalProperty

variable {X : Type u} [TopologicalSpace X]

/-- Universal lift of a continuous map `f : C(X, Z)` into an arbitrary-universe Hausdorff space
`Z : Type v` along `hausdorffQuotientMk`. -/
def hausdorffQuotientLift {Z : Type v} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)) :
    C(HausdorffQuotient X, Z) where
  toFun := Quotient.lift f fun _ _ h ↦ eq_of_hausdorffInseparableSetoid f h
  continuous_toFun := by
    let i := HausdorffQuotientIndex.ofContinuousMap f
    have hcomp :
        Quotient.lift f (fun _ _ h ↦ eq_of_hausdorffInseparableSetoid f h) =
          Setoid.kerLift f ∘ WithTopology.ofTopology ∘
            (fun g : ∀ j : HausdorffQuotientIndex X,
                WithTopology (Quotient j.setoid) j.topology ↦
              g i) ∘ hausdorffQuotientEval := by
      ext q
      induction q using hausdorffQuotient_ind with
      | h x => rfl
    rw [hcomp]
    have hker : @Continuous (Quotient i.setoid) Z i.topology _ (Setoid.kerLift f) :=
      @continuous_induced_dom (Quotient (Setoid.ker f)) Z (Setoid.kerLift f) _
    have hof : @Continuous (WithTopology (Quotient i.setoid) i.topology) (Quotient i.setoid)
        _ i.topology WithTopology.ofTopology :=
      WithTopology.continuous_ofTopology i.topology
    exact (@Continuous.comp _ _ _ _ i.topology _ _ _ hker hof).comp
      ((continuous_apply i).comp continuous_induced_dom)

/-- Explicit unfolding of `hausdorffQuotientLift` as a quotient lift. -/
theorem hausdorffQuotientLift_def {Z : Type v} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)) :
    (hausdorffQuotientLift f : HausdorffQuotient X → Z) =
      Quotient.lift f fun _ _ h ↦ eq_of_hausdorffInseparableSetoid f h := by
  rfl

/-- Evaluating `hausdorffQuotientLift f` on `hausdorffQuotientMk x` recovers `f x`. -/
@[simp, grind =]
theorem hausdorffQuotientLift_mk {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) (x : X) :
    hausdorffQuotientLift f (hausdorffQuotientMk x) = f x := by
  rfl

/-- Precomposing `hausdorffQuotientLift f` with `hausdorffQuotientMk` recovers `f`. -/
@[simp, grind =]
theorem hausdorffQuotientLift_comp_mk {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) :
    (hausdorffQuotientLift f).comp hausdorffQuotientMk = f :=
  ContinuousMap.ext fun x ↦ hausdorffQuotientLift_mk f x

/-- Epimorphism property: two continuous maps out of `HausdorffQuotient X` into any topological
space `Z : Type v` agree whenever their precompositions with `hausdorffQuotientMk` agree. -/
theorem hausdorffQuotient_ext {Z : Type v} [TopologicalSpace Z]
    {g₁ g₂ : C(HausdorffQuotient X, Z)}
    (h : g₁.comp hausdorffQuotientMk = g₂.comp hausdorffQuotientMk) :
    g₁ = g₂ := by
  ext q
  obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q
  exact DFunLike.congr_fun h x

/-- Universal property of `HausdorffQuotient X`: every continuous map `f : C(X, Z)` into an
arbitrary-universe Hausdorff space `Z : Type v` factors uniquely through `hausdorffQuotientMk`. -/
theorem existsUnique_continuousMap_comp_hausdorffQuotientMk
    {Z : Type v} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)) :
    ∃! g : C(HausdorffQuotient X, Z), g.comp hausdorffQuotientMk = f :=
  ⟨hausdorffQuotientLift f, hausdorffQuotientLift_comp_mk f,
    fun _ hg ↦ hausdorffQuotient_ext (hg.trans (hausdorffQuotientLift_comp_mk f).symm)⟩

/-- Canonical bijection between continuous maps `HausdorffQuotient X → Z` and continuous maps
`X → Z` for any Hausdorff space `Z : Type v`. -/
def hausdorffQuotientContinuousMapEquiv {Z : Type v} [TopologicalSpace Z] [T2Space Z] :
    C(HausdorffQuotient X, Z) ≃ C(X, Z) where
  toFun g := g.comp hausdorffQuotientMk
  invFun f := hausdorffQuotientLift f
  left_inv _ := hausdorffQuotient_ext (hausdorffQuotientLift_comp_mk _)
  right_inv f := hausdorffQuotientLift_comp_mk f

/-- Explicit unfolding of `hausdorffQuotientContinuousMapEquiv`. -/
theorem hausdorffQuotientContinuousMapEquiv_def {Z : Type v} [TopologicalSpace Z] [T2Space Z] :
    (hausdorffQuotientContinuousMapEquiv : C(HausdorffQuotient X, Z) ≃ C(X, Z)).toFun =
      fun g ↦ g.comp hausdorffQuotientMk := by
  rfl

/-- Applying `hausdorffQuotientContinuousMapEquiv` precomposes with `hausdorffQuotientMk`. -/
@[simp, grind =]
theorem hausdorffQuotientContinuousMapEquiv_apply {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (g : C(HausdorffQuotient X, Z)) :
    hausdorffQuotientContinuousMapEquiv g = g.comp hausdorffQuotientMk := by
  rfl

/-- Applying `hausdorffQuotientContinuousMapEquiv.symm` lifts along `hausdorffQuotientMk`. -/
@[simp, grind =]
theorem hausdorffQuotientContinuousMapEquiv_symm_apply {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) :
    (hausdorffQuotientContinuousMapEquiv (X := X) (Z := Z)).symm f = hausdorffQuotientLift f := by
  rfl

private lemma inst_le_coinduced_of_t2_coinduced
    (t : TopologicalSpace (HausdorffQuotient X))
    (ht2 : @T2Space (HausdorffQuotient X) t)
    (hc : @Continuous X (HausdorffQuotient X) _ t hausdorffQuotientMk) :
    instTopologicalSpaceHausdorffQuotient ≤ t := by
  let qMap : C(X, WithTopology (HausdorffQuotient X) t) :=
    ⟨fun x ↦ WithTopology.toTopology t (hausdorffQuotientMk x),
      continuous_def.mpr fun U hU ↦
        (continuous_def.mp hc) _ ((WithTopology.isOpen_iff t).mp hU)⟩
  have ht2W : T2Space (WithTopology (HausdorffQuotient X) t) :=
    @T2Space.of_injective_continuous (WithTopology (HausdorffQuotient X) t)
      (HausdorffQuotient X) _ t ht2 WithTopology.ofTopology
      (WithTopology.ofTopology_injective t) (WithTopology.continuous_ofTopology t)
  let gLift := hausdorffQuotientLift qMap
  have hg : @Continuous (HausdorffQuotient X) (WithTopology (HausdorffQuotient X) t)
      instTopologicalSpaceHausdorffQuotient _ gLift :=
    @ContinuousMap.continuous (HausdorffQuotient X) (WithTopology (HausdorffQuotient X) t)
      instTopologicalSpaceHausdorffQuotient _ gLift
  have hOfCont : Continuous[instTopologicalSpaceHausdorffQuotient, t]
      (WithTopology.ofTopology ∘ gLift) :=
    (@continuous_def (HausdorffQuotient X) (HausdorffQuotient X)
      instTopologicalSpaceHausdorffQuotient t (WithTopology.ofTopology ∘ gLift)).mpr fun U hU ↦
        (@continuous_def (HausdorffQuotient X) (WithTopology (HausdorffQuotient X) t)
          instTopologicalSpaceHausdorffQuotient _ gLift).mp hg
            (WithTopology.ofTopology ⁻¹' U)
            ((WithTopology.isOpen_iff t (s := WithTopology.ofTopology ⁻¹' U)).mpr hU)
  have hEqId :
      (WithTopology.ofTopology ∘ gLift : HausdorffQuotient X → HausdorffQuotient X) = id := by
    ext q
    obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q
    exact congrArg WithTopology.ofTopology (hausdorffQuotientLift_mk qMap x)
  exact continuous_id_iff_le.mp (hEqId ▸ hOfCont)

/-- The canonical surjection `hausdorffQuotientMk : X → HausdorffQuotient X` is a topological
quotient map, i.e., the initial topology on `HausdorffQuotient X` equals the quotient topology
coinduced from `X`. -/
theorem isQuotientMap_hausdorffQuotientMk :
    IsQuotientMap (hausdorffQuotientMk (X := X)) := by
  have hleQuotInd :
      _root_.TopologicalSpace.coinduced (hausdorffQuotientMk (X := X)) inferInstance ≤
        instTopologicalSpaceHausdorffQuotient :=
    hausdorffQuotientMk.continuous.coinduced_le
  have hIdCont :
      Continuous[_root_.TopologicalSpace.coinduced (hausdorffQuotientMk (X := X)) inferInstance,
        instTopologicalSpaceHausdorffQuotient] id :=
    continuous_id_iff_le.mpr hleQuotInd
  have ht2Quot :
      @T2Space (HausdorffQuotient X)
        (_root_.TopologicalSpace.coinduced (hausdorffQuotientMk (X := X)) inferInstance) :=
    @T2Space.of_injective_continuous (HausdorffQuotient X) (HausdorffQuotient X)
      (_root_.TopologicalSpace.coinduced (hausdorffQuotientMk (X := X)) inferInstance)
      instTopologicalSpaceHausdorffQuotient instT2SpaceHausdorffQuotient
      id Function.injective_id hIdCont
  have hcQuot :
      @Continuous X (HausdorffQuotient X) _
        (_root_.TopologicalSpace.coinduced (hausdorffQuotientMk (X := X)) inferInstance)
        hausdorffQuotientMk :=
    continuous_coinduced_rng
  exact ⟨⟨le_antisymm (inst_le_coinduced_of_t2_coinduced _ ht2Quot hcQuot) hleQuotInd⟩,
    hausdorffQuotientMk_surjective⟩

/-- A subset `U ⊆ HausdorffQuotient X` is open if and only if its preimage under
`hausdorffQuotientMk` is open in `X`. -/
theorem isOpen_hausdorffQuotient_iff {U : Set (HausdorffQuotient X)} :
    IsOpen U ↔ IsOpen (hausdorffQuotientMk ⁻¹' U) :=
  (isQuotientMap_hausdorffQuotientMk (X := X)).isOpen_preimage.symm

/-- A subset `F ⊆ HausdorffQuotient X` is closed if and only if its preimage under
`hausdorffQuotientMk` is closed in `X`. -/
theorem isClosed_hausdorffQuotient_iff {F : Set (HausdorffQuotient X)} :
    IsClosed F ↔ IsClosed (hausdorffQuotientMk ⁻¹' F) :=
  (isQuotientMap_hausdorffQuotientMk (X := X)).isClosed_preimage.symm

/-- Canonical homeomorphism between `HausdorffQuotient X` and Mathlib's `T2Quotient X`. -/
def hausdorffQuotientEquivT2Quotient : HausdorffQuotient X ≃ₜ T2Quotient X where
  toFun := hausdorffQuotientLift ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩
  invFun := T2Quotient.lift hausdorffQuotientMk.continuous
  left_inv q := by
    obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q
    rw [hausdorffQuotientLift_mk]
    exact T2Quotient.lift_mk hausdorffQuotientMk.continuous x
  right_inv q := by
    obtain ⟨x, rfl⟩ := T2Quotient.surjective_mk X q
    rw [T2Quotient.lift_mk]
    exact hausdorffQuotientLift_mk ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩ x
  continuous_toFun :=
    (hausdorffQuotientLift ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩).continuous
  continuous_invFun := T2Quotient.continuous_lift hausdorffQuotientMk.continuous

/-- Evaluating `hausdorffQuotientEquivT2Quotient` at `hausdorffQuotientMk x` yields
`T2Quotient.mk x`. -/
@[simp, grind =]
theorem hausdorffQuotientEquivT2Quotient_mk (x : X) :
    hausdorffQuotientEquivT2Quotient (hausdorffQuotientMk x) = T2Quotient.mk x := by
  exact hausdorffQuotientLift_mk ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩ x

/-- Evaluating `hausdorffQuotientEquivT2Quotient.symm` at `T2Quotient.mk x` yields
`hausdorffQuotientMk x`. -/
@[simp, grind =]
theorem hausdorffQuotientEquivT2Quotient_symm_mk (x : X) :
    hausdorffQuotientEquivT2Quotient.symm (T2Quotient.mk x) = hausdorffQuotientMk x := by
  exact T2Quotient.lift_mk hausdorffQuotientMk.continuous x

end UniversalProperty

section FunctorialityAndPermanence

/-- Functorial action of `HausdorffQuotient` on a continuous map `φ : C(X, Y)` across arbitrary
universes. -/
def hausdorffQuotientMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) : C(HausdorffQuotient X, HausdorffQuotient Y) :=
  hausdorffQuotientLift (hausdorffQuotientMk.comp φ)

/-- Explicit unfolding of `hausdorffQuotientMap`. -/
theorem hausdorffQuotientMap_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) :
    hausdorffQuotientMap φ = hausdorffQuotientLift (hausdorffQuotientMk.comp φ) := by
  rfl

/-- Naturality of `hausdorffQuotientMk` under `hausdorffQuotientMap φ`. -/
@[simp, grind =]
theorem hausdorffQuotientMap_mk {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (x : X) :
    hausdorffQuotientMap φ (hausdorffQuotientMk x) = hausdorffQuotientMk (φ x) := by
  rfl

/-- Diagrammatic naturality: precomposing `hausdorffQuotientMap φ` with `hausdorffQuotientMk` equals
`hausdorffQuotientMk.comp φ`. -/
@[simp, grind =]
theorem hausdorffQuotientMap_comp_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y)) :
    (hausdorffQuotientMap φ).comp hausdorffQuotientMk = hausdorffQuotientMk.comp φ :=
  hausdorffQuotientLift_comp_mk (hausdorffQuotientMk.comp φ)

/-- Functoriality on the identity continuous map. -/
@[simp, grind =]
theorem hausdorffQuotientMap_id (X : Type u) [TopologicalSpace X] :
    hausdorffQuotientMap (ContinuousMap.id X) = ContinuousMap.id (HausdorffQuotient X) :=
  hausdorffQuotient_ext (by simp)

/-- Functoriality on composition of continuous maps. -/
@[simp, grind =]
theorem hausdorffQuotientMap_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (ψ : C(Y, Z)) (φ : C(X, Y)) :
    hausdorffQuotientMap (ψ.comp φ) = (hausdorffQuotientMap ψ).comp (hausdorffQuotientMap φ) :=
  hausdorffQuotient_ext (by ext x; simp)

section Permanence

variable {X : Type u} [TopologicalSpace X]

/-- Nonemptiness is preserved by `HausdorffQuotient`. -/
instance instNonemptyHausdorffQuotient [Nonempty X] : Nonempty (HausdorffQuotient X) :=
  Nonempty.map hausdorffQuotientMk ‹_›

/-- Inhabitation is preserved by `HausdorffQuotient`. -/
instance instInhabitedHausdorffQuotient [Inhabited X] : Inhabited (HausdorffQuotient X) :=
  ⟨hausdorffQuotientMk default⟩

/-- Subsingleton spaces have subsingleton universal Hausdorff reflection. -/
instance instSubsingletonHausdorffQuotient [Subsingleton X] :
    Subsingleton (HausdorffQuotient X) :=
  hausdorffQuotientMk_surjective.subsingleton

/-- Compactness is preserved by `HausdorffQuotient`. -/
instance instCompactSpaceHausdorffQuotient [CompactSpace X] :
    CompactSpace (HausdorffQuotient X) :=
  hausdorffQuotientMk_surjective.compactSpace hausdorffQuotientMk.continuous

/-- Preconnectedness is preserved by `HausdorffQuotient`. -/
instance instPreconnectedSpaceHausdorffQuotient [PreconnectedSpace X] :
    PreconnectedSpace (HausdorffQuotient X) :=
  ⟨by
    rw [← hausdorffQuotientMk_surjective.range_eq, ← Set.image_univ]
    exact isPreconnected_univ.image _ hausdorffQuotientMk.continuous.continuousOn⟩

/-- Connectedness is preserved by `HausdorffQuotient`. -/
instance instConnectedSpaceHausdorffQuotient [ConnectedSpace X] :
    ConnectedSpace (HausdorffQuotient X) :=
  hausdorffQuotientMk_surjective.connectedSpace hausdorffQuotientMk.continuous

/-- When `X` is already Hausdorff (`T2Space`), the canonical surjection `hausdorffQuotientMk` is
a homeomorphism `X ≃ₜ HausdorffQuotient X`. -/
def hausdorffQuotientHomeomorph [T2Space X] : X ≃ₜ HausdorffQuotient X where
  toFun := hausdorffQuotientMk
  invFun := hausdorffQuotientLift (ContinuousMap.id X)
  left_inv x := hausdorffQuotientLift_mk (ContinuousMap.id X) x
  right_inv q := by
    obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q
    simp
  continuous_toFun := hausdorffQuotientMk.continuous
  continuous_invFun := (hausdorffQuotientLift (ContinuousMap.id X)).continuous

/-- Evaluating `hausdorffQuotientHomeomorph` applies `hausdorffQuotientMk`. -/
@[simp, grind =]
theorem hausdorffQuotientHomeomorph_apply [T2Space X] (x : X) :
    hausdorffQuotientHomeomorph x = hausdorffQuotientMk x := by
  rfl

/-- Evaluating `hausdorffQuotientHomeomorph.symm` on `hausdorffQuotientMk x` yields `x`. -/
@[simp, grind =]
theorem hausdorffQuotientHomeomorph_symm_mk [T2Space X] (x : X) :
    hausdorffQuotientHomeomorph.symm (hausdorffQuotientMk x) = x := by
  exact hausdorffQuotientLift_mk (ContinuousMap.id X) x

/-- As a continuous map, `hausdorffQuotientHomeomorph` equals `hausdorffQuotientMk`. -/
theorem hausdorffQuotientHomeomorph_coe_continuousMap [T2Space X] :
    ((hausdorffQuotientHomeomorph (X := X) : X ≃ₜ HausdorffQuotient X) :
      C(X, HausdorffQuotient X)) = hausdorffQuotientMk := by
  rfl

end Permanence

end FunctorialityAndPermanence

end TopologicalSpace

section HomeomorphCongr

/-- Any homeomorphism `e : X ≃ₜ Y` induces a canonical homeomorphism between universal Hausdorff
reflections `HausdorffQuotient X ≃ₜ HausdorffQuotient Y`. -/
def Homeomorph.hausdorffQuotientCongr {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.HausdorffQuotient X ≃ₜ TopologicalSpace.HausdorffQuotient Y where
  toFun := TopologicalSpace.hausdorffQuotientMap (e : C(X, Y))
  invFun := TopologicalSpace.hausdorffQuotientMap (e.symm : C(Y, X))
  left_inv q := by
    obtain ⟨x, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
    simp
  right_inv q := by
    obtain ⟨y, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
    simp
  continuous_toFun := (TopologicalSpace.hausdorffQuotientMap (e : C(X, Y))).continuous
  continuous_invFun := (TopologicalSpace.hausdorffQuotientMap (e.symm : C(Y, X))).continuous

/-- Evaluating `Homeomorph.hausdorffQuotientCongr e` on `hausdorffQuotientMk x` yields
`hausdorffQuotientMk (e x)`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Homeomorph.hausdorffQuotientCongr e (TopologicalSpace.hausdorffQuotientMk x) =
      TopologicalSpace.hausdorffQuotientMk (e x) := by
  rfl

/-- Inversion compatibility for `Homeomorph.hausdorffQuotientCongr`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_symm {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (Homeomorph.hausdorffQuotientCongr e).symm = Homeomorph.hausdorffQuotientCongr e.symm := by
  rfl

/-- Identity homeomorphism invariance for `Homeomorph.hausdorffQuotientCongr`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_refl (X : Type u) [TopologicalSpace X] :
    Homeomorph.hausdorffQuotientCongr (Homeomorph.refl X) =
      Homeomorph.refl (TopologicalSpace.HausdorffQuotient X) := by
  ext q
  obtain ⟨x, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
  simp

/-- Composition compatibility for `Homeomorph.hausdorffQuotientCongr`. -/
@[simp, grind =]
theorem Homeomorph.hausdorffQuotientCongr_trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    Homeomorph.hausdorffQuotientCongr (e₁.trans e₂) =
      (Homeomorph.hausdorffQuotientCongr e₁).trans (Homeomorph.hausdorffQuotientCongr e₂) := by
  ext q
  obtain ⟨x, rfl⟩ := TopologicalSpace.hausdorffQuotientMk_surjective q
  simp

end HomeomorphCongr

namespace TopologicalSpace

open Set Topology
open _root_.TopologicalSpace (LineWithTwoOrigins)

section Benchmarks

/-- Although `LineWithTwoOrigins.origin false ≠ LineWithTwoOrigins.origin true`, the universal
Hausdorff reflection identifies the two origins. -/
theorem lineWithTwoOrigins_hausdorffQuotientMk_origins :
    LineWithTwoOrigins.origin false ≠ LineWithTwoOrigins.origin true ∧
      hausdorffQuotientMk (LineWithTwoOrigins.origin false) =
        hausdorffQuotientMk (LineWithTwoOrigins.origin true) := by
  refine ⟨LineWithTwoOrigins.origin_false_ne_origin_true, ?_⟩
  rw [hausdorffQuotientMk_eq_iff]
  intro Z _ _ f
  by_contra hne
  rcases t2_separation hne with ⟨U, V, hUo, hVo, hfa, hfb, hdisj⟩
  have hW : IsOpen (LineWithTwoOrigins.chart false ⁻¹' (f ⁻¹' U) ∩
      LineWithTwoOrigins.chart true ⁻¹' (f ⁻¹' V)) :=
    ((hUo.preimage f.continuous).preimage (LineWithTwoOrigins.continuous_chart false)).inter
      ((hVo.preimage f.continuous).preimage (LineWithTwoOrigins.continuous_chart true))
  have h0 : (0 : ℝ) ∈ LineWithTwoOrigins.chart false ⁻¹' (f ⁻¹' U) ∩
      LineWithTwoOrigins.chart true ⁻¹' (f ⁻¹' V) := by
    refine ⟨?_, ?_⟩
    · simpa [LineWithTwoOrigins.chart_zero] using hfa
    · simpa [LineWithTwoOrigins.chart_zero] using hfb
  rcases Metric.isOpen_iff.mp hW 0 h0 with ⟨ε, hε, hball⟩
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hε
  obtain ⟨htU, htV⟩ := hball ht_mem
  have hchart : LineWithTwoOrigins.chart false (ε / 2) =
      LineWithTwoOrigins.chart true (ε / 2) :=
    LineWithTwoOrigins.chart_eq_of_ne_zero ht_pos.ne' false true
  exact Set.disjoint_left.mp hdisj htU (hchart ▸ htV)

/-- Explicit homeomorphism identifying the universal Hausdorff reflection of `LineWithTwoOrigins`
with the Euclidean line `ℝ`. -/
def lineWithTwoOriginsHausdorffQuotientHomeomorph :
    HausdorffQuotient LineWithTwoOrigins ≃ₜ ℝ where
  toFun := hausdorffQuotientLift
    ⟨LineWithTwoOrigins.proj, LineWithTwoOrigins.continuous_proj⟩
  invFun x := hausdorffQuotientMk (LineWithTwoOrigins.chart false x)
  left_inv q := by
    obtain ⟨p, rfl⟩ := hausdorffQuotientMk_surjective q
    induction p using Quotient.inductionOn with
    | h xb =>
      rcases xb with ⟨x, b⟩
      rw [hausdorffQuotientLift_mk, ← LineWithTwoOrigins.mk_def (x, b)]
      change hausdorffQuotientMk (LineWithTwoOrigins.chart false
          (LineWithTwoOrigins.proj (LineWithTwoOrigins.mk (x, b)))) =
        hausdorffQuotientMk (LineWithTwoOrigins.mk (x, b))
      rw [LineWithTwoOrigins.proj_mk, ← LineWithTwoOrigins.chart_def]
      by_cases hx : x = 0
      · subst hx
        cases b
        · rfl
        · simpa [LineWithTwoOrigins.chart_zero] using
            lineWithTwoOrigins_hausdorffQuotientMk_origins.2
      · rw [LineWithTwoOrigins.chart_eq_of_ne_zero hx false b]
  right_inv x := LineWithTwoOrigins.proj_chart false x
  continuous_toFun :=
    (hausdorffQuotientLift ⟨LineWithTwoOrigins.proj, LineWithTwoOrigins.continuous_proj⟩).continuous
  continuous_invFun :=
    hausdorffQuotientMk.continuous.comp (LineWithTwoOrigins.continuous_chart false)

/-- Evaluating `lineWithTwoOriginsHausdorffQuotientHomeomorph` on `hausdorffQuotientMk p` computes
the coordinate projection `LineWithTwoOrigins.proj p`. -/
@[simp, grind =]
theorem lineWithTwoOriginsHausdorffQuotientHomeomorph_mk (p : LineWithTwoOrigins) :
    lineWithTwoOriginsHausdorffQuotientHomeomorph (hausdorffQuotientMk p) =
      LineWithTwoOrigins.proj p := by
  exact hausdorffQuotientLift_mk ⟨LineWithTwoOrigins.proj, LineWithTwoOrigins.continuous_proj⟩ p

/-- Evaluating `lineWithTwoOriginsHausdorffQuotientHomeomorph.symm` at `x : ℝ` gives the image of
`LineWithTwoOrigins.chart false x` in the Hausdorff reflection. -/
@[simp, grind =]
theorem lineWithTwoOriginsHausdorffQuotientHomeomorph_symm_apply (x : ℝ) :
    lineWithTwoOriginsHausdorffQuotientHomeomorph.symm x =
      hausdorffQuotientMk (LineWithTwoOrigins.chart false x) := by
  rfl

/-- The universal Hausdorff reflection of any topological space with an indiscrete topology is a
subsingleton. -/
instance instSubsingletonHausdorffQuotientOfIndiscreteTopology (X : Type u) [TopologicalSpace X]
    [IndiscreteTopology X] : Subsingleton (HausdorffQuotient X) where
  allEq q₁ q₂ := by
    obtain ⟨x, rfl⟩ := hausdorffQuotientMk_surjective q₁
    obtain ⟨y, rfl⟩ := hausdorffQuotientMk_surjective q₂
    rw [hausdorffQuotientMk_eq_iff]
    intro Z _ _ f
    exact ((Inseparable.all x y).map f.continuous).eq

/-- The universal Hausdorff reflection of `(X, ⊤)` (indiscrete topology) is a subsingleton. -/
theorem subsingleton_hausdorffQuotient_top (X : Type u) :
    Subsingleton (@HausdorffQuotient X ⊤) :=
  @instSubsingletonHausdorffQuotientOfIndiscreteTopology X ⊤ inferInstance

end Benchmarks

section CompactQuotient

/-- Compact-to-Hausdorff quotient homeomorphism induced by a continuous surjection whose fibers
equal the equivalence classes of `s`. -/
noncomputable def homeoQuotientOfLift {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (s : Setoid X) (f : X → Y)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_eq : ∀ a b, f a = f b ↔ s.r a b) : Quotient s ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quotient.lift f fun a b hab ↦ (hf_eq a b).mpr hab)
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b
      (fun x y h' ↦ Quotient.sound ((hf_eq x y).mp h')) hab,
     fun y ↦ by obtain ⟨x, rfl⟩ := hf_surj y; exact ⟨⟦x⟧, rfl⟩⟩)
    (continuous_quot_lift _ hf_cont)

/-- Evaluating `homeoQuotientOfLift` at a quotient class `Quotient.mk s x` recovers `f x`. -/
@[simp] theorem homeoQuotientOfLift_mk {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (s : Setoid X) (f : X → Y) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_eq : ∀ a b, f a = f b ↔ s.r a b) (x : X) :
    homeoQuotientOfLift s f hf_cont hf_surj hf_eq (Quotient.mk s x) = f x := by
  rfl

end CompactQuotient

end TopologicalSpace

end PaperLib
