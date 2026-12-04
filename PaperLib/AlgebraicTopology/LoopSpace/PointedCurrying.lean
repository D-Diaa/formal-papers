/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import TauCeti.CategoryTheory.Category.Pointed.Closed

/-!
# Pointed Loop-Suspension Currying Across Universe Levels

This module develops universe-polymorphic pointed maps, indexed pointed loop spaces, and
smash-bipointed maps on Mathlib's `Pointed` carrier, establishing the three-variable natural
loop-suspension currying bijection across independent universe levels, bridging its
single-universe specialization directly to `TauCeti`'s closed symmetric monoidal smash-product
adjunction on `Pointed`, and recording the forgetful comparison and separation with
`TauCeti.PointedHomotopySet.loopMapRight`:
- **Pointed maps (`PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap`)**: basepoint-preserving functions
  $f : X \to Y$ ($f(x_0) = y_0$) between pointed sets in independent universes `u` and `v`,
  equipped with `FunLike`, identity, constant basepoint maps, composition, precomposition pullback,
  nontrivial positive and negative witnesses on $(\mathbb{N}, 0)$, and the single-universe hom-set
  bijection `PointedMap.equivHom : PointedMap X Y ≃ (X ⟶ Y)`;
- **Indexed pointed loop spaces (`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace`)**:
  the pointed set $\Omega_I Y = (\mathrm{Hom}_*(I, Y), \mathrm{const}_{I, Y})$, its contravariant
  precomposition action `PointedMap.loopMapLeft` ($\Omega_k Y$), its covariant postcomposition
  action `PointedMap.pointedLoopMapRight` ($\Omega_I g$), and the single-universe isomorphism
  `PointedMap.loopSpaceIsoIhom : PointedMap.loopSpace I Y ≅ (Pointed.ihom I).obj Y`;
- **Smash-bipointed maps (`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap`)**: two-variable maps
  $F : X \times I \to Y$ vanishing along the wedge $(\{x_0\} \times I) \cup (X \times \{i_0\})$
  across independent universes `u`, `v`, `w`, nontrivial positive and negative witnesses on
  $(\mathbb{N}, 0)$, and the single-universe universal descent bijection
  `SmashBipointedMap.equivSmashHom : SmashBipointedMap X I Y ≃ (Pointed.smash X I ⟶ Y)`;
- **Loop-suspension currying
  (`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv`)**: the
  canonical evaluation bijection $\mathrm{Hom}_*(X, \Omega_I Y) \simeq \mathrm{Hom}_{\wedge}(X
  \times I, Y)$ natural in all three variables across independent universe levels, together with its
  single-universe coherence bridge `PointedMap.loopSuspensionAdjunctionEquiv_eq_tensorHomEquiv` to
  `Pointed.tensorHomEquiv` along smash braiding;
- **Comparison with topological loop-homotopy sets
  (`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.homotopySetLoopMapRight`)**: whereas
  `TauCeti.PointedHomotopySet.loopMapRight` acts on pointed homotopy classes $[W, \Omega X]_*$ of
  continuous based maps into the topological loop space $\mathrm{Path}(x_0, x_0)$,
  `PointedMap.pointedLoopMapRight` acts on unquotiented pointed-set maps $\mathrm{Hom}_*(I, Y)$ for
  an arbitrary pointed set `I` without topology. Forgetting continuity intertwines
  `TauCeti.BasedMap.map` along `f.loopMap hf` with `PointedMap.pointedLoopMapRight`, while on
  `(Bool, false)` the pointed-set loop space is nontrivial and the topological loop homotopy set is
  subsingleton.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`: basepoint-preservation predicate
  $f(x_0) = y_0$ for maps between pointed sets across independent universe levels.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.id`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.const`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.comp`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pullback`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom`: bundled universe-polymorphic pointed
  maps and single-universe categorical hom-set equivalence.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopMapLeft`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpaceIsoIhom`: $I$-indexed pointed loop
  space $\Omega_I Y$, its contravariant and covariant actions, and its isomorphism with
  `(Pointed.ihom I).obj Y`.
- `PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.const`,
  `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.equivSmashHom`: wedge-vanishing
  predicate, bundled smash-bipointed maps, and universal descent equivalence to
  `Pointed.smash X I ⟶ Y`.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv`: three-variable
  loop-suspension currying equivalence across independent universe levels.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.basedMapToLoopSpace`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.continuousLoopToPointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.homotopySetLoopMapRight`: forgetful maps from
  continuous based loop spaces and pointed homotopy sets to pointed-set loop spaces.

## Main results

- `PaperLib.AlgebraicTopology.LoopSpace.exists_isPointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.exists_not_isPointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.exists_isSmashBipointedMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.exists_not_isSmashBipointedMap`: non-vacuity and
  non-tautology witnesses on $(\mathbb{N}, 0)$.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopMapLeft_id`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopMapLeft_comp`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight_id`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight_comp`: functoriality laws
  of the indexed pointed-set loop space.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv_naturality_left`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv_naturality_mid`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv_naturality_right`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv_eq_tensorHomEquiv`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.tensorHomEquiv_eq_loopSuspensionAdjunctionEquiv`:
  three-variable naturality of currying and single-universe coherence with `Pointed.tensorHomEquiv`.
- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.basedMapToLoopSpace_map_loopMap`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.homotopySetLoopMapRight_mk`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.bool_loopSpace_nontrivial`,
  `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.bool_homotopySet_loop_subsingleton`: forgetful
  commutation and separation witnesses distinguishing `PointedMap.pointedLoopMapRight` from
  `TauCeti.PointedHomotopySet.loopMapRight`.

## References

* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. IV and Ch. VII, Section VII.7, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2,
  MR1712872.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch. 0
  and Ch. 4, Section 4.1, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

pointed map, indexed loop space, smash product, loop-suspension currying, adjunction
-/

public section

open CategoryTheory MonoidalCategory

namespace PaperLib.AlgebraicTopology.LoopSpace

/-! ### 1. Pointed maps and basepoint-preservation predicates -/

section IsPointedMap

universe u v w

/-- A function $f : X \to Y$ between pointed sets in possibly distinct universes is *pointed* if it
maps the basepoint of $X$ to the basepoint of $Y$. -/
def IsPointedMap (X : Pointed.{u}) (Y : Pointed.{v}) (f : X → Y) : Prop :=
  f X.point = Y.point

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap` as
$f(x_0) = y_0$. -/
theorem isPointedMap_def (X : Pointed.{u}) (Y : Pointed.{v}) (f : X → Y) :
    IsPointedMap X Y f ↔ f X.point = Y.point :=
  Iff.rfl

/-- Characterization of `PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap` as
$f(x_0) = y_0$. -/
@[simp, grind =]
theorem isPointedMap_iff {X : Pointed.{u}} {Y : Pointed.{v}} {f : X → Y} :
    IsPointedMap X Y f ↔ f X.point = Y.point :=
  Iff.rfl

/-- The identity map on any pointed set $X$ satisfies
`PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`. -/
theorem isPointedMap_id (X : Pointed.{u}) :
    IsPointedMap X X id := by
  rw [isPointedMap_iff]
  rfl

/-- The constant map at the basepoint of $Y$ satisfies
`PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`. -/
theorem isPointedMap_const (X : Pointed.{u}) (Y : Pointed.{v}) :
    IsPointedMap X Y (fun _ ↦ Y.point) := by
  rw [isPointedMap_iff]

/-- Composition of basepoint-preserving maps across independent universes satisfies
`PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`. -/
theorem IsPointedMap.comp {X : Pointed.{u}} {Y : Pointed.{v}} {Z : Pointed.{w}}
    {g : Y → Z} {f : X → Y} (hg : IsPointedMap Y Z g) (hf : IsPointedMap X Y f) :
    IsPointedMap X Z (g ∘ f) := by
  rw [isPointedMap_iff] at hg hf ⊢
  rw [Function.comp_apply, hf, hg]

/-- Non-vacuity witness: the nontrivial pointed set $(\mathbb{N}, 0)$ lifted to universe $u$ admits
the pointed doubling self-map $n \mapsto 2n$. -/
theorem exists_isPointedMap :
    ∃ (X : Pointed.{u}) (f : X → X), Nontrivial X ∧ IsPointedMap X X f :=
  ⟨Pointed.of (ULift.up 0 : ULift.{u} ℕ),
    fun n ↦ ULift.up (2 * n.down),
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (ULift.up.inj h)⟩⟩,
    rfl⟩

/-- Non-tautology witness: the nontrivial pointed set $(\mathbb{N}, 0)$ lifted to universe $u$
admits the successor self-map $n \mapsto n + 1$, which does not satisfy
`PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`. -/
theorem exists_not_isPointedMap :
    ∃ (X : Pointed.{u}) (f : X → X), Nontrivial X ∧ ¬ IsPointedMap X X f :=
  ⟨Pointed.of (ULift.up 0 : ULift.{u} ℕ),
    fun n ↦ ULift.up (n.down + 1),
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (ULift.up.inj h)⟩⟩,
    fun h ↦ Nat.succ_ne_zero 0 (ULift.up.inj h)⟩

end IsPointedMap

/-! ### 2. Bundled pointed maps and indexed pointed loop spaces -/

section PointedMap

universe u u₁ u₂ u₃ v v₁ v₂ v₃ w

/-- Bundled pointed maps $\mathrm{Hom}_*(X, Y)$ between pointed sets $X$ and $Y$ in possibly
distinct universe levels `u` and `v`. -/
@[expose]
def PointedMap (X : Pointed.{u}) (Y : Pointed.{v}) : Type (max u v) :=
  { f : X → Y // IsPointedMap X Y f }

namespace PointedMap

/-- Function-like coercion from `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` to functions
$X \to Y$. -/
instance instFunLike (X : Pointed.{u}) (Y : Pointed.{v}) :
    FunLike (PointedMap X Y) X Y where
  coe f := f.1
  coe_injective _ _ := Subtype.ext

/-- Two pointed maps in `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` are equal if they
agree at every $x \in X$. -/
@[ext]
theorem ext {X : Pointed.{u}} {Y : Pointed.{v}} {f₁ f₂ : PointedMap X Y}
    (h : ∀ x : X, f₁ x = f₂ x) :
    f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Constructs a bundled `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` from a map
$f : X \to Y$ and a proof of `PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`. -/
def mk {X : Pointed.{u}} {Y : Pointed.{v}} (f : X → Y) (hf : IsPointedMap X Y f) :
    PointedMap X Y :=
  ⟨f, hf⟩

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.mk` as
subtype pairing. -/
theorem mk_def {X : Pointed.{u}} {Y : Pointed.{v}} (f : X → Y) (hf : IsPointedMap X Y f) :
    mk f hf = ⟨f, hf⟩ := by
  rw [mk]

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.mk f hf` at $x \in X$ yields
$f(x)$. -/
@[simp, grind =]
theorem mk_apply {X : Pointed.{u}} {Y : Pointed.{v}} (f : X → Y) (hf : IsPointedMap X Y f)
    (x : X) :
    mk f hf x = f x := by
  rw [mk_def]
  rfl

/-- Every bundled `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` satisfies
`PaperLib.AlgebraicTopology.LoopSpace.IsPointedMap`. -/
theorem isPointedMap {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) :
    IsPointedMap X Y f :=
  f.2

/-- Every bundled `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` sends the basepoint of $X$
to the basepoint of $Y$. -/
@[simp, grind =]
theorem map_point {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) :
    f X.point = Y.point :=
  f.2

/-- The identity pointed map $\mathrm{id}_X : X \to_* X$. -/
def id (X : Pointed.{u}) : PointedMap X X :=
  mk _root_.id (isPointedMap_id X)

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.id` via
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.mk`. -/
theorem id_def (X : Pointed.{u}) :
    PointedMap.id X = mk _root_.id (isPointedMap_id X) := by
  rw [PointedMap.id]

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.id X` at $x \in X$ returns $x$. -/
@[simp, grind =]
theorem id_apply (X : Pointed.{u}) (x : X) :
    PointedMap.id X x = x := by
  rw [id_def, mk_apply]
  rfl

/-- The constant pointed map $\mathrm{const}_{X, Y} : X \to_* Y$ sending every element to
$y_0$. -/
def const (X : Pointed.{u}) (Y : Pointed.{v}) : PointedMap X Y :=
  mk (fun _ ↦ Y.point) (isPointedMap_const X Y)

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.const` via
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.mk`. -/
theorem const_def (X : Pointed.{u}) (Y : Pointed.{v}) :
    const X Y = mk (fun _ ↦ Y.point) (isPointedMap_const X Y) := by
  rw [const]

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.const X Y` at any $x \in X$ yields
`Y.point`. -/
@[simp, grind =]
theorem const_apply (X : Pointed.{u}) (Y : Pointed.{v}) (x : X) :
    const X Y x = Y.point := by
  rw [const_def, mk_apply]

/-- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` is inhabited by
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.const X Y`. -/
instance instInhabited (X : Pointed.{u}) (Y : Pointed.{v}) : Inhabited (PointedMap X Y) :=
  ⟨const X Y⟩

/-- Composition $g \circ f : X \to_* Z$ of pointed maps across independent universes. -/
def comp {X : Pointed.{u}} {Y : Pointed.{v}} {Z : Pointed.{w}}
    (g : PointedMap Y Z) (f : PointedMap X Y) : PointedMap X Z :=
  mk (g ∘ f) (g.isPointedMap.comp f.isPointedMap)

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.comp` as
function composition. -/
theorem comp_def {X : Pointed.{u}} {Y : Pointed.{v}} {Z : Pointed.{w}}
    (g : PointedMap Y Z) (f : PointedMap X Y) :
    ⇑(comp g f) = g ∘ f := by
  rw [comp, mk_def]
  rfl

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.comp g f` at $x \in X$ yields
$g(f(x))$. -/
@[simp, grind =]
theorem comp_apply {X : Pointed.{u}} {Y : Pointed.{v}} {Z : Pointed.{w}}
    (g : PointedMap Y Z) (f : PointedMap X Y) (x : X) :
    comp g f x = g (f x) := by
  rw [comp, mk_apply]
  rfl

/-- Composition of pointed maps is associative across four independent universe levels. -/
theorem comp_assoc {W : Pointed.{u₁}} {X : Pointed.{u₂}} {Y : Pointed.{u₃}} {Z : Pointed.{v}}
    (h : PointedMap Y Z) (g : PointedMap X Y) (f : PointedMap W X) :
    comp (comp h g) f = comp h (comp g f) :=
  ext fun _ ↦ rfl

/-- Left identity law $\mathrm{id}_Y \circ f = f$ for
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.comp`. -/
@[simp, grind =]
theorem id_comp {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) :
    comp (PointedMap.id Y) f = f :=
  ext fun _ ↦ rfl

/-- Right identity law $f \circ \mathrm{id}_X = f$ for
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.comp`. -/
@[simp, grind =]
theorem comp_id {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) :
    comp f (PointedMap.id X) = f :=
  ext fun _ ↦ rfl

/-- Left absorption $\mathrm{const}_{Y, Z} \circ f = \mathrm{const}_{X, Z}$ for constant pointed
maps. -/
@[simp, grind =]
theorem const_comp {X : Pointed.{u}} {Y : Pointed.{v}} {Z : Pointed.{w}} (f : PointedMap X Y) :
    comp (const Y Z) f = const X Z :=
  ext fun _ ↦ rfl

/-- Right absorption $g \circ \mathrm{const}_{X, Y} = \mathrm{const}_{X, Z}$ for constant pointed
maps. -/
@[simp, grind =]
theorem comp_const {X : Pointed.{u}} {Y : Pointed.{v}} {Z : Pointed.{w}} (g : PointedMap Y Z) :
    comp g (const X Y) = const X Z :=
  ext fun _ ↦ g.map_point

/-- Precomposition pullback $f^* : \mathrm{Hom}_*(Y, Z) \to \mathrm{Hom}_*(X, Z)$ along a pointed
map $f : X \to_* Y$, sending $g \mapsto g \circ f$ and preserving the constant basepoint map. -/
def pullback {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) (Z : Pointed.{w}) :
    PointedMap (Pointed.of (const Y Z)) (Pointed.of (const X Z)) :=
  mk (fun g ↦ comp g f) (const_comp f)

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pullback` on
a pointed map $g : Y \to_* Z$. -/
theorem pullback_def {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) (Z : Pointed.{w})
    (g : PointedMap Y Z) :
    f.pullback Z g = comp g f := by
  rw [pullback]
  rfl

/-- Evaluating `f.pullback Z g` at $x \in X$ yields $g(f(x))$. -/
@[simp, grind =]
theorem pullback_apply {X : Pointed.{u}} {Y : Pointed.{v}} (f : PointedMap X Y) (Z : Pointed.{w})
    (g : PointedMap Y Z) (x : X) :
    (f.pullback Z g : PointedMap X Z) x = g (f x) := by
  rw [pullback_def, comp_apply]

/-- Canonical bijection between `PaperLib.AlgebraicTopology.LoopSpace.PointedMap X Y` and the
categorical hom-set `X ⟶ Y` when $X$ and $Y$ inhabit the same universe `u`. -/
def equivHom (X Y : Pointed.{u}) : PointedMap X Y ≃ (X ⟶ Y) where
  toFun f := ⟨f, f.map_point⟩
  invFun f := mk f.toFun f.map_point
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Pointed.Hom.ext rfl

/-- Definitional characterization of the underlying map of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom X Y f`. -/
theorem equivHom_def (X Y : Pointed.{u}) (f : PointedMap X Y) :
    (equivHom X Y f).toFun = ⇑f := by
  rw [equivHom]
  rfl

/-- Evaluating `(PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom X Y f).toFun` at
$x \in X$ yields $f(x)$. -/
@[simp, grind =]
theorem equivHom_apply (X Y : Pointed.{u}) (f : PointedMap X Y) (x : X) :
    (equivHom X Y f).toFun x = f x := by
  rw [equivHom_def]

/-- Evaluating `(PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom X Y).symm f` at
$x \in X$ yields `f.toFun x`. -/
@[simp, grind =]
theorem equivHom_symm_apply (X Y : Pointed.{u}) (f : X ⟶ Y) (x : X) :
    (equivHom X Y).symm f x = f.toFun x := by
  rw [equivHom]
  rfl

/-- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom` sends
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.id X` to the categorical identity `𝟙 X`. -/
@[simp, grind =]
theorem equivHom_id (X : Pointed.{u}) :
    equivHom X X (PointedMap.id X) = 𝟙 X := by
  apply Pointed.Hom.ext
  funext x
  rw [equivHom_apply, id_apply]
  rfl

/-- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom` translates
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.comp g f` to diagram-order categorical
composition `f ≫ g`. -/
@[simp, grind =]
theorem equivHom_comp {X Y Z : Pointed.{u}} (g : PointedMap Y Z) (f : PointedMap X Y) :
    equivHom X Z (comp g f) = equivHom X Y f ≫ equivHom Y Z g := by
  apply Pointed.Hom.ext
  funext x
  simp [equivHom_apply, comp_apply]

/-- `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom` sends
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.const I Y` to the basepoint of
`(Pointed.ihom I).obj Y`. -/
@[simp, grind =]
theorem equivHom_const (I Y : Pointed.{u}) :
    equivHom I Y (const I Y) = ((Pointed.ihom I).obj Y).point := by
  apply Pointed.Hom.ext
  funext i
  rfl

/-- The $I$-indexed pointed loop space $\Omega_I Y = (\mathrm{Hom}_*(I, Y), \mathrm{const}_{I, Y})$
of a pointed set $Y$ indexed by a pointed set $I$, across independent universes `u` and `v`. -/
@[expose]
def loopSpace (I : Pointed.{u}) (Y : Pointed.{v}) : Pointed.{max u v} :=
  Pointed.of (const I Y)

/-- Function-like coercion from elements of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace I Y` to functions $I \to Y$. -/
instance instFunLikeLoopSpace (I : Pointed.{u}) (Y : Pointed.{v}) :
    FunLike (loopSpace I Y) I Y :=
  instFunLike I Y

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace I Y`
as `Pointed.of (const I Y)`. -/
theorem loopSpace_def (I : Pointed.{u}) (Y : Pointed.{v}) :
    loopSpace I Y = Pointed.of (const I Y) :=
  rfl

/-- The underlying type of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace I Y` is
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap I Y`. -/
theorem coe_loopSpace (I : Pointed.{u}) (Y : Pointed.{v}) :
    ↥(loopSpace I Y) = PointedMap I Y :=
  rfl

/-- The basepoint of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace I Y` is
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.const I Y`. -/
@[simp, grind =]
theorem loopSpace_point (I : Pointed.{u}) (Y : Pointed.{v}) :
    (loopSpace I Y).point = const I Y :=
  rfl

/-- Contravariant functoriality $\Omega_h Y : \Omega_{I_2} Y \to_* \Omega_{I_1} Y$ of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace` in the indexing pointed set $I$ by
precomposition. -/
def loopMapLeft {I₁ : Pointed.{u₁}} {I₂ : Pointed.{u₂}} (h : PointedMap I₁ I₂)
    (Y : Pointed.{v}) : PointedMap (loopSpace I₂ Y) (loopSpace I₁ Y) :=
  h.pullback Y

/-- Definitional characterization of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopMapLeft` as
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pullback`. -/
theorem loopMapLeft_def {I₁ : Pointed.{u₁}} {I₂ : Pointed.{u₂}} (h : PointedMap I₁ I₂)
    (Y : Pointed.{v}) :
    loopMapLeft h Y = h.pullback Y := by
  rw [loopMapLeft]

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopMapLeft h Y` on a loop
$\gamma \in \Omega_{I_2} Y$ and index $t \in I_1$ yields $\gamma(h(t))$. -/
@[simp, grind =]
theorem loopMapLeft_apply {I₁ : Pointed.{u₁}} {I₂ : Pointed.{u₂}} (h : PointedMap I₁ I₂)
    (Y : Pointed.{v}) (γ : loopSpace I₂ Y) (t : I₁) :
    loopMapLeft h Y γ t = γ (h t) := by
  rw [loopMapLeft_def, pullback]
  rfl

/-- Identity law $\Omega_{\mathrm{id}_I} Y = \mathrm{id}_{\Omega_I Y}$ for contravariant
functoriality of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace`. -/
@[simp, grind =]
theorem loopMapLeft_id (I : Pointed.{u}) (Y : Pointed.{v}) :
    loopMapLeft (PointedMap.id I) Y = PointedMap.id (loopSpace I Y) :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- Composition law $\Omega_{h_2 \circ h_1} Y = \Omega_{h_1} Y \circ \Omega_{h_2} Y$ for
contravariant functoriality of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace`. -/
@[simp, grind =]
theorem loopMapLeft_comp {I₁ : Pointed.{u₁}} {I₂ : Pointed.{u₂}} {I₃ : Pointed.{u₃}}
    (h₂ : PointedMap I₂ I₃) (h₁ : PointedMap I₁ I₂) (Y : Pointed.{v}) :
    loopMapLeft (comp h₂ h₁) Y = comp (loopMapLeft h₁ Y) (loopMapLeft h₂ Y) :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- Covariant functoriality $\Omega_I g : \Omega_I Y_1 \to_* \Omega_I Y_2$ of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace` in the target pointed set $Y$ by
postcomposition. Unlike `TauCeti.PointedHomotopySet.loopMapRight`, which acts on pointed homotopy
classes $[W, \Omega X]_*$ of based continuous maps into the topological loop space `Path x₀ x₀`,
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight` acts on unquotiented
pointed-set maps $\mathrm{Hom}_*(I, Y)$ indexed by an arbitrary pointed set `I` without
topology. -/
def pointedLoopMapRight (I : Pointed.{u}) {Y₁ : Pointed.{v₁}} {Y₂ : Pointed.{v₂}}
    (g : PointedMap Y₁ Y₂) :
    PointedMap (loopSpace I Y₁) (loopSpace I Y₂) :=
  mk (fun γ ↦ comp g γ) (comp_const g)

/-- Definitional characterization of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight` on a loop
$\gamma \in \Omega_I Y_1$. -/
theorem pointedLoopMapRight_def (I : Pointed.{u}) {Y₁ : Pointed.{v₁}} {Y₂ : Pointed.{v₂}}
    (g : PointedMap Y₁ Y₂) (γ : loopSpace I Y₁) :
    pointedLoopMapRight I g γ = comp g γ := by
  rw [pointedLoopMapRight]
  rfl

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight I g` on a loop
$\gamma \in \Omega_I Y_1$ and index $t \in I$ yields $g(\gamma(t))$. -/
@[simp, grind =]
theorem pointedLoopMapRight_apply (I : Pointed.{u}) {Y₁ : Pointed.{v₁}} {Y₂ : Pointed.{v₂}}
    (g : PointedMap Y₁ Y₂) (γ : loopSpace I Y₁) (t : I) :
    pointedLoopMapRight I g γ t = g (γ t) := by
  rw [pointedLoopMapRight_def]
  rfl

/-- Identity law $\Omega_I(\mathrm{id}_Y) = \mathrm{id}_{\Omega_I Y}$ for covariant functoriality
of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace`. -/
@[simp, grind =]
theorem pointedLoopMapRight_id (I : Pointed.{u}) (Y : Pointed.{v}) :
    pointedLoopMapRight I (PointedMap.id Y) = PointedMap.id (loopSpace I Y) :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- Composition law $\Omega_I(g_2 \circ g_1) = \Omega_I g_2 \circ \Omega_I g_1$ for covariant
functoriality of `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace`. -/
@[simp, grind =]
theorem pointedLoopMapRight_comp (I : Pointed.{u}) {Y₁ : Pointed.{v₁}} {Y₂ : Pointed.{v₂}}
    {Y₃ : Pointed.{v₃}} (g₂ : PointedMap Y₂ Y₃) (g₁ : PointedMap Y₁ Y₂) :
    pointedLoopMapRight I (comp g₂ g₁) =
      comp (pointedLoopMapRight I g₂) (pointedLoopMapRight I g₁) :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- Canonical isomorphism `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace I Y ≅
(Pointed.ihom I).obj Y` in `Pointed.{u}` when $I$ and $Y$ inhabit the same universe `u`. -/
def loopSpaceIsoIhom (I Y : Pointed.{u}) :
    loopSpace I Y ≅ (Pointed.ihom I).obj Y where
  hom := ⟨equivHom I Y, equivHom_const I Y⟩
  inv := ⟨(equivHom I Y).symm, ext fun _ ↦ rfl⟩
  hom_inv_id := Pointed.Hom.ext (equivHom I Y).symm_comp_self
  inv_hom_id := Pointed.Hom.ext (equivHom I Y).self_comp_symm

/-- Definitional characterization of the forward morphism of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpaceIsoIhom`. -/
theorem loopSpaceIsoIhom_def (I Y : Pointed.{u}) :
    (loopSpaceIsoIhom I Y).hom = ⟨equivHom I Y, equivHom_const I Y⟩ := by
  rw [loopSpaceIsoIhom]

/-- Applying the forward morphism of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpaceIsoIhom I Y` to $\gamma \in \Omega_I Y$
and evaluating at $i \in I$ yields $\gamma(i)$. -/
@[simp, grind =]
theorem loopSpaceIsoIhom_hom_apply_apply (I Y : Pointed.{u}) (γ : loopSpace I Y) (i : I) :
    ((loopSpaceIsoIhom I Y).hom.toFun γ).toFun i = γ i := by
  rw [loopSpaceIsoIhom_def]
  exact equivHom_apply I Y γ i

/-- Applying the inverse morphism of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpaceIsoIhom I Y` to
$\gamma \in \mathrm{Hom}(I, Y)$ and evaluating at $i \in I$ yields `γ.toFun i`. -/
@[simp, grind =]
theorem loopSpaceIsoIhom_inv_apply_apply (I Y : Pointed.{u}) (γ : (Pointed.ihom I).obj Y)
    (i : I) :
    (loopSpaceIsoIhom I Y).inv.toFun γ i = γ.toFun i := by
  rw [loopSpaceIsoIhom]
  exact equivHom_symm_apply I Y γ i

end PointedMap

end PointedMap

/-! ### 3. Smash-bipointed maps and universal descent -/

section SmashBipointedMap

universe u v w

/-- A two-variable map $F : X \times I \to Y$ across pointed sets in possibly distinct universes is
*smash-bipointed* if it vanishes on both coordinate slices through the basepoints:
$F(x_0, i) = y_0$ for all $i \in I$ and $F(x, i_0) = y_0$ for all $x \in X$. -/
def IsSmashBipointedMap (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w})
    (F : X × I → Y) : Prop :=
  (∀ i : I, F (X.point, i) = Y.point) ∧ (∀ x : X, F (x, I.point) = Y.point)

/-- Definitional characterization of
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
theorem isSmashBipointedMap_def (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w})
    (F : X × I → Y) :
    IsSmashBipointedMap X I Y F ↔
      (∀ i : I, F (X.point, i) = Y.point) ∧ (∀ x : X, F (x, I.point) = Y.point) :=
  Iff.rfl

/-- Characterization of `PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap` via left and
right basepoint slices. -/
@[grind =]
theorem isSmashBipointedMap_iff {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    {F : X × I → Y} :
    IsSmashBipointedMap X I Y F ↔
      (∀ i : I, F (X.point, i) = Y.point) ∧ (∀ x : X, F (x, I.point) = Y.point) :=
  Iff.rfl

/-- Left wedge vanishing $F(x_0, i) = y_0$ for a map satisfying
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
theorem IsSmashBipointedMap.map_point_left {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    {F : X × I → Y} (hF : IsSmashBipointedMap X I Y F) (i : I) :
    F (X.point, i) = Y.point :=
  hF.1 i

/-- Right wedge vanishing $F(x, i_0) = y_0$ for a map satisfying
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
theorem IsSmashBipointedMap.map_point_right {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    {F : X × I → Y} (hF : IsSmashBipointedMap X I Y F) (x : X) :
    F (x, I.point) = Y.point :=
  hF.2 x

/-- The constant map at `Y.point` on $X \times I$ satisfies
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
theorem isSmashBipointedMap_const (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) :
    IsSmashBipointedMap X I Y (fun _ ↦ Y.point) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Non-vacuity witness: the nontrivial pointed set $(\mathbb{N}, 0)$ lifted to universe $u$ admits
the smash-bipointed multiplication $(m, n) \mapsto m n$. -/
theorem exists_isSmashBipointedMap :
    ∃ (X : Pointed.{u}) (F : X × X → X), Nontrivial X ∧ IsSmashBipointedMap X X X F :=
  ⟨Pointed.of (ULift.up 0 : ULift.{u} ℕ),
    fun p ↦ ULift.up (p.1.down * p.2.down),
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (ULift.up.inj h)⟩⟩,
    ⟨fun b ↦ congrArg ULift.up (Nat.zero_mul b.down),
      fun a ↦ congrArg ULift.up (Nat.mul_zero a.down)⟩⟩

/-- Non-tautology witness: the nontrivial pointed set $(\mathbb{N}, 0)$ lifted to universe $u$
admits the constant map $(m, n) \mapsto 1$, which does not satisfy
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
theorem exists_not_isSmashBipointedMap :
    ∃ (X : Pointed.{u}) (F : X × X → X), Nontrivial X ∧ ¬ IsSmashBipointedMap X X X F :=
  ⟨Pointed.of (ULift.up 0 : ULift.{u} ℕ),
    fun _ ↦ ULift.up 1,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (ULift.up.inj h)⟩⟩,
    fun h ↦ Nat.one_ne_zero (ULift.up.inj (h.map_point_left (ULift.up 0)))⟩

/-- Bundled smash-bipointed maps $\mathrm{Hom}_{\wedge}(X \times I, Y)$ from $(X, x_0)$ and
$(I, i_0)$ to $(Y, y_0)$ across independent universe levels `u`, `v`, and `w`. -/
@[expose]
def SmashBipointedMap (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) :
    Type (max u v w) :=
  { F : X × I → Y // IsSmashBipointedMap X I Y F }

namespace SmashBipointedMap

/-- Function-like coercion from `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y` to
functions $X \times I \to Y$. -/
instance instFunLike (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) :
    FunLike (SmashBipointedMap X I Y) (X × I) Y where
  coe F := F.1
  coe_injective _ _ := Subtype.ext

/-- Two smash-bipointed maps in `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y` are
equal if they agree at every pair $(x, i) \in X \times I$. -/
@[ext]
theorem ext {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    {F₁ F₂ : SmashBipointedMap X I Y} (h : ∀ (x : X) (i : I), F₁ (x, i) = F₂ (x, i)) :
    F₁ = F₂ :=
  DFunLike.ext F₁ F₂ fun ⟨x, i⟩ ↦ h x i

/-- Constructs a bundled `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y` from
$F : X \times I \to Y$ and a proof of
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
def mk {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}} (F : X × I → Y)
    (hF : IsSmashBipointedMap X I Y F) : SmashBipointedMap X I Y :=
  ⟨F, hF⟩

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.mk` as
subtype pairing. -/
theorem mk_def {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}} (F : X × I → Y)
    (hF : IsSmashBipointedMap X I Y F) :
    mk F hF = ⟨F, hF⟩ := by
  rw [mk]

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.mk F hF` at
$p \in X \times I$ yields $F(p)$. -/
@[simp, grind =]
theorem mk_apply {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}} (F : X × I → Y)
    (hF : IsSmashBipointedMap X I Y F) (p : X × I) :
    mk F hF p = F p := by
  rw [mk_def]
  rfl

/-- Every bundled `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y` satisfies
`PaperLib.AlgebraicTopology.LoopSpace.IsSmashBipointedMap`. -/
theorem isSmashBipointedMap {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    (F : SmashBipointedMap X I Y) :
    IsSmashBipointedMap X I Y F :=
  F.2

/-- Left basepoint vanishing $F(x_0, i) = y_0$ for any bundled
`PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y`. -/
@[simp, grind =]
theorem map_point_left {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    (F : SmashBipointedMap X I Y) (i : I) :
    F (X.point, i) = Y.point :=
  F.2.1 i

/-- Right basepoint vanishing $F(x, i_0) = y_0$ for any bundled
`PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y`. -/
@[simp, grind =]
theorem map_point_right {X : Pointed.{u}} {I : Pointed.{v}} {Y : Pointed.{w}}
    (F : SmashBipointedMap X I Y) (x : X) :
    F (x, I.point) = Y.point :=
  F.2.2 x

/-- The constant smash-bipointed map sending every pair $(x, i) \in X \times I$ to
`Y.point`. -/
def const (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) : SmashBipointedMap X I Y :=
  mk (fun _ ↦ Y.point) (isSmashBipointedMap_const X I Y)

/-- Definitional characterization of `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.const`
via `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.mk`. -/
theorem const_def (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) :
    const X I Y = mk (fun _ ↦ Y.point) (isSmashBipointedMap_const X I Y) := by
  rw [const]

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.const X I Y` at any
$p \in X \times I$ yields `Y.point`. -/
@[simp, grind =]
theorem const_apply (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) (p : X × I) :
    const X I Y p = Y.point := by
  rw [const_def, mk_apply]

/-- `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y` is inhabited by
`PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.const X I Y`. -/
instance instInhabited (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) :
    Inhabited (SmashBipointedMap X I Y) :=
  ⟨const X I Y⟩

/-- Universal descent bijection
`PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap X I Y ≃ (Pointed.smash X I ⟶ Y)` when $X$,
$I$, and $Y$ inhabit a common universe `u`, induced by `Pointed.smash.lift` and
`Pointed.smash.mk`. -/
def equivSmashHom (X I Y : Pointed.{u}) :
    SmashBipointedMap X I Y ≃ (Pointed.smash X I ⟶ Y) where
  toFun F := Pointed.smash.lift (fun x i ↦ F (x, i)) F.map_point_left F.map_point_right
  invFun h := mk (fun p ↦ h.toFun (Pointed.smash.mk p.1 p.2))
    ⟨fun i ↦ (congrArg h.toFun (Pointed.smash.mk_point_left i)).trans h.map_point,
      fun x ↦ (congrArg h.toFun (Pointed.smash.mk_point_right x)).trans h.map_point⟩
  left_inv _ := ext fun _ _ ↦ Pointed.smash.lift_mk ..
  right_inv _ := Pointed.smash.hom_ext fun _ _ ↦ Pointed.smash.lift_mk ..

/-- Definitional characterization of
`PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.equivSmashHom` via
`Pointed.smash.lift`. -/
theorem equivSmashHom_def (X I Y : Pointed.{u}) (F : SmashBipointedMap X I Y) :
    equivSmashHom X I Y F =
      Pointed.smash.lift (fun x i ↦ F (x, i)) F.map_point_left F.map_point_right := by
  rw [equivSmashHom]
  rfl

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.equivSmashHom X I Y F` on
`Pointed.smash.mk x i` yields $F(x, i)$. -/
@[simp, grind =]
theorem equivSmashHom_apply_mk (X I Y : Pointed.{u}) (F : SmashBipointedMap X I Y)
    (x : X) (i : I) :
    (equivSmashHom X I Y F).toFun (Pointed.smash.mk x i) = F (x, i) :=
  Pointed.smash.lift_mk ..

/-- Evaluating `(PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.equivSmashHom X I Y).symm
h` at $(x, i) \in X \times I$ applies `h` to `Pointed.smash.mk x i`. -/
@[simp, grind =]
theorem equivSmashHom_symm_apply (X I Y : Pointed.{u}) (h : Pointed.smash X I ⟶ Y)
    (x : X) (i : I) :
    (equivSmashHom X I Y).symm h (x, i) = h.toFun (Pointed.smash.mk x i) := by
  rw [equivSmashHom]
  rfl

end SmashBipointedMap

end SmashBipointedMap

/-! ### 4. Three-variable natural loop-suspension currying and monoidal coherence -/

section LoopSuspensionCurrying

universe u u₁ u₂ v v₁ v₂ w w₁ w₂

namespace PointedMap

/-- Canonical uncurrying--currying bijection
$\Theta_{X, I, Y} : \mathrm{Hom}_*(X, \Omega_I Y) \simeq \mathrm{Hom}_{\wedge}(X \times I, Y)$
across independent universe levels `u`, `v`, and `w`, sending $f$ to $(x, i) \mapsto f(x)(i)$. -/
def loopSuspensionAdjunctionEquiv (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w}) :
    PointedMap X (loopSpace I Y) ≃ SmashBipointedMap X I Y where
  toFun f := SmashBipointedMap.mk (fun p ↦ f p.1 p.2)
    ⟨fun i ↦ by
        have hpt : f X.point = const I Y := f.map_point
        exact congrArg (fun γ : PointedMap I Y ↦ γ i) hpt,
      fun x ↦ (f x).map_point⟩
  invFun F := mk (fun x ↦ mk (fun i ↦ F (x, i)) (F.map_point_right x))
    (ext fun i ↦ F.map_point_left i)
  left_inv _ := ext fun _ ↦ ext fun _ ↦ rfl
  right_inv _ := SmashBipointedMap.ext fun _ _ ↦ rfl

/-- Definitional characterization of the underlying map of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv X I Y f`. -/
theorem loopSuspensionAdjunctionEquiv_def (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w})
    (f : PointedMap X (loopSpace I Y)) :
    ⇑(loopSuspensionAdjunctionEquiv X I Y f) = fun p ↦ f p.1 p.2 := by
  rw [loopSuspensionAdjunctionEquiv]
  rfl

/-- Evaluating
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv X I Y f` at
$(x, t) \in X \times I$ yields $f(x)(t)$. -/
@[simp, grind =]
theorem loopSuspensionAdjunctionEquiv_apply (X : Pointed.{u}) (I : Pointed.{v}) (Y : Pointed.{w})
    (f : PointedMap X (loopSpace I Y)) (x : X) (t : I) :
    loopSuspensionAdjunctionEquiv X I Y f (x, t) = f x t := by
  rw [loopSuspensionAdjunctionEquiv_def]

/-- Evaluating
`(PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv X I Y).symm F` at
$x \in X$ and $t \in I$ yields $F(x, t)$. -/
@[simp, grind =]
theorem loopSuspensionAdjunctionEquiv_symm_apply (X : Pointed.{u}) (I : Pointed.{v})
    (Y : Pointed.{w}) (F : SmashBipointedMap X I Y) (x : X) (t : I) :
    (loopSuspensionAdjunctionEquiv X I Y).symm F x t = F (x, t) := by
  rw [loopSuspensionAdjunctionEquiv]
  rfl

/-- Naturality of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv` in the source
pointed set $X$ across independent universe levels. -/
theorem loopSuspensionAdjunctionEquiv_naturality_left
    {X₁ : Pointed.{u₁}} {X₂ : Pointed.{u₂}} (I : Pointed.{v}) (Y : Pointed.{w})
    (h : PointedMap X₁ X₂) (f : PointedMap X₂ (loopSpace I Y)) (x : X₁) (t : I) :
    loopSuspensionAdjunctionEquiv X₁ I Y (comp f h) (x, t) =
      loopSuspensionAdjunctionEquiv X₂ I Y f (h x, t) := by
  simp [loopSuspensionAdjunctionEquiv_apply, comp_apply]

/-- Naturality of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv` in the indexing
pointed set $I$ across independent universe levels. -/
theorem loopSuspensionAdjunctionEquiv_naturality_mid
    (X : Pointed.{u}) {I₁ : Pointed.{v₁}} {I₂ : Pointed.{v₂}} (Y : Pointed.{w})
    (k : PointedMap I₁ I₂) (f : PointedMap X (loopSpace I₂ Y)) (x : X) (t : I₁) :
    loopSuspensionAdjunctionEquiv X I₁ Y (comp (loopMapLeft k Y) f) (x, t) =
      loopSuspensionAdjunctionEquiv X I₂ Y f (x, k t) := by
  simp [loopSuspensionAdjunctionEquiv_apply, comp_apply, loopMapLeft_apply]

/-- Naturality of
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv` in the target
pointed set $Y$ across independent universe levels. -/
theorem loopSuspensionAdjunctionEquiv_naturality_right
    (X : Pointed.{u}) (I : Pointed.{v}) {Y₁ : Pointed.{w₁}} {Y₂ : Pointed.{w₂}}
    (g : PointedMap Y₁ Y₂) (f : PointedMap X (loopSpace I Y₁)) (x : X) (t : I) :
    loopSuspensionAdjunctionEquiv X I Y₂ (comp (pointedLoopMapRight I g) f) (x, t) =
      g (loopSuspensionAdjunctionEquiv X I Y₁ f (x, t)) := by
  simp [loopSuspensionAdjunctionEquiv_apply, comp_apply, pointedLoopMapRight_apply]

/-- Single-universe coherence bridge relating
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv X I Y` to
`TauCeti`'s closed monoidal currying `Pointed.tensorHomEquiv I X Y` via
`PaperLib.AlgebraicTopology.LoopSpace.SmashBipointedMap.equivSmashHom`,
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.equivHom`,
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpaceIsoIhom`, and smash braiding
`β_ I X`. -/
theorem loopSuspensionAdjunctionEquiv_eq_tensorHomEquiv (X I Y : Pointed.{u})
    (f : PointedMap X (loopSpace I Y)) :
    (β_ I X).hom ≫
        SmashBipointedMap.equivSmashHom X I Y (loopSuspensionAdjunctionEquiv X I Y f) =
      (Pointed.tensorHomEquiv I X Y).symm (equivHom X (loopSpace I Y) f ≫
        (loopSpaceIsoIhom I Y).hom) := by
  ext i x
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.braiding_hom_mk,
    SmashBipointedMap.equivSmashHom_apply_mk, loopSuspensionAdjunctionEquiv_apply,
    Pointed.tensorHomEquiv_symm_apply_mk, Pointed.Hom.comp_toFun', Function.comp_apply,
    equivHom_apply, loopSpaceIsoIhom_hom_apply_apply]

/-- Converse single-universe coherence bridge expressing `Pointed.tensorHomEquiv I X Y` on any
morphism $h : I \otimes X \to_* Y$ via
`(PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSuspensionAdjunctionEquiv X I Y).symm` and
smash braiding `β_ X I`. -/
theorem tensorHomEquiv_eq_loopSuspensionAdjunctionEquiv (X I Y : Pointed.{u}) (h : I ⊗ X ⟶ Y) :
    Pointed.tensorHomEquiv I X Y h =
      equivHom X (loopSpace I Y)
        ((loopSuspensionAdjunctionEquiv X I Y).symm
          ((SmashBipointedMap.equivSmashHom X I Y).symm ((β_ X I).hom ≫ h))) ≫
        (loopSpaceIsoIhom I Y).hom := by
  apply Pointed.Hom.ext
  funext x
  apply Pointed.Hom.ext
  funext i
  rw [Pointed.tensorHomEquiv_apply_apply_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    equivHom_apply, loopSpaceIsoIhom_hom_apply_apply, loopSuspensionAdjunctionEquiv_symm_apply,
    SmashBipointedMap.equivSmashHom_symm_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.braiding_hom_mk]

end PointedMap

end LoopSuspensionCurrying

/-! ### 5. Comparison and separation with topological loop-homotopy sets -/

section HomotopyComparison

universe u v w

namespace PointedMap

/-- Forgetful embedding of a continuous based map $u : W \to_* \Omega X$ into the
$W$-indexed pointed mapping space
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace (Pointed.of w₀) (Pointed.of (Path.refl
x₀))`. -/
def basedMapToLoopSpace {W : Type u} {X : Type v} [TopologicalSpace W] [TopologicalSpace X]
    {w₀ : W} {x₀ : X} (u : TauCeti.BasedMap W (Path x₀ x₀) w₀ (Path.refl x₀)) :
    loopSpace (Pointed.of w₀) (Pointed.of (Path.refl x₀)) :=
  mk u.1 u.2

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.basedMapToLoopSpace u` at
$w \in W$ yields `u.1 w`. -/
@[simp, grind =]
theorem basedMapToLoopSpace_apply {W : Type u} {X : Type v}
    [TopologicalSpace W] [TopologicalSpace X] {w₀ : W} {x₀ : X}
    (u : TauCeti.BasedMap W (Path x₀ x₀) w₀ (Path.refl x₀)) (w : W) :
    basedMapToLoopSpace u w = u.1 w := by
  rw [basedMapToLoopSpace]
  rfl

/-- Forgetful pointed map `PaperLib.AlgebraicTopology.LoopSpace.PointedMap (Pointed.of (Path.refl
x₀)) (Pointed.of (Path.refl y₀))` induced by a continuous based map $f : C(X, Y)$
(`hf : f x₀ = y₀`) via `f.loopMap hf`. -/
def continuousLoopToPointedMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedMap (Pointed.of (Path.refl x₀)) (Pointed.of (Path.refl y₀)) :=
  mk (f.loopMap hf) (f.loopMap_refl hf)

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.continuousLoopToPointedMap f hf` at
a loop $\gamma$ yields `f.loopMap hf γ`. -/
@[simp, grind =]
theorem continuousLoopToPointedMap_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Path x₀ x₀) :
    continuousLoopToPointedMap f hf γ = f.loopMap hf γ := by
  rw [continuousLoopToPointedMap]
  rfl

/-- On continuous based maps into topological loop spaces, `TauCeti.BasedMap.map` along
`f.loopMap hf` commutes with forgetting continuity to
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight`. -/
theorem basedMapToLoopSpace_map_loopMap {W : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {w₀ : W} {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (u : TauCeti.BasedMap W (Path x₀ x₀) w₀ (Path.refl x₀)) :
    basedMapToLoopSpace (TauCeti.BasedMap.map (f.loopMap hf) (f.loopMap_refl hf) u) =
      pointedLoopMapRight (Pointed.of w₀) (continuousLoopToPointedMap f hf)
        (basedMapToLoopSpace u) :=
  PointedMap.ext fun w ↦ TauCeti.BasedMap.map_apply (f.loopMap hf) (f.loopMap_refl hf) u w

/-- Lifts `TauCeti.PointedHomotopySet.loopMapRight f hf` to a
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap` between the pointed homotopy sets `[W, Ω X]_*`
and `[W, Ω Y]_*` pointed at `const`. -/
noncomputable def homotopySetLoopMapRight {W : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (w₀ : W) {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedMap
      (Pointed.of (TauCeti.PointedHomotopySet.const W w₀ (Path x₀ x₀) (Path.refl x₀)))
      (Pointed.of (TauCeti.PointedHomotopySet.const W w₀ (Path y₀ y₀) (Path.refl y₀))) :=
  mk (TauCeti.PointedHomotopySet.loopMapRight f hf)
    (TauCeti.PointedHomotopySet.loopMapRight_one f hf)

/-- Evaluating `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.homotopySetLoopMapRight w₀ f hf`
at $c \in [W, \Omega X]_*$ yields `TauCeti.PointedHomotopySet.loopMapRight f hf c`. -/
@[simp, grind =]
theorem homotopySetLoopMapRight_apply {W : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (w₀ : W) {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : TauCeti.PointedHomotopySet W w₀ (Path x₀ x₀) (Path.refl x₀)) :
    homotopySetLoopMapRight w₀ f hf c = TauCeti.PointedHomotopySet.loopMapRight f hf c := by
  rw [homotopySetLoopMapRight]
  rfl

/-- On any representative `u : TauCeti.BasedMap W (Path x₀ x₀) w₀ (Path.refl x₀)`,
`TauCeti.PointedHomotopySet.loopMapRight f hf` descends from the postcomposition whose
underlying pointed-set map is
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight`. -/
theorem homotopySetLoopMapRight_mk {W : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (w₀ : W) {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (u : TauCeti.BasedMap W (Path x₀ x₀) w₀ (Path.refl x₀)) :
    homotopySetLoopMapRight w₀ f hf (TauCeti.PointedHomotopySet.mk u) =
        TauCeti.PointedHomotopySet.mk
          (TauCeti.BasedMap.map (f.loopMap hf) (f.loopMap_refl hf) u) ∧
      basedMapToLoopSpace (TauCeti.BasedMap.map (f.loopMap hf) (f.loopMap_refl hf) u) =
        pointedLoopMapRight (Pointed.of w₀) (continuousLoopToPointedMap f hf)
          (basedMapToLoopSpace u) :=
  ⟨TauCeti.PointedHomotopySet.loopMapRight_mk f hf u,
    basedMapToLoopSpace_map_loopMap f hf u⟩

/-- Separation witness (set-theoretic side): for `(Bool, false)` lifted to universes `u` and `v`,
the indexed pointed-set loop space `PaperLib.AlgebraicTopology.LoopSpace.PointedMap.loopSpace` is
nontrivial. -/
theorem bool_loopSpace_nontrivial :
    Nontrivial (loopSpace (Pointed.of (ULift.up false : ULift.{u} Bool))
      (Pointed.of (ULift.up false : ULift.{v} Bool))) := by
  refine ⟨⟨const _ _, mk (fun b ↦ ULift.up b.down) rfl, fun h ↦ ?_⟩⟩
  have htrue := congrArg (fun γ : loopSpace (Pointed.of (ULift.up false : ULift.{u} Bool))
      (Pointed.of (ULift.up false : ULift.{v} Bool)) ↦ (γ (ULift.up true)).down) h
  exact Bool.false_ne_true htrue

/-- Separation witness (topological side): for `(Bool, false)` with the discrete topology, every
continuous loop `Path (false : Bool) false` is constant, so the pointed homotopy set
`TauCeti.PointedHomotopySet W w₀ (Path (false : Bool) false) (Path.refl false)` is
subsingleton. Together with
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.bool_loopSpace_nontrivial`, this shows that
`PaperLib.AlgebraicTopology.LoopSpace.PointedMap.pointedLoopMapRight` and
`TauCeti.PointedHomotopySet.loopMapRight` are genuinely distinct constructions. -/
theorem bool_homotopySet_loop_subsingleton {W : Type u} [TopologicalSpace W] {w₀ : W}
    (α β : TauCeti.PointedHomotopySet W w₀ (Path (false : Bool) false) (Path.refl false)) :
    α = β := by
  have hpath : ∀ γ : Path (false : Bool) false, γ = Path.refl false := by
    intro γ
    ext t
    have hclopen : IsClopen {s : unitInterval | γ s = false} :=
      (isClopen_discrete ({false} : Set Bool)).preimage γ.continuous
    have hne : ({s : unitInterval | γ s = false} : Set unitInterval).Nonempty := ⟨0, γ.source⟩
    have huniv : {s : unitInterval | γ s = false} = Set.univ := hclopen.eq_univ hne
    have ht : t ∈ {s : unitInterval | γ s = false} := huniv.symm ▸ Set.mem_univ t
    exact ht
  induction α with | hmk u =>
  induction β with | hmk v =>
  congr 1
  apply Subtype.ext
  exact ContinuousMap.ext fun w ↦ (hpath (u.1 w)).trans (hpath (v.1 w)).symm

end PointedMap

end HomotopyComparison

end PaperLib.AlgebraicTopology.LoopSpace
