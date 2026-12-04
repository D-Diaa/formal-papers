/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Functor.DiagramCopower
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Upper-Set Step Diagrams over Preorders and Left-Adjoint Step-Diagram Functors

This module constructs upper-set poset step diagrams $r \odot A : P \to \mathbf{Set}$ and
topological poset step diagrams $r \odot_{\mathrm{top}} A : P \to \mathbf{Top}$ over a preordered
set $(P, \le)$, establishes the canonical natural isomorphism between $r \odot A$ and the free
copower diagram `CategoryTheory.diagramCopower` over the thin category $P$, proves fiber
equivalences, isomorphisms, and nontriviality for $r \le t$ and emptiness for $r \not\le t$, proves
that the step-diagram functors $r \odot (-)$ and $r \odot_{\mathrm{top}} (-)$ are left adjoint to
evaluation at $r \in P$ in both $\mathbf{Set}$ and `TopCat`, and instantiates both constructions on
$(\mathbb{N}, \le)$ with fiber the Euclidean real line $\mathbb{R}$. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Functor.posetStepDiagram`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramIncl`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramObjEquivOfLe`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramMap`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramFunctor`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction`: poset step diagrams
  $r \odot A$ in $\mathbf{Set}$, canonical inclusions, fiber equivalences, functoriality, and
  universal hom-equivalence.
- `PaperLib.CategoryTheory.Functor.instTopologicalSpacePLiftProp`,
  `PaperLib.CategoryTheory.Functor.instDiscreteTopologyPLiftProp`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagram`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramIncl`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramObjIsoOfLe`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramMap`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramFunctor`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction`: topological poset step diagrams
  $r \odot_{\mathrm{top}} A$ in `TopCat`, discrete witness topology, fiber isomorphisms, and
  universal hom-equivalence.
- `PaperLib.CategoryTheory.Functor.natRealShiftSetDiagram`,
  `PaperLib.CategoryTheory.Functor.natRealShiftTopDiagram`: shift diagrams over $(\mathbb{N}, \le)$
  with fiber $\mathbb{R}$.

## Main results

- `PaperLib.CategoryTheory.Functor.posetStepDiagramIsoDiagramCopower`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramFunctorIsoDiagramCopowerFunctor`: canonical
  natural isomorphisms identifying $r \odot A$ and $r \odot (-)$ with
  `CategoryTheory.diagramCopower` and `CategoryTheory.diagramCopowerFunctor`.
- `PaperLib.CategoryTheory.Functor.nontrivial_posetStepDiagram_obj_of_le`,
  `PaperLib.CategoryTheory.Functor.isEmpty_posetStepDiagram_obj_of_not_le`,
  `PaperLib.CategoryTheory.Functor.instIsLeftAdjointPosetStepDiagramFunctor`: fiber nontriviality,
  emptiness off the upper set, and the left adjunction $r \odot (-) \dashv \mathrm{ev}_r$ in
  $\mathbf{Set}$.
- `PaperLib.CategoryTheory.Functor.nontrivial_topPosetStepDiagram_obj_of_le`,
  `PaperLib.CategoryTheory.Functor.isEmpty_topPosetStepDiagram_obj_of_not_le`,
  `PaperLib.CategoryTheory.Functor.instIsLeftAdjointTopPosetStepDiagramFunctor`: topological fiber
  nontriviality, emptiness off the upper set, and the left adjunction
  $r \odot_{\mathrm{top}} (-) \dashv \mathrm{ev}_r$ in `TopCat`.
- `PaperLib.CategoryTheory.Functor.isEmpty_posetStepDiagram_nat_real_zero`,
  `PaperLib.CategoryTheory.Functor.isEmpty_topPosetStepDiagram_nat_real_zero`,
  `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv_symm_nat_real_ne`,
  `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv_symm_nat_real_ne`,
  `PaperLib.CategoryTheory.Functor.exists_nontrivial_topPosetStepDiagram_sep`,
  `PaperLib.CategoryTheory.Functor.exists_nontrivial_topPosetStepDiagram_isEmpty`: concrete
  instantiations and point-separation theorems over $(\mathbb{N}, \le)$ with non-discrete fiber
  $\mathbb{R}$.

## References

* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York, Ch. IV & Ch. X, ISBN 978-0-387-98403-2,
  doi:10.1007/978-1-4757-4721-8, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 3--4 & Ch. 6,
  ISBN 048680903X.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics 50, Cambridge University Press, Ch. 3, ISBN 0-521-44178-1.

## Tags

category theory, preorder, step diagram, copower, adjunction, topological space
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory.Functor

/- Explicit universes `v` and `u` are required because `PLift` lifts `r ≤ t` to match the fiber
universe `v` of `A` and `TopCat`, while `CategoryTheory.diagramCopower` over a thin category `P` in
universe `u` lives in the morphism universe `u` of `P`. -/
universe v u

section SetPosetStepDiagram

variable {P : Type*} [Preorder P]

/-- Let $(P, \le)$ be a preorder, $r \in P$, and $A$ be a type. The poset step diagram
$r \odot A : P \to \mathbf{Set}$ sends each $t \in P$ to $I_{r \le t} \times A$, with transition
maps given by transitivity of $\le$ in the first factor and the identity on $A$ in the second. -/
@[expose, simps]
def posetStepDiagram (r : P) (A : Type v) : P ⥤ Type v where
  obj t := PLift (r ≤ t) × A
  map u := TypeCat.ofHom (fun p ↦ (⟨le_trans p.1.down (leOfHom u)⟩, p.2))

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.posetStepDiagram`. -/
theorem posetStepDiagram_def (r : P) (A : Type v) :
    posetStepDiagram r A =
      { obj := fun t ↦ PLift (r ≤ t) × A
        map := fun u ↦ TypeCat.ofHom (fun p ↦ (⟨le_trans p.1.down (leOfHom u)⟩, p.2)) } :=
  rfl

/-- Canonical inclusion $A \to (r \odot A)(t)$ sending $a \in A$ to $(*, a)$ when $r \le t$. -/
@[expose]
def posetStepDiagramIncl (r : P) (A : Type v) {t : P} (h : r ≤ t) (a : A) :
    (posetStepDiagram r A).obj t :=
  (⟨h⟩, a)

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.posetStepDiagramIncl`. -/
theorem posetStepDiagramIncl_def (r : P) (A : Type v) {t : P} (h : r ≤ t) :
    posetStepDiagramIncl r A h = fun a ↦ (⟨h⟩, a) :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.Functor.posetStepDiagramIncl` at $a \in A$ yields the pair
$(\langle h \rangle, a)$. -/
@[simp, grind =]
theorem posetStepDiagramIncl_apply (r : P) (A : Type v) {t : P} (h : r ≤ t) (a : A) :
    posetStepDiagramIncl r A h a = (⟨h⟩, a) :=
  rfl

/-- When $r \le t$, the fiber $(r \odot A)(t)$ is canonically equivalent to $A$ via second
projection. -/
@[expose, simps]
def posetStepDiagramObjEquivOfLe (r : P) (A : Type v) {t : P} (h : r ≤ t) :
    (posetStepDiagram r A).obj t ≃ A where
  toFun p := p.2
  invFun a := (⟨h⟩, a)
  left_inv p := by rcases p with ⟨⟨_⟩, _⟩; rfl
  right_inv _ := rfl

/-- Explicit forward-map formula for
`PaperLib.CategoryTheory.Functor.posetStepDiagramObjEquivOfLe`. -/
theorem posetStepDiagramObjEquivOfLe_def (r : P) (A : Type v) {t : P} (h : r ≤ t)
    (p : (posetStepDiagram r A).obj t) :
    posetStepDiagramObjEquivOfLe r A h p = p.2 :=
  rfl

/-- When $r \le t$ and $A$ is nontrivial, the step fiber $(r \odot A)(t)$ is nontrivial. -/
theorem nontrivial_posetStepDiagram_obj_of_le (r : P) (A : Type v) [Nontrivial A] {t : P}
    (h : r ≤ t) : Nontrivial ((posetStepDiagram r A).obj t) :=
  (posetStepDiagramObjEquivOfLe r A h).nontrivial

/-- When $r \not\le t$, the step fiber $(r \odot A)(t)$ is empty. -/
theorem isEmpty_posetStepDiagram_obj_of_not_le (r : P) (A : Type v) {t : P} (h : ¬ r ≤ t) :
    IsEmpty ((posetStepDiagram r A).obj t) :=
  ⟨fun p ↦ h p.1.down⟩

/-- Induced natural transformation $r \odot f : r \odot A \longrightarrow r \odot B$ acting on the
second factor by $f : A \to B$. -/
@[expose, simps]
def posetStepDiagramMap (r : P) {A B : Type v} (f : A → B) :
    posetStepDiagram r A ⟶ posetStepDiagram r B where
  app _ := TypeCat.ofHom (fun p ↦ (p.1, f p.2))

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.posetStepDiagramMap`. -/
theorem posetStepDiagramMap_def (r : P) {A B : Type v} (f : A → B) :
    posetStepDiagramMap r f = { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (p.1, f p.2)) } :=
  rfl

/-- `PaperLib.CategoryTheory.Functor.posetStepDiagramMap` preserves identity maps. -/
@[simp, grind =]
theorem posetStepDiagramMap_id (r : P) (A : Type v) :
    posetStepDiagramMap r (@id A) = 𝟙 (posetStepDiagram r A) := by
  ext; rfl

/-- `PaperLib.CategoryTheory.Functor.posetStepDiagramMap` preserves composite maps. -/
@[simp, grind =]
theorem posetStepDiagramMap_comp (r : P) {A B E : Type v} (f : A → B) (g : B → E) :
    posetStepDiagramMap r (g ∘ f) = posetStepDiagramMap r f ≫ posetStepDiagramMap r g := by
  ext; rfl

/-- Poset step diagram functor $r \odot (-) : \mathbf{Set} \to (P \Rightarrow \mathbf{Set})$. -/
@[expose, simps]
def posetStepDiagramFunctor (r : P) : Type v ⥤ (P ⥤ Type v) where
  obj A := posetStepDiagram r A
  map f := posetStepDiagramMap r f

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.posetStepDiagramFunctor`. -/
theorem posetStepDiagramFunctor_def (r : P) :
    posetStepDiagramFunctor.{v} r =
      { obj := fun A ↦ posetStepDiagram r A
        map := fun f ↦ posetStepDiagramMap r f } :=
  rfl

/-- Natural transformations $r \odot A \longrightarrow X$ correspond bijectively to maps
$A \to X(r)$ via evaluation along the reflexivity inclusion at $r$. -/
@[expose]
def posetStepDiagramHomEquiv (r : P) (A : Type v) (X : P ⥤ Type v) :
    (posetStepDiagram r A ⟶ X) ≃ (A → X.obj r) where
  toFun α a := α.app r (posetStepDiagramIncl r A le_rfl a)
  invFun g :=
    { app := fun _ ↦ TypeCat.ofHom (fun p ↦ X.map (homOfLE p.1.down) (g p.2))
      naturality := fun _ _ u ↦ by
        ext ⟨⟨h⟩, _⟩
        dsimp [posetStepDiagram]
        have hu : homOfLE (le_trans h (leOfHom u)) = homOfLE h ≫ u := rfl
        rw [hu, X.map_comp]
        rfl }
  left_inv α := by
    ext _ ⟨⟨h⟩, a⟩
    exact (ConcreteCategory.congr_hom (α.naturality (homOfLE h))
      (posetStepDiagramIncl r A le_rfl a)).symm
  right_inv g := by
    funext a
    exact ConcreteCategory.congr_hom (X.map_id r) (g a)

/-- Explicit forward-map formula for
`PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv`. -/
theorem posetStepDiagramHomEquiv_def (r : P) (A : Type v) (X : P ⥤ Type v)
    (α : posetStepDiagram r A ⟶ X) :
    posetStepDiagramHomEquiv r A X α = fun a ↦ α.app r (posetStepDiagramIncl r A le_rfl a) :=
  rfl

/-- Applying `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` to
$\alpha : r \odot A \longrightarrow X$ and $a \in A$ evaluates $\alpha_r$ at the reflexivity
inclusion of $a$. -/
@[simp, grind =]
theorem posetStepDiagramHomEquiv_apply (r : P) (A : Type v) (X : P ⥤ Type v)
    (α : posetStepDiagram r A ⟶ X) (a : A) :
    posetStepDiagramHomEquiv r A X α a = α.app r (posetStepDiagramIncl r A le_rfl a) :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` on the identity natural
transformation of $r \odot A$ yields the reflexivity inclusion at $r$. -/
@[simp, grind =]
theorem posetStepDiagramHomEquiv_id (r : P) (A : Type v) :
    posetStepDiagramHomEquiv r A (posetStepDiagram r A) (𝟙 (posetStepDiagram r A)) =
      posetStepDiagramIncl r A le_rfl :=
  rfl

/-- At any $t \in P$ and $p \in (r \odot A)(t)$, the inverse of
`PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` evaluates to
$X(r \le t)(g(p_2))$. -/
@[simp, grind =]
theorem posetStepDiagramHomEquiv_symm_apply_app (r : P) (A : Type v) (X : P ⥤ Type v)
    (g : A → X.obj r) (t : P) (p : (posetStepDiagram r A).obj t) :
    ((posetStepDiagramHomEquiv r A X).symm g).app t p = X.map (homOfLE p.1.down) (g p.2) :=
  rfl

/-- On a canonical inclusion `PaperLib.CategoryTheory.Functor.posetStepDiagramIncl`, the inverse of
`PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` evaluates to $X(h)(g(a))$. -/
@[grind =]
theorem posetStepDiagramHomEquiv_symm_apply_app_incl (r : P) (A : Type v) (X : P ⥤ Type v)
    (g : A → X.obj r) {t : P} (h : r ≤ t) (a : A) :
    ((posetStepDiagramHomEquiv r A X).symm g).app t (posetStepDiagramIncl r A h a) =
      X.map (homOfLE h) (g a) :=
  rfl

/-- Contravariant naturality of `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` in the
fiber set $A$. -/
@[grind =]
theorem posetStepDiagramHomEquiv_comp_left (r : P) {A' A : Type v} (f : A' → A) (X : P ⥤ Type v)
    (α : posetStepDiagram r A ⟶ X) :
    posetStepDiagramHomEquiv r A' X (posetStepDiagramMap r f ≫ α) =
      posetStepDiagramHomEquiv r A X α ∘ f :=
  rfl

/-- Covariant naturality of `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` in the
target diagram $X$. -/
@[grind =]
theorem posetStepDiagramHomEquiv_comp_right (r : P) (A : Type v) {X Y : P ⥤ Type v}
    (α : posetStepDiagram r A ⟶ X) (β : X ⟶ Y) :
    posetStepDiagramHomEquiv r A Y (α ≫ β) = β.app r ∘ posetStepDiagramHomEquiv r A X α :=
  rfl

/-- Naturality of the inverse of `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` in the
fiber set $A$. -/
@[grind =]
theorem posetStepDiagramHomEquiv_symm_comp_left (r : P) {A' A : Type v} (f : A' → A)
    (X : P ⥤ Type v) (g : A → X.obj r) :
    (posetStepDiagramHomEquiv r A' X).symm (g ∘ f) =
      posetStepDiagramMap r f ≫ (posetStepDiagramHomEquiv r A X).symm g := by
  ext _ ⟨_, _⟩; rfl

/-- Naturality of the inverse of `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv` in the
target diagram $X$. -/
@[grind =]
theorem posetStepDiagramHomEquiv_symm_comp_right (r : P) (A : Type v) {X Y : P ⥤ Type v}
    (g : A → X.obj r) (β : X ⟶ Y) :
    (posetStepDiagramHomEquiv r A Y).symm (β.app r ∘ g) =
      (posetStepDiagramHomEquiv r A X).symm g ≫ β := by
  ext _ ⟨⟨h⟩, a⟩
  dsimp [posetStepDiagramHomEquiv]
  exact (ConcreteCategory.congr_hom (β.naturality (homOfLE h)) (g a)).symm

/-- The poset step diagram functor $r \odot (-)$ is left adjoint to evaluation at $r$ on
$P \Rightarrow \mathbf{Set}$. -/
@[expose]
def posetStepDiagramAdjunction (r : P) :
    posetStepDiagramFunctor r ⊣ (evaluation P (Type v)).obj r :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦ (posetStepDiagramHomEquiv r A X).trans TypeCat.homEquiv.symm
      homEquiv_naturality_left_symm := fun f g ↦
        posetStepDiagramHomEquiv_symm_comp_left r f _ g
      homEquiv_naturality_right := fun α β ↦
        congrArg TypeCat.ofHom (posetStepDiagramHomEquiv_comp_right r _ α β) }

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction`. -/
theorem posetStepDiagramAdjunction_def (r : P) :
    posetStepDiagramAdjunction.{v} r =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun A X ↦ (posetStepDiagramHomEquiv r A X).trans TypeCat.homEquiv.symm
          homEquiv_naturality_left_symm := fun f g ↦
            posetStepDiagramHomEquiv_symm_comp_left r f _ g
          homEquiv_naturality_right := fun α β ↦
            congrArg TypeCat.ofHom (posetStepDiagramHomEquiv_comp_right r _ α β) } :=
  rfl

/-- The poset step diagram functor `PaperLib.CategoryTheory.Functor.posetStepDiagramFunctor` is a
left adjoint functor. -/
instance instIsLeftAdjointPosetStepDiagramFunctor (r : P) :
    (posetStepDiagramFunctor.{v} r).IsLeftAdjoint :=
  (posetStepDiagramAdjunction r).isLeftAdjoint

/-- The unit component at $A$ of `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` is
the reflexivity inclusion at $r$. -/
@[simp, grind =]
theorem posetStepDiagramAdjunction_unit_app (r : P) (A : Type v) :
    (posetStepDiagramAdjunction r).unit.app A =
      TypeCat.ofHom (posetStepDiagramIncl r A le_rfl) :=
  rfl

/-- Applying the unit of `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` at $A$ to
$a \in A$ yields the reflexivity inclusion at $r$. -/
@[grind =]
theorem posetStepDiagramAdjunction_unit_app_apply (r : P) (A : Type v) (a : A) :
    (posetStepDiagramAdjunction r).unit.app A a = posetStepDiagramIncl r A le_rfl a :=
  rfl

/-- The counit of `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` at $X$ acts at
$t \in P$ by sending $(p_1, p_2)$ to $X(r \le t)(p_2)$. -/
@[simp, grind =]
theorem posetStepDiagramAdjunction_counit_app_app (r : P) (X : P ⥤ Type v) (t : P) :
    ((posetStepDiagramAdjunction r).counit.app X).app t =
      TypeCat.ofHom (fun p ↦ X.map (homOfLE p.1.down) p.2) :=
  rfl

/-- Applying the counit of `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` at $X$ and
$t$ to a canonical inclusion evaluates the transition map $X(h)$ at $x \in X(r)$. -/
@[grind =]
theorem posetStepDiagramAdjunction_counit_app_app_incl (r : P) (X : P ⥤ Type v) {t : P}
    (h : r ≤ t) (x : X.obj r) :
    ((posetStepDiagramAdjunction r).counit.app X).app t
      (posetStepDiagramIncl r (X.obj r) h x) = X.map (homOfLE h) x :=
  rfl

/-- The forward hom-equivalence of `PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction`
agrees with `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv`. -/
@[simp, grind =]
theorem posetStepDiagramAdjunction_homEquiv (r : P) (A : Type v) (X : P ⥤ Type v)
    (α : (posetStepDiagramFunctor r).obj A ⟶ X) :
    dsimp% (posetStepDiagramAdjunction r).homEquiv A X α =
      TypeCat.ofHom (posetStepDiagramHomEquiv r A X α) :=
  rfl

/-- Applying the forward hom-equivalence of
`PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` to $\alpha$ and $a \in A$ agrees
with `PaperLib.CategoryTheory.Functor.posetStepDiagramHomEquiv`. -/
@[grind =]
theorem posetStepDiagramAdjunction_homEquiv_apply (r : P) (A : Type v) (X : P ⥤ Type v)
    (α : (posetStepDiagramFunctor r).obj A ⟶ X) (a : A) :
    (posetStepDiagramAdjunction r).homEquiv A X α a = posetStepDiagramHomEquiv r A X α a :=
  rfl

/-- The $t$-component of the inverse hom-equivalence of
`PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` sends $p$ to
$X(r \le t)(g(p_2))$. -/
@[simp, grind =]
theorem posetStepDiagramAdjunction_homEquiv_symm_app (r : P) (A : Type v) (X : P ⥤ Type v)
    (g : A ⟶ X.obj r) (t : P) :
    (dsimp% (((posetStepDiagramAdjunction r).homEquiv A X).symm g).app t) =
      TypeCat.ofHom (fun p ↦ X.map (homOfLE p.1.down) (g p.2)) :=
  rfl

/-- Applying the inverse hom-equivalence of
`PaperLib.CategoryTheory.Functor.posetStepDiagramAdjunction` at $g$ and $t$ to a canonical
inclusion yields $X(h)(g(a))$. -/
@[grind =]
theorem posetStepDiagramAdjunction_homEquiv_symm_app_incl (r : P) (A : Type v) (X : P ⥤ Type v)
    (g : A ⟶ ((evaluation P (Type v)).obj r).obj X) {t : P} (h : r ≤ t) (a : A) :
    (((posetStepDiagramAdjunction r).homEquiv A X).symm g).app t (posetStepDiagramIncl r A h a) =
      X.map (homOfLE h) (g a) :=
  rfl

end SetPosetStepDiagram

section CopowerComparison

variable {P : Type u} [Preorder P]

/-- Viewing a preorder $(P, \le)$ in universe $u$ as a thin small category, $r \odot A$ is
canonically naturally isomorphic to `CategoryTheory.diagramCopower` at $r$ and $A$. -/
@[expose]
def posetStepDiagramIsoDiagramCopower (r : P) (A : Type u) :
    posetStepDiagram.{u} r A ≅ diagramCopower r A where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (homOfLE p.1.down, p.2))
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (⟨leOfHom p.1⟩, p.2))
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Explicit forward-morphism formula for
`PaperLib.CategoryTheory.Functor.posetStepDiagramIsoDiagramCopower`. -/
theorem posetStepDiagramIsoDiagramCopower_def (r : P) (A : Type u) :
    (posetStepDiagramIsoDiagramCopower r A).hom =
      { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (homOfLE p.1.down, p.2)) } :=
  rfl

/-- Applying the forward $t$-component of
`PaperLib.CategoryTheory.Functor.posetStepDiagramIsoDiagramCopower` to $p$ yields
`(homOfLE p.1.down, p.2)`. -/
@[simp, grind =]
theorem posetStepDiagramIsoDiagramCopower_hom_app_apply (r : P) (A : Type u) (t : P)
    (p : (posetStepDiagram.{u} r A).obj t) :
    (posetStepDiagramIsoDiagramCopower r A).hom.app t p = (homOfLE p.1.down, p.2) :=
  rfl

/-- Applying the inverse $t$-component of
`PaperLib.CategoryTheory.Functor.posetStepDiagramIsoDiagramCopower` to $p$ yields
`(⟨leOfHom p.1⟩, p.2)`. -/
@[simp, grind =]
theorem posetStepDiagramIsoDiagramCopower_inv_app_apply (r : P) (A : Type u) (t : P)
    (p : (diagramCopower r A).obj t) :
    (posetStepDiagramIsoDiagramCopower r A).inv.app t p = (⟨leOfHom p.1⟩, p.2) :=
  rfl

/-- The forward component of
`PaperLib.CategoryTheory.Functor.posetStepDiagramIsoDiagramCopower` intertwines
`PaperLib.CategoryTheory.Functor.posetStepDiagramIncl` with `CategoryTheory.diagramCopowerIncl`. -/
@[grind =]
theorem posetStepDiagramIsoDiagramCopower_hom_app_incl (r : P) (A : Type u) {t : P} (h : r ≤ t)
    (a : A) :
    (posetStepDiagramIsoDiagramCopower r A).hom.app t (posetStepDiagramIncl r A h a) =
      diagramCopowerIncl r A (homOfLE h) a :=
  (posetStepDiagramIsoDiagramCopower_hom_app_apply r A t _).trans
    (diagramCopowerIncl_apply r A (homOfLE h) a).symm

/-- The inverse component of
`PaperLib.CategoryTheory.Functor.posetStepDiagramIsoDiagramCopower` intertwines
`CategoryTheory.diagramCopowerIncl` with `PaperLib.CategoryTheory.Functor.posetStepDiagramIncl`. -/
@[grind =]
theorem posetStepDiagramIsoDiagramCopower_inv_app_incl (r : P) (A : Type u) {t : P} (v : r ⟶ t)
    (a : A) :
    (posetStepDiagramIsoDiagramCopower r A).inv.app t (diagramCopowerIncl r A v a) =
      posetStepDiagramIncl r A (leOfHom v) a :=
  (posetStepDiagramIsoDiagramCopower_inv_app_apply r A t _).trans
    (posetStepDiagramIncl_apply r A (leOfHom v) a).symm

/-- Over a preordered set $(P, \le)$ viewed as a thin small category,
`PaperLib.CategoryTheory.Functor.posetStepDiagramFunctor` at $r \in P$ is canonically naturally
isomorphic to `CategoryTheory.diagramCopowerFunctor` at $r$. -/
@[expose]
def posetStepDiagramFunctorIsoDiagramCopowerFunctor (r : P) :
    posetStepDiagramFunctor.{u} r ≅ diagramCopowerFunctor r :=
  NatIso.ofComponents (fun A ↦ posetStepDiagramIsoDiagramCopower r A) (fun _ ↦ rfl)

/-- Explicit definition of
`PaperLib.CategoryTheory.Functor.posetStepDiagramFunctorIsoDiagramCopowerFunctor`. -/
theorem posetStepDiagramFunctorIsoDiagramCopowerFunctor_def (r : P) :
    posetStepDiagramFunctorIsoDiagramCopowerFunctor r =
      NatIso.ofComponents (fun A ↦ posetStepDiagramIsoDiagramCopower r A) (fun _ ↦ rfl) :=
  rfl

/-- At each type $A$, the forward component of
`PaperLib.CategoryTheory.Functor.posetStepDiagramFunctorIsoDiagramCopowerFunctor` is
`(posetStepDiagramIsoDiagramCopower r A).hom`. -/
@[simp, grind =]
theorem posetStepDiagramFunctorIsoDiagramCopowerFunctor_hom_app (r : P) (A : Type u) :
    (posetStepDiagramFunctorIsoDiagramCopowerFunctor r).hom.app A =
      (posetStepDiagramIsoDiagramCopower r A).hom :=
  rfl

/-- At each type $A$, the inverse component of
`PaperLib.CategoryTheory.Functor.posetStepDiagramFunctorIsoDiagramCopowerFunctor` is
`(posetStepDiagramIsoDiagramCopower r A).inv`. -/
@[simp, grind =]
theorem posetStepDiagramFunctorIsoDiagramCopowerFunctor_inv_app (r : P) (A : Type u) :
    (posetStepDiagramFunctorIsoDiagramCopowerFunctor r).inv.app A =
      (posetStepDiagramIsoDiagramCopower r A).inv :=
  rfl

end CopowerComparison

section TopPosetStepDiagram

/-- Scoped discrete topology $\bot$ on `PLift Q` for any proposition $Q$. -/
scoped instance instTopologicalSpacePLiftProp {Q : Prop} : TopologicalSpace (PLift Q) := ⊥

/-- Scoped `DiscreteTopology` instance on `PLift Q` for any proposition $Q$. -/
scoped instance instDiscreteTopologyPLiftProp {Q : Prop} : DiscreteTopology (PLift Q) := ⟨rfl⟩

variable {P : Type*} [Preorder P]

/-- Topological poset step diagram $r \odot_{\mathrm{top}} A : P \to \mathbf{Top}$ sending $t \in P$
to $I_{r \le t} \times A$ with discrete witness factor $I_{r \le t}$. -/
@[expose, simps]
def topPosetStepDiagram (r : P) (A : TopCat.{v}) : P ⥤ TopCat.{v} where
  obj t := TopCat.of (PLift (r ≤ t) × A)
  map u := TopCat.ofHom
    { toFun := fun p : PLift (r ≤ _) × A ↦ (⟨le_trans p.1.down (leOfHom u)⟩, p.2)
      continuous_toFun :=
        Continuous.prodMk (continuous_of_const (fun _ _ ↦ Subsingleton.elim _ _)) continuous_snd }

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.topPosetStepDiagram`. -/
theorem topPosetStepDiagram_def (r : P) (A : TopCat.{v}) :
    topPosetStepDiagram r A =
      { obj := fun t ↦ TopCat.of (PLift (r ≤ t) × A)
        map := fun u ↦ TopCat.ofHom
          { toFun := fun p : PLift (r ≤ _) × A ↦ (⟨le_trans p.1.down (leOfHom u)⟩, p.2)
            continuous_toFun := Continuous.prodMk
              (continuous_of_const (fun _ _ ↦ Subsingleton.elim _ _)) continuous_snd } } :=
  rfl

/-- Canonical continuous inclusion $A \longrightarrow (r \odot_{\mathrm{top}} A)(t)$ sending
$a \mapsto (*, a)$ when $r \le t$. -/
@[expose]
def topPosetStepDiagramIncl (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t) :
    A ⟶ (topPosetStepDiagram r A).obj t :=
  TopCat.ofHom ⟨fun a : A ↦ (⟨h⟩, a), continuous_const.prodMk continuous_id⟩

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramIncl`. -/
theorem topPosetStepDiagramIncl_def (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t) :
    topPosetStepDiagramIncl r A h =
      TopCat.ofHom ⟨fun a : A ↦ (⟨h⟩, a), continuous_const.prodMk continuous_id⟩ :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.Functor.topPosetStepDiagramIncl` at $a \in A$ yields
$(\langle h \rangle, a)$. -/
@[simp, grind =]
theorem topPosetStepDiagramIncl_apply (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t) (a : A) :
    topPosetStepDiagramIncl r A h a = (⟨h⟩, a) :=
  rfl

/-- Second-coordinate projection defines an isomorphism $(r \odot_{\mathrm{top}} A)(t) \cong A$ in
`TopCat` with inverse `PaperLib.CategoryTheory.Functor.topPosetStepDiagramIncl` whenever
$r \le t$. -/
@[expose]
def topPosetStepDiagramObjIsoOfLe (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t) :
    (topPosetStepDiagram r A).obj t ≅ A where
  hom := TopCat.ofHom ⟨fun p : PLift (r ≤ t) × A ↦ p.2, continuous_snd⟩
  inv := topPosetStepDiagramIncl r A h
  hom_inv_id := TopCat.ext fun ⟨⟨_⟩, _⟩ ↦ rfl
  inv_hom_id := TopCat.ext fun _ ↦ rfl

/-- The inverse morphism of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramObjIsoOfLe` is
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramIncl`. -/
theorem topPosetStepDiagramObjIsoOfLe_def (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t) :
    (topPosetStepDiagramObjIsoOfLe r A h).inv = topPosetStepDiagramIncl r A h :=
  rfl

/-- Applying the forward morphism of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramObjIsoOfLe` projects to the second coordinate
$p_2$. -/
@[simp, grind =]
theorem topPosetStepDiagramObjIsoOfLe_hom_apply (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t)
    (p : (topPosetStepDiagram r A).obj t) :
    (topPosetStepDiagramObjIsoOfLe r A h).hom p = p.2 :=
  rfl

/-- Applying the inverse morphism of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramObjIsoOfLe` to $a \in A$ yields
$(\langle h \rangle, a)$. -/
@[simp, grind =]
theorem topPosetStepDiagramObjIsoOfLe_inv_apply (r : P) (A : TopCat.{v}) {t : P} (h : r ≤ t)
    (a : A) :
    (topPosetStepDiagramObjIsoOfLe r A h).inv a = (⟨h⟩, a) :=
  rfl

/-- When $r \le t$ and $A \in \mathbf{Top}$ is nontrivial, $(r \odot_{\mathrm{top}} A)(t)$ is
nontrivial. -/
theorem nontrivial_topPosetStepDiagram_obj_of_le (r : P) (A : TopCat.{v}) [Nontrivial A] {t : P}
    (h : r ≤ t) : Nontrivial ((topPosetStepDiagram r A).obj t) :=
  (posetStepDiagramObjEquivOfLe r A h).nontrivial

/-- When $r \not\le t$, the topological step fiber $(r \odot_{\mathrm{top}} A)(t)$ is empty. -/
theorem isEmpty_topPosetStepDiagram_obj_of_not_le (r : P) (A : TopCat.{v}) {t : P} (h : ¬ r ≤ t) :
    IsEmpty ((topPosetStepDiagram r A).obj t) :=
  ⟨fun p ↦ h p.1.down⟩

/-- Induced natural transformation $r \odot_{\mathrm{top}} f : r \odot_{\mathrm{top}} A
\longrightarrow r \odot_{\mathrm{top}} B$ for a morphism $f : A \longrightarrow B$ in
$\mathbf{Top}$. -/
@[expose, simps]
def topPosetStepDiagramMap (r : P) {A B : TopCat.{v}} (f : A ⟶ B) :
    topPosetStepDiagram r A ⟶ topPosetStepDiagram r B where
  app t := TopCat.ofHom
    { toFun := fun p : PLift (r ≤ t) × A ↦ (p.1, f p.2)
      continuous_toFun := Continuous.prodMk continuous_fst (f.hom.continuous.comp continuous_snd) }

/-- Explicit pointwise formula for `PaperLib.CategoryTheory.Functor.topPosetStepDiagramMap`. -/
theorem topPosetStepDiagramMap_def (r : P) {A B : TopCat.{v}} (f : A ⟶ B) (t : P)
    (p : (topPosetStepDiagram r A).obj t) :
    (topPosetStepDiagramMap r f).app t p = (p.1, f p.2) :=
  rfl

/-- `PaperLib.CategoryTheory.Functor.topPosetStepDiagramMap` preserves identity morphisms. -/
@[simp, grind =]
theorem topPosetStepDiagramMap_id (r : P) (A : TopCat.{v}) :
    topPosetStepDiagramMap r (𝟙 A) = 𝟙 (topPosetStepDiagram r A) :=
  NatTrans.ext (funext fun _ ↦ TopCat.ext fun _ ↦ rfl)

/-- `PaperLib.CategoryTheory.Functor.topPosetStepDiagramMap` preserves composite morphisms. -/
@[simp, grind =]
theorem topPosetStepDiagramMap_comp (r : P) {A B E : TopCat.{v}} (f : A ⟶ B) (g : B ⟶ E) :
    topPosetStepDiagramMap r (f ≫ g) = topPosetStepDiagramMap r f ≫ topPosetStepDiagramMap r g :=
  NatTrans.ext (funext fun _ ↦ TopCat.ext fun _ ↦ rfl)

/-- Topological poset step diagram functor
$r \odot_{\mathrm{top}} (-) : \mathbf{Top} \to (P \Rightarrow \mathbf{Top})$. -/
@[expose, simps]
def topPosetStepDiagramFunctor (r : P) : TopCat.{v} ⥤ (P ⥤ TopCat.{v}) where
  obj A := topPosetStepDiagram r A
  map f := topPosetStepDiagramMap r f

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramFunctor`. -/
theorem topPosetStepDiagramFunctor_def (r : P) :
    topPosetStepDiagramFunctor.{v} r =
      { obj := fun A ↦ topPosetStepDiagram r A
        map := fun f ↦ topPosetStepDiagramMap r f } :=
  rfl

/-- Natural transformations $r \odot_{\mathrm{top}} A \longrightarrow X$ correspond bijectively to
morphisms $A \longrightarrow X(r)$ in $\mathbf{Top}$ via precomposition with the continuous
reflexivity inclusion at $r$. -/
@[expose]
def topPosetStepDiagramHomEquiv (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v}) :
    (topPosetStepDiagram r A ⟶ X) ≃ (A ⟶ X.obj r) where
  toFun α := topPosetStepDiagramIncl r A le_rfl ≫ α.app r
  invFun g :=
    { app := fun t ↦ TopCat.ofHom
        { toFun := fun p : PLift (r ≤ t) × A ↦ X.map (homOfLE p.1.down) (g p.2)
          continuous_toFun := by
            rw [continuous_prod_of_discrete_left]
            intro h
            exact (X.map (homOfLE h.down)).hom.continuous.comp g.hom.continuous }
      naturality := fun _ _ u ↦ TopCat.ext fun ⟨⟨h⟩, a⟩ ↦ by
        have hu : homOfLE (le_trans h (leOfHom u)) = homOfLE h ≫ u := rfl
        exact ConcreteCategory.congr_hom (hu ▸ X.map_comp (homOfLE h) u) (g a) }
  left_inv α := by
    ext _ ⟨⟨h⟩, a⟩
    exact (ConcreteCategory.congr_hom (α.naturality (homOfLE h))
      ((⟨le_rfl⟩, a) : PLift (r ≤ r) × A)).symm
  right_inv g := TopCat.ext fun a ↦ ConcreteCategory.congr_hom (X.map_id r) (g a)

/-- Explicit forward-map formula for
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv`. -/
theorem topPosetStepDiagramHomEquiv_def (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v})
    (α : topPosetStepDiagram r A ⟶ X) :
    topPosetStepDiagramHomEquiv r A X α = topPosetStepDiagramIncl r A le_rfl ≫ α.app r :=
  rfl

/-- Applying `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` to $\alpha$ and
$a \in A$ evaluates $\alpha_r$ at the reflexivity inclusion of $a$. -/
@[simp, grind =]
theorem topPosetStepDiagramHomEquiv_apply (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v})
    (α : topPosetStepDiagram r A ⟶ X) (a : A) :
    topPosetStepDiagramHomEquiv r A X α a = α.app r (⟨le_rfl⟩, a) :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` on the identity
natural transformation of $r \odot_{\mathrm{top}} A$ yields the continuous reflexivity inclusion at
$r$. -/
@[simp, grind =]
theorem topPosetStepDiagramHomEquiv_id (r : P) (A : TopCat.{v}) :
    topPosetStepDiagramHomEquiv r A (topPosetStepDiagram r A) (𝟙 (topPosetStepDiagram r A)) =
      topPosetStepDiagramIncl r A le_rfl :=
  TopCat.ext fun _ ↦ rfl

/-- At any $t \in P$ and $p \in (r \odot_{\mathrm{top}} A)(t)$, the inverse of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` evaluates to
$X(r \le t)(g(p_2))$. -/
@[simp, grind =]
theorem topPosetStepDiagramHomEquiv_symm_apply_app (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v})
    (g : A ⟶ X.obj r) (t : P) (p : (topPosetStepDiagram r A).obj t) :
    ((topPosetStepDiagramHomEquiv r A X).symm g).app t p = X.map (homOfLE p.1.down) (g p.2) :=
  rfl

/-- Contravariant naturality of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` in
the fiber space $A$. -/
@[grind =]
theorem topPosetStepDiagramHomEquiv_comp_left (r : P) {A' A : TopCat.{v}} (f : A' ⟶ A)
    (X : P ⥤ TopCat.{v}) (α : topPosetStepDiagram r A ⟶ X) :
    topPosetStepDiagramHomEquiv r A' X (topPosetStepDiagramMap r f ≫ α) =
      f ≫ topPosetStepDiagramHomEquiv r A X α :=
  TopCat.ext fun _ ↦ rfl

/-- Covariant naturality of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` in the
target diagram $X$. -/
@[grind =]
theorem topPosetStepDiagramHomEquiv_comp_right (r : P) (A : TopCat.{v}) {X Y : P ⥤ TopCat.{v}}
    (α : topPosetStepDiagram r A ⟶ X) (β : X ⟶ Y) :
    topPosetStepDiagramHomEquiv r A Y (α ≫ β) =
      topPosetStepDiagramHomEquiv r A X α ≫ β.app r :=
  TopCat.ext fun _ ↦ rfl

/-- Naturality of the inverse of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` in
the fiber space $A$. -/
@[grind =]
theorem topPosetStepDiagramHomEquiv_symm_comp_left (r : P) {A' A : TopCat.{v}} (f : A' ⟶ A)
    (X : P ⥤ TopCat.{v}) (g : A ⟶ X.obj r) :
    (topPosetStepDiagramHomEquiv r A' X).symm (f ≫ g) =
      topPosetStepDiagramMap r f ≫ (topPosetStepDiagramHomEquiv r A X).symm g :=
  NatTrans.ext (funext fun _ ↦ TopCat.ext fun ⟨_, _⟩ ↦ rfl)

/-- Naturality of the inverse of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` in
the target diagram $X$. -/
@[grind =]
theorem topPosetStepDiagramHomEquiv_symm_comp_right (r : P) (A : TopCat.{v}) {X Y : P ⥤ TopCat.{v}}
    (g : A ⟶ X.obj r) (β : X ⟶ Y) :
    (topPosetStepDiagramHomEquiv r A Y).symm (g ≫ β.app r) =
      (topPosetStepDiagramHomEquiv r A X).symm g ≫ β :=
  NatTrans.ext (funext fun _ ↦ TopCat.ext fun ⟨⟨h⟩, a⟩ ↦
    (ConcreteCategory.congr_hom (β.naturality (homOfLE h)) (g a)).symm)

/-- The topological poset step diagram functor $r \odot_{\mathrm{top}} (-)$ is left adjoint to
evaluation at $r$ on $P \Rightarrow \mathbf{Top}$. -/
@[expose]
def topPosetStepDiagramAdjunction (r : P) :
    topPosetStepDiagramFunctor.{v} r ⊣ (evaluation P TopCat.{v}).obj r :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦ topPosetStepDiagramHomEquiv r A X
      homEquiv_naturality_left_symm := fun f g ↦
        topPosetStepDiagramHomEquiv_symm_comp_left r f _ g
      homEquiv_naturality_right := fun α β ↦
        topPosetStepDiagramHomEquiv_comp_right r _ α β }

/-- Explicit definition of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction`. -/
theorem topPosetStepDiagramAdjunction_def (r : P) :
    topPosetStepDiagramAdjunction.{v} r =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun A X ↦ topPosetStepDiagramHomEquiv r A X
          homEquiv_naturality_left_symm := fun f g ↦
            topPosetStepDiagramHomEquiv_symm_comp_left r f _ g
          homEquiv_naturality_right := fun α β ↦
            topPosetStepDiagramHomEquiv_comp_right r _ α β } :=
  rfl

/-- `PaperLib.CategoryTheory.Functor.topPosetStepDiagramFunctor` is a left adjoint functor. -/
instance instIsLeftAdjointTopPosetStepDiagramFunctor (r : P) :
    (topPosetStepDiagramFunctor.{v} r).IsLeftAdjoint :=
  (topPosetStepDiagramAdjunction r).isLeftAdjoint

/-- The unit component at $A$ of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction`
is the continuous reflexivity inclusion at $r$. -/
@[simp, grind =]
theorem topPosetStepDiagramAdjunction_unit_app (r : P) (A : TopCat.{v}) :
    (topPosetStepDiagramAdjunction r).unit.app A = topPosetStepDiagramIncl r A le_rfl :=
  TopCat.ext fun _ ↦ rfl

/-- Applying the unit of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction` at $A$
to $a \in A$ yields $(\langle \mathrm{le\_rfl} \rangle, a)$. -/
@[grind =]
theorem topPosetStepDiagramAdjunction_unit_app_apply (r : P) (A : TopCat.{v}) (a : A) :
    (topPosetStepDiagramAdjunction r).unit.app A a = (⟨le_rfl⟩, a) :=
  rfl

/-- The counit component at $X$ of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction`
is the inverse of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv` applied to
$\mathrm{id}_{X(r)}$. -/
@[simp, grind =]
theorem topPosetStepDiagramAdjunction_counit_app (r : P) (X : P ⥤ TopCat.{v}) :
    dsimp% (topPosetStepDiagramAdjunction r).counit.app X =
      (topPosetStepDiagramHomEquiv r (X.obj r) X).symm (𝟙 (X.obj r)) :=
  rfl

/-- Applying the counit of `PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction` at
$X$ and $t$ to $p$ evaluates $X(r \le t)(p_2)$. -/
@[grind =]
theorem topPosetStepDiagramAdjunction_counit_app_app_apply (r : P) (X : P ⥤ TopCat.{v}) (t : P)
    (p : (topPosetStepDiagram r (X.obj r)).obj t) :
    ((topPosetStepDiagramAdjunction r).counit.app X).app t p =
      X.map (homOfLE p.1.down) p.2 :=
  rfl

/-- The forward hom-equivalence of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction` agrees with
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv`. -/
@[simp, grind =]
theorem topPosetStepDiagramAdjunction_homEquiv (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v})
    (α : (topPosetStepDiagramFunctor r).obj A ⟶ X) :
    dsimp% (topPosetStepDiagramAdjunction r).homEquiv A X α =
      topPosetStepDiagramHomEquiv r A X α :=
  rfl

/-- Applying the forward hom-equivalence of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction` to $\alpha$ and $a \in A$
evaluates $\alpha_r$ at the reflexivity inclusion of $a$. -/
@[grind =]
theorem topPosetStepDiagramAdjunction_homEquiv_apply (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v})
    (α : (topPosetStepDiagramFunctor r).obj A ⟶ X) (a : A) :
    (topPosetStepDiagramAdjunction r).homEquiv A X α a = α.app r (⟨le_rfl⟩, a) :=
  rfl

/-- The inverse hom-equivalence of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction` agrees with the inverse of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv`. -/
@[simp, grind =]
theorem topPosetStepDiagramAdjunction_homEquiv_symm (r : P) (A : TopCat.{v}) (X : P ⥤ TopCat.{v})
    (g : A ⟶ X.obj r) :
    dsimp% ((topPosetStepDiagramAdjunction r).homEquiv A X).symm g =
      (topPosetStepDiagramHomEquiv r A X).symm g :=
  rfl

/-- Applying the inverse hom-equivalence of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramAdjunction` at $g$ and $t$ to $p$ evaluates
$X(r \le t)(g(p_2))$. -/
@[grind =]
theorem topPosetStepDiagramAdjunction_homEquiv_symm_app_apply (r : P) (A : TopCat.{v})
    (X : P ⥤ TopCat.{v}) (g : A ⟶ ((evaluation P TopCat.{v}).obj r).obj X) (t : P)
    (p : (topPosetStepDiagram r A).obj t) :
    (((topPosetStepDiagramAdjunction r).homEquiv A X).symm g).app t p =
      X.map (homOfLE p.1.down) (g p.2) :=
  rfl

end TopPosetStepDiagram

section NatRealWitnesses

/-- Over $(\mathbb{N}, \le)$ at threshold $r = 1$, the set-valued step fiber
$(1 \odot \mathbb{R})(0)$ at $0 < 1$ is empty. -/
theorem isEmpty_posetStepDiagram_nat_real_zero :
    IsEmpty ((posetStepDiagram (1 : ℕ) ℝ).obj 0) :=
  isEmpty_posetStepDiagram_obj_of_not_le 1 ℝ (by decide : ¬ (1 : ℕ) ≤ 0)

/-- Over $(\mathbb{N}, \le)$ at threshold $r = 1$, the topological step fiber
$(1 \odot_{\mathrm{top}} \mathbb{R})(0)$ at $0 < 1$ is empty. -/
theorem isEmpty_topPosetStepDiagram_nat_real_zero :
    IsEmpty ((topPosetStepDiagram (1 : ℕ) (TopCat.of ℝ)).obj 0) :=
  isEmpty_topPosetStepDiagram_obj_of_not_le 1 (TopCat.of ℝ) (by decide : ¬ (1 : ℕ) ≤ 0)

/-- Concrete diagram $\mathbb{N} \to \mathbf{Set}$ assigning $\mathbb{R}$ to every $k \in
\mathbb{N}$ and sending each inequality $j \le k$ to the translation $x \mapsto x + (k - j)$. -/
@[expose, simps]
def natRealShiftSetDiagram : ℕ ⥤ Type 0 where
  obj _ := ℝ
  map {j k} _ := TypeCat.ofHom (fun x : ℝ ↦ x + ((k : ℝ) - (j : ℝ)))
  map_id _ := by ext _; simp
  map_comp _ _ := by ext _; dsimp; ring

/-- Explicit morphism-action formula for `PaperLib.CategoryTheory.Functor.natRealShiftSetDiagram`.
-/
theorem natRealShiftSetDiagram_def {j k : ℕ} (u : j ⟶ k) (x : ℝ) :
    natRealShiftSetDiagram.map u x = x + ((k : ℝ) - (j : ℝ)) :=
  rfl

/-- Concrete topological diagram $\mathbb{N} \to \mathbf{Top}$ assigning the Euclidean real line
$\mathbb{R}$ to every $k \in \mathbb{N}$ and sending each inequality $j \le k$ to the continuous
translation $x \mapsto x + (k - j)$. -/
@[expose, simps]
def natRealShiftTopDiagram : ℕ ⥤ TopCat.{0} where
  obj _ := TopCat.of ℝ
  map {j k} _ := TopCat.ofHom ⟨fun x : ℝ ↦ x + ((k : ℝ) - (j : ℝ)), by fun_prop⟩
  map_id _ := TopCat.ext fun _ ↦ by simp
  map_comp _ _ := TopCat.ext fun _ ↦ by dsimp; ring

/-- Explicit morphism-action formula for `PaperLib.CategoryTheory.Functor.natRealShiftTopDiagram`.
-/
theorem natRealShiftTopDiagram_def {j k : ℕ} (u : j ⟶ k) (x : ℝ) :
    natRealShiftTopDiagram.map u x = x + ((k : ℝ) - (j : ℝ)) :=
  rfl

/-- Over $(\mathbb{N}, \le)$ at threshold $r = 1$, the universal natural transformation into
`PaperLib.CategoryTheory.Functor.natRealShiftSetDiagram` induced by $x \mapsto 2x$ evaluates at
$t = 2$ on the canonical inclusion of $a \in \mathbb{R}$ to $2a + 1$. -/
theorem posetStepDiagramHomEquiv_symm_nat_real_eval (a : ℝ) :
    (((posetStepDiagramHomEquiv (1 : ℕ) ℝ natRealShiftSetDiagram).symm (fun x : ℝ ↦ 2 * x)).app 2
      (posetStepDiagramIncl (1 : ℕ) ℝ (by decide : (1 : ℕ) ≤ 2) a) : ℝ) = 2 * a + 1 := by
  have h : (((posetStepDiagramHomEquiv (1 : ℕ) ℝ natRealShiftSetDiagram).symm
      (fun x : ℝ ↦ 2 * x)).app 2
      (posetStepDiagramIncl (1 : ℕ) ℝ (by decide : (1 : ℕ) ≤ 2) a) : ℝ) =
      2 * a + (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) := rfl
  have h21 : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by norm_num
  exact h.trans (congrArg (2 * a + ·) h21)

/-- Over $(\mathbb{N}, \le)$ at threshold $r = 1$, the universal natural transformation into
`PaperLib.CategoryTheory.Functor.natRealShiftSetDiagram` induced by $x \mapsto 2x$ separates the
canonical inclusions of $3$ and $0$ at $t = 2$. -/
theorem posetStepDiagramHomEquiv_symm_nat_real_ne :
    ((posetStepDiagramHomEquiv (1 : ℕ) ℝ natRealShiftSetDiagram).symm (fun x : ℝ ↦ 2 * x)).app 2
        (posetStepDiagramIncl (1 : ℕ) ℝ (by decide : (1 : ℕ) ≤ 2) 3) ≠
      ((posetStepDiagramHomEquiv (1 : ℕ) ℝ natRealShiftSetDiagram).symm (fun x : ℝ ↦ 2 * x)).app 2
        (posetStepDiagramIncl (1 : ℕ) ℝ (by decide : (1 : ℕ) ≤ 2) 0) := by
  intro heq
  have hreal : (2 * (3 : ℝ) + 1 : ℝ) = 2 * (0 : ℝ) + 1 :=
    (posetStepDiagramHomEquiv_symm_nat_real_eval 3).symm.trans
      (Eq.trans heq (posetStepDiagramHomEquiv_symm_nat_real_eval 0))
  norm_num at hreal

/-- Over $(\mathbb{N}, \le)$ at threshold $r = 1$, the universal natural transformation into
`PaperLib.CategoryTheory.Functor.natRealShiftTopDiagram` induced by $x \mapsto 2x$ evaluates at
$t = 2$ on the canonical continuous inclusion of $a \in \mathbb{R}$ to $2a + 1$. -/
theorem topPosetStepDiagramHomEquiv_symm_nat_real_eval (a : ℝ) :
    (((topPosetStepDiagramHomEquiv (1 : ℕ) (TopCat.of ℝ) natRealShiftTopDiagram).symm
      (TopCat.ofHom ⟨fun x : ℝ ↦ 2 * x, by fun_prop⟩)).app 2
      (topPosetStepDiagramIncl (1 : ℕ) (TopCat.of ℝ) (by decide : (1 : ℕ) ≤ 2) a) : ℝ) =
      2 * a + 1 := by
  have h : (((topPosetStepDiagramHomEquiv (1 : ℕ) (TopCat.of ℝ) natRealShiftTopDiagram).symm
      (TopCat.ofHom ⟨fun x : ℝ ↦ 2 * x, by fun_prop⟩)).app 2
      (topPosetStepDiagramIncl (1 : ℕ) (TopCat.of ℝ) (by decide : (1 : ℕ) ≤ 2) a) : ℝ) =
      2 * a + (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) := rfl
  have h21 : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by norm_num
  exact h.trans (congrArg (2 * a + ·) h21)

/-- Over $(\mathbb{N}, \le)$ at threshold $r = 1$, the universal natural transformation into
`PaperLib.CategoryTheory.Functor.natRealShiftTopDiagram` induced by $x \mapsto 2x$ separates the
canonical continuous inclusions of $3$ and $0$ at $t = 2$. -/
theorem topPosetStepDiagramHomEquiv_symm_nat_real_ne :
    ((topPosetStepDiagramHomEquiv (1 : ℕ) (TopCat.of ℝ) natRealShiftTopDiagram).symm
        (TopCat.ofHom ⟨fun x : ℝ ↦ 2 * x, by fun_prop⟩)).app 2
        (topPosetStepDiagramIncl (1 : ℕ) (TopCat.of ℝ) (by decide : (1 : ℕ) ≤ 2) 3) ≠
      ((topPosetStepDiagramHomEquiv (1 : ℕ) (TopCat.of ℝ) natRealShiftTopDiagram).symm
        (TopCat.ofHom ⟨fun x : ℝ ↦ 2 * x, by fun_prop⟩)).app 2
        (topPosetStepDiagramIncl (1 : ℕ) (TopCat.of ℝ) (by decide : (1 : ℕ) ≤ 2) 0) := by
  intro heq
  have hreal : (2 * (3 : ℝ) + 1 : ℝ) = 2 * (0 : ℝ) + 1 :=
    (topPosetStepDiagramHomEquiv_symm_nat_real_eval 3).symm.trans
      (Eq.trans heq (topPosetStepDiagramHomEquiv_symm_nat_real_eval 0))
  norm_num at hreal

private theorem not_discreteTopology_real : ¬ DiscreteTopology ℝ :=
  fun hdisc ↦ not_isOpen_singleton (0 : ℝ) (@isOpen_discrete ℝ _ hdisc _)

/-- Over the nontrivial preorder $(\mathbb{N}, \le)$, there exist $r \le t$ in $\mathbb{N}$, a
nontrivial non-discrete topological space $A \in \mathbf{Top}$ with nontrivial step fiber at $t$, a
diagram $X : \mathbb{N} \to \mathbf{Top}$, a morphism $g : A \longrightarrow X(r)$, and distinct
points $a_1 \neq a_2$ in $A$ separated at $t$ by the inverse of
`PaperLib.CategoryTheory.Functor.topPosetStepDiagramHomEquiv`. -/
theorem exists_nontrivial_topPosetStepDiagram_sep :
    ∃ (r t : ℕ) (h : r ≤ t) (A : TopCat.{0}) (X : ℕ ⥤ TopCat.{0}) (g : A ⟶ X.obj r) (a₁ a₂ : A),
      Nontrivial ℕ ∧ Nontrivial A ∧ ¬ DiscreteTopology A ∧
      Nontrivial ((topPosetStepDiagram r A).obj t) ∧ a₁ ≠ a₂ ∧
      ((topPosetStepDiagramHomEquiv r A X).symm g).app t
          ((topPosetStepDiagramObjIsoOfLe r A h).inv a₁) ≠
        ((topPosetStepDiagramHomEquiv r A X).symm g).app t
          ((topPosetStepDiagramObjIsoOfLe r A h).inv a₂) :=
  ⟨1, 2, by decide, TopCat.of ℝ, natRealShiftTopDiagram,
    TopCat.ofHom ⟨fun x : ℝ ↦ 2 * x, by fun_prop⟩, (3 : ℝ), (0 : ℝ), inferInstance,
    ⟨(0 : ℝ), (1 : ℝ), zero_ne_one⟩, not_discreteTopology_real,
    @nontrivial_topPosetStepDiagram_obj_of_le ℕ _ 1 (TopCat.of ℝ)
      ⟨(0 : ℝ), (1 : ℝ), zero_ne_one⟩ 2 (by decide),
    by norm_num, topPosetStepDiagramHomEquiv_symm_nat_real_ne⟩

/-- Over the nontrivial preorder $(\mathbb{N}, \le)$, there exist elements $r, s \in \mathbb{N}$
with $r \not\le s$ and a nontrivial non-discrete topological space $A \in \mathbf{Top}$ whose
topological step fiber $(r \odot_{\mathrm{top}} A)(s)$ is empty while
$(r \odot_{\mathrm{top}} A)(r)$ is nontrivial. -/
theorem exists_nontrivial_topPosetStepDiagram_isEmpty :
    ∃ (r s : ℕ) (A : TopCat.{0}),
      Nontrivial ℕ ∧ ¬ r ≤ s ∧ Nontrivial A ∧ ¬ DiscreteTopology A ∧
      Nontrivial ((topPosetStepDiagram r A).obj r) ∧
      IsEmpty ((topPosetStepDiagram r A).obj s) :=
  ⟨1, 0, TopCat.of ℝ, inferInstance, by decide, ⟨(0 : ℝ), (1 : ℝ), zero_ne_one⟩,
    not_discreteTopology_real,
    @nontrivial_topPosetStepDiagram_obj_of_le ℕ _ 1 (TopCat.of ℝ)
      ⟨(0 : ℝ), (1 : ℝ), zero_ne_one⟩ 1 le_rfl,
    isEmpty_topPosetStepDiagram_nat_real_zero⟩

end NatRealWitnesses

end PaperLib.CategoryTheory.Functor

end
