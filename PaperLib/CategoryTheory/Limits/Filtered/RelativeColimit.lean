/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Limits.Filtered.WellCofiltered

import Mathlib.CategoryTheory.Limits.Types.Colimits
import TauCeti.CategoryTheory.Filtered.Comparison

/-!
# Filtering Inductive Limits and Relative Colimit Functors

Given a category `C` and a contravariant functor `F : Cᵒᵖ ⥤ E`, forming colimits of `F` over the
slice categories `Over X` (`C / X`) converts contravariant pullback along `F` into a covariant
relative colimit functor `PaperLib.CategoryTheory.Limits.relColimitFunctor F : C ⥤ E`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Limits.AdmitsFilteringInductiveLimits`: predicate asserting that a
  category `E` admits colimits of all contravariant diagrams indexed by small, thin, cofiltered
  categories at universe level `w`.
* `PaperLib.CategoryTheory.Limits.overDiagram`, `PaperLib.CategoryTheory.Limits.relColimitObj`,
  `PaperLib.CategoryTheory.Limits.relColimitIota`,
  `PaperLib.CategoryTheory.Limits.relColimitCocone`,
  `PaperLib.CategoryTheory.Limits.relColimitDesc`,
  `PaperLib.CategoryTheory.Limits.relColimitHomEquiv`,
  `PaperLib.CategoryTheory.Limits.relColimitMap`,
  `PaperLib.CategoryTheory.Limits.relColimitFunctor`: slice diagram, objectwise relative colimits,
  universal descent, covariant transition morphisms, and the relative colimit functor.
* `PaperLib.CategoryTheory.Limits.relColimitObjMap`,
  `PaperLib.CategoryTheory.Limits.relColimitObjIso`,
  `PaperLib.CategoryTheory.Limits.relColimitNatTrans`,
  `PaperLib.CategoryTheory.Limits.relColimitWhiskerFunctor`: functoriality with respect to
  natural transformations of presheaves `Cᵒᵖ ⥤ E`.
* `PaperLib.CategoryTheory.Limits.relColimitInvLeg`, `PaperLib.CategoryTheory.Limits.relColimitInv`,
  `PaperLib.CategoryTheory.Limits.relColimitIso`: explicit roof-mediated inverses and
  isomorphisms over well-cofiltered categories.
* `PaperLib.CategoryTheory.Limits.relColimitComparison`: canonical cofiltered comparison
  isomorphisms between relative colimits.

## Main results

* `PaperLib.CategoryTheory.Limits.admitsFilteringInductiveLimits_of_hasColimitsOfSize`,
  `PaperLib.CategoryTheory.Limits.admitsFilteringInductiveLimits_type`,
  `PaperLib.CategoryTheory.Limits.not_admitsFilteringInductiveLimits_nat`,
  `PaperLib.CategoryTheory.Limits.hasColimit_overDiagram`: existence, negative `[Nontrivial]`
  witness on `ℕ`, and existence of slice colimits over small well-cofiltered categories.
* `PaperLib.CategoryTheory.Limits.relColimitIota_naturality`,
  `PaperLib.CategoryTheory.Limits.relColimitIota_desc`,
  `PaperLib.CategoryTheory.Limits.relColimitObj_hom_ext`,
  `PaperLib.CategoryTheory.Limits.relColimitIota_map`,
  `PaperLib.CategoryTheory.Limits.relColimitMap_id`,
  `PaperLib.CategoryTheory.Limits.relColimitMap_comp`: cocone relations, extensionality, and
  functoriality laws for `relColimitFunctor`.
* `PaperLib.CategoryTheory.Limits.relColimitObjMap_relColimitMap`,
  `PaperLib.CategoryTheory.Limits.relColimitNatTrans_id`,
  `PaperLib.CategoryTheory.Limits.relColimitNatTrans_comp`: naturality of induced presheaf
  morphisms and whisker functor laws.
* `PaperLib.CategoryTheory.Limits.relColimitRoofHom_eq`,
  `PaperLib.CategoryTheory.Limits.relColimitInvLeg_eq_of_roof`,
  `PaperLib.CategoryTheory.Limits.relColimitMap_relColimitInv`,
  `PaperLib.CategoryTheory.Limits.relColimitInv_relColimitMap`,
  `PaperLib.CategoryTheory.Limits.isIso_relColimitMap`,
  `PaperLib.CategoryTheory.Limits.instIsIsoRelColimitMap`,
  `PaperLib.CategoryTheory.Limits.instIsIsoRelColimitFunctorMap`,
  `PaperLib.CategoryTheory.Limits.inv_relColimitMap`: invertibility of transition morphisms over
  well-cofiltered categories.
* `PaperLib.CategoryTheory.Limits.relColimitComparison_hom_eq_of_roof`,
  `PaperLib.CategoryTheory.Limits.relColimitComparison_eq_relColimitIso`,
  `PaperLib.CategoryTheory.Limits.relColimitComparison_trans`,
  `PaperLib.CategoryTheory.Limits.relColimitComparison_hom_naturality`: cocycle and naturality
  laws for relative colimit cofiltered comparisons.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics 269, Exposé I,
  §§2–3, doi:10.1007/BFb0081551, Zbl 0234.00007.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer,
  Chapters 3 and 6, doi:10.1007/3-540-27950-4.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics 50, Cambridge University Press, Chapter 2, §2.13.

## Tags

category theory, filtered colimit, cofiltered category, well-cofiltered, relative colimit,
slice category
-/

public section

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits Opposite

namespace PaperLib.CategoryTheory.Limits

section FilteringInductiveLimits

variable {E : Type u₂} [Category.{v₂} E]

variable (E) in
/-- A category $\mathcal{E}$ admits filtering inductive limits at universe level $w$ if for every
small, thin, and cofiltered category $\mathcal{D}$ at level $w$ and every contravariant functor
$F : \mathcal{D}^{\mathrm{op}} \to \mathcal{E}$, the colimit of $F$ exists in $\mathcal{E}$. -/
def AdmitsFilteringInductiveLimits : Prop :=
  ∀ (D : Type w) [SmallCategory D] [Quiver.IsThin D] [IsCofiltered D]
    (F : Dᵒᵖ ⥤ E), HasColimit F

/-- Unfolded characterization of `AdmitsFilteringInductiveLimits`. -/
@[grind =]
lemma admitsFilteringInductiveLimits_iff :
    AdmitsFilteringInductiveLimits.{w} E ↔
      ∀ (D : Type w) [SmallCategory D] [Quiver.IsThin D] [IsCofiltered D]
        (F : Dᵒᵖ ⥤ E), HasColimit F :=
  Iff.rfl

/-- Any category admitting all colimits of size $(w, w)$ admits filtering inductive limits at
level $w$. -/
lemma admitsFilteringInductiveLimits_of_hasColimitsOfSize
    [HasColimitsOfSize.{w, w} E] :
    AdmitsFilteringInductiveLimits.{w} E :=
  fun _ _ _ _ _ ↦ inferInstance

/-- The category of sets `Type u₂` admits filtering inductive limits. -/
theorem admitsFilteringInductiveLimits_type :
    AdmitsFilteringInductiveLimits.{u₂} (Type u₂) :=
  admitsFilteringInductiveLimits_of_hasColimitsOfSize

/-- Non-tautology witness: the nontrivial linear order category $\mathbb{N}$ lacks a top element
and therefore does not admit filtering inductive limits at any universe level $w$. -/
theorem not_admitsFilteringInductiveLimits_nat :
    ¬ AdmitsFilteringInductiveLimits.{w} ℕ := by
  intro h
  have : Nonempty (ULift.{w} (OrderDual ℕ)) := ⟨ULift.up (OrderDual.toDual 0)⟩
  have : IsCofiltered (ULift.{w} (OrderDual ℕ)) :=
    isCofiltered_of_isThin_of_cone_objs fun a b ↦
      ⟨ULift.up (OrderDual.toDual (max (OrderDual.ofDual a.down) (OrderDual.ofDual b.down))),
        ⟨homOfLE (ULift.up_le.mpr (OrderDual.toDual_le_toDual.mpr (le_max_left _ _)))⟩,
        ⟨homOfLE (ULift.up_le.mpr (OrderDual.toDual_le_toDual.mpr (le_max_right _ _)))⟩⟩
  let F : (ULift.{w} (OrderDual ℕ))ᵒᵖ ⥤ ℕ :=
    { obj X := OrderDual.ofDual X.unop.down
      map f := homOfLE (OrderDual.toDual_le_toDual.mp (ULift.up_le.mp (leOfHom f.unop))) }
  have : HasColimit F := h (ULift.{w} (OrderDual ℕ)) F
  let pt : ℕ := colimit F
  have hle : pt + 1 ≤ pt :=
    leOfHom (colimit.ι F (op (ULift.up (OrderDual.toDual (pt + 1)))))
  omega

end FilteringInductiveLimits

section RelativeColimitFunctor

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

/-- Given a contravariant functor $F : \mathcal{C}^{\mathrm{op}} \to \mathcal{E}$ and an object
$X \in \mathrm{Ob}(\mathcal{C})$, `overDiagram F X` is the diagram
$(\mathcal{C}_X)^{\mathrm{op}} \to \mathcal{E}$ sending $(Y \xrightarrow{u} X)$ to $F(Y)$. -/
@[expose]
def overDiagram (F : Cᵒᵖ ⥤ E) (X : C) : (Over X)ᵒᵖ ⥤ E :=
  (Over.forget X).op ⋙ F

/-- Object action of `overDiagram F X`. -/
@[simp, grind =]
lemma overDiagram_obj (F : Cᵒᵖ ⥤ E) (X : C) (Y : (Over X)ᵒᵖ) :
    (overDiagram F X).obj Y = F.obj (op Y.unop.left) :=
  rfl

/-- Morphism action of `overDiagram F X`. -/
@[simp, grind =]
lemma overDiagram_map (F : Cᵒᵖ ⥤ E) (X : C) {Y Z : (Over X)ᵒᵖ} (f : Y ⟶ Z) :
    (overDiagram F X).map f = F.map f.unop.left.op :=
  rfl

/-- If `C` is small and well-cofiltered and `E` admits filtering inductive limits at the universe
level of `C`, then every slice diagram `overDiagram F X` admits a colimit in `E`. -/
theorem hasColimit_overDiagram {C : Type u₁} [SmallCategory C] [IsWellCofiltered C]
    (hE : AdmitsFilteringInductiveLimits.{u₁} E) (F : Cᵒᵖ ⥤ E) (X : C) :
    HasColimit (overDiagram F X) :=
  hE (Over X) (overDiagram F X)

/-- The relative colimit $\tilde{F}_X = \varinjlim_{(Y, u) \in \mathcal{C}_X} F(Y)$ of a
contravariant functor $F : \mathcal{C}^{\mathrm{op}} \to \mathcal{E}$ at an object
$X \in \mathrm{Ob}(\mathcal{C})$. -/
noncomputable def relColimitObj (F : Cᵒᵖ ⥤ E) (X : C)
    [HasColimit (overDiagram F X)] : E :=
  colimit (overDiagram F X)

/-- For a morphism $u : Y \to X$ in $\mathcal{C}$, `relColimitIota F u` is the canonical colimit
cocone morphism $\phi_u : F(Y) \to \tilde{F}_X$ in $\mathcal{E}$. -/
noncomputable def relColimitIota (F : Cᵒᵖ ⥤ E) {Y X : C} (u : Y ⟶ X)
    [HasColimit (overDiagram F X)] : F.obj (op Y) ⟶ relColimitObj F X :=
  colimit.ι (overDiagram F X) (op (Over.mk u))

/-- For morphisms $u : Y \to X$ and $v : Z \to Y$ in $\mathcal{C}$, the colimit cocone morphisms
satisfy $\phi_{u \circ v} \circ F_v = \phi_u$ (in diagram order,
$F(v) \gg \phi_{v \gg u} = \phi_u$). -/
@[reassoc]
theorem relColimitIota_naturality (F : Cᵒᵖ ⥤ E) {Z Y X : C} (u : Y ⟶ X) (v : Z ⟶ Y)
    [HasColimit (overDiagram F X)] :
    F.map v.op ≫ relColimitIota F (v ≫ u) = relColimitIota F u := by
  dsimp only [relColimitIota, relColimitObj]
  simpa [overDiagram_map] using
    (colimit.w (overDiagram F X) (Over.homMk v rfl : Over.mk (v ≫ u) ⟶ Over.mk u).op)

/-- A family of morphisms $\psi_u : F(Y) \to \mathrm{pt}$ indexed by
$(Y, u : Y \to X) \in \mathcal{C}_X$ satisfying $F(v) \gg \psi_{v \gg u} = \psi_u$ assembles into
a cocone on `overDiagram F X`. -/
@[expose]
def relColimitCocone (F : Cᵒᵖ ⥤ E) (X : C) (pt : E)
    (ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt))
    (hψ : ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u) :
    Cocone (overDiagram F X) where
  pt := pt
  ι :=
    { app U := ψ U.unop.hom
      naturality U V f := by
        dsimp only [overDiagram_obj, overDiagram_map, Functor.const_obj_obj]
        rw [Functor.const_obj_map, Category.comp_id, ← hψ U.unop.hom f.unop.left, Over.w f.unop] }

/-- Vertex of `relColimitCocone F X pt ψ hψ`. -/
@[simp, grind =]
lemma relColimitCocone_pt (F : Cᵒᵖ ⥤ E) (X : C) (pt : E)
    (ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt))
    (hψ : ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u) :
    (relColimitCocone F X pt ψ hψ).pt = pt :=
  rfl

/-- Coprojection leg of `relColimitCocone F X pt ψ hψ` at `U : (Over X)ᵒᵖ`. -/
@[simp, grind =]
lemma relColimitCocone_iota_app (F : Cᵒᵖ ⥤ E) (X : C) (pt : E)
    (ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt))
    (hψ : ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u)
    (U : (Over X)ᵒᵖ) :
    (relColimitCocone F X pt ψ hψ).ι.app U = ψ U.unop.hom :=
  rfl

/-- Universal property of $\tilde{F}_X$: any compatible family $\psi_u : F(Y) \to \mathrm{pt}$ over
$(Y, u) \in \mathcal{C}_X$ descends to a canonical morphism $\psi : \tilde{F}_X \to \mathrm{pt}$. -/
noncomputable def relColimitDesc (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)] (pt : E)
    (ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt))
    (hψ : ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u) :
    relColimitObj F X ⟶ pt :=
  colimit.desc (overDiagram F X) (relColimitCocone F X pt ψ hψ)

/-- Precomposing `relColimitDesc F X pt ψ hψ` with the cocone morphism $\phi_u$ recovers
$\psi_u$. -/
@[reassoc (attr := simp)]
lemma relColimitIota_desc (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)] (pt : E)
    (ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt))
    (hψ : ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u)
    {Y : C} (u : Y ⟶ X) :
    relColimitIota F u ≫ relColimitDesc F X pt ψ hψ = ψ u :=
  colimit.ι_desc (relColimitCocone F X pt ψ hψ) (op (Over.mk u))

/-- Two morphisms $f, g : \tilde{F}_X \to \mathrm{pt}$ out of the relative colimit are equal as
soon as their precompositions with $\phi_u : F(Y) \to \tilde{F}_X$ agree for all $u : Y \to X$. -/
theorem relColimitObj_hom_ext (F : Cᵒᵖ ⥤ E) {X : C} [HasColimit (overDiagram F X)] {pt : E}
    {f g : relColimitObj F X ⟶ pt}
    (h : ∀ {Y : C} (u : Y ⟶ X), relColimitIota F u ≫ f = relColimitIota F u ≫ g) :
    f = g := by
  refine colimit.hom_ext (fun U ↦ ?_)
  rcases U with ⟨⟨Y, ⟨⟨⟩⟩, u⟩⟩
  exact h u

/-- Uniqueness of the descended morphism $\psi : \tilde{F}_X \to \mathrm{pt}$ in the universal
property of the relative colimit $\tilde{F}_X$. -/
theorem relColimitDesc_unique (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)] (pt : E)
    (ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt))
    (hψ : ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u)
    (f : relColimitObj F X ⟶ pt)
    (hf : ∀ {Y : C} (u : Y ⟶ X), relColimitIota F u ≫ f = ψ u) :
    f = relColimitDesc F X pt ψ hψ :=
  relColimitObj_hom_ext F (fun u ↦ by rw [hf u, relColimitIota_desc])

/-- Universal property of $\tilde{F}_X$ packaged as an equivalence between morphisms
$\tilde{F}_X \to \mathrm{pt}$ and compatible cocone families
$(\psi_u : F(Y) \to \mathrm{pt})_{(Y, u) \in \mathcal{C}_X}$. -/
noncomputable def relColimitHomEquiv (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)]
    (pt : E) :
    (relColimitObj F X ⟶ pt) ≃
      { ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt) //
        ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u } where
  toFun h := ⟨fun u ↦ relColimitIota F u ≫ h, fun u v ↦ by rw [relColimitIota_naturality_assoc]⟩
  invFun ψ := relColimitDesc F X pt ψ.1 ψ.2
  left_inv h := (relColimitDesc_unique F X pt _ _ h (fun _ ↦ rfl)).symm
  right_inv ψ := by ext Y u; exact relColimitIota_desc F X pt ψ.1 ψ.2 u

/-- Evaluation of the forward map of `relColimitHomEquiv` on a morphism `u : Y ⟶ X`. -/
@[simp, grind =]
lemma relColimitHomEquiv_apply (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)] (pt : E)
    (h : relColimitObj F X ⟶ pt) {Y : C} (u : Y ⟶ X) :
    (relColimitHomEquiv F X pt h).1 u = relColimitIota F u ≫ h := by
  rfl

/-- Evaluation of the inverse map of `relColimitHomEquiv` on a compatible cocone family `ψ`. -/
@[simp, grind =]
lemma relColimitHomEquiv_symm_apply (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)]
    (pt : E)
    (ψ : { ψ : ∀ {Y : C}, (Y ⟶ X) → (F.obj (op Y) ⟶ pt) //
      ∀ {Z Y : C} (u : Y ⟶ X) (v : Z ⟶ Y), F.map v.op ≫ ψ (v ≫ u) = ψ u }) :
    (relColimitHomEquiv F X pt).symm ψ = relColimitDesc F X pt ψ.1 ψ.2 := by
  rfl

/-- Given a morphism $u : Y \to X$ in $\mathcal{C}$, `relColimitMap F u` is the covariant
transition morphism $\alpha_u : \tilde{F}_Y \to \tilde{F}_X$ induced by the family
$(\phi_{v \gg u} : F(Z) \to \tilde{F}_X)_{(Z, v) \in \mathcal{C}_Y}$. -/
noncomputable def relColimitMap (F : Cᵒᵖ ⥤ E) {Y X : C} (u : Y ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitObj F Y ⟶ relColimitObj F X :=
  relColimitDesc F Y (relColimitObj F X) (fun v ↦ relColimitIota F (v ≫ u))
    (fun v w ↦ by rw [Category.assoc, relColimitIota_naturality])

/-- Defining commutative triangle for the covariant transition morphism $\alpha_u$:
for every $v : Z \to Y$, $\phi_v \gg \alpha_u = \phi_{v \gg u}$ (i.e.\
$\alpha_u \circ \phi_v = \phi_{u \circ v}$). -/
@[reassoc (attr := simp)]
theorem relColimitIota_map (F : Cᵒᵖ ⥤ E) {Z Y X : C} (v : Z ⟶ Y) (u : Y ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitIota F v ≫ relColimitMap F u = relColimitIota F (v ≫ u) := by
  rw [relColimitMap, relColimitIota_desc]
  exact fun v w ↦ by rw [Category.assoc, relColimitIota_naturality]

/-- Uniqueness characterization of $\alpha_u : \tilde{F}_Y \to \tilde{F}_X$ by the relation
$\phi_v \gg \alpha_u = \phi_{v \gg u}$ for all $(Z, v) \in \mathcal{C}_Y$. -/
theorem relColimitMap_unique (F : Cᵒᵖ ⥤ E) {Y X : C} (u : Y ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)]
    (f : relColimitObj F Y ⟶ relColimitObj F X)
    (hf : ∀ {Z : C} (v : Z ⟶ Y), relColimitIota F v ≫ f = relColimitIota F (v ≫ u)) :
    f = relColimitMap F u :=
  relColimitObj_hom_ext F (fun v ↦ by rw [hf v, relColimitIota_map])

/-- Left commutative square: for $u : Y \to X$ and $v : Z \to Y$,
$F(v) \gg \phi_v \gg \alpha_u = \phi_u$ (i.e.\ $\alpha_u \circ \phi_v \circ F_v = \phi_u$). -/
@[reassoc]
theorem map_relColimitIota_relColimitMap (F : Cᵒᵖ ⥤ E) {Z Y X : C} (v : Z ⟶ Y) (u : Y ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    F.map v.op ≫ relColimitIota F v ≫ relColimitMap F u = relColimitIota F u := by
  rw [relColimitIota_map, relColimitIota_naturality]

/-- Right commutative square: for every $u : Y \to X$,
$F(u) \gg \phi_{\mathrm{id}_Y} \gg \alpha_u = \phi_{\mathrm{id}_X}$ (i.e.\
$\alpha_u \circ \phi_{\mathrm{id}_Y} \circ F_u = \phi_{\mathrm{id}_X}$). -/
@[reassoc]
theorem map_relColimitIota_id_relColimitMap (F : Cᵒᵖ ⥤ E) {Y X : C} (u : Y ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    F.map u.op ≫ relColimitIota F (𝟙 Y) ≫ relColimitMap F u = relColimitIota F (𝟙 X) := by
  rw [relColimitIota_map, Category.id_comp, ← relColimitIota_naturality F (𝟙 X) u, Category.comp_id]

/-- Identity law for the relative colimit transition morphisms:
$\alpha_{\mathrm{id}_X} = \mathrm{id}_{\tilde{F}_X}$. -/
@[simp]
theorem relColimitMap_id (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)] :
    relColimitMap F (𝟙 X) = 𝟙 (relColimitObj F X) := by
  refine relColimitObj_hom_ext F (fun u ↦ ?_)
  rw [relColimitIota_map, Category.comp_id, Category.comp_id]

/-- Composition law for the relative colimit transition morphisms:
$\alpha_{v \gg u} = \alpha_v \gg \alpha_u$
(i.e.\ $\alpha_{u \circ v} = \alpha_u \circ \alpha_v$). -/
@[simp]
theorem relColimitMap_comp (F : Cᵒᵖ ⥤ E) {Z Y X : C} (v : Z ⟶ Y) (u : Y ⟶ X)
    [HasColimit (overDiagram F Z)] [HasColimit (overDiagram F Y)]
    [HasColimit (overDiagram F X)] :
    relColimitMap F (v ≫ u) = relColimitMap F v ≫ relColimitMap F u := by
  refine relColimitObj_hom_ext F (fun w ↦ ?_)
  rw [relColimitIota_map, relColimitIota_map_assoc, relColimitIota_map, Category.assoc]

/-- The covariant relative colimit functor $\alpha : \mathcal{C} \to \mathcal{E}$ sending
$X \mapsto \tilde{F}_X = \varinjlim_{(Y, u) \in \mathcal{C}_X} F(Y)$ and $u \mapsto \alpha_u$. -/
@[expose]
noncomputable def relColimitFunctor (F : Cᵒᵖ ⥤ E)
    [∀ X : C, HasColimit (overDiagram F X)] : C ⥤ E where
  obj X := relColimitObj F X
  map u := relColimitMap F u
  map_id X := relColimitMap_id F X
  map_comp v u := relColimitMap_comp F v u

/-- Object action of `relColimitFunctor F`. -/
@[simp, grind =]
lemma relColimitFunctor_obj (F : Cᵒᵖ ⥤ E) [∀ X : C, HasColimit (overDiagram F X)] (X : C) :
    (relColimitFunctor F).obj X = relColimitObj F X :=
  rfl

/-- Morphism action of `relColimitFunctor F`. -/
@[simp, grind =]
lemma relColimitFunctor_map (F : Cᵒᵖ ⥤ E) [∀ X : C, HasColimit (overDiagram F X)]
    {Y X : C} (u : Y ⟶ X) :
    (relColimitFunctor F).map u = relColimitMap F u :=
  rfl

end RelativeColimitFunctor

section PresheafFunctoriality

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]
variable {F G H : Cᵒᵖ ⥤ E}

/-- A natural transformation $\tau : F \to G$ of contravariant functors
$\mathcal{C}^{\mathrm{op}} \to \mathcal{E}$ induces a canonical morphism
$\tilde{\tau}_X : \tilde{F}_X \to \tilde{G}_X$ at any object $X \in \mathrm{Ob}(\mathcal{C})$
where both relative colimits exist. -/
noncomputable def relColimitObjMap (τ : F ⟶ G) (X : C)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)] :
    relColimitObj F X ⟶ relColimitObj G X :=
  relColimitDesc F X (relColimitObj G X) (fun {Y} u ↦ τ.app (op Y) ≫ relColimitIota G u)
    (fun {Z Y} u v ↦ by rw [τ.naturality_assoc, relColimitIota_naturality])

/-- Defining cocone relation for `relColimitObjMap`:
$\phi^F_u \gg \tilde{\tau}_X = \tau_{Y^{\mathrm{op}}} \gg \phi^G_u$. -/
@[reassoc (attr := simp)]
theorem relColimitIota_relColimitObjMap (τ : F ⟶ G) {Y X : C} (u : Y ⟶ X)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)] :
    relColimitIota F u ≫ relColimitObjMap τ X = τ.app (op Y) ≫ relColimitIota G u := by
  rw [relColimitObjMap, relColimitIota_desc]
  exact fun {Z Y} u v ↦ by rw [τ.naturality_assoc, relColimitIota_naturality]

/-- Uniqueness characterization of $\tilde{\tau}_X : \tilde{F}_X \to \tilde{G}_X$ by its action on
cocone legs $\phi^F_u$. -/
theorem relColimitObjMap_unique (τ : F ⟶ G) (X : C)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)]
    (f : relColimitObj F X ⟶ relColimitObj G X)
    (hf : ∀ {Y : C} (u : Y ⟶ X), relColimitIota F u ≫ f = τ.app (op Y) ≫ relColimitIota G u) :
    f = relColimitObjMap τ X :=
  relColimitObj_hom_ext F (fun u ↦ by rw [hf u, relColimitIota_relColimitObjMap])

/-- Identity natural transformations induce identity morphisms on relative colimits:
$\widetilde{(\mathrm{id}_F)}_X = \mathrm{id}_{\tilde{F}_X}$. -/
@[simp]
theorem relColimitObjMap_id (F : Cᵒᵖ ⥤ E) (X : C) [HasColimit (overDiagram F X)] :
    relColimitObjMap (𝟙 F) X = 𝟙 (relColimitObj F X) :=
  (relColimitObjMap_unique (𝟙 F) X (𝟙 (relColimitObj F X)) (fun _ ↦ by simp)).symm

/-- Composition of natural transformations induces composition on relative colimits:
$\tilde{\tau}_X \gg \tilde{\sigma}_X = \widetilde{(\tau \gg \sigma)}_X$. -/
@[reassoc (attr := simp)]
theorem relColimitObjMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (X : C)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)]
    [HasColimit (overDiagram H X)] :
    relColimitObjMap τ X ≫ relColimitObjMap σ X = relColimitObjMap (τ ≫ σ) X :=
  relColimitObjMap_unique (τ ≫ σ) X _ (fun _ ↦ by simp)

/-- A natural isomorphism $e : F \cong G$ of contravariant functors induces a canonical isomorphism
$\tilde{F}_X \cong \tilde{G}_X$ on objectwise relative colimits. -/
noncomputable def relColimitObjIso (e : F ≅ G) (X : C)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)] :
    relColimitObj F X ≅ relColimitObj G X where
  hom := relColimitObjMap e.hom X
  inv := relColimitObjMap e.inv X

/-- Forward morphism of `relColimitObjIso e X`. -/
@[simp, grind =]
lemma relColimitObjIso_hom (e : F ≅ G) (X : C)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)] :
    (relColimitObjIso e X).hom = relColimitObjMap e.hom X := by
  rfl

/-- Inverse morphism of `relColimitObjIso e X`. -/
@[simp, grind =]
lemma relColimitObjIso_inv (e : F ≅ G) (X : C)
    [HasColimit (overDiagram F X)] [HasColimit (overDiagram G X)] :
    (relColimitObjIso e X).inv = relColimitObjMap e.inv X := by
  rfl

/-- The morphisms `relColimitObjMap τ` commute with the covariant transition morphisms
`relColimitMap`: $\tilde{\tau}_Y \gg \alpha^G_u = \alpha^F_u \gg \tilde{\tau}_X$. -/
@[reassoc]
theorem relColimitObjMap_relColimitMap (τ : F ⟶ G) {Y X : C} (u : Y ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)]
    [HasColimit (overDiagram G Y)] [HasColimit (overDiagram G X)] :
    relColimitObjMap τ Y ≫ relColimitMap G u =
      relColimitMap F u ≫ relColimitObjMap τ X := by
  refine relColimitObj_hom_ext F (fun v ↦ ?_)
  rw [relColimitIota_relColimitObjMap_assoc, relColimitIota_map, relColimitIota_map_assoc,
    relColimitIota_relColimitObjMap]

/-- A natural transformation $\tau : F \to G$ induces a natural transformation
$\tilde{\tau} : \alpha^F \to \alpha^G$ between the covariant relative colimit functors when all
objectwise relative colimits exist. -/
noncomputable def relColimitNatTrans (τ : F ⟶ G)
    [∀ X : C, HasColimit (overDiagram F X)] [∀ X : C, HasColimit (overDiagram G X)] :
    relColimitFunctor F ⟶ relColimitFunctor G where
  app X := relColimitObjMap τ X
  naturality _ _ u := (relColimitObjMap_relColimitMap τ u).symm

/-- Component of `relColimitNatTrans τ` at an object `X : C`. -/
@[simp, grind =]
lemma relColimitNatTrans_app (τ : F ⟶ G)
    [∀ X : C, HasColimit (overDiagram F X)] [∀ X : C, HasColimit (overDiagram G X)] (X : C) :
    (relColimitNatTrans τ).app X = relColimitObjMap τ X := by
  rfl

/-- `relColimitNatTrans` preserves identity natural transformations. -/
@[simp]
theorem relColimitNatTrans_id (F : Cᵒᵖ ⥤ E) [∀ X : C, HasColimit (overDiagram F X)] :
    relColimitNatTrans (𝟙 F) = 𝟙 (relColimitFunctor F) := by
  ext X; simp

/-- `relColimitNatTrans` preserves vertical composition of natural transformations. -/
@[simp]
theorem relColimitNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H)
    [∀ X : C, HasColimit (overDiagram F X)] [∀ X : C, HasColimit (overDiagram G X)]
    [∀ X : C, HasColimit (overDiagram H X)] :
    relColimitNatTrans (τ ≫ σ) = relColimitNatTrans τ ≫ relColimitNatTrans σ := by
  ext X; simp

end PresheafFunctoriality

section PresheafWhiskerFunctor

/-- When all objectwise relative colimits exist in $\mathcal{E}$, forming relative colimit functors
defines a functor $(\mathcal{C}^{\mathrm{op}} \to \mathcal{E}) \to (\mathcal{C} \to \mathcal{E})$
sending $F \mapsto \alpha^F$ and $\tau \mapsto \tilde{\tau}$. -/
@[expose]
noncomputable def relColimitWhiskerFunctor (C : Type u₁) [Category.{v₁} C]
    (E : Type u₂) [Category.{v₂} E]
    [∀ (F : Cᵒᵖ ⥤ E) (X : C), HasColimit (overDiagram F X)] :
    (Cᵒᵖ ⥤ E) ⥤ (C ⥤ E) where
  obj F := relColimitFunctor F
  map τ := relColimitNatTrans τ
  map_id F := relColimitNatTrans_id F
  map_comp τ σ := relColimitNatTrans_comp τ σ

/-- Object action of `relColimitWhiskerFunctor C E`. -/
@[simp, grind =]
lemma relColimitWhiskerFunctor_obj (C : Type u₁) [Category.{v₁} C]
    (E : Type u₂) [Category.{v₂} E]
    [∀ (F : Cᵒᵖ ⥤ E) (X : C), HasColimit (overDiagram F X)] (F : Cᵒᵖ ⥤ E) :
    (relColimitWhiskerFunctor C E).obj F = relColimitFunctor F :=
  rfl

/-- Morphism action of `relColimitWhiskerFunctor C E`. -/
@[simp, grind =]
lemma relColimitWhiskerFunctor_map (C : Type u₁) [Category.{v₁} C]
    (E : Type u₂) [Category.{v₂} E]
    [∀ (F : Cᵒᵖ ⥤ E) (X : C), HasColimit (overDiagram F X)]
    {F G : Cᵒᵖ ⥤ E} (τ : F ⟶ G) :
    (relColimitWhiskerFunctor C E).map τ = relColimitNatTrans τ :=
  rfl

end PresheafWhiskerFunctor

section WellCofilteredInvertibility

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

/-- In a well-cofiltered category $\mathcal{C}$, for fixed $u : Y \to X$ and $s : S \to X$, the
composite $F(w) \gg \phi_x : F(S) \to \tilde{F}_Y$ does not depend on the choice of common roof
$Y \xleftarrow{x} D \xrightarrow{w} S$ satisfying $x \gg u = w \gg s$. -/
theorem relColimitRoofHom_eq (F : Cᵒᵖ ⥤ E) [hC : IsWellCofiltered C]
    {Y X S : C} (u : Y ⟶ X) (s : S ⟶ X) [HasColimit (overDiagram F Y)]
    {D₁ : C} (x₁ : D₁ ⟶ Y) (w₁ : D₁ ⟶ S) (h₁ : x₁ ≫ u = w₁ ≫ s)
    {D₂ : C} (x₂ : D₂ ⟶ Y) (w₂ : D₂ ⟶ S) (h₂ : x₂ ≫ u = w₂ ≫ s) :
    F.map w₁.op ≫ relColimitIota F x₁ = F.map w₂.op ≫ relColimitIota F x₂ := by
  obtain ⟨D, q₁, q₂, hq⟩ := hC.hasCommonRoof (x₁ ≫ u) (x₂ ≫ u)
  have hx : q₁ ≫ x₁ = q₂ ≫ x₂ :=
    hC.isRelativelyThin.cancel_right u (q₁ ≫ x₁) (q₂ ≫ x₂) (by simpa using hq)
  have hw : q₁ ≫ w₁ = q₂ ≫ w₂ := hC.isRelativelyThin.cancel_right s (q₁ ≫ w₁) (q₂ ≫ w₂) (by
    calc (q₁ ≫ w₁) ≫ s = q₁ ≫ (w₁ ≫ s) := Category.assoc _ _ _
      _ = q₁ ≫ (x₁ ≫ u) := by rw [← h₁]
      _ = q₂ ≫ (x₂ ≫ u) := hq
      _ = q₂ ≫ (w₂ ≫ s) := by rw [h₂]
      _ = (q₂ ≫ w₂) ≫ s := (Category.assoc _ _ _).symm)
  calc F.map w₁.op ≫ relColimitIota F x₁
    _ = F.map w₁.op ≫ F.map q₁.op ≫ relColimitIota F (q₁ ≫ x₁) := by rw [relColimitIota_naturality]
    _ = F.map (q₁ ≫ w₁).op ≫ relColimitIota F (q₁ ≫ x₁) := by
        rw [op_comp, F.map_comp, Category.assoc]
    _ = F.map (q₂ ≫ w₂).op ≫ relColimitIota F (q₂ ≫ x₂) := by rw [hw, hx]
    _ = F.map w₂.op ≫ F.map q₂.op ≫ relColimitIota F (q₂ ≫ x₂) := by
        rw [op_comp, F.map_comp, Category.assoc]
    _ = F.map w₂.op ≫ relColimitIota F x₂ := by rw [relColimitIota_naturality]

/-- The cocone leg $g_{u, s} : F(S) \to \tilde{F}_Y$ defined as $F(w) \gg \phi_x$ for a common roof
$Y \xleftarrow{x} D \xrightarrow{w} S$ over $X$ ($x \gg u = w \gg s$). -/
noncomputable def relColimitInvLeg (F : Cᵒᵖ ⥤ E) [hC : IsWellCofiltered C]
    {Y X S : C} (u : Y ⟶ X) (s : S ⟶ X) [HasColimit (overDiagram F Y)] :
    F.obj (op S) ⟶ relColimitObj F Y :=
  F.map (hC.hasCommonRoof u s).choose_spec.choose_spec.choose.op ≫
    relColimitIota F (hC.hasCommonRoof u s).choose_spec.choose

/-- Characterization of $g_{u, s}$ via any common roof $(D, x, w)$ with $x \gg u = w \gg s$. -/
theorem relColimitInvLeg_eq_of_roof (F : Cᵒᵖ ⥤ E) [hC : IsWellCofiltered C]
    {Y X S : C} (u : Y ⟶ X) (s : S ⟶ X) [HasColimit (overDiagram F Y)]
    {D : C} (x : D ⟶ Y) (w : D ⟶ S) (hxw : x ≫ u = w ≫ s) :
    relColimitInvLeg F u s = F.map w.op ≫ relColimitIota F x :=
  relColimitRoofHom_eq F u s _ _
    (hC.hasCommonRoof u s).choose_spec.choose_spec.choose_spec x w hxw

/-- When $s = v \gg u$ factors through $u : Y \to X$, the roof $(Z, v, \mathrm{id}_Z)$ gives
$g_{u, v \gg u} = \phi_v$. -/
@[simp]
lemma relColimitInvLeg_comp_eq (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Z Y X : C} (v : Z ⟶ Y) (u : Y ⟶ X) [HasColimit (overDiagram F Y)] :
    relColimitInvLeg F u (v ≫ u) = relColimitIota F v := by
  rw [relColimitInvLeg_eq_of_roof F u (v ≫ u) v (𝟙 Z) (by rw [Category.id_comp])]
  simp

/-- Compatibility of the cocone legs $g_{u, s}$ with morphisms $t : T \to S$ in $\mathcal{C}_X$:
$F(t) \gg g_{u, t \gg s} = g_{u, s}$ (i.e.\ $g_{u, s \circ t} \circ F_t = g_{u, s}$). -/
@[reassoc]
theorem relColimitInvLeg_naturality (F : Cᵒᵖ ⥤ E) [hC : IsWellCofiltered C]
    {T S Y X : C} (u : Y ⟶ X) (s : S ⟶ X) (t : T ⟶ S) [HasColimit (overDiagram F Y)] :
    F.map t.op ≫ relColimitInvLeg F u (t ≫ s) = relColimitInvLeg F u s := by
  obtain ⟨D, x, w, hxw⟩ := hC.hasCommonRoof u (t ≫ s)
  rw [relColimitInvLeg_eq_of_roof F u (t ≫ s) x w hxw,
    relColimitInvLeg_eq_of_roof F u s x (w ≫ t) (by rw [Category.assoc, hxw]),
    op_comp, F.map_comp, Category.assoc]

/-- The explicit inverse morphism $g_u : \tilde{F}_X \to \tilde{F}_Y$ of $\alpha_u$ when
$\mathcal{C}$ is well-cofiltered, descended from the cocone family
$(g_{u, s} : F(S) \to \tilde{F}_Y)_{(S, s) \in \mathcal{C}_X}$. -/
noncomputable def relColimitInv (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitObj F X ⟶ relColimitObj F Y :=
  relColimitDesc F X (relColimitObj F Y) (fun s ↦ relColimitInvLeg F u s)
    (fun s t ↦ relColimitInvLeg_naturality F u s t)

/-- Precomposition of `relColimitInv F u` with the cocone morphism $\phi_s$ equals the leg
$g_{u, s}$. -/
@[reassoc (attr := simp)]
lemma relColimitIota_relColimitInv (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X S : C} (u : Y ⟶ X) (s : S ⟶ X)
    [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitIota F s ≫ relColimitInv F u = relColimitInvLeg F u s := by
  simp only [relColimitInv, relColimitIota_desc]

/-- For every morphism $u : Y \to X$ in a well-cofiltered category $\mathcal{C}$,
$\alpha_u \gg g_u = \mathrm{id}_{\tilde{F}_Y}$ (i.e.\ $g_u \circ \alpha_u =
\mathrm{id}_{\tilde{F}_Y}$). -/
@[reassoc (attr := simp)]
theorem relColimitMap_relColimitInv (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitMap F u ≫ relColimitInv F u = 𝟙 (relColimitObj F Y) := by
  refine relColimitObj_hom_ext F (fun v ↦ ?_)
  rw [relColimitIota_map_assoc, relColimitIota_relColimitInv, relColimitInvLeg_comp_eq,
    Category.comp_id]

/-- For every morphism $u : Y \to X$ in a well-cofiltered category $\mathcal{C}$,
$g_u \gg \alpha_u = \mathrm{id}_{\tilde{F}_X}$ (i.e.\ $\alpha_u \circ g_u =
\mathrm{id}_{\tilde{F}_X}$). -/
@[reassoc (attr := simp)]
theorem relColimitInv_relColimitMap (F : Cᵒᵖ ⥤ E) [hC : IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitInv F u ≫ relColimitMap F u = 𝟙 (relColimitObj F X) := by
  refine relColimitObj_hom_ext F (fun s ↦ ?_)
  obtain ⟨D, x, w, hxw⟩ := hC.hasCommonRoof u s
  rw [relColimitIota_relColimitInv_assoc, relColimitInvLeg_eq_of_roof F u s x w hxw,
    Category.assoc, relColimitIota_map, hxw, relColimitIota_naturality, Category.comp_id]

/-- When $\mathcal{C}$ is well-cofiltered, every morphism $u : Y \to X$ in $\mathcal{C}$ induces a
canonical isomorphism $\alpha_u : \tilde{F}_Y \cong \tilde{F}_X$ in $\mathcal{E}$ with inverse
$g_u$. -/
noncomputable def relColimitIso (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    relColimitObj F Y ≅ relColimitObj F X where
  hom := relColimitMap F u
  inv := relColimitInv F u
  hom_inv_id := relColimitMap_relColimitInv F u
  inv_hom_id := relColimitInv_relColimitMap F u

/-- Forward morphism of `relColimitIso F u`. -/
@[simp, grind =]
lemma relColimitIso_hom (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    (relColimitIso F u).hom = relColimitMap F u := by
  rfl

/-- Inverse morphism of `relColimitIso F u`. -/
@[simp, grind =]
lemma relColimitIso_inv (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    (relColimitIso F u).inv = relColimitInv F u := by
  rfl

/-- Suppose that $\mathcal{C}$ is well-cofiltered. Then the relative colimit transition morphism
$\alpha_u : \tilde{F}_Y \to \tilde{F}_X$ is an isomorphism in $\mathcal{E}$ for every arrow
$u : Y \to X$ of $\mathcal{C}$. -/
theorem isIso_relColimitMap (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    IsIso (relColimitMap F u) :=
  (relColimitIso F u).isIso_hom

/-- Suppose that $\mathcal{C}$ is well-cofiltered. Then the relative colimit functor
$\alpha : \mathcal{C} \to \mathcal{E}$ maps every arrow of $\mathcal{C}$ to an isomorphism in
$\mathcal{E}$. -/
theorem isIso_relColimitFunctor_map (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    [∀ X : C, HasColimit (overDiagram F X)] {Y X : C} (u : Y ⟶ X) :
    IsIso ((relColimitFunctor F).map u) :=
  isIso_relColimitMap F u

/-- Typeclass instance witnessing that `relColimitMap F u` is an isomorphism over a well-cofiltered
category. -/
instance instIsIsoRelColimitMap (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    IsIso (relColimitMap F u) :=
  isIso_relColimitMap F u

/-- Typeclass instance witnessing that `(relColimitFunctor F).map u` is an isomorphism over a
well-cofiltered category. -/
instance instIsIsoRelColimitFunctorMap (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    [∀ X : C, HasColimit (overDiagram F X)] {Y X : C} (u : Y ⟶ X) :
    IsIso ((relColimitFunctor F).map u) :=
  isIso_relColimitFunctor_map F u

/-- Over a well-cofiltered category, the categorical inverse of `relColimitMap F u` is the explicit
roof-mediated morphism `relColimitInv F u`. -/
@[simp]
theorem inv_relColimitMap (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    {Y X : C} (u : Y ⟶ X) [HasColimit (overDiagram F Y)] [HasColimit (overDiagram F X)] :
    _root_.CategoryTheory.inv (relColimitMap F u) = relColimitInv F u :=
  (IsIso.eq_inv_of_hom_inv_id (relColimitMap_relColimitInv F u)).symm

/-- Over a well-cofiltered category, the categorical inverse of `(relColimitFunctor F).map u` is
`relColimitInv F u`. -/
theorem inv_relColimitFunctor_map (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    [∀ X : C, HasColimit (overDiagram F X)] {Y X : C} (u : Y ⟶ X) :
    _root_.CategoryTheory.inv ((relColimitFunctor F).map u) = relColimitInv F u :=
  inv_relColimitMap F u

end WellCofilteredInvertibility

section CofilteredComparison

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]

/-- When $\mathcal{C}$ is both well-cofiltered and cofiltered-or-empty, and all objectwise relative
colimits of $F : \mathcal{C}^{\mathrm{op}} \to \mathcal{E}$ exist, any two objects
$Y, X \in \mathrm{Ob}(\mathcal{C})$ admit a canonical cofiltered comparison isomorphism
$\delta^{\alpha^F}_{Y, X} : \tilde{F}_Y \cong \tilde{F}_X$. -/
noncomputable def relColimitComparison (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C] [IsCofilteredOrEmpty C]
    [∀ X : C, HasColimit (overDiagram F X)] (Y X : C) :
    relColimitObj F Y ≅ relColimitObj F X :=
  (relColimitFunctor F).cofilteredComparison Y X

/-- Along any common roof $Y \xleftarrow{x} D \xrightarrow{w} X$ in $\mathcal{C}$, the forward
morphism of `relColimitComparison F Y X` is computed as $g^F_x \gg \alpha^F_w$. -/
theorem relColimitComparison_hom_eq_of_roof (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    [IsCofilteredOrEmpty C] [∀ X : C, HasColimit (overDiagram F X)]
    {Y X D : C} (x : D ⟶ Y) (w : D ⟶ X) :
    (relColimitComparison F Y X).hom = relColimitInv F x ≫ relColimitMap F w :=
  ((relColimitFunctor F).cofilteredComparison_hom_eq x w).trans
    (congrArg₂ CategoryStruct.comp (inv_relColimitFunctor_map F x) (relColimitFunctor_map F w))

/-- For any morphism $u : Y \to X$ in $\mathcal{C}$, the cofiltered comparison isomorphism
`relColimitComparison F Y X` agrees with `relColimitIso F u`. -/
theorem relColimitComparison_eq_relColimitIso (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    [IsCofilteredOrEmpty C] [∀ X : C, HasColimit (overDiagram F X)]
    {Y X : C} (u : Y ⟶ X) :
    relColimitComparison F Y X = relColimitIso F u := by
  ext
  exact ((relColimitFunctor F).cofilteredComparison_hom_eq_map u).trans (relColimitFunctor_map F u)

/-- Reflexivity of `relColimitComparison`:
$\delta^{\alpha^F}_{X, X} = \mathrm{id}_{\tilde{F}_X}$. -/
@[simp]
theorem relColimitComparison_refl (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C] [IsCofilteredOrEmpty C]
    [∀ X : C, HasColimit (overDiagram F X)] (X : C) :
    relColimitComparison F X X = Iso.refl (relColimitObj F X) :=
  (relColimitFunctor F).cofilteredComparison_refl X

/-- Inverse morphism of `relColimitComparison F Y X`. -/
theorem relColimitComparison_inv (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C] [IsCofilteredOrEmpty C]
    [∀ X : C, HasColimit (overDiagram F X)] (Y X : C) :
    (relColimitComparison F Y X).inv = (relColimitComparison F X Y).hom :=
  (relColimitFunctor F).cofilteredComparison_inv Y X

/-- Symmetry of `relColimitComparison`: $(\delta^{\alpha^F}_{Y, X})^{-1} =
\delta^{\alpha^F}_{X, Y}$. -/
@[simp]
theorem relColimitComparison_symm (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C] [IsCofilteredOrEmpty C]
    [∀ X : C, HasColimit (overDiagram F X)] (Y X : C) :
    (relColimitComparison F Y X).symm = relColimitComparison F X Y :=
  (relColimitFunctor F).cofilteredComparison_symm Y X

/-- Transitivity cocycle law for `relColimitComparison`:
$\delta^{\alpha^F}_{Y, X} \ll\gg \delta^{\alpha^F}_{X, Z} = \delta^{\alpha^F}_{Y, Z}$. -/
@[simp]
theorem relColimitComparison_trans (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C] [IsCofilteredOrEmpty C]
    [∀ X : C, HasColimit (overDiagram F X)] (Y X Z : C) :
    relColimitComparison F Y X ≪≫ relColimitComparison F X Z = relColimitComparison F Y Z :=
  (relColimitFunctor F).cofilteredComparison_trans Y X Z

/-- Morphism-level cocycle law for `relColimitComparison`. -/
@[reassoc (attr := simp)]
theorem relColimitComparison_hom_comp_hom (F : Cᵒᵖ ⥤ E) [IsWellCofiltered C]
    [IsCofilteredOrEmpty C] [∀ X : C, HasColimit (overDiagram F X)] (Y X Z : C) :
    (relColimitComparison F Y X).hom ≫ (relColimitComparison F X Z).hom =
      (relColimitComparison F Y Z).hom :=
  congrArg Iso.hom (relColimitComparison_trans F Y X Z)

/-- Naturality of `relColimitComparison` with respect to natural transformations $\tau : F \to G$
of contravariant functors:
$\delta^{\alpha^F}_{Y, X} \gg \tilde{\tau}_X = \tilde{\tau}_Y \gg \delta^{\alpha^G}_{Y, X}$. -/
@[reassoc]
theorem relColimitComparison_hom_naturality {F G : Cᵒᵖ ⥤ E} (τ : F ⟶ G)
    [IsWellCofiltered C] [IsCofilteredOrEmpty C]
    [∀ X : C, HasColimit (overDiagram F X)] [∀ X : C, HasColimit (overDiagram G X)]
    (Y X : C) :
    (relColimitComparison F Y X).hom ≫ relColimitObjMap τ X =
      relColimitObjMap τ Y ≫ (relColimitComparison G Y X).hom :=
  (relColimitFunctor F).cofilteredComparison_hom_comp_app
    (𝟭 C) (relColimitFunctor G) (relColimitNatTrans τ) Y X

end CofilteredComparison

section NonVacuityWitness

-- Sanity check: on the small well-cofiltered cofiltered category `ℕ`, filtering inductive
-- limits in `Type` supply all slice colimits and coherent comparison isomorphisms.
example :
    ∃ (F : ℕᵒᵖ ⥤ Type) (_ : IsCofilteredOrEmpty ℕ)
      (_ : ∀ X : ℕ, HasColimit (overDiagram F X)),
      (relColimitComparison F 0 2).hom =
        relColimitMap F (homOfLE (by decide : (0 : ℕ) ≤ 2)) := by
  have : IsCofilteredOrEmpty ℕ :=
    isCofilteredOrEmpty_of_isThin_of_cone_objs fun a b ↦
      ⟨min a b, ⟨homOfLE (min_le_left a b)⟩, ⟨homOfLE (min_le_right a b)⟩⟩
  let F : ℕᵒᵖ ⥤ Type := (Functor.const ℕᵒᵖ).obj ℤ
  have hcol : ∀ X : ℕ, HasColimit (overDiagram F X) :=
    fun X ↦ hasColimit_overDiagram admitsFilteringInductiveLimits_type F X
  refine ⟨F, inferInstance, hcol, ?_⟩
  rw [relColimitComparison_eq_relColimitIso F (homOfLE (by decide : (0 : ℕ) ≤ 2)),
    relColimitIso_hom]

end NonVacuityWitness

end PaperLib.CategoryTheory.Limits
