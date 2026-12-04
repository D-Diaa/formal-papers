module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Foundational Definitions: Coreflections, Group Radicals, and Closed Group Classes

This module establishes the foundational categorical and group-theoretic definitions for
coreflections, group radicals, closed group classes, and cellular covers:
1. Categorical $(F, \eta)$-colocal objects (`CategoryTheory.Functor.IsColocalObj`), $F$-colocal
   equivalences (`CategoryTheory.IsColocalEquiv`), and counit-compatible natural transformations
   between coreflections (`CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`).
2. Group $A$-socles (`Subgroup.groupSocle`), relative socles (`Subgroup.relativeGroupSocle`),
   indexed family socles (`Subgroup.familySocle`), group $A$-radicals (`Subgroup.groupRadical`),
   the transfinite ordinal radical chain (`Subgroup.groupRadicalChain`), and their $R$-module
   analogues (`Submodule.moduleSocle`, `Submodule.moduleRadical`).
3. Closed classes of groups (`CategoryTheory.ObjectProperty.IsColimitClosed`,
   `CategoryTheory.ObjectProperty.IsQuotientClosed`,
   `CategoryTheory.ObjectProperty.IsExtensionClosed`), the four singly-generated closed classes
   (`GrpCat.cellularClass`, `GrpCat.socularClass`, `GrpCat.radicalClass`, `GrpCat.acyclicClass`),
   and the universal property predicate for $A$-cellular covers (`GrpCat.IsCellularCover`).

## Main declarations

- `CategoryTheory.Functor.IsColocalObj`, `CategoryTheory.IsColocalEquiv`,
  `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`
- `Subgroup.groupSocle`, `Subgroup.relativeGroupSocle`, `Subgroup.familySocle`,
  `Subgroup.groupRadical`, `Subgroup.groupRadicalChain`,
  `Submodule.moduleSocle`, `Submodule.moduleRadical`
- `CategoryTheory.ObjectProperty.IsColimitClosed`,
  `CategoryTheory.ObjectProperty.IsQuotientClosed`,
  `CategoryTheory.ObjectProperty.IsExtensionClosed`, `GrpCat.cellularClass`,
  `GrpCat.socularClass`, `GrpCat.radicalClass`, `GrpCat.acyclicClass`, `GrpCat.IsCellularCover`
-/

@[expose] public section

section CoreflectionColocal

namespace CategoryTheory

open Category CategoryTheory.Functor Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Given functors $L : D \to C$ and $F : C \to D$ and a natural transformation
$\eta : L \circ F \Rightarrow \mathbf{1}_C$, an object $X \in C$ is $(F, \eta)$-colocal if the
component $\eta_X : L(F X) \longrightarrow X$ is an isomorphism in $C$. -/
def Functor.IsColocalObj (L : D ⥤ C) (F : C ⥤ D) (η : F ⋙ L ⟶ 𝟭 C) (X : C) : Prop :=
  IsIso (η.app X)

/-- Unfolding characterization of `CategoryTheory.Functor.IsColocalObj`. -/
@[simp, grind =]
theorem Functor.isColocalObj_iff (L : D ⥤ C) (F : C ⥤ D) (η : F ⋙ L ⟶ 𝟭 C) (X : C) :
    Functor.IsColocalObj L F η X ↔ IsIso (η.app X) := Iff.rfl

/-- Given a functor $F : C \to D$, a morphism $f : X \longrightarrow Y$ in $C$ is an $F$-colocal
equivalence if $F(f) : F X \longrightarrow F Y$ is an isomorphism in $D$. -/
def IsColocalEquiv (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) : Prop :=
  IsIso (F.map f)

/-- Unfolding characterization of `CategoryTheory.IsColocalEquiv`. -/
@[simp, grind =]
theorem isColocalEquiv_iff (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    IsColocalEquiv F f ↔ IsIso (F.map f) := Iff.rfl

/-- Every identity morphism $\mathbf{1}_X$ in $C$ is an $F$-colocal equivalence. -/
theorem isColocalEquiv_id (F : C ⥤ D) (X : C) : IsColocalEquiv F (𝟙 X) := by
  rw [isColocalEquiv_iff, F.map_id]
  infer_instance

/-- Every isomorphism in $C$ is an $F$-colocal equivalence. -/
theorem isColocalEquiv_of_isIso (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsColocalEquiv F f := by
  rw [isColocalEquiv_iff]
  infer_instance

/-- The composite of two $F$-colocal equivalences in $C$ is an $F$-colocal equivalence. -/
theorem IsColocalEquiv.comp {F : C ⥤ D} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsColocalEquiv F f) (hg : IsColocalEquiv F g) :
    IsColocalEquiv F (f ≫ g) := by
  rw [isColocalEquiv_iff] at hf hg ⊢
  rw [F.map_comp]
  exact IsIso.comp_isIso

/-- For a coreflection $\mathrm{adj} : L \dashv F$ with $L$ fully faithful, an object $X \in C$
is $(F, \eta)$-colocal with respect to the adjunction counit $\eta$ if and only if $X$ belongs to
the essential image of $L$. -/
theorem Functor.isColocalObj_iff_mem_essImage {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [L.Full] [L.Faithful] (X : C) :
    Functor.IsColocalObj L F adj.counit X ↔ L.essImage X :=
  adj.isIso_counit_app_iff_mem_essImage

/-- Every object in the image of a fully faithful left adjoint $L : D \to C$ of $\mathrm{adj} :
L \dashv F$ is $(F, \eta)$-colocal with respect to the adjunction counit $\eta$. -/
theorem Functor.isColocalObj_L_obj {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [L.Full] [L.Faithful] (Y : D) :
    Functor.IsColocalObj L F adj.counit (L.obj Y) := by
  rw [Functor.isColocalObj_iff_mem_essImage adj]
  exact L.obj_mem_essImage Y

/-- For every object $X \in C$ and coreflection $\mathrm{adj} : L \dashv F$ with $L$ fully faithful,
the coreflected object $L(F X)$ is $(F, \eta)$-colocal with respect to the adjunction counit
$\eta$. -/
theorem Functor.isColocalObj_obj {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [L.Full] [L.Faithful] (X : C) :
    Functor.IsColocalObj L F adj.counit (L.obj (F.obj X)) :=
  Functor.isColocalObj_L_obj adj (F.obj X)

/-- For every object $X \in C$ and coreflection $\mathrm{adj} : L \dashv F$ with $L$ fully faithful,
the counit component $\eta_X : L(F X) \longrightarrow X$ is an $F$-colocal equivalence. -/
theorem isColocalEquiv_counit_app {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [L.Full] [L.Faithful] (X : C) :
    IsColocalEquiv F (adj.counit.app X) := by
  rw [isColocalEquiv_iff]
  have : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
  exact ⟨adj.unit.app (F.obj X), by
    constructor
    · rw [← cancel_epi (adj.unit.app (F.obj X)), adj.right_triangle_components_assoc X]
      exact (Category.comp_id _).symm
    · exact adj.right_triangle_components X⟩

/-- Given a coreflection $\mathrm{adj} : L \dashv F$ with $L$ fully faithful, if $Z \in C$ is
$(F, \eta)$-colocal with respect to the adjunction counit $\eta$ and $f : X \longrightarrow Y$ is
an $F$-colocal equivalence, then postcomposition with $f$ induces a bijection
$\mathrm{Hom}_C(Z, X) \longrightarrow \mathrm{Hom}_C(Z, Y)$. -/
theorem Functor.IsColocalObj.bijective_postcomp_of_isColocalEquiv {L : D ⥤ C} {F : C ⥤ D}
    (adj : L ⊣ F) [L.Full] [L.Faithful] {Z X Y : C} (hZ : Functor.IsColocalObj L F adj.counit Z)
    {f : X ⟶ Y} (hf : IsColocalEquiv F f) :
    Function.Bijective (fun g : Z ⟶ X ↦ g ≫ f) := by
  let P : ObjectProperty C := fun x ↦ x ∈ Set.range L.obj
  have hmem : P.isoClosure Z := by
    rw [Functor.isColocalObj_iff_mem_essImage adj] at hZ
    rcases hZ with ⟨W, ⟨e⟩⟩
    exact ⟨L.obj W, ⟨W, rfl⟩, ⟨e.symm⟩⟩
  have hcoloc : P.isoClosure.isColocal f := by
    rw [ObjectProperty.isoClosure_isColocal]
    exact (ObjectProperty.isColocal_iff_isIso_map adj f).mpr hf
  exact hcoloc Z hmem

namespace ObjectProperty

/-- Given two coreflective object properties $P_1, P_2 : \mathrm{ObjectProperty}\,C$ with
$P_1 \le P_2$, there is a canonical natural transformation between their coreflector endofunctors
$P_1.\iota \circ \mathrm{coreflector}(P_1.\iota) \Rightarrow
P_2.\iota \circ \mathrm{coreflector}(P_2.\iota)$ induced by the adjunction hom-equivalence on the
counit of $P_1$. -/
noncomputable def coreflectionNatTransOfLE {P₁ P₂ : ObjectProperty C}
    [Coreflective P₁.ι] [Coreflective P₂.ι] (h : P₁ ≤ P₂) :
    coreflector P₁.ι ⋙ P₁.ι ⟶ coreflector P₂.ι ⋙ P₂.ι where
  app X := P₂.ι.map ((coreflectorAdjunction P₂.ι).homEquiv ((P₁.ιOfLE h).obj
    ((coreflector P₁.ι).obj X)) X ((coreflectorAdjunction P₁.ι).counit.app X))
  naturality {X Y} f := by
    have hcoloc : Functor.IsColocalObj P₂.ι (coreflector P₂.ι)
        (coreflectorAdjunction P₂.ι).counit (P₁.ι.obj ((coreflector P₁.ι).obj X)) := by
      rw [Functor.isColocalObj_iff_mem_essImage (coreflectorAdjunction P₂.ι)]
      exact ⟨(P₁.ιOfLE h).obj ((coreflector P₁.ι).obj X), ⟨Iso.refl _⟩⟩
    apply (hcoloc.bijective_postcomp_of_isColocalEquiv (coreflectorAdjunction P₂.ι)
      (isColocalEquiv_counit_app (coreflectorAdjunction P₂.ι) Y)).1
    dsimp only [Functor.comp_obj, Functor.comp_map]
    have hcomp : ∀ Z : C, P₂.ι.map ((coreflectorAdjunction P₂.ι).homEquiv
        ((P₁.ιOfLE h).obj ((coreflector P₁.ι).obj Z)) Z
        ((coreflectorAdjunction P₁.ι).counit.app Z)) ≫
        (coreflectorAdjunction P₂.ι).counit.app Z =
        (coreflectorAdjunction P₁.ι).counit.app Z := by
      intro Z
      exact ((coreflectorAdjunction P₂.ι).homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply _ _)
    have hnat₂ : P₂.ι.map ((coreflector P₂.ι).map f) ≫
        (coreflectorAdjunction P₂.ι).counit.app Y =
        (coreflectorAdjunction P₂.ι).counit.app X ≫ f :=
      (coreflectorAdjunction P₂.ι).counit.naturality f
    have hnat₁ : P₁.ι.map ((coreflector P₁.ι).map f) ≫
        (coreflectorAdjunction P₁.ι).counit.app Y =
        (coreflectorAdjunction P₁.ι).counit.app X ≫ f :=
      (coreflectorAdjunction P₁.ι).counit.naturality f
    rw [Category.assoc, hcomp Y, hnat₁, Category.assoc, hnat₂, ← Category.assoc, hcomp X]

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`. -/
theorem coreflectionNatTransOfLE_def {P₁ P₂ : ObjectProperty C}
    [Coreflective P₁.ι] [Coreflective P₂.ι] (h : P₁ ≤ P₂) :
    coreflectionNatTransOfLE h =
      { app := fun X ↦ P₂.ι.map ((coreflectorAdjunction P₂.ι).homEquiv ((P₁.ιOfLE h).obj
          ((coreflector P₁.ι).obj X)) X ((coreflectorAdjunction P₁.ι).counit.app X))
        naturality := (coreflectionNatTransOfLE h).naturality } :=
  rfl

/-- Component at $X$ of `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`. -/
@[simp, grind =]
theorem coreflectionNatTransOfLE_app {P₁ P₂ : ObjectProperty C}
    [Coreflective P₁.ι] [Coreflective P₂.ι] (h : P₁ ≤ P₂) (X : C) :
    (coreflectionNatTransOfLE h).app X =
      P₂.ι.map ((coreflectorAdjunction P₂.ι).homEquiv ((P₁.ιOfLE h).obj
        ((coreflector P₁.ι).obj X)) X ((coreflectorAdjunction P₁.ι).counit.app X)) :=
  rfl

end ObjectProperty

/-- There exists a nontrivial small category with endofunctors $L, F$ and a natural transformation
$\eta : L \circ F \Rightarrow \mathbf{1}$ admitting an $(F, \eta)$-colocal object. -/
theorem Functor.exists_nontrivial_isColocalObj :
    ∃ (C : Type) (_ : Nontrivial C) (_ : SmallCategory C) (L : C ⥤ C) (F : C ⥤ C)
      (η : F ⋙ L ⟶ 𝟭 C) (X : C), Functor.IsColocalObj L F η X :=
  ⟨Fin 2, inferInstance, inferInstance, 𝟭 (Fin 2),
    Monotone.functor (fun _ _ _ ↦ le_refl (0 : Fin 2)),
    { app := fun b ↦ homOfLE (Fin.zero_le b) }, 0, by
    rw [Functor.isColocalObj_iff]
    exact ⟨𝟙 0, rfl, rfl⟩⟩

/-- There exists a nontrivial small category with endofunctors $L, F$, a natural transformation
$\eta : L \circ F \Rightarrow \mathbf{1}$, and an object that is not $(F, \eta)$-colocal. -/
theorem Functor.exists_nontrivial_not_isColocalObj :
    ∃ (C : Type) (_ : Nontrivial C) (_ : SmallCategory C) (L : C ⥤ C) (F : C ⥤ C)
      (η : F ⋙ L ⟶ 𝟭 C) (Y : C), ¬ Functor.IsColocalObj L F η Y := by
  refine ⟨Fin 2, inferInstance, inferInstance, 𝟭 (Fin 2),
    Monotone.functor (fun _ _ _ ↦ le_refl (0 : Fin 2)),
    { app := fun b ↦ homOfLE (Fin.zero_le b) }, 1, ?_⟩
  rw [Functor.isColocalObj_iff]
  rintro ⟨inv, -, -⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom inv)

/-- There exists a nontrivial small category with an endofunctor $F$ admitting an $F$-colocal
equivalence between distinct objects. -/
theorem exists_nontrivial_isColocalEquiv :
    ∃ (C : Type) (_ : Nontrivial C) (_ : SmallCategory C) (F : C ⥤ C) (X Y : C) (_ : X ≠ Y)
      (f : X ⟶ Y), IsColocalEquiv F f := by
  refine ⟨Fin 2, inferInstance, inferInstance,
    Monotone.functor (fun _ _ _ ↦ le_refl (0 : Fin 2)), 0, 1, by decide,
    homOfLE (by decide : (0 : Fin 2) ≤ 1), ?_⟩
  rw [isColocalEquiv_iff]
  exact ⟨𝟙 0, rfl, rfl⟩

/-- There exists a nontrivial small category with an endofunctor $F$ and a morphism that is not an
$F$-colocal equivalence. -/
theorem exists_nontrivial_not_isColocalEquiv :
    ∃ (C : Type) (_ : Nontrivial C) (_ : SmallCategory C) (F : C ⥤ C) (X Y : C) (f : X ⟶ Y),
      ¬ IsColocalEquiv F f := by
  refine ⟨Fin 2, inferInstance, inferInstance, 𝟭 (Fin 2), 0, 1,
    homOfLE (by decide : (0 : Fin 2) ≤ 1), ?_⟩
  rw [isColocalEquiv_iff]
  rintro ⟨inv, -, -⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom inv)

end CategoryTheory

end CoreflectionColocal

section GroupSocle

namespace Subgroup

universe u v

variable (A : Type u) [Group A] (H : Type v) [Group H]

/-- Given groups $A$ and $H$, the $A$-socle $S_A H$ is the subgroup of $H$ generated by the images
of all group homomorphisms $f : A \to^* H$. -/
def groupSocle : Subgroup H :=
  ⨆ (f : A →* H), f.range

/-- Definitional unfolding of `Subgroup.groupSocle` as the supremum of homomorphism ranges. -/
theorem groupSocle_def : groupSocle A H = ⨆ (f : A →* H), f.range := rfl

/-- The range of any group homomorphism $f : A \to^* H$ is contained in $S_A H$
(`Subgroup.groupSocle`). -/
theorem le_groupSocle (f : A →* H) : f.range ≤ groupSocle A H :=
  le_iSup (fun g : A →* H ↦ g.range) f

/-- For any group homomorphism $f : A \to^* H$ and $a : A$, $f(a)$ belongs to $S_A H$
(`Subgroup.groupSocle`). -/
theorem apply_mem_groupSocle (f : A →* H) (a : A) : f a ∈ groupSocle A H :=
  le_groupSocle A H f ⟨a, rfl⟩

/-- The $A$-socle $S_A H$ (`Subgroup.groupSocle`) is contained in $K$ if and only if the range of
every $f : A \to^* H$ is contained in $K$. -/
theorem groupSocle_le_iff {K : Subgroup H} :
    groupSocle A H ≤ K ↔ ∀ (f : A →* H), f.range ≤ K :=
  iSup_le_iff

/-- The $A$-socle $S_A H$ is a normal subgroup of $H$, since conjugation in $H$ permutes the
homomorphisms $A \to^* H$. -/
instance instNormalGroupSocle : (groupSocle A H).Normal := by
  rw [groupSocle_def]
  refine ⟨fun x hx g ↦ ?_⟩
  induction hx using Subgroup.iSup_induction' with
  | hp f x hx =>
    rcases hx with ⟨a, rfl⟩
    exact Subgroup.mem_iSup_of_mem ((MulAut.conj g).toMonoidHom.comp f) ⟨a, rfl⟩
  | h1 => simp
  | hmul x y _ _ ihx ihy =>
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by simp [mul_assoc]
    rw [heq]
    exact Subgroup.mul_mem _ ihx ihy

/-- Every homomorphism $f : A \to^* H$ factors canonically through the $A$-socle $S_A H$. -/
def toGroupSocle (f : A →* H) : A →* groupSocle A H :=
  f.codRestrict (groupSocle A H) (apply_mem_groupSocle A H f)

/-- Definitional unfolding of `Subgroup.toGroupSocle` via `MonoidHom.codRestrict`. -/
theorem toGroupSocle_def (f : A →* H) :
    toGroupSocle A H f = f.codRestrict (groupSocle A H) (apply_mem_groupSocle A H f) :=
  rfl

/-- Evaluating `Subgroup.toGroupSocle` at $a \in A$ coerces in $H$ to $f(a)$. -/
@[simp, grind =]
theorem coe_toGroupSocle_apply (f : A →* H) (a : A) : (toGroupSocle A H f a : H) = f a := rfl

/-- Composing the subgroup inclusion with `Subgroup.toGroupSocle` applied to $f$ recovers $f$. -/
@[simp, grind =]
theorem subtype_comp_toGroupSocle (f : A →* H) :
    (groupSocle A H).subtype.comp (toGroupSocle A H f) = f := by
  ext a
  rfl

/-- Applying `Subgroup.toGroupSocle` after postcomposition with the subgroup inclusion is the
identity. -/
@[simp, grind =]
theorem toGroupSocle_comp_subtype (g : A →* groupSocle A H) :
    toGroupSocle A H ((groupSocle A H).subtype.comp g) = g := by
  ext a
  rfl

/-- Postcomposition with the inclusion $S_A H \hookrightarrow H$ induces a canonical bijection
$(A \to^* S_A H) \simeq (A \to^* H)$. -/
@[simps]
def groupSocleHomEquiv : (A →* groupSocle A H) ≃ (A →* H) where
  toFun g := (groupSocle A H).subtype.comp g
  invFun f := toGroupSocle A H f
  left_inv := toGroupSocle_comp_subtype A H
  right_inv := subtype_comp_toGroupSocle A H

/-- Definitional unfolding of `Subgroup.groupSocleHomEquiv`. -/
theorem groupSocleHomEquiv_def :
    groupSocleHomEquiv A H =
      { toFun := fun g ↦ (groupSocle A H).subtype.comp g
        invFun := fun f ↦ toGroupSocle A H f
        left_inv := toGroupSocle_comp_subtype A H
        right_inv := subtype_comp_toGroupSocle A H } :=
  rfl

/-- Given groups $A$ and $H$ and a predicate $Q$ on homomorphisms $A \to^* H$, the relative
$A$-socle is the subgroup of $H$ generated by the images of all $f : A \to^* H$ with $Q(f)$. -/
def relativeGroupSocle (Q : (A →* H) → Prop) : Subgroup H :=
  ⨆ (f : A →* H) (_ : Q f), f.range

/-- Definitional unfolding of `Subgroup.relativeGroupSocle` as an indexed supremum of ranges. -/
theorem relativeGroupSocle_def (Q : (A →* H) → Prop) :
    relativeGroupSocle A H Q = ⨆ (f : A →* H) (_ : Q f), f.range :=
  rfl

/-- Any relative $A$-socle $S_{A, Q} H$ (`Subgroup.relativeGroupSocle`) is contained in $S_A H$
(`Subgroup.groupSocle`). -/
theorem relativeGroupSocle_le_groupSocle (Q : (A →* H) → Prop) :
    relativeGroupSocle A H Q ≤ groupSocle A H :=
  iSup₂_le (fun f _ ↦ le_groupSocle A H f)

/-- When $Q$ holds universally, `Subgroup.relativeGroupSocle` equals `Subgroup.groupSocle`. -/
@[simp, grind =]
theorem relativeGroupSocle_true :
    relativeGroupSocle A H (fun _ ↦ True) = groupSocle A H := by
  simp [relativeGroupSocle_def, groupSocle_def]

end Subgroup

end GroupSocle

section FamilySocle

namespace Subgroup

universe u v w

/-- Given an indexed family of groups $\mathcal{A} = (\mathcal{A}_i)_{i \in \iota}$ and a group $H$,
the family socle is the subgroup of $H$ generated by the $\mathcal{A}_i$-socles for all
$i \in \iota$. -/
def familySocle {ι : Type w} (𝒜 : ι → Type u) [∀ i, Group (𝒜 i)] (H : Type v) [Group H] :
    Subgroup H :=
  ⨆ (i : ι), groupSocle (𝒜 i) H

/-- Definitional unfolding of `Subgroup.familySocle` as the supremum of the
$\mathcal{A}_i$-socles. -/
theorem familySocle_def {ι : Type w} (𝒜 : ι → Type u) [∀ i, Group (𝒜 i)] (H : Type v) [Group H] :
    familySocle 𝒜 H = ⨆ (i : ι), groupSocle (𝒜 i) H :=
  rfl

end Subgroup

end FamilySocle

section GroupRadical

namespace Subgroup

universe u v

variable (A : Type u) [Group A] (H : Type v) [Group H]

/-- Given groups $A$ and $H$, the $A$-radical $T_A H$ is the intersection of all normal subgroups
$N \trianglelefteq H$ such that $\mathrm{Hom}(A, H / N)$ is a subsingleton. -/
def groupRadical : Subgroup H :=
  ⨅ (N : Subgroup H) (_ : N.Normal) (_ : Subsingleton (A →* H ⧸ N)), N

/-- Definitional unfolding of `Subgroup.groupRadical` as the infimum of normal subgroups with
subsingleton hom-quotient. -/
theorem groupRadical_def :
    groupRadical A H =
      ⨅ (N : Subgroup H) (_ : N.Normal) (_ : Subsingleton (A →* H ⧸ N)), N :=
  rfl

/-- The $A$-radical $T_A H$ is a normal subgroup of $H$. -/
instance instNormalGroupRadical : (groupRadical A H).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rw [groupRadical_def, Subgroup.mem_iInf] at hx ⊢
  intro N
  rw [Subgroup.mem_iInf]
  intro hN
  rw [Subgroup.mem_iInf]
  intro hsub
  exact hN.conj_mem x (by
    have hxN := hx N
    rw [Subgroup.mem_iInf] at hxN
    have hxN' := hxN hN
    rw [Subgroup.mem_iInf] at hxN'
    exact hxN' hsub) g

/-- Universal property of the $A$-radical $T_A H$: $T_A H \le N$ for every normal subgroup
$N \trianglelefteq H$ such that $\mathrm{Hom}(A, H / N)$ is a subsingleton. -/
theorem groupRadical_le_of_subsingleton (N : Subgroup H) [hN : N.Normal]
    (h : Subsingleton (A →* H ⧸ N)) : groupRadical A H ≤ N :=
  iInf_le_of_le N (iInf_le_of_le hN (iInf_le _ h))

/-- A subgroup $K \le H$ is contained in $T_A H$ if and only if $K \le N$ for every normal subgroup
$N \trianglelefteq H$ with $\mathrm{Hom}(A, H / N)$ a subsingleton. -/
theorem le_groupRadical_iff {K : Subgroup H} :
    K ≤ groupRadical A H ↔
      ∀ (N : Subgroup H) [N.Normal], Subsingleton (A →* H ⧸ N) → K ≤ N := by
  simp [groupRadical_def, le_iInf_iff]

/-- The quotient $H / T_A H$ admits only the trivial homomorphism from $A$. -/
theorem subsingleton_quotient_groupRadical :
    Subsingleton (A →* H ⧸ groupRadical A H) := by
  rw [subsingleton_iff_forall_eq 1]
  intro f
  ext a
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective (groupRadical A H) (f a)
  rw [← hh, MonoidHom.one_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rw [groupRadical_def, Subgroup.mem_iInf]
  intro N
  rw [Subgroup.mem_iInf]
  intro hN
  rw [Subgroup.mem_iInf]
  intro hsub
  have hle : groupRadical A H ≤ N := groupRadical_le_of_subsingleton A H N hsub
  let π : H ⧸ groupRadical A H →* H ⧸ N :=
    QuotientGroup.map (groupRadical A H) N (MonoidHom.id H) hle
  have hπ : π.comp f = 1 := Subsingleton.elim _ _
  have hπa : π (f a) = 1 := DFunLike.congr_fun hπ a
  rw [← hh] at hπa
  exact (QuotientGroup.eq_one_iff h).mp hπa

/-- Characterization of $T_A H$ as the least normal subgroup $K \trianglelefteq H$ whose quotient
$H / K$ has no non-trivial homomorphisms from $A$. -/
theorem eq_groupRadical_iff (K : Subgroup H) [K.Normal] :
    K = groupRadical A H ↔
      Subsingleton (A →* H ⧸ K) ∧
        ∀ (N : Subgroup H) [N.Normal], Subsingleton (A →* H ⧸ N) → K ≤ N := by
  refine ⟨by rintro rfl; exact ⟨subsingleton_quotient_groupRadical A H,
    fun N _ hN ↦ groupRadical_le_of_subsingleton A H N hN⟩, ?_⟩
  rintro ⟨hsub, hmin⟩
  exact le_antisymm (hmin (groupRadical A H) (subsingleton_quotient_groupRadical A H))
    (groupRadical_le_of_subsingleton A H K hsub)

/-- If $N \trianglelefteq H$ is a normal subgroup with $\mathrm{Hom}(A, H / N)$ a subsingleton,
then $S_A H$ (`Subgroup.groupSocle`) is contained in $N$. -/
theorem groupSocle_le_of_subsingleton_quotient (N : Subgroup H) [N.Normal]
    (h : Subsingleton (A →* H ⧸ N)) : groupSocle A H ≤ N := by
  rw [groupSocle_le_iff]
  rintro f _ ⟨a, rfl⟩
  have hf : (QuotientGroup.mk' N).comp f = 1 := Subsingleton.elim _ _
  have hfa : QuotientGroup.mk' N (f a) = 1 := DFunLike.congr_fun hf a
  exact (QuotientGroup.eq_one_iff (f a)).mp hfa

/- The ordinal index `α : Ordinal.{v}` lives in the same universe `v` as `H : Type v` so that
limit-stage suprema `⨆ (β : Set.Iio o), ...` are small-indexed in `Subgroup H` and can be evaluated
at ordinals bounded by the subgroup cardinality of `H`. -/
/-- Auxiliary transfinite recursion bundling each stage $T^\alpha_A(H)$ of the $A$-radical chain
with a proof of its normality in $H$. -/
noncomputable def groupRadicalChainAux (α : Ordinal.{v}) : { N : Subgroup H // N.Normal } :=
  Ordinal.limitRecOn α
    ⟨groupSocle A H, inferInstance⟩
    (fun _ ih ↦
      let _ : ih.1.Normal := ih.2
      ⟨(groupSocle A (H ⧸ ih.1)).comap (QuotientGroup.mk' ih.1), inferInstance⟩)
    (fun o _ ih ↦
      ⟨⨆ (β : Set.Iio o), (ih β.1 β.2).1,
        @Subgroup.iSup_normal _ _ _ _ (fun β : Set.Iio o ↦ (ih β.1 β.2).2)⟩)

/-- Definitional unfolding of `Subgroup.groupRadicalChainAux` via `Ordinal.limitRecOn`. -/
theorem groupRadicalChainAux_def (α : Ordinal.{v}) :
    groupRadicalChainAux A H α =
      Ordinal.limitRecOn α
        ⟨groupSocle A H, inferInstance⟩
        (fun _ ih ↦
          let _ : ih.1.Normal := ih.2
          ⟨(groupSocle A (H ⧸ ih.1)).comap (QuotientGroup.mk' ih.1), inferInstance⟩)
        (fun o _ ih ↦
          ⟨⨆ (β : Set.Iio o), (ih β.1 β.2).1,
            @Subgroup.iSup_normal _ _ _ _ (fun β : Set.Iio o ↦ (ih β.1 β.2).2)⟩) :=
  rfl

/-- Given groups $A$ and $H$, the transfinite $A$-radical chain $T^\alpha_A(H)$ is defined by
$T^0_A(H) = S_A(H)$, $T^{\alpha+1}_A(H) = \pi_\alpha^{-1}(S_A(H / T^\alpha_A(H)))$, and
$T^\lambda_A(H) = \bigsqcup_{\beta < \lambda} T^\beta_A(H)$ at limit ordinals $\lambda$. -/
noncomputable def groupRadicalChain (α : Ordinal.{v}) : Subgroup H :=
  (groupRadicalChainAux A H α).1

/-- Definitional unfolding of `Subgroup.groupRadicalChain` as the underlying subgroup of
`Subgroup.groupRadicalChainAux`. -/
theorem groupRadicalChain_def (α : Ordinal.{v}) :
    groupRadicalChain A H α = (groupRadicalChainAux A H α).1 := rfl

/-- Every stage $T^\alpha_A(H)$ of the transfinite $A$-radical chain is a normal subgroup of $H$. -/
instance instNormalGroupRadicalChain (α : Ordinal.{v}) :
    (groupRadicalChain A H α).Normal :=
  (groupRadicalChainAux A H α).2

/-- The base stage $T^0_A(H)$ of the $A$-radical chain is $S_A H$ (`Subgroup.groupSocle`). -/
@[simp, grind =]
theorem groupRadicalChain_zero :
    groupRadicalChain A H 0 = groupSocle A H := by
  rw [groupRadicalChain_def, groupRadicalChainAux_def, Ordinal.limitRecOn_zero]

/-- The successor stage $T^{\alpha+1}_A(H)$ is the preimage in $H$ of $S_A(H / T^\alpha_A(H))$
(`Subgroup.groupSocle`, `Subgroup.groupRadicalChain`). -/
@[simp, grind =]
theorem groupRadicalChain_add_one (α : Ordinal.{v}) :
    groupRadicalChain A H (α + 1) =
      (groupSocle A (H ⧸ groupRadicalChain A H α)).comap
        (QuotientGroup.mk' (groupRadicalChain A H α)) := by
  rw [groupRadicalChain_def, groupRadicalChainAux_def, Ordinal.limitRecOn_add_one]
  rfl

/-- At a limit ordinal $o$, $T^o_A(H)$ is the supremum of $T^\beta_A(H)$ for $\beta < o$. -/
theorem groupRadicalChain_limit {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) :
    groupRadicalChain A H o = ⨆ (β : Set.Iio o), groupRadicalChain A H β.1 := by
  rw [groupRadicalChain_def, groupRadicalChainAux_def, Ordinal.limitRecOn_limit _ _ _ _ ho]
  rfl

end Subgroup

end GroupRadical

section ModuleSocleRadical

namespace Submodule

universe uR uA uM

variable (R : Type uR) [Ring R] (A : Type uA) [AddCommGroup A] [Module R A]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- Given a ring $R$ and $R$-modules $A$ and $M$, the $A$-socle of $M$ is the submodule of $M$
generated by the images of all $R$-linear maps $f : A \to_R M$. -/
def moduleSocle : Submodule R M :=
  ⨆ (f : A →ₗ[R] M), LinearMap.range f

/-- Definitional unfolding of `Submodule.moduleSocle` as the supremum of linear map ranges. -/
theorem moduleSocle_def : moduleSocle R A M = ⨆ (f : A →ₗ[R] M), LinearMap.range f := rfl

/-- The range of any $R$-linear map $f : A \to_R M$ is contained in $S_A M$
(`Submodule.moduleSocle`). -/
theorem le_moduleSocle (f : A →ₗ[R] M) : LinearMap.range f ≤ moduleSocle R A M :=
  le_iSup (fun g : A →ₗ[R] M ↦ LinearMap.range g) f

/-- For any $R$-linear map $f : A \to_R M$ and $a : A$, $f(a)$ belongs to $S_A M$
(`Submodule.moduleSocle`). -/
theorem apply_mem_moduleSocle (f : A →ₗ[R] M) (a : A) : f a ∈ moduleSocle R A M :=
  le_moduleSocle R A M f ⟨a, rfl⟩

/-- The $A$-socle $S_A M$ (`Submodule.moduleSocle`) is contained in $K$ if and only if the range
of every $f : A \to_R M$ is contained in $K$. -/
theorem moduleSocle_le_iff {K : Submodule R M} :
    moduleSocle R A M ≤ K ↔ ∀ (f : A →ₗ[R] M), LinearMap.range f ≤ K :=
  iSup_le_iff

/-- Given a ring $R$ and $R$-modules $A$ and $M$, the $A$-radical of $M$ is the intersection of
all submodules $K \le M$ such that $\mathrm{Hom}_R(A, M / K)$ is a subsingleton. -/
def moduleRadical : Submodule R M :=
  ⨅ (K : Submodule R M) (_ : Subsingleton (A →ₗ[R] M ⧸ K)), K

/-- Definitional unfolding of `Submodule.moduleRadical` as the infimum of submodules with
subsingleton hom-quotient. -/
theorem moduleRadical_def :
    moduleRadical R A M =
      ⨅ (K : Submodule R M) (_ : Subsingleton (A →ₗ[R] M ⧸ K)), K :=
  rfl

/-- Universal property of `Submodule.moduleRadical`: $T_A M \le K$ for every submodule $K \le M$
such that $\mathrm{Hom}_R(A, M / K)$ is a subsingleton. -/
theorem moduleRadical_le_of_subsingleton (K : Submodule R M)
    (h : Subsingleton (A →ₗ[R] M ⧸ K)) : moduleRadical R A M ≤ K :=
  iInf_le_of_le K (iInf_le _ h)

end Submodule

end ModuleSocleRadical

section ClosedGroupClasses

/- Group classes are defined as object properties on the category `GrpCat.{u}` of groups in a single
fixed universe `u`, so all group objects and indexing families in the colimit/quotient/extension
closure predicates share universe `u`. -/
universe u

open CategoryTheory

namespace CategoryTheory.ObjectProperty

/-- An object property $P$ on `GrpCat` in universe $u$ is closed under small colimits if it is
closed under arbitrary $u$-indexed free products (`Monoid.CoprodI`), group coequalizers via
`Subgroup.normalClosure` of $\{u_1(x) u_2(x)^{-1} \mid x \in X\}$ in $Y$, and quotients
$Z / \bigsqcup_i N_i$ by suprema of normal subgroup families. -/
def IsColimitClosed (P : ObjectProperty GrpCat.{u}) : Prop :=
  (∀ {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)],
    (∀ i, P (GrpCat.of (G i))) → P (GrpCat.of (Monoid.CoprodI G))) ∧
  (∀ {X Y : Type u} [Group X] [Group Y] (u₁ u₂ : X →* Y),
    P (GrpCat.of X) → P (GrpCat.of Y) →
    P (GrpCat.of (Y ⧸ Subgroup.normalClosure {y : Y | ∃ x : X, y = u₁ x * (u₂ x)⁻¹}))) ∧
  (∀ {Z : Type u} [Group Z] {ι : Type u} (N : ι → Subgroup Z) [∀ i, (N i).Normal],
    P (GrpCat.of Z) → (∀ i, P (GrpCat.of (Z ⧸ N i))) → P (GrpCat.of (Z ⧸ ⨆ i, N i)))

/-- Unfolding characterization of `CategoryTheory.ObjectProperty.IsColimitClosed`. -/
@[simp, grind =]
theorem isColimitClosed_iff (P : ObjectProperty GrpCat.{u}) :
    P.IsColimitClosed ↔
      (∀ {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)],
        (∀ i, P (GrpCat.of (G i))) → P (GrpCat.of (Monoid.CoprodI G))) ∧
      (∀ {X Y : Type u} [Group X] [Group Y] (u₁ u₂ : X →* Y),
        P (GrpCat.of X) → P (GrpCat.of Y) →
        P (GrpCat.of (Y ⧸ Subgroup.normalClosure {y : Y | ∃ x : X, y = u₁ x * (u₂ x)⁻¹}))) ∧
      (∀ {Z : Type u} [Group Z] {ι : Type u} (N : ι → Subgroup Z) [∀ i, (N i).Normal],
        P (GrpCat.of Z) → (∀ i, P (GrpCat.of (Z ⧸ N i))) → P (GrpCat.of (Z ⧸ ⨆ i, N i))) :=
  Iff.rfl

/-- An object property $P$ on `GrpCat` in universe $u$ is closed under quotients if it is
preserved along every surjective group homomorphism. -/
def IsQuotientClosed (P : ObjectProperty GrpCat.{u}) : Prop :=
  ∀ {G H : Type u} [Group G] [Group H] (f : G →* H),
    Function.Surjective f → P (GrpCat.of G) → P (GrpCat.of H)

/-- Unfolding characterization of `CategoryTheory.ObjectProperty.IsQuotientClosed`. -/
@[simp, grind =]
theorem isQuotientClosed_iff (P : ObjectProperty GrpCat.{u}) :
    P.IsQuotientClosed ↔
      ∀ {G H : Type u} [Group G] [Group H] (f : G →* H),
        Function.Surjective f → P (GrpCat.of G) → P (GrpCat.of H) :=
  Iff.rfl

/-- An object property $P$ on `GrpCat` in universe $u$ is closed under extensions if whenever $N$
is a normal subgroup of $G$ such that both $N$ and $G / N$ satisfy $P$, the group $G$ satisfies
$P$. -/
def IsExtensionClosed (P : ObjectProperty GrpCat.{u}) : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
    P (GrpCat.of N) → P (GrpCat.of (G ⧸ N)) → P (GrpCat.of G)

/-- Unfolding characterization of `CategoryTheory.ObjectProperty.IsExtensionClosed`. -/
@[simp, grind =]
theorem isExtensionClosed_iff (P : ObjectProperty GrpCat.{u}) :
    P.IsExtensionClosed ↔
      ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
        P (GrpCat.of N) → P (GrpCat.of (G ⧸ N)) → P (GrpCat.of G) :=
  Iff.rfl

end CategoryTheory.ObjectProperty

namespace GrpCat

variable (A : Type u) [Group A]

/-- The **cellular class** $\mathcal{C}(A)$ generated by $A$, defined as the smallest
isomorphism- and colimit-closed object property on `GrpCat` containing $A$ (`GrpCat.of`). -/
def cellularClass : ObjectProperty GrpCat.{u} :=
  sInf {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed}

/-- Definitional unfolding of `GrpCat.cellularClass` as an infimum of object properties. -/
theorem cellularClass_def :
    cellularClass A =
      sInf {P : ObjectProperty GrpCat.{u} |
        P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed} :=
  rfl

/-- The **socular class** $\mathcal{C}_q(A)$ generated by $A$, defined as the smallest
isomorphism-, colimit-, and quotient-closed object property on `GrpCat` containing $A$
(`GrpCat.of`). -/
def socularClass : ObjectProperty GrpCat.{u} :=
  sInf {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧ P.IsQuotientClosed}

/-- Definitional unfolding of `GrpCat.socularClass` as an infimum of object properties. -/
theorem socularClass_def :
    socularClass A =
      sInf {P : ObjectProperty GrpCat.{u} |
        P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧ P.IsQuotientClosed} :=
  rfl

/-- The **radical class** $\mathcal{C}_t(A)$ generated by $A$, defined as the smallest
isomorphism-, colimit-, quotient-, and extension-closed object property on `GrpCat`
containing $A$ (`GrpCat.of`). -/
def radicalClass : ObjectProperty GrpCat.{u} :=
  sInf {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧
      P.IsQuotientClosed ∧ P.IsExtensionClosed}

/-- Definitional unfolding of `GrpCat.radicalClass` as an infimum of object properties. -/
theorem radicalClass_def :
    radicalClass A =
      sInf {P : ObjectProperty GrpCat.{u} |
        P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧
          P.IsQuotientClosed ∧ P.IsExtensionClosed} :=
  rfl

/-- The **acyclic class** $\overline{\mathcal{C}(A)}$ generated by $A$, defined as the smallest
isomorphism-, colimit-, and extension-closed object property on `GrpCat` containing $A$
(`GrpCat.of`). -/
def acyclicClass : ObjectProperty GrpCat.{u} :=
  sInf {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧ P.IsExtensionClosed}

/-- Definitional unfolding of `GrpCat.acyclicClass` as an infimum of object properties. -/
theorem acyclicClass_def :
    acyclicClass A =
      sInf {P : ObjectProperty GrpCat.{u} |
        P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧ P.IsExtensionClosed} :=
  rfl

/-- A group homomorphism $c : C \to^* H$ is an **$A$-cellular cover** of $H$ if $C$ belongs to
`GrpCat.cellularClass` for $A$ and postcomposition with $c$ is bijective on homomorphisms from
every group $L$ in `GrpCat.cellularClass` for $A$. -/
def IsCellularCover {C H : Type u} [Group C] [Group H] (c : C →* H) : Prop :=
  cellularClass A (GrpCat.of C) ∧
    ∀ (L : Type u) [Group L], cellularClass A (GrpCat.of L) →
      Function.Bijective (fun g : L →* C ↦ c.comp g)

/-- Unfolding characterization of `GrpCat.IsCellularCover`. -/
@[simp, grind =]
theorem isCellularCover_iff {C H : Type u} [Group C] [Group H] (c : C →* H) :
    IsCellularCover A c ↔
      cellularClass A (GrpCat.of C) ∧
        ∀ (L : Type u) [Group L], cellularClass A (GrpCat.of L) →
          Function.Bijective (fun g : L →* C ↦ c.comp g) :=
  Iff.rfl

/-- There exist a nontrivial group $A$ and a non-identity, non-trivial homomorphism $c : A \to^* A$
that is an $A$-cellular cover. -/
theorem IsCellularCover.exists_nontrivial :
    ∃ (A : Type) (_ : Group A) (_ : Nontrivial A) (c : A →* A)
      (_ : c ≠ 1) (_ : c ≠ MonoidHom.id A), IsCellularCover A c := by
  let A := Multiplicative ℤ
  let e : A ≃* A := MulEquiv.inv A
  have hmem {S : Set (ObjectProperty GrpCat.{0})} {X : GrpCat.{0}} :
      sInf S X ↔ ∀ P ∈ S, P X := by simp
  refine ⟨A, inferInstance, inferInstance, e.toMonoidHom, ?_, ?_,
    hmem.2 fun _ hP ↦ hP.1, fun L _ _ ↦ ⟨fun g₁ g₂ h ↦ ?_, fun f ↦ ?_⟩⟩
  · intro heq
    have h1 := DFunLike.congr_fun heq (Multiplicative.ofAdd (1 : ℤ))
    have h2 : (-1 : ℤ) = 0 := Multiplicative.ofAdd.injective h1
    omega
  · intro heq
    have h1 := DFunLike.congr_fun heq (Multiplicative.ofAdd (1 : ℤ))
    have h2 : (-1 : ℤ) = 1 := Multiplicative.ofAdd.injective h1
    omega
  · ext x
    exact e.injective (DFunLike.congr_fun h x)
  · refine ⟨e.symm.toMonoidHom.comp f, ?_⟩
    ext x
    exact e.apply_symm_apply (f x)

/-- There exist a nontrivial group $A$ and a homomorphism $c : A \to^* A$ that is not an
$A$-cellular cover. -/
theorem IsCellularCover.exists_nontrivial_not :
    ∃ (A : Type) (_ : Group A) (_ : Nontrivial A) (c : A →* A),
      ¬ IsCellularCover A c := by
  let A := Multiplicative ℤ
  have hmem {S : Set (ObjectProperty GrpCat.{0})} {X : GrpCat.{0}} :
      sInf S X ↔ ∀ P ∈ S, P X := by simp
  refine ⟨A, inferInstance, inferInstance, 1, fun h ↦ ?_⟩
  have hbij := h.2 A (hmem.2 fun _ hP ↦ hP.1)
  have heq : (1 : A →* A).comp (MonoidHom.id A) = (1 : A →* A).comp (1 : A →* A) := rfl
  have hid_eq_one : MonoidHom.id A = 1 := hbij.1 heq
  have h1 := DFunLike.congr_fun hid_eq_one (Multiplicative.ofAdd (1 : ℤ))
  have h2 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h1
  omega

end GrpCat

namespace CategoryTheory.ObjectProperty

/-- There exists a colimit-closed object property on small groups (`GrpCat`) containing a
nontrivial group. -/
theorem exists_nontrivial_isColimitClosed :
    ∃ (P : ObjectProperty GrpCat.{0}) (A : Type) (_ : Group A) (_ : Nontrivial A)
      (_ : P (GrpCat.of A)), P.IsColimitClosed := by
  have hmem {S : Set (ObjectProperty GrpCat.{0})} {X : GrpCat.{0}} :
      sInf S X ↔ ∀ P ∈ S, P X := by simp
  refine ⟨GrpCat.cellularClass (Multiplicative ℤ), Multiplicative ℤ,
    inferInstance, inferInstance, hmem.2 fun _ hP ↦ hP.1, ?_, ?_, ?_⟩
  · intro ι G _ hG
    exact hmem.2 fun P hP ↦ hP.2.2.1 G fun i ↦ hmem.1 (hG i) P hP
  · intro X Y _ _ u₁ u₂ hX hY
    exact hmem.2 fun P hP ↦ hP.2.2.2.1 u₁ u₂ (hmem.1 hX P hP) (hmem.1 hY P hP)
  · intro Z _ ι N _ hZ hN
    exact hmem.2 fun P hP ↦ hP.2.2.2.2 N (hmem.1 hZ P hP) fun i ↦ hmem.1 (hN i) P hP

/-- There exists an object property on small groups (`GrpCat`) that is not colimit-closed. -/
theorem exists_nontrivial_not_isColimitClosed :
    ∃ (P : ObjectProperty GrpCat.{0}), ¬ P.IsColimitClosed := by
  refine ⟨fun X ↦ Nontrivial X, fun h ↦ ?_⟩
  let G := Multiplicative ℤ
  have hG : Nontrivial (GrpCat.of G) := inferInstanceAs (Nontrivial G)
  obtain ⟨q₁, q₂, hne⟩ := h.2.1 (MonoidHom.id G) (1 : G →* G) hG hG
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
  have hmem (x : G) : QuotientGroup.mk'
      (Subgroup.normalClosure
        {y : G | ∃ z : G, y = MonoidHom.id G z * ((1 : G →* G) z)⁻¹}) x = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨x, by simp⟩
  exact hne ((hmem x₁).trans (hmem x₂).symm)

/-- There exists a quotient-closed object property on small groups (`GrpCat`) containing a
nontrivial group. -/
theorem exists_nontrivial_isQuotientClosed :
    ∃ (P : ObjectProperty GrpCat.{0}) (A : Type) (_ : Group A) (_ : Nontrivial A)
      (_ : P (GrpCat.of A)), P.IsQuotientClosed := by
  have hmem {S : Set (ObjectProperty GrpCat.{0})} {X : GrpCat.{0}} :
      sInf S X ↔ ∀ P ∈ S, P X := by simp
  refine ⟨GrpCat.socularClass (Multiplicative ℤ), Multiplicative ℤ,
    inferInstance, inferInstance, hmem.2 fun _ hP ↦ hP.1, ?_⟩
  intro G H _ _ f hf hG
  exact hmem.2 fun P hP ↦ hP.2.2.2 f hf (hmem.1 hG P hP)

/-- There exists an object property on small groups (`GrpCat`) that is not quotient-closed. -/
theorem exists_nontrivial_not_isQuotientClosed :
    ∃ (P : ObjectProperty GrpCat.{0}), ¬ P.IsQuotientClosed := by
  refine ⟨fun X ↦ Nontrivial X, fun h ↦ ?_⟩
  let G := Multiplicative ℤ
  have hG : Nontrivial (GrpCat.of G) := inferInstanceAs (Nontrivial G)
  have htop : Nontrivial (GrpCat.of (G ⧸ (⊤ : Subgroup G))) :=
    h (QuotientGroup.mk' (⊤ : Subgroup G)) (QuotientGroup.mk'_surjective ⊤) hG
  obtain ⟨q₁, q₂, hne⟩ := htop
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
  have h1 (x : G) : QuotientGroup.mk' (⊤ : Subgroup G) x = 1 :=
    (QuotientGroup.eq_one_iff x).2 (Subgroup.mem_top x)
  exact hne ((h1 x₁).trans (h1 x₂).symm)

/-- There exists an extension-closed object property on small groups (`GrpCat`) containing a
nontrivial group. -/
theorem exists_nontrivial_isExtensionClosed :
    ∃ (P : ObjectProperty GrpCat.{0}) (A : Type) (_ : Group A) (_ : Nontrivial A)
      (_ : P (GrpCat.of A)), P.IsExtensionClosed := by
  have hmem {S : Set (ObjectProperty GrpCat.{0})} {X : GrpCat.{0}} :
      sInf S X ↔ ∀ P ∈ S, P X := by simp
  refine ⟨GrpCat.radicalClass (Multiplicative ℤ), Multiplicative ℤ,
    inferInstance, inferInstance, hmem.2 fun _ hP ↦ hP.1, ?_⟩
  intro G _ N _ hN hQ
  exact hmem.2 fun P hP ↦ hP.2.2.2.2 N (hmem.1 hN P hP) (hmem.1 hQ P hP)

/-- There exists an object property on small groups (`GrpCat`) that is not extension-closed. -/
theorem exists_nontrivial_not_isExtensionClosed :
    ∃ (P : ObjectProperty GrpCat.{0}), ¬ P.IsExtensionClosed := by
  let P : ObjectProperty GrpCat.{0} := fun X ↦ ∀ x y z : X, x = y ∨ x = z ∨ y = z
  refine ⟨P, fun h ↦ ?_⟩
  let Z2 := Equiv.Perm (Fin 2)
  have hne2 : ∀ a b c : Fin 2, b ≠ a → c ≠ a → b = c := by decide
  have hZ2_inj : Function.Injective (fun g : Z2 ↦ g 0) := by
    intro g₁ g₂ (heq : g₁ 0 = g₂ 0)
    ext ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact congrArg Fin.val heq
    | 1, _ =>
      have h₁ : g₁ 1 ≠ g₂ 0 := heq ▸ fun h' ↦ (by decide : (1 : Fin 2) ≠ 0) (g₁.injective h')
      have h₂ : g₂ 1 ≠ g₂ 0 := fun h' ↦ (by decide : (1 : Fin 2) ≠ 0) (g₂.injective h')
      exact congrArg Fin.val (hne2 (g₂ 0) (g₁ 1) (g₂ 1) h₁ h₂)
    | n + 2, hn => omega
  have hFin2 : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  have hZ2 (x y z : Z2) : x = y ∨ x = z ∨ y = z :=
    (hFin2 (x 0) (y 0) (z 0)).imp (fun h1 ↦ hZ2_inj h1)
      (Or.imp (fun h2 ↦ hZ2_inj h2) (fun h3 ↦ hZ2_inj h3))
  let fst : Z2 × Z2 →* Z2 := MonoidHom.fst Z2 Z2
  have hN : P (GrpCat.of fst.ker) := fun x y z ↦
    (hZ2 x.1.2 y.1.2 z.1.2).imp (fun h1 ↦ Subtype.ext (Prod.ext (x.2.trans y.2.symm) h1))
      (Or.imp (fun h2 ↦ Subtype.ext (Prod.ext (x.2.trans z.2.symm) h2))
        (fun h3 ↦ Subtype.ext (Prod.ext (y.2.trans z.2.symm) h3)))
  let e : (Z2 × Z2) ⧸ fst.ker ≃* Z2 :=
    QuotientGroup.quotientKerEquivOfSurjective fst (fun a ↦ ⟨(a, 1), rfl⟩)
  have hQ : P (GrpCat.of ((Z2 × Z2) ⧸ fst.ker)) := fun x y z ↦
    (hZ2 (e x) (e y) (e z)).imp (fun h1 ↦ e.injective h1)
      (Or.imp (fun h2 ↦ e.injective h2) (fun h3 ↦ e.injective h3))
  obtain ⟨u, hu⟩ := exists_ne (1 : Z2)
  rcases h fst.ker hN hQ (1, 1) (1, u) (u, 1) with h12 | h13 | h23
  · exact hu (Prod.ext_iff.1 h12).2.symm
  · exact hu (Prod.ext_iff.1 h13).1.symm
  · exact hu (Prod.ext_iff.1 h23).2

end CategoryTheory.ObjectProperty

end ClosedGroupClasses
