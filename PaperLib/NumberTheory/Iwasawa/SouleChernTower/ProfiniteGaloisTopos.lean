/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.CategoryTheory.Galois.ContAction

import Mathlib.CategoryTheory.Limits.FinallySmall

/-!
# Profinite and $H$-Equivariant Galois Sites, Conservative Points, and Monoidal Module Sheaves

Following A. Grothendieck (SGA 4, Exposés IV & VIII), J. S. Milne (*Étale Cohomology*, Ch. II, §1),
and C. Soulé (*Invent. Math.* **55** (1979), 251–295, §I.3), this module establishes unconditionally
(ZERO uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `import all`):

1. **The Profinite Galois Site (`galoisTopology G`) and $H$-Equivariant Galois Site
   (`EquivGaloisSite H G`, `equivGaloisTopology H G`)**:
   equips `ContAction FintypeCat.{u} G` with the jointly surjective Grothendieck topology
   `galoisTopology G`, constructs the $H$-equivariant action site `EquivGaloisSite H G` for any
   discrete group `H`, proves the equivariant sheaf equivalence theorem
   (`isSheaf_equivGaloisTopology_iff`, `isSheaf_equivGaloisTopology_iff_cat`), establishes
   `u`-essential smallness (giving `HasSheafify` and `HasExt.{u}`), constructs finite-quotient
   coset objects `galoisCosetObj G U`, and proves that the single points `galoisPoint G` and
   `equivGaloisPoint H G` are conservative (`HasEnoughPoints.{u}`).
2. **Symmetric Monoidal `Λ`-Linear Structure on Equivariant Galois Module Sheaves**:
   equips `Sheaf (galoisTopology G) (ModuleCat.{u} Λ)` and
   `Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)` with `MonoidalCategory`, `SymmetricCategory`,
   `MonoidalPreadditive`, and `MonoidalLinear Λ` instances.
3. **Equivariant Functoriality**:
   lifts discrete group homomorphisms `φ : H₁ →* H₂` and continuous homomorphisms
   `resG : G₂ →ₜ* G₁` to continuous site functors `restrictEquivGaloisLeft φ`,
   `contActionPullback resG`, and `restrictEquivGaloisRight resG`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open Opposite FintypeCatDiscrete

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos

universe u v w

/-! ### 1. The Profinite Galois Site and $H$-Equivariant Galois Site -/

section GaloisSite

variable (G : Type u) [Group G] [TopologicalSpace G]

lemma exists_openSubgroup_trivialOnSet [IsTopologicalGroup G]
    (X : ContAction FintypeCat.{u} G) :
    ∃ U : OpenSubgroup G, Action.trivialOnSet FintypeCat.{u} U X.obj := by
  have hX : (⨆ U : OpenSubgroup G, Action.trivialOnSet FintypeCat.{u} U) X.obj := by
    have heq := Action.isContinuous_eq_iSup.{u} (G := G)
    exact (congrFun heq X.obj).mp X.property
  simpa only [ObjectProperty.prop_iSup_iff] using hX

/-- Explicit fiber product of `f : Y ⟶ X` and `g : Z ⟶ X` in `ContAction FintypeCat.{u} G`
(`\label{def:sct-pgt-site}`). -/
@[expose] def galoisFiberProd [IsTopologicalGroup G] {X Y Z : ContAction FintypeCat.{u} G}
    (f : Y ⟶ X) (g : Z ⟶ X) : ContAction FintypeCat.{u} G := by
  let P : Type u := {p : Y.obj.V × Z.obj.V // f.hom.hom p.1 = g.hom.hom p.2}
  have : Fintype P := Fintype.ofFinite P
  let : MulAction G P :=
    { smul := fun γ p ↦ ⟨(γ • p.1.1, γ • p.1.2), by
        have hf : f.hom.hom (γ • p.1.1) = γ • f.hom.hom p.1.1 :=
          ConcreteCategory.congr_hom (f.hom.comm γ) p.1.1
        have hg : g.hom.hom (γ • p.1.2) = γ • g.hom.hom p.1.2 :=
          ConcreteCategory.congr_hom (g.hom.comm γ) p.1.2
        rw [hf, hg, p.2]⟩
      one_smul := fun p ↦ Subtype.ext (Prod.ext (one_smul G p.1.1) (one_smul G p.1.2))
      mul_smul := fun γ₁ γ₂ p ↦ Subtype.ext
        (Prod.ext (mul_smul γ₁ γ₂ p.1.1) (mul_smul γ₁ γ₂ p.1.2)) }
  let A : Action FintypeCat.{u} G := Action.FintypeCat.ofMulAction G (FintypeCat.of P)
  have hcont : Action.isContinuous FintypeCat.{u} G A := by
    obtain ⟨UY, hUY⟩ := exists_openSubgroup_trivialOnSet G Y
    obtain ⟨UZ, hUZ⟩ := exists_openSubgroup_trivialOnSet G Z
    refine Action.trivialOnSet_le_isContinuous (UY ⊓ UZ) A fun γ hγ ↦ ?_
    ext ⟨⟨y, z⟩, _⟩
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (congrArg End.asHom (hUY γ hγ.1)) y
    · exact ConcreteCategory.congr_hom (congrArg End.asHom (hUZ γ hγ.2)) z
  exact ⟨A, hcont⟩

/-- First projection from `galoisFiberProd G f g` (`\label{def:sct-pgt-site}`). -/
@[expose] def galoisFiberProdFst [IsTopologicalGroup G] {X Y Z : ContAction FintypeCat.{u} G}
    (f : Y ⟶ X) (g : Z ⟶ X) : galoisFiberProd G f g ⟶ Y :=
  ObjectProperty.homMk ⟨FintypeCat.homMk (fun p ↦ p.1.1), fun _ ↦ rfl⟩

/-- Second projection from `galoisFiberProd G f g` (`\label{def:sct-pgt-site}`). -/
@[expose] def galoisFiberProdSnd [IsTopologicalGroup G] {X Y Z : ContAction FintypeCat.{u} G}
    (f : Y ⟶ X) (g : Z ⟶ X) : galoisFiberProd G f g ⟶ Z :=
  ObjectProperty.homMk ⟨FintypeCat.homMk (fun p ↦ p.1.2), fun _ ↦ rfl⟩

lemma galoisFiberProd_condition [IsTopologicalGroup G] {X Y Z : ContAction FintypeCat.{u} G}
    (f : Y ⟶ X) (g : Z ⟶ X) :
    galoisFiberProdFst G f g ≫ f = galoisFiberProdSnd G f g ≫ g := by
  apply ObjectProperty.hom_ext
  ext p
  exact p.2

/-- The **jointly surjective (canonical) Grothendieck topology** on `ContAction FintypeCat.{u} G`
(`\label{def:sct-pgt-site}`). -/
def galoisTopology [IsTopologicalGroup G] : GrothendieckTopology (ContAction FintypeCat.{u} G) where
  sieves X := {S | ∀ x : X.obj.V, ∃ (Y : ContAction FintypeCat.{u} G) (f : Y ⟶ X) (y : Y.obj.V),
    S f ∧ f.hom.hom y = x}
  top_mem' X x := ⟨X, 𝟙 X, x, trivial, rfl⟩
  pullback_stable' X Y S f hS y := by
    obtain ⟨Z, g, z, hg, hgz⟩ := hS (f.hom.hom y)
    refine ⟨galoisFiberProd G f g, galoisFiberProdFst G f g, ⟨(y, z), hgz.symm⟩, ?_, rfl⟩
    change S (galoisFiberProdFst G f g ≫ f)
    rw [galoisFiberProd_condition]
    exact S.downward_closed hg (galoisFiberProdSnd G f g)
  transitive' X S hS R hR x := by
    obtain ⟨Y, f, y, hf, hfy⟩ := hS x
    obtain ⟨Z, g, z, hg, hgz⟩ := hR hf y
    refine ⟨Z, g ≫ f, z, hg, ?_⟩
    change f.hom.hom (g.hom.hom z) = x
    rw [hgz, hfy]

lemma mem_galoisTopology_iff [IsTopologicalGroup G] {X : ContAction FintypeCat.{u} G}
    (S : Sieve X) :
    S ∈ galoisTopology G X ↔
      ∀ x : X.obj.V, ∃ (Y : ContAction FintypeCat.{u} G) (f : Y ⟶ X) (y : Y.obj.V),
        S f ∧ f.hom.hom y = x := Iff.rfl

/-- `ContAction FintypeCat.{u} G` is `u`-essentially small (`\label{lem:sct-pgt-small}`). -/
instance essentiallySmall_contAction [IsTopologicalGroup G] :
    EssentiallySmall.{u} (ContAction FintypeCat.{u} G) := by
  classical
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let pt : ContAction FintypeCat.{u} G :=
    ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
      Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩
  let I : Type u := Σ n : ℕ, G →* Equiv.Perm (ULift.{u} (Fin n))
  let toObj : I → Skeleton (ContAction FintypeCat.{u} G) := fun ⟨n, ρ⟩ ↦
    let : MulAction G (ULift.{u} (Fin n)) := MulAction.compHom _ ρ
    let A : Action FintypeCat.{u} G := Action.FintypeCat.ofMulAction G
      (FintypeCat.of (ULift.{u} (Fin n)))
    if h : Action.isContinuous FintypeCat.{u} G A then
      Quotient.mk'' ⟨A, h⟩
    else
      Quotient.mk'' pt
  have hsurj : Function.Surjective toObj := fun s ↦ by
    induction s using Quotient.inductionOn with
    | h X =>
      let _ : Fintype X.obj.V := Fintype.ofFinite _
      let n : ℕ := Fintype.card X.obj.V
      let e : X.obj.V ≃ ULift.{u} (Fin n) := (Fintype.equivFin X.obj.V).trans Equiv.ulift.symm
      let ρ : G →* Equiv.Perm (ULift.{u} (Fin n)) :=
        { toFun := fun g ↦
            { toFun := fun y ↦ e (g • e.symm y)
              invFun := fun y ↦ e (g⁻¹ • e.symm y)
              left_inv := fun y ↦ by simp
              right_inv := fun y ↦ by simp }
          map_one' := by ext y; simp
          map_mul' := fun g₁ g₂ ↦ by ext y; simp [mul_smul] }
      let _ : MulAction G (ULift.{u} (Fin n)) := MulAction.compHom _ ρ
      let A : Action FintypeCat.{u} G := Action.FintypeCat.ofMulAction G
        (FintypeCat.of (ULift.{u} (Fin n)))
      let isoA : A ≅ X.obj :=
        { hom := ⟨FintypeCat.homMk e.symm, fun g ↦ by
            ext y
            change e.symm (e (g • e.symm y)) = g • e.symm y
            exact e.symm_apply_apply _⟩
          inv := ⟨FintypeCat.homMk e, fun g ↦ by
            ext x
            change e (g • x) = e (g • e.symm (e x))
            rw [e.symm_apply_apply]⟩
          hom_inv_id := by ext y; exact e.apply_symm_apply y
          inv_hom_id := by ext x; exact e.symm_apply_apply x }
      have hcont : Action.isContinuous FintypeCat.{u} G A :=
        (Action.isContinuous FintypeCat.{u} G).prop_of_iso isoA.symm X.property
      refine ⟨⟨n, ρ⟩, ?_⟩
      change (if h : Action.isContinuous FintypeCat.{u} G A then
        Quotient.mk'' (⟨A, h⟩ : ContAction FintypeCat.{u} G) else Quotient.mk'' pt) =
        Quotient.mk'' X
      rw [dite_eq_left_of_eq_true (eq_true hcont)]
      exact Quotient.sound ⟨ObjectProperty.isoMk _ isoA⟩
  exact small_of_surjective hsurj

lemma initiallySmall_elements_of_essentiallySmall {C : Type*} [Category.{u} C]
    [EssentiallySmall.{u} C] (F : C ⥤ Type u) : InitiallySmall.{u} F.Elements := by
  have : EssentiallySmall.{u} F.Elements := by
    rw [essentiallySmall_iff]
    refine ⟨?_, inferInstance⟩
    let I : Type u := Σ c : SmallModel.{u} C, F.obj ((equivSmallModel.{u} C).inverse.obj c)
    let toSkel : I → Skeleton F.Elements := fun ⟨c, x⟩ ↦
      Quotient.mk'' (F.elementsMk ((equivSmallModel.{u} C).inverse.obj c) x)
    have hsurj : Function.Surjective toSkel := fun s ↦ by
      induction s using Quotient.inductionOn with
      | h a =>
        let c := (equivSmallModel.{u} C).functor.obj a.1
        let e : a.1 ≅ (equivSmallModel.{u} C).inverse.obj c :=
          (equivSmallModel.{u} C).unitIso.app a.1
        refine ⟨⟨c, F.map e.hom a.2⟩, Quotient.sound ⟨?_⟩⟩
        exact
          { hom := Functor.Elements.homMk (x := F.elementsMk _ (F.map e.hom a.2)) (y := a) e.inv
              (by
                change (F.map e.hom ≫ F.map e.inv) a.2 = a.2
                rw [← F.map_comp, e.hom_inv_id, F.map_id]; rfl)
            inv := Functor.Elements.homMk (x := a) (y := F.elementsMk _ (F.map e.hom a.2)) e.hom rfl
            hom_inv_id := by ext; exact e.inv_hom_id
            inv_hom_id := by ext; exact e.hom_inv_id }
    exact small_of_surjective hsurj
  exact initiallySmall_of_essentiallySmall F.Elements

/-- The canonical fiber point of `(ContAction FintypeCat.{u} G, galoisTopology G)`
(`\label{def:sct-pgt-point}`). -/
def galoisPoint [IsTopologicalGroup G] : GrothendieckTopology.Point.{u} (galoisTopology G) :=
  let F : ContAction FintypeCat.{u} G ⥤ Type u :=
    { obj := fun X ↦ X.obj.V
      map := fun f ↦ TypeCat.ofHom (fun x ↦ f.hom.hom x)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  have hco : IsCofiltered F.Elements :=
    { toIsCofilteredOrEmpty :=
        { cone_objs := fun a b ↦ by
            let pt : ContAction FintypeCat.{u} G :=
              ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
                Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩
            let p₁ : a.1 ⟶ pt := ObjectProperty.homMk
              ⟨FintypeCat.homMk (fun _ ↦ PUnit.unit), fun _ ↦ rfl⟩
            let p₂ : b.1 ⟶ pt := ObjectProperty.homMk
              ⟨FintypeCat.homMk (fun _ ↦ PUnit.unit), fun _ ↦ rfl⟩
            let c : F.Elements := F.elementsMk (galoisFiberProd G p₁ p₂) ⟨(a.2, b.2), rfl⟩
            exact ⟨c, Functor.Elements.homMk (x := c) (y := a) (galoisFiberProdFst G p₁ p₂) rfl,
              Functor.Elements.homMk (x := c) (y := b) (galoisFiberProdSnd G p₁ p₂) rfl, trivial⟩
          cone_maps := fun {a b} f g ↦ by
            let E : Type u := {x : a.1.obj.V // f.hom.hom.hom x = g.hom.hom.hom x}
            let _ : Fintype E := Fintype.ofFinite E
            let _ : MulAction G E :=
              { smul := fun γ x ↦ ⟨γ • x.1, by
                  have hf : f.hom.hom.hom (γ • x.1) = γ • f.hom.hom.hom x.1 :=
                    ConcreteCategory.congr_hom (f.hom.hom.comm γ) x.1
                  have hg : g.hom.hom.hom (γ • x.1) = γ • g.hom.hom.hom x.1 :=
                    ConcreteCategory.congr_hom (g.hom.hom.comm γ) x.1
                  rw [hf, hg, x.2]⟩
                one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
                mul_smul := fun γ₁ γ₂ x ↦ Subtype.ext (mul_smul γ₁ γ₂ x.1) }
            let A : Action FintypeCat.{u} G := Action.FintypeCat.ofMulAction G (FintypeCat.of E)
            let incl : A ⟶ a.1.obj := ⟨FintypeCat.homMk Subtype.val, fun _ ↦ rfl⟩
            have : Mono incl := ConcreteCategory.mono_of_injective _ Subtype.val_injective
            have hcont : Action.isContinuous FintypeCat.{u} G A :=
              (Action.isContinuous FintypeCat.{u} G).prop_of_mono incl a.1.property
            let c : F.Elements := F.elementsMk ⟨A, hcont⟩ ⟨a.2, f.map_val.trans g.map_val.symm⟩
            let i : c ⟶ a := Functor.Elements.homMk (x := c) (y := a) (ObjectProperty.homMk incl)
              rfl
            refine ⟨c, i, ?_⟩
            ext : 1
            apply ObjectProperty.hom_ext
            ext x
            exact x.2 }
      nonempty := by
        let pt : ContAction FintypeCat.{u} G :=
          ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
            Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩
        exact ⟨F.elementsMk pt PUnit.unit⟩ }
  { fiber := F
    isCofiltered := hco
    initiallySmall := initiallySmall_elements_of_essentiallySmall F
    jointly_surjective := fun {X} R hR x ↦ by
      obtain ⟨Y, f, y, hf, hfy⟩ := hR x
      exact ⟨Y, f, hf, y, hfy⟩ }

end GaloisSite

/-- Objects of the $H$-equivariant profinite Galois site (`\label{def:sct-pgt-equiv-site}`):
finite continuous `G`-sets `T : ContAction FintypeCat.{u} G`. -/
@[ext]
structure EquivGaloisSite (H : Type u) [Group H] (G : Type u) [Group G] [TopologicalSpace G] where
  /-- Underlying finite continuous `G`-set. -/
  toAction : ContAction FintypeCat.{u} G

section EquivGaloisSiteBasic

variable (H : Type u) [Group H]
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Morphisms in `EquivGaloisSite H G` (`\label{def:sct-pgt-equiv-site}`): pairs
`(groupElem, hom)` with `groupElem : H` and `hom : T₁.toAction ⟶ T₂.toAction`, composing via
`(h₁, f₁) ≫ (h₂, f₂) = (h₂ * h₁, f₁ ≫ f₂)` to match `EquivEtaleSite`. -/
@[ext]
structure EquivGaloisHom (T₁ T₂ : EquivGaloisSite H G) where
  /-- Group element in `H`. -/
  groupElem : H
  /-- Underlying `G`-equivariant map of finite continuous `G`-sets. -/
  hom : T₁.toAction ⟶ T₂.toAction

instance instCategoryEquivGaloisSite : Category.{u} (EquivGaloisSite H G) where
  Hom T₁ T₂ := EquivGaloisHom H G T₁ T₂
  id T := ⟨1, 𝟙 T.toAction⟩
  comp f g := ⟨g.groupElem * f.groupElem, f.hom ≫ g.hom⟩
  id_comp f := EquivGaloisHom.ext (mul_one f.groupElem) (Category.id_comp f.hom)
  comp_id f := EquivGaloisHom.ext (one_mul f.groupElem) (Category.comp_id f.hom)
  assoc f g k := EquivGaloisHom.ext (mul_assoc k.groupElem g.groupElem f.groupElem).symm
    (Category.assoc f.hom g.hom k.hom)

@[ext]
lemma EquivGaloisHom.hom_ext {T₁ T₂ : EquivGaloisSite H G} {f g : T₁ ⟶ T₂}
    (hg : f.groupElem = g.groupElem) (hf : f.hom = g.hom) : f = g :=
  EquivGaloisHom.ext hg hf

@[simp]
lemma EquivGaloisHom.id_groupElem (T : EquivGaloisSite H G) :
    (𝟙 T : T ⟶ T).groupElem = 1 := rfl

@[simp]
lemma EquivGaloisHom.id_hom (T : EquivGaloisSite H G) :
    (𝟙 T : T ⟶ T).hom = 𝟙 T.toAction := rfl

@[simp]
lemma EquivGaloisHom.comp_groupElem {T₁ T₂ T₃ : EquivGaloisSite H G} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).groupElem = g.groupElem * f.groupElem := rfl

@[simp]
lemma EquivGaloisHom.comp_hom {T₁ T₂ T₃ : EquivGaloisSite H G} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Lift a morphism `f : T₁.toAction ⟶ T₂.toAction` to `T₁ ⟶ T₂` with `groupElem = 1`
(`\label{def:sct-pgt-equiv-site}`). -/
@[expose] def ofGaloisHom {T₁ T₂ : EquivGaloisSite H G} (f : T₁.toAction ⟶ T₂.toAction) :
    T₁ ⟶ T₂ :=
  ⟨1, f⟩

/-- Canonical inclusion `ContAction FintypeCat.{u} G ⥤ EquivGaloisSite H G`
(`\label{def:sct-pgt-equiv-site}`). -/
@[expose] def forgetEquivGalois : ContAction FintypeCat.{u} G ⥤ EquivGaloisSite H G where
  obj T := ⟨T⟩
  map f := ⟨1, f⟩
  map_id _ := EquivGaloisHom.hom_ext H G rfl rfl
  map_comp _ _ := EquivGaloisHom.hom_ext H G (mul_one 1).symm rfl

/-- Pullback of a sieve on `T : EquivGaloisSite H G` to `T.toAction`
(`\label{def:sct-pgt-equiv-site}`). -/
def sieveToGalois {T : EquivGaloisSite H G} (S : Sieve T) : Sieve T.toAction where
  arrows W f := S (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := T) f)
  downward_closed := fun {W₁ W₂} {f} hf g ↦ by
    have hcomp : ofGaloisHom H G (T₁ := ⟨W₂⟩) (T₂ := T) (g ≫ f) =
        ofGaloisHom H G (T₁ := ⟨W₂⟩) (T₂ := ⟨W₁⟩) g ≫
          ofGaloisHom H G (T₁ := ⟨W₁⟩) (T₂ := T) f :=
      EquivGaloisHom.hom_ext H G (mul_one 1).symm rfl
    rw [hcomp]
    exact S.downward_closed hf _

end EquivGaloisSiteBasic

section EquivGaloisSiteTop

variable (H : Type u) [Group H]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The $H$-Equivariant Profinite Galois Grothendieck Topology**
(`\label{def:sct-pgt-equiv-site}`). -/
def equivGaloisTopology : GrothendieckTopology (EquivGaloisSite H G) where
  sieves T := {S | sieveToGalois H G S ∈ galoisTopology G T.toAction}
  top_mem' T t := ⟨T.toAction, 𝟙 T.toAction, t, trivial, rfl⟩
  pullback_stable' T₁ T₂ S f hS t := by
    obtain ⟨W, g, w, hg, hgw⟩ := hS (f.hom.hom.hom t)
    let P := galoisFiberProd G f.hom g
    let p₁ : P ⟶ T₂.toAction := galoisFiberProdFst G f.hom g
    let p₂ : (⟨P⟩ : EquivGaloisSite H G) ⟶ ⟨W⟩ := ⟨f.groupElem, galoisFiberProdSnd G f.hom g⟩
    have hcomm : ofGaloisHom H G (T₁ := ⟨P⟩) (T₂ := T₂) p₁ ≫ f =
        p₂ ≫ ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := T₁) g :=
      EquivGaloisHom.hom_ext H G
        (by change f.groupElem * 1 = 1 * f.groupElem; rw [mul_one, one_mul])
        (galoisFiberProd_condition G f.hom g)
    refine ⟨P, p₁, ⟨(t, w), hgw.symm⟩, ?_, rfl⟩
    change S (ofGaloisHom H G (T₁ := ⟨P⟩) (T₂ := T₂) p₁ ≫ f)
    rw [hcomm]
    exact S.downward_closed hg p₂
  transitive' T S hS R hR t := by
    obtain ⟨W, f, w, hf, hfw⟩ := hS t
    obtain ⟨Z, g, z, hg, hgz⟩ := hR hf w
    refine ⟨Z, g ≫ f, z, ?_, ?_⟩
    · change R (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := T) (g ≫ f))
      have hcomp : ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := T) (g ≫ f) =
          ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := ⟨W⟩) g ≫
            ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := T) f :=
        EquivGaloisHom.hom_ext H G (mul_one 1).symm rfl
      rw [hcomp]
      exact hg
    · change f.hom.hom (g.hom.hom z) = t
      rw [hgz, hfw]

lemma mem_equivGaloisTopology_iff {T : EquivGaloisSite H G} (S : Sieve T) :
    S ∈ equivGaloisTopology H G T ↔
      ∀ t : T.toAction.obj.V,
        ∃ (W : ContAction FintypeCat.{u} G) (f : W ⟶ T.toAction) (w : W.obj.V),
          S (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := T) f) ∧ f.hom.hom w = t := Iff.rfl

/-- **Equivariant Galois Sheaf Equivalence Theorem (Type-Valued)**
(`\label{thm:sct-pgt-equiv-sheaf}`): a presheaf on `EquivGaloisSite H G` is a sheaf iff its
restriction to `ContAction FintypeCat.{u} G` is a sheaf for `galoisTopology G`. -/
theorem isSheaf_equivGaloisTopology_iff (P : (EquivGaloisSite H G)ᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (equivGaloisTopology H G) P ↔
      Presieve.IsSheaf (galoisTopology G) ((forgetEquivGalois H G).op ⋙ P) := by
  constructor
  · intro hP T S hS x hx
    let R : Sieve ((forgetEquivGalois H G).obj T) :=
      Sieve.functorPushforward (forgetEquivGalois H G) S
    have hR : R ∈ equivGaloisTopology H G ((forgetEquivGalois H G).obj T) := fun a ↦ by
      obtain ⟨W, f, w, hf, hfw⟩ := hS a
      exact ⟨W, f, w, Sieve.image_mem_functorPushforward (forgetEquivGalois H G) S hf, hfw⟩
    have hfac : ∀ {W : EquivGaloisSite H G} (f : W ⟶ (forgetEquivGalois H G).obj T),
        R f → ∃ (Z : ContAction FintypeCat.{u} G) (φ : Z ⟶ T) (_ : S φ)
          (α : W ⟶ (forgetEquivGalois H G).obj Z),
          α ≫ (forgetEquivGalois H G).map φ = f := by
      rintro W f ⟨Z, φ, α, hφ, hcomp⟩
      exact ⟨Z, φ, hφ, α, hcomp.symm⟩
    have hwell : ∀ {W : EquivGaloisSite H G}
        {Z₁ Z₂ : ContAction FintypeCat.{u} G} (φ₁ : Z₁ ⟶ T) (hφ₁ : S φ₁)
        (φ₂ : Z₂ ⟶ T) (hφ₂ : S φ₂)
        (α₁ : W ⟶ (forgetEquivGalois H G).obj Z₁) (α₂ : W ⟶ (forgetEquivGalois H G).obj Z₂),
        α₁ ≫ (forgetEquivGalois H G).map φ₁ = α₂ ≫ (forgetEquivGalois H G).map φ₂ →
        P.map α₁.op (x φ₁ hφ₁) = P.map α₂.op (x φ₂ hφ₂) := by
      intro W Z₁ Z₂ φ₁ hφ₁ φ₂ hφ₂ α₁ α₂ heq
      have hg : α₁.groupElem = α₂.groupElem := by
        have h := congrArg EquivGaloisHom.groupElem heq
        change 1 * α₁.groupElem = 1 * α₂.groupElem at h
        simpa only [one_mul] using h
      have hhom : α₁.hom ≫ φ₁ = α₂.hom ≫ φ₂ := congrArg EquivGaloisHom.hom heq
      let Z := galoisFiberProd G φ₁ φ₂
      let p₁ : Z ⟶ Z₁ := galoisFiberProdFst G φ₁ φ₂
      let p₂ : Z ⟶ Z₂ := galoisFiberProdSnd G φ₁ φ₂
      let liftHom : W.toAction ⟶ Z :=
        ObjectProperty.homMk
          ⟨FintypeCat.homMk (fun w ↦ ⟨(α₁.hom.hom.hom w, α₂.hom.hom.hom w),
              congrArg (fun k : W.toAction ⟶ T ↦ k.hom.hom w) hhom⟩),
            fun γ ↦ by
              ext w
              apply Subtype.ext
              apply Prod.ext
              · exact ConcreteCategory.congr_hom (α₁.hom.hom.comm γ) w
              · exact ConcreteCategory.congr_hom (α₂.hom.hom.comm γ) w⟩
      let u : W ⟶ (forgetEquivGalois H G).obj Z := ⟨α₁.groupElem, liftHom⟩
      have hu₁ : u ≫ (forgetEquivGalois H G).map p₁ = α₁ :=
        EquivGaloisHom.hom_ext H G (one_mul _) (ObjectProperty.hom_ext _ (by ext w; rfl))
      have hu₂ : u ≫ (forgetEquivGalois H G).map p₂ = α₂ :=
        EquivGaloisHom.hom_ext H G
          (by rw [EquivGaloisHom.comp_groupElem]; change 1 * _ = _; rw [one_mul, hg])
          (ObjectProperty.hom_ext _ (by ext w; rfl))
      have hcompat := hx p₁ p₂ hφ₁ hφ₂ (galoisFiberProd_condition G φ₁ φ₂)
      rw [← hu₁, ← hu₂, op_comp, op_comp, P.map_comp, P.map_comp]
      exact congrArg (P.map u.op) hcompat
    let y : Presieve.FamilyOfElements P (R : Presieve ((forgetEquivGalois H G).obj T)) :=
      fun W f hf ↦
        let hZ := (hfac f hf).choose_spec
        let φ := hZ.choose
        let hφ := hZ.choose_spec
        let hSφ := hφ.choose
        let α := hφ.choose_spec.choose
        P.map α.op (x φ hSφ)
    have hy_val : ∀ {W : EquivGaloisSite H G} {Z : ContAction FintypeCat.{u} G}
        (φ : Z ⟶ T) (hφ : S φ) (α : W ⟶ (forgetEquivGalois H G).obj Z)
        (hf : R (α ≫ (forgetEquivGalois H G).map φ)),
        y (α ≫ (forgetEquivGalois H G).map φ) hf = P.map α.op (x φ hφ) := fun φ hφ α hf ↦ by
      dsimp only [y]
      exact hwell _ _ φ hφ _ α (hfac _ hf).choose_spec.choose_spec.choose_spec.choose_spec
    have hy_comp : y.Compatible := fun W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq ↦ by
      obtain ⟨Z₁, φ₁, hφ₁, α₁, rfl⟩ := hfac f₁ hf₁
      obtain ⟨Z₂, φ₂, hφ₂, α₂, rfl⟩ := hfac f₂ hf₂
      rw [hy_val φ₁ hφ₁ α₁ hf₁, hy_val φ₂ hφ₂ α₂ hf₂]
      change (P.map α₁.op ≫ P.map g₁.op) (x φ₁ hφ₁) = (P.map α₂.op ≫ P.map g₂.op) (x φ₂ hφ₂)
      rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
      exact hwell φ₁ hφ₁ φ₂ hφ₂ (g₁ ≫ α₁) (g₂ ≫ α₂) (by rw [Category.assoc, Category.assoc, heq])
    obtain ⟨s, hs, huniq⟩ := hP R hR y hy_comp
    refine ⟨s, fun W φ hφ ↦ ?_, fun u hu ↦ huniq u fun W f hf ↦ ?_⟩
    · have hRφ : R ((forgetEquivGalois H G).map φ) :=
        Sieve.image_mem_functorPushforward (forgetEquivGalois H G) S hφ
      have h1 := hs ((forgetEquivGalois H G).map φ) hRφ
      have hRφ' : R (𝟙 ((forgetEquivGalois H G).obj W) ≫ (forgetEquivGalois H G).map φ) := by
        simpa only [Category.id_comp] using hRφ
      have h2 := hy_val φ hφ (𝟙 ((forgetEquivGalois H G).obj W)) hRφ'
      have h3 : y (𝟙 ((forgetEquivGalois H G).obj W) ≫ (forgetEquivGalois H G).map φ) hRφ' =
          y ((forgetEquivGalois H G).map φ) hRφ := by
        congr 1; exact Category.id_comp _
      rw [h3, op_id, P.map_id, types_id_apply] at h2
      exact h1.trans h2
    · obtain ⟨Z, φ, hφ, α, rfl⟩ := hfac f hf
      rw [hy_val φ hφ α hf, op_comp, P.map_comp]
      exact congrArg (P.map α.op) (hu φ hφ)
  · intro hP T R hR y hy
    let S : Sieve T.toAction := sieveToGalois H G R
    have hS : S ∈ galoisTopology G T.toAction := hR
    let x : Presieve.FamilyOfElements ((forgetEquivGalois H G).op ⋙ P) (S : Presieve T.toAction) :=
      fun W f hf ↦ y (ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := T) f) hf
    have hx : x.Compatible := fun W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq ↦
      hy (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := ⟨W₁⟩) g₁)
        (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := ⟨W₂⟩) g₂) hf₁ hf₂
        (EquivGaloisHom.hom_ext H G rfl heq)
    obtain ⟨s, hs, huniq⟩ := hP S hS x hx
    refine ⟨s, fun W f hf ↦ ?_, fun u hu ↦ huniq u fun W f hf ↦ hu _ hf⟩
    let Q : Sieve W.toAction :=
      { arrows := fun Z g ↦
          ∃ (V : ContAction FintypeCat.{u} G) (φ : V ⟶ T.toAction) (_ : S φ)
            (α : (⟨Z⟩ : EquivGaloisSite H G) ⟶ ⟨V⟩),
            ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g ≫ f =
              α ≫ ofGaloisHom H G (T₁ := ⟨V⟩) (T₂ := T) φ
        downward_closed := by
          rintro Z₁ Z₂ g ⟨V, φ, hφ, α, hcomm⟩ β
          refine ⟨V, φ, hφ, ofGaloisHom H G (T₁ := ⟨Z₂⟩) (T₂ := ⟨Z₁⟩) β ≫ α, ?_⟩
          have hβg : ofGaloisHom H G (T₁ := ⟨Z₂⟩) (T₂ := W) (β ≫ g) =
              ofGaloisHom H G (T₁ := ⟨Z₂⟩) (T₂ := ⟨Z₁⟩) β ≫
                ofGaloisHom H G (T₁ := ⟨Z₁⟩) (T₂ := W) g :=
            EquivGaloisHom.hom_ext H G (mul_one 1).symm rfl
          rw [hβg, Category.assoc, hcomm, Category.assoc] }
    have hQ : Q ∈ galoisTopology G W.toAction := fun w ↦ by
      obtain ⟨V, φ, v, hφ, hv⟩ := hS (f.hom.hom.hom w)
      let Z := galoisFiberProd G f.hom φ
      let g : Z ⟶ W.toAction := galoisFiberProdFst G f.hom φ
      let α : (⟨Z⟩ : EquivGaloisSite H G) ⟶ ⟨V⟩ := ⟨f.groupElem, galoisFiberProdSnd G f.hom φ⟩
      refine ⟨Z, g, ⟨(w, v), hv.symm⟩, ⟨V, φ, hφ, α, ?_⟩, rfl⟩
      exact EquivGaloisHom.hom_ext H G
        (by change f.groupElem * 1 = 1 * f.groupElem; rw [mul_one, one_mul])
        (galoisFiberProd_condition G f.hom φ)
    refine (hP Q hQ).isSeparatedFor.ext fun Z g hg ↦ ?_
    obtain ⟨V, φ, hφ, α, hcomm⟩ := hg
    change P.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g).op (P.map f.op s) =
      P.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g).op (y f hf)
    have hL : P.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g).op (P.map f.op s) =
        P.map α.op (y (ofGaloisHom H G (T₁ := ⟨V⟩) (T₂ := T) φ) hφ) := by
      change (P.map f.op ≫ P.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g).op) s = _
      rw [← P.map_comp, ← op_comp, hcomm, op_comp, P.map_comp]
      exact congrArg (P.map α.op) (hs φ hφ)
    have hR' : P.map (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g).op (y f hf) =
        P.map α.op (y (ofGaloisHom H G (T₁ := ⟨V⟩) (T₂ := T) φ) hφ) :=
      hy (ofGaloisHom H G (T₁ := ⟨Z⟩) (T₂ := W) g) α hf hφ hcomm
    exact hL.trans hR'.symm

/-- **Equivariant Galois Sheaf Equivalence Theorem (Category-Valued)**
(`\label{thm:sct-pgt-equiv-sheaf}`). -/
theorem isSheaf_equivGaloisTopology_iff_cat {A : Type*} [Category* A]
    (P : (EquivGaloisSite H G)ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (equivGaloisTopology H G) P ↔
      Presheaf.IsSheaf (galoisTopology G) ((forgetEquivGalois H G).op ⋙ P) := by
  constructor
  · intro hP T
    exact (isSheaf_equivGaloisTopology_iff H G (P ⋙ coyoneda.obj (op T))).mp (hP T)
  · intro hP T
    exact (isSheaf_equivGaloisTopology_iff H G (P ⋙ coyoneda.obj (op T))).mpr (hP T)

instance isContinuous_forgetEquivGalois :
    (forgetEquivGalois H G).IsContinuous (galoisTopology G) (equivGaloisTopology H G) where
  op_comp_isSheaf_of_types F :=
    (isSheaf_equivGaloisTopology_iff H G F.obj).mp ((isSheaf_iff_isSheaf_of_type _ _).mp F.2)

/-- Forgetting the $H$-action on equivariant Galois sheaves (`\label{def:sct-pgt-equiv-site}`). -/
@[expose] def equivGaloisSheafForget (A : Type*) [Category* A] :
    Sheaf (equivGaloisTopology H G) A ⥤ Sheaf (galoisTopology G) A :=
  (forgetEquivGalois H G).sheafPushforwardContinuous A (galoisTopology G) (equivGaloisTopology H G)

instance reflectsIsomorphisms_equivGaloisSheafForget (A : Type*) [Category* A] :
    (equivGaloisSheafForget H G A).ReflectsIsomorphisms where
  reflects {F₁ F₂} α hα := by
    have : IsIso ((equivGaloisSheafForget H G A).map α).hom :=
      (sheafToPresheaf (galoisTopology G) A).map_isIso ((equivGaloisSheafForget H G A).map α)
    have : ∀ T : (EquivGaloisSite H G)ᵒᵖ, IsIso (α.hom.app T) := fun T ↦
      inferInstanceAs
        (IsIso (((equivGaloisSheafForget H G A).map α).hom.app (op T.unop.toAction)))
    have hαhom : IsIso α.hom := NatIso.isIso_of_isIso_app α.hom
    have : IsIso ((sheafToPresheaf (equivGaloisTopology H G) A).map α) := hαhom
    exact isIso_of_reflects_iso α (sheafToPresheaf (equivGaloisTopology H G) A)

/-- `EquivGaloisSite H G` is `u`-essentially small (`\label{lem:sct-pgt-small}`). -/
instance essentiallySmall_equivGaloisSite : EssentiallySmall.{u} (EquivGaloisSite H G) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hsurj : Function.Surjective (forgetEquivGalois H G).mapSkeleton.obj := fun s ↦ by
    induction s using Quotient.inductionOn with
    | h T =>
      refine ⟨(skeletonEquivalence (ContAction FintypeCat.{u} G)).inverse.obj T.toAction, ?_⟩
      exact Quotient.sound ⟨(forgetEquivGalois H G).mapIso
        ((skeletonEquivalence (ContAction FintypeCat.{u} G)).counitIso.app T.toAction)⟩
  exact small_of_surjective hsurj

/-- The canonical fiber point of `(EquivGaloisSite H G, equivGaloisTopology H G)` with fiber
`T ↦ H × T.toAction.obj.V` (`\label{def:sct-pgt-point}`). -/
@[expose] def equivGaloisPoint : GrothendieckTopology.Point.{u} (equivGaloisTopology H G) :=
  let F : EquivGaloisSite H G ⥤ Type u :=
    { obj := fun T ↦ H × T.toAction.obj.V
      map := fun f ↦ TypeCat.ofHom (fun p ↦ (f.groupElem * p.1, f.hom.hom.hom p.2))
      map_id := fun _ ↦ by
        ext p
        · exact one_mul p.1
        · rfl
      map_comp := fun f g ↦ by
        ext p
        · exact mul_assoc g.groupElem f.groupElem p.1
        · rfl }
  have hco : IsCofiltered F.Elements :=
    { toIsCofilteredOrEmpty :=
        { cone_objs := fun a b ↦ by
            let pt : ContAction FintypeCat.{u} G :=
              ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
                Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩
            let p₁ : a.1.toAction ⟶ pt := ObjectProperty.homMk
              ⟨FintypeCat.homMk (fun _ ↦ PUnit.unit), fun _ ↦ rfl⟩
            let p₂ : b.1.toAction ⟶ pt := ObjectProperty.homMk
              ⟨FintypeCat.homMk (fun _ ↦ PUnit.unit), fun _ ↦ rfl⟩
            let P := galoisFiberProd G p₁ p₂
            let c : F.Elements := F.elementsMk ⟨P⟩ (1, ⟨(a.2.2, b.2.2), rfl⟩)
            let f₁ : c ⟶ a := Functor.Elements.homMk (x := c) (y := a)
              ⟨a.2.1, galoisFiberProdFst G p₁ p₂⟩ (Prod.ext (mul_one a.2.1) rfl)
            let f₂ : c ⟶ b := Functor.Elements.homMk (x := c) (y := b)
              ⟨b.2.1, galoisFiberProdSnd G p₁ p₂⟩ (Prod.ext (mul_one b.2.1) rfl)
            exact ⟨c, f₁, f₂, trivial⟩
          cone_maps := fun {a b} f g ↦ by
            have hgp : f.hom.groupElem = g.hom.groupElem :=
              mul_right_cancel
                ((congrArg Prod.fst f.map_val).trans (congrArg Prod.fst g.map_val).symm)
            let E : Type u :=
              {x : a.1.toAction.obj.V // f.hom.hom.hom.hom x = g.hom.hom.hom.hom x}
            let _ : Fintype E := Fintype.ofFinite E
            let _ : MulAction G E :=
              { smul := fun γ x ↦ ⟨γ • x.1, by
                  have hf : f.hom.hom.hom.hom (γ • x.1) = γ • f.hom.hom.hom.hom x.1 :=
                    ConcreteCategory.congr_hom (f.hom.hom.hom.comm γ) x.1
                  have hg : g.hom.hom.hom.hom (γ • x.1) = γ • g.hom.hom.hom.hom x.1 :=
                    ConcreteCategory.congr_hom (g.hom.hom.hom.comm γ) x.1
                  rw [hf, hg, x.2]⟩
                one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
                mul_smul := fun γ₁ γ₂ x ↦ Subtype.ext (mul_smul γ₁ γ₂ x.1) }
            let A : Action FintypeCat.{u} G := Action.FintypeCat.ofMulAction G (FintypeCat.of E)
            let incl : A ⟶ a.1.toAction.obj := ⟨FintypeCat.homMk Subtype.val, fun _ ↦ rfl⟩
            have : Mono incl := ConcreteCategory.mono_of_injective _ Subtype.val_injective
            have hcont : Action.isContinuous FintypeCat.{u} G A :=
              (Action.isContinuous FintypeCat.{u} G).prop_of_mono incl a.1.toAction.property
            let c : F.Elements := F.elementsMk ⟨⟨A, hcont⟩⟩
              (a.2.1, ⟨a.2.2,
                (congrArg Prod.snd f.map_val).trans (congrArg Prod.snd g.map_val).symm⟩)
            let i : c ⟶ a := Functor.Elements.homMk (x := c) (y := a) ⟨1, ObjectProperty.homMk incl⟩
              (Prod.ext (one_mul a.2.1) rfl)
            refine ⟨c, i, ?_⟩
            ext : 1
            refine EquivGaloisHom.hom_ext H G (by simp [hgp]) ?_
            apply ObjectProperty.hom_ext
            ext x
            exact x.2 }
      nonempty := by
        let pt : ContAction FintypeCat.{u} G :=
          ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
            Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩
        exact ⟨F.elementsMk ⟨pt⟩ (1, PUnit.unit)⟩ }
  { fiber := F
    isCofiltered := hco
    initiallySmall := initiallySmall_elements_of_essentiallySmall F
    jointly_surjective := fun {T} R hR p ↦ by
      obtain ⟨W, f, w, hf, hfw⟩ := hR p.2
      exact ⟨⟨W⟩, ofGaloisHom H G (T₁ := ⟨W⟩) (T₂ := T) f, hf, (p.1, w),
        Prod.ext (one_mul p.1) hfw⟩ }

/-- Sheafification on `galoisTopology G` (`\label{thm:sct-pgt-sheafify}`). -/
instance hasSheafify_galoisTopology_type : HasSheafify (galoisTopology G) (Type u) :=
  hasSheafifyEssentiallySmallSite (galoisTopology G) (Type u)

/-- Sheafification on `equivGaloisTopology H G` for types (`\label{thm:sct-pgt-sheafify}`). -/
instance hasSheafify_equivGaloisTopology_type : HasSheafify (equivGaloisTopology H G) (Type u) :=
  hasSheafifyEssentiallySmallSite (equivGaloisTopology H G) (Type u)

/-- Sheafification on `galoisTopology G` for `AddCommGrpCat.{u}`
(`\label{thm:sct-pgt-sheafify}`). -/
instance hasSheafify_galoisTopology_ab : HasSheafify (galoisTopology G) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite (galoisTopology G) AddCommGrpCat.{u}

/-- Sheafification on `equivGaloisTopology H G` for `AddCommGrpCat.{u}`
(`\label{thm:sct-pgt-sheafify}`). -/
instance hasSheafify_equivGaloisTopology_ab :
    HasSheafify (equivGaloisTopology H G) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite (equivGaloisTopology H G) AddCommGrpCat.{u}

/-- Sheafification on `galoisTopology G` for `ModuleCat.{u} Λ` (`\label{thm:sct-pgt-sheafify}`). -/
instance hasSheafify_galoisTopology_mod (Λ : Type u) [Ring Λ] :
    HasSheafify (galoisTopology G) (ModuleCat.{u} Λ) :=
  hasSheafifyEssentiallySmallSite (galoisTopology G) (ModuleCat.{u} Λ)

/-- Sheafification on `equivGaloisTopology H G` for `ModuleCat.{u} Λ`
(`\label{thm:sct-pgt-sheafify}`). -/
instance hasSheafify_equivGaloisTopology_mod (Λ : Type u) [Ring Λ] :
    HasSheafify (equivGaloisTopology H G) (ModuleCat.{u} Λ) :=
  hasSheafifyEssentiallySmallSite (equivGaloisTopology H G) (ModuleCat.{u} Λ)

/-- `Sheaf (galoisTopology G) AddCommGrpCat.{u}` is abelian (`\label{thm:sct-pgt-sheafify}`). -/
instance instAbelianSheafGaloisTopologyAb :
    Abelian (Sheaf (galoisTopology G) AddCommGrpCat.{u}) := inferInstance

/-- `Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}` is abelian
(`\label{thm:sct-pgt-sheafify}`). -/
instance instAbelianSheafEquivGaloisTopologyAb :
    Abelian (Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}) := inferInstance

/-- `Sheaf (galoisTopology G) (ModuleCat.{u} Λ)` is abelian (`\label{thm:sct-pgt-sheafify}`). -/
instance instAbelianSheafGaloisTopologyMod (Λ : Type u) [Ring Λ] :
    Abelian (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) := inferInstance

/-- `Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)` is abelian
(`\label{thm:sct-pgt-sheafify}`). -/
instance instAbelianSheafEquivGaloisTopologyMod (Λ : Type u) [Ring Λ] :
    Abelian (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) := inferInstance

/-- `Sheaf (galoisTopology G) AddCommGrpCat.{u}` is Grothendieck abelian (hence has `HasExt.{u}`
and enough injectives) (`\label{thm:sct-pgt-sheafify}`). -/
instance isGrothendieckAbelian_sheaf_galoisTopology_ab :
    IsGrothendieckAbelian.{u} (Sheaf (galoisTopology G) AddCommGrpCat.{u}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

/-- `Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}` is Grothendieck abelian (hence has
`HasExt.{u}` and enough injectives) (`\label{thm:sct-pgt-sheafify}`). -/
instance isGrothendieckAbelian_sheaf_equivGaloisTopology_ab :
    IsGrothendieckAbelian.{u} (Sheaf (equivGaloisTopology H G) AddCommGrpCat.{u}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

/-- `Sheaf (galoisTopology G) (ModuleCat.{u} Λ)` is Grothendieck abelian (hence has `HasExt.{u}`
and enough injectives) (`\label{thm:sct-pgt-sheafify}`). -/
instance isGrothendieckAbelian_sheaf_galoisTopology_mod (Λ : Type u) [Ring Λ] :
    IsGrothendieckAbelian.{u} (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

/-- `Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)` is Grothendieck abelian (hence has
`HasExt.{u}` and enough injectives) (`\label{thm:sct-pgt-sheafify}`). -/
instance isGrothendieckAbelian_sheaf_equivGaloisTopology_mod (Λ : Type u) [Ring Λ] :
    IsGrothendieckAbelian.{u} (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

/-- Finite continuous `G`-set `G ⧸ U` for an open normal subgroup `U` of a compact group `G`
(`\label{def:sct-pgt-coset}`). -/
@[expose] def galoisCosetObj [CompactSpace G] (U : OpenNormalSubgroup G) :
    ContAction FintypeCat.{u} G :=
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of (G ⧸ U.toSubgroup)),
    Action.trivialOnSet_le_isContinuous U.toOpenSubgroup _ fun u hu ↦ by
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change u • (g : G ⧸ U.toSubgroup) = (g : G ⧸ U.toSubgroup)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      simpa [mul_assoc] using U.isNormal'.conj_mem _ (U.inv_mem hu) g⁻¹⟩

/-- Quotient projection `G ⧸ V ⟶ G ⧸ U` for `V ≤ U` (`\label{def:sct-pgt-coset}`). -/
@[expose] def galoisCosetProj [CompactSpace G] {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    galoisCosetObj G V ⟶ galoisCosetObj G U :=
  ObjectProperty.homMk
    ⟨FintypeCat.homMk (Quotient.lift (fun g : G ↦ (g : G ⧸ U.toSubgroup)) fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ V.toSubgroup := (QuotientGroup.leftRel_apply).mp hrel
        exact QuotientGroup.eq.mpr (h hmem)),
      fun g ↦ by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rfl⟩

/-- Right-multiplication automorphism `x U ↦ x g U` on `G ⧸ U` (`\label{def:sct-pgt-coset}`). -/
@[expose] def galoisCosetRightMul [CompactSpace G] (U : OpenNormalSubgroup G) (g : G) :
    galoisCosetObj G U ⟶ galoisCosetObj G U :=
  ObjectProperty.homMk
    ⟨FintypeCat.homMk (Quotient.lift (fun x : G ↦ ((x * g : G) : G ⧸ U.toSubgroup))
        fun x₁ x₂ hrel ↦ by
          have hmem : x₁⁻¹ * x₂ ∈ U.toSubgroup := (QuotientGroup.leftRel_apply).mp hrel
          have h' : (x₁ * g)⁻¹ * (x₂ * g) ∈ U.toSubgroup := by
            simpa [mul_assoc] using U.isNormal'.conj_mem _ hmem g⁻¹
          exact QuotientGroup.eq.mpr h'),
      fun a ↦ by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change (((a * x) * g : G) : G ⧸ U.toSubgroup) = ((a * (x * g) : G) : G ⧸ U.toSubgroup)
        rw [mul_assoc]⟩

lemma galoisCosetProj_refl [CompactSpace G] (U : OpenNormalSubgroup G) :
    galoisCosetProj G (le_refl U) = 𝟙 (galoisCosetObj G U) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

lemma galoisCosetProj_comp [CompactSpace G] {A B C : OpenNormalSubgroup G}
    (hAB : A ≤ B) (hBC : B ≤ C) :
    galoisCosetProj G hAB ≫ galoisCosetProj G hBC = galoisCosetProj G (hAB.trans hBC) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

lemma galoisCosetRightMul_one [CompactSpace G] (U : OpenNormalSubgroup G) :
    galoisCosetRightMul G U 1 = 𝟙 (galoisCosetObj G U) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change ((x * 1 : G) : G ⧸ U.toSubgroup) = (x : G ⧸ U.toSubgroup)
  rw [mul_one]

lemma galoisCosetRightMul_mul [CompactSpace G] (U : OpenNormalSubgroup G) (g₁ g₂ : G) :
    galoisCosetRightMul G U g₁ ≫ galoisCosetRightMul G U g₂ =
      galoisCosetRightMul G U (g₁ * g₂) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change (((x * g₁) * g₂ : G) : G ⧸ U.toSubgroup) = ((x * (g₁ * g₂) : G) : G ⧸ U.toSubgroup)
  rw [mul_assoc]

lemma galoisCosetRightMul_mem [CompactSpace G] (U : OpenNormalSubgroup G) {u : G} (hu : u ∈ U) :
    galoisCosetRightMul G U u = 𝟙 (galoisCosetObj G U) := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change ((x * u : G) : G ⧸ U.toSubgroup) = (x : G ⧸ U.toSubgroup)
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using U.inv_mem hu

lemma galoisCosetRightMul_proj [CompactSpace G] {U V : OpenNormalSubgroup G} (h : V ≤ U) (g : G) :
    galoisCosetRightMul G V g ≫ galoisCosetProj G h =
      galoisCosetProj G h ≫ galoisCosetRightMul G U g := by
  apply ObjectProperty.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

/-- Every open subgroup of a profinite group contains an open normal subgroup
(`\label{lem:sct-pgt-normal-cover}`). -/
lemma exists_openNormalSubgroup_le [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (W : OpenSubgroup G) : ∃ U : OpenNormalSubgroup G, U.toOpenSubgroup ≤ W := by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one W.isOpen W.one_mem
  exact ⟨U, hU⟩

/-- For any topological group `G`, the single point `galoisPoint G` is conservative
(`\label{thm:sct-pgt-conservative}`). -/
lemma isConservativeFamilyOfPoints_galoisPoint :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.singleton (galoisPoint G)) :=
  ObjectProperty.IsConservativeFamilyOfPoints.mk' fun X R hR x ↦ by
    obtain ⟨Y, f, hf, y, hfy⟩ := hR ⟨galoisPoint G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩ x
    exact ⟨Y, f, y, hf, hfy⟩

instance hasEnoughPoints_galoisTopology :
    GrothendieckTopology.HasEnoughPoints.{u} (galoisTopology G) :=
  ⟨ObjectProperty.singleton (galoisPoint G), inferInstance,
    isConservativeFamilyOfPoints_galoisPoint G⟩

/-- For any discrete group `H` and topological group `G`, the single point `equivGaloisPoint H G`
is conservative (`\label{thm:sct-pgt-conservative}`). -/
lemma isConservativeFamilyOfPoints_equivGaloisPoint :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.singleton (equivGaloisPoint H G)) :=
  ObjectProperty.IsConservativeFamilyOfPoints.mk' fun T R hR t ↦ by
    obtain ⟨W, f, hf, ⟨h, w⟩, hfw⟩ :=
      hR ⟨equivGaloisPoint H G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩ (1, t)
    have hh : f.groupElem * h = 1 := congrArg Prod.fst hfw
    have hwt : f.hom.hom.hom w = t := congrArg Prod.snd hfw
    have hinv : (⟨h, 𝟙 W.toAction⟩ : W ⟶ W) ≫ f =
        ofGaloisHom H G (T₁ := W) (T₂ := T) f.hom :=
      EquivGaloisHom.hom_ext H G hh (Category.id_comp f.hom)
    refine ⟨W.toAction, f.hom, w, ?_, hwt⟩
    change R (ofGaloisHom H G (T₁ := ⟨W.toAction⟩) (T₂ := T) f.hom)
    rw [← hinv]
    exact R.downward_closed hf _

instance hasEnoughPoints_equivGaloisTopology :
    GrothendieckTopology.HasEnoughPoints.{u} (equivGaloisTopology H G) :=
  ⟨ObjectProperty.singleton (equivGaloisPoint H G), inferInstance,
    isConservativeFamilyOfPoints_equivGaloisPoint H G⟩

end EquivGaloisSiteTop

/-! ### 2. Monoidal Structure on Equivariant Galois Module Sheaves -/

section MonoidalGaloisSheaves

variable (H : Type u) [Group H]
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Λ : Type u) [CommRing Λ]

instance isMonoidal_W_galoisTopology :
    ((galoisTopology G).W (A := ModuleCat.{u} Λ)).IsMonoidal :=
  have : PreservesLimitsOfSize.{u + 1, u + 1} (forget (ModuleCat.{u} Λ)) :=
    (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits
  have : (galoisTopology G).HasSheafCompose (forget (ModuleCat.{u} Λ)) :=
    hasSheafCompose_of_preservesMulticospan _ _
  instIsMonoidalFunctorOppositeWOfHasSheafComposeForgetOfHasEnoughPoints.{u}
    (C := ContAction FintypeCat.{u} G) (J := galoisTopology G) (ModuleCat.{u} Λ)

instance instMonoidalCategorySheafGaloisTopology :
    MonoidalCategory (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) :=
  Sheaf.monoidalCategory _ _

instance instSymmetricCategorySheafGaloisTopology :
    SymmetricCategory (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) :=
  Sheaf.symmetricCategory _ _

instance isMonoidal_W_equivGaloisTopology :
    ((equivGaloisTopology H G).W (A := ModuleCat.{u} Λ)).IsMonoidal :=
  have : PreservesLimitsOfSize.{u + 1, u + 1} (forget (ModuleCat.{u} Λ)) :=
    (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits
  have : (equivGaloisTopology H G).HasSheafCompose (forget (ModuleCat.{u} Λ)) :=
    hasSheafCompose_of_preservesMulticospan _ _
  instIsMonoidalFunctorOppositeWOfHasSheafComposeForgetOfHasEnoughPoints.{u}
    (C := EquivGaloisSite H G) (J := equivGaloisTopology H G) (ModuleCat.{u} Λ)

instance instMonoidalCategorySheafEquivGaloisTopology :
    MonoidalCategory (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :=
  Sheaf.monoidalCategory _ _

instance instSymmetricCategorySheafEquivGaloisTopology :
    SymmetricCategory (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) :=
  Sheaf.symmetricCategory _ _

/-- The fiber functor `(equivGaloisPoint H G).sheafFiber` on `ModuleCat.{u} Λ` is additive
(`\label{lem:sct-pgt-monoidal}`). -/
instance additive_equivGaloisPoint_sheafFiber :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).Additive where
  map_add {F₁ F₂} f g := by
    apply (equivGaloisPoint H G).presheafFiber_hom_ext
    intro T x
    change (equivGaloisPoint H G).toPresheafFiber T x F₁.obj ≫
        (equivGaloisPoint H G).presheafFiber.map (f.hom + g.hom) =
      (equivGaloisPoint H G).toPresheafFiber T x F₁.obj ≫
        ((equivGaloisPoint H G).presheafFiber.map f.hom +
          (equivGaloisPoint H G).presheafFiber.map g.hom)
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add,
      GrothendieckTopology.Point.toPresheafFiber_naturality,
      GrothendieckTopology.Point.toPresheafFiber_naturality]

/-- The fiber functor `(equivGaloisPoint H G).sheafFiber` on `ModuleCat.{u} Λ` is `Λ`-linear
(`\label{lem:sct-pgt-monoidal}`). -/
instance linear_equivGaloisPoint_sheafFiber :
    ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).Linear Λ where
  map_smul {F₁ F₂} f r := by
    apply (equivGaloisPoint H G).presheafFiber_hom_ext
    intro T x
    change (equivGaloisPoint H G).toPresheafFiber T x F₁.obj ≫
        (equivGaloisPoint H G).presheafFiber.map (r • f.hom) =
      (equivGaloisPoint H G).toPresheafFiber T x F₁.obj ≫
        (r • (equivGaloisPoint H G).presheafFiber.map f.hom)
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_smul,
      Linear.smul_comp, Linear.comp_smul, GrothendieckTopology.Point.toPresheafFiber_naturality]

/-- The single point `equivGaloisPoint H G` reflects isomorphisms on module sheaves
(`\label{lem:sct-pgt-monoidal}`). -/
lemma isIso_of_isIso_equivGaloisPoint {F₁ F₂ : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    (f : F₁ ⟶ F₂)
    (hf : IsIso (((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map f)) :
    IsIso f := by
  have : (equivGaloisTopology H G).HasSheafCompose (forget (ModuleCat.{u} Λ)) :=
    hasSheafCompose_of_preservesMulticospan _ _
  have hJ := (isConservativeFamilyOfPoints_equivGaloisPoint H G).jointlyReflectIsomorphisms
    (ModuleCat.{u} Λ)
  have : ∀ Φ : (ObjectProperty.singleton (equivGaloisPoint H G)).FullSubcategory,
      IsIso ((Φ.obj.sheafFiber (A := ModuleCat.{u} Λ)).map f) := fun Φ ↦ by
    have hΦ : equivGaloisPoint H G = Φ.obj := (ObjectProperty.singleton_iff _ _).mp Φ.property
    rw [← hΦ]
    exact hf
  exact hJ.isIso f

/-- The fiber functor at `equivGaloisPoint H G` is faithful on module sheaves
(`\label{lem:sct-pgt-monoidal}`). -/
theorem hom_ext_of_equivGaloisPoint {F₁ F₂ : Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)}
    {f g : F₁ ⟶ F₂}
    (h : ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map f =
      ((equivGaloisPoint H G).sheafFiber (A := ModuleCat.{u} Λ)).map g) : f = g := by
  have : (equivGaloisTopology H G).HasSheafCompose (forget (ModuleCat.{u} Λ)) :=
    hasSheafCompose_of_preservesMulticospan _ _
  have hF := (isConservativeFamilyOfPoints_equivGaloisPoint H G).jointlyFaithful
    (ModuleCat.{u} Λ)
  exact hF.map_injective fun Φ ↦ by
    have hΦ : equivGaloisPoint H G = Φ.obj := (ObjectProperty.singleton_iff _ _).mp Φ.property
    rw [← hΦ]
    exact h

instance monoidalPreadditive_sheaf_equivGaloisTopology :
    MonoidalPreadditive (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) where
  whiskerLeft_zero {X Y Z} := by
    apply hom_ext_of_equivGaloisPoint H G Λ
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_zero, Functor.map_zero,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  zero_whiskerRight {X Y Z} := by
    apply hom_ext_of_equivGaloisPoint H G Λ
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_zero, Functor.map_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  whiskerLeft_add {X Y Z} f g := by
    apply hom_ext_of_equivGaloisPoint H G Λ
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_add, Functor.map_add,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft]
  add_whiskerRight {X Y Z} f g := by
    apply hom_ext_of_equivGaloisPoint H G Λ
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_add, Functor.map_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight]

instance monoidalLinear_sheaf_equivGaloisTopology :
    MonoidalLinear Λ (Sheaf (equivGaloisTopology H G) (ModuleCat.{u} Λ)) where
  whiskerLeft_smul F {X Y} r f := by
    apply hom_ext_of_equivGaloisPoint H G Λ
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_smul, Functor.map_smul,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      Functor.Monoidal.map_whiskerLeft]
  smul_whiskerRight r {X Y} f F := by
    apply hom_ext_of_equivGaloisPoint H G Λ
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_smul, Functor.map_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Functor.Monoidal.map_whiskerRight]

end MonoidalGaloisSheaves

/-! ### 3. Functoriality of `EquivGaloisSite` in Group Homomorphisms -/

section EquivGaloisFunctoriality

/-- Continuous restriction functor `EquivGaloisSite H₁ G ⥤ EquivGaloisSite H₂ G` induced by a
discrete group homomorphism `φ : H₁ →* H₂` (`\label{def:sct-pgt-functor}`). -/
@[expose] def restrictEquivGaloisLeft {H₁ H₂ G : Type u} [Group H₁] [Group H₂] [Group G]
    [TopologicalSpace G] (φ : H₁ →* H₂) :
    EquivGaloisSite H₁ G ⥤ EquivGaloisSite H₂ G where
  obj T := ⟨T.toAction⟩
  map f := ⟨φ f.groupElem, f.hom⟩
  map_id _ := EquivGaloisHom.hom_ext H₂ G (map_one φ) rfl
  map_comp f g := EquivGaloisHom.hom_ext H₂ G (map_mul φ g.groupElem f.groupElem) rfl

instance isContinuous_restrictEquivGaloisLeft {H₁ H₂ G : Type u} [Group H₁] [Group H₂] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (φ : H₁ →* H₂) :
    (restrictEquivGaloisLeft φ).IsContinuous
      (equivGaloisTopology H₁ G) (equivGaloisTopology H₂ G) where
  op_comp_isSheaf_of_types F := by
    rw [isSheaf_equivGaloisTopology_iff]
    have hF := (isSheaf_equivGaloisTopology_iff H₂ G F.obj).mp
      ((isSheaf_iff_isSheaf_of_type _ _).mp F.2)
    have heq : (forgetEquivGalois H₁ G).op ⋙ (restrictEquivGaloisLeft φ).op ⋙ F.obj =
        (forgetEquivGalois H₂ G).op ⋙ F.obj :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
        simp only [Functor.comp_obj, Functor.comp_map]
        have hmap : (restrictEquivGaloisLeft φ).map ((forgetEquivGalois H₁ G).map f.unop) =
            (forgetEquivGalois H₂ G).map f.unop :=
          EquivGaloisHom.hom_ext H₂ G (map_one φ) rfl
        exact congrArg (fun g ↦ F.obj.map g.op) hmap
    rw [heq]
    exact hF

/-- Pullback of a finite continuous `G₁`-set along a continuous homomorphism `resG : G₂ →ₜ* G₁`
(`\label{def:sct-pgt-functor}`). -/
@[expose] def contActionPullback {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] (resG : G₂ →ₜ* G₁) :
    ContAction FintypeCat.{u} G₁ ⥤ ContAction FintypeCat.{u} G₂ where
  obj T :=
    let : MulAction G₂ T.obj.V := MulAction.compHom T.obj.V (resG : G₂ →* G₁)
    let A : Action FintypeCat.{u} G₂ := Action.FintypeCat.ofMulAction G₂ T.obj.V
    have hcont : Action.isContinuous FintypeCat.{u} G₂ A := by
      obtain ⟨U, hU⟩ := exists_openSubgroup_trivialOnSet G₁ T
      let V : OpenSubgroup G₂ :=
        { toSubgroup := U.toSubgroup.comap (resG : G₂ →* G₁)
          isOpen' := U.isOpen.preimage resG.continuous }
      exact Action.trivialOnSet_le_isContinuous V A fun g hg ↦ by
        ext t
        exact ConcreteCategory.congr_hom (congrArg End.asHom (hU (resG g) hg)) t
    ⟨A, hcont⟩
  map f := ObjectProperty.homMk ⟨f.hom.hom, fun g ↦ f.hom.comm (resG g)⟩
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- Continuous restriction functor `EquivGaloisSite H G₁ ⥤ EquivGaloisSite H G₂` induced by
`resG : G₂ →ₜ* G₁` (`\label{def:sct-pgt-functor}`). -/
@[expose] def restrictEquivGaloisRight {H G₁ G₂ : Type u} [Group H]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] (resG : G₂ →ₜ* G₁) :
    EquivGaloisSite H G₁ ⥤ EquivGaloisSite H G₂ where
  obj T := ⟨(contActionPullback resG).obj T.toAction⟩
  map f := ⟨f.groupElem, (contActionPullback resG).map f.hom⟩
  map_id _ := EquivGaloisHom.hom_ext H G₂ rfl rfl
  map_comp _ _ := EquivGaloisHom.hom_ext H G₂ rfl rfl

/-- `contActionPullback resG` preserves finite limits (exactness on underlying finite sets)
(`\label{lem:sct-pgt-functor}`). -/
instance isContinuous_contActionPullback {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (resG : G₂ →ₜ* G₁) :
    (contActionPullback resG).IsContinuous (galoisTopology G₁) (galoisTopology G₂) where
  op_comp_isSheaf_of_types F := by
    have hF : Presieve.IsSheaf (galoisTopology G₂) F.obj :=
      (isSheaf_iff_isSheaf_of_type _ _).mp F.2
    intro X S hS x hx
    let R : Sieve ((contActionPullback resG).obj X) :=
      Sieve.functorPushforward (contActionPullback resG) S
    have hR : R ∈ galoisTopology G₂ ((contActionPullback resG).obj X) := fun a ↦ by
      obtain ⟨Y, f, y, hf, hfy⟩ := hS a
      exact ⟨(contActionPullback resG).obj Y, (contActionPullback resG).map f, y,
        Sieve.image_mem_functorPushforward (contActionPullback resG) S hf, hfy⟩
    have hwell : ∀ {W : ContAction FintypeCat.{u} G₂}
        {Y₁ Y₂ : ContAction FintypeCat.{u} G₁} (f₁ : Y₁ ⟶ X) (hf₁ : S f₁)
        (f₂ : Y₂ ⟶ X) (hf₂ : S f₂)
        (α₁ : W ⟶ (contActionPullback resG).obj Y₁)
        (α₂ : W ⟶ (contActionPullback resG).obj Y₂),
        α₁ ≫ (contActionPullback resG).map f₁ = α₂ ≫ (contActionPullback resG).map f₂ →
        F.obj.map α₁.op (x f₁ hf₁) = F.obj.map α₂.op (x f₂ hf₂) := by
      intro W Y₁ Y₂ f₁ hf₁ f₂ hf₂ α₁ α₂ heq
      let Z := galoisFiberProd G₁ f₁ f₂
      let p₁ : Z ⟶ Y₁ := galoisFiberProdFst G₁ f₁ f₂
      let p₂ : Z ⟶ Y₂ := galoisFiberProdSnd G₁ f₁ f₂
      let u : W ⟶ (contActionPullback resG).obj Z :=
        ObjectProperty.homMk
          ⟨FintypeCat.homMk (fun w ↦ ⟨(α₁.hom.hom w, α₂.hom.hom w),
              congrArg (fun k : W ⟶ (contActionPullback resG).obj X ↦ k.hom.hom w) heq⟩),
            fun γ ↦ by
              ext w
              apply Subtype.ext
              apply Prod.ext
              · exact ConcreteCategory.congr_hom (α₁.hom.comm γ) w
              · exact ConcreteCategory.congr_hom (α₂.hom.comm γ) w⟩
      have hu₁ : u ≫ (contActionPullback resG).map p₁ = α₁ :=
        ObjectProperty.hom_ext _ (by ext w; rfl)
      have hu₂ : u ≫ (contActionPullback resG).map p₂ = α₂ :=
        ObjectProperty.hom_ext _ (by ext w; rfl)
      have hcompat := hx p₁ p₂ hf₁ hf₂ (galoisFiberProd_condition G₁ f₁ f₂)
      rw [← hu₁, ← hu₂, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
      exact congrArg (F.obj.map u.op) hcompat
    have hfac : ∀ {W : ContAction FintypeCat.{u} G₂}
        (g : W ⟶ (contActionPullback resG).obj X), R g →
        ∃ (Y : ContAction FintypeCat.{u} G₁) (f : Y ⟶ X) (_ : S f)
          (α : W ⟶ (contActionPullback resG).obj Y),
          α ≫ (contActionPullback resG).map f = g := by
      rintro W g ⟨Y, f, α, hf, hcomp⟩
      exact ⟨Y, f, hf, α, hcomp.symm⟩
    let y : Presieve.FamilyOfElements F.obj (R : Presieve ((contActionPullback resG).obj X)) :=
      fun W g hg ↦
        let hY := (hfac g hg).choose_spec
        let f := hY.choose
        let hf := hY.choose_spec
        let hSf := hf.choose
        let α := hf.choose_spec.choose
        F.obj.map α.op (x f hSf)
    have hy_val : ∀ {W : ContAction FintypeCat.{u} G₂} {Y : ContAction FintypeCat.{u} G₁}
        (f : Y ⟶ X) (hf : S f) (α : W ⟶ (contActionPullback resG).obj Y)
        (hg : R (α ≫ (contActionPullback resG).map f)),
        y (α ≫ (contActionPullback resG).map f) hg = F.obj.map α.op (x f hf) := fun f hf α hg ↦ by
      dsimp only [y]
      exact hwell _ _ f hf _ α (hfac _ hg).choose_spec.choose_spec.choose_spec.choose_spec
    have hy_comp : y.Compatible := fun W₁ W₂ Z g₁ g₂ h₁ h₂ hh₁ hh₂ heq ↦ by
      obtain ⟨Y₁, f₁, hf₁, α₁, rfl⟩ := hfac h₁ hh₁
      obtain ⟨Y₂, f₂, hf₂, α₂, rfl⟩ := hfac h₂ hh₂
      rw [hy_val f₁ hf₁ α₁ hh₁, hy_val f₂ hf₂ α₂ hh₂]
      change (F.obj.map α₁.op ≫ F.obj.map g₁.op) (x f₁ hf₁) =
        (F.obj.map α₂.op ≫ F.obj.map g₂.op) (x f₂ hf₂)
      rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
      exact hwell f₁ hf₁ f₂ hf₂ (g₁ ≫ α₁) (g₂ ≫ α₂) (by rw [Category.assoc, Category.assoc, heq])
    obtain ⟨s, hs, huniq⟩ := hF R hR y hy_comp
    refine ⟨s, fun Y f hf ↦ ?_, fun u hu ↦ huniq u fun W g hg ↦ ?_⟩
    · have hRf : R ((contActionPullback resG).map f) :=
        Sieve.image_mem_functorPushforward (contActionPullback resG) S hf
      have h1 := hs ((contActionPullback resG).map f) hRf
      have hRf' : R (𝟙 ((contActionPullback resG).obj Y) ≫ (contActionPullback resG).map f) := by
        simpa only [Category.id_comp] using hRf
      have h2 := hy_val f hf (𝟙 ((contActionPullback resG).obj Y)) hRf'
      have h3 : y (𝟙 ((contActionPullback resG).obj Y) ≫ (contActionPullback resG).map f) hRf' =
          y ((contActionPullback resG).map f) hRf := by
        congr 1
      rw [h3, op_id, F.obj.map_id, types_id_apply] at h2
      exact h1.trans h2
    · obtain ⟨Y, f, hf, α, rfl⟩ := hfac g hg
      rw [hy_val f hf α hg, op_comp, F.obj.map_comp]
      exact congrArg (F.obj.map α.op) (hu f hf)

instance isContinuous_restrictEquivGaloisRight {H G₁ G₂ : Type u} [Group H]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] (resG : G₂ →ₜ* G₁) :
    (restrictEquivGaloisRight (H := H) resG).IsContinuous
      (equivGaloisTopology H G₁) (equivGaloisTopology H G₂) where
  op_comp_isSheaf_of_types F := by
    rw [isSheaf_equivGaloisTopology_iff]
    have hF : Presieve.IsSheaf (galoisTopology G₂) ((forgetEquivGalois H G₂).op ⋙ F.obj) :=
      (isSheaf_equivGaloisTopology_iff H G₂ F.obj).mp ((isSheaf_iff_isSheaf_of_type _ _).mp F.2)
    have heq : (forgetEquivGalois H G₁).op ⋙ (restrictEquivGaloisRight (H := H) resG).op ⋙ F.obj =
        (contActionPullback resG).op ⋙ ((forgetEquivGalois H G₂).op ⋙ F.obj) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
        simp only [Functor.comp_obj, Functor.comp_map]
        rfl
    rw [heq]
    exact (contActionPullback resG).op_comp_isSheaf_of_types (galoisTopology G₁) (galoisTopology G₂)
      ⟨(forgetEquivGalois H G₂).op ⋙ F.obj, (isSheaf_iff_isSheaf_of_type _ _).mpr hF⟩

end EquivGaloisFunctoriality

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
