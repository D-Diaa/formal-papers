module

public import PaperLib.AlgebraicGeometry.Rigid.GRingedSpace

import PaperLib.Topology.Sheaves.GTopology.Sheaf
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Locally G-Ringed Spaces, Open Subspaces, and One-Point Spaces

Category- and sheaf-theoretic infrastructure for locally $G$-ringed spaces over a commutative ring
$K$, independent of affinoid algebras. Building on
`PaperLib.AlgebraicGeometry.Rigid.GRingedSpace`, we define locally $G$-ringed spaces and their
local morphisms, admissible open subspaces with universal property and functorial restriction
isomorphisms (`restrictTopIso`, `restrictRestrictIso`, `restrictComapIsoOfIso`), and the one-point
constant-sheaf construction together with non-vacuity and negative witnesses separating $G$-ringed
and locally $G$-ringed spaces and local vs. non-local morphisms.

## Main declarations

* `TauCeti.LocallyGRingedSpace`, `LocallyGRingedSpace.Hom`, `LocallyGRingedSpace.instCategory`,
  `LocallyGRingedSpace.Hom.globalSectionsAlgHom`, `LocallyGRingedSpace.isoOfGRingedSpaceIso`,
  `LocallyGRingedSpace.globalSectionsAlgEquivOfIso`, `LocallyGRingedSpace.homeomorphOfIso`
* `TauCeti.LocallyGRingedSpace.restrict`, `LocallyGRingedSpace.ofRestrict`,
  `LocallyGRingedSpace.liftOfRestrict`, `LocallyGRingedSpace.liftOfRestrict_comp_ofRestrict`,
  `LocallyGRingedSpace.existsUnique_lift_ofRestrict`, `LocallyGRingedSpace.restrictTopIso`,
  `LocallyGRingedSpace.restrictRestrictIso`, `LocallyGRingedSpace.restrictComapIsoOfIso`
* `TauCeti.GRingedSpace.singlePointPresheaf`, `GRingedSpace.isSheaf_singlePointPresheaf`,
  `GRingedSpace.singlePoint`, `GRingedSpace.singlePointGlobalSectionsAlgEquiv`,
  `GRingedSpace.singlePointStalkAlgEquiv`, `GRingedSpace.singlePointHom`,
  `LocallyGRingedSpace.singlePoint`
* `TauCeti.isLocalRing_stalk_singlePoint_rat`,
  `TauCeti.not_isLocalRing_stalk_singlePoint_ratProd`,
  `TauCeti.exists_nonlocal_hom_between_locallyGRingedSpaces`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace TauCeti

open GTopology GTopology.ContinuousMap

/-! ### Section 1: Locally G-Ringed Spaces over $K$ -/

section LocallyGRingedSpace
variable (K : Type v) [CommRing K]

/-- A locally $G$-ringed space over a commutative ring $K$: a $G$-ringed space whose stalk
$\mathcal{O}_{X, x}$ is a local ring at every point $x \in |X|$. -/
structure LocallyGRingedSpace extends GRingedSpace.{u, v} K where
  /-- Every stalk of a locally $G$-ringed space is a local ring. -/
  isLocalRing : ∀ x : carrier, IsLocalRing (toGRingedSpace.stalk x)

attribute [instance] LocallyGRingedSpace.isLocalRing

namespace LocallyGRingedSpace
variable {K}

/-- View a locally $G$-ringed space as its underlying type of points. -/
instance instCoeSort : CoeSort (LocallyGRingedSpace.{u, v} K) (Type u) :=
  ⟨fun X ↦ X.toGRingedSpace.carrier⟩

/-- Every stalk of a locally $G$-ringed space is a local ring. -/
instance instIsLocalRingStalk (X : LocallyGRingedSpace.{u, v} K) (x : X) :
    IsLocalRing (X.toGRingedSpace.stalk x) := X.isLocalRing x

/-- A morphism of locally $G$-ringed spaces over $K$: a morphism of $G$-ringed spaces whose
induced stalk homomorphisms are local ring homomorphisms at every point. -/
@[ext]
structure Hom (X Y : LocallyGRingedSpace.{u, v} K) where
  /-- The underlying morphism of $G$-ringed spaces. -/
  toHom : X.toGRingedSpace ⟶ Y.toGRingedSpace
  /-- Each induced stalk homomorphism is a local ring homomorphism. -/
  isLocalHom_stalkAlgHom : ∀ x : X, IsLocalHom (toHom.stalkAlgHom x)

private lemma isUnit_of_isUnit_eqToHom {R S : CommRingCat.{u}} (h : R = S) {a : R}
    (ha : IsUnit ((eqToHom h : R ⟶ S) a)) : IsUnit a := by subst h; exact ha

/-- Category structure on locally $G$-ringed spaces over $K$. -/
instance instCategory : Category (LocallyGRingedSpace.{u, v} K) where
  Hom := Hom
  id X :=
    { toHom := 𝟙 X.toGRingedSpace
      isLocalHom_stalkAlgHom := fun x ↦ ⟨fun _ ha ↦ by
        rw [GRingedSpace.Hom.stalkAlgHom_id_apply] at ha
        exact isUnit_of_isUnit_eqToHom _ ha⟩ }
  comp f g :=
    { toHom := f.toHom ≫ g.toHom
      isLocalHom_stalkAlgHom := fun x ↦ ⟨fun _ ha ↦ by
        rw [GRingedSpace.Hom.stalkAlgHom_comp_apply] at ha
        exact isUnit_of_isUnit_eqToHom _
          ((g.isLocalHom_stalkAlgHom (f.toHom.base x)).map_nonunit _
            ((f.isLocalHom_stalkAlgHom x).map_nonunit _ ha))⟩ }
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- The underlying $G$-ringed space morphism of the identity on `X` is the identity on
`X.toGRingedSpace`. -/
@[simp, grind =] theorem id_toHom (X : LocallyGRingedSpace.{u, v} K) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.toGRingedSpace := (rfl)

/-- The underlying $G$-ringed space morphism of a composite `f ≫ g` is `f.toHom ≫ g.toHom`. -/
@[simp, grind =] theorem comp_toHom {X Y Z : LocallyGRingedSpace.{u, v} K} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := (rfl)

/-- Every morphism of locally $G$-ringed spaces induces a local stalk homomorphism. -/
instance instIsLocalHomStalkAlgHom {X Y : LocallyGRingedSpace.{u, v} K} (f : X ⟶ Y) (x : X) :
    IsLocalHom (f.toHom.stalkAlgHom x) := f.isLocalHom_stalkAlgHom x

namespace Hom

/-- The $K$-algebra homomorphism on global sections induced by a morphism `f : X ⟶ Y`. -/
noncomputable def globalSectionsAlgHom {X Y : LocallyGRingedSpace.{u, v} K} (f : X ⟶ Y) :
    (Y.toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) →ₐ[K]
      (X.toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) := f.toHom.globalSectionsAlgHom

/-- Definitional unfolding of `f.globalSectionsAlgHom` via `f.toHom.globalSectionsAlgHom`. -/
theorem globalSectionsAlgHom_def {X Y : LocallyGRingedSpace.{u, v} K} (f : X ⟶ Y) :
    f.globalSectionsAlgHom = f.toHom.globalSectionsAlgHom := (rfl)

/-- The identity morphism induces the identity $K$-algebra homomorphism on global sections. -/
@[simp, grind =] theorem globalSectionsAlgHom_id (X : LocallyGRingedSpace.{u, v} K) :
    (𝟙 X : X ⟶ X).globalSectionsAlgHom = AlgHom.id K _ :=
  GRingedSpace.Hom.globalSectionsAlgHom_id X.toGRingedSpace

/-- Global-section pullback is contravariantly functorial under composition of morphisms. -/
@[simp, grind =] theorem globalSectionsAlgHom_comp {X Y Z : LocallyGRingedSpace.{u, v} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).globalSectionsAlgHom = f.globalSectionsAlgHom.comp g.globalSectionsAlgHom :=
  GRingedSpace.Hom.globalSectionsAlgHom_comp f.toHom g.toHom

end Hom

section IsoAPI
variable {X Y : LocallyGRingedSpace.{u, v} K}

private def toGRingedSpaceIso (e : X ≅ Y) : X.toGRingedSpace ≅ Y.toGRingedSpace :=
  ⟨e.hom.toHom, e.inv.toHom, congrArg Hom.toHom e.hom_inv_id, congrArg Hom.toHom e.inv_hom_id⟩

/-- Lift an isomorphism of underlying $G$-ringed spaces to an isomorphism in
`LocallyGRingedSpace K` (every stalk isomorphism is automatically a local homomorphism). -/
@[expose] def isoOfGRingedSpaceIso (e : X.toGRingedSpace ≅ Y.toGRingedSpace) : X ≅ Y where
  hom :=
    { toHom := e.hom
      isLocalHom_stalkAlgHom := fun x ↦ ⟨fun a ha ↦ by
        rw [← GRingedSpace.stalkAlgEquivOfIso_apply e x a] at ha
        simpa only [AlgEquiv.symm_apply_apply] using
          ha.map (GRingedSpace.stalkAlgEquivOfIso e x).symm⟩ }
  inv :=
    { toHom := e.inv
      isLocalHom_stalkAlgHom := fun y ↦ ⟨fun a ha ↦ by
        change IsUnit (e.symm.hom.stalkAlgHom y a) at ha
        rw [← GRingedSpace.stalkAlgEquivOfIso_apply e.symm y a] at ha
        simpa only [AlgEquiv.symm_apply_apply] using
          ha.map (GRingedSpace.stalkAlgEquivOfIso e.symm y).symm⟩ }
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The underlying forward $G$-ringed space morphism of `isoOfGRingedSpaceIso e` is `e.hom`. -/
@[simp, grind =] theorem isoOfGRingedSpaceIso_hom_toHom
    (e : X.toGRingedSpace ≅ Y.toGRingedSpace) :
    (isoOfGRingedSpaceIso e).hom.toHom = e.hom := (rfl)

/-- The underlying inverse $G$-ringed space morphism of `isoOfGRingedSpaceIso e` is `e.inv`. -/
@[simp, grind =] theorem isoOfGRingedSpaceIso_inv_toHom
    (e : X.toGRingedSpace ≅ Y.toGRingedSpace) :
    (isoOfGRingedSpaceIso e).inv.toHom = e.inv := (rfl)

/-- The $K$-algebra isomorphism on global sections induced by an isomorphism `e : X ≅ Y`. -/
noncomputable def globalSectionsAlgEquivOfIso (e : X ≅ Y) :
    (Y.toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) ≃ₐ[K]
      (X.toGRingedSpace.sheaf.obj.obj (op ⊤) : Type u) :=
  GRingedSpace.globalSectionsAlgEquivOfIso (toGRingedSpaceIso e)

/-- Forward evaluation of `globalSectionsAlgEquivOfIso e` agrees with
`e.hom.globalSectionsAlgHom`. -/
@[simp, grind =] theorem globalSectionsAlgEquivOfIso_apply (e : X ≅ Y)
    (s : Y.toGRingedSpace.sheaf.obj.obj (op ⊤)) :
    globalSectionsAlgEquivOfIso e s = e.hom.globalSectionsAlgHom s :=
  GRingedSpace.globalSectionsAlgEquivOfIso_apply (toGRingedSpaceIso e) s

/-- Inverse evaluation of `globalSectionsAlgEquivOfIso e` agrees with
`e.inv.globalSectionsAlgHom`. -/
@[simp, grind =] theorem globalSectionsAlgEquivOfIso_symm_apply (e : X ≅ Y)
    (s : X.toGRingedSpace.sheaf.obj.obj (op ⊤)) :
    (globalSectionsAlgEquivOfIso e).symm s = e.inv.globalSectionsAlgHom s :=
  GRingedSpace.globalSectionsAlgEquivOfIso_symm_apply (toGRingedSpaceIso e) s

/-- The G-topology homeomorphism induced by an isomorphism `e : X ≅ Y`. -/
def homeomorphOfIso (e : X ≅ Y) : PaperLib.GTopology.Homeomorph X.gTopology Y.gTopology :=
  GRingedSpace.homeomorphOfIso (toGRingedSpaceIso e)

/-- Forward evaluation of `homeomorphOfIso e` agrees with `e.hom.toHom.base`. -/
@[simp, grind =] theorem homeomorphOfIso_apply (e : X ≅ Y) (x : X) :
    homeomorphOfIso e x = e.hom.toHom.base x :=
  GRingedSpace.homeomorphOfIso_apply (toGRingedSpaceIso e) x

/-- Inverse evaluation of `homeomorphOfIso e` agrees with `e.inv.toHom.base`. -/
@[simp, grind =] theorem homeomorphOfIso_symm_apply (e : X ≅ Y) (y : Y) :
    (homeomorphOfIso e).symm y = e.inv.toHom.base y :=
  GRingedSpace.homeomorphOfIso_symm_apply (toGRingedSpaceIso e) y

end IsoAPI

/-! ### Section 2: Admissible Open Subspaces of Locally G-Ringed Spaces -/

section Restrict
variable (X : LocallyGRingedSpace.{u, v} K) (U : X.Opens)

/-- The admissible open subspace `X.restrict U` of a locally $G$-ringed space `X`. -/
noncomputable abbrev restrict : LocallyGRingedSpace.{u, v} K where
  toGRingedSpace := X.toGRingedSpace.restrict U
  isLocalRing x := (X.toGRingedSpace.stalkOfRestrictAlgEquiv U x).toRingEquiv.isLocalRing

/-- The canonical inclusion morphism `X.ofRestrict U : X.restrict U ⟶ X` of locally $G$-ringed
spaces. -/
@[expose] noncomputable def ofRestrict : X.restrict U ⟶ X where
  toHom := X.toGRingedSpace.ofRestrict U
  isLocalHom_stalkAlgHom x := ⟨fun _ ha ↦ by
    have hpt : (X.toGRingedSpace.ofRestrict U).base x = x.1 := by
      rw [GRingedSpace.ofRestrict_base, coe_restrictInclusion]
    rw [X.toGRingedSpace.ofRestrict_stalkAlgHom_eq U x hpt] at ha
    exact isUnit_of_isUnit_eqToHom _ (by
      simpa only [AlgEquiv.symm_apply_apply] using
        ha.map (X.toGRingedSpace.stalkOfRestrictAlgEquiv U x).symm)⟩

/-- The underlying $G$-ringed space morphism of `X.ofRestrict U` is
`X.toGRingedSpace.ofRestrict U`. -/
@[simp, grind =] theorem ofRestrict_toHom :
    (X.ofRestrict U).toHom = X.toGRingedSpace.ofRestrict U := (rfl)

/-- Universal factorization of a morphism `g : Z ⟶ X` of locally $G$-ringed spaces whose image lies
in `X.opensEmbedding U` through `X.ofRestrict U`. -/
@[expose] noncomputable def liftOfRestrict {Z : LocallyGRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.toHom.base z ∈ X.opensEmbedding U) : Z ⟶ X.restrict U where
  toHom := X.toGRingedSpace.liftOfRestrict U g.toHom hg
  isLocalHom_stalkAlgHom z := ⟨fun a ha ↦ by
    let f := X.toGRingedSpace.liftOfRestrict U g.toHom hg
    let i := X.toGRingedSpace.ofRestrict U
    have hcomp : f ≫ i = g.toHom := X.toGRingedSpace.liftOfRestrict_comp_ofRestrict U g.toHom hg
    have hpt : i.base (f.base z) = (f.base z).1 := by
      rw [GRingedSpace.ofRestrict_base, coe_restrictInclusion]
    let eqv := X.toGRingedSpace.stalkOfRestrictAlgEquiv U (f.base z)
    let b : X.toGRingedSpace.stalk (g.toHom.base z) :=
      (eqToHom (by rw [← hcomp, GRingedSpace.comp_base, coe_comp, Function.comp_apply, hpt]) :
        X.toGRingedSpace.stalk (f.base z).1 ⟶ X.toGRingedSpace.stalk (g.toHom.base z)) (eqv.symm a)
    have hfac : g.toHom.stalkAlgHom z b = f.stalkAlgHom z a := by
      have h1 : g.toHom.stalkAlgHom z b = (eqToHom (by
          rw [← hcomp, GRingedSpace.comp_base, coe_comp, Function.comp_apply, hpt]) ≫
          g.toHom.stalkMap z) (eqv.symm a) := by
        rw [ConcreteCategory.comp_apply]
        exact DFunLike.congr_fun (g.toHom.stalkAlgHom_def z) b
      rw [h1, GRingedSpace.stalkMap_comp_eq hcomp z (f.base z).1 hpt]
      simp only [ConcreteCategory.comp_apply]
      have h2 : f.stalkMap z (i.stalkMap (f.base z) ((eqToHom (by rw [hpt]) :
          X.toGRingedSpace.stalk (f.base z).1 ⟶ X.toGRingedSpace.stalk (i.base (f.base z)))
            (eqv.symm a))) =
          f.stalkAlgHom z (i.stalkAlgHom (f.base z) ((eqToHom (by rw [hpt]) :
            X.toGRingedSpace.stalk (f.base z).1 ⟶ X.toGRingedSpace.stalk (i.base (f.base z)))
              (eqv.symm a))) := by
        rw [← DFunLike.congr_fun (f.stalkAlgHom_def z),
          ← DFunLike.congr_fun (i.stalkAlgHom_def (f.base z))]
        rfl
      rw [h2, X.toGRingedSpace.ofRestrict_stalkAlgHom_eq U (f.base z) hpt,
        ← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
      exact congrArg (f.stalkAlgHom z) (eqv.apply_symm_apply a)
    rw [← hfac] at ha
    simpa only [eqv.apply_symm_apply] using
      (isUnit_of_isUnit_eqToHom _ ((g.isLocalHom_stalkAlgHom z).map_nonunit b ha)).map eqv⟩

/-- The underlying $G$-ringed space morphism of `X.liftOfRestrict U g hg` is
`X.toGRingedSpace.liftOfRestrict U g.toHom hg`. -/
@[simp, grind =] theorem liftOfRestrict_toHom {Z : LocallyGRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.toHom.base z ∈ X.opensEmbedding U) :
    (X.liftOfRestrict U g hg).toHom = X.toGRingedSpace.liftOfRestrict U g.toHom hg := (rfl)

/-- Composing the lift `X.liftOfRestrict U g hg` with the open inclusion `X.ofRestrict U`
recovers `g`. -/
@[simp, grind =] theorem liftOfRestrict_comp_ofRestrict {Z : LocallyGRingedSpace.{u, v} K}
    (g : Z ⟶ X) (hg : ∀ z : Z, g.toHom.base z ∈ X.opensEmbedding U) :
    X.liftOfRestrict U g hg ≫ X.ofRestrict U = g :=
  Hom.ext (X.toGRingedSpace.liftOfRestrict_comp_ofRestrict U g.toHom hg)

/-- Universal property of an admissible open subspace of a locally $G$-ringed space. -/
theorem existsUnique_lift_ofRestrict {Z : LocallyGRingedSpace.{u, v} K} (g : Z ⟶ X)
    (hg : ∀ z : Z, g.toHom.base z ∈ X.opensEmbedding U) :
    ∃! h : Z ⟶ X.restrict U, h ≫ X.ofRestrict U = g := by
  refine ⟨X.liftOfRestrict U g hg, X.liftOfRestrict_comp_ofRestrict U g hg, fun h hh ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := X.toGRingedSpace.existsUnique_lift_ofRestrict U g.toHom hg
  exact Hom.ext ((huniq h.toHom (congrArg Hom.toHom hh)).trans
    (huniq (X.toGRingedSpace.liftOfRestrict U g.toHom hg)
      (X.toGRingedSpace.liftOfRestrict_comp_ofRestrict U g.toHom hg)).symm)

end Restrict

/-- Canonical isomorphism `X.restrict ⊤ ≅ X` in `LocallyGRingedSpace K`. -/
noncomputable def restrictTopIso (X : LocallyGRingedSpace.{u, v} K) : X.restrict ⊤ ≅ X :=
  let h : PaperLib.GTopology.Homeomorph (X.gTopology.restrict ⊤) X.gTopology :=
    { toContinuousMap := X.gTopology.restrictInclusion ⊤
      invContinuousMap := (GTopology.ContinuousMap.id X.gTopology).codRestrict fun x ↦ by
        rw [coe_id, id_eq, X.gTopology.map_top]; exact Set.mem_univ x
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ by simp }
  have hobj (V : X.Opens) :
      V = (h.toContinuousMap.comapFunctor.obj V : Set.Iic (⊤ : X.Opens)).1 := by
    simp only [h, comapFunctor_obj, coe_restrictInclusion_comap, inf_top_eq]
  isoOfGRingedSpaceIso (GRingedSpace.isoOfHomeomorph h (NatIso.ofComponents
    (fun V ↦ eqToIso (congrArg (fun A : X.Opens ↦ X.sheaf.obj.obj (op A)) (hobj V.unop)))
    (fun {V W} f ↦ by
      change X.sheaf.obj.map f ≫ eqToHom (congrArg X.sheaf.obj.obj (congrArg op (hobj W.unop))) =
        eqToHom (congrArg X.sheaf.obj.obj (congrArg op (hobj V.unop))) ≫
          X.sheaf.obj.map (homOfLE (Subtype.coe_le_coe.mpr
            (h.toContinuousMap.comapFunctor.monotone (leOfHom f.unop)))).op
      rw [← eqToHom_map X.sheaf.obj (congrArg op (hobj W.unop)),
        ← eqToHom_map X.sheaf.obj (congrArg op (hobj V.unop)),
        ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (Subsingleton.elim _ _))))

/-- Transitivity isomorphism `(X.restrict U).restrict ⟨V, hVU⟩ ≅ X.restrict V` in
`LocallyGRingedSpace K` for nested admissible opens `V ≤ U`. -/
noncomputable def restrictRestrictIso (X : LocallyGRingedSpace.{u, v} K) {U V : X.Opens}
    (hVU : V ≤ U) : (X.restrict U).restrict ⟨V, hVU⟩ ≅ X.restrict V :=
  let h : PaperLib.GTopology.Homeomorph ((X.gTopology.restrict U).restrict ⟨V, hVU⟩)
      (X.gTopology.restrict V) :=
    { toContinuousMap :=
        ((X.gTopology.restrictInclusion U).comp
            ((X.gTopology.restrict U).restrictInclusion ⟨V, hVU⟩)).codRestrict fun x ↦ by
          rw [coe_comp, Function.comp_apply, coe_restrictInclusion, coe_restrictInclusion]
          exact GRingedSpace.mem_opensEmbedding_of_restrict x.2
      invContinuousMap :=
        { toFun := fun x ↦ ⟨⟨x.1, X.opensEmbedding.monotone hVU x.2⟩,
            by rw [restrictEmbedding_apply]; exact x.2⟩
          comap := fun W ↦ ⟨W.1.1, W.2⟩
          coe_comap' := fun _ ↦ by ext _; simp only [restrictEmbedding_apply, Set.mem_preimage]
          covers_comap := fun hS ↦ by
            rw [restrict_covers_iff] at hS ⊢; rw [restrict_covers_iff] at hS
            simpa only [Set.image_image] using hS }
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (by simp))
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have hobj (W : Set.Iic V) : W.1 = ((h.toContinuousMap.comapFunctor.obj W).1).1 := by
    simp only [h, comapFunctor_obj, codRestrict_comap, comap_comp, Function.comp_apply,
      coe_restrictInclusion_comap, Set.Iic.coe_inf,
      inf_eq_left.mpr (W.2.trans hVU), inf_eq_left.mpr W.2]
  isoOfGRingedSpaceIso (GRingedSpace.isoOfHomeomorph h (NatIso.ofComponents
    (fun W ↦ eqToIso (congrArg (fun A : X.Opens ↦ X.sheaf.obj.obj (op A)) (hobj W.unop)))
    (fun {W₁ W₂} f ↦ by
      change X.sheaf.obj.map (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f.unop))).op ≫
          eqToHom (congrArg X.sheaf.obj.obj (congrArg op (hobj W₂.unop))) =
        eqToHom (congrArg X.sheaf.obj.obj (congrArg op (hobj W₁.unop))) ≫
          X.sheaf.obj.map (homOfLE (Subtype.coe_le_coe.mpr (Subtype.coe_le_coe.mpr
            (h.toContinuousMap.comapFunctor.monotone (leOfHom f.unop))))).op
      rw [← eqToHom_map X.sheaf.obj (congrArg op (hobj W₂.unop)),
        ← eqToHom_map X.sheaf.obj (congrArg op (hobj W₁.unop)),
        ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (Subsingleton.elim _ _))))

private lemma isIso_c_app_of_iso {X' X : LocallyGRingedSpace.{u, v} K} (e : X' ≅ X) (V : X.Opens) :
    IsIso (e.hom.toHom.c.app (op V)) := by
  have hinv_hom : e.inv.toHom ≫ e.hom.toHom = 𝟙 X.toGRingedSpace :=
    (comp_toHom e.inv e.hom).symm.trans ((congrArg Hom.toHom e.inv_hom_id).trans (id_toHom X))
  have hhom_inv : e.hom.toHom ≫ e.inv.toHom = 𝟙 X'.toGRingedSpace :=
    (comp_toHom e.hom e.inv).symm.trans ((congrArg Hom.toHom e.hom_inv_id).trans (id_toHom X'))
  have hV : e.inv.toHom.base.comapFunctor.op.obj (e.hom.toHom.base.comapFunctor.op.obj (op V)) =
      op V := by
    simp only [Functor.op_obj, comapFunctor_obj]
    have hcomp : e.hom.toHom.base.comp e.inv.toHom.base = GTopology.ContinuousMap.id X.gTopology :=
      (GRingedSpace.comp_base e.inv.toHom e.hom.toHom).symm.trans
        ((congrArg GRingedSpace.Hom.base hinv_hom).trans (GRingedSpace.id_base X.toGRingedSpace))
    have h' := congrFun (congrArg GTopology.ContinuousMap.comap hcomp) V
    simp only [comap_comp, Function.comp_apply, comap_id, id_eq] at h'
    exact congrArg op h'
  refine ⟨⟨e.inv.toHom.c.app (e.hom.toHom.base.comapFunctor.op.obj (op V)) ≫
      eqToHom (congrArg X.sheaf.obj.obj hV), ?_, ?_⟩⟩
  · have hc := NatTrans.congr_app (GRingedSpace.hom_c_eq_of_eq hinv_hom) (op V)
    rw [NatTrans.comp_app, GRingedSpace.comp_c_app, GRingedSpace.id_c, eqToHom_app, eqToHom_app]
      at hc
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl] using
      congrArg (· ≫ (eqToHom (by simp) :
        (((𝟙 X.toGRingedSpace : X.toGRingedSpace ⟶ X.toGRingedSpace).base.comapFunctor.op) ⋙
          X.sheaf.obj).obj (op V) ⟶ X.sheaf.obj.obj (op V))) hc
  · have hc := NatTrans.congr_app (GRingedSpace.hom_c_eq_of_eq hhom_inv)
      (e.hom.toHom.base.comapFunctor.op.obj (op V))
    rw [NatTrans.comp_app, GRingedSpace.comp_c_app, GRingedSpace.id_c, eqToHom_app, eqToHom_app]
      at hc
    rw [Category.assoc, ← eqToHom_naturality (fun A : X.Opensᵒᵖ ↦ e.hom.toHom.c.app A) hV,
      ← Category.assoc]
    have hc' := congrArg (· ≫ (eqToHom (by simp) :
      (((𝟙 X'.toGRingedSpace : X'.toGRingedSpace ⟶ X'.toGRingedSpace).base.comapFunctor.op) ⋙
        X'.sheaf.obj).obj (e.hom.toHom.base.comapFunctor.op.obj (op V)) ⟶
        X'.sheaf.obj.obj (e.hom.toHom.base.comapFunctor.op.obj (op V)))) hc
    change (e.inv.toHom.c.app (e.hom.toHom.base.comapFunctor.op.obj (op V)) ≫
      e.hom.toHom.c.app (e.inv.toHom.base.comapFunctor.op.obj
        (e.hom.toHom.base.comapFunctor.op.obj (op V)))) ≫ eqToHom _ =
      𝟙 (X'.sheaf.obj.obj (e.hom.toHom.base.comapFunctor.op.obj (op V)))
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl] using hc'

/-- Transport of admissible open subspaces along an isomorphism `e : X' ≅ X` of locally $G$-ringed
spaces: `X'.restrict (e.hom.toHom.base.comap U) ≅ X.restrict U`. -/
noncomputable def restrictComapIsoOfIso {X' X : LocallyGRingedSpace.{u, v} K} (e : X' ≅ X)
    (U : X.Opens) : X'.restrict (e.hom.toHom.base.comap U) ≅ X.restrict U :=
  have hleft : ∀ x : X', e.inv.toHom.base (e.hom.toHom.base x) = x := fun x ↦ by
    have h1 := (homeomorphOfIso e).symm_apply_apply x
    rwa [homeomorphOfIso_apply, homeomorphOfIso_symm_apply] at h1
  have hright : ∀ y : X, e.hom.toHom.base (e.inv.toHom.base y) = y := fun y ↦ by
    have h1 := (homeomorphOfIso e).apply_symm_apply y
    rwa [homeomorphOfIso_symm_apply, homeomorphOfIso_apply] at h1
  let h : PaperLib.GTopology.Homeomorph (X'.gTopology.restrict (e.hom.toHom.base.comap U))
      (X.gTopology.restrict U) :=
    { toContinuousMap := (e.hom.toHom.base.comp (X'.gTopology.restrictInclusion _)).codRestrict
        fun x ↦ by
          rw [coe_comp, Function.comp_apply, coe_restrictInclusion]
          exact Set.mem_preimage.mp ((Set.ext_iff.mp (e.hom.toHom.base.coe_comap U) x.1).mp x.2)
      invContinuousMap := (e.inv.toHom.base.comp (X.gTopology.restrictInclusion U)).codRestrict
        fun y ↦ by
          rw [coe_comp, Function.comp_apply, coe_restrictInclusion, e.hom.toHom.base.coe_comap,
            Set.mem_preimage, hright y.1]
          exact y.2
      left_inv := fun x ↦ Subtype.ext (by
        simpa only [coe_comp, Function.comp_apply, coe_codRestrict_apply,
          coe_restrictInclusion] using hleft x.1)
      right_inv := fun y ↦ Subtype.ext (by
        simpa only [coe_comp, Function.comp_apply, coe_codRestrict_apply,
          coe_restrictInclusion] using hright y.1) }
  have hobj (W : Set.Iic U) :
      (h.toContinuousMap.comapFunctor.obj W).1 = e.hom.toHom.base.comapFunctor.obj W.1 := by
    rw [comapFunctor_obj, comapFunctor_obj]
    have hc : (h.toContinuousMap.comap W).1 =
        ((e.hom.toHom.base.comp (X'.gTopology.restrictInclusion _)).comap W.1).1 :=
      congrArg Subtype.val (codRestrict_comap _ _ W)
    rw [hc, comap_comp, Function.comp_apply, coe_restrictInclusion_comap]
    exact inf_eq_left.mpr (e.hom.toHom.base.monotone_comap W.2)
  isoOfGRingedSpaceIso (GRingedSpace.isoOfHomeomorph h
    (NatIso.ofComponents
      (fun W ↦
        have := isIso_c_app_of_iso e W.unop.1
        (asIso (e.hom.toHom.c.app (op W.unop.1))).trans
          (eqToIso (congrArg (fun A : X'.Opens ↦ X'.sheaf.obj.obj (op A)) (hobj W.unop).symm)))
      (fun {W₁ W₂} f ↦ by
        have hnat' := congrArg (· ≫ eqToHom (congrArg (fun A : X'.Opens ↦ X'.sheaf.obj.obj (op A))
          (hobj W₂.unop).symm))
          (e.hom.toHom.c.naturality (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f.unop))).op)
        dsimp only [Iso.trans_hom, asIso_hom, eqToIso.hom]
        change X.sheaf.obj.map (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f.unop))).op ≫
            (e.hom.toHom.c.app (op W₂.unop.1) ≫
              eqToHom (congrArg (fun A : X'.Opens ↦ X'.sheaf.obj.obj (op A))
                (hobj W₂.unop).symm)) =
          (e.hom.toHom.c.app (op W₁.unop.1) ≫
            eqToHom (congrArg (fun A : X'.Opens ↦ X'.sheaf.obj.obj (op A))
              (hobj W₁.unop).symm)) ≫
            X'.sheaf.obj.map (homOfLE (Subtype.coe_le_coe.mpr
              (h.toContinuousMap.comapFunctor.monotone (leOfHom f.unop)))).op
        rw [← Category.assoc, hnat', Category.assoc, Category.assoc]
        refine congrArg (e.hom.toHom.c.app (op W₁.unop.1) ≫ ·) ?_
        dsimp only [Functor.comp_map]
        rw [← eqToHom_map X'.sheaf.obj (congrArg op (hobj W₂.unop).symm),
          ← eqToHom_map X'.sheaf.obj (congrArg op (hobj W₁.unop).symm),
          ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (Subsingleton.elim _ _))))

end LocallyGRingedSpace
end LocallyGRingedSpace

/-! ### Section 3: One-Point Constant Sheaf Space and Non-Vacuity Witnesses -/

section SinglePoint

private lemma isSheaf_commAlgCat_of_forget {X : Type u} {B : Type u} [SemilatticeInf B] [OrderTop B]
    {ι : B ↪o Set X} {G : GTopology ι} {K : Type v} [CommRing K] (P : Bᵒᵖ ⥤ CommAlgCat.{u} K)
    (h : Presieve.IsSheaf G.grothendieckTopology (P ⋙ forget (CommAlgCat.{u} K))) :
    Presheaf.IsSheaf G.grothendieckTopology P := by
  let _ : HasLimitsOfSize.{u, u} (AlgCat.{u} K) := AlgCat.hasLimitsOfSize.{u, u, _}
  have : ReflectsLimitsOfSize.{u, u} (forget (AlgCat.{u} K)) :=
    reflectsLimits_of_reflectsIsomorphisms
  have halg := (PaperLib.GTopology.isSheaf_iff_isSheaf_comp_type G (forget (AlgCat.{u} K))
    (P ⋙ forget₂ _ (AlgCat.{u} K))).mpr h
  rw [Presheaf.isSheaf_iff_isLimit] at halg ⊢; intro _ S hS; obtain ⟨hc⟩ := halg S hS
  exact ⟨IsLimit.ofFaithful (forget₂ (CommAlgCat.{u} K) (AlgCat.{u} K)) hc
    (fun s ↦ CommAlgCat.ofHom (hc.lift ((forget₂ _ _).mapCone s)).hom) (fun _ ↦ rfl)⟩

namespace GRingedSpace

section SinglePointConst
variable (K : Type v) [CommRing K] (R : Type u) [CommRing R] [Algebra K R]

/-- Constant-ring presheaf on `TopologicalSpace.Opens PUnit.{u + 1}` assigning
`PLift (PUnit.unit ∈ U) → R` to each open `U`. -/
@[expose] def singlePointPresheaf :
    (TopologicalSpace.Opens PUnit.{u + 1})ᵒᵖ ⥤ CommAlgCat.{u} K where
  obj U := CommAlgCat.of K (PLift (PUnit.unit ∈ (U.unop : Set PUnit.{u + 1})) → R)
  map f := CommAlgCat.ofHom
    { toFun := fun g hV ↦ g ⟨leOfHom f.unop hV.down⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant-ring presheaf `singlePointPresheaf K R` is a sheaf for the topological G-topology
on `PUnit.{u + 1}`. -/
theorem isSheaf_singlePointPresheaf :
    Presheaf.IsSheaf (topological PUnit.{u + 1}).grothendieckTopology
      (singlePointPresheaf K R) := by
  apply isSheaf_commAlgCat_of_forget
  rw [PaperLib.GTopology.isSheaf_iff_pairwise_intersections (topological PUnit.{u + 1})]
  intro U S hS s hcompat
  have hcov : PUnit.unit ∈ (U : Set PUnit.{u + 1}) →
      ∃ V ∈ S, PUnit.unit ∈ (V : Set PUnit.{u + 1}) := fun hU ↦ by
    obtain ⟨_, ⟨V, hVS, rfl⟩, hV⟩ := ((topological_covers_iff _).mp hS).symm ▸ hU
    exact ⟨V, hVS, hV⟩
  refine ⟨fun hU ↦ s (hcov hU.down).choose (hcov hU.down).choose_spec.1
      ⟨(hcov hU.down).choose_spec.2⟩, ?_, ?_⟩
  · intro V hVS; funext ⟨hV⟩
    have hU := (topological PUnit.{u + 1}).subset hS V hVS hV
    exact congrFun (hcompat _ (hcov hU).choose_spec.1 V hVS) ⟨⟨(hcov hU).choose_spec.2, hV⟩⟩
  · intro y hy; funext ⟨hU⟩
    exact congrFun (hy _ (hcov hU).choose_spec.1) ⟨(hcov hU).choose_spec.2⟩

/-- The one-point $G$-ringed space over $K$ with structure ring `R`: its underlying space is
`PUnit.{u + 1}` with the topological G-topology, and sections over `U` are functions
`PLift (PUnit.unit ∈ U) → R`. -/
abbrev singlePoint : GRingedSpace.{u, v} K where
  carrier := PUnit.{u + 1}
  Opens := TopologicalSpace.Opens PUnit.{u + 1}
  opensEmbedding := GTopology.opensEmbedding PUnit.{u + 1}
  gTopology := topological PUnit.{u + 1}
  saturated := saturated_topological PUnit.{u + 1}
  sheaf := ⟨singlePointPresheaf K R, isSheaf_singlePointPresheaf K R⟩

/-- Canonical $K$-algebra isomorphism identifying global sections of `singlePoint K R` with `R`. -/
def singlePointGlobalSectionsAlgEquiv :
    ((singlePoint K R).sheaf.obj.obj (op ⊤) : Type u) ≃ₐ[K] R where
  toFun f := f ⟨Set.mem_univ _⟩
  invFun r _ := r
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Forward evaluation of `singlePointGlobalSectionsAlgEquiv K R` evaluates a global section at
`PUnit.unit`. -/
@[simp, grind =] theorem singlePointGlobalSectionsAlgEquiv_apply
    (f : (singlePoint K R).sheaf.obj.obj (op ⊤)) :
    singlePointGlobalSectionsAlgEquiv K R f = f ⟨Set.mem_univ _⟩ := (rfl)

/-- Inverse evaluation of `singlePointGlobalSectionsAlgEquiv K R` produces the constant global
section with value `r`. -/
@[simp, grind =] theorem singlePointGlobalSectionsAlgEquiv_symm_apply (r : R)
    (h : PLift (PUnit.unit ∈ (⊤ : Set PUnit.{u + 1}))) :
    (singlePointGlobalSectionsAlgEquiv K R).symm r h = r := (rfl)

private noncomputable def singlePointStalkFwd (x : PUnit.{u + 1}) :
    (singlePoint K R).stalk x ⟶ CommRingCat.of R :=
  ((singlePoint K R).gTopology.point x).presheafFiberDesc
    (fun U hU ↦ CommRingCat.ofHom
      { toFun := fun f ↦ f ⟨by
          cases x
          exact (Set.ext_iff.mp (opensEmbedding_apply PUnit.{u + 1} U) PUnit.unit).mp
            hU.down.down⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    (fun {_ _} _ _ ↦ by apply CommRingCat.hom_ext; ext _; rfl)

private lemma singlePointStalkFwd_germ (x : PUnit.{u + 1})
    (U : TopologicalSpace.Opens PUnit.{u + 1}) (hx : x ∈ GTopology.opensEmbedding PUnit.{u + 1} U)
    (s : (singlePoint K R).sheaf.obj.obj (op U)) :
    (singlePointStalkFwd K R x).hom ((singlePoint K R).germ U x hx s) =
      s ⟨by cases x
            exact (Set.ext_iff.mp (opensEmbedding_apply PUnit.{u + 1} U) PUnit.unit).mp hx⟩ := by
  have hg : ((singlePoint K R).germ U x hx) s =
      (((singlePoint K R).gTopology.point x).toPresheafFiber U
        ((singlePoint K R).gTopology.pointElement x hx) (singlePoint K R).ringPresheaf).hom s :=
    DFunLike.congr_fun ((singlePoint K R).germ_def U x hx) s
  rw [hg]
  exact congrArg (fun k : (singlePoint K R).ringPresheaf.obj (op U) ⟶ CommRingCat.of R ↦ k s)
    (((singlePoint K R).gTopology.point x).toPresheafFiber_presheafFiberDesc _ _ U
      ((singlePoint K R).gTopology.pointElement x hx))

/-- Canonical $K$-algebra isomorphism identifying the stalk of `singlePoint K R` at `x` with `R`. -/
noncomputable def singlePointStalkAlgEquiv (x : PUnit.{u + 1}) :
    (singlePoint K R).stalk x ≃ₐ[K] R :=
  let bwd : R →ₐ[K] (singlePoint K R).stalk x :=
    ((singlePoint K R).toStalk x).comp (singlePointGlobalSectionsAlgEquiv K R).symm.toAlgHom
  have hright : ∀ r : R, (singlePointStalkFwd K R x).hom (bwd r) = r := fun r ↦ by
    change (singlePointStalkFwd K R x).hom
      ((singlePoint K R).toStalk x ((singlePointGlobalSectionsAlgEquiv K R).symm r)) = r
    rw [toStalk_def, singlePointStalkFwd_germ]; rfl
  have hleft : ∀ z : (singlePoint K R).stalk x, bwd ((singlePointStalkFwd K R x).hom z) = z :=
    fun z ↦ by
      obtain ⟨U, hx, s, rfl⟩ := (singlePoint K R).exists_germ_eq x z
      have hx' : PUnit.unit ∈ (U : Set PUnit.{u + 1}) := by
        cases x; exact (Set.ext_iff.mp (opensEmbedding_apply PUnit.{u + 1} U) PUnit.unit).mp hx
      rw [singlePointStalkFwd_germ]
      change (singlePoint K R).toStalk x
        ((singlePointGlobalSectionsAlgEquiv K R).symm (s ⟨hx'⟩)) = (singlePoint K R).germ U x hx s
      rw [toStalk_def, ← (singlePoint K R).germ_res (le_top : U ≤ ⊤) x hx
        ((singlePointGlobalSectionsAlgEquiv K R).symm (s ⟨hx'⟩))]
      congr 1
  AlgEquiv.ofAlgHom
    { toRingHom := (singlePointStalkFwd K R x).hom
      commutes' := fun c ↦ by rw [← bwd.commutes c]; exact hright _ }
    bwd (AlgHom.ext hright) (AlgHom.ext hleft)

/-- Evaluating `singlePointStalkAlgEquiv K R x` on the germ of a section `s` over an open `U`
containing `x` returns the value of `s` at `PUnit.unit`. -/
@[simp, grind =] theorem singlePointStalkAlgEquiv_germ (x : PUnit.{u + 1})
    (U : TopologicalSpace.Opens PUnit.{u + 1}) (hx : x ∈ GTopology.opensEmbedding PUnit.{u + 1} U)
    (s : (singlePoint K R).sheaf.obj.obj (op U)) :
    singlePointStalkAlgEquiv K R x ((singlePoint K R).germ U x hx s) =
      s ⟨by cases x
            exact (Set.ext_iff.mp (opensEmbedding_apply PUnit.{u + 1} U) PUnit.unit).mp hx⟩ :=
  singlePointStalkFwd_germ K R x U hx s

/-- Inverse evaluation of `singlePointStalkAlgEquiv K R x` maps `r : R` to the stalk germ of the
constant global section with value `r`. -/
@[simp, grind =] theorem singlePointStalkAlgEquiv_symm_apply (x : PUnit.{u + 1}) (r : R) :
    (singlePointStalkAlgEquiv K R x).symm r =
      (singlePoint K R).toStalk x ((singlePointGlobalSectionsAlgEquiv K R).symm r) := by
  apply (singlePointStalkAlgEquiv K R x).injective
  rw [AlgEquiv.apply_symm_apply, toStalk_def, singlePointStalkAlgEquiv_germ]; rfl

end SinglePointConst

/-- Contravariant functorial morphism `singlePoint K S ⟶ singlePoint K R` induced by a $K$-algebra
homomorphism `φ : R →ₐ[K] S`. -/
def singlePointHom {K : Type v} [CommRing K] {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (φ : R →ₐ[K] S) : singlePoint K S ⟶ singlePoint K R where
  base := GTopology.ContinuousMap.id (topological PUnit.{u + 1})
  c :=
    { app := fun U ↦ CommAlgCat.ofHom
        { toFun := fun f hU ↦ φ (f ⟨by
            have h' := hU.down
            rwa [Functor.op_obj, unop_op, comapFunctor_obj, comap_id] at h'⟩)
          map_one' := by funext _; exact φ.map_one
          map_mul' := fun _ _ ↦ by funext _; exact φ.map_mul _ _
          map_zero' := by funext _; exact φ.map_zero
          map_add' := fun _ _ ↦ by funext _; exact φ.map_add _ _
          commutes' := fun c ↦ by funext _; exact φ.commutes c }
      naturality := fun {_ _} _ ↦ by apply CommAlgCat.hom_ext; ext _; rfl }

private lemma singlePoint_eqToHom_apply {K : Type v} [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] {U V : (TopologicalSpace.Opens PUnit.{u + 1})ᵒᵖ} (h : U = V)
    (g : (singlePointPresheaf K R).obj U) (hV : PUnit.unit ∈ (V.unop : Set PUnit.{u + 1})) :
    (eqToHom (congrArg (singlePointPresheaf K R).obj h) g) ⟨hV⟩ = g ⟨h ▸ hV⟩ := by subst h; rfl

/-- The one-point construction sends the identity $K$-algebra homomorphism to the identity
morphism on `singlePoint K R`. -/
@[simp, grind =] theorem singlePointHom_id (K : Type v) [CommRing K] (R : Type u) [CommRing R]
    [Algebra K R] : singlePointHom (AlgHom.id K R) = 𝟙 (singlePoint K R) := by
  apply hom_ext (id_base (singlePoint K R)).symm; ext ⟨U⟩ : 2
  rw [id_c, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  apply CommAlgCat.hom_ext; ext f; funext ⟨hU⟩
  have h1 : (singlePointHom (AlgHom.id K R)).base.comapFunctor.op.obj (op U) =
      (𝟙 (singlePoint K R) : singlePoint K R ⟶ singlePoint K R).base.comapFunctor.op.obj (op U) :=
    rfl
  have h2 : op U =
      (𝟙 (singlePoint K R) : singlePoint K R ⟶ singlePoint K R).base.comapFunctor.op.obj (op U) :=
    by simp
  change (eqToHom (congrArg (singlePointPresheaf K R).obj h1)
      ((singlePointHom (AlgHom.id K R)).c.app (op U) f)) ⟨hU⟩ =
    (eqToHom (congrArg (singlePointPresheaf K R).obj h2) f) ⟨hU⟩
  rw [singlePoint_eqToHom_apply h1, singlePoint_eqToHom_apply h2]; rfl

/-- The one-point construction is contravariantly functorial under composition of $K$-algebra
homomorphisms. -/
@[simp, grind =] theorem singlePointHom_comp {K : Type v} [CommRing K] {R S T : Type u} [CommRing R]
    [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (ψ : S →ₐ[K] T) (φ : R →ₐ[K] S) :
    singlePointHom (ψ.comp φ) = singlePointHom ψ ≫ singlePointHom φ := by
  apply hom_ext (id_comp _).symm; ext ⟨U⟩ : 2
  rw [NatTrans.comp_app, comp_c_app, eqToHom_app]
  apply CommAlgCat.hom_ext; ext f; funext ⟨hU⟩
  have h1 : (singlePointHom (ψ.comp φ)).base.comapFunctor.op.obj (op U) =
      (singlePointHom ψ ≫ singlePointHom φ).base.comapFunctor.op.obj (op U) := by
    simp [singlePointHom]
  have h2 : (singlePointHom ψ).base.comapFunctor.op.obj
      ((singlePointHom φ).base.comapFunctor.op.obj (op U)) =
      (singlePointHom ψ ≫ singlePointHom φ).base.comapFunctor.op.obj (op U) := by
    simp [singlePointHom]
  change (eqToHom (congrArg (singlePointPresheaf K T).obj h1)
      ((singlePointHom (ψ.comp φ)).c.app (op U) f)) ⟨hU⟩ =
    (eqToHom (congrArg (singlePointPresheaf K T).obj h2)
      ((singlePointHom ψ).c.app _ ((singlePointHom φ).c.app (op U) f))) ⟨hU⟩
  rw [singlePoint_eqToHom_apply h1, singlePoint_eqToHom_apply h2]; rfl

/-- Applying `(singlePointHom φ).stalkAlgHom x` under the canonical stalk identifications
recovers `φ`. -/
theorem singlePointHom_stalkAlgHom {K : Type v} [CommRing K] {R S : Type u}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (φ : R →ₐ[K] S) (x : PUnit.{u + 1})
    (r : R) :
    singlePointStalkAlgEquiv K S x ((singlePointHom φ).stalkAlgHom x
      ((singlePointStalkAlgEquiv K R ((singlePointHom φ).base x)).symm r)) = φ r := by
  rw [singlePointStalkAlgEquiv_symm_apply, toStalk_def, Hom.stalkAlgHom_germ,
    singlePointStalkAlgEquiv_germ]; rfl

end GRingedSpace

/-- The one-point locally $G$-ringed space over $K$ with local ring `R`. -/
abbrev LocallyGRingedSpace.singlePoint (K : Type v) [CommRing K] (R : Type u) [CommRing R]
    [Algebra K R] [IsLocalRing R] : LocallyGRingedSpace.{u, v} K where
  toGRingedSpace := GRingedSpace.singlePoint K R
  isLocalRing x := (GRingedSpace.singlePointStalkAlgEquiv K R x).symm.toRingEquiv.isLocalRing

/-- Non-vacuity witness: the one-point $G$-ringed space over `ℚ` with structure ring `ℚ` has local
stalk at `PUnit.unit`. -/
theorem isLocalRing_stalk_singlePoint_rat :
    IsLocalRing ((GRingedSpace.singlePoint ℚ ℚ).stalk PUnit.unit) :=
  (GRingedSpace.singlePointStalkAlgEquiv ℚ ℚ PUnit.unit).symm.toRingEquiv.isLocalRing

/-- Negative witness: the one-point $G$-ringed space over `ℚ` with structure ring `ℚ × ℚ` fails
to have a local stalk at `PUnit.unit`. -/
theorem not_isLocalRing_stalk_singlePoint_ratProd :
    ¬ IsLocalRing ((GRingedSpace.singlePoint ℚ (ℚ × ℚ)).stalk PUnit.unit) := fun h ↦ by
  have hloc : IsLocalRing (ℚ × ℚ) :=
    (GRingedSpace.singlePointStalkAlgEquiv ℚ (ℚ × ℚ) PUnit.unit).toRingEquiv.isLocalRing
  rcases hloc.isUnit_or_isUnit_of_add_one (a := (1, 0)) (b := (0, 1)) (by simp) with
      ⟨u, hu⟩ | ⟨u, hu⟩
  · have h2 := congrArg Prod.snd u.mul_inv; rw [hu] at h2; simp at h2
  · have h2 := congrArg Prod.fst u.mul_inv; rw [hu] at h2; simp at h2

/-- Negative witness: there exists a morphism of underlying $G$-ringed spaces between locally
$G$-ringed spaces over `ℚ` whose stalk homomorphism is not a local ring homomorphism. -/
theorem exists_nonlocal_hom_between_locallyGRingedSpaces :
    ∃ (X Y : LocallyGRingedSpace.{0, 0} ℚ) (f : X.toGRingedSpace ⟶ Y.toGRingedSpace) (x : X),
      ¬ IsLocalHom (f.stalkAlgHom x) := by
  let φ : PowerSeries ℚ →ₐ[ℚ] FractionRing (PowerSeries ℚ) :=
    IsScalarTower.toAlgHom ℚ (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
  refine ⟨LocallyGRingedSpace.singlePoint ℚ (FractionRing (PowerSeries ℚ)),
    LocallyGRingedSpace.singlePoint ℚ (PowerSeries ℚ), GRingedSpace.singlePointHom φ,
    PUnit.unit, fun hloc ↦ ?_⟩
  let eqR := GRingedSpace.singlePointStalkAlgEquiv ℚ (PowerSeries ℚ)
    ((GRingedSpace.singlePointHom φ).base PUnit.unit)
  let eqS := GRingedSpace.singlePointStalkAlgEquiv ℚ (FractionRing (PowerSeries ℚ)) PUnit.unit
  have hφX : IsUnit (φ PowerSeries.X) := isUnit_iff_ne_zero.mpr (by
    change algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)) PowerSeries.X ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero)
  have hImg : IsUnit ((GRingedSpace.singlePointHom φ).stalkAlgHom PUnit.unit
      (eqR.symm PowerSeries.X)) := by
    have h1 := hφX.map eqS.symm
    rw [← GRingedSpace.singlePointHom_stalkAlgHom φ PUnit.unit PowerSeries.X] at h1
    change IsUnit (eqS.symm (eqS _)) at h1; rwa [eqS.symm_apply_apply] at h1
  have hXu : IsUnit (PowerSeries.X : PowerSeries ℚ) := by
    have h1 := (hloc.map_nonunit _ hImg).map eqR; rwa [eqR.apply_symm_apply] at h1
  have hc := hXu.map PowerSeries.constantCoeff
  rw [PowerSeries.constantCoeff_X] at hc; exact not_isUnit_zero hc

end SinglePoint
end TauCeti
