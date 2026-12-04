/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.Topology.Algebra.MulAction.Discrete
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.RingTheory.Etale.Field
import PaperLib.AlgebraicGeometry.Cohomology.LowDegreeExact
import TauCeti.Algebra.Algebra.Pi
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Etale.Galois
/-! # Galois-to-Small-Étale Cohomology Comparison on `Spec K`
Equates `(Spec K)_ét` sheaves with `Gal(Ω/K)`-modules, proves `H^q_ét(Spec K, F) ≃+ H^q_cont`. -/
public section
noncomputable section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
open ConcreteCategory (congr_hom)
open Scheme (ΓSpecIso)
open TauCeti (absoluteGaloisGroupMap)
open scoped _root_.AlgebraicGeometry.Scheme
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
private abbrev Ab := AddCommGrpCat.{u}
private abbrev SpecSh (K : Type u) [Field K] := Sheaf (Spec (.of K)).smallEtaleTopology Ab
private abbrev SpecEt (K : Type u) [Field K] := (Spec (.of K)).Etale
private abbrev DRep (G : Type u) [Monoid G] [TopologicalSpace G] :=
  TauCeti.DiscreteRep.{0, u, u} ℤ G
private abbrev SRep (G : Type u) [Monoid G] [TopologicalSpace G] :=
  TauCeti.SmoothDiscreteTopRep.{0, u, u} ℤ G
private abbrev specTop (K : Type u) [Field K] := Scheme.Etale.mk (𝟙 (Spec (.of K)))
private abbrev specTopT (K : Type u) [Field K] := Scheme.Etale.mkIdTerminal (Spec (.of K))
private abbrev specZ (K : Type u) [Field K] :=
  (constantSheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ))
private abbrev specSec (K : Type u) [Field K] :=
  (sheafSections (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}).obj (op (specTop K))
private abbrev crHom := @CommRingCat.ofHom.{u}
private abbrev specMap (K L : Type u) [Field K] [Field L] [Algebra K L] :=
  Spec.map (crHom (algebraMap K L))
private abbrev kSep (K : Type u) [Field K] := SeparableClosure K
private abbrev abOf := @AddCommGrpCat.of.{u}
private abbrev abHom := @AddCommGrpCat.ofHom.{u}
private abbrev sEq₀ := @Sheaf.H.equiv₀
private abbrev abExt := @AddCommGrpCat.hom_ext.{u}
private abbrev crExt := @CommRingCat.hom_ext.{u}
private abbrev sExt := @Sheaf.hom_ext
private abbrev gCh := @TopRep.homogeneousCochains.{0, u, u}
private abbrev rMap := @ContinuousCohomology.resolutionMap.{0, u, u}
private abbrev aMap := @absoluteGaloisGroupMap.{u}
private abbrev ccApp := @ConcreteCategory.comp_apply
private def zHom {A : AddCommGrpCat.{u}} (x : A) : abOf (ULift ℤ) ⟶ A := abHom
  { toFun n := n.down • x, map_zero' := zero_zsmul x, map_add' m n := add_zsmul x m.down n.down }
private lemma sfExt {α β : Type*} {p : (α → β) → Prop} {a b : Subtype p} (h : ∀ x, a.1 x = b.1 x) :
    a = b := Subtype.ext (funext h)
private lemma cmE {S : Scheme.{u}} {A B : Over S} {f g : A ⟶ B} (h : f.left = g.left) : f = g :=
  CommaMorphism.ext h (Subsingleton.elim _ _)
/-! ### 0. Internal Representation Helpers -/
section RepHelpers
private def addToIntLin {A B : Type*} [AddCommGroup A] [AddCommGroup B] (mA : Module ℤ A)
    (mB : Module ℤ B) (f : A →+ B) : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A B _ _ mA mB := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _; exact f.toIntLinearMap
private lemma addToIntLin_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (mA : Module ℤ A) (mB : Module ℤ B) (f : A →+ B) (x) : (addToIntLin mA mB f) x = f x := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _; rfl
variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type u} [Monoid G] [TopologicalSpace G]
private def repAdd {X Y : TauCeti.DiscreteRep.{_, u, u} R G} (f : X ⟶ Y) : X.V →+ Y.V :=
  f.toLinearMap.toAddMonoidHom
private lemma repAdd_id (X : TauCeti.DiscreteRep.{_, u, u} R G) (x) : repAdd (𝟙 X) x = x := rfl
private lemma repAdd_comp {X Y Z : TauCeti.DiscreteRep.{_, u, u} R G} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    repAdd (f ≫ g) x = repAdd g (repAdd f x) := rfl
private lemma rep_ext {X Y : TauCeti.DiscreteRep.{_, u, u} R G} {f g : X ⟶ Y}
    (h : ∀ x : X.V, repAdd f x = repAdd g x) : f = g :=
  Representation.IntertwiningMap.ext (LinearMap.ext h)
private lemma repEqv {X Y : TauCeti.DiscreteRep.{_, u, u} R G} (f : X ⟶ Y) (g : G) (x : X.V) :
    repAdd f (g • x) = g • repAdd f x := TauCeti.DiscreteRep.equivariant f g x
private def repOfLin {X Y : TauCeti.DiscreteRep.{_, u, u} R G} (f : X.V →ₗ[R] Y.V)
    (hf : ∀ (g : G) (x : X.V), f (g • x) = g • f x) : X ⟶ Y where
  toLinearMap := f; isIntertwining' g := by ext x; exact hf g x
private def topRepOfLin {X Y : TopRep.{u} R G} [DiscreteTopology X.V] (f : X.V →ₗ[R] Y.V)
    (hf : ∀ (g : G) (x : X.V), f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y :=
  TopRep.ofHom { toContinuousLinearMap := ⟨f, continuous_of_discreteTopology⟩
                 isIntertwining' g := ContinuousLinearMap.ext fun x ↦ hf g x }
private def repMk {X Y : DRep G} (f : X.V →+ Y.V)
    (hf : ∀ (g : G) (x : X.V), f (g • x) = g • f x) : X ⟶ Y :=
  repOfLin (addToIntLin X.module Y.module f) fun g x ↦ by
    rw [addToIntLin_apply, addToIntLin_apply]; exact hf g x
@[simp] private lemma repAdd_mk {X Y : DRep G} (f : X.V →+ Y.V)
    (hf : ∀ (g : G) (x : X.V), f (g • x) = g • f x) (x : X.V) :
    repAdd (repMk f hf) x = f x := addToIntLin_apply X.module Y.module f x
private def topRepOfAdd {X Y : TopRep.{u} ℤ G} [DiscreteTopology X.V] (f : X.V →+ Y.V)
    (hf : ∀ (g : G) (x : X.V), f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y :=
  topRepOfLin (addToIntLin X.hV2 Y.hV2 f) fun g x ↦ by
    rw [addToIntLin_apply, addToIntLin_apply]; exact hf g x
end RepHelpers
/-! ### 1. Geometric Point of `Spec K`, Galois Action, and Separable Factorization -/
section GeometricPointAction
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
/-- Canonical geometric point `Spec Ω ⟶ Spec K` induced by `algebraMap K Ω`. -/
@[expose] def specGeomPoint : Spec (.of Ω) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω))
/-- Definitional expansion of `specGeomPoint`. -/
theorem specGeomPoint_def : specGeomPoint K Ω = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := rfl
private def specGalAut (σ : Gal(Ω/K)) : Spec (.of Ω) ⟶ Spec (.of Ω) :=
  Spec.map (crHom (σ : Ω →+* Ω))
private lemma specGalAut_comp (σ : Gal(Ω/K)) :
    specGalAut K Ω σ ≫ specGeomPoint K Ω = specGeomPoint K Ω := by
  rw [specGalAut, specGeomPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (crExt (RingHom.ext fun c ↦ σ.commutes c))
private def specGalOverAut (σ : Gal(Ω/K)) :
    Over.mk (specGeomPoint K Ω) ⟶ Over.mk (specGeomPoint K Ω) :=
  Over.homMk (specGalAut K Ω σ) (specGalAut_comp K Ω σ)
private def specPre {A B : CommRingCat.{u}} (f : Spec A ⟶ Spec B) : B ⟶ A :=
  (Scheme.Spec.preimage f).unop
private lemma spec_pre {A B : CommRingCat.{u}} (f : Spec A ⟶ Spec B) : Spec.map (specPre f) = f :=
  Scheme.Spec.map_preimage f
private lemma spec_inj {A B : CommRingCat.{u}} {f g : B ⟶ A} (h : Spec.map f = Spec.map g) :
    f = g := Quiver.Hom.op_inj (Scheme.Spec.map_injective h)
private def specFieldEtale (E : Type u) [Field E] [Algebra K E] [Module.Finite K E]
    [Algebra.IsSeparable K E] : SpecEt K :=
  have : Algebra.Etale K E := Algebra.Etale.of_isSeparable K E
  have : Etale (specMap K E) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    ((RingHom.etale_algebraMap (R := K) (S := E)).mpr inferInstance); Scheme.Etale.mk (specMap K E)
private theorem exists_etale_field_fact (U : SpecEt K) (u : Spec (.of Ω) ⟶ U.left)
    (hu : u ≫ U.hom = specGeomPoint K Ω) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E)
      (_ : Algebra.IsSeparable K E) (f : specFieldEtale K E ⟶ U) (χ : E →ₐ[K] Ω),
      Spec.map (crHom χ.toRingHom) ≫ f.left = u := by
  obtain ⟨A, g, hg, y, hy⟩ := Scheme.exists_Spec_apply_eq (u default)
  have hr : Set.range u ⊆ Set.range g := fun _ ⟨q, hq⟩ ↦
    ⟨y, by rw [← hq, Subsingleton.elim q default, hy]⟩
  let uA := IsOpenImmersion.lift g u hr; have huA : uA ≫ g = u := IsOpenImmersion.lift_fac g u hr
  let algA := specPre (g ≫ U.hom); have hspecA : Spec.map algA = g ≫ U.hom := spec_pre _
  let _ : Algebra K A := algA.hom.toAlgebra; have hEt : Algebra.Etale K A :=
    RingHom.etale_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (hspecA.symm ▸ (inferInstance : Etale (g ≫ U.hom)))
  obtain ⟨I, _, Ai, _, _, eA, hAi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp hEt
  let ψ_r : A ⟶ CommRingCat.of Ω := specPre uA; have hψc : algA ≫ ψ_r = crHom (algebraMap K Ω) :=
    spec_inj (by rw [Spec.map_comp, spec_pre, hspecA, reassoc_of% huA]; exact hu)
  let ψ : A →ₐ[K] Ω := { __ := ψ_r.hom, commutes' c := congr($(hψc).hom c) }
  obtain ⟨i, χ, hχ⟩ := (ψ.comp eA.symm.toAlgHom).exists_eq_comp_piEvalAlgHom
  have : Module.Finite K (Ai i) := (hAi i).1; have : Algebra.IsSeparable K (Ai i) := (hAi i).2
  let pr : A →ₐ[K] Ai i := (Pi.evalAlgHom K Ai i).comp eA.toAlgHom
  have hpr : χ.comp pr = ψ := AlgHom.ext fun a ↦ by
    simpa [pr] using (congrFun (congrArg DFunLike.coe hχ) (eA a)).symm
  let f : specFieldEtale K (Ai i) ⟶ U := (Scheme.Etale.forgetFullyFaithful _).preimage
    (Over.homMk (Spec.map (crHom pr.toRingHom) ≫ g) (by
      change (Spec.map (crHom pr.toRingHom) ≫ g) ≫ U.hom = specMap K (Ai i)
      rw [Category.assoc, ← hspecA, ← Spec.map_comp]
      exact congrArg Spec.map (crExt (RingHom.ext fun c ↦ pr.commutes c))))
  refine ⟨Ai i, inferInstance, inferInstance, inferInstance, inferInstance, f, χ, ?_⟩
  change Spec.map (crHom χ.toRingHom) ≫ Spec.map (crHom pr.toRingHom) ≫ g = u
  rw [← Spec.map_comp_assoc, show crHom pr.toRingHom ≫ crHom χ.toRingHom = ψ_r from
    crExt (RingHom.ext fun a ↦ congrFun (congrArg DFunLike.coe hpr) a), spec_pre, huA]
variable [IsSepClosed Ω]
private abbrev specPt := Scheme.pointSmallEtale (specGeomPoint K Ω)
private def galFiberAct (U : SpecEt K) (σ : Gal(Ω/K)) (u : (specPt K Ω).fiber.obj U) :
    (specPt K Ω).fiber.obj U :=
  specGalOverAut K Ω σ ≫ (u : Over.mk (specGeomPoint K Ω) ⟶ (Scheme.Etale.forget _).obj U)
private instance instMulActionGalFiber (U : SpecEt K) :
    MulAction Gal(Ω/K) ((specPt K Ω).fiber.obj U) where
  smul := galFiberAct K Ω U
  one_smul u := cmE (by
    change Spec.map (CommRingCat.ofHom (RingHom.id Ω)) ≫ u.left = u.left
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
  mul_smul σ τ u := cmE (by
    change Spec.map (CommRingCat.ofHom ((σ : Ω →+* Ω).comp (τ : Ω →+* Ω))) ≫ u.left =
      specGalAut K Ω σ ≫ specGalAut K Ω τ ≫ u.left
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl)
private lemma galFiber_map_smul {V U : SpecEt K} (f : V ⟶ U) (σ : Gal(Ω/K))
    (v : (specPt K Ω).fiber.obj V) :
    (specPt K Ω).fiber.map f (σ • v) = σ • (specPt K Ω).fiber.map f v :=
  Category.assoc (specGalOverAut K Ω σ) (v : Over.mk _ ⟶ _) ((Scheme.Etale.forget _).map f)
/-- The geometric stalk `(pointSmallEtale (specGeomPoint K Ω)).sheafFiber.obj F`. -/
@[expose] def galoisStalk (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    Type u :=
  ((Scheme.pointSmallEtale (specGeomPoint K Ω)).sheafFiber (A := AddCommGrpCat.{u})).obj F
instance instAddCommGroupGaloisStalk
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    AddCommGroup (galoisStalk K Ω F) := inferInstanceAs (AddCommGroup
    (((Scheme.pointSmallEtale (specGeomPoint K Ω)).sheafFiber (A := AddCommGrpCat.{u})).obj F))
/-- Discrete topology on the geometric stalk `galoisStalk K Ω F`. -/
scoped instance instTopologicalSpaceGaloisStalk
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    TopologicalSpace (galoisStalk K Ω F) := ⊥
scoped instance instDiscreteTopologyGaloisStalk
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    DiscreteTopology (galoisStalk K Ω F) := ⟨rfl⟩
/-- Endomorphism of `galoisStalk K Ω F` induced by `σ : Gal(Ω/K)`. -/
def galoisStalkAutHom (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (σ : Gal(Ω/K)) : (Scheme.pointSmallEtale (specGeomPoint K Ω)).presheafFiber.obj F.obj ⟶
      (Scheme.pointSmallEtale (specGeomPoint K Ω)).presheafFiber.obj F.obj :=
  (specPt K Ω).presheafFiberDesc (fun U u ↦ (specPt K Ω).toPresheafFiber U (σ • u) F.obj)
    (fun {_ _} f v ↦ by rw [← galFiber_map_smul]; exact (specPt K Ω).toPresheafFiber_w f _ F.obj)
private lemma toFiber_aut (F : SpecSh K) (σ : Gal(Ω/K)) (U : SpecEt K) (u) :
    (specPt K Ω).toPresheafFiber U u F.obj ≫ galoisStalkAutHom K Ω F σ =
      (specPt K Ω).toPresheafFiber U (σ • u) F.obj :=
  (specPt K Ω).toPresheafFiber_presheafFiberDesc _ _ U u
private lemma aut_one (F : SpecSh K) : galoisStalkAutHom K Ω F 1 = 𝟙 _ :=
  (specPt K Ω).presheafFiber_hom_ext fun U u ↦ by rw [toFiber_aut, one_smul, Category.comp_id]
private lemma aut_mul (F : SpecSh K) (σ τ : Gal(Ω/K)) :
    galoisStalkAutHom K Ω F (σ * τ) = galoisStalkAutHom K Ω F τ ≫ galoisStalkAutHom K Ω F σ :=
  (specPt K Ω).presheafFiber_hom_ext fun U u ↦ by
    rw [toFiber_aut, ← Category.assoc, toFiber_aut, toFiber_aut, mul_smul]
/-- Distributive `Gal(Ω/K)`-action on the geometric stalk `galoisStalk K Ω F`. -/
scoped instance instDistribMulActionGaloisStalk
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    DistribMulAction Gal(Ω/K) (galoisStalk K Ω F) where
  smul σ x := (galoisStalkAutHom K Ω F σ).hom x
  one_smul x := by change (galoisStalkAutHom K Ω F 1).hom x = x; rw [aut_one]; rfl
  mul_smul σ τ x := by change (galoisStalkAutHom K Ω F (σ * τ)).hom x = _; rw [aut_mul]; rfl
  smul_zero σ := map_zero (galoisStalkAutHom K Ω F σ).hom
  smul_add σ x y := map_add (galoisStalkAutHom K Ω F σ).hom x y
/-- Compatibility of `galoisStalkAutHom` with germ maps `toPresheafFiber`. -/
theorem galoisStalkAutHom_toPresheafFiber
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (σ : Gal(Ω/K))
    (U : (Spec (.of K)).Etale) (u v : (Scheme.pointSmallEtale (specGeomPoint K Ω)).fiber.obj U)
    (hv : v.left = Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ u.left) :
    (Scheme.pointSmallEtale (specGeomPoint K Ω)).toPresheafFiber U u F.obj ≫
        galoisStalkAutHom K Ω F σ =
      (Scheme.pointSmallEtale (specGeomPoint K Ω)).toPresheafFiber U v F.obj := by
  rw [show v = σ • u from cmE hv]; exact toFiber_aut K Ω F σ U u
/-- Definitional expansion of the `Gal(Ω/K)`-action on `galoisStalk K Ω F`. -/
@[simp] theorem smul_galoisStalk_eq (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (σ : Gal(Ω/K)) (x : galoisStalk K Ω F) : σ • x = (galoisStalkAutHom K Ω F σ).hom x := (rfl)
/-- Germ-level formula for the `Gal(Ω/K)`-action on `galoisStalk K Ω F`. -/
theorem smul_toPresheafFiber_galoisStalk
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (σ : Gal(Ω/K))
    (U : (Spec (.of K)).Etale) (u v : (Scheme.pointSmallEtale (specGeomPoint K Ω)).fiber.obj U)
    (hv : v.left = Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ u.left) (s : F.obj.obj (op U))
    (x : galoisStalk K Ω F)
    (hx : x = ((Scheme.pointSmallEtale (specGeomPoint K Ω)).toPresheafFiber U u F.obj).hom s) :
    σ • x = ((Scheme.pointSmallEtale (specGeomPoint K Ω)).toPresheafFiber U v F.obj).hom s := by
  rw [hx]; exact congr_hom (galoisStalkAutHom_toPresheafFiber K Ω F σ U u v hv) s
private def toStalk (F : SpecSh K) (U : SpecEt K) (u : (specPt K Ω).fiber.obj U) :
    F.obj.obj (op U) →+ galoisStalk K Ω F := ((specPt K Ω).toPresheafFiber U u F.obj).hom
private lemma smul_toStalk (F : SpecSh K) (σ : Gal(Ω/K)) (U : SpecEt K) (u x) :
    σ • toStalk K Ω F U u x = toStalk K Ω F U (σ • u) x := congr_hom (toFiber_aut K Ω F σ U u) x
private def stalkMapAdd {F G : SpecSh K} (φ : F ⟶ G) : galoisStalk K Ω F →+ galoisStalk K Ω G :=
  ((specPt K Ω).sheafFiber.map φ).hom
private theorem stalkMap_smul {F G : SpecSh K} (φ : F ⟶ G) (σ : Gal(Ω/K)) (x) :
    stalkMapAdd K Ω φ (σ • x) = σ • stalkMapAdd K Ω φ x := by
  have hcomm : galoisStalkAutHom K Ω F σ ≫ (specPt K Ω).presheafFiber.map φ.hom =
      (specPt K Ω).presheafFiber.map φ.hom ≫ galoisStalkAutHom K Ω G σ :=
    (specPt K Ω).presheafFiber_hom_ext fun U u ↦ by
      rw [← Category.assoc, toFiber_aut, GrothendieckTopology.Point.toPresheafFiber_naturality,
        GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, toFiber_aut]
  exact congr_hom hcomm x
private theorem exists_germ_eq (F : SpecSh K) (y : galoisStalk K Ω F) :
    ∃ (U : SpecEt K) (u : (specPt K Ω).fiber.obj U) (x : F.obj.obj (op U)),
      toStalk K Ω F U u x = y := (specPt K Ω).toPresheafFiber_jointly_surjective (P := F.obj) y
private def specFieldLift {E : Type u} [Field E] [Algebra K E] [Module.Finite K E]
    [Algebra.IsSeparable K E] (χ : E →ₐ[K] Ω) : (specPt K Ω).fiber.obj (specFieldEtale K E) :=
  Over.homMk (Spec.map (crHom χ.toRingHom)) (by
    change Spec.map (crHom χ.toRingHom) ≫ specMap K E = specMap K Ω
    rw [← Spec.map_comp]; exact congrArg Spec.map (crExt (RingHom.ext χ.commutes)))
private lemma specFieldLift_trans [IsGalois K Ω] {E : Type u} [Field E] [Algebra K E]
    [Module.Finite K E] [Algebra.IsSeparable K E] (χ : E →ₐ[K] Ω)
    (w : (specPt K Ω).fiber.obj (specFieldEtale K E)) :
    ∃ σ : Gal(Ω/K), σ • specFieldLift K Ω χ = w := by
  let wL : Spec (.of Ω) ⟶ Spec (.of E) := w.left; let η_r : CommRingCat.of E ⟶ .of Ω := specPre wL
  have hηc : crHom (algebraMap K E) ≫ η_r = crHom (algebraMap K Ω) :=
    spec_inj (by dsimp [η_r]; rw [Spec.map_comp, spec_pre]; exact Over.w w)
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq Gal(Ω/K) χ
    ({ __ := η_r.hom, commutes' c := congr($(hηc).hom c) } : E →ₐ[K] Ω)
  refine ⟨σ, cmE ?_⟩; change specGalAut K Ω σ ≫ Spec.map (crHom χ.toRingHom) = wL
  rw [← spec_pre wL, specGalAut, ← Spec.map_comp]
  exact congrArg Spec.map (crExt (RingHom.ext fun a ↦ congrFun (congrArg DFunLike.coe hσ) a))
/-- Continuity (smoothness) of the `Gal(Ω/K)`-action on `galoisStalk K Ω F`. -/
scoped instance instContinuousSMulGaloisStalk
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    ContinuousSMul Gal(Ω/K) (galoisStalk K Ω F) := by
  rw [continuousSMul_iff_stabilizer_isOpen]; intro y
  obtain ⟨U, u, x, rfl⟩ := exists_germ_eq K Ω F y
  obtain ⟨E, _, _, _, _, f, χ, hfχ⟩ := exists_etale_field_fact K Ω U u.left (Over.w u)
  have hfu : (specPt K Ω).fiber.map f (specFieldLift K Ω χ) = u := cmE hfχ
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) χ.stabilizer_isOpen
  have hfix : σ • specFieldLift K Ω χ = specFieldLift K Ω χ := cmE (by
    change specGalAut K Ω σ ≫ Spec.map (crHom χ.toRingHom) = _; rw [specGalAut, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun a ↦ congrFun (congrArg DFunLike.coe hσ) a)))
  change σ • toStalk K Ω F U u x = toStalk K Ω F U u x
  rw [smul_toStalk, ← hfu, ← galFiber_map_smul, hfix]
end GeometricPointAction
/-! ### 2. Equivalence Between Small Étale Sheaves on `Spec K` and Discrete `Gal(Ω/K)`-Modules -/
section GaloisEquivalence
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
/-- Functor sending a small étale abelian sheaf on `Spec K` to its discrete `Gal(Ω/K)`-stalk. -/
def galoisStalkFunctor : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ⥤
      TauCeti.DiscreteRep.{0, u, u} ℤ Gal(Ω/K) where
  obj F := { V := galoisStalk K Ω F, addCommGroup := inferInstance, module := inferInstance
             topologicalSpace := instTopologicalSpaceGaloisStalk K Ω F
             discreteTopology := instDiscreteTopologyGaloisStalk K Ω F
             distribMulAction := instDistribMulActionGaloisStalk K Ω F
             smulCommClass := ⟨fun σ n x ↦ map_zsmul (galoisStalkAutHom K Ω F σ).hom n x⟩
             continuousSMulRing := TauCeti.continuousSMul_of_discreteTopology
             continuousSMul := instContinuousSMulGaloisStalk K Ω F }
  map {F G} φ := repMk (stalkMapAdd K Ω φ) (stalkMap_smul K Ω φ)
  map_id F := rep_ext fun x ↦ by
    rw [repAdd_mk, repAdd_id]; exact congr_hom ((specPt K Ω).sheafFiber.map_id F) x
  map_comp φ ψ := rep_ext fun x ↦ by rw [repAdd_comp, repAdd_mk, repAdd_mk, repAdd_mk]
                                     exact congr_hom ((specPt K Ω).sheafFiber.map_comp φ ψ) x
/-- The underlying carrier of `(galoisStalkFunctor K Ω).obj F` is `galoisStalk K Ω F`. -/
@[simp] theorem galoisStalkFunctor_obj_V
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    ((galoisStalkFunctor K Ω).obj F).V = galoisStalk K Ω F := (rfl)
private abbrev gFun := @galoisStalkFunctor.{u}
private lemma repAdd_stalkMap {F G : SpecSh K} (φ : F ⟶ G) (x : ((gFun K Ω).obj F).V) :
    repAdd ((gFun K Ω).map φ) x = stalkMapAdd K Ω φ x :=
  @repAdd_mk Gal(Ω/K) _ _ ((gFun K Ω).obj F) ((gFun K Ω).obj G)
    (stalkMapAdd K Ω φ) (stalkMap_smul K Ω φ) x
private def eqvFibSub (M : DRep Gal(Ω/K)) (U : SpecEt K) :
    AddSubgroup ((specPt K Ω).fiber.obj U → M.V) where
  carrier := { f | ∀ (σ : Gal(Ω/K)) (u : (specPt K Ω).fiber.obj U), f (σ • u) = σ • f u }
  zero_mem' _ _ := (smul_zero _).symm; add_mem' {f g} hf hg σ u := by
    change f (σ • u) + g (σ • u) = σ • (f u + g u); rw [hf σ u, hg σ u, smul_add]
  neg_mem' {f} hf σ u := by change -f (σ • u) = σ • (-f u); rw [hf σ u, smul_neg]
private abbrev EqvFib (M : DRep Gal(Ω/K)) (U : SpecEt K) : Type u := eqvFibSub K Ω M U
private def etalePshOfRep (M : DRep Gal(Ω/K)) : (SpecEt K)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := abOf (EqvFib K Ω M U.unop)
  map {U V} f := abHom
    { toFun φ := ⟨fun v ↦ φ.1 ((specPt K Ω).fiber.map f.unop v), fun σ v ↦ by
        change φ.1 ((specPt K Ω).fiber.map f.unop (σ • v)) = _; rw [galFiber_map_smul, φ.2]⟩
      map_zero' := Subtype.ext rfl, map_add' _ _ := Subtype.ext rfl }
  map_id U := by ext φ u; change φ.1 ((specPt K Ω).fiber.map (𝟙 U.unop) u) = φ.1 u; simp
  map_comp f g := by
    ext φ u; change φ.1 ((specPt K Ω).fiber.map (g.unop ≫ f.unop) u) =
      φ.1 ((specPt K Ω).fiber.map f.unop ((specPt K Ω).fiber.map g.unop u)); simp
private theorem isSheaf_etalePshOfRep (M : DRep Gal(Ω/K)) :
    Presheaf.IsSheaf (Spec (.of K)).smallEtaleTopology (etalePshOfRep K Ω M) := by
  classical
  intro E U S hS x hx; let Φ := specPt K Ω
  let xf : ∀ {V : SpecEt K} (g : V ⟶ U) (_ : S g), E ⟶ .of (EqvFib K Ω M V) := fun g hg ↦ x g hg
  have hcov := fun u : Φ.fiber.obj U ↦ Φ.jointly_surjective S hS u
  let glue (e : E) (u : Φ.fiber.obj U) : M.V :=
    (xf (hcov u).choose_spec.choose (hcov u).choose_spec.choose_spec.choose e).1
      (hcov u).choose_spec.choose_spec.choose_spec.choose
  have hglue : ∀ (e : E) {V : SpecEt K} (g : V ⟶ U) (hg : S g) (v : Φ.fiber.obj V),
      glue e (Φ.fiber.map g v) = (xf g hg e).1 v := fun e V g hg v ↦ by
    let h := hcov (Φ.fiber.map g v); let g' := h.choose_spec.choose
    let hg' := h.choose_spec.choose_spec.choose
    let v' := h.choose_spec.choose_spec.choose_spec.choose
    let p₁ := pullback.fst g' g; let p₂ := pullback.snd g' g
    have hpb := isLimitPullbackConeMapOfIsLimit Φ.fiber pullback.condition
      (IsPullback.of_hasPullback g' g).isLimit
    let c : PullbackCone (Φ.fiber.map g') (Φ.fiber.map g) :=
      PullbackCone.mk (TypeCat.ofHom fun _ : PUnit ↦ v') (TypeCat.ofHom fun _ : PUnit ↦ v)
        (by ext; exact h.choose_spec.choose_spec.choose_spec.choose_spec)
    let w : Φ.fiber.obj (pullback g' g) := (hpb.lift c) .unit; have hval :=
      congrFun (congrArg Subtype.val (congr_hom (hx p₁ p₂ hg' hg pullback.condition) e)) w
    change (xf g' hg' e).1 (Φ.fiber.map p₁ w) = (xf g hg e).1 (Φ.fiber.map p₂ w) at hval
    rwa [show Φ.fiber.map p₁ w = v' from congr_hom (hpb.fac c .left) .unit,
      show Φ.fiber.map p₂ w = v from congr_hom (hpb.fac c .right) .unit] at hval
  refine ⟨abHom
      { toFun e := ⟨glue e, fun σ u ↦ by
          obtain ⟨_, g, hg, v, rfl⟩ := hcov u
          rw [← galFiber_map_smul, hglue e g hg (σ • v), hglue e g hg v, (xf g hg e).2]⟩
        map_zero' := sfExt fun u ↦ by
          obtain ⟨_, g, hg, v, rfl⟩ := hcov u
          change glue 0 (Φ.fiber.map g v) = 0; rw [hglue 0 g hg v, map_zero]; rfl
        map_add' e₁ e₂ := sfExt fun u ↦ by
          obtain ⟨_, g, hg, v, rfl⟩ := hcov u; change glue (e₁ + e₂) (Φ.fiber.map g v) =
            glue e₁ (Φ.fiber.map g v) + glue e₂ (Φ.fiber.map g v)
          rw [hglue _ g hg v, hglue _ g hg v, hglue _ g hg v, map_add]; rfl },
    fun _ g hg ↦ abExt (by ext e; exact sfExt fun v ↦ hglue e g hg v), fun s hs ↦ abExt (by
      ext e; refine sfExt fun u ↦ ?_; obtain ⟨_, g, hg, v, rfl⟩ := hcov u
      exact (congrFun (congrArg Subtype.val (congr_hom (hs g hg) e)) v).trans
        (hglue e g hg v).symm)⟩
/-- Small étale abelian sheaf on `Spec K` attached to a discrete continuous `Gal(Ω/K)`-module. -/
def etaleSheafOfDiscreteRep : TauCeti.DiscreteRep.{0, u, u} ℤ Gal(Ω/K) ⥤
      Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} where
  obj M := ⟨etalePshOfRep K Ω M, isSheaf_etalePshOfRep K Ω M⟩
  map {M N} f := ObjectProperty.homMk
    { app U := abHom
        { toFun (φ : EqvFib K Ω M U.unop) := (⟨fun u ↦ repAdd f (φ.1 u), fun σ u ↦ by
            change repAdd f (φ.1 (σ • u)) = σ • repAdd f (φ.1 u); rw [φ.2, repEqv]⟩ :
            EqvFib K Ω N U.unop)
          map_zero' := sfExt fun _ ↦ map_zero _, map_add' _ _ := sfExt fun _ ↦ map_add _ _ _ }
      naturality {_ _} _ := by ext φ; exact sfExt fun _ ↦ rfl }
  map_id _ := sExt (by ext _ _; exact sfExt fun _ ↦ rfl)
  map_comp _ _ := sExt (by ext _ _; exact sfExt fun _ ↦ rfl)
private abbrev gSh := @etaleSheafOfDiscreteRep.{u}
private def adjInvAdd {F : SpecSh K} {M : DRep Gal(Ω/K)} (η : F ⟶ (gSh K Ω).obj M) :
    ((gFun K Ω).obj F).V →+ M.V :=
  ((specPt K Ω).presheafFiberDesc (P := F.obj) (T := abOf M.V) (fun U u ↦ abHom
      { toFun s := ((η.hom.app (op U) s : EqvFib K Ω M U)).1 u
        map_zero' := by change ((η.hom.app (op U) 0 : EqvFib K Ω M U)).1 u = 0; rw [map_zero]; rfl
        map_add' s₁ s₂ := by
          change ((η.hom.app (op U) (s₁ + s₂) : EqvFib K Ω M U)).1 u = _; rw [map_add]; rfl })
    (fun {_ _} f u ↦ by
      ext s; exact congrFun (congrArg Subtype.val (congr_hom (η.hom.naturality f.op) s)) u)).hom
@[simp] private lemma adjInvAdd_germ {F : SpecSh K} {M : DRep Gal(Ω/K)}
    (η : F ⟶ (gSh K Ω).obj M) (U : SpecEt K) (u : (specPt K Ω).fiber.obj U) (s : F.obj.obj (op U)) :
    adjInvAdd K Ω η (toStalk K Ω F U u s) = ((η.hom.app (op U) s : EqvFib K Ω M U)).1 u :=
  congr_hom ((specPt K Ω).toPresheafFiber_presheafFiberDesc _ _ U u) s
private def adjInv {F : SpecSh K} {M : DRep Gal(Ω/K)} (η : F ⟶ (gSh K Ω).obj M) :
    (gFun K Ω).obj F ⟶ M := repMk (adjInvAdd K Ω η) fun σ x ↦ by
  obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K Ω F x
  change adjInvAdd K Ω η (σ • toStalk K Ω F U u s) = σ • adjInvAdd K Ω η (toStalk K Ω F U u s)
  rw [smul_toStalk, adjInvAdd_germ, adjInvAdd_germ]
  exact ((η.hom.app (op U) s : EqvFib K Ω M U)).2 σ u
@[simp] private lemma repAdd_adjInv {F : SpecSh K} {M : DRep Gal(Ω/K)} (η : F ⟶ (gSh K Ω).obj M)
    (x : ((gFun K Ω).obj F).V) : repAdd (adjInv K Ω η) x = adjInvAdd K Ω η x :=
  repAdd_mk (adjInvAdd K Ω η) _ x
private def adjToFun {F : SpecSh K} {M : DRep Gal(Ω/K)} (α : (gFun K Ω).obj F ⟶ M) :
    F ⟶ (gSh K Ω).obj M := ObjectProperty.homMk ⟨fun U ↦ abHom ⟨⟨fun s ↦
      (⟨fun u ↦ repAdd α (toStalk K Ω F U.unop u s), fun σ u ↦ by
        change repAdd α (toStalk K Ω F U.unop (σ • u) s) = σ • repAdd α (toStalk K Ω F U.unop u s)
        rw [← smul_toStalk]; exact repEqv α σ _⟩ : EqvFib K Ω M U.unop),
    sfExt fun u ↦ by
      change repAdd α (toStalk K Ω F U.unop u 0) = 0; rw [map_zero]; exact map_zero _⟩,
    fun s₁ s₂ ↦ sfExt fun u ↦ by
      change repAdd α (toStalk K Ω F U.unop u (s₁ + s₂)) = _; rw [map_add]; exact map_add ..⟩,
  fun {U V} g ↦ by
    ext s; refine sfExt fun v ↦ ?_; change repAdd α (toStalk K Ω F V.unop v (F.obj.map g s)) =
      repAdd α (toStalk K Ω F U.unop ((specPt K Ω).fiber.map g.unop v) s)
    exact congrArg (repAdd α) (congr_hom ((specPt K Ω).toPresheafFiber_w g.unop v F.obj) s)⟩
/-- Canonical adjunction `galoisStalkFunctor K Ω ⊣ etaleSheafOfDiscreteRep K Ω`. -/
def galoisStalkAdjunction : galoisStalkFunctor K Ω ⊣ etaleSheafOfDiscreteRep K Ω :=
  Adjunction.mkOfHomEquiv ⟨fun F M ↦ ⟨adjToFun K Ω, adjInv K Ω,
      fun α ↦ rep_ext fun x ↦ by
        obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K Ω F x
        exact (repAdd_adjInv K Ω _ _).trans (adjInvAdd_germ K Ω _ U u s),
      fun η ↦ sExt (by ext U s; exact sfExt fun u ↦
        (repAdd_adjInv K Ω η _).trans (adjInvAdd_germ K Ω η U.unop u s))⟩,
    fun {F' F M} φ η ↦ rep_ext fun x ↦ by
      obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K Ω F' x
      have hnat : repAdd ((gFun K Ω).map φ) (toStalk K Ω F' U u s) =
          toStalk K Ω F U u (φ.hom.app (op U) s) := (repAdd_stalkMap K Ω φ _).trans
          (congr_hom ((specPt K Ω).toPresheafFiber_naturality φ.hom U u) s)
      exact ((repAdd_adjInv K Ω (φ ≫ η) _).trans (adjInvAdd_germ K Ω (φ ≫ η) U u s)).trans
        (((repAdd_adjInv K Ω η _).trans (adjInvAdd_germ K Ω η U u _)).symm.trans
          (congrArg (repAdd (adjInv K Ω η)) hnat).symm),
    fun {_ _ _} _ _ ↦ sExt (by ext _ _; exact sfExt fun _ ↦ rfl)⟩
private abbrev gAdj := @galoisStalkAdjunction.{u}
private lemma counit_germ (M : DRep Gal(Ω/K)) (U : SpecEt K) (u : (specPt K Ω).fiber.obj U)
    (φ : EqvFib K Ω M U) :
    repAdd ((gAdj K Ω).counit.app M) (toStalk K Ω ((gSh K Ω).obj M) U u φ) = φ.1 u :=
  (repAdd_adjInv K Ω (𝟙 ((gSh K Ω).obj M)) _).trans (adjInvAdd_germ K Ω (𝟙 ((gSh K Ω).obj M)) U u φ)
private instance instIsIsoCounit [IsGalois K Ω] : IsIso (gAdj K Ω).counit := by
  rw [NatTrans.isIso_iff_isIso_app]; intro M; let ESh := (gSh K Ω).obj M; let Φ := specPt K Ω
  have hbij : Function.Bijective (repAdd ((gAdj K Ω).counit.app M)) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨U, u, φ, rfl⟩ := exists_germ_eq K Ω _ y; let φ' : EqvFib K Ω M U := φ
      have hy' : φ'.1 u = 0 := (counit_germ K Ω M U u φ').symm.trans hy
      obtain ⟨E, _, _, _, _, f, χ, hfχ⟩ := exists_etale_field_fact K Ω U u.left (Over.w u)
      let w₀ := specFieldLift K Ω χ; have hfw₀ : Φ.fiber.map f w₀ = u := cmE hfχ
      have hres0 : ESh.obj.map f.op φ' = 0 := sfExt fun w ↦ by
        obtain ⟨σ, rfl⟩ := specFieldLift_trans K Ω χ w; change φ'.1 (Φ.fiber.map f (σ • w₀)) = 0
        rw [galFiber_map_smul, hfw₀, φ'.2, hy', smul_zero]
      have hgerm : toStalk K Ω ESh U u φ' =
          toStalk K Ω ESh (specFieldEtale K E) w₀ (ESh.obj.map f.op φ') := by
        rw [← hfw₀]; exact (congr_hom (Φ.toPresheafFiber_w f w₀ ESh.obj) φ').symm
      change toStalk K Ω ESh U u φ' = 0; rw [hgerm, hres0, map_zero]
    · have hnhds := (continuousSMul_iff_stabilizer_isOpen.mp M.continuousSMul m).mem_nhds
        (MulAction.stabilizer Gal(Ω/K) m).one_mem
      rw [krullTopology_mem_nhds_one_iff] at hnhds; obtain ⟨L, hLfin, hLsub⟩ := hnhds
      have : FiniteDimensional K L := hLfin
      have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L Ω
      let W := specFieldEtale K L; let w₀ := specFieldLift K Ω L.val
      have htrans := specFieldLift_trans K Ω L.val
      have hstab : ∀ σ τ : Gal(Ω/K), σ • w₀ = τ • w₀ → σ • m = τ • m := fun σ τ hστ ↦ by
        have hfix : τ⁻¹ * σ ∈ L.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
          have hspec : specGalAut K Ω (τ⁻¹ * σ) ≫ Spec.map (crHom L.val.toRingHom) =
              Spec.map (crHom L.val.toRingHom) :=
            congrArg CommaMorphism.left (by rw [mul_smul, hστ, inv_smul_smul] : (τ⁻¹ * σ) • w₀ = w₀)
          rw [specGalAut, ← Spec.map_comp] at hspec; exact congr($(spec_inj hspec).hom ⟨x, hx⟩)
        rw [show σ • m = τ • ((τ⁻¹ * σ) • m) by rw [← mul_smul, mul_inv_cancel_left], hLsub hfix]
      let φ : EqvFib K Ω M W := ⟨fun w ↦ (htrans w).choose • m, fun σ w ↦ by
        dsimp only; rw [← hstab (σ * (htrans w).choose) (htrans (σ • w)).choose
          (by rw [mul_smul, (htrans w).choose_spec, (htrans (σ • w)).choose_spec]), mul_smul]⟩
      exact ⟨toStalk K Ω ESh W w₀ φ, (counit_germ K Ω M W w₀ φ).trans
        ((hstab _ _ (by rw [(htrans w₀).choose_spec, one_smul])).trans (one_smul _ m))⟩
  let eAdd := AddEquiv.ofBijective _ hbij
  refine ⟨repMk eAdd.symm.toAddMonoidHom fun σ m ↦ hbij.1 (by
      change eAdd (eAdd.symm (σ • m)) = repAdd ((gAdj K Ω).counit.app M) (σ • eAdd.symm m)
      rw [eAdd.apply_symm_apply, repEqv]; change σ • m = σ • eAdd (eAdd.symm m)
      rw [eAdd.apply_symm_apply]),
    rep_ext fun x ↦ by rw [repAdd_comp, repAdd_id, repAdd_mk]; exact eAdd.symm_apply_apply x,
    rep_ext fun m ↦ by rw [repAdd_comp, repAdd_id, repAdd_mk]; exact eAdd.apply_symm_apply m⟩
/-- The point `specGeomPoint K Ω` alone is conservative on `(Spec K).smallEtaleTopology`. -/
theorem isConservative_specGeomPoint : (ObjectProperty.ofObj fun _ : Unit ↦
      Scheme.pointSmallEtale (specGeomPoint K Ω)).IsConservativeFamilyOfPoints :=
  Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ specGeomPoint K Ω) (by
    ext x; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨(), default, Subsingleton.elim _ _⟩)
private instance instReflectsIsoStalk : (gFun K Ω).ReflectsIsomorphisms where
  reflects {F G} φ _ := by
    let e := asIso ((gFun K Ω).map φ)
    have hstalk : IsIso ((specPt K Ω).sheafFiber.map φ) := ⟨abHom (repAdd e.inv),
      by ext x; let x' : ((gFun K Ω).obj F).V := x
         have h := congrArg (fun f : (gFun K Ω).obj F ⟶ _ ↦ repAdd f x') e.hom_inv_id
         change repAdd e.inv (stalkMapAdd K Ω φ x') = x'; rwa [← repAdd_stalkMap K Ω φ x'],
      by ext y; let y' : ((gFun K Ω).obj G).V := y
         have h := congrArg (fun f : (gFun K Ω).obj G ⟶ _ ↦ repAdd f y') e.inv_hom_id
         change stalkMapAdd K Ω φ (repAdd e.inv y') = y'; rwa [← repAdd_stalkMap K Ω φ]⟩
    have : ∀ Φ : (ObjectProperty.ofObj fun _ : Unit ↦ specPt K Ω).FullSubcategory,
        IsIso (Φ.obj.sheafFiber.map φ) := by rintro ⟨_, ⟨⟩⟩; exact hstalk
    exact ((isConservative_specGeomPoint K Ω).jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso φ
private instance instIsIsoUnit [IsGalois K Ω] : IsIso (gAdj K Ω).unit := by
  rw [NatTrans.isIso_iff_isIso_app]; intro F; let L := gFun K Ω; let u := (gAdj K Ω).unit.app F
  let c := (gAdj K Ω).counit.app (L.obj F); have : IsIso c := NatIso.isIso_app_of_isIso _ _
  have hcomp : L.map u ≫ c = 𝟙 _ := (gAdj K Ω).left_triangle_components F
  have : IsIso (L.map u ≫ c) := by rw [hcomp]; infer_instance
  have : IsIso (L.map u) := IsIso.of_isIso_comp_right (L.map u) c; exact isIso_of_reflects_iso u L
/-- **Galois equivalence** (SGA 4 VIII §2; Milne II §1): `(Spec K)_ét` sheaves ≃ `G_K`-modules. -/
def smallEtaleSheafEquivDiscreteRep [IsGalois K Ω] :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ≌
      TauCeti.DiscreteRep.{0, u, u} ℤ Gal(Ω/K) := (galoisStalkAdjunction K Ω).toEquivalence
/-- The forward functor of `smallEtaleSheafEquivDiscreteRep` is `galoisStalkFunctor`. -/
@[simp] theorem smallEtaleSheafEquivDiscreteRep_functor [IsGalois K Ω] :
    (smallEtaleSheafEquivDiscreteRep K Ω).functor = galoisStalkFunctor K Ω := (rfl)
/-- The inverse functor of `smallEtaleSheafEquivDiscreteRep` is `etaleSheafOfDiscreteRep`. -/
@[simp] theorem smallEtaleSheafEquivDiscreteRep_inverse [IsGalois K Ω] :
    (smallEtaleSheafEquivDiscreteRep K Ω).inverse = etaleSheafOfDiscreteRep K Ω := (rfl)
/-- Equivalence of small étale sheaves on `Spec K` and smooth discrete `Gal(Ω/K)`-reps. -/
def smallEtaleSheafEquivSmoothTopRep [IsGalois K Ω] :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ≌
      TauCeti.SmoothDiscreteTopRep.{0, u, u} ℤ Gal(Ω/K) :=
  (smallEtaleSheafEquivDiscreteRep K Ω).trans (TauCeti.discreteRepEquivSmoothTopRep ℤ Gal(Ω/K))
/-- Forward functor of `smallEtaleSheafEquivSmoothTopRep`. -/
@[simp] theorem smallEtaleSheafEquivSmoothTopRep_functor [IsGalois K Ω] :
    (smallEtaleSheafEquivSmoothTopRep K Ω).functor =
      galoisStalkFunctor K Ω ⋙ TauCeti.toSmoothDiscrete ℤ Gal(Ω/K) := (rfl)
/-- Inverse functor of `smallEtaleSheafEquivSmoothTopRep`. -/
@[simp] theorem smallEtaleSheafEquivSmoothTopRep_inverse [IsGalois K Ω] :
    (smallEtaleSheafEquivSmoothTopRep K Ω).inverse =
      TauCeti.ofSmoothDiscrete ℤ Gal(Ω/K) ⋙ etaleSheafOfDiscreteRep K Ω := (rfl)
end GaloisEquivalence
/-! ### 3. All-Degree Cohomology Comparison and Functoriality -/
section CohomologyComparison
private def topModuleToAb : TopModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} where
  obj M := abOf M; map f := abHom f.hom.toLinearMap.toAddMonoidHom
private instance : topModuleToAb.{u}.Additive where
private def scHomEquiv (S : ShortComplex (TopModuleCat.{u} ℤ)) [S.HasHomology] :
    (S.map topModuleToAb).homology ≃+ S.homology := by
  let SAb := S.map topModuleToAb; let iC := abHom S.iCycles.hom.toLinearMap.toAddMonoidHom
  let cycHom : abOf S.cycles ⟶ SAb.cycles :=
    SAb.liftCycles iC (abExt (by ext z; exact congr_hom S.iCycles_g z))
  have hcyc_i : cycHom ≫ SAb.iCycles = iC := SAb.liftCycles_i _ _
  let cycMap : S.cycles →ₗ[ℤ] SAb.homology :=
    addToIntLin inferInstance inferInstance (cycHom ≫ SAb.homologyπ).hom
  have hcyc (z : S.cycles) : cycMap z = SAb.homologyπ (cycHom z) := addToIntLin_apply _ _ _ z
  have hker : ∀ z : S.cycles, S.homologyπ z = 0 → cycMap z = 0 := fun z hz ↦ by
    rw [hcyc]; obtain ⟨y, rfl⟩ := S.homologyπ_eq_zero_iff.mp hz
    have hcy : cycHom (S.toCycles y) = SAb.toCycles y :=
      (AddCommGrpCat.mono_iff_injective SAb.iCycles).mp inferInstance (by
        rw [← ccApp, hcyc_i]
        exact (congr_hom S.toCycles_i y).trans (congr_hom SAb.toCycles_i y).symm)
    rw [hcy]; exact congr_hom SAb.toCycles_comp_homologyπ y
  refine (AddEquiv.ofBijective (S.descHomologyₗ cycMap hker).toAddMonoidHom
      ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩).symm
  · obtain ⟨z, rfl⟩ := S.homologyπ_surjective x
    have hxz : SAb.homologyπ (cycHom z) = 0 := by
      simpa [ShortComplex.descHomologyₗ_π, hcyc] using hx
    let scH := ShortComplex.mk SAb.toCycles SAb.homologyπ SAb.toCycles_comp_homologyπ
    obtain ⟨w, hw⟩ := (scH.ab_exact_iff.mp
      (ShortComplex.exact_of_g_is_cokernel _ SAb.homologyIsCokernel)) (cycHom z) hxz
    refine S.homologyπ_eq_zero_iff.mpr ⟨w, S.iCycles_injective ?_⟩
    have h1 := congrArg SAb.iCycles hw; rw [← ccApp, ShortComplex.toCycles_i] at h1
    exact (congr_hom S.toCycles_i w).trans
      (h1.trans ((ccApp cycHom SAb.iCycles z).symm.trans (congr_hom hcyc_i z)))
  · obtain ⟨z', rfl⟩ := (AddCommGrpCat.epi_iff_surjective SAb.homologyπ).mp inferInstance y
    refine ⟨S.homologyπ (S.cyclesMkOfEq (SAb.iCycles z') (congr_hom SAb.iCycles_g z')), ?_⟩
    change S.descHomologyₗ cycMap hker (S.homologyπ _) = SAb.homologyπ z'
    rw [ShortComplex.descHomologyₗ_π, hcyc]; congr 1
    exact (AddCommGrpCat.mono_iff_injective SAb.iCycles).mp inferInstance
      (by rw [← ccApp, hcyc_i]; exact S.iCycles_cyclesMkOfEq _ _)
private lemma scHomEquiv_π (S : ShortComplex (TopModuleCat.{u} ℤ)) [S.HasHomology]
    (z' : (S.map topModuleToAb).cycles) :
    scHomEquiv S ((S.map topModuleToAb).homologyπ z') = S.homologyπ
      (S.cyclesMkOfEq ((S.map topModuleToAb).iCycles z')
        (congr_hom (S.map topModuleToAb).iCycles_g z')) := by
  apply (scHomEquiv S).symm.injective; rw [AddEquiv.symm_apply_apply]; symm
  let SAb := S.map topModuleToAb; change S.descHomologyₗ _ _ (S.homologyπ _) = SAb.homologyπ z'
  rw [ShortComplex.descHomologyₗ_π, addToIntLin_apply]
  refine congrArg SAb.homologyπ ((AddCommGrpCat.mono_iff_injective SAb.iCycles).mp inferInstance ?_)
  have hli := SAb.liftCycles_i (abHom S.iCycles.hom.toLinearMap.toAddMonoidHom)
    (abExt (by ext z; exact congr_hom S.iCycles_g z))
  exact ((ccApp _ SAb.iCycles _).symm.trans (congr_hom hli _)).trans (S.iCycles_cyclesMkOfEq _ _)
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
/-- Geometric stalk of a small étale abelian sheaf on `Spec K` as a `TopRep ℤ Gal(Ω/K)`. -/
@[expose] def galoisTopRep (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    TopRep.{u} ℤ Gal(Ω/K) :=
  ((TauCeti.toSmoothDiscrete ℤ Gal(Ω/K)).obj ((galoisStalkFunctor K Ω).obj F)).obj
/-- Morphism in `TopRep ℤ Gal(Ω/K)` induced by a morphism of small étale sheaves on `Spec K`. -/
@[expose] def galoisTopRepMap {F G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) : galoisTopRep K Ω F ⟶ galoisTopRep K Ω G :=
  ((TauCeti.toSmoothDiscrete ℤ Gal(Ω/K)).map ((galoisStalkFunctor K Ω).map φ)).hom
/-- Canonical isomorphism `galoisTopRep K Ω F ≅ ofDiscreteModule ℤ Gal(Ω/K) (galoisStalk K Ω F)`. -/
def galoisTopRepIsoOfDiscreteModule
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    galoisTopRep K Ω F ≅ TauCeti.ofDiscreteModule ℤ Gal(Ω/K) (galoisStalk K Ω F) := Iso.refl _
/-- Action of `galoisTopRepMap` along `galoisTopRepIsoOfDiscreteModule` is `sheafFiber.map`. -/
theorem galoisTopRepMap_comp_iso_apply
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (x : galoisStalk K Ω F) :
    ((galoisTopRepIsoOfDiscreteModule K Ω F).inv ≫ galoisTopRepMap K Ω φ ≫
      (galoisTopRepIsoOfDiscreteModule K Ω G).hom).hom x =
      ((Scheme.pointSmallEtale (specGeomPoint K Ω)).sheafFiber.map φ).hom x := by
  change (galoisTopRepMap K Ω φ).hom x = _; exact addToIntLin_apply _ _ _ x
private abbrev gRep := @galoisTopRep.{u}
private abbrev gMap := @galoisTopRepMap.{u}
private lemma galoisTopRep_isSmooth (F : SpecSh K) : TauCeti.IsSmoothDiscrete ℤ (gRep K Ω F) :=
  ((TauCeti.toSmoothDiscrete ℤ Gal(Ω/K)).obj ((gFun K Ω).obj F)).property
private abbrev shOfS : SRep Gal(Ω/K) ⥤ SpecSh K := TauCeti.ofSmoothDiscrete ℤ Gal(Ω/K) ⋙ gSh K Ω
private lemma shOfS_map_zero {X Y : SRep Gal(Ω/K)} : (shOfS K Ω).map (0 : X ⟶ Y) = 0 :=
  sExt (by ext U φ; exact sfExt fun _ ↦ rfl)
private def gTopEq (X : SRep Gal(Ω/K)) : ((shOfS K Ω).obj X).obj.obj (op (specTop K)) ≃+
      topModuleToAb.obj ((TopRep.invariantsFunctor ℤ Gal(Ω/K)).obj X.obj) :=
  let u₀ : (specPt K Ω).fiber.obj (specTop K) := Over.homMk (specGeomPoint K Ω) (Category.comp_id _)
  { toFun := fun (φ : EqvFib K Ω _ (specTop K)) ↦ ⟨φ.1 u₀, fun σ ↦ by
      have h := φ.2 σ u₀; rw [show σ • u₀ = u₀ from cmE (specGalAut_comp K Ω σ)] at h; exact h.symm⟩
    invFun x := (⟨fun _ ↦ x.1, fun σ _ ↦ (x.2 σ).symm⟩ : EqvFib K Ω _ (specTop K))
    left_inv _ := sfExt fun u ↦ by
      rw [show u = u₀ from cmE ((Category.comp_id u.left).symm.trans (Over.w u))]
    right_inv _ := Subtype.ext rfl, map_add' _ _ := Subtype.ext rfl }
private lemma gTopEq_ev0_comp {X Y : SRep Gal(Ω/K)} (f : X ⟶ Y) (c : specZ K ⟶ (shOfS K Ω).obj X) :
    (gTopEq K Ω Y (sEq₀ _ (specTopT K) (Ext.mk₀ (c ≫ (shOfS K Ω).map f)))).1 =
      f.hom.hom (gTopEq K Ω X (sEq₀ _ (specTopT K) (Ext.mk₀ c))).1 := by
  rw [show Ext.mk₀ (c ≫ (shOfS K Ω).map f) = Sheaf.H.map ((shOfS K Ω).map f) 0 (Ext.mk₀ c) by
    rw [← Ext.mk₀_comp_mk₀]; rfl, ← Sheaf.H.equiv₀_naturality]; rfl
private lemma subsingleton_H_succ_sky (k : ℕ) (A : AddCommGrpCat.{u}) :
    Subsingleton (((specPt K Ω).skyscraperSheaf A).H (k + 1)) := by
  let Φ := specPt K Ω; let P := Φ.skyscraperPresheafFunctor (A := AddCommGrpCat.{u})
  let Sh := Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{u})
  have hepi : ∀ {B C : AddCommGrpCat.{u}} (g : B ⟶ C) [Epi g] (U : (SpecEt K)ᵒᵖ),
      Epi ((P.map g).app U) := fun {B C} g _ U ↦ (AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦ by
    have hg : Function.Surjective g.hom := (AddCommGrpCat.epi_iff_surjective g).mp inferInstance
    let πC u := Pi.π (fun _ : Φ.fiber.obj U.unop ↦ C) u
    let fu u := zHom (A := B) (Function.surjInv hg ((πC u).hom y))
    let s : abOf (ULift ℤ) ⟶ ∏ᶜ fun _ : Φ.fiber.obj U.unop ↦ B := Pi.lift fu
    have hcomp : s ≫ (P.map g).app U = zHom y := Limits.Pi.hom_ext _ _ fun u ↦ abExt (by
      ext ⟨n⟩; have h1 : (s ≫ (P.map g).app U) ≫ πC u = fu u ≫ g :=
        (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (Limits.Pi.map_π (fun _ ↦ g) u)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (by simp [s]))))
      refine (congr_hom h1 ⟨n⟩).trans ?_
      change g.hom (n • Function.surjInv hg ((πC u).hom y)) = (πC u).hom (n • y)
      rw [map_zsmul g.hom, Function.surjInv_eq hg]; exact ((πC u).hom.map_zsmul n y).symm)
    exact ⟨s.hom ⟨1⟩, (show ((P.map g).app U).hom (s.hom ⟨1⟩) =
      (s ≫ (P.map g).app U).hom ⟨1⟩ from rfl).trans ((congr_hom hcomp ⟨1⟩).trans (one_zsmul y))⟩
  let mkS (B : AddCommGrpCat.{u}) :=
    ShortComplex.mk (Injective.ι B) (cokernel.π (Injective.ι B)) (cokernel.condition _)
  have hmkSE : ∀ B, ((mkS B).map Sh).ShortExact := fun B ↦ by
    have hS : (mkS B).ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩
    let _ := hS.mono_f; let _ := hS.epi_g
    have hEpiP : Epi (P.map (mkS B).g) := @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ (hepi (mkS B).g)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
        (Limits.isLimitForkMapOfIsLimit' Sh (mkS B).zero hS.exact.fIsKernel))
      (Functor.map_mono Sh (mkS B).f) ⟨fun {Z} a b hab ↦ sExt
        (hEpiP.left_cancellation a.hom b.hom (congrArg (fun f : _ ⟶ Z ↦ f.hom) hab))⟩
  have hmkI : ∀ B, Injective ((mkS B).map Sh).X₂ := fun B ↦
    Injective.injective_of_adjoint Φ.skyscraperSheafAdjunction (Injective.under B)
  induction k generalizing A with
  | zero =>
    let F := (mkS A).map Sh; have hSE := hmkSE A; have := hmkI A
    have : Subsingleton (F.X₂.H 1) := Abelian.Ext.subsingleton_of_injective _ _ 0
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨w, hw⟩ := (Sheaf.H.exact_δ_map hSE 0 1 rfl z).mp (Subsingleton.elim _ _)
    have := hepi (mkS A).g (op (specTop K))
    obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective ((P.map (mkS A).g).app _)).mp inferInstance
      (sEq₀ _ (specTopT K) w)
    let b' := (sEq₀ F.X₂ (specTopT K)).symm b
    have hw' : Sheaf.H.map F.g 0 b' = w := (sEq₀ _ (specTopT K)).injective <| by
      rw [← Sheaf.H.equiv₀_naturality,
        show Sheaf.H.equiv₀ F.X₂ (specTopT K) b' = b from AddEquiv.apply_symm_apply _ b]; exact hb
    rw [← hw, ← hw']; exact (Sheaf.H.exact_map_δ hSE 0 1 rfl).apply_apply_eq_zero b'
  | succ k ih =>
    have := hmkI A; have : Subsingleton (((mkS A).map Sh).X₃.H (k + 1)) := ih (mkS A).X₃
    have : Subsingleton (((mkS A).map Sh).X₂.H (k + 2)) := Abelian.Ext.subsingleton_of_injective ..
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨w, hw⟩ := (Sheaf.H.exact_δ_map (hmkSE A) _ _ rfl z).mp (Subsingleton.elim _ _)
    rw [← hw, Subsingleton.elim w 0, map_zero]
section GaloisCohomologyProof
variable [IsGalois K Ω]
private def fIso (M : DRep Gal(Ω/K)) : (specPt K Ω).sheafFiber.obj ((gSh K Ω).obj M) ≅ abOf M.V :=
  let e := asIso ((gAdj K Ω).counit.app M)
  { hom := abHom (repAdd e.hom), inv := abHom (repAdd e.inv)
    hom_inv_id := abExt (by ext x; exact congrArg (fun f ↦ repAdd f x) e.hom_inv_id)
    inv_hom_id := abExt (by ext m; exact congrArg (fun f : M ⟶ M ↦ repAdd f m) e.inv_hom_id) }
private lemma fIso_nat {M N : DRep Gal(Ω/K)} (f : M ⟶ N) :
    (specPt K Ω).sheafFiber.map ((gSh K Ω).map f) ≫ (fIso K Ω N).hom =
      (fIso K Ω M).hom ≫ AddCommGrpCat.ofHom (repAdd f) := by
  ext x; exact congrArg (fun g : (gFun K Ω).obj _ ⟶ N ↦ repAdd g x) ((gAdj K Ω).counit.naturality f)
private lemma exact_shOfS {X₁ X₂ X₃ : SRep Gal(Ω/K)} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (hfg : f ≫ g = 0)
    (hex : ∀ x : X₂.obj.V, g.hom.hom x = 0 → ∃ y : X₁.obj.V, f.hom.hom y = x) :
    (ShortComplex.mk ((shOfS K Ω).map f) ((shOfS K Ω).map g)
      (by rw [← Functor.map_comp, hfg]; exact shOfS_map_zero K Ω)).Exact := by
  let S' : ShortComplex AddCommGrpCat.{u} := ShortComplex.mk
    (AddCommGrpCat.ofHom (repAdd ((TauCeti.ofSmoothDiscrete ℤ Gal(Ω/K)).map f)))
    (AddCommGrpCat.ofHom (repAdd ((TauCeti.ofSmoothDiscrete ℤ Gal(Ω/K)).map g))) (abExt (by
      ext x; exact congrArg (fun h : X₁.obj ⟶ X₃.obj ↦ h.hom x)
        (congrArg InducedCategory.Hom.hom hfg)))
  rw [((isConservative_specGeomPoint K Ω).jointlyReflectIsomorphisms AddCommGrpCat.{u}).exact_iff]
  rintro ⟨_, ⟨⟩⟩
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk (fIso K Ω _) (fIso K Ω _) (fIso K Ω _)
    (fIso_nat K Ω _).symm (fIso_nat K Ω _).symm).symm (S'.ab_exact_iff.mpr fun x hx ↦ hex x hx)
private def coindIsoSky (Y : SRep Gal(Ω/K)) : (shOfS K Ω).obj ⟨Y.obj.coind₁, Y.property.coind₁⟩ ≅
      (specPt K Ω).skyscraperSheaf (abOf Y.obj.V) := by
  let Φ := specPt K Ω
  let M := (TauCeti.ofSmoothDiscrete ℤ Gal(Ω/K)).obj ⟨Y.obj.coind₁, Y.property.coind₁⟩
  let P := (gSh K Ω).obj M; let Q := Φ.skyscraperSheaf (abOf Y.obj.V)
  let _ : DiscreteTopology Y.obj.V := Y.property.discreteTopology
  let _ : DistribMulAction Gal(Ω/K) Y.obj.V := TopRep.distribMulAction Y.obj
  let _ : ContinuousSMul Gal(Ω/K) Y.obj.V := Y.property.continuousSMul
  let ρ := Y.obj.ρ; let toF : M.V ≃+ C(Gal(Ω/K), Y.obj.V) := AddEquiv.refl _
  let fTo (G : SpecSh K) (ψ : (gFun K Ω).obj G ⟶ M) : Φ.sheafFiber.obj G ⟶ abOf Y.obj.V := abHom
    { toFun x := toF (repAdd ψ x) 1
      map_zero' := (congrArg (fun z ↦ toF z 1) (repAdd ψ).map_zero).trans rfl
      map_add' a b := (congrArg (fun z ↦ toF z 1) ((repAdd ψ).map_add a b)).trans rfl }
  let fInv (G : SpecSh K) (f : Φ.sheafFiber.obj G ⟶ abOf Y.obj.V) : ((gFun K Ω).obj G).V →+ M.V :=
    { toFun x := toF.symm ⟨fun g ↦ ρ g (f.hom (g⁻¹ • x)), continuous_id.smul
        (continuous_of_discreteTopology.comp (continuous_inv.smul continuous_const))⟩
      map_zero' := ContinuousMap.ext fun g ↦ by
        change ρ g (f.hom (g⁻¹ • (0 : galoisStalk K Ω G))) = 0
        rw [smul_zero]; exact (congrArg (ρ g) (map_zero f.hom)).trans (by simp)
      map_add' a b := ContinuousMap.ext fun g ↦ by
        change ρ g (f.hom (g⁻¹ • (a + b))) = ρ g (f.hom (g⁻¹ • a)) + ρ g (f.hom (g⁻¹ • b))
        rw [smul_add]; exact (congrArg (ρ g) (map_add f.hom _ _)).trans (by simp) }
  have fEq (G : SpecSh K) (f : Φ.sheafFiber.obj G ⟶ abOf Y.obj.V) (σ : Gal(Ω/K))
      (x : ((gFun K Ω).obj G).V) : fInv G f (σ • x) = σ • fInv G f x :=
    ContinuousMap.ext fun g ↦ by
      change ρ g (f.hom (g⁻¹ • (σ • x))) = ρ σ (ρ (σ⁻¹ * g) (f.hom ((σ⁻¹ * g)⁻¹ • x)))
      have hmul := congrArg (fun h ↦ h (f.hom (g⁻¹ • (σ • x)))) (map_mul ρ σ (σ⁻¹ * g))
      simp only [mul_inv_cancel_left] at hmul; rw [mul_inv_rev, inv_inv, mul_smul]; exact hmul
  let frob (G : SpecSh K) : ((gFun K Ω).obj G ⟶ M) ≃ (Φ.sheafFiber.obj G ⟶ abOf Y.obj.V) :=
    { toFun := fTo G, invFun f := repMk (fInv G f) (fEq G f)
      left_inv ψ := rep_ext fun x ↦ ContinuousMap.ext fun g ↦ by
        refine (congrArg (fun z : M.V ↦ toF z g) (repAdd_mk (fInv G (fTo G ψ)) _ x)).trans ?_
        change ρ g (toF (repAdd ψ (g⁻¹ • x)) 1) = toF (repAdd ψ x) g; rw [repEqv]
        change ρ g (ρ g⁻¹ (toF (repAdd ψ x) ((g⁻¹)⁻¹ * 1))) = _; simp
      right_inv f := abExt (by
        ext x; let x' : galoisStalk K Ω G := x
        refine (congrArg (fun z : M.V ↦ toF z 1) (repAdd_mk (fInv G f) _ x')).trans ?_
        change ρ 1 (f.hom ((1 : Gal(Ω/K))⁻¹ • x')) = f.hom x'; simp) }
  let eHom (G : SpecSh K) : (G ⟶ P) ≃ (G ⟶ Q) :=
    (((gAdj K Ω).homEquiv G M).symm.trans (frob G)).trans
      (Φ.skyscraperSheafAdjunction.homEquiv G (abOf Y.obj.V))
  have heHom_nat : ∀ {G₁ G₂} (a : G₁ ⟶ G₂) (b : G₂ ⟶ P), eHom G₁ (a ≫ b) = a ≫ eHom G₂ b := by
    intro G₁ G₂ a b; dsimp [eHom]; rw [← Φ.skyscraperSheafAdjunction.homEquiv_naturality_left]
    congr 1; rw [Adjunction.homEquiv_naturality_left_symm]; apply abExt; ext x
    have hcomp := repAdd_comp ((gFun K Ω).map a) (((gAdj K Ω).homEquiv G₂ M).symm b) x
    change toF (repAdd ((gFun K Ω).map a ≫ _) x) 1 = _
    rw [hcomp]; exact congrArg (fun z ↦ toF z 1) (congrArg (repAdd _) (repAdd_stalkMap K Ω a x))
  refine ⟨eHom P (𝟙 P), (eHom Q).symm (𝟙 Q), (eHom P).injective ?_,
    (heHom_nat _ (𝟙 P)).symm.trans (by rw [Category.comp_id, Equiv.apply_symm_apply])⟩
  rw [heHom_nat, Equiv.apply_symm_apply, Category.comp_id]; rfl
private def sResObj (F : SpecSh K) (n : ℕ) : SRep Gal(Ω/K) :=
  ⟨TopRep.resolutionX (gRep K Ω F) n, (galoisTopRep_isSmooth K Ω F).resolutionX n⟩
private def sResD (F : SpecSh K) (n : ℕ) : sResObj K Ω F n ⟶ sResObj K Ω F (n + 1) :=
  ObjectProperty.homMk (TopRep.d (gRep K Ω F) n)
private lemma sResD_comp (F : SpecSh K) (n : ℕ) : sResD K Ω F n ≫ sResD K Ω F (n + 1) = 0 :=
  ObjectProperty.hom_ext _ (TopRep.d_comp_d (gRep K Ω F) n)
private lemma exact_sRes (F : SpecSh K) (n : ℕ) :
    (ShortComplex.mk ((shOfS K Ω).map (sResD K Ω F n)) ((shOfS K Ω).map (sResD K Ω F (n + 1)))
      (by rw [← Functor.map_comp, sResD_comp]; exact shOfS_map_zero K Ω)).Exact :=
  exact_shOfS K Ω (sResD K Ω F n) (sResD K Ω F (n + 1)) (sResD_comp K Ω F n) fun G hG ↦ by
    let G' : (TopRep.resolutionX (gRep K Ω F) (n + 1)).V := G; refine ⟨G' 1, ?_⟩
    have h : ((TopRep.d (gRep K Ω F) (n + 1)).hom G') 1 = 0 :=
      congrArg (fun H : C(Gal(Ω/K), _) ↦ H 1) hG
    rw [TopRep.hom_d_succ_apply_apply] at h; exact (sub_eq_zero.mp h).symm
private def gRes (F : SpecSh K) : CochainComplex (SpecSh K) ℕ :=
  CochainComplex.of (fun n ↦ (shOfS K Ω).obj (sResObj K Ω F (n + 1)))
    (fun n ↦ (shOfS K Ω).map (sResD K Ω F (n + 1)))
    (fun n ↦ by rw [← Functor.map_comp, sResD_comp]; exact shOfS_map_zero K Ω)
private lemma gRes_d (F : SpecSh K) (n : ℕ) :
    (gRes K Ω F).d n (n + 1) = (shOfS K Ω).map (sResD K Ω F (n + 1)) := by
  simp [gRes, CochainComplex.of]
private def gAug (F : SpecSh K) : F ⟶ (gRes K Ω F).X 0 :=
  (gAdj K Ω).unit.app F ≫ (shOfS K Ω).map (sResD K Ω F 0)
private lemma gAug_d (F : SpecSh K) : gAug K Ω F ≫ (gRes K Ω F).d 0 1 = 0 := by
  rw [gAug, gRes_d]; apply sExt; ext U s; exact sfExt fun u ↦
    congrArg (fun h : TopRep.resolutionX (gRep K Ω F) 0 ⟶ TopRep.resolutionX (gRep K Ω F) 2 ↦
      h.hom (toStalk K Ω F U.unop u s)) (TopRep.d_comp_d (gRep K Ω F) 0)
private instance mono_gAug (F : SpecSh K) : Mono (gAug K Ω F) := by
  have hM : Mono ((shOfS K Ω).map (sResD K Ω F 0)) := ⟨fun {Z} f₁ f₂ h ↦ sExt (by
    ext U s; exact sfExt fun u ↦ congrArg (fun φ : C(Gal(Ω/K), _) ↦ φ 1) (congrFun
      (congrArg Subtype.val (congr_hom (congrArg (fun k : Z ⟶ _ ↦ k.hom.app U) h) s)) u))⟩
  have := NatIso.isIso_app_of_isIso (gAdj K Ω).unit F
  exact ⟨fun f₁ f₂ h ↦ (cancel_mono ((gAdj K Ω).unit.app F)).mp (hM.right_cancellation _ _
    ((Category.assoc f₁ _ _).trans (h.trans (Category.assoc f₂ _ _).symm)))⟩
private lemma gEx0 (F : SpecSh K) :
    (ShortComplex.mk (gAug K Ω F) ((gRes K Ω F).d 0 1) (gAug_d K Ω F)).Exact := by
  let S₁ := ShortComplex.mk ((shOfS K Ω).map (sResD K Ω F 0)) ((shOfS K Ω).map (sResD K Ω F 1))
    (by rw [← Functor.map_comp, sResD_comp]; exact shOfS_map_zero K Ω)
  let eU := @asIso _ _ _ _ ((gAdj K Ω).unit.app F) (NatIso.isIso_app_of_isIso (gAdj K Ω).unit F)
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := S₁)
    (S₂ := ShortComplex.mk (gAug K Ω F) ((gRes K Ω F).d 0 1) (gAug_d K Ω F))
    eU.symm (Iso.refl _) (Iso.refl _)
    (by change eU.inv ≫ (eU.hom ≫ (shOfS K Ω).map (sResD K Ω F 0)) =
          (shOfS K Ω).map (sResD K Ω F 0) ≫ 𝟙 _
        exact ((Category.assoc eU.inv eU.hom _).symm.trans
          (by rw [eU.inv_hom_id]; exact Category.id_comp _)).trans (Category.comp_id _).symm)
    (by change 𝟙 _ ≫ (gRes K Ω F).d 0 1 = (shOfS K Ω).map (sResD K Ω F 1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, gRes_d])) (exact_sRes K Ω F 0)
private lemma gExS (F : SpecSh K) (n : ℕ) : (gRes K Ω F).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  let S₁ := ShortComplex.mk ((shOfS K Ω).map (sResD K Ω F (n + 1)))
    ((shOfS K Ω).map (sResD K Ω F (n + 2)))
    (by rw [← Functor.map_comp, sResD_comp]; exact shOfS_map_zero K Ω)
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := S₁)
    (S₂ := (gRes K Ω F).sc' n (n + 1) (n + 2)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by change 𝟙 _ ≫ (gRes K Ω F).d n (n + 1) = (shOfS K Ω).map (sResD K Ω F (n + 1)) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, gRes_d])
    (by change 𝟙 _ ≫ (gRes K Ω F).d (n + 1) (n + 2) = (shOfS K Ω).map (sResD K Ω F (n + 2)) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, gRes_d])) (exact_sRes K Ω F (n + 1))
private lemma gAcy (F : SpecSh K) (j k : ℕ) : Subsingleton (((gRes K Ω F).X j).H (k + 1)) := by
  let e := coindIsoSky K Ω (sResObj K Ω F j)
  have := subsingleton_H_succ_sky K Ω k (abOf (sResObj K Ω F j).obj.V)
  have hinj : Function.Injective (Sheaf.H.map e.hom (k + 1)) := fun a b hab ↦ by
    simpa [← Sheaf.H.map_comp_apply, e.hom_inv_id] using congrArg (Sheaf.H.map e.inv (k + 1)) hab
  exact ⟨fun x y ↦ hinj (Subsingleton.elim _ _)⟩
private instance instAdditiveSpecSec : (specSec K).Additive where map_add := rfl
private def specTopCorep : (specSec K ⋙ forget AddCommGrpCat).CorepresentableBy (specZ K) :=
  let adj := constantSheafAdj (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} (specTopT K)
  { homEquiv {F} := ((adj.homAddEquiv (.of (ULift ℤ)) F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toEquiv
    homEquiv_comp {F G} g f := by
      change (adj.homEquiv _ _ (f ≫ g)).hom ⟨1⟩ = g.hom.app (op _) ((adj.homEquiv _ _ f).hom ⟨1⟩)
      rw [adj.homEquiv_naturality_right]; rfl }
private lemma specTopCorep_homEquiv {F : SpecSh K} (c : specZ K ⟶ F) :
    (specTopCorep K).homEquiv c = Sheaf.H.equiv₀ F (specTopT K) (Ext.mk₀ c) := by
  have hmk : Ext.addEquiv₀ (Ext.mk₀ c) = c := Ext.addEquiv₀.apply_symm_apply c
  rw [Sheaf.H.equiv₀, AddEquiv.trans_apply, hmk]; rfl
private def gSecIso (F : SpecSh K) : ((specSec K).mapHomologicalComplex _).obj (gRes K Ω F) ≅
      (topModuleToAb.mapHomologicalComplex _).obj (gCh (gRep K Ω F)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (gTopEq K Ω (sResObj K Ω F (n + 1))).toAddCommGrpIso) (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij; apply abExt; ext s; apply Subtype.ext
      dsimp only [Functor.mapHomologicalComplex_obj_d]; rw [gRes_d]
      exact TopRep.homogeneousCochains.d_apply (gRep K Ω F) i _)
/-- **Galois–étale comparison** (SGA 4 VIII; Milne III §1): `H^q_ét(Spec K, F) ≃+ H^q_cont`. -/
def etaleCohomologyEquivContCohomology
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    F.H q ≃+ continuousCohomology q (galoisTopRep K Ω F) :=
  ((CochainComplex.extAddEquivHomologyOfResolution (gAug K Ω F) (gAug_d K Ω F)
    (gEx0 K Ω F) (gExS K Ω F) (gAcy K Ω F) (specSec K) (specTopCorep K) q).trans
    (HomologicalComplex.homologyMapIso (gSecIso K Ω F) q).addCommGroupIsoToAddEquiv).trans
    (scHomEquiv ((gCh (gRep K Ω F)).sc q))
private lemma gRes_cycle (F : SpecSh K) {q : ℕ}
    (c : specZ K ⟶ (gRes K Ω F).X q) (hc : c ≫ (gRes K Ω F).d q (q + 1) = 0) :
    ((gCh (gRep K Ω F)).d q (q + 1)).hom (gTopEq K Ω (sResObj K Ω F (q + 1))
      (sEq₀ ((gRes K Ω F).X q) (specTopT K) (Ext.mk₀ c))) = 0 := by
  have h0 : gTopEq K Ω (sResObj K Ω F (q + 1 + 1)) (sEq₀ ((gRes K Ω F).X (q + 1)) (specTopT K)
      (Ext.mk₀ (c ≫ (gRes K Ω F).d q (q + 1)))) = 0 := by
    rw [hc, Ext.mk₀_zero, map_zero]; exact map_zero _
  have h1 : Ext.mk₀ (c ≫ (gRes K Ω F).d q (q + 1)) =
      Sheaf.H.map ((gRes K Ω F).d q (q + 1)) 0 (Ext.mk₀ c) := by rw [← Ext.mk₀_comp_mk₀]; rfl
  have hnat : ((gCh (gRep K Ω F)).d q (q + 1)).hom (gTopEq K Ω (sResObj K Ω F (q + 1))
        (sEq₀ ((gRes K Ω F).X q) (specTopT K) (Ext.mk₀ c))) = gTopEq K Ω (sResObj K Ω F (q + 1 + 1))
        (sEq₀ ((gRes K Ω F).X (q + 1)) (specTopT K) (Sheaf.H.map ((gRes K Ω F).d q (q + 1)) 0
          (Ext.mk₀ c))) := by
    rw [← Sheaf.H.equiv₀_naturality]; exact congr_hom ((gSecIso K Ω F).hom.comm q (q + 1)) _
  exact hnat.trans ((congrArg (fun z ↦ gTopEq K Ω _ (sEq₀ _ (specTopT K) z)) h1.symm).trans h0)
private lemma etaleCoh_extMk (F : SpecSh K) {q : ℕ}
    (c : specZ K ⟶ (gRes K Ω F).X q) (hc : c ≫ (gRes K Ω F).d q (q + 1) = 0) :
    etaleCohomologyEquivContCohomology K Ω F q
        ((gRes K Ω F).extMk (gAug K Ω F) (gAug_d K Ω F) (gEx0 K Ω F) (gExS K Ω F) c hc) =
      ContinuousCohomology.π (gRep K Ω F) q ((gCh (gRep K Ω F)).cyclesMkOfEq
        (gTopEq K Ω _ (sEq₀ _ (specTopT K) (Ext.mk₀ c))) (q + 1) (by simp)
        (gRes_cycle K Ω F c hc)) := by
  let GF := specSec K; let KF := gRes K Ω F; let GFK := (GF.mapHomologicalComplex _).obj KF
  let C := gCh (gRep K Ω F); let iso := gSecIso K Ω F
  let s₀ : ((KF.X q).obj.obj (op (specTop K)) : Type u) := (specTopCorep K).homEquiv c
  have hf₀ : (zHom s₀ : abOf (ULift ℤ) ⟶ GF.obj (KF.X q)) ≫ GFK.d q (q + 1) = 0 := abExt (by
    ext ⟨n⟩; change (GF.map (KF.d q (q + 1))).hom (n • s₀) = 0; rw [map_zsmul]
    have hz : (GF.map (KF.d q (q + 1))).hom s₀ = 0 := by
      change ((GF ⋙ forget AddCommGrpCat).map (KF.d q (q + 1))) ((specTopCorep K).homEquiv c) = 0
      rw [← (specTopCorep K).homEquiv_comp, hc, specTopCorep_homEquiv, Ext.mk₀_zero, map_zero]; rfl
    exact (congrArg (n • ·) hz).trans (smul_zero n))
  let c₀ : GFK.cycles q := GFK.liftCycles (zHom s₀) (q + 1) (by simp) hf₀ ⟨1⟩
  have hc₀ : GFK.iCycles q c₀ = (specTopCorep K).homEquiv c :=
    (congr_hom (GFK.liftCycles_i (zHom s₀) (q + 1) (by simp) hf₀) ⟨1⟩).trans (one_zsmul s₀)
  change scHomEquiv (C.sc q) ((HomologicalComplex.homologyMapIso iso q).hom
    (CochainComplex.extAddEquivHomologyOfResolution _ _ _ _ _ _ _ q _)) = _
  rw [CochainComplex.extAddEquivHomologyOfResolution_extMk _ _ _ _ _ _ _ c hc c₀ hc₀,
    show (HomologicalComplex.homologyMapIso iso q).hom (GFK.homologyπ q c₀) =
      ((topModuleToAb.mapHomologicalComplex _).obj C).homologyπ q
        (HomologicalComplex.cyclesMap iso.hom q c₀) from
      congr_hom (HomologicalComplex.homologyπ_naturality iso.hom q) c₀]
  refine (scHomEquiv_π (C.sc q) (HomologicalComplex.cyclesMap iso.hom q c₀)).trans (congrArg _ ?_)
  apply C.iCycles_injective q; have hci := congr_hom (HomologicalComplex.cyclesMap_i iso.hom q) c₀
  rw [ccApp, ccApp, hc₀, specTopCorep_homEquiv] at hci
  exact (ShortComplex.iCycles_cyclesMkOfEq _ _ _).trans
    (hci.trans (HomologicalComplex.iCycles_cyclesMkOfEq _ _ (q + 1) (by simp) _).symm)
private def topRepResMapId {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y) (n : ℕ) : TopRep.resolutionX X n ⟶ TopRep.resolutionX Y n :=
  rMap (ContinuousMonoidHom.id G) f n
private lemma topRepResMapId_d_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y) (n : ℕ)
    (x : (TopRep.resolutionX X n).V) : (TopRep.d Y n).hom ((topRepResMapId f n).hom x) =
      (topRepResMapId f (n + 1)).hom ((TopRep.d X n).hom x) :=
  TauCeti.ContinuousCohomology.resolutionMap_d_apply (ContinuousMonoidHom.id G) f n x
private def gResMap {F G : SpecSh K} (φ : F ⟶ G) : gRes K Ω F ⟶ gRes K Ω G where
  f n := (shOfS K Ω).map (ObjectProperty.homMk (topRepResMapId (gMap K Ω φ) (n + 1)) :
    sResObj K Ω F (n + 1) ⟶ sResObj K Ω G (n + 1))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij; rw [gRes_d, gRes_d]; apply sExt; ext U s; refine sfExt fun u ↦ ?_
    exact topRepResMapId_d_apply (gMap K Ω φ) (i + 1) (s.1 u)
private lemma gAug_nat {F G : SpecSh K} (φ : F ⟶ G) :
    gAug K Ω F ≫ (gResMap K Ω φ).f 0 = φ ≫ gAug K Ω G := by
  apply sExt; ext U s; refine sfExt fun u ↦ ?_
  exact (topRepResMapId_d_apply (gMap K Ω φ) 0
    (toStalk K Ω F U.unop u s : (gRep K Ω F).V)).symm.trans
    (congrArg (TopRep.d (gRep K Ω G) 0).hom ((repAdd_stalkMap K Ω φ _).trans
      (congr_hom ((specPt K Ω).toPresheafFiber_naturality φ.hom U.unop u) s)))
private lemma contCoh_map_π {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ρ : H →ₜ* G)
    {X : TopRep.{u} ℤ G} {Y : TopRep.{u} ℤ H} (f : TopRep.res ρ X ⟶ Y) (q : ℕ)
    (a : (gCh X).X q) (ha : ((gCh X).d q (q + 1)).hom a = 0)
    (b : (gCh Y).X q) (hb : ((gCh Y).d q (q + 1)).hom b = 0)
    (h : b.1 = (rMap ρ f (q + 1)).hom a.1) :
    ContinuousCohomology.π Y q ((gCh Y).cyclesMkOfEq b (q + 1) (by simp) hb) =
      (ContinuousCohomology.map ρ f q).hom
        (ContinuousCohomology.π X q ((gCh X).cyclesMkOfEq a (q + 1) (by simp) ha)) := by
  refine (congrArg (ContinuousCohomology.π Y q) ?_).trans
    (TauCeti.ContinuousCohomology.map_π_apply ρ f q _).symm
  apply (gCh Y).iCycles_injective q
  refine Eq.trans ?_ (TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply ρ f q _).symm
  apply Subtype.ext; rw [TauCeti.ContinuousCohomology.coe_cochainsMap_f_apply]
  exact (congrArg Subtype.val ((gCh Y).iCycles_cyclesMkOfEq b _ _ hb)).trans
    (h.trans (congrArg _ (congrArg Subtype.val ((gCh X).iCycles_cyclesMkOfEq a _ _ ha)).symm))
private lemma contCoh_coeff_π {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y) (q : ℕ) {a : (gCh X).X q} {ha} {b : (gCh Y).X q} {hb}
    (h : b.1 = (topRepResMapId f (q + 1)).hom a.1) :
    ContinuousCohomology.π Y q ((gCh Y).cyclesMkOfEq b (q + 1) (by simp) hb) =
      (TauCeti.ContinuousCohomology.coeffMap f q).hom
        (ContinuousCohomology.π X q ((gCh X).cyclesMkOfEq a (q + 1) (by simp) ha)) := by
  rw [TauCeti.ContinuousCohomology.coeffMap_def]; exact contCoh_map_π (.id G) f q a ha b hb h
/-- **Functoriality in the sheaf `F`** of `etaleCohomologyEquivContCohomology`. -/
theorem etaleCohomologyEquivContCohomology_naturality_sheaf
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (q : ℕ)
    (x : F.H q) : etaleCohomologyEquivContCohomology K Ω G q (Sheaf.H.map φ q x) =
      (TauCeti.ContinuousCohomology.coeffMap (galoisTopRepMap K Ω φ) q).hom
        (etaleCohomologyEquivContCohomology K Ω F q x) := by
  obtain ⟨c, hc, rfl⟩ := (gRes K Ω F).extMk_surjective (gAug K Ω F) (gAug_d K Ω F)
    (gEx0 K Ω F) (gExS K Ω F) (gAcy K Ω F) x
  have hmap := (gRes K Ω F).extMk_comp_mk₀ (gAug K Ω F) (gAug_d K Ω F) (gEx0 K Ω F) (gExS K Ω F)
    (gAug K Ω G) (gAug_d K Ω G) (gEx0 K Ω G) (gExS K Ω G) (gAug_nat K Ω φ) c hc
  rw [show Sheaf.H.map φ q _ = _ from hmap, etaleCoh_extMk, etaleCoh_extMk]
  exact contCoh_coeff_π (gMap K Ω φ) q (gTopEq_ev0_comp K Ω
    (ObjectProperty.homMk (topRepResMapId (gMap K Ω φ) (q + 1)) :
      sResObj K Ω F (q + 1) ⟶ sResObj K Ω G (q + 1)) c)
end GaloisCohomologyProof
section FieldFunctoriality
private abbrev sBC (L : Type u) [Field L] [Algebra K L] := (specMap K L).smallEtaleBaseChange
private abbrev sPush (L : Type u) [Field L] [Algebra K L] := (specMap K L).smallEtalePushforward Ab
private abbrev sPull (L : Type u) [Field L] [Algebra K L] := (specMap K L).smallEtalePullback Ab
private abbrev sAdj (L : Type u) [Field L] [Algebra K L] := (specMap K L).smallEtaleAdjunction Ab
variable {L : Type u} [Field L] [Algebra K L]
private lemma τSpec_w (τ : kSep K →ₐ[K] kSep L) :
    Spec.map (crHom τ.toRingHom) ≫ specGeomPoint K (kSep K) =
      specGeomPoint L (kSep L) ≫ specMap K L := by
  rw [specGeomPoint, specGeomPoint, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (crExt (RingHom.ext fun c ↦ by
    change τ (algebraMap K (kSep K) c) = algebraMap L _ (algebraMap K L c)
    rw [τ.commutes, ← IsScalarTower.algebraMap_apply]))
private def τOver (τ : kSep K →ₐ[K] kSep L) :
    Over.mk (specGeomPoint L (kSep L) ≫ specMap K L) ⟶ Over.mk (specGeomPoint K (kSep K)) :=
  Over.homMk (Spec.map (crHom τ.toRingHom)) (τSpec_w K τ)
private lemma τStep1_bij (τ : kSep K →ₐ[K] kSep L) (U : SpecEt K) :
    Function.Bijective (fun u : (specPt K (kSep K)).fiber.obj U ↦
      (τOver K τ ≫ u : Over.mk (specGeomPoint L (kSep L) ≫ specMap K L) ⟶
        (Scheme.Etale.forget (Spec (.of K))).obj U)) := by
  let s₁ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of K)) :=
    ⟨kSep L, specGeomPoint L (kSep L) ≫ specMap K L⟩
  let s₂ : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of K)) :=
    ⟨kSep K, specGeomPoint K (kSep K)⟩
  let ψ := (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor (Spec (.of K))).map
    (⟨Spec.map (crHom τ.toRingHom), τSpec_w K τ⟩ : s₁ ⟶ s₂)
  have := (GrothendieckTopology.Point.isIso_iff_isIso_hom ψ).mp inferInstance
  exact (isIso_iff_bijective _).mp (NatIso.isIso_app_of_isIso ψ.hom U)
private def τEq (τ : kSep K →ₐ[K] kSep L) (U : SpecEt K) : (specPt K (kSep K)).fiber.obj U ≃
      (specPt L (kSep L)).fiber.obj ((sBC K L).obj U) :=
  let eU := (specMap K L).smallEtaleBaseChangeCompForgetIso.app U
  ((Equiv.ofBijective _ (τStep1_bij K τ U)).trans ((Over.mapPullbackAdj (specMap K L)).homEquiv
    (Over.mk (specGeomPoint L (kSep L))) ((Scheme.Etale.forget _).obj U))).trans
    { toFun h := h ≫ eU.inv, invFun h := h ≫ eU.hom
      left_inv h := (Category.assoc h eU.inv eU.hom).trans
        ((congrArg (h ≫ ·) eU.inv_hom_id).trans (Category.comp_id h))
      right_inv h := (Category.assoc h eU.hom eU.inv).trans
        ((congrArg (h ≫ ·) eU.hom_inv_id).trans (Category.comp_id h)) }
private lemma τEq_eU (τ : kSep K →ₐ[K] kSep L) (U : SpecEt K)
    (u : (specPt K (kSep K)).fiber.obj U) :
    (τEq K τ U u : Over.mk (specGeomPoint L (kSep L)) ⟶ _) ≫
        ((specMap K L).smallEtaleBaseChangeCompForgetIso.app U).hom =
      (Over.mapPullbackAdj (specMap K L)).homEquiv _ _ (τOver K τ ≫ u) :=
  let e := (specMap K L).smallEtaleBaseChangeCompForgetIso.app U
  (Category.assoc _ e.inv e.hom).trans ((congrArg (_ ≫ ·) e.inv_hom_id).trans (Category.comp_id _))
private lemma τEq_smul (τ : kSep K →ₐ[K] kSep L) (U : SpecEt K) (σ : Gal(kSep L/L))
    (u : (specPt K (kSep K)).fiber.obj U) : τEq K τ U ((aMap τ σ) • u) = σ • τEq K τ U u := by
  let f := specMap K L; let eU := f.smallEtaleBaseChangeCompForgetIso.app U
  apply (cancel_mono eU.hom).mp; have h2 : (σ • τEq K τ U u : Over.mk _ ⟶ _) ≫ eU.hom =
      specGalOverAut L (kSep L) σ ≫ (Over.mapPullbackAdj f).homEquiv _ _ (τOver K τ ≫ u) :=
    (Category.assoc _ _ _).trans (congrArg _ (τEq_eU K τ U u))
  rw [τEq_eU, h2]; apply ((Over.mapPullbackAdj f).homEquiv _ _).symm.injective
  have hnat := (Over.mapPullbackAdj f).homEquiv_naturality_left_symm (specGalOverAut L (kSep L) σ)
    ((Over.mapPullbackAdj f).homEquiv _ _ (τOver K τ ≫ u))
  rw [Equiv.symm_apply_apply] at hnat; rw [Equiv.symm_apply_apply, hnat]; refine cmE ?_
  change Spec.map (crHom τ.toRingHom) ≫ (specGalAut K (kSep K) (aMap τ σ) ≫ u.left) =
    specGalAut L (kSep L) σ ≫ (Spec.map (crHom τ.toRingHom) ≫ u.left)
  rw [← Category.assoc, ← Category.assoc]; congr 1
  rw [specGalAut, specGalAut, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (crExt (RingHom.ext fun x ↦
    TauCeti.absoluteGaloisGroupMap_commutes τ σ x))
private lemma τEq_nat (τ : kSep K →ₐ[K] kSep L) {U V : SpecEt K} (g : U ⟶ V)
    (u : (specPt K (kSep K)).fiber.obj U) :
    (specPt L (kSep L)).fiber.map ((sBC K L).map g) (τEq K τ U u) =
      τEq K τ V ((specPt K (kSep K)).fiber.map g u) := by
  let f := specMap K L; let eU := f.smallEtaleBaseChangeCompForgetIso.app U
  let eV := f.smallEtaleBaseChangeCompForgetIso.app V; apply (cancel_mono eV.hom).mp
  have hLHS : ((specPt L (kSep L)).fiber.map (f.smallEtaleBaseChange.map g) (τEq K τ U u) :
      Over.mk _ ⟶ _) ≫ eV.hom = ((τEq K τ U u : Over.mk _ ⟶ _) ≫ eU.hom) ≫
        (Over.pullback f).map ((Scheme.Etale.forget _).map g) :=
    (Category.assoc _ _ _).trans ((congrArg ((τEq K τ U u : Over.mk _ ⟶ _) ≫ ·)
      (f.smallEtaleBaseChangeCompForgetIso.hom.naturality g)).trans (Category.assoc _ _ _).symm)
  rw [hLHS, τEq_eU, τEq_eU, ← (Over.mapPullbackAdj f).homEquiv_naturality_right]; rfl
private def pbEv (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) (U : SpecEt K)
    (u : (specPt K (kSep K)).fiber.obj U) :
    F.obj.obj (op U) ⟶ (specPt L (kSep L)).sheafFiber.obj ((sPull K L).obj F) :=
  ((sAdj K L).unit.app F).hom.app (op U) ≫
    (specPt L (kSep L)).toPresheafFiber ((sBC K L).obj U) (τEq K τ U u) ((sPull K L).obj F).obj
private def pbAdd (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) :
    galoisStalk K (kSep K) F →+ galoisStalk L (kSep L) ((sPull K L).obj F) :=
  ((specPt K (kSep K)).presheafFiberDesc (P := F.obj)
    (T := (specPt L (kSep L)).sheafFiber.obj ((sPull K L).obj F)) (pbEv K τ F) fun {U V} g v ↦ by
      have hw := (specPt L (kSep L)).toPresheafFiber_w ((sBC K L).map g)
        (τEq K τ U v) ((sPull K L).obj F).obj
      rw [τEq_nat K τ g v] at hw; have hnat := ((sAdj K L).unit.app F).hom.naturality g.op
      dsimp only [pbEv, Functor.id_obj, Functor.comp_obj] at hnat ⊢
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
        ((Category.assoc _ _ _).trans (congrArg _ hw)))).hom
private lemma pbAdd_germ (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) (U : SpecEt K)
    (u : (specPt K (kSep K)).fiber.obj U) (s : F.obj.obj (op U)) :
    pbAdd K τ F (toStalk K (kSep K) F U u s) = pbEv K τ F U u s :=
  congr_hom ((specPt K (kSep K)).toPresheafFiber_presheafFiberDesc _ _ U u) s
/-- Compatible-pair morphism `res ρ (galoisTopRep K Kˢ F) ⟶ galoisTopRep L Lˢ (f^*_ét F)`. -/
def pullbackGaloisStalkHom (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    TopRep.res (TauCeti.absoluteGaloisGroupMap τ : Gal(SeparableClosure L / L) →*
        Gal(SeparableClosure K / K)) (galoisTopRep K (SeparableClosure K) F) ⟶
      galoisTopRep L (SeparableClosure L)
        (((Spec.map (CommRingCat.ofHom (algebraMap K L))).smallEtalePullback
          AddCommGrpCat.{u}).obj F) :=
  @topRepOfAdd _ _ _ _ (instDiscreteTopologyGaloisStalk K (kSep K) F) (pbAdd K τ F) fun σ x ↦ by
    obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K (kSep K) F x
    change pbAdd K τ F ((aMap τ σ) • toStalk K (kSep K) F U u s) =
      σ • pbAdd K τ F (toStalk K (kSep K) F U u s)
    rw [smul_toStalk, pbAdd_germ, pbAdd_germ]
    dsimp only [pbEv, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    change toStalk L (kSep L) _ _ (τEq K τ U ((aMap τ σ) • u)) _ =
      σ • toStalk L (kSep L) _ _ (τEq K τ U u) _
    rw [τEq_smul]; exact (smul_toStalk L (kSep L) _ σ _ _ _).symm
private abbrev pGH := @pullbackGaloisStalkHom.{u}
private lemma pGH_apply (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) (x : galoisStalk K (kSep K) F) :
    (pGH K τ F).hom x = pbAdd K τ F x := addToIntLin_apply _ _ (pbAdd K τ F) x
/-- Germ-level evaluation of `pullbackGaloisStalkHom` along `galoisTopRepIsoOfDiscreteModule`. -/
theorem pullbackGaloisStalkHom_toPresheafFiber (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (U : (Spec (.of K)).Etale)
    (u : (Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).fiber.obj U)
    (v : (Scheme.pointSmallEtale (specGeomPoint L (SeparableClosure L))).fiber.obj
      ((specGeomPoint K L).smallEtaleBaseChange.obj U))
    (hv : (((Over.mapPullbackAdj (specGeomPoint K L)).homEquiv
        (Over.mk (specGeomPoint L (SeparableClosure L))) ((Scheme.Etale.forget _).obj U)).symm
      (v ≫ ((specGeomPoint K L).smallEtaleBaseChangeCompForgetIso.app U).hom)).left =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ u.left) (s : F.obj.obj (op U)) :
    (((TopRep.resFunctor (TauCeti.absoluteGaloisGroupMap τ : Gal(SeparableClosure L / L) →*
          Gal(SeparableClosure K / K))).map
        (galoisTopRepIsoOfDiscreteModule K (SeparableClosure K) F).inv ≫
      pullbackGaloisStalkHom K τ F ≫
        (galoisTopRepIsoOfDiscreteModule L (SeparableClosure L) _).hom).hom)
      (((Scheme.pointSmallEtale (specGeomPoint K (SeparableClosure K))).toPresheafFiber U u
        F.obj).hom s) =
      ((Scheme.pointSmallEtale (specGeomPoint L (SeparableClosure L))).toPresheafFiber
        ((specGeomPoint K L).smallEtaleBaseChange.obj U) v (((specGeomPoint K L).smallEtalePullback
          AddCommGrpCat.{u}).obj F).obj).hom ((((specGeomPoint K L).smallEtaleAdjunction
            AddCommGrpCat.{u}).unit.app F).hom.app (op U) s) := by
  have hv_eq : v = τEq K τ U u := (cancel_mono
    ((specMap K L).smallEtaleBaseChangeCompForgetIso.app U).hom).mp (by
    have h1 : ((Over.mapPullbackAdj (specMap K L)).homEquiv _ _).symm (v ≫ _) = τOver K τ ≫ u :=
      cmE hv
    exact ((Equiv.apply_symm_apply _ _).symm.trans (congrArg _ h1)).trans (τEq_eU K τ U u).symm)
  rw [hv_eq]; change (pGH K τ F).hom _ = _; exact (pGH_apply K τ F _).trans (pbAdd_germ K τ F U u s)
private def resAdj (τ : kSep K →ₐ[K] kSep L) {M : SRep Gal(kSep K/K)} {N : SRep Gal(kSep L/L)}
    (β : TopRep.res (aMap τ : Gal(kSep L/L) →* Gal(kSep K/K)) M.obj ⟶ N.obj) :
    (shOfS K (kSep K)).obj M ⟶ (sPush K L).obj ((shOfS L (kSep L)).obj N) := by
  let _ : DistribMulAction Gal(kSep L/L) N.obj.V := TopRep.distribMulAction N.obj
  exact ObjectProperty.homMk ⟨fun U ↦ abHom ⟨⟨fun (φ : EqvFib K (kSep K)
      ((TauCeti.ofSmoothDiscrete ℤ _).obj M) U.unop) ↦
        (⟨fun v ↦ β.hom (φ.1 ((τEq K τ U.unop).symm v)), fun σ v ↦ by
            have hsymm : (τEq K τ U.unop).symm (σ • v) = (aMap τ σ) • (τEq K τ U.unop).symm v :=
              (τEq K τ U.unop).injective (by
                rw [Equiv.apply_symm_apply, τEq_smul, Equiv.apply_symm_apply])
            change β.hom (φ.1 ((τEq K τ U.unop).symm (σ • v))) =
              σ • β.hom (φ.1 ((τEq K τ U.unop).symm v))
            rw [hsymm, φ.2]; exact TopRep.hom_comm_apply β σ _⟩ :
          EqvFib L (kSep L) ((TauCeti.ofSmoothDiscrete ℤ _).obj N) ((sBC K L).obj U.unop)),
      sfExt fun _ ↦ map_zero β.hom⟩, fun _ _ ↦ sfExt fun _ ↦ map_add β.hom _ _⟩,
    fun {U V} g ↦ by
      ext φ; exact sfExt fun v ↦ congrArg (fun u ↦ β.hom (φ.1 u)) ((τEq K τ U.unop).injective (by
        rw [Equiv.apply_symm_apply, ← τEq_nat K τ g.unop, Equiv.apply_symm_apply]; rfl))⟩
private def gResPbAdj (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) (n : ℕ) :
    (gRes K (kSep K) F).X n ⟶ (sPush K L).obj ((gRes L (kSep L) ((sPull K L).obj F)).X n) :=
  resAdj K τ (M := sResObj K (kSep K) F (n + 1))
    (N := sResObj L (kSep L) ((sPull K L).obj F) (n + 1)) (rMap (aMap τ) (pGH K τ F) (n + 1))
private def gResPbMap (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) :
    ((sPull K L).mapHomologicalComplex _).obj (gRes K (kSep K) F) ⟶
      gRes L (kSep L) ((sPull K L).obj F) := let adj := sAdj K L
  { f n := (adj.homEquiv _ _).symm (gResPbAdj K τ F n), comm' i j hij := by
      obtain rfl : i + 1 = j := hij; apply (adj.homEquiv _ _).injective
      have hL : adj.homEquiv _ _ ((((sPull K L).mapHomologicalComplex _).obj _).d i (i + 1) ≫
            (adj.homEquiv _ _).symm (gResPbAdj K τ F (i + 1))) =
          (gRes K (kSep K) F).d i (i + 1) ≫ gResPbAdj K τ F (i + 1) := by
        dsimp only [Functor.mapHomologicalComplex_obj_d]
        rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
      rw [hL, adj.homEquiv_naturality_right, Equiv.apply_symm_apply, gRes_d, gRes_d]
      apply sExt; ext U φ; exact sfExt fun v ↦
        TauCeti.ContinuousCohomology.resolutionMap_d_apply (aMap τ)
          (pGH K τ F) (i + 1) (φ.1 ((τEq K τ U.unop).symm v)) }
private lemma gResPbAug (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) :
    (sPull K L).map (gAug K (kSep K) F) ≫ (gResPbMap K τ F).f 0 =
      𝟙 _ ≫ gAug L (kSep L) ((sPull K L).obj F) := by
  let adj := sAdj K L; rw [Category.id_comp]; apply (adj.homEquiv _ _).injective
  have hL : adj.homEquiv _ _ ((sPull K L).map (gAug K (kSep K) F) ≫ (gResPbMap K τ F).f 0) =
      gAug K (kSep K) F ≫ gResPbAdj K τ F 0 := by
    dsimp only [gResPbMap]; rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
  rw [hL, adj.homEquiv_unit]; apply sExt; ext U s; refine sfExt fun v ↦ ?_
  let g := toStalk K (kSep K) F U.unop ((τEq K τ U.unop).symm v) s
  have h0 : (rMap (aMap τ) (pGH K τ F) 1).hom ((TopRep.d (gRep K (kSep K) F) 0).hom g) =
      (TopRep.d (gRep L (kSep L) ((sPull K L).obj F)) 0).hom ((pGH K τ F).hom g) :=
    TauCeti.ContinuousCohomology.resolutionMap_d_apply (aMap τ) (pGH K τ F) 0 g
  refine h0.trans (congrArg (TopRep.d (gRep L (kSep L) ((sPull K L).obj F)) 0).hom ?_)
  rw [pGH_apply, pbAdd_germ]; dsimp only [pbEv, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  rw [Equiv.apply_symm_apply]; rfl
private lemma gResPbExt (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) {q : ℕ}
    (c : specZ K ⟶ (gRes K (kSep K) F).X q) (hc : c ≫ (gRes K (kSep K) F).d q (q + 1) = 0) :
    (specMap K L).smallEtaleCohomologyPullback F q
        ((gRes K (kSep K) F).extMk (gAug K (kSep K) F) (gAug_d K (kSep K) F)
          (gEx0 K (kSep K) F) (gExS K (kSep K) F) c hc) =
      (gRes L (kSep L) ((sPull K L).obj F)).extMk (gAug L (kSep L) _) (gAug_d L (kSep L) _)
        (gEx0 L (kSep L) _) (gExS L (kSep L) _)
        ((specMap K L).smallEtaleConstantSheafComparison ≫ (sPull K L).map c ≫
          (gResPbMap K τ F).f q) (by
          have hd : (sPull K L).map c ≫ (gResPbMap K τ F).f q ≫
              (gRes L (kSep L) ((sPull K L).obj F)).d q (q + 1) = 0 := by
            rw [(gResPbMap K τ F).comm q (q + 1), ← Category.assoc,
              show (sPull K L).map c ≫ (((sPull K L).mapHomologicalComplex _).obj _).d q (q + 1) =
                (sPull K L).map (c ≫ (gRes K _ F).d q (q + 1)) from ((sPull K L).map_comp _ _).symm,
              hc, (sPull K L).map_zero, zero_comp]
          rw [Category.assoc, Category.assoc, hd, comp_zero]) := by
  let pb := sPull K L; let gK := gRes K (kSep K) F
  let pbK : CochainComplex (SpecSh L) ℕ := (pb.mapHomologicalComplex _).obj gK
  let _ : Mono (pb.map (gAug K (kSep K) F)) := Functor.map_mono pb (gAug K (kSep K) F)
  have hpb_d0 : pb.map (gAug K (kSep K) F) ≫ pbK.d 0 1 = 0 := by
    change pb.map _ ≫ pb.map _ = 0; rw [← pb.map_comp, gAug_d, pb.map_zero]
  have hmap2 := pbK.extMk_comp_mk₀ (pb.map (gAug K (kSep K) F)) hpb_d0 ((gEx0 K (kSep K) F).map pb)
    (fun j ↦ AlgebraicGeometry.SerreDualityProof.map_exactAt pb _ (gExS K (kSep K) F j))
    (gAug L (kSep L) (pb.obj F)) (gAug_d L (kSep L) (pb.obj F)) (gEx0 L (kSep L) (pb.obj F))
    (gExS L (kSep L) (pb.obj F)) (gResPbAug K τ F) (pb.map c)
    (by change pb.map c ≫ pb.map _ = 0; rw [← pb.map_comp, hc, pb.map_zero])
  rw [Ext.comp_mk₀_id] at hmap2; rw [Scheme.Hom.smallEtaleCohomologyPullback_apply,
    (AlgebraicGeometry.SerreDualityProof.extMk_mapExactFunctor pb gK (gAug K (kSep K) F)
      (gAug_d K (kSep K) F) (gEx0 K (kSep K) F) (gExS K (kSep K) F) c hc).trans hmap2,
    CochainComplex.mk₀_comp_extMk]
private lemma gResPbTop (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) (q : ℕ)
    (sL : ((gRes L (kSep L) ((sPull K L).obj F)).X q).obj.obj (op (specTop L)))
    (sK : ((gRes K (kSep K) F).X q).obj.obj (op (specTop K)))
    (eT : (sBC K L).obj (specTop K) ≅ specTop L)
    (heq : ((gRes L (kSep L) ((sPull K L).obj F)).X q).obj.map eT.hom.op sL =
      (gResPbAdj K τ F q).hom.app (op (specTop K)) sK) : (gTopEq L (kSep L) _ sL).1 =
      (rMap (aMap τ) (pGH K τ F) (q + 1)).hom (gTopEq K (kSep K) _ sK).1 := by
  let u₀L : (specPt L (kSep L)).fiber.obj (specTop L) := Over.homMk _ (Category.comp_id _)
  let u₀K : (specPt K (kSep K)).fiber.obj (specTop K) := Over.homMk _ (Category.comp_id _)
  have hval := congrArg (fun φ : EqvFib L (kSep L) _ ((sBC K L).obj (specTop K)) ↦
    φ.1 (τEq K τ (specTop K) u₀K)) heq
  have hL : (sL : EqvFib L (kSep L) _ (specTop L)).1 ((specPt L (kSep L)).fiber.map eT.hom
      (τEq K τ (specTop K) u₀K)) = (gTopEq L (kSep L) _ sL).1 := by
    rw [show (specPt L (kSep L)).fiber.map eT.hom (τEq K τ (specTop K) u₀K) = u₀L from
      cmE ((Category.comp_id _).symm.trans (Over.w _))]; rfl
  exact hL.symm.trans (hval.trans (by
    change (rMap (aMap τ) (pGH K τ F) (q + 1)).hom ((sK : EqvFib K (kSep K) _ (specTop K)).1
      ((τEq K τ (specTop K)).symm (τEq K τ (specTop K) u₀K))) = _
    rw [Equiv.symm_apply_apply]; rfl))
private lemma gResPbEv0 (τ : kSep K →ₐ[K] kSep L) (F : SpecSh K) (q : ℕ)
    (c : specZ K ⟶ (gRes K (kSep K) F).X q) :
    let hfTK := (specTopT K).isTerminalObj (sBC K L); let eT := hfTK.uniqueUpToIso (specTopT L)
    ((gRes L (kSep L) ((sPull K L).obj F)).X q).obj.map eT.hom.op
        (sEq₀ _ (specTopT L) (Ext.mk₀ ((specMap K L).smallEtaleConstantSheafComparison ≫
          (sPull K L).map c ≫ (gResPbMap K τ F).f q))) =
      (gResPbAdj K τ F q).hom.app (op (specTop K)) (sEq₀ _ (specTopT K) (Ext.mk₀ c)) := by
  intro hfTK eT; let f := specMap K L; let adj := sAdj K L; let pm := gResPbMap K τ F
  let gK := gRes K (kSep K) F; let gL := gRes L (kSep L) ((sPull K L).obj F)
  let m := f.smallEtaleConstantSheafComparison ≫ (sPull K L).map c ≫ pm.f q
  have h0 : Ext.mk₀ m = Sheaf.H.map (pm.f q) 0
      (f.smallEtaleCohomologyPullback _ 0 (Ext.mk₀ c)) := by
    dsimp only [m]; rw [← Category.assoc, Scheme.Hom.smallEtaleCohomologyPullback_apply,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]; rfl
  let _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      (Spec (.of K)).smallEtaleTopology (Spec (.of L)).smallEtaleTopology).IsRightAdjoint :=
    adj.isRightAdjoint
  let _ : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
      (Spec (.of K)).smallEtaleTopology (Spec (.of L)).smallEtaleTopology) :=
    inferInstanceAs (PreservesFiniteLimits (sPull K L))
  have hpb0 := Sheaf.H.equiv₀_pullback_sheafPullback (J := (Spec (.of K)).smallEtaleTopology)
    (K := (Spec (.of L)).smallEtaleTopology) f.smallEtaleBaseChange (specTopT K) hfTK
    (gK.X q) (Ext.mk₀ c)
  rw [← f.smallEtaleAdjunction_def AddCommGrpCat.{u}] at hpb0
  have hcompT : (gL.X q).obj.map eT.hom.op (sEq₀ _ (specTopT L) (Ext.mk₀ m)) =
      sEq₀ _ hfTK (Ext.mk₀ m) := congr_hom (((sheafificationAdjunction _ Ab).homEquiv _ _
    (Ext.addEquiv₀ (Ext.mk₀ m))).naturality eT.hom.op).symm ⟨1⟩
  rw [hcompT, h0, ← Sheaf.H.equiv₀_naturality]
  exact (congrArg ((pm.f q).hom.app (op (f.smallEtaleBaseChange.obj (specTop K)))) hpb0).trans
    (congrArg (fun h : gK.X q ⟶ (sPush K L).obj (gL.X q) ↦
      h.hom.app (op (specTop K)) (sEq₀ _ (specTopT K) (Ext.mk₀ c)))
      ((adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)))
/-- **Functoriality in the field `K`** of `etaleCohomologyEquivContCohomology`. -/
theorem etaleCohomologyEquivContCohomology_naturality_field
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (x : F.H q) :
    etaleCohomologyEquivContCohomology L (SeparableClosure L)
        (((Spec.map (CommRingCat.ofHom (algebraMap K L))).smallEtalePullback
          AddCommGrpCat.{u}).obj F) q
        ((Spec.map (CommRingCat.ofHom (algebraMap K L))).smallEtaleCohomologyPullback F q x) =
      (ContinuousCohomology.map (TauCeti.absoluteGaloisGroupMap τ)
        (pullbackGaloisStalkHom K τ F) q).hom
        (etaleCohomologyEquivContCohomology K (SeparableClosure K) F q x) := by
  obtain ⟨c, hc, rfl⟩ := (gRes K (kSep K) F).extMk_surjective (gAug K (kSep K) F)
    (gAug_d K (kSep K) F) (gEx0 K (kSep K) F) (gExS K (kSep K) F) (gAcy K (kSep K) F) x
  rw [gResPbExt K τ F c hc, etaleCoh_extMk, etaleCoh_extMk]
  exact contCoh_map_π (aMap τ) (pGH K τ F) q _ _ _ _ (gResPbTop K τ F q _ _ _ (gResPbEv0 K τ F q c))
end FieldFunctoriality
end CohomologyComparison
/-! ### 4. Vanishing Over Separably Closed Fields, `𝔾_m` & `μ_n`, Hilbert 90, and Witnesses -/
/-- **Vanishing over a separably closed field** (SGA 4 VIII §2; Milne Ch. III Example 1.7). -/
theorem subsingleton_H_succ_spec_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := Scheme.subsingleton_H_succ_of_isSepClosed k F q
private def gmSecIso (S : Scheme.{u}) (U : S.Etale) :
    S.smallEtaleGm.obj.obj (op U) ≅ abOf (Additive Γ(U.left, ⊤)ˣ) := eqToIso (S.smallEtaleGm_obj U)
private lemma gmSecIso_map (S : Scheme.{u}) {U V : S.Etale} (f : U ⟶ V) (s) :
    (gmSecIso S U).hom (S.smallEtaleGm.obj.map f.op s) =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom ((gmSecIso S V).hom s).toMul) := by
  have h := S.smallEtaleGm_map_apply f ((gmSecIso S V).hom s)
  dsimp only [gmSecIso] at h ⊢; cases S.smallEtaleGm_obj U; cases S.smallEtaleGm_obj V; exact h
private def gmEvalMap (K : Type u) [Field K] (U : SpecEt K) (u : (specPt K (kSep K)).fiber.obj U) :
    (Spec (.of K)).smallEtaleGm.obj.obj (op U) ⟶ abOf (TauCeti.UnitsCoeff K) :=
  (gmSecIso (Spec (.of K)) U).hom ≫ abHom
    (Units.map (u.left.appTop ≫ (ΓSpecIso (.of (kSep K))).hom).hom.toMonoidHom).toAdditive
private def galoisStalkGmHom (K : Type u) [Field K] :
    galoisStalk K (kSep K) (Spec (.of K)).smallEtaleGm →+ TauCeti.UnitsCoeff K :=
  ((specPt K (kSep K)).presheafFiberDesc (P := (Spec (.of K)).smallEtaleGm.obj)
    (T := abOf (TauCeti.UnitsCoeff K)) (gmEvalMap K) fun {_ _} f u ↦ by
      ext s; apply Additive.toMul.injective; apply Units.ext
      dsimp only [gmEvalMap, Category.comp_id, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
      rw [gmSecIso_map]; exact congrArg (ΓSpecIso (.of (kSep K))).hom.hom
        (congr_hom (Scheme.Hom.comp_appTop u.left f.left).symm _)).hom
private lemma galoisStalkGmHom_germ (K : Type u) [Field K] (U : SpecEt K) (u s) :
    galoisStalkGmHom K (toStalk K (kSep K) (Spec (.of K)).smallEtaleGm U u s) = gmEvalMap K U u s :=
  congr_hom ((specPt K (kSep K)).toPresheafFiber_presheafFiberDesc _ _ U u) s
/-- Identification of the geometric stalk `(𝔾_m)_{Spec Kˢ}` with `TauCeti.UnitsCoeff K`. -/
def galoisStalkGmEquiv (K : Type u) [Field K] :
    galoisStalk K (SeparableClosure K) (Spec (.of K)).smallEtaleGm ≃+ TauCeti.UnitsCoeff K := by
  let Φ := specPt K (kSep K); let S := Spec (.of K); let Gm := S.smallEtaleGm; let e := gmSecIso S
  refine AddEquiv.ofBijective (galoisStalkGmHom K)
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun α ↦ ?_⟩
  · obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K (kSep K) Gm y
    obtain ⟨E, _, _, _, _, f, χ, hfχ⟩ := exists_etale_field_fact K (kSep K) U u.left (Over.w u)
    let W := specFieldEtale K E; let ΓK := (ΓSpecIso (.of (kSep K))).hom; let ΓE := ΓSpecIso (.of E)
    rw [show toStalk K (kSep K) Gm U u s = toStalk K (kSep K) Gm W (specFieldLift K _ χ)
        (Gm.obj.map f.op s) by
      rw [← show Φ.fiber.map f (specFieldLift K (kSep K) χ) = u from cmE hfχ]
      exact (congr_hom (Φ.toPresheafFiber_w f _ _) s).symm]
    let s' : Additive Γ(U.left, ⊤)ˣ := (e U).hom s
    have h1 : ΓK.hom (u.left.appTop.hom (s'.toMul : Γ(U.left, ⊤))) = 1 :=
      congrArg (fun z : TauCeti.UnitsCoeff K ↦ (z.toMul : kSep K))
        ((galoisStalkGmHom_germ K U u s).symm.trans hy); rw [← hfχ] at h1
    have hχ1 : χ (ΓE.hom.hom (f.left.appTop.hom (s'.toMul : Γ(U.left, ⊤)))) = 1 :=
      (congr_hom (Scheme.ΓSpecIso_naturality (crHom χ.toRingHom)) _).symm.trans ((ccApp _ _ _).trans
        ((congrArg ΓK.hom (congr_hom (Scheme.Hom.comp_appTop _ f.left) _).symm).trans h1))
    have hs0 : Gm.obj.map f.op s = 0 := by
      apply (AddCommGrpCat.mono_iff_injective (e W).hom).mp inferInstance
      rw [gmSecIso_map, map_zero]; exact Additive.toMul.injective (Units.ext
        (ΓE.commRingCatIsoToRingEquiv.injective (χ.injective (by
          change χ (ΓE.hom.hom (f.left.appTop.hom (s'.toMul : Γ(U.left, ⊤)))) = χ (ΓE.hom.hom 1)
          rw [map_one, map_one]; exact hχ1))))
    rw [hs0, map_zero]
  · let E := IntermediateField.adjoin K {(α.toMul : kSep K)}; let ΓE := ΓSpecIso (.of E)
    have : Module.Finite K E := IntermediateField.finiteDimensional_adjoin
      (fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact Algebra.IsIntegral.isIntegral _)
    have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E (kSep K)
    let W := specFieldEtale K E
    let aE : E := ⟨(α.toMul : kSep K), IntermediateField.subset_adjoin K _ (by simp)⟩
    let uE : Additive Γ(W.left, ⊤)ˣ := Additive.ofMul (Units.map ΓE.inv.hom.toMonoidHom
      (Units.mk0 aE fun h ↦ α.toMul.ne_zero (congrArg Subtype.val h)))
    refine ⟨toStalk K (kSep K) Gm W (specFieldLift K (kSep K) E.val) ((e W).inv uE), ?_⟩
    rw [galoisStalkGmHom_germ]
    dsimp only [gmEvalMap, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    rw [show (e W).hom ((e W).inv uE) = uE from congr_hom (e W).inv_hom_id uE]
    apply Additive.toMul.injective; apply Units.ext; change (ΓSpecIso (.of (kSep K))).hom.hom
      ((Spec.map (crHom E.val.toRingHom)).appTop.hom (ΓE.inv.hom aE)) = _
    rw [← ccApp, Scheme.ΓSpecIso_naturality, ccApp]; change E.val (ΓE.hom.hom (ΓE.inv.hom aE)) = _
    rw [show ΓE.hom.hom (ΓE.inv.hom aE) = aE from congr_hom ΓE.inv_hom_id aE]; rfl
/-- `Gal(Kˢ/K)`-equivariance of `galoisStalkGmEquiv`. -/
lemma galoisStalkGmEquiv_smul (K : Type u) [Field K] (σ : TauCeti.AbsoluteGaloisGroup K)
    (x : galoisStalk K (SeparableClosure K) (Spec (.of K)).smallEtaleGm) :
    galoisStalkGmEquiv K (σ • x) = σ • galoisStalkGmEquiv K x := by
  obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K (kSep K) _ x
  rw [smul_toStalk]; change galoisStalkGmHom K _ = σ • galoisStalkGmHom K _
  rw [galoisStalkGmHom_germ, galoisStalkGmHom_germ]; apply Additive.toMul.injective; apply Units.ext
  let g := specGalAut K (kSep K) σ; let ΓK := (ΓSpecIso (.of (kSep K))).hom
  let s' : Additive Γ(U.left, ⊤)ˣ := (gmSecIso (Spec (.of K)) U).hom s
  change ΓK.hom ((g ≫ u.left).appTop.hom (s'.toMul : Γ(U.left, ⊤))) =
    σ (ΓK.hom (u.left.appTop.hom (s'.toMul : Γ(U.left, ⊤))))
  rw [Scheme.Hom.comp_appTop]
  change (g.appTop ≫ ΓK).hom _ = _; rw [show g = Spec.map (crHom (σ : kSep K →+* kSep K)) from rfl,
    Scheme.ΓSpecIso_naturality]; rfl
/-- Identification of the geometric stalk `(μ_n)_{Spec Kˢ}` with `TauCeti.KummerCoeff K n`. -/
def galoisStalkMuEquiv (K : Type u) [Field K] (n : ℕ) :
    galoisStalk K (SeparableClosure K) ((Spec (.of K)).smallEtaleMu n) ≃+
      TauCeti.KummerCoeff K n := by
  let Φ := specPt K (kSep K); let S := Spec (.of K); let sM := @stalkMapAdd K (kSep K) _ _ _ _
  let pH := S.smallEtalePowHom n; let iM := S.smallEtaleMuToGm n; let gG := galoisStalkGmEquiv K
  have hpow : ∀ y, gG (sM pH y) = TauCeti.unitsCoeffPow K n (gG y) := fun y ↦ by
    obtain ⟨U, u, s, rfl⟩ := exists_germ_eq K (kSep K) _ y
    rw [show sM pH (toStalk K (kSep K) _ U u s) = toStalk K (kSep K) _ U u (pH.hom.app (op U) s)
      from congr_hom (Φ.toPresheafFiber_naturality pH.hom U u) s]
    change galoisStalkGmHom K _ = TauCeti.unitsCoeffPow K n (galoisStalkGmHom K _)
    rw [galoisStalkGmHom_germ, galoisStalkGmHom_germ]
    let s' : Additive Γ(U.left, ⊤)ˣ := (gmSecIso S U).hom s
    have hpowApp : (gmSecIso S U).hom (pH.hom.app (op U) s) = Additive.ofMul (s'.toMul ^ n) := by
      have h := S.smallEtalePowHom_app_apply n U s'
      dsimp only [gmSecIso, s'] at h ⊢; cases S.smallEtaleGm_obj U; exact h
    apply Additive.toMul.injective; apply Units.ext
    let v : TauCeti.UnitsCoeff K := gmEvalMap K U u s
    let w : TauCeti.UnitsCoeff K := gmEvalMap K U u (pH.hom.app (op U) s)
    change (w.toMul : kSep K) = ((TauCeti.unitsCoeffPow K n v).toMul : kSep K)
    rw [TauCeti.toMul_unitsCoeffPow K n v]
    dsimp only [w, v, gmEvalMap, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    rw [hpowApp]; simp [s']; rfl
  have hex := ((S.smallEtaleKummerShortComplex n).exact_of_f_is_kernel
    (S.isLimitSmallEtaleMuKernelFork n)).map Φ.sheafFiber
  have hinj := (AddCommGrpCat.mono_iff_injective (Φ.sheafFiber.map iM)).mp inferInstance
  have hmem : ∀ y, (gG (sM iM y)).toMul ∈ rootsOfUnity n (kSep K) := fun y ↦ by
    rw [mem_rootsOfUnity]; have h0 : Φ.sheafFiber.map iM ≫ Φ.sheafFiber.map pH = 0 := by
      rw [← Functor.map_comp, Scheme.smallEtaleMuToGm_comp_powHom, Functor.map_zero]
    exact (TauCeti.toMul_unitsCoeffPow K n _).symm.trans (congrArg Additive.toMul
      ((hpow _).symm.trans (by rw [show sM pH (sM iM y) = 0 from congr_hom h0 y, map_zero]; rfl)))
  refine AddEquiv.ofBijective (⟨⟨fun y ↦ Additive.ofMul ⟨_, hmem y⟩,
      Additive.toMul.injective (Subtype.ext (by simp))⟩,
      fun _ _ ↦ Additive.toMul.injective (Subtype.ext (by simp))⟩ :
      galoisStalk K (kSep K) (S.smallEtaleMu n) →+ TauCeti.KummerCoeff K n)
    ⟨fun _ _ h ↦ hinj (gG.injective (Additive.toMul.injective
      (congrArg (fun z : TauCeti.KummerCoeff K n ↦ z.toMul.1) h))), fun ζ ↦ ?_⟩
  let g := gG.symm (TauCeti.kummerCoeffIncl K n ζ); have hg0 : sM pH g = 0 := gG.injective (by
    rw [hpow, AddEquiv.apply_symm_apply, map_zero]
    exact (TauCeti.kummerSequence_exact K n).apply_apply_eq_zero ζ)
  obtain ⟨y, hy⟩ :=
    (((S.smallEtaleKummerShortComplex n).map Φ.sheafFiber).ab_exact_iff.mp hex) g hg0
  exact ⟨(y : galoisStalk K (kSep K) (S.smallEtaleMu n)), Additive.toMul.injective (Subtype.ext (by
    change (gG (sM iM y)).toMul = _; rw [show sM iM y = g from hy, AddEquiv.apply_symm_apply]
    exact TauCeti.toMul_kummerCoeffIncl K n ζ))⟩
/-- `Gal(Kˢ/K)`-equivariance of `galoisStalkMuEquiv`. -/
lemma galoisStalkMuEquiv_smul (K : Type u) [Field K] (n : ℕ) (σ : TauCeti.AbsoluteGaloisGroup K)
    (x : galoisStalk K (SeparableClosure K) ((Spec (.of K)).smallEtaleMu n)) :
    galoisStalkMuEquiv K n (σ • x) = σ • galoisStalkMuEquiv K n x := by
  have hk : ∀ y : galoisStalk K (kSep K) ((Spec (.of K)).smallEtaleMu n),
      TauCeti.kummerCoeffIncl K n (galoisStalkMuEquiv K n y) =
        galoisStalkGmEquiv K (stalkMapAdd K (kSep K) ((Spec (.of K)).smallEtaleMuToGm n) y) :=
    fun y ↦ Additive.toMul.injective (TauCeti.toMul_kummerCoeffIncl K n (galoisStalkMuEquiv K n y))
  refine TauCeti.kummerCoeffIncl_injective K n ?_; rw [TauCeti.kummerCoeffIncl_equivariant, hk, hk,
    stalkMap_smul, galoisStalkGmEquiv_smul]
/-- `H^q_ét(Spec K, 𝔾_m) ≃+ H^q_cont(G_K, (Kˢ)ˣ)` for every field `K` and `q ≥ 0`. -/
def etaleCohomologyGmEquivGalois (K : Type u) [Field K] (q : ℕ) :
    (Spec (.of K)).smallEtaleGm.H q ≃+ continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup K) (TauCeti.UnitsCoeff K)) :=
  (etaleCohomologyEquivContCohomology K (kSep K) (Spec (.of K)).smallEtaleGm q).trans
    ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (R := ℤ)
      (G := TauCeti.AbsoluteGaloisGroup K) q).mapIso (TauCeti.ofDiscreteModuleIso
      (galoisStalkGmEquiv K).toIntLinearEquiv
      (galoisStalkGmEquiv_smul K))).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv
/-- `H^q_ét(Spec K, μ_n) ≃+ H^q_cont(G_K, μ_n(Kˢ))` for every field `K`, `n, q : ℕ`. -/
def etaleCohomologyMuEquivGalois (K : Type u) [Field K] (n q : ℕ) :
    ((Spec (.of K)).smallEtaleMu n).H q ≃+ continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup K) (TauCeti.KummerCoeff K n)) :=
  (etaleCohomologyEquivContCohomology K (kSep K) ((Spec (.of K)).smallEtaleMu n) q).trans
    ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (R := ℤ)
      (G := TauCeti.AbsoluteGaloisGroup K) q).mapIso (TauCeti.ofDiscreteModuleIso
      (galoisStalkMuEquiv K n).toIntLinearEquiv
      (galoisStalkMuEquiv_smul K n))).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv
/-- **Field Hilbert 90 in small étale cohomology**: `H¹_ét(Spec K, 𝔾_m) = 0` for every field `K`. -/
theorem subsingleton_H1_smallEtaleGm_spec_field (K : Type u) [Field K] :
    Subsingleton ((Spec (.of K)).smallEtaleGm.H 1) := let e := etaleCohomologyGmEquivGalois K 1
  let h0 := (TauCeti.hilbert90 (K := K)).eq_of_src (𝟙 _) 0; ⟨fun x y ↦ e.injective
    ((congrArg (fun f ↦ f.hom (e x)) h0).trans (congrArg (fun f ↦ f.hom (e y)) h0).symm)⟩
/-- For `IsUnit (n : K)`, `kummerDelta` on `Spec K` is surjective and `Nat.card (μ_n(Kˢ)) = n`. -/
theorem surjective_kummerDelta_spec_field (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K)) :
    Function.Surjective (Scheme.kummerDelta (Spec (.of K)) n
      (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of K)).inv.hom)) ∧
      Nat.card (TauCeti.KummerCoeff K n) = n := by
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex (Spec (.of K)) n
    (by simpa only [map_natCast] using hn.map (ΓSpecIso (.of K)).inv.hom)
  have : Subsingleton (((Spec (.of K)).smallEtaleKummerShortComplex n).X₂.H 1) :=
    subsingleton_H1_smallEtaleGm_spec_field K
  refine ⟨fun y ↦ ?_, TauCeti.natCard_kummerCoeff (K := K) hn⟩
  obtain ⟨z, hz⟩ := (Sheaf.H.exact_δ_map hSE 0 1 rfl y).mp (Subsingleton.elim _ _)
  let z' : (Spec (.of K)).smallEtaleGm.H 0 := z
  exact ⟨(Scheme.smallEtaleGmH0AddEquiv (Spec (.of K))) z', by
    rw [Scheme.kummerDelta_apply, AddEquiv.symm_apply_apply]; exact hz⟩
/-- Closed ground witness: `H¹_cont(G_ℚ, μ_2(ℚˢ))` is nontrivial. -/
theorem nontrivial_continuousCohomology_one_kummerCoeff_rat_two :
    Nontrivial (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ
      (TauCeti.AbsoluteGaloisGroup ℚ) (TauCeti.KummerCoeff ℚ 2))) :=
  have := Scheme.nontrivial_H1_smallEtaleMu_two_spec_rat
  (etaleCohomologyMuEquivGalois ℚ 2 1).injective.nontrivial
/-- Witness: `H^{q+1}_ét(Spec (SeparableClosure ℚ), μ_n) = 0` for all `n, q : ℕ`. -/
theorem subsingleton_H_succ_smallEtaleMu_spec_sepClosed_rat (n q : ℕ) :
    Subsingleton (((Spec (.of (SeparableClosure ℚ))).smallEtaleMu n).H (q + 1)) :=
  subsingleton_H_succ_spec_of_isSepClosed (SeparableClosure ℚ) _ q
/-- Sharpness (`char(K) ∣ n`): `H^q_ét(Spec (ZMod 2), μ_2) = 0` for every `q ≥ 0`. -/
theorem subsingleton_H_smallEtaleMu_zmod2_two (q : ℕ) :
    Subsingleton (((Spec (.of (ZMod 2))).smallEtaleMu 2).H q) := by
  let M := (Spec (.of (ZMod 2))).smallEtaleMu 2
  have := TauCeti.subsingleton_kummerCoeff_of_charP (K := ZMod 2) (n := 2)
  have hsub := (galoisStalkMuEquiv (ZMod 2) 2).injective.subsingleton
  have hid : 𝟙 M = 0 := (smallEtaleSheafEquivDiscreteRep _ _).faithful_functor.map_injective
    (rep_ext fun _ ↦ @Subsingleton.elim _ hsub _ _)
  refine subsingleton_of_forall_eq 0 fun z ↦ by
    rw [← Sheaf.H.map_id_apply z, hid]
    change (Ext.mk₀ (0 : M ⟶ M)).postcomp _ (add_zero q) z = 0; rw [Ext.mk₀_zero]; simp
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
