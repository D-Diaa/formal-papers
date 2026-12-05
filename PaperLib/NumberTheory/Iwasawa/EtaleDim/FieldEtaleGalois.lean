/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RingTheory.StrictHenselization.Local

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.Category.Grp.Projective
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic

/-!
# Field Étale Sheaves, Continuous Galois Cohomology, and Skyscraper Acyclicity

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*Théorie des topos et cohomologie étale des
schémas (SGA 4), Tome 2*, Lecture Notes in Math. 270, Springer, 1972, Exp. VII–VIII) and J. S. Milne
(*Étale Cohomology*, Princeton Univ. Press, 1980, Ch. II–III), this module develops under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Skyscraper Acyclicity**:
   establishes higher cohomology vanishing `H'^q(V, Φ_* A) = 0` (`q ≥ 1`) for skyscraper sheaves on
   arbitrary Grothendieck sites (`subsingleton_h'_succ_skyscraperSheaf`).
2. **Strict-Henselization Neighbourhoods and Universal Stalk Evaluation**:
   establishes affine chart factorizations (`exists_affineChartNbhd`) and the universal
   neighbourhood stalk-evaluation equivalence (`exists_stalkEquiv_of_nbhdEval`).
3. **Field Étale Sheaves and Continuous Galois Cohomology**:
   establishes the equivalence `sheafIsoGaloisSheaf` between abelian étale sheaves on `Spec K` and
   discrete smooth `Gal(K^s / K)`-modules, builds the skyscraper-acyclic coinduced resolution
   `galoisResolution`, and obtains the all-degree comparison isomorphism
   `H^n_{ét}(Spec K, F) ≃+ H^n_{cont}(Gal(K^s / K), F_{K^s})` (`fieldEtaleCohomologyAddEquiv`).
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme TauCeti TauCeti.StrictHenselization Limits
open scoped TensorProduct
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite

universe u

/-! ### Section 1: Small Étale Setup, Generic-Point Pushforward, and Skyscraper Acyclicity -/

/-- The category of abelian sheaves on the small étale site of `Spec R`. -/
abbrev EtSh (R : Type u) [CommRing R] := Sheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}

/-- The affine scheme morphism `Spec B ⟶ Spec A` induced by a ring homomorphism `f : A →+* B`. -/
abbrev specHom {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    specScheme B ⟶ specScheme A := Spec.map (CommRingCat.ofHom f)

/-- Functoriality of `specHom` under composition of ring homomorphisms. -/
lemma specHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : specHom g ≫ specHom f = specHom (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

/-- Extensionality for `specHom` from pointwise equality of ring homomorphisms. -/
lemma specHom_eq {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B} (h : ∀ a, f a = g a) :
    specHom f = specHom g := congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

/-- A bijective morphism in `AddCommGrpCat` is an isomorphism. -/
lemma isIso_of_bijective_addCommGrp {A B : AddCommGrpCat.{u}} (f : A ⟶ B)
    (hf : Function.Bijective f.hom) : IsIso f :=
  (AddEquiv.ofBijective f.hom hf).toAddCommGrpIso.isIso_hom

private def galoisStabSubgroup {G : Type u} [Group G] (Y : TopRep.{u, 0, u} ℤ G)
    (y : Y.V) : Subgroup G where
  carrier := {σ | Y.ρ σ y = y}
  mul_mem' {σ τ} hσ hτ := by
    have hm : Y.ρ (σ * τ) y = Y.ρ σ (Y.ρ τ y) := by rw [map_mul]; rfl
    exact hm.trans (by rw [hτ, hσ])
  one_mem' := by change Y.ρ 1 y = y; rw [map_one]; rfl
  inv_mem' {σ} hσ := by
    have hm : Y.ρ (σ⁻¹ * σ) y = Y.ρ σ⁻¹ (Y.ρ σ y) := by rw [map_mul]; rfl
    rw [inv_mul_cancel, map_one, hσ] at hm; exact hm.symm

/-- Intertwining property of a `TopRep` morphism. -/
lemma topRepHom_comm {k : Type*} {G : Type u} [Ring k] [Monoid G] [TopologicalSpace k]
    {X Y : TopRep k G} (φ : X ⟶ Y) (σ : G) (v : X.V) :
    φ.hom (X.ρ σ v) = Y.ρ σ (φ.hom v) := φ.hom.isIntertwining σ v

/-- A `TopRep` morphism preserves zero. -/
lemma topRep_hom_zero {k : Type*} {G : Type u} [Ring k] [Monoid G] [TopologicalSpace k]
    {X Y : TopRep k G} (φ : X ⟶ Y) : φ.hom 0 = 0 := map_zero φ.hom.toAddMonoidHom

/-- A `TopRep` morphism preserves addition. -/
lemma topRep_hom_add {k : Type*} {G : Type u} [Ring k] [Monoid G] [TopologicalSpace k]
    {X Y : TopRep k G} (φ : X ⟶ Y) (x y : X.V) :
    φ.hom (x + y) = φ.hom x + φ.hom y := map_add φ.hom.toAddMonoidHom x y

/-- A `TopRep` morphism preserves subtraction. -/
lemma topRep_hom_sub {k : Type*} {G : Type u} [Ring k] [Monoid G] [TopologicalSpace k]
    {X Y : TopRep k G} (φ : X ⟶ Y) (x y : X.V) :
    φ.hom (x - y) = φ.hom x - φ.hom y := map_sub φ.hom.toAddMonoidHom x y

/-- Group action in a `TopRep` preserves subtraction. -/
lemma topRep_ρ_sub {k : Type*} {G : Type u} [Ring k] [Monoid G] [TopologicalSpace k]
    (X : TopRep k G) (σ : G) (x y : X.V) :
    X.ρ σ (x - y) = X.ρ σ x - X.ρ σ y := map_sub (X.ρ σ).toAddMonoidHom x y

/-- Group action in a `TopRep` preserves addition. -/
lemma topRep_ρ_add {k : Type*} {G : Type u} [Ring k] [Monoid G] [TopologicalSpace k]
    (X : TopRep k G) (σ : G) (x y : X.V) :
    X.ρ σ (x + y) = X.ρ σ x + X.ρ σ y := map_add (X.ρ σ).toAddMonoidHom x y

section SkyscraperAcyclicity

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]

omit [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] in
private lemma surjective_skyscraper_map_app (Φ : GrothendieckTopology.Point.{u} J)
    {M N : AddCommGrpCat.{u}} (f : M ⟶ N) [Epi f] (U : Cᵒᵖ) :
    Function.Surjective
      (((Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{u})).map f).hom.app U).hom := fun y ↦ by
  have hs := (AddCommGrpCat.epi_iff_surjective f).mp inferInstance
  let y' : (∏ᶜ fun _ : Φ.fiber.obj U.unop ↦ N : AddCommGrpCat.{u}) := y
  let ι : AddCommGrpCat.of (Φ.fiber.obj U.unop → M) ⟶ ∏ᶜ fun _ : Φ.fiber.obj U.unop ↦ M :=
    Limits.Pi.lift fun a ↦ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ ↦ M) a)
  let xfn : Φ.fiber.obj U.unop → M :=
    fun a ↦ (hs ((Limits.Pi.π (fun _ : Φ.fiber.obj U.unop ↦ N) a) y')).choose
  refine ⟨ι xfn, (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective ?_⟩
  apply Limits.Pi.hom_ext; intro a; apply (AddCommGrpCat.uliftZMultiplesAddEquiv N).injective
  change Limits.Pi.π (fun _ ↦ N) a ((AddCommGrpCat.uliftZMultiplesAddEquiv _)
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (Limits.Pi.map (fun _ ↦ f) (ι xfn)))) =
    Limits.Pi.π (fun _ ↦ N) a ((AddCommGrpCat.uliftZMultiplesAddEquiv _)
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm y'))
  simp only [AddEquiv.apply_symm_apply]
  have hc : ι ≫ Limits.Pi.map (fun _ : Φ.fiber.obj U.unop ↦ f) ≫
      Limits.Pi.π (fun _ : Φ.fiber.obj U.unop ↦ N) a =
      AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ ↦ M) a) ≫ f := by
    rw [Limits.Pi.map_π, ← Category.assoc]; exact congrArg (· ≫ f) (Limits.limit.lift_π _ _)
  exact (ConcreteCategory.congr_hom hc xfn).trans
    (hs ((Limits.Pi.π (fun _ : Φ.fiber.obj U.unop ↦ N) a) y')).choose_spec

/-- **Skyscraper acyclicity**: for any site point `Φ` and abelian group `A`, higher sheaf
cohomology `H'^{q+1}(V, Φ_* A)` vanishes for all `q : ℕ` and `V : C`. -/
theorem subsingleton_h'_succ_skyscraperSheaf (Φ : GrothendieckTopology.Point.{u} J)
    (A : AddCommGrpCat.{u}) (q : ℕ) (V : C) :
    Subsingleton ((Φ.skyscraperSheaf A).H' (q + 1) V) := by
  have _ : (Φ.sheafFiber (A := AddCommGrpCat.{u})).Additive :=
    Functor.additive_of_preserves_binary_products _
  have _ : (Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{u})).Additive :=
    Functor.additive_of_preserves_binary_products _
  have _ : Limits.PreservesFiniteColimits (Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{u})) := by
    rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]; intro S hS
    have _ : Epi S.g := hS.epi_g
    refine ⟨ShortComplex.exact_of_f_is_kernel _ (Limits.KernelFork.mapIsLimit _ hS.fIsKernel
      Φ.skyscraperSheafFunctor), ⟨fun {H} g₁ g₂ hg ↦ ?_⟩⟩
    ext U y; obtain ⟨x, hx⟩ := surjective_skyscraper_map_app Φ S.g U y
    simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, hx] using
      congrArg (fun k : Φ.skyscraperSheaf S.X₂ ⟶ H ↦ k.hom.app U x) hg
  have _ : Projective ((Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
      ((TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V)) := ⟨fun {E X} f e _ ↦ by
    let adj := Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})
    obtain ⟨t, ht⟩ := surjective_skyscraper_map_app Φ e (op V)
      (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv J V (Φ.skyscraperSheaf X)
        (adj.homEquiv _ _ f))
    refine ⟨(adj.homEquiv _ _).symm ((TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv J V
        (Φ.skyscraperSheaf E)).symm t), (adj.homEquiv _ _).injective
      ((TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv J V (Φ.skyscraperSheaf X)).injective
        ?_)⟩
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
      TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv_naturality_right,
      AddEquiv.apply_symm_apply]; exact ht⟩
  have _ : Subsingleton (Abelian.Ext ((Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
      ((TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V)) A (q + 1)) :=
    Abelian.Ext.subsingleton_of_projective _ A q
  exact ((Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})).extEquiv
    (X := (TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V) (Y := A)
    (n := q + 1)).symm.injective.subsingleton

end SkyscraperAcyclicity

/-! ### Section 2: Strict-Henselization Neighbourhoods and Universal Stalk Evaluation -/

/-- Strict Henselization `R^{sh}` at the geometric point `Spec Ω ⟶ Spec R`. -/
abbrev shRing (R : Type u) [CommRing R] (Ω : Type u) [Field Ω] [Algebra R Ω] : Type u :=
  StrictHenselization.algebra R Ω

/-- Small étale site point attached to `Spec Ω ⟶ Spec R`. -/
abbrev shSitePoint (R : Type u) [CommRing R] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] : (specScheme R).smallEtaleTopology.Point :=
  (specScheme R).pointSmallEtale (specHom (algebraMap R Ω))

/-- View a strict-Henselization étale neighbourhood `B` as an object of `(Spec R)_ét`. -/
@[expose] def nbhdToEtale {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    (B : Neighbourhood R Ω) : (specScheme R).Etale :=
  MorphismProperty.Over.mk _ (specHom (algebraMap R B.obj.left))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance))

/-- Canonical fiber point of `nbhdToEtale B` over `shSitePoint R Ω`. -/
@[expose] def nbhdFiberPt {R Ω : Type u} [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    (B : Neighbourhood R Ω) : (shSitePoint R Ω).fiber.obj (nbhdToEtale B) :=
  Over.homMk (specHom B.point.toRingHom) ((specHom_comp _ _).trans (specHom_eq B.point.commutes))

/-- Contravariant morphism `nbhdToEtale C ⟶ nbhdToEtale B` induced by `g : B ⟶ C`. -/
@[expose] def nbhdHomToEtale {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    {B C : Neighbourhood R Ω} (g : B ⟶ C) : nbhdToEtale C ⟶ nbhdToEtale B :=
  MorphismProperty.Over.homMk (specHom g.hom.left.hom.toRingHom)
    ((specHom_comp _ _).trans (specHom_eq g.hom.left.hom.commutes))

/-- `nbhdHomToEtale g` maps `nbhdFiberPt C` to `nbhdFiberPt B`. -/
lemma nbhdHomToEtale_fiber {R Ω : Type u} [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    {B C : Neighbourhood R Ω} (g : B ⟶ C) :
    (shSitePoint R Ω).fiber.map (nbhdHomToEtale g) (nbhdFiberPt C) = nbhdFiberPt B :=
  Over.OverMorphism.ext ((specHom_comp _ _).trans (specHom_eq fun b ↦ by
    change C.point (g.hom.left.hom b) = B.point b
    rw [Neighbourhood.point_apply, Neighbourhood.point_apply]
    exact congrArg ULift.down (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Over.w g.hom)) b)))

/-- Every pointed small étale morphism `u : Spec Ω ⟶ U` over `Spec R` factors through an affine
open chart given by a `Neighbourhood R Ω`. -/
lemma exists_affineChartNbhd (R : Type u) [CommRing R] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U) :
    ∃ (nbhd : Neighbourhood R Ω) (i : specScheme nbhd.obj.left ⟶ U.left),
      IsOpenImmersion i ∧ i ≫ U.hom = specHom (algebraMap R nbhd.obj.left) ∧
        specHom nbhd.point.toRingHom ≫ i = u.left := by
  let x₀ : specScheme Ω := ⟨⊥, Ideal.isPrime_bot⟩
  let j := U.left.affineCover.idx (u.left x₀); let W := U.left.affineCover.X j
  let B : CommRingCat.{u} := Γ(W, ⊤)
  let i : Spec B ⟶ U.left := W.isoSpec.inv ≫ U.left.affineCover.f j
  have hrange : Set.range u.left ⊆ Set.range i := by
    rintro _ ⟨y, rfl⟩
    rw [show y = x₀ from PrimeSpectrum.ext (@Ideal.eq_bot_of_prime _ _ y.asIdeal y.isPrime)]
    obtain ⟨w, hw⟩ := U.left.affineCover.covers (u.left x₀)
    refine ⟨W.isoSpec.hom w, ?_⟩
    change U.left.affineCover.f j ((W.isoSpec.hom ≫ W.isoSpec.inv) w) = u.left x₀
    rw [W.isoSpec.hom_inv_id]; exact hw
  let uB := IsOpenImmersion.lift i u.left hrange
  have huB : uB ≫ i = u.left := IsOpenImmersion.lift_fac i u.left hrange
  let fB : CommRingCat.of R ⟶ B := (Scheme.Spec.preimage (i ≫ U.hom)).unop
  have hfB : Spec.map fB = i ≫ U.hom := Scheme.Spec.map_preimage _
  let _ : Algebra R B := fB.hom.toAlgebra
  have het : Algebra.Etale R B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (by rw [hfB]; infer_instance))
  let pB0 : B ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage uB).unop
  have hpB0 : Spec.map pB0 = uB := Scheme.Spec.map_preimage uB
  let pB : B →ₐ[R] Ω :=
    { toRingHom := pB0.hom
      commutes' := fun r ↦ congrArg (fun h : CommRingCat.of R ⟶ CommRingCat.of Ω ↦ h.hom r)
        (Spec.map_inj.mp (show Spec.map (fB ≫ pB0) = specHom (algebraMap R Ω) by
          rw [Spec.map_comp, hpB0, hfB, ← Category.assoc, huB]; exact Over.w u)) }
  let nbhd : Neighbourhood R Ω :=
    ⟨Over.mk (CommAlgCat.ofHom (ULift.algEquiv.symm.toAlgHom.comp pB)),
      (isPointedNeighbourhood_iff R Ω _).mpr het⟩
  exact ⟨nbhd, i, inferInstance, hfB.symm, by
    rw [← huB, ← hpB0]; congr 1
    exact specHom_eq fun b ↦ (Neighbourhood.point_apply nbhd b).trans rfl⟩

/-- An element of a neighbourhood `B` vanishing in `shRing R Ω` vanishes at some refinement `C`. -/
lemma exists_nbhd_map_eq_zero {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    {B : Neighbourhood R Ω} (b : B.obj.left) (hb : stage R Ω B b = 0) :
    ∃ (C : Neighbourhood R Ω) (f : B ⟶ C), f.hom.left.hom b = 0 := by
  let eqv := equivSmallModel.{u} (Neighbourhood R Ω)
  let _ : IsFiltered (SmallModel.{u} (Neighbourhood R Ω)) := IsFiltered.of_equivalence eqv
  let sB := eqv.functor.obj B; let uB : B ⟶ eqv.inverse.obj sB := eqv.unitIso.hom.app B
  let b' : (diagram R Ω).obj sB := uB.hom.left.hom b
  have hcol : Limits.colimit.ι (diagram R Ω) sB b' = Limits.colimit.ι (diagram R Ω) sB 0 := by
    apply (CommAlgCat.algEquivOfIso (algebraIsoColimitDiagram R Ω).symm).injective
    have hi := DFunLike.congr_fun (algebraIsoColimitDiagram_inv_comp_ι R Ω sB)
    change ((algebraIsoColimitDiagram R Ω).inv.hom.comp
        (Limits.colimit.ι (diagram R Ω) sB).hom) b' =
      ((algebraIsoColimitDiagram R Ω).inv.hom.comp (Limits.colimit.ι (diagram R Ω) sB).hom) 0
    rw [hi b', hi 0, map_zero]; exact (stage_hom_apply R Ω uB b).trans hb
  obtain ⟨sC, f, g, hfg⟩ := (Limits.Types.FilteredColimit.isColimit_eq_iff _
    (Limits.isColimitOfPreserves (forget (CommAlgCat.{u} R))
      (Limits.colimit.isColimit (diagram R Ω)))).mp hcol
  exact ⟨eqv.inverse.obj sC, uB ≫ eqv.inverse.map f,
    hfg.trans (map_zero (eqv.inverse.map g).hom.left.hom)⟩

/-- Every tensor `x : K ⊗[R] B` over `K = Frac(R)` has the form `(r⁻¹) ⊗ₜ b` for `r ≠ 0`. -/
lemma exists_tmul_inv_eq {R K B : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing B] [Algebra R B] (x : K ⊗[R] B) :
    ∃ (b : B) (r : R), r ≠ 0 ∧ x = (algebraMap R K r)⁻¹ ⊗ₜ[R] b := by
  induction x using TensorProduct.inductionOn with
  | tmul k b =>
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨a • b, d, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, div_eq_mul_inv,
      mul_comm]
  | add x y hx hy =>
    obtain ⟨b₁, r₁, hr₁, h₁⟩ := hx; obtain ⟨b₂, r₂, hr₂, h₂⟩ := hy
    refine ⟨r₂ • b₁ + r₁ • b₂, r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
    have h1 : algebraMap R K r₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₁
    have h2 : algebraMap R K r₂ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₂
    rw [h₁, h₂, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
      map_mul, mul_inv]
    congr 1 <;> congr 1
    · rw [mul_comm (algebraMap R K r₁)⁻¹, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]

/-- Any `K`-algebra map from a finite product of fields into a field factors through one factor. -/
lemma exists_pi_factor {K L : Type u} [Field K] [Field L] [Algebra K L]
    {I : Type u} [Finite I] {Ai : I → Type u} [∀ i, Field (Ai i)]
    [∀ i, Algebra K (Ai i)] (φ : (∀ i, Ai i) →ₐ[K] L) :
    ∃ i₀ : I, ∀ x : ∀ i, Ai i, x i₀ = 0 → φ x = 0 := by
  classical
  cases nonempty_fintype I
  have h1 : (∑ i : I, φ (Pi.single i (1 : Ai i))) = 1 := by
    rw [← map_sum]; convert map_one φ; funext j; simp
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ (Finset.univ : Finset I), φ (Pi.single i (1 : Ai i)) ≠ 0 := by
    by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at h1; exact zero_ne_one h1
  refine ⟨i₀, fun x hx ↦ (mul_eq_zero.mp ?_).resolve_left hi₀⟩
  rw [← map_mul]; convert map_zero φ; funext j
  by_cases hj : j = i₀
  · subst hj; simp [hx]
  · simp [hj]

/-- Factor algebra homomorphism `Ai i₀ →ₐ[K] L` obtained from `exists_pi_factor`. -/
@[expose] def piFactorAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {I : Type u} [DecidableEq I] {Ai : I → Type u} [∀ i, Field (Ai i)] [∀ i, Algebra K (Ai i)]
    (φ : (∀ i, Ai i) →ₐ[K] L) (i₀ : I) (hi₀ : ∀ x, x i₀ = 0 → φ x = 0) : Ai i₀ →ₐ[K] L where
  toFun a := φ (Pi.single i₀ a)
  map_one' := (sub_eq_zero.mp (by rw [← map_one φ, ← map_sub]; exact hi₀ _ (by simp))).symm
  map_mul' a b := by rw [← map_mul, ← Pi.single_mul]
  map_zero' := by simp
  map_add' a b := by rw [← map_add, ← Pi.single_add]
  commutes' c := (sub_eq_zero.mp (by
    rw [← AlgHom.commutes φ, ← map_sub]; exact hi₀ _ (by simp))).symm

/-- Universal stalk-evaluation equivalence on `(Spec R)_ét`: a natural additive family of
evaluations `eval B : P(nbhdToEtale B) →+ A` that is jointly surjective and detects zero germs
induces a canonical isomorphism `A ≃+ P_Ω`. -/
theorem exists_stalkEquiv_of_nbhdEval {R Ω : Type u} [CommRing R] [Field Ω] [IsSepClosed Ω]
    [Algebra R Ω] (P : (specScheme R).Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    {A : Type u} [AddCommGroup A]
    (eval : ∀ B : Neighbourhood R Ω, P.obj (op (nbhdToEtale B)) →+ A)
    (hnat : ∀ {B C : Neighbourhood R Ω} (g : B ⟶ C) (s : P.obj (op (nbhdToEtale B))),
      eval C ((P.map (nbhdHomToEtale g).op).hom s) = eval B s)
    (hkill : ∀ {B : Neighbourhood R Ω} (s : P.obj (op (nbhdToEtale B))),
      eval B s = 0 →
        ((shSitePoint R Ω).toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) P).hom s = 0)
    (hrep : ∀ a : A, ∃ (C : Neighbourhood R Ω) (s : P.obj (op (nbhdToEtale C))), eval C s = a) :
    ∃ e : A ≃+ ((shSitePoint R Ω).presheafFiber (A := AddCommGrpCat.{u})).obj P,
      ∀ (B : Neighbourhood R Ω) (s : P.obj (op (nbhdToEtale B))),
        e.symm (((shSitePoint R Ω).toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) P).hom s) =
          eval B s := by
  let Φ := shSitePoint R Ω
  have hw_nbhd {B C : Neighbourhood R Ω} (g : B ⟶ C) (s : P.obj (op (nbhdToEtale B))) :
      (Φ.toPresheafFiber (nbhdToEtale C) (nbhdFiberPt C) P).hom
          ((P.map (nbhdHomToEtale g).op).hom s) =
        (Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) P).hom s := by
    have hw := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_w (nbhdHomToEtale g) (nbhdFiberPt C) P) s
    simp only [ConcreteCategory.comp_apply] at hw; rwa [nbhdHomToEtale_fiber] at hw
  have huniq {B₁ B₂ : Neighbourhood R Ω} (s₁ : P.obj (op (nbhdToEtale B₁)))
      (s₂ : P.obj (op (nbhdToEtale B₂))) (heq : eval B₁ s₁ = eval B₂ s₂) :
      (Φ.toPresheafFiber (nbhdToEtale B₁) (nbhdFiberPt B₁) P).hom s₁ =
        (Φ.toPresheafFiber (nbhdToEtale B₂) (nbhdFiberPt B₂) P).hom s₂ := by
    let C := IsFiltered.max B₁ B₂
    let g₁ : B₁ ⟶ C := IsFiltered.leftToMax B₁ B₂; let g₂ : B₂ ⟶ C := IsFiltered.rightToMax B₁ B₂
    let t₁ := (P.map (nbhdHomToEtale g₁).op).hom s₁; let t₂ := (P.map (nbhdHomToEtale g₂).op).hom s₂
    have ht : eval C (t₁ - t₂) = 0 := by rw [map_sub, hnat g₁ s₁, hnat g₂ s₂, heq, sub_self]
    have h0 := hkill (t₁ - t₂) ht; rw [map_sub, sub_eq_zero] at h0
    exact (hw_nbhd g₁ s₁).symm.trans (h0.trans (hw_nbhd g₂ s₂))
  choose Ca sa hsa using hrep
  let toFun (a : A) := (Φ.toPresheafFiber (nbhdToEtale (Ca a)) (nbhdFiberPt (Ca a)) P).hom (sa a)
  have hadd (a₁ a₂ : A) : toFun (a₁ + a₂) = toFun a₁ + toFun a₂ := by
    let C := IsFiltered.max (Ca a₁) (Ca a₂)
    let g₁ : Ca a₁ ⟶ C := IsFiltered.leftToMax _ _; let g₂ : Ca a₂ ⟶ C := IsFiltered.rightToMax _ _
    let s₁₂ := (P.map (nbhdHomToEtale g₁).op).hom (sa a₁) +
      (P.map (nbhdHomToEtale g₂).op).hom (sa a₂)
    have h1 := huniq (sa (a₁ + a₂)) s₁₂ (by
      rw [hsa (a₁ + a₂), map_add, hnat g₁ (sa a₁), hnat g₂ (sa a₂), hsa a₁, hsa a₂])
    rw [map_add] at h1
    exact h1.trans (congrArg₂ (· + ·) (hw_nbhd g₁ (sa a₁)) (hw_nbhd g₂ (sa a₂)))
  let fHom := AddMonoidHom.mk' toFun hadd
  have hbij : Function.Bijective fHom := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_, fun germ ↦ ?_⟩
    · have hcz : (Φ.toPresheafFiber (nbhdToEtale (Ca a)) (nbhdFiberPt (Ca a)) P).hom (sa a) =
          (Φ.toPresheafFiber (nbhdToEtale (Ca a)) (nbhdFiberPt (Ca a)) P).hom 0 :=
        ha.trans (map_zero _).symm
      obtain ⟨w, q₁, q₂, hq⟩ := (Limits.Types.FilteredColimit.isColimit_eq_iff _
        (Limits.isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u})
          (Limits.colimit.isColimit _))).mp hcz
      obtain ⟨D, iD, _, hiDU, hiDu⟩ := exists_affineChartNbhd R Ω w.unop.1 w.unop.2
      let fDw : nbhdToEtale D ⟶ w.unop.1 := MorphismProperty.Over.homMk iD hiDU
      have h0 : (P.map (fDw ≫ q₁.unop.1).op).hom (sa a) = 0 := by
        rw [op_comp, P.map_comp, ConcreteCategory.comp_apply]
        have hq' : (P.map q₁.unop.1.op).hom (sa a) = 0 :=
          hq.trans (map_zero (P.map q₂.unop.1.op).hom)
        rw [hq', map_zero]
      have hD : Φ.fiber.map (fDw ≫ q₁.unop.1) (nbhdFiberPt D) = nbhdFiberPt (Ca a) := by
        rw [Φ.fiber.map_comp]
        exact (congrArg (Φ.fiber.map q₁.unop.1) (Over.OverMorphism.ext hiDu)).trans q₁.unop.2
      let ρD : CommRingCat.of (Ca a).obj.left ⟶ CommRingCat.of D.obj.left :=
        (Scheme.Spec.preimage (fDw ≫ q₁.unop.1).left).unop
      have hρD : Spec.map ρD = (fDw ≫ q₁.unop.1).left := Scheme.Spec.map_preimage _
      let gCD : Ca a ⟶ D := ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom
        { toRingHom := ρD.hom
          commutes' := fun r ↦ congrArg (fun h : CommRingCat.of R ⟶ _ ↦ h.hom r)
            (Spec.map_inj.mp (show Spec.map (CommRingCat.ofHom (algebraMap R _) ≫ ρD) =
              specHom (algebraMap R D.obj.left) by
                rw [Spec.map_comp, hρD]; exact MorphismProperty.Over.w _)) })
        (CommAlgCat.hom_ext (AlgHom.ext fun b ↦ ULift.ext <| by
          have hpt : D.point (ρD.hom b) = (Ca a).point b := congrArg
            (fun h : CommRingCat.of (Ca a).obj.left ⟶ CommRingCat.of Ω ↦ h.hom b)
            (Spec.map_inj.mp (show Spec.map (ρD ≫ CommRingCat.ofHom D.point.toRingHom) =
              specHom (Ca a).point.toRingHom by
                rw [Spec.map_comp, hρD]; exact congrArg Over.Hom.left hD))
          change (D.obj.hom.hom (ρD.hom b)).down = ((Ca a).obj.hom.hom b).down
          rw [← Neighbourhood.point_apply D (ρD.hom b), ← Neighbourhood.point_apply (Ca a) b]
          exact hpt)))
      rw [← MorphismProperty.Over.Hom.ext (f := nbhdHomToEtale gCD) hρD] at h0
      exact (hsa a).symm.trans
        ((hnat gCD (sa a)).symm.trans ((congrArg (eval D) h0).trans (map_zero _)))
    · obtain ⟨U, u, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := P) germ
      obtain ⟨B, i, _, hiU, hiu⟩ := exists_affineChartNbhd R Ω U u
      let fBU : nbhdToEtale B ⟶ U := MorphismProperty.Over.homMk i hiU
      have hfBU : Φ.fiber.map fBU (nbhdFiberPt B) = u := Over.OverMorphism.ext hiu
      let sB := (P.map fBU.op).hom s
      refine ⟨eval B sB, (huniq (sa (eval B sB)) sB (hsa (eval B sB))).trans ?_⟩
      have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w fBU (nbhdFiberPt B) P) s
      simp only [ConcreteCategory.comp_apply] at hw; rw [hfBU] at hw; exact hw
  let e := AddEquiv.ofBijective fHom hbij
  refine ⟨e, fun B s ↦ e.symm_apply_eq.mpr (huniq (sa (eval B s)) s (hsa (eval B s))).symm⟩

/-! ### Section 3: Field Étale Sheaves, Galois Resolutions, and Field Étale Cohomology -/

section FieldEtaleGalois

variable (K : Type u) [Field K]

/-- Geometric point `Spec K^s ⟶ Spec K` of the small étale site of `Spec K`. -/
abbrev fieldPoint : (specScheme K).smallEtaleTopology.Point := shSitePoint K (SeparableClosure K)

/-- Scheme automorphism of `Spec K^s` induced by `σ ∈ Gal(K^s / K)`. -/
@[expose] def fieldSpecGalMap (σ : AbsoluteGaloisGroup K) :
    specScheme (SeparableClosure K) ⟶ specScheme (SeparableClosure K) :=
  specHom σ.toAlgHom.toRingHom

/-- `fieldSpecGalMap K σ` commutes with `Spec K^s ⟶ Spec K`. -/
lemma fieldSpecGalMap_comp_generic (σ : AbsoluteGaloisGroup K) :
    fieldSpecGalMap K σ ≫ specHom (algebraMap K (SeparableClosure K)) =
      specHom (algebraMap K (SeparableClosure K)) :=
  (specHom_comp _ _).trans (specHom_eq fun k ↦ σ.commutes k)

/-- Left action of `Gal(K^s / K)` on the geometric fiber `(fieldPoint K).fiber.obj U`. -/
@[expose] def fieldFiberSmul (U : (specScheme K).Etale) (σ : AbsoluteGaloisGroup K)
    (u : (fieldPoint K).fiber.obj U) : (fieldPoint K).fiber.obj U :=
  Over.homMk (fieldSpecGalMap K σ ≫ u.left)
    (by rw [Category.assoc, Over.w u]; exact fieldSpecGalMap_comp_generic K σ)

/-- Identity axiom for `fieldFiberSmul`. -/
lemma fieldFiberSmul_one (U : (specScheme K).Etale) (u : (fieldPoint K).fiber.obj U) :
    fieldFiberSmul K U 1 u = u := Over.OverMorphism.ext (by
  change specHom (1 : AbsoluteGaloisGroup K).toAlgHom.toRingHom ≫ u.left = u.left
  have h1 : specHom (1 : AbsoluteGaloisGroup K).toAlgHom.toRingHom = 𝟙 _ :=
    (specHom_eq fun _ ↦ rfl).trans (Spec.map_id _)
  rw [h1, Category.id_comp])

/-- Multiplicativity of `fieldFiberSmul`. -/
lemma fieldFiberSmul_mul (U : (specScheme K).Etale) (σ τ : AbsoluteGaloisGroup K)
    (u : (fieldPoint K).fiber.obj U) :
    fieldFiberSmul K U (σ * τ) u = fieldFiberSmul K U σ (fieldFiberSmul K U τ u) :=
  Over.OverMorphism.ext (by
    change specHom _ ≫ u.left = specHom _ ≫ specHom _ ≫ u.left
    rw [← Category.assoc, specHom_comp]; rfl)

/-- Equivariance of fiber maps along étale morphisms `f : U ⟶ V`. -/
lemma fieldFiberSmul_map {U V : (specScheme K).Etale} (f : U ⟶ V)
    (σ : AbsoluteGaloisGroup K) (u : (fieldPoint K).fiber.obj U) :
    (fieldPoint K).fiber.map f (fieldFiberSmul K U σ u) =
      fieldFiberSmul K V σ ((fieldPoint K).fiber.map f u) :=
  Over.OverMorphism.ext (Category.assoc _ _ _)

/-- The stabilizer in `Gal(K^s / K)` of any fiber point `u` over `U ∈ (Spec K)_ét` is open. -/
lemma isOpen_stabilizer_fieldFiber (U : (specScheme K).Etale)
    (u : (fieldPoint K).fiber.obj U) :
    IsOpen {σ : AbsoluteGaloisGroup K | fieldFiberSmul K U σ u = u} := by
  obtain ⟨nbhd, i, _, -, hiu⟩ := exists_affineChartNbhd K (SeparableClosure K) U u
  have _ : Module.Finite K nbhd.obj.left :=
    Algebra.FormallyUnramified.finite_of_free K nbhd.obj.left
  let H : Subgroup (AbsoluteGaloisGroup K) :=
    { carrier := {σ | fieldFiberSmul K U σ u = u}
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        change fieldFiberSmul K U (σ * τ) u = u; rw [fieldFiberSmul_mul, hτ, hσ]
      one_mem' := fieldFiberSmul_one K U u
      inv_mem' := fun {σ} hσ ↦ by
        change fieldFiberSmul K U σ⁻¹ u = u
        have h1 := congrArg (fieldFiberSmul K U σ⁻¹) hσ.symm
        rwa [← fieldFiberSmul_mul, inv_mul_cancel, fieldFiberSmul_one] at h1 }
  have hle : MulAction.stabilizer (AbsoluteGaloisGroup K) nbhd.point ≤ H := fun σ hσ ↦
    Over.OverMorphism.ext (by
      change fieldSpecGalMap K σ ≫ u.left = u.left
      have hm : fieldSpecGalMap K σ ≫ specHom nbhd.point.toRingHom =
          specHom nbhd.point.toRingHom :=
        (specHom_comp _ _).trans (specHom_eq fun b ↦
          congrArg (fun ψ : nbhd.obj.left →ₐ[K] SeparableClosure K ↦ ψ b) hσ)
      rw [← hiu]
      exact (Category.assoc (fieldSpecGalMap K σ) (specHom nbhd.point.toRingHom) i).symm.trans
        (congrArg (· ≫ i) hm))
  exact Subgroup.isOpen_mono hle nbhd.point.stabilizer_isOpen

private lemma fieldEtale_of_finSep {L : Type u} [Field L] [Algebra K L]
    [Module.Finite K L] [Algebra.IsSeparable K L] : Algebra.Etale K L :=
  (Algebra.Etale.iff_exists_algEquiv_prod K L).mpr
    ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ L, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      (AlgEquiv.funUnique K PUnit.{u + 1} L).symm, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- Every pointed small étale cover `(U, u)` of `Spec K` is refined by the spectrum `Spec L` of a
finite separable field extension `L / K` equipped with an embedding `emb : L →ₐ[K] K^s`. -/
lemma exists_fieldChartFactor (U : (specScheme K).Etale) (u : (fieldPoint K).fiber.obj U) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : Algebra.IsSeparable K L) (het : Algebra.Etale K L),
      let UL : (specScheme K).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap K L))
        ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het))
      ∃ (fU : UL ⟶ U) (emb : L →ₐ[K] SeparableClosure K),
        (fieldPoint K).fiber.map fU
          (Over.homMk (specHom emb.toRingHom)
            ((specHom_comp _ _).trans (specHom_eq emb.commutes))) = u := by
  obtain ⟨B, i, _, hiU, hiu⟩ := exists_affineChartNbhd K (SeparableClosure K) U u
  obtain ⟨I, hIf, Ai, hAif, hAia, eBK, hsep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K B.obj.left).mp inferInstance
  classical
  let _ : Finite I := hIf; let _ : ∀ k, Field (Ai k) := hAif; let _ : ∀ k, Algebra K (Ai k) := hAia
  cases nonempty_fintype I
  obtain ⟨i₀, hi₀⟩ := exists_pi_factor (B.point.comp eBK.symm.toAlgHom)
  have _ : Module.Finite K (Ai i₀) := (hsep i₀).1
  have _ : Algebra.IsSeparable K (Ai i₀) := (hsep i₀).2
  have het : Algebra.Etale K (Ai i₀) := fieldEtale_of_finSep K
  let pr : B.obj.left →ₐ[K] Ai i₀ := (Pi.evalAlgHom K Ai i₀).comp eBK.toAlgHom
  let Ui₀ : (specScheme K).Etale :=
    MorphismProperty.Over.mk _ (specHom (algebraMap K (Ai i₀)))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het))
  let fU : Ui₀ ⟶ U :=
    MorphismProperty.Over.homMk (specHom pr.toRingHom ≫ i)
      ((Category.assoc _ i U.hom).trans ((congrArg (specHom pr.toRingHom ≫ ·) hiU).trans
        ((specHom_comp _ _).trans (specHom_eq pr.commutes))))
  let emb₀ := piFactorAlgHom (B.point.comp eBK.symm.toAlgHom) i₀ hi₀
  refine ⟨Ai i₀, inferInstance, inferInstance, inferInstance, inferInstance, het, fU, emb₀,
    Over.OverMorphism.ext (by
      change specHom emb₀.toRingHom ≫ specHom pr.toRingHom ≫ i = u.left
      rw [← Category.assoc, ← hiu]; congr 1
      refine (specHom_comp _ _).trans (specHom_eq fun b ↦ sub_eq_zero.mp ?_)
      change emb₀ (pr b) - B.point b = 0
      rw [show B.point b = (B.point.comp eBK.symm.toAlgHom) (eBK b) by simp]
      change (B.point.comp eBK.symm.toAlgHom) (Pi.single i₀ (eBK b i₀)) -
        (B.point.comp eBK.symm.toAlgHom) (eBK b) = 0
      rw [← map_sub]; exact hi₀ _ (by simp))⟩

/-- `Gal(K^s / K)`-equivariant functions from the geometric fiber of `U` to `Y`. -/
@[expose] def galoisSheafSubgroup (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (U : (specScheme K).Etale) : AddSubgroup ((fieldPoint K).fiber.obj U → Y.V) where
  carrier := {f | ∀ σ u, f (fieldFiberSmul K U σ u) = Y.ρ σ (f u)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' hf hg σ u := (congrArg₂ (· + ·) (hf σ u) (hg σ u)).trans (map_add _ _ _).symm
  neg_mem' hf σ u := (congrArg Neg.neg (hf σ u)).trans (map_neg _ _).symm

/-- Sections over `U` of the étale sheaf associated to a `Gal(K^s / K)`-module `Y`. -/
abbrev galoisSheafSections (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (U : (specScheme K).Etale) :=
  galoisSheafSubgroup K Y U

/-- Underlying presheaf of `galoisSheaf K Y`. -/
@[expose] def galoisPresheaf (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) :
    (specScheme K).Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (galoisSheafSections K Y U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨fun u ↦ s.1 ((fieldPoint K).fiber.map f.unop u), by
        intro σ u; change s.1 _ = _; rw [fieldFiberSmul_map, s.2]⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ Subtype.ext (funext fun u ↦
    congrArg s.1 (ConcreteCategory.congr_hom ((fieldPoint K).fiber.map_comp g.unop f.unop) u)))

/-- The small étale abelian sheaf on `Spec K` associated to a `Gal(K^s / K)`-representation `Y`. -/
@[expose] def galoisSheaf (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) : EtSh K :=
  ⟨galoisPresheaf K Y, by
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
    rw [isSheaf_iff_isSheaf_of_type]; intro U S hS x hx
    choose Vc fc hfc vc hvc using fun u ↦ (fieldPoint K).jointly_surjective S hS u
    have hwd {V₁ V₂ : (specScheme K).Etale} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U)
        (hf₁ : S f₁) (hf₂ : S f₂) (v₁ : (fieldPoint K).fiber.obj V₁)
        (v₂ : (fieldPoint K).fiber.obj V₂)
        (heq : (fieldPoint K).fiber.map f₁ v₁ = (fieldPoint K).fiber.map f₂ v₂) :
        (x f₁ hf₁).1 v₁ = (x f₂ hf₂).1 v₂ := by
      let α₁ : (fieldPoint K).fiber.elementsMk V₁ v₁ ⟶
          (fieldPoint K).fiber.elementsMk U ((fieldPoint K).fiber.map f₁ v₁) := ⟨f₁, rfl⟩
      let α₂ : (fieldPoint K).fiber.elementsMk V₂ v₂ ⟶
          (fieldPoint K).fiber.elementsMk U ((fieldPoint K).fiber.map f₁ v₁) := ⟨f₂, heq.symm⟩
      obtain ⟨w, q₁, q₂, fac⟩ := IsCofiltered.cospan α₁ α₂
      have hval := congrArg (fun g : galoisSheafSections K Y w.1 ↦ g.1 w.2)
        (hx q₁.1 q₂.1 hf₁ hf₂ (congrArg Functor.Elements.Hom.hom fac))
      exact (congrArg (x f₁ hf₁).1 q₁.2).symm.trans (hval.trans (congrArg (x f₂ hf₂).1 q₂.2))
    refine ⟨⟨fun u ↦ (x (fc u) (hfc u)).1 (vc u), fun σ u ↦
      (hwd (fc (fieldFiberSmul K U σ u)) (fc u) (hfc _) (hfc _) (vc _)
        (fieldFiberSmul K (Vc u) σ (vc u))
        ((hvc _).trans ((congrArg _ (hvc u).symm).trans
          (fieldFiberSmul_map K (fc u) σ (vc u)).symm))).trans
        ((x (fc u) (hfc u)).2 σ (vc u))⟩,
      fun V f hf ↦ Subtype.ext (funext fun v ↦ hwd (fc _) f (hfc _) hf (vc _) v (hvc _)),
      fun y hy ↦ Subtype.ext (funext fun u ↦ by
        conv_lhs => rw [← hvc u]
        exact congrArg (fun s : galoisSheafSections K Y _ ↦ s.1 (vc u)) (hy (fc u) (hfc u)))⟩⟩

/-- The functor sending continuous `Gal(K^s / K)`-representations to small étale sheaves on
`Spec K`. -/
@[expose] def galoisSheafFunctor : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K) ⥤ EtSh K where
  obj := galoisSheaf K
  map {X Y} φ := ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun f ↦ ⟨fun u ↦ φ.hom (f.1 u), by
            intro σ u; change φ.hom (f.1 _) = _; rw [f.2 σ u]
            exact topRepHom_comm φ σ (f.1 u)⟩
          map_zero' := Subtype.ext (funext fun _ ↦ topRep_hom_zero φ)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ topRep_hom_add φ _ _) }
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl; map_comp _ _ := rfl

instance : (galoisSheafFunctor K).PreservesZeroMorphisms where
  map_zero _ _ := by apply Sheaf.hom_ext; ext U f; apply Subtype.ext; funext u; rfl

/-- Orbit-supported section of `galoisSheaf K Y` over `V` taking value `y` at `u₀`. -/
@[expose] def galoisOrbitSection {Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)}
    (V : (specScheme K).Etale) (u₀ : (fieldPoint K).fiber.obj V) (y : Y.V)
    (hstab : ∀ σ, fieldFiberSmul K V σ u₀ = u₀ → Y.ρ σ y = y) :
    galoisSheafSections K Y V := by
  classical
  refine ⟨fun v ↦ if h : ∃ σ, fieldFiberSmul K V σ u₀ = v then Y.ρ h.choose y else 0, ?_⟩
  intro τ v; dsimp only; split_ifs with h1 h2 h2
  · set σ₁ := h1.choose; set σ₂ := h2.choose
    have h12 := hstab (σ₁⁻¹ * (τ * σ₂)) (by
      rw [fieldFiberSmul_mul, fieldFiberSmul_mul, h2.choose_spec, ← h1.choose_spec,
        ← fieldFiberSmul_mul, inv_mul_cancel, fieldFiberSmul_one])
    have hm : Y.ρ (σ₁ * (σ₁⁻¹ * (τ * σ₂))) y = Y.ρ σ₁ (Y.ρ (σ₁⁻¹ * (τ * σ₂)) y) := by
      rw [map_mul]; rfl
    rw [mul_inv_cancel_left, map_mul] at hm; exact (hm.trans (congrArg _ h12)).symm
  · obtain ⟨σ, hσ⟩ := h1
    exact absurd ⟨τ⁻¹ * σ, by rw [fieldFiberSmul_mul, hσ, ← fieldFiberSmul_mul,
      inv_mul_cancel, fieldFiberSmul_one]⟩ h2
  · obtain ⟨σ, hσ⟩ := h2; exact absurd ⟨τ * σ, by rw [fieldFiberSmul_mul, hσ]⟩ h1
  · exact (map_zero _).symm

private def galoisSheafCoindIsoSkyscraper (A : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (hA : IsSmoothDiscrete ℤ A) :
    galoisSheaf K A.coind₁ ≅ (fieldPoint K).skyscraperSheaf (AddCommGrpCat.of.{u} A.V) := by
  have _ : DiscreteTopology A.V := hA.discreteTopology
  let Sky : EtSh K := (fieldPoint K).skyscraperSheaf (AddCommGrpCat.of.{u} A.V)
  let πApp (U : (specScheme K).Etaleᵒᵖ) (u : (fieldPoint K).fiber.obj U.unop) :
      Sky.obj.obj U ⟶ AddCommGrpCat.of.{u} A.V :=
    Limits.Pi.π (fun _ : (fieldPoint K).fiber.obj U.unop ↦ AddCommGrpCat.of.{u} A.V) u
  let toSkyApp (U : (specScheme K).Etaleᵒᵖ) : (galoisSheaf K A.coind₁).obj.obj U ⟶ Sky.obj.obj U :=
    Limits.Pi.lift fun u ↦ AddCommGrpCat.ofHom
      (X := AddCommGrpCat.of (galoisSheafSections K A.coind₁ U.unop))
      (Y := AddCommGrpCat.of.{u} A.V)
      { toFun := fun f ↦ (f.1 u : C(_, A.V)) 1, map_zero' := ContinuousMap.zero_apply 1
        map_add' := fun _ _ ↦ ContinuousMap.add_apply _ _ 1 }
  let fromSkyApp (U : (specScheme K).Etaleᵒᵖ) :
      Sky.obj.obj U ⟶ (galoisSheaf K A.coind₁).obj.obj U :=
    AddCommGrpCat.ofHom (X := Sky.obj.obj U)
      (Y := AddCommGrpCat.of (galoisSheafSections K A.coind₁ U.unop))
      { toFun := fun s ↦ ⟨fun u ↦
            ⟨fun g ↦ A.ρ g (πApp U (fieldFiberSmul K U.unop g⁻¹ u) s), by
              rw [continuous_iff_continuousAt]; intro g₀
              let y₀ : A.V := πApp U (fieldFiberSmul K U.unop g₀⁻¹ u) s
              have hW : IsOpen (((· * g₀⁻¹) ⁻¹' {σ | fieldFiberSmul K U.unop σ u = u}) ∩
                  ((g₀⁻¹ * ·) ⁻¹' {σ | A.ρ σ y₀ = y₀})) :=
                ((isOpen_stabilizer_fieldFiber K U.unop u).preimage (continuous_mul_const _)).inter
                  ((hA.stabilizer_isOpen y₀).preimage (continuous_const_mul _))
              refine tendsto_nhds_of_eventually_eq (Filter.mem_of_superset (hW.mem_nhds ⟨by
                  change fieldFiberSmul K U.unop (g₀ * g₀⁻¹) u = u
                  rw [mul_inv_cancel, fieldFiberSmul_one], by
                  change A.ρ (g₀⁻¹ * g₀) y₀ = y₀; rw [inv_mul_cancel, map_one]; rfl⟩)
                fun g hg ↦ ?_)
              have h1 : fieldFiberSmul K U.unop g⁻¹ u = fieldFiberSmul K U.unop g₀⁻¹ u :=
                (congrArg (fieldFiberSmul K U.unop g⁻¹) hg.1.symm).trans
                  ((fieldFiberSmul_mul K U.unop g⁻¹ (g * g₀⁻¹) u).symm.trans
                    (by rw [inv_mul_cancel_left]))
              have hm : A.ρ (g₀ * (g₀⁻¹ * g)) y₀ = A.ρ g₀ (A.ρ (g₀⁻¹ * g) y₀) := by
                rw [map_mul]; rfl
              rw [mul_inv_cancel_left] at hm
              change A.ρ g (πApp U (fieldFiberSmul K U.unop g⁻¹ u) s) = A.ρ g₀ y₀
              rw [h1, hm]; exact congrArg (A.ρ g₀) hg.2⟩,
            fun σ u ↦ ContinuousMap.ext fun g ↦ by
              change A.ρ g (πApp U (fieldFiberSmul K U.unop g⁻¹ (fieldFiberSmul K U.unop σ u)) s) =
                A.ρ σ (A.ρ (σ⁻¹ * g) (πApp U (fieldFiberSmul K U.unop (σ⁻¹ * g)⁻¹ u) s))
              rw [← fieldFiberSmul_mul, mul_inv_rev, inv_inv]
              have hm : A.ρ (σ * (σ⁻¹ * g)) (πApp U (fieldFiberSmul K U.unop (g⁻¹ * σ) u) s) =
                  A.ρ σ (A.ρ (σ⁻¹ * g) (πApp U (fieldFiberSmul K U.unop (g⁻¹ * σ) u) s)) := by
                rw [map_mul]; rfl
              rw [mul_inv_cancel_left] at hm; exact hm⟩
        map_zero' := Subtype.ext (funext fun _ ↦ ContinuousMap.ext fun g ↦ by
          change A.ρ g ((πApp U _).hom 0) = 0; rw [map_zero, map_zero])
        map_add' := fun s₁ s₂ ↦ Subtype.ext (funext fun _ ↦ ContinuousMap.ext fun g ↦ by
          change A.ρ g ((πApp U _).hom (s₁ + s₂)) =
            A.ρ g ((πApp U _).hom s₁) + A.ρ g ((πApp U _).hom s₂)
          rw [map_add, map_add]) }
  refine
    { hom := ObjectProperty.homMk
        { app := toSkyApp
          naturality := fun U V g ↦ by
            apply Limits.Pi.hom_ext; intro v
            have h1 : toSkyApp V ≫ πApp V v = _ := Limits.limit.lift_π _ _
            have h2 : Sky.obj.map g ≫ πApp V v = πApp U ((fieldPoint K).fiber.map g.unop v) :=
              Limits.limit.lift_π _ _
            have h3 : toSkyApp U ≫ πApp U ((fieldPoint K).fiber.map g.unop v) = _ :=
              Limits.limit.lift_π _ _
            change ((galoisSheaf K A.coind₁).obj.map g ≫ toSkyApp V) ≫ πApp V v =
              (toSkyApp U ≫ Sky.obj.map g) ≫ πApp V v
            rw [Category.assoc, h1, Category.assoc, h2, h3]; rfl }
      inv := ObjectProperty.homMk
        { app := fromSkyApp
          naturality := fun U V h ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
            Subtype.ext (funext fun v ↦ ContinuousMap.ext fun g ↦ by
              change A.ρ g (πApp V (fieldFiberSmul K V.unop g⁻¹ v) ((Sky.obj.map h).hom s)) =
                A.ρ g (πApp U (fieldFiberSmul K U.unop g⁻¹ ((fieldPoint K).fiber.map h.unop v)) s)
              congr 1; rw [← fieldFiberSmul_map]
              have hlift : Sky.obj.map h ≫ πApp V (fieldFiberSmul K V.unop g⁻¹ v) =
                  πApp U ((fieldPoint K).fiber.map h.unop (fieldFiberSmul K V.unop g⁻¹ v)) :=
                Limits.limit.lift_π _ _
              exact ConcreteCategory.congr_hom hlift s)) }
      hom_inv_id := Sheaf.hom_ext <| by
        ext U : 2; apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun f ↦ Subtype.ext (funext fun u ↦ ContinuousMap.ext fun g ↦ ?_)
        let f' : galoisSheafSections K A.coind₁ U.unop := f
        have hlift : toSkyApp U ≫ πApp U (fieldFiberSmul K U.unop g⁻¹ u) = _ :=
          Limits.limit.lift_π _ (Discrete.mk (fieldFiberSmul K U.unop g⁻¹ u))
        change A.ρ g ((toSkyApp U ≫ πApp U (fieldFiberSmul K U.unop g⁻¹ u)) f') =
          (f'.1 u : C(_, A.V)) g
        rw [ConcreteCategory.congr_hom hlift f']
        change A.ρ g ((f'.1 (fieldFiberSmul K U.unop g⁻¹ u) : C(_, A.V)) 1) = (f'.1 u : C(_, A.V)) g
        rw [f'.2 g⁻¹ u]
        change A.ρ g (A.ρ g⁻¹ ((f'.1 u : C(_, A.V)) ((g⁻¹)⁻¹ * 1))) = (f'.1 u : C(_, A.V)) g
        have hm : A.ρ (g * g⁻¹) ((f'.1 u : C(_, A.V)) g) =
            A.ρ g (A.ρ g⁻¹ ((f'.1 u : C(_, A.V)) g)) := by rw [map_mul]; rfl
        rw [inv_inv, mul_one, ← hm, mul_inv_cancel, map_one]; rfl
      inv_hom_id := Sheaf.hom_ext <| by
        ext U : 2; apply Limits.Pi.hom_ext; intro u
        have hlift : toSkyApp U ≫ πApp U u = _ := Limits.limit.lift_π _ _
        change (fromSkyApp U ≫ toSkyApp U) ≫ πApp U u = 𝟙 _ ≫ πApp U u
        rw [Category.assoc, hlift, Category.id_comp]
        apply AddCommGrpCat.hom_ext; refine AddMonoidHom.ext fun s ↦ ?_
        change A.ρ 1 (πApp U (fieldFiberSmul K U.unop 1⁻¹ u) s) = πApp U u s
        rw [inv_one, fieldFiberSmul_one, map_one]; rfl }

/-- Conservativity of the single geometric point `Spec K^s ⟶ Spec K`. -/
lemma isIso_of_isIso_fieldStalk {F G : EtSh K} (φ : F ⟶ G)
    (hφ : IsIso (((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).map φ)) : IsIso φ := by
  have hcov :
      ⋃ _ : PUnit.{u + 1}, Set.range (specHom (algebraMap K (SeparableClosure K))) = .univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨PUnit.unit, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext
      ((@Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime _)).trans
        (@Ideal.eq_bot_of_prime _ _ x.asIdeal x.isPrime).symm)⟩
  have _ : ∀ Φ : (ObjectProperty.ofObj fun _ : PUnit.{u + 1} ↦
      (specScheme K).pointSmallEtale (specHom (algebraMap K (SeparableClosure K)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber.map φ) := fun ⟨_, ⟨⟨⟩⟩⟩ ↦ hφ
  exact ((Scheme.isConservative_pointSmallEtale
    (fun _ : PUnit.{u + 1} ↦ specHom (algebraMap K (SeparableClosure K)))
    hcov).jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso φ

/-- Stalk evaluation map `(galoisSheaf K Y)_{K^s} ⟶ Y`. -/
@[expose] def galoisSheafStalkHom (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) :
    ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj (galoisSheaf K Y) ⟶
      AddCommGrpCat.of.{u} Y.V :=
  (fieldPoint K).presheafFiberDesc (P := (galoisSheaf K Y).obj)
    (fun U u ↦ AddCommGrpCat.ofHom
      (X := AddCommGrpCat.of (galoisSheafSections K Y U)) (Y := AddCommGrpCat.of.{u} Y.V)
      { toFun := fun s ↦ s.1 u, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    (fun {_ _} _ _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))

/-- For any smooth discrete `Gal(K^s / K)`-module `Y`, `galoisSheafStalkHom K Y` is an
isomorphism. -/
theorem isIso_galoisSheafStalkHom (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (hY : IsSmoothDiscrete ℤ Y) : IsIso (galoisSheafStalkHom K Y) := by
  let P := (galoisSheaf K Y).obj
  refine isIso_of_bijective_addCommGrp _ ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro germ hgerm
    obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective (P := P) germ
    have hs0 : s.1 u = 0 := (ConcreteCategory.congr_hom
      ((fieldPoint K).toPresheafFiber_presheafFiberDesc (P := P) _ _ U u) s).symm.trans hgerm
    obtain ⟨L, _, _, _, _, het, fU, emb₀, hfui₀⟩ := exists_fieldChartFactor K U u
    let Ui₀ : (specScheme K).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap K L))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het))
    let ui₀ : (fieldPoint K).fiber.obj Ui₀ := Over.homMk (specHom emb₀.toRingHom)
      ((specHom_comp _ _).trans (specHom_eq emb₀.commutes))
    have hzero : P.map fU.op s = 0 := Subtype.ext (funext fun v ↦ by
      let pv : CommRingCat.of L ⟶ CommRingCat.of (SeparableClosure K) :=
        (Scheme.Spec.preimage v.left).unop
      have hpv : Spec.map pv = v.left := Scheme.Spec.map_preimage v.left
      let embv : L →ₐ[K] SeparableClosure K :=
        { toRingHom := pv.hom
          commutes' := fun k ↦ congrArg (fun h : CommRingCat.of K ⟶
              CommRingCat.of (SeparableClosure K) ↦ h.hom k)
            (Spec.map_inj.mp (show Spec.map (CommRingCat.ofHom (algebraMap K L) ≫ pv) =
              specHom (algebraMap K (SeparableClosure K)) by
                rw [Spec.map_comp, hpv]; exact Over.w v)) }
      let σ :=
        (emb₀.equivFieldRange.symm.trans embv.equivFieldRange).liftNormal (SeparableClosure K)
      have hv_eq : v = fieldFiberSmul K Ui₀ σ ui₀ := Over.OverMorphism.ext (by
        rw [← hpv]; change specHom pv.hom = specHom _ ≫ specHom _
        rw [specHom_comp]
        exact specHom_eq fun x ↦ (AlgHom.liftNormal_equivFieldRange_apply emb₀ embv x).symm)
      change s.1 ((fieldPoint K).fiber.map fU v) = 0
      rw [hv_eq]
      exact (congrArg s.1 ((fieldFiberSmul_map K fU σ ui₀).trans
        (congrArg (fieldFiberSmul K U σ) hfui₀))).trans ((s.2 σ u).trans (hs0.symm ▸ map_zero _)))
    have hw := ConcreteCategory.congr_hom ((fieldPoint K).toPresheafFiber_w fU ui₀ P) s
    rw [ConcreteCategory.comp_apply, hzero, map_zero, hfui₀] at hw; exact hw.symm
  · intro y
    let Stab := galoisStabSubgroup Y y
    let E := IntermediateField.fixedField Stab
    have hfix : E.fixingSubgroup = Stab :=
      InfiniteGalois.fixingSubgroup_fixedField
        ⟨Stab, Subgroup.isClosed_of_isOpen Stab (hY.stabilizer_isOpen y)⟩
    have _ : FiniteDimensional K E :=
      (InfiniteGalois.isOpen_iff_finite E).1 (hfix ▸ hY.stabilizer_isOpen y)
    have _ : Algebra.IsSeparable K E :=
      Algebra.isSeparable_tower_bot_of_isSeparable K E (SeparableClosure K)
    have _ : Algebra.Etale K E := fieldEtale_of_finSep K
    let UE : (specScheme K).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap K E))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance))
    let uE : (fieldPoint K).fiber.obj UE := Over.homMk (specHom E.val.toRingHom)
      ((specHom_comp _ _).trans (specHom_eq E.val.commutes))
    have hstab : ∀ σ, fieldFiberSmul K UE σ uE = uE → Y.ρ σ y = y := fun σ hσ ↦ by
      have h1 : σ ∈ E.fixingSubgroup := fun e ↦
        congrArg (fun h : CommRingCat.of E ⟶ CommRingCat.of (SeparableClosure K) ↦ h.hom e)
          (Spec.map_inj.mp ((specHom_comp _ _).symm.trans (congrArg Over.Hom.left hσ)))
      exact (hfix ▸ h1 : σ ∈ Stab)
    refine ⟨(fieldPoint K).toPresheafFiber UE uE P (galoisOrbitSection K UE uE y hstab), ?_⟩
    refine (ConcreteCategory.congr_hom ((fieldPoint K).toPresheafFiber_presheafFiberDesc
      (P := P) _ _ UE uE) _).trans ?_
    classical
    change (if h : ∃ σ, fieldFiberSmul K UE σ uE = uE then Y.ρ h.choose y else 0) = y
    have hex : ∃ σ, fieldFiberSmul K UE σ uE = uE := ⟨1, fieldFiberSmul_one K UE uE⟩
    simp only [hex, dite_true]; exact hstab hex.choose hex.choose_spec

private lemma galoisSheaf_exact_of_module_exact
    {X Y Z : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)}
    (hX : IsSmoothDiscrete ℤ X) (hY : IsSmoothDiscrete ℤ Y) (hZ : IsSmoothDiscrete ℤ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    (hex : ∀ y : Y.V, g.hom y = 0 → ∃ x : X.V, f.hom x = y) :
    (ShortComplex.mk ((galoisSheafFunctor K).map f) ((galoisSheafFunctor K).map g)
      (by rw [← Functor.map_comp, hfg, Functor.map_zero])).Exact := by
  let S := ShortComplex.mk ((galoisSheafFunctor K).map f) ((galoisSheafFunctor K).map g)
    (by rw [← Functor.map_comp, hfg, Functor.map_zero])
  have hnat {A B : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)} (φ : A ⟶ B) :
      ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).map ((galoisSheafFunctor K).map φ) ≫
        galoisSheafStalkHom K B =
      galoisSheafStalkHom K A ≫ AddCommGrpCat.ofHom φ.hom.toAddMonoidHom := by
    apply (fieldPoint K).presheafFiber_hom_ext; intro U u
    have hL : (fieldPoint K).toPresheafFiber U u (galoisSheaf K A).obj ≫
        ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).map ((galoisSheafFunctor K).map φ) ≫
          galoisSheafStalkHom K B = ((galoisSheafFunctor K).map φ).hom.app (op U) ≫
        AddCommGrpCat.ofHom (X := AddCommGrpCat.of (galoisSheafSections K B U))
          (Y := AddCommGrpCat.of.{u} B.V)
          { toFun := fun s ↦ s.1 u, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ galoisSheafStalkHom K B)
        ((fieldPoint K).toPresheafFiber_naturality ((galoisSheafFunctor K).map φ).hom U u)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((fieldPoint K).toPresheafFiber_presheafFiberDesc (P := (galoisSheaf K B).obj) _ _ U u))))
    have hR : (fieldPoint K).toPresheafFiber U u (galoisSheaf K A).obj ≫
        galoisSheafStalkHom K A ≫ AddCommGrpCat.ofHom φ.hom.toAddMonoidHom =
        AddCommGrpCat.ofHom (X := AddCommGrpCat.of (galoisSheafSections K A U))
          (Y := AddCommGrpCat.of.{u} A.V)
          { toFun := fun s ↦ s.1 u, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } ≫
        AddCommGrpCat.ofHom φ.hom.toAddMonoidHom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ AddCommGrpCat.ofHom φ.hom.toAddMonoidHom)
        ((fieldPoint K).toPresheafFiber_presheafFiberDesc (P := (galoisSheaf K A).obj) _ _ U u))
    exact hL.trans (rfl.trans hR.symm)
  let T : ShortComplex AddCommGrpCat.{u} :=
    ShortComplex.mk (AddCommGrpCat.ofHom f.hom.toAddMonoidHom)
      (AddCommGrpCat.ofHom g.hom.toAddMonoidHom)
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
        change (f ≫ g).hom x = 0; rw [hfg]; rfl))
  let eS : S.map ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})) ≅ T :=
    ShortComplex.isoMk (@asIso _ _ _ _ (galoisSheafStalkHom K X) (isIso_galoisSheafStalkHom K X hX))
      (@asIso _ _ _ _ (galoisSheafStalkHom K Y) (isIso_galoisSheafStalkHom K Y hY))
      (@asIso _ _ _ _ (galoisSheafStalkHom K Z) (isIso_galoisSheafStalkHom K Z hZ))
      (hnat f).symm (hnat g).symm
  have hS_ab := ShortComplex.exact_of_iso eS.symm ((ShortComplex.ab_exact_iff T).mpr hex)
  have hzero :
      Limits.IsZero (((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj S.homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).mp hS_ab).of_iso
      (S.mapHomologyIso ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u}))).symm
  have _ : IsIso (0 : S.homology ⟶ S.homology) := isIso_of_isIso_fieldStalk K 0
    (by rw [Functor.map_zero]; exact (hzero.isIso hzero) 0)
  exact S.exact_iff_isZero_homology.mpr ((Limits.IsZero.iff_id_eq_zero _).mpr (by
    rw [← Category.id_comp (0 : S.homology ⟶ S.homology),
      ← IsIso.hom_inv_id (0 : S.homology ⟶ S.homology), Limits.zero_comp, Limits.comp_zero]))

/-- Coinduced skyscraper-acyclic resolution of `galoisSheaf K Y` on `(Spec K)_ét`. -/
@[expose] def galoisResolution (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) :
    CochainComplex (EtSh K) ℕ :=
  ((galoisSheafFunctor K).mapHomologicalComplex (ComplexShape.up ℕ)).obj (TopRep.resolution' Y)

/-- Augmentation morphism `galoisSheaf K Y ⟶ (galoisResolution K Y).X 0`. -/
@[expose] def galoisResolutionAug (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) :
    galoisSheaf K Y ⟶ (galoisResolution K Y).X 0 :=
  (galoisSheafFunctor K).map (TopRep.d Y 0)

/-- The augmentation `galoisResolutionAug K Y` is a monomorphism. -/
theorem mono_galoisResolutionAug (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) :
    Mono (galoisResolutionAug K Y) :=
  ⟨fun {Z} _ _ hg ↦ Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun z ↦ Subtype.ext (funext fun u ↦
      congrArg (fun f : C(AbsoluteGaloisGroup K, Y.V) ↦ f 1)
        (congrArg (fun k : Z ⟶ (galoisResolution K Y).X 0 ↦
          ((k.hom.app U).hom z :
            galoisSheafSections K (TopRep.resolutionX Y 1) U.unop).1 u) hg)))))⟩

/-- Differential of `galoisResolution K Y` in degree `j`. -/
@[simp] lemma galoisResolution_d (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (j : ℕ) :
    (galoisResolution K Y).d j (j + 1) = (galoisSheafFunctor K).map (TopRep.d Y (j + 1)) := by
  simp only [galoisResolution, TopRep.resolution', Functor.mapHomologicalComplex_obj_d,
    CochainComplex.of_d, TopRep.resolution'd_eq]

/-- Composition of augmentation with the degree-zero differential vanishes. -/
theorem galoisResolutionAug_comp_d (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) :
    galoisResolutionAug K Y ≫ (galoisResolution K Y).d 0 1 = 0 := by
  rw [galoisResolutionAug, galoisResolution_d K Y 0]
  exact ((galoisSheafFunctor K).map_comp (TopRep.d Y 0) (TopRep.d Y 1)).symm.trans
    (by rw [TopRep.d_comp_d, Functor.map_zero]; rfl)

private lemma exists_topRep_d_eq (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (m : ℕ)
    (f : (TopRep.resolutionX Y (m + 1)).V) (hf : (TopRep.d Y (m + 1)).hom f = 0) :
    ∃ x : (TopRep.resolutionX Y m).V, (TopRep.d Y m).hom x = f := by
  refine ⟨f 1, ?_⟩
  have h :=
    TopRep.d_sum_apply_add_sum_d_apply Y (fun _ : PUnit.{1} ↦ (1 : AbsoluteGaloisGroup K)) m f
  have h1 : (∑ _ : PUnit.{1}, (f : C(AbsoluteGaloisGroup K, (TopRep.resolutionX Y m).V)) 1) = f 1 :=
    Finset.sum_singleton _ _
  have h2 :
      (∑ _ : PUnit.{1}, ((TopRep.d Y (m + 1)).hom f : C(AbsoluteGaloisGroup K, _)) 1) = 0 := by
    rw [hf]; exact (Finset.sum_singleton _ _).trans (ContinuousMap.zero_apply 1)
  rw [h1, h2, add_zero, Fintype.card_punit, one_nsmul] at h; exact h

/-- Exactness at degree `0` of the augmented coinduced resolution `galoisResolution K Y`. -/
theorem exact_galoisResolutionAug (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (hY : IsSmoothDiscrete ℤ Y) :
    (ShortComplex.mk (galoisResolutionAug K Y) ((galoisResolution K Y).d 0 1)
      (galoisResolutionAug_comp_d K Y)).Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans ((galoisResolution_d K Y 0).symm.trans (Category.comp_id _).symm)))
    (galoisSheaf_exact_of_module_exact K hY (hY.resolutionX 1) (hY.resolutionX 2)
      (TopRep.d Y 0) (TopRep.d Y 1) (TopRep.d_comp_d Y 0) (exists_topRep_d_eq K Y 0))

/-- Exactness in all positive degrees of `galoisResolution K Y`. -/
theorem exactAt_galoisResolution (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (hY : IsSmoothDiscrete ℤ Y) (j : ℕ) : (galoisResolution K Y).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2)
    (CochainComplex.prev_nat_succ j) (CochainComplex.next ℕ (j + 1))]
  let S₁ := ShortComplex.mk ((galoisSheafFunctor K).map (TopRep.d Y (j + 1)))
    ((galoisSheafFunctor K).map (TopRep.d Y (j + 2)))
    (by rw [← Functor.map_comp, TopRep.d_comp_d, Functor.map_zero])
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := S₁)
    (S₂ := (galoisResolution K Y).sc' j (j + 1) (j + 2)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans ((galoisResolution_d K Y j).trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans ((galoisResolution_d K Y (j + 1)).trans (Category.comp_id _).symm)))
    (galoisSheaf_exact_of_module_exact K (hY.resolutionX (j + 1)) (hY.resolutionX (j + 2))
      (hY.resolutionX (j + 3)) (TopRep.d Y (j + 1)) (TopRep.d Y (j + 2))
      (TopRep.d_comp_d Y (j + 1)) (exists_topRep_d_eq K Y (j + 1)))

/-- Every term of `galoisResolution K Y` is acyclic for `H'^{k+1}(V, -)`. -/
theorem subsingleton_h'_succ_galoisResolution (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K))
    (hY : IsSmoothDiscrete ℤ Y) (V : (specScheme K).Etale) (j k : ℕ) :
    Subsingleton (((galoisResolution K Y).X j).H' (k + 1) V) := by
  change Subsingleton ((galoisSheaf K (TopRep.resolutionX Y j).coind₁).H' (k + 1) V)
  let eIso := galoisSheafCoindIsoSkyscraper K (TopRep.resolutionX Y j) (hY.resolutionX j)
  have _ := subsingleton_h'_succ_skyscraperSheaf (fieldPoint K)
    (AddCommGrpCat.of.{u} (TopRep.resolutionX Y j).V) k V
  exact (((Sheaf.cohomologyPresheafFunctor (specScheme K).smallEtaleTopology (k + 1)).mapIso
    eIso).app (op V)).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- The geometric stalk `F_{K^s}` of an étale abelian sheaf `F` on `Spec K`. -/
@[expose] def FieldEtaleStalk (F : EtSh K) : Type u :=
  ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj F

/-- Action of `σ ∈ Gal(K^s / K)` on the geometric stalk `F_{K^s}`. -/
@[expose] def fieldStalkAut (σ : AbsoluteGaloisGroup K) (F : EtSh K) :
    ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj F ⟶
      ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj F :=
  (fieldPoint K).presheafFiberDesc
    (fun U u ↦ (fieldPoint K).toPresheafFiber U (fieldFiberSmul K U σ u) F.obj)
    fun {_ _} f u ↦ by rw [← fieldFiberSmul_map]; exact (fieldPoint K).toPresheafFiber_w f _ F.obj

/-- Evaluation of `fieldStalkAut` on a germ from `U`. -/
lemma fieldStalkAut_toPresheafFiber (σ : AbsoluteGaloisGroup K) (F : EtSh K)
    (U : (specScheme K).Etale) (u : (fieldPoint K).fiber.obj U) (s : F.obj.obj (op U)) :
    (fieldStalkAut K σ F).hom ((fieldPoint K).toPresheafFiber U u F.obj s) =
      (fieldPoint K).toPresheafFiber U (fieldFiberSmul K U σ u) F.obj s :=
  ConcreteCategory.congr_hom
    ((fieldPoint K).toPresheafFiber_presheafFiberDesc (P := F.obj) _ _ U u) s

instance (F : EtSh K) : AddCommGroup (FieldEtaleStalk K F) :=
  inferInstanceAs (AddCommGroup (((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj F))

instance (F : EtSh K) : TopologicalSpace (FieldEtaleStalk K F) := ⊥

instance (F : EtSh K) : DiscreteTopology (FieldEtaleStalk K F) := ⟨rfl⟩

instance (F : EtSh K) : IsTopologicalAddGroup (FieldEtaleStalk K F) := inferInstance

instance (F : EtSh K) : DistribMulAction (AbsoluteGaloisGroup K) (FieldEtaleStalk K F) where
  smul σ m := (fieldStalkAut K σ F).hom m
  one_smul m := by
    obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective (P := F.obj) m
    exact (fieldStalkAut_toPresheafFiber K 1 F U u s).trans (by rw [fieldFiberSmul_one])
  mul_smul σ τ m := by
    obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective (P := F.obj) m
    change (fieldStalkAut K (σ * τ) F).hom _ =
      (fieldStalkAut K σ F).hom ((fieldStalkAut K τ F).hom _)
    rw [fieldStalkAut_toPresheafFiber, fieldStalkAut_toPresheafFiber,
      fieldStalkAut_toPresheafFiber, fieldFiberSmul_mul]
  smul_zero σ := map_zero (fieldStalkAut K σ F).hom
  smul_add σ x y := map_add (fieldStalkAut K σ F).hom x y

instance (F : EtSh K) : ContinuousSMul (AbsoluteGaloisGroup K) (FieldEtaleStalk K F) := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨g, m⟩ ↦ ?_⟩
  obtain ⟨U, u, s, hm⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective (P := F.obj) m
  have hS : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup K) m : Set (AbsoluteGaloisGroup K)) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((isOpen_stabilizer_fieldFiber K U u).mem_nhds (fieldFiberSmul_one K U u)) fun σ hσ ↦ by
        change σ • m = m; rw [← hm]
        exact (fieldStalkAut_toPresheafFiber K σ F U u s).trans (by rw [hσ]))
  refine tendsto_nhds_of_eventually_eq (Filter.mem_of_superset
    (((hS.preimage (continuous_const_mul g⁻¹)).prod (isOpen_discrete {m})).mem_nhds
      ⟨by change (g⁻¹ * g) • m = m; rw [inv_mul_cancel, one_smul], rfl⟩)
    fun ⟨g', m'⟩ ⟨hg, hm'⟩ ↦ ?_)
  have hm'' : m' = m := hm'; change g' • m' = g • m
  rw [hm'', show g' • m = g • ((g⁻¹ * g') • m) by rw [← mul_smul, mul_inv_cancel_left], hg]

/-- The discrete smooth `Gal(K^s / K)`-representation attached to an étale sheaf `F` on `Spec K`. -/
@[expose] def fieldStalkTopRep (F : EtSh K) : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K) :=
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (FieldEtaleStalk K F)

/-- Canonical comparison morphism `F ⟶ galoisSheaf K (fieldStalkTopRep K F)`. -/
@[expose] def sheafToGaloisSheafHom (F : EtSh K) : F ⟶ galoisSheaf K (fieldStalkTopRep K F) :=
  ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨fun u ↦ (fieldPoint K).toPresheafFiber U.unop u F.obj s, by
            intro σ u; exact (fieldStalkAut_toPresheafFiber K σ F U.unop u s).symm⟩
          map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _) }
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
        Subtype.ext (funext fun u ↦ ConcreteCategory.congr_hom
          ((fieldPoint K).toPresheafFiber_w f.unop u F.obj) s)) }

/-- Every small étale abelian sheaf on `Spec K` is canonically isomorphic to the Galois sheaf of
its geometric stalk. -/
theorem isIso_sheafToGaloisSheafHom (F : EtSh K) : IsIso (sheafToGaloisSheafHom K F) := by
  have hY : IsSmoothDiscrete ℤ (fieldStalkTopRep K F) :=
    ofDiscreteModule_isSmoothDiscrete (R := ℤ) (G := AbsoluteGaloisGroup K) (FieldEtaleStalk K F)
  have : IsIso (galoisSheafStalkHom K (fieldStalkTopRep K F)) := isIso_galoisSheafStalkHom K _ hY
  have hcomp : ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).map
      (sheafToGaloisSheafHom K F) ≫ galoisSheafStalkHom K (fieldStalkTopRep K F) = 𝟙 _ :=
    (fieldPoint K).presheafFiber_hom_ext fun U u ↦
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ galoisSheafStalkHom K (fieldStalkTopRep K F))
          ((fieldPoint K).toPresheafFiber_naturality (sheafToGaloisSheafHom K F).hom U u)).trans
          ((Category.assoc _ _ _).trans ((congrArg ((sheafToGaloisSheafHom K F).hom.app (op U) ≫ ·)
            ((fieldPoint K).toPresheafFiber_presheafFiberDesc
              (P := (galoisSheaf K (fieldStalkTopRep K F)).obj) _ _ U u)).trans
              (Category.comp_id _).symm)))
  have : IsIso (((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).map
      (sheafToGaloisSheafHom K F) ≫ galoisSheafStalkHom K (fieldStalkTopRep K F)) :=
    hcomp.symm ▸ inferInstanceAs (IsIso (𝟙 _))
  exact isIso_of_isIso_fieldStalk K (sheafToGaloisSheafHom K F)
    (IsIso.of_isIso_comp_right _ (galoisSheafStalkHom K (fieldStalkTopRep K F)))

/-- Canonical isomorphism `F ≅ galoisSheaf K (fieldStalkTopRep K F)` on `(Spec K)_ét`. -/
@[expose] def sheafIsoGaloisSheaf (F : EtSh K) : F ≅ galoisSheaf K (fieldStalkTopRep K F) :=
  @asIso _ _ _ _ (sheafToGaloisSheafHom K F) (isIso_sheafToGaloisSheafHom K F)

private def zeroIsoAddEquiv {k : Type*} [Ring k] [TopologicalSpace k] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (Y : TopRep k G) :
    Y.ρ.invariants ≃+ continuousCohomology 0 Y :=
  (ContinuousCohomology.zeroIso Y).symm.toContinuousLinearEquiv.toAddEquiv

private def invAddEquivOfTerminal {k : Type*} [Ring k] [TopologicalSpace k] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (Y : TopRep k G) {α : Type u} (a₀ : α)
    (ha : ∀ a : α, a = a₀)
    (S : AddSubgroup (α → Y.V)) (hS : ∀ (s : S) (σ : G), Y.ρ σ (s.1 a₀) = s.1 a₀)
    (hconst : ∀ (y : Y.V), (∀ σ : G, Y.ρ σ y = y) → (fun _ : α ↦ y) ∈ S) :
    S ≃+ continuousCohomology 0 Y :=
  let e0Iso := zeroIsoAddEquiv Y
  { toFun := fun s ↦ e0Iso ⟨s.1 a₀, hS s⟩
    invFun := fun z ↦ ⟨fun _ ↦ (e0Iso.symm z).1, hconst (e0Iso.symm z).1 (e0Iso.symm z).2⟩
    left_inv := fun s ↦ Subtype.ext (funext fun v ↦ by
      change (e0Iso.symm (e0Iso ⟨s.1 a₀, hS s⟩)).1 = s.1 v
      rw [e0Iso.symm_apply_apply, ha v])
    right_inv := fun z ↦ by
      change e0Iso ⟨(e0Iso.symm z).1, _⟩ = z
      exact e0Iso.apply_symm_apply z
    map_add' := fun s t ↦ by
      change e0Iso ⟨s.1 a₀ + t.1 a₀, _⟩ = e0Iso ⟨s.1 a₀, hS s⟩ + e0Iso ⟨t.1 a₀, hS t⟩
      exact map_add e0Iso ⟨s.1 a₀, hS s⟩ ⟨t.1 a₀, hS t⟩ }

/-- Existence of the field étale-to-Galois cohomology comparison isomorphism
`H^n_{ét}(Spec K, galoisSheaf K Y) ≃+ H^n_{cont}(Gal(K^s / K), Y)`. -/
theorem exists_fieldEtaleCohomologyAddEquivContCohomology
    (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (hY : IsSmoothDiscrete ℤ Y) (n : ℕ) :
    Nonempty (Sheaf.H (galoisSheaf K Y) n ≃+ continuousCohomology n Y) := by
  let V := etaleId (specScheme K)
  let u₀ : (fieldPoint K).fiber.obj V :=
    Over.homMk (specHom (algebraMap K (SeparableClosure K))) (Category.comp_id _)
  have hu₀_eq (v : (fieldPoint K).fiber.obj V) : v = u₀ :=
    Over.OverMorphism.ext ((Category.comp_id v.left).symm.trans (Over.w v))
  cases n with
  | zero =>
    let e0 : Sheaf.H (galoisSheaf K Y) 0 ≃+ galoisSheafSections K Y V :=
      Sheaf.H.equiv₀ (galoisSheaf K Y) (isTerminalEtaleId (specScheme K))
    let hEq : galoisSheafSections K Y V ≃+ continuousCohomology 0 Y :=
      invAddEquivOfTerminal Y u₀ hu₀_eq (galoisSheafSubgroup K Y V)
        (fun s σ ↦ (s.2 σ u₀).symm.trans (congrArg s.1 (hu₀_eq _)))
        (fun y hy σ _ ↦ (hy σ).symm)
    exact ⟨e0.trans hEq⟩
  | succ m =>
    have _ : Mono (galoisResolutionAug K Y) := mono_galoisResolutionAug K Y
    have hAc := fun j k ↦ subsingleton_h'_succ_galoisResolution K Y hY V j k
    let eH' : Sheaf.H (galoisSheaf K Y) (m + 1) ≃+ (galoisSheaf K Y).H' (m + 1) V :=
      (Sheaf.cohomologyPresheafObjIsoH (galoisSheaf K Y) (m + 1)
        (isTerminalEtaleId (specScheme K))).symm.addCommGroupIsoToAddEquiv
    let toCoch {j : ℕ} (s : ((galoisResolution K Y).X j).obj.obj (op V)) :
        (TopRep.homogeneousCochains Y).X j :=
      ⟨s.1 u₀, fun σ ↦ (s.2 σ u₀).symm.trans (congrArg s.1 (hu₀_eq _))⟩
    let ofCoch {j : ℕ} (a : (TopRep.homogeneousCochains Y).X j) :
        ((galoisResolution K Y).X j).obj.obj (op V) :=
      ⟨fun _ ↦ a.1, fun σ _ ↦ (a.2 σ).symm⟩
    have hto_d (j : ℕ) (s : ((galoisResolution K Y).X j).obj.obj (op V)) :
        ((TopRep.homogeneousCochains Y).d j (j + 1)).hom (toCoch s) =
          toCoch ((((galoisResolution K Y).d j (j + 1)).hom.app (op V)).hom s) := Subtype.ext <| by
      refine (TopRep.homogeneousCochains.d_apply Y j (toCoch s)).trans ?_
      exact (congrArg (fun φ : (galoisResolution K Y).X j ⟶ (galoisResolution K Y).X (j + 1) ↦
        ((φ.hom.app (op V)).hom s).1 u₀) (galoisResolution_d K Y j)).symm
    have hof_d (j : ℕ) (a : (TopRep.homogeneousCochains Y).X j) :
        (((galoisResolution K Y).d j (j + 1)).hom.app (op V)).hom (ofCoch a) =
          ofCoch (((TopRep.homogeneousCochains Y).d j (j + 1)).hom a) :=
      Subtype.ext <| funext fun v ↦
        (congrArg (fun φ : (galoisResolution K Y).X j ⟶ (galoisResolution K Y).X (j + 1) ↦
          ((φ.hom.app (op V)).hom (ofCoch a)).1 v) (galoisResolution_d K Y j)).trans
          (TopRep.homogeneousCochains.d_apply Y j a).symm
    have hresClass_eq (s₁ s₂ : ((galoisResolution K Y).X (m + 1)).obj.obj (op V))
        (hs₁ : (((galoisResolution K Y).d (m + 1) (m + 1 + 1)).hom.app (op V)).hom s₁ = 0)
        (hs₂ : (((galoisResolution K Y).d (m + 1) (m + 1 + 1)).hom.app (op V)).hom s₂ = 0) :
        Sheaf.H'.resolutionClass (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
            (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) V s₁ hs₁ =
          Sheaf.H'.resolutionClass (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
            (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) V s₂ hs₂ ↔
        Y.cochainClass (m + 1) (toCoch s₁) (by rw [hto_d, hs₁]; rfl) =
          Y.cochainClass (m + 1) (toCoch s₂) (by rw [hto_d, hs₂]; rfl) := by
      rw [← sub_eq_zero, ← Sheaf.H'.resolutionClass_sub,
        Sheaf.H'.resolutionClass_succ_eq_zero_iff _ _ _ _ _ hAc,
        TopRep.cochainClass_eq_cochainClass_iff (j := m) rfl]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨toCoch t, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨ofCoch c, ?_⟩⟩
      · rw [hto_d, ht]; rfl
      · rw [hof_d, ← hc]; exact Subtype.ext (funext fun v ↦ by rw [hu₀_eq v]; rfl)
    have hlift (x : (galoisSheaf K Y).H' (m + 1) V) :=
      Sheaf.H'.resolutionClass_surjective (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
        (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) V hAc x
    choose sec hsec_d hsec_eq using hlift
    let toFun (x : (galoisSheaf K Y).H' (m + 1) V) : continuousCohomology (m + 1) Y :=
      Y.cochainClass (m + 1) (toCoch (sec x)) (by rw [hto_d, hsec_d x]; rfl)
    have htoFun_class (s : ((galoisResolution K Y).X (m + 1)).obj.obj (op V))
        (hs : (((galoisResolution K Y).d (m + 1) (m + 1 + 1)).hom.app (op V)).hom s = 0) :
        toFun (Sheaf.H'.resolutionClass (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
          (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) V s hs) =
        Y.cochainClass (m + 1) (toCoch s) (by rw [hto_d, hs]; rfl) :=
      (hresClass_eq _ s _ hs).mp (hsec_eq _)
    let fHom : (galoisSheaf K Y).H' (m + 1) V →+ continuousCohomology (m + 1) Y :=
      AddMonoidHom.mk' toFun fun x y ↦ by
        have hxy : x + y = Sheaf.H'.resolutionClass (galoisResolutionAug K Y)
            (galoisResolutionAug_comp_d K Y) (exact_galoisResolutionAug K Y hY)
            (exactAt_galoisResolution K Y hY) V (sec x + sec y)
            (by rw [map_add, hsec_d x, hsec_d y, add_zero]) :=
          (congrArg₂ (· + ·) (hsec_eq x).symm (hsec_eq y).symm).trans
            (Sheaf.H'.resolutionClass_add (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
              (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) V
              (sec x) (sec y) (hsec_d x) (hsec_d y)).symm
        rw [hxy, htoFun_class]
        exact TopRep.cochainClass_add (toCoch (sec x)) (toCoch (sec y)) _ _
    refine ⟨eH'.trans (AddEquiv.ofBijective fHom ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩)⟩
    · rw [← hsec_eq x, ← hsec_eq y]; exact (hresClass_eq _ _ _ _).mpr hxy
    · obtain ⟨a, ha, rfl⟩ := TopRep.exists_cochainClass_eq z
      have hof_z : (((galoisResolution K Y).d (m + 1) (m + 1 + 1)).hom.app (op V)).hom
          (ofCoch a) = 0 := by rw [hof_d, ha]; rfl
      refine ⟨Sheaf.H'.resolutionClass (galoisResolutionAug K Y) (galoisResolutionAug_comp_d K Y)
        (exact_galoisResolutionAug K Y hY) (exactAt_galoisResolution K Y hY) V (ofCoch a) hof_z,
        (htoFun_class (ofCoch a) hof_z).trans rfl⟩

/-- **Field Étale-to-Galois Cohomology Comparison** for a smooth `Gal(K^s / K)`-module `Y`:
`H^n_{ét}(Spec K, galoisSheaf K Y) ≃+ H^n_{cont}(Gal(K^s / K), Y)` in every degree `n : ℕ`. -/
@[expose] def fieldEtaleCohomologyAddEquivContCohomology
    (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (hY : IsSmoothDiscrete ℤ Y) (n : ℕ) :
    Sheaf.H (galoisSheaf K Y) n ≃+ continuousCohomology n Y :=
  Classical.choice (exists_fieldEtaleCohomologyAddEquivContCohomology K Y hY n)

/-- **Field Étale-to-Galois Cohomology Comparison** for any small étale abelian sheaf `F` on
`Spec K`: `H^n_{ét}(Spec K, F) ≃+ H^n_{cont}(Gal(K^s / K), F_{K^s})` for every `n : ℕ`. -/
@[expose] def fieldEtaleCohomologyAddEquiv (F : EtSh K) (n : ℕ) :
    Sheaf.H F n ≃+ continuousCohomology n (fieldStalkTopRep K F) :=
  ((Sheaf.functorH (specScheme K).smallEtaleTopology n).mapIso
    (sheafIsoGaloisSheaf K F)).addCommGroupIsoToAddEquiv.trans
    (fieldEtaleCohomologyAddEquivContCohomology K (fieldStalkTopRep K F)
      (ofDiscreteModule_isSmoothDiscrete (R := ℤ) (G := AbsoluteGaloisGroup K) _) n)

/-- Stalk evaluation map `(𝔾_{m, Spec K})_{K^s} ⟶ (K^s)ˣ`. -/
@[expose] def gmFieldStalkEval :
    ((fieldPoint K).sheafFiber (A := AddCommGrpCat.{u})).obj (gmEtaleSheaf (specScheme K)) ⟶
      AddCommGrpCat.of.{u} (UnitsCoeff K) :=
  (fieldPoint K).presheafFiberDesc (P := (gmEtaleSheaf (specScheme K)).obj)
    (fun U u ↦ AddCommGrpCat.ofHom
      (X := (gmEtaleSheaf (specScheme K)).obj.obj (op U)) (Y := AddCommGrpCat.of.{u} (UnitsCoeff K))
      (Units.map (u.left.appTop ≫
        (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom).hom.toMonoidHom).toAdditive)
    (fun {_ _} f u ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
      Additive.toMul.injective (Units.ext (by
        have htop : (u.left ≫ f.left).appTop = f.left.appTop ≫ u.left.appTop :=
          Scheme.Hom.comp_appTop u.left f.left
        change (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
            ((f.left.appTop ≫ u.left.appTop).hom s.toMul.1) =
          (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
            ((u.left ≫ f.left).appTop.hom s.toMul.1)
        rw [htop]))))

/-- Evaluation formula for `gmFieldStalkEval K` on a germ `(U, u, s)`. -/
lemma gmFieldStalkEval_apply (U : (specScheme K).Etale) (u : (fieldPoint K).fiber.obj U)
    (s : (gmEtaleSheaf (specScheme K)).obj.obj (op U)) :
    ((gmFieldStalkEval K).hom ((fieldPoint K).toPresheafFiber U u
      (gmEtaleSheaf (specScheme K)).obj s)).toMul.1 =
      (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom (u.left.appTop.hom s.toMul.1) := by
  let φ : ∀ (V : (specScheme K).Etale), (fieldPoint K).fiber.obj V →
      ((gmEtaleSheaf (specScheme K)).obj.obj (op V) ⟶ AddCommGrpCat.of.{u} (UnitsCoeff K)) :=
    fun V v ↦ AddCommGrpCat.ofHom (X := (gmEtaleSheaf (specScheme K)).obj.obj (op V))
      (Y := AddCommGrpCat.of.{u} (UnitsCoeff K))
      (Units.map (v.left.appTop ≫
        (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom).hom.toMonoidHom).toAdditive
  have h : (fieldPoint K).toPresheafFiber U u (gmEtaleSheaf (specScheme K)).obj ≫
      gmFieldStalkEval K = φ U u :=
    (fieldPoint K).toPresheafFiber_presheafFiberDesc (P := (gmEtaleSheaf (specScheme K)).obj)
      φ _ U u
  exact congrArg (fun z : UnitsCoeff K ↦ (z.toMul : SeparableClosure K))
    (ConcreteCategory.congr_hom h s)

/-- The geometric stalk `(𝔾_{m, Spec K})_{K^s}` is `Gal(K^s / K)`-equivariantly isomorphic to
`(K^s)ˣ`. -/
theorem bijective_and_smul_gmFieldStalkEval :
    Function.Bijective (gmFieldStalkEval K).hom ∧
      ∀ (σ : AbsoluteGaloisGroup K) (x : FieldEtaleStalk K (gmEtaleSheaf (specScheme K))),
        (gmFieldStalkEval K).hom (σ • x) = σ • (gmFieldStalkEval K).hom x := by
  let P := (gmEtaleSheaf (specScheme K)).obj
  refine ⟨⟨(injective_iff_map_eq_zero _).mpr fun germ hgerm ↦ ?_, fun x ↦ ?_⟩, fun σ m ↦ ?_⟩
  · obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective (P := P) germ
    have hs1 := (gmFieldStalkEval_apply K U u s).symm.trans
      (congrArg (fun x : UnitsCoeff K ↦ (x.toMul : SeparableClosure K)) hgerm)
    obtain ⟨L, _, _, _, _, het, fU, emb₀, hfui₀⟩ := exists_fieldChartFactor K U u
    let Ui₀ : (specScheme K).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap K L))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het))
    let ui₀ : (fieldPoint K).fiber.obj Ui₀ :=
      Over.homMk (specHom emb₀.toRingHom) ((specHom_comp _ _).trans (specHom_eq emb₀.commutes))
    have h1 : (fieldPoint K).fiber.map fU ui₀ = u := hfui₀
    have hzero : P.map fU.op s = 0 := Additive.toMul.injective (Units.ext (by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).hom).1
      apply emb₀.injective
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom emb₀.toRingHom))
        (fU.left.appTop.hom s.toMul.1)
      have h3' : specHom emb₀.toRingHom ≫ fU.left = u.left := congrArg Over.Hom.left h1
      have h3 : (specHom emb₀.toRingHom ≫ fU.left).appTop.hom s.toMul.1 =
          u.left.appTop.hom s.toMul.1 := congrArg (fun φ : _ ⟶ U.left ↦ φ.appTop.hom s.toMul.1) h3'
      have htop := ConcreteCategory.congr_hom
        (Scheme.Hom.comp_appTop (specHom emb₀.toRingHom) fU.left) s.toMul.1
      refine (hnat.symm.trans (congrArg (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
        (htop.symm.trans h3))).trans (hs1.trans ?_)
      change (1 : SeparableClosure K) = emb₀ ((Scheme.ΓSpecIso (.of L)).hom.hom 1)
      rw [map_one, map_one]))
    have hw := ConcreteCategory.congr_hom ((fieldPoint K).toPresheafFiber_w fU ui₀ P) s
    rw [ConcreteCategory.comp_apply, hzero, map_zero, h1] at hw; exact hw.symm
  · let E : IntermediateField K (SeparableClosure K) :=
      IntermediateField.adjoin K ({(x.toMul.1 : SeparableClosure K)} : Set (SeparableClosure K))
    have _ : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun _ hz ↦
      (Set.mem_singleton_iff.mp hz) ▸ Algebra.IsIntegral.isIntegral _
    have _ : Algebra.IsSeparable K E :=
      Algebra.isSeparable_tower_bot_of_isSeparable K E (SeparableClosure K)
    have _ : Algebra.Etale K E := fieldEtale_of_finSep K
    let UE : (specScheme K).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap K E))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance))
    let uE : (fieldPoint K).fiber.obj UE :=
      Over.homMk (specHom E.val.toRingHom) ((specHom_comp _ _).trans (specHom_eq E.val.commutes))
    let xE : Eˣ := Units.mk0 ⟨x.toMul.1, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
      (fun h0 ↦ x.toMul.ne_zero (congrArg Subtype.val h0))
    let sE : P.obj (op UE) :=
      Additive.ofMul (Units.map (Scheme.ΓSpecIso (.of E)).inv.hom.toMonoidHom xE)
    refine ⟨(fieldPoint K).toPresheafFiber UE uE P sE, Additive.toMul.injective (Units.ext
      ((gmFieldStalkEval_apply K UE uE sE).trans <| (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom E.val.toRingHom))
        ((Scheme.ΓSpecIso (.of E)).inv.hom xE.1)).trans
        (congrArg E.val (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of E)).inv_hom_id xE.1))))⟩
  · obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective (P := P) m
    change (gmFieldStalkEval K).hom ((fieldStalkAut K σ (gmEtaleSheaf (specScheme K))).hom _) =
      σ • (gmFieldStalkEval K).hom _
    rw [fieldStalkAut_toPresheafFiber]
    refine Additive.toMul.injective (Units.ext ((gmFieldStalkEval_apply K U _ s).trans ?_))
    have h1 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ.toAlgHom.toRingHom)
    change (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
      ((fieldSpecGalMap K σ ≫ u.left).appTop.hom s.toMul.1) = _
    rw [Scheme.Hom.comp_appTop]
    exact (ConcreteCategory.congr_hom h1 (u.left.appTop.hom s.toMul.1)).trans
      (congrArg σ (gmFieldStalkEval_apply K U u s).symm)
end FieldEtaleGalois

/-! ### Section 5: Closed Ground Witness and Sharpness -/

/-- Closed ground witness on `Spec ℚ`: `μ_2` is isomorphic to the Galois sheaf of its stalk, and
its degree-zero small étale cohomology is nontrivial (containing `±1`). -/
theorem groundWitness_fieldEtaleGalois_rat :
    IsIso (sheafToGaloisSheafHom ℚ (muEtaleSheaf (specScheme ℚ) 2)) ∧
      Nontrivial (Sheaf.H (muEtaleSheaf (specScheme ℚ) 2) 0) := by
  refine ⟨isIso_sheafToGaloisSheafHom ℚ (muEtaleSheaf (specScheme ℚ) 2), ?_⟩
  let e := h0MuSpecEquiv ℚ 2
  refine ⟨⟨e.symm (Additive.ofMul ⟨(-1 : ℚˣ), (mem_rootsOfUnity 2 _).mpr (by ext; norm_num)⟩),
    e.symm 0, fun h ↦ ?_⟩⟩
  have h1 : (-1 : ℚ) = 1 :=
    congrArg (fun z : Additive (rootsOfUnity 2 ℚ) ↦ (z.toMul.1 : ℚ)) (e.symm.injective h)
  norm_num at h1
end
end PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
