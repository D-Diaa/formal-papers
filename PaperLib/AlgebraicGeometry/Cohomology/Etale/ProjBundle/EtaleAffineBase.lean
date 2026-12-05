/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.Topology.Algebra.OpenSubgroup
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import TauCeti.Algebra.Category.Grp.IsSheafFor
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
/-! # Skyscraper Acyclicity, Galois–Étale Comparison, and Cartan Čech Criterion
Foundations on `Scheme.smallEtaleTopology` (standard Lean axioms): skyscraper acyclicity,
Galois–étale comparison on `Spec K`, and Cartan's Čech criterion for `ℤ`-skyscraper sums. -/
public noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
/-- An `AddCommGrpCat.{u}`-valued presheaf is a sheaf when its underlying `Type u` presheaf is. -/
theorem isSheaf_addCommGrpCat_of_isSheaf_forget {C : Type*} [Category.{u} C]
    {J : GrothendieckTopology C} (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (hP : Presheaf.IsSheaf J (P ⋙ forget AddCommGrpCat.{u})) : Presheaf.IsSheaf J P :=
  fun E _ S hS ↦ (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff S.arrows P).mp
    ((isSheaf_iff_isSheaf_of_type J _).mp hP S hS) (op E)

/-- Transport of sheaf cohomology along a sheaf isomorphism `e : F ≅ G`. -/
@[expose] def sheafHMapAddEquiv {C : Type*} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {F G : Sheaf J AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) : F.H.{u} q ≃+ G.H.{u} q where
  toFun := Sheaf.H.map e.hom q; invFun := Sheaf.H.map e.inv q; map_add' := map_add _
  left_inv _ := by rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv _ := by rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]

private abbrev specHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

private lemma specHom_comp_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (heq : ∀ x, g (f x) = h x) :
    specHom g ≫ specHom f = specHom h :=
  (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext heq)))

private lemma abExt {A B : AddCommGrpCat.{u}} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)

private def piIso {ι : Type u} (G : ι → AddCommGrpCat.{u}) :=
  (AddCommGrpCat.HasLimit.productLimitCone G).isLimit.conePointUniqueUpToIso (limit.isLimit _)

private lemma piIso_inv_apply {ι : Type u} (G : ι → AddCommGrpCat.{u}) (x) (i : ι) :
    (piIso G).inv x i = Pi.π G i x := ConcreteCategory.congr_hom
  ((AddCommGrpCat.HasLimit.productLimitCone G).isLimit.conePointUniqueUpToIso_inv_comp
    (limit.isLimit _) ⟨i⟩) x

private lemma pi_ext {ι : Type u} {G : ι → AddCommGrpCat.{u}} {x y : (∏ᶜ G : AddCommGrpCat.{u})}
    (h : ∀ i, Pi.π G i x = Pi.π G i y) : x = y :=
  (ConcreteCategory.bijective_of_isIso (piIso G).inv).1 <|
    funext fun i ↦ (piIso_inv_apply G x i).trans <| (h i).trans (piIso_inv_apply G y i).symm

private lemma piIso_hom_π {ι : Type u} (G : ι → AddCommGrpCat.{u}) (f : ∀ i, G i) (i : ι) :
    Pi.π G i ((piIso G).hom f) = f i := ConcreteCategory.congr_hom
  ((AddCommGrpCat.HasLimit.productLimitCone G).isLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) ⟨i⟩) f

private lemma piIso_inv_map' {α β : Type u} {F : α → AddCommGrpCat.{u}} {G : β → AddCommGrpCat.{u}}
    (p : β → α) (q : ∀ b, F (p b) ⟶ G b) (x) (b : β) :
    (piIso G).inv (Limits.Pi.map' p q x) b = q b ((piIso F).inv x (p b)) := by
  rw [piIso_inv_apply, ← ConcreteCategory.comp_apply (Limits.Pi.map' p q) (Pi.π G b) x,
    Limits.Pi.map'_comp_π p q b, ConcreteCategory.comp_apply, piIso_inv_apply]

private lemma exists_type_pullback {C : Type*} [Category.{u} C] [HasPullbacks C] (F : C ⥤ Type u)
    [PreservesLimitsOfShape WalkingCospan F] {U V₁ V₂ : C} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U)
    {v₁ : F.obj V₁} {v₂ : F.obj V₂} (h : F.map f₁ v₁ = F.map f₂ v₂) :
    ∃ p : F.obj (pullback f₁ f₂), F.map (pullback.fst f₁ f₂) p = v₁ ∧
      F.map (pullback.snd f₁ f₂) p = v₂ :=
  let hpb := (IsPullback.of_hasPullback f₁ f₂).map F; let ch := @ConcreteCategory.congr_hom
  ⟨(hpb.isoPullback ≪≫ Types.pullbackIsoPullback _ _).inv ⟨⟨v₁, v₂⟩, h⟩,
    (ch hpb.isoPullback_inv_fst _).trans (ch (Types.pullbackIsoPullback_inv_fst _ _) _),
    (ch hpb.isoPullback_inv_snd _).trans (ch (Types.pullbackIsoPullback_inv_snd _ _) _)⟩

/-! ### 1. Skyscraper Acyclicity -/

/-- Any skyscraper sheaf at a point of a site has vanishing higher cohomology over every object. -/
theorem subsingleton_H'_succ_skyscraper {C : Type*} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] (Φ : J.Point.{u})
    (M : AddCommGrpCat.{u}) (q : ℕ) (V : C) :
    Subsingleton ((Φ.skyscraperSheaf M).H' (q + 1) V) := by
  let F := Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{u})
  have hEx {S : ShortComplex AddCommGrpCat.{u}} (hS : S.ShortExact) :
      (S.map F).ShortExact ∧ ∀ W : C, Function.Surjective ((F.map S.g).hom.app (op W)) := by
    have hg := (AddCommGrpCat.epi_iff_surjective S.g).mp hS.epi_g
    have hsurj (W : C) : Function.Surjective ((F.map S.g).hom.app (op W)) := fun y ↦
      let y' : (∏ᶜ fun _ : Φ.fiber.obj W ↦ S.X₃ : AddCommGrpCat.{u}) := y
      ⟨(piIso (fun _ : Φ.fiber.obj W ↦ S.X₂)).hom fun i ↦ (hg ((piIso _).inv y' i)).choose,
        pi_ext fun i ↦ by
          change Pi.π (fun _ : Φ.fiber.obj W ↦ S.X₃) i
            (Limits.Pi.map (fun _ : Φ.fiber.obj W ↦ S.g) ((piIso _).hom _)) =
            Pi.π (fun _ : Φ.fiber.obj W ↦ S.X₃) i y'
          rw [← ConcreteCategory.comp_apply (Limits.Pi.map _) (Pi.π _ i), Limits.Pi.map_π,
            ConcreteCategory.comp_apply, piIso_hom_π, ← piIso_inv_apply]; exact (hg _).choose_spec⟩
    have : Epi (F.map S.g).hom := have : ∀ W : Cᵒᵖ, Epi ((F.map S.g).hom.app W) :=
      fun _ ↦ (AddCommGrpCat.epi_iff_surjective _).mpr (hsurj _); NatTrans.epi_of_epi_app _
    let c := (sheafificationAdjunction J AddCommGrpCat.{u}).counit
    have : Epi (c.app (F.obj S.X₂) ≫ F.map S.g) := (c.naturality (F.map S.g)) ▸
      epi_comp ((presheafToSheaf J AddCommGrpCat.{u}).map (F.map S.g).hom) _
    exact ⟨ShortComplex.ShortExact.mk' (hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f
      inferInstance) (have := hS.mono_f; F.map_mono S.f)
      (epi_of_epi (c.app (F.obj S.X₂)) (F.map S.g)), hsurj⟩
  induction q generalizing M with
  | zero | succ q ih =>
    let P := (EnoughInjectives.presentation M).some
    have : Injective (P.shortComplex.map F).X₂ :=
      Injective.injective_of_adjoint (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u})) _
    have hInj (k : ℕ) : Subsingleton ((P.shortComplex.map F).X₂.H' (k + 1) V) := by
      rw [TauCeti.CategoryTheory.sheafH'_eq]; exact Abelian.Ext.subsingleton_of_injective _ _ _
    obtain ⟨hT, hsurj⟩ := hEx P.shortExact_shortComplex
    first | exact Sheaf.H'.subsingleton_X₁_one hT V (hsurj V) (hInj 0)
          | exact Sheaf.H'.subsingleton_X₁ hT V (q + 1) (ih _) (hInj (q + 1))
/-! ### 2. Galois–Étale Cohomology Comparison for Fields -/
section FieldGaloisComparison
open TauCeti TauCeti.ContCohomology
variable (K : Type u) [Field K]
private abbrev GK := AbsoluteGaloisGroup K

private abbrev Ks := SeparableClosure K

/-- Geometric point `Spec Kˢ ⟶ Spec K` of `(Spec K).smallEtaleTopology`. -/
@[expose] def specSepClosurePt : (Spec (.of K)).smallEtaleTopology.Point.{u} :=
  Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))))

/-- Defining equation for `specSepClosurePt`. -/
@[simp] theorem specSepClosurePt_eq : specSepClosurePt K =
    Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) :=
  rfl

private abbrev ΦK := specSepClosurePt K

private lemma isConservative_sepClosurePt :
    (ObjectProperty.ofObj fun _ : Unit ↦ (ΦK K)).IsConservativeFamilyOfPoints :=
  Scheme.isConservative_pointSmallEtale _ <| Set.eq_univ_of_forall fun _ ↦
    Set.mem_iUnion.mpr ⟨(), default, Subsingleton.elim _ _⟩

private def sepPtLeft {U : (Spec (.of K)).Etale} (u : (ΦK K).fiber.obj U) := u.left

private lemma sepPtLeft_w {U : (Spec (.of K)).Etale} (u : (ΦK K).fiber.obj U) :
    sepPtLeft K u ≫ U.hom = specHom (algebraMap K (Ks K)) := Over.w u

private lemma sepPt_ext {U : (Spec (.of K)).Etale} {u v : (ΦK K).fiber.obj U}
    (h : sepPtLeft K u = sepPtLeft K v) : u = v := Over.OverMorphism.ext h

private def sepPtMk {U : (Spec (.of K)).Etale} (f : Spec (.of (Ks K)) ⟶ U.left)
    (hf : f ≫ U.hom = specHom (algebraMap K (Ks K))) : (ΦK K).fiber.obj U :=
  Over.homMk (U := Over.mk (specHom (algebraMap K (Ks K))))
    (V := (Scheme.Etale.forget _).obj U) f hf

private def galoisFiberAction {U : (Spec (.of K)).Etale} (g : GK K) (u : (ΦK K).fiber.obj U) :
    (ΦK K).fiber.obj U := sepPtMk K (specHom g.toRingHom ≫ sepPtLeft K u) <|
  (Category.assoc _ (sepPtLeft K u) _).trans <|
    (congrArg (_ ≫ ·) (sepPtLeft_w K u)).trans (specHom_comp_eq g.commutes)

private lemma galoisFiberAction_one {U : (Spec (.of K)).Etale} (u : (ΦK K).fiber.obj U) :
    galoisFiberAction K 1 u = u :=
  sepPt_ext K ((congrArg (· ≫ sepPtLeft K u) (Spec.map_id (.of (Ks K)))).trans (Category.id_comp _))

private lemma galoisFiberAction_mul {U : (Spec (.of K)).Etale} (g₁ g₂ : GK K)
    (u : (ΦK K).fiber.obj U) :
    galoisFiberAction K (g₁ * g₂) u = galoisFiberAction K g₁ (galoisFiberAction K g₂ u) :=
  sepPt_ext K <| (congrArg (· ≫ sepPtLeft K u) (Spec.map_comp (CommRingCat.ofHom g₂.toRingHom)
    (CommRingCat.ofHom g₁.toRingHom))).trans (Category.assoc ..)

private lemma galoisFiberAction_map {U V : (Spec (.of K)).Etale} (f : V ⟶ U) (g : GK K) (v) :
    (ΦK K).fiber.map f (galoisFiberAction K g v) = galoisFiberAction K g ((ΦK K).fiber.map f v) :=
  sepPt_ext K (Category.assoc ..)

private def galoisSections (M : Type u) [AddCommGroup M] [DistribMulAction (GK K) M]
    (U : (Spec (.of K)).Etale) : AddSubgroup ((ΦK K).fiber.obj U → M) where
  carrier := { f | ∀ g u, f (galoisFiberAction K g u) = g • f u }
  zero_mem' _ _ := (smul_zero _).symm
  add_mem' ha hb g u := (congrArg₂ (· + ·) (ha g u) (hb g u)).trans (smul_add g _ _).symm
  neg_mem' ha g u := (congrArg Neg.neg (ha g u)).trans (smul_neg g _).symm

private def galoisPresheaf (M : Type u) [AddCommGroup M] [DistribMulAction (GK K) M] :
    (Spec (.of K)).Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (galoisSections K M U.unop)
  map {_ _} h := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun s ↦
    ⟨fun v ↦ s.1 ((ΦK K).fiber.map h.unop v), fun g _ ↦
      (congrArg s.1 (galoisFiberAction_map K h.unop g _)).trans (s.2 g _)⟩) fun _ _ ↦ rfl)
  map_id _ := abExt fun _ ↦ Subtype.ext rfl; map_comp _ _ := abExt fun _ ↦ Subtype.ext rfl

private theorem isSheaf_galoisPresheaf (M : Type u) [AddCommGroup M] [DistribMulAction (GK K) M] :
    Presheaf.IsSheaf (Spec (.of K)).smallEtaleTopology (galoisPresheaf K M) :=
  isSheaf_addCommGrpCat_of_isSheaf_forget _ <| (isSheaf_iff_isSheaf_of_type _ _).mpr fun {U} R hR
      x hx ↦ by
    choose V₀ f₀ hRf₀ v₀ hv₀ using (ΦK K).jointly_surjective R hR
    let tF (u) := (x (f₀ u) (hRf₀ u)).1 (v₀ u)
    have ht (V) (f : V ⟶ U) (hf : R f) (v) : tF ((ΦK K).fiber.map f v) = (x f hf).1 v := by
      obtain ⟨p, hp₁, hp₂⟩ := exists_type_pullback (ΦK K).fiber (f₀ _) f (hv₀ _)
      have h1 := congrArg (fun s : galoisSections K M _ ↦ s.1 p)
        (hx (pullback.fst _ f) (pullback.snd _ f) (hRf₀ _) hf pullback.condition)
      change (x _ _).1 _ = (x f hf).1 _ at h1
      dsimp only [Quiver.Hom.unop_op] at h1; rw [hp₁, hp₂] at h1; exact h1
    refine ⟨⟨tF, fun g u ↦ ?_⟩, fun V f hf ↦ Subtype.ext (funext (ht V f hf)),
      fun t ht' ↦ Subtype.ext <| funext fun u ↦ ?_⟩
    · rw [← hv₀ u, ← galoisFiberAction_map, ht _ _ (hRf₀ u), ht _ _ (hRf₀ u), (x (f₀ u) (hRf₀ u)).2]
    · have h1 := congrArg (fun s : galoisSections K M _ ↦ s.1 (v₀ u)) (ht' (f₀ u) (hRf₀ u))
      change (t : galoisSections K M U).1 _ = tF u at h1
      dsimp only [Quiver.Hom.unop_op] at h1; rwa [hv₀ u] at h1

/-- `galoisSheaf K M` on `(Spec K).smallEtaleTopology` for a discrete `G_K`-module `M`. -/
def galoisSheaf (M : Type u) [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨galoisPresheaf K M, isSheaf_galoisPresheaf K M⟩

/-- Functoriality of `galoisSheaf K` on `G_K`-equivariant additive homomorphisms. -/
def galoisSheafMap {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [DistribMulAction (AbsoluteGaloisGroup K) N]
    (φ : M →+ N) (hφ : ∀ (g : AbsoluteGaloisGroup K) (m : M), φ (g • m) = g • φ m) :
    galoisSheaf K M ⟶ galoisSheaf K N :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun (s : galoisSections K M U.unop) ↦
       ⟨fun u ↦ φ (s.1 u), fun g u ↦ (congrArg φ (s.2 g u)).trans (hφ g _)⟩)
       fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add φ _ _)), naturality := fun _ _ _ ↦ rfl }⟩

/-- `galoisSheafMap` preserves the identity homomorphism. -/
@[simp] lemma galoisSheafMap_id (M : Type u) [AddCommGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] :
    galoisSheafMap K (AddMonoidHom.id M) (fun _ _ ↦ rfl) = 𝟙 (galoisSheaf K M) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ abExt fun _ ↦ Subtype.ext rfl

/-- `galoisSheafMap` preserves composition of `G_K`-equivariant homomorphisms. -/
lemma galoisSheafMap_comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [DistribMulAction (AbsoluteGaloisGroup K) A] [DistribMulAction (AbsoluteGaloisGroup K) B]
    [DistribMulAction (AbsoluteGaloisGroup K) C]
    {φ : A →+ B} (hφ : ∀ (g : AbsoluteGaloisGroup K) (a : A), φ (g • a) = g • φ a)
    {ψ : B →+ C} (hψ : ∀ (g : AbsoluteGaloisGroup K) (b : B), ψ (g • b) = g • ψ b) :
    galoisSheafMap K φ hφ ≫ galoisSheafMap K ψ hψ =
      galoisSheafMap K (ψ.comp φ) (fun g a ↦ (congrArg ψ (hφ g a)).trans (hψ g _)) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ abExt fun _ ↦ Subtype.ext rfl

private abbrev interFieldEtale (L : IntermediateField K (Ks K)) [FiniteDimensional K L] :
    (Spec (.of K)).Etale :=
  have : Algebra.Etale K L := ⟨(Algebra.FormallyEtale.iff_isSeparable K L).mpr inferInstance,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  @Scheme.Etale.mk _ _ (specHom (algebraMap K L))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr ‹_›))

private def interFieldFiberPt (L : IntermediateField K (Ks K)) [FiniteDimensional K L] :
    (ΦK K).fiber.obj (interFieldEtale K L) :=
  sepPtMk K (specHom L.val.toRingHom) (Spec.map_comp _ _).symm

private lemma galoisFiber_transitive (L : IntermediateField K (Ks K)) [FiniteDimensional K L]
    (v' : (ΦK K).fiber.obj (interFieldEtale K L)) :
    ∃ g : (GK K), galoisFiberAction K g (interFieldFiberPt K L) = v' :=
  let vL := sepPtLeft K v'; let g' := (Scheme.Spec.preimage vL).unop
  let φ : L →ₐ[K] (Ks K) := { toRingHom := g'.hom, commutes' := fun r ↦ RingHom.congr_fun (congrArg
    CommRingCat.Hom.hom (Spec.map_injective <| (Spec.map_comp _ _).trans <|
      (congrArg (· ≫ _) (Scheme.Spec.map_preimage vL)).trans (sepPtLeft_w K v'))) r }
  ⟨AlgEquiv.ofBijective (φ.liftNormal (Ks K)) (AlgHom.normal_bijective K _ _ _), sepPt_ext K <| by
    change Spec.map _ ≫ Spec.map _ = vL; rw [← Scheme.Spec.map_preimage vL, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      φ.liftNormal_commutes (Ks K) x))⟩

private lemma exists_field_factor_of_etale {U : (Spec (.of K)).Etale} (u : (ΦK K).fiber.obj U) :
    ∃ (L : IntermediateField K (Ks K)) (_ : FiniteDimensional K L)
      (m : interFieldEtale K L ⟶ U), (ΦK K).fiber.map m (interFieldFiberPt K L) = u := by
  classical
  let uL : Spec (.of (Ks K)) ⟶ U.left := sepPtLeft K u
  let pt₀ : Spec (.of (Ks K)) := ⟨⊥, inferInstance⟩
  obtain ⟨B, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := uL pt₀)
    (U := ⊤) (Set.mem_univ _)
  let uB := IsOpenImmersion.lift j uL fun _ ⟨a, h⟩ ↦ h ▸ Subsingleton.elim a pt₀ ▸ hj
  have huB : uB ≫ j = uL := IsOpenImmersion.lift_fac j uL _
  have : Etale U.hom := U.prop; have het : Etale (j ≫ U.hom) := inferInstance
  let fB := (Scheme.Spec.preimage (j ≫ U.hom)).unop; have hfB : Spec.map fB = j ≫ U.hom :=
    Scheme.Spec.map_preimage _
  let _ : Algebra K B := fB.hom.toAlgebra; have : Algebra.Etale K B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (hfB.symm ▸ het))
  have : Module.Finite K B := Algebra.FormallyUnramified.finite_of_free K B
  let gB := (Scheme.Spec.preimage uB).unop
  have hgB : Spec.map gB = uB := Scheme.Spec.map_preimage _
  have heq : Spec.map (fB ≫ gB) = specHom (algebraMap K (Ks K)) := by
    rw [Spec.map_comp, hgB, hfB, ← Category.assoc, huB]; exact sepPtLeft_w K u
  let evB : B →ₐ[K] Ks K :=
    { toRingHom := gB.hom, commutes' := fun x ↦
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective heq)) x }
  have : Module.Finite K evB.range :=
    Module.Finite.of_surjective evB.rangeRestrict.toLinearMap evB.rangeRestrict_surjective
  have hF := (Algebra.IsIntegral.isField_iff_isField (algebraMap K evB.range).injective).mp
    (Field.toIsField K)
  let F : IntermediateField K (Ks K) := { evB.range with inv_mem' := fun x hx ↦
    if hx0 : x = 0 then (by rw [hx0, inv_zero]; exact evB.range.zero_mem) else
      let ⟨y, hy⟩ := hF.mul_inv_cancel (a := ⟨x, hx⟩) (mt (congrArg Subtype.val) hx0)
      (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)).symm ▸ y.2 }
  let p : B →ₐ[K] F := evB.codRestrict F.toSubalgebra fun b ↦ ⟨b, rfl⟩
  let m : interFieldEtale K F ⟶ U := (Scheme.Etale.forgetFullyFaithful _).preimage <| Over.homMk
    (U := (Scheme.Etale.forget _).obj (interFieldEtale K F)) (V := (Scheme.Etale.forget _).obj U)
    (specHom p.toRingHom ≫ j) ((Category.assoc (specHom p.toRingHom) j U.hom).trans <|
      (congrArg (specHom p.toRingHom ≫ ·) hfB.symm).trans (specHom_comp_eq p.commutes))
  refine ⟨F, ‹Module.Finite K evB.range›, m, sepPt_ext K ?_⟩
  change sepPtLeft K (interFieldFiberPt K F) ≫ m.left = uL
  rw [show m.left = specHom p.toRingHom ≫ j from congrArg Over.Hom.left
    ((Scheme.Etale.forgetFullyFaithful _).map_preimage _)]
  exact (Category.assoc (sepPtLeft K (interFieldFiberPt K F)) (specHom p.toRingHom) j).symm.trans <|
    (congrArg (· ≫ j) ((specHom_comp_eq fun _ ↦ rfl).trans hgB)).trans huB

private lemma isOpen_stabilizer_galoisFiberAction {U : (Spec (.of K)).Etale}
    (u : (ΦK K).fiber.obj U) : IsOpen { g : (GK K) | galoisFiberAction K g u = u } := by
  obtain ⟨L, _, m, hmv⟩ := exists_field_factor_of_etale K u
  have hsub : (L.fixingSubgroup : Set (GK K)) ⊆ { g | galoisFiberAction K g u = u } := fun g hg ↦ by
    rw [Set.mem_ofPred_eq, ← hmv, ← galoisFiberAction_map]
    exact congrArg _ (sepPt_ext K (specHom_comp_eq fun x ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x.1 x.2))
  exact isOpen_iff_mem_nhds.mpr fun g hg ↦ Filter.mem_of_superset ((isOpenMap_mul_left g _
    ((InfiniteGalois.isOpen_iff_finite L).mpr ‹_›)).mem_nhds ⟨1, Subgroup.one_mem _, mul_one g⟩)
    fun _ ⟨_, hh, heq⟩ ↦ by rw [← heq, Set.mem_ofPred_eq, galoisFiberAction_mul, hsub hh, hg]

private def galoisSheafStalkEv (M : Type u) [AddCommGroup M] [DistribMulAction (GK K) M] :
    ((ΦK K).sheafFiber (A := AddCommGrpCat.{u})).obj (galoisSheaf K M) ⟶ AddCommGrpCat.of M :=
  (ΦK K).presheafFiberDesc (P := (galoisSheaf K M).obj) (fun U u ↦ AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun (s : galoisSections K M U) ↦ s.1 u) fun _ _ ↦ rfl))
    (fun _ _ _ _ ↦ abExt fun _ ↦ rfl)

private lemma galoisSheafStalkEv_toPresheafFiber {M : Type u} [AddCommGroup M]
    [DistribMulAction (GK K) M] (U : (Spec (.of K)).Etale) (u : (ΦK K).fiber.obj U) (s) :
    galoisSheafStalkEv K M ((ΦK K).toPresheafFiber U u (galoisSheaf K M).obj s) = s.1 u :=
  (ConcreteCategory.comp_apply ((ΦK K).toPresheafFiber U u (galoisSheaf K M).obj)
    (galoisSheafStalkEv K M) s).symm.trans <| ConcreteCategory.congr_hom
      ((ΦK K).toPresheafFiber_presheafFiberDesc (P := (galoisSheaf K M).obj) _ _ U u) s

/-- The stalk of `galoisSheaf K M` at `Spec Kˢ ⟶ Spec K` is canonically isomorphic to `M`. -/
def galoisSheafStalkAddEquiv (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M] :
    ((specSepClosurePt K).sheafFiber (A := AddCommGrpCat.{u})).obj (galoisSheaf K M) ≃+ M := by
  have hev := fun U u s ↦ galoisSheafStalkEv_toPresheafFiber K (M := M) U u s
  refine AddEquiv.ofBijective (galoisSheafStalkEv K M).hom
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨p, s, rfl⟩ := Concrete.colimit_exists_rep
      ((Functor.Elements.π (ΦK K).fiber).op ⋙ (galoisSheaf K M).obj) z
    let s' : galoisSections K M p.unop.1 := s
    change galoisSheafStalkEv K M ((ΦK K).toPresheafFiber _ _ (galoisSheaf K M).obj s') = 0 at hz
    change (ΦK K).toPresheafFiber p.unop.1 p.unop.2 (galoisSheaf K M).obj s' = 0
    obtain ⟨L, _, m, hmv⟩ := exists_field_factor_of_etale K p.unop.2
    have hzero : (galoisSheaf K M).obj.map m.op s' = 0 := Subtype.ext <| funext fun v' ↦ by
      obtain ⟨g, hgv⟩ := galoisFiber_transitive K L v'; change s'.1 ((ΦK K).fiber.map m v') = 0
      rw [← hgv, galoisFiberAction_map, s'.2, hmv, (hev _ _ s').symm.trans hz, smul_zero]
    rw [← hmv, ← ConcreteCategory.congr_hom ((ΦK K).toPresheafFiber_w m (interFieldFiberPt K L)
      (galoisSheaf K M).obj) s', ConcreteCategory.comp_apply, hzero, map_zero]
  · let H := MulAction.stabilizer (GK K) m
    have hHo : IsOpen (H : Set (GK K)) := (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) m
    have hHc : IsClosed (H : Set (GK K)) := (⟨H, hHo⟩ : OpenSubgroup _).isClosed
    let L := IntermediateField.fixedField H
    have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp <|
      (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩).symm ▸ hHo
    let V := interFieldEtale K L; let v₀ := interFieldFiberPt K L
    have htr := galoisFiber_transitive K L
    have hst (g₁ g₂ : GK K) (h : galoisFiberAction K g₁ v₀ = galoisFiberAction K g₂ v₀) :
        g₁ • m = g₂ • m := by
      have hL : Spec.map (CommRingCat.ofHom (g₁.toRingHom.comp L.val.toRingHom)) =
          Spec.map (CommRingCat.ofHom (g₂.toRingHom.comp L.val.toRingHom)) :=
        (Spec.map_comp ..).trans <| (congrArg (sepPtLeft K) h).trans (Spec.map_comp ..).symm
      have hact : (g₂⁻¹ * g₁) • m = m := (MulAction.mem_stabilizer_iff ..).mp <| by
        change g₂⁻¹ * g₁ ∈ (⟨H, hHc⟩ : ClosedSubgroup (GK K)).toSubgroup
        rw [← InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦
          (congrArg g₂.symm (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
            (Spec.map_injective hL)) ⟨x, hx⟩)).trans (g₂.symm_apply_apply x)
      rwa [mul_smul, inv_smul_eq_iff] at hact
    let s : galoisSections K M V := ⟨fun v ↦ (htr v).choose • m, fun g v ↦
      (hst _ (g * (htr v).choose) <| (htr _).choose_spec.trans <|
        (congrArg (galoisFiberAction K g) (htr v).choose_spec.symm).trans
          (galoisFiberAction_mul K g _ v₀).symm).trans (mul_smul g _ m)⟩
    exact ⟨(ΦK K).toPresheafFiber V v₀ (galoisSheaf K M).obj s, (hev V v₀ s).trans <|
      (hst _ 1 ((htr v₀).choose_spec.trans (galoisFiberAction_one K v₀).symm)).trans (one_smul _ m)⟩

private lemma galoisSheafStalk_map {M : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (GK K) M] [ContinuousSMul (GK K) M]
    {F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}} (α : F ⟶ galoisSheaf K M)
    (U : (Spec (.of K)).Etale) (u : (ΦK K).fiber.obj U) (s : F.obj.obj (op U)) :
    galoisSheafStalkAddEquiv K M (((ΦK K).sheafFiber (A := AddCommGrpCat.{u})).map α
      ((ΦK K).toPresheafFiber U u F.obj s)) = (α.hom.app (op U) s).1 u :=
  (congrArg (galoisSheafStalkAddEquiv K M) (ConcreteCategory.congr_hom
    ((ΦK K).toPresheafFiber_naturality α.hom U u) s)).trans (galoisSheafStalkEv_toPresheafFiber ..)

/-- Composition of `galoisSheafMap` morphisms vanishes when underlying maps compose to `0`. -/
lemma galoisSheafMap_comp_eq_zero {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [DistribMulAction (AbsoluteGaloisGroup K) A]
    [DistribMulAction (AbsoluteGaloisGroup K) B] [DistribMulAction (AbsoluteGaloisGroup K) C]
    {φ : A →+ B} (hφ : ∀ (g : AbsoluteGaloisGroup K) (a : A), φ (g • a) = g • φ a)
    {ψ : B →+ C} (hψ : ∀ (g : AbsoluteGaloisGroup K) (b : B), ψ (g • b) = g • ψ b)
    (h0 : ∀ a, ψ (φ a) = 0) : galoisSheafMap K φ hφ ≫ galoisSheafMap K ψ hψ = 0 :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ abExt fun (s : galoisSections K A _) ↦
    Subtype.ext <| funext fun u ↦ h0 (s.1 u)

/-- `galoisSheaf K` sends every `DiscreteShortExact` sequence to a short exact sheaf sequence. -/
theorem shortExact_galoisSheaf {A B C : Type u} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction (AbsoluteGaloisGroup K) A]
    [ContinuousSMul (AbsoluteGaloisGroup K) A] [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [DistribMulAction (AbsoluteGaloisGroup K) B]
    [ContinuousSMul (AbsoluteGaloisGroup K) B] [AddCommGroup C] [TopologicalSpace C]
    [DiscreteTopology C] [DistribMulAction (AbsoluteGaloisGroup K) C]
    [ContinuousSMul (AbsoluteGaloisGroup K) C]
    (S : DiscreteShortExact (AbsoluteGaloisGroup K) A B C) :
    (ShortComplex.mk (galoisSheafMap K S.incl S.incl_equivariant)
      (galoisSheafMap K S.proj S.proj_equivariant)
      (galoisSheafMap_comp_eq_zero K _ _ S.proj_incl)).ShortExact := by
  rw [((isConservative_sepClosurePt K).jointlyReflectIsomorphisms AddCommGrpCat.{u}).shortExact_iff]
  rintro ⟨_, ⟨⟩⟩
  have hMap {X Y : Type u} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
      [DistribMulAction (GK K) X] [ContinuousSMul (GK K) X] [AddCommGroup Y] [TopologicalSpace Y]
      [DiscreteTopology Y] [DistribMulAction (GK K) Y] [ContinuousSMul (GK K) Y] (φ : X →+ Y)
      (hφ : ∀ g x, φ (g • x) = g • φ x) (z) : galoisSheafStalkAddEquiv K Y
        (((ΦK K).sheafFiber (A := AddCommGrpCat.{u})).map (galoisSheafMap K φ hφ) z) =
      φ (galoisSheafStalkAddEquiv K X z) :=
    let ⟨p, s, hp⟩ := Concrete.colimit_exists_rep
      ((Functor.Elements.π (ΦK K).fiber).op ⋙ (galoisSheaf K X).obj) z
    hp ▸ (galoisSheafStalk_map K (galoisSheafMap K φ hφ) p.unop.1 p.unop.2 s).trans
      (congrArg φ (galoisSheafStalkEv_toPresheafFiber K (M := X) p.unop.1 p.unop.2 s).symm)
  have hI := hMap S.incl S.incl_equivariant; have hP := hMap S.proj S.proj_equivariant
  let eA := galoisSheafStalkAddEquiv K A; let eB := galoisSheafStalkAddEquiv K B
  let eC := galoisSheafStalkAddEquiv K C
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr fun z hz ↦
      let ⟨a, ha⟩ := (S.exact _).mp ((hP z).symm.trans ((congrArg _ hz).trans (map_zero _)))
      ⟨eA.symm a, eB.injective <| (hI (eA.symm a)).trans <|
        (congrArg S.incl (eA.apply_symm_apply a)).trans ha⟩)
    ((AddCommGrpCat.mono_iff_injective _).mpr fun _ _ hxy ↦ eA.injective
      (S.incl_injective <| (hI _).symm.trans <| (congrArg eB hxy).trans (hI _)))
    ((AddCommGrpCat.epi_iff_surjective _).mpr fun z ↦
      let ⟨b, hb⟩ := S.proj_surjective (eC z)
      ⟨eB.symm b, eC.injective <| (hP _).trans <|
        (congrArg S.proj (eB.apply_symm_apply b)).trans hb⟩)

/-- `galoisSheaf K (DiscreteCoind G_K ⊥ M)` is isomorphic to the skyscraper sheaf at `Spec Kˢ`. -/
def galoisSheafCoindIsoSkyscraper (M : Type u) [AddCommGroup M]
    [DistribMulAction (⊥ : Subgroup (AbsoluteGaloisGroup K)) M] :
    galoisSheaf K (DiscreteCoind (AbsoluteGaloisGroup K) ⊥ M) ≅
      (specSepClosurePt K).skyscraperSheaf (AddCommGrpCat.of M) :=
  let e (W : (Spec (.of K)).Etale) := piIso (fun _ : (ΦK K).fiber.obj W ↦ AddCommGrpCat.of M)
  have he (W f u) : (e W).inv ((e W).hom f) u = f u :=
    congrFun (ConcreteCategory.congr_hom (e W).hom_inv_id f) u
  { hom := ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk'
                (fun (s : galoisSections K _ U.unop) ↦ (e U.unop).hom fun u ↦ s.1 u 1)
                fun _ _ ↦ map_add (e U.unop).hom.hom _ _)
              naturality := fun {U V} f ↦ abExt fun (s : galoisSections K _ U.unop) ↦
                (ConcreteCategory.bijective_of_isIso (e V.unop).inv).1 <| funext fun v ↦
                  (he V.unop (fun w ↦ s.1 ((ΦK K).fiber.map f.unop w) 1) v).trans <|
                    ((piIso_inv_map' ((ΦK K).fiber.map f.unop) (fun _ ↦ 𝟙 _)
                      ((e U.unop).hom fun u ↦ s.1 u 1) v).trans
                      (he U.unop (fun u ↦ s.1 u 1) _)).symm }⟩
    inv := ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun t ↦
                ⟨fun u ↦ DiscreteCoind.mk _ ⊥ M (fun g ↦ (e U.unop).inv t (galoisFiberAction K g u))
                   (IsLocallyConstant.iff_isOpen_fiber.mpr fun _ ↦
                     isOpen_iff_mem_nhds.mpr fun g hg ↦ Filter.mem_of_superset
                       ((isOpenMap_mul_left g _ (isOpen_stabilizer_galoisFiberAction K u)).mem_nhds
                         ⟨1, galoisFiberAction_one K u, mul_one g⟩) fun _ ⟨_, hx, hgx⟩ ↦ by
                       rwa [← hgx, Set.mem_preimage, Set.mem_singleton_iff, galoisFiberAction_mul,
                         hx]) fun u' _ ↦ by
                     rw [Subsingleton.elim u' 1, one_smul, OneMemClass.coe_one, one_mul],
                 fun g u ↦ DiscreteCoind.ext fun x ↦ congrArg ((e U.unop).inv t)
                   (galoisFiberAction_mul K x g u).symm⟩)
                fun a b ↦ Subtype.ext (funext fun _ ↦ DiscreteCoind.ext fun _ ↦
                  congrFun (map_add (e U.unop).inv.hom a b) _))
              naturality := fun {U _} f ↦ abExt fun t ↦ Subtype.ext <| funext fun v ↦
                DiscreteCoind.ext fun g ↦ (piIso_inv_map' ((ΦK K).fiber.map f.unop) (fun _ ↦ 𝟙 _) t
                  _).trans (congrArg ((e U.unop).inv t) (galoisFiberAction_map K f.unop g v)) }⟩
    hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun (s : galoisSections K
      _ U.unop) ↦ Subtype.ext <| funext fun u ↦ DiscreteCoind.ext fun g ↦
        (he U.unop (fun w ↦ s.1 w 1) (galoisFiberAction K g u)).trans <|
          (congrArg (fun f : DiscreteCoind (GK K) ⊥ M ↦ f 1) (s.2 g u)).trans
            (congrArg (s.1 u) (one_mul g))
    inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun t ↦
      (ConcreteCategory.bijective_of_isIso (e U.unop).inv).1 <| funext fun u ↦
        (he U.unop (fun w ↦ (e U.unop).inv t (galoisFiberAction K 1 w)) u).trans
          (congrArg ((e U.unop).inv t) (galoisFiberAction_one K u)) }

private def idFiberPt : (ΦK K).fiber.obj (Scheme.Etale.mk (𝟙 (Spec (.of K)))) :=
  sepPtMk K (specHom (algebraMap K (Ks K))) (Category.comp_id _)

private lemma eq_idFiberPt (u : (ΦK K).fiber.obj (Scheme.Etale.mk (𝟙 (Spec (.of K))))) :
    u = idFiberPt K := sepPt_ext K ((Category.comp_id _).symm.trans (sepPtLeft_w K u))

/-- Degree-zero comparison `H⁰_ét(Spec K, galoisSheaf K M) ≃+ H⁰_cont(G_K, M)`. -/
def galoisSheafH0AddEquiv (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] : Sheaf.H.{u} (galoisSheaf K M) 0 ≃+
      continuousCohomology 0 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) M) :=
  (Sheaf.H.equiv₀ (galoisSheaf K M) (Scheme.Etale.mkIdTerminal (Spec (.of K)))).trans <|
    ({ toFun := fun s ↦ ⟨s.1 (idFiberPt K), fun g ↦ (s.2 g (idFiberPt K)).symm.trans
         (congrArg s.1 (eq_idFiberPt K _))⟩
       invFun := fun m ↦ ⟨fun _ ↦ m.1, fun g _ ↦ (m.2 g).symm⟩
       left_inv := fun s ↦ Subtype.ext (funext fun u ↦ congrArg s.1 (eq_idFiberPt K u).symm)
       right_inv := fun _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ rfl } :
      galoisSections K M _ ≃+ H0 (GK K) M).trans
    (explicitH0IsoContinuousCohomology (GK K) M).toContinuousLinearEquiv.toAddEquiv

/-- Naturality of `galoisSheafH0AddEquiv` with respect to `galoisSheafMap`. -/
lemma galoisSheafH0AddEquiv_map {M N : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup K) N]
    (φ : M →+ N) (hφ : ∀ (g : AbsoluteGaloisGroup K) (m : M), φ (g • m) = g • φ m)
    (x : Sheaf.H.{u} (galoisSheaf K M) 0) :
    ((explicitH0IsoContinuousCohomology (AbsoluteGaloisGroup K) N).toContinuousLinearEquiv.symm
      (galoisSheafH0AddEquiv K N (Sheaf.H.map (galoisSheafMap K φ hφ) 0 x))).1 =
      φ ((explicitH0IsoContinuousCohomology (AbsoluteGaloisGroup K) M).toContinuousLinearEquiv.symm
        (galoisSheafH0AddEquiv K M x)).1 := by
  dsimp only [galoisSheafH0AddEquiv, AddEquiv.trans_apply]
  change ((explicitH0IsoContinuousCohomology (GK K) N).toContinuousLinearEquiv.symm
    ((explicitH0IsoContinuousCohomology (GK K) N).toContinuousLinearEquiv _)).1 =
    φ ((explicitH0IsoContinuousCohomology (GK K) M).toContinuousLinearEquiv.symm
      ((explicitH0IsoContinuousCohomology (GK K) M).toContinuousLinearEquiv _)).1
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun s : galoisSections K N _ ↦ s.1 (idFiberPt K))
    (Sheaf.H.equiv₀_naturality (Scheme.Etale.mkIdTerminal (Spec (.of K)))
      (galoisSheafMap K φ hφ) x).symm
section CoindQuot
variable (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
private abbrev coindQuot :=
  DiscreteCoind (GK K) ⊥ M ⧸ (DiscreteCoind.unit (GK K) ⊥ M).toAddMonoidHom.range

private lemma cRng (g : GK K) :
    ∀ x ∈ (DiscreteCoind.unit (GK K) ⊥ M).toAddMonoidHom.range,
      g • x ∈ (DiscreteCoind.unit (GK K) ⊥ M).toAddMonoidHom.range :=
  fun _ ⟨m, hm⟩ ↦ ⟨g • m, hm ▸ map_smul (DiscreteCoind.unit (GK K) ⊥ M) g m⟩

private scoped instance instDistribMulActionCoindQuot : DistribMulAction (GK K) (coindQuot K M) :=
  have : ContinuousAdd (DiscreteCoind (GK K) ⊥ M) := ⟨continuous_of_discreteTopology⟩
  (DiscreteCoind.unit (GK K) ⊥ M).toAddMonoidHom.range.quotientDistribMulAction (cRng K M)

private scoped instance instContinuousSMulCoindQuot : ContinuousSMul (GK K) (coindQuot K M) :=
  have : ContinuousAdd (DiscreteCoind (GK K) ⊥ M) := ⟨continuous_of_discreteTopology⟩
  (DiscreteCoind.unit (GK K) ⊥ M).toAddMonoidHom.range.quotientDistribMulAction_continuousSMul
    (cRng K M)

private def coindDiscreteShortExact :
    DiscreteShortExact (GK K) M (DiscreteCoind (GK K) ⊥ M) (coindQuot K M) :=
  ⟨(DiscreteCoind.unit (GK K) ⊥ M).toAddMonoidHom, QuotientAddGroup.mk' _,
    fun g m ↦ map_smul (DiscreteCoind.unit (GK K) ⊥ M) g m, fun _ _ ↦ rfl,
    DiscreteCoind.unit_injective, QuotientAddGroup.mk'_surjective _,
    fun x ↦ (QuotientAddGroup.eq_zero_iff x).trans Iff.rfl⟩
end CoindQuot
private lemma galoisH1_sub {A B C : Type u} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction (GK K) A] [ContinuousSMul (GK K) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction (GK K) B]
    [ContinuousSMul (GK K) B] [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction (GK K) C] [ContinuousSMul (GK K) C] (S : DiscreteShortExact (GK K) A B C)
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ (GK K) A))]
    (hB : Subsingleton (Sheaf.H.{u} (galoisSheaf K B) 1)) :
    Subsingleton (Sheaf.H.{u} (galoisSheaf K A) 1) := by
  have hSh := shortExact_galoisSheaf K S; refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Sheaf.H.δ_surjective hSh 0 1 rfl hB y
  obtain ⟨w, hw⟩ := S.coeffMap_proj_surjective (n := 0) (galoisSheafH0AddEquiv K C z)
  let x := (galoisSheafH0AddEquiv K B).symm w; let tK := Scheme.Etale.mkIdTerminal (Spec (.of K))
  let eB := Sheaf.H.equiv₀ (galoisSheaf K B) tK; let eC := Sheaf.H.equiv₀ (galoisSheaf K C) tK
  have hcomm : galoisSheafH0AddEquiv K C (Sheaf.H.map (galoisSheafMap K S.proj S.proj_equivariant)
      0 x) = (ContinuousCohomology.coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap
        S.proj_equivariant) 0).hom (galoisSheafH0AddEquiv K B x) := by
    let h0B : H0 (GK K) B := ⟨(eB x).1 (idFiberPt K), fun g ↦
      ((eB x).2 g (idFiberPt K)).symm.trans (congrArg _ (eq_idFiberPt K _))⟩
    have h1 := (explicitH0Iso_coeffMap (GK K) B C S.projDistribMulActionHom h0B).symm
    rw [S.ofDiscreteModuleMap_projDistribMulActionHom] at h1
    refine (congrArg (explicitH0IsoContinuousCohomology (GK K) C).hom (Subtype.ext ?_)).trans h1
    change (eC (Sheaf.H.map (galoisSheafMap K S.proj S.proj_equivariant) 0 x)).1 (idFiberPt K) = _
    rw [← Sheaf.H.equiv₀_naturality, coe_explicitCoeff0,
      DiscreteShortExact.projDistribMulActionHom_apply]; rfl
  exact (Sheaf.H.exact_map_δ hSh 0 1 rfl z).mpr ⟨x, (galoisSheafH0AddEquiv K C).injective <|
    hcomm.trans ((congrArg _ ((galoisSheafH0AddEquiv K B).apply_symm_apply w)).trans hw)⟩

/-- Positive-degree Galois–étale vanishing comparison on `Spec K`. -/
theorem subsingleton_galoisSheafH_succ_of_cont (q : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M],
      Subsingleton (continuousCohomology (q + 1) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) M)) →
      Subsingleton (Sheaf.H.{u} (galoisSheaf K M) (q + 1)) := by
  have hCoind (M : Type u) [AddCommGroup M] [DistribMulAction (⊥ : Subgroup (GK K)) M] (r : ℕ) :
      Subsingleton (Sheaf.H.{u} (galoisSheaf K (DiscreteCoind (GK K) ⊥ M)) (r + 1)) :=
    have := subsingleton_H'_succ_skyscraper (ΦK K) (.of M) r (Scheme.Etale.mk (𝟙 (Spec (.of K))))
    have := (((ΦK K).skyscraperSheaf (.of M)).cohomologyPresheafObjIsoH (r + 1)
      (Scheme.Etale.mkIdTerminal _)).addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton
    (sheafHMapAddEquiv (galoisSheafCoindIsoSkyscraper K M) (r + 1)).toEquiv.subsingleton
  induction q with
  | zero => intro M _ _ _ _ _ _; exact galoisH1_sub K (coindDiscreteShortExact K M) (hCoind M 0)
  | succ q ih =>
    intro M _ _ _ _ _ _; let S := coindDiscreteShortExact K M
    have hSh := shortExact_galoisSheaf K S
    exact @Equiv.subsingleton _ _ (AddEquiv.ofBijective (Sheaf.H.δ hSh (q + 1) (q + 2) rfl)
      (Sheaf.H.δ_bijective hSh (q + 1) (q + 2) rfl (hCoind M q) (hCoind M (q + 1)))).symm.toEquiv
      (ih (coindQuot K M) <| subsingleton_of_forall_eq 0 fun a ↦
        let ⟨b, hb⟩ := S.coeffMap_proj_surjective (n := q + 1) a
        hb.symm.trans ((congrArg _ (@Subsingleton.elim _
          (subsingleton_continuousCohomology_discreteCoind_bot_int (GK K) M q) b 0)).trans
            (map_zero _)))

/-- Canonical isomorphism `(Spec K).smallEtaleGm ≅ galoisSheaf K (UnitsCoeff K)`. -/
def specSmallEtaleGmIsoGalois : (Spec (.of K)).smallEtaleGm ≅ galoisSheaf K (UnitsCoeff K) := by
  let S := Spec (.of K); let ΓK := Scheme.ΓSpecIso (.of (Ks K))
  let ch := @ConcreteCategory.congr_hom
  let α : S.smallEtaleGm ⟶ galoisSheaf K (UnitsCoeff K) :=
    ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun (v : Additive Γ(U.unop.left, ⊤)ˣ) ↦
         ⟨fun u ↦ Additive.ofMul
            (Units.map (ΓK.hom.hom.comp (sepPtLeft K u).appTop.hom).toMonoidHom v.toMul),
          fun g u ↦ Additive.toMul.injective <| Units.ext <| by
            let uL : Spec (.of (Ks K)) ⟶ U.unop.left := sepPtLeft K u
            change ΓK.hom ((specHom g.toRingHom ≫ uL).appTop v.toMul.1) = _
            rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
            exact ch (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.toRingHom)) _⟩)
         fun (a b : Additive Γ(U.unop.left, ⊤)ˣ) ↦ Subtype.ext <| funext fun u ↦
           Additive.toMul.injective <| Units.ext <|
             map_mul (ΓK.hom.hom.comp (sepPtLeft K u).appTop.hom) a.toMul.1 b.toMul.1)
       naturality := fun {U _} f ↦ abExt fun (v : Additive Γ(U.unop.left, ⊤)ˣ) ↦ Subtype.ext <|
         funext fun w ↦ Additive.toMul.injective <| Units.ext <|
           congrArg ΓK.hom (ch (Scheme.Hom.comp_appTop (sepPtLeft K w) f.unop.left) v.toMul.1) }⟩
  have : IsIso α := by
    rw [((isConservative_sepClosurePt K).jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff]
    rintro ⟨_, ⟨⟩⟩; rw [ConcreteCategory.isIso_iff_bijective]
    let comp := (galoisSheafStalkAddEquiv K _).toAddMonoidHom.comp
      (((ΦK K).sheafFiber (A := AddCommGrpCat.{u})).map α).hom
    suffices Function.Bijective comp from
      ((galoisSheafStalkAddEquiv K _).bijective.of_comp_iff' _).mp this
    refine ⟨(injective_iff_map_eq_zero comp).mpr fun z hz ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨p, v, rfl⟩ := Concrete.colimit_exists_rep
        ((Functor.Elements.π (ΦK K).fiber).op ⋙ S.smallEtaleGm.obj) z
      let U := p.unop.1; let u := p.unop.2; let v' : Additive Γ(U.left, ⊤)ˣ := v
      have hz' : (α.hom.app (op U) v).1 u = 0 := (galoisSheafStalk_map K α U u v).symm.trans hz
      obtain ⟨L, _, m, hmv⟩ := exists_field_factor_of_etale K u
      have hv0 : (S.smallEtaleGm.obj.map m.op v : Additive Γ(Spec (.of L), ⊤)ˣ) = 0 :=
        Additive.toMul.injective <| Units.ext <|
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).hom).1 <|
            L.val.injective <| by
              have hu' : sepPtLeft K u = specHom L.val.toRingHom ≫ m.left :=
                (congrArg (sepPtLeft K) hmv).symm
              change L.val ((Scheme.ΓSpecIso (.of L)).hom (m.left.appTop v'.toMul.1)) =
                L.val ((Scheme.ΓSpecIso (.of L)).hom 1); rw [map_one, map_one]
              exact (ch (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom L.val.toRingHom))
                _).symm.trans <| (congrArg ΓK.hom (ch (Scheme.Hom.comp_appTop
                  (specHom L.val.toRingHom) m.left) v'.toMul.1).symm).trans
                    (hu' ▸ congrArg (fun x : UnitsCoeff K ↦ x.toMul.1) hz')
      have hw := ch ((ΦK K).toPresheafFiber_w m (interFieldFiberPt K L) S.smallEtaleGm.obj).symm v
      rw [hmv, ConcreteCategory.comp_apply] at hw
      exact hw.trans ((congrArg ((ΦK K).toPresheafFiber _ (interFieldFiberPt K L)
        S.smallEtaleGm.obj) hv0).trans (map_zero _))
    · let aV : Ks K := (a.toMul : (Ks K)ˣ); let L := IntermediateField.adjoin K {aV}
      have : FiniteDimensional K L :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral aV)
      let aL : L := ⟨aV, IntermediateField.subset_adjoin K {aV} (Set.mem_singleton aV)⟩
      let sV : S.smallEtaleGm.obj.obj (op (interFieldEtale K L)) := Additive.ofMul (Units.map
        (Scheme.ΓSpecIso (.of L)).inv.hom.toMonoidHom
        (Units.mk0 aL fun h ↦ a.toMul.ne_zero (congrArg Subtype.val h)))
      exact ⟨(ΦK K).toPresheafFiber _ (interFieldFiberPt K L) S.smallEtaleGm.obj sV,
        (galoisSheafStalk_map K α _ (interFieldFiberPt K L) sV).trans <| Additive.toMul.injective <|
          Units.ext <| (ch (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom L.val.toRingHom)) _).trans
            (congrArg L.val (ch (Scheme.ΓSpecIso (.of L)).inv_hom_id aL))⟩
  exact asIso α
end FieldGaloisComparison
/-! ### 3. Cartan's Čech-to-Derived Vanishing Criterion and Direct Sums of Skyscrapers -/
section CartanCechCriterion
open TauCeti.CategoryTheory
/-- Finite products exist in `Over V` for any object `V` of `S.AffineEtale`. -/
scoped instance instHasFiniteProductsOverAffineEtale (S : Scheme.{u}) (V : S.AffineEtale) :
    HasFiniteProducts (Over V) := @hasFiniteProducts_of_has_binary_and_terminal _ _
  Over.ConstructProducts.over_binaryProduct_of_pullback (Over.over_hasTerminal V)

/-- `Scheme.AffineEtale.Spec S` preserves pullbacks. -/
lemma preservesPullbacks_affineEtaleSpec (S : Scheme.{u}) :
    PreservesLimitsOfShape WalkingCospan (Scheme.AffineEtale.Spec S) := by
  let F := Scheme.AffineEtale.Spec S; refine ⟨fun {K} ↦ ?_⟩
  let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
  suffices PreservesLimit (cospan f g) F from
    preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm
  let P := pullback (F.map f) (F.map g); let eP : P.left ≅ pullback (Spec.map f.left.unop)
    (Spec.map g.left.unop) := ((IsPullback.of_hasPullback (F.map f) (F.map g)).map
      (Scheme.Etale.forget S ⋙ Over.forget S)).isoPullback
  have : IsAffine P.left := @IsAffine.of_isIso _ _ eP.hom (Iso.isIso_hom eP) _
  let ePQ : F.obj (Scheme.AffineEtale.mk (P.left.isoSpec.inv ≫ P.hom)) ≅ P :=
    (Scheme.Etale.forgetFullyFaithful S).preimageIso (Over.isoMk P.left.isoSpec.symm rfl)
  let cC : PullbackCone f g := PullbackCone.mk (F.preimage (ePQ.hom ≫ pullback.fst _ _))
    (F.preimage (ePQ.hom ≫ pullback.snd _ _)) (F.map_injective (by simp [pullback.condition]))
  have hL : IsLimit (F.mapCone cC) := (isLimitMapConePullbackConeEquiv F _).symm <|
    IsLimit.ofIsoLimit (limit.isLimit _)
      (Cone.ext ePQ.symm fun j ↦ by rcases j with _ | _ | _ <;> simp [pullback.condition])
  exact preservesLimit_of_preserves_limit_cone (isLimitOfReflects F hL) hL

private lemma exactAt_cechComplexFunctor_obj_over_injective {S : Scheme.{u}}
    (I : Sheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u}) [Injective I]
    (V : S.AffineEtale) {ι : Type u} (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V) (n : ℕ) :
    ((cechComplexFunctor (fun i ↦ Over.mk (f i))).obj ((Over.forget V).op ⋙ I.obj)).ExactAt
      (n + 1) := by
  have : Injective I.obj := (sheafificationAdjunction _ AddCommGrpCat.{u}).map_injective I ‹_›
  let L (X : (Over V)ᵒᵖ ⥤ AddCommGrpCat.{u}) : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
    { obj := fun U ↦ ∐ fun h : U.unop ⟶ V ↦ X.obj (op (Over.mk h))
      map := fun {U₁ U₂} φ ↦ Sigma.desc fun h ↦
        X.map (Over.homMk φ.unop rfl : Over.mk (φ.unop ≫ h) ⟶ Over.mk h).op ≫
          Sigma.ι (fun h' : U₂.unop ⟶ V ↦ X.obj (op (Over.mk h'))) (φ.unop ≫ h)
      map_id := fun U ↦ Sigma.hom_ext _ _ fun h ↦ by
        simp only [Sigma.ι_comp_desc, Category.comp_id]
        rw [show (Over.homMk (𝟙 U).unop rfl : Over.mk ((𝟙 U).unop ≫ h) ⟶ Over.mk h) =
          eqToHom (congrArg Over.mk (Category.id_comp h)) from Over.OverMorphism.ext (by simp),
          eqToHom_op, eqToHom_map]
        exact (fun {h₁ h₂ : U.unop ⟶ V} (e : h₁ = h₂) ↦ by subst e; simp :
          ∀ {h₁ h₂ : U.unop ⟶ V} (e : h₁ = h₂), eqToHom (by rw [e]) ≫
            Sigma.ι (fun h' ↦ X.obj (op (Over.mk h'))) h₁ =
            Sigma.ι (fun h' ↦ X.obj (op (Over.mk h'))) h₂) (Category.id_comp h)
      map_comp := fun {U₁ U₂ U₃} φ ψ ↦ Sigma.hom_ext _ _ fun h ↦ by
        simp only [Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc_assoc]
        have he := Category.assoc ψ.unop φ.unop h; generalize (ψ.unop ≫ φ.unop) ≫ h = k at he ⊢
        subst he; rw [← Category.assoc, ← X.map_comp]; congr 2 }
  have : Injective ((Over.forget V).op ⋙ I.obj) := ⟨fun {X Y} f i _ ↦ by
    let Li : L X ⟶ L Y :=
      { app := fun U ↦ Limits.Sigma.map fun h ↦ i.app (op (Over.mk h))
        naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
          simp only [L, Category.assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_map,
            Sigma.ι_comp_desc, ← i.naturality_assoc] }
    have : ∀ U, Mono (Li.app U) := fun U ↦ by
      let α : Discrete.functor (fun h : U.unop ⟶ V ↦ X.obj (op (Over.mk h))) ⟶
          Discrete.functor (fun h : U.unop ⟶ V ↦ Y.obj (op (Over.mk h))) :=
        Discrete.natTrans fun h ↦ i.app (op (Over.mk h.as))
      have : ∀ j : Discrete (U.unop ⟶ V), Mono (α.app j) :=
        fun j ↦ (NatTrans.mono_iff_mono_app i).mp ‹_› (op (Over.mk j.as))
      have : Mono α := NatTrans.mono_of_mono_app α
      have hEq : Li.app U = (colim (J := Discrete (U.unop ⟶ V))).map α := Sigma.hom_ext _ _ fun h ↦
        (Sigma.ι_map (fun h' ↦ i.app (op (Over.mk h'))) h).trans (ι_colimMap α (Discrete.mk h)).symm
      exact hEq ▸ Functor.map_mono (colim (J := Discrete (U.unop ⟶ V)) (C := AddCommGrpCat.{u})) α
    have : Mono Li := NatTrans.mono_of_mono_app Li
    let f' : L X ⟶ I.obj :=
      { app := fun U ↦ Sigma.desc fun h ↦ f.app (op (Over.mk h))
        naturality := fun _ _ φ ↦ Sigma.hom_ext _ _ fun h ↦ by
          simp only [L, Category.assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
          exact f.naturality (Over.homMk φ.unop rfl : Over.mk (φ.unop ≫ h) ⟶ Over.mk h).op }
    obtain ⟨g', hg'⟩ := Injective.factors f' Li
    refine ⟨{ app := fun U ↦ Sigma.ι (fun h : U.unop.left ⟶ V ↦ Y.obj (op (Over.mk h))) U.unop.hom ≫
                g'.app (op U.unop.left)
              naturality := fun {U₁ U₂} φ ↦ by
                rcases U₁ with ⟨⟨X₁, ⟨⟩, h₁⟩⟩; rcases U₂ with ⟨⟨X₂, ⟨⟩, h₂⟩⟩
                have h1 := congrArg (Sigma.ι (fun h : X₁ ⟶ V ↦ Y.obj (op (Over.mk h))) h₁ ≫ ·)
                  (g'.naturality φ.unop.left.op)
                simp only [L, Sigma.ι_comp_desc_assoc, Category.assoc] at h1
                have hNat : ∀ {h₂' : X₂ ⟶ V} (_ : φ.unop.left ≫ h₁ = h₂')
                    (ψ : op (Over.mk h₁) ⟶ op (Over.mk h₂')), ψ.unop.left = φ.unop.left →
                    Y.map ψ ≫ Sigma.ι (fun h ↦ Y.obj (op (Over.mk h))) h₂' ≫ g'.app (op X₂) =
                      (Sigma.ι (fun h ↦ Y.obj (op (Over.mk h))) h₁ ≫ g'.app (op X₁)) ≫
                        ((Over.forget V).op ⋙ I.obj).map ψ := by
                  rintro _ rfl ψ hψ
                  rw [show ψ = (Over.homMk φ.unop.left rfl :
                    Over.mk (φ.unop.left ≫ h₁) ⟶ Over.mk h₁).op from
                      Quiver.Hom.unop_inj (Over.OverMorphism.ext hψ), Category.assoc]; exact h1
                exact hNat (Over.w φ.unop) φ rfl },
      NatTrans.ext <| funext fun U ↦ by
        have h1 := congrArg (Sigma.ι (fun h' : U.unop.left ⟶ V ↦ X.obj (op (Over.mk h')))
          U.unop.hom ≫ ·) (congrArg (fun α : L X ⟶ I.obj ↦ α.app (op U.unop.left)) hg')
        simp only [Li, f', NatTrans.comp_app, Sigma.ι_map_assoc, Sigma.ι_comp_desc] at h1
        exact h1⟩⟩
  exact exactAt_cechComplexFunctor_obj_of_injective (fun i ↦ Over.mk (f i)) _ n

private lemma exists_finite_affineEtale_subcover {S : Scheme.{u}} {V : S.AffineEtale}
    {R : Sieve V} (hR : R ∈ Scheme.AffineEtale.topology S V) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V),
      (∀ i, R (f i)) ∧ ⋃ i, Set.range (Spec.map (f i).left.unop).base = Set.univ := by
  classical
  let covSet : Set (Set (Spec V.left.unop)) :=
    { U | ∃ (W : S.AffineEtale) (f : W ⟶ V), R f ∧ U = Set.range (Spec.map f.left.unop).base }
  obtain ⟨Fs, hFsub, hFfin, hFcov⟩ := (isCompact_univ : IsCompact (Set.univ :
      Set (Spec V.left.unop))).elim_finite_subcover_image (b := covSet) (c := id)
    (fun U ⟨W, f, _, hEq⟩ ↦ have : Etale V.hom := V.prop
      have : Etale (Spec.map f.left.unop ≫ V.hom) := f.w ▸ W.prop
      have : Etale (Spec.map f.left.unop) := Etale.of_comp _ V.hom
      hEq ▸ (Spec.map f.left.unop).isOpenMap.isOpen_range) fun pt _ ↦ by
      obtain ⟨Y, _, y, ⟨W, f, g, hf, hfac⟩, hy⟩ := (Scheme.mem_smallEtaleTopology_iff _).mp
        ((Functor.IsDenseSubsite.functorPushforward_mem_iff (G := Scheme.AffineEtale.Spec S)
          (J := Scheme.AffineEtale.topology S) (K := S.smallEtaleTopology)).mpr hR) pt
      exact Set.mem_biUnion ⟨W, f, hf, rfl⟩ ⟨g.left y, (Scheme.Hom.comp_apply g.left _ y).symm.trans
        <| (congrArg (fun m : Y.left ⟶ _ ↦ m y)
          (congrArg CommaMorphism.left ((Scheme.Etale.forget S).congr_map hfac)).symm).trans hy⟩
  exact ⟨Fs, hFfin.to_subtype, fun i ↦ (hFsub i.2).choose, fun i ↦ (hFsub i.2).choose_spec.choose,
    fun i ↦ (hFsub i.2).choose_spec.choose_spec.1, Set.eq_univ_of_forall fun pt ↦
      let ⟨U, hUF, hpt⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ pt))
      Set.mem_iUnion.mpr ⟨⟨U, hUF⟩, (hFsub hUF).choose_spec.choose_spec.2 ▸ hpt⟩⟩

private lemma quasiIsoAt_zero_cechAugmentation_of_cover {S : Scheme.{u}}
    (F : Sheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u}) {V : S.AffineEtale} {ι : Type u}
    (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V)
    (hf : ⋃ i, Set.range (Spec.map (f i).left.unop).base = Set.univ) :
    QuasiIsoAt (cechAugmentation (fun i : ι ↦ Over.mk (f i)) (Over.mkIdTerminal (X := V))
      ((Over.forget V).op ⋙ F.obj)) 0 := by
  rw [quasiIsoAt_cechAugmentation_zero_iff]; intro E; rw [Presieve.isSheafFor_iff_generate]
  have hfl (i : ι) : ((Over.mkIdTerminal (X := V)).from (Over.mk (f i))).left = f i :=
    (Category.comp_id _).symm.trans (Over.w _)
  exact (F.over V).property E.unop _ <| by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    simp only [hfl, ← Functor.IsDenseSubsite.functorPushforward_mem_iff
      (G := Scheme.AffineEtale.Spec S) (J := Scheme.AffineEtale.topology S)
      (K := S.smallEtaleTopology), Sieve.functorPushforward_ofArrows,
      Scheme.ofArrows_mem_smallEtaleTopology_iff]; exact hf

/-- Degree-`1` Čech criterion on `S.AffineEtale` for finite surjective affine étale covers. -/
theorem subsingleton_H'_one_affineEtale_of_cech_exact₁ {S : Scheme.{u}}
    (F : Sheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u}) (V : S.AffineEtale)
    (hF : ∀ (ι : Type u) [Finite ι] (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V),
      ⋃ i, Set.range (Spec.map (f i).left.unop).base = Set.univ →
      ((cechComplexFunctor (fun i ↦ Over.mk (f i))).obj
        ((Over.forget V).op ⋙ F.obj)).ExactAt 1) : Subsingleton (F.H' 1 V) := by
  let J := Scheme.AffineEtale.topology S; let P := (EnoughInjectives.presentation F).some
  let SC := P.shortComplex; have hSC : SC.ShortExact := P.shortExact_shortComplex
  refine Sheaf.H'.subsingleton_X₁_one hSC V (fun s ↦ ?_)
    (by rw [sheafH'_eq]; exact Abelian.Ext.subsingleton_of_injective _ _ _)
  have hsurj := (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u}) SC.g).mpr hSC.epi_g
  obtain ⟨ι, _, Wi, fi, hfi, hcov⟩ := exists_finite_affineEtale_subcover (hsurj.imageSieve_mem s)
  let Uf : ι → Over V := fun i ↦ Over.mk (fi i); let tV := Over.mkIdTerminal (X := V)
  let C := cechComplexFunctor (A := AddCommGrpCat.{u}) Uf; let ch := @ConcreteCategory.congr_hom
  have cEq {A B D : AddCommGrpCat.{u}} {f₁ : A ⟶ B} {g₁ : B ⟶ D} {h₁ : A ⟶ D} (H : f₁ ≫ g₁ = h₁)
      (a) : g₁ (f₁ a) = h₁ a := (ConcreteCategory.comp_apply f₁ g₁ a).symm.trans (ch H a)
  have cEq₂ {A B D E : AddCommGrpCat.{u}} {f₁ : A ⟶ B} {g₁ : B ⟶ E} {f₂ : A ⟶ D} {g₂ : D ⟶ E}
      (H : f₁ ≫ g₁ = f₂ ≫ g₂) (a) : g₁ (f₁ a) = g₂ (f₂ a) :=
    (cEq H a).trans (ConcreteCategory.comp_apply f₂ g₂ a)
  let PG := (Over.forget V).op ⋙ SC.X₁.obj; let PI := (Over.forget V).op ⋙ SC.X₂.obj
  let PQ := (Over.forget V).op ⋙ SC.X₃.obj; let wg : PI ⟶ PQ := Functor.whiskerLeft _ SC.g.hom
  let wf : PG ⟶ PI := Functor.whiskerLeft _ SC.f.hom
  let pU (k) (a : Fin k → ι) := ∏ᶜ fun j ↦ Uf (a j)
  let hπ := cechComplexFunctor_map_f_π (A := AddCommGrpCat.{u}) Uf
  let t0 : (C.obj PI).X 0 := (piIso (fun a : Fin 1 → ι ↦ PI.obj (op (pU 1 a)))).hom fun a ↦
    SC.X₂.obj.map (Pi.π (fun j : Fin 1 ↦ Uf (a j)) 0).left.op (hfi (a 0)).choose
  have ht0 : (C.map wg).f 0 t0 = (cechAugmentation Uf tV PQ).f 0 s := pi_ext fun a ↦
    let p0 : pU 1 a ⟶ Uf (a 0) := Pi.π _ 0
    have hw : (tV.from (pU 1 a)).left = p0.left ≫ fi (a 0) :=
      ((Category.comp_id _).symm.trans (Over.w _)).trans (Over.w p0).symm
    (cEq₂ (hπ PI wg 0 a) t0).trans <| (congrArg (wg.app _) (piIso_hom_π _ _ a)).trans <|
      (cEq₂ (SC.g.hom.naturality p0.left.op) _).trans <|
      (congrArg (SC.X₃.obj.map p0.left.op) (hfi (a 0)).choose_spec).trans <|
      (Functor.map_comp_apply SC.X₃.obj (fi (a 0)).op p0.left.op s).symm.trans <|
      (congrArg (fun f : (pU 1 a).left ⟶ V ↦ SC.X₃.obj.map f.op s) hw.symm).trans
        (cEq (cechAugmentation_f_zero_comp_π Uf tV PQ a) s).symm
  have hg_dt : (C.map wg).f 1 ((C.obj PI).d 0 1 t0) = 0 :=
    (cEq₂ ((C.map wg).comm 0 1).symm t0).trans <| (congrArg ((C.obj PQ).d 0 1) ht0).trans <|
      cEq (((cechAugmentation Uf tV PQ).comm 0 1).trans Limits.zero_comp) s
  have hcoord (a : Fin 2 → ι) : ∃ ua, SC.f.hom.app (op (pU 2 a).left) ua =
      Pi.π (fun b : Fin 2 → ι ↦ PI.obj (op (pU 2 b))) a ((C.obj PI).d 0 1 t0) :=
    ((ShortComplex.ab_exact_iff_function_exact _).mp (hSC.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op (pU 2 a).left)) hSC.mono_f
      inferInstance) _).mp <| (cEq₂ (hπ PI wg 1 a).symm _).trans <|
        (congrArg _ hg_dt).trans (map_zero _)
  let u : (C.obj PG).X 1 :=
    (piIso (fun a : Fin 2 → ι ↦ PG.obj (op (pU 2 a)))).hom fun a ↦ (hcoord a).choose
  have hu : (C.map wf).f 1 u = (C.obj PI).d 0 1 t0 := pi_ext fun a ↦
    (cEq₂ (hπ PG wf 1 a) u).trans <| (congrArg (wf.app _) (piIso_hom_π _ _ a)).trans
      (hcoord a).choose_spec
  have hdu : (C.obj PG).d 1 2 u = 0 := pi_ext fun a ↦
    ((AddCommGrpCat.mono_iff_injective _).mp ((sheafToPresheaf J AddCommGrpCat.{u} ⋙
      (evaluation _ _).obj _).map_mono SC.f)) <| (cEq₂ (hπ PG wf 2 a).symm _).trans <|
      (congrArg _ <| (cEq₂ ((C.map wf).comm 1 2).symm u).trans <| (congrArg ((C.obj PI).d 1 2) hu)
        |>.trans (cEq ((C.obj PI).d_comp_d 0 1 2) t0)).trans <|
        (congrArg _ (show (0 : (C.obj PI).X 0 ⟶ (C.obj PI).X 2) t0 = 0 from rfl)).trans <|
          (map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm
  obtain ⟨v, hv⟩ := (((ShortComplex.ab_exact_iff_function_exact _).mp <|
    ((C.obj PG).exactAt_iff' 0 1 2 (by simp) (by simp)).mp (hF ι Wi fi hcov)) u).mp hdu
  have hqI := quasiIsoAt_zero_cechAugmentation_of_cover SC.X₂ Wi fi hcov
  have hqQ := quasiIsoAt_zero_cechAugmentation_of_cover SC.X₃ Wi fi hcov
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl rfl] at hqI hqQ
  obtain ⟨x, hx⟩ := ((ShortComplex.ab_exact_iff_function_exact _).mp hqI.1 _).mp <|
    (map_sub ((C.obj PI).d 0 1).hom t0 _).trans <| by
      rw [(cEq₂ ((C.map wf).comm 0 1) v).trans <| (congrArg ((C.map wf).f 1) hv).trans hu, sub_self]
  refine ⟨x, (AddCommGrpCat.mono_iff_injective _).mp hqQ.2 ?_⟩
  change (cechAugmentation Uf tV PQ).f 0 (SC.g.hom.app (op V) x) = (cechAugmentation Uf tV PQ).f 0 s
  have hcomp0 : (C.map wg).f 0 ((C.map wf).f 0 v) = 0 := pi_ext fun a ↦
    (cEq₂ (hπ PI wg 0 a) _).trans <| (congrArg (wg.app _) (cEq₂ (hπ PG wf 0 a) v)).trans <|
      (cEq (congrArg (fun (α : SC.X₁ ⟶ SC.X₃) ↦ α.hom.app (op (pU 1 a).left)) SC.zero) _).trans
        (map_zero _).symm
  exact (cEq₂ (congrArg (fun α ↦ α.f 0) (cechAugmentation_naturality Uf tV PI wg)).symm x).trans <|
    by rw [show (cechAugmentation Uf tV PI).f 0 x = t0 - (C.map wf).f 0 v from hx, map_sub, hcomp0,
      sub_zero, ht0]

/-- **Cartan's Čech-to-derived vanishing criterion on `S.AffineEtale`**. -/
theorem subsingleton_H'_succ_affineEtale_of_cech_exact {S : Scheme.{u}}
    (F : Sheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u})
    (hF : ∀ (V : S.AffineEtale) (ι : Type u) [Finite ι] (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V),
      ⋃ i, Set.range (Spec.map (f i).left.unop).base = Set.univ →
      QuasiIso (cechAugmentation (fun i ↦ Over.mk (f i)) (Over.mkIdTerminal (X := V))
        ((Over.forget V).op ⋙ F.obj))) (q : ℕ) (V : S.AffineEtale) :
    Subsingleton (F.H' (q + 1) V) := by
  let J := Scheme.AffineEtale.topology S; induction q generalizing F V with
  | zero => exact subsingleton_H'_one_affineEtale_of_cech_exact₁ F V fun ι _ W f hf ↦
      ((quasiIso_cechAugmentation_iff _ _ _).mp (hF V ι W f hf)).2 0
  | succ q ih =>
    let P := (EnoughInjectives.presentation F).some; let SC := P.shortComplex
    have hSC : SC.ShortExact := InjectivePresentation.shortExact_shortComplex P
    have hsec (W : S.AffineEtale) := Sheaf.H'.shortExact_map_sheafSections hSC W
      (subsingleton_H'_one_affineEtale_of_cech_exact₁ F W fun ι _ W' f hf ↦
        ((quasiIso_cechAugmentation_iff _ _ _).mp (hF W ι W' f hf)).2 0)
    refine Sheaf.H'.subsingleton_X₁ hSC V (q + 1) (ih SC.X₃ (fun V' ι _ W' f hf ↦ ?_) V)
      (by rw [sheafH'_eq]; exact Abelian.Ext.subsingleton_of_injective _ _ _)
    have hI := (quasiIso_cechAugmentation_iff _ _ _).mpr ⟨(quasiIsoAt_cechAugmentation_zero_iff
        _ _ _).mp (quasiIsoAt_zero_cechAugmentation_of_cover SC.X₂ W' f hf),
      exactAt_cechComplexFunctor_obj_over_injective SC.X₂ V' W' f⟩
    exact quasiIso_cechAugmentation_X₃_of_shortExact (fun i ↦ Over.mk (f i))
      (Over.mkIdTerminal (X := V')) (SC.map (sheafToPresheaf J AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft (Over V')ᵒᵖ S.AffineEtaleᵒᵖ AddCommGrpCat.{u}).obj
          (Over.forget V').op)) (hsec V')
      (fun n a ↦ hsec (∏ᶜ fun j : Fin (n + 1) ↦ Over.mk (f (a j))).left) (hF V' ι W' f hf) hI

/-- Fiber of a small-étale point `Φ` at an affine étale object `U : S.AffineEtale`. -/
abbrev affPtFib {S : Scheme.{u}} (Φ : S.smallEtaleTopology.Point.{u}) (U : S.AffineEtale) :=
  Φ.fiber.obj ((Scheme.AffineEtale.Spec S).obj U)

/-- Action of a morphism `f : V ⟶ U` in `S.AffineEtale` on the fiber of `Φ`. -/
abbrev affPtMap {S : Scheme.{u}} (Φ : S.smallEtaleTopology.Point.{u}) {U V : S.AffineEtale}
    (f : V ⟶ U) (v : affPtFib Φ V) := Φ.fiber.map ((Scheme.AffineEtale.Spec S).map f) v

/-- Identity law for `affPtMap`. -/
@[simp] lemma affPtMap_id {S : Scheme.{u}} (Φ : S.smallEtaleTopology.Point.{u}) (U) (u) :
    affPtMap Φ (𝟙 U) u = u := by simp [affPtMap]

/-- Composition law for `affPtMap`. -/
@[simp] lemma affPtMap_comp {S : Scheme.{u}} (Φ : S.smallEtaleTopology.Point.{u})
    {U V W : S.AffineEtale} (g : W ⟶ V) (f : V ⟶ U) (w) :
    affPtMap Φ (g ≫ f) w = affPtMap Φ f (affPtMap Φ g w) := by simp [affPtMap, Functor.map_comp]

/-- Sections of the direct sum of `ℤ`-skyscrapers at `Φ : I → S.smallEtaleTopology.Point`. -/
abbrev DirectSumSkyscraperSec {S : Scheme.{u}} {I : Type u}
    (Φ : I → S.smallEtaleTopology.Point.{u}) (U : S.AffineEtale) := (Σ a : I, affPtFib (Φ a) U) →₀ ℤ

private lemma affPtFib_lift_ofArrows {S : Scheme.{u}} (Φ : S.smallEtaleTopology.Point.{u})
    {V : S.AffineEtale} {ι : Type u} {W : ι → S.AffineEtale} (f : ∀ i, W i ⟶ V)
    (hf : ⋃ i, Set.range (Spec.map (f i).left.unop).base = Set.univ) (v : affPtFib Φ V) :
    ∃ (i : ι) (w : affPtFib Φ (W i)), affPtMap Φ (f i) w = v := by
  obtain ⟨_, _, ⟨_, h, _, ⟨i⟩, hfac⟩, y, hy⟩ := Φ.jointly_surjective _
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff
      (fun i ↦ (Scheme.AffineEtale.Spec S).map (f i))).mpr hf) v
  exact ⟨i, Φ.fiber.map h y, (ConcreteCategory.comp_apply (Φ.fiber.map h) _ y).symm.trans <|
    (ConcreteCategory.congr_hom (Φ.fiber.map_comp _ _).symm y).trans (hfac ▸ hy)⟩
section DirectSumSkyscraper
variable {S : Scheme.{u}} {I : Type u} (Φ : I → S.smallEtaleTopology.Point.{u})
  (hfin : ∀ (a : I) (U : S.AffineEtale), Finite (affPtFib (Φ a) U))
/-- Restriction homomorphism on `DirectSumSkyscraperSec`. -/
@[expose] def directSumSkyscraperMap {U V : S.AffineEtale} (f : V ⟶ U) :
    DirectSumSkyscraperSec Φ U →+ DirectSumSkyscraperSec Φ V := AddMonoidHom.mk' (fun s ↦ by
  classical
  exact Finsupp.onFinset ((s.support.image Sigma.fst).sigma
    fun a ↦ @Finset.univ _ (Fintype.ofFinite (affPtFib (Φ a) V)))
    (fun p ↦ s ⟨p.1, affPtMap (Φ p.1) f p.2⟩) fun p hp ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hp, rfl⟩, @Finset.mem_univ _
        (Fintype.ofFinite _) _⟩) fun _ _ ↦ Finsupp.ext fun _ ↦ rfl

/-- Evaluation of `directSumSkyscraperMap`. -/
@[simp] lemma directSumSkyscraperMap_apply {U V : S.AffineEtale} (f : V ⟶ U) (s) (a : I) (u) :
    directSumSkyscraperMap Φ hfin f s ⟨a, u⟩ = s ⟨a, affPtMap (Φ a) f u⟩ := by
  simp [directSumSkyscraperMap]

/-- Underlying presheaf of `directSumSkyscraper Φ hfin` on `S.AffineEtaleᵒᵖ`. -/
@[expose] def directSumSkyscraperPresheaf : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (DirectSumSkyscraperSec Φ U.unop)
  map f := AddCommGrpCat.ofHom (directSumSkyscraperMap Φ hfin f.unop)
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (s : DirectSumSkyscraperSec Φ _) ↦
    Finsupp.ext fun ⟨a, u⟩ ↦ congrArg (fun v ↦ s ⟨a, v⟩) (affPtMap_id _ _ u)
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (s : DirectSumSkyscraperSec Φ _) ↦
    Finsupp.ext fun ⟨a, u⟩ ↦ congrArg (fun v ↦ s ⟨a, v⟩) (affPtMap_comp _ _ _ u)

/-- `directSumSkyscraperPresheaf Φ hfin` is an abelian sheaf on `S.AffineEtale`. -/
theorem isSheaf_directSumSkyscraper :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology S) (directSumSkyscraperPresheaf Φ hfin) := by
  classical
  have := preservesPullbacks_affineEtaleSpec S
  refine fun E V R hR ↦ (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff R.arrows _).mp
    (fun x hx ↦ ?_) (op E)
  let toS {W : S.AffineEtale} (s : (directSumSkyscraperPresheaf Φ hfin ⋙
      forget AddCommGrpCat.{u}).obj (op W)) : DirectSumSkyscraperSec Φ W := s
  have hlift (a : I) (v : affPtFib (Φ a) V) :
      ∃ (W : S.AffineEtale) (f : W ⟶ V), R f ∧ ∃ w, affPtMap (Φ a) f w = v :=
    let ⟨_, _, ⟨W, f, h, hfR, hfac⟩, y, hy⟩ := (Φ a).jointly_surjective _
      ((Functor.IsDenseSubsite.functorPushforward_mem_iff (G := Scheme.AffineEtale.Spec S)
        (J := Scheme.AffineEtale.topology S) (K := S.smallEtaleTopology)).mpr hR) v
    ⟨W, f, hfR, (Φ a).fiber.map h y,
      (ConcreteCategory.comp_apply ((Φ a).fiber.map h) _ y).symm.trans
        ((ConcreteCategory.congr_hom ((Φ a).fiber.map_comp _ _).symm y).trans (hfac ▸ hy))⟩
  choose W₀ f₀ hf₀ w₀ hw₀ using hlift
  have hcompat {a : I} {W₁ W₂ : S.AffineEtale} {f₁ : W₁ ⟶ V} {f₂ : W₂ ⟶ V} (hf₁ : R f₁)
      (hf₂ : R f₂) {w₁ w₂} (heq : affPtMap (Φ a) f₁ w₁ = affPtMap (Φ a) f₂ w₂) :
      toS (x f₁ hf₁) ⟨a, w₁⟩ = toS (x f₂ hf₂) ⟨a, w₂⟩ :=
    let ⟨p, hp₁, hp₂⟩ := exists_type_pullback (Scheme.AffineEtale.Spec S ⋙ (Φ a).fiber) f₁ f₂ heq
    hp₁ ▸ hp₂ ▸ congrArg (fun s : DirectSumSkyscraperSec Φ _ ↦ s ⟨a, p⟩)
      (hx (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hf₁ hf₂ pullback.condition)
  obtain ⟨ι, _, Wi, fi, hfiR, hcov⟩ := exists_finite_affineEtale_subcover hR
  let t : DirectSumSkyscraperSec Φ V := Finsupp.onFinset (((@Finset.univ _
      (Fintype.ofFinite ι)).biUnion fun i ↦ (toS (x (fi i) (hfiR i))).support.image Sigma.fst).sigma
      fun a ↦ @Finset.univ _ (Fintype.ofFinite (affPtFib (Φ a) V)))
    (fun p ↦ toS (x (f₀ p.1 p.2) (hf₀ p.1 p.2)) ⟨p.1, w₀ p.1 p.2⟩) fun ⟨a, v⟩ hne ↦
      let ⟨i, w, hw⟩ := affPtFib_lift_ofArrows (Φ a) fi hcov v
      Finset.mem_sigma.mpr ⟨Finset.mem_biUnion.mpr ⟨i, @Finset.mem_univ _ (Fintype.ofFinite _) i,
        Finset.mem_image.mpr ⟨⟨a, w⟩, Finsupp.mem_support_iff.mpr fun h0 ↦ hne <|
          (hcompat _ (hfiR i) ((hw₀ a v).trans hw.symm)).trans h0, rfl⟩⟩,
        @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  refine ⟨t, fun _ f hf ↦ Finsupp.ext fun ⟨a, w⟩ ↦ (directSumSkyscraperMap_apply Φ hfin f t a w)
      |>.trans <| Finsupp.onFinset_apply.trans (hcompat _ hf (hw₀ a _)),
    fun t' ht' ↦ Finsupp.ext fun ⟨a, v⟩ ↦ by
      rw [show t ⟨a, v⟩ = _ from Finsupp.onFinset_apply]
      have h1 := congrArg (fun s : DirectSumSkyscraperSec Φ _ ↦ s ⟨a, w₀ a v⟩) (ht' _ (hf₀ a v))
      change directSumSkyscraperMap Φ hfin (f₀ a v) (toS t') ⟨a, w₀ a v⟩ = _ at h1
      rwa [directSumSkyscraperMap_apply, hw₀ a v] at h1⟩

/-- Direct sum of `ℤ`-skyscrapers at `Φ : I → S.smallEtaleTopology.Point` on `S.AffineEtale`. -/
@[expose] def directSumSkyscraper : Sheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u} :=
  ⟨directSumSkyscraperPresheaf Φ hfin, isSheaf_directSumSkyscraper Φ hfin⟩

private def cechConsIso {S : Scheme.{u}} {V : S.AffineEtale} {ι : Type u}
    (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V) {m : ℕ} (i : ι) (k : Fin (m + 1) → ι) :
    (∏ᶜ fun j : Fin (m + 2) ↦ Over.mk (f (Fin.cons (α := fun _ ↦ ι) i k j)) : Over V) ≅
      Over.mk (f i) ⨯ (∏ᶜ fun j : Fin (m + 1) ↦ Over.mk (f (k j)) : Over V) :=
  let F : Fin (m + 2) → Over V := fun j ↦ Over.mk (f (Fin.cons (α := fun _ ↦ ι) i k j))
  let G : Fin (m + 1) → Over V := fun j ↦ Over.mk (f (k j))
  let h : (∏ᶜ F) ⟶ Over.mk (f i) ⨯ (∏ᶜ G) := prod.lift (Pi.π F 0) (Pi.lift fun j ↦ Pi.π F j.succ)
  let invM : Over.mk (f i) ⨯ (∏ᶜ G) ⟶ (∏ᶜ F) := Pi.lift (Fin.cases
    (motive := fun j ↦ Over.mk (f i) ⨯ (∏ᶜ G) ⟶ F j) prod.fst fun j ↦ prod.snd ≫ Pi.π G j)
  { hom := h, inv := invM
    hom_inv_id := Limits.Pi.hom_ext _ _ fun j ↦ Fin.cases
      ((Category.assoc ..).trans <| (congrArg (h ≫ ·) (Pi.lift_comp_π _ 0)).trans <|
        (prod.lift_fst _ _).trans (Category.id_comp _).symm)
      (fun j' ↦ (Category.assoc ..).trans <| (congrArg (h ≫ ·) (Pi.lift_comp_π _ j'.succ)).trans <|
        (prod.lift_snd_assoc ..).trans <| (Pi.lift_comp_π _ j').trans (Category.id_comp _).symm) j
    inv_hom_id := prod.hom_ext
      ((Category.assoc ..).trans <| (congrArg (invM ≫ ·) (prod.lift_fst _ _)).trans <|
        (Pi.lift_comp_π _ 0).trans (Category.id_comp _).symm)
      (Limits.Pi.hom_ext _ _ fun j ↦ (Category.assoc ..).trans <|
        (Category.assoc invM _ _).trans <| (congrArg (invM ≫ ·) (prod.lift_snd_assoc ..)).trans <|
        (congrArg (invM ≫ ·) (Pi.lift_comp_π _ j)).trans <|
        (Pi.lift_comp_π _ j.succ).trans (Category.id_comp _).symm) }

private lemma existsUnique_cechCons_fiber {S : Scheme.{u}} (Φ : S.smallEtaleTopology.Point.{u})
    {V : S.AffineEtale} {ι : Type u} {W : ι → S.AffineEtale} (f : ∀ i, W i ⟶ V) {m : ℕ}
    (i : ι) (k : Fin (m + 1) → ι) (w : affPtFib Φ (W i))
    (u : affPtFib Φ (∏ᶜ fun j : Fin (m + 1) ↦ Over.mk (f (k j)) : Over V).left)
    (hwu : affPtMap Φ (f i) w =
      affPtMap Φ (∏ᶜ fun j : Fin (m + 1) ↦ Over.mk (f (k j)) : Over V).hom u) :
    ∃! q : affPtFib Φ (∏ᶜ fun j : Fin (m + 2) ↦
        Over.mk (f (Fin.cons (α := fun _ ↦ ι) i k j)) : Over V).left,
      affPtMap Φ (Over.Hom.left (Pi.π (fun j : Fin (m + 2) ↦
        Over.mk (f (Fin.cons (α := fun _ ↦ ι) i k j))) 0)) q = w ∧
      affPtMap Φ (Over.Hom.left (Pi.lift fun j : Fin (m + 1) ↦ Pi.π (fun j' : Fin (m + 2) ↦
        Over.mk (f (Fin.cons (α := fun _ ↦ ι) i k j'))) j.succ)) q = u := by
  have := preservesPullbacks_affineEtaleSpec S
  let F : Fin (m + 2) → Over V := fun j ↦ Over.mk (f (Fin.cons (α := fun _ ↦ ι) i k j))
  let hpb := ((Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
    (prodIsProd (Over.mk (f i)) (∏ᶜ fun j : Fin (m + 1) ↦ Over.mk (f (k j)) : Over V))).map
    (Scheme.AffineEtale.Spec S)).map Φ.fiber
  let e := ((Scheme.AffineEtale.Spec S ⋙ Φ.fiber).mapIso ((Over.forget V).mapIso
    (cechConsIso W f i k)) ≪≫ hpb.isoPullback ≪≫ Types.pullbackIsoPullback _ _).toEquiv
  have h1 (q) : (e q).1.1 = affPtMap Φ (Over.Hom.left (Pi.π F 0)) q :=
    ((Types.pullbackIsoPullback_hom_fst ..).trans (ConcreteCategory.congr_hom
      hpb.isoPullback_hom_fst _)).trans <| (affPtMap_comp Φ _ (Over.Hom.left prod.fst) q).symm.trans
      (congrArg (fun m ↦ affPtMap Φ m q) (congrArg Over.Hom.left (prod.lift_fst _ _)))
  have h2 (q) : (e q).1.2 = affPtMap Φ (Over.Hom.left (Pi.lift fun j : Fin (m + 1) ↦
      Pi.π F j.succ)) q :=
    ((Types.pullbackIsoPullback_hom_snd ..).trans (ConcreteCategory.congr_hom
      hpb.isoPullback_hom_snd _)).trans <| (affPtMap_comp Φ _ (Over.Hom.left prod.snd) q).symm.trans
      (congrArg (fun m ↦ affPtMap Φ m q) (congrArg Over.Hom.left (prod.lift_snd _ _)))
  exact ⟨e.symm ⟨⟨w, u⟩, hwu⟩,
    ⟨(h1 _).symm.trans (congrArg (fun x ↦ x.1.1) (e.apply_symm_apply _)),
     (h2 _).symm.trans (congrArg (fun x ↦ x.1.2) (e.apply_symm_apply _))⟩, fun q ⟨hq1, hq2⟩ ↦
    e.injective <| Subtype.ext <| (Prod.ext ((h1 q).trans hq1) ((h2 q).trans hq2)).trans
      (congrArg Subtype.val (e.apply_symm_apply _)).symm⟩

/-- Positive-degree Čech exactness of `directSumSkyscraper Φ hfin` for every finite cover. -/
theorem cech_exact_directSumSkyscraper (V : S.AffineEtale) {ι : Type u} [Finite ι]
    (W : ι → S.AffineEtale) (f : ∀ i, W i ⟶ V)
    (hf : ⋃ i, Set.range (Spec.map (f i).left.unop).base = Set.univ) (n : ℕ) :
    ((cechComplexFunctor (fun i ↦ Over.mk (f i))).obj
      ((Over.forget V).op ⋙ (directSumSkyscraper Φ hfin).obj)).ExactAt (n + 1) := by
  classical
  have : Fintype ι := .ofFinite ι; have := preservesPullbacks_affineEtaleSpec S
  let Uf : ι → Over V := fun i ↦ Over.mk (f i); let ch := @ConcreteCategory.congr_hom
  let C := cechComplexFunctor (A := AddCommGrpCat.{u}) Uf
  let P := (Over.forget V).op ⋙ (directSumSkyscraper Φ hfin).obj
  let Wk {m : ℕ} (k : Fin (m + 1) → ι) : Over V := ∏ᶜ fun j ↦ Uf (k j)
  let face {m : ℕ} (k' : Fin (m + 2) → ι) (r : Fin (m + 2)) : Wk k' ⟶ Wk (k' ∘ r.succAbove) :=
    Pi.lift fun x ↦ Pi.π (fun j ↦ Uf (k' j)) (r.succAbove x)
  let π₀ {m} {k : Fin (m + 1) → ι} (i : ι) : Wk (Fin.cons i k) ⟶ Uf i := Pi.π _ 0
  let πs {m} (i) (k : Fin (m + 1) → ι) : Wk (Fin.cons i k) ⟶ Wk k := Pi.lift fun j ↦ Pi.π _ j.succ
  choose i₀ w₀ hw₀ using fun (a : I) (v : affPtFib (Φ a) V) ↦ affPtFib_lift_ofArrows (Φ a) f hf v
  let liftPt (a : I) {m : ℕ} (k : Fin (m + 1) → ι) (u : affPtFib (Φ a) (Wk k).left) :
      affPtFib (Φ a) (Wk (Fin.cons (i₀ a (affPtMap (Φ a) (Wk k).hom u)) k)).left :=
    (existsUnique_cechCons_fiber (Φ a) f _ k (w₀ a _) u (hw₀ a _)).choose
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]; intro z hz
  let toSec {X : Over V} (s : P.obj (op X)) : DirectSumSkyscraperSec Φ X.left := s
  let zK {m : ℕ} (w : (C.obj P).X m) (k : Fin (m + 1) → ι) :=
    toSec (Pi.π (fun k' : Fin (m + 1) → ι ↦ P.obj (op (Wk k'))) k w)
  let suppA := Finset.univ.biUnion fun k : Fin (n + 2) → ι ↦ (zK z k).support.image Sigma.fst
  let yF (k : Fin (n + 1) → ι) : P.obj (op (Wk k)) :=
    Finsupp.onFinset (suppA.sigma fun _ ↦ @Finset.univ _ (Fintype.ofFinite _))
      (fun ⟨a, u⟩ ↦ zK z (Fin.cons (i₀ a (affPtMap (Φ a) (Wk k).hom u)) k) ⟨a, liftPt a k u⟩)
      fun ⟨a, u⟩ hne ↦ Finset.mem_sigma.mpr ⟨Finset.mem_biUnion.mpr ⟨Fin.cons _ k,
        Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨a, liftPt a k u⟩,
          Finsupp.mem_support_iff.mpr hne, rfl⟩⟩, @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  let y : (C.obj P).X n := (piIso _).hom yF; refine ⟨y, pi_ext fun (k : Fin (n + 2) → ι) ↦ ?_⟩
  change zK ((C.obj P).d n (n + 1) y) k = zK z k; refine Finsupp.ext fun ⟨a, u⟩ ↦ ?_
  let v := affPtMap (Φ a) (Wk k).hom u; let i := i₀ a v; let q := liftPt a k u
  have ⟨hq0, h0⟩ := (existsUnique_cechCons_fiber (Φ a) f i k (w₀ a v) u (hw₀ a v)).choose_spec.1
  have hπEq : ∀ {k₁ k₂ : Fin (n + 2) → ι} (hk : k₁ = k₂) (j : Fin (n + 2)),
      (eqToIso (congrArg Wk hk)).hom ≫ Pi.π (fun j' ↦ Uf (k₂ j')) j =
        Pi.π (fun j' ↦ Uf (k₁ j')) j ≫ eqToHom (by rw [hk]) := by rintro _ _ rfl _; simp
  have hzK_eq' : ∀ {k₁ k₂ : Fin (n + 2) → ι} (hk : k₁ = k₂) (p : affPtFib (Φ a) (Wk k₁).left),
      zK z k₁ ⟨a, p⟩ = zK z k₂ ⟨a, affPtMap (Φ a) (eqToIso (congrArg Wk hk)).hom.left p⟩ := by
    rintro _ _ rfl _; simp
  let cF : Fin (n + 3) → Over V := fun j ↦ Uf (Fin.cons (α := fun _ ↦ ι) i k j)
  have hπ_eq {j₁ j₂ : Fin (n + 3)} (hj : j₁ = j₂) :
      Pi.π cF j₁ ≫ eqToHom (congrArg cF hj) = Pi.π cF j₂ := by subst hj; exact Category.comp_id _
  have hfac (r : Fin (n + 2)) :
      zK z (Fin.cons i k ∘ r.succ.succAbove) ⟨a, affPtMap (Φ a) (face (Fin.cons i k) r.succ).left
        q⟩ = zK z (Fin.cons (i₀ a (affPtMap (Φ a) (Wk (k ∘ r.succAbove)).hom
          (affPtMap (Φ a) (face k r).left u))) (k ∘ r.succAbove))
          ⟨a, liftPt a (k ∘ r.succAbove) (affPtMap (Φ a) (face k r).left u)⟩ := by
    let fr := face k r; let fr'' := face (Fin.cons i k) r.succ
    have hv : affPtMap (Φ a) (Wk (k ∘ r.succAbove)).hom (affPtMap (Φ a) fr.left u) = v :=
      (affPtMap_comp ..).symm.trans (congrArg (fun m ↦ affPtMap (Φ a) m u) (Over.w fr))
    have hcons : Fin.cons i k ∘ r.succ.succAbove = Fin.cons i (k ∘ r.succAbove) :=
      funext (Fin.cases rfl fun j ↦ by simp [Fin.succ_succAbove_succ, Fin.cons_succ])
    let eqI := eqToIso (congrArg Wk hcons)
    have hcomp : (fr'' ≫ eqI.hom) ≫ πs i (k ∘ r.succAbove) = πs i k ≫ fr := Limits.Pi.hom_ext _ _
      fun x ↦ (Category.assoc ..).trans <| (Category.assoc ..).trans <|
        (congrArg (fr'' ≫ eqI.hom ≫ ·) (Pi.lift_comp_π _ x)).trans <|
        (congrArg (fr'' ≫ ·) (hπEq hcons x.succ)).trans <|
        (Pi.lift_comp_π_assoc _ x.succ _).trans <| (hπ_eq (Fin.succ_succAbove_succ r x)).trans <|
        (Pi.lift_comp_π (fun j ↦ Pi.π cF j.succ) (r.succAbove x)).symm.trans <|
        (congrArg (πs i k ≫ ·) (Pi.lift_comp_π (fun y ↦ Pi.π (fun j ↦ Uf (k j)) (r.succAbove y))
          x).symm).trans (Category.assoc ..).symm
    have h0_eq : (fr'' ≫ eqI.hom) ≫ π₀ i = π₀ i :=
      (Category.assoc ..).trans <| (congrArg (fr'' ≫ ·) (hπEq hcons 0)).trans <|
        (Pi.lift_comp_π_assoc _ 0 _).trans (hπ_eq (Fin.succ_succAbove_zero r))
    let hEx := existsUnique_cechCons_fiber (Φ a) f i (k ∘ r.succAbove) (w₀ a v)
      (affPtMap (Φ a) fr.left u) (hv.symm ▸ hw₀ a v)
    have hq_eq : affPtMap (Φ a) (fr'' ≫ eqI.hom).left q = hEx.choose := hEx.unique
      ⟨(affPtMap_comp (Φ a) (fr'' ≫ eqI.hom).left (π₀ i).left q).symm.trans <|
          (congrArg (fun m ↦ affPtMap (Φ a) m q) (congrArg Over.Hom.left h0_eq)).trans hq0,
        (affPtMap_comp (Φ a) (fr'' ≫ eqI.hom).left (πs i (k ∘ r.succAbove)).left q).symm.trans <|
          (congrArg (fun m ↦ affPtMap (Φ a) m q) (congrArg Over.Hom.left hcomp)).trans <|
          (affPtMap_comp (Φ a) (πs i k).left fr.left q).trans
            (congrArg (affPtMap (Φ a) fr.left) h0)⟩ hEx.choose_spec.1
    rw [(hzK_eq' hcons _).trans (congrArg (fun p ↦ zK z _ ⟨a, p⟩)
      ((affPtMap_comp (Φ a) fr''.left eqI.hom.left q).symm.trans hq_eq))]
    let k' := k ∘ r.succAbove; let u' := affPtMap (Φ a) fr.left u
    have hV : ∀ {v₁ v₂ : affPtFib (Φ a) V} (_ : v₁ = v₂)
        (hw₁ : affPtMap (Φ a) (f (i₀ a v₁)) (w₀ a v₁) = affPtMap (Φ a) (Wk k').hom u')
        (hw₂ : affPtMap (Φ a) (f (i₀ a v₂)) (w₀ a v₂) = affPtMap (Φ a) (Wk k').hom u'),
        zK z (Fin.cons (i₀ a v₁) k') ⟨a, (existsUnique_cechCons_fiber (Φ a) f _ k' _ u'
          hw₁).choose⟩ = zK z (Fin.cons (i₀ a v₂) k') ⟨a, (existsUnique_cechCons_fiber (Φ a) f _
            k' _ u' hw₂).choose⟩ := by rintro _ _ rfl _ _; rfl
    exact hV hv.symm (hv.symm ▸ hw₀ a v) (hw₀ a _)
  have hd_eval {m : ℕ} (w : (C.obj P).X m) (k' : Fin (m + 2) → ι) (q') :
      zK ((C.obj P).d m (m + 1) w) k' ⟨a, q'⟩ = ∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) *
        zK w (k' ∘ r.succAbove) ⟨a, affPtMap (Φ a) (face k' r).left q'⟩ := by
    let ev : DirectSumSkyscraperSec Φ (Wk k').left →+ ℤ :=
      AddMonoidHom.mk' (fun s ↦ s ⟨a, q'⟩) fun _ _ ↦ rfl
    have h := (ConcreteCategory.comp_apply ((C.obj P).d m (m + 1)) _ w).symm.trans <|
      (ch (cechComplexFunctor_obj_d_comp_π Uf P m k') w).trans <|
        (DFunLike.congr_fun (map_sum AddCommGrpCat.homAddEquiv _ _) w).trans
          (AddMonoidHom.finsetSum_apply _ _ w)
    refine (congrArg ev h).trans <| (map_sum ev _ _).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    change ((-1 : ℤ) ^ (r : ℕ) • directSumSkyscraperMap Φ hfin (face k' r).left
      (zK w (k' ∘ r.succAbove))) ⟨a, q'⟩ = _
    rw [Finsupp.smul_apply, directSumSkyscraperMap_apply, zsmul_eq_mul, Int.cast_id]
  have h0_term : zK z (Fin.cons i k ∘ Fin.succAbove 0)
      ⟨a, affPtMap (Φ a) (face (Fin.cons i k) 0).left q⟩ = zK z k ⟨a, u⟩ := by
    have hk0 : Fin.cons i k ∘ Fin.succAbove 0 = k := funext fun j ↦ by simp
    have hf0 : face (Fin.cons i k) 0 ≫ (eqToIso (congrArg Wk hk0)).hom = πs i k :=
      Limits.Pi.hom_ext _ _ fun x ↦ (Category.assoc ..).trans <|
        (congrArg (face (Fin.cons i k) 0 ≫ ·) (hπEq hk0 x)).trans <|
        (Pi.lift_comp_π_assoc _ x _).trans <| (hπ_eq (congrFun Fin.succAbove_zero x)).trans
          (Pi.lift_comp_π (fun j ↦ Pi.π cF j.succ) x).symm
    exact (hzK_eq' hk0 _).trans <| congrArg (fun p ↦ zK z k ⟨a, p⟩) ((affPtMap_comp ..).symm.trans
      <| (congrArg (fun m ↦ affPtMap (Φ a) m q) (congrArg Over.Hom.left hf0)).trans h0)
  have hdz0 : zK ((C.obj P).d (n + 1) (n + 2) z) (Fin.cons i k) ⟨a, q⟩ = 0 :=
    let πC := Pi.π (fun k' : Fin (n + 3) → ι ↦ P.obj (op (Wk k'))) (Fin.cons i k)
    congrArg (fun s : DirectSumSkyscraperSec Φ _ ↦ s ⟨a, q⟩) ((congrArg πC hz).trans (map_zero _))
  rw [hd_eval z _ q, Fin.sum_univ_succ, h0_term, Fin.val_zero, pow_zero, one_mul] at hdz0
  have hneg : ∑ r : Fin (n + 2), (-1 : ℤ) ^ (r.succ : ℕ) * zK z (Fin.cons i k ∘ r.succ.succAbove)
      ⟨a, affPtMap (Φ a) (face (Fin.cons i k) r.succ).left q⟩ =
      - zK ((C.obj P).d n (n + 1) y) k ⟨a, u⟩ := by
    rw [hd_eval y k u, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hyr := (congrArg (fun s : DirectSumSkyscraperSec Φ _ ↦ s ⟨a, affPtMap (Φ a) (face k r).left
      u⟩) (piIso_hom_π (fun k' ↦ P.obj (op (Wk k'))) yF (k ∘ r.succAbove))).trans
        (Finsupp.onFinset_apply.trans (hfac r).symm)
    exact (congrArg (· * _) (by rw [Fin.val_succ, pow_succ, mul_neg_one])).trans <|
      (neg_mul _ _).trans (congrArg (fun t ↦ -((-1 : ℤ) ^ (r : ℕ) * t)) hyr.symm)
  exact (sub_eq_zero.mp ((sub_eq_add_neg _ _).trans ((congrArg (_ + ·) hneg.symm).trans hdz0))).symm

/-- Direct sums of `ℤ`-skyscrapers with finite affine étale fibers are acyclic on `AffineEtale`. -/
theorem subsingleton_H'_succ_directSumSkyscraper (q : ℕ) (V : S.AffineEtale) :
    Subsingleton ((directSumSkyscraper Φ hfin).H' (q + 1) V) :=
  subsingleton_H'_succ_affineEtale_of_cech_exact _ (fun V' _ _ W f hf ↦
    (quasiIso_cechAugmentation_iff _ _ _).mpr ⟨(quasiIsoAt_cechAugmentation_zero_iff _ _ _).mp
      (quasiIsoAt_zero_cechAugmentation_of_cover _ W f hf),
      cech_exact_directSumSkyscraper Φ hfin V' W f hf⟩) q V
end DirectSumSkyscraper
end CartanCechCriterion
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
