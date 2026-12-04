module

public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Serre Finiteness and Base Change for Projective Schemes

This module establishes Grothendieck–Serre cohomology finiteness for coherent sheaves on
projective schemes over Noetherian commutative rings (`IsProjectiveOver`), together with
base-change stability of `IsProjectiveOver` over affine bases.

## Main declarations

* `PaperLib.AlgebraicGeometry.finite_cohomology_projSymmetricAlgebra`: Serre finiteness on
  `Proj (Sym_R (Fin (n + 2) → R))` for any quasi-coherent sheaf of finite type over a Noetherian
  ring `R`.
* `PaperLib.AlgebraicGeometry.finite_cohomology_of_isProjectiveOver`: Serre finiteness on any
  scheme `Z` projective over a Noetherian ring `R`.
* `PaperLib.AlgebraicGeometry.isProjectiveOver_baseChange`: stability of `IsProjectiveOver` under
  base change along `Spec S ⟶ Spec R`.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. 61 (1955), 197–278.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.2.
-/

public section

open CategoryTheory Limits ZeroObject MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

section ListBiprodHelper

variable {X : Scheme.{u}}

/-- Finite direct sum of a list of `𝒪_X`-modules. -/
private def listBiprod : List X.Modules → X.Modules
  | [] => 0
  | L :: ls => L ⊞ listBiprod ls

private lemma isQuasicoherent_listBiprod :
    ∀ ls : List X.Modules, (∀ L ∈ ls, L.IsQuasicoherent) → (listBiprod ls).IsQuasicoherent
  | [], _ => by
      have : (0 : X.Modules).IsFinitePresentation :=
        ObjectProperty.prop_zero (SheafOfModules.isFinitePresentation X.ringCatSheaf)
      exact SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (0 : X.Modules)
  | L :: ls, h => by
      have : L.IsQuasicoherent := h L (List.mem_cons_self ..)
      have := isQuasicoherent_listBiprod ls fun L' hL' ↦ h L' (List.mem_cons_of_mem _ hL')
      exact Scheme.Modules.isQuasicoherent_biprod L (listBiprod ls)

private lemma isFiniteType_listBiprod :
    ∀ ls : List X.Modules, (∀ L ∈ ls, L.IsFiniteType) → (listBiprod ls).IsFiniteType
  | [], _ => by
      have : (0 : X.Modules).IsFinitePresentation :=
        ObjectProperty.prop_zero (SheafOfModules.isFinitePresentation X.ringCatSheaf)
      exact SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (0 : X.Modules)
  | L :: ls, h => by
      have : L.IsFiniteType := h L (List.mem_cons_self ..)
      have := isFiniteType_listBiprod ls fun L' hL' ↦ h L' (List.mem_cons_of_mem _ hL')
      exact Scheme.Modules.isFiniteType_biprod L (listBiprod ls)

private lemma finite_cohomology_listBiprod {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    (q : ℕ) :
    ∀ ls : List X.Modules,
      (∀ L ∈ ls, Module.Finite R (Scheme.Modules.Cohomology L q)) →
        Module.Finite R (Scheme.Modules.Cohomology (listBiprod ls) q) := by
  intro ls
  induction ls with
  | nil =>
      intro _
      change Module.Finite R (Scheme.Modules.Cohomology (0 : X.Modules) q)
      have hz : IsZero ((Scheme.Modules.cohomologyFunctor X q).obj (0 : X.Modules)) :=
        Functor.map_isZero _ (isZero_zero X.Modules)
      have : Subsingleton (Scheme.Modules.Cohomology (0 : X.Modules) q) :=
        Subsingleton.intro fun a b ↦ by
          have ha := congrArg (fun f ↦ f a) (hz.eq_of_src (𝟙 _) 0)
          have hb := congrArg (fun f ↦ f b) (hz.eq_of_src (𝟙 _) 0)
          exact ha.trans hb.symm
      exact Module.Finite.of_finite
  | cons L ls ih =>
      intro h
      have : Module.Finite R (Scheme.Modules.Cohomology L q) := h L (List.mem_cons_self ..)
      have := ih fun L' hL' ↦ h L' (List.mem_cons_of_mem _ hL')
      exact Scheme.Modules.finite_cohomology_biprod (R := R) (M := L) (N := listBiprod ls) q

/-- Morphism from `listBiprod` assembled from a list of `(L, f : L ⟶ M)` pairs. -/
private def listBiprodDesc {M : X.Modules} :
    (l : List (Σ L : X.Modules, L ⟶ M)) → listBiprod (l.map Sigma.fst) ⟶ M
  | [] => 0
  | ⟨_, f⟩ :: l => biprod.desc f (listBiprodDesc l)

private lemma mem_range_listBiprodDesc_app {M : X.Modules} (U : X.Opens) :
    ∀ (l : List (Σ L : X.Modules, L ⟶ M)) (p : Σ L : X.Modules, L ⟶ M) (_ : p ∈ l)
      (x : Γ(p.1, U)),
      (p.2.app U) x ∈ Set.range ((listBiprodDesc l).app U)
  | [], _, hp, _ => by simp at hp
  | ⟨L, f⟩ :: l, p, hp, x => by
      rcases List.mem_cons.mp hp with rfl | hpl
      · refine ⟨(biprod.inl : L ⟶ L ⊞ listBiprod (l.map Sigma.fst)).app U x, ?_⟩
        have hcomp :
            (biprod.inl : L ⟶ L ⊞ listBiprod (l.map Sigma.fst)) ≫
              listBiprodDesc (⟨L, f⟩ :: l) = f := biprod.inl_desc f (listBiprodDesc l)
        exact congrArg (fun g : L ⟶ M ↦ g.app U x) hcomp
      · obtain ⟨y, hy⟩ := mem_range_listBiprodDesc_app U l p hpl x
        refine ⟨(biprod.inr : listBiprod (l.map Sigma.fst) ⟶
            L ⊞ listBiprod (l.map Sigma.fst)).app U y, ?_⟩
        have hcomp :
            (biprod.inr : listBiprod (l.map Sigma.fst) ⟶ L ⊞ listBiprod (l.map Sigma.fst)) ≫
              listBiprodDesc (⟨L, f⟩ :: l) = listBiprodDesc l :=
          biprod.inr_desc f (listBiprodDesc l)
        exact (congrArg (fun g : listBiprod (l.map Sigma.fst) ⟶ M ↦ g.app U y) hcomp).trans hy

/-- A morphism of quasi-coherent sheaves that is surjective on sections over an affine open cover
is an epimorphism. -/
private lemma epi_of_surjective_on_affineCover {Q M : X.Modules} [Q.IsQuasicoherent]
    [M.IsQuasicoherent] (φ : Q ⟶ M) {κ : Type*} {U : κ → X.Opens}
    (hU_aff : ∀ i, IsAffineOpen (U i))
    (hU_top : ⨆ i, U i = ⊤) (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  have : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro V s x hx
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hU_top.symm ▸ Opens.mem_top x)
    obtain ⟨r, hrV, hxr⟩ := (hU_aff i).exists_basicOpen_le ⟨x, hx⟩ hxi
    have hD_le : X.basicOpen r ≤ U i := X.basicOpen_le r
    have := (hU_aff i).isLocalization_basicOpen r
    have := Q.isLocalizedModule_basicOpenRestrict (hU_aff i) r
    have := M.isLocalizedModule_basicOpenRestrict (hU_aff i) r
    have hs' : Function.Surjective (φ.app (X.basicOpen r)) := by
      intro m
      obtain ⟨⟨m₀, s⟩, hm₀⟩ :=
        IsLocalizedModule.surj (.powers r) (M.basicOpenRestrict r) m
      obtain ⟨k, hk⟩ := s.2
      obtain ⟨q₀, hq₀⟩ := hsurj i m₀
      have hcomm : (φ.app (X.basicOpen r)) (Q.basicOpenRestrict r q₀) =
          M.basicOpenRestrict r (φ.app (U i) q₀) := by
        rw [Scheme.Modules.basicOpenRestrict_apply, Scheme.Modules.basicOpenRestrict_apply]
        exact PresheafOfModules.naturality_apply φ.val (homOfLE hD_le).op q₀
      have hr_unit : IsUnit (X.presheaf.map (homOfLE hD_le).op r) :=
        IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen r)) r
      let u : Γ(X, X.basicOpen r)ˣ := hr_unit.unit
      refine ⟨(u⁻¹ ^ k : Γ(X, X.basicOpen r)) • Q.basicOpenRestrict r q₀, ?_⟩
      rw [Scheme.Modules.Hom.app_smul, hcomm, hq₀, ← hm₀]
      have hpow : s • m = (u ^ k : Γ(X, X.basicOpen r)) • m := by
        rw [Submonoid.smul_def, ← hk]
        change (X.presheaf.map (homOfLE hD_le).op (r ^ k)) • m = _
        rw [map_pow]
        rfl
      rw [hpow, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
    obtain ⟨q, hq⟩ := hs' (M.presheaf.map (homOfLE hrV).op s)
    exact ⟨X.basicOpen r, homOfLE hrV, ⟨q, hq⟩, hxr⟩
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Over a Noetherian ring, exactness of `A → B → C` with `A, C` finite implies `B` finite. -/
private lemma moduleFinite_of_exact {R : Type*} [CommRing R] [IsNoetherianRing R]
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [Module.Finite R A] [Module.Finite R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) : Module.Finite R B := by
  have : Module.Finite R (LinearMap.ker g) := by
    rw [LinearMap.exact_iff.mp h]
    exact Module.Finite.range f
  have : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- Abstract cohomology finiteness transfer along an epimorphism `φ : Q ⟶ N` on a scheme over a
Noetherian ring `R`. -/
private lemma moduleFinite_cohomology_of_epi {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {Q N : X.Modules} (φ : Q ⟶ N) [Epi φ] (r : ℕ)
    [Module.Finite R (Scheme.Modules.Cohomology Q r)]
    [Module.Finite R (Scheme.Modules.Cohomology (kernel φ) (r + 1))] :
    Module.Finite R (Scheme.Modules.Cohomology N r) := by
  have : Module.Finite R
      (Scheme.Modules.Cohomology (ShortComplex.kernelSequence φ).X₂ r) := ‹_›
  have : Module.Finite R
      (Scheme.Modules.Cohomology (ShortComplex.kernelSequence φ).X₁ (r + 1)) := ‹_›
  exact moduleFinite_of_exact
    (Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X
      (TauCeti.kernelSequence_shortExact φ) r)

private lemma isQuasicoherent_of_isFinitePresentation {X : Scheme.{u}} {M : X.Modules}
    (h : M.IsFinitePresentation) : M.IsQuasicoherent :=
  have : M.IsFinitePresentation := h
  inferInstance

private lemma isFiniteType_of_isFinitePresentation {X : Scheme.{u}} {M : X.Modules}
    (h : M.IsFinitePresentation) : M.IsFiniteType :=
  have : M.IsFinitePresentation := h
  inferInstance

end ListBiprodHelper

section SerreFiniteness

variable {R : Type u} [CommRing R]

/-- Abstract identification of `SheafOfModules.unit X.ringCatSheaf` with `𝟙_ X.Modules` to avoid
unfolding concrete schemes during monoidal unit unification. -/
private def unitIsoMonoidal (X : Scheme.{u}) :
    SheafOfModules.unit X.ringCatSheaf ≅ 𝟙_ X.Modules :=
  Iso.refl _

/-- Abstractly, given a `ℤ`-indexed family `F : ℤ → X.Modules` with `𝟙_ ≅ F 0` and
`F a ⊗ F b ≅ F (a + b)`, we obtain `tensorPow (F 1) d ≅ F d`. -/
private def tensorPowFamilyIso {X : Scheme.{u}} (F : ℤ → X.Modules)
    (h₀ : 𝟙_ X.Modules ≅ F 0) (hadd : ∀ a b : ℤ, F a ⊗ F b ≅ F (a + b)) :
    ∀ d : ℕ, TauCeti.tensorPow (F 1) d ≅ F (d : ℤ)
  | 0 => h₀
  | d + 1 =>
      (MonoidalCategory.tensorIso (Iso.refl _) (tensorPowFamilyIso F h₀ hadd d)) ≪≫
        hadd 1 (d : ℤ) ≪≫
        eqToIso (congrArg F (by push_cast; ring))

/-- Abstract pairing `tensorPow (F 1) d ⊗ F (-d) ≅ 𝟙_`. -/
private def familyPairingIso {X : Scheme.{u}} (F : ℤ → X.Modules)
    (h₀ : 𝟙_ X.Modules ≅ F 0) (hadd : ∀ a b : ℤ, F a ⊗ F b ≅ F (a + b)) (d : ℕ) :
    TauCeti.tensorPow (F 1) d ⊗ F (-(d : ℤ)) ≅ 𝟙_ X.Modules :=
  MonoidalCategory.whiskerRightIso (tensorPowFamilyIso F h₀ hadd d) _ ≪≫
    hadd (d : ℤ) (-(d : ℤ)) ≪≫
    eqToIso (congrArg F (add_neg_cancel (d : ℤ))) ≪≫
    h₀.symm

/-- Cancellation iso `(M ⊗ Ld) ⊗ Lneg ≅ M` from a pairing `α : Ld ⊗ Lneg ≅ 𝟙_`. -/
private def cancelIsoOfPairing {X : Scheme.{u}} (M Ld Lneg : X.Modules)
    (α : Ld ⊗ Lneg ≅ 𝟙_ X.Modules) : (M ⊗ Ld) ⊗ Lneg ≅ M :=
  MonoidalCategory.associator M Ld Lneg ≪≫
    MonoidalCategory.whiskerLeftIso M α ≪≫
    MonoidalCategory.rightUnitor M

/-- Morphism `Lneg ⟶ M` induced by a global section `t ∈ Γ(M ⊗ Ld, ⊤)` and a pairing
`α : Ld ⊗ Lneg ≅ 𝟙_`. -/
private def homOfSectionPairing {X : Scheme.{u}} (M Ld Lneg : X.Modules)
    (α : Ld ⊗ Lneg ≅ 𝟙_ X.Modules) (t : Γ(M ⊗ Ld, ⊤)) : Lneg ⟶ M :=
  (MonoidalCategory.leftUnitor Lneg).inv ≫
    ((M ⊗ Ld).unitHomEquivTop.symm t ▷ Lneg) ≫
    (cancelIsoOfPairing M Ld Lneg α).hom

/-- Evaluation of `(λ_ L).inv` on a section `e` equals `1 ⊗ e`. -/
private lemma leftUnitor_inv_app_eq_tmulRight {X : Scheme.{u}} (L : X.Modules) {U : X.Opens}
    (e : Γ(L, U)) :
    (λ_ L).inv.app U e =
      Scheme.Modules.tmulRight (𝟙_ X.Modules) e ((1 : Γ(X, U)) : Γ(𝟙_ X.Modules, U)) := by
  let one : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
  let e' : (Scheme.Modules.sectionsFunctor U).obj L := e
  have h := congrArg (fun φ ↦ φ.hom ((1 : Γ(X, U)) ⊗ₜ e'))
    (Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor U) L)
  simp only [Scheme.Modules.sectionsFunctor_ε, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have hid : ((𝟙 (ModuleCat.of Γ(X, U) Γ(X, U)) ▷
      (Scheme.Modules.sectionsFunctor U).obj L).hom) ((1 : Γ(X, U)) ⊗ₜ e') =
      one ⊗ₜ[Γ(X, U)] e' :=
    LinearMap.rTensor_tmul _ _ _ _
  have h1 : (λ_ L).hom.app U (Scheme.Modules.tmulRight (𝟙_ X.Modules) e one) = e := by
    rw [Scheme.Modules.tmulRight_apply]
    exact (congrArg
      (fun z ↦ ((Scheme.Modules.sectionsFunctor U).map (λ_ L).hom).hom
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (𝟙_ X.Modules) L).hom z))
      hid.symm).trans (h.symm.trans (one_smul _ e'))
  conv_lhs => rw [← h1]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
    Scheme.Modules.Hom.id_app]
  rfl

/-- Evaluation of `(f ▷ L)` on `t ⊗ e` equals `f(t) ⊗ e`. -/
private lemma whiskerRight_app_tmulRight {X : Scheme.{u}} {F F' L : X.Modules} (f : F ⟶ F')
    {U : X.Opens} (e : Γ(L, U)) (t : Γ(F, U)) :
    (f ▷ L).app U (Scheme.Modules.tmulRight F e t) =
      Scheme.Modules.tmulRight F' e (f.app U t) := by
  rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) f L)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

/-- Evaluation of `(α_ F G H).hom` on `(t ⊗ e₁) ⊗ e₂` equals `t ⊗ (e₁ ⊗ e₂)`. -/
private lemma associator_hom_app_tmulRight {X : Scheme.{u}} (F G H : X.Modules) {U : X.Opens}
    (t : Γ(F, U)) (e₁ : Γ(G, U)) (e₂ : Γ(H, U)) :
    (α_ F G H).hom.app U
        (Scheme.Modules.tmulRight (F ⊗ G) e₂ (Scheme.Modules.tmulRight F e₁ t)) =
      Scheme.Modules.tmulRight F (Scheme.Modules.tmulRight G e₂ e₁) t := by
  rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply,
    Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  have h := congrArg (fun φ ↦ φ.hom ((t ⊗ₜ e₁) ⊗ₜ e₂))
    (Functor.LaxMonoidal.associativity (Scheme.Modules.sectionsFunctor U) F G H)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- Evaluation of `(β_ F G).hom` on `t ⊗ e` equals `e ⊗ t`. -/
private lemma braiding_hom_app_tmulRight {X : Scheme.{u}} (F G : X.Modules) {U : X.Opens}
    (t : Γ(F, U)) (e : Γ(G, U)) :
    (β_ F G).hom.app U (Scheme.Modules.tmulRight F e t) =
      Scheme.Modules.tmulRight G t e := by
  rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxBraided.braided (F := Scheme.Modules.sectionsFunctor U) F G)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans (congrArg _ (TensorProduct.comm_tmul _ _ _ t e))

/-- Abstract section-surjectivity criterion for `homOfSectionPairing`. -/
private lemma mem_range_homOfSectionPairing_app {X : Scheme.{u}} (M L Lneg : X.Modules)
    [L.IsInvertible] (d : ℕ) (α : TauCeti.tensorPow L d ⊗ Lneg ≅ 𝟙_ X.Modules)
    {U : X.Opens} (s : Γ(L, U)) (hs : U ≤ L.nonvanishingLocus s) (m : Γ(M, U))
    (t : Γ(M ⊗ TauCeti.tensorPow L d, ⊤))
    (ht : (M ⊗ TauCeti.tensorPow L d).presheaf.map U.leTop.op t =
      Scheme.Modules.tmulRight M (Scheme.Modules.tensorPowSection s d) m) :
    m ∈ Set.range ((homOfSectionPairing M (TauCeti.tensorPow L d) Lneg α t).app U) := by
  let Ld := TauCeti.tensorPow L d
  let β : Lneg ⊗ Ld ≅ 𝟙_ X.Modules := BraidedCategory.braiding Lneg Ld ≪≫ α
  obtain ⟨e_neg, he_neg⟩ :=
    (Scheme.Modules.bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus
      (F := Lneg) s hs d).2 (β.inv.app U (1 : Γ(X, U)))
  refine ⟨e_neg, ?_⟩
  have hα_eval : α.hom.app U
      (Scheme.Modules.tmulRight Ld e_neg (Scheme.Modules.tensorPowSection s d)) =
      (1 : Γ(X, U)) := by
    rw [← braiding_hom_app_tmulRight Lneg Ld e_neg (Scheme.Modules.tensorPowSection s d), he_neg]
    have hcomp : β.inv ≫ (β_ Lneg Ld).hom ≫ α.hom = 𝟙 _ := by
      simpa only [β, Iso.trans_hom] using β.inv_hom_id
    have happ :=
      congrArg (fun g : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ g.app U (1 : Γ(X, U))) hcomp
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at happ
    exact happ
  let φt : 𝟙_ X.Modules ⟶ M ⊗ Ld := (M ⊗ Ld).unitHomEquivTop.symm t
  have ht_app : φt.app U (1 : Γ(X, U)) =
      Scheme.Modules.tmulRight M (Scheme.Modules.tensorPowSection s d) m := by
    have h := Scheme.Modules.unitHomEquivTop_symm_val_app (M ⊗ Ld) t U (1 : Γ(X, U))
    rw [one_smul] at h
    exact h.trans ht
  dsimp only [homOfSectionPairing, cancelIsoOfPairing, Iso.trans_hom,
    MonoidalCategory.whiskerLeftIso_hom]
  change ((λ_ Lneg).inv ≫ (φt ▷ Lneg) ≫ (α_ M Ld Lneg).hom ≫ (M ◁ α.hom) ≫
    (ρ_ M).hom).app U e_neg = m
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [leftUnitor_inv_app_eq_tmulRight Lneg e_neg,
    whiskerRight_app_tmulRight φt e_neg (1 : Γ(X, U)), ht_app,
    associator_hom_app_tmulRight M Ld Lneg m (Scheme.Modules.tensorPowSection s d) e_neg,
    Scheme.Modules.whiskerLeft_app_tmulRight M α.hom _ m, hα_eval,
    Scheme.Modules.rightUnitor_hom_app_tmulRight M (1 : Γ(X, U)) m, one_smul]

/-- Abstract `HasWeakSheafify` helper to avoid unfolding concrete schemes in typeclass search. -/
private lemma hasWeakSheafify_over (X : Scheme.{u}) :
    ∀ Y : Opens X, HasWeakSheafify ((Opens.grothendieckTopology X).over Y) AddCommGrpCat.{u} :=
  inferInstance

/-- Identification of the monoidal tensor product `M ⊗ N` in `X.Modules` with
`TauCeti.SheafOfModules.tensorProduct X.sheaf M N`. -/
private def tensorIsoOfSheafProduct {X : Scheme.{u}} (M N : X.Modules) :
    M ⊗ N ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf M N :=
  SheafOfModules.tensorUnderlyingIso (R := X.sheaf) M N ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N).symm

/-- Pairing `tensorPow 𝒪(1) d ⊗ 𝒪(-d) ≅ 𝟙_` on `Proj 𝒜` generated in degree `1`. -/
private def twistingPairingIso {A : Type u} [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {κ : Type*} (x : κ → A)
    (hx : ∀ i, x i ∈ 𝒜 1) (htop : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤) (d : ℕ) :
    TauCeti.tensorPow (Proj.twistingSheaf 𝒜 1) d ⊗
        Proj.twistingSheaf 𝒜 (-(d : ℤ)) ≅ 𝟙_ (Proj 𝒜).Modules :=
  familyPairingIso (Proj.twistingSheaf 𝒜)
    ((unitIsoMonoidal (Proj 𝒜)).symm ≪≫ Proj.unitIsoTwistingSheafZero 𝒜)
    (fun a b ↦
      tensorIsoOfSheafProduct (Proj.twistingSheaf 𝒜 a) (Proj.twistingSheaf 𝒜 b) ≪≫
        Proj.twistingSheaf.tensorProductIso x hx htop a b)
    d

/-- Every quasi-coherent sheaf of finite type on `Proj 𝒜` (generated by finitely many degree-1
elements) is a quotient of a finite direct sum of negative twisting sheaves `𝒪(-d)`. -/
private lemma exists_epi_from_twistingSheaves_of_graded {A : Type u} [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [CompactSpace (Proj 𝒜)]
    [QuasiSeparatedSpace (Proj 𝒜)]
    [∀ d : ℤ, (Proj.twistingSheaf 𝒜 d).IsQuasicoherent]
    [(Proj.twistingSheaf 𝒜 1).IsInvertible]
    {κ : Type u} [Finite κ] (x : κ → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (hU_top : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤)
    (M : (Proj 𝒜).Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (l : List (Σ L : (Proj 𝒜).Modules, L ⟶ M)),
      (∀ p ∈ l, ∃ d : ℕ, p.1 = Proj.twistingSheaf 𝒜 (-(d : ℤ))) ∧
      Epi (listBiprodDesc l) := by
  have := Fintype.ofFinite κ
  let P := Proj 𝒜
  have := hasWeakSheafify_over P
  let U : κ → P.Opens := fun i ↦ Proj.basicOpen 𝒜 (x i)
  have hU_aff : ∀ i, IsAffineOpen (U i) := fun i ↦
    Proj.isAffineOpen_basicOpen 𝒜 (x i) (hx i) one_pos
  let s : κ → Γ(Proj.twistingSheaf 𝒜 1, ⊤) := fun i ↦
    Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨x i, hx i⟩
  have hs_nv : ∀ i, (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i) = U i := fun i ↦
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf x hx hU_top 1 ⟨x i, hx i⟩
  have hfin : ∀ i, ∃ S : Finset Γ(M, U i),
      Submodule.span Γ(P, U i) (S : Set Γ(M, U i)) = ⊤ := fun i ↦ by
    have := M.finite_sections_of_isAffineOpen (U i) (hU_aff i)
    exact Module.Finite.fg_top
  choose S hS using hfin
  have hcomp : IsCompact ((⊤ : P.Opens) : Set P) := by
    simpa only [Opens.coe_top] using isCompact_univ
  have hqs : IsQuasiSeparated ((⊤ : P.Opens) : Set P) := by
    simpa only [Opens.coe_top] using isQuasiSeparated_univ
  have hext : ∀ (i : κ) (m : Γ(M, U i)),
      ∃ (d : ℕ) (t : Γ(M ⊗ TauCeti.tensorPow (Proj.twistingSheaf 𝒜 1) d, ⊤)),
        m ∈ Set.range ((homOfSectionPairing M _ _
          (twistingPairingIso 𝒜 x hx hU_top d) t).app (U i)) := by
    intro i m
    have heq : (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i) = U i := hs_nv i
    let eiso : ((Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i)) ≅ U i := eqToIso heq
    let m' : Γ(M, (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (s i)) :=
      M.presheaf.map eiso.hom.op m
    obtain ⟨d, t, ht⟩ := Scheme.Modules.exists_map_eq_tmulRight_tensorPowSection
      (F := M) (L := Proj.twistingSheaf 𝒜 1) hcomp hqs (s i) m'
    refine ⟨d, t, ?_⟩
    let siU : Γ(Proj.twistingSheaf 𝒜 1, U i) :=
      (Proj.twistingSheaf 𝒜 1).presheaf.map (U i).leTop.op (s i)
    have hsiU_nv : U i ≤ (Proj.twistingSheaf 𝒜 1).nonvanishingLocus siU := by
      rw [Scheme.Modules.nonvanishingLocus_map, hs_nv i, inf_idem]
    refine mem_range_homOfSectionPairing_app M _ _ d
      (twistingPairingIso 𝒜 x hx hU_top d) siU hsiU_nv m t ?_
    have ht' := congrArg
      ((M ⊗ TauCeti.tensorPow (Proj.twistingSheaf 𝒜 1) d).presheaf.map eiso.inv.op) ht
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at ht'
    rw [Scheme.Modules.map_tmulRight_tensorPowSection] at ht'
    have hm' : M.presheaf.map eiso.inv.op m' = m := by
      simp only [m', ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        Iso.inv_hom_id, op_id]
      exact congrArg (fun f ↦ f m) (M.presheaf.map_id (op (U i)))
    have hsi' : (Proj.twistingSheaf 𝒜 1).presheaf.map eiso.inv.op
        ((Proj.twistingSheaf 𝒜 1).presheaf.map
          (homOfLE ((Proj.twistingSheaf 𝒜 1).nonvanishingLocus_le (s i))).op (s i)) = siU := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    rw [hm', hsi'] at ht'
    exact ht'
  choose d_of t_of ht_of using hext
  let l : List (Σ L : P.Modules, L ⟶ M) :=
    (Finset.univ : Finset κ).toList.flatMap fun i ↦
      (S i).toList.map fun m ↦
        ⟨Proj.twistingSheaf 𝒜 (-(d_of i m : ℤ)),
          homOfSectionPairing M _ _ (twistingPairingIso 𝒜 x hx hU_top (d_of i m)) (t_of i m)⟩
  refine ⟨l, ?_, ?_⟩
  · intro p hp
    simp only [l, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨i, _, m, _, rfl⟩ := hp
    exact ⟨d_of i m, rfl⟩
  · have hQ_qc : (listBiprod (l.map Sigma.fst)).IsQuasicoherent :=
      isQuasicoherent_listBiprod _ fun L hL ↦ by
        simp only [l, List.mem_map, List.mem_flatMap, Finset.mem_toList] at hL
        obtain ⟨p, ⟨i, _, m, _, rfl⟩, rfl⟩ := hL
        infer_instance
    refine epi_of_surjective_on_affineCover (listBiprodDesc l) hU_aff hU_top fun i m ↦ ?_
    let rng : Submodule Γ(P, U i) Γ(M, U i) :=
      LinearMap.range ((listBiprodDesc l).val.app (op (U i))).hom
    have hS_sub : (S i : Set Γ(M, U i)) ⊆ rng := by
      intro m₀ hm₀
      have hp_mem :
          (⟨Proj.twistingSheaf 𝒜 (-(d_of i m₀ : ℤ)),
            homOfSectionPairing M _ _ (twistingPairingIso 𝒜 x hx hU_top (d_of i m₀))
              (t_of i m₀)⟩ : Σ L : P.Modules, L ⟶ M) ∈ l := by
        simp only [l, List.mem_flatMap, List.mem_map, Finset.mem_toList]
        exact ⟨i, Finset.mem_univ i, m₀, hm₀, rfl⟩
      obtain ⟨x₀, hx₀⟩ := ht_of i m₀
      obtain ⟨y₀, hy₀⟩ := mem_range_listBiprodDesc_app (U i) l _ hp_mem x₀
      exact ⟨y₀, hy₀.trans hx₀⟩
    have htop : rng = ⊤ := eq_top_iff.mpr (hS i ▸ Submodule.span_le.mpr hS_sub)
    have hm_mem : m ∈ rng := htop.symm ▸ Submodule.mem_top
    exact hm_mem

/-- **Serre finiteness on projective space `Proj (Sym_R V)`**: over a Noetherian ring `R`, for any
free `R`-module `V` with a finite nontrivial basis `b`, every quasi-coherent sheaf of finite type
on `Proj (Sym_R V)` has finitely generated cohomology in every degree `q`. -/
theorem finite_cohomology_projSymmetricAlgebra [IsNoetherianRing R]
    {V : Type u} [AddCommGroup V] [Module R V] {κ : Type*} [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R V) (M : (Proj (homogeneousSubmodule R V)).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (q : ℕ) :
    Module.Finite R (Scheme.Modules.Cohomology M q) := by
  have := Fintype.ofFinite κ
  let 𝒜 := homogeneousSubmodule R V
  let P := Proj 𝒜
  have := hasWeakSheafify_over P
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let x : ULift.{u} (Fin (Fintype.card κ)) → SymmetricAlgebra R V :=
    fun i ↦ _root_.SymmetricAlgebra.ι R V (b (e i.down))
  have hx : ∀ i, x i ∈ 𝒜 1 := fun i ↦ ι_mem_homogeneousSubmodule R V _
  have hU_top : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤ := by
    rw [← iSup_basicOpen_ι_eq_top R V b b.span_eq]
    refine le_antisymm
      (iSup_le fun i ↦ le_iSup
        (fun j : κ ↦ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R V (b j))) (e i.down))
      (iSup_le fun j ↦ ?_)
    have heq : x (ULift.up (e.symm j)) = _root_.SymmetricAlgebra.ι R V (b j) := by
      simp [x]
    rw [← heq]
    exact le_iSup (fun i : ULift.{u} (Fin (Fintype.card κ)) ↦ Proj.basicOpen 𝒜 (x i))
      (ULift.up (e.symm j))
  have : Module.Finite R V := Module.Finite.of_basis b
  have : P.IsProjectiveOver R := Scheme.IsProjectiveOver.of_isClosedImmersion R (𝟙 P)
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of R))
  have : CompactSpace P := by
    rw [← isCompact_univ_iff, ← Opens.coe_top, ← hU_top, Opens.coe_iSup]
    exact isCompact_iUnion fun i ↦
      (Proj.isAffineOpen_basicOpen 𝒜 (x i) (hx i) one_pos).isCompact
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated (P ↘ Spec (.of R))
  suffices h : ∀ (k : ℕ) (N : P.Modules) [N.IsQuasicoherent] [N.IsFiniteType] (r : ℕ),
      Fintype.card κ ≤ r + k → Module.Finite R (Scheme.Modules.Cohomology N r) from
    h (Fintype.card κ) M q (by omega)
  intro k
  induction k with
  | zero =>
      intro N _ _ r hr
      have : Subsingleton (Scheme.Modules.Cohomology N r) :=
        b.subsingleton_cohomology_proj_of_card_le N r (by simpa using hr)
      exact Module.Finite.of_finite
  | succ k ih =>
      intro N _ _ r hr
      obtain ⟨l, hl, hepi⟩ := exists_epi_from_twistingSheaves_of_graded 𝒜 x hx hU_top N
      let Q := listBiprod (l.map Sigma.fst)
      let φ : Q ⟶ N := listBiprodDesc l
      have : Epi φ := hepi
      have : Q.IsQuasicoherent :=
        isQuasicoherent_listBiprod _ fun L hL ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
          obtain ⟨d, hd⟩ := hl p hp
          rw [hd]
          infer_instance
      have : Q.IsFiniteType :=
        isFiniteType_listBiprod _ fun L hL ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
          obtain ⟨d, hd⟩ := hl p hp
          rw [hd]
          have : (Proj.twistingSheaf 𝒜 (-(d : ℤ))).IsFinitePresentation :=
            TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
              (M := Proj.twistingSheaf 𝒜 (-(d : ℤ)))
          exact SheafOfModules.instIsFiniteTypeOfIsFinitePresentation
            (Proj.twistingSheaf 𝒜 (-(d : ℤ)))
      have : Module.Finite R (Scheme.Modules.Cohomology Q r) :=
        finite_cohomology_listBiprod (R := R) r _ fun L hL ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
          obtain ⟨d, hd⟩ := hl p hp
          rw [hd]
          exact b.finite_cohomology_twistingSheaf (-(d : ℤ)) r
      have hK_fp : (kernel φ).IsFinitePresentation :=
        Scheme.Modules.isFinitePresentation_kernel φ
      have : (kernel φ).IsQuasicoherent := isQuasicoherent_of_isFinitePresentation hK_fp
      have : (kernel φ).IsFiniteType := isFiniteType_of_isFinitePresentation hK_fp
      have : Module.Finite R (Scheme.Modules.Cohomology (kernel φ) (r + 1)) :=
        ih (kernel φ) (r + 1) (by omega)
      exact moduleFinite_cohomology_of_epi φ r

/-- **Serre finiteness for projective schemes over a Noetherian ring** (Hartshorne,
Theorem III.5.2): if `Z` is projective over a Noetherian ring `R` and `M` is a quasi-coherent
`𝒪_Z`-module of finite type, then `H^q(Z, M)` is a finitely generated `R`-module for every
`q : ℕ`. -/
theorem finite_cohomology_of_isProjectiveOver [IsNoetherianRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] [Z.IsProjectiveOver R] (M : Z.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (q : ℕ) :
    Module.Finite R (Scheme.Modules.Cohomology M q) := by
  obtain ⟨N, _, _, _, f, hf, hfR⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := Z)
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule R N).FG)
  let n := S.card
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let g : Fin (n + 2) → N := fun i ↦ if h : i.1 < n then (e ⟨i.1, h⟩).1 else 0
  let π : (Fin (n + 2) → R) →ₗ[R] N := Fintype.linearCombination R g
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hS, Submodule.span_le]
    intro x hx
    let idx : Fin n := e.symm ⟨x, hx⟩
    let j : Fin (n + 2) := Fin.castLE (by omega) idx
    refine ⟨Pi.single j 1, ?_⟩
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, one_smul, g, j, Fin.val_castLE, idx.isLt, ↓reduceDIte,
        Fin.eta]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  let 𝒜 := homogeneousSubmodule R N
  let ℬ := homogeneousSubmodule R (Fin (n + 2) → R)
  let φ₁ : (Fin (n + 2) → R) →ₗ[R] 𝒜 1 :=
    { toFun := fun v ↦
        ⟨_root_.SymmetricAlgebra.ι R N (π v), ι_mem_homogeneousSubmodule R N _⟩
      map_add' := fun v w ↦ Subtype.ext (by simp)
      map_smul' := fun r v ↦ Subtype.ext (by simp) }
  have hφ₁ : ∀ i, 0 < i → (𝒜 i : Set (SymmetricAlgebra R N)) ⊆
      Algebra.adjoin R (Set.range fun v ↦ (φ₁ v : SymmetricAlgebra R N)) := by
    intro i _ a _
    have hrange : Set.range (fun v ↦ (φ₁ v : SymmetricAlgebra R N)) =
        Set.range (_root_.SymmetricAlgebra.ι R N) := by
      ext y
      simp only [Set.mem_range, φ₁, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨π v, rfl⟩
      · rintro ⟨w, rfl⟩; obtain ⟨v, rfl⟩ := hπ_surj w; exact ⟨v, rfl⟩
    rw [hrange, SymmetricAlgebra.adjoin_range_ι]
    exact Algebra.mem_top
  let j : Proj 𝒜 ⟶ Proj ℬ :=
    Proj.map (SymmetricAlgebra.gradedLift R 𝒜 φ₁)
      (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
        (hφ₁ i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 φ₁))
  have hj_ci : IsClosedImmersion j := Proj.isClosedImmersion_map_gradedLift 𝒜 hφ₁
  have hj_over : j.IsOver (Spec (.of R)) := ⟨by
    rw [over_eq_projToSpec, over_eq_projToSpec,
      ← Proj.toSpecCoeff_homogeneousSubmodule, ← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff _ _ _
      (SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R 𝒜 φ₁)⟩
  let i : Z ⟶ Proj ℬ := f ≫ j
  have hi_ci : IsClosedImmersion i := inferInstance
  have hi_over : i.IsOver (Spec (.of R)) := inferInstance
  refine (i.moduleFinite_cohomology_pushforward_iff R M q).mp ?_
  have : ((Scheme.Modules.pushforward i).obj M).IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isFinite i M
  have : ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation
      ((Scheme.Modules.pushforward i).obj M)
  have : ((Scheme.Modules.pushforward i).obj M).IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation
      ((Scheme.Modules.pushforward i).obj M)
  exact finite_cohomology_projSymmetricAlgebra (Pi.basisFun R (Fin (n + 2)))
    ((Scheme.Modules.pushforward i).obj M) q

end SerreFiniteness

/-- **Base change of projectivity over an affine base**: if `X` is projective over `Spec R` and
`Y ⟶ X` is the base change of `X ↘ Spec R` along `Spec S ⟶ Spec R`, then `Y` is projective
over `Spec S`. -/
theorem isProjectiveOver_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [X.IsProjectiveOver R]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    Y.IsProjectiveOver S := by
  obtain ⟨M, _, _, _, i, hi, hiR⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  have hPB := Proj.isPullback_symmetricAlgebra_baseChange R S M
  have hcomm : (g ≫ i) ≫ projToSpec R M =
      (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [Category.assoc, ← over_eq_projToSpec, hiR.comp_over, H.w]
  let j : Y ⟶ Proj (homogeneousSubmodule S (S ⊗[R] M)) :=
    hPB.lift (g ≫ i) (Y ↘ Spec (.of S)) hcomm
  have hj_fst : j ≫ (Proj.symmetricAlgebraScalarTensorIso R S M).hom ≫
      Proj.baseChangeProjection (homogeneousSubmodule R M) S = g ≫ i :=
    hPB.lift_fst _ _ hcomm
  have hj_snd : j ≫ projToSpec S (S ⊗[R] M) = (Y ↘ Spec (.of S)) :=
    hPB.lift_snd _ _ hcomm
  have hleft : IsPullback j g
      ((Proj.symmetricAlgebraScalarTensorIso R S M).hom ≫
        Proj.baseChangeProjection (homogeneousSubmodule R M) S) i :=
    IsPullback.of_right
      (by
        have hs : j ≫ projToSpec S (S ⊗[R] M) = (Y ↘ Spec (.of S)) := hj_snd
        have hi' : i ≫ projToSpec R M = (X ↘ Spec (.of R)) := by
          rw [← over_eq_projToSpec, hiR.comp_over]
        rw [hs, hi']
        exact H.flip)
      hj_fst hPB.flip
  have hj_ci : IsClosedImmersion j :=
    MorphismProperty.of_isPullback hleft.flip hi
  have hj_over : j.IsOver (Spec (.of S)) := ⟨by rw [over_eq_projToSpec]; exact hj_snd⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion S j

end

end PaperLib.AlgebraicGeometry
