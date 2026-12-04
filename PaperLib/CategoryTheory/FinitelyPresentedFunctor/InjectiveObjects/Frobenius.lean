module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.InjectiveObjects.WeakCokernel
public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.CategoryTheory.Exact.Frobenius
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.CategoryTheory.Abelian.Injective.Basic
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension

/-!
# Injective Objects, Subobjects of Representables, and Frobenius Structure on `mod C`

For a preadditive category `C`, every representable functor `modYoneda.obj Y` is projective in
`mod C = (isFinitelyPresentedFunctor C).FullSubcategory`, whereas injectivity of representable
functors and embeddings into representables encode dual weak-limit exactness properties in `C`:

1. **Representable injectivity**: `modYoneda.obj I` is injective in `mod C` if and only if `I` is
   weak-kernel injective in `C` (`TauCeti.injective_modYoneda_obj_iff`).
2. **Subobjects of representables**: a functor `F : mod C` presented as the cokernel of
   `modYoneda.map f` admits a monomorphism into `modYoneda.obj Q` if and only if `f` is a weak
   kernel of some `q : Y ⟶ Q` (`TauCeti.exists_mono_modYoneda_obj_iff_isWeakLimit`,
   `TauCeti.forall_exists_mono_modYoneda_obj_iff`).
3. **Enough injectives, Frobenius criterion, and Freyd's theorem**: if every morphism in `C` is a
   weak kernel and every object is weak-kernel injective, then `C` has weak cokernels and `mod C`
   has enough injectives; when `C` is idempotent complete, `mod C` is Frobenius if and only if
   both conditions hold (`TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_iff`). Over any
   pretriangulated category `T`, `mod T` has enough injectives with all representables
   projective-injective, and when `T` is idempotent complete, `mod T` is Frobenius
   (`TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_of_pretriangulated`).
4. **Abelian categories and witnesses**: when `C` is abelian, projective-injective objects of
   `mod C` are representables of injectives of `C`, and `mod C` is Frobenius if and only if every
   short exact sequence in `C` splits (equivalently, all objects of `C` are injective or all are
   projective), witnessed over fields and `AddCommGrpCat`.

## Main declarations

- `TauCeti.hasWeakCokernels_of_forall_isWeakLimit_of_isWeakKernelInjective`,
  `TauCeti.injective_modYoneda_obj_iff`,
  `TauCeti.exists_mono_modYoneda_obj_iff_isWeakLimit`,
  `TauCeti.forall_exists_mono_modYoneda_obj_iff`,
  `TauCeti.enoughInjectives_finitelyPresentedFunctor_of_forall_isWeakLimit`,
  `TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_iff`: representable injectives,
  subobjects of representables, enough injectives, and the Frobenius criterion for `mod C`.
- `TauCeti.enoughInjectives_finitelyPresentedFunctor_of_pretriangulated`,
  `TauCeti.injective_modYoneda_obj_of_pretriangulated`,
  `TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_of_pretriangulated`: Freyd's Frobenius
  theorem for pretriangulated categories.
- `TauCeti.injective_modYoneda_obj_iff_injective`,
  `TauCeti.projective_and_injective_iff_exists_injective`,
  `TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_injective`,
  `TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting`,
  `TauCeti.abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_projective`: abelian
  classifications and `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

universe v u

namespace TauCeti

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A composable pair `W ⟶ X ⟶ Y` with `w ≫ f = 0` maps to an exact short complex in
`Cᵒᵖ ⥤ AddCommGrpCat` under `preadditiveYoneda` if and only if `w` is a weak kernel of `f`. -/
private lemma exact_preadditiveYoneda_map_iff_isWeakLimit {W X Y : C} (w : W ⟶ X) (f : X ⟶ Y)
    (hwf : w ≫ f = 0) :
    (ShortComplex.mk (preadditiveYoneda.map w) (preadditiveYoneda.map f)
      (by rw [← Functor.map_comp, hwf, Functor.map_zero])).Exact ↔
      Nonempty (IsWeakLimit (KernelFork.ofι w hwf)) := by
  rw [exact_preadditiveYoneda_map_iff]
  constructor
  · intro h
    refine ⟨Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    have hs : ((preadditiveYoneda.map f).app (op s.pt)) s.ι = 0 :=
      KernelFork.condition s
    exact ⟨(h s.ι hs).choose, (h s.ι hs).choose_spec⟩
  · rintro ⟨hwl⟩ V z hz
    have hzf : z ≫ f = 0 := hz
    exact ⟨hwl.lift (KernelFork.ofι z hzf),
      hwl.fac (KernelFork.ofι z hzf) WalkingParallelPair.zero⟩

/-- If every morphism in a preadditive category `C` is a weak kernel of some morphism and every
object of `C` is weak-kernel injective, then `C` has weak cokernels. -/
theorem hasWeakCokernels_of_forall_isWeakLimit_of_isWeakKernelInjective
    (hwk : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Q : C) (q : Y ⟶ Q) (hq : f ≫ q = 0), Nonempty (IsWeakLimit (KernelFork.ofι f hq)))
    (hinj : ∀ I : C, IsWeakKernelInjective I) :
    HasWeakCokernels C where
  hasWeakColimit f := by
    obtain ⟨Q, q, hq, ⟨hwl⟩⟩ := hwk f
    refine HasWeakColimit.mk ⟨CokernelCofork.ofπ q hq, Cofork.IsWeakColimit.mk' _ fun s ↦ ?_⟩
    have hex := (isWeakKernelInjective_iff s.pt).1 (hinj s.pt) q f hq hwl s.π
      (CokernelCofork.condition s)
    exact ⟨hex.choose, hex.choose_spec⟩

end Preadditive

section CoherentFunctors

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [Nonempty C]
  [HasWeakKernels C]

/-- A composable pair `W ⟶ X ⟶ Y` with `w ≫ f = 0` maps to an exact short complex in `mod C`
under `modYoneda` if and only if `w` is a weak kernel of `f` in `C`. -/
private lemma exact_modYoneda_map_iff_isWeakLimit {W X Y : C} (w : W ⟶ X) (f : X ⟶ Y)
    (hwf : w ≫ f = 0) :
    (ShortComplex.mk (modYoneda.map w) (modYoneda.map f)
      (by rw [← Functor.map_comp, hwf, Functor.map_zero])).Exact ↔
      Nonempty (IsWeakLimit (KernelFork.ofι w hwf)) := by
  have := (isFinitelyPresentedFunctor C).preservesCokernels_ι
  have := (isFinitelyPresentedFunctor C).preservesMonomorphisms_ι_of_isNormalEpiCategory
  let S : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
    ShortComplex.mk (modYoneda.map w) (modYoneda.map f)
      (by rw [← Functor.map_comp, hwf, Functor.map_zero])
  let S₀ : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat) :=
    ShortComplex.mk (preadditiveYoneda.map w) (preadditiveYoneda.map f)
      (by rw [← Functor.map_comp, hwf, Functor.map_zero])
  rw [← exact_preadditiveYoneda_map_iff_isWeakLimit w f hwf,
    ShortComplex.exact_iff_mono_cokernel_desc, ShortComplex.exact_iff_mono_cokernel_desc]
  let e : (isFinitelyPresentedFunctor C).ι.obj (cokernel S.f) ≅ cokernel S₀.f :=
    PreservesCokernel.iso (isFinitelyPresentedFunctor C).ι S.f
  have hcomp : e.inv ≫ (isFinitelyPresentedFunctor C).ι.map (cokernel.desc S.f S.g S.zero) =
      cokernel.desc S₀.f S₀.g S₀.zero := by
    apply coequalizer.hom_ext
    have hπ : cokernel.π S₀.f ≫ e.inv =
        (isFinitelyPresentedFunctor C).ι.map (cokernel.π S.f) := by
      rw [PreservesCokernel.iso_inv]
      exact π_comp_cokernelComparison S.f (isFinitelyPresentedFunctor C).ι
    rw [coequalizer_as_cokernel, reassoc_of% hπ, ← Functor.map_comp, cokernel.π_desc,
      cokernel.π_desc]
    rfl
  constructor
  · intro _
    have hm : Mono ((isFinitelyPresentedFunctor C).ι.map (cokernel.desc S.f S.g S.zero)) :=
      inferInstance
    rw [← hcomp]
    exact mono_comp _ _
  · intro _
    have hm : Mono ((isFinitelyPresentedFunctor C).ι.map (cokernel.desc S.f S.g S.zero)) := by
      have hm' : Mono (e.hom ≫ cokernel.desc S₀.f S₀.g S₀.zero) := mono_comp _ _
      rwa [← hcomp, e.hom_inv_id_assoc] at hm'
    exact (isFinitelyPresentedFunctor C).ι.mono_of_mono_map hm

/-- For a nonempty preadditive category `C` with binary biproducts and weak kernels, a
representable functor `modYoneda.obj I` is injective in `mod C` if and only if `I` is weak-kernel
injective in `C`. -/
theorem injective_modYoneda_obj_iff (I : C) :
    Injective (modYoneda.obj I) ↔ IsWeakKernelInjective I := by
  constructor
  · intro hI
    rw [isWeakKernelInjective_iff]
    intro X Y f W w hwf hwl u hu
    let S : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
      ShortComplex.mk (modYoneda.map w) (modYoneda.map f)
        (by rw [← Functor.map_comp, hwf, Functor.map_zero])
    have hS : S.Exact := (exact_modYoneda_map_iff_isWeakLimit w f hwf).2 ⟨hwl⟩
    have hm : Mono (cokernel.desc S.f S.g S.zero) := hS.mono_cokernelDesc
    let ubar : cokernel S.f ⟶ modYoneda.obj I :=
      cokernel.desc S.f (modYoneda.map u)
        (by rw [← Functor.map_comp, hu, Functor.map_zero])
    obtain ⟨vhat, hvhat⟩ := hI.factors ubar (cokernel.desc S.f S.g S.zero)
    obtain ⟨v, rfl⟩ := modYoneda.map_surjective vhat
    refine ⟨v, modYoneda.map_injective ?_⟩
    rw [Functor.map_comp]
    calc
      S.g ≫ modYoneda.map v
        = cokernel.π S.f ≫ cokernel.desc S.f S.g S.zero ≫ modYoneda.map v := by
            rw [cokernel.π_desc_assoc]
      _ = cokernel.π S.f ≫ ubar := by rw [hvhat]
      _ = modYoneda.map u := cokernel.π_desc _ _ _
  · intro hI
    rw [injective_iff_forall_isSplitMono]
    intro P j hj
    obtain ⟨X, Y, g, p, hgp, ⟨hc⟩⟩ := exists_isColimit_cokernelCofork_modYoneda P
    have hp : Epi p := Cofork.IsColimit.epi hc
    obtain ⟨s, hs⟩ : ∃ s : I ⟶ Y, modYoneda.map s ≫ p = j := by
      let s₀ := Projective.factorThru j p
      obtain ⟨s, hs₀⟩ := modYoneda.map_surjective s₀
      exact ⟨s, by rw [hs₀, Projective.factorThru_comp]⟩
    let w := weakKernel.ι (biprod.desc s g)
    let w₁ : weakKernel (biprod.desc s g) ⟶ I := w ≫ biprod.fst
    let w₂ : weakKernel (biprod.desc s g) ⟶ X := w ≫ biprod.snd
    have hswg : w₁ ≫ s + w₂ ≫ g = 0 := by
      have hcond : w ≫ biprod.desc s g = 0 := weakKernel.condition (biprod.desc s g)
      simpa [w₁, w₂, biprod.desc_eq, Preadditive.comp_add, assoc] using hcond
    have hjw₁ : modYoneda.map w₁ ≫ j = 0 := by
      have hmap := congrArg (fun k ↦ modYoneda.map k ≫ p) hswg
      simp only [Functor.map_add, Functor.map_comp, Preadditive.add_comp, assoc, hs, hgp,
        comp_zero, add_zero, Functor.map_zero, zero_comp] at hmap
      exact hmap
    have hw₁ : w ≫ biprod.fst = 0 :=
      modYoneda.map_injective ((cancel_mono j).1 (by
        rw [Functor.map_zero, zero_comp]
        exact hjw₁))
    obtain ⟨t, ht⟩ :=
      (isWeakKernelInjective_iff_weakKernel I).1 hI (biprod.desc s g) biprod.fst hw₁
    have hts : s ≫ t = 𝟙 I := by
      simpa [← assoc] using congrArg (biprod.inl ≫ ·) ht
    have htg : g ≫ t = 0 := by
      simpa [← assoc] using congrArg (biprod.inr ≫ ·) ht
    obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' hc (modYoneda.map t)
      (by rw [← Functor.map_comp, htg, Functor.map_zero])
    rw [CokernelCofork.π_ofπ] at hr
    exact IsSplitMono.mk' ⟨r, by
      rw [← hs, assoc, hr, ← Functor.map_comp, hts, CategoryTheory.Functor.map_id]⟩

/-- When `I` is weak-kernel injective in `C`, its representable functor `modYoneda.obj I` is
injective in `mod C`. -/
instance instInjectiveModYonedaObj (I : C) [IsWeakKernelInjective I] :
    Injective (modYoneda.obj I) :=
  (injective_modYoneda_obj_iff I).2 inferInstance

/-- A finitely presented functor `F : mod C` presented as the cokernel of `modYoneda.map f`
(`f : X ⟶ Y`) admits a monomorphism into a representable functor `modYoneda.obj Q` if and only if
`f` is a weak kernel of some morphism `q : Y ⟶ Q` in `C`. -/
theorem exists_mono_modYoneda_obj_iff_isWeakLimit {X Y : C} (f : X ⟶ Y)
    {F : (isFinitelyPresentedFunctor C).FullSubcategory}
    (p : modYoneda.obj Y ⟶ F) (hfp : modYoneda.map f ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hfp)) :
    (∃ (Q : C) (μ : F ⟶ modYoneda.obj Q), Mono μ) ↔
      ∃ (Q : C) (q : Y ⟶ Q) (hq : f ≫ q = 0),
        Nonempty (IsWeakLimit (KernelFork.ofι f hq)) := by
  let e : cokernel (modYoneda.map f) ≅ F :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (modYoneda.map f)) hc
  have he : cokernel.π (modYoneda.map f) ≫ e.hom = p :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (modYoneda.map f)) hc
      WalkingParallelPair.one
  constructor
  · rintro ⟨Q, μ, hμ⟩
    obtain ⟨q, hqmap⟩ := modYoneda.map_surjective (p ≫ μ)
    have hq : f ≫ q = 0 := modYoneda.map_injective (by
      rw [Functor.map_comp, hqmap, reassoc_of% hfp, zero_comp, Functor.map_zero])
    let S : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
      ShortComplex.mk (modYoneda.map f) (modYoneda.map q)
        (by rw [← Functor.map_comp, hq, Functor.map_zero])
    refine ⟨Q, q, hq, (exact_modYoneda_map_iff_isWeakLimit f q hq).1 ?_⟩
    rw [ShortComplex.exact_iff_mono_cokernel_desc]
    have hdesc : cokernel.desc S.f S.g S.zero = e.hom ≫ μ := by
      apply coequalizer.hom_ext
      rw [coequalizer_as_cokernel, cokernel.π_desc, reassoc_of% he]
      exact hqmap
    rw [hdesc]
    exact mono_comp _ _
  · rintro ⟨Q, q, hq, hwl⟩
    let S : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
      ShortComplex.mk (modYoneda.map f) (modYoneda.map q)
        (by rw [← Functor.map_comp, hq, Functor.map_zero])
    have hS : S.Exact := (exact_modYoneda_map_iff_isWeakLimit f q hq).2 hwl
    have hm : Mono (cokernel.desc S.f S.g S.zero) := hS.mono_cokernelDesc
    exact ⟨Q, e.inv ≫ cokernel.desc S.f S.g S.zero, mono_comp _ _⟩

/-- Every finitely presented functor `F : mod C` embeds as a subobject of a representable functor
if and only if every morphism in `C` is a weak kernel of some morphism in `C`. -/
theorem forall_exists_mono_modYoneda_obj_iff :
    (∀ F : (isFinitelyPresentedFunctor C).FullSubcategory,
      ∃ (Q : C) (μ : F ⟶ modYoneda.obj Q), Mono μ) ↔
      ∀ {X Y : C} (f : X ⟶ Y),
        ∃ (Q : C) (q : Y ⟶ Q) (hq : f ≫ q = 0),
          Nonempty (IsWeakLimit (KernelFork.ofι f hq)) := by
  constructor
  · intro h X Y f
    exact (exists_mono_modYoneda_obj_iff_isWeakLimit f
      (cokernel.π (modYoneda.map f)) (cokernel.condition (modYoneda.map f))
      (cokernelIsCokernel (modYoneda.map f))).1 (h (cokernel (modYoneda.map f)))
  · intro h F
    obtain ⟨X, Y, f, p, hfp, ⟨hc⟩⟩ := exists_isColimit_cokernelCofork_modYoneda F
    exact (exists_mono_modYoneda_obj_iff_isWeakLimit f p hfp hc).2 (h f)

/-- If every morphism in `C` is a weak kernel of some morphism and every object of `C` is
weak-kernel injective, then `mod C` has enough injectives (given by representable functors). -/
theorem enoughInjectives_finitelyPresentedFunctor_of_forall_isWeakLimit
    (hwk : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Q : C) (q : Y ⟶ Q) (hq : f ≫ q = 0), Nonempty (IsWeakLimit (KernelFork.ofι f hq)))
    (hinj : ∀ I : C, IsWeakKernelInjective I) :
    EnoughInjectives (isFinitelyPresentedFunctor C).FullSubcategory where
  presentation F := by
    obtain ⟨Q, μ, _⟩ := forall_exists_mono_modYoneda_obj_iff.2 hwk F
    have : Injective (modYoneda.obj Q) := (injective_modYoneda_obj_iff Q).2 (hinj Q)
    exact ⟨{ J := modYoneda.obj Q, f := μ }⟩

/-- **Frobenius criterion for `mod C`.** When `C` is a nonempty idempotent-complete preadditive
category with binary biproducts and weak kernels, the canonical abelian exact structure on `mod C`
is Frobenius if and only if every morphism in `C` is a weak kernel and every object of `C` is
weak-kernel injective. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_iff [IsIdempotentComplete C] :
    (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius ↔
      (∀ {X Y : C} (f : X ⟶ Y),
        ∃ (Q : C) (q : Y ⟶ Q) (hq : f ≫ q = 0),
          Nonempty (IsWeakLimit (KernelFork.ofι f hq))) ∧
        (∀ I : C, IsWeakKernelInjective I) := by
  constructor
  · intro hFrob
    have hproj_inj : ∀ G : (isFinitelyPresentedFunctor C).FullSubcategory,
        Projective G ↔ Injective G := fun G ↦ by
      simpa [ExactStructure.abelian_isProjective_iff, ExactStructure.abelian_isInjective_iff] using
        hFrob.projective_iff_injective G
    refine ⟨forall_exists_mono_modYoneda_obj_iff.1 fun F ↦ ?_, fun I ↦ ?_⟩
    · obtain ⟨P⟩ := hFrob.enoughInjectives.presentation F
      have hPI : Injective P.I := (ExactStructure.abelian_isInjective_iff P.I).1 P.isInjective
      have hPP : Projective P.I := (hproj_inj P.I).2 hPI
      obtain ⟨Q, ⟨e⟩⟩ := projective_iff_mem_essImage_modYoneda.1 hPP
      have hi : Mono P.i :=
        (ExactStructure.abelian_isInflation_iff P.i).1
          ((ExactStructure.abelian _).isInflation_f P.conflation)
      exact ⟨Q, P.i ≫ e.inv, mono_comp _ _⟩
    · exact (injective_modYoneda_obj_iff I).1 ((hproj_inj (modYoneda.obj I)).1 inferInstance)
  · rintro ⟨hwk, hinj⟩
    have := enoughInjectives_finitelyPresentedFunctor_of_forall_isWeakLimit hwk hinj
    refine
      { enoughProjectives := ExactStructure.abelian_enoughProjectives
        enoughInjectives := ExactStructure.abelian_enoughInjectives
        projective_iff_injective := fun G ↦ ?_ }
    rw [ExactStructure.abelian_isProjective_iff, ExactStructure.abelian_isInjective_iff]
    constructor
    · intro hG
      obtain ⟨Q, ⟨e⟩⟩ := projective_iff_mem_essImage_modYoneda.1 hG
      exact Injective.of_iso e ((injective_modYoneda_obj_iff Q).2 (hinj Q))
    · intro hG
      obtain ⟨Q, μ, _⟩ := forall_exists_mono_modYoneda_obj_iff.2 hwk G
      have hsplit : IsSplitMono μ := (injective_iff_forall_isSplitMono G).1 hG μ
      have hret : Retract G (modYoneda.obj Q) :=
        { i := μ, r := retraction μ, retract := IsSplitMono.id μ }
      obtain ⟨I, ⟨e⟩⟩ := (modYoneda : C ⥤ _).essImage.prop_of_retract hret
        (Functor.obj_mem_essImage _ Q)
      exact Projective.of_iso e inferInstance

end CoherentFunctors

/-! ### Freyd's Frobenius theorem for pretriangulated categories -/

section Pretriangulated

variable (T : Type u) [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- For every pretriangulated category `T`, the abelian category `mod T` of finitely presented
contravariant functors has enough injectives. -/
theorem enoughInjectives_finitelyPresentedFunctor_of_pretriangulated :
    EnoughInjectives (isFinitelyPresentedFunctor T).FullSubcategory :=
  enoughInjectives_finitelyPresentedFunctor_of_forall_isWeakLimit
    (fun f ↦ Pretriangulated.exists_isWeakLimit_kernelFork f)
    (fun _ ↦ inferInstance)

/-- Instance equipping `mod T` with `EnoughInjectives` for any pretriangulated category `T`. -/
instance instEnoughInjectivesFinitelyPresentedFunctorOfPretriangulated :
    EnoughInjectives (isFinitelyPresentedFunctor T).FullSubcategory :=
  enoughInjectives_finitelyPresentedFunctor_of_pretriangulated T

variable {T} in
/-- In a pretriangulated category `T`, every representable functor `modYoneda.obj Y` is injective
(as well as projective) in `mod T`. -/
theorem injective_modYoneda_obj_of_pretriangulated (Y : T) :
    Injective (modYoneda.obj Y) :=
  inferInstance

/-- **Freyd's Frobenius theorem.** For every idempotent-complete pretriangulated category `T`, the
canonical abelian exact structure on `mod T = (isFinitelyPresentedFunctor T).FullSubcategory` is
Frobenius. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_of_pretriangulated
    [IsIdempotentComplete T] :
    (ExactStructure.abelian (isFinitelyPresentedFunctor T).FullSubcategory).IsFrobenius :=
  abelian_isFinitelyPresentedFunctor_isFrobenius_iff.2
    ⟨fun f ↦ Pretriangulated.exists_isWeakLimit_kernelFork f, fun _ ↦ inferInstance⟩

end Pretriangulated

/-! ### Abelian categories: representable injectives and Frobenius equivalences -/

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Over an abelian category `C`, a representable functor `modYoneda.obj I` is injective in
`mod C` if and only if `I` is injective in `C`. -/
@[simp, grind =]
theorem injective_modYoneda_obj_iff_injective (I : C) :
    Injective (modYoneda.obj I) ↔ Injective I :=
  (injective_modYoneda_obj_iff I).trans (isWeakKernelInjective_iff_injective I)

/-- Over an abelian category `C`, an object `G : mod C` is both projective and injective in
`mod C` if and only if `G` is isomorphic to `modYoneda.obj I` for an injective object `I` of `C`.
-/
theorem projective_and_injective_iff_exists_injective
    (G : (isFinitelyPresentedFunctor C).FullSubcategory) :
    Projective G ∧ Injective G ↔
      ∃ I : C, Injective I ∧ Nonempty (modYoneda.obj I ≅ G) := by
  constructor
  · rintro ⟨hP, hI⟩
    obtain ⟨I, ⟨e⟩⟩ := projective_iff_mem_essImage_modYoneda.1 hP
    exact ⟨I, (injective_modYoneda_obj_iff_injective I).1 (Injective.of_iso e.symm hI), ⟨e⟩⟩
  · rintro ⟨I, hI, ⟨e⟩⟩
    exact ⟨Projective.of_iso e inferInstance,
      Injective.of_iso e ((injective_modYoneda_obj_iff_injective I).2 hI)⟩

/-- In an abelian category `C` in which every object is injective, every morphism `f : X ⟶ Y` is a
weak kernel of its cokernel projection `cokernel.π f`. -/
private lemma exists_isWeakLimit_of_forall_injective (h : ∀ X : C, Injective X)
    {X Y : C} (f : X ⟶ Y) :
    ∃ (Q : C) (q : Y ⟶ Q) (hq : f ≫ q = 0),
      Nonempty (IsWeakLimit (KernelFork.ofι f hq)) := by
  let S : ShortComplex C :=
    ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f)) (cokernel.condition (kernel.ι f))
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (kernel.ι f)) inferInstance
      inferInstance
  have : Injective S.X₁ := h S.X₁
  let sp := hS.splittingOfInjective
  refine ⟨cokernel f, cokernel.π f, cokernel.condition f,
    ⟨Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩⟩
  have hw : Abelian.factorThruCoimage f ≫ cokernel.π f = 0 := by
    rw [← cancel_epi (Abelian.coimage.π f), ← assoc, Abelian.coimage.fac f,
      cokernel.condition, comp_zero]
  have hker : IsLimit (KernelFork.ofι (Abelian.factorThruCoimage f) hw) := by
    let cc : CokernelCofork (Abelian.factorThruCoimage f) := CokernelCofork.ofπ (cokernel.π f) hw
    have hcc : IsColimit cc :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun k hk ↦ cokernel.desc f k (by rw [← Abelian.coimage.fac f, assoc, hk, comp_zero]))
        (fun k hk ↦ cokernel.π_desc _ _ _)
        (fun k hk b hb ↦ coequalizer.hom_ext (by simpa using hb))
    exact Abelian.monoIsKernelOfCokernel cc hcc
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hker s.ι (KernelFork.condition s)
  rw [KernelFork.ι_ofι] at hl
  have hsf : sp.s ≫ f = Abelian.factorThruCoimage f := by
    have hsg : sp.s ≫ Abelian.coimage.π f = 𝟙 (Abelian.coimage f) := sp.s_g
    calc
      sp.s ≫ f = sp.s ≫ Abelian.coimage.π f ≫ Abelian.factorThruCoimage f :=
        congrArg (sp.s ≫ ·) (Abelian.coimage.fac f).symm
      _ = Abelian.factorThruCoimage f := by rw [reassoc_of% hsg, id_comp]
  exact ⟨l ≫ sp.s, by rw [KernelFork.ι_ofι, assoc, hsf, hl]⟩

/-- Every object of an abelian category `C` is injective if and only if every short exact sequence
in `C` splits. -/
private lemma forall_injective_iff_forall_splitting :
    (∀ X : C, Injective X) ↔
      ∀ (S : ShortComplex C), S.ShortExact → Nonempty S.Splitting := by
  constructor
  · intro h S hS
    have : Injective S.X₁ := h S.X₁
    exact ⟨hS.splittingOfInjective⟩
  · intro h X
    rw [injective_iff_forall_isSplitMono]
    intro Y f _
    let S : ShortComplex C := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
    obtain ⟨sp⟩ := h S hS
    exact sp.isSplitMono_f

/-- Every object of an abelian category `C` is projective if and only if every short exact sequence
in `C` splits. -/
private lemma forall_projective_iff_forall_splitting :
    (∀ X : C, Projective X) ↔
      ∀ (S : ShortComplex C), S.ShortExact → Nonempty S.Splitting := by
  constructor
  · intro h S hS
    have : Projective S.X₃ := h S.X₃
    exact ⟨hS.splittingOfProjective⟩
  · intro h X
    refine ⟨fun {E Z} f e _ ↦ ?_⟩
    let S : ShortComplex C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel e) inferInstance inferInstance
    obtain ⟨sp⟩ := h S hS
    exact ⟨f ≫ sp.s, by rw [assoc, sp.s_g, comp_id]⟩

variable (C) in
/-- Over an abelian category `C`, the canonical abelian exact structure on `mod C` is Frobenius if
and only if every object of `C` is injective. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_injective :
    (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius ↔
      ∀ X : C, Injective X := by
  rw [abelian_isFinitelyPresentedFunctor_isFrobenius_iff]
  constructor
  · rintro ⟨_, hinj⟩ X
    exact (isWeakKernelInjective_iff_injective X).1 (hinj X)
  · intro hinj
    exact ⟨fun f ↦ exists_isWeakLimit_of_forall_injective hinj f,
      fun I ↦ (isWeakKernelInjective_iff_injective I).2 (hinj I)⟩

variable (C) in
/-- Over an abelian category `C`, the canonical abelian exact structure on `mod C` is Frobenius if
and only if every short exact sequence in `C` splits. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting :
    (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius ↔
      ∀ (S : ShortComplex C), S.ShortExact → Nonempty S.Splitting :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_injective C).trans
    forall_injective_iff_forall_splitting

variable (C) in
/-- Over an abelian category `C`, the canonical abelian exact structure on `mod C` is Frobenius if
and only if every object of `C` is projective. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_projective :
    (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius ↔
      ∀ X : C, Projective X :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting C).trans
    forall_projective_iff_forall_splitting.symm

end Abelian

/-! ### Explicit non-vacuity and separation witnesses -/

section Witnesses

open ZeroObject

/-- A representable functor `modYoneda.obj Y` in `mod C` is zero if and only if `𝟙 Y = 0`. -/
theorem isZero_modYoneda_obj_iff {C : Type u} [Category.{v} C] [Preadditive C]
    (Y : C) : IsZero (modYoneda.obj Y) ↔ 𝟙 Y = 0 := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← Functor.map_zero]
  exact ⟨fun h ↦ modYoneda.map_injective h, fun h ↦ congrArg modYoneda.map h⟩

/-- Over any field `K`, the coherent functor category `mod (ModuleCat K)` is nontrivial (since
`modYoneda.obj K` is nonzero). -/
scoped instance instNontrivialFinitelyPresentedFunctorModuleCatField (K : Type u) [Field K] :
    Nontrivial (isFinitelyPresentedFunctor (ModuleCat.{u} K)).FullSubcategory := by
  refine ⟨modYoneda.obj (ModuleCat.of K K), 0, fun h ↦ ?_⟩
  have hz : IsZero (modYoneda.obj (ModuleCat.of K K)) :=
    IsZero.of_iso (isZero_zero _) (eqToIso h)
  have hid : 𝟙 (ModuleCat.of K K) = 0 := (isZero_modYoneda_obj_iff (ModuleCat.of K K)).1 hz
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : K))

/-- Over any field `K`, every object of `ModuleCat K` is weak-kernel injective (and injective), and
the canonical abelian exact structure on `mod (ModuleCat K)` is Frobenius. -/
theorem abelian_isFinitelyPresentedFunctor_moduleCat_field_isFrobenius (K : Type u) [Field K] :
    (ExactStructure.abelian
      (isFinitelyPresentedFunctor (ModuleCat.{u} K)).FullSubcategory).IsFrobenius := by
  rw [abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_projective]
  intro V
  exact ModuleCat.projective_of_free (Module.Basis.ofVectorSpace K V)

/-- The coherent functor category `mod AddCommGrpCat` is nontrivial (since `modYoneda.obj ℤ` is
nonzero). -/
scoped instance instNontrivialFinitelyPresentedFunctorAddCommGrpCat :
    Nontrivial (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory := by
  refine ⟨modYoneda.obj (AddCommGrpCat.of ℤ), 0, fun h ↦ ?_⟩
  have hz : IsZero (modYoneda.obj (AddCommGrpCat.of ℤ)) :=
    IsZero.of_iso (isZero_zero _) (eqToIso h)
  have hid : 𝟙 (AddCommGrpCat.of ℤ) = 0 :=
    (isZero_modYoneda_obj_iff (AddCommGrpCat.of ℤ)).1 hz
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : ℤ))

/-- In `AddCommGrpCat.{0}`, `ℚ` is divisible and hence weak-kernel injective, so its representable
functor `modYoneda.obj ℚ` is both projective and injective in `mod AddCommGrpCat.{0}`. -/
theorem injective_modYoneda_obj_addCommGrpCat_rat :
    IsWeakKernelInjective (AddCommGrpCat.of ℚ) ∧
      Injective (modYoneda.obj (AddCommGrpCat.of ℚ)) :=
  ⟨(isWeakKernelInjective_iff_injective (AddCommGrpCat.of ℚ)).2 inferInstance,
    (injective_modYoneda_obj_iff_injective (AddCommGrpCat.of ℚ)).2 inferInstance⟩

/-- In `AddCommGrpCat.{0}`, `ℤ` is not injective (multiplication by `2` does not split), hence not
weak-kernel injective, so `modYoneda.obj ℤ` is projective but not injective in
`mod AddCommGrpCat.{0}`. -/
theorem not_injective_modYoneda_obj_addCommGrpCat_int :
    ¬ IsWeakKernelInjective (AddCommGrpCat.of ℤ) ∧
      ¬ Injective (modYoneda.obj (AddCommGrpCat.of ℤ)) := by
  have hnot : ¬ Injective (AddCommGrpCat.of ℤ) := by
    intro hZ
    let mul2 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ ↦ 2 * n) (fun a b ↦ by ring))
    have hm : Mono mul2 := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b (hab : 2 * a = 2 * b)
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
    obtain ⟨r, hr⟩ := hZ.factors (𝟙 (AddCommGrpCat.of ℤ)) mul2
    have h1 : (r.hom : ℤ →+ ℤ) 2 = 1 := ConcreteCategory.congr_hom hr (1 : ℤ)
    have h2 : (r.hom : ℤ →+ ℤ) 2 = (r.hom : ℤ →+ ℤ) 1 + (r.hom : ℤ →+ ℤ) 1 := by
      simpa [(by decide : (1 : ℤ) + 1 = 2)] using map_add r.hom (1 : ℤ) 1
    let k : ℤ := (r.hom : ℤ →+ ℤ) 1
    have hk : 1 = k + k := h1.symm.trans h2
    omega
  exact ⟨fun h ↦ hnot ((isWeakKernelInjective_iff_injective _).1 h),
    fun h ↦ hnot ((injective_modYoneda_obj_iff_injective _).1 h)⟩

/-- The canonical abelian exact structure on `mod AddCommGrpCat.{0}` is not Frobenius. -/
theorem not_isFrobenius_abelian_isFinitelyPresentedFunctor_addCommGrpCat :
    ¬ (ExactStructure.abelian
      (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory).IsFrobenius := by
  rw [abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_injective]
  intro hall
  exact not_injective_modYoneda_obj_addCommGrpCat_int.2
    ((injective_modYoneda_obj_iff_injective _).2 (hall (AddCommGrpCat.of ℤ)))

end Witnesses

end TauCeti
