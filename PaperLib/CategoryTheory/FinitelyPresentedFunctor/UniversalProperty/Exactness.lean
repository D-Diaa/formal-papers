module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Equivalence
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels

import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Bicartesian
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Weak-Kernel Exactness Criterion and Witnesses for `modExtend`

Let `C` be a nonempty preadditive category with binary biproducts and weak kernels, and let `D` be
an abelian category. This module characterizes when the right-exact cokernel extension
`TauCeti.modExtend Φ : mod C ⥤ D` of an additive functor `Φ : C ⥤ D` is exact (equivalently,
preserves finite limits) via exactness of `Φ` on weak kernel forks, on chosen weak kernels, on
kernels, and on finite limits, together with nontrivial positive and negative witnesses on
`AddCommGrpCat.{0}`.

## Main declarations

- `TauCeti.forall_isWeakLimit_exact_map_iff`: equivalence between exactness of `Φ : C ⥤ D` on all
  weak kernel forks and exactness on chosen weak kernels `weakKernel.ι f`.
- `TauCeti.preservesFiniteLimits_modExtend_iff_forall_isWeakLimit`,
  `TauCeti.preservesFiniteLimits_modExtend_iff_exact_weakKernel`: weak-kernel exactness criteria
  for `modExtend Φ` when `C` is nonempty with binary biproducts and weak kernels and `D` is
  abelian.
- `TauCeti.preservesFiniteLimits_modExtend_iff_preservesKernels`,
  `TauCeti.preservesFiniteLimits_modExtend_iff_preservesFiniteLimits`,
  `TauCeti.preservesFiniteLimits_modExtend`: kernel and finite-limit preservation criteria for
  `modExtend Φ` when `C` has kernels (and a zero object).
- `TauCeti.modTwoAddCommGrpFunctor`,
  `TauCeti.preservesFiniteColimits_modExtend_modTwoAddCommGrpFunctor`,
  `TauCeti.not_preservesFiniteLimits_modExtend_modTwoAddCommGrpFunctor`,
  `TauCeti.exists_nontrivial_preservesFiniteLimits_modExtend`,
  `TauCeti.exists_nontrivial_not_preservesFiniteLimits_modExtend`: nontrivial positive and negative
  exactness witnesses on `AddCommGrpCat.{0}`.
-/

public section

universe v v' u u'

open CategoryTheory Limits Opposite ZeroObject

namespace TauCeti

section ExactnessOnWeakKernels

section WeakKernels

/-- Equivalence between exactness of `Φ : C ⥤ D` on all weak kernel forks and exactness on the
chosen `weakKernel.ι f` for every morphism `f : X ⟶ Y` in `C`. -/
theorem forall_isWeakLimit_exact_map_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasWeakKernels C] {D : Type u'} [Category.{v'} D] [Abelian D] (Φ : C ⥤ D) [Φ.Additive] :
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : KernelFork f), IsWeakLimit c →
      (ShortComplex.mk (Φ.map c.ι) (Φ.map f)
        (by rw [← Φ.map_comp, KernelFork.condition c, Φ.map_zero])).Exact) ↔
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      (ShortComplex.mk (Φ.map (weakKernel.ι f)) (Φ.map f)
        (by rw [← Φ.map_comp, weakKernel.condition, Φ.map_zero])).Exact) := by
  refine ⟨fun h X Y f ↦ h f (KernelFork.ofι (weakKernel.ι f) (weakKernel.condition f))
    (weakKernelIsWeakKernel f), fun h X Y f c hc ↦ ?_⟩
  have hvc : hc.lift (KernelFork.ofι (weakKernel.ι f) (weakKernel.condition f)) ≫ c.ι =
      weakKernel.ι f :=
    hc.fac (KernelFork.ofι (weakKernel.ι f) (weakKernel.condition f)) WalkingParallelPair.zero
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  have hw := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).1 (h f)
  dsimp at hw ⊢
  have hπ : cokernel.π (Φ.map (weakKernel.ι f)) ≫
      cokernel.desc (Φ.map (weakKernel.ι f)) (cokernel.π (Φ.map c.ι))
        (by rw [← hvc, Φ.map_comp_assoc, cokernel.condition, comp_zero]) =
      cokernel.π (Φ.map c.ι) := cokernel.π_desc _ _ _
  rw [← hπ, reassoc_of% hw, zero_comp]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Nonempty C] [HasBinaryBiproducts C]
  [HasWeakKernels C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

private lemma exact_map_weakKernel_of_preservesFiniteLimits_modExtend
    (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits (modExtend Φ)]
    {X Y : C} (f : X ⟶ Y) (c : KernelFork f) (hc : IsWeakLimit c) :
    (ShortComplex.mk (Φ.map c.ι) (Φ.map f)
      (by rw [← Φ.map_comp, KernelFork.condition c, Φ.map_zero])).Exact := by
  have hw_ab : preadditiveYoneda.map c.ι ≫ preadditiveYoneda.map f = 0 := by
    rw [← preadditiveYoneda.map_comp, KernelFork.condition c, preadditiveYoneda.map_zero]
  have hex_ab :
      (ShortComplex.mk (preadditiveYoneda.map c.ι) (preadditiveYoneda.map f) hw_ab).Exact := by
    rw [exact_preadditiveYoneda_map_iff]
    exact fun V z hz ↦ ⟨hc.lift (KernelFork.ofι z hz),
      hc.fac (KernelFork.ofι z hz) WalkingParallelPair.zero⟩
  let S_mod : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
    ShortComplex.mk (modYoneda.map c.ι) (modYoneda.map f)
      (by rw [← modYoneda.map_comp, KernelFork.condition c, modYoneda.map_zero])
  have hex_G : (S_mod.map (modExtend Φ)).Exact :=
    ((S_mod.exact_map_iff_of_faithful (isFinitelyPresentedFunctor C).ι).1 hex_ab).map (modExtend Φ)
  let η := modYonedaCompModExtendIso Φ
  exact ShortComplex.exact_of_iso
    (ShortComplex.isoMk (η.app c.pt) (η.app X) (η.app Y)
      (η.hom.naturality c.ι).symm (η.hom.naturality f).symm) hex_G

private lemma preservesFiniteLimits_modExtend_of_exact_weakKernel (Φ : C ⥤ D) [Φ.Additive]
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      (ShortComplex.mk (Φ.map (weakKernel.ι f)) (Φ.map f)
        (by rw [← Φ.map_comp, weakKernel.condition, Φ.map_zero])).Exact) :
    PreservesFiniteLimits (modExtend Φ) := by
  let G := modExtend Φ
  let η := modYonedaCompModExtendIso Φ
  have hmono_im : ∀ {X Y : C} (f : X ⟶ Y), Mono (G.map (Abelian.image.ι (modYoneda.map f))) := by
    intro X Y f
    let hf := modYoneda.map f
    let I := Abelian.image hf
    let j : I ⟶ modYoneda.obj Y := Abelian.image.ι hf
    let e : modYoneda.obj X ⟶ I := Abelian.factorThruImage hf
    let w : weakKernel f ⟶ X := weakKernel.ι f
    have hew : modYoneda.map w ≫ e = 0 := by
      rw [← cancel_mono j, Category.assoc, Abelian.image.fac, ← modYoneda.map_comp,
        weakKernel.condition, modYoneda.map_zero, zero_comp]
    have hex_e : (ShortComplex.mk (modYoneda.map w) e hew).Exact := by
      refine ((ShortComplex.mk (modYoneda.map w) e hew).exact_map_iff_of_faithful
        (isFinitelyPresentedFunctor C).ι).1 ?_
      change (ShortComplex.mk (preadditiveYoneda.map w) e.hom
        (congrArg InducedCategory.Hom.hom hew)).Exact
      rw [exact_preadditiveYoneda_map_iff]
      intro V z hz
      have hzf : z ≫ f = 0 := by
        have hje : (e.hom ≫ j.hom).app (op V) z = 0 := by
          rw [NatTrans.comp_app]
          exact (ConcreteCategory.comp_apply _ _ _).trans (by rw [hz, map_zero])
        have hfj : e.hom ≫ j.hom = preadditiveYoneda.map f :=
          congrArg InducedCategory.Hom.hom (Abelian.image.fac hf)
        rwa [hfj] at hje
      exact ⟨weakKernel.lift f z hzf, weakKernel.lift_ι f z hzf⟩
    let hce : IsColimit (CokernelCofork.ofπ e hew) := hex_e.gIsCokernel
    have hwΦ : Φ.map w ≫ Φ.map f = 0 := by rw [← Φ.map_comp, weakKernel.condition, Φ.map_zero]
    have : Mono (cokernel.desc (Φ.map w) (Φ.map f) hwΦ) :=
      (ShortComplex.exact_iff_mono_cokernel_desc _).1 (h f)
    let eI := modExtendPresentationIso Φ hce
    have hfac : eI.hom ≫ cokernel.desc (Φ.map w) (Φ.map f) hwΦ = G.map j ≫ η.hom.app Y := by
      rw [← cancel_epi eI.inv, ← cancel_epi (cokernel.π (Φ.map w)),
        Iso.inv_hom_id_assoc, cokernel.π_desc]
      dsimp only [eI]
      rw [← Category.assoc, cokernel_π_modExtendPresentationIso_inv Φ hce, Category.assoc,
        ← Category.assoc (G.map e), ← G.map_comp, Abelian.image.fac]
      have hnat : G.map (modYoneda.map f) ≫ η.hom.app Y = η.hom.app X ≫ Φ.map f :=
        η.hom.naturality f
      rw [hnat, Iso.inv_hom_id_app_assoc]
    have : Mono (G.map j ≫ η.hom.app Y) := hfac ▸ mono_comp _ _
    exact mono_of_mono (G.map j) (η.hom.app Y)
  have : G.PreservesMonomorphisms := ⟨fun {A B} μ hμ ↦ by
    let F'' := cokernel μ
    let π : B ⟶ F'' := cokernel.π μ
    obtain ⟨X, Y, f, p, hfp, ⟨hc⟩⟩ := isFinitelyPresentedFunctor_iff_exists_isColimit.1 F''.property
    let p_mod : modYoneda.obj Y ⟶ F'' := ObjectProperty.homMk p
    have hw_mod : modYoneda.map f ≫ p_mod = 0 := ObjectProperty.hom_ext _ hfp
    let hc_mod : IsColimit (CokernelCofork.ofπ p_mod hw_mod) := isColimitModYonedaCokernelCofork hc
    have : Epi p_mod := Cofork.IsColimit.epi hc_mod
    let hf := modYoneda.map f
    let S₁ : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
      ShortComplex.mk (Abelian.image.ι hf) p_mod
        (by rw [← cancel_epi (Abelian.factorThruImage hf), ← Category.assoc, Abelian.image.fac,
          hw_mod, comp_zero])
    have hS₁ : S₁.ShortExact := by
      refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
      let φ : ShortComplex.mk hf p_mod hw_mod ⟶ S₁ :=
        { τ₁ := Abelian.factorThruImage hf, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
          comm₁₂ := by dsimp [S₁]; rw [Abelian.image.fac, Category.comp_id] }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
        (ShortComplex.exact_of_g_is_cokernel _ hc_mod)
    let S₂ : ShortComplex (isFinitelyPresentedFunctor C).FullSubcategory :=
      ShortComplex.mk μ π (cokernel.condition μ)
    have hS₂ : S₂.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel μ) inferInstance inferInstance
    let s : modYoneda.obj Y ⟶ B := Projective.factorThru p_mod π
    have hs : s ≫ π = p_mod := Projective.factorThru_comp p_mod π
    have hjs : (Abelian.image.ι hf ≫ s) ≫ π = 0 := by rw [Category.assoc, hs]; exact S₁.zero
    have : Mono S₂.f := hS₂.mono_f
    let ψ : S₁ ⟶ S₂ :=
      { τ₁ := hS₂.exact.lift (Abelian.image.ι hf ≫ s) hjs, τ₂ := s, τ₃ := 𝟙 F'',
        comm₁₂ := hS₂.exact.lift_f (Abelian.image.ι hf ≫ s) hjs,
        comm₂₃ := by dsimp [S₁, S₂]; rw [hs, Category.comp_id] }
    have hsq : IsPushout S₁.f ψ.τ₁ ψ.τ₂ S₂.f :=
      (ExactStructure.abelian _).isPushout_of_conflation_of_isIso₃ ψ
        ((ExactStructure.abelian_conflation S₁).2 hS₁)
        ((ExactStructure.abelian_conflation S₂).2 hS₂)
    exact (MorphismProperty.monomorphisms D).of_isPushout (hsq.map G).flip (hmono_im f)⟩
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms G

/-- **Weak-kernel exactness criterion (all weak kernel forks).** When `C` is nonempty with binary
biproducts and weak kernels and `D` is abelian, the right-exact functor `modExtend Φ` is exact
(equivalently, preserves finite limits) if and only if for every morphism `f : X ⟶ Y` in `C` and
every weak kernel fork `c : KernelFork f` (`IsWeakLimit c`), the sequence
`Φ(c.pt) ⟶ Φ(X) ⟶ Φ(Y)` is exact in `D`. -/
theorem preservesFiniteLimits_modExtend_iff_forall_isWeakLimit (Φ : C ⥤ D) [Φ.Additive] :
    PreservesFiniteLimits (modExtend Φ) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : KernelFork f), IsWeakLimit c →
        (ShortComplex.mk (Φ.map c.ι) (Φ.map f)
          (by rw [← Φ.map_comp, KernelFork.condition c, Φ.map_zero])).Exact :=
  ⟨fun _ _ _ f c hc ↦ exact_map_weakKernel_of_preservesFiniteLimits_modExtend Φ f c hc,
    fun h ↦ preservesFiniteLimits_modExtend_of_exact_weakKernel Φ
      ((forall_isWeakLimit_exact_map_iff Φ).1 h)⟩

/-- **Weak-kernel exactness criterion (chosen weak kernels).** `modExtend Φ` preserves finite
limits if and only if `Φ(weakKernel f) ⟶ Φ(X) ⟶ Φ(Y)` is exact in `D` for every `f : X ⟶ Y` in
`C`. -/
theorem preservesFiniteLimits_modExtend_iff_exact_weakKernel (Φ : C ⥤ D) [Φ.Additive] :
    PreservesFiniteLimits (modExtend Φ) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
        (ShortComplex.mk (Φ.map (weakKernel.ι f)) (Φ.map f)
          (by rw [← Φ.map_comp, weakKernel.condition, Φ.map_zero])).Exact := by
  rw [preservesFiniteLimits_modExtend_iff_forall_isWeakLimit, forall_isWeakLimit_exact_map_iff]

end WeakKernels

section HasKernels

variable {C : Type u} [Category.{v} C] [Preadditive C] [Nonempty C] [HasBinaryBiproducts C]
  [HasKernels C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- When `C` has kernels, `modExtend Φ` preserves finite limits if and only if `Φ` preserves
kernels of all morphisms in `C`. -/
theorem preservesFiniteLimits_modExtend_iff_preservesKernels (Φ : C ⥤ D) [Φ.Additive] :
    PreservesFiniteLimits (modExtend Φ) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesLimit (parallelPair f 0) Φ := by
  rw [preservesFiniteLimits_modExtend_iff_forall_isWeakLimit]
  constructor
  · intro h X Y f
    refine preservesLimit_of_preserves_limit_cone (kernelIsKernel f) ?_
    apply (KernelFork.isLimitMapConeEquiv _ Φ).2
    have hwk0 : IsWeakLimit (KernelFork.ofι (0 : kernel f ⟶ kernel f)
        (zero_comp : (0 : kernel f ⟶ kernel f) ≫ kernel.ι f = 0)) :=
      Fork.IsWeakLimit.mk' _ fun s ↦ ⟨0, by
        rw [zero_comp]
        exact (cancel_mono (kernel.ι f)).1 (by rw [zero_comp, KernelFork.condition])⟩
    have hmono : Mono (Φ.map (kernel.ι f)) :=
      ((ShortComplex.mk (Φ.map (0 : kernel f ⟶ kernel f)) (Φ.map (kernel.ι f))
        (by rw [← Φ.map_comp, zero_comp, Φ.map_zero])).exact_iff_mono (Φ.map_zero _ _)).1
        (h (kernel.ι f) _ hwk0)
    have hwkf : IsWeakLimit (KernelFork.ofι (kernel.ι f) (kernel.condition f)) :=
      Fork.IsWeakLimit.mk' _ fun s ↦
        ⟨kernel.lift f s.ι (KernelFork.condition s), kernel.lift_ι _ _ _⟩
    exact @ShortComplex.Exact.fIsKernel _ _ _ _ _ (h f _ hwkf) hmono
  · intro h X Y f c hc
    have := h f
    let hkΦ : IsLimit (KernelFork.ofι (Φ.map (kernel.ι f))
        (by rw [← Φ.map_comp, kernel.condition, Φ.map_zero])) :=
      KernelFork.mapIsLimit _ (kernelIsKernel f) Φ
    have : Mono (Φ.map (kernel.ι f)) := Fork.IsLimit.mono hkΦ
    let u : c.pt ⟶ kernel f := kernel.lift f c.ι (KernelFork.condition c)
    let s : kernel f ⟶ c.pt := hc.lift (KernelFork.ofι (kernel.ι f) (kernel.condition f))
    have hsu : s ≫ u = 𝟙 (kernel f) := by
      rw [← cancel_mono (kernel.ι f), Category.assoc, kernel.lift_ι, Category.id_comp]
      exact hc.fac (KernelFork.ofι (kernel.ι f) (kernel.condition f)) WalkingParallelPair.zero
    have : IsSplitEpi (Φ.map u) :=
      ⟨⟨{ section_ := Φ.map s, id := by rw [← Φ.map_comp, hsu, Φ.map_id] }⟩⟩
    let φ : ShortComplex.mk (Φ.map c.ι) (Φ.map f)
          (by rw [← Φ.map_comp, KernelFork.condition c, Φ.map_zero]) ⟶
        ShortComplex.mk (Φ.map (kernel.ι f)) (Φ.map f)
          (by rw [← Φ.map_comp, kernel.condition, Φ.map_zero]) :=
      { τ₁ := Φ.map u, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
        comm₁₂ := by dsimp; rw [Category.comp_id, ← Φ.map_comp, kernel.lift_ι] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
      (ShortComplex.exact_of_f_is_kernel _ hkΦ)

end HasKernels

section HasZeroAndKernels

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [HasKernels C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- When `C` has a zero object, binary biproducts, and kernels, `modExtend Φ` preserves finite
limits if and only if `Φ` preserves finite limits. -/
theorem preservesFiniteLimits_modExtend_iff_preservesFiniteLimits (Φ : C ⥤ D) [Φ.Additive] :
    PreservesFiniteLimits (modExtend Φ) ↔ PreservesFiniteLimits Φ := by
  have : Nonempty C := ⟨0⟩
  rw [preservesFiniteLimits_modExtend_iff_preservesKernels]
  refine ⟨fun h ↦ ?_, fun _ _ _ _ ↦ inferInstance⟩
  have := h
  have : HasFiniteBiproducts C := hasFiniteBiproducts_of_hasBinaryBiproducts
  have : HasFiniteProducts C := hasFiniteProducts_of_hasFiniteBiproducts _
  have : HasEqualizers C := Preadditive.hasEqualizers_of_hasKernels
  exact Functor.preservesFiniteLimits_of_preservesKernels Φ

/-- When `C` has a zero object, binary biproducts, and kernels and `Φ : C ⥤ D` preserves finite
limits into an abelian category `D`, its cokernel extension `modExtend Φ` preserves finite limits
(and hence is exact). In particular, for any abelian category `C`, `modExtend (𝟭 C)` is
automatically exact via `inferInstance`. -/
instance preservesFiniteLimits_modExtend (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] :
    PreservesFiniteLimits (modExtend Φ) :=
  (preservesFiniteLimits_modExtend_iff_preservesFiniteLimits Φ).2 inferInstance

end HasZeroAndKernels

end ExactnessOnWeakKernels

section Witnesses

private noncomputable def modTwoMap {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) :
    cokernel ((2 : ℕ) • 𝟙 X) ⟶ cokernel ((2 : ℕ) • 𝟙 Y) :=
  cokernel.desc ((2 : ℕ) • 𝟙 X) (f ≫ cokernel.π ((2 : ℕ) • 𝟙 Y)) (by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
      show (2 : ℕ) • cokernel.π ((2 : ℕ) • 𝟙 Y) =
        ((2 : ℕ) • 𝟙 Y) ≫ cokernel.π ((2 : ℕ) • 𝟙 Y) by
        rw [Preadditive.nsmul_comp, Category.id_comp],
      cokernel.condition, comp_zero])

private lemma modTwoMap_add {X Y : AddCommGrpCat.{0}} (f g : X ⟶ Y) :
    modTwoMap (f + g) = modTwoMap f + modTwoMap g :=
  coequalizer.hom_ext (by
    dsimp [modTwoMap]
    rw [Preadditive.comp_add, cokernel.π_desc, cokernel.π_desc, cokernel.π_desc,
      Preadditive.add_comp])

/-- The mod-`2` reduction endofunctor `X ↦ cokernel ((2 : ℕ) • 𝟙 X)` on `AddCommGrpCat.{0}`. -/
noncomputable def modTwoAddCommGrpFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj X := cokernel ((2 : ℕ) • 𝟙 X)
  map f := modTwoMap f
  map_id X := coequalizer.hom_ext (by simp [modTwoMap])
  map_comp f g := coequalizer.hom_ext (by simp [modTwoMap])

/-- The mod-`2` reduction endofunctor sends `X` to `cokernel ((2 : ℕ) • 𝟙 X)`. -/
@[simp]
lemma modTwoAddCommGrpFunctor_obj (X : AddCommGrpCat.{0}) :
    modTwoAddCommGrpFunctor.obj X = cokernel ((2 : ℕ) • 𝟙 X) := by rfl

/-- Additivity of `modTwoAddCommGrpFunctor`. -/
scoped instance instAdditiveModTwoAddCommGrpFunctor : modTwoAddCommGrpFunctor.Additive where
  map_add {_ _ f g} := modTwoMap_add f g

/-- The cokernel extension of `modTwoAddCommGrpFunctor` preserves all finite colimits. -/
theorem preservesFiniteColimits_modExtend_modTwoAddCommGrpFunctor :
    PreservesFiniteColimits (modExtend modTwoAddCommGrpFunctor) := inferInstance

private lemma not_isZero_modTwoAddCommGrpFunctor_int :
    ¬ IsZero (modTwoAddCommGrpFunctor.obj (AddCommGrpCat.of ℤ)) := by
  dsimp [modTwoAddCommGrpFunctor]
  intro h0
  let S : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
  let q : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ℤ ⧸ S) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
  have h2q : ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) ≫ q = 0 := by
    ext
    change QuotientAddGroup.mk' S ((2 : ℕ) • (1 : ℤ)) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, rfl⟩
  have hdesc := cokernel.π_desc ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)) q h2q
  rw [h0.eq_of_src (cokernel.desc _ q h2q) 0, comp_zero] at hdesc
  have h1 : q (1 : ℤ) = 0 := by rw [← hdesc]; rfl
  rw [show q (1 : ℤ) = QuotientAddGroup.mk' S 1 from rfl, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h1
  obtain ⟨k, hk⟩ := h1
  rw [zsmul_eq_mul] at hk
  omega

/-- The cokernel extension of `modTwoAddCommGrpFunctor` on `AddCommGrpCat.{0}` fails to preserve
finite limits, separating right-exact extensions from exact extensions. -/
theorem not_preservesFiniteLimits_modExtend_modTwoAddCommGrpFunctor :
    ¬ PreservesFiniteLimits (modExtend modTwoAddCommGrpFunctor) := by
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ := (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)
  have hf_inj : Function.Injective f := fun a b hab ↦
    smul_right_injective ℤ (by decide : (2 : ℕ) ≠ 0) hab
  have hf_mono : Mono f := ⟨fun {Z} g h hgh ↦ by
    ext z
    exact hf_inj (congrArg (fun φ : Z ⟶ AddCommGrpCat.of ℤ ↦ φ z) hgh)⟩
  rw [preservesFiniteLimits_modExtend_iff_preservesKernels]
  intro hker
  have := hker f
  have h0k : IsZero (kernel f) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (kernel.ι f)).1
    rw [Category.id_comp, zero_comp, ← cancel_mono f, kernel.condition, zero_comp]
  have h0Φk : IsZero (modTwoAddCommGrpFunctor.obj (kernel f)) := by
    rw [IsZero.iff_id_eq_zero, ← modTwoAddCommGrpFunctor.map_id,
      (IsZero.iff_id_eq_zero _).1 h0k, modTwoAddCommGrpFunctor.map_zero]
  let hkΦ : IsLimit (KernelFork.ofι (modTwoAddCommGrpFunctor.map (kernel.ι f))
      (by rw [← modTwoAddCommGrpFunctor.map_comp, kernel.condition,
        modTwoAddCommGrpFunctor.map_zero])) :=
    KernelFork.mapIsLimit _ (kernelIsKernel f) modTwoAddCommGrpFunctor
  have hmap0 : modTwoAddCommGrpFunctor.map f = 0 := by
    change modTwoMap f = (0 : cokernel f ⟶ cokernel f)
    exact coequalizer.hom_ext (by
      dsimp [modTwoMap]; rw [cokernel.π_desc, cokernel.condition, comp_zero])
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hkΦ (𝟙 _) (by rw [Category.id_comp, hmap0])
  have hid0 : 𝟙 (modTwoAddCommGrpFunctor.obj (AddCommGrpCat.of ℤ)) = 0 := by
    rw [← hu, h0Φk.eq_of_tgt u 0, zero_comp]
  exact not_isZero_modTwoAddCommGrpFunctor_int ((IsZero.iff_id_eq_zero _).2 hid0)

/-- Nontriviality of `AddCommGrpCat.{0}` and existence of a nontrivial additive functor whose
cokernel extension `modExtend` is exact (namely `𝟭 AddCommGrpCat.{0}`). -/
theorem exists_nontrivial_preservesFiniteLimits_modExtend :
    Nontrivial AddCommGrpCat.{0} ∧
      ∃ Φ : AddCommGrpCat.{0} ⥤+ AddCommGrpCat.{0},
        ¬ IsZero Φ.obj ∧ PreservesFiniteLimits (modExtend Φ.obj) := by
  refine ⟨⟨AddCommGrpCat.of PUnit, AddCommGrpCat.of ℤ, fun h ↦ ?_⟩,
    AdditiveFunctor.of (𝟭 AddCommGrpCat.{0}), ?_,
    inferInstanceAs (PreservesFiniteLimits (modExtend (𝟭 AddCommGrpCat.{0})))⟩
  · have : Subsingleton (AddCommGrpCat.of ℤ) := h ▸ inferInstance
    exact zero_ne_one (Subsingleton.elim (0 : ℤ) (1 : ℤ))
  · intro h0
    have hZ : IsZero (AddCommGrpCat.of ℤ) := by
      rw [IsZero.iff_id_eq_zero]
      exact congrArg (fun η ↦ η.app (AddCommGrpCat.of ℤ)) ((IsZero.iff_id_eq_zero _).1 h0)
    exact one_ne_zero (congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ ↦ φ (1 : ℤ))
      ((IsZero.iff_id_eq_zero _).1 hZ))

/-- Existence of a nontrivial additive functor on `AddCommGrpCat.{0}` whose cokernel extension
`modExtend` preserves finite colimits yet does not preserve finite limits. -/
theorem exists_nontrivial_not_preservesFiniteLimits_modExtend :
    ∃ Φ : AddCommGrpCat.{0} ⥤+ AddCommGrpCat.{0},
      ¬ IsZero Φ.obj ∧ PreservesFiniteColimits (modExtend Φ.obj) ∧
        ¬ PreservesFiniteLimits (modExtend Φ.obj) := by
  refine ⟨AdditiveFunctor.of modTwoAddCommGrpFunctor, ?_, inferInstance,
    not_preservesFiniteLimits_modExtend_modTwoAddCommGrpFunctor⟩
  intro h0
  refine not_isZero_modTwoAddCommGrpFunctor_int ?_
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun η ↦ η.app (AddCommGrpCat.of ℤ)) ((IsZero.iff_id_eq_zero _).1 h0)

end Witnesses

end TauCeti
