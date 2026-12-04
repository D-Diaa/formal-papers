module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.AuslanderFormula.Localization
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Exact.Frobenius

import PaperLib.CategoryTheory.FinitelyPresentedFunctor.InjectiveObjects.Frobenius
import PaperLib.CategoryTheory.FinitelyPresentedFunctor.InjectiveObjects.WeakCokernel
import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension

/-!
# Auslander's Contravariant Defect, Torsionless Functors, and the Abelian Frobenius Criterion

For a preadditive or abelian category `C`, this module develops Auslander's contravariant defect
functor `TauCeti.contravariantDefectFunctor : ShortComplex C ⥤ mod C` sending a short complex
`X₁ ⟶ X₂ ⟶ X₃` to `cokernel (preadditiveYoneda.map S.g)`, its four-term exact sequence in `mod C`
and objectwise in `AddCommGrpCat`, splitting and projectivity criteria, the torsionless
characterization of subobjects of representables via the reflection unit of
`TauCeti.modCokernelReflectionAdjunction`, the four-way abelian Frobenius equivalence on `mod C`,
and explicit `[Nontrivial]` non-vacuity and separation witnesses on `AddCommGrpCat.{0}`.

## Main declarations

- `TauCeti.contravariantDefectFunctor`, `TauCeti.contravariantDefect`,
  `TauCeti.contravariantDefectπ`, `TauCeti.isColimitContravariantDefectCofork`,
  `TauCeti.exact_modYoneda_map_of_shortExact`, `TauCeti.isEffaceableMod_contravariantDefect`,
  `TauCeti.isZero_contravariantDefect_iff_nonempty_splitting`, `TauCeti.contravariantDefectEvalIso`,
  `TauCeti.projective_iff_forall_shortExact_isZero_contravariantDefect`: Auslander's contravariant
  defect, its four-term exact sequence in `mod C` and objectwise in `AddCommGrpCat`, splitting
  criteria, and the defect projectivity criterion.
- `TauCeti.isEffaceableMod_kernel_unit_app`, `TauCeti.isEffaceableMod_cokernel_unit_app`,
  `TauCeti.tfae_subobject_of_modYoneda`,
  `TauCeti.tfae_finitelyPresentedFunctor_isFrobenius_of_abelian`: torsionless subobjects of
  representables and the four-way Frobenius `List.TFAE`.
- `TauCeti.mulTwoAddCommGrpShortComplex`, `TauCeti.shortExact_mulTwoAddCommGrpShortComplex`,
  `TauCeti.exists_nontrivial_isEffaceableMod`, `TauCeti.exists_nontrivial_not_isEffaceableMod`:
  explicit `[Nontrivial]` non-vacuity and separation witnesses on `AddCommGrpCat.{0}`.
-/

public section

universe v u

open CategoryTheory Limits Opposite ZeroObject

namespace TauCeti

/-! ### Auslander's contravariant defect on short complexes and short exact sequences -/

section ContravariantDefectPreadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (C) in
/-- **Auslander's contravariant defect functor** `ShortComplex C ⥤ mod C`, sending each short
complex `S : X₁ ⟶ X₂ ⟶ X₃` in a preadditive category `C` to `cokernel (preadditiveYoneda.map S.g)`
and each morphism `τ : S ⟶ S'` to the induced morphism on cokernels. -/
@[expose] noncomputable def contravariantDefectFunctor :
    ShortComplex C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory where
  obj S := ⟨cokernel (preadditiveYoneda.map S.g),
    isFinitelyPresentedFunctor_cokernel_preadditiveYoneda S.g⟩
  map {S S'} τ := ObjectProperty.homMk <|
    cokernel.map (preadditiveYoneda.map S.g) (preadditiveYoneda.map S'.g)
      (preadditiveYoneda.map τ.τ₂) (preadditiveYoneda.map τ.τ₃)
      (by simp [← Functor.map_comp, τ.comm₂₃])
  map_id S := by ext1; apply coequalizer.hom_ext; simp
  map_comp {S₁ S₂ S₃} τ τ' := by ext1; apply coequalizer.hom_ext; simp

/-- Defining equation on objects for `TauCeti.contravariantDefectFunctor`. -/
theorem contravariantDefectFunctor_def (S : ShortComplex C) :
    (contravariantDefectFunctor C).obj S =
      ⟨cokernel (preadditiveYoneda.map S.g),
        isFinitelyPresentedFunctor_cokernel_preadditiveYoneda S.g⟩ := rfl

/-- The underlying functor of `(contravariantDefectFunctor C).obj S` is
`cokernel (preadditiveYoneda.map S.g)`. -/
@[simp, grind =]
theorem contravariantDefectFunctor_obj_obj (S : ShortComplex C) :
    ((contravariantDefectFunctor C).obj S).obj = cokernel (preadditiveYoneda.map S.g) := rfl

/-- Underlying natural transformation of `(contravariantDefectFunctor C).map τ`. -/
@[simp, grind =]
theorem contravariantDefectFunctor_map_hom {S S' : ShortComplex C} (τ : S ⟶ S') :
    ((contravariantDefectFunctor C).map τ).hom =
      cokernel.map (preadditiveYoneda.map S.g) (preadditiveYoneda.map S'.g)
        (preadditiveYoneda.map τ.τ₂) (preadditiveYoneda.map τ.τ₃)
        (by simp [← Functor.map_comp, τ.comm₂₃]) := rfl

/-- *Auslander's contravariant defect* `w_S : mod C` of a short complex `S : ShortComplex C`. -/
noncomputable abbrev contravariantDefect (S : ShortComplex C) :
    (isFinitelyPresentedFunctor C).FullSubcategory := (contravariantDefectFunctor C).obj S

/-- Canonical cokernel projection `modYoneda.obj S.X₃ ⟶ contravariantDefect S` in `mod C`. -/
@[expose] noncomputable def contravariantDefectπ (S : ShortComplex C) :
    modYoneda.obj S.X₃ ⟶ contravariantDefect S :=
  ObjectProperty.homMk (cokernel.π (preadditiveYoneda.map S.g))

/-- Defining equation for `TauCeti.contravariantDefectπ`. -/
theorem contravariantDefectπ_def (S : ShortComplex C) :
    contravariantDefectπ S = ObjectProperty.homMk (cokernel.π (preadditiveYoneda.map S.g)) := rfl

/-- The underlying natural transformation of `contravariantDefectπ S` is
`cokernel.π (preadditiveYoneda.map S.g)`. -/
@[simp, grind =]
theorem contravariantDefectπ_hom (S : ShortComplex C) :
    (contravariantDefectπ S).hom = cokernel.π (preadditiveYoneda.map S.g) := rfl

/-- `contravariantDefectπ S` annihilates `modYoneda.map S.g` in `mod C`. -/
@[reassoc]
theorem modYoneda_map_g_comp_contravariantDefectπ (S : ShortComplex C) :
    modYoneda.map S.g ≫ contravariantDefectπ S = 0 :=
  ObjectProperty.hom_ext _ (cokernel.condition (preadditiveYoneda.map S.g))

/-- Naturality of `contravariantDefectπ` with respect to morphisms of short complexes. -/
@[reassoc (attr := simp)]
theorem contravariantDefectπ_naturality {S S' : ShortComplex C} (τ : S ⟶ S') :
    contravariantDefectπ S ≫ (contravariantDefectFunctor C).map τ =
      modYoneda.map τ.τ₃ ≫ contravariantDefectπ S' :=
  ObjectProperty.hom_ext _ (cokernel.π_desc _ _ _)

/-- `contravariantDefectπ S` exhibits `contravariantDefect S` as a cokernel of `modYoneda.map S.g`
in `mod C`. -/
noncomputable def isColimitContravariantDefectCofork (S : ShortComplex C) :
    IsColimit (CokernelCofork.ofπ (contravariantDefectπ S)
      (modYoneda_map_g_comp_contravariantDefectπ S)) :=
  modCokernelIsColimit S.g

/-- The defect projection `contravariantDefectπ S` is an epimorphism in `mod C`. -/
instance instEpiContravariantDefectπ (S : ShortComplex C) : Epi (contravariantDefectπ S) :=
  Cofork.IsColimit.epi (isColimitContravariantDefectCofork S)

/-- Additivity of `contravariantDefectFunctor C`. -/
instance instAdditiveContravariantDefectFunctor : (contravariantDefectFunctor C).Additive where
  map_add {S S' τ τ'} := by
    rw [← cancel_epi (contravariantDefectπ S), Preadditive.comp_add,
      contravariantDefectπ_naturality, contravariantDefectπ_naturality,
      contravariantDefectπ_naturality, ShortComplex.add_τ₃, Functor.map_add, Preadditive.add_comp]

/-- For any short complex `S` in a preadditive category `C`, `contravariantDefect S` is zero in
`mod C` if and only if `S.g` is a split epimorphism in `C`. -/
theorem isZero_contravariantDefect_iff_isSplitEpi {S : ShortComplex C} :
    IsZero (contravariantDefect S) ↔ IsSplitEpi S.g := by
  have hzero_iff : IsZero (contravariantDefect S) ↔ IsZero (contravariantDefect S).obj :=
    ⟨fun h ↦ (isFinitelyPresentedFunctor C).ι.map_isZero h,
      fun h ↦ IsZero.of_full_of_faithful_of_isZero (isFinitelyPresentedFunctor C).ι _ h⟩
  rw [hzero_iff]
  constructor
  · intro h0
    have hepi : Epi (preadditiveYoneda.map S.g) :=
      Preadditive.epi_of_isZero_cokernel (preadditiveYoneda.map S.g) h0
    obtain ⟨s : S.X₃ ⟶ S.X₂, hs⟩ :=
      (AddCommGrpCat.epi_iff_surjective ((preadditiveYoneda.map S.g).app (op S.X₃))).1
        inferInstance (𝟙 S.X₃)
    exact IsSplitEpi.mk' ⟨s, hs⟩
  · intro _
    have : IsSplitEpi (preadditiveYoneda.map S.g) :=
      ⟨⟨{ section_ := preadditiveYoneda.map (section_ S.g)
          id := by rw [← preadditiveYoneda.map_comp, IsSplitEpi.id, preadditiveYoneda.map_id] }⟩⟩
    exact isZero_cokernel_of_epi (preadditiveYoneda.map S.g)

/-- Canonical objectwise isomorphism identifying `(contravariantDefect S).obj.obj (op Z)` with
`cokernel ((preadditiveYoneda.map S.g).app (op Z))` in `AddCommGrpCat`. -/
noncomputable def contravariantDefectEvalIso (S : ShortComplex C) (Z : C) :
    (contravariantDefect S).obj.obj (op Z) ≅
      cokernel ((preadditiveYoneda.map S.g).app (op Z)) :=
  PreservesCokernel.iso ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op Z))
    (preadditiveYoneda.map S.g)

end ContravariantDefectPreadditive

section ContravariantDefectAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- First exactness step of the four-term defect sequence in `mod C`: for a short exact sequence
`S`, `modYoneda.map S.f` is a monomorphism. -/
theorem mono_modYoneda_map_f_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    Mono (modYoneda.map S.f) := by
  have := hS.mono_f; infer_instance

/-- Second exactness step of the four-term defect sequence in `mod C`: for a short exact sequence
`S`, `modYoneda.obj S.X₁ ⟶ modYoneda.obj S.X₂ ⟶ modYoneda.obj S.X₃` is exact in `mod C`. -/
theorem exact_modYoneda_map_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    (ShortComplex.mk (modYoneda.map S.f) (modYoneda.map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact := by
  have := hS.mono_f
  exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hS.fIsKernel modYoneda)

/-- Third exactness step of the four-term defect sequence in `mod C`:
`modYoneda.obj S.X₂ ⟶ modYoneda.obj S.X₃ ⟶ contravariantDefect S` is exact in `mod C`. -/
theorem exact_modYoneda_contravariantDefectπ (S : ShortComplex C) :
    (ShortComplex.mk (modYoneda.map S.g) (contravariantDefectπ S)
      (modYoneda_map_g_comp_contravariantDefectπ S)).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (isColimitContravariantDefectCofork S)

/-- For every short exact sequence `S` in an abelian category `C`, the contravariant defect
`contravariantDefect S` belongs to `isEffaceableMod C`. -/
theorem isEffaceableMod_contravariantDefect {S : ShortComplex C} (hS : S.ShortExact) :
    isEffaceableMod C (contravariantDefect S) := by
  have := hS.epi_g
  exact (isEffaceableMod_iff_exists_epi_modYoneda_presentation _).2
    ⟨S.X₂, S.X₃, S.g, contravariantDefectπ S, modYoneda_map_g_comp_contravariantDefectπ S,
      inferInstance, ⟨isColimitContravariantDefectCofork S⟩⟩

/-- For every short complex `S` in an abelian category `C`, `contravariantDefect S` has projective
dimension at most `2` in `mod C`. -/
theorem hasProjectiveDimensionLE_contravariantDefect (S : ShortComplex C) :
    HasProjectiveDimensionLE (contravariantDefect S) 2 :=
  hasProjectiveDimensionLE_two_of_hasKernels (contravariantDefect S)

/-- **Auslander's defect splitting criterion.** A short exact sequence `S` in an abelian category
`C` splits if and only if its contravariant defect `contravariantDefect S` is zero in `mod C`. -/
theorem isZero_contravariantDefect_iff_nonempty_splitting {S : ShortComplex C}
    (hS : S.ShortExact) : IsZero (contravariantDefect S) ↔ Nonempty S.Splitting := by
  rw [isZero_contravariantDefect_iff_isSplitEpi]
  exact ⟨fun _ ↦ ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact (section_ S.g)
    (IsSplitEpi.id S.g) hS.mono_f⟩, fun ⟨sp⟩ ↦ sp.isSplitEpi_g⟩

/-- Split-monomorphism form of Auslander's defect splitting criterion: for a short exact sequence
`S`, `contravariantDefect S` is zero if and only if `S.f` is a split monomorphism. -/
theorem isZero_contravariantDefect_iff_isSplitMono {S : ShortComplex C}
    (hS : S.ShortExact) : IsZero (contravariantDefect S) ↔ IsSplitMono S.f := by
  rw [isZero_contravariantDefect_iff_nonempty_splitting hS]
  exact ⟨fun ⟨sp⟩ ↦ sp.isSplitMono_f, fun _ ↦
    ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact (retraction S.f)
      (IsSplitMono.id S.f) hS.epi_g⟩⟩

/-- Objectwise monomorphism step at `Z : C` of the evaluated four-term defect sequence
`0 ⟶ Hom(Z, X₁) ⟶ Hom(Z, X₂) ⟶ Hom(Z, X₃) ⟶ w_S(Z) ⟶ 0`. -/
theorem mono_preadditiveYoneda_app_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (Z : C) : Mono ((preadditiveYoneda.map S.f).app (op Z)) := by
  have := hS.mono_f; infer_instance

/-- Objectwise exactness at `Hom(Z, X₂)` of the evaluated four-term defect sequence. -/
theorem exact_preadditiveYoneda_app_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (Z : C) :
    (ShortComplex.mk ((preadditiveYoneda.map S.f).app (op Z))
      ((preadditiveYoneda.map S.g).app (op Z))
      (by rw [← NatTrans.comp_app, ← preadditiveYoneda.map_comp, S.zero,
        preadditiveYoneda.map_zero, NatTrans.app_zero])).Exact := by
  have := hS.mono_f
  have hex : (ShortComplex.mk (preadditiveYoneda.map S.f) (preadditiveYoneda.map S.g)
      (by rw [← preadditiveYoneda.map_comp, S.zero, preadditiveYoneda.map_zero])).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hS.fIsKernel preadditiveYoneda)
  exact hex.map ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op Z))

/-- Objectwise exactness at `Hom(Z, X₃)` of the evaluated four-term defect sequence. -/
theorem exact_preadditiveYoneda_contravariantDefectπ_app (S : ShortComplex C) (Z : C) :
    (ShortComplex.mk ((preadditiveYoneda.map S.g).app (op Z))
      ((contravariantDefectπ S).hom.app (op Z))
      (by
        change (preadditiveYoneda.map S.g ≫ cokernel.π (preadditiveYoneda.map S.g)).app (op Z) = 0
        rw [cokernel.condition, NatTrans.app_zero])).Exact :=
  (ShortComplex.exact_cokernel (preadditiveYoneda.map S.g)).map
    ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op Z))

/-- Objectwise epimorphism step onto `(contravariantDefect S).obj.obj (op Z)` at every `Z : C`. -/
theorem epi_contravariantDefectπ_app (S : ShortComplex C) (Z : C) :
    Epi ((contravariantDefectπ S).hom.app (op Z)) :=
  inferInstanceAs (Epi ((cokernel.π (preadditiveYoneda.map S.g)).app (op Z)))

/-- **Defect projectivity criterion.** An object `P` of an abelian category `C` is projective if
and only if `(contravariantDefect S).obj.obj (op P)` vanishes for every short exact sequence `S` in
`C`. -/
theorem projective_iff_forall_shortExact_isZero_contravariantDefect (P : C) :
    Projective P ↔
      ∀ (S : ShortComplex C), S.ShortExact → IsZero ((contravariantDefect S).obj.obj (op P)) := by
  constructor
  · intro _ S hS
    have := hS.epi_g
    have hepi : Epi ((preadditiveYoneda.map S.g).app (op P)) := by
      rw [AddCommGrpCat.epi_iff_surjective]
      exact fun (u : P ⟶ S.X₃) ↦ ⟨Projective.factorThru u S.g, Projective.factorThru_comp u S.g⟩
    exact IsZero.of_iso (isZero_cokernel_of_epi ((preadditiveYoneda.map S.g).app (op P)))
      (contravariantDefectEvalIso S P)
  · intro h
    refine ⟨fun {E Z} u e _ ↦ ?_⟩
    let S : ShortComplex C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel e) inferInstance inferInstance
    have hepi : Epi ((preadditiveYoneda.map S.g).app (op P)) :=
      Preadditive.epi_of_isZero_cokernel _
        (IsZero.of_iso (h S hS) (contravariantDefectEvalIso S P).symm)
    obtain ⟨v : P ⟶ E, hv⟩ :=
      (AddCommGrpCat.epi_iff_surjective ((preadditiveYoneda.map S.g).app (op P))).1 hepi u
    exact ⟨v, hv⟩

end ContravariantDefectAbelian

/-! ### Torsionless functors and the four-way abelian Frobenius characterization -/

section TorsionlessAndFrobenius

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- For every `F : mod C`, `(modCokernelReflectionAdjunction C).unit.app F` is inverted by
`modCokernelReflection C`. -/
instance isIso_modCokernelReflection_map_unit_app
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    IsIso ((modCokernelReflection C).map ((modCokernelReflectionAdjunction C).unit.app F)) :=
  (ObjectProperty.isLocal_iff_isIso_map (modCokernelReflectionAdjunction C)
    ((modCokernelReflectionAdjunction C).unit.app F)).1
    (ObjectProperty.isLocal_adj_unit_app (modCokernelReflectionAdjunction C) F)

/-- For every `F : mod C`, `kernel ((modCokernelReflectionAdjunction C).unit.app F)` is
effaceable. -/
theorem isEffaceableMod_kernel_unit_app (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C (kernel ((modCokernelReflectionAdjunction C).unit.app F)) :=
  ((isIso_modCokernelReflection_map_iff
    ((modCokernelReflectionAdjunction C).unit.app F)).1 inferInstance).1

/-- For every `F : mod C`, `cokernel ((modCokernelReflectionAdjunction C).unit.app F)` is
effaceable. -/
theorem isEffaceableMod_cokernel_unit_app (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    isEffaceableMod C (cokernel ((modCokernelReflectionAdjunction C).unit.app F)) :=
  ((isIso_modCokernelReflection_map_iff
    ((modCokernelReflectionAdjunction C).unit.app F)).1 inferInstance).2

/-- A finitely presented functor `F : mod C` embeds as a subobject of some representable functor
`modYoneda.obj Z` if and only if `(modCokernelReflectionAdjunction C).unit.app F` is monic. -/
theorem exists_mono_modYoneda_obj_iff_mono_unit_app
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    (∃ (Z : C) (μ : F ⟶ modYoneda.obj Z), Mono μ) ↔
      Mono ((modCokernelReflectionAdjunction C).unit.app F) := by
  let adj := modCokernelReflectionAdjunction C
  refine ⟨?_, fun hη ↦ ⟨(modCokernelReflection C).obj F, adj.unit.app F, hη⟩⟩
  rintro ⟨Z, μ, hμ⟩
  let g : modYoneda.obj ((modCokernelReflection C).obj F) ⟶ modYoneda.obj Z :=
    modYoneda.map ((adj.homEquiv F Z).symm μ)
  have hfac : adj.unit.app F ≫ g = μ :=
    (adj.homEquiv_unit F Z _).symm.trans (Equiv.apply_symm_apply _ μ)
  have : Mono (adj.unit.app F ≫ g) := hfac.symm ▸ hμ
  exact mono_of_mono (adj.unit.app F) g

/-- The reflection unit `(modCokernelReflectionAdjunction C).unit.app F` is a monomorphism if and
only if `F` is `isEffaceableMod C`-torsionfree (`Hom(E, F) = 0` for all `E ∈ eff C`). -/
theorem mono_unit_app_iff_forall_isEffaceableMod_hom_eq_zero
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    Mono ((modCokernelReflectionAdjunction C).unit.app F) ↔
      ∀ ⦃E : (isFinitelyPresentedFunctor C).FullSubcategory⦄,
        isEffaceableMod C E → ∀ (φ : E ⟶ F), φ = 0 := by
  let η := (modCokernelReflectionAdjunction C).unit.app F
  constructor
  · intro _ E hE φ
    exact (cancel_mono η).1
      (((isEffaceableMod_iff_forall_hom_modYoneda_eq_zero E).1 hE _ (φ ≫ η)).trans zero_comp.symm)
  · intro htor
    rw [Preadditive.mono_iff_cancel_zero]
    intro G ψ hψη
    rw [← kernel.lift_ι η ψ hψη, htor (isEffaceableMod_kernel_unit_app F) (kernel.ι η), comp_zero]

/-- `F : mod C` embeds into a representable functor if and only if `F` is `eff C`-torsionfree. -/
theorem exists_mono_modYoneda_obj_iff_forall_isEffaceableMod_hom_eq_zero
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    (∃ (Z : C) (μ : F ⟶ modYoneda.obj Z), Mono μ) ↔
      ∀ ⦃E : (isFinitelyPresentedFunctor C).FullSubcategory⦄,
        isEffaceableMod C E → ∀ (φ : E ⟶ F), φ = 0 :=
  (exists_mono_modYoneda_obj_iff_mono_unit_app F).trans
    (mono_unit_app_iff_forall_isEffaceableMod_hom_eq_zero F)

/-- **Three-way characterization of torsionless functors in `mod C`.** Over an abelian category
`C`, embedding into a representable functor, monomorphicity of the reflection unit `η_F`, and
`isEffaceableMod C`-torsionfreeness are equivalent. -/
theorem tfae_subobject_of_modYoneda (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    List.TFAE
      [ ∃ (Z : C) (μ : F ⟶ modYoneda.obj Z), Mono μ
      , Mono ((modCokernelReflectionAdjunction C).unit.app F)
      , ∀ ⦃E : (isFinitelyPresentedFunctor C).FullSubcategory⦄,
          isEffaceableMod C E → ∀ (φ : E ⟶ F), φ = 0 ] := by
  tfae_have 1 ↔ 2 := exists_mono_modYoneda_obj_iff_mono_unit_app F
  tfae_have 2 ↔ 3 := mono_unit_app_iff_forall_isEffaceableMod_hom_eq_zero F
  tfae_finish

variable (C) in
/-- Every short exact sequence in an abelian category `C` splits if and only if every effaceable
functor in `mod C` is a zero object. -/
theorem forall_shortExact_splitting_iff_forall_isEffaceableMod_isZero :
    (∀ (S : ShortComplex C), S.ShortExact → Nonempty S.Splitting) ↔
      ∀ (E : (isFinitelyPresentedFunctor C).FullSubcategory), isEffaceableMod C E → IsZero E := by
  constructor
  · intro hsplit E hE
    obtain ⟨X, Y, f, p, w, hf, ⟨hc⟩⟩ :=
      (isEffaceableMod_iff_exists_epi_modYoneda_presentation E).1 hE
    obtain ⟨sp⟩ := hsplit (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance)
    have : IsSplitEpi f := sp.isSplitEpi_g
    have : IsSplitEpi (modYoneda.map f) :=
      ⟨⟨{ section_ := modYoneda.map (section_ f)
          id := by rw [← modYoneda.map_comp, IsSplitEpi.id, modYoneda.map_id] }⟩⟩
    exact CokernelCofork.IsColimit.isZero_of_epi hc
  · intro hzero S hS
    exact (isZero_contravariantDefect_iff_nonempty_splitting hS).1
      (hzero (contravariantDefect S) (isEffaceableMod_contravariantDefect hS))

variable (C) in
/-- Every effaceable functor in `mod C` is zero if and only if `modYoneda : C ⥤ mod C` is an
equivalence of categories. -/
theorem forall_isEffaceableMod_isZero_iff_isEquivalence_modYoneda :
    (∀ (E : (isFinitelyPresentedFunctor C).FullSubcategory), isEffaceableMod C E → IsZero E) ↔
      (modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory).IsEquivalence := by
  let adj := modCokernelReflectionAdjunction C
  constructor
  · intro hzero
    have : IsIso adj.unit := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro F
      have : Mono (adj.unit.app F) := (mono_unit_app_iff_forall_isEffaceableMod_hom_eq_zero F).2
        fun E hE φ ↦ (hzero E hE).eq_of_src φ 0
      have : Epi (adj.unit.app F) :=
        Preadditive.epi_of_isZero_cokernel _ (hzero _ (isEffaceableMod_cokernel_unit_app F))
      exact isIso_of_mono_of_epi (adj.unit.app F)
    exact adj.toEquivalence.isEquivalence_inverse
  · intro _ E hE
    let e := (modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory).objObjPreimageIso E
    have hZ := (isEffaceableMod_iff_forall_subsingleton_hom_modYoneda E).1 hE
      ((modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory).objPreimage E)
    have hsub : Subsingleton (E ⟶ E) :=
      ⟨fun a b ↦ (cancel_mono e.inv).1 (hZ.elim (a ≫ e.inv) (b ≫ e.inv))⟩
    exact (IsZero.iff_id_eq_zero E).2 (hsub.elim (𝟙 E) 0)

variable (C) in
/-- Over an abelian category `C`, `(ExactStructure.abelian (mod C)).IsFrobenius` holds if and only
if every effaceable functor in `mod C` is zero. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_isEffaceableMod_isZero :
    (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius ↔
      ∀ (E : (isFinitelyPresentedFunctor C).FullSubcategory), isEffaceableMod C E → IsZero E :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting C).trans
    (forall_shortExact_splitting_iff_forall_isEffaceableMod_isZero C)

variable (C) in
/-- Over an abelian category `C`, `(ExactStructure.abelian (mod C)).IsFrobenius` holds if and only
if `modYoneda : C ⥤ mod C` is an equivalence of categories. -/
theorem abelian_isFinitelyPresentedFunctor_isFrobenius_iff_isEquivalence_modYoneda :
    (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius ↔
      (modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory).IsEquivalence :=
  (abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_isEffaceableMod_isZero C).trans
    (forall_isEffaceableMod_isZero_iff_isEquivalence_modYoneda C)

variable (C) in
/-- **Four-way Frobenius equivalence for `mod C` over an abelian category `C`.** The canonical
abelian exact structure on `mod C` is Frobenius, every short exact sequence in `C` splits,
`isEffaceableMod C` vanishes, and `modYoneda : C ⥤ mod C` is an equivalence are all equivalent. -/
theorem tfae_finitelyPresentedFunctor_isFrobenius_of_abelian :
    List.TFAE
      [ (ExactStructure.abelian (isFinitelyPresentedFunctor C).FullSubcategory).IsFrobenius
      , ∀ (S : ShortComplex C), S.ShortExact → Nonempty S.Splitting
      , ∀ (E : (isFinitelyPresentedFunctor C).FullSubcategory), isEffaceableMod C E → IsZero E
      , (modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory).IsEquivalence ] := by
  tfae_have 1 ↔ 2 := abelian_isFinitelyPresentedFunctor_isFrobenius_iff_forall_splitting C
  tfae_have 2 ↔ 3 := forall_shortExact_splitting_iff_forall_isEffaceableMod_isZero C
  tfae_have 3 ↔ 4 := forall_isEffaceableMod_isZero_iff_isEquivalence_modYoneda C
  tfae_finish

end TorsionlessAndFrobenius

/-! ### Explicit `[Nontrivial]` non-vacuity and separation witnesses on `AddCommGrpCat.{0}` -/

section Witnesses

/-- The canonical non-split short exact sequence `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` in
`AddCommGrpCat.{0}`. -/
@[expose] noncomputable def mulTwoAddCommGrpShortComplex : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ))
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℤ)))) (by
      ext
      change QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℤ)) ((2 : ℕ) • (1 : ℤ)) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, rfl⟩)

/-- Short exactness of `mulTwoAddCommGrpShortComplex` in `AddCommGrpCat.{0}`. -/
theorem shortExact_mulTwoAddCommGrpShortComplex :
    mulTwoAddCommGrpShortComplex.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    intro (x : ℤ) hx
    change QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℤ)) x = 0 at hx
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      at hx
    obtain ⟨k, rfl⟩ := hx
    refine ⟨k, ?_⟩
    change (2 : ℕ) • k = k • (2 : ℤ)
    rw [nsmul_eq_mul, zsmul_eq_mul]
    exact mul_comm 2 k
  · rw [AddCommGrpCat.mono_iff_injective]
    exact fun (a : ℤ) (b : ℤ) hab ↦ smul_right_injective ℤ (by decide : (2 : ℕ) ≠ 0) hab
  · rw [AddCommGrpCat.epi_iff_surjective]
    exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 : ℤ))

/-- The contravariant defect of `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` belongs to
`isEffaceableMod AddCommGrpCat.{0}`. -/
theorem isEffaceableMod_contravariantDefect_mulTwoAddCommGrp :
    isEffaceableMod AddCommGrpCat.{0} (contravariantDefect mulTwoAddCommGrpShortComplex) :=
  isEffaceableMod_contravariantDefect shortExact_mulTwoAddCommGrpShortComplex

/-- The contravariant defect of `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` is nonzero in
`mod AddCommGrpCat.{0}` because `ℤ ⟶ ℤ/2ℤ` does not split. -/
theorem not_isZero_contravariantDefect_mulTwoAddCommGrp :
    ¬ IsZero (contravariantDefect mulTwoAddCommGrpShortComplex) := by
  rw [isZero_contravariantDefect_iff_isSplitEpi]
  intro hsplit
  let S2 := AddSubgroup.zmultiples (2 : ℤ)
  let s : (ℤ ⧸ S2) →+ ℤ := (section_ mulTwoAddCommGrpShortComplex.g).hom
  let bar1 : ℤ ⧸ S2 := QuotientAddGroup.mk' S2 1
  have h2bar1 : (2 : ℕ) • bar1 = 0 := by
    change QuotientAddGroup.mk' S2 ((2 : ℕ) • (1 : ℤ)) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, rfl⟩
  have hs0 : (2 : ℕ) • s bar1 = 0 := by rw [← map_nsmul s, h2bar1, map_zero]
  have hs0' : s bar1 = 0 := by rw [nsmul_eq_mul] at hs0; omega
  have hid : QuotientAddGroup.mk' S2 (s bar1) = bar1 :=
    ConcreteCategory.congr_hom (IsSplitEpi.id mulTwoAddCommGrpShortComplex.g) bar1
  rw [hs0', map_zero] at hid
  have hmem : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) :=
    (QuotientAddGroup.eq_zero_iff (N := S2) 1).1 hid.symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  rw [zsmul_eq_mul] at hk
  omega

/-- The representable functor `modYoneda.obj (AddCommGrpCat.of ℤ)` is not effaceable in
`mod AddCommGrpCat.{0}`. -/
theorem not_isEffaceableMod_modYoneda_addCommGrp_int :
    ¬ isEffaceableMod AddCommGrpCat.{0} (modYoneda.obj (AddCommGrpCat.of ℤ)) := by
  rw [isEffaceableMod_iff_isZero_modCokernelReflection]
  intro h0
  have hZ : IsZero (AddCommGrpCat.of ℤ) :=
    IsZero.of_iso h0 ((modYonedaCompReflectionIso AddCommGrpCat.{0}).app (AddCommGrpCat.of ℤ)).symm
  have h10 : (1 : ℤ) = 0 := by
    simpa using ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1 hZ) (1 : ℤ)
  exact one_ne_zero h10

/-- Positive `[Nontrivial]` non-vacuity witness: `mod AddCommGrpCat.{0}` is nontrivial and contains
a nonzero effaceable functor (whose underlying presheaf satisfies `IsLocallyEffaceable`). -/
theorem exists_nontrivial_isEffaceableMod :
    Nontrivial (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory ∧
      ∃ E : (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory,
        ¬ IsZero E ∧ isEffaceableMod AddCommGrpCat.{0} E ∧ IsLocallyEffaceable E.obj :=
  ⟨instNontrivialFinitelyPresentedFunctorAddCommGrpCat,
    contravariantDefect mulTwoAddCommGrpShortComplex,
    not_isZero_contravariantDefect_mulTwoAddCommGrp,
    isEffaceableMod_contravariantDefect_mulTwoAddCommGrp,
    (isEffaceableMod_iff _).1 isEffaceableMod_contravariantDefect_mulTwoAddCommGrp⟩

/-- Negative `[Nontrivial]` non-tautology witness: `mod AddCommGrpCat.{0}` contains a nonzero
finitely presented functor (`modYoneda.obj ℤ`) that is not effaceable. -/
theorem exists_nontrivial_not_isEffaceableMod :
    Nontrivial (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory ∧
      ∃ F : (isFinitelyPresentedFunctor AddCommGrpCat.{0}).FullSubcategory,
        ¬ IsZero F ∧ ¬ isEffaceableMod AddCommGrpCat.{0} F ∧ ¬ IsLocallyEffaceable F.obj := by
  refine ⟨instNontrivialFinitelyPresentedFunctorAddCommGrpCat,
    modYoneda.obj (AddCommGrpCat.of ℤ), ?_,
    not_isEffaceableMod_modYoneda_addCommGrp_int,
    mt (isEffaceableMod_iff _).2 not_isEffaceableMod_modYoneda_addCommGrp_int⟩
  rw [isZero_modYoneda_obj_iff]
  intro hid
  have h10 : (1 : ℤ) = 0 := by simpa using ConcreteCategory.congr_hom hid (1 : ℤ)
  exact one_ne_zero h10

end Witnesses

end TauCeti
