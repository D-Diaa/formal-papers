module

public import PaperLib.CategoryTheory.Abelian.TorsionPair
public import PaperLib.CategoryTheory.Localization.ObjectProperty.WeakTorsionPair
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

/-!
# Torsion Pairs, Canonical Sequences, and Symmetric Splitting in Quillen Exact Categories

Torsion pairs in arbitrary Quillen exact categories (`TauCeti.ExactStructure C`), extending
`PaperLib.CategoryTheory.Localization.ObjectProperty.WeakTorsionPair` and bridging to
`PaperLib.CategoryTheory.Abelian.TorsionPair`.

## Main declarations

- `PaperLib.CategoryTheory.Exact.IsKernelCokernelPair`: `isPseudoKernel`, `isPseudoCokernel`,
  `isIso_g_of_f_eq_zero`, `isIso_f_of_g_eq_zero`, `isIso_g_iff`, `isIso_f_iff`,
  `splittingOfRetraction`, `nonempty_splitting_iff_isSplitMono_f`,
  `nonempty_splitting_iff_isSplitEpi_g`.
- `PaperLib.CategoryTheory.Exact.ExactStructure`: `isExtensionClosed_rightOrthogonal`,
  `isExtensionClosed_leftOrthogonal`, `isExtensionClosed_left_of_isWeakTorsionPair`,
  `isExtensionClosed_right_of_isWeakTorsionPair`, `IsCanonicalSequence`, `IsTorsionPair`,
  `torsionPairs`, `isTorsionPair_top_isZero`, `isTorsionPair_isZero_top`, `IsTorsionPair.op`,
  `IsTorsionPair.unop`, `IsTorsionPair.isWeakTorsionPair`, `torsionPairs_subset_weakTorsionPairs`,
  `IsTorsionPair.canonicalSequenceHom`, `IsTorsionPair.canonicalSequenceIso`,
  `IsTorsionPair.canonicalTorsionIso`, `IsTorsionPair.canonicalTorsionFreeIso`,
  `IsTorsionPair.nonempty_splitting_iff_mem_of_indecomposable`,
  `abelian_isTorsionPair_iff_isDicksonTorsionPair`.
- `PaperLib.CategoryTheory.ObjectProperty`: `IsTorsionPairIn`, `torsionPairsIn`,
  `torsionPairsIn_subset_weakTorsionPairsIn`, `isTorsionPairIn_top_iff`,
  `isTorsionPairIn_iff_fullSubcategory`, `torsionPairsInEquivExactTorsionPairs`,
  `IsTorsionPairIn.nonempty_splitting_of_symm`,
  `IsTorsionPairIn.indecomposable_mem_or_mem_of_symm`, and ambient specializations
  `PaperLib.CategoryTheory.Exact.ExactStructure.IsTorsionPair.isSerreClass_left_of_symm`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.IsTorsionPair.nonempty_splitting_of_symm`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.IsTorsionPair.indecomposable_mem_or_mem_of_symm`.
- Witnesses: `PaperLib.CategoryTheory.Exact.ExactStructure.isTorsionPair_abelian_int`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.not_isTorsionPair_abelian_int_symm`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.not_isTorsionPair_abelian_top_top`,
  `PaperLib.CategoryTheory.Exact.ModuleCat.zmodSixTwoTorsionClass`,
  `PaperLib.CategoryTheory.Exact.ModuleCat.zmodSixThreeTorsionClass`,
  `PaperLib.CategoryTheory.Exact.ModuleCat.isTorsionPair_zmodSix_two_three`,
  `PaperLib.CategoryTheory.Exact.ModuleCat.isTorsionPair_zmodSix_three_two`,
  `PaperLib.CategoryTheory.Exact.ModuleCat.nonempty_splitting_zmodSix_two_three`,
  `PaperLib.CategoryTheory.Exact.ModuleCat.zmodSixTwoTorsionClass_ne_threeTorsionClass`.
-/

public section

namespace PaperLib.CategoryTheory.Exact
open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject TauCeti
open PaperLib.CategoryTheory (IsPseudoKernel IsPseudoCokernel)
open PaperLib.CategoryTheory.ObjectProperty (IsWeakTorsionPair weakTorsionPairs
  rightOrthogonal_of_isPseudoKernel leftOrthogonal_of_isPseudoCokernel)
universe v u

/-! ### Kernel–Cokernel Pair Criteria -/

section KernelCokernelCriteria
variable {C : Type u} [Category.{v} C]
namespace IsKernelCokernelPair

section ZeroMorphisms
variable [HasZeroMorphisms C] {S : ShortComplex C} (h : TauCeti.IsKernelCokernelPair S)
include h
/-- The first arrow of a kernel–cokernel pair is a pseudo-kernel of the second. -/
theorem isPseudoKernel : IsPseudoKernel S.f S.g := .of_isLimit h.fIsKernel

/-- The second arrow of a kernel–cokernel pair is a pseudo-cokernel of the first. -/
theorem isPseudoCokernel : IsPseudoCokernel S.f S.g := .of_isColimit h.gIsCokernel

/-- In a kernel–cokernel pair, if `S.f = 0` then `S.g` is an isomorphism. -/
theorem isIso_g_of_f_eq_zero (hf : S.f = 0) : IsIso S.g := by
  have := h.epi_g
  exact ⟨⟨h.desc (𝟙 S.X₂) (by rw [hf, zero_comp]), h.g_desc _ _,
    (cancel_epi S.g).mp (by rw [← Category.assoc, h.g_desc, Category.id_comp, Category.comp_id])⟩⟩

/-- In a kernel–cokernel pair, if `S.g = 0` then `S.f` is an isomorphism. -/
theorem isIso_f_of_g_eq_zero (hg : S.g = 0) : IsIso S.f := by
  have := h.mono_f
  exact ⟨⟨h.lift (𝟙 S.X₂) (by rw [hg, comp_zero]),
    (cancel_mono S.f).mp (by rw [Category.assoc, h.lift_f, Category.comp_id, Category.id_comp]),
    h.lift_f _ _⟩⟩

/-- In a kernel–cokernel pair, `S.g` is an isomorphism iff `S.X₁` is a zero object. -/
theorem isIso_g_iff : IsIso S.g ↔ IsZero S.X₁ := by
  have := h.mono_f
  refine ⟨fun _ ↦ (IsZero.iff_id_eq_zero S.X₁).mpr ?_,
    fun h0 ↦ isIso_g_of_f_eq_zero h (h0.eq_of_src S.f 0)⟩
  have hf : S.f = 0 := (cancel_mono S.g).mp (by rw [S.zero, zero_comp])
  exact (cancel_mono S.f).mp (by rw [Category.id_comp, zero_comp, hf])

/-- In a kernel–cokernel pair, `S.f` is an isomorphism iff `S.X₃` is a zero object. -/
theorem isIso_f_iff : IsIso S.f ↔ IsZero S.X₃ := by
  have := h.epi_g
  refine ⟨fun _ ↦ (IsZero.iff_id_eq_zero S.X₃).mpr ?_,
    fun h0 ↦ isIso_f_of_g_eq_zero h (h0.eq_of_tgt S.g 0)⟩
  have hg : S.g = 0 := (cancel_epi S.f).mp (by rw [S.zero, comp_zero])
  exact (cancel_epi S.g).mp (by rw [Category.comp_id, comp_zero, hg])
end ZeroMorphisms

section PreadditiveSplitting
variable [Preadditive C] {S : ShortComplex C} (h : TauCeti.IsKernelCokernelPair S)
include h
/-- A kernel–cokernel pair whose inflation admits a retraction is split. -/
@[expose] noncomputable def splittingOfRetraction (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁) :
    S.Splitting where
  r := r; s := h.desc (𝟙 S.X₂ - r ≫ S.f) (by simp [reassoc_of% hr]); f_r := hr
  s_g := by
    have := h.epi_g
    rw [← cancel_epi S.g, ← Category.assoc, h.g_desc]; simp [Category.assoc]
  id := by rw [h.g_desc, add_sub_cancel]

@[simp] theorem splittingOfRetraction_r (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁) :
    (splittingOfRetraction h r hr).r = r := rfl

@[simp] theorem splittingOfRetraction_s (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁) :
    (splittingOfRetraction h r hr).s = h.desc (𝟙 S.X₂ - r ≫ S.f) (by simp [reassoc_of% hr]) := rfl

/-- A kernel–cokernel pair splits iff its first map is a split monomorphism. -/
theorem nonempty_splitting_iff_isSplitMono_f : Nonempty S.Splitting ↔ IsSplitMono S.f :=
  ⟨fun ⟨σ⟩ ↦ ⟨⟨σ.r, σ.f_r⟩⟩, fun ⟨⟨r, hr⟩⟩ ↦ ⟨splittingOfRetraction h r hr⟩⟩

/-- A kernel–cokernel pair splits iff its second map is a split epimorphism. -/
theorem nonempty_splitting_iff_isSplitEpi_g : Nonempty S.Splitting ↔ IsSplitEpi S.g :=
  ⟨fun ⟨σ⟩ ↦ ⟨⟨σ.s, σ.s_g⟩⟩, fun ⟨⟨s, hs⟩⟩ ↦ ⟨h.splittingOfSection s hs⟩⟩
end PreadditiveSplitting
end IsKernelCokernelPair
end KernelCokernelCriteria

/-! ### Torsion Pairs in Quillen Exact Categories -/

namespace ExactStructure

section ExactCategory
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- For any `D : ObjectProperty C`, `D.rightOrthogonal` is closed under `E`-extensions. -/
theorem isExtensionClosed_rightOrthogonal (E : TauCeti.ExactStructure C) (D : ObjectProperty C) :
    E.IsExtensionClosed D.rightOrthogonal where
  prop_X₂ hS h₁ h₃ :=
    rightOrthogonal_of_isPseudoKernel D
      (IsKernelCokernelPair.isPseudoKernel (E.isKernelCokernelPair _ hS)) h₁ h₃

/-- For any `D : ObjectProperty C`, `D.leftOrthogonal` is closed under `E`-extensions. -/
theorem isExtensionClosed_leftOrthogonal (E : TauCeti.ExactStructure C) (D : ObjectProperty C) :
    E.IsExtensionClosed D.leftOrthogonal where
  prop_X₂ hS h₁ h₃ :=
    leftOrthogonal_of_isPseudoCokernel D
      (IsKernelCokernelPair.isPseudoCokernel (E.isKernelCokernelPair _ hS)) h₁ h₃

/-- For any weak torsion pair `(T, F)`, `T` is closed under `E`-extensions. -/
theorem isExtensionClosed_left_of_isWeakTorsionPair (E : TauCeti.ExactStructure C)
    {T F : ObjectProperty C} (h : IsWeakTorsionPair T F) : E.IsExtensionClosed T :=
  h.leftOrthogonal_eq ▸ isExtensionClosed_leftOrthogonal E F

/-- For any weak torsion pair `(T, F)`, `F` is closed under `E`-extensions. -/
theorem isExtensionClosed_right_of_isWeakTorsionPair (E : TauCeti.ExactStructure C)
    {T F : ObjectProperty C} (h : IsWeakTorsionPair T F) : E.IsExtensionClosed F :=
  h.rightOrthogonal_eq ▸ isExtensionClosed_rightOrthogonal E T

/-- `S` is a **canonical sequence** of `X` for `(T, F)` in `E` if `S` is an `E`-conflation with
`S.X₂ = X`, `S.X₁ ∈ T`, and `S.X₃ ∈ F`. -/
@[expose] def IsCanonicalSequence (E : TauCeti.ExactStructure C) (T F : ObjectProperty C) (X : C)
    (S : ShortComplex C) : Prop := E.Conflation S ∧ S.X₂ = X ∧ T S.X₁ ∧ F S.X₃

lemma isCanonicalSequence_def (E : TauCeti.ExactStructure C) (T F : ObjectProperty C) (X : C)
    (S : ShortComplex C) :
    IsCanonicalSequence E T F X S = (E.Conflation S ∧ S.X₂ = X ∧ T S.X₁ ∧ F S.X₃) := rfl

@[grind =] lemma isCanonicalSequence_iff (E : TauCeti.ExactStructure C) (T F : ObjectProperty C)
    (X : C) (S : ShortComplex C) :
    IsCanonicalSequence E T F X S ↔ E.Conflation S ∧ S.X₂ = X ∧ T S.X₁ ∧ F S.X₃ := Iff.rfl

namespace IsCanonicalSequence
variable {E : TauCeti.ExactStructure C} {T F : ObjectProperty C} {X : C} {S : ShortComplex C}
lemma conflation (h : IsCanonicalSequence E T F X S) : E.Conflation S := h.1

lemma X₂_eq (h : IsCanonicalSequence E T F X S) : S.X₂ = X := h.2.1

lemma prop_X₁ (h : IsCanonicalSequence E T F X S) : T S.X₁ := h.2.2.1

lemma prop_X₃ (h : IsCanonicalSequence E T F X S) : F S.X₃ := h.2.2.2

lemma isKernelCokernelPair (h : IsCanonicalSequence E T F X S) : TauCeti.IsKernelCokernelPair S :=
  E.isKernelCokernelPair S h.1
end IsCanonicalSequence

/-- `(T, F)` is a **torsion pair** in `(C, E)` if `T, F` are closed under isomorphisms,
`Hom(X, Y) = 0` for `X ∈ T, Y ∈ F`, and every `X : C` admits a canonical sequence for `(T, F)`. -/
@[expose] def IsTorsionPair (E : TauCeti.ExactStructure C) (T F : ObjectProperty C) : Prop :=
  T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
    (∀ ⦃X Y : C⦄, T X → F Y → ∀ f : X ⟶ Y, f = 0) ∧
    ∀ X : C, ∃ S : ShortComplex C, IsCanonicalSequence E T F X S

lemma isTorsionPair_def (E : TauCeti.ExactStructure C) (T F : ObjectProperty C) :
    IsTorsionPair E T F = (T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
      (∀ ⦃X Y : C⦄, T X → F Y → ∀ f : X ⟶ Y, f = 0) ∧
      ∀ X : C, ∃ S : ShortComplex C, IsCanonicalSequence E T F X S) := rfl

@[grind =] lemma isTorsionPair_iff (E : TauCeti.ExactStructure C) (T F : ObjectProperty C) :
    IsTorsionPair E T F ↔ T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
      (∀ ⦃X Y : C⦄, T X → F Y → ∀ f : X ⟶ Y, f = 0) ∧
      ∀ X : C, ∃ S : ShortComplex C, IsCanonicalSequence E T F X S := Iff.rfl

/-- The set of all torsion pairs `(T, F)` in an exact category `(C, E)`. -/
@[expose] def torsionPairs (E : TauCeti.ExactStructure C) :
    Set (ObjectProperty C × ObjectProperty C) :=
  {p | IsTorsionPair E p.1 p.2}

lemma torsionPairs_def (E : TauCeti.ExactStructure C) :
    torsionPairs E = {p | IsTorsionPair E p.1 p.2} := rfl

@[simp, grind =] lemma mem_torsionPairs_iff (E : TauCeti.ExactStructure C)
    (p : ObjectProperty C × ObjectProperty C) : p ∈ torsionPairs E ↔ IsTorsionPair E p.1 p.2 :=
  Iff.rfl

/-- The extremal pair `(⊤, IsZero)` is a torsion pair in every exact structure `E`. -/
theorem isTorsionPair_top_isZero (E : TauCeti.ExactStructure C) :
    IsTorsionPair E (⊤ : ObjectProperty C) (IsZero (C := C)) :=
  ⟨inferInstance, inferInstance, fun _ _ _ hY f ↦ hY.eq_of_tgt f 0, fun X ↦
    ⟨ShortComplex.mk (𝟙 X) (0 : X ⟶ (0 : C)) (by simp),
      E.conflation_id_zero X, rfl, trivial, isZero_zero C⟩⟩

/-- The extremal pair `(IsZero, ⊤)` is a torsion pair in every exact structure `E`. -/
theorem isTorsionPair_isZero_top (E : TauCeti.ExactStructure C) :
    IsTorsionPair E (IsZero (C := C)) (⊤ : ObjectProperty C) :=
  ⟨inferInstance, inferInstance, fun _ _ hX _ f ↦ hX.eq_of_src f 0, fun X ↦
    ⟨ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) (by simp),
      E.conflation_zero_id X, rfl, isZero_zero C, trivial⟩⟩

namespace IsTorsionPair
variable {E : TauCeti.ExactStructure C} {T F : ObjectProperty C}

/-- Construct `IsTorsionPair E T F` from explicit conflations decomposing every object. -/
theorem of_exists_conflation [T.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms]
    (hom_zero : ∀ ⦃X Y : C⦄, T X → F Y → ∀ f : X ⟶ Y, f = 0)
    (decomp : ∀ X : C, ∃ (tX fX : C) (i : tX ⟶ X) (p : X ⟶ fX) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ T tX ∧ F fX) : IsTorsionPair E T F :=
  ⟨inferInstance, inferInstance, hom_zero, fun X ↦
    let ⟨_, _, i, p, w, hS, hT, hF⟩ := decomp X; ⟨ShortComplex.mk i p w, hS, rfl, hT, hF⟩⟩

section
variable (h : IsTorsionPair E T F)
include h
lemma isClosedUnderIsomorphisms_left : T.IsClosedUnderIsomorphisms := h.1

lemma isClosedUnderIsomorphisms_right : F.IsClosedUnderIsomorphisms := h.2.1

lemma hom_eq_zero {X Y : C} (f : X ⟶ Y) (hX : T X) (hY : F Y) : f = 0 := h.2.2.1 hX hY f

lemma exists_canonicalSequence (X : C) : ∃ S : ShortComplex C, IsCanonicalSequence E T F X S :=
  h.2.2.2 X

/-- Opposite duality: `(F.op, T.op)` is a torsion pair in `E.op`. -/
theorem op : IsTorsionPair E.op F.op T.op := by
  have := h.isClosedUnderIsomorphisms_left; have := h.isClosedUnderIsomorphisms_right
  refine ⟨inferInstance, inferInstance,
    fun _ _ hFX hTY f ↦ Quiver.Hom.unop_inj (h.hom_eq_zero f.unop hTY hFX), fun X ↦ ?_⟩
  obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_canonicalSequence X.unop
  exact ⟨S.op, (E.op_conflation_op_iff S).mpr hS, congrArg Opposite.op hX₂, hF₃, hT₁⟩

/-- For every torsion pair `(T, F)` in `(C, E)`, `T.rightOrthogonal = F`. -/
theorem rightOrthogonal_eq : T.rightOrthogonal = F := by
  have := h.isClosedUnderIsomorphisms_right; ext Y; rw [ObjectProperty.rightOrthogonal_iff]
  refine ⟨fun hY ↦ ?_, fun hFY _ f hTX ↦ h.hom_eq_zero f hTX hFY⟩
  obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_canonicalSequence Y
  have hSf : S.f = 0 := by subst hX₂; exact hY S.f hT₁
  have : IsIso S.g := IsKernelCokernelPair.isIso_g_of_f_eq_zero (E.isKernelCokernelPair S hS) hSf
  exact hX₂ ▸ F.prop_of_iso (asIso S.g).symm hF₃

/-- For every torsion pair `(T, F)` in `(C, E)`, `F.leftOrthogonal = T`. -/
theorem leftOrthogonal_eq : F.leftOrthogonal = T := by
  have := h.isClosedUnderIsomorphisms_left; ext X; rw [ObjectProperty.leftOrthogonal_iff]
  refine ⟨fun hX ↦ ?_, fun hTX _ f hFY ↦ h.hom_eq_zero f hTX hFY⟩
  obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_canonicalSequence X
  have hSg : S.g = 0 := by subst hX₂; exact hX S.g hF₃
  have : IsIso S.f := IsKernelCokernelPair.isIso_f_of_g_eq_zero (E.isKernelCokernelPair S hS) hSg
  exact hX₂ ▸ T.prop_of_iso (asIso S.f) hT₁

/-- Every torsion pair in an exact category `(C, E)` is a weak torsion pair. -/
theorem isWeakTorsionPair : IsWeakTorsionPair T F :=
  ⟨h.rightOrthogonal_eq, h.leftOrthogonal_eq⟩

/-- `T` is closed under `E`-extensions. -/
theorem isExtensionClosed_left : E.IsExtensionClosed T :=
  isExtensionClosed_left_of_isWeakTorsionPair E h.isWeakTorsionPair

/-- `F` is closed under `E`-extensions. -/
theorem isExtensionClosed_right : E.IsExtensionClosed F :=
  isExtensionClosed_right_of_isWeakTorsionPair E h.isWeakTorsionPair

/-- `T` is closed under quotients. -/
theorem isClosedUnderQuotients_left : T.IsClosedUnderQuotients :=
  h.isWeakTorsionPair.isClosedUnderQuotients_left

/-- `F` is closed under subobjects. -/
theorem isClosedUnderSubobjects_right : F.IsClosedUnderSubobjects :=
  h.isWeakTorsionPair.isClosedUnderSubobjects_right

/-- `T` is stable under retracts. -/
theorem isStableUnderRetracts_left : T.IsStableUnderRetracts :=
  h.isWeakTorsionPair.isStableUnderRetracts_left

/-- `F` is stable under retracts. -/
theorem isStableUnderRetracts_right : F.IsStableUnderRetracts :=
  h.isWeakTorsionPair.isStableUnderRetracts_right

/-- The intersection `T ⊓ F` equals `Limits.IsZero`. -/
theorem inf_eq_isZero : T ⊓ F = IsZero (C := C) := h.isWeakTorsionPair.inf_eq_isZero

/-- In a canonical sequence `S` of `X`, `T X` holds iff `S.f` is an isomorphism. -/
theorem mem_left_iff_isIso_f {X : C} {S : ShortComplex C} (hS : IsCanonicalSequence E T F X S) :
    T X ↔ IsIso S.f := by
  have := h.isClosedUnderIsomorphisms_left; rcases hS with ⟨hconf, rfl, hT₁, hF₃⟩
  exact ⟨fun hTX ↦ IsKernelCokernelPair.isIso_f_of_g_eq_zero (E.isKernelCokernelPair S hconf)
    (h.hom_eq_zero S.g hTX hF₃), fun _ ↦ T.prop_of_iso (asIso S.f) hT₁⟩

/-- In a canonical sequence `S` of `X`, `F X` holds iff `S.g` is an isomorphism. -/
theorem mem_right_iff_isIso_g {X : C} {S : ShortComplex C} (hS : IsCanonicalSequence E T F X S) :
    F X ↔ IsIso S.g := by
  have := h.isClosedUnderIsomorphisms_right; rcases hS with ⟨hconf, rfl, hT₁, hF₃⟩
  exact ⟨fun hFX ↦ IsKernelCokernelPair.isIso_g_of_f_eq_zero (E.isKernelCokernelPair S hconf)
    (h.hom_eq_zero S.f hT₁ hFX), fun _ ↦ F.prop_of_iso (asIso S.g).symm hF₃⟩

/-- In a canonical sequence `S` of `X`, `T X` holds iff `S.X₃` is zero. -/
theorem mem_left_iff_isZero_X₃ {X : C} {S : ShortComplex C} (hS : IsCanonicalSequence E T F X S) :
    T X ↔ IsZero S.X₃ :=
  (h.mem_left_iff_isIso_f hS).trans (IsKernelCokernelPair.isIso_f_iff hS.isKernelCokernelPair)

/-- In a canonical sequence `S` of `X`, `F X` holds iff `S.X₁` is zero. -/
theorem mem_right_iff_isZero_X₁ {X : C} {S : ShortComplex C} (hS : IsCanonicalSequence E T F X S) :
    F X ↔ IsZero S.X₁ :=
  (h.mem_right_iff_isIso_g hS).trans (IsKernelCokernelPair.isIso_g_iff hS.isKernelCokernelPair)

/-! #### Functoriality and Uniqueness of Canonical Sequences -/

section CanonicalHom
variable {S₁ S₂ : ShortComplex C} (h₁ : E.Conflation S₁) (h₂ : E.Conflation S₂)
  (hT₁ : T S₁.X₁) (hF₂ : F S₂.X₃)
/-- Given `E`-conflations `S₁, S₂` with `S₁.X₁ ∈ T` and `S₂.X₃ ∈ F`, any `u : S₁.X₂ ⟶ S₂.X₂`
induces a unique morphism `S₁ ⟶ S₂` with middle component `u`. -/
@[expose] noncomputable def canonicalSequenceHom (u : S₁.X₂ ⟶ S₂.X₂) : S₁ ⟶ S₂ where
  τ₁ := (E.isKernelCokernelPair S₂ h₂).lift (S₁.f ≫ u)
    (by rw [Category.assoc]; exact h.hom_eq_zero _ hT₁ hF₂)
  τ₂ := u
  τ₃ := (E.isKernelCokernelPair S₁ h₁).desc (u ≫ S₂.g)
    (by rw [← Category.assoc]; exact h.hom_eq_zero _ hT₁ hF₂)
  comm₁₂ := (E.isKernelCokernelPair S₂ h₂).lift_f _ _
  comm₂₃ := ((E.isKernelCokernelPair S₁ h₁).g_desc _ _).symm

@[simp, grind =] lemma canonicalSequenceHom_τ₂ (u : S₁.X₂ ⟶ S₂.X₂) :
    (h.canonicalSequenceHom h₁ h₂ hT₁ hF₂ u).τ₂ = u := rfl

/-- Any `φ : S₁ ⟶ S₂` with `φ.τ₂ = u` equals `h.canonicalSequenceHom h₁ h₂ hT₁ hF₂ u`. -/
theorem canonicalSequenceHom_unique (u : S₁.X₂ ⟶ S₂.X₂) {φ : S₁ ⟶ S₂} (hφ : φ.τ₂ = u) :
    φ = h.canonicalSequenceHom h₁ h₂ hT₁ hF₂ u := by
  have := (E.isKernelCokernelPair S₂ h₂).mono_f; have := (E.isKernelCokernelPair S₁ h₁).epi_g
  refine ShortComplex.hom_ext _ _ ?_ hφ ?_
  · exact (cancel_mono S₂.f).mp (by
      rw [φ.comm₁₂, hφ, (h.canonicalSequenceHom h₁ h₂ hT₁ hF₂ u).comm₁₂, canonicalSequenceHom_τ₂])
  · exact (cancel_epi S₁.g).mp (by
      rw [← φ.comm₂₃, hφ, ← (h.canonicalSequenceHom h₁ h₂ hT₁ hF₂ u).comm₂₃,
        canonicalSequenceHom_τ₂])
end CanonicalHom

@[simp] theorem canonicalSequenceHom_id {S : ShortComplex C} (hS : E.Conflation S) (hT : T S.X₁)
    (hF : F S.X₃) : h.canonicalSequenceHom hS hS hT hF (𝟙 S.X₂) = 𝟙 S :=
  (h.canonicalSequenceHom_unique hS hS hT hF (𝟙 S.X₂) rfl).symm

theorem canonicalSequenceHom_comp {S₁ S₂ S₃ : ShortComplex C} (h₁ : E.Conflation S₁)
    (h₂ : E.Conflation S₂) (h₃ : E.Conflation S₃) (hT₁ : T S₁.X₁) (hT₂ : T S₂.X₁) (hF₂ : F S₂.X₃)
    (hF₃ : F S₃.X₃) (u : S₁.X₂ ⟶ S₂.X₂) (v : S₂.X₂ ⟶ S₃.X₂) :
    h.canonicalSequenceHom h₁ h₂ hT₁ hF₂ u ≫ h.canonicalSequenceHom h₂ h₃ hT₂ hF₃ v =
      h.canonicalSequenceHom h₁ h₃ hT₁ hF₃ (u ≫ v) :=
  h.canonicalSequenceHom_unique h₁ h₃ hT₁ hF₃ (u ≫ v) rfl

section CanonicalIso
variable {X : C} {S₁ S₂ : ShortComplex C}
  (h₁ : IsCanonicalSequence E T F X S₁) (h₂ : IsCanonicalSequence E T F X S₂)
/-- **Uniqueness of canonical sequences in arbitrary Quillen exact categories**: any two canonical
sequences `S₁, S₂` of `X` admit a unique isomorphism `S₁ ≅ S₂` fixing `X`. -/
@[expose] noncomputable def canonicalSequenceIso : S₁ ≅ S₂ where
  hom := h.canonicalSequenceHom h₁.1 h₂.1 h₁.2.2.1 h₂.2.2.2 (eqToHom (h₁.X₂_eq.trans h₂.X₂_eq.symm))
  inv := h.canonicalSequenceHom h₂.1 h₁.1 h₂.2.2.1 h₁.2.2.2 (eqToHom (h₂.X₂_eq.trans h₁.X₂_eq.symm))
  hom_inv_id := by
    rw [h.canonicalSequenceHom_comp h₁.1 h₂.1 h₁.1 h₁.2.2.1 h₂.2.2.1 h₂.2.2.2 h₁.2.2.2,
      eqToHom_trans, eqToHom_refl, h.canonicalSequenceHom_id]
  inv_hom_id := by
    rw [h.canonicalSequenceHom_comp h₂.1 h₁.1 h₂.1 h₂.2.2.1 h₁.2.2.1 h₁.2.2.2 h₂.2.2.2,
      eqToHom_trans, eqToHom_refl, h.canonicalSequenceHom_id]

@[simp, grind =] lemma canonicalSequenceIso_hom_τ₂ :
    (h.canonicalSequenceIso h₁ h₂).hom.τ₂ = eqToHom (h₁.X₂_eq.trans h₂.X₂_eq.symm) := rfl

@[simp, grind =] lemma canonicalSequenceIso_inv_τ₂ :
    (h.canonicalSequenceIso h₁ h₂).inv.τ₂ = eqToHom (h₂.X₂_eq.trans h₁.X₂_eq.symm) := rfl

/-- Any `φ : S₁ ≅ S₂` fixing `X` equals `h.canonicalSequenceIso h₁ h₂`. -/
theorem canonicalSequenceIso_unique {φ : S₁ ≅ S₂}
    (hφ : φ.hom.τ₂ = eqToHom (h₁.X₂_eq.trans h₂.X₂_eq.symm)) :
    φ = h.canonicalSequenceIso h₁ h₂ :=
  Iso.ext (h.canonicalSequenceHom_unique h₁.1 h₂.1 h₁.2.2.1 h₂.2.2.2 _ hφ)

/-- Canonical isomorphism `S₁.X₁ ≅ S₂.X₁` between torsion terms of two canonical sequences. -/
@[expose] noncomputable def canonicalTorsionIso : S₁.X₁ ≅ S₂.X₁ :=
  ShortComplex.π₁.mapIso (h.canonicalSequenceIso h₁ h₂)

/-- Canonical isomorphism `S₁.X₃ ≅ S₂.X₃` between torsion-free terms of canonical sequences. -/
@[expose] noncomputable def canonicalTorsionFreeIso : S₁.X₃ ≅ S₂.X₃ :=
  ShortComplex.π₃.mapIso (h.canonicalSequenceIso h₁ h₂)

lemma canonicalTorsionIso_hom_comp : (h.canonicalTorsionIso h₁ h₂).hom ≫ S₂.f =
    S₁.f ≫ eqToHom (h₁.X₂_eq.trans h₂.X₂_eq.symm) := (h.canonicalSequenceIso h₁ h₂).hom.comm₁₂

lemma comp_canonicalTorsionFreeIso_hom : S₁.g ≫ (h.canonicalTorsionFreeIso h₁ h₂).hom =
    eqToHom (h₁.X₂_eq.trans h₂.X₂_eq.symm) ≫ S₂.g := (h.canonicalSequenceIso h₁ h₂).hom.comm₂₃.symm
end CanonicalIso

/-! #### Splitting Criteria and Indecomposable Dichotomy -/

/-- If `X ∈ T`, any canonical sequence of `X` splits. -/
theorem nonempty_splitting_of_mem_left {X : C} {S : ShortComplex C}
    (hS : IsCanonicalSequence E T F X S) (hTX : T X) : Nonempty S.Splitting :=
  ⟨.ofIsIsoOfIsZero S ((h.mem_left_iff_isIso_f hS).mp hTX) ((h.mem_left_iff_isZero_X₃ hS).mp hTX)⟩

/-- If `X ∈ F`, any canonical sequence of `X` splits. -/
theorem nonempty_splitting_of_mem_right {X : C} {S : ShortComplex C}
    (hS : IsCanonicalSequence E T F X S) (hFX : F X) : Nonempty S.Splitting :=
  ⟨.ofIsZeroOfIsIso S ((h.mem_right_iff_isZero_X₁ hS).mp hFX) ((h.mem_right_iff_isIso_g hS).mp hFX)⟩

/-- **Indecomposable splitting criterion**: the canonical sequence `S` of an indecomposable object
`X` splits iff `X ∈ T` or `X ∈ F`. -/
theorem nonempty_splitting_iff_mem_of_indecomposable {X : C} {S : ShortComplex C}
    (hS : IsCanonicalSequence E T F X S) (hInd : Indecomposable X) :
    Nonempty S.Splitting ↔ T X ∨ F X := by
  refine ⟨fun ⟨σ⟩ ↦ ?_, fun hMem ↦ hMem.elim
    (h.nonempty_splitting_of_mem_left hS) (h.nonempty_splitting_of_mem_right hS)⟩
  rcases hInd.2 S.X₁ S.X₃ ((eqToIso hS.X₂_eq.symm).trans σ.isoBinaryBiproduct) with h0 | h0
  · exact Or.inr ((h.mem_right_iff_isZero_X₁ hS).mpr h0)
  · exact Or.inl ((h.mem_left_iff_isZero_X₃ hS).mpr h0)

/-- Split-monomorphism form of the indecomposable splitting criterion. -/
theorem isSplitMono_f_iff_mem_of_indecomposable {X : C} {S : ShortComplex C}
    (hS : IsCanonicalSequence E T F X S) (hInd : Indecomposable X) :
    IsSplitMono S.f ↔ T X ∨ F X :=
  (IsKernelCokernelPair.nonempty_splitting_iff_isSplitMono_f hS.isKernelCokernelPair).symm.trans
    (h.nonempty_splitting_iff_mem_of_indecomposable hS hInd)

/-- Split-epimorphism form of the indecomposable splitting criterion. -/
theorem isSplitEpi_g_iff_mem_of_indecomposable {X : C} {S : ShortComplex C}
    (hS : IsCanonicalSequence E T F X S) (hInd : Indecomposable X) :
    IsSplitEpi S.g ↔ T X ∨ F X :=
  (IsKernelCokernelPair.nonempty_splitting_iff_isSplitEpi_g hS.isKernelCokernelPair).symm.trans
    (h.nonempty_splitting_iff_mem_of_indecomposable hS hInd)
end

/-- Un-opposite duality: if `(T, F)` is a torsion pair in `E.op`, then `(F.unop, T.unop)` is a
torsion pair in `E`. -/
theorem unop {T F : ObjectProperty Cᵒᵖ} (h : IsTorsionPair E.op T F) :
    IsTorsionPair E F.unop T.unop := by
  have := h.isClosedUnderIsomorphisms_left; have := h.isClosedUnderIsomorphisms_right
  refine ⟨inferInstance, inferInstance,
    fun _ _ hFX hTY f ↦ Quiver.Hom.op_inj (h.hom_eq_zero f.op hTY hFX), fun X ↦ ?_⟩
  obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_canonicalSequence (.op X)
  exact ⟨S.unop, (E.op_conflation S).mp hS, congrArg Opposite.unop hX₂, hF₃, hT₁⟩
end IsTorsionPair

/-- In any exact category `(C, E)`, `torsionPairs E ⊆ weakTorsionPairs C`. -/
theorem torsionPairs_subset_weakTorsionPairs (E : TauCeti.ExactStructure C) :
    torsionPairs E ⊆ weakTorsionPairs C := fun _ hp ↦ hp.isWeakTorsionPair
end ExactCategory

section AbelianBridge
variable {C : Type u} [Category.{v} C] [Abelian C]
/-- In an abelian category `C`, torsion pairs of `TauCeti.ExactStructure.abelian C` coincide with
Dickson torsion pairs (`Abelian.IsDicksonTorsionPair`). -/
theorem abelian_isTorsionPair_iff_isDicksonTorsionPair (T F : ObjectProperty C) :
    IsTorsionPair (TauCeti.ExactStructure.abelian C) T F ↔ Abelian.IsDicksonTorsionPair T F := by
  rw [isTorsionPair_iff, Abelian.isDicksonTorsionPair_iff]
  refine ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, fun _ _ φ hX hY ↦ h₃ hX hY φ, fun X ↦ ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, fun _ _ hX hY φ ↦ h₃ φ hX hY, fun X ↦ ?_⟩⟩
  · obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h₄ X
    exact ⟨S, hX₂, (TauCeti.ExactStructure.abelian_conflation S).mp hS, hT₁, hF₃⟩
  · obtain ⟨S, hX₂, hS, hT₁, hF₃⟩ := h₄ X
    exact ⟨S, (TauCeti.ExactStructure.abelian_conflation S).mpr hS, hX₂, hT₁, hF₃⟩
end AbelianBridge
end ExactStructure
end PaperLib.CategoryTheory.Exact

/-! ### Subcategory Torsion Pairs and Symmetric Splitting Theorem -/

namespace PaperLib.CategoryTheory.ObjectProperty
open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject
open _root_.CategoryTheory.ObjectProperty
open PaperLib.CategoryTheory.Exact
universe v u

section IsoClosureHelper
variable {C : Type u} [Category.{v} C]
private lemma isClosedUnderIsomorphisms_of_le_inverseImage_ι {X P : ObjectProperty C}
    [X.IsClosedUnderIsomorphisms] (hPX : P ≤ X)
    (hInv : (P.inverseImage X.ι).IsClosedUnderIsomorphisms) : P.IsClosedUnderIsomorphisms where
  of_iso {A B} e hPA :=
    @_root_.CategoryTheory.ObjectProperty.prop_of_iso _ _ (P.inverseImage X.ι) hInv ⟨A, hPX A hPA⟩
      ⟨B, X.prop_of_iso e (hPX A hPA)⟩ (X.fullyFaithfulι.preimageIso e) hPA
end IsoClosureHelper

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `(T, F)` is a **torsion pair inside `X`** if `T ≤ X`, `F ≤ X`, `T, F` are closed under
isomorphisms, `Hom(A, B) = 0` for `A ∈ T, B ∈ F`, and every `M ∈ X` fits into a short exact
sequence `0 ⟶ S.X₁ ⟶ M ⟶ S.X₃ ⟶ 0` with `S.X₁ ∈ T` and `S.X₃ ∈ F`. -/
@[expose] def IsTorsionPairIn (X T F : ObjectProperty C) : Prop :=
  T ≤ X ∧ F ≤ X ∧ T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
    (∀ ⦃A B : C⦄, T A → F B → ∀ f : A ⟶ B, f = 0) ∧
    ∀ M : C, X M → ∃ S : ShortComplex C, S.ShortExact ∧ S.X₂ = M ∧ T S.X₁ ∧ F S.X₃

lemma isTorsionPairIn_def (X T F : ObjectProperty C) : IsTorsionPairIn X T F =
    (T ≤ X ∧ F ≤ X ∧ T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
      (∀ ⦃A B : C⦄, T A → F B → ∀ f : A ⟶ B, f = 0) ∧
      ∀ M : C, X M → ∃ S : ShortComplex C, S.ShortExact ∧ S.X₂ = M ∧ T S.X₁ ∧ F S.X₃) := rfl

@[grind =] lemma isTorsionPairIn_iff (X T F : ObjectProperty C) : IsTorsionPairIn X T F ↔
    T ≤ X ∧ F ≤ X ∧ T.IsClosedUnderIsomorphisms ∧ F.IsClosedUnderIsomorphisms ∧
      (∀ ⦃A B : C⦄, T A → F B → ∀ f : A ⟶ B, f = 0) ∧
      ∀ M : C, X M → ∃ S : ShortComplex C, S.ShortExact ∧ S.X₂ = M ∧ T S.X₁ ∧ F S.X₃ := Iff.rfl

/-- The set of torsion pairs `(T, F)` inside `X`. -/
@[expose] def torsionPairsIn (X : ObjectProperty C) : Set (ObjectProperty C × ObjectProperty C) :=
  {p | IsTorsionPairIn X p.1 p.2}

lemma torsionPairsIn_def (X : ObjectProperty C) :
    torsionPairsIn X = {p | IsTorsionPairIn X p.1 p.2} := rfl

@[simp, grind =] lemma mem_torsionPairsIn_iff (X : ObjectProperty C)
    (p : ObjectProperty C × ObjectProperty C) : p ∈ torsionPairsIn X ↔ IsTorsionPairIn X p.1 p.2 :=
  Iff.rfl

namespace IsTorsionPairIn
section
variable {X T F : ObjectProperty C} (h : IsTorsionPairIn X T F)
include h
lemma left_le : T ≤ X := h.1

lemma right_le : F ≤ X := h.2.1

lemma isClosedUnderIsomorphisms_left : T.IsClosedUnderIsomorphisms := h.2.2.1

lemma isClosedUnderIsomorphisms_right : F.IsClosedUnderIsomorphisms := h.2.2.2.1

lemma hom_eq_zero {A B : C} (f : A ⟶ B) (hA : T A) (hB : F B) : f = 0 := h.2.2.2.2.1 hA hB f

lemma exists_shortExact {M : C} (hM : X M) :
    ∃ S : ShortComplex C, S.ShortExact ∧ S.X₂ = M ∧ T S.X₁ ∧ F S.X₃ := h.2.2.2.2.2 M hM

/-- Every torsion pair `(T, F)` inside an arbitrary subcategory `X` is a weak torsion pair in `X`
(no extension closure or isomorphism closure hypothesis on `X` is required). -/
theorem isWeakTorsionPairIn : IsWeakTorsionPairIn X T F := by
  have := h.isClosedUnderIsomorphisms_left; have := h.isClosedUnderIsomorphisms_right
  refine ⟨h.left_le, h.right_le, ?_, ?_⟩
  · ext B; rw [rightOrthogonalIn_iff, rightOrthogonal_iff]
    refine ⟨fun ⟨hB, hXB⟩ ↦ ?_, fun hFB ↦ ⟨fun _ f hTA ↦ h.hom_eq_zero f hTA hFB, h.right_le B hFB⟩⟩
    obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_shortExact hXB
    have hSf : S.f = 0 := by subst hX₂; exact hB S.f hT₁
    have : IsIso S.g := hS.isIso_g_of_f_eq_zero hSf
    exact hX₂ ▸ F.prop_of_iso (asIso S.g).symm hF₃
  · ext A; rw [leftOrthogonalIn_iff, leftOrthogonal_iff]
    refine ⟨fun ⟨hA, hXA⟩ ↦ ?_, fun hTA ↦ ⟨fun _ f hFB ↦ h.hom_eq_zero f hTA hFB, h.left_le A hTA⟩⟩
    obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_shortExact hXA
    have hSg : S.g = 0 := by subst hX₂; exact hA S.g hF₃
    have : IsIso S.f := hS.isIso_f_of_g_eq_zero hSg
    exact hX₂ ▸ T.prop_of_iso (asIso S.f) hT₁
end
end IsTorsionPairIn

/-- For any `X : ObjectProperty C`, `torsionPairsIn X ⊆ weakTorsionPairsIn X`. -/
theorem torsionPairsIn_subset_weakTorsionPairsIn (X : ObjectProperty C) :
    torsionPairsIn X ⊆ weakTorsionPairsIn X := fun _ hp ↦ hp.isWeakTorsionPairIn

/-- A torsion pair inside `⊤` coincides with a torsion pair in `TauCeti.ExactStructure.abelian C`.
-/
theorem isTorsionPairIn_top_iff (T F : ObjectProperty C) :
    IsTorsionPairIn ⊤ T F ↔
      ExactStructure.IsTorsionPair (TauCeti.ExactStructure.abelian C) T F := by
  simp only [isTorsionPairIn_iff, ExactStructure.isTorsionPair_iff,
    ExactStructure.isCanonicalSequence_iff, TauCeti.ExactStructure.abelian_conflation,
    le_top, Pi.top_apply, Prop.top_eq_true, true_and, forall_const]

/-- A torsion pair inside `⊤` coincides with an `Abelian.IsDicksonTorsionPair`. -/
theorem isTorsionPairIn_top_iff_isDicksonTorsionPair (T F : ObjectProperty C) :
    IsTorsionPairIn ⊤ T F ↔ Abelian.IsDicksonTorsionPair T F :=
  (isTorsionPairIn_top_iff T F).trans
    (ExactStructure.abelian_isTorsionPair_iff_isDicksonTorsionPair T F)

@[simp] theorem torsionPairsIn_top :
    torsionPairsIn (⊤ : ObjectProperty C) =
      ExactStructure.torsionPairs (TauCeti.ExactStructure.abelian C) := by
  ext p; exact isTorsionPairIn_top_iff p.1 p.2

section FullSubcategoryEquiv
variable (X : ObjectProperty C) [X.ContainsZero] [X.IsClosedUnderBinaryProducts]
  (hX : (TauCeti.ExactStructure.abelian C).IsExtensionClosed X)

private lemma liftShortComplex_conflation {M : X.FullSubcategory} {S : ShortComplex C}
    (hS : S.ShortExact) (hX₂ : S.X₂ = M.obj) (h₁ : X S.X₁) (h₃ : X S.X₃) :
    ∃ S' : ShortComplex X.FullSubcategory,
      ((TauCeti.ExactStructure.abelian C).fullSubcategory X hX).Conflation S' ∧
        S'.X₂ = M ∧ S'.X₁.obj = S.X₁ ∧ S'.X₃.obj = S.X₃ := by
  let f' : (⟨S.X₁, h₁⟩ : X.FullSubcategory) ⟶ M := homMk (S.f ≫ eqToHom hX₂)
  let g' : M ⟶ (⟨S.X₃, h₃⟩ : X.FullSubcategory) := homMk (eqToHom hX₂.symm ≫ S.g)
  have hw : f' ≫ g' = 0 := hom_ext _ (by
    change (S.f ≫ eqToHom hX₂) ≫ (eqToHom hX₂.symm ≫ S.g) = 0
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, S.zero])
  let S' := ShortComplex.mk f' g' hw
  have e : S ≅ S'.map X.ι := ShortComplex.isoMk (Iso.refl S.X₁) (eqToIso hX₂) (Iso.refl S.X₃)
    (by simp [S', f']) (by simp [S', g'])
  exact ⟨S', ((TauCeti.ExactStructure.abelian C).fullSubcategory_conflation_iff hX S').mpr
    ((TauCeti.ExactStructure.abelian_conflation _).mpr (ShortComplex.shortExact_of_iso e hS)),
    rfl, rfl, rfl⟩

/-- Characterization of `IsTorsionPairIn X T F` via the induced exact structure on
`X.FullSubcategory`. -/
theorem isTorsionPairIn_iff_fullSubcategory (T F : ObjectProperty C) :
    IsTorsionPairIn X T F ↔ T ≤ X ∧ F ≤ X ∧
      ExactStructure.IsTorsionPair ((TauCeti.ExactStructure.abelian C).fullSubcategory X hX)
        (T.inverseImage X.ι) (F.inverseImage X.ι) := by
  have := hX.isClosedUnderIsomorphisms
  refine ⟨fun h ↦ ⟨h.left_le, h.right_le, ?_⟩, fun ⟨hT, hF, hQ⟩ ↦ ⟨hT, hF, ?_, ?_, ?_, ?_⟩⟩
  · have := h.isClosedUnderIsomorphisms_left; have := h.isClosedUnderIsomorphisms_right
    refine ⟨inferInstance, inferInstance, fun _ _ hTA hFB f ↦
      hom_ext _ (h.hom_eq_zero f.hom hTA hFB), fun M ↦ ?_⟩
    obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := h.exists_shortExact M.property
    obtain ⟨S', hS', hM, h₁, h₃⟩ :=
      liftShortComplex_conflation X hX hS hX₂ (h.left_le _ hT₁) (h.right_le _ hF₃)
    exact ⟨S', hS', hM, by simpa [h₁] using hT₁, by simpa [h₃] using hF₃⟩
  · exact isClosedUnderIsomorphisms_of_le_inverseImage_ι hT hQ.isClosedUnderIsomorphisms_left
  · exact isClosedUnderIsomorphisms_of_le_inverseImage_ι hF hQ.isClosedUnderIsomorphisms_right
  · intro A B hTA hFB f
    exact congrArg InducedCategory.Hom.hom
      (hQ.hom_eq_zero (X := ⟨A, hT A hTA⟩) (Y := ⟨B, hF B hFB⟩) (homMk f) hTA hFB)
  · intro M hXM
    obtain ⟨S, hS, hX₂, hT₁, hF₃⟩ := hQ.exists_canonicalSequence ⟨M, hXM⟩
    exact ⟨S.map X.ι, (TauCeti.ExactStructure.abelian_conflation _).mp
      (((TauCeti.ExactStructure.abelian C).fullSubcategory_conflation_iff hX S).mp hS),
      congrArg FullSubcategory.obj hX₂, hT₁, hF₃⟩

/-- Canonical bijection
`torsionPairsIn X ≃ ExactStructure.torsionPairs ((abelian C).fullSubcategory X hX)`. -/
@[expose] noncomputable def torsionPairsInEquivExactTorsionPairs :
    torsionPairsIn X ≃
      ExactStructure.torsionPairs ((TauCeti.ExactStructure.abelian C).fullSubcategory X hX) where
  toFun p := ⟨(p.1.1.inverseImage X.ι, p.1.2.inverseImage X.ι),
    ((isTorsionPairIn_iff_fullSubcategory X hX p.1.1 p.1.2).mp p.2).2.2⟩
  invFun q := ⟨(q.1.1.strictMap X.ι, q.1.2.strictMap X.ι), by
    rw [mem_torsionPairsIn_iff, isTorsionPairIn_iff_fullSubcategory X hX,
      inverseImage_ι_strictMap_ι, inverseImage_ι_strictMap_ι]
    exact ⟨strictMap_ι_le q.1.1, strictMap_ι_le q.1.2, q.2⟩⟩
  left_inv p := Subtype.ext (Prod.ext
    (strictMap_ι_inverseImage_ι p.2.left_le) (strictMap_ι_inverseImage_ι p.2.right_le))
  right_inv q := Subtype.ext (Prod.ext
    (inverseImage_ι_strictMap_ι q.1.1) (inverseImage_ι_strictMap_ι q.1.2))

@[simp, grind =] lemma torsionPairsInEquivExactTorsionPairs_apply_coe (p : torsionPairsIn X) :
    ((torsionPairsInEquivExactTorsionPairs X hX p) :
      ObjectProperty X.FullSubcategory × ObjectProperty X.FullSubcategory) =
      (p.1.1.inverseImage X.ι, p.1.2.inverseImage X.ι) := rfl

@[simp, grind =] lemma torsionPairsInEquivExactTorsionPairs_symm_apply_coe
    (q : ExactStructure.torsionPairs ((TauCeti.ExactStructure.abelian C).fullSubcategory X hX)) :
    (((torsionPairsInEquivExactTorsionPairs X hX).symm q) :
      ObjectProperty C × ObjectProperty C) = (q.1.1.strictMap X.ι, q.1.2.strictMap X.ι) := rfl
end FullSubcategoryEquiv

/-! #### Symmetric Splitting Theorem for Serre Subcategories -/

section SymmetricSplitting
private lemma nonempty_splitting_map_ι_iff (X : ObjectProperty C)
    (S : ShortComplex X.FullSubcategory) : Nonempty (S.map X.ι).Splitting ↔ Nonempty S.Splitting :=
  ⟨fun ⟨σ⟩ ↦ ⟨⟨homMk σ.r, homMk σ.s, hom_ext _ σ.f_r, hom_ext _ σ.s_g, hom_ext _ σ.id⟩⟩,
    fun ⟨σ⟩ ↦ ⟨σ.map X.ι⟩⟩

namespace IsTorsionPairIn
/-- **Symmetric splitting theorem in a Serre subcategory**: if `X` is a Serre subcategory of an
abelian category `C` and both `(T, F)` and `(F, T)` are torsion pairs in `X`, then every short
exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` with `S.X₁ ∈ T` and `S.X₃ ∈ F` splits. -/
theorem nonempty_splitting_of_symm {X T F : ObjectProperty C} [X.IsSerreClass]
    (hTF : IsTorsionPairIn X T F) (hFT : IsTorsionPairIn X F T)
    {S : ShortComplex C} (hS : S.ShortExact) (hT : T S.X₁) (hF : F S.X₃) :
    Nonempty S.Splitting := by
  have hXM : X S.X₂ := X.prop_X₂_of_shortExact hS (hTF.left_le _ hT) (hTF.right_le _ hF)
  have hW_TF := hTF.isWeakTorsionPairIn; have hW_FT := hFT.isWeakTorsionPairIn
  have := hS.mono_f; have := hS.epi_g
  obtain ⟨S', hS', hX₂', hfM, htM⟩ := hFT.exists_shortExact hXM
  let iF : S'.X₁ ⟶ S.X₂ := S'.f ≫ eqToHom hX₂'
  let pT : S.X₂ ⟶ S'.X₃ := eqToHom hX₂'.symm ≫ S'.g
  have wFT : iF ≫ pT = 0 := by
    dsimp [iF, pT]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, S'.zero]
  let SFT : ShortComplex C := ShortComplex.mk iF pT wFT
  have hSFT : SFT.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (Iso.refl S'.X₁) (eqToIso hX₂') (Iso.refl S'.X₃)
      (by simp [SFT, iF]) (by simp [SFT, pT])) hS'
  have := hSFT.mono_f; have := hSFT.epi_g
  let α : S.X₁ ⟶ S'.X₃ := S.f ≫ pT
  have hMono : Mono α := by
    let k := kernel.ι α
    have hkX : X (kernel α) := X.prop_of_mono k (hTF.left_le _ hT)
    have hkT : T (kernel α) := hW_FT.rightOrthogonalIn_eq ▸ ⟨F.rightOrthogonal.prop_of_mono k
      ((rightOrthogonalIn_iff X F _).mp (hW_FT.rightOrthogonalIn_eq.symm ▸ hT)).1, hkX⟩
    have hk0 : (k ≫ S.f) ≫ pT = 0 := by rw [Category.assoc]; exact kernel.condition α
    let u : kernel α ⟶ S'.X₁ := hSFT.exact.lift (k ≫ S.f) hk0
    have : Mono (u ≫ iF) := by rw [hSFT.exact.lift_f (k ≫ S.f) hk0]; exact mono_comp k S.f
    have : Mono u := mono_of_mono u iF
    have hkF : F (kernel α) := hW_TF.rightOrthogonalIn_eq ▸ ⟨T.rightOrthogonal.prop_of_mono u
      ((rightOrthogonalIn_iff X T _).mp (hW_TF.rightOrthogonalIn_eq.symm ▸ hfM)).1, hkX⟩
    exact Preadditive.mono_of_kernel_zero ((hW_TF.isZero_of_mem hkT hkF).eq_of_src k 0)
  have hEpi : Epi α := by
    let q := cokernel.π α
    have hqX : X (cokernel α) := X.prop_of_epi q (hTF.left_le _ htM)
    have hqT : T (cokernel α) := hW_TF.leftOrthogonalIn_eq ▸ ⟨F.leftOrthogonal.prop_of_epi q
      ((leftOrthogonalIn_iff X F _).mp (hW_TF.leftOrthogonalIn_eq.symm ▸ htM)).1, hqX⟩
    have hq0 : S.f ≫ (pT ≫ q) = 0 := by rw [← Category.assoc]; exact cokernel.condition α
    let v : S.X₃ ⟶ cokernel α := hS.exact.desc (pT ≫ q) hq0
    have : Epi (S.g ≫ v) := by rw [hS.exact.g_desc (pT ≫ q) hq0]; exact epi_comp pT q
    have : Epi v := epi_of_epi S.g v
    have hqF : F (cokernel α) := hW_FT.leftOrthogonalIn_eq ▸ ⟨T.leftOrthogonal.prop_of_epi v
      ((leftOrthogonalIn_iff X T _).mp (hW_FT.leftOrthogonalIn_eq.symm ▸ hF)).1, hqX⟩
    exact Preadditive.epi_of_cokernel_zero ((hW_TF.isZero_of_mem hqT hqF).eq_of_tgt q 0)
  have : IsIso α := isIso_of_mono_of_epi α
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact (pT ≫ inv α)
    (by rw [← Category.assoc]; exact IsIso.hom_inv_id α) hS.epi_g⟩

/-- In a Serre subcategory `X` with symmetric torsion pairs `(T, F)` and `(F, T)`, every canonical
sequence in `X.FullSubcategory` splits inside `X.FullSubcategory`. -/
theorem nonempty_splitting_fullSubcategory_of_symm {X T F : ObjectProperty C} [X.IsSerreClass]
    [X.IsClosedUnderBinaryProducts] (hX : (TauCeti.ExactStructure.abelian C).IsExtensionClosed X)
    (hTF : IsTorsionPairIn X T F) (hFT : IsTorsionPairIn X F T)
    {M : X.FullSubcategory} {S : ShortComplex X.FullSubcategory}
    (hS : ExactStructure.IsCanonicalSequence
      ((TauCeti.ExactStructure.abelian C).fullSubcategory X hX)
      (T.inverseImage X.ι) (F.inverseImage X.ι) M S) : Nonempty S.Splitting :=
  (nonempty_splitting_map_ι_iff X S).mp (hTF.nonempty_splitting_of_symm hFT
    ((TauCeti.ExactStructure.abelian_conflation _).mp
      (((TauCeti.ExactStructure.abelian C).fullSubcategory_conflation_iff hX S).mp hS.1))
    hS.2.2.1 hS.2.2.2)

/-- If `X` is a Serre subcategory and both `(T, F)` and `(F, T)` are torsion pairs in `X`, then
every indecomposable object `M ∈ X` belongs to `T` or `F`. -/
theorem indecomposable_mem_or_mem_of_symm {X T F : ObjectProperty C} [X.IsSerreClass]
    (hTF : IsTorsionPairIn X T F) (hFT : IsTorsionPairIn X F T)
    {M : C} (hXM : X M) (hInd : Indecomposable M) : T M ∨ F M := by
  have := hTF.isClosedUnderIsomorphisms_left; have := hTF.isClosedUnderIsomorphisms_right
  obtain ⟨S, hS, rfl, hT₁, hF₃⟩ := hTF.exists_shortExact hXM
  obtain ⟨σ⟩ := hTF.nonempty_splitting_of_symm hFT hS hT₁ hF₃
  rcases hInd.2 S.X₁ S.X₃ σ.isoBinaryBiproduct with h0 | h0
  · have : IsIso S.g := hS.isIso_g_of_f_eq_zero (h0.eq_of_src S.f 0)
    exact Or.inr (F.prop_of_iso (asIso S.g).symm hF₃)
  · have : IsIso S.f := hS.isIso_f_of_g_eq_zero (h0.eq_of_tgt S.g 0)
    exact Or.inl (T.prop_of_iso (asIso S.f) hT₁)
end IsTorsionPairIn
end SymmetricSplitting
end PaperLib.CategoryTheory.ObjectProperty

namespace PaperLib.CategoryTheory.Exact.ExactStructure.IsTorsionPair
open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject
open _root_.CategoryTheory.ObjectProperty
open PaperLib.CategoryTheory.ObjectProperty (isTorsionPairIn_top_iff)
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category `C`, if both `(T, F)` and `(F, T)` are torsion pairs, then `T` is a
Serre class. -/
theorem isSerreClass_left_of_symm {T F : ObjectProperty C}
    (hTF : IsTorsionPair (TauCeti.ExactStructure.abelian C) T F)
    (hFT : IsTorsionPair (TauCeti.ExactStructure.abelian C) F T) : T.IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, hTF.isWeakTorsionPair.left_of_isZero (isZero_zero C)⟩
  prop_of_mono := hFT.isClosedUnderSubobjects_right.prop_of_mono
  prop_of_epi := hTF.isClosedUnderQuotients_left.prop_of_epi
  prop_X₂_of_shortExact :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff T).mp
      hTF.isExtensionClosed_left).prop_X₂_of_shortExact

/-- **Symmetric splitting theorem in an abelian category**: if both `(T, F)` and `(F, T)` are
torsion pairs in `TauCeti.ExactStructure.abelian C`, then every canonical sequence splits. -/
theorem nonempty_splitting_of_symm {T F : ObjectProperty C}
    (hTF : IsTorsionPair (TauCeti.ExactStructure.abelian C) T F)
    (hFT : IsTorsionPair (TauCeti.ExactStructure.abelian C) F T) {X : C} {S : ShortComplex C}
    (hS : IsCanonicalSequence (TauCeti.ExactStructure.abelian C) T F X S) :
    Nonempty S.Splitting :=
  ((isTorsionPairIn_top_iff T F).mpr hTF).nonempty_splitting_of_symm
    ((isTorsionPairIn_top_iff F T).mpr hFT) ((TauCeti.ExactStructure.abelian_conflation S).mp hS.1)
    hS.2.2.1 hS.2.2.2

/-- If both `(T, F)` and `(F, T)` are torsion pairs in an abelian category `C`, then every
indecomposable object belongs to `T` or `F`. -/
theorem indecomposable_mem_or_mem_of_symm {T F : ObjectProperty C}
    (hTF : IsTorsionPair (TauCeti.ExactStructure.abelian C) T F)
    (hFT : IsTorsionPair (TauCeti.ExactStructure.abelian C) F T) {M : C} (hInd : Indecomposable M) :
    T M ∨ F M :=
  ((isTorsionPairIn_top_iff T F).mpr hTF).indecomposable_mem_or_mem_of_symm
    ((isTorsionPairIn_top_iff F T).mpr hFT) trivial hInd
end PaperLib.CategoryTheory.Exact.ExactStructure.IsTorsionPair

/-! ### Non-Vacuity and Separation Witnesses -/

namespace PaperLib.CategoryTheory.Exact.ExactStructure
open _root_.CategoryTheory
universe u
/-- `(intTorsionClass, intTorsionFreeClass)` is a non-trivial torsion pair in `ModuleCat.{u} ℤ`. -/
theorem isTorsionPair_abelian_int :
    IsTorsionPair (TauCeti.ExactStructure.abelian (ModuleCat.{u} ℤ))
      ModuleCat.intTorsionClass.{u} ModuleCat.intTorsionFreeClass.{u} :=
  (abelian_isTorsionPair_iff_isDicksonTorsionPair _ _).mpr ModuleCat.isDicksonTorsionPair_int

/-- The classical torsion pair on `ModuleCat.{0} ℤ` is not symmetric (`ℤ ⟶ ZMod 2` is nonzero). -/
theorem not_isTorsionPair_abelian_int_symm :
    ¬ IsTorsionPair (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
        ModuleCat.intTorsionFreeClass.{0} ModuleCat.intTorsionClass.{0} := by
  intro h
  let φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have h1 := ConcreteCategory.congr_hom
    (h.hom_eq_zero φ ModuleCat.intTorsionFreeClass_int ModuleCat.intTorsionClass_zmodTwo) (1 : ℤ)
  simp [φ] at h1

/-- `(⊤, ⊤)` is not a torsion pair in `TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)`. -/
theorem not_isTorsionPair_abelian_top_top :
    ¬ IsTorsionPair (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
        (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) ⊤ := by
  rw [abelian_isTorsionPair_iff_isDicksonTorsionPair]
  refine Abelian.not_isDicksonTorsionPair_top_top ⟨ModuleCat.of ℤ ℤ, ⟨0, 𝟙 _, fun h ↦ ?_⟩⟩
  have h1 := ConcreteCategory.congr_hom h (1 : ℤ); simp at h1
end PaperLib.CategoryTheory.Exact.ExactStructure

namespace PaperLib.CategoryTheory.Exact.ModuleCat
open _root_.CategoryTheory
open PaperLib.CategoryTheory.Exact.ExactStructure (IsTorsionPair IsCanonicalSequence)
universe u

/-- `2`-torsion modules over `ZMod 6`: `2 • x = 0` for all `x`. -/
@[expose] def zmodSixTwoTorsionClass : ObjectProperty (_root_.ModuleCat.{u} (ZMod 6)) :=
  fun M ↦ ∀ x : M, (2 : ZMod 6) • x = 0

lemma zmodSixTwoTorsionClass_def (M : _root_.ModuleCat.{u} (ZMod 6)) :
    zmodSixTwoTorsionClass M = (∀ x : M, (2 : ZMod 6) • x = 0) := rfl

@[grind =] lemma mem_zmodSixTwoTorsionClass_iff (M : _root_.ModuleCat.{u} (ZMod 6)) :
    zmodSixTwoTorsionClass M ↔ ∀ x : M, (2 : ZMod 6) • x = 0 := Iff.rfl

/-- `3`-torsion modules over `ZMod 6`: `3 • x = 0` for all `x`. -/
@[expose] def zmodSixThreeTorsionClass : ObjectProperty (_root_.ModuleCat.{u} (ZMod 6)) :=
  fun M ↦ ∀ x : M, (3 : ZMod 6) • x = 0

lemma zmodSixThreeTorsionClass_def (M : _root_.ModuleCat.{u} (ZMod 6)) :
    zmodSixThreeTorsionClass M = (∀ x : M, (3 : ZMod 6) • x = 0) := rfl

@[grind =] lemma mem_zmodSixThreeTorsionClass_iff (M : _root_.ModuleCat.{u} (ZMod 6)) :
    zmodSixThreeTorsionClass M ↔ ∀ x : M, (3 : ZMod 6) • x = 0 := Iff.rfl

private def zmodSixKer (c : ZMod 6) (M : _root_.ModuleCat.{u} (ZMod 6)) :
    Submodule (ZMod 6) M where
  carrier := {x : M | c • x = 0}; zero_mem' := smul_zero c
  add_mem' := fun hx hy ↦ by change c • _ = 0; rw [smul_add, hx, hy, add_zero]
  smul_mem' := fun r x hx ↦ by change c • (r • x) = 0; rw [smul_comm c r x, hx, smul_zero]

private lemma zmodSix_isoClosure (c : ZMod 6) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun M : _root_.ModuleCat.{u} (ZMod 6) ↦ ∀ x : M, c • x = 0) where
  of_iso {A B} e hA b := by
    have h := congrArg e.hom.hom (hA (e.inv.hom b)); rw [map_smul, map_zero] at h
    simpa [ConcreteCategory.congr_hom e.inv_hom_id b] using h

private def zmodSixProj (M : _root_.ModuleCat.{u} (ZMod 6)) (c d : ZMod 6) (hcd : c * d = 0) :
    M ⟶ _root_.ModuleCat.of (ZMod 6) (zmodSixKer c M) :=
  _root_.ModuleCat.ofHom
    { toFun := fun x ↦ ⟨d • x, by change c • d • x = 0; rw [smul_smul, hcd, zero_smul]⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add d x y)
      map_smul' := fun r x ↦ Subtype.ext (smul_comm d r x) }

private lemma zmodSix_hom_eq_zero {A B : _root_.ModuleCat.{u} (ZMod 6)} (φ : A ⟶ B)
    (h2 : ∀ a : A, (2 : ZMod 6) • φ.hom a = 0) (h3 : ∀ a : A, (3 : ZMod 6) • φ.hom a = 0) :
    φ = 0 := by
  ext a
  calc φ.hom a = ((3 : ZMod 6) - 2) • φ.hom a := (one_smul _ _).symm
    _ = (3 : ZMod 6) • φ.hom a - (2 : ZMod 6) • φ.hom a := sub_smul _ _ _
    _ = 0 := by rw [h3 a, h2 a, sub_zero]

private lemma zmodSix_splitting (M : _root_.ModuleCat.{u} (ZMod 6)) :
    (∃ S : ShortComplex (_root_.ModuleCat.{u} (ZMod 6)), S.X₂ = M ∧ S.ShortExact ∧
      zmodSixTwoTorsionClass S.X₁ ∧ zmodSixThreeTorsionClass S.X₃) ∧
    (∃ S' : ShortComplex (_root_.ModuleCat.{u} (ZMod 6)), S'.X₂ = M ∧ S'.ShortExact ∧
      zmodSixThreeTorsionClass S'.X₁ ∧ zmodSixTwoTorsionClass S'.X₃) := by
  let i₂ : _root_.ModuleCat.of (ZMod 6) (zmodSixKer 2 M) ⟶ M :=
    _root_.ModuleCat.ofHom (zmodSixKer 2 M).subtype
  let s₃ : _root_.ModuleCat.of (ZMod 6) (zmodSixKer 3 M) ⟶ M :=
    _root_.ModuleCat.ofHom (zmodSixKer 3 M).subtype
  let r₂ := zmodSixProj M 2 3 rfl; let p₃ := zmodSixProj M 3 4 rfl
  have hi₂p₃ : i₂ ≫ p₃ = 0 := by
    ext x; change (4 : ZMod 6) • x.1 = 0
    rw [show (4 : ZMod 6) = 2 * 2 from rfl, mul_smul, x.2, smul_zero]
  have hs₃r₂ : s₃ ≫ r₂ = 0 := by ext x; exact x.2
  have hi₂r₂ : i₂ ≫ r₂ = 𝟙 _ := by
    ext x; change (3 : ZMod 6) • x.1 = x.1
    rw [show (3 : ZMod 6) = 1 + 2 from rfl, add_smul, one_smul, x.2, add_zero]
  have hs₃p₃ : s₃ ≫ p₃ = 𝟙 _ := by
    ext x; change (4 : ZMod 6) • x.1 = x.1
    rw [show (4 : ZMod 6) = 1 + 3 from rfl, add_smul, one_smul, x.2, add_zero]
  have hid : r₂ ≫ i₂ + p₃ ≫ s₃ = 𝟙 M := by
    ext x; change (3 : ZMod 6) • x + (4 : ZMod 6) • x = x
    rw [← add_smul, show (3 : ZMod 6) + 4 = 1 from rfl, one_smul]
  exact ⟨⟨ShortComplex.mk i₂ p₃ hi₂p₃, rfl,
      (ShortComplex.Splitting.mk r₂ s₃ hi₂r₂ hs₃p₃ hid).shortExact,
      fun x ↦ Subtype.ext x.2, fun x ↦ Subtype.ext x.2⟩,
    ⟨ShortComplex.mk s₃ r₂ hs₃r₂, rfl,
      (ShortComplex.Splitting.mk p₃ i₂ hs₃p₃ hi₂r₂ ((add_comm _ _).trans hid)).shortExact,
      fun x ↦ Subtype.ext x.2, fun x ↦ Subtype.ext x.2⟩⟩

/-- `(zmodSixTwoTorsionClass, zmodSixThreeTorsionClass)` is a torsion pair in
`TauCeti.ExactStructure.abelian (ModuleCat.{u} (ZMod 6))`. -/
theorem isTorsionPair_zmodSix_two_three :
    IsTorsionPair (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{u} (ZMod 6)))
      zmodSixTwoTorsionClass.{u} zmodSixThreeTorsionClass.{u} :=
  ⟨zmodSix_isoClosure 2, zmodSix_isoClosure 3, fun _ _ hA hB φ ↦
      zmodSix_hom_eq_zero φ (fun a ↦ by rw [← map_smul, hA a, map_zero]) (fun _ ↦ hB _),
    fun M ↦ let ⟨S, hX₂, hS, hT, hF⟩ := (zmodSix_splitting M).1
      ⟨S, (TauCeti.ExactStructure.abelian_conflation S).mpr hS, hX₂, hT, hF⟩⟩

/-- `(zmodSixThreeTorsionClass, zmodSixTwoTorsionClass)` is also a torsion pair in
`TauCeti.ExactStructure.abelian (ModuleCat.{u} (ZMod 6))`, witnessing a non-trivial symmetric pair.
-/
theorem isTorsionPair_zmodSix_three_two :
    IsTorsionPair (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{u} (ZMod 6)))
      zmodSixThreeTorsionClass.{u} zmodSixTwoTorsionClass.{u} :=
  ⟨zmodSix_isoClosure 3, zmodSix_isoClosure 2, fun _ _ hA hB φ ↦
      zmodSix_hom_eq_zero φ (fun _ ↦ hB _) (fun a ↦ by rw [← map_smul, hA a, map_zero]),
    fun M ↦ let ⟨S', hX₂, hS', hF, hT⟩ := (zmodSix_splitting M).2
      ⟨S', (TauCeti.ExactStructure.abelian_conflation S').mpr hS', hX₂, hF, hT⟩⟩

/-- Every canonical sequence for `(2-torsion, 3-torsion)` over `ZMod 6` splits. -/
theorem nonempty_splitting_zmodSix_two_three {X : _root_.ModuleCat.{u} (ZMod 6)}
    {S : ShortComplex (_root_.ModuleCat.{u} (ZMod 6))}
    (hS : IsCanonicalSequence (TauCeti.ExactStructure.abelian _)
      zmodSixTwoTorsionClass.{u} zmodSixThreeTorsionClass.{u} X S) : Nonempty S.Splitting :=
  isTorsionPair_zmodSix_two_three.nonempty_splitting_of_symm isTorsionPair_zmodSix_three_two hS

/-- Separation witnesses: the `2`-torsion submodule of `ZMod 6` lies in `2`-torsion only, and
`ZMod 6` lies in neither `2`-torsion nor `3`-torsion. -/
theorem zmodSixTwoTorsionClass_ne_threeTorsionClass :
    zmodSixTwoTorsionClass.{0} ≠ zmodSixThreeTorsionClass.{0} ∧
      zmodSixTwoTorsionClass.{0} ≠ ⊤ ∧ zmodSixThreeTorsionClass.{0} ≠ ⊤ := by
  let R := _root_.ModuleCat.of (ZMod 6) (ZMod 6)
  have h2R : ¬ zmodSixTwoTorsionClass.{0} R := fun h ↦ absurd (h (1 : ZMod 6)) (by decide)
  have h3R : ¬ zmodSixThreeTorsionClass.{0} R := fun h ↦ absurd (h (1 : ZMod 6)) (by decide)
  let M₂ := _root_.ModuleCat.of (ZMod 6) (zmodSixKer 2 R)
  have hM₂_two : zmodSixTwoTorsionClass.{0} M₂ := fun x ↦ Subtype.ext x.2
  have hM₂_not_three : ¬ zmodSixThreeTorsionClass.{0} M₂ := fun h ↦ by
    have h3 : (3 : ZMod 6) ∈ zmodSixKer 2 R := by
      change (2 : ZMod 6) • (3 : ZMod 6) = 0; decide
    have hv : (3 : ZMod 6) • (3 : ZMod 6) = 0 := congrArg Subtype.val (h ⟨3, h3⟩)
    exact absurd hv (by decide)
  exact ⟨fun heq ↦ hM₂_not_three (heq ▸ hM₂_two),
    fun heq ↦ h2R (heq ▸ trivial), fun heq ↦ h3R (heq ▸ trivial)⟩
end PaperLib.CategoryTheory.Exact.ModuleCat
