/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_2.ClassGroup
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_2.ProfiniteCompletion

import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Profinite Completion Presentation of the Adele Class Group

This module constructs the canonical presentation of the additive adele class group `𝔸[F] / F`
of a number field `F` via the ideal completion `𝒪̂_F := RingOfIntegers.profiniteCompletion F`
of its ring of integers `𝓞 F`, together with the functoriality of this presentation along
extensions and homomorphisms of number fields.

## Main declarations

* `NumberField.AdeleRing.ArchimedeanProfiniteProduct`: the locally compact Hausdorff abelian
  group `F∞ × 𝒪̂_F`.
* `NumberField.AdeleRing.archimedeanProfiniteEquivIntegral`: the canonical topological group
  isomorphism `F∞ × 𝒪̂_F ≃ₜ+ F∞ × ∏_{v ∤ ∞} 𝒪_v`.
* `NumberField.AdeleRing.archimedeanProfiniteToAdele`: the canonical open embedding
  `F∞ × 𝒪̂_F →+ 𝔸[F]`.
* `NumberField.AdeleRing.profiniteIntegerDiagonalSubgroup`: the diagonal image of `𝓞 F` inside
  `F∞ × 𝒪̂_F`.
* `NumberField.AdeleRing.archimedeanProfiniteQuotientEquiv`: the canonical topological group
  isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`.
* `NumberField.AdeleRing.archimedeanProfiniteExtension` and
  `NumberField.AdeleRing.archimedeanProfiniteQuotientExtension`: functoriality along a field
  extension `F' / F`, with naturality
  `NumberField.AdeleRing.quotientExtension_archimedeanProfiniteQuotientEquiv`.
* `NumberField.AdeleRing.archimedeanProfiniteQuotientMap`: functoriality along an arbitrary
  field homomorphism `f : F →+* F'`, with naturality
  `NumberField.AdeleRing.quotientMap_archimedeanProfiniteQuotientEquiv`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField Topology UniformSpace
open scoped NumberField.AdeleRing

namespace NumberField.AdeleRing

section IdealCompletionPresentation

variable (F : Type*) [Field F] [NumberField F]

/-- The Hausdorff locally compact abelian group `F∞ × 𝒪̂_F`, where `𝒪̂_F` is the ideal completion
`RingOfIntegers.profiniteCompletion F` of `𝓞 F`. -/
abbrev ArchimedeanProfiniteProduct : Type _ :=
  InfiniteAdeleRing F × RingOfIntegers.profiniteCompletion F

/-- The canonical topological group isomorphism between `F∞ × 𝒪̂_F` (with the ideal completion
`𝒪̂_F`) and `F∞ × ∏_{v ∤ ∞} 𝒪_v`. -/
def archimedeanProfiniteEquivIntegral :
    ArchimedeanProfiniteProduct F ≃ₜ+ ArchimedeanIntegralProduct F where
  toAddEquiv := AddEquiv.prodCongr (AddEquiv.refl _)
    (RingOfIntegers.profiniteCompletionEquivIntegralAdeles F).toAddEquiv
  continuous_toFun :=
    continuous_fst.prodMk
      ((RingOfIntegers.profiniteCompletionEquivIntegralAdeles F).continuous.comp continuous_snd)
  continuous_invFun :=
    continuous_fst.prodMk
      ((RingOfIntegers.profiniteCompletionEquivIntegralAdeles F).symm.continuous.comp
        continuous_snd)

@[simp]
theorem archimedeanProfiniteEquivIntegral_fst (p : ArchimedeanProfiniteProduct F) :
    (archimedeanProfiniteEquivIntegral F p).1 = p.1 :=
  (rfl)

@[simp]
theorem archimedeanProfiniteEquivIntegral_snd (p : ArchimedeanProfiniteProduct F) :
    (archimedeanProfiniteEquivIntegral F p).2 =
      RingOfIntegers.profiniteCompletionEquivIntegralAdeles F p.2 :=
  (rfl)

/-- The canonical continuous inclusion `F∞ × 𝒪̂_F →+ 𝔸[F]` from the ideal completion product into
the full adele ring. -/
def archimedeanProfiniteToAdele : ArchimedeanProfiniteProduct F →+ 𝔸[F] :=
  (archimedeanIntegralToAdele F).comp (archimedeanProfiniteEquivIntegral F).toAddMonoidHom

@[simp]
theorem archimedeanProfiniteToAdele_apply (p : ArchimedeanProfiniteProduct F) :
    archimedeanProfiniteToAdele F p =
      archimedeanIntegralToAdele F (archimedeanProfiniteEquivIntegral F p) :=
  (rfl)

/-- The infinite component of `archimedeanProfiniteToAdele F p` is `p.1`. -/
theorem archimedeanProfiniteToAdele_fst (p : ArchimedeanProfiniteProduct F) :
    (archimedeanProfiniteToAdele F p).1 = p.1 := by
  rw [archimedeanProfiniteToAdele_apply, archimedeanIntegralToAdele_fst,
    archimedeanProfiniteEquivIntegral_fst]

/-- The finite component of `archimedeanProfiniteToAdele F p` is the image of `p.2` under
`profiniteCompletionEquivIntegralAdeles`. -/
theorem archimedeanProfiniteToAdele_snd (p : ArchimedeanProfiniteProduct F) :
    (archimedeanProfiniteToAdele F p).2 =
      (RingOfIntegers.profiniteCompletionEquivIntegralAdeles F p.2 : 𝔸ᶠ[F]) := by
  rw [archimedeanProfiniteToAdele_apply, archimedeanIntegralToAdele_snd,
    archimedeanProfiniteEquivIntegral_snd]

/-- `archimedeanProfiniteToAdele F` is an open embedding into `𝔸[F]`. -/
theorem isOpenEmbedding_archimedeanProfiniteToAdele :
    IsOpenEmbedding (archimedeanProfiniteToAdele F) :=
  (isOpenEmbedding_archimedeanIntegralToAdele F).comp
    (archimedeanProfiniteEquivIntegral F).toHomeomorph.isOpenEmbedding

/-- `archimedeanProfiniteToAdele F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanProfiniteToAdele :
    Continuous (archimedeanProfiniteToAdele F) :=
  (isOpenEmbedding_archimedeanProfiniteToAdele F).continuous

/-- The diagonal embedding of `𝓞 F` into `F∞ × 𝒪̂_F`, where `𝒪̂_F` is the ideal completion of
`𝓞 F`. -/
def profiniteIntegerDiagonalAddHom : 𝓞 F →+ ArchimedeanProfiniteProduct F where
  toFun r :=
    (algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F r),
      ((RingOfIntegers.idealTopologyEquiv F).symm r : RingOfIntegers.profiniteCompletion F))
  map_zero' := by
    apply Prod.ext
    · simp
    · change (((RingOfIntegers.idealTopologyEquiv F).symm 0 : RingOfIntegers.IdealTopology F) :
        RingOfIntegers.profiniteCompletion F) = 0
      rw [map_zero, Completion.coe_zero]
  map_add' x y := by
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, map_add, Completion.coe_add]

omit [NumberField F] in
@[simp]
theorem profiniteIntegerDiagonalAddHom_fst (r : 𝓞 F) :
    (profiniteIntegerDiagonalAddHom F r).1 =
      algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F r) :=
  (rfl)

omit [NumberField F] in
@[simp]
theorem profiniteIntegerDiagonalAddHom_snd (r : 𝓞 F) :
    (profiniteIntegerDiagonalAddHom F r).2 =
      ((RingOfIntegers.idealTopologyEquiv F).symm r : RingOfIntegers.profiniteCompletion F) :=
  (rfl)

@[simp]
theorem archimedeanProfiniteEquivIntegral_profiniteIntegerDiagonalAddHom (r : 𝓞 F) :
    archimedeanProfiniteEquivIntegral F (profiniteIntegerDiagonalAddHom F r) =
      integerDiagonalAddHom F r := by
  apply Prod.ext
  · rw [archimedeanProfiniteEquivIntegral_fst, profiniteIntegerDiagonalAddHom_fst,
      integerDiagonalAddHom_fst]
  · rw [archimedeanProfiniteEquivIntegral_snd, profiniteIntegerDiagonalAddHom_snd,
      RingOfIntegers.profiniteCompletionEquivIntegralAdeles_coe]
    apply Subtype.ext
    apply FiniteAdeleRing.ext F
    intro v
    rw [RingOfIntegers.idealTopologyToIntegralAdeles_apply, RingEquiv.apply_symm_apply,
      integerDiagonalAddHom_snd]
    rfl

/-- The diagonal copy of `𝓞 F` inside `F∞ × 𝒪̂_F`. -/
abbrev profiniteIntegerDiagonalSubgroup : AddSubgroup (ArchimedeanProfiniteProduct F) :=
  (profiniteIntegerDiagonalAddHom F).range

/-- `archimedeanProfiniteEquivIntegral` maps `profiniteIntegerDiagonalSubgroup F` onto
`integerDiagonalSubgroup F`. -/
theorem map_profiniteIntegerDiagonalSubgroup :
    (profiniteIntegerDiagonalSubgroup F).map
        (archimedeanProfiniteEquivIntegral F).toAddMonoidHom =
      integerDiagonalSubgroup F := by
  ext p
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, (archimedeanProfiniteEquivIntegral_profiniteIntegerDiagonalAddHom F r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨profiniteIntegerDiagonalAddHom F r, ⟨r, rfl⟩,
      archimedeanProfiniteEquivIntegral_profiniteIntegerDiagonalAddHom F r⟩

/-- The topological isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ (F∞ × ∏_v 𝒪_v) / 𝓞 F`. -/
def archimedeanProfiniteQuotientEquivIntegral :
    (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) ≃ₜ+
      (ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) := by
  let e := archimedeanProfiniteEquivIntegral F
  let hmap : (profiniteIntegerDiagonalSubgroup F).map e.toAddEquiv.toAddMonoidHom =
      integerDiagonalSubgroup F := map_profiniteIntegerDiagonalSubgroup F
  let qEquiv : (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) ≃+
      (ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) :=
    QuotientAddGroup.congr (profiniteIntegerDiagonalSubgroup F) (integerDiagonalSubgroup F)
      e.toAddEquiv hmap
  have hcont : Continuous qEquiv :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
      (QuotientAddGroup.continuous_mk.comp e.continuous).congr fun _ ↦ rfl
  have hcont_inv : Continuous qEquiv.symm :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
      (QuotientAddGroup.continuous_mk.comp e.symm.continuous).congr fun p ↦ by
        apply qEquiv.injective
        simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
        change (e (e.symm p) : ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) = (p : _)
        rw [e.apply_symm_apply]
  exact
    { toAddEquiv := qEquiv
      continuous_toFun := hcont
      continuous_invFun := hcont_inv }

@[simp]
theorem archimedeanProfiniteQuotientEquivIntegral_mk (p : ArchimedeanProfiniteProduct F) :
    archimedeanProfiniteQuotientEquivIntegral F
        (p : ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) =
      (archimedeanProfiniteEquivIntegral F p :
        ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) :=
  (rfl)

/-- **The canonical isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F` using the ideal completion
`𝒪̂_F`.**
The natural continuous homomorphism `F∞ × 𝒪̂_F → 𝔸[F]` induces an isomorphism of Hausdorff locally
compact abelian groups `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`. -/
def archimedeanProfiniteQuotientEquiv :
    (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) ≃ₜ+
      (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  (archimedeanProfiniteQuotientEquivIntegral F).trans (archimedeanIntegralQuotientEquiv F)

@[simp]
theorem archimedeanProfiniteQuotientEquiv_mk (p : ArchimedeanProfiniteProduct F) :
    archimedeanProfiniteQuotientEquiv F
        (p : ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) =
      QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)
        (archimedeanProfiniteToAdele F p) := by
  simp [archimedeanProfiniteQuotientEquiv]

/-- `(F∞ × 𝒪̂_F) / 𝓞 F` is Hausdorff. -/
instance instT2SpaceArchimedeanProfiniteQuotient :
    T2Space (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) :=
  let _ := t2Space_quotient_principalSubgroup F
  (archimedeanProfiniteQuotientEquiv F).toHomeomorph.isEmbedding.t2Space

/-- `(F∞ × 𝒪̂_F) / 𝓞 F` is compact. -/
instance instCompactSpaceArchimedeanProfiniteQuotient :
    CompactSpace (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) :=
  let _ := compactSpace_quotient_principalSubgroup F
  (archimedeanProfiniteQuotientEquiv F).symm.toHomeomorph.compactSpace

end IdealCompletionPresentation

section ProfiniteFunctoriality

variable (F F' : Type*) [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F']

/-- The continuous additive homomorphism `F∞ × 𝒪̂_F →+ F'∞ × 𝒪̂_{F'}` on ideal-completion
products induced by a field extension `F' / F`. -/
def archimedeanProfiniteExtension :
    ArchimedeanProfiniteProduct F →+ ArchimedeanProfiniteProduct F' :=
  ((archimedeanProfiniteEquivIntegral F').symm.toAddMonoidHom.comp
    (archimedeanIntegralExtension F F')).comp
    (archimedeanProfiniteEquivIntegral F).toAddMonoidHom

/-- `archimedeanProfiniteExtension` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanProfiniteExtension :
    Continuous (archimedeanProfiniteExtension F F') :=
  ((archimedeanProfiniteEquivIntegral F').symm.continuous.comp
    (continuous_archimedeanIntegralExtension F F')).comp
    (archimedeanProfiniteEquivIntegral F).continuous

/-- `archimedeanProfiniteExtension` commutes with the identifications to `F∞ × ∏_v 𝒪_v`. -/
@[simp]
theorem archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension
    (p : ArchimedeanProfiniteProduct F) :
    archimedeanProfiniteEquivIntegral F' (archimedeanProfiniteExtension F F' p) =
      archimedeanIntegralExtension F F' (archimedeanProfiniteEquivIntegral F p) := by
  simp [archimedeanProfiniteExtension]

/-- `archimedeanProfiniteExtension` maps the diagonal subgroup `𝓞 F` into `𝓞 F'`. -/
theorem profiniteIntegerDiagonalSubgroup_le_comap_archimedeanProfiniteExtension :
    profiniteIntegerDiagonalSubgroup F ≤
      (profiniteIntegerDiagonalSubgroup F').comap (archimedeanProfiniteExtension F F') := by
  rintro _ ⟨r, rfl⟩
  have hmem : archimedeanIntegralExtension F F' (integerDiagonalAddHom F r) ∈
      integerDiagonalSubgroup F' :=
    integerDiagonalSubgroup_le_comap_archimedeanIntegralExtension F F' ⟨r, rfl⟩
  obtain ⟨r', hr'⟩ := hmem
  refine ⟨r', ?_⟩
  apply (archimedeanProfiniteEquivIntegral F').injective
  rw [archimedeanProfiniteEquivIntegral_profiniteIntegerDiagonalAddHom,
    archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension,
    archimedeanProfiniteEquivIntegral_profiniteIntegerDiagonalAddHom]
  exact hr'

/-- The induced continuous additive homomorphism `(F∞ × 𝒪̂_F) / 𝓞 F →+ (F'∞ × 𝒪̂_{F'}) / 𝓞 F'`
for the ideal-completion presentation. -/
def archimedeanProfiniteQuotientExtension :
    (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) →+
      (ArchimedeanProfiniteProduct F' ⧸ profiniteIntegerDiagonalSubgroup F') :=
  QuotientAddGroup.map (profiniteIntegerDiagonalSubgroup F)
    (profiniteIntegerDiagonalSubgroup F') (archimedeanProfiniteExtension F F')
    (profiniteIntegerDiagonalSubgroup_le_comap_archimedeanProfiniteExtension F F')

@[simp]
theorem archimedeanProfiniteQuotientExtension_mk (p : ArchimedeanProfiniteProduct F) :
    archimedeanProfiniteQuotientExtension F F'
        (p : ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) =
      (archimedeanProfiniteExtension F F' p :
        ArchimedeanProfiniteProduct F' ⧸ profiniteIntegerDiagonalSubgroup F') :=
  (rfl)

/-- `archimedeanProfiniteQuotientExtension` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanProfiniteQuotientExtension :
    Continuous (archimedeanProfiniteQuotientExtension F F') :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    QuotientAddGroup.continuous_mk.comp (continuous_archimedeanProfiniteExtension F F')

/-- **Naturality of the ideal-completion presentation `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`**
under field extensions `F' / F`. -/
theorem quotientExtension_archimedeanProfiniteQuotientEquiv
    (q : ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) :
    quotientExtension F F' (archimedeanProfiniteQuotientEquiv F q) =
      archimedeanProfiniteQuotientEquiv F'
        (archimedeanProfiniteQuotientExtension F F' q) := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  simp only [QuotientAddGroup.mk'_apply, archimedeanProfiniteQuotientEquiv_mk,
    archimedeanProfiniteQuotientExtension_mk, quotientExtension_mk,
    archimedeanProfiniteToAdele_apply,
    archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension]
  rw [← adeleExtensionAddHom_apply, ← archimedeanIntegralToAdele_archimedeanIntegralExtension]

/-- Identity law for `archimedeanProfiniteQuotientExtension`. -/
@[simp]
theorem archimedeanProfiniteQuotientExtension_self :
    archimedeanProfiniteQuotientExtension F F = AddMonoidHom.id _ := by
  ext p
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    archimedeanProfiniteQuotientExtension_mk, AddMonoidHom.id_apply]
  congr 1
  apply (archimedeanProfiniteEquivIntegral F).injective
  rw [archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension]
  apply Prod.ext
  · rw [archimedeanIntegralExtension_fst, archimedeanProfiniteEquivIntegral_fst]
    exact RingHom.congr_fun (infiniteAdeleExtension_self F) p.1
  · apply Subtype.ext
    rw [archimedeanIntegralExtension_snd, archimedeanProfiniteEquivIntegral_snd]
    exact RingHom.congr_fun (finiteAdeleExtension_self (𝓞 F) F)
      (RingOfIntegers.profiniteCompletionEquivIntegralAdeles F p.2).1

/-- Composition law for `archimedeanProfiniteQuotientExtension` in a tower `F ⊆ F' ⊆ F''`. -/
@[simp]
theorem archimedeanProfiniteQuotientExtension_comp (F'' : Type*) [Field F''] [NumberField F'']
    [Algebra F' F''] [Algebra F F''] [IsScalarTower F F' F''] :
    (archimedeanProfiniteQuotientExtension F' F'').comp
        (archimedeanProfiniteQuotientExtension F F') =
      archimedeanProfiniteQuotientExtension F F'' := by
  ext p
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    archimedeanProfiniteQuotientExtension_mk]
  congr 1
  apply (archimedeanProfiniteEquivIntegral F'').injective
  rw [archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension,
    archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension,
    archimedeanProfiniteEquivIntegral_archimedeanProfiniteExtension]
  apply Prod.ext
  · rw [archimedeanIntegralExtension_fst, archimedeanIntegralExtension_fst,
      archimedeanIntegralExtension_fst, archimedeanProfiniteEquivIntegral_fst]
    exact RingHom.congr_fun (infiniteAdeleExtension_comp F F' F'') p.1
  · apply Subtype.ext
    rw [archimedeanIntegralExtension_snd, archimedeanIntegralExtension_snd,
      archimedeanIntegralExtension_snd, archimedeanProfiniteEquivIntegral_snd]
    exact RingHom.congr_fun
      (finiteAdeleExtension_comp (𝓞 F) F (𝓞 F') F' (𝓞 F'') F'')
      (RingOfIntegers.profiniteCompletionEquivIntegralAdeles F p.2).1

end ProfiniteFunctoriality

section ProfiniteRingHomFunctoriality

variable {F F' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']

/-- Functoriality of `(F∞ × 𝒪̂_F) / 𝓞 F` (using the ideal completion `𝒪̂_F`) along any field
homomorphism `f : F →+* F'` of number fields. -/
def archimedeanProfiniteQuotientMap (f : F →+* F') :
    (ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) →+
      (ArchimedeanProfiniteProduct F' ⧸ profiniteIntegerDiagonalSubgroup F') :=
  let _ : Algebra F F' := f.toAlgebra
  archimedeanProfiniteQuotientExtension F F'

/-- `archimedeanProfiniteQuotientMap f` is continuous for any field homomorphism `f : F →+* F'`.
-/
@[continuity, fun_prop]
theorem continuous_archimedeanProfiniteQuotientMap (f : F →+* F') :
    Continuous (archimedeanProfiniteQuotientMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  continuous_archimedeanProfiniteQuotientExtension F F'

/-- **Naturality of `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`** for any field homomorphism
`f : F →+* F'` of number fields. -/
theorem quotientMap_archimedeanProfiniteQuotientEquiv (f : F →+* F')
    (q : ArchimedeanProfiniteProduct F ⧸ profiniteIntegerDiagonalSubgroup F) :
    quotientMap f (archimedeanProfiniteQuotientEquiv F q) =
      archimedeanProfiniteQuotientEquiv F' (archimedeanProfiniteQuotientMap f q) := by
  let _ : Algebra F F' := f.toAlgebra
  rw [quotientMap_eq_quotientExtension f]
  exact quotientExtension_archimedeanProfiniteQuotientEquiv F F' q

/-- Identity law for `archimedeanProfiniteQuotientMap`. -/
@[simp]
theorem archimedeanProfiniteQuotientMap_id :
    archimedeanProfiniteQuotientMap (RingHom.id F) = AddMonoidHom.id _ :=
  let _ : Algebra F F := (RingHom.id F).toAlgebra
  archimedeanProfiniteQuotientExtension_self F

/-- Composition law for `archimedeanProfiniteQuotientMap`. -/
@[simp]
theorem archimedeanProfiniteQuotientMap_comp {F'' : Type*} [Field F''] [NumberField F'']
    (f : F →+* F') (g : F' →+* F'') :
    archimedeanProfiniteQuotientMap (g.comp f) =
      (archimedeanProfiniteQuotientMap g).comp (archimedeanProfiniteQuotientMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  let _ : Algebra F' F'' := g.toAlgebra
  let _ : Algebra F F'' := (g.comp f).toAlgebra
  have _ : IsScalarTower F F' F'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (archimedeanProfiniteQuotientExtension_comp F F' F'').symm

end ProfiniteRingHomFunctoriality

end NumberField.AdeleRing
