/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Henselization.Algebra

import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.FormalGlueing.Etale
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Residue

/-!
# Formal-Glueing Permanence of Flatness, Projectivity, and Smoothness

Let `R → S` be a flat homomorphism of commutative rings, let `G : Finset R` generate
`I = Ideal.span (G : Set R)`, and suppose `R ⧸ I → S ⧸ I S` is bijective. Building on
`TauCeti.RingTheory.FormalGlueing.{Detection,Finiteness,Etale}`, this module proves that
flatness, faithful flatness, finite/finitely presented projectivity, pushout closed-fibre
bijectivity, algebra finite type and finite presentation, and formal unramifiedness,
unramifiedness, étaleness, and smoothness descend jointly from `S` and `{Localization.Away g}`
(`g ∈ G`) without faithful flatness or Noetherianity, then instantiates these criteria to
Noetherian adic completions and general pair henselizations with nontrivial `ℤ`-examples.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

This module introduces no new definitions; all results are stated on canonical `Mathlib` and
`TauCeti` carriers.

## Main results

* **Modules**: `PaperLib.FormalGlueing.flat_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.faithfullyFlat_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.finitePresentation_projective_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.finite_projective_iff_baseChange_and_localized`.
* **Pushout closed-fibre & algebra finiteness**:
  `PaperLib.FormalGlueing.quotientMap_isPushout_bijective`,
  `PaperLib.FormalGlueing.quotientMap_span_image_isPushout_bijective`,
  `PaperLib.FormalGlueing.flat_rightAlgebra`,
  `PaperLib.FormalGlueing.quotientMap_rightAlgebra_bijective`,
  `PaperLib.FormalGlueing.quotientMap_span_image_rightAlgebra_bijective`,
  `PaperLib.FormalGlueing.finiteType_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.finitePresentation_algebra_iff_baseChange_and_localized`.
* **Infinitesimal smoothness**:
  `PaperLib.FormalGlueing.formallyUnramified_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.unramified_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.etale_iff_baseChange_and_localized`,
  `PaperLib.FormalGlueing.smooth_iff_baseChange_and_localized`.
* **Adic completions & pair henselizations**:
  `PaperLib.AdicCompletion.quotientMap_bijective`,
  `PaperLib.AdicCompletion.quotientMap_span_bijective`,
  `PaperLib.AdicCompletion.flat_iff_adicCompletion_and_localized`,
  `PaperLib.AdicCompletion.faithfullyFlat_iff_adicCompletion_and_localized`,
  `PaperLib.AdicCompletion.finite_projective_iff_adicCompletion_and_localized`,
  `PaperLib.AdicCompletion.etale_iff_adicCompletion_and_localized`,
  `PaperLib.AdicCompletion.smooth_iff_adicCompletion_and_localized`,
  `PaperLib.Henselization.quotientMap_bijective`,
  `PaperLib.Henselization.quotientMap_span_bijective`,
  `PaperLib.Henselization.flat_iff_algebra_and_localized`,
  `PaperLib.Henselization.faithfullyFlat_iff_algebra_and_localized`,
  `PaperLib.Henselization.finite_projective_iff_algebra_and_localized`,
  `PaperLib.Henselization.etale_iff_algebra_and_localized`,
  `PaperLib.Henselization.smooth_iff_algebra_and_localized`.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura87] (1987), Cambridge University Press,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [A. Grothendieck and J. A. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][ega1_71] (1971), Grundlehren der Mathematischen Wissenschaften 166, Springer,
  ISBN 978-3-540-05113-8.
* [D. Ferrand, *Conducteur, descente et pincement*][ferrand03] (2003), Bulletin de la Société
  mathématique de France, doi:10.24033/bsmf.2455.

## Tags

formal glueing, flatness, faithful flatness, projective module, finite presentation, unramified,
étale, smooth, adic completion, henselization
-/

public section

open TensorProduct Function

namespace PaperLib

namespace FormalGlueing

section LocalizationHelpers

variable {R : Type*} [CommRing R]

private theorem localizedModule_equiv_comp_map {g : R}
    {N P : Type*} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
    (h : N →ₗ[R] P) :
    ⇑(LocalizedModule.equivTensorProduct (.powers g) P) ∘ ⇑(LocalizedModule.map (.powers g) h) =
      ⇑(h.baseChange (Localization.Away g)) ∘
        ⇑(LocalizedModule.equivTensorProduct (.powers g) N) := by
  funext z
  induction z using LocalizedModule.induction_on with
  | h n s =>
    simp only [Function.comp_apply, LocalizedModule.map_mk]
    rw [LocalizedModule.equivTensorProduct_apply_mk,
      LocalizedModule.equivTensorProduct_apply_mk, LinearMap.baseChange_tmul]

private theorem localizedModule_map_injective_iff_baseChange {g : R}
    {N P : Type*} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
    (h : N →ₗ[R] P) :
    Injective (LocalizedModule.map (.powers g) h) ↔
      Injective (h.baseChange (Localization.Away g)) := by
  rw [← (LocalizedModule.equivTensorProduct (.powers g) P).injective.of_comp_iff,
    localizedModule_equiv_comp_map, EquivLike.injective_comp]

private theorem localizedModule_map_surjective_iff_baseChange {g : R}
    {N P : Type*} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
    (h : N →ₗ[R] P) :
    Surjective (LocalizedModule.map (.powers g) h) ↔
      Surjective (h.baseChange (Localization.Away g)) := by
  rw [← EquivLike.comp_surjective _ (LocalizedModule.equivTensorProduct (.powers g) P),
    localizedModule_equiv_comp_map, EquivLike.surjective_comp]

end LocalizationHelpers

/-! ### Flatness, faithful flatness, and projective module detection -/

section ModulePermanence

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] {G : Finset R}

private theorem baseChange_lTensor_injective_of_flat
    (T : Type*) [CommRing T] [Algebra R T] [Module.Flat R T] [Module.Flat T (T ⊗[R] M)]
    {N P : Type*} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
    {f : N →ₗ[R] P} (hf : Injective f) :
    Injective ((f.lTensor M).baseChange T) := by
  have : Module.Flat R (T ⊗[R] M) := Module.Flat.trans R T (T ⊗[R] M)
  have hcomm : ((f.lTensor M).baseChange T).restrictScalars R =
      (TensorProduct.assoc R T M P).toLinearMap ∘ₗ
        f.lTensor (T ⊗[R] M) ∘ₗ (TensorProduct.assoc R T M N).symm.toLinearMap := by
    ext
    simp
  change Injective (((f.lTensor M).baseChange T).restrictScalars R)
  rw [hcomm]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.comp_injective,
    EquivLike.injective_comp]
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- **Joint formal-glueing detection of flatness.** If `R → S` is flat and induces a bijection
`R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, an `R`-module `M` is flat over `R` if and only if
`S ⊗[R] M` is flat over `S` and `Localization.Away g ⊗[R] M` is flat over `Localization.Away g`
for every `g ∈ G`. -/
theorem flat_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Module.Flat R M ↔ Module.Flat S (S ⊗[R] M) ∧
      ∀ g ∈ G, Module.Flat (Localization.Away g) (Localization.Away g ⊗[R] M) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  refine (f.lTensor M).injective_iff_baseChange_and_localized hG |>.mpr ⟨?_, fun g hg ↦ ?_⟩
  · exact baseChange_lTensor_injective_of_flat S hf
  · have := hloc g hg
    rw [localizedModule_map_injective_iff_baseChange]
    exact baseChange_lTensor_injective_of_flat (Localization.Away g) hf

private theorem subsingleton_tensorProduct_of_faithfullyFlat_baseChange
    (T : Type*) [CommRing T] [Algebra R T] [Module.FaithfullyFlat T (T ⊗[R] M)]
    {N : Type*} [AddCommGroup N] [Module R N] [Subsingleton (M ⊗[R] N)] :
    Subsingleton (T ⊗[R] N) := by
  have : Subsingleton (T ⊗[R] (M ⊗[R] N)) := inferInstance
  have : Subsingleton ((T ⊗[R] M) ⊗[R] N) := (TensorProduct.assoc R T M N).subsingleton
  have : Subsingleton ((T ⊗[R] M) ⊗[T] (T ⊗[R] N)) :=
    (AlgebraTensorModule.cancelBaseChange R T T (T ⊗[R] M) N).subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality T (T ⊗[R] M) (T ⊗[R] N)

/-- **Joint formal-glueing detection of faithful flatness.** If `R → S` is flat and induces a
bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, an `R`-module `M` is faithfully flat over `R`
if and only if `S ⊗[R] M` is faithfully flat over `S` and `Localization.Away g ⊗[R] M` is
faithfully flat over `Localization.Away g` for every `g ∈ G`. -/
theorem faithfullyFlat_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Module.FaithfullyFlat R M ↔ Module.FaithfullyFlat S (S ⊗[R] M) ∧
      ∀ g ∈ G, Module.FaithfullyFlat (Localization.Away g) (Localization.Away g ⊗[R] M) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  have hflat : Module.Flat R M := (flat_iff_baseChange_and_localized hG).mpr
    ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  rw [Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  refine ⟨hflat, fun N _ _ _ ↦ ?_⟩
  have : Subsingleton (S ⊗[R] N) :=
    subsingleton_tensorProduct_of_faithfullyFlat_baseChange (M := M) S
  refine TauCeti.subsingleton_of_baseChange_and_localized hG fun g hg ↦ ?_
  have := hloc g hg
  have : Subsingleton (Localization.Away g ⊗[R] N) :=
    subsingleton_tensorProduct_of_faithfullyFlat_baseChange (M := M) (Localization.Away g)
  exact (LocalizedModule.equivTensorProduct (.powers g) N).subsingleton

/-- **Joint formal-glueing detection of finitely presented projective modules.** If `R → S` is
flat and induces a bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, an `R`-module `M` is
finitely presented and projective over `R` if and only if `S ⊗[R] M` and every
`Localization.Away g ⊗[R] M` (`g ∈ G`) are finitely presented and projective. -/
theorem finitePresentation_projective_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    (Module.FinitePresentation R M ∧ Module.Projective R M) ↔
      (Module.FinitePresentation S (S ⊗[R] M) ∧ Module.Projective S (S ⊗[R] M)) ∧
        ∀ g ∈ G, Module.FinitePresentation (Localization.Away g) (Localization.Away g ⊗[R] M) ∧
          Module.Projective (Localization.Away g) (Localization.Away g ⊗[R] M) := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨inferInstance, inferInstance⟩, fun _ _ ↦
    ⟨inferInstance, inferInstance⟩⟩, ?_⟩
  rintro ⟨⟨hfpS, hprojS⟩, hloc⟩
  have hfp : Module.FinitePresentation R M :=
    (TauCeti.finitePresentation_iff_baseChange_and_localized hG).mpr
      ⟨hfpS, fun g hg ↦ (hloc g hg).1⟩
  have : Module.Flat R M := (flat_iff_baseChange_and_localized hG).mpr
    ⟨inferInstance, fun g hg ↦ by have := (hloc g hg).2; infer_instance⟩
  exact ⟨hfp, Module.Flat.projective_of_finitePresentation⟩

/-- **Joint formal-glueing detection of finitely generated projective modules.** If `R → S` is
flat and induces a bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, an `R`-module `M` is
finitely generated and projective over `R` if and only if `S ⊗[R] M` and every
`Localization.Away g ⊗[R] M` (`g ∈ G`) are finitely generated and projective. -/
theorem finite_projective_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    (Module.Finite R M ∧ Module.Projective R M) ↔
      (Module.Finite S (S ⊗[R] M) ∧ Module.Projective S (S ⊗[R] M)) ∧
        ∀ g ∈ G, Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] M) ∧
          Module.Projective (Localization.Away g) (Localization.Away g ⊗[R] M) := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨inferInstance, inferInstance⟩, fun _ _ ↦
    ⟨inferInstance, inferInstance⟩⟩, ?_⟩
  rintro ⟨⟨hfinS, hprojS⟩, hloc⟩
  have ⟨hfp, hproj⟩ : Module.FinitePresentation R M ∧ Module.Projective R M :=
    (finitePresentation_projective_iff_baseChange_and_localized hG).mpr
      ⟨⟨Module.finitePresentation_of_projective S (S ⊗[R] M), hprojS⟩, fun g hg ↦ by
        obtain ⟨_, _⟩ := hloc g hg
        exact ⟨Module.finitePresentation_of_projective _ _, ‹_›⟩⟩
  exact ⟨inferInstance, hproj⟩

end ModulePermanence

/-! ### Pushout persistence of flatness and closed-fibre bijectivity -/

section PushoutPair

variable {R P B : Type*} [CommRing R] [CommRing P] [CommRing B]
  [Algebra R P] [Algebra R B] [Algebra P B] [IsScalarTower R P B]

/-- If `R → S` induces a bijection `R ⧸ I → S ⧸ I S` and `B` is the pushout of `S` and `P` over
`R`, then `P → B` induces a bijection `P ⧸ I P → B ⧸ I B` on closed fibres. -/
theorem quotientMap_isPushout_bijective (S : Type*) [CommRing S] [Algebra R S]
    [Algebra S B] [IsScalarTower R S B] [Algebra.IsPushout R S P B] {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Bijective (Ideal.quotientMap
      ((I.map (algebraMap R P)).map (algebraMap P B))
      (algebraMap P B) Ideal.le_comap_map) := by
  have hPB : (I.map (algebraMap R P)).map (algebraMap P B) = I.map (algebraMap R B) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e0 : (R ⧸ I) ≃ₐ[R] (S ⧸ I.map (algebraMap R S)) :=
    AlgEquiv.ofBijective
      { toRingHom := Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map
        commutes' _ := rfl } hI
  let e1 : (P ⧸ I.map (algebraMap R P)) ≃ₐ[R] (R ⧸ I) ⊗[R] P :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor P I).restrictScalars R
  let e2 : (R ⧸ I) ⊗[R] P ≃ₐ[R] (S ⧸ I.map (algebraMap R S)) ⊗[R] P :=
    Algebra.TensorProduct.congr e0 AlgEquiv.refl
  let e3 : (S ⧸ I.map (algebraMap R S)) ⊗[R] P ≃ₐ[R]
      (S ⊗[R] P) ⧸ (I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] P)) :=
    Algebra.TensorProduct.quotientTensorEquiv R P S (I.map (algebraMap R S))
  let iso : S ⊗[R] P ≃ₐ[R] B := (Algebra.IsPushout.equiv R S P B).restrictScalars R
  have hiso : (I.map (algebraMap R P)).map (algebraMap P B) =
      ((I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] P))).map (↑iso : S ⊗[R] P →+* B) := by
    rw [hPB, Ideal.map_map, Ideal.map_map]
    congr 1
    ext r
    change algebraMap R B r = Algebra.IsPushout.equiv R S P B ((algebraMap R S r) ⊗ₜ[R] 1)
    simp [Algebra.IsPushout.equiv_tmul, ← IsScalarTower.algebraMap_apply]
  let e4 : ((S ⊗[R] P) ⧸ (I.map (algebraMap R S)).map (algebraMap S (S ⊗[R] P))) ≃ₐ[R]
      (B ⧸ (I.map (algebraMap R P)).map (algebraMap P B)) :=
    Ideal.quotientEquivAlg _ _ iso hiso
  let e := ((e1.trans e2).trans e3).trans e4
  have he : ⇑(Ideal.quotientMap ((I.map (algebraMap R P)).map (algebraMap P B))
      (algebraMap P B) Ideal.le_comap_map) = ⇑e := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (algebraMap P B p) =
      e4 (e3 (e2 (e1 (Ideal.Quotient.mk _ p))))
    have he1 : e1 (Ideal.Quotient.mk _ p) = 1 ⊗ₜ[R] p := rfl
    have he2 : e2 (1 ⊗ₜ[R] p) = 1 ⊗ₜ[R] p := by simp [e2]
    have he3 : e3 (1 ⊗ₜ[R] p) = Ideal.Quotient.mk _ (1 ⊗ₜ[R] p) := rfl
    rw [he1, he2, he3]
    simp [e4, iso, Algebra.IsPushout.equiv_tmul]
  rw [he]
  exact e.bijective

/-- Finset-span form of `PaperLib.FormalGlueing.quotientMap_isPushout_bijective` modulo
`G.image (algebraMap R P)`. -/
theorem quotientMap_span_image_isPushout_bijective [DecidableEq P]
    (S : Type*) [CommRing S] [Algebra R S]
    [Algebra S B] [IsScalarTower R S B] [Algebra.IsPushout R S P B] {G : Finset R}
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Bijective (Ideal.quotientMap
      ((Ideal.span ((G.image (algebraMap R P) : Finset P) : Set P)).map (algebraMap P B))
      (algebraMap P B) Ideal.le_comap_map) := by
  have hspan : Ideal.span ((G.image (algebraMap R P) : Finset P) : Set P) =
      (Ideal.span (G : Set R)).map (algebraMap R P) := by
    rw [Finset.coe_image, Ideal.map_span]
  rw [hspan]
  exact quotientMap_isPushout_bijective S hG

end PushoutPair

section RightAlgebraPair

variable {R S P : Type*} [CommRing R] [CommRing S] [CommRing P] [Algebra R S] [Algebra R P]

/-- For a flat `R`-algebra `S` and any commutative `R`-algebra `P`, `S ⊗[R] P` is flat over `P`
via `Algebra.TensorProduct.rightAlgebra`. -/
theorem flat_rightAlgebra [Module.Flat R S] :
    let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
    Module.Flat P (S ⊗[R] P) := by
  let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  exact Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight R P S).symm.toLinearEquiv

/-- If `R → S` induces a bijection `R ⧸ I → S ⧸ I S`, then for any commutative `R`-algebra `P`,
`P → S ⊗[R] P` (via `Algebra.TensorProduct.rightAlgebra`) induces a bijection
`P ⧸ I P → (S ⊗[R] P) ⧸ I (S ⊗[R] P)`. -/
theorem quotientMap_rightAlgebra_bijective {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
    Bijective (Ideal.quotientMap
      ((I.map (algebraMap R P)).map (algebraMap P (S ⊗[R] P)))
      (algebraMap P (S ⊗[R] P)) Ideal.le_comap_map) := by
  let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R P (S ⊗[R] P) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsPushout R P S (S ⊗[R] P) :=
    (Algebra.IsPushout.comm (R := R) (S := S) (R' := P) (S' := S ⊗[R] P)).mp inferInstance
  exact quotientMap_isPushout_bijective S hI

/-- If `(R → S, G)` satisfies the closed-fibre bijection `R ⧸ (G) ≃ S ⧸ (G)S`, then for any
commutative `R`-algebra `P`, `(P → S ⊗[R] P, G.image (algebraMap R P))` satisfies the induced
closed-fibre bijection `P ⧸ (G)P ≃ (S ⊗[R] P) ⧸ (G)(S ⊗[R] P)`. -/
theorem quotientMap_span_image_rightAlgebra_bijective [DecidableEq P] {G : Finset R}
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
    Bijective (Ideal.quotientMap
      ((Ideal.span ((G.image (algebraMap R P) : Finset P) : Set P)).map
        (algebraMap P (S ⊗[R] P)))
      (algebraMap P (S ⊗[R] P)) Ideal.le_comap_map) := by
  let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R P (S ⊗[R] P) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsPushout R P S (S ⊗[R] P) :=
    (Algebra.IsPushout.comm (R := R) (S := S) (R' := P) (S' := S ⊗[R] P)).mp inferInstance
  exact quotientMap_span_image_isPushout_bijective S hG

end RightAlgebraPair

/-! ### Finite-type, finitely presented, unramified, étale, and smooth algebra detection -/

section AlgebraPermanence

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Module.Flat R S] {G : Finset R}

private theorem baseChange_algHom_surjective_of_tensorMap
    (T : Type*) [CommRing T] [Algebra R T] {B : Type*} [CommRing B] [Algebra R B]
    {f : B →ₐ[R] A} (hf : Surjective (Algebra.TensorProduct.map (AlgHom.id T T) f)) :
    Surjective (f.toLinearMap.baseChange T) := by
  intro y
  obtain ⟨z, rfl⟩ := hf y
  refine ⟨z, ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul t b => simp
  | add _ _ hx hy => simp [hx, hy]

/-- **Joint formal-glueing detection of finite-type algebras.** If `R → S` is flat and induces a
bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, a commutative `R`-algebra `A` is of finite type
over `R` if and only if `S ⊗[R] A` is of finite type over `S` and `Localization.Away g ⊗[R] A` is
of finite type over `Localization.Away g` for every `g ∈ G`. -/
theorem finiteType_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Algebra.FiniteType R A ↔ Algebra.FiniteType S (S ⊗[R] A) ∧
      ∀ g ∈ G, Algebra.FiniteType (Localization.Away g) (Localization.Away g ⊗[R] A) := by
  classical
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  obtain ⟨sS, hsS⟩ := Algebra.FiniteType.out (R := S) (A := S ⊗[R] A)
  have hexS (x : sS) := TensorProduct.exists_sum_tmul_eq x.1
  choose kS tS aS haS using hexS
  have hexLoc (g : G) : ∃ s : Finset (Localization.Away g.1 ⊗[R] A),
      Algebra.adjoin (Localization.Away g.1) (s : Set (Localization.Away g.1 ⊗[R] A)) = ⊤ := by
    have := hloc g.1 g.2
    exact Algebra.FiniteType.out
  choose sLoc hsLoc using hexLoc
  have hexL (p : Σ g : G, sLoc g) := TensorProduct.exists_sum_tmul_eq p.2.1
  choose kL tL aL haL using hexL
  let ι := (Σ x : sS, Fin (kS x)) ⊕ (Σ p : (Σ g : G, sLoc g), Fin (kL p))
  let val : ι → A := Sum.elim (fun ⟨x, i⟩ ↦ aS x i) (fun ⟨p, i⟩ ↦ aL p i)
  let f : MvPolynomial ι R →ₐ[R] A := MvPolynomial.aeval val
  refine Algebra.FiniteType.of_surjective f ?_
  refine (f.toLinearMap.surjective_iff_baseChange_and_localized hG).mpr ⟨?_, fun g hg ↦ ?_⟩
  · apply baseChange_algHom_surjective_of_tensorMap S
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hsS, Algebra.adjoin_le_iff]
    intro x hx
    let i : sS := ⟨x, hx⟩
    refine ⟨∑ j : Fin (kS i), tS i j ⊗ₜ MvPolynomial.X (Sum.inl ⟨i, j⟩), ?_⟩
    simp [f, val, ← haS i, i]
  · rw [localizedModule_map_surjective_iff_baseChange]
    apply baseChange_algHom_surjective_of_tensorMap (Localization.Away g)
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hsLoc ⟨g, hg⟩, Algebra.adjoin_le_iff]
    intro x hx
    let p : Σ g' : G, sLoc g' := ⟨⟨g, hg⟩, ⟨x, hx⟩⟩
    refine ⟨∑ j : Fin (kL p), tL p j ⊗ₜ MvPolynomial.X (Sum.inr ⟨p, j⟩), ?_⟩
    simp [f, val, ← haL p, p]

private theorem finite_tensorProduct_ideal_of_fg_map {P B : Type*} [CommRing P] [CommRing B]
    [Algebra P B] [Module.Flat P B] {I : Ideal P} (hI : (I.map (algebraMap P B)).FG) :
    Module.Finite B (B ⊗[P] ↥I) := by
  let f : B ⊗[P] ↥I →ₗ[B] B :=
    (AlgebraTensorModule.rid P B B).toLinearMap ∘ₗ I.subtype.baseChange B
  have hf : Injective f :=
    (AlgebraTensorModule.rid P B B).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype)
  have hrange : I.map (algebraMap P B) = LinearMap.range f := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact ⟨1 ⊗ₜ ⟨x, hx⟩, by simp [f, Algebra.smul_def]⟩
    · rintro - ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
      | tmul b x =>
        simpa [f, Algebra.smul_def] using
          Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem (algebraMap P B) x.2)
  let e : B ⊗[P] ↥I ≃ₗ[B] ↥(I.map (algebraMap P B)) :=
    LinearEquiv.ofInjective f hf ≪≫ₗ LinearEquiv.ofEq _ _ hrange.symm
  rwa [Module.Finite.equiv_iff e, Module.Finite.iff_fg]

private theorem finite_baseChange_of_algEquiv {P B₁ B₂ M : Type*} [CommRing P]
    [CommRing B₁] [CommRing B₂] [Algebra P B₁] [Algebra P B₂]
    [AddCommGroup M] [Module P M] (e : B₁ ≃ₐ[P] B₂) [h : Module.Finite B₂ (B₂ ⊗[P] M)] :
    Module.Finite B₁ (B₁ ⊗[P] M) := by
  classical
  obtain ⟨s, hs⟩ := h
  let φ : B₂ ⊗[P] M →ₗ[P] B₁ ⊗[P] M := TensorProduct.map e.symm.toLinearMap LinearMap.id
  let ψ : B₁ ⊗[P] M →ₗ[P] B₂ ⊗[P] M := TensorProduct.map e.toLinearMap LinearMap.id
  have hφψ (z : B₁ ⊗[P] M) : φ (ψ z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul b m => simp [φ, ψ]
    | add _ _ hx hy => simp [map_add, hx, hy]
  have hsmul (c : B₂) (u : B₂ ⊗[P] M) : φ (c • u) = e.symm c • φ u := by
    induction u using TensorProduct.inductionOn with
    | tmul b m => simp [φ, smul_tmul']
    | add _ _ hx hy => simp [smul_add, map_add, hx, hy]
  refine ⟨s.image φ, eq_top_iff.mpr fun z _ ↦ ?_⟩
  rw [← hφψ z]
  have hz : ψ z ∈ Submodule.span B₂ (s : Set (B₂ ⊗[P] M)) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hy))) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [hsmul]; exact Submodule.smul_mem _ _ hu) hz

private theorem flat_baseChange_of_algEquiv {P B₁ B₂ M : Type*} [CommRing P]
    [CommRing B₁] [CommRing B₂] [Algebra P B₁] [Algebra P B₂]
    [AddCommGroup M] [Module P M] (e : B₁ ≃ₐ[P] B₂) [Module.Flat B₂ (B₂ ⊗[P] M)] :
    Module.Flat B₁ (B₁ ⊗[P] M) := by
  let _ : Algebra B₁ B₂ := e.toAlgHom.toAlgebra
  have : IsScalarTower P B₁ B₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ (e.commutes _).symm
  have : Module.FaithfullyFlat B₁ B₂ :=
    Module.FaithfullyFlat.of_linearEquiv B₁ B₁
      { e.symm.toAddEquiv with
        map_smul' c x := by
          change e.symm (e c * x) = c * e.symm x
          rw [map_mul, e.symm_apply_apply] }
  let eqv : B₂ ⊗[B₁] (B₁ ⊗[P] M) ≃ₗ[B₂] B₂ ⊗[P] M :=
    AlgebraTensorModule.cancelBaseChange P B₁ B₂ B₂ M
  have : Module.Flat B₂ (B₂ ⊗[B₁] (B₁ ⊗[P] M)) := Module.Flat.of_linearEquiv eqv
  exact Module.Flat.of_flat_tensorProduct B₁ (B₁ ⊗[P] M) B₂

private theorem finite_ker_of_finitePresentation_baseChange
    (T : Type*) [CommRing T] [Algebra R T] [Module.Flat R T]
    [Algebra.FinitePresentation T (T ⊗[R] A)] {n : ℕ}
    {f : MvPolynomial (Fin n) R →ₐ[R] A} (hf : Surjective f) :
    let _ : Algebra (MvPolynomial (Fin n) R) (T ⊗[R] MvPolynomial (Fin n) R) :=
      Algebra.TensorProduct.rightAlgebra
    Module.Finite (T ⊗[R] MvPolynomial (Fin n) R)
      ((T ⊗[R] MvPolynomial (Fin n) R) ⊗[MvPolynomial (Fin n) R]
        ↥(RingHom.ker f.toRingHom)) := by
  let P := MvPolynomial (Fin n) R
  let _ : Algebra P (T ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat P (T ⊗[R] P) := flat_rightAlgebra
  let fT : T ⊗[R] P →ₐ[T] T ⊗[R] A := Algebra.TensorProduct.map (AlgHom.id T T) f
  have hfT : Surjective fT := Algebra.FiniteType.baseChangeAux_surj T hf
  have hker_fg : (RingHom.ker fT.toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective fT hfT
  have hmap : (RingHom.ker f.toRingHom).map (algebraMap P (T ⊗[R] P)) =
      RingHom.ker fT.toRingHom :=
    (Algebra.TensorProduct.lTensor_ker f hf).symm
  exact finite_tensorProduct_ideal_of_fg_map (hmap ▸ hker_fg)

/-- **Joint formal-glueing detection of finitely presented algebras.** If `R → S` is flat and
induces a bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, a commutative `R`-algebra `A` is of
finite presentation over `R` if and only if `S ⊗[R] A` is of finite presentation over `S` and
`Localization.Away g ⊗[R] A` is of finite presentation over `Localization.Away g` for every
`g ∈ G`. -/
theorem finitePresentation_algebra_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Algebra.FinitePresentation R A ↔ Algebra.FinitePresentation S (S ⊗[R] A) ∧
      ∀ g ∈ G, Algebra.FinitePresentation (Localization.Away g) (Localization.Away g ⊗[R] A) := by
  classical
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  have hft : Algebra.FiniteType R A := (finiteType_iff_baseChange_and_localized hG).mpr
    ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let P := MvPolynomial (Fin n) R
  let _ : Algebra P (S ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat P (S ⊗[R] P) := flat_rightAlgebra
  have hGP : Bijective (Ideal.quotientMap
      ((Ideal.span ((G.image (algebraMap R P) : Finset P) : Set P)).map
        (algebraMap P (S ⊗[R] P)))
      (algebraMap P (S ⊗[R] P)) Ideal.le_comap_map) :=
    quotientMap_span_image_rightAlgebra_bijective hG
  have hfin : Module.Finite P ↥(RingHom.ker f.toRingHom) := by
    refine (TauCeti.finite_iff_baseChange_and_localized hGP).mpr ⟨?_, fun p hp ↦ ?_⟩
    · exact finite_ker_of_finitePresentation_baseChange S hf
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      have := hloc g hg
      let _ : Algebra P (Localization.Away g ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
      have : Module.Finite (Localization.Away g ⊗[R] P)
          ((Localization.Away g ⊗[R] P) ⊗[P] ↥(RingHom.ker f.toRingHom)) :=
        finite_ker_of_finitePresentation_baseChange (Localization.Away g) hf
      let e : Localization.Away (algebraMap R P g) ≃ₐ[P] Localization.Away g ⊗[R] P :=
        (IsLocalization.Away.tensorRightEquiv P g (Localization.Away g)).symm
      exact finite_baseChange_of_algEquiv e
  exact Algebra.FinitePresentation.of_surjective hf (Module.Finite.iff_fg.mp hfin)

/-- **Joint formal-glueing detection of formally unramified algebras.** If `R → S` is flat and
induces a bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, a commutative `R`-algebra `A` is
formally unramified over `R` if and only if `S ⊗[R] A` and every `Localization.Away g ⊗[R] A`
(`g ∈ G`) are formally unramified. -/
theorem formallyUnramified_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Algebra.FormallyUnramified R A ↔ Algebra.FormallyUnramified S (S ⊗[R] A) ∧
      ∀ g ∈ G, Algebra.FormallyUnramified (Localization.Away g) (Localization.Away g ⊗[R] A) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  let _ : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Subsingleton (S ⊗[R] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R S A (S ⊗[R] A)).subsingleton
  refine ⟨TauCeti.subsingleton_of_baseChange_and_localized hG fun g hg ↦ ?_⟩
  have := hloc g hg
  let _ : Algebra A (Localization.Away g ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Subsingleton (Localization.Away g ⊗[R] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R (Localization.Away g) A
      (Localization.Away g ⊗[R] A)).subsingleton
  exact (LocalizedModule.isBaseChange (.powers g) Ω[A⁄R]).equiv.symm.subsingleton

/-- **Joint formal-glueing detection of unramified algebras.** If `R → S` is flat and induces a
bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, a commutative `R`-algebra `A` is unramified over
`R` if and only if `S ⊗[R] A` and every `Localization.Away g ⊗[R] A` (`g ∈ G`) are unramified. -/
theorem unramified_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Algebra.Unramified R A ↔ Algebra.Unramified S (S ⊗[R] A) ∧
      ∀ g ∈ G, Algebra.Unramified (Localization.Away g) (Localization.Away g ⊗[R] A) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  have hfu : Algebra.FormallyUnramified R A :=
    (formallyUnramified_iff_baseChange_and_localized hG).mpr
      ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  have hft : Algebra.FiniteType R A := (finiteType_iff_baseChange_and_localized hG).mpr
    ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  exact ⟨hfu, hft⟩

/-- **Joint formal-glueing detection of étale algebras.** If `R → S` is flat and induces a
bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, a commutative `R`-algebra `A` is étale over `R`
(without module-finiteness assumptions) if and only if `S ⊗[R] A` and every
`Localization.Away g ⊗[R] A` (`g ∈ G`) are étale. -/
theorem etale_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Algebra.Etale R A ↔ Algebra.Etale S (S ⊗[R] A) ∧
      ∀ g ∈ G, Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] A) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  have hfe : Algebra.FormallyEtale R A :=
    (TauCeti.formallyEtale_iff_baseChange_and_localized hG).mpr
      ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  have hfp : Algebra.FinitePresentation R A :=
    (finitePresentation_algebra_iff_baseChange_and_localized hG).mpr
      ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  exact ⟨hfe, hfp⟩

private theorem flat_kaehler_of_formallySmooth_baseChange
    (T : Type*) [CommRing T] [Algebra R T] [Algebra.FormallySmooth T (T ⊗[R] A)] :
    let _ : Algebra A (T ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    Module.Flat (T ⊗[R] A) ((T ⊗[R] A) ⊗[A] Ω[A⁄R]) := by
  let _ : Algebra A (T ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R A (T ⊗[R] A) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsPushout R A T (T ⊗[R] A) :=
    (Algebra.IsPushout.comm (R := R) (S := T) (R' := A) (S' := T ⊗[R] A)).mp inferInstance
  let e : (T ⊗[R] A) ⊗[A] Ω[A⁄R] ≃ₗ[T ⊗[R] A] Ω[T ⊗[R] A⁄T] :=
    KaehlerDifferential.tensorKaehlerEquiv R T A (T ⊗[R] A)
  exact Module.Flat.of_linearEquiv e

/-- **Joint formal-glueing detection of smooth algebras.** If `R → S` is flat and induces a
bijection `R ⧸ (G) → S ⧸ (G)S` for `G : Finset R`, a commutative `R`-algebra `A` is smooth over `R`
if and only if `S ⊗[R] A` and every `Localization.Away g ⊗[R] A` (`g ∈ G`) are smooth. -/
theorem smooth_iff_baseChange_and_localized
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map)) :
    Algebra.Smooth R A ↔ Algebra.Smooth S (S ⊗[R] A) ∧
      ∀ g ∈ G, Algebra.Smooth (Localization.Away g) (Localization.Away g ⊗[R] A) := by
  classical
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩, ?_⟩
  rintro ⟨hS, hloc⟩
  have hfp : Algebra.FinitePresentation R A :=
    (finitePresentation_algebra_iff_baseChange_and_localized hG).mpr
      ⟨inferInstance, fun g hg ↦ by have := hloc g hg; infer_instance⟩
  have hH1 : Subsingleton (Algebra.H1Cotangent R A) := by
    have : Subsingleton (S ⊗[R] Algebra.H1Cotangent R A) :=
      (Algebra.tensorH1CotangentOfFlat R A S).subsingleton
    refine TauCeti.subsingleton_of_baseChange_and_localized hG fun g hg ↦ ?_
    have := hloc g hg
    have : Subsingleton (Localization.Away g ⊗[R] Algebra.H1Cotangent R A) :=
      (Algebra.tensorH1CotangentOfFlat R A (Localization.Away g)).subsingleton
    exact (LocalizedModule.isBaseChange (.powers g)
      (Algebra.H1Cotangent R A)).equiv.symm.subsingleton
  let _ : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat A (S ⊗[R] A) := flat_rightAlgebra
  have hGA : Bijective (Ideal.quotientMap
      ((Ideal.span ((G.image (algebraMap R A) : Finset A) : Set A)).map
        (algebraMap A (S ⊗[R] A)))
      (algebraMap A (S ⊗[R] A)) Ideal.le_comap_map) :=
    quotientMap_span_image_rightAlgebra_bijective hG
  have hΩflat : Module.Flat A Ω[A⁄R] := by
    refine (flat_iff_baseChange_and_localized hGA).mpr ⟨?_, fun a ha ↦ ?_⟩
    · exact flat_kaehler_of_formallySmooth_baseChange S
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
      have := hloc g hg
      let _ : Algebra A (Localization.Away g ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
      have : Module.Flat (Localization.Away g ⊗[R] A)
          ((Localization.Away g ⊗[R] A) ⊗[A] Ω[A⁄R]) :=
        flat_kaehler_of_formallySmooth_baseChange (Localization.Away g)
      let e : Localization.Away (algebraMap R A g) ≃ₐ[A] Localization.Away g ⊗[R] A :=
        (IsLocalization.Away.tensorRightEquiv A g (Localization.Away g)).symm
      exact flat_baseChange_of_algEquiv e
  have : Algebra.FormallySmooth R A := ⟨Module.Flat.projective_of_finitePresentation, hH1⟩
  exact ⟨‹_›, hfp⟩

end AlgebraPermanence

end FormalGlueing

/-! ### Instantiation to Noetherian adic completions -/

namespace AdicCompletion

section AdicGlueing

variable {R : Type*} [CommRing R]

/-- For a finitely generated ideal `I` of `R`, `R → AdicCompletion I R` induces a bijection
`R ⧸ I → AdicCompletion I R ⧸ I (AdicCompletion I R)` on closed fibres. -/
theorem quotientMap_bijective {I : Ideal R} (hfg : I.FG) :
    Bijective (Ideal.quotientMap (I.map (algebraMap R (AdicCompletion I R)))
      (algebraMap R (AdicCompletion I R)) Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hx' : algebraMap R (AdicCompletion I R) x ∈
        (I ^ 1).map (algebraMap R (AdicCompletion I R)) := by
      simpa only [pow_one] using Ideal.mem_comap.mp hx
    simpa only [pow_one] using (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp hx'
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg 1 x
    rw [pow_one] at hy
    exact ⟨Ideal.Quotient.mk _ y, (Ideal.Quotient.eq.mpr hy).symm⟩

/-- For `G : Finset R` with `I = Ideal.span (G : Set R)`, `R → AdicCompletion I R` induces a
bijection on closed fibres modulo `I`. -/
theorem quotientMap_span_bijective (G : Finset R) :
    Bijective (Ideal.quotientMap
      ((Ideal.span (G : Set R)).map (algebraMap R (AdicCompletion (Ideal.span (G : Set R)) R)))
      (algebraMap R (AdicCompletion (Ideal.span (G : Set R)) R)) Ideal.le_comap_map) :=
  quotientMap_bijective ⟨G, rfl⟩

variable [IsNoetherianRing R] (G : Finset R)

/-- Over a Noetherian ring `R`, `Module.Flat` is jointly detected on `AdicCompletion` and `R_g`. -/
theorem flat_iff_adicCompletion_and_localized {M : Type*} [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      Module.Flat (AdicCompletion (Ideal.span (G : Set R)) R)
        (AdicCompletion (Ideal.span (G : Set R)) R ⊗[R] M) ∧
        ∀ g ∈ G, Module.Flat (Localization.Away g) (Localization.Away g ⊗[R] M) :=
  FormalGlueing.flat_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over Noetherian `R`, `Module.FaithfullyFlat` is detected on `AdicCompletion` and `R_g`. -/
theorem faithfullyFlat_iff_adicCompletion_and_localized {M : Type*} [AddCommGroup M] [Module R M] :
    Module.FaithfullyFlat R M ↔
      Module.FaithfullyFlat (AdicCompletion (Ideal.span (G : Set R)) R)
        (AdicCompletion (Ideal.span (G : Set R)) R ⊗[R] M) ∧
        ∀ g ∈ G, Module.FaithfullyFlat (Localization.Away g) (Localization.Away g ⊗[R] M) :=
  FormalGlueing.faithfullyFlat_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over a Noetherian ring `R`, finite projectivity is detected on `AdicCompletion` and `R_g`. -/
theorem finite_projective_iff_adicCompletion_and_localized
    {M : Type*} [AddCommGroup M] [Module R M] :
    (Module.Finite R M ∧ Module.Projective R M) ↔
      (Module.Finite (AdicCompletion (Ideal.span (G : Set R)) R)
          (AdicCompletion (Ideal.span (G : Set R)) R ⊗[R] M) ∧
        Module.Projective (AdicCompletion (Ideal.span (G : Set R)) R)
          (AdicCompletion (Ideal.span (G : Set R)) R ⊗[R] M)) ∧
        ∀ g ∈ G, Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] M) ∧
          Module.Projective (Localization.Away g) (Localization.Away g ⊗[R] M) :=
  FormalGlueing.finite_projective_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over a Noetherian ring `R`, `Algebra.Etale` is detected on `AdicCompletion` and `R_g`. -/
theorem etale_iff_adicCompletion_and_localized {A : Type*} [CommRing A] [Algebra R A] :
    Algebra.Etale R A ↔
      Algebra.Etale (AdicCompletion (Ideal.span (G : Set R)) R)
        (AdicCompletion (Ideal.span (G : Set R)) R ⊗[R] A) ∧
        ∀ g ∈ G, Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] A) :=
  FormalGlueing.etale_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over a Noetherian ring `R`, `Algebra.Smooth` is detected on `AdicCompletion` and `R_g`. -/
theorem smooth_iff_adicCompletion_and_localized {A : Type*} [CommRing A] [Algebra R A] :
    Algebra.Smooth R A ↔
      Algebra.Smooth (AdicCompletion (Ideal.span (G : Set R)) R)
        (AdicCompletion (Ideal.span (G : Set R)) R ⊗[R] A) ∧
        ∀ g ∈ G, Algebra.Smooth (Localization.Away g) (Localization.Away g ⊗[R] A) :=
  FormalGlueing.smooth_iff_baseChange_and_localized (quotientMap_span_bijective G)

end AdicGlueing

end AdicCompletion

/-! ### Instantiation to general pair henselizations (without Noetherianity) -/

namespace Henselization

section HenselizationGlueing

universe u

variable {R : Type u} [CommRing R]

/-- For any ideal `I` of a commutative ring `R`, `R → TauCeti.Henselization.algebra I` induces a
bijection `Ideal.quotientMap (I.map ...) (algebraMap R (TauCeti.Henselization.algebra I))` on
closed fibres. -/
theorem quotientMap_bijective (I : Ideal R) :
    Bijective (Ideal.quotientMap (I.map (algebraMap R (TauCeti.Henselization.algebra I)))
      (algebraMap R (TauCeti.Henselization.algebra I)) Ideal.le_comap_map) := by
  have heq : Ideal.quotientMap (I.map (algebraMap R (TauCeti.Henselization.algebra I)))
      (algebraMap R (TauCeti.Henselization.algebra I)) Ideal.le_comap_map =
        TauCeti.Henselization.reducedMap I (TauCeti.Henselization.algebra I) := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp [TauCeti.Henselization.reducedMap_mk]
  rw [heq]
  exact TauCeti.Henselization.quotient_bijective I

/-- Finset-span form of `PaperLib.Henselization.quotientMap_bijective` for `G : Finset R`. -/
theorem quotientMap_span_bijective (G : Finset R) :
    Bijective (Ideal.quotientMap
      ((Ideal.span (G : Set R)).map
        (algebraMap R (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))))
      (algebraMap R (TauCeti.Henselization.algebra (Ideal.span (G : Set R))))
      Ideal.le_comap_map) :=
  quotientMap_bijective (Ideal.span (G : Set R))

variable (G : Finset R)

/-- Over any commutative ring `R`, `Module.Flat` is detected on `R^{h,I}` and `R_g`. -/
theorem flat_iff_algebra_and_localized {M : Type*} [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      Module.Flat (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))
        (TauCeti.Henselization.algebra (Ideal.span (G : Set R)) ⊗[R] M) ∧
        ∀ g ∈ G, Module.Flat (Localization.Away g) (Localization.Away g ⊗[R] M) :=
  FormalGlueing.flat_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over any commutative ring `R`, `Module.FaithfullyFlat` is detected on `R^{h,I}` and `R_g`. -/
theorem faithfullyFlat_iff_algebra_and_localized {M : Type*} [AddCommGroup M] [Module R M] :
    Module.FaithfullyFlat R M ↔
      Module.FaithfullyFlat (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))
        (TauCeti.Henselization.algebra (Ideal.span (G : Set R)) ⊗[R] M) ∧
        ∀ g ∈ G, Module.FaithfullyFlat (Localization.Away g) (Localization.Away g ⊗[R] M) :=
  FormalGlueing.faithfullyFlat_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over any commutative ring `R`, finite projectivity is detected on `R^{h,I}` and `R_g`. -/
theorem finite_projective_iff_algebra_and_localized {M : Type*} [AddCommGroup M] [Module R M] :
    (Module.Finite R M ∧ Module.Projective R M) ↔
      (Module.Finite (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))
          (TauCeti.Henselization.algebra (Ideal.span (G : Set R)) ⊗[R] M) ∧
        Module.Projective (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))
          (TauCeti.Henselization.algebra (Ideal.span (G : Set R)) ⊗[R] M)) ∧
        ∀ g ∈ G, Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] M) ∧
          Module.Projective (Localization.Away g) (Localization.Away g ⊗[R] M) :=
  FormalGlueing.finite_projective_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over any commutative ring `R`, `Algebra.Etale` is detected on `R^{h,I}` and `R_g`. -/
theorem etale_iff_algebra_and_localized {A : Type*} [CommRing A] [Algebra R A] :
    Algebra.Etale R A ↔
      Algebra.Etale (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))
        (TauCeti.Henselization.algebra (Ideal.span (G : Set R)) ⊗[R] A) ∧
        ∀ g ∈ G, Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] A) :=
  FormalGlueing.etale_iff_baseChange_and_localized (quotientMap_span_bijective G)

/-- Over any commutative ring `R`, `Algebra.Smooth` is detected on `R^{h,I}` and `R_g`. -/
theorem smooth_iff_algebra_and_localized {A : Type*} [CommRing A] [Algebra R A] :
    Algebra.Smooth R A ↔
      Algebra.Smooth (TauCeti.Henselization.algebra (Ideal.span (G : Set R)))
        (TauCeti.Henselization.algebra (Ideal.span (G : Set R)) ⊗[R] A) ∧
        ∀ g ∈ G, Algebra.Smooth (Localization.Away g) (Localization.Away g ⊗[R] A) :=
  FormalGlueing.smooth_iff_baseChange_and_localized (quotientMap_span_bijective G)

end HenselizationGlueing

end Henselization

/-! ### Non-vacuity and sharpness witnesses over `ℤ` at `G = {2}` -/

namespace FormalGlueing

section Witnesses

private theorem nontrivial_quotient_span_two_int :
    Nontrivial (ℤ ⧸ Ideal.span (({2} : Finset ℤ) : Set ℤ)) := by
  refine ⟨Ideal.Quotient.mk _ 0, Ideal.Quotient.mk _ 1, fun h ↦ ?_⟩
  have hmem : (0 : ℤ) - 1 ∈ Ideal.span (({2} : Finset ℤ) : Set ℤ) := Ideal.Quotient.eq.mp h
  rw [Finset.coe_singleton, Ideal.mem_span_singleton] at hmem
  omega

private theorem nontrivial_adicCompletion_span_two_int :
    Nontrivial (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ) := by
  let I : Ideal ℤ := Ideal.span (({2} : Finset ℤ) : Set ℤ)
  have : Nontrivial (ℤ ⧸ I) := nontrivial_quotient_span_two_int
  have : Nontrivial (AdicCompletion I ℤ ⧸ I.map (algebraMap ℤ (AdicCompletion I ℤ))) :=
    (Equiv.ofBijective _ (AdicCompletion.quotientMap_span_bijective {2})).symm.nontrivial
  exact (Ideal.Quotient.mk_surjective (I := I.map (algebraMap ℤ (AdicCompletion I ℤ)))).nontrivial

private theorem nontrivial_henselization_span_two_int :
    Nontrivial (TauCeti.Henselization.algebra (Ideal.span (({2} : Finset ℤ) : Set ℤ))) := by
  let I : Ideal ℤ := Ideal.span (({2} : Finset ℤ) : Set ℤ)
  have : Nontrivial (ℤ ⧸ I) := nontrivial_quotient_span_two_int
  have : Nontrivial (TauCeti.Henselization.algebra I ⧸ TauCeti.Henselization.extended I) :=
    (Equiv.ofBijective _ (TauCeti.Henselization.quotient_bijective I)).symm.nontrivial
  exact (Ideal.Quotient.mk_surjective (I := TauCeti.Henselization.extended I)).nontrivial

private theorem flat_away_tensor_of_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {g : R} (hg : ∀ m : M, g • m = 0) :
    Module.Flat (Localization.Away g) (Localization.Away g ⊗[R] M) := by
  have : Subsingleton (LocalizedModule (.powers g) M) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rw [← LocalizedModule.zero_mk 1]
      refine LocalizedModule.mk_eq.mpr ⟨⟨g, Submonoid.mem_powers g⟩, ?_⟩
      simp only [Submonoid.mk_smul, smul_zero, one_smul, hg]
  have : Subsingleton (Localization.Away g ⊗[R] M) :=
    (LocalizedModule.equivTensorProduct (.powers g) M).symm.subsingleton
  exact Module.Flat.of_free

private theorem not_flat_of_two_zsmul_eq_zero {M : Type*} [AddCommGroup M] [Nontrivial M]
    (h2 : ∀ m : M, (2 : ℤ) • m = 0) : ¬ Module.Flat ℤ M := by
  intro hflat
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (LinearMap.mulLeft ℤ (2 : ℤ)) (mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0))
  have hzero : LinearMap.rTensor M (LinearMap.mulLeft ℤ (2 : ℤ)) ((1 : ℤ) ⊗ₜ[ℤ] m) = 0 := by
    have htmul : ((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] m = 0 := by
      rw [TensorProduct.smul_tmul (R := ℤ), h2 m, tmul_zero]
    simpa using htmul
  have h10 : ((1 : ℤ) ⊗ₜ[ℤ] m) = 0 := (injective_iff_map_eq_zero _).mp hinj _ hzero
  exact hm (by simpa using congrArg (TensorProduct.lid ℤ M) h10)

private theorem not_flat_adicCompletion_span_two_zmod_two :
    Nontrivial (ZMod 2) ∧ ¬ Module.Flat ℤ (ZMod 2) ∧
      ¬ Module.Flat (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ)
        (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ ⊗[ℤ] ZMod 2) := by
  have hnf : ¬ Module.Flat ℤ (ZMod 2) :=
    not_flat_of_two_zsmul_eq_zero fun m ↦ by revert m; decide
  refine ⟨inferInstance, hnf, fun hS ↦ hnf ?_⟩
  refine (AdicCompletion.flat_iff_adicCompletion_and_localized ({2} : Finset ℤ)
    (M := ZMod 2)).mpr ⟨hS, fun g hg ↦ ?_⟩
  rw [Finset.mem_singleton.mp hg]
  exact flat_away_tensor_of_smul_eq_zero (R := ℤ) (M := ZMod 2) fun m ↦ by revert m; decide

private theorem smooth_adicCompletion_span_two_mvPolynomial :
    Nontrivial (MvPolynomial Unit ℤ) ∧
      Algebra.Smooth ℤ (MvPolynomial Unit ℤ) ∧
      Algebra.Smooth (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ)
        (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ ⊗[ℤ] MvPolynomial Unit ℤ) ∧
      ¬ Algebra.Smooth (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ)
        (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ ⊗[ℤ] ZMod 2) :=
  ⟨inferInstance, inferInstance,
    ((AdicCompletion.smooth_iff_adicCompletion_and_localized ({2} : Finset ℤ)
      (A := MvPolynomial Unit ℤ)).mp inferInstance).1,
    fun _ ↦ not_flat_adicCompletion_span_two_zmod_two.2.2 (Algebra.Smooth.flat _ _)⟩

private theorem etale_pi_int_and_not_etale_zmod_two :
    Nontrivial (Fin 2 → ℤ) ∧ Algebra.Etale ℤ (Fin 2 → ℤ) ∧
      Algebra.Etale (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ)
        (AdicCompletion (Ideal.span (({2} : Finset ℤ) : Set ℤ)) ℤ ⊗[ℤ] (Fin 2 → ℤ)) ∧
      Algebra.Unramified ℤ (ZMod 2) ∧ ¬ Algebra.Smooth ℤ (ZMod 2) ∧
      ¬ Algebra.Etale ℤ (ZMod 2) := by
  have hsurj : Surjective (Algebra.ofId ℤ (ZMod 2)) := ZMod.intCast_surjective
  have : Algebra.FormallyUnramified ℤ (ZMod 2) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ (ZMod 2)) hsurj
  have : Algebra.FiniteType ℤ (ZMod 2) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ZMod 2)) hsurj
  have hnsm : ¬ Algebra.Smooth ℤ (ZMod 2) := fun _ ↦
    not_flat_adicCompletion_span_two_zmod_two.2.1 (Algebra.Smooth.flat ℤ (ZMod 2))
  have hnet : ¬ Algebra.Etale ℤ (ZMod 2) := fun het ↦
    hnsm (Algebra.Etale.iff_formallyUnramified_and_smooth.mp het).2
  exact ⟨inferInstance, inferInstance,
    ((AdicCompletion.etale_iff_adicCompletion_and_localized ({2} : Finset ℤ)
      (A := Fin 2 → ℤ)).mp inferInstance).1,
    ⟨‹_›, ‹_›⟩, hnsm, hnet⟩

/- Nontrivial positive and negative example for pair-henselization formal glueing at `G = {2}`:
there exists a commutative ring `R` isomorphic to `ℤ` with `g : R` mapped to `2` such that
`TauCeti.Henselization.algebra (Ideal.span {g})` is nontrivial, `MvPolynomial Unit R` is smooth
across the henselization, and `R ⧸ Ideal.span {g}` is flat after inverting `g` yet not flat after
henselization. -/
example :
    ∃ (R : Type) (_ : CommRing R) (g : R) (e : R ≃+* ℤ),
      e g = 2 ∧
      Nontrivial (TauCeti.Henselization.algebra (Ideal.span (({g} : Finset R) : Set R))) ∧
      Algebra.Smooth (TauCeti.Henselization.algebra (Ideal.span (({g} : Finset R) : Set R)))
        (TauCeti.Henselization.algebra (Ideal.span (({g} : Finset R) : Set R)) ⊗[R]
          MvPolynomial Unit R) ∧
      Module.Flat (Localization.Away g)
        (Localization.Away g ⊗[R] (R ⧸ Ideal.span ({g} : Set R))) ∧
      ¬ Module.Flat (TauCeti.Henselization.algebra (Ideal.span (({g} : Finset R) : Set R)))
        (TauCeti.Henselization.algebra (Ideal.span (({g} : Finset R) : Set R)) ⊗[R]
          (R ⧸ Ideal.span ({g} : Set R))) := by
  have hsmul : ∀ m : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ), (2 : ℤ) • m = 0 := fun m ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [zsmul_eq_mul, Int.cast_ofNat, ← map_ofNat (Ideal.Quotient.mk _), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  refine ⟨ℤ, inferInstance, 2, RingEquiv.refl ℤ, rfl, nontrivial_henselization_span_two_int,
    ((Henselization.smooth_iff_algebra_and_localized ({2} : Finset ℤ)
      (A := MvPolynomial Unit ℤ)).mp inferInstance).1,
    flat_away_tensor_of_smul_eq_zero hsmul, fun hS ↦ ?_⟩
  have : Nontrivial (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
    simpa using nontrivial_quotient_span_two_int
  refine not_flat_of_two_zsmul_eq_zero hsmul ?_
  refine (Henselization.flat_iff_algebra_and_localized ({2} : Finset ℤ)).mpr ⟨hS, fun g hg ↦ ?_⟩
  rw [Finset.mem_singleton.mp hg]
  exact flat_away_tensor_of_smul_eq_zero hsmul

end Witnesses

end FormalGlueing

end PaperLib
