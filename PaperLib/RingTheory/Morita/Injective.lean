/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.Algebra.Category.ModuleCat.Equivalence
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.CategoryTheory.Injective.Envelope
public import TauCeti.CategoryTheory.Projective.Cover

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Injective Modules, Essential/Superfluous Submodules, and Envelopes under Morita Equivalence

Equivalences `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` between left module categories preserve
and reflect injective modules (`Module.Injective`), Baer modules (`Module.Baer`), injective and
surjective linear maps, and the lattice operations `map`, `comap`, `range`, and `ker` under
`E.submoduleOrderIso`. Consequently they preserve and reflect essential submodules
(`TauCeti.IsEssential`), superfluous submodules (`TauCeti.IsSuperfluous`), injective envelopes
(`TauCeti.IsInjectiveEnvelope`), projective covers (`TauCeti.IsProjectiveCover`), categorical
essential monomorphisms and epimorphisms (`TauCeti.IsEssentialMono`, `TauCeti.IsEssentialEpi`), and
left self-injectivity (`Module.Injective A A`).

Bundled `MoritaEquivalence` and `IsMoritaEquivalent` wrappers specialize these equivalences to
`e : MoritaEquivalence R A B`, accompanied by concrete `[Nontrivial]` witnesses comparing `ℚ` with
`Matrix (Fin 2) (Fin 2) ℚ` and `ℤ` with `Matrix (Fin 2) (Fin 2) ℤ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `CategoryTheory.Equivalence.injective_functor_obj_iff`,
  `CategoryTheory.Equivalence.baer_functor_obj_iff`,
  `CategoryTheory.Equivalence.injective_functor_map_iff`,
  `CategoryTheory.Equivalence.surjective_functor_map_iff`: transport of injective and Baer
  modules and of injective/surjective linear maps across module-category equivalences.
* `CategoryTheory.Equivalence.submoduleOrderIso_map`,
  `CategoryTheory.Equivalence.submoduleOrderIso_comap`,
  `CategoryTheory.Equivalence.submoduleOrderIso_range`,
  `CategoryTheory.Equivalence.submoduleOrderIso_ker`: compatibility of `E.submoduleOrderIso`
  with submodule images, preimages, ranges, and kernels.
* `CategoryTheory.Equivalence.isEssential_submoduleOrderIso_iff`,
  `CategoryTheory.Equivalence.isSuperfluous_submoduleOrderIso_iff`,
  `CategoryTheory.Equivalence.isEssential_range_functor_map_iff`,
  `CategoryTheory.Equivalence.isSuperfluous_ker_functor_map_iff`: invariance of essential and
  superfluous submodules.
* `CategoryTheory.Equivalence.isInjectiveEnvelope_functor_map_iff`,
  `CategoryTheory.Equivalence.isProjectiveCover_functor_map_iff`,
  `CategoryTheory.Equivalence.isEssentialMono_functor_map_iff`,
  `CategoryTheory.Equivalence.isEssentialEpi_functor_map_iff`,
  `ModuleCat.isInjectiveEnvelope_iff_injective_and_isEssentialMono`,
  `CategoryTheory.Equivalence.moduleInjective_self_iff`: invariance of injective envelopes,
  projective covers, categorical essential morphisms, and left self-injectivity.
* `MoritaEquivalence.injective_functor_obj_iff`, `MoritaEquivalence.baer_functor_obj_iff`,
  `MoritaEquivalence.projective_functor_obj_iff`,
  `MoritaEquivalence.injective_functor_map_iff`, `MoritaEquivalence.surjective_functor_map_iff`,
  `MoritaEquivalence.isEssential_submoduleOrderIso_iff`,
  `MoritaEquivalence.isSuperfluous_submoduleOrderIso_iff`,
  `MoritaEquivalence.isInjectiveEnvelope_functor_map_iff`,
  `MoritaEquivalence.isProjectiveCover_functor_map_iff`,
  `MoritaEquivalence.isEssentialMono_functor_map_iff`,
  `MoritaEquivalence.isEssentialEpi_functor_map_iff`,
  `MoritaEquivalence.moduleInjective_self_iff`, `IsMoritaEquivalent.moduleInjective_self_iff`:
  `MoritaEquivalence` and `IsMoritaEquivalent` specializations.
* `Matrix.not_nonempty_ringEquiv_rat_fin_two`, `Matrix.moduleInjective_matrix_fin_two_rat`,
  `Matrix.morita_injective_witness_rat_fin_two`, `Matrix.morita_injective_witness_int_fin_two`:
  concrete `Matrix (Fin 2) (Fin 2) ℚ` and `Matrix (Fin 2) (Fin 2) ℤ` witnesses.

## References

* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics **13**, Springer, 1992, `doi:10.1007/978-1-4612-4418-9`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999, `doi:10.1007/978-1-4612-0525-8`.
* B. Stenström, *Rings of Quotients*, Springer, 1975, `doi:10.1007/978-3-642-66066-5`.

## Tags

Morita equivalence, injective module, Baer module, essential submodule, superfluous submodule,
injective envelope, projective cover, self-injective ring
-/

public section

open CategoryTheory

universe u₀ u₁ u₂ v v'

/-! ### 1. Equivalence Transport of Injectivity, Morphisms, and Essential/Superfluous Submodules -/

namespace CategoryTheory.Equivalence

section ModuleCatTransport

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
  (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B)

/-- Equivalences of module categories preserve and reflect injective modules
(`Module.Injective`). -/
theorem injective_functor_obj_iff (M : ModuleCat.{v} A) :
    Module.Injective B (E.functor.obj M) ↔ Module.Injective A M := by
  rw [Module.injective_iff_injective_object, Module.injective_iff_injective_object]
  exact E.map_injective_iff M

/-- Equivalences of module categories in small-ring universes preserve and reflect `Module.Baer`. -/
theorem baer_functor_obj_iff [Small.{v} A] [Small.{v'} B] (M : ModuleCat.{v} A) :
    Module.Baer B (E.functor.obj M) ↔ Module.Baer A M := by
  rw [Module.Baer.iff_injective, Module.Baer.iff_injective]
  exact E.injective_functor_obj_iff M

/-- Equivalences of module categories preserve and reflect injectivity of morphisms. -/
theorem injective_functor_map_iff {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    Function.Injective (E.functor.map f).hom ↔ Function.Injective f.hom := by
  rw [← ModuleCat.mono_iff_injective (E.functor.map f), ← ModuleCat.mono_iff_injective f]
  exact E.functor.mono_map_iff_mono f

/-- Equivalences of module categories preserve and reflect surjectivity of morphisms. -/
theorem surjective_functor_map_iff {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    Function.Surjective (E.functor.map f).hom ↔ Function.Surjective f.hom := by
  rw [← ModuleCat.epi_iff_surjective (E.functor.map f), ← ModuleCat.epi_iff_surjective f]
  exact E.functor.epi_map_iff_epi f

/-- `E.submoduleOrderIso` commutes with `Submodule.map` along any morphism `f : M ⟶ N`. -/
theorem submoduleOrderIso_map {M N : ModuleCat.{v} A} (f : M ⟶ N) (S : Submodule A M) :
    E.submoduleOrderIso N (S.map f.hom) =
      (E.submoduleOrderIso M S).map (E.functor.map f).hom := by
  let g : ModuleCat.of A S ⟶ N := ModuleCat.ofHom (f.hom ∘ₗ S.subtype)
  let R := LinearMap.range g.hom
  let q : ModuleCat.of A S ⟶ ModuleCat.of A R := ModuleCat.ofHom g.hom.rangeRestrict
  have : Epi q := (ModuleCat.epi_iff_surjective q).mpr g.hom.surjective_rangeRestrict
  have hcomp : q ≫ ModuleCat.ofHom R.subtype = g := ModuleCat.hom_ext rfl
  have hEq : R = S.map f.hom := by simp [R, g, LinearMap.range_comp]
  have h1 : E.submoduleOrderIso N (S.map f.hom) =
      LinearMap.range (E.functor.map (ModuleCat.ofHom R.subtype)).hom := by
    rw [← hEq, E.submoduleOrderIso_apply]
  have h2 : LinearMap.range (E.functor.map g).hom =
      LinearMap.range (E.functor.map (ModuleCat.ofHom R.subtype)).hom := by
    rw [← hcomp, E.functor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi _)
  have hg : g = ModuleCat.ofHom S.subtype ≫ f := ModuleCat.hom_ext rfl
  rw [h1, ← h2, hg, E.functor.map_comp, ModuleCat.hom_comp, LinearMap.range_comp,
    ← E.submoduleOrderIso_apply]

/-- `E.submoduleOrderIso` commutes with `Submodule.comap` along any morphism `f : M ⟶ N`. -/
theorem submoduleOrderIso_comap {M N : ModuleCat.{v} A} (f : M ⟶ N) (T : Submodule A N) :
    E.submoduleOrderIso M (T.comap f.hom) =
      (E.submoduleOrderIso N T).comap (E.functor.map f).hom := by
  refine le_antisymm ?_ ?_
  · rw [← Submodule.map_le_iff_le_comap, ← E.submoduleOrderIso_map,
      (E.submoduleOrderIso N).le_iff_le, Submodule.map_le_iff_le_comap]
  · rw [← (E.submoduleOrderIso M).symm_apply_le, ← Submodule.map_le_iff_le_comap,
      ← (E.submoduleOrderIso N).le_iff_le, E.submoduleOrderIso_map,
      (E.submoduleOrderIso M).apply_symm_apply, Submodule.map_le_iff_le_comap]

/-- `E.submoduleOrderIso` maps `LinearMap.range f.hom` to
`LinearMap.range (E.functor.map f).hom`. -/
theorem submoduleOrderIso_range {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    E.submoduleOrderIso N (LinearMap.range f.hom) = LinearMap.range (E.functor.map f).hom := by
  simpa using E.submoduleOrderIso_map f ⊤

/-- `E.submoduleOrderIso` takes `LinearMap.ker f.hom` to `LinearMap.ker (E.functor.map f).hom`. -/
theorem submoduleOrderIso_ker {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    E.submoduleOrderIso M (LinearMap.ker f.hom) = LinearMap.ker (E.functor.map f).hom := by
  simpa using E.submoduleOrderIso_comap f ⊥

/-- Equivalences of module categories preserve and reflect essential submodules under
`E.submoduleOrderIso`. -/
theorem isEssential_submoduleOrderIso_iff (M : ModuleCat.{v} A) (N : Submodule A M) :
    TauCeti.IsEssential (E.submoduleOrderIso M N) ↔ TauCeti.IsEssential N := by
  rw [TauCeti.isEssential_iff, TauCeti.isEssential_iff]
  let e := E.submoduleOrderIso M
  refine ⟨fun h K hK ↦ ?_, fun h K' hK' ↦ ?_⟩
  · have he : e N ⊓ e K = ⊥ := by rw [← e.map_inf, hK, e.map_bot]
    exact e.injective ((h (e K) he).trans e.map_bot.symm)
  · obtain ⟨K, rfl⟩ := e.surjective K'
    have he : N ⊓ K = ⊥ := e.injective (by rw [e.map_inf, e.map_bot]; exact hK')
    rw [h K he, e.map_bot]

/-- Equivalences of module categories preserve and reflect superfluous submodules under
`E.submoduleOrderIso`. -/
theorem isSuperfluous_submoduleOrderIso_iff (M : ModuleCat.{v} A) (N : Submodule A M) :
    TauCeti.IsSuperfluous (E.submoduleOrderIso M N) ↔ TauCeti.IsSuperfluous N := by
  rw [TauCeti.isSuperfluous_iff, TauCeti.isSuperfluous_iff]
  let e := E.submoduleOrderIso M
  refine ⟨fun h K hK ↦ ?_, fun h K' hK' ↦ ?_⟩
  · have he : e N ⊔ e K = ⊤ := by rw [← e.map_sup, hK, e.map_top]
    exact e.injective ((h (e K) he).trans e.map_top.symm)
  · obtain ⟨K, rfl⟩ := e.surjective K'
    have he : N ⊔ K = ⊤ := e.injective (by rw [e.map_sup, e.map_top]; exact hK')
    rw [h K he, e.map_top]

/-- Essentiality of `LinearMap.range` is preserved and reflected by `E.functor.map`. -/
theorem isEssential_range_functor_map_iff {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    TauCeti.IsEssential (LinearMap.range (E.functor.map f).hom) ↔
      TauCeti.IsEssential (LinearMap.range f.hom) := by
  rw [← E.submoduleOrderIso_range f]
  exact E.isEssential_submoduleOrderIso_iff N (LinearMap.range f.hom)

/-- Superfluity of `LinearMap.ker` is preserved and reflected by `E.functor.map`. -/
theorem isSuperfluous_ker_functor_map_iff {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    TauCeti.IsSuperfluous (LinearMap.ker (E.functor.map f).hom) ↔
      TauCeti.IsSuperfluous (LinearMap.ker f.hom) := by
  rw [← E.submoduleOrderIso_ker f]
  exact E.isSuperfluous_submoduleOrderIso_iff M (LinearMap.ker f.hom)

end ModuleCatTransport

/-! ### 2. Injective Envelopes, Projective Covers, Essential Morphisms, and Self-Injectivity -/

section EnvelopesAndCovers

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
  (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B)

/-- Equivalences of module categories preserve and reflect injective envelopes
(`TauCeti.IsInjectiveEnvelope`). -/
theorem isInjectiveEnvelope_functor_map_iff {M Q : ModuleCat.{v} A} (f : M ⟶ Q) :
    TauCeti.IsInjectiveEnvelope (E.functor.map f).hom ↔ TauCeti.IsInjectiveEnvelope f.hom :=
  ⟨fun h ↦ ⟨(E.injective_functor_obj_iff Q).mp h.moduleInjective,
      (E.injective_functor_map_iff f).mp h.injective,
      (E.isEssential_range_functor_map_iff f).mp h.isEssential_range⟩,
    fun h ↦ ⟨(E.injective_functor_obj_iff Q).mpr h.moduleInjective,
      (E.injective_functor_map_iff f).mpr h.injective,
      (E.isEssential_range_functor_map_iff f).mpr h.isEssential_range⟩⟩

/-- Equivalences of module categories preserve and reflect projective covers
(`TauCeti.IsProjectiveCover`). -/
theorem isProjectiveCover_functor_map_iff [Small.{v} A] [Small.{v'} B]
    {P M : ModuleCat.{v} A} (f : P ⟶ M) :
    TauCeti.IsProjectiveCover (E.functor.map f).hom ↔ TauCeti.IsProjectiveCover f.hom :=
  ⟨fun h ↦ ⟨(E.projective_functor_obj_iff P).mp h.projective,
      (E.surjective_functor_map_iff f).mp h.surjective,
      (E.isSuperfluous_ker_functor_map_iff f).mp h.isSuperfluous_ker⟩,
    fun h ↦ ⟨(E.projective_functor_obj_iff P).mpr h.projective,
      (E.surjective_functor_map_iff f).mpr h.surjective,
      (E.isSuperfluous_ker_functor_map_iff f).mpr h.isSuperfluous_ker⟩⟩

end EnvelopesAndCovers

section CategoricalEssential

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (E : C ≌ D)

/-- Equivalences of categories preserve and reflect categorical essential monomorphisms
(`TauCeti.IsEssentialMono`). -/
theorem isEssentialMono_functor_map_iff {X Y : C} (f : X ⟶ Y) :
    TauCeti.IsEssentialMono (E.functor.map f) ↔ TauCeti.IsEssentialMono f := by
  refine ⟨fun h ↦ ⟨E.functor.mono_of_mono_map h.mono, fun g hg ↦ ?_⟩,
    fun h ↦ ⟨?_, fun {Z} g hg ↦ ?_⟩⟩
  · have : Mono (f ≫ g) := hg
    have hmap : Mono (E.functor.map (f ≫ g)) := inferInstance
    rw [E.functor.map_comp] at hmap
    exact E.functor.mono_of_mono_map (h.mono_of_mono_comp _ hmap)
  · have : Mono f := h.mono
    exact inferInstance
  · have : Mono (E.functor.map f ≫ g) := hg
    have hg' : Mono (E.inverse.map (E.functor.map f ≫ g)) := inferInstance
    rw [E.inverse.map_comp] at hg'
    have hcomp : Mono (E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f) ≫ E.inverse.map g) :=
      mono_comp _ _
    have hnat : E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f) =
        f ≫ E.unitIso.hom.app Y := (E.unitIso.hom.naturality f).symm
    rw [← Category.assoc, hnat, Category.assoc] at hcomp
    have hmono : Mono (E.unitIso.hom.app Y ≫ E.inverse.map g) := h.mono_of_mono_comp _ hcomp
    have : Mono (E.inverse.map g) := (mono_comp_iff_of_isIso (E.unitIso.hom.app Y) _).mp hmono
    exact E.inverse.mono_of_mono_map this

/-- Equivalences of categories preserve and reflect categorical essential epimorphisms
(`TauCeti.IsEssentialEpi`). -/
theorem isEssentialEpi_functor_map_iff {X Y : C} (f : X ⟶ Y) :
    TauCeti.IsEssentialEpi (E.functor.map f) ↔ TauCeti.IsEssentialEpi f := by
  refine ⟨fun h ↦ ⟨E.functor.epi_of_epi_map h.epi, fun g hg ↦ ?_⟩,
    fun h ↦ ⟨?_, fun {Z} g hg ↦ ?_⟩⟩
  · have : Epi (g ≫ f) := hg
    have hmap : Epi (E.functor.map (g ≫ f)) := inferInstance
    rw [E.functor.map_comp] at hmap
    exact E.functor.epi_of_epi_map (h.epi_of_epi_comp _ hmap)
  · have : Epi f := h.epi
    exact inferInstance
  · have : Epi (g ≫ E.functor.map f) := hg
    have hg' : Epi (E.inverse.map (g ≫ E.functor.map f)) := inferInstance
    rw [E.inverse.map_comp] at hg'
    have hcomp : Epi ((E.inverse.map g ≫ E.inverse.map (E.functor.map f)) ≫ E.unitIso.inv.app Y) :=
      epi_comp _ _
    have hnat : E.inverse.map (E.functor.map f) ≫ E.unitIso.inv.app Y =
        E.unitIso.inv.app X ≫ f := E.unitIso.inv.naturality f
    rw [Category.assoc, hnat, ← Category.assoc] at hcomp
    have hepi : Epi (E.inverse.map g ≫ E.unitIso.inv.app X) := h.epi_of_epi_comp _ hcomp
    have : Epi (E.inverse.map g) := (epi_comp_iff_of_isIso _ (E.unitIso.inv.app X)).mp hepi
    exact E.inverse.epi_of_epi_map this

end CategoricalEssential

end CategoryTheory.Equivalence

namespace ModuleCat

open TauCeti

/-- **Module-level and categorical injective envelopes agree.** A morphism `ι : M ⟶ Q` in
`ModuleCat R` is a `TauCeti.IsInjectiveEnvelope` iff `Q` is an injective object of `ModuleCat R`
and `ι` is a `TauCeti.IsEssentialMono` (no universe smallness hypothesis on `R` is required). -/
theorem isInjectiveEnvelope_iff_injective_and_isEssentialMono
    {R : Type u₀} [Ring R] {M Q : ModuleCat.{v} R} {ι : M ⟶ Q} :
    IsInjectiveEnvelope ι.hom ↔ CategoryTheory.Injective Q ∧ IsEssentialMono ι := by
  refine ⟨fun h ↦ ⟨(Module.injective_iff_injective_object R Q).mp h.moduleInjective,
      (ModuleCat.mono_iff_injective ι).mpr h.injective, fun g hg ↦ ?_⟩,
    fun ⟨hQ, hι⟩ ↦ ⟨(Module.injective_iff_injective_object R Q).mpr hQ,
      (ModuleCat.mono_iff_injective ι).mp hι.mono, isEssential_iff.mpr fun K hK ↦ ?_⟩⟩
  · rw [ModuleCat.mono_iff_injective] at hg ⊢
    exact h.isEssential_range.injective_of_injective_comp (by simpa [ModuleCat.hom_comp] using hg)
  · have hinj : Function.Injective (K.mkQ ∘ₗ ι.hom) := fun a b hab ↦ by
      have hmem : ι.hom a - ι.hom b ∈ LinearMap.range ι.hom ⊓ K :=
        ⟨sub_mem ⟨a, rfl⟩ ⟨b, rfl⟩, (Submodule.Quotient.eq K).mp hab⟩
      rw [hK, Submodule.mem_bot, sub_eq_zero] at hmem
      exact (ModuleCat.mono_iff_injective ι).mp hι.mono hmem
    have hmono : Mono (ι ≫ ModuleCat.ofHom K.mkQ) :=
      (ModuleCat.mono_iff_injective _).mpr (by simpa [ModuleCat.hom_comp] using hinj)
    have hmk : Function.Injective K.mkQ :=
      (ModuleCat.mono_iff_injective (ModuleCat.ofHom K.mkQ)).mp (hι.mono_of_mono_comp _ hmono)
    rwa [← LinearMap.ker_eq_bot, Submodule.ker_mkQ] at hmk

end ModuleCat

namespace CategoryTheory.Equivalence

section SelfInjective

private lemma isSeparator_shrink_self (A : Type u₁) [Ring A] [Small.{v} A] :
    IsSeparator (ModuleCat.of A (Shrink.{v} A)) := by
  let M₀ : ModuleCat.{v} A := ModuleCat.of A (Shrink.{v} A)
  let eA : Shrink.{v} A ≃ₗ[A] A := Shrink.linearEquiv.{v} A A
  rw [isSeparator_def]
  intro X Y f₁ f₂ hf
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let h : M₀ ⟶ X := ModuleCat.ofHom ((LinearMap.toSpanSingleton A X x).comp eA.toLinearMap)
  have hh := congrArg (fun k : M₀ ⟶ Y ↦ k.hom (eA.symm 1)) (hf h)
  simpa [h, LinearMap.toSpanSingleton_apply] using hh

private lemma one_mem_iSup_range_of_isSeparator {B : Type u₂} [Ring B] [Small.{v'} B]
    {G : ModuleCat.{v'} B} (hSep : IsSeparator G) :
    (1 : B) ∈ ⨆ φ : G →ₗ[B] B, LinearMap.range φ := by
  let I : Submodule B B := ⨆ φ : G →ₗ[B] B, LinearMap.range φ
  have : Small.{v'} (B ⧸ I) := small_of_surjective I.mkQ_surjective
  let X : ModuleCat.{v'} B := ModuleCat.of B (Shrink.{v'} B)
  let Y : ModuleCat.{v'} B := ModuleCat.of B (Shrink.{v'} (B ⧸ I))
  let α : Shrink.{v'} B ≃ₗ[B] B := Shrink.linearEquiv B B
  let β : Shrink.{v'} (B ⧸ I) ≃ₗ[B] B ⧸ I := Shrink.linearEquiv B (B ⧸ I)
  let π : X ⟶ Y := ModuleCat.ofHom (β.symm.toLinearMap ∘ₗ I.mkQ ∘ₗ α.toLinearMap)
  have hπ0 : π = 0 := by
    refine hSep.def π 0 fun h ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    have hq : I.mkQ (α (h.hom g)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I).mpr
        (Submodule.mem_iSup_of_mem (α.toLinearMap ∘ₗ h.hom) ⟨g, rfl⟩)
    change β.symm (I.mkQ (α (h.hom g))) = (h ≫ (0 : X ⟶ Y)).hom g
    rw [hq, map_zero, Limits.comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hmk : I.mkQ (1 : B) = 0 := by
    simpa [π] using (show β (π.hom (α.symm 1)) = 0 by rw [hπ0]; simp)
  exact (Submodule.Quotient.mk_eq_zero I).mp hmk

private lemma moduleInjective_self_of_equivalence {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    [Small.{v} A] [Small.{v'} B] (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B)
    (hA : Module.Injective A A) : Module.Injective B B := by
  -- Step 1: Transport the injective separator `Shrink.{v} A` across `E` to `G`.
  let M₀ : ModuleCat.{v} A := ModuleCat.of A (Shrink.{v} A)
  let eA : Shrink.{v} A ≃ₗ[A] A := Shrink.linearEquiv.{v} A A
  have hBaerA : Module.Baer A M₀ := (Module.Baer.of_injective hA).of_equiv eA.symm
  have hInjEM₀ : Module.Injective B (E.functor.obj M₀) :=
    (E.injective_functor_obj_iff M₀).mpr hBaerA.injective
  have hSepB : IsSeparator (E.functor.obj M₀) := (isSeparator_shrink_self A).of_equivalence E
  -- Step 2: Express `1 : B` as a finite sum of images from `G` and surject `s → G` onto `B`.
  let G := E.functor.obj M₀
  have h1 : (1 : B) ∈ ⨆ φ : G →ₗ[B] B, LinearMap.range φ :=
    one_mem_iSup_range_of_isSeparator hSepB
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  have : ∀ _ : s, Module.Injective B G := fun _ ↦ hInjEM₀
  have hInjPi : Module.Injective B (s → G) := Module.Injective.pi B fun _ : s ↦ G
  let p : (s → G) →ₗ[B] B :=
    { toFun := fun v ↦ ∑ φ ∈ s.attach, φ.1 (v φ)
      map_add' := fun v w ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun b v ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
  have hp_surj : Function.Surjective p := by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
      (fun φ : G →ₗ[B] B ↦ LinearMap.range φ) 1).mp hs
    choose g hg using fun φ : s ↦ (μ φ.1).2
    intro b
    refine ⟨fun φ ↦ b • g φ, ?_⟩
    change (∑ φ ∈ s.attach, φ.1 (b • g φ)) = b
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, hg]
    rw [Finset.sum_attach (f := fun φ ↦ (μ φ : B)), hμ, mul_one]
  -- Step 3: Split `Shrink.{v'} B` as a direct summand of `s → G` to deduce `Module.Injective B B`.
  let α : Shrink.{v'} B ≃ₗ[B] B := Shrink.linearEquiv B B
  have : Module.Projective B (Shrink.{v'} B) := Module.Projective.of_equiv α.symm
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (α.symm.toLinearMap ∘ₗ p) LinearMap.id
    (α.symm.surjective.comp hp_surj)
  have hBaerShrink : Module.Baer B (Shrink.{v'} B) := fun J q ↦ by
    obtain ⟨q', hq'⟩ := Module.Baer.of_injective hInjPi J (sec ∘ₗ q)
    exact ⟨(α.symm.toLinearMap ∘ₗ p) ∘ₗ q', fun x hx ↦ by
      rw [LinearMap.comp_apply, hq' x hx]
      simpa using LinearMap.congr_fun hsec (q ⟨x, hx⟩)⟩
  exact (hBaerShrink.of_equiv α).injective

/-- **Morita invariance of left self-injectivity**: any equivalence
`E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` with `[Small.{v} A] [Small.{v'} B]` preserves and reflects
`Module.Injective A A ↔ Module.Injective B B`. -/
theorem moduleInjective_self_iff {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    [Small.{v} A] [Small.{v'} B] (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) :
    Module.Injective A A ↔ Module.Injective B B :=
  ⟨moduleInjective_self_of_equivalence E, moduleInjective_self_of_equivalence E.symm⟩

end SelfInjective

end CategoryTheory.Equivalence

/-! ### 3. MoritaEquivalence and IsMoritaEquivalent Wrappers -/

namespace MoritaEquivalence

variable {R : Type u₀} [CommSemiring R] {A : Type u₁} [Ring A] [Algebra R A]
  {B : Type u₂} [Ring B] [Algebra R B] (e : MoritaEquivalence R A B)

/-- `MoritaEquivalence` preserves and reflects injective modules (`Module.Injective`). -/
theorem injective_functor_obj_iff (M : ModuleCat.{max u₁ u₂} A) :
    Module.Injective B (e.eqv.functor.obj M) ↔ Module.Injective A M :=
  e.eqv.injective_functor_obj_iff M

/-- `MoritaEquivalence` preserves and reflects Baer modules (`Module.Baer`). -/
theorem baer_functor_obj_iff (M : ModuleCat.{max u₁ u₂} A) :
    Module.Baer B (e.eqv.functor.obj M) ↔ Module.Baer A M :=
  have : Small.{max u₁ u₂} A := small_max.{u₂} A
  have : Small.{max u₁ u₂} B := small_max.{u₁} B
  e.eqv.baer_functor_obj_iff M

/-- `MoritaEquivalence` preserves and reflects projective modules (`Module.Projective`). -/
theorem projective_functor_obj_iff (M : ModuleCat.{max u₁ u₂} A) :
    Module.Projective B (e.eqv.functor.obj M) ↔ Module.Projective A M :=
  have : Small.{max u₁ u₂} A := small_max.{u₂} A
  have : Small.{max u₁ u₂} B := small_max.{u₁} B
  e.eqv.projective_functor_obj_iff M

/-- `MoritaEquivalence` preserves and reflects injectivity of linear maps. -/
theorem injective_functor_map_iff {M N : ModuleCat.{max u₁ u₂} A} (f : M ⟶ N) :
    Function.Injective (e.eqv.functor.map f).hom ↔ Function.Injective f.hom :=
  e.eqv.injective_functor_map_iff f

/-- `MoritaEquivalence` preserves and reflects surjectivity of linear maps. -/
theorem surjective_functor_map_iff {M N : ModuleCat.{max u₁ u₂} A} (f : M ⟶ N) :
    Function.Surjective (e.eqv.functor.map f).hom ↔ Function.Surjective f.hom :=
  e.eqv.surjective_functor_map_iff f

/-- `MoritaEquivalence` preserves and reflects essential submodules under `submoduleOrderIso`. -/
theorem isEssential_submoduleOrderIso_iff (M : ModuleCat.{max u₁ u₂} A) (N : Submodule A M) :
    TauCeti.IsEssential (e.eqv.submoduleOrderIso M N) ↔ TauCeti.IsEssential N :=
  e.eqv.isEssential_submoduleOrderIso_iff M N

/-- `MoritaEquivalence` preserves and reflects superfluous submodules under `submoduleOrderIso`. -/
theorem isSuperfluous_submoduleOrderIso_iff (M : ModuleCat.{max u₁ u₂} A) (N : Submodule A M) :
    TauCeti.IsSuperfluous (e.eqv.submoduleOrderIso M N) ↔ TauCeti.IsSuperfluous N :=
  e.eqv.isSuperfluous_submoduleOrderIso_iff M N

/-- `MoritaEquivalence` preserves and reflects injective envelopes
(`TauCeti.IsInjectiveEnvelope`). -/
theorem isInjectiveEnvelope_functor_map_iff {M Q : ModuleCat.{max u₁ u₂} A} (f : M ⟶ Q) :
    TauCeti.IsInjectiveEnvelope (e.eqv.functor.map f).hom ↔ TauCeti.IsInjectiveEnvelope f.hom :=
  e.eqv.isInjectiveEnvelope_functor_map_iff f

/-- `MoritaEquivalence` preserves and reflects projective covers (`TauCeti.IsProjectiveCover`). -/
theorem isProjectiveCover_functor_map_iff {P M : ModuleCat.{max u₁ u₂} A} (f : P ⟶ M) :
    TauCeti.IsProjectiveCover (e.eqv.functor.map f).hom ↔ TauCeti.IsProjectiveCover f.hom :=
  have : Small.{max u₁ u₂} A := small_max.{u₂} A
  have : Small.{max u₁ u₂} B := small_max.{u₁} B
  e.eqv.isProjectiveCover_functor_map_iff f

/-- `MoritaEquivalence` preserves and reflects categorical essential monomorphisms. -/
theorem isEssentialMono_functor_map_iff {M Q : ModuleCat.{max u₁ u₂} A} (f : M ⟶ Q) :
    TauCeti.IsEssentialMono (e.eqv.functor.map f) ↔ TauCeti.IsEssentialMono f :=
  e.eqv.isEssentialMono_functor_map_iff f

/-- `MoritaEquivalence` preserves and reflects categorical essential epimorphisms. -/
theorem isEssentialEpi_functor_map_iff {P M : ModuleCat.{max u₁ u₂} A} (f : P ⟶ M) :
    TauCeti.IsEssentialEpi (e.eqv.functor.map f) ↔ TauCeti.IsEssentialEpi f :=
  e.eqv.isEssentialEpi_functor_map_iff f

/-- `MoritaEquivalence` preserves and reflects left self-injectivity (`Module.Injective A A ↔
Module.Injective B B`). -/
theorem moduleInjective_self_iff (e : MoritaEquivalence R A B) :
    Module.Injective A A ↔ Module.Injective B B :=
  have : Small.{max u₁ u₂} A := small_max.{u₂} A
  have : Small.{max u₁ u₂} B := small_max.{u₁} B
  e.eqv.moduleInjective_self_iff

end MoritaEquivalence

namespace IsMoritaEquivalent

/-- `IsMoritaEquivalent` preserves and reflects left self-injectivity (`Module.Injective A A ↔
Module.Injective B B`). -/
theorem moduleInjective_self_iff {R : Type u₀} [CommSemiring R] {A : Type u₁} [Ring A]
    [Algebra R A] {B : Type u₂} [Ring B] [Algebra R B] (h : IsMoritaEquivalent R A B) :
    Module.Injective A A ↔ Module.Injective B B :=
  let ⟨e⟩ := h.cond
  e.moduleInjective_self_iff

end IsMoritaEquivalent

/-! ### 4. Nontrivial Witnesses: `Matrix (Fin 2) (Fin 2) ℚ` vs. `ℚ` and `ℤ` vs. `M₂(ℤ)` -/

section Witnesses

private lemma not_surjective_single_zero_rat :
    ¬ Function.Surjective (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0) := by
  intro h
  obtain ⟨q, hq⟩ := h (Pi.single 1 1)
  have h1 : (Pi.single 0 q : Fin 2 → ℚ) 1 = 1 := congrFun hq 1
  simp at h1

private lemma not_isEssential_range_single_zero_rat :
    ¬ TauCeti.IsEssential (LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0)) := by
  rw [TauCeti.isEssential_iff]
  intro h
  let K : Submodule ℚ (Fin 2 → ℚ) := LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 1)
  have hdisj : LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0) ⊓ K = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_
    have h0 : v 0 = 0 := by
      have hb0 : (Pi.single 1 b : Fin 2 → ℚ) 0 = v 0 := congrFun hb 0
      simpa using hb0.symm
    have ha0 : a = 0 := by
      have ha0' : (Pi.single 0 a : Fin 2 → ℚ) 0 = v 0 := congrFun ha 0
      simpa [h0] using ha0'
    rw [← ha, ha0, map_zero]
  have hKbot := h K hdisj
  have hmem : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ K := ⟨1, rfl⟩
  rw [hKbot, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem 1
  simp at h1

private lemma surjective_proj_zero_rat :
    Function.Surjective (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) := fun q ↦
  ⟨Pi.single 0 q, by simp⟩

private lemma not_injective_proj_zero_rat :
    ¬ Function.Injective (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) := fun h ↦ by
  have h0 := congrFun (@h (Pi.single 1 1) 0 (by simp)) 1
  simp at h0

private lemma not_isSuperfluous_ker_proj_zero_rat :
    ¬ TauCeti.IsSuperfluous
      (LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)) := by
  rw [TauCeti.isSuperfluous_iff]
  intro h
  let K : Submodule ℚ (Fin 2 → ℚ) := LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0)
  have hsup : LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) ⊔ K = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v - Pi.single 0 (v 0)) + Pi.single 0 (v 0) := by simp
    rw [hv]
    refine Submodule.add_mem_sup ?_ ⟨v 0, rfl⟩
    change (v 0 : ℚ) - (Pi.single 0 (v 0) : Fin 2 → ℚ) 0 = 0
    simp
  have hKtop := h K hsup
  obtain ⟨a, ha⟩ := hKtop ▸ (Submodule.mem_top : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ ⊤)
  have h1 : (Pi.single 0 a : Fin 2 → ℚ) 1 = 1 := congrFun ha 1
  simp at h1

private lemma not_moduleInjective_int_self : ¬ Module.Injective ℤ ℤ := by
  intro h
  let f : Ideal.span {(2 : ℤ)} →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ x.1 / 2
      map_add' := fun x y ↦ by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.2
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp y.2
        change (x.1 + y.1) / 2 = x.1 / 2 + y.1 / 2
        omega
      map_smul' := fun r x ↦ by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.2
        change (r * x.1) / 2 = r * (x.1 / 2)
        rw [ha]
        have hmul : r * (2 * a) = 2 * (r * a) := by ring
        rw [hmul, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
          Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)] }
  obtain ⟨g, hg⟩ := h.out (Ideal.span {(2 : ℤ)}).subtype Subtype.val_injective f
  have h2 : g 2 = f ⟨2, Ideal.mem_span_singleton_self 2⟩ :=
    hg ⟨2, Ideal.mem_span_singleton_self 2⟩
  have h2' : g 2 = 2 * g 1 := by simpa using g.map_smul (2 : ℤ) (1 : ℤ)
  have hf2 : f ⟨2, Ideal.mem_span_singleton_self 2⟩ = 1 := rfl
  omega

private lemma isInjectiveEnvelope_int_to_rat :
    TauCeti.IsInjectiveEnvelope (Algebra.linearMap ℤ ℚ) := by
  refine ⟨(Module.Baer.of_divisible ℚ).injective, Int.cast_injective, ?_⟩
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro q hq
  refine ⟨(q.den : ℤ), ⟨q.num, ?_⟩, ?_⟩
  · change ((q.num : ℤ) : ℚ) = (q.den : ℤ) • q
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr q.den_nz) hq

private lemma not_surjective_int_to_rat : ¬ Function.Surjective (Algebra.linearMap ℤ ℚ) := by
  intro h
  obtain ⟨n, hn⟩ := h (1 / 2 : ℚ)
  have hcast : ((n : ℤ) : ℚ) = 1 / 2 := hn
  have hn' : ((2 * n : ℤ) : ℚ) = 1 := by
    rw [Int.cast_mul, Int.cast_ofNat, hcast]
    norm_num
  have hn'' : (2 : ℤ) * n = 1 := Int.cast_injective (α := ℚ) hn'
  omega

/-- `ℚ` and `Matrix (Fin 2) (Fin 2) ℚ` are not isomorphic as rings. -/
theorem Matrix.not_nonempty_ringEquiv_rat_fin_two :
    ¬ Nonempty (ℚ ≃+* Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨e⟩
  let E00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have hcomm : E00 * E01 = E01 * E00 := e.symm.injective (by rw [map_mul, map_mul, mul_comm])
  have h01 := congrFun (congrFun hcomm 0) 1
  have hl : (E00 * E01) 0 1 = 1 := by simp [E00, E01, Matrix.mul_apply, Matrix.single]
  have hr : (E01 * E00) 0 1 = 0 := by simp [E00, E01, Matrix.mul_apply, Matrix.single]
  norm_num [hl, hr] at h01

/-- `Matrix (Fin 2) (Fin 2) ℚ` is left self-injective, transported from `Module.Injective ℚ ℚ` via
Morita equivalence. -/
theorem Matrix.moduleInjective_matrix_fin_two_rat :
    Module.Injective (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
  (IsMoritaEquivalent.matrix ℚ ℚ (ι := Fin 2)).moduleInjective_self_iff.mp
    (Module.injective_of_isSemisimpleRing ℚ ℚ)

/-- **Concrete `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℚ` vs. `ℚ`**:
under `e := moritaEquivalenceMatrix ℚ ℚ (0 : Fin 2)` (between the non-isomorphic rings `ℚ` and
`Matrix (Fin 2) (Fin 2) ℚ`):
* the transported column module `e.eqv.functor.obj (ModuleCat.of ℚ ℚ)` is injective over
  `Matrix (Fin 2) (Fin 2) ℚ`, and `Matrix (Fin 2) (Fin 2) ℚ` is left self-injective;
* `e.eqv.functor.map (𝟙 (ModuleCat.of ℚ ℚ))` is both an injective envelope and a projective cover;
* the coordinate inclusion `ι₀ : ℚ ↪ (Fin 2 → ℚ)` transports to an injective non-surjective map
  whose range under `e.eqv.submoduleOrderIso` is not essential, so it is not an injective
  envelope;
* the coordinate projection `π₀ : (Fin 2 → ℚ) ↠ ℚ` transports to a surjective non-injective map
  whose kernel under `e.eqv.submoduleOrderIso` is not superfluous, so it is not a projective cover.
-/
theorem Matrix.morita_injective_witness_rat_fin_two :
    let e := moritaEquivalenceMatrix ℚ ℚ (0 : Fin 2)
    let M₁ := ModuleCat.of ℚ ℚ
    let M₂ := ModuleCat.of ℚ (Fin 2 → ℚ)
    let ι₀ : M₁ ⟶ M₂ := ModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0)
    let π₀ : M₂ ⟶ M₁ := ModuleCat.ofHom (LinearMap.proj 0)
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Nonempty (ℚ ≃+* Matrix (Fin 2) (Fin 2) ℚ) ∧
      Module.Injective (Matrix (Fin 2) (Fin 2) ℚ) (e.eqv.functor.obj M₁) ∧
      Module.Injective (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) ∧
      TauCeti.IsInjectiveEnvelope (e.eqv.functor.map (𝟙 M₁)).hom ∧
      TauCeti.IsProjectiveCover (e.eqv.functor.map (𝟙 M₁)).hom ∧
      (Function.Injective (e.eqv.functor.map ι₀).hom ∧
        ¬ Function.Surjective (e.eqv.functor.map ι₀).hom ∧
        ¬ TauCeti.IsEssential (e.eqv.submoduleOrderIso M₂ (LinearMap.range ι₀.hom)) ∧
        ¬ TauCeti.IsInjectiveEnvelope (e.eqv.functor.map ι₀).hom) ∧
      (Function.Surjective (e.eqv.functor.map π₀).hom ∧
        ¬ Function.Injective (e.eqv.functor.map π₀).hom ∧
        ¬ TauCeti.IsSuperfluous (e.eqv.submoduleOrderIso M₂ (LinearMap.ker π₀.hom)) ∧
        ¬ TauCeti.IsProjectiveCover (e.eqv.functor.map π₀).hom) := by
  let e := moritaEquivalenceMatrix ℚ ℚ (0 : Fin 2)
  let M₁ := ModuleCat.of ℚ ℚ
  let M₂ := ModuleCat.of ℚ (Fin 2 → ℚ)
  let ι₀ : M₁ ⟶ M₂ := ModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0)
  let π₀ : M₂ ⟶ M₁ := ModuleCat.ofHom (LinearMap.proj 0)
  have hInjQ : Module.Injective ℚ M₁ := Module.injective_of_isSemisimpleRing ℚ ℚ
  have : Module.Projective ℚ M₁ := Module.projective_of_isSemisimpleRing ℚ ℚ
  have hInj_ι₀ : Function.Injective ι₀.hom := Pi.single_injective (M := fun _ : Fin 2 ↦ ℚ) 0
  refine ⟨inferInstance, Matrix.not_nonempty_ringEquiv_rat_fin_two,
    (e.injective_functor_obj_iff M₁).mpr hInjQ,
    Matrix.moduleInjective_matrix_fin_two_rat,
    (e.isInjectiveEnvelope_functor_map_iff (𝟙 M₁)).mpr TauCeti.isInjectiveEnvelope_id,
    (e.isProjectiveCover_functor_map_iff (𝟙 M₁)).mpr TauCeti.isProjectiveCover_id,
    ⟨(e.injective_functor_map_iff ι₀).mpr hInj_ι₀,
      mt (e.surjective_functor_map_iff ι₀).mp not_surjective_single_zero_rat,
      mt (e.isEssential_submoduleOrderIso_iff M₂ _).mp not_isEssential_range_single_zero_rat,
      fun hEnv ↦ not_isEssential_range_single_zero_rat
        ((e.isInjectiveEnvelope_functor_map_iff ι₀).mp hEnv).isEssential_range⟩,
    ⟨(e.surjective_functor_map_iff π₀).mpr surjective_proj_zero_rat,
      mt (e.injective_functor_map_iff π₀).mp not_injective_proj_zero_rat,
      mt (e.isSuperfluous_submoduleOrderIso_iff M₂ _).mp not_isSuperfluous_ker_proj_zero_rat,
      fun hCov ↦ not_isSuperfluous_ker_proj_zero_rat
        ((e.isProjectiveCover_functor_map_iff π₀).mp hCov).isSuperfluous_ker⟩⟩

/-- **Non-semisimple injective envelope and non-self-injectivity witness (`ℤ` vs.
`Matrix (Fin 2) (Fin 2) ℤ`)**:
* neither `ℤ` nor `Matrix (Fin 2) (Fin 2) ℤ` is left self-injective;
* the non-surjective embedding `ℤ ↪ ℚ` is an injective envelope over `ℤ`, and therefore
  transports under `moritaEquivalenceMatrix ℤ ℤ (0 : Fin 2)` to a non-surjective injective
  envelope `(Fin 2 → ℤ) ↪ (Fin 2 → ℚ)` over `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Matrix.morita_injective_witness_int_fin_two :
    let e := moritaEquivalenceMatrix ℤ ℤ (0 : Fin 2)
    let Mℤ := ModuleCat.of ℤ ℤ
    let Mℚ := ModuleCat.of ℤ ℚ
    let ι : Mℤ ⟶ Mℚ := ModuleCat.ofHom (Algebra.linearMap ℤ ℚ)
    ¬ Module.Injective ℤ ℤ ∧
      ¬ Module.Injective (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) ∧
      TauCeti.IsInjectiveEnvelope (e.eqv.functor.map ι).hom ∧
      ¬ Function.Surjective (e.eqv.functor.map ι).hom := by
  let e := moritaEquivalenceMatrix ℤ ℤ (0 : Fin 2)
  let Mℤ := ModuleCat.of ℤ ℤ
  let Mℚ := ModuleCat.of ℤ ℚ
  let ι : Mℤ ⟶ Mℚ := ModuleCat.ofHom (Algebra.linearMap ℤ ℚ)
  have hNotInjM2Z :
      ¬ Module.Injective (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) :=
    mt (IsMoritaEquivalent.matrix ℤ ℤ (ι := Fin 2)).moduleInjective_self_iff.mpr
      not_moduleInjective_int_self
  exact ⟨not_moduleInjective_int_self, hNotInjM2Z,
    (e.isInjectiveEnvelope_functor_map_iff ι).mpr isInjectiveEnvelope_int_to_rat,
    mt (e.surjective_functor_map_iff ι).mp not_surjective_int_to_rat⟩

end Witnesses

end
