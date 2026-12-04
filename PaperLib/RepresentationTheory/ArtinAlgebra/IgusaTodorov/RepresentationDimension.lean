/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.RingTheory.GlobalDimension
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.CategoryTheory.Preadditive.Projectivization
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra

/-!
# Generator-cogenerators, representation dimension, and Wei's Lemma

Let `A` be a ring (in particular an Artin algebra over a commutative Artinian ring `R`). A finitely
generated left `A`-module `G` is a **generator-cogenerator**
(`PaperLib.ModuleCat.IsGeneratorCogenerator G`) when every finitely generated indecomposable
projective module and every finitely generated indecomposable injective module lies in
`TauCeti.additiveClosure G`. Auslander's **representation dimension**
`PaperLib.Algebra.representationDimension A` is the infimum of the global dimensions of
`(Module.End A G)ᵐᵒᵖ` over all generator-cogenerators `G`.

Over an Artin `R`-algebra `A`, `A ⊕ D_{R'}(A)` (with `R' := R ⧸ ker(R → A)`) is always a
generator-cogenerator (`PaperLib.ModuleCat.exists_isGeneratorCogenerator`), so the infimum is
attained (`PaperLib.Algebra.exists_isGeneratorCogenerator_globalDimension_le`). When `G` is a
generator-cogenerator with `gl.dim (End_A G)ᵐᵒᵖ ≤ 3`, every finitely generated `A`-module `X` fits
into a short exact sequence `0 → G₁ → G₀ → X → 0` with `G₀, G₁ ∈ add G` (Wei's Lemma 2.1,
`PaperLib.ModuleCat.IsGeneratorCogenerator.exists_shortExact_additiveClosure`). All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.ModuleCat.IsGeneratorCogenerator`: predicate characterizing finitely generated
  generator-cogenerator `A`-modules, with `PaperLib.ModuleCat.isGeneratorCogenerator_iff` and
  `PaperLib.ModuleCat.IsGeneratorCogenerator.finite`.
* `PaperLib.Algebra.representationDimension`: representation dimension of a ring `A`, with
  `PaperLib.Algebra.representationDimension_def`.

## Main results

* `PaperLib.ModuleCat.IsGeneratorCogenerator.congr`,
  `PaperLib.ModuleCat.isGeneratorCogenerator_congr_iff`: invariance of generator-cogenerators under
  module isomorphism.
* `PaperLib.ModuleCat.IsGeneratorCogenerator.additiveClosure_of_projective`,
  `PaperLib.ModuleCat.IsGeneratorCogenerator.additiveClosure_of_injective`,
  `PaperLib.ModuleCat.IsGeneratorCogenerator.additiveClosure_self`: over a left Artinian ring, all
  finitely generated projective and injective modules (in particular `ModuleCat.of A A`) lie in
  `TauCeti.additiveClosure G`.
* `PaperLib.ModuleCat.IsGeneratorCogenerator.exists_mono`: over an Artin algebra, every finitely
  generated module embeds into an object of `TauCeti.additiveClosure G`.
* `PaperLib.ModuleCat.exists_isGeneratorCogenerator`: existence of a generator-cogenerator over any
  Artin algebra.
* `PaperLib.Algebra.representationDimension_le_of_isGeneratorCogenerator`,
  `PaperLib.Algebra.exists_isGeneratorCogenerator_globalDimension_le`: upper bound and attainment
  of representation dimension over Artin algebras.
* `PaperLib.ModuleCat.IsGeneratorCogenerator.exists_shortExact_additiveClosure`: Wei's Lemma 2.1 for
  generator-cogenerators with `gl.dim (End_A G)ᵐᵒᵖ ≤ 3`.

## References

* M. Auslander, *Representation dimension of Artin algebras*, Queen Mary College Mathematics Notes,
  London, 1971.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics, Vol. 36, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511623608, ISBN 978-0-521-41134-9.
* K. Igusa and G. Todorov, *On the finitistic global dimension conjecture for Artin algebras*,
  Representations of Algebras and Related Topics, Amer. Math. Soc., 2005, pp. 201–204,
  doi:10.1090/fic/045/15, ISBN 9780821834152.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, London Mathematical Society Student
  Texts, Vol. 65, Cambridge University Press, 2006, ISBN 978-0-521-58423-4.
* J. Wei, *Finitistic dimension and Igusa–Todorov algebras*, Adv. Math. (2009),
  doi:10.1016/j.aim.2009.07.008, Lemma 2.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v u

namespace PaperLib

namespace ModuleCat

section Definitions

variable {A : Type u} [Ring A]

/-- A finitely generated `A`-module `G : ModuleCat.{u} A` is a **generator-cogenerator** if every
finitely generated indecomposable projective module and every finitely generated indecomposable
injective module belongs to `TauCeti.additiveClosure G`. -/
def IsGeneratorCogenerator (G : ModuleCat.{u} A) : Prop :=
  Module.Finite A G ∧
    (∀ P : ModuleCat.{u} A,
      Module.Finite A P ∧ Indecomposable P ∧ Projective P → additiveClosure G P) ∧
    (∀ I : ModuleCat.{u} A,
      Module.Finite A I ∧ Indecomposable I ∧ Injective I → additiveClosure G I)

/-- Characterization of `PaperLib.ModuleCat.IsGeneratorCogenerator`. -/
@[grind =]
theorem isGeneratorCogenerator_iff {G : ModuleCat.{u} A} :
    IsGeneratorCogenerator G ↔
      Module.Finite A G ∧
        (∀ P : ModuleCat.{u} A,
          Module.Finite A P → Indecomposable P → Projective P → additiveClosure G P) ∧
        (∀ I : ModuleCat.{u} A,
          Module.Finite A I → Indecomposable I → Injective I → additiveClosure G I) := by
  simp only [IsGeneratorCogenerator, and_imp]

private theorem additiveClosure_le_of_iso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {G G' : C} (e : G ≅ G') :
    additiveClosure G ≤ additiveClosure G' :=
  additiveClosure_le_iff.mpr ((additiveClosure G').prop_of_iso e.symm (additiveClosure_self G'))

/-- Being a generator-cogenerator is invariant under module isomorphism. -/
theorem IsGeneratorCogenerator.congr {G G' : ModuleCat.{u} A} (hG : IsGeneratorCogenerator G)
    (e : G ≅ G') : IsGeneratorCogenerator G' := by
  rw [isGeneratorCogenerator_iff] at hG ⊢
  have hfin : Module.Finite A G := hG.1
  have hle := additiveClosure_le_of_iso e
  refine ⟨Module.Finite.equiv e.toLinearEquiv, ?_, ?_⟩
  · intro P hPf hPi hPp
    exact hle P (hG.2.1 P hPf hPi hPp)
  · intro I hIf hIi hIj
    exact hle I (hG.2.2 I hIf hIi hIj)

/-- Being a generator-cogenerator is preserved and reflected by module isomorphism. -/
theorem isGeneratorCogenerator_congr_iff {G G' : ModuleCat.{u} A} (e : G ≅ G') :
    IsGeneratorCogenerator G ↔ IsGeneratorCogenerator G' :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- A generator-cogenerator is finitely generated. -/
theorem IsGeneratorCogenerator.finite {G : ModuleCat.{u} A} (hG : IsGeneratorCogenerator G) :
    Module.Finite A G :=
  hG.1

private theorem IsGeneratorCogenerator.finite_of_additiveClosure {G H : ModuleCat.{u} A}
    (hG : IsGeneratorCogenerator G) (hH : additiveClosure G H) : Module.Finite A H := by
  obtain ⟨n, ⟨r⟩⟩ := additiveClosure_iff.mp hH
  have hGfin : Module.Finite A G := hG.finite
  let P : Fin n → ModuleCat.{u} A := fun _ ↦ G
  have : Module.Finite A (∀ j : Fin n, P j) := Module.Finite.pi
  have : Module.Finite A (biproduct P : ModuleCat.{u} A) :=
    Module.Finite.equiv (ModuleCat.biproductIsoPi P).toLinearEquiv.symm
  have : IsSplitEpi r.r := ⟨⟨r.i, r.retract⟩⟩
  exact Module.Finite.of_surjective r.r.hom ((ModuleCat.epi_iff_surjective r.r).mp inferInstance)

end Definitions

section ArtinianRing

variable {A : Type u} [Ring A] [IsArtinianRing A]

private theorem additiveClosure_of_biproduct_indecomposable {G X : ModuleCat.{u} A}
    [Module.Finite A X]
    (h : ∀ P : ModuleCat.{u} A, Module.Finite A P → Indecomposable P →
      Retract P X → additiveClosure G P) :
    additiveClosure G X := by
  have : IsArtinian A X :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite A X)).2
  obtain ⟨n, P, hPi, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
  have hP (i : Fin n) : additiveClosure G (P i) := by
    let r : Retract (P i) X :=
      { i := biproduct.ι P i ≫ e.inv
        r := e.hom ≫ biproduct.π P i
        retract := by simp }
    have : IsSplitEpi r.r := ⟨⟨r.i, r.retract⟩⟩
    have hfin :=
      Module.Finite.of_surjective r.r.hom ((ModuleCat.epi_iff_surjective r.r).mp inferInstance)
    exact h (P i) hfin (hPi i) r
  have hbip : additiveClosure G (biproduct P) :=
    (additiveClosure G).prop_of_isLimit (biproduct.isLimit P) fun j ↦ hP j.as
  exact (additiveClosure G).prop_of_iso e.symm hbip

/-- Over a left Artinian ring, every finitely generated projective module lies in `add G` for any
generator-cogenerator `G`. -/
theorem IsGeneratorCogenerator.additiveClosure_of_projective {G : ModuleCat.{u} A}
    (hG : IsGeneratorCogenerator G) (P : ModuleCat.{u} A) [Module.Finite A P] [Projective P] :
    additiveClosure G P :=
  additiveClosure_of_biproduct_indecomposable fun Q _ hQi r ↦
    (isGeneratorCogenerator_iff.mp hG).2.1 Q ‹_› hQi r.projective

/-- Over a left Artinian ring, every finitely generated injective module lies in `add G` for any
generator-cogenerator `G`. -/
theorem IsGeneratorCogenerator.additiveClosure_of_injective {G : ModuleCat.{u} A}
    (hG : IsGeneratorCogenerator G) (I : ModuleCat.{u} A) [Module.Finite A I] [Injective I] :
    additiveClosure G I :=
  additiveClosure_of_biproduct_indecomposable fun Q _ hQi r ↦
    (isGeneratorCogenerator_iff.mp hG).2.2 Q ‹_› hQi r.injective

/-- Over a left Artinian ring, the regular module `ModuleCat.of A A` lies in `add G` for any
generator-cogenerator `G`. -/
theorem IsGeneratorCogenerator.additiveClosure_self {G : ModuleCat.{u} A}
    (hG : IsGeneratorCogenerator G) : additiveClosure G (ModuleCat.of A A) := by
  have : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit A)
  exact hG.additiveClosure_of_projective (ModuleCat.of A A)

end ArtinianRing

section MatlisCogenerator

private theorem exists_matlis_envelope_quotient (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    ∃ (I₀ : Ideal R) (_ : IsArtinianRing (R ⧸ I₀)) (_ : Algebra (R ⧸ I₀) A)
      (_ : IsScalarTower R (R ⧸ I₀) A) (_ : Module.Finite (R ⧸ I₀) A) (_ : Small.{u} (R ⧸ I₀))
      (E : Type u) (_ : AddCommGroup E) (_ : Module (R ⧸ I₀) E)
      (f : (R ⧸ I₀) ⧸ Ring.jacobson (R ⧸ I₀) →ₗ[R ⧸ I₀] E),
      IsInjectiveEnvelope f := by
  let I₀ : Ideal R := (⊥ : Ideal A).comap (algebraMap R A)
  let R' := R ⧸ I₀
  have hArt' : IsArtinianRing R' := Ideal.Quotient.mk_surjective.isArtinianRing
  let φ : R' →+* A := Ideal.Quotient.lift I₀ (algebraMap R A) fun _ h ↦ h
  have hφ_central : ∀ (r' : R') (a : A), φ r' * a = a * φ r' := fun r' a ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    exact Algebra.commutes r a
  let _ : Algebra R' A := RingHom.toAlgebra' φ hφ_central
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_comap, Submodule.mem_bot, map_sub, sub_eq_zero]
    exact hxy
  have hSmall : Small.{u} R' := small_of_injective hφ_inj
  have hTower : IsScalarTower R R' A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R A r = φ (Ideal.Quotient.mk I₀ r)
      rfl
  have hFin' : Module.Finite R' A := Module.Finite.of_restrictScalars_finite R R' A
  let _ := hSmall
  obtain ⟨E, _, _, f₀, hf₀⟩ :=
    exists_isInjectiveEnvelope R' (Shrink.{u} (R' ⧸ Ring.jacobson R'))
  let e : (R' ⧸ Ring.jacobson R') ≃ₗ[R'] Shrink.{u} (R' ⧸ Ring.jacobson R') :=
    (Shrink.linearEquiv.{u} R' (R' ⧸ Ring.jacobson R')).symm
  let f : R' ⧸ Ring.jacobson R' →ₗ[R'] E := f₀.comp e.toLinearMap
  have hf : IsInjectiveEnvelope f := by
    refine ⟨hf₀.moduleInjective, hf₀.injective.comp e.injective, ?_⟩
    rw [LinearMap.range_comp, e.range, Submodule.map_top]
    exact hf₀.isEssential_range
  exact ⟨I₀, hArt', inferInstance, hTower, hFin', hSmall, E, inferInstance, inferInstance, f, hf⟩

/-- Over an Artin `R`-algebra `A`, every finitely generated `A`-module embeds into an object in the
additive closure of any generator-cogenerator `G`. -/
theorem IsGeneratorCogenerator.exists_mono {A : Type u} [Ring A] {G : ModuleCat.{u} A}
    (hG : IsGeneratorCogenerator G) (R : Type v) [CommRing R] [IsArtinianRing R] [Algebra R A]
    [Module.Finite R A] (X : ModuleCat.{u} A) [Module.Finite A X] :
    ∃ (I : ModuleCat.{u} A) (ι : X ⟶ I), Module.Finite A I ∧ additiveClosure G I ∧ Mono ι := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  obtain ⟨I₀, _, _, _, _, _, E, _, _, f, hf⟩ := exists_matlis_envelope_quotient R A
  let _ : Module (R ⧸ I₀) X := ModuleCat.moduleOfAlgebra (R ⧸ I₀) X
  have : IsScalarTower (R ⧸ I₀) A X := ModuleCat.isScalarTower_moduleOfAlgebra (R ⧸ I₀) X
  obtain ⟨n, g, hg⟩ := hf.exists_injective_linearMap_pi_matlisDual (A := A) (N := X)
  let D := MatlisDual (R ⧸ I₀) E A
  let I := ModuleCat.of A (Fin n → D)
  have : Module.Injective (R ⧸ I₀) E := hf.moduleInjective
  have : Module.Injective A D := inferInstance
  have : Module.Injective A I := Module.Injective.pi A _
  have : Injective I := Module.injective_object_of_injective_module A I
  have : Module.Finite (R ⧸ I₀) D := hf.finite_matlisDual A
  have : Module.Finite A D := Module.Finite.of_restrictScalars_finite (R ⧸ I₀) A D
  have : Module.Finite A I := inferInstance
  exact ⟨I, ModuleCat.ofHom g, inferInstance, hG.additiveClosure_of_injective I,
    (ModuleCat.mono_iff_injective (ModuleCat.ofHom g)).mpr hg⟩

/-- Over an Artin `R`-algebra `A`, there exists a generator-cogenerator `G : ModuleCat.{u} A`. -/
theorem exists_isGeneratorCogenerator (R : Type v) [CommRing R] [IsArtinianRing R] (A : Type u)
    [Ring A] [Algebra R A] [Module.Finite R A] :
    ∃ G : ModuleCat.{u} A, IsGeneratorCogenerator G := by
  obtain ⟨I₀, _, _, _, _, _, E, _, _, f, hf⟩ := exists_matlis_envelope_quotient R A
  let D := ModuleCat.of A (MatlisDual (R ⧸ I₀) E A)
  let G : ModuleCat.{u} A := ModuleCat.of A A ⊞ D
  have : Module.Injective (R ⧸ I₀) E := hf.moduleInjective
  have : Module.Finite (R ⧸ I₀) D := hf.finite_matlisDual A
  have : Module.Finite A D := Module.Finite.of_restrictScalars_finite (R ⧸ I₀) A D
  have hGfin : Module.Finite A G :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd (ModuleCat.of A A) D).toLinearEquiv.symm
  refine ⟨G, isGeneratorCogenerator_iff.mpr ⟨hGfin, fun P _ _ hPp ↦ ?_, fun I _ _ hIi ↦ ?_⟩⟩
  · obtain ⟨d, q, hq⟩ := Module.Finite.exists_fin' A P
    let P₀ := ⨁ fun _ : Fin d ↦ ModuleCat.of A A
    let π : P₀ ⟶ P := (ModuleCat.biproductIsoPi _).hom ≫ ModuleCat.ofHom q
    have : Epi π := by
      have : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).mpr hq
      infer_instance
    let s := Projective.factorThru (𝟙 P) π
    have hretract : Retract P P₀ := ⟨s, π, Projective.factorThru_comp (𝟙 P) π⟩
    have hAP : additiveClosure (ModuleCat.of A A) P :=
      (additiveClosure _).prop_of_retract hretract (additiveClosure_biproduct d)
    have hAG : additiveClosure G (ModuleCat.of A A) :=
      (additiveClosure G).prop_of_retract ⟨biprod.inl, biprod.fst, by simp⟩
        (additiveClosure_self G)
    exact (additiveClosure_le_iff.mpr hAG) P hAP
  · let _ : Module (R ⧸ I₀) I := ModuleCat.moduleOfAlgebra (R ⧸ I₀) I
    have : IsScalarTower (R ⧸ I₀) A I := ModuleCat.isScalarTower_moduleOfAlgebra (R ⧸ I₀) I
    obtain ⟨n, g, hg⟩ := hf.exists_injective_linearMap_pi_matlisDual (A := A) (N := I)
    let D₀ := ⨁ fun _ : Fin n ↦ D
    let ι : I ⟶ D₀ := biproduct.lift fun j : Fin n ↦ ModuleCat.ofHom (LinearMap.proj j ∘ₗ g)
    have : Mono ι := by
      rw [ModuleCat.mono_iff_injective]
      refine (injective_iff_map_eq_zero ι.hom).mpr fun x hx ↦ ?_
      apply (injective_iff_map_eq_zero g).mp hg x
      refine funext fun j ↦ ?_
      have hj : (biproduct.π (fun _ : Fin n ↦ D) j).hom (ι.hom x) = g x j := by
        change (biproduct.π (fun _ : Fin n ↦ D) j).hom (ι.hom x) =
          (ModuleCat.ofHom (LinearMap.proj j ∘ₗ g)).hom x
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.lift_π]
      rw [← hj, hx, map_zero]
      rfl
    let r := Injective.factorThru (𝟙 I) ι
    have hretract : Retract I D₀ := ⟨ι, r, Injective.comp_factorThru (𝟙 I) ι⟩
    have hDI : additiveClosure D I :=
      (additiveClosure _).prop_of_retract hretract (additiveClosure_biproduct n)
    have hDG : additiveClosure G D :=
      (additiveClosure G).prop_of_retract ⟨biprod.inr, biprod.snd, by simp⟩
        (additiveClosure_self G)
    exact (additiveClosure_le_iff.mpr hDG) I hDI

end MatlisCogenerator

end ModuleCat

namespace Algebra

section RepresentationDimension

variable (A : Type u) [Ring A]

/-- The **representation dimension** of a ring `A` is the infimum of the global dimensions of
`(Module.End A G)ᵐᵒᵖ` over all finitely generated generator-cogenerators `G`. -/
noncomputable def representationDimension : WithBot ℕ∞ :=
  sInf { d : WithBot ℕ∞ | ∃ G : ModuleCat.{u} A,
    ModuleCat.IsGeneratorCogenerator G ∧ TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ = d }

/-- Unfolds `PaperLib.Algebra.representationDimension`. -/
theorem representationDimension_def :
    representationDimension A =
      sInf { d : WithBot ℕ∞ | ∃ G : ModuleCat.{u} A,
        ModuleCat.IsGeneratorCogenerator G ∧
          TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ = d } := by
  rw [representationDimension]

variable {A}

/-- The representation dimension of `A` is at most the global dimension of `(Module.End A G)ᵐᵒᵖ`
for any generator-cogenerator `G`. -/
theorem representationDimension_le_of_isGeneratorCogenerator {G : ModuleCat.{u} A}
    (hG : ModuleCat.IsGeneratorCogenerator G) :
    representationDimension A ≤ TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ :=
  sInf_le ⟨G, hG, rfl⟩

end RepresentationDimension

section Artin

/-- Over an Artin `R`-algebra `A`, if `representationDimension A ≤ n`, then there exists a
generator-cogenerator `G` with `TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ ≤ n`. -/
theorem exists_isGeneratorCogenerator_globalDimension_le (R : Type v) [CommRing R]
    [IsArtinianRing R] {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] {n : ℕ}
    (h : representationDimension A ≤ (n : ℕ)) :
    ∃ G : ModuleCat.{u} A, ModuleCat.IsGeneratorCogenerator G ∧
      TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ ≤ (n : ℕ) := by
  let S : Set (WithBot ℕ∞) := { d : WithBot ℕ∞ | ∃ G : ModuleCat.{u} A,
    ModuleCat.IsGeneratorCogenerator G ∧ TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ = d }
  obtain ⟨G₀, hG₀⟩ := ModuleCat.exists_isGeneratorCogenerator R A
  have hne : S.Nonempty := ⟨_, ⟨G₀, hG₀, rfl⟩⟩
  obtain ⟨G, hG, hGeq⟩ := csInf_mem hne
  exact ⟨G, hG, hGeq.symm ▸ h⟩

end Artin

end Algebra

namespace ModuleCat

section WeiLemma

private structure RingEquivModule {S : Type u} {T : Type u} [Ring S] [Ring T] (e : S ≃+* T)
    (M : Type u) where
  val : M

private def ringEquivModuleEquiv {S : Type u} {T : Type u} [Ring S] [Ring T] (e : S ≃+* T)
    (M : Type u) : RingEquivModule e M ≃ M where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {S : Type u} {T : Type u} [Ring S] [Ring T] (e : S ≃+* T) (M : Type u)
    [AddCommGroup M] : AddCommGroup (RingEquivModule e M) :=
  (ringEquivModuleEquiv e M).addCommGroup

private instance {S : Type u} {T : Type u} [Ring S] [Ring T] (e : S ≃+* T) (M : Type u)
    [AddCommGroup M] [Module S M] : Module T (RingEquivModule e M) where
  smul t x := ⟨e.symm t • x.val⟩
  one_smul x := by change (⟨e.symm 1 • x.val⟩ : RingEquivModule e M) = x; simp
  mul_smul t₁ t₂ x := by
    change (⟨e.symm (t₁ * t₂) • x.val⟩ : RingEquivModule e M) =
      ⟨e.symm t₁ • (e.symm t₂ • x.val)⟩
    simp [mul_smul]
  smul_zero t := by change (⟨e.symm t • (0 : M)⟩ : RingEquivModule e M) = ⟨0⟩; simp
  smul_add t x y := by
    change (⟨e.symm t • (x.val + y.val)⟩ : RingEquivModule e M) =
      ⟨e.symm t • x.val + e.symm t • y.val⟩
    simp [smul_add]
  add_smul t₁ t₂ x := by
    change (⟨e.symm (t₁ + t₂) • x.val⟩ : RingEquivModule e M) =
      ⟨e.symm t₁ • x.val + e.symm t₂ • x.val⟩
    simp [add_smul]
  zero_smul x := by
    change (⟨e.symm 0 • x.val⟩ : RingEquivModule e M) = ⟨0⟩
    simp

attribute [local instance] RingHomInvPair.of_ringEquiv in
private def ringEquivModuleSemilinearEquiv {S : Type u} {T : Type u} [Ring S] [Ring T]
    (e : S ≃+* T) (M : Type u) [AddCommGroup M] [Module S M] :
    M ≃ₛₗ[RingHomClass.toRingHom e] RingEquivModule e M where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' s x := by
    change (⟨s • x⟩ : RingEquivModule e M) = ⟨e.symm (e s) • x⟩
    simp

attribute [local instance] RingHomInvPair.of_ringEquiv in
private theorem globalDimension_le_of_ringEquiv {S T : Type u} [Ring S] [Ring T] (e : S ≃+* T)
    {n : ℕ} (h : TauCeti.globalDimension.{u} T ≤ (n : ℕ)) :
    TauCeti.globalDimension.{u} S ≤ (n : ℕ) := by
  rw [TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE] at h ⊢
  intro M
  let N := ModuleCat.of T (RingEquivModule e M)
  have : HasProjectiveDimensionLE N n := h N
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (M := N) (N := M) e.symm
    (ringEquivModuleSemilinearEquiv e M).symm n

open scoped ModuleCat.Algebra in
private theorem exists_additiveClosure_epi_epi_map {A : Type u} [Ring A] {G : ModuleCat.{u} A}
    (hG : IsGeneratorCogenerator G) (R : Type v) [CommRing R] [IsArtinianRing R] [Algebra R A]
    [Module.Finite R A] (X : ModuleCat.{u} A) [Module.Finite A X] :
    ∃ (G₀ : ModuleCat.{u} A) (p : G₀ ⟶ X),
      additiveClosure G G₀ ∧ Epi p ∧ Epi ((preadditiveCoyonedaObj G).map p) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : Module.Finite A G := hG.finite
  have : Module.Finite R (G ⟶ X) := ModuleCat.finite_hom_of_finite G X
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := (G ⟶ X))
  let G₁ := ⨁ fun _ : Fin k ↦ G
  let p₁ : G₁ ⟶ X := biproduct.desc s
  obtain ⟨d, q₀, hq₀⟩ := Module.Finite.exists_fin' A X
  let P := ⨁ fun _ : Fin d ↦ ModuleCat.of A A
  let q : P ⟶ X := (ModuleCat.biproductIsoPi _).hom ≫ ModuleCat.ofHom q₀
  have : Epi q := by
    have : Epi (ModuleCat.ofHom q₀) := (ModuleCat.epi_iff_surjective _).mpr hq₀
    infer_instance
  let G₀ := G₁ ⊞ P
  let p : G₀ ⟶ X := biprod.desc p₁ q
  have hG₁ : additiveClosure G G₁ := additiveClosure_biproduct k
  have hP : additiveClosure G P :=
    (additiveClosure G).prop_of_isLimit (biproduct.isLimit _) fun _ ↦ hG.additiveClosure_self
  have hG₀ : additiveClosure G G₀ :=
    ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts (additiveClosure G) hG₁ hP
  have hep : Epi p := by
    have : biprod.inr ≫ p = q := biprod.inr_desc p₁ q
    exact epi_of_epi_fac this
  have hef : Epi ((preadditiveCoyonedaObj G).map p) := by
    rw [ModuleCat.epi_iff_surjective]
    intro (h : G ⟶ X)
    have hh : h ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hh
    let u : G ⟶ G₁ := ∑ i : Fin k, (c i • 𝟙 G) ≫ biproduct.ι (fun _ : Fin k ↦ G) i
    refine ⟨u ≫ biprod.inl, ?_⟩
    change (u ≫ biprod.inl) ≫ p = h
    rw [Category.assoc, biprod.inl_desc]
    calc
      u ≫ p₁ = ∑ i : Fin k, ((c i • 𝟙 G) ≫ biproduct.ι (fun _ : Fin k ↦ G) i) ≫ p₁ :=
        Preadditive.sum_comp _ _ _
      _ = ∑ i : Fin k, (c i • 𝟙 G) ≫ s i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Category.assoc, biproduct.ι_desc]
      _ = ∑ i : Fin k, c i • s i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Linear.smul_comp, Category.id_comp]
      _ = h := hc
  exact ⟨G₀, p, hG₀, hep, hef⟩

private theorem projective_preadditiveCoyonedaObj_obj {A : Type u} [Ring A]
    {G H : ModuleCat.{u} A} (hH : additiveClosure G H) :
    Projective ((preadditiveCoyonedaObj G).obj H) :=
  let _ := (finiteProjectiveModules_iff.mp
    (finiteProjectiveModules_preadditiveCoyonedaObj_obj hH)).2
  ModuleCat.projective_of_categoryTheory_projective _

/-- **Wei's Lemma 2.1**: Over an Artin `R`-algebra `A`, if `G : ModuleCat.{u} A` is a
generator-cogenerator with `TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ ≤ 3`, then every
finitely generated `A`-module `X` admits a short exact sequence `0 → G₁ → G₀ → X → 0` with
`G₁, G₀ ∈ TauCeti.additiveClosure G`. -/
theorem IsGeneratorCogenerator.exists_shortExact_additiveClosure {A : Type u} [Ring A]
    {G : ModuleCat.{u} A} (hG : IsGeneratorCogenerator G) (R : Type v) [CommRing R]
    [IsArtinianRing R] [Algebra R A] [Module.Finite R A]
    (hdim : TauCeti.globalDimension.{u} (Module.End A G)ᵐᵒᵖ ≤ (3 : ℕ))
    (X : ModuleCat.{u} A) [Module.Finite A X] :
    ∃ S : ShortComplex (ModuleCat.{u} A),
      S.ShortExact ∧ S.X₃ = X ∧ additiveClosure G S.X₁ ∧ additiveClosure G S.X₂ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  let F := preadditiveCoyonedaObj G
  have hdimEnd : TauCeti.globalDimension.{u} (End G)ᵐᵒᵖ ≤ (3 : ℕ) :=
    globalDimension_le_of_ringEquiv (ModuleCat.endRingEquiv G).op hdim
  have hpd3 (M : ModuleCat.{u} (End G)ᵐᵒᵖ) : HasProjectiveDimensionLE M 3 :=
    (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE (End G)ᵐᵒᵖ 3).mp hdimEnd M
  -- Two-step coresolution of `X` in `add G` gives `HasProjectiveDimensionLE (F.obj X) 1`.
  obtain ⟨I₀, ι₀, _, hI₀add, hι₀⟩ := hG.exists_mono R X
  let C₀ := cokernel ι₀
  have : Module.Finite A C₀ :=
    Module.Finite.of_surjective (cokernel.π ι₀).hom
      ((ModuleCat.epi_iff_surjective (cokernel.π ι₀)).mp inferInstance)
  obtain ⟨I₁, ι₁, _, hI₁add, hι₁⟩ := hG.exists_mono R C₀
  let d₀ : I₀ ⟶ I₁ := cokernel.π ι₀ ≫ ι₁
  let S₁ : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk ι₀ (cokernel.π ι₀) (cokernel.condition ι₀)
  have hS₁ : S₁.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι₀) }
  have hFS₁ :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp inferInstance S₁ hS₁
  have hFι₀ : Mono (F.map ι₀) := hFS₁.2
  have hFι₁ : Mono (F.map ι₁) := inferInstance
  let S₂ : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk ι₀ d₀ (by simp [d₀, reassoc_of% (cokernel.condition ι₀)])
  have hFS₂_exact : (S₂.map F).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hy' : (F.map (cokernel.π ι₀)) y = 0 := by
      apply (ModuleCat.mono_iff_injective (F.map ι₁)).mp hFι₁
      rw [map_zero, ← CategoryTheory.comp_apply, ← F.map_comp]
      exact hy
    exact (ShortComplex.moduleCat_exact_iff _).mp hFS₁.1 y hy'
  obtain ⟨hFι₀_ker⟩ :=
    ((S₂.map F).exact_and_mono_f_iff_f_is_kernel).mp ⟨hFS₂_exact, hFι₀⟩
  have hFX_iso : F.obj X ≅ kernel (F.map d₀) :=
    hFι₀_ker.conePointUniqueUpToIso (limit.isLimit _)
  have : Projective (F.obj I₀) := projective_preadditiveCoyonedaObj_obj hI₀add
  have : Projective (F.obj I₁) := projective_preadditiveCoyonedaObj_obj hI₁add
  have : HasProjectiveDimensionLE (cokernel (F.map d₀)) 3 := hpd3 _
  have hker_pd : HasProjectiveDimensionLT (kernel (F.map d₀)) 2 :=
    (hasProjectiveDimensionLT_cokernel_iff_kernel (F.map d₀) 1).mp ‹_›
  have hFX_pd : HasProjectiveDimensionLT (F.obj X) 2 :=
    hasProjectiveDimensionLT_of_iso hFX_iso.symm 2
  -- Build a surjective right `add G`-approximation `p : G₀ ⟶ X`; `F.obj (ker p)` is projective.
  obtain ⟨G₀, p, hG₀add, hep, heFp⟩ := exists_additiveClosure_epi_epi_map hG R X
  let S₀ : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
  have hFS₀_left :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp inferInstance S₀ hS₀
  have hFS₀ : (S₀.map F).ShortExact :=
    { exact := hFS₀_left.1
      mono_f := hFS₀_left.2
      epi_g := heFp }
  have : Projective (F.obj G₀) := projective_preadditiveCoyonedaObj_obj hG₀add
  have : HasProjectiveDimensionLT (F.obj (kernel p)) 1 :=
    hFS₀.hasProjectiveDimensionLT_X₁ 1
      inferInstanceAs (HasProjectiveDimensionLT (F.obj G₀) 1) hFX_pd
  have hK_proj : Projective (F.obj (kernel p)) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr this
  -- Split `F.map q` for a right `add G`-approximation `q : G' ⟶ ker p` to prove `ker p ∈ add G`.
  let K := kernel p
  have hG₀fin : Module.Finite A G₀ := hG.finite_of_additiveClosure hG₀add
  have : IsNoetherian A G₀ := isNoetherian_of_isNoetherianRing_of_finite A G₀
  have : Module.Finite A K := by
    have hinj : Function.Injective (kernel.ι p).hom :=
      (ModuleCat.mono_iff_injective (kernel.ι p)).mp inferInstance
    have hfin_range : Module.Finite A (LinearMap.range (kernel.ι p).hom) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.equiv (LinearEquiv.ofInjective (kernel.ι p).hom hinj).symm
  obtain ⟨G', q, hG'add, heq, heFq⟩ := exists_additiveClosure_epi_epi_map hG R K
  let s : F.obj K ⟶ F.obj G' := Projective.factorThru (𝟙 (F.obj K)) (F.map q)
  have hs : s ≫ F.map q = 𝟙 (F.obj K) := Projective.factorThru_comp (𝟙 (F.obj K)) (F.map q)
  let e : F.obj G' ⟶ F.obj G' := F.map q ≫ s
  have he_idem : e ≫ e = e := by
    calc
      e ≫ e = F.map q ≫ (s ≫ F.map q) ≫ s := by simp only [e, Category.assoc]
      _ = e := by rw [hs, Category.id_comp]
  have heq_comp : e ≫ F.map q = F.map q := by
    rw [Category.assoc, hs, Category.comp_id]
  obtain ⟨f, hf⟩ := (preadditiveCoyonedaObj_map_bijective hG'add G').2 e
  have hf_idem : f ≫ f = f := by
    apply (preadditiveCoyonedaObj_map_bijective hG'add G').1
    rw [F.map_comp, hf, he_idem]
  have hfq : f ≫ q = q := by
    apply (preadditiveCoyonedaObj_map_bijective hG'add K).1
    rw [F.map_comp, hf, heq_comp]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split G' f hf_idem
  have hYadd : additiveClosure G Y :=
    (additiveClosure G).prop_of_retract ⟨i, r, hir⟩ hG'add
  have hepi_iq : Epi (i ≫ q) := by
    have hriq : r ≫ (i ≫ q) = q := by rw [← Category.assoc, hri, hfq]
    exact epi_of_epi_fac hriq
  have hFiq_iso : IsIso (F.map (i ≫ q)) := by
    refine ⟨⟨s ≫ F.map r, ?_, ?_⟩⟩
    · calc
        F.map (i ≫ q) ≫ (s ≫ F.map r) = F.map i ≫ (F.map q ≫ s) ≫ F.map r := by
          simp only [F.map_comp, Category.assoc]
        _ = F.map i ≫ F.map f ≫ F.map r := by rw [hf]
        _ = F.map (i ≫ (r ≫ i) ≫ r) := by simp only [hri, F.map_comp]
        _ = F.map ((i ≫ r) ≫ (i ≫ r)) := by simp only [Category.assoc]
        _ = F.map (𝟙 Y) := by rw [hir, Category.id_comp]
        _ = 𝟙 (F.obj Y) := F.map_id Y
    · calc
        (s ≫ F.map r) ≫ F.map (i ≫ q) = s ≫ (F.map r ≫ F.map i) ≫ F.map q := by
          simp only [F.map_comp, Category.assoc]
        _ = s ≫ F.map (f ≫ q) := by rw [← F.map_comp, hri, ← F.map_comp]
        _ = s ≫ F.map q := by rw [hfq]
        _ = 𝟙 (F.obj K) := hs
  have hmono_iq : Mono (i ≫ q) := by
    rw [ModuleCat.mono_iff_injective]
    refine (injective_iff_map_eq_zero (i ≫ q).hom).mpr fun y hy ↦ ?_
    let g : ModuleCat.of A A ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton A Y y)
    have hgiq : g ≫ (i ≫ q) = 0 := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun a ↦ ?_
      change (i ≫ q) (a • y) = 0
      rw [map_smul, hy, smul_zero]
    have hFg : F.map g = 0 := by
      rw [← cancel_mono (F.map (i ≫ q)), zero_comp, ← F.map_comp, hgiq, F.map_zero]
    have hg0 : g = 0 := (preadditiveCoyonedaObj_map_bijective hG.additiveClosure_self Y).1
      (hFg.trans (F.map_zero (X := ModuleCat.of A A) (Y := Y)).symm)
    calc
      y = g (1 : A) := by simp [g]
      _ = (0 : ModuleCat.of A A ⟶ Y) (1 : A) := by rw [hg0]
      _ = 0 := by simp
  have hiso_iq : IsIso (i ≫ q) := isIso_of_mono_of_epi (i ≫ q)
  have hKadd : additiveClosure G K := (additiveClosure G).prop_of_iso (asIso (i ≫ q)) hYadd
  exact ⟨S₀, hS₀, rfl, hKadd, hG₀add⟩

end WeiLemma

end ModuleCat

end PaperLib
