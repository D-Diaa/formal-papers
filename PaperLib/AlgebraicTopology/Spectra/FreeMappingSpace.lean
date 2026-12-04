/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.SymmetricLevelFibrant

import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Fibration

/-!
# Free-Spectrum Mapping Spaces and Stabilization Characterization

This module develops functorial naturality, Kan-complex transfer, suspension--loop currying, and
stabilization characterizations for free-spectrum mapping spaces of Hovey--Shipley--Smith symmetric
spectra in pointed simplicial sets (`TauCeti.SymmetricSpectrum`). Building on
`TauCeti.SymmetricSpectrum.freeMappingSpaceNatIso`, `freeUnitMappingSpaceIso`,
`mappingSpacePre`, and `mappingSpacePre_freeStabilizationMap_comp_freeMappingSpaceIso`, it
establishes contravariant naturality in `K`, Kan-complex transfer from `E_n` to `Map(F_n K, E)`,
the suspension--loop currying natural isomorphism `Map_*(S¹ ∧ K, -) ≅ Map_*(K, Ω -)`, the
suspended-unit isomorphism `Map(F_{1+n}(S¹ ∧ S⁰), E) ≅ Ω E_{1+n}` intertwining stabilization
precomposition with the adjoint structure map `E_n ⟶ Ω E_{1+n}`, mapping-space characterizations
of simplicial and positive simplicial $\Omega$-spectra, $\pi_0$-bijectivity for `IsOmegaSpectrum`,
and explicit non-vacuity and separation witnesses.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicTopology.Spectra.suspensionLoopCurryNatIso`: natural isomorphism
  `Map_*(S¹ ∧ K, -) ≅ Map_*(K, Ω -)` on `PointedSSet.{0}`.
* `PaperLib.AlgebraicTopology.Spectra.freeSuspendedUnitMappingSpaceNatIso`: natural isomorphism
  `Map(F_{1+n}(S¹ ∧ S⁰), -) ≅ Ω ((-)_{1+n})`.
* `PaperLib.AlgebraicTopology.Spectra.freeSuspendedUnitMappingSpaceIso`: component isomorphism
  `Map(F_{1+n}(S¹ ∧ S⁰), E) ≅ Ω E_{1+n}`, natural in `E`.

## Main results

* `mappingSpacePreNatTrans_free_map_comp_freeMappingSpaceNatIso_hom`,
  `kanComplex_mappingSpace_free_obj`, and `mappingSpacePre_freeStabilizationMap_naturality_left`
  (in `PaperLib.AlgebraicTopology.Spectra`): functor-level contravariant naturality in `K` and
  Kan-complex transfer for `Map(F_n K, E)`.
* `ihomCurryIso_circle_hom_naturality`, `pre_whiskerLeft_comp_ihomCurryIso_circle_hom`,
  `freeSuspendedUnitMappingSpaceIso_hom_naturality`, and
  `mappingSpacePre_freeStabilizationMap_unit_comp_freeSuspendedUnitMappingSpaceIso_hom` (in
  `PaperLib.AlgebraicTopology.Spectra`): naturality of suspension--loop currying and direct
  `K = S⁰` stabilization intertwining.
* `weakEquivalence_mappingSpacePre_freeStabilizationMap_unit_iff`,
  `isSimplicialOmegaSpectrum_iff_freeStabilizationMap_unit`,
  `isPositiveSimplicialOmegaSpectrum_iff_freeStabilizationMap_unit`, and
  `IsOmegaSpectrum.bijective_mapPi0_mappingSpacePre_freeStabilizationMap_unit` (in
  `PaperLib.AlgebraicTopology.Spectra`): simplicial and positive simplicial $\Omega$-spectrum
  characterizations and $\pi_0$-bijectivity via `Map(λ_{n, S⁰}, E)`.
* `nontrivial_mappingSpace_free_zero_unit`,
  `weakEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_succ`,
  `not_weakEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_zero`, and
  `not_isWeakHomotopyEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_zero` (in
  `PaperLib.AlgebraicTopology.Spectra`): non-vacuity and level-zero separation witnesses on
  `levelZeroSphereSpectrum`.

## References

* M. Hovey, B. Shipley, and J. Smith, *Symmetric spectra* (2000), Journal of the American
  Mathematical Society 13, Sections 1.2, 2.2, 3.1, and 3.4, doi:10.1090/s0894-0347-99-00320-3.
* P. S. Hirschhorn, *Model Categories and Their Localizations* (2009), Mathematical Surveys and
  Monographs 99, American Mathematical Society, doi:10.1090/surv/099.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, Ch. I, §§3–4 and Ch. II, §§2–3, doi:10.1007/978-3-0346-0189-4,
  ISBN 978-3-0346-0188-7, MR2840650.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. IV and Ch. VII, Section VII.7, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2,
  MR1712872.

## Tags

symmetric spectra, free spectrum, mapping space, stabilization, omega spectrum
-/

public section

open CategoryTheory MonoidalCategory HomotopicalAlgebra TauCeti TauCeti.SymmetricSpectrum
open PaperLib.SymmetricSpectrum
open SSet.modelCategoryQuillen
open scoped Simplicial

namespace PaperLib.AlgebraicTopology.Spectra

/-! ### Part (1): Functorial naturality and Kan-complex transfer for free mapping spaces -/

/-- Contravariant naturality of `freeMappingSpaceNatIso` in `K`. -/
@[reassoc]
lemma mappingSpacePreNatTrans_free_map_comp_freeMappingSpaceNatIso_hom (n : ℕ)
    {K K' : PointedSSet.{0}} (g : K ⟶ K') :
    mappingSpacePreNatTrans ((free n).map g) ≫ (freeMappingSpaceNatIso n K).hom =
      (freeMappingSpaceNatIso n K').hom ≫
        Functor.whiskerLeft (evaluation n) (MonoidalClosed.pre g) := by
  ext E : 2
  simp only [NatTrans.comp_app, mappingSpacePreNatTrans_app, freeMappingSpaceNatIso_hom_app,
    Functor.whiskerLeft_app]
  exact mappingSpacePre_comp_freeMappingSpaceIso_hom n g E

/-- When `E_n` is a Kan complex, `Map(F_n K, E)` is a Kan complex for every `K`. -/
scoped instance kanComplex_mappingSpace_free_obj (n : ℕ) (K : PointedSSet.{0})
    (E : SymmetricSpectrum) [SSet.KanComplex ((evaluation n).obj E).right] :
    SSet.KanComplex ((mappingSpace ((free n).obj K)).obj E).right := by
  have : SSet.KanComplex ((CategoryTheory.ihom K).obj ((evaluation n).obj E)).right :=
    PointedSSet.kanComplex_ihom K ((evaluation n).obj E)
  exact kanComplex_right_of_iso (freeMappingSpaceIso n K E).symm

/-! ### Part (2): Stabilization naturality and suspended-unit specialization -/

private lemma ihomCurry_naturality {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] (A K : C) {Y Y' : C} (f : Y ⟶ Y') :
    (CategoryTheory.ihom (A ⊗ K)).map f ≫ MonoidalClosed.ihomCurry A K Y' =
      MonoidalClosed.ihomCurry A K Y ≫
        (CategoryTheory.ihom K).map ((CategoryTheory.ihom A).map f) := by
  apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_uncurry_ihomCurry, MonoidalClosed.uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, ihom.ev_naturality, Category.assoc]

private lemma pre_whiskerLeft_comp_ihomCurry {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] (A : C) {K K' : C} (g : K ⟶ K') (Y : C) :
    (MonoidalClosed.pre (A ◁ g)).app Y ≫ MonoidalClosed.ihomCurry A K Y =
      MonoidalClosed.ihomCurry A K' Y ≫
        (MonoidalClosed.pre g).app ((CategoryTheory.ihom A).obj Y) := by
  apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_uncurry_ihomCurry, MonoidalClosed.uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
    ← associator_inv_naturality_middle_assoc]

/-- Contravariant naturality of `mappingSpacePre (freeStabilizationMap n K) E` in `K`. -/
@[reassoc]
lemma mappingSpacePre_freeStabilizationMap_naturality_left (n : ℕ) {K K' : PointedSSet.{0}}
    (g : K ⟶ K') (E : SymmetricSpectrum) :
    mappingSpacePre ((free n).map g) E ≫ mappingSpacePre (freeStabilizationMap n K) E =
      mappingSpacePre (freeStabilizationMap n K') E ≫
        mappingSpacePre ((free (1 + n)).map (PointedSSet.circle ◁ g)) E := by
  rw [← mappingSpacePre_comp, ← mappingSpacePre_comp, freeStabilizationMap_naturality]

/-- Naturality of `(MonoidalClosed.ihomCurryIso PointedSSet.circle K Y).hom` in `Y`. -/
@[scoped simp↓, reassoc]
lemma ihomCurryIso_circle_hom_naturality (K : PointedSSet.{0}) {Y Y' : PointedSSet.{0}}
    (f : Y ⟶ Y') :
    (CategoryTheory.ihom (PointedSSet.circle ⊗ K)).map f ≫
        (MonoidalClosed.ihomCurryIso PointedSSet.circle K Y').hom =
      (MonoidalClosed.ihomCurryIso PointedSSet.circle K Y).hom ≫
        (CategoryTheory.ihom K).map (PointedSSet.loops.map f) :=
  ihomCurry_naturality PointedSSet.circle K f

/-- Natural isomorphism `Map_*(S¹ ∧ K, -) ≅ Map_*(K, Ω -)` on `PointedSSet.{0}`. -/
noncomputable def suspensionLoopCurryNatIso (K : PointedSSet.{0}) :
    CategoryTheory.ihom (PointedSSet.circle ⊗ K) ≅
      PointedSSet.loops ⋙ CategoryTheory.ihom K :=
  NatIso.ofComponents (fun Y ↦ MonoidalClosed.ihomCurryIso PointedSSet.circle K Y)
    (ihomCurryIso_circle_hom_naturality K)

/-- Component formula for `suspensionLoopCurryNatIso K` at `Y`. -/
@[simp, grind =] lemma suspensionLoopCurryNatIso_app (K Y : PointedSSet.{0}) :
    (suspensionLoopCurryNatIso K).app Y = MonoidalClosed.ihomCurryIso PointedSSet.circle K Y :=
  (rfl)

/-- Contravariant naturality of `(MonoidalClosed.ihomCurryIso PointedSSet.circle K Y).hom` in
`K`. -/
@[scoped simp↓, reassoc]
lemma pre_whiskerLeft_comp_ihomCurryIso_circle_hom {K K' : PointedSSet.{0}} (g : K ⟶ K')
    (Y : PointedSSet.{0}) :
    (MonoidalClosed.pre (PointedSSet.circle ◁ g)).app Y ≫
        (MonoidalClosed.ihomCurryIso PointedSSet.circle K Y).hom =
      (MonoidalClosed.ihomCurryIso PointedSSet.circle K' Y).hom ≫
        (MonoidalClosed.pre g).app (PointedSSet.loops.obj Y) :=
  pre_whiskerLeft_comp_ihomCurry PointedSSet.circle g Y

/-- Unit specialization `Map(F_{1+n}(S¹ ∧ S⁰), -) ≅ Ω ((-)_{1+n})`. -/
noncomputable def freeSuspendedUnitMappingSpaceNatIso (n : ℕ) :
    mappingSpace ((free (1 + n)).obj (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0})) ≅
      evaluation (1 + n) ⋙ PointedSSet.loops :=
  let e : CategoryTheory.ihom (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) ≅
      CategoryTheory.ihom PointedSSet.circle :=
    { hom := MonoidalClosed.pre (ρ_ PointedSSet.circle).inv
      inv := MonoidalClosed.pre (ρ_ PointedSSet.circle).hom
      hom_inv_id := by rw [← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]
      inv_hom_id := by rw [← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id] }
  freeMappingSpaceNatIso (1 + n) (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) ≪≫
    Functor.isoWhiskerLeft (evaluation (1 + n)) e

/-- Component isomorphism `Map(F_{1+n}(S¹ ∧ S⁰), E) ≅ Ω E_{1+n}`, natural in `E`. -/
noncomputable def freeSuspendedUnitMappingSpaceIso (n : ℕ) (E : SymmetricSpectrum) :
    (mappingSpace ((free (1 + n)).obj (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}))).obj E ≅
      PointedSSet.loops.obj ((evaluation (1 + n)).obj E) :=
  (freeSuspendedUnitMappingSpaceNatIso n).app E

/-- Definitional unfolding of `freeSuspendedUnitMappingSpaceIso n E` as the component of
`freeSuspendedUnitMappingSpaceNatIso n` at `E`. -/
lemma freeSuspendedUnitMappingSpaceIso_def (n : ℕ) (E : SymmetricSpectrum) :
    freeSuspendedUnitMappingSpaceIso n E = (freeSuspendedUnitMappingSpaceNatIso n).app E := (rfl)

/-- Component formula for `freeSuspendedUnitMappingSpaceNatIso n` at `E`. -/
@[simp, grind =] lemma freeSuspendedUnitMappingSpaceNatIso_app (n : ℕ) (E : SymmetricSpectrum) :
    (freeSuspendedUnitMappingSpaceNatIso n).app E = freeSuspendedUnitMappingSpaceIso n E := (rfl)

/-- Naturality of `freeSuspendedUnitMappingSpaceIso` in `E`. -/
@[reassoc]
lemma freeSuspendedUnitMappingSpaceIso_hom_naturality (n : ℕ) {E E' : SymmetricSpectrum}
    (f : E ⟶ E') :
    (mappingSpace ((free (1 + n)).obj (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}))).map f ≫
        (freeSuspendedUnitMappingSpaceIso n E').hom =
      (freeSuspendedUnitMappingSpaceIso n E).hom ≫
        PointedSSet.loops.map ((evaluation (1 + n)).map f) :=
  (freeSuspendedUnitMappingSpaceNatIso n).hom.naturality f

/-- At `K = S⁰`, precomposition with `freeStabilizationMap n S⁰` on mapping spaces identifies
directly with the adjoint structure map `E_n ⟶ Ω E_{1+n}`. -/
@[reassoc]
theorem mappingSpacePre_freeStabilizationMap_unit_comp_freeSuspendedUnitMappingSpaceIso_hom
    (n : ℕ) (E : SymmetricSpectrum) :
    mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E ≫
        (freeSuspendedUnitMappingSpaceIso n E).hom =
      (freeUnitMappingSpaceIso n E).hom ≫ E.smashPowAdjointStructureMap n := by
  simp only [freeSuspendedUnitMappingSpaceIso_def, freeSuspendedUnitMappingSpaceNatIso,
    Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, freeMappingSpaceNatIso_hom_app]
  exact mappingSpacePre_freeStabilizationMap_unit_comp_freeUnitMappingSpaceIso n E

/-! ### Part (3): Stabilization characterization of $\Omega$-spectrum classes -/

/-- `Map(λ_{n, S⁰}, E)` is a Kan--Quillen weak equivalence of simplicial sets iff the adjoint
structure map `E_n ⟶ Ω E_{1+n}` is a weak equivalence. -/
theorem weakEquivalence_mappingSpacePre_freeStabilizationMap_unit_iff (n : ℕ)
    (E : SymmetricSpectrum) :
    HomotopicalAlgebra.WeakEquivalence
        (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right ↔
      HomotopicalAlgebra.WeakEquivalence (E.smashPowAdjointStructureMap n).right := by
  have hcomm : (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right ≫
      (PointedSSet.forgetBasepoint.mapIso (freeSuspendedUnitMappingSpaceIso n E)).hom =
      (PointedSSet.forgetBasepoint.mapIso (freeUnitMappingSpaceIso n E)).hom ≫
      (E.smashPowAdjointStructureMap n).right :=
    congrArg Under.Hom.right
      (mappingSpacePre_freeStabilizationMap_unit_comp_freeSuspendedUnitMappingSpaceIso_hom n E)
  simp only [HomotopicalAlgebra.weakEquivalence_iff]
  have he₁ := mem_weakEquivalences
    (PointedSSet.forgetBasepoint.mapIso (freeUnitMappingSpaceIso n E)).hom
  have he₂ := mem_weakEquivalences
    (PointedSSet.forgetBasepoint.mapIso (freeSuspendedUnitMappingSpaceIso n E)).hom
  exact ⟨fun hf ↦ (weakEquivalences SSet.{0}).of_precomp _ _ he₁
      (hcomm ▸ (weakEquivalences SSet.{0}).comp_mem _ _ hf he₂),
    fun hg ↦ (weakEquivalences SSet.{0}).of_postcomp _ _ he₂
      (hcomm.symm ▸ (weakEquivalences SSet.{0}).comp_mem _ _ he₁ hg)⟩

/-- A level-fibrant symmetric spectrum `E` is a simplicial $\Omega$-spectrum iff
`Map(λ_{n, S⁰}, E)` is a weak equivalence of simplicial sets for every `n : ℕ`. -/
theorem isSimplicialOmegaSpectrum_iff_freeStabilizationMap_unit (E : SymmetricSpectrum)
    [IsLevelFibrant E] :
    IsSimplicialOmegaSpectrum E ↔
      ∀ n : ℕ, HomotopicalAlgebra.WeakEquivalence
        (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right := by
  rw [isSimplicialOmegaSpectrum_iff, and_iff_right ‹IsLevelFibrant E›]
  exact forall_congr' fun n ↦
    (weakEquivalence_mappingSpacePre_freeStabilizationMap_unit_iff n E).symm

/-- A level-fibrant symmetric spectrum `E` is a positive simplicial $\Omega$-spectrum iff
`Map(λ_{k + 1, S⁰}, E)` is a weak equivalence of simplicial sets for every `k : ℕ`. -/
theorem isPositiveSimplicialOmegaSpectrum_iff_freeStabilizationMap_unit (E : SymmetricSpectrum)
    [IsLevelFibrant E] :
    IsPositiveSimplicialOmegaSpectrum E ↔
      ∀ k : ℕ, HomotopicalAlgebra.WeakEquivalence
        (mappingSpacePre (freeStabilizationMap (k + 1) (𝟙_ PointedSSet.{0})) E).right := by
  rw [isPositiveSimplicialOmegaSpectrum_iff, and_iff_right ‹IsLevelFibrant E›]
  exact forall_congr' fun k ↦
    (weakEquivalence_mappingSpacePre_freeStabilizationMap_unit_iff (k + 1) E).symm

/-- For every $\Omega$-spectrum `E` and every `n : ℕ`, `Map(λ_{n, S⁰}, E)` induces a bijection
on connected components $\pi_0$. -/
theorem IsOmegaSpectrum.bijective_mapPi0_mappingSpacePre_freeStabilizationMap_unit
    (E : SymmetricSpectrum) [E.IsOmegaSpectrum] (n : ℕ) :
    Function.Bijective (SSet.mapπ₀
      (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right) := by
  have hf : SSet.IsWeakHomotopyEquivalence
      (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right :=
    (isOmegaSpectrum_iff_freeStabilizationMap_unit E).1 inferInstance n
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1 hf
  refine Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ g,
    fun c ↦ by rw [← SSet.mapπ₀_comp_apply, H₁.mapπ₀_eq, SSet.mapπ₀_id_apply],
    fun c ↦ by rw [← SSet.mapπ₀_comp_apply, H₂.mapπ₀_eq, SSet.mapπ₀_id_apply]⟩

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity witness: the vertices of `Map(F_0 S⁰, F_0 S⁰)` are nontrivial. -/
theorem nontrivial_mappingSpace_free_zero_unit :
    Nontrivial
      (((mappingSpace ((free 0).obj (𝟙_ PointedSSet.{0}))).obj
        ((free 0).obj (𝟙_ PointedSSet.{0}))).right.obj (Opposite.op ⦋0⦌)) := by
  let S0 : PointedSSet.{0} := 𝟙_ PointedSSet.{0}
  let F0 : SymmetricSpectrum := (free 0).obj S0
  let e : ((mappingSpace F0).obj F0).right.obj (Opposite.op ⦋0⦌) ≃
      (S0.right.obj (Opposite.op ⦋0⦌)) :=
    (((CategoryTheory.evaluation SimplexCategoryᵒᵖ Type).obj (Opposite.op ⦋0⦌)).mapIso
      (PointedSSet.forgetBasepoint.mapIso
        (freeUnitMappingSpaceIso 0 F0 ≪≫
          (TauCeti.SymmetricSpectrum.suspensionLevelIso S0 0).symm ≪≫
          (ρ_ (PointedSSet.circle.smashPow (Fin 0))) ≪≫
          (PointedSSet.circle.smashPowUnitIso (Fin 0)).symm))).toEquiv
  have : Nontrivial (S0.right.obj (Opposite.op ⦋0⦌)) :=
    ⟨⟨PointedSSet.tensorUnitSimplex _, S0.point _,
      PointedSSet.tensorUnitSimplex_ne_point _⟩⟩
  exact e.nontrivial

/-- Positive separation witness: at every positive level `k + 1`, the stabilization mapping-space
morphism of `levelZeroSphereSpectrum` is a Kan--Quillen weak equivalence. -/
theorem weakEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_succ (k : ℕ) :
    HomotopicalAlgebra.WeakEquivalence
      (mappingSpacePre (freeStabilizationMap (k + 1) (𝟙_ PointedSSet.{0}))
        levelZeroSphereSpectrum).right :=
  (isPositiveSimplicialOmegaSpectrum_iff_freeStabilizationMap_unit
    levelZeroSphereSpectrum).1 inferInstance k

/-- Negative separation witness: at level `0`, the stabilization mapping-space morphism of
`levelZeroSphereSpectrum` is not a Kan--Quillen weak equivalence. -/
theorem not_weakEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_zero :
    ¬ HomotopicalAlgebra.WeakEquivalence
      (mappingSpacePre (freeStabilizationMap 0 (𝟙_ PointedSSet.{0}))
        levelZeroSphereSpectrum).right := by
  intro h0; apply not_isSimplicialOmegaSpectrum_levelZeroSphereSpectrum
  rw [isSimplicialOmegaSpectrum_iff_freeStabilizationMap_unit]
  rintro (_ | k); · exact h0
  · exact weakEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_succ k

/-- Negative separation witness: at level `0`, the stabilization mapping-space morphism of
`levelZeroSphereSpectrum` is not a Kan-complex-tested weak homotopy equivalence. -/
theorem not_isWeakHomotopyEquivalence_mappingSpacePre_freeStabilizationMap_levelZeroSphere_zero :
    ¬ SSet.IsWeakHomotopyEquivalence
      (mappingSpacePre (freeStabilizationMap 0 (𝟙_ PointedSSet.{0}))
        levelZeroSphereSpectrum).right := by
  intro h0; apply not_isOmegaSpectrum_levelZeroSphereSpectrum
  rw [isOmegaSpectrum_iff]; refine ⟨inferInstance, ?_⟩
  rintro (_ | k)
  · exact (isWeakHomotopyEquivalence_mappingSpacePre_unit_iff 0
      levelZeroSphereSpectrum).1 h0
  · have : IsIso (levelZeroSphereSpectrum.smashPowAdjointStructureMap (k + 1)).right :=
      isIso_levelZeroSphereSpectrum_smashPowAdjointStructureMap_succ k
    infer_instance

end PaperLib.AlgebraicTopology.Spectra
