module

public import PaperLib.AlgebraicTopology.DGNerve.HomotopyInvariance
public import PaperLib.AlgebraicTopology.DGNerve.Limits
public import PaperLib.AlgebraicTopology.DGNerve.PrismHomotopy.HomotopyEquiv
public import PaperLib.AlgebraicTopology.DGNerve.PrismHomotopy.Naturality
public import PaperLib.AlgebraicTopology.DGNerve.PrismHomotopy.Prism
public import PaperLib.CategoryTheory.InfinityCategory.EssentialImage
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.CategoryTheory.DG.QuasiEquivalence

import all PaperLib.AlgebraicTopology.DGNerve.Limits
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.AlgebraicTopology.DGNerve.HomotopyGroups
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization


/-!
# Connective Quasi-Isomorphism Criterion and Quasi-Equivalences of Differential Graded Nerves

This module completes the characterization of simplicial homotopy equivalences on connective
Dold–Kan spaces and proves how differential graded functors and quasi-equivalences act on
`TauCeti.dgNerve`:

1. **Connective Dold–Kan four-way equivalence**: a chain map `f : A ⟶ B` in
   `ChainComplex (ModuleCat R) ℕ` is a quasi-isomorphism iff its Dold–Kan image is a simplicial
   (weak) homotopy equivalence, yielding four-way `List.TFAE` criteria and universe-lifted
   equivalences for `simplexChainMapsMap` and `cochainToSSet`.
2. **Mapping-space equivalences and reflection**: a differential graded functor `F : C → D`
   induces cohomology isomorphisms in degrees `d ≤ 0` on Hom complexes iff `F.mapDGNerve` induces
   simplicial (weak) homotopy equivalences on right mapping spaces (implying `IsFullyFaithful`).
3. **Quasi-equivalences**: if `F` is a quasi-equivalence, `F.mapDGNerve` is fully faithful,
   essentially surjective, and induces an equivalence `SSet.mapHomotopyCategory F.mapDGNerve`.
4. **Sharpness witnesses over `ℤ`**: `sharpPosDegFunctor` has invertible `mapDGNerve` yet fails
   `IsIso` on `H¹` and `IsQuasiFullyFaithful`; `sharpQuasiEquivFunctor` into `CodiscreteBoolDG`
   is a non-surjective quasi-equivalence.

## Main declarations
* `ChainComplex.exists_homotopy_inverse_doldKanΓ_iff_quasiIso`,
  `ChainComplex.isWeakHomotopyEquivalence_doldKanΓ_iff_quasiIso`.
* `CochainComplex.exists_homotopy_inverse_simplexChainMapsMap_iff`,
  `CochainComplex.isWeakHomotopyEquivalence_simplexChainMapsMap_iff`,
  `CochainComplex.isWeakHomotopyEquivalence_simplexChainMapsMap_tfae`,
  `CochainComplex.exists_homotopy_inverse_ulift_simplexChainMapsMap_iff`,
  `CochainComplex.isWeakHomotopyEquivalence_ulift_simplexChainMapsMap_iff`,
  `CochainComplex.weakEquivalence_ulift_simplexChainMapsMap_of_isIso_homologyMap_le_zero`.
* `TauCeti.exists_homotopy_inverse_cochainToSSet_map_iff`,
  `TauCeti.isWeakHomotopyEquivalence_cochainToSSet_map_iff`,
  `TauCeti.isWeakHomotopyEquivalence_cochainToSSet_map_tfae`,
  `TauCeti.exists_homotopy_inverse_ulift_cochainToSSet_map_iff`,
  `TauCeti.isWeakHomotopyEquivalence_ulift_cochainToSSet_map_iff`,
  `TauCeti.weakEquivalence_ulift_cochainToSSet_map_of_isIso_homologyMap_le_zero`.
* `CategoryTheory.EnrichedFunctor.exists_homotopy_inverse_rightMappingSpace_mapDGNerve`,
  `EnrichedFunctor.isWeakHomotopyEquivalence_rightMappingSpace_of_isIso_homologyMap_le_zero`,
  `CategoryTheory.EnrichedFunctor.isFullyFaithful_mapDGNerve_of_isIso_homologyMap_le_zero`,
  `EnrichedFunctor.IsQuasiFullyFaithful.exists_homotopy_inverse_rightMappingSpace_mapDGNerve`,
  `CategoryTheory.EnrichedFunctor.IsQuasiFullyFaithful.isFullyFaithful_mapDGNerve`,
  `CategoryTheory.EnrichedFunctor.isWeakHomotopyEquivalence_rightMappingSpace_mapDGNerve_iff`,
  `CategoryTheory.EnrichedFunctor.isIso_homologyMap_le_zero_of_isWeakHomotopyEquivalence`.
* `EnrichedFunctor.IsQuasiEquivalence.exists_homotopy_inverse_rightMappingSpace_mapDGNerve`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.isFullyFaithful_mapDGNerve`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.isEquivalence_mapHomotopyCategory_mapDGNerve`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.isEssentiallySurjective_mapDGNerve`.
* `TauCeti.DiscreteBoolDG`, `TauCeti.dgNerve.sharpPosDegFunctor`,
  `TauCeti.dgNerve.isIso_sharpPosDegFunctor_mapDGNerve`,
  `TauCeti.dgNerve.not_isIso_homologyMap_sharpPosDegFunctor_one`,
  `TauCeti.dgNerve.not_isQuasiFullyFaithful_sharpPosDegFunctor`,
  `TauCeti.CodiscreteBoolDG`, `TauCeti.dgNerve.sharpQuasiEquivFunctor`,
  `TauCeti.dgNerve.isQuasiEquivalence_sharpQuasiEquivFunctor`,
  `TauCeti.dgNerve.not_surjective_sharpQuasiEquivFunctor_obj`.
-/

public section
open CategoryTheory Limits Opposite Simplicial HomologicalComplex ComplexShape
open HomotopicalAlgebra SSet TauCeti
open scoped SSet.modelCategoryQuillen

/-! ### 1. Connective Dold–Kan four-way characterizations and universe lifts -/

section SimplicialHomotopyTransfer
universe w

private lemma isWeakHomotopyEquivalence_of_iso_arrow {X₁ Y₁ X₂ Y₂ : SSet.{w}}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hcomm : f₁ ≫ eY.hom = eX.hom ≫ f₂) :
    IsWeakHomotopyEquivalence f₁ ↔ IsWeakHomotopyEquivalence f₂ := by
  constructor <;> intro h
  · have : IsWeakHomotopyEquivalence (f₁ ≫ eY.hom) := inferInstance
    rw [hcomm] at this
    exact IsWeakHomotopyEquivalence.of_precomp eX.hom f₂
  · have : IsWeakHomotopyEquivalence (eX.hom ≫ f₂) := inferInstance
    rw [← hcomm] at this
    exact IsWeakHomotopyEquivalence.of_postcomp f₁ eY.hom

private lemma exists_homotopy_inverse_of_iso_arrow {X₁ Y₁ X₂ Y₂ : SSet.{w}}
    [KanComplex X₁] [KanComplex Y₁] [KanComplex X₂] [KanComplex Y₂]
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hcomm : f₁ ≫ eY.hom = eX.hom ≫ f₂) :
    (∃ g₁ : Y₁ ⟶ X₁, Nonempty (SSet.Homotopy (f₁ ≫ g₁) (𝟙 X₁)) ∧
      Nonempty (SSet.Homotopy (g₁ ≫ f₁) (𝟙 Y₁))) ↔
      ∃ g₂ : Y₂ ⟶ X₂, Nonempty (SSet.Homotopy (f₂ ≫ g₂) (𝟙 X₂)) ∧
        Nonempty (SSet.Homotopy (g₂ ≫ f₂) (𝟙 Y₂)) := by
  rw [← isWeakHomotopyEquivalence_iff_exists_homotopy_inverse,
    ← isWeakHomotopyEquivalence_iff_exists_homotopy_inverse]
  exact isWeakHomotopyEquivalence_of_iso_arrow eX eY hcomm
end SimplicialHomotopyTransfer

namespace ChainComplex
section DoldKanCriterion
universe v

variable {R : Type v} [Ring R] {A B : ChainComplex (ModuleCat.{v} R) ℕ}

/-- A morphism `f : A ⟶ B` of nonnegatively graded chain complexes of `R`-modules induces a
simplicial homotopy equivalence on underlying Dold–Kan simplicial sets if and only if `f` is a
quasi-isomorphism. -/
theorem exists_homotopy_inverse_doldKanΓ_iff_quasiIso (f : A ⟶ B) :
    (∃ g : Idempotents.DoldKan.Γ.obj B ⋙ forget (ModuleCat.{v} R) ⟶
          Idempotents.DoldKan.Γ.obj A ⋙ forget (ModuleCat.{v} R),
        Nonempty (SSet.Homotopy
          (Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R)) ≫ g)
          (𝟙 _)) ∧
        Nonempty (SSet.Homotopy
          (g ≫ Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R)))
          (𝟙 _))) ↔
      QuasiIso f := by
  refine ⟨quasiIso_of_exists_homotopy_inverse_doldKanΓ f, fun hf ↦ ?_⟩
  obtain ⟨P, Q, α_A, α_B, φ, ψ, -, -, hqiA, hqiB, hsurjA, hsurjB,
    ⟨H₁⟩, ⟨H₂⟩, ⟨Hcomm⟩⟩ :=
    @exists_projective_homotopyEquiv_of_quasiIso R _ A B f hf
  let fΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R))
  let αAΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map α_A) (forget (ModuleCat.{v} R))
  let αBΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map α_B) (forget (ModuleCat.{v} R))
  let φΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map φ) (forget (ModuleCat.{v} R))
  let ψΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map ψ) (forget (ModuleCat.{v} R))
  obtain ⟨sA, hsA_id, ⟨HsA⟩⟩ :=
    @exists_homotopy_inverse_doldKanΓ_of_surjective_quasiIso R _ P A α_A hqiA hsurjA
  obtain ⟨sB, hsB_id, ⟨HsB⟩⟩ :=
    @exists_homotopy_inverse_doldKanΓ_of_surjective_quasiIso R _ Q B α_B hqiB hsurjB
  have hαA : IsWeakHomotopyEquivalence αAΓ :=
    .of_homotopy αAΓ HsA (RelativeMorphism.Homotopy.ofEq (congrArg _ hsA_id))
  have hαB : IsWeakHomotopyEquivalence αBΓ :=
    .of_homotopy αBΓ HsB (RelativeMorphism.Homotopy.ofEq (congrArg _ hsB_id))
  have hH₁ := doldKanΓHomotopy H₁
  rw [Idempotents.DoldKan.Γ.map_comp, Functor.whiskerRight_comp,
    Idempotents.DoldKan.Γ.map_id, Functor.whiskerRight_id'] at hH₁
  have hH₂ := doldKanΓHomotopy H₂
  rw [Idempotents.DoldKan.Γ.map_comp, Functor.whiskerRight_comp,
    Idempotents.DoldKan.Γ.map_id, Functor.whiskerRight_id'] at hH₂
  have hφ : IsWeakHomotopyEquivalence φΓ := .of_homotopy φΓ hH₁ hH₂
  have hHcomm := doldKanΓHomotopy Hcomm
  rw [Idempotents.DoldKan.Γ.map_comp, Functor.whiskerRight_comp,
    Idempotents.DoldKan.Γ.map_comp, Functor.whiskerRight_comp] at hHcomm
  have hcomp_left : IsWeakHomotopyEquivalence (φΓ ≫ αBΓ) := inferInstance
  have hcomp_right : IsWeakHomotopyEquivalence (αAΓ ≫ fΓ) := by
    rw [isWeakHomotopyEquivalence_iff_homotopy]
    intro Z _
    refine ⟨fun u ↦ ?_, fun h h' ⟨K⟩ ↦ ?_⟩
    · obtain ⟨v, ⟨Hv⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy (φΓ ≫ αBΓ) u
      obtain ⟨Hsymm⟩ := (hHcomm.postcomp v).nonempty_symm
      exact ⟨v, Hsymm.nonempty_trans Hv⟩
    · obtain ⟨Hleft⟩ := (hHcomm.postcomp h).nonempty_trans K
      obtain ⟨Hsymm⟩ := (hHcomm.postcomp h').nonempty_symm
      exact IsWeakHomotopyEquivalence.nonempty_homotopy (φΓ ≫ αBΓ)
        (Hleft.nonempty_trans Hsymm)
  have hfΓ : IsWeakHomotopyEquivalence fΓ := IsWeakHomotopyEquivalence.of_precomp αAΓ fΓ
  exact (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse fΓ).1 hfΓ

/-- A morphism `f : A ⟶ B` in `ChainComplex (ModuleCat R) ℕ` induces a simplicial weak homotopy
equivalence on underlying Dold–Kan simplicial sets if and only if `f` is a quasi-isomorphism. -/
theorem isWeakHomotopyEquivalence_doldKanΓ_iff_quasiIso (f : A ⟶ B) :
    IsWeakHomotopyEquivalence
        (Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R))) ↔
      QuasiIso f :=
  (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).trans
    (exists_homotopy_inverse_doldKanΓ_iff_quasiIso f)
end DoldKanCriterion
end ChainComplex

namespace CochainComplex
section ConnectiveTFAE
universe u v

variable {R : Type v} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L)

/-- For any morphism `φ : K ⟶ L` in `CochainComplex (ModuleCat R) ℤ`, `simplexChainMapsMap φ`
admits a simplicial homotopy inverse if and only if `φ` induces isomorphisms on cohomology in all
nonpositive degrees `d ≤ 0`. -/
theorem exists_homotopy_inverse_simplexChainMapsMap_iff :
    (∃ g : L.simplexChainMaps ⟶ K.simplexChainMaps,
      Nonempty (SSet.Homotopy (simplexChainMapsMap φ ≫ g) (𝟙 K.simplexChainMaps)) ∧
        Nonempty (SSet.Homotopy (g ≫ simplexChainMapsMap φ) (𝟙 L.simplexChainMaps))) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) := by
  rw [exists_homotopy_inverse_of_iso_arrow K.simplexChainMapsIso L.simplexChainMapsIso
    (simplexChainMapsIso_hom_naturality φ).symm,
    ChainComplex.exists_homotopy_inverse_doldKanΓ_iff_quasiIso,
    quasiIso_truncLE'Map_embeddingDownNat_iff]

/-- For any morphism `φ : K ⟶ L` in `CochainComplex (ModuleCat R) ℤ`, `simplexChainMapsMap φ`
is a simplicial weak homotopy equivalence if and only if `φ` induces isomorphisms on cohomology in
all nonpositive degrees `d ≤ 0`. -/
theorem isWeakHomotopyEquivalence_simplexChainMapsMap_iff :
    IsWeakHomotopyEquivalence (simplexChainMapsMap φ) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) :=
  (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).trans
    (exists_homotopy_inverse_simplexChainMapsMap_iff φ)

/-- **Four-way characterization of simplicial homotopy equivalences on normalized simplex chain
maps**: for every morphism `φ : K ⟶ L` in `CochainComplex (ModuleCat R) ℤ`, cohomology
isomorphism in all degrees `d ≤ 0`, quasi-isomorphism on `τ_{≤ 0}`, simplicial homotopy
equivalence on `simplexChainMaps`, and simplicial weak homotopy equivalence on `simplexChainMaps`
are equivalent. -/
theorem isWeakHomotopyEquivalence_simplexChainMapsMap_tfae :
    List.TFAE
      [∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d),
        QuasiIso (HomologicalComplex.truncLE'Map φ embeddingDownNat),
        ∃ g : L.simplexChainMaps ⟶ K.simplexChainMaps,
          Nonempty (SSet.Homotopy (simplexChainMapsMap φ ≫ g) (𝟙 K.simplexChainMaps)) ∧
            Nonempty (SSet.Homotopy (g ≫ simplexChainMapsMap φ) (𝟙 L.simplexChainMaps)),
        IsWeakHomotopyEquivalence (simplexChainMapsMap φ)] := by
  tfae_have 2 ↔ 1 := quasiIso_truncLE'Map_embeddingDownNat_iff φ
  tfae_have 3 ↔ 1 := exists_homotopy_inverse_simplexChainMapsMap_iff φ
  tfae_have 4 ↔ 1 := isWeakHomotopyEquivalence_simplexChainMapsMap_iff φ
  tfae_finish

/-- Universe-lifted `simplexChainMapsMap φ` admits a simplicial homotopy inverse in
`SSet.{max v u}` if and only if `φ` induces cohomology isomorphisms in all degrees `d ≤ 0`. -/
theorem exists_homotopy_inverse_ulift_simplexChainMapsMap_iff :
    (∃ G : SSet.uliftFunctor.{u, v}.obj L.simplexChainMaps ⟶
          SSet.uliftFunctor.{u, v}.obj K.simplexChainMaps,
        Nonempty (SSet.Homotopy
          (SSet.uliftFunctor.{u, v}.map (simplexChainMapsMap φ) ≫ G) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (G ≫ SSet.uliftFunctor.{u, v}.map (simplexChainMapsMap φ))
          (𝟙 _))) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) :=
  (SSet.exists_homotopy_inverse_uliftFunctor_map_iff.{u, v} _).trans
    (exists_homotopy_inverse_simplexChainMapsMap_iff φ)

/-- Universe-lifted `simplexChainMapsMap φ` is a simplicial weak homotopy equivalence in
`SSet.{max v u}` if and only if `φ` induces cohomology isomorphisms in all degrees `d ≤ 0`. -/
@[grind =]
theorem isWeakHomotopyEquivalence_ulift_simplexChainMapsMap_iff :
    IsWeakHomotopyEquivalence (SSet.uliftFunctor.{u, v}.map (simplexChainMapsMap φ)) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) :=
  (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).trans
    (exists_homotopy_inverse_ulift_simplexChainMapsMap_iff.{u, v} φ)

/-- If `φ : K ⟶ L` induces cohomology isomorphisms in all degrees `d ≤ 0`, then for every
universe `u` the lifted map `SSet.uliftFunctor.{u, v}.map (simplexChainMapsMap φ)` is a
Kan–Quillen weak equivalence. -/
theorem weakEquivalence_ulift_simplexChainMapsMap_of_isIso_homologyMap_le_zero
    (hφ : ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d)) :
    WeakEquivalence (SSet.uliftFunctor.{u, v}.map (simplexChainMapsMap φ)) := by
  obtain ⟨G, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    (exists_homotopy_inverse_ulift_simplexChainMapsMap_iff.{u, v} φ).2 hφ
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv _ G H₁ H₂
end ConnectiveTFAE
end CochainComplex

namespace TauCeti
section CochainToSSetTFAE
universe u v

variable {R : Type v} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L)

/-- `(cochainToSSet R).map φ` admits a simplicial homotopy inverse if and only if `φ` induces
cohomology isomorphisms in all nonpositive degrees `d ≤ 0`. -/
theorem exists_homotopy_inverse_cochainToSSet_map_iff :
    (∃ g : (cochainToSSet R).obj L ⟶ (cochainToSSet R).obj K,
      Nonempty (SSet.Homotopy ((cochainToSSet R).map φ ≫ g) (𝟙 ((cochainToSSet R).obj K))) ∧
        Nonempty (SSet.Homotopy
          (g ≫ (cochainToSSet R).map φ) (𝟙 ((cochainToSSet R).obj L)))) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) := by
  let eK := K.simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R K).symm
  let eL := L.simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R L).symm
  have hcomm :
      CochainComplex.simplexChainMapsMap φ ≫ eL.hom = eK.hom ≫ (cochainToSSet R).map φ := by
    simpa [eK, eL, Category.assoc] using
      (CochainComplex.simplexChainMapsIso_cochainToSSet_map φ).symm
  rw [← exists_homotopy_inverse_of_iso_arrow eK eL hcomm,
    CochainComplex.exists_homotopy_inverse_simplexChainMapsMap_iff]

/-- `(cochainToSSet R).map φ` is a simplicial weak homotopy equivalence if and only if `φ` induces
cohomology isomorphisms in all nonpositive degrees `d ≤ 0`. -/
theorem isWeakHomotopyEquivalence_cochainToSSet_map_iff :
    IsWeakHomotopyEquivalence ((cochainToSSet R).map φ) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) :=
  (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).trans
    (exists_homotopy_inverse_cochainToSSet_map_iff φ)

/-- **Four-way characterization of simplicial homotopy equivalences on `cochainToSSet`**: for every
morphism `φ : K ⟶ L` in `CochainComplex (ModuleCat R) ℤ` over a commutative ring `R`,
cohomology isomorphism in all degrees `d ≤ 0`, quasi-isomorphism on `τ_{≤ 0}`, simplicial
homotopy equivalence on `(cochainToSSet R).map φ`, and simplicial weak homotopy equivalence on
`(cochainToSSet R).map φ` are equivalent. -/
theorem isWeakHomotopyEquivalence_cochainToSSet_map_tfae :
    List.TFAE
      [∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d),
        QuasiIso (HomologicalComplex.truncLE'Map φ embeddingDownNat),
        ∃ g : (cochainToSSet R).obj L ⟶ (cochainToSSet R).obj K,
          Nonempty (SSet.Homotopy
            ((cochainToSSet R).map φ ≫ g) (𝟙 ((cochainToSSet R).obj K))) ∧
          Nonempty (SSet.Homotopy
            (g ≫ (cochainToSSet R).map φ) (𝟙 ((cochainToSSet R).obj L))),
        IsWeakHomotopyEquivalence ((cochainToSSet R).map φ)] := by
  tfae_have 2 ↔ 1 := CochainComplex.quasiIso_truncLE'Map_embeddingDownNat_iff φ
  tfae_have 3 ↔ 1 := exists_homotopy_inverse_cochainToSSet_map_iff φ
  tfae_have 4 ↔ 1 := isWeakHomotopyEquivalence_cochainToSSet_map_iff φ
  tfae_finish

/-- Universe-lifted `(cochainToSSet R).map φ` admits a simplicial homotopy inverse in
`SSet.{max v u}` if and only if `φ` induces cohomology isomorphisms in all degrees `d ≤ 0`. -/
theorem exists_homotopy_inverse_ulift_cochainToSSet_map_iff :
    (∃ G : SSet.uliftFunctor.{u, v}.obj ((cochainToSSet R).obj L) ⟶
          SSet.uliftFunctor.{u, v}.obj ((cochainToSSet R).obj K),
        Nonempty (SSet.Homotopy (SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map φ) ≫ G)
          (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (G ≫ SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map φ))
          (𝟙 _))) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) :=
  (SSet.exists_homotopy_inverse_uliftFunctor_map_iff.{u, v} _).trans
    (exists_homotopy_inverse_cochainToSSet_map_iff φ)

/-- Universe-lifted `(cochainToSSet R).map φ` is a simplicial weak homotopy equivalence in
`SSet.{max v u}` if and only if `φ` induces cohomology isomorphisms in all degrees `d ≤ 0`. -/
@[grind =]
theorem isWeakHomotopyEquivalence_ulift_cochainToSSet_map_iff :
    IsWeakHomotopyEquivalence (SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map φ)) ↔
      ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d) :=
  (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).trans
    (exists_homotopy_inverse_ulift_cochainToSSet_map_iff.{u, v} φ)

/-- If `φ : K ⟶ L` induces cohomology isomorphisms in all degrees `d ≤ 0`, then for every
universe `u` the lifted map `SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map φ)` is a
Kan–Quillen weak equivalence. -/
theorem weakEquivalence_ulift_cochainToSSet_map_of_isIso_homologyMap_le_zero
    (hφ : ∀ d : ℤ, d ≤ 0 → IsIso (HomologicalComplex.homologyMap φ d)) :
    WeakEquivalence (SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map φ)) := by
  obtain ⟨G, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    (exists_homotopy_inverse_ulift_cochainToSSet_map_iff.{u, v} φ).2 hφ
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv _ G H₁ H₂
end CochainToSSetTFAE
end TauCeti

/-! ### 2. Mapping-space equivalences, full faithfulness, and quasi-equivalences on `dgNerve` -/

namespace CategoryTheory.EnrichedFunctor
section DGNerveMappingSpaces
universe v u

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)

private lemma isWeakHomotopyEquivalence_rightMappingSpace_vertex_iff
    (x y : (dgNerve R C) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.mapDGNerve) ↔
      ∀ d : ℤ, d ≤ 0 →
        IsIso (HomologicalComplex.homologyMap (F.map (dgNerveEquiv R C x) (dgNerveEquiv R C y))
          d) := by
  set X := dgNerveEquiv R C x
  set Y := dgNerveEquiv R C y
  have hx : (dgNerveEquiv R C).symm X = x := (dgNerveEquiv R C).symm_apply_apply x
  have hy : (dgNerveEquiv R C).symm Y = y := (dgNerveEquiv R C).symm_apply_apply y
  rw [← hx, ← hy]
  have hEq :
      ((dgNerve R D).rightMappingSpace
        (F.mapDGNerve.app (Opposite.op ⦋0⦌) ((dgNerveEquiv R C).symm X))
        (F.mapDGNerve.app (Opposite.op ⦋0⦌) ((dgNerveEquiv R C).symm Y)) : SSet) =
      ((dgNerve R D).rightMappingSpace
        ((dgNerveEquiv R D).symm (F.obj X)) ((dgNerveEquiv R D).symm (F.obj Y)) : SSet) := by
    rw [dgNerve.mapDGNerve_app_dgNerveEquiv_symm, dgNerve.mapDGNerve_app_dgNerveEquiv_symm]
  let eX := dgNerve.rightMappingSpaceIso (R := R) X Y
  let eY := eqToIso hEq ≪≫ dgNerve.rightMappingSpaceIso (R := R) (F.obj X) (F.obj Y)
  have hcomm : rightMappingSpace.map ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y)
      F.mapDGNerve ≫ eY.hom =
      eX.hom ≫ SSet.uliftFunctor.{u, v}.map (CochainComplex.simplexChainMapsMap (F.map X Y)) := by
    simpa [eX, eY, Category.assoc] using dgNerve.rightMappingSpaceIso_mapDGNerve F X Y
  rw [isWeakHomotopyEquivalence_of_iso_arrow eX eY hcomm]
  exact CochainComplex.isWeakHomotopyEquivalence_ulift_simplexChainMapsMap_iff.{u, v} (F.map X Y)

private instance kanComplexRightMappingSpaceDGNerve (E : Type u) [DGCategory R E]
    (x y : (dgNerve R E) _⦋0⦌) :
    KanComplex ((dgNerve R E).rightMappingSpace x y : SSet.{max u v}) := by
  have hx : (dgNerveEquiv R E).symm (dgNerveEquiv R E x) = x :=
    (dgNerveEquiv R E).symm_apply_apply x
  have hy : (dgNerveEquiv R E).symm (dgNerveEquiv R E y) = y :=
    (dgNerveEquiv R E).symm_apply_apply y
  rw [← hx, ← hy]
  exact dgNerve.rightMappingSpace_kanComplex (R := R) (dgNerveEquiv R E x) (dgNerveEquiv R E y)

/-- If a differential graded functor `F : C → D` induces isomorphisms on Hom cohomology in every
nonpositive degree `d ≤ 0` at `(dgNerveEquiv R C x, dgNerveEquiv R C y)`, then the induced map on
right mapping spaces `rightMappingSpace.map x y F.mapDGNerve` admits a simplicial homotopy
inverse. -/
theorem exists_homotopy_inverse_rightMappingSpace_mapDGNerve (x y : (dgNerve R C) _⦋0⦌)
    (hF : ∀ d : ℤ, d ≤ 0 →
      IsIso (HomologicalComplex.homologyMap (F.map (dgNerveEquiv R C x) (dgNerveEquiv R C y)) d)) :
    ∃ g :
        ((dgNerve R D).rightMappingSpace (F.mapDGNerve.app _ x) (F.mapDGNerve.app _ y) : SSet) ⟶
          ((dgNerve R C).rightMappingSpace x y : SSet),
      Nonempty (SSet.Homotopy (rightMappingSpace.map x y F.mapDGNerve ≫ g) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (g ≫ rightMappingSpace.map x y F.mapDGNerve) (𝟙 _)) :=
  (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1
    ((isWeakHomotopyEquivalence_rightMappingSpace_vertex_iff F x y).2 hF)

/-- If `F : C → D` induces isomorphisms on Hom cohomology in every nonpositive degree `d ≤ 0` at
`(dgNerveEquiv R C x, dgNerveEquiv R C y)`, then `rightMappingSpace.map x y F.mapDGNerve` is a
simplicial weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_of_isIso_homologyMap_le_zero
    (x y : (dgNerve R C) _⦋0⦌)
    (hF : ∀ d : ℤ, d ≤ 0 →
      IsIso (HomologicalComplex.homologyMap (F.map (dgNerveEquiv R C x) (dgNerveEquiv R C y)) d)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.mapDGNerve) :=
  (isWeakHomotopyEquivalence_rightMappingSpace_vertex_iff F x y).2 hF

/-- If `F : C → D` induces isomorphisms on Hom cohomology in all nonpositive degrees `d ≤ 0` for
every pair of objects `X, Y : C`, then `F.mapDGNerve : dgNerve R C ⟶ dgNerve R D` is fully
faithful. -/
theorem isFullyFaithful_mapDGNerve_of_isIso_homologyMap_le_zero
    (hF : ∀ (X Y : C) (d : ℤ), d ≤ 0 →
      IsIso (HomologicalComplex.homologyMap (F.map X Y) d)) :
    SSet.IsFullyFaithful F.mapDGNerve where
  weakEquivalence_map x y := by
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ :=
      exists_homotopy_inverse_rightMappingSpace_mapDGNerve F x y
        (hF (dgNerveEquiv R C x) (dgNerveEquiv R C y))
    exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv _ g H₁ H₂

/-- Every quasi-fully-faithful differential graded functor induces simplicial homotopy equivalences
on all right mapping spaces of `dgNerve`. -/
theorem IsQuasiFullyFaithful.exists_homotopy_inverse_rightMappingSpace_mapDGNerve
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D} (hF : F.IsQuasiFullyFaithful)
    (x y : (dgNerve R C) _⦋0⦌) :
    ∃ g :
        ((dgNerve R D).rightMappingSpace (F.mapDGNerve.app _ x) (F.mapDGNerve.app _ y) : SSet) ⟶
          ((dgNerve R C).rightMappingSpace x y : SSet),
      Nonempty (SSet.Homotopy (rightMappingSpace.map x y F.mapDGNerve ≫ g) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (g ≫ rightMappingSpace.map x y F.mapDGNerve) (𝟙 _)) :=
  F.exists_homotopy_inverse_rightMappingSpace_mapDGNerve x y
    fun d _ ↦ hF.isIso_homologyMap _ _ d

/-- Every quasi-fully-faithful differential graded functor induces a fully faithful morphism of
differential graded nerves. -/
theorem IsQuasiFullyFaithful.isFullyFaithful_mapDGNerve
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D} (hF : F.IsQuasiFullyFaithful) :
    SSet.IsFullyFaithful F.mapDGNerve :=
  F.isFullyFaithful_mapDGNerve_of_isIso_homologyMap_le_zero fun X Y d _ ↦
    hF.isIso_homologyMap X Y d

/-- **Mapping-space reflection and equivalence criterion for differential graded functors**:
`F.mapDGNerve` induces simplicial weak homotopy equivalences on all right mapping spaces if and
only if `F` induces cohomology isomorphisms in every nonpositive degree `d ≤ 0` on all Hom
complexes. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_mapDGNerve_iff :
    (∀ x y : (dgNerve R C) _⦋0⦌,
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y F.mapDGNerve)) ↔
      ∀ (X Y : C) (d : ℤ), d ≤ 0 →
        IsIso (HomologicalComplex.homologyMap (F.map X Y) d) := by
  refine ⟨fun h X Y d hd ↦ ?_, fun h x y ↦
    F.isWeakHomotopyEquivalence_rightMappingSpace_of_isIso_homologyMap_le_zero x y
      (h (dgNerveEquiv R C x) (dgNerveEquiv R C y))⟩
  have hxy := (isWeakHomotopyEquivalence_rightMappingSpace_vertex_iff F
    ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y)).1
    (h ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y)) d hd
  rwa [(dgNerveEquiv R C).apply_symm_apply X, (dgNerveEquiv R C).apply_symm_apply Y] at hxy

/-- Converse reflection at a single pair of objects: if `rightMappingSpace.map` for `F.mapDGNerve`
at the vertices of `X` and `Y` is a simplicial weak homotopy equivalence, then `H^d(F_{X, Y})` is
an isomorphism for every `d ≤ 0`. -/
theorem isIso_homologyMap_le_zero_of_isWeakHomotopyEquivalence {X Y : C}
    (h : IsWeakHomotopyEquivalence
      (rightMappingSpace.map ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y) F.mapDGNerve))
    (d : ℤ) (hd : d ≤ 0) :
    IsIso (HomologicalComplex.homologyMap (F.map X Y) d) := by
  have hxy := (isWeakHomotopyEquivalence_rightMappingSpace_vertex_iff F
    ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y)).1 h d hd
  rwa [(dgNerveEquiv R C).apply_symm_apply X, (dgNerveEquiv R C).apply_symm_apply Y] at hxy
end DGNerveMappingSpaces

section QuasiEquivalence
universe v u

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]
  {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}

/-- A quasi-equivalence of differential graded categories induces simplicial homotopy equivalences
on all right mapping spaces of `dgNerve`. -/
theorem IsQuasiEquivalence.exists_homotopy_inverse_rightMappingSpace_mapDGNerve
    (hF : F.IsQuasiEquivalence) (x y : (dgNerve R C) _⦋0⦌) :
    ∃ g :
        ((dgNerve R D).rightMappingSpace (F.mapDGNerve.app _ x) (F.mapDGNerve.app _ y) : SSet) ⟶
          ((dgNerve R C).rightMappingSpace x y : SSet),
      Nonempty (SSet.Homotopy (rightMappingSpace.map x y F.mapDGNerve ≫ g) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (g ≫ rightMappingSpace.map x y F.mapDGNerve) (𝟙 _)) :=
  hF.isQuasiFullyFaithful.exists_homotopy_inverse_rightMappingSpace_mapDGNerve x y

/-- A quasi-equivalence of differential graded categories induces a fully faithful morphism of
differential graded nerves. -/
theorem IsQuasiEquivalence.isFullyFaithful_mapDGNerve (hF : F.IsQuasiEquivalence) :
    SSet.IsFullyFaithful F.mapDGNerve :=
  hF.isQuasiFullyFaithful.isFullyFaithful_mapDGNerve

/-- A quasi-equivalence of differential graded categories induces an equivalence of homotopy
categories `SSet.mapHomotopyCategory F.mapDGNerve`. -/
theorem IsQuasiEquivalence.isEquivalence_mapHomotopyCategory_mapDGNerve
    (hF : F.IsQuasiEquivalence) :
    (SSet.mapHomotopyCategory F.mapDGNerve).IsEquivalence := by
  have : F.mapDGHomotopyCategory.IsEquivalence := hF.isEquivalence_mapDGHomotopyCategory
  have : (dgNerve.fromHomotopyCategory R C).IsEquivalence := by
    rw [← dgNerve.homotopyCategoryEquiv_inverse]
    infer_instance
  have : (dgNerve.fromHomotopyCategory R D).IsEquivalence := by
    rw [← dgNerve.homotopyCategoryEquiv_inverse]
    infer_instance
  have hcomp : (SSet.mapHomotopyCategory F.mapDGNerve ⋙
      dgNerve.fromHomotopyCategory R D).IsEquivalence := by
    rw [F.mapDGNerve_comp_fromHomotopyCategory]
    infer_instance
  exact Functor.isEquivalence_of_comp_right (SSet.mapHomotopyCategory F.mapDGNerve)
    (dgNerve.fromHomotopyCategory R D)

/-- A quasi-equivalence of differential graded categories induces an essentially surjective morphism
of differential graded nerves. -/
theorem IsQuasiEquivalence.isEssentiallySurjective_mapDGNerve (hF : F.IsQuasiEquivalence) :
    SSet.IsEssentiallySurjective F.mapDGNerve := by
  have := hF.isEquivalence_mapHomotopyCategory_mapDGNerve
  exact (SSet.isEssentiallySurjective_iff_essSurj_mapHomotopyCategory F.mapDGNerve).2 inferInstance
end QuasiEquivalence
end CategoryTheory.EnrichedFunctor

/-! ### 3. Positive-degree sharpness and non-surjective quasi-equivalence witnesses over `ℤ` -/

namespace TauCeti
noncomputable section SharpnessWitnesses
universe v

/-- Two-object discrete `R`-linear differential graded category carrier on `Bool`, with endomorphism
complexes `R[0]` and zero off-diagonal Hom complexes. -/
@[ext] structure DiscreteBoolDG : Type where
  /-- Underlying `Bool` object (`false` or `true`). -/
  val : Bool
  deriving DecidableEq

/-- `DiscreteBoolDG` has two distinct objects `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivialDiscreteBoolDG : Nontrivial DiscreteBoolDG :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg DiscreteBoolDG.val h)⟩⟩

/-- Explicit Hom-complex data on `DiscreteBoolDG` with `Hom(false, false) = Hom(true, true) = R[0]`
and `Hom(false, true) = Hom(true, false) = 0`. -/
def discreteBoolDGData (R : Type v) [CommRing R] : DGCategoryData R DiscreteBoolDG where
  hom X Y := match X.val, Y.val with
    | false, false => singleComplex R 0
    | true, true => singleComplex R 0
    | false, true => zeroComplex R
    | true, false => zeroComplex R
  comp {X Y Z} _ _ _ h := match X, Y, Z with
    | ⟨false⟩, ⟨false⟩, ⟨false⟩ => mulSingle (zero_add 0) h
    | ⟨true⟩, ⟨true⟩, ⟨true⟩ => mulSingle (zero_add 0) h
    | ⟨false⟩, ⟨false⟩, ⟨true⟩ => 0
    | ⟨false⟩, ⟨true⟩, ⟨false⟩ => 0
    | ⟨false⟩, ⟨true⟩, ⟨true⟩ => 0
    | ⟨true⟩, ⟨false⟩, ⟨false⟩ => 0
    | ⟨true⟩, ⟨false⟩, ⟨true⟩ => 0
    | ⟨true⟩, ⟨true⟩, ⟨false⟩ => 0
  id X := match X with
    | ⟨false⟩ => (singleEquiv rfl).symm 1
    | ⟨true⟩ => (singleEquiv rfl).symm 1
  d_comp {X Y Z _ _ _} _ _ _ := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
      first | rfl | simp [singleComplex, HomologicalComplex.single_obj_d]
  comp_assoc {W X Y Z _ _ _ _ _ _} hpq hqr h f g k := by
    rcases W with ⟨_ | _⟩ <;> rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      rcases Z with ⟨_ | _⟩
    · exact mulSingle_assoc _ _ (by omega) hpq hqr h f g k
    rotate_right
    · exact mulSingle_assoc _ _ (by omega) hpq hqr h f g k
    all_goals simp
  id_comp {X Y _} g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
    · exact mulSingle_id_left g
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact mulSingle_id_left g
  comp_id {X Y _} f := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
    · exact mulSingle_id_right f
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact mulSingle_id_right f

/-- Differential graded category instance on `DiscreteBoolDG` induced by `discreteBoolDGData R`. -/
instance instDGCategoryDiscreteBoolDG (R : Type v) [CommRing R] : DGCategory R DiscreteBoolDG :=
  (discreteBoolDGData R).toDGCategory

/-- Two-object codiscrete `R`-linear differential graded category carrier on `Bool`, in which
every Hom complex `Hom(X, Y)` is `R[0]` with multiplication composition. -/
@[ext] structure CodiscreteBoolDG : Type where
  /-- Underlying `Bool` object (`false` or `true`). -/
  val : Bool
  deriving DecidableEq

/-- `CodiscreteBoolDG` has two distinct objects `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivialCodiscreteBoolDG : Nontrivial CodiscreteBoolDG :=
  ⟨⟨⟨false⟩, ⟨true⟩,
    fun h ↦ Bool.false_ne_true (congrArg CodiscreteBoolDG.val h)⟩⟩

/-- Explicit Hom-complex data on `CodiscreteBoolDG` with `Hom(X, Y) = R[0]` for all `X, Y`. -/
def codiscreteBoolDGData (R : Type v) [CommRing R] : DGCategoryData R CodiscreteBoolDG where
  hom _ _ := singleComplex R 0
  comp _ _ _ h := mulSingle (zero_add 0) h
  id _ := (singleEquiv rfl).symm 1
  d_comp _ _ _ := by simp [singleComplex, HomologicalComplex.single_obj_d]
  comp_assoc hpq hqr h f g k := mulSingle_assoc _ _ (by omega) hpq hqr h f g k
  id_comp g := mulSingle_id_left g
  comp_id f := mulSingle_id_right f

/-- Differential graded category instance on `CodiscreteBoolDG` induced by
`codiscreteBoolDGData R`. -/
instance instDGCategoryCodiscreteBoolDG (R : Type v) [CommRing R] : DGCategory R CodiscreteBoolDG :=
  (codiscreteBoolDGData R).toDGCategory

namespace dgNerve
private def sharpPosDegLinearMap {X Y : PosDegBoolDG} (n : ℤ) :
    DGHom ℤ n X Y →ₗ[ℤ] DGHom ℤ n (⟨X.val⟩ : DiscreteBoolDG) ⟨Y.val⟩ :=
  match X, Y with
  | ⟨false⟩, ⟨false⟩ => LinearMap.id
  | ⟨true⟩, ⟨true⟩ => LinearMap.id
  | ⟨true⟩, ⟨false⟩ => LinearMap.id
  | ⟨false⟩, ⟨true⟩ => 0

private lemma sharpPosDegLinearMap_d {X Y : PosDegBoolDG} (n : ℤ) (f : DGHom ℤ n X Y) :
    sharpPosDegLinearMap (n + 1) (dgDifferential ℤ n f) =
      dgDifferential ℤ n (sharpPosDegLinearMap n f) := by
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
    [rfl; simp [sharpPosDegLinearMap]; rfl; rfl]

private lemma sharpPosDegLinearMap_id (X : PosDegBoolDG) :
    sharpPosDegLinearMap 0 (dgId ℤ X) = dgId ℤ (⟨X.val⟩ : DiscreteBoolDG) := by
  rcases X with ⟨_ | _⟩ <;>
    rw [(posDegBoolDGData ℤ).dgId_toDGCategory, (discreteBoolDGData ℤ).dgId_toDGCategory] <;>
    rfl

private lemma posDeg_comp_eq_zero {X Y Z : PosDegBoolDG} {p q n : ℤ}
    (f : DGHom ℤ p X Y) (g : DGHom ℤ q Y Z) (h : p + q = n)
    (hc : (X = ⟨false⟩ ∧ Y = ⟨true⟩ ∧ Z = ⟨false⟩) ∨
      (X = ⟨true⟩ ∧ Y = ⟨false⟩)) :
    dgComp ℤ f g h = 0 := by
  rw [(posDegBoolDGData ℤ).dgComp_toDGCategory]
  rcases hc with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · rcases Z with ⟨_ | _⟩ <;> rfl

private lemma discreteBool_comp_eq_zero {X Y Z : DiscreteBoolDG} {p q n : ℤ}
    (f : DGHom ℤ p X Y) (g : DGHom ℤ q Y Z) (h : p + q = n) (hc : X ≠ Y ∨ Y ≠ Z) :
    dgComp ℤ f g h = 0 := by
  rw [(discreteBoolDGData ℤ).dgComp_toDGCategory]
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩
  · exact hc.elim (fun h1 ↦ (h1 rfl).elim) (fun h2 ↦ (h2 rfl).elim)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hc.elim (fun h1 ↦ (h1 rfl).elim) (fun h2 ↦ (h2 rfl).elim)

private lemma sharpPosDegLinearMap_comp {X Y Z : PosDegBoolDG} {p q n : ℤ}
    (f : DGHom ℤ p X Y) (g : DGHom ℤ q Y Z) (h : p + q = n) :
    sharpPosDegLinearMap n (dgComp ℤ f g h) =
      dgComp ℤ (sharpPosDegLinearMap p f) (sharpPosDegLinearMap q g) h := by
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩
  · rw [(posDegBoolDGData ℤ).dgComp_toDGCategory, (discreteBoolDGData ℤ).dgComp_toDGCategory]
    rfl
  · have hL : sharpPosDegLinearMap n (dgComp ℤ f g h) = 0 := rfl
    rw [hL, discreteBool_comp_eq_zero _ _ h (Or.inr (by decide))]
  · rw [posDeg_comp_eq_zero f g h (Or.inl ⟨rfl, rfl, rfl⟩), map_zero,
      discreteBool_comp_eq_zero _ _ h (Or.inl (by decide))]
  · have hL : sharpPosDegLinearMap n (dgComp ℤ f g h) = 0 := rfl
    rw [hL, discreteBool_comp_eq_zero _ _ h (Or.inl (by decide))]
  · rw [posDeg_comp_eq_zero f g h (Or.inr ⟨rfl, rfl⟩), map_zero,
      discreteBool_comp_eq_zero _ _ h (Or.inl (by decide))]
  · rw [posDeg_comp_eq_zero f g h (Or.inr ⟨rfl, rfl⟩), map_zero,
      discreteBool_comp_eq_zero _ _ h (Or.inl (by decide))]
  · rw [(posDegBoolDGData ℤ).dgComp_toDGCategory, (discreteBoolDGData ℤ).dgComp_toDGCategory]
    rfl
  · rw [(posDegBoolDGData ℤ).dgComp_toDGCategory, (discreteBoolDGData ℤ).dgComp_toDGCategory]
    rfl

/-- The `ℤ`-linear differential graded functor `PosDegBoolDG → DiscreteBoolDG` acting as the
identity on objects and endomorphism complexes `ℤ[0]` and as `0` on
`Hom(false, true) = ℤ[-1] → 0`, witnessing positive-degree sharpness of `IsFullyFaithful`. -/
def sharpPosDegFunctor :
    EnrichedFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ) PosDegBoolDG DiscreteBoolDG :=
  EnrichedFunctor.ofDGMap (fun X ↦ ⟨X.val⟩) (fun {_ _} n ↦ sharpPosDegLinearMap n)
    sharpPosDegLinearMap_d sharpPosDegLinearMap_id sharpPosDegLinearMap_comp

/-- `TauCeti.dgNerve.sharpPosDegFunctor` vanishes on `Hom(⟨false⟩, ⟨true⟩)`. -/
@[simp, grind =] theorem sharpPosDegFunctor_dgMap_false_true (n : ℤ)
    (f : DGHom ℤ n (⟨false⟩ : PosDegBoolDG) ⟨true⟩) :
    sharpPosDegFunctor.dgMap n f = 0 :=
  EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n f

/-- Object action of `TauCeti.dgNerve.sharpPosDegFunctor`. -/
@[simp, grind =] theorem sharpPosDegFunctor_obj (X : PosDegBoolDG) :
    sharpPosDegFunctor.obj X = ⟨X.val⟩ :=
  EnrichedFunctor.ofDGMap_obj _ _ _ _ _ X

private def sharpPosDegInvMap {X Y : DiscreteBoolDG} (n : ℤ) :
    DGHom ℤ n X Y →ₗ[ℤ] DGHom ℤ n (⟨X.val⟩ : PosDegBoolDG) ⟨Y.val⟩ :=
  match X, Y with
  | ⟨false⟩, ⟨false⟩ => LinearMap.id
  | ⟨true⟩, ⟨true⟩ => LinearMap.id
  | ⟨true⟩, ⟨false⟩ => LinearMap.id
  | ⟨false⟩, ⟨true⟩ => 0

private lemma sharpPosDegInvMap_d {X Y : DiscreteBoolDG} (n : ℤ) (f : DGHom ℤ n X Y) :
    sharpPosDegInvMap (n + 1) (dgDifferential ℤ n f) =
      dgDifferential ℤ n (sharpPosDegInvMap n f) := by
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
    [rfl; simp [sharpPosDegInvMap]; rfl; rfl]

private lemma sharpPosDegInvMap_id (X : DiscreteBoolDG) :
    sharpPosDegInvMap 0 (dgId ℤ X) = dgId ℤ (⟨X.val⟩ : PosDegBoolDG) := by
  rcases X with ⟨_ | _⟩ <;>
    rw [(discreteBoolDGData ℤ).dgId_toDGCategory, (posDegBoolDGData ℤ).dgId_toDGCategory] <;>
    rfl

private lemma sharpPosDegInvMap_comp {X Y Z : DiscreteBoolDG} {p q n : ℤ}
    (f : DGHom ℤ p X Y) (g : DGHom ℤ q Y Z) (h : p + q = n) :
    sharpPosDegInvMap n (dgComp ℤ f g h) =
      dgComp ℤ (sharpPosDegInvMap p f) (sharpPosDegInvMap q g) h := by
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩
  · rw [(discreteBoolDGData ℤ).dgComp_toDGCategory, (posDegBoolDGData ℤ).dgComp_toDGCategory]
    rfl
  · rw [discreteBool_comp_eq_zero f g h (Or.inr (by decide)), map_zero]
    exact (dgComp_zero ℤ (sharpPosDegInvMap p f) h).symm
  · rw [discreteBool_comp_eq_zero f g h (Or.inl (by decide)), map_zero,
      posDeg_comp_eq_zero _ _ h (Or.inl ⟨rfl, rfl, rfl⟩)]
  · rw [discreteBool_comp_eq_zero f g h (Or.inl (by decide)), map_zero]
    exact (zero_dgComp ℤ (sharpPosDegInvMap q g) h).symm
  · rw [discreteBool_comp_eq_zero f g h (Or.inl (by decide)), map_zero,
      posDeg_comp_eq_zero _ _ h (Or.inr ⟨rfl, rfl⟩)]
  · rw [discreteBool_comp_eq_zero f g h (Or.inl (by decide)), map_zero,
      posDeg_comp_eq_zero _ _ h (Or.inr ⟨rfl, rfl⟩)]
  · rw [(discreteBoolDGData ℤ).dgComp_toDGCategory, (posDegBoolDGData ℤ).dgComp_toDGCategory]
    rfl
  · rw [(discreteBoolDGData ℤ).dgComp_toDGCategory, (posDegBoolDGData ℤ).dgComp_toDGCategory]
    rfl

private def sharpPosDegInverseDG :
    EnrichedFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ) DiscreteBoolDG PosDegBoolDG :=
  EnrichedFunctor.ofDGMap (fun X ↦ ⟨X.val⟩) (fun {_ _} n ↦ sharpPosDegInvMap n)
    sharpPosDegInvMap_d sharpPosDegInvMap_id sharpPosDegInvMap_comp

private lemma subsingleton_dgHom_neg_discreteBoolDG (X Y : DiscreteBoolDG) (d : ℤ) (hd : d < 0) :
    Subsingleton (DGHom ℤ d X Y) := by
  change Subsingleton (((discreteBoolDGData ℤ).hom X Y).X d)
  rw [discreteBoolDGData]
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
  · exact subsingleton_singleComplex_of_ne (R := ℤ) (k := 0) (by omega)
  · infer_instance
  · infer_instance
  · exact subsingleton_singleComplex_of_ne (R := ℤ) (k := 0) (by omega)

private lemma subsingleton_dgHom_zero_offdiag_posDegBoolDG {X Y : PosDegBoolDG} (h : X ≠ Y) :
    Subsingleton (DGHom ℤ 0 X Y) := by
  change Subsingleton ((dgHomComplex ℤ X Y).X 0)
  rw [dgHomComplex_posDegBoolDG ℤ X Y]
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
  · exact absurd rfl h
  · exact subsingleton_singleComplex_of_ne (R := ℤ) (k := 1) (by decide)
  · infer_instance
  · exact absurd rfl h

private lemma subsingleton_dgHom_zero_offdiag_discreteBoolDG {X Y : DiscreteBoolDG} (h : X ≠ Y) :
    Subsingleton (DGHom ℤ 0 X Y) := by
  change Subsingleton (((discreteBoolDGData ℤ).hom X Y).X 0)
  rw [discreteBoolDGData]
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
  · exact absurd rfl h
  · infer_instance
  · infer_instance
  · exact absurd rfl h

private lemma sharpPosDegFunctor_dgMap {A B : PosDegBoolDG} (n : ℤ) (z : DGHom ℤ n A B) :
    sharpPosDegFunctor.dgMap n z = sharpPosDegLinearMap n z :=
  EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n z

private lemma sharpPosDegInverseDG_dgMap {A B : DiscreteBoolDG} (n : ℤ) (z : DGHom ℤ n A B) :
    sharpPosDegInverseDG.dgMap n z = sharpPosDegInvMap n z :=
  EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ n z

private lemma sharpPosDegForget_comp_inverse :
    sharpPosDegFunctor.forget ⋙ sharpPosDegInverseDG.forget = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  apply dgClosedHom_injective ℤ
  simp only [Functor.comp_map, Functor.id_map, EnrichedFunctor.forget_map,
    EnrichedFunctor.dgClosedHom_forget_map]
  by_cases hXY : ForgetEnrichment.to (CochainComplex (ModuleCat.{0} ℤ) ℤ) X =
      ForgetEnrichment.to (CochainComplex (ModuleCat.{0} ℤ) ℤ) Y
  · have hXeqY : X = Y := hXY
    subst hXeqY
    have hinv {A : PosDegBoolDG} (c : DGHom ℤ 0 A A) :
        sharpPosDegInvMap 0 (sharpPosDegLinearMap 0 c) = c := by rcases A with ⟨_ | _⟩ <;> rfl
    exact (sharpPosDegInverseDG_dgMap 0 _).trans
      ((congrArg (sharpPosDegInvMap 0) (sharpPosDegFunctor_dgMap 0 _)).trans (hinv _))
  · exact @Subsingleton.elim _ (subsingleton_dgHom_zero_offdiag_posDegBoolDG hXY) _ _

private lemma sharpPosDegInverse_comp_forget :
    sharpPosDegInverseDG.forget ⋙ sharpPosDegFunctor.forget = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  apply dgClosedHom_injective ℤ
  simp only [Functor.comp_map, Functor.id_map, EnrichedFunctor.forget_map,
    EnrichedFunctor.dgClosedHom_forget_map]
  by_cases hXY : ForgetEnrichment.to (CochainComplex (ModuleCat.{0} ℤ) ℤ) X =
      ForgetEnrichment.to (CochainComplex (ModuleCat.{0} ℤ) ℤ) Y
  · have hXeqY : X = Y := hXY
    subst hXeqY
    have hinv {B : DiscreteBoolDG} (c : DGHom ℤ 0 B B) :
        sharpPosDegLinearMap 0 (sharpPosDegInvMap 0 c) = c := by rcases B with ⟨_ | _⟩ <;> rfl
    exact (sharpPosDegFunctor_dgMap 0 _).trans
      ((congrArg (sharpPosDegLinearMap 0) (sharpPosDegInverseDG_dgMap 0 _)).trans (hinv _))
  · exact @Subsingleton.elim _ (subsingleton_dgHom_zero_offdiag_discreteBoolDG hXY) _ _

section NerveMapFunctorial
universe w₁ w₂
private lemma nerveMap_comp_eq {C₁ C₂ C₃ : Type w₁}
    [Category.{w₂} C₁] [Category.{w₂} C₂] [Category.{w₂} C₃]
    (G₁ : C₁ ⥤ C₂) (G₂ : C₂ ⥤ C₃) :
    nerveMap G₁ ≫ nerveMap G₂ = nerveMap (G₁ ⋙ G₂) := by
  ext ⟨Δ⟩ X; induction Δ using SimplexCategory.rec with | _ n =>
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq rfl

private lemma nerveMap_id_eq (C₁ : Type w₁) [Category.{w₂} C₁] :
    nerveMap (𝟭 C₁) = 𝟙 (nerve C₁) := by
  ext ⟨Δ⟩ X; induction Δ using SimplexCategory.rec with | _ n =>
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq rfl
end NerveMapFunctorial

/-- `sharpPosDegFunctor.mapDGNerve` is an isomorphism of simplicial sets, even though
`sharpPosDegFunctor` kills the nontrivial degree-`+1` Hom module `Hom(false, true) = ℤ[-1]`. -/
theorem isIso_sharpPosDegFunctor_mapDGNerve : IsIso sharpPosDegFunctor.mapDGNerve := by
  have : IsIso (fromNerve ℤ PosDegBoolDG) :=
    (isIso_fromNerve_iff ℤ PosDegBoolDG).2 (subsingleton_dgHom_neg_posDegBoolDG ℤ)
  have : IsIso (fromNerve ℤ DiscreteBoolDG) :=
    (isIso_fromNerve_iff ℤ DiscreteBoolDG).2 subsingleton_dgHom_neg_discreteBoolDG
  have : IsIso (nerveMap sharpPosDegFunctor.forget) :=
    ⟨⟨nerveMap sharpPosDegInverseDG.forget,
      by rw [nerveMap_comp_eq, sharpPosDegForget_comp_inverse, nerveMap_id_eq],
      by rw [nerveMap_comp_eq, sharpPosDegInverse_comp_forget, nerveMap_id_eq]⟩⟩
  exact IsIso.of_isIso_fac_left (fromNerve_naturality sharpPosDegFunctor)

/-- `sharpPosDegFunctor.mapDGNerve` is fully faithful. -/
theorem isFullyFaithful_sharpPosDegFunctor_mapDGNerve :
    SSet.IsFullyFaithful sharpPosDegFunctor.mapDGNerve := by
  have := isIso_sharpPosDegFunctor_mapDGNerve; infer_instance

/-- `sharpPosDegFunctor.mapDGNerve` is a categorical equivalence of quasicategories in
`SSet.QCat`. -/
theorem isCategoricalEquivalence_sharpPosDegFunctor_mapDGNerve :
    QCat.IsCategoricalEquivalence
      (X := (⟨dgNerve ℤ PosDegBoolDG, inferInstance⟩ : QCat.{0}))
      (Y := ⟨dgNerve ℤ DiscreteBoolDG, inferInstance⟩)
      (ObjectProperty.homMk sharpPosDegFunctor.mapDGNerve) := by
  have := isIso_sharpPosDegFunctor_mapDGNerve
  let XC : QCat.{0} := ⟨dgNerve ℤ PosDegBoolDG, inferInstance⟩
  let XD : QCat.{0} := ⟨dgNerve ℤ DiscreteBoolDG, inferInstance⟩
  let f : XC ⟶ XD := ObjectProperty.homMk sharpPosDegFunctor.mapDGNerve
  let g : XD ⟶ XC := ObjectProperty.homMk (inv sharpPosDegFunctor.mapDGNerve)
  have hfg : f ≫ g = 𝟙 XC :=
    InducedCategory.hom_ext (IsIso.hom_inv_id sharpPosDegFunctor.mapDGNerve)
  have hgf : g ≫ f = 𝟙 XD :=
    InducedCategory.hom_ext (IsIso.inv_hom_id sharpPosDegFunctor.mapDGNerve)
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence f).2
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hfg.symm) (eqToIso hgf), rfl⟩

/-- `sharpPosDegFunctor` fails to induce an isomorphism on `H¹` of
`Hom(⟨false⟩, ⟨true⟩)`. -/
theorem not_isIso_homologyMap_sharpPosDegFunctor_one :
    ¬ IsIso (HomologicalComplex.homologyMap
      (sharpPosDegFunctor.map ⟨false⟩ ⟨true⟩) 1) := by
  intro hiso
  have hzero_hom : sharpPosDegFunctor.map ⟨false⟩ ⟨true⟩ = 0 := by
    ext d x; exact (sharpPosDegFunctor.dgMap_apply x).symm.trans (sharpPosDegFunctor_dgMap d x)
  let K : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  let m := HomologicalComplex.homologyMap (sharpPosDegFunctor.map ⟨false⟩ ⟨true⟩) 1
  have hm0 : m = 0 := by dsimp only [m]; rw [hzero_hom, homologyMap_zero]
  obtain ⟨minv, hminv, _⟩ := hiso.out
  have hid_zero : 𝟙 (K.homology 1) = 0 := by
    have hcomp : m ≫ minv = 𝟙 (K.homology 1) := hminv
    rw [hm0, Limits.zero_comp] at hcomp; exact hcomp.symm
  let e := singleObjHomologySelfIso (.up ℤ) (1 : ℤ) (ModuleCat.of ℤ ℤ)
  have h10 : (1 : ℤ) = 0 := by
    simpa using congrArg e.hom (ConcreteCategory.congr_hom hid_zero (e.inv (1 : ℤ)))
  exact one_ne_zero h10

/-- `sharpPosDegFunctor` is not quasi-fully-faithful, proving sharpness of `d ≤ 0`. -/
theorem not_isQuasiFullyFaithful_sharpPosDegFunctor :
    ¬ sharpPosDegFunctor.IsQuasiFullyFaithful :=
  fun hF ↦ not_isIso_homologyMap_sharpPosDegFunctor_one
    (hF.isIso_homologyMap ⟨false⟩ ⟨true⟩ 1)

/-- The non-surjective quasi-equivalence witness over `ℤ`: the full DG subcategory inclusion of
`{⟨false⟩}` into `CodiscreteBoolDG`. -/
def sharpQuasiEquivFunctor :
    EnrichedFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ)
      (DGFullSubcategory (fun X : CodiscreteBoolDG ↦ X = ⟨false⟩)) CodiscreteBoolDG :=
  DGFullSubcategory.inclusion (R := ℤ) (P := fun X : CodiscreteBoolDG ↦ X = ⟨false⟩)

/-- Propositional unfolding of `TauCeti.dgNerve.sharpQuasiEquivFunctor`. -/
theorem sharpQuasiEquivFunctor_def :
    sharpQuasiEquivFunctor =
      DGFullSubcategory.inclusion (R := ℤ) (P := fun X : CodiscreteBoolDG ↦ X = ⟨false⟩) := by
  rw [sharpQuasiEquivFunctor]

/-- Object action of `TauCeti.dgNerve.sharpQuasiEquivFunctor`. -/
@[simp, grind =] theorem sharpQuasiEquivFunctor_obj
    (X : DGFullSubcategory (fun Y : CodiscreteBoolDG ↦ Y = ⟨false⟩)) :
    sharpQuasiEquivFunctor.obj X = X.obj :=
  by rw [sharpQuasiEquivFunctor_def, DGFullSubcategory.inclusion_obj]

/-- `sharpQuasiEquivFunctor` is a quasi-equivalence of `ℤ`-linear differential graded categories
on the `[Nontrivial]` target `CodiscreteBoolDG`. -/
theorem isQuasiEquivalence_sharpQuasiEquivFunctor :
    sharpQuasiEquivFunctor.IsQuasiEquivalence := by
  rw [sharpQuasiEquivFunctor, DGFullSubcategory.isQuasiEquivalence_inclusion_iff]
  intro Y; refine ⟨⟨false⟩, rfl, ?_⟩
  let u : DGHom ℤ 0 (⟨false⟩ : CodiscreteBoolDG) Y :=
    (singleEquiv (R := ℤ) (k := 0) (d := 0) rfl).symm 1
  let v : DGHom ℤ 0 Y ⟨false⟩ :=
    (singleEquiv (R := ℤ) (k := 0) (d := 0) rfl).symm 1
  have hu : u ∈ dgCycles ℤ (⟨false⟩ : CodiscreteBoolDG) Y := by
    rw [mem_dgCycles]
    exact @Subsingleton.elim _
      (subsingleton_singleComplex_of_ne (R := ℤ) (k := 0) (by decide)) _ _
  have hv : v ∈ dgCycles ℤ Y ⟨false⟩ := by
    rw [mem_dgCycles]
    exact @Subsingleton.elim _
      (subsingleton_singleComplex_of_ne (R := ℤ) (k := 0) (by decide)) _ _
  have huv : dgCompZero ℤ u v = dgId ℤ (⟨false⟩ : CodiscreteBoolDG) := by
    rw [dgCompZero_def, (codiscreteBoolDGData ℤ).dgComp_toDGCategory,
      (codiscreteBoolDGData ℤ).dgId_toDGCategory]
    exact mulSingle_id_left v
  have hvu : dgCompZero ℤ v u = dgId ℤ Y := by
    rw [dgCompZero_def, (codiscreteBoolDGData ℤ).dgComp_toDGCategory,
      (codiscreteBoolDGData ℤ).dgId_toDGCategory]
    exact mulSingle_id_left u
  exact ⟨{
    hom := DGHomotopyCategory.homOf ℤ u hu
    inv := DGHomotopyCategory.homOf ℤ v hv
    hom_inv_id := by
      rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
        DGHomotopyCategory.homOf_eq_iff, huv, sub_self]
      exact zero_mem _
    inv_hom_id := by
      rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
        DGHomotopyCategory.homOf_eq_iff, hvu, sub_self]
      exact zero_mem _ }⟩

/-- `sharpQuasiEquivFunctor` is not surjective on objects (`⟨true⟩` lies outside its image). -/
theorem not_surjective_sharpQuasiEquivFunctor_obj :
    ¬ Function.Surjective sharpQuasiEquivFunctor.obj := by
  intro hsurj
  obtain ⟨⟨X, hX⟩, h⟩ := hsurj ⟨true⟩
  rw [sharpQuasiEquivFunctor, DGFullSubcategory.inclusion_obj] at h
  exact Bool.false_ne_true (congrArg CodiscreteBoolDG.val (hX.symm.trans h))
end dgNerve
end SharpnessWitnesses
end TauCeti
