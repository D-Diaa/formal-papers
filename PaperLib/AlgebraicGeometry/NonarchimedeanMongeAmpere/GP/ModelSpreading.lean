module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ValuationSpreading
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Spreading Out Integral Varieties Over a Noetherian Subring of `K°`

Given a nontrivially normed ultrametric field `K` with valuation subring `K°` and a separated,
quasi-compact, locally finite-type integral `K`-scheme `X`, we spread `X` out to a separated,
quasi-compact, locally finite-type integral scheme `X₁` over a Noetherian subring `R₀ ⊆ K°`
such that `X ≅ X₁ ×_{Spec R₀} Spec K°`.

## Main results

- `AlgebraicGeometry.exists_spreadingOut_over_noetherian_subring`: spreading out an integral,
  separated, quasi-compact, locally finite-type `K`-scheme `X` to a Noetherian subring `R₀ ⊆ K°`.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

section SpreadingOut

private lemma isOpenImmersion_subalgebra_pair {R₁ F : Type u} [CommRing R₁] [Field F]
    [Algebra R₁ F] {ι : Type u} (B : ι → Subalgebra R₁ F) (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ F) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ F), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ F),
        ∃ (m : ℕ) (c : Csub), (f : F) ^ m * (d : F) = (c : F))
    (i j : ι) :
    ∃ _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B j)).toRingHom)),
    (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B j)).toRingHom)).opensRange =
      ⨆ f ∈ FB i j, (PrimeSpectrum.basicOpen f : (Spec (.of (B i))).Opens) :=
  isOpenImmersion_specMap_subalgebra (le_sup_left : B i ≤ B i ⊔ B j) (FB i j)
    (hFB_span i j (B i ⊔ B j) le_sup_left le_sup_right) (hFB_clear i j (B i) le_rfl)

private lemma isPullback_subalgebra_triple {R₁ F : Type u} [CommRing R₁] [Field F]
    [Algebra R₁ F] {ι : Type u} (B : ι → Subalgebra R₁ F) (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ F) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ F), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ F),
        ∃ (m : ℕ) (c : Csub), (f : F) ^ m * (d : F) = (c : F))
    (i j k : ι) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
          B i ⊔ B k ≤ B i ⊔ B j ⊔ B k)).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k)).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B k)).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B j)).toRingHom)) := by
  classical
  obtain ⟨hopen_ik, hrange_ik⟩ := isOpenImmersion_subalgebra_pair B FB hFB_span hFB_clear i k
  obtain ⟨hopen_ij, _⟩ := isOpenImmersion_subalgebra_pair B FB hFB_span hFB_clear i j
  let FB_ij_k : Finset (B i ⊔ B j : Subalgebra R₁ F) :=
    (FB i k).image (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B j))
  have hspan3 : Ideal.span ((fun f : (B i ⊔ B j : Subalgebra R₁ F) ↦
      (Subalgebra.inclusion (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k) f :
        (B i ⊔ B j ⊔ B k : Subalgebra R₁ F))) '' (FB_ij_k : Set _)) = ⊤ := by
    have hset : ((fun f : (B i ⊔ B j : Subalgebra R₁ F) ↦
        (Subalgebra.inclusion (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k) f :
          (B i ⊔ B j ⊔ B k : Subalgebra R₁ F))) '' (FB_ij_k : Set _)) =
        ((fun f : B i ↦
          (Subalgebra.inclusion (le_sup_left.trans le_sup_left : B i ≤ B i ⊔ B j ⊔ B k) f :
            (B i ⊔ B j ⊔ B k : Subalgebra R₁ F))) '' (FB i k : Set (B i))) := by
      ext x
      simp only [FB_ij_k, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [hset]
    exact hFB_span i k (B i ⊔ B j ⊔ B k) (le_sup_left.trans le_sup_left) le_sup_right
  have hclear3 : ∀ f ∈ FB_ij_k, ∀ d : (B i ⊔ B j ⊔ B k : Subalgebra R₁ F),
      ∃ (m : ℕ) (c : (B i ⊔ B j : Subalgebra R₁ F)),
        (f : F) ^ m * (d : F) = (c : F) := by
    intro f hf d
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    exact hFB_clear i k (B i ⊔ B j) le_sup_left f₀ hf₀ d
  obtain ⟨hopen3, hrange3⟩ := isOpenImmersion_specMap_subalgebra
    (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k) FB_ij_k hspan3 hclear3
  let fPair (a b : ι) :
      Spec (.of (B a ⊔ B b : Subalgebra R₁ F)) ⟶ Spec (.of (B a)) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B a ≤ B a ⊔ B b)).toRingHom)
  have hcomm3 : Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k)).toRingHom) ≫
      fPair i j =
      Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
          B i ⊔ B k ≤ B i ⊔ B j ⊔ B k)).toRingHom) ≫ fPair i k := by
    dsimp only [fPair]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hpre3 : fPair i j ⁻¹ᵁ (fPair i k).opensRange =
      (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion
          (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k)).toRingHom)).opensRange := by
    rw [hrange_ik, hrange3]
    apply Opens.ext
    ext p
    constructor
    · intro hp
      obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hp
      obtain ⟨hfmem, hfp⟩ := Opens.mem_iSup.mp hf
      refine Opens.mem_iSup.mpr ⟨Subalgebra.inclusion le_sup_left f,
        Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem _ hfmem, ?_⟩⟩
      exact hfp
    · intro hp
      obtain ⟨g, hg⟩ := Opens.mem_iSup.mp hp
      obtain ⟨hgmem, hgp⟩ := Opens.mem_iSup.mp hg
      obtain ⟨f, hfmem, rfl⟩ := Finset.mem_image.mp hgmem
      refine Opens.mem_iSup.mpr ⟨f, Opens.mem_iSup.mpr ⟨hfmem, ?_⟩⟩
      exact hgp
  exact IsOpenImmersion.isPullback _ _ _ _ hcomm3 hpre3

@[implicit_reducible]
private noncomputable def subalgebraGlueData {R₁ F : Type u} [CommRing R₁] [Field F]
    [Algebra R₁ F] {ι : Type u} (B : ι → Subalgebra R₁ F) (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ F) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ F), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ F),
        ∃ (m : ℕ) (c : Csub), (f : F) ^ m * (d : F) = (c : F)) :
    Scheme.GlueData.{u} :=
  let fPair (i j : ι) :
      Spec (.of (B i ⊔ B j : Subalgebra R₁ F)) ⟶ Spec (.of (B i)) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B j)).toRingHom)
  let _ : ∀ i j : ι, IsOpenImmersion (fPair i j) := fun i j ↦
    (isOpenImmersion_subalgebra_pair B FB hFB_span hFB_clear i j).1
  let tPair (i j : ι) :
      Spec (.of (B i ⊔ B j : Subalgebra R₁ F)) ⟶
        Spec (.of (B j ⊔ B i : Subalgebra R₁ F)) :=
    Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (by rw [sup_comm] : B j ⊔ B i ≤ B i ⊔ B j)).toRingHom)
  let hpb (i j k : ι) := isPullback_subalgebra_triple B FB hFB_span hFB_clear i j k
  let eTriple (i j k : ι) :
      Spec (.of (B i ⊔ B j ⊔ B k : Subalgebra R₁ F)) ≅
        pullback (fPair i j) (fPair i k) :=
    (hpb i j k).flip.isoPullback
  let hcyc (i j k : ι) : B j ⊔ B k ⊔ B i ≤ B i ⊔ B j ⊔ B k :=
    sup_le (sup_le (le_sup_right.trans le_sup_left) le_sup_right) (le_sup_left.trans le_sup_left)
  let tTriple (i j k : ι) :
      pullback (fPair i j) (fPair i k) ⟶ pullback (fPair j k) (fPair j i) :=
    (eTriple i j k).inv ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hcyc i j k)).toRingHom) ≫
      (eTriple j k i).hom
  { J := ι
    U := fun i ↦ Spec (.of (B i))
    V := fun p ↦ Spec (.of (B p.1 ⊔ B p.2 : Subalgebra R₁ F))
    f := fun i j ↦ fPair i j
    f_id := fun i ↦ by
      refine isIso_SpecMap_iff.mpr ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
      · exact Subtype.ext (congrArg (fun x : (B i ⊔ B i : Subalgebra R₁ F) ↦ (x : F)) h)
      · exact ⟨⟨(y : F), (sup_le le_rfl le_rfl : B i ⊔ B i ≤ B i) y.2⟩, Subtype.ext rfl⟩
    f_open := fun i j ↦ inferInstance
    t := fun i j ↦ tPair i j
    t_id := fun i ↦ by
      dsimp only [tPair]
      rw [← Spec.map_id]
      congr 1
    t' := fun i j k ↦ tTriple i j k
    t_fac := fun i j k ↦ by
      dsimp only [tTriple]
      rw [← cancel_epi (eTriple i j k).hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      have h1 : (eTriple j k i).hom ≫ pullback.snd (fPair j k) (fPair j i) =
          Spec.map (CommRingCat.ofHom
            (Subalgebra.inclusion (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
              B j ⊔ B i ≤ B j ⊔ B k ⊔ B i)).toRingHom) :=
        (hpb j k i).flip.isoPullback_hom_snd
      have h2 : (eTriple i j k).hom ≫ pullback.fst (fPair i j) (fPair i k) =
          Spec.map (CommRingCat.ofHom
            (Subalgebra.inclusion (le_sup_left : B i ⊔ B j ≤ B i ⊔ B j ⊔ B k)).toRingHom) :=
        (hpb i j k).flip.isoPullback_hom_fst
      rw [h1, reassoc_of% h2]
      dsimp only [tPair]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
    cocycle := fun i j k ↦ by
      dsimp only [tTriple]
      rw [← cancel_epi (eTriple i j k).hom, ← cancel_mono (eTriple i j k).inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
        ← Spec.map_comp]
      rw [← Spec.map_id]
      congr 1 }

@[implicit_reducible]
private noncomputable def subalgebraGlueStruct {R₁ F : Type u} [CommRing R₁] [Field F]
    [Algebra R₁ F] {ι : Type u} (B : ι → Subalgebra R₁ F) (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ F) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ F), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ F),
        ∃ (m : ℕ) (c : Csub), (f : F) ^ m * (d : F) = (c : F)) :
    (subalgebraGlueData B FB hFB_span hFB_clear).glued ⟶ Spec (.of R₁) :=
  let D := subalgebraGlueData B FB hFB_span hFB_clear
  Multicoequalizer.desc D.diagram (Spec (.of R₁))
    (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap R₁ (B i)))) (by
      rintro ⟨i, j⟩
      change D.f i j ≫ Spec.map (CommRingCat.ofHom (algebraMap R₁ (B i))) =
        (D.t i j ≫ D.f j i) ≫ Spec.map (CommRingCat.ofHom (algebraMap R₁ (B j)))
      dsimp only [D, subalgebraGlueData]
      rw [← Spec.map_comp, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 1)

private lemma ι_subalgebraGlueStruct {R₁ F : Type u} [CommRing R₁] [Field F]
    [Algebra R₁ F] {ι : Type u} (B : ι → Subalgebra R₁ F) (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ F) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ F), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ F),
        ∃ (m : ℕ) (c : Csub), (f : F) ^ m * (d : F) = (c : F))
    (i : ι) :
    (subalgebraGlueData B FB hFB_span hFB_clear).ι i ≫
      subalgebraGlueStruct B FB hFB_span hFB_clear =
      Spec.map (CommRingCat.ofHom (algebraMap R₁ (B i))) := by
  let D := subalgebraGlueData B FB hFB_span hFB_clear
  exact Multicoequalizer.π_desc D.diagram (Spec (.of R₁))
    (fun k ↦ Spec.map (CommRingCat.ofHom (algebraMap R₁ (B k)))) _ i

private lemma properties_subalgebraGlueStruct {R₁ F : Type u} [CommRing R₁] [Field F]
    [Algebra R₁ F] {ι : Type u} [Finite ι] [Nonempty ι]
    (B : ι → Subalgebra R₁ F) (FB : ∀ i, ι → Finset (B i))
    (hB_ft : ∀ i : ι, Algebra.FiniteType R₁ (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ F) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ F), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ F),
        ∃ (m : ℕ) (c : Csub), (f : F) ^ m * (d : F) = (c : F)) :
    let D := subalgebraGlueData B FB hFB_span hFB_clear
    let f₁ := subalgebraGlueStruct B FB hFB_span hFB_clear
    IsIntegral D.glued ∧ IsSeparated f₁ ∧ QuasiCompact f₁ ∧ LocallyOfFiniteType f₁ := by
  intro D f₁
  have hι_f₁ : ∀ i : ι, D.ι i ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ (B i))) :=
    ι_subalgebraGlueStruct B FB hFB_span hFB_clear
  have hRed₁ : IsReduced D.glued := by
    have _ : ∀ i : D.openCover.I₀, IsReduced (D.openCover.X i) := fun i ↦ by
      change IsReduced (Spec (.of (B i)))
      infer_instance
    exact IsReduced.of_openCover D.glued D.openCover
  have hIrr₁ : IrreducibleSpace D.glued := by
    refine irreducibleSpace_of_openCover (fun i : ι ↦ Set.range (D.ι i))
      (fun i ↦ (D.ι i).isOpenEmbedding.isOpen_range) ?_ ?_ ?_
    · rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨i, y, hy⟩ := D.ι_jointly_surjective x
      exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
    · intro i
      have _ : IrreducibleSpace (Spec (.of (B i))) := inferInstance
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (X := Spec (.of (B i)))).image (D.ι i)
        (D.ι i).continuous.continuousOn
    · intro i j
      have _ : Nonempty (Spec (.of (B i ⊔ B j : Subalgebra R₁ F))) := inferInstance
      let p : Spec (.of (B i ⊔ B j : Subalgebra R₁ F)) := Classical.arbitrary _
      refine ⟨(D.f i j ≫ D.ι i) p, ⟨D.f i j p, rfl⟩, ⟨(D.t i j ≫ D.f j i) p, ?_⟩⟩
      exact congrArg (fun h : D.V (i, j) ⟶ D.glued ↦ h p) (D.glue_condition i j)
  have hInt₁ : IsIntegral D.glued := isIntegral_of_irreducibleSpace_of_isReduced D.glued
  have hSep₁ : IsSeparated f₁ := by
    have _ : ∀ i : D.openCover.I₀, IsSeparated (D.openCover.f i ≫ f₁) := fun i ↦ by
      change IsSeparated (D.ι i ≫ f₁)
      rw [hι_f₁ i]
      infer_instance
    refine IsSeparated.of_openCover f₁ D.openCover fun i j _ ↦ ?_
    change IsClosedImmersion (pullback.mapDesc (D.ι i) (D.ι j) f₁)
    let eV : D.V (i, j) ≅ pullback (D.ι i) (D.ι j) :=
      IsLimit.conePointUniqueUpToIso (D.vPullbackConeIsLimit i j) (limit.isLimit _)
    let eP : pullback (D.ι i ≫ f₁) (D.ι j ≫ f₁) ≅ Spec (.of (B i ⊗[R₁] B j)) :=
      pullback.congrHom (hι_f₁ i) (hι_f₁ j) ≪≫ pullbackSpecIso R₁ (B i) (B j)
    let mulAlg := Algebra.TensorProduct.lift
      (Subalgebra.inclusion (le_sup_left : B i ≤ B i ⊔ B j))
      (Subalgebra.inclusion (le_sup_right : B j ≤ B i ⊔ B j))
      (fun _ _ ↦ Commute.all _ _)
    have hmul_surj : Function.Surjective mulAlg.toRingHom := by
      have hle : B i ⊔ B j ≤ mulAlg.range.map (B i ⊔ B j).val := by
        refine sup_le ?_ ?_
        · intro x hx
          exact ⟨⟨x, (le_sup_left : B i ≤ B i ⊔ B j) hx⟩,
            ⟨⟨x, hx⟩ ⊗ₜ[R₁] (1 : B j), by simp [mulAlg]⟩, rfl⟩
        · intro x hx
          exact ⟨⟨x, (le_sup_right : B j ≤ B i ⊔ B j) hx⟩,
            ⟨(1 : B i) ⊗ₜ[R₁] ⟨x, hx⟩, by simp [mulAlg]⟩, rfl⟩
      intro y
      obtain ⟨z, ⟨t, ht⟩, hzy⟩ := hle y.2
      exact ⟨t, ht.trans (Subtype.ext hzy)⟩
    have hcomp : eV.hom ≫ pullback.mapDesc (D.ι i) (D.ι j) f₁ ≫ eP.hom =
        Spec.map (CommRingCat.ofHom mulAlg.toRingHom) := by
      rw [← cancel_mono eP.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
          show eV.hom ≫ pullback.fst (D.ι i) (D.ι j) = D.f i j from
            IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left]
        dsimp only [eP]
        rw [Iso.trans_inv, Category.assoc, pullback.congrHom_inv, pullback.lift_fst,
          Category.comp_id, pullbackSpecIso_inv_fst, ← Spec.map_comp]
        dsimp only [D, subalgebraGlueData]
        congr 1
        ext b
        change (b : F) = (mulAlg (b ⊗ₜ[R₁] (1 : B j)) : F)
        dsimp only [mulAlg]
        simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one, Subalgebra.coe_inclusion]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id,
          show eV.hom ≫ pullback.snd (D.ι i) (D.ι j) = D.t i j ≫ D.f j i from
            IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right]
        dsimp only [eP]
        rw [Iso.trans_inv, Category.assoc, pullback.congrHom_inv, pullback.lift_snd,
          Category.comp_id, pullbackSpecIso_inv_snd, ← Spec.map_comp]
        dsimp only [D, subalgebraGlueData]
        rw [← Spec.map_comp]
        congr 1
        ext b
        change (b : F) = (mulAlg ((1 : B i) ⊗ₜ[R₁] b) : F)
        dsimp only [mulAlg]
        simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul, Subalgebra.coe_inclusion]
    have hcl_comp :
        IsClosedImmersion (eV.hom ≫ pullback.mapDesc (D.ι i) (D.ι j) f₁ ≫ eP.hom) := by
      rw [hcomp]
      exact IsClosedImmersion.spec_of_surjective _ hmul_surj
    rw [MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
      MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hcl_comp
    exact hcl_comp
  have hComp₁ : CompactSpace D.glued := by
    rw [← isCompact_univ_iff]
    have huniv : (Set.univ : Set D.glued) = ⋃ i : ι, Set.range (D.ι i) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨i, y, hy⟩ := D.ι_jointly_surjective x
      exact ⟨i, y, hy⟩
    rw [huniv]
    refine isCompact_iUnion fun i ↦ ?_
    have _ : CompactSpace (D.U i) := by
      change CompactSpace (Spec (.of (B i)))
      infer_instance
    rw [← Set.image_univ]
    exact isCompact_univ.image (D.ι i).continuous
  have hQC₁ : QuasiCompact f₁ := quasiCompact_of_compactSpace f₁
  have hFT₁ : LocallyOfFiniteType f₁ := by
    have _ : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{u})
      D.openCover).mpr fun i ↦ ?_
    change LocallyOfFiniteType (D.ι i ≫ f₁)
    rw [hι_f₁ i, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (hB_ft i)
  exact ⟨hInt₁, hSep₁, hQC₁, hFT₁⟩

private def subalgebraIncRingHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {R₁ : Subring K} [Algebra R₁ L] {B : Subalgebra R₁ L} {A : Subalgebra K L}
    (hBA : ∀ b : B, (b : L) ∈ A) : B →+* A where
  toFun b := ⟨(b : L), hBA b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def subalgebraTensorMap {K L : Type u} [Field K] [Field L] [Algebra K L]
    (R₁ : Subring K) [Algebra R₁ L]
    (hAlgR₁_eq : ∀ r : R₁, algebraMap R₁ L r = algebraMap K L r.1)
    {B : Subalgebra R₁ L} {A : Subalgebra K L}
    (hBA : ∀ b : B, (b : L) ∈ A) : B ⊗[R₁] K →+* A :=
  let _ : Algebra R₁ A := ((algebraMap K A).comp R₁.subtype).toAlgebra
  let iBA : B →ₐ[R₁] A :=
    { toRingHom := subalgebraIncRingHom hBA
      commutes' := fun r ↦ Subtype.ext (hAlgR₁_eq r) }
  let iKA : K →ₐ[R₁] A :=
    { toRingHom := algebraMap K A
      commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift iBA iKA (fun _ _ ↦ Commute.all _ _)).toRingHom

private lemma subalgebraTensorMap_tmul {K L : Type u} [Field K] [Field L] [Algebra K L]
    (R₁ : Subring K) [Algebra R₁ L]
    (hAlgR₁_eq : ∀ r : R₁, algebraMap R₁ L r = algebraMap K L r.1)
    {B : Subalgebra R₁ L} {A : Subalgebra K L}
    (hBA : ∀ b : B, (b : L) ∈ A) (b : B) (c : K) :
    (subalgebraTensorMap R₁ hAlgR₁_eq hBA (b ⊗ₜ[R₁] c) : L) =
      (b : L) * algebraMap K L c := by
  dsimp only [subalgebraTensorMap]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
  rfl

private lemma exists_hom_subalgebraGlueStruct
    {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    {ι : Type u} (U : ι → X.Opens) (hU_aff : ∀ i : ι, IsAffineOpen (U i))
    (hU_ne : ∀ i : ι, Nonempty (U i)) (hU_cov : ∀ x : X, ∃ i : ι, x ∈ U i)
    (hU_inf_aff : ∀ i j : ι, IsAffineOpen (U i ⊓ U j))
    (hU_inf_ne : ∀ i j : ι, Nonempty (U i ⊓ U j : X.Opens))
    (hAlgK : Algebra K X.functionField)
    (hAlgK_eq : ∀ c : K, algebraMap K X.functionField c =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
        X.presheaf.map (homOfLE le_top).op ≫ X.germToFunctionField ⊤).hom c)
    (A : ι → Subalgebra K X.functionField)
    (eΓA : ∀ i : ι, Γ(X, U i) ≃+* A i)
    (heΓA_val : ∀ (i : ι) (a : Γ(X, U i)),
      let _ := hU_ne i
      (eΓA i a : X.functionField) = (X.germToFunctionField (U i) a : X.functionField))
    (eΓAinf : ∀ i j : ι, Γ(X, U i ⊓ U j) ≃+* (A i ⊔ A j : Subalgebra K X.functionField))
    (heΓAinf_val : ∀ (i j : ι) (a : Γ(X, U i ⊓ U j)),
      let _ := hU_inf_ne i j
      (eΓAinf i j a : X.functionField) = (X.germToFunctionField (U i ⊓ U j) a : X.functionField))
    (R₁ : Subring K) (hAlgR₁ : Algebra R₁ X.functionField)
    (hAlgR₁_eq : ∀ r : R₁, algebraMap R₁ X.functionField r = algebraMap K X.functionField r.1)
    (B : ι → Subalgebra R₁ X.functionField)
    (hBA : ∀ (i : ι) (b : B i), (b : X.functionField) ∈ A i)
    (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ X.functionField) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ X.functionField), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ X.functionField),
        ∃ (m : ℕ) (c : Csub), (f : X.functionField) ^ m * (d : X.functionField) =
          (c : X.functionField))
    (hFB_lift : ∀ (i j : ι) (f : B i), f ∈ FB i j →
      ∃ f₀ : Γ(X, U i), X.basicOpen f₀ ≤ U i ⊓ U j ∧
        (f : X.functionField) = (eΓA i f₀ : X.functionField)) :
    let D := subalgebraGlueData B FB hFB_span hFB_clear
    ∃ g : X ⟶ D.glued,
      (∀ i : ι, (U i).ι ≫ g =
        (hU_aff i).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom ((eΓA i).symm.toRingHom.comp
            (subalgebraIncRingHom (hBA i)))) ≫ D.ι i) ∧
      (∀ i : ι, g ⁻¹ᵁ (D.ι i).opensRange = U i) ∧
      g ≫ subalgebraGlueStruct B FB hFB_span hFB_clear =
        (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom R₁.subtype) := by
  let _ : IsScalarTower R₁ K X.functionField :=
    IsScalarTower.of_algebraMap_eq fun r ↦ hAlgR₁_eq r
  let D := subalgebraGlueData B FB hFB_span hFB_clear
  let f₁ := subalgebraGlueStruct B FB hFB_span hFB_clear
  have hι_f₁ : ∀ i : ι, D.ι i ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ (B i))) :=
    ι_subalgebraGlueStruct B FB hFB_span hFB_clear
  let 𝒰X : X.OpenCover :=
    { I₀ := ι
      X := fun i ↦ (U i).toScheme
      f := fun i ↦ (U i).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
        obtain ⟨i, hxi⟩ := hU_cov x
        exact ⟨i, ⟨x, hxi⟩, rfl⟩ }
  let iBA_ring (i : ι) : B i →+* A i := subalgebraIncRingHom (hBA i)
  let iBA_inf (i j : ι) : (B i ⊔ B j : Subalgebra R₁ X.functionField) →+*
      (A i ⊔ A j : Subalgebra K X.functionField) :=
    { toFun := fun b ↦ ⟨(b : X.functionField), by
        have hsub : B i ⊔ B j ≤ (A i ⊔ A j : Subalgebra K X.functionField).restrictScalars R₁ :=
          sup_le (fun y hy ↦ (le_sup_left : A i ≤ A i ⊔ A j) (hBA i ⟨y, hy⟩))
            (fun y hy ↦ (le_sup_right : A j ≤ A i ⊔ A j) (hBA j ⟨y, hy⟩))
        exact hsub b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let gChart (i : ι) : (U i).toScheme ⟶ D.glued :=
    (hU_aff i).isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom ((eΓA i).symm.toRingHom.comp (iBA_ring i))) ≫ D.ι i
  have hgChart_compat : ∀ i j : ι,
      pullback.fst (𝒰X.f i) (𝒰X.f j) ≫ gChart i =
        pullback.snd (𝒰X.f i) (𝒰X.f j) ≫ gChart j := by
    intro i j
    have hpbIJ : IsPullback (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) (U i).ι (U j).ι :=
      IsOpenImmersion.isPullback (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) (U i).ι (U j).ι
        (by simp) (by
          apply Opens.ext
          change (U j).ι ⁻¹' Set.range (U i).ι = Set.range (X.homOfLE inf_le_right)
          rw [Scheme.Opens.range_ι]
          ext x
          simp only [Set.mem_preimage, Set.mem_range]
          constructor
          · intro hx
            refine ⟨⟨x.1, hx, x.2⟩, (U j).ι.isOpenEmbedding.injective ?_⟩
            change (X.homOfLE inf_le_right ≫ (U j).ι) ⟨x.1, hx, x.2⟩ = (U j).ι x
            rw [Scheme.homOfLE_ι]
            rfl
          · rintro ⟨y, rfl⟩
            change (X.homOfLE inf_le_right ≫ (U j).ι) y ∈ U i
            rw [Scheme.homOfLE_ι]
            exact y.2.1)
    let eIJ : (U i ⊓ U j : X.Opens).toScheme ≅ pullback (U i).ι (U j).ι := hpbIJ.isoPullback
    rw [← cancel_epi eIJ.hom, ← Category.assoc, ← Category.assoc]
    have hfst : eIJ.hom ≫ pullback.fst (U i).ι (U j).ι = X.homOfLE inf_le_left :=
      hpbIJ.isoPullback_hom_fst
    have hsnd : eIJ.hom ≫ pullback.snd (U i).ι (U j).ι = X.homOfLE inf_le_right :=
      hpbIJ.isoPullback_hom_snd
    change (eIJ.hom ≫ pullback.fst (U i).ι (U j).ι) ≫ gChart i =
      (eIJ.hom ≫ pullback.snd (U i).ι (U j).ι) ≫ gChart j
    rw [hfst, hsnd]
    have hres_left : X.homOfLE inf_le_left ≫ (hU_aff i).isoSpec.hom =
        (hU_inf_aff i j).isoSpec.hom ≫
          Spec.map (X.presheaf.map (homOfLE inf_le_left).op) :=
      (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (U i ⊓ U j) (U i) inf_le_left).symm
    have hres_right : X.homOfLE inf_le_right ≫ (hU_aff j).isoSpec.hom =
        (hU_inf_aff i j).isoSpec.hom ≫
          Spec.map (X.presheaf.map (homOfLE inf_le_right).op) :=
      (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (U i ⊓ U j) (U j) inf_le_right).symm
    have hL : Spec.map (X.presheaf.map (homOfLE inf_le_left).op) ≫
        Spec.map (CommRingCat.ofHom ((eΓA i).symm.toRingHom.comp (iBA_ring i))) =
        Spec.map (CommRingCat.ofHom ((eΓAinf i j).symm.toRingHom.comp (iBA_inf i j))) ≫
          D.f i j := by
      dsimp only [D, subalgebraGlueData]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext b
      apply (eΓAinf i j).injective
      apply Subtype.ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.apply_symm_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      let _ := hU_ne i
      let _ := hU_inf_ne i j
      rw [heΓAinf_val i j]
      change ((X.presheaf.map (homOfLE inf_le_left).op ≫ X.germToFunctionField (U i ⊓ U j))
        ((eΓA i).symm (iBA_ring i b)) : X.functionField) = (b : X.functionField)
      rw [TopCat.Presheaf.germ_res, ← heΓA_val i]
      exact congrArg Subtype.val ((eΓA i).apply_symm_apply (iBA_ring i b))
    have hR : Spec.map (X.presheaf.map (homOfLE inf_le_right).op) ≫
        Spec.map (CommRingCat.ofHom ((eΓA j).symm.toRingHom.comp (iBA_ring j))) =
        Spec.map (CommRingCat.ofHom ((eΓAinf i j).symm.toRingHom.comp (iBA_inf i j))) ≫
          D.t i j ≫ D.f j i := by
      dsimp only [D, subalgebraGlueData]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext b
      apply (eΓAinf i j).injective
      apply Subtype.ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.apply_symm_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      let _ := hU_ne j
      let _ := hU_inf_ne i j
      rw [heΓAinf_val i j]
      change ((X.presheaf.map (homOfLE inf_le_right).op ≫ X.germToFunctionField (U i ⊓ U j))
        ((eΓA j).symm (iBA_ring j b)) : X.functionField) = (b : X.functionField)
      rw [TopCat.Presheaf.germ_res, ← heΓA_val j]
      exact congrArg Subtype.val ((eΓA j).apply_symm_apply (iBA_ring j b))
    dsimp only [gChart]
    rw [reassoc_of% hres_left, reassoc_of% hres_right,
      reassoc_of% hL, reassoc_of% hR, D.glue_condition i j]
  let g : X ⟶ D.glued := 𝒰X.glueMorphisms gChart hgChart_compat
  have hg_chart : ∀ i : ι, (U i).ι ≫ g = gChart i := fun i ↦ 𝒰X.ι_glueMorphisms gChart _ i
  have hg_comm : g ≫ f₁ = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom R₁.subtype) := by
    refine 𝒰X.hom_ext _ _ fun (i : ι) ↦ ?_
    change (U i).ι ≫ g ≫ f₁ =
      (U i).ι ≫ (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom R₁.subtype)
    rw [← Category.assoc, hg_chart i, ← Category.assoc,
      affineOpen_comp_over_eq_specMap (hU_aff i)]
    dsimp only [gChart]
    rw [Category.assoc, Category.assoc, hι_f₁ i, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext r
    apply (eΓA i).injective
    apply Subtype.ext
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.apply_symm_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    let _ := hU_ne i
    rw [heΓA_val i]
    change algebraMap R₁ X.functionField r =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
        X.presheaf.map (homOfLE le_top).op ≫ X.germToFunctionField (U i)).hom r.1
    rw [hAlgR₁_eq r, hAlgK_eq r.1]
    simp
  have hg_pre : ∀ i : ι, g ⁻¹ᵁ (D.ι i).opensRange = U i := by
    intro i
    apply le_antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := hU_cov x
      let y : Spec (.of (B j)) :=
        ((hU_aff j).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom ((eΓA j).symm.toRingHom.comp (iBA_ring j)))) ⟨x, hxj⟩
      have hgx : g x = D.ι j y :=
        congrArg (fun φ : (U j).toScheme ⟶ D.glued ↦ φ ⟨x, hxj⟩) (hg_chart j)
      obtain ⟨z, hz⟩ := hx
      have heq : D.ι j y = D.ι i z := hgx.symm.trans hz.symm
      obtain ⟨v, hvy, _⟩ := (D.ι_eq_iff j i y z).mp heq
      obtain ⟨hopen_ji, hrange_ji⟩ := isOpenImmersion_subalgebra_pair B FB hFB_span hFB_clear j i
      have hy_range : y ∈ (Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (le_sup_left : B j ≤ B j ⊔ B i)).toRingHom)).opensRange :=
        ⟨v, hvy⟩
      rw [hrange_ji] at hy_range
      obtain ⟨fB, hfB⟩ := Opens.mem_iSup.mp hy_range
      obtain ⟨hfB_mem, hy_fB⟩ := Opens.mem_iSup.mp hfB
      obtain ⟨f₀, hf₀_le, hf₀_eq⟩ := hFB_lift j i fB hfB_mem
      have hxf : x ∈ X.basicOpen f₀ := by
        have hmem_spec : (hU_aff j).isoSpec.hom ⟨x, hxj⟩ ∈ PrimeSpectrum.basicOpen f₀ := by
          have hring : ((eΓA j).symm.toRingHom.comp (iBA_ring j)) fB = f₀ := by
            apply (eΓA j).injective
            apply Subtype.ext
            simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
              RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
            exact hf₀_eq
          have hy' : (PrimeSpectrum.comap ((eΓA j).symm.toRingHom.comp (iBA_ring j)))
              ((hU_aff j).isoSpec.hom ⟨x, hxj⟩) ∈ PrimeSpectrum.basicOpen fB := hy_fB
          change fB ∉ ((PrimeSpectrum.comap ((eΓA j).symm.toRingHom.comp (iBA_ring j)))
            ((hU_aff j).isoSpec.hom ⟨x, hxj⟩)).asIdeal at hy'
          change f₀ ∉ ((hU_aff j).isoSpec.hom ⟨x, hxj⟩).asIdeal
          rwa [← hring]
        have hpre_bo : (hU_aff j).isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f₀ =
            (U j).ι ⁻¹ᵁ X.basicOpen f₀ := by
          have := (hU_aff j).fromSpec_preimage_basicOpen f₀
          rw [← (hU_aff j).isoSpec_hom_fromSpec, Scheme.Hom.comp_preimage]
          have h1 : (hU_aff j).isoSpec.hom ⁻¹ᵁ ((hU_aff j).fromSpec ⁻¹ᵁ X.basicOpen f₀) =
              (hU_aff j).isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f₀ := by rw [this]
          exact h1.symm
        have : (⟨x, hxj⟩ : U j) ∈ (U j).ι ⁻¹ᵁ X.basicOpen f₀ := by
          rw [← hpre_bo]
          exact hmem_spec
        exact this
      exact (hf₀_le hxf).2
    · intro x hx
      have h := congrArg (fun φ : (U i).toScheme ⟶ D.glued ↦ φ ⟨x, hx⟩) (hg_chart i)
      exact ⟨((hU_aff i).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom ((eΓA i).symm.toRingHom.comp (iBA_ring i)))) ⟨x, hx⟩, h.symm⟩
  exact ⟨g, hg_chart, hg_pre, hg_comm⟩

private lemma isPullback_of_subalgebraGlueStruct_hom
    {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    {ι : Type u} (U : ι → X.Opens) (hU_aff : ∀ i : ι, IsAffineOpen (U i))
    (hU_ne : ∀ i : ι, Nonempty (U i))
    (hAlgK : Algebra K X.functionField)
    (hAlgK_eq : ∀ c : K, algebraMap K X.functionField c =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
        X.presheaf.map (homOfLE le_top).op ≫ X.germToFunctionField ⊤).hom c)
    (A : ι → Subalgebra K X.functionField)
    (eΓA : ∀ i : ι, Γ(X, U i) ≃+* A i)
    (heΓA_val : ∀ (i : ι) (a : Γ(X, U i)),
      let _ := hU_ne i
      (eΓA i a : X.functionField) = (X.germToFunctionField (U i) a : X.functionField))
    (R₁ : Subring K) (hAlgR₁ : Algebra R₁ X.functionField)
    (hAlgR₁_eq : ∀ r : R₁, algebraMap R₁ X.functionField r = algebraMap K X.functionField r.1)
    (B : ι → Subalgebra R₁ X.functionField)
    (hBA : ∀ (i : ι) (b : B i), (b : X.functionField) ∈ A i)
    (FB : ∀ i, ι → Finset (B i))
    (hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ X.functionField) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) = ⊤)
    (hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ X.functionField), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ X.functionField),
        ∃ (m : ℕ) (c : Csub), (f : X.functionField) ^ m * (d : X.functionField) =
          (c : X.functionField))
    (g : X ⟶ (subalgebraGlueData B FB hFB_span hFB_clear).glued)
    (hg_chart : ∀ i : ι, (U i).ι ≫ g =
      (hU_aff i).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom ((eΓA i).symm.toRingHom.comp
          (subalgebraIncRingHom (hBA i)))) ≫
        (subalgebraGlueData B FB hFB_span hFB_clear).ι i)
    (hg_pre : ∀ i : ι, g ⁻¹ᵁ ((subalgebraGlueData B FB hFB_span hFB_clear).ι i).opensRange = U i)
    (hg_comm : g ≫ subalgebraGlueStruct B FB hFB_span hFB_clear =
      (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom R₁.subtype))
    (hμ_bij : ∀ i : ι, Function.Bijective (subalgebraTensorMap R₁ hAlgR₁_eq (hBA i))) :
    IsPullback g (X ↘ Spec (.of K)) (subalgebraGlueStruct B FB hFB_span hFB_clear)
      (Spec.map (CommRingCat.ofHom R₁.subtype)) := by
  let D := subalgebraGlueData B FB hFB_span hFB_clear
  let f₁ := subalgebraGlueStruct B FB hFB_span hFB_clear
  have hι_f₁ : ∀ i : ι, D.ι i ≫ f₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ (B i))) :=
    ι_subalgebraGlueStruct B FB hFB_span hFB_clear
  let g₀ : Spec (.of K) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ K))
  let θ : X ⟶ pullback f₁ g₀ := pullback.lift g (X ↘ Spec (.of K)) hg_comm
  have hθ_fst : θ ≫ pullback.fst f₁ g₀ = g := pullback.lift_fst _ _ _
  have hθ_snd : θ ≫ pullback.snd f₁ g₀ = X ↘ Spec (.of K) := pullback.lift_snd _ _ _
  let q : ∀ j : ι, Spec (.of (B j)) ⟶ Spec (.of R₁) :=
    fun j ↦ Spec.map (CommRingCat.ofHom (algebraMap R₁ (B j)))
  let vMap : ∀ j : ι, pullback (q j) g₀ ⟶ pullback f₁ g₀ := fun j ↦
    pullback.map (q j) g₀ f₁ g₀ (D.ι j) (𝟙 _) (𝟙 _)
      (by rw [hι_f₁ j, Category.comp_id]) (by simp)
  have hvMap_fst : ∀ j : ι, vMap j ≫ pullback.fst f₁ g₀ = pullback.fst (q j) g₀ ≫ D.ι j :=
    fun j ↦ by simp [vMap]
  have hvMap_snd : ∀ j : ι, vMap j ≫ pullback.snd f₁ g₀ = pullback.snd (q j) g₀ :=
    fun j ↦ by simp [vMap]
  have hvMap_pb : ∀ j : ι,
      IsPullback (pullback.fst (q j) g₀) (vMap j) (D.ι j) (pullback.fst f₁ g₀) := fun j ↦ by
    refine IsPullback.of_bot (t := IsPullback.of_hasPullback f₁ g₀) ?_ (hvMap_fst j).symm
    rw [hvMap_snd j, hι_f₁ j]
    exact IsPullback.of_hasPullback (q j) g₀
  have hvMap_open : ∀ j : ι, IsOpenImmersion (vMap j) := fun j ↦
    MorphismProperty.of_isPullback (hvMap_pb j) (inferInstance : IsOpenImmersion (D.ι j))
  have hvMap_range : ∀ j : ι, Set.range (vMap j) = pullback.fst f₁ g₀ ⁻¹' Set.range (D.ι j) := by
    intro j
    have h1 := IsOpenImmersion.range_pullbackSnd (D.ι j) (pullback.fst f₁ g₀)
    have h2 : (hvMap_pb j).isoPullback.inv ≫ vMap j =
        pullback.snd (D.ι j) (pullback.fst f₁ g₀) := (hvMap_pb j).isoPullback_inv_snd
    rw [← h2, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (TopCat.epi_iff_surjective (hvMap_pb j).isoPullback.inv.base).mp inferInstance |>.range_eq,
      Set.image_univ] at h1
    exact h1
  let 𝒱 : (pullback f₁ g₀).OpenCover :=
    { I₀ := ι
      X := fun j ↦ pullback (q j) g₀
      f := vMap
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z ↦ ?_, hvMap_open⟩
        obtain ⟨j, y, hy⟩ := D.ι_jointly_surjective (pullback.fst f₁ g₀ z)
        have hz : z ∈ Set.range (vMap j) := by
          rw [hvMap_range j]
          exact ⟨y, hy⟩
        obtain ⟨w, hw⟩ := hz
        exact ⟨j, w, hw⟩ }
  have hIsoθ : IsIso θ := by
    refine (MorphismProperty.isomorphisms.iff θ).mp ?_
    refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒱 ?_
    intro j
    rw [MorphismProperty.isomorphisms.iff]
    let _ : IsOpenImmersion (vMap j) := hvMap_open j
    let eTgt : pullback (q j) g₀ ≅ Spec (.of (B j ⊗[R₁] K)) := pullbackSpecIso R₁ (B j) K
    have hf_i_range : θ ⁻¹ᵁ (vMap j).opensRange = U j := by
      rw [← hg_pre j]
      apply Opens.ext
      ext x
      change θ x ∈ Set.range (vMap j) ↔ g x ∈ Set.range (D.ι j)
      rw [hvMap_range j]
      change (θ ≫ pullback.fst f₁ g₀) x ∈ Set.range (D.ι j) ↔ g x ∈ Set.range (D.ι j)
      rw [hθ_fst]
    let eSrc : pullback θ (vMap j) ≅ Spec (.of (A j)) :=
      IsOpenImmersion.isoOfRangeEq (pullback.fst θ (vMap j)) (U j).ι (by
        rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.range_ι]
        exact congrArg SetLike.coe hf_i_range) ≪≫
      (hU_aff j).isoSpec ≪≫ Scheme.Spec.mapIso (eΓA j).symm.toCommRingCatIso.op
    let μ_i : B j ⊗[R₁] K →+* A j := subalgebraTensorMap R₁ hAlgR₁_eq (hBA j)
    have hsq : eSrc.inv ≫ pullback.snd θ (vMap j) ≫ eTgt.hom =
        Spec.map (CommRingCat.ofHom μ_i) := by
      rw [← cancel_mono eTgt.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
          ← cancel_mono (D.ι j), Category.assoc, Category.assoc, ← hvMap_fst j,
          ← pullback.condition_assoc, hθ_fst]
        dsimp only [eSrc]
        rw [Iso.trans_inv, Iso.trans_inv, Category.assoc, Category.assoc,
          IsOpenImmersion.isoOfRangeEq_inv_fac_assoc, hg_chart j, Iso.inv_hom_id_assoc]
        change Spec.map (CommRingCat.ofHom (eΓA j).toRingHom) ≫
          Spec.map (CommRingCat.ofHom ((eΓA j).symm.toRingHom.comp
            (subalgebraIncRingHom (hBA j)))) ≫ D.ι j = Spec.map _ ≫ D.ι j
        rw [← Spec.map_comp_assoc]
        congr 2
        ext b
        change (((eΓA j) ((eΓA j).symm (subalgebraIncRingHom (hBA j) b)) : A j) :
            X.functionField) = (μ_i (b ⊗ₜ[R₁] (1 : K)) : X.functionField)
        rw [(eΓA j).apply_symm_apply, subalgebraTensorMap_tmul, map_one, mul_one]
        rfl
      · rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
          ← hvMap_snd j, ← pullback.condition_assoc, hθ_snd]
        dsimp only [eSrc]
        rw [Iso.trans_inv, Iso.trans_inv, Category.assoc, Category.assoc,
          IsOpenImmersion.isoOfRangeEq_inv_fac_assoc,
          affineOpen_comp_over_eq_specMap (hU_aff j), Iso.inv_hom_id_assoc]
        change Spec.map (CommRingCat.ofHom (eΓA j).toRingHom) ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        congr 1
        ext c
        change (((eΓA j) (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
            X.presheaf.map (homOfLE le_top).op) c) : A j) : X.functionField) =
          (μ_i ((1 : B j) ⊗ₜ[R₁] c) : X.functionField)
        let _ := hU_ne j
        rw [heΓA_val j]
        have hL : (X.germToFunctionField (U j)
            (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
              X.presheaf.map (homOfLE le_top).op) c) : X.functionField) =
            algebraMap K X.functionField c := by
          rw [hAlgK_eq c]
          simp
        rw [hL, subalgebraTensorMap_tmul]
        change algebraMap K X.functionField c =
          (1 : X.functionField) * algebraMap K X.functionField c
        rw [one_mul]
    have hIsoSpec : IsIso (Spec.map (CommRingCat.ofHom μ_i)) := isIso_SpecMap_iff.mpr (hμ_bij j)
    rw [← hsq] at hIsoSpec
    have _ : IsIso (pullback.snd θ (vMap j) ≫ eTgt.hom) := IsIso.of_isIso_comp_left eSrc.inv _
    exact IsIso.of_isIso_comp_right (pullback.snd θ (vMap j)) eTgt.hom
  exact IsPullback.of_iso_pullback ⟨hg_comm⟩ (@asIso _ _ _ _ θ hIsoθ) hθ_fst hθ_snd

/-- Every integral, separated, quasi-compact, locally finite-type `K`-scheme `X` spreads out
to an integral, separated, quasi-compact, locally finite-type scheme `X₁` over a Noetherian
subring `R₀ ⊆ K°` whose base change along `Spec K° ⟶ Spec R₀` recovers `X`. -/
theorem exists_spreadingOut_over_noetherian_subring
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsSeparated (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    ∃ (R₀ : Subring (NormedField.valuationSubring K)) (_ : IsNoetherianRing R₀)
      (X₁ : Scheme.{u}) (_ : IsIntegral X₁)
      (f₀ : X₁ ⟶ Spec (.of R₀)) (_ : IsSeparated f₀) (_ : QuasiCompact f₀)
      (_ : LocallyOfFiniteType f₀) (g : X ⟶ X₁),
      IsPullback g ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
        f₀ (Spec.map (CommRingCat.ofHom R₀.subtype)) := by
  classical
  -- Step 1: Finite nonempty affine open cover `{U i}` of `X`.
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  have _ : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of K))
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    have hx := SetLike.ext_iff.mp (iSup_affineOpens_eq_top X) x
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp (hx.mpr trivial)
    exact Set.mem_iUnion.mpr ⟨U, hU⟩
  obtain ⟨t₀, ht₀⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov
  let t : Finset X.affineOpens := t₀.filter fun U ↦ (U.1 : Set X).Nonempty
  have ht_cov : ∀ x : X, ∃ U ∈ t, x ∈ U.1 := by
    intro x
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht₀ (Set.mem_univ x))
    exact ⟨U, Finset.mem_filter.mpr ⟨hUt, ⟨x, hxU⟩⟩, hxU⟩
  let ι : Type u := {U : X.affineOpens // U ∈ t}
  have _ : Fintype ι := inferInstance
  have _ : Nonempty ι := by
    obtain ⟨U, hUt, _⟩ := ht_cov (Classical.arbitrary X)
    exact ⟨⟨U, hUt⟩⟩
  let U : ι → X.Opens := fun i ↦ i.1.1
  have hU_aff : ∀ i : ι, IsAffineOpen (U i) := fun i ↦ i.1.2
  have hU_ne : ∀ i : ι, Nonempty (U i) := fun i ↦ (Finset.mem_filter.mp i.2).2.to_subtype
  have hU_cov : ∀ x : X, ∃ i : ι, x ∈ U i := fun x ↦ by
    obtain ⟨V, hVt, hxV⟩ := ht_cov x
    exact ⟨⟨V, hVt⟩, hxV⟩
  have hU_inf_aff : ∀ i j : ι, IsAffineOpen (U i ⊓ U j) := fun i j ↦ (hU_aff i).inf (hU_aff j)
  have hU_inf_ne : ∀ i j : ι, Nonempty (U i ⊓ U j : X.Opens) := fun i j ↦ by
    have h1 := (hU_ne i).some
    have h2 := (hU_ne j).some
    obtain ⟨x, hx⟩ := PreirreducibleSpace.isPreirreducible_univ (U i : Set X) (U j : Set X)
      (U i).isOpen (U j).isOpen ⟨h1.1, trivial, h1.2⟩ ⟨h2.1, trivial, h2.2⟩
    exact ⟨⟨x, hx.2.1, hx.2.2⟩⟩
  -- Step 2: Identify each `Γ(X, U i)` with a `K`-subalgebra `A i ≤ X.functionField`.
  let kToU (W : X.Opens) : CommRingCat.of K ⟶ Γ(X, W) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
      X.presheaf.map (homOfLE le_top).op
  let algK : Algebra K X.functionField := (kToU ⊤ ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let _ := algK
  let algOf (W : X.Opens) [Nonempty W] : Subalgebra K X.functionField :=
    let _ : Algebra K Γ(X, W) := (kToU W).hom.toAlgebra
    ({ toRingHom := (X.germToFunctionField W).hom
       commutes' := fun c ↦ by
         change (kToU W ≫ X.germToFunctionField W).hom c =
           (kToU ⊤ ≫ X.germToFunctionField ⊤).hom c
         simp [kToU] } : Γ(X, W) →ₐ[K] X.functionField).range
  let A : ι → Subalgebra K X.functionField := fun i ↦
    let _ := hU_ne i
    algOf (U i)
  have hA_inf : ∀ i j : ι,
      (let _ := hU_inf_ne i j; algOf (U i ⊓ U j)) = A i ⊔ A j := fun i j ↦ by
    let _ := hU_ne i
    let _ := hU_ne j
    let _ := hU_inf_ne i j
    exact subalgebra_inf_eq_sup (hU_aff i) (hU_aff j)
  let eΓA : ∀ i : ι, Γ(X, U i) ≃+* A i := fun i ↦
    let _ := hU_ne i
    RingEquiv.ofBijective
      ((X.germToFunctionField (U i)).hom.codRestrict (A i).toSubring fun a ↦ ⟨a, rfl⟩)
      ⟨fun a b h ↦ X.germToFunctionField_injective (U i) (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  let eΓAinf : ∀ i j : ι, Γ(X, U i ⊓ U j) ≃+* (A i ⊔ A j : Subalgebra K X.functionField) :=
    fun i j ↦
      let _ := hU_inf_ne i j
      RingEquiv.ofBijective
        ((X.germToFunctionField (U i ⊓ U j)).hom.codRestrict
          (A i ⊔ A j : Subalgebra K X.functionField).toSubring fun a ↦ by
            rw [← hA_inf i j]
            exact ⟨a, rfl⟩)
        ⟨fun a b h ↦ X.germToFunctionField_injective (U i ⊓ U j) (congrArg Subtype.val h),
          fun ⟨y, hy⟩ ↦ by
            rw [← hA_inf i j] at hy
            obtain ⟨a, ha⟩ := hy
            exact ⟨a, Subtype.ext ha⟩⟩
  -- Step 3: Finite basic open covers `Fraw i j` and finite `K`-generating sets `S i` of `A i`.
  have hF_exists : ∀ i j : ι,
      ∃ s : Finset {f : Γ(X, U i) // X.basicOpen f ≤ U i ⊓ U j},
        s.sup (fun x ↦ X.basicOpen x.1) = U i ⊓ U j := fun i j ↦
    (hU_aff i).exists_finset_sup_basicOpen_eq (hU_inf_aff i j).isCompact inf_le_left
  choose Fraw hFraw using hF_exists
  have hA_ft : ∀ i : ι, Algebra.FiniteType K (A i) := fun i ↦ by
    let _ : Algebra K Γ(X, U i) := (kToU (U i)).hom.toAlgebra
    have hftΓ : (kToU (U i)).hom.FiniteType := by
      have happ : ((X ↘ Spec (.of K)).appLE ⊤ (U i) le_top).hom.FiniteType :=
        LocallyOfFiniteType.finiteType_appLE (X ↘ Spec (.of K))
          (isAffineOpen_top _) (hU_aff i) le_top
      have heq : kToU (U i) = (Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ (U i) le_top := by
        simp [kToU, Scheme.Hom.appLE]
      rw [heq, CommRingCat.hom_comp]
      exact RingHom.FiniteType.comp happ
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective)
    have hftAlg : Algebra.FiniteType K Γ(X, U i) := hftΓ
    let eAlg : Γ(X, U i) ≃ₐ[K] A i :=
      AlgEquiv.ofRingEquiv (f := eΓA i) fun c ↦ Subtype.ext (by
        let _ := hU_ne i
        change (kToU (U i) ≫ X.germToFunctionField (U i)).hom c =
          (kToU ⊤ ≫ X.germToFunctionField ⊤).hom c
        simp [kToU])
    exact Algebra.FiniteType.equiv hftAlg eAlg
  have hgen0 : ∀ i : ι, ∃ s : Finset (A i), Algebra.adjoin K (s : Set (A i)) = ⊤ := fun i ↦
    (hA_ft i).out
  choose S0 hS0 using hgen0
  let S : ∀ i : ι, Finset (A i) := fun i ↦
    S0 i ∪ Finset.univ.biUnion fun j : ι ↦ (Fraw i j).image fun f ↦ eΓA i f.1
  let σ : ι → Type u := fun i ↦ {a : A i // a ∈ S i}
  have _ : ∀ i : ι, Fintype (σ i) := fun _ ↦ inferInstance
  have hπK_surj : ∀ i : ι,
      Function.Surjective (MvPolynomial.aeval (R := K) (fun k : σ i ↦ k.1)) := by
    intro i a
    have htop : Algebra.adjoin K (Set.range (fun k : σ i ↦ k.1)) = ⊤ := by
      rw [eq_top_iff, ← hS0 i]
      refine Algebra.adjoin_mono fun x hx ↦ ?_
      exact ⟨⟨x, Finset.mem_union_left _ hx⟩, rfl⟩
    have hmem : a ∈ (MvPolynomial.aeval (R := K) (fun k : σ i ↦ k.1)).range := by
      rw [MvPolynomial.aeval_range, htop]
      trivial
    exact hmem
  -- Step 4: Collect finitely many `K`-coefficients for defining ideals, partitions of unity,
  -- and denominator-clearing polynomials.
  have hG_exists : ∀ i : ι, ∃ G : Finset (MvPolynomial (σ i) K),
      RingHom.ker (MvPolynomial.aeval (R := K) (fun k : σ i ↦ k.1)).toRingHom =
        Ideal.span (G : Set _) := fun i ↦ by
    obtain ⟨G, hG⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance
      (RingHom.ker (MvPolynomial.aeval (R := K) (fun k : σ i ↦ k.1)).toRingHom)
    exact ⟨G, hG.symm⟩
  choose G hG using hG_exists
  let pairVal (i j : ι) : σ i ⊕ σ j → (A i ⊔ A j : Subalgebra K X.functionField) :=
    Sum.elim (fun k ↦ ⟨(k.1 : X.functionField), (le_sup_left : A i ≤ A i ⊔ A j) k.1.2⟩)
      (fun k ↦ ⟨(k.1 : X.functionField), (le_sup_right : A j ≤ A i ⊔ A j) k.1.2⟩)
  have hpair_surj : ∀ i j : ι,
      Function.Surjective (MvPolynomial.aeval (R := K) (pairVal i j)) := by
    intro i j y
    have htop : (MvPolynomial.aeval (R := K) (pairVal i j)).range = ⊤ := by
      rw [MvPolynomial.aeval_range, eq_top_iff]
      have hmap : (A i ⊔ A j : Subalgebra K X.functionField) ≤
          (Algebra.adjoin K (Set.range (pairVal i j))).map (A i ⊔ A j).val := by
        refine sup_le ?_ ?_
        · intro x hx
          obtain ⟨p, hp⟩ := hπK_surj i ⟨x, hx⟩
          have hp' : MvPolynomial.aeval (R := K) (pairVal i j)
              (MvPolynomial.rename Sum.inl p) =
              ⟨x, (le_sup_left : A i ≤ A i ⊔ A j) hx⟩ := by
            apply Subtype.ext
            rw [MvPolynomial.aeval_rename]
            have hco : ∀ q : MvPolynomial (σ i) K,
                ((MvPolynomial.aeval (R := K) (pairVal i j ∘ Sum.inl) q :
                  (A i ⊔ A j : Subalgebra K X.functionField)) : X.functionField) =
                ((MvPolynomial.aeval (R := K) (fun k : σ i ↦ k.1) q : A i) :
                  X.functionField) := by
              intro q
              induction q using MvPolynomial.induction_on with
              | C c => simp only [MvPolynomial.aeval_C]; rfl
              | add q₁ q₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
              | mul_X q₁ k h₁ =>
                simp only [map_mul, MvPolynomial.aeval_X, Subalgebra.coe_mul, h₁,
                  Function.comp_apply, pairVal, Sum.elim_inl]
            rw [hco p, hp]
          exact ⟨⟨x, (le_sup_left : A i ≤ A i ⊔ A j) hx⟩, by
            rw [← MvPolynomial.aeval_range]
            exact ⟨MvPolynomial.rename Sum.inl p, hp'⟩, rfl⟩
        · intro x hx
          obtain ⟨p, hp⟩ := hπK_surj j ⟨x, hx⟩
          have hp' : MvPolynomial.aeval (R := K) (pairVal i j)
              (MvPolynomial.rename Sum.inr p) =
              ⟨x, (le_sup_right : A j ≤ A i ⊔ A j) hx⟩ := by
            apply Subtype.ext
            rw [MvPolynomial.aeval_rename]
            have hco : ∀ q : MvPolynomial (σ j) K,
                ((MvPolynomial.aeval (R := K) (pairVal i j ∘ Sum.inr) q :
                  (A i ⊔ A j : Subalgebra K X.functionField)) : X.functionField) =
                ((MvPolynomial.aeval (R := K) (fun k : σ j ↦ k.1) q : A j) :
                  X.functionField) := by
              intro q
              induction q using MvPolynomial.induction_on with
              | C c => simp only [MvPolynomial.aeval_C]; rfl
              | add q₁ q₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
              | mul_X q₁ k h₁ =>
                simp only [map_mul, MvPolynomial.aeval_X, Subalgebra.coe_mul, h₁,
                  Function.comp_apply, pairVal, Sum.elim_inr]
            rw [hco p, hp]
          exact ⟨⟨x, (le_sup_right : A j ≤ A i ⊔ A j) hx⟩, by
            rw [← MvPolynomial.aeval_range]
            exact ⟨MvPolynomial.rename Sum.inr p, hp'⟩, rfl⟩
      intro z _
      obtain ⟨w, hw, hzw⟩ := hmap z.2
      exact (Subtype.ext hzw) ▸ hw
    have : y ∈ (MvPolynomial.aeval (R := K) (pairVal i j)).range := htop.symm ▸ trivial
    exact this
  have hpou_exists : ∀ i j : ι,
      ∃ c : {f : Γ(X, U i) // X.basicOpen f ≤ U i ⊓ U j} → MvPolynomial (σ i ⊕ σ j) K,
        ∑ f ∈ Fraw i j,
          (MvPolynomial.aeval (R := K) (pairVal i j) (c f) : X.functionField) *
            (eΓA i f.1 : X.functionField) = 1 := by
    intro i j
    let res : Γ(X, U i) →+* Γ(X, U i ⊓ U j) := (X.presheaf.map (homOfLE inf_le_left).op).hom
    let s : Set Γ(X, U i ⊓ U j) := Set.range (fun f : {f // f ∈ Fraw i j} ↦ res f.1.1)
    have hspan : Ideal.span s = ⊤ := by
      refine (hU_inf_aff i j).iSup_basicOpen_eq_self_iff.mp ?_
      apply le_antisymm
      · exact iSup_le fun g ↦ X.basicOpen_le g.1
      · calc U i ⊓ U j = (Fraw i j).sup (fun x ↦ X.basicOpen x.1) := (hFraw i j).symm
          _ ≤ ⨆ g : s, X.basicOpen g.1 := by
            refine Finset.sup_le fun f hf ↦ ?_
            have hle : X.basicOpen f.1 ≤ X.basicOpen (res f.1) := by
              rw [X.basicOpen_res f.1 (homOfLE inf_le_left).op]
              exact le_inf f.2 le_rfl
            exact hle.trans (le_iSup (fun g : s ↦ X.basicOpen g.1) ⟨res f.1, ⟨⟨f, hf⟩, rfl⟩⟩)
    have h1mem : (1 : Γ(X, U i ⊓ U j)) ∈ Ideal.span s := hspan.symm ▸ Submodule.mem_top
    obtain ⟨d, hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1mem
    have hlift : ∀ f : {f // f ∈ Fraw i j},
        ∃ q : MvPolynomial (σ i ⊕ σ j) K,
          MvPolynomial.aeval (R := K) (pairVal i j) q = eΓAinf i j (d f) := fun f ↦
      hpair_surj i j (eΓAinf i j (d f))
    choose q hq using hlift
    refine ⟨fun f ↦ if h : f ∈ Fraw i j then q ⟨f, h⟩ else 0, ?_⟩
    have hsum1 : ∑ f : {f // f ∈ Fraw i j},
        (eΓAinf i j (d f) : X.functionField) * (eΓA i f.1.1 : X.functionField) = 1 := by
      let ψ : Γ(X, U i ⊓ U j) →+* X.functionField :=
        (A i ⊔ A j : Subalgebra K X.functionField).val.toRingHom.comp (eΓAinf i j).toRingHom
      have hmap : ψ (∑ f : {f // f ∈ Fraw i j}, d f * res f.1.1) = ψ 1 := by
        simpa [smul_eq_mul] using congrArg ψ hd
      rw [map_sum, map_one] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [map_mul]
      congr 1
      let _ := hU_ne i
      let _ := hU_inf_ne i j
      change (X.germToFunctionField (U i) f.1.1 : X.functionField) =
        ((X.presheaf.map (homOfLE inf_le_left).op ≫ X.germToFunctionField (U i ⊓ U j)) f.1.1)
      rw [TopCat.Presheaf.germ_res]
    rw [← Finset.sum_attach (Fraw i j), ← hsum1]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [f.2, ↓reduceDIte, hq f]
  choose pouPoly hpouPoly using hpou_exists
  have hclear_exists : ∀ (i j : ι) (f : {f // f ∈ Fraw i j}) (k : σ j),
      ∃ (m : ℕ) (r : MvPolynomial (σ i) K),
        (eΓA i f.1.1 : X.functionField) ^ m * (k.1 : X.functionField) =
          (MvPolynomial.aeval (R := K) (fun t : σ i ↦ t.1) r : X.functionField) := by
    intro i j f k
    by_cases hf0 : (eΓA i f.1.1 : X.functionField) = 0
    · exact ⟨1, 0, by simp [hf0]⟩
    · let _ := hU_ne i
      let _ := hU_ne j
      have hgen_mem : genericPoint X ∈ X.basicOpen f.1.1 := by
        have hmemU : genericPoint X ∈ U i :=
          ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr (by simpa using hU_ne i)
        rw [X.mem_basicOpen f.1.1 (genericPoint X) hmemU]
        exact isUnit_iff_ne_zero.mpr hf0
      let _ : Nonempty (X.basicOpen f.1.1) := ⟨⟨genericPoint X, hgen_mem⟩⟩
      let aj : Γ(X, U j) := (eΓA j).symm k.1
      have hle_j : X.basicOpen f.1.1 ≤ U j := f.1.2.trans inf_le_right
      let b : Γ(X, X.basicOpen f.1.1) := X.presheaf.map (homOfLE hle_j).op aj
      let _ := (hU_aff i).isLocalization_basicOpen f.1.1
      obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hab⟩ := IsLocalization.surj (Submonoid.powers f.1.1) b
      obtain ⟨r, hr⟩ := hπK_surj i (eΓA i a)
      refine ⟨m, r, ?_⟩
      have hgerm := congrArg (fun z : Γ(X, X.basicOpen f.1.1) ↦
        (X.germToFunctionField (X.basicOpen f.1.1) z : X.functionField)) hab
      have hres_f : (X.germToFunctionField (X.basicOpen f.1.1)
          (algebraMap Γ(X, U i) Γ(X, X.basicOpen f.1.1) (f.1.1 ^ m)) : X.functionField) =
          (eΓA i f.1.1 : X.functionField) ^ m := by
        change ((X.presheaf.map (homOfLE (X.basicOpen_le f.1.1)).op ≫
          X.germToFunctionField (X.basicOpen f.1.1)) (f.1.1 ^ m) : X.functionField) = _
        rw [TopCat.Presheaf.germ_res, map_pow]
        rfl
      have hres_a : (X.germToFunctionField (X.basicOpen f.1.1)
          (algebraMap Γ(X, U i) Γ(X, X.basicOpen f.1.1) a) : X.functionField) =
          (eΓA i a : X.functionField) := by
        change ((X.presheaf.map (homOfLE (X.basicOpen_le f.1.1)).op ≫
          X.germToFunctionField (X.basicOpen f.1.1)) a : X.functionField) = _
        rw [TopCat.Presheaf.germ_res]
        rfl
      have hres_b : (X.germToFunctionField (X.basicOpen f.1.1) b : X.functionField) =
          (k.1 : X.functionField) := by
        change ((X.presheaf.map (homOfLE hle_j).op ≫
          X.germToFunctionField (X.basicOpen f.1.1)) aj : X.functionField) = _
        rw [TopCat.Presheaf.germ_res]
        exact congrArg Subtype.val ((eΓA j).apply_symm_apply k.1)
      rw [map_mul, hres_b, hres_f, hres_a] at hgerm
      rw [mul_comm, hgerm, ← hr]
  choose clearExp clearPoly hclearPoly using hclear_exists
  -- Step 5: Collect all finitely many `K`-coefficients and build `(R₀, R₁)`.
  let coeffs {α : Type u} (p : MvPolynomial α K) : Finset K :=
    p.support.image (fun m ↦ p.coeff m)
  let C_G : Finset K := Finset.univ.biUnion fun i : ι ↦ (G i).biUnion coeffs
  let C_pou : Finset K := Finset.univ.biUnion fun i : ι ↦ Finset.univ.biUnion fun j : ι ↦
    (Fraw i j).biUnion fun f ↦ coeffs (pouPoly i j f)
  let C_clr : Finset K := Finset.univ.biUnion fun i : ι ↦ Finset.univ.biUnion fun j : ι ↦
    Finset.univ.biUnion fun f : {f // f ∈ Fraw i j} ↦
      Finset.univ.biUnion fun k : σ j ↦ coeffs (clearPoly i j f k)
  let C : Finset K := C_G ∪ C_pou ∪ C_clr
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  obtain ⟨R₀, hNoeth, R₁, i₀₁, hCR₁, _, hopen₀₁, hpb₀₁⟩ :=
    exists_noetherianSubring_of_finset hπ0 hπ1 C
  -- Step 6: Define `R₁`-subalgebras `B i ≤ X.functionField` and verify gluing/base-change.
  let algR₁ : Algebra R₁ X.functionField :=
    ((algebraMap K X.functionField).comp R₁.subtype).toAlgebra
  let _ := algR₁
  let _ : IsScalarTower R₁ K X.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B : ι → Subalgebra R₁ X.functionField := fun i ↦
    Algebra.adjoin R₁ (Set.range (fun k : σ i ↦ (k.1 : X.functionField)))
  have hBA : ∀ (i : ι) (b : B i), (b : X.functionField) ∈ A i := fun i b ↦ by
    refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ A i) ?_ ?_ ?_ ?_ b.2
    · rintro _ ⟨k, rfl⟩; exact k.1.2
    · intro r; exact (A i).algebraMap_mem (r : K)
    · intro _ _ _ _ hx hy; exact add_mem hx hy
    · intro _ _ _ _ hx hy; exact mul_mem hx hy
  let sB (i : ι) : σ i → B i := fun k ↦
    ⟨(k.1 : X.functionField), Algebra.subset_adjoin ⟨k, rfl⟩⟩
  have hsB_surj : ∀ i : ι, Function.Surjective (MvPolynomial.aeval (R := R₁) (sB i)) := by
    intro i b
    have hle : B i ≤ (MvPolynomial.aeval (R := R₁) (sB i)).range.map (B i).val := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨sB i k, ⟨MvPolynomial.X k, by simp⟩, rfl⟩
    obtain ⟨b', ⟨p, hp⟩, hb'⟩ := hle b.2
    exact ⟨p, hp.trans (Subtype.ext hb')⟩
  have hB_ft : ∀ i : ι, Algebra.FiniteType R₁ (B i) := fun _ ↦
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hfB_mem : ∀ (i j : ι) (f : {f // f ∈ Fraw i j}),
      (eΓA i f.1.1 : X.functionField) ∈ B i := by
    intro i j f
    have hmemS : eΓA i f.1.1 ∈ S i := Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ f.2⟩
    exact Algebra.subset_adjoin ⟨⟨eΓA i f.1.1, hmemS⟩, rfl⟩
  let FB (i j : ι) : Finset (B i) :=
    (Fraw i j).attach.image fun f ↦ ⟨(eΓA i f.1.1 : X.functionField), hfB_mem i j f⟩
  have hFB_span : ∀ (i j : ι) (D : Subalgebra R₁ X.functionField) (hBiD : B i ≤ D), B j ≤ D →
      Ideal.span ((fun f : B i ↦ (Subalgebra.inclusion hBiD f : D)) '' (FB i j : Set (B i))) =
        ⊤ := by
    intro i j D hBiD hBjD
    rw [Ideal.eq_top_iff_one]
    have hval_pou : ∀ f : {f // f ∈ Fraw i j},
        (MvPolynomial.aeval (R := K) (pairVal i j) (pouPoly i j f) : X.functionField) ∈ D := by
      intro f
      have hcoeff : ∀ m ∈ (pouPoly i j f).support, (pouPoly i j f).coeff m ∈ R₁ := fun m hm ↦
        hCR₁ _ (Finset.mem_union_left _ (Finset.mem_union_right _ <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_biUnion.mpr ⟨f.1, f.2, Finset.mem_image_of_mem _ hm⟩⟩⟩))
      obtain ⟨q₀, hq₀⟩ := exists_mvPolynomial_map_eq R₁ (pouPoly i j f) hcoeff
      let pairD : σ i ⊕ σ j → D :=
        Sum.elim (fun k ↦ ⟨(k.1 : X.functionField), hBiD (sB i k).2⟩)
          (fun k ↦ ⟨(k.1 : X.functionField), hBjD (sB j k).2⟩)
      have heq_all : ∀ q : MvPolynomial (σ i ⊕ σ j) R₁,
          (MvPolynomial.aeval (R := R₁) pairD q : X.functionField) =
            (MvPolynomial.aeval (R := K) (pairVal i j) (MvPolynomial.map R₁.subtype q) :
              X.functionField) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C r => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]; rfl
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add, map_add, map_add]
          simp only [Subalgebra.coe_add, h₁, h₂]
        | mul_X p₁ k h₁ =>
          rw [map_mul, map_mul, MvPolynomial.map_X, map_mul]
          simp only [MvPolynomial.aeval_X, Subalgebra.coe_mul, h₁]
          cases k <;> rfl
      have heq : (MvPolynomial.aeval (R := R₁) pairD q₀ : X.functionField) =
          (MvPolynomial.aeval (R := K) (pairVal i j) (pouPoly i j f) : X.functionField) := by
        rw [heq_all q₀, hq₀]
      rw [← heq]
      exact (MvPolynomial.aeval (R := R₁) pairD q₀).2
    have hsumD : (1 : D) = ∑ f ∈ (Fraw i j).attach,
        (⟨(MvPolynomial.aeval (R := K) (pairVal i j) (pouPoly i j f.1) : X.functionField),
          hval_pou f⟩ : D) *
        Subalgebra.inclusion hBiD ⟨(eΓA i f.1.1 : X.functionField), hfB_mem i j f⟩ := by
      apply Subtype.ext
      change (1 : X.functionField) = D.val.toRingHom (∑ f ∈ (Fraw i j).attach, _)
      rw [map_sum]
      have hterm : ∀ f ∈ (Fraw i j).attach,
          D.val.toRingHom
            ((⟨(MvPolynomial.aeval (R := K) (pairVal i j) (pouPoly i j f.1) : X.functionField),
                hval_pou f⟩ : D) *
              Subalgebra.inclusion hBiD ⟨(eΓA i f.1.1 : X.functionField), hfB_mem i j f⟩) =
          (MvPolynomial.aeval (R := K) (pairVal i j) (pouPoly i j f.1) : X.functionField) *
            (eΓA i f.1.1 : X.functionField) := fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_attach (Fraw i j) (fun f ↦
        (MvPolynomial.aeval (R := K) (pairVal i j) (pouPoly i j f) : X.functionField) *
          (eΓA i f.1 : X.functionField))]
      exact (hpouPoly i j).symm
    rw [hsumD]
    refine Ideal.sum_mem _ fun f _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    exact ⟨⟨(eΓA i f.1.1 : X.functionField), hfB_mem i j f⟩,
      Finset.mem_image_of_mem _ (Finset.mem_attach _ f), rfl⟩
  have hFB_clear : ∀ (i j : ι) (Csub : Subalgebra R₁ X.functionField), B i ≤ Csub →
      ∀ f ∈ FB i j, ∀ d : (Csub ⊔ B j : Subalgebra R₁ X.functionField),
        ∃ (m : ℕ) (c : Csub), (f : X.functionField) ^ m * (d : X.functionField) =
          (c : X.functionField) := by
    intro i j Csub hBiC f hf
    obtain ⟨f0, _, hf0_eq⟩ := Finset.mem_image.mp hf
    have hf_val : (f : X.functionField) = (eΓA i f0.1.1 : X.functionField) :=
      congrArg Subtype.val hf0_eq.symm
    let Sclr : Subalgebra R₁ X.functionField :=
      { carrier :=
          {x | ∃ (m : ℕ) (c : Csub), (f : X.functionField) ^ m * x = (c : X.functionField)}
        mul_mem' := by
          rintro x y ⟨m, c₁, h₁⟩ ⟨n, c₂, h₂⟩
          refine ⟨m + n, c₁ * c₂, ?_⟩
          push_cast
          calc
            (f : X.functionField) ^ (m + n) * (x * y)
                = ((f : X.functionField) ^ m * x) * ((f : X.functionField) ^ n * y) := by
                  rw [pow_add]; ring
            _ = (c₁ : X.functionField) * (c₂ : X.functionField) := by rw [h₁, h₂]
        one_mem' := ⟨0, 1, by simp⟩
        add_mem' := by
          rintro x y ⟨m, c₁, h₁⟩ ⟨n, c₂, h₂⟩
          let fC : Csub := ⟨(f : X.functionField), hBiC f.2⟩
          refine ⟨m + n, fC ^ n * c₁ + fC ^ m * c₂, ?_⟩
          push_cast
          calc
            (f : X.functionField) ^ (m + n) * (x + y)
                = (f : X.functionField) ^ n * ((f : X.functionField) ^ m * x) +
                  (f : X.functionField) ^ m * ((f : X.functionField) ^ n * y) := by
                  rw [pow_add]; ring
            _ = (f : X.functionField) ^ n * (c₁ : X.functionField) +
                  (f : X.functionField) ^ m * (c₂ : X.functionField) := by rw [h₁, h₂]
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun r ↦ ⟨0, algebraMap R₁ Csub r, by simp⟩ }
    have hle : Csub ⊔ B j ≤ Sclr := by
      refine sup_le (fun c hc ↦ ⟨0, ⟨c, hc⟩, by simp⟩) (Algebra.adjoin_le ?_)
      rintro _ ⟨k, rfl⟩
      have hcoeff : ∀ m ∈ (clearPoly i j f0 k).support, (clearPoly i j f0 k).coeff m ∈ R₁ :=
        fun m hm ↦ hCR₁ _ (Finset.mem_union_right _ <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_biUnion.mpr ⟨f0, Finset.mem_univ f0,
                Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hm⟩⟩⟩⟩)
      obtain ⟨r₀, hr₀⟩ := exists_mvPolynomial_map_eq R₁ (clearPoly i j f0 k) hcoeff
      let cB : B i := MvPolynomial.aeval (R := R₁) (sB i) r₀
      have hcB_all : ∀ q : MvPolynomial (σ i) R₁,
          (MvPolynomial.aeval (R := R₁) (sB i) q : X.functionField) =
            (MvPolynomial.aeval (R := K) (fun t : σ i ↦ t.1) (MvPolynomial.map R₁.subtype q) :
              X.functionField) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C r => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]; rfl
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add, map_add, map_add]
          simp only [Subalgebra.coe_add, h₁, h₂]
        | mul_X p₁ t h₁ =>
          rw [map_mul, map_mul, MvPolynomial.map_X, map_mul]
          simp only [MvPolynomial.aeval_X, Subalgebra.coe_mul, h₁]
          rfl
      have hcB : (cB : X.functionField) =
          (MvPolynomial.aeval (R := K) (fun t : σ i ↦ t.1) (clearPoly i j f0 k) :
            X.functionField) := by
        change (MvPolynomial.aeval (R := R₁) (sB i) r₀ : X.functionField) = _
        rw [hcB_all r₀, hr₀]
      refine ⟨clearExp i j f0 k, ⟨(cB : X.functionField), hBiC cB.2⟩, ?_⟩
      rw [hf_val, hclearPoly i j f0 k, ← hcB]
    intro d
    exact hle d.2
  -- Step 7 & 8: Glue `X₁` over `Spec R₁`, get its properties and generic-fiber pullback `g`.
  obtain ⟨hInt₁, hSep₁, hQC₁, hFT₁⟩ :=
    properties_subalgebraGlueStruct B FB hB_ft hFB_span hFB_clear
  have hFB_lift : ∀ (i j : ι) (f : B i), f ∈ FB i j →
      ∃ f₀ : Γ(X, U i), X.basicOpen f₀ ≤ U i ⊓ U j ∧
        (f : X.functionField) = (eΓA i f₀ : X.functionField) := by
    intro i j f hf
    obtain ⟨f₀, _, hf₀_eq⟩ := Finset.mem_image.mp hf
    exact ⟨f₀.1.1, f₀.1.2, congrArg Subtype.val hf₀_eq.symm⟩
  have hμ_bij : ∀ i : ι, Function.Bijective (subalgebraTensorMap R₁ (fun _ ↦ rfl) (hBA i)) := by
    intro i
    have hG_lift : ∀ p : {p // p ∈ G i},
        ∃ p₀ : MvPolynomial (σ i) R₁, MvPolynomial.map R₁.subtype p₀ = p.1 := fun p ↦
      exists_mvPolynomial_map_eq R₁ p.1 fun m hm ↦
        hCR₁ _ (Finset.mem_union_left _ (Finset.mem_union_left _ <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨p.1, p.2, Finset.mem_image_of_mem _ hm⟩⟩))
    choose G0 hG0 using hG_lift
    have hker_eq : RingHom.ker
        (MvPolynomial.aeval (R := K) (fun k : σ i ↦ (⟨(sB i k : X.functionField),
          hBA i (sB i k)⟩ : A i))).toRingHom =
        Ideal.span (MvPolynomial.map R₁.subtype '' Set.range G0) := by
      have hrange : MvPolynomial.map R₁.subtype '' Set.range G0 = (G i : Set _) := by
        ext p
        simp only [Set.mem_image, Set.mem_range, Subtype.exists, Finset.mem_coe]
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hG0 ⟨q, hq⟩]
        · intro hp; exact ⟨G0 ⟨p, hp⟩, ⟨p, hp, rfl⟩, hG0 ⟨p, hp⟩⟩
      rw [hrange]
      exact hG i
    exact bijective_baseChange_subalgebra R₁ (hBA i) (sB i) (hsB_surj i) (hπK_surj i)
      (Set.range G0) hker_eq
  obtain ⟨g, hg_chart, hg_pre, hg_comm⟩ := exists_hom_subalgebraGlueStruct U hU_aff hU_ne hU_cov
    hU_inf_aff hU_inf_ne algK (fun _ ↦ rfl) A eΓA (fun _ _ ↦ rfl) eΓAinf (fun _ _ _ ↦ rfl)
    R₁ algR₁ (fun _ ↦ rfl) B hBA FB hFB_span hFB_clear hFB_lift
  have hpb₁ := isPullback_of_subalgebraGlueStruct_hom U hU_aff hU_ne algK (fun _ ↦ rfl)
    A eΓA (fun _ _ ↦ rfl) R₁ algR₁ (fun _ ↦ rfl) B hBA FB hFB_span hFB_clear
    g hg_chart hg_pre hg_comm hμ_bij
  -- Step 9: Compose with `Spec R₁ ⟶ Spec R₀` and paste the two pullback squares vertically.
  let X₁ : Scheme.{u} := (subalgebraGlueData B FB hFB_span hFB_clear).glued
  let f₀ : X₁ ⟶ Spec (.of R₀) :=
    subalgebraGlueStruct B FB hFB_span hFB_clear ≫ Spec.map (CommRingCat.ofHom i₀₁)
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom i₀₁)) := hopen₀₁
  have hSep₀ : IsSeparated f₀ := inferInstance
  have hQC₀ : QuasiCompact f₀ := inferInstance
  have hFT₀ : LocallyOfFiniteType f₀ := inferInstance
  exact ⟨R₀, hNoeth, X₁, hInt₁, f₀, hSep₀, hQC₀, hFT₀, g, hpb₁.paste_vert hpb₀₁⟩

end SpreadingOut

end AlgebraicGeometry
