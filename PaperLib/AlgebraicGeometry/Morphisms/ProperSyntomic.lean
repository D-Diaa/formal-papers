/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Fiber
public import TauCeti.RingTheory.RingHom.StandardSyntomic

import PaperLib.RingTheory.DiscreteValuationRing.SyntomicFiber
import TauCeti.RingTheory.Syntomic.Fiber

/-!
# Proper Propagation of Syntomicity over Dimension-One Local Domains

Over a local integral domain `R` of Krull dimension at most one (in particular, any discrete
valuation ring), this module proves that a proper, flat morphism `π : 𝒳 ⟶ Spec R` locally of
finite presentation is syntomic of relative dimension `d` whenever its special fiber is syntomic
of relative dimension `d` and the generic fiber has Krull dimension at most `d` on affine charts
covering the special fiber.

## Main results

* `PaperLib.AlgebraicGeometry.Morphisms.syntomicOfRelativeDimension_open_of_away`
* `syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineCover`
* `syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_isDiscreteValuationRing`
* `syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineOpen`

## References

* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  doi:10.1007/bf02684747.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  doi:10.1093/oso/9780198502845.001.0001.
-/

open CategoryTheory Limits Opposite TensorProduct
open _root_.AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.RingTheory.DiscreteValuationRing

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

/-- If `U ≅ Spec B` is an affine open chart of `𝒳` over `Spec R` and `B[1/g]` is standard
syntomic of relative dimension `d` over `R`, then `π` restricted to the corresponding principal
open `V ⊆ U ⊆ 𝒳` is syntomic of relative dimension `d`. -/
public theorem syntomicOfRelativeDimension_open_of_away
    (d : ℕ) {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {𝒳 : Scheme.{u}} {π : 𝒳 ⟶ Spec (.of R)} {U : 𝒳.Opens}
    (eU : U.toScheme ≅ Spec (.of B))
    (heU_over : eU.inv ≫ U.ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (g : B) (hstd_g : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d R
      (Localization.Away g)) :
    SyntomicOfRelativeDimension d
      ((U.ι ''ᵁ (eU.hom ⁻¹ᵁ PrimeSpectrum.basicOpen g)).ι ≫ π) := by
  let W_B : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen g
  let V : 𝒳.Opens := U.ι ''ᵁ (eU.hom ⁻¹ᵁ W_B)
  have hWB_syn : SyntomicOfRelativeDimension d
      (W_B.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    let hiso_g : W_B.toScheme ≅ Spec (.of (Localization.Away g)) :=
      basicOpenIsoSpecAway (R := CommRingCat.of B) g
    have hcomp_g : W_B.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
        hiso_g.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of B) g, Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq R B (Localization.Away g)]
    rw [hcomp_g]
    have hsyn_loc : SyntomicOfRelativeDimension d
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @SyntomicOfRelativeDimension d),
        CommRingCat.hom_ofHom]
      exact RingHom.locally_of (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso d) _
        (TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr hstd_g)
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension d)
      hiso_g.hom _).mpr hsyn_loc
  have hrange : Set.range V.ι = Set.range (W_B.ι ≫ eU.inv ≫ U.ι) := by
    ext y
    simp only [Scheme.Opens.range_ι, SetLike.mem_coe, Set.mem_range, Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : eU.hom u ∈ W_B := hu
      refine ⟨⟨eU.hom u, hu'⟩, ?_⟩
      change U.ι (eU.inv (eU.hom u)) = U.ι u
      have hinv : eU.inv (eU.hom u) = u := by
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      rw [hinv]
    · rintro ⟨w, rfl⟩
      refine ⟨eU.inv w.1, ?_, rfl⟩
      change eU.hom (eU.inv w.1) ∈ W_B
      have hinv : eU.hom (eU.inv w.1) = w.1 := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      rw [hinv]
      exact w.2
  let eV : V.toScheme ≅ W_B.toScheme :=
    IsOpenImmersion.isoOfRangeEq V.ι (W_B.ι ≫ eU.inv ≫ U.ι) hrange
  have heV_comp : V.ι ≫ π =
      eV.hom ≫ W_B.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← heU_over]
    have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac V.ι (W_B.ι ≫ eU.inv ≫ U.ι) hrange
    simpa only [Category.assoc] using congrArg (· ≫ π) hfac.symm
  rw [heV_comp]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension d)
    eV.hom _).mpr hWB_syn

/-- **Proper propagation of syntomicity over a dimension-one local domain (affine-cover form)**:
let `R` be a local integral domain of Krull dimension at most `1` and `π : 𝒳 ⟶ Spec R` a proper,
flat morphism locally of finite presentation whose special fiber is syntomic of relative dimension
`d`. If the special fiber of `𝒳` is covered by affine open charts `U i ≅ Spec (B i)` over `Spec R`
whose generic fibers `(⊥ : Ideal R).Fiber (B i)` have Krull dimension `≤ d`, then `π` is syntomic
of relative dimension `d`. -/
public theorem syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineCover
    (d : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec (.of R))
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π]
    (hsyn₀ : SyntomicOfRelativeDimension d (specialFiber R π).hom)
    {ι : Type*} (U : ι → 𝒳.Opens) (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (eU : ∀ i, (U i).toScheme ≅ Spec (.of (B i)))
    (heU_over : ∀ i, (eU i).inv ≫ (U i).ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R (B i))))
    (hcov : ∀ x : 𝒳, π x = ⟨IsLocalRing.maximalIdeal R, inferInstance⟩ → ∃ i, x ∈ U i)
    (hgen : ∀ i, ringKrullDim ((⊥ : Ideal R).Fiber (B i)) ≤ d) :
    SyntomicOfRelativeDimension d π := by
  classical
  let p₀ : Ideal R := IsLocalRing.maximalIdeal R
  let eκ₀ : IsLocalRing.ResidueField R ≃+* p₀.ResidueField :=
    RingEquiv.ofBijective (algebraMap (R ⧸ p₀) p₀.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField p₀)
  -- Open locus `W_syn ⊆ 𝒳` where `π` is syntomic of relative dimension `d`.
  let ι_syn := {V : 𝒳.Opens // SyntomicOfRelativeDimension d (V.ι ≫ π)}
  let W_syn : 𝒳.Opens := ⨆ V : ι_syn, V.1
  have hW_syn : SyntomicOfRelativeDimension d (W_syn.ι ≫ π) := by
    let 𝒰 : W_syn.toScheme.OpenCover :=
      Scheme.Cover.mkOfCovers ι_syn (fun V : ι_syn => V.1.toScheme)
        (fun V => 𝒳.homOfLE (le_iSup (fun V : ι_syn => V.1) V))
        (fun x => by
          have hx : x.1 ∈ W_syn := x.2
          rw [TopologicalSpace.Opens.mem_iSup] at hx
          obtain ⟨V, hV⟩ := hx
          refine ⟨V, ⟨x.1, hV⟩, Subtype.ext ?_⟩
          have hcomp := congrArg (fun f => f ⟨x.1, hV⟩)
            (Scheme.homOfLE_ι (X := 𝒳) (le_iSup (fun V : ι_syn => V.1) V))
          exact hcomp)
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SyntomicOfRelativeDimension d) 𝒰]
    intro V
    change SyntomicOfRelativeDimension d
      ((𝒳.homOfLE (le_iSup (fun V : ι_syn => V.1) V) ≫ W_syn.ι) ≫ π)
    rw [Scheme.homOfLE_ι]
    exact V.2
  -- Every point `x ∈ 𝒳` over the closed point `p₀` belongs to `W_syn`.
  have hmem_of_over : ∀ x : 𝒳, π x = ⟨p₀, inferInstance⟩ → x ∈ W_syn := by
    intro x hπx
    obtain ⟨i, hxU⟩ := hcov x hπx
    let Bᵢ := B i
    let Uᵢ := U i
    let eᵢ := eU i
    let heᵢ := heU_over i
    have hflat_B : Module.Flat R Bᵢ := by
      have hfl : Flat (Spec.map (CommRingCat.ofHom (algebraMap R Bᵢ))) := by
        rw [← heᵢ]; infer_instance
      rwa [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff] at hfl
    have hfp_B : Algebra.FinitePresentation R Bᵢ := by
      have hfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R Bᵢ))) := by
        rw [← heᵢ]; infer_instance
      rwa [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation),
        CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap] at hfp
    have hspec_B : RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension d)
        (algebraMap p₀.ResidueField (p₀.Fiber Bᵢ)) := by
      have hpb_spec : IsPullback (specialFiberι R π) (specialFiber R π).hom
          π (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))) :=
        isPullback_specialFiber R π
      let f_fib : Spec (.of (p₀.Fiber Bᵢ)) ⟶ Spec (.of Bᵢ) :=
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : Bᵢ →ₐ[R] p₀.Fiber Bᵢ).toRingHom)
      let g_fib : Spec (.of (p₀.Fiber Bᵢ)) ⟶ Spec (.of p₀.ResidueField) :=
        Spec.map (CommRingCat.ofHom (algebraMap p₀.ResidueField (p₀.Fiber Bᵢ)))
      let e_pb : pullback (Spec.map (CommRingCat.ofHom (algebraMap R p₀.ResidueField)))
          (Spec.map (CommRingCat.ofHom (algebraMap R Bᵢ))) ≅ Spec (.of (p₀.Fiber Bᵢ)) :=
        pullbackSpecIso R p₀.ResidueField Bᵢ
      have hpb_fib : IsPullback f_fib g_fib
          (Spec.map (CommRingCat.ofHom (algebraMap R Bᵢ)))
          (Spec.map (CommRingCat.ofHom (algebraMap R p₀.ResidueField))) := by
        refine ((IsPullback.of_hasPullback
          (Spec.map (CommRingCat.ofHom (algebraMap R p₀.ResidueField)))
          (Spec.map (CommRingCat.ofHom (algebraMap R Bᵢ)))).flip).of_iso
          e_pb (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp [f_fib, e_pb]; rw [Category.comp_id, pullbackSpecIso_hom_snd])
          (by dsimp [g_fib, e_pb]; rw [Category.comp_id, pullbackSpecIso_hom_fst])
          (by simp) (by simp)
      have hcomm_res : Spec.map (CommRingCat.ofHom eκ₀.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) =
          Spec.map (CommRingCat.ofHom (algebraMap R p₀.ResidueField)) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      have htop_comm : (f_fib ≫ eᵢ.inv ≫ Uᵢ.ι) ≫ π =
          (g_fib ≫ Spec.map (CommRingCat.ofHom eκ₀.toRingHom)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) := by
        rw [Category.assoc, Category.assoc, heᵢ, Category.assoc g_fib, hcomm_res]
        exact hpb_fib.w
      let φ : Spec (.of (p₀.Fiber Bᵢ)) ⟶ (specialFiber R π).left :=
        hpb_spec.lift (f_fib ≫ eᵢ.inv ≫ Uᵢ.ι)
          (g_fib ≫ Spec.map (CommRingCat.ofHom eκ₀.toRingHom)) htop_comm
      have hφ_fst : φ ≫ specialFiberι R π = f_fib ≫ eᵢ.inv ≫ Uᵢ.ι :=
        hpb_spec.lift_fst _ _ _
      have hφ_snd : φ ≫ (specialFiber R π).hom =
          g_fib ≫ Spec.map (CommRingCat.ofHom eκ₀.toRingHom) :=
        hpb_spec.lift_snd _ _ _
      have hpb_left : IsPullback φ (f_fib ≫ eᵢ.inv) (specialFiberι R π) Uᵢ.ι := by
        have hpb_big : IsPullback (g_fib ≫ Spec.map (CommRingCat.ofHom eκ₀.toRingHom))
            (f_fib ≫ eᵢ.inv)
            (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))
            (Uᵢ.ι ≫ π) := by
          let eSpec : Spec (.of p₀.ResidueField) ≅ Spec (.of (IsLocalRing.ResidueField R)) :=
            Scheme.Spec.mapIso eκ₀.toCommRingCatIso.op
          refine hpb_fib.flip.of_iso (Iso.refl _) eSpec eᵢ.symm (Iso.refl _)
            (by simp; rfl) (by simp)
            (by rw [Iso.refl_hom, Category.comp_id]; exact hcomm_res.symm) ?_
          rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          exact heᵢ.symm
        refine IsPullback.of_right ?_ (by rw [hφ_fst, Category.assoc]) hpb_spec.flip
        rw [hφ_snd]
        exact hpb_big
      have _ : IsOpenImmersion φ :=
        MorphismProperty.of_isPullback hpb_left.flip inferInstance
      have hsyn_φ : SyntomicOfRelativeDimension d
          (g_fib ≫ Spec.map (CommRingCat.ofHom eκ₀.toRingHom)) := by
        rw [← hφ_snd]
        exact IsZariskiLocalAtSource.comp hsyn₀ φ
      have _ : IsIso (Spec.map (CommRingCat.ofHom eκ₀.toRingHom)) :=
        (Scheme.Spec.mapIso eκ₀.toCommRingCatIso.op).isIso_hom
      have hsyn_g : SyntomicOfRelativeDimension d g_fib :=
        (MorphismProperty.cancel_right_of_respectsIso (P := @SyntomicOfRelativeDimension d)
          _ (Spec.map (CommRingCat.ofHom eκ₀.toRingHom))).mp hsyn_φ
      rwa [HasRingHomProperty.Spec_iff (P := @SyntomicOfRelativeDimension d),
        CommRingCat.hom_ofHom] at hsyn_g
    let xU : Uᵢ.toScheme := ⟨x, hxU⟩
    let q_pt : Spec (.of Bᵢ) := eᵢ.hom xU
    let q : Ideal Bᵢ := q_pt.asIdeal
    have _ : q.IsPrime := q_pt.isPrime
    have hq_over : q.LiesOver p₀ := by
      refine ⟨?_⟩
      have hSpec_eq : (Spec.map (CommRingCat.ofHom (algebraMap R Bᵢ))) q_pt = π x := by
        rw [← heᵢ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        have hinv : eᵢ.inv q_pt = xU := by
          dsimp only [q_pt]
          rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
        rw [hinv]; rfl
      exact (congrArg PrimeSpectrum.asIdeal (hSpec_eq.trans hπx)).symm
    obtain ⟨g, hgq, hstd_g⟩ :=
      exists_notMem_isStandardSyntomicOfRelativeDimension_of_krullDimLE_one d
        hspec_B (hgen i) q
    let V : 𝒳.Opens := Uᵢ.ι ''ᵁ (eᵢ.hom ⁻¹ᵁ PrimeSpectrum.basicOpen g)
    have hxV : x ∈ V := ⟨xU, hgq, rfl⟩
    have hV_syn : SyntomicOfRelativeDimension d (V.ι ≫ π) :=
      syntomicOfRelativeDimension_open_of_away d eᵢ heᵢ g hstd_g
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV_syn⟩, hxV⟩
  -- Upgrade `W_syn = ⊤` using properness of `π` and the unique closed point `p₀ ∈ Spec R`.
  have hW_top : W_syn = ⊤ := by
    let Z : Set 𝒳 := (W_syn : Set 𝒳)ᶜ
    have hπZ_cl : IsClosed (π '' Z) := π.isClosedMap Z W_syn.isOpen.isClosed_compl
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (π '' Z)).mp hπZ_cl
    apply le_antisymm le_top
    intro x _
    by_contra hx
    have hmem : π x ∈ PrimeSpectrum.zeroLocus (I : Set R) := by
      rw [← hI]; exact ⟨x, hx, rfl⟩
    have hp₀_mem : (⟨p₀, inferInstance⟩ : PrimeSpectrum R) ∈
        PrimeSpectrum.zeroLocus (I : Set R) :=
      (PrimeSpectrum.mem_zeroLocus _ _).mpr
        (((PrimeSpectrum.mem_zeroLocus _ _).mp hmem).trans
          (IsLocalRing.le_maximalIdeal (π x).isPrime.ne_top))
    rw [← hI] at hp₀_mem
    obtain ⟨x₀, hx₀Z, hπx₀⟩ := hp₀_mem
    exact hx₀Z (hmem_of_over x₀ hπx₀)
  have _ : IsIso W_syn.ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top W_syn.ι
      (by rw [Scheme.Opens.opensRange_ι, hW_top])
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension d)
    W_syn.ι π).mp hW_syn

/-- Discrete-valuation-ring specialization of
`syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineCover`. -/
public theorem syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_isDiscreteValuationRing
    (d : ℕ) {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec (.of R))
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π]
    (hsyn₀ : SyntomicOfRelativeDimension d (specialFiber R π).hom)
    {ι : Type*} (U : ι → 𝒳.Opens) (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (eU : ∀ i, (U i).toScheme ≅ Spec (.of (B i)))
    (heU_over : ∀ i, (eU i).inv ≫ (U i).ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R (B i))))
    (hcov : ∀ x : 𝒳, π x = ⟨IsLocalRing.maximalIdeal R, inferInstance⟩ → ∃ i, x ∈ U i)
    (hgen : ∀ i, ringKrullDim ((⊥ : Ideal R).Fiber (B i)) ≤ d) :
    SyntomicOfRelativeDimension d π :=
  syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineCover
    d π hsyn₀ U B eU heU_over hcov hgen

/-- **Proper propagation of syntomicity over a dimension-one local domain (chart-free form)**:
if `π : 𝒳 ⟶ Spec R` is proper, flat, and locally of finite presentation over a local domain `R`
of Krull dimension `≤ 1` with special fiber syntomic of relative dimension `d`, and every affine
open `U ⊆ 𝒳` has generic fiber `(⊥ : Ideal R).Fiber Γ(𝒳, U)` of Krull dimension `≤ d`, then `π`
is syntomic of relative dimension `d`. -/
public theorem syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineOpen
    (d : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec (.of R))
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π]
    (hsyn₀ : SyntomicOfRelativeDimension d (specialFiber R π).hom)
    (hgen : ∀ (U : 𝒳.Opens) (hU : IsAffineOpen U),
      let _ : Algebra R Γ(𝒳, U) :=
        (Spec.preimage (hU.fromSpec ≫ π)).hom.toAlgebra
      ringKrullDim ((⊥ : Ideal R).Fiber Γ(𝒳, U)) ≤ d) :
    SyntomicOfRelativeDimension d π := by
  let ι := {U : 𝒳.Opens // IsAffineOpen U}
  let instAlg (i : ι) : Algebra R Γ(𝒳, i.1) :=
    (Spec.preimage (i.2.fromSpec ≫ π)).hom.toAlgebra
  refine syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_affineCover
    d π hsyn₀ (fun i : ι => i.1) (fun i : ι => Γ(𝒳, i.1))
    (fun i : ι => i.2.isoSpec) (fun i : ι => ?_) (fun x _ => ?_) (fun i : ι => hgen i.1 i.2)
  · rw [i.2.isoSpec_inv_ι_assoc]
    change i.2.fromSpec ≫ π =
      Spec.map (CommRingCat.ofHom ((Spec.preimage (i.2.fromSpec ≫ π)).hom))
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩

end PaperLib.AlgebraicGeometry.Morphisms
