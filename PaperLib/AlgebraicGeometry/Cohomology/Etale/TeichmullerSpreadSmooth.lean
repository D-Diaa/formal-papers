/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerBaseLift

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Locus
import PaperLib.RingTheory.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Smooth.Jacobian

/-!
# Spreading-Out of Fiber Smoothness and Relative Dimension over Principal Localizations

Establishes faithfully flat field descent of `SmoothOfRelativeDimension d`, spreading-out of fiber
smoothness and fixed relative dimension from a closed fiber over `p : PrimeSpectrum R` (or over any
field `k` via `φ : R →+* k`, including `k_A = IsLocalRing.ResidueField A`) to a principal
localization `Spec (Localization.Away g)` (`g ∉ p`), both under proper flat locally finitely
presented hypotheses (EGA IV₃, Thm. 12.2.4) and via nonvanishing Jacobian minors of
`PreSubmersivePresentation` without prior flatness, together with the combined Teichmüller
base-lift spreading-out theorem and drop-one sharpness counterexamples for properness and flatness,
all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* A. Grothendieck and J. Dieudonné, *EGA IV₃*, Publ. Math. IHÉS **28** (1966), §§11–12.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 3, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Series **33**, Princeton Univ. Press, 1980.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite Polynomial
open PaperLib
open _root_.AlgebraicGeometry
open scoped Polynomial TensorProduct BigOperators

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

/-! ## Section 1: Field Descent and Open-Cover Proper Spreading-Out -/

section SpreadingOutSmooth

/-- Any morphism property characterized by a local ring-homomorphism property respects
isomorphisms. -/
private lemma respectsIso_of_hasRingHomProperty (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] : P.RespectsIso := by
  have : HasAffineProperty P (sourceAffineLocally Q) := HasRingHomProperty.HasAffineProperty P
  infer_instance

/-- Uniqueness of smooth relative dimension on a nonempty scheme over a field. -/
private lemma smoothOfRelativeDimension_eq_of_nonempty {K : Type u} [Field K]
    {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Spec (.of K)) {m d : ℕ}
    [SmoothOfRelativeDimension m f] [SmoothOfRelativeDimension d f] : m = d := by
  have hm := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (n := m) f
  have hd := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (n := d) f
  exact_mod_cast hm.symm.trans hd

/-- Faithfully flat descent of `SmoothOfRelativeDimension d` along any field homomorphism
`φ : K →+* L`. -/
theorem smoothOfRelativeDimension_of_baseChange_field {K L : Type u} [Field K] [Field L]
    (φ : K →+* L) {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (d : ℕ)
    [SmoothOfRelativeDimension d (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))] :
    SmoothOfRelativeDimension d f := by
  let g : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom φ)
  have hsm_pb : Smooth (pullback.snd f g) := SmoothOfRelativeDimension.smooth d _
  have : Surjective g :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have hflat : Flat g := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField K) φ
  have hqc : QuasiCompact g := inferInstance
  have hsm : Smooth f :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨inferInstance, hflat⟩, hqc⟩ hsm_pb
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hst⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).mp hsm x
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim (f x) z ▸ e hxV
  let : Algebra Γ(Spec (.of K), ⊤) Γ(X, V) := (f.appLE ⊤ V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hst
  have hm : (f.appLE ⊤ V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    ⟨_, _, _, ‹_›, P, rfl⟩
  have : SmoothOfRelativeDimension P.dimension (hV.fromSpec ≫ f) := by
    have hfac : hV.fromSpec ≫ f = Spec.map (f.appLE ⊤ V e) ≫ hU.fromSpec :=
      (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e).symm
    rw [hfac]
    have : SmoothOfRelativeDimension P.dimension (Spec.map (f.appLE ⊤ V e)) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension P.dimension)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
    have : SmoothOfRelativeDimension 0 hU.fromSpec := inferInstance
    simpa using smoothOfRelativeDimension_comp P.dimension 0 (Spec.map (f.appLE ⊤ V e)) hU.fromSpec
  have : SmoothOfRelativeDimension P.dimension (pullback.snd (hV.fromSpec ≫ f) g) := inferInstance
  have : SmoothOfRelativeDimension d (pullback.snd (hV.fromSpec ≫ f) g) := by
    let e_pb := pullbackRightPullbackFstIso f g hV.fromSpec
    have hcomp : (e_pb.inv ≫ pullback.snd hV.fromSpec (pullback.fst f g)) ≫ pullback.snd f g =
        pullback.snd (hV.fromSpec ≫ f) g := by
      rw [Category.assoc]
      exact pullbackRightPullbackFstIso_inv_snd_snd f g hV.fromSpec
    rw [← hcomp]
    have : IsOpenImmersion (pullback.snd hV.fromSpec (pullback.fst f g)) := inferInstance
    have : SmoothOfRelativeDimension 0 (e_pb.inv ≫ pullback.snd hV.fromSpec (pullback.fst f g)) :=
      inferInstance
    simpa using smoothOfRelativeDimension_comp 0 d
      (e_pb.inv ≫ pullback.snd hV.fromSpec (pullback.fst f g)) (pullback.snd f g)
  have : Nonempty ↥(pullback (hV.fromSpec ≫ f) g) := by
    have hsurj_fst : Surjective (pullback.fst (hV.fromSpec ≫ f) g) := inferInstance
    obtain ⟨z, _⟩ := hsurj_fst.1 (hV.primeIdealOf ⟨x, hxV⟩)
    exact ⟨z⟩
  have hmd : P.dimension = d :=
    smoothOfRelativeDimension_eq_of_nonempty (pullback.snd (hV.fromSpec ≫ f) g)
  exact ⟨⊤, hU, V, hV, hxV, e, hmd ▸ hm⟩

/-- Helper: given an open `W : X.Opens` containing the fiber `f ⁻¹' {p}` of a proper morphism
`f : X ⟶ Spec (.of R)`, there exists `g : R` with `g ∉ p.asIdeal` such that
`f ⁻¹' PrimeSpectrum.basicOpen g ⊆ W`. -/
private lemma exists_basicOpen_preimage_subset_of_isProper {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] (p : PrimeSpectrum R)
    (W : X.Opens) (hW : f ⁻¹' {p} ⊆ (W : Set X)) :
    ∃ g : R, g ∉ p.asIdeal ∧ f ⁻¹' (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ W := by
  have hclosed : IsClosed (f '' (W : Set X)ᶜ) := f.isClosedMap _ W.isOpen.isClosed_compl
  have hp_mem : p ∈ (f '' (W : Set X)ᶜ)ᶜ := by
    rintro ⟨x, hxW, hfx⟩
    exact hxW (hW hfx)
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hpg, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp_mem hclosed.isOpen_compl
  refine ⟨g, hpg, fun x hx ↦ ?_⟩
  by_contra hxW
  exact hsub hx ⟨x, hxW, rfl⟩

/-- Proper spreading-out from a local standard-smooth cover of the fiber: if `f : X ⟶ Spec R` is
proper and every point of `f ⁻¹' {p}` has a standard smooth affine chart of relative dimension `d`,
then `X ×_{Spec R} Spec (R[1/g]) ⟶ Spec (R[1/g])` is `SmoothOfRelativeDimension d` for some
`g ∉ p`. -/
theorem exists_away_smoothOfRelativeDimension_of_open_cover {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] (p : PrimeSpectrum R) (d : ℕ)
    (hcover : ∀ x : X, f x = p →
      ∃ (U : (Spec (.of R)).Opens) (_ : IsAffineOpen U) (V : X.Opens) (_ : IsAffineOpen V)
        (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ U),
        (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d) :
    ∃ g : R, g ∉ p.asIdeal ∧
      SmoothOfRelativeDimension d
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  let S : Set X := {x : X | ∃ (U : (Spec (.of R)).Opens) (_ : IsAffineOpen U) (V : X.Opens)
    (_ : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ U),
    (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, hU, V, hV, hxV, e, hst⟩
    exact ⟨V, fun y hy ↦ ⟨U, hU, V, hV, hy, e, hst⟩, V.isOpen, hxV⟩
  let W : X.Opens := ⟨S, hS_open⟩
  have hW_fib : f ⁻¹' {p} ⊆ (W : Set X) := fun x hx ↦ hcover x hx
  obtain ⟨g, hgp, hpre⟩ := exists_basicOpen_preimage_subset_of_isProper f p W hW_fib
  refine ⟨g, hgp, ?_⟩
  let j : Spec (.of (Localization.Away g)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))
  have hW_sm : SmoothOfRelativeDimension d (W.ι ≫ f) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hU, V, hV, hxV, e, hst⟩ := x.2
    have hVW : V ≤ W := fun y hy ↦ ⟨U, hU, V, hV, hy, e, hst⟩
    let V' : W.toScheme.Opens := W.ι ⁻¹ᵁ V
    have hV'_img : W.ι ''ᵁ V' = V := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨⟨y, hVW hy⟩, hy, rfl⟩
    have hV'_aff : IsAffineOpen V' :=
      W.ι.isAffineOpen_iff_of_isOpenImmersion.mp (hV'_img.symm ▸ hV)
    have hxV' : x ∈ V' := hxV
    have e' : V' ≤ (W.ι ≫ f) ⁻¹ᵁ U := fun z hz ↦ e hz
    refine ⟨U, hU, V', hV'_aff, hxV', e', ?_⟩
    have heq : (W.ι ≫ f).appLE U V' e' = f.appLE U V e ≫ W.ι.appLE V V' le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have hcomp_iso : W.ι.appLE V V' le_rfl =
        X.presheaf.map (eqToHom hV'_img).op ≫ (W.ι.appIso V').hom := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    have : IsIso (W.ι.appLE V V' le_rfl) := by rw [hcomp_iso]; infer_instance
    rw [heq, CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).left _
      (asIso (W.ι.appLE V V' le_rfl)).commRingCatIsoToRingEquiv hst
  have hrange_j : Set.range j = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  have hlands : ∀ z : ↥(pullback f j), pullback.fst f j z ∈ W := fun z ↦ by
    apply hpre
    rw [← hrange_j]
    have hcond : f (pullback.fst f j z) = j (pullback.snd f j z) := by
      have := congrArg (fun φ : pullback f j ⟶ Spec (.of R) ↦ φ z) pullback.condition
      simpa using this
    exact ⟨pullback.snd f j z, hcond.symm⟩
  let u : pullback f j ⟶ W.toScheme := IsOpenImmersion.lift W.ι (pullback.fst f j)
    (by rintro _ ⟨z, rfl⟩; exact ⟨⟨pullback.fst f j z, hlands z⟩, rfl⟩)
  have hu_w : u ≫ W.ι = pullback.fst f j := IsOpenImmersion.lift_fac _ _ _
  have hcomm : u ≫ (W.ι ≫ f) = pullback.snd f j ≫ j := by
    rw [← Category.assoc, hu_w, pullback.condition]
  have hpb : IsPullback u (pullback.snd f j) (W.ι ≫ f) j := by
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
      (fun s ↦ pullback.lift (s.fst ≫ W.ι) s.snd (by simpa [Category.assoc] using s.condition))
      (fun s ↦ by rw [← cancel_mono W.ι, Category.assoc, hu_w, pullback.lift_fst])
      (fun s ↦ by simp) (fun s m hm1 hm2 ↦ ?_)⟩⟩
    apply pullback.hom_ext
    · rw [← hu_w, ← Category.assoc, hm1]
      symm
      rw [hu_w, pullback.lift_fst]
    · rw [hm2, pullback.lift_snd]
  exact MorphismProperty.of_isPullback hpb hW_sm

/-- Helper: if `f : X ⟶ Spec R` is flat and locally of finite presentation with smooth fiber at
`p`, then every point of `f ⁻¹' {p}` lies in `f.smoothLocus`. -/
private lemma fiber_subset_smoothLocus_of_flat {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [Flat f] [LocallyOfFinitePresentation f]
    (p : PrimeSpectrum R) [Smooth (f.fiberToSpecResidueField p)] :
    f ⁻¹' {p} ⊆ (f.smoothLocus : Set X) := fun x hfx ↦ by
  obtain ⟨U, hU, hxU⟩ : ∃ (U : X.Opens) (_ : IsAffineOpen U), x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  rw [SetLike.mem_coe, f.mem_smoothLocus_iff_isSmoothAt (U := ⟨U, hU⟩) hxU]
  let φ := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom
  let : Algebra R Γ(X, U) := φ.toAlgebra
  have : Algebra.FinitePresentation R Γ(X, U) := by
    have hfp := f.finitePresentation_appLE (isAffineOpen_top _) hU le_top
    have hcomp : φ.FinitePresentation :=
      RingHom.finitePresentation_respectsIso.2 _
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv hfp
    exact RingHom.finitePresentation_algebraMap.mp hcomp
  have : Module.Flat R Γ(X, U) := by
    have hfl := f.flat_appLE (isAffineOpen_top _) hU le_top
    have hcomp : φ.Flat :=
      RingHom.Flat.respectsIso.2 _ (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv hfl
    exact RingHom.flat_algebraMap_iff.mp hcomp
  have hfac : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let q : Spec Γ(X, U) := hU.primeIdealOf ⟨x, hxU⟩
  have : q.asIdeal.LiesOver p.asIdeal := by
    refine ⟨?_⟩
    have h1 : (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) q = p := by
      rw [← hfac, Scheme.Hom.comp_apply, hU.fromSpec_primeIdealOf ⟨x, hxU⟩]
      exact hfx
    exact (congrArg PrimeSpectrum.asIdeal h1).symm
  have hfib_sm : Smooth ((hU.fromSpec ≫ f).fiberToSpecResidueField p) := by
    have hsm_f : Smooth (pullback.snd f ((Spec (.of R)).fromSpecResidueField p)) :=
      inferInstanceAs <| Smooth (f.fiberToSpecResidueField p)
    dsimp only [Scheme.Hom.fiberToSpecResidueField]
    rw [← pullbackRightPullbackFstIso_inv_snd_snd]
    have hsm_U : Smooth hU.fromSpec := inferInstance
    have hsm_pb : Smooth (pullback.snd hU.fromSpec
        (pullback.fst f ((Spec (.of R)).fromSpecResidueField p))) :=
      smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) hsm_U
    have hsm_inv : Smooth (pullbackRightPullbackFstIso f
        ((Spec (.of R)).fromSpecResidueField p) hU.fromSpec).inv :=
      SmoothOfRelativeDimension.smooth 0 _
    exact MorphismProperty.comp_mem @Smooth _ _ hsm_inv
      (MorphismProperty.comp_mem @Smooth _ _ hsm_pb hsm_f)
  have : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber Γ(X, U)) := by
    rw [hfac] at hfib_sm
    have : MorphismProperty.RespectsIso @Smooth := respectsIso_of_hasRingHomProperty @Smooth
    have hsm_alg : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber Γ(X, U))))) :=
      (MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
        (Spec.fiberToSpecResidueFieldIso R Γ(X, U) p)).mp hfib_sm
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm_alg
    exact RingHom.formallySmooth_algebraMap.mp hsm_alg.formallySmooth
  exact Algebra.IsSmoothAt.of_formallySmooth_fiber p.asIdeal q.asIdeal

/-- Proper flat spreading-out of `Smooth`: if `f : X ⟶ Spec R` is proper, flat, and locally of
finite presentation with smooth fiber at `p`, then `X ×_{Spec R} Spec (R[1/g]) ⟶ Spec (R[1/g])`
is `Smooth` for some `g ∉ p`. -/
theorem exists_away_smooth_of_proper_flat_fiber {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (p : PrimeSpectrum R) [Smooth (f.fiberToSpecResidueField p)] :
    ∃ g : R, g ∉ p.asIdeal ∧
      Smooth (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  have hW_fib := fiber_subset_smoothLocus_of_flat f p
  obtain ⟨g, hgp, hpre⟩ := exists_basicOpen_preimage_subset_of_isProper f p f.smoothLocus hW_fib
  refine ⟨g, hgp, ?_⟩
  let j : Spec (.of (Localization.Away g)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))
  have hrange_j : Set.range j = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine eq_top_iff.mpr fun z _ ↦ ?_
  apply Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd f j
  apply hpre
  rw [← hrange_j]
  have hcond : f (pullback.fst f j z) = j (pullback.snd f j z) := by
    have := congrArg (fun φ : pullback f j ⟶ Spec (.of R) ↦ φ z) pullback.condition
    simpa using this
  exact ⟨pullback.snd f j z, hcond.symm⟩

/-- Proper flat spreading-out of `SmoothOfRelativeDimension d` from the residue-field fiber at
`p`. -/
theorem exists_away_smoothOfRelativeDimension_of_proper_flat_fiber {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (p : PrimeSpectrum R) (d : ℕ) [SmoothOfRelativeDimension d (f.fiberToSpecResidueField p)] :
    ∃ g : R, g ∉ p.asIdeal ∧
      SmoothOfRelativeDimension d
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  have : Smooth (f.fiberToSpecResidueField p) := SmoothOfRelativeDimension.smooth d _
  have hW_fib := fiber_subset_smoothLocus_of_flat f p
  refine exists_away_smoothOfRelativeDimension_of_open_cover f p d fun x hfx ↦ ?_
  have hx_sm : x ∈ f.smoothLocus := hW_fib hfx
  have hsm_loc : Smooth (f.smoothLocus.ι ≫ f) := f.smooth_smoothLocus_ι_comp
  obtain ⟨U, hU, V', hV', hxV', e', hst⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth (f.smoothLocus.ι ≫ f)).mp hsm_loc ⟨x, hx_sm⟩
  let V : X.Opens := f.smoothLocus.ι ''ᵁ V'
  have hV : IsAffineOpen V := hV'.image_of_isOpenImmersion f.smoothLocus.ι
  have hxV : x ∈ V := ⟨⟨x, hx_sm⟩, hxV', rfl⟩
  have e : V ≤ f ⁻¹ᵁ U := by rintro _ ⟨z, hz, rfl⟩; exact e' hz
  have hheq : (f.smoothLocus.ι ≫ f).appLE U V' e' =
      f.appLE U V e ≫ (f.smoothLocus.ι.appIso V').hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  have hst_V : (f.appLE U V e).hom.IsStandardSmooth := by
    rw [hheq] at hst
    exact (RingHom.isStandardSmooth_respectsIso).cancel_right_isIso _ _ |>.mp hst
  let : Algebra Γ(Spec (.of R), U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hst_V
  have hm : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    ⟨_, _, _, ‹_›, P, rfl⟩
  have hsm_fromSpec : SmoothOfRelativeDimension P.dimension (hV.fromSpec ≫ f) := by
    have hfac : hV.fromSpec ≫ f = Spec.map (f.appLE U V e) ≫ hU.fromSpec :=
      (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e).symm
    rw [hfac]
    have : SmoothOfRelativeDimension P.dimension (Spec.map (f.appLE U V e)) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension P.dimension)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
    have : SmoothOfRelativeDimension 0 hU.fromSpec := inferInstance
    simpa using smoothOfRelativeDimension_comp P.dimension 0 (Spec.map (f.appLE U V e)) hU.fromSpec
  have hfib_P : SmoothOfRelativeDimension P.dimension
      ((hV.fromSpec ≫ f).fiberToSpecResidueField p) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange P.dimension).of_isPullback
      (IsPullback.of_hasPullback (hV.fromSpec ≫ f) ((Spec (.of R)).fromSpecResidueField p))
      hsm_fromSpec
  have hfib_d : SmoothOfRelativeDimension d ((hV.fromSpec ≫ f).fiberToSpecResidueField p) := by
    have : SmoothOfRelativeDimension d
        (pullback.snd f ((Spec (.of R)).fromSpecResidueField p)) :=
      inferInstanceAs <| SmoothOfRelativeDimension d (f.fiberToSpecResidueField p)
    dsimp only [Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber]
    rw [← pullbackRightPullbackFstIso_inv_snd_snd, ← Category.assoc]
    have : SmoothOfRelativeDimension 0
        ((pullbackRightPullbackFstIso f ((Spec (.of R)).fromSpecResidueField p) hV.fromSpec).inv ≫
          pullback.snd hV.fromSpec (pullback.fst f ((Spec (.of R)).fromSpecResidueField p))) :=
      inferInstance
    simpa using smoothOfRelativeDimension_comp 0 d
      ((pullbackRightPullbackFstIso f ((Spec (.of R)).fromSpecResidueField p) hV.fromSpec).inv ≫
        pullback.snd hV.fromSpec (pullback.fst f ((Spec (.of R)).fromSpecResidueField p)))
      (pullback.snd f ((Spec (.of R)).fromSpecResidueField p))
  have : Nonempty ((hV.fromSpec ≫ f).fiber p) := by
    let q : Spec Γ(X, V) := hV.primeIdealOf ⟨x, hxV⟩
    have h1 : (hV.fromSpec ≫ f) q = p := by
      rw [Scheme.Hom.comp_apply, hV.fromSpec_primeIdealOf ⟨x, hxV⟩]; exact hfx
    exact ⟨(Scheme.Hom.fiberHomeo _ _).symm ⟨q, h1⟩⟩
  have hmd : P.dimension = d := by
    let y : Spec (.of R) := p
    exact @smoothOfRelativeDimension_eq_of_nonempty ((Spec (.of R)).residueField y) inferInstance
      ((hV.fromSpec ≫ f).fiber y) inferInstance ((hV.fromSpec ≫ f).fiberToSpecResidueField y)
      P.dimension d hfib_P hfib_d
  exact ⟨U, hU, V, hV, hxV, e, hmd ▸ hm⟩

/-- Proper flat spreading-out of `SmoothOfRelativeDimension d` from a fiber over ANY field `k`
with ring homomorphism `φ : R →+* k` (such as `R →+* k_A`). -/
theorem exists_away_smoothOfRelativeDimension_of_field_fiber {R k : Type u} [CommRing R] [Field k]
    (φ : R →+* k) {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] (d : ℕ)
    [SmoothOfRelativeDimension d (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))] :
    ∃ g : R, φ g ≠ 0 ∧
      SmoothOfRelativeDimension d
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  let p : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let ψ₀ : p.asIdeal.ResidueField →+* k :=
    Ideal.ResidueField.lift p.asIdeal φ le_rfl (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)
  let ι_res : Spec (.of p.asIdeal.ResidueField) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  have hfac_spec : Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom ψ₀) ≫ ι_res := by
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    exact (Ideal.ResidueField.lift_algebraMap p.asIdeal φ le_rfl
      (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx) r).symm
  have hpb_sm : SmoothOfRelativeDimension d
      (pullback.snd (pullback.snd f ι_res) (Spec.map (CommRingCat.ofHom ψ₀))) := by
    have hpb0 := (IsPullback.of_hasPullback (pullback.snd f ι_res)
      (Spec.map (CommRingCat.ofHom ψ₀))).paste_horiz
      (IsPullback.of_hasPullback f ι_res)
    have hpb : IsPullback
        (pullback.fst (pullback.snd f ι_res) (Spec.map (CommRingCat.ofHom ψ₀)) ≫
          pullback.fst f ι_res)
        (pullback.snd (pullback.snd f ι_res) (Spec.map (CommRingCat.ofHom ψ₀)))
        f (Spec.map (CommRingCat.ofHom φ)) := hfac_spec.symm ▸ hpb0
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension d) :=
      respectsIso_of_hasRingHomProperty (@SmoothOfRelativeDimension d)
    let e_pb : Arrow.mk (pullback.snd (pullback.snd f ι_res)
        (Spec.map (CommRingCat.ofHom ψ₀))) ≅
        Arrow.mk (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) :=
      Arrow.isoMk' _ _ hpb.isoPullback (Iso.refl _) (by simp)
    exact (MorphismProperty.arrow_mk_iso_iff (P := @SmoothOfRelativeDimension d) e_pb).mpr
      inferInstance
  have hsm_res : SmoothOfRelativeDimension d (pullback.snd f ι_res) :=
    smoothOfRelativeDimension_of_baseChange_field ψ₀ (pullback.snd f ι_res) d
  have : SmoothOfRelativeDimension d (f.fiberToSpecResidueField p) := by
    have hres_eq : (Spec (.of R)).fromSpecResidueField p =
        Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv ≫ ι_res :=
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p).symm
    have hpb0 := (IsPullback.of_hasPullback (pullback.snd f ι_res)
      (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv)).paste_horiz
      (IsPullback.of_hasPullback f ι_res)
    have hpb : IsPullback _ (pullback.snd (pullback.snd f ι_res)
        (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv))
        f ((Spec (.of R)).fromSpecResidueField p) := hres_eq.symm ▸ hpb0
    have hsm_pb := (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
      (IsPullback.of_hasPullback (pullback.snd f ι_res)
        (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv)) hsm_res
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension d) :=
      respectsIso_of_hasRingHomProperty (@SmoothOfRelativeDimension d)
    let e_fib : Arrow.mk (pullback.snd (pullback.snd f ι_res)
        (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv)) ≅
        Arrow.mk (f.fiberToSpecResidueField p) :=
      Arrow.isoMk' _ _ hpb.isoPullback (Iso.refl _) (by
        dsimp only [Scheme.Hom.fiberToSpecResidueField, Iso.refl_hom]
        rw [Category.comp_id]
        exact hpb.isoPullback_hom_snd)
    exact (MorphismProperty.arrow_mk_iso_iff (P := @SmoothOfRelativeDimension d) e_fib).mp hsm_pb
  obtain ⟨g, hgp, hsm⟩ := exists_away_smoothOfRelativeDimension_of_proper_flat_fiber f p d
  exact ⟨g, fun h0 ↦ hgp (RingHom.mem_ker.mpr h0), hsm⟩

/-- Proper Jacobian spreading-out WITHOUT prior flatness: if `f : X ⟶ Spec R` is proper and around
every point `x` of the fiber over `p` there is an affine chart with a `d`-dimensional
`PreSubmersivePresentation` whose Jacobian minor does not vanish at `x`, then
`X ×_{Spec R} Spec (R[1/g]) ⟶ Spec (R[1/g])` is `SmoothOfRelativeDimension d` for some `g ∉ p`. -/
theorem exists_away_smoothOfRelativeDimension_of_jacobian_fiber {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] (p : PrimeSpectrum R) (d : ℕ)
    (hjac : ∀ x : X, f x = p →
      ∃ (U : (Spec (.of R)).Opens) (_ : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
        (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U) (ι σ : Type u) (_ : Finite ι) (_ : Finite σ),
        let := (f.appLE U V e).hom.toAlgebra
        ∃ P : Algebra.PreSubmersivePresentation Γ(Spec (.of R), U) Γ(X, V) ι σ,
          P.dimension = d ∧ P.jacobian ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    ∃ g : R, g ∉ p.asIdeal ∧
      SmoothOfRelativeDimension d
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  refine exists_away_smoothOfRelativeDimension_of_open_cover f p d fun x hfx ↦ ?_
  obtain ⟨U, hU, V, hV, hxV, e, ι, σ, _, _, P, hPdim, hPjac⟩ := hjac x hfx
  let : Algebra Γ(Spec (.of R), U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have hxJ : x ∈ X.basicOpen P.jacobian := by
    let q : Spec Γ(X, V) := hV.primeIdealOf ⟨x, hxV⟩
    have hq : q ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen P.jacobian := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact hPjac
    change (⟨x, hxV⟩ : V).1 ∈ X.basicOpen P.jacobian
    rw [← hV.fromSpec_primeIdealOf ⟨x, hxV⟩]
    exact hq
  have eJ : X.basicOpen P.jacobian ≤ f ⁻¹ᵁ U := (X.basicOpen_le P.jacobian).trans e
  refine ⟨U, hU, X.basicOpen P.jacobian, hV.basicOpen P.jacobian, hxJ, eJ, ?_⟩
  let : Algebra Γ(X, V) Γ(X, X.basicOpen P.jacobian) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le P.jacobian)).op).hom.toAlgebra
  let : Algebra Γ(Spec (.of R), U) Γ(X, X.basicOpen P.jacobian) :=
    (f.appLE U (X.basicOpen P.jacobian) eJ).hom.toAlgebra
  have : IsScalarTower Γ(Spec (.of R), U) Γ(X, V) Γ(X, X.basicOpen P.jacobian) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (f.appLE U (X.basicOpen P.jacobian) eJ).hom r =
        (X.presheaf.map (homOfLE _).op).hom ((f.appLE U V e).hom r)
      exact (ConcreteCategory.congr_hom
        (f.appLE_map e (homOfLE (X.basicOpen_le P.jacobian)).op) r).symm
  have : IsLocalization.Away P.jacobian Γ(X, X.basicOpen P.jacobian) :=
    hV.isLocalization_basicOpen P.jacobian
  have hst : Algebra.IsStandardSmoothOfRelativeDimension d Γ(Spec (.of R), U)
      Γ(X, X.basicOpen P.jacobian) :=
    hPdim ▸ P.isStandardSmoothOfRelativeDimension_localizationAway Γ(X, X.basicOpen P.jacobian)
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr hst


end SpreadingOutSmooth

/-! ## Section 2: Drop-One Sharpness Counterexamples for Properness and Flatness -/

section SpreadingSharpness

/-- Helper: transport a morphism property along `pullbackSymmetry` and `pullbackSpecIso`. -/
private lemma prop_spec_tensor_of_pullback_snd (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B]
    (h : P (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))) :
    P (Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] B)))) := by
  have : P.RespectsIso := respectsIso_of_hasRingHomProperty P
  let e : Arrow.mk (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] B)))) :=
    Arrow.isoMk' _ _ ((pullbackSymmetry _ _).trans (pullbackSpecIso R S B)) (Iso.refl _)
      (by simp)
  exact (MorphismProperty.arrow_mk_iso_iff P e).mp h

/-- Helper: in `(ℚ[t])[x]`, `h = (1 - t*x)^2` satisfies `h ∣ C c * q → h ∣ q` for nonzero `c`. -/
private lemma dvd_of_dvd_C_mul_one_sub_X_sq (c : Polynomial ℚ) (hc : c ≠ 0)
    (q : Polynomial (Polynomial ℚ))
    (hdvd : ((1 - Polynomial.C Polynomial.X * Polynomial.X : Polynomial (Polynomial ℚ)) ^ 2) ∣
      Polynomial.C c * q) :
    ((1 - Polynomial.C Polynomial.X * Polynomial.X : Polynomial (Polynomial ℚ)) ^ 2) ∣ q := by
  set h : Polynomial (Polynomial ℚ) := (1 - Polynomial.C Polynomial.X * Polynomial.X) ^ 2
  induction hn : c.natDegree using Nat.strong_induction_on generalizing c q with
  | ind n ih =>
    by_cases hdeg0 : c.natDegree = 0
    · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      have ha : a ≠ 0 := by simpa using hc
      obtain ⟨u, hu⟩ := hdvd
      refine ⟨Polynomial.C (Polynomial.C a⁻¹) * u, ?_⟩
      have h1 := congrArg (Polynomial.C (Polynomial.C a⁻¹) * ·) hu
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at h1
      rw [h1]; ring
    · have hnotu : ¬ IsUnit c := fun hu ↦
        hdeg0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hc
      obtain ⟨c', rfl⟩ := hπ_dvd
      have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
      have hc'_ne : c' ≠ 0 := right_ne_zero_of_mul hc
      have hπ_pos : 0 < π.natDegree := by
        by_contra h0
        have h0' : π.natDegree = 0 := by omega
        obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0'
        have ha : a ≠ 0 := by simpa using hπ_ne
        exact hπ_irr.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
      have hc'_lt : c'.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hπ_ne hc'_ne]; omega
      obtain ⟨u, hu⟩ := hdvd
      have : (Ideal.span ({π} : Set (Polynomial ℚ))).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hπ_irr
      let k := Polynomial ℚ ⧸ Ideal.span ({π} : Set (Polynomial ℚ))
      let : Field k := Ideal.Quotient.field _
      let mk : Polynomial ℚ →+* k := Ideal.Quotient.mk _
      have hh_ne : h.map mk ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : Polynomial k ↦ p.coeff 0) h0
        simp [h, Polynomial.coeff_zero_eq_eval_zero] at hc0
      have hmap_eq : h.map mk * u.map mk = 0 := by
        rw [← Polynomial.map_mul, ← hu, Polynomial.map_mul, Polynomial.map_C, map_mul]
        have hπ0 : mk π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp [hπ0]
      have hu_map : u.map mk = 0 := (mul_eq_zero.mp hmap_eq).resolve_left hh_ne
      have hu_coeff (i : ℕ) : π ∣ u.coeff i := by
        have hi := congrArg (fun p : Polynomial k ↦ p.coeff i) hu_map
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi)
      choose v hv using hu_coeff
      let u' : Polynomial (Polynomial ℚ) :=
        ∑ i ∈ u.support, Polynomial.monomial i (v i)
      have hu_eq : u = Polynomial.C π * u' := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
        rw [Polynomial.coeff_C_mul]
        have hcoeff : u'.coeff i = ∑ b ∈ u.support, (Polynomial.monomial b (v b)).coeff i := by
          rw [← Polynomial.lcoeff_apply]
          simp [u', Polynomial.lcoeff_apply]
        rw [hcoeff]
        by_cases hi : i ∈ u.support
        · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [Polynomial.coeff_monomial, hbi])
            (fun h ↦ (h hi).elim)]
          simp [Polynomial.coeff_monomial, ← hv i]
        · rw [Finset.sum_eq_zero fun b hb ↦ by
            have hne : b ≠ i := fun h ↦ hi (h ▸ hb)
            simp [Polynomial.coeff_monomial, hne], mul_zero, Polynomial.notMem_support_iff.mp hi]
      have hu' : Polynomial.C c' * q = h * u' := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hπ_ne)
        calc Polynomial.C π * (Polynomial.C c' * q)
            = Polynomial.C (π * c') * q := by rw [← mul_assoc, map_mul]
          _ = h * (Polynomial.C π * u') := by rw [← hu_eq, hu]
          _ = Polynomial.C π * (h * u') := by ring
      exact ih c'.natDegree hc'_lt c' hc'_ne q ⟨u', hu'⟩ rfl

/-- Drop-one sharpness (`IsProper f`): `Spec (ℚ[t][x] / ((1 - t*x)^2)) ⟶ Spec ℚ[t]` is flat and
locally of finite presentation with smooth (empty) fiber over `(t)`, yet for every `g ∉ (t)` its
base change to `Spec (ℚ[t][1/g])` fails to be smooth. -/
theorem sharpness_drop_isProper_spreading :
    let R := Polynomial ℚ
    let h : Polynomial R := (1 - Polynomial.C Polynomial.X * Polynomial.X) ^ 2
    let B := Polynomial R ⧸ Ideal.span {h}
    let f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
    let p : PrimeSpectrum R := ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
    Flat f ∧ LocallyOfFinitePresentation f ∧
      SmoothOfRelativeDimension 0 (f.fiberToSpecResidueField p) ∧
      ∀ g : R, g ∉ p.asIdeal →
        ¬ Smooth
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  dsimp only
  set R := Polynomial ℚ
  set h : Polynomial R := (1 - Polynomial.C Polynomial.X * Polynomial.X) ^ 2
  set B := Polynomial R ⧸ Ideal.span {h}
  set f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  set p : PrimeSpectrum R := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  have hfp_alg : Algebra.FinitePresentation R B := by
    have : Algebra.FinitePresentation (Polynomial R) B :=
      Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton h)
    exact Algebra.FinitePresentation.trans R (Polynomial R) B
  have hflat_alg : Module.Flat R B := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    refine Module.IsTorsionFree.of_smul_eq_zero fun {c} {x} hcx ↦ ?_
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · refine Or.inr ?_
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : Polynomial.C c * q ∈ Ideal.span {h} := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_mul]
        change algebraMap R B c * Ideal.Quotient.mk (Ideal.span {h}) q = 0
        rwa [← Algebra.smul_def]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr
          (dvd_of_dvd_C_mul_one_sub_X_sq c hc0 q (Ideal.mem_span_singleton.mp hmem)))
  have hflat : Flat f := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr hflat_alg
  have hfp : LocallyOfFinitePresentation f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr hfp_alg
  have : p.asIdeal.IsPrime := p.isPrime
  have hfib_sub : Subsingleton (p.asIdeal.Fiber B) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    have h10 : (1 : p.asIdeal.Fiber B) = 0 := by
      have hX0 : algebraMap R p.asIdeal.ResidueField Polynomial.X = 0 :=
        Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.subset_span rfl)
      have hh0 : (Ideal.Quotient.mk (Ideal.span {h}) h : B) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hmk : Ideal.Quotient.mk (Ideal.span {h}) h =
          (1 - algebraMap R B Polynomial.X *
            Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X) ^ 2 := by
        simp only [h, map_pow, map_sub, map_one, map_mul]
        rfl
      have hstep : (1 : p.asIdeal.ResidueField) ⊗ₜ[R]
          (Ideal.Quotient.mk (Ideal.span {h}) h : B) = (1 : p.asIdeal.Fiber B) := by
        rw [hmk, sub_sq, one_pow, mul_one, mul_pow, TensorProduct.tmul_add, TensorProduct.tmul_sub]
        have htm1 : (1 : p.asIdeal.ResidueField) ⊗ₜ[R]
            (2 * (algebraMap R B Polynomial.X *
              Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X)) = 0 := by
          have h1 : (2 : B) * (algebraMap R B Polynomial.X *
              Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X) =
              (Polynomial.X : R) • (2 * Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X) := by
            rw [Algebra.smul_def]; ring
          rw [h1, ← TensorProduct.smul_tmul, Algebra.smul_def, hX0, zero_mul,
            TensorProduct.zero_tmul]
        have htm2 : (1 : p.asIdeal.ResidueField) ⊗ₜ[R]
            (algebraMap R B Polynomial.X ^ 2 *
              Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X ^ 2) = 0 := by
          have h2 : algebraMap R B Polynomial.X ^ 2 *
              Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X ^ 2 =
              (Polynomial.X : R) • (algebraMap R B Polynomial.X *
                Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X ^ 2) := by
            rw [Algebra.smul_def]; ring
          rw [h2, ← TensorProduct.smul_tmul, Algebra.smul_def, hX0, zero_mul,
            TensorProduct.zero_tmul]
        rw [htm1, htm2, sub_zero, add_zero]; rfl
      rw [← hstep, hh0, TensorProduct.tmul_zero]
    rw [← mul_one z, h10, mul_zero]
  have hfib_sm : SmoothOfRelativeDimension 0 (f.fiberToSpecResidueField p) := by
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 0) :=
      respectsIso_of_hasRingHomProperty (@SmoothOfRelativeDimension 0)
    rw [MorphismProperty.arrow_mk_iso_iff (P := @SmoothOfRelativeDimension 0)
      (Spec.fiberToSpecResidueFieldIso R B p)]
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 0), CommRingCat.hom_ofHom,
      ← RingHom.smoothOfRelativeDimension_iff_locally, RingHom.smoothOfRelativeDimension_algebraMap]
    exact Algebra.SmoothOfRelativeDimension.of_subsingleton 0
  refine ⟨hflat, hfp, hfib_sm, fun g hg hsm_g ↦ ?_⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ hg (h0 ▸ p.asIdeal.zero_mem)
  obtain ⟨a, ha⟩ : ∃ a : ℚ, a ≠ 0 ∧ g.eval a ≠ 0 := by
    let S : Finset ℚ := insert 0 g.roots.toFinset
    obtain ⟨a, haS⟩ := Infinite.exists_notMem_finset S
    refine ⟨a, fun h0 ↦ haS (Finset.mem_insert.mpr (Or.inl h0)), fun hga ↦
      haS (Finset.mem_insert.mpr (Or.inr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hg_ne).mpr hga))))⟩
  let ev : R →+* ℚ := Polynomial.evalRingHom a
  have hev_g : IsUnit (ev g) := isUnit_iff_ne_zero.mpr ha.2
  let ψ : Localization.Away g →+* ℚ := IsLocalization.Away.lift g hev_g
  have hsm_ev : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom ev))) := by
    have hcomp : Spec.map (CommRingCat.ofHom ev) =
        Spec.map (CommRingCat.ofHom ψ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) := by
      rw [← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
      exact (IsLocalization.lift_eq (S := Localization.Away g) _ r).symm
    have : Smooth (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := hsm_g
    have hsm_pb2 : Smooth (pullback.snd
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))
        (Spec.map (CommRingCat.ofHom ψ))) := inferInstance
    have hpb := (IsPullback.of_hasPullback
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))
      (Spec.map (CommRingCat.ofHom ψ))).paste_horiz
      (IsPullback.of_hasPullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))
    rw [← hcomp] at hpb
    have : MorphismProperty.RespectsIso @Smooth := respectsIso_of_hasRingHomProperty @Smooth
    let e_pb : Arrow.mk (pullback.snd
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))
        (Spec.map (CommRingCat.ofHom ψ))) ≅
        Arrow.mk (pullback.snd f (Spec.map (CommRingCat.ofHom ev))) :=
      Arrow.isoMk' _ _ hpb.isoPullback (Iso.refl _) (by simp)
    exact (MorphismProperty.arrow_mk_iso_iff (P := @Smooth) e_pb).mp hsm_pb2
  let : Algebra R ℚ := ev.toAlgebra
  have hsm_ten : Algebra.Smooth ℚ (ℚ ⊗[R] B) := by
    have hpb_ev : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ ⊗[R] B)))) :=
      prop_spec_tensor_of_pullback_snd (@Smooth) hsm_ev
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hpb_ev
    change (algebraMap ℚ (ℚ ⊗[R] B)).Smooth at hpb_ev
    exact RingHom.smooth_algebraMap.mp hpb_ev
  have hred : IsReduced (ℚ ⊗[R] B) := TauCeti.isReduced_of_smooth ℚ (ℚ ⊗[R] B)
  let D := TrivSqZeroExt ℚ ℚ
  let e_val : D := TrivSqZeroExt.inl a⁻¹ - TrivSqZeroExt.inr a⁻¹
  have h1_sub : (1 : D) - TrivSqZeroExt.inl a * e_val = TrivSqZeroExt.inr 1 := by
    rw [show e_val = TrivSqZeroExt.inl a⁻¹ - TrivSqZeroExt.inr a⁻¹ from rfl,
      mul_sub, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
      mul_inv_cancel₀ ha.1, TrivSqZeroExt.inl_one, sub_sub_cancel]
  have hevX : ev Polynomial.X = a := Polynomial.eval_X
  let toD : B →+* D :=
    Ideal.Quotient.lift (Ideal.span {h})
      (Polynomial.eval₂RingHom ((TrivSqZeroExt.inlHom ℚ ℚ).comp ev) e_val) fun u hu ↦ by
        obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hu
        rw [map_mul]
        have hhD : Polynomial.eval₂RingHom ((TrivSqZeroExt.inlHom ℚ ℚ).comp ev) e_val h = 0 := by
          change Polynomial.eval₂ ((TrivSqZeroExt.inlHom ℚ ℚ).comp ev) e_val h = 0
          simp only [h, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, hevX]
          change (1 - TrivSqZeroExt.inl a * e_val) ^ 2 = 0
          rw [h1_sub, pow_two, TrivSqZeroExt.inr_mul_inr]
        rw [hhD, zero_mul]
  let φ_quot : (ℚ ⊗[R] B) →+* D :=
    (Algebra.TensorProduct.lift (Algebra.ofId ℚ D)
      { toRingHom := toD, commutes' := fun r ↦ by
          change toD (Ideal.Quotient.mk (Ideal.span {h}) (Polynomial.C r)) =
            TrivSqZeroExt.inl (ev r)
          dsimp only [toD]
          rw [Ideal.Quotient.lift_mk]
          change Polynomial.eval₂ ((TrivSqZeroExt.inlHom ℚ ℚ).comp ev) e_val (Polynomial.C r) = _
          rw [Polynomial.eval₂_C, RingHom.comp_apply]
          rfl }
      (fun _ _ ↦ Commute.all _ _)).toRingHom
  let ε : ℚ ⊗[R] B := 1 ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {h})
    (1 - Polynomial.C Polynomial.X * Polynomial.X)
  have hε_sq : ε ^ 2 = 0 := by
    change (1 ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {h})
      (1 - Polynomial.C Polynomial.X * Polynomial.X)) ^ 2 = 0
    rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow]
    have : (1 - Polynomial.C Polynomial.X * Polynomial.X : Polynomial R) ^ 2 = h := rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), TensorProduct.tmul_zero]
  have hε_zero : ε = 0 := IsReduced.eq_zero ε ⟨2, hε_sq⟩
  have hmap_ε : φ_quot ε = 0 := by rw [hε_zero, map_zero]
  have hmap_val : φ_quot ε = TrivSqZeroExt.inr 1 := by
    change 1 * toD (Ideal.Quotient.mk (Ideal.span {h})
      (1 - Polynomial.C Polynomial.X * Polynomial.X)) = _
    rw [one_mul]
    dsimp only [toD]
    rw [Ideal.Quotient.lift_mk]
    change Polynomial.eval₂ ((TrivSqZeroExt.inlHom ℚ ℚ).comp ev) e_val
      (1 - Polynomial.C Polynomial.X * Polynomial.X) = _
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, hevX]
    exact h1_sub
  rw [hmap_val] at hmap_ε
  have h10 : (1 : ℚ) = 0 := by simpa using congrArg TrivSqZeroExt.snd hmap_ε
  exact one_ne_zero h10

/-- Drop-one sharpness (`Flat f`): the closed immersion `Spec (ℚ[t]/(t)) ⟶ Spec ℚ[t]` is proper
and locally of finite presentation with smooth relative-dimension-`0` fiber over `(t)`, yet for
every `g ∉ (t)` its base change to `Spec (ℚ[t][1/g])` fails to be smooth. -/
theorem sharpness_drop_flat_spreading :
    let R := Polynomial ℚ
    let I : Ideal R := Ideal.span {Polynomial.X}
    let B := R ⧸ I
    let f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
    let p : PrimeSpectrum R := ⟨I,
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
    IsProper f ∧ LocallyOfFinitePresentation f ∧
      SmoothOfRelativeDimension 0 (f.fiberToSpecResidueField p) ∧
      ∀ g : R, g ∉ p.asIdeal →
        ¬ Smooth
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := by
  dsimp only
  set R := Polynomial ℚ
  set I : Ideal R := Ideal.span {Polynomial.X}
  set B := R ⧸ I
  set f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  set p : PrimeSpectrum R := ⟨I,
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  have : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hprop : IsProper f := inferInstance
  have hfp : LocallyOfFinitePresentation f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton Polynomial.X))
  have : p.asIdeal.IsPrime := p.isPrime
  have hfib_sm : SmoothOfRelativeDimension 0 (f.fiberToSpecResidueField p) := by
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 0) :=
      respectsIso_of_hasRingHomProperty (@SmoothOfRelativeDimension 0)
    rw [MorphismProperty.arrow_mk_iso_iff (P := @SmoothOfRelativeDimension 0)
      (Spec.fiberToSpecResidueFieldIso R B p)]
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 0), CommRingCat.hom_ofHom,
      ← RingHom.smoothOfRelativeDimension_iff_locally, RingHom.smoothOfRelativeDimension_algebraMap]
    let e : p.asIdeal.Fiber B ≃ₐ[p.asIdeal.ResidueField] p.asIdeal.ResidueField :=
      AlgEquiv.ofBijective
        (Algebra.TensorProduct.lift (AlgHom.id _ _)
          (Ideal.Quotient.liftₐ I (Algebra.ofId R p.asIdeal.ResidueField) fun r hr ↦
            Ideal.algebraMap_residueField_eq_zero.mpr hr)
          (fun _ _ ↦ Commute.all _ _))
        ⟨fun x y hxy ↦ by
          have hsurj : ∀ z : p.asIdeal.Fiber B, ∃ c : p.asIdeal.ResidueField, z = c ⊗ₜ[R] 1 := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul c b =>
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
              refine ⟨c * algebraMap R p.asIdeal.ResidueField r, ?_⟩
              have hr1 : Ideal.Quotient.mk I r = r • (1 : B) := by
                rw [Algebra.smul_def, mul_one]; rfl
              rw [hr1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
                mul_comm]
            | add x y hx hy =>
              obtain ⟨c₁, rfl⟩ := hx; obtain ⟨c₂, rfl⟩ := hy
              exact ⟨c₁ + c₂, (TensorProduct.add_tmul c₁ c₂ 1).symm⟩
          obtain ⟨cx, rfl⟩ := hsurj x; obtain ⟨cy, rfl⟩ := hsurj y
          have : cx = cy := by simpa using hxy
          rw [this],
         fun c ↦ ⟨c ⊗ₜ[R] 1, by simp⟩⟩
    exact Algebra.SmoothOfRelativeDimension.of_algEquiv e.symm
  refine ⟨hprop, hfp, hfib_sm, fun g hg hsm_g ↦ ?_⟩
  have hflat_g : Flat (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) := inferInstance
  have : Module.Flat (Localization.Away g) (Localization.Away g ⊗[R] B) := by
    have hpb_fl : Flat (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away g) (Localization.Away g ⊗[R] B)))) :=
      prop_spec_tensor_of_pullback_snd (@Flat) hflat_g
    rw [HasRingHomProperty.Spec_iff (P := @Flat)] at hpb_fl
    change (algebraMap (Localization.Away g) (Localization.Away g ⊗[R] B)).Flat at hpb_fl
    exact RingHom.flat_algebraMap_iff.mp hpb_fl
  have hg_ne : g ≠ 0 := fun h0 ↦ hg (h0 ▸ p.asIdeal.zero_mem)
  have hX_loc_ne : algebraMap R (Localization.Away g) Polynomial.X ≠ 0 := by
    intro h0
    obtain ⟨⟨_, n, rfl⟩, hgn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers g) (Localization.Away g)
        Polynomial.X).mp h0
    exact (mul_ne_zero (pow_ne_zero n hg_ne) Polynomial.X_ne_zero) hgn
  have : IsDomain (Localization.Away g) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
  have : Module.IsTorsionFree (Localization.Away g) (Localization.Away g ⊗[R] B) :=
    Module.Flat.isTorsionFree
  have hkill : (algebraMap R (Localization.Away g) Polynomial.X) •
      (1 : Localization.Away g ⊗[R] B) = 0 := by
    change (algebraMap R (Localization.Away g) Polynomial.X * 1) ⊗ₜ[R] (1 : B) = 0
    rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have : algebraMap R B Polynomial.X = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this, TensorProduct.tmul_zero]
  have h10 : (1 : Localization.Away g ⊗[R] B) = 0 :=
    (smul_eq_zero.mp hkill).resolve_left hX_loc_ne
  have hg0 : g.eval 0 ≠ 0 := fun h0 ↦ hg (Ideal.mem_span_singleton.mpr
    (Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])))
  let ev0 : R →+* ℚ := Polynomial.evalRingHom 0
  have hev0_g : IsUnit (ev0 g) := by
    have : ev0 g = g.eval 0 := rfl
    exact isUnit_iff_ne_zero.mpr (this ▸ hg0)
  let ψ0 : Localization.Away g →+* ℚ := IsLocalization.Away.lift g hev0_g
  let : Algebra R ℚ := ev0.toAlgebra
  let toQ : (Localization.Away g ⊗[R] B) →+* ℚ :=
    (Algebra.TensorProduct.lift
      ({ toRingHom := ψ0, commutes' := fun r ↦ IsLocalization.lift_eq _ r } :
        Localization.Away g →ₐ[R] ℚ)
      (Ideal.Quotient.liftₐ I
        ({ toRingHom := ev0, commutes' := fun _ ↦ rfl } : R →ₐ[R] ℚ)
        fun r hr ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
          rw [map_mul]
          change ev0 Polynomial.X * ev0 q = 0
          have h0 : ev0 Polynomial.X = 0 := Polynomial.eval_X
          rw [h0, zero_mul])
      (fun _ _ ↦ Commute.all _ _)).toRingHom
  have h10Q := congrArg toQ h10
  simp at h10Q

end SpreadingSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
