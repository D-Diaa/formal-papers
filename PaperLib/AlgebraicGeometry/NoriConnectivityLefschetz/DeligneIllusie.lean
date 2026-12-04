/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CechDeRham
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.FrobeniusTwist
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import Mathlib.Tactic.Ring

/-!
# Deligne–Illusie Akizuki–Nakano and Kodaira Vanishing for `W₂`-Liftable Schemes

This module proves Deligne–Illusie's characteristic-`p` Akizuki–Nakano and Kodaira vanishing
theorems for a smooth proper scheme `Y` of relative dimension `d < p` over a perfect field `k`
of characteristic `p` admitting a smooth separated lifting `Y₂` over a length-two ring `A₂`
(`W2Base p A2 k`):

1. Construction of a finite affine open cover `{U₂_0, ..., U₂_{N-1}}` of `Y₂` pulling back to a
   cover of `Y` with étale coordinates, local trivializations of `L`, and compatible local
   Frobenius lifts extended uniquely to all intersections by formal étaleness.
2. Assembly of `CechCartierAtlas` and descent of column acyclicity from `L^{⊗p}` to `L`, yielding
   Akizuki–Nakano vanishing `H^b(Y, Ω^a_{Y/k} ⊗ A) = 0` (`a + b > d`) and Kodaira vanishing
   `H^b(Y, ω_{Y/k} ⊗ A) = 0` (`b > 0`) from asymptotic Serre vanishing for `A^{⊗n}`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct MonoidalCategory

namespace AlgebraicGeometry.NoriConnectivityLefschetz

namespace DeligneIllusie

universe u

/-! ### 3. Affine Cover, Étale Coordinates, and Compatible Frobenius Lifts -/

section LiftCover

/-- Type alias for a `k`-algebra map `Poly k d →ₐ[k] Γ(Y, U)` using `sectionsAlgebra`. -/
abbrev PolyAlgHom (k : Type u) [CommRing k] (d : ℕ) (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] (U : Y.Opens) : Type u :=
  @AlgHom k (Poly k d) Γ(Y, U) _ _ _ _ (CechDeRham.sectionsAlgebra k Y U)

/-- Étale predicate for `PolyAlgHom k d Y U` avoiding local-instance lookup in binders. -/
def PolyAlgHom.IsEtale {k : Type u} [CommRing k] {d : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {U : Y.Opens} (η : PolyAlgHom k d Y U) : Prop :=
  (@AlgHom.toRingHom k (Poly k d) Γ(Y, U) _ _ _ _ (CechDeRham.sectionsAlgebra k Y U) η).Etale

/-- Preimage commutes with nonempty finite open intersections. -/
lemma preimage_openInter {X Y : Scheme.{u}} (g : X ⟶ Y) {N : ℕ} (U : Fin N → Y.Opens)
    (I : CechCartier.Idx N) :
    g ⁻¹ᵁ CechDeRham.openInter U I = CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U u) I := by
  obtain ⟨s, hs⟩ := I
  change g ⁻¹ᵁ s.inf U = s.inf (fun u ↦ g ⁻¹ᵁ U u)
  induction hs using Finset.Nonempty.cons_induction with
  | singleton u => simp
  | cons u t hu ht ih =>
    rw [Finset.inf_cons, Finset.inf_cons, Scheme.Hom.preimage_inf, ih]

/-- On a separated scheme over an affine base, every nonempty finite intersection of affine opens
is affine. -/
lemma isAffineOpen_openInter_of_separated {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    [IsSeparated f] {N : ℕ} (U : Fin N → X.Opens) (hU : ∀ u, IsAffineOpen (U u))
    (I : CechCartier.Idx N) : IsAffineOpen (CechDeRham.openInter U I) := by
  have hdiag : IsAffineHom (pullback.diagonal f) := inferInstance
  have hinf := isAffineHom_diagonal_iff.mp hdiag ⊤ (isAffineOpen_top S)
  obtain ⟨s, hs⟩ := I
  change IsAffineOpen (s.inf U)
  induction hs using Finset.Nonempty.cons_induction with
  | singleton u => simpa using hU u
  | cons u t hu ht ih =>
    rw [Finset.inf_cons]
    exact hinf (U u) (by simp) (t.inf U) (by simp) (hU u) ih

/-- Over a base ring `R`, the `R`-algebra on sections of any affine open of a smooth scheme
`X / Spec R` is smooth over `R`. -/
lemma algebra_smooth_sections {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [Smooth (X ↘ Spec (.of R))] (U : X.affineOpens) :
    let _ := CechDeRham.sectionsAlgebra R X U.1
    Algebra.Smooth R Γ(X, U.1) := by
  let _ := CechDeRham.sectionsAlgebra R X U.1
  rw [← RingHom.smooth_algebraMap]
  have h1 : ((X ↘ Spec (.of R)).appLE ⊤ U.1 (by simp)).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth (X ↘ Spec (.of R)) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ U (by simp)
  have h2 : ((X.baseRingToStructurePresheaf R).app (op U.1)).hom =
      ((X ↘ Spec (.of R)).appLE ⊤ U.1 (by simp)).hom.comp
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    rfl
  change ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.Smooth
  rw [h2]
  exact RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv h1

/-- Restriction between affine opens `V ≤ U` of any scheme is an étale ring homomorphism. -/
lemma restrict_ringHom_etale {X : Scheme.{u}} {U V : X.affineOpens} (i : V.1 ⟶ U.1) :
    (X.presheaf.map i.op).hom.Etale := by
  have h1 : (Scheme.Hom.appLE (𝟙 X) U.1 V.1 (by simpa using i.le)).hom.Etale :=
    HasRingHomProperty.appLE @Etale (𝟙 X) inferInstance U V (by simpa using i.le)
  have heq : Scheme.Hom.appLE (𝟙 X) U.1 V.1 (by simpa using i.le) = X.presheaf.map i.op :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
      change (X.presheaf.map (homOfLE _).op) ((Scheme.Hom.app (𝟙 X) U.1) x) = X.presheaf.map i.op x
      rw [Scheme.Hom.id_app]
      rfl
  rwa [heq] at h1

/-- Left scalar tower `A₂ → k → Γ(Y, V)` for sections of `Y`. -/
lemma sections_isScalarTower_left {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (V : Y.Opens) :
    let _ := CechDeRham.sectionsAlgebra k Y V
    let _ : Algebra A2 Γ(Y, V) :=
      ((CechDeRham.sectionsAlgebra k Y V).algebraMap.comp (algebraMap A2 k)).toAlgebra
    IsScalarTower A2 k Γ(Y, V) := by
  let _ := CechDeRham.sectionsAlgebra k Y V
  let _ : Algebra A2 Γ(Y, V) := ((algebraMap k Γ(Y, V)).comp (algebraMap A2 k)).toAlgebra
  exact .of_algebraMap_eq' rfl

/-- Right scalar tower `A₂ → Γ(Y₂, U₂) → Γ(Y, V)` along a pullback square `H` with `g⁻¹ U₂ = V`. -/
lemma sections_isScalarTower_right {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))] {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {U2 : Y2.Opens} (hU2 : IsAffineOpen U2) {V : Y.Opens} (hV : g ⁻¹ᵁ U2 = V) :
    let _ := CechDeRham.sectionsAlgebra A2 Y2 U2
    let _ : Algebra Γ(Y2, U2) Γ(Y, V) := (g.appLE U2 V hV.ge).hom.toAlgebra
    let _ : Algebra A2 Γ(Y, V) :=
      ((CechDeRham.sectionsAlgebra k Y V).algebraMap.comp (algebraMap A2 k)).toAlgebra
    IsScalarTower A2 Γ(Y2, U2) Γ(Y, V) := by
  subst hV
  let _ := CechDeRham.sectionsAlgebra A2 Y2 U2
  let _ := CechDeRham.sectionsAlgebra k Y (g ⁻¹ᵁ U2)
  let _ : Algebra Γ(Y2, U2) Γ(Y, g ⁻¹ᵁ U2) := (g.appLE U2 (g ⁻¹ᵁ U2) le_rfl).hom.toAlgebra
  let _ : Algebra A2 Γ(Y, g ⁻¹ᵁ U2) :=
    ((algebraMap k Γ(Y, g ⁻¹ᵁ U2)).comp (algebraMap A2 k)).toAlgebra
  have hpush := Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU2
  have hw := congrArg CommRingCat.Hom.hom hpush.w
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hw
  refine .of_algebraMap_eq' ?_
  change (algebraMap k Γ(Y, g ⁻¹ᵁ U2)).comp (algebraMap A2 k) =
    (g.appLE U2 (g ⁻¹ᵁ U2) le_rfl).hom.comp (algebraMap A2 Γ(Y2, U2))
  simpa [Scheme.Hom.app_eq_appLE] using hw

/-- Pullback of an affine open along `g : Y ⟶ Y₂` in a base-change pullback square over
`Spec k ⟶ Spec A₂` yields an `Algebra.IsPushout A2 k Γ(Y₂, U₂) Γ(Y, V)` when `g⁻¹ U₂ = V`. -/
lemma sections_isPushout {A2 k : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))] {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {U2 : Y2.Opens} (hU2 : IsAffineOpen U2) {V : Y.Opens} (hV : g ⁻¹ᵁ U2 = V) :
    let _ := CechDeRham.sectionsAlgebra A2 Y2 U2
    let _ := CechDeRham.sectionsAlgebra k Y V
    let _ : Algebra Γ(Y2, U2) Γ(Y, V) := (g.appLE U2 V hV.ge).hom.toAlgebra
    let _ : Algebra A2 Γ(Y, V) :=
      ((CechDeRham.sectionsAlgebra k Y V).algebraMap.comp (algebraMap A2 k)).toAlgebra
    let _ : IsScalarTower A2 k Γ(Y, V) := sections_isScalarTower_left V
    let _ : IsScalarTower A2 Γ(Y2, U2) Γ(Y, V) := sections_isScalarTower_right H hU2 hV
    Algebra.IsPushout A2 k Γ(Y2, U2) Γ(Y, V) := by
  subst hV
  let _ := CechDeRham.sectionsAlgebra A2 Y2 U2
  let _ := CechDeRham.sectionsAlgebra k Y (g ⁻¹ᵁ U2)
  let _ : Algebra Γ(Y2, U2) Γ(Y, g ⁻¹ᵁ U2) := (g.appLE U2 (g ⁻¹ᵁ U2) le_rfl).hom.toAlgebra
  let _ : Algebra A2 Γ(Y, g ⁻¹ᵁ U2) :=
    ((algebraMap k Γ(Y, g ⁻¹ᵁ U2)).comp (algebraMap A2 k)).toAlgebra
  have _ : IsScalarTower A2 k Γ(Y, g ⁻¹ᵁ U2) := sections_isScalarTower_left (g ⁻¹ᵁ U2)
  have _ : IsScalarTower A2 Γ(Y2, U2) Γ(Y, g ⁻¹ᵁ U2) := sections_isScalarTower_right H hU2 rfl
  have hpush : IsPushout (CommRingCat.ofHom (algebraMap A2 k))
      (CommRingCat.ofHom (algebraMap A2 Γ(Y2, U2)))
      (CommRingCat.ofHom (algebraMap k Γ(Y, g ⁻¹ᵁ U2)))
      (CommRingCat.ofHom (algebraMap Γ(Y2, U2) Γ(Y, g ⁻¹ᵁ U2))) := by
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Scheme.Hom.app_eq_appLE] using
      Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU2
  exact CommRingCat.isPushout_iff_isPushout.mp hpush

/-- For any smooth `Y / Spec k` of relative dimension `d` with compact space, pullback of `Y₂ / A₂`
along a `W2Base p A2 k`, and invertible sheaf `L` on `Y`, there exists a finite family of affine
opens `U2 : Fin N → Y2.Opens` whose preimages `U u := g ⁻¹ᵁ U2 u` cover `Y` and carry both étale
coordinates `Poly k d →ₐ[k] Γ(Y, U u)` and nowhere-vanishing sections of `L`. -/
lemma exists_good_w2_cover {p d : ℕ} {A2 k : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    (hW : W2Base p A2 k) {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [CompactSpace Y]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    (L : InvertibleSheaf Y) :
    ∃ (N : ℕ) (U2 : Fin N → Y2.Opens),
      (∀ u, IsAffineOpen (U2 u)) ∧
      (⨆ u, g ⁻¹ᵁ U2 u) = ⊤ ∧
      (∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale) ∧
      (∀ u, ∃ s : Γ(L.obj, g ⁻¹ᵁ U2 u), L.obj.IsNowhereVanishing s) := by
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A2 k))) :=
    IsClosedImmersion.spec_of_surjective _ hW.red_surj
  have _ : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  have hpoint : ∀ y : Y, ∃ U2 : Y2.Opens, IsAffineOpen U2 ∧ y ∈ g ⁻¹ᵁ U2 ∧
      (∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2), η.IsEtale) ∧
      (∃ s : Γ(L.obj, g ⁻¹ᵁ U2), L.obj.IsNowhereVanishing s) := by
    intro y
    obtain ⟨_, ⟨W2, hW2, rfl⟩, hgyW2, -⟩ :=
      Y2.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y)) isOpen_univ
    have hW1 : IsAffineOpen (g ⁻¹ᵁ W2) := hW2.preimage g
    obtain ⟨V1, hyV1, hstd⟩ :=
      TauCeti.AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension k d (X := Y) y
    obtain ⟨φ1, hφ1C, hφ1_et⟩ := hstd.exists_etale_mvPolynomial
    obtain ⟨V2, tV2, hyV2⟩ := Scheme.Modules.exists_mem_trivialization L.obj y
    have hyV : y ∈ V1.1 ⊓ V2 := ⟨hyV1, hyV2⟩
    obtain ⟨f, hf_le, hyf⟩ := hW1.exists_basicOpen_le ⟨y, hyV⟩ hgyW2
    let _ := CechDeRham.sectionsAlgebra A2 Y2 W2
    let _ := CechDeRham.sectionsAlgebra k Y (g ⁻¹ᵁ W2)
    let _ : Algebra Γ(Y2, W2) Γ(Y, g ⁻¹ᵁ W2) := (g.appLE W2 (g ⁻¹ᵁ W2) le_rfl).hom.toAlgebra
    let _ : Algebra A2 Γ(Y, g ⁻¹ᵁ W2) :=
      ((algebraMap k Γ(Y, g ⁻¹ᵁ W2)).comp (algebraMap A2 k)).toAlgebra
    have _ : IsScalarTower A2 k Γ(Y, g ⁻¹ᵁ W2) := sections_isScalarTower_left (g ⁻¹ᵁ W2)
    have _ : IsScalarTower A2 Γ(Y2, W2) Γ(Y, g ⁻¹ᵁ W2) := sections_isScalarTower_right H hW2 rfl
    have _ : Algebra.IsPushout A2 k Γ(Y2, W2) Γ(Y, g ⁻¹ᵁ W2) := sections_isPushout H hW2 rfl
    obtain ⟨f2, hf2⟩ := pushout_surj Γ(Y2, W2) hW f
    have hf2' : g.app W2 f2 = f := by
      rw [Scheme.Hom.app_eq_appLE]
      exact hf2
    let U2 : Y2.Opens := Y2.basicOpen f2
    have hU2_aff : IsAffineOpen U2 := hW2.basicOpen f2
    have hgU2 : g ⁻¹ᵁ U2 = Y.basicOpen f := by
      change g ⁻¹ᵁ Y2.basicOpen f2 = Y.basicOpen f
      rw [g.preimage_basicOpen f2]
      exact congrArg Y.basicOpen hf2'
    have hU_aff : IsAffineOpen (g ⁻¹ᵁ U2) := hU2_aff.preimage g
    have hyU : y ∈ g ⁻¹ᵁ U2 := hgU2 ▸ hyf
    have hU_le_V1 : g ⁻¹ᵁ U2 ≤ V1.1 := (hgU2 ▸ hf_le).trans inf_le_left
    have hU_le_V2 : g ⁻¹ᵁ U2 ≤ V2 := (hgU2 ▸ hf_le).trans inf_le_right
    refine ⟨U2, hU2_aff, hyU, ?_, ?_⟩
    · let _ := CechDeRham.sectionsAlgebra k Y V1.1
      let _ := CechDeRham.sectionsAlgebra k Y (g ⁻¹ᵁ U2)
      let ηV1 : Poly k d →ₐ[k] Γ(Y, V1.1) :=
        { φ1 with
          commutes' := fun c ↦ congrArg (fun h ↦ h c) hφ1C }
      let res := CechDeRham.restrictAlgHom k Y (homOfLE hU_le_V1)
      refine ⟨res.comp ηV1, ?_⟩
      have hres_et : res.toRingHom.Etale :=
        restrict_ringHom_etale (U := V1) (V := ⟨g ⁻¹ᵁ U2, hU_aff⟩) (homOfLE hU_le_V1)
      exact RingHom.Etale.stableUnderComposition _ _ hφ1_et hres_et
    · let sV2 : Γ(L.obj, V2) := Scheme.Modules.trivializationGenerator L.obj tV2
      have hsV2 : L.obj.IsNowhereVanishing sV2 :=
        Scheme.Modules.isNowhereVanishing_iff.mpr
          (Scheme.Modules.nonvanishingLocus_trivializationGenerator tV2)
      exact ⟨L.obj.presheaf.map (homOfLE hU_le_V2).op sV2, hsV2.map (homOfLE hU_le_V2)⟩
  choose U2_pt hU2_aff hy_mem hη_pt hs_pt using hpoint
  have hcov_univ : (Set.univ : Set Y) ⊆ ⋃ y : Y, (g ⁻¹ᵁ U2_pt y : Set Y) :=
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hy_mem y⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Y ↦ (g ⁻¹ᵁ U2_pt y : Set Y)) (fun y ↦ (g ⁻¹ᵁ U2_pt y).isOpen) hcov_univ
  let eFin : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun u ↦ U2_pt (eFin u).1, fun u ↦ hU2_aff (eFin u).1, ?_,
    fun u ↦ hη_pt (eFin u).1, fun u ↦ hs_pt (eFin u).1⟩
  refine top_unique fun y _ ↦ ?_
  have hyS : y ∈ ⋃ z ∈ S, (g ⁻¹ᵁ U2_pt z : Set Y) := hS (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hyS
  obtain ⟨z, hzS, hyz⟩ := hyS
  exact Opens.mem_iSup.mpr ⟨eFin.symm ⟨z, hzS⟩, by simpa using hyz⟩

/-- Unique extension of a local Frobenius lift `F2_u : Twisted B2(U2_u) →ₐ[A2] B2(U2_u)` along
an étale restriction `r2 : B2(U2_u) →ₐ[A2] B2(U2_I)` to a Frobenius lift on `U2_I`, together with
automatic compatibility along any further restriction `U2_J ≤ U2_I`. -/
lemma exists_compatible_frobLifts {p : ℕ} {A2 k : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    [Fact p.Prime] [ExpChar k p] [PerfectRing k p] (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u)) :
    let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
    let B2 : CechCartier.Idx N → Type u := fun I ↦ Γ(Y2, CechDeRham.openInter U2 I)
    ∃ F2 : ∀ (I : CechCartier.Idx N), {u : Fin N // u ∈ I.1} →
        (let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
         let _ := twistedAlgebraA2 hW (B2 := B2 I)
         Twisted (B2 I) →ₐ[A2] B2 I),
      (∀ (I : CechCartier.Idx N) (u : {u : Fin N // u ∈ I.1}) (x : Twisted (B2 I)),
        let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
        let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
        g.appLE (CechDeRham.openInter U2 I) (CechDeRham.openInter U I)
            (preimage_openInter g U2 I).ge
            (F2 I u x) =
          (g.appLE (CechDeRham.openInter U2 I) (CechDeRham.openInter U I)
            (preimage_openInter g U2 I).ge
            x.val) ^ p) ∧
      (∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (u : {u : Fin N // u ∈ I.1})
          (x : Twisted (B2 I)),
        let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
        let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 J)
        Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op (F2 I u x) =
          F2 J ⟨u.1, hIJ u.2⟩
            ⟨Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op x.val⟩) := by
  intro U B2
  let B : CechCartier.Idx N → Type u := fun I ↦ Γ(Y, CechDeRham.openInter U I)
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A2 k))) :=
    IsClosedImmersion.spec_of_surjective _ hW.red_surj
  have _ : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  have hU2_aff : ∀ I, IsAffineOpen (CechDeRham.openInter U2 I) :=
    isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2
  have hg_inter : ∀ I, g ⁻¹ᵁ CechDeRham.openInter U2 I = CechDeRham.openInter U I :=
    preimage_openInter g U2
  have hU_aff : ∀ I, IsAffineOpen (CechDeRham.openInter U I) := fun I ↦
    hg_inter I ▸ (hU2_aff I).preimage g
  -- Helper: reduction map `B2 I →+* B I` with square-zero kernel.
  let redB : ∀ I, B2 I →+* B I := fun I ↦
    (g.appLE (CechDeRham.openInter U2 I) (CechDeRham.openInter U I) (hg_inter I).ge).hom
  have hred_surj : ∀ I, Function.Surjective (redB I) := fun I ↦ by
    let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
    let _ : Algebra (B2 I) (B I) := (redB I).toAlgebra
    let _ : Algebra A2 (B I) :=
      ((algebraMap k (B I)).comp (algebraMap A2 k)).toAlgebra
    have _ : IsScalarTower A2 k (B I) := sections_isScalarTower_left (CechDeRham.openInter U I)
    have _ : IsScalarTower A2 (B2 I) (B I) :=
      sections_isScalarTower_right H (hU2_aff I) (hg_inter I)
    have _ : Algebra.IsPushout A2 k (B2 I) (B I) :=
      sections_isPushout H (hU2_aff I) (hg_inter I)
    exact pushout_surj (B2 I) hW
  have hred_nilp : ∀ I, IsNilpotent (RingHom.ker (redB I)) := fun I ↦ by
    let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
    let _ : Algebra (B2 I) (B I) := (redB I).toAlgebra
    let _ : Algebra A2 (B I) :=
      ((algebraMap k (B I)).comp (algebraMap A2 k)).toAlgebra
    have _ : IsScalarTower A2 k (B I) := sections_isScalarTower_left (CechDeRham.openInter U I)
    have _ : IsScalarTower A2 (B2 I) (B I) :=
      sections_isScalarTower_right H (hU2_aff I) (hg_inter I)
    have _ : Algebra.IsPushout A2 k (B2 I) (B I) :=
      sections_isPushout H (hU2_aff I) (hg_inter I)
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    intro z hz
    rw [sq] at hz
    refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun a b ha hb ↦ ?_)
    · obtain ⟨x', hx'⟩ := (pushout_exact_p (B := B I) hW x).mp hx
      obtain ⟨y', hy'⟩ := (pushout_exact_p (B := B I) hW y).mp hy
      rw [Ideal.mem_bot, ← hx', ← hy', Algebra.smul_def, Algebra.smul_def]
      calc algebraMap A2 (B2 I) (p : A2) * x' * (algebraMap A2 (B2 I) (p : A2) * y')
          = algebraMap A2 (B2 I) ((p : A2) * (p : A2)) * (x' * y') := by rw [map_mul]; ring
        _ = 0 := by rw [hW.p_mul_p, map_zero, zero_mul]
    · rw [Ideal.mem_bot] at ha hb ⊢
      rw [ha, hb, add_zero]
  have hred_nat : ∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (x : B2 I),
      redB J (Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op x) =
        Y.presheaf.map (homOfLE (CechDeRham.openInter_antitone U hIJ)).op (redB I x) := by
    intro I J hIJ x
    change (Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op ≫
        g.appLE (CechDeRham.openInter U2 J) (CechDeRham.openInter U J) (hg_inter J).ge) x =
      (g.appLE (CechDeRham.openInter U2 I) (CechDeRham.openInter U I) (hg_inter I).ge ≫
        Y.presheaf.map (homOfLE (CechDeRham.openInter_antitone U hIJ)).op) x
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  -- Step 1: Choose one Frobenius lift `F2_single u` on each singleton open `{u}`.
  let sing : Fin N → CechCartier.Idx N := fun u ↦ ⟨{u}, Finset.singleton_nonempty u⟩
  have hex_sing : ∀ u : Fin N,
      let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 (sing u))
      let _ := twistedAlgebraA2 hW (B2 := B2 (sing u))
      ∃ F : Twisted (B2 (sing u)) →ₐ[A2] B2 (sing u),
        ∀ x : Twisted (B2 (sing u)), redB (sing u) (F x) = (redB (sing u) x.val) ^ p := by
    intro u
    let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 (sing u))
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U (sing u))
    let _ : Algebra (B2 (sing u)) (B (sing u)) := (redB (sing u)).toAlgebra
    let _ : Algebra A2 (B (sing u)) :=
      ((algebraMap k (B (sing u))).comp (algebraMap A2 k)).toAlgebra
    have _ : IsScalarTower A2 k (B (sing u)) :=
      sections_isScalarTower_left (CechDeRham.openInter U (sing u))
    have _ : IsScalarTower A2 (B2 (sing u)) (B (sing u)) :=
      sections_isScalarTower_right H (hU2_aff (sing u)) (hg_inter (sing u))
    have _ : Algebra.IsPushout A2 k (B2 (sing u)) (B (sing u)) :=
      sections_isPushout H (hU2_aff (sing u)) (hg_inter (sing u))
    let _ := twistedAlgebraK k (B (sing u)) p
    let _ := twistedAlgebraB'B (k := k) (B := B (sing u)) hW.char_zero_k
    have _ : IsScalarTower k (Twisted (B (sing u))) (B (sing u)) :=
      twistedScalarTowerK hW.char_zero_k
    let _ := twistedAlgebraA2 hW (B2 := B2 (sing u))
    let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B (sing u)) p
    let _ := twistedAlgebraRed (B2 := B2 (sing u)) (B := B (sing u))
    have _ : IsScalarTower A2 k (Twisted (B (sing u))) := twistedScalarTowerA2K p
    have _ : IsScalarTower A2 (Twisted (B2 (sing u))) (Twisted (B (sing u))) :=
      twistedScalarTowerA2B hW
    have _ : Algebra.Smooth A2 (B2 (sing u)) :=
      algebra_smooth_sections Y2 ⟨CechDeRham.openInter U2 (sing u), hU2_aff (sing u)⟩
    have _ : Algebra.Smooth A2 (Twisted (B2 (sing u))) := twisted_smooth hW
    let Frel : Twisted (B (sing u)) →ₐ[k] B (sing u) :=
      IsScalarTower.toAlgHom k (Twisted (B (sing u))) (B (sing u))
    obtain ⟨F, hF⟩ :=
      exists_frobLift (B2' := Twisted (B2 (sing u))) (B2 := B2 (sing u)) hW Frel
    exact ⟨F, fun x ↦ hF x⟩
  choose F0 hF0 using hex_sing
  -- Step 2: Extend `F0 u` uniquely from `sing u` to every `I` with `u ∈ I.1`.
  have hsub_sing : ∀ (I : CechCartier.Idx N) (u : {u : Fin N // u ∈ I.1}), (sing u.1).1 ⊆ I.1 :=
    fun I u ↦ Finset.singleton_subset_iff.mpr u.2
  have hex_ext : ∀ (I : CechCartier.Idx N) (u : {u : Fin N // u ∈ I.1}),
      let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
      let _ := twistedAlgebraA2 hW (B2 := B2 I)
      ∃ F : Twisted (B2 I) →ₐ[A2] B2 I,
        (∀ x : Twisted (B2 I), redB I (F x) = (redB I x.val) ^ p) ∧
        (∀ y : Twisted (B2 (sing u.1)),
          F ⟨Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing I u))).op
            y.val⟩ =
          Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing I u))).op
            (F0 u.1 y)) := by
    intro I u
    let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 (sing u.1))
    let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
    let _ := twistedAlgebraA2 hW (B2 := B2 (sing u.1))
    let _ := twistedAlgebraA2 hW (B2 := B2 I)
    let r2 : B2 (sing u.1) →ₐ[A2] B2 I :=
      CechDeRham.restrictAlgHom A2 Y2
        (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing I u)))
    let r2' : Twisted (B2 (sing u.1)) →ₐ[A2] Twisted (B2 I) := twistedAlgHomA2 hW r2
    have hr2_et : r2.toRingHom.Etale :=
      restrict_ringHom_etale
        (U := ⟨CechDeRham.openInter U2 (sing u.1), hU2_aff (sing u.1)⟩)
        (V := ⟨CechDeRham.openInter U2 I, hU2_aff I⟩)
        (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing I u)))
    have hr2'_et : r2'.toRingHom.Etale := twistedAlgHomA2_etale hW r2 hr2_et
    let _ : Algebra (Twisted (B2 (sing u.1))) (Twisted (B2 I)) := r2'.toRingHom.toAlgebra
    have _ : Algebra.Etale (Twisted (B2 (sing u.1))) (Twisted (B2 I)) :=
      RingHom.etale_algebraMap.mp hr2'_et
    let _ : Algebra (Twisted (B2 (sing u.1))) (B2 I) := (r2.comp (F0 u.1)).toRingHom.toAlgebra
    let _ : Algebra (Twisted (B2 (sing u.1))) (B I) :=
      ((redB I).comp (r2.comp (F0 u.1)).toRingHom).toAlgebra
    let πB : B2 I →ₐ[Twisted (B2 (sing u.1))] B I :=
      { redB I with commutes' := fun _ ↦ rfl }
    have hpB : (p : B I) = 0 := by
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
      rw [← map_natCast (algebraMap k (B I)), hW.char_zero_k, map_zero]
    let target : Twisted (B2 I) →ₐ[Twisted (B2 (sing u.1))] B I :=
      { (twistedRelFrob (B I) hpB).comp
          (((toTwisted (B I)).toRingHom.comp (redB I)).comp (toTwisted (B2 I)).symm.toRingHom) with
        commutes' := fun y ↦ by
          change (redB I (Y2.presheaf.map _ y.val)) ^ p = redB I (Y2.presheaf.map _ (F0 u.1 y))
          rw [hred_nat (hsub_sing I u) y.val, hred_nat (hsub_sing I u) (F0 u.1 y), hF0 u.1 y,
            map_pow] }
    let lift := Algebra.FormallySmooth.liftOfSurjective target πB (hred_surj I) (hred_nilp I)
    have hlift_red : ∀ x : Twisted (B2 I), redB I (lift x) = (redB I x.val) ^ p :=
      fun x ↦ Algebra.FormallySmooth.liftOfSurjective_apply target πB (hred_surj I) (hred_nilp I) x
    have hlift_comm : ∀ y : Twisted (B2 (sing u.1)), lift (r2' y) = r2 (F0 u.1 y) :=
      fun y ↦ lift.commutes y
    let liftA2 : Twisted (B2 I) →ₐ[A2] B2 I :=
      { lift.toRingHom with
        commutes' := fun a ↦ by
          have ha : algebraMap A2 (Twisted (B2 I)) a =
              r2' (algebraMap A2 (Twisted (B2 (sing u.1))) a) := (r2'.commutes a).symm
          rw [ha]
          change lift (r2' (algebraMap A2 (Twisted (B2 (sing u.1))) a)) = _
          rw [hlift_comm, (F0 u.1).commutes, r2.commutes] }
    exact ⟨liftA2, hlift_red, hlift_comm⟩
  choose F2 hF2_red hF2_sing using hex_ext
  refine ⟨F2, hF2_red, ?_⟩
  -- Step 3: Prove compatibility `resB2 hIJ (F2 I u x) = F2 J u (resB2' hIJ x)` by unramifiedness.
  intro I J hIJ u x
  let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 (sing u.1))
  let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
  let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 J)
  let _ := twistedAlgebraA2 hW (B2 := B2 (sing u.1))
  let _ := twistedAlgebraA2 hW (B2 := B2 I)
  let _ := twistedAlgebraA2 hW (B2 := B2 J)
  let rUI : B2 (sing u.1) →ₐ[A2] B2 I :=
    CechDeRham.restrictAlgHom A2 Y2 (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing I u)))
  let rIJ : B2 I →ₐ[A2] B2 J :=
    CechDeRham.restrictAlgHom A2 Y2 (homOfLE (CechDeRham.openInter_antitone U2 hIJ))
  let rUJ : B2 (sing u.1) →ₐ[A2] B2 J :=
    CechDeRham.restrictAlgHom A2 Y2
      (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing J ⟨u.1, hIJ u.2⟩)))
  let rUI' : Twisted (B2 (sing u.1)) →ₐ[A2] Twisted (B2 I) := twistedAlgHomA2 hW rUI
  let rIJ' : Twisted (B2 I) →ₐ[A2] Twisted (B2 J) := twistedAlgHomA2 hW rIJ
  have hr_comp : ∀ z, rIJ (rUI z) = rUJ z := fun z ↦ by
    change Y2.presheaf.map _ (Y2.presheaf.map _ z) = Y2.presheaf.map _ z
    rw [← ConcreteCategory.comp_apply, ← Y2.presheaf.map_comp]
    rfl
  have hrUI_et : rUI.toRingHom.Etale :=
    restrict_ringHom_etale
      (U := ⟨CechDeRham.openInter U2 (sing u.1), hU2_aff (sing u.1)⟩)
      (V := ⟨CechDeRham.openInter U2 I, hU2_aff I⟩)
      (homOfLE (CechDeRham.openInter_antitone U2 (hsub_sing I u)))
  have hrUI'_et : rUI'.toRingHom.Etale := twistedAlgHomA2_etale hW rUI hrUI_et
  let _ : Algebra (Twisted (B2 (sing u.1))) (Twisted (B2 I)) := rUI'.toRingHom.toAlgebra
  have _ : Algebra.Etale (Twisted (B2 (sing u.1))) (Twisted (B2 I)) :=
    RingHom.etale_algebraMap.mp hrUI'_et
  let _ : Algebra (Twisted (B2 (sing u.1))) (B2 J) := (rUJ.comp (F0 u.1)).toRingHom.toAlgebra
  let g₁ : Twisted (B2 I) →ₐ[Twisted (B2 (sing u.1))] B2 J :=
    { (rIJ.comp (F2 I u)).toRingHom with
      commutes' := fun y ↦ by
        change rIJ (F2 I u ⟨Y2.presheaf.map _ y.val⟩) = rUJ (F0 u.1 y)
        rw [hF2_sing I u y]
        exact hr_comp (F0 u.1 y) }
  let g₂ : Twisted (B2 I) →ₐ[Twisted (B2 (sing u.1))] B2 J :=
    { ((F2 J ⟨u.1, hIJ u.2⟩).comp rIJ').toRingHom with
      commutes' := fun y ↦ by
        change F2 J ⟨u.1, hIJ u.2⟩ ⟨rIJ (rUI y.val)⟩ = rUJ (F0 u.1 y)
        rw [hr_comp]
        exact hF2_sing J ⟨u.1, hIJ u.2⟩ y }
  have hEq : g₁ = g₂ := Algebra.FormallyUnramified.ext' (redB J) (hred_nilp J) g₁ g₂ fun z ↦ by
    change redB J (Y2.presheaf.map _ (F2 I u z)) =
      redB J (F2 J ⟨u.1, hIJ u.2⟩ ⟨Y2.presheaf.map _ z.val⟩)
    rw [hred_nat hIJ (F2 I u z), hF2_red I u z, map_pow, hF2_red J ⟨u.1, hIJ u.2⟩ ⟨_⟩,
      hred_nat hIJ z.val]
  exact AlgHom.congr_fun hEq x

end LiftCover

/-! ### 4. Assembly of `CechCartierAtlas` and Akizuki–Nakano / Kodaira Vanishing -/

section Vanishing

variable {p d : ℕ} {A2 k : Type u} [CommRing A2] [Field k] [Algebra A2 k]
  [hp : Fact p.Prime] [ExpChar k p] [PerfectRing k p]

/-- Reduction ring hom `Γ(Y₂, U₂_I) →+* Γ(Y, U_I)` on an intersection of the cover `U₂`. -/
noncomputable def redBMap {Y Y2 : Scheme.{u}} (g : Y ⟶ Y2) {N : ℕ} (U2 : Fin N → Y2.Opens)
    (I : CechCartier.Idx N) :
    Γ(Y2, CechDeRham.openInter U2 I) →+* Γ(Y, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I) :=
  (g.appLE (CechDeRham.openInter U2 I) (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    (preimage_openInter g U2 I).ge).hom

lemma redBMap_nat {Y Y2 : Scheme.{u}} (g : Y ⟶ Y2) {N : ℕ} (U2 : Fin N → Y2.Opens)
    {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (x : Γ(Y2, CechDeRham.openInter U2 I)) :
    redBMap g U2 J (Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op x) =
      Y.presheaf.map (homOfLE (CechDeRham.openInter_antitone (fun u ↦ g ⁻¹ᵁ U2 u) hIJ)).op
        (redBMap g U2 I x) := by
  change (Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op ≫
      g.appLE (CechDeRham.openInter U2 J) (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) J)
        (preimage_openInter g U2 J).ge) x =
    (g.appLE (CechDeRham.openInter U2 I) (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
        (preimage_openInter g U2 I).ge ≫
      Y.presheaf.map (homOfLE (CechDeRham.openInter_antitone (fun u ↦ g ⁻¹ᵁ U2 u) hIJ)).op) x
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Compatible local Frobenius lifts on all intersections `U₂_I`. -/
noncomputable def chosenFrobLifts (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (I : CechCartier.Idx N) (u : {u : Fin N // u ∈ I.1}) :
    let _ := CechDeRham.sectionsAlgebra A2 Y2 (CechDeRham.openInter U2 I)
    let _ := twistedAlgebraA2 hW (B2 := Γ(Y2, CechDeRham.openInter U2 I))
    Twisted Γ(Y2, CechDeRham.openInter U2 I) →ₐ[A2] Γ(Y2, CechDeRham.openInter U2 I) :=
  Classical.choose (exists_compatible_frobLifts hW H U2 hU2) I u

lemma chosenFrobLifts_red (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (I : CechCartier.Idx N) (u : {u : Fin N // u ∈ I.1})
    (x : Twisted Γ(Y2, CechDeRham.openInter U2 I)) :
    redBMap g U2 I (chosenFrobLifts hW H U2 hU2 I u x) = (redBMap g U2 I x.val) ^ p :=
  (Classical.choose_spec (exists_compatible_frobLifts hW H U2 hU2)).1 I u x

lemma chosenFrobLifts_nat (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (u : {u : Fin N // u ∈ I.1})
    (x : Twisted Γ(Y2, CechDeRham.openInter U2 I)) :
    Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op
        (chosenFrobLifts hW H U2 hU2 I u x) =
      chosenFrobLifts hW H U2 hU2 J ⟨u.1, hIJ u.2⟩
        ⟨Y2.presheaf.map (homOfLE (CechDeRham.openInter_antitone U2 hIJ)).op x.val⟩ :=
  (Classical.choose_spec (exists_compatible_frobLifts hW H U2 hU2)).2 hIJ u x

/-- Restricted étale coordinates on each intersection `U_I`. -/
noncomputable def buildEta {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))]
    (g : Y ⟶ Y2) {N : ℕ} (U2 : Fin N → Y2.Opens)
    (hη_cov : ∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale)
    (I : CechCartier.Idx N) :
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    Poly k d →ₐ[k] Γ(Y, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I) :=
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  let u0 := I.2.choose
  let hu0 : u0 ∈ I.1 := I.2.choose_spec
  let _ := CechDeRham.sectionsAlgebra k Y (U u0)
  let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
  let η0 : Poly k d →ₐ[k] Γ(Y, U u0) := (hη_cov u0).choose
  let hle : CechDeRham.openInter U I ≤ U u0 := Finset.inf_le (f := U) hu0
  (CechDeRham.restrictAlgHom k Y (homOfLE hle)).comp η0

omit hp [ExpChar k p] [PerfectRing k p] in
lemma buildEta_etale (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [IsSeparated (Y2 ↘ Spec (.of A2))] {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (hη_cov : ∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale)
    (I : CechCartier.Idx N) :
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    (buildEta (d := d) g U2 hη_cov I).toRingHom.Etale := by
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A2 k))) :=
    IsClosedImmersion.spec_of_surjective _ hW.red_surj
  have _ : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  have hU_aff : IsAffineOpen (CechDeRham.openInter U I) :=
    preimage_openInter g U2 I ▸
      (isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I).preimage g
  let u0 := I.2.choose
  have hu0 : u0 ∈ I.1 := I.2.choose_spec
  let _ := CechDeRham.sectionsAlgebra k Y (U u0)
  let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
  have hle : CechDeRham.openInter U I ≤ U u0 := Finset.inf_le (f := U) hu0
  have hres_et : (CechDeRham.restrictAlgHom k Y (homOfLE hle)).toRingHom.Etale :=
    restrict_ringHom_etale (U := ⟨U u0, (hU2 u0).preimage g⟩)
      (V := ⟨CechDeRham.openInter U I, hU_aff⟩) (homOfLE hle)
  exact RingHom.Etale.stableUnderComposition _ _ (hη_cov u0).choose_spec hres_et

lemma D_Frel_sections (hW : W2Base p A2 k) {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (V : Y.Opens) (b' : Twisted Γ(Y, V)) :
    let _ := CechDeRham.sectionsAlgebra k Y V
    let _ := twistedAlgebraK k Γ(Y, V) p
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, V)) hW.char_zero_k
    KaehlerDifferential.D k Γ(Y, V) (algebraMap (Twisted Γ(Y, V)) Γ(Y, V) b') = 0 := by
  let _ := CechDeRham.sectionsAlgebra k Y V
  let _ := twistedAlgebraK k Γ(Y, V) p
  let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, V)) hW.char_zero_k
  change KaehlerDifferential.D k Γ(Y, V) (b'.val ^ p) = 0
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, hW.char_zero_k, zero_smul]

/-- Local Cartier splitting `φ_u : Ω¹_{B'_I/k} →ₗ[B'_I] Ω¹_{B_I/k}` from `chosenFrobLifts`. -/
noncomputable def buildPhi (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (I : CechCartier.Idx N) (u : {u : Fin N // u ∈ I.1}) :
    let V := CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I
    let _ := CechDeRham.sectionsAlgebra k Y V
    let _ := twistedAlgebraK k Γ(Y, V) p
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, V)) hW.char_zero_k
    have _ := twistedScalarTowerK (k := k) (B := Γ(Y, V)) hW.char_zero_k
    Ω[Twisted Γ(Y, V)⁄k] →ₗ[Twisted Γ(Y, V)] Ω[Γ(Y, V)⁄k] := by
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  let VI := CechDeRham.openInter U I; let V2I := CechDeRham.openInter U2 I
  have hU2_aff : IsAffineOpen V2I :=
    isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I
  let _ := CechDeRham.sectionsAlgebra A2 Y2 V2I; let _ := CechDeRham.sectionsAlgebra k Y VI
  let _ : Algebra Γ(Y2, V2I) Γ(Y, VI) := (redBMap g U2 I).toAlgebra
  let _ : Algebra A2 Γ(Y, VI) := ((algebraMap k Γ(Y, VI)).comp (algebraMap A2 k)).toAlgebra
  have _ : IsScalarTower A2 k Γ(Y, VI) := sections_isScalarTower_left VI
  have _ : IsScalarTower A2 Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isScalarTower_right H hU2_aff (preimage_openInter g U2 I)
  have _ : Algebra.IsPushout A2 k Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isPushout H hU2_aff (preimage_openInter g U2 I)
  let _ := twistedAlgebraK k Γ(Y, VI) p
  let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VI)) hW.char_zero_k
  have _ : IsScalarTower k (Twisted Γ(Y, VI)) Γ(Y, VI) := twistedScalarTowerK hW.char_zero_k
  let _ := twistedAlgebraA2 hW (B2 := Γ(Y2, V2I))
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := Γ(Y, VI)) p
  let _ := twistedAlgebraRed (B2 := Γ(Y2, V2I)) (B := Γ(Y, VI))
  have _ : IsScalarTower A2 k (Twisted Γ(Y, VI)) := twistedScalarTowerA2K p
  have _ : IsScalarTower A2 (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twistedScalarTowerA2B hW
  have _ : Algebra.Smooth A2 Γ(Y2, V2I) := algebra_smooth_sections Y2 ⟨V2I, hU2_aff⟩
  have _ : Algebra.IsPushout A2 k (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twisted_isPushout hW
  exact frobLiftPhi hW (D_Frel_sections hW VI)
    (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I u)

/-- Local homotopy `h_{u,v} : Ω¹_{B'_I/k} →ₗ[B'_I] B_I` from `chosenFrobLifts`. -/
noncomputable def buildH (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (I : CechCartier.Idx N) (u v : {u : Fin N // u ∈ I.1}) :
    let V := CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I
    let _ := CechDeRham.sectionsAlgebra k Y V
    let _ := twistedAlgebraK k Γ(Y, V) p
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, V)) hW.char_zero_k
    have _ := twistedScalarTowerK (k := k) (B := Γ(Y, V)) hW.char_zero_k
    Ω[Twisted Γ(Y, V)⁄k] →ₗ[Twisted Γ(Y, V)] Γ(Y, V) := by
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  let VI := CechDeRham.openInter U I; let V2I := CechDeRham.openInter U2 I
  have hU2_aff : IsAffineOpen V2I :=
    isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I
  let _ := CechDeRham.sectionsAlgebra A2 Y2 V2I; let _ := CechDeRham.sectionsAlgebra k Y VI
  let _ : Algebra Γ(Y2, V2I) Γ(Y, VI) := (redBMap g U2 I).toAlgebra
  let _ : Algebra A2 Γ(Y, VI) := ((algebraMap k Γ(Y, VI)).comp (algebraMap A2 k)).toAlgebra
  have _ : IsScalarTower A2 k Γ(Y, VI) := sections_isScalarTower_left VI
  have _ : IsScalarTower A2 Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isScalarTower_right H hU2_aff (preimage_openInter g U2 I)
  have _ : Algebra.IsPushout A2 k Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isPushout H hU2_aff (preimage_openInter g U2 I)
  let _ := twistedAlgebraK k Γ(Y, VI) p
  let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VI)) hW.char_zero_k
  have _ : IsScalarTower k (Twisted Γ(Y, VI)) Γ(Y, VI) := twistedScalarTowerK hW.char_zero_k
  let _ := twistedAlgebraA2 hW (B2 := Γ(Y2, V2I))
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := Γ(Y, VI)) p
  let _ := twistedAlgebraRed (B2 := Γ(Y2, V2I)) (B := Γ(Y, VI))
  have _ : IsScalarTower A2 k (Twisted Γ(Y, VI)) := twistedScalarTowerA2K p
  have _ : IsScalarTower A2 (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twistedScalarTowerA2B hW
  have _ : Algebra.Smooth A2 Γ(Y2, V2I) := algebra_smooth_sections Y2 ⟨V2I, hU2_aff⟩
  have _ : Algebra.IsPushout A2 k (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twisted_isPushout hW
  exact frobLiftH hW (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts hW H U2 hU2 I v)
    (chosenFrobLifts_red hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I v)

/-- The four local Cartier identities (`hφ_d`, `hφ_coord`, `hD_h`, `hh_cocycle`) for
`buildPhi`, `buildH`, and `buildEta` on a single intersection `I`. -/
lemma buildCechCartierAtlas_local_props (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (hη_cov : ∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale)
    (I : CechCartier.Idx N) :
    let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
    let V := CechDeRham.openInter U I
    let _ := CechDeRham.sectionsAlgebra k Y V
    let _ := twistedAlgebraK k Γ(Y, V) p
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, V)) hW.char_zero_k
    have _ := twistedScalarTowerK (k := k) (B := Γ(Y, V)) hW.char_zero_k
    (∀ u ω, deRhamAlgDiff k Γ(Y, V)
        (ExteriorAlgebra.ι Γ(Y, V) (buildPhi hW H U2 hU2 I u ω)) = 0) ∧
    (∀ u (j : Fin d), ∃ z : Γ(Y, V),
      buildPhi hW H U2 hU2 I u (KaehlerDifferential.D k (Twisted Γ(Y, V))
        (twistedEtaleCoords (toTwisted Γ(Y, V)) (fun c ↦ toTwisted_algebraMap_k c)
          (buildEta (d := d) g U2 hη_cov I) (toPolyTwist k d p (MvPolynomial.X j)))) =
        (buildEta (d := d) g U2 hη_cov I (MvPolynomial.X j)) ^ (p - 1) •
          KaehlerDifferential.D k Γ(Y, V) (buildEta (d := d) g U2 hη_cov I (MvPolynomial.X j)) +
          KaehlerDifferential.D k Γ(Y, V) z) ∧
    (∀ u v ω, KaehlerDifferential.D k Γ(Y, V) (buildH hW H U2 hU2 I u v ω) =
      buildPhi hW H U2 hU2 I v ω - buildPhi hW H U2 hU2 I u ω) ∧
    (∀ u v w' ω, buildH hW H U2 hU2 I u v ω + buildH hW H U2 hU2 I v w' ω =
      buildH hW H U2 hU2 I u w' ω) := by
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  let VI := CechDeRham.openInter U I; let V2I := CechDeRham.openInter U2 I
  have hU2_aff : IsAffineOpen V2I :=
    isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I
  let _ := CechDeRham.sectionsAlgebra A2 Y2 V2I; let _ := CechDeRham.sectionsAlgebra k Y VI
  let _ : Algebra Γ(Y2, V2I) Γ(Y, VI) := (redBMap g U2 I).toAlgebra
  let _ : Algebra A2 Γ(Y, VI) := ((algebraMap k Γ(Y, VI)).comp (algebraMap A2 k)).toAlgebra
  have _ : IsScalarTower A2 k Γ(Y, VI) := sections_isScalarTower_left VI
  have _ : IsScalarTower A2 Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isScalarTower_right H hU2_aff (preimage_openInter g U2 I)
  have _ : Algebra.IsPushout A2 k Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isPushout H hU2_aff (preimage_openInter g U2 I)
  let _ := twistedAlgebraK k Γ(Y, VI) p
  let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VI)) hW.char_zero_k
  have _ : IsScalarTower k (Twisted Γ(Y, VI)) Γ(Y, VI) := twistedScalarTowerK hW.char_zero_k
  let _ := twistedAlgebraA2 hW (B2 := Γ(Y2, V2I))
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := Γ(Y, VI)) p
  let _ := twistedAlgebraRed (B2 := Γ(Y2, V2I)) (B := Γ(Y, VI))
  have _ : IsScalarTower A2 k (Twisted Γ(Y, VI)) := twistedScalarTowerA2K p
  have _ : IsScalarTower A2 (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twistedScalarTowerA2B hW
  have _ : Algebra.Smooth A2 Γ(Y2, V2I) := algebra_smooth_sections Y2 ⟨V2I, hU2_aff⟩
  have _ : Algebra.IsPushout A2 k (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twisted_isPushout hW
  refine ⟨fun u ω ↦ ?_, fun u j ↦ ?_, fun u v ω ↦ ?_, fun u v w' ω ↦ ?_⟩
  · exact deRhamAlgDiff_frobLiftPhi hW (fun b' ↦ ⟨b'.val, rfl⟩)
      (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I u) ω
  · rw [twistedEtaleCoords_X]
    obtain ⟨b2, hb2⟩ := pushout_surj Γ(Y2, V2I) hW (buildEta g U2 hη_cov I (MvPolynomial.X j))
    rw [← hb2]
    exact frobLiftPhi_D_lift hW (D_Frel_sections hW VI)
      (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I u)
      (toTwisted Γ(Y2, V2I) b2) b2 rfl
  · exact D_frobLiftH hW (D_Frel_sections hW VI)
      (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts hW H U2 hU2 I v)
      (chosenFrobLifts_red hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I v) ω
  · exact frobLiftH_cocycle hW (chosenFrobLifts hW H U2 hU2 I u)
      (chosenFrobLifts hW H U2 hU2 I v) (chosenFrobLifts hW H U2 hU2 I w')
      (chosenFrobLifts_red hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I v)
      (chosenFrobLifts_red hW H U2 hU2 I w') ω

/-- Naturality (`hφ_nat`, `hh_nat`) of `buildPhi` and `buildH` along inclusions `I ⊆ J`. -/
lemma buildCechCartierAtlas_nat_props (hW : W2Base p A2 k)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) :
    let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
    let VI := CechDeRham.openInter U I; let VJ := CechDeRham.openInter U J
    let _ := CechDeRham.sectionsAlgebra k Y VI; let _ := CechDeRham.sectionsAlgebra k Y VJ
    let _ := twistedAlgebraK k Γ(Y, VI) p; let _ := twistedAlgebraK k Γ(Y, VJ) p
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VI)) hW.char_zero_k
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VJ)) hW.char_zero_k
    have _ := twistedScalarTowerK (k := k) (B := Γ(Y, VI)) hW.char_zero_k
    have _ := twistedScalarTowerK (k := k) (B := Γ(Y, VJ)) hW.char_zero_k
    let rB := CechDeRham.restrictAlgHom k Y (homOfLE (CechDeRham.openInter_antitone U hIJ))
    let rB' := twistedAlgHomK p rB
    (∀ (u : {u // u ∈ I.1}) (ω : Ω[Twisted Γ(Y, VI)⁄k]),
      kaehlerMapAlgHom rB (buildPhi hW H U2 hU2 I u ω) =
        buildPhi hW H U2 hU2 J ⟨u.1, hIJ u.2⟩ (kaehlerMapAlgHom rB' ω)) ∧
    (∀ (u v : {u // u ∈ I.1}) (ω : Ω[Twisted Γ(Y, VI)⁄k]),
      rB (buildH hW H U2 hU2 I u v ω) =
        buildH hW H U2 hU2 J ⟨u.1, hIJ u.2⟩ ⟨v.1, hIJ v.2⟩ (kaehlerMapAlgHom rB' ω)) := by
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  let VI := CechDeRham.openInter U I; let V2I := CechDeRham.openInter U2 I
  let VJ := CechDeRham.openInter U J; let V2J := CechDeRham.openInter U2 J
  have hU2I : IsAffineOpen V2I :=
    isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I
  have hU2J : IsAffineOpen V2J :=
    isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 J
  let _ := CechDeRham.sectionsAlgebra A2 Y2 V2I; let _ := CechDeRham.sectionsAlgebra k Y VI
  let _ : Algebra Γ(Y2, V2I) Γ(Y, VI) := (redBMap g U2 I).toAlgebra
  let _ : Algebra A2 Γ(Y, VI) := ((algebraMap k Γ(Y, VI)).comp (algebraMap A2 k)).toAlgebra
  have _ : IsScalarTower A2 k Γ(Y, VI) := sections_isScalarTower_left VI
  have _ : IsScalarTower A2 Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isScalarTower_right H hU2I (preimage_openInter g U2 I)
  have _ : Algebra.IsPushout A2 k Γ(Y2, V2I) Γ(Y, VI) :=
    sections_isPushout H hU2I (preimage_openInter g U2 I)
  let _ := twistedAlgebraK k Γ(Y, VI) p
  let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VI)) hW.char_zero_k
  have _ : IsScalarTower k (Twisted Γ(Y, VI)) Γ(Y, VI) := twistedScalarTowerK hW.char_zero_k
  let _ := twistedAlgebraA2 hW (B2 := Γ(Y2, V2I))
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := Γ(Y, VI)) p
  let _ := twistedAlgebraRed (B2 := Γ(Y2, V2I)) (B := Γ(Y, VI))
  have _ : IsScalarTower A2 k (Twisted Γ(Y, VI)) := twistedScalarTowerA2K p
  have _ : IsScalarTower A2 (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twistedScalarTowerA2B hW
  have _ : Algebra.Smooth A2 Γ(Y2, V2I) := algebra_smooth_sections Y2 ⟨V2I, hU2I⟩
  have _ : Algebra.IsPushout A2 k (Twisted Γ(Y2, V2I)) (Twisted Γ(Y, VI)) := twisted_isPushout hW
  let _ := CechDeRham.sectionsAlgebra A2 Y2 V2J; let _ := CechDeRham.sectionsAlgebra k Y VJ
  let _ : Algebra Γ(Y2, V2J) Γ(Y, VJ) := (redBMap g U2 J).toAlgebra
  let _ : Algebra A2 Γ(Y, VJ) := ((algebraMap k Γ(Y, VJ)).comp (algebraMap A2 k)).toAlgebra
  have _ : IsScalarTower A2 k Γ(Y, VJ) := sections_isScalarTower_left VJ
  have _ : IsScalarTower A2 Γ(Y2, V2J) Γ(Y, VJ) :=
    sections_isScalarTower_right H hU2J (preimage_openInter g U2 J)
  have _ : Algebra.IsPushout A2 k Γ(Y2, V2J) Γ(Y, VJ) :=
    sections_isPushout H hU2J (preimage_openInter g U2 J)
  let _ := twistedAlgebraK k Γ(Y, VJ) p
  let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VJ)) hW.char_zero_k
  have _ : IsScalarTower k (Twisted Γ(Y, VJ)) Γ(Y, VJ) := twistedScalarTowerK hW.char_zero_k
  let _ := twistedAlgebraA2 hW (B2 := Γ(Y2, V2J))
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := Γ(Y, VJ)) p
  let _ := twistedAlgebraRed (B2 := Γ(Y2, V2J)) (B := Γ(Y, VJ))
  have _ : IsScalarTower A2 k (Twisted Γ(Y, VJ)) := twistedScalarTowerA2K p
  have _ : IsScalarTower A2 (Twisted Γ(Y2, V2J)) (Twisted Γ(Y, VJ)) := twistedScalarTowerA2B hW
  have _ : Algebra.Smooth A2 Γ(Y2, V2J) := algebra_smooth_sections Y2 ⟨V2J, hU2J⟩
  have _ : Algebra.IsPushout A2 k (Twisted Γ(Y2, V2J)) (Twisted Γ(Y, VJ)) := twisted_isPushout hW
  let g2 := CechDeRham.restrictAlgHom A2 Y2 (homOfLE (CechDeRham.openInter_antitone U2 hIJ))
  let g2' := twistedAlgHomA2 hW g2
  let g1 := CechDeRham.restrictAlgHom k Y (homOfLE (CechDeRham.openInter_antitone U hIJ))
  let g1' := twistedAlgHomK p g1
  refine ⟨fun u ω ↦ ?_, fun u v ω ↦ ?_⟩
  · exact frobLiftPhi_natural hW (D_Frel_sections hW (CechDeRham.openInter U I))
      (D_Frel_sections hW (CechDeRham.openInter U J))
      (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I u)
      (chosenFrobLifts hW H U2 hU2 J ⟨u.1, hIJ u.2⟩)
      (chosenFrobLifts_red hW H U2 hU2 J ⟨u.1, hIJ u.2⟩)
      g2' g1' (fun x ↦ Twisted.ext (redBMap_nat g U2 hIJ x.val))
      g2 g1 (fun x ↦ redBMap_nat g U2 hIJ x)
      (fun x ↦ chosenFrobLifts_nat hW H U2 hU2 hIJ u x) ω
  · exact frobLiftH_natural hW
      (chosenFrobLifts hW H U2 hU2 I u) (chosenFrobLifts hW H U2 hU2 I v)
      (chosenFrobLifts_red hW H U2 hU2 I u) (chosenFrobLifts_red hW H U2 hU2 I v)
      (chosenFrobLifts hW H U2 hU2 J ⟨u.1, hIJ u.2⟩)
      (chosenFrobLifts hW H U2 hU2 J ⟨v.1, hIJ v.2⟩)
      (chosenFrobLifts_red hW H U2 hU2 J ⟨u.1, hIJ u.2⟩)
      (chosenFrobLifts_red hW H U2 hU2 J ⟨v.1, hIJ v.2⟩)
      g2' g1' (fun x ↦ Twisted.ext (redBMap_nat g U2 hIJ x.val))
      g2 g1 (fun x ↦ redBMap_nat g U2 hIJ x)
      (fun x ↦ chosenFrobLifts_nat hW H U2 hU2 hIJ u x)
      (fun x ↦ chosenFrobLifts_nat hW H U2 hU2 hIJ v x)
      (fun b' ↦ map_pow g1 b'.val p) ω

/-- Assemble `CechCartierAtlas` on `Y` for an invertible sheaf `L` from a `W2Base` lifting
`Y₂ / Spec A₂` and a good affine cover `U₂`. -/
noncomputable def buildCechCartierAtlas (hW : W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (hη_cov : ∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale)
    (L : InvertibleSheaf Y) :
    CechCartier.CechCartierAtlas k p d N :=
  { hk := hW.char_zero_k
    hdp := hdp
    B := fun I ↦ Γ(Y, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    B' := fun I ↦ Twisted Γ(Y, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    instCommRingB := fun _ ↦ inferInstance
    instCommRingB' := fun _ ↦ inferInstance
    instAlgebraKB := fun I ↦
      CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    instAlgebraKB' := fun I ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
      twistedAlgebraK k Γ(Y, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I) p
    instAlgebraB'B := fun I ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
      twistedAlgebraB'B hW.char_zero_k
    instScalarTower := fun I ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
      twistedScalarTowerK hW.char_zero_k
    resB := fun hIJ ↦
      CechDeRham.restrictAlgHom k Y
        (homOfLE (CechDeRham.openInter_antitone (fun u ↦ g ⁻¹ᵁ U2 u) hIJ))
    resB' := fun {I J} hIJ ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) J)
      twistedAlgHomK p
        (CechDeRham.restrictAlgHom k Y
          (homOfLE (CechDeRham.openInter_antitone (fun u ↦ g ⁻¹ᵁ U2 u) hIJ)))
    resB_id := fun I x ↦ by
      change Y.presheaf.map (𝟙 (op (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I))) x = x
      rw [Y.presheaf.map_id]; rfl
    resB_comp := fun hIJ hJK x ↦ by
      change Y.presheaf.map _ x = Y.presheaf.map _ (Y.presheaf.map _ x)
      rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl
    resB'_id := fun I x ↦ Twisted.ext <| by
      change Y.presheaf.map (𝟙 (op (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I))) x.val = x.val
      rw [Y.presheaf.map_id]; rfl
    resB'_comp := fun hIJ hJK x ↦ Twisted.ext <| by
      change Y.presheaf.map _ x.val = Y.presheaf.map _ (Y.presheaf.map _ x.val)
      rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl
    res_comm := fun hIJ b' ↦ by
      change Y.presheaf.map _ (b'.val ^ p) = (Y.presheaf.map _ b'.val) ^ p
      exact map_pow _ _ _
    w := fun I ↦ toTwisted Γ(Y, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    hw := fun I c ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
      toTwisted_algebraMap_k c
    hF := fun _ _ ↦ rfl
    η := buildEta g U2 hη_cov
    hη := buildEta_etale hW H U2 hU2 hη_cov
    φ := buildPhi hW H U2 hU2
    h := buildH hW H U2 hU2
    hφ_d := fun I ↦ (buildCechCartierAtlas_local_props hW H U2 hU2 hη_cov I).1
    hφ_coord := fun I ↦ (buildCechCartierAtlas_local_props hW H U2 hU2 hη_cov I).2.1
    hD_h := fun I ↦ (buildCechCartierAtlas_local_props hW H U2 hU2 hη_cov I).2.2.1
    hh_cocycle := fun I ↦ (buildCechCartierAtlas_local_props hW H U2 hU2 hη_cov I).2.2.2
    hφ_nat := fun hIJ ↦ (buildCechCartierAtlas_nat_props hW H U2 hU2 hIJ).1
    hh_nat := fun hIJ ↦ (buildCechCartierAtlas_nat_props hW H U2 hU2 hIJ).2
    M := fun I ↦ TwistedMod Γ(L.obj, CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I)
    instAddCommGroupM := fun _ ↦ inferInstance
    instModuleM := fun _ ↦ inferInstance
    resM := fun hIJ ↦
      { toFun := fun m ↦ ⟨L.obj.presheaf.map
          (homOfLE (CechDeRham.openInter_antitone (fun u ↦ g ⁻¹ᵁ U2 u) hIJ)).op m.val⟩
        map_zero' := TwistedMod.ext (map_zero (L.obj.presheaf.map _).hom)
        map_add' := fun m₁ m₂ ↦
          TwistedMod.ext (map_add (L.obj.presheaf.map _).hom m₁.val m₂.val) }
    resM_smul := fun hIJ b' m ↦ TwistedMod.ext (L.obj.map_smul _ b'.val m.val)
    resM_id := fun I m ↦ TwistedMod.ext <| by
      change L.obj.presheaf.map (𝟙 (op (CechDeRham.openInter (fun u ↦ g ⁻¹ᵁ U2 u) I))) m.val =
        m.val
      rw [L.obj.presheaf.map_id]; rfl
    resM_comp := fun hIJ hJK m ↦ TwistedMod.ext <| by
      change L.obj.presheaf.map _ m.val = L.obj.presheaf.map _ (L.obj.presheaf.map _ m.val)
      rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp]; rfl }

/-- Canonical additive homomorphism reindexing the left `Module R Ω` instance of `Ω ⊗[R] N` when
two instances have identical scalar multiplication. -/
noncomputable def tensorLeftModuleHom {R Ω N : Type u} [CommRing R] [AddCommGroup Ω]
    [AddCommGroup N] [Module R N] (m₁ m₂ : Module R Ω)
    (hsmul : ∀ (r : R) (ω : Ω),
      @HSMul.hSMul R Ω Ω (@instHSMul R Ω m₁.toSMul) r ω =
        @HSMul.hSMul R Ω Ω (@instHSMul R Ω m₂.toSMul) r ω) :
    (let _ : Module R Ω := m₁; Ω ⊗[R] N) →+ (let _ : Module R Ω := m₂; Ω ⊗[R] N) :=
  let T₂ := let _ : Module R Ω := m₂; Ω ⊗[R] N
  let _ : AddCommGroup T₂ := let _ : Module R Ω := m₂; inferInstance
  let _ : Module R T₂ := let _ : Module R Ω := m₂; inferInstance
  let tmul₂ : Ω → N → T₂ := fun ω n ↦ let _ : Module R Ω := m₂; ω ⊗ₜ[R] n
  let _ : Module R Ω := m₁
  (TensorProduct.lift
    ({ toFun := fun ω ↦
        ({ toFun := tmul₂ ω
           map_add' := fun n₁ n₂ ↦ let _ : Module R Ω := m₂; TensorProduct.tmul_add ω n₁ n₂
           map_smul' := fun r n ↦ let _ : Module R Ω := m₂; TensorProduct.tmul_smul r ω n } :
          N →ₗ[R] T₂)
       map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun n ↦
         let _ : Module R Ω := m₂; TensorProduct.add_tmul ω₁ ω₂ n
       map_smul' := fun r ω ↦ LinearMap.ext fun n ↦ by
         change tmul₂ (@HSMul.hSMul R Ω Ω (@instHSMul R Ω m₁.toSMul) r ω) n = r • tmul₂ ω n
         rw [hsmul r ω]
         exact let _ : Module R Ω := m₂; TensorProduct.smul_tmul' r ω n } :
      Ω →ₗ[R] N →ₗ[R] T₂)).toAddMonoidHom

@[simp]
lemma tensorLeftModuleHom_tmul {R Ω N : Type u} [CommRing R] [AddCommGroup Ω]
    [AddCommGroup N] [Module R N] (m₁ m₂ : Module R Ω)
    (hsmul : ∀ (r : R) (ω : Ω),
      @HSMul.hSMul R Ω Ω (@instHSMul R Ω m₁.toSMul) r ω =
        @HSMul.hSMul R Ω Ω (@instHSMul R Ω m₂.toSMul) r ω) (ω : Ω) (n : N) :
    tensorLeftModuleHom m₁ m₂ hsmul (let _ : Module R Ω := m₁; ω ⊗ₜ[R] n) =
      (let _ : Module R Ω := m₂; ω ⊗ₜ[R] n) := rfl

/-- Canonical `AddEquiv` between tensor products over two `Module R Ω` instances with identical
scalar multiplication. -/
noncomputable def tensorLeftModuleEquiv {R Ω N : Type u} [CommRing R] [AddCommGroup Ω]
    [AddCommGroup N] [Module R N] (m₁ m₂ : Module R Ω)
    (hsmul : ∀ (r : R) (ω : Ω),
      @HSMul.hSMul R Ω Ω (@instHSMul R Ω m₁.toSMul) r ω =
        @HSMul.hSMul R Ω Ω (@instHSMul R Ω m₂.toSMul) r ω) :
    (let _ : Module R Ω := m₁; Ω ⊗[R] N) ≃+ (let _ : Module R Ω := m₂; Ω ⊗[R] N) :=
  let fwd := tensorLeftModuleHom m₁ m₂ hsmul
  let bwd := tensorLeftModuleHom m₂ m₁ fun r ω ↦ (hsmul r ω).symm
  AddEquiv.mk
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ by
        let _ : Module R Ω := m₁
        induction x using TensorProduct.inductionOn with
        | tmul ω n => exact (tensorLeftModuleHom_tmul m₂ m₁ _ ω n).trans rfl
        | add x₁ x₂ h₁ h₂ => rw [fwd.map_add, bwd.map_add, h₁, h₂]
      right_inv := fun x ↦ by
        let _ : Module R Ω := m₂
        induction x using TensorProduct.inductionOn with
        | tmul ω n => exact (tensorLeftModuleHom_tmul m₁ m₂ _ ω n).trans rfl
        | add x₁ x₂ h₁ h₂ => rw [bwd.map_add, fwd.map_add, h₁, h₂] }
    fwd.map_add

/-- Transfer acyclicity of `D.L.colComplex a` to cohomology of `M` for abstract `D`. -/
lemma orderedCech_acyclicAt_L_iff {N : ℕ} (D : CechCartier.CechCartierAtlas k p d N)
    {X : Scheme.{u}} (U : Fin N → X.Opens)
    (hU : ∀ I : CechCartier.Idx N, IsAffineOpen (CechDeRham.openInter U I))
    (hcover : ⨆ i : Fin N, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (a : ℕ)
    (e : ∀ I : CechCartier.Idx N,
      (let _ := D.instCommRingB I; let _ := D.instCommRingB' I
       let _ := D.instAlgebraKB I; let _ := D.instAlgebraB'B I
       let _ := D.instAddCommGroupM I; let _ := D.instModuleM I
       (⋀[D.B I]^a Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) ≃+ Γ(M, CechDeRham.openInter U I))
    (he : ∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (x),
      e J (D.resL hIJ a x) =
        M.presheaf.map (homOfLE (CechDeRham.openInter_antitone U hIJ)).op (e I x)) (b : ℕ) :
    (D.L.colComplex a).AcyclicAt b ↔ Subsingleton (Scheme.Modules.Cohomology M b) :=
  CechDeRham.orderedCech_acyclicAt_iff_subsingleton_cohomology U hU hcover M
    (fun I ↦
      let _ := D.instCommRingB I; let _ := D.instCommRingB' I
      let _ := D.instAlgebraKB I; let _ := D.instAlgebraB'B I
      let _ := D.instAddCommGroupM I; let _ := D.instModuleM I
      (⋀[D.B I]^a Ω[D.B I⁄k]) ⊗[D.B' I] D.M I)
    (fun hIJ ↦ D.resL hIJ a) e he (D.L.colComplex a)
    (fun _ ↦ AddEquiv.refl _) (fun _ _ _ ↦ rfl) b

/-- Transfer acyclicity of `D.K.colComplex a` to cohomology of `M` for abstract `D`. -/
lemma orderedCech_acyclicAt_K_iff {N : ℕ} (D : CechCartier.CechCartierAtlas k p d N)
    {X : Scheme.{u}} (U : Fin N → X.Opens)
    (hU : ∀ I : CechCartier.Idx N, IsAffineOpen (CechDeRham.openInter U I))
    (hcover : ⨆ i : Fin N, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (a : ℕ)
    (e : ∀ I : CechCartier.Idx N,
      (let _ := D.instCommRingB' I; let _ := D.instAlgebraKB' I
       let _ := D.instAddCommGroupM I; let _ := D.instModuleM I
       (⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) ≃+ Γ(M, CechDeRham.openInter U I))
    (he : ∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1) (x),
      e J (D.resK hIJ a x) =
        M.presheaf.map (homOfLE (CechDeRham.openInter_antitone U hIJ)).op (e I x)) (b : ℕ) :
    (D.K.colComplex a).AcyclicAt b ↔ Subsingleton (Scheme.Modules.Cohomology M b) :=
  CechDeRham.orderedCech_acyclicAt_iff_subsingleton_cohomology U hU hcover M
    (fun I ↦
      let _ := D.instCommRingB' I; let _ := D.instAlgebraKB' I
      let _ := D.instAddCommGroupM I; let _ := D.instModuleM I
      (⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I)
    (fun hIJ ↦ D.resK hIJ a) e he (D.K.colComplex a)
    (fun _ ↦ AddEquiv.refl _) (fun _ _ _ ↦ rfl) b

/-- Identify the `a`-th column of `(buildCechCartierAtlas ...).L` with the ordered Čech complex of
`Ω^a_{Y/k} ⊗ L^{⊗p}` to transfer vanishing of `H^b` to acyclicity at `b`. -/
lemma acyclicAt_L_col (hW : W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y ↘ Spec (.of k))] [Smooth (Y2 ↘ Spec (.of A2))]
    [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (hcover : ⨆ u, g ⁻¹ᵁ U2 u = ⊤)
    (hη_cov : ∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale)
    (L : InvertibleSheaf Y)
    (hs_cov : ∀ u, ∃ s : Γ(L.obj, g ⁻¹ᵁ U2 u), L.obj.IsNowhereVanishing s)
    (a b : ℕ)
    (hsub : Subsingleton (Scheme.Modules.Cohomology
      (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (L.npow p).obj) b)) :
    ((buildCechCartierAtlas hW hdp H U2 hU2 hη_cov L).L.colComplex a).AcyclicAt b := by
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A2 k))) :=
    IsClosedImmersion.spec_of_surjective _ hW.red_surj
  have _ : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  have hU_aff : ∀ I, IsAffineOpen (CechDeRham.openInter U I) := fun I ↦
    preimage_openInter g U2 I ▸
      (isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I).preimage g
  have hlocI : ∀ I : CechCartier.Idx N,
      ∃ s : Γ(L.obj, CechDeRham.openInter U I), L.obj.IsNowhereVanishing s := fun I ↦ by
    let u0 := I.2.choose
    have hu0 : u0 ∈ I.1 := I.2.choose_spec
    have hle : CechDeRham.openInter U I ≤ U u0 := Finset.inf_le (f := U) hu0
    obtain ⟨s0, hs0⟩ := hs_cov u0
    exact ⟨L.obj.presheaf.map (homOfLE hle).op s0, hs0.map (homOfLE hle)⟩
  let D := buildCechCartierAtlas hW hdp H U2 hU2 hη_cov L
  let M := CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (L.npow p).obj
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj Y _ _
  have hpI : ∀ I : CechCartier.Idx N, (p : Γ(Y, CechDeRham.openInter U I)) = 0 := fun I ↦ by
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
    rw [← map_natCast (algebraMap k Γ(Y, CechDeRham.openInter U I)), hW.char_zero_k, map_zero]
  let eI : ∀ I : CechCartier.Idx N,
      (let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
       let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, CechDeRham.openInter U I)) hW.char_zero_k
       (⋀[Γ(Y, CechDeRham.openInter U I)]^a Ω[Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
         Twisted Γ(Y, CechDeRham.openInter U I)] TwistedMod Γ(L.obj, CechDeRham.openInter U I)) ≃+
        Γ(M, CechDeRham.openInter U I) :=
    fun I ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
      let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, CechDeRham.openInter U I)) hW.char_zero_k
      (tensorLeftModuleEquiv inferInstance
        (Module.compHom _ (twistedRelFrob Γ(Y, CechDeRham.openInter U I) (hpI I)))
        (fun r ω ↦ algebraMap_smul Γ(Y, CechDeRham.openInter U I) r ω)).trans <|
        (frobFormTensorEquiv L (hpI I) (hlocI I) (⋀[Γ(Y, CechDeRham.openInter U I)]^a
          Ω[Γ(Y, CechDeRham.openInter U I)⁄k])).trans
          (CechDeRham.deRhamTensorSectionsEquiv k Y ⟨CechDeRham.openInter U I, hU_aff I⟩ a
            (L.npow p).obj).toAddEquiv
  have heI : ∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1)
      (x : let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
           let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, CechDeRham.openInter U I)) hW.char_zero_k
           (⋀[Γ(Y, CechDeRham.openInter U I)]^a Ω[Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
             Twisted Γ(Y, CechDeRham.openInter U I)]
             TwistedMod Γ(L.obj, CechDeRham.openInter U I)),
      eI J (D.resL hIJ a x) =
        M.presheaf.map (homOfLE (CechDeRham.openInter_antitone U hIJ)).op (eI I x) := by
    intro I J hIJ x
    let VI := CechDeRham.openInter U I; let VJ := CechDeRham.openInter U J
    let _ := CechDeRham.sectionsAlgebra k Y VI; let _ := CechDeRham.sectionsAlgebra k Y VJ
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VI)) hW.char_zero_k
    let _ := twistedAlgebraB'B (k := k) (B := Γ(Y, VJ)) hW.char_zero_k
    let rL : ((⋀[Γ(Y, VI)]^a Ω[Γ(Y, VI)⁄k]) ⊗[Twisted Γ(Y, VI)] TwistedMod Γ(L.obj, VI)) →+
        ((⋀[Γ(Y, VJ)]^a Ω[Γ(Y, VJ)⁄k]) ⊗[Twisted Γ(Y, VJ)] TwistedMod Γ(L.obj, VJ)) :=
      D.resL hIJ a
    change eI J (rL x) = _
    induction x using TensorProduct.inductionOn with
    | tmul ω m =>
      have hr : rL (ω ⊗ₜ[Twisted Γ(Y, VI)] m) =
          CechCartier.extFormHom
            (CechDeRham.restrictAlgHom k Y (homOfLE (CechDeRham.openInter_antitone U hIJ))) a ω
            ⊗ₜ[Twisted Γ(Y, VJ)]
            TwistedMod.mk (L.obj.presheaf.map
              (homOfLE (CechDeRham.openInter_antitone U hIJ)).op m.val) :=
        D.resL_tmul hIJ a ω m
      refine (congrArg (eI J) hr).trans ?_
      let inc : VJ ⟶ VI := homOfLE (CechDeRham.openInter_antitone U hIJ)
      exact (congrArg (CechDeRham.deRhamTensorSectionsEquiv k Y ⟨VJ, hU_aff J⟩ a (L.npow p).obj)
        (congrArg (fun s ↦ CechCartier.extFormHom (CechDeRham.restrictAlgHom k Y inc) a ω ⊗ₜ[
          Γ(Y, VJ)] s) (InvertibleSheaf.map_npowSection L p inc m.val).symm)).trans
        (CechDeRham.deRhamTensorSectionsEquiv_restrict_tmul k Y (U := ⟨VI, hU_aff I⟩)
          (V := ⟨VJ, hU_aff J⟩) inc a (L.npow p).obj ω
          (InvertibleSheaf.npowSection L p VI m.val)).symm
    | add x₁ x₂ h₁ h₂ =>
      exact (congrArg (eI J) (rL.map_add x₁ x₂)).trans (((eI J).map_add _ _).trans
        ((congrArg₂ (· + ·) h₁ h₂).trans ((map_add (M.presheaf.map _).hom _ _).symm.trans
          (congrArg (M.presheaf.map _).hom ((eI I).map_add x₁ x₂).symm))))
  exact (orderedCech_acyclicAt_L_iff D U hU_aff hcover M a eI heI b).mpr hsub

/-- Identify the `a`-th column of `(buildCechCartierAtlas ...).K` with the ordered Čech complex of
`Ω^a_{Y/k} ⊗ L` to transfer acyclicity at `b` to vanishing of `H^b`. -/
lemma subsingleton_of_acyclicAt_K_col (hW : W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [Smooth (Y ↘ Spec (.of k))] [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    {N : ℕ} (U2 : Fin N → Y2.Opens) (hU2 : ∀ u, IsAffineOpen (U2 u))
    (hcover : ⨆ u, g ⁻¹ᵁ U2 u = ⊤)
    (hη_cov : ∀ u, ∃ η : PolyAlgHom k d Y (g ⁻¹ᵁ U2 u), η.IsEtale)
    (L : InvertibleSheaf Y) (a b : ℕ)
    (hK : ((buildCechCartierAtlas hW hdp H U2 hU2 hη_cov L).K.colComplex a).AcyclicAt b) :
    Subsingleton (Scheme.Modules.Cohomology
      (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ L.obj) b) := by
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A2 k))) :=
    IsClosedImmersion.spec_of_surjective _ hW.red_surj
  have _ : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  let U : Fin N → Y.Opens := fun u ↦ g ⁻¹ᵁ U2 u
  have hU_aff : ∀ I, IsAffineOpen (CechDeRham.openInter U I) := fun I ↦
    preimage_openInter g U2 I ▸
      (isAffineOpen_openInter_of_separated (Y2 ↘ Spec (.of A2)) U2 hU2 I).preimage g
  let D := buildCechCartierAtlas hW hdp H U2 hU2 hη_cov L
  let M := CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ L.obj
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj Y _ _
  let eTw : ∀ I : CechCartier.Idx N,
      (let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
       (⋀[Γ(Y, CechDeRham.openInter U I)]^a Ω[Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
         Γ(Y, CechDeRham.openInter U I)] Γ(L.obj, CechDeRham.openInter U I)) ≃+
      (let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
       let _ := twistedAlgebraK k Γ(Y, CechDeRham.openInter U I) p
       (⋀[Twisted Γ(Y, CechDeRham.openInter U I)]^a
          Ω[Twisted Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
         Twisted Γ(Y, CechDeRham.openInter U I)] TwistedMod Γ(L.obj, CechDeRham.openInter U I)) :=
    fun I ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
      tensorSemilinEquiv (extPowerTwistedEquiv k (Γ(Y, CechDeRham.openInter U I)) p a)
        (toTwistedMod (B := Γ(Y, CechDeRham.openInter U I))
          (M := Γ(L.obj, CechDeRham.openInter U I)))
  let eI : ∀ I : CechCartier.Idx N,
      (let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
       let _ := twistedAlgebraK k Γ(Y, CechDeRham.openInter U I) p
       (⋀[Twisted Γ(Y, CechDeRham.openInter U I)]^a
          Ω[Twisted Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
         Twisted Γ(Y, CechDeRham.openInter U I)] TwistedMod Γ(L.obj, CechDeRham.openInter U I)) ≃+
        Γ(M, CechDeRham.openInter U I) :=
    fun I ↦
      let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
      (eTw I).symm.trans
        (CechDeRham.deRhamTensorSectionsEquiv k Y ⟨CechDeRham.openInter U I, hU_aff I⟩ a
          L.obj).toAddEquiv
  have heI : ∀ {I J : CechCartier.Idx N} (hIJ : I.1 ⊆ J.1)
      (x : let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
           let _ := twistedAlgebraK k Γ(Y, CechDeRham.openInter U I) p
           (⋀[Twisted Γ(Y, CechDeRham.openInter U I)]^a
              Ω[Twisted Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
             Twisted Γ(Y, CechDeRham.openInter U I)]
             TwistedMod Γ(L.obj, CechDeRham.openInter U I)),
      eI J (D.resK hIJ a x) =
        M.presheaf.map (homOfLE (CechDeRham.openInter_antitone U hIJ)).op (eI I x) := by
    intro I J hIJ x
    let VI := CechDeRham.openInter U I; let VJ := CechDeRham.openInter U J
    let inc : VJ ⟶ VI := homOfLE (CechDeRham.openInter_antitone U hIJ)
    let _ := CechDeRham.sectionsAlgebra k Y VI; let _ := CechDeRham.sectionsAlgebra k Y VJ
    let _ := twistedAlgebraK k Γ(Y, VI) p; let _ := twistedAlgebraK k Γ(Y, VJ) p
    let rK : ((⋀[Twisted Γ(Y, VI)]^a Ω[Twisted Γ(Y, VI)⁄k]) ⊗[Twisted Γ(Y, VI)]
          TwistedMod Γ(L.obj, VI)) →+
        ((⋀[Twisted Γ(Y, VJ)]^a Ω[Twisted Γ(Y, VJ)⁄k]) ⊗[Twisted Γ(Y, VJ)]
          TwistedMod Γ(L.obj, VJ)) := D.resK hIJ a
    change eI J (rK x) = _
    obtain ⟨y, rfl⟩ := (eTw I).surjective x
    induction y using TensorProduct.inductionOn with
    | tmul ω s =>
      let ω' : ⋀[Twisted Γ(Y, VI)]^a Ω[Twisted Γ(Y, VI)⁄k] := extPowerTwistedEquiv k Γ(Y, VI) p a ω
      let m' : TwistedMod Γ(L.obj, VI) := TwistedMod.mk s
      let sJ : Γ(L.obj, VJ) := L.obj.presheaf.map inc.op s
      let ωJ : ⋀[Γ(Y, VJ)]^a Ω[Γ(Y, VJ)⁄k] :=
        CechCartier.extFormHom (CechDeRham.restrictAlgHom k Y inc) a ω
      have he1 : eTw I (ω ⊗ₜ[Γ(Y, VI)] s) = ω' ⊗ₜ[Twisted Γ(Y, VI)] m' := rfl
      have hrK : rK (ω' ⊗ₜ[Twisted Γ(Y, VI)] m') =
          CechCartier.extFormHom (twistedAlgHomK p (CechDeRham.restrictAlgHom k Y inc)) a ω' ⊗ₜ[
            Twisted Γ(Y, VJ)] TwistedMod.mk sJ := D.resK_tmul hIJ a ω' m'
      have hnat : CechCartier.extFormHom (twistedAlgHomK p (CechDeRham.restrictAlgHom k Y inc))
          a ω' = extPowerTwistedEquiv k Γ(Y, VJ) p a ωJ :=
        extPowerTwistedEquiv_natural (CechDeRham.restrictAlgHom k Y inc) a ω
      have hresK : rK (eTw I (ω ⊗ₜ[Γ(Y, VI)] s)) = eTw J (ωJ ⊗ₜ[Γ(Y, VJ)] sJ) :=
        (congrArg rK he1).trans <| hrK.trans <|
          congrArg (fun z ↦ z ⊗ₜ[Twisted Γ(Y, VJ)] TwistedMod.mk sJ) hnat
      refine (congrArg (eI J) hresK).trans ?_
      let dI := CechDeRham.deRhamTensorSectionsEquiv k Y ⟨VI, hU_aff I⟩ a L.obj
      let dJ := CechDeRham.deRhamTensorSectionsEquiv k Y ⟨VJ, hU_aff J⟩ a L.obj
      have hJ : eI J (eTw J (ωJ ⊗ₜ[Γ(Y, VJ)] sJ)) = dJ (ωJ ⊗ₜ[Γ(Y, VJ)] sJ) :=
        congrArg dJ ((eTw J).symm_apply_apply (ωJ ⊗ₜ[Γ(Y, VJ)] sJ))
      have hI : eI I (eTw I (ω ⊗ₜ[Γ(Y, VI)] s)) = dI (ω ⊗ₜ[Γ(Y, VI)] s) :=
        congrArg dI ((eTw I).symm_apply_apply (ω ⊗ₜ[Γ(Y, VI)] s))
      exact hJ.trans <|
        (CechDeRham.deRhamTensorSectionsEquiv_restrict_tmul k Y (U := ⟨VI, hU_aff I⟩)
          (V := ⟨VJ, hU_aff J⟩) inc a L.obj ω s).symm.trans
          (congrArg (M.presheaf.map _).hom hI.symm)
    | add y₁ y₂ h₁ h₂ =>
      exact (congrArg (fun z ↦ eI J (rK z)) ((eTw I).map_add y₁ y₂)).trans <|
        (congrArg (eI J) (rK.map_add _ _)).trans <| ((eI J).map_add _ _).trans <|
          (congrArg₂ (· + ·) h₁ h₂).trans <| (map_add (M.presheaf.map _).hom _ _).symm.trans <|
            congrArg (M.presheaf.map _).hom <| ((eI I).map_add _ _).symm.trans <|
              congrArg (eI I) ((eTw I).map_add y₁ y₂).symm
  exact (orderedCech_acyclicAt_K_iff D U hU_aff hcover M a eI heI b).mp hK

/-- **Single Deligne–Illusie Frobenius descent step**: if `H^b(Y, Ω^a_{Y/k} ⊗ L^{⊗p}) = 0` for
all `a + b = m`, then `H^b(Y, Ω^a_{Y/k} ⊗ L) = 0` for all `a + b = m`. -/
theorem akizuki_nakano_step (hW : W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [CompactSpace Y]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    (L : InvertibleSheaf Y) (m : ℕ)
    (hLp : ∀ a b, a + b = m →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (L.npow p).obj) b)) :
    ∀ a b, a + b = m →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ L.obj) b) := by
  have _ : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  obtain ⟨N, U2, hU2, hcover, hη_cov, hs_cov⟩ := exists_good_w2_cover (d := d) hW H L
  let D := buildCechCartierAtlas hW hdp H U2 hU2 hη_cov L
  have hL_acyc : ∀ a b, a + b = m → (D.L.colComplex a).AcyclicAt b := fun a b hab ↦
    acyclicAt_L_col hW hdp H U2 hU2 hcover hη_cov L hs_cov a b (hLp a b hab)
  have hK_acyc : ∀ a b, a + b = m → (D.K.colComplex a).AcyclicAt b :=
    D.acyclicAt_K_col_of_L_cols m hL_acyc
  intro a b hab
  exact subsingleton_of_acyclicAt_K_col hW hdp H U2 hU2 hcover hη_cov L a b (hK_acyc a b hab)

/-- Above the relative dimension `d`, `H^b(Y, Ω^a_{Y/k} ⊗ F) = 0` for every quasi-coherent `F`
and every degree `b`. -/
lemma subsingleton_cohomology_exteriorDiff_of_lt {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [CompactSpace Y] (F : Y.Modules) [F.IsQuasicoherent] {a : ℕ} (hda : d < a) (b : ℕ) :
    Subsingleton (Scheme.Modules.Cohomology
      (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ F) b) := by
  have _ : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  have hpt : ∀ y : Y, ∃ W : Y.affineOpens, y ∈ W.1 ∧
      ∃ η : PolyAlgHom k d Y W.1, η.IsEtale := fun y ↦ by
    obtain ⟨W, hyW, hstd⟩ :=
      TauCeti.AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension k d (X := Y) y
    obtain ⟨φ, hφC, hφ_et⟩ := hstd.exists_etale_mvPolynomial
    let _ := CechDeRham.sectionsAlgebra k Y W.1
    exact ⟨W, hyW, ⟨{ φ with commutes' := fun c ↦ congrArg (fun h ↦ h c) hφC }, hφ_et⟩⟩
  choose W_pt hyW hη_pt using hpt
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Y ↦ ((W_pt y).1 : Set Y)) (fun y ↦ (W_pt y).1.isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyW y⟩)
  let eFin : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let U : Fin S.card → Y.Opens := fun u ↦ (W_pt (eFin u).1).1
  have hU_aff : ∀ I, IsAffineOpen (CechDeRham.openInter U I) :=
    isAffineOpen_openInter_of_separated (Y ↘ Spec (.of k)) U fun u ↦ (W_pt (eFin u).1).2
  have hcover : ⨆ u, U u = ⊤ := top_unique fun y _ ↦ by
    have hyS : y ∈ ⋃ z ∈ S, ((W_pt z).1 : Set Y) := hS (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hyS
    obtain ⟨z, hzS, hyz⟩ := hyS
    exact Opens.mem_iSup.mpr ⟨eFin.symm ⟨z, hzS⟩, by simpa [U] using hyz⟩
  let M := CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ F
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj Y _ _
  have hsubI : ∀ I : CechCartier.Idx S.card, Subsingleton Γ(M, CechDeRham.openInter U I) := by
    intro I
    let u0 := I.2.choose
    have hu0 : u0 ∈ I.1 := I.2.choose_spec
    let _ := CechDeRham.sectionsAlgebra k Y (U u0)
    let _ := CechDeRham.sectionsAlgebra k Y (CechDeRham.openInter U I)
    obtain ⟨η0, hη0⟩ := hη_pt (eFin u0).1
    have hle : CechDeRham.openInter U I ≤ U u0 := Finset.inf_le (f := U) hu0
    let res := CechDeRham.restrictAlgHom k Y (homOfLE hle)
    have hres_et : res.toRingHom.Etale :=
      restrict_ringHom_etale (U := W_pt (eFin u0).1)
        (V := ⟨CechDeRham.openInter U I, hU_aff I⟩) (homOfLE hle)
    have hsubExt : Subsingleton
        (⋀[Γ(Y, CechDeRham.openInter U I)]^a Ω[Γ(Y, CechDeRham.openInter U I)⁄k]) :=
      subsingleton_exteriorPower_of_etale_of_lt (res.comp η0)
        (RingHom.Etale.stableUnderComposition _ _ hη0 hres_et) hda
    have hsubTens : Subsingleton
        ((⋀[Γ(Y, CechDeRham.openInter U I)]^a Ω[Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[
          Γ(Y, CechDeRham.openInter U I)] Γ(F, CechDeRham.openInter U I)) := by
      refine ⟨fun x y ↦ ?_⟩
      have hx0 : ∀ z : (⋀[Γ(Y, CechDeRham.openInter U I)]^a
          Ω[Γ(Y, CechDeRham.openInter U I)⁄k]) ⊗[Γ(Y, CechDeRham.openInter U I)]
          Γ(F, CechDeRham.openInter U I), z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul ω s => rw [Subsingleton.elim ω 0, TensorProduct.zero_tmul]
        | add z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [hx0 x, hx0 y]
    exact (CechDeRham.deRhamTensorSectionsEquiv k Y ⟨CechDeRham.openInter U I, hU_aff I⟩ a
      F).toEquiv.subsingleton_congr.mp hsubTens
  let zeroC : CochainComplex0.{u} :=
    { X := fun n ↦ (Fin (n + 1) ↪o Fin S.card) → PUnit.{u + 1}
      instAddCommGroup := fun _ ↦ inferInstance
      d := fun _ ↦ 0
      d_comp_d := fun _ _ ↦ rfl }
  have hzero_acyc : zeroC.AcyclicAt b := by
    cases b with
    | zero => intro x _; exact Subsingleton.elim x 0
    | succ n => intro x _; exact ⟨0, Subsingleton.elim _ _⟩
  exact (CechDeRham.orderedCech_acyclicAt_iff_subsingleton_cohomology U hU_aff hcover M
    (fun _ ↦ PUnit.{u + 1}) (fun _ ↦ 0)
    (fun I ↦ AddEquiv.mk ⟨fun _ ↦ 0, fun _ ↦ PUnit.unit, fun _ ↦ rfl,
      fun s ↦ (hsubI I).elim 0 s⟩ (fun _ _ ↦ (add_zero _).symm))
    (fun _ _ ↦ (hsubI _).elim _ _) zeroC
    (fun _ ↦ AddEquiv.refl _) (fun _ _ _ ↦ rfl) b).mp hzero_acyc

/-- **Deligne–Illusie Akizuki–Nakano Vanishing**: if `Y / Spec k` is smooth proper of relative
dimension `d < p` lifting smoothly to `Y₂ / Spec A₂` (`W2Base p A2 k`), and `A` satisfies
asymptotic Serre vanishing for `Ω^a_{Y/k} ⊗ A^{⊗n}`, then `H^b(Y, Ω^a_{Y/k} ⊗ A) = 0` for all
`a + b > d`. -/
theorem akizuki_nakano_of_w2_lift (hW : W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    (A : InvertibleSheaf Y)
    (hserre : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : ℕ, 0 < b →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (A.npow n).obj) b)) :
    ∀ a b : ℕ, d < a + b →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ A.obj) b) := by
  have _ : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  choose n₀ hn₀ using hserre
  let N₀ : ℕ := (Finset.range (d + 1)).sup n₀
  have hbase : ∀ n ≥ N₀, ∀ a b : ℕ, d < a + b →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (A.npow n).obj) b) := by
    intro n hn a b hab
    by_cases hda : d < a
    · exact subsingleton_cohomology_exteriorDiff_of_lt (k := k) (d := d) (A.npow n).obj hda b
    · have hb : 0 < b := by omega
      have ha_mem : a ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      exact hn₀ a n ((Finset.le_sup ha_mem).trans hn) b hb
  -- Descend by induction on `t` from `A^{⊗ p^t}` down to `A^{⊗ 1} ≅ A`.
  have hdesc : ∀ t : ℕ, ∀ r : ℕ, ∀ m : ℕ, d < m → N₀ ≤ r * p ^ t →
      ∀ a b, a + b = m →
        Subsingleton (Scheme.Modules.Cohomology
          (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (A.npow r).obj) b) := by
    intro t
    induction t with
    | zero =>
      intro r m hm hr a b hab
      rw [pow_zero, mul_one] at hr
      exact hbase r hr a b (hab.symm ▸ hm)
    | succ t ih =>
      intro r m hm hr
      have hstep : ∀ a b, a + b = m →
          Subsingleton (Scheme.Modules.Cohomology
            (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗
              ((A.npow r).npow p).obj) b) := by
        intro a b hab
        have hrp : N₀ ≤ (r * p) * p ^ t := by
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hr
        have hvan := ih (r * p) m hm hrp a b hab
        have hmk : LineBundleClass.mk ((A.npow r).npow p) = LineBundleClass.mk (A.npow (r * p)) :=
          by rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
            pow_mul]
        obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
        let eCoh := ((Scheme.Modules.cohomologyFunctor Y b).mapIso
          (MonoidalCategory.whiskerLeftIso
            (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a)
            e)).addCommGroupIsoToAddEquiv
        exact eCoh.toEquiv.subsingleton_congr.mpr hvan
      exact akizuki_nakano_step hW hdp H (A.npow r) m hstep
  intro a b hab
  have hpt : N₀ ≤ 1 * p ^ N₀ := by
    rw [one_mul]
    have h2 : 2 ≤ p := hp.out.two_le
    exact (Nat.lt_two_pow_self (n := N₀)).le.trans (Nat.pow_le_pow_left h2 N₀)
  have h1 := hdesc N₀ 1 (a + b) hab hpt a b rfl
  have hmk : LineBundleClass.mk (A.npow 1) = LineBundleClass.mk A := by
    rw [InvertibleSheaf.mk_npow, pow_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eCoh := ((Scheme.Modules.cohomologyFunctor Y b).mapIso
    (MonoidalCategory.whiskerLeftIso
      (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a) e)).addCommGroupIsoToAddEquiv
  exact eCoh.toEquiv.subsingleton_congr.mp h1

/-- **Deligne–Illusie Kodaira Vanishing**: under the same `W₂`-lifting and asymptotic Serre
vanishing hypotheses, `H^b(Y, ω_{Y/k} ⊗ A) = 0` for all `b > 0`. -/
theorem kodaira_vanishing_of_w2_lift (hW : W2Base p A2 k) (hdp : d < p)
    {Y Y2 : Scheme.{u}} [Y.Over (Spec (.of k))] [Y2.Over (Spec (.of A2))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [Smooth (Y2 ↘ Spec (.of A2))] [IsSeparated (Y2 ↘ Spec (.of A2))]
    {g : Y ⟶ Y2}
    (H : IsPullback g (Y ↘ Spec (.of k)) (Y2 ↘ Spec (.of A2))
      (Spec.map (CommRingCat.ofHom (algebraMap A2 k))))
    (A : InvertibleSheaf Y)
    (hserre : ∀ a : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : ℕ, 0 < b →
      Subsingleton (Scheme.Modules.Cohomology
        (CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) a ⊗ (A.npow n).obj) b)) :
    ∀ b : ℕ, 0 < b →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
      Subsingleton (Scheme.Modules.Cohomology ((canonicalSheaf k Y).obj ⊗ A.obj) b) := by
  intro b hb
  let _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of k))
  have hAN := akizuki_nakano_of_w2_lift hW hdp H A hserre d b (by omega)
  let eDet : (canonicalSheaf k Y).obj ≅
      CechDeRham.exteriorPowerObj (Y.relativeDifferentials k) d :=
    (SheafOfModules.isInvertible Y).ι.mapIso (canonicalSheafIsoDeterminant k Y d) ≪≫
      eqToIso (by
        change ((FiniteLocallyFreeSheaf.determinant Y d).obj
          (fixedRankRelativeDifferentials k Y d)).obj = _
        rw [FiniteLocallyFreeSheaf.determinant_obj_obj,
          fixedRankRelativeDifferentials_obj,
          FiniteLocallyFreeSheaf.relativeDifferentials_obj])
  let eCoh := ((Scheme.Modules.cohomologyFunctor Y b).mapIso
    (MonoidalCategory.whiskerRightIso eDet A.obj)).addCommGroupIsoToAddEquiv
  exact eCoh.toEquiv.subsingleton_congr.mpr hAN

end Vanishing

end DeligneIllusie

end AlgebraicGeometry.NoriConnectivityLefschetz
