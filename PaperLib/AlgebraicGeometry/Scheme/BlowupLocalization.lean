/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Localization Base Change for Affine Blowups and Local Smoothness Covers

This module provides reusable scheme-theoretic lemmas connecting away-localizations, affine open
charts, flat base change for affine Rees blowups, finite products of quasi-coherent ideal sheaves,
and Zariski-local criteria for smoothness of pure relative dimension `n`:

* `PaperLib.AlgebraicGeometry.ideal_finset_prod`: on any affine open `U`, the ideal of a finite
  product of quasi-coherent ideal sheaves is the product of their ideals.
* `PaperLib.AlgebraicGeometry.isLocalization_away_of_ringEquiv`: transport of
  `IsLocalization.Away` along a commuting square of ring equivalences.
* `PaperLib.AlgebraicGeometry.isOpenImmersion_specMap_of_isLocalization_away`,
  `PaperLib.AlgebraicGeometry.opensRange_specMap_of_isLocalization_away`, and
  `PaperLib.AlgebraicGeometry.isAffineOpen_chart_basicOpen`: open-immersion, open-range, and
  affineness properties for principal localization maps `Spec S ⟶ Spec R` and distinguished open
  images `ch ''ᵁ D(g)` of affine charts.
* `PaperLib.AlgebraicGeometry.isPullback_blowup_away` and
  `PaperLib.AlgebraicGeometry.isPullback_specMap_away_chart`: cartesian square and open-range
  identification for affine Rees blowups localized away from an element `g : R`, and lifting of
  affine blowup charts `Spec A ⟶ Q` to localized charts `Spec B ⟶ P`.
* `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_of_openImmersion_cover`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_of_comp_openImmersion`, and
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_of_away_away`: Zariski-local descent,
  open-immersion stability, and iterated away-localization permanence for
  `SmoothOfRelativeDimension n`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Finite Products of Quasi-Coherent Ideal Sheaves -/

/-- On any affine open `U`, the ideal of a finite product of quasi-coherent ideal sheaves equals
the product of their ideals on `U`. -/
theorem ideal_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (∏ i ∈ s, I i).ideal U = ∏ i ∈ s, (I i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul,
      Pi.mul_apply, ih]

/-! ### 2. Away-Localization Transport and Affine Open Immersions -/

/-- Transport of `IsLocalization.Away` along a commuting square of ring equivalences `e₁ : R ≃+* A`
and `e₂ : S ≃+* B`. -/
theorem isLocalization_away_of_ringEquiv {R S A B : Type*}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (f : R →+* S) (g : A →+* B) (e₁ : R ≃+* A) (e₂ : S ≃+* B)
    (hcomm : ∀ x : R, e₂ (f x) = g (e₁ x)) (r : R)
    (hloc : @IsLocalization.Away A _ (e₁ r) B _ g.toAlgebra) :
    @IsLocalization.Away R _ r S _ f.toAlgebra := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra A B := g.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have hu : IsUnit (g (e₁ (r ^ n))) := by
      rw [map_pow]
      exact IsLocalization.map_units B (⟨e₁ r ^ n, n, rfl⟩ : Submonoid.powers (e₁ r))
    rw [← hcomm] at hu
    obtain ⟨u, hu⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨e₂.symm (u⁻¹ : Bˣ), e₂.injective ?_⟩
    rw [map_mul]
    change e₂ (f (r ^ n)) * e₂ (e₂.symm (u⁻¹ : Bˣ)) = e₂ 1
    rw [← hu, e₂.apply_symm_apply, Units.mul_inv, map_one]
  · intro s
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hs⟩ :=
      IsLocalization.surj (Submonoid.powers (e₁ r)) (e₂ s)
    refine ⟨(e₁.symm a, ⟨r ^ n, n, rfl⟩), e₂.injective ?_⟩
    change e₂ (s * f (r ^ n)) = e₂ (f (e₁.symm a))
    rw [map_mul, hcomm, hcomm, map_pow, e₁.apply_symm_apply]
    exact hs
  · intro x y hxy
    have hxy' : g (e₁ x) = g (e₁ y) := by
      rw [← hcomm, ← hcomm]
      exact congrArg e₂ hxy
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (e₁ r)) hxy'
    refine ⟨⟨r ^ n, n, rfl⟩, e₁.injective ?_⟩
    simpa [map_mul, map_pow] using hn

/-- For any commutative `R`-algebra `S` satisfying `IsLocalization.Away g S`, the induced morphism
`Spec.map (CommRingCat.ofHom (algebraMap R S))` is an open immersion. -/
theorem isOpenImmersion_specMap_of_isLocalization_away {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] (g : R) [IsLocalization.Away g S] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  IsOpenImmersion.of_isLocalization g

/-- For any commutative `R`-algebra `S` satisfying `IsLocalization.Away g S`, the open range of
`Spec.map (CommRingCat.ofHom (algebraMap R S))` equals `PrimeSpectrum.basicOpen g`. -/
theorem opensRange_specMap_of_isLocalization_away {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] (g : R) [IsLocalization.Away g S]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))] :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).opensRange = PrimeSpectrum.basicOpen g :=
  Opens.ext (PrimeSpectrum.localization_away_comap_range S g)

/-- The image of a distinguished basic open `D(g) ⊆ Spec R` along an affine open immersion
`ch : Spec R ⟶ X` is an affine open subscheme of `X`. -/
theorem isAffineOpen_chart_basicOpen {X : Scheme.{u}} {R : Type u} [CommRing R]
    (ch : Spec (.of R) ⟶ X) [IsOpenImmersion ch] (g : R) :
    IsAffineOpen (ch ''ᵁ PrimeSpectrum.basicOpen g) := by
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))) :=
    isOpenImmersion_specMap_of_isLocalization_away g
  have hrange :
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) ≫ ch).opensRange =
        ch ''ᵁ PrimeSpectrum.basicOpen g := by
    rw [Scheme.Hom.opensRange_comp,
      opensRange_specMap_of_isLocalization_away (S := Localization.Away g) g]
  rw [← hrange]
  exact isAffineOpen_opensRange _

/-! ### 3. Away-Localization Pullbacks of Affine Rees Blowups and Chart Lifting -/

/-- Localizing an affine Rees blowup `Proj (reesAlgebra.grade I) ⟶ Spec R` away from `g : R`
produces an open immersion `Proj (reesAlgebra.grade J) ⟶ Proj (reesAlgebra.grade I)` forming a
pullback square over `Spec S ⟶ Spec R` with open range the preimage of `D(g)`. -/
theorem isPullback_blowup_away {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (g : R) [IsLocalization.Away g S] (I : Ideal R) (J : Ideal S)
    (hJ : I.map (algebraMap R S) = J) :
    ∃ (j : Proj (reesAlgebra.grade J) ⟶ Proj (reesAlgebra.grade I)) (_ : IsOpenImmersion j),
      IsPullback j (Proj.toSpecCoeff (reesAlgebra.grade J))
        (Proj.toSpecCoeff (reesAlgebra.grade I))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      j.opensRange =
        (Proj.toSpecCoeff (reesAlgebra.grade I)) ⁻¹ᵁ PrimeSpectrum.basicOpen g := by
  subst hJ
  have _ : Module.Flat R S := IsLocalization.flat S (Submonoid.powers g)
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    isOpenImmersion_specMap_of_isLocalization_away g
  have hpb := isPullback_affineBlowup_of_flat I S
  have hj : IsOpenImmersion (affineBlowupBaseChangeHom I S ≫ pullback.fst _ _) :=
    MorphismProperty.of_isPullback hpb.flip inferInstance
  refine ⟨affineBlowupBaseChangeHom I S ≫ pullback.fst _ _, hj, hpb, ?_⟩
  have hrange := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hpb.flip ⊤
  rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange,
    opensRange_specMap_of_isLocalization_away (S := S) g] at hrange
  exact hrange

/-- Given an away-localization pullback square `P ⟶ Q` over `Spec S ⟶ Spec R` and an affine open
chart `ch : Spec A ⟶ Q` over `Spec R`, localizing `A` away from `algebraMap R A g` yields an affine
open immersion `chLoc : Spec B ⟶ P` commuting with `j` and having open range
`j ⁻¹ᵁ (ch ''ᵁ D(g))`. -/
theorem isPullback_specMap_away_chart {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (g : R) [IsLocalization.Away g S] [IsLocalization.Away (algebraMap R A g) B]
    {P Q : Scheme.{u}} (j : P ⟶ Q) [IsOpenImmersion j]
    (πP : P ⟶ Spec (.of S)) (πQ : Q ⟶ Spec (.of R))
    (hpb : IsPullback j πP πQ (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (ch : Spec (.of A) ⟶ Q) [IsOpenImmersion ch]
    (hch : ch ≫ πQ = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ (chLoc : Spec (.of B) ⟶ P) (_ : IsOpenImmersion chLoc),
      chLoc ≫ j = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ ch ∧
      chLoc.opensRange = j ⁻¹ᵁ (ch ''ᵁ PrimeSpectrum.basicOpen (algebraMap R A g)) := by
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    isOpenImmersion_specMap_of_isLocalization_away g
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    isOpenImmersion_specMap_of_isLocalization_away (algebraMap R A g)
  let m : Spec (.of B) ⟶ Q := Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ ch
  have _ : IsOpenImmersion m := IsOpenImmersion.comp _ _
  have hm_range : Set.range m ⊆ Set.range j := by
    have hj_range : j.opensRange = πQ ⁻¹ᵁ PrimeSpectrum.basicOpen g := by
      have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hpb.flip ⊤
      rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.image_top_eq_opensRange,
        opensRange_specMap_of_isLocalization_away (S := S) g] at h
      exact h
    rintro _ ⟨q, rfl⟩
    change m q ∈ j.opensRange
    rw [hj_range]
    change (m ≫ πQ) q ∈ PrimeSpectrum.basicOpen g
    have hcomp : m ≫ πQ = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
      dsimp only [m]
      rw [Category.assoc, hch, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (IsScalarTower.algebraMap_apply R A B r).symm
    rw [hcomp]
    have hunit : IsUnit (algebraMap R B g) := by
      rw [IsScalarTower.algebraMap_apply R A B g]
      exact IsLocalization.Away.algebraMap_isUnit (algebraMap R A g)
    exact fun hmem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  let chLoc : Spec (.of B) ⟶ P := IsOpenImmersion.lift j m hm_range
  have hfac : chLoc ≫ j = m := IsOpenImmersion.lift_fac j m hm_range
  refine ⟨chLoc, IsOpenImmersion.of_comp chLoc j, hfac, ?_⟩
  ext x
  change x ∈ Set.range chLoc ↔ j x ∈ ch ''ᵁ PrimeSpectrum.basicOpen (algebraMap R A g)
  have hm_opens : m.opensRange = ch ''ᵁ PrimeSpectrum.basicOpen (algebraMap R A g) := by
    dsimp only [m]
    rw [Scheme.Hom.opensRange_comp,
      opensRange_specMap_of_isLocalization_away (S := B) (algebraMap R A g)]
  constructor
  · rintro ⟨q, rfl⟩
    have h1 : j (chLoc q) = m q := congrArg (fun f : Spec (.of B) ⟶ Q ↦ f q) hfac
    rw [h1, ← hm_opens]
    exact ⟨q, rfl⟩
  · intro hx
    rw [← hm_opens] at hx
    obtain ⟨q, hq⟩ := hx
    exact ⟨q, j.isOpenEmbedding.injective
      ((congrArg (fun f : Spec (.of B) ⟶ Q ↦ f q) hfac).trans hq)⟩

/-! ### 4. Zariski-Local Smoothness of Pure Relative Dimension -/

/-- A scheme morphism `f : X ⟶ S` is smooth of pure relative dimension `n` if every point `x : X`
admits an open immersion `j : U ⟶ X` hitting `x` such that `j ≫ f` is smooth of relative
dimension `n`. -/
theorem smoothOfRelativeDimension_of_openImmersion_cover {X S : Scheme.{u}} (n : ℕ)
    (f : X ⟶ S)
    (hcov : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ SmoothOfRelativeDimension n (j ≫ f)) :
    SmoothOfRelativeDimension n f := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, j, hj, ⟨y, rfl⟩, hsm⟩ := hcov x
  obtain ⟨W, hW, V, hV, hy, e, hstd⟩ := hsm.exists_isStandardSmoothOfRelativeDimension y
  have e' : j ''ᵁ V ≤ f ⁻¹ᵁ W := by
    rintro _ ⟨v, hv, rfl⟩
    exact e hv
  refine ⟨W, hW, j ''ᵁ V, hV.image_of_isOpenImmersion j, ⟨y, hy, rfl⟩, e', ?_⟩
  have _ : IsIso (j.appLE (j ''ᵁ V) V (j.preimage_image_eq V).ge) :=
    inferInstanceAs (IsIso (j.app (j ''ᵁ V) ≫
      U.presheaf.map (eqToHom (j.preimage_image_eq V).symm).op))
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension n
      (f.appLE W (j ''ᵁ V) e' ≫ j.appLE (j ''ᵁ V) V (j.preimage_image_eq V).ge).hom := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact hstd
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_right_isIso
    (f.appLE W (j ''ᵁ V) e') (j.appLE (j ''ᵁ V) V (j.preimage_image_eq V).ge)).mp h1

/-- Precomposing a morphism smooth of relative dimension `n` with an open immersion preserves
smoothness of relative dimension `n`. -/
theorem smoothOfRelativeDimension_of_comp_openImmersion {U V S : Scheme.{u}} (n : ℕ)
    (j : U ⟶ V) [IsOpenImmersion j] (f : V ⟶ S) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (j ≫ f) := by
  simpa [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + n) (j ≫ f))

/-- If `Spec (Localization.Away b) ⟶ Spec k` is smooth of relative dimension `n`, then further
localizing `Localization.Away a` away from the image of `b` remains smooth of relative dimension
`n` over `Spec k`. -/
theorem smoothOfRelativeDimension_of_away_away {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] (n : ℕ) (a b : A)
    (hsm : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away b))))) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom
        (algebraMap k (Localization.Away (algebraMap A (Localization.Away a) b))))) := by
  let T₁ := Localization.Away (algebraMap A (Localization.Away a) b)
  let T₂ := Localization.Away (algebraMap A (Localization.Away b) a)
  let e : T₁ ≃ₐ[A] T₂ := IsLocalization.algEquiv (Submonoid.powers (a * b)) T₁ T₂
  have hfac : Spec.map (CommRingCat.ofHom (algebraMap k T₁)) =
      Spec.map e.symm.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away b) T₂)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away b))) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change algebraMap k T₁ c =
      e.symm (algebraMap (Localization.Away b) T₂ (algebraMap k (Localization.Away b) c))
    rw [← IsScalarTower.algebraMap_apply k (Localization.Away b) T₂,
      IsScalarTower.algebraMap_apply k A T₂, e.symm.commutes,
      ← IsScalarTower.algebraMap_apply k A T₁]
  rw [hfac]
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away b) T₂))) :=
    isOpenImmersion_specMap_of_isLocalization_away (algebraMap A (Localization.Away b) a)
  have _ : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away b) T₂)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away b)))) :=
    smoothOfRelativeDimension_of_comp_openImmersion n _ _
  exact smoothOfRelativeDimension_of_comp_openImmersion n _ _

end PaperLib.AlgebraicGeometry
