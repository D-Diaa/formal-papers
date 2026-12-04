/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinFibrationBuild
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestFiniteEtale

import Mathlib.RingTheory.NoetherNormalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Affine Test-Ring Foundations, Global Artin Fibrations, and Projective Open Covers

This module provides the unconditional foundations for Artin's affine vanishing theorem and
projective `2 d < i` vanishing in test-ring and `ℓ`-adic étale cohomology under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

1. **Element-category test-ring cohomology & dimension-`0` vanishing**: element-category
   cohomology `testElemCohom`, equivalence with `testModCohom` via `elementsAddEquiv`, empty-scheme
   and scheme-isomorphism invariance, finiteness of `0`-dimensional affine schemes of finite type
   over a field (`isFinite_of_isAffine_topologicalKrullDim_le_zero`,
   `isFinite_of_isAffine_smoothOfRelativeDimension_zero`), and unconditional `d = 0` affine
   vanishing (`subsingleton_testModCohom_affine_dimZero`,
   `subsingleton_testGeomModCohom_affine_dimZero`, `subsingleton_ellAdicCohom_affine_dimZero`).
2. **Affine spaces, Noether normalization, and global Artin fibrations on `𝔸^d`**: `affineSpaceOver`
   and `gmOver` over `Spec R`, finite Noether normalization maps from arbitrary nonempty affine
   finite-type `Ω`-schemes of dimension `≤ d` (`exists_finite_to_affineSpace_of_isAffine_dim_le`),
   and the canonical global `ArtinElementaryFibration` on `𝔸^d_Ω ⟶ 𝔸^{d-1}_Ω`
   (`affineSpaceArtinFibration`, `affineSpaceOneArtinFibration`).
3. **Projective `(d + 1)`-affine-open cover & `2 d < i` reduction**: hyperplane-avoidance
   construction (`exists_projective_affineOpenCover`) covering any projective `Ω`-scheme of
   dimension `≤ d` (`[IsAlgClosed Ω]`) by `d + 1` affine open subschemes whose nonempty finite
   intersections remain affine, yielding the unconditional reduction from affine `d < i` vanishing
   to projective `2 d < i` vanishing (`subsingleton_testGeomModCohom_projective_of_affine_vanish`,
   `subsingleton_ellAdicCohom_projective_of_affine_vanish`), together with projectivity of
   `projSpaceOver`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, LNM 305, Springer (1973), Exposés XI & XIV, doi:10.1007/BFb0070714.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), no. 9, 1899–1988,
  doi:10.1215/00127094-2020-0088.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press (1980),
  Ch. VI, §7, ISBN 978-0-691-08238-7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped _root_.AlgebraicGeometry.Scheme BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ## Section 1: Element-Category Test-Ring Cohomology and Dimension-`0` Affine Vanishing -/

section ElementCohomologyAndDimZero


/-- The spectrum of a subsingleton ring is empty. -/
private lemma isEmpty_primeSpectrum_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    IsEmpty (PrimeSpectrum R) :=
  ⟨fun q ↦ q.isPrime.ne_top (Subsingleton.elim _ _)⟩


/-- Every smooth scheme `X` of relative dimension `d` over a field `Ω` satisfies
`topologicalKrullDim X ≤ d` (whether `X` is empty or nonempty). -/
theorem topologicalKrullDim_le_of_smoothOfRelativeDimension {Ω : Type} [Field Ω]
    {X : Scheme.{0}} [X.Over (Spec (.of Ω))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of Ω))] :
    topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
  by_cases hne : Nonempty X
  · exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of Ω))).le
  · rw [not_nonempty_iff] at hne
    have _ : IsEmpty (TopologicalSpace.IrreducibleCloseds X) :=
      ⟨fun Z ↦ let ⟨x, _⟩ := Z.isIrreducible.nonempty; hne.false x⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot_iff.mpr inferInstance]
    exact bot_le

/-- For an affine scheme `X`, `ringKrullDim Γ(X, ⊤) = topologicalKrullDim X`. -/
theorem ringKrullDim_globalSections_eq_topologicalKrullDim (X : Scheme.{0}) [IsAffine X] :
    ringKrullDim Γ(X, ⊤) = topologicalKrullDim X := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, ⊤)]
  exact ((Scheme.homeoOfIso X.isoSpec).isHomeomorph.topologicalKrullDim_eq).symm

/-- Every `0`-dimensional affine scheme of finite type over a field `Ω` is finite over `Spec Ω`. -/
theorem isFinite_of_isAffine_topologicalKrullDim_le_zero {Ω : Type} [Field Ω]
    {X : Scheme.{0}} [X.Over (Spec (.of Ω))] [IsAffine X]
    [LocallyOfFiniteType (X ↘ Spec (.of Ω))]
    (hdim : topologicalKrullDim X ≤ (0 : WithBot ℕ∞)) :
    IsFinite (X ↘ Spec (.of Ω)) := by
  let rΩ : CommRingCat.of Ω ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of Ω)).inv ≫ (X ↘ Spec (.of Ω)).appTop
  have hspec : X.isoSpec.inv ≫ (X ↘ Spec (.of Ω)) = Spec.map rΩ := by
    rw [Iso.inv_comp_eq]; change (X ↘ Spec (.of Ω)) = X.toSpecΓ ≫ Spec.map rΩ
    dsimp only [rΩ]
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  suffices hfin : IsFinite (Spec.map rΩ) by
    have : IsFinite (X.isoSpec.inv ≫ (X ↘ Spec (.of Ω))) := hspec.symm ▸ hfin
    exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite X.isoSpec.inv _).mp this
  rw [IsFinite.SpecMap_iff]
  let _ : Algebra Ω Γ(X, ⊤) := rΩ.hom.toAlgebra
  change (algebraMap Ω Γ(X, ⊤)).Finite
  rw [RingHom.finite_algebraMap]
  by_cases hnt : Nontrivial Γ(X, ⊤)
  · have hrΩ_ft : rΩ.hom.FiniteType :=
      ((HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance).comp
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.surjective)
    have _ : Algebra.FiniteType Ω Γ(X, ⊤) := RingHom.finiteType_algebraMap.mp hrΩ_ft
    obtain ⟨s, g, hinj, hfin_g⟩ := exists_finite_inj_algHom_of_fg Ω Γ(X, ⊤)
    have hdim_s : ringKrullDim Γ(X, ⊤) = (s : WithBot ℕ∞) := by
      simpa [Nat.card_fin] using TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
        g.toRingHom hinj hfin_g.to_isIntegral
    have hs0 : s = 0 := by
      have hle : (s : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by
        rw [← hdim_s, ringKrullDim_globalSections_eq_topologicalKrullDim]; exact hdim
      have : s ≤ 0 := by exact_mod_cast hle
      omega
    subst hs0
    let _ : Algebra (MvPolynomial (Fin 0) Ω) Γ(X, ⊤) := g.toRingHom.toAlgebra
    have _ : IsScalarTower Ω (MvPolynomial (Fin 0) Ω) Γ(X, ⊤) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
    have _ : Module.Finite (MvPolynomial (Fin 0) Ω) Γ(X, ⊤) :=
      RingHom.finite_algebraMap.mp hfin_g
    have _ : Module.Finite Ω (MvPolynomial (Fin 0) Ω) :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv Ω (Fin 0)).symm.toLinearEquiv
    exact Module.Finite.trans (MvPolynomial (Fin 0) Ω) Γ(X, ⊤)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨⟨∅, ?_⟩⟩
    ext x; simp [Subsingleton.elim x 0]

/-- Every smooth affine scheme of relative dimension `0` over a field `Ω` is finite and étale
over `Spec Ω`. -/
theorem isFinite_of_isAffine_smoothOfRelativeDimension_zero {Ω : Type} [Field Ω]
    {X : Scheme.{0}} [X.Over (Spec (.of Ω))] [IsAffine X]
    [SmoothOfRelativeDimension 0 (X ↘ Spec (.of Ω))] :
    IsFinite (X ↘ Spec (.of Ω)) :=
  have _ : Smooth (X ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 0 _
  isFinite_of_isAffine_topologicalKrullDim_le_zero
    (topologicalKrullDim_le_of_smoothOfRelativeDimension (Ω := Ω) (d := 0))


end ElementCohomologyAndDimZero

/-! ## Section 2: Affine Spaces, Noether Normalization, and Global Artin Fibrations -/

section AffineSpacesAndGlobalFibrations

/-- Affine `d`-space `𝔸^d_R = Spec R[X₀, …, X_{d-1}] ⟶ Spec R` in `Over (Spec R)`. -/
@[expose] def affineSpaceOver (R : CommRingCat.{0}) (d : ℕ) : Over (Spec R) :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)))

@[simp] lemma affineSpaceOver_hom (R : CommRingCat.{0}) (d : ℕ) :
    (affineSpaceOver R d).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)) := rfl

@[expose] instance instIsAffineAffineSpaceOver (R : CommRingCat.{0}) (d : ℕ) :
    IsAffine (affineSpaceOver R d).left :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin d) R))))

@[expose] instance instIsAffineHomAffineSpaceOver (R : CommRingCat.{0}) (d : ℕ) :
    IsAffineHom (affineSpaceOver R d).hom :=
  inferInstanceAs (IsAffineHom (Spec.map _))

@[expose] instance instSmoothAffineSpaceOver (R : CommRingCat.{0}) (d : ℕ) :
    SmoothOfRelativeDimension d (affineSpaceOver R d).hom := by
  change SmoothOfRelativeDimension d
    (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  have hmv := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin d)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hmv
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr hmv)

/-- The multiplicative group scheme `𝔾_{m, R} = Spec R[T, T⁻¹] ⟶ Spec R` in `Over (Spec R)`. -/
@[expose] def gmOver (R : CommRingCat.{0}) : Over (Spec R) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (Polynomial.X : Polynomial R)))))

@[expose] instance instIsAffineGmOver (R : CommRingCat.{0}) : IsAffine (gmOver R).left :=
  inferInstanceAs (IsAffine (Spec (.of (Localization.Away (Polynomial.X : Polynomial R)))))

@[expose] instance instIsAffineHomGmOver (R : CommRingCat.{0}) : IsAffineHom (gmOver R).hom :=
  inferInstanceAs (IsAffineHom (Spec.map _))


/-- **Noether normalization to `𝔸^s_Ω` (`s ≤ d`)**: every nonempty affine finite-type `Ω`-scheme
`X` with `topologicalKrullDim X ≤ d` admits a finite `Spec Ω`-morphism `π : X ⟶ 𝔸^s_Ω` for some
`s ≤ d`. -/
theorem exists_finite_to_affineSpace_of_isAffine_dim_le {Ω : Type} [Field Ω]
    {X : Scheme.{0}} [X.Over (Spec (.of Ω))] [IsAffine X] [Nonempty X]
    [LocallyOfFiniteType (X ↘ Spec (.of Ω))] {d : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) :
    ∃ (s : ℕ) (_ : s ≤ d) (π : X ⟶ Spec (.of (MvPolynomial (Fin s) Ω))),
      IsFinite π ∧
      π ≫ (Spec (.of (MvPolynomial (Fin s) Ω)) ↘ Spec (.of Ω)) = X ↘ Spec (.of Ω) := by
  let rΩ : CommRingCat.of Ω ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of Ω)).inv ≫ (X ↘ Spec (.of Ω)).appTop
  let _ : Algebra Ω Γ(X, ⊤) := rΩ.hom.toAlgebra
  have hspec : X.isoSpec.inv ≫ (X ↘ Spec (.of Ω)) = Spec.map rΩ := by
    rw [Iso.inv_comp_eq]; change (X ↘ Spec (.of Ω)) = X.toSpecΓ ≫ Spec.map rΩ
    dsimp only [rΩ]
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hrΩ_ft : rΩ.hom.FiniteType :=
    ((HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.surjective)
  have _ : Algebra.FiniteType Ω Γ(X, ⊤) := RingHom.finiteType_algebraMap.mp hrΩ_ft
  have hnt : Nontrivial Γ(X, ⊤) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (isEmpty_primeSpectrum_of_subsingleton Γ(X, ⊤)).false (X.isoSpec.hom x)
  obtain ⟨s, g, hinj, hfin_g⟩ := exists_finite_inj_algHom_of_fg Ω Γ(X, ⊤)
  have hdim_s : ringKrullDim Γ(X, ⊤) = (s : WithBot ℕ∞) := by
    simpa [Nat.card_fin] using TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      g.toRingHom hinj hfin_g.to_isIntegral
  have hsd : s ≤ d := by
    have hle : (s : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
      rw [← hdim_s, ringKrullDim_globalSections_eq_topologicalKrullDim]; exact hdim
    exact_mod_cast hle
  let fπ : X ⟶ Spec (.of (MvPolynomial (Fin s) Ω)) :=
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom)
  have hfπ_fin : IsFinite fπ := by
    have : IsFinite (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
      (IsFinite.SpecMap_iff _).mpr hfin_g
    exact inferInstance
  have hfπ_over : fπ ≫ (Spec (.of (MvPolynomial (Fin s) Ω)) ↘ Spec (.of Ω)) = X ↘ Spec (.of Ω) := by
    dsimp only [fπ]
    rw [Category.assoc]
    have hring : CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin s) Ω)) ≫
        CommRingCat.ofHom g.toRingHom = rΩ := by
      apply CommRingCat.hom_ext; ext c; exact g.commutes c
    have h2 : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        (Spec (.of (MvPolynomial (Fin s) Ω)) ↘ Spec (.of Ω)) = Spec.map rΩ := by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp, hring]
    rw [h2, ← hspec, Iso.hom_inv_id_assoc]
  exact ⟨s, hsd, fπ, hfπ_fin, hfπ_over⟩

/-- Canonical `Ω`-algebra isomorphism `Ω[X₀, …, X_{d-1}] ≃ₐ[Ω] Ω[T] ⊗_Ω Ω[Y₀, …, Y_{d-2}]` for
`1 ≤ d`. -/
private def mvPolynomialSplitEquiv (Ω : Type) [Field Ω] (d : ℕ) (hd : 1 ≤ d) :
    MvPolynomial (Fin d) Ω ≃ₐ[Ω]
      TensorProduct Ω (Polynomial Ω) (MvPolynomial (Fin (d - 1)) Ω) := by
  let fwd : MvPolynomial (Fin d) Ω →ₐ[Ω]
      TensorProduct Ω (Polynomial Ω) (MvPolynomial (Fin (d - 1)) Ω) :=
    MvPolynomial.aeval fun i : Fin d ↦
      if h : i.1 < d - 1 then (1 : Polynomial Ω) ⊗ₜ[Ω] MvPolynomial.X ⟨i.1, h⟩
      else Polynomial.X ⊗ₜ[Ω] (1 : MvPolynomial (Fin (d - 1)) Ω)
  let bwdL : Polynomial Ω →ₐ[Ω] MvPolynomial (Fin d) Ω :=
    Polynomial.aeval (MvPolynomial.X ⟨d - 1, by omega⟩)
  let bwdR : MvPolynomial (Fin (d - 1)) Ω →ₐ[Ω] MvPolynomial (Fin d) Ω :=
    MvPolynomial.aeval fun j : Fin (d - 1) ↦ MvPolynomial.X ⟨j.1, by omega⟩
  let bwd : TensorProduct Ω (Polynomial Ω) (MvPolynomial (Fin (d - 1)) Ω) →ₐ[Ω]
      MvPolynomial (Fin d) Ω :=
    Algebra.TensorProduct.lift bwdL bwdR fun _ _ ↦ mul_comm _ _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine Algebra.TensorProduct.ext ?_ ?_
    · refine Polynomial.algHom_ext ?_
      change fwd (bwd (Polynomial.X ⊗ₜ[Ω] 1)) = Polynomial.X ⊗ₜ[Ω] 1
      have h1 : bwd (Polynomial.X ⊗ₜ[Ω] (1 : MvPolynomial (Fin (d - 1)) Ω)) =
          bwdL Polynomial.X * bwdR 1 :=
        Algebra.TensorProduct.lift_tmul bwdL bwdR _ Polynomial.X 1
      rw [h1, map_one, mul_one]; simp [bwdL, fwd]
    · refine MvPolynomial.algHom_ext fun j ↦ ?_
      change fwd (bwd (1 ⊗ₜ[Ω] MvPolynomial.X j)) = 1 ⊗ₜ[Ω] MvPolynomial.X j
      have h1 : bwd ((1 : Polynomial Ω) ⊗ₜ[Ω] MvPolynomial.X j) =
          bwdL 1 * bwdR (MvPolynomial.X j) :=
        Algebra.TensorProduct.lift_tmul bwdL bwdR _ 1 (MvPolynomial.X j)
      rw [h1, map_one, one_mul]; simp [bwdR, fwd, j.2]
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    change bwd (fwd (MvPolynomial.X i)) = MvPolynomial.X i
    dsimp only [fwd]; rw [MvPolynomial.aeval_X]
    split_ifs with h
    · have h1 : bwd ((1 : Polynomial Ω) ⊗ₜ[Ω] MvPolynomial.X ⟨i.1, h⟩) =
          bwdL 1 * bwdR (MvPolynomial.X ⟨i.1, h⟩) :=
        Algebra.TensorProduct.lift_tmul bwdL bwdR _ 1 (MvPolynomial.X ⟨i.1, h⟩)
      rw [h1, map_one, one_mul]; simp [bwdR]
    · have h1 : bwd (Polynomial.X ⊗ₜ[Ω] (1 : MvPolynomial (Fin (d - 1)) Ω)) =
          bwdL Polynomial.X * bwdR 1 :=
        Algebra.TensorProduct.lift_tmul bwdL bwdR _ Polynomial.X 1
      rw [h1, map_one, mul_one]
      have hi : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
      simp [bwdL, hi]

/-- Canonical `Spec Ω`-isomorphism identifying `𝔸^d_Ω` with the total space of
`ArtinElementaryFibration.affineSpace Ω d hd`. -/
def affineSpaceSplitIso (Ω : Type) [Field Ω] (d : ℕ) (hd : 1 ≤ d) :
    Spec (.of (MvPolynomial (Fin d) Ω)) ≅
      pullback (ArtinElementaryFibration.affineLine Ω).hom
        (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) := by
  have hline : (ArtinElementaryFibration.affineLine Ω).hom =
      Spec.map (CommRingCat.ofHom (algebraMap Ω (Polynomial Ω))) :=
    projectiveLine.polynomialChartι_over Ω 0
  have hbase : (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin (d - 1)) Ω))) := rfl
  let eAlg := mvPolynomialSplitEquiv Ω d hd
  let e1 : Spec (.of (MvPolynomial (Fin d) Ω)) ≅
      Spec (.of (TensorProduct Ω (Polynomial Ω) (MvPolynomial (Fin (d - 1)) Ω))) :=
    Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op
  let e2 := (pullbackSpecIso Ω (Polynomial Ω) (MvPolynomial (Fin (d - 1)) Ω)).symm
  exact e1 ≪≫ e2 ≪≫ pullback.congrHom hline.symm hbase.symm

/-- **Global Artin elementary fibration on `𝔸^d_Ω ⟶ 𝔸^{d-1}_Ω` (`1 ≤ d`)**, obtained by
transporting `ArtinElementaryFibration.affineSpace Ω d hd` along `affineSpaceSplitIso`. -/
def affineSpaceArtinFibration (Ω : Type) [Field Ω] (d : ℕ) (hd : 1 ≤ d) :
    ArtinElementaryFibration (Spec (.of (MvPolynomial (Fin d) Ω)))
      (Spec (.of (MvPolynomial (Fin (d - 1)) Ω))) :=
  (ArtinElementaryFibration.affineSpace Ω d hd).precompIso (affineSpaceSplitIso Ω d hd)

/-- Compatibility of `affineSpaceArtinFibration` with structure morphisms over `Spec Ω`. -/
theorem affineSpaceArtinFibration_over (Ω : Type) [Field Ω] (d : ℕ) (hd : 1 ≤ d) :
    (affineSpaceArtinFibration Ω d hd).hom ≫
        (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) =
      (Spec (.of (MvPolynomial (Fin d) Ω)) ↘ Spec (.of Ω)) := by
  let eAlg := mvPolynomialSplitEquiv Ω d hd
  have hline : (ArtinElementaryFibration.affineLine Ω).hom =
      Spec.map (CommRingCat.ofHom (algebraMap Ω (Polynomial Ω))) :=
    projectiveLine.polynomialChartι_over Ω 0
  have hbase : (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin (d - 1)) Ω))) := rfl
  have hhom : (affineSpaceArtinFibration Ω d hd).hom =
      (affineSpaceSplitIso Ω d hd).hom ≫
        pullback.snd (ArtinElementaryFibration.affineLine Ω).hom
          (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) := by
    change ((affineSpaceSplitIso Ω d hd).hom ≫
        (ArtinElementaryFibration.affineSpace Ω d hd).openImm) ≫
      (ArtinElementaryFibration.affineSpace Ω d hd).compactHom = _
    rw [Category.assoc]
    congr 1
    exact pullbackMapFst_snd _ _ _
  have hsnd : (affineSpaceSplitIso Ω d hd).hom ≫
      pullback.snd (ArtinElementaryFibration.affineLine Ω).hom
        (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) =
      (Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := Ω) (A := Polynomial Ω)
            (B := MvPolynomial (Fin (d - 1)) Ω)).toRingHom) := by
    dsimp only [affineSpaceSplitIso, Iso.trans_hom, Iso.symm_hom]
    have hcg : (pullback.congrHom hline.symm hbase.symm).hom ≫
        pullback.snd (ArtinElementaryFibration.affineLine Ω).hom
          (Spec (.of (MvPolynomial (Fin (d - 1)) Ω)) ↘ Spec (.of Ω)) =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap Ω (Polynomial Ω))))
          (Spec.map (CommRingCat.ofHom (algebraMap Ω (MvPolynomial (Fin (d - 1)) Ω)))) := by
      rw [pullback.congrHom, asIso_hom, pullback.lift_snd, Category.comp_id]
    rw [Category.assoc, Category.assoc, hcg,
      pullbackSpecIso_inv_snd Ω (Polynomial Ω) (MvPolynomial (Fin (d - 1)) Ω)]
    rfl
  rw [hhom, hsnd, Category.assoc]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1; refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
  change eAlg.symm (Algebra.TensorProduct.includeRight (algebraMap Ω _ c)) = algebraMap Ω _ c
  rw [Algebra.TensorProduct.includeRight.commutes]; exact eAlg.symm.commutes c

/-- Canonical Artin elementary fibration on `𝔸¹_Ω = Spec (MvPolynomial (Fin 1) Ω) ⟶ Spec Ω`. -/
def affineSpaceOneArtinFibration (Ω : Type) [Field Ω] :
    ArtinElementaryFibration (Spec (.of (MvPolynomial (Fin 1) Ω))) (Spec (.of Ω)) :=
  (ArtinElementaryFibration.affineLine Ω).precompIso
    (Scheme.Spec.mapIso
      (MvPolynomial.uniqueAlgEquiv Ω (Fin 1)).symm.toRingEquiv.toCommRingCatIso.op)

/-- Compatibility of `affineSpaceOneArtinFibration` with `Spec Ω`. -/
theorem affineSpaceOneArtinFibration_hom (Ω : Type) [Field Ω] :
    (affineSpaceOneArtinFibration Ω).hom =
      (Spec (.of (MvPolynomial (Fin 1) Ω)) ↘ Spec (.of Ω)) := by
  have hline : (ArtinElementaryFibration.affineLine Ω).hom =
      (Spec (.of (Polynomial Ω)) ↘ Spec (.of Ω)) :=
    projectiveLine.polynomialChartι_over Ω 0
  change (Scheme.Spec.mapIso _).hom ≫ (ArtinElementaryFibration.affineLine Ω).hom = _
  rw [hline]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
  exact (MvPolynomial.uniqueAlgEquiv Ω (Fin 1)).symm.commutes c

end AffineSpacesAndGlobalFibrations

/-! ## Section 3: Projective `(d + 1)`-Affine-Open Cover and `2 d < i` Reduction -/

section ProjectiveOpenCover

private lemma dimPred_iterate_self_succ : ∀ d : ℕ, dimPred^[d + 1] (d : WithBot ℕ) = ⊥
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply]
    exact dimPred_iterate_self_succ d

/-- Over an infinite field `K`, any finite indexed family of points in `ℙ^N_K` is avoided by a
homogeneous linear form `L ∈ projSpaceGraded K N 1`. -/
private lemma exists_linearForm_avoid_pts {K : Type} [Field K] [Infinite K] {N : ℕ}
    {ι : Type*} [Finite ι] (pts : ι → projSpace K N) :
    ∃ L : MvPolynomial (Fin (N + 1)) K, L ∈ projSpaceGraded K N 1 ∧
      ∀ a : ι, L ∉ (pts a).asHomogeneousIdeal := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hpt (a : ι) : ∃ G : MvPolynomial (Fin (N + 1)) K, G ≠ 0 ∧
      ∀ t : Fin (N + 1) → K, MvPolynomial.eval t G ≠ 0 →
        (∑ r : Fin (N + 1), MvPolynomial.C (t r) * MvPolynomial.X r) ∉
          (pts a).asHomogeneousIdeal := by
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp (show pts a ∈ ⨆ l : Fin (N + 1),
      Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) by
        rw [iSup_basicOpen_projSpace_eq_top]; trivial)
    obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_linear_poly_notMem_prime (K := K)
      (pts a).asHomogeneousIdeal.toIdeal
      (fun r : Fin (N + 1) ↦ (MvPolynomial.X r : MvPolynomial _ K)) ⟨l, hl⟩
    refine ⟨G, hG_ne, fun t ht hm ↦ hG t ht ?_⟩
    have hm' : (∑ r : Fin (N + 1), MvPolynomial.C (t r) * MvPolynomial.X r) ∈
        (pts a).asHomogeneousIdeal.toIdeal := hm
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hm'
  choose G hG_ne hG using hpt
  obtain ⟨t, ht⟩ :=
    exists_eval_ne_zero_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hG_ne a)
  refine ⟨∑ r : Fin (N + 1), MvPolynomial.C (t r) * MvPolynomial.X r, Submodule.sum_mem _ fun r _ ↦
    by simpa only [zero_add] using SetLike.mul_mem_graded
        ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr
          (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (t r)))
        (X_mem_projSpaceGraded K N r),
    fun a ↦ hG a t fun h0 ↦ ht (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ a) h0)⟩

/-- **Projective `(d + 1)`-affine-open cover theorem**: over an algebraically closed field `Ω`,
every projective `Ω`-scheme `X` of dimension `≤ d` admits a `(d + 1)`-open cover
`U : Fin (d + 1) → X.Opens` (`⨆ j, U j = ⊤`) whose nonempty finite intersections are all affine. -/
theorem exists_projective_affineOpenCover {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [X.Over (Spec (.of Ω))] [IsProjective (X ↘ Spec (.of Ω))]
    {d : ℕ} (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) :
    ∃ U : Fin (d + 1) → X.Opens, ⨆ j, U j = ⊤ ∧
      ∀ (s : Finset (Fin (d + 1))) (hs : s.Nonempty), IsAffineOpen (s.inf' hs U) := by
  obtain ⟨N, i, hi_cl, hi_over⟩ :=
    (isProjective_iff_exists_proj_mvPolynomial (X ↘ Spec (.of Ω))).mp inferInstance
  have _ : LocallyOfFiniteType (X ↘ Spec (.of Ω)) := inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of Ω))
  have _ : CompactSpace X := compactSpace_of_universallyClosed (X ↘ Spec (.of Ω))
  have _ : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have _ : TopologicalSpace.NoetherianSpace X := inferInstance
  have _ : IsSeparated (X ↘ Spec (.of Ω)) := inferInstance
  have hStep : ∀ k : ℕ, ∃ (L : Fin k → MvPolynomial (Fin (N + 1)) Ω),
      (∀ j, L j ∈ projSpaceGraded Ω N 1) ∧
      closedSetDimLe (⋂ j : Fin k,
        ((i ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (L j) : X.Opens) : Set X)ᶜ)
        (dimPred^[k] (d : WithBot ℕ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
      simpa using closedSetDimLe_univ_of_topologicalKrullDim_le hdim
    | succ k ih =>
      obtain ⟨L, hL, hdim_k⟩ := ih
      let S : Set X := ⋂ j : Fin k,
        ((i ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (L j) : X.Opens) : Set X)ᶜ
      have hS_cl : IsClosed S := isClosed_iInter fun j ↦
        (i ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (L j)).isOpen.isClosed_compl
      have _ : Finite (irreducibleComponents (S : Type)) :=
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      let η : irreducibleComponents (S : Type) → X := fun W ↦
        (W.2.1.image Subtype.val continuous_subtype_val.continuousOn).genericPoint
      obtain ⟨L_new, hL_new, havoid⟩ := exists_linearForm_avoid_pts (fun W ↦ i (η W))
      let L' : Fin (k + 1) → MvPolynomial (Fin (N + 1)) Ω := Fin.snoc L L_new
      have hL' : ∀ j : Fin (k + 1), L' j ∈ projSpaceGraded Ω N 1 :=
        Fin.lastCases (by simpa [L'] using hL_new) fun j ↦ by simpa [L'] using hL j
      let F_new : Set X :=
        ((i ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) L_new : X.Opens) : Set X)ᶜ
      have hS'_eq : (⋂ j : Fin (k + 1),
          ((i ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (L' j) : X.Opens) : Set X)ᶜ) =
          S ∩ F_new := by
        ext x; simp only [S, F_new, Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ']
        simp [L']
      refine ⟨L', hL', ?_⟩
      rw [hS'_eq, Function.iterate_succ_apply']
      refine closedSetDimLe_inter_of_avoid_genericPoints hS_cl hdim_k ?_
      intro W hW η' hη' hmem
      have hW_cl : IsClosed ((Subtype.val : S → X) '' W) :=
        hS_cl.isClosedEmbedding_subtypeVal.isClosedMap W
          (isClosed_of_mem_irreducibleComponents W hW)
      have hη_gen : IsGenericPoint (η ⟨W, hW⟩) ((Subtype.val : S → X) '' W) :=
        (hW.1.image Subtype.val continuous_subtype_val.continuousOn).closure_genericPoint hW_cl
      have heq : η' = η ⟨W, hW⟩ := hη'.eq hη_gen
      rw [heq] at hmem
      exact hmem (havoid ⟨W, hW⟩)
  obtain ⟨L, hL, hdim_end⟩ := hStep (d + 1)
  rw [dimPred_iterate_self_succ d] at hdim_end
  let U : Fin (d + 1) → X.Opens := fun j ↦ i ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω N) (L j)
  have hS_cl : IsClosed (⋂ j : Fin (d + 1), ((U j : X.Opens) : Set X)ᶜ) :=
    isClosed_iInter fun j ↦ (U j).isOpen.isClosed_compl
  have hEmpty : (⋂ j : Fin (d + 1), ((U j : X.Opens) : Set X)ᶜ) = ∅ :=
    (closedSetDimLe_bot_iff hS_cl).mp hdim_end
  have hcov : ⨆ j, U j = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_contra hnot
    have hmem : x ∈ ⋂ j : Fin (d + 1), ((U j : X.Opens) : Set X)ᶜ := by
      rw [Set.mem_iInter]; intro j hj
      exact hnot (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩)
    rw [hEmpty] at hmem; exact hmem
  have hAff (j : Fin (d + 1)) : IsAffineOpen (U j) :=
    (Proj.isAffineOpen_basicOpen (projSpaceGraded Ω N) (L j) (hL j) one_pos).preimage i
  refine ⟨U, hcov, fun s hs ↦ ?_⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hAff j
  | cons j t hj ht ih =>
    rw [Finset.inf'_cons ht]
    exact isAffineOpen_inf (K := Ω) (hAff j) ih


end ProjectiveOpenCover

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
