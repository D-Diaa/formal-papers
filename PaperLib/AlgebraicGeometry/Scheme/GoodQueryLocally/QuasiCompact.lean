/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.GoodQueryLocally.AffineCommunication
public import Mathlib.AlgebraicGeometry.Artinian

import Mathlib.Algebra.Field.ULift

/-!
# Quasi-Compact Globalization and Non-Locality of Global Finiteness

This module establishes the finite affine-cover globalization theorem for quasi-compact schemes
equipped with a Zariski-local property arising from an affine-local commutative-ring property,
proves the corresponding finite affine-cover characterizations for Noetherian and Artinian schemes,
and constructs explicit multi-point (`Nontrivial ↥X`) scheme counterexamples proving that
quasi-compactness and global finiteness fail both Zariski open-cover ascent and open-immersion
descent inside `namespace PaperLib.AlgebraicGeometry`. All results are proved unconditionally
under standard Lean axioms:

- **Finite affine-cover globalization**: for a scheme property `P` with affine object property `Q`
  (`AlgebraicGeometry.HasAffineObjectProperty P Q`), a scheme `X` satisfies both `P X` and
  `CompactSpace X` if and only if `X` admits a finite open cover by affine schemes whose global
  sections satisfy `Q`
  (`PaperLib.AlgebraicGeometry.HasAffineObjectProperty.iff_exists_finite_affine_openCover`), or
  equivalently a `Finset` of `X.affineOpens` covering `X` whose sections satisfy `Q`
  (`PaperLib.AlgebraicGeometry.HasAffineObjectProperty.iff_exists_finset_affineOpens`). Directly
  from the open-cover characterizations of Noetherian and locally Artinian schemes, we likewise
  obtain the finite affine-cover characterizations of `AlgebraicGeometry.IsNoetherian`
  (`PaperLib.AlgebraicGeometry.isNoetherian_iff_exists_finite_affine_openCover`) and
  `AlgebraicGeometry.IsArtinianScheme`
  (`PaperLib.AlgebraicGeometry.isArtinianScheme_iff_exists_finite_affine_openCover`).
- **Failure of Zariski open-cover ascent**: the countable coproduct
  `PaperLib.AlgebraicGeometry.countableSpecRatCoprod` (`∐ fun _ : ℕ ↦ Spec (.of ℚ)`) has
  nontrivial underlying space and is covered by quasi-compact Artinian and Noetherian affine
  schemes, hence is both locally Artinian
  (`PaperLib.AlgebraicGeometry.isLocallyArtinian_countableSpecRatCoprod`) and locally Noetherian
  (`PaperLib.AlgebraicGeometry.isLocallyNoetherian_countableSpecRatCoprod`), yet is not
  quasi-compact (`PaperLib.AlgebraicGeometry.not_compactSpace_countableSpecRatCoprod`). Passing to
  a universe-lifted copy of `ℚ` proves at every universe level `u` that
  `PaperLib.AlgebraicGeometry.compactSpaceProp`, `AlgebraicGeometry.IsNoetherian`, and
  `AlgebraicGeometry.IsArtinianScheme` are not Zariski-local.
- **Failure of open-immersion descent**: the affine scheme `Spec (.of (MvPolynomial ℕ ℚ))` is
  quasi-compact (`PaperLib.AlgebraicGeometry.compactSpace_spec_mvPolynomial_nat_rat`), yet its open
  subscheme `PaperLib.AlgebraicGeometry.infiniteCoordBasicOpenUnion` (`⨆ n : ℕ, D(X_n)`) is not
  quasi-compact (`PaperLib.AlgebraicGeometry.not_isCompact_infiniteCoordBasicOpenUnion`,
  `PaperLib.AlgebraicGeometry.not_compactSpace_infiniteCoordBasicOpenUnion`); lifting to any
  universe `u` proves that `PaperLib.AlgebraicGeometry.compactSpaceProp` does not respect open
  immersions (`PaperLib.AlgebraicGeometry.not_respectsOpenImmersion_compactSpaceProp`).

## Main definitions

- `PaperLib.AlgebraicGeometry.countableSpecRatCoprod`: countable coproduct scheme
  `∐ fun _ : ℕ ↦ Spec (.of ℚ)` witnessing failure of Zariski open-cover ascent.
- `PaperLib.AlgebraicGeometry.compactSpaceProp`: the `ObjectProperty Scheme.{u}` asserting
  quasi-compactness (`CompactSpace X`), closed under scheme isomorphisms.
- `PaperLib.AlgebraicGeometry.infiniteCoordBasicOpenUnion`: the open subscheme
  `⨆ n : ℕ, D(X_n)` of `Spec (.of (MvPolynomial ℕ ℚ))` witnessing failure of open-immersion descent.

## Main results

- `PaperLib.AlgebraicGeometry.HasAffineObjectProperty.iff_exists_finite_affine_openCover`,
  `PaperLib.AlgebraicGeometry.HasAffineObjectProperty.iff_exists_finset_affineOpens`: finite
  affine-cover and `Finset X.affineOpens` characterizations of `P X ∧ CompactSpace X`.
- `PaperLib.AlgebraicGeometry.isNoetherian_iff_exists_finite_affine_openCover`,
  `PaperLib.AlgebraicGeometry.isArtinianScheme_iff_exists_finite_affine_openCover`: finite
  affine-cover characterizations of Noetherian and Artinian schemes.
- `PaperLib.AlgebraicGeometry.not_isZariskiLocal_compactSpaceProp`,
  `PaperLib.AlgebraicGeometry.not_isZariskiLocal_isNoetherian`,
  `PaperLib.AlgebraicGeometry.not_isZariskiLocal_isArtinianScheme`: universe-polymorphic
  refutations of Zariski open-cover ascent via countable coproducts of `Spec`.
- `PaperLib.AlgebraicGeometry.not_isCompact_infiniteCoordBasicOpenUnion`,
  `PaperLib.AlgebraicGeometry.not_compactSpace_infiniteCoordBasicOpenUnion`,
  `PaperLib.AlgebraicGeometry.not_respectsOpenImmersion_compactSpaceProp`: universe-polymorphic
  refutation of open-immersion descent for quasi-compactness.

## References

- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166,
  Ch. I, §§2, 6, ISBN 978-3-540-05113-8.
- [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Ch. II, §3, ISBN 0-387-90244-9, MR463157.
- [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 01OZ (Noetherian
  schemes).

## Tags

scheme, quasi-compact, Noetherian scheme, Artinian scheme, Zariski-local, affine communication
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

universe u

private lemma isAffine_affineCover_finiteSubcover (X : Scheme.{u}) [CompactSpace X]
    (i : X.affineCover.finiteSubcover.I₀) :
    IsAffine (X.affineCover.finiteSubcover.X i) := by
  rw [show X.affineCover.finiteSubcover.X i = _ from X.affineCover.finiteSubcover_X i]
  infer_instance

private lemma sup_id_add_one_notMem (F : Finset ℕ) : F.sup id + 1 ∉ F := by
  intro hm
  have hle : id (F.sup id + 1) ≤ F.sup id := Finset.le_sup hm
  dsimp at hle
  omega

/-! ### Finite affine-cover globalization -/

/-- **Quasi-Compact Globalization (open-cover form)**: if `P` has affine object property `Q`, then
a scheme `X` satisfies both `P X` and `CompactSpace X` if and only if `X` admits a finite open
cover by affine schemes whose global section rings satisfy `Q`. -/
theorem HasAffineObjectProperty.iff_exists_finite_affine_openCover
    (P : ObjectProperty Scheme.{u}) {Q : ObjectProperty CommRingCat.{u}}
    [HasAffineObjectProperty P Q] {X : Scheme.{u}} :
    (P X ∧ CompactSpace X) ↔
      ∃ (𝒰 : Scheme.OpenCover.{u} X),
        Finite 𝒰.I₀ ∧ (∀ i, IsAffine (𝒰.X i)) ∧ ∀ i, Q Γ(𝒰.X i, ⊤) := by
  constructor
  · rintro ⟨hPX, hComp⟩
    let 𝒰 : Scheme.OpenCover.{u} X := X.affineCover.finiteSubcover
    have hAff : ∀ i, IsAffine (𝒰.X i) := isAffine_affineCover_finiteSubcover X
    exact ⟨𝒰, inferInstance, hAff,
      (AlgebraicGeometry.HasAffineObjectProperty.iff_of_affine_openCover P 𝒰).mp hPX⟩
  · rintro ⟨𝒰, hFin, hAff, hQ⟩
    have : ∀ i, CompactSpace (𝒰.X i) := fun i ↦
      have := hAff i
      inferInstance
    exact ⟨(AlgebraicGeometry.HasAffineObjectProperty.iff_of_affine_openCover P 𝒰).mpr hQ,
      𝒰.compactSpace⟩

/-- **Quasi-Compact Globalization (`Finset` affine-opens form)**: if `P` has affine object property
`Q`, then `P X ∧ CompactSpace X` holds if and only if `X` is covered by a `Finset` of affine opens
`s : Finset X.affineOpens` such that `Q Γ(X, U)` holds for every `U ∈ s`. -/
theorem HasAffineObjectProperty.iff_exists_finset_affineOpens
    (P : ObjectProperty Scheme.{u}) {Q : ObjectProperty CommRingCat.{u}}
    [HasAffineObjectProperty P Q] {X : Scheme.{u}} :
    (P X ∧ CompactSpace X) ↔
      ∃ s : Finset X.affineOpens, (⨆ U ∈ s, (U : X.Opens)) = ⊤ ∧ ∀ U ∈ s, Q Γ(X, U) := by
  constructor
  · -- Step 1: extract a finite subcover of `X.affineOpens` from compactness of `⊤`.
    rintro ⟨hPX, hComp⟩
    have htop : IsCompact (X := X) (⊤ : X.Opens) := by
      simpa using CompactSpace.isCompact_univ
    obtain ⟨s, hs, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp htop
    refine ⟨hs.toFinset, ?_, fun U _ ↦
      (AlgebraicGeometry.HasAffineObjectProperty.iff_forall_affineOpens P X).mp hPX U⟩
    simpa using e.symm
  · -- Step 2: glue `P` via `HasAffineObjectProperty` and recover compactness from the `Finset`.
    rintro ⟨s, hs, hQ⟩
    have hcov : (⨆ U : s, (U.1 : X.Opens)) = ⊤ := by
      simpa [iSup_subtype] using hs
    have hPX : P X :=
      (AlgebraicGeometry.HasAffineObjectProperty.iff_of_iSup_eq_top P (S := fun U : s ↦ U.1)
        hcov).mpr fun U ↦ hQ U.1 U.2
    have htop : IsCompact (X := X) (⊤ : X.Opens) :=
      isCompact_iff_finite_and_eq_biUnion_affineOpens.mpr
        ⟨(s : Set X.affineOpens), s.finite_toSet, by simpa using hs.symm⟩
    exact ⟨hPX, isCompact_univ_iff.mp (by simpa using htop)⟩

/-- A scheme `X` is Noetherian if and only if it admits a finite open cover by affine schemes whose
global section rings are Noetherian rings. -/
theorem isNoetherian_iff_exists_finite_affine_openCover {X : Scheme.{u}} :
    IsNoetherian X ↔
      ∃ (𝒰 : Scheme.OpenCover.{u} X),
        Finite 𝒰.I₀ ∧ (∀ i, IsAffine (𝒰.X i)) ∧ ∀ i, IsNoetherianRing Γ(𝒰.X i, ⊤) := by
  constructor
  · intro hN
    let 𝒰 : Scheme.OpenCover.{u} X := X.affineCover.finiteSubcover
    have hAff : ∀ i, IsAffine (𝒰.X i) := isAffine_affineCover_finiteSubcover X
    exact ⟨𝒰, inferInstance, hAff,
      (isNoetherian_iff_of_finite_affine_openCover (𝒰 := 𝒰)).mp hN⟩
  · rintro ⟨𝒰, hFin, hAff, hQ⟩
    exact (isNoetherian_iff_of_finite_affine_openCover (𝒰 := 𝒰)).mpr hQ

/-- A scheme `X` is Artinian if and only if it admits a finite open cover by affine schemes whose
global section rings are Artinian rings. -/
theorem isArtinianScheme_iff_exists_finite_affine_openCover {X : Scheme.{u}} :
    IsArtinianScheme X ↔
      ∃ (𝒰 : Scheme.OpenCover.{u} X),
        Finite 𝒰.I₀ ∧ (∀ i, IsAffine (𝒰.X i)) ∧ ∀ i, IsArtinianRing Γ(𝒰.X i, ⊤) := by
  constructor
  · -- Step 1: take a finite affine subcover and transport local Artinianity to `Spec Γ(𝒰.X i, ⊤)`.
    intro hA
    let 𝒰 : Scheme.OpenCover.{u} X := X.affineCover.finiteSubcover
    have hAff : ∀ i, IsAffine (𝒰.X i) := isAffine_affineCover_finiteSubcover X
    refine ⟨𝒰, inferInstance, hAff, fun i ↦ ?_⟩
    have : IsAffine (𝒰.X i) := hAff i
    have : IsLocallyArtinian (𝒰.X i) :=
      (isLocallyArtinian_iff_openCover 𝒰).mp hA.toIsLocallyArtinian i
    have : IsLocallyArtinian (Spec Γ(𝒰.X i, ⊤)) :=
      IsLocallyArtinian.of_isImmersion (𝒰.X i).isoSpec.inv
    exact Scheme.isLocallyArtinianScheme_Spec.mp inferInstance
  · -- Step 2: deduce local Artinianity by open-cover descent and compactness from the finite cover.
    rintro ⟨𝒰, hFin, hAff, hQ⟩
    have : ∀ i, IsAffine (𝒰.X i) := hAff
    have : ∀ i, CompactSpace (𝒰.X i) := fun _ ↦ inferInstance
    have hLoc : IsLocallyArtinian X := by
      refine (isLocallyArtinian_iff_openCover 𝒰).mpr fun i ↦ ?_
      have : IsLocallyArtinian (Spec Γ(𝒰.X i, ⊤)) :=
        Scheme.isLocallyArtinianScheme_Spec.mpr (hQ i)
      exact IsLocallyArtinian.of_isImmersion (𝒰.X i).isoSpec.hom
    exact (isArtinianScheme_iff X).mpr ⟨hLoc, 𝒰.compactSpace⟩

/-! ### Failure of Zariski open-cover ascent -/

private lemma not_compactSpace_countableCoprod_spec (R : Type u) [Field R] :
    ¬ CompactSpace ((∐ fun _ : ℕ ↦ Spec (.of R) : Scheme.{u})) := by
  intro hComp
  -- Step 1: extract a finite subcover `F : Finset ℕ` of the coproduct summand opens.
  let g : ℕ → Scheme.{u} := fun _ ↦ Spec (.of R)
  let pt : Spec (.of R) := Classical.arbitrary _
  let Y : Scheme.{u} := ∐ g
  let U : ℕ → Y.Opens := fun n ↦ (Sigma.ι g n).opensRange
  have hcov : (Set.univ : Set ↥Y) ⊆ ⋃ n : ℕ, (U n : Set ↥Y) := by
    intro x _
    obtain ⟨n, y, rfl⟩ := (sigmaOpenCover g).exists_eq x
    exact Set.mem_iUnion.mpr ⟨n, y, rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ (U n : Set ↥Y))
    (fun n ↦ (U n).isOpen) hcov
  -- Step 2: test `m = F.sup id + 1 ∉ F` to derive a summand-index contradiction.
  let m : ℕ := F.sup id + 1
  have hmF : m ∉ F := sup_id_add_one_notMem F
  obtain ⟨n, hnF, y, hy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (Sigma.ι g m pt)))
  have hmn : n = m := congrArg Sigma.fst ((sigmaι_eq_iff g n m y pt).mp hy)
  exact hmF (hmn ▸ hnF)

private lemma not_isZariskiLocal_of_spec_ulift_rat
    (P : ObjectProperty Scheme.{u})
    (hRat : P (Spec (.of (ULift.{u} ℚ))))
    (hImp : ∀ X : Scheme.{u}, P X → CompactSpace X) :
    ¬ IsZariskiLocal P := by
  intro hZ
  have hcov : P ((∐ fun _ : ℕ ↦ Spec (.of (ULift.{u} ℚ)) : Scheme.{u})) :=
    IsZariskiLocal.of_openCover (P := P)
      (sigmaOpenCover (fun _ : ℕ ↦ Spec (.of (ULift.{u} ℚ)))) fun _ ↦ hRat
  exact not_compactSpace_countableCoprod_spec (ULift.{u} ℚ) (hImp _ hcov)

/-- The countable coproduct `∐_{n : ℕ} Spec ℚ` in `Scheme.{0}`, serving as a multi-point locally
Artinian and locally Noetherian scheme that fails to be quasi-compact. -/
noncomputable def countableSpecRatCoprod : Scheme.{0} :=
  ∐ fun _ : ℕ ↦ Spec (.of ℚ)

/-- Definitional unfolding of `countableSpecRatCoprod`. -/
lemma countableSpecRatCoprod_def :
    countableSpecRatCoprod = ∐ fun _ : ℕ ↦ Spec (.of ℚ) := by
  rfl

/-- The underlying topological space of `countableSpecRatCoprod` has at least two distinct points
(for instance, the unique points of the `0` and `1` summands). -/
theorem nontrivial_countableSpecRatCoprod : Nontrivial ↥countableSpecRatCoprod := by
  let g : ℕ → Scheme.{0} := fun _ ↦ Spec (.of ℚ)
  let pt : Spec (.of ℚ) := Classical.arbitrary _
  refine ⟨Sigma.ι g 0 pt, Sigma.ι g 1 pt, fun h ↦ ?_⟩
  have heq := (sigmaι_eq_iff g 0 1 pt pt).mp h
  exact Nat.zero_ne_one (congrArg Sigma.fst heq)

/-- `countableSpecRatCoprod` is locally Artinian, since its canonical coproduct open cover consists
of copies of `Spec (.of ℚ)`. -/
theorem isLocallyArtinian_countableSpecRatCoprod :
    IsLocallyArtinian countableSpecRatCoprod := by
  rw [countableSpecRatCoprod_def,
    isLocallyArtinian_iff_openCover (sigmaOpenCover (fun _ : ℕ ↦ Spec (.of ℚ)))]
  intro _
  change IsLocallyArtinian (Spec (.of ℚ))
  exact Scheme.isLocallyArtinianScheme_Spec.mpr (inferInstanceAs (IsArtinianRing ℚ))

/-- `countableSpecRatCoprod` is locally Noetherian. -/
theorem isLocallyNoetherian_countableSpecRatCoprod :
    IsLocallyNoetherian countableSpecRatCoprod :=
  have := isLocallyArtinian_countableSpecRatCoprod
  inferInstance

/-- `countableSpecRatCoprod` is not quasi-compact: its pairwise disjoint nonempty open summands
admit no finite subcover. -/
theorem not_compactSpace_countableSpecRatCoprod :
    ¬ CompactSpace countableSpecRatCoprod := by
  rw [countableSpecRatCoprod_def]
  exact not_compactSpace_countableCoprod_spec ℚ

/-- Although locally Noetherian, `countableSpecRatCoprod` is not a Noetherian scheme. -/
theorem not_isNoetherian_countableSpecRatCoprod :
    ¬ IsNoetherian countableSpecRatCoprod :=
  fun h ↦ not_compactSpace_countableSpecRatCoprod h.toCompactSpace

/-- Although locally Artinian, `countableSpecRatCoprod` is not an Artinian scheme. -/
theorem not_isArtinianScheme_countableSpecRatCoprod :
    ¬ IsArtinianScheme countableSpecRatCoprod :=
  fun h ↦ not_compactSpace_countableSpecRatCoprod h.toCompactSpace

/-- The object property on `Scheme.{u}` asserting that the underlying topological space of a scheme
is quasi-compact (`CompactSpace X`). -/
def compactSpaceProp : ObjectProperty Scheme.{u} :=
  fun X ↦ CompactSpace X

/-- Definitional equality for `compactSpaceProp`. -/
lemma compactSpaceProp_def :
    compactSpaceProp.{u} = fun X : Scheme.{u} ↦ CompactSpace X := by
  rfl

/-- Pointwise logical characterization of `compactSpaceProp`. -/
@[grind =]
theorem compactSpaceProp_apply (X : Scheme.{u}) :
    compactSpaceProp X ↔ CompactSpace X :=
  Iff.rfl

/-- Quasi-compactness of schemes is invariant under scheme isomorphisms. -/
instance instIsClosedUnderIsomorphismsCompactSpaceProp :
    compactSpaceProp.{u}.IsClosedUnderIsomorphisms where
  of_iso {_ _} e hX :=
    have : CompactSpace _ := hX
    e.hom.homeomorph.compactSpace

/-- Quasi-compactness (`compactSpaceProp.{u}`) is not a Zariski-local property of schemes. -/
theorem not_isZariskiLocal_compactSpaceProp :
    ¬ IsZariskiLocal compactSpaceProp.{u} :=
  not_isZariskiLocal_of_spec_ulift_rat compactSpaceProp.{u}
    ((compactSpaceProp_apply _).mpr (inferInstanceAs (CompactSpace (Spec (.of (ULift.{u} ℚ))))))
    (fun _ h ↦ h)

/-- Being a Noetherian scheme is not a Zariski-local property on `Scheme.{u}`. -/
theorem not_isZariskiLocal_isNoetherian :
    ¬ IsZariskiLocal (fun X : Scheme.{u} ↦ IsNoetherian X) :=
  not_isZariskiLocal_of_spec_ulift_rat (fun X : Scheme.{u} ↦ IsNoetherian X)
    (inferInstanceAs (IsNoetherian (Spec (.of (ULift.{u} ℚ)))))
    (fun _ h ↦ h.toCompactSpace)

/-- Being an Artinian scheme is not a Zariski-local property on `Scheme.{u}`. -/
theorem not_isZariskiLocal_isArtinianScheme :
    ¬ IsZariskiLocal (fun X : Scheme.{u} ↦ IsArtinianScheme X) :=
  not_isZariskiLocal_of_spec_ulift_rat (fun X : Scheme.{u} ↦ IsArtinianScheme X)
    (Scheme.isArtinianScheme_Spec.mpr (inferInstanceAs (IsArtinianRing (ULift.{u} ℚ))))
    (fun _ h ↦ h.toCompactSpace)

/-! ### Failure of open-immersion descent -/

private noncomputable def coordBasicOpenUnion (R : Type u) [CommRing R] :
    (Spec (.of (MvPolynomial ℕ R))).Opens :=
  ⨆ n : ℕ, (Spec (.of (MvPolynomial ℕ R))).basicOpen
    ((Scheme.ΓSpecIso (.of (MvPolynomial ℕ R))).inv (MvPolynomial.X n))

private lemma mem_coordBasicOpenUnion_iff {R : Type u} [CommRing R]
    (p : Spec (.of (MvPolynomial ℕ R))) :
    p ∈ coordBasicOpenUnion R ↔ ∃ n : ℕ, MvPolynomial.X n ∉ p.asIdeal := by
  rw [coordBasicOpenUnion, Opens.mem_iSup]
  refine exists_congr fun n ↦ ?_
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

private lemma not_isCompact_coordBasicOpenUnion (R : Type u) [Field R] :
    ¬ IsCompact (coordBasicOpenUnion R : Set (Spec (.of (MvPolynomial ℕ R)))) := by
  intro hComp
  -- Step 1: extract a finite subcover `F : Finset ℕ` of `{D(X_n)}`.
  let X0 : Scheme.{u} := Spec (.of (MvPolynomial ℕ R))
  let U : ℕ → X0.Opens := fun n ↦
    X0.basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial ℕ R))).inv (MvPolynomial.X n))
  have hcov : (coordBasicOpenUnion R : Set X0) ⊆ ⋃ n : ℕ, (U n : Set X0) := by
    rw [coordBasicOpenUnion, Opens.coe_iSup]
  obtain ⟨F, hF⟩ := hComp.elim_finite_subcover (fun n ↦ (U n : Set X0))
    (fun n ↦ (U n).isOpen) hcov
  -- Step 2: form the prime kernel vanishing on `X_k` (`k ∈ F`) and sending `X_m ↦ 1` (`m ∉ F`).
  let m : ℕ := F.sup id + 1
  have hmF : m ∉ F := sup_id_add_one_notMem F
  let φ : MvPolynomial ℕ R →+* R :=
    MvPolynomial.eval (fun k ↦ if k ∈ F then 0 else 1)
  let p : Spec (.of (MvPolynomial ℕ R)) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  -- Step 3: verify `p ∈ D(X_m) ⊆ U` yet `p ∉ D(X_k)` for every `k ∈ F`.
  have hp_mem : p ∈ coordBasicOpenUnion R := by
    rw [mem_coordBasicOpenUnion_iff]
    refine ⟨m, ?_⟩
    change φ (MvPolynomial.X m) ≠ 0
    simp [φ, hmF]
  obtain ⟨k, hkF, hpk⟩ := Set.mem_iUnion₂.mp (hF hp_mem)
  have hpk' : MvPolynomial.X k ∉ p.asIdeal := by
    change p ∈ (Spec (.of (MvPolynomial ℕ R))).basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial ℕ R))).inv (MvPolynomial.X k)) at hpk
    rw [basicOpen_eq_of_affine] at hpk
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hpk
  apply hpk'
  change φ (MvPolynomial.X k) = 0
  simp [φ, hkF]

private lemma not_compactSpace_coordBasicOpenUnion (R : Type u) [Field R] :
    ¬ CompactSpace (coordBasicOpenUnion R : Scheme.{u}) := by
  rw [← isCompact_univ_iff]
  intro h
  apply not_isCompact_coordBasicOpenUnion R
  simpa [Set.image_univ, Scheme.Opens.range_ι] using
    h.image (coordBasicOpenUnion R).ι.continuous

/-- Being an affine scheme, `Spec (.of (MvPolynomial ℕ ℚ))` is quasi-compact. -/
theorem compactSpace_spec_mvPolynomial_nat_rat :
    CompactSpace (Spec (.of (MvPolynomial ℕ ℚ))) :=
  inferInstance

/-- The open subscheme `⋃_{n : ℕ} D(X_n)` of `Spec (.of (MvPolynomial ℕ ℚ))`, i.e., the union of
the principal basic opens of all coordinate variables `X_n`. -/
noncomputable def infiniteCoordBasicOpenUnion :
    (Spec (.of (MvPolynomial ℕ ℚ))).Opens :=
  coordBasicOpenUnion ℚ

/-- Definitional unfolding of `infiniteCoordBasicOpenUnion`. -/
lemma infiniteCoordBasicOpenUnion_def :
    infiniteCoordBasicOpenUnion =
      ⨆ n : ℕ, (Spec (.of (MvPolynomial ℕ ℚ))).basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ))).inv (MvPolynomial.X n)) := by
  rfl

/-- A prime ideal `p` of `MvPolynomial ℕ ℚ` belongs to `infiniteCoordBasicOpenUnion` if and only if
some coordinate variable `X_n` does not lie in `p`. -/
@[grind =]
theorem mem_infiniteCoordBasicOpenUnion_iff
    (p : Spec (.of (MvPolynomial ℕ ℚ))) :
    p ∈ infiniteCoordBasicOpenUnion ↔ ∃ n : ℕ, MvPolynomial.X n ∉ p.asIdeal :=
  mem_coordBasicOpenUnion_iff p

/-- The open subset `infiniteCoordBasicOpenUnion` of `Spec (.of (MvPolynomial ℕ ℚ))` is not
quasi-compact: for any finite subcollection `F : Finset ℕ`, the kernel of evaluation sending
`X_k ↦ 0` (`k ∈ F`) and `X_k ↦ 1` (`k ∉ F`) lies in `D(X_m)` for `m = F.sup id + 1 ∉ F` while
missing `⋃ k ∈ F, D(X_k)`. -/
theorem not_isCompact_infiniteCoordBasicOpenUnion :
    ¬ IsCompact (infiniteCoordBasicOpenUnion : Set (Spec (.of (MvPolynomial ℕ ℚ)))) :=
  not_isCompact_coordBasicOpenUnion ℚ

/-- Viewed as an open subscheme of `Spec (.of (MvPolynomial ℕ ℚ))`,
`infiniteCoordBasicOpenUnion` is not quasi-compact. -/
theorem not_compactSpace_infiniteCoordBasicOpenUnion :
    ¬ CompactSpace (infiniteCoordBasicOpenUnion : Scheme.{0}) :=
  not_compactSpace_coordBasicOpenUnion ℚ

/-- Quasi-compactness (`compactSpaceProp.{u}`) does not respect open immersions of schemes, since
the open subscheme inclusion into `Spec (.of (MvPolynomial ℕ (ULift.{u} ℚ)))` from the union of
all coordinate principal basic opens has non-quasi-compact source. -/
theorem not_respectsOpenImmersion_compactSpaceProp :
    ¬ RespectsOpenImmersion compactSpaceProp.{u} := by
  intro hOpen
  exact not_compactSpace_coordBasicOpenUnion (ULift.{u} ℚ)
    (hOpen.opens (coordBasicOpenUnion (ULift.{u} ℚ))
      ((compactSpaceProp_apply _).mpr inferInstance))

end PaperLib.AlgebraicGeometry
