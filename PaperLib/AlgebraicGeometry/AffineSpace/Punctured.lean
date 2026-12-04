/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace

import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Punctured Affine Spaces, Principal Open Covers, and Algebraic Hartogs Rigidity

For a commutative ring `R` and an index type `ι`, the punctured affine space
`TauCeti.puncturedAffineSpaceOpens R ι` inside `Spec R[Xᵢ | i ∈ ι]` is the open complement of the
origin locus `V({Xᵢ | i ∈ ι})`, underlying the `Spec R`-scheme `TauCeti.puncturedAffineSpace R ι`.
This module develops its principal coordinate charts, standard affine open cover, topological and
algebro-geometric properties across all cardinalities of `ι`, algebraic Hartogs extension for
quasi-coherent module sheaves and global regular functions, and the complete affineness and
quasi-affineness dichotomies.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.coordBasicOpen`, `coordOpenImmersion`,
  `coordBasicOpenIsoSpecAway`, `coordAwayChart`, `affineOpenCover`: principal coordinate opens
  `D(Xᵢ)`, chart embeddings, and the standard affine open cover of `𝔸^ι_R \ {0}`.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.sectionsRingHom`, `instAlgebraSections`,
  `sectionsAlgHom`: global regular function comparison homomorphisms from `R[Xᵢ]`.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.isoSpecAwayOfUnique`,
  `awayUniqueAlgEquivLaurent`, `isoSpecLaurentOfUnique`,
  `puncturedAffineSpaceIsoLaurentOfUnique`: canonical torus identifications in dimension one.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.sectionsRingEquiv`, `sectionsAlgEquiv`:
  algebraic Hartogs global section isomorphisms for nontrivial index sets `ι`.

## Main results

- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.puncturedAffineSpaceOpens_eq_iSup`,
  `instIsSeparated`, `compactSpace_iff`, `quasiCompact_inclusion_iff`, `isQuasiAffine_iff`:
  coordinate union decomposition, separatedness, and exact quasi-compactness / quasi-affineness
  criteria.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.nonempty_iff`,
  `puncturedAffineSpaceOpens_eq_bot_iff`, `irreducibleSpace_spec_mvPolynomial_iff`,
  `dense_puncturedAffineSpaceOpens`, `instIrreducibleSpace`, `isIntegral_iff`: nonemptiness,
  density, irreducibility, and integrality criteria.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.puncturedAffineSpaceOpens_eq_bot_of_isEmpty`,
  `puncturedAffineSpaceOpens_eq_coordBasicOpen_of_unique`, `injective_inclusion_appTop`,
  `not_surjective_inclusion_appTop_of_unique`, `not_isIso_inclusion_appTop_of_unique`:
  low-dimensional regimes.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.isWeaklyRegular_X_pair`,
  `bijective_toOpenLinear_of_isWeaklyRegular`, `bijective_tilde_toOpen_of_isWeaklyRegular`,
  `bijective_toOpenLinear_of_flat`, `bijective_tilde_toOpen_of_flat`, `isIso_inclusion_appTop`,
  `isIso_inclusion_appTop_iff`: algebraic Hartogs extension on modules and global regular
  functions.
- `PaperLib.AlgebraicGeometry.AffineSpace.Punctured.instIsOpenImmersionToSpecΓ`, `not_isAffine`,
  `isAffine_iff`, `isAffineOpen_iff`: open immersion `toSpecΓ` and affineness dichotomy.

## References

* [W. Bruns and J. Herzog, *Cohen-Macaulay Rings*][brunsHerzog1998] (1998), Cambridge Studies in
  Advanced Mathematics 39, Cambridge University Press, Cambridge, Ch. 1,
  doi:10.1017/CBO9780511608681, ISBN 0-521-56674-6.
* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, Ch. I, Exercise 3.6; Ch. II, §2, ISBN 0-387-90244-9,
  MR463157.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 01P6, Lemma 31.5.11
  (Tag 0E9I).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingTheory.Sequence

namespace PaperLib.AlgebraicGeometry.AffineSpace.Punctured

open TauCeti

universe u v

/-! ### Private helpers for prime points and dimension-one localizations -/

private def singleUnitPrime {R : Type (max u v)} [CommRing R] {ι : Type v}
    (i : ι) (q : PrimeSpectrum R) : Spec (.of (MvPolynomial ι R)) := by
  classical
  exact PrimeSpectrum.comap (MvPolynomial.eval (Pi.single i (1 : R))) q

private lemma nontrivial_of_nonempty_primeSpectrum {R : Type*} [CommRing R]
    (h : Nonempty (PrimeSpectrum R)) : Nontrivial R :=
  let ⟨p⟩ := h
  ⟨⟨0, 1, fun h01 ↦ p.isPrime.one_notMem (h01 ▸ p.asIdeal.zero_mem)⟩⟩

private lemma subsingleton_sections_of_isEmpty_scheme {X : Scheme.{u}} [IsEmpty X] :
    Subsingleton Γ(X, ⊤) :=
  CommRingCat.subsingleton_of_isTerminal <| X.sheaf.isTerminalOfEqEmpty (Subsingleton.elim _ _)

private lemma isUnit_toLaurent_uniqueAlgEquiv_X {R : Type*} [CommRing R] {ι : Type*} [Unique ι] :
    IsUnit
      ((Polynomial.toLaurent.comp (MvPolynomial.uniqueAlgEquiv R ι).toRingHom)
        (MvPolynomial.X (default : ι))) := by
  change IsUnit (Polynomial.toLaurent (MvPolynomial.uniqueAlgEquiv R ι (MvPolynomial.X default)))
  rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X, Polynomial.toLaurent_X]
  exact LaurentPolynomial.isUnit_T 1

private def awayUniqueToLaurent (R : Type*) [CommRing R] (ι : Type*) [Unique ι] :
    Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R) →+*
      LaurentPolynomial R :=
  IsLocalization.Away.lift (MvPolynomial.X (default : ι) : MvPolynomial ι R)
    (isUnit_toLaurent_uniqueAlgEquiv_X (R := R) (ι := ι))

private def awayUniqueUnitX (R : Type*) [CommRing R] (ι : Type*) [Unique ι] :
    (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))ˣ :=
  ⟨algebraMap (MvPolynomial ι R) _ (MvPolynomial.X (default : ι)),
    IsLocalization.Away.invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R),
    IsLocalization.Away.mul_invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R),
    (mul_comm _ _).trans
      (IsLocalization.Away.mul_invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R))⟩

private lemma awayUniqueToLaurent_algebraMap_X (R : Type*) [CommRing R] (ι : Type*) [Unique ι] :
    awayUniqueToLaurent R ι
        (algebraMap (MvPolynomial ι R)
          (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))
          (MvPolynomial.X (default : ι))) =
      LaurentPolynomial.T 1 := by
  rw [awayUniqueToLaurent, IsLocalization.Away.lift_eq]
  change Polynomial.toLaurent (MvPolynomial.uniqueAlgEquiv R ι (MvPolynomial.X default)) = _
  rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X, Polynomial.toLaurent_X]

private lemma awayUniqueToLaurent_invSelf (R : Type*) [CommRing R] (ι : Type*) [Unique ι] :
    awayUniqueToLaurent R ι
        (IsLocalization.Away.invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R)) =
      LaurentPolynomial.T (-1) := by
  refine (IsUnit.mul_right_inj (LaurentPolynomial.isUnit_T 1)).mp ?_
  calc
    LaurentPolynomial.T 1 *
        awayUniqueToLaurent R ι
          (IsLocalization.Away.invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R)) =
      awayUniqueToLaurent R ι
        (algebraMap (MvPolynomial ι R) _ (MvPolynomial.X (default : ι)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R)) := by
      rw [map_mul, awayUniqueToLaurent_algebraMap_X]
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
    _ = LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-! ### Principal coordinate charts and standard affine open cover -/

section CoordinateCharts

variable (R : Type (max u v)) [CommRing R]

/-- The `i`-th principal coordinate open subset `D(Xᵢ) ⊆ Spec R[Xₖ]` where `Xᵢ` does not
vanish. -/
@[expose] def coordBasicOpen {ι : Type v} (i : ι) : (Spec (.of (MvPolynomial ι R))).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X i)

/-- Definitional formula for `coordBasicOpen R i` as
`PrimeSpectrum.basicOpen (MvPolynomial.X i)`. -/
theorem coordBasicOpen_def {ι : Type v} (i : ι) :
    coordBasicOpen R i = PrimeSpectrum.basicOpen (MvPolynomial.X i) := rfl

variable {R} in
/-- A prime ideal `x ∈ Spec R[Xₖ]` lies in `D(Xᵢ)` iff `Xᵢ ∉ x.asIdeal`. -/
@[simp, grind =]
theorem mem_coordBasicOpen_iff {ι : Type v} {i : ι} {x : Spec (.of (MvPolynomial ι R))} :
    x ∈ coordBasicOpen R i ↔ (MvPolynomial.X i : MvPolynomial ι R) ∉ x.asIdeal :=
  PrimeSpectrum.mem_basicOpen (MvPolynomial.X i) x

/-- Each principal coordinate open `D(Xᵢ)` is an affine open subset of `Spec R[Xₖ]`. -/
theorem isAffineOpen_coordBasicOpen {ι : Type v} (i : ι) : IsAffineOpen (coordBasicOpen R i) :=
  IsAffineOpen.Spec_basicOpen (R := .of (MvPolynomial ι R)) (MvPolynomial.X i)

/-- The open subscheme `D(Xᵢ)` is an affine scheme. -/
instance instIsAffineCoordBasicOpen {ι : Type v} (i : ι) :
    IsAffine (coordBasicOpen R i).toScheme := isAffineOpen_coordBasicOpen R i

/-- Every principal coordinate open `D(Xᵢ)` lies inside punctured affine space `𝔸^ι_R \ {0}`. -/
theorem coordBasicOpen_le {ι : Type v} (i : ι) :
    coordBasicOpen R i ≤ puncturedAffineSpaceOpens R ι := fun x hx ↦
  (mem_puncturedAffineSpaceOpens_iff R ι x).mpr fun h0 ↦
    (mem_coordBasicOpen_iff.mp hx) (h0 ⟨i, rfl⟩)

/-- The canonical open immersion `D(Xᵢ) ↪ 𝔸^ι_R \ {0}` factoring `D(Xᵢ) ↪ Spec R[Xₖ]`. -/
@[expose] def coordOpenImmersion {ι : Type v} (i : ι) :
    (coordBasicOpen R i).toScheme ⟶ (puncturedAffineSpaceOpens R ι).toScheme :=
  Scheme.homOfLE _ (coordBasicOpen_le R i)

/-- Definitional formula for `coordOpenImmersion R i` via `Scheme.homOfLE`. -/
theorem coordOpenImmersion_def {ι : Type v} (i : ι) :
    coordOpenImmersion R i = Scheme.homOfLE _ (coordBasicOpen_le R i) := rfl

/-- `coordOpenImmersion R i` is an open immersion of schemes. -/
instance instIsOpenImmersionCoordOpenImmersion {ι : Type v} (i : ι) :
    IsOpenImmersion (coordOpenImmersion R i) :=
  inferInstanceAs (IsOpenImmersion (Scheme.homOfLE _ (coordBasicOpen_le R i)))

/-- `coordOpenImmersion R i` followed by the inclusion into `Spec R[Xₖ]` equals `(D(Xᵢ)).ι`. -/
@[reassoc (attr := simp)]
theorem coordOpenImmersion_inclusion {ι : Type v} (i : ι) :
    coordOpenImmersion R i ≫ (puncturedAffineSpaceOpens R ι).ι = (coordBasicOpen R i).ι :=
  Scheme.homOfLE_ι _ (coordBasicOpen_le R i)

/-- The open range of `coordOpenImmersion R i` is the preimage of `D(Xᵢ)` in `𝔸^ι_R \ {0}`. -/
@[simp]
theorem opensRange_coordOpenImmersion {ι : Type v} (i : ι) :
    (coordOpenImmersion R i).opensRange =
      (puncturedAffineSpaceOpens R ι).ι ⁻¹ᵁ coordBasicOpen R i := by
  apply Opens.ext; ext u; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hu ↦ ?_⟩
  · subst hx
    change ((coordOpenImmersion R i ≫ (puncturedAffineSpaceOpens R ι).ι) x) ∈ coordBasicOpen R i
    rw [coordOpenImmersion_inclusion]
    have hmem : (coordBasicOpen R i).ι x ∈ Set.range (coordBasicOpen R i).ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at hmem
  · have hmem : (puncturedAffineSpaceOpens R ι).ι u ∈ Set.range (coordBasicOpen R i).ι := by
      rw [Scheme.Opens.range_ι]; exact hu
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, (puncturedAffineSpaceOpens R ι).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, coordOpenImmersion_inclusion, hx]

/-- Canonical scheme isomorphism `D(Xᵢ) ≅ Spec R[Xₖ][Xᵢ⁻¹]`. -/
@[expose] def coordBasicOpenIsoSpecAway {ι : Type v} (i : ι) :
    (coordBasicOpen R i).toScheme ≅
      Spec (.of (Localization.Away (MvPolynomial.X i : MvPolynomial ι R))) :=
  basicOpenIsoSpecAway (R := .of (MvPolynomial ι R)) (MvPolynomial.X i)

/-- Definitional formula for `coordBasicOpenIsoSpecAway R i` via `basicOpenIsoSpecAway`. -/
theorem coordBasicOpenIsoSpecAway_def {ι : Type v} (i : ι) :
    coordBasicOpenIsoSpecAway R i =
      basicOpenIsoSpecAway (R := .of (MvPolynomial ι R)) (MvPolynomial.X i) := rfl

/-- The `i`-th principal coordinate affine chart `Spec R[Xₖ][Xᵢ⁻¹] ↪ 𝔸^ι_R \ {0}`. -/
@[expose] def coordAwayChart {ι : Type v} (i : ι) :
    Spec (.of (Localization.Away (MvPolynomial.X i : MvPolynomial ι R))) ⟶
      (puncturedAffineSpaceOpens R ι).toScheme :=
  (coordBasicOpenIsoSpecAway R i).inv ≫ coordOpenImmersion R i

/-- Definitional factorization of `coordAwayChart R i` through `coordBasicOpenIsoSpecAway`. -/
theorem coordAwayChart_def {ι : Type v} (i : ι) :
    coordAwayChart R i = (coordBasicOpenIsoSpecAway R i).inv ≫ coordOpenImmersion R i := rfl

/-- Composing `coordAwayChart R i` with the inclusion into `Spec R[Xₖ]` yields the spectrum
morphism of localization at `Xᵢ`. -/
@[reassoc (attr := simp)]
theorem coordAwayChart_inclusion {ι : Type v} (i : ι) :
    coordAwayChart R i ≫ (puncturedAffineSpaceOpens R ι).ι =
      Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι R) (Localization.Away (MvPolynomial.X i)))) := by
  rw [coordAwayChart_def, Category.assoc, coordOpenImmersion_inclusion, Iso.inv_comp_eq]
  exact (basicOpenIsoSpecAway_hom_SpecMap (R := .of (MvPolynomial ι R)) (MvPolynomial.X i)).symm

/-- Each coordinate localization chart `coordAwayChart R i` is an open immersion. -/
instance instIsOpenImmersionCoordAwayChart {ι : Type v} (i : ι) :
    IsOpenImmersion (coordAwayChart R i) := by
  have : IsOpenImmersion (coordAwayChart R i ≫ (puncturedAffineSpaceOpens R ι).ι) := by
    rw [coordAwayChart_inclusion]; infer_instance
  exact IsOpenImmersion.of_comp (coordAwayChart R i) (puncturedAffineSpaceOpens R ι).ι

/-- Composing `(coordBasicOpenIsoSpecAway R i).hom` with `coordAwayChart R i` recovers
`coordOpenImmersion R i`. -/
@[reassoc (attr := simp)]
theorem coordBasicOpenIsoSpecAway_hom_coordAwayChart {ι : Type v} (i : ι) :
    (coordBasicOpenIsoSpecAway R i).hom ≫ coordAwayChart R i = coordOpenImmersion R i := by
  rw [coordAwayChart_def, Iso.hom_inv_id_assoc]

/-- The open range of `coordAwayChart R i` is the preimage of `D(Xᵢ)` in `𝔸^ι_R \ {0}`. -/
@[simp]
theorem opensRange_coordAwayChart {ι : Type v} (i : ι) :
    (coordAwayChart R i).opensRange =
      (puncturedAffineSpaceOpens R ι).ι ⁻¹ᵁ coordBasicOpen R i := by
  rw [← opensRange_coordOpenImmersion]; apply Opens.ext; ext u
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨(coordBasicOpenIsoSpecAway R i).inv z, hz⟩,
    fun ⟨y, hy⟩ ↦ ⟨(coordBasicOpenIsoSpecAway R i).hom y, by
      rw [← Scheme.Hom.comp_apply, coordBasicOpenIsoSpecAway_hom_coordAwayChart, hy]⟩⟩

variable {R} in
/-- A prime ideal `x ∈ Spec R[Xₖ]` lies in punctured affine space iff `x ∈ D(Xᵢ)` for some `i`. -/
theorem mem_puncturedAffineSpaceOpens_iff_exists_coordBasicOpen {ι : Type v}
    {x : Spec (.of (MvPolynomial ι R))} :
    x ∈ puncturedAffineSpaceOpens R ι ↔ ∃ i : ι, x ∈ coordBasicOpen R i := by
  rw [mem_puncturedAffineSpaceOpens_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ hx ↦ mem_coordBasicOpen_iff.mp hi (hx ⟨i, rfl⟩)⟩
  by_contra! h; exact hx fun p ⟨i, hp⟩ ↦ hp ▸ not_not.mp (mem_coordBasicOpen_iff.not.mp (h i))

/-- **Coordinate union decomposition.** In `(Spec R[Xᵢ]).Opens`, punctured affine space equals the
supremum `⨆ i : ι, D(Xᵢ)` of all principal coordinate opens. -/
theorem puncturedAffineSpaceOpens_eq_iSup (ι : Type v) :
    puncturedAffineSpaceOpens R ι = ⨆ i : ι, coordBasicOpen R i :=
  Opens.ext <| Set.ext fun x ↦ by
    rw [Opens.coe_iSup, Set.mem_iUnion]
    exact mem_puncturedAffineSpaceOpens_iff_exists_coordBasicOpen

/-- Every point of `𝔸^ι_R \ {0}` maps into `D(Xᵢ)` for some coordinate `i : ι`. -/
theorem exists_coordBasicOpen_of_point {ι : Type v}
    (x : (puncturedAffineSpaceOpens R ι).toScheme) :
    ∃ i : ι, (puncturedAffineSpaceOpens R ι).ι x ∈ coordBasicOpen R i := by
  have hx : (puncturedAffineSpaceOpens R ι).ι x ∈ puncturedAffineSpaceOpens R ι := by
    change (puncturedAffineSpaceOpens R ι).ι x ∈
      (puncturedAffineSpaceOpens R ι : Set (Spec (.of (MvPolynomial ι R))))
    rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  exact mem_puncturedAffineSpaceOpens_iff_exists_coordBasicOpen.mp hx

/-- **Standard principal affine open cover of punctured affine space.** -/
@[expose] def affineOpenCover (ι : Type v) :
    Scheme.AffineOpenCover.{v, max u v} (puncturedAffineSpaceOpens R ι).toScheme where
  I₀ := ι
  X i := .of (Localization.Away (MvPolynomial.X i : MvPolynomial ι R))
  f i := coordAwayChart R i
  idx x := (exists_coordBasicOpen_of_point R x).choose
  covers x := by
    have hrange := congrArg SetLike.coe (opensRange_coordAwayChart R
      (exists_coordBasicOpen_of_point R x).choose)
    change x ∈ Set.range _; rw [show Set.range (coordAwayChart R _) = _ from hrange]
    exact (exists_coordBasicOpen_of_point R x).choose_spec

/-- The index type of `affineOpenCover R ι` is `ι`. -/
@[simp]
theorem affineOpenCover_I₀ (ι : Type v) : (affineOpenCover R ι).I₀ = ι := rfl

/-- The `i`-th chart ring of `affineOpenCover R ι` is `R[Xₖ][Xᵢ⁻¹]`. -/
@[simp]
theorem affineOpenCover_X {ι : Type v} (i : ι) :
    (affineOpenCover R ι).X i = .of (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)) :=
  rfl

/-- The `i`-th chart morphism of `affineOpenCover R ι` is `coordAwayChart R i`. -/
@[simp]
theorem affineOpenCover_f {ι : Type v} (i : ι) :
    (affineOpenCover R ι).f i = coordAwayChart R i := rfl

end CoordinateCharts

private lemma singleUnitPrime_mem_coordBasicOpen_iff {R : Type (max u v)} [CommRing R]
    {ι : Type v} (i j : ι) (q : PrimeSpectrum R) :
    singleUnitPrime i q ∈ coordBasicOpen R j ↔ i = j := by
  classical
  rw [mem_coordBasicOpen_iff]
  change MvPolynomial.eval (Pi.single i (1 : R)) (MvPolynomial.X j) ∉ q.asIdeal ↔ i = j
  rw [MvPolynomial.eval_X]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same]
    exact iff_of_true q.isPrime.one_notMem rfl
  · rw [Pi.single_eq_of_ne (Ne.symm hij)]
    exact iff_of_false (not_not.mpr q.asIdeal.zero_mem) hij

/-! ### Separatedness, quasi-compactness, quasi-affineness, and density -/

section TopologicalAndGeometricProperties

variable (R : Type (max u v)) [CommRing R] (ι : Type v)

/-- Punctured affine space `(puncturedAffineSpaceOpens R ι).toScheme` is unconditionally
separated. -/
scoped instance instIsSeparated : (puncturedAffineSpaceOpens R ι).toScheme.IsSeparated where
  isSeparated_terminal_from := by
    rw [← terminal.comp_from (puncturedAffineSpaceOpens R ι).ι]; infer_instance

/-- Every pairwise overlap of principal coordinate charts is an affine scheme. -/
instance instIsAffinePullbackCoordAwayChart {i j : ι} :
    IsAffine (pullback (coordAwayChart R i) (coordAwayChart R j)) :=
  IsAffine.of_isPullback
    (pullback_map_diagonal_isPullback (coordAwayChart R i) (coordAwayChart R j)
      (terminal.from (puncturedAffineSpaceOpens R ι).toScheme)).flip

/-- When `R` is subsingleton, punctured affine space as a scheme is empty. -/
scoped instance instIsEmptyOfSubsingleton [Subsingleton R] :
    IsEmpty (puncturedAffineSpaceOpens R ι).toScheme :=
  have : IsEmpty (Spec (.of (MvPolynomial ι R))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (MvPolynomial ι R)))
  Function.isEmpty (puncturedAffineSpaceOpens R ι).ι

/-- For finite `ι`, `(puncturedAffineSpaceOpens R ι).toScheme` is quasi-compact. -/
scoped instance instCompactSpace [Finite ι] :
    CompactSpace (puncturedAffineSpaceOpens R ι).toScheme := by
  have hcomp : IsCompact (Set.range (puncturedAffineSpaceOpens R ι).ι) := by
    rw [Scheme.Opens.range_ι, puncturedAffineSpaceOpens_eq_iSup, Opens.coe_iSup]
    exact isCompact_iUnion fun i ↦ PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X i)
  have : CompactSpace (Set.range (puncturedAffineSpaceOpens R ι).ι) :=
    isCompact_iff_compactSpace.mp hcomp
  exact (puncturedAffineSpaceOpens R ι).ι.isOpenEmbedding.isEmbedding.toHomeomorph.symm.compactSpace

/-- For finite `ι`, the open immersion `j_{R, ι} : 𝔸^ι_R \ {0} ↪ Spec R[Xᵢ]` is
quasi-compact. -/
scoped instance instQuasiCompactInclusion [Finite ι] :
    QuasiCompact (puncturedAffineSpaceOpens R ι).ι := inferInstance

/-- For finite `ι`, the structure morphism `𝔸^ι_R \ {0} ⟶ Spec R` is quasi-compact. -/
scoped instance instQuasiCompactHom [Finite ι] : QuasiCompact (puncturedAffineSpace R ι).hom :=
  inferInstanceAs (QuasiCompact ((puncturedAffineSpaceOpens R ι).ι ≫
    ((algSpec (.of R)).obj (op (CommAlgCat.of R (MvPolynomial ι R)))).hom))

/-- For finite `ι`, `(puncturedAffineSpaceOpens R ι).toScheme` is a quasi-affine scheme. -/
scoped instance instIsQuasiAffine [Finite ι] :
    (puncturedAffineSpaceOpens R ι).toScheme.IsQuasiAffine :=
  Scheme.IsQuasiAffine.of_isImmersion (puncturedAffineSpaceOpens R ι).ι

/-- Over nontrivial `R` and infinite `ι`, punctured affine space is not quasi-compact. -/
theorem not_compactSpace_of_infinite [Nontrivial R] [Infinite ι] :
    ¬ CompactSpace (puncturedAffineSpaceOpens R ι).toScheme := by
  intro hcs; classical
  have hcomp : IsCompact (puncturedAffineSpaceOpens R ι : Set (Spec (.of (MvPolynomial ι R)))) := by
    rw [← Scheme.Opens.range_ι]; exact isCompact_range (puncturedAffineSpaceOpens R ι).ι.continuous
  have hcov : (puncturedAffineSpaceOpens R ι : Set (Spec (.of (MvPolynomial ι R)))) ⊆
      ⋃ i : ι, (coordBasicOpen R i : Set (Spec (.of (MvPolynomial ι R)))) := by
    rw [puncturedAffineSpaceOpens_eq_iSup, Opens.coe_iSup]
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun i : ι ↦ (coordBasicOpen R i : Set (Spec (.of (MvPolynomial ι R)))))
    (fun i ↦ (coordBasicOpen R i).isOpen) hcov
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have hpm : singleUnitPrime m q ∈ coordBasicOpen R m :=
    (singleUnitPrime_mem_coordBasicOpen_iff m m q).mpr rfl
  obtain ⟨i, hiF, hpi⟩ := Set.mem_iUnion₂.mp (hF (coordBasicOpen_le R m hpm))
  exact hm (((singleUnitPrime_mem_coordBasicOpen_iff m i q).mp hpi) ▸ hiF)

/-- Exact quasi-compactness characterization: `Subsingleton R ∨ Finite ι`. -/
theorem compactSpace_iff :
    CompactSpace (puncturedAffineSpaceOpens R ι).toScheme ↔ Subsingleton R ∨ Finite ι := by
  refine ⟨fun hcs ↦ ?_, fun h ↦ h.elim (fun _ ↦ inferInstance) (fun _ ↦ instCompactSpace R ι)⟩
  by_contra! h; obtain ⟨hR, hι⟩ := h; exact not_compactSpace_of_infinite R ι hcs

/-- Exact characterization of quasi-compactness of the open immersion `j_{R, ι}`. -/
theorem quasiCompact_inclusion_iff :
    QuasiCompact (puncturedAffineSpaceOpens R ι).ι ↔ Subsingleton R ∨ Finite ι :=
  (quasiCompact_iff_compactSpace (puncturedAffineSpaceOpens R ι).ι).trans (compactSpace_iff R ι)

/-- Over nontrivial `R` and infinite `ι`, punctured affine space is not `Scheme.IsQuasiAffine`. -/
theorem not_isQuasiAffine_of_infinite [Nontrivial R] [Infinite ι] :
    ¬ (puncturedAffineSpaceOpens R ι).toScheme.IsQuasiAffine := fun hqa ↦
  not_compactSpace_of_infinite R ι hqa.toCompactSpace

/-- Exact quasi-affineness characterization: `Subsingleton R ∨ Finite ι`. -/
theorem isQuasiAffine_iff :
    (puncturedAffineSpaceOpens R ι).toScheme.IsQuasiAffine ↔ Subsingleton R ∨ Finite ι := by
  refine ⟨fun hqa ↦ (compactSpace_iff R ι).mp hqa.toCompactSpace, ?_⟩
  rintro (hR | hι)
  · exact Scheme.IsQuasiAffine.of_isImmersion (puncturedAffineSpaceOpens R ι).ι
  · exact instIsQuasiAffine R ι

/-- Over a nontrivial ring `R` and nonempty index set `ι`, punctured affine space is nonempty. -/
scoped instance nonempty_of_nontrivial [Nontrivial R] [Nonempty ι] :
    Nonempty (puncturedAffineSpaceOpens R ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  exact ⟨⟨singleUnitPrime i₀ q,
    coordBasicOpen_le R i₀ ((singleUnitPrime_mem_coordBasicOpen_iff i₀ i₀ q).mpr rfl)⟩⟩

/-- Over a nontrivial ring `R` and nonempty index set `ι`, the scheme `𝔸^ι_R \ {0}` is
nonempty. -/
scoped instance nonemptyToSchemeOfNontrivial [Nontrivial R] [Nonempty ι] :
    Nonempty (puncturedAffineSpaceOpens R ι).toScheme := by
  obtain ⟨⟨x, hx⟩⟩ := nonempty_of_nontrivial R ι
  have hrange : x ∈ Set.range (puncturedAffineSpaceOpens R ι).ι := by
    rw [Scheme.Opens.range_ι]; exact hx
  exact ⟨hrange.choose⟩

/-- Punctured affine space is nonempty if and only if `R` is nontrivial and `ι` is nonempty. -/
theorem nonempty_iff :
    Nonempty (puncturedAffineSpaceOpens R ι) ↔ Nontrivial R ∧ Nonempty ι := by
  refine ⟨fun ⟨⟨p, hp⟩⟩ ↦ ?_, fun ⟨_, _⟩ ↦ nonempty_of_nontrivial R ι⟩
  obtain ⟨i, -⟩ := mem_puncturedAffineSpaceOpens_iff_exists_coordBasicOpen.mp hp
  have : Nontrivial (MvPolynomial ι R) :=
    nontrivial_of_nonempty_primeSpectrum ⟨(p : PrimeSpectrum (MvPolynomial ι R))⟩
  refine ⟨?_, ⟨i⟩⟩
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  exact false_of_nontrivial_of_subsingleton (MvPolynomial ι R)

/-- `(puncturedAffineSpaceOpens R ι).toScheme` is nonempty iff `R` is nontrivial and `ι`
nonempty. -/
theorem nonempty_toScheme_iff :
    Nonempty (puncturedAffineSpaceOpens R ι).toScheme ↔ Nontrivial R ∧ Nonempty ι := by
  refine ⟨fun ⟨x⟩ ↦ (nonempty_iff R ι).mp ?_, fun ⟨_, _⟩ ↦ nonemptyToSchemeOfNontrivial R ι⟩
  obtain ⟨i, hi⟩ := exists_coordBasicOpen_of_point R x
  exact ⟨⟨(puncturedAffineSpaceOpens R ι).ι x, coordBasicOpen_le R i hi⟩⟩

/-- Punctured affine space equals `⊥` if and only if `R` is subsingleton or `ι` is empty. -/
theorem puncturedAffineSpaceOpens_eq_bot_iff :
    puncturedAffineSpaceOpens R ι = ⊥ ↔ Subsingleton R ∨ IsEmpty ι := by
  have hne : (puncturedAffineSpaceOpens R ι : Set (Spec (.of (MvPolynomial ι R)))).Nonempty ↔
      Nonempty (puncturedAffineSpaceOpens R ι) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩, fun ⟨⟨x, hx⟩⟩ ↦ ⟨x, hx⟩⟩
  rw [← Opens.not_nonempty_iff_eq_bot, hne, nonempty_iff, not_and_or,
    not_nontrivial_iff_subsingleton, not_nonempty_iff]

/-- The affine space `Spec R[Xᵢ]` is irreducible if and only if `Spec R` is irreducible. -/
theorem irreducibleSpace_spec_mvPolynomial_iff :
    IrreducibleSpace (Spec (.of (MvPolynomial ι R))) ↔ IrreducibleSpace (PrimeSpectrum R) := by
  change IrreducibleSpace (PrimeSpectrum (MvPolynomial ι R)) ↔ IrreducibleSpace (PrimeSpectrum R)
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical,
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  refine ⟨fun hP ↦ ?_, fun hR ↦ ?_⟩
  · have hcomap : Ideal.comap (MvPolynomial.C : R →+* MvPolynomial ι R)
        (nilradical (MvPolynomial ι R)) = nilradical R := by
      ext r; simp only [Ideal.mem_comap, mem_nilradical]
      exact ⟨fun h ↦ by simpa using h.map MvPolynomial.constantCoeff,
        fun hr ↦ hr.map MvPolynomial.C⟩
    exact hcomap ▸ hP.comap MvPolynomial.C
  · let φ : MvPolynomial ι R →+* MvPolynomial ι (R ⧸ nilradical R) :=
      MvPolynomial.map (Ideal.Quotient.mk (nilradical R))
    have hker : nilradical (MvPolynomial ι R) = RingHom.ker φ := by
      ext P
      simp only [mem_nilradical, MvPolynomial.isNilpotent_iff, RingHom.mem_ker,
        MvPolynomial.ext_iff]
      refine forall_congr' fun m ↦ ?_
      have hc : (φ P).coeff m = Ideal.Quotient.mk (nilradical R) (P.coeff m) :=
        MvPolynomial.coeff_map _ _ _
      have hz : (0 : MvPolynomial ι (R ⧸ nilradical R)).coeff m = 0 := rfl
      rw [hc, hz, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    exact hker ▸ RingHom.ker_isPrime φ

/-- When `Spec R` is irreducible and `ι` is nonempty, `puncturedAffineSpaceOpens R ι` is Zariski
dense in `Spec R[Xᵢ]`. -/
theorem dense_puncturedAffineSpaceOpens [Nonempty ι] [IrreducibleSpace (PrimeSpectrum R)] :
    Dense (puncturedAffineSpaceOpens R ι : Set (Spec (.of (MvPolynomial ι R)))) := by
  have : Nontrivial R := nontrivial_of_nonempty_primeSpectrum IrreducibleSpace.toNonempty
  have : IrreducibleSpace (Spec (.of (MvPolynomial ι R))) :=
    (irreducibleSpace_spec_mvPolynomial_iff R ι).mpr ‹_›
  obtain ⟨⟨x, hx⟩⟩ := nonempty_of_nontrivial R ι
  exact (puncturedAffineSpaceOpens R ι).isOpen.dense ⟨x, hx⟩

/-- When `Spec R` is irreducible and `ι` is nonempty, `(puncturedAffineSpaceOpens R ι).toScheme`
is an irreducible topological space. -/
scoped instance instIrreducibleSpace [Nonempty ι] [IrreducibleSpace (PrimeSpectrum R)] :
    IrreducibleSpace (puncturedAffineSpaceOpens R ι).toScheme := by
  have : Nontrivial R := nontrivial_of_nonempty_primeSpectrum IrreducibleSpace.toNonempty
  have : IrreducibleSpace (Spec (.of (MvPolynomial ι R))) :=
    (irreducibleSpace_spec_mvPolynomial_iff R ι).mpr ‹_›
  exact { toPreirreducibleSpace :=
            (puncturedAffineSpaceOpens R ι).ι.isOpenEmbedding.preirreducibleSpace
          toNonempty := nonemptyToSchemeOfNontrivial R ι }

/-- Over an integral domain `R` and nonempty `ι`, `(puncturedAffineSpaceOpens R ι).toScheme` is an
integral scheme. -/
scoped instance instIsIntegral [IsDomain R] [Nonempty ι] :
    AlgebraicGeometry.IsIntegral (puncturedAffineSpaceOpens R ι).toScheme :=
  isIntegral_of_isOpenImmersion (puncturedAffineSpaceOpens R ι).ι

/-- Exact integrality characterization: `IsDomain R ∧ Nonempty ι`. -/
theorem isIntegral_iff :
    AlgebraicGeometry.IsIntegral (puncturedAffineSpaceOpens R ι).toScheme ↔
      IsDomain R ∧ Nonempty ι := by
  refine ⟨fun hint ↦ ?_, fun ⟨_, _⟩ ↦ instIsIntegral R ι⟩
  obtain ⟨hR, ⟨i₀⟩⟩ := (nonempty_toScheme_iff R ι).mp hint.nonempty
  let x₀ : MvPolynomial ι R := MvPolynomial.X i₀
  let A := Localization.Away x₀
  have hinjLoc : Function.Injective (algebraMap (MvPolynomial ι R) A) :=
    IsLocalization.injective A (M := Submonoid.powers x₀) fun y ⟨k, hk⟩ ↦
      hk ▸ ((MvPolynomial.isRegular_X (R := R) (n := i₀)).pow k).mem_nonZeroDivisors
  have hinjR : Function.Injective (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R (MvPolynomial ι R) A]
    exact hinjLoc.comp (MvPolynomial.C_injective ι R)
  have : Nontrivial A := hinjR.nontrivial
  have : Nonempty (Spec (.of A)) := inferInstanceAs (Nonempty (PrimeSpectrum A))
  have hintA : AlgebraicGeometry.IsIntegral (Spec (.of A)) :=
    isIntegral_of_isOpenImmersion (coordAwayChart R i₀)
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp hintA
  exact ⟨hinjR.isDomain (algebraMap R A), ⟨i₀⟩⟩

end TopologicalAndGeometricProperties

/-! ### Low-dimensional regimes: empty index (`[IsEmpty ι]`) and singleton Laurent torus -/

section DimensionZero

variable (R : Type (max u v)) [CommRing R] (ι : Type v) [IsEmpty ι]

/-- In dimension zero (`[IsEmpty ι]`), punctured affine space is `⊥`. -/
@[scoped simp]
theorem puncturedAffineSpaceOpens_eq_bot_of_isEmpty : puncturedAffineSpaceOpens R ι = ⊥ :=
  (puncturedAffineSpaceOpens_eq_bot_iff R ι).mpr (Or.inr ‹_›)

/-- In dimension zero (`[IsEmpty ι]`), `(puncturedAffineSpaceOpens R ι).toScheme` is empty. -/
scoped instance isEmpty_of_isEmpty : IsEmpty (puncturedAffineSpaceOpens R ι).toScheme := by
  rw [← not_nonempty_iff, nonempty_toScheme_iff]
  rintro ⟨_, hne⟩; exact not_nonempty_iff.mpr ‹IsEmpty ι› hne

/-- In dimension zero (`[IsEmpty ι]`), punctured affine space is an affine scheme (empty). -/
scoped instance isAffine_of_isEmpty : IsAffine (puncturedAffineSpaceOpens R ι).toScheme :=
  AlgebraicGeometry.isAffine_of_isEmpty

/-- In dimension zero (`[IsEmpty ι]`), the global section ring is subsingleton (the zero
ring). -/
scoped instance subsingleton_sections_of_isEmpty :
    Subsingleton Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
  subsingleton_sections_of_isEmpty_scheme

end DimensionZero

section GlobalSectionsAlgebra

variable (R : Type (max u v)) [CommRing R] (ι : Type v)

/-- The canonical ring homomorphism `R[Xᵢ] →+* Γ(𝔸^ι_R \ {0}, 𝒪)`. -/
@[expose] def sectionsRingHom :
    MvPolynomial ι R →+* Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
  ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv ≫ (puncturedAffineSpaceOpens R ι).ι.appTop).hom

/-- Definitional formula for `sectionsRingHom R ι` via `Scheme.ΓSpecIso` and restriction. -/
theorem sectionsRingHom_def :
    sectionsRingHom R ι =
      ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv ≫
        (puncturedAffineSpaceOpens R ι).ι.appTop).hom := rfl

/-- Evaluation of `sectionsRingHom R ι` on a polynomial `P : R[Xᵢ]`. -/
theorem sectionsRingHom_apply (P : MvPolynomial ι R) :
    sectionsRingHom R ι P =
      (puncturedAffineSpaceOpens R ι).ι.appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv P) := rfl

/-- Canonical `R`-algebra structure on `Γ(𝔸^ι_R \ {0}, 𝒪)` via constant polynomials. -/
scoped instance instAlgebraSections :
    Algebra R Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
  ((sectionsRingHom R ι).comp MvPolynomial.C).toAlgebra

/-- The canonical `R`-algebra homomorphism `R[Xᵢ] →ₐ[R] Γ(𝔸^ι_R \ {0}, 𝒪)`. -/
@[expose] def sectionsAlgHom :
    MvPolynomial ι R →ₐ[R] Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
  { sectionsRingHom R ι with commutes' _ := rfl }

/-- Definitional formula for the underlying ring homomorphism of `sectionsAlgHom R ι`. -/
theorem sectionsAlgHom_def :
    (sectionsAlgHom R ι : MvPolynomial ι R →+* Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤)) =
      sectionsRingHom R ι := rfl

/-- `sectionsAlgHom R ι` agrees pointwise with `sectionsRingHom R ι`. -/
@[simp]
theorem sectionsAlgHom_apply (P : MvPolynomial ι R) :
    sectionsAlgHom R ι P = sectionsRingHom R ι P := rfl

/-- Over any commutative ring `R` and nonempty `ι`, `(puncturedAffineSpaceOpens R ι).ι.appTop` is
injective. -/
theorem injective_inclusion_appTop [Nonempty ι] :
    Function.Injective (puncturedAffineSpaceOpens R ι).ι.appTop := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let U := puncturedAffineSpaceOpens R ι
  have hreg : IsSMulRegular (MvPolynomial ι R) (MvPolynomial.X i₀ : MvPolynomial ι R) :=
    (MvPolynomial.isRegular_X (R := R) (n := i₀)).left
  have hinj : Function.Injective
      (StructureSheaf.toOpenₗ (MvPolynomial ι R) (MvPolynomial ι R) (U.ι ''ᵁ ⊤)) :=
    TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_injective_of_isSMulRegular hreg
      (by rw [Scheme.Opens.ι_image_top]; exact coordBasicOpen_le R i₀)
  have htop := StructureSheaf.toOpenₗ_top_bijective (R := MvPolynomial ι R) (M := MvPolynomial ι R)
  rw [Scheme.Opens.ι_appTop]; intro a b hab
  obtain ⟨ra, rfl⟩ := htop.2 a; obtain ⟨rb, rfl⟩ := htop.2 b
  exact congrArg _ (hinj hab)

/-- Over a nontrivial commutative ring `R`, no indeterminate `Xᵢ` is a unit in `R[Xₖ]`. -/
theorem not_isUnit_X [Nontrivial R] {i : ι} : ¬ IsUnit (MvPolynomial.X i : MvPolynomial ι R) :=
  fun hu ↦ not_isUnit_zero (M₀ := R) (by simpa using hu.map MvPolynomial.constantCoeff)

end GlobalSectionsAlgebra

section DimensionOne

variable (R : Type (max u v)) [CommRing R] (ι : Type v) [Unique ι]

/-- In dimension one (`[Unique ι]`), punctured affine space equals `D(X_default)`. -/
theorem puncturedAffineSpaceOpens_eq_coordBasicOpen_of_unique :
    puncturedAffineSpaceOpens R ι = coordBasicOpen R default := by
  rw [puncturedAffineSpaceOpens_eq_iSup, iSup_unique]

/-- In dimension one (`[Unique ι]`), `puncturedAffineSpaceOpens R ι` is an affine open subset of
`Spec R[X]`. -/
theorem isAffineOpen_of_unique : IsAffineOpen (puncturedAffineSpaceOpens R ι) :=
  puncturedAffineSpaceOpens_eq_coordBasicOpen_of_unique R ι ▸
    isAffineOpen_coordBasicOpen R default

/-- In dimension one (`[Unique ι]`), `(puncturedAffineSpaceOpens R ι).toScheme` is affine. -/
scoped instance isAffine_of_unique : IsAffine (puncturedAffineSpaceOpens R ι).toScheme :=
  isAffineOpen_of_unique R ι

/-- Canonical scheme isomorphism `𝔸¹_R \ {0} ≅ Spec R[X][X⁻¹]` in dimension one
(`[Unique ι]`). -/
@[expose] def isoSpecAwayOfUnique :
    (puncturedAffineSpaceOpens R ι).toScheme ≅
      Spec (.of (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))) :=
  Scheme.isoOfEq (Spec (.of (MvPolynomial ι R)))
    (puncturedAffineSpaceOpens_eq_coordBasicOpen_of_unique R ι) ≪≫
    coordBasicOpenIsoSpecAway R (default : ι)

/-- Definitional formula for `isoSpecAwayOfUnique R ι`. -/
theorem isoSpecAwayOfUnique_def :
    isoSpecAwayOfUnique R ι =
      Scheme.isoOfEq (Spec (.of (MvPolynomial ι R)))
        (puncturedAffineSpaceOpens_eq_coordBasicOpen_of_unique R ι) ≪≫
        coordBasicOpenIsoSpecAway R (default : ι) := rfl

/-- `(isoSpecAwayOfUnique R ι).inv` equals the principal chart `coordAwayChart R default`. -/
@[simp]
theorem isoSpecAwayOfUnique_inv :
    (isoSpecAwayOfUnique R ι).inv = coordAwayChart R (default : ι) := rfl

/-- In dimension one (`[Unique ι]`), `coordAwayChart R default` is a scheme isomorphism. -/
instance isIso_coordAwayChart_of_unique : IsIso (coordAwayChart R (default : ι)) := by
  rw [← isoSpecAwayOfUnique_inv]; infer_instance

/-- `(isoSpecAwayOfUnique R ι).hom` composed with the localization spectrum map equals the
inclusion `j_{R, ι}`. -/
@[reassoc (attr := simp)]
theorem isoSpecAwayOfUnique_hom_specMap :
    (isoSpecAwayOfUnique R ι).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial ι R)
          (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R)))) =
      (puncturedAffineSpaceOpens R ι).ι := by
  rw [← Iso.eq_inv_comp, isoSpecAwayOfUnique_inv, coordAwayChart_inclusion]

/-- Explicit `R`-algebra isomorphism `R[X_default][X_default⁻¹] ≃ₐ[R] R[T; T⁻¹]`. -/
def awayUniqueAlgEquivLaurent :
    Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R) ≃ₐ[R]
      LaurentPolynomial R := by
  let toFun := awayUniqueToLaurent R ι
  let ux := awayUniqueUnitX R ι
  let invFun : LaurentPolynomial R →+*
      Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R) :=
    LaurentPolynomial.eval₂ ((algebraMap (MvPolynomial ι R) _).comp MvPolynomial.C) ux
  refine AlgEquiv.ofRingEquiv
    (f := RingEquiv.ofRingHom toFun invFun
      (RingHom.ext fun p ↦ ?_)
      (IsLocalization.ringHom_ext (.powers (MvPolynomial.X (default : ι) : MvPolynomial ι R)) ?_))
    (fun r ↦ ?_)
  · -- Step 1: `toFun ∘ invFun = id` on `R[T; T⁻¹]` via `q * T (-n)` normal form.
    induction p using LaurentPolynomial.induction_on_mul_T with
    | _ q n =>
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, map_mul, invFun,
        LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_neg_n, map_pow]
      congr 1
      · induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
        | monomial k r =>
          simp [toFun, awayUniqueToLaurent, ux, awayUniqueUnitX, IsLocalization.Away.lift_eq,
            Polynomial.eval₂_monomial, Polynomial.toLaurent_X]
      · rw [show toFun (ux⁻¹.val) = LaurentPolynomial.T (-1) from
          awayUniqueToLaurent_invSelf R ι, LaurentPolynomial.T_pow, mul_neg_one]
  · -- Step 2: `invFun ∘ toFun = id` on generators `C r` and `X i` of `R[Xᵢ]`.
    apply MvPolynomial.ringHom_ext
    · intro r; simp [toFun, awayUniqueToLaurent, invFun, IsLocalization.Away.lift_eq]
    · intro i; rw [Unique.eq_default i]
      simp [toFun, awayUniqueToLaurent, invFun, ux, awayUniqueUnitX,
        IsLocalization.Away.lift_eq, Polynomial.toLaurent_X]
  · -- Step 3: `R`-linearity on `algebraMap R _ r`.
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial ι R)
      (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))]
    change toFun (algebraMap (MvPolynomial ι R) _ (MvPolynomial.C r)) = LaurentPolynomial.C r
    simp [toFun, awayUniqueToLaurent, IsLocalization.Away.lift_eq]

/-- `awayUniqueAlgEquivLaurent R ι` sends `X_default` to `LaurentPolynomial.T 1`. -/
@[simp]
theorem awayUniqueAlgEquivLaurent_algebraMap_X :
    awayUniqueAlgEquivLaurent R ι
      (algebraMap (MvPolynomial ι R)
        (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))
        (MvPolynomial.X (default : ι))) = LaurentPolynomial.T 1 :=
  awayUniqueToLaurent_algebraMap_X R ι

/-- `awayUniqueAlgEquivLaurent R ι` sends `X_default⁻¹` to `LaurentPolynomial.T (-1)`. -/
@[simp]
theorem awayUniqueAlgEquivLaurent_invSelf :
    awayUniqueAlgEquivLaurent R ι
      (IsLocalization.Away.invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R)) =
      LaurentPolynomial.T (-1) :=
  awayUniqueToLaurent_invSelf R ι

/-- `(awayUniqueAlgEquivLaurent R ι).symm` sends `LaurentPolynomial.C r` to `algebraMap R _ r`. -/
@[simp]
theorem awayUniqueAlgEquivLaurent_symm_C (r : R) :
    (awayUniqueAlgEquivLaurent R ι).symm (LaurentPolynomial.C r) =
      algebraMap R (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R)) r := by
  apply (awayUniqueAlgEquivLaurent R ι).injective; rw [AlgEquiv.apply_symm_apply]
  exact ((awayUniqueAlgEquivLaurent R ι).commutes r).symm

/-- `(awayUniqueAlgEquivLaurent R ι).symm` sends `T 1` to the image of `X_default`. -/
@[simp]
theorem awayUniqueAlgEquivLaurent_symm_T_one :
    (awayUniqueAlgEquivLaurent R ι).symm (LaurentPolynomial.T 1) =
      algebraMap (MvPolynomial ι R)
        (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))
        (MvPolynomial.X (default : ι)) :=
  (awayUniqueAlgEquivLaurent R ι).symm_apply_eq.mpr
    (awayUniqueAlgEquivLaurent_algebraMap_X R ι).symm

/-- `(awayUniqueAlgEquivLaurent R ι).symm` sends `T (-1)` to `X_default⁻¹`. -/
@[simp]
theorem awayUniqueAlgEquivLaurent_symm_T_neg_one :
    (awayUniqueAlgEquivLaurent R ι).symm (LaurentPolynomial.T (-1)) =
      IsLocalization.Away.invSelf (MvPolynomial.X (default : ι) : MvPolynomial ι R) :=
  (awayUniqueAlgEquivLaurent R ι).symm_apply_eq.mpr (awayUniqueAlgEquivLaurent_invSelf R ι).symm

/-- Canonical scheme isomorphism `𝔸¹_R \ {0} ≅ Spec R[T; T⁻¹]` in dimension one
(`[Unique ι]`). -/
@[expose] def isoSpecLaurentOfUnique :
    (puncturedAffineSpaceOpens R ι).toScheme ≅ Spec (.of (LaurentPolynomial R)) :=
  isoSpecAwayOfUnique R ι ≪≫
    Scheme.Spec.mapIso (awayUniqueAlgEquivLaurent R ι).toRingEquiv.toCommRingCatIso.symm.op

/-- Definitional formula for `isoSpecLaurentOfUnique R ι`. -/
theorem isoSpecLaurentOfUnique_def :
    isoSpecLaurentOfUnique R ι =
      isoSpecAwayOfUnique R ι ≪≫
        Scheme.Spec.mapIso
          (awayUniqueAlgEquivLaurent R ι).toRingEquiv.toCommRingCatIso.symm.op := rfl

/-- `isoSpecLaurentOfUnique R ι` commutes with the structure morphisms to `Spec R`. -/
theorem isoSpecLaurentOfUnique_hom_over_spec :
    (isoSpecLaurentOfUnique R ι).hom ≫
      ((algSpec (.of R)).obj (op (CommAlgCat.of R (LaurentPolynomial R)))).hom =
      (puncturedAffineSpace R ι).hom := by
  have h1 : Spec.map
      (CommRingCat.ofHom (awayUniqueAlgEquivLaurent R ι).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R
        (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R)))) := by
    rw [← Spec.map_comp]
    congr 1; ext r; exact (awayUniqueAlgEquivLaurent R ι).symm.commutes r
  have h2 : CommRingCat.ofHom (algebraMap R
      (Localization.Away (MvPolynomial.X (default : ι) : MvPolynomial ι R))) =
      CommRingCat.ofHom (algebraMap R (MvPolynomial ι R)) ≫
        CommRingCat.ofHom (algebraMap (MvPolynomial ι R) _) := by
    ext r; exact IsScalarTower.algebraMap_apply R (MvPolynomial ι R) _ r
  change ((isoSpecAwayOfUnique R ι).hom ≫
      Spec.map (CommRingCat.ofHom (awayUniqueAlgEquivLaurent R ι).symm.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) =
    (puncturedAffineSpaceOpens R ι).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R)))
  rw [Category.assoc, h1, h2, Spec.map_comp, isoSpecAwayOfUnique_hom_specMap_assoc]

/-- Canonical isomorphism `puncturedAffineSpace R ι ≅ Spec R[T; T⁻¹]` in `Over (Spec R)` in
dimension one (`[Unique ι]`). -/
@[expose] def puncturedAffineSpaceIsoLaurentOfUnique :
    puncturedAffineSpace R ι ≅
      (algSpec (.of R)).obj (op (CommAlgCat.of R (LaurentPolynomial R))) :=
  Over.isoMk (isoSpecLaurentOfUnique R ι) (isoSpecLaurentOfUnique_hom_over_spec R ι)

/-- Definitional formula for `puncturedAffineSpaceIsoLaurentOfUnique R ι` via `Over.isoMk`. -/
theorem puncturedAffineSpaceIsoLaurentOfUnique_def :
    puncturedAffineSpaceIsoLaurentOfUnique R ι =
      Over.isoMk (isoSpecLaurentOfUnique R ι) (isoSpecLaurentOfUnique_hom_over_spec R ι) := rfl

/-- Underlying scheme morphism of `(puncturedAffineSpaceIsoLaurentOfUnique R ι).hom`. -/
@[simp]
theorem puncturedAffineSpaceIsoLaurentOfUnique_hom_left :
    (puncturedAffineSpaceIsoLaurentOfUnique R ι).hom.left = (isoSpecLaurentOfUnique R ι).hom := rfl

/-- Underlying scheme morphism of `(puncturedAffineSpaceIsoLaurentOfUnique R ι).inv`. -/
@[simp]
theorem puncturedAffineSpaceIsoLaurentOfUnique_inv_left :
    (puncturedAffineSpaceIsoLaurentOfUnique R ι).inv.left = (isoSpecLaurentOfUnique R ι).inv := rfl

/-- In dimension one (`[Unique ι]`), `X_default` restricts to a unit in `Γ(𝔸¹_R \ {0}, 𝒪)`. -/
theorem isUnit_sectionsRingHom_X_of_unique :
    IsUnit (sectionsRingHom R ι (MvPolynomial.X (default : ι))) := by
  let X := Spec (.of (MvPolynomial ι R))
  let s : Γ(X, ⊤) := (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X (default : ι))
  have hbo : (puncturedAffineSpaceOpens R ι).ι ''ᵁ ⊤ = X.basicOpen s := by
    rw [Scheme.Opens.ι_image_top, puncturedAffineSpaceOpens_eq_coordBasicOpen_of_unique,
      coordBasicOpen_def]
    exact (basicOpen_eq_of_affine (R := .of (MvPolynomial ι R))
      (MvPolynomial.X (default : ι))).symm
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s) :=
    X.toRingedSpace.isUnit_res_basicOpen s
  change IsUnit ((puncturedAffineSpaceOpens R ι).ι.appTop s); rw [Scheme.Opens.ι_appTop]
  have hmap :
      X.presheaf.map (homOfLE (le_top : (puncturedAffineSpaceOpens R ι).ι ''ᵁ ⊤ ≤ ⊤)).op =
        X.presheaf.map (homOfLE (X.basicOpen_le s)).op ≫ X.presheaf.map (eqToHom hbo).op := by
    rw [← Functor.map_comp, ← op_comp, eqToHom_comp_homOfLE]
  rw [hmap]; exact hu.map (X.presheaf.map (eqToHom hbo).op).hom

/-- In dimension one (`[Unique ι]`) over nontrivial `R`, `j_{R, ι}^*` is not surjective. -/
theorem not_surjective_inclusion_appTop_of_unique [Nontrivial R] :
    ¬ Function.Surjective (puncturedAffineSpaceOpens R ι).ι.appTop := by
  intro hsurj
  have hbij : Function.Bijective (sectionsRingHom R ι) :=
    ⟨(injective_inclusion_appTop R ι).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv).1,
      hsurj.comp (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv).2⟩
  let e : MvPolynomial ι R ≃+* Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
    RingEquiv.ofBijective (sectionsRingHom R ι) hbij
  exact not_isUnit_X R ι
    ((MulEquiv.isUnit_map e.toMulEquiv).mp (isUnit_sectionsRingHom_X_of_unique R ι))

/-- In dimension one (`[Unique ι]`) over nontrivial `R`, `j_{R, ι}^*` is not an isomorphism. -/
theorem not_isIso_inclusion_appTop_of_unique [Nontrivial R] :
    ¬ IsIso (puncturedAffineSpaceOpens R ι).ι.appTop := fun hiso ↦
  not_surjective_inclusion_appTop_of_unique R ι
    ((ConcreteCategory.isIso_iff_bijective (puncturedAffineSpaceOpens R ι).ι.appTop).mp hiso).2

end DimensionOne

/-! ### Algebraic Hartogs extension and the complete affineness dichotomy -/

section HartogsAndAffineness

variable (R : Type (max u v)) [CommRing R]

/-- Over any commutative ring `R`, `[X_{i₀}, X_{i₁}]` (`i₀ ≠ i₁`) is weakly regular on `R[Xᵢ]`. -/
theorem isWeaklyRegular_X_pair {ι : Type v} {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    IsWeaklyRegular (MvPolynomial ι R)
      [(MvPolynomial.X i₀ : MvPolynomial ι R), MvPolynomial.X i₁] :=
  MvPolynomial.isWeaklyRegular_map_X [i₀, i₁] (by simp [hne])

/-- On any flat `R[Xᵢ]`-module `N`, `[X_{i₀}, X_{i₁}]` (`i₀ ≠ i₁`) is weakly `N`-regular. -/
theorem isWeaklyRegular_X_pair_of_flat {ι : Type v} (N : Type (max u v)) [AddCommGroup N]
    [Module (MvPolynomial ι R) N] [Module.Flat (MvPolynomial ι R) N] {i₀ i₁ : ι}
    (hne : i₀ ≠ i₁) :
    IsWeaklyRegular N [(MvPolynomial.X i₀ : MvPolynomial ι R), MvPolynomial.X i₁] :=
  ((TensorProduct.lid (MvPolynomial ι R) N).isWeaklyRegular_congr
    [(MvPolynomial.X i₀ : MvPolynomial ι R), MvPolynomial.X i₁]).mp
    ((isWeaklyRegular_X_pair R hne).isWeaklyRegular_rTensor (M₂ := N))

variable {R} in
/-- **Module-level algebraic Hartogs extension (`StructureSheaf.toOpenₗ` form).** -/
theorem bijective_toOpenLinear_of_isWeaklyRegular {ι : Type v}
    {N : Type (max u v)} [AddCommGroup N] [Module (MvPolynomial ι R) N] {i₀ i₁ : ι}
    (hreg : IsWeaklyRegular N [(MvPolynomial.X i₀ : MvPolynomial ι R), MvPolynomial.X i₁]) :
    Function.Bijective
      (StructureSheaf.toOpenₗ (MvPolynomial ι R) N (puncturedAffineSpaceOpens R ι)) :=
  TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular hreg
    (coordBasicOpen_le R i₀) (coordBasicOpen_le R i₁)

variable {R} in
/-- **Module-level algebraic Hartogs extension (`tilde.toOpen` form).** -/
theorem bijective_tilde_toOpen_of_isWeaklyRegular {ι : Type v}
    (M : ModuleCat.{max u v} (CommRingCat.of (MvPolynomial ι R))) {i₀ i₁ : ι}
    (hreg : IsWeaklyRegular M [(MvPolynomial.X i₀ : MvPolynomial ι R), MvPolynomial.X i₁]) :
    Function.Bijective (tilde.toOpen M (puncturedAffineSpaceOpens R ι)).hom :=
  ((tilde.modulesSpecToSheafIso M).app _).symm.toLinearEquiv.bijective.comp
    (bijective_toOpenLinear_of_isWeaklyRegular hreg)

/-- Whenever `[Nontrivial ι]`, `StructureSheaf.toOpenₗ` is bijective for every flat
`R[Xᵢ]`-module. -/
theorem bijective_toOpenLinear_of_flat (ι : Type v) [Nontrivial ι] (N : Type (max u v))
    [AddCommGroup N] [Module (MvPolynomial ι R) N] [Module.Flat (MvPolynomial ι R) N] :
    Function.Bijective
      (StructureSheaf.toOpenₗ (MvPolynomial ι R) N (puncturedAffineSpaceOpens R ι)) :=
  have ⟨_, _, hne⟩ := exists_pair_ne ι
  bijective_toOpenLinear_of_isWeaklyRegular (isWeaklyRegular_X_pair_of_flat R N hne)

/-- Whenever `[Nontrivial ι]`, `tilde.toOpen M` is bijective for every flat `R[Xᵢ]`-module `M`. -/
theorem bijective_tilde_toOpen_of_flat (ι : Type v) [Nontrivial ι]
    (M : ModuleCat.{max u v} (CommRingCat.of (MvPolynomial ι R)))
    [Module.Flat (MvPolynomial ι R) M] :
    Function.Bijective (tilde.toOpen M (puncturedAffineSpaceOpens R ι)).hom :=
  ((tilde.modulesSpecToSheafIso M).app _).symm.toLinearEquiv.bijective.comp
    (bijective_toOpenLinear_of_flat R ι M)

/-- Whenever `[Nontrivial ι]`, `R[Xᵢ] → Γ(Spec R[Xᵢ], 𝔸^ι_R \ {0})` (`toOpenₗ`) is
bijective. -/
theorem bijective_toOpenLinear_self (ι : Type v) [Nontrivial ι] :
    Function.Bijective
      (StructureSheaf.toOpenₗ (MvPolynomial ι R) (MvPolynomial ι R)
        (puncturedAffineSpaceOpens R ι)) :=
  bijective_toOpenLinear_of_flat R ι (MvPolynomial ι R)

/-- Whenever `[Nontrivial ι]`, `tilde.toOpen` for `R[Xᵢ]` over `𝔸^ι_R \ {0}` is bijective. -/
theorem bijective_tilde_toOpen_self (ι : Type v) [Nontrivial ι] :
    Function.Bijective
      (tilde.toOpen (ModuleCat.of (CommRingCat.of (MvPolynomial ι R)) (MvPolynomial ι R))
        (puncturedAffineSpaceOpens R ι)).hom :=
  bijective_tilde_toOpen_of_flat R ι
    (ModuleCat.of (CommRingCat.of (MvPolynomial ι R)) (MvPolynomial ι R))

/-- **Algebraic Hartogs theorem on structure-sheaf sections.** -/
theorem bijective_presheaf_map_leTop (ι : Type v) [Nontrivial ι] :
    Function.Bijective
      ((Spec (.of (MvPolynomial ι R))).presheaf.map (puncturedAffineSpaceOpens R ι).leTop.op) :=
  (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff
    (puncturedAffineSpaceOpens R ι)).mpr (bijective_toOpenLinear_self R ι)

/-- **Algebraic Hartogs isomorphism on global regular functions.** -/
scoped instance isIso_inclusion_appTop (ι : Type v) [Nontrivial ι] :
    IsIso (puncturedAffineSpaceOpens R ι).ι.appTop := by
  let U := puncturedAffineSpaceOpens R ι
  rw [ConcreteCategory.isIso_iff_bijective, Scheme.Opens.ι_appTop]
  have hbij : Function.Bijective
      (StructureSheaf.toOpenₗ (MvPolynomial ι R) (MvPolynomial ι R) (U.ι ''ᵁ ⊤)) := by
    rw [Scheme.Opens.ι_image_top]; exact bijective_toOpenLinear_self R ι
  exact (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff (U.ι ''ᵁ ⊤)).mpr hbij

/-- Exact characterization: `IsIso j_{R, ι}^* ↔ Subsingleton R ∨ Nontrivial ι`. -/
theorem isIso_inclusion_appTop_iff (ι : Type v) :
    IsIso (puncturedAffineSpaceOpens R ι).ι.appTop ↔ Subsingleton R ∨ Nontrivial ι := by
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · by_contra! h; obtain ⟨hR, hsub⟩ := h
    rcases isEmpty_or_nonempty ι with hempty | hne
    · have hbij : Function.Bijective (sectionsRingHom R ι) :=
        (ConcreteCategory.bijective_of_isIso (puncturedAffineSpaceOpens R ι).ι.appTop).comp
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv)
      have : Subsingleton Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
        subsingleton_sections_of_isEmpty R ι
      have : Subsingleton (MvPolynomial ι R) := hbij.1.subsingleton
      exact false_of_nontrivial_of_subsingleton (MvPolynomial ι R)
    · obtain ⟨i₀⟩ := hne
      let u : Unique ι := uniqueOfSubsingleton i₀
      exact not_isIso_inclusion_appTop_of_unique R ι hiso
  · rintro (hR | hι)
    · rw [ConcreteCategory.isIso_iff_bijective]
      have : Subsingleton Γ(Spec (.of (MvPolynomial ι R)), ⊤) :=
        (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).commRingCatIsoToRingEquiv.subsingleton
      have : Subsingleton Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
        subsingleton_sections_of_isEmpty_scheme
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    · exact isIso_inclusion_appTop R ι

/-- Bundled ring isomorphism `R[Xᵢ] ≃+* Γ(𝔸^ι_R \ {0}, 𝒪)` when `[Nontrivial ι]`. -/
@[expose] def sectionsRingEquiv (ι : Type v) [Nontrivial ι] :
    MvPolynomial ι R ≃+* Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
  ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).symm ≪≫
    asIso (puncturedAffineSpaceOpens R ι).ι.appTop).commRingCatIsoToRingEquiv

/-- Definitional formula for `sectionsRingEquiv R ι`. -/
theorem sectionsRingEquiv_def (ι : Type v) [Nontrivial ι] :
    sectionsRingEquiv R ι =
      ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).symm ≪≫
        asIso (puncturedAffineSpaceOpens R ι).ι.appTop).commRingCatIsoToRingEquiv := rfl

/-- Coercion of `sectionsRingEquiv R ι` to a ring homomorphism equals `sectionsRingHom R ι`. -/
@[simp]
theorem sectionsRingEquiv_toRingHom (ι : Type v) [Nontrivial ι] :
    (sectionsRingEquiv R ι : MvPolynomial ι R →+*
      Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤)) = sectionsRingHom R ι := rfl

/-- `sectionsRingEquiv R ι` sends `MvPolynomial.C r` to `algebraMap R _ r`. -/
@[simp]
theorem sectionsRingEquiv_C (ι : Type v) [Nontrivial ι] (r : R) :
    sectionsRingEquiv R ι (MvPolynomial.C r) =
      algebraMap R Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) r := rfl

/-- `sectionsRingEquiv R ι` sends `MvPolynomial.X i` to the restricted coordinate section. -/
@[simp]
theorem sectionsRingEquiv_X (ι : Type v) [Nontrivial ι] (i : ι) :
    sectionsRingEquiv R ι (MvPolynomial.X i) =
      (puncturedAffineSpaceOpens R ι).ι.appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i)) := rfl

/-- `(sectionsRingEquiv R ι).symm` sends `algebraMap R _ r` to `MvPolynomial.C r`. -/
@[simp]
theorem sectionsRingEquiv_symm_algebraMap (ι : Type v) [Nontrivial ι] (r : R) :
    (sectionsRingEquiv R ι).symm
      (algebraMap R Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) r) = MvPolynomial.C r :=
  (sectionsRingEquiv R ι).symm_apply_apply (MvPolynomial.C r)

/-- `(sectionsRingEquiv R ι).symm` intertwines `j_{R, ι}^*` with `(ΓSpecIso R[Xᵢ]).hom`. -/
theorem sectionsRingEquiv_symm_inclusion_appTop (ι : Type v) [Nontrivial ι]
    (s : Γ(Spec (.of (MvPolynomial ι R)), ⊤)) :
    (sectionsRingEquiv R ι).symm ((puncturedAffineSpaceOpens R ι).ι.appTop s) =
      (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).hom s := by
  apply (sectionsRingEquiv R ι).injective; rw [RingEquiv.apply_symm_apply]
  exact congrArg (puncturedAffineSpaceOpens R ι).ι.appTop
    ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).hom_inv_id_apply s).symm

/-- Bundled `R`-algebra isomorphism `R[Xᵢ] ≃ₐ[R] Γ(𝔸^ι_R \ {0}, 𝒪)` when `[Nontrivial ι]`. -/
@[expose] def sectionsAlgEquiv (ι : Type v) [Nontrivial ι] :
    MvPolynomial ι R ≃ₐ[R] Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) :=
  AlgEquiv.ofRingEquiv (f := sectionsRingEquiv R ι) fun _ ↦ rfl

/-- Definitional formula for the underlying ring equivalence of `sectionsAlgEquiv R ι`. -/
theorem sectionsAlgEquiv_def (ι : Type v) [Nontrivial ι] :
    (sectionsAlgEquiv R ι).toRingEquiv = sectionsRingEquiv R ι := rfl

/-- Coercion of `sectionsAlgEquiv R ι` to an `R`-algebra homomorphism equals
`sectionsAlgHom R ι`. -/
@[simp]
theorem sectionsAlgEquiv_toAlgHom (ι : Type v) [Nontrivial ι] :
    (sectionsAlgEquiv R ι : MvPolynomial ι R →ₐ[R]
      Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤)) = sectionsAlgHom R ι := rfl

/-- `sectionsAlgEquiv R ι` sends `MvPolynomial.C r` to `algebraMap R _ r`. -/
@[simp]
theorem sectionsAlgEquiv_C (ι : Type v) [Nontrivial ι] (r : R) :
    sectionsAlgEquiv R ι (MvPolynomial.C r) =
      algebraMap R Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) r := rfl

/-- `sectionsAlgEquiv R ι` sends `MvPolynomial.X i` to the restricted coordinate section. -/
@[simp]
theorem sectionsAlgEquiv_X (ι : Type v) [Nontrivial ι] (i : ι) :
    sectionsAlgEquiv R ι (MvPolynomial.X i) =
      (puncturedAffineSpaceOpens R ι).ι.appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i)) := rfl

/-- `(sectionsAlgEquiv R ι).symm` sends `algebraMap R _ r` to `MvPolynomial.C r`. -/
theorem sectionsAlgEquiv_symm_algebraMap (ι : Type v) [Nontrivial ι] (r : R) :
    (sectionsAlgEquiv R ι).symm
      (algebraMap R Γ((puncturedAffineSpaceOpens R ι).toScheme, ⊤) r) = MvPolynomial.C r :=
  sectionsRingEquiv_symm_algebraMap R ι r

/-- When `R` is subsingleton, `(puncturedAffineSpaceOpens R ι).toScheme` is affine (empty). -/
theorem isAffine_of_subsingleton_ring [Subsingleton R] (ι : Type v) :
    IsAffine (puncturedAffineSpaceOpens R ι).toScheme := AlgebraicGeometry.isAffine_of_isEmpty

/-- When `ι` is subsingleton, `(puncturedAffineSpaceOpens R ι).toScheme` is an affine scheme. -/
theorem isAffine_of_subsingleton_index (ι : Type v) [Subsingleton ι] :
    IsAffine (puncturedAffineSpaceOpens R ι).toScheme := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact isAffine_of_isEmpty R ι
  · obtain ⟨i₀⟩ := hne
    let u : Unique ι := uniqueOfSubsingleton i₀; exact isAffine_of_unique R ι

/-- For **every** commutative ring `R` and **every** index type `ι`, `toSpecΓ` is an open
immersion. -/
scoped instance instIsOpenImmersionToSpecΓ (ι : Type v) :
    IsOpenImmersion (puncturedAffineSpaceOpens R ι).toScheme.toSpecΓ := by
  by_cases hsub : Subsingleton ι
  · have : IsAffine (puncturedAffineSpaceOpens R ι).toScheme := isAffine_of_subsingleton_index R ι
    infer_instance
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    let U := puncturedAffineSpaceOpens R ι
    have : IsOpenImmersion (U.toScheme.toSpecΓ ≫ Spec.map U.ι.appTop) := by
      rw [← Scheme.toSpecΓ_naturality]; infer_instance
    exact IsOpenImmersion.of_comp U.toScheme.toSpecΓ (Spec.map U.ι.appTop)

/-- **Non-affineness of punctured affine space in dimension at least two.** -/
theorem not_isAffine [Nontrivial R] (ι : Type v) [Nontrivial ι] :
    ¬ IsAffine (puncturedAffineSpaceOpens R ι).toScheme := by
  intro hAff
  let U := puncturedAffineSpaceOpens R ι
  have hiso_ι : IsIso U.ι := by
    have : IsAffine U.toScheme := hAff
    rw [← MorphismProperty.isomorphisms.iff,
      MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
        (arrowIsoSpecΓOfIsAffine U.ι), MorphismProperty.isomorphisms.iff]
    exact inferInstanceAs (IsIso (Spec.map U.ι.appTop))
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  let p₀ : Spec (.of (MvPolynomial ι R)) := PrimeSpectrum.comap (MvPolynomial.eval 0) q
  obtain ⟨u, hu⟩ :=
    ((ConcreteCategory.bijective_of_isIso U.ι.base).2 : Function.Surjective U.ι) p₀
  have hp₀U : p₀ ∈ puncturedAffineSpaceOpens R ι := by
    change p₀ ∈ (U : Set (Spec (.of (MvPolynomial ι R))))
    rw [← Scheme.Opens.range_ι]; exact ⟨u, hu⟩
  exact (mem_puncturedAffineSpaceOpens_iff R ι p₀).mp hp₀U fun x ⟨i, hx⟩ ↦ by
    subst hx; change MvPolynomial.eval 0 (MvPolynomial.X i) ∈ q.asIdeal
    rw [MvPolynomial.eval_X, Pi.zero_apply]; exact q.asIdeal.zero_mem

/-- Over nontrivial `R` and nontrivial `ι`, `puncturedAffineSpaceOpens R ι` is not affine open. -/
theorem not_isAffineOpen [Nontrivial R] (ι : Type v) [Nontrivial ι] :
    ¬ IsAffineOpen (puncturedAffineSpaceOpens R ι) := not_isAffine R ι

/-- **Complete affineness dichotomy for punctured affine space.** -/
theorem isAffine_iff (ι : Type v) :
    IsAffine (puncturedAffineSpaceOpens R ι).toScheme ↔ Subsingleton R ∨ Subsingleton ι := by
  refine ⟨fun hAff ↦ ?_, fun h ↦ h.elim (fun _ ↦ isAffine_of_subsingleton_ring R ι)
    (fun _ ↦ isAffine_of_subsingleton_index R ι)⟩
  by_contra! h; obtain ⟨hR, hι⟩ := h; exact not_isAffine R ι hAff

/-- `puncturedAffineSpaceOpens R ι` is affine open iff `Subsingleton R ∨ Subsingleton ι`. -/
theorem isAffineOpen_iff (ι : Type v) :
    IsAffineOpen (puncturedAffineSpaceOpens R ι) ↔ Subsingleton R ∨ Subsingleton ι :=
  isAffine_iff R ι

/-- Over nontrivial `R`, `(puncturedAffineSpaceOpens R ι).toScheme` is affine iff
`Subsingleton ι`. -/
theorem isAffine_iff_subsingleton_index [Nontrivial R] (ι : Type v) :
    IsAffine (puncturedAffineSpaceOpens R ι).toScheme ↔ Subsingleton ι := by
  rw [isAffine_iff, or_iff_right (not_subsingleton R)]

/-- Over nontrivial `R`, `puncturedAffineSpaceOpens R ι` is affine open iff `Subsingleton ι`. -/
theorem isAffineOpen_iff_subsingleton_index [Nontrivial R] (ι : Type v) :
    IsAffineOpen (puncturedAffineSpaceOpens R ι) ↔ Subsingleton ι :=
  isAffine_iff_subsingleton_index R ι

/-- For nontrivial `ι`, `(puncturedAffineSpaceOpens R ι).toScheme` is affine iff
`Subsingleton R`. -/
theorem isAffine_iff_subsingleton_ring (ι : Type v) [Nontrivial ι] :
    IsAffine (puncturedAffineSpaceOpens R ι).toScheme ↔ Subsingleton R := by
  rw [isAffine_iff, or_iff_left (not_subsingleton ι)]

/-- For nontrivial `ι`, `puncturedAffineSpaceOpens R ι` is affine open iff `Subsingleton R`. -/
theorem isAffineOpen_iff_subsingleton_ring (ι : Type v) [Nontrivial ι] :
    IsAffineOpen (puncturedAffineSpaceOpens R ι) ↔ Subsingleton R :=
  isAffine_iff_subsingleton_ring R ι

end HartogsAndAffineness

/-! ### Domain-authentic witnesses over `ℤ` across dimensions `3`, `∞` (`ℕ`), and `1` -/

section IntegerWitnesses

/-- Punctured three-space `𝔸³_ℤ \ {0}` over `ℤ` is integral, quasi-affine, and satisfies Hartogs
global section rigidity, yet is not affine. -/
theorem isQuasiAffine_and_not_isAffine_int_fin_three :
    AlgebraicGeometry.IsIntegral (puncturedAffineSpaceOpens ℤ (Fin 3)).toScheme ∧
      (puncturedAffineSpaceOpens ℤ (Fin 3)).toScheme.IsQuasiAffine ∧
      IsIso (puncturedAffineSpaceOpens ℤ (Fin 3)).ι.appTop ∧
      ¬ IsAffine (puncturedAffineSpaceOpens ℤ (Fin 3)).toScheme :=
  ⟨inferInstance, inferInstance, inferInstance, not_isAffine ℤ (Fin 3)⟩

/-- Infinite-variable punctured affine space `𝔸^ℕ_ℤ \ {0}` over `ℤ` is not quasi-compact. -/
theorem not_compactSpace_int_nat : ¬ CompactSpace (puncturedAffineSpaceOpens ℤ ℕ).toScheme :=
  not_compactSpace_of_infinite ℤ ℕ

/-- Infinite-variable punctured affine space `𝔸^ℕ_ℤ \ {0}` over `ℤ` is not `Scheme.IsQuasiAffine`
(Stacks 01P6), while `toSpecΓ` is an open immersion and global sections satisfy Hartogs rigidity. -/
theorem not_isQuasiAffine_int_nat :
    IsOpenImmersion (puncturedAffineSpaceOpens ℤ ℕ).toScheme.toSpecΓ ∧
      IsIso (puncturedAffineSpaceOpens ℤ ℕ).ι.appTop ∧
      ¬ (puncturedAffineSpaceOpens ℤ ℕ).toScheme.IsQuasiAffine ∧
      ¬ IsAffine (puncturedAffineSpaceOpens ℤ ℕ).toScheme :=
  ⟨inferInstance, inferInstance, not_isQuasiAffine_of_infinite ℤ ℕ, not_isAffine ℤ ℕ⟩

/-- Contrast in dimension one: `𝔸¹_ℤ \ {0}` (`Fin 1`) is affine with injective non-surjective
global section restriction. -/
theorem isAffine_and_not_surjective_int_fin_one :
    IsAffine (puncturedAffineSpaceOpens ℤ (Fin 1)).toScheme ∧
      Function.Injective (puncturedAffineSpaceOpens ℤ (Fin 1)).ι.appTop ∧
      ¬ Function.Surjective (puncturedAffineSpaceOpens ℤ (Fin 1)).ι.appTop :=
  ⟨inferInstance, injective_inclusion_appTop ℤ (Fin 1),
    not_surjective_inclusion_appTop_of_unique ℤ (Fin 1)⟩

end IntegerWitnesses

end PaperLib.AlgebraicGeometry.AffineSpace.Punctured

end
