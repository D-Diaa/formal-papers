/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Glued

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessComposite
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessGolay
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessSmall
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.RootSystemClassification
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.VenkovDesign
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Roots

/-!
# Rank-24 Equal-Coxeter Root Systems, Self-Orthogonal Glue Codes, and Overlattice Uniqueness

This module unifies the classification of the `23` nonempty simply-laced ADE root systems of rank
`24` with uniform Coxeter number, the intrinsic Nikulin correspondence between root-preserving even
unimodular overlattices of an even integral lattice `R` and self-orthogonal root-free glue codes in
the discriminant quadratic module `R* / R`, and the unconditional uniqueness up to isometry of the
even unimodular overlattice for each of the `23` rootful Niemeier configurations.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NiemeierClassification.IsRank24EqualCoxeter`: predicate characterizing finite multisets
  of valid simply-laced Dynkin components of total rank `24` with uniform Coxeter number.
* `PaperLib.NiemeierClassification.rank24EqualCoxeterEquiv`: canonical bijection between
  `TauCeti.RootfulNiemeierType` and the `23` rank-`24` equal-Coxeter ADE multisets.
* `PaperLib.NiemeierClassification.niemeierCoxeterSpectrum`: the `18`-element spectrum of Coxeter
  numbers realized by the `23` rootful Niemeier root systems.
* `PaperLib.NiemeierClassification.IsRootFreeGlueCode`: predicate for a Lagrangian
  (self-orthogonal, quadratically isotropic) glue code `C ≤ R* / R` containing no nonzero coset
  represented by a vector of norm `2` (equivalently, every nonzero coset has minimum norm `≥ 4`).
* `PaperLib.NiemeierClassification.IsRootPreservingEvenUnimodularOverlattice`: predicate for an
  even unimodular overlattice `M ≥ R` having the same bilinear form and no additional norm-`2`
  vectors outside `R`.
* `PaperLib.NiemeierClassification.evenUnimodularOverlatticeEquivRootFreeGlueCode`: Nikulin
  bijection between root-preserving even unimodular overlattices of a positive-definite even
  lattice `R` and root-free Lagrangian glue codes in `R* / R`.

## Main results

* `PaperLib.NiemeierClassification.isRank24EqualCoxeter_iff_exists_rootfulNiemeierType` and
  `PaperLib.NiemeierClassification.natCard_rank24EqualCoxeter`: exact bijective classification and
  count (`23`) of rank-`24` equal-Coxeter ADE root systems.
* `PaperLib.NiemeierClassification.isRootFreeGlueCode_iff_no_norm_two`: equivalence between minimum
  norm `≥ 4` and absence of norm-`2` vectors on nonzero glue cosets for positive-definite even
  lattices.
* `PaperLib.NiemeierClassification.isRootFreeGlueCode_rootLattice_iff_glueModule`: equivalence
  between intrinsic root-free Lagrangian glue codes in `R_r* / R_r` and root-free Lagrangian
  subgroups of `r.glueModule`.
* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice` and
  `PaperLib.NiemeierClassification.nonempty_isometry_ofIsotropicSubgroup_rootLattice`: unified
  glue-code uniqueness up to isometry across all `23` rootful Niemeier types.
* `PaperLib.NiemeierClassification.nonempty_isometry_of_rootSublattice_isometry` and
  `PaperLib.NiemeierClassification.nonempty_isometry_of_same_rootfulNiemeierType`: uniqueness up to
  isometry of the even unimodular overlattice for each of the `23` configurations in an arbitrary
  rational vector space.
* `PaperLib.NiemeierClassification.existsUnique_rootfulNiemeierType_isometry`: complete
  classification of rootful rank-`24` positive-definite even unimodular lattices under standard
  Lean axioms.

## References

* H.-V. Niemeier, *Definite quadratische Formen der Dimension 24 und Diskriminante 1*,
  J. Number Theory **5** (1973), 142–178, DOI: `10.1016/0022-314x(73)90068-1`.
* B. B. Venkov, *On the classification of integral even unimodular 24-dimensional quadratic forms*,
  Proc. Steklov Inst. Math. **148** (1980), 63–76.
* J. H. Conway and N. J. A. Sloane, *On the enumeration of lattices of determinant one*,
  J. Number Theory **15** (1982), 83–94, DOI: `10.1016/0022-314x(82)90084-1`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, ISBN: `978-0-387-98585-5`, DOI: `10.1007/978-1-4757-6568-7`.
* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2012, DOI: `10.1007/978-3-658-00360-9`.
-/

public section

universe u v

namespace PaperLib.NiemeierClassification

open TauCeti TauCeti.DynkinType TauCeti.IntegralLattice

/-! ## Section 1: Exact Classification of Rank-24 Equal-Coxeter ADE Root Systems -/

section EqualCoxeterRootSystems

/-- A finite multiset of valid simply-laced Dynkin components has *rank `24` with uniform Coxeter
number* if its component ranks sum to `24` and there exists `h : ℕ` such that every component `c`
satisfies `|Φ(c)| = rank(c) · h`. -/
structure IsRank24EqualCoxeter (m : Multiset DynkinType.Component) : Prop where
  sum_rank_eq : (m.map DynkinType.Component.rank).sum = 24
  exists_coxeterNumber : ∃ h : ℕ, ∀ c ∈ m, c.1.numRoots = c.rank * h

/-- Every rank-`24` equal-Coxeter ADE multiset is nonempty. -/
theorem isRank24EqualCoxeter_nonempty {m : Multiset DynkinType.Component}
    (hm : IsRank24EqualCoxeter m) : m ≠ 0 := by
  intro h0
  have hsum := hm.sum_rank_eq
  simp [h0] at hsum

/-- The component multiset of every rootful Niemeier type is a rank-`24` equal-Coxeter ADE
multiset. -/
theorem isRank24EqualCoxeter_components (r : RootfulNiemeierType) :
    IsRank24EqualCoxeter (r.components : Multiset DynkinType.Component) := by
  refine ⟨?_, r.coxeterNumber, fun c hc ↦ ?_⟩
  · simp [r.sum_rank_components]
  · exact r.numRoots_eq_rank_mul_coxeterNumber c (Multiset.mem_coe.mp hc)

/-- **Exact classification of rank-`24` equal-Coxeter ADE root systems**: a finite multiset of
valid simply-laced ADE components has rank `24` and uniform Coxeter number if and only if it equals
the component multiset of one of the `23` `TauCeti.RootfulNiemeierType`s. -/
theorem isRank24EqualCoxeter_iff_exists_rootfulNiemeierType
    (m : Multiset DynkinType.Component) :
    IsRank24EqualCoxeter m ↔
      ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  constructor
  · intro hm
    obtain ⟨cs, rfl⟩ := Quotient.exists_rep m
    have hrank : (cs.map DynkinType.Component.rank).sum = 24 := by
      simpa using hm.sum_rank_eq
    have hcox : ∃ h : ℕ, ∀ c ∈ cs, c.1.numRoots = c.rank * h := by
      obtain ⟨h, hh⟩ := hm.exists_coxeterNumber
      exact ⟨h, fun c hc ↦ hh c (Multiset.mem_coe.mpr hc)⟩
    exact exists_rootfulNiemeierType_of_equal_coxeter cs hrank hcox
  · rintro ⟨r, rfl⟩
    exact isRank24EqualCoxeter_components r

/-- Every rank-`24` equal-Coxeter ADE multiset corresponds to a unique
`TauCeti.RootfulNiemeierType`. -/
theorem existsUnique_rootfulNiemeierType_of_isRank24EqualCoxeter
    {m : Multiset DynkinType.Component} (hm : IsRank24EqualCoxeter m) :
    ∃! r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  obtain ⟨r, hr⟩ := (isRank24EqualCoxeter_iff_exists_rootfulNiemeierType m).mp hm
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  exact RootfulNiemeierType.components_multiset_injective (hs.symm.trans hr)

/-- Canonical bijection between the `23` rootful Niemeier types and the rank-`24` equal-Coxeter
ADE multisets. -/
noncomputable def rank24EqualCoxeterEquiv :
    RootfulNiemeierType ≃ {m : Multiset DynkinType.Component // IsRank24EqualCoxeter m} :=
  Equiv.ofBijective
    (fun r ↦ ⟨(r.components : Multiset DynkinType.Component), isRank24EqualCoxeter_components r⟩)
    ⟨fun _ _ h ↦ RootfulNiemeierType.components_multiset_injective (congrArg Subtype.val h),
     fun ⟨m, hm⟩ ↦ by
       obtain ⟨r, hr⟩ := (isRank24EqualCoxeter_iff_exists_rootfulNiemeierType m).mp hm
       exact ⟨r, Subtype.ext hr.symm⟩⟩

@[simp]
theorem rank24EqualCoxeterEquiv_apply_coe (r : RootfulNiemeierType) :
    (rank24EqualCoxeterEquiv r : Multiset DynkinType.Component) =
      (r.components : Multiset DynkinType.Component) := by
  rfl

@[simp]
theorem rank24EqualCoxeterEquiv_symm_components (r : RootfulNiemeierType) :
    rank24EqualCoxeterEquiv.symm
        ⟨(r.components : Multiset DynkinType.Component), isRank24EqualCoxeter_components r⟩ = r :=
  rank24EqualCoxeterEquiv.symm_apply_apply r

/-- There are precisely `23` nonempty simply-laced ADE root systems of rank `24` with uniform
Coxeter number. -/
theorem natCard_rank24EqualCoxeter :
    Nat.card {m : Multiset DynkinType.Component // IsRank24EqualCoxeter m} = 23 := by
  rw [← Nat.card_congr rank24EqualCoxeterEquiv, Nat.card_eq_fintype_card,
    RootfulNiemeierType.card]

private lemma pos_rank_of_component (c : DynkinType.Component) : 0 < c.rank := by
  rcases c with ⟨t, hv, hs⟩
  cases t with
  | A n =>
    have hn : 1 ≤ n := DynkinType.valid_A.mp hv
    simp only [DynkinType.Component.rank, DynkinType.rank_A]
    omega
  | D n =>
    have hn : 4 ≤ n := DynkinType.valid_D.mp hv
    simp only [DynkinType.Component.rank, DynkinType.rank_D]
    omega
  | E6 => simp [DynkinType.Component.rank]
  | E7 => simp [DynkinType.Component.rank]
  | E8 => simp [DynkinType.Component.rank]
  | B _ | C _ | F4 | G2 => simp at hs

/-- For every rootful Niemeier type `r`, its Coxeter number `r.coxeterNumber` is the unique
uniform root-to-rank ratio across all irreducible components of `r`. -/
theorem coxeterNumber_unique (r : RootfulNiemeierType) (h : ℕ) :
    (∀ c ∈ r.components, c.1.numRoots = c.rank * h) ↔ h = r.coxeterNumber := by
  constructor
  · intro hh
    have hne : r.components ≠ [] := by
      intro h0
      have hsum := r.sum_rank_components
      simp [h0] at hsum
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil r.components hne
    have h1 := hh c hc
    have h2 := r.numRoots_eq_rank_mul_coxeterNumber c hc
    have hpos : 0 < c.rank := pos_rank_of_component c
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)
  · rintro rfl
    exact r.numRoots_eq_rank_mul_coxeterNumber

/-- For every rootful Niemeier type `r`, the total number of roots equals `24 * r.coxeterNumber`.
-/
theorem rootCount_eq_twentyFour_mul_coxeterNumber (r : RootfulNiemeierType) :
    r.rootCount = 24 * r.coxeterNumber := by
  rw [← r.sum_numRoots_components]
  have hmap :
      List.map DynkinType.numRoots r.components.unattach =
        List.map (fun c : DynkinType.Component ↦ c.rank * r.coxeterNumber) r.components := by
    rw [List.unattach, List.map_map]
    refine List.map_congr_left fun c hc ↦ ?_
    exact r.numRoots_eq_rank_mul_coxeterNumber c hc
  rw [hmap]
  have hsum :
      ∀ (l : List ℕ) (k : ℕ), (l.map (· * k)).sum = l.sum * k := by
    intro l k
    induction l with
    | nil => simp
    | cons a t ih => simp [ih, add_mul]
  have hcomp := hsum (r.components.map DynkinType.Component.rank) r.coxeterNumber
  rw [r.sum_rank_components] at hcomp
  rw [List.map_map] at hcomp
  exact hcomp

/-- The `18`-element spectrum of Coxeter numbers realized by the `23` rootful Niemeier root
systems. -/
@[expose] def niemeierCoxeterSpectrum : Finset ℕ :=
  {2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 22, 25, 30, 46}

/-- The Niemeier Coxeter spectrum contains precisely `18` distinct Coxeter numbers. -/
@[simp]
theorem card_niemeierCoxeterSpectrum : niemeierCoxeterSpectrum.card = 18 := by
  decide

/-- The Coxeter numbers of the `23` rootful Niemeier types exhaust `niemeierCoxeterSpectrum`. -/
theorem image_coxeterNumber_univ :
    Finset.univ.image RootfulNiemeierType.coxeterNumber = niemeierCoxeterSpectrum := by
  decide

end EqualCoxeterRootSystems

/-! ## Section 2: Self-Orthogonal Root-Free Glue Codes in `R* / R` and Overlattices -/

section GlueCodesAndOverlattices

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- A subgroup `C ≤ R* / R` of the discriminant group of a nondegenerate even integral lattice `R`
is a *root-free self-orthogonal (Lagrangian) glue code* if it is Lagrangian in the discriminant
quadratic module `(R* / R, q_R)` and every vector `x ∈ R*` representing a nonzero class in `C` has
squared norm at least `4`. -/
structure IsRootFreeGlueCode (R : IntegralLattice V) [R.IsNondegenerate] (hEven : R.IsEven)
    (C : AddSubgroup R.DiscriminantGroup) : Prop where
  isLagrangian : (R.discriminantQuadraticModule hEven).IsLagrangian C
  four_le_norm : ∀ x : R.dualCarrier,
    (Submodule.Quotient.mk x : R.DiscriminantGroup) ∈ C →
    (Submodule.Quotient.mk x : R.DiscriminantGroup) ≠ 0 →
    4 ≤ R.norm (x : V)

/-- For a positive-definite even integral lattice `R`, a Lagrangian subgroup `C ≤ R* / R` is a
root-free glue code if and only if no vector in any nonzero coset of `C` has squared norm `2`. -/
theorem isRootFreeGlueCode_iff_no_norm_two (R : IntegralLattice V) [R.IsNondegenerate]
    (hPos : R.IsPosDef) (hEven : R.IsEven) (C : AddSubgroup R.DiscriminantGroup) :
    IsRootFreeGlueCode R hEven C ↔
      (R.discriminantQuadraticModule hEven).IsLagrangian C ∧
        ∀ x : R.dualCarrier,
          (Submodule.Quotient.mk x : R.DiscriminantGroup) ∈ C →
          (Submodule.Quotient.mk x : R.DiscriminantGroup) ≠ 0 →
          R.norm (x : V) ≠ 2 := by
  constructor
  · intro ⟨hLag, hmin⟩
    refine ⟨hLag, fun x hx hne h2 ↦ ?_⟩
    have h4 := hmin x hx hne
    linarith
  · intro ⟨hLag, hno2⟩
    refine ⟨hLag, fun x hx hne ↦ ?_⟩
    have hq :
        (R.discriminantQuadraticModule hEven).quadratic
            (Submodule.Quotient.mk x : R.DiscriminantGroup) = 0 :=
      (FiniteQuadraticModule.isIsotropic_def _).mp hLag.isIsotropic _ hx
    have hq' : ((R.form (x : V) (x : V) / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      simpa [IntegralLattice.discriminantQuadraticMap_mk] using hq
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp hq'
    have hnorm_eq : R.norm (x : V) = 2 * (k : ℚ) := by
      simp only [zsmul_eq_mul, mul_one] at hk
      rw [IntegralLattice.norm_apply]
      linarith
    have hx_ne : (x : V) ≠ 0 := by
      intro hx0
      apply hne
      have hx_eq : x = 0 := Subtype.ext hx0
      simp [hx_eq]
    have hnorm_pos : 0 < R.norm (x : V) := by
      rw [IntegralLattice.norm_apply]
      simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hPos (x : V) hx_ne
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℚ) < (k : ℚ) := by linarith
      exact_mod_cast this
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      apply hno2 x hx hne
      rw [hnorm_eq, hk1]
      norm_num
    have hk_ge2 : (2 : ℤ) ≤ k := by omega
    have hk_ge2Q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_ge2
    linarith

/-- Every root-free Lagrangian glue code `C ≤ R* / R` satisfies `|C|² = |R* / R|`. -/
theorem isRootFreeGlueCode_natCard_sq (R : IntegralLattice V) [R.IsNondegenerate]
    (hEven : R.IsEven) {C : AddSubgroup R.DiscriminantGroup}
    (hC : IsRootFreeGlueCode R hEven C) :
    Nat.card C ^ 2 = Nat.card R.DiscriminantGroup :=
  FiniteBilinearModule.IsLagrangian.card_sq _ hC.isLagrangian.toFiniteBilinearModule
    R.isNondegenerate_discriminantBilinearModule

/-- An integral lattice `M` is a *root-preserving even unimodular overlattice* of `R` if `M` has
the same bilinear form as `R`, contains `R`, is even and unimodular, and contains no norm-`2`
vectors outside `R`. -/
structure IsRootPreservingEvenUnimodularOverlattice (R M : IntegralLattice V) : Prop where
  form_eq : M.form = R.form
  carrier_le : R.carrier ≤ M.carrier
  isEven : M.IsEven
  isUnimodular : M.IsUnimodular
  mem_of_norm_two : ∀ x ∈ M.carrier, M.form x x = 2 → x ∈ R.carrier

/-- The discriminant subgroup `M / R ≤ R* / R` of any root-preserving even unimodular overlattice
`M` of a positive-definite even lattice `R` is a root-free Lagrangian glue code for `R`. -/
theorem isRootFreeGlueCode_discriminantSubgroup_of_overlattice
    (R M : IntegralLattice V) [R.IsNondegenerate] (hPos : R.IsPosDef) (hEven : R.IsEven)
    (hM : IsRootPreservingEvenUnimodularOverlattice R M) :
    IsRootFreeGlueCode R hEven
      (R.discriminantSubgroup (M.toIntermediateCarrier hM.form_eq hM.carrier_le)) := by
  rw [isRootFreeGlueCode_iff_no_norm_two R hPos hEven]
  refine ⟨?_, ?_⟩
  · exact (R.isLagrangian_discriminantSubgroup_toIntermediateCarrier_iff hEven M
      hM.form_eq hM.carrier_le).mpr ⟨hM.isEven, hM.isUnimodular⟩
  · intro x hx hne hnorm2
    have hxM : (x : V) ∈ M.carrier := by
      have hx' := (R.mk_mem_discriminantSubgroup_iff
        (M.toIntermediateCarrier hM.form_eq hM.carrier_le) x).mp hx
      exact (M.coe_toIntermediateCarrier hM.form_eq hM.carrier_le) ▸ hx'
    have hform2 : M.form (x : V) (x : V) = 2 := by
      rw [hM.form_eq, ← IntegralLattice.norm_apply]
      exact hnorm2
    have hxR : (x : V) ∈ R.carrier := hM.mem_of_norm_two (x : V) hxM hform2
    apply hne
    rw [← AddSubgroup.mem_bot, ← R.discriminantSubgroup_bot, R.mk_mem_discriminantSubgroup_iff]
    exact hxR

/-- For any root-free Lagrangian glue code `C ≤ R* / R`, the associated isotropic overlattice has
the exact same set of norm-`2` vectors as `R`. -/
theorem image_vectorsOfNorm_two_ofIsotropicSubgroup_of_isRootFreeGlueCode
    (R : IntegralLattice V) [R.IsNondegenerate] (hEven : R.IsEven)
    (C : AddSubgroup R.DiscriminantGroup) (hC : IsRootFreeGlueCode R hEven C) :
    (fun x : R.ofIsotropicSubgroup hEven C hC.isLagrangian.isIsotropic ↦ (x : V)) ''
        (R.ofIsotropicSubgroup hEven C hC.isLagrangian.isIsotropic).vectorsOfNorm 2 =
      (fun x : R ↦ (x : V)) '' R.vectorsOfNorm 2 :=
  R.image_vectorsOfNorm_ofIsotropicSubgroup_eq hEven C hC.isLagrangian.isIsotropic
    hC.four_le_norm (by norm_num)

/-- Every root-free Lagrangian glue code `C ≤ R* / R` determines a root-preserving even unimodular
overlattice of `R`. -/
theorem isRootPreservingEvenUnimodularOverlattice_ofIsotropicSubgroup
    (R : IntegralLattice V) [R.IsNondegenerate] (hEven : R.IsEven)
    (C : AddSubgroup R.DiscriminantGroup) (hC : IsRootFreeGlueCode R hEven C) :
    IsRootPreservingEvenUnimodularOverlattice R
      (R.ofIsotropicSubgroup hEven C hC.isLagrangian.isIsotropic) := by
  refine ⟨R.ofIsotropicSubgroup_form hEven C hC.isLagrangian.isIsotropic, ?_,
    R.isEven_ofIsotropicSubgroup hEven C hC.isLagrangian.isIsotropic, ?_, ?_⟩
  · rw [R.ofIsotropicSubgroup_carrier]
    exact (R.intermediateCarrierOfDiscriminantSubgroup C).2.1
  · exact (R.isUnimodular_ofIsotropicSubgroup_iff_isLagrangian hEven C
      hC.isLagrangian.isIsotropic).mpr hC.isLagrangian.toFiniteBilinearModule
  · intro x hxM hform2
    have hx_img :
        x ∈ (fun y : R.ofIsotropicSubgroup hEven C hC.isLagrangian.isIsotropic ↦ (y : V)) ''
          (R.ofIsotropicSubgroup hEven C hC.isLagrangian.isIsotropic).vectorsOfNorm 2 := by
      refine ⟨⟨x, hxM⟩, ?_, rfl⟩
      simpa [IntegralLattice.mem_vectorsOfNorm, IntegralLattice.norm_apply] using hform2
    rw [image_vectorsOfNorm_two_ofIsotropicSubgroup_of_isRootFreeGlueCode R hEven C hC] at hx_img
    rcases hx_img with ⟨y, -, rfl⟩
    exact y.2

/-- **Nikulin bijection for root-preserving even unimodular overlattices**: for any
positive-definite even integral lattice `R`, the map `M ↦ M / R` establishes a bijection between
root-preserving even unimodular overlattices of `R` and root-free Lagrangian glue codes in
`R* / R`. -/
noncomputable def evenUnimodularOverlatticeEquivRootFreeGlueCode
    (R : IntegralLattice V) [R.IsNondegenerate] (hPos : R.IsPosDef) (hEven : R.IsEven) :
    {M : IntegralLattice V // IsRootPreservingEvenUnimodularOverlattice R M} ≃
      {C : AddSubgroup R.DiscriminantGroup // IsRootFreeGlueCode R hEven C} where
  toFun M :=
    ⟨R.discriminantSubgroup (M.1.toIntermediateCarrier M.2.form_eq M.2.carrier_le),
      isRootFreeGlueCode_discriminantSubgroup_of_overlattice R M.1 hPos hEven M.2⟩
  invFun C :=
    ⟨R.ofIsotropicSubgroup hEven C.1 C.2.isLagrangian.isIsotropic,
      isRootPreservingEvenUnimodularOverlattice_ofIsotropicSubgroup R hEven C.1 C.2⟩
  left_inv M := by
    apply Subtype.ext
    apply IntegralLattice.ext
    · rw [R.ofIsotropicSubgroup_carrier,
        R.intermediateCarrierOfDiscriminantSubgroup_discriminantSubgroup]
      exact M.1.coe_toIntermediateCarrier M.2.form_eq M.2.carrier_le
    · rw [R.ofIsotropicSubgroup_form]
      exact M.2.form_eq.symm
  right_inv C := by
    apply Subtype.ext
    have hle : R.carrier ≤ (R.ofIsotropicSubgroup hEven C.1 C.2.isLagrangian.isIsotropic).carrier :=
      (isRootPreservingEvenUnimodularOverlattice_ofIsotropicSubgroup R hEven C.1 C.2).carrier_le
    have hcar :
        ((R.ofIsotropicSubgroup hEven C.1 C.2.isLagrangian.isIsotropic).toIntermediateCarrier
            (R.ofIsotropicSubgroup_form hEven C.1 C.2.isLagrangian.isIsotropic) hle) =
          R.intermediateCarrierOfDiscriminantSubgroup C.1 := by
      apply Subtype.ext
      rw [IntegralLattice.coe_toIntermediateCarrier, R.ofIsotropicSubgroup_carrier]
    dsimp only
    rw [hcar, R.discriminantSubgroup_intermediateCarrierOfDiscriminantSubgroup]

@[simp]
theorem evenUnimodularOverlatticeEquivRootFreeGlueCode_apply_coe
    (R : IntegralLattice V) [R.IsNondegenerate] (hPos : R.IsPosDef) (hEven : R.IsEven)
    (M : {M : IntegralLattice V // IsRootPreservingEvenUnimodularOverlattice R M}) :
    (evenUnimodularOverlatticeEquivRootFreeGlueCode R hPos hEven M :
        AddSubgroup R.DiscriminantGroup) =
      R.discriminantSubgroup (M.1.toIntermediateCarrier M.2.form_eq M.2.carrier_le) := by
  rfl

@[simp]
theorem evenUnimodularOverlatticeEquivRootFreeGlueCode_symm_apply_coe
    (R : IntegralLattice V) [R.IsNondegenerate] (hPos : R.IsPosDef) (hEven : R.IsEven)
    (C : {C : AddSubgroup R.DiscriminantGroup // IsRootFreeGlueCode R hEven C}) :
    ((evenUnimodularOverlatticeEquivRootFreeGlueCode R hPos hEven).symm C : IntegralLattice V) =
      R.ofIsotropicSubgroup hEven C.1 C.2.isLagrangian.isIsotropic := by
  rfl

/-- For any root-preserving even unimodular overlattice `M` of a positive-definite even lattice `R`,
the index `[M : R]` equals the cardinality of its glue code `M / R` and satisfies
`[M : R]² = disc(R)`. -/
theorem relIndex_eq_natCard_of_isRootPreservingEvenUnimodularOverlattice
    (R M : IntegralLattice V) [R.IsNondegenerate] (hPos : R.IsPosDef) (hEven : R.IsEven)
    (hM : IsRootPreservingEvenUnimodularOverlattice R M) :
    R.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup =
        Nat.card (R.discriminantSubgroup (M.toIntermediateCarrier hM.form_eq hM.carrier_le)) ∧
      (R.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup) ^ 2 = R.discriminant := by
  set M_int : R.IntermediateCarrier := M.toIntermediateCarrier hM.form_eq hM.carrier_le
  set C := R.discriminantSubgroup M_int
  have hrel : R.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup = Nat.card C := by
    have h1 := IntermediateCarrier.index_eq_natCard_discriminantSubgroup M_int
    rw [IntermediateCarrier.index_def] at h1
    simpa [M_int, IntegralLattice.coe_toIntermediateCarrier] using h1
  refine ⟨hrel, ?_⟩
  rw [hrel, isRootFreeGlueCode_natCard_sq R hEven
    (isRootFreeGlueCode_discriminantSubgroup_of_overlattice R M hPos hEven hM),
    R.natCard_discriminantGroup]

end GlueCodesAndOverlattices

/-! ## Section 3: Bridge to Coordinate Glue Modules and Unified 23-Type Glue Uniqueness -/

section UnifiedGlueUniqueness

/-- For each of the `23` rootful Niemeier types `r`, a subgroup `H ≤ r.glueModule` is Lagrangian
with total coset minimum norm `≥ 4` on every nonzero glue word if and only if its image under the
canonical discriminant isometry `glueWordIsometry` is a root-free Lagrangian glue code in
`r.rootLattice.DiscriminantGroup = R_r* / R_r`. -/
theorem isRootFreeGlueCode_rootLattice_iff_glueModule (r : RootfulNiemeierType)
    (H : AddSubgroup r.glueModule) :
    IsRootFreeGlueCode r.rootLattice (DynkinType.isEven_pi_rootLattice _ _)
        (H.map (DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
          r.valid_componentType).toAddEquiv.toAddMonoidHom) ↔
      r.glueModule.IsLagrangian H ∧
        ∀ w ∈ H, w ≠ 0 →
          4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i) := by
  let φ := DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
    r.valid_componentType
  have hLag_iff :
      (r.rootLattice.discriminantQuadraticModule
          (DynkinType.isEven_pi_rootLattice _ _)).IsLagrangian
          (H.map φ.toAddEquiv.toAddMonoidHom) ↔ r.glueModule.IsLagrangian H :=
    φ.isLagrangian_map_iff _ H
  constructor
  · intro ⟨hLag, hmin⟩
    refine ⟨hLag_iff.mp hLag, fun w hw hw0 ↦ ?_⟩
    obtain ⟨x, hx_mk, hx_norm⟩ := (DynkinType.isLeast_sum_glueMinimum r.componentType
      r.valid_componentType r.isSimplyLaced_componentType w).1
    have hx_mem : (Submodule.Quotient.mk x : r.rootLattice.DiscriminantGroup) ∈
        H.map φ.toAddEquiv.toAddMonoidHom := by
      rw [hx_mk]
      exact ⟨w, hw, rfl⟩
    have hx_ne : (Submodule.Quotient.mk x : r.rootLattice.DiscriminantGroup) ≠ 0 := by
      rw [hx_mk]
      intro h0
      exact hw0 (φ.toAddEquiv.injective (h0.trans (map_zero _).symm))
    have h4 := hmin x hx_mem hx_ne
    rw [IntegralLattice.norm_apply] at h4
    linarith
  · intro ⟨hLag, hmin⟩
    refine ⟨hLag_iff.mpr hLag, fun x hx hne ↦ ?_⟩
    rcases hx with ⟨w, hw, hwx⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hne
      rw [← hwx]
      exact map_zero _
    have hleast := (DynkinType.isLeast_sum_glueMinimum r.componentType
      r.valid_componentType r.isSimplyLaced_componentType w).2
    have hmem_set :
        r.rootLattice.form (x : _) (x : _) ∈
          {q | ∃ y : r.rootLattice.dualCarrier,
            Submodule.Quotient.mk y = φ w ∧ r.rootLattice.form (y : _) (y : _) = q} :=
      ⟨x, hwx.symm, rfl⟩
    have hle : ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i) ≤
        r.rootLattice.form (x : _) (x : _) :=
      hleast hmem_set
    have h4 := hmin w hw hw0
    rw [IntegralLattice.norm_apply]
    linarith

/-- For each of the `23` rootful Niemeier types `r`, the canonical glue code inside
`R_r* / R_r` is a root-free Lagrangian glue code of order `r.glueOrder`, and the ambient
discriminant group `R_r* / R_r` has cardinality `r.glueOrder ^ 2`. -/
theorem isRootFreeGlueCode_canonical (r : RootfulNiemeierType) :
    IsRootFreeGlueCode r.rootLattice (DynkinType.isEven_pi_rootLattice _ _)
        (r.glueSubgroup.map
          (DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
            r.valid_componentType).toAddEquiv.toAddMonoidHom) ∧
      Nat.card (r.glueSubgroup.map
        (DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
          r.valid_componentType).toAddEquiv.toAddMonoidHom) = r.glueOrder ∧
      Nat.card r.rootLattice.DiscriminantGroup = r.glueOrder ^ 2 := by
  let φ := DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
    r.valid_componentType
  let C : AddSubgroup r.rootLattice.DiscriminantGroup :=
    r.glueSubgroup.map φ.toAddEquiv.toAddMonoidHom
  have hC : IsRootFreeGlueCode r.rootLattice (DynkinType.isEven_pi_rootLattice _ _) C :=
    (isRootFreeGlueCode_rootLattice_iff_glueModule r r.glueSubgroup).mpr
      ⟨r.isLagrangian_glueSubgroup, fun _ hw hw0 ↦
        r.four_le_sum_glueMinimum_of_mem_glueSubgroup hw hw0⟩
  have hcardC : Nat.card C = r.glueOrder := by
    rw [← r.natCard_glueSubgroup]
    exact Nat.card_congr (AddSubgroup.equivMapOfInjective r.glueSubgroup
      φ.toAddEquiv.toAddMonoidHom φ.toAddEquiv.injective).symm.toEquiv
  have hcardA : Nat.card r.rootLattice.DiscriminantGroup = r.glueOrder ^ 2 := by
    have hsq :=
      isRootFreeGlueCode_natCard_sq r.rootLattice (DynkinType.isEven_pi_rootLattice _ _) hC
    rw [← hsq, hcardC]
  exact ⟨hC, hcardC, hcardA⟩

/-- **Unified glue-code uniqueness across all `23` rootful Niemeier types**: for every
`r : RootfulNiemeierType`, every root-free Lagrangian glue subgroup `H ≤ r.glueModule` produces a
glued lattice isometric to the canonical Niemeier lattice `r.lattice`. -/
theorem nonempty_isometry_gluedLattice (r : RootfulNiemeierType)
    (H : AddSubgroup r.glueModule) (hH : r.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
        r.valid_componentType H hH.isIsotropic)
      r.lattice) := by
  cases r <;> first
  | exact nonempty_isometry_gluedLattice_of_isSmall _ (by decide) H hH hmin
  | exact nonempty_isometry_gluedLattice_of_isMedium _ (by decide) H hH hmin
  | exact nonempty_isometry_gluedLattice_of_isGolay _ (by decide) H hH hmin

/-- **Intrinsic glue-code uniqueness in `R_r* / R_r`**: for every `r : RootfulNiemeierType`, every
root-free Lagrangian glue code `C ≤ r.rootLattice.DiscriminantGroup` produces an even unimodular
overlattice isometric to `r.lattice`. -/
theorem nonempty_isometry_ofIsotropicSubgroup_rootLattice (r : RootfulNiemeierType)
    (C : AddSubgroup r.rootLattice.DiscriminantGroup)
    (hC : IsRootFreeGlueCode r.rootLattice (DynkinType.isEven_pi_rootLattice _ _) C) :
    Nonempty (Isometry
      (r.rootLattice.ofIsotropicSubgroup (DynkinType.isEven_pi_rootLattice _ _) C
        hC.isLagrangian.isIsotropic)
      r.lattice) := by
  let φ := DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
    r.valid_componentType
  let H : AddSubgroup r.glueModule := C.map φ.toAddEquiv.symm.toAddMonoidHom
  have hH_map : H.map φ.toAddEquiv.toAddMonoidHom = C := by
    ext x
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have happ : φ.toAddEquiv (φ.toAddEquiv.symm y) = y := φ.toAddEquiv.apply_symm_apply y
      exact happ.symm ▸ hy
    · intro hx
      exact ⟨φ.toAddEquiv.symm x, ⟨x, hx, rfl⟩, φ.toAddEquiv.apply_symm_apply x⟩
  have hC' : IsRootFreeGlueCode r.rootLattice (DynkinType.isEven_pi_rootLattice _ _)
      (H.map φ.toAddEquiv.toAddMonoidHom) := hH_map.symm ▸ hC
  obtain ⟨hH_lag, hH_min⟩ := (isRootFreeGlueCode_rootLattice_iff_glueModule r H).mp hC'
  obtain ⟨e⟩ := nonempty_isometry_gluedLattice r H hH_lag hH_min
  have heq :
      r.rootLattice.ofIsotropicSubgroup (DynkinType.isEven_pi_rootLattice _ _) C
          hC.isLagrangian.isIsotropic =
        DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
          r.valid_componentType H hH_lag.isIsotropic := by
    apply IntegralLattice.ext
    · ext x
      rw [IntegralLattice.ofIsotropicSubgroup_carrier,
        IntegralLattice.mem_intermediateCarrierOfDiscriminantSubgroup_iff,
        DynkinType.mem_gluedLattice_carrier_iff]
      constructor
      · rintro ⟨hxD, hxC⟩
        exact ⟨hxD, ⟨Submodule.Quotient.mk ⟨x, hxD⟩, hxC, rfl⟩⟩
      · rintro ⟨hxD, hxH⟩
        have hmem :
            φ.toAddEquiv (φ.toAddEquiv.symm (Submodule.Quotient.mk ⟨x, hxD⟩)) ∈
              H.map φ.toAddEquiv.toAddMonoidHom := ⟨_, hxH, rfl⟩
        have happ :
            φ.toAddEquiv (φ.toAddEquiv.symm (Submodule.Quotient.mk ⟨x, hxD⟩)) =
              (Submodule.Quotient.mk ⟨x, hxD⟩ : r.rootLattice.DiscriminantGroup) :=
          φ.toAddEquiv.apply_symm_apply _
        rw [happ, hH_map] at hmem
        exact ⟨hxD, hmem⟩
    · rw [IntegralLattice.ofIsotropicSubgroup_form, DynkinType.gluedLattice_form]
  exact ⟨(Isometry.ofEq heq).trans e⟩

end UnifiedGlueUniqueness

/-! ## Section 4: Existence, Uniqueness, and Complete Rootful Classification -/

section OverlatticeUniqueness

/-- **Existence for each of the `23` configurations**: the canonical Niemeier lattice `r.lattice`
is a root-preserving even unimodular overlattice of `r.rootLattice`. -/
theorem isRootPreservingEvenUnimodularOverlattice_lattice (r : RootfulNiemeierType) :
    IsRootPreservingEvenUnimodularOverlattice r.rootLattice r.lattice := by
  refine ⟨r.lattice_form, r.rootLattice_carrier_le_lattice_carrier,
    r.isEven_lattice, r.isUnimodular_lattice, ?_⟩
  intro x hx hform2
  exact r.mem_rootLattice_carrier_of_form_self_eq_two hx hform2

/-- **Uniqueness of the even unimodular overlattice for each of the `23` configurations**: in any
rational vector space `V`, if `R` is isometric to `r.rootLattice` and `M` is any root-preserving
even unimodular overlattice of `R`, then `M` is isometric to `r.lattice`. -/
theorem nonempty_isometry_of_rootSublattice_isometry
    {V : Type u} [AddCommGroup V] [Module ℚ V]
    (r : RootfulNiemeierType) (R M : IntegralLattice V)
    (eR : Isometry R r.rootLattice)
    (hM : IsRootPreservingEvenUnimodularOverlattice R M) :
    Nonempty (Isometry M r.lattice) := by
  let f : V ≃ₗ[ℚ] (∀ i : Fin r.components.length, Fin (r.componentType i).rank → ℚ) :=
    (eR : V ≃ₗ[ℚ] _)
  let M' := M.transport f
  let eM : Isometry M M' := M.transportIsometry f
  have hR_tr : R.transport f = r.rootLattice := eR.transport_eq
  have hM'_form : M'.form = r.rootLattice.form := by
    rw [← hR_tr, IntegralLattice.transport_form, IntegralLattice.transport_form, hM.form_eq]
  have hM'_le : r.rootLattice.carrier ≤ M'.carrier := by
    rw [← hR_tr, IntegralLattice.transport_carrier, IntegralLattice.transport_carrier]
    exact Submodule.map_mono hM.carrier_le
  have hM'_even : M'.IsEven := eM.isEven_iff.mp hM.isEven
  have hM'_unim : M'.IsUnimodular := eM.isUnimodular_iff.mp hM.isUnimodular
  have hM'_roots : ∀ x ∈ M'.carrier, M'.form x x = 2 → x ∈ r.rootLattice.carrier := by
    intro x hx hform2
    have hfx_M : eM (f.symm x) = x :=
      (M.transportIsometry_apply f (f.symm x)).trans (f.apply_symm_apply x)
    have hpre : f.symm x ∈ M.carrier :=
      (eM.apply_mem_carrier_iff (f.symm x)).mp (hfx_M.symm ▸ hx)
    have hpre2 : M.form (f.symm x) (f.symm x) = 2 := by
      have hmap := eM.map_app (f.symm x) (f.symm x)
      rw [hfx_M] at hmap
      exact hmap.symm.trans hform2
    have hpreR : f.symm x ∈ R.carrier := hM.mem_of_norm_two (f.symm x) hpre hpre2
    have hxR := (eR.apply_mem_carrier_iff (f.symm x)).mpr hpreR
    have hfx_R : eR (f.symm x) = x := f.apply_symm_apply x
    exact hfx_R ▸ hxR
  have hM'_ov : IsRootPreservingEvenUnimodularOverlattice r.rootLattice M' :=
    ⟨hM'_form, hM'_le, hM'_even, hM'_unim, hM'_roots⟩
  let hPosR := DynkinType.isPosDef_pi_rootLattice r.componentType r.isSimplyLaced_componentType
  let hEvenR := DynkinType.isEven_pi_rootLattice r.componentType r.isSimplyLaced_componentType
  let C := r.rootLattice.discriminantSubgroup (M'.toIntermediateCarrier hM'_form hM'_le)
  have hC : IsRootFreeGlueCode r.rootLattice hEvenR C :=
    isRootFreeGlueCode_discriminantSubgroup_of_overlattice r.rootLattice M' hPosR hEvenR hM'_ov
  have hM'_eq :
      M' = r.rootLattice.ofIsotropicSubgroup hEvenR C hC.isLagrangian.isIsotropic := by
    apply IntegralLattice.ext
    · rw [IntegralLattice.ofIsotropicSubgroup_carrier,
        r.rootLattice.intermediateCarrierOfDiscriminantSubgroup_discriminantSubgroup]
      exact (M'.coe_toIntermediateCarrier hM'_form hM'_le).symm
    · rw [IntegralLattice.ofIsotropicSubgroup_form]
      exact hM'_form
  obtain ⟨eN⟩ := nonempty_isometry_ofIsotropicSubgroup_rootLattice r C hC
  exact ⟨eM.trans ((Isometry.ofEq hM'_eq).trans eN)⟩

/-- Any two root-preserving even unimodular overlattices of lattices isometric to the same
rootful Niemeier root lattice `r.rootLattice` are mutually isometric. -/
theorem nonempty_isometry_of_same_rootfulNiemeierType
    {V₁ : Type u} [AddCommGroup V₁] [Module ℚ V₁]
    {V₂ : Type v} [AddCommGroup V₂] [Module ℚ V₂]
    (r : RootfulNiemeierType)
    (R₁ M₁ : IntegralLattice V₁) (R₂ M₂ : IntegralLattice V₂)
    (eR₁ : Isometry R₁ r.rootLattice) (eR₂ : Isometry R₂ r.rootLattice)
    (hM₁ : IsRootPreservingEvenUnimodularOverlattice R₁ M₁)
    (hM₂ : IsRootPreservingEvenUnimodularOverlattice R₂ M₂) :
    Nonempty (Isometry M₁ M₂) := by
  obtain ⟨e₁⟩ := nonempty_isometry_of_rootSublattice_isometry r R₁ M₁ eR₁ hM₁
  obtain ⟨e₂⟩ := nonempty_isometry_of_rootSublattice_isometry r R₂ M₂ eR₂ hM₂
  exact ⟨e₁.trans e₂.symm⟩

/-- **Classification of rootful rank-`24` even unimodular lattices**: every positive-definite even
unimodular integral lattice of rank `24` with a nonempty set of norm-`2` vectors is isometric to
`r.lattice` for a unique `r : RootfulNiemeierType`. -/
theorem existsUnique_rootfulNiemeierType_isometry
    {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hPos : L.IsPosDef) (hEven : L.IsEven) (hUnim : L.IsUnimodular)
    (hRank : Module.finrank ℤ L = 24) (hNonempty : (L.vectorsOfNorm 2).Nonempty) :
    ∃! r : RootfulNiemeierType, Nonempty (Isometry L r.lattice) := by
  have hVenkov := PaperLib.IntegralLattice.sum_form_sq_vectorsOfNorm_two_eq
    L hPos hEven hUnim hRank
  obtain ⟨r, H, hH, hmin, ⟨eGL⟩⟩ :=
    PaperLib.IntegralLattice.exists_gluedLattice_isometry_of_venkov
      L hPos hEven hUnim hRank hNonempty hVenkov
  obtain ⟨eN⟩ := nonempty_isometry_gluedLattice r H hH hmin
  refine ⟨r, ⟨eGL.trans eN⟩, fun s ⟨eS⟩ ↦ ?_⟩
  exact RootfulNiemeierType.nonempty_isometry_lattice_iff.mp ⟨eS.symm.trans (eGL.trans eN)⟩

end OverlatticeUniqueness

/-! ## Non-degenerate positive and negative sharpness witnesses -/

section Witnesses

-- Positive witnesses across distinct Coxeter numbers and glue-code regimes:
-- `E₈³` (`h = 30`, trivial glue), `D₂₄` (`h = 46`, order-2 glue), `A₁₁ D₇ E₆` (`h = 12`, mixed
-- ADE), and `A₁²⁴` (`h = 2`, extended binary Golay glue of order `4096`).
example :
    IsRank24EqualCoxeter (RootfulNiemeierType.e8Cubed.components : Multiset DynkinType.Component) ∧
      RootfulNiemeierType.e8Cubed.coxeterNumber = 30 ∧
      RootfulNiemeierType.e8Cubed.rootCount = 720 ∧
      RootfulNiemeierType.e8Cubed.glueOrder = 1 :=
  ⟨isRank24EqualCoxeter_components .e8Cubed, rfl, rfl, rfl⟩

example :
    IsRank24EqualCoxeter (RootfulNiemeierType.d24.components : Multiset DynkinType.Component) ∧
      RootfulNiemeierType.d24.coxeterNumber = 46 ∧
      RootfulNiemeierType.d24.rootCount = 1104 ∧
      RootfulNiemeierType.d24.glueOrder = 2 :=
  ⟨isRank24EqualCoxeter_components .d24, rfl, rfl, rfl⟩

example :
    IsRank24EqualCoxeter (RootfulNiemeierType.a11d7e6.components : Multiset DynkinType.Component) ∧
      RootfulNiemeierType.a11d7e6.coxeterNumber = 12 ∧
      RootfulNiemeierType.a11d7e6.rootCount = 288 :=
  ⟨isRank24EqualCoxeter_components .a11d7e6, rfl, rfl⟩

example :
    IsRank24EqualCoxeter
        (RootfulNiemeierType.a1TwentyFourth.components : Multiset DynkinType.Component) ∧
      RootfulNiemeierType.a1TwentyFourth.coxeterNumber = 2 ∧
      RootfulNiemeierType.a1TwentyFourth.rootCount = 48 ∧
      RootfulNiemeierType.a1TwentyFourth.glueOrder = 4096 :=
  ⟨isRank24EqualCoxeter_components .a1TwentyFourth, rfl, rfl, rfl⟩

-- Negative sharpness witness 1: `{A₁, A₂₃}` has total rank `24` (`1 + 23 = 24`), but fails
-- `IsRank24EqualCoxeter` because `h(A₁) = 2 ≠ 24 = h(A₂₃)`.
example :
    let c₁ : DynkinType.Component := ⟨.A 1, DynkinType.valid_A.mpr (by decide),
      DynkinType.isSimplyLaced_A 1⟩
    let c₂ : DynkinType.Component := ⟨.A 23, DynkinType.valid_A.mpr (by decide),
      DynkinType.isSimplyLaced_A 23⟩
    (([c₁, c₂] : Multiset DynkinType.Component).map DynkinType.Component.rank).sum = 24 ∧
      ¬ IsRank24EqualCoxeter ([c₁, c₂] : Multiset DynkinType.Component) := by
  intro c₁ c₂
  refine ⟨by decide, fun hm ↦ ?_⟩
  obtain ⟨h, hh⟩ := hm.exists_coxeterNumber
  have h1 : c₁.1.numRoots = c₁.rank * h := hh c₁ (by simp)
  have h2 : c₂.1.numRoots = c₂.rank * h := hh c₂ (by simp)
  change 1 * (1 + 1) = 1 * h at h1
  change 23 * (23 + 1) = 23 * h at h2
  omega

-- Negative sharpness witness 2: the trivial subgroup `⊥ ≤ D₂₄* / D₂₄` is isotropic and vacuously
-- root-free, yet fails `IsRootFreeGlueCode` because `|D₂₄* / D₂₄| = 4 ≠ 1`, so `⊥` is not
-- Lagrangian.
example :
    ¬ IsRootFreeGlueCode RootfulNiemeierType.d24.rootLattice
        (DynkinType.isEven_pi_rootLattice _ _) (⊥ : AddSubgroup _) := by
  intro hC
  have hsq := isRootFreeGlueCode_natCard_sq RootfulNiemeierType.d24.rootLattice
    (DynkinType.isEven_pi_rootLattice _ _) hC
  have hcardA := (isRootFreeGlueCode_canonical .d24).2.2
  rw [hcardA] at hsq
  have hbot : Nat.card (⊥ : AddSubgroup RootfulNiemeierType.d24.rootLattice.DiscriminantGroup) =
    1 :=
    Nat.card_unique
  rw [hbot] at hsq
  norm_num [RootfulNiemeierType.glueOrder] at hsq

-- Negative sharpness witness 3: `D₂₄` itself is not an even unimodular overlattice of `D₂₄`
-- (the root lattice `D₂₄` has discriminant `4 ≠ 1`, so gluing is strictly required).
example :
    ¬ IsRootPreservingEvenUnimodularOverlattice
        RootfulNiemeierType.d24.rootLattice RootfulNiemeierType.d24.rootLattice := by
  intro hM
  have hrel := relIndex_eq_natCard_of_isRootPreservingEvenUnimodularOverlattice
    RootfulNiemeierType.d24.rootLattice RootfulNiemeierType.d24.rootLattice
    (DynkinType.isPosDef_pi_rootLattice _ _) (DynkinType.isEven_pi_rootLattice _ _) hM
  have hcardA := (isRootFreeGlueCode_canonical .d24).2.2
  rw [← RootfulNiemeierType.d24.rootLattice.natCard_discriminantGroup, hcardA] at hrel
  have hself :
      RootfulNiemeierType.d24.rootLattice.carrier.toAddSubgroup.relIndex
        RootfulNiemeierType.d24.rootLattice.carrier.toAddSubgroup = 1 :=
    AddSubgroup.relIndex_self _
  rw [hself] at hrel
  norm_num [RootfulNiemeierType.glueOrder] at hrel

end Witnesses

end PaperLib.NiemeierClassification
