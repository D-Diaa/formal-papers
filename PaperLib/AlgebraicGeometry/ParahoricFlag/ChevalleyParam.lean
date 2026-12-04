/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyBigCell
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Weight.Order
import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Chevalley Big-Cell Parametrization and Defining Hopf Ideal

For a valid Dynkin type `t` and Chevalley datum `D : t.ChevalleyDatum ht`, this module establishes:

1. **Weight-degree ordered root lists and parameter extraction**: enumerations
   `posRootOrderedList` and `negRootOrderedList` sorted by root degree, with subring membership
   (`rootParams_mem_subring_of_list_prod_mem`) and injectivity
   (`list_prod_rootSubgroupPoints_inj`) whenever `c_D = |P / Λ(D)|` is a unit.
2. **Big-cell parametrization (`bigCellParam`)**: surjective onto `bigCellSet D A`, injective when
   `c_D` is a unit, and represented by the integral coordinate ring `BigCellRing t`.
3. **Defining Hopf ideal = big-cell kernel (`ker_bigCellCoordMap_eq_kostantToralDefiningIdeal`)**:
   the coordinate kernel of `μ : 𝔾ₐ^|Φ⁻| × 𝔾ₘ^r × 𝔾ₐ^|Φ⁺| → D.groupScheme` over `ℤ` equals
   `kostantToralDefiningIdeal`.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra WithConv
open scoped TensorProduct

namespace AlgebraicGeometry.Parahoric

universe u v

section CardinalityAndUnits

variable {t : DynkinType} {ht : t.Valid}

/-- The cardinality of the fundamental group quotient `(Fin t.rank → ℤ) ⧸ D.weightLattice` is
strictly positive. -/
theorem fundamentalGroupCard_pos (D : t.ChevalleyDatum ht) :
    0 < Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
  refine Nat.pos_of_ne_zero ?_
  have hne : D.weightLattice.toAddSubgroup.index ≠ 0 :=
    Int.submodule_toAddSubgroup_index_ne_zero_iff.mpr ⟨D.weightLatticeBasis.equivFun⟩
  have hcard : Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) =
      D.weightLattice.toAddSubgroup.index := by
    rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin t.rank)) D.weightLattice
      D.weightLatticeBasis, AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin t.rank))
      D.weightLattice.toAddSubgroup D.weightLatticeBasis]
    rfl
  rwa [hcard]

/-- If `0 < d`, every prime dividing `d` divides `c`, and `(c : A)` is a unit in a commutative
ring `A`, then `(d : A)` is also a unit in `A`. -/
theorem isUnit_natCast_of_prime_dvd {A : Type*} [CommRing A] {c d : ℕ}
    (hc : IsUnit (c : A)) (hd : 0 < d) (hprime : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ c) :
    IsUnit (d : A) := by
  induction d using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, rfl⟩ := hpn
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hd
        · exact hm
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      have hp_unit : IsUnit (p : A) := by
        obtain ⟨q, hq⟩ := hprime p hp (dvd_mul_right p m)
        have hmul : (c : A) = (p : A) * (q : A) := by rw [hq, Nat.cast_mul]
        rw [hmul] at hc
        exact isUnit_of_mul_isUnit_left hc
      have hm_unit : IsUnit (m : A) :=
        ih m hm_lt hm_pos fun q hq hqm => hprime q hq (dvd_mul_of_dvd_right hqm p)
      simpa [Nat.cast_mul] using hp_unit.mul hm_unit

/-- Over a field `F`, `¬ ringChar F ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)` implies that
this cardinality is a unit in `F`. -/
theorem isUnit_fundamentalGroupCard_of_not_dvd_ringChar (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F]
    (htame : ¬ ringChar F ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : F) := by
  refine isUnit_iff_ne_zero.mpr fun h0 => htame ?_
  exact (ringChar.spec F _).mp h0

end CardinalityAndUnits

/-! ### 1. Weight-Degree Ordered Root Lists and Root-Parameter Extraction -/

section OrderedRootExtraction

variable {t : DynkinType} {ht : t.Valid}

private theorem exists_ordered_list_of_finset {α : Type*}
    (S : Finset α) (f : α → ℚ) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.Pairwise (fun a b => f a ≤ f b) := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS
    exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S f hne
    have hcard : (S.erase a).card = n := by
      rw [Finset.card_erase_of_mem haS, hn]; omega
    obtain ⟨l, hl_nodup, hl_mem, hl_pw⟩ := ih (S.erase a) hcard
    refine ⟨a :: l, List.nodup_cons.mpr ⟨fun ha => ?_, hl_nodup⟩, fun x => ?_,
      List.pairwise_cons.mpr ⟨fun b hb => hamin b (Finset.mem_of_mem_erase ((hl_mem b).mp hb)),
        hl_pw⟩⟩
    · exact (Finset.notMem_erase a S) ((hl_mem a).mp ha)
    · simp only [List.mem_cons, hl_mem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact haS
        · exact hx
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxa, hx⟩

/-- A fixed duplicate-free enumeration of the positive roots sorted by nondecreasing
`t.weightDegree ht`. -/
noncomputable def posRootOrderedList (t : DynkinType) (ht : t.Valid) : List (Fin t.numRoots) :=
  Classical.choose (exists_ordered_list_of_finset (dynkinPosRootsFinset t ht)
    (fun γ => t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))

theorem posRootOrderedList_nodup (t : DynkinType) (ht : t.Valid) :
    (posRootOrderedList t ht).Nodup :=
  (Classical.choose_spec (exists_ordered_list_of_finset (dynkinPosRootsFinset t ht)
    (fun γ => t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))).1

theorem mem_posRootOrderedList (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    γ ∈ posRootOrderedList t ht ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
  ((Classical.choose_spec (exists_ordered_list_of_finset (dynkinPosRootsFinset t ht)
    (fun γ => t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))).2.1 γ).trans
    (mem_dynkinPosRootsFinset γ)

theorem posRootOrderedList_pairwise (t : DynkinType) (ht : t.Valid) :
    (posRootOrderedList t ht).Pairwise (fun α β =>
      t.weightDegree ht ((t.simplyConnectedRootDatum ht).root α) ≤
        t.weightDegree ht ((t.simplyConnectedRootDatum ht).root β)) :=
  (Classical.choose_spec (exists_ordered_list_of_finset (dynkinPosRootsFinset t ht)
    (fun γ => t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))).2.2

/-- A fixed duplicate-free enumeration of the negative roots sorted by nondecreasing
`-(t.weightDegree ht)`. -/
noncomputable def negRootOrderedList (t : DynkinType) (ht : t.Valid) : List (Fin t.numRoots) :=
  Classical.choose (exists_ordered_list_of_finset (dynkinNegRootsFinset t ht)
    (fun γ => -t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))

theorem negRootOrderedList_nodup (t : DynkinType) (ht : t.Valid) :
    (negRootOrderedList t ht).Nodup :=
  (Classical.choose_spec (exists_ordered_list_of_finset (dynkinNegRootsFinset t ht)
    (fun γ => -t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))).1

theorem mem_negRootOrderedList (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    γ ∈ negRootOrderedList t ht ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
  ((Classical.choose_spec (exists_ordered_list_of_finset (dynkinNegRootsFinset t ht)
    (fun γ => -t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))).2.1 γ).trans
    (mem_dynkinNegRootsFinset γ)

theorem negRootOrderedList_pairwise (t : DynkinType) (ht : t.Valid) :
    (negRootOrderedList t ht).Pairwise (fun α β =>
      -t.weightDegree ht ((t.simplyConnectedRootDatum ht).root α) ≤
        -t.weightDegree ht ((t.simplyConnectedRootDatum ht).root β)) :=
  (Classical.choose_spec (exists_ordered_list_of_finset (dynkinNegRootsFinset t ht)
    (fun γ => -t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ)))).2.2

private theorem rootSubgroupPoints_weight_shift (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (γ : Fin t.numRoots) (u : A) {r s : Fin D.dim}
    (hne : (((D.rootSubgroupPoints γ A (ofAdd u) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) r s) ≠ 0) :
    r = s ∨ ∃ n : ℕ, 0 < n ∧
      D.weight r = D.weight s + n • (t.simplyConnectedRootDatum ht).root γ := by
  by_contra h
  push Not at h
  obtain ⟨hrs, hno⟩ := h
  apply hne
  rw [coe_rootSubgroupPoints_eq_kostantRootSubgroupMatrix,
    kostantRootSubgroupMatrix_apply_eq_one_apply_of_forall_weight_ne
      (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
      D.basis D.weight γ
      (isNilpotent_apply_ι_chevalleySystem D.representation
        D.isNilpotent_representation_rootGenerator γ)
      D.isCartanWeightVector_basis (t.lie_lieBasis_h_chevalleySystem ht γ) _ hno]
  exact Matrix.one_apply_ne hrs

private theorem rootSubgroupPoints_diag_eq_one (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (f : (Fin t.rank → ℤ) →+ ℚ) {γ : Fin t.numRoots}
    (hpos : 0 < f ((t.simplyConnectedRootDatum ht).root γ)) (u : A) (r : Fin D.dim) :
    (((D.rootSubgroupPoints γ A (ofAdd u) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) r r) = 1 := by
  rw [coe_rootSubgroupPoints_eq_kostantRootSubgroupMatrix,
    kostantRootSubgroupMatrix_apply_eq_one_apply_of_forall_weight_ne
      (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
      D.basis D.weight γ
      (isNilpotent_apply_ι_chevalleySystem D.representation
        D.isNilpotent_representation_rootGenerator γ)
      D.isCartanWeightVector_basis (t.lie_lieBasis_h_chevalleySystem ht γ) _]
  · exact Matrix.one_apply_eq r
  · intro n hn heq
    have hf := congrArg f heq
    rw [map_add, map_nsmul, nsmul_eq_mul] at hf
    have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have hmul : (0 : ℚ) < (n : ℚ) * f ((t.simplyConnectedRootDatum ht).root γ) :=
      mul_pos hnpos hpos
    linarith

private theorem list_prod_rootSubgroupPoints_weight_lower (D : t.ChevalleyDatum ht) (A : Type v)
    [CommRing A] (f : (Fin t.rank → ℤ) →+ ℚ) (d : ℚ) (hd : 0 < d) (u : Fin t.numRoots → A) :
    ∀ (l : List (Fin t.numRoots)),
      (∀ γ ∈ l, d ≤ f ((t.simplyConnectedRootDatum ht).root γ)) →
      ∀ r s : Fin D.dim,
        ((((l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s) ≠ 0 →
        r = s ∨ f (D.weight s) + d ≤ f (D.weight r) := by
  intro l
  induction l with
  | nil =>
    intro _ r s hne
    left
    by_contra hrs
    apply hne
    simp [Matrix.one_apply_ne hrs]
  | cons α l' ih =>
    intro hle r s hne
    have hαd : d ≤ f ((t.simplyConnectedRootDatum ht).root α) := hle α (List.mem_cons_self ..)
    have hl'd : ∀ γ ∈ l', d ≤ f ((t.simplyConnectedRootDatum ht).root γ) :=
      fun γ hγ => hle γ (List.mem_cons_of_mem _ hγ)
    rw [List.map_cons, List.prod_cons] at hne
    change ((((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) *
      (((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A)) r s) ≠ 0 at hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hX : (((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) r k) ≠ 0 := left_ne_zero_of_mul hk
    have hY : ((((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) k s) ≠ 0 :=
      right_ne_zero_of_mul hk
    have h1 := rootSubgroupPoints_weight_shift D A α (u α) hX
    have h2 := ih hl'd k s hY
    rcases h1 with rfl | ⟨n, hn, hwr⟩
    · exact h2
    · right
      have hfr : f (D.weight k) + d ≤ f (D.weight r) := by
        have hf := congrArg f hwr
        rw [map_add, map_nsmul, nsmul_eq_mul] at hf
        have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        nlinarith
      rcases h2 with rfl | hfk
      · exact hfr
      · linarith

private theorem list_prod_rootSubgroupPoints_diag_eq_one (D : t.ChevalleyDatum ht) (A : Type v)
    [CommRing A] (f : (Fin t.rank → ℤ) →+ ℚ) (d : ℚ) (hd : 0 < d) (u : Fin t.numRoots → A) :
    ∀ (l : List (Fin t.numRoots)),
      (∀ γ ∈ l, d ≤ f ((t.simplyConnectedRootDatum ht).root γ)) →
      ∀ r : Fin D.dim,
        ((((l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A) r r) = 1 := by
  intro l
  induction l with
  | nil => intro _ r; simp
  | cons α l' ih =>
    intro hle r
    have hαd : d ≤ f ((t.simplyConnectedRootDatum ht).root α) := hle α (List.mem_cons_self ..)
    have hl'd : ∀ γ ∈ l', d ≤ f ((t.simplyConnectedRootDatum ht).root γ) :=
      fun γ hγ => hle γ (List.mem_cons_of_mem _ hγ)
    rw [List.map_cons, List.prod_cons]
    change ((((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) *
      (((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) r r) = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [rootSubgroupPoints_diag_eq_one D A f (lt_of_lt_of_le hd hαd) (u α) r,
        ih hl'd r, mul_one]
    · intro k _ hkr
      by_contra hne
      have hX := left_ne_zero_of_mul hne
      have hY := right_ne_zero_of_mul hne
      rcases rootSubgroupPoints_weight_shift D A α (u α) hX with h | ⟨n, hn, hwr⟩
      · exact hkr h.symm
      · rcases list_prod_rootSubgroupPoints_weight_lower D A f d hd u l' hl'd k r hY with
          h | hfk
        · exact hkr h
        · have hf := congrArg f hwr
          rw [map_add, map_nsmul, nsmul_eq_mul] at hf
          have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
          nlinarith
    · intro hr; exact absurd (Finset.mem_univ r) hr

private theorem list_prod_rootSubgroupPoints_apply_of_weight_eq_add (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (f : (Fin t.rank → ℤ) →+ ℚ) (γ₀ : Fin t.numRoots)
    (hγ₀ : 0 < f ((t.simplyConnectedRootDatum ht).root γ₀)) (u : Fin t.numRoots → A) :
    ∀ (l : List (Fin t.numRoots)), l.Nodup →
      (∀ γ ∈ l, f ((t.simplyConnectedRootDatum ht).root γ₀) ≤
        f ((t.simplyConnectedRootDatum ht).root γ)) →
      ∀ {r s : Fin D.dim},
        D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ₀ →
        ((((l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s) =
          if γ₀ ∈ l then ((rootOperatorMatrix D γ₀ r s : ℤ) : A) * u γ₀ else 0 := by
  set d := f ((t.simplyConnectedRootDatum ht).root γ₀)
  intro l
  induction l with
  | nil =>
    intro _ _ r s hrs
    simp only [List.not_mem_nil, ↓reduceIte, List.map_nil, List.prod_nil]
    have hne : r ≠ s := by
      intro h; subst h
      have hf := congrArg f hrs
      rw [map_add] at hf
      linarith
    simp [Matrix.one_apply_ne hne]
  | cons α l' ih =>
    intro hnodup hle r s hrs
    obtain ⟨hαnot, hl'nodup⟩ := List.nodup_cons.mp hnodup
    have hαd : d ≤ f ((t.simplyConnectedRootDatum ht).root α) := hle α (List.mem_cons_self ..)
    have hl'd : ∀ γ ∈ l', d ≤ f ((t.simplyConnectedRootDatum ht).root γ) :=
      fun γ hγ => hle γ (List.mem_cons_of_mem _ hγ)
    have hrne : r ≠ s := by
      intro h; subst h
      have hf := congrArg f hrs
      rw [map_add] at hf
      linarith
    rw [List.map_cons, List.prod_cons]
    change ((((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) *
      (((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) r s) = _
    rw [Matrix.mul_apply]
    have hsum :
        ∑ k : Fin D.dim,
          (((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) r k) *
          ((((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) k s) =
        (((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) r r) *
          ((((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s) +
        (((D.rootSubgroupPoints α A (ofAdd (u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) r s) *
          ((((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) s s) := by
      rw [← Finset.sum_subset (s₁ := {r, s}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hrne]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        by_contra hne
        have hX := left_ne_zero_of_mul hne
        have hY := right_ne_zero_of_mul hne
        rcases rootSubgroupPoints_weight_shift D A α (u α) hX with h | ⟨n, hn, hwr⟩
        · exact hk.1 h.symm
        · rcases list_prod_rootSubgroupPoints_weight_lower D A f d hγ₀ u l' hl'd k s hY with
            h | hfk
          · exact hk.2 h
          · have hf1 := congrArg f hrs
            have hf2 := congrArg f hwr
            rw [map_add] at hf1
            rw [map_add, map_nsmul, nsmul_eq_mul] at hf2
            have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
            nlinarith
    rw [hsum, rootSubgroupPoints_diag_eq_one D A f (lt_of_lt_of_le hγ₀ hαd) (u α) r,
      list_prod_rootSubgroupPoints_diag_eq_one D A f d hγ₀ u l' hl'd s, one_mul, mul_one,
      ih hl'nodup hl'd hrs]
    by_cases hαeq : γ₀ = α
    · subst hαeq
      rw [rootSubgroupPoints_apply_of_weight_eq_add D A γ₀ (u γ₀) hrs]
      simp [hαnot]
    · have hX0 : (((D.rootSubgroupPoints α A (ofAdd (u α)) :
          Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A) r s) = 0 := by
        by_contra hne
        rcases rootSubgroupPoints_weight_shift D A α (u α) hne with h | ⟨n, hn, hwr⟩
        · exact hrne h
        · have hroot : (t.simplyConnectedRootDatum ht).root γ₀ =
              n • (t.simplyConnectedRootDatum ht).root α := add_left_cancel (hrs.symm.trans hwr)
          have hf := congrArg f hroot
          rw [map_nsmul, nsmul_eq_mul] at hf
          have hn_eq : n = 1 := by
            by_contra hn1
            have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 ≤ n)
            nlinarith
          subst hn_eq
          rw [one_smul] at hroot
          exact hαeq ((t.simplyConnectedRootDatum ht).root.injective hroot)
      rw [hX0, add_zero]
      simp [hαeq]

/-- If an ordered product of root subgroups in nondecreasing `f`-degree has all matrix entries in a
subring `S ⊆ A` where `c_D` is a unit, then every root parameter `u γ` (`γ ∈ l`) lies in `S`. -/
theorem rootParams_mem_subring_of_list_prod_mem (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (S : Subring A)
    (hunit : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : S))
    (f : (Fin t.rank → ℤ) →+ ℚ) (u : Fin t.numRoots → A) :
    ∀ (l : List (Fin t.numRoots)), l.Nodup →
      (∀ γ ∈ l, 0 < f ((t.simplyConnectedRootDatum ht).root γ)) →
      l.Pairwise (fun a b => f ((t.simplyConnectedRootDatum ht).root a) ≤
        f ((t.simplyConnectedRootDatum ht).root b)) →
      (∀ r s : Fin D.dim,
        ((((l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s) ∈ S) →
      ∀ γ ∈ l, u γ ∈ S := by
  intro l
  induction l with
  | nil => intro _ _ _ _ γ hγ; simp at hγ
  | cons α l' ih =>
    intro hnodup hpos hpw hmem
    obtain ⟨_, hl'nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hαle, hl'pw⟩ := List.pairwise_cons.mp hpw
    have hαpos : 0 < f ((t.simplyConnectedRootDatum ht).root α) := hpos α (List.mem_cons_self ..)
    have hle : ∀ γ ∈ α :: l', f ((t.simplyConnectedRootDatum ht).root α) ≤
        f ((t.simplyConnectedRootDatum ht).root γ) := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact le_rfl
      · exact hαle γ hγ'
    obtain ⟨d, c, hd_pos, hd_prime, hc_supp, hc_sum⟩ := exists_rootParameter_linear_extractor D α
    have hd_unit : IsUnit (d : S) := isUnit_natCast_of_prime_dvd hunit hd_pos hd_prime
    have hdu : (d : A) * u α = ∑ r : Fin D.dim, ∑ s : Fin D.dim, (c r s : A) *
        ((((((α :: l').map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s)) := by
      rw [← hc_sum A (u α)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hrs : D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root α
      · rw [rootSubgroupPoints_apply_of_weight_eq_add D A α (u α) hrs,
          list_prod_rootSubgroupPoints_apply_of_weight_eq_add D A f α hαpos u (α :: l')
            hnodup hle hrs]
        simp
      · rw [hc_supp r s hrs, Int.cast_zero, zero_mul, zero_mul]
    have hdu_mem : (d : A) * u α ∈ S := by
      rw [hdu]
      refine S.sum_mem fun r _ => S.sum_mem fun s _ => S.mul_mem ?_ (hmem r s)
      exact intCast_mem S (c r s)
    obtain ⟨ud, hud⟩ := hd_unit
    have huα_mem : u α ∈ S := by
      have hmul : ((ud⁻¹ : Sˣ) : A) * ((d : A) * u α) = u α := by
        rw [← mul_assoc]
        have h1 : (((ud⁻¹ : Sˣ) : S) : A) * (((ud : Sˣ) : S) : A) = 1 := by
          norm_cast
          exact Units.inv_mul ud
        have hud' : (((ud : Sˣ) : S) : A) = (d : A) := by
          simpa using congrArg (S.subtype : S → A) hud
        rw [← hud', h1, one_mul]
      rw [← hmul]
      exact S.mul_mem ((ud⁻¹ : Sˣ) : S).2 hdu_mem
    have hneg_mem : ∀ r s : Fin D.dim,
        (((D.rootSubgroupPoints α A (ofAdd (-u α)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A) r s) ∈ S := by
      let uS : S := ⟨-u α, S.neg_mem huα_mem⟩
      have hmap := D.map_rootSubgroupPoints S.subtype α (ofAdd uS)
      intro r s
      have hentry := congrArg (fun x : D.points A =>
        ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A) r s) hmap
      rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hentry
      change S.subtype _ = _ at hentry
      simp only [toAdd_ofAdd, Subring.coe_subtype, uS] at hentry
      rw [← hentry]
      exact ((((D.rootSubgroupPoints α S (ofAdd uS) : Matrix.GeneralLinearGroup (Fin D.dim) S) :
        Matrix (Fin D.dim) (Fin D.dim) S) r s)).2
    have hl'_mem : ∀ r s : Fin D.dim,
        ((((l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) r s) ∈ S := by
      have hcancel : (l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
          D.rootSubgroupPoints α A (ofAdd (-u α)) *
            ((α :: l').map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod := by
        rw [List.map_cons, List.prod_cons, ← mul_assoc, ← map_mul, ← ofAdd_add, neg_add_cancel,
          ofAdd_zero, map_one, one_mul]
      intro r s
      rw [hcancel]
      change ((((D.rootSubgroupPoints α A (ofAdd (-u α)) :
          Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) *
        ((((α :: l').map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A)) r s) ∈ S
      rw [Matrix.mul_apply]
      exact S.sum_mem fun k _ => S.mul_mem (hneg_mem r k) (hmem k s)
    intro γ hγ
    rcases List.mem_cons.mp hγ with rfl | hγ'
    · exact huα_mem
    · exact ih hl'nodup (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hl'pw hl'_mem γ hγ'

/-- Over any commutative ring `A` in which `c_D` is a unit, an ordered product of root subgroups
sorted by nondecreasing `f`-degree determines all its parameters uniquely. -/
theorem list_prod_rootSubgroupPoints_inj (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (hunit : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : A))
    (f : (Fin t.rank → ℤ) →+ ℚ) {u v : Fin t.numRoots → A} :
    ∀ (l : List (Fin t.numRoots)), l.Nodup →
      (∀ γ ∈ l, 0 < f ((t.simplyConnectedRootDatum ht).root γ)) →
      l.Pairwise (fun a b => f ((t.simplyConnectedRootDatum ht).root a) ≤
        f ((t.simplyConnectedRootDatum ht).root b)) →
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
        (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (v γ))).prod →
      ∀ γ ∈ l, u γ = v γ := by
  intro l
  induction l with
  | nil => intro _ _ _ _ γ hγ; simp at hγ
  | cons α l' ih =>
    intro hnodup hpos hpw heq
    obtain ⟨_, hl'nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hαle, hl'pw⟩ := List.pairwise_cons.mp hpw
    have hαpos : 0 < f ((t.simplyConnectedRootDatum ht).root α) := hpos α (List.mem_cons_self ..)
    have hle : ∀ γ ∈ α :: l', f ((t.simplyConnectedRootDatum ht).root α) ≤
        f ((t.simplyConnectedRootDatum ht).root γ) := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact le_rfl
      · exact hαle γ hγ'
    obtain ⟨d, c, hd_pos, hd_prime, hc_supp, hc_sum⟩ := exists_rootParameter_linear_extractor D α
    have hd_unit : IsUnit (d : A) := isUnit_natCast_of_prime_dvd hunit hd_pos hd_prime
    have hdu : (d : A) * u α = (d : A) * v α := by
      rw [← hc_sum A (u α), ← hc_sum A (v α)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hrs : D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root α
      · rw [rootSubgroupPoints_apply_of_weight_eq_add D A α (u α) hrs,
          rootSubgroupPoints_apply_of_weight_eq_add D A α (v α) hrs]
        have h1 := list_prod_rootSubgroupPoints_apply_of_weight_eq_add D A f α hαpos u (α :: l')
          hnodup hle hrs
        have h2 := list_prod_rootSubgroupPoints_apply_of_weight_eq_add D A f α hαpos v (α :: l')
          hnodup hle hrs
        simp only [List.mem_cons, true_or, ↓reduceIte] at h1 h2
        rw [← h1, ← h2]
        congr 1
        exact congrArg (fun x : D.points A =>
          ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) r s) heq
      · rw [hc_supp r s hrs, Int.cast_zero, zero_mul, zero_mul]
    have huα : u α = v α := hd_unit.mul_left_cancel hdu
    have heq' : (l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
        (l'.map fun γ => D.rootSubgroupPoints γ A (ofAdd (v γ))).prod := by
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, huα] at heq
      exact mul_left_cancel heq
    intro γ hγ
    rcases List.mem_cons.mp hγ with rfl | hγ'
    · exact huα
    · exact ih hl'nodup (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hl'pw heq' γ hγ'

end OrderedRootExtraction

/-! ### 2. Big-Cell Parametrization and the Defining Hopf Ideal -/

section BigCellParametrization

variable {t : DynkinType} {ht : t.Valid}

/-- The ordered big-cell parametrization `U⁻ × T × U⁺ → D.points A`. -/
noncomputable def bigCellParam (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) : D.points A :=
  ((negRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod *
    D.torusPoints A s *
    ((posRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod
theorem bigCellParam_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    bigCellParam D A u s =
      ((negRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod *
        D.torusPoints A s *
        ((posRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :=
  (rfl)

theorem bigCellParam_neg_mem (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (u : Fin t.numRoots → A) :
    ((negRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod ∈
      negativePoints D A :=
  Subgroup.list_prod_mem _ fun _ hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact rootSubgroupPoints_mem_negativePoints D A ((mem_negRootOrderedList t ht γ).mp hγ) _

theorem bigCellParam_pos_mem (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (u : Fin t.numRoots → A) :
    ((posRootOrderedList t ht).map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod ∈
      D.positivePoints A :=
  Subgroup.list_prod_mem _ fun _ hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact D.rootSubgroupPoints_mem_positivePoints A ((mem_posRootOrderedList t ht γ).mp hγ) _

theorem bigCellParam_mem_bigCellSet (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    bigCellParam D A u s ∈ bigCellSet D A :=
  (mem_bigCellSet_iff D A _).mpr
    ⟨_, bigCellParam_neg_mem D A u, s, _, bigCellParam_pos_mem D A u, rfl⟩

@[simp]
theorem bigCellParam_zero_one (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    bigCellParam D A 0 1 = 1 := by
  have hprod : ∀ l : List (Fin t.numRoots),
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (0 : A))).prod = 1 := fun l => by
    induction l with
    | nil => rfl
    | cons γ l' _ => simp
  simp [bigCellParam]

@[simp]
theorem map_bigCellParam (D : t.ChevalleyDatum ht) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    (D.pointsPresentation A).map (D.pointsPresentation B) φ (bigCellParam D A u s) =
      bigCellParam D B (fun γ => φ (u γ)) (fun i => Units.map φ.toMonoidHom (s i)) := by
  simp only [bigCellParam, map_mul, map_list_prod, List.map_map, Function.comp_def,
    D.map_rootSubgroupPoints, D.map_torusPoints, toAdd_ofAdd]

/-- Every element of `bigCellSet D A` is of the form `bigCellParam D A u s`. -/
theorem mem_bigCellSet_iff_exists_bigCellParam (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (g : D.points A) :
    g ∈ bigCellSet D A ↔ ∃ u s, bigCellParam D A u s = g := by
  constructor
  · intro hg
    obtain ⟨v, hv, s, u, hu, rfl⟩ := (mem_bigCellSet_iff D A g).mp hg
    obtain ⟨un, hun⟩ := (mem_negativePoints_iff_exists_list_prod D A
      (negRootOrderedList_nodup t ht) (mem_negRootOrderedList t ht) v).mp hv
    obtain ⟨up, hup⟩ := (mem_positivePoints_iff_exists_list_prod D A
      (posRootOrderedList_nodup t ht) (mem_posRootOrderedList t ht) u).mp hu
    classical
    let w : Fin t.numRoots → A := fun γ =>
      if (t.rationalBase ht).IsPos γ then up γ else un γ
    refine ⟨w, s, ?_⟩
    rw [bigCellParam, ← hun, ← hup]
    congr 2
    · congr 1
      refine List.map_congr_left fun γ hγ => ?_
      have hneg := (mem_negRootOrderedList t ht γ).mp hγ
      have hnotpos : ¬ (t.rationalBase ht).IsPos γ := (mem_negRoots _ _ _).mp hneg
      simp [w, hnotpos]
    · refine List.map_congr_left fun γ hγ => ?_
      have hpos : (t.rationalBase ht).IsPos γ :=
        (mem_posRoots _ _ _).mp ((mem_posRootOrderedList t ht γ).mp hγ)
      simp [w, hpos]
  · rintro ⟨u, s, rfl⟩
    exact bigCellParam_mem_bigCellSet D A u s

/-- Over any commutative ring `A` in which `c_D` is a unit, `bigCellParam D A` is injective. -/
theorem bigCellParam_inj (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (hunit : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : A))
    {u₁ u₂ : Fin t.numRoots → A} {s₁ s₂ : Fin t.rank → Aˣ}
    (heq : bigCellParam D A u₁ s₁ = bigCellParam D A u₂ s₂) :
    u₁ = u₂ ∧ s₁ = s₂ := by
  have hmat := congrArg (fun x : D.points A =>
    ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) heq
  simp only [bigCellParam, Subgroup.coe_mul, Units.val_mul] at hmat
  have hLDU := Matrix.eq_of_blockLDU_eq
    (blockUnitriangular_toDual_of_mem_negativePoints D A (bigCellParam_neg_mem D A u₁))
    (prBlockTri_torusPoints D A s₁ (weightBlockRank D))
    (prBlockTri_torusPoints D A s₁ (OrderDual.toDual ∘ weightBlockRank D))
    (blockUnitriangular_of_mem_positivePoints D A (bigCellParam_pos_mem D A u₁))
    (blockUnitriangular_toDual_of_mem_negativePoints D A (bigCellParam_neg_mem D A u₂))
    (prBlockTri_torusPoints D A s₂ (weightBlockRank D))
    (prBlockTri_torusPoints D A s₂ (OrderDual.toDual ∘ weightBlockRank D))
    (blockUnitriangular_of_mem_positivePoints D A (bigCellParam_pos_mem D A u₂))
    ((Matrix.isUnit_iff_isUnit_det _).mp ((D.torusPoints A s₁ :
      Matrix.GeneralLinearGroup (Fin D.dim) A).isUnit))
    hmat
  have hneg_eq : ((negRootOrderedList t ht).map fun γ =>
      D.rootSubgroupPoints γ A (ofAdd (u₁ γ))).prod =
      ((negRootOrderedList t ht).map fun γ =>
      D.rootSubgroupPoints γ A (ofAdd (u₂ γ))).prod :=
    (D.points A).subtype_injective (Units.ext hLDU.1)
  have hpos_eq : ((posRootOrderedList t ht).map fun γ =>
      D.rootSubgroupPoints γ A (ofAdd (u₁ γ))).prod =
      ((posRootOrderedList t ht).map fun γ =>
      D.rootSubgroupPoints γ A (ofAdd (u₂ γ))).prod :=
    (D.points A).subtype_injective (Units.ext hLDU.2.2)
  have hs : s₁ = s₂ := by
    have hdiag : ∀ j : Fin D.dim, torusCharacter s₁ (D.coordinateWeight j) =
        torusCharacter s₂ (D.coordinateWeight j) := fun j => by
      have hj := congrFun (congrFun hLDU.2.1 j) j
      apply Units.ext
      simpa [D.coe_torusPoints] using hj
    funext i
    have hmem : Pi.single (M := fun _ => ℤ) i (1 : ℤ) ∈
        Submodule.span ℤ (Set.range D.coordinateWeight) := by
      rw [D.span_range_coordinateWeight_eq_top]; trivial
    have hchar : ∀ w ∈ Submodule.span ℤ (Set.range D.coordinateWeight),
        torusCharacter s₁ w = torusCharacter s₂ w := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact hdiag j
      | zero => rw [torusCharacter_zero, torusCharacter_zero]
      | add x y _ _ hx hy => rw [torusCharacter_add, torusCharacter_add, hx, hy]
      | smul c x _ hx => rw [torusCharacter_zsmul, torusCharacter_zsmul, hx]
    simpa [torusCharacter_single] using hchar _ hmem
  have hpos_u := list_prod_rootSubgroupPoints_inj D hunit (t.weightDegree ht)
    (posRootOrderedList t ht) (posRootOrderedList_nodup t ht)
    (fun γ hγ => t.weightDegree_root_pos ht ((mem_posRootOrderedList t ht γ).mp hγ))
    (posRootOrderedList_pairwise t ht) hpos_eq
  have hneg_u := list_prod_rootSubgroupPoints_inj D hunit (-(t.weightDegree ht))
    (negRootOrderedList t ht) (negRootOrderedList_nodup t ht)
    (fun γ hγ => by
      simpa using neg_pos.mpr
        (t.weightDegree_root_neg ht ((mem_negRootOrderedList t ht γ).mp hγ)))
    (negRootOrderedList_pairwise t ht) hneg_eq
  refine ⟨funext fun γ => ?_, hs⟩
  by_cases hp : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  · exact hpos_u γ ((mem_posRootOrderedList t ht γ).mpr hp)
  · exact hneg_u γ ((mem_negRootOrderedList t ht γ).mpr
      ((not_mem_posRoots_iff_mem_negRoots _ _ _).mp hp))

/-- The integral polynomial ring of big-cell coordinates `ℤ[u_γ, t_i]`. -/
abbrev BigCellPoly (t : DynkinType) : Type :=
  MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ

/-- The torus coordinate product `∏ i, t_i` inverted in the big-cell coordinate ring. -/
noncomputable def bigCellTorusProd (t : DynkinType) : BigCellPoly t :=
  ∏ i : Fin t.rank, MvPolynomial.X (Sum.inr i)
theorem bigCellTorusProd_def (t : DynkinType) :
    bigCellTorusProd t = ∏ i : Fin t.rank, MvPolynomial.X (Sum.inr i) := (rfl)

/-- Wrapper around `Localization.Away x` exposing only `CommRing`, `Algebra R`,
`IsLocalization.Away x`, and `IsScalarTower ℤ R`, so its `Algebra ℤ` instance is
`Ring.toIntAlgebra` rather than `OreLocalization.instAlgebra`. -/
def IntLocalizationAway {R : Type u} [CommRing R] (x : R) : Type u :=
  Localization.Away x
namespace IntLocalizationAway
instance {R : Type u} [CommRing R] (x : R) : CommRing (IntLocalizationAway x) :=
  inferInstanceAs (CommRing (Localization.Away x))
instance {R : Type u} [CommRing R] (x : R) : Algebra R (IntLocalizationAway x) :=
  inferInstanceAs (Algebra R (Localization.Away x))
instance {R : Type u} [CommRing R] (x : R) : IsLocalization.Away x (IntLocalizationAway x) :=
  inferInstanceAs (IsLocalization.Away x (Localization.Away x))
instance {R : Type u} [CommRing R] (x : R) :
    IsScalarTower ℤ R (IntLocalizationAway x) :=
  ⟨fun z r y => by
    simp only [Algebra.smul_def, map_mul, eq_intCast, map_intCast, mul_assoc]⟩
theorem isDomain {R : Type u} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsDomain (IntLocalizationAway x) := by
  have hsub : Submonoid.powers x ≤ nonZeroDivisors R := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hx)
  exact IsLocalization.isDomain_localization (R := R) (M := Submonoid.powers x) hsub
end IntLocalizationAway

/-- Wrapper around `FractionRing R` for a domain `R` exposing only `Field`, `Algebra R`,
`IsFractionRing R`, and `IsScalarTower ℤ R`, avoiding `OreLocalization.instAlgebra` diamonds. -/
def IntFractionRing (R : Type u) [CommRing R] : Type u :=
  FractionRing R
namespace IntFractionRing
noncomputable instance (R : Type u) [CommRing R] [IsDomain R] : Field (IntFractionRing R) :=
  inferInstanceAs (Field (FractionRing R))
instance (R : Type u) [CommRing R] [IsDomain R] : Algebra R (IntFractionRing R) :=
  inferInstanceAs (Algebra R (FractionRing R))
instance (R : Type u) [CommRing R] [IsDomain R] : IsFractionRing R (IntFractionRing R) :=
  inferInstanceAs (IsFractionRing R (FractionRing R))
instance (R : Type u) [CommRing R] [IsDomain R] :
    IsScalarTower ℤ R (IntFractionRing R) :=
  ⟨fun z r y => by
    simp only [Algebra.smul_def, map_mul, eq_intCast, map_intCast, mul_assoc]⟩
end IntFractionRing

/-- The coordinate ring `O_Ω = ℤ[u_γ, t_i, t_i⁻¹]` of the big cell. -/
abbrev BigCellRing (t : DynkinType) : Type :=
  IntLocalizationAway (bigCellTorusProd t)
theorem bigCellTorusProd_ne_zero (t : DynkinType) : bigCellTorusProd t ≠ 0 := by
  rw [bigCellTorusProd, Finset.prod_ne_zero_iff]
  intro i _
  exact MvPolynomial.X_ne_zero _
theorem isDomain_bigCellRing (t : DynkinType) : IsDomain (BigCellRing t) :=
  IntLocalizationAway.isDomain (bigCellTorusProd_ne_zero t)
theorem charZero_bigCellRing (t : DynkinType) : CharZero (BigCellRing t) := by
  have hsub : Submonoid.powers (bigCellTorusProd t) ≤ nonZeroDivisors (BigCellPoly t) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (bigCellTorusProd_ne_zero t))
  have hinj : Function.Injective (algebraMap (BigCellPoly t) (BigCellRing t)) :=
    IsLocalization.injective (BigCellRing t) hsub
  have hinjZ : Function.Injective (Int.cast : ℤ → BigCellRing t) := by
    have hcomp : (Int.cast : ℤ → BigCellRing t) =
        (algebraMap (BigCellPoly t) (BigCellRing t)) ∘ (MvPolynomial.C : ℤ → BigCellPoly t) := by
      ext z; simp
    rw [hcomp]
    exact hinj.comp (MvPolynomial.C_injective (Fin t.numRoots ⊕ Fin t.rank) ℤ)
  exact ⟨fun a b h => Nat.cast_injective (R := ℤ) (hinjZ (by simpa using h))⟩

/-- The universal root coordinate `u_γ` in `BigCellRing t`. -/
noncomputable def bigCellRootVar (t : DynkinType) (γ : Fin t.numRoots) : BigCellRing t :=
  algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X (Sum.inl γ))
theorem bigCellRootVar_def (t : DynkinType) (γ : Fin t.numRoots) :
    bigCellRootVar t γ = algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X (Sum.inl γ)) :=
  (rfl)

/-- The universal torus coordinate `t_i` as a unit in `BigCellRing t`. -/
noncomputable def bigCellTorusVar (t : DynkinType) (i : Fin t.rank) : (BigCellRing t)ˣ :=
  IsUnit.unit <| by
    have hunit : IsUnit (algebraMap (BigCellPoly t) (BigCellRing t) (bigCellTorusProd t)) :=
      IsLocalization.Away.algebraMap_isUnit (bigCellTorusProd t)
    have hprod : algebraMap (BigCellPoly t) (BigCellRing t) (bigCellTorusProd t) =
        algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X (Sum.inr i)) *
          algebraMap (BigCellPoly t) (BigCellRing t)
            (∏ j ∈ Finset.univ.erase i, MvPolynomial.X (Sum.inr j)) := by
      rw [← map_mul]
      exact congrArg (algebraMap (BigCellPoly t) (BigCellRing t))
        (Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.X (Sum.inr j))
          (Finset.mem_univ i)).symm
    rw [hprod] at hunit
    exact isUnit_of_mul_isUnit_left hunit
theorem coe_bigCellTorusVar (t : DynkinType) (i : Fin t.rank) :
    ((bigCellTorusVar t i : (BigCellRing t)ˣ) : BigCellRing t) =
      algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X (Sum.inr i)) :=
  IsUnit.unit_spec _

/-- Evaluate the big-cell ring `BigCellRing t` at root parameters `u` and torus units `s`. -/
noncomputable def evalBigCellRing {A : Type*} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) : BigCellRing t →ₐ[ℤ] A :=
  IsLocalization.Away.liftAlgHom (bigCellTorusProd t)
    (f := MvPolynomial.aeval (Sum.elim u fun i => (s i : A))) <| by
    rw [bigCellTorusProd, map_prod]
    exact Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
      fun i _ => by simp
@[simp]
theorem evalBigCellRing_rootVar {A : Type*} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) (γ : Fin t.numRoots) :
    evalBigCellRing (t := t) u s (bigCellRootVar t γ) = u γ := by
  simp [evalBigCellRing, bigCellRootVar]
@[simp]
theorem evalBigCellRing_torusVar {A : Type*} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) (i : Fin t.rank) :
    evalBigCellRing (t := t) u s (bigCellTorusVar t i) = s i := by
  simp [evalBigCellRing, coe_bigCellTorusVar]

/-- The universal point of the big cell inside `D.points (BigCellRing t)`. -/
noncomputable def bigCellUniversalPoint (D : t.ChevalleyDatum ht) :
    D.points (BigCellRing t) :=
  bigCellParam D (BigCellRing t) (bigCellRootVar t) (bigCellTorusVar t)
theorem bigCellUniversalPoint_def (D : t.ChevalleyDatum ht) :
    bigCellUniversalPoint D =
      bigCellParam D (BigCellRing t) (bigCellRootVar t) (bigCellTorusVar t) := (rfl)

/-- The coordinate algebra homomorphism `μ^* : O(GL_n) → O_Ω` induced by the big cell. -/
noncomputable def bigCellCoordMap (D : t.ChevalleyDatum ht) :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] BigCellRing t :=
  ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm (bigCellUniversalPoint D).1).ofConv
theorem bigCellCoordMap_apply (D : t.ChevalleyDatum ht)
    (x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    bigCellCoordMap D x =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm (bigCellUniversalPoint D).1).ofConv x :=
  (rfl)

theorem map_evalBigCellRing_universalPoint (D : t.ChevalleyDatum ht)
    {A : Type*} [CommRing A] [Algebra ℤ A] (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation A)
        (evalBigCellRing u s).toRingHom (bigCellUniversalPoint D) =
      bigCellParam D A u s := by
  rw [bigCellUniversalPoint, map_bigCellParam]
  congr 1
  · funext γ; exact evalBigCellRing_rootVar u s γ
  · funext i; apply Units.ext; exact evalBigCellRing_torusVar u s i

theorem evalBigCellRing_comp_bigCellCoordMap (D : t.ChevalleyDatum ht)
    {A : Type*} [CommRing A] [Algebra ℤ A] (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    (evalBigCellRing (t := t) u s).comp (bigCellCoordMap D) =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm (bigCellParam D A u s).1).ofConv := by
  apply GeneralLinear.coordinateHopfAlgebra_algHom_ext ℤ D.dim
  intro r s'
  rw [AlgHom.comp_apply, bigCellCoordMap, GeneralLinear.pointsMulEquiv_symm_apply,
    GeneralLinear.generalLinearToPoint_apply, GeneralLinear.pointsMulEquiv_symm_apply,
    GeneralLinear.generalLinearToPoint_apply]
  have h := congrArg (fun x : D.points A =>
    ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s')
    (map_evalBigCellRing_universalPoint D u s)
  rw [GeneralLinear.IntegralPointsPresentation.coe_map] at h
  exact h

private abbrev BigCellPoly2 (t : DynkinType) : Type :=
  MvPolynomial ((Fin t.numRoots ⊕ Fin t.rank) ⊕ (Fin t.numRoots ⊕ Fin t.rank)) ℤ

private noncomputable def bigCellTorusProd2 (t : DynkinType) : BigCellPoly2 t :=
  (∏ i : Fin t.rank, MvPolynomial.X (Sum.inl (Sum.inr i))) *
    (∏ i : Fin t.rank, MvPolynomial.X (Sum.inr (Sum.inr i)))

private abbrev BigCellRing2 (t : DynkinType) : Type :=
  IntLocalizationAway (bigCellTorusProd2 t)

private theorem bigCellTorusProd2_ne_zero (t : DynkinType) : bigCellTorusProd2 t ≠ 0 := by
  rw [bigCellTorusProd2]
  refine mul_ne_zero ?_ ?_ <;>
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _

private theorem isDomain_bigCellRing2 (t : DynkinType) : IsDomain (BigCellRing2 t) := by
  have hsub : Submonoid.powers (bigCellTorusProd2 t) ≤ nonZeroDivisors (BigCellPoly2 t) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (bigCellTorusProd2_ne_zero t))
  exact IsLocalization.isDomain_localization hsub

private noncomputable def bigCellRingTensorEquiv (t : DynkinType) :
    BigCellRing t ⊗[ℤ] BigCellRing t ≃ₐ[ℤ] BigCellRing2 t := by
  have hprod2 : algebraMap (BigCellPoly2 t) (BigCellRing2 t) (bigCellTorusProd2 t) =
      algebraMap (BigCellPoly2 t) (BigCellRing2 t)
        (∏ i : Fin t.rank, MvPolynomial.X (Sum.inl (Sum.inr i))) *
      algebraMap (BigCellPoly2 t) (BigCellRing2 t)
        (∏ i : Fin t.rank, MvPolynomial.X (Sum.inr (Sum.inr i))) := by
    rw [← map_mul]; rfl
  let inL : BigCellRing t →ₐ[ℤ] BigCellRing2 t :=
    IsLocalization.Away.liftAlgHom (bigCellTorusProd t)
      (f := MvPolynomial.aeval fun x =>
        algebraMap (BigCellPoly2 t) (BigCellRing2 t) (MvPolynomial.X (Sum.inl x))) <| by
      have hu : IsUnit (algebraMap (BigCellPoly2 t) (BigCellRing2 t) (bigCellTorusProd2 t)) :=
        IsLocalization.Away.algebraMap_isUnit (bigCellTorusProd2 t)
      rw [hprod2] at hu
      have hL := isUnit_of_mul_isUnit_left hu
      simpa [bigCellTorusProd, map_prod] using hL
  let inR : BigCellRing t →ₐ[ℤ] BigCellRing2 t :=
    IsLocalization.Away.liftAlgHom (bigCellTorusProd t)
      (f := MvPolynomial.aeval fun x =>
        algebraMap (BigCellPoly2 t) (BigCellRing2 t) (MvPolynomial.X (Sum.inr x))) <| by
      have hu : IsUnit (algebraMap (BigCellPoly2 t) (BigCellRing2 t) (bigCellTorusProd2 t)) :=
        IsLocalization.Away.algebraMap_isUnit (bigCellTorusProd2 t)
      rw [hprod2] at hu
      have hR := isUnit_of_mul_isUnit_right hu
      simpa [bigCellTorusProd, map_prod] using hR
  let toF : BigCellRing t ⊗[ℤ] BigCellRing t →ₐ[ℤ] BigCellRing2 t :=
    Algebra.TensorProduct.lift inL inR fun _ _ => mul_comm _ _
  let invF : BigCellRing2 t →ₐ[ℤ] BigCellRing t ⊗[ℤ] BigCellRing t :=
    IsLocalization.Away.liftAlgHom (bigCellTorusProd2 t)
      (f := MvPolynomial.aeval (Sum.elim
        (fun x => Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ)
          (algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x)))
        (fun x => Algebra.TensorProduct.includeRight (R := ℤ)
          (algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x))))) <| by
      have h1 : IsUnit (algebraMap (BigCellPoly t) (BigCellRing t) (bigCellTorusProd t)) :=
        IsLocalization.Away.algebraMap_isUnit (bigCellTorusProd t)
      have hL := h1.map (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ)
        (A := BigCellRing t) (B := BigCellRing t))
      have hR := h1.map (Algebra.TensorProduct.includeRight (R := ℤ)
        (A := BigCellRing t) (B := BigCellRing t))
      simpa [bigCellTorusProd2, bigCellTorusProd, map_mul, map_prod] using hL.mul hR
  have hinL : ∀ x, inL (algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x)) =
      algebraMap (BigCellPoly2 t) (BigCellRing2 t) (MvPolynomial.X (Sum.inl x)) := fun x => by
    dsimp only [inL]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
  have hinR : ∀ x, inR (algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x)) =
      algebraMap (BigCellPoly2 t) (BigCellRing2 t) (MvPolynomial.X (Sum.inr x)) := fun x => by
    dsimp only [inR]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
  have hinvL : ∀ x, invF (algebraMap (BigCellPoly2 t) (BigCellRing2 t)
      (MvPolynomial.X (Sum.inl x))) =
      algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x) ⊗ₜ[ℤ] 1 := fun x => by
    dsimp only [invF]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
  have hinvR : ∀ x, invF (algebraMap (BigCellPoly2 t) (BigCellRing2 t)
      (MvPolynomial.X (Sum.inr x))) =
      1 ⊗ₜ[ℤ] algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x) := fun x => by
    dsimp only [invF]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (bigCellTorusProd2 t))
    apply MvPolynomial.algHom_ext
    rintro (x | x)
    · change toF (invF (algebraMap (BigCellPoly2 t) (BigCellRing2 t)
        (MvPolynomial.X (Sum.inl x)))) = _
      rw [hinvL]; change inL _ * inR 1 = _; rw [map_one, mul_one, hinL]; rfl
    · change toF (invF (algebraMap (BigCellPoly2 t) (BigCellRing2 t)
        (MvPolynomial.X (Sum.inr x)))) = _
      rw [hinvR]; change inL 1 * inR _ = _; rw [map_one, one_mul, hinR]; rfl
  · apply Algebra.TensorProduct.ext
    · apply IsLocalization.algHom_ext (Submonoid.powers (bigCellTorusProd t))
      apply MvPolynomial.algHom_ext; intro x
      change invF (inL (algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x)) * inR 1) = _
      rw [map_one, mul_one, hinL, hinvL]; rfl
    · apply IsLocalization.algHom_ext (Submonoid.powers (bigCellTorusProd t))
      apply MvPolynomial.algHom_ext; intro x
      change invF (inL 1 * inR (algebraMap (BigCellPoly t) (BigCellRing t) (MvPolynomial.X x))) = _
      rw [map_one, one_mul, hinR, hinvR]; rfl

/-- The kernel of the big-cell coordinate homomorphism equals the defining Hopf ideal
`kostantToralDefiningIdeal` of `D.groupScheme`. -/
theorem ker_bigCellCoordMap_eq_kostantToralDefiningIdeal (D : t.ChevalleyDatum ht) :
    RingHom.ker (bigCellCoordMap D).toRingHom =
      (kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
        D.lattice D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
        D.basis D.coordinateWeight).toIdeal := by
  let _ : IsDomain (BigCellRing t) := isDomain_bigCellRing t
  let _ : CharZero (BigCellRing t) := charZero_bigCellRing t
  let _ : IsDomain (BigCellRing2 t) := isDomain_bigCellRing2 t
  let instAlgH : Algebra ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) := inferInstance
  let _ : @IsScalarTower ℤ ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) _
      instAlgH.toSMul instAlgH.toSMul :=
    @IsScalarTower.mk ℤ ℤ _ _ instAlgH.toSMul instAlgH.toSMul fun r s a =>
      (instAlgH.smul_def' (r * s) a).trans <| by
        rw [map_mul, mul_assoc, ← instAlgH.smul_def', ← instAlgH.smul_def']
  let _ : IsScalarTower ℤ ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
    ⟨fun r s a => by simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul, mul_assoc]⟩
  let I_def := kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight
  let K_ker : Ideal (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
    RingHom.ker (bigCellCoordMap D).toRingHom
  have hle_ker : I_def.toIdeal ≤ K_ker := by
    intro x hx
    rw [RingHom.mem_ker]
    change ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
      (bigCellUniversalPoint D).1).ofConv x = 0
    exact (D.mem_points_iff (BigCellRing t) (bigCellUniversalPoint D).1).mp
      (bigCellUniversalPoint D).2 x hx
  have hu_elem : bigCellUniversalPoint D ∈ elementaryPoints D (BigCellRing t) := by
    have hbc := bigCellParam_mem_bigCellSet D (BigCellRing t) (bigCellRootVar t)
      (bigCellTorusVar t)
    obtain ⟨v, hv, s, u, hu, heq⟩ := (mem_bigCellSet_iff D (BigCellRing t) _).mp hbc
    change bigCellParam D (BigCellRing t) (bigCellRootVar t) (bigCellTorusVar t) ∈ _
    rw [heq]
    exact mul_mem (mul_mem (negativePoints_le_elementaryPoints D _ hv)
      (torusPoints_mem_elementaryPoints D _ s))
      (borelSubgroup_le_elementaryPoints D _ (D.positivePoints_le_borelSubgroup _ hu))
  let J_hopf : HopfIdeal ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
    HopfIdeal.ofIdeal K_ker (by
      let K₂ := IntFractionRing (BigCellRing2 t)
      let ι₂ : BigCellRing t ⊗[ℤ] BigCellRing t →ₐ[ℤ] K₂ :=
        (IsScalarTower.toAlgHom ℤ (BigCellRing2 t) K₂).comp (bigCellRingTensorEquiv t).toAlgHom
      have hι₂_inj : Function.Injective ι₂ :=
        (IsFractionRing.injective (BigCellRing2 t) K₂).comp (bigCellRingTensorEquiv t).injective
      let fL : BigCellRing t →ₐ[ℤ] BigCellRing2 t :=
        (bigCellRingTensorEquiv t).toAlgHom.comp
          (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ))
      let fR : BigCellRing t →ₐ[ℤ] BigCellRing2 t :=
        (bigCellRingTensorEquiv t).toAlgHom.comp (Algebra.TensorProduct.includeRight (R := ℤ))
      let g12O : D.points (BigCellRing2 t) :=
        (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation (BigCellRing2 t))
          fL.toRingHom (bigCellUniversalPoint D) *
        (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation (BigCellRing2 t))
          fR.toRingHom (bigCellUniversalPoint D)
      let g12K : D.points K₂ :=
        (D.pointsPresentation (BigCellRing2 t)).map (D.pointsPresentation K₂)
          (algebraMap (BigCellRing2 t) K₂) g12O
      have hg12_elem : g12K ∈ elementaryPoints D K₂ :=
        map_elementaryPoints_le D _ ⟨g12O,
          mul_mem (map_elementaryPoints_le D _ ⟨_, hu_elem, rfl⟩)
            (map_elementaryPoints_le D _ ⟨_, hu_elem, rfl⟩), rfl⟩
      have hminors_mul : ∀ a, IsUnit (((g12K : Matrix.GeneralLinearGroup (Fin D.dim) K₂) :
          Matrix (Fin D.dim) (Fin D.dim) K₂).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det := by
        intro a
        refine isUnit_iff_ne_zero.mpr fun hdet0 => ?_
        have hdetO : (((g12O : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing2 t)) :
            Matrix (Fin D.dim) (Fin D.dim) (BigCellRing2 t)).toSquareBlockProp
              (fun j => weightBlockRank D j ≤ a)).det = 0 := by
          apply IsFractionRing.injective (BigCellRing2 t) K₂
          rw [map_zero, ← hdet0, RingHom.map_det]
          congr 1
          ext i j
          rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.toSquareBlockProp_def,
            Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.of_apply,
            GeneralLinear.IntegralPointsPresentation.coe_map]
          rfl
        let ev0 : BigCellRing2 t →ₐ[ℤ] ℤ :=
          (Algebra.TensorProduct.lift (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1)
            (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1)
            (fun _ _ => mul_comm _ _)).comp (bigCellRingTensorEquiv t).symm.toAlgHom
        have hevL : ev0.comp fL = evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1 := by
          ext x
          have h1 : ev0 (fL x) =
              Algebra.TensorProduct.lift (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1)
                (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1)
                (fun _ _ => mul_comm _ _) (x ⊗ₜ[ℤ] 1) := by
            simp only [ev0, fL, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
              AlgEquiv.symm_apply_apply, Algebra.TensorProduct.includeLeft_apply]
          change ev0 (fL x) = _
          rw [h1]
          change evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1 x *
            evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1 1 = _
          rw [map_one, mul_one]
        have hevR : ev0.comp fR = evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1 := by
          ext x
          have h1 : ev0 (fR x) =
              Algebra.TensorProduct.lift (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1)
                (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1)
                (fun _ _ => mul_comm _ _) (1 ⊗ₜ[ℤ] x) := by
            simp only [ev0, fR, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
              AlgEquiv.symm_apply_apply, Algebra.TensorProduct.includeRight_apply]
          change ev0 (fR x) = _
          rw [h1]
          change evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1 1 *
            evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1 x = _
          rw [map_one, one_mul]
        have hmap1 : (D.pointsPresentation (BigCellRing2 t)).map (D.pointsPresentation ℤ)
            ev0.toRingHom g12O = 1 := by
          simp only [g12O, map_mul]
          have hL := (DFunLike.congr_fun
            (GeneralLinear.IntegralPointsPresentation.map_comp
              (D.pointsPresentation (BigCellRing t)) (D.pointsPresentation (BigCellRing2 t))
              (D.pointsPresentation ℤ) fL.toRingHom ev0.toRingHom)
            (bigCellUniversalPoint D)).symm
          have hR := (DFunLike.congr_fun
            (GeneralLinear.IntegralPointsPresentation.map_comp
              (D.pointsPresentation (BigCellRing t)) (D.pointsPresentation (BigCellRing2 t))
              (D.pointsPresentation ℤ) fR.toRingHom ev0.toRingHom)
            (bigCellUniversalPoint D)).symm
          simp only [MonoidHom.comp_apply] at hL hR
          have h1 : ev0.toRingHom.comp fL.toRingHom =
              (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1).toRingHom :=
            congrArg AlgHom.toRingHom hevL
          have h2 : ev0.toRingHom.comp fR.toRingHom =
              (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1).toRingHom :=
            congrArg AlgHom.toRingHom hevR
          rw [hL, hR, h1, h2, map_evalBigCellRing_universalPoint, bigCellParam_zero_one, mul_one]
        have hev1 : ev0 (((g12O : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing2 t)) :
            Matrix (Fin D.dim) (Fin D.dim) (BigCellRing2 t)).toSquareBlockProp
              (fun j => weightBlockRank D j ≤ a)).det = 1 := by
          rw [AlgHom.map_det]
          have hblock : (((g12O : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing2 t)) :
              Matrix (Fin D.dim) (Fin D.dim) (BigCellRing2 t)).toSquareBlockProp
                (fun j => weightBlockRank D j ≤ a)).map ev0 = 1 := by
            ext i j
            have hentry := congrArg (fun x : D.points ℤ =>
              ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
                Matrix (Fin D.dim) (Fin D.dim) ℤ) i.1 j.1) hmap1
            rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hentry
            simp only [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply]
            rw [show ev0 (((g12O : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing2 t)) :
                Matrix (Fin D.dim) (Fin D.dim) (BigCellRing2 t)) i.1 j.1) =
              ((1 : D.points ℤ).1 : Matrix (Fin D.dim) (Fin D.dim) ℤ) i.1 j.1 from hentry]
            simp [Matrix.one_apply, Subtype.ext_iff]
          rw [AlgHom.mapMatrix_apply, hblock, Matrix.det_one]
        rw [hdetO, map_zero] at hev1
        exact zero_ne_one hev1
      have hg12_bc : g12K ∈ bigCellSet D K₂ :=
        (mem_bigCellSet_iff_isUnit_leading_weight_minors D K₂ hg12_elem).mpr hminors_mul
      obtain ⟨u'', s'', hu''s''⟩ := (mem_bigCellSet_iff_exists_bigCellParam D K₂ g12K).mp hg12_bc
      have hcomp_comul :
          (evalBigCellRing (t := t) u'' s'').comp (bigCellCoordMap D) =
            (ι₂.comp (Algebra.TensorProduct.map (bigCellCoordMap D) (bigCellCoordMap D))).comp
              (Bialgebra.comulAlgHom ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)) := by
        apply GeneralLinear.coordinateHopfAlgebra_algHom_ext ℤ D.dim
        intro r s
        rw [evalBigCellRing_comp_bigCellCoordMap, hu''s'', GeneralLinear.pointsMulEquiv_symm_apply,
          GeneralLinear.generalLinearToPoint_apply]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
          GeneralLinear.coordinateHopfAlgebra_comul_X, map_sum, map_sum]
        simp only [g12K, g12O, map_mul, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Algebra.TensorProduct.map_tmul, ι₂, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          IsScalarTower.coe_toAlgHom', bigCellCoordMap, GeneralLinear.pointsMulEquiv_symm_apply,
          GeneralLinear.generalLinearToPoint_apply, fL, fR]
        rw [show ∀ a b : BigCellRing t, a ⊗ₜ[ℤ] b = (a ⊗ₜ[ℤ] 1) * (1 ⊗ₜ[ℤ] b) from
          fun a b => by simp, map_mul, map_mul,
          GeneralLinear.IntegralPointsPresentation.coe_map,
          GeneralLinear.IntegralPointsPresentation.coe_map,
          GeneralLinear.IntegralPointsPresentation.coe_map,
          GeneralLinear.IntegralPointsPresentation.coe_map]
        rfl
      intro x hx
      have hx0 : bigCellCoordMap D x = 0 := RingHom.mem_ker.mp hx
      have htensor0 : Algebra.TensorProduct.map (bigCellCoordMap D) (bigCellCoordMap D)
          (Bialgebra.comulAlgHom ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) x) = 0 := by
        apply hι₂_inj
        rw [map_zero]
        have hval := congrArg (fun f => f x) hcomp_comul.symm
        simp only [AlgHom.comp_apply] at hval
        rw [hval, hx0, map_zero]
      let Q := GeneralLinear.coordinateHopfAlgebra ℤ D.dim ⧸ K_ker
      let _ : Module ℤ Q := Algebra.toModule
      let q : GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] Q := Ideal.Quotient.mkₐ ℤ K_ker
      let j : Q →ₐ[ℤ] BigCellRing t :=
        Ideal.Quotient.liftₐ K_ker (bigCellCoordMap D) fun a ha => RingHom.mem_ker.mp ha
      have hj_inj : Function.Injective j := by
        intro a b hab
        obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective b
        apply Ideal.Quotient.eq.mpr
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        exact hab
      have htf_O : Module.IsTorsionFree ℤ (BigCellRing t) :=
        Module.IsTorsionFree.of_smul_eq_zero fun a x hax => by
          rw [zsmul_eq_mul] at hax
          exact (mul_eq_zero.mp hax).imp_left Int.cast_eq_zero.mp
      have htf_Q : Module.IsTorsionFree ℤ Q :=
        Module.IsTorsionFree.of_smul_eq_zero fun a x hax => by
          have h0 : algebraMap ℤ (BigCellRing t) a * j x = 0 :=
            ((Algebra.smul_def a (j x)).symm.trans (j.toLinearMap.map_smul a x).symm).trans
              ((congrArg j.toLinearMap hax).trans (map_zero j.toLinearMap))
          rw [eq_intCast] at h0
          exact (mul_eq_zero.mp h0).imp Int.cast_eq_zero.mp fun hx0 =>
            hj_inj (hx0.trans (map_zero j).symm)
      have hflat_O : Module.Flat ℤ (BigCellRing t) := by
        rw [IsDedekindDomain.flat_iff_torsion_eq_bot,
          ← Submodule.isTorsionFree_iff_torsion_eq_bot]
        exact htf_O
      have hflat_Q : Module.Flat ℤ Q := by
        rw [IsDedekindDomain.flat_iff_torsion_eq_bot,
          ← Submodule.isTorsionFree_iff_torsion_eq_bot]
        exact htf_Q
      have hjj_inj : Function.Injective (Algebra.TensorProduct.map j j) := by
        change Function.Injective (TensorProduct.map j.toLinearMap j.toLinearMap)
        rw [← LinearMap.lTensor_comp_rTensor]
        exact ((Module.Flat.iff_lTensor_preserves_injective_linearMap
            (R := ℤ) (M := BigCellRing t)).mp hflat_O j.toLinearMap hj_inj).comp
          ((Module.Flat.iff_rTensor_preserves_injective_linearMap
            (R := ℤ) (M := Q)).mp hflat_Q j.toLinearMap hj_inj)
      have hfac : Algebra.TensorProduct.map (bigCellCoordMap D) (bigCellCoordMap D) =
          (Algebra.TensorProduct.map j j).comp (Algebra.TensorProduct.map q q) := by
        rw [← Algebra.TensorProduct.map_comp]
        rfl
      have hqq0 : Algebra.TensorProduct.map q q
          (Bialgebra.comulAlgHom ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) x) = 0 := by
        apply hjj_inj
        rw [map_zero, ← AlgHom.comp_apply, ← hfac, htensor0]
      have hker_qq := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
        (Ideal.Quotient.mkₐ_surjective ℤ K_ker) (Ideal.Quotient.mkₐ_surjective ℤ K_ker)
      have hmem_ker :
          Bialgebra.comulAlgHom ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) x ∈
            RingHom.ker (Algebra.TensorProduct.map q q) := hqq0
      rw [hker_qq] at hmem_ker
      have hker_q : RingHom.ker q = K_ker := by
        ext y
        rw [RingHom.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem
      rw [hker_q] at hmem_ker
      exact hmem_ker)
    (by
      intro x hx
      have hx0 : bigCellCoordMap D x = 0 := RingHom.mem_ker.mp hx
      have hev : (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1).comp (bigCellCoordMap D) =
          Bialgebra.counitAlgHom ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) := by
        apply GeneralLinear.coordinateHopfAlgebra_algHom_ext ℤ D.dim
        intro r s
        rw [evalBigCellRing_comp_bigCellCoordMap, bigCellParam_zero_one]
        simp
      have h0 : ((evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1).comp
          (bigCellCoordMap D)) x = 0 := by
        rw [AlgHom.comp_apply, hx0, map_zero]
      rw [hev] at h0
      exact h0)
    (by
      let K_Ω := IntFractionRing (BigCellRing t)
      let ι : BigCellRing t →ₐ[ℤ] K_Ω := IsScalarTower.toAlgHom ℤ (BigCellRing t) K_Ω
      have hι_inj : Function.Injective ι := IsFractionRing.injective (BigCellRing t) K_Ω
      let gK : D.points K_Ω :=
        (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation K_Ω) ι.toRingHom
          (bigCellUniversalPoint D)
      have hgK_elem : gK⁻¹ ∈ elementaryPoints D K_Ω :=
        inv_mem (map_elementaryPoints_le D ι.toRingHom ⟨bigCellUniversalPoint D, hu_elem, rfl⟩)
      have hminors_inv : ∀ a, IsUnit (((gK⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) K_Ω) :
          Matrix (Fin D.dim) (Fin D.dim) K_Ω).toSquareBlockProp
            (fun j => weightBlockRank D j ≤ a)).det := by
        intro a
        refine isUnit_iff_ne_zero.mpr fun hdet0 => ?_
        have hdetO : ((((bigCellUniversalPoint D)⁻¹ :
            Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
            Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)).toSquareBlockProp
              (fun j => weightBlockRank D j ≤ a)).det = 0 := by
          apply hι_inj
          rw [map_zero, ← hdet0, AlgHom.map_det]
          have hmap_inv : (gK⁻¹ : D.points K_Ω) =
              (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation K_Ω) ι.toRingHom
                (bigCellUniversalPoint D)⁻¹ := (map_inv _ _).symm
          congr 1
          ext i j
          have hentry := congrArg (fun x : D.points K_Ω =>
            ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) K_Ω) :
              Matrix (Fin D.dim) (Fin D.dim) K_Ω) i.1 j.1) hmap_inv
          rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hentry
          simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.toSquareBlockProp_def,
            Matrix.of_apply]
          exact hentry.symm
        have hev1 : evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1
            ((((bigCellUniversalPoint D)⁻¹ :
              Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
              Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)).toSquareBlockProp
                (fun j => weightBlockRank D j ≤ a)).det = 1 := by
          rw [AlgHom.map_det]
          have hmap1 : (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation ℤ)
              (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1).toRingHom
              (bigCellUniversalPoint D)⁻¹ = 1 := by
            rw [map_inv, map_evalBigCellRing_universalPoint, bigCellParam_zero_one, inv_one]
          have hblock : ((((bigCellUniversalPoint D)⁻¹ :
              Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
              Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)).toSquareBlockProp
                (fun j => weightBlockRank D j ≤ a)).map
              (evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1) = 1 := by
            ext i j
            have hentry := congrArg (fun x : D.points ℤ =>
              ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
                Matrix (Fin D.dim) (Fin D.dim) ℤ) i.1 j.1) hmap1
            rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hentry
            simp only [Matrix.map_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply]
            rw [show evalBigCellRing (t := t) (0 : Fin t.numRoots → ℤ) 1
                ((((bigCellUniversalPoint D)⁻¹ :
                  Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t)) :
                  Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t)) i.1 j.1) =
              ((1 : D.points ℤ).1 : Matrix (Fin D.dim) (Fin D.dim) ℤ) i.1 j.1 from hentry]
            simp [Matrix.one_apply, Subtype.ext_iff]
          rw [AlgHom.mapMatrix_apply, hblock, Matrix.det_one]
        rw [hdetO, map_zero] at hev1
        exact zero_ne_one hev1
      have hgK_bc : gK⁻¹ ∈ bigCellSet D K_Ω :=
        (mem_bigCellSet_iff_isUnit_leading_weight_minors D K_Ω hgK_elem).mpr hminors_inv
      obtain ⟨u', s', hu's'⟩ := (mem_bigCellSet_iff_exists_bigCellParam D K_Ω gK⁻¹).mp hgK_bc
      have hcomp_antipode :
          (evalBigCellRing (t := t) u' s').comp (bigCellCoordMap D) =
            (ι.comp (bigCellCoordMap D)).comp
              (HopfAlgebra.antipodeAlgHom (R := ℤ)
                (A := GeneralLinear.coordinateHopfAlgebra ℤ D.dim)) := by
        apply GeneralLinear.coordinateHopfAlgebra_algHom_ext ℤ D.dim
        intro r s
        rw [evalBigCellRing_comp_bigCellCoordMap, hu's', GeneralLinear.pointsMulEquiv_symm_apply,
          GeneralLinear.generalLinearToPoint_apply]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, HopfAlgebra.antipodeAlgHom_apply]
        have h1 := GeneralLinear.coe_inv_pointsMulEquiv_apply (R := ℤ) (n := D.dim)
          ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm (bigCellUniversalPoint D).1) r s
        rw [MulEquiv.apply_symm_apply] at h1
        change _ = ι (((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
          (bigCellUniversalPoint D).1).ofConv _)
        rw [← h1]
        have hmap_inv : (gK⁻¹ : D.points K_Ω) =
            (D.pointsPresentation (BigCellRing t)).map (D.pointsPresentation K_Ω) ι.toRingHom
              (bigCellUniversalPoint D)⁻¹ := (map_inv _ _).symm
        have hentry := congrArg (fun x : D.points K_Ω =>
          ((x.1 : Matrix.GeneralLinearGroup (Fin D.dim) K_Ω) :
            Matrix (Fin D.dim) (Fin D.dim) K_Ω) r s) hmap_inv
        rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hentry
        exact hentry
      intro x hx
      have hx0 : bigCellCoordMap D x = 0 := RingHom.mem_ker.mp hx
      rw [RingHom.mem_ker]
      apply hι_inj
      rw [map_zero]
      have hval := congrArg (fun f => f x) hcomp_antipode.symm
      simp only [AlgHom.comp_apply, HopfAlgebra.antipodeAlgHom_apply] at hval
      change ι (bigCellCoordMap D (HopfAlgebra.antipode ℤ x)) = 0
      rw [hval, hx0, map_zero])
  have hJ_le : J_hopf ≤ I_def := by
    rw [le_kostantToralDefiningIdeal_iff]
    refine ⟨fun i => ?_, ?_⟩
    · intro x hx
      have hx0 : bigCellCoordMap D x = 0 := RingHom.mem_ker.mp hx
      rw [RingHom.mem_ker]
      let H_a : Type := AdditiveGroup.coordinateHopfAlgebra ℤ
      let q_id : WithConv (@AlgHom ℤ H_a H_a _ _ _ _ (Ring.toIntAlgebra H_a)) :=
        toConv (RingHom.toIntAlgHom (RingHom.id H_a))
      let x_a : H_a :=
        (@AdditiveGroup.gaPointsMulEquiv ℤ _ H_a _ (Ring.toIntAlgebra H_a) q_id).toAdd
      let γ_i : Fin t.numRoots := match i with
        | .inl j => t.simpleIndex ht j
        | .inr j => (t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht j) (t.simpleIndex ht j)
      classical
      let u_i : Fin t.numRoots → H_a := fun γ => if γ = γ_i then x_a else 0
      have hfactor :
          (evalBigCellRing (t := t) u_i 1).comp (bigCellCoordMap D) =
            (kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
              D.representation D.lattice D.representation_mem_lattice i
              (D.isNilpotent_representation_rootGenerator i) D.basis).hom.toAlgHom := by
        rw [evalBigCellRing_comp_bigCellCoordMap]
        have hbc_eq : bigCellParam D H_a u_i 1 = D.rootSubgroupPoints γ_i H_a (ofAdd x_a) := by
          have hprod_single : ∀ (l : List (Fin t.numRoots)), l.Nodup →
              (l.map fun γ => D.rootSubgroupPoints γ H_a (ofAdd (u_i γ))).prod =
                if γ_i ∈ l then D.rootSubgroupPoints γ_i H_a (ofAdd x_a) else 1 := fun l => by
            induction l with
            | nil => simp
            | cons a l' ih =>
              intro hnd
              obtain ⟨hanot, hl'nd⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, List.prod_cons, ih hl'nd]
              by_cases ha : a = γ_i
              · subst ha
                simp [u_i, hanot]
              · have hne : γ_i ≠ a := Ne.symm ha
                simp [u_i, ha, hne]
          rw [bigCellParam, map_one, mul_one,
            hprod_single _ (negRootOrderedList_nodup t ht),
            hprod_single _ (posRootOrderedList_nodup t ht)]
          cases i with
          | inl j =>
            have hpos : γ_i ∈ posRootOrderedList t ht :=
              (mem_posRootOrderedList t ht _).mpr
                ((mem_posRoots _ _ _).mpr
                  (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support j)))
            have hnotneg : γ_i ∉ negRootOrderedList t ht := fun h =>
              (not_mem_posRoots_iff_mem_negRoots _ _ _).mpr ((mem_negRootOrderedList t ht _).mp h)
                ((mem_posRootOrderedList t ht _).mp hpos)
            simp [hpos, hnotneg]
          | inr j =>
            have hneg_root : γ_i ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
              rw [show γ_i = (t.rationalRootSystem ht).reflectionPerm (t.simpleIndex ht j)
                (t.simpleIndex ht j) from
                  congrArg (fun e => e (t.simpleIndex ht j))
                    (congrFun (reflectionPerm_rationalRootSystem t ht).symm (t.simpleIndex ht j)),
                ← not_mem_posRoots_iff_mem_negRoots,
                reflectionPerm_self_mem_posRoots_iff_mem_negRoots,
                ← not_mem_posRoots_iff_mem_negRoots, not_not]
              exact (mem_posRoots _ _ _).mpr
                (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support j))
            have hneg : γ_i ∈ negRootOrderedList t ht :=
              (mem_negRootOrderedList t ht _).mpr hneg_root
            have hnotpos : γ_i ∉ posRootOrderedList t ht := fun h =>
              (not_mem_posRoots_iff_mem_negRoots _ _ _).mpr hneg_root
                ((mem_posRootOrderedList t ht _).mp h)
            simp [hneg, hnotpos]
        have hxa : (@AdditiveGroup.gaPointsMulEquiv ℤ _ H_a _
            (Ring.toIntAlgebra H_a)).symm (ofAdd x_a) = q_id := by
          dsimp only [x_a]
          rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]
        have hpt := pointsMulEquiv_kostantRootSubgroupCoordinateMap
          (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
          D.representation_mem_lattice i (D.isNilpotent_representation_rootGenerator i)
          D.basis H_a q_id
        have hmat : (bigCellParam D H_a u_i 1).1 =
            GeneralLinear.pointsMulEquiv (R := ℤ) D.dim
              (toConv (kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator
                (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice i
                (D.isNilpotent_representation_rootGenerator i) D.basis).hom.toAlgHom) := by
          rw [hbc_eq]
          apply Units.ext; ext r s
          have h1 : ((D.rootSubgroupPoints γ_i H_a (ofAdd x_a) :
              Matrix.GeneralLinearGroup (Fin D.dim) H_a) : Matrix _ _ H_a) r s =
              ((kostantRootSubgroupMatrix (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
                D.representation D.lattice D.representation_mem_lattice i
                (D.isNilpotent_representation_rootGenerator i) D.basis q_id :
                Matrix.GeneralLinearGroup (Fin D.dim) H_a) : Matrix _ _ H_a) r s := by
            cases i with
            | inl j => rw [D.coe_rootSubgroupPoints_simpleIndex j H_a, hxa]
            | inr j => rw [D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex j H_a, hxa]
          rw [h1, ← hpt, GeneralLinear.pointsMulEquiv_apply,
            GeneralLinear.pointToGeneralLinear_apply, GeneralLinear.pointToGeneralLinear_apply]
          rfl
        rw [hmat, MulEquiv.symm_apply_apply, WithConv.ofConv_toConv]
      have h0 : ((evalBigCellRing (t := t) u_i 1).comp (bigCellCoordMap D)) x = 0 := by
        rw [AlgHom.comp_apply, hx0, map_zero]
      rw [hfactor] at h0
      exact h0
    · intro x hx
      have hx0 : bigCellCoordMap D x = 0 := RingHom.mem_ker.mp hx
      rw [RingHom.mem_ker]
      let H_T : Type := MonoidAlgebra ℤ (SplitTorus.characterGroup (Fin t.rank))
      let p_id : WithConv (H_T →ₐ[ℤ] H_T) := toConv (AlgHom.id ℤ H_T)
      let s_id : Fin t.rank → H_Tˣ := SplitTorus.pointsMulEquiv p_id
      have hfactor :
          (evalBigCellRing (t := t) (0 : Fin t.numRoots → H_T) s_id).comp (bigCellCoordMap D) =
            (GeneralLinear.weightTorusCoordinateMap (R := ℤ) D.coordinateWeight).hom.toAlgHom := by
        rw [evalBigCellRing_comp_bigCellCoordMap]
        have hbc_eq : bigCellParam D H_T 0 s_id = D.torusPoints H_T s_id := by
          simp [bigCellParam]
        have hpt := GeneralLinear.pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap
          (R := ℤ) D.coordinateWeight (CommAlgCat.of ℤ H_T) p_id
        have hmat : (bigCellParam D H_T 0 s_id).1 =
            GeneralLinear.pointsMulEquiv (R := ℤ) D.dim
              (toConv (GeneralLinear.weightTorusCoordinateMap (R := ℤ)
                D.coordinateWeight).hom.toAlgHom) := by
          rw [hbc_eq, D.coe_torusPoints]
          have hq : (CommHopfAlgCat.Hom.mapPointsFunctor
              (GeneralLinear.weightTorusCoordinateMap (R := ℤ) D.coordinateWeight)).app
              (CommAlgCat.of ℤ H_T) p_id =
              toConv (GeneralLinear.weightTorusCoordinateMap (R := ℤ)
                D.coordinateWeight).hom.toAlgHom := by
            rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, WithConv.ofConv_toConv,
              AlgHom.id_comp]
          rw [← hq, hpt]
          apply Units.ext; ext a b; simp [s_id]
        rw [hmat, MulEquiv.symm_apply_apply, WithConv.ofConv_toConv]
      have h0 : ((evalBigCellRing (t := t) (0 : Fin t.numRoots → H_T) s_id).comp
          (bigCellCoordMap D)) x = 0 := by
        rw [AlgHom.comp_apply, hx0, map_zero]
      rw [hfactor] at h0
      exact h0
  exact le_antisymm hJ_le hle_ker

end BigCellParametrization

end AlgebraicGeometry.Parahoric
