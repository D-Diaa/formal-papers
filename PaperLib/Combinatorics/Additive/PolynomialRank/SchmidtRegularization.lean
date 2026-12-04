/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.SchmidtRank
public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import PaperLib.Combinatorics.PolynomialRank.Basic
public import PaperLib.Combinatorics.Additive.PolynomialRank.AnalyticBias

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial Slice Rank, Schmidt Rank, and High-Rank Regularization

This module develops polynomial slice rank for homogeneous multivariate polynomials, proves exact
comparisons with Schmidt rank (strength), Kazhdan–Ziegler symmetric-tensor slice rank, and
Green–Tao polynomial rank, and establishes constructive polynomial regularization into a
bounded-size tuple of high Schmidt rank (and, under a bias-to-rank bound, arbitrarily small
equidistribution failure), all proved unconditionally under standard Lean axioms:

1. **Polynomial slice rank (`IsPolySlice`, `HasPolySliceRankLe`, `polySliceRank`)**:
   minimal representation as a sum of products `L * Q` with `L` homogeneous of degree `1` and `Q`
   homogeneous of degree `d - 1`, together with attainment, subadditivity, and scalar invariance.
2. **Rank comparison theorems**:
   `schmidtRank_le_polySliceRank` and equality `schmidtRank_eq_polySliceRank_of_le_three` for
   `d ∈ {2, 3}`; Kazhdan–Ziegler tensor slice-rank bounds
   `polySliceRank_le_sliceRank_polyToTensor` and `sliceRank_polyToTensor_le_mul_polySliceRank`;
   and Green–Tao rank comparison `schmidtRank_homogeneousComponent_le_polyRank` and
   `polyRank_le_schmidtRank_homogeneousComponent_add_one`.
3. **Constructive polynomial regularization**:
   `IsSchmidtRegularTuple`, the field-independent constructive regularization theorem
   `exists_schmidtRegular_tuple` producing a bounded-size tuple of nonconstant homogeneous
   polynomials of high Schmidt rank, and `exists_equidist_regular_tuple_of_biasRank` giving
   arbitrarily small residual equidistribution failure `|tupleFiberProb Q v - q ^ (-M)| ≤ η`
   conditional on `HighBiasSchmidtHyp`.

## Main definitions

* `PaperLib.Combinatorics.PolynomialRank.IsPolySlice`,
  `PaperLib.Combinatorics.PolynomialRank.HasPolySliceRankLe`,
  `PaperLib.Combinatorics.PolynomialRank.polySliceRank`: degree-`d` polynomial slice rank.
* `PaperLib.Combinatorics.PolynomialRank.IsSchmidtRegularTuple`: Schmidt-rank regularity predicate
  for a finite tuple of homogeneous polynomials.
* `PaperLib.Combinatorics.PolynomialRank.HighBiasSchmidtHyp`: high-bias Schmidt rank hypothesis
  over a finite field `F`.

## Main results

* `PaperLib.Combinatorics.PolynomialRank.schmidtRank_le_polySliceRank`,
  `PaperLib.Combinatorics.PolynomialRank.schmidtRank_eq_polySliceRank_of_le_three`,
  `PaperLib.Combinatorics.PolynomialRank.polySliceRank_le_sliceRank_polyToTensor`,
  `PaperLib.Combinatorics.PolynomialRank.sliceRank_polyToTensor_le_mul_polySliceRank`.
* `PaperLib.Combinatorics.PolynomialRank.schmidtRank_homogeneousComponent_le_polyRank`,
  `PaperLib.Combinatorics.PolynomialRank.polyRank_le_schmidtRank_of_isHomogeneous`,
  `PaperLib.Combinatorics.PolynomialRank.polyRank_le_schmidtRank_homogeneousComponent_add_one`.
* `PaperLib.Combinatorics.PolynomialRank.exists_schmidtRegular_tuple`,
  `PaperLib.Combinatorics.PolynomialRank.exists_equidist_regular_tuple_of_biasRank`.

## References

* W. M. Schmidt, *The density of integer points on homogeneous varieties*, Acta Math. 154 (1985),
  243–296, doi:10.1007/bf02392473.
* D. Kazhdan and T. Ziegler, *Properties of High Rank Subvarieties of Affine Spaces*, Geom. Funct.
  Anal. 30 (2020), 1063–1096, doi:10.1007/s00039-020-00542-4.
* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contrib. Discrete Math. 4(2) (2009), 1–36, doi:10.11575/cdm.v4i2.62086.
-/

public section

open MvPolynomial Finset PaperLib.MvPolynomial
open scoped BigOperators

namespace PaperLib.Combinatorics.PolynomialRank

/-! ### 1. Polynomial Slice Rank of Homogeneous Polynomials -/

section PolySliceRank

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `P : MvPolynomial σ R` is a *degree-`d` polynomial slice*
(`IsPolySlice d P`) if it factors as `L * Q` where `L` is homogeneous of degree `1` and `Q` is
homogeneous of degree `d - 1`. -/
@[expose]
def IsPolySlice (d : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∃ (L Q : MvPolynomial σ R), L.IsHomogeneous 1 ∧ Q.IsHomogeneous (d - 1) ∧ P = L * Q

/-- Definitional unfolding of `IsPolySlice`. -/
theorem isPolySlice_def (d : ℕ) (P : MvPolynomial σ R) :
    IsPolySlice d P =
      (∃ (L Q : MvPolynomial σ R), L.IsHomogeneous 1 ∧ Q.IsHomogeneous (d - 1) ∧ P = L * Q) := rfl

/-- Characterization of `IsPolySlice`. -/
@[grind =]
theorem isPolySlice_iff {d : ℕ} {P : MvPolynomial σ R} :
    IsPolySlice d P ↔
      ∃ (L Q : MvPolynomial σ R), L.IsHomogeneous 1 ∧ Q.IsHomogeneous (d - 1) ∧ P = L * Q :=
  Iff.rfl

/-- Every degree-`d` polynomial slice (`1 ≤ d`) is homogeneous of degree `d`. -/
theorem IsPolySlice.isHomogeneous {d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial σ R}
    (h : IsPolySlice d P) : P.IsHomogeneous d := by
  rcases h with ⟨L, Q, hL, hQ, rfl⟩
  simpa [Nat.add_sub_cancel' hd] using hL.mul hQ

/-- Scalar multiplication preserves `IsPolySlice`. -/
theorem IsPolySlice.smul {d : ℕ} {P : MvPolynomial σ R} (h : IsPolySlice d P) (c : R) :
    IsPolySlice d (c • P) := by
  rcases h with ⟨L, Q, hL, hQ, rfl⟩
  refine ⟨c • L, Q, ?_, hQ, (smul_mul_assoc c L Q).symm⟩
  rw [smul_eq_C_mul]
  exact hL.C_mul c

/-- Every degree-`d` polynomial slice (`2 ≤ d`) has Schmidt rank one. -/
theorem IsPolySlice.isSchmidtRankOne {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R}
    (h : IsPolySlice d P) : IsSchmidtRankOne d P := by
  rcases h with ⟨L, Q, hL, hQ, rfl⟩
  exact isSchmidtRankOne_iff.mpr ⟨1, L, Q, le_rfl, by omega, hL, hQ, rfl⟩

/-- A polynomial `P` has *polynomial slice rank at most `k`* in degree `d` if it is a sum of
`m ≤ k` degree-`d` polynomial slices. -/
@[expose]
def HasPolySliceRankLe (d : ℕ) (P : MvPolynomial σ R) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → MvPolynomial σ R),
    m ≤ k ∧ (∀ i, IsPolySlice d (S i)) ∧ P = ∑ i, S i

/-- Definitional unfolding of `HasPolySliceRankLe`. -/
theorem hasPolySliceRankLe_def (d : ℕ) (P : MvPolynomial σ R) (k : ℕ) :
    HasPolySliceRankLe d P k =
      (∃ (m : ℕ) (S : Fin m → MvPolynomial σ R),
        m ≤ k ∧ (∀ i, IsPolySlice d (S i)) ∧ P = ∑ i, S i) := rfl

/-- A polynomial has polynomial slice rank at most `0` if and only if it is `0`. -/
@[simp]
theorem hasPolySliceRankLe_zero_iff {d : ℕ} {P : MvPolynomial σ R} :
    HasPolySliceRankLe d P 0 ↔ P = 0 := by
  constructor
  · rintro ⟨m, S, hm, _, rfl⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; simp
  · rintro rfl
    exact ⟨0, Fin.elim0, le_rfl, fun i ↦ i.elim0, by simp⟩

/-- Monotonicity of `HasPolySliceRankLe` in the rank bound. -/
theorem HasPolySliceRankLe.mono {d : ℕ} {P : MvPolynomial σ R} {k₁ k₂ : ℕ}
    (h : HasPolySliceRankLe d P k₁) (hle : k₁ ≤ k₂) : HasPolySliceRankLe d P k₂ := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  exact ⟨m, S, hm.trans hle, hS, rfl⟩

/-- Every degree-`d` polynomial slice has polynomial slice rank at most `1`. -/
theorem IsPolySlice.hasPolySliceRankLe_one {d : ℕ} {P : MvPolynomial σ R}
    (h : IsPolySlice d P) : HasPolySliceRankLe d P 1 :=
  ⟨1, fun _ ↦ P, le_rfl, fun _ ↦ h, by simp⟩

/-- Subadditivity of `HasPolySliceRankLe` under addition. -/
theorem HasPolySliceRankLe.add {d k₁ k₂ : ℕ} {P₁ P₂ : MvPolynomial σ R}
    (h₁ : HasPolySliceRankLe d P₁ k₁) (h₂ : HasPolySliceRankLe d P₂ k₂) :
    HasPolySliceRankLe d (P₁ + P₂) (k₁ + k₂) := by
  rcases h₁ with ⟨m₁, S₁, hm₁, hS₁, rfl⟩
  rcases h₂ with ⟨m₂, S₂, hm₂, hS₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append S₁ S₂, Nat.add_le_add hm₁ hm₂, ?_, ?_⟩
  · intro i
    exact Fin.addCases (fun a ↦ by simpa using hS₁ a) (fun b ↦ by simpa using hS₂ b) i
  · rw [Fin.sum_univ_add]
    simp

/-- Scalar multiplication preserves `HasPolySliceRankLe`. -/
theorem HasPolySliceRankLe.smul {d k : ℕ} {P : MvPolynomial σ R}
    (h : HasPolySliceRankLe d P k) (c : R) : HasPolySliceRankLe d (c • P) k := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  exact ⟨m, fun i ↦ c • S i, hm, fun i ↦ (hS i).smul c, Finset.smul_sum⟩

/-- Every polynomial with `HasPolySliceRankLe d P k` (`2 ≤ d`) has `HasSchmidtRankLe d P k`. -/
theorem HasPolySliceRankLe.hasSchmidtRankLe {d k : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R}
    (h : HasPolySliceRankLe d P k) : HasSchmidtRankLe d P k := by
  rcases h with ⟨m, S, hm, hS, rfl⟩
  rw [hasSchmidtRankLe_def]
  exact ⟨m, S, hm, fun i ↦ (hS i).isSchmidtRankOne hd, rfl⟩

/-- The *polynomial slice rank* of `P : MvPolynomial σ R` in degree `d` is the infimum of all
`k : ℕ` such that `HasPolySliceRankLe d P k`. -/
@[expose]
noncomputable def polySliceRank (d : ℕ) (P : MvPolynomial σ R) : ℕ :=
  sInf {k : ℕ | HasPolySliceRankLe d P k}

/-- Definitional unfolding of `polySliceRank`. -/
theorem polySliceRank_def (d : ℕ) (P : MvPolynomial σ R) :
    polySliceRank d P = sInf {k : ℕ | HasPolySliceRankLe d P k} := rfl

/-- The polynomial slice rank of `0` is `0`. -/
@[simp]
theorem polySliceRank_zero (d : ℕ) : polySliceRank d (0 : MvPolynomial σ R) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasPolySliceRankLe_zero_iff.mpr rfl))

/-- Any witness to `HasPolySliceRankLe d P k` bounds `polySliceRank d P ≤ k`. -/
theorem HasPolySliceRankLe.polySliceRank_le {d k : ℕ} {P : MvPolynomial σ R}
    (h : HasPolySliceRankLe d P k) : polySliceRank d P ≤ k :=
  Nat.sInf_le h

private lemma isPolySlice_monomial {d : ℕ} (hd : 1 ≤ d) (α : σ →₀ ℕ) (hα : α.degree = d)
    (c : R) : IsPolySlice d (monomial α c) := by
  classical
  have hne : α ≠ 0 := fun h ↦ by rw [h, map_zero] at hα; omega
  obtain ⟨i, hi⟩ : ∃ i : σ, 1 ≤ α i := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    exact ⟨i, Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hi |>.bot_lt)⟩
  let β : σ →₀ ℕ := α - Finsupp.single i 1
  have hα_eq : α = Finsupp.single i 1 + β := by
    ext u
    simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hu
    · subst hu; omega
    · omega
  have hβ_deg : β.degree = d - 1 := by
    have hd_eq := congrArg Finsupp.degree hα_eq
    rw [hα, map_add, Finsupp.degree_single] at hd_eq
    omega
  refine ⟨C c * X i, monomial β 1, (isHomogeneous_X R i).C_mul c, ?_, ?_⟩
  · exact isHomogeneous_monomial (1 : R) hβ_deg
  · rw [mul_assoc, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one, ← hα_eq]

/-- Every homogeneous polynomial `P` of degree `d ≥ 1` admits a polynomial slice decomposition of
length at most `P.support.card`. -/
theorem hasPolySliceRankLe_card_support {d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : HasPolySliceRankLe d P P.support.card := by
  classical
  refine ⟨P.support.card, fun i ↦ monomial (P.support.equivFin.symm i).1
    (P.coeff (P.support.equivFin.symm i).1), le_rfl, ?_, ?_⟩
  · intro i
    have hmem := (P.support.equivFin.symm i).2
    have hdeg : (P.support.equivFin.symm i).1.degree = d := by
      have hw := hP (mem_support_iff.mp hmem)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact hw
    exact isPolySlice_monomial hd _ hdeg _
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach P.support fun m ↦ monomial m (P.coeff m)]
    exact (Equiv.sum_comp P.support.equivFin.symm
      (fun m : P.support ↦ monomial m.1 (P.coeff m.1))).symm

/-- Every homogeneous polynomial `P` of degree `d ≥ 1` has `polySliceRank d P ≤ P.support.card`. -/
theorem polySliceRank_le_card_support {d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : polySliceRank d P ≤ P.support.card :=
  (hasPolySliceRankLe_card_support hd hP).polySliceRank_le

/-- Every homogeneous polynomial of degree `d ≥ 1` admits a finite polynomial slice
decomposition. -/
theorem exists_hasPolySliceRankLe {d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : ∃ k, HasPolySliceRankLe d P k :=
  ⟨P.support.card, hasPolySliceRankLe_card_support hd hP⟩

/-- For a homogeneous polynomial of degree `d ≥ 1`,
`polySliceRank d P ≤ k ↔ HasPolySliceRankLe d P k`. -/
theorem polySliceRank_le_iff {d k : ℕ} (hd : 1 ≤ d) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) : polySliceRank d P ≤ k ↔ HasPolySliceRankLe d P k := by
  constructor
  · intro hk
    have hne : {m : ℕ | HasPolySliceRankLe d P m}.Nonempty := exists_hasPolySliceRankLe hd hP
    exact (Nat.sInf_mem hne).mono hk
  · exact HasPolySliceRankLe.polySliceRank_le

/-- For homogeneous polynomials of degree `d ≥ 1`, `polySliceRank d` is subadditive. -/
theorem polySliceRank_add_le {d : ℕ} (hd : 1 ≤ d) {P₁ P₂ : MvPolynomial σ R}
    (hP₁ : P₁.IsHomogeneous d) (hP₂ : P₂.IsHomogeneous d) :
    polySliceRank d (P₁ + P₂) ≤ polySliceRank d P₁ + polySliceRank d P₂ := by
  have h1 : HasPolySliceRankLe d P₁ (polySliceRank d P₁) := (polySliceRank_le_iff hd hP₁).mp le_rfl
  have h2 : HasPolySliceRankLe d P₂ (polySliceRank d P₂) := (polySliceRank_le_iff hd hP₂).mp le_rfl
  exact (h1.add h2).polySliceRank_le

/-- Over a field `K`, scaling by a nonzero scalar preserves `polySliceRank`. -/
theorem polySliceRank_smul_eq {K : Type*} [Field K] {d : ℕ} {c : K} (hc : c ≠ 0)
    (P : MvPolynomial σ K) : polySliceRank d (c • P) = polySliceRank d P := by
  have hset : {k : ℕ | HasPolySliceRankLe d (c • P) k} = {k : ℕ | HasPolySliceRankLe d P k} := by
    ext k
    exact ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩
  simp only [polySliceRank_def, hset]

end PolySliceRank

/-! ### 2. Comparisons with Schmidt Rank, Tensor Slice Rank, and Green–Tao Rank -/

section RankComparisons

/-- For every homogeneous polynomial of degree `d ≥ 2`, `schmidtRank d P ≤ polySliceRank d P`. -/
theorem schmidtRank_le_polySliceRank {σ R : Type*} [CommSemiring R] {d : ℕ} (hd : 2 ≤ d)
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    schmidtRank d P ≤ polySliceRank d P := by
  have h : HasPolySliceRankLe d P (polySliceRank d P) :=
    (polySliceRank_le_iff (by omega) hP).mp le_rfl
  exact (h.hasSchmidtRankLe hd).schmidtRank_le

/-- For `d = 2` or `d = 3`, `schmidtRank d P = polySliceRank d P`. -/
theorem schmidtRank_eq_polySliceRank_of_le_three {σ R : Type*} [CommSemiring R] {d : ℕ}
    (hd2 : 2 ≤ d) (hd3 : d ≤ 3) {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    schmidtRank d P = polySliceRank d P := by
  apply le_antisymm (schmidtRank_le_polySliceRank hd2 hP)
  have hsch := hasSchmidtRankLe_schmidtRank hd2 hP
  rw [hasSchmidtRankLe_def] at hsch
  rcases hsch with ⟨m, S, hm, hS, rfl⟩
  have hps : ∀ i : Fin m, IsPolySlice d (S i) := fun i ↦ by
    rcases isSchmidtRankOne_iff.mp (hS i) with ⟨e, Q, R', he1, hed, hQ, hR', hmul⟩
    have he_cases : e = 1 ∨ d - e = 1 := by omega
    rcases he_cases with rfl | hde
    · exact ⟨Q, R', hQ, hR', hmul⟩
    · refine ⟨R', Q, ?_, ?_, ?_⟩
      · simpa [hde] using hR'
      · have he_eq : e = d - 1 := by omega
        simpa [he_eq] using hQ
      · rw [hmul, mul_comm]
  exact HasPolySliceRankLe.polySliceRank_le ⟨m, S, hm, hps, rfl⟩

private lemma isPolySlice_tensorToPoly_of_isSlice {σ R : Type*} [Fintype σ] [CommSemiring R]
    {d : ℕ} (_hd : 2 ≤ d) {T : (Fin d → σ) → R} (hT : PaperLib.Function.IsSlice T) :
    IsPolySlice d (tensorToPoly T) := by
  classical
  rcases hT with ⟨i₀, f, g, hfg⟩
  let L : MvPolynomial σ R := ∑ a : σ, C (f a) * X a
  let Q : MvPolynomial σ R :=
    ∑ y : ({j : Fin d // j ≠ i₀} → σ), C (g y) * ∏ j : {j : Fin d // j ≠ i₀}, X (y j)
  have hL : L.IsHomogeneous 1 :=
    IsHomogeneous.sum Finset.univ _ _ fun a _ ↦ (isHomogeneous_X R a).C_mul (f a)
  have hQ : Q.IsHomogeneous (d - 1) := by
    refine IsHomogeneous.sum Finset.univ _ _ fun y _ ↦ ?_
    have hprod : (∏ j : {j : Fin d // j ≠ i₀}, (X (y j) : MvPolynomial σ R)).IsHomogeneous
        (d - 1) := by
      have hcard : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      simpa [hcard] using IsHomogeneous.prod (Finset.univ : Finset {j : Fin d // j ≠ i₀})
        (fun j ↦ (X (y j) : MvPolynomial σ R)) (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X R (y j))
    exact hprod.C_mul (g y)
  refine ⟨L, Q, hL, hQ, ?_⟩
  rw [tensorToPoly_def]
  simp only [hfg]
  let equivProd : (Fin d → σ) ≃ σ × ({j : Fin d // j ≠ i₀} → σ) :=
    { toFun := fun x ↦ (x i₀, fun j ↦ x j.1)
      invFun := fun p j ↦ if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
      left_inv := fun x ↦ funext fun j ↦ by by_cases h : j = i₀ <;> simp [h]
      right_inv := fun ⟨a, y⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
  rw [Fintype.sum_equiv equivProd _
    (fun p : σ × ({j : Fin d // j ≠ i₀} → σ) ↦
      C (f p.1 * g p.2) * (X p.1 * ∏ j : {j : Fin d // j ≠ i₀}, X (p.2 j)))
    (fun x ↦ by
      congr 1
      have hprod : (∏ j : Fin d, (X (x j) : MvPolynomial σ R)) =
          X (x i₀) * ∏ j : {j : Fin d // j ≠ i₀}, X (x j.1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ (X (x j) : MvPolynomial σ R))
          (Finset.mem_univ i₀)]
        congr 1
        refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      simpa [equivProd] using hprod)]
  rw [Fintype.sum_prod_type]
  simp only [L, Q, Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Over a field `K` with `ringChar K = 0 ∨ d < ringChar K`, the polynomial slice rank of a
homogeneous degree-`d` (`d ≥ 2`) polynomial is at most the tensor slice rank of
`polyToTensor d P`. -/
theorem polySliceRank_le_sliceRank_polyToTensor {σ K : Type*} [Fintype σ] [Field K]
    {d : ℕ} (hd : 2 ≤ d) (hchar : ringChar K = 0 ∨ d < ringChar K)
    {P : MvPolynomial σ K} (hP : P.IsHomogeneous d) :
    polySliceRank d P ≤ PaperLib.Function.sliceRank (polyToTensor d P) := by
  have hfac : (d.factorial : K) ≠ 0 := factorial_ne_zero_of_char_zero_or_gt hchar
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsl := PaperLib.Function.hasSliceRankLe_sliceRank (polyToTensor d P)
  rw [PaperLib.Function.hasSliceRankLe_def] at hsl
  rcases hsl with ⟨m, S, hm, hS, hT⟩
  have hPeq : P = ∑ i : Fin m, (d.factorial : K)⁻¹ • tensorToPoly (S i) := by
    have ht := congrArg tensorToPoly hT
    rw [tensorToPoly_polyToTensor hP, tensorToPoly_sum] at ht
    have ht' := congrArg ((d.factorial : K)⁻¹ • ·) ht
    simpa [inv_smul_smul₀ hfac, Finset.smul_sum] using ht'
  have hps : ∀ i : Fin m, IsPolySlice d ((d.factorial : K)⁻¹ • tensorToPoly (S i)) := fun i ↦
    (isPolySlice_tensorToPoly_of_isSlice hd (hS i)).smul _
  exact HasPolySliceRankLe.polySliceRank_le
    ⟨m, fun i ↦ (d.factorial : K)⁻¹ • tensorToPoly (S i), hm, hps, hPeq⟩

/-- Conversely, for any homogeneous degree-`d` (`d ≥ 2`) polynomial `P`, the tensor slice rank of
`polyToTensor d P` is at most `d * polySliceRank d P`. -/
theorem sliceRank_polyToTensor_le_mul_polySliceRank {σ R : Type*} [Fintype σ] [CommSemiring R]
    {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    PaperLib.Function.sliceRank (polyToTensor d P) ≤ d * polySliceRank d P := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hps := (polySliceRank_le_iff (by omega) hP).mp le_rfl
  rcases hps with ⟨m, S, hm, hS, rfl⟩
  have hT : polyToTensor d (∑ i : Fin m, S i) = ∑ i : Fin m, polyToTensor d (S i) :=
    polyToTensor_sum _ _ _
  have hsl_each : ∀ i : Fin m, PaperLib.Function.sliceRank (polyToTensor d (S i)) ≤ d := by
    intro i
    rcases isPolySlice_iff.mp (hS i) with ⟨L, Q, hL, hQ, hSLQ⟩
    rw [hSLQ]
    have hbip : ∀ x : Fin d → σ, polyToTensor d (L * Q) x =
        ∑ A ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin d)),
          polyToTensorOn A L (fun j ↦ x j.1) *
            polyToTensorOn (Aᶜ : Finset (Fin d)) Q (fun j ↦ x j.1) := fun x ↦
      polyToTensor_mul_eq_sum_bipartitions hL x
    have hbij : polyToTensor d (L * Q) =
        ∑ j : Fin d, fun x : Fin d → σ ↦
          polyToTensorOn ({j} : Finset (Fin d)) L (fun a ↦ x a.1) *
            polyToTensorOn (({j} : Finset (Fin d))ᶜ : Finset (Fin d)) Q (fun a ↦ x a.1) := by
      ext x
      rw [hbip]
      simp only [Finset.sum_apply]
      refine Finset.sum_bij
        (fun A hA ↦ (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA).2).choose)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro A₁ hA₁ A₂ hA₂ heq
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA₂).2).choose_spec
        rw [h1, h2, heq]
      · intro j _
        refine ⟨{j},
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton j⟩, ?_⟩
        have hj := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
        exact (Finset.singleton_injective hj.symm)
      · intro A hA
        have hAeq := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA).2).choose_spec
        rw [← hAeq]
    have hle_j : PaperLib.Function.HasSliceRankLe (polyToTensor d (L * Q)) d := by
      rw [PaperLib.Function.hasSliceRankLe_def]
      refine ⟨d, fun j x ↦
        polyToTensorOn ({j} : Finset (Fin d)) L (fun a ↦ x a.1) *
          polyToTensorOn (({j} : Finset (Fin d))ᶜ : Finset (Fin d)) Q (fun a ↦ x a.1),
        le_rfl, fun j ↦ ?_, hbij⟩
      let f : σ → R := fun s ↦ polyToTensorOn ({j} : Finset (Fin d)) L (fun _ ↦ s)
      let g : ({a : Fin d // a ≠ j} → σ) → R := fun y ↦
        polyToTensorOn (({j} : Finset (Fin d))ᶜ : Finset (Fin d)) Q
          (fun a ↦ y ⟨a.1, Finset.notMem_singleton.mp (Finset.mem_compl.mp a.2)⟩)
      refine ⟨j, f, g, fun x ↦ ?_⟩
      dsimp only [f, g]
      congr 1
      congr 1
      funext a
      have ha : a.1 = j := Finset.mem_singleton.mp a.2
      rw [ha]
    exact PaperLib.Function.sliceRank_le_iff.mpr hle_j
  have hsum_le : PaperLib.Function.sliceRank (∑ i : Fin m, polyToTensor d (S i)) ≤
      ∑ i : Fin m, PaperLib.Function.sliceRank (polyToTensor d (S i)) :=
    PaperLib.Function.sliceRank_sum_le Finset.univ (fun i : Fin m ↦ polyToTensor d (S i))
  rw [hT]
  calc
    PaperLib.Function.sliceRank (∑ i : Fin m, polyToTensor d (S i))
        ≤ ∑ i : Fin m, PaperLib.Function.sliceRank (polyToTensor d (S i)) := hsum_le
    _ ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ ↦ hsl_each i
    _ = m * d := by simp
    _ = d * m := Nat.mul_comm _ _
    _ ≤ d * polySliceRank d (∑ i, S i) := Nat.mul_le_mul_left d hm

private lemma homogeneousComponent_eq_zero_iff' {σ R : Type*} [CommSemiring R]
    {d : ℕ} {P : MvPolynomial σ R} :
    homogeneousComponent d P = 0 ↔ ∀ α ∈ P.support, α.degree ≠ d := by
  rw [MvPolynomial.ext_iff]
  refine ⟨fun h α hα hdeg ↦ ?_, fun h α ↦ ?_⟩
  · have h0 := h α
    rw [coeff_homogeneousComponent] at h0
    simp only [hdeg, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at h0
    exact mem_support_iff.mp hα h0
  · rw [coeff_homogeneousComponent]
    simp only [AddMonoidAlgebra.coeff_zero]
    split_ifs with hdeg
    · by_contra hne
      exact h α (mem_support_iff.mpr hne) hdeg
    · rfl

private lemma totalDegree_finsetProd_of_isDomain' {σ R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      totalDegree_mul_of_isDomain ha0 hprod0, ih hs0]

private lemma isSchmidtRankOne_homogeneousComponent_of_productRank {σ K : Type*} [Field K]
    {d : ℕ} (hd : 2 ≤ d) {Q : MvPolynomial σ K} (hprod : HasPolyProductRank (d - 1) Q)
    (hQdeg : Q.totalDegree ≤ d) :
    homogeneousComponent d Q = 0 ∨ IsSchmidtRankOne d (homogeneousComponent d Q) := by
  classical
  by_cases hhc : homogeneousComponent d Q = 0
  · exact Or.inl hhc
  · right
    rcases hprod with ⟨m, f, hf, rfl⟩
    have hne : ∀ i, f i ≠ 0 := fun i hi ↦ hhc (by
      have h0 : ∏ j : Fin m, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [h0])
    have hm_ne : m ≠ 0 := fun hm0 ↦ by
      subst hm0
      have hpos : (homogeneousComponent d (1 : MvPolynomial σ K)) = 0 := by
        rw [homogeneousComponent_eq_zero_iff']
        intro α hα
        have hα0 : α = 0 := by
          have : (1 : MvPolynomial σ K).coeff α ≠ 0 := mem_support_iff.mp hα
          rw [coeff_one] at this
          split_ifs at this with h0
          · exact h0.symm
          · contradiction
        subst hα0; simp; omega
      exact hhc (by simpa using hpos)
    have hdeg_eq : (∏ j, f j).totalDegree = d := by
      have h1 : d ≤ (∏ j, f j).totalDegree := by
        by_contra hlt
        have h0 : homogeneousComponent d (∏ j, f j) = 0 := by
          rw [homogeneousComponent_eq_zero_iff']
          intro α hα hαd
          have hle : α.degree ≤ (∏ j, f j).totalDegree := le_totalDegree hα
          omega
        exact hhc h0
      exact le_antisymm hQdeg h1
    have hsum_deg : ∑ j : Fin m, (f j).totalDegree = d := by
      rw [← hdeg_eq, totalDegree_finsetProd_of_isDomain' _ _ fun j _ ↦ hne j]
    have hex : ∃ i₀ : Fin m, 1 ≤ (f i₀).totalDegree := by
      by_contra hno
      push Not at hno
      have h0 : ∀ j, (f j).totalDegree = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (by have := hno j; omega)
      simp [h0] at hsum_deg
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let A := f i₀
    let B := ∏ j ∈ Finset.univ.erase i₀, f j
    have hprod_eq : ∏ j, f j = A * B :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)).symm
    have hAdeg : A.totalDegree ≤ d - 1 := hf i₀
    have hBdeg : B.totalDegree = d - A.totalDegree := by
      have hBne : ∀ j ∈ Finset.univ.erase i₀, f j ≠ 0 := fun j _ ↦ hne j
      have hB := totalDegree_finsetProd_of_isDomain' (Finset.univ.erase i₀) f hBne
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ (f j).totalDegree) (Finset.mem_univ i₀)
      have hsum : A.totalDegree + B.totalDegree = d := by
        dsimp only [A, B]
        rw [hB, hadd, hsum_deg]
      omega
    have hhc_prod : homogeneousComponent d (A * B) =
        homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B := by
      have hab : A.totalDegree + B.totalDegree = d := by omega
      rw [← hab]
      ext α
      rw [coeff_homogeneousComponent]
      split_ifs with hα
      · rw [coeff_mul]
        have hsum_eq :
            ∑ x ∈ Finset.antidiagonal α, A.coeff x.1 * B.coeff x.2 =
              ∑ x ∈ Finset.antidiagonal α,
                (homogeneousComponent A.totalDegree A).coeff x.1 *
                  (homogeneousComponent B.totalDegree B).coeff x.2 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_add := Finset.mem_antidiagonal.mp hp
          by_cases hAp : A.coeff p.1 = 0
          · simp [coeff_homogeneousComponent, hAp]
          · by_cases hBp : B.coeff p.2 = 0
            · simp [coeff_homogeneousComponent, hBp]
            · have hd1 : p.1.degree ≤ A.totalDegree := le_totalDegree (mem_support_iff.mpr hAp)
              have hd2 : p.2.degree ≤ B.totalDegree := le_totalDegree (mem_support_iff.mpr hBp)
              have hdeg_add : p.1.degree + p.2.degree = α.degree := by
                rw [← map_add, hp_add]
              have hd1_eq : p.1.degree = A.totalDegree := by omega
              have hd2_eq : p.2.degree = B.totalDegree := by omega
              simp [coeff_homogeneousComponent, hd1_eq, hd2_eq]
        rw [hsum_eq, ← coeff_mul]
      · symm
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_add := Finset.mem_antidiagonal.mp hp
        simp only [coeff_homogeneousComponent]
        split_ifs with h1 h2
        · exfalso
          apply hα
          rw [← hp_add, map_add, h1, h2]
        · simp
        · simp
        · simp
    rw [hprod_eq, hhc_prod]
    exact isSchmidtRankOne_iff.mpr ⟨A.totalDegree, homogeneousComponent A.totalDegree A,
      homogeneousComponent B.totalDegree B, hi₀, by omega,
      homogeneousComponent_isHomogeneous _ _,
      by rw [hBdeg]; exact homogeneousComponent_isHomogeneous _ _, rfl⟩

/-- For any polynomial `P` over a field `K` with `P.totalDegree ≤ d` (`d ≥ 2`), the Schmidt
rank of its degree-`d` homogeneous component is at most `MvPolynomial.polyRank (d - 1) P`. -/
theorem schmidtRank_homogeneousComponent_le_polyRank {σ K : Type*} [Field K] {d : ℕ}
    (hd : 2 ≤ d) {P : MvPolynomial σ K} (hP : P.totalDegree ≤ d) :
    schmidtRank d (homogeneousComponent d P) ≤ MvPolynomial.polyRank (d - 1) P := by
  have hpr := MvPolynomial.hasPolyRankLe_polyRank (d - 1) P
  rw [MvPolynomial.hasPolyRankLe_of_ne_zero (by omega)] at hpr
  rcases hpr with ⟨Q, hQ, hPsum⟩
  have hcomp : homogeneousComponent d P = ∑ i, homogeneousComponent d (Q i) := by
    conv_lhs => rw [hPsum]
    rw [map_sum]
  have heach : ∀ i, HasSchmidtRankLe d (homogeneousComponent d (Q i)) 1 := fun i ↦ by
    rcases isSchmidtRankOne_homogeneousComponent_of_productRank hd (hQ i).1
        ((hQ i).2.trans hP) with h0 | h1
    · rw [h0]
      exact (hasSchmidtRankLe_zero_iff.mpr rfl).mono (Nat.zero_le 1)
    · exact h1.hasSchmidtRankLe_one
  have hsum : HasSchmidtRankLe d (homogeneousComponent d P) (MvPolynomial.polyRank (d - 1) P) := by
    rw [hcomp]
    have hs := hasSchmidtRankLe_sum Finset.univ (fun i _ ↦ heach i)
    simpa using hs
  exact hsum.schmidtRank_le

/-- For any homogeneous degree-`d` (`d ≥ 2`) polynomial `P`,
`polyRank (d - 1) P ≤ schmidtRank d P`. -/
theorem polyRank_le_schmidtRank_of_isHomogeneous {σ R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d)
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    MvPolynomial.polyRank (d - 1) P ≤ schmidtRank d P := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hS := hasSchmidtRankLe_schmidtRank hd hP
  rw [hasSchmidtRankLe_def] at hS
  rcases hS with ⟨m, S, hm, hS, hPsum⟩
  rw [MvPolynomial.polyRank_le_iff, MvPolynomial.hasPolyRankLe_of_ne_zero (by omega)]
  have hdr : HasDegreeRankLe (d - 1) m P := by
    rw [MvPolynomial.hasDegreeRankLe_def]
    refine ⟨S, fun i ↦ ⟨?_, ?_⟩, hPsum⟩
    · rcases isSchmidtRankOne_iff.mp (hS i) with ⟨e, Q, R', he1, hed, hQ, hR', hmul⟩
      refine ⟨2, fun k ↦ if k = 0 then Q else R', fun k ↦ ?_, by simp [Fin.prod_univ_two, hmul]⟩
      fin_cases k
      · exact hQ.totalDegree_le.trans (by omega)
      · exact hR'.totalDegree_le.trans (by omega)
    · have hSi : (S i).IsHomogeneous d := (hS i).isHomogeneous
      have hsum : (∑ j, S j).IsHomogeneous d :=
        IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ (hS j).isHomogeneous
      have hne : ∑ j, S j ≠ 0 := by rw [← hPsum]; exact hP0
      have hdeg_eq : (∑ j, S j).totalDegree = d := hsum.totalDegree hne
      rw [← hPsum] at hdeg_eq
      exact hSi.totalDegree_le.trans_eq hdeg_eq.symm
  exact hdr.mono_rank hm

/-- For any polynomial `P` with `P.totalDegree ≤ d` (`d ≥ 2`),
`polyRank (d - 1) P ≤ schmidtRank d (homogeneousComponent d P) + 1`. -/
theorem polyRank_le_schmidtRank_homogeneousComponent_add_one {σ R : Type*} [CommRing R] {d : ℕ}
    (hd : 2 ≤ d) {P : MvPolynomial σ R} (hP : P.totalDegree ≤ d) :
    MvPolynomial.polyRank (d - 1) P ≤ schmidtRank d (homogeneousComponent d P) + 1 := by
  by_cases hdeg : P.totalDegree < d
  · have h1 : MvPolynomial.polyRank (d - 1) P ≤ 1 :=
      MvPolynomial.polyRank_le_one_of_totalDegree_le (by omega)
    omega
  · have hPeq : P.totalDegree = d := by omega
    let Pd := homogeneousComponent d P
    let Prem := P - Pd
    have hPd_hom : Pd.IsHomogeneous d := homogeneousComponent_isHomogeneous d P
    have hPrem_deg : Prem.totalDegree ≤ d - 1 := by
      rw [totalDegree, Finset.sup_le_iff]
      intro m hm
      have hm_supp := mem_support_iff.mp hm
      have hm_P : m ∈ P.support := by
        by_contra hnot
        have hc0 : P.coeff m = 0 := not_not.mp (mem_support_iff.not.mp hnot)
        simp [Prem, Pd, coeff_homogeneousComponent, hc0] at hm_supp
      have hm_le : m.degree ≤ d := (le_totalDegree hm_P).trans hP
      have hm_ne : m.degree ≠ d := by
        intro heq
        simp [Prem, Pd, coeff_homogeneousComponent, heq] at hm_supp
      exact Nat.le_sub_one_of_lt (lt_of_le_of_ne hm_le hm_ne)
    have hsch := hasSchmidtRankLe_schmidtRank hd hPd_hom
    rw [hasSchmidtRankLe_def] at hsch
    rcases hsch with ⟨m, S, hm, hS, hPd_sum⟩
    rw [MvPolynomial.polyRank_le_iff, MvPolynomial.hasPolyRankLe_of_ne_zero (by omega)]
    have hdr : HasDegreeRankLe (d - 1) (m + 1) P := by
      rw [MvPolynomial.hasDegreeRankLe_def]
      let Q : Fin (m + 1) → MvPolynomial σ R := Fin.snoc S Prem
      refine ⟨Q, fun i ↦ ⟨?_, ?_⟩, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Q, Fin.snoc_last]
          exact .of_totalDegree_le hPrem_deg
        · simp only [Q, Fin.snoc_castSucc]
          rcases isSchmidtRankOne_iff.mp (hS j) with ⟨e, A, B, he1, hed, hA, hB, hmul⟩
          refine ⟨2, fun k ↦ if k = 0 then A else B, fun k ↦ ?_, by simp [Fin.prod_univ_two, hmul]⟩
          fin_cases k
          · exact hA.totalDegree_le.trans (by omega)
          · exact hB.totalDegree_le.trans (by omega)
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Q, Fin.snoc_last]; omega
        · simp only [Q, Fin.snoc_castSucc]
          exact (hS j).isHomogeneous.totalDegree_le.trans hPeq.symm.le
      · simp only [Q, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          ← hPd_sum, Prem, add_sub_cancel]
    exact hdr.mono_rank (Nat.add_le_add_right hm 1)

end RankComparisons

/-! ### 3. Polynomial Regularization into High-Rank Bounded-Size Tuples -/

section Regularization

/-- A finite tuple of polynomials `Q : Fin M → MvPolynomial σ K` is *`R`-Schmidt-regular* if:
1. every `Q j` is nonconstant and homogeneous of degree `(Q j).totalDegree`,
2. degree-`1` components of `Q` are `K`-linearly independent, and
3. for every `e ≥ 2`, every nontrivial linear combination of degree-`e` components of `Q` has
`schmidtRank e ≥ R M`. -/
@[expose]
def IsSchmidtRegularTuple (R : ℕ → ℕ) {σ K : Type*} [Field K] {M : ℕ}
    (Q : Fin M → MvPolynomial σ K) : Prop :=
  (∀ j, 1 ≤ (Q j).totalDegree ∧ (Q j).IsHomogeneous (Q j).totalDegree) ∧
  (∀ c : Fin M → K, (∀ j, c j ≠ 0 → (Q j).totalDegree = 1) →
    (∑ j, C (c j) * Q j) = 0 → ∀ j, c j = 0) ∧
  (∀ e, 2 ≤ e → ∀ c : Fin M → K, (∀ j, c j ≠ 0 → (Q j).totalDegree = e) →
    (∃ j, c j ≠ 0) → R M ≤ schmidtRank e (∑ j, C (c j) * Q j))

/-- Definitional unfolding of `IsSchmidtRegularTuple`. -/
theorem isSchmidtRegularTuple_def (R : ℕ → ℕ) {σ K : Type*} [Field K] {M : ℕ}
    (Q : Fin M → MvPolynomial σ K) :
    IsSchmidtRegularTuple R Q =
      ((∀ j, 1 ≤ (Q j).totalDegree ∧ (Q j).IsHomogeneous (Q j).totalDegree) ∧
      (∀ c : Fin M → K, (∀ j, c j ≠ 0 → (Q j).totalDegree = 1) →
        (∑ j, C (c j) * Q j) = 0 → ∀ j, c j = 0) ∧
      (∀ e, 2 ≤ e → ∀ c : Fin M → K, (∀ j, c j ≠ 0 → (Q j).totalDegree = e) →
        (∃ j, c j ≠ 0) → R M ≤ schmidtRank e (∑ j, C (c j) * Q j))) := rfl

/-- High-bias Schmidt rank hypothesis over a finite field `F` with additive character `ψ` up to
degree `d_max`: for every `2 ≤ e ≤ d_max` and `γ > 0`, bounded bias `γ ≤ ‖polyBias ψ S‖` for
`S.totalDegree ≤ e` forces `schmidtRank e (homogeneousComponent e S) ≤ H`. -/
@[expose]
def HighBiasSchmidtHyp {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (d_max : ℕ) : Prop :=
  ∀ e, 2 ≤ e → e ≤ d_max → ∀ γ : ℝ, 0 < γ →
    ∃ H : ℕ, ∀ (n : ℕ) (S : MvPolynomial (Fin n) F),
      S.totalDegree ≤ e → γ ≤ ‖polyBias ψ S‖ →
      schmidtRank e (homogeneousComponent e S) ≤ H

/-- Definitional unfolding of `HighBiasSchmidtHyp`. -/
theorem highBiasSchmidtHyp_def {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (d_max : ℕ) :
    HighBiasSchmidtHyp ψ d_max =
      (∀ e, 2 ≤ e → e ≤ d_max → ∀ γ : ℝ, 0 < γ →
        ∃ H : ℕ, ∀ (n : ℕ) (S : MvPolynomial (Fin n) F),
          S.totalDegree ≤ e → γ ≤ ‖polyBias ψ S‖ →
          schmidtRank e (homogeneousComponent e S) ≤ H) := rfl

/-- Any nonzero homogeneous degree-`1` polynomial over a finite field `F` has `polyBias ψ S = 0`
for every nontrivial additive character `ψ : AddChar F ℂ`. -/
theorem polyBias_of_isHomogeneous_one_ne_zero {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {S : MvPolynomial σ F} (hS : S.IsHomogeneous 1) (hSne : S ≠ 0) :
    polyBias ψ S = 0 := by
  classical
  let ξ : σ → F := fun i ↦ S.coeff (Finsupp.single i 1)
  have hS_eq : S = ∑ i : σ, C (ξ i) * X i := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [coeff_C_mul]
    by_cases hm : m.degree = 1
    · have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hsum : ∑ j : σ, m j = 1 := by
        rw [← Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)]; exact hm
      have hle : m i ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
      have hmi1 : m i = 1 := by omega
      have hmj0 : ∀ j : σ, j ≠ i → m j = 0 := fun j hji ↦ by
        have := Finset.add_le_sum (fun k _ ↦ Nat.zero_le (m k))
          (Finset.mem_univ i) (Finset.mem_univ j) hji.symm
        omega
      have hm_single : m = Finsupp.single i 1 := by
        ext k; by_cases hk : k = i
        · subst hk; simp [hmi1]
        · simp [hmj0 k hk, hk]
      subst hm_single
      rw [Finset.sum_eq_single i]
      · simp [ξ, coeff_X]
      · intro j _ hji
        have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h ↦ by
          have := congrArg (fun f : σ →₀ ℕ ↦ f i) h; simp [hji.symm] at this
        rw [coeff_X]; simp [hne.symm]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    · rw [hS.coeff_eq_zero hm]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ Finsupp.single j 1 := fun h ↦ hm (by rw [h, Finsupp.degree_single])
      rw [coeff_X]; simp [hne.symm]
  have hξ_ne : ξ ≠ 0 := fun hξ0 ↦
    hSne (by rw [hS_eq]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hξ0])
  have hbias_eq : polyBias ψ S = 𝔼 x : σ → F, ψ (ξ ⬝ᵥ x) := by
    rw [polyBias_def]; refine Finset.expect_congr rfl fun x _ ↦ ?_
    congr 1; rw [hS_eq, map_sum]; simp only [map_mul, eval_C, eval_X, dotProduct]
  rw [hbias_eq, expect_addChar_dotProduct_eq_ite hψ ξ]
  simp [hξ_ne]

private lemma weighted_deg_aeval_subst {σ K : Type*} [CommRing K] {M₁ M₂ : ℕ}
    {Q₁ : Fin M₁ → MvPolynomial σ K} {Q₂ : Fin M₂ → MvPolynomial σ K}
    {w₁ : Fin M₁ → ℕ} {w₂ : Fin M₂ → ℕ} {d : ℕ}
    {G : MvPolynomial (Fin M₁) K}
    (hG_wt : ∀ α ∈ G.support, ∑ j : Fin M₁, α j * w₁ j ≤ d)
    {Ψ : Fin M₁ → MvPolynomial (Fin M₂) K}
    (hΨ_eq : ∀ j : Fin M₁, Q₁ j = aeval Q₂ (Ψ j))
    (hΨ_wt : ∀ j : Fin M₁, ∀ β ∈ (Ψ j).support, ∑ k : Fin M₂, β k * w₂ k ≤ w₁ j) :
    ∃ G' : MvPolynomial (Fin M₂) K,
      aeval Q₁ G = aeval Q₂ G' ∧
      ∀ β ∈ G'.support, ∑ k : Fin M₂, β k * w₂ k ≤ d := by
  classical
  let G' : MvPolynomial (Fin M₂) K := aeval Ψ G
  refine ⟨G', ?_, ?_⟩
  · have hfn : Q₁ = fun j ↦ aeval Q₂ (Ψ j) := funext hΨ_eq
    conv_lhs => rw [hfn]
    rw [← comp_aeval_apply]
  · have hpow_wt : ∀ (j₀ : Fin M₁) (m : ℕ) (γ : Fin M₂ →₀ ℕ),
        γ ∈ ((Ψ j₀) ^ m).support → ∑ k : Fin M₂, γ k * w₂ k ≤ m * w₁ j₀ := fun j₀ m ↦ by
      induction m with
      | zero =>
        intro γ hγ; rw [pow_zero, mem_support_iff, coeff_one] at hγ
        by_cases h0 : γ = 0
        · subst h0; simp
        · simp [Ne.symm h0] at hγ
      | succ m ihm =>
        intro γ hγ; rw [pow_succ'] at hγ
        obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hγadd⟩ := Finset.mem_add.mp (support_mul _ _ hγ)
        have h1 := hΨ_wt j₀ γ₁ hγ₁; have h2 := ihm γ₂ hγ₂
        rw [← hγadd]; simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        linarith [show (m + 1) * w₁ j₀ = w₁ j₀ + m * w₁ j₀ by ring]
    have hprod_wt : ∀ (α : Fin M₁ →₀ ℕ) (s : Finset (Fin M₁)),
        ∀ β ∈ (∏ j ∈ s, (Ψ j) ^ α j).support,
          ∑ k : Fin M₂, β k * w₂ k ≤ ∑ j ∈ s, α j * w₁ j := fun α s ↦ by
      induction s using Finset.induction with
      | empty =>
        intro β hβ; rw [Finset.prod_empty, mem_support_iff, coeff_one] at hβ
        by_cases h0 : β = 0
        · subst h0; simp
        · simp [Ne.symm h0] at hβ
      | insert j₀ s hj₀ ih =>
        intro β hβ; rw [Finset.prod_insert hj₀] at hβ
        obtain ⟨β₁, hβ₁, β₂, hβ₂, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hβ)
        have h1 := hpow_wt j₀ (α j₀) β₁ hβ₁; have h2 := ih β₂ hβ₂
        rw [← hadd]
        simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          Finset.sum_insert hj₀]
        omega
    have hsum : G' = ∑ α ∈ G.support, C (G.coeff α) * ∏ j : Fin M₁, (Ψ j) ^ α j := by
      simp only [G']; conv_lhs => rw [G.as_sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [aeval_monomial, algebraMap_eq, Finsupp.prod]; congr 1
      rw [← Finset.prod_subset (Finset.subset_univ α.support)]
      intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
    intro β hβ; rw [hsum] at hβ
    obtain ⟨α, hα, hβα⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
    have hβ' : β ∈ (∏ j : Fin M₁, (Ψ j) ^ α j).support := by
      rw [mem_support_iff] at hβα ⊢; rw [coeff_C_mul] at hβα
      exact fun h0 ↦ hβα (mul_eq_zero_of_right _ h0)
    exact (hprod_wt α Finset.univ β hβ').trans (hG_wt α hα)

private lemma totalDegree_homogeneousComponent_le {σ R : Type*} [CommSemiring R]
    (d : ℕ) (P : MvPolynomial σ R) :
    (homogeneousComponent d P).totalDegree ≤ P.totalDegree := by
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · exact le_totalDegree (mem_support_iff.mpr hm)
  · contradiction

private lemma support_C_mul_subset' {σ R : Type*} [CommRing R] (c : R) (P : MvPolynomial σ R) :
    (C c * P).support ⊆ P.support := by
  intro α hα
  rw [mem_support_iff] at hα ⊢
  rw [coeff_C_mul] at hα
  exact fun h0 ↦ hα (mul_eq_zero_of_right _ h0)

private lemma isHomogeneous_totalDegree_self_of_homogeneousComponent {σ R : Type*} [CommSemiring R]
    (d : ℕ) (P : MvPolynomial σ R) :
    (homogeneousComponent d P).IsHomogeneous (homogeneousComponent d P).totalDegree := by
  by_cases h0 : homogeneousComponent d P = 0
  · rw [h0]; simp [isHomogeneous_zero]
  · have hhom := homogeneousComponent_isHomogeneous d P
    rw [hhom.totalDegree h0]
    exact hhom

private lemma isSchmidtRegularTuple_append {σ K : Type*} [Field K] {a r e : ℕ}
    {R : ℕ → ℕ} (hR : Monotone R) {B_low : ℕ} (hrB : r ≤ B_low)
    {T : Fin (a + 1) → MvPolynomial σ K} {Q_low : Fin r → MvPolynomial σ K}
    (hT : ∀ i, (T i).totalDegree = e + 1 ∧ (T i).IsHomogeneous (e + 1))
    (hQlow_deg : ∀ k, (Q_low k).totalDegree ≤ e)
    (hreg_low : IsSchmidtRegularTuple (fun s ↦ R (a + 1 + s)) Q_low)
    (hreg_top : ∀ c : Fin (a + 1) → K, (∃ i, c i ≠ 0) →
      if e = 0 then (∑ i, C (c i) * T i) ≠ 0
      else R (a + 1 + B_low) ≤ schmidtRank (e + 1) (∑ i, C (c i) * T i)) :
    IsSchmidtRegularTuple R (Fin.append T Q_low) := by
  classical
  let M := (a + 1) + r
  let Q : Fin M → MvPolynomial σ K := Fin.append T Q_low
  change IsSchmidtRegularTuple R Q
  have hQ_top (i : Fin (a + 1)) : (Q (Fin.castAdd r i)).totalDegree = e + 1 := by
    simp [Q, (hT i).1]
  have hQ_bot (k : Fin r) : (Q (Fin.natAdd (a + 1) k)).totalDegree ≤ e := by
    simp [Q, hQlow_deg k]
  refine ⟨fun j ↦ ?_, fun c hc hsum j ↦ ?_, fun e' he' c hc hne ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · simp only [Q, Fin.append_left, (hT i).1]; exact ⟨by omega, (hT i).2⟩
    · simp only [Q, Fin.append_right]; exact hreg_low.1 k
  · by_cases he0 : e = 0
    · have hc_bot : ∀ k : Fin r, c (Fin.natAdd (a + 1) k) = 0 := fun k ↦ by
        by_contra hck; have h1 := hc _ hck; have h2 := hQ_bot k; omega
      let c_top : Fin (a + 1) → K := fun i ↦ c (Fin.castAdd r i)
      have hc_top0 : ∀ i, c_top i = 0 := by
        by_contra hne; push Not at hne
        have hne_sum := hreg_top c_top hne
        simp only [he0, ↓reduceIte] at hne_sum
        apply hne_sum
        have hsum_top : (∑ i : Fin (a + 1), C (c_top i) * T i) = ∑ j : Fin M, C (c j) * Q j := by
          conv_rhs => rw [Fin.sum_univ_add]
          have hbot0 : (∑ k : Fin r, C (c (Fin.natAdd (a + 1) k)) *
              Q (Fin.natAdd (a + 1) k)) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hc_bot k, map_zero, zero_mul]
          rw [hbot0, add_zero]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Q, c_top]
        rw [hsum_top, hsum]
      exact Fin.addCases (fun i ↦ hc_top0 i) (fun k ↦ hc_bot k) j
    · have hc_top : ∀ i : Fin (a + 1), c (Fin.castAdd r i) = 0 := fun i ↦ by
        by_contra hci; have h1 := hc _ hci; have h2 := hQ_top i; omega
      let c_bot : Fin r → K := fun k ↦ c (Fin.natAdd (a + 1) k)
      have hbot_sum : (∑ k : Fin r, C (c_bot k) * Q_low k) = 0 := by
        rw [← hsum]; conv_rhs => rw [Fin.sum_univ_add]
        have htop0 : (∑ i : Fin (a + 1), C (c (Fin.castAdd r i)) *
            Q (Fin.castAdd r i)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hc_top i, map_zero, zero_mul]
        rw [htop0, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Q, c_bot]
      have hbot_deg : ∀ k, c_bot k ≠ 0 → (Q_low k).totalDegree = 1 := fun k hck ↦ by
        simpa [Q] using hc (Fin.natAdd (a + 1) k) hck
      exact Fin.addCases (fun i ↦ hc_top i) (fun k ↦ hreg_low.2.1 c_bot hbot_deg hbot_sum k) j
  · by_cases heq : e' = e + 1
    · subst heq
      have he0 : e ≠ 0 := by omega
      have hc_bot : ∀ k : Fin r, c (Fin.natAdd (a + 1) k) = 0 := fun k ↦ by
        by_contra hck; have h1 := hc _ hck; have h2 := hQ_bot k; omega
      let c_top : Fin (a + 1) → K := fun i ↦ c (Fin.castAdd r i)
      have hne_top : ∃ i, c_top i ≠ 0 := by
        rcases hne with ⟨j, hj⟩
        exact Fin.addCases (fun i h ↦ ⟨i, h⟩) (fun k h ↦ absurd (hc_bot k) h) j hj
      have hsum_eq : (∑ j : Fin M, C (c j) * Q j) = ∑ i : Fin (a + 1), C (c_top i) * T i := by
        conv_lhs => rw [Fin.sum_univ_add]
        have hbot0 : (∑ k : Fin r, C (c (Fin.natAdd (a + 1) k)) *
            Q (Fin.natAdd (a + 1) k)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hc_bot k, map_zero, zero_mul]
        rw [hbot0, add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Q, c_top]
      rw [hsum_eq]
      have hreg_e := hreg_top c_top hne_top
      simp only [he0, ↓reduceIte] at hreg_e
      exact (hR (Nat.add_le_add_left hrB (a + 1))).trans hreg_e
    · have he'_le : e' ≤ e := by
        rcases hne with ⟨j, hj⟩; have hdj := hc j hj
        have hle : (Q j).totalDegree ≤ e + 1 := Fin.addCases (fun i ↦ by simp [Q, (hT i).1])
          (fun k ↦ by simp only [Q, Fin.append_right]; exact (hQlow_deg k).trans (Nat.le_succ e)) j
        omega
      have hc_top : ∀ i : Fin (a + 1), c (Fin.castAdd r i) = 0 := fun i ↦ by
        by_contra hci; have h1 := hc _ hci; have h2 := hQ_top i; omega
      let c_bot : Fin r → K := fun k ↦ c (Fin.natAdd (a + 1) k)
      have hne_bot : ∃ k, c_bot k ≠ 0 := by
        rcases hne with ⟨j, hj⟩
        exact Fin.addCases (fun i h ↦ absurd (hc_top i) h) (fun k h ↦ ⟨k, h⟩) j hj
      have hc_bot_deg (k : Fin r) (hck : c_bot k ≠ 0) : (Q_low k).totalDegree = e' := by
        simpa [Q] using hc (Fin.natAdd (a + 1) k) hck
      have hsum_eq : (∑ j : Fin M, C (c j) * Q j) = ∑ k : Fin r, C (c_bot k) * Q_low k := by
        conv_lhs => rw [Fin.sum_univ_add]
        have htop0 : (∑ i : Fin (a + 1), C (c (Fin.castAdd r i)) *
            Q (Fin.castAdd r i)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hc_top i, map_zero, zero_mul]
        rw [htop0, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Q, c_bot]
      rw [hsum_eq]
      exact hreg_low.2.2 e' he' c_bot hc_bot_deg hne_bot

private lemma exists_schmidtRegular_homog.{u, v} :
    ∀ (e_max : ℕ) (R : ℕ → ℕ), Monotone R → ∀ (m : ℕ),
    ∃ B : ℕ, ∀ {σ : Type u} {K : Type v} [Field K] (P : Fin m → MvPolynomial σ K),
      (∀ i, (P i).totalDegree ≤ e_max ∧ (P i).IsHomogeneous (P i).totalDegree) →
      ∃ (M : ℕ) (Q : Fin M → MvPolynomial σ K),
        M ≤ B ∧ IsSchmidtRegularTuple R Q ∧ (∀ j, (Q j).totalDegree ≤ e_max) ∧
        (∀ i, ∃ G : MvPolynomial (Fin M) K,
          P i = MvPolynomial.aeval Q G ∧
          ∀ α ∈ G.support, ∑ j : Fin M, α j * (Q j).totalDegree ≤ (P i).totalDegree) := by
  intro e_max
  induction e_max with
  | zero =>
    intro R _ m
    refine ⟨0, fun {σ K} _ P hP ↦ ⟨0, Fin.elim0, le_rfl, ?_, fun j ↦ j.elim0, fun i ↦ ?_⟩⟩
    · exact ⟨fun j ↦ j.elim0, fun c _ _ j ↦ j.elim0, fun e _ c _ ⟨j, _⟩ ↦ j.elim0⟩
    · have h0 : (P i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hP i).1
      have hC : P i = C ((P i).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
      refine ⟨C ((P i).coeff 0), by rw [aeval_C, algebraMap_eq, ← hC], fun α hα ↦ ?_⟩
      classical
      have hα0 : α = 0 := by
        by_cases hc : (P i).coeff 0 = 0
        · simp [hc] at hα
        · simpa [support_C, hc] using hα
      subst hα0; simp
  | succ e ih_e =>
    intro R hR m
    have haux : ∀ (a m_low : ℕ) (R' : ℕ → ℕ), Monotone R' →
        ∃ B : ℕ, ∀ {σ : Type u} {K : Type v} [Field K]
          (T : Fin a → MvPolynomial σ K) (L : Fin m_low → MvPolynomial σ K),
          (∀ i, (T i).totalDegree = e + 1 ∧ (T i).IsHomogeneous (e + 1)) →
          (∀ i, (L i).totalDegree ≤ e ∧ (L i).IsHomogeneous (L i).totalDegree) →
          ∃ (M : ℕ) (Q : Fin M → MvPolynomial σ K),
            M ≤ B ∧ IsSchmidtRegularTuple R' Q ∧ (∀ j, (Q j).totalDegree ≤ e + 1) ∧
            (∀ i, ∃ G : MvPolynomial (Fin M) K,
              T i = MvPolynomial.aeval Q G ∧
              ∀ α ∈ G.support, ∑ j : Fin M, α j * (Q j).totalDegree ≤ e + 1) ∧
            (∀ i, ∃ G : MvPolynomial (Fin M) K,
              L i = MvPolynomial.aeval Q G ∧
              ∀ α ∈ G.support, ∑ j : Fin M, α j * (Q j).totalDegree ≤ (L i).totalDegree) := by
      intro a
      induction a with
      | zero =>
        intro m_low R' hR'
        obtain ⟨B, hB⟩ := ih_e R' hR' m_low
        refine ⟨B, fun {σ K} _ T L _ hL ↦ ?_⟩
        obtain ⟨M, Q, hMB, hreg, hQdeg, hLexp⟩ := hB L hL
        exact ⟨M, Q, hMB, hreg, fun j ↦ (hQdeg j).trans (Nat.le_succ e),
          fun i ↦ i.elim0, hLexp⟩
      | succ a ih_a =>
        intro m_low R' hR'
        let R_low : ℕ → ℕ := fun r ↦ R' (a + 1 + r)
        have hR_low : Monotone R_low := fun r₁ r₂ hle ↦ hR' (by omega)
        obtain ⟨B_low, hB_low⟩ := ih_e R_low hR_low m_low
        let r_top : ℕ := R' (a + 1 + B_low)
        let K_add : ℕ := 2 * r_top
        obtain ⟨B_rec, hB_rec⟩ := ih_a (m_low + K_add) R' hR'
        refine ⟨max (a + 1 + B_low) B_rec, fun {σ K} _ T L hT hL ↦ ?_⟩
        classical
        by_cases hreg_top :
            ∀ c : Fin (a + 1) → K, (∃ i, c i ≠ 0) →
              if e = 0 then (∑ i, C (c i) * T i) ≠ 0
              else r_top ≤ schmidtRank (e + 1) (∑ i, C (c i) * T i)
        · obtain ⟨r, Q_low, hrB, hreg_low, hQlow_deg, hLexp⟩ := hB_low L hL
          let M := (a + 1) + r
          let Q : Fin M → MvPolynomial σ K := Fin.append T Q_low
          refine ⟨M, Q, (Nat.add_le_add_left hrB (a + 1)).trans (le_max_left _ _),
            isSchmidtRegularTuple_append hR' hrB hT hQlow_deg hreg_low hreg_top,
            fun j ↦ Fin.addCases (fun i ↦ by simp [Q, (hT i).1])
              (fun k ↦ by
                simp only [Q, Fin.append_right]
                exact (hQlow_deg k).trans (Nat.le_succ e)) j,
            fun i ↦ ?_, fun i ↦ ?_⟩
          · refine ⟨X (Fin.castAdd r i), by simp [Q], fun α hα ↦ ?_⟩
            have hα_eq : α = Finsupp.single (Fin.castAdd r i) 1 := by
              rw [mem_support_iff, coeff_X] at hα
              by_contra h; simp [Ne.symm h] at hα
            subst hα_eq
            have hsum_single :
                ∑ x : Fin M, (Finsupp.single (Fin.castAdd r i) 1) x * (Q x).totalDegree =
                  (Q (Fin.castAdd r i)).totalDegree := by simp [Finsupp.single_apply]
            rw [hsum_single]; simp only [Q, Fin.append_left]; exact (hT i).1.le
          · obtain ⟨G, hG_eq, hG_wt⟩ := hLexp i
            refine ⟨rename (Fin.natAdd (a + 1)) G, ?_, fun α hα ↦ ?_⟩
            · rw [hG_eq, aeval_rename]; congr 1; ext k; simp [Q]
            · have hren : rename (Fin.natAdd (a + 1)) G = ∑ β ∈ G.support,
                  monomial (Finsupp.mapDomain (Fin.natAdd (a + 1)) β) (G.coeff β) := by
                conv_lhs => rw [G.as_sum, map_sum]
                exact Finset.sum_congr rfl fun β _ ↦ by simp [rename_monomial]
              rw [hren] at hα
              obtain ⟨β, hβ, hβα⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
              rw [mem_support_iff, coeff_monomial] at hβα
              have hα_eq : Finsupp.mapDomain (Fin.natAdd (a + 1)) β = α := by
                by_contra h; simp [h] at hβα
              rw [← hα_eq]
              have hinj : Function.Injective (Fin.natAdd (a + 1) : Fin r → Fin M) :=
                fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
              have hsum_eq :
                  ∑ j : Fin M, (Finsupp.mapDomain (Fin.natAdd (a + 1)) β) j *
                      (Q j).totalDegree =
                    ∑ k : Fin r, β k * (Q_low k).totalDegree := by
                rw [Fin.sum_univ_add]
                have h0 : ∑ i' : Fin (a + 1),
                    (Finsupp.mapDomain (Fin.natAdd (a + 1)) β) (Fin.castAdd r i') *
                      (Q (Fin.castAdd r i')).totalDegree = 0 := by
                  refine Finset.sum_eq_zero fun i' _ ↦ ?_
                  have hnot : Fin.castAdd r i' ∉
                      Set.range (Fin.natAdd (a + 1) : Fin r → Fin M) := by
                    rintro ⟨k, hk⟩; have := congrArg Fin.val hk; simp at this; omega
                  rw [Finsupp.mapDomain_of_notMem_range β _ hnot, zero_mul]
                rw [h0, zero_add]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
                simp [Finsupp.single_apply, hinj.eq_iff, Q]
              rw [hsum_eq]; exact hG_wt β hβ
        · push Not at hreg_top
          obtain ⟨c, ⟨i₀, hi₀⟩, hbad⟩ := hreg_top
          let S : MvPolynomial σ K := ∑ i : Fin (a + 1), C (c i) * T i
          have hS_hom : S.IsHomogeneous (e + 1) :=
            IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ (hT i).2.C_mul (c i)
          have hex_U :
              ∃ (U : Fin K_add → MvPolynomial σ K) (G_S : MvPolynomial (Fin K_add) K),
                (∀ k, (U k).totalDegree ≤ e ∧ (U k).IsHomogeneous (U k).totalDegree) ∧
                S = aeval U G_S ∧
                ∀ α ∈ G_S.support, ∑ k : Fin K_add, α k * (U k).totalDegree ≤ e + 1 := by
            by_cases he0 : e = 0
            · simp only [he0, ↓reduceIte] at hbad
              have hS0 : S = 0 := by simpa using hbad
              refine ⟨fun _ ↦ 0, 0, fun _ ↦ by simp [isHomogeneous_zero], by simp [hS0],
                fun _ h ↦ by simp at h⟩
            · simp only [he0, ↓reduceIte] at hbad
              have he2 : 2 ≤ e + 1 := by omega
              have hsch := hasSchmidtRankLe_schmidtRank he2 hS_hom
              rw [hasSchmidtRankLe_def] at hsch
              rcases hsch with ⟨s, W, hs_le, hW, hS_sum⟩
              have hs_lt : s < r_top := hs_le.trans_lt (Nat.lt_of_not_le hbad)
              have hW_split : ∀ k : Fin s, ∃ (e_k : ℕ) (A B : MvPolynomial σ K),
                  1 ≤ e_k ∧ e_k < e + 1 ∧ A.IsHomogeneous e_k ∧
                  B.IsHomogeneous (e + 1 - e_k) ∧ W k = A * B :=
                fun k ↦ isSchmidtRankOne_iff.mp (hW k)
              choose e_k A B hek1 hek_lt hA_hom hB_hom hW_eq using hW_split
              let U : Fin K_add → MvPolynomial σ K := fun t ↦
                if ht : t.1 / 2 < s then
                  if t.1 % 2 = 0 then A ⟨t.1 / 2, ht⟩ else B ⟨t.1 / 2, ht⟩
                else 0
              have hU_even (k : Fin s) : U ⟨2 * k.1, by omega⟩ = A k := by
                have hdiv : (2 * k.1) / 2 = k.1 := Nat.mul_div_right k.1 (by omega)
                have hmod : (2 * k.1) % 2 = 0 := Nat.mul_mod_right 2 k.1
                simp only [U, hdiv, k.2, ↓reduceDIte, hmod, ↓reduceIte, Fin.eta]
              have hU_odd (k : Fin s) : U ⟨2 * k.1 + 1, by omega⟩ = B k := by
                have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
                have hmod : (2 * k.1 + 1) % 2 = 1 := by omega
                simp only [U, hdiv, k.2, ↓reduceDIte, hmod, one_ne_zero, ↓reduceIte, Fin.eta]
              let G_S : MvPolynomial (Fin K_add) K :=
                ∑ k : Fin s, X ⟨2 * k.1, by omega⟩ * X ⟨2 * k.1 + 1, by omega⟩
              refine ⟨U, G_S, fun t ↦ ?_, ?_, fun α hα ↦ ?_⟩
              · dsimp only [U]; split_ifs with ht hmod
                · by_cases hA0 : A ⟨t.1 / 2, ht⟩ = 0
                  · rw [hA0]; simp [isHomogeneous_zero]
                  · rw [(hA_hom ⟨t.1 / 2, ht⟩).totalDegree hA0]
                    exact ⟨by have := hek_lt ⟨t.1 / 2, ht⟩; omega, hA_hom ⟨t.1 / 2, ht⟩⟩
                · by_cases hB0 : B ⟨t.1 / 2, ht⟩ = 0
                  · rw [hB0]; simp [isHomogeneous_zero]
                  · rw [(hB_hom ⟨t.1 / 2, ht⟩).totalDegree hB0]
                    exact ⟨by have := hek1 ⟨t.1 / 2, ht⟩; omega, hB_hom ⟨t.1 / 2, ht⟩⟩
                · simp [isHomogeneous_zero]
              · rw [hS_sum, map_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by
                  rw [map_mul, aeval_X, aeval_X, hU_even k, hU_odd k, hW_eq k]
              · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
                let i₁ : Fin K_add := ⟨2 * k.1, by omega⟩
                let i₂ : Fin K_add := ⟨2 * k.1 + 1, by omega⟩
                have hk' : α ∈ ((X i₁ : MvPolynomial (Fin K_add) K) * X i₂).support := hk
                have hα_eq : α = Finsupp.single i₁ 1 + Finsupp.single i₂ 1 := by
                  have hprod : (X i₁ : MvPolynomial (Fin K_add) K) * X i₂ =
                      monomial (Finsupp.single i₁ 1 + Finsupp.single i₂ 1) 1 := by
                    rw [X, X, monomial_mul_monomial, mul_one]
                  rw [hprod, mem_support_iff, coeff_monomial] at hk'
                  by_contra h; simp [Ne.symm h] at hk'
                rw [hα_eq]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
                have hsum_single : ∑ t : Fin K_add,
                    ((if i₁ = t then 1 else 0) + (if i₂ = t then 1 else 0)) * (U t).totalDegree =
                    (U i₁).totalDegree + (U i₂).totalDegree := by
                  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
                    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                rw [hsum_single, hU_even k, hU_odd k]
                have := (hA_hom k).totalDegree_le; have := (hB_hom k).totalDegree_le
                have := hek_lt k; omega
          obtain ⟨U, G_S, hU_prop, hS_eq, hGS_wt⟩ := hex_U
          let T' : Fin a → MvPolynomial σ K := fun i ↦ T (i₀.succAbove i)
          let L' : Fin (m_low + K_add) → MvPolynomial σ K := Fin.append L U
          have hT' : ∀ i, (T' i).totalDegree = e + 1 ∧ (T' i).IsHomogeneous (e + 1) :=
            fun i ↦ hT _
          have hL' : ∀ i, (L' i).totalDegree ≤ e ∧ (L' i).IsHomogeneous (L' i).totalDegree :=
            fun i ↦ Fin.addCases (fun j ↦ by simp [L', hL j]) (fun k ↦ by simp [L', hU_prop k]) i
          obtain ⟨M, Q, hMB, hreg, hQdeg, hT'exp, hL'exp⟩ := hB_rec T' L' hT' hL'
          refine ⟨M, Q, hMB.trans (le_max_right _ _), hreg, hQdeg, fun i ↦ ?_, fun i ↦ ?_⟩
          · by_cases hi : i = i₀
            · rw [hi]
              choose Ψ_U hΨ_U_eq hΨ_U_wt using fun k ↦ hL'exp (Fin.natAdd m_low k)
              choose Ψ_T' hΨ_T'_eq hΨ_T'_wt using hT'exp
              obtain ⟨G_S', hGS'_eq, hGS'_wt⟩ :=
                weighted_deg_aeval_subst hGS_wt (fun k ↦ by simpa [L'] using hΨ_U_eq k)
                  (fun k β hβ ↦ by simpa [L'] using hΨ_U_wt k β hβ)
              have hS_Q : S = aeval Q G_S' := hS_eq.trans hGS'_eq
              have hT_other : (∑ j : Fin a, C (c (i₀.succAbove j)) * T' j) =
                  aeval Q (∑ j : Fin a, C (c (i₀.succAbove j)) * Ψ_T' j) := by
                simp only [map_sum, map_mul, aeval_C, algebraMap_eq]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [← hΨ_T'_eq j]
              have hsplit_S :
                  S = C (c i₀) * T i₀ + ∑ j : Fin a, C (c (i₀.succAbove j)) * T' j := by
                simpa [S, T'] using Fin.sum_univ_succAbove (fun i ↦ C (c i) * T i) i₀
              have hTi0 :
                  T i₀ = C (c i₀)⁻¹ * (S - ∑ j : Fin a, C (c (i₀.succAbove j)) * T' j) := by
                rw [hsplit_S, add_sub_cancel_right, ← mul_assoc, ← map_mul,
                  inv_mul_cancel₀ hi₀, map_one, one_mul]
              let G₀ : MvPolynomial (Fin M) K :=
                C (c i₀)⁻¹ * (G_S' - ∑ j : Fin a, C (c (i₀.succAbove j)) * Ψ_T' j)
              refine ⟨G₀, ?_, fun α hα ↦ ?_⟩
              · simp only [G₀, hTi0, map_mul, aeval_C, algebraMap_eq, map_sub, hS_Q, hT_other]
              · have hα_sub := support_C_mul_subset' (c i₀)⁻¹ _ hα
                rcases Finset.mem_union.mp (support_sub _ _ _ hα_sub) with h1 | h2
                · exact hGS'_wt α h1
                · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
                  exact hΨ_T'_wt j α (support_C_mul_subset' _ _ hj)
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact hT'exp j
          · simpa [L'] using hL'exp (Fin.castAdd K_add i)
    classical
    choose B_aux hB_aux using haux
    refine ⟨(Finset.range (m + 1)).sup (fun a ↦ B_aux a (m - a) R hR), fun {σ K} _ P hP ↦ ?_⟩
    let top := Finset.univ.filter fun i : Fin m ↦ (P i).totalDegree = e + 1
    let low := Finset.univ.filter fun i : Fin m ↦ (P i).totalDegree ≤ e
    have hdisj : Disjoint top low :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by rw [Finset.mem_filter] at h1 h2; omega
    have hunion : top ∪ low = Finset.univ := Finset.ext fun i ↦ by
      simp only [top, low, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; have := (hP i).1; omega
    have hcard_sum : #top + #low = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have htop_le : #top ≤ m := by omega
    have hlow_eq : #low = m - #top := by omega
    let eq_top : Fin #top ≃ top := top.equivFin.symm
    let eq_low : Fin (m - #top) ≃ low := (finCongr hlow_eq.symm).trans low.equivFin.symm
    let T : Fin #top → MvPolynomial σ K := fun j ↦ P (eq_top j).1
    let L : Fin (m - #top) → MvPolynomial σ K := fun j ↦ P (eq_low j).1
    have hT : ∀ j, (T j).totalDegree = e + 1 ∧ (T j).IsHomogeneous (e + 1) := fun j ↦ by
      have hdeg := (Finset.mem_filter.mp (eq_top j).2).2
      refine ⟨hdeg, ?_⟩; rw [← hdeg]; exact (hP (eq_top j).1).2
    have hL : ∀ j, (L j).totalDegree ≤ e ∧ (L j).IsHomogeneous (L j).totalDegree := fun j ↦
      ⟨(Finset.mem_filter.mp (eq_low j).2).2, (hP (eq_low j).1).2⟩
    obtain ⟨M, Q, hMB, hreg, hQdeg, hTexp, hLexp⟩ := hB_aux #top (m - #top) R hR T L hT hL
    have hB_le : B_aux #top (m - #top) R hR ≤
        (Finset.range (m + 1)).sup (fun a ↦ B_aux a (m - a) R hR) :=
      Finset.le_sup (f := fun a ↦ B_aux a (m - a) R hR) (Finset.mem_range.mpr (by omega))
    refine ⟨M, Q, hMB.trans hB_le, hreg, hQdeg, fun i ↦ ?_⟩
    by_cases hi : (P i).totalDegree = e + 1
    · obtain ⟨G, hG_eq, hG_wt⟩ :=
        hTexp (eq_top.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      exact ⟨G, by simpa [T] using hG_eq, hi ▸ hG_wt⟩
    · obtain ⟨G, hG_eq, hG_wt⟩ := hLexp (eq_low.symm
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := (hP i).1; omega⟩⟩)
      exact ⟨G, by simpa [L] using hG_eq, by simpa [L] using hG_wt⟩

/-- **Constructive Schmidt-rank polynomial regularization**: for every `d ≥ 1`, `m : ℕ`, and
monotone rank schedule `R : ℕ → ℕ`, there exists a uniform bound `B = B(d, m, R)` (independent of
the finite variable type `σ` and the field `K`) such that every `m`-tuple `P` of polynomials of
total degree at most `d` factors over an `R`-Schmidt-regular tuple `Q` of `M ≤ B` homogeneous
polynomials of degrees in `[1, d]` with weighted-degree preservation. -/
theorem exists_schmidtRegular_tuple {d : ℕ} (_hd : 1 ≤ d) (m : ℕ) (R : ℕ → ℕ)
    (hR : Monotone R) :
    ∃ B : ℕ, ∀ {σ K : Type*} [Fintype σ] [Field K]
      (P : Fin m → MvPolynomial σ K), (∀ i, (P i).totalDegree ≤ d) →
      ∃ (M : ℕ) (Q : Fin M → MvPolynomial σ K),
        M ≤ B ∧ IsSchmidtRegularTuple R Q ∧ (∀ j, (Q j).totalDegree ≤ d) ∧
        (∀ i, ∃ G : MvPolynomial (Fin M) K,
          P i = MvPolynomial.aeval Q G ∧
          ∀ α ∈ G.support, ∑ j : Fin M, α j * (Q j).totalDegree ≤ (P i).totalDegree) := by
  classical
  obtain ⟨B, hB⟩ := exists_schmidtRegular_homog d R hR (m * d)
  refine ⟨B, fun {σ K} _ _ P hP ↦ ?_⟩
  let P_hom : Fin (m * d) → MvPolynomial σ K := fun t ↦
    homogeneousComponent ((finProdFinEquiv.symm t).2.1 + 1) (P (finProdFinEquiv.symm t).1)
  have hP_hom : ∀ t, (P_hom t).totalDegree ≤ d ∧ (P_hom t).IsHomogeneous (P_hom t).totalDegree :=
    fun t ↦ by
      dsimp only [P_hom]
      refine ⟨?_, isHomogeneous_totalDegree_self_of_homogeneousComponent _ _⟩
      by_cases h0 : homogeneousComponent ((finProdFinEquiv.symm t).2.1 + 1)
          (P (finProdFinEquiv.symm t).1) = 0
      · rw [h0]; simp
      · rw [(homogeneousComponent_isHomogeneous ((finProdFinEquiv.symm t).2.1 + 1)
          (P (finProdFinEquiv.symm t).1)).totalDegree h0]
        exact (finProdFinEquiv.symm t).2.2
  obtain ⟨M, Q, hMB, hreg, hQdeg, hhom_exp⟩ := hB P_hom hP_hom
  refine ⟨M, Q, hMB, hreg, hQdeg, fun i ↦ ?_⟩
  choose G_hom hG_eq hG_wt using hhom_exp
  let G : MvPolynomial (Fin M) K :=
    C ((P i).coeff 0) + ∑ e : Fin d, G_hom (finProdFinEquiv (i, e))
  refine ⟨G, ?_, fun α hα ↦ ?_⟩
  · have hsum_hc : P i = C ((P i).coeff 0) +
        ∑ e : Fin d, homogeneousComponent (e.1 + 1) (P i) := by
      have hsum_full : ∑ k ∈ Finset.range (d + 1), homogeneousComponent k (P i) = P i := by
        have hsub : Finset.range ((P i).totalDegree + 1) ⊆ Finset.range (d + 1) :=
          Finset.range_mono (Nat.add_le_add_right (hP i) 1)
        rw [← Finset.sum_subset hsub]
        · exact sum_homogeneousComponent (P i)
        · intro k hk hkn; rw [Finset.mem_range] at hk hkn; ext α
          rw [coeff_homogeneousComponent]; simp only [AddMonoidAlgebra.coeff_zero]
          split_ifs with hdeg
          · have hdeg' : ∑ i ∈ α.support, α i = k := hdeg
            exact coeff_eq_zero_of_totalDegree_lt (by omega)
          · rfl
      have h0 : homogeneousComponent 0 (P i) = C ((P i).coeff 0) := by
        ext α; rw [coeff_homogeneousComponent, coeff_C]
        by_cases hα0 : α = 0
        · subst hα0; simp
        · have hdeg : α.degree ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using hα0
          simp [hdeg, Ne.symm hα0]
      conv_lhs => rw [← hsum_full, Finset.sum_range_succ', h0, add_comm]
      congr 1; rw [← Fin.sum_univ_eq_sum_range]
    conv_lhs => rw [hsum_hc]
    simp only [G, map_add, map_sum, aeval_C, algebraMap_eq]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hcomp := hG_eq (finProdFinEquiv (i, e))
    have hPhom_eq : P_hom (finProdFinEquiv (i, e)) = homogeneousComponent (e.1 + 1) (P i) := by
      dsimp only [P_hom]; rw [finProdFinEquiv.symm_apply_apply]
    rwa [hPhom_eq] at hcomp
  · rcases Finset.mem_union.mp (support_add hα) with hC | hsum
    · have hα0 : α = 0 := by
        by_cases hc : (P i).coeff 0 = 0
        · simp [hc] at hC
        · simpa [support_C, hc] using hC
      subst hα0; simp
    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsum)
      have h1 := hG_wt (finProdFinEquiv (i, e)) α he
      have hPhom_eq : P_hom (finProdFinEquiv (i, e)) = homogeneousComponent (e.1 + 1) (P i) := by
        dsimp only [P_hom]; rw [finProdFinEquiv.symm_apply_apply]
      rw [hPhom_eq] at h1
      exact h1.trans (totalDegree_homogeneousComponent_le (e.1 + 1) (P i))

/-- **Bias-rank equidistribution regularization**: over a finite field `F` with nontrivial additive
character `ψ` satisfying `HighBiasSchmidtHyp ψ d`, any `m`-tuple of polynomials of degree `≤ d`
(`d ≥ 1`) factors over a `r₀`-Schmidt-regular tuple `Q` of uniformly bounded size `M ≤ B'` whose
fiber distribution `tupleFiberProb Q v` is within `η` of uniform `|F| ^ (-M)`. -/
theorem exists_equidist_regular_tuple_of_biasRank {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (hd : 1 ≤ d)
    (hhyp : HighBiasSchmidtHyp ψ d) (m r₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ B' : ℕ, ∀ (n : ℕ) (P : Fin m → MvPolynomial (Fin n) F),
      (∀ i, (P i).totalDegree ≤ d) →
      ∃ (M : ℕ) (Q : Fin M → MvPolynomial (Fin n) F),
        M ≤ B' ∧ IsSchmidtRegularTuple (fun _ ↦ r₀) Q ∧ (∀ j, (Q j).totalDegree ≤ d) ∧
        (∀ i, ∃ G : MvPolynomial (Fin M) F,
          P i = MvPolynomial.aeval Q G ∧
          ∀ α ∈ G.support, ∑ j : Fin M, α j * (Q j).totalDegree ≤ (P i).totalDegree) ∧
        ∀ v : Fin M → F,
          |tupleFiberProb Q v - ((Fintype.card F : ℝ) ^ M)⁻¹| ≤ η := by
  classical
  let H_fn : ℕ → ℕ := fun e ↦
    if h : 2 ≤ e ∧ e ≤ d then Classical.choose (hhyp e h.1 h.2 η hη) else 0
  let r_req : ℕ := max r₀ (1 + (Finset.range (d + 1)).sup H_fn)
  let R : ℕ → ℕ := fun _ ↦ r_req
  obtain ⟨B', hB'⟩ := exists_schmidtRegular_tuple hd m R (fun _ _ _ ↦ le_rfl)
  refine ⟨B', fun n P hP ↦ ?_⟩
  obtain ⟨M, Q, hMB, hreg, hQdeg, hP_rep⟩ := hB' P hP
  have hreg_r0 : IsSchmidtRegularTuple (fun _ ↦ r₀) Q :=
    ⟨hreg.1, hreg.2.1, fun e he c hc hne ↦ (le_max_left _ _).trans (hreg.2.2 e he c hc hne)⟩
  have hbias : ∀ a : Fin M → F, a ≠ 0 → ‖polyBias ψ (∑ j, C (a j) * Q j)‖ ≤ η := by
    intro a ha
    let S : MvPolynomial (Fin n) F := ∑ j : Fin M, C (a j) * Q j
    let J : Finset (Fin M) := Finset.univ.filter fun j ↦ a j ≠ 0
    have hJ_ne : J.Nonempty := by
      by_contra hJ0; rw [Finset.not_nonempty_iff_eq_empty] at hJ0; apply ha; ext j
      by_contra hj0; have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
      rw [hJ0] at hj_mem; exact Finset.notMem_empty j hj_mem
    obtain ⟨j₀, hj₀, hj₀_sup⟩ := J.exists_mem_eq_sup hJ_ne (fun j ↦ (Q j).totalDegree)
    let e₀ : ℕ := J.sup fun j ↦ (Q j).totalDegree
    have he₀_eq : e₀ = (Q j₀).totalDegree := hj₀_sup
    have he₀_ge1 : 1 ≤ e₀ := he₀_eq ▸ (hreg.1 j₀).1
    have he₀_le_d : e₀ ≤ d := he₀_eq ▸ hQdeg j₀
    have hS_deg : S.totalDegree ≤ e₀ := by
      refine totalDegree_finsetSum_le fun j _ ↦ ?_
      by_cases haj : a j = 0
      · simp [haj]
      · exact (totalDegree_mul _ _).trans (by
          simp only [totalDegree_C, zero_add]
          exact Finset.le_sup (f := fun j ↦ (Q j).totalDegree)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩))
    by_cases he₀1 : e₀ = 1
    · have ha_deg : ∀ j : Fin M, a j ≠ 0 → (Q j).totalDegree = 1 := fun j haj ↦ by
        have h1 : 1 ≤ (Q j).totalDegree := (hreg.1 j).1
        have h2 : (Q j).totalDegree ≤ e₀ := Finset.le_sup (f := fun j ↦ (Q j).totalDegree)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩)
        omega
      have hS_ne : S ≠ 0 := fun hS0 ↦ ha (funext (hreg.2.1 a ha_deg hS0))
      have hS_hom : S.IsHomogeneous 1 := by
        refine IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
        by_cases haj : a j = 0
        · simp [haj, isHomogeneous_zero]
        · exact ((ha_deg j haj) ▸ (hreg.1 j).2).C_mul (a j)
      rw [polyBias_of_isHomogeneous_one_ne_zero hψ hS_hom hS_ne, norm_zero]; exact hη.le
    · have he₀_ge2 : 2 ≤ e₀ := by omega
      let c : Fin M → F := fun j ↦ if (Q j).totalDegree = e₀ then a j else 0
      have hc_deg : ∀ j : Fin M, c j ≠ 0 → (Q j).totalDegree = e₀ := fun j hcj ↦ by
        dsimp only [c] at hcj; by_contra h; simp [h] at hcj
      have hc_ne : ∃ j : Fin M, c j ≠ 0 :=
        ⟨j₀, by simp [c, he₀_eq.symm, (Finset.mem_filter.mp hj₀).2]⟩
      have hhc_eq : homogeneousComponent e₀ S = ∑ j : Fin M, C (c j) * Q j := by
        simp only [S, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [c]
        by_cases hdegj : (Q j).totalDegree = e₀
        · have hterm := (hdegj ▸ (hreg.1 j).2).C_mul (a j)
          simp only [hdegj, ↓reduceIte]; ext α; rw [coeff_homogeneousComponent]
          split_ifs with hα
          · rfl
          · exact (hterm.coeff_eq_zero hα).symm
        · have hterm := (hreg.1 j).2.C_mul (a j)
          simp only [hdegj, ↓reduceIte, map_zero, zero_mul]; ext α
          rw [coeff_homogeneousComponent]; simp only [AddMonoidAlgebra.coeff_zero]
          split_ifs with hα
          · exact hterm.coeff_eq_zero (by omega)
          · rfl
      have hrk_ge : r_req ≤ schmidtRank e₀ (homogeneousComponent e₀ S) :=
        hhc_eq ▸ hreg.2.2 e₀ he₀_ge2 c hc_deg hc_ne
      by_contra hlt; push Not at hlt
      have hrk_le : schmidtRank e₀ (homogeneousComponent e₀ S) ≤ H_fn e₀ := by
        have hH_eq : H_fn e₀ = Classical.choose (hhyp e₀ he₀_ge2 he₀_le_d η hη) := by
          simp [H_fn, he₀_ge2, he₀_le_d]
        rw [hH_eq]
        exact Classical.choose_spec (hhyp e₀ he₀_ge2 he₀_le_d η hη) n S hS_deg hlt.le
      have hH_le_sup : H_fn e₀ ≤ (Finset.range (d + 1)).sup H_fn :=
        Finset.le_sup (Finset.mem_range.mpr (by omega))
      omega
  refine ⟨M, Q, hMB, hreg_r0, hQdeg, hP_rep, fun v ↦ ?_⟩
  have hfib := tupleFiberProb_sub_inv_pow_le hψ hbias v
  have hq_nonneg : 0 ≤ ((Fintype.card F : ℝ) ^ M)⁻¹ := by positivity
  nlinarith

/-! ### 4. Concrete Non-Degenerate Witness -/

/-- Non-degenerate witness for `IsSchmidtRegularTuple`: `![X 0, X 0 ^ 2 + X 1 ^ 2]` over `ℚ`
is `(fun _ ↦ 2)`-Schmidt-regular. -/
example :
    IsSchmidtRegularTuple (fun _ ↦ 2)
      (![(X 0 : MvPolynomial (Fin 2) ℚ), X 0 ^ 2 + X 1 ^ 2] :
        Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  let Q : Fin 2 → MvPolynomial (Fin 2) ℚ := ![(X 0 : MvPolynomial (Fin 2) ℚ), X 0 ^ 2 + X 1 ^ 2]
  let P2 : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 ^ 2
  have hP2_hom : P2.IsHomogeneous 2 := by
    simpa [P2, sq] using ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 0)).add
      ((isHomogeneous_X ℚ 1).mul (isHomogeneous_X ℚ 1))
  have hP2_ne : P2 ≠ 0 := fun h ↦ by simpa [P2] using congrArg (eval ![1, 0]) h
  have hP2_deg : P2.totalDegree = 2 := hP2_hom.totalDegree hP2_ne
  have hX0_deg : (X 0 : MvPolynomial (Fin 2) ℚ).totalDegree = 1 := totalDegree_X 0
  have eval_one_one : ∀ A : MvPolynomial (Fin 2) ℚ, A.IsHomogeneous 1 →
      eval ![1, 1] A = eval ![1, 0] A + eval ![0, 1] A := fun A hA ↦ by
    rw [eval_eq', eval_eq', eval_eq', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg : (Finsupp.weight 1) α = 1 := hA (mem_support_iff.mp hα)
    have hsum : α 0 + α 1 = 1 := by
      rw [← Fin.sum_univ_two (fun i ↦ α i),
        ← Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)]
      simpa [Finsupp.weight_apply] using hdeg
    rw [← mul_add]; congr 1
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases (by omega : (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1]
  have hnot1 : ¬ HasSchmidtRankLe 2 P2 1 := by
    intro hle1; rw [hasSchmidtRankLe_def] at hle1
    rcases hle1 with ⟨m, S, hm, hS, hP⟩
    have hm1 : m = 1 := by
      by_contra hne
      have hm0 : m = 0 := by omega
      subst hm0; simpa [P2] using congrArg (eval ![1, 0]) hP
    subst hm1
    have hP1 : IsSchmidtRankOne 2 P2 := by rw [show P2 = S 0 by simpa using hP]; exact hS 0
    rcases isSchmidtRankOne_iff.mp hP1 with ⟨e, A, B, h1e, hed, hA, hB, hmul⟩
    have he1 : e = 1 := by omega
    subst he1
    set a := eval ![1, 0] A; set b := eval ![0, 1] A
    set c := eval ![1, 0] B; set d := eval ![0, 1] B
    have hev10 : (1 : ℚ) = a * c := by simpa [P2, a, c] using congrArg (eval ![1, 0]) hmul
    have hev01 : (1 : ℚ) = b * d := by simpa [P2, b, d] using congrArg (eval ![0, 1]) hmul
    have hev11 : (2 : ℚ) = (a + b) * (c + d) := by
      have h := congrArg (eval ![1, 1]) hmul
      rw [map_mul, eval_one_one A hA, eval_one_one B (by simpa using hB)] at h
      have hP11 : eval ![1, 1] P2 = 2 := by norm_num [P2]
      rwa [hP11] at h
    have hlin : a * d + b * c = 0 := by linarith
    have hsq : (a * d) ^ 2 + (b * c) ^ 2 = -2 := by nlinarith [hev10, hev01, hlin]
    nlinarith [sq_nonneg (a * d), sq_nonneg (b * c)]
  have hP2_rk : 2 ≤ schmidtRank 2 P2 := by
    by_contra hlt; exact hnot1 ((schmidtRank_le_iff le_rfl hP2_hom).mp (by omega))
  refine ⟨fun j ↦ ?_, fun c hc hsum j ↦ ?_, fun e he c hc hne ↦ ?_⟩
  · fin_cases j
    · simpa [Q, hX0_deg] using isHomogeneous_X ℚ 0
    · simpa [Q, P2, hP2_deg] using hP2_hom
  · have hc1 : c 1 = 0 := by
      by_contra h1; have hdeg := hc 1 h1; simp [P2, hP2_deg] at hdeg
    have hc0 : c 0 = 0 := by
      have h0 : C (c 0) * (X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by
        simpa [Q, Fin.sum_univ_two, hc1] using hsum
      simpa using congrArg (eval ![1, 0]) h0
    fin_cases j <;> simp [hc0, hc1]
  · have he2 : e = 2 := by
      rcases hne with ⟨j₀, hj₀⟩; have hdeg := hc j₀ hj₀
      fin_cases j₀
      · simp [hX0_deg] at hdeg; omega
      · simpa [Q, P2, hP2_deg] using hdeg.symm
    subst he2
    have hc0 : c 0 = 0 := by
      by_contra h0; have hdeg := hc 0 h0; simp [hX0_deg] at hdeg
    have hc1 : c 1 ≠ 0 := by
      rcases hne with ⟨j₀, hj₀⟩
      fin_cases j₀
      · exact absurd hc0 hj₀
      · exact hj₀
    have hsum_eq : (∑ j : Fin 2, C (c j) * Q j) = c 1 • P2 := by
      simp only [Q, P2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hc0, map_zero, zero_mul, zero_add, smul_eq_C_mul]
    rw [hsum_eq, schmidtRank_smul_eq hc1 P2]
    exact hP2_rk

end Regularization

end PaperLib.Combinatorics.PolynomialRank
