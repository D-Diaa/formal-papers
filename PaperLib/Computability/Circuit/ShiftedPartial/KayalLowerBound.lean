/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.Design.NisanWigderson
public import PaperLib.Computability.Circuit.ShiftedPartial.Basic
public import PaperLib.Computability.Circuit.ShiftedPartial.DepthFourBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kayal's Sum-of-Powers Lower Bound and Characteristic-Free Depth-Four Lower Bounds

This module proves characteristic-free lower bounds on the shifted partial derivative dimension
`shiftedPartialDim` for multilinear Nisan–Wigderson design polynomials `nwDesignPoly`, and combines
them with the upper bounds of `DepthFourBound` and finite-field designs from `NisanWigderson`
to obtain:

1. **Kayal's exponential lower bound** for sums of powers of bounded-degree polynomials over any
   field (`kayal_sum_pow_lower_bound`).
2. **Explicit depth-four `ΣΠΣΠ^{[t]}` lower bounds** for sums of products, unbounded-fan-in
   `SPFormula`s of `productDepth ≤ 2`, and `LaurentSeries` border approximations
   (`nwDesignPoly_sigmaPiSigmaPi_lower_bound`, `nwDesignPoly_spFormula_depth4_lower_bound`,
   `nwDesignPoly_border_spFormula_depth4_lower_bound`).
3. **Asymptotic superpolynomial and subexponential depth-four lower bounds** over every field
   (`eventually_pow_lt_spFormula_depth4_nwDesignPoly`,
   `eventually_two_pow_le_spFormula_depth4_nwDesignPoly`).

## Main definitions

* `PaperLib.Computability.Circuit.nwDesignPoly`: the multilinear Nisan–Wigderson design
  polynomial `∑ u ∈ U, C (c u) * ∏ i ∈ S u, X i`.

## Main results

* `PaperLib.Computability.Circuit.hasseDeriv_indicator_nwDesignPoly`: isolating a single design
  block via a divided-power Hasse derivative of order `k ≥ r` without factorial prefactors.
* `PaperLib.Computability.Circuit.nwDesignPoly_shiftedPartialDim_ge`: monomial-distance lower
  bound `2 * Γ_{k, ℓ}(nwDesignPoly S U c) ≥ m * choose (n + ℓ) n`.
* `PaperLib.Computability.Circuit.choose_add_sub_mul_pow_le`,
  `PaperLib.Computability.Circuit.choose_add_add_mul_pow_le`,
  `PaperLib.Computability.Circuit.pow_succ_ge_two_mul`,
  `PaperLib.Computability.Circuit.pow_le_three_mul`: elementary natural-number binomial ratio
  estimates.
* `PaperLib.Computability.Circuit.kayal_sum_pow_lower_bound`: Kayal's exponential lower bound
  for sums of powers of degree-`≤ t` polynomials.
* `PaperLib.Computability.Circuit.nwDesignPoly_sigmaPiSigmaPi_lower_bound`,
  `PaperLib.Computability.Circuit.nwDesignPoly_spFormula_depth4_lower_bound`,
  `PaperLib.Computability.Circuit.nwDesignPoly_border_spFormula_depth4_lower_bound`,
  `PaperLib.Computability.Circuit.eventually_pow_lt_spFormula_depth4_nwDesignPoly`,
  `PaperLib.Computability.Circuit.eventually_two_pow_le_spFormula_depth4_nwDesignPoly`: explicit
  and asymptotic depth-four `ΣΠΣΠ^{[t]}` lower bounds valid in every characteristic.

## References

* N. Kayal, *An exponential lower bound for the sum of powers of bounded degree polynomials*,
  ECCC TR12-081, 2012.
* A. Gupta, P. Kamath, N. Kayal, and R. Saptharishi, *Approaching the chasm at depth four*,
  J. ACM 63 (2016), no. 4, Art. 33.
* X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science, Now Publishers, 2010,
  `doi:10.1561/9781601984814`.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial Cslib.Circuits.Arithmetic PaperLib.Combinatorics
open scoped LaurentSeries

/-! ### 1. Nisan–Wigderson Design Polynomials and Lower Bound on `Γ_{k, ℓ}` -/

section NWDesignPoly

/-- The multilinear Nisan–Wigderson design polynomial
`P_{S, U, c}(x) = ∑ u ∈ U, C (c u) * ∏ i ∈ S u, X i` attached to a block family
`S : ι → Finset σ`, index set `U : Finset ι`, and coefficients `c : ι → R`. -/
@[expose] noncomputable def nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    (S : ι → Finset σ) (U : Finset ι) (c : ι → R) : MvPolynomial σ R :=
  ∑ u ∈ U, MvPolynomial.C (c u) * ∏ i ∈ S u, MvPolynomial.X i

/-- Definitional expansion of `nwDesignPoly`. -/
theorem nwDesignPoly_def {R : Type*} [CommSemiring R] {σ ι : Type*}
    (S : ι → Finset σ) (U : Finset ι) (c : ι → R) :
    nwDesignPoly S U c = ∑ u ∈ U, MvPolynomial.C (c u) * ∏ i ∈ S u, MvPolynomial.X i := rfl

private lemma prod_X_eq_monomial {R : Type*} [CommSemiring R] {σ : Type*}
    (B : Finset σ) :
    (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ B, Finsupp.single i 1) (1 : R) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      ← pow_one (MvPolynomial.X a : MvPolynomial σ R), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma sum_single_one_apply {σ : Type*} [DecidableEq σ] (B : Finset σ) (x : σ) :
    (∑ i ∈ B, Finsupp.single i 1) x = if x ∈ B then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hxa : x = a
    · subst hxa
      simp [ha]
    · simp [hxa]

private lemma sum_single_one_degree {σ : Type*} (B : Finset σ) :
    (∑ i ∈ B, Finsupp.single i 1).degree = B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, map_add, ih]
    simp [add_comm]

private lemma totalDegree_prod_X_le {R : Type*} [CommSemiring R] {σ : Type*} (B : Finset σ) :
    (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial σ R)).totalDegree ≤ B.card := by
  classical
  rw [prod_X_eq_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  change (∑ i ∈ B, Finsupp.single i 1).degree ≤ B.card
  rw [sum_single_one_degree]

/-- When every block `S u` for `u ∈ U` has cardinality `d`, `nwDesignPoly S U c` is homogeneous
of degree `d`. -/
theorem isHomogeneous_nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    {S : ι → Finset σ} {U : Finset ι} (c : ι → R) {d : ℕ}
    (hcard : ∀ u ∈ U, (S u).card = d) :
    (nwDesignPoly S U c).IsHomogeneous d := by
  classical
  rw [nwDesignPoly_def]
  have hsum : ∀ (t : Finset ι) (g : ι → MvPolynomial σ R),
      (∀ u ∈ t, (g u).IsHomogeneous d) → (∑ u ∈ t, g u).IsHomogeneous d := by
    intro t g hg
    induction t using Finset.induction_on with
    | empty => simp [MvPolynomial.isHomogeneous_zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).add
        (ih fun u hu ↦ hg u (Finset.mem_insert_of_mem hu))
  have hprod_len : ∀ T : Finset σ,
      (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ R)).IsHomogeneous T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using (MvPolynomial.isHomogeneous_C (σ := σ) (1 : R))
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact (MvPolynomial.isHomogeneous_X R a).mul ih
  refine hsum U _ fun u hu ↦ ?_
  have hprod : (∏ i ∈ S u, (MvPolynomial.X i : MvPolynomial σ R)).IsHomogeneous d :=
    hcard u hu ▸ hprod_len (S u)
  simpa using (MvPolynomial.isHomogeneous_C (σ := σ) (c u)).mul hprod

/-- When every block `S u` for `u ∈ U` has cardinality at most `d`, `nwDesignPoly S U c` has
total degree at most `d`. -/
theorem totalDegree_nwDesignPoly_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    {S : ι → Finset σ} {U : Finset ι} (c : ι → R) {d : ℕ}
    (hcard : ∀ u ∈ U, (S u).card ≤ d) :
    (nwDesignPoly S U c).totalDegree ≤ d := by
  classical
  rw [nwDesignPoly_def]
  have hsum : ∀ (t : Finset ι) (g : ι → MvPolynomial σ R),
      (∑ u ∈ t, g u).totalDegree ≤ t.sup fun u ↦ (g u).totalDegree := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
  refine (hsum U _).trans (Finset.sup_le fun u hu ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_prod_X_le (S u)).trans (hcard u hu)

private lemma hasseDeriv_indicator_prod_X {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (A B : Finset σ) :
    MvPolynomial.hasseDeriv (∑ i ∈ A, Finsupp.single i 1)
        (∏ j ∈ B, (MvPolynomial.X j : MvPolynomial σ R)) =
      if A ⊆ B then ∏ j ∈ B \ A, (MvPolynomial.X j : MvPolynomial σ R) else 0 := by
  rw [prod_X_eq_monomial, MvPolynomial.hasseDeriv_monomial]
  by_cases hAB : A ⊆ B
  · simp only [hAB, ↓reduceIte]
    have hsub : (∑ j ∈ B, Finsupp.single j 1) - (∑ i ∈ A, Finsupp.single i 1) =
        ∑ j ∈ B \ A, Finsupp.single j 1 := by
      ext x
      rw [Finsupp.tsub_apply, sum_single_one_apply, sum_single_one_apply, sum_single_one_apply]
      by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A
      · simp [hxB, hxA]
      · simp [hxB, hxA]
      · exact False.elim (hxB (hAB hxA))
      · simp [hxB, hxA]
    have hcoeff : ((∑ i ∈ A, Finsupp.single i 1).prod fun j k ↦
        ((∑ i ∈ B, Finsupp.single i 1) j).choose k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hiA : i ∈ A := by
        by_contra hni
        have h0 : (∑ j ∈ A, Finsupp.single j 1) i = 0 := by
          simp [sum_single_one_apply, hni]
        exact Finsupp.mem_support_iff.mp hi h0
      simp [sum_single_one_apply, hiA, hAB hiA]
    rw [hsub, hcoeff, Nat.cast_one, one_mul, prod_X_eq_monomial]
  · simp only [hAB, ↓reduceIte]
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hAB
    have ha_supp : a ∈ (∑ i ∈ A, Finsupp.single i 1).support := by
      simp [Finsupp.mem_support_iff, sum_single_one_apply, haA]
    have hcoeff0 : ((∑ i ∈ A, Finsupp.single i 1).prod fun j k ↦
        ((∑ i ∈ B, Finsupp.single i 1) j).choose k) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero ha_supp ?_
      simp [sum_single_one_apply, haA, haB]
    rw [hcoeff0, Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero]

/-- **Block-isolation identity**: for a `(d, r)`-Nisan–Wigderson design `S`, if `A ⊆ S u` has
cardinality at least `r`, then `hasseDeriv (∑ i ∈ A, single i 1) (nwDesignPoly S U c)` annihilates
every other block `v ≠ u` and yields `C (c u) * ∏ j ∈ S u \ A, X j` over every commutative
semiring `R` (regardless of characteristic). -/
theorem hasseDeriv_indicator_nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    [DecidableEq σ] {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d r : ℕ}
    (hS : IsNWDesign S d r) {u : ι} (hu : u ∈ U) {A : Finset σ}
    (hAu : A ⊆ S u) (hAr : r ≤ A.card) :
    MvPolynomial.hasseDeriv (∑ i ∈ A, Finsupp.single i 1) (nwDesignPoly S U c) =
      MvPolynomial.C (c u) * ∏ j ∈ S u \ A, MvPolynomial.X j := by
  classical
  rw [nwDesignPoly_def, map_sum]
  rw [Finset.sum_eq_single u]
  · simp only [← MvPolynomial.smul_eq_C_mul, map_smul]
    rw [hasseDeriv_indicator_prod_X]
    simp [hAu]
  · intro v _ hvu
    simp only [← MvPolynomial.smul_eq_C_mul, map_smul]
    have hnot : ¬ (A ⊆ S v) := by
      intro hAv
      have hsub : A ⊆ S u ∩ S v := Finset.subset_inter hAu hAv
      have hlt : (S u ∩ S v).card < r := hS.card_inter_lt hvu.symm
      have hle := Finset.card_le_card hsub
      omega
    rw [hasseDeriv_indicator_prod_X]
    simp [hnot]
  · intro hnu; exact False.elim (hnu hu)

private lemma biUnion_card_lower_bound {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (M : ι → Finset α) (C B : ℕ) (hC : ∀ u ∈ s, (M u).card = C)
    (hB : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (M u ∩ M v).card ≤ B) :
    2 * s.card * C ≤ 2 * (s.biUnion M).card + s.card * (s.card - 1) * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hC' : ∀ u ∈ s, (M u).card = C := fun u hu ↦ hC u (Finset.mem_insert_of_mem hu)
    have hB' : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (M u ∩ M v).card ≤ B := fun u hu v hv huv ↦
      hB u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv
    have hih := ih hC' hB'
    have hinter : (M a ∩ s.biUnion M).card ≤ s.card * B := by
      have heq : M a ∩ s.biUnion M = s.biUnion fun v ↦ M a ∩ M v := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, v, hv, h2⟩ ↦ ⟨v, hv, h1, h2⟩, fun ⟨v, hv, h1, h2⟩ ↦ ⟨h1, v, hv, h2⟩⟩
      rw [heq]
      calc
        (s.biUnion fun v ↦ M a ∩ M v).card
          ≤ ∑ v ∈ s, (M a ∩ M v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ s, B := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hav : a ≠ v := fun h ↦ ha (h ▸ hv)
            exact hB a (Finset.mem_insert_self a s) v (Finset.mem_insert_of_mem hv) hav
        _ = s.card * B := by simp [Finset.sum_const, smul_eq_mul]
    have hunion : (M a).card + (s.biUnion M).card ≤
        ((insert a s).biUnion M).card + (M a ∩ s.biUnion M).card := by
      rw [Finset.biUnion_insert]
      exact (Finset.card_union_add_card_inter (M a) (s.biUnion M)).symm.le
    have hMa : (M a).card = C := hC a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha]
    have hcalc : s.card * (s.card - 1) + 2 * s.card = (s.card + 1) * s.card := by
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · zify [hpos]; ring
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- **Nisan–Wigderson monomial-distance lower bound on `Γ_{k, ℓ}`**:
for any field `F`, finite variable type `σ` of cardinality `n`, `(d, r)`-design `S`,
index subset `U` with `c u ≠ 0` for all `u ∈ U`, `1 ≤ r ≤ k`, `k + r ≤ d + 1`, `Δ = d - k - r + 1`,
and `m ≤ U.card` satisfying `m * choose (n + ℓ - Δ) n ≤ choose (n + ℓ) n` (when `Δ ≤ ℓ`),
we have `m * choose (n + ℓ) n ≤ 2 * shiftedPartialDim F k ℓ (nwDesignPoly S U c)`. -/
theorem nwDesignPoly_shiftedPartialDim_ge {F : Type*} [Field F] {σ ι : Type*} [Fintype σ]
    {S : ι → Finset σ} {U : Finset ι} {c : ι → F} {d r k ℓ m : ℕ}
    (hS : IsNWDesign S d r) (hc : ∀ u ∈ U, c u ≠ 0)
    (hr : 1 ≤ r) (hrk : r ≤ k) (hkr : k + r ≤ d + 1) (hmU : m ≤ U.card)
    (hcond : d + 1 - k - r ≤ ℓ →
      m * Nat.choose (Fintype.card σ + ℓ - (d + 1 - k - r)) (Fintype.card σ) ≤
        Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ)) :
    m * Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ) ≤
      2 * shiftedPartialDim F k ℓ (nwDesignPoly S U c) := by
  classical
  let n := Fintype.card σ
  let Δ := d + 1 - k - r
  have hkd : k ≤ d := by omega
  obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq hmU
  have hA_ex : ∀ u : ι, ∃ A : Finset σ, (u ∈ U' → A ⊆ S u ∧ A.card = k) := by
    intro u
    by_cases hu : u ∈ U'
    · have hle : k ≤ (S u).card := by rw [hS.card_eq u]; exact hkd
      obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hle
      exact ⟨A, fun _ ↦ ⟨hAS, hAc⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hu h)⟩
  choose A hA using hA_ex
  let T : ι → Finset σ := fun u ↦ S u \ A u
  let Bset : Finset (σ →₀ ℕ) :=
    (Finset.range (ℓ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
  have hBset_card : Bset.card = Nat.choose (n + ℓ) n := by
    simpa [Bset, n] using card_biUnion_finsuppAntidiag (σ := σ) ℓ
  let indT : ι → (σ →₀ ℕ) := fun u ↦ ∑ j ∈ T u, Finsupp.single j 1
  let M : ι → Finset (σ →₀ ℕ) := fun u ↦ Bset.image fun β ↦ β + indT u
  have hM_card : ∀ u : ι, (M u).card = Nat.choose (n + ℓ) n := fun u ↦ by
    rw [← hBset_card]
    exact Finset.card_image_of_injective Bset (add_left_injective (indT u))
  have hM_mem : ∀ u ∈ U', ∀ δ ∈ M u,
      MvPolynomial.monomial δ (1 : F) ∈ shiftedPartialSpace F k ℓ (nwDesignPoly S U c) := by
    intro u hu δ hδ
    obtain ⟨β, hβB, rfl⟩ := Finset.mem_image.mp hδ
    have hβ_deg : β.degree ≤ ℓ := by
      obtain ⟨e, he, heq⟩ := Finset.mem_biUnion.mp hβB
      rw [Finset.mem_finsuppAntidiag] at heq
      rw [Finsupp.degree_eq_sum, heq.1]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hAu := (hA u hu).1
    have hAc := (hA u hu).2
    have hderiv := hasseDeriv_indicator_nwDesignPoly (R := F) (c := c) hS
      (hU'U hu) hAu (hrk.trans_eq hAc.symm)
    have hcu : c u ≠ 0 := hc u (hU'U hu)
    have hsp_mem : MvPolynomial.monomial β (1 : F) *
        MvPolynomial.hasseDeriv (∑ i ∈ A u, Finsupp.single i 1) (nwDesignPoly S U c) ∈
        shiftedPartialSpace F k ℓ (nwDesignPoly S U c) :=
      monomial_mul_hasseDeriv_mem_shiftedPartialSpace (nwDesignPoly S U c)
        (by rw [sum_single_one_degree, hAc]) hβ_deg
    rw [hderiv] at hsp_mem
    have heq_mon : MvPolynomial.monomial (β + indT u) (1 : F) =
        (c u)⁻¹ • (MvPolynomial.monomial β (1 : F) *
          (MvPolynomial.C (c u) * ∏ j ∈ T u, MvPolynomial.X j)) := by
      have hprodX : (∏ j ∈ T u, (MvPolynomial.X j : MvPolynomial σ F)) =
          MvPolynomial.monomial (indT u) (1 : F) := prod_X_eq_monomial (T u)
      rw [hprodX, ← MvPolynomial.smul_eq_C_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hcu,
        one_smul, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [heq_mon]
    exact Submodule.smul_mem _ _ hsp_mem
  let M_all : Finset (σ →₀ ℕ) := U'.biUnion M
  have hdim_ge : M_all.card ≤ shiftedPartialDim F k ℓ (nwDesignPoly S U c) := by
    let b : M_all → MvPolynomial σ F := fun δ ↦ MvPolynomial.monomial δ.1 (1 : F)
    have hind : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum δ
      have hcoeff := congrArg (fun p : MvPolynomial σ F ↦ p.coeff δ.1) hsum
      simp only [b, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_monomial, show (0 : MvPolynomial σ F).coeff δ.1 = 0 from rfl] at hcoeff
      have hsingle : (∑ x : M_all, coeff x * if x.1 = δ.1 then (1 : F) else 0) = coeff δ := by
        rw [Finset.sum_eq_single δ]
        · simp
        · intro x _ hxne
          have hxval : x.1 ≠ δ.1 := fun h ↦ hxne (Subtype.ext h)
          simp [hxval]
        · intro hnd; exact False.elim (hnd (Finset.mem_univ δ))
      rwa [hsingle] at hcoeff
    let b_sub : M_all → shiftedPartialSpace F k ℓ (nwDesignPoly S U c) := fun δ ↦
      ⟨b δ, by
        obtain ⟨u, hu, hδu⟩ := Finset.mem_biUnion.mp δ.2
        exact hM_mem u hu δ.1 hδu⟩
    have hind_sub : LinearIndependent F b_sub :=
      LinearIndependent.of_comp (shiftedPartialSpace F k ℓ (nwDesignPoly S U c)).subtype hind
    simpa [shiftedPartialDim_def, Fintype.card_coe] using hind_sub.fintype_card_le_finrank
  have hT_card : ∀ u ∈ U', (T u).card = d - k := fun u hu ↦ by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hA u hu).1, hS.card_eq u, (hA u hu).2]
  have hinter_bound : ∀ u ∈ U', ∀ v ∈ U', u ≠ v →
      (M u ∩ M v).card ≤
        if Δ ≤ ℓ then Nat.choose (n + ℓ - Δ) n else 0 := by
    intro u hu v hv huv
    have hTuv_inter : (T u ∩ T v).card ≤ r - 1 := by
      have hsub : T u ∩ T v ⊆ S u ∩ S v :=
        Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset
      have hlt : (S u ∩ S v).card < r := hS.card_inter_lt huv
      have hle := Finset.card_le_card hsub
      omega
    have hTuv_union : (d - k) + Δ ≤ (T u ∪ T v).card := by
      have huc := Finset.card_union_add_card_inter (T u) (T v)
      rw [hT_card u hu, hT_card v hv] at huc
      have hsum_le : (d - k) + (d - k) ≤ (T u ∪ T v).card + (r - 1) := by linarith [huc, hTuv_inter]
      have hr1 : r - 1 ≤ d - k :=
        Nat.sub_le_iff_le_add.mpr (by linarith [hkr, Nat.sub_add_cancel hkd])
      have hΔ_eq : Δ = d - k - (r - 1) := by dsimp [Δ]; omega
      rw [hΔ_eq]
      zify [hr1] at hsum_le ⊢
      linarith
    let indUV : σ →₀ ℕ := ∑ j ∈ T u ∪ T v, Finsupp.single j 1
    by_cases hΔ : Δ ≤ ℓ
    · simp only [hΔ, ↓reduceIte]
      let Rset : Finset (σ →₀ ℕ) :=
        (Finset.range (ℓ - Δ + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
      have hRset_card : Rset.card = Nat.choose (n + (ℓ - Δ)) n := by
        simpa [Rset, n] using card_biUnion_finsuppAntidiag (σ := σ) (ℓ - Δ)
      have hsub_R : (M u ∩ M v).image (fun δ ↦ δ - indUV) ⊆ Rset := by
        intro γ hγ
        obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hγ
        obtain ⟨hδu, hδv⟩ := Finset.mem_inter.mp hδ
        obtain ⟨βu, hβuB, hδu_eq⟩ := Finset.mem_image.mp hδu
        obtain ⟨βv, _, hδv_eq⟩ := Finset.mem_image.mp hδv
        have hle_ind' : ∀ x : σ, indUV x ≤ δ x := by
          intro x
          dsimp [indUV]
          rw [sum_single_one_apply]
          split_ifs with hx
          · rcases Finset.mem_union.mp hx with hxu | hxv
            · rw [← hδu_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT u x = 1 := by simp [indT, sum_single_one_apply, hxu]
              omega
            · rw [← hδv_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT v x = 1 := by simp [indT, sum_single_one_apply, hxv]
              omega
          · exact Nat.zero_le _
        have hβu_deg : βu.degree ≤ ℓ := by
          obtain ⟨e, he, heq⟩ := Finset.mem_biUnion.mp hβuB
          rw [Finset.mem_finsuppAntidiag] at heq
          rw [Finsupp.degree_eq_sum, heq.1]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        have hδ_deg : δ.degree ≤ ℓ + (d - k) := by
          rw [← hδu_eq, map_add, sum_single_one_degree, hT_card u hu]
          omega
        have hsub_deg : (δ - indUV).degree + indUV.degree = δ.degree := by
          rw [← map_add]
          congr 1
          ext x
          simp [Nat.sub_add_cancel (hle_ind' x)]
        have hsub_deg_le : (δ - indUV).degree ≤ ℓ - Δ := by
          rw [sum_single_one_degree] at hsub_deg
          omega
        refine Finset.mem_biUnion.mpr ⟨(δ - indUV).degree,
          Finset.mem_range.mpr (Nat.lt_succ_of_le hsub_deg_le),
          Finset.mem_finsuppAntidiag.mpr ⟨by rw [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩⟩
      have hinj : Set.InjOn (fun δ ↦ δ - indUV) (↑(M u ∩ M v) : Set (σ →₀ ℕ)) := by
        intro δ₁ hδ₁ δ₂ hδ₂ heq
        rw [Finset.mem_coe] at hδ₁ hδ₂
        have hle1 : ∀ x : σ, indUV x ≤ δ₁ x := by
          intro x
          dsimp [indUV]
          rw [sum_single_one_apply]
          split_ifs with hx
          · obtain ⟨hδu, hδv⟩ := Finset.mem_inter.mp hδ₁
            obtain ⟨βu, _, hδu_eq⟩ := Finset.mem_image.mp hδu
            obtain ⟨βv, _, hδv_eq⟩ := Finset.mem_image.mp hδv
            rcases Finset.mem_union.mp hx with hxu | hxv
            · rw [← hδu_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT u x = 1 := by simp [indT, sum_single_one_apply, hxu]
              omega
            · rw [← hδv_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT v x = 1 := by simp [indT, sum_single_one_apply, hxv]
              omega
          · exact Nat.zero_le _
        have hle2 : ∀ x : σ, indUV x ≤ δ₂ x := by
          intro x
          dsimp [indUV]
          rw [sum_single_one_apply]
          split_ifs with hx
          · obtain ⟨hδu, hδv⟩ := Finset.mem_inter.mp hδ₂
            obtain ⟨βu, _, hδu_eq⟩ := Finset.mem_image.mp hδu
            obtain ⟨βv, _, hδv_eq⟩ := Finset.mem_image.mp hδv
            rcases Finset.mem_union.mp hx with hxu | hxv
            · rw [← hδu_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT u x = 1 := by simp [indT, sum_single_one_apply, hxu]
              omega
            · rw [← hδv_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT v x = 1 := by simp [indT, sum_single_one_apply, hxv]
              omega
          · exact Nat.zero_le _
        ext x
        have hx := congrArg (fun f : σ →₀ ℕ ↦ f x) heq
        simp only [Finsupp.tsub_apply] at hx
        have := hle1 x
        have := hle2 x
        omega
      calc
        (M u ∩ M v).card = ((M u ∩ M v).image (fun δ ↦ δ - indUV)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Rset.card := Finset.card_le_card hsub_R
        _ = Nat.choose (n + ℓ - Δ) n := by
            rw [hRset_card, show n + (ℓ - Δ) = n + ℓ - Δ by omega]
    · simp only [hΔ, ↓reduceIte]
      have hemp : M u ∩ M v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro δ hδ
        obtain ⟨hδu, hδv⟩ := Finset.mem_inter.mp hδ
        obtain ⟨βu, hβuB, hδu_eq⟩ := Finset.mem_image.mp hδu
        obtain ⟨βv, _, hδv_eq⟩ := Finset.mem_image.mp hδv
        have hβu_deg : βu.degree ≤ ℓ := by
          obtain ⟨e, he, heq⟩ := Finset.mem_biUnion.mp hβuB
          rw [Finset.mem_finsuppAntidiag] at heq
          rw [Finsupp.degree_eq_sum, heq.1]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        have hδ_deg : δ.degree ≤ ℓ + (d - k) := by
          rw [← hδu_eq, map_add, sum_single_one_degree, hT_card u hu]
          omega
        have hle_ind' : ∀ x : σ, indUV x ≤ δ x := by
          intro x
          dsimp [indUV]
          rw [sum_single_one_apply]
          split_ifs with hx
          · rcases Finset.mem_union.mp hx with hxu | hxv
            · rw [← hδu_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT u x = 1 := by simp [indT, sum_single_one_apply, hxu]
              omega
            · rw [← hδv_eq, Finsupp.coe_add, Pi.add_apply]
              have h1 : indT v x = 1 := by simp [indT, sum_single_one_apply, hxv]
              omega
          · exact Nat.zero_le _
        have hind_le_δ : indUV.degree ≤ δ.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum fun x _ ↦ hle_ind' x
        rw [sum_single_one_degree] at hind_le_δ
        omega
      simp [hemp]
  let B := if Δ ≤ ℓ then Nat.choose (n + ℓ - Δ) n else 0
  have hbi := biUnion_card_lower_bound U' M (Nat.choose (n + ℓ) n) B
    (fun u _ ↦ hM_card u) hinter_bound
  rw [hU'card] at hbi
  have hmB : m * B ≤ Nat.choose (n + ℓ) n := by
    dsimp [B]
    split_ifs with hΔ
    · exact hcond hΔ
    · simp
  have hm1B : m * (m - 1) * B ≤ m * Nat.choose (n + ℓ) n := by
    calc
      m * (m - 1) * B = (m - 1) * (m * B) := by ring
      _ ≤ (m - 1) * Nat.choose (n + ℓ) n := Nat.mul_le_mul_left _ hmB
      _ ≤ m * Nat.choose (n + ℓ) n := Nat.mul_le_mul_right _ (Nat.sub_le m 1)
  have hbi' : 2 * m * Nat.choose (n + ℓ) n ≤ 2 * M_all.card + m * (m - 1) * B := hbi
  have hoq : 2 * m * Nat.choose (n + ℓ) n = 2 * (m * Nat.choose (n + ℓ) n) := by ring
  have hmain : m * Nat.choose (n + ℓ) n ≤ 2 * M_all.card := by linarith [hbi', hm1B, hoq]
  exact hmain.trans (Nat.mul_le_mul_left 2 hdim_ge)

end NWDesignPoly

/-! ### 2. Elementary Natural-Number Binomial Ratio Estimates -/

section BinomialBounds

/-- Binomial ratio estimate for downward degree shift:
`choose (n + ℓ - Δ) n * (n + ℓ)^Δ ≤ choose (n + ℓ) n * ℓ^Δ` whenever `Δ ≤ ℓ`. -/
theorem choose_add_sub_mul_pow_le {n ℓ Δ : ℕ} (hΔ : Δ ≤ ℓ) :
    Nat.choose (n + ℓ - Δ) n * (n + ℓ) ^ Δ ≤ Nat.choose (n + ℓ) n * ℓ ^ Δ := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    have hΔ' : Δ ≤ ℓ := Nat.le_of_succ_le hΔ
    have ih' := ih hΔ'
    have hpos_nlΔ : 1 ≤ n + ℓ - Δ := by omega
    have hchoose_id : (n + ℓ - Δ) * Nat.choose (n + ℓ - (Δ + 1)) n =
        (ℓ - Δ) * Nat.choose (n + ℓ - Δ) n := by
      let a := n + ℓ - (Δ + 1)
      let b := ℓ - (Δ + 1)
      have ha : a + 1 = n + ℓ - Δ := by omega
      have hb : b + 1 = ℓ - Δ := by omega
      have hab : a - b = n := by omega
      have hsym1 : a.choose n = a.choose b := by
        rw [← Nat.choose_symm (by omega : b ≤ a), hab]
      have hsym2 : (a + 1).choose n = (a + 1).choose (b + 1) := by
        rw [← Nat.choose_symm (by omega : b + 1 ≤ a + 1), show a + 1 - (b + 1) = n by omega]
      have ha_eq : a = b + n := by omega
      rw [← ha, ← hb, hsym1, hsym2, Nat.choose_succ_succ a b]
      have hrec := Nat.choose_succ_right_eq a b
      rw [hab] at hrec
      simp only [Nat.succ_eq_add_one] at *
      rw [ha_eq] at hrec ⊢
      calc
        (b + n + 1) * (b + n).choose b
          = (b + 1) * (b + n).choose b + (b + n).choose b * n := by ring
        _ = (b + 1) * (b + n).choose b + (b + n).choose (b + 1) * (b + 1) := by rw [hrec]
        _ = (b + 1) * ((b + n).choose b + (b + n).choose (b + 1)) := by ring
    have hcross : (n + ℓ) * (ℓ - Δ) ≤ (n + ℓ - Δ) * ℓ := by
      have hΔnl : Δ ≤ n + ℓ := by omega
      zify [hΔ', hΔnl]
      nlinarith
    have hmul : (n + ℓ - Δ) * (Nat.choose (n + ℓ - (Δ + 1)) n * (n + ℓ) ^ (Δ + 1)) ≤
        (n + ℓ - Δ) * (Nat.choose (n + ℓ) n * ℓ ^ (Δ + 1)) := by
      calc
        (n + ℓ - Δ) * (Nat.choose (n + ℓ - (Δ + 1)) n * (n + ℓ) ^ (Δ + 1))
          = ((n + ℓ - Δ) * Nat.choose (n + ℓ - (Δ + 1)) n) * (n + ℓ) ^ Δ * (n + ℓ) := by
              rw [pow_succ]; ring
        _ = (ℓ - Δ) * (Nat.choose (n + ℓ - Δ) n * (n + ℓ) ^ Δ) * (n + ℓ) := by
              rw [hchoose_id]; ring
        _ ≤ (ℓ - Δ) * (Nat.choose (n + ℓ) n * ℓ ^ Δ) * (n + ℓ) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih')
        _ = Nat.choose (n + ℓ) n * ℓ ^ Δ * ((n + ℓ) * (ℓ - Δ)) := by ring
        _ ≤ Nat.choose (n + ℓ) n * ℓ ^ Δ * ((n + ℓ - Δ) * ℓ) :=
              Nat.mul_le_mul_left _ hcross
        _ = (n + ℓ - Δ) * (Nat.choose (n + ℓ) n * ℓ ^ (Δ + 1)) := by
              rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul hpos_nlΔ

/-- Binomial ratio estimate for upward degree shift:
`choose (n + ℓ + M) n * ℓ^M ≤ choose (n + ℓ) n * (n + ℓ)^M`. -/
theorem choose_add_add_mul_pow_le (n ℓ M : ℕ) :
    Nat.choose (n + ℓ + M) n * ℓ ^ M ≤ Nat.choose (n + ℓ) n * (n + ℓ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hpos_lM : 1 ≤ ℓ + M + 1 := by omega
    have hchoose_id : (ℓ + M + 1) * Nat.choose (n + ℓ + M + 1) n =
        (n + ℓ + M + 1) * Nat.choose (n + ℓ + M) n := by
      let a := n + ℓ + M
      let b := ℓ + M
      have hab : a - b = n := by omega
      have hsym1 : (a + 1).choose n = (a + 1).choose (b + 1) := by
        rw [← Nat.choose_symm (by omega : b + 1 ≤ a + 1), show a + 1 - (b + 1) = n by omega]
      have hsym2 : a.choose n = a.choose b := by
        rw [← Nat.choose_symm (by omega : b ≤ a), hab]
      have ha_eq : a = b + n := by omega
      change (b + 1) * (a + 1).choose n = (a + 1) * a.choose n
      rw [hsym1, hsym2, Nat.choose_succ_succ a b]
      have hrec := Nat.choose_succ_right_eq a b
      rw [hab] at hrec
      simp only [Nat.succ_eq_add_one] at *
      rw [ha_eq] at hrec ⊢
      calc
        (b + 1) * ((b + n).choose b + (b + n).choose (b + 1))
          = (b + 1) * (b + n).choose b + (b + n).choose (b + 1) * (b + 1) := by ring
        _ = (b + 1) * (b + n).choose b + (b + n).choose b * n := by rw [hrec]
        _ = (b + n + 1) * (b + n).choose b := by ring
    have hcross : (n + ℓ + M + 1) * ℓ ≤ (n + ℓ) * (ℓ + M + 1) := by nlinarith
    have hmul : (ℓ + M + 1) * (Nat.choose (n + ℓ + (M + 1)) n * ℓ ^ (M + 1)) ≤
        (ℓ + M + 1) * (Nat.choose (n + ℓ) n * (n + ℓ) ^ (M + 1)) := by
      calc
        (ℓ + M + 1) * (Nat.choose (n + ℓ + (M + 1)) n * ℓ ^ (M + 1))
          = ((ℓ + M + 1) * Nat.choose (n + ℓ + M + 1) n) * ℓ ^ M * ℓ := by
              rw [show n + ℓ + (M + 1) = n + ℓ + M + 1 by omega, pow_succ]; ring
        _ = (n + ℓ + M + 1) * (Nat.choose (n + ℓ + M) n * ℓ ^ M) * ℓ := by
              rw [hchoose_id]; ring
        _ ≤ (n + ℓ + M + 1) * (Nat.choose (n + ℓ) n * (n + ℓ) ^ M) * ℓ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
        _ = Nat.choose (n + ℓ) n * (n + ℓ) ^ M * ((n + ℓ + M + 1) * ℓ) := by ring
        _ ≤ Nat.choose (n + ℓ) n * (n + ℓ) ^ M * ((n + ℓ) * (ℓ + M + 1)) :=
              Nat.mul_le_mul_left _ hcross
        _ = (ℓ + M + 1) * (Nat.choose (n + ℓ) n * (n + ℓ) ^ (M + 1)) := by
              rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul hpos_lM

/-- `2 * t^t ≤ (t + 1)^t` for all `1 ≤ t`. -/
theorem pow_succ_ge_two_mul {t : ℕ} (ht : 1 ≤ t) :
    2 * t ^ t ≤ (t + 1) ^ t := by
  rw [add_pow]
  have hsub : {t - 1, t} ⊆ Finset.range (t + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    rcases hj with rfl | rfl <;> omega
  have hne : t - 1 ≠ t := by omega
  have hsum := Finset.sum_le_sum_of_subset (f := fun j ↦ t ^ j * 1 ^ (t - j) * t.choose j) hsub
  rw [Finset.sum_pair hne] at hsum
  have ht1 : t ^ (t - 1) * 1 ^ (t - (t - 1)) * t.choose (t - 1) = t ^ t := by
    rw [one_pow, mul_one]
    have hch : t.choose (t - 1) = t := by
      have := Nat.choose_symm (by omega : 1 ≤ t)
      rw [Nat.choose_one_right] at this
      simpa using this
    rw [hch, ← pow_succ]
    congr 1
    omega
  have ht2 : t ^ t * 1 ^ (t - t) * t.choose t = t ^ t := by simp
  rw [ht1, ht2] at hsum
  simpa [two_mul] using hsum

private lemma pow_two_sub_one_le_factorial (j : ℕ) :
    2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j' =>
      rw [Nat.factorial_succ, show j' + 1 + 1 - 1 = (j' + 1 - 1) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul (by omega) ih

private lemma choose_mul_factorial_le_pow (m j : ℕ) :
    m.choose j * j.factorial ≤ m ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hjm : j + 1 ≤ m
    · rw [Nat.factorial_succ]
      have hrec : m.choose (j + 1) * (j + 1) = (m - j) * m.choose j := by
        have h := Nat.choose_succ_right_eq m j
        linarith
      calc
        m.choose (j + 1) * ((j + 1) * j.factorial)
          = (m.choose (j + 1) * (j + 1)) * j.factorial := by ring
        _ = (m - j) * (m.choose j * j.factorial) := by rw [hrec]; ring
        _ ≤ m * m ^ j := Nat.mul_le_mul (Nat.sub_le m j) ih
        _ = m ^ (j + 1) := by rw [pow_succ']
    · have h0 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]

/-- `(t + 1)^(t - 1) ≤ 3 * t^(t - 1)` for all `1 ≤ t`. -/
theorem pow_le_three_mul {t : ℕ} (_ht : 1 ≤ t) :
    (t + 1) ^ (t - 1) ≤ 3 * t ^ (t - 1) := by
  let m := t - 1
  change (t + 1) ^ m ≤ 3 * t ^ m
  rw [add_pow]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      2 ^ m * (t ^ j * 1 ^ (m - j) * m.choose j) ≤
        (if j = m then 2 ^ m else 2 ^ (j + 1)) * t ^ m := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [one_pow, mul_one]
    by_cases hjm : j = m
    · subst hjm
      simp
    · simp only [hjm, ↓reduceIte]
      have hm_j : m - j ≥ 1 := by omega
      have hpow2 : 2 ^ m = 2 ^ (j + 1) * 2 ^ (m - j - 1) := by
        rw [← pow_add]; congr 1; omega
      have hch : m.choose (m - j) * 2 ^ (m - j - 1) ≤ t ^ (m - j) := by
        calc
          m.choose (m - j) * 2 ^ (m - j - 1)
            ≤ m.choose (m - j) * (m - j).factorial :=
              Nat.mul_le_mul_left _ (pow_two_sub_one_le_factorial (m - j))
          _ ≤ m ^ (m - j) := choose_mul_factorial_le_pow m (m - j)
          _ ≤ t ^ (m - j) := Nat.pow_le_pow_left (Nat.sub_le t 1) _
      rw [← Nat.choose_symm hjle]
      calc
        2 ^ m * (t ^ j * m.choose (m - j))
          = 2 ^ (j + 1) * (m.choose (m - j) * 2 ^ (m - j - 1) * t ^ j) := by
              rw [hpow2]; ring
        _ ≤ 2 ^ (j + 1) * (t ^ (m - j) * t ^ j) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
        _ = 2 ^ (j + 1) * t ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hjle]
  have hsum2 : ∑ j ∈ Finset.range (m + 1), (if j = m then 2 ^ m else 2 ^ (j + 1)) ≤
      3 * 2 ^ m := by
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.range m, (if j = m then 2 ^ m else 2 ^ (j + 1)) =
        ∑ j ∈ Finset.range m, 2 ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      simp [ne_of_lt hjlt]
    rw [hrest]
    have hgeom : ∑ j ∈ Finset.range m, 2 ^ (j + 1) ≤ 2 * 2 ^ m := by
      clear hterm
      induction m with
      | zero => simp
      | succ m' ih' =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    omega
  have hmul : 2 ^ m * ∑ j ∈ Finset.range (m + 1), t ^ j * 1 ^ (m - j) * m.choose j ≤
      2 ^ m * (3 * t ^ m) := by
    calc
      2 ^ m * ∑ j ∈ Finset.range (m + 1), t ^ j * 1 ^ (m - j) * m.choose j
        = ∑ j ∈ Finset.range (m + 1), 2 ^ m * (t ^ j * 1 ^ (m - j) * m.choose j) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (m + 1), (if j = m then 2 ^ m else 2 ^ (j + 1)) * t ^ m :=
            Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (m + 1), (if j = m then 2 ^ m else 2 ^ (j + 1))) * t ^ m := by
            rw [← Finset.sum_mul]
      _ ≤ (3 * 2 ^ m) * t ^ m := Nat.mul_le_mul_right _ hsum2
      _ = 2 ^ m * (3 * t ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end BinomialBounds

/-! ### 3. Kayal's Sum-of-Powers and Depth-Four Lower Bounds -/

section KayalBounds

private lemma design_gamma_ge_at_tn {F : Type*} [Field F]
    {b d k t : ℕ} (hb : 1 ≤ b) (hd : d ≤ 2 ^ b) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h2k : 2 * k ≤ d + 1) :
    let q := 2 ^ b
    let n := d * q
    let Δ := d + 1 - 2 * k
    let m := min (q ^ k) (2 ^ (Δ / t))
    let S := nwDesignGaloisField Nat.prime_two hb hd k (min_le_left _ (2 ^ (Δ / t)))
    let P : MvPolynomial (Fin n) F := nwDesignPoly S Finset.univ (fun _ ↦ (1 : F))
    m * Nat.choose (n + t * n) n ≤ 2 * shiftedPartialDim F k (t * n) P := by
  intro q n Δ m S P
  have hS : IsNWDesign S d k :=
    isNWDesign_nwDesignGaloisField Nat.prime_two hb hd k (min_le_left _ _)
  have hcond : d + 1 - k - k ≤ t * n →
      m * Nat.choose (Fintype.card (Fin n) + t * n - (d + 1 - k - k)) (Fintype.card (Fin n)) ≤
        Nat.choose (Fintype.card (Fin n) + t * n) (Fintype.card (Fin n)) := by
    intro hΔle
    rw [Fintype.card_fin n]
    have hΔeq : d + 1 - k - k = Δ := by omega
    rw [hΔeq] at hΔle ⊢
    have hratio := choose_add_sub_mul_pow_le (n := n) (ℓ := t * n) (Δ := Δ) hΔle
    have hpow_ge : 2 ^ (Δ / t) * (t * n) ^ Δ ≤ (n + t * n) ^ Δ := by
      have hpow_t : 2 ^ (Δ / t) * t ^ Δ ≤ (t + 1) ^ Δ := by
        have hdiv : t * (Δ / t) ≤ Δ := Nat.mul_div_le Δ t
        have h1 : 2 ^ (Δ / t) * (t ^ t) ^ (Δ / t) ≤ ((t + 1) ^ t) ^ (Δ / t) := by
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (pow_succ_ge_two_mul ht) (Δ / t)
        have h2 : ((t + 1) ^ t) ^ (Δ / t) * t ^ (Δ - t * (Δ / t)) ≤
            ((t + 1) ^ t) ^ (Δ / t) * (t + 1) ^ (Δ - t * (Δ / t)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ t) _)
        calc
          2 ^ (Δ / t) * t ^ Δ
            = 2 ^ (Δ / t) * (t ^ (t * (Δ / t)) * t ^ (Δ - t * (Δ / t))) := by
                rw [← pow_add, Nat.add_sub_cancel' hdiv]
          _ = (2 ^ (Δ / t) * (t ^ t) ^ (Δ / t)) * t ^ (Δ - t * (Δ / t)) := by
                rw [pow_mul]; ring
          _ ≤ ((t + 1) ^ t) ^ (Δ / t) * t ^ (Δ - t * (Δ / t)) :=
                Nat.mul_le_mul_right _ h1
          _ ≤ ((t + 1) ^ t) ^ (Δ / t) * (t + 1) ^ (Δ - t * (Δ / t)) := h2
          _ = (t + 1) ^ Δ := by
                rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hdiv]
      have hadd : n + t * n = (t + 1) * n := by ring
      rw [hadd, mul_pow (t + 1) n Δ, mul_pow t n Δ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hpow_t
    have hmul_pos : 1 ≤ (n + t * n) ^ Δ := by
      have : 1 ≤ n := Nat.mul_pos (by omega) Nat.one_le_two_pow
      exact Nat.one_le_pow Δ (n + t * n) (by omega)
    have hmain : (n + t * n) ^ Δ * (m * Nat.choose (n + t * n - Δ) n) ≤
        (n + t * n) ^ Δ * Nat.choose (n + t * n) n := by
      calc
        (n + t * n) ^ Δ * (m * Nat.choose (n + t * n - Δ) n)
          = m * (Nat.choose (n + t * n - Δ) n * (n + t * n) ^ Δ) := by ring
        _ ≤ 2 ^ (Δ / t) * (Nat.choose (n + t * n) n * (t * n) ^ Δ) :=
            Nat.mul_le_mul (min_le_right _ _) hratio
        _ = Nat.choose (n + t * n) n * (2 ^ (Δ / t) * (t * n) ^ Δ) := by ring
        _ ≤ Nat.choose (n + t * n) n * (n + t * n) ^ Δ :=
            Nat.mul_le_mul_left _ hpow_ge
        _ = (n + t * n) ^ Δ * Nat.choose (n + t * n) n := by ring
    exact Nat.le_of_mul_le_mul_left hmain hmul_pos
  have hge := nwDesignPoly_shiftedPartialDim_ge (F := F) hS
    (fun _ _ ↦ one_ne_zero) hk le_rfl (by omega)
    (by rw [Finset.card_univ, Fintype.card_fin]) hcond
  simpa only [Fintype.card_fin] using hge

private lemma choose_tn_shift_le_three_pow {n t k : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    Nat.choose (n + (t * n + k * (t - 1))) n ≤ 3 ^ k * Nat.choose (n + t * n) n := by
  have h1 := choose_add_add_mul_pow_le n (t * n) (k * (t - 1))
  have hpow : (n + t * n) ^ (k * (t - 1)) ≤ 3 ^ k * (t * n) ^ (k * (t - 1)) := by
    have hadd : n + t * n = (t + 1) * n := by ring
    have h3 : (t + 1) ^ (k * (t - 1)) ≤ 3 ^ k * t ^ (k * (t - 1)) := by
      rw [mul_comm k (t - 1), pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (pow_le_three_mul ht) k
    rw [hadd, mul_pow, mul_pow, mul_comm (3 ^ k), mul_assoc]
    exact (Nat.mul_le_mul_right _ h3).trans_eq (by ring)
  have hpos_tn : 1 ≤ (t * n) ^ (k * (t - 1)) :=
    Nat.one_le_pow _ _ (Nat.mul_pos ht hn)
  have hmul : (t * n) ^ (k * (t - 1)) * Nat.choose (n + (t * n + k * (t - 1))) n ≤
      (t * n) ^ (k * (t - 1)) * (3 ^ k * Nat.choose (n + t * n) n) := by
    calc
      (t * n) ^ (k * (t - 1)) * Nat.choose (n + (t * n + k * (t - 1))) n
        = Nat.choose (n + t * n + k * (t - 1)) n * (t * n) ^ (k * (t - 1)) := by
            rw [add_assoc]; ring
      _ ≤ Nat.choose (n + t * n) n * (n + t * n) ^ (k * (t - 1)) := h1
      _ ≤ Nat.choose (n + t * n) n * (3 ^ k * (t * n) ^ (k * (t - 1))) :=
            Nat.mul_le_mul_left _ hpow
      _ = (t * n) ^ (k * (t - 1)) * (3 ^ k * Nat.choose (n + t * n) n) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos_tn

private lemma design_lower_bound_of_shiftedPartialDim_le {F : Type*} [Field F]
    {b d k t M : ℕ} (hb : 1 ≤ b) (hd : d ≤ 2 ^ b) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h2k : 2 * k ≤ d + 1)
    (hub : shiftedPartialDim F k (t * (d * 2 ^ b))
        (nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
          (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t))))
          Finset.univ (fun _ ↦ (1 : F))) ≤
        M * Nat.choose (d * 2 ^ b + (t * (d * 2 ^ b) + k * (t - 1))) (d * 2 ^ b)) :
    min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * M := by
  let n := d * 2 ^ b
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) Nat.one_le_two_pow
  have hge := design_gamma_ge_at_tn (F := F) hb hd ht hk h2k
  have hub2 : shiftedPartialDim F k (t * n) _ ≤ M * (3 ^ k * Nat.choose (n + t * n) n) :=
    hub.trans (Nat.mul_le_mul_left _ (choose_tn_shift_le_three_pow ht hn_pos))
  have hpos_ch : 1 ≤ Nat.choose (n + t * n) n :=
    Nat.choose_pos (Nat.le_add_right n (t * n))
  have hmain : Nat.choose (n + t * n) n * min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      Nat.choose (n + t * n) n * (2 * 3 ^ k * M) := by
    calc
      Nat.choose (n + t * n) n * min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t))
        = min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) * Nat.choose (n + t * n) n := by ring
      _ ≤ 2 * shiftedPartialDim F k (t * n) _ := hge
      _ ≤ 2 * (M * (3 ^ k * Nat.choose (n + t * n) n)) := Nat.mul_le_mul_left 2 hub2
      _ = Nat.choose (n + t * n) n * (2 * 3 ^ k * M) := by ring
  exact Nat.le_of_mul_le_mul_left hmain hpos_ch

/-- **Kayal's exponential lower bound for sums of powers**:
over any field `F`, for `b ≥ 1`, `d ≤ 2^b`, `t ≥ 1`, `k ≥ 1`, `2k ≤ d + 1`, and `Δ = d - 2k + 1`,
any representation of the `min ((2^b)^k) (2^(Δ/t))`-block Galois-field Nisan–Wigderson polynomial
as `∑ i ∈ s, c i • Q i ^ m i` with `(Q i).totalDegree ≤ t` requires
`min ((2^b)^k) (2^(Δ/t)) ≤ 2 * 3^k * s.card`. -/
theorem kayal_sum_pow_lower_bound {F : Type*} [Field F] {ι : Type*}
    {b d k t : ℕ} (hb : 1 ≤ b) (hd : d ≤ 2 ^ b) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (s : Finset ι) (c : ι → F) (Q : ι → MvPolynomial (Fin (d * 2 ^ b)) F) (m : ι → ℕ)
    (hQ : ∀ i ∈ s, (Q i).totalDegree ≤ t)
    (hrep : nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
        (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t))))
      Finset.univ (fun _ ↦ (1 : F)) = ∑ i ∈ s, c i • Q i ^ m i) :
    min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * s.card := by
  have hub := shiftedPartialDim_sum_pow_le s c Q m hQ k (t * (d * 2 ^ b))
  rw [← hrep, Fintype.card_fin] at hub
  exact design_lower_bound_of_shiftedPartialDim_le hb hd ht hk h2k hub

/-- **Explicit depth-four `ΣΠΣΠ^{[t]}` lower bound** for sums of bounded-fan-in products over
any field `F`: if the `min ((2^b)^k) (2^(Δ/t))`-block Galois-field Nisan–Wigderson polynomial
equals `∑ i ∈ s, c i • (L i).prod` with at most `a` factors of degree `≤ t`, then
`min ((2^b)^k) (2^((d - 2k + 1)/t)) ≤ 2 * 3^k * choose a k * s.card`. -/
theorem nwDesignPoly_sigmaPiSigmaPi_lower_bound {F : Type*} [Field F] {ι : Type*}
    {b d a k t : ℕ} (hb : 1 ≤ b) (hd : d ≤ 2 ^ b) (ht : 1 ≤ t) (hk : 1 ≤ k) (hka : k ≤ a)
    (h2k : 2 * k ≤ d + 1)
    (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial (Fin (d * 2 ^ b)) F))
    (ha : ∀ i ∈ s, (L i).length ≤ a)
    (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t)
    (hrep : nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
        (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t))))
      Finset.univ (fun _ ↦ (1 : F)) = ∑ i ∈ s, c i • (L i).prod) :
    min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * Nat.choose a k * s.card := by
  have hub := shiftedPartialDim_sum_prod_le s c L ha hdeg hka (t * (d * 2 ^ b))
  rw [← hrep, Fintype.card_fin] at hub
  exact (design_lower_bound_of_shiftedPartialDim_le hb hd ht hk h2k hub).trans_eq (by ring)

/-- **Explicit depth-four `ΣΠΣΠ^{[t]}` formula lower bound** over any field `F`:
any `SPFormula` `C` of `productDepth ≤ 2`, bottom product fan-in `≤ t`, and `formalDegree ≤ D`
computing the `min ((2^b)^k) (2^((d - 2k + 1)/t))`-block Galois-field Nisan–Wigderson polynomial
satisfies `min ((2^b)^k) (2^((d - 2k + 1)/t)) ≤`
`2 * 3^k * choose (2*D/(t+1) + 1) k * C.nodeCount`. -/
theorem nwDesignPoly_spFormula_depth4_lower_bound {F : Type*} [Field F]
    {b d D k t : ℕ} (hb : 1 ≤ b) (hd : d ≤ 2 ^ b) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h2k : 2 * k ≤ d + 1) (hka : k ≤ 2 * D / (t + 1) + 1)
    {C : Cslib.Circuits.Arithmetic.SPFormula F (d * 2 ^ b)}
    (hdepth : Cslib.Circuits.Arithmetic.SPFormula.productDepth C ≤ 2)
    (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ D)
    (hpoly : Cslib.Circuits.Arithmetic.SPFormula.polynomial C =
      nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
        (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t))))
        Finset.univ (fun _ ↦ (1 : F))) :
    min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * D / (t + 1) + 1) k * C.nodeCount := by
  have hub := SPFormula.shiftedPartialDim_le_of_productDepth_le_two_of_formalDegree_le
    (K := F) (n := d * 2 ^ b) (ℓ := t * (d * 2 ^ b)) ht hdepth hbot hdeg hka
  rw [hpoly] at hub
  exact (design_lower_bound_of_shiftedPartialDim_le hb hd ht hk h2k hub).trans_eq (by ring)

/-- **Explicit border depth-four `ΣΠΣΠ^{[t]}` formula lower bound** over any field `F`:
if an `SPFormula` `C` over `F⸨X⸩` of `productDepth ≤ 2`, bottom product fan-in `≤ t`, and
`formalDegree ≤ D` border-approximates the Galois-field Nisan–Wigderson polynomial, then its
`nodeCount` satisfies the exact same exponential lower bound. -/
theorem nwDesignPoly_border_spFormula_depth4_lower_bound {F : Type*} [Field F]
    {b d D k t : ℕ} (hb : 1 ≤ b) (hd : d ≤ 2 ^ b) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h2k : 2 * k ≤ d + 1) (hka : k ≤ 2 * D / (t + 1) + 1)
    {C : Cslib.Circuits.Arithmetic.SPFormula F⸨X⸩ (d * 2 ^ b)}
    (hdepth : Cslib.Circuits.Arithmetic.SPFormula.productDepth C ≤ 2)
    (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ D)
    (happrox : Approximates (Cslib.Circuits.Arithmetic.SPFormula.polynomial C)
      (nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
        (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t))))
        Finset.univ (fun _ ↦ (1 : F)))) :
    min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * D / (t + 1) + 1) k * C.nodeCount := by
  have hub := SPFormula.border_shiftedPartialDim_le
    (K := F) (n := d * 2 ^ b) (ℓ := t * (d * 2 ^ b)) ht hdepth hbot hdeg hka happrox
  exact (design_lower_bound_of_shiftedPartialDim_le hb hd ht hk h2k hub).trans_eq (by ring)

end KayalBounds

/-! ### 4. Asymptotic Superpolynomial and Subexponential Depth-Four Lower Bounds -/

section Asymptotics

private lemma exists_pow_two_between {d : ℕ} (hd : 1 ≤ d) :
    ∃ b : ℕ, 1 ≤ b ∧ 100 * d ≤ 2 ^ b ∧ 2 ^ b < 200 * d := by
  let L := Nat.log 2 (100 * d)
  by_cases h : 2 ^ L = 100 * d
  · refine ⟨L, ?_, h.ge, by omega⟩
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hL0, pow_zero] at h
    omega
  · have hlt : 2 ^ L < 100 * d :=
      lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) h
    have hgt : 100 * d < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (100 * d)
    have hle : 2 ^ (L + 1) < 200 * d := by
      rw [pow_succ']
      omega
    exact ⟨L + 1, Nat.succ_pos L, hgt.le, hle⟩

private lemma spFormula_nodeCount_ge_two_pow {F : Type*} [Field F]
    {b d k t : ℕ} (hb : 1 ≤ b) (hd1 : 1 ≤ d) (hb_lo : 100 * d ≤ 2 ^ b) (ht : 1 ≤ t)
    (hk_def : k = d / (4 * t * (Nat.log 2 (6 * d) + 3)))
    (hk1 : 1 ≤ k)
    {C : Cslib.Circuits.Arithmetic.SPFormula F (d * 2 ^ b)}
    (hdepth : Cslib.Circuits.Arithmetic.SPFormula.productDepth C ≤ 2)
    (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ d)
    (hpoly : Cslib.Circuits.Arithmetic.SPFormula.polynomial C =
      nwDesignPoly (nwDesignGaloisField Nat.prime_two hb (by omega) k
        (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t))))
        Finset.univ (fun _ ↦ (1 : F))) :
    2 ^ k ≤ C.nodeCount := by
  let L := Nat.log 2 (6 * d) + 1
  have hk_mul : 4 * t * (L + 2) * k ≤ d := by
    rw [hk_def]
    calc
      4 * t * (L + 2) * (d / (4 * t * (Nat.log 2 (6 * d) + 3)))
        = (4 * t * (Nat.log 2 (6 * d) + 3)) * (d / (4 * t * (Nat.log 2 (6 * d) + 3))) := by
            simp only [L]
      _ ≤ d := Nat.mul_div_le d (4 * t * (Nat.log 2 (6 * d) + 3))
  have hk_4t : 4 * t * k ≤ d := by
    have h3 : 1 ≤ L + 2 := by omega
    calc
      4 * t * k ≤ 4 * t * k * (L + 2) := Nat.le_mul_of_pos_right _ h3
      _ = 4 * t * (L + 2) * k := by ring
      _ ≤ d := hk_mul
  have h2k : 2 * k ≤ d + 1 := by
    have ht1 : 4 * 1 * k ≤ 4 * t * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 ht)
    omega
  have ha_le : 2 * d / (t + 1) + 1 ≤ 2 * d := by
    have hdiv : 2 * d / (t + 1) ≤ d := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      nlinarith
    omega
  have hka : k ≤ 2 * d / (t + 1) + 1 := by
    have : k ≤ 2 * d / (t + 1) := by
      have : 2 * k ≤ d := by
        have ht1 : 4 * 1 * k ≤ 4 * t * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 ht)
        omega
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega
  have hlb := nwDesignPoly_spFormula_depth4_lower_bound hb (by omega) ht hk1 h2k hka
    hdepth hbot hdeg hpoly
  have hch_le : Nat.choose (2 * d / (t + 1) + 1) k ≤ (2 * d) ^ k := by
    calc
      Nat.choose (2 * d / (t + 1) + 1) k
        ≤ (2 * d / (t + 1) + 1) ^ k := Nat.choose_le_pow _ _
      _ ≤ (2 * d) ^ k := Nat.pow_le_pow_left ha_le k
  have h3ch : 3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k ≤ (6 * d) ^ k := by
    calc
      3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k
        ≤ 3 ^ k * (2 * d) ^ k := Nat.mul_le_mul_left _ hch_le
      _ = (6 * d) ^ k := by rw [← mul_pow]; ring_nf
  have hbranch1 : 2 ^ (k + 1) * (6 * d) ^ k ≤ (2 ^ b) ^ k := by
    have hq : 2 ^ 4 * (6 * d) ≤ 2 ^ b := by omega
    calc
      2 ^ (k + 1) * (6 * d) ^ k
        ≤ 2 ^ (4 * k) * (6 * d) ^ k := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2 ^ 4 * (6 * d)) ^ k := by rw [pow_mul, ← mul_pow]
      _ ≤ (2 ^ b) ^ k := Nat.pow_le_pow_left hq k
  have hbranch2 : 2 ^ (k + 1) * (6 * d) ^ k ≤ 2 ^ ((d + 1 - 2 * k) / t) := by
    have h6d : 6 * d ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) (6 * d)).le
    have h6dk : (6 * d) ^ k ≤ 2 ^ (k * L) := by
      calc
        (6 * d) ^ k ≤ (2 ^ L) ^ k := Nat.pow_le_pow_left h6d k
        _ = 2 ^ (k * L) := by rw [← pow_mul, mul_comm]
    have hkl : k * L + 2 * k ≤ d / (4 * t) := by
      have : (k * L + 2 * k) * (4 * t) ≤ d := by
        calc
          (k * L + 2 * k) * (4 * t) = 4 * t * (L + 2) * k := by ring
          _ ≤ d := hk_mul
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
    have hΔt : d / (2 * t) ≤ (d + 1 - 2 * k) / t := by
      have h1 : d ≤ 2 * (d + 1 - 2 * k) := by
        have ht1 : 4 * 1 * k ≤ 4 * t * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 ht)
        omega
      calc
        d / (2 * t) ≤ (2 * (d + 1 - 2 * k)) / (2 * t) := Nat.div_le_div_right h1
        _ = (d + 1 - 2 * k) / t := Nat.mul_div_mul_left _ _ (by omega)
    have hhalf : 2 * (d / (4 * t)) ≤ d / (2 * t) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc
        2 * (d / (4 * t)) * (2 * t) = (4 * t) * (d / (4 * t)) := by ring
        _ ≤ d := Nat.mul_div_le d (4 * t)
    have hexp : k + 1 + k * L ≤ (d + 1 - 2 * k) / t := by
      have : k + 1 ≤ 2 * k := by omega
      omega
    calc
      2 ^ (k + 1) * (6 * d) ^ k
        ≤ 2 ^ (k + 1) * 2 ^ (k * L) := Nat.mul_le_mul_left _ h6dk
      _ = 2 ^ (k + 1 + k * L) := by rw [← pow_add]
      _ ≤ 2 ^ ((d + 1 - 2 * k) / t) := Nat.pow_le_pow_right (by decide) hexp
  have hmin : 2 ^ (k + 1) * (6 * d) ^ k ≤ min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) :=
    le_min hbranch1 hbranch2
  have hcmp : 2 * (6 * d) ^ k * 2 ^ k ≤ 2 * (6 * d) ^ k * C.nodeCount := by
    calc
      2 * (6 * d) ^ k * 2 ^ k
        = 2 ^ (k + 1) * (6 * d) ^ k := by rw [pow_succ]; ring
      _ ≤ min ((2 ^ b) ^ k) (2 ^ ((d + 1 - 2 * k) / t)) := hmin
      _ ≤ 2 * 3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k * C.nodeCount := hlb
      _ ≤ 2 * (6 * d) ^ k * C.nodeCount := by
            rw [mul_assoc 2 (3 ^ k)]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3ch)
  exact Nat.le_of_mul_le_mul_left hcmp (by positivity)

private lemma add_ten_pow_four_le (x : ℕ) : (x + 10) ^ 4 ≤ 10000 * 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hstep : (x + 1 + 10) ^ 4 ≤ 2 * (x + 10) ^ 4 := by
      have h10 : 10000 * (x + 1 + 10) ^ 4 ≤ 10000 * (2 * (x + 10) ^ 4) := by
        calc
          10000 * (x + 1 + 10) ^ 4 = (10 * (x + 1 + 10)) ^ 4 := by
            rw [mul_pow]; norm_num
          _ ≤ (11 * (x + 10)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = 14641 * (x + 10) ^ 4 := by rw [mul_pow]; norm_num
          _ ≤ 20000 * (x + 10) ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = 10000 * (2 * (x + 10) ^ 4) := by ring
      exact Nat.le_of_mul_le_mul_left h10 (by decide)
    calc
      (x + 1 + 10) ^ 4 ≤ 2 * (x + 10) ^ 4 := hstep
      _ ≤ 2 * (10000 * 2 ^ x) := Nat.mul_le_mul_left 2 ih
      _ = 10000 * 2 ^ (x + 1) := by rw [pow_succ']; ring

private lemma eventually_mul_log_pow_four_lt_self (A : ℕ) :
    ∀ᶠ d in Filter.atTop, A * (Nat.log 2 d + 10) ^ 4 < d := by
  refine Filter.eventually_atTop.mpr ⟨2 ^ (2 * (Nat.log 2 (A * 160000 + 1) + 1)), fun d hd ↦ ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  let m := Nat.log 2 d
  let j := m / 2
  have hm_ge : 2 * (Nat.log 2 (A * 160000 + 1) + 1) ≤ m :=
    (Nat.le_log_iff_pow_le (by decide) hd_pos.ne').mpr hd
  have hj_gt : A * 160000 + 1 < 2 ^ j := by
    have hj_ge : Nat.log 2 (A * 160000 + 1) + 1 ≤ j := by omega
    exact (Nat.lt_pow_succ_log_self (by decide) (A * 160000 + 1)).trans_le
      (Nat.pow_le_pow_right (by decide) hj_ge)
  have hm_le_2j : m + 10 ≤ 2 * (j + 10) := by omega
  have h1 : (m + 10) ^ 4 ≤ 16 * (j + 10) ^ 4 := by
    calc
      (m + 10) ^ 4 ≤ (2 * (j + 10)) ^ 4 := Nat.pow_le_pow_left hm_le_2j 4
      _ = 16 * (j + 10) ^ 4 := by rw [mul_pow]; norm_num
  have h2 : A * (m + 10) ^ 4 ≤ A * 160000 * 2 ^ j := by
    calc
      A * (m + 10) ^ 4 ≤ A * (16 * (j + 10) ^ 4) := Nat.mul_le_mul_left A h1
      _ ≤ A * (16 * (10000 * 2 ^ j)) :=
          Nat.mul_le_mul_left A (Nat.mul_le_mul_left 16 (add_ten_pow_four_le j))
      _ = A * 160000 * 2 ^ j := by ring
  have h2j_le_d : 2 ^ j * 2 ^ j ≤ d := by
    calc
      2 ^ j * 2 ^ j = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ d := Nat.pow_log_le_self 2 hd_pos.ne'
  have hstrict : A * 160000 * 2 ^ j < 2 ^ j * 2 ^ j :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_lt hj_gt) (Nat.pow_pos (by decide))
  exact (h2.trans_lt hstrict).trans_le h2j_le_d

/-- **Asymptotic superpolynomial depth-four `ΣΠΣΠ^{[t]}` lower bound** over every field `F`:
for any exponent `c : ℕ` and bottom product fan-in schedule `t(d) ≤ √d` (with `1 ≤ t(d)`),
for all sufficiently large `d` there exists `b ≥ 1` with `2^b ∈ [100 d, 200 d)` such that every
`SPFormula` over `F` in `n = d * 2^b` variables of `productDepth ≤ 2`, bottom product fan-in
`≤ t(d)`, and `formalDegree ≤ d` computing the explicit Galois-field Nisan–Wigderson polynomial
has `nodeCount > n ^ c`. -/
theorem eventually_pow_lt_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    (c : ℕ) (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_sqrt : ∀ᶠ d in Filter.atTop, t d ≤ Nat.sqrt d) :
    ∀ᶠ d in Filter.atTop,
      ∃ (b : ℕ) (hb : 1 ≤ b) (hd : d ≤ 2 ^ b),
        100 * d ≤ 2 ^ b ∧ 2 ^ b < 200 * d ∧
        let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
        (1 ≤ k ∧ k ≤ (2 ^ b) ^ k) ∧
        ∀ (C : Cslib.Circuits.Arithmetic.SPFormula F (d * 2 ^ b)),
          Cslib.Circuits.Arithmetic.SPFormula.productDepth C ≤ 2 →
          SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          Cslib.Circuits.Arithmetic.SPFormula.polynomial C =
            nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
              (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t d))))
              Finset.univ (fun _ ↦ (1 : F)) →
          (d * 2 ^ b) ^ c < C.nodeCount := by
  have hbig := eventually_mul_log_pow_four_lt_self ((16 * c + 32) ^ 2)
  filter_upwards [ht_sqrt, hbig, Filter.eventually_ge_atTop 10] with d hts hlog hd10
  obtain ⟨b, hb1, hblo, hbhi⟩ := exists_pow_two_between (d := d) (by omega)
  have hd_le_2b : d ≤ 2 ^ b := by omega
  let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
  have hL_le : Nat.log 2 (6 * d) + 3 ≤ Nat.log 2 d + 10 := by
    have hlog6 : Nat.log 2 (6 * d) ≤ Nat.log 2 d + 3 := by
      have hlt : 6 * d < 2 ^ (Nat.log 2 d + 4) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) d
        calc
          6 * d < 8 * d := by omega
          _ < 8 * 2 ^ (Nat.log 2 d + 1) := Nat.mul_lt_mul_of_pos_left h (by decide)
          _ = 2 ^ 3 * 2 ^ (Nat.log 2 d + 1) := by norm_num
          _ = 2 ^ (Nat.log 2 d + 4) := by rw [← pow_add]; ring_nf
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
    omega
  have hk_bound : 2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1 ≤ k := by
    have hn_log : Nat.log 2 (200 * d ^ 2) + 2 ≤ 2 * (Nat.log 2 d + 10) := by
      have hlt : 200 * d ^ 2 < 2 ^ (2 * Nat.log 2 d + 10) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) d
        have hd_sq : d ^ 2 < (2 ^ (Nat.log 2 d + 1)) ^ 2 := Nat.pow_lt_pow_left h (by decide)
        calc
          200 * d ^ 2 < 256 * d ^ 2 := by nlinarith
          _ < 256 * (2 ^ (Nat.log 2 d + 1)) ^ 2 := Nat.mul_lt_mul_of_pos_left hd_sq (by decide)
          _ = 2 ^ 8 * 2 ^ (2 * (Nat.log 2 d + 1)) := by rw [← pow_mul, mul_comm 2 _]; norm_num
          _ = 2 ^ (2 * Nat.log 2 d + 10) := by rw [← pow_add]; ring_nf
      have hlog_lt := (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr hlt
      omega
    have hmul_lt_sqrt : (16 * c + 32) * (Nat.log 2 d + 10) ^ 2 ≤ Nat.sqrt d := by
      rw [Nat.le_sqrt]
      calc
        (16 * c + 32) * (Nat.log 2 d + 10) ^ 2 * ((16 * c + 32) * (Nat.log 2 d + 10) ^ 2)
          = (16 * c + 32) ^ 2 * (Nat.log 2 d + 10) ^ 4 := by ring
        _ ≤ d := hlog.le
    have hprod_le_d :
        (4 * t d * (Nat.log 2 (6 * d) + 3)) * (2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1) ≤ d := by
      have hA : 2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1 ≤ (4 * c + 8) * (Nat.log 2 d + 10) := by
        nlinarith [hn_log]
      calc
        (4 * t d * (Nat.log 2 (6 * d) + 3)) * (2 * c * (Nat.log 2 (200 * d ^ 2) + 2) + 1)
          ≤ (4 * Nat.sqrt d * (Nat.log 2 d + 10)) * ((4 * c + 8) * (Nat.log 2 d + 10)) := by
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hts) hL_le) hA
        _ = Nat.sqrt d * ((16 * c + 32) * (Nat.log 2 d + 10) ^ 2) := by ring
        _ ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul_left _ hmul_lt_sqrt
        _ ≤ d := Nat.sqrt_le d
    have hden_pos : 0 < 4 * t d * (Nat.log 2 (6 * d) + 3) := by
      have := ht1 d
      positivity
    exact (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hprod_le_d)
  have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk_bound
  have hkq : k ≤ (2 ^ b) ^ k :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega : 2 ≤ 2 ^ b) k)
  refine ⟨b, hb1, hd_le_2b, hblo, hbhi, ⟨hk1, hkq⟩, fun C hdepth hbot hdeg hpoly ↦ ?_⟩
  have hC := spFormula_nodeCount_ge_two_pow hb1 (by omega) hblo (ht1 d) rfl hk1
    hdepth hbot hdeg hpoly
  have hn_lt : d * 2 ^ b < 200 * d ^ 2 :=
    (Nat.mul_lt_mul_of_pos_left hbhi (by omega)).trans_eq (by ring)
  have hpow_lt : (d * 2 ^ b) ^ c < 2 ^ k := by
    have hn_le_pow2 : d * 2 ^ b ≤ 2 ^ (Nat.log 2 (200 * d ^ 2) + 1) := by
      exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) (200 * d ^ 2)).le.trans' hn_lt.le
    calc
      (d * 2 ^ b) ^ c
        ≤ (2 ^ (Nat.log 2 (200 * d ^ 2) + 1)) ^ c := Nat.pow_le_pow_left hn_le_pow2 c
      _ = 2 ^ ((Nat.log 2 (200 * d ^ 2) + 1) * c) := by rw [← pow_mul]
      _ < 2 ^ k := by
          refine Nat.pow_lt_pow_right (by decide) ?_
          nlinarith [hk_bound]
  exact hpow_lt.trans_le hC

/-- **Asymptotic subexponential depth-four `ΣΠΣΠ^{[t]}` lower bound** over every field `F`:
for any `0 ≤ ε < 1/2`, `0 < δ < 1/2 - ε`, and bottom product fan-in schedule
`1 ≤ t(d) ≤ C₀ * d^(2ε)` (covering every fixed constant `t` at `ε = 0`), for all sufficiently
large `d` there exists `b ≥ 1` with `2^b ∈ [100 d, 200 d)` such that every depth-`4`
`SPFormula` over `F` in `n = d * 2^b` variables of bottom fan-in `≤ t(d)` and `formalDegree ≤ d`
computing the explicit Galois-field Nisan–Wigderson polynomial satisfies
`2 ^ ((n : ℝ) ^ δ) ≤ (C.nodeCount : ℝ)`. -/
theorem eventually_two_pow_le_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      ∃ (b : ℕ) (hb : 1 ≤ b) (hd : d ≤ 2 ^ b),
        100 * d ≤ 2 ^ b ∧ 2 ^ b < 200 * d ∧
        let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
        (1 ≤ k ∧ k ≤ (2 ^ b) ^ k) ∧
        ∀ (C : Cslib.Circuits.Arithmetic.SPFormula F (d * 2 ^ b)),
          Cslib.Circuits.Arithmetic.SPFormula.productDepth C ≤ 2 →
          SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          Cslib.Circuits.Arithmetic.SPFormula.polynomial C =
            nwDesignPoly (nwDesignGaloisField Nat.prime_two hb hd k
              (min_le_left _ (2 ^ ((d + 1 - 2 * k) / t d))))
              Finset.univ (fun _ ↦ (1 : F)) →
          (2 : ℝ) ^ (((d * 2 ^ b : ℕ) : ℝ) ^ δ) ≤ (C.nodeCount : ℝ) := by
  let η : ℝ := (1 / 2 - ε - δ) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have h2η : 2 * δ + 2 * ε + η < 1 := by dsimp [η]; linarith
  let α : ℝ := 1 - 2 * ε - η
  have hα_pos : 0 < α - 2 * δ := by dsimp [η, α]; linarith
  let M : ℝ := 8 * C₀ * (12 / η + 3) * ((200 : ℝ) ^ δ + 1)
  have hM : 0 < M := by positivity
  have hpow_big : ∀ᶠ d : ℕ in Filter.atTop, M ≤ (d : ℝ) ^ (α - 2 * δ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (α - 2 * δ))
    have hm_pos : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm_inv : (1 : ℝ) / m ≤ α - 2 * δ := by
      rw [div_le_iff₀ hm_pos]
      have := (div_lt_iff₀ hα_pos).mp hm
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (M ^ m)
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun d hd ↦ ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_trans (le_max_right N 1) hd)
    have hdN : M ^ (m : ℝ) ≤ (d : ℝ) := by
      have hdm : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_trans (le_max_left N 1) hd)
      rw [Real.rpow_natCast]
      exact hN.le.trans hdm
    calc
      M = (M ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
          rw [← Real.rpow_mul hM.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      _ ≤ (d : ℝ) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hdN (by positivity)
      _ ≤ (d : ℝ) ^ (α - 2 * δ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 hm_inv
  filter_upwards [ht_ub, hpow_big, Filter.eventually_ge_atTop 10] with d htd hMd hd10
  obtain ⟨b, hb1, hblo, hbhi⟩ := exists_pow_two_between (d := d) (by omega)
  have hd_le_2b : d ≤ 2 ^ b := by omega
  let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h6d_real : (1 : ℝ) ≤ ((6 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6 * d)
  have hdη : (1 : ℝ) ≤ (d : ℝ) ^ η := Real.one_le_rpow hd_real hη.le
  have hlog_real : (Nat.log 2 (6 * d) + 3 : ℝ) ≤ (12 / η + 3) * (d : ℝ) ^ η := by
    have hlog2 : (Nat.log 2 (6 * d) : ℝ) ≤ Real.log (6 * d) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (6 * d) : ℝ) ≤ (6 * d : ℝ) := by
        have h : (2 ^ Nat.log 2 (6 * d) : ℕ) ≤ 6 * d := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast h
      have hlog_le := Real.log_le_log (by positivity) hpow
      rw [Real.log_rpow (by norm_num)] at hlog_le
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog_le
    have hlog_rpow := Real.log_le_rpow_div (show (0 : ℝ) ≤ (6 * d : ℝ) by positivity) hη
    have h6_rpow : (6 * (d : ℝ)) ^ η ≤ 6 ^ η * (d : ℝ) ^ η := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h6_bound : (6 : ℝ) ^ η ≤ 6 := by
      calc
        (6 : ℝ) ^ η ≤ (6 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 6 := Real.rpow_one 6
    have hlog2_pos : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
      rw [Real.exp_neg] at hexp
      have h12 : (1 : ℝ) / 2 < (Real.exp (1 / 2))⁻¹ := by linarith
      have hmul : (1 : ℝ) / 2 * Real.exp (1 / 2) < (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
        mul_lt_mul_of_pos_right h12 (Real.exp_pos _)
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
      have hexp_lt : Real.exp (1 / 2) < 2 := by linarith
      have hle := Real.log_le_log (Real.exp_pos _) hexp_lt.le
      simpa [Real.log_exp] using hle
    have h6dη : (6 * (d : ℝ)) ^ η ≤ 6 * (d : ℝ) ^ η :=
      h6_rpow.trans (mul_le_mul_of_nonneg_right h6_bound (by positivity))
    have hdiv_le : Real.log (6 * (d : ℝ)) / Real.log 2 ≤ ((6 * (d : ℝ)) ^ η / η) / (1 / 2) :=
      div_le_div₀ (by positivity) hlog_rpow (by norm_num) hlog2_pos
    calc
      (Nat.log 2 (6 * d) + 3 : ℝ)
        ≤ Real.log (6 * d) / Real.log 2 + 3 := by linarith
      _ ≤ ((6 * (d : ℝ)) ^ η / η) / (1 / 2) + 3 * (d : ℝ) ^ η := by linarith
      _ = 2 * ((6 * (d : ℝ)) ^ η / η) + 3 * (d : ℝ) ^ η := by ring
      _ ≤ 2 * (6 * (d : ℝ) ^ η / η) + 3 * (d : ℝ) ^ η := by gcongr
      _ = (12 / η + 3) * (d : ℝ) ^ η := by ring
  let D_nat := 4 * t d * (Nat.log 2 (6 * d) + 3)
  have hD_pos : 0 < D_nat := by have := ht1 d; positivity
  have hD_le : (D_nat : ℝ) ≤ 4 * C₀ * (12 / η + 3) * (d : ℝ) ^ (2 * ε + η) := by
    have hlog_nat : ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ) ≤ (12 / η + 3) * (d : ℝ) ^ η := by
      push_cast; exact hlog_real
    have hD_eq : (D_nat : ℝ) = 4 * (t d : ℝ) * ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ) := by
      simp [D_nat]
    rw [hD_eq]
    calc
      4 * (t d : ℝ) * ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ)
        ≤ 4 * (C₀ * (d : ℝ) ^ (2 * ε)) * ((12 / η + 3) * (d : ℝ) ^ η) := by gcongr
      _ = 4 * C₀ * (12 / η + 3) * ((d : ℝ) ^ (2 * ε) * (d : ℝ) ^ η) := by ring
      _ = 4 * C₀ * (12 / η + 3) * (d : ℝ) ^ (2 * ε + η) := by
          rw [← Real.rpow_add hd_pos]
  have hd_lt_mul : d < D_nat * (k + 1) := by
    have hmod := Nat.mod_lt d hD_pos
    have hdiv := Nat.div_add_mod d D_nat
    change D_nat * k + d % D_nat = d at hdiv
    nlinarith
  have hd_split : (d : ℝ) = (d : ℝ) ^ (2 * ε + η) * (d : ℝ) ^ α := by
    rw [← Real.rpow_add hd_pos, show (2 * ε + η) + α = 1 by simp [α], Real.rpow_one]
  have hd_lt_real : (d : ℝ) < 4 * C₀ * (12 / η + 3) * (d : ℝ) ^ (2 * ε + η) * ((k : ℝ) + 1) := by
    have hd_nat : (d : ℝ) < (D_nat : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hd_lt_mul
    exact hd_nat.trans_le (mul_le_mul_of_nonneg_right hD_le (by positivity))
  have hd_α_lt : (d : ℝ) ^ α < 4 * C₀ * (12 / η + 3) * ((k : ℝ) + 1) := by
    have hpow_pos : 0 < (d : ℝ) ^ (2 * ε + η) := by positivity
    have hlt : (d : ℝ) ^ (2 * ε + η) * (d : ℝ) ^ α <
        (d : ℝ) ^ (2 * ε + η) * (4 * C₀ * (12 / η + 3) * ((k : ℝ) + 1)) := by
      calc
        (d : ℝ) ^ (2 * ε + η) * (d : ℝ) ^ α = (d : ℝ) := hd_split.symm
        _ < 4 * C₀ * (12 / η + 3) * (d : ℝ) ^ (2 * ε + η) * ((k : ℝ) + 1) := hd_lt_real
        _ = (d : ℝ) ^ (2 * ε + η) * (4 * C₀ * (12 / η + 3) * ((k : ℝ) + 1)) := by ring
    exact lt_of_mul_lt_mul_left hlt hpow_pos.le
  have h200_le_k : (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) + 1 < (k : ℝ) := by
    have hα_split : (d : ℝ) ^ α = (d : ℝ) ^ (α - 2 * δ) * (d : ℝ) ^ (2 * δ) := by
      rw [← Real.rpow_add hd_pos, show α - 2 * δ + 2 * δ = α by ring]
    have hd2δ : (1 : ℝ) ≤ (d : ℝ) ^ (2 * δ) := Real.one_le_rpow hd_real (by linarith)
    have h200δ : (1 : ℝ) ≤ (200 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) hδ0.le
    have hM_mul : 4 * C₀ * (12 / η + 3) * (2 * ((200 : ℝ) ^ δ + 1) * (d : ℝ) ^ (2 * δ)) ≤
        (d : ℝ) ^ α := by
      rw [hα_split, show 4 * C₀ * (12 / η + 3) * (2 * ((200 : ℝ) ^ δ + 1) * (d : ℝ) ^ (2 * δ)) =
        M * (d : ℝ) ^ (2 * δ) by simp [M]; ring]
      exact mul_le_mul_of_nonneg_right hMd (by positivity)
    have hfactor : 0 < 4 * C₀ * (12 / η + 3) := by positivity
    have hmid : 2 * ((200 : ℝ) ^ δ + 1) * (d : ℝ) ^ (2 * δ) < (k : ℝ) + 1 :=
      lt_of_mul_lt_mul_left (hM_mul.trans_lt hd_α_lt) hfactor.le
    have hlow : (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) + 2 ≤
        2 * ((200 : ℝ) ^ δ + 1) * (d : ℝ) ^ (2 * δ) := by nlinarith
    linarith
  have hk1 : 1 ≤ k := by
    have hpos_rhs : (1 : ℝ) < (k : ℝ) := by
      have : 0 ≤ (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by positivity
      linarith
    exact_mod_cast hpos_rhs.le
  have hkq : k ≤ (2 ^ b) ^ k :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega : 2 ≤ 2 ^ b) k)
  refine ⟨b, hb1, hd_le_2b, hblo, hbhi, ⟨hk1, hkq⟩, fun C hdepth hbot hdeg hpoly ↦ ?_⟩
  have hC := spFormula_nodeCount_ge_two_pow hb1 (by omega) hblo (ht1 d) rfl hk1
    hdepth hbot hdeg hpoly
  have hn_lt : d * 2 ^ b ≤ 200 * d ^ 2 :=
    (Nat.mul_le_mul_left d hbhi.le).trans_eq (by ring)
  have hn_rpow_le : ((d * 2 ^ b : ℕ) : ℝ) ^ δ ≤ (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by
    have hn_real : ((d * 2 ^ b : ℕ) : ℝ) ≤ 200 * (d : ℝ) ^ 2 := by
      exact_mod_cast hn_lt
    calc
      ((d * 2 ^ b : ℕ) : ℝ) ^ δ ≤ (200 * (d : ℝ) ^ 2) ^ δ :=
        Real.rpow_le_rpow (by positivity) hn_real hδ0.le
      _ = (200 : ℝ) ^ δ * ((d : ℝ) ^ 2) ^ δ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ = (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
        norm_num
  have hexp_le : ((d * 2 ^ b : ℕ) : ℝ) ^ δ ≤ (k : ℝ) := by linarith
  have h2_le_2k : (2 : ℝ) ^ (((d * 2 ^ b : ℕ) : ℝ) ^ δ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans_eq ?_
    rw [Real.rpow_natCast]; norm_cast
  have hC_real : ((2 ^ k : ℕ) : ℝ) ≤ (C.nodeCount : ℝ) := by exact_mod_cast hC
  exact h2_le_2k.trans hC_real

end Asymptotics

end PaperLib.Computability.Circuit
