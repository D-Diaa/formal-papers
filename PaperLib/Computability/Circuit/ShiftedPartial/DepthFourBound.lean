/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import PaperLib.Computability.Circuit.ShiftedPartial.Basic

import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.BorderAlgebra

/-!
# Product-of-Low-Degree Shifted Partial Derivative Upper Bounds for Depth-Four Formulas

This module establishes characteristic-free upper bounds on the `(k, ℓ)`-shifted partial
derivative dimension `shiftedPartialDim` for products and powers of bounded-degree polynomials,
sums of powers, greedy factorizations of bounded formal degree, and unbounded-fan-in depth-four
(`SPFormula` of `productDepth ≤ 2`) arithmetic formulas and their `LaurentSeries` border
approximations.

## Main definitions

* `PaperLib.Computability.Circuit.SPFormula.formalDegree`: syntactic formal degree of an
  unbounded-fan-in `SPFormula`.
* `PaperLib.Computability.Circuit.SPFormula.HasBottomProdFanInLe`: predicate asserting that
  every product-depth-`1` product gate has fan-in at most `t`.
* `PaperLib.Computability.Circuit.SPFormula.HasTopProdFanInLe`: predicate asserting that every
  top-level product gate (above any bottom product gates, below top sum layers) has fan-in at
  most `a`.
* `PaperLib.Computability.Circuit.SPFormula.IsHomogeneous`: syntactic homogeneity of an
  `SPFormula` of degree `d`.

## Main results

* `PaperLib.Computability.Circuit.hasseDeriv_prod_mem_span`: generalized Hasse–Leibniz product
  rule for arbitrary finite products.
* `PaperLib.Computability.Circuit.shiftedPartialDim_prod_le_min`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_prod_le`: shifted partial derivative upper
  bound for products of `a` polynomials of degree at most `t`.
* `PaperLib.Computability.Circuit.shiftedPartialDim_pow_le`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_sum_pow_le`: Kayal's upper bound for high
  powers and sums of powers of bounded-degree polynomials.
* `PaperLib.Computability.Circuit.exists_grouped_prod_le_deg`: greedy factor-grouping lemma
  reducing a product of degree-`≤ t` polynomials with total degree sum `≤ D` to at most
  `2 * D / (t + 1) + 1` factors.
* `PaperLib.Computability.Circuit.shiftedPartialDim_sum_prod_le`,
  `PaperLib.Computability.Circuit.shiftedPartialDim_sum_prod_deg_le`,
  `SPFormula.shiftedPartialDim_le_of_productDepth_le_two`,
  `SPFormula.shiftedPartialDim_le_of_productDepth_le_two_of_formalDegree_le`,
  `SPFormula.border_shiftedPartialDim_le`: depth-four
  `ΣΠΣΠ^{[t]}` upper bounds for explicit formulas and border approximations over any field.

## References

* A. Gupta, P. Kamath, N. Kayal, and R. Saptharishi, *Approaching the chasm at depth four*,
  J. ACM 63 (2016), no. 4, Art. 33.
* N. Kayal, *An exponential lower bound for the sum of powers of bounded degree polynomials*,
  ECCC TR12-081, 2012.
* X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science, Now Publishers, 2010,
  `doi:10.1561/9781601984814`.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries

/-! ### 1. Generalized Hasse–Leibniz Product Rule and Low-Degree Product Bounds -/

section ProductBounds

private lemma finset_sum_degree_eq_degree_sum {σ ι : Type*} (s : Finset ι)
    (β : ι → (σ →₀ ℕ)) :
    (∑ j ∈ s, β j).degree = ∑ j ∈ s, (β j).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

private lemma finsupp_eq_zero_of_degree_eq_zero {σ : Type*} {α : σ →₀ ℕ}
    (h : α.degree = 0) : α = 0 := by
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ α.support
  · have hle : α x ≤ α.degree := by
      change α x ≤ ∑ y ∈ α.support, α y
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
    omega
  · exact Finsupp.notMem_support_iff.mp hx

/-- **Generalized Hasse–Leibniz product rule**: for any finite index set `s`, `Q : ι → R[σ]`,
and multi-index `α : σ →₀ ℕ`, `hasseDeriv α (∏ j ∈ s, Q j)` lies in the `R`-span of
`∏ j ∈ s, hasseDeriv (β j) (Q j)` over tuples `β` supported on `s` with `∑ j ∈ s, β j = α`. -/
theorem hasseDeriv_prod_mem_span {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (Q : ι → MvPolynomial σ R) (α : σ →₀ ℕ) :
    MvPolynomial.hasseDeriv α (∏ j ∈ s, Q j) ∈
      Submodule.span R
        ((fun β : ι → (σ →₀ ℕ) ↦ ∏ j ∈ s, MvPolynomial.hasseDeriv (β j) (Q j)) ''
          { β : ι → (σ →₀ ℕ) | (∀ j ∉ s, β j = 0) ∧ ∑ j ∈ s, β j = α }) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    by_cases hα : α = 0
    · subst hα
      simp only [Finset.prod_empty, MvPolynomial.hasseDeriv_zero, LinearMap.id_apply]
      refine Submodule.subset_span ⟨fun _ ↦ 0, ⟨fun _ _ ↦ rfl, by simp⟩, by simp⟩
    · have hdeg : (1 : MvPolynomial σ R).totalDegree < α.degree := by
        rw [MvPolynomial.totalDegree_one]
        by_contra h0
        exact hα (finsupp_eq_zero_of_degree_eq_zero (Nat.eq_zero_of_not_pos h0))
      rw [Finset.prod_empty, MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt hdeg]
      exact Submodule.zero_mem _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.hasseDeriv_mul]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    replace hp : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hih := ih p.2
    refine Submodule.span_induction
      (p := fun f _ ↦ MvPolynomial.hasseDeriv p.1 (Q a) * f ∈ Submodule.span R _)
      ?_ ?_ ?_ ?_ hih
    · rintro _ ⟨β, ⟨hβout, hβsum⟩, rfl⟩
      let β' : ι → (σ →₀ ℕ) := Function.update β a p.1
      have hβ'_out : ∀ j ∉ insert a s, β' j = 0 := by
        intro j hj
        have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
        have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simp [β', Function.update_of_ne hja, hβout j hjs]
      have hβ'_sum : ∑ j ∈ insert a s, β' j = α := by
        rw [Finset.sum_insert ha]
        have hrest : ∑ j ∈ s, β' j = ∑ j ∈ s, β j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [β', Function.update_of_ne hja]
        rw [hrest, hβsum]
        simp [β', hp]
      have hprod : ∏ j ∈ insert a s, MvPolynomial.hasseDeriv (β' j) (Q j) =
          MvPolynomial.hasseDeriv p.1 (Q a) * ∏ j ∈ s, MvPolynomial.hasseDeriv (β j) (Q j) := by
        rw [Finset.prod_insert ha]
        have hrest : ∏ j ∈ s, MvPolynomial.hasseDeriv (β' j) (Q j) =
            ∏ j ∈ s, MvPolynomial.hasseDeriv (β j) (Q j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [β', Function.update_of_ne hja]
        rw [hrest]
        simp [β']
      rw [← hprod]
      exact Submodule.subset_span ⟨β', ⟨hβ'_out, hβ'_sum⟩, rfl⟩
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu

private lemma totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial σ R) :
    (∏ j ∈ s, g j).totalDegree ≤ ∑ j ∈ s, (g j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma product_generator_span {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {a t : ℕ} {Q : Fin a → MvPolynomial σ F}
    (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t) (k ℓ : ℕ)
    (α γ : σ →₀ ℕ) (hα : α.degree = k) (hγ : γ.degree ≤ ℓ)
    (β : Fin a → (σ →₀ ℕ)) (hβsum : ∑ j : Fin a, β j = α) :
    MvPolynomial.monomial γ (1 : F) * ∏ j : Fin a, MvPolynomial.hasseDeriv (β j) (Q j) ∈
      Submodule.span F
        (Set.range fun p :
            ((Finset.univ : Finset (Fin a)).powersetCard (min a k) ×
              ((Finset.range (ℓ + k * (t - 1) + 1)).biUnion
                ((Finset.univ : Finset σ).finsuppAntidiag ·))) ↦
          MvPolynomial.monomial p.2.1 (1 : F) *
            ∏ j ∈ (Finset.univ : Finset (Fin a)) \ p.1.1, Q j) := by
  classical
  let r := min a k
  let M := ℓ + k * (t - 1)
  let S₀ : Finset (Fin a) := Finset.univ.filter fun j ↦ β j ≠ 0
  have hS₀_card_le_k : S₀.card ≤ k := by
    have h1 : ∀ j ∈ S₀, 1 ≤ (β j).degree := by
      intro j hj
      have hne : β j ≠ 0 := (Finset.mem_filter.mp hj).2
      by_contra h0
      exact hne (finsupp_eq_zero_of_degree_eq_zero (Nat.eq_zero_of_not_pos h0))
    calc
      S₀.card = ∑ _j ∈ S₀, 1 := by simp
      _ ≤ ∑ j ∈ S₀, (β j).degree := Finset.sum_le_sum h1
      _ ≤ ∑ j : Fin a, (β j).degree :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ S₀)
      _ = (∑ j : Fin a, β j).degree := (finset_sum_degree_eq_degree_sum Finset.univ β).symm
      _ = k := by rw [hβsum, hα]
  have hS₀_card_le_a : S₀.card ≤ a := by
    calc
      S₀.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ S₀
      _ = a := Fintype.card_fin a
  have hS₀_le_r : S₀.card ≤ r := le_min hS₀_card_le_a hS₀_card_le_k
  have hr_le_card : r ≤ Fintype.card (Fin a) := by
    rw [Fintype.card_fin a]
    exact min_le_left a k
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀_le_r hr_le_card
  have hβ_zero_outside : ∀ j ∈ (Finset.univ : Finset (Fin a)) \ S, β j = 0 := by
    intro j hj
    have hjnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hjnotS₀ : j ∉ S₀ := fun h ↦ hjnotS (hS₀S h)
    by_contra hne
    exact hjnotS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hsplit : ∏ j : Fin a, MvPolynomial.hasseDeriv (β j) (Q j) =
      (∏ j ∈ S, MvPolynomial.hasseDeriv (β j) (Q j)) *
        (∏ j ∈ (Finset.univ : Finset (Fin a)) \ S, Q j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hβ_zero_outside j hj, MvPolynomial.hasseDeriv_zero, LinearMap.id_apply]
  rw [hsplit, ← mul_assoc]
  let H : MvPolynomial σ F :=
    MvPolynomial.monomial γ (1 : F) * ∏ j ∈ S, MvPolynomial.hasseDeriv (β j) (Q j)
  change H * ∏ j ∈ (Finset.univ : Finset (Fin a)) \ S, Q j ∈ _
  by_cases hkill : ∃ j ∈ S, (Q j).totalDegree < (β j).degree
  · obtain ⟨j, hjS, hjlt⟩ := hkill
    have hj0 : MvPolynomial.hasseDeriv (β j) (Q j) = 0 :=
      MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt hjlt
    have hH0 : H = 0 := by
      dsimp [H]
      rw [Finset.prod_eq_zero hjS hj0, mul_zero]
    rw [hH0, zero_mul]
    exact Submodule.zero_mem _
  · push Not at hkill
    have hβ_sum_S : ∑ j ∈ S, (β j).degree = k := by
      have hrest : ∑ j ∈ (Finset.univ : Finset (Fin a)) \ S, (β j).degree = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hβ_zero_outside j hj, map_zero]
      have htot := Finset.sum_sdiff (Finset.subset_univ S) (f := fun j ↦ (β j).degree)
      rw [hrest, zero_add] at htot
      rw [htot, ← finset_sum_degree_eq_degree_sum Finset.univ β, hβsum, hα]
    have hβ_le_t : ∀ j ∈ S, (β j).degree ≤ t := fun j hj ↦ (hkill j hj).trans (hQ j)
    have hsum_add : ∑ j ∈ S, (t - (β j).degree) + k = r * t := by
      calc
        ∑ j ∈ S, (t - (β j).degree) + k
          = ∑ j ∈ S, (t - (β j).degree) + ∑ j ∈ S, (β j).degree := by rw [hβ_sum_S]
        _ = ∑ j ∈ S, ((t - (β j).degree) + (β j).degree) := Finset.sum_add_distrib.symm
        _ = ∑ _j ∈ S, t := Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hβ_le_t j hj)
        _ = r * t := by rw [Finset.sum_const, smul_eq_mul, hScard]
    have hsum_sub : ∑ j ∈ S, (t - (β j).degree) = r * t - k := by omega
    have hrk_le : r * t - k ≤ k * (t - 1) := by
      have hrk : r ≤ k := min_le_right a k
      have hrt : r * t ≤ k * t := Nat.mul_le_mul_right t hrk
      have hkt : k * t - k = k * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hHdeg : H.totalDegree ≤ M := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hγdeg : (MvPolynomial.monomial γ (1 : F)).totalDegree ≤ ℓ := by
        rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
        exact hγ
      have hPdeg : (∏ j ∈ S, MvPolynomial.hasseDeriv (β j) (Q j)).totalDegree ≤
          ∑ j ∈ S, (t - (β j).degree) := by
        refine (totalDegree_finset_prod_le S _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        refine (MvPolynomial.totalDegree_hasseDeriv_le (β j) (Q j)).trans ?_
        exact Nat.sub_le_sub_right (hQ j) _
      rw [hsum_sub] at hPdeg
      omega
    have hHsum : H = ∑ δ ∈ H.support, H.coeff δ • MvPolynomial.monomial δ (1 : F) := by
      conv_lhs => rw [H.as_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hHsum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun δ hδ ↦ ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hδdeg : δ.degree ≤ M := by
      have hle : δ.degree ≤ H.totalDegree := by
        rw [Finsupp.degree_eq_sum]
        have hle' := MvPolynomial.le_totalDegree hδ
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle'
      exact hle.trans hHdeg
    let S' : (Finset.univ : Finset (Fin a)).powersetCard r :=
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩
    let δ' : (Finset.range (M + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) :=
      ⟨δ, Finset.mem_biUnion.mpr ⟨δ.degree, Finset.mem_range.mpr (Nat.lt_succ_of_le hδdeg),
        Finset.mem_finsuppAntidiag.mpr ⟨by rw [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩⟩⟩
    exact ⟨(S', δ'), rfl⟩

/-- **Product-of-low-degree upper bound on `Γ_{k, ℓ}`**: if `Q₀, …, Q_{a-1} ∈ F[σ]` each have
total degree at most `t`, then
`Γ_{k, ℓ}(∏ j, Q j) ≤ choose a (min a k) * choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_prod_le_min {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {a t : ℕ} {Q : Fin a → MvPolynomial σ F} (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t)
    (k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∏ j : Fin a, Q j) ≤
      Nat.choose a (min a k) *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.min_zero, Nat.choose_zero_right, zero_mul, add_zero, one_mul]
      have hdeg0 : (∏ j : Fin a, Q j).totalDegree = 0 := by
        have hle : (∏ j : Fin a, Q j).totalDegree ≤ ∑ _j : Fin a, 0 :=
          (totalDegree_finset_prod_le Finset.univ Q).trans
            (Finset.sum_le_sum fun j _ ↦ hQ j)
        simp only [Finset.sum_const_zero, Nat.le_zero] at hle
        exact hle
      simpa [hdeg0] using shiftedPartialDim_le_card_monomials (F := F) 0 ℓ (∏ j : Fin a, Q j)
    · have hlt : (∏ j : Fin a, Q j).totalDegree < k := by
        have hle : (∏ j : Fin a, Q j).totalDegree ≤ ∑ _j : Fin a, 0 :=
          (totalDegree_finset_prod_le Finset.univ Q).trans
            (Finset.sum_le_sum fun j _ ↦ hQ j)
        simp only [Finset.sum_const_zero] at hle
        omega
      rw [shiftedPartialDim_eq_zero_of_totalDegree_lt hlt]
      exact Nat.zero_le _
  · let r := min a k
    let M := ℓ + k * (t - 1)
    let Sset := (Finset.univ : Finset (Fin a)).powersetCard r
    let Dset := (Finset.range (M + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
    let g : Sset × Dset → MvPolynomial σ F := fun p ↦
      MvPolynomial.monomial p.2.1 (1 : F) * ∏ j ∈ (Finset.univ : Finset (Fin a)) \ p.1.1, Q j
    let G : Finset (MvPolynomial σ F) := Finset.univ.image g
    have hsub : shiftedPartialSpace F k ℓ (∏ j : Fin a, Q j) ≤
        Submodule.span F (G : Set (MvPolynomial σ F)) := by
      rw [shiftedPartialSpace_def, Submodule.span_le]
      rintro _ ⟨α, γ, hα, hγ, rfl⟩
      have hprod_mem := hasseDeriv_prod_mem_span (Finset.univ : Finset (Fin a)) Q α
      refine Submodule.span_induction
        (p := fun f _ ↦
          MvPolynomial.monomial γ (1 : F) * f ∈ Submodule.span F (G : Set (MvPolynomial σ F)))
        ?_ ?_ ?_ ?_ hprod_mem
      · rintro _ ⟨β, ⟨_, hβsum⟩, rfl⟩
        have hmem := product_generator_span hQ k ℓ α γ hα hγ β hβsum
        simpa [G] using hmem
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
    have hcard : Fintype.card (Sset × Dset) =
        Nat.choose a r * Nat.choose (Fintype.card σ + M) (Fintype.card σ) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        card_biUnion_finsuppAntidiag]
    calc
      shiftedPartialDim F k ℓ (∏ j : Fin a, Q j)
        ≤ Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) :=
          Submodule.finrank_mono hsub
      _ ≤ G.card := by
          simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
      _ ≤ Fintype.card (Sset × Dset) := by
          simpa [G, Fintype.card_coe] using (Finset.card_image_le (s := Finset.univ) (f := g))
      _ = Nat.choose a r * Nat.choose (Fintype.card σ + M) (Fintype.card σ) := hcard

/-- Product-of-low-degree upper bound on `Γ_{k, ℓ}` when `k ≤ a`. -/
theorem shiftedPartialDim_prod_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {a t : ℕ} {Q : Fin a → MvPolynomial σ F} (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t)
    {k : ℕ} (hk : k ≤ a) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∏ j : Fin a, Q j) ≤
      Nat.choose a k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  simpa [min_eq_right hk] using shiftedPartialDim_prod_le_min hQ k ℓ

end ProductBounds

/-! ### 2. Kayal's Power and Sum-of-Powers Upper Bounds -/

section PowerBounds

/-- **Kayal's power upper bound**: for any `Q ∈ F[σ]` of total degree at most `t` and any
`m, k, ℓ ∈ ℕ`, `Γ_{k, ℓ}(Q^m) ≤ choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_pow_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {t : ℕ} {Q : MvPolynomial σ F} (hQ : Q.totalDegree ≤ t) (m k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (Q ^ m) ≤
      Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul, add_zero]
      have hdeg0 : (Q ^ m).totalDegree = 0 := by
        have hle := (MvPolynomial.totalDegree_pow Q m).trans (Nat.mul_le_mul_left m hQ)
        omega
      simpa [hdeg0] using shiftedPartialDim_le_card_monomials (F := F) 0 ℓ (Q ^ m)
    · have hlt : (Q ^ m).totalDegree < k := by
        have hle := (MvPolynomial.totalDegree_pow Q m).trans (Nat.mul_le_mul_left m hQ)
        omega
      rw [shiftedPartialDim_eq_zero_of_totalDegree_lt hlt]
      exact Nat.zero_le _
  · let r := min m k
    let M := ℓ + k * (t - 1)
    let Dset := (Finset.range (M + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
    let g : Dset → MvPolynomial σ F := fun δ ↦
      MvPolynomial.monomial δ.1 (1 : F) * Q ^ (m - r)
    let G : Finset (MvPolynomial σ F) := Finset.univ.image g
    have hQm : Q ^ m = ∏ _j : Fin m, Q := by simp
    have hsub : shiftedPartialSpace F k ℓ (Q ^ m) ≤
        Submodule.span F (G : Set (MvPolynomial σ F)) := by
      rw [hQm, shiftedPartialSpace_def, Submodule.span_le]
      rintro _ ⟨α, γ, hα, hγ, rfl⟩
      have hprod_mem :=
        hasseDeriv_prod_mem_span (Finset.univ : Finset (Fin m)) (fun _ ↦ Q) α
      refine Submodule.span_induction
        (p := fun f _ ↦
          MvPolynomial.monomial γ (1 : F) * f ∈ Submodule.span F (G : Set (MvPolynomial σ F)))
        ?_ ?_ ?_ ?_ hprod_mem
      · rintro _ ⟨β, ⟨_, hβsum⟩, rfl⟩
        let Sset := (Finset.univ : Finset (Fin m)).powersetCard r
        let gprod : Sset × Dset → MvPolynomial σ F := fun p ↦
          MvPolynomial.monomial p.2.1 (1 : F) *
            ∏ _j ∈ (Finset.univ : Finset (Fin m)) \ p.1.1, Q
        have hmem_prod := product_generator_span (fun _ : Fin m ↦ hQ) k ℓ α γ hα hγ β hβsum
        have hrange_sub : Submodule.span F (Set.range gprod) ≤
            Submodule.span F (G : Set (MvPolynomial σ F)) := by
          rw [Submodule.span_le]
          rintro _ ⟨⟨S, δ⟩, rfl⟩
          have hScard : S.1.card = r := (Finset.mem_powersetCard.mp S.2).2
          have hpow : ∏ _j ∈ (Finset.univ : Finset (Fin m)) \ S.1, Q = Q ^ (m - r) := by
            rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Fintype.card_fin, hScard]
          refine Submodule.subset_span ?_
          simp only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨δ, by dsimp [gprod, g]; rw [hpow]⟩
        exact hrange_sub hmem_prod
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
    calc
      shiftedPartialDim F k ℓ (Q ^ m)
        ≤ Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) :=
          Submodule.finrank_mono hsub
      _ ≤ G.card := by
          simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
      _ ≤ Fintype.card Dset := by
          simpa [G, Fintype.card_coe] using (Finset.card_image_le (s := Finset.univ) (f := g))
      _ = Nat.choose (Fintype.card σ + M) (Fintype.card σ) := by
          rw [Fintype.card_coe, card_biUnion_finsuppAntidiag]

/-- **Kayal's sum-of-powers upper bound**: for any finite sum `∑ i ∈ s, c i • Q i ^ m i`
where each `Q i` has total degree at most `t`,
`Γ_{k, ℓ}(∑ i ∈ s, c i • Q i ^ m i) ≤ s.card * choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_sum_pow_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (Q : ι → MvPolynomial σ F) (m : ι → ℕ)
    {t : ℕ} (hQ : ∀ i ∈ s, (Q i).totalDegree ≤ t) (k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • Q i ^ m i) ≤
      s.card * Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  calc
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • Q i ^ m i)
      ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (c i • Q i ^ m i) := shiftedPartialDim_sum_le s k ℓ _
    _ ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (Q i ^ m i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Submodule.finrank_mono (shiftedPartialSpace_smul_le k ℓ (c i) (Q i ^ m i))
    _ ≤ ∑ _i ∈ s, Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact shiftedPartialDim_pow_le (hQ i hi) (m i) k ℓ
    _ = s.card * Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        simp [Finset.sum_const, smul_eq_mul]

end PowerBounds

/-! ### 3. Greedy Factor Grouping and Depth-Four Formula Bounds -/

section GreedyGrouping

private lemma list_prod_eq_merge {R : Type*} [CommMonoid R]
    (pre mid post : List R) (a b : R) :
    ((a * b) :: (pre ++ mid ++ post)).prod = (pre ++ a :: mid ++ b :: post).prod := by
  simp only [List.prod_cons, List.prod_append]
  ac_rfl

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ j : Fin L.length, f L[j.1] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    simpa [List.length_cons] using
      Fin.sum_univ_succ (fun j : Fin (a :: L).length ↦ f (a :: L)[j.1])

/-- **Greedy factor grouping**: given `t ≥ 1` and a list `L` of polynomials of degree `≤ t`
with degree sum `≤ D`, grouping pairs whose degree sum is `≤ t` yields a list `L'` with
`L'.prod = L.prod`, every element of degree `≤ t`, and `L'.length ≤ 2 * D / (t + 1) + 1`. -/
theorem exists_grouped_prod_le_deg {R : Type*} [CommSemiring R] {σ : Type*}
    {t D : ℕ} (ht : 1 ≤ t) (L : List (MvPolynomial σ R))
    (hL : ∀ Q ∈ L, Q.totalDegree ≤ t)
    (hD : (L.map MvPolynomial.totalDegree).sum ≤ D) :
    ∃ L' : List (MvPolynomial σ R),
      L'.prod = L.prod ∧
      (∀ Q ∈ L', Q.totalDegree ≤ t) ∧
      L'.length ≤ 2 * D / (t + 1) + 1 := by
  classical
  suffices h : ∀ n : ℕ, ∀ L : List (MvPolynomial σ R), L.length ≤ n →
      (∀ Q ∈ L, Q.totalDegree ≤ t) →
      (L.map MvPolynomial.totalDegree).sum ≤ D →
      ∃ L' : List (MvPolynomial σ R),
        L'.prod = L.prod ∧
        (∀ Q ∈ L', Q.totalDegree ≤ t) ∧
        L'.length ≤ 2 * D / (t + 1) + 1 from
    h L.length L le_rfl hL hD
  intro n
  induction n with
  | zero =>
    intro L hn hL _
    have h0 : L.length = 0 := Nat.eq_zero_of_le_zero hn
    exact ⟨L, rfl, hL, by rw [h0]; exact Nat.zero_le _⟩
  | succ n ih =>
    intro L hn hL hD
    by_cases hpair : L.Pairwise (fun a b ↦ t < a.totalDegree + b.totalDegree)
    · by_cases hlen : L.length ≤ 1
      · exact ⟨L, rfl, hL, hlen.trans (Nat.le_add_left 1 _)⟩
      · have hlen2 : 2 ≤ L.length := by omega
        have hne : ∀ (i j : Fin L.length), i ≠ j → t + 1 ≤ L[i].totalDegree + L[j].totalDegree := by
          intro i j hij
          change t + 1 ≤ L[i.1].totalDegree + L[j.1].totalDegree
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · have hlt' := List.pairwise_iff_getElem.mp hpair i j i.2 j.2 hlt; omega
          · have hlt' := List.pairwise_iff_getElem.mp hpair j i j.2 i.2 hlt; omega
        have hsmall_or : (∃ i₀ : Fin L.length, L[i₀].totalDegree ≤ t / 2) ∨
            (∀ i : Fin L.length, t / 2 < L[i].totalDegree) := by
          by_cases hex : ∃ i₀ : Fin L.length, L[i₀].totalDegree ≤ t / 2
          · exact Or.inl hex
          · push Not at hex
            exact Or.inr hex
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin L.length,
            ∀ j ∈ (Finset.univ : Finset (Fin L.length)).erase i₀,
              t + 1 ≤ 2 * L[j].totalDegree := by
          rcases hsmall_or with ⟨i₀, hi₀⟩ | hall
          · refine ⟨i₀, fun j hj ↦ ?_⟩
            have hne' : j ≠ i₀ := Finset.ne_of_mem_erase hj
            have hsum := hne j i₀ hne'
            omega
          · refine ⟨⟨0, by omega⟩, fun j _ ↦ ?_⟩
            have hj := hall j
            omega
        have hsum_fin : ∑ j : Fin L.length, L[j].totalDegree =
            (L.map MvPolynomial.totalDegree).sum :=
          (list_map_sum_eq_fin_sum L MvPolynomial.totalDegree).symm
        have hmul : (L.length - 1) * (t + 1) ≤ 2 * D := by
          calc
            (L.length - 1) * (t + 1)
              = ((Finset.univ : Finset (Fin L.length)).erase i₀).card * (t + 1) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                  Fintype.card_fin]
            _ = ∑ _j ∈ (Finset.univ : Finset (Fin L.length)).erase i₀, (t + 1) := by
                simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin L.length)).erase i₀, 2 * L[j].totalDegree :=
                Finset.sum_le_sum hi₀
            _ ≤ ∑ j : Fin L.length, 2 * L[j].totalDegree :=
                Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
            _ = 2 * ∑ j : Fin L.length, L[j].totalDegree := by
                rw [← Finset.mul_sum]
            _ = 2 * (L.map MvPolynomial.totalDegree).sum := by rw [hsum_fin]
            _ ≤ 2 * D := Nat.mul_le_mul_left 2 hD
        have hdiv : L.length - 1 ≤ 2 * D / (t + 1) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        exact ⟨L, rfl, hL, by omega⟩
    · rw [List.pairwise_iff_getElem] at hpair
      push Not at hpair
      obtain ⟨i, j, hi, hj, hij, hdeg_ij⟩ := hpair
      let a := L[i]
      let b := L[j]
      let pre := L.take i
      let mid := (L.drop (i + 1)).take (j - i - 1)
      let post := L.drop (j + 1)
      have hL_split : L = pre ++ a :: mid ++ b :: post := by
        have h1 : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
        have hdrop_j : L.drop j = b :: post := by
          rw [← List.cons_getElem_drop_succ]
        have htake_j : L.take j = pre ++ a :: mid := by
          have hj1 : L.take j = (L.take j).take i ++ (L.take j).drop i :=
            (List.take_append_drop i (L.take j)).symm
          rw [List.take_take, min_eq_left (Nat.le_of_lt hij)] at hj1
          have hi_take : i < (L.take j).length := by
            rw [List.length_take, min_eq_left hj.le]; exact hij
          have hget : (L.take j)[i] = a := by simp [a, List.getElem_take]
          have hdrop_i : (L.take j).drop i = a :: ((L.take j).drop (i + 1)) := by
            rw [← hget, ← List.cons_getElem_drop_succ]
          have hmid : (L.take j).drop (i + 1) = mid := by
            rw [List.drop_take, show j - (i + 1) = j - i - 1 by omega]
          rw [hj1, hdrop_i, hmid]
        rw [h1, htake_j, hdrop_j, List.append_assoc]
      let L₁ : List (MvPolynomial σ R) := (a * b) :: (pre ++ mid ++ post)
      have hlen₁ : L₁.length ≤ n := by
        have hlenL : L.length = pre.length + mid.length + post.length + 2 := by
          conv_lhs => rw [hL_split]
          simp [List.length_append]
          omega
        have hlenL₁ : L₁.length = pre.length + mid.length + post.length + 1 := by
          simp [L₁, List.length_append]
          omega
        omega
      have hL₁_deg : ∀ Q ∈ L₁, Q.totalDegree ≤ t := by
        intro Q hQ
        simp only [L₁, List.mem_cons, List.mem_append] at hQ
        rcases hQ with rfl | ((hQ | hQ) | hQ)
        · exact (MvPolynomial.totalDegree_mul a b).trans hdeg_ij
        · exact hL Q (by rw [hL_split]; simp [hQ])
        · exact hL Q (by rw [hL_split]; simp [hQ])
        · exact hL Q (by rw [hL_split]; simp [hQ])
      have hL₁_sum : (L₁.map MvPolynomial.totalDegree).sum ≤ D := by
        have hsum_split : (L.map MvPolynomial.totalDegree).sum =
            (pre.map MvPolynomial.totalDegree).sum + a.totalDegree +
            (mid.map MvPolynomial.totalDegree).sum + b.totalDegree +
            (post.map MvPolynomial.totalDegree).sum := by
          conv_lhs => rw [hL_split]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        have hsum₁ : (L₁.map MvPolynomial.totalDegree).sum =
            (a * b).totalDegree + (pre.map MvPolynomial.totalDegree).sum +
            (mid.map MvPolynomial.totalDegree).sum + (post.map MvPolynomial.totalDegree).sum := by
          simp only [L₁, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
          omega
        have hab : (a * b).totalDegree ≤ a.totalDegree + b.totalDegree :=
          MvPolynomial.totalDegree_mul a b
        omega
      obtain ⟨L', hL'prod, hL'deg, hL'len⟩ := ih L₁ hlen₁ hL₁_deg hL₁_sum
      refine ⟨L', ?_, hL'deg, hL'len⟩
      rw [hL'prod, hL_split]
      exact list_prod_eq_merge pre mid post a b

/-- **Sum-of-products shifted partial derivative bound** with uniform factor-count bound `a`. -/
theorem shiftedPartialDim_sum_prod_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial σ F))
    {a t k : ℕ} (ha : ∀ i ∈ s, (L i).length ≤ a)
    (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t) (hk : k ≤ a) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod) ≤
      s.card * Nat.choose a k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  calc
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod)
      ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (c i • (L i).prod) := shiftedPartialDim_sum_le s k ℓ _
    _ ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (L i).prod := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Submodule.finrank_mono (shiftedPartialSpace_smul_le k ℓ (c i) (L i).prod)
    _ ≤ ∑ _i ∈ s, Nat.choose a k *
          Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        let L' : List (MvPolynomial σ F) := L i ++ List.replicate (a - (L i).length) 1
        have hlen_le : (L i).length ≤ a := ha i hi
        have hlen : L'.length = a := by
          simp only [L', List.length_append, List.length_replicate]
          omega
        have hprod : (L i).prod = ∏ j : Fin a, L'[j.1] := by
          have h1 : (L i).prod = L'.prod := by simp [L', List.prod_append, List.prod_replicate]
          rw [h1, ← Fin.prod_univ_getElem L']
          exact Fintype.prod_equiv (finCongr hlen) _ _ fun _ ↦ rfl
        have hdeg' : ∀ j : Fin a, (L'[j.1]).totalDegree ≤ t := by
          intro j
          have hjmem : L'[j.1] ∈ L' := List.getElem_mem _
          simp only [L', List.mem_append, List.mem_replicate] at hjmem
          rcases hjmem with hmem | ⟨_, heq⟩
          · exact hdeg i hi _ hmem
          · rw [heq]; simp
        rw [hprod]
        exact shiftedPartialDim_prod_le hdeg' hk ℓ
    _ = s.card * Nat.choose a k *
          Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        simp [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- **Sum-of-products shifted partial derivative bound** via greedy grouping at degree sum `D`. -/
theorem shiftedPartialDim_sum_prod_deg_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial σ F))
    {D t k : ℕ} (ht : 1 ≤ t) (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t)
    (hD : ∀ i ∈ s, ((L i).map MvPolynomial.totalDegree).sum ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod) ≤
      s.card * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  have hgrp : ∀ i : ι, ∃ L' : List (MvPolynomial σ F),
      (i ∈ s → L'.prod = (L i).prod ∧ (∀ Q ∈ L', Q.totalDegree ≤ t) ∧
        L'.length ≤ 2 * D / (t + 1) + 1) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨L', h1, h2, h3⟩ := exists_grouped_prod_le_deg ht (L i) (hdeg i hi) (hD i hi)
      exact ⟨L', fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h ↦ False.elim (hi h)⟩
  choose L' hL' using hgrp
  have hsum_eq : (∑ i ∈ s, c i • (L i).prod) = ∑ i ∈ s, c i • (L' i).prod := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hL' i hi).1]
  rw [hsum_eq]
  exact shiftedPartialDim_sum_prod_le s c L' (fun i hi ↦ (hL' i hi).2.2)
    (fun i hi ↦ (hL' i hi).2.1) hk ℓ

end GreedyGrouping

/-! ### 4. Depth-Four `SPFormula` and Border Approximation Bounds -/

namespace SPFormula

open Cslib.Circuits

/-- Syntactic formal degree of an unbounded-fan-in `SPFormula`: `1` at input variables, `0` at
constants, maximum over children at sum gates, and sum over children at product gates. -/
@[expose] def formalDegree {K : Type*} {n : ℕ} : Cslib.Circuits.Arithmetic.SPFormula K n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 0
  | .gate (.add m _) G => (Finset.univ : Finset (Fin m)).sup fun j ↦ formalDegree (G j)
  | .gate (.mul m) G => ∑ j : Fin m, formalDegree (G j)

@[simp] theorem formalDegree_input {K : Type*} {n : ℕ} (i : Fin n) :
    formalDegree (.input i : Cslib.Circuits.Arithmetic.SPFormula K n) = 1 := rfl

@[simp] theorem formalDegree_const {K : Type*} {n : ℕ} (a : K) :
    formalDegree (Cslib.Circuits.Arithmetic.SPFormula.const a :
      Cslib.Circuits.Arithmetic.SPFormula K n) = 0 := rfl

@[simp] theorem formalDegree_add {K : Type*} {n m : ℕ} (c : Fin m → K)
    (G : Fin m → Cslib.Circuits.Arithmetic.SPFormula K n) :
    formalDegree (Cslib.Circuits.Arithmetic.SPFormula.add c G) =
      (Finset.univ : Finset (Fin m)).sup fun j ↦ formalDegree (G j) := rfl

@[simp] theorem formalDegree_mul {K : Type*} {n m : ℕ}
    (G : Fin m → Cslib.Circuits.Arithmetic.SPFormula K n) :
    formalDegree (Cslib.Circuits.Arithmetic.SPFormula.mul G) =
      ∑ j : Fin m, formalDegree (G j) := rfl

/-- Total degree of the polynomial computed by an `SPFormula` is at most its `formalDegree`. -/
theorem totalDegree_polynomial_le_formalDegree {K : Type*} [CommSemiring K] [Nontrivial K]
    {n : ℕ} (F : Cslib.Circuits.Arithmetic.SPFormula K n) :
    (Cslib.Circuits.Arithmetic.SPFormula.polynomial F).totalDegree ≤ formalDegree F := by
  induction F with
  | input i =>
    rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_input, formalDegree_input]
    exact (MvPolynomial.totalDegree_X (R := K) i).le
  | gate op G ih =>
    cases op with
    | const a =>
      rw [show Formula.gate (SigmaPiOp.const a) G =
          Cslib.Circuits.Arithmetic.SPFormula.const a by
        congr 1; funext j; exact Fin.elim0 j]
      simp
    | add m c =>
      change (Cslib.Circuits.Arithmetic.SPFormula.add c G).polynomial.totalDegree ≤
        formalDegree (Cslib.Circuits.Arithmetic.SPFormula.add c G)
      rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_add, formalDegree_add]
      classical
      have hsum : ∀ (t : Finset (Fin m)) (g : Fin m → MvPolynomial (Fin n) K),
          (∑ j ∈ t, g j).totalDegree ≤ t.sup fun j ↦ (g j).totalDegree := by
        intro t g
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih' =>
          rw [Finset.sum_insert ha, Finset.sup_insert]
          exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih')
      refine (hsum Finset.univ _).trans (Finset.sup_mono_fun fun j _ ↦ ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact ih j
    | mul m =>
      change (Cslib.Circuits.Arithmetic.SPFormula.mul G).polynomial.totalDegree ≤
        formalDegree (Cslib.Circuits.Arithmetic.SPFormula.mul G)
      rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_mul, formalDegree_mul]
      exact (totalDegree_finset_prod_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ih j)

/-- Predicate asserting that every product-depth-`1` product gate inside `F` has arity at most
`t`. -/
@[expose] def HasBottomProdFanInLe {K : Type*} {n : ℕ} (t : ℕ) :
    Cslib.Circuits.Arithmetic.SPFormula K n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ _) G => ∀ j, HasBottomProdFanInLe t (G j)
  | .gate (.mul m) G =>
      ((Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth = 1 → m ≤ t) ∧
        ∀ j, HasBottomProdFanInLe t (G j)

/-- Predicate asserting that every top-level product gate of `F` (above bottom product gates and
below the top sum layers) has arity at most `a`. -/
@[expose] def HasTopProdFanInLe {K : Type*} {n : ℕ} (a : ℕ) :
    Cslib.Circuits.Arithmetic.SPFormula K n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ _) G => ∀ j, HasTopProdFanInLe a (G j)
  | .gate (.mul m) _ => m ≤ a

/-- Syntactic homogeneity of an `SPFormula` of degree `d`. -/
inductive IsHomogeneous {K : Type*} {n : ℕ} :
    Cslib.Circuits.Arithmetic.SPFormula K n → ℕ → Prop
  | input (i : Fin n) : IsHomogeneous (.input i) 1
  | const (a : K) : IsHomogeneous (Cslib.Circuits.Arithmetic.SPFormula.const a) 0
  | add {m : ℕ} (c : Fin m → K) (G : Fin m → Cslib.Circuits.Arithmetic.SPFormula K n) (d : ℕ)
      (hG : ∀ j, IsHomogeneous (G j) d) :
      IsHomogeneous (Cslib.Circuits.Arithmetic.SPFormula.add c G) d
  | mul {m : ℕ} (G : Fin m → Cslib.Circuits.Arithmetic.SPFormula K n) (d : Fin m → ℕ)
      (hG : ∀ j, IsHomogeneous (G j) (d j)) :
      IsHomogeneous (Cslib.Circuits.Arithmetic.SPFormula.mul G) (∑ j, d j)

/-- Syntactic homogeneity at degree `d` bounds `formalDegree` by `d`. -/
theorem IsHomogeneous.formalDegree_le {K : Type*} {n d : ℕ}
    {F : Cslib.Circuits.Arithmetic.SPFormula K n} (h : IsHomogeneous F d) :
    formalDegree F ≤ d := by
  induction h with
  | input i => simp
  | const a => simp
  | add c G d hG ih =>
    rw [formalDegree_add]
    exact Finset.sup_le fun j _ ↦ ih j
  | mul G d hG ih =>
    rw [formalDegree_mul]
    exact Finset.sum_le_sum fun j _ ↦ ih j

/-- A syntactically homogeneous `SPFormula` of degree `d` computes a homogeneous polynomial of
degree `d`. -/
theorem IsHomogeneous.isHomogeneous_polynomial {K : Type*} [CommSemiring K] {n d : ℕ}
    {F : Cslib.Circuits.Arithmetic.SPFormula K n} (h : IsHomogeneous F d) :
    (Cslib.Circuits.Arithmetic.SPFormula.polynomial F).IsHomogeneous d := by
  induction h with
  | input i => simpa using MvPolynomial.isHomogeneous_X K i
  | const a => simpa using MvPolynomial.isHomogeneous_C (σ := Fin n) a
  | add c G d hG ih =>
    rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_add]
    classical
    have hsum : ∀ {m' : ℕ} (t : Finset (Fin m')) (g : Fin m' → MvPolynomial (Fin n) K),
        (∀ j ∈ t, (g j).IsHomogeneous d) → (∑ j ∈ t, g j).IsHomogeneous d := by
      intro m' t g hg
      induction t using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_zero]
      | @insert a t ha ih' =>
        rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a t)).add
          (ih' fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    refine hsum Finset.univ _ fun j _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_C (σ := Fin n) (c j)).mul (ih j)
  | mul G d hG ih =>
    rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_mul]
    classical
    have hprod : ∀ {m' : ℕ} (t : Finset (Fin m')) (g : Fin m' → MvPolynomial (Fin n) K)
        (d' : Fin m' → ℕ), (∀ j ∈ t, (g j).IsHomogeneous (d' j)) →
          (∏ j ∈ t, g j).IsHomogeneous (∑ j ∈ t, d' j) := by
      intro m' t g d' hg
      induction t using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | @insert a t ha ih' =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a t)).mul
          (ih' fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    exact hprod Finset.univ _ d fun j _ ↦ ih j

private lemma formalDegree_le_one_of_productDepth_zero {K : Type*} {n : ℕ} :
    ∀ (F : Cslib.Circuits.Arithmetic.SPFormula K n),
      Cslib.Circuits.Arithmetic.SPFormula.productDepth F = 0 → formalDegree F ≤ 1
  | .input _, _ => le_rfl
  | .gate (.const _) _, _ => by
    rw [show Formula.gate (SigmaPiOp.const _) _ =
        Cslib.Circuits.Arithmetic.SPFormula.const _ by
      congr 1; funext j; exact Fin.elim0 j, formalDegree_const]
    exact Nat.zero_le 1
  | .gate (.add _ c) G, hd => by
    change (Cslib.Circuits.Arithmetic.SPFormula.add c G).productDepth = 0 at hd
    change formalDegree (Cslib.Circuits.Arithmetic.SPFormula.add c G) ≤ 1
    rw [formalDegree_add]
    refine Finset.sup_le fun j _ ↦ ?_
    have hj0 : Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) = 0 := by
      have hle : Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) ≤
          (Cslib.Circuits.Arithmetic.SPFormula.add c G).productDepth := by
        rw [Cslib.Circuits.Arithmetic.SPFormula.productDepth_add]
        exact Finset.le_sup
          (f := fun i ↦ Cslib.Circuits.Arithmetic.SPFormula.productDepth (G i))
          (Finset.mem_univ j)
      omega
    exact formalDegree_le_one_of_productDepth_zero (G j) hj0
  | .gate (.mul _) G, hd => by
    change (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth = 0 at hd
    rw [Cslib.Circuits.Arithmetic.SPFormula.productDepth_mul] at hd
    omega

private lemma formalDegree_le_of_productDepth_le_one {K : Type*} {n t : ℕ} (ht : 1 ≤ t) :
    ∀ (F : Cslib.Circuits.Arithmetic.SPFormula K n),
      Cslib.Circuits.Arithmetic.SPFormula.productDepth F ≤ 1 →
      HasBottomProdFanInLe t F → formalDegree F ≤ t
  | .input _, _, _ => ht
  | .gate (.const _) _, _, _ => by
    rw [show Formula.gate (SigmaPiOp.const _) _ =
        Cslib.Circuits.Arithmetic.SPFormula.const _ by
      congr 1; funext j; exact Fin.elim0 j, formalDegree_const]
    exact Nat.zero_le t
  | .gate (.add _ c) G, hd, hf => by
    change formalDegree (Cslib.Circuits.Arithmetic.SPFormula.add c G) ≤ t
    rw [formalDegree_add]
    refine Finset.sup_le fun j _ ↦ ?_
    have hj1 : Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) ≤ 1 := by
      have hle : Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) ≤
          (Cslib.Circuits.Arithmetic.SPFormula.add c G).productDepth := by
        rw [Cslib.Circuits.Arithmetic.SPFormula.productDepth_add]
        exact Finset.le_sup
          (f := fun i ↦ Cslib.Circuits.Arithmetic.SPFormula.productDepth (G i))
          (Finset.mem_univ j)
      exact hle.trans hd
    exact formalDegree_le_of_productDepth_le_one ht (G j) hj1 (hf j)
  | .gate (.mul m) G, hd, hf => by
    change (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth ≤ 1 at hd
    have hge1 : 1 ≤ (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth := by
      rw [Cslib.Circuits.Arithmetic.SPFormula.productDepth_mul]; omega
    have heq1 : (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth = 1 := le_antisymm hd hge1
    have hm : m ≤ t := hf.1 heq1
    have hchild0 : ∀ j : Fin m, Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) = 0 := by
      intro j
      have hle : Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) + 1 ≤
          (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth := by
        rw [Cslib.Circuits.Arithmetic.SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.le_sup
            (f := fun i ↦ Cslib.Circuits.Arithmetic.SPFormula.productDepth (G i))
            (Finset.mem_univ j)) 1
      omega
    change formalDegree (Cslib.Circuits.Arithmetic.SPFormula.mul G) ≤ t
    rw [formalDegree_mul]
    calc
      ∑ j : Fin m, formalDegree (G j)
        ≤ ∑ _j : Fin m, 1 :=
          Finset.sum_le_sum fun j _ ↦ formalDegree_le_one_of_productDepth_zero (G j) (hchild0 j)
      _ = m := by simp
      _ ≤ t := hm

private lemma exists_sum_prod_aux {K : Type*} [CommSemiring K] [Nontrivial K] {n t : ℕ}
    (ht : 1 ≤ t) :
    ∀ (F : Cslib.Circuits.Arithmetic.SPFormula K n),
      Cslib.Circuits.Arithmetic.SPFormula.productDepth F ≤ 2 →
      HasBottomProdFanInLe t F →
      ∃ (N : ℕ) (c : Fin N → K) (L : Fin N → List (MvPolynomial (Fin n) K)),
        N ≤ F.nodeCount ∧
        Cslib.Circuits.Arithmetic.SPFormula.polynomial F = ∑ i : Fin N, c i • (L i).prod ∧
        (∀ i : Fin N, ∀ Q ∈ L i, Q.totalDegree ≤ t) ∧
        (∀ i : Fin N, ((L i).map MvPolynomial.totalDegree).sum ≤ formalDegree F) ∧
        (∀ a : ℕ, 1 ≤ a → HasTopProdFanInLe a F → ∀ i : Fin N, (L i).length ≤ a)
  | .input idx, _, _ => by
    refine ⟨1, fun _ ↦ 1, fun _ ↦ [MvPolynomial.X idx], by simp, ?_, ?_, ?_, ?_⟩
    · simp
    · intro _ Q hQ
      simp only [List.mem_singleton] at hQ
      subst hQ
      exact (MvPolynomial.totalDegree_X (R := K) idx).le.trans ht
    · intro _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        formalDegree_input]
      exact (MvPolynomial.totalDegree_X (R := K) idx).le
    · intro a ha _ _
      simpa using ha
  | .gate (.const x) G, _, _ => by
    have hEq : Formula.gate (SigmaPiOp.const x) G =
        Cslib.Circuits.Arithmetic.SPFormula.const x := by
      congr 1; funext j; exact Fin.elim0 j
    refine ⟨1, fun _ ↦ x, fun _ ↦ [], by rw [hEq]; simp, ?_, ?_, ?_, ?_⟩
    · rw [hEq]
      simp [MvPolynomial.smul_eq_C_mul]
    · intro _ Q hQ
      simp at hQ
    · intro _
      simp
    · intro _ _ _ _
      simp
  | .gate (.add m c) G, hd, hf => by
    have hchild_d : ∀ j : Fin m,
        Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) ≤ 2 := fun j ↦
      le_trans
        (Finset.le_sup
          (f := fun i ↦ Cslib.Circuits.Arithmetic.SPFormula.productDepth (G i))
          (Finset.mem_univ j)) hd
    have hchild : ∀ j : Fin m, ∃ (N : ℕ) (cj : Fin N → K)
        (Lj : Fin N → List (MvPolynomial (Fin n) K)),
        N ≤ (G j).nodeCount ∧
        Cslib.Circuits.Arithmetic.SPFormula.polynomial (G j) = ∑ i : Fin N, cj i • (Lj i).prod ∧
        (∀ i : Fin N, ∀ Q ∈ Lj i, Q.totalDegree ≤ t) ∧
        (∀ i : Fin N, ((Lj i).map MvPolynomial.totalDegree).sum ≤ formalDegree (G j)) ∧
        (∀ a : ℕ, 1 ≤ a → HasTopProdFanInLe a (G j) → ∀ i : Fin N, (Lj i).length ≤ a) :=
      fun j ↦ exists_sum_prod_aux ht (G j) (hchild_d j) (hf j)
    choose Nj cj Lj hN_le hpoly hdeg hsumdeg htop using hchild
    let N := ∑ j : Fin m, Nj j
    let eIdx : Fin N ≃ Σ j : Fin m, Fin (Nj j) := finSigmaFinEquiv.symm
    let c' : Fin N → K := fun idx ↦ c (eIdx idx).1 * cj (eIdx idx).1 (eIdx idx).2
    let L' : Fin N → List (MvPolynomial (Fin n) K) := fun idx ↦ Lj (eIdx idx).1 (eIdx idx).2
    refine ⟨N, c', L', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Formula.nodeCount_gate]
      exact (Finset.sum_le_sum fun j _ ↦ hN_le j).trans (Nat.le_succ _)
    · change (Cslib.Circuits.Arithmetic.SPFormula.add c G).polynomial = _
      rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_add]
      have hsum_sig : (∑ idx : Fin N, c' idx • (L' idx).prod) =
          ∑ p : (Σ j : Fin m, Fin (Nj j)), (c p.1 * cj p.1 p.2) • (Lj p.1 p.2).prod :=
        Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
      rw [hsum_sig, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpoly j, ← MvPolynomial.smul_eq_C_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    · intro idx Q hQ
      exact hdeg (eIdx idx).1 (eIdx idx).2 Q hQ
    · intro idx
      change ((L' idx).map MvPolynomial.totalDegree).sum ≤
        formalDegree (Cslib.Circuits.Arithmetic.SPFormula.add c G)
      rw [formalDegree_add]
      exact (hsumdeg (eIdx idx).1 (eIdx idx).2).trans
        (Finset.le_sup (f := fun j ↦ formalDegree (G j)) (Finset.mem_univ (eIdx idx).1))
    · intro a ha htop_add idx
      exact htop (eIdx idx).1 a ha (htop_add (eIdx idx).1) (eIdx idx).2
  | .gate (.mul m) G, hd, hf => by
    change (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth ≤ 2 at hd
    have hchild_d : ∀ j : Fin m,
        Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) ≤ 1 := by
      intro j
      have hle : Cslib.Circuits.Arithmetic.SPFormula.productDepth (G j) + 1 ≤
          (Cslib.Circuits.Arithmetic.SPFormula.mul G).productDepth := by
        rw [Cslib.Circuits.Arithmetic.SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.le_sup
            (f := fun i ↦ Cslib.Circuits.Arithmetic.SPFormula.productDepth (G i))
            (Finset.mem_univ j)) 1
      omega
    have hchild_deg : ∀ j : Fin m, formalDegree (G j) ≤ t := fun j ↦
      formalDegree_le_of_productDepth_le_one ht (G j) (hchild_d j) (hf.2 j)
    let L₀ : List (MvPolynomial (Fin n) K) :=
      List.ofFn fun j : Fin m ↦ Cslib.Circuits.Arithmetic.SPFormula.polynomial (G j)
    refine ⟨1, fun _ ↦ 1, fun _ ↦ L₀, Formula.nodeCount_pos _, ?_, ?_, ?_, ?_⟩
    · change (Cslib.Circuits.Arithmetic.SPFormula.mul G).polynomial = _
      rw [Cslib.Circuits.Arithmetic.SPFormula.polynomial_mul]
      simp [L₀, List.prod_ofFn]
    · intro _ Q hQ
      simp only [L₀, List.mem_ofFn] at hQ
      obtain ⟨j, rfl⟩ := hQ
      exact (totalDegree_polynomial_le_formalDegree (G j)).trans (hchild_deg j)
    · intro _
      change (L₀.map MvPolynomial.totalDegree).sum ≤
        formalDegree (Cslib.Circuits.Arithmetic.SPFormula.mul G)
      rw [formalDegree_mul]
      simp only [L₀, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_le_sum fun j _ ↦ totalDegree_polynomial_le_formalDegree (G j)
    · intro a _ htop_mul _
      dsimp [HasTopProdFanInLe] at htop_mul
      change L₀.length ≤ a
      simpa [L₀] using htop_mul

/-- Every `SPFormula` of product-depth at most `2` and bottom product fan-in at most `t ≥ 1`
computes a sum of at most `F.nodeCount` scalar-weighted products of polynomials of degree `≤ t`,
whose degree sums are at most `F.formalDegree`. -/
theorem exists_sum_prod_of_productDepth_le_two {K : Type*} [CommSemiring K] [Nontrivial K]
    {n t : ℕ} (ht : 1 ≤ t) {F : Cslib.Circuits.Arithmetic.SPFormula K n}
    (hd : Cslib.Circuits.Arithmetic.SPFormula.productDepth F ≤ 2)
    (hf : HasBottomProdFanInLe t F) :
    ∃ (N : ℕ) (c : Fin N → K) (L : Fin N → List (MvPolynomial (Fin n) K)),
      N ≤ F.nodeCount ∧
      Cslib.Circuits.Arithmetic.SPFormula.polynomial F = ∑ i : Fin N, c i • (L i).prod ∧
      (∀ i : Fin N, ∀ Q ∈ L i, Q.totalDegree ≤ t) ∧
      (∀ i : Fin N, ((L i).map MvPolynomial.totalDegree).sum ≤ formalDegree F) := by
  obtain ⟨N, c, L, hN, hpoly, hdeg, hsum, _⟩ := exists_sum_prod_aux ht F hd hf
  exact ⟨N, c, L, hN, hpoly, hdeg, hsum⟩

/-- **Depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound** with top product fan-in
at most `a` and `k ≤ a`. -/
theorem shiftedPartialDim_le_of_productDepth_le_two {K : Type*} [Field K] {n t a k ℓ : ℕ}
    (ht : 1 ≤ t) {F : Cslib.Circuits.Arithmetic.SPFormula K n}
    (hd : Cslib.Circuits.Arithmetic.SPFormula.productDepth F ≤ 2)
    (hf : HasBottomProdFanInLe t F) (ha : HasTopProdFanInLe a F) (hk : k ≤ a) :
    shiftedPartialDim K k ℓ (Cslib.Circuits.Arithmetic.SPFormula.polynomial F) ≤
      F.nodeCount * Nat.choose a k *
        Nat.choose (n + (ℓ + k * (t - 1))) n := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp only [Nat.choose_zero_right, mul_one, zero_mul, add_zero]
    have h0 := shiftedPartialDim_le_choose_mul_choose (F := K) (σ := Fin n) 0 ℓ
      (Cslib.Circuits.Arithmetic.SPFormula.polynomial F)
    simp only [Fintype.card_fin, add_zero, Nat.choose_self, one_mul] at h0
    have hpos : 1 ≤ F.nodeCount := Formula.nodeCount_pos F
    exact h0.trans (Nat.le_mul_of_pos_left _ hpos)
  · obtain ⟨N, c, L, hN, hpoly, hdeg, _, hlen⟩ := exists_sum_prod_aux ht F hd hf
    rw [hpoly]
    have hbound := shiftedPartialDim_sum_prod_le (Finset.univ : Finset (Fin N)) c L
      (fun i _ ↦ hlen a ha_pos ha i) (fun i _ ↦ hdeg i) hk ℓ
    simp only [Finset.card_univ, Fintype.card_fin] at hbound
    exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN))

/-- **Depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound** for formulas of formal
degree at most `D`, using greedy grouping to reduce top fan-in to `2 * D / (t + 1) + 1`. -/
theorem shiftedPartialDim_le_of_productDepth_le_two_of_formalDegree_le
    {K : Type*} [Field K] {n t D k ℓ : ℕ}
    (ht : 1 ≤ t) {F : Cslib.Circuits.Arithmetic.SPFormula K n}
    (hd : Cslib.Circuits.Arithmetic.SPFormula.productDepth F ≤ 2)
    (hf : HasBottomProdFanInLe t F) (hD : formalDegree F ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) :
    shiftedPartialDim K k ℓ (Cslib.Circuits.Arithmetic.SPFormula.polynomial F) ≤
      F.nodeCount * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (n + (ℓ + k * (t - 1))) n := by
  obtain ⟨N, c, L, hN, hpoly, hdeg, hsum⟩ := exists_sum_prod_of_productDepth_le_two ht hd hf
  rw [hpoly]
  have hbound := shiftedPartialDim_sum_prod_deg_le (Finset.univ : Finset (Fin N)) c L ht
    (fun i _ ↦ hdeg i) (fun i _ ↦ (hsum i).trans hD) hk ℓ
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN))

/-- **Border depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound**: if an `SPFormula`
over `K⸨X⸩` of product-depth `≤ 2`, bottom product fan-in `≤ t`, and formal degree `≤ D`
border-approximates `P ∈ K[x₀, …, x_{n-1}]`, then `Γ_{k, ℓ}^K(P)` satisfies the same bound. -/
theorem border_shiftedPartialDim_le {K : Type*} [Field K] {n t D k ℓ : ℕ}
    (ht : 1 ≤ t) {F : Cslib.Circuits.Arithmetic.SPFormula K⸨X⸩ n}
    (hd : Cslib.Circuits.Arithmetic.SPFormula.productDepth F ≤ 2)
    (hf : HasBottomProdFanInLe t F) (hD : formalDegree F ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) {P : MvPolynomial (Fin n) K}
    (happrox : Approximates (Cslib.Circuits.Arithmetic.SPFormula.polynomial F) P) :
    shiftedPartialDim K k ℓ P ≤
      F.nodeCount * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (n + (ℓ + k * (t - 1))) n :=
  (Approximates.shiftedPartialDim_le k ℓ happrox).trans
    (shiftedPartialDim_le_of_productDepth_le_two_of_formalDegree_le ht hd hf hD hk)

end SPFormula

end PaperLib.Computability.Circuit

