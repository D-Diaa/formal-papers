/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Authors
-/
module

public import PaperLib.AlgebraicTopology.DyerLashof.BullettMacdonald
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.ThomAntipode

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Algebraic Extraction of Graded Mod-$2$ Adem Relations from Bullett–Macdonald Symmetry

This module bridges the symmetric diagonal sum `ademSymmSum` produced by evaluating Steenrod's
chain-level $V_4$-homotopy (`exists_adem_homotopy`) on a cohomology class to the graded mod-$2$
Adem relations `AlgebraicTopology.GradedSqModule.SatisfiesGradedAdem`.

The extraction uses Vandermonde's binomial identity (`Nat.add_choose_eq`) together with the mod-$2$
Lucas congruences `choose_two_pow_sub_one_sub_zmod_two` and `choose_two_pow_add_zmod_two` from
`PaperLib.AlgebraicTopology.DyerLashof.BullettMacdonald`.

## Main definitions and results

* `ademSymmSum`: the symmetric diagonal sum
  $\sum_{r=0}^n \binom{n-r}{2(n-r)-p} \mathrm{Sq}^{d-r}(\mathrm{Sq}^r x)$ arising from evaluating
  `ademPsi` on a degree-$n$ cocycle.
* `satisfiesGradedAdem_of_ademSymmSum_symm`: any unstable `GradedSqModule` with
  $\mathrm{Sq}^0 = \mathrm{id}$ whose `ademSymmSum` is invariant under $(p, q) \mapsto (q, p)$ for
  $p + q = 3n - d$ satisfies `SatisfiesGradedAdem`.

## References

* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology **21** (1982), no. 3,
  329–332, DOI `10.1016/0040-9383(82)90015-5`.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), no. 8, 720–726, DOI `10.1073/pnas.38.8.720`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapter VIII, DOI `10.1515/9781400881673`.
-/

public section

open AlgebraicTopology

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-- The diagonal Steenrod sum
$\sum_{r} \binom{n - r}{2(n - r) - p} \mathrm{Sq}^{d - r}(\mathrm{Sq}^r x)$ in degree $n + d$
obtained from evaluating the $V_4$-equivariant Adem chain family `ademPsi` on an $n$-cocycle. -/
def ademSymmSum {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (G : GradedSqModule M) (n d p : ℕ) (x : M n) : M (n + d) :=
  ∑ r ∈ Finset.range (n + 1),
    if h : d ≤ n + 2 * r ∧ r ≤ d ∧ p ≤ 2 * (n - r) then
      ((Nat.choose (n - r) (2 * (n - r) - p) : ℕ) : ZMod 2) •
        GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
          (G.sq (d - r) (n + r)) (G.sq r n x)
    else 0

/-- Definitional unfolding of `ademSymmSum`. -/
theorem ademSymmSum_def {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (G : GradedSqModule M) (n d p : ℕ) (x : M n) :
    ademSymmSum G n d p x =
      ∑ r ∈ Finset.range (n + 1),
        if h : d ≤ n + 2 * r ∧ r ≤ d ∧ p ≤ 2 * (n - r) then
          ((Nat.choose (n - r) (2 * (n - r) - p) : ℕ) : ZMod 2) •
            GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
              (G.sq (d - r) (n + r)) (G.sq r n x)
        else 0 := by rfl

private lemma vandermonde_zmod2 (A B K : ℕ) :
    (∑ j ∈ Finset.range (K + 1),
      ((A.choose j : ℕ) : ZMod 2) * ((B.choose (K - j) : ℕ) : ZMod 2)) =
      (((A + B).choose K : ℕ) : ZMod 2) := by
  have h := Nat.add_choose_eq A B K
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.choose i * B.choose j) K] at h
  have hcast := congrArg (fun t : ℕ ↦ (t : ZMod 2)) h
  simpa only [Nat.cast_sum, Nat.cast_mul] using hcast.symm

private lemma lhs_coeff_eq {n a b r T : ℕ} (hbn : b ≤ n) (hrn : r ≤ n)
    (hT : 2 * (n + (a + b)) < 2 ^ T) :
    let E := 2 ^ T - 1 - (n - b)
    let e₀ := n - b
    (∑ j ∈ Finset.range (e₀ + 1),
      ((E.choose j : ℕ) : ZMod 2) *
        if e₀ - j ≤ 2 * (n - r) then ((Nat.choose (n - r) (2 * (n - r) - (e₀ - j)) : ℕ) : ZMod 2)
        else 0) =
      if r = b then 1 else 0 := by
  intro E e₀
  by_cases hrb : r < b
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hle
    · have hgt : n - r < 2 * (n - r) - (e₀ - j) := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · rw [mul_zero]
  · have hbr : b ≤ r := by omega
    let k := r - b
    have hke : k ≤ e₀ := by omega
    have hsplit :
        (∑ j ∈ Finset.range (e₀ + 1),
          ((E.choose j : ℕ) : ZMod 2) *
            if e₀ - j ≤ 2 * (n - r) then
              ((Nat.choose (n - r) (2 * (n - r) - (e₀ - j)) : ℕ) : ZMod 2)
            else 0) =
        ∑ j ∈ Finset.range (k + 1),
          ((E.choose j : ℕ) : ZMod 2) * (((n - r).choose (k - j) : ℕ) : ZMod 2) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hke))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        congr 1
        by_cases hkj : k - j ≤ n - r
        · have hle : e₀ - j ≤ 2 * (n - r) := by omega
          rw [ite_eq_left hle]
          have hsym : 2 * (n - r) - (e₀ - j) = (n - r) - (k - j) := by omega
          rw [hsym, Nat.choose_symm hkj]
        · have hgt : ¬ (e₀ - j ≤ 2 * (n - r)) := by omega
          rw [ite_eq_right hgt, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · intro j hj hnot
        have hje : j ≤ e₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjk : k < j := by rw [Finset.mem_range] at hnot; omega
        split_ifs with hle
        · have hgt : n - r < 2 * (n - r) - (e₀ - j) := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
        · rw [mul_zero]
    rw [hsplit, vandermonde_zmod2]
    have hsum : E + (n - r) = 2 ^ T - 1 - k := by omega
    rw [hsum]
    by_cases heq : r = b
    · have hk0 : k = 0 := by omega
      rw [ite_eq_left heq, hk0, Nat.choose_zero_right, Nat.cast_one]
    · rw [ite_eq_right heq]
      exact choose_two_pow_sub_one_sub_zmod_two (by omega) (by omega)

private lemma rhs_coeff_eq {n a b r T : ℕ} (hab : a < 2 * b) (hbn : b ≤ n)
    (hd : a + b ≤ n + 2 * r) (hT : 2 * (n + (a + b)) < 2 ^ T) :
    let E := 2 ^ T - 1 - (n - b)
    let e₀ := n - b
    let N := 3 * n - (a + b)
    (∑ j ∈ Finset.range (e₀ + 1),
      ((E.choose j : ℕ) : ZMod 2) *
        if N - (e₀ - j) ≤ 2 * (n - r) then
          ((Nat.choose (n - r) (2 * (n - r) - (N - (e₀ - j))) : ℕ) : ZMod 2)
        else 0) =
      if 2 * r ≤ a then ademCoeff a b r else 0 := by
  intro E e₀ N
  by_cases hra : 2 * r ≤ a
  · rw [ite_eq_left hra]
    let K := a - 2 * r
    have hKe : K ≤ e₀ := by omega
    have hsplit :
        (∑ j ∈ Finset.range (e₀ + 1),
          ((E.choose j : ℕ) : ZMod 2) *
            if N - (e₀ - j) ≤ 2 * (n - r) then
              ((Nat.choose (n - r) (2 * (n - r) - (N - (e₀ - j))) : ℕ) : ZMod 2)
            else 0) =
        ∑ j ∈ Finset.range (K + 1),
          ((E.choose j : ℕ) : ZMod 2) * (((n - r).choose (K - j) : ℕ) : ZMod 2) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKe))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle : N - (e₀ - j) ≤ 2 * (n - r) := by omega
        have hsub : 2 * (n - r) - (N - (e₀ - j)) = K - j := by omega
        rw [ite_eq_left hle, hsub]
      · intro j hj hnot
        have hje : j ≤ e₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjK : K < j := by rw [Finset.mem_range] at hnot; omega
        have hgt : ¬ (N - (e₀ - j) ≤ 2 * (n - r)) := by omega
        rw [ite_eq_right hgt, mul_zero]
    rw [hsplit, vandermonde_zmod2]
    have hsum : E + (n - r) = 2 ^ T + (b - 1 - r) := by omega
    rw [hsum, choose_two_pow_add_zmod_two (by omega), ademCoeff_def]
  · rw [ite_eq_right hra]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hje : j ≤ e₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgt : ¬ (N - (e₀ - j) ≤ 2 * (n - r)) := by omega
    rw [ite_eq_right hgt, mul_zero]

private lemma eqRec_sum {ι : Type*} {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (s : Finset ι) (f : ι → M k₁) :
    (h ▸ (∑ r ∈ s, f r) : M k₂) = ∑ r ∈ s, (h ▸ f r : M k₂) := by
  cases h; rfl

private lemma eqRec_smul {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (c : ZMod 2) (v : M k₁) :
    (h ▸ (c • v) : M k₂) = c • (h ▸ v : M k₂) := by
  cases h; rfl

private lemma eqRec_castTarget {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    [∀ n, Module (ZMod 2) (M n)] {n m k₁ k₂ : ℕ} (h₁ : m = k₁) (h₂ : k₁ = k₂) (h₃ : m = k₂)
    (f : M n →ₗ[ZMod 2] M m) (x : M n) :
    (h₂ ▸ GradedSqModule.castTarget h₁ f x : M k₂) = GradedSqModule.castTarget h₃ f x := by
  cases h₁; cases h₂; rfl

private lemma eqRec_castTarget_self {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    [∀ n, Module (ZMod 2) (M n)] {n m k₁ : ℕ} (h₁ : m = k₁) (h₂ : k₁ = m)
    (f : M n →ₗ[ZMod 2] M m) (x : M n) :
    (h₂ ▸ GradedSqModule.castTarget h₁ f x : M m) = f x := by
  cases h₁; rfl

/-- **Algebraic extraction of graded mod-$2$ Adem relations**: any unstable `GradedSqModule`
satisfying $\mathrm{Sq}^0_n = \mathrm{id}$ and the symmetric diagonal identity
`ademSymmSum G n d p x = ademSymmSum G n d q x` ($p + q = 3n - d$, $d \le 3n$) satisfies
`GradedSqModule.SatisfiesGradedAdem`. -/
theorem satisfiesGradedAdem_of_ademSymmSum_symm
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (G : GradedSqModule M)
    (h0 : ∀ n : ℕ, G.sq 0 n = LinearMap.id)
    (hunstable : ∀ r n : ℕ, n < r → G.sq r n = 0)
    (hsym : ∀ (n d p q : ℕ) (x : M n), d ≤ 3 * n → p + q = 3 * n - d →
      ademSymmSum G n d p x = ademSymmSum G n d q x) :
    G.SatisfiesGradedAdem := by
  refine ⟨h0, fun a b n ha hab ↦ ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  by_cases hbn : b ≤ n
  · let d := a + b
    let N := 3 * n - d
    let T := 2 * (n + d) + 2
    have hT : 2 * (n + d) < 2 ^ T := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    let E := 2 ^ T - 1 - (n - b)
    let e₀ := n - b
    have hweighted :
        (∑ j ∈ Finset.range (e₀ + 1),
          ((E.choose j : ℕ) : ZMod 2) • ademSymmSum G n d (e₀ - j) x) =
        ∑ j ∈ Finset.range (e₀ + 1),
          ((E.choose j : ℕ) : ZMod 2) • ademSymmSum G n d (N - (e₀ - j)) x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hje : j ≤ e₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 1
      exact hsym n d (e₀ - j) (N - (e₀ - j)) x (by omega) (by omega)
    have hrearr : ∀ (pf : ℕ → ℕ),
        (∑ j ∈ Finset.range (e₀ + 1), ((E.choose j : ℕ) : ZMod 2) • ademSymmSum G n d (pf j) x) =
        ∑ r ∈ Finset.range (n + 1),
          if h : d ≤ n + 2 * r ∧ r ≤ d then
            (∑ j ∈ Finset.range (e₀ + 1),
              ((E.choose j : ℕ) : ZMod 2) *
                if pf j ≤ 2 * (n - r) then
                  ((Nat.choose (n - r) (2 * (n - r) - pf j) : ℕ) : ZMod 2)
                else 0) •
              GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
                (G.sq (d - r) (n + r)) (G.sq r n x)
          else 0 := fun pf ↦ by
      simp only [ademSymmSum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : d ≤ n + 2 * r ∧ r ≤ d
      · rw [dite_eq_left hr, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hp : pf j ≤ 2 * (n - r)
        · rw [dite_eq_left ⟨hr.1, hr.2, hp⟩, ite_eq_left hp, smul_smul]
        · rw [dite_eq_right (fun h ↦ hp h.2.2), ite_eq_right hp, mul_zero, zero_smul, smul_zero]
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [dite_eq_right (fun h ↦ hr ⟨h.1, h.2.1⟩), smul_zero]
    rw [hrearr (fun j ↦ e₀ - j), hrearr (fun j ↦ N - (e₀ - j))] at hweighted
    have hL :
        (∑ r ∈ Finset.range (n + 1),
          if h : d ≤ n + 2 * r ∧ r ≤ d then
            (∑ j ∈ Finset.range (e₀ + 1),
              ((E.choose j : ℕ) : ZMod 2) *
                if e₀ - j ≤ 2 * (n - r) then
                  ((Nat.choose (n - r) (2 * (n - r) - (e₀ - j)) : ℕ) : ZMod 2)
                else 0) •
              GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
                (G.sq (d - r) (n + r)) (G.sq r n x)
          else 0) =
        GradedSqModule.castTarget (by omega : (n + b) + a = n + d)
          (G.sq a (n + b)) (G.sq b n x) := by
      rw [Finset.sum_eq_single b]
      · have hbd : d ≤ n + 2 * b ∧ b ≤ d := ⟨by omega, by omega⟩
        rw [dite_eq_left hbd, lhs_coeff_eq hbn hbn hT, ite_eq_left rfl, one_smul]
        have hdb : d - b = a := Nat.add_sub_cancel a b
        have hcast : ∀ (k : ℕ) (hk : k = a) (h1 : (n + b) + k = n + d) (h2 : (n + b) + a = n + d),
            GradedSqModule.castTarget h1 (G.sq k (n + b)) (G.sq b n x) =
              GradedSqModule.castTarget h2 (G.sq a (n + b)) (G.sq b n x) := by
          intro k hk h1 h2; subst hk; rfl
        exact hcast (d - b) hdb _ _
      · intro r hr hrb
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        split_ifs with h
        · rw [lhs_coeff_eq hbn hrn hT, ite_eq_right hrb, zero_smul]
        · rfl
      · intro hbnot
        exact absurd (Finset.mem_range.mpr (by omega)) hbnot
    have hR :
        (∑ r ∈ Finset.range (n + 1),
          if h : d ≤ n + 2 * r ∧ r ≤ d then
            (∑ j ∈ Finset.range (e₀ + 1),
              ((E.choose j : ℕ) : ZMod 2) *
                if N - (e₀ - j) ≤ 2 * (n - r) then
                  ((Nat.choose (n - r) (2 * (n - r) - (N - (e₀ - j))) : ℕ) : ZMod 2)
                else 0) •
              GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
                (G.sq (d - r) (n + r)) (G.sq r n x)
          else 0) =
        ∑ c : Fin (a / 2 + 1),
          ademCoeff a b c.val •
            GradedSqModule.castTarget (by omega : (n + c.val) + (a + b - c.val) = n + d)
              (G.sq (a + b - c.val) (n + c.val)) (G.sq c.val n x) := by
      have hsub :
          (∑ r ∈ Finset.range (n + 1),
            if h : d ≤ n + 2 * r ∧ r ≤ d then
              (∑ j ∈ Finset.range (e₀ + 1),
                ((E.choose j : ℕ) : ZMod 2) *
                  if N - (e₀ - j) ≤ 2 * (n - r) then
                    ((Nat.choose (n - r) (2 * (n - r) - (N - (e₀ - j))) : ℕ) : ZMod 2)
                  else 0) •
                GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
                  (G.sq (d - r) (n + r)) (G.sq r n x)
            else 0) =
          ∑ r ∈ Finset.range (a / 2 + 1),
            if h : d ≤ n + 2 * r ∧ r ≤ d then
              (∑ j ∈ Finset.range (e₀ + 1),
                ((E.choose j : ℕ) : ZMod 2) *
                  if N - (e₀ - j) ≤ 2 * (n - r) then
                    ((Nat.choose (n - r) (2 * (n - r) - (N - (e₀ - j))) : ℕ) : ZMod 2)
                  else 0) •
                GradedSqModule.castTarget (by omega : (n + r) + (d - r) = n + d)
                  (G.sq (d - r) (n + r)) (G.sq r n x)
            else 0 := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega : a / 2 ≤ n))) ?_
        intro r _ hnot
        have hra : ¬ (2 * r ≤ a) := by
          rw [Finset.mem_range] at hnot; omega
        split_ifs with h
        · rw [rhs_coeff_eq hab hbn h.1 hT, ite_eq_right hra, zero_smul]
        · rfl
      rw [hsub, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hra : 2 * c.val ≤ a := by omega
      by_cases hd : d ≤ n + 2 * c.val
      · have hrd : d ≤ n + 2 * c.val ∧ c.val ≤ d := ⟨hd, by omega⟩
        rw [dite_eq_left hrd, rhs_coeff_eq hab hbn hd hT, ite_eq_left hra]
      · rw [dite_eq_right (fun h ↦ hd h.1)]
        have hzero : G.sq (a + b - c.val) (n + c.val) = 0 :=
          hunstable (a + b - c.val) (n + c.val) (by omega)
        rw [hzero, GradedSqModule.castTarget_zero, LinearMap.zero_apply, smul_zero]
    rw [hL, hR] at hweighted
    have heq_deg : n + d = (n + b) + a := by omega
    have htransport := congrArg (fun v : M (n + d) ↦ (heq_deg ▸ v : M ((n + b) + a))) hweighted
    rw [eqRec_castTarget_self _ heq_deg, eqRec_sum heq_deg] at htransport
    rw [htransport]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [eqRec_smul heq_deg, eqRec_castTarget _ heq_deg]
  · have hnb : n < b := by omega
    rw [hunstable b n hnb, LinearMap.zero_apply, map_zero]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hgt : n + c.val < a + b - c.val := by have := c.isLt; omega
    rw [hunstable (a + b - c.val) (n + c.val) hgt, GradedSqModule.castTarget_zero,
      LinearMap.zero_apply, smul_zero]

end PaperLib.AlgebraicTopology.SteenrodAlgebra
