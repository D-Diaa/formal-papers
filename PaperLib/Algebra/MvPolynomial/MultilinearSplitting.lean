/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Combinatorics.BooleanFunction.MultilinearDegree

import TauCeti.RingTheory.MvPolynomial.SeparateVariable

/-!
# Multilinear Polynomial Splitting, Interpolation, Surjectivity, and Orthant Non-Vanishing

This module develops structural results for multilinear multivariate polynomials
`PaperLib.MvPolynomial.IsMultilinear` (imported from
`PaperLib.Combinatorics.BooleanFunction.MultilinearDegree`):

1. **Algebraic and substitution closure**: characterization via partial degrees
   `MvPolynomial.isMultilinear_iff_forall_degreeOf_le_one`, closure under scalar multiplication,
   negation, subtraction, products over disjoint variable sets
   `MvPolynomial.IsMultilinear.mul_of_disjoint_vars`, finite disjoint products, monomial variable
   products `MvPolynomial.isMultilinear_prod_X`, and coordinatewise affine substitution
   `MvPolynomial.IsMultilinear.eval₂_C_mul_X_add_C`.
2. **Variable splitting and 1D affine interpolation**: splitting any multilinear polynomial
   `p` on an indeterminate `i` as `p = X i * g + h` with `g, h` multilinear and free of `i`
   (`MvPolynomial.exists_isMultilinear_split_on_var`), variable-support descent
   `MvPolynomial.vars_split_right_subset_erase`, partial-derivative extraction
   `MvPolynomial.pderiv_eq_of_isMultilinear_split`, and linear interpolation identities
   `MvPolynomial.eval_update_of_isMultilinear` and
   `MvPolynomial.eval_update_eq_add_mul_pderiv_of_isMultilinear`.
3. **Field surjectivity and orthant non-vanishing**: every non-constant multilinear polynomial over
   a field is surjective onto the ground field
   (`MvPolynomial.exists_eval_eq_of_isMultilinear_of_not_const`), and every nonzero multilinear
   polynomial over a linearly ordered field takes a nonzero value in every open coordinate orthant
   (`MvPolynomial.exists_eval_ne_zero_of_isMultilinear_sameSign`).

All results are proved unconditionally under standard Lean axioms.

## Main results

* `MvPolynomial.isMultilinear_iff_forall_degreeOf_le_one`, `MvPolynomial.IsMultilinear.smul`,
  `MvPolynomial.IsMultilinear.neg`, `MvPolynomial.IsMultilinear.sub`,
  `MvPolynomial.IsMultilinear.mul_of_disjoint_vars`,
  `MvPolynomial.isMultilinear_prod_of_pairwise_disjoint_vars`, `MvPolynomial.isMultilinear_prod_X`,
  `MvPolynomial.IsMultilinear.eval₂_C_mul_X_add_C`.
* `MvPolynomial.exists_isMultilinear_split_on_var`, `MvPolynomial.vars_split_right_subset_erase`,
  `MvPolynomial.coeff_split_right`, `MvPolynomial.pderiv_eq_of_isMultilinear_split`,
  `MvPolynomial.eval_update_of_isMultilinear`,
  `MvPolynomial.eval_update_eq_add_mul_pderiv_of_isMultilinear`.
* `MvPolynomial.exists_eval_eq_of_isMultilinear_of_not_const`,
  `MvPolynomial.exists_eval_ne_zero_of_isMultilinear_sameSign`.
* `MvPolynomial.exists_split_X_mul_X_fin_two`,
  `MvPolynomial.exists_eval_ne_zero_sameSign_fin_two`.

## References

* S. Lang, *Algebra*, 3rd ed., Springer, New York (2002), Ch. IV,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), 7–29,
  doi:10.1017/S0963548398003411.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Ch. 1,
  ISBN 978-1-107-03832-5.

## Tags

mvpolynomial, multilinear, variable splitting, interpolation, orthant non-vanishing
-/

public section

namespace MvPolynomial

open PaperLib.MvPolynomial (IsMultilinear isMultilinear_iff isMultilinear_zero isMultilinear_C
  isMultilinear_one isMultilinear_X isMultilinear_sum)

/-! ### Algebraic and Substitution Closure of Multilinearity -/

/-- A multivariate polynomial `p` is multilinear if and only if its partial degree in every
indeterminate `i` is at most `1`. -/
theorem isMultilinear_iff_forall_degreeOf_le_one {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} :
    IsMultilinear p ↔ ∀ i : σ, p.degreeOf i ≤ 1 := by
  classical
  simp_rw [isMultilinear_iff, degreeOf_le_iff]
  exact ⟨fun h i d hd ↦ h d hd i, fun h d hd i ↦ h i d hd⟩

/-- Scalar multiplication preserves `PaperLib.MvPolynomial.IsMultilinear`. -/
lemma IsMultilinear.smul {σ R S : Type*} [CommSemiring R] [SMulZeroClass S R]
    {p : MvPolynomial σ R} (c : S) (hp : IsMultilinear p) :
    IsMultilinear (c • p) :=
  fun d hd i ↦ hp d (support_smul hd) i

/-- Negation preserves `PaperLib.MvPolynomial.IsMultilinear`. -/
lemma IsMultilinear.neg {σ R : Type*} [CommRing R] {p : MvPolynomial σ R}
    (hp : IsMultilinear p) :
    IsMultilinear (-p) := by
  rw [← neg_one_smul R p]
  exact IsMultilinear.smul (-1 : R) hp

/-- Subtraction preserves `PaperLib.MvPolynomial.IsMultilinear`. -/
lemma IsMultilinear.sub {σ R : Type*} [CommRing R] {p q : MvPolynomial σ R}
    (hp : IsMultilinear p) (hq : IsMultilinear q) :
    IsMultilinear (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add (IsMultilinear.neg hq)

/-- The product of two multilinear polynomials with disjoint variable sets is multilinear. -/
theorem IsMultilinear.mul_of_disjoint_vars {σ R : Type*} [CommSemiring R]
    {p q : MvPolynomial σ R} (hp : IsMultilinear p) (hq : IsMultilinear q)
    (hd : Disjoint p.vars q.vars) :
    IsMultilinear (p * q) := by
  classical
  intro d hds i
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (support_mul p q hds)
  simp only [Finsupp.add_apply]
  by_cases h1 : d₁ i = 0
  · rw [h1, zero_add]; exact hq d₂ hd₂ i
  · have hi₁ : i ∈ p.vars :=
      (mem_vars_iff_mem_support i).mpr ⟨d₁, hd₁, Finsupp.mem_support_iff.mpr h1⟩
    have hi₂ : i ∉ q.vars := Finset.disjoint_left.mp hd hi₁
    have h2 : d₂ i = 0 := mem_support_notMem_vars_zero hd₂ hi₂
    rw [h2, add_zero]; exact hp d₁ hd₁ i

/-- A finite product of multilinear polynomials whose variable sets are pairwise disjoint is
multilinear. -/
theorem isMultilinear_prod_of_pairwise_disjoint_vars {σ R α : Type*} [CommSemiring R]
    (s : Finset α) (f : α → MvPolynomial σ R) (hf : ∀ a ∈ s, IsMultilinear (f a))
    (hd : (s : Set α).PairwiseDisjoint (fun a ↦ (f a).vars)) :
    IsMultilinear (∏ a ∈ s, f a) := by
  classical
  have haux : ∀ t : Finset α, (∀ a ∈ t, IsMultilinear (f a)) →
      (t : Set α).PairwiseDisjoint (fun a ↦ (f a).vars) →
      IsMultilinear (∏ a ∈ t, f a) ∧ (∏ a ∈ t, f a).vars ⊆ t.biUnion (fun a ↦ (f a).vars) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | insert a t ha ih =>
      intro hft hdt
      obtain ⟨hml, hvars⟩ := ih (fun b hb ↦ hft b (Finset.mem_insert_of_mem hb))
        (hdt.subset (Finset.subset_insert a t))
      have hdisj : Disjoint (f a).vars (∏ b ∈ t, f b).vars := by
        refine Disjoint.mono_right hvars ?_
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        exact hdt (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
          (fun hab ↦ ha (hab ▸ hb))
      rw [Finset.prod_insert ha, Finset.biUnion_insert]
      refine ⟨IsMultilinear.mul_of_disjoint_vars
        (hft a (Finset.mem_insert_self a t)) hml hdisj, ?_⟩
      exact (vars_mul _ _).trans (Finset.union_subset_union_right hvars)
  exact (haux s hf hd).1

private lemma vars_X_subset {σ R : Type*} [CommSemiring R] (i : σ) :
    (X (R := R) i).vars ⊆ {i} := by
  intro j hj
  obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).mp hj
  rw [X] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)] at hjd
  exact Finsupp.support_single_subset hjd

private lemma vars_C_mul_subset {σ R : Type*} [CommSemiring R]
    (a : R) (φ : MvPolynomial σ R) :
    (C a * φ).vars ⊆ φ.vars := by
  classical
  exact (vars_mul (C a) φ).trans (by simp [vars_C])

private lemma vars_C_mul_X_add_C_subset {σ R : Type*} [CommSemiring R]
    (a b : R) (i : σ) :
    (C a * X i + C b).vars ⊆ {i} := by
  classical
  exact (vars_add_subset _ _).trans
    (Finset.union_subset ((vars_C_mul_subset a _).trans (vars_X_subset i)) (by simp [vars_C]))

/-- Every squarefree monomial product `∏ i ∈ S, X i` is multilinear. -/
theorem isMultilinear_prod_X {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    IsMultilinear (∏ i ∈ S, X (R := R) i) := by
  classical
  refine isMultilinear_prod_of_pairwise_disjoint_vars S (fun i ↦ X i)
    (fun i _ ↦ isMultilinear_X i) fun i _ j _ hij ↦ ?_
  refine Disjoint.mono (vars_X_subset i) (vars_X_subset j) ?_
  simp [hij]

/-- Multilinear polynomials are closed under coordinatewise affine substitution
`X i ↦ C (a i) * X i + C (b i)`. -/
theorem IsMultilinear.eval₂_C_mul_X_add_C {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (a b : σ → R) :
    IsMultilinear (eval₂ C (fun i ↦ C (a i) * X i + C (b i)) p) := by
  classical
  let L : σ → MvPolynomial σ R := fun i ↦ C (a i) * X i + C (b i)
  have hL_ml : ∀ i : σ, IsMultilinear (L i) :=
    fun i ↦ ((isMultilinear_X i).mul_C_left (a i)).add (isMultilinear_C (b i))
  rw [show p = ∑ d ∈ p.support, monomial d (p.coeff d) from p.as_sum, eval₂_sum]
  refine isMultilinear_sum p.support _ fun d hd ↦ ?_
  rw [eval₂_monomial]
  have hpow : (d.prod fun i e ↦ L i ^ e) = ∏ i ∈ d.support, L i := by
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle : d i ≤ 1 := hp d hd i
    have h1 : d i = 1 := by omega
    rw [h1, pow_one]
  rw [hpow]
  refine PaperLib.MvPolynomial.IsMultilinear.mul_C_left _
    (isMultilinear_prod_of_pairwise_disjoint_vars d.support L (fun i _ ↦ hL_ml i) ?_)
  intro i _ j _ hij
  refine Disjoint.mono (vars_C_mul_X_add_C_subset (a i) (b i) i)
    (vars_C_mul_X_add_C_subset (a j) (b j) j) ?_
  simp [hij]

/-! ### Variable Splitting and 1D Affine Interpolation -/

/-- Every multilinear polynomial `p` splits along any indeterminate `i` as `p = X i * g + h` where
`g` and `h` are multilinear and neither contains `i` in its variable set. -/
theorem exists_isMultilinear_split_on_var {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (i : σ) :
    ∃ g h : MvPolynomial σ R,
      IsMultilinear g ∧ IsMultilinear h ∧ i ∉ g.vars ∧ i ∉ h.vars ∧
        p = X i * g + h := by
  obtain ⟨Q, hQ, hpQ⟩ := exists_eq_sum_mul_X_pow p i
  have hQ_ml : ∀ j : ℕ, IsMultilinear (Q j) := fun j ↦
    isMultilinear_iff_forall_degreeOf_le_one.mpr fun k ↦
      ((hQ j).2 k).trans (isMultilinear_iff_forall_degreeOf_le_one.mp hp k)
  have hdeg : p.degreeOf i ≤ 1 := isMultilinear_iff_forall_degreeOf_le_one.mp hp i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · refine ⟨0, Q 0, isMultilinear_zero, hQ_ml 0, by simp, (hQ 0).1, ?_⟩
    rw [h0] at hpQ
    simpa using hpQ
  · refine ⟨Q 1, Q 0, hQ_ml 1, hQ_ml 0, (hQ 1).1, (hQ 0).1, ?_⟩
    rw [h1, Finset.sum_range_succ, Finset.sum_range_one] at hpQ
    simpa [mul_comm, add_comm] using hpQ

/-- In a splitting `p = X i * g + h` with `i ∉ h.vars`, the coefficient of `d` in `g` equals the
coefficient of `d + Finsupp.single i 1` in `p`. -/
lemma coeff_split_right {σ R : Type*} [CommSemiring R]
    {p g h : MvPolynomial σ R} {i : σ} (hih : i ∉ h.vars) (hsplit : p = X i * g + h)
    (d : σ →₀ ℕ) :
    g.coeff d = p.coeff (d + Finsupp.single i 1) := by
  classical
  have hh0 : h.coeff (d + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hmem : d + Finsupp.single i 1 ∈ h.support := mem_support_iff.mpr hne
    have h0 := mem_support_notMem_vars_zero hmem hih
    simp at h0
  rw [hsplit]
  change g.coeff d = (X i * g).coeff (d + Finsupp.single i 1) + h.coeff (d + Finsupp.single i 1)
  rw [hh0, add_zero, add_comm d, coeff_X_mul]

/-- In a splitting `p = X i * g + h` with `i ∉ g.vars` and `i ∉ h.vars`,
`g.vars ⊆ p.vars.erase i`. -/
lemma vars_split_right_subset_erase {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p g h : MvPolynomial σ R} {i : σ} (hig : i ∉ g.vars) (hih : i ∉ h.vars)
    (hsplit : p = X i * g + h) :
    g.vars ⊆ p.vars.erase i := by
  intro j hjg
  rw [Finset.mem_erase]
  refine ⟨fun hji ↦ hig (hji ▸ hjg), ?_⟩
  obtain ⟨d, hdg, hjd⟩ := (mem_vars_iff_mem_support j).mp hjg
  have hdp : d + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff, ← coeff_split_right hih hsplit]
    exact mem_support_iff.mp hdg
  refine (mem_vars_iff_mem_support j).mpr ⟨d + Finsupp.single i 1, hdp, ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  have hne : d j ≠ 0 := Finsupp.mem_support_iff.mp hjd
  omega

private lemma eval_update_of_notMem_vars {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} {i : σ} (hi : i ∉ p.vars) (x : σ → R) (t : R) :
    eval (Function.update x i t) p = eval x p :=
  eval₂Hom_congr' rfl
    (fun j hj _ ↦ Function.update_of_ne (fun h ↦ hi (by subst h; exact hj)) t x) rfl

private lemma eval_update_split {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p g h : MvPolynomial σ R} {i : σ} (hig : i ∉ g.vars) (hih : i ∉ h.vars)
    (hsplit : p = X i * g + h) (x : σ → R) (t : R) :
    eval (Function.update x i t) p = t * eval x g + eval x h := by
  rw [hsplit, map_add, map_mul, eval_X, Function.update_self,
    eval_update_of_notMem_vars hig, eval_update_of_notMem_vars hih]

private lemma split_right_ne_zero {σ R : Type*} [CommSemiring R]
    {p g h : MvPolynomial σ R} {i : σ} (hip : i ∈ p.vars) (hih : i ∉ h.vars)
    (hsplit : p = X i * g + h) :
    g ≠ 0 := by
  intro hg0
  rw [hg0, mul_zero, zero_add] at hsplit
  exact hih (hsplit ▸ hip)

private lemma card_vars_split_right_lt {σ R : Type*} [CommSemiring R]
    {p g h : MvPolynomial σ R} {i : σ} (hip : i ∈ p.vars) (hig : i ∉ g.vars)
    (hih : i ∉ h.vars) (hsplit : p = X i * g + h) :
    g.vars.card < p.vars.card := by
  classical
  exact (Finset.card_le_card (vars_split_right_subset_erase hig hih hsplit)).trans_lt
    (Finset.card_erase_lt_of_mem hip)

/-- In a splitting `p = X i * g + h` where `i ∉ g.vars` and `i ∉ h.vars`, the formal partial
derivative `MvPolynomial.pderiv i p` equals `g`. -/
lemma pderiv_eq_of_isMultilinear_split {σ R : Type*} [CommSemiring R]
    {p g h : MvPolynomial σ R} {i : σ} (hig : i ∉ g.vars) (hih : i ∉ h.vars)
    (hsplit : p = X i * g + h) :
    pderiv i p = g := by
  rw [hsplit, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hig,
    pderiv_eq_zero_of_notMem_vars hih]
  simp

/-- Coordinatewise affine Taylor expansion of a multilinear polynomial along variable `i` over any
commutative ring. -/
theorem eval_update_eq_add_mul_pderiv_of_isMultilinear {σ R : Type*} [CommRing R] [DecidableEq σ]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (x : σ → R) (i : σ) (t : R) :
    eval (Function.update x i t) p =
      eval x p + (t - x i) * eval x (pderiv i p) := by
  obtain ⟨g, h, _, _, hig, hih, hsplit⟩ := exists_isMultilinear_split_on_var hp i
  have heval_x : eval x p = x i * eval x g + eval x h := by
    rw [hsplit, map_add, map_mul, eval_X]
  rw [pderiv_eq_of_isMultilinear_split hig hih hsplit, eval_update_split hig hih hsplit, heval_x]
  ring

/-- 1D symmetric affine interpolation identity for multilinear polynomials over any field of
characteristic zero: `p(x[i ↦ t]) = ((1 - t) / 2) * p(x[i ↦ -1]) + ((1 + t) / 2) * p(x[i ↦ 1])`.
-/
theorem eval_update_of_isMultilinear {σ R : Type*} [Field R] [CharZero R] [DecidableEq σ]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (x : σ → R) (i : σ) (t : R) :
    eval (Function.update x i t) p =
      ((1 - t) / 2) * eval (Function.update x i (-1)) p +
        ((1 + t) / 2) * eval (Function.update x i 1) p := by
  obtain ⟨g, h, _, _, hig, hih, hsplit⟩ := exists_isMultilinear_split_on_var hp i
  simp only [eval_update_split hig hih hsplit]
  ring

/-! ### Field Surjectivity and Open-Orthant Non-Vanishing -/

/-- Every non-constant multilinear polynomial over a field `R` assumes every value in `R`. -/
theorem exists_eval_eq_of_isMultilinear_of_not_const {σ R : Type*} [Field R]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (hnc : ∀ r : R, p ≠ C r) (M : R) :
    ∃ x : σ → R, eval x p = M := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ q : MvPolynomial σ R, q.vars.card = n → IsMultilinear q →
      (∀ r : R, q ≠ C r) → ∀ target : R, ∃ x : σ → R, eval x q = target from
    hmain p.vars.card p rfl hp hnc M
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hcard hq hqnc target
    -- Step 1: Pick a variable `i` of the non-constant polynomial `q` and split `q = X i * g + h`.
    have hvars_ne : q.vars.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hqnc (q.coeff 0) (vars_eq_empty_iff_eq_C.mp hemp)
    obtain ⟨i, hiq⟩ := hvars_ne
    obtain ⟨g, h, hg, _, hig, hih, hsplit⟩ := exists_isMultilinear_split_on_var hq i
    have hg_ne_zero : g ≠ 0 := split_right_ne_zero hiq hih hsplit
    have hg_card_lt : g.vars.card < n :=
      hcard ▸ card_vars_split_right_lt hiq hig hih hsplit
    -- Step 2: Find `l'` where `g(l') ≠ 0`, either directly if `g` is constant or by induction.
    have hex_l' : ∃ l' : σ → R, eval l' g ≠ 0 := by
      by_cases hg_const : ∃ r : R, g = C r
      · obtain ⟨r, hr⟩ := hg_const
        have hr0 : r ≠ 0 := fun h0 ↦ hg_ne_zero (by simp [hr, h0])
        exact ⟨fun _ ↦ 0, by simp [hr, hr0]⟩
      · push Not at hg_const
        obtain ⟨l', hl'⟩ := ih g.vars.card hg_card_lt g rfl hg hg_const 1
        exact ⟨l', by simp [hl']⟩
    -- Step 3: Solve the affine equation `t * g(l') + h(l') = target` along coordinate `i`.
    obtain ⟨l', hl'⟩ := hex_l'
    let t : R := (target - eval l' h) / eval l' g
    refine ⟨Function.update l' i t, ?_⟩
    rw [eval_update_split hig hih hsplit]
    dsimp [t]
    rw [div_mul_cancel₀ _ hl', sub_add_cancel]

/-- Every nonzero multilinear polynomial `p` over a linearly ordered field `R` is nonzero at some
point lying in the open coordinate orthant specified by `∀ i, 0 < s i * x i` (for any nowhere-zero
sign vector `s : σ → R`). -/
theorem exists_eval_ne_zero_of_isMultilinear_sameSign {σ R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (hne : p ≠ 0)
    (s : σ → R) (hs : ∀ i : σ, s i ≠ 0) :
    ∃ x : σ → R, (∀ i : σ, 0 < s i * x i) ∧ eval x p ≠ 0 := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ q : MvPolynomial σ R, q.vars.card = n → IsMultilinear q →
      q ≠ 0 → ∃ x : σ → R, (∀ i : σ, 0 < s i * x i) ∧ eval x q ≠ 0 from
    hmain p.vars.card p rfl hp hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hcard hq hqne
    by_cases hvars : q.vars.Nonempty
    · -- Step 1: Split `q = X j * g + h` on some `j ∈ q.vars` and find an orthant point `x` with
      -- `g(x) ≠ 0`.
      obtain ⟨j, hjq⟩ := hvars
      obtain ⟨g, h, hg, _, hjg, hjh, hsplit⟩ := exists_isMultilinear_split_on_var hq j
      have hgne : g ≠ 0 := split_right_ne_zero hjq hjh hsplit
      have hg_lt : g.vars.card < n :=
        hcard ▸ card_vars_split_right_lt hjq hjg hjh hsplit
      obtain ⟨x, hx_sign, hxg⟩ := ih g.vars.card hg_lt g rfl hg hgne
      -- Step 2: Evaluate at `x₁ = x[j ↦ s j]` and `x₂ = x[j ↦ 2 * s j]` in the target orthant.
      let x₁ : σ → R := Function.update x j (s j)
      let x₂ : σ → R := Function.update x j (2 * s j)
      have hx₁_sign : ∀ i : σ, 0 < s i * x₁ i := fun i ↦ by
        by_cases hij : i = j
        · subst hij
          simp only [x₁, Function.update_self]
          exact mul_self_pos.mpr (hs i)
        · simp only [x₁, Function.update_of_ne hij]
          exact hx_sign i
      have hx₂_sign : ∀ i : σ, 0 < s i * x₂ i := fun i ↦ by
        by_cases hij : i = j
        · subst hij
          simp only [x₂, Function.update_self]
          rw [mul_left_comm]
          exact mul_pos two_pos (mul_self_pos.mpr (hs i))
        · simp only [x₂, Function.update_of_ne hij]
          exact hx_sign i
      -- Step 3: Since `q(x₂) - q(x₁) = s j * g(x) ≠ 0`, at least one evaluation is nonzero.
      have heval₁ : eval x₁ q = s j * eval x g + eval x h :=
        eval_update_split hjg hjh hsplit x (s j)
      have heval₂ : eval x₂ q = (2 * s j) * eval x g + eval x h :=
        eval_update_split hjg hjh hsplit x (2 * s j)
      have hdiff_ne : eval x₂ q - eval x₁ q ≠ 0 := by
        rw [heval₂, heval₁,
          show (2 * s j) * eval x g + eval x h - (s j * eval x g + eval x h) = s j * eval x g
            by ring]
        exact mul_ne_zero (hs j) hxg
      by_cases h1 : eval x₁ q = 0
      · refine ⟨x₂, hx₂_sign, fun h2 ↦ hdiff_ne (by rw [h1, h2, sub_self])⟩
      · exact ⟨x₁, hx₁_sign, h1⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hvars
      have hC : q = C (q.coeff 0) := vars_eq_empty_iff_eq_C.mp hvars
      have hcoeff_ne : q.coeff 0 ≠ 0 := fun h0 ↦ hqne (by rw [hC, h0, map_zero])
      refine ⟨s, fun i ↦ mul_self_pos.mpr (hs i), ?_⟩
      rw [hC, eval_C]
      exact hcoeff_ne

/-! ### Non-Vacuous Finite Witnesses -/

/-- Variable splitting witness on `Fin 2`: `X 0 * X 1 + C 3` splits on coordinate `0` into
`g = X 1` and `h = C 3`. -/
theorem exists_split_X_mul_X_fin_two :
    ∃ g h : MvPolynomial (Fin 2) ℝ,
      IsMultilinear g ∧ IsMultilinear h ∧ (0 : Fin 2) ∉ g.vars ∧ (0 : Fin 2) ∉ h.vars ∧
        X (0 : Fin 2) * X 1 + C (3 : ℝ) = X 0 * g + h := by
  have hml : IsMultilinear (X (0 : Fin 2) * X 1 + C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) := by
    have h01 : IsMultilinear (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) :=
      IsMultilinear.mul_of_disjoint_vars (isMultilinear_X 0) (isMultilinear_X 1)
        (Disjoint.mono (vars_X_subset 0) (vars_X_subset 1) (by decide))
    exact h01.add (isMultilinear_C 3)
  exact exists_isMultilinear_split_on_var hml 0

/-- Orthant non-vanishing witness on `Fin 2`: the nonzero multilinear polynomial `X 0 - C 1`
takes a nonzero value in the orthant `s = ![1, -1]` (where `x 0 > 0` and `x 1 < 0`). -/
theorem exists_eval_ne_zero_sameSign_fin_two :
    ∃ x : Fin 2 → ℝ, (∀ i : Fin 2, 0 < (![1, -1] : Fin 2 → ℝ) i * x i) ∧
      eval x (X (0 : Fin 2) - C (1 : ℝ) : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
  have hml : IsMultilinear (X (0 : Fin 2) - C (1 : ℝ) : MvPolynomial (Fin 2) ℝ) :=
    IsMultilinear.sub (isMultilinear_X 0) (isMultilinear_C 1)
  have hne : (X (0 : Fin 2) - C (1 : ℝ) : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have hev := congr_arg (eval ![0, (0 : ℝ)]) h
    simp at hev
  have hs : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> norm_num
  exact exists_eval_ne_zero_of_isMultilinear_sameSign hml hne ![1, -1] hs

end MvPolynomial
