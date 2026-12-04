/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import PaperLib.RingTheory.Polynomial.ModularResultant
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Weighted and Graded Degree Bounds for Sylvester Resultants

This module develops weighted and graded degree bounds for `Polynomial.resultant` over filtered
and multivariate polynomial rings, together with bounded-degree common-root vanishing, an explicit
$3 \times 3$ linear–quadratic Sylvester determinant formula, and complex root-count corollaries:

1. **Weighted Sylvester degree bound**: over any commutative ring `A` equipped with an additive
   degree filtration `w : A → WithBot ℕ`, if `f, g : A[X]` satisfy `w (f.coeff i) + i ≤ D_f` and
   `w (g.coeff j) + j ≤ D_g`, then `w (f.resultant g m n) + m * n ≤ m * D_g + n * D_f`.
2. **Bivariate and multivariate specializations**: specializing to `Polynomial.natDegree` on `k[Y]`
   and `MvPolynomial.totalDegree` on `MvPolynomial σ k` yields
   `deg (f.resultant g m n) ≤ m * D_g + n * D_f - m * n`.
3. **Common-root vanishing, linear–quadratic formula, and complex root counts**: bounded-degree
   modular common-root vanishing, the closed-form $3 \times 3$ resultant of a linear and quadratic
   polynomial, and distinct complex root counts when `f.discr ≠ 0`.

## Main results

- `Polynomial.degree_resultant_le`, `Polynomial.natDegree_resultant_le`,
  `Polynomial.totalDegree_resultant_le`: weighted, bivariate, and multivariate degree bounds for
  `Polynomial.resultant`.
- `Polynomial.map_resultant_eq_zero_of_common_root_le`: modular common-root vanishing for
  bounded-degree Sylvester resultants.
- `Polynomial.resultant_linear_quadratic`: closed-form $3 \times 3$ resultant of `a₁ * X + a₀` and
  `b₂ * X ^ 2 + b₁ * X + b₀`.
- `Polynomial.card_toFinset_roots_complex_of_discr_ne_zero`: `d` distinct complex roots for a
  real polynomial of positive degree `d` with nonvanishing discriminant.

## References

- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, `doi:10.1007/978-0-8176-4771-1`.
- David A. Cox, John Little, and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 3rd ed.,
  Springer, 2007, `doi:10.1007/978-0-387-35651-8`.
- David A. Cox, John Little, and Donal O'Shea, *Using Algebraic Geometry*, 2nd ed., Springer,
  2005, `doi:10.1007/b138611`.

## Tags

Sylvester resultant, weighted degree, Bézout bound, discriminant, complex roots
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Polynomial

section WeightedDegree

private lemma sum_range_add_eq (m n : ℕ) :
    ∑ i ∈ Finset.range (m + n), i =
      ∑ j ∈ Finset.range m, j + ∑ j ∈ Finset.range n, j + m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_range_succ, Finset.sum_range_succ (n := n), ih, Nat.mul_succ]
    ring

private lemma filtration_sum_le {ι A : Type*} [AddCommMonoid A] (w : A → WithBot ℕ)
    (hw0 : w 0 = ⊥) (hw_add : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (s : Finset ι) (f : ι → A) (B : WithBot ℕ) (hf : ∀ i ∈ s, w (f i) ≤ B) :
    w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp [hw0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma filtration_finset_prod_le {ι A : Type*} [CommMonoid A] (w : A → WithBot ℕ)
    (hw1 : w 1 ≤ 0) (hw_mul : ∀ x y, w (x * y) ≤ w x + w y)
    (s : Finset ι) (f : ι → A) :
    w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hw1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hw_mul _ _).trans (add_le_add le_rfl ih)

private lemma filtration_zsmul_le {A : Type*} [AddCommGroup A] (w : A → WithBot ℕ)
    (hw0 : w 0 = ⊥) (hw_add : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hw_neg : ∀ x, w (-x) ≤ w x) (k : ℤ) (x : A) : w (k • x) ≤ w x := by
  induction k using Int.induction_on with
  | zero => simp [hw0]
  | succ n ih =>
    rw [add_zsmul, one_zsmul]
    exact (hw_add _ _).trans (max_le ih le_rfl)
  | pred n ih =>
    rw [sub_zsmul, one_zsmul]
    exact (hw_add _ _).trans (max_le ih (hw_neg x))

private lemma withBot_natCast_le (a b : ℕ) :
    (Nat.cast a : WithBot ℕ) ≤ (Nat.cast b : WithBot ℕ) ↔ a ≤ b := by
  simp

private lemma withBot_add_cancel_right_le {a : WithBot ℕ} {b c s : ℕ}
    (h : a + ((b + s : ℕ) : WithBot ℕ) ≤ ((c + s : ℕ) : WithBot ℕ)) :
    a + (b : WithBot ℕ) ≤ (c : WithBot ℕ) := by
  cases a with
  | bot => simp
  | coe d =>
    change ((d : ℕ) : WithBot ℕ) + ((b + s : ℕ) : WithBot ℕ) ≤ ((c + s : ℕ) : WithBot ℕ) at h
    rw [← Nat.cast_add, withBot_natCast_le] at h
    change ((d : ℕ) : WithBot ℕ) + ((b : ℕ) : WithBot ℕ) ≤ ((c : ℕ) : WithBot ℕ)
    rw [← Nat.cast_add, withBot_natCast_le]
    omega

private lemma filtration_sum_add_le {ι A : Type*} [AddCommMonoid A] (w : A → WithBot ℕ)
    (hw0 : w 0 = ⊥) (hw_add : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (s : Finset ι) (u : ι → A) (k B : ℕ)
    (hu : ∀ i ∈ s, w (u i) + (k : WithBot ℕ) ≤ (B : WithBot ℕ)) :
    w (∑ i ∈ s, u i) + (k : WithBot ℕ) ≤ (B : WithBot ℕ) := by
  classical
  by_cases hsum : w (∑ i ∈ s, u i) = ⊥
  · simp [hsum]
  · obtain ⟨i₀, hi₀, hne⟩ : ∃ i ∈ s, w (u i) ≠ ⊥ := by
      by_contra! hall
      exact hsum (le_bot_iff.mp (filtration_sum_le w hw0 hw_add s u ⊥
        fun i hi ↦ le_of_eq (hall i hi)))
    obtain ⟨d₀, hd₀⟩ := WithBot.ne_bot_iff_exists.mp hne
    have hkB : k ≤ B := by
      have h0 := hu i₀ hi₀
      have hd₀' : ((d₀ : ℕ) : WithBot ℕ) = w (u i₀) := (WithBot.coe_natCast d₀).trans hd₀
      rw [← hd₀', ← Nat.cast_add, withBot_natCast_le] at h0
      omega
    have hsub : ∀ i ∈ s, w (u i) ≤ ((B - k : ℕ) : WithBot ℕ) := by
      intro i hi
      cases hval : w (u i) with
      | bot => simp
      | coe d =>
        have hle := hu i hi
        have hval' : w (u i) = ((d : ℕ) : WithBot ℕ) := hval.trans (WithBot.coe_natCast d).symm
        rw [hval', ← Nat.cast_add, withBot_natCast_le] at hle
        change ((d : ℕ) : WithBot ℕ) ≤ ((B - k : ℕ) : WithBot ℕ)
        rw [withBot_natCast_le]
        omega
    have hle := filtration_sum_le w hw0 hw_add s u _ hsub
    calc
      w (∑ i ∈ s, u i) + (k : WithBot ℕ)
        ≤ ((B - k : ℕ) : WithBot ℕ) + (k : WithBot ℕ) := add_le_add hle le_rfl
      _ = (B : WithBot ℕ) := by exact_mod_cast Nat.sub_add_cancel hkB

private lemma sylvester_entry_filtration_le {A : Type*} [CommRing A] (w : A → WithBot ℕ)
    (hw0 : w 0 = ⊥) {f g : A[X]} {m n D_f D_g : ℕ}
    (hf : ∀ i, w (f.coeff i) + (i : WithBot ℕ) ≤ D_f)
    (hg : ∀ j, w (g.coeff j) + (j : WithBot ℕ) ≤ D_g)
    (i j : Fin (m + n)) :
    w (f.sylvester g m n i j) + ((i : ℕ) : WithBot ℕ) ≤
      j.addCases (fun j₁ ↦ ((D_g + (j₁ : ℕ) : ℕ) : WithBot ℕ))
        (fun j₁ ↦ ((D_f + (j₁ : ℕ) : ℕ) : WithBot ℕ)) := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
    split_ifs with h
    · have h1 := hg ((i : ℕ) - (j₁ : ℕ))
      have hij : (((i : ℕ) - (j₁ : ℕ) : ℕ) : WithBot ℕ) + ((j₁ : ℕ) : WithBot ℕ) =
          ((i : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.sub_add_cancel h.1
      rw [← hij, ← add_assoc, Nat.cast_add]
      exact add_le_add h1 le_rfl
    · simp [hw0]
  | right j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
    split_ifs with h
    · have h1 := hf ((i : ℕ) - (j₁ : ℕ))
      have hij : (((i : ℕ) - (j₁ : ℕ) : ℕ) : WithBot ℕ) + ((j₁ : ℕ) : WithBot ℕ) =
          ((i : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.sub_add_cancel h.1
      rw [← hij, ← add_assoc, Nat.cast_add]
      exact add_le_add h1 le_rfl
    · simp [hw0]

private lemma sylvester_perm_filtration_le {A : Type*} [CommRing A] (w : A → WithBot ℕ)
    (hw0 : w 0 = ⊥) (hw1 : w 1 ≤ 0)
    (hw_add : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hw_mul : ∀ x y, w (x * y) ≤ w x + w y)
    (hw_neg : ∀ x, w (-x) ≤ w x)
    {f g : A[X]} {m n D_f D_g : ℕ}
    (hf : ∀ i, w (f.coeff i) + (i : WithBot ℕ) ≤ D_f)
    (hg : ∀ j, w (g.coeff j) + (j : WithBot ℕ) ≤ D_g)
    (σ : Equiv.Perm (Fin (m + n))) :
    w (Equiv.Perm.sign σ • ∏ i : Fin (m + n), f.sylvester g m n (σ i) i) +
      ((m * n : ℕ) : WithBot ℕ) ≤ ((m * D_g + n * D_f : ℕ) : WithBot ℕ) := by
  -- Step 1: bound the product weight plus row-index sum by the column-wise bound sum.
  rw [Units.smul_def]
  have hprod : w (∏ i : Fin (m + n), f.sylvester g m n (σ i) i) ≤
      ∑ i : Fin (m + n), w (f.sylvester g m n (σ i) i) :=
    filtration_finset_prod_le w hw1 hw_mul Finset.univ _
  have hsum_le : (∑ i : Fin (m + n), w (f.sylvester g m n (σ i) i)) +
      (∑ i : Fin (m + n), ((σ i : Fin (m + n)) : ℕ) : WithBot ℕ) ≤
      ∑ i : Fin (m + n),
        ((i : Fin (m + n)).addCases (fun j₁ ↦ ((D_g + (j₁ : ℕ) : ℕ) : WithBot ℕ))
          (fun j₁ ↦ ((D_f + (j₁ : ℕ) : ℕ) : WithBot ℕ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sylvester_entry_filtration_le w hw0 hf hg (σ i) i
  -- Step 2: rewrite both index sums in terms of `S = ∑ range m + ∑ range n` and cancel `S`.
  set S : ℕ := ∑ j₁ ∈ Finset.range m, j₁ + ∑ j₁ ∈ Finset.range n, j₁
  have hrhs : (∑ i : Fin (m + n),
        ((i : Fin (m + n)).addCases (fun j₁ ↦ ((D_g + (j₁ : ℕ) : ℕ) : WithBot ℕ))
          (fun j₁ ↦ ((D_f + (j₁ : ℕ) : ℕ) : WithBot ℕ)))) =
      ((m * D_g + n * D_f + S : ℕ) : WithBot ℕ) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Nat.cast_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range, S]
    push_cast
    ring
  have hlhs_idx : (∑ i : Fin (m + n), (((σ i : Fin (m + n)) : ℕ) : WithBot ℕ)) =
      ((m * n + S : ℕ) : WithBot ℕ) := by
    have hcomp : (∑ i : Fin (m + n), (((σ i : Fin (m + n)) : ℕ) : WithBot ℕ)) =
        ∑ i : Fin (m + n), ((i : ℕ) : WithBot ℕ) :=
      Equiv.sum_comp σ (fun i : Fin (m + n) ↦ ((i : ℕ) : WithBot ℕ))
    rw [hcomp, Fin.sum_univ_eq_sum_range, ← Nat.cast_sum, sum_range_add_eq, add_comm S (m * n)]
  rw [hrhs, hlhs_idx] at hsum_le
  -- Step 3: account for the permutation sign `Equiv.Perm.sign σ`.
  have hfin : w (∏ i : Fin (m + n), f.sylvester g m n (σ i) i) +
      ((m * n : ℕ) : WithBot ℕ) ≤ ((m * D_g + n * D_f : ℕ) : WithBot ℕ) :=
    withBot_add_cancel_right_le ((add_le_add hprod le_rfl).trans hsum_le)
  exact (add_le_add (filtration_zsmul_le w hw0 hw_add hw_neg _ _) le_rfl).trans hfin

/-- General weighted/filtration degree bound for `Polynomial.resultant`: if `w : A → WithBot ℕ`
is an additive filtration on a commutative ring `A` and `f, g : A[X]` satisfy
`w (f.coeff i) + i ≤ D_f` and `w (g.coeff j) + j ≤ D_g`, then
`w (f.resultant g m n) + m * n ≤ m * D_g + n * D_f`. -/
theorem degree_resultant_le {A : Type*} [CommRing A] (w : A → WithBot ℕ)
    (hw0 : w 0 = ⊥) (hw1 : w 1 ≤ 0)
    (hw_add : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hw_mul : ∀ x y, w (x * y) ≤ w x + w y)
    (hw_neg : ∀ x, w (-x) ≤ w x)
    {f g : A[X]} {m n D_f D_g : ℕ}
    (hf : ∀ i, w (f.coeff i) + (i : WithBot ℕ) ≤ D_f)
    (hg : ∀ j, w (g.coeff j) + (j : WithBot ℕ) ≤ D_g) :
    w (f.resultant g m n) + ((m * n : ℕ) : WithBot ℕ) ≤
      ((m * D_g + n * D_f : ℕ) : WithBot ℕ) := by
  rw [resultant, Matrix.det_apply]
  exact filtration_sum_add_le w hw0 hw_add Finset.univ _ _ _ fun σ _ ↦
    sylvester_perm_filtration_le w hw0 hw1 hw_add hw_mul hw_neg hf hg σ

private lemma natDeg_resultant_le_of_filtration {A : Type*} [CommRing A] (deg : A → ℕ)
    (h1 : deg 1 = 0)
    (hadd : ∀ x y, deg (x + y) ≤ max (deg x) (deg y))
    (hmul : ∀ x y, deg (x * y) ≤ deg x + deg y)
    (hneg : ∀ x, deg (-x) ≤ deg x)
    {f g : A[X]} {m n D_f D_g : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → deg (f.coeff i) + i ≤ D_f)
    (hg : ∀ j, g.coeff j ≠ 0 → deg (g.coeff j) + j ≤ D_g)
    (hres : f.resultant g m n ≠ 0) :
    deg (f.resultant g m n) ≤ m * D_g + n * D_f - m * n := by
  classical
  let w : A → WithBot ℕ := fun p ↦ if p = 0 then ⊥ else (Nat.cast (deg p) : WithBot ℕ)
  have hw0 : w 0 = ⊥ := by simp [w]
  have hw1 : w 1 ≤ 0 := by by_cases h10 : (1 : A) = 0 <;> simp [w, h10, h1]
  have hw_add : ∀ x y : A, w (x + y) ≤ max (w x) (w y) := fun x y ↦ by
    by_cases hxy : x + y = 0
    · simp [w, hxy]
    · by_cases hx : x = 0
      · simp [w, hx]
      · by_cases hy : y = 0
        · simp [w, hy]
        · simp only [w, hxy, hx, hy, ↓reduceIte, ← WithBot.coe_natCast, ← WithBot.coe_max,
            WithBot.coe_le_coe]
          exact hadd x y
  have hw_mul : ∀ x y : A, w (x * y) ≤ w x + w y := fun x y ↦ by
    by_cases hxy : x * y = 0
    · simp [w, hxy]
    · have hx : x ≠ 0 := left_ne_zero_of_mul hxy
      have hy : y ≠ 0 := right_ne_zero_of_mul hxy
      simp only [w, hxy, hx, hy, ↓reduceIte]
      exact_mod_cast hmul x y
  have hw_neg : ∀ x : A, w (-x) ≤ w x := fun x ↦ by
    by_cases hx : x = 0
    · simp [w, hx]
    · simp only [w, hx, neg_ne_zero.mpr hx, ↓reduceIte]
      exact_mod_cast hneg x
  have hdeg := degree_resultant_le w hw0 hw1 hw_add hw_mul hw_neg
    (f := f) (g := g) (m := m) (n := n) (D_f := D_f) (D_g := D_g)
    (fun i ↦ by
      by_cases hi : f.coeff i = 0
      · simp [w, hi]
      · simp only [w, hi, ↓reduceIte]
        exact_mod_cast hf i hi)
    (fun j ↦ by
      by_cases hj : g.coeff j = 0
      · simp [w, hj]
      · simp only [w, hj, ↓reduceIte]
        exact_mod_cast hg j hj)
  simp only [w, hres, ↓reduceIte] at hdeg
  rw [← Nat.cast_add, withBot_natCast_le] at hdeg
  omega

/-- Bivariate degree bound for `Polynomial.resultant`: if `f, g : (k[X])[X]` satisfy
`(f.coeff i).natDegree + i ≤ D_f` whenever `f.coeff i ≠ 0` and `(g.coeff j).natDegree + j ≤ D_g`
whenever `g.coeff j ≠ 0`, then `(f.resultant g m n).natDegree ≤ m * D_g + n * D_f - m * n`. -/
theorem natDegree_resultant_le {k : Type*} [CommRing k] {f g : (k[X])[X]} {m n D_f D_g : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ D_f)
    (hg : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ D_g) :
    (f.resultant g m n).natDegree ≤ m * D_g + n * D_f - m * n := by
  by_cases hres : f.resultant g m n = 0
  · simp [hres]
  · exact natDeg_resultant_le_of_filtration (A := k[X]) Polynomial.natDegree natDegree_one
      natDegree_add_le (fun _ _ ↦ natDegree_mul_le) (fun p ↦ by rw [natDegree_neg])
      (f := f) (g := g) (m := m) (n := n) (D_f := D_f) (D_g := D_g) hf hg hres

/-- Multivariate total-degree bound for `Polynomial.resultant`: if `f, g : (MvPolynomial σ k)[X]`
satisfy `(f.coeff i).totalDegree + i ≤ D_f` whenever `f.coeff i ≠ 0` and
`(g.coeff j).totalDegree + j ≤ D_g` whenever `g.coeff j ≠ 0`, then
`(f.resultant g m n).totalDegree ≤ m * D_g + n * D_f - m * n`. -/
theorem totalDegree_resultant_le {σ k : Type*} [CommRing k]
    {f g : (MvPolynomial σ k)[X]} {m n D_f D_g : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).totalDegree + i ≤ D_f)
    (hg : ∀ j, g.coeff j ≠ 0 → (g.coeff j).totalDegree + j ≤ D_g) :
    (f.resultant g m n).totalDegree ≤ m * D_g + n * D_f - m * n := by
  by_cases hres : f.resultant g m n = 0
  · simp [hres]
  · exact natDeg_resultant_le_of_filtration (A := MvPolynomial σ k) MvPolynomial.totalDegree
      MvPolynomial.totalDegree_one MvPolynomial.totalDegree_add MvPolynomial.totalDegree_mul
      (fun p ↦ by rw [MvPolynomial.totalDegree_neg]) (f := f) (g := g) (m := m) (n := n)
      (D_f := D_f) (D_g := D_g) hf hg hres

end WeightedDegree

section CommonRootAndLinearQuadratic

/-- Common-root vanishing for bounded-degree Sylvester resultants: if `φ : R →+* F` maps into a
field `F`, `f.natDegree ≤ m`, `g.natDegree ≤ n`, `0 < f.natDegree ∨ 0 < g.natDegree`, and
`f.map φ` and `g.map φ` share a root in an extension `K` of `F`, then
`φ (f.resultant g m n) = 0`. -/
theorem map_resultant_eq_zero_of_common_root_le {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* F) {f g : R[X]} {m n : ℕ} (hfm : f.natDegree ≤ m) (hgn : g.natDegree ≤ n)
    (hdeg : 0 < f.natDegree ∨ 0 < g.natDegree) {K : Type*} [Field K] [Algebra F K] {α : K}
    (hf : aeval α (f.map φ) = 0) (hg : aeval α (g.map φ) = 0) :
    φ (f.resultant g m n) = 0 := by
  have hm : m = f.natDegree + (m - f.natDegree) := (Nat.add_sub_of_le hfm).symm
  have hn : n = g.natDegree + (n - g.natDegree) := (Nat.add_sub_of_le hgn).symm
  rw [hm, hn, resultant_add_left_deg _ _ _ _ _ le_rfl,
    resultant_add_right_deg _ _ _ _ _ le_rfl]
  simp only [map_mul, map_pow, map_neg, map_one,
    map_resultant_eq_zero_of_common_root φ hdeg hf hg, mul_zero]

/-- Closed-form $3 \times 3$ resultant of a linear polynomial `a₁ * X + a₀` and a quadratic
polynomial `b₂ * X ^ 2 + b₁ * X + b₀`. -/
theorem resultant_linear_quadratic {R : Type*} [CommRing R] (a₁ a₀ b₂ b₁ b₀ : R) :
    (C a₁ * X + C a₀).resultant (C b₂ * X ^ 2 + C b₁ * X + C b₀) 1 2 =
      b₀ * a₁ ^ 2 - b₁ * a₁ * a₀ + b₂ * a₀ ^ 2 := by
  let f : R[X] := C a₁ * X + C a₀
  let g : R[X] := C b₂ * X ^ 2 + C b₁ * X + C b₀
  have hmat : f.sylvester g 1 2 =
      Matrix.of ![![b₀, a₀, 0], ![b₁, a₁, a₀], ![b₂, 0, a₁]] := by
    ext i j
    have hf0 : f.coeff 0 = a₀ := by simp [f]
    have hf1 : f.coeff 1 = a₁ := by simp [f]
    have hg0 : g.coeff 0 = b₀ := by simp [g]
    have hg1 : g.coeff 1 = b₁ := by simp [g]
    have hg2 : g.coeff 2 = b₂ := by simp [g]
    fin_cases i <;> fin_cases j <;>
      simp [sylvester, Fin.addCases, hf0, hf1, hg0, hg1, hg2]
  rw [resultant, hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

end CommonRootAndLinearQuadratic

section DiscriminantSeparability

/-- If `f : ℝ[X]` has `f.natDegree = d` with `0 < d` and `f.discr ≠ 0`, then `f` has `d` distinct
roots in `ℂ`. -/
theorem card_toFinset_roots_complex_of_discr_ne_zero {f : ℝ[X]} {d : ℕ}
    (hd : f.natDegree = d) (hpos : 0 < d) (hdiscr : f.discr ≠ 0) :
    (f.map (algebraMap ℝ ℂ)).roots.toFinset.card = d := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hd; omega
  have hsep : f.Separable := (discr_ne_zero_iff hf0).mp hdiscr
  have hsepC : (f.map (algebraMap ℝ ℂ)).Separable := hsep.map
  have hnodup : (f.map (algebraMap ℝ ℂ)).roots.Nodup := nodup_roots hsepC
  have hsplit : (f.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hd]

end DiscriminantSeparability

end Polynomial
