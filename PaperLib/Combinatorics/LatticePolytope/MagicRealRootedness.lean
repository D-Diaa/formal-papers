/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv
public import PaperLib.Combinatorics.LatticePolytope.MagicPositivity

import PaperLib.Analysis.Interlacing.LiuWang
import PaperLib.Analysis.Interlacing.Obreschkoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Magic Transform, Canonical Ehrhart Polynomials, and Brändén's Real-Rootedness Theorem

Degree-$d$ magic transform, bridge to `Polynomial.magicBasis` and `Polynomial.magicCoeff`,
Ehrhart positivity and canonical `PaperLib.LatticePolytope.ehrhartPoly` bridges, and Brändén's
real-rootedness theorem for $h^*$-polynomials under standard Lean axioms (P. Brändén,
*Trans. Amer. Math. Soc.* **358** (2006), 3697–3716; L. Ferroni and A. Higashitani, *EMS Surv.
Math. Sci.* (2024); M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed. (2015)).

## Main declarations

- `Polynomial.magicTransform`, `Polynomial.eval_magicTransform_eq`,
  `Polynomial.magicTransform_magicBasis`, `Polynomial.magicTransform_eq_sum_magicCoeff`,
  `Polynomial.coeff_magicTransform_eq_magicCoeff`,
  `Polynomial.isMagicPositiveAt_iff_magicTransform`,
  `Polynomial.IsMagicPositiveAt.isMagicPositive`: degree-$d$ magic transform and coordinate bridge
  to `Polynomial.magicCoeff` and `Polynomial.IsMagicPositive`.
- `Polynomial.magicHStarBasis`, `Polynomial.one_sub_X_pow_mul_magicBasis_series`,
  `Polynomial.isNonposRealRooted_magicHStarBasis`, `Polynomial.brandenInterlaces_magicHStarBasis`:
  magic $h^*$-basis polynomials, generating series identity, nonpositive real-rootedness, and
  pairwise Brändén interlacing.
- `LatticePolytope.IsEhrhartPositive`, `LatticePolytope.ehrhartPoly_eq_of_eval_pos`,
  `LatticePolytope.ehrhartPoly_eq_of_eval`, `LatticePolytope.ehrhartPoly_image_affineEquiv`,
  `LatticePolytope.isMagicPositive_of_ehrhartPoly_isMagicPositiveAt`,
  `LatticePolytope.isMagicPositive_iff_magicTransform_of_natDegree_eq`,
  `LatticePolytope.IsMagicPositive.isEhrhartPositive`,
  `LatticePolytope.IsMagicPositive.image_affineEquiv`: Ehrhart positivity, uniqueness and
  unimodular invariance of `PaperLib.LatticePolytope.ehrhartPoly`, and magic-positivity bridges.
- `LatticePolytope.hStarPoly_eq_sum_magicHStarBasis`,
  `LatticePolytope.isNonposRealRooted_hStarPoly_of_isMagicPositiveAt`,
  `LatticePolytope.IsMagicPositive.isNonposRealRooted_hStarPoly`,
  `LatticePolytope.unitSquare`, `LatticePolytope.stdTriangle`: Brändén's real-rootedness theorem
  and planar witnesses separating Ehrhart positivity from magic positivity.
-/

public section

open scoped Pointwise Polynomial

namespace Polynomial

private lemma eq_of_eval_pos_nat {p q : ℝ[X]}
    (h : ∀ n : ℕ, 1 ≤ n → p.eval (n : ℝ) = q.eval (n : ℝ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := (Finset.Icc 1 ((p - q).natDegree + 1)).image (Nat.cast : ℕ → ℝ)
  have hcard : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hsub_r : S ⊆ (p - q).roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    exact Multiset.mem_toFinset.mpr
      ((mem_roots hsub).mpr (by simp [h n (Finset.mem_Icc.mp hn).1]))
  have := (hcard.symm.trans_le (Finset.card_le_card hsub_r)).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' (p - q)))
  omega

/-- Evaluation of the degree-$d$ magic basis element $X^i (X + 1)^{d - i}$ at a point. -/
@[simp, grind =]
lemma eval_magicBasis (R : Type*) [CommSemiring R] (d i : ℕ) (x : R) :
    (magicBasis R d i).eval x = x ^ i * (x + 1) ^ (d - i) := by
  simp [magicBasis_def]

/-- Every monomial coefficient of `magicBasis R d i` is nonnegative. -/
theorem coeff_magicBasis_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (d i k : ℕ) : 0 ≤ (magicBasis R d i).coeff k := by
  have hmul : ∀ (p q : R[X]), (∀ m, 0 ≤ p.coeff m) → (∀ m, 0 ≤ q.coeff m) →
      ∀ m, 0 ≤ (p * q).coeff m := fun p q hp hq m ↦ by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hp ab.1) (hq ab.2)
  have hX1 : ∀ m, 0 ≤ (X + 1 : R[X]).coeff m := fun m ↦ by
    rw [coeff_add, coeff_X, ← C_1, coeff_C]
    exact add_nonneg (by split_ifs <;> [exact zero_le_one; exact le_rfl])
      (by split_ifs <;> [exact zero_le_one; exact le_rfl])
  have hpow : ∀ n m, 0 ≤ ((X + 1 : R[X]) ^ n).coeff m := fun n ↦ by
    induction n with
    | zero =>
      intro m
      rw [pow_zero, ← C_1, coeff_C]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    | succ n ih =>
      intro m
      rw [pow_succ]
      exact hmul ((X + 1 : R[X]) ^ n) (X + 1) ih hX1 m
  rw [magicBasis_def]
  exact hmul (X ^ i) ((X + 1 : R[X]) ^ (d - i))
    (fun m ↦ by rw [coeff_X_pow]; split_ifs <;> first | exact le_rfl | exact zero_le_one)
    (hpow (d - i)) k

/-- The degree-$d$ magic transform $\mathcal{M}_d(f) = \sum_{k=0}^d f_k X^k (1 - X)^{d - k}$. -/
noncomputable def magicTransform {R : Type*} [Ring R] (d : ℕ) (f : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (d + 1), C (f.coeff k) * X ^ k * (1 - X) ^ (d - k)

/-- Definitional unfolding of `Polynomial.magicTransform`. -/
theorem magicTransform_def {R : Type*} [Ring R] (d : ℕ) (f : R[X]) :
    magicTransform d f =
      ∑ k ∈ Finset.range (d + 1), C (f.coeff k) * X ^ k * (1 - X) ^ (d - k) := by rfl

/-- `magicTransform d f` has natural degree at most $d$. -/
theorem natDegree_magicTransform_le {R : Type*} [Ring R] (d : ℕ) (f : R[X]) :
    (magicTransform d f).natDegree ≤ d := by
  rw [magicTransform_def]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkd := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have h1X : (1 - X : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le 1 X).trans (max_le (by simp) natDegree_X_le)
  exact natDegree_mul_le.trans ((Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le k))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left (d - k) h1X))).trans (by omega))

/-- Rational evaluation of `magicTransform d f` when $\deg(f) \le d$ and $1 - y \ne 0$. -/
theorem eval_magicTransform_eq {K : Type*} [Field K] {d : ℕ} {f : K[X]} (hf : f.natDegree ≤ d)
    {y : K} (hy : 1 - y ≠ 0) :
    (magicTransform d f).eval y = (1 - y) ^ d * f.eval (y / (1 - y)) := by
  rw [magicTransform_def, eval_finsetSum,
    eval_eq_sum_range' (Nat.lt_succ_of_le hf) (y / (1 - y)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, div_pow]
  have hsplit : (1 - y) ^ d = (1 - y) ^ k * (1 - y) ^ (d - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  have hpow : (1 - y) ^ k ≠ 0 := pow_ne_zero k hy
  calc f.coeff k * y ^ k * (1 - y) ^ (d - k)
      = (1 - y) ^ (d - k) * (f.coeff k * ((y ^ k / (1 - y) ^ k) * (1 - y) ^ k)) := by
        rw [div_mul_cancel₀ _ hpow]
        ring
    _ = (1 - y) ^ k * (1 - y) ^ (d - k) * (f.coeff k * (y ^ k / (1 - y) ^ k)) := by ring

private lemma magicTransform_add {R : Type*} [Ring R] (d : ℕ) (f g : R[X]) :
    magicTransform d (f + g) = magicTransform d f + magicTransform d g := by
  simp only [magicTransform_def, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma magicTransform_C_mul {R : Type*} [Ring R] (d : ℕ) (c : R) (f : R[X]) :
    magicTransform d (C c * f) = C c * magicTransform d f := by
  simp only [magicTransform_def, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma magicTransform_sum {R : Type*} {ι : Type*} [Ring R] (d : ℕ) (s : Finset ι)
    (g : ι → R[X]) :
    magicTransform d (∑ i ∈ s, g i) = ∑ i ∈ s, magicTransform d (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [magicTransform_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, magicTransform_add, ih, Finset.sum_insert ha]

private lemma magicTransform_X_pow {R : Type*} [Ring R] {d m : ℕ} (hm : m ≤ d) :
    magicTransform d ((X : R[X]) ^ m) = (X : R[X]) ^ m * (1 - X) ^ (d - m) := by
  rw [magicTransform_def, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    simp [coeff_X_pow, hkm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot

/-- Applying `magicTransform d` to `magicBasis R d i` ($i \le d$) yields $X^i$. -/
theorem magicTransform_magicBasis {R : Type*} [CommRing R] {d i : ℕ} (hi : i ≤ d) :
    magicTransform d (magicBasis R d i) = (X : R[X]) ^ i := by
  have hexp : magicBasis R d i =
      ∑ j ∈ Finset.range (d - i + 1), C (((d - i).choose j : ℕ) : R) * (X : R[X]) ^ (i + j) := by
    rw [magicBasis_def, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← C_eq_natCast, pow_add]
    ring
  rw [hexp, magicTransform_sum]
  have hterm : ∑ j ∈ Finset.range (d - i + 1),
      magicTransform d (C (((d - i).choose j : ℕ) : R) * (X : R[X]) ^ (i + j)) =
      (X : R[X]) ^ i * ∑ j ∈ Finset.range (d - i + 1),
        (X : R[X]) ^ j * (1 - X) ^ (d - i - j) * (((d - i).choose j : ℕ) : R[X]) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : i + j ≤ d := by have := Finset.mem_range.mp hj; omega
    rw [magicTransform_C_mul, magicTransform_X_pow hjd, C_eq_natCast,
      show d - (i + j) = d - i - j by omega, pow_add]
    ring
  rw [hterm, ← add_pow, show (X : R[X]) + (1 - X) = 1 by ring, one_pow, mul_one]

/-- Exact monomial expansion of `magicTransform d f` in terms of `f.magicCoeff d i` when
`f.natDegree ≤ d`. -/
theorem magicTransform_eq_sum_magicCoeff {R : Type*} [CommRing R] {d : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ d) :
    magicTransform d f = ∑ i ∈ Finset.range (d + 1), C (f.magicCoeff d i) * X ^ i := by
  conv_lhs => rw [← magicCoeff_sum_magicBasis hf]
  rw [magicTransform_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [magicTransform_C_mul, magicTransform_magicBasis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Extracting the $i$-th coefficient ($i \le d$) of `magicTransform d f` yields `f.magicCoeff d i`
when `f.natDegree ≤ d`. -/
theorem coeff_magicTransform_eq_magicCoeff {R : Type*} [CommRing R] {d i : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ d) (hi : i ≤ d) :
    (magicTransform d f).coeff i = f.magicCoeff d i := by
  rw [magicTransform_eq_sum_magicCoeff hf, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot

/-- Uniqueness of coordinates in the degree-$d$ magic basis expressed via `magicTransform d`. -/
theorem coeff_magicTransform_eq_of_eq_sum {R : Type*} [CommRing R] {d i : ℕ} {f : R[X]}
    {μ : ℕ → R} (hf : f = ∑ j ∈ Finset.range (d + 1), C (μ j) * magicBasis R d j)
    (hi : i ≤ d) :
    (magicTransform d f).coeff i = μ i := by
  have hdeg : f.natDegree ≤ d := by
    rw [hf]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (natDegree_C_mul_le _ _).trans
        (natDegree_magicBasis_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [coeff_magicTransform_eq_magicCoeff hdeg hi, magicCoeff_eq_of_eq_sum μ hf hi]

/-- Equivalence between `f.IsMagicPositiveAt d` and coefficientwise nonnegativity of
`magicTransform d f` up to degree $d$ when `f.natDegree ≤ d`. -/
theorem isMagicPositiveAt_iff_magicTransform {R : Type*} [CommRing R] [PartialOrder R]
    {d : ℕ} {f : R[X]} (hf : f.natDegree ≤ d) :
    f.IsMagicPositiveAt d ↔ ∀ i ≤ d, 0 ≤ (magicTransform d f).coeff i := by
  rw [isMagicPositiveAt_def, and_iff_right hf]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
    rw [coeff_magicTransform_eq_magicCoeff hf hi]

/-- Magic positivity at any degree bound $d \ge \deg(f)$ implies `Polynomial.IsMagicPositive`. -/
theorem IsMagicPositiveAt.isMagicPositive {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedAddMonoid R] {f : R[X]} {d : ℕ} (hf : f.IsMagicPositiveAt d) :
    f.IsMagicPositive := by
  rw [isMagicPositiveAt_def] at hf
  by_cases hf0 : f = 0
  · subst hf0
    exact isMagicPositive_zero
  · have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ hf0 <| by
      ext k
      simpa [mul_one, mul_zero] using (congrArg (fun c : R ↦ f.coeff k * c) h01).symm⟩⟩
    have hsum : f = ∑ i ∈ Finset.range (d + 1), C (f.magicCoeff d i) * magicBasis R d i :=
      (magicCoeff_sum_magicBasis hf.1).symm
    have hcoeff_d : f.coeff d = ∑ i ∈ Finset.range (d + 1), f.magicCoeff d i := by
      conv_lhs => rw [hsum]
      rw [finsetSum_coeff]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcd : (magicBasis R d i).coeff d = 1 := by
        have hmon : (magicBasis R d i).Monic := monic_magicBasis d i
        have hdeg : (magicBasis R d i).natDegree = d := natDegree_magicBasis hid
        rw [← hmon.leadingCoeff, leadingCoeff, hdeg]
      rw [coeff_C_mul, hcd, mul_one]
    have hne_d : f.coeff d ≠ 0 := fun hd0 ↦ hf0 <| by
      rw [hsum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_le : f.magicCoeff d i ≤ ∑ j ∈ Finset.range (d + 1), f.magicCoeff d j := by
        rw [← Finset.add_sum_erase _ _ hi]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun j hj ↦ hf.2 j
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))))
      have hi0 : f.magicCoeff d i = 0 :=
        le_antisymm (hi_le.trans_eq (hcoeff_d.symm.trans hd0)) (hf.2 i hid)
      rw [hi0, map_zero, zero_mul]
    have hdeg_eq : f.natDegree = d := le_antisymm hf.1 (le_natDegree_of_ne_zero hne_d)
    rw [isMagicPositive_iff_of_natDegree_eq hdeg_eq, isMagicPositiveAt_def]
    exact hf

/-- Nonnegativity transfer from `IsMagicPositiveAt` to standard monomial coefficients. -/
theorem coeff_nonneg_of_isMagicPositiveAt {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {f : R[X]} {d : ℕ} (hf : f.IsMagicPositiveAt d) (k : ℕ) :
    0 ≤ f.coeff k := by
  rw [isMagicPositiveAt_def] at hf
  rw [← magicCoeff_sum_magicBasis hf.1, finsetSum_coeff]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [coeff_C_mul]
  exact mul_nonneg (hf.2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (coeff_magicBasis_nonneg d i k)

/-- Every magic-positive polynomial has nonnegative monomial coefficients. -/
theorem coeff_nonneg_of_isMagicPositive {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {f : R[X]} (hf : f.IsMagicPositive) (k : ℕ) :
    0 ≤ f.coeff k := by
  rw [isMagicPositive_def] at hf
  exact coeff_nonneg_of_isMagicPositiveAt hf k

/-- Numerator polynomial $A_{d, i}(X) \in \mathbb{R}[X]$ associated to `magicBasis ℝ d i`. -/
noncomputable def magicHStarBasis : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | d + 1, i => ∑ j ∈ Finset.range i, X * magicHStarBasis d j +
      ∑ j ∈ Finset.Ico i (d + 1), magicHStarBasis d j

@[simp] theorem magicHStarBasis_zero (i : ℕ) : magicHStarBasis 0 i = 1 := by rfl

/-- Triangular recurrence for `Polynomial.magicHStarBasis`. -/
theorem magicHStarBasis_succ (d i : ℕ) : magicHStarBasis (d + 1) i =
    ∑ j ∈ Finset.range i, X * magicHStarBasis d j +
      ∑ j ∈ Finset.Ico i (d + 1), magicHStarBasis d j := by rfl

/-- Every coefficient of `magicHStarBasis d i` is nonnegative. -/
theorem coeff_magicHStarBasis_nonneg (d i k : ℕ) : 0 ≤ (magicHStarBasis d i).coeff k := by
  induction d generalizing i k with
  | zero => rw [magicHStarBasis_zero, coeff_one]; split_ifs <;> norm_num
  | succ d ih =>
    rw [magicHStarBasis_succ, coeff_add, finsetSum_coeff, finsetSum_coeff]
    exact add_nonneg (Finset.sum_nonneg fun j _ ↦ coeff_X_mul_nonneg (ih j) k)
      (Finset.sum_nonneg fun j _ ↦ ih j k)

private lemma natDegree_magicHStarBasis_cases : ∀ {d : ℕ}, 1 ≤ d →
    (∀ i < d, (magicHStarBasis d i).natDegree = d - 1 ∧ magicHStarBasis d i ≠ 0) ∧
      ((magicHStarBasis d d).natDegree = d ∧ magicHStarBasis d d ≠ 0)
  | 1, _ => ⟨fun i hi ↦ by obtain rfl : i = 0 := by omega
                           simp [magicHStarBasis_succ], by simp [magicHStarBasis_succ]⟩
  | d + 2, _ => by
    obtain ⟨ih_lt, ih_eq⟩ := natDegree_magicHStarBasis_cases (d := d + 1) (by omega)
    have h0_lt : ∀ i < d + 2,
        (magicHStarBasis (d + 2) i).natDegree = d + 1 ∧ magicHStarBasis (d + 2) i ≠ 0 := by
      intro i hi; rw [magicHStarBasis_succ]
      set p1 : ℝ[X] := ∑ j ∈ Finset.range i, X * magicHStarBasis (d + 1) j
      set p2 : ℝ[X] := ∑ j ∈ Finset.Ico i (d + 2), magicHStarBasis (d + 1) j
      have hp1 : p1.natDegree ≤ d + 1 := natDegree_sum_le_of_forall_le _ _ fun j hj ↦ by
        have hjl : j < d + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
        rw [natDegree_mul X_ne_zero (ih_lt j hjl).2, natDegree_X, (ih_lt j hjl).1]; omega
      have hp2 : p2.natDegree ≤ d + 1 := natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).elim
          (fun h ↦ h ▸ ih_eq.1.le) fun hlt ↦ (ih_lt j hlt).1.le.trans (by omega)
      have htop : 0 < (magicHStarBasis (d + 1) (d + 1)).coeff (d + 1) := by
        simpa [leadingCoeff, ih_eq.1] using
          leadingCoeff_pos_of_coeff_nonneg ih_eq.2 (coeff_magicHStarBasis_nonneg (d + 1) _)
      have hpos : 0 < (p1 + p2).coeff (d + 1) := by
        rw [coeff_add]; refine add_pos_of_nonneg_of_pos
          (by rw [finsetSum_coeff]; exact Finset.sum_nonneg fun j _ ↦
                coeff_X_mul_nonneg (coeff_magicHStarBasis_nonneg (d + 1) j) (d + 1)) ?_
        dsimp only [p2]; rw [finsetSum_coeff]; exact lt_of_lt_of_le htop
          (Finset.single_le_sum (fun j _ ↦ coeff_magicHStarBasis_nonneg (d + 1) j (d + 1))
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      exact ⟨le_antisymm ((natDegree_add_le p1 p2).trans (max_le hp1 hp2))
        (le_natDegree_of_ne_zero hpos.ne'), fun h0 ↦ hpos.ne' (by rw [h0, coeff_zero])⟩
    refine ⟨h0_lt, ?_⟩; have h0 := h0_lt 0 (by omega)
    rw [show magicHStarBasis (d + 2) (d + 2) = X * magicHStarBasis (d + 2) 0 by
      simp [magicHStarBasis_succ, Finset.mul_sum]]
    exact ⟨by rw [natDegree_mul X_ne_zero h0.2, natDegree_X, h0.1]; omega,
      mul_ne_zero X_ne_zero h0.2⟩

/-- For $i \le d$, `magicHStarBasis d i` has natural degree at most $d$. -/
theorem natDegree_magicHStarBasis_le {d i : ℕ} (hi : i ≤ d) :
    (magicHStarBasis d i).natDegree ≤ d :=
  (Nat.eq_zero_or_pos d).elim (fun h ↦ by simp [h]) fun hd ↦
    let ⟨hlt, heq⟩ := natDegree_magicHStarBasis_cases hd
    (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ heq.1.le) fun h ↦ (hlt i h).1.le.trans (by omega)

private lemma coe_powerSeries_sum {α : Type*} (s : Finset α) (g : α → ℝ[X]) :
    ((∑ a ∈ s, g a : ℝ[X]) : PowerSeries ℝ) = ∑ a ∈ s, (g a : PowerSeries ℝ) := by
  ext k; simp

/-- Formal power-series identity for $(1 - X)^{d + 1} \sum_{q \ge 0} q^i (q + 1)^{d - i} X^q$. -/
theorem one_sub_X_pow_mul_magicBasis_series {d i : ℕ} (hi : i ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun q : ℕ ↦ (magicBasis ℝ d i).eval (q : ℝ)) =
      (magicHStarBasis d i : PowerSeries ℝ) := by
  induction d generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    ext q; rw [pow_one, sub_mul, one_mul, map_sub, magicHStarBasis_zero, coeff_coe, coeff_one]
    cases q <;> simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul]
  | succ d ih =>
    let S : ℕ → PowerSeries ℝ := fun j ↦
      PowerSeries.mk fun q : ℕ ↦ (magicBasis ℝ (d + 1) j).eval (q : ℝ)
    let B : ℕ → PowerSeries ℝ := fun j ↦ (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 2) * S j
    let P0 : ℝ[X] := ∑ j ∈ Finset.range (d + 1), magicHStarBasis d j
    have htel : ∀ m ≤ d + 1, B 0 - B m =
        ((∑ j ∈ Finset.range m, (1 - X) * magicHStarBasis d j : ℝ[X]) : PowerSeries ℝ) := by
      intro m hm; rw [← Finset.sum_range_sub' B m, coe_powerSeries_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
      have hS : S j - S (j + 1) = PowerSeries.mk fun q : ℕ ↦ (magicBasis ℝ d j).eval (q : ℝ) := by
        ext q; simp only [S, map_sub, PowerSeries.coeff_mk, eval_magicBasis]
        rw [show d + 1 - j = (d - j) + 1 by omega, show d + 1 - (j + 1) = d - j by omega,
          pow_succ, pow_succ]; ring
      rw [show B j - B (j + 1) = (1 - PowerSeries.X) *
          ((1 - PowerSeries.X) ^ (d + 1) * (S j - S (j + 1))) by dsimp [B]; rw [pow_succ']; ring,
        hS, ih hjd]; push_cast; simp
    have hlast : B (d + 1) = PowerSeries.X * B 0 := by
      dsimp only [B]; rw [show S (d + 1) = PowerSeries.X * S 0 by
        ext (_ | q) <;> simp [S, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul,
          zero_pow (by omega : d + 1 ≠ 0)]]; ring
    have hB0 : B 0 = (P0 : PowerSeries ℝ) := by
      have h1 : B 0 - PowerSeries.X * B 0 =
          (P0 : PowerSeries ℝ) - PowerSeries.X * (P0 : PowerSeries ℝ) := by
        rw [← hlast, htel (d + 1) le_rfl, ← Finset.mul_sum]; push_cast; simp [P0]; ring
      ext k; induction k with
      | zero => simpa [PowerSeries.coeff_zero_X_mul] using congrArg (PowerSeries.coeff 0) h1
      | succ k ih =>
        have := congrArg (PowerSeries.coeff (k + 1)) h1
        simp only [map_sub, PowerSeries.coeff_succ_X_mul, ih] at this; linarith
    change B i = (magicHStarBasis (d + 1) i : PowerSeries ℝ)
    rw [show B i = B 0 - (B 0 - B i) by ring, htel i hi, hB0]
    ext k; simp only [P0, map_sub, coeff_coe, magicHStarBasis_succ, coeff_add, coeff_sub,
      finsetSum_coeff, (Finset.sum_range_add_sum_Ico (fun j ↦ (magicHStarBasis d j).coeff k)
        hi).symm, sub_mul, one_mul, Finset.sum_sub_distrib]; ring

private lemma brandenInterlaces_iff_X_mul_of_nonpos {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) :
    f.BrandenInterlaces g ↔ g.BrandenInterlaces (X * f) := by
  have hXf := isPosLeadRealRooted_mul isPosLeadRealRooted_X hf.1
  rw [show f.BrandenInterlaces g ↔ f.HasInterlacingRoots g from
      ⟨fun h ↦ h.hasInterlacingRoots hf.ne_zero hg.ne_zero,
       brandenInterlaces_of_hasInterlacingRoots hf.1 hg.1⟩,
    show g.BrandenInterlaces (X * f) ↔ g.HasInterlacingRoots (X * f) from
      ⟨fun h ↦ h.hasInterlacingRoots hg.ne_zero hXf.ne_zero,
       brandenInterlaces_of_hasInterlacingRoots hg.1 hXf⟩,
    hasInterlacingRoots_iff_count_ge, hasInterlacingRoots_iff_count_ge,
    roots_mul (mul_ne_zero X_ne_zero hf.ne_zero), roots_X]
  have hnil : ∀ {p : ℝ[X]}, p.IsNonposRealRooted → ∀ {t : ℝ}, ¬ t ≤ 0 →
      (p.roots.filter fun x ↦ t ≤ x) = 0 := fun hp _ ht0 ↦
    Multiset.filter_eq_nil.mpr fun r hr ↦ by linarith [hp.root_le_zero hr]
  refine ⟨fun ⟨hc, ht⟩ ↦ ⟨by simp at hc ⊢; omega, fun t ↦ ?_⟩,
    fun ⟨hc, ht⟩ ↦ ⟨by simp at hc ⊢; omega, fun t ↦ ?_⟩⟩ <;> by_cases ht0 : t ≤ 0
  · have := ht t; simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
      ht0, ↓reduceIte, Multiset.card_singleton]; omega
  · simp [hnil hf ht0, hnil hg ht0, ht0]
  · have := ht t; simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
      ht0, ↓reduceIte, Multiset.card_singleton] at this; omega
  · simp [hnil hf ht0, hnil hg ht0]

private lemma brandenInterlaces_add_left {f₁ f₂ g : ℝ[X]}
    (hf₁ : f₁.IsPosLeadRealRooted) (hf₂ : f₂.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hf₁₂ : f₁.BrandenInterlaces f₂) (hf₁g : f₁.BrandenInterlaces g)
    (hf₂g : f₂.BrandenInterlaces g) :
    (f₁ + f₂).IsPosLeadRealRooted ∧ (f₁ + f₂).BrandenInterlaces g := by
  refine ⟨by simpa using (brandenInterlaces_linearCombination_of_nonneg hf₁ hf₂ hf₁₂
      zero_le_one zero_le_one (by norm_num)).1, ?_⟩
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf₁ hf₂ with
    ⟨d₁, q₁, r₁, hd₁, hq₁, hr₁, hcop₁, rfl, rfl⟩
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hg hd₁ with
    ⟨d, g₀, d₂, hd, hg₀, hd₂, hcop₂, rfl, rfl⟩
  set f₁₀ : ℝ[X] := d₂ * q₁; set f₂₀ : ℝ[X] := d₂ * r₁
  have hf₁₀ := isPosLeadRealRooted_mul hd₂ hq₁; have hf₂₀ := isPosLeadRealRooted_mul hd₂ hr₁
  rw [mul_assoc d d₂ q₁, mul_assoc d d₂ r₁] at hf₁₂ ⊢
  rw [mul_assoc d d₂ q₁] at hf₁g; rw [mul_assoc d d₂ r₁] at hf₂g
  have cancel : ∀ {a b : ℝ[X]}, (d * a).BrandenInterlaces (d * b) → a.BrandenInterlaces b :=
    fun h ↦ (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp h
  have h₁₂ : f₁₀.BrandenInterlaces f₂₀ := cancel hf₁₂
  have h₁g : f₁₀.BrandenInterlaces g₀ := cancel hf₁g
  have h₂g : f₂₀.BrandenInterlaces g₀ := cancel hf₂g
  rw [← mul_add, brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd]
  have hF₀ : (f₁₀ + f₂₀).IsPosLeadRealRooted := by
    simpa using (brandenInterlaces_linearCombination_of_nonneg hf₁₀ hf₂₀ h₁₂
      zero_le_one zero_le_one (by norm_num)).1
  have hsign : ∀ (k : ℕ) (hk : k < g₀.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * (f₁₀ + f₂₀).eval g₀.sortedRootsDesc[k] := fun k hk ↦ by
    set x := g₀.sortedRootsDesc[k]
    have hgx : g₀.eval x = 0 :=
      (mem_roots hg₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hs₁ := eval_sortedRootsDesc_sign_nonneg_of_brandenInterlaces hf₁₀ hg₀ h₁g hk
    have hs₂ := eval_sortedRootsDesc_sign_nonneg_of_brandenInterlaces hf₂₀ hg₀ h₂g hk
    rw [eval_add, mul_add]; refine lt_of_le_of_ne (add_nonneg hs₁ hs₂) fun h0 ↦ ?_
    have hn1 := pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)
    have hf₁x := (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ k * f₁₀.eval x = 0)).resolve_left hn1
    have hf₂x := (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ k * f₂₀.eval x = 0)).resolve_left hn1
    rcases hcop₂ with ⟨u₂, v₂, huv₂⟩; rcases hcop₁ with ⟨u₁, v₁, huv₁⟩
    have hd₂x : d₂.eval x ≠ 0 := fun hd0 ↦ by
      have := congrArg (eval x) huv₂; simp [hgx, hd0] at this
    have hqx := (mul_eq_zero.mp (by simpa [f₁₀] using hf₁x)).resolve_left hd₂x
    have hrx := (mul_eq_zero.mp (by simpa [f₂₀] using hf₂x)).resolve_left hd₂x
    have := congrArg (eval x) huv₁; simp [hqx, hrx] at this
  have hg₀_nd : g₀.roots.Nodup := by
    by_contra hnd; rw [← nodup_sortedRootsDesc_iff, List.Nodup, List.pairwise_iff_getElem] at hnd
    push Not at hnd; rcases hnd with ⟨i, j, hi, hj, _, heq_ij⟩
    have hi1 : i + 1 < g₀.sortedRootsDesc.length := by omega
    have heq := le_antisymm (heq_ij ▸ sortedRootsDesc_antitone hi1 hj (by omega))
      (sortedRootsDesc_antitone hi hi1 (by omega))
    have hs_i := hsign i hi; have hs_i1 := hsign (i + 1) hi1
    rw [← heq, pow_succ] at hs_i1; linarith
  have hdeg : (f₁₀ + f₂₀).natDegree = f₂₀.natDegree :=
    (h₁₂.natDegree_eq_or_succ hf₁₀.ne_zero hf₂₀.ne_zero).elim (fun heq ↦ by
      have hcp : 0 < (f₁₀ + f₂₀).coeff f₂₀.natDegree := by
        rw [coeff_add, show f₁₀.coeff f₂₀.natDegree = f₁₀.leadingCoeff by rw [leadingCoeff, heq]]
        exact add_pos hf₁₀.leadingCoeff_pos hf₂₀.leadingCoeff_pos
      exact le_antisymm ((natDegree_add_le _ _).trans (max_le heq.ge le_rfl))
        (le_natDegree_of_ne_zero hcp.ne'))
      fun hsucc ↦ natDegree_add_eq_right_of_natDegree_lt (by omega)
  exact (brandenInterlaces_of_eval_sortedRootsDesc_sign hg₀ hg₀_nd hF₀.leadingCoeff_pos
    (by rw [hdeg]; exact h₂g.natDegree_eq_or_succ hf₂₀.ne_zero hg₀.ne_zero) hsign).2

private lemma sum_range_interlacing_pos {h : ℕ → ℝ[X]} {μ : ℕ → ℝ} (n : ℕ)
    (hh : ∀ i ≤ n, (h i).IsNonposRealRooted ∧ ∀ k, 0 ≤ (h i).coeff k)
    (hint : ∀ i k, i < k → k ≤ n → (h i).BrandenInterlaces (h k))
    (hμ : ∀ i ≤ n, 0 ≤ μ i) (hex : ∃ i ≤ n, 0 < μ i) :
    (∑ i ∈ Finset.range (n + 1), C (μ i) * h i).IsNonposRealRooted ∧
      ∀ g : ℝ[X], g.IsPosLeadRealRooted → (∀ i ≤ n, (h i).BrandenInterlaces g) →
        (∑ i ∈ Finset.range (n + 1), C (μ i) * h i).BrandenInterlaces g := by
  have hsum_nn : ∀ m ≤ n, ∀ k, 0 ≤ (∑ i ∈ Finset.range (m + 1), C (μ i) * h i).coeff k :=
    fun m hm k ↦ by
      rw [finsetSum_coeff]; refine Finset.sum_nonneg fun i hi ↦ ?_
      have hid := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm
      rw [coeff_C_mul]; exact mul_nonneg (hμ i hid) ((hh i hid).2 k)
  induction n with
  | zero =>
    rcases hex with ⟨i, hi, hpos⟩; obtain rfl : i = 0 := by omega
    rw [Finset.range_one, Finset.sum_singleton]
    exact ⟨isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hpos) (hh 0 le_rfl).1,
      fun _ _ hall ↦ (hall 0 le_rfl).mul_C_left hpos⟩
  | succ n ih =>
    have hnn_all := hsum_nn (n + 1) le_rfl
    rw [Finset.sum_range_succ]; set S := ∑ i ∈ Finset.range (n + 1), C (μ i) * h i
    rcases eq_or_lt_of_le (hμ (n + 1) le_rfl) with h0 | hpos
    · rcases hex with ⟨i₀, hi₀, hp₀⟩
      have hex' : ∃ i ≤ n, 0 < μ i := ⟨i₀, Nat.le_of_lt_succ
        ((lt_or_eq_of_le hi₀).resolve_right fun heq ↦ by linarith [heq ▸ hp₀]), hp₀⟩
      obtain ⟨hr, hg⟩ := ih (fun i hi ↦ hh i (by omega))
        (fun i k hik hkn ↦ hint i k hik (by omega)) (fun i hi ↦ hμ i (by omega)) hex'
        fun m hm ↦ hsum_nn m (by omega)
      rw [← h0, C_0, zero_mul, add_zero]
      exact ⟨hr, fun g hgr hall ↦ hg g hgr fun i hi ↦ hall i (by omega)⟩
    · set T := C (μ (n + 1)) * h (n + 1)
      have hTr := isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hpos) (hh _ le_rfl).1
      by_cases hex' : ∃ i ≤ n, 0 < μ i
      · obtain ⟨hSr, hSg⟩ := ih (fun i hi ↦ hh i (by omega))
          (fun i k hik hkn ↦ hint i k hik (by omega)) (fun i hi ↦ hμ i (by omega)) hex'
          fun m hm ↦ hsum_nn m (by omega)
        have hST : S.BrandenInterlaces T :=
          (hSg _ (hh _ le_rfl).1.1 fun i hi ↦ hint i (n + 1) (by omega) le_rfl).mul_C_right hpos
        exact ⟨(brandenInterlaces_add_left hSr.1 hTr.1 hTr.1 hST hST
            (brandenInterlaces_self hTr.1)).1.isNonposRealRooted_of_coeff_nonneg
              (fun k ↦ by simpa [Finset.sum_range_succ, S, T] using hnn_all k),
          fun g hg hall ↦ (brandenInterlaces_add_left hSr.1 hTr.1 hg hST
            (hSg g hg fun i hi ↦ hall i (by omega)) ((hall (n + 1) le_rfl).mul_C_left hpos)).2⟩
      · have hS0 : S = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hid := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have h0i := le_antisymm (le_of_not_gt fun hp ↦ hex' ⟨i, hid, hp⟩) (hμ i (by omega))
          rw [h0i, C_0, zero_mul]
        rw [hS0, zero_add]; exact ⟨hTr, fun _ _ hall ↦ (hall (n + 1) le_rfl).mul_C_left hpos⟩

private lemma magicHStarBasis_interlacing_core : ∀ {d : ℕ}, 1 ≤ d →
    (∀ i ≤ d, (magicHStarBasis d i).IsNonposRealRooted) ∧
      (∀ i k : ℕ, i < k → k ≤ d → (magicHStarBasis d i).BrandenInterlaces (magicHStarBasis d k))
  | 1, _ => by
    refine ⟨fun i hi ↦ ?_, fun i k hik hkd ↦ ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · rw [show magicHStarBasis 1 0 = 1 by simp [magicHStarBasis_succ]]
        exact isNonposRealRooted_C_of_pos zero_lt_one
      · rw [show magicHStarBasis 1 1 = X by simp [magicHStarBasis_succ]]
        exact isPosLeadRealRooted_X.isNonposRealRooted_of_coeff_nonneg
          fun k ↦ by rw [coeff_X]; split_ifs <;> norm_num
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ k = 1 := ⟨by omega, by omega⟩
      rw [show magicHStarBasis 1 0 = 1 by simp [magicHStarBasis_succ],
        show magicHStarBasis 1 1 = X by simp [magicHStarBasis_succ]]
      exact BrandenInterlaces.of_natDegree_zero_one isPosLeadRealRooted_one
        isPosLeadRealRooted_X natDegree_one natDegree_X
  | d + 2, _ => by
    obtain ⟨ih_root, ih_int⟩ := magicHStarBasis_interlacing_core (d := d + 1) (by omega)
    obtain ⟨hdeg_lt_next, hdeg_eq_next⟩ := natDegree_magicHStarBasis_cases (d := d + 2) (by omega)
    let seq : ℕ → ℝ[X] := fun u ↦
      if u < d + 2 then magicHStarBasis (d + 1) u else X * magicHStarBasis (d + 1) (u - (d + 2))
    have hseq_lt : ∀ {u}, u < d + 2 → seq u = magicHStarBasis (d + 1) u := fun _ ↦ by
      dsimp only [seq]; split_ifs; rfl
    have hseq_ge : ∀ {u}, ¬ u < d + 2 → seq u = X * magicHStarBasis (d + 1) (u - (d + 2)) :=
      fun _ ↦ by dsimp only [seq]; split_ifs; rfl
    have hseq_r : ∀ u < 2 * (d + 2), (seq u).IsNonposRealRooted := fun u _ ↦ by
      dsimp only [seq]; split_ifs
      · exact ih_root u (by omega)
      · exact isNonposRealRooted_X_mul (ih_root (u - (d + 2)) (by omega))
    have hseq_nn : ∀ u r, 0 ≤ (seq u).coeff r := fun u r ↦ by
      dsimp only [seq]; split_ifs
      · exact coeff_magicHStarBasis_nonneg (d + 1) u r
      · exact coeff_X_mul_nonneg (coeff_magicHStarBasis_nonneg (d + 1) (u - (d + 2))) r
    have hseq_int : ∀ u v : ℕ, u < v → v < u + d + 2 → v < 2 * (d + 2) →
        (seq u).BrandenInterlaces (seq v) := fun u v huv _ _ ↦ by
      by_cases hv : v < d + 2
      · rw [hseq_lt (lt_trans huv hv), hseq_lt hv]; exact ih_int u v huv (by omega)
      · by_cases hu : u < d + 2
        · rw [hseq_lt hu, hseq_ge hv]
          rcases eq_or_lt_of_le (show v - (d + 2) ≤ u by omega) with heq | hlt
          · rw [heq]; exact (brandenInterlaces_iff_X_mul_of_nonpos (ih_root u (by omega))
              (ih_root u (by omega))).mp (brandenInterlaces_self (ih_root u (by omega)).1)
          · exact (brandenInterlaces_iff_X_mul_of_nonpos (ih_root _ (by omega))
              (ih_root u (by omega))).mp (ih_int _ u hlt (by omega))
        · rw [hseq_ge hu, hseq_ge hv]
          exact (ih_int (u - (d + 2)) (v - (d + 2)) (by omega) (by omega)).mul_common_left
            isPosLeadRealRooted_X
    have hblk : ∀ a b : ℕ, a < b → b ≤ a + d + 2 → b ≤ 2 * (d + 2) →
        (∑ u ∈ Finset.Ico a b, seq u).IsNonposRealRooted ∧
        ∀ g : ℝ[X], g.IsPosLeadRealRooted → (∀ u ∈ Finset.Ico a b, (seq u).BrandenInterlaces g) →
          (∑ u ∈ Finset.Ico a b, seq u).BrandenInterlaces g := fun a b hab hba hb2 ↦ by
      obtain ⟨m, hm⟩ : ∃ m, b - a = m + 1 := ⟨b - a - 1, by omega⟩
      rw [show ∑ u ∈ Finset.Ico a b, seq u =
          ∑ t ∈ Finset.range (m + 1), C (1 : ℝ) * seq (a + t) by
        rw [Finset.sum_Ico_eq_sum_range, hm]; simp]
      obtain ⟨hr, hg⟩ := sum_range_interlacing_pos (h := fun t ↦ seq (a + t)) (μ := fun _ ↦ 1) m
        (fun t ht ↦ ⟨hseq_r _ (by omega), hseq_nn _⟩)
        (fun s t hst htm ↦ hseq_int (a + s) (a + t) (by omega) (by omega) (by omega))
        (fun _ _ ↦ zero_le_one) ⟨0, Nat.zero_le m, zero_lt_one⟩
      exact ⟨hr, fun g hgr hall ↦ hg g hgr fun t ht ↦
        hall (a + t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩
    have hpair : ∀ i k : ℕ, i < k → k ≤ d + 2 →
        (magicHStarBasis (d + 2) i).IsNonposRealRooted ∧
        (magicHStarBasis (d + 2) k).IsNonposRealRooted ∧
        (magicHStarBasis (d + 2) i).BrandenInterlaces (magicHStarBasis (d + 2) k) := by
      intro i k hik hkd
      set p := ∑ u ∈ Finset.Ico i k, seq u; set q := ∑ u ∈ Finset.Ico k (i + d + 2), seq u
      have hdecomp : magicHStarBasis (d + 2) i = q + p ∧
          magicHStarBasis (d + 2) k = q + X * p := by
        have hq_eq : q = ∑ j ∈ Finset.Ico k (d + 2), magicHStarBasis (d + 1) j +
            ∑ j ∈ Finset.range i, X * magicHStarBasis (d + 1) j := by
          dsimp only [q]; rw [← Finset.sum_Ico_consecutive _ hkd (by omega : d + 2 ≤ i + d + 2)]
          refine congrArg₂ _ (Finset.sum_congr rfl fun j hj ↦ hseq_lt (Finset.mem_Ico.mp hj).2) ?_
          rw [Finset.sum_Ico_eq_sum_range, show i + d + 2 - (d + 2) = i by omega]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [hseq_ge (by omega), show d + 2 + j - (d + 2) = j by omega]
        have hp_eq : p = ∑ j ∈ Finset.Ico i k, magicHStarBasis (d + 1) j :=
          Finset.sum_congr rfl fun j hj ↦ hseq_lt (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hkd)
        rw [hq_eq, hp_eq, magicHStarBasis_succ, magicHStarBasis_succ, Finset.mul_sum,
          (Finset.sum_Ico_consecutive _ hik.le hkd).symm,
          (Finset.sum_range_add_sum_Ico _ hik.le).symm]; exact ⟨by ring, by ring⟩
      obtain ⟨hp_r, hp_int⟩ : p.IsNonposRealRooted ∧ ∀ g : ℝ[X], g.IsPosLeadRealRooted →
          (∀ u ∈ Finset.Ico i k, (seq u).BrandenInterlaces g) → p.BrandenInterlaces g :=
        hblk i k hik (by omega) (by omega)
      by_cases hki : k = i + d + 2
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ k = d + 2 := ⟨by omega, by omega⟩
        rw [hdecomp.1, hdecomp.2, show q = 0 by simp [q], zero_add, zero_add]
        exact ⟨hp_r, isNonposRealRooted_X_mul hp_r,
          (brandenInterlaces_iff_X_mul_of_nonpos hp_r hp_r).mp (brandenInterlaces_self hp_r.1)⟩
      · obtain ⟨hq_r, hq_int⟩ : q.IsNonposRealRooted ∧ ∀ g : ℝ[X], g.IsPosLeadRealRooted →
            (∀ u ∈ Finset.Ico k (i + d + 2), (seq u).BrandenInterlaces g) →
              q.BrandenInterlaces g := hblk k (i + d + 2) (by omega) (by omega) (by omega)
        have hpq : p.BrandenInterlaces q := (brandenInterlaces_iff_X_mul_of_nonpos hp_r hq_r).mpr
          (hq_int (X * p) (isPosLeadRealRooted_mul isPosLeadRealRooted_X hp_r.1) fun v hv ↦ by
            rcases Finset.mem_Ico.mp hv with ⟨hkv, hvi⟩; have hvr := hseq_r v (by omega)
            refine (brandenInterlaces_iff_X_mul_of_nonpos hp_r hvr).mp (hp_int (seq v) hvr.1 ?_)
            intro u hu; rcases Finset.mem_Ico.mp hu with ⟨hiu, huk⟩
            exact hseq_int u v (by omega) (by omega) (by omega))
        have hAi_deg := hdeg_lt_next i (by omega)
        have hAk_deg : ((magicHStarBasis (d + 2) k).natDegree = d + 1 ∨
            (magicHStarBasis (d + 2) k).natDegree = d + 2) ∧ magicHStarBasis (d + 2) k ≠ 0 := by
          rcases eq_or_lt_of_le hkd with rfl | hlt
          · exact ⟨Or.inr hdeg_eq_next.1, hdeg_eq_next.2⟩
          · exact ⟨Or.inl (hdeg_lt_next k hlt).1, (hdeg_lt_next k hlt).2⟩
        have hqp_deg : d + 1 ≤ max q.natDegree p.natDegree := by
          have := natDegree_add_le q p; rw [← hdecomp.1, hAi_deg.1] at this; omega
        have hlw := brandenInterlaces_of_liuWang (a := C 1) (b := X) (c := C 1) (d := C 1)
          hq_r.leadingCoeff_pos hp_r.leadingCoeff_pos
          (leadingCoeff_pos_of_coeff_nonneg hAk_deg.2 (coeff_magicHStarBasis_nonneg (d + 2) k))
          (leadingCoeff_pos_of_coeff_nonneg hAi_deg.2 (coeff_magicHStarBasis_nonneg (d + 2) i))
          (by rw [hdecomp.2]; simp) (by rw [hdecomp.1]; simp)
          (by rcases hAk_deg.1 with hd | hd <;> [exact Or.inl (by rw [hd, hAi_deg.1]; omega);
            exact Or.inr (by rw [hd, hAi_deg.1]; omega)])
          hq_r.splits hp_r.splits hpq
          (fun r hr ↦ by
            have hr0 : r ≤ 0 := le_of_not_gt fun hpos ↦ by
              linarith [eval_pos_of_coeff_nonneg hAi_deg.2
                (coeff_magicHStarBasis_nonneg (d + 2) i) hpos]
            simp; linarith)
          (Or.inl ⟨1, zero_lt_one, rfl, by
            rw [hAi_deg.1]; rcases hpq.natDegree_eq_or_succ hp_r.ne_zero hq_r.ne_zero <;> omega⟩)
        exact ⟨hlw.1.isNonposRealRooted_of_coeff_nonneg (coeff_magicHStarBasis_nonneg (d + 2) i),
          hlw.2.1.isNonposRealRooted_of_coeff_nonneg (coeff_magicHStarBasis_nonneg (d + 2) k),
          hlw.2.2⟩
    refine ⟨fun i hi ↦ ?_, fun i k hik hkd ↦ (hpair i k hik hkd).2.2⟩
    exact (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ (hpair 0 (d + 2) (by omega) le_rfl).2.1)
      fun hlt ↦ (hpair i (d + 2) hlt le_rfl).1

/-- For $0 \le i \le d$, `magicHStarBasis d i` is nonpositive real-rooted. -/
theorem isNonposRealRooted_magicHStarBasis {d i : ℕ} (hi : i ≤ d) :
    (magicHStarBasis d i).IsNonposRealRooted :=
  (Nat.eq_zero_or_pos d).elim (fun h ↦ h ▸ magicHStarBasis_zero i ▸
    isNonposRealRooted_C_of_pos zero_lt_one) fun hd ↦ (magicHStarBasis_interlacing_core hd).1 i hi

/-- For $0 \le i < k \le d$, `magicHStarBasis d i` interlaces `magicHStarBasis d k`. -/
theorem brandenInterlaces_magicHStarBasis {d i k : ℕ} (hik : i < k) (hkd : k ≤ d) :
    (magicHStarBasis d i).BrandenInterlaces (magicHStarBasis d k) :=
  (magicHStarBasis_interlacing_core (by omega : 1 ≤ d)).2 i k hik hkd

private lemma isNonposRealRooted_sum_magicHStarBasis {d : ℕ} {μ : ℕ → ℝ}
    (hμ : ∀ i ≤ d, 0 ≤ μ i) (hex : ∃ i ≤ d, 0 < μ i) :
    (∑ i ∈ Finset.range (d + 1), C (μ i) * magicHStarBasis d i).IsNonposRealRooted :=
  (sum_range_interlacing_pos d
    (fun i hi ↦ ⟨isNonposRealRooted_magicHStarBasis hi, coeff_magicHStarBasis_nonneg d i⟩)
    (fun _ _ hik hkd ↦ brandenInterlaces_magicHStarBasis hik hkd) hμ hex).1

end Polynomial

namespace LatticePolytope

open Polynomial
open PaperLib.LatticePolytope (ehrhartPoly ehrhartPoly_def natDegree_ehrhartPoly_le
  eval_ehrhartPoly ehrhartPoly_unique)

/-- Uniqueness of `ehrhartPoly P` from agreement on positive integers $q \ge 1$. -/
theorem ehrhartPoly_eq_of_eval_pos {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hP : HasEhrhartRationalSeries P)
    (heval : ∀ q : ℕ, 1 ≤ q → (ehrCount P q : ℝ) = p.eval (q : ℝ)) : ehrhartPoly P = p :=
  eq_of_eval_pos_nat fun q hq ↦ (eval_ehrhartPoly hP q).trans (heval q hq)

/-- Rationality witness and uniqueness of `ehrhartPoly P` from agreement on all
$q \in \mathbb{N}$. -/
theorem ehrhartPoly_eq_of_eval {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ affineDim P)
    (heval : ∀ q : ℕ, (ehrCount P q : ℝ) = p.eval (q : ℝ)) : ehrhartPoly P = p := by
  have hrat : HasEhrhartRationalSeries P :=
    hasEhrhartRationalSeries_iff_exists_poly.mpr ⟨p, hdeg, heval⟩
  exact (ehrhartPoly_unique hrat fun q ↦ (heval q).symm).symm

/-- Unimodular affine equivalences preserve `PaperLib.LatticePolytope.ehrhartPoly`. -/
theorem ehrhartPoly_image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    ehrhartPoly (f '' P) = ehrhartPoly P := by
  have hdim : affineDim (f '' P) = affineDim P := affineDim_image_affineEquiv f P
  have hser : ehrhartSeries (f '' P) = ehrhartSeries P := by
    ext q
    rw [coeff_ehrhartSeries, coeff_ehrhartSeries, ehrCount_image_affineEquiv hf P q]
  have hhstar : hStarPoly (f '' P) = hStarPoly P := by
    rw [hStarPoly_def, hStarPoly_def, hdim, hStarPolyAt_def, hStarPolyAt_def, hser]
  rw [ehrhartPoly_def, ehrhartPoly_def, hdim, hhstar]

/-- Ehrhart positivity: rational Ehrhart series and nonnegative monomial coefficients. -/
def IsEhrhartPositive {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  HasEhrhartRationalSeries P ∧ ∀ k, 0 ≤ (ehrhartPoly P).coeff k

/-- Definitional characterization of `LatticePolytope.IsEhrhartPositive`. -/
theorem isEhrhartPositive_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsEhrhartPositive P = (HasEhrhartRationalSeries P ∧ ∀ k, 0 ≤ (ehrhartPoly P).coeff k) := by
  rfl

@[simp, grind =] lemma isEhrhartPositive_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsEhrhartPositive P ↔ HasEhrhartRationalSeries P ∧ ∀ k, 0 ≤ (ehrhartPoly P).coeff k := by rfl

/-- Unimodular affine equivalences preserve `LatticePolytope.IsEhrhartPositive`. -/
theorem IsEhrhartPositive.image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : IsEhrhartPositive P) :
    IsEhrhartPositive (f '' P) :=
  isEhrhartPositive_iff.mpr ⟨hP.1.image_affineEquiv hf,
    fun k ↦ (ehrhartPoly_image_affineEquiv hf P).symm ▸ hP.2 k⟩

/-- Magic positivity of `ehrhartPoly P` at degree `affineDim P` implies
`LatticePolytope.IsMagicPositive P`. -/
theorem isMagicPositive_of_ehrhartPoly_isMagicPositiveAt {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (hm : (ehrhartPoly P).IsMagicPositiveAt (affineDim P)) :
    IsMagicPositive P :=
  (isMagicPositive_iff_of_ehrPoly (eval_ehrhartPoly hP)).mpr hm.isMagicPositive

/-- Equivalence between `LatticePolytope.IsMagicPositive P` and `(ehrhartPoly P).IsMagicPositiveAt
(affineDim P)` when `ehrhartPoly P` has full degree `affineDim P`. -/
theorem isMagicPositive_iff_ehrhartPoly_isMagicPositiveAt {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (hdeg : (ehrhartPoly P).natDegree = affineDim P) :
    IsMagicPositive P ↔ (ehrhartPoly P).IsMagicPositiveAt (affineDim P) := by
  rw [isMagicPositive_iff_of_ehrPoly (eval_ehrhartPoly hP),
    Polynomial.isMagicPositive_iff_of_natDegree_eq hdeg]

/-- Magic-transform characterization of `LatticePolytope.IsMagicPositive P` when `ehrhartPoly P`
has full degree `affineDim P`. -/
theorem isMagicPositive_iff_magicTransform_of_natDegree_eq {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (hdeg : (ehrhartPoly P).natDegree = affineDim P) :
    IsMagicPositive P ↔
      ∀ i ≤ affineDim P, 0 ≤ (magicTransform (affineDim P) (ehrhartPoly P)).coeff i := by
  rw [isMagicPositive_iff_ehrhartPoly_isMagicPositiveAt hP hdeg,
    isMagicPositiveAt_iff_magicTransform (natDegree_ehrhartPoly_le P)]

/-- Every magic-positive subset with a rational Ehrhart series is Ehrhart positive. -/
theorem IsMagicPositive.isEhrhartPositive {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (hm : IsMagicPositive P) :
    IsEhrhartPositive P := by
  have hp := (isMagicPositive_iff_of_ehrPoly (eval_ehrhartPoly hP)).mp hm
  exact isEhrhartPositive_iff.mpr ⟨hP, coeff_nonneg_of_isMagicPositive hp⟩

/-- Unimodular affine equivalences preserve `LatticePolytope.IsMagicPositive`. -/
theorem IsMagicPositive.image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : IsMagicPositive P) :
    IsMagicPositive (f '' P) := by
  rw [isMagicPositive_def] at hP ⊢
  rcases hP with ⟨p, hp, hmag⟩
  exact ⟨p, fun q ↦ (hp q).trans (congrArg (Nat.cast (R := ℝ))
    (ehrCount_image_affineEquiv hf P q).symm), hmag⟩

/-- Expansion of `hStarPoly P` in `magicHStarBasis` when `HasEhrhartRationalSeries P` holds. -/
theorem hStarPoly_eq_sum_magicHStarBasis {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) :
    hStarPoly P = ∑ i ∈ Finset.range (affineDim P + 1),
      C ((magicTransform (affineDim P) (ehrhartPoly P)).coeff i) *
        magicHStarBasis (affineDim P) i := by
  let d := affineDim P
  let μ : ℕ → ℝ := fun i ↦ (magicTransform d (ehrhartPoly P)).coeff i
  have hdeg := natDegree_ehrhartPoly_le P
  have hehr_exp : ehrhartPoly P =
      ∑ i ∈ Finset.range (d + 1), C (μ i) * magicBasis ℝ d i := by
    conv_lhs => rw [← magicCoeff_sum_magicBasis hdeg]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← coeff_magicTransform_eq_magicCoeff hdeg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have hehr_ser : ehrhartSeries P = ∑ i ∈ Finset.range (d + 1), PowerSeries.C (μ i) *
      PowerSeries.mk (fun q : ℕ ↦ (magicBasis ℝ d i).eval (q : ℝ)) := by
    ext q
    rw [coeff_ehrhartSeries, ← eval_ehrhartPoly hP q, hehr_exp, eval_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  refine hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries (d := d) rfl
    (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le _ _).trans
      (natDegree_magicHStarBasis_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) ?_
  rw [hehr_ser, Finset.mul_sum, coe_powerSeries_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_left_comm, one_sub_X_pow_mul_magicBasis_series hid]
  ext k
  simp [d, μ]

/-- Brändén's real-rootedness theorem in degree-`affineDim` magic-coordinate form: if `P` is
nonempty, has a rational Ehrhart series, and `(ehrhartPoly P).IsMagicPositiveAt (affineDim P)`,
then `hStarPoly P` is nonpositive real-rooted. -/
theorem isNonposRealRooted_hStarPoly_of_isMagicPositiveAt {ι : Type*} {P : Set (ι → ℝ)}
    (hP : P.Nonempty) (hrat : HasEhrhartRationalSeries P)
    (hm : (ehrhartPoly P).IsMagicPositiveAt (affineDim P)) :
    (hStarPoly P).IsNonposRealRooted := by
  have heval0 : (hStarPoly P).eval 0 = 1 :=
    hStarPoly_def P ▸ eval_zero_hStarPolyAt (affineDim P) hP
  have hsum := hStarPoly_eq_sum_magicHStarBasis hrat
  have hμ := (isMagicPositiveAt_iff_magicTransform (natDegree_ehrhartPoly_le P)).mp hm
  have hex : ∃ i ≤ affineDim P, 0 < (magicTransform (affineDim P) (ehrhartPoly P)).coeff i := by
    by_contra hall; push Not at hall
    have hzero : hStarPoly P = 0 := by
      rw [hsum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hid := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [le_antisymm (hall i hid) (hμ i hid), C_0, zero_mul]
    rw [hzero, eval_zero] at heval0; exact zero_ne_one heval0
  rw [hsum]; exact isNonposRealRooted_sum_magicHStarBasis hμ hex

/-- Brändén's real-rootedness theorem: if `P` is nonempty, has a rational Ehrhart series with
`(ehrhartPoly P).natDegree = affineDim P`, and is magic positive, then `hStarPoly P` is nonpositive
real-rooted. -/
theorem IsMagicPositive.isNonposRealRooted_hStarPoly {ι : Type*} {P : Set (ι → ℝ)}
    (hP : P.Nonempty) (hrat : HasEhrhartRationalSeries P)
    (hdeg : (ehrhartPoly P).natDegree = affineDim P) (hm : IsMagicPositive P) :
    (hStarPoly P).IsNonposRealRooted :=
  isNonposRealRooted_hStarPoly_of_isMagicPositiveAt hP hrat
    ((isMagicPositive_iff_ehrhartPoly_isMagicPositiveAt hrat hdeg).mp hm)

private lemma mem_latticeSet_iff_div {ι : Type*} {P : Set (ι → ℝ)} {q : ℕ} (hq : 0 < q)
    (z : ι → ℤ) : z ∈ latticeSet P q ↔ (fun i ↦ (z i : ℝ) / (q : ℝ)) ∈ P := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [mem_latticeSet, Set.mem_smul_set]; refine ⟨fun ⟨x, hx, hqx⟩ ↦ ?_, fun hz ↦ ?_⟩
  · convert hx using 1; ext i; rw [div_eq_iff hq0]; simpa [mul_comm] using (congrFun hqx i).symm
  · exact ⟨_, hz, funext fun i ↦ by simp [mul_div_cancel₀ _ hq0]⟩

/-- The unit square $[0, 1]^2 \subseteq \mathbb{R}^{\mathrm{Fin}\,2}$. -/
def unitSquare : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional unfolding of `LatticePolytope.unitSquare`. -/
theorem unitSquare_def : unitSquare = {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by rfl

/-- Membership characterization of `LatticePolytope.unitSquare`. -/
@[simp, grind =] lemma mem_unitSquare {x : Fin 2 → ℝ} :
    x ∈ unitSquare ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by rfl

private lemma affineDim_unitSquare : affineDim unitSquare = 2 := by
  refine (affineDim_eq_card_of_nonempty_interior (P := unitSquare) ⟨fun _ ↦ 1 / 2,
    mem_interior.mpr ⟨{y | y 0 ∈ Set.Ioo 0 1 ∧ y 1 ∈ Set.Ioo 0 1},
      fun y hy ↦ mem_unitSquare.mpr fun i ↦ by
        fin_cases i <;> [exact ⟨hy.1.1.le, hy.1.2.le⟩; exact ⟨hy.2.1.le, hy.2.2.le⟩],
      (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1)),
      by simp; norm_num⟩⟩).trans (Fintype.card_fin 2)

private lemma ehrCount_unitSquare (q : ℕ) : ehrCount unitSquare q = (q + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using ehrCount_zero (P := unitSquare) ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hmem : ∀ z : Fin 2 → ℤ, z ∈ latticeSet unitSquare q ↔ ∀ i, 0 ≤ z i ∧ z i ≤ (q : ℤ) :=
      fun z ↦ by
        rw [mem_latticeSet_iff_div hq, mem_unitSquare]
        exact forall_congr' fun i ↦ by
          rw [div_le_one hqpos]
          refine ⟨fun ⟨h0, h1⟩ ↦ ⟨?_, by exact_mod_cast h1⟩, fun ⟨h0, h1⟩ ↦
            ⟨div_nonneg (by exact_mod_cast h0) hqpos.le, by exact_mod_cast h1⟩⟩
          exact_mod_cast (mul_nonneg hqpos.le h0).trans_eq (mul_div_cancel₀ _ hqpos.ne')
    let e : latticeSet unitSquare q ≃ (Fin 2 → Fin (q + 1)) :=
      { toFun := fun z i ↦ ⟨(z.1 i).toNat, by have := (hmem z.1).mp z.2 i; omega⟩
        invFun := fun f ↦ ⟨fun i ↦ ((f i : ℕ) : ℤ), (hmem _).mpr fun i ↦ by
          have := (f i).isLt; omega⟩
        left_inv := fun z ↦ by ext i; have := (hmem z.1).mp z.2 i; dsimp; omega
        right_inv := fun f ↦ by ext i; simp }
    rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e]; simp

private lemma hasEhrhartRationalSeries_unitSquare : HasEhrhartRationalSeries unitSquare := by
  refine hasEhrhartRationalSeries_iff_exists_poly.mpr ⟨(X + 1) ^ 2, ?_, fun q ↦ ?_⟩
  · rw [affineDim_unitSquare]
    have h1 : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    exact natDegree_pow_le.trans (by omega)
  · rw [ehrCount_unitSquare q]; simp

/-- The Ehrhart polynomial of `unitSquare` is $(X + 1)^2$. -/
theorem ehrhartPoly_unitSquare : ehrhartPoly unitSquare = (X + 1) ^ 2 := by
  refine ehrhartPoly_eq_of_eval_pos hasEhrhartRationalSeries_unitSquare fun q _ ↦ ?_
  rw [ehrCount_unitSquare q]; simp

/-- Non-vacuity witness: the unit square $[0, 1]^2$ is magic positive. -/
theorem isMagicPositive_unitSquare : IsMagicPositive unitSquare := by
  refine isMagicPositive_of_ehrhartPoly_isMagicPositiveAt hasEhrhartRationalSeries_unitSquare ?_
  rw [affineDim_unitSquare, ehrhartPoly_unitSquare,
    show (X + 1 : ℝ[X]) ^ 2 = magicBasis ℝ 2 0 by simp [magicBasis_def]]
  exact isMagicPositiveAt_magicBasis (by omega)

/-- Non-vacuity witness: $h^*([0, 1]^2; X)$ is nonpositive real-rooted. -/
theorem isNonposRealRooted_hStarPoly_unitSquare : (hStarPoly unitSquare).IsNonposRealRooted := by
  refine IsMagicPositive.isNonposRealRooted_hStarPoly
    ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hasEhrhartRationalSeries_unitSquare ?_
    isMagicPositive_unitSquare
  rw [affineDim_unitSquare, ehrhartPoly_unitSquare,
    show (X + 1 : ℝ[X]) ^ 2 = magicBasis ℝ 2 0 by simp [magicBasis_def]]
  exact natDegree_magicBasis (by omega)

/-- The standard unimodular $2$-simplex $\mathrm{conv}\{(0, 0), (1, 0), (0, 1)\}$. -/
def stdTriangle : Set (Fin 2 → ℝ) := convexHull ℝ {0, Pi.single 0 1, Pi.single 1 1}

/-- Definitional unfolding of `LatticePolytope.stdTriangle`. -/
theorem stdTriangle_def : stdTriangle = convexHull ℝ {0, Pi.single 0 1, Pi.single 1 1} := by rfl

/-- Halfspace characterization of `LatticePolytope.stdTriangle`. -/
theorem mem_stdTriangle_iff (x : Fin 2 → ℝ) :
    x ∈ stdTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  let V : Set (Fin 2 → ℝ) := {0, Pi.single 0 1, Pi.single 1 1}
  let H : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1}
  change x ∈ convexHull ℝ V ↔ x ∈ H; refine ⟨fun hx ↦ convexHull_min (t := H)
    (fun y hy ↦ by rcases hy with rfl | rfl | rfl <;> simp [H])
    (fun u hu v hv a b ha hb hab ↦ by
      simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩) hx, fun ⟨hx0, hx1, hsum⟩ ↦ ?_⟩
  have hv : ∀ v ∈ V, v ∈ convexHull ℝ V := fun _ h ↦ subset_convexHull ℝ V h
  by_cases hs : x 0 + x 1 = 0
  · convert hv 0 (by simp [V]) using 1; ext i; fin_cases i <;> (simp; linarith)
  · have hs_pos := lt_of_le_of_ne (add_nonneg hx0 hx1) (Ne.symm hs)
    let w : Fin 2 → ℝ :=
      (x 0 / (x 0 + x 1)) • Pi.single 0 1 + (x 1 / (x 0 + x 1)) • Pi.single 1 1
    have hw := convex_convexHull ℝ V (hv (Pi.single 0 1) (by simp [V]))
      (hv (Pi.single 1 1) (by simp [V])) (div_nonneg hx0 hs_pos.le) (div_nonneg hx1 hs_pos.le)
      (by field_simp [hs_pos.ne'])
    convert convex_convexHull ℝ V (hv 0 (by simp [V])) hw
      (sub_nonneg.mpr hsum) hs_pos.le (by ring) using 1
    ext i; fin_cases i <;> (dsimp [w]; simp [mul_div_cancel₀ _ hs_pos.ne'])

private lemma affineDim_stdTriangle : affineDim stdTriangle = 2 := by
  refine (affineDim_eq_card_of_nonempty_interior (P := stdTriangle) ⟨fun _ ↦ 1 / 4,
    mem_interior.mpr ⟨{y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1},
      fun y hy ↦ (mem_stdTriangle_iff y).mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩,
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)),
      by norm_num⟩⟩).trans (Fintype.card_fin 2)

private lemma ehrCount_stdTriangle (q : ℕ) :
    (ehrCount stdTriangle q : ℝ) = ((q : ℝ) + 1) * ((q : ℝ) + 2) * (1 / 2) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [ehrCount_zero ⟨0, (mem_stdTriangle_iff 0).mpr (by simp)⟩]; norm_num
  · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hmem : ∀ z : Fin 2 → ℤ,
        z ∈ latticeSet stdTriangle q ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ (q : ℤ) := fun z ↦ by
      rw [mem_latticeSet_iff_div hq, mem_stdTriangle_iff, ← add_div, div_le_one hqpos]
      refine ⟨fun ⟨h0, h1, hs⟩ ↦ ⟨?_, ?_, by exact_mod_cast hs⟩, fun ⟨h0, h1, hs⟩ ↦
        ⟨div_nonneg (by exact_mod_cast h0) hqpos.le,
         div_nonneg (by exact_mod_cast h1) hqpos.le, by exact_mod_cast hs⟩⟩
      · exact_mod_cast (mul_nonneg hqpos.le h0).trans_eq (mul_div_cancel₀ _ hqpos.ne')
      · exact_mod_cast (mul_nonneg hqpos.le h1).trans_eq (mul_div_cancel₀ _ hqpos.ne')
    let e : Bool × latticeSet stdTriangle q ≃ Fin (q + 1) × Fin (q + 2) :=
      { toFun := fun ⟨b, z⟩ ↦ have := (hmem z.1).mp z.2
          if b then (⟨q - (z.1 0).toNat, by omega⟩, ⟨q + 1 - (z.1 1).toNat, by omega⟩)
          else (⟨(z.1 0).toNat, by omega⟩, ⟨(z.1 1).toNat, by omega⟩)
        invFun := fun ⟨u, v⟩ ↦ if h : u.val + v.val ≤ q then
            (false, ⟨fun i ↦ if i = 0 then u.val else v.val, (hmem _).mpr (by dsimp; omega)⟩)
          else (true, ⟨fun i ↦ if i = 0 then (q - u.val : ℕ) else (q + 1 - v.val : ℕ),
            (hmem _).mpr (by have := u.isLt; have := v.isLt; dsimp; omega)⟩)
        left_inv := fun ⟨b, z⟩ ↦ by
          have := (hmem z.1).mp z.2; cases b <;> dsimp <;> split_ifs <;> try omega
          all_goals refine Prod.ext rfl (Subtype.ext (funext fun i ↦ ?_))
          all_goals fin_cases i <;> dsimp <;> omega
        right_inv := fun ⟨u, v⟩ ↦ by
          have := u.isLt; have := v.isLt; by_cases h : u.val + v.val ≤ q; · simp [h]
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
            [simp only [h, ↓reduceDIte, Fin.isValue, ↓reduceIte, Int.toNat_natCast];
             simp only [h, ↓reduceDIte, Fin.isValue, ↓reduceIte, Int.toNat_natCast, one_ne_zero]]
          all_goals omega }
    have hcast : 2 * (ehrCount stdTriangle q : ℝ) = ((q : ℝ) + 1) * ((q : ℝ) + 2) := by
      exact_mod_cast (by simpa [ehrCount_def, ← Nat.card_coe_set_eq] using Nat.card_congr e :
        2 * ehrCount stdTriangle q = (q + 1) * (q + 2))
    linarith

private lemma hasEhrhartRationalSeries_stdTriangle : HasEhrhartRationalSeries stdTriangle := by
  refine hasEhrhartRationalSeries_iff_exists_poly.mpr
    ⟨C (1 / 2) * (X + 1) * (X + C 2), ?_, fun q ↦ ?_⟩
  · rw [affineDim_stdTriangle]; refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    ring_nf; rcases k with _ | _ | _ | k <;> simp [coeff_X_pow] at hk ⊢
  · rw [ehrCount_stdTriangle q]; simp only [eval_mul, eval_add, eval_C, eval_X, eval_one]; ring

/-- The Ehrhart polynomial of `stdTriangle` is $\frac{1}{2}(X + 1)(X + 2)$. -/
theorem ehrhartPoly_stdTriangle : ehrhartPoly stdTriangle = C (1 / 2) * (X + 1) * (X + C 2) := by
  refine ehrhartPoly_eq_of_eval_pos hasEhrhartRationalSeries_stdTriangle fun q _ ↦ ?_
  rw [ehrCount_stdTriangle q]; simp only [eval_mul, eval_add, eval_C, eval_X, eval_one]; ring

private lemma natDegree_ehrhartPoly_stdTriangle : (ehrhartPoly stdTriangle).natDegree = 2 := by
  have hle : (ehrhartPoly stdTriangle).natDegree ≤ 2 :=
    (natDegree_ehrhartPoly_le stdTriangle).trans_eq affineDim_stdTriangle
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  rw [ehrhartPoly_stdTriangle]
  have h2 : (C (1 / 2 : ℝ) * (X + 1) * (X + C 2)).coeff 2 = 1 / 2 := by
    have hpoly : C (1 / 2 : ℝ) * (X + 1) * (X + C 2) =
        C (1 / 2 : ℝ) * X ^ 2 + C (3 / 2 : ℝ) * X + C 1 := by
      calc C (1 / 2 : ℝ) * (X + 1) * (X + C 2)
          = C (1 / 2 : ℝ) * X ^ 2 + (C (1 / 2 : ℝ) * C 2 + C (1 / 2 : ℝ)) * X +
              C (1 / 2 : ℝ) * C 2 := by ring
        _ = C (1 / 2 : ℝ) * X ^ 2 + C (3 / 2 : ℝ) * X + C 1 := by
            simp only [← map_mul, ← map_add]
            norm_num
    rw [hpoly, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  rw [h2]
  norm_num

/-- Separation witness: `stdTriangle` is Ehrhart positive. -/
theorem isEhrhartPositive_stdTriangle : IsEhrhartPositive stdTriangle := by
  rw [isEhrhartPositive_iff, ehrhartPoly_stdTriangle]
  refine ⟨hasEhrhartRationalSeries_stdTriangle, fun k ↦ ?_⟩
  ring_nf; rcases k with _ | _ | _ | k <;> simp [coeff_X_pow, coeff_X]; norm_num

/-- The degree-$1$ magic coordinate of `stdTriangle` is $-1/2$. -/
theorem coeff_one_magicTransform_stdTriangle :
    (magicTransform (affineDim stdTriangle) (ehrhartPoly stdTriangle)).coeff 1 = -1 / 2 := by
  have hexp : ehrhartPoly stdTriangle = ∑ i ∈ Finset.range (affineDim stdTriangle + 1),
      C (if i = 0 then (1 : ℝ) else if i = 1 then -1 / 2 else 0) *
        magicBasis ℝ (affineDim stdTriangle) i := by
    rw [ehrhartPoly_stdTriangle, affineDim_stdTriangle]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      magicBasis_def]
    ext k
    ring_nf
    rcases k with _ | _ | _ | k <;> simp [coeff_X_pow, coeff_X, coeff_one] <;> norm_num
  have h := coeff_magicTransform_eq_of_eq_sum hexp (i := 1) (by rw [affineDim_stdTriangle]; omega)
  simpa using h

/-- Separation witness: `stdTriangle` is Ehrhart positive yet not magic positive. -/
theorem not_isMagicPositive_stdTriangle : ¬ IsMagicPositive stdTriangle := fun hm ↦ by
  have hdeg : (ehrhartPoly stdTriangle).natDegree = affineDim stdTriangle :=
    natDegree_ehrhartPoly_stdTriangle.trans affineDim_stdTriangle.symm
  have hle := (isMagicPositive_iff_magicTransform_of_natDegree_eq
    hasEhrhartRationalSeries_stdTriangle hdeg).mp hm 1 (by rw [affineDim_stdTriangle]; omega)
  linarith [coeff_one_magicTransform_stdTriangle]

end LatticePolytope
