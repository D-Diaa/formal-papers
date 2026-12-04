/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import PaperLib.Algebra.MvPolynomial.CartesianLagrange

import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Multivariate Low-Degree Extensions, Affine Line Restrictions, and Schwartz–Zippel Bounds

This module develops multivariate Lagrange interpolation on uniform product grids
`e(Fin (d + 1))^m` over an arbitrary field `F`, the resulting low-degree extension
(`PaperLib.MvPolynomial.lowDegreeExtension`), linear combinations of low-degree extensions
(`PaperLib.MvPolynomial.linearCombLDE`), univariate restrictions along affine lines
(`PaperLib.MvPolynomial.restrictToLineHom` and `PaperLib.MvPolynomial.restrictToLine`), and
Schwartz–Zippel agreement bounds (`PaperLib.MvPolynomial.schwartz_zippel_lowDegreeExtension` and
`PaperLib.MvPolynomial.card_filter_eval_eq_le_of_natDegree_le`).

## Main definitions

* `PaperLib.MvPolynomial.gridPoint`: product grid point in `Fin m → F` indexed by
  `Fin m → Fin (d + 1)` via an embedding `e : Fin (d + 1) ↪ F`.
* `PaperLib.MvPolynomial.lagrangeBasis`: tensor-product multivariate Lagrange basis polynomial on
  the product grid `e(Fin (d + 1))^m`.
* `PaperLib.MvPolynomial.HasIndivDegree`: predicate stating that a polynomial in
  `MvPolynomial (Fin m) R` has individual degree at most `d` in every coordinate.
* `PaperLib.MvPolynomial.lowDegreeExtension`: explicit basis expansion of the multivariate
  low-degree extension of a grid table `f : (Fin m → Fin (d + 1)) → F`.
* `PaperLib.MvPolynomial.linearCombLDE`: finite `F`-linear combination of low-degree extensions on
  a shared product grid.
* `PaperLib.MvPolynomial.affineLine`, `PaperLib.MvPolynomial.lineThrough`: parametrized affine
  lines in `Fin m → F`.
* `PaperLib.MvPolynomial.restrictToLineHom`, `PaperLib.MvPolynomial.restrictToLine`: univariate
  polynomial restriction of an `m`-variate polynomial along an affine line.

## Main results

* `PaperLib.MvPolynomial.gridPoint_injective`, `PaperLib.MvPolynomial.gridPoint_inj`:
  injectivity of the product grid map.
* `PaperLib.MvPolynomial.eval_lagrangeBasis`, `PaperLib.MvPolynomial.eval_lagrangeBasis_gridPoint`,
  `PaperLib.MvPolynomial.degreeOf_lagrangeBasis_le`,
  `PaperLib.MvPolynomial.totalDegree_lagrangeBasis_le`, `PaperLib.MvPolynomial.sum_lagrangeBasis`:
  evaluation, Kronecker-delta interpolation, degree bounds, and partition of unity for
  `lagrangeBasis`.
* `PaperLib.MvPolynomial.hasIndivDegree_iff`,
  `PaperLib.MvPolynomial.hasIndivDegree_iff_mem_restrictDegree`: characterizations of
  `HasIndivDegree` and equivalence with Mathlib's `MvPolynomial.restrictDegree`.
* `PaperLib.MvPolynomial.eval_lowDegreeExtension_gridPoint`,
  `PaperLib.MvPolynomial.degreeOf_lowDegreeExtension_le`,
  `PaperLib.MvPolynomial.hasIndivDegree_lowDegreeExtension`,
  `PaperLib.MvPolynomial.totalDegree_lowDegreeExtension_le`,
  `PaperLib.MvPolynomial.lowDegreeExtension_const`,
  `PaperLib.MvPolynomial.lowDegreeExtension_sum`,
  `PaperLib.MvPolynomial.lowDegreeExtension_eq_cartesianLagrange`: interpolation, degree bounds,
  linearity, and equivalence with `PaperLib.MvPolynomial.cartesianLagrange`.
* `PaperLib.MvPolynomial.eq_zero_of_degreeOf_le_of_eval_gridPoint_eq_zero`,
  `PaperLib.MvPolynomial.eq_lowDegreeExtension_of_degreeOf_le`,
  `PaperLib.MvPolynomial.eq_lowDegreeExtension_of_hasIndivDegree`,
  `PaperLib.MvPolynomial.lowDegreeExtension_injective`: grid vanishing, uniqueness, and
  injectivity of `lowDegreeExtension`.
* `PaperLib.MvPolynomial.linearCombLDE_eq_lowDegreeExtension`,
  `PaperLib.MvPolynomial.hasIndivDegree_linearCombLDE`: linearity and degree bounds for
  `linearCombLDE`.
* `PaperLib.MvPolynomial.eval_restrictToLine`, `PaperLib.MvPolynomial.natDegree_restrictToLine_le`,
  `PaperLib.MvPolynomial.natDegree_restrictToLine_le_of_degreeOf_le`: evaluation and degree bounds
  for affine line restrictions.
* `PaperLib.MvPolynomial.schwartz_zippel_lowDegreeExtension`,
  `PaperLib.MvPolynomial.schwartz_zippel_lowDegreeExtension_real`,
  `PaperLib.MvPolynomial.card_filter_eval_eq_le_of_natDegree_le`: Schwartz–Zippel agreement bounds
  for distinct low-degree extensions and univariate polynomials.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
* S. Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial Identities*,
  J. ACM **27** (1980), no. 4, 701–717, `doi:10.1145/322217.322225`.
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. **8** (1999), 7–29,
  `doi:10.1017/S0963548398003411`.

## Tags

mvpolynomial, low-degree extension, lagrange interpolation, affine line, schwartz-zippel
-/

public section

open _root_.MvPolynomial
open scoped Polynomial

namespace PaperLib.MvPolynomial

/-! ### Private auxiliary lemmas -/

private lemma totalDegree_le_sum_degreeOf_fin {R : Type*} [CommSemiring R] {m : ℕ}
    (p : MvPolynomial (Fin m) R) :
    p.totalDegree ≤ ∑ j : Fin m, p.degreeOf j := by
  rw [_root_.MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  calc
    s.sum (fun _ k ↦ k) = ∑ j : Fin m, s j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    _ ≤ ∑ j : Fin m, p.degreeOf j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t j) hs

private lemma eval_poly_eval₂_C_X {R : Type*} [CommSemiring R] {m : ℕ}
    (q : R[X]) (j : Fin m) (x : Fin m → R) :
    eval x (q.eval₂ C (X j)) = q.eval (x j) := by
  rw [Polynomial.hom_eval₂]
  have hcomp : (eval x).comp C = RingHom.id R := by
    ext r
    simp
  rw [hcomp, eval_X, Polynomial.eval₂_id]

private lemma degreeOf_poly_eval₂_C_X_le {R : Type*} [CommSemiring R] {m : ℕ}
    (q : R[X]) (j k : Fin m) :
    (q.eval₂ C (X j)).degreeOf k ≤ if k = j then q.natDegree else 0 := by
  nth_rw 1 [q.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval₂_finsetSum]
  refine le_trans (degreeOf_sum_le k _ _) ?_
  refine Finset.sup_le fun t ht ↦ ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  refine le_trans (degreeOf_C_mul_le _ _ _) ?_
  refine le_trans (degreeOf_pow_le k _ t) ?_
  split_ifs with hkj
  · subst hkj
    have hX : (X k : MvPolynomial (Fin m) R).degreeOf k ≤ 1 := by
      rcases subsingleton_or_nontrivial R with hsub | hnt
      · rw [Subsingleton.elim (X k : MvPolynomial (Fin m) R) 0, degreeOf_zero]
        exact Nat.zero_le 1
      · rw [degreeOf_X_self k]
    have ht' : t ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    calc
      t * (X k : MvPolynomial (Fin m) R).degreeOf k ≤ t * 1 := Nat.mul_le_mul_left t hX
      _ = t := Nat.mul_one t
      _ ≤ q.natDegree := ht'
  · have hX : (X j : MvPolynomial (Fin m) R).degreeOf k = 0 := degreeOf_X_of_ne hkj
    simp [hX]

private lemma natDegree_linear_poly_le_one {F : Type*} [CommSemiring F] (a b : F) :
    (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  refine max_le (by simp) ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp [Polynomial.natDegree_X_le]

/-! ### 1. Product grid points -/

section GridPoint

/-- The product grid point in `Fin m → F` indexed by `idx : Fin m → Fin (d + 1)` via an
embedding `e : Fin (d + 1) ↪ F`. -/
def gridPoint {F : Type*} {d m : ℕ} (e : Fin (d + 1) ↪ F)
    (idx : Fin m → Fin (d + 1)) : Fin m → F :=
  fun j ↦ e (idx j)

/-- Coordinate evaluation of `PaperLib.MvPolynomial.gridPoint`. -/
theorem gridPoint_apply {F : Type*} {d m : ℕ} (e : Fin (d + 1) ↪ F)
    (idx : Fin m → Fin (d + 1)) (j : Fin m) :
    gridPoint e idx j = e (idx j) := by
  unfold gridPoint
  rfl

/-- The grid-point map `PaperLib.MvPolynomial.gridPoint e` is injective. -/
theorem gridPoint_injective {F : Type*} {d m : ℕ} (e : Fin (d + 1) ↪ F) :
    Function.Injective (gridPoint e : (Fin m → Fin (d + 1)) → Fin m → F) := by
  intro idx₁ idx₂ h
  funext j
  exact e.injective (congr_fun h j)

/-- Two product grid points coincide if and only if their multi-indices coincide. -/
@[simp]
theorem gridPoint_inj {F : Type*} {d m : ℕ} (e : Fin (d + 1) ↪ F)
    {idx₁ idx₂ : Fin m → Fin (d + 1)} :
    gridPoint e idx₁ = gridPoint e idx₂ ↔ idx₁ = idx₂ :=
  (gridPoint_injective e).eq_iff

end GridPoint

/-! ### 2. Multivariate Lagrange basis polynomials -/

section LagrangeBasis

variable {F : Type*} [Field F] {d m : ℕ}

/-- The tensor-product multivariate Lagrange basis polynomial on the product grid
`e(Fin (d + 1))^m` corresponding to multi-index `idx : Fin m → Fin (d + 1)`. -/
noncomputable def lagrangeBasis (e : Fin (d + 1) ↪ F)
    (idx : Fin m → Fin (d + 1)) : MvPolynomial (Fin m) F :=
  ∏ j : Fin m, (Lagrange.basis Finset.univ e (idx j)).eval₂ C (X j)

/-- Tensor-product formula for `PaperLib.MvPolynomial.lagrangeBasis`. -/
theorem lagrangeBasis_eq_prod (e : Fin (d + 1) ↪ F) (idx : Fin m → Fin (d + 1)) :
    lagrangeBasis e idx =
      ∏ j : Fin m, (Lagrange.basis Finset.univ e (idx j)).eval₂ C (X j) := by
  unfold lagrangeBasis
  rfl

/-- Evaluation of a multivariate Lagrange basis polynomial factors as the product of the
univariate Lagrange basis evaluations across coordinates. -/
theorem eval_lagrangeBasis (e : Fin (d + 1) ↪ F) (idx : Fin m → Fin (d + 1)) (x : Fin m → F) :
    eval x (lagrangeBasis e idx) =
      ∏ j : Fin m, (Lagrange.basis Finset.univ e (idx j)).eval (x j) := by
  rw [lagrangeBasis_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact eval_poly_eval₂_C_X _ j x

/-- Evaluating `lagrangeBasis e idx` at `gridPoint e idx'` yields the Kronecker delta
`if idx' = idx then 1 else 0`. -/
@[simp]
theorem eval_lagrangeBasis_gridPoint (e : Fin (d + 1) ↪ F) (idx idx' : Fin m → Fin (d + 1)) :
    eval (gridPoint e idx') (lagrangeBasis e idx) = if idx' = idx then 1 else 0 := by
  rw [eval_lagrangeBasis]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simpa [gridPoint_apply] using
      Lagrange.eval_basis_self (s := (Finset.univ : Finset (Fin (d + 1))))
        (v := e) e.injective.injOn (Finset.mem_univ (idx' j))
  · have hex : ∃ j : Fin m, idx' j ≠ idx j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simpa [gridPoint_apply] using
      Lagrange.eval_basis_of_ne (s := (Finset.univ : Finset (Fin (d + 1))))
        (v := e) (Ne.symm hj) (Finset.mem_univ (idx' j))

/-- Evaluating `lagrangeBasis e idx` at its own grid point yields `1`. -/
theorem eval_lagrangeBasis_gridPoint_self (e : Fin (d + 1) ↪ F) (idx : Fin m → Fin (d + 1)) :
    eval (gridPoint e idx) (lagrangeBasis e idx) = 1 := by
  simp

/-- Evaluating `lagrangeBasis e idx` at any distinct grid point yields `0`. -/
theorem eval_lagrangeBasis_gridPoint_ne (e : Fin (d + 1) ↪ F)
    {idx idx' : Fin m → Fin (d + 1)} (h : idx' ≠ idx) :
    eval (gridPoint e idx') (lagrangeBasis e idx) = 0 := by
  simp [h]

/-- Each coordinate degree of `lagrangeBasis e idx` is at most `d`. -/
theorem degreeOf_lagrangeBasis_le (e : Fin (d + 1) ↪ F) (idx : Fin m → Fin (d + 1)) (j : Fin m) :
    (lagrangeBasis e idx).degreeOf j ≤ d := by
  rw [lagrangeBasis_eq_prod]
  refine le_trans (degreeOf_prod_le j _ _) ?_
  calc
    ∑ k : Fin m,
        ((Lagrange.basis Finset.univ e (idx k)).eval₂ C (X k)).degreeOf j
      ≤ ∑ k : Fin m,
          if j = k then (Lagrange.basis Finset.univ e (idx k)).natDegree else 0 :=
        Finset.sum_le_sum fun k _ ↦ degreeOf_poly_eval₂_C_X_le _ k j
    _ = (Lagrange.basis Finset.univ e (idx j)).natDegree := by simp
    _ = d := by
        rw [Lagrange.natDegree_basis e.injective.injOn (Finset.mem_univ (idx j))]
        simp

/-- The total degree of `lagrangeBasis e idx` is at most `m * d`. -/
theorem totalDegree_lagrangeBasis_le (e : Fin (d + 1) ↪ F) (idx : Fin m → Fin (d + 1)) :
    (lagrangeBasis e idx).totalDegree ≤ m * d := by
  calc
    (lagrangeBasis e idx).totalDegree ≤ ∑ j : Fin m, (lagrangeBasis e idx).degreeOf j :=
      totalDegree_le_sum_degreeOf_fin _
    _ ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun j _ ↦ degreeOf_lagrangeBasis_le e idx j
    _ = m * d := by simp

/-- The multivariate Lagrange basis polynomials form a partition of unity. -/
@[simp]
theorem sum_lagrangeBasis (e : Fin (d + 1) ↪ F) :
    ∑ idx : Fin m → Fin (d + 1), lagrangeBasis e idx = 1 := by
  have hprod :
      ∏ j : Fin m, ∑ a : Fin (d + 1),
          (Lagrange.basis Finset.univ e a).eval₂ C (X j) =
        ∑ idx : Fin m → Fin (d + 1), lagrangeBasis e idx := by
    rw [Fintype.prod_sum]
    rfl
  rw [← hprod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← Polynomial.eval₂_finsetSum, Lagrange.sum_basis e.injective.injOn Finset.univ_nonempty]
  simp

end LagrangeBasis

/-! ### 3. Bounded individual degree and low-degree extension -/

section HasIndivDegree

variable {R : Type*} [CommSemiring R] {m : ℕ}

/-- Predicate stating that an `m`-variate polynomial `P : MvPolynomial (Fin m) R` has individual
degree at most `d` in every variable `j : Fin m`. This is a lightweight pointwise formulation of
membership in Mathlib's `MvPolynomial.restrictDegree (Fin m) R d`
(see `hasIndivDegree_iff_mem_restrictDegree`). -/
def HasIndivDegree (P : MvPolynomial (Fin m) R) (d : ℕ) : Prop :=
  ∀ j : Fin m, P.degreeOf j ≤ d

/-- Pointwise degree characterization of `PaperLib.MvPolynomial.HasIndivDegree`. -/
theorem hasIndivDegree_iff {P : MvPolynomial (Fin m) R} {d : ℕ} :
    HasIndivDegree P d ↔ ∀ j : Fin m, P.degreeOf j ≤ d :=
  Iff.rfl

/-- `HasIndivDegree P d` coincides with membership in Mathlib's `MvPolynomial.restrictDegree`. -/
theorem hasIndivDegree_iff_mem_restrictDegree {P : MvPolynomial (Fin m) R} {d : ℕ} :
    HasIndivDegree P d ↔ P ∈ _root_.MvPolynomial.restrictDegree (Fin m) R d := by
  rw [hasIndivDegree_iff, _root_.MvPolynomial.mem_restrictDegree]
  simp_rw [degreeOf_le_iff]
  exact ⟨fun h s hs j ↦ h j s hs, fun h j s hs ↦ h s hs j⟩

/-- Projection extracting the coordinatewise degree bound from `HasIndivDegree`. -/
theorem HasIndivDegree.degreeOf_le {P : MvPolynomial (Fin m) R} {d : ℕ}
    (hP : HasIndivDegree P d) (j : Fin m) :
    P.degreeOf j ≤ d :=
  hP j

/-- A polynomial satisfying `HasIndivDegree P d` has total degree at most `m * d`. -/
theorem HasIndivDegree.totalDegree_le {P : MvPolynomial (Fin m) R} {d : ℕ}
    (hP : HasIndivDegree P d) :
    P.totalDegree ≤ m * d := by
  calc
    P.totalDegree ≤ ∑ j : Fin m, P.degreeOf j := totalDegree_le_sum_degreeOf_fin P
    _ ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun j _ ↦ hP j
    _ = m * d := by simp

/-- Increasing the degree bound preserves `HasIndivDegree`. -/
@[gcongr]
theorem HasIndivDegree.mono {P : MvPolynomial (Fin m) R} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hP : HasIndivDegree P d₁) :
    HasIndivDegree P d₂ :=
  fun j ↦ (hP j).trans hd

/-- The zero polynomial has individual degree at most `d`. -/
@[simp]
theorem hasIndivDegree_zero (d : ℕ) :
    HasIndivDegree (0 : MvPolynomial (Fin m) R) d :=
  hasIndivDegree_iff_mem_restrictDegree.mpr (Submodule.zero_mem _)

/-- Every constant polynomial has individual degree at most `d`. -/
@[simp]
theorem hasIndivDegree_C (c : R) (d : ℕ) :
    HasIndivDegree (C c : MvPolynomial (Fin m) R) d :=
  fun j ↦ by simp

/-- Every coordinate indeterminate `X j` has individual degree at most `d` when `1 ≤ d`. -/
theorem hasIndivDegree_X (j : Fin m) {d : ℕ} (hd : 1 ≤ d) :
    HasIndivDegree (X j : MvPolynomial (Fin m) R) d := by
  intro k
  by_cases hkj : k = j
  · subst hkj
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · rw [Subsingleton.elim (X k : MvPolynomial (Fin m) R) 0, degreeOf_zero]
      exact Nat.zero_le d
    · simpa [degreeOf_X_self] using hd
  · simp [degreeOf_X_of_ne hkj]

/-- Sum of two polynomials of individual degree at most `d` has individual degree at most `d`. -/
theorem HasIndivDegree.add {P Q : MvPolynomial (Fin m) R} {d : ℕ}
    (hP : HasIndivDegree P d) (hQ : HasIndivDegree Q d) :
    HasIndivDegree (P + Q) d :=
  hasIndivDegree_iff_mem_restrictDegree.mpr
    (Submodule.add_mem _ (hasIndivDegree_iff_mem_restrictDegree.mp hP)
      (hasIndivDegree_iff_mem_restrictDegree.mp hQ))

/-- Scalar multiplication preserves `HasIndivDegree`. -/
theorem HasIndivDegree.smul (c : R) {P : MvPolynomial (Fin m) R} {d : ℕ}
    (hP : HasIndivDegree P d) :
    HasIndivDegree (c • P) d :=
  hasIndivDegree_iff_mem_restrictDegree.mpr
    (Submodule.smul_mem _ c (hasIndivDegree_iff_mem_restrictDegree.mp hP))

/-- Finite sums preserve `HasIndivDegree`. -/
theorem HasIndivDegree.sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin m) R) {d : ℕ}
    (hP : ∀ i ∈ s, HasIndivDegree (P i) d) :
    HasIndivDegree (∑ i ∈ s, P i) d :=
  hasIndivDegree_iff_mem_restrictDegree.mpr
    (Submodule.sum_mem _ fun i hi ↦ hasIndivDegree_iff_mem_restrictDegree.mp (hP i hi))

end HasIndivDegree

section HasIndivDegreeRing

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Negation preserves `HasIndivDegree`. -/
theorem HasIndivDegree.neg {P : MvPolynomial (Fin m) R} {d : ℕ}
    (hP : HasIndivDegree P d) :
    HasIndivDegree (-P) d :=
  hasIndivDegree_iff_mem_restrictDegree.mpr
    (Submodule.neg_mem _ (hasIndivDegree_iff_mem_restrictDegree.mp hP))

/-- Subtraction preserves `HasIndivDegree`. -/
theorem HasIndivDegree.sub {P Q : MvPolynomial (Fin m) R} {d : ℕ}
    (hP : HasIndivDegree P d) (hQ : HasIndivDegree Q d) :
    HasIndivDegree (P - Q) d :=
  hasIndivDegree_iff_mem_restrictDegree.mpr
    (Submodule.sub_mem _ (hasIndivDegree_iff_mem_restrictDegree.mp hP)
      (hasIndivDegree_iff_mem_restrictDegree.mp hQ))

end HasIndivDegreeRing

section LowDegreeExtension

variable {F : Type*} [Field F] {d m : ℕ}

/-- The low-degree extension of a grid table `f : (Fin m → Fin (d + 1)) → F` over the product
grid `e(Fin (d + 1))^m`, defined as the unique multivariate polynomial of individual degree
at most `d` interpolating `f`. -/
noncomputable def lowDegreeExtension (e : Fin (d + 1) ↪ F)
    (f : (Fin m → Fin (d + 1)) → F) : MvPolynomial (Fin m) F :=
  ∑ idx : Fin m → Fin (d + 1), C (f idx) * lagrangeBasis e idx

/-- Basis-expansion formula for `PaperLib.MvPolynomial.lowDegreeExtension`. -/
theorem lowDegreeExtension_eq_sum (e : Fin (d + 1) ↪ F) (f : (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e f =
      ∑ idx : Fin m → Fin (d + 1), C (f idx) * lagrangeBasis e idx := by
  unfold lowDegreeExtension
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.lowDegreeExtension`. -/
theorem eval_lowDegreeExtension (e : Fin (d + 1) ↪ F) (f : (Fin m → Fin (d + 1)) → F)
    (x : Fin m → F) :
    eval x (lowDegreeExtension e f) =
      ∑ idx : Fin m → Fin (d + 1), f idx * eval x (lagrangeBasis e idx) := by
  rw [lowDegreeExtension_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ by simp

/-- The low-degree extension interpolates `f` at every product grid point. -/
@[simp]
theorem eval_lowDegreeExtension_gridPoint (e : Fin (d + 1) ↪ F) (f : (Fin m → Fin (d + 1)) → F)
    (idx : Fin m → Fin (d + 1)) :
    eval (gridPoint e idx) (lowDegreeExtension e f) = f idx := by
  rw [eval_lowDegreeExtension]
  simp

/-- Each individual coordinate degree of `lowDegreeExtension e f` is at most `d`. -/
theorem degreeOf_lowDegreeExtension_le (e : Fin (d + 1) ↪ F) (f : (Fin m → Fin (d + 1)) → F)
    (j : Fin m) :
    (lowDegreeExtension e f).degreeOf j ≤ d := by
  rw [lowDegreeExtension_eq_sum]
  refine le_trans (degreeOf_sum_le j _ _) ?_
  refine Finset.sup_le fun idx _ ↦ ?_
  exact le_trans (degreeOf_C_mul_le _ _ _) (degreeOf_lagrangeBasis_le e idx j)

/-- The low-degree extension `lowDegreeExtension e f` has individual degree at most `d`. -/
theorem hasIndivDegree_lowDegreeExtension (e : Fin (d + 1) ↪ F)
    (f : (Fin m → Fin (d + 1)) → F) :
    HasIndivDegree (lowDegreeExtension e f) d :=
  degreeOf_lowDegreeExtension_le e f

/-- The total degree of `lowDegreeExtension e f` is at most `m * d`. -/
theorem totalDegree_lowDegreeExtension_le (e : Fin (d + 1) ↪ F) (f : (Fin m → Fin (d + 1)) → F) :
    (lowDegreeExtension e f).totalDegree ≤ m * d :=
  (hasIndivDegree_lowDegreeExtension e f).totalDegree_le

/-- The low-degree extension of the zero table is the zero polynomial. -/
@[simp]
theorem lowDegreeExtension_zero (e : Fin (d + 1) ↪ F) :
    lowDegreeExtension e (0 : (Fin m → Fin (d + 1)) → F) = 0 := by
  rw [lowDegreeExtension_eq_sum]
  simp

/-- The low-degree extension of a constant table is the constant polynomial. -/
@[simp]
theorem lowDegreeExtension_const (e : Fin (d + 1) ↪ F) (c : F) :
    lowDegreeExtension e (fun _ : Fin m → Fin (d + 1) ↦ c) = C c := by
  rw [lowDegreeExtension_eq_sum, ← Finset.mul_sum, sum_lagrangeBasis, mul_one]

/-- The low-degree extension is additive in the grid table. -/
theorem lowDegreeExtension_add (e : Fin (d + 1) ↪ F) (f g : (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e (f + g) = lowDegreeExtension e f + lowDegreeExtension e g := by
  simp only [lowDegreeExtension_eq_sum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- The low-degree extension commutes with negation. -/
theorem lowDegreeExtension_neg (e : Fin (d + 1) ↪ F) (f : (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e (-f) = -lowDegreeExtension e f := by
  simp only [lowDegreeExtension_eq_sum, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

/-- The low-degree extension commutes with subtraction. -/
theorem lowDegreeExtension_sub (e : Fin (d + 1) ↪ F) (f g : (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e (f - g) = lowDegreeExtension e f - lowDegreeExtension e g := by
  rw [sub_eq_add_neg, lowDegreeExtension_add, lowDegreeExtension_neg, ← sub_eq_add_neg]

/-- The low-degree extension is homogeneous with respect to scalar multiplication. -/
theorem lowDegreeExtension_smul (e : Fin (d + 1) ↪ F) (c : F) (f : (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e (c • f) = c • lowDegreeExtension e f := by
  simp only [lowDegreeExtension_eq_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    smul_eq_C_mul, Finset.mul_sum]

/-- The low-degree extension commutes with finite sums of grid tables. -/
theorem lowDegreeExtension_sum {ι : Type*} (e : Fin (d + 1) ↪ F) (s : Finset ι)
    (g : ι → (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e (∑ i ∈ s, g i) = ∑ i ∈ s, lowDegreeExtension e (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, lowDegreeExtension_add, ih, Finset.sum_cons]

/-- A multivariate polynomial of individual degree at most `d` in each variable that vanishes on
the product grid `e(Fin (d + 1))^m` is identically zero. -/
theorem eq_zero_of_degreeOf_le_of_eval_gridPoint_eq_zero (e : Fin (d + 1) ↪ F)
    {p : MvPolynomial (Fin m) F} (hdeg : ∀ j : Fin m, p.degreeOf j ≤ d)
    (heval : ∀ idx : Fin m → Fin (d + 1), eval (gridPoint e idx) p = 0) :
    p = 0 := by
  refine eq_zero_of_degreeOf_lt_of_eval_pi_eq_zero
    (fun _ : Fin m ↦ (Finset.univ : Finset (Fin (d + 1)))) (fun _ ↦ e)
    (fun _ ↦ e.injective.injOn) ?_ ?_
  · intro j
    simpa using Nat.lt_succ_of_le (hdeg j)
  · intro idx _
    exact heval idx

/-- `PaperLib.MvPolynomial.lowDegreeExtension` agrees with the recursive Cartesian Lagrange
interpolant `PaperLib.MvPolynomial.cartesianLagrange` on `Fin m → Fin (d + 1)`. -/
theorem lowDegreeExtension_eq_cartesianLagrange (e : Fin (d + 1) ↪ F)
    (f : (Fin m → Fin (d + 1)) → F) :
    lowDegreeExtension e f =
      cartesianLagrange (fun _ : Fin m ↦ (Finset.univ : Finset (Fin (d + 1))))
        (fun _ ↦ e) f := by
  have h := eq_cartesianLagrange (fun _ : Fin m ↦ (Finset.univ : Finset (Fin (d + 1))))
    (fun _ ↦ e) (fun _ ↦ e.injective.injOn) (P := lowDegreeExtension e f) fun j ↦ by
      simpa using Nat.lt_succ_of_le (degreeOf_lowDegreeExtension_le e f j)
  refine h.trans ?_
  congr 1
  funext idx
  exact eval_lowDegreeExtension_gridPoint e f idx

/-- Any multivariate polynomial of individual degree at most `d` in each variable agreeing with
`f` on the product grid `e(Fin (d + 1))^m` equals `lowDegreeExtension e f`. -/
theorem eq_lowDegreeExtension_of_degreeOf_le (e : Fin (d + 1) ↪ F)
    {p : MvPolynomial (Fin m) F} {f : (Fin m → Fin (d + 1)) → F}
    (hdeg : ∀ j : Fin m, p.degreeOf j ≤ d)
    (heval : ∀ idx : Fin m → Fin (d + 1), eval (gridPoint e idx) p = f idx) :
    p = lowDegreeExtension e f := by
  apply sub_eq_zero.mp
  refine eq_zero_of_degreeOf_le_of_eval_gridPoint_eq_zero e ?_ ?_
  · intro j
    refine le_trans (degreeOf_sub_le j _ _) ?_
    exact max_le (hdeg j) (degreeOf_lowDegreeExtension_le e f j)
  · intro idx
    simp [heval idx]

/-- Uniqueness phrased via `PaperLib.MvPolynomial.HasIndivDegree`: any polynomial satisfying
`HasIndivDegree p d` that agrees with `f` on `e(Fin (d + 1))^m` equals
`lowDegreeExtension e f`. -/
theorem eq_lowDegreeExtension_of_hasIndivDegree (e : Fin (d + 1) ↪ F)
    {p : MvPolynomial (Fin m) F} {f : (Fin m → Fin (d + 1)) → F}
    (hdeg : HasIndivDegree p d)
    (heval : ∀ idx : Fin m → Fin (d + 1), eval (gridPoint e idx) p = f idx) :
    p = lowDegreeExtension e f :=
  eq_lowDegreeExtension_of_degreeOf_le e hdeg heval

/-- The low-degree extension map `lowDegreeExtension e` is injective. -/
theorem lowDegreeExtension_injective (e : Fin (d + 1) ↪ F) :
    Function.Injective
      (lowDegreeExtension e : ((Fin m → Fin (d + 1)) → F) → MvPolynomial (Fin m) F) := by
  intro f g h
  funext idx
  have hev := congr_arg (eval (gridPoint e idx)) h
  simpa using hev

/-- Two low-degree extensions on the same grid agree if and only if their tables agree. -/
@[simp]
theorem lowDegreeExtension_inj (e : Fin (d + 1) ↪ F) {f g : (Fin m → Fin (d + 1)) → F} :
    lowDegreeExtension e f = lowDegreeExtension e g ↔ f = g :=
  (lowDegreeExtension_injective e).eq_iff

/-- A low-degree extension vanishes identically if and only if its grid table is zero. -/
@[simp]
theorem lowDegreeExtension_eq_zero_iff (e : Fin (d + 1) ↪ F) {f : (Fin m → Fin (d + 1)) → F} :
    lowDegreeExtension e f = 0 ↔ f = 0 := by
  rw [← lowDegreeExtension_zero (m := m) e, lowDegreeExtension_inj]

end LowDegreeExtension

/-! ### 4. Linear combinations of LDEs -/

section LinearCombLDE

variable {F : Type*} [Field F] {d m : ℕ} {ℓ : Type*} [Fintype ℓ]

/-- A finite `F`-linear combination of low-degree extensions on the same product grid. -/
noncomputable def linearCombLDE (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) : MvPolynomial (Fin m) F :=
  ∑ i : ℓ, C (coeffs i) * lowDegreeExtension e (tables i)

/-- Sum expansion of `PaperLib.MvPolynomial.linearCombLDE`. -/
theorem linearCombLDE_eq_sum (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) :
    linearCombLDE e coeffs tables =
      ∑ i : ℓ, C (coeffs i) * lowDegreeExtension e (tables i) := by
  unfold linearCombLDE
  rfl

/-- Pointwise evaluation of a linear combination of low-degree extensions. -/
theorem eval_linearCombLDE (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) (x : Fin m → F) :
    eval x (linearCombLDE e coeffs tables) =
      ∑ i : ℓ, coeffs i * eval x (lowDegreeExtension e (tables i)) := by
  rw [linearCombLDE_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- A linear combination of low-degree extensions equals the low-degree extension of the
corresponding pointwise linear combination of tables. -/
theorem linearCombLDE_eq_lowDegreeExtension (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) :
    linearCombLDE e coeffs tables =
      lowDegreeExtension e (fun idx ↦ ∑ i : ℓ, coeffs i * tables i idx) := by
  have hfun :
      (fun idx ↦ ∑ i : ℓ, coeffs i * tables i idx) = ∑ i : ℓ, coeffs i • tables i := by
    funext idx
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, lowDegreeExtension_sum, linearCombLDE_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lowDegreeExtension_smul, smul_eq_C_mul]

/-- Evaluating a linear combination of low-degree extensions at a grid point returns the
corresponding linear combination of grid values. -/
@[simp]
theorem eval_linearCombLDE_gridPoint (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) (idx : Fin m → Fin (d + 1)) :
    eval (gridPoint e idx) (linearCombLDE e coeffs tables) =
      ∑ i : ℓ, coeffs i * tables i idx := by
  rw [linearCombLDE_eq_lowDegreeExtension, eval_lowDegreeExtension_gridPoint]

/-- Each coordinate degree of `linearCombLDE e coeffs tables` is at most `d`. -/
theorem degreeOf_linearCombLDE_le (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) (j : Fin m) :
    (linearCombLDE e coeffs tables).degreeOf j ≤ d := by
  rw [linearCombLDE_eq_lowDegreeExtension]
  exact degreeOf_lowDegreeExtension_le e _ j

/-- A linear combination of low-degree extensions has individual degree at most `d`. -/
theorem hasIndivDegree_linearCombLDE (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) :
    HasIndivDegree (linearCombLDE e coeffs tables) d :=
  degreeOf_linearCombLDE_le e coeffs tables

/-- The total degree of `linearCombLDE e coeffs tables` is at most `m * d`. -/
theorem totalDegree_linearCombLDE_le (e : Fin (d + 1) ↪ F) (coeffs : ℓ → F)
    (tables : ℓ → (Fin m → Fin (d + 1)) → F) :
    (linearCombLDE e coeffs tables).totalDegree ≤ m * d :=
  (hasIndivDegree_linearCombLDE e coeffs tables).totalDegree_le

end LinearCombLDE

/-! ### 5. Affine lines and univariate restriction -/

section AffineLines

/-- The affine line `t ↦ p + t • v` in `Fin m → F`. -/
def affineLine {F : Type*} [CommSemiring F] {m : ℕ} (p v : Fin m → F) (t : F) : Fin m → F :=
  fun j ↦ p j + t * v j

/-- Coordinate evaluation of `PaperLib.MvPolynomial.affineLine`. -/
theorem affineLine_apply {F : Type*} [CommSemiring F] {m : ℕ} (p v : Fin m → F) (t : F)
    (j : Fin m) :
    affineLine p v t j = p j + t * v j := by
  unfold affineLine
  rfl

/-- Vector-space expression `p + t • v` for `PaperLib.MvPolynomial.affineLine`. -/
theorem affineLine_eq_add_smul {F : Type*} [CommSemiring F] {m : ℕ} (p v : Fin m → F) (t : F) :
    affineLine p v t = p + t • v := by
  unfold affineLine
  rfl

/-- At parameter `0`, `affineLine p v` evaluates to the basepoint `p`. -/
@[simp]
theorem affineLine_zero {F : Type*} [CommSemiring F] {m : ℕ} (p v : Fin m → F) :
    affineLine p v 0 = p := by
  funext j
  simp [affineLine_apply]

/-- The affine line passing through `p` at parameter `0` and `q` at parameter `r` (for `r ≠ 0`). -/
def lineThrough {F : Type*} [Field F] {m : ℕ} (p q : Fin m → F) (r : F) (t : F) : Fin m → F :=
  affineLine p (fun j ↦ r⁻¹ * (q j - p j)) t

/-- Expression of `PaperLib.MvPolynomial.lineThrough` via `PaperLib.MvPolynomial.affineLine`. -/
theorem lineThrough_eq_affineLine {F : Type*} [Field F] {m : ℕ} (p q : Fin m → F) (r t : F) :
    lineThrough p q r t = affineLine p (fun j ↦ r⁻¹ * (q j - p j)) t := by
  unfold lineThrough
  rfl

/-- Coordinate evaluation of `PaperLib.MvPolynomial.lineThrough`. -/
theorem lineThrough_apply {F : Type*} [Field F] {m : ℕ} (p q : Fin m → F) (r : F) (t : F)
    (j : Fin m) :
    lineThrough p q r t j = p j + t * (r⁻¹ * (q j - p j)) := by
  unfold lineThrough affineLine
  rfl

/-- At parameter `0`, `lineThrough p q r` evaluates to `p`. -/
@[simp]
theorem lineThrough_zero {F : Type*} [Field F] {m : ℕ} (p q : Fin m → F) (r : F) :
    lineThrough p q r 0 = p := by
  rw [lineThrough_eq_affineLine, affineLine_zero]

/-- For `r ≠ 0`, `lineThrough p q r` passes through `q` at parameter `r`. -/
theorem lineThrough_self_param {F : Type*} [Field F] {m : ℕ} (p q : Fin m → F) {r : F}
    (hr : r ≠ 0) :
    lineThrough p q r r = q := by
  funext j
  simp only [lineThrough_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, add_sub_cancel]

/-- For `r ≠ 0` and distinct endpoints `p ≠ q`, the parametrization `lineThrough p q r` is
injective. -/
theorem lineThrough_injective {F : Type*} [Field F] {m : ℕ} {p q : Fin m → F} {r : F}
    (hr : r ≠ 0) (hpq : p ≠ q) :
    Function.Injective (lineThrough p q r) := by
  have hex : ∃ j : Fin m, p j ≠ q j := by
    by_contra hall
    push Not at hall
    exact hpq (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hv : r⁻¹ * (q j - p j) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hr) (sub_ne_zero.mpr (Ne.symm hj))
  intro t₁ t₂ ht
  have hj_eq := congr_fun ht j
  simp only [lineThrough_apply] at hj_eq
  exact mul_right_cancel₀ hv (add_left_cancel hj_eq)

/-- The `F`-algebra homomorphism restricting `m`-variate polynomials to the affine line
`t ↦ affineLine p v t`. -/
noncomputable def restrictToLineHom {F : Type*} [CommSemiring F] {m : ℕ}
    (p v : Fin m → F) : MvPolynomial (Fin m) F →ₐ[F] F[X] :=
  aeval (fun j ↦ Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j))

/-- The univariate polynomial obtained by restricting `P : MvPolynomial (Fin m) F` to the affine
line `t ↦ affineLine p v t`. -/
noncomputable def restrictToLine {F : Type*} [CommSemiring F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (p v : Fin m → F) : F[X] :=
  restrictToLineHom p v P

/-- Application of `PaperLib.MvPolynomial.restrictToLineHom` equals `restrictToLine`. -/
@[simp]
theorem restrictToLineHom_apply {F : Type*} [CommSemiring F] {m : ℕ}
    (p v : Fin m → F) (P : MvPolynomial (Fin m) F) :
    restrictToLineHom p v P = restrictToLine P p v := by
  unfold restrictToLine
  rfl

/-- Evaluation-homomorphism characterization of `PaperLib.MvPolynomial.restrictToLine`. -/
theorem restrictToLine_eq_eval₂ {F : Type*} [CommSemiring F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine P p v =
      eval₂ Polynomial.C (fun j ↦ Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j)) P := by
  unfold restrictToLine restrictToLineHom
  rw [aeval_def]
  rfl

/-- Evaluating `restrictToLine P p v` at `t` agrees with evaluating `P` at `affineLine p v t`. -/
@[simp]
theorem eval_restrictToLine {F : Type*} [CommSemiring F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (p v : Fin m → F) (t : F) :
    (restrictToLine P p v).eval t = eval (affineLine p v t) P := by
  rw [restrictToLine_eq_eval₂]
  have hhom :
      (Polynomial.evalRingHom t)
          (eval₂ Polynomial.C
            (fun j ↦ Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j)) P) =
        eval₂ ((Polynomial.evalRingHom t).comp Polynomial.C)
          (fun j ↦ (Polynomial.evalRingHom t)
            (Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j))) P :=
    hom_eval₂ P Polynomial.C (Polynomial.evalRingHom t) _
  change (Polynomial.evalRingHom t) _ = _
  rw [hhom]
  have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
    ext r
    simp
  rw [hcomp]
  change eval _ P = _
  have harg :
      (fun j ↦
          (Polynomial.evalRingHom t) (Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j))) =
        affineLine p v t := by
    funext j
    simp only [affineLine_apply, map_add, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [harg]

/-- Restriction of the zero polynomial to any affine line is zero. -/
@[simp]
theorem restrictToLine_zero {F : Type*} [CommSemiring F] {m : ℕ} (p v : Fin m → F) :
    restrictToLine (0 : MvPolynomial (Fin m) F) p v = 0 := by
  rw [← restrictToLineHom_apply, map_zero]

/-- Restriction of the constant polynomial `1` to any affine line is `1`. -/
@[simp]
theorem restrictToLine_one {F : Type*} [CommSemiring F] {m : ℕ} (p v : Fin m → F) :
    restrictToLine (1 : MvPolynomial (Fin m) F) p v = 1 := by
  rw [← restrictToLineHom_apply, map_one]

/-- Restriction of a constant polynomial to any affine line is constant. -/
@[simp]
theorem restrictToLine_C {F : Type*} [CommSemiring F] {m : ℕ} (c : F) (p v : Fin m → F) :
    restrictToLine (C c) p v = Polynomial.C c := by
  unfold restrictToLine restrictToLineHom
  rw [aeval_C]
  rfl

/-- Restriction of a coordinate variable `X j` to an affine line. -/
@[simp]
theorem restrictToLine_X {F : Type*} [CommSemiring F] {m : ℕ} (j : Fin m) (p v : Fin m → F) :
    restrictToLine (X j) p v = Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j) := by
  unfold restrictToLine restrictToLineHom
  rw [aeval_X]

/-- Restriction to an affine line is additive. -/
@[simp]
theorem restrictToLine_add {F : Type*} [CommSemiring F] {m : ℕ}
    (P Q : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (P + Q) p v = restrictToLine P p v + restrictToLine Q p v := by
  rw [← restrictToLineHom_apply, map_add, restrictToLineHom_apply, restrictToLineHom_apply]

/-- Restriction to an affine line preserves negation. -/
@[simp]
theorem restrictToLine_neg {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (-P) p v = -restrictToLine P p v := by
  rw [← restrictToLineHom_apply, map_neg, restrictToLineHom_apply]

/-- Restriction to an affine line preserves subtraction. -/
@[simp]
theorem restrictToLine_sub {F : Type*} [CommRing F] {m : ℕ}
    (P Q : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (P - Q) p v = restrictToLine P p v - restrictToLine Q p v := by
  rw [← restrictToLineHom_apply, map_sub, restrictToLineHom_apply, restrictToLineHom_apply]

/-- Restriction to an affine line is multiplicative. -/
@[simp]
theorem restrictToLine_mul {F : Type*} [CommSemiring F] {m : ℕ}
    (P Q : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (P * Q) p v = restrictToLine P p v * restrictToLine Q p v := by
  rw [← restrictToLineHom_apply, map_mul, restrictToLineHom_apply, restrictToLineHom_apply]

/-- Restriction to an affine line commutes with scalar multiplication. -/
@[simp]
theorem restrictToLine_smul {F : Type*} [CommSemiring F] {m : ℕ}
    (c : F) (P : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (c • P) p v = c • restrictToLine P p v := by
  rw [← restrictToLineHom_apply, map_smul, restrictToLineHom_apply]

/-- Restriction to an affine line commutes with powers. -/
@[simp]
theorem restrictToLine_pow {F : Type*} [CommSemiring F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (k : ℕ) (p v : Fin m → F) :
    restrictToLine (P ^ k) p v = restrictToLine P p v ^ k := by
  rw [← restrictToLineHom_apply, map_pow, restrictToLineHom_apply]

/-- Restriction to an affine line commutes with finite sums. -/
theorem restrictToLine_sum {F : Type*} [CommSemiring F] {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (∑ i ∈ s, P i) p v = ∑ i ∈ s, restrictToLine (P i) p v := by
  simp_rw [← restrictToLineHom_apply]
  exact map_sum (restrictToLineHom p v) P s

/-- Restriction to an affine line commutes with finite products. -/
theorem restrictToLine_prod {F : Type*} [CommSemiring F] {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin m) F) (p v : Fin m → F) :
    restrictToLine (∏ i ∈ s, P i) p v = ∏ i ∈ s, restrictToLine (P i) p v := by
  simp_rw [← restrictToLineHom_apply]
  exact map_prod (restrictToLineHom p v) P s

/-- Restricting a multivariate polynomial to an affine line does not increase its total degree. -/
theorem natDegree_restrictToLine_le {F : Type*} [CommSemiring F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (p v : Fin m → F) :
    (restrictToLine P p v).natDegree ≤ P.totalDegree := by
  rw [restrictToLine_eq_eval₂, eval₂_eq']
  refine le_trans (Polynomial.natDegree_sum_le P.support _) ?_
  refine Finset.sup_le fun s hs ↦ ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hterm :
      ∑ j : Fin m,
          ((Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j)) ^ s j).natDegree ≤
        s.sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      ((Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j)) ^ s j).natDegree
        ≤ s j * (Polynomial.C (p j) + Polynomial.X * Polynomial.C (v j)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ s j * 1 := Nat.mul_le_mul_left (s j) (natDegree_linear_poly_le_one (p j) (v j))
      _ = s j := Nat.mul_one (s j)
  exact le_trans hterm (Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum (fun _ k ↦ k)) hs)

/-- If each individual degree of `P` is at most `d`, then its restriction to any affine line has
degree at most `m * d`. -/
theorem natDegree_restrictToLine_le_of_degreeOf_le {F : Type*} [CommSemiring F] {m d : ℕ}
    {P : MvPolynomial (Fin m) F} (p v : Fin m → F)
    (hdeg : ∀ j : Fin m, P.degreeOf j ≤ d) :
    (restrictToLine P p v).natDegree ≤ m * d := by
  calc
    (restrictToLine P p v).natDegree ≤ P.totalDegree := natDegree_restrictToLine_le P p v
    _ ≤ ∑ j : Fin m, P.degreeOf j := totalDegree_le_sum_degreeOf_fin P
    _ ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun j _ ↦ hdeg j
    _ = m * d := by simp

end AffineLines

/-! ### 6. Schwartz–Zippel bounds for LDEs and line restrictions -/

section SchwartzZippelBounds

/-- Schwartz–Zippel agreement bound over `ℚ` for distinct low-degree extensions over a finite
field `F`. -/
theorem schwartz_zippel_lowDegreeExtension {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d m : ℕ} (e : Fin (d + 1) ↪ F) {f g : (Fin m → Fin (d + 1)) → F} (hfg : f ≠ g) :
    ((Finset.univ.filter (fun r : Fin m → F ↦
        eval r (lowDegreeExtension e f) = eval r (lowDegreeExtension e g))).card : ℚ) /
        (Fintype.card (Fin m → F) : ℚ) ≤
      (m * d : ℚ) / (Fintype.card F : ℚ) := by
  set P : MvPolynomial (Fin m) F := lowDegreeExtension e f - lowDegreeExtension e g
  have hPne : P ≠ 0 := sub_ne_zero.mpr fun h ↦ hfg (lowDegreeExtension_injective e h)
  have hSZ := _root_.MvPolynomial.schwartz_zippel_sum_degreeOf hPne
    (fun _ : Fin m ↦ (Finset.univ : Finset F))
  have hpi : Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset F)) = Finset.univ := by
    ext r
    simp
  have hfilt :
      Finset.univ.filter (fun r : Fin m → F ↦ eval r P = 0) =
        Finset.univ.filter (fun r : Fin m → F ↦
          eval r (lowDegreeExtension e f) = eval r (lowDegreeExtension e g)) := by
    ext r
    simp [P, sub_eq_zero]
  have hcard_prod :
      (∏ _ : Fin m, ((Finset.univ : Finset F).card : NNRat)) =
        (Fintype.card (Fin m → F) : NNRat) := by
    simp [Fintype.card_fin]
  have hrhs :
      (∑ i : Fin m, (P.degreeOf i / ((Finset.univ : Finset F).card : NNRat) : NNRat)) ≤
        (m * d : NNRat) / (Fintype.card F : NNRat) := by
    calc
      ∑ i : Fin m, (P.degreeOf i : NNRat) / ((Finset.univ : Finset F).card : NNRat)
        ≤ ∑ _ : Fin m, (d : NNRat) / (Fintype.card F : NNRat) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdeg : P.degreeOf i ≤ d :=
            le_trans (degreeOf_sub_le i _ _)
              (max_le (degreeOf_lowDegreeExtension_le e f i)
                (degreeOf_lowDegreeExtension_le e g i))
          have hdeg' : (P.degreeOf i : NNRat) ≤ (d : NNRat) := by exact_mod_cast hdeg
          simpa [Finset.card_univ] using div_le_div_of_nonneg_right hdeg' (by positivity)
      _ = (m * d : NNRat) / (Fintype.card F : NNRat) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hnn :
      ((Finset.univ.filter (fun r : Fin m → F ↦
          eval r (lowDegreeExtension e f) =
            eval r (lowDegreeExtension e g))).card : NNRat) /
          (Fintype.card (Fin m → F) : NNRat) ≤
        (m * d : NNRat) / (Fintype.card F : NNRat) := by
    rw [hpi, hfilt, hcard_prod] at hSZ
    exact le_trans hSZ hrhs
  exact_mod_cast hnn

/-- Schwartz–Zippel agreement bound over `ℝ` for distinct low-degree extensions over a finite
field `F`. -/
theorem schwartz_zippel_lowDegreeExtension_real {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d m : ℕ} (e : Fin (d + 1) ↪ F) {f g : (Fin m → Fin (d + 1)) → F} (hfg : f ≠ g) :
    ((Finset.univ.filter (fun r : Fin m → F ↦
        eval r (lowDegreeExtension e f) = eval r (lowDegreeExtension e g))).card : ℝ) /
        (Fintype.card (Fin m → F) : ℝ) ≤
      (m * d : ℝ) / (Fintype.card F : ℝ) := by
  have hq := (Rat.cast_le (K := ℝ)).mpr (schwartz_zippel_lowDegreeExtension e hfg)
  push_cast at hq
  exact hq

/-- Two distinct univariate polynomials over an integral domain of degree at most `D` can agree on
at most `D` points of any finite set `S`. -/
theorem card_filter_eval_eq_le_of_natDegree_le {F : Type*} [CommRing F] [IsDomain F]
    [DecidableEq F] {g₁ g₂ : F[X]} {D : ℕ} (hne : g₁ ≠ g₂)
    (h₁ : g₁.natDegree ≤ D) (h₂ : g₂.natDegree ≤ D) (S : Finset F) :
    (S.filter (fun t ↦ g₁.eval t = g₂.eval t)).card ≤ D := by
  set q : F[X] := g₁ - g₂
  have hqne : q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : S.filter (fun t ↦ g₁.eval t = g₂.eval t) ⊆ q.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hqne, Polynomial.IsRoot.def]
    simp [q, ht.2]
  calc
    (S.filter (fun t ↦ g₁.eval t = g₂.eval t)).card
      ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ max g₁.natDegree g₂.natDegree := Polynomial.natDegree_sub_le g₁ g₂
    _ ≤ D := max_le h₁ h₂

end SchwartzZippelBounds

end PaperLib.MvPolynomial
