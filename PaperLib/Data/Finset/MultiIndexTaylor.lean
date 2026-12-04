/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Data.Finset.MultiIndexOrder
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Multivariate Taylor Polynomial Basis Vectors

This module constructs normalized finite-dimensional multivariate Taylor polynomial basis maps
`MultiIndex.taylorBasis` (lexicographically ordered) and `MultiIndex.taylorBasisExt`
(graded-lexicographically ordered) on `EuclideanSpace ℝ (Fin d)`, together with their values at
the origin, global $C^n$-smoothness, Borel measurability, exponential $\ell_1$ and $\ell_2$ norm
bounds on $\ell_q$-balls, prefix consistency across degrees, and a concrete unit-sphere example.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MultiIndex.taylorBasis`: lexicographically ordered normalized Taylor monomial basis map
  $Q_p(\nu)_m = \nu^{\alpha(m)} / \alpha(m)!$ on `EuclideanSpace ℝ (Fin d)`.
* `MultiIndex.taylorBasisExt`: graded-lexicographically ordered normalized Taylor monomial basis
  map $Q^{\mathrm{ext}}_m(\nu)_i = \nu^{\alpha(i)} / \alpha(i)!$ on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `MultiIndex.taylorBasis_def`, `MultiIndex.taylorBasis_apply`,
  `MultiIndex.taylorBasis_zero_eq_single_zero`, `MultiIndex.taylorBasis_apply_zero`,
  `MultiIndex.contDiff_taylorBasis`, `MultiIndex.continuous_taylorBasis`,
  `MultiIndex.measurable_taylorBasis`: defining formula, origin values, global smoothness,
  continuity, and Borel measurability of `MultiIndex.taylorBasis`.
* `MultiIndex.taylorBasis_l1_le_of_le`, `MultiIndex.taylorBasis_l1_le`,
  `MultiIndex.taylorBasis_l2_sq_le`: exponential $\ell_1$ and squared $\ell_2$ norm bounds on
  $\ell_q$-balls for `MultiIndex.taylorBasis`.
* `MultiIndex.taylorBasisExt_def`, `MultiIndex.taylorBasisExt_apply`,
  `MultiIndex.taylorBasisExt_zero_eq_single_zero`, `MultiIndex.taylorBasisExt_apply_zero`,
  `MultiIndex.contDiff_taylorBasisExt`, `MultiIndex.continuous_taylorBasisExt`,
  `MultiIndex.measurable_taylorBasisExt`, `MultiIndex.taylorBasisExt_l1_le_of_le`,
  `MultiIndex.taylorBasisExt_l1_le`, `MultiIndex.taylorBasisExt_l2_sq_le`,
  `MultiIndex.taylorBasisExt_prefix_eq`: analogous regularity, norm bounds, and degree-prefix
  compatibility for `MultiIndex.taylorBasisExt`.
* `MultiIndex.taylorBasis_unit_sphere_two_witness`: unit $\ell_2$-sphere evaluation example on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, varieties, and algorithms - an introduction to
  computational algebraic geometry and commutative algebra*][coxlittleoshea1997] (1997),
  Undergraduate Texts in Mathematics, Ch. 2, §2, ISBN 978-0-387-94680-1.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Classics in Mathematics, Ch. 1, §1.1,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.

## Tags

multi-index, Taylor polynomial, lexicographic order, graded lexicographic order, exponential bound
-/

public section

namespace MultiIndex

open Finset
open scoped ContDiff ENNReal

section TaylorBasis

private lemma taylorMap_apply_zero {d k p : ℕ}
    (e : Fin k ≃ {α : MultiIndex d // α.degree ≤ p})
    (hk : 0 < k) (h0 : (e ⟨0, hk⟩).1 = 0) (ν : EuclideanSpace ℝ (Fin d)) :
    (WithLp.toLp 2 fun m ↦ monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)) ⟨0, hk⟩ = 1 := by
  simp [h0]

private lemma taylorMap_zero_eq_single_zero {d k p : ℕ}
    (e : Fin k ≃ {α : MultiIndex d // α.degree ≤ p})
    (hk : 0 < k) (h0 : (e ⟨0, hk⟩).1 = 0) :
    (WithLp.toLp 2 fun m ↦
      monomial (0 : EuclideanSpace ℝ (Fin d)).ofLp (e m).1 / ((e m).1.factorial : ℝ)) =
      EuclideanSpace.single ⟨0, hk⟩ 1 := by
  ext m
  change (WithLp.toLp 2 fun m ↦
    monomial (0 : EuclideanSpace ℝ (Fin d)).ofLp (e m).1 / ((e m).1.factorial : ℝ)).ofLp m =
    (EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ)).ofLp m
  rw [WithLp.ofLp_toLp]
  simp only [EuclideanSpace.single, PiLp.single_apply]
  by_cases hm : m = ⟨0, hk⟩
  · subst hm
    simp [h0]
  · have hne : (e m).1 ≠ 0 := by
      intro heq
      apply hm
      apply e.injective
      ext : 1
      exact heq.trans h0.symm
    simp [hm, monomial_zero_left, hne, WithLp.ofLp_zero]

private lemma contDiff_taylorMap {d k p : ℕ} {n : WithTop ℕ∞}
    (e : Fin k ≃ {α : MultiIndex d // α.degree ≤ p}) :
    ContDiff ℝ n (fun ν : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun m ↦ monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)) := by
  have hpi : ContDiff ℝ n (fun ν : EuclideanSpace ℝ (Fin d) ↦
      fun m ↦ monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)) :=
    contDiff_pi.mpr fun m ↦ (contDiff_monomial_euclideanSpace (e m).1).div_const _
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.contDiff.comp hpi

private lemma taylorMap_l1_le_of_le {d k p : ℕ}
    (e : Fin k ≃ {α : MultiIndex d // α.degree ≤ p})
    {q : ℝ≥0∞} (hq : 0 < q) {r : ℝ} {ν : EuclideanSpace ℝ (Fin d)}
    (hν : Convex.lpNorm q ν ≤ r) :
    Convex.lpNorm 1 (WithLp.toLp 2 fun m ↦
      monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)) ≤ Real.exp (d * r) := by
  rw [Convex.lpNorm_one_eq]
  have hsum : (∑ m : Fin k,
      |(WithLp.toLp 2 fun m ↦ monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)) m|) =
      ∑ α ∈ degreeLeFinset d p, monomial (fun i ↦ |ν i|) α / (α.factorial : ℝ) := by
    refine Finset.sum_bij (fun m _ ↦ (e m).1)
      (fun m _ ↦ mem_degreeLeFinset_iff.mpr (e m).2)
      (fun m₁ _ m₂ _ h ↦ e.injective (Subtype.ext h))
      (fun α hα ↦ ⟨e.symm ⟨α, mem_degreeLeFinset_iff.mp hα⟩, mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨α, mem_degreeLeFinset_iff.mp hα⟩)⟩)
      fun m _ ↦ ?_
    change |monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)| = _
    rw [abs_div, abs_of_pos (a := ((e m).1.factorial : ℝ)) (cast_factorial_pos (e m).1)]
    congr 1
    simp only [monomial_def, Finset.abs_prod, abs_pow]
  rw [hsum]
  refine (sum_monomial_div_factorial_degreeLe_le_exp p fun i ↦ abs_nonneg (ν i)).trans ?_
  rw [Real.exp_le_exp]
  calc ∑ i : Fin d, |ν i|
      ≤ ∑ _i : Fin d, r := sum_le_sum fun i _ ↦ (Convex.abs_apply_le_lpNorm hq ν i).trans hν
    _ = (d : ℝ) * r := by simp

private lemma taylorMap_l2_sq_le {d k p : ℕ}
    (e : Fin k ≃ {α : MultiIndex d // α.degree ≤ p})
    {q : ℝ≥0∞} (hq : 0 < q) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : Convex.lpNorm q ν ≤ 1) :
    ‖WithLp.toLp 2 fun m ↦ monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)‖ ^ 2 ≤
      Real.exp d := by
  rw [EuclideanSpace.norm_sq_eq]
  let v : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun m ↦ monomial ν.ofLp (e m).1 / ((e m).1.factorial : ℝ)
  have hcoord : ∀ m : Fin k, ‖v.ofLp m‖ ≤ 1 := fun m ↦ by
    dsimp only [v]
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_div,
      abs_of_pos (a := ((e m).1.factorial : ℝ)) (cast_factorial_pos (e m).1),
      div_le_one (cast_factorial_pos _)]
    calc |monomial ν.ofLp (e m).1|
        = ∏ i : Fin d, |ν i| ^ (e m).1 i := by
          simp only [monomial_def, Finset.abs_prod, abs_pow]
      _ ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦
          pow_le_one₀ (abs_nonneg _) ((Convex.abs_apply_le_lpNorm hq ν i).trans hν)
      _ ≤ ((e m).1.factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (factorial_pos (e m).1)
  calc ∑ m : Fin k, ‖v.ofLp m‖ ^ 2
      ≤ ∑ m : Fin k, |v m| := by
        refine sum_le_sum fun m _ ↦ ?_
        have h1 : ‖v.ofLp m‖ = |v m| := Real.norm_eq_abs _
        rw [h1, sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (h1 ▸ hcoord m)
    _ = Convex.lpNorm 1 v := (Convex.lpNorm_one_eq v).symm
    _ ≤ Real.exp d := by simpa [v] using taylorMap_l1_le_of_le e hq hν

/-- Normalized multivariate Taylor monomial basis vector in lexicographic order of degree at most
$p$: coordinate $m$ equals $\nu^{\alpha(m)} / \alpha(m)!$. -/
noncomputable def taylorBasis {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) :=
  WithLp.toLp 2 fun m ↦
    monomial ν.ofLp (equivLexDegreeLe d p m).1 / ((equivLexDegreeLe d p m).1.factorial : ℝ)

/-- Defining formula for `MultiIndex.taylorBasis`. -/
theorem taylorBasis_def {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    taylorBasis p ν = WithLp.toLp 2 fun m ↦
      monomial ν.ofLp (equivLexDegreeLe d p m).1 / ((equivLexDegreeLe d p m).1.factorial : ℝ) := by
  rfl

/-- Coordinate evaluation formula for `MultiIndex.taylorBasis`. -/
@[simp, grind =]
theorem taylorBasis_apply {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (m : Fin (Nat.choose (d + p) p)) :
    taylorBasis p ν m =
      monomial ν.ofLp (equivLexDegreeLe d p m).1 / ((equivLexDegreeLe d p m).1.factorial : ℝ) := by
  rfl

/-- At the origin $0 \in \mathbb{R}^d$, `MultiIndex.taylorBasis p 0` equals the $0$-th standard
basis vector. -/
theorem taylorBasis_zero_eq_single_zero {d : ℕ} (p : ℕ) :
    taylorBasis p (0 : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩ 1 := by
  rw [taylorBasis_def]
  exact taylorMap_zero_eq_single_zero (equivLexDegreeLe d p)
    (Nat.choose_pos (Nat.le_add_left p d)) (equivLexDegreeLe_zero d p)

/-- The $0$-th coordinate of `MultiIndex.taylorBasis p ν` is identically $1$. -/
@[grind =]
theorem taylorBasis_apply_zero {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    taylorBasis p ν ⟨0, Nat.choose_pos (Nat.le_add_left p d)⟩ = 1 := by
  rw [taylorBasis_def]
  exact taylorMap_apply_zero (equivLexDegreeLe d p)
    (Nat.choose_pos (Nat.le_add_left p d)) (equivLexDegreeLe_zero d p) ν

/-- Global $C^n$-smoothness of `MultiIndex.taylorBasis p`. -/
@[fun_prop]
theorem contDiff_taylorBasis {d : ℕ} (p : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (taylorBasis (d := d) p) := by
  have heq : taylorBasis (d := d) p = fun ν ↦ WithLp.toLp 2 fun m ↦
      monomial ν.ofLp (equivLexDegreeLe d p m).1 /
        ((equivLexDegreeLe d p m).1.factorial : ℝ) :=
    funext (taylorBasis_def p)
  rw [heq]
  exact contDiff_taylorMap (equivLexDegreeLe d p)

/-- Continuity of `MultiIndex.taylorBasis p`. -/
@[fun_prop]
theorem continuous_taylorBasis {d : ℕ} (p : ℕ) :
    Continuous (taylorBasis (d := d) p) :=
  (contDiff_taylorBasis p (n := 0)).continuous

/-- Borel measurability of `MultiIndex.taylorBasis p`. -/
@[fun_prop]
theorem measurable_taylorBasis {d : ℕ} (p : ℕ) :
    Measurable (taylorBasis (d := d) p) :=
  (continuous_taylorBasis p).measurable

/-- Exponential $\ell_1$ norm bound for `MultiIndex.taylorBasis p ν` on an $\ell_q$-ball of
radius $r$: if `Convex.lpNorm q ν ≤ r`, then `Convex.lpNorm 1 (taylorBasis p ν) ≤ Real.exp (d * r)`.
-/
theorem taylorBasis_l1_le_of_le {d p : ℕ} {q : ℝ≥0∞} (hq : 0 < q) {r : ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ r) :
    Convex.lpNorm 1 (taylorBasis p ν) ≤ Real.exp (d * r) := by
  rw [taylorBasis_def]
  exact taylorMap_l1_le_of_le (equivLexDegreeLe d p) hq hν

/-- Exponential $\ell_1$ norm bound for `MultiIndex.taylorBasis p ν` on the unit $\ell_q$-ball. -/
theorem taylorBasis_l1_le {d p : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ 1) :
    Convex.lpNorm 1 (taylorBasis p ν) ≤ Real.exp d := by
  simpa using taylorBasis_l1_le_of_le hq hν

/-- Exponential squared $\ell_2$ norm bound for `MultiIndex.taylorBasis p ν` on the unit
$\ell_q$-ball. -/
theorem taylorBasis_l2_sq_le {d p : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ 1) :
    ‖taylorBasis p ν‖ ^ 2 ≤ Real.exp d := by
  rw [taylorBasis_def]
  exact taylorMap_l2_sq_le (equivLexDegreeLe d p) hq hν

/-- Extended multivariate Taylor monomial basis vector in graded-lexicographic order of degree
at most $m$: coordinate $i$ equals $\nu^{\alpha(i)} / \alpha(i)!$. -/
noncomputable def taylorBasisExt {d : ℕ} (m : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + m) m)) :=
  WithLp.toLp 2 fun i ↦
    monomial ν.ofLp (equivGrlexDegreeLe d m i).1 / ((equivGrlexDegreeLe d m i).1.factorial : ℝ)

/-- Defining formula for `MultiIndex.taylorBasisExt`. -/
theorem taylorBasisExt_def {d : ℕ} (m : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    taylorBasisExt m ν = WithLp.toLp 2 fun i ↦
      monomial ν.ofLp (equivGrlexDegreeLe d m i).1 /
        ((equivGrlexDegreeLe d m i).1.factorial : ℝ) := by
  rfl

/-- Coordinate evaluation formula for `MultiIndex.taylorBasisExt`. -/
@[simp, grind =]
theorem taylorBasisExt_apply {d : ℕ} (m : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (i : Fin (Nat.choose (d + m) m)) :
    taylorBasisExt m ν i =
      monomial ν.ofLp (equivGrlexDegreeLe d m i).1 /
        ((equivGrlexDegreeLe d m i).1.factorial : ℝ) := by
  rfl

/-- At the origin $0 \in \mathbb{R}^d$, `MultiIndex.taylorBasisExt m 0` equals the $0$-th standard
basis vector. -/
theorem taylorBasisExt_zero_eq_single_zero {d : ℕ} (m : ℕ) :
    taylorBasisExt m (0 : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨0, Nat.choose_pos (Nat.le_add_left m d)⟩ 1 := by
  rw [taylorBasisExt_def]
  exact taylorMap_zero_eq_single_zero (equivGrlexDegreeLe d m)
    (Nat.choose_pos (Nat.le_add_left m d)) (equivGrlexDegreeLe_zero d m)

/-- The $0$-th coordinate of `MultiIndex.taylorBasisExt m ν` is identically $1$. -/
@[grind =]
theorem taylorBasisExt_apply_zero {d : ℕ} (m : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    taylorBasisExt m ν ⟨0, Nat.choose_pos (Nat.le_add_left m d)⟩ = 1 := by
  rw [taylorBasisExt_def]
  exact taylorMap_apply_zero (equivGrlexDegreeLe d m)
    (Nat.choose_pos (Nat.le_add_left m d)) (equivGrlexDegreeLe_zero d m) ν

/-- Global $C^n$-smoothness of `MultiIndex.taylorBasisExt m`. -/
@[fun_prop]
theorem contDiff_taylorBasisExt {d : ℕ} (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (taylorBasisExt (d := d) m) := by
  have heq : taylorBasisExt (d := d) m = fun ν ↦ WithLp.toLp 2 fun i ↦
      monomial ν.ofLp (equivGrlexDegreeLe d m i).1 /
        ((equivGrlexDegreeLe d m i).1.factorial : ℝ) :=
    funext (taylorBasisExt_def m)
  rw [heq]
  exact contDiff_taylorMap (equivGrlexDegreeLe d m)

/-- Continuity of `MultiIndex.taylorBasisExt m`. -/
@[fun_prop]
theorem continuous_taylorBasisExt {d : ℕ} (m : ℕ) :
    Continuous (taylorBasisExt (d := d) m) :=
  (contDiff_taylorBasisExt m (n := 0)).continuous

/-- Borel measurability of `MultiIndex.taylorBasisExt m`. -/
@[fun_prop]
theorem measurable_taylorBasisExt {d : ℕ} (m : ℕ) :
    Measurable (taylorBasisExt (d := d) m) :=
  (continuous_taylorBasisExt m).measurable

/-- Exponential $\ell_1$ norm bound for `MultiIndex.taylorBasisExt m ν` on an $\ell_q$-ball of
radius $r$. -/
theorem taylorBasisExt_l1_le_of_le {d m : ℕ} {q : ℝ≥0∞} (hq : 0 < q) {r : ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ r) :
    Convex.lpNorm 1 (taylorBasisExt m ν) ≤ Real.exp (d * r) := by
  rw [taylorBasisExt_def]
  exact taylorMap_l1_le_of_le (equivGrlexDegreeLe d m) hq hν

/-- Exponential $\ell_1$ norm bound for `MultiIndex.taylorBasisExt m ν` on the unit
$\ell_q$-ball. -/
theorem taylorBasisExt_l1_le {d m : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ 1) :
    Convex.lpNorm 1 (taylorBasisExt m ν) ≤ Real.exp d := by
  simpa using taylorBasisExt_l1_le_of_le hq hν

/-- Exponential squared $\ell_2$ norm bound for `MultiIndex.taylorBasisExt m ν` on the unit
$\ell_q$-ball. -/
theorem taylorBasisExt_l2_sq_le {d m : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ 1) :
    ‖taylorBasisExt m ν‖ ^ 2 ≤ Real.exp d := by
  rw [taylorBasisExt_def]
  exact taylorMap_l2_sq_le (equivGrlexDegreeLe d m) hq hν

/-- Prefix consistency of `MultiIndex.taylorBasisExt`: for $m_1 \le m_2$, the first
$\binom{d + m_1}{m_1}$ coordinates of `taylorBasisExt m₂ ν` agree identically with
`taylorBasisExt m₁ ν`. -/
theorem taylorBasisExt_prefix_eq {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (ν : EuclideanSpace ℝ (Fin d)) (j : Fin (Nat.choose (d + m₁) m₁)) :
    taylorBasisExt m₂ ν (Fin.castLE (choose_add_le_choose_add hm) j) =
      taylorBasisExt m₁ ν j := by
  simp only [taylorBasisExt_apply, equivGrlexDegreeLe_castLE hm j]

/-- Concrete unit-sphere example for `MultiIndex.taylorBasis` on `EuclideanSpace ℝ (Fin 2)` at
$\nu = (3/5, 4/5)$: $\nu$ lies on the unit $\ell_2$-sphere, `taylorBasis 2 ν` is nonzero, and
`‖taylorBasis 2 ν‖ ^ 2 ≤ Real.exp 2`. -/
theorem taylorBasis_unit_sphere_two_witness :
    let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    Convex.lpNorm 2 ν = 1 ∧ taylorBasis 2 ν ≠ 0 ∧ ‖taylorBasis 2 ν‖ ^ 2 ≤ Real.exp 2 := by
  intro ν
  have hnorm : Convex.lpNorm 2 ν = 1 := by
    rw [Convex.lpNorm_two_eq]
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ν.ofLp 0 = 3 / 5 := rfl
      have h1 : ν.ofLp 1 = 4 / 5 := rfl
      rw [h0, h1]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ν])
  have hne : taylorBasis 2 ν ≠ 0 := by
    intro heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin (Nat.choose (2 + 2) 2)) ↦
      u ⟨0, Nat.choose_pos (Nat.le_add_left 2 2)⟩) heq
    rw [taylorBasis_apply_zero] at h0
    norm_num at h0
  exact ⟨hnorm, hne, taylorBasis_l2_sq_le (by norm_num) hnorm.le⟩

end TaylorBasis

end MultiIndex
