module

public import PaperLib.Algebra.Polynomial.DividedDifference

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Divided-Difference Algebra and Popoviciu Higher-Order Convexity

This module develops the algebraic calculus of scalar Lagrange divided differences
(`Lagrange.dividedDiff`) over arbitrary fields—low-order evaluations, linearity, affine node
rescaling, polynomial coefficient extraction and degree-vanishing, Newton's interpolation remainder
identity, and the anchor-slope reduction—and builds on it the theory of Popoviciu higher-order
convexity and concavity (`PaperLib.Convex.IsConvexOfOrderOn`,
`PaperLib.Convex.IsConcaveOfOrderOn`) for real functions on subsets of `ℝ`. All results are proved
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Convex.IsConvexOfOrderOn`: Popoviciu `n`-convexity of `f : ℝ → ℝ` on a subset `s ⊆ ℝ`
  via nonnegativity of `(n + 2)`-node divided differences.
* `PaperLib.Convex.IsConcaveOfOrderOn`: Popoviciu `n`-concavity of `f : ℝ → ℝ` on a subset `s ⊆ ℝ`
  via nonpositivity of `(n + 2)`-node divided differences.

## Main results

* `PaperLib.Lagrange.dividedDiff_empty`, `PaperLib.Lagrange.dividedDiff_single`,
  `PaperLib.Lagrange.dividedDiff_pair`: low-order evaluations for `Lagrange.dividedDiff`.
* `PaperLib.Lagrange.dividedDiff_polynomial_eq_coeff`,
  `PaperLib.Lagrange.dividedDiff_polynomial_eq_zero_of_natDegree_lt`,
  `PaperLib.Lagrange.dividedDiff_pow_self_eq_one`,
  `PaperLib.Lagrange.dividedDiff_pow_eq_zero_of_lt`: polynomial coefficient identification,
  polynomial vanishing below the node order, and leading-monomial normalization.
* `PaperLib.Lagrange.interpolate_cons_eq_add_C_mul_nodal`,
  `PaperLib.Lagrange.eval_sub_interpolate_eq_dividedDiff_mul_prod`,
  `PaperLib.Lagrange.dividedDiff_cons_eq_dividedDiff_slope`: Newton's divided-difference polynomial
  step, Newton's interpolation remainder identity, and the anchor-slope divided-difference
  reduction.
* `PaperLib.Convex.isConvexOfOrderOn_iff_strictMono`,
  `PaperLib.Convex.isConcaveOfOrderOn_iff_strictMono`,
  `PaperLib.Convex.isConvexOfOrderOn_iff_dividedDiff_init_le_tail`,
  `PaperLib.Convex.isConvexOfOrderOn_succ_iff_slope`: strictly increasing node characterizations,
  adjacent divided-difference monotonicity, and Popoviciu's inductive anchor-slope
  characterization.
* `PaperLib.Convex.IsConvexOfOrderOn.mono`, `PaperLib.Convex.isConvexOfOrderOn_const`,
  `PaperLib.Convex.isConvexOfOrderOn_zero`, `PaperLib.Convex.IsConvexOfOrderOn.add`,
  `PaperLib.Convex.IsConvexOfOrderOn.smul`, `PaperLib.Convex.IsConvexOfOrderOn.const_mul`,
  `PaperLib.Convex.IsConvexOfOrderOn.comp_affine_pos`,
  `PaperLib.Convex.IsConvexOfOrderOn.comp_affine_neg_of_odd`,
  `PaperLib.Convex.IsConvexOfOrderOn.comp_affine_neg_of_even`,
  `PaperLib.Convex.isConvexOfOrderOn_of_tendsto`: convex-cone operations, parity-governed affine
  precomposition, and closure under pointwise limits.
* `PaperLib.Convex.isConvexOfOrderOn_zero_iff_monotoneOn`,
  `PaperLib.Convex.isConcaveOfOrderOn_zero_iff_antitoneOn`,
  `PaperLib.Convex.isConvexOfOrderOn_one_iff_convexOn`,
  `PaperLib.Convex.isConcaveOfOrderOn_one_iff_concaveOn`: exact equivalence with
  `MonotoneOn`/`AntitoneOn` at `n = 0` and `ConvexOn`/`ConcaveOn` at `n = 1` on convex sets.
* `PaperLib.Convex.isConvexOfOrderOn_polynomial_of_natDegree_le`,
  `PaperLib.Convex.isConcaveOfOrderOn_polynomial_of_natDegree_le`,
  `PaperLib.Convex.isConvexOfOrderOn_pow_of_le`, `PaperLib.Convex.isConcaveOfOrderOn_pow_of_le`,
  `PaperLib.Convex.isConvexOfOrderOn_pow_succ`,
  `PaperLib.Convex.not_isConcaveOfOrderOn_pow_succ_Icc`,
  `PaperLib.Convex.isConvexOfOrderOn_of_contDiff_iteratedDeriv_nonneg`,
  `PaperLib.Convex.isConvexOfOrderOn_open_iff_iteratedDeriv_nonneg`,
  `PaperLib.Convex.isConcaveOfOrderOn_open_iff_iteratedDeriv_nonpos`: polynomial vanishing, sharp
  monomial witnesses, Newton-interpolant crossing inequalities, and $C^{n+1}$ derivative
  characterizations via Rolle's theorem and the Hermite--Genocchi simplex identity.

## References

* M. Bessenyei and Zs. Páles, *Characterization of higher-order monotonicity via integral
  inequalities*, Proc. Roy. Soc. Edinburgh Sect. A 140 (2010), no. 4, 723–736,
  doi:10.1017/s0308210509001188.
* R. Farwig and D. Zwick, *Some divided difference inequalities for $n$-convex functions*,
  J. Math. Anal. Appl. 108 (1985), no. 2, 430–437, doi:10.1016/0022-247x(85)90036-8.
* T. Trif, *On the stability of a functional equation deriving from an inequality of Popoviciu for
  convex functions*, J. Math. Anal. Appl. 272 (2002), no. 2, 604–616,
  doi:10.1016/s0022-247x(02)00181-6.
* M. Kuczma, *An Introduction to the Theory of Functional Equations and Inequalities*, 2nd ed.,
  Birkhäuser, Basel, 2009, doi:10.1007/978-3-7643-8749-5.
-/

public section

open Finset Filter Polynomial Set
open scoped Topology

private lemma injective_cons_of_ne {α : Type*} {m : ℕ} {x : α} {y : Fin m → α}
    (hy : Function.Injective y) (hx : ∀ i, x ≠ y i) :
    Function.Injective (Fin.cons x y : Fin (m + 1) → α) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => exact (hx j' hij).elim
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact (hx i' hij.symm).elim
    | succ j' => exact congrArg Fin.succ (hy hij)

namespace PaperLib.Lagrange

open _root_.Lagrange

section AlgebraAndNewton

variable {F : Type*} [Field F]

/-- On the empty node tuple `Fin 0 → F`, `Lagrange.dividedDiff` vanishes. -/
theorem dividedDiff_empty (x : Fin 0 → F) (f : F → F) : dividedDiff x f = 0 := by
  simp [dividedDiff_apply]

/-- On a single node `x : Fin 1 → F`, `Lagrange.dividedDiff` evaluates `f` at `x 0`. -/
theorem dividedDiff_single (x : Fin 1 → F) (f : F → F) : dividedDiff x f = f (x 0) := by
  simp [dividedDiff_apply]

/-- On a pair of distinct nodes `x : Fin 2 → F` (`x 0 ≠ x 1`), `Lagrange.dividedDiff x f` equals
the secant slope `(f (x 1) - f (x 0)) / (x 1 - x 0)`. -/
theorem dividedDiff_pair {x : Fin 2 → F} (hx : x 0 ≠ x 1) (f : F → F) :
    dividedDiff x f = (f (x 1) - f (x 0)) / (x 1 - x 0) := by
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hx.symm]
  have hrec := sub_mul_dividedDiff_tail_init (m := 0) hx_inj f
  rw [show Fin.last 1 = (1 : Fin 2) from rfl, dividedDiff_single (Fin.tail x) f,
    dividedDiff_single (Fin.init x) f] at hrec
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hx.symm) (by rw [mul_comm]; exact hrec)

private theorem dividedDiff_congr {m : ℕ} {x : Fin m → F} {f g : F → F}
    (h : ∀ i, f (x i) = g (x i)) : dividedDiff x f = dividedDiff x g := by
  rw [dividedDiff_apply, dividedDiff_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

private theorem dividedDiff_zero {m : ℕ} (x : Fin m → F) : dividedDiff x (0 : F → F) = 0 := by
  simp [dividedDiff_apply]

private theorem dividedDiff_const {m : ℕ} {x : Fin m → F} (hm : 2 ≤ m) (hx : Function.Injective x)
    (c : F) : dividedDiff x (fun _ ↦ c) = 0 := by
  rw [dividedDiff_eq_coeff_interpolate hx (fun _ ↦ c)]
  have hdeg : (C c : Polynomial F).degree < #(Finset.univ : Finset (Fin m)) := by
    refine Polynomial.degree_C_le.trans_lt ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [← WithBot.coe_zero, Nat.cast_withBot, WithBot.coe_lt_coe]; omega
  have hinterp : C c = interpolate Finset.univ x ((fun _ ↦ c) ∘ x) := by
    simpa [Function.comp_def] using eq_interpolate hx.injOn hdeg
  rw [← hinterp, Polynomial.coeff_C_of_ne_zero (by omega)]

private theorem dividedDiff_add {m : ℕ} (x : Fin m → F) (f g : F → F) :
    dividedDiff x (f + g) = dividedDiff x f + dividedDiff x g := by
  simp only [dividedDiff_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dividedDiff_neg {m : ℕ} (x : Fin m → F) (f : F → F) :
    dividedDiff x (-f) = -dividedDiff x f := by
  simp only [dividedDiff_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem dividedDiff_sub {m : ℕ} (x : Fin m → F) (f g : F → F) :
    dividedDiff x (f - g) = dividedDiff x f - dividedDiff x g := by
  rw [sub_eq_add_neg, dividedDiff_add, dividedDiff_neg, sub_eq_add_neg]

private theorem dividedDiff_const_mul {m : ℕ} (x : Fin m → F) (c : F) (f : F → F) :
    dividedDiff x (fun t ↦ c * f t) = c * dividedDiff x f := by
  rw [dividedDiff_apply, dividedDiff_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem dividedDiff_smul {m : ℕ} (x : Fin m → F) (c : F) (f : F → F) :
    dividedDiff x (c • f) = c * dividedDiff x f :=
  dividedDiff_const_mul x c f

private theorem dividedDiff_comp_affine {m : ℕ} {a b : F} (hm : 1 ≤ m) (hb : b ≠ 0)
    (x : Fin m → F) (f : F → F) :
    dividedDiff x (fun t ↦ f (a + b * t)) =
      b ^ (m - 1) * dividedDiff (fun i ↦ a + b * x i) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Nat.add_sub_cancel_left, dividedDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ∀ j : Fin (1 + k), (a + b * x i) - (a + b * x j) = b * (x i - x j) := fun _ ↦ by
    ring
  have hcard : #((Finset.univ : Finset (Fin (1 + k))).erase i) = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have hprod : ∏ j ∈ (Finset.univ : Finset (Fin (1 + k))).erase i,
        ((a + b * x i) - (a + b * x j))⁻¹ =
      (b⁻¹) ^ k * ∏ j ∈ (Finset.univ : Finset (Fin (1 + k))).erase i, (x i - x j)⁻¹ := by
    simp_rw [hsub, mul_inv]; rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hprod]
  calc f (a + b * x i) * ∏ j ∈ (Finset.univ : Finset (Fin (1 + k))).erase i, (x i - x j)⁻¹
    _ = (b ^ k * (b⁻¹) ^ k) * (f (a + b * x i) *
          ∏ j ∈ (Finset.univ : Finset (Fin (1 + k))).erase i, (x i - x j)⁻¹) := by
        rw [← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    _ = b ^ k * (f (a + b * x i) * ((b⁻¹) ^ k *
          ∏ j ∈ (Finset.univ : Finset (Fin (1 + k))).erase i, (x i - x j)⁻¹)) := by ring

/-- On an injective `(m + 1)`-tuple `x : Fin (m + 1) → F`, the divided difference of any
polynomial `p : F[X]` of `natDegree ≤ m` equals its `m`-th coefficient `p.coeff m`. -/
theorem dividedDiff_polynomial_eq_coeff {m : ℕ} {x : Fin (m + 1) → F} {p : Polynomial F}
    (hx : Function.Injective x) (hp : p.natDegree ≤ m) :
    dividedDiff x (fun t ↦ p.eval t) = p.coeff m := by
  rw [dividedDiff_eq_coeff_interpolate hx (fun t ↦ p.eval t), Nat.add_sub_cancel]
  have hdeg : p.degree < #(Finset.univ : Finset (Fin (m + 1))) := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  change (interpolate Finset.univ x fun i ↦ p.eval (x i)).coeff m = p.coeff m
  rw [← eq_interpolate hx.injOn hdeg]

/-- On an injective `(m + 1)`-tuple `x : Fin (m + 1) → F`, the divided difference of any
polynomial `p : F[X]` with `p.natDegree < m` vanishes. -/
theorem dividedDiff_polynomial_eq_zero_of_natDegree_lt {m : ℕ} {x : Fin (m + 1) → F}
    {p : Polynomial F} (hx : Function.Injective x) (hp : p.natDegree < m) :
    dividedDiff x (fun t ↦ p.eval t) = 0 := by
  rw [dividedDiff_polynomial_eq_coeff hx hp.le, Polynomial.coeff_eq_zero_of_natDegree_lt hp]

/-- Leading-monomial normalization: for injective `x : Fin (m + 1) → F`,
`dividedDiff x (fun t ↦ t ^ m) = 1`. -/
theorem dividedDiff_pow_self_eq_one {m : ℕ} {x : Fin (m + 1) → F} (hx : Function.Injective x) :
    dividedDiff x (fun t ↦ t ^ m) = 1 := by
  simpa using dividedDiff_polynomial_eq_coeff hx (p := X ^ m) (by simp)

/-- Vanishing on lower monomials: for injective `x : Fin (m + 1) → F` and `k < m`,
`dividedDiff x (fun t ↦ t ^ k) = 0`. -/
theorem dividedDiff_pow_eq_zero_of_lt {m k : ℕ} {x : Fin (m + 1) → F}
    (hx : Function.Injective x) (hk : k < m) : dividedDiff x (fun t ↦ t ^ k) = 0 := by
  simpa using dividedDiff_polynomial_eq_zero_of_natDegree_lt hx (p := X ^ k) (by simpa using hk)

/-- **Newton's divided-difference polynomial step:** adjoining a distinct node `x` (`∀ i, x ≠ y i`)
to an injective tuple `y : Fin m → F` updates `Lagrange.interpolate` by adding
`C (dividedDiff (Fin.cons x y) f) * Lagrange.nodal Finset.univ y`. -/
theorem interpolate_cons_eq_add_C_mul_nodal {m : ℕ} {y : Fin m → F} (hy : Function.Injective y)
    (f : F → F) {x : F} (hx : ∀ i, x ≠ y i) :
    interpolate Finset.univ (Fin.cons x y) (f ∘ Fin.cons x y) =
      interpolate Finset.univ y (f ∘ y) +
        C (dividedDiff (Fin.cons x y) f) * nodal Finset.univ y := by
  classical
  let z : Fin (m + 1) → F := Fin.cons x y
  have hz : Function.Injective z := injective_cons_of_ne hy hx
  let P : Polynomial F := interpolate Finset.univ z (f ∘ z)
  let Q : Polynomial F := interpolate Finset.univ y (f ∘ y)
  let N : Polynomial F := nodal Finset.univ y
  let c : F := dividedDiff z f
  have hP_deg : P.degree < #(Finset.univ : Finset (Fin (m + 1))) := degree_interpolate_lt _ hz.injOn
  have hQ_deg : Q.degree < #(Finset.univ : Finset (Fin m)) := degree_interpolate_lt _ hy.injOn
  have hP_coeff_gt : ∀ j > m, P.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (hP_deg.trans_le
      (by simp only [Finset.card_univ, Fintype.card_fin]; exact WithBot.coe_le_coe.mpr hj))
  have hQ_coeff_ge : ∀ j ≥ m, Q.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (hQ_deg.trans_le
      (by simp only [Finset.card_univ, Fintype.card_fin]; exact WithBot.coe_le_coe.mpr hj))
  have hN_deg : N.natDegree = m := by simp [N]
  have hdiff_coeff : ∀ j ≥ m, (P - (Q + C c * N)).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · have hPc : P.coeff m = c := (dividedDiff_eq_coeff_interpolate hz f).symm
      have hNc : N.coeff m = 1 := by rw [← hN_deg]; exact nodal_monic.coeff_natDegree
      rw [hPc, hQ_coeff_ge m le_rfl, hNc, mul_one, zero_add, sub_self]
    · rw [hP_coeff_gt j hgt, hQ_coeff_ge j hj,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hN_deg ▸ hgt), mul_zero, add_zero, sub_self]
  have hdiff_deg : (P - (Q + C c * N)).degree < #(Finset.univ : Finset (Fin m)) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Polynomial.degree_lt_iff_coeff_zero]; exact hdiff_coeff
  have hdiff_eval : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (P - (Q + C c * N)).eval (y i) = 0 := fun i hi ↦ by
    have hPi : P.eval (y i) = f (y i) :=
      eval_interpolate_at_node (f ∘ z) hz.injOn (Finset.mem_univ i.succ)
    have hQi : Q.eval (y i) = f (y i) := eval_interpolate_at_node (f ∘ y) hy.injOn hi
    simp [hPi, hQi, N, eval_nodal_at_node hi]
  exact sub_eq_zero.mp
    (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hy.injOn hdiff_deg
      hdiff_eval)

/-- **Newton interpolation remainder identity:** for an injective tuple `y : Fin m → F` and a point
`x : F` distinct from every `y i`,
`f x - (interpolate Finset.univ y (f ∘ y)).eval x = dividedDiff (Fin.cons x y) f * ∏ i, (x - y i)`.
-/
theorem eval_sub_interpolate_eq_dividedDiff_mul_prod {m : ℕ} {y : Fin m → F}
    (hy : Function.Injective y) (f : F → F) {x : F} (hx : ∀ i, x ≠ y i) :
    f x - (interpolate Finset.univ y (f ∘ y)).eval x =
      dividedDiff (Fin.cons x y) f * ∏ i : Fin m, (x - y i) := by
  classical
  let z : Fin (m + 1) → F := Fin.cons x y
  have hz : Function.Injective z := injective_cons_of_ne hy hx
  have hPx : (interpolate Finset.univ z (f ∘ z)).eval x = f x :=
    eval_interpolate_at_node (f ∘ z) hz.injOn (Finset.mem_univ (0 : Fin (m + 1)))
  have hstep := congrArg (Polynomial.eval x) (interpolate_cons_eq_add_C_mul_nodal hy f hx)
  change (interpolate Finset.univ z (f ∘ z)).eval x = _ at hstep
  rw [hPx, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_nodal] at hstep
  exact sub_eq_of_eq_add' hstep

/-- **Anchor-slope reduction:** for `1 ≤ m` and an injective `(m + 1)`-tuple `Fin.cons a z`,
`dividedDiff (Fin.cons a z) f = dividedDiff z (fun t ↦ (f t - f a) / (t - a))`. -/
theorem dividedDiff_cons_eq_dividedDiff_slope {m : ℕ} {a : F} {z : Fin m → F} (hm : 1 ≤ m)
    (hw : Function.Injective (Fin.cons a z)) (f : F → F) :
    dividedDiff (Fin.cons a z) f = dividedDiff z (fun t ↦ (f t - f a) / (t - a)) := by
  let w : Fin (m + 1) → F := Fin.cons a z
  have hconst : dividedDiff w (fun _ ↦ f a) = 0 :=
    dividedDiff_const (by omega : 2 ≤ m + 1) hw (f a)
  have hshift : dividedDiff w f = dividedDiff w (fun t ↦ f t - f a) := by
    change dividedDiff w f = dividedDiff w (f - fun _ ↦ f a)
    rw [dividedDiff_sub, hconst, sub_zero]
  change dividedDiff w f = _
  rw [hshift, dividedDiff_apply, dividedDiff_apply, Fin.sum_univ_succ]
  simp only [w, Fin.cons_zero, sub_self, zero_mul, zero_add, Fin.cons_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase i.succ,
        (z i - (Fin.cons a z : Fin (m + 1) → F) j)⁻¹ =
      (z i - a)⁻¹ * ∏ k ∈ (Finset.univ : Finset (Fin m)).erase i, (z i - z k)⁻¹ := by
    rw [← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩)]
    simp only [Fin.cons_zero]; congr 1; symm
    refine Finset.prod_bij (fun (k : Fin m) _ ↦ k.succ)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
        Finset.mem_erase.mpr ⟨Fin.succ_inj.not.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun j hj ↦ ?_) (fun _ _ ↦ by simp)
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (congrArg Fin.succ h),
        Finset.mem_univ _⟩, rfl⟩
  rw [hprod, div_eq_mul_inv, mul_assoc]

end AlgebraAndNewton

end PaperLib.Lagrange

namespace PaperLib.Convex

section BasicAndCone

/-- Popoviciu `n`-convexity of `f : ℝ → ℝ` on `s : Set ℝ`: for every injective `(n + 2)`-tuple of
nodes `x : Fin (n + 2) → ℝ` in `s`, `0 ≤ Lagrange.dividedDiff x f`. -/
@[expose]
def IsConvexOfOrderOn (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : Fin (n + 2) → ℝ, Function.Injective x → (∀ i, x i ∈ s) →
    0 ≤ _root_.Lagrange.dividedDiff x f

/-- Popoviciu `n`-concavity of `f : ℝ → ℝ` on `s : Set ℝ`: for every injective `(n + 2)`-tuple of
nodes `x : Fin (n + 2) → ℝ` in `s`, `Lagrange.dividedDiff x f ≤ 0`. -/
@[expose]
def IsConcaveOfOrderOn (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : Fin (n + 2) → ℝ, Function.Injective x → (∀ i, x i ∈ s) →
    _root_.Lagrange.dividedDiff x f ≤ 0

/-- Unapplied definitional unfolding of `PaperLib.Convex.IsConvexOfOrderOn`. -/
theorem isConvexOfOrderOn_def :
    IsConvexOfOrderOn = fun n s f ↦ ∀ x : Fin (n + 2) → ℝ, Function.Injective x →
      (∀ i, x i ∈ s) → 0 ≤ _root_.Lagrange.dividedDiff x f := rfl

/-- Unapplied definitional unfolding of `PaperLib.Convex.IsConcaveOfOrderOn`. -/
theorem isConcaveOfOrderOn_def :
    IsConcaveOfOrderOn = fun n s f ↦ ∀ x : Fin (n + 2) → ℝ, Function.Injective x →
      (∀ i, x i ∈ s) → _root_.Lagrange.dividedDiff x f ≤ 0 := rfl

/-- Pointwise divided-difference characterization of `PaperLib.Convex.IsConvexOfOrderOn`. -/
@[grind =]
theorem isConvexOfOrderOn_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConvexOfOrderOn n s f ↔ ∀ x : Fin (n + 2) → ℝ, Function.Injective x →
      (∀ i, x i ∈ s) → 0 ≤ _root_.Lagrange.dividedDiff x f := Iff.rfl

/-- Pointwise divided-difference characterization of `PaperLib.Convex.IsConcaveOfOrderOn`. -/
@[grind =]
theorem isConcaveOfOrderOn_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn n s f ↔ ∀ x : Fin (n + 2) → ℝ, Function.Injective x →
      (∀ i, x i ∈ s) → _root_.Lagrange.dividedDiff x f ≤ 0 := Iff.rfl

/-- `-f` is `n`-convex on `s` if and only if `f` is `n`-concave on `s`. -/
@[simp, grind =]
theorem isConvexOfOrderOn_neg_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConvexOfOrderOn n s (-f) ↔ IsConcaveOfOrderOn n s f := by
  simp only [isConvexOfOrderOn_iff, isConcaveOfOrderOn_iff, PaperLib.Lagrange.dividedDiff_neg,
    Left.nonneg_neg_iff]

/-- `f` is `n`-concave on `s` if and only if `-f` is `n`-convex on `s`. -/
theorem isConcaveOfOrderOn_iff_neg {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn n s f ↔ IsConvexOfOrderOn n s (-f) := isConvexOfOrderOn_neg_iff.symm

/-- `-f` is `n`-concave on `s` if and only if `f` is `n`-convex on `s`. -/
@[simp, grind =]
theorem isConcaveOfOrderOn_neg_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn n s (-f) ↔ IsConvexOfOrderOn n s f := by
  rw [isConcaveOfOrderOn_iff_neg, neg_neg]

/-- Negating an `n`-convex function yields an `n`-concave function. -/
theorem IsConvexOfOrderOn.neg {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : IsConvexOfOrderOn n s f) :
    IsConcaveOfOrderOn n s (-f) := isConcaveOfOrderOn_neg_iff.mpr hf

/-- Negating an `n`-concave function yields an `n`-convex function. -/
theorem IsConcaveOfOrderOn.neg {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : IsConcaveOfOrderOn n s f) :
    IsConvexOfOrderOn n s (-f) := isConvexOfOrderOn_neg_iff.mpr hf

/-- Characterization of `PaperLib.Convex.IsConvexOfOrderOn` via strictly increasing node tuples. -/
theorem isConvexOfOrderOn_iff_strictMono {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConvexOfOrderOn n s f ↔
      ∀ x : Fin (n + 2) → ℝ, StrictMono x → (∀ i, x i ∈ s) →
        0 ≤ _root_.Lagrange.dividedDiff x f := by
  refine ⟨fun hf x hx hxs ↦ hf x hx.injective hxs, fun hf x hx hxs ↦ ?_⟩
  let σ : Equiv.Perm (Fin (n + 2)) := Tuple.sort x
  rw [← _root_.Lagrange.dividedDiff_comp_equiv x σ f]
  exact hf (x ∘ σ) ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective))
    fun i ↦ hxs (σ i)

/-- Characterization of `PaperLib.Convex.IsConcaveOfOrderOn` via strictly increasing node tuples. -/
theorem isConcaveOfOrderOn_iff_strictMono {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn n s f ↔
      ∀ x : Fin (n + 2) → ℝ, StrictMono x → (∀ i, x i ∈ s) →
        _root_.Lagrange.dividedDiff x f ≤ 0 := by
  simp only [isConcaveOfOrderOn_iff_neg, isConvexOfOrderOn_iff_strictMono,
    PaperLib.Lagrange.dividedDiff_neg, Left.nonneg_neg_iff]

/-- Adjacent `(n + 1)`-node divided-difference monotonicity characterization of `n`-convexity. -/
theorem isConvexOfOrderOn_iff_dividedDiff_init_le_tail {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConvexOfOrderOn n s f ↔ ∀ x : Fin (n + 2) → ℝ, StrictMono x → (∀ i, x i ∈ s) →
      _root_.Lagrange.dividedDiff (Fin.init x) f ≤ _root_.Lagrange.dividedDiff (Fin.tail x) f := by
  rw [isConvexOfOrderOn_iff_strictMono]
  refine forall₃_congr fun x hx _ ↦ ?_
  have hpos : 0 < x (Fin.last (n + 1)) - x 0 := sub_pos.mpr (hx Fin.last_pos)
  have hrec := _root_.Lagrange.sub_mul_dividedDiff_tail_init hx.injective f
  exact ⟨fun h ↦ by linarith [mul_nonneg hpos.le h],
    fun h ↦ nonneg_of_mul_nonneg_right (by linarith) hpos⟩

/-- Adjacent `(n + 1)`-node divided-difference antitonicity characterization of `n`-concavity. -/
theorem isConcaveOfOrderOn_iff_dividedDiff_tail_le_init {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn n s f ↔ ∀ x : Fin (n + 2) → ℝ, StrictMono x → (∀ i, x i ∈ s) →
      _root_.Lagrange.dividedDiff (Fin.tail x) f ≤ _root_.Lagrange.dividedDiff (Fin.init x) f := by
  simp only [isConcaveOfOrderOn_iff_neg, isConvexOfOrderOn_iff_dividedDiff_init_le_tail,
    PaperLib.Lagrange.dividedDiff_neg, neg_le_neg_iff]

/-- Restriction of `PaperLib.Convex.IsConvexOfOrderOn` to a subset `t ⊆ s`. -/
theorem IsConvexOfOrderOn.mono {n : ℕ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (hts : t ⊆ s) : IsConvexOfOrderOn n t f :=
  fun x hx hxt ↦ hf x hx fun i ↦ hts (hxt i)

/-- Restriction of `PaperLib.Convex.IsConcaveOfOrderOn` to a subset `t ⊆ s`. -/
theorem IsConcaveOfOrderOn.mono {n : ℕ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (hts : t ⊆ s) : IsConcaveOfOrderOn n t f :=
  fun x hx hxt ↦ hf x hx fun i ↦ hts (hxt i)

/-- `PaperLib.Convex.IsConvexOfOrderOn` depends only on the values of `f` on `s`. -/
theorem IsConvexOfOrderOn.congr {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (hfg : Set.EqOn f g s) : IsConvexOfOrderOn n s g :=
  fun x hx hxs ↦ by
    rw [← PaperLib.Lagrange.dividedDiff_congr (fun i ↦ hfg (hxs i))]; exact hf x hx hxs

/-- `PaperLib.Convex.IsConcaveOfOrderOn` depends only on the values of `f` on `s`. -/
theorem IsConcaveOfOrderOn.congr {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (hfg : Set.EqOn f g s) : IsConcaveOfOrderOn n s g :=
  fun x hx hxs ↦ by
    rw [← PaperLib.Lagrange.dividedDiff_congr (fun i ↦ hfg (hxs i))]; exact hf x hx hxs

/-- Every constant function is `n`-convex on every subset `s ⊆ ℝ` for all `n : ℕ`. -/
@[simp]
theorem isConvexOfOrderOn_const {n : ℕ} {s : Set ℝ} (c : ℝ) :
    IsConvexOfOrderOn n s (fun _ ↦ c) :=
  fun _ hx _ ↦ by rw [PaperLib.Lagrange.dividedDiff_const (by omega : 2 ≤ n + 2) hx c]

/-- Every constant function is `n`-concave on every subset `s ⊆ ℝ` for all `n : ℕ`. -/
@[simp]
theorem isConcaveOfOrderOn_const {n : ℕ} {s : Set ℝ} (c : ℝ) :
    IsConcaveOfOrderOn n s (fun _ ↦ c) :=
  fun _ hx _ ↦ by rw [PaperLib.Lagrange.dividedDiff_const (by omega : 2 ≤ n + 2) hx c]

/-- The zero function is `n`-convex on every subset `s ⊆ ℝ`. -/
@[simp]
theorem isConvexOfOrderOn_zero {n : ℕ} {s : Set ℝ} : IsConvexOfOrderOn n s 0 :=
  isConvexOfOrderOn_const 0

/-- The zero function is `n`-concave on every subset `s ⊆ ℝ`. -/
@[simp]
theorem isConcaveOfOrderOn_zero {n : ℕ} {s : Set ℝ} : IsConcaveOfOrderOn n s 0 :=
  isConcaveOfOrderOn_const 0

/-- The sum of two `n`-convex functions on `s` is `n`-convex on `s`. -/
theorem IsConvexOfOrderOn.add {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (hg : IsConvexOfOrderOn n s g) :
    IsConvexOfOrderOn n s (f + g) :=
  fun x hx hxs ↦ by
    rw [PaperLib.Lagrange.dividedDiff_add]; exact add_nonneg (hf x hx hxs) (hg x hx hxs)

/-- The sum of two `n`-concave functions on `s` is `n`-concave on `s`. -/
theorem IsConcaveOfOrderOn.add {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (hg : IsConcaveOfOrderOn n s g) :
    IsConcaveOfOrderOn n s (f + g) :=
  fun x hx hxs ↦ by
    rw [PaperLib.Lagrange.dividedDiff_add]; exact add_nonpos (hf x hx hxs) (hg x hx hxs)

/-- Subtracting an `n`-concave function from an `n`-convex function preserves `n`-convexity. -/
theorem IsConvexOfOrderOn.sub {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (hg : IsConcaveOfOrderOn n s g) :
    IsConvexOfOrderOn n s (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Subtracting an `n`-convex function from an `n`-concave function preserves `n`-concavity. -/
theorem IsConcaveOfOrderOn.sub {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (hg : IsConvexOfOrderOn n s g) :
    IsConcaveOfOrderOn n s (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Nonnegative scalar multiplication (`fun t ↦ c * f t`) preserves `n`-convexity. -/
theorem IsConvexOfOrderOn.const_mul {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) {c : ℝ} (hc : 0 ≤ c) :
    IsConvexOfOrderOn n s (fun t ↦ c * f t) :=
  fun x hx hxs ↦ by rw [PaperLib.Lagrange.dividedDiff_const_mul]; exact mul_nonneg hc (hf x hx hxs)

/-- Nonnegative scalar multiplication (`fun t ↦ c * f t`) preserves `n`-concavity. -/
theorem IsConcaveOfOrderOn.const_mul {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) {c : ℝ} (hc : 0 ≤ c) :
    IsConcaveOfOrderOn n s (fun t ↦ c * f t) :=
  fun x hx hxs ↦ by
    rw [PaperLib.Lagrange.dividedDiff_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hf x hx hxs)

/-- Nonnegative scalar action (`c • f`) preserves `n`-convexity. -/
theorem IsConvexOfOrderOn.smul {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) {c : ℝ} (hc : 0 ≤ c) : IsConvexOfOrderOn n s (c • f) :=
  hf.const_mul hc

/-- Nonnegative scalar action (`c • f`) preserves `n`-concavity. -/
theorem IsConcaveOfOrderOn.smul {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) {c : ℝ} (hc : 0 ≤ c) : IsConcaveOfOrderOn n s (c • f) :=
  hf.const_mul hc

private lemma injective_affine_comp {m : ℕ} {a b : ℝ} (hb : b ≠ 0) {x : Fin m → ℝ}
    (hx : Function.Injective x) : Function.Injective (fun i ↦ a + b * x i) :=
  fun _ _ hij ↦ hx (mul_left_cancel₀ hb (add_left_cancel hij))

/-- Precomposition with an orientation-preserving affine map `t ↦ a + b * t` (`0 < b`) preserves
`n`-convexity. -/
theorem IsConvexOfOrderOn.comp_affine_pos {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsConvexOfOrderOn n {t | a + b * t ∈ s} (fun t ↦ f (a + b * t)) :=
  fun x hx hxs ↦ by
    rw [PaperLib.Lagrange.dividedDiff_comp_affine (by omega : 1 ≤ n + 2) hb.ne' x f]
    exact mul_nonneg (pow_nonneg hb.le (n + 1)) (hf _ (injective_affine_comp hb.ne' hx) hxs)

/-- Precomposition with an orientation-preserving affine map `t ↦ a + b * t` (`0 < b`) preserves
`n`-concavity. -/
theorem IsConcaveOfOrderOn.comp_affine_pos {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsConcaveOfOrderOn n {t | a + b * t ∈ s} (fun t ↦ f (a + b * t)) := by
  rw [isConcaveOfOrderOn_iff_neg] at hf ⊢; exact hf.comp_affine_pos a hb

/-- For odd `n`, precomposition with an orientation-reversing affine map `t ↦ a + b * t` (`b < 0`)
preserves `n`-convexity because `b ^ (n + 1) > 0`. -/
theorem IsConvexOfOrderOn.comp_affine_neg_of_odd {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (hn : Odd n) (a : ℝ) {b : ℝ} (hb : b < 0) :
    IsConvexOfOrderOn n {t | a + b * t ∈ s} (fun t ↦ f (a + b * t)) :=
  fun x hx hxs ↦ by
    rw [PaperLib.Lagrange.dividedDiff_comp_affine (by omega : 1 ≤ n + 2) hb.ne x f]
    exact mul_nonneg ((hn.add_odd odd_one).pow_nonneg b)
      (hf _ (injective_affine_comp hb.ne hx) hxs)

/-- For even `n`, precomposition with an orientation-reversing affine map `t ↦ a + b * t`
(`b < 0`) sends an `n`-convex function to an `n`-concave function because `b ^ (n + 1) < 0`. -/
theorem IsConvexOfOrderOn.comp_affine_neg_of_even {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) (hn : Even n) (a : ℝ) {b : ℝ} (hb : b < 0) :
    IsConcaveOfOrderOn n {t | a + b * t ∈ s} (fun t ↦ f (a + b * t)) :=
  fun x hx hxs ↦ by
    rw [PaperLib.Lagrange.dividedDiff_comp_affine (by omega : 1 ≤ n + 2) hb.ne x f]
    exact mul_nonpos_of_nonpos_of_nonneg ((hn.add_odd odd_one).pow_nonpos hb.le)
      (hf _ (injective_affine_comp hb.ne hx) hxs)

/-- For odd `n`, precomposition with an orientation-reversing affine map `t ↦ a + b * t` (`b < 0`)
preserves `n`-concavity. -/
theorem IsConcaveOfOrderOn.comp_affine_neg_of_odd {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (hn : Odd n) (a : ℝ) {b : ℝ} (hb : b < 0) :
    IsConcaveOfOrderOn n {t | a + b * t ∈ s} (fun t ↦ f (a + b * t)) := by
  rw [isConcaveOfOrderOn_iff_neg] at hf ⊢; exact hf.comp_affine_neg_of_odd hn a hb

/-- For even `n`, precomposition with an orientation-reversing affine map `t ↦ a + b * t`
(`b < 0`) sends an `n`-concave function to an `n`-convex function. -/
theorem IsConcaveOfOrderOn.comp_affine_neg_of_even {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn n s f) (hn : Even n) (a : ℝ) {b : ℝ} (hb : b < 0) :
    IsConvexOfOrderOn n {t | a + b * t ∈ s} (fun t ↦ f (a + b * t)) := by
  rw [← isConcaveOfOrderOn_neg_iff]; exact hf.neg.comp_affine_neg_of_even hn a hb

/-- Pointwise limits on `s` preserve Popoviciu `n`-convexity. -/
theorem isConvexOfOrderOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ} {s : Set ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ᶠ k in l, IsConvexOfOrderOn n s (F k))
    (hf : ∀ x ∈ s, Tendsto (fun k ↦ F k x) l (𝓝 (f x))) : IsConvexOfOrderOn n s f :=
  fun x hx hxs ↦ by
    have hsum : ∀ t : Finset (Fin (n + 2)),
        Tendsto (fun k ↦ ∑ i ∈ t, F k (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) l
          (𝓝 (∑ i ∈ t, f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹)) := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih => simp_rw [Finset.sum_cons]; exact ((hf (x a) (hxs a)).mul_const _).add ih
    have hlim : Tendsto (fun k ↦ _root_.Lagrange.dividedDiff x (F k)) l
        (𝓝 (_root_.Lagrange.dividedDiff x f)) := by
      simpa only [_root_.Lagrange.dividedDiff_apply] using hsum Finset.univ
    exact ge_of_tendsto hlim (hF.mono fun _ hk ↦ hk x hx hxs)

/-- Pointwise limits on `s` preserve Popoviciu `n`-concavity. -/
theorem isConcaveOfOrderOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ} {s : Set ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ᶠ k in l, IsConcaveOfOrderOn n s (F k))
    (hf : ∀ x ∈ s, Tendsto (fun k ↦ F k x) l (𝓝 (f x))) : IsConcaveOfOrderOn n s f := by
  rw [isConcaveOfOrderOn_iff_neg]
  exact isConvexOfOrderOn_of_tendsto (hF.mono fun _ hk ↦ hk.neg) fun x hx ↦ (hf x hx).neg

end BasicAndCone

section LowOrderAndSlope

/-- Popoviciu `0`-convexity on `s ⊆ ℝ` is equivalent to `MonotoneOn f s`. -/
theorem isConvexOfOrderOn_zero_iff_monotoneOn {s : Set ℝ} {f : ℝ → ℝ} :
    IsConvexOfOrderOn 0 s f ↔ MonotoneOn f s := by
  rw [isConvexOfOrderOn_iff_dividedDiff_init_le_tail]
  constructor
  · intro hf a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · let x : Fin 2 → ℝ := ![a, b]
      have hx_mono : StrictMono x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
      have hxs : ∀ i : Fin 2, x i ∈ s := fun i ↦ by fin_cases i <;> assumption
      simpa [PaperLib.Lagrange.dividedDiff_single, Fin.init, Fin.tail, x] using hf x hx_mono hxs
  · intro hf x hx hxs
    rw [PaperLib.Lagrange.dividedDiff_single, PaperLib.Lagrange.dividedDiff_single]
    exact hf (hxs 0) (hxs 1) (hx (by decide : (0 : Fin 2) < 1)).le

/-- Popoviciu `0`-concavity on `s ⊆ ℝ` is equivalent to `AntitoneOn f s`. -/
theorem isConcaveOfOrderOn_zero_iff_antitoneOn {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn 0 s f ↔ AntitoneOn f s := by
  rw [isConcaveOfOrderOn_iff_neg, isConvexOfOrderOn_zero_iff_monotoneOn]
  exact ⟨fun h _ ha _ hb hab ↦ neg_le_neg_iff.mp (h ha hb hab),
    fun h _ ha _ hb hab ↦ neg_le_neg (h ha hb hab)⟩

/-- On a convex subset `s ⊆ ℝ`, Popoviciu `1`-convexity is equivalent to `ConvexOn ℝ s f`. -/
theorem isConvexOfOrderOn_one_iff_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s) :
    IsConvexOfOrderOn 1 s f ↔ ConvexOn ℝ s f := by
  rw [isConvexOfOrderOn_iff_dividedDiff_init_le_tail, convexOn_iff_slope_mono_adjacent]
  constructor
  · intro hf
    refine ⟨hs, fun a b c ha hc hab hbc ↦ ?_⟩
    have hb : b ∈ s := hs.ordConnected.out ha hc ⟨hab.le, hbc.le⟩
    let x : Fin 3 → ℝ := ![a, b, c]
    have hx_mono : StrictMono x := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact hab
      · exact hab.trans hbc
      · exact (hij.not_ge (by decide)).elim
      · exact (lt_irrefl _ hij).elim
      · exact hbc
      · exact (hij.not_ge (by decide)).elim
      · exact (hij.not_ge (by decide)).elim
      · exact (lt_irrefl _ hij).elim
    have hxs : ∀ i : Fin 3, x i ∈ s := fun i ↦ by fin_cases i <;> assumption
    have hstep := hf x hx_mono hxs
    rwa [PaperLib.Lagrange.dividedDiff_pair (x := Fin.init x) hab.ne f,
      PaperLib.Lagrange.dividedDiff_pair (x := Fin.tail x) hbc.ne f] at hstep
  · rintro ⟨_, hslope⟩ x hx hxs
    have h01 : x 0 < x 1 := hx (by decide : (0 : Fin 3) < 1)
    have h12 : x 1 < x 2 := hx (by decide : (1 : Fin 3) < 2)
    rw [PaperLib.Lagrange.dividedDiff_pair (x := Fin.init x) h01.ne f,
      PaperLib.Lagrange.dividedDiff_pair (x := Fin.tail x) h12.ne f]
    exact hslope (hxs 0) (hxs 2) h01 h12

/-- On a convex subset `s ⊆ ℝ`, Popoviciu `1`-concavity is equivalent to `ConcaveOn ℝ s f`. -/
theorem isConcaveOfOrderOn_one_iff_concaveOn {s : Set ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s) :
    IsConcaveOfOrderOn 1 s f ↔ ConcaveOn ℝ s f := by
  rw [isConcaveOfOrderOn_iff_neg, isConvexOfOrderOn_one_iff_convexOn hs, neg_convexOn_iff]

/-- If `f` is `(n + 1)`-convex on `s` and `a ∈ s`, the secant slope `t ↦ (f t - f a) / (t - a)`
is `n`-convex on `s \ {a}`. -/
theorem IsConvexOfOrderOn.slope {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn (n + 1) s f) {a : ℝ} (ha : a ∈ s) :
    IsConvexOfOrderOn n (s \ {a}) (fun t ↦ (f t - f a) / (t - a)) :=
  fun z hz hzs ↦ by
    have hw_inj : Function.Injective (Fin.cons a z : Fin (n + 3) → ℝ) :=
      injective_cons_of_ne hz fun i h ↦ (hzs i).2 h.symm
    have hws : ∀ i : Fin (n + 3), (Fin.cons a z : Fin (n + 3) → ℝ) i ∈ s := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact (hzs j).1
    rw [← PaperLib.Lagrange.dividedDiff_cons_eq_dividedDiff_slope (by omega : 1 ≤ n + 2) hw_inj f]
    exact hf (Fin.cons a z) hw_inj hws

/-- If `f` is `(n + 1)`-concave on `s` and `a ∈ s`, the secant slope `t ↦ (f t - f a) / (t - a)`
is `n`-concave on `s \ {a}`. -/
theorem IsConcaveOfOrderOn.slope {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConcaveOfOrderOn (n + 1) s f) {a : ℝ} (ha : a ∈ s) :
    IsConcaveOfOrderOn n (s \ {a}) (fun t ↦ (f t - f a) / (t - a)) := by
  have hneg := hf.neg.slope ha
  have heq : (fun t : ℝ ↦ ((-f) t - (-f) a) / (t - a)) = -(fun t : ℝ ↦ (f t - f a) / (t - a)) := by
    ext t; simp only [Pi.neg_apply]; ring
  rwa [heq, isConvexOfOrderOn_neg_iff] at hneg

/-- **Popoviciu's inductive anchor-slope characterization:** `f` is `(n + 1)`-convex on `s` if and
only if for every `a ∈ s`, the secant slope `t ↦ (f t - f a) / (t - a)` is `n`-convex on
`s \ {a}`. -/
theorem isConvexOfOrderOn_succ_iff_slope {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConvexOfOrderOn (n + 1) s f ↔
      ∀ a ∈ s, IsConvexOfOrderOn n (s \ {a}) (fun t ↦ (f t - f a) / (t - a)) := by
  refine ⟨fun hf _ ha ↦ hf.slope ha, fun h w hw hws ↦ ?_⟩
  have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
  rw [← hcons, PaperLib.Lagrange.dividedDiff_cons_eq_dividedDiff_slope (by omega : 1 ≤ n + 2)
    (hcons.symm ▸ hw) f]
  exact h (w 0) (hws 0) (Fin.tail w) (hw.comp (Fin.succ_injective _))
    fun i ↦ ⟨hws i.succ, hw.ne (Fin.succ_ne_zero i)⟩

/-- **Popoviciu's inductive anchor-slope characterization for concavity:** `f` is `(n + 1)`-concave
on `s` if and only if for every `a ∈ s`, `t ↦ (f t - f a) / (t - a)` is `n`-concave on `s \ {a}`.
-/
theorem isConcaveOfOrderOn_succ_iff_slope {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsConcaveOfOrderOn (n + 1) s f ↔
      ∀ a ∈ s, IsConcaveOfOrderOn n (s \ {a}) (fun t ↦ (f t - f a) / (t - a)) := by
  refine ⟨fun hf _ ha ↦ hf.slope ha, fun h ↦ ?_⟩
  rw [isConcaveOfOrderOn_iff_neg, isConvexOfOrderOn_succ_iff_slope]
  intro a ha
  have heq : (fun t : ℝ ↦ ((-f) t - (-f) a) / (t - a)) = -(fun t : ℝ ↦ (f t - f a) / (t - a)) := by
    ext t; simp only [Pi.neg_apply]; ring
  rw [heq, isConvexOfOrderOn_neg_iff]; exact h a ha

/-- **Newton interpolant lower bound for `n`-convex functions:** if `f` is `n`-convex on `s`,
`y : Fin (n + 1) → ℝ` is an injective tuple in `s`, `x ∈ s` is distinct from every `y i`, and
`0 ≤ ∏ i, (x - y i)`, then `(Lagrange.interpolate Finset.univ y (f ∘ y)).eval x ≤ f x`. -/
theorem IsConvexOfOrderOn.interpolate_eval_le_of_prod_nonneg {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) {y : Fin (n + 1) → ℝ} (hy : Function.Injective y)
    (hys : ∀ i, y i ∈ s) {x : ℝ} (hxs : x ∈ s) (hx : ∀ i, x ≠ y i)
    (hprod : 0 ≤ ∏ i : Fin (n + 1), (x - y i)) :
    (_root_.Lagrange.interpolate Finset.univ y (f ∘ y)).eval x ≤ f x := by
  have hz_inj : Function.Injective (Fin.cons x y : Fin (n + 2) → ℝ) := injective_cons_of_ne hy hx
  have hzs : ∀ i : Fin (n + 2), (Fin.cons x y : Fin (n + 2) → ℝ) i ∈ s := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hxs
    | succ j => exact hys j
  have hrem := PaperLib.Lagrange.eval_sub_interpolate_eq_dividedDiff_mul_prod hy f hx
  exact sub_nonneg.mp (hrem ▸ mul_nonneg (hf (Fin.cons x y) hz_inj hzs) hprod)

/-- **Newton interpolant upper bound for `n`-convex functions:** if `f` is `n`-convex on `s`,
`y : Fin (n + 1) → ℝ` is an injective tuple in `s`, `x ∈ s` is distinct from every `y i`, and
`∏ i, (x - y i) ≤ 0`, then `f x ≤ (Lagrange.interpolate Finset.univ y (f ∘ y)).eval x`. -/
theorem IsConvexOfOrderOn.le_interpolate_eval_of_prod_nonpos {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConvexOfOrderOn n s f) {y : Fin (n + 1) → ℝ} (hy : Function.Injective y)
    (hys : ∀ i, y i ∈ s) {x : ℝ} (hxs : x ∈ s) (hx : ∀ i, x ≠ y i)
    (hprod : (∏ i : Fin (n + 1), (x - y i)) ≤ 0) :
    f x ≤ (_root_.Lagrange.interpolate Finset.univ y (f ∘ y)).eval x := by
  have hz_inj : Function.Injective (Fin.cons x y : Fin (n + 2) → ℝ) := injective_cons_of_ne hy hx
  have hzs : ∀ i : Fin (n + 2), (Fin.cons x y : Fin (n + 2) → ℝ) i ∈ s := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hxs
    | succ j => exact hys j
  have hrem := PaperLib.Lagrange.eval_sub_interpolate_eq_dividedDiff_mul_prod hy f hx
  exact sub_nonpos.mp (hrem ▸ mul_nonpos_of_nonneg_of_nonpos (hf (Fin.cons x y) hz_inj hzs) hprod)

end LowOrderAndSlope

section PolynomialsAndSmoothCriteria

/-- Every real polynomial `p : ℝ[X]` of degree `p.natDegree ≤ n` is `n`-convex on any `s ⊆ ℝ`. -/
theorem isConvexOfOrderOn_polynomial_of_natDegree_le {n : ℕ} {p : Polynomial ℝ} (s : Set ℝ)
    (hp : p.natDegree ≤ n) : IsConvexOfOrderOn n s (fun t ↦ p.eval t) :=
  fun _ hx _ ↦ by
    rw [PaperLib.Lagrange.dividedDiff_polynomial_eq_zero_of_natDegree_lt hx (Nat.lt_succ_of_le hp)]

/-- Every real polynomial `p : ℝ[X]` of degree `p.natDegree ≤ n` is `n`-concave on any `s ⊆ ℝ`. -/
theorem isConcaveOfOrderOn_polynomial_of_natDegree_le {n : ℕ} {p : Polynomial ℝ} (s : Set ℝ)
    (hp : p.natDegree ≤ n) : IsConcaveOfOrderOn n s (fun t ↦ p.eval t) :=
  fun _ hx _ ↦ by
    rw [PaperLib.Lagrange.dividedDiff_polynomial_eq_zero_of_natDegree_lt hx (Nat.lt_succ_of_le hp)]

/-- Every monomial `x ↦ x ^ k` with `k ≤ n` is `n`-convex on any `s ⊆ ℝ`. -/
theorem isConvexOfOrderOn_pow_of_le {k n : ℕ} (hk : k ≤ n) (s : Set ℝ) :
    IsConvexOfOrderOn n s (fun x ↦ x ^ k) := by
  simpa using isConvexOfOrderOn_polynomial_of_natDegree_le s (p := X ^ k) (by simpa using hk)

/-- Every monomial `x ↦ x ^ k` with `k ≤ n` is `n`-concave on any `s ⊆ ℝ`. -/
theorem isConcaveOfOrderOn_pow_of_le {k n : ℕ} (hk : k ≤ n) (s : Set ℝ) :
    IsConcaveOfOrderOn n s (fun x ↦ x ^ k) := by
  simpa using isConcaveOfOrderOn_polynomial_of_natDegree_le s (p := X ^ k) (by simpa using hk)

/-- Sharp monomial witness: `x ↦ x ^ (n + 1)` is `n`-convex on `Set.univ` (and hence on every
subset of `ℝ`), with constant divided difference `1`. -/
theorem isConvexOfOrderOn_pow_succ (n : ℕ) :
    IsConvexOfOrderOn n Set.univ (fun x : ℝ ↦ x ^ (n + 1)) :=
  fun _ hx _ ↦ by rw [PaperLib.Lagrange.dividedDiff_pow_self_eq_one hx]; exact zero_le_one

/-- Sharpness / non-tautology witness: on any nondegenerate compact interval `Set.Icc a b`
(`a < b`), the critical monomial `x ↦ x ^ (n + 1)` is NOT `n`-concave. -/
theorem not_isConcaveOfOrderOn_pow_succ_Icc {n : ℕ} {a b : ℝ} (hab : a < b) :
    ¬IsConcaveOfOrderOn n (Set.Icc a b) (fun x : ℝ ↦ x ^ (n + 1)) := by
  intro hconc
  have hstep_pos : 0 < (b - a) / (n + 1 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
  let x : Fin (n + 2) → ℝ := fun i ↦ a + (i : ℕ) * ((b - a) / (n + 1 : ℝ))
  have hx_mono : StrictMono x := fun i j hij ↦ by
    dsimp only [x]; linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) hstep_pos]
  have hxs : ∀ i : Fin (n + 2), x i ∈ Set.Icc a b := fun i ↦ by
    dsimp only [x]
    have hi_le : ((i : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hmul_le : ((i : ℕ) : ℝ) * ((b - a) / (n + 1 : ℝ)) ≤ b - a :=
      (mul_le_mul_of_nonneg_right hi_le hstep_pos.le).trans_eq (mul_div_cancel₀ _ (by positivity))
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (i : ℕ)) hstep_pos.le], by linarith⟩
  have hle := hconc x hx_mono.injective hxs
  rw [PaperLib.Lagrange.dividedDiff_pow_self_eq_one hx_mono.injective] at hle
  linarith

/-- **Global $C^{n+1}$ Rolle criterion for `n`-convexity:** if `f : ℝ → ℝ` is $C^{n+1}$ and
`0 ≤ iteratedDeriv (n + 1) f x` for all `x ∈ convexHull ℝ s`, then `f` is `n`-convex on `s`. -/
theorem isConvexOfOrderOn_of_contDiff_iteratedDeriv_nonneg {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hderiv : ∀ x ∈ convexHull ℝ s, 0 ≤ iteratedDeriv (n + 1) f x) :
    IsConvexOfOrderOn n s f := by
  rw [isConvexOfOrderOn_iff_strictMono]
  intro x hx hxs
  obtain ⟨ξ, hξ, hrolle⟩ := _root_.Lagrange.exists_iteratedDeriv_eq_factorial_mul_dividedDiff hx hf
  have hξ_mem : ξ ∈ convexHull ℝ s :=
    (convex_convexHull ℝ s).ordConnected.out (subset_convexHull ℝ s (hxs 0))
      (subset_convexHull ℝ s (hxs (Fin.last (n + 1)))) hξ
  exact nonneg_of_mul_nonneg_left (hrolle.symm ▸ hderiv ξ hξ_mem)
    (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))

/-- **Global $C^{n+1}$ Rolle criterion for `n`-concavity:** if `f : ℝ → ℝ` is $C^{n+1}$ and
`iteratedDeriv (n + 1) f x ≤ 0` for all `x ∈ convexHull ℝ s`, then `f` is `n`-concave on `s`. -/
theorem isConcaveOfOrderOn_of_contDiff_iteratedDeriv_nonpos {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hderiv : ∀ x ∈ convexHull ℝ s, iteratedDeriv (n + 1) f x ≤ 0) :
    IsConcaveOfOrderOn n s f := by
  rw [isConcaveOfOrderOn_iff_neg]
  refine isConvexOfOrderOn_of_contDiff_iteratedDeriv_nonneg hf.neg fun x hx ↦ ?_
  rw [iteratedDeriv_neg]; exact neg_nonneg.mpr (hderiv x hx)

private lemma continuousOn_iteratedDeriv_of_isOpen {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U) : ContinuousOn (iteratedDeriv m f) U :=
  (ContDiffOn.continuousOn_iteratedDerivWithin (𝕜 := ℝ) hf le_rfl hU_open.uniqueDiffOn).congr
    fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm

/-- **Exact $C^{n+1}$ derivative characterization on convex open sets:** for an open convex set
`U ⊆ ℝ` and `f ∈ C^{n+1}(U, ℝ)`, `f` is `n`-convex on `U` if and only if
`0 ≤ iteratedDeriv (n + 1) f x` for all `x ∈ U`. -/
theorem isConvexOfOrderOn_open_iff_iteratedDeriv_nonneg {n : ℕ} {U : Set ℝ} {f : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    IsConvexOfOrderOn n U f ↔ ∀ x ∈ U, 0 ≤ iteratedDeriv (n + 1) f x := by
  have hcont : ContinuousOn (iteratedDeriv (n + 1) f) U :=
    continuousOn_iteratedDeriv_of_isOpen hU_open hf
  constructor
  · intro hf_conv t htU
    by_contra ht_neg
    have ht_lt : iteratedDeriv (n + 1) f t < 0 := lt_of_not_ge ht_neg
    let c : ℝ := iteratedDeriv (n + 1) f t / 2
    have hc_neg : c < 0 := div_neg_of_neg_of_pos ht_lt two_pos
    have htc : iteratedDeriv (n + 1) f t < c :=
      (lt_div_iff₀ two_pos).mpr (by linarith [ht_lt])
    have hnhds_lt : {y : ℝ | iteratedDeriv (n + 1) f y < c} ∈ 𝓝 t :=
      (hcont.continuousAt (hU_open.mem_nhds htU)).tendsto (Iio_mem_nhds htc)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds htU) hnhds_lt)
    have hstep_pos : 0 < δ / (2 * (n + 2 : ℝ)) := by positivity
    let x : Fin (n + 2) → ℝ := fun i ↦ t + (i : ℕ) * (δ / (2 * (n + 2 : ℝ)))
    have hx_mono : StrictMono x := fun i j hij ↦ by
      dsimp only [x]; linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) hstep_pos]
    have hx_Icc : ∀ i : Fin (n + 2), x i ∈ Set.Icc t (t + δ / 2) := fun i ↦ by
      dsimp only [x]
      have hi_le : ((i : ℕ) : ℝ) ≤ n + 2 := by exact_mod_cast i.isLt.le
      have hmul_le : ((i : ℕ) : ℝ) * (δ / (2 * (n + 2 : ℝ))) ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_right hi_le hstep_pos.le).trans_eq (by field_simp)
      exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (i : ℕ)) hstep_pos.le], by linarith⟩
    have hIcc_ball : Set.Icc t (t + δ / 2) ⊆ Metric.ball t δ := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    have hxU : ∀ i : Fin (n + 2), x i ∈ U := fun i ↦ (hball (hIcc_ball (hx_Icc i))).1
    have hconv_ball : convexHull ℝ (Set.range x) ⊆ Metric.ball t δ :=
      ((convex_Icc t (t + δ / 2)).convexHull_subset_iff.mpr
        (Set.range_subset_iff.mpr hx_Icc)).trans hIcc_ball
    have hnonneg : 0 ≤ _root_.Lagrange.dividedDiff x f := hf_conv x hx_mono.injective hxU
    rw [_root_.Lagrange.dividedDiff_eq_hermiteGenocchi hU_open hU_conv hf hxU hx_mono.injective,
      _root_.Lagrange.hermiteGenocchi_apply, _root_.Lagrange.simplexAverage_apply] at hnonneg
    have hupp : ∫ u in TauCeti.fullSimplex (n + 1),
          iteratedDeriv (n + 1) f (_root_.Lagrange.simplexBarycenter x u) ≤
        ∫ _ in TauCeti.fullSimplex (n + 1), c :=
      MeasureTheory.setIntegral_mono_on
        (_root_.Lagrange.integrableOn_comp_simplexBarycenter
          (hcont.mono (hconv_ball.trans fun _ hy ↦ (hball hy).1)))
        (MeasureTheory.integrableOn_const
          (TauCeti.isCompact_fullSimplex (n + 1)).measure_lt_top.ne)
        (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet
        fun u hu ↦
          (hball (hconv_ball (_root_.Lagrange.simplexBarycenter_mem_convexHull x hu))).2.le
    have hconst_int : (∫ _ in TauCeti.fullSimplex (n + 1), c) =
        (((n + 1).factorial : ℝ)⁻¹) * c := by simp
    have hfac_inv_pos : (0 : ℝ) < ((n + 1).factorial : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
    linarith [mul_neg_of_pos_of_neg hfac_inv_pos hc_neg]
  · intro hderiv x hx hxU
    have hconvU : convexHull ℝ (Set.range x) ⊆ U :=
      hU_conv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hxU)
    rw [_root_.Lagrange.dividedDiff_eq_hermiteGenocchi hU_open hU_conv hf hxU hx,
      _root_.Lagrange.hermiteGenocchi_apply, _root_.Lagrange.simplexAverage_apply]
    exact MeasureTheory.setIntegral_nonneg (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet
      fun u hu ↦ hderiv _ (hconvU (_root_.Lagrange.simplexBarycenter_mem_convexHull x hu))

/-- **Exact $C^{n+1}$ derivative characterization of `n`-concavity on convex open sets:** for an
open convex set `U ⊆ ℝ` and `f ∈ C^{n+1}(U, ℝ)`, `f` is `n`-concave on `U` if and only if
`iteratedDeriv (n + 1) f x ≤ 0` for all `x ∈ U`. -/
theorem isConcaveOfOrderOn_open_iff_iteratedDeriv_nonpos {n : ℕ} {U : Set ℝ} {f : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    IsConcaveOfOrderOn n U f ↔ ∀ x ∈ U, iteratedDeriv (n + 1) f x ≤ 0 := by
  rw [isConcaveOfOrderOn_iff_neg]
  change IsConvexOfOrderOn n U (fun x ↦ -f x) ↔ _
  rw [isConvexOfOrderOn_open_iff_iteratedDeriv_nonneg hU_open hU_conv hf.neg]
  simp only [show (fun x ↦ -f x) = -f from rfl, iteratedDeriv_neg, Left.nonneg_neg_iff]

end PolynomialsAndSmoothCriteria

end PaperLib.Convex
