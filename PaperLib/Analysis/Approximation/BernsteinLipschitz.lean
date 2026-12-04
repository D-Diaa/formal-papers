module

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Bernstein Approximation for Lipschitz and Bounded Functions

Explicit polynomial realizations, Shisha–Mond Lipschitz and Popoviciu modulus-of-continuity
estimates, and the Gzyl–Palacios quantitative Weierstrass theorem on `[0, 1]` via Bernstein
polynomials under standard Lean axioms.

Given `f : C([0, 1], ℝ)`, the `n`-th Bernstein polynomial `bernsteinApproxPoly n f ∈ ℝ[X]` has
degree at most `n` and evaluates on `[0, 1]` to `bernsteinPosLinearMap n f`. Using the second
central moment `x (1 - x) / n` from `PaperLib.Analysis.Approximation.Korovkin`, we prove:
- Popoviciu's modulus bound `|B_n f x - f x| ≤ (3 / 2) ω_f(1 / √n)` for `n ≥ 1`;
- the sharp Lipschitz rate `|B_n f x - f x| ≤ C / (2 √n)` for `C`-Lipschitz `f` and `n ≥ 1`;
- the uniform bound `|B_n f x - f x| ≤ 2 B` for `B`-bounded `f`;
- the Gzyl–Palacios uniform polynomial approximation bound
  `|B_N f x - f x| ≤ (C / 2 + 2 B) √(log N / N)` for all `N ≥ 2` (splitting `N = 2` via exact
  degree-2 expansion and cubic optimization, and `N ≥ 3` via `exp 1 < 3 ≤ N`), together with
  polynomial existence corollaries on `unitInterval` and `Set.Icc (0 : ℝ) 1`, a nontrivial
  witness on `x ↦ x ^ 2`, and a sharpness disproof at degree `N = 1`.

## Main declarations

- `Approximation.bernsteinApproxPoly`, `Approximation.bernsteinApproxPoly_def`,
  `Approximation.eval_bernsteinApproxPoly_eq`, `Approximation.natDegree_bernsteinApproxPoly_le`.
- `Approximation.modulusOfContinuity_le_mul_of_lipschitz`,
  `Approximation.abs_bernsteinPosLinearMap_sub_le_popoviciu`,
  `Approximation.abs_bernsteinPosLinearMap_sub_le_lipschitz`,
  `Approximation.abs_bernsteinPosLinearMap_sub_le_lipschitzWith`,
  `Approximation.abs_bernsteinPosLinearMap_sub_le_bound`.
- `Approximation.abs_bernsteinPosLinearMap_sub_le_gzylPalacios`,
  `Approximation.exists_polynomial_approx_lipschitz_bounded`,
  `Approximation.exists_polynomial_approx_lipschitz_bounded_on`,
  `Approximation.exists_polynomial_approx_lipschitzOnWith`.
- `Approximation.exists_nontrivial_bernsteinLipschitz_witness`,
  `Approximation.not_exists_gzylPalacios_poly_one`,
  `Approximation.not_exists_gzylPalacios_poly_one_on`.
-/

public section

open scoped unitInterval Polynomial NNReal

namespace Approximation

section BernsteinPoly

/-- The `n`-th Bernstein polynomial associated with `f : C(unitInterval, ℝ)` in `ℝ[X]`. -/
noncomputable def bernsteinApproxPoly (n : ℕ) (f : C(unitInterval, ℝ)) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k

/-- Definitional equation for `Approximation.bernsteinApproxPoly`. -/
lemma bernsteinApproxPoly_def (n : ℕ) (f : C(unitInterval, ℝ)) :
    bernsteinApproxPoly n f =
      ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k := by
  rfl

/-- Pointwise evaluation of `bernsteinApproxPoly n f` agrees with `bernsteinPosLinearMap n f`. -/
@[simp, grind =]
theorem eval_bernsteinApproxPoly_eq (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    (bernsteinApproxPoly n f).eval (x : ℝ) = bernsteinPosLinearMap n f x := by
  rw [bernsteinApproxPoly_def, Polynomial.eval_finsetSum, bernsteinPosLinearMap_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  simp [bernstein_apply, bernsteinPolynomial]

/-- Endpoint evaluation of `bernsteinApproxPoly n f` at `0`. -/
theorem eval_bernsteinApproxPoly_zero (n : ℕ) (f : C(unitInterval, ℝ)) :
    (bernsteinApproxPoly n f).eval 0 = f 0 := by
  have h := eval_bernsteinApproxPoly_eq n f 0
  rw [show ((0 : unitInterval) : ℝ) = 0 from rfl] at h
  rw [h, bernsteinPosLinearMap_def]
  exact bernsteinApproximation.apply_zero n f

/-- Endpoint evaluation of `bernsteinApproxPoly n f` at `1` for `n ≠ 0`. -/
theorem eval_bernsteinApproxPoly_one {n : ℕ} (hn : n ≠ 0) (f : C(unitInterval, ℝ)) :
    (bernsteinApproxPoly n f).eval 1 = f 1 := by
  have h := eval_bernsteinApproxPoly_eq n f 1
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl] at h
  rw [h, bernsteinPosLinearMap_def]
  exact bernsteinApproximation.apply_one hn f

/-- Bernstein approximation of a constant function is the constant polynomial. -/
theorem bernsteinApproxPoly_const (n : ℕ) (c : ℝ) :
    bernsteinApproxPoly n (.const unitInterval c) = Polynomial.C c := by
  rw [bernsteinApproxPoly_def]
  simp only [ContinuousMap.const_apply, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (bernsteinPolynomial ℝ n), bernsteinPolynomial.sum, mul_one]

/-- Additivity of `bernsteinApproxPoly n` in `f`. -/
theorem bernsteinApproxPoly_add (n : ℕ) (f g : C(unitInterval, ℝ)) :
    bernsteinApproxPoly n (f + g) = bernsteinApproxPoly n f + bernsteinApproxPoly n g := by
  simp only [bernsteinApproxPoly_def, ContinuousMap.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

/-- Real scalar homogeneity of `bernsteinApproxPoly n` in `f`. -/
theorem bernsteinApproxPoly_smul (n : ℕ) (c : ℝ) (f : C(unitInterval, ℝ)) :
    bernsteinApproxPoly n (c • f) = Polynomial.C c * bernsteinApproxPoly n f := by
  simp only [bernsteinApproxPoly_def, ContinuousMap.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    ← Finset.mul_sum]

private lemma natDegree_bernsteinPolynomial_le (n ν : ℕ) :
    (bernsteinPolynomial ℝ n ν).natDegree ≤ n := by
  by_cases hν : ν ≤ n
  · rw [bernsteinPolynomial]
    have h1 : ((n.choose ν : ℝ[X]) * Polynomial.X ^ ν).natDegree ≤ ν := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_natCast, zero_add]
      exact Polynomial.natDegree_X_pow_le ν
    have h2 : ((1 - Polynomial.X : ℝ[X]) ^ (n - ν)).natDegree ≤ n - ν := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hsub : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp
      nlinarith
    have hmul := (Polynomial.natDegree_mul_le).trans (add_le_add h1 h2)
    omega
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hν), Polynomial.natDegree_zero]
    exact Nat.zero_le n

/-- Degree bound `(bernsteinApproxPoly n f).natDegree ≤ n`. -/
theorem natDegree_bernsteinApproxPoly_le (n : ℕ) (f : C(unitInterval, ℝ)) :
    (bernsteinApproxPoly n f).natDegree ≤ n := by
  rw [bernsteinApproxPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_bernsteinPolynomial_le n k)

end BernsteinPoly

section QuantitativeRates

private lemma lipschitz_const_nonneg {f : C(unitInterval, ℝ)} {C : ℝ}
    (hf : ∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) : 0 ≤ C := by
  have h := hf 1 0
  have h01 : |(1 : ℝ) - 0| = 1 := by norm_num
  change |f 1 - f 0| ≤ C * |(1 : ℝ) - 0| at h
  rw [h01, mul_one] at h
  exact (abs_nonneg _).trans h

private lemma unitInterval_mul_one_sub_le {x : unitInterval} :
    (x : ℝ) * (1 - x) ≤ 1 / 4 := by
  have hsq : 0 ≤ (2 * (x : ℝ) - 1) ^ 2 := sq_nonneg _
  linarith

/-- Modulus of continuity majorization `ω_f(δ) ≤ C * δ` for `C`-Lipschitz `f` and `0 ≤ δ`. -/
theorem modulusOfContinuity_le_mul_of_lipschitz {f : C(unitInterval, ℝ)} {C : ℝ}
    (hf : ∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity f δ ≤ C * δ := by
  rw [Metric.modulusOfContinuity_apply]
  refine Metric.modulusOfContinuityOn_le_of_holder_nonneg (lipschitz_const_nonneg hf)
    zero_le_one (fun x _ y _ ↦ ?_) hδ |>.trans_eq (by rw [Real.rpow_one])
  simpa [Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq] using hf x y

/-- Popoviciu's quantitative estimate `|B_n f x - f x| ≤ (3 / 2) * ω_f(1 / √n)` for `1 ≤ n`. -/
theorem abs_bernsteinPosLinearMap_sub_le_popoviciu {n : ℕ} (hn : 1 ≤ n)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    |bernsteinPosLinearMap n f x - f x| ≤
      (3 / 2 : ℝ) * Metric.modulusOfContinuity f (1 / √n) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hδ : 0 < 1 / √(n : ℝ) := one_div_pos.mpr hsqrt_pos
  have hsm := PositiveLinearMap.abs_apply_sub_le_shishaMond_sqrt
    (bernsteinPosLinearMap n) f x hδ
  rw [bernsteinPosLinearMap_one, ContinuousMap.one_apply, sub_self, abs_zero, mul_zero, zero_add,
    one_mul, bernsteinPosLinearMap_centralMoment_two hn0 x] at hsm
  have hroot : Real.sqrt ((x : ℝ) * (1 - x) / n) / (1 / √(n : ℝ)) ≤ 1 / 2 := by
    rw [div_div_eq_mul_div, div_one, Real.sqrt_div (by
      have hx0 : (0 : ℝ) ≤ x := x.2.1
      have hx1 : (0 : ℝ) ≤ 1 - x := sub_nonneg.mpr x.2.2
      positivity), div_mul_cancel₀ _ hsqrt_pos.ne']
    exact (Real.sqrt_le_sqrt unitInterval_mul_one_sub_le).trans_eq (by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  refine hsm.trans (mul_le_mul_of_nonneg_right ?_ (Metric.modulusOfContinuity_nonneg f _))
  linarith

/-- Sharp Shisha–Mond Lipschitz rate `|B_n f x - f x| ≤ C / (2 * √n)` for `n ≥ 1`. -/
theorem abs_bernsteinPosLinearMap_sub_le_lipschitz {n : ℕ} (hn : 1 ≤ n)
    {f : C(unitInterval, ℝ)} {C : ℝ}
    (hf : ∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) (x : unitInterval) :
    |bernsteinPosLinearMap n f x - f x| ≤ C / (2 * √n) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hC0 : 0 ≤ C := lipschitz_const_nonneg hf
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let L := bernsteinPosLinearMap n
  let d : C(unitInterval, ℝ) :=
    ContinuousMap.restrict unitInterval (.id ℝ) - .const unitInterval (x : ℝ)
  have h1 : L (f x • (1 : C(unitInterval, ℝ))) x = f x := by
    rw [map_smul, bernsteinPosLinearMap_one]
    simp [smul_eq_mul]
  have hsub : L f x - f x = L (f - f x • 1) x := by
    rw [map_sub, ContinuousMap.sub_apply, h1]
  have hpt : |f - f x • (1 : C(unitInterval, ℝ))| ≤ C • |d| :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |f t - f x * 1| ≤ C * |(t : ℝ) - x|
      simpa using hf t x
  have hle : |L f x - f x| ≤ C * L |d| x := by
    rw [hsub]
    calc
      |L (f - f x • 1) x| ≤ L |f - f x • 1| x := L.abs_apply_le_apply_abs _ x
      _ ≤ L (C • |d|) x := L.monotone hpt x
      _ = C * L |d| x := by rw [map_smul]; rfl
  have hcs : L |d| x ≤ √(L 1 x * L.centralMoment 2 x) :=
    L.apply_abs_sub_le_sqrt_centralMoment_two x
  rw [bernsteinPosLinearMap_one, ContinuousMap.one_apply, one_mul,
    bernsteinPosLinearMap_centralMoment_two hn0 x] at hcs
  have hmom : √((x : ℝ) * (1 - x) / n) ≤ 1 / (2 * √n) := by
    have hdiv : (x : ℝ) * (1 - x) / n ≤ (1 / 4 : ℝ) / n :=
      div_le_div_of_nonneg_right unitInterval_mul_one_sub_le (Nat.cast_nonneg n)
    calc
      √((x : ℝ) * (1 - x) / n) ≤ √((1 / 4 : ℝ) / n) := Real.sqrt_le_sqrt hdiv
      _ = √(1 / (4 * (n : ℝ))) := by ring_nf
      _ = 1 / √(4 * (n : ℝ)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ = 1 / (2 * √n) := by
        rw [show (4 : ℝ) * n = 2 ^ 2 * n by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]
  calc
    |L f x - f x| ≤ C * L |d| x := hle
    _ ≤ C * √((x : ℝ) * (1 - x) / n) := mul_le_mul_of_nonneg_left hcs hC0
    _ ≤ C * (1 / (2 * √n)) := mul_le_mul_of_nonneg_left hmom hC0
    _ = C / (2 * √n) := by ring

/-- `LipschitzWith` bridge for the sharp Bernstein Lipschitz approximation rate. -/
theorem abs_bernsteinPosLinearMap_sub_le_lipschitzWith {n : ℕ} (hn : 1 ≤ n)
    {f : C(unitInterval, ℝ)} {K : ℝ≥0} (hf : LipschitzWith K f) (x : unitInterval) :
    |bernsteinPosLinearMap n f x - f x| ≤ (K : ℝ) / (2 * √n) :=
  abs_bernsteinPosLinearMap_sub_le_lipschitz hn
    (fun a b ↦ by
      simpa [Real.dist_eq, Subtype.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hf a b) x

/-- Uniform boundedness estimate `|B_n f x - f x| ≤ 2 * B` for `B`-bounded `f`. -/
theorem abs_bernsteinPosLinearMap_sub_le_bound (n : ℕ) {f : C(unitInterval, ℝ)} {B : ℝ}
    (hfB : ∀ x : unitInterval, |f x| ≤ B) (x : unitInterval) :
    |bernsteinPosLinearMap n f x - f x| ≤ 2 * B := by
  let L := bernsteinPosLinearMap n
  have hpt : |f| ≤ B • (1 : C(unitInterval, ℝ)) :=
    ContinuousMap.le_def.mpr fun t ↦ by simpa [smul_eq_mul] using hfB t
  have hL : |L f x| ≤ B := by
    calc
      |L f x| ≤ L |f| x := L.abs_apply_le_apply_abs f x
      _ ≤ L (B • 1) x := L.monotone hpt x
      _ = B := by rw [map_smul, bernsteinPosLinearMap_one]; simp [smul_eq_mul]
  calc
    |L f x - f x| ≤ |L f x| + |f x| := abs_sub _ _
    _ ≤ B + B := add_le_add hL (hfB x)
    _ = 2 * B := by ring

end QuantitativeRates

section GzylPalacios

private lemma abs_bernsteinTwo_sub_le_eight_div_twentyseven {f : C(unitInterval, ℝ)} {C : ℝ}
    (hfC : ∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) (x : unitInterval) :
    |bernsteinPosLinearMap 2 f x - f x| ≤ (8 / 27 : ℝ) * C := by
  have hC0 : 0 ≤ C := lipschitz_const_nonneg hfC
  have hprob : (∑ k : Fin 3, bernstein 2 k x) = 1 := bernstein.probability 2 x
  have hsub : bernsteinPosLinearMap 2 f x - f x =
      ∑ k : Fin 3, bernstein 2 k x * (f (bernstein.z k) - f x) := by
    rw [bernsteinPosLinearMap_apply]
    conv_lhs =>
      rhs
      rw [← one_mul (f x), ← hprob, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_abs : |bernsteinPosLinearMap 2 f x - f x| ≤
      ∑ k : Fin 3, bernstein 2 k x * (C * |(bernstein.z k : ℝ) - x|) := by
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg bernstein_nonneg]
    exact mul_le_mul_of_nonneg_left (hfC (bernstein.z k) x) bernstein_nonneg
  have hz0 : (bernstein.z (0 : Fin 3) : ℝ) = 0 := by simp [bernstein.z]
  have hz1 : (bernstein.z (1 : Fin 3) : ℝ) = 1 / 2 := by simp [bernstein.z]
  have hz2 : (bernstein.z (2 : Fin 3) : ℝ) = 1 := by simp [bernstein.z]
  have hb0 : bernstein 2 ((0 : Fin 3) : ℕ) x = (1 - (x : ℝ)) ^ 2 := by
    simp [bernstein_apply]
  have hb1 : bernstein 2 ((1 : Fin 3) : ℕ) x = 2 * (x : ℝ) * (1 - x) := by
    simp [bernstein_apply]
  have hb2 : bernstein 2 ((2 : Fin 3) : ℕ) x = (x : ℝ) ^ 2 := by
    simp [bernstein_apply]
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hexpand : ∑ k : Fin 3, bernstein 2 k x * (C * |(bernstein.z k : ℝ) - x|) =
      C * ((x : ℝ) * (1 - x) * (1 + |2 * (x : ℝ) - 1|)) := by
    rw [Fin.sum_univ_three, hb0, hb1, hb2, hz0, hz1, hz2]
    rw [zero_sub, abs_neg, abs_of_nonneg hx0, abs_of_nonneg (sub_nonneg.mpr hx1)]
    have hhalf : |(1 / 2 : ℝ) - x| = |2 * (x : ℝ) - 1| / 2 := by
      rw [show (1 / 2 : ℝ) - x = (-(2 * (x : ℝ) - 1)) / 2 by ring, abs_div, abs_neg, abs_two]
    rw [hhalf]
    ring
  set t : ℝ := |2 * (x : ℝ) - 1|
  have ht0 : 0 ≤ t := abs_nonneg _
  have hcubic : (x : ℝ) * (1 - x) * (1 + t) ≤ 8 / 27 := by
    have hxt : 4 * (x : ℝ) * (1 - x) = 1 - t ^ 2 := by
      dsimp [t]; rw [sq_abs]; ring
    have hrem : 8 / 27 - (1 - t ^ 2) * (1 + t) / 4 =
        (3 * t - 1) ^ 2 * (3 * t + 5) / 108 := by ring
    have hpos : 0 ≤ (3 * t - 1) ^ 2 * (3 * t + 5) / 108 := by positivity
    nlinarith
  exact hsum_abs.trans ((hexpand ▸ mul_le_mul_of_nonneg_left hcubic hC0).trans_eq (mul_comm _ _))

private lemma half_le_sqrt_log_two_div_two :
    (1 / 2 : ℝ) ≤ √(Real.log 2 / 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  linarith [Real.log_two_gt_d9]

/-- Gzyl–Palacios (1997) quantitative polynomial approximation rate for `N ≥ 2`. -/
theorem abs_bernsteinPosLinearMap_sub_le_gzylPalacios {N : ℕ} (hN : 2 ≤ N)
    {f : C(unitInterval, ℝ)} {B C : ℝ}
    (hfB : ∀ x : unitInterval, |f x| ≤ B)
    (hfC : ∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|)
    (x : unitInterval) :
    |bernsteinPosLinearMap N f x - f x| ≤ (C / 2 + 2 * B) * √(Real.log N / N) := by
  have hB0 : 0 ≤ B := (abs_nonneg (f x)).trans (hfB x)
  have hC0 : 0 ≤ C := lipschitz_const_nonneg hfC
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hsqrt_two : (1 / 2 : ℝ) ≤ √(Real.log (2 : ℕ) / (2 : ℕ)) := by
      simpa using half_le_sqrt_log_two_div_two
    by_cases hBC : B ≤ C / 10
    · calc
        |bernsteinPosLinearMap 2 f x - f x| ≤ 2 * B :=
          abs_bernsteinPosLinearMap_sub_le_bound 2 hfB x
        _ ≤ (1 / 5 : ℝ) * C := by linarith
        _ ≤ (C / 2 + 2 * B) * (1 / 2 : ℝ) := by linarith
        _ ≤ (C / 2 + 2 * B) * √(Real.log (2 : ℕ) / (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsqrt_two (by linarith)
    · have hBC' : C / 10 < B := lt_of_not_ge hBC
      calc
        |bernsteinPosLinearMap 2 f x - f x| ≤ (8 / 27 : ℝ) * C :=
          abs_bernsteinTwo_sub_le_eight_div_twentyseven hfC x
        _ ≤ (7 / 20 : ℝ) * C := by linarith
        _ ≤ (C / 2 + 2 * B) * (1 / 2 : ℝ) := by linarith
        _ ≤ (C / 2 + 2 * B) * √(Real.log (2 : ℕ) / (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsqrt_two (by linarith)
  · have hN_pos : (0 : ℝ) < N := by positivity
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hexp : Real.exp 1 ≤ (N : ℝ) := (Real.exp_one_lt_d9.le).trans (by linarith)
    have hlog : 1 ≤ Real.log N := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hdiv : 1 / (N : ℝ) ≤ Real.log N / N :=
      div_le_div_of_nonneg_right hlog hN_pos.le
    have hsqrt : 1 / √(N : ℝ) ≤ √(Real.log N / N) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hdiv
    have hlip := abs_bernsteinPosLinearMap_sub_le_lipschitz (by omega : 1 ≤ N) hfC x
    calc
      |bernsteinPosLinearMap N f x - f x| ≤ C / (2 * √(N : ℝ)) := hlip
      _ = (C / 2) * (1 / √(N : ℝ)) := by ring
      _ ≤ (C / 2) * √(Real.log N / N) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ ≤ (C / 2 + 2 * B) * √(Real.log N / N) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Polynomial existence form of Gzyl–Palacios (1997) on `C(unitInterval, ℝ)` for `N ≥ 2`. -/
theorem exists_polynomial_approx_lipschitz_bounded {N : ℕ} (hN : 2 ≤ N)
    {f : C(unitInterval, ℝ)} {B C : ℝ}
    (hfB : ∀ x : unitInterval, |f x| ≤ B)
    (hfC : ∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
      ∀ x : unitInterval, |p.eval (x : ℝ) - f x| ≤ (C / 2 + 2 * B) * √(Real.log N / N) :=
  ⟨bernsteinApproxPoly N f, natDegree_bernsteinApproxPoly_le N f, fun x ↦ by
    rw [eval_bernsteinApproxPoly_eq]
    exact abs_bernsteinPosLinearMap_sub_le_gzylPalacios hN hfB hfC x⟩

/-- Quantitative polynomial approximation on `Set.Icc (0 : ℝ) 1` for functions `g : ℝ → ℝ`. -/
theorem exists_polynomial_approx_lipschitz_bounded_on {N : ℕ} (hN : 2 ≤ N)
    {g : ℝ → ℝ} {B C : ℝ}
    (hgB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B)
    (hgC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x - g y| ≤ C * |x - y|) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - g x| ≤ (C / 2 + 2 * B) * √(Real.log N / N) := by
  have hC0 : 0 ≤ C := by
    have h := hgC 1 (by norm_num) 0 (by norm_num)
    rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at h
    exact (abs_nonneg _).trans h
  have hLip : LipschitzOnWith C.toNNReal g unitInterval :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal C hC0] using hgC x hx y hy
  let f : C(unitInterval, ℝ) := ⟨fun x : unitInterval ↦ g x, hLip.continuousOn.domRestrict⟩
  obtain ⟨p, hpdeg, hbound⟩ := exists_polynomial_approx_lipschitz_bounded hN
    (f := f) (fun x ↦ hgB x x.2) (fun x y ↦ hgC x x.2 y y.2)
  exact ⟨p, hpdeg, fun x hx ↦ hbound ⟨x, hx⟩⟩

/-- `LipschitzOnWith` form of quantitative polynomial approximation on `Set.Icc (0 : ℝ) 1`. -/
theorem exists_polynomial_approx_lipschitzOnWith {N : ℕ} (hN : 2 ≤ N)
    {g : ℝ → ℝ} {B : ℝ} {K : ℝ≥0}
    (hgB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B)
    (hgK : LipschitzOnWith K g (Set.Icc (0 : ℝ) 1)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |p.eval x - g x| ≤ ((K : ℝ) / 2 + 2 * B) * √(Real.log N / N) :=
  exists_polynomial_approx_lipschitz_bounded_on hN hgB fun x hx y hy ↦ by
    simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp hgK x hx y hy

end GzylPalacios

section WitnessesAndSharpness

private lemma sq_unitInterval_bound (x : unitInterval) : |(x : ℝ) ^ 2| ≤ 1 := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith

private lemma sq_unitInterval_lipschitz (x y : unitInterval) :
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| ≤ 2 * |(x : ℝ) - y| := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  rw [show (x : ℝ) ^ 2 - (y : ℝ) ^ 2 = ((x : ℝ) + y) * ((x : ℝ) - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

/-- Nontrivial witness for Gzyl–Palacios approximation using `f(x) = x ^ 2` (`B = 1`, `C = 2`). -/
theorem exists_nontrivial_bernsteinLipschitz_witness :
    ∃ (f : C(unitInterval, ℝ)) (B C : ℝ),
      0 < B ∧ 0 < C ∧ f ≠ ContinuousMap.const unitInterval (f 0) ∧
      (∀ x : unitInterval, |f x| ≤ B) ∧
      (∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) ∧
      0 < |(bernsteinApproxPoly 2 f).eval (1 / 2 : ℝ) - f ⟨1 / 2, by norm_num⟩| ∧
      ∀ N : ℕ, 2 ≤ N → ∀ x : unitInterval,
        |(bernsteinApproxPoly N f).eval (x : ℝ) - f x| ≤
          (C / 2 + 2 * B) * √(Real.log N / N) := by
  let f : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) ^ 2
  refine ⟨f, 1, 2, zero_lt_one, zero_lt_two, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h := DFunLike.congr_fun heq 1
    simp [f] at h
  · intro x; simpa [f] using sq_unitInterval_bound x
  · intro x y; simpa [f] using sq_unitInterval_lipschitz x y
  · let x₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    have hev : (bernsteinApproxPoly 2 f).eval (x₀ : ℝ) = 3 / 8 := by
      rw [eval_bernsteinApproxPoly_eq, bernsteinPosLinearMap_apply, Fin.sum_univ_three]
      simp [f, x₀, bernstein_apply, bernstein.z]
      norm_num
    have hfx : f x₀ = 1 / 4 := by simp [f, x₀]; norm_num
    change 0 < |(bernsteinApproxPoly 2 f).eval (x₀ : ℝ) - f x₀|
    rw [hev, hfx]
    norm_num
  · intro N hN x
    rw [eval_bernsteinApproxPoly_eq]
    exact abs_bernsteinPosLinearMap_sub_le_gzylPalacios hN
      (fun t ↦ by simpa [f] using sq_unitInterval_bound t)
      (fun t u ↦ by simpa [f] using sq_unitInterval_lipschitz t u) x

/-- Sharpness at `N = 1`: no degree `≤ 1` polynomial achieves the `√(log N / N)` bound for
`x ↦ x ^ 2`. -/
theorem not_exists_gzylPalacios_poly_one :
    ∃ (f : C(unitInterval, ℝ)) (B C : ℝ),
      (∀ x : unitInterval, |f x| ≤ B) ∧
      (∀ x y : unitInterval, |f x - f y| ≤ C * |(x : ℝ) - y|) ∧
      ¬ ∃ p : Polynomial ℝ, p.natDegree ≤ 1 ∧
        ∀ x : unitInterval,
          |p.eval (x : ℝ) - f x| ≤ (C / 2 + 2 * B) * √(Real.log (1 : ℕ) / (1 : ℕ)) := by
  let f : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) ^ 2
  refine ⟨f, 1, 2, fun x ↦ by simpa [f] using sq_unitInterval_bound x,
    fun x y ↦ by simpa [f] using sq_unitInterval_lipschitz x y, ?_⟩
  rintro ⟨p, hpdeg, hpbound⟩
  have hrhs : ((2 : ℝ) / 2 + 2 * 1) * √(Real.log (1 : ℕ) / (1 : ℕ)) = 0 := by simp
  have heq : ∀ x : unitInterval, p.eval (x : ℝ) = f x := fun x ↦ by
    have hx := hpbound x
    rw [hrhs, abs_nonpos_iff, sub_eq_zero] at hx
    exact hx
  have h0 : p.eval 0 = 0 := by simpa [f] using heq 0
  have h1 : p.eval 1 = 1 := by simpa [f] using heq 1
  have hhalf : p.eval (1 / 2) = 1 / 4 := by
    have h := heq ⟨1 / 2, by norm_num⟩
    rw [show f ⟨1 / 2, by norm_num⟩ = 1 / 4 by simp [f]; norm_num] at h
    exact h
  have hlin : p.eval 0 - 2 * p.eval (1 / 2) + p.eval 1 = 0 := by
    have hp := Polynomial.eq_X_add_C_of_natDegree_le_one hpdeg
    conv_lhs => rw [hp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  linarith

/-- Sharpness at `N = 1` on `Set.Icc (0 : ℝ) 1` for plain functions `g : ℝ → ℝ`. -/
theorem not_exists_gzylPalacios_poly_one_on :
    ∃ (g : ℝ → ℝ) (B C : ℝ),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x - g y| ≤ C * |x - y|) ∧
      ¬ ∃ p : Polynomial ℝ, p.natDegree ≤ 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |p.eval x - g x| ≤ (C / 2 + 2 * B) * √(Real.log (1 : ℕ) / (1 : ℕ)) := by
  obtain ⟨f, B, C, hfB, hfC, hno⟩ := not_exists_gzylPalacios_poly_one
  refine ⟨fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0, B, C, ?_, ?_, ?_⟩
  · intro x hx; simpa [hx] using hfB ⟨x, hx⟩
  · intro x hx y hy; simpa [hx, hy] using hfC ⟨x, hx⟩ ⟨y, hy⟩
  · rintro ⟨p, hpdeg, hbound⟩
    exact hno ⟨p, hpdeg, fun x ↦ by simpa [x.2] using hbound x x.2⟩

end WitnessesAndSharpness

end Approximation

end
