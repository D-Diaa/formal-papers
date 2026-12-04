module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import PaperLib.Analysis.PolyaSchur.Basic

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic

/-!
# Euler Differential Multipliers, Fixed-Degree Reciprocals, and Laguerre Preservers

Foundational definitions and results (under standard Lean axioms) for Euler differential
multipliers and fixed-degree reciprocal operators on polynomial rings, together with Laguerre-type
hyperbolicity preservers on `ℝ[X]`:

* `Polynomial.eulerOp`: the Euler differential operator `ϑ = X * derivative` as an `R`-linear
  endomorphism of `R[X]`, acting diagonally on monomials by `n ↦ n` and via `Polynomial.aeval`
  as the polynomial multiplier `q(ϑ) (∑ aₙ Xⁿ) = ∑ q(n) aₙ Xⁿ`.
* `Polynomial.reciprocalAt`: the fixed-degree reciprocal operator
  `p ↦ ∑ j ≤ k, p.coeff j * X^(k - j)`, an `R`-linear involution on polynomials of degree at most
  `k` satisfying the product law, differentiation identity
  `(reciprocalAt k p)' = reciprocalAt (k - 1) (k • p - ϑ p)`, and preservation of real
  hyperbolicity on polynomials of degree at most `k`.
* `Polynomial.IsRealHyperbolic.smul_add_eulerOp`,
  `Polynomial.IsRealHyperbolic.natCast_smul_sub_eulerOp`,
  `Polynomial.IsRealHyperbolic.sq_smul_sub_eulerOp_sq`, and
  `Polynomial.isRealHyperbolic_one_sub_sq_inv_eulerOp_sq`: Laguerre-type hyperbolicity-preserving
  differential multiplier operators `α I + ϑ` (`α > 0`), `k I - ϑ`, `k² I - ϑ²`, and
  iterated powers `(I - k⁻² ϑ²)ᵐ` for polynomials of degree strictly less than `k`, together with
  non-vacuity and degree-sharpness witnesses.
-/

@[expose] public section

namespace Polynomial

section EulerOp

variable {R : Type*} [CommSemiring R]

/-- The Euler differential operator `ϑ = X * derivative` as an `R`-linear endomorphism of `R[X]`.
-/
noncomputable def eulerOp : R[X] →ₗ[R] R[X] :=
  (LinearMap.mulLeft R X).comp derivative

/-- Definitional unfolding of `Polynomial.eulerOp`. -/
theorem eulerOp_def :
    (eulerOp (R := R) : R[X] →ₗ[R] R[X]) = (LinearMap.mulLeft R X).comp derivative :=
  rfl

/-- Applying `eulerOp` to a polynomial `p` yields `X * p.derivative`. -/
@[simp, grind =] theorem eulerOp_apply (p : R[X]) : eulerOp p = X * p.derivative :=
  rfl

/-- Coefficient formula for the Euler operator: `(eulerOp p).coeff n = (n : R) * p.coeff n`. -/
@[grind =] theorem coeff_eulerOp (p : R[X]) (n : ℕ) :
    (eulerOp p).coeff n = (n : R) * p.coeff n := by
  rw [eulerOp_apply]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul, coeff_derivative, mul_comm]
    push_cast
    rfl

/-- Action of the Euler operator on monomials `X ^ n`. -/
@[grind =] theorem eulerOp_X_pow (n : ℕ) : eulerOp (X ^ n : R[X]) = C (n : R) * X ^ n := by
  ext m
  rw [coeff_eulerOp, coeff_C_mul, coeff_X_pow]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Coefficient formula for iterated powers `(eulerOp ^ m) p` in `Module.End R R[X]`. -/
theorem coeff_pow_eulerOp (m : ℕ) (p : R[X]) (n : ℕ) :
    ((eulerOp ^ m) p).coeff n = (n : R) ^ m * p.coeff n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, coeff_eulerOp, ih, pow_succ', mul_assoc]

/-- Coefficient formula for polynomial multiplier operators `aeval eulerOp q` on `R[X]`:
`(aeval eulerOp q p).coeff n = q.eval (n : R) * p.coeff n`. -/
theorem coeff_aeval_eulerOp (q p : R[X]) (n : ℕ) :
    (aeval (eulerOp : R[X] →ₗ[R] R[X]) q p).coeff n = q.eval (n : R) * p.coeff n := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, finsetSum_coeff]
  simp only [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_pow_eulerOp]
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Explicit polynomial expansion of the Euler multiplier operator `aeval eulerOp q p`. -/
theorem aeval_eulerOp_eq (q p : R[X]) :
    aeval (eulerOp : R[X] →ₗ[R] R[X]) q p =
      ∑ j ∈ Finset.range (p.natDegree + 1), C (q.eval (j : R) * p.coeff j) * X ^ j := by
  ext n
  rw [coeff_aeval_eulerOp, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hn : n ≤ p.natDegree
  · rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hjn; simp [hjn.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
  · have hsum : (∑ j ∈ Finset.range (p.natDegree + 1),
        if n = j then q.eval (j : R) * p.coeff j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hsum, coeff_eq_zero_of_natDegree_lt (not_le.mp hn), mul_zero]

/-- Evaluating `eulerOp p` via `Polynomial.aeval`. -/
theorem aeval_eulerOp {A : Type*} [Semiring A] [Algebra R A] (z : A) (p : R[X]) :
    aeval z (eulerOp p) = z * aeval z p.derivative := by
  rw [eulerOp_apply, map_mul, aeval_X]

/-- The Euler operator does not increase natural degree. -/
theorem natDegree_eulerOp_le (p : R[X]) : (eulerOp p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_eulerOp, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-- `eulerOp` commutes with multiplication by a constant polynomial `C a`. -/
theorem eulerOp_C_mul (a : R) (p : R[X]) : eulerOp (C a * p) = C a * eulerOp p := by
  rw [← smul_eq_C_mul, eulerOp.map_smul, smul_eq_C_mul]

/-- Degree bound for `C α * p + eulerOp p`. -/
theorem natDegree_C_mul_add_eulerOp_le (α : R) (p : R[X]) :
    (C α * p + eulerOp p).natDegree ≤ p.natDegree :=
  (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le α p) (natDegree_eulerOp_le p))

/-- Degree bound for `α • p + eulerOp p`. -/
theorem natDegree_smul_add_eulerOp_le (α : R) (p : R[X]) :
    (α • p + eulerOp p).natDegree ≤ p.natDegree := by
  rw [smul_eq_C_mul]
  exact natDegree_C_mul_add_eulerOp_le α p

end EulerOp

section EulerOpRing

variable {R : Type*} [CommRing R]

/-- Degree bound for `C α * p - eulerOp p`. -/
theorem natDegree_C_mul_sub_eulerOp_le (α : R) (p : R[X]) :
    (C α * p - eulerOp p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le α p) (natDegree_eulerOp_le p))

/-- Degree bound for `α • p - eulerOp p`. -/
theorem natDegree_smul_sub_eulerOp_le (α : R) (p : R[X]) :
    (α • p - eulerOp p).natDegree ≤ p.natDegree := by
  rw [smul_eq_C_mul]
  exact natDegree_C_mul_sub_eulerOp_le α p

/-- When `1 ≤ k` and `p.natDegree ≤ k`, the `k`-th coefficient of `(k : R) • p - eulerOp p`
vanishes, so its natural degree is at most `k - 1`. -/
theorem natDegree_natCast_smul_sub_eulerOp_le {k : ℕ} {p : R[X]} (hk : 1 ≤ k)
    (hp : p.natDegree ≤ k) : ((k : R) • p - eulerOp p).natDegree ≤ k - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_eulerOp]
  rcases eq_or_lt_of_le (by omega : k ≤ n) with rfl | hkn
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hkn), mul_zero, mul_zero, sub_self]

end EulerOpRing

section ReciprocalAt

variable {R : Type*} [CommSemiring R]

/-- Fixed-degree reciprocal operator of formal degree `k`, sending `p` to
`∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ (k - j)`. -/
noncomputable def reciprocalAt (k : ℕ) : R[X] →ₗ[R] R[X] where
  toFun p := ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ (k - j)
  map_add' p q := by
    simp only [coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
      mul_assoc, ← Finset.mul_sum]
    rw [← smul_eq_C_mul]

/-- Definitional unfolding of `Polynomial.reciprocalAt`. -/
theorem reciprocalAt_def (k : ℕ) :
    (reciprocalAt (R := R) k : R[X] → R[X]) =
      fun p ↦ ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ (k - j) :=
  rfl

/-- Applying `reciprocalAt k` to `p` gives
`∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ (k - j)`. -/
theorem reciprocalAt_apply (k : ℕ) (p : R[X]) :
    reciprocalAt k p = ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ (k - j) :=
  rfl

/-- Coefficient formula for `reciprocalAt k p`. -/
@[simp, grind =] theorem coeff_reciprocalAt (k : ℕ) (p : R[X]) (n : ℕ) :
    (reciprocalAt k p).coeff n = if n ≤ k then p.coeff (k - n) else 0 := by
  rw [reciprocalAt_apply, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [Finset.sum_eq_single (k - n)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    · intro j hj hne
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- `reciprocalAt k p` always has natural degree at most `k`. -/
theorem natDegree_reciprocalAt_le (k : ℕ) (p : R[X]) : (reciprocalAt k p).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_reciprocalAt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)]

/-- `reciprocalAt k` maps `0` to `0`. -/
@[simp] theorem reciprocalAt_zero (k : ℕ) : reciprocalAt k (0 : R[X]) = 0 :=
  (reciprocalAt k).map_zero

/-- Linearity of `reciprocalAt k` on linear combinations `a • p + b • q`. -/
theorem reciprocalAt_linear (k : ℕ) (a b : R) (p q : R[X]) :
    reciprocalAt k (a • p + b • q) = a • reciprocalAt k p + b • reciprocalAt k q := by
  rw [map_add, map_smul, map_smul]

private lemma reciprocalAt_eq_reflect {k : ℕ} {p : R[X]} (hp : p.natDegree ≤ k) :
    reciprocalAt k p = p.reflect k := by
  ext n
  rw [coeff_reciprocalAt, coeff_reflect]
  split_ifs with hn
  · rw [revAt_le hn]
  · rw [revAt_eq_self_of_lt (not_le.mp hn),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hn))]

/-- Multiplicativity of `reciprocalAt` under degree bounds `p.natDegree ≤ k₁` and
`q.natDegree ≤ k₂`. -/
theorem reciprocalAt_mul {k₁ k₂ : ℕ} {p q : R[X]} (hp : p.natDegree ≤ k₁)
    (hq : q.natDegree ≤ k₂) :
    reciprocalAt (k₁ + k₂) (p * q) = reciprocalAt k₁ p * reciprocalAt k₂ q := by
  have hpq : (p * q).natDegree ≤ k₁ + k₂ := natDegree_mul_le.trans (add_le_add hp hq)
  rw [reciprocalAt_eq_reflect hpq, reciprocalAt_eq_reflect hp, reciprocalAt_eq_reflect hq,
    reflect_mul p q hp hq]

/-- `reciprocalAt k` is an involution on polynomials of natural degree at most `k`. -/
theorem reciprocalAt_reciprocalAt {k : ℕ} {p : R[X]} (hp : p.natDegree ≤ k) :
    reciprocalAt k (reciprocalAt k p) = p := by
  ext n
  rw [coeff_reciprocalAt]
  split_ifs with hn
  · rw [coeff_reciprocalAt, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le k n) h,
      Nat.sub_sub_self hn]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hn))]

/-- Evaluation identity for `reciprocalAt k`: when `p.natDegree ≤ k` and `z ≠ 0` in an `R`-algebra
semifield `F`, `aeval z (reciprocalAt k p) = z ^ k * aeval z⁻¹ p`. -/
theorem aeval_reciprocalAt {F : Type*} [Semifield F] [Algebra R F] {k : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ k) {z : F} (hz : z ≠ 0) :
    aeval z (reciprocalAt k p) = z ^ k * aeval z⁻¹ p := by
  rw [reciprocalAt_apply, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  calc
    algebraMap R F (p.coeff j) * z ^ (k - j)
        = algebraMap R F (p.coeff j) * (z ^ (k - j) * (z * z⁻¹) ^ j) := by
          rw [mul_inv_cancel₀ hz, one_pow, mul_one]
    _ = algebraMap R F (p.coeff j) * (z ^ (k - j) * (z ^ j * (z⁻¹) ^ j)) := by
          rw [mul_pow]
    _ = z ^ k * (algebraMap R F (p.coeff j) * (z⁻¹) ^ j) := by
          have hpow : z ^ (k - j) * z ^ j = z ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
          rw [← mul_assoc (z ^ (k - j)), hpow]
          ring

end ReciprocalAt

section ReciprocalAtRing

variable {R : Type*} [CommRing R]

/-- Differentiation intertwines `reciprocalAt` with `(k : R) • p - eulerOp p`:
`(reciprocalAt k p).derivative = reciprocalAt (k - 1) ((k : R) • p - eulerOp p)`. -/
theorem derivative_reciprocalAt (k : ℕ) (p : R[X]) :
    (reciprocalAt k p).derivative = reciprocalAt (k - 1) ((k : R) • p - eulerOp p) := by
  ext n
  rw [coeff_derivative, coeff_reciprocalAt, coeff_reciprocalAt]
  cases k with
  | zero =>
    rcases n with _ | n <;> simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    by_cases hn : n ≤ k
    · have hn1 : n + 1 ≤ k + 1 := Nat.succ_le_succ hn
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hn1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hn h,
        coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_eulerOp]
      have hsub : k + 1 - (n + 1) = k - n := Nat.succ_sub_succ k n
      rw [hsub]
      have hnat : (n + 1) + (k - n) = k + 1 := by omega
      have hcast : (n : R) + 1 = (k : R) + 1 - ((k - n : ℕ) : R) := by
        have h' : ((n + 1 + (k - n) : ℕ) : R) = ((k + 1 : ℕ) : R) := congrArg Nat.cast hnat
        push_cast at h'
        exact eq_sub_of_add_eq h'
      rw [hcast]
      push_cast
      ring
    · have hn1 : ¬ n + 1 ≤ k + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]

end ReciprocalAtRing

section HyperbolicPreservers

/-- The fixed-degree reciprocal operator `reciprocalAt k` preserves `IsRealHyperbolic` whenever
`p.natDegree ≤ k`. -/
theorem IsRealHyperbolic.reciprocalAt {p : ℝ[X]} (hp : IsRealHyperbolic p) {k : ℕ}
    (hk : p.natDegree ≤ k) : IsRealHyperbolic (Polynomial.reciprocalAt k p) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz hzero ↦ ?_
    have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
    rw [aeval_reciprocalAt hk hzne] at hzero
    rcases mul_eq_zero.mp hzero with hpow | hinv
    · exact pow_ne_zero k hzne hpow
    · have hconj : aeval (starRingEnd ℂ z⁻¹) p = 0 := by rw [aeval_conj, hinv, map_zero]
      have him : 0 < (starRingEnd ℂ z⁻¹).im := by
        rw [Complex.conj_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hz (Complex.normSq_pos.mpr hzne)
      exact hp.aeval_ne_zero_of_im_pos hp0 him hconj

/-- **Laguerre-type Euler multiplier theorem (`+`)**: for every `α > 0`, the operator
`p ↦ α • p + eulerOp p` preserves real hyperbolicity on `ℝ[X]`. -/
theorem IsRealHyperbolic.smul_add_eulerOp {p : ℝ[X]} {α : ℝ} (hα : 0 < α)
    (hp : IsRealHyperbolic p) : IsRealHyperbolic (α • p + eulerOp p) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hpst : (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
      (isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable.mp hp).resolve_left hp0
    refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz hzero ↦ ?_
    have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hpeval : aeval z p ≠ 0 := hp.aeval_ne_zero_of_im_pos hp0 hz
    have hzero' : (α : ℂ) * aeval z p + z * aeval z p.derivative = 0 := by
      simpa [map_add, map_smul, Complex.real_smul, aeval_eulerOp] using hzero
    have hdiv : (p.map (algebraMap ℝ ℂ)).derivative.eval z / (p.map (algebraMap ℝ ℂ)).eval z =
        -(α : ℂ) / z := by
      rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, div_eq_div_iff hpeval hzne]
      linear_combination hzero'
    have him_nonpos := hpst.im_eval_derivative_div_eval_nonpos hz
    rw [hdiv] at him_nonpos
    have him_pos : 0 < (-(α : ℂ) / z).im := by
      rw [neg_div, Complex.neg_im, div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
      have hsimp : -((α : ℝ) * (-z.im / Complex.normSq z)) = α * z.im / Complex.normSq z := by
        ring
      rw [hsimp]
      exact div_pos (mul_pos hα hz) (Complex.normSq_pos.mpr hzne)
    linarith

/-- For every `α > 0`, `α • LinearMap.id + eulerOp` is a hyperbolicity preserver on `ℝ[X]`. -/
theorem isHyperbolicityPreserver_smul_add_eulerOp {α : ℝ} (hα : 0 < α) :
    IsHyperbolicityPreserver (α • LinearMap.id + eulerOp) := fun _ hp ↦
  hp.smul_add_eulerOp hα

/-- **Laguerre-type Euler multiplier theorem (`-`)**: if `p : ℝ[X]` is real hyperbolic and
`p.natDegree < k`, then `(k : ℝ) • p - eulerOp p` is real hyperbolic. -/
theorem IsRealHyperbolic.natCast_smul_sub_eulerOp {p : ℝ[X]} {k : ℕ} (hk : p.natDegree < k)
    (hp : IsRealHyperbolic p) : IsRealHyperbolic ((k : ℝ) • p - eulerOp p) := by
  have hp_rec : IsRealHyperbolic (Polynomial.reciprocalAt k p) := hp.reciprocalAt hk.le
  have hderiv_deg : (Polynomial.reciprocalAt k p).derivative.natDegree ≤ k - 1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (natDegree_reciprocalAt_le k p) 1)
  have hrec_deriv : IsRealHyperbolic
      (Polynomial.reciprocalAt (k - 1) (Polynomial.reciprocalAt k p).derivative) :=
    hp_rec.derivative.reciprocalAt hderiv_deg
  have hdeg_sub : ((k : ℝ) • p - eulerOp p).natDegree ≤ k - 1 :=
    (natDegree_smul_sub_eulerOp_le (k : ℝ) p).trans (Nat.le_pred_of_lt hk)
  rwa [derivative_reciprocalAt, reciprocalAt_reciprocalAt hdeg_sub] at hrec_deriv

/-- **Second-order Laguerre multiplier theorem**: if `p : ℝ[X]` is real hyperbolic and
`p.natDegree < k`, then `(k : ℝ) ^ 2 • p - eulerOp (eulerOp p)` is real hyperbolic. -/
theorem IsRealHyperbolic.sq_smul_sub_eulerOp_sq {p : ℝ[X]} {k : ℕ} (hk : p.natDegree < k)
    (hp : IsRealHyperbolic p) : IsRealHyperbolic ((k : ℝ) ^ 2 • p - eulerOp (eulerOp p)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hk)
  set q : ℝ[X] := (k : ℝ) • p + eulerOp p
  have hq : IsRealHyperbolic q := hp.smul_add_eulerOp hk_pos
  have hq_deg : q.natDegree < k := (natDegree_smul_add_eulerOp_le (k : ℝ) p).trans_lt hk
  have hsub := hq.natCast_smul_sub_eulerOp hq_deg
  have hid : (k : ℝ) • q - eulerOp q = (k : ℝ) ^ 2 • p - eulerOp (eulerOp p) := by
    simp only [q, smul_add, map_add, map_smul, smul_smul, sq]
    abel
  rwa [hid] at hsub

/-- **Iterated Laguerre multiplier theorem**: for `0 < k`, `p.natDegree < k`, and `p` real
hyperbolic, every power `m : ℕ` of `LinearMap.id - ((k : ℝ)⁻¹ ^ 2) • (eulerOp ∘ₗ eulerOp)` maps
`p` to a real hyperbolic polynomial. -/
theorem isRealHyperbolic_one_sub_sq_inv_eulerOp_sq {p : ℝ[X]} {k : ℕ} (hk_pos : 0 < k)
    (hk : p.natDegree < k) (hp : IsRealHyperbolic p) (m : ℕ) :
    IsRealHyperbolic
      (((LinearMap.id - ((k : ℝ)⁻¹ ^ 2) • (eulerOp ∘ₗ eulerOp) : Module.End ℝ ℝ[X]) ^ m) p) := by
  let T : Module.End ℝ ℝ[X] := LinearMap.id - ((k : ℝ)⁻¹ ^ 2) • (eulerOp ∘ₗ eulerOp)
  have hT_deg : ∀ q : ℝ[X], (T q).natDegree ≤ q.natDegree := fun q ↦ by
    change (q - ((k : ℝ)⁻¹ ^ 2) • eulerOp (eulerOp q)).natDegree ≤ q.natDegree
    refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
    exact (natDegree_smul_le _ _).trans
      ((natDegree_eulerOp_le _).trans (natDegree_eulerOp_le _))
  have hT_pres : ∀ {q : ℝ[X]}, q.natDegree < k → IsRealHyperbolic q → IsRealHyperbolic (T q) :=
    fun {q} hqd hqh ↦ by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have hmul : (k : ℝ)⁻¹ ^ 2 * (k : ℝ) ^ 2 = 1 := by field_simp [hk_ne]
      have hrewrite : T q = ((k : ℝ)⁻¹ ^ 2) • ((k : ℝ) ^ 2 • q - eulerOp (eulerOp q)) := by
        change q - ((k : ℝ)⁻¹ ^ 2) • eulerOp (eulerOp q) = _
        rw [smul_sub, smul_smul, hmul, one_smul]
      rw [hrewrite, smul_eq_C_mul]
      exact isRealHyperbolic_C_mul _ (hqh.sq_smul_sub_eulerOp_sq hqd)
  have hpow : ∀ n : ℕ, ((T ^ n) p).natDegree ≤ p.natDegree ∧ IsRealHyperbolic ((T ^ n) p) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_apply_eq_self]
      exact ⟨le_rfl, hp⟩
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ⟨(hT_deg _).trans ih.1, hT_pres (ih.1.trans_lt hk) ih.2⟩
  exact (hpow m).2

/-! ### Non-vacuity and sharpness witnesses -/

/-- `X ^ 2 - 1` is real hyperbolic (non-vacuity witness). -/
theorem isRealHyperbolic_X_sq_sub_one : IsRealHyperbolic (X ^ 2 - 1 : ℝ[X]) := by
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) := by ring
  rw [hfac]
  exact isRealHyperbolic_mul (by simpa using isRealHyperbolic_X_sub_C 1)
    (by simpa using isRealHyperbolic_X_add_C 1)

/-- Concrete positive application of `natCast_smul_sub_eulerOp`: for `p = X ^ 2 - 1` (`deg = 2`)
and `k = 3`, `(3 : ℝ) • (X ^ 2 - 1) - eulerOp (X ^ 2 - 1)` is real hyperbolic. -/
theorem isRealHyperbolic_three_smul_sub_eulerOp_X_sq_sub_one :
    IsRealHyperbolic (((3 : ℕ) : ℝ) • (X ^ 2 - 1 : ℝ[X]) - eulerOp (X ^ 2 - 1)) :=
  isRealHyperbolic_X_sq_sub_one.natCast_smul_sub_eulerOp (by compute_degree!)

/-- Sharpness witness for `natDegree < k` in `natCast_smul_sub_eulerOp`: for `p = X ^ 2 - 1`
(`deg = 2`) and `k = 1`, `(1 : ℝ) • (X ^ 2 - 1) - eulerOp (X ^ 2 - 1) = -(X ^ 2 + 1)` is NOT
real hyperbolic. -/
theorem not_isRealHyperbolic_one_sub_eulerOp_sq_add_neg_one :
    ¬ IsRealHyperbolic ((1 : ℝ) • (X ^ 2 - 1 : ℝ[X]) - eulerOp (X ^ 2 - 1)) := by
  have heq : (1 : ℝ) • (X ^ 2 - 1 : ℝ[X]) - eulerOp (X ^ 2 - 1) = -(X ^ 2 + 1) := by
    rw [one_smul, eulerOp_apply, derivative_sub, derivative_X_sq, derivative_one, sub_zero]
    rw [C_ofNat]
    ring
  rw [heq, isRealHyperbolic_neg_iff]
  exact not_isRealHyperbolic_X_sq_add_one

/-- Sharpness witness for `natDegree < k` in `sq_smul_sub_eulerOp_sq`: for `p = X ^ 2 - 1`
(`deg = 2`) and `k = 1`,
`(1 : ℝ) ^ 2 • (X ^ 2 - 1) - eulerOp (eulerOp (X ^ 2 - 1)) = -(3 * X ^ 2 + 1)`
is NOT real hyperbolic. -/
theorem not_isRealHyperbolic_one_sub_eulerOp_sq_X_sq_sub_one :
    ¬ IsRealHyperbolic ((1 : ℝ) ^ 2 • (X ^ 2 - 1 : ℝ[X]) - eulerOp (eulerOp (X ^ 2 - 1))) := by
  have heq : (1 : ℝ) ^ 2 • (X ^ 2 - 1 : ℝ[X]) - eulerOp (eulerOp (X ^ 2 - 1)) =
      -(3 * X ^ 2 + 1) := by
    have h1 : eulerOp (X ^ 2 - 1 : ℝ[X]) = 2 * X ^ 2 := by
      rw [eulerOp_apply, derivative_sub, derivative_X_sq, derivative_one, sub_zero, C_ofNat]
      ring
    have h2 : eulerOp (2 * X ^ 2 : ℝ[X]) = 4 * X ^ 2 := by
      rw [eulerOp_apply, derivative_mul, derivative_ofNat, zero_mul, zero_add,
        derivative_X_sq, C_ofNat]
      ring
    rw [one_pow, one_smul, h1, h2]
    ring
  rw [heq, isRealHyperbolic_neg_iff]
  intro h
  have hnd : (3 * X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hdeg : (3 * X ^ 2 + 1 : ℝ[X]).degree ≠ 0 := degree_ne_of_natDegree_ne (by rw [hnd]; decide)
  obtain ⟨r, hr⟩ := h.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one] at hr
  nlinarith [sq_nonneg r]

/-- Sharpness witness for `p.natDegree ≤ k` in `IsRealHyperbolic.reciprocalAt`: `(X - 1) ^ 3` is
real hyperbolic of degree `3`, yet `reciprocalAt 2 ((X - 1) ^ 3) = -(X ^ 2 - 3 * X + 3)` is NOT
real hyperbolic. -/
theorem not_isRealHyperbolic_reciprocalAt_X_sub_one_cube :
    ¬ IsRealHyperbolic (reciprocalAt 2 ((X - 1 : ℝ[X]) ^ 3)) := by
  have heq : reciprocalAt 2 ((X - 1 : ℝ[X]) ^ 3) = -(X ^ 2 - 3 * X + 3) := by
    have hexp : (X - 1 : ℝ[X]) ^ 3 = X ^ 3 - C 3 * X ^ 2 + C 3 * X - C 1 := by
      rw [C_1, C_ofNat]; ring
    ext n
    rw [coeff_reciprocalAt, hexp]
    rcases n with _ | _ | _ | n <;> simp [coeff_X, coeff_X_pow, coeff_one]
  rw [heq, isRealHyperbolic_neg_iff]
  intro h
  have hnd : (X ^ 2 - 3 * X + 3 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hdeg : (X ^ 2 - 3 * X + 3 : ℝ[X]).degree ≠ 0 :=
    degree_ne_of_natDegree_ne (by rw [hnd]; decide)
  obtain ⟨r, hr⟩ := h.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat] at hr
  nlinarith [sq_nonneg (r - 3 / 2)]

end HyperbolicPreservers

end Polynomial
