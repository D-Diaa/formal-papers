module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Charlier Polynomials

This module defines the Charlier polynomials `Polynomial.charlierPoly K a n` in `K[X]` over any
field `K` via their finite rising-Pochhammer expansion (Koekoek–Lesky–Swarttouw):
$$C_n(X; a) = \sum_{k=0}^n \binom{n}{k} a^{-k} (-X)_k,$$
establishes their low-degree formulas, origin normalization `C_n(0; a) = 1`, exact degree and
leading coefficient for `a ≠ 0`, self-duality `C_n(m; a) = C_m(n; a)` at natural numbers,
functoriality under field homomorphisms, the `₂F₀` hypergeometric representations via
`Hypergeometric.terminatingGeneralized` and `Hypergeometric.generalized` over characteristic-zero
fields, and the generalized Laguerre bridges relating `Polynomial.charlierPoly` to
`Polynomial.genLaguerre`.

## Main declarations

* `Polynomial.charlierPoly`, `Polynomial.charlierPoly_def`, `Polynomial.charlierPoly_zero`,
  `Polynomial.charlierPoly_one`, `Polynomial.charlierPoly_two`, `Polynomial.eval_charlierPoly`,
  `Polynomial.eval_zero_charlierPoly`, `Polynomial.charlierPoly_ne_zero`,
  `Polynomial.eval_natCast_charlierPoly_symm`, `Polynomial.map_charlierPoly`: definition,
  low-degree expansions, evaluations, self-duality, and base change.
* `Polynomial.degree_charlierPoly_le`, `Polynomial.natDegree_charlierPoly_le`,
  `Polynomial.coeff_charlierPoly_self`, `Polynomial.degree_charlierPoly`,
  `Polynomial.natDegree_charlierPoly`, `Polynomial.leadingCoeff_charlierPoly`: degree bounds,
  top-degree coefficient, and exact degree / leading coefficient for `a ≠ 0`.
* `Polynomial.eval_charlierPoly_eq_terminatingGeneralized`,
  `Polynomial.eval_charlierPoly_eq_generalized`: terminating and full `₂F₀` hypergeometric
  representations over characteristic-zero fields.
* `Polynomial.eval_charlierPoly_eq_genLaguerre`,
  `Polynomial.neg_one_pow_mul_eval_genLaguerre_eq_charlierPoly`: generalized Laguerre bridges
  connecting `charlierPoly` and `genLaguerre` (including the unconditional `z = 0` specialization).
-/

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma natDegree_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).leadingCoeff = (-1 : K) ^ k := by
  have hdeg : (-X : K[X]).natDegree ≠ 0 := by
    rw [natDegree_neg, natDegree_X]
    exact Nat.one_ne_zero
  rw [leadingCoeff_comp hdeg, (monic_ascPochhammer K k).leadingCoeff, one_mul,
    leadingCoeff_neg, leadingCoeff_X, ascPochhammer_natDegree]

private lemma degree_ascPochhammer_comp_neg_X {K : Type*} [Field K] (k : ℕ) :
    ((ascPochhammer K k).comp (-X)).degree = k := by
  have hne : (ascPochhammer K k).comp (-X) ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_ascPochhammer_comp_neg_X (K := K) k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k (by norm_num) hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_neg_X]

private lemma ring_choose_eq_ascPochhammer_neg {K : Type*} [Field K] [CharZero K]
    (x : K) (k : ℕ) :
    Ring.choose x k = (-1 : K) ^ k * (ascPochhammer K k).eval (-x) / (k ! : K) := by
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdesc : (descPochhammer ℤ k).smeval x = (descPochhammer K k).eval x := by
    rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [hdesc, nsmul_eq_mul] at hch
  have hasc := ascPochhammer_eval_neg_eq_descPochhammer K x k
  have hneg : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [eq_div_iff hkf, mul_comm, ← hch, hasc, ← mul_assoc, hneg, one_mul]

end Polynomial

public section

namespace Polynomial

/-! ### Section 1: Definition, Low Degrees, Evaluations, and Base Change -/

section Field

variable (K : Type*) [Field K]

/-- The `n`-th Charlier polynomial $C_n(X; a) \in K[X]$ over a field `K` with parameter `a : K`. -/
@[expose]
noncomputable def charlierPoly (a : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k : K) * a⁻¹ ^ k) * (ascPochhammer K k).comp (-X)

/-- Definitional expansion of `Polynomial.charlierPoly`. -/
theorem charlierPoly_def (a : K) (n : ℕ) :
    charlierPoly K a n =
      ∑ k ∈ range (n + 1), C ((n.choose k : K) * a⁻¹ ^ k) * (ascPochhammer K k).comp (-X) :=
  rfl

/-- The degree-`0` Charlier polynomial is `1`. -/
@[simp, grind =]
theorem charlierPoly_zero (a : K) : charlierPoly K a 0 = 1 := by
  rw [charlierPoly_def, range_one, sum_singleton]
  simp

/-- The degree-`1` Charlier polynomial is `1 - C a⁻¹ * X`. -/
theorem charlierPoly_one (a : K) : charlierPoly K a 1 = 1 - C a⁻¹ * X := by
  rw [charlierPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, mul_one,
    one_mul, ascPochhammer_zero, ascPochhammer_one, one_comp, X_comp, map_one]
  ring

/-- The degree-`2` Charlier polynomial is
`1 - C (2 * a⁻¹ + a⁻¹ ^ 2) * X + C (a⁻¹ ^ 2) * X ^ 2`. -/
theorem charlierPoly_two (a : K) :
    charlierPoly K a 2 = 1 - C (2 * a⁻¹ + a⁻¹ ^ 2) * X + C (a⁻¹ ^ 2) * X ^ 2 := by
  rw [charlierPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  have hcomp2 : (ascPochhammer K 2).comp (-X) = (-X) * (-X + 1) := by
    rw [ascPochhammer_succ_right, ascPochhammer_one, mul_comp, add_comp, X_comp,
      Nat.cast_one, one_comp]
  have hch : ((2 : ℕ).choose 1 : K) = 2 := by norm_num
  simp only [hcomp2, hch, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul, ascPochhammer_zero, ascPochhammer_one, one_comp, X_comp, map_one, map_add,
    map_mul, map_ofNat]
  ring

/-- Pointwise evaluation formula for `charlierPoly K a n`. -/
theorem eval_charlierPoly (a x : K) (n : ℕ) :
    (charlierPoly K a n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * a⁻¹ ^ k * (ascPochhammer K k).eval (-x) := by
  rw [charlierPoly_def, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

/-- Origin normalization: `(charlierPoly K a n).eval 0 = 1`. -/
@[simp]
theorem eval_zero_charlierPoly (a : K) (n : ℕ) : (charlierPoly K a n).eval 0 = 1 := by
  rw [eval_charlierPoly, neg_zero, sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [ascPochhammer_ne_zero_eval_zero K hk, mul_zero]
  · simp

/-- Every Charlier polynomial is nonzero. -/
theorem charlierPoly_ne_zero (a : K) (n : ℕ) : charlierPoly K a n ≠ 0 := by
  intro h0
  have h := eval_zero_charlierPoly K a n
  rw [h0, eval_zero] at h
  exact zero_ne_one h

/-- Self-duality of Charlier polynomials at natural-number arguments:
`C_n(m; a) = C_m(n; a)` for all `n m : ℕ`. -/
theorem eval_natCast_charlierPoly_symm (a : K) (n m : ℕ) :
    (charlierPoly K a n).eval (m : K) = (charlierPoly K a m).eval (n : K) := by
  have htrunc : ∀ p q : ℕ, (charlierPoly K a p).eval (q : K) =
      ∑ k ∈ range (min p q + 1),
        (p.choose k : K) * (q.choose k : K) * (-1 : K) ^ k * (k ! : K) * a⁻¹ ^ k := by
    intro p q
    rw [eval_charlierPoly]
    calc ∑ k ∈ range (p + 1),
            (p.choose k : K) * a⁻¹ ^ k * (ascPochhammer K k).eval (-(q : K))
        = ∑ k ∈ range (min p q + 1),
            (p.choose k : K) * a⁻¹ ^ k * (ascPochhammer K k).eval (-(q : K)) := by
          symm
          refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left p q))) fun k hk hnot ↦ ?_
          have hlt : q < k := by
            have hp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
            have hmin : ¬ k ≤ min p q := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
            omega
          rw [ascPochhammer_eval_neg_natCast_of_lt hlt, mul_zero]
      _ = ∑ k ∈ range (min p q + 1),
            (p.choose k : K) * (q.choose k : K) * (-1 : K) ^ k * (k ! : K) * a⁻¹ ^ k := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [ascPochhammer_eval_neg_natCast_eq]
          ring
  rw [htrunc n m, htrunc m n, min_comm]
  refine sum_congr rfl fun k _ ↦ by ring

/-! ### Section 2: Degree Bounds and Leading Coefficient -/

/-- The degree of `charlierPoly K a n` is at most `n`. -/
theorem degree_charlierPoly_le (a : K) (n : ℕ) : (charlierPoly K a n).degree ≤ n := by
  rw [charlierPoly_def]
  refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine (degree_mul_le _ _).trans ?_
  rw [degree_ascPochhammer_comp_neg_X]
  exact (add_le_add degree_C_le le_rfl).trans (by simpa using WithBot.coe_le_coe.mpr hkn)

/-- The `natDegree` of `charlierPoly K a n` is at most `n`. -/
theorem natDegree_charlierPoly_le (a : K) (n : ℕ) : (charlierPoly K a n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_charlierPoly_le K a n)

/-- The `X ^ n`-coefficient of `charlierPoly K a n` is `(-a⁻¹) ^ n`. -/
theorem coeff_charlierPoly_self (a : K) (n : ℕ) :
    (charlierPoly K a n).coeff n = (-a⁻¹) ^ n := by
  rw [charlierPoly_def, finsetSum_coeff, sum_eq_single n]
  · rw [coeff_C_mul, Nat.choose_self, Nat.cast_one, one_mul]
    have hcoeff : ((ascPochhammer K n).comp (-X)).coeff n = (-1 : K) ^ n := by
      have hlc := leadingCoeff_ascPochhammer_comp_neg_X (K := K) n
      rw [leadingCoeff, natDegree_ascPochhammer_comp_neg_X] at hlc
      exact hlc
    rw [hcoeff, ← mul_pow, mul_neg_one]
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_ascPochhammer_comp_neg_X]), mul_zero]
  · simp

/-- For `a ≠ 0`, `charlierPoly K a n` has exact degree `n`. -/
theorem degree_charlierPoly {a : K} (ha : a ≠ 0) (n : ℕ) : (charlierPoly K a n).degree = n := by
  refine le_antisymm (degree_charlierPoly_le K a n) (le_degree_of_ne_zero ?_)
  rw [coeff_charlierPoly_self]
  exact pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero ha))

/-- For `a ≠ 0`, `charlierPoly K a n` has exact `natDegree` equal to `n`. -/
theorem natDegree_charlierPoly {a : K} (ha : a ≠ 0) (n : ℕ) :
    (charlierPoly K a n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_charlierPoly K ha n)

/-- For `a ≠ 0`, the leading coefficient of `charlierPoly K a n` is `(-a⁻¹) ^ n`. -/
theorem leadingCoeff_charlierPoly {a : K} (ha : a ≠ 0) (n : ℕ) :
    (charlierPoly K a n).leadingCoeff = (-a⁻¹) ^ n := by
  rw [leadingCoeff, natDegree_charlierPoly K ha n, coeff_charlierPoly_self]

end Field

/-- Functoriality of `charlierPoly` under field homomorphisms. -/
@[simp]
theorem map_charlierPoly {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) (n : ℕ) :
    (charlierPoly K a n).map f = charlierPoly L (f a) n := by
  rw [charlierPoly_def, charlierPoly_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, ascPochhammer_map,
    Polynomial.map_neg, map_X, map_mul, map_natCast, map_pow, map_inv₀]

/-! ### Section 3: Hypergeometric `₂F₀` and Generalized Laguerre Bridges -/

section CharZero

variable (K : Type*) [Field K] [CharZero K]

/-- Koekoek–Lesky–Swarttouw terminating `₂F₀` representation of `charlierPoly`:
`C_n(x; a) = ₂F₀(-n, -x; -; -a⁻¹)`. -/
theorem eval_charlierPoly_eq_terminatingGeneralized (a x : K) (n : ℕ) :
    (charlierPoly K a n).eval x =
      Hypergeometric.terminatingGeneralized n ![-(n : K), -x] ![] (-a⁻¹) := by
  rw [eval_charlierPoly, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hneg : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [ascPochhammer_eval_neg_natCast_eq, neg_eq_neg_one_mul a⁻¹, mul_pow]
  field_simp [hkf]
  linear_combination (n.choose k : K) * (ascPochhammer K k).eval (-x) * a⁻¹ ^ k * hneg.symm

/-- Full `Hypergeometric.generalized` `₂F₀` representation of `charlierPoly` over any
topological characteristic-zero field `K` (in particular any `[NormedField K] [CharZero K]`):
`C_n(x; a) = ₂F₀(-n, -x; -; -a⁻¹)`. -/
theorem eval_charlierPoly_eq_generalized [TopologicalSpace K] (a x : K) (n : ℕ) :
    (charlierPoly K a n).eval x =
      Hypergeometric.generalized ![-(n : K), -x] ![] (-a⁻¹) := by
  rw [eval_charlierPoly_eq_terminatingGeneralized K a x n,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-- Generalized Laguerre bridge for Charlier polynomials: for `a ≠ 0`,
`C_n(x; a) = ((-1)^n * n! / a^n) * L_n^{(x - n)}(a)`. -/
theorem eval_charlierPoly_eq_genLaguerre {a : K} (ha : a ≠ 0) (x : K) (n : ℕ) :
    (charlierPoly K a n).eval x =
      ((-1 : K) ^ n * (n.factorial : K) / a ^ n) * (genLaguerre K (x - (n : K)) n).eval a := by
  rw [eval_charlierPoly, genLaguerre_def, ← coe_evalRingHom a, map_sum, ← sum_range_reflect,
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k) ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have han : a ^ n ≠ 0 := pow_ne_zero n ha
  have hank : a ^ (n - k) ≠ 0 := pow_ne_zero (n - k) ha
  have hchoose : (n.choose k : K) * (k ! : K) * ((n - k) ! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow_a : a ^ k * a ^ (n - k) = a ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hpow_neg : (-1 : K) ^ n * ((-1 : K) ^ k * (-1 : K) ^ (n - k)) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hkn, ← mul_pow]
    norm_num
  rw [hsub, Nat.choose_symm hkn, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
    sub_add_cancel, ring_choose_eq_ascPochhammer_neg, inv_pow]
  field_simp [hkf, hnkf, han, hank]
  calc (n.choose k : K) * (ascPochhammer K (n - k)).eval (-x) * a ^ n *
          ((n - k) ! : K) * (k ! : K)
      = (n.choose k : K) * (k ! : K) * ((n - k) ! : K) *
          (ascPochhammer K (n - k)).eval (-x) * a ^ n := by ring
    _ = (n ! : K) * (ascPochhammer K (n - k)).eval (-x) * a ^ n := by rw [hchoose]
    _ = (n ! : K) * (ascPochhammer K (n - k)).eval (-x) * (a ^ k * a ^ (n - k)) * 1 := by
        rw [hpow_a, mul_one]
    _ = (n ! : K) * (ascPochhammer K (n - k)).eval (-x) * (a ^ k * a ^ (n - k)) *
          ((-1 : K) ^ n * ((-1 : K) ^ k * (-1 : K) ^ (n - k))) := by rw [hpow_neg]
    _ = a ^ (n - k) * (ascPochhammer K (n - k)).eval (-x) * (-1 : K) ^ n * (n ! : K) *
          (-1 : K) ^ k * (-1 : K) ^ (n - k) * a ^ k := by ring

/-- Unconditional generalized Laguerre–Charlier identity valid for all `z : K`
(including `z = 0`): `(-1)^n * L_n^{(-z - n)}(z) = (z^n / n!) * C_n(-z; z)`. -/
theorem neg_one_pow_mul_eval_genLaguerre_eq_charlierPoly (z : K) (n : ℕ) :
    (-1 : K) ^ n * (genLaguerre K (-z - (n : K)) n).eval z =
      (z ^ n / (n.factorial : K)) * (charlierPoly K z n).eval (-z) := by
  by_cases hz : z = 0
  · subst hz
    rw [neg_zero, zero_sub, eval_zero_genLaguerre, neg_add_cancel, Ring.choose_zero_ite,
      eval_zero_charlierPoly, mul_one]
    cases n with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  · have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
    rw [eval_charlierPoly_eq_genLaguerre K hz (-z) n]
    field_simp [hnf, hzn]

end CharZero

end Polynomial
