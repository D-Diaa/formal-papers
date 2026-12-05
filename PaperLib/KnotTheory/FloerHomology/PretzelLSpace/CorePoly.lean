module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Monic

/-!
# Lecuona's Core Pretzel Alexander Polynomial

This module formalizes Lecuona's three-strand core pretzel Alexander polynomial
`Δ_{P_a}(X) = Φ_{a+2}(X) Φ_a(X) - ⌊(a+1)/2⌋^2 X^{a-1} (X - 1)^2` in `ℤ[X]`, together with its
`(X + 1)^2`-cleared identity, evaluations at `1`, `-1`, and `0`, monicity, degree `2 * a` for odd
`a ≥ 3`, and nonvanishing for every odd `a : ℕ`.

## Main definitions

- `PaperLib.KnotTheory.altGeomSum`: alternating geometric sum polynomial
  `Φ_m(X) = ∑_{j=0}^{m-1} (-X)^j` in `ℤ[X]`.
- `PaperLib.KnotTheory.lecuonaCorePoly`: Lecuona's three-strand core pretzel Alexander polynomial
  `Δ_{P_a}(X)` in `ℤ[X]`.

## Main results

- `PaperLib.KnotTheory.X_add_one_sq_mul_lecuonaCorePoly`: `(X + 1)^2`-cleared identity for odd `a`.
- `PaperLib.KnotTheory.eval_one_lecuonaCorePoly`,
  `PaperLib.KnotTheory.eval_neg_one_lecuonaCorePoly`,
  `PaperLib.KnotTheory.eval_zero_lecuonaCorePoly`: evaluations at `1`, `-1`, and `0`.
- `PaperLib.KnotTheory.monic_lecuonaCorePoly`, `PaperLib.KnotTheory.natDegree_lecuonaCorePoly`,
  `PaperLib.KnotTheory.lecuonaCorePoly_ne_zero`: monicity, degree `2 * a`, and nonvanishing.

## References

- A. G. Lecuona, *On the slice-ribbon conjecture for pretzel knots*, Algebr. Geom. Topol. 15
  (2015), 2133–2173, doi:10.2140/agt.2015.15.2133.
- J. Greene and S. Jabuka, *The slice-ribbon conjecture for 3-stranded pretzel knots*, Amer. J.
  Math. 133 (2011), doi:10.1353/ajm.2011.0022.
- A. G. Lecuona, *On the slice-ribbon conjecture for Montesinos knots*, Trans. Amer. Math. Soc.,
  2011, doi:10.1090/s0002-9947-2011-05385-7.

## Tags

knot theory, pretzel knots, Alexander polynomial, slice-ribbon conjecture
-/

public section

namespace PaperLib.KnotTheory

/-- Alternating geometric sum polynomial `Φ_m(X) = ∑_{j=0}^{m-1} (-X)^j` in `ℤ[X]`. -/
noncomputable def altGeomSum (m : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range m, (-Polynomial.X) ^ j

/-- Unfolded definition of `PaperLib.KnotTheory.altGeomSum`. -/
theorem altGeomSum_def (m : ℕ) : altGeomSum m = ∑ j ∈ Finset.range m, (-Polynomial.X) ^ j := by rfl

/-- Base case `altGeomSum 0 = 0`. -/
@[simp, grind =] theorem altGeomSum_zero : altGeomSum 0 = 0 := by simp [altGeomSum]

/-- Step recurrence `altGeomSum (m + 1) = altGeomSum m + (-X) ^ m`. -/
@[simp, grind =] theorem altGeomSum_succ (m : ℕ) :
    altGeomSum (m + 1) = altGeomSum m + (-Polynomial.X) ^ m := by
  rw [altGeomSum, Finset.sum_range_succ, ← altGeomSum]

/-- Lecuona's three-strand core pretzel Alexander polynomial
`Δ_{P_a}(X) = Φ_{a+2}(X) Φ_a(X) - ⌊(a+1)/2⌋^2 X^{a-1} (X - 1)^2` in `ℤ[X]`. -/
noncomputable def lecuonaCorePoly (a : ℕ) : Polynomial ℤ :=
  altGeomSum (a + 2) * altGeomSum a -
    (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1) * (Polynomial.X - 1) ^ 2

/-- Unfolded definition of `PaperLib.KnotTheory.lecuonaCorePoly`. -/
theorem lecuonaCorePoly_def (a : ℕ) :
    lecuonaCorePoly a = altGeomSum (a + 2) * altGeomSum a -
      (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1) * (Polynomial.X - 1) ^ 2 := by
  rfl

/-- At `a = 0`, `lecuonaCorePoly 0 = 0`. -/
@[simp, grind =] theorem lecuonaCorePoly_zero : lecuonaCorePoly 0 = 0 := by simp [lecuonaCorePoly]

private lemma mul_X_add_one_altGeomSum :
    ∀ m : ℕ, (Polynomial.X + 1) * altGeomSum m = 1 - (-Polynomial.X) ^ m
  | 0 => by simp
  | m + 1 => by rw [altGeomSum_succ, mul_add, mul_X_add_one_altGeomSum m, pow_succ]; ring

private lemma neg_X_pow_odd {m : ℕ} (hm : Odd m) :
    (-Polynomial.X : Polynomial ℤ) ^ m = -Polynomial.X ^ m := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add, pow_one, pow_mul, show (-Polynomial.X : Polynomial ℤ) ^ 2 = Polynomial.X ^ 2 by ring,
    ← pow_mul]; ring

/-- Cleared-denominator identity for Lecuona's core Alexander polynomial when `a` is odd. -/
theorem X_add_one_sq_mul_lecuonaCorePoly {a : ℕ} (ha : Odd a) :
    (Polynomial.X + 1) ^ 2 * lecuonaCorePoly a =
      (Polynomial.X ^ (a + 2) + 1) * (Polynomial.X ^ a + 1) -
        (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1) *
          (Polynomial.X ^ 2 - 1) ^ 2 := by
  have ha2 : Odd (a + 2) := by obtain ⟨k, rfl⟩ := ha; exact ⟨k + 1, by ring⟩
  have h1 : (Polynomial.X + 1) * altGeomSum (a + 2) = Polynomial.X ^ (a + 2) + 1 := by
    rw [mul_X_add_one_altGeomSum, neg_X_pow_odd ha2]; ring
  have h2 : (Polynomial.X + 1) * altGeomSum a = Polynomial.X ^ a + 1 := by
    rw [mul_X_add_one_altGeomSum, neg_X_pow_odd ha]; ring
  calc
    (Polynomial.X + 1) ^ 2 * lecuonaCorePoly a
      = ((Polynomial.X + 1) * altGeomSum (a + 2)) * ((Polynomial.X + 1) * altGeomSum a) -
          (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1) *
            ((Polynomial.X + 1) ^ 2 * (Polynomial.X - 1) ^ 2) := by rw [lecuonaCorePoly]; ring
    _ = (Polynomial.X ^ (a + 2) + 1) * (Polynomial.X ^ a + 1) -
          (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1) *
            (Polynomial.X ^ 2 - 1) ^ 2 := by rw [h1, h2]; ring

/-- For every odd `a : ℕ`, `(lecuonaCorePoly a).eval 1 = 1`. -/
theorem eval_one_lecuonaCorePoly {a : ℕ} (ha : Odd a) : (lecuonaCorePoly a).eval 1 = 1 := by
  have h := congrArg (Polynomial.eval 1) (X_add_one_sq_mul_lecuonaCorePoly ha)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at h
  norm_num at h; omega

private lemma eval_neg_one_altGeomSum (m : ℕ) : (altGeomSum m).eval (-1) = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [altGeomSum_succ, Polynomial.eval_add, ih]
    simp [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]

/-- For every odd `a : ℕ`, `(lecuonaCorePoly a).eval (-1) = -1`. -/
theorem eval_neg_one_lecuonaCorePoly {a : ℕ} (ha : Odd a) : (lecuonaCorePoly a).eval (-1) = -1 := by
  obtain ⟨k, rfl⟩ := ha
  have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [lecuonaCorePoly, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    show 2 * k + 1 - 1 = 2 * k by omega]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_natCast, eval_neg_one_altGeomSum, hpow]; push_cast; ring

private lemma eval_zero_altGeomSum : ∀ {m : ℕ}, 1 ≤ m → (altGeomSum m).eval 0 = 1
  | 0, hm => by omega
  | 1, _ => by simp [altGeomSum]
  | m + 2, _ => by
    rw [altGeomSum_succ, Polynomial.eval_add, eval_zero_altGeomSum (Nat.succ_pos m)]
    simp [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]

/-- For every `a ≥ 2`, `(lecuonaCorePoly a).eval 0 = 1`. -/
theorem eval_zero_lecuonaCorePoly {a : ℕ} (ha : 2 ≤ a) : (lecuonaCorePoly a).eval 0 = 1 := by
  simp only [lecuonaCorePoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (show a - 1 ≠ 0 by omega),
    eval_zero_altGeomSum (show 1 ≤ a + 2 by omega), eval_zero_altGeomSum (show 1 ≤ a by omega),
    mul_zero, zero_mul, sub_zero, one_mul]

private lemma natDegree_sum_range_neg_X_lt :
    ∀ d : ℕ, 0 < d → (∑ j ∈ Finset.range d, (-Polynomial.X : Polynomial ℤ) ^ j).natDegree < d
  | 0, hd => by omega
  | 1, _ => by simp
  | d + 2, _ => by
    rw [Finset.sum_range_succ]
    have ih := natDegree_sum_range_neg_X_lt (d + 1) (Nat.succ_pos d)
    have hpow : ((-Polynomial.X : Polynomial ℤ) ^ (d + 1)).natDegree ≤ d + 1 :=
      (Polynomial.natDegree_pow_le (p := (-Polynomial.X : Polynomial ℤ)) (n := d + 1)).trans
        (by simp)
    exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)

private lemma monic_and_natDegree_altGeomSum {m : ℕ} (hm : Odd m) :
    (altGeomSum m).Monic ∧ (altGeomSum m).natDegree = m - 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [altGeomSum, Finset.sum_range_succ, add_comm, pow_mul,
    show (-Polynomial.X : Polynomial ℤ) ^ 2 = Polynomial.X ^ 2 by ring, ← pow_mul]
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  have hdeg_lt : (∑ j ∈ Finset.range (2 * k), (-Polynomial.X : Polynomial ℤ) ^ j).natDegree <
      (Polynomial.X ^ (2 * k) : Polynomial ℤ).natDegree := by
    rw [Polynomial.natDegree_X_pow]; exact natDegree_sum_range_neg_X_lt (2 * k) (by omega)
  refine ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow (2 * k))
    (Polynomial.degree_lt_degree hdeg_lt), ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]; omega

private lemma monic_and_natDegree_lecuonaCorePoly_aux {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) :
    (lecuonaCorePoly a).Monic ∧ (lecuonaCorePoly a).natDegree = 2 * a := by
  have ha2 : Odd (a + 2) := by obtain ⟨k, rfl⟩ := ha; exact ⟨k + 1, by ring⟩
  obtain ⟨hm1, hd1⟩ := monic_and_natDegree_altGeomSum ha2
  obtain ⟨hm2, hd2⟩ := monic_and_natDegree_altGeomSum ha
  let P := altGeomSum (a + 2) * altGeomSum a
  let Q := (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1) * (Polynomial.X - 1) ^ 2
  have hPm : P.Monic := hm1.mul hm2
  have hPd : P.natDegree = 2 * a := by rw [hm1.natDegree_mul hm2, hd1, hd2]; omega
  have hQd : Q.natDegree < P.natDegree := by
    rw [hPd]
    have h1 : ((((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2).natDegree = 0 := by
      rw [← Polynomial.C_eq_natCast, ← map_pow, Polynomial.natDegree_C]
    have h2 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
      rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) by
        simp [sub_eq_add_neg], Polynomial.natDegree_X_add_C]
    calc
      Q.natDegree ≤ ((((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2 * Polynomial.X ^ (a - 1)).natDegree +
          ((Polynomial.X - 1 : Polynomial ℤ) ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2).natDegree +
          (Polynomial.X ^ (a - 1) : Polynomial ℤ).natDegree +
          2 * (Polynomial.X - 1 : Polynomial ℤ).natDegree := by
        have := Polynomial.natDegree_mul_le
          (p := (((a + 1) / 2 : ℕ) : Polynomial ℤ) ^ 2) (q := Polynomial.X ^ (a - 1))
        have := Polynomial.natDegree_pow_le (p := (Polynomial.X - 1 : Polynomial ℤ)) (n := 2)
        omega
      _ = a + 1 := by rw [h1, Polynomial.natDegree_X_pow, h2]; omega
      _ < 2 * a := by omega
  have hnegQ : (-Q).natDegree < P.natDegree := by rwa [Polynomial.natDegree_neg]
  rw [lecuonaCorePoly_def, sub_eq_add_neg]
  exact ⟨hPm.add_of_left (Polynomial.degree_lt_degree hnegQ),
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hnegQ).trans hPd⟩

/-- For every odd `a ≥ 3`, `lecuonaCorePoly a` is monic in `ℤ[X]`. -/
theorem monic_lecuonaCorePoly {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) : (lecuonaCorePoly a).Monic :=
  (monic_and_natDegree_lecuonaCorePoly_aux ha ha3).1

/-- For every odd `a ≥ 3`, `lecuonaCorePoly a` has degree `2 * a`. -/
theorem natDegree_lecuonaCorePoly {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) :
    (lecuonaCorePoly a).natDegree = 2 * a :=
  (monic_and_natDegree_lecuonaCorePoly_aux ha ha3).2

/-- For every odd `a : ℕ`, `lecuonaCorePoly a ≠ 0`. -/
theorem lecuonaCorePoly_ne_zero {a : ℕ} (ha : Odd a) : lecuonaCorePoly a ≠ 0 := fun h0 ↦ by
  have h := eval_one_lecuonaCorePoly ha; rw [h0, Polynomial.eval_zero] at h; omega

end PaperLib.KnotTheory
