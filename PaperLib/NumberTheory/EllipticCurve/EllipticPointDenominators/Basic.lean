module

public import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Denominator
public import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Multiples
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.Curve37a1
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.NumberTheory.Height.NumberField
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic

/-!
# Denominator Ideals and Point Denominators on Integral Weierstrass Curves

For an integral Weierstrass model `E : WeierstrassCurve ℤ` and a rational point
`P : (E.baseChange ℚ).toAffine.Point`, this module defines the canonical positive point
denominator `pointDenom E P : ℕ` (taking `1` at infinity and the unique `d > 0` with
`x.den = d²`, `y.den = d³` on affine points `P = (x, y)`) together with the reduced integer
numerators `pointNumX E P` and `pointNumY E P`, establishing their lowest-terms Jacobian
presentation, division-polynomial divisibility along scalar multiples, variable-change
denominator comparisons, logarithmic height lower bounds, and explicit witnesses.

## Main declarations

- `PaperLib.WeierstrassCurve.pointDenom`, `PaperLib.WeierstrassCurve.pointNumX`,
  `PaperLib.WeierstrassCurve.pointNumY`: canonical positive root denominator and reduced
  integer numerators of a rational point on `E : WeierstrassCurve ℤ`.
- `PaperLib.WeierstrassCurve.pointDenom_neg`,
  `PaperLib.WeierstrassCurve.pointDenom_eq_one_iff_mem_integralPointSet`,
  `PaperLib.WeierstrassCurve.pointDenom_eq_one_iff_mem_integralPoints`: negation invariance
  and characterization of integral points via `pointDenom E P = 1`.
- `PaperLib.WeierstrassCurve.coprime_pointNumX_pointDenom`,
  `PaperLib.WeierstrassCurve.coprime_pointNumY_pointDenom`,
  `PaperLib.WeierstrassCurve.eq_some_pointNumX_div_pointDenom_sq_cube`,
  `PaperLib.WeierstrassCurve.existsUnique_coprime_eq_div_sq_cube`: lowest-terms presentation
  `P = (X / Z², Y / Z³)` with `Z > 0` and `gcd(|X|, Z) = gcd(|Y|, Z) = 1`.
- `PaperLib.WeierstrassCurve.pointDenom_dvd_pointDenom_zsmul`,
  `PaperLib.WeierstrassCurve.pointDenom_dvd_pointDenom_nsmul`,
  `PaperLib.WeierstrassCurve.pointDenom_dvd_pointDenom_of_dvd`,
  `PaperLib.WeierstrassCurve.pointDenom_nsmul_dvd_of_dvd`: division-polynomial denominator
  divisibility `pointDenom E (r • P) ∣ pointDenom E (n • P)` whenever `r ∣ n` and `n • P ≠ 0`.
- `PaperLib.WeierstrassCurve.pointDenom_dvd_of_x_eq`,
  `PaperLib.WeierstrassCurve.pointDenom_dvd_mul_of_x_eq`,
  `PaperLib.WeierstrassCurve.pointEquivOfVariableChange`,
  `PaperLib.WeierstrassCurve.pointDenom_variableChange_dvd`,
  `PaperLib.WeierstrassCurve.pointDenom_dvd_mul_variableChange`,
  `PaperLib.WeierstrassCurve.pointDenom_pointEquivVariableChange`: denominator comparison
  under rational changes of variables with integral scaling and translation.
- `PaperLib.WeierstrassCurve.two_mul_log_pointDenom_le_naiveHeight`,
  `PaperLib.WeierstrassCurve.exists_two_mul_log_pointDenom_le_canonicalHeight_add`:
  logarithmic denominator lower bounds in terms of the naïve and canonical heights.
- `PaperLib.WeierstrassCurve.pointDenom_nonIntegralTwoTorsionPoint`,
  `PaperLib.WeierstrassCurve.pointDenom_curve37a1Point`,
  `PaperLib.WeierstrassCurve.pointDenom_two_nsmul_curve37a1Point`,
  `PaperLib.WeierstrassCurve.pointDenom_eight_nsmul_curve37a1Point`,
  `PaperLib.WeierstrassCurve.pointDenom_eight_nsmul_curve37a1Point_gt_one`: concrete
  witnesses on `nonIntegralTwoTorsionCurve` and `curve37a1`.
-/

public section

open Polynomial

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Point Denominator and Reduced Numerators -/

section DefsAndBasicAPI

/-- The canonical positive point denominator `d : ℕ` of a rational point `P` on an integral
Weierstrass curve `E : WeierstrassCurve ℤ`: equal to `1` at the point at infinity `0`, and equal
to the unique `d > 0` with `x.den = d ^ 2` and `y.den = d ^ 3` at an affine point `.some x y hns`.
-/
@[expose] noncomputable def pointDenom (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) : ℕ :=
  match P with
  | 0 => 1
  | .some _ _ hns => pointRootDen E hns.left

/-- The reduced integer `x`-numerator of a rational point `P` on `E : WeierstrassCurve ℤ`, equal
to `0` at infinity and `x.num` at `.some x y hns`. -/
@[expose] def pointNumX (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) : ℤ :=
  match P with
  | 0 => 0
  | .some x _ _ => x.num

/-- The reduced integer `y`-numerator of a rational point `P` on `E : WeierstrassCurve ℤ`, equal
to `1` at infinity and `y.num` at `.some x y hns`. -/
@[expose] def pointNumY (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) : ℤ :=
  match P with
  | 0 => 1
  | .some _ y _ => y.num

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.pointDenom`. -/
theorem pointDenom_def (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    pointDenom E P = match P with
      | 0 => 1
      | .some _ _ hns => pointRootDen E hns.left :=
  rfl

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.pointNumX`. -/
theorem pointNumX_def (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    pointNumX E P = match P with
      | 0 => 0
      | .some x _ _ => x.num :=
  rfl

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.pointNumY`. -/
theorem pointNumY_def (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    pointNumY E P = match P with
      | 0 => 1
      | .some _ y _ => y.num :=
  rfl

/-- The point denominator at the point at infinity `0` is `1`. -/
@[simp, grind =]
theorem pointDenom_zero (E : WeierstrassCurve ℤ) :
    pointDenom E (0 : (E.baseChange ℚ).toAffine.Point) = 1 :=
  rfl

/-- The point denominator at a nonsingular affine point `.some x y hns` equals
`pointRootDen E hns.left`. -/
@[simp, grind =]
theorem pointDenom_some (E : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    pointDenom E (.some x y hns) = pointRootDen E hns.left :=
  rfl

/-- The reduced `x`-numerator at the point at infinity `0` is `0`. -/
@[simp, grind =]
theorem pointNumX_zero (E : WeierstrassCurve ℤ) :
    pointNumX E (0 : (E.baseChange ℚ).toAffine.Point) = 0 :=
  rfl

/-- The reduced `x`-numerator at a nonsingular affine point `.some x y hns` is `x.num`. -/
@[simp, grind =]
theorem pointNumX_some (E : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    pointNumX E (.some x y hns) = x.num :=
  rfl

/-- The reduced `y`-numerator at the point at infinity `0` is `1`. -/
@[simp, grind =]
theorem pointNumY_zero (E : WeierstrassCurve ℤ) :
    pointNumY E (0 : (E.baseChange ℚ).toAffine.Point) = 1 :=
  rfl

/-- The reduced `y`-numerator at a nonsingular affine point `.some x y hns` is `y.num`. -/
@[simp, grind =]
theorem pointNumY_some (E : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    pointNumY E (.some x y hns) = y.num :=
  rfl

/-- The point denominator `pointDenom E P` is strictly positive for every rational point `P`. -/
theorem pointDenom_pos (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    0 < pointDenom E P := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · exact pointRootDen_pos E hns.left

/-- Every rational point `P` satisfies `1 ≤ pointDenom E P`. -/
theorem one_le_pointDenom (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    1 ≤ pointDenom E P :=
  pointDenom_pos E P

/-- Real-cast lower bound `(1 : ℝ) ≤ (pointDenom E P : ℝ)` for every rational point `P`. -/
theorem one_le_pointDenom_real (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    (1 : ℝ) ≤ (pointDenom E P : ℝ) := by
  exact_mod_cast one_le_pointDenom E P

/-- The square of `pointDenom E (.some x y hns)` equals `x.den`. -/
@[grind =]
theorem pointDenom_sq_eq_den (E : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    pointDenom E (.some x y hns) ^ 2 = x.den :=
  pointRootDen_sq E hns.left

/-- The cube of `pointDenom E (.some x y hns)` equals `y.den`. -/
@[grind =]
theorem pointDenom_cube_eq_den (E : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    pointDenom E (.some x y hns) ^ 3 = y.den :=
  pointRootDen_cube E hns.left

/-- `pointDenom E (.some x y hns)` agrees with the exact integer square root `x.den.sqrt`. -/
theorem pointDenom_eq_sqrt (E : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (E.baseChange ℚ).toAffine.Nonsingular x y) :
    pointDenom E (.some x y hns) = x.den.sqrt :=
  pointRootDen_eq_sqrt E hns.left

/-- Negation preserves the point denominator `pointDenom`. -/
@[simp, grind =]
theorem pointDenom_neg (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    pointDenom E (-P) = pointDenom E P := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · rw [Affine.Point.neg_some, pointDenom_some, pointDenom_some,
      pointRootDen_eq_sqrt E, pointRootDen_eq_sqrt E]

/-- Negation preserves the reduced `x`-numerator `pointNumX`. -/
@[simp, grind =]
theorem pointNumX_neg (E : WeierstrassCurve ℤ) (P : (E.baseChange ℚ).toAffine.Point) :
    pointNumX E (-P) = pointNumX E P := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · rfl

/-- A nonzero rational point `P` has `pointDenom E P = 1` if and only if `P` lies in
`integralPointSet E ℚ`. -/
@[grind =]
theorem pointDenom_eq_one_iff_mem_integralPointSet (E : WeierstrassCurve ℤ)
    {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) :
    pointDenom E P = 1 ↔ P ∈ integralPointSet E ℚ := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP
  rw [pointDenom_some, pointRootDen_eq_one_iff E,
    some_mem_integralPointSet_iff_isInteger_x E]

/-- On an elliptic curve `E : WeierstrassCurve ℤ`, a nonzero rational point `P` has
`pointDenom E P = 1` if and only if `P` belongs to `E.integralPoints`. -/
@[simp]
theorem pointDenom_eq_one_iff_mem_integralPoints (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) :
    pointDenom E P = 1 ↔ P ∈ E.integralPoints := by
  rw [← integralPointSet_rat_eq_integralPoints E]
  exact pointDenom_eq_one_iff_mem_integralPointSet E hP

/-- The reduced `x`-numerator `(pointNumX E P).natAbs` is coprime to `pointDenom E P` for every
rational point `P`. -/
theorem coprime_pointNumX_pointDenom (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) :
    (pointNumX E P).natAbs.Coprime (pointDenom E P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · exact (coprime_num_pointRootDen E hns.left).1

/-- The reduced `y`-numerator `(pointNumY E P).natAbs` is coprime to `pointDenom E P` for every
rational point `P`. -/
theorem coprime_pointNumY_pointDenom (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) :
    (pointNumY E P).natAbs.Coprime (pointDenom E P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · exact (coprime_num_pointRootDen E hns.left).2

/-- Every nonzero rational point `P` on `E` equals
`.some (pointNumX E P / pointDenom E P ^ 2) (pointNumY E P / pointDenom E P ^ 3) hns`. -/
theorem eq_some_pointNumX_div_pointDenom_sq_cube (E : WeierstrassCurve ℤ)
    {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) :
    ∃ hns : (E.baseChange ℚ).toAffine.Nonsingular
        ((pointNumX E P : ℚ) / (pointDenom E P : ℚ) ^ 2)
        ((pointNumY E P : ℚ) / (pointDenom E P : ℚ) ^ 3),
      P = .some _ _ hns := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP
  obtain ⟨hx, hy⟩ := eq_num_div_pointRootDen_sq_and_cube E hns.left
  simp only [pointNumX_some, pointNumY_some, pointDenom_some]
  refine ⟨by simpa only [← hx, ← hy] using hns, ?_⟩
  rw [Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

/-- Helper identifying a coprime fraction `q = (num : ℚ) / (den : ℚ)` with `(q.num, q.den)`. -/
private lemma eq_num_and_eq_den_of_coprime (q : ℚ) {n : ℤ} {d : ℕ} (hd : 0 < d)
    (hcop : n.natAbs.Coprime d) (hq : q = (n : ℚ) / (d : ℚ)) :
    n = q.num ∧ d = q.den := by
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmul_q : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
    have hq' : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq'] at hq
    field_simp at hq
    linear_combination hq
  have hmul_z : q.num * (d : ℤ) = n * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_nat : q.num.natAbs * d = n.natAbs * q.den := by
    have h := congrArg Int.natAbs hmul_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hd_dvd : d ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  have hq_dvd : q.den ∣ d :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by linarith⟩
  have hden_eq : d = q.den := Nat.dvd_antisymm hd_dvd hq_dvd
  have hnum_eq : n = q.num := by
    rw [hden_eq] at hmul_z
    exact (mul_right_cancel₀ (Int.natCast_ne_zero.mpr q.den_nz) hmul_z).symm
  exact ⟨hnum_eq, hden_eq⟩

private lemma isCoprime_natCast_int {a : ℕ} {b : ℤ} (h : a.Coprime b.natAbs) :
    IsCoprime (a : ℤ) b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa only [Int.gcd, Int.natAbs_natCast] using h

/-- Every nonzero rational point `P` on `E` admits a unique lowest-terms presentation `(X, Y, Z)`
with `Z > 0`, `X.natAbs.Coprime Z`, `Y.natAbs.Coprime Z`, and
`P = (X / Z ^ 2, Y / Z ^ 3)`. -/
theorem existsUnique_coprime_eq_div_sq_cube (E : WeierstrassCurve ℤ)
    {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) :
    ∃! t : ℤ × ℤ × ℕ,
      0 < t.2.2 ∧ t.1.natAbs.Coprime t.2.2 ∧ t.2.1.natAbs.Coprime t.2.2 ∧
        ∃ hns : (E.baseChange ℚ).toAffine.Nonsingular
            ((t.1 : ℚ) / (t.2.2 : ℚ) ^ 2) ((t.2.1 : ℚ) / (t.2.2 : ℚ) ^ 3),
          P = .some _ _ hns := by
  refine ⟨(pointNumX E P, pointNumY E P, pointDenom E P),
    ⟨pointDenom_pos E P, coprime_pointNumX_pointDenom E P,
      coprime_pointNumY_pointDenom E P, eq_some_pointNumX_div_pointDenom_sq_cube E hP⟩, ?_⟩
  rintro ⟨X, Y, Z⟩ ⟨hZ_pos, hXZ, -, hns', hEq⟩
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP
  rw [Affine.Point.some.injEq] at hEq
  rcases hEq with ⟨hx, hy⟩
  simp only [pointNumX_some, pointNumY_some, pointDenom_some]
  have hZ2_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
  have hXZ2 : X.natAbs.Coprime (Z ^ 2) := hXZ.pow_right 2
  have hx' : x = (X : ℚ) / ((Z ^ 2 : ℕ) : ℚ) := by
    simpa only [Nat.cast_pow] using hx
  obtain ⟨rfl, hZ2_eq⟩ := eq_num_and_eq_den_of_coprime x hZ2_pos hXZ2 hx'
  have hZ_eq : Z = pointRootDen E hns.left := by
    rw [← pointRootDen_sq E hns.left] at hZ2_eq
    exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hZ2_eq
  subst hZ_eq
  have hy' : (y.num : ℚ) / (pointRootDen E hns.left : ℚ) ^ 3 =
      (Y : ℚ) / (pointRootDen E hns.left : ℚ) ^ 3 := by
    rw [← hy, ← (eq_num_div_pointRootDen_sq_and_cube E hns.left).2]
  have hd_ne : (pointRootDen E hns.left : ℚ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr (pointRootDen_pos E hns.left).ne')
  have hY_eq : Y = y.num := by
    exact_mod_cast ((div_left_inj₀ hd_ne).mp hy').symm
  subst hY_eq
  rfl

end DefsAndBasicAPI

/-! ### 2. Division-Polynomial Denominator Divisibility Along Multiples -/

section MultipleDivisibility

/-- Homogenized integer evaluation `∑ i ∈ range (m + 1), f.coeff i * a ^ i * b ^ (m - i)`. -/
private def homEval (f : ℤ[X]) (m : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), f.coeff i * a ^ i * b ^ (m - i)

private lemma cast_homEval_eq {f : ℤ[X]} {m : ℕ} (hm : f.natDegree ≤ m) (a : ℤ) {b : ℤ}
    (hb : (b : ℚ) ≠ 0) :
    ((homEval f m a b : ℤ) : ℚ) =
      (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) * (b : ℚ) ^ m := by
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree < m + 1 :=
    (natDegree_map_le : (f.map (Int.castRingHom ℚ)).natDegree ≤ f.natDegree).trans_lt
      (Nat.lt_succ_of_le hm)
  rw [eval_eq_sum_range' hdeg, Finset.sum_mul, homEval]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  field_simp
  rw [mul_assoc _ ((b : ℚ) ^ (m - i)), ← pow_add, Nat.sub_add_cancel him]

private lemma dvd_homEval_of_natDegree_lt {f : ℤ[X]} {m : ℕ} (hm : f.natDegree < m)
    (a b : ℤ) :
    b ∣ homEval f m a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [homEval, Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt hm, zero_mul, zero_mul,
    add_zero]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hik : i < k + 1 := Finset.mem_range.mp hi
  exact (dvd_pow_self b (by omega : k + 1 - i ≠ 0)).mul_left _

private lemma isCoprime_homEval_of_monic {f : ℤ[X]} {m : ℕ} (hcoeff : f.coeff m = 1)
    {a b : ℤ} (hcop : IsCoprime a b) :
    IsCoprime (homEval f m a b) b := by
  rw [homEval, Finset.sum_range_succ, hcoeff, one_mul, Nat.sub_self, pow_zero, mul_one]
  set S : ℤ := ∑ i ∈ Finset.range m, f.coeff i * a ^ i * b ^ (m - i)
  have hbS : b ∣ S := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    exact (dvd_pow_self b (by omega : m - i ≠ 0)).mul_left _
  obtain ⟨q, hq⟩ := hbS
  rw [hq, add_comm]
  exact (hcop.pow_left (m := m)).add_mul_left_left q

/-- For any rational point `P` on `E : WeierstrassCurve ℤ` and any `n : ℤ` with `n • P ≠ 0`, the
denominator `pointDenom E P` divides `pointDenom E (n • P)`. -/
theorem pointDenom_dvd_pointDenom_zsmul (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) (n : ℤ) (hnP : n • P ≠ 0) :
    pointDenom E P ∣ pointDenom E (n • P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · rw [← Affine.Point.zero_def, pointDenom_zero]
    exact one_dvd _
  have hn : n ≠ 0 := by
    rintro rfl
    exact hnP (zero_zsmul _)
  obtain ⟨x', y', hns', hnP_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hnP
  set z : ℕ := pointDenom E (.some x y hns)
  set z' : ℕ := pointDenom E (.some x' y' hns')
  have hz_pos : 0 < z := pointDenom_pos E _
  have hz'_pos : 0 < z' := pointDenom_pos E _
  have hz_ne : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz_pos.ne'
  have hz'_ne : (z' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz'_pos.ne'
  have hx_eq : x = (x.num : ℚ) / (z : ℚ) ^ 2 :=
    (eq_num_div_pointRootDen_sq_and_cube E hns.left).1
  have hx'_eq : x' = (x'.num : ℚ) / (z' : ℚ) ^ 2 :=
    (eq_num_div_pointRootDen_sq_and_cube E hns'.left).1
  set d : ℕ := n.natAbs ^ 2
  have hd_pos : 0 < d := sq_pos_of_pos (Int.natAbs_pos.mpr hn)
  set b : ℤ := ((z ^ 2 : ℕ) : ℤ)
  have hb_ne : (b : ℚ) ≠ 0 := by
    push_cast [b]
    exact pow_ne_zero 2 hz_ne
  have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (E.baseChange ℚ) hns hns' hnP_eq
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, WeierstrassCurve.map_Φ,
    algebraMap_int_eq] at hid
  have hcleared_q :
      (x'.num : ℚ) * ((homEval (E.ΨSq n) d x.num b : ℤ) : ℚ) =
        ((z' ^ 2 : ℕ) : ℚ) * ((homEval (E.Φ n) d x.num b : ℤ) : ℚ) := by
    have hΨ_deg : (E.ΨSq n).natDegree ≤ d := (E.natDegree_ΨSq_le n).trans (Nat.sub_le _ 1)
    have hΦ_deg : (E.Φ n).natDegree ≤ d := E.natDegree_Φ_le n
    rw [cast_homEval_eq hΨ_deg x.num hb_ne, cast_homEval_eq hΦ_deg x.num hb_ne]
    have hx_b : x = (x.num : ℚ) / (b : ℚ) := by
      nth_rw 1 [hx_eq]
      push_cast [b]
      rfl
    have hx'_mul : ((z' ^ 2 : ℕ) : ℚ) * x' = (x'.num : ℚ) := by
      nth_rw 1 [hx'_eq]
      rw [Nat.cast_pow]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 hz'_ne)
    rw [← hx_b, ← hid]
    calc
      (x'.num : ℚ) * (((E.ΨSq n).map (Int.castRingHom ℚ)).eval x * (b : ℚ) ^ d)
          = (((z' ^ 2 : ℕ) : ℚ) * x') *
              (((E.ΨSq n).map (Int.castRingHom ℚ)).eval x * (b : ℚ) ^ d) := by
            rw [hx'_mul]
      _ = ((z' ^ 2 : ℕ) : ℚ) *
            (x' * ((E.ΨSq n).map (Int.castRingHom ℚ)).eval x * (b : ℚ) ^ d) := by
            ring
  have hcleared :
      x'.num * homEval (E.ΨSq n) d x.num b =
        ((z' ^ 2 : ℕ) : ℤ) * homEval (E.Φ n) d x.num b := by
    exact_mod_cast hcleared_q
  have hb_dvd_Ψ : b ∣ homEval (E.ΨSq n) d x.num b :=
    dvd_homEval_of_natDegree_lt
      ((E.natDegree_ΨSq_le n).trans_lt (Nat.sub_lt hd_pos one_pos)) x.num b
  have hb_dvd_rhs : b ∣ ((z' ^ 2 : ℕ) : ℤ) * homEval (E.Φ n) d x.num b := by
    rw [← hcleared]
    exact hb_dvd_Ψ.mul_left x'.num
  have hcop_xb : IsCoprime x.num b :=
    (isCoprime_natCast_int ((coprime_num_pointRootDen E hns.left).1.pow_right 2).symm).symm
  have hcop_Φb : IsCoprime b (homEval (E.Φ n) d x.num b) :=
    (isCoprime_homEval_of_monic (E.coeff_Φ n) hcop_xb).symm
  have hb_dvd_z'2 : z ^ 2 ∣ z' ^ 2 :=
    Int.ofNat_dvd.mp (hcop_Φb.dvd_of_dvd_mul_right hb_dvd_rhs)
  rw [hnP_eq]
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hb_dvd_z'2

/-- Natural-multiple companion of `pointDenom_dvd_pointDenom_zsmul`: for `n : ℕ` with `n • P ≠ 0`,
`pointDenom E P ∣ pointDenom E (n • P)`. -/
theorem pointDenom_dvd_pointDenom_nsmul (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) (n : ℕ) (hnP : n • P ≠ 0) :
    pointDenom E P ∣ pointDenom E (n • P) := by
  rw [← natCast_zsmul] at hnP ⊢
  exact pointDenom_dvd_pointDenom_zsmul E P (n : ℤ) hnP

/-- Divisibility monotonicity of point denominators along `ℤ`-multiples: if `r ∣ n` and
`n • P ≠ 0`, then `pointDenom E (r • P) ∣ pointDenom E (n • P)`. -/
theorem pointDenom_dvd_pointDenom_of_dvd (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) {r n : ℤ} (hrn : r ∣ n) (hnP : n • P ≠ 0) :
    pointDenom E (r • P) ∣ pointDenom E (n • P) := by
  obtain ⟨k, rfl⟩ := hrn
  rw [mul_comm, mul_smul] at hnP ⊢
  exact pointDenom_dvd_pointDenom_zsmul E (r • P) k hnP

/-- Divisibility monotonicity of point denominators along `ℕ`-multiples: if `r ∣ n` and
`n • P ≠ 0`, then `pointDenom E (r • P) ∣ pointDenom E (n • P)`. -/
theorem pointDenom_nsmul_dvd_of_dvd (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) {r n : ℕ} (hrn : r ∣ n) (hnP : n • P ≠ 0) :
    pointDenom E (r • P) ∣ pointDenom E (n • P) := by
  rw [← natCast_zsmul] at hnP ⊢
  rw [← natCast_zsmul]
  exact pointDenom_dvd_pointDenom_of_dvd E P (Int.natCast_dvd_natCast.mpr hrn) hnP

end MultipleDivisibility

/-! ### 3. Variable-Change Denominator Comparison -/

section VariableChangeComparison

private lemma cleared_x_transform_eq (E₁ E₂ : WeierstrassCurve ℤ) {x₁ y₁ x₂ y₂ : ℚ}
    (hns₁ : (E₁.baseChange ℚ).toAffine.Nonsingular x₁ y₁)
    (hns₂ : (E₂.baseChange ℚ).toAffine.Nonsingular x₂ y₂)
    {u₀ r₀ : ℤ} (hx : x₁ = (u₀ : ℚ) ^ 2 * x₂ + (r₀ : ℚ)) :
    x₁.num * (pointDenom E₂ (.some x₂ y₂ hns₂) : ℤ) ^ 2 =
      (u₀ ^ 2 * x₂.num + r₀ * (pointDenom E₂ (.some x₂ y₂ hns₂) : ℤ) ^ 2) *
        (pointDenom E₁ (.some x₁ y₁ hns₁) : ℤ) ^ 2 := by
  set d₁ : ℕ := pointDenom E₁ (.some x₁ y₁ hns₁)
  set d₂ : ℕ := pointDenom E₂ (.some x₂ y₂ hns₂)
  have hd₁_ne : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pointDenom_pos E₁ _).ne'
  have hd₂_ne : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pointDenom_pos E₂ _).ne'
  have hx₁ : x₁ = (x₁.num : ℚ) / (d₁ : ℚ) ^ 2 :=
    (eq_num_div_pointRootDen_sq_and_cube E₁ hns₁.left).1
  have hx₂ : x₂ = (x₂.num : ℚ) / (d₂ : ℚ) ^ 2 :=
    (eq_num_div_pointRootDen_sq_and_cube E₂ hns₂.left).1
  rw [hx₁, hx₂] at hx
  have hq : (x₁.num : ℚ) * (d₂ : ℚ) ^ 2 =
      ((u₀ : ℚ) ^ 2 * (x₂.num : ℚ) + (r₀ : ℚ) * (d₂ : ℚ) ^ 2) * (d₁ : ℚ) ^ 2 := by
    field_simp at hx
    linear_combination hx
  exact_mod_cast hq

/-- If `(x₁, y₁)` on `E₁` and `(x₂, y₂)` on `E₂` satisfy `x₁ = u₀ ^ 2 * x₂ + r₀` with
`u₀, r₀ : ℤ`, then `pointDenom E₁ (.some x₁ y₁ hns₁) ∣ pointDenom E₂ (.some x₂ y₂ hns₂)`. -/
theorem pointDenom_dvd_of_x_eq (E₁ E₂ : WeierstrassCurve ℤ) {x₁ y₁ x₂ y₂ : ℚ}
    (hns₁ : (E₁.baseChange ℚ).toAffine.Nonsingular x₁ y₁)
    (hns₂ : (E₂.baseChange ℚ).toAffine.Nonsingular x₂ y₂)
    {u₀ r₀ : ℤ} (hx : x₁ = (u₀ : ℚ) ^ 2 * x₂ + (r₀ : ℚ)) :
    pointDenom E₁ (.some x₁ y₁ hns₁) ∣ pointDenom E₂ (.some x₂ y₂ hns₂) := by
  set d₁ : ℕ := pointDenom E₁ (.some x₁ y₁ hns₁)
  set d₂ : ℕ := pointDenom E₂ (.some x₂ y₂ hns₂)
  have hint := cleared_x_transform_eq E₁ E₂ hns₁ hns₂ hx
  have hcop₁ : IsCoprime ((d₁ : ℤ) ^ 2) x₁.num := by
    rw [← Nat.cast_pow d₁ 2]
    exact isCoprime_natCast_int ((coprime_num_pointRootDen E₁ hns₁.left).1.symm.pow_left 2)
  have hdvd : (d₁ : ℤ) ^ 2 ∣ (d₂ : ℤ) ^ 2 :=
    hcop₁.dvd_of_dvd_mul_left ⟨u₀ ^ 2 * x₂.num + r₀ * (d₂ : ℤ) ^ 2, by rw [hint, mul_comm]⟩
  have hdvd_nat : d₁ ^ 2 ∣ d₂ ^ 2 := by
    rw [← Nat.cast_pow d₁ 2, ← Nat.cast_pow d₂ 2] at hdvd
    exact Int.ofNat_dvd.mp hdvd
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_nat

/-- If `(x₁, y₁)` on `E₁` and `(x₂, y₂)` on `E₂` satisfy `x₁ = u₀ ^ 2 * x₂ + r₀` with
`u₀, r₀ : ℤ`, then
`pointDenom E₂ (.some x₂ y₂ hns₂) ∣ u₀.natAbs * pointDenom E₁ (.some x₁ y₁ hns₁)`. -/
theorem pointDenom_dvd_mul_of_x_eq (E₁ E₂ : WeierstrassCurve ℤ) {x₁ y₁ x₂ y₂ : ℚ}
    (hns₁ : (E₁.baseChange ℚ).toAffine.Nonsingular x₁ y₁)
    (hns₂ : (E₂.baseChange ℚ).toAffine.Nonsingular x₂ y₂)
    {u₀ r₀ : ℤ} (hx : x₁ = (u₀ : ℚ) ^ 2 * x₂ + (r₀ : ℚ)) :
    pointDenom E₂ (.some x₂ y₂ hns₂) ∣ u₀.natAbs * pointDenom E₁ (.some x₁ y₁ hns₁) := by
  set d₁ : ℕ := pointDenom E₁ (.some x₁ y₁ hns₁)
  set d₂ : ℕ := pointDenom E₂ (.some x₂ y₂ hns₂)
  have hint := cleared_x_transform_eq E₁ E₂ hns₁ hns₂ hx
  have hrearr : (u₀ * (d₁ : ℤ)) ^ 2 * x₂.num =
      (d₂ : ℤ) ^ 2 * (x₁.num - r₀ * (d₁ : ℤ) ^ 2) := by
    linear_combination -hint
  have hcop₂ : IsCoprime ((d₂ : ℤ) ^ 2) x₂.num := by
    rw [← Nat.cast_pow d₂ 2]
    exact isCoprime_natCast_int ((coprime_num_pointRootDen E₂ hns₂.left).1.symm.pow_left 2)
  have hdvd : (d₂ : ℤ) ^ 2 ∣ (u₀ * (d₁ : ℤ)) ^ 2 :=
    hcop₂.dvd_of_dvd_mul_right ⟨x₁.num - r₀ * (d₁ : ℤ) ^ 2, hrearr⟩
  have hdvd_nat : d₂ ^ 2 ∣ (u₀.natAbs * d₁) ^ 2 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_nat

/-- Group isomorphism `(E₂.baseChange ℚ).toAffine.Point ≃+ (E₁.baseChange ℚ).toAffine.Point`
induced by an equality `D • (E₁.baseChange ℚ) = E₂.baseChange ℚ` for `D : VariableChange ℚ`. -/
noncomputable def pointEquivOfVariableChange {E₁ E₂ : WeierstrassCurve ℤ}
    (D : VariableChange ℚ) (hD : D • (E₁.baseChange ℚ) = E₂.baseChange ℚ) :
    (E₂.baseChange ℚ).toAffine.Point ≃+ (E₁.baseChange ℚ).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hD.symm).trans
    (Affine.Point.addEquivVariableChange (E₁.baseChange ℚ) D)

/-- `pointEquivOfVariableChange` fixes the point at infinity `0`. -/
@[simp]
theorem pointEquivOfVariableChange_zero {E₁ E₂ : WeierstrassCurve ℤ}
    (D : VariableChange ℚ) (hD : D • (E₁.baseChange ℚ) = E₂.baseChange ℚ) :
    pointEquivOfVariableChange D hD 0 = 0 :=
  map_zero _

/-- `pointEquivOfVariableChange` transforms the `x`-coordinate by `x ↦ D.u ^ 2 * x + D.r` for
every nonzero rational point `Q`. -/
@[simp]
theorem xCoord_pointEquivOfVariableChange {E₁ E₂ : WeierstrassCurve ℤ}
    (D : VariableChange ℚ) (hD : D • (E₁.baseChange ℚ) = E₂.baseChange ℚ)
    {Q : (E₂.baseChange ℚ).toAffine.Point} (hQ : Q ≠ 0) :
    (pointEquivOfVariableChange D hD Q).xCoord = (D.u : ℚ) ^ 2 * Q.xCoord + D.r := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ
  rw [pointEquivOfVariableChange, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some hD.symm, Affine.Point.coe_addEquivVariableChange,
    Affine.Point.equivVariableChange_some, Affine.Point.xCoord_some, Affine.Point.xCoord_some]

/-- `pointEquivOfVariableChange` transforms the `y`-coordinate by
`y ↦ D.u ^ 3 * y + D.u ^ 2 * D.s * x + D.t` for every nonzero rational point `Q`. -/
@[simp]
theorem yCoord_pointEquivOfVariableChange {E₁ E₂ : WeierstrassCurve ℤ}
    (D : VariableChange ℚ) (hD : D • (E₁.baseChange ℚ) = E₂.baseChange ℚ)
    {Q : (E₂.baseChange ℚ).toAffine.Point} (hQ : Q ≠ 0) :
    (pointEquivOfVariableChange D hD Q).yCoord =
      (D.u : ℚ) ^ 3 * Q.yCoord + (D.u : ℚ) ^ 2 * D.s * Q.xCoord + D.t := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ
  rw [pointEquivOfVariableChange, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some hD.symm, Affine.Point.coe_addEquivVariableChange,
    Affine.Point.equivVariableChange_some, Affine.Point.yCoord_some, Affine.Point.xCoord_some,
    Affine.Point.yCoord_some]

/-- Under a rational variable change `D • (E₁.baseChange ℚ) = E₂.baseChange ℚ` with integer scaling
`D.u = u₀` and integer translation `D.r = r₀`, the denominator on `E₁` divides the denominator on
`E₂`. -/
theorem pointDenom_variableChange_dvd {E₁ E₂ : WeierstrassCurve ℤ}
    (D : VariableChange ℚ) (hD : D • (E₁.baseChange ℚ) = E₂.baseChange ℚ)
    {u₀ r₀ : ℤ} (hu : (D.u : ℚ) = u₀) (hr : D.r = r₀)
    (Q : (E₂.baseChange ℚ).toAffine.Point) :
    pointDenom E₁ (pointEquivOfVariableChange D hD Q) ∣ pointDenom E₂ Q := by
  by_cases hQ : Q = 0
  · subst hQ
    simp
  have hP : pointEquivOfVariableChange D hD Q ≠ 0 :=
    fun h ↦ hQ ((pointEquivOfVariableChange D hD).injective (h.trans (map_zero _).symm))
  have hx := xCoord_pointEquivOfVariableChange D hD hQ
  rw [hu, hr] at hx
  conv_lhs => rw [← Affine.Point.some_coords hP]
  conv_rhs => rw [← Affine.Point.some_coords hQ]
  exact pointDenom_dvd_of_x_eq E₁ E₂ _ _ hx

/-- Under a rational variable change `D • (E₁.baseChange ℚ) = E₂.baseChange ℚ` with integer scaling
`D.u = u₀` and integer translation `D.r = r₀`, the denominator on `E₂` divides `u₀.natAbs` times
the denominator on `E₁`. -/
theorem pointDenom_dvd_mul_variableChange {E₁ E₂ : WeierstrassCurve ℤ}
    (D : VariableChange ℚ) (hD : D • (E₁.baseChange ℚ) = E₂.baseChange ℚ)
    {u₀ r₀ : ℤ} (hu : (D.u : ℚ) = u₀) (hr : D.r = r₀)
    (Q : (E₂.baseChange ℚ).toAffine.Point) :
    pointDenom E₂ Q ∣ u₀.natAbs * pointDenom E₁ (pointEquivOfVariableChange D hD Q) := by
  by_cases hQ : Q = 0
  · subst hQ
    simp
  have hP : pointEquivOfVariableChange D hD Q ≠ 0 :=
    fun h ↦ hQ ((pointEquivOfVariableChange D hD).injective (h.trans (map_zero _).symm))
  have hx := xCoord_pointEquivOfVariableChange D hD hQ
  rw [hu, hr] at hx
  conv_lhs => rw [← Affine.Point.some_coords hQ]
  conv_rhs => rw [← Affine.Point.some_coords hP]
  exact pointDenom_dvd_mul_of_x_eq E₁ E₂ _ _ hx

/-- An integral change of variables `C : VariableChange ℤ` preserves `pointDenom` identically under
`E.pointEquivVariableChange ℚ C`. -/
@[simp]
theorem pointDenom_pointEquivVariableChange (E : WeierstrassCurve ℤ) (C : VariableChange ℤ)
    (Q : ((C • E).baseChange ℚ).toAffine.Point) :
    pointDenom E (E.pointEquivVariableChange ℚ C Q) = pointDenom (C • E) Q := by
  rcases Q with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · rw [E.pointEquivVariableChange_some]
    generalize_proofs hns₁
    have hx : (((C.baseChange ℚ).u : ℚ) ^ 2 * x + (C.baseChange ℚ).r) =
        ((C.u : ℤ) : ℚ) ^ 2 * x + ((C.r : ℤ) : ℚ) := by
      simp [VariableChange.baseChange]
    have hdvd₁ := pointDenom_dvd_of_x_eq E (C • E) hns₁ hns hx
    have hdvd₂ := pointDenom_dvd_mul_of_x_eq E (C • E) hns₁ hns hx
    have hu_nat : (C.u : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp C.u.isUnit
    rw [hu_nat, one_mul] at hdvd₂
    exact Nat.dvd_antisymm hdvd₁ hdvd₂

end VariableChangeComparison

/-! ### 4. Naïve and Canonical Height Lower Bounds -/

section HeightBounds

/-- Logarithmic denominator lower bound against the naïve height:
`2 * Real.log (pointDenom E P : ℝ) ≤ P.naiveHeight` for every rational point `P` on `E`. -/
theorem two_mul_log_pointDenom_le_naiveHeight (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) :
    2 * Real.log (pointDenom E P : ℝ) ≤ P.naiveHeight := by
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · rw [pointDenom_some, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some,
      Matrix.cons_val_zero, Rat.logHeight₁_eq_log_max]
    set d : ℕ := pointRootDen E hns.left
    have hsq : (d : ℝ) ^ 2 = (x.den : ℝ) := by
      exact_mod_cast pointRootDen_sq E hns.left
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow (d : ℝ) 2, hsq]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero x.den_nz))
      (by exact_mod_cast le_max_right x.num.natAbs x.den)

/-- Logarithmic denominator lower bound against the Néron–Tate canonical height: on any elliptic
curve `E : WeierstrassCurve ℤ`, there exists `D ≥ 0` such that
`2 * Real.log (pointDenom E P : ℝ) ≤ P.canonicalHeight + D` for all rational points `P`. -/
theorem exists_two_mul_log_pointDenom_le_canonicalHeight_add (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ P : (E.baseChange ℚ).toAffine.Point,
      2 * Real.log (pointDenom E P : ℝ) ≤ P.canonicalHeight + D := by
  obtain ⟨D, hD⟩ := Affine.Point.abs_canonicalHeight_sub_naiveHeight_le
    (W := (E.baseChange ℚ).toAffine)
  have hD_nonneg : 0 ≤ D := by
    have h0 := hD 0
    simpa only [Affine.Point.canonicalHeight_zero, Affine.Point.naiveHeight_zero, sub_zero,
      abs_zero] using h0
  refine ⟨D, hD_nonneg, fun P ↦ ?_⟩
  have hdiff : P.naiveHeight - P.canonicalHeight ≤ D := by
    have hP := hD P
    rw [abs_sub_comm] at hP
    exact (abs_le.mp hP).2
  linarith [two_mul_log_pointDenom_le_naiveHeight E P]

end HeightBounds

/-! ### 5. Concrete Witnesses on `nonIntegralTwoTorsionCurve` and `curve37a1` -/

section ConcreteWitnesses

/-- On `nonIntegralTwoTorsionCurve` (`y² + x y + y = x³ + 2 x² - 3 x - 1`), the non-integral
`2`-torsion point `(-1/4, -3/8)` has point denominator `2`. -/
@[simp]
theorem pointDenom_nonIntegralTwoTorsionPoint :
    pointDenom nonIntegralTwoTorsionCurve nonIntegralTwoTorsionPoint = 2 := by
  rw [nonIntegralTwoTorsionPoint_def, pointDenom_some, pointRootDen_eq_sqrt]
  have hden : ((-1 / 4 : ℚ)).den = 4 := by norm_num
  rw [hden]
  exact Nat.sqrt_eq 2

/-- On Cremona curve `37a1` (`y² + y = x³ - x`), the generator `P = (0, 0)` has point denominator
`1`. -/
theorem pointDenom_curve37a1Point :
    pointDenom TauCeti.WorkedExamples.curve37a1 TauCeti.WorkedExamples.curve37a1Point = 1 := by
  rw [TauCeti.WorkedExamples.curve37a1Point_def, pointDenom_some, pointRootDen_eq_sqrt]
  norm_num

private lemma curve37a1_double_some {x y x' y' : ℚ}
    (hns : (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Nonsingular x y)
    (hns' : (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Nonsingular x' y')
    (hY : y ≠ -y - 1)
    (hx' : ((3 * x ^ 2 - 1) / (2 * y + 1)) ^ 2 - 2 * x = x')
    (hy' : -(((3 * x ^ 2 - 1) / (2 * y + 1)) * (x' - x) + y + 1) = y') :
    (2 : ℕ) • (Affine.Point.some x y hns :
        (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Point) =
      .some x' y' hns' := by
  have hY' : y ≠ (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.negY x y := by
    simpa [Affine.negY, WeierstrassCurve.baseChange] using hY
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hY', Affine.Point.some.injEq,
    Affine.slope_of_Y_ne rfl hY']
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
    WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_zero, map_one,
    map_neg]
  subst hx' hy'
  refine ⟨?_, ?_⟩ <;> ring

private lemma two_nsmul_curve37a1Point_some :
    (2 : ℕ) • TauCeti.WorkedExamples.curve37a1Point =
      .some 1 0 (TauCeti.WorkedExamples.nonsingular_curve37a1 (by norm_num)) := by
  rw [TauCeti.WorkedExamples.curve37a1Point_def]
  exact curve37a1_double_some _ _ (by norm_num) (by norm_num) (by norm_num)

private lemma four_nsmul_curve37a1Point_some :
    (4 : ℕ) • TauCeti.WorkedExamples.curve37a1Point =
      .some 2 (-3) (TauCeti.WorkedExamples.nonsingular_curve37a1 (by norm_num)) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul', two_nsmul_curve37a1Point_some]
  exact curve37a1_double_some _ _ (by norm_num) (by norm_num) (by norm_num)

private lemma eight_nsmul_curve37a1Point_some :
    (8 : ℕ) • TauCeti.WorkedExamples.curve37a1Point =
      .some (21 / 25) (-69 / 125)
        (TauCeti.WorkedExamples.nonsingular_curve37a1 (by norm_num)) := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, mul_nsmul', four_nsmul_curve37a1Point_some]
  exact curve37a1_double_some _ _ (by norm_num) (by norm_num) (by norm_num)

/-- On Cremona curve `37a1`, the double `2 • P = (1, 0)` of `P = (0, 0)` has point denominator
`1`. -/
theorem pointDenom_two_nsmul_curve37a1Point :
    pointDenom TauCeti.WorkedExamples.curve37a1
      ((2 : ℕ) • TauCeti.WorkedExamples.curve37a1Point) = 1 := by
  rw [two_nsmul_curve37a1Point_some, pointDenom_some, pointRootDen_eq_sqrt]
  norm_num

/-- On Cremona curve `37a1`, `8 • P = (21/25, -69/125)` has point denominator `5`. -/
theorem pointDenom_eight_nsmul_curve37a1Point :
    pointDenom TauCeti.WorkedExamples.curve37a1
      ((8 : ℕ) • TauCeti.WorkedExamples.curve37a1Point) = 5 := by
  rw [eight_nsmul_curve37a1Point_some, pointDenom_some, pointRootDen_eq_sqrt]
  have hden : ((21 / 25 : ℚ)).den = 25 := by norm_num
  rw [hden]
  exact Nat.sqrt_eq 5

/-- On Cremona curve `37a1`, `8 • P` is non-integral with `1 < pointDenom (8 • P)`. -/
theorem pointDenom_eight_nsmul_curve37a1Point_gt_one :
    1 < pointDenom TauCeti.WorkedExamples.curve37a1
      ((8 : ℕ) • TauCeti.WorkedExamples.curve37a1Point) := by
  rw [pointDenom_eight_nsmul_curve37a1Point]
  decide

end ConcreteWitnesses

end PaperLib.WeierstrassCurve

end
