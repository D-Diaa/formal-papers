/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.RingTheory.DedekindDomain.Factorization
public import TauCeti.RingTheory.Valuation.Discrete.Order

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Denominator Ideals, Exact $x$-Difference Factorizations, and Symmetric $x$-Identities

For an integral Weierstrass curve `W` over a Dedekind domain `R` with fraction field `K`, every
nonzero `K`-point `P = (x, y)` has poles of even order `2 ν_v(P)` in `x` and `3 ν_v(P)` in `y` at
each height-one prime `v` of `R`. Packaging these local pole exponents yields the denominator ideal
`D(P) = ∏ v ^ ν_v(P)` and coprime numerator ideals `A(P)`, `C(P)` with `(x) = A(P) D(P)⁻²` and
`(y) = C(P) D(P)⁻³`.

At any height-one prime `v` where at least one of two distinct, non-opposite points `Q, R'` has
nonsingular reduction, the valuation of `x(Q) - x(R')` satisfies the exact identity
`ord_v(x(Q) - x(R')) = ν_v(Q + R') + ν_v(Q - R') - 2 ν_v(Q) - 2 ν_v(R')`
in all characteristics (including `2` and `3`), giving the global fractional ideal factorization
`(x(Q) - x(R')) = D(Q + R') D(Q - R') D(Q)⁻² D(R')⁻²`.

When `ν_v(Q) ≥ 1`, the Weierstrass equation yields `ord_v(x³ / y² - 1) ≥ ν_v(Q)`, which forces the
`x`-numerator ideal `A(Q)` to be a square in the ray class group modulo `D(Q)` (and explicitly a
square in `(R / v^k)ˣ` for coprime integral coordinates). Finally, over any field `K`, we record
the sum/product formulas for `x(P ± Q)` and the symmetric four-point `x`-coordinate identity
underlying rank-2 elliptic nets.

## Main declarations

* **Part 1 — Local valuation and global denominator/numerator ideals**:
  `WeierstrassCurve.pointValuation`, `WeierstrassCurve.pointDenomIdeal`,
  `WeierstrassCurve.pointNumXIdeal`, `WeierstrassCurve.pointNumYIdeal`,
  `WeierstrassCurve.fractionalIdeal_x_eq`, `WeierstrassCurve.fractionalIdeal_y_eq`.
* **Part 2 — Exact local and global `x`-difference identities**:
  `WeierstrassCurve.valuation_x_sub_x`, `WeierstrassCurve.fractionalIdeal_x_sub_x`.
* **Part 3 — Ray-class square congruence**:
  `WeierstrassCurve.valuation_x_cube_div_y_sq_sub_one`,
  `WeierstrassCurve.ord_x_cube_div_y_sq_sub_one`,
  `WeierstrassCurve.mk_eq_sq_of_pointValuation_pos`,
  `WeierstrassCurve.pointNumXIdeal_eq_spanSingleton_mul_sq`.
* **Part 4 — Symmetric `x`-coordinate identities**:
  `WeierstrassCurve.addX_add_subX_eq`, `WeierstrassCurve.addX_mul_subX_eq`,
  `WeierstrassCurve.xCoord_four_point_identity`.
* **Non-vacuity witnesses**:
  `WeierstrassCurve.pointValuation_curveX3SubX_witness`,
  `WeierstrassCurve.pointDenomIdeal_curveX3SubX_witness`.
-/

public section

open scoped nonZeroDivisors WithZero
open IsDedekindDomain IsLocalRing

namespace WeierstrassCurve

/-! ### Part 1: Local point valuation and global denominator/numerator ideals -/

section LocalValuation

variable {F : Type*} [Field F]

/-- Every integral Weierstrass curve over a Dedekind domain `R` has an integral model over the
valuation subring of `v : HeightOneSpectrum R`. -/
lemma isIntegral_heightOneSpectrum_baseChange {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve R)
    (v : HeightOneSpectrum R) :
    WeierstrassCurve.IsIntegral (v.valuation K).valuationSubring (W.baseChange K) :=
  isIntegral_of_exists_lift _
    ⟨⟨algebraMap R K W.a₁, v.valuation_le_one W.a₁⟩, rfl⟩
    ⟨⟨algebraMap R K W.a₂, v.valuation_le_one W.a₂⟩, rfl⟩
    ⟨⟨algebraMap R K W.a₃, v.valuation_le_one W.a₃⟩, rfl⟩
    ⟨⟨algebraMap R K W.a₄, v.valuation_le_one W.a₄⟩, rfl⟩
    ⟨⟨algebraMap R K W.a₆, v.valuation_le_one W.a₆⟩, rfl⟩

private lemma ord_x_y_of_one_lt {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    let n : ℕ := (v.ord (x / y)).toNat
    0 < n ∧ v.ord x = -2 * (n : ℤ) ∧ v.ord y = -3 * (n : ℤ) ∧ v.ord (x / y) = (n : ℤ) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy1 : 1 < v y := hx.trans (Affine.valuation_x_lt_valuation_y v hxy hx)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have hord_x : v.ord x < 0 := by
    simpa using (Valuation.ord_lt_ord_iff_valuation_gt v (v.ne_zero_iff.mpr hx0)
      (by simp : v (1 : F) ≠ 0)).mpr (by simpa using hx)
  have h23 : 2 * v.ord y = 3 * v.ord x := by
    have hlog := congrArg (fun z : ℤᵐ⁰ ↦ -WithZero.log z)
      (Affine.valuation_y_sq_eq_valuation_x_cube v hxy hx)
    simp only [WithZero.log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hlog
    simp only [Valuation.ord_def]; linarith
  have hdiv := Valuation.ord_div v hx0 hy0
  have hn_cast : ((v.ord (x / y)).toNat : ℤ) = v.ord (x / y) := Int.toNat_of_nonneg (by omega)
  exact ⟨by omega, by omega, by omega, hn_cast.symm⟩

private noncomputable def localPointVal {W : Affine F} (v : Valuation F ℤᵐ⁰) (P : W.Point) : ℕ :=
  match P with | 0 => 0 | .some x y _ => if 1 < v x then (v.ord (x / y)).toNat else 0

private lemma localPointVal_pos_iff {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] (P : W.Point) : 0 < localPointVal v P ↔ 1 < v P.xCoord := by
  cases P with
  | zero => simp [localPointVal, ← Affine.Point.zero_def]
  | some x y h =>
    dsimp [localPointVal]; rw [Affine.Point.xCoord_some]
    split_ifs with hx
    · exact iff_of_true (ord_x_y_of_one_lt v h.left hx).1 hx
    · simp [hx]

private lemma localPointVal_eq_zero_iff {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] (P : W.Point) : localPointVal v P = 0 ↔ v P.xCoord ≤ 1 := by
  rw [← not_lt, ← localPointVal_pos_iff v P]; omega

private lemma local_ord_of_pos {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x y : F} {h : W.Nonsingular x y}
    (hpos : 0 < localPointVal v (.some x y h)) :
    v.ord x = -2 * (localPointVal v (.some x y h) : ℤ) ∧
    v.ord y = -3 * (localPointVal v (.some x y h) : ℤ) ∧
    v.ord (x / y) = (localPointVal v (.some x y h) : ℤ) := by
  have hx : 1 < v x := by simpa using (localPointVal_pos_iff v (.some x y h)).mp hpos
  dsimp [localPointVal]; rw [ite_eq_left hx]; exact (ord_x_y_of_one_lt v h.left hx).2

private lemma localPointVal_neg {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] (P : W.Point) : localPointVal v (-P) = localPointVal v P := by
  cases P with
  | zero => simp [← Affine.Point.zero_def]
  | some x y h =>
    rw [Affine.Point.neg_some]
    by_cases hx : 1 < v x
    · have h1 := (local_ord_of_pos v
        ((localPointVal_pos_iff v (.some x y h)).mpr (by simpa using hx))).1
      have h2 := (local_ord_of_pos v ((localPointVal_pos_iff v
        (.some x (W.negY x y) ((Affine.nonsingular_neg ..).mpr h))).mpr (by simpa using hx))).1
      omega
    · dsimp [localPointVal]; rw [ite_eq_right hx, ite_eq_right hx]

private lemma local_ord_x_eq_neg_two_mul_iff {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x y : F} {h : W.Nonsingular x y} {k : ℕ} (hk : 0 < k) :
    localPointVal v (.some x y h) = k ↔ x ≠ 0 ∧ v.ord x = -2 * (k : ℤ) := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hx0, hord⟩ ↦ ?_⟩
  · subst hEq; have hx : 1 < v x := by simpa using (localPointVal_pos_iff v (.some x y h)).mp hk
    exact ⟨by rintro rfl; simp at hx, (local_ord_of_pos v hk).1⟩
  · have hx : 1 < v x := by
      rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hx0), hord,
        ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hord' := (local_ord_of_pos v ((localPointVal_pos_iff v (.some x y h)).mpr
      (by rw [Affine.Point.xCoord_some]; exact hx))).1
    omega

/-- The local pole-order exponent `ν_v(P) : ℕ` of a point `P` on an integral Weierstrass curve `W`
over a Dedekind domain `R` at a height-one prime `v`. It is `0` when `P = 0` or `v(x(P)) ≤ 1`,
and otherwise the unique positive integer `n` such that `ord_v(x(P)) = -2n` and
`ord_v(y(P)) = -3n`. -/
@[expose] noncomputable def pointValuation {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) (v : HeightOneSpectrum R) (P : (W.baseChange K).toAffine.Point) : ℕ :=
  match P with
  | 0 => 0
  | .some x y _ => if 1 < v.valuation K x then ((v.valuation K).ord (x / y)).toNat else 0

private lemma localPointVal_eq_pointValuation {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve R)
    (v : HeightOneSpectrum R) (P : (W.baseChange K).toAffine.Point) :
    localPointVal (v.valuation K) P = pointValuation W v P := by cases P <;> rfl

section PointValuationAPI

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve R) (v : HeightOneSpectrum R)

lemma pointValuation_def (P : (W.baseChange K).toAffine.Point) :
    pointValuation W v P = match P with
      | 0 => 0
      | .some x y _ => if 1 < v.valuation K x then ((v.valuation K).ord (x / y)).toNat else 0 := rfl

@[simp]
lemma pointValuation_zero : pointValuation W v (0 : (W.baseChange K).toAffine.Point) = 0 := rfl

lemma pointValuation_some {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) :
    pointValuation W v (.some x y h) =
      if 1 < v.valuation K x then ((v.valuation K).ord (x / y)).toNat else 0 := rfl

/-- `pointValuation W v P > 0` iff `P` is a nonzero point whose `x`-coordinate has a pole at `v`. -/
lemma pointValuation_pos_iff (P : (W.baseChange K).toAffine.Point) :
    0 < pointValuation W v P ↔ 1 < v.valuation K P.xCoord := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  rw [← localPointVal_eq_pointValuation]; exact localPointVal_pos_iff (v.valuation K) P

/-- `pointValuation W v P = 0` iff `v(x(P)) ≤ 1`. -/
lemma pointValuation_eq_zero_iff (P : (W.baseChange K).toAffine.Point) :
    pointValuation W v P = 0 ↔ v.valuation K P.xCoord ≤ 1 := by
  rw [← not_lt, ← pointValuation_pos_iff W v P]; omega

lemma valuation_x_le_one_of_pointValuation_zero {x y : K}
    {h : (W.baseChange K).toAffine.Nonsingular x y}
    (h0 : pointValuation W v (.some x y h) = 0) : v.valuation K x ≤ 1 := by
  simpa using (pointValuation_eq_zero_iff W v (.some x y h)).mp h0

lemma valuation_y_le_one_of_pointValuation_zero {x y : K}
    {h : (W.baseChange K).toAffine.Nonsingular x y}
    (h0 : pointValuation W v (.some x y h) = 0) : v.valuation K y ≤ 1 := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  exact Affine.valuation_y_le_one_of_valuation_x_le_one (v.valuation K) h.left
    (valuation_x_le_one_of_pointValuation_zero W v h0)

lemma ord_x_of_pointValuation_pos {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) :
    (v.valuation K).ord x = -2 * (pointValuation W v (.some x y h) : ℤ) := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  rw [← localPointVal_eq_pointValuation] at hpos ⊢; exact (local_ord_of_pos (v.valuation K) hpos).1

lemma valuation_x_of_pointValuation_pos {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) :
    v.valuation K x = WithZero.exp (2 * (pointValuation W v (.some x y h) : ℤ)) := by
  have hx : 1 < v.valuation K x := by simpa using (pointValuation_pos_iff W v (.some x y h)).mp hpos
  rw [Valuation.valuation_eq_exp_neg_ord _ (zero_lt_one.trans hx).ne',
    ord_x_of_pointValuation_pos W v hpos]; congr 1; ring

lemma ord_y_of_pointValuation_pos {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) :
    (v.valuation K).ord y = -3 * (pointValuation W v (.some x y h) : ℤ) := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  rw [← localPointVal_eq_pointValuation] at hpos ⊢
  exact (local_ord_of_pos (v.valuation K) hpos).2.1

lemma valuation_y_of_pointValuation_pos {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) :
    v.valuation K y = WithZero.exp (3 * (pointValuation W v (.some x y h) : ℤ)) := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  have hx : 1 < v.valuation K x := by simpa using (pointValuation_pos_iff W v (.some x y h)).mp hpos
  have hy := hx.trans (Affine.valuation_x_lt_valuation_y (v.valuation K) h.left hx)
  rw [Valuation.valuation_eq_exp_neg_ord _ (zero_lt_one.trans hy).ne',
    ord_y_of_pointValuation_pos W v hpos]; congr 1; ring

lemma ord_x_div_y_of_pointValuation_pos {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) :
    (v.valuation K).ord (x / y) = (pointValuation W v (.some x y h) : ℤ) := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  rw [← localPointVal_eq_pointValuation] at hpos ⊢
  exact (local_ord_of_pos (v.valuation K) hpos).2.2

@[simp]
lemma pointValuation_neg (P : (W.baseChange K).toAffine.Point) :
    pointValuation W v (-P) = pointValuation W v P := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  simp only [← localPointVal_eq_pointValuation]; exact localPointVal_neg (v.valuation K) P

lemma ord_x_ge_neg_two_mul_pointValuation {x y : K}
    {h : (W.baseChange K).toAffine.Nonsingular x y} :
    -2 * (pointValuation W v (.some x y h) : ℤ) ≤ (v.valuation K).ord x := by
  rcases Nat.eq_zero_or_pos (pointValuation W v (.some x y h)) with h0 | hpos
  · simpa [h0, Valuation.mem_valuationSubring_iff] using
      (Valuation.mem_valuationSubring_iff_ord_nonneg (v.valuation K)).mp
        ((Valuation.mem_valuationSubring_iff _ _).mpr
          (valuation_x_le_one_of_pointValuation_zero W v h0))
  · exact (ord_x_of_pointValuation_pos W v hpos).symm.le

lemma ord_y_ge_neg_three_mul_pointValuation {x y : K}
    {h : (W.baseChange K).toAffine.Nonsingular x y} :
    -3 * (pointValuation W v (.some x y h) : ℤ) ≤ (v.valuation K).ord y := by
  rcases Nat.eq_zero_or_pos (pointValuation W v (.some x y h)) with h0 | hpos
  · simpa [h0, Valuation.mem_valuationSubring_iff] using
      (Valuation.mem_valuationSubring_iff_ord_nonneg (v.valuation K)).mp
        ((Valuation.mem_valuationSubring_iff _ _).mpr
          (valuation_y_le_one_of_pointValuation_zero W v h0))
  · exact (ord_y_of_pointValuation_pos W v hpos).symm.le

private lemma count_spanSingleton_eq_ord {x : K} (hx0 : x ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) = (v.valuation K).ord x := by
  have h1 := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v (Units.mk0 x hx0)
  rw [coe_toPrincipalIdeal, Units.val_mk0] at h1; simpa [Valuation.ord_def] using h1

lemma pointValuation_eq_half_neg_count_x {x y : K}
    {h : (W.baseChange K).toAffine.Nonsingular x y} :
    (pointValuation W v (.some x y h) : ℤ) =
      if 0 ≤ FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) then 0
      else -(FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x)) / 2 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [pointValuation_some, FractionalIdeal.count_zero]
  · rw [count_spanSingleton_eq_ord v hx0]
    rcases Nat.eq_zero_or_pos (pointValuation W v (.some x y h)) with h0 | hpos
    · have hle : 0 ≤ (v.valuation K).ord x := by
        simpa [h0] using ord_x_ge_neg_two_mul_pointValuation W v (h := h)
      rw [h0, ite_eq_left hle, Nat.cast_zero]
    · have hord := ord_x_of_pointValuation_pos W v hpos
      rw [ite_eq_right (by omega : ¬ (0 ≤ (v.valuation K).ord x)), hord]; omega

end PointValuationAPI

end LocalValuation

/-! ### Global denominator and numerator ideals -/

section GlobalIdeals

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

lemma hasFiniteMulSupport_pointValuation (W : WeierstrassCurve R)
    (P : (W.baseChange K).toAffine.Point) :
    Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum R ↦ v.asIdeal ^ pointValuation W v P) := by
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def]
    simp [Function.HasFiniteMulSupport, Function.mulSupport]
  | some x y h =>
    refine (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (R := R) (K := K)
      (FractionalIdeal.spanSingleton R⁰ x))).subset fun v hv hc0 ↦ ?_
    simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top, Ideal.pow_eq_top_iff,
      v.isPrime.ne_top, false_or] at hv
    have hEq := pointValuation_eq_half_neg_count_x (W := W) (v := v) (h := h)
    rw [hc0, ite_eq_left le_rfl] at hEq; exact hv (Int.natCast_eq_zero.mp hEq)

/-- The global denominator ideal `D(P) : Ideal R` of a point `P` on `W(K)`:
`⊥` if `P = 0`, and `∏ᶠ v, v.asIdeal ^ pointValuation W v P` otherwise. -/
@[expose] noncomputable def pointDenomIdeal (W : WeierstrassCurve R)
    (P : (W.baseChange K).toAffine.Point) : Ideal R :=
  match P with
  | 0 => ⊥
  | .some x y h => ∏ᶠ v : HeightOneSpectrum R, v.asIdeal ^ pointValuation W v (.some x y h)

/-- The global `x`-numerator ideal `A(P) : Ideal R` of a point `P = (x, y)` on `W(K)`:
`⊤` if `P = 0`, `⊥` if `x = 0`, and `∏ᶠ v, v.asIdeal ^ (ord_v(x) + 2 ν_v(P))` otherwise. -/
@[expose] noncomputable def pointNumXIdeal (W : WeierstrassCurve R)
    (P : (W.baseChange K).toAffine.Point) : Ideal R :=
  match P with
  | 0 => ⊤
  | .some x y h =>
      @ite _ (x = 0) (Classical.propDecidable _) ⊥ (∏ᶠ v : HeightOneSpectrum R,
        v.asIdeal ^ ((v.valuation K).ord x + 2 * (pointValuation W v (.some x y h) : ℤ)).toNat)

/-- The global `y`-numerator ideal `C(P) : Ideal R` of a point `P = (x, y)` on `W(K)`:
`⊤` if `P = 0`, `⊥` if `y = 0`, and `∏ᶠ v, v.asIdeal ^ (ord_v(y) + 3 ν_v(P))` otherwise. -/
@[expose] noncomputable def pointNumYIdeal (W : WeierstrassCurve R)
    (P : (W.baseChange K).toAffine.Point) : Ideal R :=
  match P with
  | 0 => ⊤
  | .some x y h =>
      @ite _ (y = 0) (Classical.propDecidable _) ⊥ (∏ᶠ v : HeightOneSpectrum R,
        v.asIdeal ^ ((v.valuation K).ord y + 3 * (pointValuation W v (.some x y h) : ℤ)).toNat)

section GlobalIdealAPI

variable (W : WeierstrassCurve R)

lemma pointDenomIdeal_def (P : (W.baseChange K).toAffine.Point) :
    pointDenomIdeal W P = match P with
      | 0 => ⊥
      | .some x y h => ∏ᶠ v : HeightOneSpectrum R, v.asIdeal ^ pointValuation W v (.some x y h) :=
  rfl

@[simp]
lemma pointDenomIdeal_zero :
    pointDenomIdeal W (0 : (W.baseChange K).toAffine.Point) = ⊥ := rfl

@[simp]
lemma pointNumXIdeal_zero :
    pointNumXIdeal W (0 : (W.baseChange K).toAffine.Point) = ⊤ := rfl

@[simp]
lemma pointNumYIdeal_zero :
    pointNumYIdeal W (0 : (W.baseChange K).toAffine.Point) = ⊤ := rfl

lemma pointDenomIdeal_some {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) :
    pointDenomIdeal W (.some x y h) =
      ∏ᶠ v : HeightOneSpectrum R, v.asIdeal ^ pointValuation W v (.some x y h) := rfl

lemma pointDenomIdeal_ne_bot {P : (W.baseChange K).toAffine.Point} (hP : P ≠ 0) :
    pointDenomIdeal W P ≠ ⊥ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => rw [pointDenomIdeal_some]; exact finprod_ne_zero fun v ↦ pow_ne_zero _ v.ne_bot

@[simp]
lemma pointDenomIdeal_neg (P : (W.baseChange K).toAffine.Point) :
    pointDenomIdeal W (-P) = pointDenomIdeal W P := by
  cases P with
  | zero => simp [← Affine.Point.zero_def]
  | some x y h =>
    have hneg := Affine.Point.neg_some h
    rw [hneg, pointDenomIdeal_some, pointDenomIdeal_some]
    exact finprod_congr fun v ↦ by rw [← hneg, pointValuation_neg]

lemma count_pointDenomIdeal {P : (W.baseChange K).toAffine.Point} (hP : P ≠ 0)
    (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v (pointDenomIdeal W P : FractionalIdeal R⁰ K) =
      pointValuation W v P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [pointDenomIdeal_some,
      FractionalIdeal.count_coeIdeal K v (finprod_ne_zero fun w ↦ pow_ne_zero _ w.ne_bot),
      Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_pointValuation W (.some x y h)) v]

lemma emultiplicity_pointDenomIdeal {P : (W.baseChange K).toAffine.Point} (hP : P ≠ 0)
    (v : HeightOneSpectrum R) :
    emultiplicity v.asIdeal (pointDenomIdeal W P) = pointValuation W v P := by
  have hne : pointDenomIdeal W P ≠ 0 := pointDenomIdeal_ne_bot W hP
  have hc := count_pointDenomIdeal W hP v
  rw [FractionalIdeal.count_coeIdeal K v hne] at hc
  rw [← Int.natCast_inj.mp hc,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hne,
    normalize_eq, Ideal.count_associates_factors_eq hne v.isPrime v.ne_bot]

private lemma hasFiniteMulSupport_num {x y z : K} {c : ℤ}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hz0 : z ≠ 0) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum R ↦
      v.asIdeal ^ ((v.valuation K).ord z + c * (pointValuation W v (.some x y h) : ℤ)).toNat) := by
  refine ((Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (R := R) (K := K)
    (FractionalIdeal.spanSingleton R⁰ z))).union (Filter.eventually_cofinite.mp
      (FractionalIdeal.finite_factors (R := R) (K := K)
        (FractionalIdeal.spanSingleton R⁰ x)))).subset fun v hv ↦ ?_
  simp only [Function.mem_mulSupport, ne_eq, Ideal.one_eq_top, Ideal.pow_eq_top_iff,
    v.isPrime.ne_top, false_or] at hv
  by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
  have hord : (v.valuation K).ord z = 0 := by rw [← count_spanSingleton_eq_ord v hz0, hnot.1]
  have hEq := pointValuation_eq_half_neg_count_x (W := W) (v := v) (h := h)
  rw [hnot.2, ite_eq_left le_rfl] at hEq
  exact hv (by simp [hord, Int.natCast_eq_zero.mp hEq])

lemma count_pointNumXIdeal {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    (hx0 : x ≠ 0) (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v (pointNumXIdeal W (.some x y h) : FractionalIdeal R⁰ K) =
      (v.valuation K).ord x + 2 * (pointValuation W v (.some x y h) : ℤ) := by
  classical
  have := ord_x_ge_neg_two_mul_pointValuation W v (h := h)
  rw [pointNumXIdeal, ite_eq_right hx0,
    FractionalIdeal.count_coeIdeal K v (finprod_ne_zero fun w ↦ pow_ne_zero _ w.ne_bot),
    Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_num W h hx0) v,
    Int.toNat_of_nonneg (by omega)]

lemma count_pointNumYIdeal {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    (hy0 : y ≠ 0) (v : HeightOneSpectrum R) :
    FractionalIdeal.count K v (pointNumYIdeal W (.some x y h) : FractionalIdeal R⁰ K) =
      (v.valuation K).ord y + 3 * (pointValuation W v (.some x y h) : ℤ) := by
  classical
  have := ord_y_ge_neg_three_mul_pointValuation W v (h := h)
  rw [pointNumYIdeal, ite_eq_right hy0,
    FractionalIdeal.count_coeIdeal K v (finprod_ne_zero fun w ↦ pow_ne_zero _ w.ne_bot),
    Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_num W h hy0) v,
    Int.toNat_of_nonneg (by omega)]

lemma pointNumXIdeal_ne_bot {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    (hx0 : x ≠ 0) : pointNumXIdeal W (.some x y h) ≠ ⊥ := by
  classical
  rw [pointNumXIdeal, ite_eq_right hx0]; exact finprod_ne_zero fun v ↦ pow_ne_zero _ v.ne_bot

lemma pointNumYIdeal_ne_bot {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    (hy0 : y ≠ 0) : pointNumYIdeal W (.some x y h) ≠ ⊥ := by
  classical
  rw [pointNumYIdeal, ite_eq_right hy0]; exact finprod_ne_zero fun v ↦ pow_ne_zero _ v.ne_bot

private lemma sup_eq_top_of_count_zero_or_zero {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) = 0 ∨
        FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) = 0) : I ⊔ J = ⊤ := by
  have hsup : I ⊔ J ≠ 0 := fun hbot ↦ hJ (le_antisymm (le_sup_right.trans hbot.le) bot_le)
  rw [← Ideal.one_eq_top, ← associated_iff_eq, ← Associates.mk_eq_mk_iff_associated]
  refine Associates.eq_of_eq_counts (Associates.mk_ne_zero.mpr hsup)
    (Associates.mk_ne_zero.mpr one_ne_zero) fun p hp ↦ ?_
  obtain ⟨P, rfl⟩ := Associates.exists_rep p
  rw [Associates.irreducible_mk] at hp
  let v : HeightOneSpectrum R := ⟨P, Ideal.isPrime_of_prime hp.prime, hp.ne_zero⟩
  rw [Associates.mk_one, Associates.factors_one,
    Associates.count_zero (Associates.irreducible_mk.mpr hp)]
  have hem : emultiplicity v.asIdeal (I ⊔ J) = 0 := by
    rw [IsDedekindDomain.HeightOneSpectrum.emultiplicity_sup v]
    have h0 : ∀ {L : Ideal R} (hL : L ≠ ⊥),
        FractionalIdeal.count K v (L : FractionalIdeal R⁰ K) = 0 →
          emultiplicity v.asIdeal L = 0 := fun hL hc ↦ by
      rw [FractionalIdeal.count_coeIdeal K v hL, Int.natCast_eq_zero] at hc
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hL,
        normalize_eq, ← Ideal.count_associates_factors_eq hL v.isPrime v.ne_bot, hc, Nat.cast_zero]
    rcases h v with hIv | hJv
    · rw [h0 hI hIv]; exact min_eq_left zero_le
    · rw [h0 hJ hJv]; exact min_eq_right zero_le
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hsup,
    normalize_eq, ← Ideal.count_associates_factors_eq hsup v.isPrime v.ne_bot] at hem
  exact Nat.cast_injective hem

private lemma fractionalIdeal_coord_eq {z : K} {N D : Ideal R} {k : ℕ}
    (hDne : D ≠ ⊥) (hz0_iff : z = 0 → N = ⊥ ∧ D = ⊤) (hNne : z ≠ 0 → N ≠ ⊥)
    (hcount : z ≠ 0 → ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v (N : FractionalIdeal R⁰ K) =
        (v.valuation K).ord z + (k : ℤ) * FractionalIdeal.count K v (D : FractionalIdeal R⁰ K))
    (hcop : z ≠ 0 → ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count K v (N : FractionalIdeal R⁰ K) = 0 ∨
        FractionalIdeal.count K v (D : FractionalIdeal R⁰ K) = 0) :
    FractionalIdeal.spanSingleton R⁰ z =
      (N : FractionalIdeal R⁰ K) * (D : FractionalIdeal R⁰ K)⁻¹ ^ k ∧ N ⊔ D = ⊤ := by
  have hDfne := (FractionalIdeal.coeIdeal_ne_zero (R := R) (K := K)).mpr hDne
  rcases eq_or_ne z 0 with rfl | hz0
  · rcases hz0_iff rfl with ⟨rfl, rfl⟩; simp
  · have hNfne := (FractionalIdeal.coeIdeal_ne_zero (R := R) (K := K)).mpr (hNne hz0)
    refine ⟨congrArg Units.val (FractionalIdeal.units_ext_count
      (I := Units.mk0 _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hz0))
      (J := Units.mk0 _ (mul_ne_zero hNfne (pow_ne_zero k (inv_ne_zero hDfne)))) fun v ↦ by
        simp only [Units.val_mk0]
        rw [FractionalIdeal.count_mul K v hNfne (pow_ne_zero k (inv_ne_zero hDfne)),
          FractionalIdeal.count_pow, FractionalIdeal.count_inv, hcount hz0 v,
          count_spanSingleton_eq_ord v hz0]; ring),
      sup_eq_top_of_count_zero_or_zero (K := K) (hNne hz0) hDne (hcop hz0)⟩

/-- Exact fractional ideal factorization of `x(P)`:
`(x) = A(P) * D(P)⁻¹ ^ 2` with `A(P)` and `D(P)` coprime (`A(P) ⊔ D(P) = ⊤`). -/
theorem fractionalIdeal_x_eq {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) :
    FractionalIdeal.spanSingleton R⁰ x =
      (pointNumXIdeal W (.some x y h) : FractionalIdeal R⁰ K) *
        (pointDenomIdeal W (.some x y h) : FractionalIdeal R⁰ K)⁻¹ ^ 2 ∧
      pointNumXIdeal W (.some x y h) ⊔ pointDenomIdeal W (.some x y h) = ⊤ :=
  fractionalIdeal_coord_eq (pointDenomIdeal_ne_bot W (Affine.Point.some_ne_zero h))
    (by rintro rfl; refine ⟨by simp [pointNumXIdeal], ?_⟩
        rw [pointDenomIdeal_some]
        simp only [show ∀ v : HeightOneSpectrum R, pointValuation W v (.some 0 y h) = 0 from
          fun v ↦ by simp [pointValuation_some], pow_zero]; rw [finprod_one, Ideal.one_eq_top])
    (pointNumXIdeal_ne_bot W h)
    (fun hx0 v ↦ by rw [count_pointNumXIdeal W h hx0 v,
      count_pointDenomIdeal W (Affine.Point.some_ne_zero _) v]; ring)
    (fun hx0 v ↦ by
      rcases Nat.eq_zero_or_pos (pointValuation W v (.some x y h)) with h0 | hpos
      · right; rw [count_pointDenomIdeal W (Affine.Point.some_ne_zero _) v, h0, Nat.cast_zero]
      · left; rw [count_pointNumXIdeal W h hx0 v, ord_x_of_pointValuation_pos W v hpos]; ring)

/-- Exact fractional ideal factorization of `y(P)`:
`(y) = C(P) * D(P)⁻¹ ^ 3` with `C(P)` and `D(P)` coprime (`C(P) ⊔ D(P) = ⊤`). -/
theorem fractionalIdeal_y_eq {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) :
    FractionalIdeal.spanSingleton R⁰ y =
      (pointNumYIdeal W (.some x y h) : FractionalIdeal R⁰ K) *
        (pointDenomIdeal W (.some x y h) : FractionalIdeal R⁰ K)⁻¹ ^ 3 ∧
      pointNumYIdeal W (.some x y h) ⊔ pointDenomIdeal W (.some x y h) = ⊤ :=
  fractionalIdeal_coord_eq (pointDenomIdeal_ne_bot W (Affine.Point.some_ne_zero h))
    (by rintro rfl; refine ⟨by simp [pointNumYIdeal], ?_⟩
        rw [pointDenomIdeal_some]
        have hval : ∀ v : HeightOneSpectrum R, pointValuation W v (.some x 0 h) = 0 := fun v ↦ by
          by_contra hne; have hy := valuation_y_of_pointValuation_pos W v (Nat.pos_of_ne_zero hne)
          rw [Valuation.map_zero] at hy; exact WithZero.exp_ne_zero hy.symm
        simp only [hval, pow_zero]; rw [finprod_one, Ideal.one_eq_top])
    (pointNumYIdeal_ne_bot W h)
    (fun hy0 v ↦ by rw [count_pointNumYIdeal W h hy0 v,
      count_pointDenomIdeal W (Affine.Point.some_ne_zero _) v]; ring)
    (fun hy0 v ↦ by
      rcases Nat.eq_zero_or_pos (pointValuation W v (.some x y h)) with h0 | hpos
      · right; rw [count_pointDenomIdeal W (Affine.Point.some_ne_zero _) v, h0, Nat.cast_zero]
      · left; rw [count_pointNumYIdeal W h hy0 v, ord_y_of_pointValuation_pos W v hpos]; ring)

end GlobalIdealAPI

end GlobalIdeals

/-! ### Part 2: Exact local and global identities for differences of `x`-coordinates -/

section XDifference

variable {F : Type*} [Field F]

private lemma addX_mul_sub_sq [DecidableEq F] {W : Affine F} {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) * (x₂ - x₁) ^ 2 =
      x₁ * x₂ * (x₁ + x₂) + 2 * W.a₂ * x₁ * x₂ + W.a₄ * (x₁ + x₂) + 2 * W.a₆
        - W.a₃ * (y₁ + y₂) - W.a₁ * (x₁ * y₂ + x₂ * y₁) - 2 * y₁ * y₂ := by
  have heq1 := (W.equation_iff x₁ y₁).mp h₁
  have heq2 := (W.equation_iff x₂ y₂).mp h₂
  rw [Affine.addX_of_X_ne hx, show (x₂ - x₁) ^ 2 = (x₁ - x₂) ^ 2 by ring,
    div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hx))]
  linear_combination heq1 + heq2

private lemma val_add_le {v : Valuation F ℤᵐ⁰} {a b : F} {M : ℤᵐ⁰} (ha : v a ≤ M) (hb : v b ≤ M) :
    v (a + b) ≤ M := (v.map_add a b).trans (max_le ha hb)

private lemma val_sub_le {v : Valuation F ℤᵐ⁰} {a b : F} {M : ℤᵐ⁰} (ha : v a ≤ M) (hb : v b ≤ M) :
    v (a - b) ≤ M := by rw [sub_eq_add_neg]; exact val_add_le ha (by rwa [Valuation.map_neg])

private lemma val_mul_le_of_le_one {v : Valuation F ℤᵐ⁰} {a b : F} {M : ℤᵐ⁰}
    (ha : v a ≤ 1) (hb : v b ≤ M) : v (a * b) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [one_mul])

private lemma val_ofNat_le_one (v : Valuation F ℤᵐ⁰) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact val_add_le ih (by simp)

private lemma local_valuation_x_sub_x_symm [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (h : v.ord (x₂ - x₁) =
      (localPointVal v (Affine.Point.some x₂ y₂ h₂ + Affine.Point.some x₁ y₁ h₁) : ℤ) +
      (localPointVal v (Affine.Point.some x₂ y₂ h₂ - Affine.Point.some x₁ y₁ h₁) : ℤ) -
      2 * (localPointVal v (.some x₂ y₂ h₂) : ℤ) - 2 * (localPointVal v (.some x₁ y₁ h₁) : ℤ)) :
    v.ord (x₁ - x₂) =
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) : ℤ) +
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) : ℤ) -
      2 * (localPointVal v (.some x₁ y₁ h₁) : ℤ) - 2 * (localPointVal v (.some x₂ y₂ h₂) : ℤ) := by
  rw [← Valuation.ord_neg, neg_sub] at h
  rw [add_comm (Affine.Point.some x₂ y₂ h₂),
    ← localPointVal_neg v (Affine.Point.some x₂ y₂ h₂ - Affine.Point.some x₁ y₁ h₁), neg_sub] at h
  linarith

private lemma local_valuation_x_sub_x_case1 [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hn1 : 0 < localPointVal v (.some x₁ y₁ h₁)) (hn2 : localPointVal v (.some x₂ y₂ h₂) = 0) :
    v.ord (x₁ - x₂) =
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) : ℤ) +
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) : ℤ) -
      2 * (localPointVal v (.some x₁ y₁ h₁) : ℤ) - 2 * (localPointVal v (.some x₂ y₂ h₂) : ℤ) := by
  have hx1_gt : 1 < v x₁ := by simpa using (localPointVal_pos_iff v (.some x₁ y₁ h₁)).mp hn1
  have hx2_le : v x₂ ≤ 1 := by simpa using (localPointVal_eq_zero_iff v (.some x₂ y₂ h₂)).mp hn2
  have h1x : 1 ≤ v x₁ := hx1_gt.le
  have h1x2 : 1 ≤ v x₁ ^ 2 := by simpa using pow_le_pow_left' h1x 2
  have hx_le_x2 : v x₁ ≤ v x₁ ^ 2 := by simpa [sq] using mul_le_mul' (le_refl (v x₁)) h1x
  have hy1_le_x2 : v y₁ ≤ v x₁ ^ 2 := by
    by_contra hlt; rw [not_le] at hlt
    have hp : (0 : ℤᵐ⁰) < v x₁ ^ 2 := zero_lt_one.trans_le h1x2
    have hgt : (v x₁ ^ 2) ^ 2 < v y₁ ^ 2 := by
      rw [sq (v x₁ ^ 2), sq (v y₁)]
      exact (mul_lt_mul_of_pos_right hlt hp).trans (mul_lt_mul_of_pos_left hlt (hp.trans hlt))
    exact (by rw [Affine.valuation_y_sq_eq_valuation_x_cube v h₁.left hx1_gt, ← pow_mul]
              exact pow_le_pow_right₀ h1x (by omega) : v y₁ ^ 2 ≤ (v x₁ ^ 2) ^ 2).not_gt hgt
  have hsum_le : ∀ (y₂' : F) (h₂' : W.Nonsingular x₂ y₂'), v y₂' ≤ 1 →
      localPointVal v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂' h₂') = 0 := by
    intro y₂' h₂' hy₂'
    rw [Affine.Point.add_of_X_ne hx, localPointVal_eq_zero_iff, Affine.Point.xCoord_some]
    have hdx2 : v ((x₂ - x₁) ^ 2) = v x₁ ^ 2 := by
      rw [map_pow, ← Valuation.map_neg, neg_sub,
        Valuation.map_sub_eq_of_lt_left v (hx2_le.trans_lt hx1_gt)]
    have hnum_le : v (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂') * (x₂ - x₁) ^ 2) ≤ v x₁ ^ 2 := by
      rw [addX_mul_sub_sq h₁.left h₂'.left hx]
      refine val_sub_le (val_sub_le (val_sub_le (val_add_le (val_add_le (val_add_le ?_ ?_) ?_) ?_)
        (val_mul_le_of_le_one (Affine.valuation_a₃_le_one v)
          (val_add_le hy1_le_x2 (hy₂'.trans h1x2))))
        (val_mul_le_of_le_one (Affine.valuation_a₁_le_one v) (val_add_le
          (by rw [mul_comm]; exact val_mul_le_of_le_one hy₂' hx_le_x2)
          (val_mul_le_of_le_one hx2_le hy1_le_x2)))) ?_
      · rw [map_mul, map_mul]
        exact (mul_le_mul' (mul_le_mul' le_rfl hx2_le)
          (val_add_le le_rfl (hx2_le.trans h1x))).trans (by rw [mul_one, sq])
      · rw [mul_assoc, mul_assoc, mul_comm x₁]
        exact val_mul_le_of_le_one (val_ofNat_le_one v 2) (val_mul_le_of_le_one
          (Affine.valuation_a₂_le_one v) (val_mul_le_of_le_one hx2_le hx_le_x2))
      · exact val_mul_le_of_le_one (Affine.valuation_a₄_le_one v)
          (val_add_le hx_le_x2 (hx2_le.trans h1x2))
      · exact val_mul_le_of_le_one (val_ofNat_le_one v 2)
          ((Affine.valuation_a₆_le_one v).trans h1x2)
      · rw [mul_assoc, mul_comm y₁]
        exact val_mul_le_of_le_one (val_ofNat_le_one v 2) (val_mul_le_of_le_one hy₂' hy1_le_x2)
    rw [map_mul, hdx2] at hnum_le
    by_contra hgt; rw [not_le] at hgt
    exact hnum_le.not_gt (by
      simpa using mul_lt_mul_of_pos_right hgt (pow_pos (zero_lt_one.trans hx1_gt) 2))
  have hadd0 := hsum_le y₂ h₂ (Affine.valuation_y_le_one_of_valuation_x_le_one v h₂.left hx2_le)
  have hsub0 : localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) = 0 := by
    rw [sub_eq_add_neg, Affine.Point.neg_some]
    exact hsum_le _ _ (Affine.valuation_y_le_one_of_valuation_x_le_one v
      ((Affine.nonsingular_neg ..).mpr h₂).left hx2_le)
  have hord_diff : v.ord (x₁ - x₂) = v.ord x₁ := by
    rw [Valuation.ord_def, Valuation.ord_def,
      Valuation.map_sub_eq_of_lt_left v (hx2_le.trans_lt hx1_gt)]
  rw [hord_diff, hadd0, hsub0, hn2, (local_ord_of_pos v hn1).1]; simp

private lemma localPointVal_add_of_le_one [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1) :
    (localPointVal v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) : ℤ) =
      if v (W.slope x₁ x₂ y₁ y₂) ≤ 1 then 0 else -v.ord (W.slope x₁ x₂ y₁ y₂) := by
  rw [Affine.Point.add_of_X_ne hx]
  set ℓ := W.slope x₁ x₂ y₁ y₂
  have ha₁ := Affine.valuation_a₁_le_one (W := W) v
  have ha₂ := Affine.valuation_a₂_le_one (W := W) v
  split_ifs with hℓ
  · rw [Nat.cast_eq_zero, localPointVal_eq_zero_iff, Affine.Point.xCoord_some, Affine.addX]
    exact val_sub_le (val_sub_le (val_sub_le (val_add_le
      (by rw [map_pow]; exact pow_le_one' hℓ 2) (val_mul_le_of_le_one ha₁ hℓ)) ha₂) hx1) hx2
  · rw [not_le] at hℓ
    have hℓ2 : 1 < v (ℓ ^ 2) := by rw [map_pow]; exact one_lt_pow₀ hℓ two_ne_zero
    have h1 : v (W.a₁ * ℓ) < v (ℓ ^ 2) := (val_mul_le_of_le_one ha₁ le_rfl).trans_lt
      (by rw [map_pow, sq]; simpa using mul_lt_mul_of_pos_right hℓ (zero_lt_one.trans hℓ))
    have hrest : v (W.a₁ * ℓ - W.a₂ - x₁ - x₂) < v (ℓ ^ 2) :=
      (v.map_sub _ _).trans_lt (max_lt ((v.map_sub _ _).trans_lt (max_lt
        ((v.map_sub _ _).trans_lt (max_lt h1 (ha₂.trans_lt hℓ2))) (hx1.trans_lt hℓ2)))
        (hx2.trans_lt hℓ2))
    have hvx₃ : v (W.addX x₁ x₂ ℓ) = v (ℓ ^ 2) := by
      rw [show W.addX x₁ x₂ ℓ = ℓ ^ 2 + (W.a₁ * ℓ - W.a₂ - x₁ - x₂) by rw [Affine.addX]; ring,
        Valuation.map_add_eq_of_lt_left v hrest]
    have hord₃ := (local_ord_of_pos v ((localPointVal_pos_iff v
      (.some (W.addX x₁ x₂ ℓ) (W.addY x₁ x₂ y₁ ℓ)
        (Affine.nonsingular_add h₁ h₂ (fun h ↦ hx h.1)))).mpr
      (by rw [Affine.Point.xCoord_some, hvx₃]; exact hℓ2))).1
    have hord_eq : v.ord (W.addX x₁ x₂ ℓ) = 2 * v.ord ℓ := by
      rw [Valuation.ord_def, hvx₃, ← Valuation.ord_def, Valuation.ord_pow]; norm_cast
    change (localPointVal v (.some (W.addX x₁ x₂ ℓ) (W.addY x₁ x₂ y₁ ℓ)
      (Affine.nonsingular_add h₁ h₂ (fun h ↦ hx h.1))) : ℤ) = -v.ord ℓ
    omega

private lemma local_valuation_x_sub_x_case3 [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hn1 : localPointVal v (.some x₁ y₁ h₁) = 0) (hn2 : localPointVal v (.some x₂ y₂ h₂) = 0)
    (hns1 : Affine.Point.some x₁ y₁ h₁ ∈ W.nonsingularReduction v) :
    v.ord (x₁ - x₂) =
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) : ℤ) +
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) : ℤ) -
      2 * (localPointVal v (.some x₁ y₁ h₁) : ℤ) - 2 * (localPointVal v (.some x₂ y₂ h₂) : ℤ) := by
  have hx1 : v x₁ ≤ 1 := by simpa using (localPointVal_eq_zero_iff v (.some x₁ y₁ h₁)).mp hn1
  have hx2 : v x₂ ≤ 1 := by simpa using (localPointVal_eq_zero_iff v (.some x₂ y₂ h₂)).mp hn2
  have hy1 := Affine.valuation_y_le_one_of_valuation_x_le_one v h₁.left hx1
  have hy2 := Affine.valuation_y_le_one_of_valuation_x_le_one v h₂.left hx2
  have ha₁ := Affine.valuation_a₁_le_one (W := W) v
  have ha₂ := Affine.valuation_a₂_le_one (W := W) v
  have ha₃ := Affine.valuation_a₃_le_one (W := W) v
  have ha₄ := Affine.valuation_a₄_le_one (W := W) v
  have hdx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  rw [hn1, hn2]; simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [localPointVal_add_of_le_one v h₁ h₂ hx hx1 hx2,
    show (localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) : ℤ) =
        if v (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) ≤ 1 then 0
        else -v.ord (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) by
      rw [sub_eq_add_neg, Affine.Point.neg_some]
      exact localPointVal_add_of_le_one v h₁ ((Affine.nonsingular_neg ..).mpr h₂) hx hx1 hx2,
    Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx]
  set d := x₁ - x₂; set p := y₁ - y₂; set q := y₁ - W.negY x₂ y₂
  have hp_le : v p ≤ 1 := val_sub_le hy1 hy2
  have hq_le : v q ≤ 1 := val_sub_le hy1 (Affine.valuation_y_le_one_of_valuation_x_le_one v
    ((Affine.nonsingular_neg ..).mpr h₂).left hx2)
  rcases eq_or_lt_of_le (val_sub_le hx1 hx2 : v d ≤ 1) with hd1 | hd_lt
  · have hord_d : v.ord d = 0 := by
      rw [Valuation.ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr hdx_ne), neg_zero,
        WithZero.exp_zero]; exact hd1
    rw [hord_d, ite_eq_left (by rw [map_div₀, hd1, div_one]; exact hp_le),
      ite_eq_left (by rw [map_div₀, hd1, div_one]; exact hq_le), add_zero]
  · set M := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
    have hchord : p * q = d * M := Affine.Y_sub_Y_mul_Y_sub_negY_eq h₁.left h₂.left
    have hM_le : v M ≤ 1 := val_sub_le (val_add_le (val_add_le (val_add_le (val_add_le
      (by rw [map_pow]; exact pow_le_one' hx1 2) (val_mul_le_of_le_one hx1 hx2))
      (by rw [map_pow]; exact pow_le_one' hx2 2))
      (val_mul_le_of_le_one ha₂ (val_add_le hx1 hx2))) ha₄) (val_mul_le_of_le_one ha₁ hy1)
    set ψ₁ := 2 * y₁ + W.a₁ * x₁ + W.a₃
    set φ₁ := 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁
    have hpq_sum : p + q = ψ₁ - W.a₁ * d := by simp only [p, q, ψ₁, d, Affine.negY]; ring
    have hM_diff : M - φ₁ = -(d * (2 * x₁ + x₂ + W.a₂)) := by simp only [M, φ₁, d]; ring
    have hψ₁_le : v ψ₁ ≤ 1 := val_add_le (val_add_le
      (val_mul_le_of_le_one (val_ofNat_le_one v 2) hy1) (val_mul_le_of_le_one ha₁ hx1)) ha₃
    have hφ₁_le : v φ₁ ≤ 1 := val_sub_le (val_add_le (val_add_le
      (val_mul_le_of_le_one (val_ofNat_le_one v 3) (by rw [map_pow]; exact pow_le_one' hx1 2))
      (val_mul_le_of_le_one (val_mul_le_of_le_one (val_ofNat_le_one v 2) ha₂) hx1)) ha₄)
      (val_mul_le_of_le_one ha₁ hy1)
    have hns_or : v φ₁ = 1 ∨ v ψ₁ = 1 := by
      rw [Affine.some_mem_nonsingularReduction_iff v h₁ hx1, Affine.nonsingular_iff'] at hns1
      have hO : ∀ {z : F} (hz : v z ≤ 1),
          residue v.valuationSubring ⟨z, (Valuation.mem_valuationSubring_iff v z).mpr hz⟩ ≠ 0 →
            v z = 1 := fun hz hne ↦ by
        rw [ne_eq, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at hne
        exact le_antisymm hz (not_lt.mp hne)
      set r := residue v.valuationSubring; set IM := integralModel v.valuationSubring W
      set x₁O : v.valuationSubring := ⟨x₁, (Valuation.mem_valuationSubring_iff v x₁).mpr hx1⟩
      set y₁O : v.valuationSubring := ⟨y₁, (Valuation.mem_valuationSubring_iff v y₁).mpr hy1⟩
      rcases hns1.2 with hX | hY
      · left; refine hO hφ₁_le fun h0 ↦ hX ?_
        have hmap := congrArg r (show IM.a₁ * y₁O - (3 * x₁O ^ 2 + 2 * IM.a₂ * x₁O + IM.a₄) =
            -⟨φ₁, (Valuation.mem_valuationSubring_iff v φ₁).mpr hφ₁_le⟩ by
          apply Subtype.ext; change (IM.a₁ : F) * y₁ - (3 * x₁ ^ 2 + 2 * (IM.a₂ : F) * x₁ +
            (IM.a₄ : F)) = -φ₁; simp only [IM, Affine.coe_integralModel_a₁,
            Affine.coe_integralModel_a₂, Affine.coe_integralModel_a₄, φ₁]; ring)
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg] at hmap
        simpa [r, IM, x₁O, y₁O, h0] using hmap
      · right; refine hO hψ₁_le fun h0 ↦ hY ?_
        have hmap := congrArg r (show 2 * y₁O + IM.a₁ * x₁O + IM.a₃ =
            ⟨ψ₁, (Valuation.mem_valuationSubring_iff v ψ₁).mpr hψ₁_le⟩ by
          apply Subtype.ext; change 2 * y₁ + (IM.a₁ : F) * x₁ + (IM.a₃ : F) = ψ₁
          simp only [IM, Affine.coe_integralModel_a₁, Affine.coe_integralModel_a₃, ψ₁])
        simp only [map_add, map_mul, map_ofNat] at hmap
        simpa [r, IM, x₁O, y₁O, h0] using hmap
    rcases eq_or_lt_of_le hψ₁_le with hψ1 | hψ_lt
    · have hpq1 : v (p + q) = 1 := by
        rw [hpq_sum, Valuation.map_sub_eq_of_lt_left v
          (((val_mul_le_of_le_one ha₁ le_rfl).trans_lt hd_lt).trans_eq hψ1.symm), hψ1]
      have hsub1 : ∀ {a b : F}, v a = 1 → v b ≤ v d →
          (if v (a / d) ≤ 1 then (0 : ℤ) else -v.ord (a / d)) +
          (if v (b / d) ≤ 1 then 0 else -v.ord (b / d)) = v.ord d := fun {a b} ha1 hbd ↦ by
        have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, Valuation.map_zero] at ha1; exact zero_ne_one ha1
        have ha_gt : ¬ v (a / d) ≤ 1 := by
          rw [not_le, map_div₀, ha1, one_div]
          exact (one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hdx_ne))).mpr hd_lt
        have hord_a : v.ord a = 0 := by
          rw [Valuation.ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr ha0), neg_zero,
            WithZero.exp_zero]; exact ha1
        rw [ite_eq_right ha_gt, ite_eq_left (by rw [map_div₀]; exact div_le_one_of_le₀ hbd zero_le),
          add_zero, Valuation.ord_div v ha0 hdx_ne, hord_a, zero_sub, neg_neg]
      by_cases hp1 : v p = 1
      · have hq_le_d : v q ≤ v d := by
          have := congrArg v hchord; rw [map_mul, map_mul, hp1, one_mul] at this
          rw [this]; exact (mul_le_mul' le_rfl hM_le).trans (by rw [mul_one])
        exact (hsub1 hp1 hq_le_d).symm
      · have hq1 : v q = 1 := le_antisymm hq_le (by
          by_contra hlt; rw [not_le] at hlt
          exact ((v.map_add p q).trans_lt (max_lt (lt_of_le_of_ne hp_le hp1) hlt)).ne hpq1)
        have hp_le_d : v p ≤ v d := by
          have := congrArg v hchord; rw [map_mul, map_mul, hq1, mul_one] at this
          rw [this]; exact (mul_le_mul' le_rfl hM_le).trans (by rw [mul_one])
        rw [add_comm]; exact (hsub1 hq1 hp_le_d).symm
    · have hφ1 : v φ₁ = 1 := hns_or.resolve_right hψ_lt.ne
      have hM_diff_lt : v (M - φ₁) < 1 := by
        rw [hM_diff, Valuation.map_neg, mul_comm]
        exact (val_mul_le_of_le_one (val_add_le (val_add_le
          (val_mul_le_of_le_one (val_ofNat_le_one v 2) hx1) hx2) ha₂) le_rfl).trans_lt hd_lt
      have hM1 : v M = 1 := by
        rw [show M = φ₁ + (M - φ₁) by ring,
          Valuation.map_add_eq_of_lt_left v (hM_diff_lt.trans_eq hφ1.symm), hφ1]
      have hM0 : M ≠ 0 := fun h0 ↦ by rw [h0, Valuation.map_zero] at hM1; exact zero_ne_one hM1
      have hpq_ne : p * q ≠ 0 := by rw [hchord]; exact mul_ne_zero hdx_ne hM0
      have hp0 := left_ne_zero_of_mul hpq_ne; have hq0 := right_ne_zero_of_mul hpq_ne
      have hpq_val : v (p * q) = v d := by rw [hchord, map_mul, hM1, mul_one]
      have hpq_sum_lt : v (p + q) < 1 := by
        rw [hpq_sum]; exact (v.map_sub _ _).trans_lt
          (max_lt hψ_lt ((val_mul_le_of_le_one ha₁ le_rfl).trans_lt hd_lt))
      have hp_lt : v p < 1 := by
        by_contra hge; have hp1 := le_antisymm hp_le (not_lt.mp hge)
        have hq_lt : v q < 1 := by
          have := hpq_val; rw [map_mul, hp1, one_mul] at this; exact this.trans_lt hd_lt
        exact hpq_sum_lt.ne
          (by rw [Valuation.map_add_eq_of_lt_left v (hq_lt.trans_eq hp1.symm), hp1])
      have hq_lt : v q < 1 := by
        by_contra hge; have hq1 := le_antisymm hq_le (not_lt.mp hge)
        exact hpq_sum_lt.ne
          (by rw [Valuation.map_add_eq_of_lt_right v (hp_lt.trans_eq hq1.symm), hq1])
      have hdiv_gt : ∀ {a b : F}, a ≠ 0 → v (a * b) = v d → v b < 1 → ¬ v (a / d) ≤ 1 :=
        fun {a b} ha0 hab hb_lt ↦ by
          rw [not_le, map_div₀]
          refine (one_lt_div₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hdx_ne))).mpr ?_
          rw [← hab, map_mul]
          simpa using mul_lt_mul_of_pos_left hb_lt (zero_lt_iff.mpr (v.ne_zero_iff.mpr ha0))
      have hp_gt := hdiv_gt hp0 hpq_val hq_lt
      have hq_gt := hdiv_gt hq0 (mul_comm q p ▸ hpq_val) hp_lt
      have hord_pq : v.ord p + v.ord q = v.ord d := by
        rw [← Valuation.ord_mul v (v.ne_zero_iff.mpr hp0) (v.ne_zero_iff.mpr hq0),
          Valuation.ord_def, hpq_val, ← Valuation.ord_def]
      rw [ite_eq_right hp_gt, ite_eq_right hq_gt, Valuation.ord_div v hp0 hdx_ne,
        Valuation.ord_div v hq0 hdx_ne]; linarith

private lemma isIntegral_scaling {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {u : Fˣ} (hu : v (u⁻¹ : Fˣ) ≤ 1) :
    IsIntegral v.valuationSubring (VariableChange.mk u 0 0 0 • W) :=
  isIntegral_smul_of_exists_lift
    ⟨⟨(u⁻¹ : Fˣ), (Valuation.mem_valuationSubring_iff v _).mpr hu⟩, rfl⟩
    ⟨0, map_zero _⟩ ⟨0, map_zero _⟩ ⟨0, map_zero _⟩

private lemma scaling_some_mem_nonsingularReduction_iff [DecidableEq F] {W : Affine F}
    (v : Valuation F ℤᵐ⁰) [IsIntegral v.valuationSubring W] {u : Fˣ} (hu : v (u⁻¹ : Fˣ) < 1)
    [IsIntegral v.valuationSubring (VariableChange.mk u 0 0 0 • W)]
    {x' y' : F} (h' : (VariableChange.mk u 0 0 0 • W).toAffine.Nonsingular x' y')
    (hx'_le : v x' ≤ 1) :
    Affine.Point.some x' y' h' ∈ (VariableChange.mk u 0 0 0 • W).toAffine.nonsingularReduction v ↔
      v x' = 1 := by
  have hy'_le := Affine.valuation_y_le_one_of_valuation_x_le_one v h'.left hx'_le
  have hvanish : ∀ {z : v.valuationSubring} {k : ℕ} {a : F}, 1 ≤ k → v a ≤ 1 →
      (z : F) = ((u⁻¹ : Fˣ) : F) ^ k * a → residue v.valuationSubring z = 0 := by
    intro z k a hk ha hz
    rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, hz, mul_comm]
    refine (val_mul_le_of_le_one ha le_rfl).trans_lt ?_
    rw [map_pow]; exact (pow_le_pow_right_of_le_one' hu.le hk).trans_lt (by simpa using hu)
  have hra₁ : residue v.valuationSubring
      (integralModel v.valuationSubring (VariableChange.mk u 0 0 0 • W).toAffine).a₁ = 0 :=
    hvanish le_rfl (Affine.valuation_a₁_le_one v)
      (by rw [Affine.coe_integralModel_a₁]; simp only [variableChange_a₁]; ring)
  have hra₂ : residue v.valuationSubring
      (integralModel v.valuationSubring (VariableChange.mk u 0 0 0 • W).toAffine).a₂ = 0 :=
    hvanish (k := 2) (by omega) (Affine.valuation_a₂_le_one v)
      (by rw [Affine.coe_integralModel_a₂]; simp only [variableChange_a₂]; ring)
  have hra₃ : residue v.valuationSubring
      (integralModel v.valuationSubring (VariableChange.mk u 0 0 0 • W).toAffine).a₃ = 0 :=
    hvanish (k := 3) (by omega) (Affine.valuation_a₃_le_one v)
      (by rw [Affine.coe_integralModel_a₃]; simp only [variableChange_a₃]; ring)
  have hra₄ : residue v.valuationSubring
      (integralModel v.valuationSubring (VariableChange.mk u 0 0 0 • W).toAffine).a₄ = 0 :=
    hvanish (k := 4) (by omega) (Affine.valuation_a₄_le_one v)
      (by rw [Affine.coe_integralModel_a₄]; simp only [variableChange_a₄]; ring)
  have hra₆ : residue v.valuationSubring
      (integralModel v.valuationSubring (VariableChange.mk u 0 0 0 • W).toAffine).a₆ = 0 :=
    hvanish (k := 6) (by omega) (Affine.valuation_a₆_le_one v)
      (by rw [Affine.coe_integralModel_a₆]; simp only [variableChange_a₆]; ring)
  rw [Affine.some_mem_nonsingularReduction_iff v h' hx'_le, Affine.nonsingular_iff']
  set xr := residue v.valuationSubring ⟨x', (Valuation.mem_valuationSubring_iff v x').mpr hx'_le⟩
  set yr := residue v.valuationSubring ⟨y', (Valuation.mem_valuationSubring_iff v y').mpr hy'_le⟩
  have hreq : yr ^ 2 = xr ^ 3 := by
    have hm := ((Affine.equation_integralModel_iff v
      (x := ⟨x', (Valuation.mem_valuationSubring_iff v x').mpr hx'_le⟩)
      (y := ⟨y', (Valuation.mem_valuationSubring_iff v y').mpr hy'_le⟩)).mpr h'.left).map
        (residue v.valuationSubring)
    rw [Affine.equation_iff] at hm
    simpa only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, hra₁, hra₂, hra₃, hra₄, hra₆,
      zero_mul, add_zero] using hm
  refine ⟨fun hns ↦ by
    by_contra hne
    have hxr0 : xr = 0 := (residue_eq_zero_iff _).mpr
      ((Valuation.mem_maximalIdeal_iff (v := v)).mpr (lt_of_le_of_ne hx'_le hne))
    have hyr0 : yr = 0 := eq_zero_of_pow_eq_zero (by rw [hreq, hxr0, zero_pow three_ne_zero])
    have hns2 := hns.2
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, hra₁, hra₂, hra₃, hra₄, hxr0, hyr0,
      mul_zero, add_zero, zero_pow two_ne_zero, sub_self, ne_eq, not_true_eq_false,
      or_self] at hns2, fun hx'1 ↦ ?_⟩
  have hxr_ne : xr ≠ 0 := fun h0 ↦
    ((Valuation.mem_maximalIdeal_iff (v := v)).mp ((residue_eq_zero_iff _).mp h0)).ne hx'1
  have hyr_ne : yr ≠ 0 := fun h0 ↦ pow_ne_zero 3 hxr_ne (by rw [← hreq, h0, zero_pow two_ne_zero])
  refine ⟨by rw [Affine.equation_iff]; simpa only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    hra₁, hra₂, hra₃, hra₄, hra₆, zero_mul, add_zero] using hreq, ?_⟩
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, hra₁, hra₂, hra₃, hra₄, zero_mul, mul_zero,
    add_zero, zero_sub, neg_ne_zero]
  by_cases h2 : (2 : ResidueField v.valuationSubring) = 0
  · left; rw [show (3 : ResidueField v.valuationSubring) = 2 + 1 by norm_num, h2, zero_add, one_mul]
    exact pow_ne_zero 2 hxr_ne
  · right; exact mul_ne_zero h2 hyr_ne

private lemma exists_scaling_symm_some [DecidableEq F] {W : Affine F} (u : Fˣ)
    {x y : F} (h : W.Nonsingular x y) :
    ∃ (x' y' : F) (h' : (VariableChange.mk u 0 0 0 • W).toAffine.Nonsingular x' y'),
      (Affine.Point.addEquivVariableChange W (VariableChange.mk u 0 0 0)).symm (.some x y h) =
        .some x' y' h' ∧ x' = ((u⁻¹ : Fˣ) : F) ^ 2 * x := by
  set e := Affine.Point.addEquivVariableChange W (VariableChange.mk u 0 0 0)
  have hne : e.symm (.some x y h) ≠ 0 := fun h0 ↦
    Affine.Point.some_ne_zero h (e.symm.injective (by simp [h0]))
  obtain ⟨x', y', h', hEq⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  exact ⟨x', y', h', hEq, by
    simpa [e, VariableChange.inv_def] using (congrArg Affine.Point.xCoord hEq).symm⟩

private lemma exists_scaling_unit (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v)
    {m : ℕ} (hm : 0 < m) :
    ∃ u : Fˣ, v.ord (u : F) = -(m : ℤ) ∧ v.ord ((u⁻¹ : Fˣ) : F) = (m : ℤ) ∧
      v ((u⁻¹ : Fˣ) : F) < 1 := by
  obtain ⟨u₀, hu₀⟩ := Valuation.ord_surjective v hv (-(m : ℤ))
  have hu₀_ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀; omega
  let u : Fˣ := Units.mk0 u₀ hu₀_ne
  have hinv : v.ord ((u⁻¹ : Fˣ) : F) = (m : ℤ) := by
    rw [Units.val_inv_eq_inv_val, Valuation.ord_inv, show v.ord (u : F) = -(m : ℤ) from hu₀,
      neg_neg]
  refine ⟨u, hu₀, hinv, ?_⟩
  rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr u⁻¹.ne_zero), hinv,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

private lemma ord_scaling_mul (v : Valuation F ℤᵐ⁰) {u : Fˣ} {m : ℕ}
    (hinv : v.ord ((u⁻¹ : Fˣ) : F) = (m : ℤ)) {z : F} (hz : z ≠ 0) :
    v.ord (((u⁻¹ : Fˣ) : F) ^ 2 * z) = 2 * (m : ℤ) + v.ord z := by
  rw [Valuation.ord_mul v (v.ne_zero_iff.mpr (pow_ne_zero 2 u⁻¹.ne_zero)) (v.ne_zero_iff.mpr hz),
    Valuation.ord_pow, hinv]; ring

private lemma localPointVal_scaling_of_le [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] {u : Fˣ} {m : ℕ} (hu : v.ord (u : F) = -(m : ℤ))
    [IsIntegral v.valuationSubring (VariableChange.mk u 0 0 0 • W)]
    {P : W.Point} (hm : m ≤ localPointVal v P) :
    localPointVal v
      ((Affine.Point.addEquivVariableChange W (VariableChange.mk u 0 0 0)).symm P) + m =
      localPointVal v P := by
  have hinv_ord : v.ord ((u⁻¹ : Fˣ) : F) = (m : ℤ) := by
    rw [Units.val_inv_eq_inv_val, Valuation.ord_inv, hu, neg_neg]
  cases P with
  | zero => simp only [← Affine.Point.zero_def, map_zero, localPointVal] at hm ⊢; omega
  | some x y h =>
    obtain ⟨x', y', h', hEq, hx'_eq⟩ := exists_scaling_symm_some u h
    rw [hEq]
    rcases Nat.eq_zero_or_pos (localPointVal v (.some x y h)) with h0 | hpos
    · rw [show m = 0 by omega] at hinv_ord ⊢
      have hu1 : v ((u⁻¹ : Fˣ) : F) = 1 := by
        rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr u⁻¹.ne_zero), hinv_ord]; simp
      have hx'_le : v x' ≤ 1 := by
        rw [hx'_eq, map_mul, map_pow, hu1, one_pow, one_mul]
        simpa using (localPointVal_eq_zero_iff v (.some x y h)).mp h0
      rw [(localPointVal_eq_zero_iff v _).mpr (by simpa using hx'_le), h0, add_zero]
    · have hx0 : x ≠ 0 := by
        have h1 : 1 < v x := by simpa using (localPointVal_pos_iff v _).mp hpos
        rintro rfl; simp at h1
      have hord_x' : v.ord x' = 2 * (m : ℤ) - 2 * (localPointVal v (.some x y h) : ℤ) := by
        rw [hx'_eq, ord_scaling_mul v hinv_ord hx0, (local_ord_of_pos v hpos).1]; ring
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [(localPointVal_eq_zero_iff v _).mpr (by
          rw [Affine.Point.xCoord_some]; exact (Valuation.mem_valuationSubring_iff v _).mp
            ((Valuation.mem_valuationSubring_iff_ord_nonneg v).mpr (by omega))), zero_add]
      · rw [(local_ord_x_eq_neg_two_mul_iff v (k := localPointVal v (.some x y h) - m)
          (by omega)).mpr ⟨hx'_eq ▸ mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) hx0,
            by rw [hord_x', Nat.cast_sub hlt.le]; ring⟩]; omega

private lemma le_localPointVal_add [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] (hv : Function.Surjective v) {m : ℕ}
    {Q R' : W.Point} (hQ : m ≤ localPointVal v Q) (hR : m ≤ localPointVal v R')
    (hQR : Q + R' ≠ 0) : m ≤ localPointVal v (Q + R') := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Nat.zero_le _
  obtain ⟨u, -, hinv_ord, hu_inv_lt⟩ := exists_scaling_unit v hv hm_pos
  set C : VariableChange F := VariableChange.mk u 0 0 0
  have := isIntegral_scaling (W := W) v hu_inv_lt.le
  set e := Affine.Point.addEquivVariableChange W C
  have hmem_E0 : ∀ {P : W.Point}, m ≤ localPointVal v P →
      e.symm P ∈ (C • W).toAffine.nonsingularReduction v := by
    intro P hP; cases P with
    | zero => simp [← Affine.Point.zero_def]
    | some px py hp =>
      obtain ⟨px', py', hp', hEq, hpx'_eq⟩ := exists_scaling_symm_some u hp
      have hPpos := lt_of_lt_of_le hm_pos hP
      have hpx0 : px ≠ 0 := by
        have h1 : 1 < v px := by simpa using (localPointVal_pos_iff v _).mp hPpos
        rintro rfl; simp at h1
      have hpx'_ord : v.ord px' = 2 * (m : ℤ) - 2 * (localPointVal v (.some px py hp) : ℤ) := by
        rw [hpx'_eq, ord_scaling_mul v hinv_ord hpx0, (local_ord_of_pos v hPpos).1]; ring
      have hpx'_ne : px' ≠ 0 := hpx'_eq ▸ mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) hpx0
      rw [hEq]; rcases eq_or_lt_of_le hP with rfl | hlt
      · have hx'1 : v px' = 1 := by
          rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hpx'_ne), hpx'_ord]; simp
        exact (scaling_some_mem_nonsingularReduction_iff (W := W) v hu_inv_lt hp' hx'1.le).mpr hx'1
      · refine Affine.mem_nonsingularReduction_of_one_lt v ?_
        rw [Affine.Point.xCoord_some, Valuation.valuation_eq_exp_neg_ord v
          (v.ne_zero_iff.mpr hpx'_ne), ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hsum_E0 : e.symm (Q + R') ∈ (C • W).toAffine.nonsingularReduction v := by
    rw [map_add]; exact add_mem (hmem_E0 hQ) (hmem_E0 hR)
  obtain ⟨x, y, hxy, hEq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQR
  rw [hEq] at hsum_E0 ⊢
  obtain ⟨x', y', h', hEq', hx'_eq⟩ := exists_scaling_symm_some u hxy
  rw [hEq'] at hsum_E0
  have hx'_ge_one : 1 ≤ v x' := by
    rcases le_or_gt (v x') 1 with hx'_le | hx'_gt
    · exact ((scaling_some_mem_nonsingularReduction_iff (W := W) v hu_inv_lt h' hx'_le).mp
        hsum_E0).ge
    · exact hx'_gt.le
  have hx'_ne : x' ≠ 0 := by rintro rfl; simp at hx'_ge_one
  have hx0 : x ≠ 0 := right_ne_zero_of_mul (hx'_eq ▸ hx'_ne)
  have hord_x'_le : v.ord x' ≤ 0 := by
    rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hx'_ne),
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hx'_ge_one; omega
  have hord_x_le : v.ord x ≤ -2 * (m : ℤ) := by
    have := hx'_eq ▸ ord_scaling_mul v hinv_ord hx0; omega
  have hx_gt : 1 < v x := by
    rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hx0),
      ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hord_eq := (local_ord_of_pos v ((localPointVal_pos_iff v (.some x y hxy)).mpr
    (by rw [Affine.Point.xCoord_some]; exact hx_gt))).1
  omega

private lemma local_valuation_x_sub_x [DecidableEq F] {W : Affine F} (v : Valuation F ℤᵐ⁰)
    [IsIntegral v.valuationSubring W] (hv : Function.Surjective v)
    {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hns : Affine.Point.some x₁ y₁ h₁ ∈ W.nonsingularReduction v ∨
      Affine.Point.some x₂ y₂ h₂ ∈ W.nonsingularReduction v) :
    v.ord (x₁ - x₂) =
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) : ℤ) +
      (localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) : ℤ) -
      2 * (localPointVal v (.some x₁ y₁ h₁) : ℤ) - 2 * (localPointVal v (.some x₂ y₂ h₂) : ℤ) := by
  rcases Nat.eq_zero_or_pos (localPointVal v (.some x₁ y₁ h₁)) with hn1 | hn1 <;>
    rcases Nat.eq_zero_or_pos (localPointVal v (.some x₂ y₂ h₂)) with hn2 | hn2
  · rcases hns with hns1 | hns2
    · exact local_valuation_x_sub_x_case3 v h₁ h₂ hx hn1 hn2 hns1
    · exact local_valuation_x_sub_x_symm v h₁ h₂
        (local_valuation_x_sub_x_case3 v h₂ h₁ hx.symm hn2 hn1 hns2)
  · exact local_valuation_x_sub_x_symm v h₁ h₂
       (local_valuation_x_sub_x_case1 v h₂ h₁ hx.symm hn2 hn1)
  · exact local_valuation_x_sub_x_case1 v h₁ h₂ hx hn1 hn2
  · set m := min (localPointVal v (.some x₁ y₁ h₁)) (localPointVal v (.some x₂ y₂ h₂))
    have hm_pos : 0 < m := lt_min hn1 hn2
    have hm1 := min_le_left (localPointVal v (.some x₁ y₁ h₁)) (localPointVal v (.some x₂ y₂ h₂))
    have hm2 := min_le_right (localPointVal v (.some x₁ y₁ h₁)) (localPointVal v (.some x₂ y₂ h₂))
    obtain ⟨u, hu_ord, hinv_ord, hu_inv_lt⟩ := exists_scaling_unit v hv hm_pos
    have := isIntegral_scaling (W := W) v hu_inv_lt.le
    obtain ⟨x₁', y₁', h₁', he1, hx₁'_eq⟩ := exists_scaling_symm_some u h₁
    obtain ⟨x₂', y₂', h₂', he2, hx₂'_eq⟩ := exists_scaling_symm_some u h₂
    have hx' : x₁' ≠ x₂' := fun heq ↦
      hx (mul_left_cancel₀ (pow_ne_zero 2 u⁻¹.ne_zero) (hx₁'_eq ▸ hx₂'_eq ▸ heq))
    have hm_add := le_localPointVal_add v hv hm1 hm2
      (by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _)
    have hm_sub :
        m ≤ localPointVal v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) := by
      rw [sub_eq_add_neg]; exact le_localPointVal_add v hv hm1 (by rwa [localPointVal_neg])
        (by rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hx]
            exact Affine.Point.some_ne_zero _)
    have hs1 := localPointVal_scaling_of_le (W := W) v hu_ord hm1
    have hs2 := localPointVal_scaling_of_le (W := W) v hu_ord hm2
    have hs_add := localPointVal_scaling_of_le (W := W) v hu_ord hm_add
    have hs_sub := localPointVal_scaling_of_le (W := W) v hu_ord hm_sub
    rw [he1] at hs1; rw [he2] at hs2
    rw [map_add, he1, he2] at hs_add; rw [map_sub, he1, he2] at hs_sub
    have hns_of_eq : ∀ {a b a' b' : F} {ha : W.Nonsingular a b}
        {ha' : (VariableChange.mk u 0 0 0 • W).toAffine.Nonsingular a' b'},
        localPointVal v (.some a b ha) = m → a' = ((u⁻¹ : Fˣ) : F) ^ 2 * a →
          Affine.Point.some a' b' ha' ∈
            (VariableChange.mk u 0 0 0 • W).toAffine.nonsingularReduction v := by
      intro a b a' b' ha ha' heq ha'_eq
      have hpos : 0 < localPointVal v (.some a b ha) := heq.symm ▸ hm_pos
      have ha0 : a ≠ 0 := by
        have h1 : 1 < v a := by simpa using (localPointVal_pos_iff v _).mp hpos
        rintro rfl; simp at h1
      have ho : v.ord a' = 0 := by
        rw [ha'_eq, ord_scaling_mul v hinv_ord ha0, (local_ord_of_pos v hpos).1]; omega
      have ha'_1 : v a' = 1 := by
        rw [Valuation.valuation_eq_exp_neg_ord v
          (v.ne_zero_iff.mpr (ha'_eq ▸ mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) ha0)), ho]; simp
      exact (scaling_some_mem_nonsingularReduction_iff (W := W) v hu_inv_lt ha' ha'_1.le).mpr ha'_1
    have hsub_id : v.ord (x₁' - x₂') =
        (localPointVal v (Affine.Point.some x₁' y₁' h₁' + Affine.Point.some x₂' y₂' h₂') : ℤ) +
        (localPointVal v (Affine.Point.some x₁' y₁' h₁' - Affine.Point.some x₂' y₂' h₂') : ℤ) -
        2 * (localPointVal v (.some x₁' y₁' h₁') : ℤ) -
        2 * (localPointVal v (.some x₂' y₂' h₂') : ℤ) := by
      rcases le_total (localPointVal v (.some x₁ y₁ h₁)) (localPointVal v (.some x₂ y₂ h₂)) with
        hle | hle
      · rcases Nat.eq_zero_or_pos (localPointVal v (.some x₂' y₂' h₂')) with h2_zero | h2_pos
        · exact local_valuation_x_sub_x_case3 v h₁' h₂' hx' (by omega) h2_zero
            (hns_of_eq (min_eq_left hle).symm hx₁'_eq)
        · exact local_valuation_x_sub_x_symm v h₁' h₂'
            (local_valuation_x_sub_x_case1 v h₂' h₁' hx'.symm h2_pos (by omega))
      · rcases Nat.eq_zero_or_pos (localPointVal v (.some x₁' y₁' h₁')) with h1_zero | h1_pos
        · exact local_valuation_x_sub_x_symm v h₁' h₂'
            (local_valuation_x_sub_x_case3 v h₂' h₁' hx'.symm (by omega) h1_zero
              (hns_of_eq (min_eq_right hle).symm hx₂'_eq))
        · exact local_valuation_x_sub_x_case1 v h₁' h₂' hx' h1_pos (by omega)
    have hord_scale : v.ord (x₁' - x₂') = 2 * (m : ℤ) + v.ord (x₁ - x₂) := by
      rw [show x₁' - x₂' = ((u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) by rw [hx₁'_eq, hx₂'_eq]; ring,
        ord_scaling_mul v hinv_ord (sub_ne_zero.mpr hx)]
    omega

section GlobalXDifference

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Exact local valuation identity for differences of `x`-coordinates.**
For an integral Weierstrass curve `W` over a Dedekind domain `R`, a height-one prime `v`, and two
points `Q = (x₁, y₁)` and `R' = (x₂, y₂)` with `x₁ ≠ x₂`, if at least one of `Q` or `R'` has
nonsingular reduction at `v`, then
`ord_v(x₁ - x₂) = ν_v(Q + R') + ν_v(Q - R') - 2 ν_v(Q) - 2 ν_v(R')`. -/
theorem valuation_x_sub_x [DecidableEq K] (W : WeierstrassCurve R) (v : HeightOneSpectrum R)
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : (W.baseChange K).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange K).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hns :
      have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
      Affine.Point.some x₁ y₁ h₁ ∈ (W.baseChange K).toAffine.nonsingularReduction (v.valuation K) ∨
      Affine.Point.some x₂ y₂ h₂ ∈ (W.baseChange K).toAffine.nonsingularReduction (v.valuation K)) :
    (v.valuation K).ord (x₁ - x₂) =
      (pointValuation W v (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) : ℤ) +
      (pointValuation W v (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) : ℤ) -
      2 * (pointValuation W v (.some x₁ y₁ h₁) : ℤ) -
      2 * (pointValuation W v (.some x₂ y₂ h₂) : ℤ) := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  simp only [← localPointVal_eq_pointValuation W v]
  exact local_valuation_x_sub_x (v.valuation K) (v.valuation_surjective K) h₁ h₂ hx hns

/-- **Exact global fractional ideal factorization of `x(Q) - x(R')`.**
If for every height-one prime `v` of `R`, at least one of `Q = (x₁, y₁)` or `R' = (x₂, y₂)`
(with `x₁ ≠ x₂`) has nonsingular reduction at `v`, then
`(x₁ - x₂) = D(Q + R') * D(Q - R') * D(Q)⁻¹ ^ 2 * D(R')⁻¹ ^ 2`. -/
theorem fractionalIdeal_x_sub_x [DecidableEq K] (W : WeierstrassCurve R)
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : (W.baseChange K).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange K).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hns : ∀ v : HeightOneSpectrum R,
      have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
      Affine.Point.some x₁ y₁ h₁ ∈ (W.baseChange K).toAffine.nonsingularReduction (v.valuation K) ∨
      Affine.Point.some x₂ y₂ h₂ ∈ (W.baseChange K).toAffine.nonsingularReduction (v.valuation K)) :
    FractionalIdeal.spanSingleton R⁰ (x₁ - x₂) =
      (pointDenomIdeal W (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) :
          FractionalIdeal R⁰ K) *
        (pointDenomIdeal W (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) :
          FractionalIdeal R⁰ K) *
        (pointDenomIdeal W (.some x₁ y₁ h₁) : FractionalIdeal R⁰ K)⁻¹ ^ 2 *
        (pointDenomIdeal W (.some x₂ y₂ h₂) : FractionalIdeal R⁰ K)⁻¹ ^ 2 := by
  have hQne : Affine.Point.some x₁ y₁ h₁ ≠ 0 := Affine.Point.some_ne_zero _
  have hRne : Affine.Point.some x₂ y₂ h₂ ≠ 0 := Affine.Point.some_ne_zero _
  have hAddNe : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ ≠ 0 :=
    Affine.Point.add_of_X_ne hx ▸ Affine.Point.some_ne_zero _
  have hSubNe : Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ ≠ 0 := by
    rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx]
    exact Affine.Point.some_ne_zero _
  have hDadd := FractionalIdeal.coeIdeal_ne_zero (K := K).mpr (pointDenomIdeal_ne_bot W hAddNe)
  have hDsub := FractionalIdeal.coeIdeal_ne_zero (K := K).mpr (pointDenomIdeal_ne_bot W hSubNe)
  have hDQ := FractionalIdeal.coeIdeal_ne_zero (K := K).mpr (pointDenomIdeal_ne_bot W hQne)
  have hDR := FractionalIdeal.coeIdeal_ne_zero (K := K).mpr (pointDenomIdeal_ne_bot W hRne)
  exact congrArg Units.val (FractionalIdeal.units_ext_count
    (I := Units.mk0 _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))
    (J := Units.mk0 _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hDadd hDsub)
      (pow_ne_zero 2 (inv_ne_zero hDQ))) (pow_ne_zero 2 (inv_ne_zero hDR)))) fun v ↦ by
      simp only [Units.val_mk0]
      rw [count_spanSingleton_eq_ord v (sub_ne_zero.mpr hx),
        FractionalIdeal.count_mul K v
          (mul_ne_zero (mul_ne_zero hDadd hDsub) (pow_ne_zero 2 (inv_ne_zero hDQ)))
          (pow_ne_zero 2 (inv_ne_zero hDR)),
        FractionalIdeal.count_mul K v (mul_ne_zero hDadd hDsub) (pow_ne_zero 2 (inv_ne_zero hDQ)),
        FractionalIdeal.count_mul K v hDadd hDsub,
        FractionalIdeal.count_pow, FractionalIdeal.count_pow,
        FractionalIdeal.count_inv, FractionalIdeal.count_inv,
        count_pointDenomIdeal W hAddNe v, count_pointDenomIdeal W hSubNe v,
        count_pointDenomIdeal W hQne v, count_pointDenomIdeal W hRne v,
        valuation_x_sub_x W v h₁ h₂ hx (hns v)]
      ring)

end GlobalXDifference

end XDifference

/-! ### Part 3: Square-in-ray-class lemma -/

section RayClassSquare

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- For a point `Q = (x, y)` with `n := ν_v(Q) ≥ 1`, `v(x³ / y² - 1) ≤ exp (-n)`. -/
theorem valuation_x_cube_div_y_sq_sub_one (W : WeierstrassCurve R) (v : HeightOneSpectrum R)
    {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) :
    v.valuation K (x ^ 3 / y ^ 2 - 1) ≤
      WithZero.exp (-(pointValuation W v (.some x y h) : ℤ)) := by
  have := isIntegral_heightOneSpectrum_baseChange (K := K) W v
  set n := pointValuation W v (.some x y h)
  have hx : 1 < v.valuation K x := by simpa using (pointValuation_pos_iff W v _).mp hpos
  have hy : 1 < v.valuation K y :=
    hx.trans (Affine.valuation_x_lt_valuation_y (v.valuation K) h.left hx)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hvx : v.valuation K x = WithZero.exp (2 * (n : ℤ)) :=
    valuation_x_of_pointValuation_pos W v hpos
  have hvy : v.valuation K y = WithZero.exp (3 * (n : ℤ)) :=
    valuation_y_of_pointValuation_pos W v hpos
  have hEq : x ^ 3 / y ^ 2 - 1 =
      (W.baseChange K).a₁ * (x / y) + (W.baseChange K).a₃ * (1 / y) -
      (W.baseChange K).a₂ * (x / y) ^ 2 - (W.baseChange K).a₄ * (x / y ^ 2) -
      (W.baseChange K).a₆ * (1 / y ^ 2) := by
    have heq := ((W.baseChange K).toAffine.equation_iff x y).mp h.left
    field_simp [hy0]; linear_combination -heq
  have hv_xy : v.valuation K (x / y) = WithZero.exp (-(n : ℤ)) := by
    rw [map_div₀, hvx, hvy, ← WithZero.exp_sub]; congr 1; ring
  have hv_inv_y : v.valuation K (1 / y) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [map_div₀, map_one, hvy, ← WithZero.exp_zero, ← WithZero.exp_sub, WithZero.exp_le_exp]
    omega
  have hv_xy2 : v.valuation K ((x / y) ^ 2) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [map_pow, hv_xy, ← WithZero.exp_nsmul, WithZero.exp_le_exp]; simp; omega
  have hv_xy_sq : v.valuation K (x / y ^ 2) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [map_div₀, map_pow, hvx, hvy, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_le_exp]
    simp; omega
  have hv_inv_y2 : v.valuation K (1 / y ^ 2) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [map_div₀, map_one, map_pow, hvy, ← WithZero.exp_nsmul, ← WithZero.exp_zero,
      ← WithZero.exp_sub, WithZero.exp_le_exp]; simp; omega
  rw [hEq]
  exact val_sub_le (val_sub_le (val_sub_le (val_add_le
    (val_mul_le_of_le_one (Affine.valuation_a₁_le_one (v.valuation K)) hv_xy.le)
    (val_mul_le_of_le_one (Affine.valuation_a₃_le_one (v.valuation K)) hv_inv_y))
    (val_mul_le_of_le_one (Affine.valuation_a₂_le_one (v.valuation K)) hv_xy2))
    (val_mul_le_of_le_one (Affine.valuation_a₄_le_one (v.valuation K)) hv_xy_sq))
    (val_mul_le_of_le_one (Affine.valuation_a₆_le_one (v.valuation K)) hv_inv_y2)

/-- Guarded `ord_v` version of `valuation_x_cube_div_y_sq_sub_one`: when `x³ / y² ≠ 1`,
`ord_v(x³ / y² - 1) ≥ ν_v(Q)`. -/
theorem ord_x_cube_div_y_sq_sub_one (W : WeierstrassCurve R) (v : HeightOneSpectrum R)
    {x y : K} {h : (W.baseChange K).toAffine.Nonsingular x y}
    (hpos : 0 < pointValuation W v (.some x y h)) (hne : x ^ 3 / y ^ 2 ≠ 1) :
    (pointValuation W v (.some x y h) : ℤ) ≤ (v.valuation K).ord (x ^ 3 / y ^ 2 - 1) := by
  have hle := valuation_x_cube_div_y_sq_sub_one W v hpos
  rw [Valuation.valuation_eq_exp_neg_ord _ ((v.valuation K).ne_zero_iff.mpr (sub_ne_zero.mpr hne)),
    WithZero.exp_le_exp] at hle
  omega

/-- **Exact square congruence modulo `v^k`**: if `x = a / b²` and `y = c / b³` in coprime integral
coordinates (`a, c ∉ v`) with `v^k ∣ (b)`, then `a * (a / c)² = x³ / y²`, `a³ ≡ c² (mod v^k)`,
and the residue class `[a]` is the square `([c] * [a]⁻¹)²` in `R ⧸ v^k` (and in `(R ⧸ v^k)ˣ`). -/
theorem mk_eq_sq_of_pointValuation_pos (W : WeierstrassCurve R) (v : HeightOneSpectrum R)
    {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    {a b c : R} {k : ℕ} (hb0 : b ≠ 0) (ha : a ∉ v.asIdeal) (hc : c ∉ v.asIdeal)
    (hbk : v.asIdeal ^ k ∣ Ideal.span {b})
    (hx : x = algebraMap R K a / algebraMap R K b ^ 2)
    (hy : y = algebraMap R K c / algebraMap R K b ^ 3) :
    let π := Ideal.Quotient.mk (v.asIdeal ^ k)
    x ^ 3 / y ^ 2 = algebraMap R K a * (algebraMap R K a / algebraMap R K c) ^ 2 ∧
    a ^ 3 - c ^ 2 ∈ v.asIdeal ^ k ∧
    ∃ u : (R ⧸ v.asIdeal ^ k)ˣ, (u : R ⧸ v.asIdeal ^ k) = π a ∧
      ∃ w : (R ⧸ v.asIdeal ^ k)ˣ, u = w ^ 2 ∧ (w : R ⧸ v.asIdeal ^ k) * π a = π c := by
  intro π
  have hfa : algebraMap R K a ≠ 0 := fun h0 ↦ ha (by
    rw [(IsFractionRing.injective R K) (h0.trans (map_zero _).symm)]; exact v.asIdeal.zero_mem)
  have hfb : algebraMap R K b ≠ 0 := fun h0 ↦ hb0 ((IsFractionRing.injective R K)
    (h0.trans (map_zero _).symm))
  have hfc : algebraMap R K c ≠ 0 := fun h0 ↦ hc (by
    rw [(IsFractionRing.injective R K) (h0.trans (map_zero _).symm)]; exact v.asIdeal.zero_mem)
  have hratio : x ^ 3 / y ^ 2 = algebraMap R K a * (algebraMap R K a / algebraMap R K c) ^ 2 := by
    rw [hx, hy]; field_simp [hfb, hfc]
  have hva : v.valuation K (algebraMap R K a) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff_mem_primeCompl]
    exact ha
  have hvc : v.valuation K (algebraMap R K c) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff_mem_primeCompl]
    exact hc
  have hvb_le : v.valuation K (algebraMap R K b) ≤ WithZero.exp (-(k : ℤ)) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_dvd b k).mpr hbk
  have hmem : a ^ 3 - c ^ 2 ∈ v.asIdeal ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hvb_lt : v.valuation K (algebraMap R K b) < 1 :=
        hvb_le.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
      have hpow_lt : v.valuation K (algebraMap R K b) ^ 2 < 1 := by
        rw [sq]
        calc v.valuation K (algebraMap R K b) * v.valuation K (algebraMap R K b)
            < 1 * v.valuation K (algebraMap R K b) :=
              mul_lt_mul_of_pos_right hvb_lt (zero_lt_iff.mpr ((v.valuation K).ne_zero_iff.mpr hfb))
          _ = v.valuation K (algebraMap R K b) := one_mul _
          _ < 1 := hvb_lt
      have hvx_gt : 1 < v.valuation K x := by
        rw [hx, map_div₀, map_pow, hva, one_div]
        exact (one_lt_inv₀ (pow_pos (zero_lt_iff.mpr ((v.valuation K).ne_zero_iff.mpr hfb)) 2)).mpr
          hpow_lt
      have hpos : 0 < pointValuation W v (.some x y h) :=
        (pointValuation_pos_iff W v _).mpr (by rw [Affine.Point.xCoord_some]; exact hvx_gt)
      have hkn : k ≤ pointValuation W v (.some x y h) := by
        have hvx := (congrArg (v.valuation K) hx).symm.trans
          (valuation_x_of_pointValuation_pos W v hpos)
        rw [map_div₀, map_pow, hva, one_div] at hvx
        have hvb_eq : v.valuation K (algebraMap R K b) ^ 2 =
            WithZero.exp (-2 * (pointValuation W v (.some x y h) : ℤ)) := by
          have hinv := congrArg Inv.inv hvx
          rw [inv_inv, ← WithZero.exp_neg] at hinv; simpa [neg_mul] using hinv
        have hpow_le : v.valuation K (algebraMap R K b) ^ 2 ≤ WithZero.exp (-2 * (k : ℤ)) :=
          (pow_le_pow_left' hvb_le 2).trans_eq (by rw [← WithZero.exp_nsmul]; congr 1; simp)
        rw [hvb_eq, WithZero.exp_le_exp] at hpow_le; omega
      have hdiff_le : v.valuation K (x ^ 3 / y ^ 2 - 1) ≤ WithZero.exp (-(k : ℤ)) :=
        (valuation_x_cube_div_y_sq_sub_one W v hpos).trans (WithZero.exp_le_exp.mpr (by omega))
      have halg : algebraMap R K (a ^ 3 - c ^ 2) =
          (x ^ 3 / y ^ 2 - 1) * algebraMap R K c ^ 2 := by
        rw [hratio, map_sub, map_pow, map_pow]; field_simp [hfc]
      have hval_diff : v.intValuation (a ^ 3 - c ^ 2) ≤ WithZero.exp (-(k : ℤ)) := by
        have h1 : v.valuation K (algebraMap R K (a ^ 3 - c ^ 2)) ≤ WithZero.exp (-(k : ℤ)) := by
          rw [halg, map_mul, map_pow, hvc, one_pow, mul_one]; exact hdiff_le
        rwa [HeightOneSpectrum.valuation_of_algebraMap] at h1
      exact (v.intValuation_le_pow_iff_mem (a ^ 3 - c ^ 2) k).mp hval_diff
  have hisUnit : ∀ r : R, r ∉ v.asIdeal → IsUnit (π r) := fun r hr ↦ by
    have hcop : Ideal.span {r} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      exact hr ((Ideal.span_singleton_le_iff_mem _).mp
        (le_sup_left.trans (v.isMaximal.eq_of_le hne le_sup_right).symm.le))
    have hcopk : Ideal.span {r} ⊔ v.asIdeal ^ k = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hcop).pow_right (n := k))
    obtain ⟨s, hs, t, ht, hst⟩ :=
      Submodule.mem_sup.mp (hcopk.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hs
    refine IsUnit.of_mul_eq_one (π q) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have h1 : r * q - 1 = -t := by linear_combination hst
    rw [h1]; exact (v.asIdeal ^ k).neg_mem ht
  obtain ⟨u, hu⟩ := hisUnit a ha
  obtain ⟨uc, huc⟩ := hisUnit c hc
  refine ⟨hratio, hmem, u, hu, uc * u⁻¹, ?_, ?_⟩
  · have hcongr : π a ^ 3 = π c ^ 2 := by
      rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    have hmul : ((uc * u⁻¹) ^ 2 : (R ⧸ v.asIdeal ^ k)ˣ) * u ^ 2 = u * u ^ 2 := by
      apply Units.ext; simp only [Units.val_mul, Units.val_pow_eq_pow_val, hu, huc]
      calc ((π c * (u⁻¹ : (R ⧸ v.asIdeal ^ k)ˣ)) ^ 2) * π a ^ 2
          = π c ^ 2 * ((u⁻¹ : (R ⧸ v.asIdeal ^ k)ˣ) * u) ^ 2 := by rw [hu]; ring
        _ = π c ^ 2 := by simp
        _ = π a * π a ^ 2 := by rw [← hcongr]; ring
    exact (mul_right_cancel hmul).symm
  · simp only [Units.val_mul, huc, ← hu]
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **Global fractional ideal ray-class square identity**: for any point `Q = (x, y)` with `x ≠ 0`
and `y ≠ 0`, `A(Q) = (x³ / y²) * (C(Q) * A(Q)⁻¹)²`. -/
theorem pointNumXIdeal_eq_spanSingleton_mul_sq (W : WeierstrassCurve R) {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (pointNumXIdeal W (.some x y h) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (x ^ 3 / y ^ 2) *
        ((pointNumYIdeal W (.some x y h) : FractionalIdeal R⁰ K) *
          (pointNumXIdeal W (.some x y h) : FractionalIdeal R⁰ K)⁻¹) ^ 2 := by
  have hA := FractionalIdeal.coeIdeal_ne_zero (K := K).mpr (pointNumXIdeal_ne_bot W h hx0)
  have hC := FractionalIdeal.coeIdeal_ne_zero (K := K).mpr (pointNumYIdeal_ne_bot W h hy0)
  have hratio0 : x ^ 3 / y ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 3 hx0) (pow_ne_zero 2 hy0)
  have hspan0 := FractionalIdeal.spanSingleton_ne_zero_iff (S := R⁰).mpr hratio0
  have hsq0 := pow_ne_zero 2 (mul_ne_zero hC (inv_ne_zero hA))
  exact congrArg Units.val (FractionalIdeal.units_ext_count
    (I := Units.mk0 _ hA) (J := Units.mk0 _ (mul_ne_zero hspan0 hsq0)) fun v ↦ by
      simp only [Units.val_mk0]
      rw [FractionalIdeal.count_mul K v hspan0 hsq0, FractionalIdeal.count_pow,
        FractionalIdeal.count_mul K v hC (inv_ne_zero hA), FractionalIdeal.count_inv,
        count_spanSingleton_eq_ord v hratio0, Valuation.ord_div _ (pow_ne_zero 3 hx0)
          (pow_ne_zero 2 hy0), Valuation.ord_pow, Valuation.ord_pow,
        count_pointNumXIdeal W h hx0 v, count_pointNumYIdeal W h hy0 v]
      push_cast; ring)

end RayClassSquare

/-! ### Part 4: Symmetric `x`-coordinate identities -/

section EllipticNet

variable {F : Type*} [Field F] [DecidableEq F]

private lemma sym2x_add_sub_components {W : Affine F} {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xCoord +
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xCoord) * (x₁ - x₂) ^ 2 =
      2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ ∧
    ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xCoord *
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xCoord) * (x₁ - x₂) ^ 2 =
      (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈ := by
  have hadd : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ =
      .some _ _ (Affine.nonsingular_add h₁ h₂ (fun h ↦ hx h.1)) := Affine.Point.add_of_X_ne hx
  have hsub : Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ =
      .some _ _ (Affine.nonsingular_add h₁ ((Affine.nonsingular_neg ..).mpr h₂)
        (fun h ↦ hx h.1)) := by
    rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx]
  obtain ⟨t, _, ht⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x
    (Affine.Point.some x₁ y₁ h₁) (Affine.Point.some x₂ y₂ h₂)
  rw [hadd, hsub, Affine.Point.sym2x_some_some, Affine.Point.addSubMap_sym2x_some_some] at ht
  have ht0 := congrFun ht 0; have ht1 := congrFun ht 1; have ht2 := congrFun ht 2
  simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one] at ht0 ht1 ht2
  rw [hadd, hsub, Affine.Point.xCoord_some, Affine.Point.xCoord_some, ← ht2]
  exact ⟨by linear_combination ht1, by linear_combination ht0⟩

/-- Sum of `x`-coordinates of `P + Q` and `P - Q` for affine points with `x₁ ≠ x₂`:
`(x(P + Q) + x(P - Q)) (x₁ - x₂)² = 2 (x₁ + x₂) (x₁ x₂) + b₂ x₁ x₂ + b₄ (x₁ + x₂) + b₆`. -/
theorem addX_add_subX_eq {W : Affine F} {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xCoord +
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xCoord) * (x₁ - x₂) ^ 2 =
      2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ :=
  (sym2x_add_sub_components h₁ h₂ hx).1

/-- Product of `x`-coordinates of `P + Q` and `P - Q` for affine points with `x₁ ≠ x₂`:
`x(P + Q) x(P - Q) (x₁ - x₂)² = (x₁ x₂)² - b₄ x₁ x₂ - b₆ (x₁ + x₂) - b₈`. -/
theorem addX_mul_subX_eq {W : Affine F} {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xCoord *
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xCoord) * (x₁ - x₂) ^ 2 =
      (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈ :=
  (sym2x_add_sub_components h₁ h₂ hx).2

/-- **Symmetric four-point `x`-coordinate identity** on a Weierstrass curve over any field `F`:
for affine points `P = (x₁, y₁)`, `Q = (x₂, y₂)`, `R = (x₃, y₃)` with `x₁ ≠ x₂` and `x₁ ≠ x₃`,
`(x(P + Q) - x(R)) (x(P - Q) - x(R)) (x(P) - x(Q))² =
(x(P + R) - x(Q)) (x(P - R) - x(Q)) (x(P) - x(R))²`. -/
theorem xCoord_four_point_identity {W : Affine F} {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (h₃ : W.Nonsingular x₃ y₃)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) :
    ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xCoord - x₃) *
      ((Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xCoord - x₃) * (x₁ - x₂) ^ 2 =
    ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₃ y₃ h₃).xCoord - x₂) *
      ((Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₃ y₃ h₃).xCoord - x₂) * (x₁ - x₃) ^ 2 := by
  have ⟨h12s, h12m⟩ := sym2x_add_sub_components h₁ h₂ h₁₂
  have ⟨h13s, h13m⟩ := sym2x_add_sub_components h₁ h₃ h₁₃
  linear_combination h12m - x₃ * h12s - h13m + x₂ * h13s

end EllipticNet

section Witnesses

/-- Non-vacuity witness: on `y² = x³ - x` over `ℤ`, the `2`-torsion point `(0, 0)` has `ν_v = 0`
at every height-one prime `v` of `ℤ`. -/
theorem pointValuation_curveX3SubX_witness (v : HeightOneSpectrum ℤ)
    (h : ((TauCeti.CurveX3SubX.curve ℤ).baseChange ℚ).toAffine.Nonsingular 0 0) :
    pointValuation (TauCeti.CurveX3SubX.curve ℤ) v (.some 0 0 h) = 0 := by
  simp [pointValuation_some]

/-- Non-vacuity witness: on `y² = x³ - x` over `ℤ`, `(0, 0)` is nonsingular and has denominator
ideal `⊤`. -/
theorem pointDenomIdeal_curveX3SubX_witness :
    ∃ (h : ((TauCeti.CurveX3SubX.curve ℤ).baseChange ℚ).toAffine.Nonsingular 0 0),
      pointDenomIdeal (TauCeti.CurveX3SubX.curve ℤ) (.some 0 0 h) = ⊤ := by
  refine ⟨Affine.nonsingular_zero.mpr ⟨by simp [baseChange], .inr (by simp [baseChange])⟩, ?_⟩
  rw [pointDenomIdeal_some]
  simp only [pointValuation_curveX3SubX_witness, pow_zero]; rw [finprod_one, Ideal.one_eq_top]

end Witnesses

end WeierstrassCurve
