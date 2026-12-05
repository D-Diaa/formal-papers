module

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Classical Isomorphism of Bishop Reals with `ℝ` and Classical Omniscience Principles

This module bridges constructive Bishop real numbers `BishopReal` with Mathlib's classical real
field `ℝ` under standard Lean axioms. We evaluate constructive rationals `BishopRat` and regular
dyadic Cauchy sequences `BishopReal` in `ℝ`, construct an explicit dyadic floor section
`ofReal : ℝ → BishopReal`, establish the canonical ring- and order-preserving quotient equivalence
`Quotient instSetoidBishopReal ≃ ℝ`, and prove that `LimitedPrincipleOfOmniscience`,
`MarkovPrinciple`, and `AntiSpeckerProperty` hold classically (with `AntiSpeckerProperty` deduced
from sequential compactness of `[0, 1]` in `ℝ`).

## Main declarations

- `BishopReal.BishopRat.toReal`: classical real evaluation `(q.num : ℝ) / (q.den : ℝ)` of
  constructive fractions, preserving ring operations, absolute value, powers, dyadic units,
  equivalence `≈ᵣ`, and strict/weak order.
- `BishopReal.cauchySeq_seq_toReal`, `BishopReal.exists_tendsto_seq_toReal`,
  `BishopReal.toReal`, `BishopReal.tendsto_seq_toReal`,
  `BishopReal.abs_seq_toReal_sub_toReal_le`: Cauchy convergence of rational approximations in `ℝ`,
  classical limit extraction, and the sharp rate bound `|(x.seq n).toReal - x.toReal| ≤ (1/2)^n`.
- `BishopReal.equiv_iff_toReal_eq`, `BishopReal.lt_iff_toReal_lt`, `BishopReal.le_iff_toReal_le`,
  `BishopReal.apart_iff_toReal_ne`, `BishopReal.convergesTo_iff_tendsto_toReal`: exact reflection
  and preservation of equivalence, order, apartness, and sequence convergence under `toReal`.
- `BishopReal.ofReal`, `BishopReal.toReal_ofReal`, `BishopReal.ofReal_toReal_equiv`,
  `BishopReal.quotEquivReal`: dyadic floor section `ℝ → BishopReal` and canonical equivalence
  `Quotient instSetoidBishopReal ≃ ℝ` preserving ring and order structure.
- `BishopReal.classical_limitedPrincipleOfOmniscience`, `BishopReal.classical_markovPrinciple`,
  `BishopReal.classical_antiSpeckerProperty`, `BishopReal.not_isSpeckerSeq_classical`: classical
  validity of `LPO`, `MP`, and `AS_[0,1]` via Bolzano–Weierstrass sequential compactness on
  `Set.Icc (0 : ℝ) 1`, refuting Specker sequences classically.
-/

public section

open scoped PaperLib.BishopReal

namespace PaperLib.BishopReal

/-! ### Classical real evaluation of constructive rationals (`BishopRat.toReal`) -/

namespace BishopRat

/-- Classical evaluation of a constructive fraction `q : BishopRat` in `ℝ` as
`(q.num : ℝ) / (q.den : ℝ)`. Because `q.den ≥ 1`, the denominator is strictly positive. -/
noncomputable def toReal (q : BishopRat) : ℝ := (q.num : ℝ) / (q.den : ℝ)

/-- Definitional expansion of `BishopRat.toReal`. -/
theorem toReal_def (q : BishopRat) : q.toReal = (q.num : ℝ) / (q.den : ℝ) := by rfl

/-- The coerced real denominator `(q.den : ℝ)` of any `q : BishopRat` is strictly positive. -/
theorem cast_den_pos (q : BishopRat) : (0 : ℝ) < (q.den : ℝ) := by
  exact_mod_cast q.den_pos

/-- The coerced real denominator `(q.den : ℝ)` of any `q : BishopRat` is nonzero. -/
theorem cast_den_ne_zero (q : BishopRat) : (q.den : ℝ) ≠ 0 :=
  ne_of_gt (cast_den_pos q)

/-- Evaluating an explicit fraction `⟨n, d⟩` in `ℝ` gives `(n : ℝ) / ((d : ℝ) + 1)`. -/
@[simp] theorem toReal_mk (n : Int) (d : Nat) :
    (⟨n, d⟩ : BishopRat).toReal = (n : ℝ) / ((d : ℝ) + 1) := by
  simp only [toReal_def, den_mk, Int.cast_add, Int.cast_natCast, Int.cast_one]

@[simp] theorem toReal_zero : (0 : BishopRat).toReal = 0 := by
  simp only [toReal_def, num_zero, den_zero, Int.cast_zero, Int.cast_one, zero_div]

@[simp] theorem toReal_one : (1 : BishopRat).toReal = 1 := by
  simp only [toReal_def, num_one, den_one, Int.cast_one, div_one]

@[simp] theorem toReal_natCast (n : Nat) : (n : BishopRat).toReal = (n : ℝ) := by
  simp only [toReal_def, num_natCast, den_natCast, Int.cast_natCast, Int.cast_one, div_one]

@[simp] theorem toReal_intCast (z : Int) : (z : BishopRat).toReal = (z : ℝ) := by
  simp only [toReal_def, num_intCast, den_intCast, Int.cast_one, div_one]

@[simp] theorem toReal_neg (q : BishopRat) : (-q).toReal = -q.toReal := by
  simp only [toReal_def, num_neg, den_neg, Int.cast_neg, neg_div]

@[simp] theorem toReal_add (p q : BishopRat) : (p + q).toReal = p.toReal + q.toReal := by
  rw [toReal_def, toReal_def, toReal_def, num_add, den_add, Int.cast_add, Int.cast_mul,
    Int.cast_mul, Int.cast_mul, div_add_div _ _ (cast_den_ne_zero p) (cast_den_ne_zero q)]
  ring

@[simp] theorem toReal_sub (p q : BishopRat) : (p - q).toReal = p.toReal - q.toReal := by
  rw [sub_eq_add_neg, toReal_add, toReal_neg, _root_.sub_eq_add_neg]

@[simp] theorem toReal_mul (p q : BishopRat) : (p * q).toReal = p.toReal * q.toReal := by
  rw [toReal_def, toReal_def, toReal_def, num_mul, den_mul, Int.cast_mul, Int.cast_mul,
    div_mul_div_comm]

@[simp] theorem toReal_abs (q : BishopRat) : q.abs.toReal = |q.toReal| := by
  rw [toReal_def, toReal_def, num_abs, den_abs, abs_div, abs_of_pos (cast_den_pos q)]
  congr 1; rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]

@[simp] theorem toReal_pow (q : BishopRat) (n : Nat) : (q ^ n).toReal = q.toReal ^ n := by
  induction n with
  | zero => simp only [BishopRat.pow_zero, toReal_one, _root_.pow_zero]
  | succ k ih => rw [BishopRat.pow_succ, toReal_mul, ih, _root_.pow_succ]

@[simp] theorem toReal_halfPow (n : Nat) : (halfPow n).toReal = (1 / 2 : ℝ) ^ n := by
  rw [toReal_def, num_halfPow, den_halfPow]; push_cast; rw [one_div, ← inv_pow, one_div]

@[simp] theorem toReal_twoMulHalfPow (n : Nat) :
    (twoMulHalfPow n).toReal = 2 * (1 / 2 : ℝ) ^ n := by
  rw [toReal_def, num_twoMulHalfPow, den_twoMulHalfPow]; push_cast
  rw [div_eq_mul_inv, ← inv_pow, one_div]

/-- Positive reciprocal evaluation in `ℝ`: `(invOfPos q hq).toReal = q.toReal⁻¹`. -/
@[simp] theorem toReal_invOfPos (q : BishopRat) (hq : 0 < q) :
    (invOfPos q hq).toReal = q.toReal⁻¹ := by
  rw [toReal_def, toReal_def, num_invOfPos, den_invOfPos, inv_div]

/-- Cross-multiplication equivalence on `BishopRat` holds iff `toReal` values are equal in `ℝ`. -/
theorem equiv_iff_toReal_eq {p q : BishopRat} : (p ≈ᵣ q) ↔ p.toReal = q.toReal := by
  rw [equiv_iff, toReal_def, toReal_def, div_eq_div_iff (cast_den_ne_zero p) (cast_den_ne_zero q)]
  exact_mod_cast Iff.rfl

/-- Strict inequality on `BishopRat` holds iff `toReal` values satisfy `<` in `ℝ`. -/
theorem lt_iff_toReal_lt {p q : BishopRat} : p < q ↔ p.toReal < q.toReal := by
  rw [lt_iff, toReal_def, toReal_def, div_lt_div_iff₀ (cast_den_pos p) (cast_den_pos q)]
  exact_mod_cast Iff.rfl

/-- Weak inequality on `BishopRat` holds iff `toReal` values satisfy `≤` in `ℝ`. -/
theorem le_iff_toReal_le {p q : BishopRat} : p ≤ q ↔ p.toReal ≤ q.toReal := by
  rw [le_iff, toReal_def, toReal_def, div_le_div_iff₀ (cast_den_pos p) (cast_den_pos q)]
  exact_mod_cast Iff.rfl

end BishopRat

/-! ### Classical real evaluation `BishopReal.toReal` and dyadic convergence -/

private theorem tendsto_half_pow_atTop_zero :
    Filter.Tendsto (fun n : Nat ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem abs_seq_toReal_sub_seq_toReal_le_min (x : BishopReal) (m n : Nat) :
    |(x.seq m).toReal - (x.seq n).toReal| ≤ (1 / 2 : ℝ) ^ min m n := by
  have h := BishopRat.le_iff_toReal_le.mp (regular_min x m n)
  simpa only [BishopRat.toReal_abs, BishopRat.toReal_sub, BishopRat.toReal_halfPow] using h

private theorem abs_seq_toReal_sub_seq_toReal_le {x : BishopReal} {m n : Nat} (hmn : m ≤ n) :
    |(x.seq m).toReal - (x.seq n).toReal| ≤ (1 / 2 : ℝ) ^ m := by
  simpa only [Nat.min_eq_left hmn] using abs_seq_toReal_sub_seq_toReal_le_min x m n

/-- For every `x : BishopReal`, the sequence `n ↦ (x.seq n).toReal` is Cauchy in `ℝ`. -/
theorem cauchySeq_seq_toReal (x : BishopReal) : CauchySeq (fun n ↦ (x.seq n).toReal) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_half_pow_atTop_zero ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hmin : N ≤ min m n := Nat.le_min.mpr ⟨hm, hn⟩
  have hpow : (1 / 2 : ℝ) ^ min m n ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hmin
  have hlt : (1 / 2 : ℝ) ^ N < ε := by
    have hdist := hN N (Nat.le_refl N)
    rwa [Real.dist_eq, sub_zero, _root_.abs_of_nonneg (by positivity)] at hdist
  exact ((abs_seq_toReal_sub_seq_toReal_le_min x m n).trans hpow).trans_lt hlt

/-- Every `x : BishopReal` has a classical limit in `ℝ` of its rational approximations. -/
theorem exists_tendsto_seq_toReal (x : BishopReal) :
    ∃ r : ℝ, Filter.Tendsto (fun n ↦ (x.seq n).toReal) Filter.atTop (nhds r) :=
  cauchySeq_tendsto_of_complete (cauchySeq_seq_toReal x)

/-- Classical real evaluation of a Bishop real `x : BishopReal` as the limit in `ℝ` of
`n ↦ (x.seq n).toReal`. -/
noncomputable def toReal (x : BishopReal) : ℝ :=
  Classical.choose (exists_tendsto_seq_toReal x)

/-- Definitional expansion of `BishopReal.toReal`. -/
theorem toReal_def (x : BishopReal) :
    x.toReal = Classical.choose (exists_tendsto_seq_toReal x) := by rfl

/-- The rational approximation sequence `n ↦ (x.seq n).toReal` converges to `x.toReal` in `ℝ`. -/
theorem tendsto_seq_toReal (x : BishopReal) :
    Filter.Tendsto (fun n ↦ (x.seq n).toReal) Filter.atTop (nhds x.toReal) :=
  Classical.choose_spec (exists_tendsto_seq_toReal x)

/-- Uniqueness characterization of `x.toReal` from convergence of `n ↦ (x.seq n).toReal`. -/
theorem toReal_eq_of_tendsto {x : BishopReal} {r : ℝ}
    (h : Filter.Tendsto (fun n ↦ (x.seq n).toReal) Filter.atTop (nhds r)) : x.toReal = r :=
  tendsto_nhds_unique (tendsto_seq_toReal x) h

/-- Quantitative dyadic approximation bound in `ℝ`:
`|(x.seq n).toReal - x.toReal| ≤ (1 / 2 : ℝ) ^ n` for every `n : Nat`. -/
theorem abs_seq_toReal_sub_toReal_le (x : BishopReal) (n : Nat) :
    |(x.seq n).toReal - x.toReal| ≤ (1 / 2 : ℝ) ^ n := by
  have htend : Filter.Tendsto (fun m ↦ |(x.seq n).toReal - (x.seq m).toReal|) Filter.atTop
      (nhds |(x.seq n).toReal - x.toReal|) :=
    (tendsto_const_nhds.sub (tendsto_seq_toReal x)).abs
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
  exact abs_seq_toReal_sub_seq_toReal_le hm

/-! ### Algebraic preservation laws for `BishopReal.toReal` -/

@[simp] theorem toReal_ofRat (q : BishopRat) : (ofRat q).toReal = q.toReal :=
  toReal_eq_of_tendsto tendsto_const_nhds

@[simp] theorem toReal_zero : (0 : BishopReal).toReal = 0 := by
  rw [← ofRat_zero, toReal_ofRat, BishopRat.toReal_zero]

@[simp] theorem toReal_one : (1 : BishopReal).toReal = 1 := by
  rw [← ofRat_one, toReal_ofRat, BishopRat.toReal_one]

@[simp] theorem toReal_natCast (n : Nat) : (n : BishopReal).toReal = (n : ℝ) := by
  rw [← ofRat_natCast, toReal_ofRat, BishopRat.toReal_natCast]

@[simp] theorem toReal_intCast (z : Int) : (z : BishopReal).toReal = (z : ℝ) := by
  rw [← ofRat_intCast, toReal_ofRat, BishopRat.toReal_intCast]

@[simp] theorem toReal_shiftScale (x : BishopReal) (k : Nat) :
    (x.shiftScale k).toReal = x.toReal :=
  toReal_eq_of_tendsto ((Filter.tendsto_add_atTop_iff_nat k).mpr (tendsto_seq_toReal x))

@[simp] theorem toReal_neg (x : BishopReal) : (-x).toReal = -x.toReal :=
  toReal_eq_of_tendsto (by simpa only [seq_neg, BishopRat.toReal_neg] using
    (tendsto_seq_toReal x).neg)

@[simp] theorem toReal_add (x y : BishopReal) : (x + y).toReal = x.toReal + y.toReal := by
  refine toReal_eq_of_tendsto ?_
  have hx := (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_seq_toReal x)
  have hy := (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_seq_toReal y)
  simpa only [seq_add, BishopRat.toReal_add] using hx.add hy

@[simp] theorem toReal_sub (x y : BishopReal) : (x - y).toReal = x.toReal - y.toReal := by
  rw [sub_eq_add_neg, toReal_add, toReal_neg, _root_.sub_eq_add_neg]

@[simp] theorem toReal_mul (x y : BishopReal) : (x * y).toReal = x.toReal * y.toReal := by
  refine toReal_eq_of_tendsto ?_
  let k := mulShift x y
  have hx := (Filter.tendsto_add_atTop_iff_nat k).mpr (tendsto_seq_toReal x)
  have hy := (Filter.tendsto_add_atTop_iff_nat k).mpr (tendsto_seq_toReal y)
  simpa only [seq_mul, BishopRat.toReal_mul] using hx.mul hy

@[simp] theorem toReal_abs (x : BishopReal) : x.abs.toReal = |x.toReal| :=
  toReal_eq_of_tendsto (by simpa only [seq_abs, BishopRat.toReal_abs] using
    (tendsto_seq_toReal x).abs)

@[simp] theorem toReal_pow (x : BishopReal) (n : Nat) : (x ^ n).toReal = x.toReal ^ n := by
  induction n with
  | zero => simp only [pow_zero, toReal_one, _root_.pow_zero]
  | succ k ih => rw [pow_succ, toReal_mul, ih, _root_.pow_succ]

@[simp] theorem toReal_half : half.toReal = 1 / 2 := by
  rw [half_def, toReal_ofRat, BishopRat.toReal_halfPow, _root_.pow_one]

/-! ### Exact reflection of equivalence, order, apartness, and convergence -/

/-- Constructive equivalence `x ≈ y` holds iff `x.toReal = y.toReal` in `ℝ`. -/
theorem equiv_iff_toReal_eq {x y : BishopReal} : (x ≈ y) ↔ x.toReal = y.toReal := by
  constructor
  · intro h
    have hbd : ∀ n : Nat, |(x.seq n).toReal - (y.seq n).toReal| ≤ 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      have hn := BishopRat.le_iff_toReal_le.mp (h n)
      simpa only [BishopRat.toReal_abs, BishopRat.toReal_sub,
        BishopRat.toReal_twoMulHalfPow] using hn
    have hlim1 : Filter.Tendsto (fun n ↦ |(x.seq n).toReal - (y.seq n).toReal|) Filter.atTop
        (nhds |x.toReal - y.toReal|) :=
      ((tendsto_seq_toReal x).sub (tendsto_seq_toReal y)).abs
    have hlim2 : Filter.Tendsto (fun n : Nat ↦ 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_half_pow_atTop_zero
    have hle : |x.toReal - y.toReal| ≤ 0 :=
      le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall hbd)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · intro h n
    apply BishopRat.le_iff_toReal_le.mpr
    rw [BishopRat.toReal_abs, BishopRat.toReal_sub, BishopRat.toReal_twoMulHalfPow]
    have hx := abs_seq_toReal_sub_toReal_le x n
    have hy := abs_seq_toReal_sub_toReal_le y n
    have htri : |(x.seq n).toReal - (y.seq n).toReal| ≤
        |(x.seq n).toReal - x.toReal| + |(y.seq n).toReal - y.toReal| := by
      rw [show (x.seq n).toReal - (y.seq n).toReal =
        ((x.seq n).toReal - x.toReal) - ((y.seq n).toReal - y.toReal) by linarith]
      exact abs_sub _ _
    linarith

/-- Affirmative strict order `x < y` holds iff `x.toReal < y.toReal` in `ℝ`. -/
theorem lt_iff_toReal_lt {x y : BishopReal} : x < y ↔ x.toReal < y.toReal := by
  constructor
  · rintro ⟨n, hn⟩
    have hn' : 2 * (1 / 2 : ℝ) ^ n < (y.seq n).toReal - (x.seq n).toReal := by
      simpa only [BishopRat.toReal_twoMulHalfPow, BishopRat.toReal_sub] using
        BishopRat.lt_iff_toReal_lt.mp hn
    have hx := abs_le.mp (abs_seq_toReal_sub_toReal_le x n)
    have hy := abs_le.mp (abs_seq_toReal_sub_toReal_le y n)
    linarith
  · intro hlt
    have hlim : Filter.Tendsto
        (fun n : Nat ↦ ((y.seq n).toReal - (x.seq n).toReal) - 2 * (1 / 2 : ℝ) ^ n)
        Filter.atTop (nhds (y.toReal - x.toReal)) := by
      have h2 : Filter.Tendsto (fun n : Nat ↦ 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_half_pow_atTop_zero
      simpa only [sub_zero] using ((tendsto_seq_toReal y).sub (tendsto_seq_toReal x)).sub h2
    have hhalf : (0 : ℝ) < (y.toReal - x.toReal) / 2 := by linarith
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlim ((y.toReal - x.toReal) / 2) hhalf
    have hdist := hn n (Nat.le_refl n)
    rw [Real.dist_eq] at hdist
    have habs := abs_lt.mp hdist
    refine ⟨n, BishopRat.lt_iff_toReal_lt.mpr ?_⟩
    rw [BishopRat.toReal_twoMulHalfPow, BishopRat.toReal_sub]
    linarith

/-- Constructive weak order `x ≤ y` holds iff `x.toReal ≤ y.toReal` in `ℝ`. -/
theorem le_iff_toReal_le {x y : BishopReal} : x ≤ y ↔ x.toReal ≤ y.toReal := by
  rw [le_iff, lt_iff_toReal_lt, not_lt]

/-- Constructive apartness `Apart x y` holds iff `x.toReal ≠ y.toReal` in `ℝ`. -/
theorem apart_iff_toReal_ne {x y : BishopReal} : Apart x y ↔ x.toReal ≠ y.toReal := by
  rw [apart_iff, lt_iff_toReal_lt, lt_iff_toReal_lt, ne_iff_lt_or_gt]

/-- Positive reciprocal evaluation in `ℝ`: `(invOfPos x hx).toReal = x.toReal⁻¹`. -/
@[simp] theorem toReal_invOfPos (x : BishopReal) (hx : 0 < x) :
    (invOfPos x hx).toReal = x.toReal⁻¹ := by
  have hmul : (invOfPos x hx).toReal * x.toReal = 1 := by
    have heq := equiv_iff_toReal_eq.mp (invOfPos_mul_equiv x hx)
    simpa only [toReal_mul, toReal_one] using heq
  exact eq_inv_of_mul_eq_one_left hmul

/-- Zero-apart reciprocal evaluation in `ℝ`: `(invOfApart x hx).toReal = x.toReal⁻¹`. -/
@[simp] theorem toReal_invOfApart (x : BishopReal) (hx : Apart x 0) :
    (invOfApart x hx).toReal = x.toReal⁻¹ := by
  have hmul : (invOfApart x hx).toReal * x.toReal = 1 := by
    have heq := equiv_iff_toReal_eq.mp (invOfApart_mul_equiv x hx)
    simpa only [toReal_mul, toReal_one] using heq
  exact eq_inv_of_mul_eq_one_left hmul

/-- Constructive sequence convergence `ConvergesTo x L` holds iff `(x n).toReal → L.toReal`
in `ℝ`. -/
theorem convergesTo_iff_tendsto_toReal {x : Nat → BishopReal} {L : BishopReal} :
    ConvergesTo x L ↔ Filter.Tendsto (fun n ↦ (x n).toReal) Filter.atTop (nhds L.toReal) := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp tendsto_half_pow_atTop_zero ε hε
    have hk_lt : (1 / 2 : ℝ) ^ k < ε := by
      have hdist := hk k (Nat.le_refl k)
      rwa [Real.dist_eq, sub_zero, _root_.abs_of_nonneg (by positivity)] at hdist
    have hpos : (0 : BishopReal) < ofRat (BishopRat.halfPow k) :=
      (ofRat_lt_ofRat_iff 0 _).mpr (BishopRat.halfPow_pos k)
    obtain ⟨N, hN⟩ := h (ofRat (BishopRat.halfPow k)) hpos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := lt_iff_toReal_lt.mp (hN n hn)
    rw [toReal_abs, toReal_sub, toReal_ofRat, BishopRat.toReal_halfPow] at hn'
    rw [Real.dist_eq]
    exact hn'.trans hk_lt
  · intro h ε hε
    have hε' : 0 < ε.toReal := by simpa only [toReal_zero] using lt_iff_toReal_lt.mp hε
    obtain ⟨N, hN⟩ := h ε.toReal hε'
    refine ⟨N, fun n hn ↦ lt_iff_toReal_lt.mpr ?_⟩
    rw [toReal_abs, toReal_sub, ← Real.dist_eq]
    exact hN n hn

/-! ### Dyadic floor section `BishopReal.ofReal` and quotient isomorphism -/

private theorem ofReal_seq_toReal_eq (r : ℝ) (n : Nat) :
    (⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ : BishopRat).toReal =
      (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) := by
  rw [BishopRat.toReal_mk]
  congr 1
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hnat : ((2 ^ (n + 1) - 1 : Nat) : ℝ) + 1 = ((2 ^ (n + 1) : Nat) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel h1
  rw [hnat, Nat.cast_pow, Nat.cast_ofNat]

private theorem abs_ofReal_seq_sub_le (r : ℝ) (n : Nat) :
    |(⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ : BishopRat).toReal - r| ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
  rw [ofReal_seq_toReal_eq]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hpow_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := ne_of_gt hpow_pos
  have hfl_le : (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) ≤ r * (2 : ℝ) ^ (n + 1) :=
    Int.floor_le (r * (2 : ℝ) ^ (n + 1))
  have hlt_fl : r * (2 : ℝ) ^ (n + 1) < (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one (r * (2 : ℝ) ^ (n + 1))
  have hdiv_le : (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) ≤ r := by
    exact (div_le_iff₀ hpow_pos).mpr hfl_le
  have hle_div : r - (1 / 2 : ℝ) ^ (n + 1) ≤
      (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) := by
    have hinv : (1 / 2 : ℝ) ^ (n + 1) = 1 / (2 : ℝ) ^ (n + 1) := by rw [one_div_pow]
    rw [hinv, le_div_iff₀ hpow_pos, sub_mul, div_mul_cancel₀ 1 hpow_ne]
    linarith
  rw [abs_le]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  constructor <;> linarith

/-- Canonical section `ℝ → BishopReal` sending `r : ℝ` to the regular dyadic floor sequence
`n ↦ ⟨⌊r · 2^{n+1}⌋, 2^{n+1} - 1⟩`. -/
noncomputable def ofReal (r : ℝ) : BishopReal where
  seq := fun n ↦ ⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩
  regular := fun m n hmn ↦ by
    apply BishopRat.le_iff_toReal_le.mpr
    rw [BishopRat.toReal_abs, BishopRat.toReal_sub, BishopRat.toReal_halfPow]
    have hm := abs_ofReal_seq_sub_le r m
    have hn := abs_ofReal_seq_sub_le r n
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hmn 1)
    have htri : |((⟨⌊r * (2 : ℝ) ^ (m + 1)⌋, 2 ^ (m + 1) - 1⟩ : BishopRat).toReal) -
        ((⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ : BishopRat).toReal)| ≤
        |((⟨⌊r * (2 : ℝ) ^ (m + 1)⌋, 2 ^ (m + 1) - 1⟩ : BishopRat).toReal) - r| +
          |((⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ : BishopRat).toReal) - r| := by
      have hid : ((⟨⌊r * (2 : ℝ) ^ (m + 1)⌋, 2 ^ (m + 1) - 1⟩ : BishopRat).toReal) -
          ((⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ : BishopRat).toReal) =
          (((⟨⌊r * (2 : ℝ) ^ (m + 1)⌋, 2 ^ (m + 1) - 1⟩ : BishopRat).toReal) - r) -
            (((⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ : BishopRat).toReal) - r) := by ring
      rw [hid]
      exact abs_sub _ _
    have hdouble : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
      rw [_root_.pow_succ]
      ring
    linarith

/-- Explicit formula for the `n`-th term of `ofReal r`. -/
theorem seq_ofReal (r : ℝ) (n : Nat) :
    (ofReal r).seq n = ⟨⌊r * (2 : ℝ) ^ (n + 1)⌋, 2 ^ (n + 1) - 1⟩ := by rfl

/-- Approximation error bound `|((ofReal r).seq n).toReal - r| ≤ (1 / 2 : ℝ) ^ (n + 1)`. -/
theorem abs_seq_ofReal_toReal_sub_le (r : ℝ) (n : Nat) :
    |((ofReal r).seq n).toReal - r| ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  abs_ofReal_seq_sub_le r n

/-- Right-inverse identity: `(ofReal r).toReal = r` for every `r : ℝ`. -/
@[simp] theorem toReal_ofReal (r : ℝ) : (ofReal r).toReal = r := by
  refine toReal_eq_of_tendsto (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_half_pow_atTop_zero ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_trans hn (Nat.le_succ n))
  have h2 : (1 / 2 : ℝ) ^ N < ε := by
    have hdist := hN N (Nat.le_refl N)
    rwa [Real.dist_eq, sub_zero, _root_.abs_of_nonneg (by positivity)] at hdist
  exact ((abs_seq_ofReal_toReal_sub_le r n).trans h1).trans_lt h2

/-- Left-inverse identity modulo `≈`: `ofReal x.toReal ≈ x` for every `x : BishopReal`. -/
theorem ofReal_toReal_equiv (x : BishopReal) : ofReal x.toReal ≈ x := by
  rw [equiv_iff_toReal_eq, toReal_ofReal]

@[simp] theorem ofReal_equiv_ofReal_iff {r s : ℝ} : (ofReal r ≈ ofReal s) ↔ r = s := by
  rw [equiv_iff_toReal_eq, toReal_ofReal, toReal_ofReal]

@[simp] theorem ofReal_le_ofReal_iff {r s : ℝ} : ofReal r ≤ ofReal s ↔ r ≤ s := by
  rw [le_iff_toReal_le, toReal_ofReal, toReal_ofReal]

@[simp] theorem ofReal_lt_ofReal_iff {r s : ℝ} : ofReal r < ofReal s ↔ r < s := by
  rw [lt_iff_toReal_lt, toReal_ofReal, toReal_ofReal]

/-- Constructive addition lifted to the setoid quotient `Quotient instSetoidBishopReal`. -/
instance instAddQuotientBishopReal : Add (Quotient instSetoidBishopReal) where
  add := Quotient.map₂ (· + ·) fun _ _ hx _ _ hy ↦ add_equiv_congr hx hy

/-- Constructive multiplication lifted to the setoid quotient `Quotient instSetoidBishopReal`. -/
instance instMulQuotientBishopReal : Mul (Quotient instSetoidBishopReal) where
  mul := Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ mul_equiv_congr hx hy

/-- Constructive weak order lifted to `Quotient instSetoidBishopReal`. -/
instance instLEQuotientBishopReal : LE (Quotient instSetoidBishopReal) where
  le := Quotient.lift₂ (· ≤ ·) fun _ _ _ _ hx hy ↦ propext (le_equiv_congr hx hy)

/-- Constructive strict order lifted to `Quotient instSetoidBishopReal`. -/
instance instLTQuotientBishopReal : LT (Quotient instSetoidBishopReal) where
  lt := Quotient.lift₂ (· < ·) fun _ _ _ _ hx hy ↦ propext (lt_equiv_congr hx hy)

/-- Canonical bijection between the constructive real quotient `Quotient instSetoidBishopReal`
and Mathlib's classical real numbers `ℝ`. -/
noncomputable def quotEquivReal : Quotient instSetoidBishopReal ≃ ℝ where
  toFun := Quotient.lift toReal fun _ _ h ↦ equiv_iff_toReal_eq.mp h
  invFun := fun r ↦ Quotient.mk instSetoidBishopReal (ofReal r)
  left_inv := Quotient.ind fun x ↦ Quotient.sound (ofReal_toReal_equiv x)
  right_inv := toReal_ofReal

@[simp] theorem quotEquivReal_mk (x : BishopReal) :
    quotEquivReal (Quotient.mk instSetoidBishopReal x) = x.toReal := by rfl

@[simp] theorem quotEquivReal_symm_apply (r : ℝ) :
    quotEquivReal.symm r = Quotient.mk instSetoidBishopReal (ofReal r) := by rfl

/-- `quotEquivReal` preserves addition on `Quotient instSetoidBishopReal`. -/
theorem quotEquivReal_add (u v : Quotient instSetoidBishopReal) :
    quotEquivReal (u + v) = quotEquivReal u + quotEquivReal v :=
  Quotient.inductionOn₂ u v fun x y ↦ toReal_add x y

/-- `quotEquivReal` preserves multiplication on `Quotient instSetoidBishopReal`. -/
theorem quotEquivReal_mul (u v : Quotient instSetoidBishopReal) :
    quotEquivReal (u * v) = quotEquivReal u * quotEquivReal v :=
  Quotient.inductionOn₂ u v fun x y ↦ toReal_mul x y

/-- `quotEquivReal` preserves and reflects `≤` on `Quotient instSetoidBishopReal`. -/
theorem quotEquivReal_le_iff {u v : Quotient instSetoidBishopReal} :
    u ≤ v ↔ quotEquivReal u ≤ quotEquivReal v :=
  Quotient.inductionOn₂ u v fun _ _ ↦ le_iff_toReal_le

/-- `quotEquivReal` preserves and reflects `<` on `Quotient instSetoidBishopReal`. -/
theorem quotEquivReal_lt_iff {u v : Quotient instSetoidBishopReal} :
    u < v ↔ quotEquivReal u < quotEquivReal v :=
  Quotient.inductionOn₂ u v fun _ _ ↦ lt_iff_toReal_lt

/-! ### Classical omniscience principles and Bolzano–Weierstrass proof of Anti-Specker -/

/-- The Limited Principle of Omniscience (`LPO`) holds classically under standard Lean axioms. -/
theorem classical_limitedPrincipleOfOmniscience : LimitedPrincipleOfOmniscience := by
  rw [limitedPrincipleOfOmniscience_iff]
  intro a
  rcases Classical.em (∃ n : Nat, a n = true) with h | h
  · exact Or.inr h
  · refine Or.inl fun n ↦ ?_
    cases hn : a n
    · rfl
    · exact False.elim (h ⟨n, hn⟩)

/-- Markov's Principle (`MP`) holds classically under standard Lean axioms. -/
theorem classical_markovPrinciple : MarkovPrinciple :=
  classical_limitedPrincipleOfOmniscience.markovPrinciple

/-- The Anti-Specker Property (`AS_[0,1]`) holds classically on `BishopReal`, proved via
Bolzano–Weierstrass sequential compactness of `Set.Icc (0 : ℝ) 1` in `ℝ`. -/
theorem classical_antiSpeckerProperty : AntiSpeckerProperty := by
  rw [antiSpeckerProperty_iff]
  intro x hx
  by_contra hnot
  have hex : ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ ∃ y : BishopReal,
      0 ≤ y ∧ y ≤ 1 ∧ |(x n).toReal - y.toReal| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hpos : (0 : BishopReal) < ofRat (BishopRat.halfPow (k + 1)) :=
      (ofRat_lt_ofRat_iff 0 _).mpr (BishopRat.halfPow_pos (k + 1))
    have hfail : ¬ (∀ n ≥ k, ∀ y : BishopReal, 0 ≤ y → y ≤ 1 →
        ofRat (BishopRat.halfPow (k + 1)) < (x n - y).abs) :=
      fun hall ↦ hnot (uniformlyEventuallyBoundedAwayIcc_iff.mpr
        ⟨ofRat (BishopRat.halfPow (k + 1)), hpos, k, hall⟩)
    push Not at hfail
    obtain ⟨n, hkn, y, hy0, hy1, hle⟩ := hfail
    refine ⟨n, hkn, y, hy0, hy1, ?_⟩
    have hle' : ¬ ((1 / 2 : ℝ) ^ (k + 1) < |(x n).toReal - y.toReal|) := by
      intro hlt
      apply hle
      apply lt_iff_toReal_lt.mpr
      simpa only [toReal_ofRat, BishopRat.toReal_halfPow, toReal_abs, toReal_sub] using hlt
    exact not_lt.mp hle'
  choose idx hidx hsub using hex
  choose ySeq hy0 hy1 hdist using hsub
  have hy_mem : ∀ k : Nat, (ySeq k).toReal ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by simpa only [toReal_zero] using le_iff_toReal_le.mp (hy0 k),
     by simpa only [toReal_one] using le_iff_toReal_le.mp (hy1 k)⟩
  obtain ⟨r, ⟨hr0, hr1⟩, φ, hφ, hy_lim⟩ := isCompact_Icc.tendsto_subseq hy_mem
  have hx_diff_zero : Filter.Tendsto (fun j : Nat ↦ |(x (idx (φ j))).toReal - r|)
      Filter.atTop (nhds 0) := by
    have hmaj : Filter.Tendsto
        (fun j : Nat ↦ (1 / 2 : ℝ) ^ j + |(ySeq (φ j)).toReal - r|)
        Filter.atTop (nhds 0) := by
      have hy_zero : Filter.Tendsto (fun j : Nat ↦ |(ySeq (φ j)).toReal - r|)
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_apply, sub_self, _root_.abs_zero] using
          (hy_lim.sub (tendsto_const_nhds (x := r))).abs
      simpa only [add_zero] using tendsto_half_pow_atTop_zero.add hy_zero
    refine squeeze_zero (fun _ ↦ _root_.abs_nonneg _) (fun j ↦ ?_) hmaj
    have htri : |(x (idx (φ j))).toReal - r| ≤
        |(x (idx (φ j))).toReal - (ySeq (φ j)).toReal| + |(ySeq (φ j)).toReal - r| := by
      have hid : (x (idx (φ j))).toReal - r =
          ((x (idx (φ j))).toReal - (ySeq (φ j)).toReal) + ((ySeq (φ j)).toReal - r) := by ring
      rw [hid]
      exact _root_.abs_add_le _ _
    have hpow : (1 / 2 : ℝ) ^ (φ j + 1) ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.le_trans (hφ.id_le j) (Nat.le_succ (φ j)))
    linarith [hdist (φ j)]
  let y₀ : BishopReal := ofReal r
  have hy₀0 : 0 ≤ y₀ := by
    rw [le_iff_toReal_le, toReal_zero, toReal_ofReal]
    exact hr0
  have hy₀1 : y₀ ≤ 1 := by
    rw [le_iff_toReal_le, toReal_ofReal, toReal_one]
    exact hr1
  obtain ⟨δ, hδ, M, hM⟩ := eventuallyBoundedAway_iff.mp (hx y₀ hy₀0 hy₀1)
  have hδ_pos : (0 : ℝ) < δ.toReal := by
    simpa only [toReal_zero] using lt_iff_toReal_lt.mp hδ
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hx_diff_zero δ.toReal hδ_pos
  let j := max M J
  have hj_lt : |(x (idx (φ j))).toReal - r| < δ.toReal := by
    have h := hJ j (Nat.le_max_right M J)
    rwa [Real.dist_eq, sub_zero, _root_.abs_of_nonneg (_root_.abs_nonneg _)] at h
  have hm_ge : M ≤ idx (φ j) :=
    Nat.le_trans (Nat.le_max_left M J) (Nat.le_trans (hφ.id_le j) (hidx (φ j)))
  have hj_gt : δ.toReal < |(x (idx (φ j))).toReal - r| := by
    have h := lt_iff_toReal_lt.mp (hM (idx (φ j)) hm_ge)
    simpa only [y₀, toReal_abs, toReal_sub, toReal_ofReal] using h
  exact _root_.lt_irrefl δ.toReal (hj_gt.trans hj_lt)

/-- Constructively, `AntiSpeckerProperty` refutes the existence of any Specker sequence in
`[0, 1]`. -/
theorem AntiSpeckerProperty.not_isSpeckerSeq (hAS : AntiSpeckerProperty)
    (s : Nat → BishopReal) : ¬ IsSpeckerSeq s := by
  intro hs
  obtain ⟨hbnd, haway⟩ := isSpeckerSeq_iff.mp hs
  obtain ⟨ε, hε, N, hN⟩ := uniformlyEventuallyBoundedAwayIcc_iff.mp
    (antiSpeckerProperty_iff.mp hAS s haway)
  have hlt : ε < (s N - s N).abs := hN N (Nat.le_refl N) (s N) (hbnd N).1 (hbnd N).2
  have hz : (s N - s N).abs ≈ 0 :=
    equiv_trans (abs_equiv_congr (sub_self_equiv (s N))) abs_zero_equiv
  exact lt_irrefl (0 : BishopReal)
    (lt_trans hε ((lt_equiv_congr (equiv_refl ε) hz).mp hlt))

/-- Classically, no sequence `s : Nat → BishopReal` is a Specker sequence in `[0, 1]`. -/
theorem not_isSpeckerSeq_classical (s : Nat → BishopReal) : ¬ IsSpeckerSeq s :=
  classical_antiSpeckerProperty.not_isSpeckerSeq s

end PaperLib.BishopReal

end
