module

public import PaperLib.AlgebraicGeometry.IntersectionTheory.ChernSegre
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Smooth Projective Hypersurface Euler Characteristics and Circle-Bundle Abelianizations

This module develops (under standard Lean axioms) characteristic-class arithmetic for smooth
projective hypersurfaces
and the group-theoretic classification of oriented circle-bundle first homology groups,
corresponding:

1. **Hypersurface tangent Chern series and Euler characteristic**
   (`\label{def:it-hypersurface-euler}`, `\label{thm:it-hypersurface-euler-closed-form}`):
   the formal tangent Chern power series
   $c(TH) = (1 + X)^{n+1} (1 + d X)^{-1} \in \mathbb{Z}\llbracket X \rrbracket$
   (`hypersurfaceTangentChernSeries`), the degree-$d$ hypersurface topological Euler characteristic
   $\chi(H) = d \cdot [X^{n-1}] c(TH)$ (`hypersurfaceEulerChar`), the cleared-denominator integral
   identity $d \cdot \chi(H) = (n + 1) d + (1 - d)^{n+1} - 1$ (`mul_hypersurfaceEulerChar_eq`),
   and the rational closed form $\chi(H) = n + 1 + ((1 - d)^{n+1} - 1) / d$
   (`hypersurfaceEulerChar_cast_rat`).
2. **Sign trichotomy, nonvanishing in dimension at least three, and plane-curve genus-degree
   sharpness** (`\label{thm:it-hypersurface-euler-sign}`):
   positivity in odd ambient dimension (`hypersurfaceEulerChar_pos_of_odd`), exact evaluation
   $\chi(H) = n$ for even $n \ge 2$ and $d \in \{1, 2\}$
   (`hypersurfaceEulerChar_eq_of_even_one_two`), exponential domination
   $(n + 1) d - 1 < (d - 1)^{n+1}$ for $n \ge 4$ and $d \ge 3$
   (`pow_sub_one_gt_of_four_le_of_three_le`), negativity for even $n \ge 4$ and $d \ge 3$
   (`hypersurfaceEulerChar_neg_of_even_four_le`), unconditional nonvanishing $\chi(H) \ne 0$ for
   all $n \ge 3$ and $d \ge 1$ (`hypersurfaceEulerChar_ne_zero`), the smooth plane-curve genus
   `planeCurveGenus` with $2 g - 2 = d(d - 3)$ and $\chi(H) = 2 - 2 g = 3 d - d^2$, and the sharp
   plane-cubic vanishing counterexample $\chi(H) = 0$ at $n = 2, d = 3$
   (`hypersurfaceEulerChar_two_three`).
3. **Oriented circle-bundle $H_1$ abelianization, rank/torsion recovery, and surface adjunction**
   (`\label{def:it-circle-bundle-h1}`, `\label{thm:it-circle-bundle-h1-classification}`,
   `\label{prop:it-surface-adjunction-euler}`):
   the canonical abelianized presentation `CircleBundleH1 g e` as the quotient of
   $\mathbb{Z}^{2g} \times \mathbb{Z}$ by $\mathbb{Z}(0, e)$, explicit structural additive
   equivalences for $e = 0$ (`circleBundleH1EquivZero`) and $e \ne 0$
   (`circleBundleH1EquivNeZero`), rational tensor-product rank
   (`finrank_tensor_rat_circleBundleH1_zero`, `finrank_tensor_rat_circleBundleH1_ne_zero`),
   torsion subgroup cardinality (`card_torsion_circleBundleH1_ne_zero`), complete classification
   and Euler-number recovery (`circleBundleH1_equiv_iff`, `circleBundleH1_equiv_recover`), and
   the surface adjunction and Euler-additivity consequences (`surface_adjunction_coeff_eq`,
   `surface_b2_eq_one_of_euler_additivity`).
4. **Non-vacuity and separation witnesses**: `[Nontrivial]` plane-cubic witness
   `circleBundleH1_cubic_witness` ($d = 3, g = 1, e = 9$) and non-isomorphism separation witnesses
   `not_nonempty_circleBundleH1_equiv_zero_nine` and `not_nonempty_circleBundleH1_equiv_four_nine`.

## Main declarations

* `AlgebraicGeometry.hypersurfaceTangentChernSeries`,
  `AlgebraicGeometry.coeff_hypersurfaceTangentChernSeries`,
  `AlgebraicGeometry.hypersurfaceEulerChar`,
  `AlgebraicGeometry.mul_hypersurfaceEulerChar_eq`,
  `AlgebraicGeometry.hypersurfaceEulerChar_cast_rat`
* `AlgebraicGeometry.hypersurfaceEulerChar_pos_of_odd`,
  `AlgebraicGeometry.hypersurfaceEulerChar_eq_of_even_one_two`,
  `AlgebraicGeometry.pow_sub_one_gt_of_four_le_of_three_le`,
  `AlgebraicGeometry.hypersurfaceEulerChar_neg_of_even_four_le`,
  `AlgebraicGeometry.hypersurfaceEulerChar_ne_zero`
* `AlgebraicGeometry.planeCurveGenus`, `AlgebraicGeometry.two_mul_planeCurveGenus_sub_two`,
  `AlgebraicGeometry.hypersurfaceEulerChar_two_eq_three_mul_sub_sq`,
  `AlgebraicGeometry.hypersurfaceEulerChar_two_eq`,
  `AlgebraicGeometry.hypersurfaceEulerChar_two_three`,
  `AlgebraicGeometry.hypersurfaceEulerChar_one_eq`,
  `AlgebraicGeometry.hypersurfaceEulerChar_three_two`
* `AlgebraicGeometry.CircleBundleH1`, `AlgebraicGeometry.circleBundleH1EquivZero`,
  `AlgebraicGeometry.circleBundleH1EquivNeZero`,
  `AlgebraicGeometry.finrank_tensor_rat_circleBundleH1_zero`,
  `AlgebraicGeometry.finrank_tensor_rat_circleBundleH1_ne_zero`,
  `AlgebraicGeometry.card_torsion_circleBundleH1_ne_zero`,
  `AlgebraicGeometry.circleBundleH1_equiv_iff`,
  `AlgebraicGeometry.circleBundleH1_equiv_recover`,
  `AlgebraicGeometry.surface_adjunction_coeff_eq`,
  `AlgebraicGeometry.surface_b2_eq_one_of_euler_additivity`
* `AlgebraicGeometry.circleBundleH1_cubic_witness`,
  `AlgebraicGeometry.not_nonempty_circleBundleH1_equiv_zero_nine`,
  `AlgebraicGeometry.not_nonempty_circleBundleH1_equiv_four_nine`
-/

@[expose] public section

namespace AlgebraicGeometry

open scoped TensorProduct

/-! ### 1. Hypersurface Tangent Chern Series and Euler Characteristic -/

section HypersurfaceEuler

/-- The formal tangent total Chern series
$c(TH) = (1 + X)^{n+1} (1 + d X)^{-1} \in \mathbb{Z}\llbracket X \rrbracket$ of a smooth
degree-$d$ hypersurface $H \subset \mathbb{P}^n$. -/
noncomputable def hypersurfaceTangentChernSeries (n d : ℕ) : PowerSeries ℤ :=
  binomialSeries (1 : ℤ) (n + 1) * binomialSeries (d : ℤ) (-1)

/-- Definitional unfolding of `hypersurfaceTangentChernSeries`. -/
lemma hypersurfaceTangentChernSeries_def (n d : ℕ) :
    hypersurfaceTangentChernSeries n d =
      binomialSeries (1 : ℤ) (n + 1) * binomialSeries (d : ℤ) (-1) := rfl

/-- Explicit coefficient formula for `hypersurfaceTangentChernSeries n d`. -/
@[simp, grind =] lemma coeff_hypersurfaceTangentChernSeries (n d k : ℕ) :
    (hypersurfaceTangentChernSeries n d).coeff k =
      ∑ j ∈ Finset.range (k + 1), ((n + 1).choose j : ℤ) * (-(d : ℤ)) ^ (k - j) := by
  rw [hypersurfaceTangentChernSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      (binomialSeries (1 : ℤ) (n + 1)).coeff a * (binomialSeries (d : ℤ) (-1)).coeff b)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_binomialSeries, one_pow, zsmul_eq_mul, mul_one, ← Nat.cast_add_one,
    Ring.choose_natCast, Int.cast_id, binomialSeries_neg_one, PowerSeries.coeff_mk]

/-- The topological Euler characteristic $\chi(H) = d \cdot [X^{n-1}] c(TH)$ of a smooth
degree-$d$ hypersurface $H \subset \mathbb{P}^n$. -/
noncomputable def hypersurfaceEulerChar (n d : ℕ) : ℤ :=
  (d : ℤ) * (hypersurfaceTangentChernSeries n d).coeff (n - 1)

/-- Definitional unfolding of `hypersurfaceEulerChar`. -/
lemma hypersurfaceEulerChar_def (n d : ℕ) :
    hypersurfaceEulerChar n d =
      (d : ℤ) * (hypersurfaceTangentChernSeries n d).coeff (n - 1) := rfl

/-- Exact cleared-denominator integral closed form for the topological Euler characteristic of a
smooth degree-$d$ hypersurface in $\mathbb{P}^n$ for every $n \ge 1$. -/
theorem mul_hypersurfaceEulerChar_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (d : ℤ) * hypersurfaceEulerChar n d =
      (n + 1 : ℤ) * d + (1 - (d : ℤ)) ^ (n + 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbin : (1 - (d : ℤ)) ^ (m + 2) =
      ∑ j ∈ Finset.range (m + 3), ((m + 2).choose j : ℤ) * (-(d : ℤ)) ^ (m + 2 - j) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, one_mul, mul_comm]
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hbin
  have htop : ((m + 2).choose (m + 2) : ℤ) * (-(d : ℤ)) ^ (m + 2 - (m + 2)) = 1 := by
    simp
  have hsub : ((m + 2).choose (m + 1) : ℤ) * (-(d : ℤ)) ^ (m + 2 - (m + 1)) =
      -((m + 2 : ℤ) * d) := by
    rw [Nat.choose_succ_self_right, show m + 2 - (m + 1) = 1 by omega, pow_one]
    push_cast
    ring
  have hlow : ∑ j ∈ Finset.range (m + 1),
        ((m + 2).choose j : ℤ) * (-(d : ℤ)) ^ (m + 2 - j) =
      (d : ℤ) * hypersurfaceEulerChar (m + 1) d := by
    rw [hypersurfaceEulerChar_def, show m + 1 - 1 = m by omega,
      coeff_hypersurfaceTangentChernSeries, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + 2 - j = (m - j) + 2 := by omega
    rw [hexp, pow_add]
    ring
  rw [htop, hsub, hlow] at hbin
  push_cast
  linarith

/-- Rational closed form for the topological Euler characteristic of a smooth degree-$d$
hypersurface in $\mathbb{P}^n$ ($n \ge 1$, $d \ge 1$). -/
theorem hypersurfaceEulerChar_cast_rat {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (hypersurfaceEulerChar n d : ℚ) =
      (n + 1 : ℚ) + ((1 - (d : ℚ)) ^ (n + 1) - 1) / (d : ℚ) := by
  have hmul : ((d : ℤ) * hypersurfaceEulerChar n d : ℚ) =
      (((n + 1 : ℤ) * d + (1 - (d : ℤ)) ^ (n + 1) - 1 : ℤ) : ℚ) := by
    exact_mod_cast mul_hypersurfaceEulerChar_eq hn d
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hmul
  field_simp [hd0]
  linarith

/-- Every smooth hypersurface of positive degree in an odd-dimensional projective space has
strictly positive topological Euler characteristic. -/
theorem hypersurfaceEulerChar_pos_of_odd {n d : ℕ} (hn : Odd n) (hd : 1 ≤ d) :
    0 < hypersurfaceEulerChar n d := by
  have hn1 : 1 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  have heven : Even (n + 1) := hn.add_one
  have hpow : 0 ≤ (1 - (d : ℤ)) ^ (n + 1) := heven.pow_nonneg (1 - (d : ℤ))
  have hmul := mul_hypersurfaceEulerChar_eq hn1 d
  have hpos : 0 < (d : ℤ) * hypersurfaceEulerChar n d := by
    have hnd : (2 : ℤ) ≤ (n + 1 : ℤ) * d := by nlinarith
    linarith
  have hdpos : (0 : ℤ) < d := by omega
  nlinarith

/-- For every even $n \ge 2$ and $d \in \{1, 2\}$, the topological Euler characteristic of a smooth
degree-$d$ hypersurface in $\mathbb{P}^n$ equals $n$. -/
theorem hypersurfaceEulerChar_eq_of_even_one_two {n d : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (hd : d = 1 ∨ d = 2) :
    hypersurfaceEulerChar n d = n := by
  have hn1 : 1 ≤ n := by omega
  have hodd : Odd (n + 1) := hn.add_one
  have hmul := mul_hypersurfaceEulerChar_eq hn1 d
  rcases hd with rfl | rfl
  · simp [zero_pow (by omega : n + 1 ≠ 0)] at hmul
    linarith
  · have hneg : (1 - (2 : ℤ)) ^ (n + 1) = -1 := by
      rw [show (1 - (2 : ℤ)) = -1 by norm_num]
      exact hodd.neg_one_pow
    rw [Nat.cast_ofNat, hneg] at hmul
    linarith

private lemma pow_succ_ge_add {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    a ^ k + k ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    calc
      a ^ (k + 1) + (k + 1)
        = a ^ k * a + k + 1 := by rw [pow_succ]; ring
      _ ≤ a ^ k * a + a ^ k + k * a + k := by nlinarith
      _ = (a ^ k + k) * (a + 1) := by ring
      _ ≤ (a + 1) ^ k * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
      _ = (a + 1) ^ (k + 1) := (pow_succ (a + 1) k).symm

private lemma three_mul_add_two_lt_two_pow {n : ℕ} (hn : 4 ≤ n) :
    3 * n + 2 < 2 ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 32 ≤ 2 ^ (k + 4 + 1) := by
      have hle : 2 ^ 5 ≤ 2 ^ (k + 4 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans (by norm_num) hle
    have hexp : 2 ^ (k + 1 + 4 + 1) = 2 ^ (k + 4 + 1) * 2 := by
      rw [show k + 1 + 4 + 1 = (k + 4 + 1) + 1 by omega, pow_succ]
    omega

/-- Exponential domination inequality $(n + 1) d - 1 < (d - 1)^{n+1}$ for all $n \ge 4$ and
$d \ge 3$. -/
theorem pow_sub_one_gt_of_four_le_of_three_le {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    (n + 1) * d - 1 < (d - 1) ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    have h := three_mul_add_two_lt_two_pow hn
    have hsub : (n + 1) * 3 - 1 = 3 * n + 2 := by omega
    simpa [hsub] using h
  | succ k ih =>
    have hstep := pow_succ_ge_add (a := k + 2) (by omega) (n + 1)
    have hmul : (n + 1) * (k + 1 + 3) = (n + 1) * (k + 3) + (n + 1) := by ring
    have hge : 1 ≤ (n + 1) * (k + 3) := by nlinarith
    have hsub1 : (n + 1) * (k + 1 + 3) - 1 = ((n + 1) * (k + 3) - 1) + (n + 1) := by omega
    have hsub2 : k + 1 + 3 - 1 = (k + 2) + 1 := by omega
    have hsub3 : k + 3 - 1 = k + 2 := by omega
    rw [hsub1, hsub2]
    rw [hsub3] at ih
    omega

/-- Every smooth hypersurface of degree $d \ge 3$ in an even-dimensional projective space
$\mathbb{P}^n$ with $n \ge 4$ has strictly negative topological Euler characteristic. -/
theorem hypersurfaceEulerChar_neg_of_even_four_le {n d : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (hd : 3 ≤ d) :
    hypersurfaceEulerChar n d < 0 := by
  have hn1 : 1 ≤ n := by omega
  have hodd : Odd (n + 1) := hn.add_one
  have hmul := mul_hypersurfaceEulerChar_eq hn1 d
  have hsign : (1 - (d : ℤ)) ^ (n + 1) = -(((d - 1 : ℕ) : ℤ) ^ (n + 1)) := by
    have h1 : (1 - (d : ℤ)) = -((d - 1 : ℕ) : ℤ) := by omega
    rw [h1, hodd.neg_pow]
  have hineq_nat := pow_sub_one_gt_of_four_le_of_three_le hn4 hd
  have hprod_ge : 1 ≤ (n + 1) * d := by nlinarith
  have hineq : (n + 1 : ℤ) * d - 1 < ((d - 1 : ℕ) : ℤ) ^ (n + 1) := by
    have hcast : (((n + 1) * d - 1 : ℕ) : ℤ) < (((d - 1) ^ (n + 1) : ℕ) : ℤ) := by
      exact_mod_cast hineq_nat
    rw [Nat.cast_sub hprod_ge, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hcast
    exact hcast
  have hneg : (d : ℤ) * hypersurfaceEulerChar n d < 0 := by
    rw [hmul, hsign]
    linarith
  have hdpos : (0 : ℤ) < d := by omega
  nlinarith

/-- Every smooth projective hypersurface of positive degree $d \ge 1$ in $\mathbb{P}^n$ with
$n \ge 3$ has nonzero topological Euler characteristic. -/
theorem hypersurfaceEulerChar_ne_zero {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) :
    hypersurfaceEulerChar n d ≠ 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn4 : 4 ≤ n := by
      obtain ⟨k, rfl⟩ := heven
      omega
    by_cases hd2 : d ≤ 2
    · have hcase : d = 1 ∨ d = 2 := by omega
      rw [hypersurfaceEulerChar_eq_of_even_one_two heven (by omega) hcase]
      omega
    · exact ne_of_lt (hypersurfaceEulerChar_neg_of_even_four_le heven hn4 (by omega))
  · exact ne_of_gt (hypersurfaceEulerChar_pos_of_odd hodd hd)

/-- The geometric genus $g = (d - 1)(d - 2) / 2$ of a smooth plane curve of degree $d$. -/
def planeCurveGenus (d : ℕ) : ℕ :=
  (d - 1) * (d - 2) / 2

/-- Definitional unfolding of `planeCurveGenus`. -/
lemma planeCurveGenus_def (d : ℕ) :
    planeCurveGenus d = (d - 1) * (d - 2) / 2 := rfl

/-- The genus-degree identity $2 g - 2 = d (d - 3)$ for every smooth plane curve of degree
$d \ge 1$. -/
theorem two_mul_planeCurveGenus_sub_two {d : ℕ} (hd : 1 ≤ d) :
    2 * (planeCurveGenus d : ℤ) - 2 = (d : ℤ) * ((d : ℤ) - 3) := by
  have heven : 2 ∣ (d - 1) * (d - 2) := by
    have h := Nat.even_mul_pred_self (d - 1)
    rw [even_iff_two_dvd, Nat.sub_sub] at h
    exact h
  have htwo_nat : 2 * planeCurveGenus d = (d - 1) * (d - 2) := by
    rw [planeCurveGenus_def]
    exact Nat.mul_div_cancel' heven
  have htwo_int : 2 * (planeCurveGenus d : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
    by_cases hd2 : 2 ≤ d
    · have hcast : (2 * planeCurveGenus d : ℤ) = (((d - 1) * (d - 2) : ℕ) : ℤ) := by
        exact_mod_cast htwo_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hd2] at hcast
      push_cast at hcast ⊢
      linarith
    · have hd1 : d = 1 := by omega
      subst hd1
      simp [planeCurveGenus_def]
  linarith

/-- Explicit polynomial evaluation $\chi(H) = 3 d - d^2$ for a plane curve of degree $d$ in
$\mathbb{P}^2$. -/
theorem hypersurfaceEulerChar_two_eq_three_mul_sub_sq (d : ℕ) :
    hypersurfaceEulerChar 2 d = 3 * (d : ℤ) - (d : ℤ) ^ 2 := by
  rw [hypersurfaceEulerChar_def]
  simp [Finset.sum_range_succ]
  ring

/-- Genus-characteristic relation $\chi(H) = 2 - 2 g(H)$ for a smooth plane curve of degree
$d \ge 1$. -/
theorem hypersurfaceEulerChar_two_eq {d : ℕ} (hd : 1 ≤ d) :
    hypersurfaceEulerChar 2 d = 2 - 2 * (planeCurveGenus d : ℤ) := by
  rw [hypersurfaceEulerChar_two_eq_three_mul_sub_sq]
  have h := two_mul_planeCurveGenus_sub_two hd
  linarith

/-- Sharpness counterexample at $n = 2, d = 3$: a smooth plane cubic (elliptic curve) has
vanishing topological Euler characteristic $\chi(H) = 0$. -/
theorem hypersurfaceEulerChar_two_three : hypersurfaceEulerChar 2 3 = 0 := by
  rw [hypersurfaceEulerChar_two_eq_three_mul_sub_sq]
  norm_num

/-- A degree-$d$ hypersurface in $\mathbb{P}^1$ consists of $d$ points and has Euler
characteristic $d$. -/
theorem hypersurfaceEulerChar_one_eq (d : ℕ) : hypersurfaceEulerChar 1 d = d := by
  rw [hypersurfaceEulerChar_def]
  simp

/-- A smooth quadric surface in $\mathbb{P}^3$ ($n = 3, d = 2$) has topological Euler
characteristic $4$. -/
theorem hypersurfaceEulerChar_three_two : hypersurfaceEulerChar 3 2 = 4 := by
  have h := hypersurfaceEulerChar_pos_of_odd (n := 3) (d := 2) (by decide) (by omega)
  have hmul := mul_hypersurfaceEulerChar_eq (n := 3) (by omega) 2
  norm_num at hmul
  omega

end HypersurfaceEuler

/-! ### 2. Oriented Circle-Bundle First Homology and Rank/Torsion Recovery -/

section CircleBundleH1

/-- The abelianized first homology $H_1(M; \mathbb{Z})$ of an oriented circle bundle $M$ over a
closed oriented genus-$g$ surface with Euler number $e \in \mathbb{Z}$, presented as the quotient
of $\mathbb{Z}^{2g} \times \mathbb{Z}$ by the fiber relation $\mathbb{Z}(0, e)$. -/
abbrev CircleBundleH1 (g : ℕ) (e : ℤ) : Type :=
  ((Fin (2 * g) → ℤ) × ℤ) ⧸ AddSubgroup.zmultiples ((0 : Fin (2 * g) → ℤ), e)

/-- Explicit structural equivalence $H_1(M; \mathbb{Z}) \cong \mathbb{Z}^{2g+1}$ for a circle
bundle with vanishing Euler number $e = 0$. -/
def circleBundleH1EquivZero (g : ℕ) : CircleBundleH1 g 0 ≃+ (Fin (2 * g + 1) → ℤ) where
  toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples ((0 : Fin (2 * g) → ℤ), (0 : ℤ)))
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      map_zero' := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_add' := fun p q ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
    (by
      intro x hx
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
  invFun w := QuotientAddGroup.mk (Fin.init w, w (Fin.last (2 * g)))
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H p =>
      rcases p with ⟨v, k⟩
      simp
  right_inv w := by
    change Fin.snoc (Fin.init w) (w (Fin.last (2 * g))) = w
    exact Fin.snoc_init_self w
  map_add' x y := map_add _ x y

/-- Evaluation of `circleBundleH1EquivZero` on coset representatives. -/
@[simp] lemma circleBundleH1EquivZero_apply (g : ℕ) (v : Fin (2 * g) → ℤ) (k : ℤ) :
    circleBundleH1EquivZero g (QuotientAddGroup.mk (v, k)) = Fin.snoc v k := rfl

/-- Evaluation of `(circleBundleH1EquivZero g).symm`. -/
@[simp] lemma circleBundleH1EquivZero_symm_apply (g : ℕ) (w : Fin (2 * g + 1) → ℤ) :
    (circleBundleH1EquivZero g).symm w =
      QuotientAddGroup.mk (Fin.init w, w (Fin.last (2 * g))) := rfl

/-- Explicit structural equivalence $H_1(M; \mathbb{Z}) \cong \mathbb{Z}^{2g} \oplus
\mathbb{Z}/|e|\mathbb{Z}$ for an oriented circle bundle with nonzero Euler number $e \ne 0$. -/
def circleBundleH1EquivNeZero (g : ℕ) {e : ℤ} (he : e ≠ 0) :
    CircleBundleH1 g e ≃+ (Fin (2 * g) → ℤ) × ZMod e.natAbs where
  toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples ((0 : Fin (2 * g) → ℤ), e))
    { toFun := fun p ↦ (p.1, (p.2 : ZMod e.natAbs))
      map_zero' := by simp
      map_add' := fun p q ↦ by simp }
    (by
      intro x hx
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      ext i
      · simp
      · change ((k * e : ℤ) : ZMod e.natAbs) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.natAbs_dvd.mpr (dvd_mul_left e k))
  invFun p := QuotientAddGroup.mk (p.1, (p.2.val : ℤ))
  left_inv x := by
    have hne : NeZero e.natAbs := ⟨Int.natAbs_ne_zero.mpr he⟩
    induction x using QuotientAddGroup.induction_on with
    | H p =>
      rcases p with ⟨v, k⟩
      change QuotientAddGroup.mk (v, (((k : ZMod e.natAbs).val : ℤ))) =
        QuotientAddGroup.mk (v, k)
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      have hdvd : e ∣ -(((k : ZMod e.natAbs).val : ℤ)) + k := by
        rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m, ?_⟩
      ext i
      · simp
      · change m * e = -(((k : ZMod e.natAbs).val : ℤ)) + k
        linarith
  right_inv p := by
    have hne : NeZero e.natAbs := ⟨Int.natAbs_ne_zero.mpr he⟩
    rcases p with ⟨v, z⟩
    change (v, (((z.val : ℤ) : ZMod e.natAbs))) = (v, z)
    simp
  map_add' x y := map_add _ x y

/-- Evaluation of `circleBundleH1EquivNeZero` on coset representatives. -/
@[simp] lemma circleBundleH1EquivNeZero_apply (g : ℕ) {e : ℤ} (he : e ≠ 0)
    (v : Fin (2 * g) → ℤ) (k : ℤ) :
    circleBundleH1EquivNeZero g he (QuotientAddGroup.mk (v, k)) = (v, (k : ZMod e.natAbs)) := rfl

/-- Evaluation of `(circleBundleH1EquivNeZero g he).symm`. -/
@[simp] lemma circleBundleH1EquivNeZero_symm_apply (g : ℕ) {e : ℤ} (he : e ≠ 0)
    (v : Fin (2 * g) → ℤ) (z : ZMod e.natAbs) :
    (circleBundleH1EquivNeZero g he).symm (v, z) = QuotientAddGroup.mk (v, (z.val : ℤ)) := rfl

private noncomputable def tensorRatFinEquiv (m : ℕ) :
    (ℚ ⊗[ℤ] (Fin m → ℤ)) ≃ₗ[ℚ] (Fin m → ℚ) :=
  ((Pi.basisFun ℤ (Fin m)).baseChange ℚ).equivFun

private lemma finrank_tensor_rat_fin (m : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] (Fin m → ℤ)) = m := by
  rw [(tensorRatFinEquiv m).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private noncomputable def tensorRatProdZModEquiv (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (ℚ ⊗[ℤ] ((Fin m → ℤ) × ZMod n)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] (Fin m → ℤ)) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.fst ℤ (Fin m → ℤ) (ZMod n)).baseChange ℚ)
    ((LinearMap.inl ℤ (Fin m → ℤ) (ZMod n)).baseChange ℚ)
    (TensorProduct.AlgebraTensorModule.ext fun q v ↦ by simp)
    (TensorProduct.AlgebraTensorModule.ext fun q p ↦ by
      rcases p with ⟨v, z⟩
      have htor : q ⊗ₜ[ℤ] ((0 : Fin m → ℤ), z) = 0 := by
        have hq : q = (n : ℤ) • (q / (n : ℚ)) := by
          have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [zsmul_eq_mul, Int.cast_natCast]
          field_simp [hnQ]
        have hz : (n : ℤ) • ((0 : Fin m → ℤ), z) = 0 := by
          ext i
          · simp
          · simp [zsmul_eq_mul]
        calc
          q ⊗ₜ[ℤ] ((0 : Fin m → ℤ), z)
            = ((n : ℤ) • (q / (n : ℚ))) ⊗ₜ[ℤ] ((0 : Fin m → ℤ), z) := by rw [← hq]
          _ = (q / (n : ℚ)) ⊗ₜ[ℤ] ((n : ℤ) • ((0 : Fin m → ℤ), z)) := by
              rw [TensorProduct.smul_tmul]
          _ = (q / (n : ℚ)) ⊗ₜ[ℤ] (0 : (Fin m → ℤ) × ZMod n) := by rw [hz]
          _ = 0 := TensorProduct.tmul_zero _ _
      have hsplit : (v, z) = (v, (0 : ZMod n)) + ((0 : Fin m → ℤ), z) := by
        ext i <;> simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.baseChange_tmul,
        LinearMap.fst_apply, LinearMap.inl_apply]
      conv_rhs => rw [hsplit, TensorProduct.tmul_add, htor, add_zero])

/-- When $e = 0$, the rational rank of `CircleBundleH1 g 0` is $2 g + 1$ (odd). -/
theorem finrank_tensor_rat_circleBundleH1_zero (g : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] CircleBundleH1 g 0) = 2 * g + 1 := by
  have heq : (ℚ ⊗[ℤ] CircleBundleH1 g 0) ≃ₗ[ℚ] (ℚ ⊗[ℤ] (Fin (2 * g + 1) → ℤ)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
      (circleBundleH1EquivZero g).toIntLinearEquiv
  rw [heq.finrank_eq, finrank_tensor_rat_fin]

/-- When $e \ne 0$, the rational rank of `CircleBundleH1 g e` is $2 g$ (even). -/
theorem finrank_tensor_rat_circleBundleH1_ne_zero (g : ℕ) {e : ℤ} (he : e ≠ 0) :
    Module.finrank ℚ (ℚ ⊗[ℤ] CircleBundleH1 g e) = 2 * g := by
  have heq1 : (ℚ ⊗[ℤ] CircleBundleH1 g e) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] ((Fin (2 * g) → ℤ) × ZMod e.natAbs)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
      (circleBundleH1EquivNeZero g he).toIntLinearEquiv
  have heq2 : (ℚ ⊗[ℤ] ((Fin (2 * g) → ℤ) × ZMod e.natAbs)) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] (Fin (2 * g) → ℤ)) :=
    tensorRatProdZModEquiv (2 * g) (Int.natAbs_ne_zero.mpr he)
  rw [heq1.finrank_eq, heq2.finrank_eq, finrank_tensor_rat_fin]

private def torsionProdZModEquiv (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ZMod n ≃ AddCommGroup.torsion ((Fin m → ℤ) × ZMod n) where
  toFun z := ⟨(0, z), by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    ext i
    · simp
    · simp [nsmul_eq_mul]⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨v, z⟩, hx⟩
    ext i
    · rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
      obtain ⟨k, hkpos, hk⟩ := hx
      have hvi : (k : ℤ) * v i = 0 := by
        have h := congrFun (congrArg Prod.fst hk) i
        simpa [nsmul_eq_mul] using h
      have hki : (k : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp hvi).resolve_left hki |>.symm
    · rfl

private def torsionEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃+ B) :
    AddCommGroup.torsion A ≃ AddCommGroup.torsion B :=
  f.toEquiv.subtypeEquiv fun x ↦ by
    rw [AddCommGroup.mem_torsion, AddCommGroup.mem_torsion]
    exact Function.Injective.isOfFinAddOrder_iff (f := f.toAddMonoidHom) f.injective |>.symm

/-- When $e \ne 0$, the torsion subgroup of `CircleBundleH1 g e` has cardinality $|e|$. -/
theorem card_torsion_circleBundleH1_ne_zero (g : ℕ) {e : ℤ} (he : e ≠ 0) :
    Nat.card (AddCommGroup.torsion (CircleBundleH1 g e)) = e.natAbs := by
  have hne : NeZero e.natAbs := ⟨Int.natAbs_ne_zero.mpr he⟩
  have h1 := Nat.card_congr (torsionEquivOfAddEquiv (circleBundleH1EquivNeZero g he))
  have h2 := Nat.card_congr (torsionProdZModEquiv (2 * g) (Int.natAbs_ne_zero.mpr he))
  rw [h1, ← h2, Nat.card_eq_fintype_card, ZMod.card]

/-- Complete algebraic classification of oriented circle-bundle first homology groups:
`CircleBundleH1 g₁ e₁` and `CircleBundleH1 g₂ e₂` are isomorphic as additive groups if and only
if their Euler numbers vanish simultaneously, their base genera coincide, and $|e_1| = |e_2|$. -/
theorem circleBundleH1_equiv_iff (g₁ g₂ : ℕ) (e₁ e₂ : ℤ) :
    Nonempty (CircleBundleH1 g₁ e₁ ≃+ CircleBundleH1 g₂ e₂) ↔
      (e₁ = 0 ↔ e₂ = 0) ∧ g₁ = g₂ ∧ e₁.natAbs = e₂.natAbs := by
  constructor
  · rintro ⟨φ⟩
    have hrank :
        Module.finrank ℚ (ℚ ⊗[ℤ] CircleBundleH1 g₁ e₁) =
          Module.finrank ℚ (ℚ ⊗[ℤ] CircleBundleH1 g₂ e₂) :=
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
        φ.toIntLinearEquiv).finrank_eq
    by_cases he₁ : e₁ = 0 <;> by_cases he₂ : e₂ = 0
    · subst he₁; subst he₂
      rw [finrank_tensor_rat_circleBundleH1_zero, finrank_tensor_rat_circleBundleH1_zero] at hrank
      exact ⟨Iff.rfl, by omega, rfl⟩
    · subst he₁
      rw [finrank_tensor_rat_circleBundleH1_zero,
        finrank_tensor_rat_circleBundleH1_ne_zero g₂ he₂] at hrank
      omega
    · subst he₂
      rw [finrank_tensor_rat_circleBundleH1_ne_zero g₁ he₁,
        finrank_tensor_rat_circleBundleH1_zero] at hrank
      omega
    · rw [finrank_tensor_rat_circleBundleH1_ne_zero g₁ he₁,
        finrank_tensor_rat_circleBundleH1_ne_zero g₂ he₂] at hrank
      have htor :
          Nat.card (AddCommGroup.torsion (CircleBundleH1 g₁ e₁)) =
            Nat.card (AddCommGroup.torsion (CircleBundleH1 g₂ e₂)) :=
        Nat.card_congr (torsionEquivOfAddEquiv φ)
      rw [card_torsion_circleBundleH1_ne_zero g₁ he₁,
        card_torsion_circleBundleH1_ne_zero g₂ he₂] at htor
      exact ⟨⟨fun h ↦ absurd h he₁, fun h ↦ absurd h he₂⟩, by omega, htor⟩
  · rintro ⟨hzero, hg, habs⟩
    subst hg
    by_cases he₁ : e₁ = 0
    · have he₂ : e₂ = 0 := hzero.mp he₁
      subst he₁; subst he₂
      exact ⟨AddEquiv.refl _⟩
    · have he₂ : e₂ ≠ 0 := fun h ↦ he₁ (hzero.mpr h)
      have hmid :
          (Fin (2 * g₁) → ℤ) × ZMod e₁.natAbs ≃+ (Fin (2 * g₁) → ℤ) × ZMod e₂.natAbs := by
        rw [habs]
      exact ⟨(circleBundleH1EquivNeZero g₁ he₁).trans
        (hmid.trans (circleBundleH1EquivNeZero g₁ he₂).symm)⟩

/-- End-homology recovery corollary: if an oriented circle-bundle $H_1$ is isomorphic to one with
nonzero Euler number $e_2 \ne 0$, then $e_1 \ne 0$, the base genera coincide, and
$|e_1| = |e_2|$. -/
theorem circleBundleH1_equiv_recover {g₁ g₂ : ℕ} {e₁ e₂ : ℤ} (he₂ : e₂ ≠ 0)
    (h : Nonempty (CircleBundleH1 g₁ e₁ ≃+ CircleBundleH1 g₂ e₂)) :
    e₁ ≠ 0 ∧ g₁ = g₂ ∧ e₁.natAbs = e₂.natAbs := by
  obtain ⟨hzero, hg, habs⟩ := (circleBundleH1_equiv_iff g₁ g₂ e₁ e₂).mp h
  exact ⟨fun h1 ↦ he₂ (hzero.mp h1), hg, habs⟩

/-- Surface adjunction coefficient determination: for a curve $Y$ of genus equal to that of a
smooth degree-$d$ plane curve ($d \ge 1$) with self-intersection $Y^2 = d^2$, the adjunction
equation $a Y^2 = Y^2 + 2 - 2 g$ uniquely forces $a = 3 / d$. -/
theorem surface_adjunction_coeff_eq {d g : ℕ} {Y_sq : ℤ} {a : ℚ}
    (hd : 1 ≤ d) (hg : g = planeCurveGenus d) (hY : Y_sq = (d : ℤ) ^ 2)
    (hadj : a * (Y_sq : ℚ) = (Y_sq : ℚ) + 2 - 2 * (g : ℚ)) :
    a = 3 / (d : ℚ) := by
  have hgen : (2 * (planeCurveGenus d : ℤ) - 2 : ℚ) = ((d : ℤ) * ((d : ℤ) - 3) : ℚ) := by
    exact_mod_cast two_mul_planeCurveGenus_sub_two hd
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  subst hg
  subst hY
  push_cast at hgen hadj
  have hprod : a * ((d : ℚ) * (d : ℚ)) = 3 * (d : ℚ) := by
    nlinarith
  have hlin : a * (d : ℚ) = 3 := by
    have : (a * (d : ℚ) - 3) * (d : ℚ) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd0)
  exact eq_div_of_mul_eq hd0 hlin

/-- Surface Euler-additivity consequence: if $\chi(X) - (2 - 2 g_Y) = 3 - (2 - 2 g_H)$ with
$g_Y = g_H$ and $\chi(X) = 2 + b_2$, then $\chi(X) = 3$ and $b_2 = 1$. -/
theorem surface_b2_eq_one_of_euler_additivity {g_Y g_H b₂ : ℕ} {χ_X : ℤ}
    (hadd : χ_X - (2 - 2 * (g_Y : ℤ)) = 3 - (2 - 2 * (g_H : ℤ)))
    (hg : g_Y = g_H) (hχ : χ_X = 2 + (b₂ : ℤ)) :
    χ_X = 3 ∧ b₂ = 1 := by
  subst hg
  omega

end CircleBundleH1

/-! ### 3. Nontrivial Positive and Separation Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` plane-cubic witness ($d = 3$, $g = 1$, $e = 9$): `CircleBundleH1 1 9`
is nontrivial with rational rank $2$, torsion cardinality $9$, and vanishing plane-cubic Euler
characteristic $\chi(H) = 0$. -/
theorem circleBundleH1_cubic_witness :
    Nontrivial (CircleBundleH1 1 9) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] CircleBundleH1 1 9) = 2 ∧
      Nat.card (AddCommGroup.torsion (CircleBundleH1 1 9)) = 9 ∧
      hypersurfaceEulerChar 2 3 = 0 := by
  have htor : Nat.card (AddCommGroup.torsion (CircleBundleH1 1 9)) = 9 :=
    card_torsion_circleBundleH1_ne_zero 1 (by norm_num)
  have hnt : Nontrivial (CircleBundleH1 1 9) := by
    refine ⟨QuotientAddGroup.mk (0, 0), QuotientAddGroup.mk (0, 1), fun h ↦ ?_⟩
    have hval := congrArg (fun x ↦ (circleBundleH1EquivNeZero 1 (e := 9) (by norm_num) x).2) h
    simp only [circleBundleH1EquivNeZero_apply, Int.cast_zero, Int.cast_one] at hval
    exact absurd hval (by decide)
  exact ⟨hnt, finrank_tensor_rat_circleBundleH1_ne_zero 1 (by norm_num), htor,
    hypersurfaceEulerChar_two_three⟩

/-- Separation witness showing that a trivial circle bundle ($e = 0$) over an elliptic curve
cannot have the same $H_1$ as the plane-cubic normal circle bundle ($e = 9$). -/
theorem not_nonempty_circleBundleH1_equiv_zero_nine :
    ¬ Nonempty (CircleBundleH1 1 0 ≃+ CircleBundleH1 1 9) := by
  rw [circleBundleH1_equiv_iff]
  norm_num

/-- Separation witness showing that circle bundles over $\mathbb{P}^1$ ($g = 0$) with distinct
nonzero Euler numbers $|e_1| = 4 \ne 9 = |e_2|$ have non-isomorphic $H_1$. -/
theorem not_nonempty_circleBundleH1_equiv_four_nine :
    ¬ Nonempty (CircleBundleH1 0 4 ≃+ CircleBundleH1 0 9) := by
  rw [circleBundleH1_equiv_iff]
  norm_num

end Witnesses

end AlgebraicGeometry
