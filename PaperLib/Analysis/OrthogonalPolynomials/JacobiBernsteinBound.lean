module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum
import PaperLib.Analysis.OrthogonalPolynomials.JacobiWeightAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Jacobi Polynomial Bernstein-Type Inequality and Weighted $L^2$ Lower Bound

This module builds on `PaperLib.Analysis.OrthogonalPolynomials.Jacobi`,
`PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum`, and
`PaperLib.Analysis.OrthogonalPolynomials.JacobiWeightAsymptotics` to prove the
Chow--Gatteschi--Wong uniform Bernstein inequality for canonical Jacobi polynomials
`Polynomial.jacobiPoly` on $[0, \pi/2]$ when $-1/2 \le b \le a$ and $-1/2 < a$, and derives a
weighted $L^2$ lower bound via Sonin endpoint monotonicity and Liouville--Gronwall interior energy
estimates.
All theorems use only the standard Lean axioms.

## Main declarations

* `Polynomial.jacobiPoly_bernstein_bound`: uniform Bernstein-type inequality on $[0, \pi/2]$ for
  $-1/2 \le b \le a$ with $-1/2 < a$.
* `Polynomial.integral_jacobiWeight_sq_lower_bound`: weighted $L^2$ lower bound for
  $-1/2 \le \beta \le \alpha$.
-/

public section

namespace Polynomial

private lemma sonin_left_bound {a b : ℝ} (ha : -1 / 2 < a) (hb : -1 / 2 < b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hxm1 : -1 ≤ x)
    (hx_hi : x ≤ -1 + (2 * b + 1) / (2 * (a + b + 1))) :
    |(jacobiPoly ℝ a b n).eval x| ≤ |(jacobiPoly ℝ a b n).eval (-1)| := by
  let lam : ℝ := (n : ℝ) * ((n : ℝ) + a + b + 1)
  have hab : 0 < a + b + 1 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < lam := mul_pos (Nat.cast_pos.mpr hn) (by linarith)
  let δ : ℝ := (2 * b + 1) / (2 * (a + b + 1))
  have hδ_lt : δ < 2 := by dsimp [δ]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hSderiv : ∀ y : ℝ, HasDerivAt (jacobiSoninEnergy a b n)
      (2 * ((jacobiPoly ℝ a b n).derivative.eval y) ^ 2 / lam *
        ((a + b + 1) * y + (a - b))) y :=
    fun y ↦ hasDerivAt_jacobiSoninEnergy hlam.ne' y
  have hanti : AntitoneOn (jacobiSoninEnergy a b n) (Set.Icc (-1) (-1 + δ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun y ↦ (hSderiv y).continuousAt).continuousOn
      (fun y _ ↦ (hSderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy; rw [(hSderiv y).deriv]
    have hlin : (a + b + 1) * y + (a - b) ≤ 0 := by
      have h1 : (a + b + 1) * y ≤ (a + b + 1) * (-1 + δ) :=
        mul_le_mul_of_nonneg_left hy.2.le hab.le
      have h2 : (a + b + 1) * (-1 + δ) + (a - b) = -(2 * b + 1) / 2 := by
        dsimp [δ]; field_simp [hab.ne']; ring
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hlam.le) hlin
  have hSx : jacobiSoninEnergy a b n x ≤ jacobiSoninEnergy a b n (-1) :=
    hanti ⟨le_rfl, by linarith [show 0 < δ from div_pos (by linarith) (by linarith)]⟩
      ⟨hxm1, hx_hi⟩ hxm1
  have hx1 : x ≤ 1 := by linarith
  have hsq : (jacobiPoly ℝ a b n).eval x ^ 2 ≤ (jacobiPoly ℝ a b n).eval (-1) ^ 2 :=
    (sq_eval_jacobiPoly_le_jacobiSoninEnergy (by linarith) (by linarith) hn ⟨hxm1, hx1⟩).trans
      (hSx.trans_eq (jacobiSoninEnergy_neg_one a b n))
  exact sq_le_sq.mp hsq

private noncomputable def liouvilleA (a b r : ℝ) : ℝ :=
  Real.sin r ^ (a + 1 / 2) * Real.cos r ^ (b + 1 / 2)

private noncomputable def liouvilleL (a b r : ℝ) : ℝ :=
  (a + 1 / 2) * Real.cos r / Real.sin r - (b + 1 / 2) * Real.sin r / Real.cos r

private noncomputable def liouvilleV (a b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  liouvilleA a b r * (jacobiPoly ℝ a b n).eval (Real.cos (2 * r))

private noncomputable def liouvilleV' (a b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  liouvilleA a b r * (liouvilleL a b r * (jacobiPoly ℝ a b n).eval (Real.cos (2 * r)) -
    2 * Real.sin (2 * r) * (jacobiPoly ℝ a b n).derivative.eval (Real.cos (2 * r)))

private noncomputable def liouvilleQ (a b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (2 * (n : ℝ) + a + b + 1) ^ 2 + (1 / 4 - a ^ 2) / Real.sin r ^ 2 +
    (1 / 4 - b ^ 2) / Real.cos r ^ 2

private noncomputable def liouvilleQ' (a b r : ℝ) : ℝ :=
  -2 * (1 / 4 - a ^ 2) * Real.cos r / Real.sin r ^ 3 +
    2 * (1 / 4 - b ^ 2) * Real.sin r / Real.cos r ^ 3

private noncomputable def liouvilleE (a b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  liouvilleV a b n r ^ 2 + liouvilleV' a b n r ^ 2 / liouvilleQ a b n r

private noncomputable def liouvilleK (a b : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  -(|1 / 4 - a ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.sin r ^ 2 +
    (|1 / 4 - b ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.cos r ^ 2

private lemma sin_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin r :=
  Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, Real.pi_pos])

private lemma cos_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos r :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩

private lemma hasDerivAt_liouvilleA (a b : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (liouvilleA a b) (liouvilleL a b r * liouvilleA a b r) r := by
  have hs := sin_pos_of_mem_Ioo hr
  have hc := cos_pos_of_mem_Ioo hr
  have h1 := (Real.hasDerivAt_sin r).rpow_const (p := a + 1 / 2) (Or.inl hs.ne')
  have h2 := (Real.hasDerivAt_cos r).rpow_const (p := b + 1 / 2) (Or.inl hc.ne')
  refine (h1.fun_mul h2).congr_deriv ?_
  rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_sub hc, Real.rpow_one]
  dsimp [liouvilleL, liouvilleA]
  field_simp [hs.ne', hc.ne']; ring

private lemma hasDerivAt_liouvilleL (a b : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (liouvilleL a b)
      (-(a + 1 / 2) / Real.sin r ^ 2 - (b + 1 / 2) / Real.cos r ^ 2) r := by
  have hs := sin_pos_of_mem_Ioo hr
  have hc := cos_pos_of_mem_Ioo hr
  have h1 := ((Real.hasDerivAt_cos r).const_mul (a + 1 / 2)).fun_div (Real.hasDerivAt_sin r) hs.ne'
  have h2 := ((Real.hasDerivAt_sin r).const_mul (b + 1 / 2)).fun_div (Real.hasDerivAt_cos r) hc.ne'
  refine (h1.fun_sub h2).congr_deriv ?_
  field_simp [hs.ne', hc.ne']
  rw [Real.sin_sq]; ring

private lemma hasDerivAt_cos_two_mul (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * r)) r :=
  ((Real.hasDerivAt_cos (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_mul (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * r)) r :=
  ((Real.hasDerivAt_sin (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)).congr_deriv (by ring)

private lemma hasDerivAt_liouvilleV (a b : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (liouvilleV a b n) (liouvilleV' a b n r) r := by
  let P := jacobiPoly ℝ a b n
  have hP := (P.hasDerivAt (Real.cos (2 * r))).comp r (hasDerivAt_cos_two_mul r)
  exact ((hasDerivAt_liouvilleA a b hr).fun_mul hP).congr_deriv (by dsimp [liouvilleV', P]; ring)

private lemma hasDerivAt_liouvilleV' (a b : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (liouvilleV' a b n) (-(liouvilleQ a b n r * liouvilleV a b n r)) r := by
  let P := jacobiPoly ℝ a b n
  let dP := P.derivative
  let ddP := dP.derivative
  have hs := sin_pos_of_mem_Ioo hr
  have hc := cos_pos_of_mem_Ioo hr
  have hP := (P.hasDerivAt (Real.cos (2 * r))).comp r (hasDerivAt_cos_two_mul r)
  have hdP := (dP.hasDerivAt (Real.cos (2 * r))).comp r (hasDerivAt_cos_two_mul r)
  have hmid := ((hasDerivAt_liouvilleL a b hr).fun_mul hP).fun_sub
    (((hasDerivAt_sin_two_mul r).const_mul 2).fun_mul hdP)
  have hV' := (hasDerivAt_liouvilleA a b hr).fun_mul hmid
  have hode := congrArg (fun q : ℝ[X] ↦ q.eval (Real.cos (2 * r))) (jacobiPoly_ode ℝ a b n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at hode
  have hsin2 : Real.sin (2 * r) = 2 * Real.sin r * Real.cos r := Real.sin_two_mul r
  have hcos_sq : Real.cos r ^ 2 = 1 - Real.sin r ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq r]
  have hcos2 : Real.cos (2 * r) = 1 - 2 * Real.sin r ^ 2 := by
    rw [Real.cos_two_mul, hcos_sq]; ring
  refine hV'.congr_deriv ?_
  dsimp [liouvilleQ, liouvilleV, liouvilleL, P, dP, ddP]
  rw [hsin2, hcos2]
  field_simp [hs.ne', hc.ne']
  rw [hcos_sq]
  rw [hcos2] at hode
  linear_combination 64 * Real.sin r ^ 2 * (1 - Real.sin r ^ 2) * liouvilleA a b r * hode

private lemma hasDerivAt_liouvilleQ (a b : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (liouvilleQ a b n) (liouvilleQ' a b r) r := by
  have hs := sin_pos_of_mem_Ioo hr
  have hc := cos_pos_of_mem_Ioo hr
  have hs2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin r * Real.cos r) r := by
    simpa [mul_comm] using (Real.hasDerivAt_sin r).fun_pow 2
  have hc2 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) (-(2 * Real.cos r * Real.sin r)) r := by
    simpa [mul_comm] using (Real.hasDerivAt_cos r).fun_pow 2
  have h1 := ((hasDerivAt_const r ((2 * (n : ℝ) + a + b + 1) ^ 2)).add
    ((hs2.inv (pow_ne_zero 2 hs.ne')).const_mul (1 / 4 - a ^ 2))).add
    ((hc2.inv (pow_ne_zero 2 hc.ne')).const_mul (1 / 4 - b ^ 2))
  refine h1.congr_deriv ?_
  dsimp [liouvilleQ']; field_simp [hs.ne', hc.ne']; ring

private lemma hasDerivAt_liouvilleE (a b : ℝ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) (hQ : liouvilleQ a b n r ≠ 0) :
    HasDerivAt (liouvilleE a b n)
      (-(liouvilleQ' a b r / liouvilleQ a b n r) *
        (liouvilleV' a b n r ^ 2 / liouvilleQ a b n r)) r := by
  have hV := (hasDerivAt_liouvilleV a b n hr).fun_pow 2
  have hV'2 := (hasDerivAt_liouvilleV' a b n hr).fun_pow 2
  refine (hV.fun_add (hV'2.fun_div (hasDerivAt_liouvilleQ a b n hr) hQ)).congr_deriv ?_
  field_simp [hQ]; ring

private lemma hasDerivAt_liouvilleK (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (liouvilleK a b n)
      ((|1 / 4 - a ^ 2| / (n : ℝ) ^ 2) * (Real.cos r / Real.sin r ^ 3) +
        (|1 / 4 - b ^ 2| / (n : ℝ) ^ 2) * (Real.sin r / Real.cos r ^ 3)) r := by
  have hs := sin_pos_of_mem_Ioo hr
  have hc := cos_pos_of_mem_Ioo hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin r * Real.cos r) r := by
    simpa [mul_comm] using (Real.hasDerivAt_sin r).fun_pow 2
  have hc2 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) (-(2 * Real.cos r * Real.sin r)) r := by
    simpa [mul_comm] using (Real.hasDerivAt_cos r).fun_pow 2
  have h1 := ((hs2.inv (pow_ne_zero 2 hs.ne')).const_mul
    (-(|1 / 4 - a ^ 2| / (2 * (n : ℝ) ^ 2)))).add
    ((hc2.inv (pow_ne_zero 2 hc.ne')).const_mul (|1 / 4 - b ^ 2| / (2 * (n : ℝ) ^ 2)))
  refine h1.congr_deriv ?_
  field_simp [hs.ne', hc.ne', hn_pos.ne']

private lemma trig_sq_term_le {a b x s : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs_lo : 2 * (|a| + |b| + 2) / n ≤ s) (hx : x = a ∨ x = b) :
    (|1 / 4 - x ^ 2| / (2 * (n : ℝ) ^ 2)) / s ^ 2 ≤ 1 / 8 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx_sq : |1 / 4 - x ^ 2| ≤ (|a| + |b| + 2) ^ 2 := by
    have h1 : |1 / 4 - x ^ 2| ≤ 1 / 4 + x ^ 2 :=
      calc |1 / 4 - x ^ 2| ≤ |1 / 4| + |x ^ 2| := abs_sub _ _
        _ = 1 / 4 + x ^ 2 := by rw [abs_of_nonneg (by norm_num), abs_sq]
    have hx_le : x ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rcases hx with hxa | hxb <;> [rw [hxa]; rw [hxb]] <;>
        linarith [sq_nonneg a, sq_nonneg b]
    nlinarith [h1, hx_le, abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  have hs_sq : 4 * (|a| + |b| + 2) ^ 2 / (n : ℝ) ^ 2 ≤ s ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hs_lo 2
    linarith [show (2 * (|a| + |b| + 2) / (n : ℝ)) ^ 2 =
      4 * (|a| + |b| + 2) ^ 2 / (n : ℝ) ^ 2 by ring]
  calc (|1 / 4 - x ^ 2| / (2 * (n : ℝ) ^ 2)) / s ^ 2 ≤
        ((|a| + |b| + 2) ^ 2 / (2 * (n : ℝ) ^ 2)) /
          (4 * (|a| + |b| + 2) ^ 2 / (n : ℝ) ^ 2) := by gcongr
    _ = 1 / 8 := by
        have hne : |a| + |b| + 2 ≠ 0 := by positivity
        field_simp [hne, hn_pos.ne']; norm_num

private lemma neg_sq_le_trig_div {a b x s : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs_pos : 0 < s) (hs_lo : 2 * (|a| + |b| + 2) / n ≤ s) (hx : x = a ∨ x = b) :
    -(n : ℝ) ^ 2 ≤ (1 / 4 - x ^ 2) / s ^ 2 := by
  have hle := trig_sq_term_le hn hs_lo hx
  have habs : |(1 / 4 - x ^ 2) / s ^ 2| ≤ (n : ℝ) ^ 2 / 4 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hs_pos)]
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)] at hle
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]
    linarith
  linarith [neg_abs_le ((1 / 4 - x ^ 2) / s ^ 2), sq_nonneg (n : ℝ)]

private lemma liouvilleQ_lower_bound {a b : ℝ} (ha : -1 / 2 < a) (hb : -1 / 2 ≤ b) {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} (hr_lo : Real.pi * (|a| + |b| + 2) / n ≤ r)
    (hr_lt : r < Real.pi / 2)
    (hr_hi : b = -1 / 2 ∨ r ≤ Real.pi / 2 - Real.pi * (|a| + |b| + 2) / n) :
    2 * (n : ℝ) ^ 2 ≤ liouvilleQ a b n r := by
  let c1 : ℝ := Real.pi * (|a| + |b| + 2)
  have hc1 : 0 < c1 := mul_pos Real.pi_pos (by positivity)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos hc1 hn_pos) hr_lo
  have hsin_lo : 2 * (|a| + |b| + 2) / n ≤ Real.sin r := by
    calc 2 * (|a| + |b| + 2) / n = 2 / Real.pi * (c1 / n) := by
          dsimp [c1]; field_simp [Real.pi_pos.ne']
      _ ≤ 2 / Real.pi * r := by gcongr
      _ ≤ Real.sin r := Real.mul_le_sin (x := r) hr0.le hr_lt.le
  have ha_term : -(n : ℝ) ^ 2 ≤ (1 / 4 - a ^ 2) / Real.sin r ^ 2 :=
    neg_sq_le_trig_div hn (sin_pos_of_mem_Ioo ⟨hr0, hr_lt⟩) hsin_lo (Or.inl rfl)
  have hb_term : -(n : ℝ) ^ 2 ≤ (1 / 4 - b ^ 2) / Real.cos r ^ 2 := by
    rcases hr_hi with rfl | hr_sub
    · norm_num
    · have hcos_lo : 2 * (|a| + |b| + 2) / n ≤ Real.cos r := by
        rw [← Real.sin_pi_div_two_sub]
        calc 2 * (|a| + |b| + 2) / n = 2 / Real.pi * (c1 / n) := by
              dsimp [c1]; field_simp [Real.pi_pos.ne']
          _ ≤ 2 / Real.pi * (Real.pi / 2 - r) := by gcongr; dsimp [c1]; linarith
          _ ≤ Real.sin (Real.pi / 2 - r) :=
              Real.mul_le_sin (x := Real.pi / 2 - r) (by linarith) (by linarith)
      exact neg_sq_le_trig_div hn (cos_pos_of_mem_Ioo ⟨hr0, hr_lt⟩) hcos_lo (Or.inr rfl)
  have hmain : 4 * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) + a + b + 1) ^ 2 := by
    have : 2 * (n : ℝ) ≤ 2 * (n : ℝ) + a + b + 1 := by linarith
    nlinarith
  dsimp [liouvilleQ]; linarith

private lemma liouville_gronwall_interval {a b : ℝ} (ha : -1 / 2 < a) (hb : -1 / 2 ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {L R r0 : ℝ} (hL_lo : Real.pi * (|a| + |b| + 2) / n ≤ L)
    (hR_lt : R < Real.pi / 2)
    (hR_hi : b = -1 / 2 ∨ R ≤ Real.pi / 2 - Real.pi * (|a| + |b| + 2) / n)
    (hr0 : r0 ∈ Set.Icc L R) :
    ∀ r ∈ Set.Icc L R,
      (r ≤ r0 → liouvilleE a b n r ≤
        liouvilleE a b n r0 * Real.exp (liouvilleK a b n r0 - liouvilleK a b n r)) ∧
      (r0 ≤ r → liouvilleE a b n r ≤
        liouvilleE a b n r0 * Real.exp (liouvilleK a b n r - liouvilleK a b n r0)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : 0 < L := lt_of_lt_of_le
    (div_pos (mul_pos Real.pi_pos (by positivity)) hn_pos) hL_lo
  have hIcc_sub : ∀ r ∈ Set.Icc L R, r ∈ Set.Ioo 0 (Real.pi / 2) := fun r hr ↦
    ⟨lt_of_lt_of_le hL_pos hr.1, lt_of_le_of_lt hr.2 hR_lt⟩
  have hQ_lb : ∀ r ∈ Set.Icc L R, 2 * (n : ℝ) ^ 2 ≤ liouvilleQ a b n r := fun r hr ↦
    liouvilleQ_lower_bound ha hb hn (le_trans hL_lo hr.1) (lt_of_le_of_lt hr.2 hR_lt)
      (hR_hi.elim Or.inl fun h ↦ Or.inr (le_trans hr.2 h))
  have hQ_pos : ∀ r ∈ Set.Icc L R, 0 < liouvilleQ a b n r := fun r hr ↦
    lt_of_lt_of_le (by positivity) (hQ_lb r hr)
  let Kp : ℝ → ℝ := fun r ↦
    (|1 / 4 - a ^ 2| / (n : ℝ) ^ 2) * (Real.cos r / Real.sin r ^ 3) +
      (|1 / 4 - b ^ 2| / (n : ℝ) ^ 2) * (Real.sin r / Real.cos r ^ 3)
  have hbound_deriv : ∀ r ∈ Set.Icc L R,
      |-(liouvilleQ' a b r / liouvilleQ a b n r) *
          (liouvilleV' a b n r ^ 2 / liouvilleQ a b n r)| ≤ Kp r * liouvilleE a b n r := by
    intro r hr
    have hrm := hIcc_sub r hr
    have hs := sin_pos_of_mem_Ioo hrm
    have hc := cos_pos_of_mem_Ioo hrm
    have hQp := hQ_pos r hr
    have hQ2 := hQ_lb r hr
    have hVq : liouvilleV' a b n r ^ 2 / liouvilleQ a b n r ≤ liouvilleE a b n r := by
      dsimp [liouvilleE]; linarith [sq_nonneg (liouvilleV a b n r)]
    have hVq_nn : 0 ≤ liouvilleV' a b n r ^ 2 / liouvilleQ a b n r :=
      div_nonneg (sq_nonneg _) hQp.le
    have hQ'abs : |liouvilleQ' a b r| ≤
        2 * |1 / 4 - a ^ 2| * (Real.cos r / Real.sin r ^ 3) +
          2 * |1 / 4 - b ^ 2| * (Real.sin r / Real.cos r ^ 3) := by
      dsimp [liouvilleQ']
      calc |-2 * (1 / 4 - a ^ 2) * Real.cos r / Real.sin r ^ 3 +
            2 * (1 / 4 - b ^ 2) * Real.sin r / Real.cos r ^ 3| ≤
            |-2 * (1 / 4 - a ^ 2) * Real.cos r / Real.sin r ^ 3| +
              |2 * (1 / 4 - b ^ 2) * Real.sin r / Real.cos r ^ 3| := abs_add_le _ _
        _ = _ := by
            rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc, abs_of_pos hs,
              abs_of_pos (pow_pos hs 3), abs_of_pos (pow_pos hc 3)]
            ring
    have hratio : |liouvilleQ' a b r / liouvilleQ a b n r| ≤ Kp r := by
      rw [abs_div, abs_of_pos hQp]
      calc |liouvilleQ' a b r| / liouvilleQ a b n r ≤
            (2 * |1 / 4 - a ^ 2| * (Real.cos r / Real.sin r ^ 3) +
              2 * |1 / 4 - b ^ 2| * (Real.sin r / Real.cos r ^ 3)) / (2 * (n : ℝ) ^ 2) := by gcongr
        _ = Kp r := by dsimp [Kp]; field_simp [hn_pos.ne']
    rw [abs_mul, abs_neg, abs_of_nonneg hVq_nn]
    exact mul_le_mul hratio hVq hVq_nn (by positivity)
  let F : ℝ → ℝ := fun r ↦ liouvilleE a b n r * Real.exp (liouvilleK a b n r)
  let G : ℝ → ℝ := fun r ↦ liouvilleE a b n r * Real.exp (-liouvilleK a b n r)
  have hF_deriv : ∀ r ∈ Set.Icc L R, HasDerivAt F
      ((-(liouvilleQ' a b r / liouvilleQ a b n r) *
          (liouvilleV' a b n r ^ 2 / liouvilleQ a b n r) + Kp r * liouvilleE a b n r) *
        Real.exp (liouvilleK a b n r)) r := fun r hr ↦
    ((hasDerivAt_liouvilleE a b n (hIcc_sub r hr) (hQ_pos r hr).ne').mul
      (hasDerivAt_liouvilleK a b hn (hIcc_sub r hr)).exp).congr_deriv (by dsimp [Kp]; ring)
  have hG_deriv : ∀ r ∈ Set.Icc L R, HasDerivAt G
      ((-(liouvilleQ' a b r / liouvilleQ a b n r) *
          (liouvilleV' a b n r ^ 2 / liouvilleQ a b n r) - Kp r * liouvilleE a b n r) *
        Real.exp (-liouvilleK a b n r)) r := fun r hr ↦
    ((hasDerivAt_liouvilleE a b n (hIcc_sub r hr) (hQ_pos r hr).ne').mul
      (hasDerivAt_liouvilleK a b hn (hIcc_sub r hr)).neg.exp).congr_deriv
      (by dsimp [Kp]; simp; ring)
  have hF_mono : MonotoneOn F (Set.Icc L R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc L R)
      (fun r hr ↦ (hF_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hF_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' := interior_subset hr; rw [(hF_deriv r hr').deriv]
    exact mul_nonneg (by linarith [(abs_le.mp (hbound_deriv r hr')).1]) (Real.exp_pos _).le
  have hG_anti : AntitoneOn G (Set.Icc L R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc L R)
      (fun r hr ↦ (hG_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hG_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' := interior_subset hr; rw [(hG_deriv r hr').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hbound_deriv r hr')).2])
      (Real.exp_pos _).le
  intro r hr
  refine ⟨fun hrr0 ↦ ?_, fun hr0r ↦ ?_⟩
  · calc liouvilleE a b n r = F r * Real.exp (-liouvilleK a b n r) := by
          dsimp [F]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ F r0 * Real.exp (-liouvilleK a b n r) := by gcongr; exact hF_mono hr hr0 hrr0
      _ = liouvilleE a b n r0 * Real.exp (liouvilleK a b n r0 - liouvilleK a b n r) := by
          dsimp [F]; rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  · calc liouvilleE a b n r = G r * Real.exp (liouvilleK a b n r) := by
          dsimp [G]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ G r0 * Real.exp (liouvilleK a b n r) := by gcongr; exact hG_anti hr0 hr hr0r
      _ = liouvilleE a b n r0 * Real.exp (liouvilleK a b n r - liouvilleK a b n r0) := by
          dsimp [G]; rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma liouvilleE_mid_point {a b : ℝ} (ha : -1 / 2 < a) (hb : -1 / 2 ≤ b)
    (C_L2 : ℝ) (hCL2 : 0 < C_L2)
    (hL2 : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b * ((jacobiPoly ℝ a b n).eval x) ^ 2 ≤
        C_L2 * (n : ℝ) ^ (-(1 : ℝ))) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ n : ℕ, 1 ≤ n →
      Real.pi * (|a| + |b| + 2) / n ≤ Real.pi / 12 →
      ∃ r0 ∈ Set.Icc (Real.pi / 6) (Real.pi / 3),
        liouvilleE a b n r0 ≤ C_E * (n : ℝ) ^ (-(1 : ℝ)) := by
  let C_Q : ℝ := (2 + |a + b + 1|) ^ 2 + 36 * |1 / 4 - a ^ 2| + 36 * |1 / 4 - b ^ 2|
  let C_V : ℝ := 2 ^ (-(a + b + 2)) * C_L2
  let C_int : ℝ := (10 + C_Q) * C_V
  refine ⟨6 / Real.pi * C_int, by positivity, fun n hn hsmall ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let L0 : ℝ := Real.pi / 12
  let R0 : ℝ := 5 * Real.pi / 12
  have hL0R0 : L0 ≤ R0 := by dsimp [L0, R0]; linarith [Real.pi_pos]
  have hIcc_Ioo : ∀ r ∈ Set.Icc L0 R0, r ∈ Set.Ioo 0 (Real.pi / 2) := fun r hr ↦
    ⟨lt_of_lt_of_le (by dsimp [L0]; positivity) hr.1,
      lt_of_le_of_lt hr.2 (by dsimp [R0]; linarith [Real.pi_pos])⟩
  have hQ_lb : ∀ r ∈ Set.Icc L0 R0, 2 * (n : ℝ) ^ 2 ≤ liouvilleQ a b n r := fun r hr ↦
    liouvilleQ_lower_bound ha hb hn (le_trans hsmall hr.1) (hIcc_Ioo r hr).2
      (Or.inr (by dsimp [R0] at hr ⊢; linarith [hr.2, hsmall]))
  have hQ_ub : ∀ r ∈ Set.Icc L0 R0, liouvilleQ a b n r ≤ C_Q * (n : ℝ) ^ 2 := fun r hr ↦ by
    have hrm := hIcc_Ioo r hr
    have hsin : 1 / 6 ≤ Real.sin r := by
      calc (1 / 6 : ℝ) = 2 / Real.pi * L0 := by dsimp [L0]; field_simp [Real.pi_pos.ne']; norm_num
        _ ≤ 2 / Real.pi * r := by gcongr; exact hr.1
        _ ≤ Real.sin r := Real.mul_le_sin (x := r) hrm.1.le hrm.2.le
    have hcos : 1 / 6 ≤ Real.cos r := by
      rw [← Real.sin_pi_div_two_sub]
      calc (1 / 6 : ℝ) = 2 / Real.pi * L0 := by dsimp [L0]; field_simp [Real.pi_pos.ne']; norm_num
        _ ≤ 2 / Real.pi * (Real.pi / 2 - r) := by
            gcongr; dsimp [L0, R0] at hr ⊢; linarith [hr.2]
        _ ≤ Real.sin (Real.pi / 2 - r) :=
            Real.mul_le_sin (x := Real.pi / 2 - r) (by linarith [hrm.2]) (by linarith [hrm.1])
    have hlin_ub : 2 * (n : ℝ) + a + b + 1 ≤ (2 + |a + b + 1|) * (n : ℝ) := by
      nlinarith [le_abs_self (a + b + 1)]
    have hsq1 : (2 * (n : ℝ) + a + b + 1) ^ 2 ≤ (2 + |a + b + 1|) ^ 2 * (n : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) hlin_ub 2
      linarith [show ((2 + |a + b + 1|) * (n : ℝ)) ^ 2 =
        (2 + |a + b + 1|) ^ 2 * (n : ℝ) ^ 2 by ring]
    have ha_ub : (1 / 4 - a ^ 2) / Real.sin r ^ 2 ≤ 36 * |1 / 4 - a ^ 2| * (n : ℝ) ^ 2 := by
      have hs_sq : 1 / 36 ≤ Real.sin r ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hsin 2; norm_num at h ⊢; exact h
      calc (1 / 4 - a ^ 2) / Real.sin r ^ 2 ≤ |1 / 4 - a ^ 2| / (1 / 36) :=
            div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hs_sq
        _ = 36 * |1 / 4 - a ^ 2| * 1 := by ring
        _ ≤ 36 * |1 / 4 - a ^ 2| * (n : ℝ) ^ 2 := by gcongr; nlinarith
    have hb_ub : (1 / 4 - b ^ 2) / Real.cos r ^ 2 ≤ 36 * |1 / 4 - b ^ 2| * (n : ℝ) ^ 2 := by
      have hc_sq : 1 / 36 ≤ Real.cos r ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hcos 2; norm_num at h ⊢; exact h
      calc (1 / 4 - b ^ 2) / Real.cos r ^ 2 ≤ |1 / 4 - b ^ 2| / (1 / 36) :=
            div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hc_sq
        _ = 36 * |1 / 4 - b ^ 2| * 1 := by ring
        _ ≤ 36 * |1 / 4 - b ^ 2| * (n : ℝ) ^ 2 := by gcongr; nlinarith
    dsimp [liouvilleQ, C_Q]; linarith
  have hV_int_ub : ∫ r in L0..R0, liouvilleV a b n r ^ 2 ≤ C_V * (n : ℝ) ^ (-(1 : ℝ)) := by
    let g : ℝ → ℝ := fun x ↦ (1 - x) ^ a * (1 + x) ^ b * ((jacobiPoly ℝ a b n).eval x) ^ 2
    let f : ℝ → ℝ := fun r ↦ Real.cos (2 * r)
    let f' : ℝ → ℝ := fun r ↦ -2 * Real.sin (2 * r)
    have hf'_cont : ContinuousOn f' (Set.uIcc L0 R0) :=
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    have himage : ∀ x ∈ f '' Set.uIcc L0 R0, x ∈ Set.Ioo (-1 : ℝ) 1 := by
      rintro x ⟨r, hr, rfl⟩
      rw [Set.uIcc_of_le hL0R0] at hr
      have hr2_lo : Real.pi / 6 ≤ 2 * r := by dsimp [L0] at hr; linarith [hr.1]
      have hr2_hi : 2 * r ≤ 5 * Real.pi / 6 := by dsimp [R0] at hr; linarith [hr.2]
      refine ⟨?_, ?_⟩
      · rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [Real.pi_pos])
      · rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hg_cont : ContinuousOn g (f '' Set.uIcc L0 R0) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
        Or.inl (sub_pos.mpr (himage x hx).2).ne').mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
          Or.inl (by change 1 + x ≠ 0; linarith [(himage x hx).1]))).mul
        ((Polynomial.continuous (jacobiPoly ℝ a b n)).pow 2).continuousOn
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (fun r _ ↦ hasDerivAt_cos_two_mul r) hf'_cont hg_cont
    have hrew : ∀ r ∈ Set.Icc L0 R0,
        liouvilleV a b n r ^ 2 = -2 ^ (-(a + b + 2)) * ((g ∘ f) r * f' r) := fun r hr ↦ by
      have hrm := hIcc_Ioo r hr
      have hs := sin_pos_of_mem_Ioo hrm
      have hc := cos_pos_of_mem_Ioo hrm
      have h1s : (1 - Real.cos (2 * r)) ^ a = 2 ^ a * Real.sin r ^ (2 * a) := by
        rw [show 1 - Real.cos (2 * r) = 2 * Real.sin r ^ 2 by
          linarith [Real.cos_two_mul r, Real.sin_sq_add_cos_sq r],
          Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two (Real.sin r),
          ← Real.rpow_mul hs.le, mul_comm (2 : ℝ) a]
      have h1c : (1 + Real.cos (2 * r)) ^ b = 2 ^ b * Real.cos r ^ (2 * b) := by
        rw [show 1 + Real.cos (2 * r) = 2 * Real.cos r ^ 2 by linarith [Real.cos_two_mul r],
          Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two (Real.cos r),
          ← Real.rpow_mul hc.le, mul_comm (2 : ℝ) b]
      have h2s : (Real.sin r ^ (a + 1 / 2)) ^ 2 = Real.sin r ^ (2 * a) * Real.sin r := by
        rw [← Real.rpow_two (Real.sin r ^ _), ← Real.rpow_mul hs.le,
          show (a + 1 / 2) * 2 = 2 * a + 1 by ring, Real.rpow_add hs, Real.rpow_one]
      have h2c : (Real.cos r ^ (b + 1 / 2)) ^ 2 = Real.cos r ^ (2 * b) * Real.cos r := by
        rw [← Real.rpow_two (Real.cos r ^ _), ← Real.rpow_mul hc.le,
          show (b + 1 / 2) * 2 = 2 * b + 1 by ring, Real.rpow_add hc, Real.rpow_one]
      have h2p : 2 ^ (-(a + b + 2)) * (2 ^ a * 2 ^ b * 4) = (1 : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring_nf; rw [Real.rpow_zero]
      dsimp [Function.comp, g, f, f', liouvilleV, liouvilleA]
      rw [mul_pow, mul_pow, h2s, h2c, h1s, h1c, Real.sin_two_mul r]
      linear_combination
        -(Real.sin r ^ (2 * a) * Real.sin r * (Real.cos r ^ (2 * b) * Real.cos r) *
          ((jacobiPoly ℝ a b n).eval (Real.cos (2 * r))) ^ 2) * h2p
    have hV_int_eq : ∫ r in L0..R0, liouvilleV a b n r ^ 2 =
        2 ^ (-(a + b + 2)) * ∫ x in (f R0)..(f L0), g x := by
      have hcongr : ∫ r in L0..R0, liouvilleV a b n r ^ 2 =
          ∫ r in L0..R0, -2 ^ (-(a + b + 2)) * ((g ∘ f) r * f' r) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [Set.uIcc_of_le hL0R0] at hr; exact hrew r hr
      rw [hcongr, intervalIntegral.integral_const_mul, hcomp, intervalIntegral.integral_symm]; ring
    have hf_bounds : -1 ≤ f R0 ∧ f R0 ≤ f L0 ∧ f L0 ≤ 1 :=
      ⟨Real.neg_one_le_cos _, Real.strictAntiOn_cos.antitoneOn
        ⟨by dsimp [L0]; linarith [Real.pi_pos], by dsimp [L0]; linarith [Real.pi_pos]⟩
        ⟨by dsimp [R0]; linarith [Real.pi_pos], by dsimp [R0]; linarith [Real.pi_pos]⟩
        (by dsimp [L0, R0]; linarith [Real.pi_pos]), Real.cos_le_one _⟩
    have hg_int_full : IntervalIntegrable g MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
        ((Polynomial.continuous (jacobiPoly ℝ a b n)).pow 2).continuousOn
    have hsub_int : ∫ x in (f R0)..(f L0), g x ≤ ∫ x in (-1 : ℝ)..1, g x :=
      intervalIntegral.integral_mono_interval hf_bounds.1 hf_bounds.2.1 hf_bounds.2.2
        ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (by linarith [hx.2]) _)
            (Real.rpow_nonneg (by linarith [hx.1]) _)) (sq_nonneg _))) hg_int_full
    rw [hV_int_eq]
    calc 2 ^ (-(a + b + 2)) * ∫ x in (f R0)..(f L0), g x ≤
          2 ^ (-(a + b + 2)) * ∫ x in (-1 : ℝ)..1, g x := by gcongr
      _ ≤ 2 ^ (-(a + b + 2)) * (C_L2 * (n : ℝ) ^ (-(1 : ℝ))) := by gcongr; exact hL2 n hn
      _ = C_V * (n : ℝ) ^ (-(1 : ℝ)) := by dsimp [C_V]; ring
  let φ : ℝ → ℝ := fun r ↦ Real.sin (3 * (r - L0)) ^ 2
  let φ' : ℝ → ℝ := fun r ↦ 3 * Real.sin (6 * (r - L0))
  let φ'' : ℝ → ℝ := fun r ↦ 18 * Real.cos (6 * (r - L0))
  have hlin3 : ∀ r, HasDerivAt (fun t ↦ 3 * (t - L0)) 3 r := fun r ↦
    (((hasDerivAt_id r).fun_sub (hasDerivAt_const r L0)).const_mul 3).congr_deriv (by ring)
  have hlin6 : ∀ r, HasDerivAt (fun t ↦ 6 * (t - L0)) 6 r := fun r ↦
    (((hasDerivAt_id r).fun_sub (hasDerivAt_const r L0)).const_mul 6).congr_deriv (by ring)
  have hφ_deriv : ∀ r, HasDerivAt φ (φ' r) r := fun r ↦ by
    have hs := (Real.hasDerivAt_sin (3 * (r - L0))).comp r (hlin3 r)
    have hp : HasDerivAt (fun t ↦ Real.sin (3 * (t - L0)) ^ 2)
        (2 * Real.sin (3 * (r - L0)) * (Real.cos (3 * (r - L0)) * 3)) r :=
      (hs.fun_pow 2).congr_deriv (by simp only [Function.comp_apply]; ring)
    refine hp.congr_deriv ?_
    dsimp [φ']; rw [show 6 * (r - L0) = 2 * (3 * (r - L0)) by ring, Real.sin_two_mul]; ring
  have hφ'_deriv : ∀ r, HasDerivAt φ' (φ'' r) r := fun r ↦ by
    have hc := ((Real.hasDerivAt_sin (6 * (r - L0))).comp r (hlin6 r)).const_mul 3
    exact hc.congr_deriv (by dsimp [φ'']; ring)
  have hφ_L0 : φ L0 = 0 := by simp [φ]
  have hφ_R0 : φ R0 = 0 := by simp [φ, show 3 * (R0 - L0) = Real.pi by dsimp [L0, R0]; ring]
  have hφ'_L0 : φ' L0 = 0 := by simp [φ']
  have hφ'_R0 : φ' R0 = 0 := by simp [φ', show 6 * (R0 - L0) = 2 * Real.pi by dsimp [L0, R0]; ring]
  have hV_cont : ContinuousOn (liouvilleV a b n) (Set.Icc L0 R0) := fun r hr ↦
    (hasDerivAt_liouvilleV a b n (hIcc_Ioo r hr)).continuousAt.continuousWithinAt
  have hV'_cont : ContinuousOn (liouvilleV' a b n) (Set.Icc L0 R0) := fun r hr ↦
    (hasDerivAt_liouvilleV' a b n (hIcc_Ioo r hr)).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn (liouvilleQ a b n) (Set.Icc L0 R0) := fun r hr ↦
    (hasDerivAt_liouvilleQ a b n (hIcc_Ioo r hr)).continuousAt.continuousWithinAt
  have hφ_cont : Continuous φ :=
    (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).pow 2
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hφ''_cont : Continuous φ'' :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hibp1 : ∫ r in L0..R0, φ r * liouvilleV' a b n r ^ 2 =
      ∫ r in L0..R0, (-φ' r * (liouvilleV a b n r * liouvilleV' a b n r) +
        φ r * liouvilleQ a b n r * liouvilleV a b n r ^ 2) := by
    let u1 : ℝ → ℝ := fun r ↦ φ r * liouvilleV' a b n r
    let u1' : ℝ → ℝ := fun r ↦
      φ' r * liouvilleV' a b n r - φ r * liouvilleQ a b n r * liouvilleV a b n r
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := u1) (v := liouvilleV a b n) (u' := u1') (v' := liouvilleV' a b n)
      (by rw [Set.uIcc_of_le hL0R0]; exact hφ_cont.continuousOn.mul hV'_cont)
      (by rwa [Set.uIcc_of_le hL0R0])
      (fun r hr ↦ by
        rw [min_eq_left hL0R0, max_eq_right hL0R0] at hr
        exact ((hφ_deriv r).fun_mul (hasDerivAt_liouvilleV' a b n
          (hIcc_Ioo r ⟨hr.1.le, hr.2.le⟩))).congr_deriv (by dsimp [u1']; ring))
      (fun r hr ↦ by
        rw [min_eq_left hL0R0, max_eq_right hL0R0] at hr
        exact hasDerivAt_liouvilleV a b n (hIcc_Ioo r ⟨hr.1.le, hr.2.le⟩))
      (((hφ'_cont.continuousOn.mul hV'_cont).sub
        ((hφ_cont.continuousOn.mul hQ_cont).mul hV_cont)).intervalIntegrable_of_Icc hL0R0)
      (hV'_cont.intervalIntegrable_of_Icc hL0R0)
    have hu1_L0 : u1 L0 = 0 := by simp [u1, hφ_L0]
    have hu1_R0 : u1 R0 = 0 := by simp [u1, hφ_R0]
    simp only [hu1_L0, hu1_R0, zero_mul, sub_self, zero_sub] at hibp
    change ∫ r in L0..R0, φ r * liouvilleV' a b n r ^ 2 = _
    have hL : ∫ r in L0..R0, φ r * liouvilleV' a b n r ^ 2 =
        ∫ r in L0..R0, u1 r * liouvilleV' a b n r :=
      intervalIntegral.integral_congr fun r _ ↦ by dsimp [u1]; ring
    rw [hL, hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp [u1']; ring
  have hibp2 : ∫ r in L0..R0, φ' r * (liouvilleV a b n r * liouvilleV' a b n r) =
      ∫ r in L0..R0, -(1 / 2 : ℝ) * φ'' r * liouvilleV a b n r ^ 2 := by
    let v2 : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * liouvilleV a b n r ^ 2
    let v2' : ℝ → ℝ := fun r ↦ liouvilleV a b n r * liouvilleV' a b n r
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := φ') (v := v2) (u' := φ'') (v' := v2')
      hφ'_cont.continuousOn
      (by rw [Set.uIcc_of_le hL0R0]; exact continuousOn_const.mul (hV_cont.pow 2))
      (fun r _ ↦ hφ'_deriv r)
      (fun r hr ↦ by
        rw [min_eq_left hL0R0, max_eq_right hL0R0] at hr
        exact (((hasDerivAt_liouvilleV a b n (hIcc_Ioo r ⟨hr.1.le, hr.2.le⟩)).fun_pow
          2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [v2']; ring))
      (hφ''_cont.continuousOn.intervalIntegrable_of_Icc hL0R0)
      ((hV_cont.mul hV'_cont).intervalIntegrable_of_Icc hL0R0)
    simp only [hφ'_L0, hφ'_R0, zero_mul, sub_self, zero_sub] at hibp
    change ∫ r in L0..R0, φ' r * v2' r = _
    rw [hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp [v2]; ring
  have hphi_v'_ub : ∫ r in L0..R0, φ r * liouvilleV' a b n r ^ 2 ≤
      (9 + C_Q) * (n : ℝ) ^ 2 * (C_V * (n : ℝ) ^ (-(1 : ℝ))) := by
    have h1 : IntervalIntegrable
        (fun r ↦ -φ' r * (liouvilleV a b n r * liouvilleV' a b n r))
        MeasureTheory.volume L0 R0 :=
      ((hφ'_cont.continuousOn.neg).mul (hV_cont.mul hV'_cont)).intervalIntegrable_of_Icc hL0R0
    have h2 : IntervalIntegrable
        (fun r ↦ φ r * liouvilleQ a b n r * liouvilleV a b n r ^ 2)
        MeasureTheory.volume L0 R0 :=
      ((hφ_cont.continuousOn.mul hQ_cont).mul (hV_cont.pow 2)).intervalIntegrable_of_Icc hL0R0
    have hneg : ∫ r in L0..R0, -φ' r * (liouvilleV a b n r * liouvilleV' a b n r) =
        -(∫ r in L0..R0, φ' r * (liouvilleV a b n r * liouvilleV' a b n r)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext r; ring
    have hphi_v'_eq : ∫ r in L0..R0, φ r * liouvilleV' a b n r ^ 2 =
        ∫ r in L0..R0, ((1 / 2 : ℝ) * φ'' r + φ r * liouvilleQ a b n r) *
          liouvilleV a b n r ^ 2 := by
      rw [hibp1, intervalIntegral.integral_add h1 h2, hneg, hibp2, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_add]
      · congr 1; ext r; ring
      · exact ((continuousOn_const.mul hφ''_cont.continuousOn).mul
          (hV_cont.pow 2)).neg.intervalIntegrable_of_Icc hL0R0
      · exact h2
    have hmono := intervalIntegral.integral_mono_on hL0R0
      (((((continuousOn_const (c := (1 / 2 : ℝ))).mul hφ''_cont.continuousOn).add
        (hφ_cont.continuousOn.mul hQ_cont)).mul
        (hV_cont.pow 2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL0R0)
      (((continuousOn_const (c := (9 + C_Q) * (n : ℝ) ^ 2)).mul
        (hV_cont.pow 2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL0R0) fun r hr ↦ by
        have hφ''_le : (1 / 2 : ℝ) * φ'' r ≤ 9 * (n : ℝ) ^ 2 := by
          dsimp [φ'']; nlinarith [Real.cos_le_one (6 * (r - L0))]
        have hQ_nn : 0 ≤ liouvilleQ a b n r := le_trans (by positivity) (hQ_lb r hr)
        have h1' : φ r * liouvilleQ a b n r ≤ 1 * (C_Q * (n : ℝ) ^ 2) :=
          mul_le_mul (Real.sin_sq_le_one _) (hQ_ub r hr) hQ_nn zero_le_one
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        change (1 / 2 : ℝ) * φ'' r + φ r * liouvilleQ a b n r ≤ (9 + C_Q) * (n : ℝ) ^ 2
        linarith
    rw [hphi_v'_eq]
    calc ∫ r in L0..R0, ((1 / 2 : ℝ) * φ'' r + φ r * liouvilleQ a b n r) * liouvilleV a b n r ^ 2 ≤
          (9 + C_Q) * (n : ℝ) ^ 2 * ∫ r in L0..R0, liouvilleV a b n r ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            simpa [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] using hmono
      _ ≤ (9 + C_Q) * (n : ℝ) ^ 2 * (C_V * (n : ℝ) ^ (-(1 : ℝ))) := by gcongr
  let L1 : ℝ := Real.pi / 6
  let R1 : ℝ := Real.pi / 3
  have hL1R1 : L1 ≤ R1 := by dsimp [L1, R1]; linarith [Real.pi_pos]
  have hL0L1 : L0 ≤ L1 := by dsimp [L0, L1]; linarith [Real.pi_pos]
  have hR1R0 : R1 ≤ R0 := by dsimp [R0, R1]; linarith [Real.pi_pos]
  have hsub1 : Set.Icc L1 R1 ⊆ Set.Icc L0 R0 := Set.Icc_subset_Icc hL0L1 hR1R0
  have hv'2_mid_ub : ∫ r in L1..R1, liouvilleV' a b n r ^ 2 ≤
      2 * (9 + C_Q) * (n : ℝ) ^ 2 * (C_V * (n : ℝ) ^ (-(1 : ℝ))) := by
    have hv'_int_full : IntervalIntegrable
        (fun r ↦ φ r * liouvilleV' a b n r ^ 2) MeasureTheory.volume L0 R0 :=
      (hφ_cont.continuousOn.mul (hV'_cont.pow 2)).intervalIntegrable_of_Icc hL0R0
    have hphi_int_le := le_trans (intervalIntegral.integral_mono_interval hL0L1 hL1R1 hR1R0
      (Filter.Eventually.of_forall fun r ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hv'_int_full) hphi_v'_ub
    have hi2 : IntervalIntegrable
        (fun r ↦ φ r * liouvilleV' a b n r ^ 2) MeasureTheory.volume L1 R1 :=
      hv'_int_full.mono_set (by
        rw [Set.uIcc_of_le hL0R0, Set.uIcc_of_le hL1R1]; exact hsub1)
    have hi_half : IntervalIntegrable
        (fun r ↦ (1 / 2 : ℝ) * liouvilleV' a b n r ^ 2) MeasureTheory.volume L1 R1 :=
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul
        ((hV'_cont.mono hsub1).pow 2)).intervalIntegrable_of_Icc hL1R1
    have hmono := intervalIntegral.integral_mono_on hL1R1 hi_half hi2 fun r hr ↦ by
      have hcos_np : Real.cos (6 * (r - L0)) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le
          (by dsimp [L0, L1] at hr ⊢; linarith [hr.1])
          (by dsimp [L0, R1] at hr ⊢; linarith [hr.2])
      exact mul_le_mul_of_nonneg_right
        (by
          dsimp [φ]
          rw [Real.sin_sq_eq_half_sub, show 2 * (3 * (r - L0)) = 6 * (r - L0) by ring]
          linarith)
        (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono; linarith
  have hV_int_mid : ∫ r in L1..R1, liouvilleV a b n r ^ 2 ≤ C_V * (n : ℝ) ^ (-(1 : ℝ)) :=
    le_trans (intervalIntegral.integral_mono_interval hL0L1 hL1R1 hR1R0
      (Filter.Eventually.of_forall fun r ↦ sq_nonneg _)
      ((hV_cont.pow 2).intervalIntegrable_of_Icc hL0R0)) hV_int_ub
  have hVq_int_mid : ∫ r in L1..R1, liouvilleV' a b n r ^ 2 / liouvilleQ a b n r ≤
      (9 + C_Q) * C_V * (n : ℝ) ^ (-(1 : ℝ)) := by
    have hi_lhs : IntervalIntegrable
        (fun r ↦ liouvilleV' a b n r ^ 2 / liouvilleQ a b n r)
        MeasureTheory.volume L1 R1 :=
      (((hV'_cont.mono hsub1).pow 2).div (hQ_cont.mono hsub1)
        fun r hr ↦ (lt_of_lt_of_le (by positivity)
          (hQ_lb r (hsub1 hr))).ne').intervalIntegrable_of_Icc hL1R1
    have hi_rhs : IntervalIntegrable
        (fun r ↦ (2 * (n : ℝ) ^ 2)⁻¹ * liouvilleV' a b n r ^ 2)
        MeasureTheory.volume L1 R1 :=
      ((continuousOn_const (c := (2 * (n : ℝ) ^ 2)⁻¹)).mul
        ((hV'_cont.mono hsub1).pow 2)).intervalIntegrable_of_Icc hL1R1
    have hmono := intervalIntegral.integral_mono_on hL1R1 hi_lhs hi_rhs
      fun r hr ↦ by have hQ2 := hQ_lb r (hsub1 hr); rw [div_eq_mul_inv, mul_comm]; gcongr
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ∫ r in L1..R1, liouvilleV' a b n r ^ 2 / liouvilleQ a b n r ≤
          (2 * (n : ℝ) ^ 2)⁻¹ * ∫ r in L1..R1, liouvilleV' a b n r ^ 2 := hmono
      _ ≤ (2 * (n : ℝ) ^ 2)⁻¹ * (2 * (9 + C_Q) * (n : ℝ) ^ 2 * (C_V * (n : ℝ) ^ (-(1 : ℝ)))) := by
          gcongr
      _ = (9 + C_Q) * C_V * (n : ℝ) ^ (-(1 : ℝ)) := by field_simp [hn_pos.ne']
  have hE_int_ub : ∫ r in L1..R1, liouvilleE a b n r ≤ C_int * (n : ℝ) ^ (-(1 : ℝ)) := by
    have hiV : IntervalIntegrable (fun r ↦ liouvilleV a b n r ^ 2) MeasureTheory.volume L1 R1 :=
      ((hV_cont.mono hsub1).pow 2).intervalIntegrable_of_Icc hL1R1
    have hiVq : IntervalIntegrable
        (fun r ↦ liouvilleV' a b n r ^ 2 / liouvilleQ a b n r)
        MeasureTheory.volume L1 R1 :=
      (((hV'_cont.mono hsub1).pow 2).div (hQ_cont.mono hsub1)
        fun r hr ↦ (lt_of_lt_of_le (by positivity)
          (hQ_lb r (hsub1 hr))).ne').intervalIntegrable_of_Icc hL1R1
    rw [show (∫ r in L1..R1, liouvilleE a b n r) =
        ∫ r in L1..R1, liouvilleV a b n r ^ 2 +
          liouvilleV' a b n r ^ 2 / liouvilleQ a b n r by rfl,
      intervalIntegral.integral_add hiV hiVq]
    dsimp [C_int]; linarith
  have hE_cont : ContinuousOn (liouvilleE a b n) (Set.Icc L1 R1) := fun r hr ↦
    (hasDerivAt_liouvilleE a b n (hIcc_Ioo r (hsub1 hr))
      (lt_of_lt_of_le (by positivity) (hQ_lb r (hsub1 hr))).ne').continuousAt.continuousWithinAt
  obtain ⟨r0, hr0, hr0_min⟩ := isCompact_Icc.exists_isMinOn ⟨L1, le_rfl, hL1R1⟩ hE_cont
  refine ⟨r0, hr0, ?_⟩
  have hE_int_lb : (Real.pi / 6) * liouvilleE a b n r0 ≤ ∫ r in L1..R1, liouvilleE a b n r := by
    have hmono := intervalIntegral.integral_mono_on hL1R1
      (continuousOn_const.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL1R1)
      (hE_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL1R1) fun r hr ↦ hr0_min hr
    rwa [intervalIntegral.integral_const, smul_eq_mul,
      show R1 - L1 = Real.pi / 6 by dsimp [L1, R1]; ring] at hmono
  calc liouvilleE a b n r0 = 6 / Real.pi * ((Real.pi / 6) * liouvilleE a b n r0) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ 6 / Real.pi * ∫ r in L1..R1, liouvilleE a b n r := by gcongr
    _ ≤ 6 / Real.pi * (C_int * (n : ℝ) ^ (-(1 : ℝ))) := by gcongr
    _ = 6 / Real.pi * C_int * (n : ℝ) ^ (-(1 : ℝ)) := by ring

private lemma bernstein_edge_combine {p q s t C c1 : ℝ} {n : ℕ} (hn_pos : 0 < (n : ℝ))
    (hc1 : 0 < c1) (hp : -1 / 2 ≤ p) (hq : -1 / 2 ≤ q)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht_le : t ≤ c1 / n) {Pval : ℝ}
    (hP : |Pval| ≤ C * (n : ℝ) ^ q) :
    t ^ (q + 1 / 2) * s ^ (p + 1 / 2) * |Pval| ≤
      (c1 ^ (q + 1 / 2) * C) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have ht_pow : t ^ (q + 1 / 2) ≤ c1 ^ (q + 1 / 2) * (n : ℝ) ^ (-(q + 1 / 2)) := by
    calc t ^ (q + 1 / 2) ≤ (c1 / n) ^ (q + 1 / 2) := Real.rpow_le_rpow ht0 ht_le (by linarith)
      _ = c1 ^ (q + 1 / 2) * (n : ℝ) ^ (-(q + 1 / 2)) := by
          rw [Real.div_rpow hc1.le hn_pos.le, div_eq_mul_inv, Real.rpow_neg hn_pos.le]
  have hs_pow : s ^ (p + 1 / 2) ≤ 1 := Real.rpow_le_one hs0 hs1 (by linarith)
  have hcomb : (n : ℝ) ^ (-(q + 1 / 2)) * (n : ℝ) ^ q = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; ring_nf
  calc t ^ (q + 1 / 2) * s ^ (p + 1 / 2) * |Pval| ≤
        (c1 ^ (q + 1 / 2) * (n : ℝ) ^ (-(q + 1 / 2))) * 1 * (C * (n : ℝ) ^ q) :=
        mul_le_mul (mul_le_mul ht_pow hs_pow (Real.rpow_nonneg hs0 _) (by positivity))
          hP (abs_nonneg _) (by positivity)
    _ = (c1 ^ (q + 1 / 2) * C) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← hcomb]; ring

/-- Chow--Gatteschi--Wong Bernstein-type inequality for Jacobi polynomials: for
`-1/2 ≤ b ≤ a` with `-1/2 < a`, there exists `C > 0` such that for all `n ≥ 1` and
`r ∈ [0, π/2]`,
`sin r ^ (a + 1/2) * cos r ^ (b + 1/2) * |(jacobiPoly ℝ a b n).eval (cos (2 * r))| ≤
  C * n ^ (-1/2)`. -/
theorem jacobiPoly_bernstein_bound {a b : ℝ} (ha : -1 / 2 < a) (hb : -1 / 2 ≤ b) (hba : b ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      Real.sin r ^ (a + 1 / 2) * Real.cos r ^ (b + 1 / 2) *
        |(jacobiPoly ℝ a b n).eval (Real.cos (2 * r))| ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let c1 : ℝ := Real.pi * (|a| + |b| + 2)
  have hc1 : 0 < c1 := mul_pos Real.pi_pos (by positivity)
  obtain ⟨_, C_one, _, hC_one, h_one⟩ := eval_one_jacobiPoly_asymp (by linarith : -1 < a) b
  obtain ⟨_, C_mone, _, hC_mone, h_mone⟩ :=
    abs_eval_neg_one_jacobiPoly_asymp a (by linarith : -1 < b)
  obtain ⟨_, C_L2, _, hC_L2, hL2⟩ := integral_jacobiPoly_sq_asymp (by linarith : -1 < a)
    (by linarith : -1 < b)
  obtain ⟨C_E, hCE, hmid⟩ := liouvilleE_mid_point ha hb C_L2 hC_L2 fun n hn ↦ (hL2 n hn).2
  let K_left_exp : ℝ := 1 + 5 * |1 / 4 - b ^ 2|
  let K_right_exp : ℝ := 1 + 5 * |1 / 4 - a ^ 2|
  let C_int_bound : ℝ := Real.sqrt (C_E * Real.exp (max K_left_exp K_right_exp))
  let C_L_bound : ℝ := c1 ^ (a + 1 / 2) * C_one
  let C_R_bound : ℝ := c1 ^ (b + 1 / 2) * C_mone
  have hCL_pos : 0 < C_L_bound := mul_pos (Real.rpow_pos_of_pos hc1 _) hC_one
  have hCR_pos : 0 < C_R_bound := mul_pos (Real.rpow_pos_of_pos hc1 _) hC_mone
  have hCint_pos : 0 < C_int_bound := Real.sqrt_pos.mpr (mul_pos hCE (Real.exp_pos _))
  obtain ⟨N1, hN1⟩ := exists_nat_gt (12 * c1 / Real.pi)
  let bden : ℝ := if 2 * b + 1 = 0 then 1 else 2 * b + 1
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * c1 * Real.sqrt ((a + b + 1) / bden))
  let N0 : ℕ := max 1 (max N1 N2)
  have hN0_1 : 1 ≤ N0 := le_max_left _ _
  let g : ℕ → ℝ → ℝ := fun n r ↦
    Real.sin r ^ (a + 1 / 2) * Real.cos r ^ (b + 1 / 2) *
      |(jacobiPoly ℝ a b n).eval (Real.cos (2 * r))|
  have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Set.Icc 0 (Real.pi / 2)) := fun n ↦ by
    have hsin_c : ContinuousOn (fun r ↦ Real.sin r ^ (a + 1 / 2))
        (Set.Icc 0 (Real.pi / 2)) :=
      Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hcos_c : ContinuousOn (fun r ↦ Real.cos r ^ (b + 1 / 2)) (Set.Icc 0 (Real.pi / 2)) := by
      rcases hb.eq_or_lt with rfl | hb_lt
      · rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]; simp only [Real.rpow_zero]
        exact continuousOn_const
      · exact Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)
    exact (hsin_c.mul hcos_c).mul ((Polynomial.continuous (jacobiPoly ℝ a b n)).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).abs.continuousOn
  let S_fin : Finset ℕ := Finset.Ico 1 N0
  have hfin_exists : ∃ C_fin : ℝ, 0 < C_fin ∧
      ∀ n ∈ S_fin, ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        g n r ≤ C_fin * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsup : ∃ M : ℝ, 0 < M ∧ ∀ n ∈ S_fin, ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g n r ≤ M := by
      induction S_fin using Finset.induction with
      | empty => exact ⟨1, zero_lt_one, fun n hn ↦ by simp at hn⟩
      | @insert k s _ ih =>
        obtain ⟨M0, hM0_pos, hM0⟩ := ih
        obtain ⟨r_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
          ⟨0, le_rfl, by positivity⟩ (hg_cont k)
        refine ⟨max M0 (max 1 (g k r_max)), lt_of_lt_of_le hM0_pos (le_max_left _ _),
          fun n hn r hr ↦ ?_⟩
        rcases Finset.mem_insert.mp hn with rfl | hns
        · exact le_trans (hmax hr) (le_trans (le_max_right _ _) (le_max_right _ _))
        · exact le_trans (hM0 n hns r hr) (le_max_left _ _)
    obtain ⟨M, hM_pos, hM⟩ := hsup
    refine ⟨M * Real.sqrt N0, mul_pos hM_pos (Real.sqrt_pos.mpr (by exact_mod_cast hN0_1)),
      fun n hn r hr ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ico.mp hn).1
    have hrpow : Real.sqrt n * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc g n r ≤ M := hM n hn r hr
      _ = (M * Real.sqrt n) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hrpow, mul_one]
      _ ≤ (M * Real.sqrt N0) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr; exact_mod_cast (Finset.mem_Ico.mp hn).2.le
  obtain ⟨C_fin, hCfin_pos, hCfin⟩ := hfin_exists
  refine ⟨max C_fin (max C_int_bound (max C_L_bound C_R_bound)), by positivity, fun n hn r hr ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  rcases lt_or_ge n N0 with hn_lt | hn_ge
  · exact le_trans (hCfin n (Finset.mem_Ico.mpr ⟨hn, hn_lt⟩) r hr)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)
  have hN1_le : N1 ≤ N0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsmall : c1 / n ≤ Real.pi / 12 := by
    have h1 : 12 * c1 / Real.pi < n := lt_of_lt_of_le hN1 (by exact_mod_cast le_trans hN1_le hn_ge)
    rw [div_lt_iff₀ Real.pi_pos] at h1
    rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hsin_nn : 0 ≤ Real.sin r :=
    Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos r :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩
  have h_interior : ∀ t ∈ Set.Ico (c1 / n) (Real.pi / 2),
      (b = -1 / 2 ∨ t ≤ Real.pi / 2 - c1 / n) →
      g n t ≤ C_int_bound * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro t ht htb
    obtain ⟨r0, hr0, hr0_bound⟩ := hmid n hn hsmall
    let R_top : ℝ := if b = -1 / 2 then max (Real.pi / 3) t else Real.pi / 2 - c1 / n
    have hR_lt : R_top < Real.pi / 2 := by
      dsimp [R_top]; split_ifs
      · exact max_lt (by linarith [Real.pi_pos]) ht.2
      · linarith [div_pos hc1 hn_pos]
    have hR_hi : b = -1 / 2 ∨ R_top ≤ Real.pi / 2 - c1 / n := by
      dsimp [R_top]; split_ifs with hb_eq <;> [exact Or.inl hb_eq; exact Or.inr le_rfl]
    have hr0_mem : r0 ∈ Set.Icc (c1 / n) R_top :=
      ⟨le_trans hsmall (by linarith [hr0.1, Real.pi_pos]), by
        dsimp [R_top]; split_ifs <;> [exact le_trans hr0.2 (le_max_left _ _);
          linarith [hr0.2, hsmall, Real.pi_pos]]⟩
    have ht_mem : t ∈ Set.Icc (c1 / n) R_top := ⟨ht.1, by
      dsimp [R_top]
      split_ifs with hb_eq
      · exact le_max_right _ _
      · exact htb.resolve_left hb_eq⟩
    have hgron := liouville_gronwall_interval ha hb hn le_rfl hR_lt hR_hi hr0_mem t ht_mem
    have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le (div_pos hc1 hn_pos) ht.1, ht.2⟩
    have hsin_r0 : 1 / 3 ≤ Real.sin r0 := by
      calc (1 / 3 : ℝ) = 2 / Real.pi * (Real.pi / 6) := by field_simp [Real.pi_pos.ne']; norm_num
        _ ≤ 2 / Real.pi * r0 := by gcongr; exact hr0.1
        _ ≤ Real.sin r0 := Real.mul_le_sin (x := r0)
            (by linarith [hr0.1, Real.pi_pos]) (by linarith [hr0.2, Real.pi_pos])
    have hcos_r0 : 1 / 3 ≤ Real.cos r0 := by
      rw [← Real.sin_pi_div_two_sub]
      calc (1 / 3 : ℝ) = 2 / Real.pi * (Real.pi / 6) := by field_simp [Real.pi_pos.ne']; norm_num
        _ ≤ 2 / Real.pi * (Real.pi / 2 - r0) := by gcongr; linarith [hr0.2]
        _ ≤ Real.sin (Real.pi / 2 - r0) := Real.mul_le_sin (x := Real.pi / 2 - r0)
            (by linarith [hr0.2, Real.pi_pos]) (by linarith [hr0.1, Real.pi_pos])
    have hA_mid : ∀ x s : ℝ, 1 / 3 ≤ s →
        (|1 / 4 - x ^ 2| / (2 * (n : ℝ) ^ 2)) / s ^ 2 ≤ 5 * |1 / 4 - x ^ 2| := fun x s hs ↦ by
      have hsq : 1 / 9 ≤ s ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hs 2; norm_num at h ⊢; exact h
      calc (|1 / 4 - x ^ 2| / (2 * (n : ℝ) ^ 2)) / s ^ 2 ≤
            (|1 / 4 - x ^ 2| / (2 * 1 ^ 2)) / (1 / 9) := by gcongr; norm_num; exact_mod_cast hn
        _ ≤ 5 * |1 / 4 - x ^ 2| := by linarith [abs_nonneg (1 / 4 - x ^ 2)]
    have hAa_r0 := hA_mid a (Real.sin r0) hsin_r0
    have hAb_r0 := hA_mid b (Real.cos r0) hcos_r0
    have hEt : liouvilleE a b n t ≤
        C_E * Real.exp (max K_left_exp K_right_exp) * (n : ℝ) ^ (-(1 : ℝ)) := by
      rcases le_or_gt t r0 with htr0 | hr0t
      · have hsin_t : 2 * (|a| + |b| + 2) / n ≤ Real.sin t := by
          calc 2 * (|a| + |b| + 2) / n = 2 / Real.pi * (c1 / n) := by
                dsimp [c1]; field_simp [Real.pi_pos.ne']
            _ ≤ 2 / Real.pi * t := by gcongr; exact ht.1
            _ ≤ Real.sin t := Real.mul_le_sin (x := t) ht_Ioo.1.le ht_Ioo.2.le
        have hAa_t := (trig_sq_term_le hn hsin_t (Or.inl rfl)).trans
          (by norm_num : (1 / 8 : ℝ) ≤ 1)
        have hKdiff : liouvilleK a b n r0 - liouvilleK a b n t ≤ K_left_exp := by
          have ha_nn : 0 ≤ (|1 / 4 - a ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.sin r0 ^ 2 := by positivity
          have hb_nn : 0 ≤ (|1 / 4 - b ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.cos t ^ 2 := by positivity
          dsimp [liouvilleK, K_left_exp]; simp only [neg_div]; linarith
        calc liouvilleE a b n t ≤
              liouvilleE a b n r0 * Real.exp (liouvilleK a b n r0 - liouvilleK a b n t) :=
                hgron.1 htr0
          _ ≤ (C_E * (n : ℝ) ^ (-(1 : ℝ))) * Real.exp (max K_left_exp K_right_exp) :=
              mul_le_mul hr0_bound (Real.exp_le_exp.mpr (le_trans hKdiff (le_max_left _ _)))
                (Real.exp_pos _).le (by positivity)
          _ = C_E * Real.exp (max K_left_exp K_right_exp) * (n : ℝ) ^ (-(1 : ℝ)) := by ring
      · have hAb_t : (|1 / 4 - b ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.cos t ^ 2 ≤ 1 := by
          rcases htb with rfl | ht_sub
          · norm_num
          · have hcos_t : 2 * (|a| + |b| + 2) / n ≤ Real.cos t := by
              rw [← Real.sin_pi_div_two_sub]
              calc 2 * (|a| + |b| + 2) / n = 2 / Real.pi * (c1 / n) := by
                    dsimp [c1]; field_simp [Real.pi_pos.ne']
                _ ≤ 2 / Real.pi * (Real.pi / 2 - t) := by gcongr; linarith
                _ ≤ Real.sin (Real.pi / 2 - t) :=
                    Real.mul_le_sin (x :=
                      Real.pi / 2 - t) (by linarith [ht.2]) (by linarith [ht_Ioo.1])
            exact (trig_sq_term_le hn hcos_t (Or.inr rfl)).trans
              (by norm_num : (1 / 8 : ℝ) ≤ 1)
        have hKdiff : liouvilleK a b n t - liouvilleK a b n r0 ≤ K_right_exp := by
          have ha_nn : 0 ≤ (|1 / 4 - a ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.sin t ^ 2 := by positivity
          have hb_nn : 0 ≤ (|1 / 4 - b ^ 2| / (2 * (n : ℝ) ^ 2)) / Real.cos r0 ^ 2 := by positivity
          dsimp [liouvilleK, K_right_exp]; simp only [neg_div]; linarith
        calc liouvilleE a b n t ≤
              liouvilleE a b n r0 * Real.exp (liouvilleK a b n t - liouvilleK a b n r0) :=
                hgron.2 hr0t.le
          _ ≤ (C_E * (n : ℝ) ^ (-(1 : ℝ))) * Real.exp (max K_left_exp K_right_exp) :=
              mul_le_mul hr0_bound (Real.exp_le_exp.mpr (le_trans hKdiff (le_max_right _ _)))
                (Real.exp_pos _).le (by positivity)
          _ = C_E * Real.exp (max K_left_exp K_right_exp) * (n : ℝ) ^ (-(1 : ℝ)) := by ring
    have hQ_pos : 0 < liouvilleQ a b n t :=
      lt_of_lt_of_le (by positivity) (liouvilleQ_lower_bound ha hb hn ht.1 ht.2 htb)
    have hVsq : liouvilleV a b n t ^ 2 ≤ liouvilleE a b n t := by
      dsimp [liouvilleE]; linarith [div_nonneg (sq_nonneg (liouvilleV' a b n t)) hQ_pos.le]
    have hgsq : g n t = |liouvilleV a b n t| := by
      dsimp [g, liouvilleV, liouvilleA]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (sin_pos_of_mem_Ioo ht_Ioo).le _),
        abs_of_nonneg (Real.rpow_nonneg (cos_pos_of_mem_Ioo ht_Ioo).le _)]
    have hsqrt_le := Real.sqrt_le_sqrt (le_trans hVsq hEt)
    rw [Real.sqrt_sq_eq_abs, ← hgsq] at hsqrt_le
    have hrpow_sqrt : Real.sqrt (C_E * Real.exp (max K_left_exp K_right_exp) *
        (n : ℝ) ^ (-(1 : ℝ))) = C_int_bound * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (mul_pos hCE (Real.exp_pos _)).le]
      conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      norm_num [C_int_bound]
    rwa [hrpow_sqrt] at hsqrt_le
  by_cases hrl : r ≤ c1 / n
  · have hgr := bernstein_edge_combine (p := b) (q := a) hn_pos hc1 hb (by linarith) hcos_nn
      (Real.cos_le_one r) hsin_nn (le_trans (Real.sin_le hr.1) hrl)
      (le_trans (abs_eval_jacobiPoly_le_eval_one ha.le (by linarith) hba n
        ⟨Real.neg_one_le_cos (2 * r), Real.cos_le_one (2 * r)⟩) (h_one n hn).2)
    exact le_trans hgr (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hrpow_pos.le)
  have hrl_gt : c1 / n < r := lt_of_not_ge hrl
  rcases hb.eq_or_lt with rfl | hb_lt
  · rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
    · exact le_trans (h_interior r ⟨hrl_gt.le, hr_lt⟩ (Or.inl rfl))
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hrpow_pos.le)
    · have hle : nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) ≤
          nhdsWithin (Real.pi / 2) (Set.Icc 0 (Real.pi / 2)) :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ico_mem_nhdsLT Real.pi_div_two_pos] with t ht using ⟨ht.1, ht.2.le⟩))
      have hev : ∀ᶠ t in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)),
          g n t ≤ C_int_bound * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [Ico_mem_nhdsLT (by linarith [hsmall, Real.pi_pos] :
          c1 / n < Real.pi / 2)] with t ht using h_interior t ht (Or.inl rfl)
      exact le_trans (le_of_tendsto (((hg_cont n).continuousWithinAt
        ⟨by positivity, le_rfl⟩).tendsto.mono_left hle) hev)
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hrpow_pos.le)
  · by_cases hrr : r ≤ Real.pi / 2 - c1 / n
    · exact le_trans (h_interior r ⟨hrl_gt.le,
      lt_of_le_of_lt hrr (by linarith [div_pos hc1 hn_pos])⟩
          (Or.inr hrr))
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hrpow_pos.le)
    · have hrem_nn : 0 ≤ Real.pi / 2 - r := by linarith [hr.2]
      have hrem_le : Real.pi / 2 - r ≤ c1 / n := by linarith [lt_of_not_ge hrr]
      have hcos_eq : Real.cos (2 * r) = -1 + 2 * Real.sin (Real.pi / 2 - r) ^ 2 := by
        rw [← neg_neg (Real.cos (2 * r)), ← Real.cos_pi_sub,
          show Real.pi - 2 * r = 2 * (Real.pi / 2 - r) by ring]
        linarith [Real.cos_two_mul (Real.pi / 2 - r), Real.sin_sq_add_cos_sq (Real.pi / 2 - r)]
      have hδ_bound : 2 * (c1 / n) ^ 2 ≤ (2 * b + 1) / (2 * (a + b + 1)) := by
        have h2b1 : 0 < 2 * b + 1 := by linarith
        have hab1 : 0 < a + b + 1 := by linarith
        have hbden : bden = 2 * b + 1 :=
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h2b1.ne'
        have hN2_le : N2 ≤ N0 := le_trans (le_max_right _ _) (le_max_right _ _)
        have hN2_lt : 2 * c1 * Real.sqrt ((a + b + 1) / (2 * b + 1)) < n := by
          rw [← hbden]; exact lt_of_lt_of_le hN2 (by exact_mod_cast le_trans hN2_le hn_ge)
        have hsq : 4 * c1 ^ 2 * ((a + b + 1) / (2 * b + 1)) < (n : ℝ) ^ 2 := by
          have hsq0 := pow_lt_pow_left₀ hN2_lt (by positivity) (by norm_num : 2 ≠ 0)
          rw [mul_pow, Real.sq_sqrt (div_nonneg hab1.le h2b1.le)] at hsq0
          linarith [show (2 * c1) ^ 2 = 4 * c1 ^ 2 by ring]
        have hmul : 4 * c1 ^ 2 * (a + b + 1) < (n : ℝ) ^ 2 * (2 * b + 1) := by
          have h := mul_lt_mul_of_pos_right hsq h2b1
          rwa [mul_assoc, div_mul_cancel₀ _ h2b1.ne'] at h
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos hn_pos 2) (by positivity)]
        linarith
      have hx_hi : Real.cos (2 * r) ≤ -1 + (2 * b + 1) / (2 * (a + b + 1)) := by
        have hsin_rem_sq : Real.sin (Real.pi / 2 - r) ^ 2 ≤ (c1 / n) ^ 2 :=
          pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hrem_nn
            (by linarith [hr.1, Real.pi_pos])) (le_trans (Real.sin_le hrem_nn) hrem_le) 2
        linarith
      have hcos_le : Real.cos r ≤ c1 / n := by
        rw [← Real.sin_pi_div_two_sub]; exact le_trans (Real.sin_le hrem_nn) hrem_le
      have hgr := bernstein_edge_combine (p := a) (q := b) hn_pos hc1 (by linarith) hb hsin_nn
        (Real.sin_le_one r) hcos_nn hcos_le
        (le_trans (sonin_left_bound ha hb_lt hn (Real.neg_one_le_cos _) hx_hi) (h_mone n hn).2)
      rw [mul_comm (Real.cos r ^ (b + 1 / 2))] at hgr
      exact le_trans hgr (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        hrpow_pos.le)

/-- Weighted $L^2$ lower bound for shifted Jacobi polynomials: for `-1/2 ≤ β ≤ α`, there exists
`c > 0` such that for all `n ≥ 1`,
`c * n ^ (-1) ≤
  ∫ x in (-1)..1, (1 - x) ^ (2 * α + 2) * (1 + x) ^ (2 * β + 2) * (jacobiPoly ℝ (α + 1) (β +
    1) (n - 1)).eval x ^ 2`. -/
theorem integral_jacobiWeight_sq_lower_bound {α β : ℝ} (hβ : -1 / 2 ≤ β) (hba : β ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ)) ≤
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (2 * α + 2) * (1 + x) ^ (2 * β + 2) *
          ((jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval x) ^ 2 := by
  let a : ℝ := α + 1
  let b : ℝ := β + 1
  have ha : -1 / 2 < a := by dsimp [a]; linarith
  have hb : -1 / 2 ≤ b := by dsimp [b]; linarith
  have hab : b ≤ a := by dsimp [a, b]; linarith
  obtain ⟨cJ, _, hcJ, _, hJ⟩ :=
    integral_jacobiPoly_sq_asymp (by linarith : -1 < a) (by linarith : -1 < b)
  obtain ⟨C_B, hCB, hB⟩ := jacobiPoly_bernstein_bound ha hb hab
  let M_B : ℝ := 2 ^ (a + b + 1) * C_B ^ 2
  have hMB : 0 < M_B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos hCB)
  let δ : ℝ := min (1 / 2) ((cJ / (16 * M_B)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_sqrt : 4 * M_B * (2 * Real.sqrt δ) ≤ cJ / 2 := by
    have h1 : Real.sqrt δ ≤ cJ / (16 * M_B) :=
      le_trans (Real.sqrt_le_sqrt (min_le_right _ _)) (by rw [Real.sqrt_sq (by positivity)])
    calc 4 * M_B * (2 * Real.sqrt δ) = 8 * M_B * Real.sqrt δ := by ring
      _ ≤ 8 * M_B * (cJ / (16 * M_B)) := by gcongr
      _ = cJ / 2 := by field_simp [hMB.ne']; ring
  let I1 : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x) ^ (2 * α + 2) * (1 + x) ^ (2 * β + 2) *
    ((jacobiPoly ℝ (α + 1) (β + 1) 0).eval x) ^ 2
  have hI1_eq : I1 = ∫ x in (-1 : ℝ)..1, (1 - x) ^ (2 * α + 2) * (1 + x) ^ (2 * β + 2) *
      ((jacobiPoly ℝ (2 * α + 2) (2 * β + 2) 0).eval x) ^ 2 := by simp [I1]
  have hI1_pos : 0 < I1 := by
    rw [hI1_eq, integral_jacobiPoly_zero_sq (by linarith) (by linarith)]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (ProbabilityTheory.beta_pos (by linarith) (by linarith))
  let c_tail : ℝ := δ ^ (a + b) * (cJ / 2)
  refine ⟨min I1 c_tail, lt_min hI1_pos (mul_pos (Real.rpow_pos_of_pos hδ_pos _) (by positivity)),
    fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, Real.rpow_neg_one, inv_one, mul_one, Nat.sub_self]
    exact min_le_left _ _
  let m : ℕ := n - 1
  have hm : 1 ≤ m := Nat.le_sub_one_of_lt hn2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_inv_ge : (n : ℝ) ^ (-(1 : ℝ)) ≤ (m : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    exact (inv_le_inv₀ hn_pos hm_pos).mpr (by exact_mod_cast Nat.sub_le n 1)
  let F : ℝ → ℝ := fun x ↦ (1 - x) ^ (2 * α + 2) * (1 + x) ^ (2 * β + 2) *
    ((jacobiPoly ℝ a b m).eval x) ^ 2
  let G : ℝ → ℝ := fun x ↦ (1 - x) ^ a * (1 + x) ^ b * ((jacobiPoly ℝ a b m).eval x) ^ 2
  have hpt_x : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      G x ≤ M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) *
        (1 + x) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    let r : ℝ := (1 / 2) * Real.arccos x
    have hr_mem : r ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg x),
        by dsimp [r]; linarith [Real.arccos_le_pi x]⟩
    have hcos2r : Real.cos (2 * r) = x := by
      dsimp [r]; rw [show 2 * ((1 / 2 : ℝ) * Real.arccos x) = Real.arccos x by ring]
      exact Real.cos_arccos hx.1.le hx.2.le
    have hsin_sq : Real.sin r ^ 2 = (1 - x) / 2 := by
      linarith [Real.cos_two_mul r, Real.sin_sq_add_cos_sq r, hcos2r]
    have hcos_sq : Real.cos r ^ 2 = (1 + x) / 2 := by linarith [Real.cos_two_mul r, hcos2r]
    have hB_r := hB m hm r hr_mem; rw [hcos2r] at hB_r
    have hsin_nn : 0 ≤ Real.sin r :=
      Real.sin_nonneg_of_nonneg_of_le_pi hr_mem.1 (by linarith [hr_mem.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos r :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr_mem.1, Real.pi_pos], hr_mem.2⟩
    have hB_sq := pow_le_pow_left₀ (by positivity) hB_r 2
    have h1 : (Real.sin r ^ (a + 1 / 2)) ^ 2 =
        2 ^ (-(a + 1 / 2)) * ((1 - x) ^ a * (1 - x) ^ (1 / 2 : ℝ)) := by
      rw [← Real.rpow_two (Real.sin r ^ _), ← Real.rpow_mul hsin_nn, mul_comm (a + 1 / 2),
        Real.rpow_mul hsin_nn, Real.rpow_two, hsin_sq, Real.div_rpow h1mx.le (by norm_num),
        Real.rpow_add h1mx, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have h2 : (Real.cos r ^ (b + 1 / 2)) ^ 2 =
        2 ^ (-(b + 1 / 2)) * ((1 + x) ^ b * (1 + x) ^ (1 / 2 : ℝ)) := by
      rw [← Real.rpow_two (Real.cos r ^ _), ← Real.rpow_mul hcos_nn, mul_comm (b + 1 / 2),
        Real.rpow_mul hcos_nn, Real.rpow_two, hcos_sq, Real.div_rpow h1px.le (by norm_num),
        Real.rpow_add h1px, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [mul_pow, mul_pow, sq_abs, h1, h2, mul_pow, ← Real.rpow_two ((m : ℝ) ^ _),
      ← Real.rpow_mul hm_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num] at hB_sq
    have h2m : (2 : ℝ) ^ (-(a + b + 1)) =
        (2 : ℝ) ^ (-(a + 1 / 2)) * (2 : ℝ) ^ (-(b + 1 / 2)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
    have h2pos : (0 : ℝ) < 2 ^ (-(a + b + 1)) := Real.rpow_pos_of_pos (by norm_num) _
    have h12_pos : 0 < (1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos h1mx _) (Real.rpow_pos_of_pos h1px _)
    have hB_sq' : 2 ^ (-(a + b + 1)) * ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)) * G x ≤
        C_B ^ 2 * (m : ℝ) ^ (-(1 : ℝ)) := by rw [h2m]; dsimp [G]; linarith
    calc G x = (2 ^ (-(a + b + 1)) * ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)))⁻¹ *
            (2 ^ (-(a + b + 1)) * ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)) * G x) := by
            field_simp [h2pos.ne', h12_pos.ne']
      _ ≤ (2 ^ (-(a + b + 1)) * ((1 - x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)))⁻¹ *
            (C_B ^ 2 * (m : ℝ) ^ (-(1 : ℝ))) := by gcongr
      _ = M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
              Real.rpow_neg h1mx.le, Real.rpow_neg h1px.le]; dsimp [M_B]; ring
  have hG_int : IntervalIntegrable G MeasureTheory.volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
      ((Polynomial.continuous (jacobiPoly ℝ a b m)).pow 2).continuousOn
  have hF_int : IntervalIntegrable F MeasureTheory.volume (-1) 1 :=
    intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
      ((Polynomial.continuous (jacobiPoly ℝ a b m)).pow 2).continuousOn
  have hm1_lt : (-1 : ℝ) < -1 + δ := by linarith
  have hmid_le : -1 + δ ≤ 1 - δ := by linarith
  have h1m_lt : 1 - δ < 1 := by linarith
  have hG_sub : ∀ {u v : ℝ}, -1 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable G MeasureTheory.volume u v := fun hu huv hv ↦
    hG_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.uIcc_of_le huv]
      exact Set.Icc_subset_Icc hu hv)
  have hleft_tail : ∫ x in (-1 : ℝ)..(-1 + δ), G x ≤
      M_B * (m : ℝ) ^ (-(1 : ℝ)) * (2 * Real.sqrt δ) := by
    have hrp : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume (-1) (-1 + δ) := by
      have h0 : IntervalIntegrable (fun x : ℝ ↦ (x + 1) ^ (-(1 / 2 : ℝ)))
          MeasureTheory.volume (-1) (-1 + δ) := by
        simpa [sub_eq_neg_add] using
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
            (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_add_right 1
      exact h0.congr_ae (MeasureTheory.ae_of_all _ fun x ↦ by dsimp only; rw [add_comm])
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hm1_lt.le
      (hG_sub le_rfl hm1_lt.le (by linarith)) (hrp.const_mul _) fun x hx ↦ by
      have h1mx_inv : (1 - x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.2]) (by norm_num)
      calc G x ≤ M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) *
              (1 + x) ^ (-(1 / 2 : ℝ)) := hpt_x x ⟨hx.1, lt_trans hx.2 (by linarith)⟩
        _ ≤ M_B * (m : ℝ) ^ (-(1 : ℝ)) * 1 * (1 + x) ^ (-(1 / 2 : ℝ)) := by
              gcongr; exact Real.rpow_nonneg (by linarith [hx.1]) _
        _ = M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) := by ring
    have hval : ∫ x in (-1 : ℝ)..(-1 + δ), (1 + x) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt δ := by
      rw [show (fun x : ℝ ↦ (1 + x) ^ (-(1 / 2 : ℝ))) = fun x ↦ (x + 1) ^ (-(1 / 2 : ℝ)) by
          ext x; ring_nf,
        intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1,
        show (-1 : ℝ) + 1 = 0 by ring, show (-1 + δ) + 1 = δ by ring,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
        Real.sqrt_eq_rpow]; ring
    rwa [intervalIntegral.integral_const_mul, hval] at hmono
  have hright_tail : ∫ x in (1 - δ)..(1 : ℝ), G x ≤
      M_B * (m : ℝ) ^ (-(1 : ℝ)) * (2 * Real.sqrt δ) := by
    have hrp : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume (1 - δ) 1 := by
      have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1).symm
      simpa [sub_zero] using h0
    have hhi := hrp.const_mul (M_B * (m : ℝ) ^ (-(1 : ℝ)))
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h1m_lt.le
      (hG_sub (by linarith) h1m_lt.le le_rfl) hhi fun x hx ↦ by
      have h1px_inv : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by norm_num)
      calc G x ≤ M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) *
              (1 + x) ^ (-(1 / 2 : ℝ)) := hpt_x x ⟨lt_trans (by linarith) hx.1, hx.2⟩
        _ ≤ M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) * 1 := by
              have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
              gcongr
        _ = M_B * (m : ℝ) ^ (-(1 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) := by ring
    have hval : ∫ x in (1 - δ)..(1 : ℝ), (1 - x) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt δ := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1,
        show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - (1 - δ) = δ by ring,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
        Real.sqrt_eq_rpow]; ring
    rwa [intervalIntegral.integral_const_mul, hval] at hmono
  have hG_split : ∫ x in (-1 : ℝ)..1, G x =
      (∫ x in (-1 : ℝ)..(-1 + δ), G x) + (∫ x in (-1 + δ)..(1 - δ), G x) +
        (∫ x in (1 - δ)..1, G x) := by
    have hi1 := hG_sub le_rfl hm1_lt.le (by linarith)
    have hi2 := hG_sub hm1_lt.le hmid_le (by linarith)
    have hi3 := hG_sub (by linarith) h1m_lt.le le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hJ_mid : (cJ / 2) * (m : ℝ) ^ (-(1 : ℝ)) ≤ ∫ x in (-1 + δ)..(1 - δ), G x := by
    have hJ_lo := (hJ m hm).1
    have htail_sum : (∫ x in (-1 : ℝ)..(-1 + δ), G x) + (∫ x in (1 - δ)..1, G x) ≤
        (cJ / 2) * (m : ℝ) ^ (-(1 : ℝ)) := by
      have hnn : 0 ≤ M_B * (2 * Real.sqrt δ) * (m : ℝ) ^ (-(1 : ℝ)) := by positivity
      calc (∫ x in (-1 : ℝ)..(-1 + δ), G x) + (∫ x in (1 - δ)..1, G x) ≤
            (4 * M_B * (2 * Real.sqrt δ)) * (m : ℝ) ^ (-(1 : ℝ)) := by
              linarith [hleft_tail, hright_tail]
        _ ≤ (cJ / 2) * (m : ℝ) ^ (-(1 : ℝ)) := by gcongr
    linarith [hG_split]
  have hF_mid : δ ^ (a + b) * ∫ x in (-1 + δ)..(1 - δ), G x ≤
      ∫ x in (-1 + δ)..(1 - δ), F x := by
    have hiF : IntervalIntegrable F MeasureTheory.volume (-1 + δ) (1 - δ) :=
      hF_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.uIcc_of_le hmid_le]
        exact Set.Icc_subset_Icc hm1_lt.le (by linarith))
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hmid_le
      ((hG_sub hm1_lt.le hmid_le (by linarith)).const_mul _) hiF fun x hx ↦ ?_
    have hprod : δ ^ (a + b) ≤ (1 - x) ^ a * (1 + x) ^ b := by
      rw [Real.rpow_add hδ_pos]
      exact mul_le_mul (Real.rpow_le_rpow hδ_pos.le (by linarith [hx.2]) (by linarith))
        (Real.rpow_le_rpow hδ_pos.le (by linarith [hx.1]) (by linarith))
        (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg (by linarith [hx.2]) _)
    have hFeq : F x = ((1 - x) ^ a * (1 + x) ^ b) * G x := by
      dsimp [F, G]
      rw [show (2 * α + 2 : ℝ) = a + a by dsimp [a]; ring,
        show (2 * β + 2 : ℝ) = b + b by dsimp [b]; ring,
        Real.rpow_add (by linarith [hx.2] : 0 < 1 - x),
        Real.rpow_add (by linarith [hx.1] : 0 < 1 + x)]; ring
    rw [hFeq]
    exact mul_le_mul_of_nonneg_right hprod
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
        (Real.rpow_nonneg (by linarith [hx.1]) _)) (sq_nonneg _))
  have hF_full : ∫ x in (-1 + δ)..(1 - δ), F x ≤ ∫ x in (-1 : ℝ)..1, F x :=
    intervalIntegral.integral_mono_interval hm1_lt.le hmid_le h1m_lt.le
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (by linarith [hx.2]) _)
          (Real.rpow_nonneg (by linarith [hx.1]) _)) (sq_nonneg _))) hF_int
  calc min I1 c_tail * (n : ℝ) ^ (-(1 : ℝ)) ≤ c_tail * (n : ℝ) ^ (-(1 : ℝ)) := by
        gcongr; exact min_le_right _ _
    _ ≤ c_tail * (m : ℝ) ^ (-(1 : ℝ)) := by gcongr
    _ = δ ^ (a + b) * ((cJ / 2) * (m : ℝ) ^ (-(1 : ℝ))) := by dsimp [c_tail]; ring
    _ ≤ δ ^ (a + b) * ∫ x in (-1 + δ)..(1 - δ), G x := by gcongr
    _ ≤ ∫ x in (-1 + δ)..(1 - δ), F x := hF_mid
    _ ≤ ∫ x in (-1 : ℝ)..1, F x := hF_full

end Polynomial
