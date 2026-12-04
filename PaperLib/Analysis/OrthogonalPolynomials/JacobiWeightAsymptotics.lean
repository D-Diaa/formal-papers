module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRodrigues
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Jacobi Weight Asymptotics and $\sin\theta$ Fourier--Jacobi Coefficients

This module establishes Wendel's Gamma-function inequality and uniform Gamma-ratio bounds, derives
asymptotic bounds for endpoint values, projective multiplicities, kernel sums, and weighted $L^2$
norms of the canonical Jacobi polynomials `Polynomial.jacobiPoly`, and proves a closed-form
Beta/Pochhammer evaluation and sharp $n^{-(\alpha+2)}$ asymptotics for the $\sin\theta$
Fourier--Jacobi coefficients, building directly on `Jacobi`, `JacobiZeros`, and
`JacobiRodrigues`. All theorems use only the standard Lean axioms.

## Main declarations

* `Real.wendel_gamma_ineq`, `Real.gamma_ratio_bounds_eventually`,
  `Real.gamma_ratio_bounds_of_neg_one_lt`: Wendel's inequality and asymptotic bounds for
  $\Gamma(n+a)/\Gamma(n+b)$.
* `Polynomial.eval_one_jacobiPoly_asymp`, `Polynomial.abs_eval_neg_one_jacobiPoly_asymp`,
  `Polynomial.projJacobiMult_asymp`, `Polynomial.sum_projJacobiMult_asymp`,
  `Polynomial.integral_jacobiPoly_sq_asymp`: asymptotic bounds for Jacobi endpoint values,
  projective multiplicities, kernel sums, and weighted $L^2$ norms.
* `Polynomial.integral_rpow_jacobiPoly_one_sub_two_mul`: closed-form integration-by-parts formula
  for $\int_0^1 u^p \cdot u^a (1 - u)^b P_k^{(a,b)}(1 - 2u)\,du$.
* `Polynomial.negSinJacobiCoeff`, `Polynomial.negSinJacobiCoeff_def`,
  `Polynomial.integral_neg_sin_mul_jacobiPoly_eq`, `Polynomial.negSinJacobiCoeff_eq_gamma`,
  `Polynomial.negSinJacobiCoeff_pos`, `Polynomial.neg_sin_jacobiCoeff_asymp`: closed-form formula,
  positivity, and sharp $\Theta(n^{-(\alpha+2)})$ asymptotics for the $\sin\theta$ Fourier--Jacobi
  coefficient.
-/

public section

open scoped Asymptotics Topology

namespace Real

/-- Wendel's double inequality for the Gamma function: for `0 < x` and `0 ≤ s ≤ 1`,
`x ^ s * (x / (x + s)) ^ (1 - s) * Gamma x ≤ Gamma (x + s) ≤ x ^ s * Gamma x`. -/
theorem wendel_gamma_ineq {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x ^ s * (x / (x + s)) ^ (1 - s) * Gamma x ≤ Gamma (x + s) ∧
      Gamma (x + s) ≤ x ^ s * Gamma x := by
  rcases hs0.eq_or_lt with rfl | hs0_lt
  · simp [div_self hx.ne']
  rcases hs1.eq_or_lt with rfl | hs1_lt
  · simp [Real.Gamma_add_one hx.ne']
  have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
  have hxs : 0 < x + s := by linarith
  have hGxs : 0 < Gamma (x + s) := Gamma_pos_of_pos hxs
  have h1s : 0 < 1 - s := sub_pos.mpr hs1_lt
  have hsum : (1 - s) + s = 1 := by ring
  have hub : Gamma (x + s) ≤ x ^ s * Gamma x := by
    have hconv := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
      h1s hs0_lt hsum
    have hlin : (1 - s) * x + s * (x + 1) = x + s := by ring
    rw [hlin, Gamma_add_one hx.ne', mul_rpow hx.le hGx.le] at hconv
    calc
      Gamma (x + s) ≤ Gamma x ^ (1 - s) * (x ^ s * Gamma x ^ s) := hconv
      _ = x ^ s * (Gamma x ^ (1 - s) * Gamma x ^ s) := by ring
      _ = x ^ s * Gamma x ^ ((1 - s) + s) := by rw [← rpow_add hGx]
      _ = x ^ s * Gamma x := by rw [hsum, rpow_one]
  have hlb : x ^ s * (x / (x + s)) ^ (1 - s) * Gamma x ≤ Gamma (x + s) := by
    have hconv := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hxs (by linarith : 0 < x + s + 1)
      hs0_lt h1s (by ring : s + (1 - s) = 1)
    have hlin : s * (x + s) + (1 - s) * (x + s + 1) = x + 1 := by ring
    rw [hlin, Gamma_add_one hx.ne', Gamma_add_one hxs.ne', mul_rpow hxs.le hGxs.le] at hconv
    have hprod : Gamma (x + s) ^ s * ((x + s) ^ (1 - s) * Gamma (x + s) ^ (1 - s)) =
        (x + s) ^ (1 - s) * Gamma (x + s) := by
      calc
        Gamma (x + s) ^ s * ((x + s) ^ (1 - s) * Gamma (x + s) ^ (1 - s)) =
            (x + s) ^ (1 - s) * (Gamma (x + s) ^ s * Gamma (x + s) ^ (1 - s)) := by ring
        _ = (x + s) ^ (1 - s) * Gamma (x + s) ^ (s + (1 - s)) := by rw [← rpow_add hGxs]
        _ = (x + s) ^ (1 - s) * Gamma (x + s) := by
            rw [show s + (1 - s) = 1 by ring, rpow_one]
    rw [hprod] at hconv
    have hpow_xs : 0 < (x + s) ^ (1 - s) := rpow_pos_of_pos hxs _
    have hx_split : x ^ s * x ^ (1 - s) = x := by
      rw [← rpow_add hx, show s + (1 - s) = 1 by ring, rpow_one]
    calc
      x ^ s * (x / (x + s)) ^ (1 - s) * Gamma x =
          x ^ s * (x ^ (1 - s) / (x + s) ^ (1 - s)) * Gamma x := by
            rw [div_rpow hx.le hxs.le]
      _ = (x ^ s * x ^ (1 - s)) * Gamma x / (x + s) ^ (1 - s) := by ring
      _ = (x * Gamma x) / (x + s) ^ (1 - s) := by rw [hx_split]
      _ ≤ ((x + s) ^ (1 - s) * Gamma (x + s)) / (x + s) ^ (1 - s) := by gcongr
      _ = Gamma (x + s) := by field_simp [hpow_xs.ne']
  exact ⟨hlb, hub⟩

/-- Asymptotic upper and lower bounds for `Gamma (n + a) / Gamma (n + b)` for large `n : ℕ`. -/
theorem gamma_ratio_bounds_eventually (a b : ℝ) :
    ∃ N : ℕ, ∃ c C : ℝ, 1 ≤ N ∧ 0 < c ∧ 0 < C ∧ ∀ n : ℕ, N ≤ n →
      c * (n : ℝ) ^ (a - b) ≤ Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) ∧
        Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) ≤ C * (n : ℝ) ^ (a - b) := by
  have ha : (fun n : ℕ ↦ Gamma ((n : ℝ) + a)) ~[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (a - 1) * (n.factorial : ℝ) := by
    simpa [add_assoc, show (1 : ℝ) + (a - 1) = a by ring] using
      isEquivalent_Gamma_natCast_add_one_add (a - 1)
  have hb : (fun n : ℕ ↦ Gamma ((n : ℝ) + b)) ~[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (b - 1) * (n.factorial : ℝ) := by
    simpa [add_assoc, show (1 : ℝ) + (b - 1) = b by ring] using
      isEquivalent_Gamma_natCast_add_one_add (b - 1)
  have hdiv := ha.div hb
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) -
          ((n : ℝ) ^ (a - 1) * (n.factorial : ℝ)) /
            ((n : ℝ) ^ (b - 1) * (n.factorial : ℝ))‖ ≤
        (1 / 2 : ℝ) * ‖((n : ℝ) ^ (a - 1) * (n.factorial : ℝ)) /
          ((n : ℝ) ^ (b - 1) * (n.factorial : ℝ))‖ :=
    hdiv.bound (by norm_num)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨max N0 1, 1 / 2, 3 / 2, le_max_right _ _, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : ((n : ℝ) ^ (a - 1) * (n.factorial : ℝ)) /
      ((n : ℝ) ^ (b - 1) * (n.factorial : ℝ)) = (n : ℝ) ^ (a - b) := by
    rw [mul_div_mul_right _ _ hfac_ne, ← rpow_sub hn_pos]
    ring_nf
  have hspec := hN0 n hnN
  rw [hpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hn_pos (a - b)), abs_sub_le_iff] at hspec
  constructor <;> linarith

/-- Uniform upper and lower bounds for `Gamma (n + a) / Gamma (n + b)` for all `n ≥ 1` whenever
`-1 < a` and `-1 < b`. -/
theorem gamma_ratio_bounds_of_neg_one_lt {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (a - b) ≤ Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) ∧
        Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) ≤ C * (n : ℝ) ^ (a - b) := by
  obtain ⟨N, c0, C0, hN1, hc0, hC0, htail⟩ := gamma_ratio_bounds_eventually a b
  let S : Finset ℕ := Finset.Icc 1 N
  have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  let r : ℕ → ℝ := fun n ↦ (Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b)) / (n : ℝ) ^ (a - b)
  have hr_pos : ∀ n ∈ S, 0 < r n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hna : 0 < (n : ℝ) + a := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]
    have hnb : 0 < (n : ℝ) + b := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]
    exact div_pos (div_pos (Gamma_pos_of_pos hna) (Gamma_pos_of_pos hnb)) (rpow_pos_of_pos hn_pos _)
  have hinf_pos : 0 < S.inf' hS r := by
    obtain ⟨m, hm, hmin⟩ := S.exists_mem_eq_inf' hS r
    rw [hmin]
    exact hr_pos m hm
  refine ⟨min c0 (S.inf' hS r), max C0 (S.sup' hS r),
    lt_min hc0 hinf_pos, lt_of_lt_of_le hC0 (le_max_left _ _), ?_⟩
  intro n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpow_pos : 0 < (n : ℝ) ^ (a - b) := rpow_pos_of_pos hn_pos _
  rcases le_or_gt n N with hnN | hNn
  · have hnS : n ∈ S := Finset.mem_Icc.mpr ⟨hn1, hnN⟩
    have hlo : min c0 (S.inf' hS r) ≤ r n := le_trans (min_le_right _ _) (Finset.inf'_le r hnS)
    have hhi : r n ≤ max C0 (S.sup' hS r) := le_trans (Finset.le_sup' r hnS) (le_max_right _ _)
    constructor
    · calc
        min c0 (S.inf' hS r) * (n : ℝ) ^ (a - b) ≤ r n * (n : ℝ) ^ (a - b) := by gcongr
        _ = Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) := by
          dsimp [r]; field_simp [hpow_pos.ne']
    · calc
        Gamma ((n : ℝ) + a) / Gamma ((n : ℝ) + b) = r n * (n : ℝ) ^ (a - b) := by
          dsimp [r]; field_simp [hpow_pos.ne']
        _ ≤ max C0 (S.sup' hS r) * (n : ℝ) ^ (a - b) := by gcongr
  · obtain ⟨hlo, hhi⟩ := htail n hNn.le
    constructor
    · exact le_trans (by gcongr; exact min_le_left _ _) hlo
    · exact le_trans hhi (by gcongr; exact le_max_left _ _)

end Real

namespace Polynomial

/-- Asymptotic bounds for `(jacobiPoly ℝ α β n).eval 1` when `-1 < α`. -/
theorem eval_one_jacobiPoly_asymp {α : ℝ} (hα : -1 < α) (β : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ α ≤ (jacobiPoly ℝ α β n).eval 1 ∧
        (jacobiPoly ℝ α β n).eval 1 ≤ C * (n : ℝ) ^ α := by
  obtain ⟨c0, C0, hc0, hC0, hbound⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < α + 1) (by norm_num : (-1 : ℝ) < 1)
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨c0 / Real.Gamma (α + 1), C0 / Real.Gamma (α + 1),
    div_pos hc0 hGpos, div_pos hC0 hGpos, fun n hn ↦ ?_⟩
  have heval : (jacobiPoly ℝ α β n).eval 1 =
      (Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1)) / Real.Gamma (α + 1) := by
    rw [eval_one_jacobiPoly_eq_ascPochhammer,
      ← Real.Gamma_add_nat_div_Gamma_eq (α + 1) (fun k h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      Real.Gamma_nat_eq_factorial, add_comm (α + 1) (n : ℝ)]
    ring
  rw [heval]
  obtain ⟨hlo, hhi⟩ := hbound n hn
  rw [show (α + 1) - 1 = α by ring] at hlo hhi
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right hlo hGpos.le, div_le_div_of_nonneg_right hhi hGpos.le⟩

/-- Asymptotic bounds for `|(jacobiPoly ℝ α β n).eval (-1)|` when `-1 < β`. -/
theorem abs_eval_neg_one_jacobiPoly_asymp (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ β ≤ |(jacobiPoly ℝ α β n).eval (-1)| ∧
        |(jacobiPoly ℝ α β n).eval (-1)| ≤ C * (n : ℝ) ^ β := by
  obtain ⟨c, C, hc, hC, hbound⟩ := eval_one_jacobiPoly_asymp hβ α
  refine ⟨c, C, hc, hC, fun n hn ↦ ?_⟩
  rw [jacobiPoly_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (eval_one_jacobiPoly_pos hβ α n)]
  exact hbound n hn

/-- Asymptotic bounds for the projective Jacobi multiplicity `projJacobiMult α β n` when
`-1 < α` and `-1 < β`. -/
theorem projJacobiMult_asymp {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (2 * α + 1) ≤ projJacobiMult α β n ∧
        projJacobiMult α β n ≤ C * (n : ℝ) ^ (2 * α + 1) := by
  obtain ⟨c1, C1, hc1, hC1, hb1⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < α + β + 1)
      (by linarith : -1 < β + 1)
  obtain ⟨c2, C2, hc2, hC2, hb2⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < α + 1) (by norm_num : (-1 : ℝ) < 1)
  have hG1 : 0 < Real.Gamma (α + β + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let K : ℝ := Real.Gamma (β + 1) / (Real.Gamma (α + β + 2) * Real.Gamma (α + 1))
  let D : ℝ := 2 + |α + β + 1|
  have hK : 0 < K := div_pos hG3 (mul_pos hG1 hG2)
  refine ⟨K * c1 * c2, K * D * C1 * C2, by positivity, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPoch1 : (ascPochhammer ℝ (n - 1)).eval (α + β + 2) =
      Real.Gamma ((n : ℝ) + (α + β + 1)) / Real.Gamma (α + β + 2) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (α + β + 2) (fun k h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      Nat.cast_sub hn, Nat.cast_one]
    congr 2; ring
  have hPoch2 : (ascPochhammer ℝ n).eval (α + 1) =
      Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma (α + 1) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (α + 1) (fun k h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]), add_comm]
  have hPoch3 : (ascPochhammer ℝ n).eval (β + 1) =
      Real.Gamma ((n : ℝ) + (β + 1)) / Real.Gamma (β + 1) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (β + 1) (fun k h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]), add_comm]
  have hGna : 0 < Real.Gamma ((n : ℝ) + (α + β + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hGnb : 0 < Real.Gamma ((n : ℝ) + (β + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hGna1 : 0 < Real.Gamma ((n : ℝ) + (α + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hGn1 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmult : projJacobiMult α β n = K * (2 * (n : ℝ) + α + β + 1) *
      (Real.Gamma ((n : ℝ) + (α + β + 1)) / Real.Gamma ((n : ℝ) + (β + 1))) *
      (Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1)) := by
    rw [projJacobiMult_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hn)),
      hPoch1, hPoch2, hPoch3, ← Real.Gamma_nat_eq_factorial]
    dsimp [K]; field_simp [hG1.ne', hG2.ne', hG3.ne', hGnb.ne', hGn1.ne']
  have hlin_lo : (n : ℝ) ≤ 2 * (n : ℝ) + α + β + 1 := by linarith
  have hlin_hi : 2 * (n : ℝ) + α + β + 1 ≤ D * (n : ℝ) := by
    have hab : α + β + 1 ≤ |α + β + 1| * (n : ℝ) :=
      le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hn1)
    dsimp [D]; linarith
  obtain ⟨h1_lo, h1_hi⟩ := hb1 n hn
  obtain ⟨h2_lo, h2_hi⟩ := hb2 n hn
  rw [show (α + β + 1) - (β + 1) = α by ring] at h1_lo h1_hi
  rw [show (α + 1) - 1 = α by ring] at h2_lo h2_hi
  have hpow_eq : (n : ℝ) * (n : ℝ) ^ α * (n : ℝ) ^ α = (n : ℝ) ^ (2 * α + 1) := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
  have h1_nn : 0 ≤ Real.Gamma ((n : ℝ) + (α + β + 1)) / Real.Gamma ((n : ℝ) + (β + 1)) :=
    div_nonneg hGna.le hGnb.le
  have h2_nn : 0 ≤ Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1) :=
    div_nonneg hGna1.le hGn1.le
  have hpow_nn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn_pos.le α
  rw [hmult]
  refine ⟨?_, ?_⟩
  · calc K * c1 * c2 * (n : ℝ) ^ (2 * α + 1) =
          K * (n : ℝ) * (c1 * (n : ℝ) ^ α) * (c2 * (n : ℝ) ^ α) := by rw [← hpow_eq]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin_lo hK.le) h1_lo
          (mul_nonneg hc1.le hpow_nn) (mul_nonneg hK.le (by linarith))) h2_lo
          (mul_nonneg hc2.le hpow_nn) (mul_nonneg (mul_nonneg hK.le (by linarith)) h1_nn)
  · calc K * (2 * (n : ℝ) + α + β + 1) *
          (Real.Gamma ((n : ℝ) + (α + β + 1)) / Real.Gamma ((n : ℝ) + (β + 1))) *
          (Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1)) ≤
          K * (D * (n : ℝ)) * (C1 * (n : ℝ) ^ α) * (C2 * (n : ℝ) ^ α) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin_hi hK.le) h1_hi
            h1_nn (by positivity)) h2_hi h2_nn (by positivity)
      _ = K * D * C1 * C2 * (n : ℝ) ^ (2 * α + 1) := by rw [← hpow_eq]; ring

/-- Asymptotic bounds for the cumulative projective multiplicity kernel sum
`∑ n ∈ Finset.range (N + 1), projJacobiMult α β n` when `-1 < α` and `-1 < β`. -/
theorem sum_projJacobiMult_asymp {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ (2 * α + 2) ≤ ∑ n ∈ Finset.range (N + 1), projJacobiMult α β n ∧
        ∑ n ∈ Finset.range (N + 1), projJacobiMult α β n ≤ C * (N : ℝ) ^ (2 * α + 2) := by
  obtain ⟨c1, C1, hc1, hC1, hb1⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < α + β + 2)
      (by linarith : -1 < β + 1)
  obtain ⟨c2, C2, hc2, hC2, hb2⟩ := eval_one_jacobiPoly_asymp (by linarith : -1 < α + 1) β
  have hG1 : 0 < Real.Gamma (α + β + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let K : ℝ := Real.Gamma (β + 1) / Real.Gamma (α + β + 2)
  have hK : 0 < K := div_pos hG2 hG1
  refine ⟨K * c1 * c2, K * C1 * C2, by positivity, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ n ∈ Finset.range (N + 1), projJacobiMult α β n =
      ((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1)) *
        (jacobiPoly ℝ (α + 1) β N).eval 1 := by
    have hid := congrArg (fun p : ℝ[X] ↦ p.eval 1) (sum_projJacobiMult_smul_jacobiPoly hα hβ N)
    change (evalRingHom (1 : ℝ)) (∑ n ∈ Finset.range (N + 1),
      (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) • jacobiPoly ℝ α β n) = _ at hid
    rw [map_sum] at hid
    simp only [coe_evalRingHom, eval_smul, smul_eq_mul, eval_mul, eval_C] at hid
    rwa [Finset.sum_congr rfl fun n _ ↦ div_mul_cancel₀ _
      (eval_one_jacobiPoly_pos hα β n).ne'] at hid
  have hGna : 0 < Real.Gamma ((N : ℝ) + (α + β + 2)) := Real.Gamma_pos_of_pos (by linarith)
  have hGnb : 0 < Real.Gamma ((N : ℝ) + (β + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hPoch : (ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1) =
      K * (Real.Gamma ((N : ℝ) + (α + β + 2)) / Real.Gamma ((N : ℝ) + (β + 1))) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (α + β + 2) (fun k h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      ← Real.Gamma_add_nat_div_Gamma_eq (β + 1) (fun k h ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      add_comm (α + β + 2) (N : ℝ), add_comm (β + 1) (N : ℝ)]
    dsimp [K]; field_simp [hG1.ne', hG2.ne', hGnb.ne']
  obtain ⟨h1_lo, h1_hi⟩ := hb1 N hN
  obtain ⟨h2_lo, h2_hi⟩ := hb2 N hN
  rw [show (α + β + 2) - (β + 1) = α + 1 by ring] at h1_lo h1_hi
  have hpow : (N : ℝ) ^ (α + 1) * (N : ℝ) ^ (α + 1) = (N : ℝ) ^ (2 * α + 2) := by
    rw [← Real.rpow_add hN_pos]; ring_nf
  rw [hsum, hPoch]
  refine ⟨?_, ?_⟩
  · calc K * c1 * c2 * (N : ℝ) ^ (2 * α + 2) =
          K * (c1 * (N : ℝ) ^ (α + 1)) * (c2 * (N : ℝ) ^ (α + 1)) := by rw [← hpow]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1_lo hK.le) h2_lo
          (by positivity) (mul_nonneg hK.le (div_nonneg hGna.le hGnb.le))
  · calc K * (Real.Gamma ((N : ℝ) + (α + β + 2)) / Real.Gamma ((N : ℝ) + (β + 1))) *
          (jacobiPoly ℝ (α + 1) β N).eval 1 ≤
          K * (C1 * (N : ℝ) ^ (α + 1)) * (C2 * (N : ℝ) ^ (α + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1_hi hK.le) h2_hi
            (eval_one_jacobiPoly_pos (by linarith) β N).le (by positivity)
      _ = K * C1 * C2 * (N : ℝ) ^ (2 * α + 2) := by rw [← hpow]; ring

/-- Asymptotic upper and lower bounds for the weighted $L^2$ norm squared of `jacobiPoly ℝ a b n`
on `[-1, 1]` when `-1 < a` and `-1 < b`. -/
theorem integral_jacobiPoly_sq_asymp {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 : ℝ)) ≤
          ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b * ((jacobiPoly ℝ a b n).eval x) ^ 2 ∧
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b * ((jacobiPoly ℝ a b n).eval x) ^ 2 ≤
          C * (n : ℝ) ^ (-(1 : ℝ)) := by
  obtain ⟨c1, C1, hc1, hC1, hb1⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < a + 1) (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨c2, C2, hc2, hC2, hb2⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < b + 1)
      (by linarith : -1 < a + b + 1)
  let K : ℝ := 2 ^ (a + b + 1)
  let D : ℝ := 2 + |a + b + 1|
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hD : 0 < D := by positivity
  refine ⟨(K / D) * c1 * c2, K * C1 * C2, by positivity, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n_pos : 0 < 2 * (n : ℝ) + a + b + 1 := by linarith
  rw [integral_jacobiPoly_sq ha hb n (Or.inl (Nat.one_le_iff_ne_zero.mp hn)),
    ← Real.Gamma_nat_eq_factorial]
  have hlin_hi : 2 * (n : ℝ) + a + b + 1 ≤ D * (n : ℝ) := by
    have hab : a + b + 1 ≤ |a + b + 1| * (n : ℝ) :=
      le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hn1)
    dsimp [D]; linarith
  have hGna1 : 0 < Real.Gamma ((n : ℝ) + (a + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hGnb1 : 0 < Real.Gamma ((n : ℝ) + (b + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hGn1 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGnab : 0 < Real.Gamma ((n : ℝ) + (a + b + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hsplit : K / (2 * (n : ℝ) + a + b + 1) *
      (Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) /
        (Real.Gamma (n + a + b + 1) * Real.Gamma ((n : ℝ) + 1))) =
      (K / (2 * (n : ℝ) + a + b + 1)) *
        (Real.Gamma ((n : ℝ) + (a + 1)) / Real.Gamma ((n : ℝ) + 1)) *
        (Real.Gamma ((n : ℝ) + (b + 1)) / Real.Gamma ((n : ℝ) + (a + b + 1))) := by
    rw [show (n : ℝ) + a + 1 = (n : ℝ) + (a + 1) by ring,
      show (n : ℝ) + b + 1 = (n : ℝ) + (b + 1) by ring,
      show (n : ℝ) + a + b + 1 = (n : ℝ) + (a + b + 1) by ring]
    field_simp [hGn1.ne', hGnab.ne']
  rw [show (2 ^ (a + b + 1) : ℝ) = K from rfl, hsplit]
  obtain ⟨h1_lo, h1_hi⟩ := hb1 n hn
  obtain ⟨h2_lo, h2_hi⟩ := hb2 n hn
  rw [show (a + 1) - 1 = a by ring] at h1_lo h1_hi
  rw [show (b + 1) - (a + b + 1) = -a by ring] at h2_lo h2_hi
  have hpow_prod : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ a * (n : ℝ) ^ (-a) =
      (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hdiv_lo : (K / D) * (n : ℝ) ^ (-(1 : ℝ)) ≤ K / (2 * (n : ℝ) + a + b + 1) := by
    rw [Real.rpow_neg_one, show (K / D) * (n : ℝ)⁻¹ = K / (D * (n : ℝ)) by ring_nf]
    exact div_le_div_of_nonneg_left hK.le h2n_pos hlin_hi
  have hdiv_hi : K / (2 * (n : ℝ) + a + b + 1) ≤ K * (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, show K * (n : ℝ)⁻¹ = K / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_left hK.le hn_pos (by linarith)
  have h1_nn : 0 ≤ Real.Gamma ((n : ℝ) + (a + 1)) / Real.Gamma ((n : ℝ) + 1) :=
    div_nonneg hGna1.le hGn1.le
  have h2_nn : 0 ≤ Real.Gamma ((n : ℝ) + (b + 1)) / Real.Gamma ((n : ℝ) + (a + b + 1)) :=
    div_nonneg hGnb1.le hGnab.le
  refine ⟨?_, ?_⟩
  · calc (K / D) * c1 * c2 * (n : ℝ) ^ (-(1 : ℝ)) =
          ((K / D) * (n : ℝ) ^ (-(1 : ℝ))) * (c1 * (n : ℝ) ^ a) * (c2 * (n : ℝ) ^ (-a)) := by
            (conv_lhs => rw [← hpow_prod]); ring
      _ ≤ _ := mul_le_mul (mul_le_mul hdiv_lo h1_lo
          (mul_nonneg hc1.le (Real.rpow_nonneg hn_pos.le _)) (div_nonneg hK.le h2n_pos.le))
          h2_lo (mul_nonneg hc2.le (Real.rpow_nonneg hn_pos.le _))
          (mul_nonneg (div_nonneg hK.le h2n_pos.le) h1_nn)
  · calc (K / (2 * (n : ℝ) + a + b + 1)) *
          (Real.Gamma ((n : ℝ) + (a + 1)) / Real.Gamma ((n : ℝ) + 1)) *
          (Real.Gamma ((n : ℝ) + (b + 1)) / Real.Gamma ((n : ℝ) + (a + b + 1))) ≤
          (K * (n : ℝ) ^ (-(1 : ℝ))) * (C1 * (n : ℝ) ^ a) * (C2 * (n : ℝ) ^ (-a)) :=
          mul_le_mul (mul_le_mul hdiv_hi h1_hi h1_nn
            (mul_nonneg hK.le (Real.rpow_nonneg hn_pos.le _))) h2_hi h2_nn (by positivity)
      _ = K * C1 * C2 * (n : ℝ) ^ (-(1 : ℝ)) := by (conv_rhs => rw [← hpow_prod]); ring

/-! ### Power-weighted Jacobi integrals and $\sin\theta$ Fourier--Jacobi coefficients -/

private lemma intervalIntegrable_unit_rpow_mul_continuousOn {r s : ℝ} (hr : -1 < r) (hs : -1 < s)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable (fun u ↦ u ^ r * (1 - u) ^ s * f u) MeasureTheory.volume 0 1 := by
  have hw : IntervalIntegrable (fun u : ℝ ↦ u ^ r * (1 - u) ^ s) MeasureTheory.volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := r + 1) (b := s + 1)
        (by linarith) (by linarith) (u := 0) (v := 1)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  exact hw.mul_continuousOn (by rwa [Set.uIcc_of_le zero_le_one])

private lemma intervalIntegrable_sub_Icc {f : ℝ → ℝ} {a b u v : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    IntervalIntegrable f MeasureTheory.volume u v :=
  hf.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le huv]
    exact Set.Icc_subset_Icc hau hvb)

private lemma intervalIntegrable_rpow_jacobiWeight_one_sub_two_mul (k : ℕ) {p a b : ℝ}
    (hap : -1 < a + p) (hb : -1 < b) :
    IntervalIntegrable
      (fun u ↦ u ^ p * (u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b k).eval (1 - 2 * u)))
      MeasureTheory.volume 0 1 := by
  have hc : ContinuousOn (fun u : ℝ ↦ (jacobiPoly ℝ a b k).eval (1 - 2 * u)) (Set.Icc 0 1) :=
    ((Polynomial.continuous (jacobiPoly ℝ a b k)).comp
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  refine (intervalIntegrable_unit_rpow_mul_continuousOn hap hb hc).congr_ae ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hup : u ^ p * u ^ a = u ^ (a + p) := by rw [← Real.rpow_add hu.1, add_comm]
  dsimp only
  linear_combination -((1 - u) ^ b * (jacobiPoly ℝ a b k).eval (1 - 2 * u)) * hup

private lemma hasDerivAt_unit_jacobiWeight_mul_jacobiPoly_succ (a b : ℝ) (m : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ t ^ (a + 1) * (1 - t) ^ (b + 1) *
        (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * t))
      (((m : ℝ) + 1) * (u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b (m + 1)).eval (1 - 2 * u))) u := by
  let H : ℝ → ℝ := fun y ↦
    (1 - y) ^ (a + 1) * (1 + y) ^ (b + 1) * (jacobiPoly ℝ (a + 1) (b + 1) m).eval y
  have hx : 1 - 2 * u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hH := hasDerivAt_jacobiWeight_mul_jacobiPoly_succ a b m hx
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
  have hcomp := (hH.comp u hlin).const_mul ((2 : ℝ) ^ (-(a + b + 2)))
  have heq : (fun t ↦ (2 : ℝ) ^ (-(a + b + 2)) * H (1 - 2 * t)) =ᶠ[nhds u]
      fun t ↦ t ^ (a + 1) * (1 - t) ^ (b + 1) *
        (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    have h2p : (2 : ℝ) ^ (-(a + b + 2)) * ((2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (b + 1)) = 1 := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num; ring_nf; rw [Real.rpow_zero]
    have h1 : (1 - (1 - 2 * t)) ^ (a + 1) = (2 : ℝ) ^ (a + 1) * t ^ (a + 1) := by
      rw [show 1 - (1 - 2 * t) = 2 * t by ring, Real.mul_rpow (by norm_num) ht.1.le]
    have h2 : (1 + (1 - 2 * t)) ^ (b + 1) = (2 : ℝ) ^ (b + 1) * (1 - t) ^ (b + 1) := by
      rw [show 1 + (1 - 2 * t) = 2 * (1 - t) by ring,
        Real.mul_rpow (by norm_num) (by linarith [ht.2])]
    dsimp [H]
    rw [h1, h2]
    linear_combination
      (t ^ (a + 1) * (1 - t) ^ (b + 1) * (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * t)) * h2p
  refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have h2p : (2 : ℝ) ^ (-(a + b + 2)) * ((2 : ℝ) ^ a * (2 : ℝ) ^ b * 4) = 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    ring_nf; rw [Real.rpow_zero]
  have h1 : (1 - (1 - 2 * u)) ^ a = (2 : ℝ) ^ a * u ^ a := by
    rw [show 1 - (1 - 2 * u) = 2 * u by ring, Real.mul_rpow (by norm_num) hu.1.le]
  have h2 : (1 + (1 - 2 * u)) ^ b = (2 : ℝ) ^ b * (1 - u) ^ b := by
    rw [show 1 + (1 - 2 * u) = 2 * (1 - u) by ring,
      Real.mul_rpow (by norm_num) (by linarith [hu.2])]
  rw [h1, h2]
  linear_combination
    (((m : ℝ) + 1) * u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b (m + 1)).eval (1 - 2 * u)) * h2p

/-- Closed-form integration-by-parts identity for power-weighted Jacobi integrals on `[0, 1]`:
for `-1 < a + p` and `-1 < b`,
`∫ u in 0..1, u ^ p * (u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b k).eval (1 - 2 * u))` equals
`((ascPochhammer ℝ k).eval (-p) / k!) * ∫ u in 0..1, u ^ (a + p) * (1 - u) ^ (b + k)`. -/
theorem integral_rpow_jacobiPoly_one_sub_two_mul (k : ℕ) {p a b : ℝ}
    (hap : -1 < a + p) (hb : -1 < b) :
    ∫ u in (0 : ℝ)..1,
        u ^ p * (u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b k).eval (1 - 2 * u)) =
      ((ascPochhammer ℝ k).eval (-p) / (k.factorial : ℝ)) *
        ∫ u in (0 : ℝ)..1, u ^ (a + p) * (1 - u) ^ (b + (k : ℝ)) := by
  induction k generalizing p a b with
  | zero =>
    simp only [jacobiPoly_zero, eval_one, mul_one, ascPochhammer_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Nat.cast_zero, add_zero, one_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [← mul_assoc, ← Real.rpow_add hu.1, add_comm p a]
  | succ m ih =>
    let f : ℝ → ℝ := fun u ↦
      u ^ p * (u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b (m + 1)).eval (1 - 2 * u))
    let g : ℝ → ℝ := fun u ↦
      u ^ (p - 1) * (u ^ (a + 1) * (1 - u) ^ (b + 1) *
        (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * u))
    let W : ℝ → ℝ := fun u ↦
      u ^ (a + 1) * (1 - u) ^ (b + 1) * (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * u)
    let W' : ℝ → ℝ := fun u ↦
      ((m : ℝ) + 1) * (u ^ a * (1 - u) ^ b * (jacobiPoly ℝ a b (m + 1)).eval (1 - 2 * u))
    have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
      intervalIntegrable_rpow_jacobiWeight_one_sub_two_mul (m + 1) hap hb
    have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
      intervalIntegrable_rpow_jacobiWeight_one_sub_two_mul m (by linarith) (by linarith)
    have hibp_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ((m : ℝ) + 1) * ∫ t in ε..(1 - ε), f t =
          (1 - ε) ^ p * W (1 - ε) - ε ^ p * W ε - p * ∫ t in ε..(1 - ε), g t := by
      intro ε hε
      have hε_le : ε ≤ 1 - ε := by linarith [hε.2]
      have hIcc_pos : ∀ t ∈ Set.Icc ε (1 - ε), 0 < t ∧ 0 < 1 - t := fun t ht ↦
        ⟨lt_of_lt_of_le hε.1 ht.1, by linarith [ht.2, hε.1]⟩
      have hu_cont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.uIcc ε (1 - ε)) := by
        rw [Set.uIcc_of_le hε_le]
        exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_pos t ht).1.ne'
      have hW_cont : ContinuousOn W (Set.uIcc ε (1 - ε)) := by
        rw [Set.uIcc_of_le hε_le]
        refine ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_pos t ht).1.ne').mul
          ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
            Or.inl (hIcc_pos t ht).2.ne')).mul ?_
        exact ((Polynomial.continuous (jacobiPoly ℝ (a + 1) (b + 1) m)).comp
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      have hu'_int : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1))
          MeasureTheory.volume ε (1 - ε) := by
        refine (ContinuousOn.intervalIntegrable_of_Icc hε_le) ?_
        exact continuousOn_const.mul
          (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_pos t ht).1.ne')
      have hW'_int : IntervalIntegrable W' MeasureTheory.volume ε (1 - ε) := by
        refine (ContinuousOn.intervalIntegrable_of_Icc hε_le) ?_
        refine continuousOn_const.mul
          (((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hIcc_pos t ht).1.ne').mul
            ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
              Or.inl (hIcc_pos t ht).2.ne')).mul ?_)
        exact ((Polynomial.continuous (jacobiPoly ℝ a b (m + 1))).comp
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun t : ℝ ↦ t ^ p) (v := W) (u' := fun t : ℝ ↦ p * t ^ (p - 1)) (v' := W')
        hu_cont hW_cont
        (fun t ht ↦ by
          rw [min_eq_left hε_le, max_eq_right hε_le] at ht
          exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hε.1 ht.1).ne'))
        (fun t ht ↦ by
          rw [min_eq_left hε_le, max_eq_right hε_le] at ht
          exact hasDerivAt_unit_jacobiWeight_mul_jacobiPoly_succ a b m
            ⟨lt_trans hε.1 ht.1, lt_of_lt_of_le ht.2 (by linarith [hε.1])⟩)
        hu'_int hW'_int
      have hL : ∫ t in ε..(1 - ε), t ^ p * W' t = ((m : ℝ) + 1) * ∫ t in ε..(1 - ε), f t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [W', f]; ring
      have hR : ∫ t in ε..(1 - ε), (p * t ^ (p - 1)) * W t = p * ∫ t in ε..(1 - ε), g t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [W, g]; ring
      rw [hL, hR] at hibp
      exact hibp
    have hprim_f : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) := by
      simpa only [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hf_int
          (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    have hprim_g : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) (Set.Icc 0 1) := by
      simpa only [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hg_int
          (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    have h1m_mem : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 - ε ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h_mem : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact ⟨hε.1.le, by linarith [hε.2]⟩
    have h1m_tend : Filter.Tendsto (fun ε : ℝ ↦ 1 - ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 1 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds |>.trans (by simp), h1m_mem⟩
    have h0_tend : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, h_mem⟩
    have hf_lim : Filter.Tendsto (fun ε : ℝ ↦ ((m : ℝ) + 1) * ∫ t in ε..(1 - ε), f t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (((m : ℝ) + 1) * ∫ t in (0 : ℝ)..1, f t)) := by
      have hsplit : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ((m : ℝ) + 1) * ∫ t in ε..(1 - ε), f t =
            ((m : ℝ) + 1) * ((∫ t in (0 : ℝ)..(1 - ε), f t) - ∫ t in (0 : ℝ)..ε, f t) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        have hi1 := intervalIntegrable_sub_Icc zero_le_one hf_int le_rfl hε.1.le
          (by linarith [hε.2])
        have hi2 := intervalIntegrable_sub_Icc zero_le_one hf_int hε.1.le
          (by linarith [hε.2] : ε ≤ 1 - ε) (by linarith [hε.1])
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        congr 1; linarith
      have hlim_sub : Filter.Tendsto
          (fun ε : ℝ ↦ ((m : ℝ) + 1) * ((∫ t in (0 : ℝ)..(1 - ε), f t) - ∫ t in (0 : ℝ)..ε, f t))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (((m : ℝ) + 1) * ((∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..0, f t))) :=
        (((hprim_f 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1m_tend).sub
          ((hprim_f 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h0_tend)).const_mul _
      rw [intervalIntegral.integral_same, sub_zero] at hlim_sub
      exact hlim_sub.congr' (hsplit.mono fun _ h ↦ h.symm)
    have hg_lim : Filter.Tendsto (fun ε : ℝ ↦ -p * ∫ t in ε..(1 - ε), g t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-p * ∫ t in (0 : ℝ)..1, g t)) := by
      have hsplit : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          -p * ∫ t in ε..(1 - ε), g t =
            -p * ((∫ t in (0 : ℝ)..(1 - ε), g t) - ∫ t in (0 : ℝ)..ε, g t) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        have hi1 := intervalIntegrable_sub_Icc zero_le_one hg_int le_rfl hε.1.le
          (by linarith [hε.2])
        have hi2 := intervalIntegrable_sub_Icc zero_le_one hg_int hε.1.le
          (by linarith [hε.2] : ε ≤ 1 - ε) (by linarith [hε.1])
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        congr 1; linarith
      have hlim_sub : Filter.Tendsto
          (fun ε : ℝ ↦ -p * ((∫ t in (0 : ℝ)..(1 - ε), g t) - ∫ t in (0 : ℝ)..ε, g t))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (-p * ((∫ t in (0 : ℝ)..1, g t) - ∫ t in (0 : ℝ)..0, g t))) :=
        (((hprim_g 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1m_tend).sub
          ((hprim_g 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h0_tend)).const_mul _
      rw [intervalIntegral.integral_same, sub_zero] at hlim_sub
      exact hlim_sub.congr' (hsplit.mono fun _ h ↦ h.symm)
    have hbd1 : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) ^ p * W (1 - ε))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hrew : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (1 - ε) ^ p * W (1 - ε) =
            (1 - ε) ^ (a + p + 1) * ε ^ (b + 1) *
              (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * (1 - ε)) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        have h1e : 0 < 1 - ε := by linarith [hε.2]
        have hpow : (1 - ε) ^ p * (1 - ε) ^ (a + 1) = (1 - ε) ^ (a + p + 1) := by
          rw [← Real.rpow_add h1e]; ring_nf
        dsimp [W]
        rw [show 1 - (1 - ε) = ε by ring, ← mul_assoc, ← mul_assoc, hpow]
      have hlim : Filter.Tendsto
          (fun ε : ℝ ↦ (1 - ε) ^ (a + p + 1) * ε ^ (b + 1) *
            (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * (1 - ε)))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 ((1 - 0) ^ (a + p + 1) * (0 : ℝ) ^ (b + 1) *
            (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * (1 - 0)))) := by
        refine (((((continuous_const.sub continuous_id).continuousAt.rpow_const
          (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).tendsto).mul
          ((continuous_id.continuousAt.rpow_const
            (Or.inr (by linarith : 0 ≤ b + 1))).tendsto)).mul
          ((Polynomial.continuous _).comp
            (continuous_const.sub (continuous_const.mul
              (continuous_const.sub continuous_id)))).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
      rw [Real.zero_rpow (by linarith : b + 1 ≠ 0), mul_zero, zero_mul] at hlim
      exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
    have hbd0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ p * W ε)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hrew : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ε ^ p * W ε =
            ε ^ (a + p + 1) * (1 - ε) ^ (b + 1) *
              (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * ε) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        have hpow : ε ^ p * ε ^ (a + 1) = ε ^ (a + p + 1) := by
          rw [← Real.rpow_add hε.1]; ring_nf
        dsimp [W]
        rw [← mul_assoc, ← mul_assoc, hpow]
      have hlim : Filter.Tendsto
          (fun ε : ℝ ↦ ε ^ (a + p + 1) * (1 - ε) ^ (b + 1) *
            (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * ε))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 ((0 : ℝ) ^ (a + p + 1) * (1 - 0) ^ (b + 1) *
            (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * 0))) := by
        have hp_cont : Continuous fun t : ℝ ↦
            (jacobiPoly ℝ (a + 1) (b + 1) m).eval (1 - 2 * t) :=
          (Polynomial.continuous _).comp
            (continuous_const.sub (continuous_const.mul continuous_id))
        refine ((((continuous_id.continuousAt.rpow_const
          (Or.inr (by linarith : 0 ≤ a + p + 1))).tendsto).mul
          (((continuous_const.sub continuous_id).continuousAt.rpow_const
            (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).tendsto)).mul
          (hp_cont.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (by linarith : a + p + 1 ≠ 0), zero_mul, zero_mul] at hlim
      exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
    have hrhs_lim : Filter.Tendsto
        (fun ε : ℝ ↦ (1 - ε) ^ p * W (1 - ε) - ε ^ p * W ε - p * ∫ t in ε..(1 - ε), g t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-p * ∫ t in (0 : ℝ)..1, g t)) := by
      have h0 : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) ^ p * W (1 - ε) - ε ^ p * W ε +
          (-p * ∫ t in ε..(1 - ε), g t)) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (0 - 0 + (-p * ∫ t in (0 : ℝ)..1, g t))) :=
        (hbd1.sub hbd0).add hg_lim
      rw [sub_zero, zero_add] at h0
      refine h0.congr (fun ε ↦ by ring)
    have hev_eq : (fun ε : ℝ ↦ ((m : ℝ) + 1) * ∫ t in ε..(1 - ε), f t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε : ℝ ↦ (1 - ε) ^ p * W (1 - ε) - ε ^ p * W ε - p * ∫ t in ε..(1 - ε), g t :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hibp_eps
    have hid : ((m : ℝ) + 1) * ∫ t in (0 : ℝ)..1, f t = -p * ∫ t in (0 : ℝ)..1, g t :=
      tendsto_nhds_unique (hf_lim.congr' hev_eq) hrhs_lim
    have hih := ih (p := p - 1) (a := a + 1) (b := b + 1) (by linarith) (by linarith)
    change ∫ u in (0 : ℝ)..1, g u = _ at hih
    change ∫ u in (0 : ℝ)..1, f u = _
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [show (a + 1) + (p - 1) = a + p by ring,
      show (b + 1) + (m : ℝ) = b + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      show -(p - 1) = -p + 1 by ring] at hih
    calc ∫ u in (0 : ℝ)..1, f u
        = (((m : ℝ) + 1)⁻¹ * (((m : ℝ) + 1) * ∫ u in (0 : ℝ)..1, f u)) := by field_simp [hm1]
      _ = ((m : ℝ) + 1)⁻¹ * (-p * ∫ u in (0 : ℝ)..1, g u) := by rw [hid]
      _ = ((m : ℝ) + 1)⁻¹ * (-p * (((ascPochhammer ℝ m).eval (-p + 1) / (m.factorial : ℝ)) *
            ∫ u in (0 : ℝ)..1, u ^ (a + p) * (1 - u) ^ (b + ((m + 1 : ℕ) : ℝ)))) := by rw [hih]
      _ = ((ascPochhammer ℝ (m + 1)).eval (-p) / ((m + 1).factorial : ℝ)) *
            ∫ u in (0 : ℝ)..1, u ^ (a + p) * (1 - u) ^ (b + ((m + 1 : ℕ) : ℝ)) := by
          rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
            Nat.factorial_succ]
          push_cast; field_simp [hm1, hm_fac]

private lemma intervalIntegrable_sin_rpow_quarter' {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t ↦ Real.sin t ^ p) MeasureTheory.volume 0 (Real.pi / 4) := by
  by_cases hp0 : 0 ≤ p
  · exact (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0).intervalIntegrable
  · push Not at hp0
    have hdom : IntervalIntegrable (fun t ↦ (2 / Real.pi) ^ p * t ^ p) MeasureTheory.volume
        0 (Real.pi / 4) :=
      (intervalIntegral.intervalIntegrable_rpow' hp).const_mul _
    refine hdom.mono_fun ((Real.continuous_sin.measurable.pow_const p).aestronglyMeasurable) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by positivity)] at ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ Real.pi / 2 := ht.2.trans (by linarith [Real.pi_pos])
    have hsin_le : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht_pos.le ht_le
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (ht_le.trans_lt (by linarith [Real.pi_pos]))
    have hrp : Real.sin t ^ p ≤ (2 / Real.pi * t) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsin_le hp0.le
    rw [Real.mul_rpow (by positivity) ht_pos.le] at hrp
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le p),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) p)
        (Real.rpow_nonneg ht_pos.le p))]
    exact hrp

private lemma intervalIntegrable_sin_cos_rpow' {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (fun t ↦ Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1))
      MeasureTheory.volume 0 (Real.pi / 2) := by
  have h1 : IntervalIntegrable (fun t ↦ Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1))
      MeasureTheory.volume 0 (Real.pi / 4) := by
    refine (intervalIntegrable_sin_rpow_quarter' (by linarith)).mul_continuousOn ?_
    refine Real.continuous_cos.continuousOn.rpow_const fun t ht ↦ Or.inl ?_
    rw [Set.uIcc_of_le (by positivity)] at ht
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos],
      by linarith [ht.2, Real.pi_pos]⟩).ne'
  have h2 : IntervalIntegrable (fun t ↦ Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1))
      MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) := by
    have hcos : IntervalIntegrable (fun t ↦ Real.cos t ^ (2 * β + 1))
        MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) := by
      have hsub := (intervalIntegrable_sin_rpow_quarter' (p := 2 * β + 1)
        (by linarith)).comp_sub_left (Real.pi / 2)
      rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hsub
      exact hsub.symm.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ by
        simp [Real.sin_pi_div_two_sub])
    have hg : ContinuousOn (fun t ↦ Real.sin t ^ (2 * α + 1))
        (Set.uIcc (Real.pi / 4) (Real.pi / 2)) := by
      refine Real.continuous_sin.continuousOn.rpow_const fun t ht ↦ Or.inl ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2, Real.pi_pos])).ne'
    exact hcos.continuousOn_mul hg
  exact h1.trans h2

private lemma integral_sin_cos_rpow_eq_unit {p q : ℝ} (hp : -1 < p) (hq : -1 < q)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t ^ (2 * p + 1) * Real.cos t ^ (2 * q + 1) * h (Real.cos (2 * t)) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q * h (1 - 2 * u) := by
  let F : ℝ → ℝ := fun t ↦
    Real.sin t ^ (2 * p + 1) * Real.cos t ^ (2 * q + 1) * h (Real.cos (2 * t))
  let G : ℝ → ℝ := fun u ↦ u ^ p * (1 - u) ^ q * h (1 - 2 * u)
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 (Real.pi / 2) := by
    refine ((intervalIntegrable_sin_cos_rpow' hp hq).continuousOn_mul
      (g := fun t ↦ h (Real.cos (2 * t))) ?_).congr_ae
      (MeasureTheory.ae_of_all _ fun t ↦ by dsimp [F]; ring)
    exact (hh.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    intervalIntegrable_unit_rpow_mul_continuousOn hp hq
      ((hh.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn)
  have hsub_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      ∫ t in ε..(Real.pi / 2 - ε), F t =
        (1 / 2 : ℝ) * ∫ u in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), G u := by
    intro ε hε
    let φ : ℝ → ℝ := fun t ↦ Real.sin t ^ 2
    let φ' : ℝ → ℝ := fun t ↦ 2 * Real.sin t * Real.cos t
    have hε_le : ε ≤ Real.pi / 2 - ε := by linarith [hε.2]
    have hφ'_cont : ContinuousOn φ' (Set.uIcc ε (Real.pi / 2 - ε)) :=
      ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).continuousOn
    have himage : ∀ u ∈ φ '' Set.uIcc ε (Real.pi / 2 - ε), u ∈ Set.Ioo (0 : ℝ) 1 := by
      rintro u ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le hε_le] at ht
      have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
      have hs := Real.sin_pos_of_pos_of_lt_pi ht_Ioo.1 (ht_Ioo.2.trans (by linarith [Real.pi_pos]))
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_Ioo.1, Real.pi_pos], ht_Ioo.2⟩
      exact ⟨sq_pos_of_pos hs, by linarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos hc]⟩
    have hG_cont : ContinuousOn G (φ '' Set.uIcc ε (Real.pi / 2 - ε)) :=
      (((continuousOn_id.rpow_const fun u hu ↦ Or.inl (himage u hu).1.ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
          Or.inl (sub_pos.mpr (himage u hu).2).ne')).mul
        (hh.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn)
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (fun t _ ↦ ((Real.hasDerivAt_sin t).fun_pow 2).congr_deriv (by dsimp [φ']; ring))
      hφ'_cont hG_cont
    have hrew : ∫ t in ε..(Real.pi / 2 - ε), (G ∘ φ) t * φ' t =
        2 * ∫ t in ε..(Real.pi / 2 - ε), F t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hε_le] at ht
      have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
      have hs := Real.sin_pos_of_pos_of_lt_pi ht_Ioo.1 (ht_Ioo.2.trans (by linarith [Real.pi_pos]))
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_Ioo.1, Real.pi_pos], ht_Ioo.2⟩
      have hs2 : (Real.sin t ^ 2) ^ p = Real.sin t ^ (2 * p) := by
        rw [← Real.rpow_two (Real.sin t), ← Real.rpow_mul hs.le]
      have hc2 : (1 - Real.sin t ^ 2) ^ q = Real.cos t ^ (2 * q) := by
        rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by
          linarith [Real.sin_sq_add_cos_sq t],
          ← Real.rpow_two (Real.cos t), ← Real.rpow_mul hc.le]
      have hs1 : Real.sin t ^ (2 * p + 1) = Real.sin t ^ (2 * p) * Real.sin t := by
        rw [Real.rpow_add hs, Real.rpow_one]
      have hc1 : Real.cos t ^ (2 * q + 1) = Real.cos t ^ (2 * q) * Real.cos t := by
        rw [Real.rpow_add hc, Real.rpow_one]
      have hcos2 : 1 - 2 * Real.sin t ^ 2 = Real.cos (2 * t) := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
      dsimp [Function.comp, G, φ, φ', F]
      rw [hs2, hc2, hcos2, hs1, hc1]; ring
    rw [hrew] at hcomp
    linarith
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hprimF : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, F t) (Set.Icc 0 (Real.pi / 2)) := by
    simpa only [Set.uIcc_of_le hpi0] using
      intervalIntegral.continuousOn_primitive_interval' hF_int
        (by rw [Set.uIcc_of_le hpi0]; exact ⟨le_rfl, hpi0⟩)
  have hprimG : ContinuousOn (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, G u) (Set.Icc 0 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hG_int
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hF_lim : Filter.Tendsto (fun ε : ℝ ↦ ∫ t in ε..(Real.pi / 2 - ε), F t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ t in (0 : ℝ)..(Real.pi / 2), F t)) := by
    have h1m_mem : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Real.pi / 2 - ε ∈ Set.Icc 0 (Real.pi / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have h_mem : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Icc 0 (Real.pi / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      exact ⟨hε.1.le, by linarith [hε.2]⟩
    have h1m_t : Filter.Tendsto (fun ε : ℝ ↦ Real.pi / 2 - ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (Real.pi / 2) (Set.Icc 0 (Real.pi / 2))) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds |>.trans (by simp), h1m_mem⟩
    have h0_t : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Icc 0 (Real.pi / 2))) :=
      tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, h_mem⟩
    have hsplit : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∫ t in ε..(Real.pi / 2 - ε), F t =
          (∫ t in (0 : ℝ)..(Real.pi / 2 - ε), F t) - ∫ t in (0 : ℝ)..ε, F t := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      have hi1 := intervalIntegrable_sub_Icc hpi0 hF_int le_rfl hε.1.le (by linarith [hε.2])
      have hi2 := intervalIntegrable_sub_Icc hpi0 hF_int hε.1.le
        (by linarith [hε.2] : ε ≤ Real.pi / 2 - ε) (by linarith [hε.1])
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hlim := ((hprimF (Real.pi / 2) ⟨hpi0, le_rfl⟩).tendsto.comp h1m_t).sub
      ((hprimF 0 ⟨le_rfl, hpi0⟩).tendsto.comp h0_t)
    rw [intervalIntegral.integral_same, sub_zero] at hlim
    exact hlim.congr' (hsplit.mono fun _ h ↦ h.symm)
  have hG_lim : Filter.Tendsto
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ u in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), G u)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, G u)) := by
    have hsin_mem : ∀ ε : ℝ, Real.sin ε ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun ε ↦
      ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
    have hs1_t : Filter.Tendsto (fun ε : ℝ ↦ Real.sin (Real.pi / 2 - ε) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun ε ↦ hsin_mem _⟩
      have hc : Continuous (fun ε : ℝ ↦ Real.sin (Real.pi / 2 - ε) ^ 2) :=
        (Real.continuous_sin.comp (continuous_const.sub continuous_id)).pow 2
      have hc0 : Filter.Tendsto (fun ε : ℝ ↦ Real.sin (Real.pi / 2 - ε) ^ 2) (𝓝 0) (𝓝 1) := by
        simpa using (hc.continuousAt (x := 0)).tendsto
      exact hc0.mono_left nhdsWithin_le_nhds
    have hs0_t : Filter.Tendsto (fun ε : ℝ ↦ Real.sin ε ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun ε ↦ hsin_mem _⟩
      have hs0_c : Continuous (fun ε : ℝ ↦ Real.sin ε ^ 2) := Real.continuous_sin.pow 2
      have hs0 : Filter.Tendsto (fun ε : ℝ ↦ Real.sin ε ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (hs0_c.continuousAt (x := 0)).tendsto
      exact hs0.mono_left nhdsWithin_le_nhds
    have hsplit : ∀ ε : ℝ,
        (1 / 2 : ℝ) * ∫ u in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), G u =
          (1 / 2 : ℝ) *
            ((∫ u in (0 : ℝ)..(Real.sin (Real.pi / 2 - ε) ^ 2), G u) -
              ∫ u in (0 : ℝ)..(Real.sin ε ^ 2), G u) := by
      intro ε
      have hi1 : IntervalIntegrable G MeasureTheory.volume 0 (Real.sin ε ^ 2) :=
        intervalIntegrable_sub_Icc zero_le_one hG_int le_rfl (sq_nonneg _) (Real.sin_sq_le_one _)
      have hi2 : IntervalIntegrable G MeasureTheory.volume
          (Real.sin ε ^ 2) (Real.sin (Real.pi / 2 - ε) ^ 2) :=
        hG_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one]
          exact Set.uIcc_subset_Icc (hsin_mem ε) (hsin_mem (Real.pi / 2 - ε)))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hlim := (((hprimG 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hs1_t).sub
      ((hprimG 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hs0_t)).const_mul (1 / 2 : ℝ)
    rw [intervalIntegral.integral_same, sub_zero] at hlim
    exact hlim.congr (fun ε ↦ (hsplit ε).symm)
  have hev : (fun ε : ℝ ↦ ∫ t in ε..(Real.pi / 2 - ε), F t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ u in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), G u :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)) hsub_eps
  exact tendsto_nhds_unique (hF_lim.congr' hev) hG_lim

/-- The $\sin\theta$ Fourier--Jacobi projection coefficient of the weight `sin θ`, defined for
`-1 < α`, `-1 < β`, and `n : ℕ`. -/
noncomputable def negSinJacobiCoeff (α β : ℝ) (n : ℕ) : ℝ :=
  -(Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1))) *
    projJacobiMult α β n / ((jacobiPoly ℝ α β n).eval 1) ^ 2 *
    ∫ t in (0 : ℝ)..(Real.pi / 2),
      Real.sin t * (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
        Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1)

/-- Definitional unfolding of `Polynomial.negSinJacobiCoeff`. -/
theorem negSinJacobiCoeff_def (α β : ℝ) (n : ℕ) :
    negSinJacobiCoeff α β n =
      -(Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1))) *
        projJacobiMult α β n / ((jacobiPoly ℝ α β n).eval 1) ^ 2 *
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t * (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
            Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1) := by
  rfl

/-- Exact Gamma-function evaluation of the weighted integral
`-∫ t in 0..(π/2), sin t * (jacobiPoly ℝ α β n).eval (cos (2 * t)) * sin t ^ (2 * α + 1) *
  cos t ^ (2 * β + 1)` for `-1 < α`, `-1 < β`, and `n ≥ 1`. -/
theorem integral_neg_sin_mul_jacobiPoly_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    -∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t * (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
          Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1) =
      (Real.Gamma (α + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) + β + 1)) /
        (4 * Real.Gamma (1 / 2) * (n.factorial : ℝ) * Real.Gamma ((n : ℝ) + α + β + 5 / 2)) := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let v : ℝ → ℝ := fun t ↦
    (1 / (2 * (n : ℝ))) * Real.sin t ^ (2 * α + 2) * Real.cos t ^ (2 * β + 2) *
      (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * t))
  let v' : ℝ → ℝ := fun t ↦
    (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
      Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1)
  have hv_cont : ContinuousOn v (Set.uIcc 0 (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hpi0]
    refine (((continuousOn_const.mul (Real.continuous_sin.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith))).mul (Real.continuous_cos.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith))).mul ?_)
    exact ((Polynomial.continuous _).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hv_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' t) t := by
    intro t ht
    let W : ℝ → ℝ := fun u ↦
      u ^ (α + 1) * (1 - u) ^ (β + 1) * (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (1 - 2 * u)
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hu_mem : Real.sin t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sq_pos_of_pos hs, by linarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos hc]⟩
    have hW := hasDerivAt_unit_jacobiWeight_mul_jacobiPoly_succ α β (n - 1) hu_mem
    have hsin2 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t :=
      ((Real.hasDerivAt_sin t).fun_pow 2).congr_deriv (by ring)
    have hcomp := (hW.comp t hsin2).const_mul (1 / (2 * (n : ℝ)))
    have heq : (fun s : ℝ ↦ (1 / (2 * (n : ℝ))) * W (Real.sin s ^ 2)) =ᶠ[nhds t] v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_mem
      have hss := Real.sin_pos_of_pos_of_lt_pi hs_mem.1
        (hs_mem.2.trans (by linarith [Real.pi_pos]))
      have hcs := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs_mem.1, Real.pi_pos], hs_mem.2⟩
      have h1 : (Real.sin s ^ 2) ^ (α + 1) = Real.sin s ^ (2 * α + 2) := by
        rw [← Real.rpow_two (Real.sin s), ← Real.rpow_mul hss.le]; congr 1; ring
      have h2 : (1 - Real.sin s ^ 2) ^ (β + 1) = Real.cos s ^ (2 * β + 2) := by
        rw [show 1 - Real.sin s ^ 2 = Real.cos s ^ 2 by linarith [Real.sin_sq_add_cos_sq s],
          ← Real.rpow_two (Real.cos s), ← Real.rpow_mul hcs.le]; congr 1; ring
      have hcos2 : 1 - 2 * Real.sin s ^ 2 = Real.cos (2 * s) := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq s]
      dsimp [W, v]
      rw [h1, h2, hcos2]; ring
    refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have h1 : (Real.sin t ^ 2) ^ α = Real.sin t ^ (2 * α) := by
      rw [← Real.rpow_two (Real.sin t), ← Real.rpow_mul hs.le]
    have h2 : (1 - Real.sin t ^ 2) ^ β = Real.cos t ^ (2 * β) := by
      rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
        ← Real.rpow_two (Real.cos t), ← Real.rpow_mul hc.le]
    have hs1 : Real.sin t ^ (2 * α + 1) = Real.sin t ^ (2 * α) * Real.sin t := by
      rw [Real.rpow_add hs, Real.rpow_one]
    have hc1 : Real.cos t ^ (2 * β + 1) = Real.cos t ^ (2 * β) * Real.cos t := by
      rw [Real.rpow_add hc, Real.rpow_one]
    have hcos2 : 1 - 2 * Real.sin t ^ 2 = Real.cos (2 * t) := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [show (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) by exact_mod_cast hsub1, hsub1,
      h1, h2, hcos2]
    dsimp [v']
    rw [hs1, hc1]
    field_simp [hn_ne]
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 (Real.pi / 2) := by
    refine ((intervalIntegrable_sin_cos_rpow' hα hβ).continuousOn_mul
      (g := fun s ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * s))) ?_).congr_ae
      (MeasureTheory.ae_of_all _ fun s ↦ by dsimp [v']; ring)
    exact ((Polynomial.continuous _).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := Real.sin) (v := v) (u' := Real.cos) (v' := v')
    Real.continuous_sin.continuousOn hv_cont
    (fun t _ ↦ Real.hasDerivAt_sin t)
    (fun t ht ↦ hv_deriv t (by rwa [min_eq_left hpi0, max_eq_right hpi0] at ht))
    (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2)) hv'_int
  have hv0 : v 0 = 0 := by simp [v, Real.zero_rpow (by linarith : 2 * α + 2 ≠ 0)]
  have hvpi : v (Real.pi / 2) = 0 := by
    simp [v, Real.zero_rpow (by linarith : 2 * β + 2 ≠ 0)]
  simp only [hv0, hvpi, mul_zero, sub_self, zero_sub] at hibp
  have hibp_eq : -∫ t in (0 : ℝ)..(Real.pi / 2),
      Real.sin t * (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
        Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1) =
      (1 / (2 * (n : ℝ))) * ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t ^ (2 * (α + 1 / 2) + 1) * Real.cos t ^ (2 * (β + 1) + 1) *
          (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * t)) := by
    have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t * (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
          Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1) =
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t * v' t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [v']; ring
    have h2 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t * v t =
        (1 / (2 * (n : ℝ))) * ∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t ^ (2 * (α + 1 / 2) + 1) * Real.cos t ^ (2 * (β + 1) + 1) *
            (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le hpi0] at ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · simp [v, Real.zero_rpow (by linarith : 2 * β + 2 ≠ 0),
          Real.zero_rpow (by linarith : 2 * (β + 1) + 1 ≠ 0)]
      · have hc : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht_lt⟩
        have hcos_pow : Real.cos t * Real.cos t ^ (2 * β + 2) =
            Real.cos t ^ (2 * (β + 1) + 1) := by
          conv_rhs =>
            rw [show (2 * (β + 1) + 1 : ℝ) = 1 + (2 * β + 2) by ring, Real.rpow_add hc,
              Real.rpow_one]
        have hsin_pow : Real.sin t ^ (2 * α + 2) = Real.sin t ^ (2 * (α + 1 / 2) + 1) := by
          congr 1; ring
        dsimp [v]
        rw [hsin_pow]
        linear_combination (1 / (2 * (n : ℝ))) * Real.sin t ^ (2 * (α + 1 / 2) + 1) *
          (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * t)) * hcos_pow
    rw [h1, hibp, neg_neg, h2]
  rw [hibp_eq, integral_sin_cos_rpow_eq_unit (p := α + 1 / 2) (q := β + 1)
    (by linarith) (by linarith) (Polynomial.continuous _)]
  have hunit : ∫ u in (0 : ℝ)..1,
      u ^ (α + 1 / 2) * (1 - u) ^ (β + 1) *
        (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (1 - 2 * u) =
      ∫ u in (0 : ℝ)..1,
        u ^ (-1 / 2 : ℝ) * (u ^ (α + 1) * (1 - u) ^ (β + 1) *
          (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (1 - 2 * u)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hup : u ^ (-1 / 2 : ℝ) * u ^ (α + 1) = u ^ (α + 1 / 2) := by
      rw [← Real.rpow_add hu.1]; ring_nf
    linear_combination -((1 - u) ^ (β + 1) *
      (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (1 - 2 * u)) * hup
  rw [hunit, integral_rpow_jacobiPoly_one_sub_two_mul (n - 1) (p := -1 / 2) (a := α + 1)
    (b := β + 1) (by linarith) (by linarith)]
  have hbeta : ∫ u in (0 : ℝ)..1, u ^ (α + 1 + -1 / 2) * (1 - u) ^ (β + 1 + ↑(n - 1)) =
      ProbabilityTheory.beta (α + 3 / 2) ((n : ℝ) + β + 1) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Nat.cast_sub hn, Nat.cast_one]
    congr 2 <;> ring
  have hpoch : (ascPochhammer ℝ (n - 1)).eval (-(-1 / 2 : ℝ)) =
      Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma (1 / 2) := by
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← Real.Gamma_add_nat_div_Gamma_eq (1 / 2 : ℝ) (fun k _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      Nat.cast_sub hn, Nat.cast_one]
    congr 2; ring
  have hfac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hn)
  rw [hbeta, hpoch, ProbabilityTheory.beta,
    show α + 3 / 2 + ((n : ℝ) + β + 1) = (n : ℝ) + α + β + 5 / 2 by ring]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hGhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGsum : Real.Gamma ((n : ℝ) + α + β + 5 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc (1 / (2 * (n : ℝ))) * ((1 / 2 : ℝ) *
        ((Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma (1 / 2) / ((n - 1).factorial : ℝ)) *
          (Real.Gamma (α + 3 / 2) * Real.Gamma ((n : ℝ) + β + 1) /
            Real.Gamma ((n : ℝ) + α + β + 5 / 2))))
      = (Real.Gamma (α + 3 / 2) * Real.Gamma ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) + β + 1)) /
          (4 * Real.Gamma (1 / 2) * ((n : ℝ) * ((n - 1).factorial : ℝ)) *
            Real.Gamma ((n : ℝ) + α + β + 5 / 2)) := by
        field_simp [hn_ne, hGhalf, hGsum, hfac_ne]; ring
    _ = _ := by rw [hfac]

/-- Exact Gamma-function representation of `negSinJacobiCoeff α β n` for `-1 < α`, `-1 < β`,
and `n ≥ 1`. -/
theorem negSinJacobiCoeff_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    negSinJacobiCoeff α β n =
      (Real.Gamma (α + 3 / 2) / (4 * Real.Gamma (1 / 2))) *
        (2 * (n : ℝ) + α + β + 1) *
        (Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) + α + 1)) *
        (Real.Gamma ((n : ℝ) + α + β + 1) / Real.Gamma ((n : ℝ) + α + β + 5 / 2)) := by
  have hI := integral_neg_sin_mul_jacobiPoly_eq hα hβ hn
  have heval : (jacobiPoly ℝ α β n).eval 1 =
      Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * Real.Gamma (α + 1)) := by
    rw [eval_one_jacobiPoly_eq_ascPochhammer,
      ← Real.Gamma_add_nat_div_Gamma_eq (α + 1) (fun k _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      add_comm (α + 1) (n : ℝ), ← add_assoc]
    ring
  have hPoch1 : (ascPochhammer ℝ (n - 1)).eval (α + β + 2) =
      Real.Gamma ((n : ℝ) + α + β + 1) / Real.Gamma (α + β + 2) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (α + β + 2) (fun k _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      Nat.cast_sub hn, Nat.cast_one]
    congr 2; ring
  have hPoch2 : (ascPochhammer ℝ n).eval (α + 1) =
      Real.Gamma ((n : ℝ) + α + 1) / Real.Gamma (α + 1) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (α + 1) (fun k _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      add_comm (α + 1) (n : ℝ), ← add_assoc]
  have hPoch3 : (ascPochhammer ℝ n).eval (β + 1) =
      Real.Gamma ((n : ℝ) + β + 1) / Real.Gamma (β + 1) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (β + 1) (fun k _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]),
      add_comm (β + 1) (n : ℝ), ← add_assoc]
  have hmult : projJacobiMult α β n =
      (2 * (n : ℝ) + α + β + 1) *
        (Real.Gamma ((n : ℝ) + α + β + 1) / Real.Gamma (α + β + 2)) *
        (Real.Gamma ((n : ℝ) + α + 1) / Real.Gamma (α + 1)) /
        ((n.factorial : ℝ) * (Real.Gamma ((n : ℝ) + β + 1) / Real.Gamma (β + 1))) := by
    rw [projJacobiMult_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hn)),
      hPoch1, hPoch2, hPoch3]
  have hrew : negSinJacobiCoeff α β n =
      (Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1))) *
        projJacobiMult α β n / ((jacobiPoly ℝ α β n).eval 1) ^ 2 *
        (-∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t * (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
            Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1)) := by
    rw [negSinJacobiCoeff_def]; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : Real.Gamma (α + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGna : Real.Gamma ((n : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGnb : Real.Gamma ((n : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGnab5 : Real.Gamma ((n : ℝ) + α + β + 5 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hrew, hI, heval, hmult]
  field_simp [hG1, hG2, hG3, hGhalf, hGna, hGnb, hGnab5, hfac]

/-- Positivity of `negSinJacobiCoeff α β n` for all `-1 < α`, `-1 < β`, and `n ≥ 1`. -/
theorem negSinJacobiCoeff_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) : 0 < negSinJacobiCoeff α β n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [negSinJacobiCoeff_eq_gamma hα hβ hn]
  refine mul_pos (mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)))) (by linarith))
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Sharp asymptotic bounds `Θ(n ^ (-(α + 2)))` for `negSinJacobiCoeff α β n` for all `n ≥ 1`
when `-1 < α` and `-1 < β`. -/
theorem neg_sin_jacobiCoeff_asymp {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(α + 2)) ≤ negSinJacobiCoeff α β n ∧
        negSinJacobiCoeff α β n ≤ C * (n : ℝ) ^ (-(α + 2)) := by
  obtain ⟨c1, C1, hc1, hC1, hb1⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by norm_num : (-1 : ℝ) < -1 / 2)
      (by linarith : -1 < α + 1)
  obtain ⟨c2, C2, hc2, hC2, hb2⟩ :=
    Real.gamma_ratio_bounds_of_neg_one_lt (by linarith : -1 < α + β + 1)
      (by linarith : -1 < α + β + 5 / 2)
  let K : ℝ := Real.Gamma (α + 3 / 2) / (4 * Real.Gamma (1 / 2))
  let D : ℝ := 2 + |α + β + 1|
  have hK : 0 < K := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)))
  refine ⟨K * c1 * c2, K * D * C1 * C2, by positivity, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hGna : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGnh : 0 < Real.Gamma ((n : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGnab1 : 0 < Real.Gamma ((n : ℝ) + α + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGnab5 : 0 < Real.Gamma ((n : ℝ) + α + β + 5 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h1_nn : 0 ≤ Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) + α + 1) :=
    div_nonneg hGnh.le hGna.le
  have h2_nn : 0 ≤ Real.Gamma ((n : ℝ) + α + β + 1) / Real.Gamma ((n : ℝ) + α + β + 5 / 2) :=
    div_nonneg hGnab1.le hGnab5.le
  obtain ⟨h1_lo, h1_hi⟩ := hb1 n hn
  obtain ⟨h2_lo, h2_hi⟩ := hb2 n hn
  rw [show (n : ℝ) + (-1 / 2 : ℝ) = (n : ℝ) - 1 / 2 by ring,
    show (n : ℝ) + (α + 1) = (n : ℝ) + α + 1 by ring,
    show (-1 / 2 : ℝ) - (α + 1) = -(α + 3 / 2) by ring] at h1_lo h1_hi
  rw [show (n : ℝ) + (α + β + 1) = (n : ℝ) + α + β + 1 by ring,
    show (n : ℝ) + (α + β + 5 / 2) = (n : ℝ) + α + β + 5 / 2 by ring,
    show (α + β + 1) - (α + β + 5 / 2) = -(3 / 2 : ℝ) by ring] at h2_lo h2_hi
  have hlin_lo : (n : ℝ) ≤ 2 * (n : ℝ) + α + β + 1 := by linarith
  have hlin_hi : 2 * (n : ℝ) + α + β + 1 ≤ D * (n : ℝ) := by
    have hab : α + β + 1 ≤ |α + β + 1| * (n : ℝ) :=
      le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hn1)
    dsimp [D]; linarith
  have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-(α + 3 / 2)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) =
      (n : ℝ) ^ (-(α + 2)) := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
  rw [negSinJacobiCoeff_eq_gamma hα hβ hn]
  refine ⟨?_, ?_⟩
  · calc K * c1 * c2 * (n : ℝ) ^ (-(α + 2)) =
          K * (n : ℝ) * (c1 * (n : ℝ) ^ (-(α + 3 / 2))) *
            (c2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [← hpow_eq]; ring
      _ ≤ Real.Gamma (α + 3 / 2) / (4 * Real.Gamma (1 / 2)) *
            (2 * (n : ℝ) + α + β + 1) *
            (Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) + α + 1)) *
            (Real.Gamma ((n : ℝ) + α + β + 1) / Real.Gamma ((n : ℝ) + α + β + 5 / 2)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin_lo hK.le) h1_lo
            (mul_nonneg hc1.le (Real.rpow_nonneg hn_pos.le _)) (mul_nonneg hK.le (by linarith)))
            h2_lo (mul_nonneg hc2.le (Real.rpow_nonneg hn_pos.le _))
            (mul_nonneg (mul_nonneg hK.le (by linarith)) h1_nn)
  · calc Real.Gamma (α + 3 / 2) / (4 * Real.Gamma (1 / 2)) *
            (2 * (n : ℝ) + α + β + 1) *
            (Real.Gamma ((n : ℝ) - 1 / 2) / Real.Gamma ((n : ℝ) + α + 1)) *
            (Real.Gamma ((n : ℝ) + α + β + 1) / Real.Gamma ((n : ℝ) + α + β + 5 / 2)) ≤
          K * (D * (n : ℝ)) * (C1 * (n : ℝ) ^ (-(α + 3 / 2))) *
            (C2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin_hi hK.le) h1_hi
            h1_nn (by positivity)) h2_hi h2_nn (by positivity)
      _ = K * D * C1 * C2 * (n : ℝ) ^ (-(α + 2)) := by rw [← hpow_eq]; ring

end Polynomial
