module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Jacobi–Anger Cosine Expansions, Arc Integrals, and Neumann Series Bounds

Analytic infrastructure extending `PaperLib.Analysis.SpecialFunctions.Bessel` with
uniform exponential coefficient bounds on integer-order Bessel functions, cosine-type and
folded nonnegative-order Jacobi–Anger expansions, closed-form termwise evaluations over circular
arcs and full-circle cosine moments, and uniform-in-order Neumann and Cauchy–Schwarz series
estimates:

1. **Coefficient domination and summability**: uniform upper bound on `‖Complex.besselJ m z‖` and
   `|Real.besselJ m x|`, exporting `Summable (fun n : ℤ ↦ ‖besselJ n z‖)` and its `ℕ` restriction.
2. **Cosine Jacobi–Anger expansions**: bi-infinite `exp (i z cos θ)` expansion, folded `ℕ`-indexed
   cosine series, and angularly shifted `exp (i z cos (θ - phi))` expansion.
3. **Finite-arc and full-circle Bessel integrals**: exact series evaluation of
   `∫_α^β exp (i z cos (θ - phi)) dθ`, specialization to the symmetric 240-degree arc
   `[ϑ + π / 3, ϑ + 5 π / 3]`, and exact full-circle cosine moment
   `∫_0^{2π} cos(p(θ - phi)) exp (i z cos (θ - ϕ)) dθ = 2π i^p J_p(z) cos(p(phi - ϕ))`.
4. **Uniform-in-order Neumann series bounds**: exact half-tail identity
   `∑_{p ≥ 1} J_p(x)^2 ≤ 1 / 2`, Cauchy–Schwarz / AM–GM bound `∑_{p ≥ 1} |J_p(x)| / p ≤ π / (2 √3)`,
   quadratic bound `∑_{p ≥ 1} J_p(x)^2 / p ≤ 1 / 2`, uniform bound `|sin(2 p π / 3)| ≤ √3 / 2`, and
   finite partial-sum bounds independent of `x` and `N`.

## Main declarations

* `Complex.norm_besselJ_natCast_le`, `Complex.summable_norm_besselJ_natCast`,
  `Complex.summable_norm_besselJ_int`, `Real.abs_besselJ_natCast_le`,
  `Real.summable_abs_besselJ_natCast`: exponential coefficient bounds and absolute summability.
* `Complex.hasSum_jacobiAnger_cos`, `Complex.hasSum_jacobiAnger_cos_nat`,
  `Complex.hasSum_jacobiAnger_cos_sub`: cosine-type Jacobi–Anger expansions on `ℂ`.
* `Complex.hasSum_intervalIntegral_exp_mul_cos`,
  `Complex.hasSum_intervalIntegral_exp_mul_cos_arc`,
  `Complex.intervalIntegral_cos_mul_exp_mul_cos`: exact arc and full-circle Jacobi–Anger integrals.
* `Real.hasSum_besselJ_sq_succ`, `Real.tsum_besselJ_sq_succ_le`,
  `Real.summable_abs_besselJ_div`, `Real.tsum_abs_besselJ_div_le`, `Real.sum_abs_besselJ_div_le`,
  `Real.summable_besselJ_sq_div`, `Real.tsum_besselJ_sq_div_le`, `Real.sum_besselJ_sq_div_le`,
  `Real.abs_sin_two_mul_pi_div_three_le`, `Real.tsum_abs_besselJ_sin_div_le`,
  `Real.tsum_besselJ_sq_sin_div_le`: uniform-in-order and uniform-in-truncation Neumann estimates.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Real Topology

private lemma hasSum_fold_succ_of_int {E : Type*} [NormedAddCommGroup E]
    {f : ℤ → E} {L : E} (hf : HasSum f L) :
    HasSum (fun p : ℕ ↦ f ((p + 1 : ℕ) : ℤ) + f (-((p + 1 : ℕ) : ℤ))) (L - f 0) := by
  have h := (hasSum_nat_add_iff' 1).mpr hf.nat_add_neg
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero,
    show L + f 0 - (f 0 + f 0) = L - f 0 by abel] at h
  exact h

namespace Complex

/-! ### Exponential Coefficient Bounds and Absolute Summability -/

/-- Uniform exponential domination bound on `‖Complex.besselJ m z‖` for nonnegative integer order
`m : ℕ`. -/
theorem norm_besselJ_natCast_le (m : ℕ) (z : ℂ) :
    ‖besselJ m z‖ ≤ Real.exp ((‖z‖ / 2) ^ 2) * ((‖z‖ / 2) ^ m / m.factorial) := by
  set C : ℝ := Real.exp ((‖z‖ / 2) ^ 2)
  have hterm_le (j : ℕ) :
      ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
        (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
    have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
    calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
        ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
      _ = (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by ring
  have hsum_dom : HasSum (fun j : ℕ ↦
      (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial))
      (C * ((‖z‖ / 2) ^ m / m.factorial)) := by
    have hexp : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ 2) ^ j / j.factorial) C := by
      simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)
    exact hexp.mul_right _
  have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [← (hasSum_besselJ_natCast m z).tsum_eq]
  exact (norm_tsum_le_tsum_norm hsub_sum).trans
    ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)

/-- Absolute summability of `{Complex.besselJ m z}_{m ∈ ℕ}` for every `z : ℂ`. -/
theorem summable_norm_besselJ_natCast (z : ℂ) :
    Summable fun m : ℕ ↦ ‖besselJ m z‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_besselJ_natCast_le m z)
    ((Real.summable_pow_div_factorial (‖z‖ / 2)).mul_left (Real.exp ((‖z‖ / 2) ^ 2)))

/-- Bi-infinite absolute summability of `{Complex.besselJ n z}_{n ∈ ℤ}` for every `z : ℂ`. -/
theorem summable_norm_besselJ_int (z : ℂ) :
    Summable fun n : ℤ ↦ ‖besselJ n z‖ := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_norm_besselJ_natCast z, (summable_norm_besselJ_natCast z).congr fun m ↦ ?_⟩
  rw [Int.cast_neg, besselJ_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Int.cast_natCast]

end Complex

namespace Real

/-- Uniform exponential domination bound on `|Real.besselJ m x|` for nonnegative integer order
`m : ℕ`. -/
theorem abs_besselJ_natCast_le (m : ℕ) (x : ℝ) :
    |besselJ m x| ≤ Real.exp ((|x| / 2) ^ 2) * ((|x| / 2) ^ m / m.factorial) := by
  have hc := Complex.norm_besselJ_natCast_le m (x : ℂ)
  have heq : (besselJ (m : ℝ) x : ℂ) = Complex.besselJ (m : ℂ) (x : ℂ) := by
    simpa only [Int.cast_natCast] using ofReal_besselJ_intCast (m : ℤ) x
  rw [← heq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hc
  exact hc

/-- Absolute summability of `{Real.besselJ m x}_{m ∈ ℕ}` for every `x : ℝ`. -/
theorem summable_abs_besselJ_natCast (x : ℝ) :
    Summable fun m : ℕ ↦ |besselJ m x| := by
  refine (Complex.summable_norm_besselJ_natCast (x : ℂ)).congr fun m ↦ ?_
  have heq : (besselJ (m : ℝ) x : ℂ) = Complex.besselJ (m : ℂ) (x : ℂ) := by
    simpa only [Int.cast_natCast] using ofReal_besselJ_intCast (m : ℤ) x
  rw [← heq, Complex.norm_real, Real.norm_eq_abs]

end Real

namespace Complex

/-! ### Cosine Jacobi–Anger Expansions -/

private lemma exp_I_mul_pi_div_two : exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  rw [mul_comm, exp_ofReal_mul_I]
  simp

private lemma neg_one_zpow_mul_I_neg_zpow (m : ℕ) :
    (-1 : ℂ) ^ (m : ℤ) * I ^ (-(m : ℤ)) = I ^ m := by
  rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, inv_eq_one_div, div_I]
  congr 1
  ring

/-- Bi-infinite cosine Jacobi–Anger expansion:
`∑_{n ∈ ℤ} J_n(z) i^n exp(i n θ) = exp(i z cos θ)`. -/
theorem hasSum_jacobiAnger_cos (z : ℂ) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ besselJ n z * I ^ n * exp (I * n * θ))
      (exp (I * z * Real.cos θ)) := by
  have h := hasSum_jacobiAnger z (θ + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at h
  refine h.congr_fun fun n ↦ ?_
  have harg : I * (n : ℂ) * ((θ + Real.pi / 2 : ℝ) : ℂ) =
      (n : ℂ) * (I * ((Real.pi / 2 : ℝ) : ℂ)) + I * n * θ := by
    push_cast; ring
  rw [harg, exp_add, exp_int_mul, exp_I_mul_pi_div_two]
  ring

/-- Folded nonnegative-order cosine Jacobi–Anger expansion:
`J_0(z) + 2 ∑_{p ≥ 1} i^p J_p(z) cos(p θ) = exp(i z cos θ)`. -/
theorem hasSum_jacobiAnger_cos_nat (z : ℂ) (θ : ℝ) :
    HasSum (fun p : ℕ ↦
        (if p = 0 then (1 : ℂ) else 2) * I ^ p * besselJ p z * Real.cos (p * θ))
      (exp (I * z * Real.cos θ)) := by
  have hbi := hasSum_jacobiAnger_cos z θ
  have hfold := hasSum_fold_succ_of_int hbi
  have hzero : besselJ (0 : ℤ) z * I ^ (0 : ℤ) * exp (I * (0 : ℤ) * θ) = besselJ 0 z := by
    simp
  rw [hzero] at hfold
  rw [← hasSum_nat_add_iff' 1]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_range_one,
    pow_zero, mul_one, one_mul, Nat.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one]
  refine hfold.congr_fun fun p ↦ ?_
  rw [Int.cast_neg, besselJ_neg_int]
  have hcos :
      exp (I * (((p + 1 : ℕ) : ℤ) : ℂ) * θ) + exp (I * -(((p + 1 : ℕ) : ℤ) : ℂ) * θ) =
        2 * (Real.cos (((p + 1 : ℕ) : ℝ) * θ) : ℂ) := by
    rw [ofReal_cos, Complex.cos,
      show I * (((p + 1 : ℕ) : ℤ) : ℂ) * θ = ↑(((p + 1 : ℕ) : ℝ) * θ) * I by
        simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring,
      show I * -(((p + 1 : ℕ) : ℤ) : ℂ) * θ = (-↑(((p + 1 : ℕ) : ℝ) * θ)) * I by
        simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
    ring
  have hleft :
      besselJ (((p + 1 : ℕ) : ℤ) : ℂ) z * I ^ ((p + 1 : ℕ) : ℤ) =
        besselJ (p + 1 : ℕ) z * I ^ (p + 1) := by
    simp only [Int.cast_natCast, zpow_natCast]
  have hpair :
      (-1 : ℂ) ^ ((p + 1 : ℕ) : ℤ) * besselJ (((p + 1 : ℕ) : ℤ) : ℂ) z *
          I ^ (-((p + 1 : ℕ) : ℤ)) =
        besselJ (p + 1 : ℕ) z * I ^ (p + 1) := by
    calc (-1 : ℂ) ^ ((p + 1 : ℕ) : ℤ) * besselJ (((p + 1 : ℕ) : ℤ) : ℂ) z *
          I ^ (-((p + 1 : ℕ) : ℤ))
        = besselJ (p + 1 : ℕ) z *
            ((-1 : ℂ) ^ ((p + 1 : ℕ) : ℤ) * I ^ (-((p + 1 : ℕ) : ℤ))) := by
          simp only [Int.cast_natCast]; ring
      _ = besselJ (p + 1 : ℕ) z * I ^ (p + 1) := by
          rw [neg_one_zpow_mul_I_neg_zpow]
  rw [hleft, hpair, mul_assoc, mul_assoc, ← mul_add, hcos]
  push_cast
  ring

/-- Shifted cosine Jacobi–Anger expansion for `exp(i z cos(θ - phi))`. -/
theorem hasSum_jacobiAnger_cos_sub (z : ℂ) (θ phi : ℝ) :
    HasSum (fun p : ℕ ↦
        (if p = 0 then (1 : ℂ) else 2) * I ^ p * besselJ p z * Real.cos (p * (θ - phi)))
      (exp (I * z * Real.cos (θ - phi))) :=
  hasSum_jacobiAnger_cos_nat z (θ - phi)

/-! ### Finite-Arc and Full-Circle Bessel Integrals -/

private lemma integral_cos_nat_mul_sub (m : ℕ) (α β phi : ℝ) :
    (∫ θ in α..β, (Real.cos ((m + 1 : ℕ) * (θ - phi)) : ℂ)) =
      2 / (((m + 1 : ℕ) : ℝ) : ℂ) *
        (Real.cos (((m + 1 : ℕ) : ℝ) * (β + α - 2 * phi) / 2) : ℂ) *
        (Real.sin (((m + 1 : ℕ) : ℝ) * (β - α) / 2) : ℂ) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hreal :
      ∫ θ in α..β, Real.cos (((m + 1 : ℕ) : ℝ) * (θ - phi)) =
        2 / ((m + 1 : ℕ) : ℝ) *
          Real.cos (((m + 1 : ℕ) : ℝ) * (β + α - 2 * phi) / 2) *
          Real.sin (((m + 1 : ℕ) : ℝ) * (β - α) / 2) := by
    let F : ℝ → ℝ := fun θ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * (θ - phi)) / ((m + 1 : ℕ) : ℝ)
    have hF (θ : ℝ) (_ : θ ∈ uIcc α β) :
        HasDerivAt F (Real.cos (((m + 1 : ℕ) : ℝ) * (θ - phi))) θ := by
      have hin : HasDerivAt (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (t - phi))
          ((m + 1 : ℕ) : ℝ) θ := by
        simpa using ((hasDerivAt_id' θ).sub_const phi).const_mul ((m + 1 : ℕ) : ℝ)
      refine ((hin.sin).div_const _).congr_deriv ?_
      field_simp [hm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun θ ↦
        Real.cos (((m + 1 : ℕ) : ℝ) * (θ - phi))).intervalIntegrable α β)]
    dsimp [F]
    rw [← sub_div, Real.sin_sub_sin]
    ring_nf
  have hcast := congrArg (Complex.ofReal) hreal
  rw [← intervalIntegral.integral_ofReal] at hcast
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hcast
  exact hcast

/-- Exact finite-arc Jacobi–Anger integral expansion over `[α, β]`:
`∫_α^β exp(i z cos(θ - phi)) dθ - (β - α) J_0(z) =
4 ∑_{p ≥ 1} i^p / p * J_p(z) cos(p(β + α - 2 phi)/2) sin(p(β - α)/2)`. -/
theorem hasSum_intervalIntegral_exp_mul_cos (z : ℂ) (α β phi : ℝ) :
    HasSum (fun p : ℕ ↦
        4 * I ^ (p + 1) / ((p + 1 : ℕ) : ℂ) * besselJ (p + 1) z *
          Real.cos (((p + 1 : ℕ) : ℝ) * (β + α - 2 * phi) / 2) *
          Real.sin (((p + 1 : ℕ) : ℝ) * (β - α) / 2))
      ((∫ θ in α..β, exp (I * z * Real.cos (θ - phi))) - ((β - α : ℝ) : ℂ) * besselJ 0 z) := by
  let g : ℕ → ℝ → ℂ := fun p θ ↦
    (if p = 0 then (1 : ℂ) else 2) * I ^ p * besselJ p z * Real.cos (p * (θ - phi))
  have hdom : HasSum (fun p : ℕ ↦ ∫ θ in α..β, g p θ)
      (∫ θ in α..β, exp (I * z * Real.cos (θ - phi))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ 2 * ‖besselJ p z‖) (fun p ↦ by fun_prop)
      (fun p ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ (summable_norm_besselJ_natCast z).mul_left 2)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ hasSum_jacobiAnger_cos_sub z θ phi)
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_I, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : ‖if p = 0 then (1 : ℂ) else 2‖ ≤ 2 := by
      split_ifs <;> norm_num
    calc ‖if p = 0 then (1 : ℂ) else 2‖ * ‖besselJ p z‖ * |Real.cos (p * (θ - phi))|
        ≤ 2 * ‖besselJ p z‖ * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = 2 * ‖besselJ p z‖ := mul_one _
  have h0 : ∫ θ in α..β, g 0 θ = ((β - α : ℝ) : ℂ) * besselJ 0 z := by
    simp [g, intervalIntegral.integral_const, Complex.real_smul]
  have htail := (hasSum_nat_add_iff' 1).mpr hdom
  rw [Finset.sum_range_one, h0] at htail
  refine htail.congr_fun fun p ↦ ?_
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_sub]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
    Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

/-- Symmetric 240-degree arc specialization over `[ϑ + π/3, ϑ + 5π/3]`:
`∫_{ϑ+π/3}^{ϑ+5π/3} exp(i z cos(θ - phi)) dθ - (4π/3) J_0(z) =
4 ∑_{p ≥ 1} (-i)^p / p * J_p(z) cos(p(ϑ - phi)) sin(2 p π / 3)`. -/
theorem hasSum_intervalIntegral_exp_mul_cos_arc (z : ℂ) (ϑ phi : ℝ) :
    HasSum (fun p : ℕ ↦
        4 * (-I) ^ (p + 1) / ((p + 1 : ℕ) : ℂ) * besselJ (p + 1) z *
          Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - phi)) *
          Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3))
      ((∫ θ in (ϑ + Real.pi / 3)..(ϑ + 5 * Real.pi / 3),
          exp (I * z * Real.cos (θ - phi))) -
        (4 * (Real.pi : ℂ) / 3) * besselJ 0 z) := by
  have h := hasSum_intervalIntegral_exp_mul_cos z (ϑ + Real.pi / 3) (ϑ + 5 * Real.pi / 3) phi
  have hdiff : (((ϑ + 5 * Real.pi / 3) - (ϑ + Real.pi / 3) : ℝ) : ℂ) =
      4 * (Real.pi : ℂ) / 3 := by
    push_cast; ring
  rw [hdiff] at h
  refine h.congr_fun fun p ↦ ?_
  have harg1 : ((p + 1 : ℕ) : ℝ) * ((ϑ + 5 * Real.pi / 3) + (ϑ + Real.pi / 3) - 2 * phi) / 2 =
      ((p + 1 : ℕ) : ℝ) * (ϑ - phi) + ((p + 1 : ℕ) : ℝ) * Real.pi := by ring
  have harg2 : ((p + 1 : ℕ) : ℝ) * ((ϑ + 5 * Real.pi / 3) - (ϑ + Real.pi / 3)) / 2 =
      2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3 := by ring
  rw [harg1, harg2, Real.cos_add_nat_mul_pi]
  push_cast
  have hneg : (-I) ^ (p + 1) = I ^ (p + 1) * (-1 : ℂ) ^ (p + 1) := by
    rw [← mul_pow]; ring_nf
  rw [hneg]
  ring

private lemma integral_cos_add_mul_cos (p q : ℕ) (ψ : ℝ) :
    (∫ u in (-Real.pi)..Real.pi, (Real.cos (p * u + ψ) : ℂ) * Real.cos (q * u)) =
      if q = p then
        (if p = 0 then 2 * (Real.pi : ℂ) * Real.cos ψ else (Real.pi : ℂ) * Real.cos ψ)
      else 0 := by
  have hcos1 (u : ℝ) : (Real.cos (p * u + ψ) : ℂ) =
      (1 / 2 : ℂ) * (exp (ψ * I) * exp (((p : ℤ) : ℂ) * u * I) +
        exp (-ψ * I) * exp (((-(p : ℤ) : ℤ) : ℂ) * u * I)) := by
    rw [ofReal_cos, Complex.cos, ← exp_add, ← exp_add,
      show (((p * u + ψ : ℝ) : ℂ) * I) = (ψ : ℂ) * I + ((p : ℤ) : ℂ) * u * I by
        push_cast; ring,
      show (-((p * u + ψ : ℝ) : ℂ) * I) = -(ψ : ℂ) * I + ((-(p : ℤ) : ℤ) : ℂ) * u * I by
        push_cast; ring]
    ring
  have hcos2 (u : ℝ) : (Real.cos (q * u) : ℂ) =
      (1 / 2 : ℂ) * (exp (((q : ℤ) : ℂ) * u * I) + exp (((-(q : ℤ) : ℤ) : ℂ) * u * I)) := by
    rw [ofReal_cos, Complex.cos,
      show (((q * u : ℝ) : ℂ) * I) = ((q : ℤ) : ℂ) * u * I by push_cast; ring,
      show (-((q * u : ℝ) : ℂ) * I) = ((-(q : ℤ) : ℤ) : ℂ) * u * I by push_cast; ring]
    ring
  have hprod (u : ℝ) : (Real.cos (p * u + ψ) : ℂ) * Real.cos (q * u) =
      (1 / 4 : ℂ) * exp (ψ * I) * exp (((p + q : ℤ) : ℂ) * u * I) +
        (1 / 4 : ℂ) * exp (ψ * I) * exp (((p - q : ℤ) : ℂ) * u * I) +
        (1 / 4 : ℂ) * exp (-ψ * I) * exp (((q - p : ℤ) : ℂ) * u * I) +
        (1 / 4 : ℂ) * exp (-ψ * I) * exp (((-(p + q : ℤ) : ℤ) : ℂ) * u * I) := by
    rw [hcos1 u, hcos2 u]
    have e1 : exp (((p : ℤ) : ℂ) * u * I) * exp (((q : ℤ) : ℂ) * u * I) =
        exp (((p + q : ℤ) : ℂ) * u * I) := by
      rw [← exp_add]
      congr 1
      simp only [Int.cast_add, Int.cast_natCast]
      ring
    have e2 : exp (((p : ℤ) : ℂ) * u * I) * exp (((-(q : ℤ) : ℤ) : ℂ) * u * I) =
        exp (((p - q : ℤ) : ℂ) * u * I) := by
      rw [← exp_add]
      congr 1
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast]
      ring
    have e3 : exp (((-(p : ℤ) : ℤ) : ℂ) * u * I) * exp (((q : ℤ) : ℂ) * u * I) =
        exp (((q - p : ℤ) : ℂ) * u * I) := by
      rw [← exp_add]
      congr 1
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast]
      ring
    have e4 : exp (((-(p : ℤ) : ℤ) : ℂ) * u * I) * exp (((-(q : ℤ) : ℤ) : ℂ) * u * I) =
        exp (((-(p + q : ℤ) : ℤ) : ℂ) * u * I) := by
      rw [← exp_add]
      congr 1
      simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast]
      ring
    linear_combination (1 / 4 : ℂ) * exp (ψ * I) * (e1 + e2) +
      (1 / 4 : ℂ) * exp (-ψ * I) * (e3 + e4)
  have hcc (c : ℂ) (k : ℤ) :
      IntervalIntegrable (fun u : ℝ ↦ c * exp ((k : ℂ) * u * I)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun u : ℝ ↦ c * exp ((k : ℂ) * u * I)).intervalIntegrable _ _
  simp_rw [hprod]
  rw [intervalIntegral.integral_add
      (((hcc _ _).add (hcc _ _)).add (hcc _ _)) (hcc _ _),
    intervalIntegral.integral_add ((hcc _ _).add (hcc _ _)) (hcc _ _),
    intervalIntegral.integral_add (hcc _ _) (hcc _ _)]
  simp_rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
  have hcos_id : (Real.cos ψ : ℂ) = (1 / 2 : ℂ) * (exp (ψ * I) + exp (-ψ * I)) := by
    rw [ofReal_cos, Complex.cos]; ring
  by_cases hqp : q = p
  · subst hqp
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [CharP.cast_eq_zero, add_zero, sub_self, neg_zero, ↓reduceIte]
      rw [hcos_id]; ring
    · have hpq : ((q : ℤ) + q) ≠ 0 := by omega
      have hnpq : -((q : ℤ) + q) ≠ 0 := by omega
      simp only [hq.ne', ↓reduceIte, hpq, hnpq, sub_self, mul_zero, add_zero, zero_add]
      rw [hcos_id]; ring
  · have h1 : (p : ℤ) + q ≠ 0 := by omega
    have h2 : (p : ℤ) - q ≠ 0 := by omega
    have h3 : (q : ℤ) - p ≠ 0 := by omega
    have h4 : -((p : ℤ) + q) ≠ 0 := by omega
    simp only [hqp, ↓reduceIte, h1, h2, h3, h4, mul_zero, add_zero]

/-- Exact full-circle cosine moment integral:
`∫_0^{2π} cos(p(θ - phi)) exp(i z cos(θ - ϕ)) dθ = 2π i^p J_p(z) cos(p(phi - ϕ))`. -/
theorem intervalIntegral_cos_mul_exp_mul_cos (p : ℕ) (z : ℂ) (phi ϕ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos (p * (θ - phi)) : ℂ) * exp (I * z * Real.cos (θ - ϕ)) =
      2 * (Real.pi : ℂ) * I ^ p * besselJ p z * Real.cos (p * (phi - ϕ)) := by
  let F : ℝ → ℂ := fun θ ↦ (Real.cos (p * (θ - phi)) : ℂ) * exp (I * z * Real.cos (θ - ϕ))
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    dsimp only [F]
    rw [show (p : ℝ) * (θ + 2 * Real.pi - phi) = p * (θ - phi) + p * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi,
      show θ + 2 * Real.pi - ϕ = (θ - ϕ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
      ∫ u in (-Real.pi)..Real.pi, F (u + ϕ) := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ
        = ∫ θ in (ϕ - Real.pi)..((ϕ - Real.pi) + 2 * Real.pi), F θ := by
          simpa using hper.intervalIntegral_add_eq 0 (ϕ - Real.pi)
      _ = ∫ u in (-Real.pi)..Real.pi, F (u + ϕ) := by
          rw [show (ϕ - Real.pi) + 2 * Real.pi = Real.pi + ϕ by ring,
            show ϕ - Real.pi = -Real.pi + ϕ by ring]
          exact (intervalIntegral.integral_comp_add_right F ϕ).symm
  let g : ℕ → ℝ → ℂ := fun q u ↦
    (if q = 0 then (1 : ℂ) else 2) * I ^ q * besselJ q z *
      (Real.cos (p * u + p * (ϕ - phi)) : ℂ) * Real.cos (q * u)
  have hdom : HasSum (fun q : ℕ ↦ ∫ u in (-Real.pi)..Real.pi, g q u)
      (∫ u in (-Real.pi)..Real.pi, F (u + ϕ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ 2 * ‖besselJ q z‖) (fun q ↦ by fun_prop)
      (fun q ↦ ae_of_all _ fun u _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ (summable_norm_besselJ_natCast z).mul_left 2)
      intervalIntegrable_const (ae_of_all _ fun u _ ↦ ?_)
    · dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_I, one_pow, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcoeff : ‖if q = 0 then (1 : ℂ) else 2‖ ≤ 2 := by
        split_ifs <;> norm_num
      calc ‖if q = 0 then (1 : ℂ) else 2‖ * ‖besselJ q z‖ *
            |Real.cos (p * u + p * (ϕ - phi))| * |Real.cos (q * u)|
          ≤ 2 * ‖besselJ q z‖ * 1 * 1 := by
            gcongr <;> exact Real.abs_cos_le_one _
        _ = 2 * ‖besselJ q z‖ := by ring
    · have hcos := (hasSum_jacobiAnger_cos_nat z u).mul_left
        (Real.cos (p * u + p * (ϕ - phi)) : ℂ)
      convert hcos using 1
      · ext q
        dsimp only [g]
        ring
      · simp only [F, add_sub_cancel_right,
          show (p : ℝ) * (u + ϕ - phi) = p * u + p * (ϕ - phi) by ring]
  have hdom_pull : HasSum (fun q : ℕ ↦
        (if q = 0 then (1 : ℂ) else 2) * I ^ q * besselJ q z *
          ∫ u in (-Real.pi)..Real.pi,
            (Real.cos (p * u + p * (ϕ - phi)) : ℂ) * Real.cos (q * u))
      (∫ u in (-Real.pi)..Real.pi, F (u + ϕ)) := by
    refine hdom.congr_fun fun q ↦ ?_
    dsimp only [g]
    rw [show (fun u ↦ (if q = 0 then (1 : ℂ) else 2) * I ^ q * besselJ q z *
          (Real.cos (p * u + p * (ϕ - phi)) : ℂ) * Real.cos (q * u)) =
        fun u ↦ ((if q = 0 then (1 : ℂ) else 2) * I ^ q * besselJ q z) *
          ((Real.cos (p * u + p * (ϕ - phi)) : ℂ) * Real.cos (q * u)) from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = _
  rw [hshift, ← hdom_pull.tsum_eq]
  simp_rw [integral_cos_add_mul_cos]
  rw [tsum_eq_single p]
  · simp only [↓reduceIte]
    rw [show (p : ℝ) * (ϕ - phi) = -(p * (phi - ϕ)) by ring, Real.cos_neg]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp; ring
    · simp only [hp.ne', ↓reduceIte]; ring
  · intro q hqp
    simp [hqp]

end Complex

namespace Real

/-! ### Uniform-in-Order Neumann and Cauchy–Schwarz Series Bounds -/

/-- Folded positive-order Neumann identity:
`∑_{p ≥ 1} J_p(x)^2 = (1 - J_0(x)^2) / 2` for every `x : ℝ`. -/
theorem hasSum_besselJ_sq_succ (x : ℝ) :
    HasSum (fun p : ℕ ↦ besselJ ((p + 1 : ℕ) : ℝ) x ^ 2) ((1 - besselJ 0 x ^ 2) / 2) := by
  have hfold := hasSum_fold_succ_of_int (hasSum_besselJ_sq x)
  rw [Int.cast_zero] at hfold
  have h2 : HasSum (fun p : ℕ ↦ 2 * besselJ ((p + 1 : ℕ) : ℝ) x ^ 2)
      (1 - besselJ 0 x ^ 2) := by
    refine hfold.congr_fun fun p ↦ ?_
    rw [besselJ_neg_int, mul_pow, Int.cast_natCast]
    have hsq : ((-1 : ℝ) ^ ((p + 1 : ℕ) : ℤ)) ^ 2 = 1 := by
      rw [zpow_natCast, ← pow_mul, mul_comm (p + 1) 2, pow_mul, neg_one_sq, one_pow]
    rw [hsq, one_mul, two_mul]
  simpa using h2.div_const 2

/-- Uniform quadratic Bessel tail bound: `∑_{p ≥ 1} J_p(x)^2 ≤ 1 / 2` for all `x : ℝ`. -/
theorem tsum_besselJ_sq_succ_le (x : ℝ) :
    ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 ≤ 1 / 2 := by
  rw [(hasSum_besselJ_sq_succ x).tsum_eq]
  nlinarith [sq_nonneg (besselJ 0 x)]

private lemma hasSum_one_div_succ_sq :
    HasSum (fun p : ℕ ↦ (1 : ℝ) / ((p + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero] at h
  exact h.congr_fun fun p ↦ by push_cast; rfl

/-- Summability of `p ↦ |J_{p+1}(x)| / (p + 1)` for every `x : ℝ`. -/
theorem summable_abs_besselJ_div (x : ℝ) :
    Summable fun p : ℕ ↦ |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((hasSum_besselJ_sq_succ x).summable.add hasSum_one_div_succ_sq.summable |>.div_const 2)
  have hsq : 0 ≤ (|besselJ ((p + 1 : ℕ) : ℝ) x| - 1 / ((p + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs, one_div_pow] at hsq
  have hle : 2 * |besselJ ((p + 1 : ℕ) : ℝ) x| * (1 / ((p + 1 : ℕ) : ℝ)) ≤
      besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 + 1 / ((p + 1 : ℕ) : ℝ) ^ 2 := by linarith
  calc |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ)
      = (2 * |besselJ ((p + 1 : ℕ) : ℝ) x| * (1 / ((p + 1 : ℕ) : ℝ))) / 2 := by ring
    _ ≤ (besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 + 1 / ((p + 1 : ℕ) : ℝ) ^ 2) / 2 := by gcongr

/-- Uniform-in-`x` Cauchy–Schwarz upper bound:
`∑_{p ≥ 1} |J_p(x)| / p ≤ π / (2 √3)` for every `x : ℝ`. -/
theorem tsum_abs_besselJ_div_le (x : ℝ) :
    ∑' p : ℕ, |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) ≤
      Real.pi / (2 * Real.sqrt 3) := by
  set t : ℝ := Real.pi / Real.sqrt 3
  have ht : 0 < t := by positivity
  have hpoint (p : ℕ) :
      |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) ≤
        (t * besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 + t⁻¹ * (1 / ((p + 1 : ℕ) : ℝ) ^ 2)) / 2 := by
    have hsq : 0 ≤ (Real.sqrt t * |besselJ ((p + 1 : ℕ) : ℝ) x| -
        1 / (Real.sqrt t * ((p + 1 : ℕ) : ℝ))) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have h1 : 2 * (|besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ)) ≤
        t * besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 + t⁻¹ * (1 / ((p + 1 : ℕ) : ℝ) ^ 2) := by
      have hsq' := hsq
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      rw [sub_sq, mul_pow, div_pow, mul_pow, one_pow, sq_abs, hsqt,
        show (1 : ℝ) / (t * ((p + 1 : ℕ) : ℝ) ^ 2) =
          t⁻¹ * (1 / ((p + 1 : ℕ) : ℝ) ^ 2) by simp only [one_div, mul_inv, mul_comm]] at hsq'
      have hcross : 2 * (Real.sqrt t * |besselJ ((p + 1 : ℕ) : ℝ) x|) *
          (1 / (Real.sqrt t * ((p + 1 : ℕ) : ℝ))) =
          2 * (|besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ)) := by
        field_simp [hst, Nat.cast_add_one_ne_zero p]
      linarith
    linarith
  have hdom := (((hasSum_besselJ_sq_succ x).summable.mul_left t).add
    (hasSum_one_div_succ_sq.summable.mul_left t⁻¹)).div_const 2
  have htsum_dom : ∑' p : ℕ,
      (t * besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 + t⁻¹ * (1 / ((p + 1 : ℕ) : ℝ) ^ 2)) / 2 =
      (t * ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 +
        t⁻¹ * ∑' p : ℕ, (1 : ℝ) / ((p + 1 : ℕ) : ℝ) ^ 2) / 2 := by
    rw [tsum_div_const, Summable.tsum_add ((hasSum_besselJ_sq_succ x).summable.mul_left t)
      (hasSum_one_div_succ_sq.summable.mul_left t⁻¹), tsum_mul_left, tsum_mul_left]
  calc ∑' p : ℕ, |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ)
      ≤ ∑' p : ℕ, (t * besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 +
          t⁻¹ * (1 / ((p + 1 : ℕ) : ℝ) ^ 2)) / 2 :=
        (summable_abs_besselJ_div x).tsum_le_tsum hpoint hdom
    _ = (t * ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 +
          t⁻¹ * ∑' p : ℕ, (1 : ℝ) / ((p + 1 : ℕ) : ℝ) ^ 2) / 2 := htsum_dom
    _ ≤ (t * (1 / 2) + t⁻¹ * (Real.pi ^ 2 / 6)) / 2 := by
        have hJ := tsum_besselJ_sq_succ_le x
        rw [hasSum_one_div_succ_sq.tsum_eq]
        gcongr
    _ = Real.pi / (2 * Real.sqrt 3) := by
        dsimp only [t]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        rw [h3]
        ring

/-- Uniform-in-`x` and uniform-in-`N` partial-sum bound:
`∑_{p=1}^N |J_p(x)| / p ≤ π / (2 √3)`. -/
theorem sum_abs_besselJ_div_le (N : ℕ) (x : ℝ) :
    ∑ p ∈ Finset.range N, |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) ≤
      Real.pi / (2 * Real.sqrt 3) :=
  ((summable_abs_besselJ_div x).sum_le_tsum (Finset.range N)
    fun _ _ ↦ by positivity).trans (tsum_abs_besselJ_div_le x)

/-- Summability of `p ↦ J_{p+1}(x)^2 / (p + 1)` for every `x : ℝ`. -/
theorem summable_besselJ_sq_div (x : ℝ) :
    Summable fun p : ℕ ↦ besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ by
    have h1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
    exact div_le_self (sq_nonneg _) h1) (hasSum_besselJ_sq_succ x).summable

/-- Uniform-in-`x` quadratic bound: `∑_{p ≥ 1} J_p(x)^2 / p ≤ 1 / 2` for every `x : ℝ`. -/
theorem tsum_besselJ_sq_div_le (x : ℝ) :
    ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
  have hle : ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) ≤
      ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 := by
    refine (summable_besselJ_sq_div x).tsum_le_tsum (fun p ↦ ?_)
      (hasSum_besselJ_sq_succ x).summable
    exact div_le_self (sq_nonneg _) (by exact_mod_cast Nat.succ_pos p)
  exact hle.trans (tsum_besselJ_sq_succ_le x)

/-- Uniform-in-`x` and uniform-in-`N` quadratic partial-sum bound:
`∑_{p=1}^N J_p(x)^2 / p ≤ 1 / 2`. -/
theorem sum_besselJ_sq_div_le (N : ℕ) (x : ℝ) :
    ∑ p ∈ Finset.range N, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
  ((summable_besselJ_sq_div x).sum_le_tsum (Finset.range N)
    fun _ _ ↦ by positivity).trans (tsum_besselJ_sq_div_le x)

/-- Uniform bound `|sin(2 p π / 3)| ≤ √3 / 2` for every `p : ℕ`. -/
theorem abs_sin_two_mul_pi_div_three_le (p : ℕ) :
    |Real.sin (2 * (p : ℝ) * Real.pi / 3)| ≤ Real.sqrt 3 / 2 := by
  have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  have hmod : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  have hsin : Real.sin (2 * (p : ℝ) * Real.pi / 3) =
      Real.sin (2 * ((p % 3 : ℕ) : ℝ) * Real.pi / 3) := by
    conv_lhs => rw [hdiv]
    push_cast
    rw [show 2 * (3 * ↑(p / 3) + ↑(p % 3)) * Real.pi / 3 =
        2 * ↑(p % 3) * Real.pi / 3 + (p / 3 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  rw [hsin]
  interval_cases p % 3
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, abs_zero]
    positivity
  · rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three, abs_of_nonneg (by positivity)]
  · rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.sin_add_pi, abs_neg, Real.sin_pi_div_three, abs_of_nonneg (by positivity)]

/-- Uniform arc-weighted Bessel disturbance bound:
`∑_{p ≥ 1} (|J_p(x)| / p) |sin(2 p π / 3)| ≤ π / 4` for every `x : ℝ`. -/
theorem tsum_abs_besselJ_sin_div_le (x : ℝ) :
    ∑' p : ℕ, |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) *
      |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)| ≤ Real.pi / 4 := by
  have hpt (p : ℕ) :
      |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) *
        |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)| ≤
        (Real.sqrt 3 / 2) * (|besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ)) := by
    rw [mul_comm (Real.sqrt 3 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_sin_two_mul_pi_div_three_le (p + 1)) (by positivity)
  have hs : Summable fun p : ℕ ↦ |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) *
      |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt
      ((summable_abs_besselJ_div x).mul_left _)
  calc ∑' p : ℕ, |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) *
        |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)|
      ≤ ∑' p : ℕ, (Real.sqrt 3 / 2) *
          (|besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ)) :=
        hs.tsum_le_tsum hpt ((summable_abs_besselJ_div x).mul_left _)
    _ = (Real.sqrt 3 / 2) *
          ∑' p : ℕ, |besselJ ((p + 1 : ℕ) : ℝ) x| / ((p + 1 : ℕ) : ℝ) := tsum_mul_left
    _ ≤ (Real.sqrt 3 / 2) * (Real.pi / (2 * Real.sqrt 3)) :=
        mul_le_mul_of_nonneg_left (tsum_abs_besselJ_div_le x) (by positivity)
    _ = Real.pi / 4 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        norm_num

/-- Uniform arc-weighted quadratic Bessel disturbance bound:
`∑_{p ≥ 1} (J_p(x)^2 / p) |sin(2 p π / 3)| ≤ √3 / 4` for every `x : ℝ`. -/
theorem tsum_besselJ_sq_sin_div_le (x : ℝ) :
    ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) *
      |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)| ≤ Real.sqrt 3 / 4 := by
  have hpt (p : ℕ) :
      besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) *
        |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)| ≤
        (Real.sqrt 3 / 2) * (besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ)) := by
    rw [mul_comm (Real.sqrt 3 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_sin_two_mul_pi_div_three_le (p + 1)) (by positivity)
  have hs : Summable fun p : ℕ ↦ besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) *
      |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt
      ((summable_besselJ_sq_div x).mul_left _)
  calc ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) *
        |Real.sin (2 * ((p + 1 : ℕ) : ℝ) * Real.pi / 3)|
      ≤ ∑' p : ℕ, (Real.sqrt 3 / 2) *
          (besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ)) :=
        hs.tsum_le_tsum hpt ((summable_besselJ_sq_div x).mul_left _)
    _ = (Real.sqrt 3 / 2) *
          ∑' p : ℕ, besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 / ((p + 1 : ℕ) : ℝ) := tsum_mul_left
    _ ≤ (Real.sqrt 3 / 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (tsum_besselJ_sq_div_le x) (by positivity)
    _ = Real.sqrt 3 / 4 := by ring

end Real

end
