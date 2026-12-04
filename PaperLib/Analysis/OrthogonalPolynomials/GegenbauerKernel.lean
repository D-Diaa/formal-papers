module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Localized Gegenbauer Kernels and Spherical Zonal Convolutions

Discrete summation by parts for localized Gegenbauer kernels (Dai–Xu Theorem 2.6.7), spherical
zonal integration and cap measure estimates on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
and uniform `L¹`/`Lᵖ` (`1 ≤ p ≤ ∞`) boundedness of zonal convolutions via Schur's test.

## Main declarations

* `Polynomial.gegenbauerDiffOp`: Gegenbauer recurrence difference operator `D_λ` on sequences
  `ℕ → ℝ`.
* `Polynomial.one_sub_mul_sum_gegenbauerPoly`, `Polynomial.one_sub_pow_mul_sum_gegenbauerPoly`:
  exact single-step and iterated Gegenbauer summation-by-parts identities.
* `Polynomial.iterate_fwdDiff_mul`, `Polynomial.iterate_fwdDiff_inv_add`,
  `Polynomial.abs_iterate_fwdDiff_comp_div_le`: forward-difference Leibniz rule, reciprocal
  difference formula, and mean-value decay bound for rescaled smooth cutoffs.
* `Polynomial.eval_one_gegenbauerPoly_le_rpow`: polynomial growth bound for `C_n^λ(1)`.
* `Polynomial.abs_tsum_gegenbauerPoly_scaling_le`,
  `Polynomial.abs_tsum_iterate_derivative_gegenbauerPoly_le`: angular localization bounds for
  localized Gegenbauer kernels and their `m`-th derivatives.
* `MeasureTheory.sphereZonalNormConst`,
  `MeasureTheory.integral_zonal_uniformSphereMeasure_smul`: polar zonal integration formula on
  `S^{d - 1}` for `2 ≤ d`.
* `MeasureTheory.uniformSphereMeasure_real_closedSphericalCap`,
  `MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds`,
  `MeasureTheory.integral_rpow_div_one_add_mul_le_tail`: spherical cap volume formulas, two-sided
  `r ^ (d - 1)` bounds, and radial decay tail integrals.
* `MeasureTheory.zonalKernel`, `MeasureTheory.integral_abs_zonalKernel_le`,
  `MeasureTheory.eLpNorm_zonalConvolution_le`: localized spherical zonal kernels and uniform
  `L¹`/`Lᵖ` (`1 ≤ p ≤ ∞`) convolution bounds.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section DifferenceOperator

/-- Gegenbauer recurrence difference operator acting on `a : ℕ → ℝ` with parameter `lam`. -/
def gegenbauerDiffOp (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n - ((n : ℝ) / (2 * ((n : ℝ) + lam))) * a (n - 1) -
    (((n : ℝ) + 2 * lam) / (2 * ((n : ℝ) + lam))) * a (n + 1)

/-- Definitional formula for `Polynomial.gegenbauerDiffOp`. -/
theorem gegenbauerDiffOp_def (lam : ℝ) (a : ℕ → ℝ) :
    gegenbauerDiffOp lam a = fun n ↦ a n - ((n : ℝ) / (2 * ((n : ℝ) + lam))) * a (n - 1) -
      (((n : ℝ) + 2 * lam) / (2 * ((n : ℝ) + lam))) * a (n + 1) := rfl

/-- Pointwise evaluation of `Polynomial.gegenbauerDiffOp`. -/
@[simp, grind =]
theorem gegenbauerDiffOp_apply (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    gegenbauerDiffOp lam a n = a n - ((n : ℝ) / (2 * ((n : ℝ) + lam))) * a (n - 1) -
      (((n : ℝ) + 2 * lam) / (2 * ((n : ℝ) + lam))) * a (n + 1) := rfl

/-- At `n = 0` with `lam ≠ 0`, `gegenbauerDiffOp lam a 0 = a 0 - a 1`. -/
theorem gegenbauerDiffOp_zero {lam : ℝ} (hlam : lam ≠ 0) (a : ℕ → ℝ) :
    gegenbauerDiffOp lam a 0 = a 0 - a 1 := by
  simp [gegenbauerDiffOp, div_self (mul_ne_zero two_ne_zero hlam)]

/-- Every constant sequence is annihilated by `gegenbauerDiffOp lam` for `0 < lam`. -/
theorem gegenbauerDiffOp_const {lam : ℝ} (hlam : 0 < lam) (c : ℝ) (n : ℕ) :
    gegenbauerDiffOp lam (fun _ ↦ c) n = 0 := by
  rw [gegenbauerDiffOp_apply]
  field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) n] : 2 * ((n : ℝ) + lam) ≠ 0)]; ring

/-- Shifted forward-difference decomposition of `gegenbauerDiffOp lam a (k + 1)` for `0 < lam`. -/
theorem gegenbauerDiffOp_succ_eq {lam : ℝ} (hlam : 0 < lam) (a : ℕ → ℝ) (k : ℕ) :
    gegenbauerDiffOp lam a (k + 1) =
      -(1 / 2 : ℝ) * (fwdDiff (1 : ℕ))^[2] a k +
      (lam / 2) * (1 / ((k : ℝ) + (lam + 1))) * (fwdDiff (1 : ℕ))^[2] a k -
      lam * (1 / ((k : ℝ) + (lam + 1))) * fwdDiff (1 : ℕ) a (k + 1) := by
  rw [gegenbauerDiffOp_apply]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + (lam + 1) ≠ 0),
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : 2 * ((k : ℝ) + 1 + lam) ≠ 0)]; ring

/-- Nontriviality witness: `gegenbauerDiffOp (1 / 2)` does not vanish on `n ↦ (n : ℝ)`. -/
theorem gegenbauerDiffOp_half_id_ne_zero :
    gegenbauerDiffOp (1 / 2) (fun n : ℕ ↦ (n : ℝ)) 1 ≠ 0 := by
  rw [gegenbauerDiffOp_apply]; norm_num

/-- **Exact Gegenbauer summation-by-parts identity**: multiplying a finitely supported
Gegenbauer expansion by `1 - t` applies `gegenbauerDiffOp lam` to its coefficients. -/
theorem one_sub_mul_sum_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) {M : ℕ} {a : ℕ → ℝ}
    (ha : ∀ n > M, a n = 0) (t : ℝ) :
    (1 - t) * ∑ n ∈ range (M + 1), (2 * (n : ℝ) + 2 * lam) * a n *
        (gegenbauerPoly ℝ lam n).eval t =
      ∑ n ∈ range (M + 2), (2 * (n : ℝ) + 2 * lam) * gegenbauerDiffOp lam a n *
        (gegenbauerPoly ℝ lam n).eval t := by
  let P (n : ℕ) := (gegenbauerPoly ℝ lam n).eval t
  let g (n : ℕ) := if n = 0 then 0 else ((n : ℝ) - 1 + 2 * lam) * a n * P (n - 1)
  have hSt : t * ∑ n ∈ range (M + 1), (2 * (n : ℝ) + 2 * lam) * a n * P n =
      (∑ m ∈ range (M + 2), (m : ℝ) * a (m - 1) * P m) +
      (∑ m ∈ range (M + 2), ((m : ℝ) + 2 * lam) * a (m + 1) * P m) := by
    rw [show t * ∑ n ∈ range (M + 1), (2 * (n : ℝ) + 2 * lam) * a n * P n =
        (∑ n ∈ range (M + 1), ((n : ℝ) + 1) * a n * P (n + 1)) + ∑ n ∈ range (M + 1), g n by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun n _ ↦ ?_
      rcases n with _ | k
      · simp only [g, P, Nat.cast_zero, mul_zero, zero_add, ↓reduceIte, add_zero, one_mul]
        linear_combination a 0 * eval_gegenbauerPoly_one_eq ℝ lam t
      · simp only [g, P, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_one]
        linear_combination a (k + 1) * eval_gegenbauerPoly_recurrence ℝ lam k t]
    congr 1
    · rw [sum_range_succ' (fun m ↦ (m : ℝ) * a (m - 1) * P m)]; simp
    · rw [sum_range_succ' g]; simp only [g, ↓reduceIte, add_zero, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [sum_range_succ, sum_range_succ, ha (M + 2) (by omega), ha (M + 1) (by omega)]; ring
  rw [sub_mul, one_mul, hSt, show ∑ n ∈ range (M + 1), (2 * (n : ℝ) + 2 * lam) * a n * P n =
      ∑ n ∈ range (M + 2), (2 * (n : ℝ) + 2 * lam) * a n * P n by
        symm; rw [sum_range_succ, ha (M + 1) (by omega)]; ring,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_; rw [gegenbauerDiffOp_apply]
  field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) m] : 2 * ((m : ℝ) + lam) ≠ 0)]; ring

/-- Iterated Gegenbauer summation-by-parts identity for any power `(1 - t) ^ r`. -/
theorem one_sub_pow_mul_sum_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (r : ℕ) {M : ℕ}
    {a : ℕ → ℝ} (ha : ∀ n > M, a n = 0) (t : ℝ) :
    (1 - t) ^ r * ∑ n ∈ range (M + 1), (2 * (n : ℝ) + 2 * lam) * a n *
        (gegenbauerPoly ℝ lam n).eval t =
      ∑ n ∈ range (M + r + 1), (2 * (n : ℝ) + 2 * lam) * ((gegenbauerDiffOp lam)^[r] a) n *
        (gegenbauerPoly ℝ lam n).eval t := by
  induction r generalizing M a with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, one_sub_mul_sum_gegenbauerPoly hlam ha t,
      ih (M := M + 1) (a := gegenbauerDiffOp lam a) (fun n hn ↦ by
        rw [gegenbauerDiffOp_apply, ha n (by omega), ha (n - 1) (by omega), ha (n + 1) (by omega)]
        ring), Function.iterate_succ_apply, show M + 1 + r + 1 = M + (r + 1) + 1 by omega]

end DifferenceOperator

section ForwardDiffCalculus

/-- Discrete Leibniz product rule for iterated unit forward differences `(fwdDiff 1)^[k]`. -/
theorem iterate_fwdDiff_mul (k : ℕ) (u v : ℕ → ℝ) (n : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (fun m ↦ u m * v m) n =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
        ((fwdDiff (1 : ℕ))^[j] u) n * ((fwdDiff (1 : ℕ))^[k - j] v) (n + j) := by
  let Δ : (ℕ → ℝ) → (ℕ → ℝ) := fwdDiff (1 : ℕ)
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    let f₁ j := (k.choose j : ℝ) * (Δ^[j] u) n * (Δ^[k + 1 - j] v) (n + j)
    let f₂ j := (k.choose j : ℝ) * (Δ^[j + 1] u) n * (Δ^[k - j] v) (n + (j + 1))
    let f₃ j := ((k + 1).choose j : ℝ) * (Δ^[j] u) n * (Δ^[k + 1 - j] v) (n + j)
    rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n, ← sum_sub_distrib,
      sum_congr rfl fun j hj ↦ show _ = f₁ j + f₂ j by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj); dsimp only [f₁, f₂, Δ]
        rw [show k + 1 - j = (k - j) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply' (n := j)]
        simp only [fwdDiff, show n + 1 + j = n + j + 1 by omega,
          show n + (j + 1) = n + j + 1 by omega]; ring, sum_add_distrib]
    change (∑ j ∈ range (k + 1), f₁ j) + ∑ j ∈ range (k + 1), f₂ j =
      ∑ j ∈ range (k + 2), f₃ j
    rw [sum_range_succ' f₃, sum_range_succ' f₁, sum_range_succ f₂,
      sum_range_succ (fun j ↦ f₃ (j + 1))]
    have hmid : (∑ j ∈ range k, f₁ (j + 1)) + ∑ j ∈ range k, f₂ j =
        ∑ j ∈ range k, f₃ (j + 1) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by
        simp only [f₁, f₂, f₃, Nat.choose_succ_succ, Nat.cast_add,
          show k + 1 - (j + 1) = k - j by omega]; ring
    linarith [show f₁ 0 = f₃ 0 by simp [f₁, f₃], show f₂ k = f₃ (k + 1) by simp [f₂, f₃]]

/-- Closed-form iterated forward difference of the reciprocal sequence `k ↦ 1 / (k + lam)`. -/
theorem iterate_fwdDiff_inv_add {lam : ℝ} (hlam : 0 < lam) (j m : ℕ) :
    (fwdDiff (1 : ℕ))^[j] (fun k : ℕ ↦ 1 / ((k : ℝ) + lam)) m =
      (-1 : ℝ) ^ j * (j ! : ℝ) / ∏ i ∈ range (j + 1), ((m : ℝ) + (i : ℝ) + lam) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (m + 1), ih m]
    set P1 := ∏ i ∈ range (j + 1), ((m : ℝ) + ((i + 1 : ℕ) : ℝ) + lam)
    set P2 := ∏ i ∈ range (j + 1), ((m : ℝ) + (i : ℝ) + lam)
    set P3 := ∏ i ∈ range (j + 2), ((m : ℝ) + (i : ℝ) + lam)
    have hp : P1 ≠ 0 ∧ P2 ≠ 0 ∧ P3 ≠ 0 := ⟨(prod_pos fun _ _ ↦ by positivity).ne',
      (prod_pos fun _ _ ↦ by positivity).ne', (prod_pos fun _ _ ↦ by positivity).ne'⟩
    rw [show ∏ i ∈ range (j + 1), (((m + 1 : ℕ) : ℝ) + (i : ℝ) + lam) = P1 from
        prod_congr rfl fun _ _ ↦ by push_cast; ring, div_sub_div _ _ hp.1 hp.2.1,
      div_eq_div_iff (mul_ne_zero hp.1 hp.2.1) hp.2.2, mul_comm,
      show P3 * (((-1 : ℝ) ^ j * (j ! : ℝ)) * P2 - P1 * ((-1 : ℝ) ^ j * (j ! : ℝ))) =
          (P1 * P2) * ((-1 : ℝ) ^ j * (j ! : ℝ) *
            (((m : ℝ) + lam) - ((m : ℝ) + ((j + 1 : ℕ) : ℝ) + lam))) by
        rw [mul_sub]; nth_rw 1 [show P3 = ((m : ℝ) + lam) * P1 by
          dsimp only [P3, P1]; rw [prod_range_succ', mul_comm]; simp]
        nth_rw 1 [show P3 = P2 * ((m : ℝ) + ((j + 1 : ℕ) : ℝ) + lam) from prod_range_succ _ _]
        ring]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring

private lemma exists_iterate_fwdDiff_eq_pow_mul_iteratedDeriv (j : ℕ) {h : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : ContDiff ℝ j f) (x : ℝ) :
    ∃ ξ ∈ Set.Icc x (x + (j : ℝ) * h),
      (fwdDiff h)^[j] f x = h ^ j * iteratedDeriv j f ξ := by
  induction j generalizing f with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ j ih =>
    have hf_sh : ContDiff ℝ ((j + 1 : ℕ)) (fun t ↦ f (t + h)) :=
      hf.comp (contDiff_id.add (contDiff_const (c := h)))
    have hle : (j : WithTop ℕ∞) ≤ ((j + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    obtain ⟨ξ₁, hξ₁, heq⟩ := ih (f := fwdDiff h f) ((hf_sh.sub hf).of_le hle)
    have hdiff := hf.differentiable_iteratedDeriv j (by norm_cast; omega)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv j f)
      (by linarith : ξ₁ < ξ₁ + h) hdiff.continuous.continuousOn hdiff.differentiableOn
    refine ⟨ξ, ⟨by linarith [hξ₁.1, hξ.1], by push_cast; linarith [hξ₁.2, hξ.2]⟩, ?_⟩
    rw [Function.iterate_succ_apply, heq, show iteratedDeriv j (fwdDiff h f) ξ₁ =
        iteratedDeriv j f (ξ₁ + h) - iteratedDeriv j f ξ₁ by
      change iteratedDeriv j (fun t ↦ f (t + h) - f t) ξ₁ = _
      simpa only [iteratedDeriv_comp_add_const] using
        iteratedDeriv_fun_sub ((hf_sh.of_le hle).contDiffAt (x := ξ₁))
          ((hf.of_le hle).contDiffAt (x := ξ₁)),
      show iteratedDeriv j f (ξ₁ + h) - iteratedDeriv j f ξ₁ =
        h * iteratedDeriv (j + 1) f ξ by
          rw [iteratedDeriv_succ, hslope]; field_simp [hh.ne']; ring, pow_succ]; ring

/-- Mean-value bound for iterated unit forward differences of `k ↦ η ((k + s) / N)` when `η`
vanishes on `[B, ∞)`. -/
theorem abs_iterate_fwdDiff_comp_div_le {K : ℕ} {B s : ℝ} (hs : 0 ≤ s) {η : ℝ → ℝ}
    (hη : ContDiff ℝ K η) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ j ≤ K, ∀ N : ℕ, 1 ≤ N → ∀ m : ℕ,
      |(fwdDiff (1 : ℕ))^[j] (fun k : ℕ ↦ η (((k : ℝ) + s) / (N : ℝ))) m| ≤
        C * (N : ℝ) ^ (-(j : ℤ)) := by
  have hcomp : ∀ j (N m : ℕ),
      (fwdDiff (1 : ℕ))^[j] (fun k : ℕ ↦ η (((k : ℝ) + s) / (N : ℝ))) m =
        (fwdDiff (1 / (N : ℝ)))^[j] η (((m : ℝ) + s) / (N : ℝ)) := fun j N ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      intro m; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
        ih (m + 1), ih m, show (((m + 1 : ℕ) : ℝ) + s) / (N : ℝ) =
          ((m : ℝ) + s) / (N : ℝ) + 1 / (N : ℝ) by push_cast; ring]
  have hM : ∀ j : ℕ, ∃ M : ℝ,
      j ≤ K → ∀ ξ ∈ Set.Icc (0 : ℝ) (max B 0 + (K : ℝ)), |iteratedDeriv j η ξ| ≤ M := by
    intro j; by_cases hj : j ≤ K
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hη.continuous_iteratedDeriv j (by norm_cast)).abs).continuousOn
      exact ⟨M, fun _ ξ hξ ↦ by simpa [Real.norm_eq_abs, abs_abs] using hM ξ hξ⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose M hM using hM
  refine ⟨max 1 ((range (K + 1)).sup' nonempty_range_add_one M), by positivity, ?_⟩
  intro j hj N hN m; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hmB : B ≤ ((m : ℝ) + s) / (N : ℝ)
  · rw [show (fwdDiff (1 : ℕ))^[j] (fun k : ℕ ↦ η (((k : ℝ) + s) / (N : ℝ))) m = 0 by
      rw [fwdDiff_iter_eq_sum_shift]; refine sum_eq_zero fun k _ ↦ ?_
      simp only [smul_eq_mul, mul_one]
      rw [hηB _ (hmB.trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k])), smul_zero],
      abs_zero]; positivity
  · push Not at hmB; rw [hcomp]
    obtain ⟨ξ, hξ, heq⟩ := exists_iterate_fwdDiff_eq_pow_mul_iteratedDeriv j
      (one_div_pos.mpr hNpos) (hη.of_le (by norm_cast)) (((m : ℝ) + s) / (N : ℝ))
    rw [heq, abs_mul, abs_of_pos (pow_pos (one_div_pos.mpr hNpos) j), one_div, inv_pow,
      ← zpow_natCast, ← zpow_neg, mul_comm]
    have h1 : (j : ℝ) * (1 / (N : ℝ)) ≤ (K : ℝ) :=
      (mul_le_mul_of_nonneg_left ((div_le_one hNpos).mpr (by exact_mod_cast hN))
        (Nat.cast_nonneg j)).trans (by rw [mul_one]; exact_mod_cast hj)
    exact mul_le_mul_of_nonneg_right
      ((hM j hj ξ ⟨le_trans (by positivity) hξ.1, by linarith [hξ.2, le_max_left B 0]⟩).trans
        ((le_sup' M (mem_range.mpr (by omega))).trans (le_max_right _ _)))
      (zpow_nonneg hNpos.le _)

end ForwardDiffCalculus

section KernelLocalization

/-- Polynomial growth upper bound for `C_n^λ(1)` valid for every `0 < lam` and `n : ℕ`. -/
theorem eval_one_gegenbauerPoly_le_rpow {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerPoly ℝ lam n).eval 1 ≤
      Real.exp (max (2 * lam - 1) 0) * ((n : ℝ) + 1) ^ (2 * lam - 1) := by
  have hlog : ∀ x y : ℝ, 0 < x → 0 < y →
      Real.log x - Real.log y ≤ x / y - 1 := fun x y hx hy ↦ by
    rw [← Real.log_div hx.ne' hy.ne']; exact Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hH : ∀ m : ℕ, Real.log ((m : ℝ) + 1) ≤ ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 1) ∧
      ∑ k ∈ range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((m : ℝ) + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hlog (((m + 1 : ℕ) : ℝ) + 1) ((m : ℝ) + 1) (by positivity) (by positivity)
      have h2 := hlog ((m : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 1) (by positivity) (by positivity)
      have e1 : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
      have e2 : ((m : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 1) - 1 =
          -(1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
        push_cast; field_simp [(by positivity : (m : ℝ) + 1 + 1 ≠ 0)]; ring
      constructor <;> (rw [sum_range_succ]; linarith)
  have hprod : (gegenbauerPoly ℝ lam n).eval 1 ≤
      Real.exp ((2 * lam - 1) * ∑ k ∈ range n, (1 : ℝ) / ((k : ℝ) + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (gegenbauerPoly ℝ lam (n + 1)).eval 1 =
          (1 + (2 * lam - 1) / ((n : ℝ) + 1)) * (gegenbauerPoly ℝ lam n).eval 1 by
        rw [eval_one_gegenbauerPoly_eq_gamma hlam, eval_one_gegenbauerPoly_eq_gamma hlam,
          show ((n + 1 : ℕ) : ℝ) + 2 * lam = ((n : ℝ) + 2 * lam) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), Nat.factorial_succ,
          Nat.cast_mul]; push_cast
        field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr n.factorial_ne_zero,
          (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne']; ring]
      exact (mul_le_mul (by simpa [add_comm] using
          Real.add_one_le_exp ((2 * lam - 1) / ((n : ℝ) + 1)))
        ih (eval_one_gegenbauerPoly_pos hlam n).le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, sum_range_succ, mul_add]; congr 1; ring)
  have hexp : (2 * lam - 1) * ∑ k ∈ range n, (1 : ℝ) / ((k : ℝ) + 1) ≤
      max (2 * lam - 1) 0 + (2 * lam - 1) * Real.log ((n : ℝ) + 1) := by
    have h2 := (hH n).2; rw [sum_range_succ] at h2
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    by_cases hs : 0 ≤ 2 * lam - 1
    · rw [max_eq_left hs]; nlinarith
    · push Not at hs; rw [max_eq_right hs.le, zero_add]; nlinarith [(hH n).1]
  exact (hprod.trans (Real.exp_le_exp.mpr hexp)).trans_eq <| by
    rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      mul_comm (2 * lam - 1)]

private lemma iterate_fwdDiff_eq_zero_of_const {a : ℕ → ℝ} {c : ℝ} {j m : ℕ}
    (hj : 1 ≤ j) (hc : ∀ l ≤ j, a (m + l) = c) : (fwdDiff (1 : ℕ))^[j] a m = 0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff]; rcases j with _ | j
    · simp [hc 1 le_rfl, show a m = c from by simpa using hc 0 (Nat.zero_le 1)]
    · rw [ih (by omega) fun l hl ↦ by
        simpa [Nat.add_assoc, Nat.add_comm 1 l] using hc (l + 1) (by omega),
        ih (by omega) fun l hl ↦ hc l (by omega), sub_self]

private lemma iterate_gegenbauerDiffOp_aux {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (r : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∀ s ≤ r, ∃ C_s > 0, ∀ (N : ℕ), 1 ≤ N → (6 * (r : ℝ) + 6) ≤ δ * (N : ℝ) →
      ∀ (a : ℕ → ℝ) (c : ℝ), (∀ m : ℕ, (m : ℝ) ≤ δ * (N : ℝ) → a m = c) →
      (∀ j ≤ 2 * r, ∀ m : ℕ,
        |(fwdDiff (1 : ℕ))^[j] a m| ≤ C₀ * (N : ℝ) ^ (-(j : ℤ))) →
      (∀ m : ℕ, (m : ℝ) ≤ δ * (N : ℝ) - (s : ℝ) →
        ((gegenbauerDiffOp lam)^[s] a) m = if s = 0 then c else 0) ∧
      (∀ j ≤ 2 * (r - s), ∀ m : ℕ,
        |(fwdDiff (1 : ℕ))^[j] ((gegenbauerDiffOp lam)^[s] a) m| ≤
          C_s * (N : ℝ) ^ (-((j + 2 * s : ℕ) : ℤ))) := by
  let Δ : (ℕ → ℝ) → (ℕ → ℝ) := fwdDiff (1 : ℕ)
  intro s; induction s with
  | zero => intro _; exact ⟨C₀, hC₀, fun _ _ _ _ _ ha_c ha_bd ↦
      ⟨fun m hm ↦ by simpa using ha_c m (by linarith),
       fun j hj m ↦ by simpa using ha_bd j (by omega) m⟩⟩
  | succ s ih =>
    intro hs; obtain ⟨C_s, hCs, hbd_s⟩ := ih (by omega)
    let K : ℕ := 2 * (r - (s + 1))
    let R : ℝ := ∑ i ∈ range (K + 1), (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1)
    refine ⟨(1 / 2 + (lam / 2 + lam) * R) * C_s,
      mul_pos (by nlinarith [sum_nonneg (s := range (K + 1)) fun i _ ↦
        (by positivity : (0 : ℝ) ≤ (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1))]) hCs,
      fun N hN hNbig a c ha_c ha_bd ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨hb_c, hb_bd⟩ := hbd_s N hN hNbig a c ha_c ha_bd
    set b := (gegenbauerDiffOp lam)^[s] a; let cb : ℝ := if s = 0 then c else 0
    let L : ℝ := δ * (N : ℝ) - (s : ℝ)
    have hKL : (δ / 2) * N + K + 2 ≤ L := by
      have : (K : ℝ) + s ≤ 2 * r := by exact_mod_cast (show K + s ≤ 2 * r by omega)
      dsimp only [L]; linarith
    have hzero : ∀ m : ℕ, (m : ℝ) ≤ L - 1 → gegenbauerDiffOp lam b m = 0 := fun m hm ↦ by
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      rw [gegenbauerDiffOp_apply, hb_c m (by linarith), hb_c (m - 1) (by linarith),
        hb_c (m + 1) (by push_cast; linarith)]; exact gegenbauerDiffOp_const hlam cb m
    refine ⟨fun m hm ↦ by
        simp only [Nat.succ_ne_zero, ↓reduceIte, Function.iterate_succ_apply']
        exact hzero m (by dsimp only [L]; push_cast at hm; linarith), fun j hj m ↦ ?_⟩
    rw [Function.iterate_succ_apply']; rcases m with _ | k
    · rcases j with _ | j
      · rw [Function.iterate_zero_apply, hzero 0 (by simp; linarith [mul_pos hδ hNpos]),
          abs_zero]; positivity
      · rw [iterate_fwdDiff_eq_zero_of_const (c := 0) (by omega) fun l hl ↦ by
          simpa using hzero l (by
            linarith [mul_pos hδ hNpos, (by exact_mod_cast hl.trans hj : (l : ℝ) ≤ K)]),
          abs_zero]; positivity
    · let u (n : ℕ) := 1 / ((n : ℝ) + (lam + 1)); let v₂ := Δ^[2] b
      rw [← fwdDiff_iter_comp_add (1 : ℕ) (gegenbauerDiffOp lam b) 1 j k,
        show (fun n ↦ gegenbauerDiffOp lam b (n + 1)) = (-(1 / 2 : ℝ)) • v₂ +
          ((lam / 2) • (fun n ↦ u n * v₂ n) + (-lam) • (fun n ↦ u n * Δ b (n + 1))) from
          _root_.funext fun n ↦ by
            simp only [u, v₂, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              gegenbauerDiffOp_succ_eq hlam b n]; ring,
        fwdDiff_iter_add, fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_const_smul,
        fwdDiff_iter_const_smul]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hprod_bd : ∀ (q sh : ℕ), 1 ≤ q → q + sh ≤ 2 →
          |Δ^[j] (fun n ↦ u n * Δ^[q] b (n + sh)) k| ≤
            R * C_s * (N : ℝ) ^ (-((j + 2 * (s + 1) : ℕ) : ℤ)) := fun q sh hq1 hqsh ↦ by
        let G i := (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1) * C_s *
          (N : ℝ) ^ (-((j + 2 * (s + 1) : ℕ) : ℤ))
        rw [iterate_fwdDiff_mul]
        refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (g := G) fun i hi ↦ ?_).trans
          ((sum_le_sum_of_subset_of_nonneg (range_mono (show j + 1 ≤ K + 1 by omega))
            (fun _ _ _ ↦ by positivity)).trans_eq (by simp only [R, G, sum_mul]))
        have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [fwdDiff_iter_comp_add, ← Function.iterate_add_apply]
        by_cases hkL : ((k + i : ℕ) : ℝ) + ((j - i + 2 : ℕ) : ℝ) ≤ L
        · rw [iterate_fwdDiff_eq_zero_of_const (c := cb) (by omega) fun l hl ↦ hb_c _ <| by
            have : (sh : ℝ) + l ≤ (j - i : ℕ) + 2 := by
              exact_mod_cast (by omega : sh + l ≤ j - i + 2)
            push_cast at hkL ⊢; linarith, mul_zero, abs_zero]; positivity
        · push Not at hkL
          have hu_bd : |(Δ^[i] u) k| ≤
              (i ! : ℝ) * (2 / δ) ^ (i + 1) * (N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
            have hk_lo : (δ / 2) * N ≤ (k : ℝ) + (lam + 1) := by
              have : (i : ℝ) + (j - i : ℕ) + 2 ≤ K + 2 := by
                exact_mod_cast (by omega : i + (j - i) + 2 ≤ K + 2)
              push_cast at hkL; linarith
            rw [iterate_fwdDiff_inv_add (lam := lam + 1) (by linarith), abs_div, abs_mul, abs_pow,
              abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Nat.cast_pos.mpr i.factorial_pos),
              abs_of_pos (prod_pos fun _ _ ↦ by positivity)]
            refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              ((pow_le_pow_left₀ (by positivity) hk_lo (i + 1)).trans <| by
                rw [show ((k : ℝ) + (lam + 1)) ^ (i + 1) =
                  ∏ _l ∈ range (i + 1), ((k : ℝ) + (lam + 1)) by rw [prod_const, card_range]]
                gcongr with l _; linarith [Nat.cast_nonneg (α := ℝ) l])).trans_eq ?_
            rw [mul_pow, div_eq_mul_inv, mul_inv, zpow_neg, zpow_natCast, ← inv_pow, inv_div]; ring
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine (mul_le_mul (mul_le_mul
            (by exact_mod_cast Nat.choose_le_choose i hj : (j.choose i : ℝ) ≤ K.choose i)
            hu_bd (abs_nonneg _) (by positivity))
            (hb_bd (j - i + q) (by omega) (k + i + sh)) (abs_nonneg _) (by positivity)).trans <|
            (show _ = (K.choose i : ℝ) * (i ! : ℝ) * (2 / δ) ^ (i + 1) * C_s *
              ((N : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) *
                (N : ℝ) ^ (-((j - i + q + 2 * s : ℕ) : ℤ))) by ring).trans_le
            (mul_le_mul_of_nonneg_left (by
              rw [← zpow_add₀ hNpos.ne']; exact zpow_le_zpow_right₀ hN1 (by omega)) (by positivity))
      have hT1 : |Δ^[j] v₂ k| ≤ C_s * (N : ℝ) ^ (-((j + 2 * (s + 1) : ℕ) : ℤ)) := by
        dsimp only [v₂, Δ]; rw [← Function.iterate_add_apply,
          show j + 2 * (s + 1) = j + 2 + 2 * s by omega]; exact hb_bd (j + 2) (by omega) k
      have hT2 := hprod_bd 2 0 (by omega) le_rfl; simp only [add_zero] at hT2
      have hT3 := hprod_bd 1 1 le_rfl le_rfl; simp only [Function.iterate_one] at hT3
      refine (abs_add_le _ _).trans <| (add_le_add le_rfl (abs_add_le _ _)).trans ?_
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
        abs_of_pos (half_pos hlam), abs_mul, abs_neg, abs_of_pos hlam]; nlinarith

private lemma cutoff_eq_zero_of_ge {B s : ℝ} {η : ℝ → ℝ} (hηB : ∀ t ≥ B, η t = 0)
    (hs : 0 ≤ s) {N n : ℕ} (hN : 1 ≤ N) (hn : Nat.ceil (max B 0 * (N : ℝ)) ≤ n) :
    η (((n : ℝ) + s) / (N : ℝ)) = 0 :=
  hηB _ <| (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr <| by
    have : (Nat.ceil (max B 0 * (N : ℝ)) : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Nat.le_ceil (max B 0 * (N : ℝ)), le_max_left B 0]

private lemma abs_tsum_gegenbauerPoly_shift_le {lam δ B c₀ s : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hδB : δ < B) (hs : 0 ≤ s) (q : ℕ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ((2 * ((q + 1) / 2) : ℕ)) η)
    (hη₀ : ∀ t ∈ Set.Icc 0 δ, η t = c₀) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' n : ℕ, (2 * (n : ℝ) + 2 * lam) * η (((n : ℝ) + s) / (N : ℝ)) *
          (gegenbauerPoly ℝ lam n).eval (Real.cos θ)| ≤
        C * (N : ℝ) ^ (2 * lam + 1) / (1 + (N : ℝ) * θ) ^ q := by
  let r : ℕ := (q + 1) / 2; have hqr : q ≤ 2 * r := by dsimp only [r]; omega
  obtain ⟨C₀, hC₀pos, hC₀⟩ := abs_iterate_fwdDiff_comp_div_le (K := 2 * r) (B := B) hs hη hηB
  let δ' : ℝ := δ / 2; have hδ' : 0 < δ' := half_pos hδ
  obtain ⟨Cr, hCrpos, hCr⟩ := iterate_gegenbauerDiffOp_aux hlam hδ' r hC₀pos r le_rfl
  let N₀ : ℕ := max (Nat.ceil ((6 * (r : ℝ) + 6) / δ')) (Nat.ceil (s / δ')) + 1
  let Kg : ℝ := (2 + 2 * lam) * Real.exp (max (2 * lam - 1) 0)
  let B' : ℝ := B + (r : ℝ) + 2; have hB'_pos : 0 < B' := by positivity [hδ.trans hδB]
  let C_sm : ℝ := (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ q * (Kg * C₀ * B' ^ (2 * lam + 1))
  let C_lg : ℝ := (2 : ℝ) ^ q * ((Real.pi ^ 2 / 2) ^ r * Kg * Cr * B' ^ (2 * lam + 1))
  refine ⟨max C_sm C_lg, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro N hN θ hθ; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ0 : 0 ≤ θ := hθ.1
  set M : ℕ := Nat.ceil (max B 0 * (N : ℝ))
  let a (n : ℕ) := η (((n : ℝ) + s) / (N : ℝ))
  let P (n : ℕ) := (gegenbauerPoly ℝ lam n).eval (Real.cos θ)
  have ha_gt : ∀ n ≥ M, a n = 0 := fun n hn ↦ cutoff_eq_zero_of_ge hηB hs hN hn
  rw [tsum_eq_sum (s := range (M + 1)) fun n hn ↦ by
    rw [cutoff_eq_zero_of_ge hηB hs hN (by rw [mem_range, not_lt] at hn; omega),
      mul_zero, zero_mul]]
  set S : ℝ := |∑ n ∈ range (M + 1), (2 * (n : ℝ) + 2 * lam) * a n * P n|
  have hS0 : 0 ≤ S := abs_nonneg _
  have hM_le : (M : ℝ) + r + 1 ≤ B' * N := by
    have hceil : (M : ℝ) < max B 0 * N + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [max_eq_left (hδ.trans hδB).le] at hceil; dsimp only [B']
    linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (r : ℝ) + 2) hN1]
  have hsum_bd : ∀ (L : ℕ) (b : ℕ → ℝ) (A : ℝ), 0 ≤ A → (L : ℝ) ≤ B' * N →
      (∀ n ∈ range L, |b n| ≤ A) → |∑ n ∈ range L, (2 * (n : ℝ) + 2 * lam) * b n * P n| ≤
        Kg * A * B' ^ (2 * lam + 1) * (N : ℝ) ^ (2 * lam + 1) := fun L b A hA hL hb ↦ by
    refine ((abs_sum_le_sum_abs _ _).trans <|
      sum_le_sum (g := fun _ ↦ Kg * A * (B' * N) ^ (2 * lam)) fun n hn ↦ ?_).trans ?_
    · have htg : (2 * (n : ℝ) + 2 * lam) * (gegenbauerPoly ℝ lam n).eval 1 ≤
          Kg * (B' * N) ^ (2 * lam) :=
        ((mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) n] :
            2 * (n : ℝ) + 2 * lam ≤ (2 + 2 * lam) * ((n : ℝ) + 1))
          (eval_one_gegenbauerPoly_le_rpow hlam n) (eval_one_gegenbauerPoly_pos hlam n).le
          (by positivity)).trans_eq (by
            have h3 : ((n : ℝ) + 1) ^ (2 * lam - 1) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (2 * lam) :=
              by rw [← Real.rpow_add_one (by positivity : (n : ℝ) + 1 ≠ 0)]; congr 1; ring
            dsimp only [Kg]; linear_combination (2 + 2 * lam) *
              Real.exp (max (2 * lam - 1) 0) * h3)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (le_trans (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hn)) hL) (by linarith))
            (by positivity))
      rw [abs_mul, abs_mul, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb n hn)
          (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (abs_gegenbauerPoly_eval_cos_le hlam n θ) (abs_nonneg _) (by positivity)).trans <|
        (show _ = A * ((2 * (n : ℝ) + 2 * lam) * (gegenbauerPoly ℝ lam n).eval 1) by ring).trans_le
        <| (mul_le_mul_of_nonneg_left htg hA).trans_eq (by ring)
    · rw [sum_const, card_range, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans_eq ?_
      rw [show (B' * N) * (Kg * A * (B' * N) ^ (2 * lam)) =
          Kg * A * ((B' * N) ^ (2 * lam) * (B' * N)) by ring,
        ← Real.rpow_add_one (mul_pos hB'_pos hNpos).ne', Real.mul_rpow hB'_pos.le hNpos.le]; ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + (N : ℝ) * θ) ^ q), mul_comm]
  by_cases hcase : N < N₀ ∨ (N : ℝ) * θ ≤ 1
  · have hNθ : (N : ℝ) * θ ≤ max 1 ((N₀ : ℝ) * Real.pi) := hcase.elim
      (fun hlt ↦ (mul_le_mul (by exact_mod_cast hlt.le) hθ.2 hθ0 (by positivity)).trans
        (le_max_right _ _)) (fun hle ↦ hle.trans (le_max_left _ _))
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hNθ) q)
      (hsum_bd (M + 1) a C₀ hC₀pos.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
        fun n _ ↦ by simpa using hC₀ 0 (by omega) N hN n) hS0 (by positivity)).trans <|
      (show _ = C_sm * (N : ℝ) ^ (2 * lam + 1) by dsimp only [C_sm]; ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hcase; obtain ⟨hN_big, hx⟩ := hcase
    have hceil_le : ∀ x, Nat.ceil (x / δ') ≤ N → x ≤ δ' * N := fun x hle ↦ by
      rw [mul_comm δ']; exact (div_le_iff₀ hδ').mp ((Nat.le_ceil _).trans (by exact_mod_cast hle))
    have hs_le := hceil_le s (le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) hN_big)
    have hCr_N := (hCr N hN
      (hceil_le (6 * (r : ℝ) + 6) (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hN_big))
      a c₀ (fun m hm ↦ hη₀ _ ⟨by positivity,
        (div_le_iff₀ hNpos).mpr (by dsimp only [δ'] at hm hs_le; linarith)⟩)
      (fun j hj m ↦ hC₀ j hj N hN m)).2 0 (by omega)
    have h1sub : (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
      have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      have hsq := pow_le_pow_left₀ (by positivity)
        (Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith [hθ.2])) 2
      linarith [Real.sin_sq_add_cos_sq (θ / 2),
        show 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 by ring]
    have hsbp := congrArg abs
      (one_sub_pow_mul_sum_gegenbauerPoly hlam r (fun n hn ↦ ha_gt n hn.le) (Real.cos θ))
    rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) r)] at hsbp
    have hcos := pow_le_pow_left₀ (by positivity) h1sub r; rw [mul_pow, ← pow_mul] at hcos
    have h1 := (mul_le_mul_of_nonneg_right hcos hS0).trans <| hsbp.le.trans <|
      hsum_bd (M + r + 1) ((gegenbauerDiffOp lam)^[r] a) (Cr * (N : ℝ) ^ (-((2 * r : ℕ) : ℤ)))
        (by positivity) (by push_cast; linarith) (fun n _ ↦ by simpa using hCr_N n)
    have hpowq : (1 + (N : ℝ) * θ) ^ q ≤ (2 : ℝ) ^ q * (N : ℝ) ^ (2 * r) *
        (Real.pi ^ 2 / 2) ^ r * ((2 / Real.pi ^ 2) ^ r * θ ^ (2 * r)) :=
      (((pow_le_pow_left₀ (by positivity) (by linarith) q).trans_eq (mul_pow 2 _ q)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hqr) (by positivity))).trans_eq <| by
        have hinv : (Real.pi ^ 2 / 2) ^ r * (2 / Real.pi ^ 2) ^ r = 1 := by
          rw [← mul_pow, show Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2) = 1 by
            field_simp [Real.pi_pos.ne'], one_pow]
        rw [mul_pow]; linear_combination -((2 : ℝ) ^ q * (N : ℝ) ^ (2 * r) * θ ^ (2 * r)) * hinv
    exact ((mul_le_mul_of_nonneg_right hpowq hS0).trans_eq (mul_assoc _ _ _)).trans <|
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq <| by
        have hNcancel : (N : ℝ) ^ (2 * r) * (N : ℝ) ^ (-((2 * r : ℕ) : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hNpos _).ne']
        dsimp only [C_lg]; linear_combination (2 : ℝ) ^ q * (Real.pi ^ 2 / 2) ^ r * Kg * Cr *
          B' ^ (2 * lam + 1) * (N : ℝ) ^ (2 * lam + 1) * hNcancel).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Localized Gegenbauer kernel bound (scaling cutoff)**: if `η` is `C^{2 ⌈q/2⌉}`, constant
on `[0, δ]`, and vanishes on `[B, ∞)`, then the localized Gegenbauer kernel decays like
`N ^ (2λ + 1) / (1 + N θ) ^ q` uniformly for `N ≥ 1` and `θ ∈ [0, π]`. -/
theorem abs_tsum_gegenbauerPoly_scaling_le {lam δ B c₀ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hδB : δ < B) (q : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ((2 * ((q + 1) / 2) : ℕ)) η)
    (hη₀ : ∀ t ∈ Set.Icc 0 δ, η t = c₀) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' n : ℕ, (2 * (n : ℝ) + 2 * lam) * η ((n : ℝ) / (N : ℝ)) *
          (gegenbauerPoly ℝ lam n).eval (Real.cos θ)| ≤
        C * (N : ℝ) ^ (2 * lam + 1) / (1 + (N : ℝ) * θ) ^ q := by
  simpa using abs_tsum_gegenbauerPoly_shift_le (s := 0) hlam hδ hδB le_rfl q hη hη₀ hηB

/-- **Localized Gegenbauer kernel bound with `m`-th derivatives (wavelet cutoff)**: if `η` is
`C^{2 ⌈q/2⌉}` and vanishes on `(-∞, δ]` and `[B, ∞)`, then the `m`-th derivative localized
Gegenbauer kernel decays like `N ^ (2λ + 1 + 2m) / (1 + N θ) ^ q`. -/
theorem abs_tsum_iterate_derivative_gegenbauerPoly_le {lam δ B : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hδB : δ < B) (m q : ℕ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ((2 * ((q + 1) / 2) : ℕ)) η)
    (hη₀ : ∀ t ≤ δ, η t = 0) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' n : ℕ, (2 * (n : ℝ) + 2 * lam) * η ((n : ℝ) / (N : ℝ)) *
          (Polynomial.derivative^[m] (gegenbauerPoly ℝ lam n)).eval (Real.cos θ)| ≤
        C * (N : ℝ) ^ (2 * lam + 1 + 2 * (m : ℝ)) / (1 + (N : ℝ) * θ) ^ q := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := abs_tsum_gegenbauerPoly_shift_le (lam := lam + (m : ℝ))
    (c₀ := 0) (s := (m : ℝ)) (by positivity) hδ hδB (Nat.cast_nonneg m) q hη
    (fun t ht ↦ hη₀ t ht.2) hηB
  let P : ℝ := (2 : ℝ) ^ m * (ascPochhammer ℝ m).eval lam
  have hPpos : 0 < P := mul_pos (by positivity) <|
    (Nat.rec (by simp) (fun k (ih : 0 < (ascPochhammer ℝ k).eval lam) ↦ by
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])) m)
  refine ⟨P * C₀, mul_pos hPpos hC₀pos, fun N hN θ hθ ↦ ?_⟩
  rw [show ∑' n : ℕ, (2 * (n : ℝ) + 2 * lam) * η ((n : ℝ) / (N : ℝ)) *
        (Polynomial.derivative^[m] (gegenbauerPoly ℝ lam n)).eval (Real.cos θ) =
      P * ∑' k : ℕ, (2 * (k : ℝ) + 2 * (lam + (m : ℝ))) *
        η (((k : ℝ) + (m : ℝ)) / (N : ℝ)) *
        (gegenbauerPoly ℝ (lam + (m : ℝ)) k).eval (Real.cos θ) by
      rw [← (summable_of_ne_finset_zero (s := range (Nat.ceil (max B 0 * (N : ℝ)) + 1))
          fun n hn ↦ by
            have hz := cutoff_eq_zero_of_ge hηB le_rfl hN
              (by rw [mem_range, not_lt] at hn; omega : Nat.ceil (max B 0 * (N : ℝ)) ≤ n)
            simp only [add_zero] at hz; rw [hz, mul_zero, zero_mul]).sum_add_tsum_nat_add m,
        sum_eq_zero fun i hi ↦ by
          rw [iterate_derivative_gegenbauerPoly_of_lt lam (mem_range.mp hi), eval_zero, mul_zero],
        zero_add, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        rw [iterate_derivative_gegenbauerPoly lam (Nat.le_add_left m k), eval_mul, eval_C,
          Nat.add_sub_cancel]; push_cast; dsimp only [P]; ring, abs_mul, abs_of_pos hPpos]
  exact (mul_le_mul_of_nonneg_left (by
    simpa only [show 2 * (lam + (m : ℝ)) + 1 = 2 * lam + 1 + 2 * (m : ℝ) by ring] using
      hC₀ N hN θ hθ) hPpos.le).trans_eq (by ring)

/-- Convenience corollary of `abs_tsum_iterate_derivative_gegenbauerPoly_le` accepting
`ContDiff ℝ ((3 * q - 1 : ℕ)) η` for `1 ≤ q`. -/
theorem abs_tsum_iterate_derivative_gegenbauerPoly_le_of_contDiff {lam δ B : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hδB : δ < B) (m : ℕ) {q : ℕ} (hq : 1 ≤ q) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ((3 * q - 1 : ℕ)) η)
    (hη₀ : ∀ t ≤ δ, η t = 0) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' n : ℕ, (2 * (n : ℝ) + 2 * lam) * η ((n : ℝ) / (N : ℝ)) *
          (Polynomial.derivative^[m] (gegenbauerPoly ℝ lam n)).eval (Real.cos θ)| ≤
        C * (N : ℝ) ^ (2 * lam + 1 + 2 * (m : ℝ)) / (1 + (N : ℝ) * θ) ^ q :=
  abs_tsum_iterate_derivative_gegenbauerPoly_le hlam hδ hδB m q
    (hη.of_le (by norm_cast; omega)) hη₀ hηB

end KernelLocalization

end Polynomial

namespace MeasureTheory

open Polynomial Metric TauCeti TauCeti.Probability
open scoped RealInnerProductSpace ENNReal

section SphericalPolar

/-- Normalization constant `Γ(d / 2) / (√π * Γ((d - 1) / 2))` for zonal integration against
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
def sphereZonalNormConst (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2))

/-- Definitional formula for `MeasureTheory.sphereZonalNormConst`. -/
theorem sphereZonalNormConst_def (d : ℕ) :
    sphereZonalNormConst d =
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) := rfl

/-- `sphereZonalNormConst d` is strictly positive for all `2 ≤ d`. -/
theorem sphereZonalNormConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sphereZonalNormConst d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))

/-- In dimension `d = 2` (the unit circle), `sphereZonalNormConst 2 = 1 / π`. -/
@[simp]
theorem sphereZonalNormConst_two : sphereZonalNormConst 2 = 1 / Real.pi := by
  rw [sphereZonalNormConst_def]; norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
  rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]

/-- In dimension `d = 3` (the 2-sphere), `sphereZonalNormConst 3 = 1 / 2`. -/
@[simp]
theorem sphereZonalNormConst_three : sphereZonalNormConst 3 = 1 / 2 := by
  rw [sphereZonalNormConst_def]; norm_num only [Nat.cast_ofNat]
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; norm_num [Real.Gamma_one]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Spherical zonal integration formula** in Banach-space form for `2 ≤ d`. -/
theorem integral_zonal_uniformSphereMeasure_smul {d : ℕ} (hd : 2 ≤ d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {g : ℝ → F}
    (hg : AEStronglyMeasurable g ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      sphereZonalNormConst d •
        ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d - 2) • g (Real.cos θ) := by
  let E := EuclideanSpace ℝ (Fin d); let a : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := by dsimp only [a]; linarith
  have hmap := map_inner_uniformSphereMeasure (E := E) (by simpa [E] using hd) (ξ : E)
  simp only [E, finrank_euclideanSpace_fin, norm_eq_of_mem_sphere ξ, one_mul] at hmap
  rw [← integral_map (Continuous.measurable (by fun_prop)).aemeasurable hg, hmap,
    integral_map (Continuous.measurable (by fun_prop)).aemeasurable (hmap ▸ hg),
    integral_betaMeasure_eq_one_div_beta_smul ha ha,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let f θ := (1 + Real.cos θ) / 2
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (g := fun x : ℝ ↦ (x ^ (a - 1) * (1 - x) ^ (a - 1)) • g (-1 + 2 * x))
    (by fun_prop : Continuous f).continuousOn
    (fun θ _ ↦ by simpa [f, neg_div] using ((Real.hasDerivAt_cos θ).const_add 1).div_const 2)
    (fun θ hθ ↦ by rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
                   linarith [Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2])
  rw [show f 0 = 1 by simp [f], show f Real.pi = 0 by simp [f],
    intervalIntegral.integral_symm (0 : ℝ) 1] at hsub
  rw [neg_eq_iff_eq_neg.mp hsub.symm, ← intervalIntegral.integral_neg,
    show ∫ θ in (0 : ℝ)..Real.pi, _ = (2 : ℝ) ^ (1 - 2 * a) •
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d - 2) • g (Real.cos θ) by
    rw [← intervalIntegral.integral_smul]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne Real.pi] with θ hθpi hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
    dsimp only [Function.comp_apply, f]
    rw [show -1 + 2 * ((1 + Real.cos θ) / 2) = Real.cos θ by ring, smul_smul, ← neg_smul,
      smul_smul]; congr 1
    rw [neg_mul_eq_neg_mul, neg_neg, ← Real.mul_rpow (by linarith [Real.neg_one_le_cos θ])
        (by linarith [Real.cos_le_one θ]),
      show (1 + Real.cos θ) / 2 * (1 - (1 + Real.cos θ) / 2) = (Real.sin θ / 2) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq θ],
      ← Real.rpow_natCast (Real.sin θ / 2) 2, ← Real.rpow_mul (by positivity),
      Real.div_rpow hsin.le two_pos.le, show (2 : ℕ) * (a - 1) = 2 * a - 2 by push_cast; ring,
      div_mul_div_comm, mul_comm (Real.sin θ), ← Real.rpow_add_one hsin.ne',
      show 2 * a - 2 + 1 = ((d - 2 : ℕ) : ℝ) by
        dsimp only [a]; rw [Nat.cast_sub hd]; push_cast; ring,
      Real.rpow_natCast, mul_comm (2 : ℝ), ← Real.rpow_add_one two_pos.ne',
      show 2 * a - 2 + 1 = -(1 - 2 * a) by ring, Real.rpow_neg two_pos.le,
      div_inv_eq_mul, mul_comm], smul_smul]; congr 1
  rw [ProbabilityTheory.beta, sphereZonalNormConst_def,
    show (d : ℝ) / 2 = a + 1 / 2 by dsimp only [a]; ring, show ((d : ℝ) - 1) / 2 = a from rfl,
    show a + a = 2 * a by ring]
  have hdup := Real.Gamma_mul_Gamma_add_half a; set G1 := Real.Gamma (a + 1 / 2)
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * a)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']; linear_combination -hdup

/-- Real-valued spherical zonal integration formula on `S^{d-1}` for `2 ≤ d`. -/
theorem integral_zonal_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      sphereZonalNormConst d *
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (d - 2) := by
  simpa [smul_eq_mul, mul_comm] using integral_zonal_uniformSphereMeasure_smul hd ξ hg

/-- Complex-valued spherical zonal integration formula on `S^{d-1}` for `2 ≤ d`. -/
theorem integral_zonal_uniformSphereMeasure_complex {d : ℕ} (hd : 2 ≤ d)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (sphereZonalNormConst d : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * ((Real.sin θ) ^ (d - 2) : ℂ) := by
  simpa [Complex.real_smul, mul_comm] using integral_zonal_uniformSphereMeasure_smul hd ξ hg

/-- Exact polar integral formula for the uniform measure of a closed spherical cap of angular
radius `r ∈ [0, π]` in dimension `2 ≤ d`. -/
theorem uniformSphereMeasure_real_closedSphericalCap {d : ℕ} (hd : 2 ≤ d)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr : r ∈ Set.Icc 0 Real.pi) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        (closedSphericalCap (ξ : EuclideanSpace ℝ (Fin d)) (Real.cos r)) =
      sphereZonalNormConst d * ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ (d - 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [← integral_indicator_one (isClosed_closedSphericalCap (ξ : E) (Real.cos r)).measurableSet,
    show (closedSphericalCap (ξ : E) (Real.cos r)).indicator (1 : sphere (0 : E) 1 → ℝ) =
      fun η : sphere (0 : E) 1 ↦ (Set.Ici (Real.cos r)).indicator (fun _ ↦ 1) ⟪(ξ : E), (η : E)⟫
      from funext fun η ↦ by simp [Set.indicator, mem_closedSphericalCap, real_inner_comm],
    integral_zonal_uniformSphereMeasure hd ξ
      (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable,
    intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hr.1]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc
      (g := (Set.Iic r).indicator fun θ ↦ (Real.sin θ) ^ (d - 2)) fun θ hθ ↦ by
        by_cases hle : θ ≤ r
        · rw [Set.indicator_of_mem (Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2⟩ hr hle),
            one_mul, Set.indicator_of_mem hle]
        · rw [Set.indicator_of_notMem (not_le.mpr
              (Real.strictAntiOn_cos hr ⟨hθ.1.le, hθ.2⟩ (lt_of_not_ge hle))),
            zero_mul, Set.indicator_of_notMem hle],
    setIntegral_indicator measurableSet_Iic,
    show Set.Ioc 0 Real.pi ∩ Set.Iic r = Set.Ioc 0 r from
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hr.2⟩, h.2⟩⟩]

/-- Concrete witness on `S²`: a closed hemisphere in `ℝ³` has uniform measure `1 / 2`. -/
theorem uniformSphereMeasure_real_closedSphericalCap_three_pi_div_two
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (closedSphericalCap (ξ : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 2))) = 1 / 2 := by
  rw [uniformSphereMeasure_real_closedSphericalCap (by omega) ξ
    ⟨by positivity, half_le_self Real.pi_pos.le⟩, sphereZonalNormConst_three]; simp [integral_sin]

/-- Two-sided `r ^ (d - 1)` measure bounds for closed spherical caps of angular radius
`r ∈ [0, π]` in dimension `2 ≤ d`. -/
theorem uniformSphereMeasure_real_closedSphericalCap_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ}, r ∈ Set.Icc 0 Real.pi →
        c₁ * r ^ (d - 1) ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
            (closedSphericalCap (ξ : EuclideanSpace ℝ (Fin d)) (Real.cos r)) ∧
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
            (closedSphericalCap (ξ : EuclideanSpace ℝ (Fin d)) (Real.cos r)) ≤
          c₂ * r ^ (d - 1) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hconst := sphereZonalNormConst_pos hd
  let c₁ := sphereZonalNormConst d * (2 / Real.pi) ^ (d - 2) / (2 ^ (d - 1) * ((d : ℝ) - 1))
  let c₂ := sphereZonalNormConst d / ((d : ℝ) - 1)
  refine ⟨c₁, by positivity, c₂, by positivity, fun ξ r hr ↦ ?_⟩
  rw [uniformSphereMeasure_real_closedSphericalCap hd ξ hr]
  have hpow : ∀ b, ∫ θ in (0 : ℝ)..b, θ ^ (d - 2) = b ^ (d - 1) / ((d : ℝ) - 1) := by
    intro b; rw [integral_pow, zero_pow (by omega), sub_zero, show d - 2 + 1 = d - 1 by omega,
      Nat.cast_sub hd]; push_cast; ring
  have hsin : ∀ a b, IntervalIntegrable (fun θ ↦ (Real.sin θ) ^ (d - 2)) volume a b :=
    fun a b ↦ (Real.continuous_sin.pow (d - 2)).intervalIntegrable a b
  constructor
  · have hhalf : ∫ θ in (0 : ℝ)..(r / 2), (Real.sin θ) ^ (d - 2) ≤
        ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ (d - 2) := by
      linarith [(intervalIntegral.integral_add_adjacent_intervals (hsin 0 (r / 2))
        (hsin (r / 2) r)).symm, intervalIntegral.integral_nonneg (μ := volume)
        (by linarith [hr.1] : r / 2 ≤ r) fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hr.1, hθ.1]) (hθ.2.trans hr.2)) (d - 2)]
    have hlow : (2 / Real.pi) ^ (d - 2) * ((r / 2) ^ (d - 1) / ((d : ℝ) - 1)) ≤
        ∫ θ in (0 : ℝ)..(r / 2), (Real.sin θ) ^ (d - 2) := by
      rw [← hpow (r / 2), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith [hr.1])
        (((continuous_pow (d - 2)).const_mul _).intervalIntegrable 0 (r / 2))
        (hsin 0 (r / 2)) fun θ hθ ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity [hθ.1])
          (Real.mul_le_sin hθ.1 (by linarith [hθ.2, hr.2])) (d - 2)
    exact (mul_le_mul_of_nonneg_left (hlow.trans hhalf) hconst.le).trans_eq' (by
      dsimp only [c₁]; rw [div_pow, div_pow]; field_simp [hd1.ne'])
  · exact (mul_le_mul_of_nonneg_left (show ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ (d - 2) ≤
        r ^ (d - 1) / ((d : ℝ) - 1) by
      rw [← hpow r]; exact intervalIntegral.integral_mono_on hr.1 (hsin 0 r)
        ((continuous_pow (d - 2)).intervalIntegrable 0 r) fun θ hθ ↦ pow_le_pow_left₀
          (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hr.2)) (Real.sin_le hθ.1) (d - 2))
      hconst.le).trans_eq (by dsimp only [c₂]; ring)

/-- Radial decay tail integral bound on `[r, π]` for `2 ≤ d` and `α > d - 1`. -/
theorem integral_rpow_div_one_add_mul_le_tail {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : ((d : ℝ) - 1) < α) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ r ∈ Set.Icc 0 Real.pi,
      ∫ θ in r..Real.pi, θ ^ (d - 2) / (1 + (N : ℝ) * θ) ^ α ≤
        C * (N : ℝ) ^ (-((d : ℝ) - 1)) / (1 + (N : ℝ) * r) ^ (α - ((d : ℝ) - 1)) := by
  let β : ℝ := α - ((d : ℝ) - 1); have hβ : 0 < β := sub_pos.mpr hα
  refine ⟨1 / β, one_div_pos.mpr hβ, fun N hN r hr ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1pos : ∀ θ ∈ Set.Icc r Real.pi, 0 < 1 + (N : ℝ) * θ := fun θ hθ ↦
    by linarith [mul_nonneg hNpos.le (hr.1.trans hθ.1)]
  have hclin : ContinuousOn (fun θ ↦ 1 + (N : ℝ) * θ) (Set.Icc r Real.pi) :=
    (by fun_prop : Continuous fun θ ↦ 1 + (N : ℝ) * θ).continuousOn
  have hcrhs : ContinuousOn (fun θ ↦ (N : ℝ) * (1 + (N : ℝ) * θ) ^ (-(β + 1)))
      (Set.uIcc r Real.pi) := by
    rw [Set.uIcc_of_le hr.2]; exact continuousOn_const.mul
      (hclin.rpow_const fun θ hθ ↦ Or.inl (h1pos θ hθ).ne')
  let F θ := -(1 / β) * (1 + (N : ℝ) * θ) ^ (-β)
  have hFTC : ∫ θ in r..Real.pi, (N : ℝ) * (1 + (N : ℝ) * θ) ^ (-(β + 1)) = F Real.pi - F r := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun θ hθ ↦ ?_)
      hcrhs.intervalIntegrable
    rw [Set.uIcc_of_le hr.2] at hθ
    convert ((by simpa using ((hasDerivAt_id θ).const_mul (N : ℝ)).const_add 1 :
      HasDerivAt (fun t ↦ 1 + (N : ℝ) * t) N θ).rpow_const
        (Or.inl (h1pos θ hθ).ne')).const_mul (-(1 / β)) using 1
    rw [show -β - 1 = -(β + 1) by ring]; field_simp [hβ.ne']
  refine (show ∫ θ in r..Real.pi, θ ^ (d - 2) / (1 + (N : ℝ) * θ) ^ α ≤
      (N : ℝ) ^ (-((d : ℝ) - 1)) * (F Real.pi - F r) by
    rw [← hFTC, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr.2 (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hr.2]; exact (continuous_pow (d - 2)).continuousOn.div
          (hclin.rpow_const fun θ hθ ↦ Or.inl (h1pos θ hθ).ne')
          fun θ hθ ↦ (Real.rpow_pos_of_pos (h1pos θ hθ) _).ne'))
      (hcrhs.intervalIntegrable.const_mul _) fun θ hθ ↦ ?_
    have h1 := h1pos θ hθ
    refine (show θ ^ (d - 2) / (1 + (N : ℝ) * θ) ^ α ≤
        (1 + (N : ℝ) * θ) ^ (d - 2) / ((N : ℝ) ^ (d - 2) * (1 + (N : ℝ) * θ) ^ α) by
      rw [← div_div, div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos h1 _),
        le_div_iff₀ (pow_pos hNpos _), mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hNpos.le (hr.1.trans hθ.1)) (by linarith) _).trans_eq ?_
    rw [div_mul_eq_div_div_swap, ← Real.rpow_natCast _ (d - 2), ← Real.rpow_sub h1,
      ← Real.rpow_natCast (N : ℝ) (d - 2), div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
      show (N : ℝ) ^ (-((d - 2 : ℕ) : ℝ)) = (N : ℝ) ^ (-((d : ℝ) - 1)) * N by
        rw [← Real.rpow_add_one hNpos.ne', Nat.cast_sub hd]; congr 1; push_cast; ring,
      show ((d - 2 : ℕ) : ℝ) - α = -(β + 1) by
        rw [Nat.cast_sub hd]; dsimp only [β]; push_cast; ring]; ring).trans <|
    (mul_le_mul_of_nonneg_left (show F Real.pi - F r ≤ (1 / β) * (1 + (N : ℝ) * r) ^ (-β) by
      dsimp only [F]; linarith [show (0 : ℝ) ≤ (1 / β) * (1 + (N : ℝ) * Real.pi) ^ (-β) by
        positivity]) (by positivity)).trans_eq <| by
      rw [Real.rpow_neg (x := 1 + (N : ℝ) * r) (by linarith [mul_nonneg hNpos.le hr.1]),
        div_eq_mul_inv]; dsimp only [β]; ring

/-- Full-interval radial decay integral bound on `[0, π]` for `2 ≤ d` and `α > d - 1`. -/
theorem integral_rpow_div_one_add_mul_le {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : ((d : ℝ) - 1) < α) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ (d - 2) / (1 + (N : ℝ) * θ) ^ α ≤
        C * (N : ℝ) ^ (-((d : ℝ) - 1)) := by
  obtain ⟨C, hCpos, hC⟩ := integral_rpow_div_one_add_mul_le_tail hd hα
  exact ⟨C, hCpos, fun N hN ↦ by simpa using hC N hN 0 ⟨le_rfl, Real.pi_pos.le⟩⟩

end SphericalPolar

section ZonalConvolution

/-- The localized spherical zonal kernel on `S^{d-1}` associated with cutoff `η` and scale `N`. -/
def zonalKernel (d : ℕ) (η : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * (n : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) * η ((n : ℝ) / (N : ℝ)) *
    (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval t

/-- Definitional formula for `MeasureTheory.zonalKernel`. -/
theorem zonalKernel_def (d : ℕ) (η : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    zonalKernel d η N t =
      ∑' n : ℕ, ((2 * (n : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) *
        η ((n : ℝ) / (N : ℝ)) * (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval t := rfl

/-- When `η` vanishes on `[B, ∞)` and `1 ≤ N`, `zonalKernel d η N t` is a finite sum. -/
theorem zonalKernel_eq_sum {d : ℕ} {B : ℝ} {η : ℝ → ℝ} (hηB : ∀ t ≥ B, η t = 0)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    zonalKernel d η N t =
      ∑ n ∈ range (Nat.ceil (max B 0 * (N : ℝ)) + 1),
        ((2 * (n : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) * η ((n : ℝ) / (N : ℝ)) *
          (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval t :=
  tsum_eq_sum fun n hn ↦ by
    have hz := cutoff_eq_zero_of_ge hηB le_rfl hN
      (by rw [mem_range, not_lt] at hn; omega : Nat.ceil (max B 0 * (N : ℝ)) ≤ n)
    simp only [add_zero] at hz; rw [hz, mul_zero, zero_mul]

/-- Continuity of `zonalKernel d η N` when `η` vanishes on `[B, ∞)` and `1 ≤ N`. -/
theorem continuous_zonalKernel {d : ℕ} {B : ℝ} {η : ℝ → ℝ} (hηB : ∀ t ≥ B, η t = 0)
    {N : ℕ} (hN : 1 ≤ N) : Continuous (zonalKernel d η N) := by
  rw [show zonalKernel d η N = _ from funext (zonalKernel_eq_sum hηB hN)]; fun_prop

/-- Concrete witness at `d = 3`, `N = 1`: `zonalKernel 3 η 1 t = 1` when `η 0 = 1` and
`η = 0` on `[1, ∞)`. -/
theorem zonalKernel_three_one_eq_one {η : ℝ → ℝ} (hη0 : η 0 = 1)
    (hη1 : ∀ t ≥ 1, η t = 0) (t : ℝ) : zonalKernel 3 η 1 t = 1 := by
  rw [zonalKernel_eq_sum (B := 1) hη1 le_rfl t,
    show Nat.ceil (max (1 : ℝ) 0 * ((1 : ℕ) : ℝ)) = 1 by norm_num, sum_range_succ, sum_range_one]
  norm_num [hη0, hη1 1 le_rfl]

/-- **Uniform `L¹(S^{d-1})` bound** for localized zonal kernels with `3 ≤ d`. -/
theorem integral_abs_zonalKernel_le {d : ℕ} (hd : 3 ≤ d) {δ B c₀ : ℝ} (hδ : 0 < δ)
    (hδB : δ < B) {η : ℝ → ℝ} (hη : ContDiff ℝ ((2 * ((d + 1) / 2) : ℕ)) η)
    (hη₀ : ∀ t ∈ Set.Icc 0 δ, η t = c₀) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫ ν : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |zonalKernel d η N ⟪(ξ : EuclideanSpace ℝ (Fin d)), (ν : EuclideanSpace ℝ (Fin d))⟫|
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤ C := by
  have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  obtain ⟨C_k, hCk_pos, hCk⟩ :=
    abs_tsum_gegenbauerPoly_scaling_le (half_pos hd2) hδ hδB d hη hη₀ hηB
  obtain ⟨C_r, hCr_pos, hCr⟩ :=
    integral_rpow_div_one_add_mul_le (d := d) (by omega) (α := (d : ℝ)) (by linarith)
  have hnorm_pos := sphereZonalNormConst_pos (d := d) (by omega)
  refine ⟨sphereZonalNormConst d * (C_k / ((d : ℝ) - 2)) * C_r, by positivity, ?_⟩
  intro N hN ξ; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous (fun t ↦ |zonalKernel d η N t|) := (continuous_zonalKernel hηB hN).abs
  rw [integral_zonal_uniformSphereMeasure (by omega) ξ hcont.aestronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left ((?_ : _ ≤ ((C_k / ((d : ℝ) - 2)) * (N : ℝ) ^ ((d : ℝ) - 1)) *
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ (d - 2) / (1 + (N : ℝ) * θ) ^ d).trans
      (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_natCast] using hCr N hN)
        (by positivity))) hnorm_pos.le).trans_eq <| by
    have hc : (N : ℝ) ^ ((d : ℝ) - 1) * (N : ℝ) ^ (-((d : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
    linear_combination sphereZonalNormConst d * (C_k / ((d : ℝ) - 2)) * C_r * hc
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (((hcont.comp Real.continuous_cos).mul
      (Real.continuous_sin.pow (d - 2))).intervalIntegrable 0 Real.pi)
    ((ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le Real.pi_pos.le]
      exact (continuous_pow (d - 2)).continuousOn.div (by fun_prop)
        fun θ hθ ↦ pow_ne_zero d (by linarith [mul_nonneg hNpos.le hθ.1]))).const_mul _)
    fun θ hθ ↦ ?_
  have hzk : |zonalKernel d η N (Real.cos θ)| ≤
      (C_k / ((d : ℝ) - 2)) * (N : ℝ) ^ ((d : ℝ) - 1) / (1 + (N : ℝ) * θ) ^ d := by
    rw [show zonalKernel d η N (Real.cos θ) = (1 / ((d : ℝ) - 2)) *
        ∑' n : ℕ, (2 * (n : ℝ) + 2 * (((d : ℝ) - 2) / 2)) * η ((n : ℝ) / (N : ℝ)) *
          (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval (Real.cos θ) by
        rw [zonalKernel_def, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring,
      abs_mul, abs_of_pos (one_div_pos.mpr hd2)]
    have h1 := hCk N hN θ hθ; rw [show 2 * (((d : ℝ) - 2) / 2) + 1 = (d : ℝ) - 1 by ring] at h1
    exact (mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hd2).le).trans_eq (by ring)
  exact (mul_le_mul hzk (pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    (Real.sin_le hθ.1) (d - 2)) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _)
    (by positivity [hθ.1])).trans_eq (by ring)

/-- **Uniform `Lᵖ` boundedness of localized spherical zonal convolutions**: for `3 ≤ d` and a
smooth scaling cutoff `η`, zonal convolution with `zonalKernel d η N` is uniformly bounded on
`Lᵖ(S^{d-1}, ℂ)` across all scales `N ≥ 1` and exponents `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_zonalConvolution_le {d : ℕ} (hd : 3 ≤ d) {δ B c₀ : ℝ} (hδ : 0 < δ)
    (hδB : δ < B) {η : ℝ → ℝ} (hη : ContDiff ℝ ((2 * ((d + 1) / 2) : ℕ)) η)
    (hη₀ : ∀ t ∈ Set.Icc 0 δ, η t = c₀) (hηB : ∀ t ≥ B, η t = 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ,
        AEStronglyMeasurable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) →
        eLpNorm (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∫ ν, f ν *
            (zonalKernel d η N ⟪(ξ : EuclideanSpace ℝ (Fin d)),
              (ν : EuclideanSpace ℝ (Fin d))⟫ : ℂ)
            ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
          p (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal C * eLpNorm f p (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d); let ω := uniformSphereMeasure E
  obtain ⟨C, hCpos, hL1⟩ := integral_abs_zonalKernel_le hd hδ hδB hη hη₀ hηB
  refine ⟨C, hCpos, fun N hN p hp f hf ↦ ?_⟩
  let k : sphere (0 : E) 1 → sphere (0 : E) 1 → ℝ≥0∞ := fun ξ ν ↦
    ENNReal.ofReal |zonalKernel d η N ⟪(ξ : E), (ν : E)⟫|
  have hinner : Continuous fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      ⟪(q.1 : E), (q.2 : E)⟫ := by fun_prop
  have hrow : ∀ ξ : sphere (0 : E) 1, ∫⁻ ν, k ξ ν ∂ω ≤ ENNReal.ofReal C := fun ξ ↦ by
    have hint_ξ : Integrable (fun ν : sphere (0 : E) 1 ↦
        |zonalKernel d η N ⟪(ξ : E), (ν : E)⟫|) ω :=
      ((continuous_zonalKernel (d := d) hηB hN).abs.comp
        (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ξ
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hL1 N hN ξ)
  have hk_meas : AEMeasurable (Function.uncurry k) (ω.prod ω) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_zonalKernel (d := d) hηB hN).abs.comp hinner)).measurable.aemeasurable
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := ω) (ν := ω) (k := k) hk_meas
    hf.eNorm hp (Filter.Eventually.of_forall hrow) (Filter.Eventually.of_forall fun ν ↦ by
      rw [show (fun ξ ↦ k ξ ν) = fun ξ ↦ k ν ξ from
        funext fun ξ ↦ by dsimp only [k]; rw [real_inner_comm]]; exact hrow ν)
  have h0 : 0 ≤ 1 - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hptop; · simp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hptop hp))
  rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
    eLpNorm_eNorm f hf] at hschur
  have hconv_m : AEStronglyMeasurable (fun ξ : sphere (0 : E) 1 ↦
      ∫ ν, f ν * (zonalKernel d η N ⟪(ξ : E), (ν : E)⟫ : ℂ) ∂ω) ω :=
    ((hf.comp_snd (μ := ω)).mul (Complex.continuous_ofReal.comp
      ((continuous_zonalKernel (d := d) hηB hN).comp
        hinner)).aestronglyMeasurable).integral_prod_right'
  refine (eLpNorm_mono_eNorm hconv_m fun ξ ↦ ?_).trans hschur
  rw [eNorm_eq_self]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ν ↦ ?_)
  rw [eNorm_mul, mul_comm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

end ZonalConvolution

end MeasureTheory
