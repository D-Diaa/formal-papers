module

public import PaperLib.Analysis.MvPolynomial.CircleZonal
public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical Spherical Zonal Polynomials, $\ell^1$ Forward Differences, and Circle Localization

Defines canonical spherical zonal polynomials `Polynomial.sphereZonalPoly d m t` across all sphere
dimensions `1 ≤ d` ($\mathbb{S}^d \subset \mathbb{R}^{d+1}$), develops $\ell^1$ forward-difference
bounds for rescaled $W^{j,1}$ cutoffs, and proves the $W^{K,1}$ localized zonal kernel bound in
dimension `d = 1` via iterated Abel summation.

## Main declarations

* `Polynomial.sphereZonalPoly`, `Polynomial.sphereZonalPoly_def`, `Polynomial.sphereZonalPoly_one`,
  `Polynomial.sphereZonalPoly_of_two_le`, `Polynomial.sphereZonalPoly_zero_deg`,
  `Polynomial.zonalHarmonic_eq_sphereZonalPoly`, `Polynomial.sphereZonalPoly_neg`,
  `Polynomial.sphereZonalPoly_eval_one_pos`, `Polynomial.abs_sphereZonalPoly_le_eval_one`,
  `Polynomial.sphereZonalPoly_eval_one_le_rpow`.
* `Polynomial.integrable_iteratedDeriv_of_eq_zero_outside`,
  `Polynomial.abs_tsum_sphereZonalPoly_trivial_le`.
* `Polynomial.sum_abs_comp_div_le`, `Polynomial.sum_abs_fwdDiff_one_comp_div_le`,
  `Polynomial.tsum_abs_comp_div_le`, `Polynomial.tsum_abs_fwdDiff_one_comp_div_le`.
* `Polynomial.abs_tsum_sphereZonalPoly_one_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Nat RealInnerProductSpace Topology

namespace Polynomial

section SphereZonalPoly

/-- Canonical degree-`m` spherical zonal polynomial on $\mathbb{S}^d \subset \mathbb{R}^{d+1}$
(`1 ≤ d`), given by `(if m = 0 then 1 else 2) * T_m(t)` for `d = 1` and
`((2m + d - 1)/(d - 1)) * C_m^{(d-1)/2}(t)` for `2 ≤ d`. -/
def sphereZonalPoly (d m : ℕ) (t : ℝ) : ℝ :=
  if d = 1 then (if m = 0 then 1 else 2) * (Chebyshev.T ℝ m).eval t
  else ((2 * (m : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
    (gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) m).eval t

/-- Definitional formula for `Polynomial.sphereZonalPoly`. -/
theorem sphereZonalPoly_def (d m : ℕ) (t : ℝ) :
    sphereZonalPoly d m t =
      if d = 1 then (if m = 0 then 1 else 2) * (Chebyshev.T ℝ m).eval t
      else ((2 * (m : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) m).eval t := rfl

/-- Specialization of `sphereZonalPoly` at `d = 1` ($\mathbb{S}^1 \subset \mathbb{R}^2$). -/
@[simp, grind =]
theorem sphereZonalPoly_one (m : ℕ) (t : ℝ) :
    sphereZonalPoly 1 m t = (if m = 0 then 1 else 2) * (Chebyshev.T ℝ m).eval t := by
  simp [sphereZonalPoly_def]

/-- Specialization of `sphereZonalPoly` for `2 ≤ d` ($\mathbb{S}^d \subset \mathbb{R}^{d+1}$). -/
theorem sphereZonalPoly_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (t : ℝ) :
    sphereZonalPoly d m t =
      ((2 * (m : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) m).eval t := by
  rw [sphereZonalPoly_def, ite_eq_right (fun h ↦ by omega)]

/-- At degree `m = 0`, `sphereZonalPoly d 0 t = 1` for every `1 ≤ d`. -/
@[simp]
theorem sphereZonalPoly_zero_deg {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    sphereZonalPoly d 0 t = 1 := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simp
  · have hdt : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    rw [sphereZonalPoly_of_two_le (by omega), gegenbauerPoly_zero, eval_one, mul_one,
      Nat.cast_zero, mul_zero, zero_add, div_self (by linarith)]

/-- Identification of the Riesz zonal reproducing harmonic `MvPolynomial.zonalHarmonic` on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$ (`1 ≤ d`) with `sphereZonalPoly d m ⟪ξ, η⟫`. -/
theorem zonalHarmonic_eq_sphereZonalPoly {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (MvPolynomial.zonalHarmonic m ξ :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) η =
      sphereZonalPoly d m
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simpa [sphereZonalPoly_one] using MvPolynomial.zonalHarmonic_fin_two_apply m ξ η
  · rw [sphereZonalPoly_of_two_le (by omega)]
    exact MvPolynomial.zonalHarmonic_fin_succ_apply (by omega : 2 ≤ d) m ξ η

/-- Parity symmetry `sphereZonalPoly d m (-t) = (-1)^m * sphereZonalPoly d m t`. -/
theorem sphereZonalPoly_neg (d m : ℕ) (t : ℝ) :
    sphereZonalPoly d m (-t) = (-1 : ℝ) ^ m * sphereZonalPoly d m t := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [sphereZonalPoly_one, sphereZonalPoly_one, Chebyshev.T_eval_neg]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : ((k + k : ℕ) : ℤ).negOnePow = 1 := by
        rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, Int.negOnePow_two_mul]
      rw [hk, Units.val_one, Int.cast_one, one_mul, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul]
    · have hk : ((2 * k + 1 : ℕ) : ℤ).negOnePow = -1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.negOnePow_add,
          Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
      rw [hk, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, pow_succ, pow_mul,
        neg_one_sq, one_pow, one_mul]
      ring
  · rw [sphereZonalPoly_def, ite_eq_right hd1, sphereZonalPoly_def, ite_eq_right hd1,
      gegenbauerPoly_eval_neg]
    ring

/-- Strict positivity of `sphereZonalPoly d m 1` for every `1 ≤ d` and `m : ℕ`. -/
theorem sphereZonalPoly_eval_one_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    0 < sphereZonalPoly d m 1 := by
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [sphereZonalPoly_one, Chebyshev.T_eval_one, mul_one]
    split_ifs <;> norm_num
  · have hdt : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    rw [sphereZonalPoly_of_two_le (by omega)]
    exact mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
      (eval_one_gegenbauerPoly_pos (by linarith) m)

/-- Uniform bound `|sphereZonalPoly d m t| ≤ sphereZonalPoly d m 1` for all `t ∈ [-1, 1]` and
`1 ≤ d`. -/
theorem abs_sphereZonalPoly_le_eval_one {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |sphereZonalPoly d m t| ≤ sphereZonalPoly d m 1 := by
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [sphereZonalPoly_one, sphereZonalPoly_one, Chebyshev.T_eval_one, mul_one, abs_mul]
    have hcoeff : 0 ≤ if m = 0 then (1 : ℝ) else 2 := by split_ifs <;> norm_num
    rw [abs_of_nonneg hcoeff]
    exact mul_le_of_le_one_right hcoeff (Chebyshev.abs_eval_T_real_le_one m (abs_le.mpr ht))
  · have hdt : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have hcoeff : 0 < (2 * (m : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) :=
      div_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
    rw [sphereZonalPoly_of_two_le (by omega), sphereZonalPoly_of_two_le (by omega), abs_mul,
      abs_of_pos hcoeff]
    exact mul_le_mul_of_nonneg_left
      (abs_gegenbauerPoly_eval_le_eval_one (by linarith) m ht) hcoeff.le

/-- Polynomial growth bound `sphereZonalPoly d m 1 ≤ C * (m + 1) ^ (d - 1)` for `1 ≤ d`. -/
theorem sphereZonalPoly_eval_one_le_rpow {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ m : ℕ, sphereZonalPoly d m 1 ≤ C * ((m : ℝ) + 1) ^ ((d : ℝ) - 1) := by
  rcases eq_or_ne d 1 with rfl | hd1
  · refine ⟨2, by norm_num, fun m ↦ ?_⟩
    rw [sphereZonalPoly_one, Chebyshev.T_eval_one, mul_one]
    norm_num; split_ifs <;> norm_num
  · have hdt : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    let lam : ℝ := ((d : ℝ) - 1) / 2
    have hlam : 0 < lam := by dsimp only [lam]; linarith
    let C : ℝ := ((d : ℝ) / ((d : ℝ) - 1)) * Real.exp (max (2 * lam - 1) 0)
    have hCpos : 0 < C := mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)
    refine ⟨C, hCpos, fun m ↦ ?_⟩
    rw [sphereZonalPoly_of_two_le (by omega)]
    have hm_le : (2 * (m : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) ≤
        ((d : ℝ) / ((d : ℝ) - 1)) * ((m : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hg := eval_one_gegenbauerPoly_le_rpow hlam m
    have hexp : 2 * lam - 1 = (d : ℝ) - 2 := by dsimp only [lam]; ring
    rw [hexp] at hg
    have hmul := mul_le_mul hm_le hg (eval_one_gegenbauerPoly_pos hlam m).le
      (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    refine hmul.trans_eq ?_
    have hrpow : ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ ((d : ℝ) - 2) =
        ((m : ℝ) + 1) ^ ((d : ℝ) - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (by positivity : (m : ℝ) + 1 ≠ 0)]
      congr 1; ring
    dsimp only [C]; rw [hexp]
    linear_combination ((d : ℝ) / ((d : ℝ) - 1)) * Real.exp (max ((d : ℝ) - 2) 0) * hrpow

end SphereZonalPoly

section L1ForwardDiff

/-- If `η ∈ C^K(ℝ)` vanishes outside `(A, B)`, then every derivative `iteratedDeriv j η`
(`j ≤ K`) vanishes outside `[A, B]` and is integrable on `ℝ`. -/
theorem integrable_iteratedDeriv_of_eq_zero_outside {K : ℕ} {A B : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ K η) (hηA : ∀ t ≤ A, η t = 0) (hηB : ∀ t ≥ B, η t = 0)
    {j : ℕ} (hj : j ≤ K) : Integrable (iteratedDeriv j η) := by
  have hcont : Continuous (iteratedDeriv j η) :=
    hη.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hsupp : Function.support (iteratedDeriv j η) ⊆ Set.Icc A B := by
    intro t ht
    by_contra hnt
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnt
    have hev : η =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      rcases hnt with htA | htB
      · exact Filter.eventually_of_mem (Iio_mem_nhds htA) fun u hu ↦ hηA u (le_of_lt hu)
      · exact Filter.eventually_of_mem (Ioi_mem_nhds htB) fun u hu ↦ hηB u (le_of_lt hu)
    exact ht (by simp [hev.iteratedDeriv_eq])
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

/-- $\ell^1$ sampling bound for a `W^{1,1}` function at lattice spacing `1 / N`:
`∑ m ∈ range M, |η (m / N)| ≤ N * ∫ |η| + ∫ |deriv η|`. -/
theorem sum_abs_comp_div_le {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_int : Integrable η) (hη'_int : Integrable (deriv η)) :
    ∑ m ∈ range M, |η ((m : ℝ) / (N : ℝ))| ≤
      (N : ℝ) * (∫ t : ℝ, |η t|) + ∫ t : ℝ, |deriv η t| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let x : ℕ → ℝ := fun m ↦ (m : ℝ) / (N : ℝ)
  have hx_le : ∀ m : ℕ, x m ≤ x (m + 1) := fun m ↦ by
    dsimp only [x]; gcongr; exact_mod_cast Nat.le_succ m
  have hdiff : Differentiable ℝ η := hη.differentiable (by simp)
  have hcd : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hstep : ∀ m : ℕ, |η (x m)| ≤
      (N : ℝ) * (∫ t in x m..x (m + 1), |η t|) + ∫ u in x m..x (m + 1), |deriv η u| := by
    intro m
    have hpt : ∀ t ∈ Set.Icc (x m) (x (m + 1)),
        |η (x m)| ≤ |η t| + ∫ u in x m..x (m + 1), |deriv η u| := fun t ht ↦ by
      have hftc : η t - η (x m) = ∫ u in x m..t, deriv η u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hdiff u).hasDerivAt) (hcd.intervalIntegrable _ _)).symm
      have habs : |η (x m)| ≤ |η t| + |∫ u in x m..t, deriv η u| := by
        rw [show η (x m) = η t - ∫ u in x m..t, deriv η u by linarith]
        exact abs_sub _ _
      have hint1 : |∫ u in x m..t, deriv η u| ≤ ∫ u in x m..t, |deriv η u| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
      have hint2 : ∫ u in x m..t, |deriv η u| ≤ ∫ u in x m..x (m + 1), |deriv η u| :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hcd.abs.intervalIntegrable _ _)
      linarith
    have hint_t : (1 / (N : ℝ)) * |η (x m)| ≤
        (∫ t in x m..x (m + 1), |η t|) + (1 / (N : ℝ)) * ∫ u in x m..x (m + 1), |deriv η u| := by
      have hlen : x (m + 1) - x m = 1 / (N : ℝ) := by
        dsimp only [x]; push_cast; field_simp [hNpos.ne']; ring
      have hconst1 : ∫ _ in x m..x (m + 1), |η (x m)| = (1 / (N : ℝ)) * |η (x m)| := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      have hconst2 : ∫ _ in x m..x (m + 1), ∫ u in x m..x (m + 1), |deriv η u| =
          (1 / (N : ℝ)) * ∫ u in x m..x (m + 1), |deriv η u| := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      rw [← hconst1, ← hconst2, ← intervalIntegral.integral_add
        (hη.continuous.abs.intervalIntegrable _ _) intervalIntegrable_const]
      exact intervalIntegral.integral_mono_on (hx_le m) intervalIntegrable_const
        ((hη.continuous.abs.add continuous_const).intervalIntegrable _ _) hpt
    have hmul := mul_le_mul_of_nonneg_left hint_t hNpos.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul, one_mul] at hmul
    exact hmul
  calc ∑ m ∈ range M, |η (x m)|
      ≤ ∑ m ∈ range M,
          ((N : ℝ) * (∫ t in x m..x (m + 1), |η t|) + ∫ u in x m..x (m + 1), |deriv η u|) :=
        sum_le_sum fun m _ ↦ hstep m
    _ = (N : ℝ) * (∑ m ∈ range M, ∫ t in x m..x (m + 1), |η t|) +
          ∑ m ∈ range M, ∫ u in x m..x (m + 1), |deriv η u| := by
        rw [sum_add_distrib, ← mul_sum]
    _ = (N : ℝ) * (∫ t in (0 : ℝ)..x M, |η t|) + ∫ u in (0 : ℝ)..x M, |deriv η u| := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦
            hη.continuous.abs.intervalIntegrable _ _),
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦
            hcd.abs.intervalIntegrable _ _)]
        simp [x]
    _ ≤ (N : ℝ) * (∫ t : ℝ, |η t|) + ∫ u : ℝ, |deriv η u| := by
        have h1 : ∫ t in (0 : ℝ)..x M, |η t| ≤ ∫ t : ℝ, |η t| := by
          rw [intervalIntegral.integral_of_le (by dsimp only [x]; positivity)]
          exact setIntegral_le_integral hη_int.norm (Filter.Eventually.of_forall fun _ ↦
            abs_nonneg _)
        have h2 : ∫ u in (0 : ℝ)..x M, |deriv η u| ≤ ∫ u : ℝ, |deriv η u| := by
          rw [intervalIntegral.integral_of_le (by dsimp only [x]; positivity)]
          exact setIntegral_le_integral hη'_int.norm (Filter.Eventually.of_forall fun _ ↦
            abs_nonneg _)
        gcongr

private lemma sum_abs_iterate_fwdDiff_le :
    ∀ (k : ℕ) {h : ℝ} (_hh : 0 < h) (M : ℕ) (x₀ : ℝ) {f : ℝ → ℝ},
      ContDiff ℝ ((k + 1 : ℕ)) f → Integrable (iteratedDeriv (k + 1) f) →
      ∑ m ∈ range M, |(fwdDiff h)^[k + 1] f (x₀ + (m : ℝ) * h)| ≤
        h ^ k * ∫ u : ℝ, |iteratedDeriv (k + 1) f u|
  | 0, h, hh, M, x₀, f, hf, hf_int => by
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hcd : Continuous (iteratedDeriv 1 f) := hf.continuous_iteratedDeriv 1 le_rfl
    have hterm : ∀ m : ℕ, |(fwdDiff h)^[1] f (x₀ + (m : ℝ) * h)| ≤
        ∫ u in (x₀ + (m : ℝ) * h)..(x₀ + ((m + 1 : ℕ) : ℝ) * h), |iteratedDeriv 1 f u| := by
      intro m
      rw [Function.iterate_one, fwdDiff, show x₀ + ((m + 1 : ℕ) : ℝ) * h =
          x₀ + (m : ℝ) * h + h by push_cast; ring]
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ by simpa [iteratedDeriv_one] using (hdiff u).hasDerivAt)
          (hcd.intervalIntegrable _ _)]
      exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
    calc ∑ m ∈ range M, |(fwdDiff h)^[1] f (x₀ + (m : ℝ) * h)|
        ≤ ∑ m ∈ range M,
            ∫ u in (x₀ + (m : ℝ) * h)..(x₀ + ((m + 1 : ℕ) : ℝ) * h), |iteratedDeriv 1 f u| :=
          sum_le_sum fun m _ ↦ hterm m
      _ = ∫ u in (x₀ + ((0 : ℕ) : ℝ) * h)..(x₀ + (M : ℝ) * h), |iteratedDeriv 1 f u| :=
          intervalIntegral.sum_integral_adjacent_intervals
            (a := fun m : ℕ ↦ x₀ + (m : ℝ) * h) fun k _ ↦ hcd.abs.intervalIntegrable _ _
      _ ≤ ∫ u : ℝ, |iteratedDeriv 1 f u| := by
          rw [Nat.cast_zero, zero_mul, add_zero, intervalIntegral.integral_of_le (by
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hh.le])]
          exact setIntegral_le_integral hf_int.norm (Filter.Eventually.of_forall fun _ ↦
            abs_nonneg _)
      _ = h ^ 0 * ∫ u : ℝ, |iteratedDeriv 1 f u| := by simp
  | k + 1, h, hh, M, x₀, f, hf, hf_int => by
    let g : ℝ → ℝ := fwdDiff h f
    have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    have hg : ContDiff ℝ ((k + 1 : ℕ)) g :=
      ((hf.comp (contDiff_id.add (contDiff_const (c := h)))).sub hf).of_le hle
    have hf_sh : ContDiff ℝ ((k + 2 : ℕ)) (fun t ↦ f (t + h)) :=
      hf.comp (contDiff_id.add (contDiff_const (c := h)))
    have hg_deriv : ∀ u : ℝ,
        iteratedDeriv (k + 1) g u =
          ∫ s in (0 : ℝ)..h, iteratedDeriv (k + 2) f (u + s) := fun u ↦ by
      have heq : iteratedDeriv (k + 1) g u =
          iteratedDeriv (k + 1) f (u + h) - iteratedDeriv (k + 1) f u := by
        change iteratedDeriv (k + 1) (fun t ↦ f (t + h) - f t) u = _
        simpa only [iteratedDeriv_comp_add_const] using
          iteratedDeriv_fun_sub ((hf_sh.of_le hle).contDiffAt (x := u))
            ((hf.of_le hle).contDiffAt (x := u))
      have hdiff_k : Differentiable ℝ (iteratedDeriv (k + 1) f) :=
        hf.differentiable_iteratedDeriv (k + 1) (by norm_cast; omega)
      have hcd_k2 : Continuous (iteratedDeriv (k + 2) f) :=
        hf.continuous_iteratedDeriv (k + 2) le_rfl
      have hftc : iteratedDeriv (k + 1) f (u + h) - iteratedDeriv (k + 1) f u =
          ∫ s in (0 : ℝ)..h, iteratedDeriv (k + 2) f (u + s) := by
        have hftc_s := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ iteratedDeriv (k + 1) f (u + s))
          (f' := fun s ↦ iteratedDeriv (k + 2) f (u + s)) (a := 0) (b := h)
          (fun s _ ↦ by
            have hcomp_d := (hdiff_k (u + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add u)
            simpa only [Function.comp_def, mul_one, ← iteratedDeriv_succ] using hcomp_d)
          ((hcd_k2.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
        simpa [add_zero] using hftc_s.symm
      exact heq.trans hftc
    let ψ : ℝ → ℝ := fun z ↦ |iteratedDeriv (k + 2) f z|
    have hψ_cont : Continuous ψ := (hf.continuous_iteratedDeriv (k + 2) le_rfl).abs
    have hψ_int : Integrable ψ := hf_int.norm
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 h)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let F : ℝ × ℝ → ℝ := fun p ↦ ψ (p.2 + p.1)
    have hF_meas : AEStronglyMeasurable F (μ.prod volume) :=
      (hψ_cont.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
    have hF_int_row : ∀ s : ℝ, Integrable (fun u ↦ F (s, u)) volume := fun s ↦
      hψ_int.comp_add_right s
    have hψ_nn : ∀ z, 0 ≤ ψ z := fun z ↦ abs_nonneg _
    have hF_int_norm : Integrable (fun s ↦ ∫ u : ℝ, ‖F (s, u)‖) μ := by
      have hc : (fun s : ℝ ↦ ∫ u : ℝ, ‖F (s, u)‖) = fun _ ↦ ∫ z : ℝ, ψ z := by
        funext s
        have hnn : (fun u : ℝ ↦ ‖F (s, u)‖) = fun u : ℝ ↦ ψ (u + s) :=
          _root_.funext fun u ↦ by
            simp only [F, Real.norm_eq_abs]; exact abs_of_nonneg (hψ_nn _)
        rw [hnn, integral_add_right_eq_self]
      rw [hc]; exact integrable_const _
    have hF_prod : Integrable F (μ.prod volume) :=
      (integrable_prod_iff hF_meas).mpr ⟨Filter.Eventually.of_forall hF_int_row, hF_int_norm⟩
    have hI_int : Integrable (fun u : ℝ ↦ ∫ s in Set.Ioc 0 h, ψ (u + s)) volume :=
      hF_prod.integral_prod_right
    have hg_pt : ∀ u : ℝ, |iteratedDeriv (k + 1) g u| ≤ ∫ s in Set.Ioc 0 h, ψ (u + s) :=
      fun u ↦ by
        rw [hg_deriv u, ← intervalIntegral.integral_of_le hh.le]
        exact intervalIntegral.abs_integral_le_integral_abs hh.le
    have hg_cont : Continuous (iteratedDeriv (k + 1) g) :=
      hg.continuous_iteratedDeriv (k + 1) le_rfl
    have hg_int : Integrable (iteratedDeriv (k + 1) g) :=
      hI_int.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using hg_pt u)
    have hL1_g : ∫ u : ℝ, |iteratedDeriv (k + 1) g u| ≤ h * ∫ z : ℝ, ψ z := by
      calc ∫ u : ℝ, |iteratedDeriv (k + 1) g u|
          ≤ ∫ u : ℝ, ∫ s in Set.Ioc 0 h, ψ (u + s) :=
            integral_mono hg_int.norm hI_int hg_pt
        _ = ∫ s in Set.Ioc 0 h, ∫ u : ℝ, ψ (u + s) :=
            (integral_integral_swap hF_prod).symm
        _ = ∫ _ in Set.Ioc 0 h, ∫ z : ℝ, ψ z := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            exact integral_add_right_eq_self ψ s
        _ = h * ∫ z : ℝ, ψ z := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh.le, sub_zero]
    have hih := sum_abs_iterate_fwdDiff_le k hh M x₀ hg hg_int
    calc ∑ m ∈ range M, |(fwdDiff h)^[k + 2] f (x₀ + (m : ℝ) * h)|
        = ∑ m ∈ range M, |(fwdDiff h)^[k + 1] g (x₀ + (m : ℝ) * h)| := by
          refine sum_congr rfl fun m _ ↦ ?_
          rw [Function.iterate_succ_apply]
      _ ≤ h ^ k * ∫ u : ℝ, |iteratedDeriv (k + 1) g u| := hih
      _ ≤ h ^ k * (h * ∫ z : ℝ, ψ z) := mul_le_mul_of_nonneg_left hL1_g (pow_nonneg hh.le _)
      _ = h ^ (k + 1) * ∫ u : ℝ, |iteratedDeriv (k + 2) f u| := by
          dsimp only [ψ]; rw [pow_succ']; ring

/-- $\ell^1$ bound for iterated unit forward differences of a rescaled `W^{j,1}` function:
for `1 ≤ j` and `1 ≤ N`,
`∑ m ∈ range M, |(fwdDiff 1)^[j] (fun k ↦ η (k / N)) m| ≤ N ^ (-(j - 1)) * ∫ |η^{(j)}|`. -/
theorem sum_abs_fwdDiff_one_comp_div_le {j N : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N) (M : ℕ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ j η) (hη_int : Integrable (iteratedDeriv j η)) :
    ∑ m ∈ range M, |(fwdDiff (1 : ℕ))^[j] (fun k : ℕ ↦ η ((k : ℝ) / (N : ℝ))) m| ≤
      (N : ℝ) ^ (-((j - 1 : ℕ) : ℝ)) * ∫ t : ℝ, |iteratedDeriv j η t| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcomp : ∀ n (m : ℕ),
      (fwdDiff (1 : ℕ))^[n] (fun k : ℕ ↦ η ((k : ℝ) / (N : ℝ))) m =
        (fwdDiff (1 / (N : ℝ)))^[n] η (0 + (m : ℝ) * (1 / (N : ℝ))) := fun n ↦ by
    induction n with
    | zero => intro m; simp [div_eq_mul_inv]
    | succ n ih =>
      intro m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
        ih (m + 1), ih m, show (0 : ℝ) + ((m + 1 : ℕ) : ℝ) * (1 / (N : ℝ)) =
          0 + (m : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) by push_cast; ring]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hbd := sum_abs_iterate_fwdDiff_le k (one_div_pos.mpr hNpos) M 0 hη hη_int
  have hpow_eq : (1 / (N : ℝ)) ^ k = (N : ℝ) ^ (-(k : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hNpos.le]
  rw [hpow_eq] at hbd
  simpa only [hcomp, Nat.succ_sub_one] using hbd

/-- Infinite-series version of `sum_abs_comp_div_le` when `η` vanishes on `[B, ∞)`. -/
theorem tsum_abs_comp_div_le {B : ℝ} {N : ℕ} (hN : 1 ≤ N) {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hηB : ∀ t ≥ B, η t = 0) (hη_int : Integrable η)
    (hη'_int : Integrable (deriv η)) :
    ∑' m : ℕ, |η ((m : ℝ) / (N : ℝ))| ≤ (N : ℝ) * (∫ t : ℝ, |η t|) + ∫ t : ℝ, |deriv η t| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil (max B 0 * (N : ℝ)) + 1
  rw [tsum_eq_sum (s := range M) fun m hm ↦ by
    have hm_le : B ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr <| by
      have : (Nat.ceil (max B 0 * (N : ℝ)) : ℝ) ≤ m := by
        exact_mod_cast (by rw [mem_range, not_lt] at hm; omega :
          Nat.ceil (max B 0 * (N : ℝ)) ≤ m)
      have hmB : B * (N : ℝ) ≤ max B 0 * (N : ℝ) := by gcongr; exact le_max_left B 0
      exact hmB.trans ((Nat.le_ceil _).trans this)
    rw [hηB _ hm_le, abs_zero]]
  exact sum_abs_comp_div_le hN M hη hη_int hη'_int

/-- Infinite-series version of `sum_abs_fwdDiff_one_comp_div_le` when `η` vanishes on `[B, ∞)`.
-/
theorem tsum_abs_fwdDiff_one_comp_div_le {B : ℝ} {j N : ℕ} (hj : 1 ≤ j)
    (hN : 1 ≤ N) {η : ℝ → ℝ} (hη : ContDiff ℝ j η) (hηB : ∀ t ≥ B, η t = 0)
    (hη_int : Integrable (iteratedDeriv j η)) :
    ∑' m : ℕ, |(fwdDiff (1 : ℕ))^[j] (fun k : ℕ ↦ η ((k : ℝ) / (N : ℝ))) m| ≤
      (N : ℝ) ^ (-((j - 1 : ℕ) : ℝ)) * ∫ t : ℝ, |iteratedDeriv j η t| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil (max B 0 * (N : ℝ)) + 1
  rw [tsum_eq_sum (s := range M) fun m hm ↦ by
    rw [fwdDiff_iter_eq_sum_shift, sum_eq_zero fun k _ ↦ ?_, abs_zero]
    simp only [smul_eq_mul, mul_one]
    have hk_le : B ≤ ((m + k : ℕ) : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr <| by
      have : (Nat.ceil (max B 0 * (N : ℝ)) : ℝ) ≤ m := by
        exact_mod_cast (by rw [mem_range, not_lt] at hm; omega :
          Nat.ceil (max B 0 * (N : ℝ)) ≤ m)
      have hmk : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      have hmB : B * (N : ℝ) ≤ max B 0 * (N : ℝ) := by gcongr; exact le_max_left B 0
      exact hmB.trans ((Nat.le_ceil _).trans (this.trans hmk))
    rw [hηB _ hk_le, smul_zero]]
  exact sum_abs_fwdDiff_one_comp_div_le hj hN M hη hη_int

end L1ForwardDiff

section CircleKernelLocalization

/-- Trivial $W^{1,1}$ kernel bound valid for all `1 ≤ d`, `0 < B`, `1 ≤ N`, and `θ : ℝ`. -/
theorem abs_tsum_sphereZonalPoly_trivial_le {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable η → Integrable (deriv η) → (∀ t ≥ B, η t = 0) → ∀ θ : ℝ,
      |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)| ≤
        C * ((N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u|) * (N : ℝ) ^ (d - 1) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := sphereZonalPoly_eval_one_le_rpow hd
  refine ⟨Cg * (B + 2) ^ (d - 1), mul_pos hCg_pos (pow_pos (by linarith) _), ?_⟩
  intro N hN η hη hη_int hη'_int hηB θ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil (B * (N : ℝ))
  rw [tsum_eq_sum (s := range (M + 1)) fun m hm ↦ by
    have hm_le : B ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr <|
      (Nat.le_ceil _).trans (by exact_mod_cast (by rw [mem_range, not_lt] at hm; omega : M ≤ m))
    rw [hηB _ hm_le, zero_mul]]
  have hM_lt : (M : ℝ) < B * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpoly : ∀ m ∈ range (M + 1),
      |sphereZonalPoly d m (Real.cos θ)| ≤ Cg * (B + 2) ^ (d - 1) * (N : ℝ) ^ (d - 1) := by
    intro m hm
    have hm1 : (m : ℝ) + 1 ≤ (B + 2) * (N : ℝ) := by
      have : (m : ℝ) + 1 ≤ (M : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hm)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have h1 := (abs_sphereZonalPoly_le_eval_one hd m
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans (hCg m)
    have h2 : ((m : ℝ) + 1) ^ ((d : ℝ) - 1) ≤ ((B + 2) * (N : ℝ)) ^ (d - 1) := by
      rw [← Real.rpow_natCast ((B + 2) * (N : ℝ)) (d - 1), Nat.cast_sub hd, Nat.cast_one]
      exact Real.rpow_le_rpow (by positivity) hm1 (by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
    calc |sphereZonalPoly d m (Real.cos θ)| ≤ Cg * ((m : ℝ) + 1) ^ ((d : ℝ) - 1) := h1
      _ ≤ Cg * ((B + 2) * (N : ℝ)) ^ (d - 1) := mul_le_mul_of_nonneg_left h2 hCg_pos.le
      _ = Cg * (B + 2) ^ (d - 1) * (N : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
  calc |∑ m ∈ range (M + 1), η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)|
      ≤ ∑ m ∈ range (M + 1), |η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly d m (Real.cos θ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range (M + 1),
          |η ((m : ℝ) / (N : ℝ))| * (Cg * (B + 2) ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hpoly m hm) (abs_nonneg _)
    _ = Cg * (B + 2) ^ (d - 1) * (N : ℝ) ^ (d - 1) *
          ∑ m ∈ range (M + 1), |η ((m : ℝ) / (N : ℝ))| := by rw [← sum_mul]; ring
    _ ≤ Cg * (B + 2) ^ (d - 1) * (N : ℝ) ^ (d - 1) *
          ((N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u|) :=
        mul_le_mul_of_nonneg_left (sum_abs_comp_div_le hN (M + 1) hη hη_int hη'_int)
          (by positivity)
    _ = Cg * (B + 2) ^ (d - 1) * ((N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u|) *
          (N : ℝ) ^ (d - 1) := by ring

private lemma abel_summation_exp (z : ℂ) (M : ℕ) :
    ∀ (k : ℕ) (a : ℕ → ℝ), (∀ m < k, a m = 0) → (∀ m ≥ M, a m = 0) →
      (1 - z) ^ k * ∑ m ∈ range M, (a m : ℂ) * z ^ m =
        z ^ k * ∑ m ∈ range M, (((fwdDiff (1 : ℕ))^[k] a m : ℝ) : ℂ) * z ^ m
  | 0, a, _, _ => by simp
  | k + 1, a, ha0, haM => by
    let b : ℕ → ℝ := fwdDiff (1 : ℕ) a
    have hb0 : ∀ m < k, b m = 0 := fun m hm ↦ by
      dsimp only [b, fwdDiff]; rw [ha0 (m + 1) (by omega), ha0 m (by omega), sub_zero]
    have hbM : ∀ m ≥ M, b m = 0 := fun m hm ↦ by
      dsimp only [b, fwdDiff]; rw [haM (m + 1) (by omega), haM m hm, sub_zero]
    have hstep : (1 - z) * ∑ m ∈ range M, (a m : ℂ) * z ^ m =
        z * ∑ m ∈ range M, (b m : ℂ) * z ^ m := by
      have ha_zero : a 0 = 0 := ha0 0 (by omega)
      have ha_M : a M = 0 := haM M le_rfl
      have h1 : ∑ m ∈ range M, (a m : ℂ) * z ^ m =
          ∑ m ∈ range M, (a (m + 1) : ℂ) * z ^ (m + 1) := by
        have h := sum_range_succ' (fun m ↦ (a m : ℂ) * z ^ m) M
        rw [sum_range_succ, ha_M, ha_zero] at h
        simpa using h
      have hsum_diff : (1 - z) * ∑ m ∈ range M, (a m : ℂ) * z ^ m =
          (∑ m ∈ range M, (a (m + 1) : ℂ) * z ^ (m + 1)) -
            ∑ m ∈ range M, (a m : ℂ) * z ^ (m + 1) := by
        rw [sub_mul, one_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun m _ ↦ ?_
        rw [pow_succ]; ring
      rw [hsum_diff, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      dsimp only [b, fwdDiff]; push_cast; rw [pow_succ]; ring
    rw [pow_succ, mul_assoc, hstep, mul_left_comm, abel_summation_exp z M k b hb0 hbM,
      ← mul_assoc, ← pow_succ']
    simp only [Function.iterate_succ_apply, b]

private lemma norm_one_sub_exp_mul_I_ge {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (2 / Real.pi) * θ ≤ ‖1 - Complex.exp (Complex.I * θ)‖ := by
  have hsq : ‖1 - Complex.exp (Complex.I * θ)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hexp : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hexp,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    have hcos := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    linarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_nn : 0 ≤ 2 * Real.sin (θ / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos]))
  have hnorm : ‖1 - Complex.exp (Complex.I * θ)‖ = 2 * Real.sin (θ / 2) := by
    nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * θ))]
  rw [hnorm]
  have hjor := Real.mul_le_sin (by linarith [hθ.1]) (by linarith [hθ.2] : θ / 2 ≤ Real.pi / 2)
  linarith

/-- **$W^{K,1}$ localized zonal kernel bound in dimension `d = 1` ($\mathbb{S}^1 \subset
\mathbb{R}^2$)**: for `0 < δ < B` and `1 ≤ K`, uniformly over all `N ≥ 1`, all `η ∈ C^K(ℝ)`
vanishing outside `(δ, B)`, and all `θ ∈ [0, π]`,
`|∑' m, η(m / N) sphereZonalPoly 1 m (cos θ)| ≤ C * (sup_{β ≤ K} ‖η^{(β)}‖_{L^1}) * N /
(1 + N θ)^K`. -/
theorem abs_tsum_sphereZonalPoly_one_le {δ B : ℝ} (hδ : 0 < δ) (hδB : δ < B)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ → ℝ, ContDiff ℝ K η →
      (∀ t ≤ δ, η t = 0) → (∀ t ≥ B, η t = 0) → ∀ θ ∈ Set.Icc 0 Real.pi,
      |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly 1 m (Real.cos θ)| ≤
        C * ((range (K + 1)).sup' nonempty_range_add_one
          fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) *
          (N : ℝ) / (1 + (N : ℝ) * θ) ^ K := by
  obtain ⟨C_triv, hCtriv_pos, hCtriv⟩ := abs_tsum_sphereZonalPoly_trivial_le (d := 1) le_rfl
    (hδ.trans hδB)
  let N₀ : ℕ := Nat.ceil ((K : ℝ) / δ) + 1
  let C_sm : ℝ := 2 * C_triv * (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ K
  let C_lg : ℝ := 2 * Real.pi ^ K
  have h1max : (0 : ℝ) < 1 + max 1 ((N₀ : ℝ) * Real.pi) :=
    by linarith [le_max_left (1 : ℝ) ((N₀ : ℝ) * Real.pi)]
  have hCsm_pos : 0 < C_sm :=
    mul_pos (mul_pos two_pos hCtriv_pos) (pow_pos h1max _)
  refine ⟨max C_sm C_lg, lt_of_lt_of_le hCsm_pos (le_max_left _ _), ?_⟩
  intro N hN η hη hη₀ hηB θ hθ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil (B * (N : ℝ)) + 1
  let a : ℕ → ℝ := fun m ↦ η ((m : ℝ) / (N : ℝ))
  have ha_ge : ∀ m ≥ M, a m = 0 := fun m hm ↦ hηB _ <| (le_div_iff₀ hNpos).mpr <|
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (B * (N : ℝ)) ≤ m))
  let W : ℝ := (range (K + 1)).sup' nonempty_range_add_one
    fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|
  have hW_nn : 0 ≤ W := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (Nat.zero_lt_succ K)))
  have hW_bd : ∀ β ≤ K, ∫ u : ℝ, |iteratedDeriv β η u| ≤ W := fun β hβ ↦
    le_sup' (fun β ↦ ∫ u : ℝ, |iteratedDeriv β η u|) (mem_range.mpr (by omega))
  rw [le_div_iff₀ (pow_pos (by linarith [mul_nonneg hNpos.le hθ.1]) K)]
  by_cases hcase : N < N₀ ∨ (N : ℝ) * θ ≤ 1
  · have hNθ : (N : ℝ) * θ ≤ max 1 ((N₀ : ℝ) * Real.pi) := hcase.elim
      (fun hlt ↦ (mul_le_mul (by exact_mod_cast hlt.le) hθ.2 hθ.1 (by positivity)).trans
        (le_max_right _ _))
      (fun hle ↦ hle.trans (le_max_left _ _))
    have hη_int : Integrable η := by
      simpa using integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB (Nat.zero_le K)
    have hη'_int : Integrable (deriv η) := by
      simpa [iteratedDeriv_one] using integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB hK
    have htr := hCtriv N hN η (hη.of_le (by norm_cast)) hη_int hη'_int hηB θ
    simp only [Nat.sub_self, pow_zero, mul_one] at htr
    have hi0 : ∫ t : ℝ, |η t| ≤ W := by simpa [iteratedDeriv_zero] using hW_bd 0 (Nat.zero_le K)
    have hi1 : ∫ t : ℝ, |deriv η t| ≤ W := by simpa [iteratedDeriv_one] using hW_bd 1 hK
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hS : |∑' m : ℕ, η ((m : ℝ) / (N : ℝ)) * sphereZonalPoly 1 m (Real.cos θ)| ≤
        2 * C_triv * W * (N : ℝ) := by
      have hlin : (N : ℝ) * (∫ u : ℝ, |η u|) + ∫ u : ℝ, |deriv η u| ≤ 2 * W * (N : ℝ) := by
        nlinarith
      exact htr.trans ((mul_le_mul_of_nonneg_left hlin hCtriv_pos.le).trans_eq (by ring))
    have hpow_max : (1 + (N : ℝ) * θ) ^ K ≤ (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ K :=
      pow_le_pow_left₀ (by linarith [mul_nonneg hNpos.le hθ.1]) (add_le_add le_rfl hNθ) K
    exact (mul_le_mul hS hpow_max (pow_nonneg (by linarith [mul_nonneg hNpos.le hθ.1]) K)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCtriv_pos.le) hW_nn) hNpos.le)).trans <|
      (show 2 * C_triv * W * (N : ℝ) * (1 + max 1 ((N₀ : ℝ) * Real.pi)) ^ K =
          C_sm * W * (N : ℝ) by dsimp only [C_sm]; ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn)
          hNpos.le)
  · push Not at hcase; obtain ⟨hN_big, hNθ⟩ := hcase
    rw [tsum_eq_sum (s := range M) fun m hm ↦ by
      rw [show η ((m : ℝ) / (N : ℝ)) = a m from rfl,
        ha_ge m (by rw [mem_range, not_lt] at hm; omega), zero_mul]]
    have hθ_pos : 0 < θ := by nlinarith
    have hKδ : (K : ℝ) / δ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((K : ℝ) / δ) ≤ N))
    have ha0 : ∀ m < K, a m = 0 := fun m hm ↦ hη₀ _ <| (div_le_iff₀ hNpos).mpr <| by
      have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm.le
      rw [mul_comm]; exact hmK.trans ((div_le_iff₀ hδ).mp hKδ)
    let z : ℂ := Complex.exp (Complex.I * θ)
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hsum_re : ∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ) =
        2 * (∑ m ∈ range M, (a m : ℂ) * z ^ m).re := by
      rw [Complex.re_sum, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [ha0 0 hK]
      · rw [sphereZonalPoly_one, ite_eq_right hm0, Chebyshev.T_real_cos]
        simp only [z, ← Complex.exp_nat_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hre : (Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ)))).re =
            Real.cos ((m : ℝ) * θ) := by
          rw [show (m : ℂ) * (Complex.I * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
            Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
            Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        rw [hre]; push_cast; ring
    have habel := congrArg norm (abel_summation_exp z M K a ha0 ha_ge)
    rw [norm_mul, norm_pow, norm_mul, norm_pow, hz_norm, one_pow, one_mul] at habel
    have hsum_norm : ‖∑ m ∈ range M, (((fwdDiff (1 : ℕ))^[K] a m : ℝ) : ℂ) * z ^ m‖ ≤
        ∑ m ∈ range M, |(fwdDiff (1 : ℕ))^[K] a m| := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hηK_int : Integrable (iteratedDeriv K η) :=
      integrable_iteratedDeriv_of_eq_zero_outside hη hη₀ hηB le_rfl
    have hfd_bd := sum_abs_fwdDiff_one_comp_div_le hK hN M hη hηK_int
    have hdiff_lb : (2 / Real.pi) * θ ≤ ‖1 - z‖ := norm_one_sub_exp_mul_I_ge hθ
    have hpow_lb : (2 / Real.pi) ^ K * θ ^ K ≤ ‖1 - z‖ ^ K := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hdiff_lb K
    have hS_bd : ‖1 - z‖ ^ K * |∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ)| ≤
        2 * (N : ℝ) ^ (-((K - 1 : ℕ) : ℝ)) * W := by
      have hre_le : |∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ)| ≤
          2 * ‖∑ m ∈ range M, (a m : ℂ) * z ^ m‖ := by
        rw [hsum_re, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le
      calc ‖1 - z‖ ^ K * |∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ)|
          ≤ 2 * (‖1 - z‖ ^ K * ‖∑ m ∈ range M, (a m : ℂ) * z ^ m‖) := by
            nlinarith [pow_nonneg (norm_nonneg (1 - z)) K]
        _ ≤ 2 * ∑ m ∈ range M, |(fwdDiff (1 : ℕ))^[K] a m| := by
            gcongr; exact habel.le.trans hsum_norm
        _ ≤ 2 * ((N : ℝ) ^ (-((K - 1 : ℕ) : ℝ)) * ∫ t : ℝ, |iteratedDeriv K η t|) := by
            gcongr
        _ ≤ 2 * (N : ℝ) ^ (-((K - 1 : ℕ) : ℝ)) * W := by
            nlinarith [hW_bd K le_rfl, Real.rpow_nonneg hNpos.le (-((K - 1 : ℕ) : ℝ))]
    have hpow_1Nθ : (1 + (N : ℝ) * θ) ^ K ≤ (Real.pi ^ K * (N : ℝ) ^ K) * ‖1 - z‖ ^ K := by
      have h1 : (1 + (N : ℝ) * θ) ^ K ≤ (2 : ℝ) ^ K * ((N : ℝ) * θ) ^ K := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) K
      have hmul := mul_le_mul_of_nonneg_left hpow_lb
        (by positivity : (0 : ℝ) ≤ Real.pi ^ K * (N : ℝ) ^ K)
      have hpi : Real.pi ^ K * (2 / Real.pi) ^ K = (2 : ℝ) ^ K := by
        rw [← mul_pow, mul_div_cancel₀ _ Real.pi_pos.ne']
      rw [mul_pow] at h1
      calc (1 + (N : ℝ) * θ) ^ K ≤ (2 : ℝ) ^ K * ((N : ℝ) ^ K * θ ^ K) := h1
        _ = Real.pi ^ K * (N : ℝ) ^ K * ((2 / Real.pi) ^ K * θ ^ K) := by
            rw [← hpi]; ring
        _ ≤ Real.pi ^ K * (N : ℝ) ^ K * ‖1 - z‖ ^ K := hmul
    have hNcancel : (N : ℝ) ^ K * (N : ℝ) ^ (-((K - 1 : ℕ) : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) K, ← Real.rpow_add hNpos]
      have hexp : (K : ℝ) + -((K - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hK]; push_cast; ring
      rw [hexp, Real.rpow_one]
    calc |∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ)| * (1 + (N : ℝ) * θ) ^ K
        ≤ |∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ)| *
            ((Real.pi ^ K * (N : ℝ) ^ K) * ‖1 - z‖ ^ K) :=
          mul_le_mul_of_nonneg_left hpow_1Nθ (abs_nonneg _)
      _ = (Real.pi ^ K * (N : ℝ) ^ K) *
            (‖1 - z‖ ^ K * |∑ m ∈ range M, a m * sphereZonalPoly 1 m (Real.cos θ)|) := by ring
      _ ≤ (Real.pi ^ K * (N : ℝ) ^ K) * (2 * (N : ℝ) ^ (-((K - 1 : ℕ) : ℝ)) * W) :=
          mul_le_mul_of_nonneg_left hS_bd (by positivity)
      _ = C_lg * W * ((N : ℝ) ^ K * (N : ℝ) ^ (-((K - 1 : ℕ) : ℝ))) := by
          dsimp only [C_lg]; ring
      _ = C_lg * W * (N : ℝ) := by rw [hNcancel]
      _ ≤ max C_sm C_lg * W * (N : ℝ) := by
          gcongr; exact le_max_right _ _

end CircleKernelLocalization

end Polynomial
