module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Weber and Biharmonic Mean-Value Identities in the Plane

Under standard Lean axioms, power-series coefficients and circle/disk mean-value identities for
planar Helmholtz and
biharmonic functions on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Elasticity.weberCircleCoeff`, `Elasticity.weberDiskCoeff`,
  `Elasticity.summable_weberCircleCoeff`, `Elasticity.summable_weberDiskCoeff`,
  `Elasticity.contDiff_weberCircleCoeff`, `Elasticity.weberCircleCoeff_pos`,
  `Elasticity.deriv_mul_deriv_weberCircleCoeff`, `Elasticity.integral_mul_weberCircleCoeff`,
  `Elasticity.weberDiskCoeff_sub_quad_bound`, `Elasticity.exists_radius_weberDiskCoeff_det_ne_zero`
- `Elasticity.circleAvg`, `Elasticity.circleAvg_zero`,
  `Elasticity.setAverage_ball_eq_integral_circleAvg`,
  `Elasticity.circleAvg_eq_weberCircleCoeff_smul`,
  `Elasticity.setAverage_ball_eq_weberDiskCoeff_smul`,
  `Elasticity.circleAvg_biharmonic`, `Elasticity.setAverage_ball_biharmonic`
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev S₁ := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ### Weber Series Coefficients, Error Bounds, and Determinant Non-Vanishing -/
section WeberCoeff

/-- Circle-average Weber coefficient `J₀(√c · r) = ∑' m, (-c)^m r^(2m) / (4^m (m!)²)`. -/
noncomputable def weberCircleCoeff (c r : ℝ) : ℝ :=
  ∑' m : ℕ, (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))

/-- Definitional unfolding of `weberCircleCoeff`. -/
lemma weberCircleCoeff_def (c r : ℝ) : weberCircleCoeff c r =
    ∑' m : ℕ, (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2)) := rfl

/-- Disk-average Weber coefficient `∑' m, (-c)^m r^(2m) / (4^m m! (m+1)!)`. -/
noncomputable def weberDiskCoeff (c r : ℝ) : ℝ :=
  ∑' m : ℕ, (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))

/-- Definitional unfolding of `weberDiskCoeff`. -/
lemma weberDiskCoeff_def (c r : ℝ) : weberDiskCoeff c r = ∑' m : ℕ,
    (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := rfl

private lemma factorial_succ_cast (m : ℕ) :
    ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma abs_tsum_le_four_thirds {f : ℕ → ℝ} {C : ℝ} (hf : Summable f)
    (hle : ∀ k, ‖f k‖ ≤ C * (1 / 4 : ℝ) ^ k) : |∑' k : ℕ, f k| ≤ C * (4 / 3 : ℝ) := by
  have hg := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left C
  calc |∑' k, f k| = ‖∑' k, f k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' k, C * (1 / 4 : ℝ) ^ k := Summable.tsum_le_tsum hle hf.norm hg
    _ = C * (4 / 3 : ℝ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private lemma weberCircle_coeff_abs (c : ℝ) (m : ℕ) :
    |(-c) ^ m / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))| ≤ (|c| / 4) ^ m / (m.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [abs_div, abs_pow, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2)),
    div_pow, div_div, mul_comm ((4 : ℝ) ^ m), pow_two]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) m,
    le_mul_of_one_le_right (by positivity : 0 ≤ (m.factorial : ℝ)) h1]

private lemma summable_powerSeries {a : ℕ → ℝ} {C M : ℝ}
    (ha : ∀ m, |a m| ≤ C * M ^ m / (m.factorial : ℝ)) (t : ℝ) :
    Summable (fun m : ℕ ↦ a m * t ^ m) := by
  refine .of_norm_bounded ((Real.summable_pow_div_factorial (M * |t|)).mul_left C) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_right (ha m) (by positivity)).trans_eq (by rw [mul_pow]; ring)

private lemma hasDerivAt_powerSeries_sq {a : ℕ → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : ∀ m, |a m| ≤ C * M ^ m / (m.factorial : ℝ)) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑' m : ℕ, a m * (x ^ 2) ^ m)
      ((∑' m : ℕ, ((m : ℝ) + 1) * a (m + 1) * (s ^ 2) ^ m) * (2 * s)) s := by
  set t : ℝ := s ^ 2; set R : ℝ := |t| + 1 with hR_def
  set g' : ℕ → ℝ → ℝ := fun m x ↦ if m = 0 then 0 else (m : ℝ) * a m * x ^ (m - 1)
  set u : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else (C * M) * ((M * R) ^ (m - 1) / ((m - 1).factorial : ℝ))
  have hu : Summable u := (summable_nat_add_iff 1).mp <|
    ((Real.summable_pow_div_factorial (M * R)).mul_left (C * M)).congr fun _ ↦ by simp [u]
  have hbound : ∀ m x, |x| ≤ R → ‖g' m x‖ ≤ u m := fun m x hxR ↦ by
    cases m with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs,
        abs_mul, abs_pow]
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc |(↑(k + 1) : ℝ)| * |a (k + 1)| * |x| ^ k
          ≤ ((k : ℝ) + 1) * (C * M ^ (k + 1) / ((k + 1).factorial : ℝ)) * R ^ k := by
            rw [show |(↑(k + 1) : ℝ)| = (k : ℝ) + 1 by push_cast; exact abs_of_nonneg hk0.le]
            gcongr; exact ha (k + 1)
        _ = C * M * ((M * R) ^ k / (k.factorial : ℝ)) := by
            rw [factorial_succ_cast, pow_succ, mul_pow]; field_simp [hk0.ne']
  have hd : HasDerivAt (fun x ↦ ∑' m : ℕ, a m * x ^ m) (∑' m : ℕ, g' m t) t := by
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      (fun m x _ ↦ ?_) (fun m x hx ↦ hbound m x (by simpa [Real.dist_eq] using (mem_ball.mp hx).le))
      (mem_ball_self (by positivity)) (summable_powerSeries ha 0) (by simp [R])
    cases m with
    | zero => simpa [g'] using hasDerivAt_const x (a 0)
    | succ k =>
      simpa [g', mul_left_comm, mul_assoc] using (hasDerivAt_pow (k + 1) x).const_mul (a (k + 1))
  have hd' : HasDerivAt (fun x ↦ ∑' m : ℕ, a m * x ^ m)
      (∑' m : ℕ, ((m : ℝ) + 1) * a (m + 1) * t ^ m) t := by
    convert hd using 1
    rw [(hu.of_norm_bounded fun m ↦ hbound m t (by linarith [hR_def])).tsum_eq_zero_add]; simp [g']
  simpa [Function.comp_def, pow_one] using
    HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) s hd' (hasDerivAt_pow 2 s)

/-- Absolute summability of the power series defining `weberCircleCoeff c r`. -/
theorem summable_weberCircleCoeff (c r : ℝ) :
    Summable (fun m : ℕ ↦ (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))) :=
  (summable_powerSeries (C := 1) (M := |c| / 4)
    (fun m ↦ by simpa using weberCircle_coeff_abs c m) (r ^ 2)).congr fun m ↦ by
      rw [div_mul_eq_mul_div, ← pow_mul]

/-- Absolute summability of the power series defining `weberDiskCoeff c r`. -/
theorem summable_weberDiskCoeff (c r : ℝ) : Summable (fun m : ℕ ↦
    (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) := by
  refine (summable_weberCircleCoeff c r).norm.of_norm_bounded fun m ↦ ?_
  have hle : (m.factorial : ℝ) ^ 2 ≤ (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ m)) (by positivity)
  rw [Real.norm_eq_abs, abs_div, mul_assoc,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ m * (_ * _)), Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hle (by positivity))

/-- At radius `r = 0`, `weberCircleCoeff c 0 = 1`. -/
@[simp, grind =] theorem weberCircleCoeff_zero_radius (c : ℝ) : weberCircleCoeff c 0 = 1 := by
  rw [weberCircleCoeff_def, tsum_eq_single 0]; · simp
  · intro m hm; simp [zero_pow (by omega : 2 * m ≠ 0)]

/-- At radius `r = 0`, `weberDiskCoeff c 0 = 1`. -/
@[simp, grind =] theorem weberDiskCoeff_zero_radius (c : ℝ) : weberDiskCoeff c 0 = 1 := by
  rw [weberDiskCoeff_def, tsum_eq_single 0]; · simp
  · intro m hm; simp [zero_pow (by omega : 2 * m ≠ 0)]

/-- At parameter `c = 0`, `weberCircleCoeff 0 r = 1`. -/
@[simp, grind =] theorem weberCircleCoeff_zero_param (r : ℝ) : weberCircleCoeff 0 r = 1 := by
  rw [weberCircleCoeff_def, tsum_eq_single 0]; · simp
  · intro m hm; simp [zero_pow hm]

/-- At parameter `c = 0`, `weberDiskCoeff 0 r = 1`. -/
@[simp, grind =] theorem weberDiskCoeff_zero_param (r : ℝ) : weberDiskCoeff 0 r = 1 := by
  rw [weberDiskCoeff_def, tsum_eq_single 0]; · simp
  · intro m hm; simp [zero_pow hm]

/-- `r ↦ weberCircleCoeff c r` is smooth (`ContDiff ℝ ∞`) on `ℝ`. -/
theorem contDiff_weberCircleCoeff (c : ℝ) : ContDiff ℝ ∞ (weberCircleCoeff c) := by
  set a : ℕ → ℝ := fun m ↦ (-c) ^ m / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))
  set p := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : p.radius = ⊤ := FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun R ↦
    .of_norm_bounded (Real.summable_pow_div_factorial ((|c| / 4) * (R : ℝ))) fun m ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_right (by simp [p, Real.norm_eq_abs] : ‖p m‖ ≤ |a m|)
        (by positivity)).trans ((mul_le_mul_of_nonneg_right (weberCircle_coeff_abs c m)
          (by positivity)).trans_eq (by ring))
  have hpow : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    simpa [hrad] using p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [show weberCircleCoeff c = fun r ↦ p.sum (r ^ 2) from funext fun r ↦ by
    rw [weberCircleCoeff_def, FormalMultilinearSeries.sum]
    exact tsum_congr fun m ↦ by
      simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, a,
        div_mul_eq_mul_div, pow_mul]]
  exact (AnalyticOnNhd.contDiff fun _ _ ↦ hpow.analyticAt_of_mem (by simp)).comp
    (contDiff_id.pow 2)

/-- Quantitative deviation bound `|weberCircleCoeff c s - 1| ≤ 1 / 3` whenever `|c| * s ^ 2 ≤ 1`. -/
theorem abs_weberCircleCoeff_sub_one_le {c s : ℝ} (hcs : |c| * s ^ 2 ≤ 1) :
    |weberCircleCoeff c s - 1| ≤ 1 / 3 := by
  set f : ℕ → ℝ := fun m ↦ (-c) ^ m * s ^ (2 * m) / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))
  have hs := summable_weberCircleCoeff c s
  rw [show weberCircleCoeff c s - 1 = ∑' k : ℕ, f (k + 1) by
    have h0 := hs.tsum_eq_zero_add; have hf0 : f 0 = 1 := by simp [f]
    linarith [show weberCircleCoeff c s = ∑' m, f m from rfl]]
  refine (abs_tsum_le_four_thirds (C := 1 / 4)
    (hs.comp_injective Nat.succ_injective) fun k ↦ ?_).trans_eq (by norm_num)
  rw [Real.norm_eq_abs]
  simp only [Function.comp_apply, abs_div, abs_mul, abs_pow, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2))]
  have hnum : |c| ^ (k + 1) * |s| ^ (2 * (k + 1)) ≤ 1 := by
    rw [pow_mul, sq_abs, ← mul_pow]; exact pow_le_one₀ (by positivity) hcs
  exact (div_le_div₀ zero_le_one hnum (by positivity) (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (k + 1))))).trans_eq <| by
      rw [pow_succ', one_div, one_div, inv_pow, mul_inv]

/-- Strict positivity `0 < weberCircleCoeff c s` whenever `|c| * s ^ 2 ≤ 1`. -/
theorem weberCircleCoeff_pos {c s : ℝ} (hcs : |c| * s ^ 2 ≤ 1) : 0 < weberCircleCoeff c s := by
  linarith [(abs_le.mp (abs_weberCircleCoeff_sub_one_le hcs)).1]

private lemma hasDerivAt_weberCircleCoeff (c s : ℝ) :
    HasDerivAt (weberCircleCoeff c) (-(c / 2) * s * weberDiskCoeff c s) s := by
  set aJ : ℕ → ℝ := fun m ↦ (-c) ^ m / ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2))
  set aD : ℕ → ℝ := fun m ↦ (-c) ^ m / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  have hc := hasDerivAt_powerSeries_sq zero_le_one (by positivity : (0 : ℝ) ≤ |c| / 4)
    (fun m ↦ by simpa [aJ] using weberCircle_coeff_abs c m) s
  rw [show (fun x : ℝ ↦ ∑' m : ℕ, aJ m * (x ^ 2) ^ m) = weberCircleCoeff c from funext fun x ↦ by
      rw [weberCircleCoeff_def]; exact tsum_congr fun m ↦ by simp [aJ, div_mul_eq_mul_div, pow_mul],
    show (∑' m : ℕ, ((m : ℝ) + 1) * aJ (m + 1) * (s ^ 2) ^ m) * (2 * s) =
      -(c / 2) * s * weberDiskCoeff c s from by
      have hterm : ∀ m : ℕ, ((m : ℝ) + 1) * aJ (m + 1) * (s ^ 2) ^ m =
          (-c / 4) * (aD m * (s ^ 2) ^ m) := fun m ↦ by
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
        simp only [aJ, aD, pow_succ, factorial_succ_cast]; field_simp
      simp_rw [hterm, tsum_mul_left]
      rw [show (∑' m : ℕ, aD m * (s ^ 2) ^ m) = weberDiskCoeff c s from by
        rw [weberDiskCoeff_def]; exact tsum_congr fun m ↦ by simp [aD, div_mul_eq_mul_div, pow_mul]]
      ring] at hc
  exact hc

private lemma hasDerivAt_sq_mul_weberDiskCoeff (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * weberDiskCoeff c x) (2 * s * weberCircleCoeff c s) s := by
  set aD : ℕ → ℝ := fun m ↦ (-c) ^ m / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  set b : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | k + 1 => aD k
  set M : ℝ := |c| / 4 + 1 with hM_def
  have hb : ∀ m, |b m| ≤ 1 * M ^ m / (m.factorial : ℝ) := fun m ↦ by
    cases m with
    | zero => simp [b]
    | succ k =>
      simp only [b, aD, one_mul, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity :
        (0 : ℝ) < (4 : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))]
      have hpow : (|c| / 4) ^ k ≤ M ^ (k + 1) :=
        (pow_le_pow_left₀ (by positivity) (by rw [hM_def]; linarith) k).trans
          (pow_le_pow_right₀ (by rw [hM_def]; linarith [show 0 ≤ |c| / 4 by positivity])
            (Nat.le_succ k))
      calc |c| ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))
          = (|c| / 4) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
            rw [div_pow, div_div]; ring
        _ ≤ (|c| / 4) ^ k / ((k + 1).factorial : ℝ) := div_le_div_of_nonneg_left (by positivity)
            (by positivity) (le_mul_of_one_le_left (by positivity)
              (by exact_mod_cast Nat.factorial_pos k))
        _ ≤ M ^ (k + 1) / ((k + 1).factorial : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
  have hc := hasDerivAt_powerSeries_sq zero_le_one (by positivity : (0 : ℝ) ≤ M) hb s
  rw [show (fun x : ℝ ↦ ∑' m : ℕ, b m * (x ^ 2) ^ m) = fun x ↦ x ^ 2 * weberDiskCoeff c x from
      funext fun x ↦ by
        rw [(summable_powerSeries hb (x ^ 2)).tsum_eq_zero_add]; simp only [b, zero_mul, zero_add]
        simp_rw [show ∀ m : ℕ, aD m * (x ^ 2) ^ (m + 1) = x ^ 2 * (aD m * (x ^ 2) ^ m) from
          fun m ↦ by rw [pow_succ]; ring, tsum_mul_left]
        congr 1; rw [weberDiskCoeff_def]
        exact tsum_congr fun m ↦ by simp [aD, div_mul_eq_mul_div, pow_mul],
    show (∑' m : ℕ, ((m : ℝ) + 1) * b (m + 1) * (s ^ 2) ^ m) * (2 * s) =
      2 * s * weberCircleCoeff c s from by
      rw [show (∑' m : ℕ, ((m : ℝ) + 1) * b (m + 1) * (s ^ 2) ^ m) = weberCircleCoeff c s from by
        rw [weberCircleCoeff_def]; refine tsum_congr fun m ↦ ?_
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
        simp only [b, aD, factorial_succ_cast, pow_mul]; field_simp]; ring] at hc
  exact hc

/-- Bessel-type ODE: `(t * J'(t))' = -c * t * J(t)` for `J = weberCircleCoeff c`. -/
theorem deriv_mul_deriv_weberCircleCoeff (c s : ℝ) :
    deriv (fun t ↦ t * deriv (weberCircleCoeff c) t) s = -c * s * weberCircleCoeff c s := by
  rw [show (fun t : ℝ ↦ t * deriv (weberCircleCoeff c) t) =
      fun t ↦ -(c / 2) * (t ^ 2 * weberDiskCoeff c t) from funext fun t ↦ by
        rw [(hasDerivAt_weberCircleCoeff c t).deriv]; ring,
    ((hasDerivAt_sq_mul_weberDiskCoeff c s).const_mul (-(c / 2))).deriv]; ring

/-- FTC integral identity relating `weberCircleCoeff` and `weberDiskCoeff`. -/
theorem integral_mul_weberCircleCoeff (c r : ℝ) :
    ∫ s in (0 : ℝ)..r, s * weberCircleCoeff c s = (r ^ 2 / 2) * weberDiskCoeff c r := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (x ^ 2 / 2) * weberDiskCoeff c x) (s * weberCircleCoeff c s) s :=
    fun s _ ↦ by
      convert (hasDerivAt_sq_mul_weberDiskCoeff c s).const_mul (1 / 2 : ℝ) using 1
      · funext x; ring
      · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul (contDiff_weberCircleCoeff c).continuous).intervalIntegrable 0 r)]; simp

/-- Quantitative quadratic remainder bound for `weberDiskCoeff` when `|c| * r ^ 2 ≤ 1`. -/
theorem weberDiskCoeff_sub_quad_bound {c r : ℝ} (hcr : |c| * r ^ 2 ≤ 1) :
    |weberDiskCoeff c r - (1 - c * r ^ 2 / 8)| ≤ (|c| * r ^ 2) ^ 2 / 144 := by
  set d : ℕ → ℝ := fun m ↦
    (-c) ^ m * r ^ (2 * m) / ((4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  have hs := summable_weberDiskCoeff c r
  rw [show weberDiskCoeff c r - (1 - c * r ^ 2 / 8) = ∑' k : ℕ, d (k + 2) by
    have h0 : ∑' m : ℕ, d m = d 0 + ∑' k : ℕ, d (k + 1) := hs.tsum_eq_zero_add
    have h1 : ∑' k : ℕ, d (k + 1) = d 1 + ∑' k : ℕ, d (k + 2) :=
      (hs.comp_injective Nat.succ_injective).tsum_eq_zero_add
    have hd0 : d 0 = 1 := by simp [d]
    have hd1 : d 1 = -(c * r ^ 2 / 8) := by simp [d]; ring
    change (∑' m, d m) - (1 - c * r ^ 2 / 8) = ∑' k, d (k + 2); rw [h0, hd0, h1, hd1]; ring]
  refine (abs_tsum_le_four_thirds (C := (|c| * r ^ 2) ^ 2 / 192)
    (hs.comp_injective fun _ _ h ↦ by omega) fun k ↦ ?_).trans_eq (by ring)
  rw [Real.norm_eq_abs]
  simp only [Function.comp_apply, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (by positivity :
    (0 : ℝ) < (4 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * ((k + 3).factorial : ℝ))]
  have hnum : |c| ^ (k + 2) * |r| ^ (2 * (k + 2)) ≤ (|c| * r ^ 2) ^ 2 := by
    rw [pow_mul, sq_abs, ← mul_pow, pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hcr) (by positivity)).trans_eq
      (one_mul _)
  have hf2 : (2 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : 2 ≤ k + 2)
  have hf3 : (6 : ℝ) ≤ ((k + 3).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : 3 ≤ k + 3)
  have hden : 192 * (4 : ℝ) ^ k ≤
      (4 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * ((k + 3).factorial : ℝ) := by
    rw [pow_add, show (4 : ℝ) ^ 2 = 16 by norm_num]
    have : (12 : ℝ) ≤ ((k + 2).factorial : ℝ) * ((k + 3).factorial : ℝ) := by nlinarith
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq <| by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]

/-- Non-vanishing of the two-radius Weber determinant for distinct `c₁ ≠ c₂` at small `r > 0`. -/
theorem exists_radius_weberDiskCoeff_det_ne_zero {c₁ c₂ R₀ : ℝ} (hc : c₁ ≠ c₂) (hR₀ : 0 < R₀) :
    ∃ r > 0, 2 * r ≤ R₀ ∧ |c₁| * (2 * r) ^ 2 ≤ 1 ∧ |c₂| * (2 * r) ^ 2 ≤ 1 ∧
      weberDiskCoeff c₁ r * weberDiskCoeff c₂ (2 * r) -
        weberDiskCoeff c₂ r * weberDiskCoeff c₁ (2 * r) ≠ 0 := by
  set M : ℝ := max |c₁| |c₂| + 1 with hM_def
  have hM1 : 1 ≤ M := by rw [hM_def]; linarith [le_max_left |c₁| |c₂|, abs_nonneg c₁]
  have hdiff : 0 < |c₁ - c₂| := abs_pos.mpr (sub_ne_zero.mpr hc)
  set r : ℝ := min (R₀ / 2) (min (1 / (2 * M)) (|c₁ - c₂| / (4 * M ^ 2)))
  have hr_pos : 0 < r := lt_min (half_pos hR₀) (lt_min (by positivity) (by positivity))
  have hrR : r ≤ R₀ / 2 := min_le_left _ _
  have hrM : r ≤ 1 / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have h2Mr : 2 * M * r ≤ 1 := by linarith only [(le_div_iff₀ (by positivity : 0 < 2 * M)).mp hrM]
  have hr1 : r ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [hM1] : (2 : ℝ) ≤ 2 * M) hr_pos.le,
      h2Mr]
  have hMr2 : 4 * M * r ^ 2 ≤ 1 := calc 4 * M * r ^ 2 = M * (4 * r ^ 2) := by ring
    _ ≤ M ^ 2 * (4 * r ^ 2) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero) (by positivity)
    _ ≤ 1 := (by ring : M ^ 2 * (4 * r ^ 2) = (2 * M * r) ^ 2).symm ▸
        (pow_le_pow_left₀ (by positivity) h2Mr 2).trans_eq (one_pow 2)
  have hMr4 : M ^ 2 * r ^ 4 ≤ 1 := (by ring : M ^ 2 * r ^ 4 = (M * r ^ 2) ^ 2).symm ▸
    (pow_le_pow_left₀ (by positivity) (by linarith only [hMr2, show 0 ≤ M * r ^ 2 by positivity])
      2).trans_eq (one_pow 2)
  have happrox : ∀ {c : ℝ}, |c| ≤ M →
      |c| * (2 * r) ^ 2 ≤ 1 ∧ |weberDiskCoeff c r - (1 - c * r ^ 2 / 8)| ≤ M ^ 2 * r ^ 4 / 144 ∧
      |weberDiskCoeff c (2 * r) - (1 - c * (2 * r) ^ 2 / 8)| ≤ M ^ 2 * r ^ 4 / 9 ∧
      |1 - c * r ^ 2 / 8| ≤ 2 ∧ |weberDiskCoeff c (2 * r)| ≤ 3 := fun {c} hM ↦ by
    have h2 : |c| * (2 * r) ^ 2 ≤ 1 := by
      rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
      exact ((mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq (by ring)).trans hMr2
    have h1 : |c| * r ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by nlinarith only [hr_pos]) (abs_nonneg c)).trans h2
    have hsq : (|c| * r ^ 2) ^ 2 ≤ M ^ 2 * r ^ 4 :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hM (sq_nonneg r)) 2).trans_eq
        (by ring)
    have hE : |weberDiskCoeff c (2 * r) - (1 - c * (2 * r) ^ 2 / 8)| ≤ M ^ 2 * r ^ 4 / 9 :=
      (weberDiskCoeff_sub_quad_bound h2).trans <| by
        calc (|c| * (2 * r) ^ 2) ^ 2 / 144 = 16 * (|c| * r ^ 2) ^ 2 / 144 := by ring
          _ ≤ 16 * (M ^ 2 * r ^ 4) / 144 := by gcongr
          _ = M ^ 2 * r ^ 4 / 9 := by ring
    have hq : ∀ {s : ℝ}, |c| * s ^ 2 ≤ 1 → |1 - c * s ^ 2 / 8| ≤ 2 := fun {s} hs ↦ by
      have habs : |c * s ^ 2 / 8| ≤ 1 / 8 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith only [hs]
      exact (abs_sub _ _).trans (by norm_num; linarith only [habs])
    have hhb := abs_sub_abs_le_abs_sub (weberDiskCoeff c (2 * r)) (1 - c * (2 * r) ^ 2 / 8)
    exact ⟨h2, (weberDiskCoeff_sub_quad_bound h1).trans (by gcongr), hE, hq h1,
      by linarith only [hhb, hE, hq h2, hMr4]⟩
  obtain ⟨hc1_2, he1, hE1, hq1, hD1⟩ :=
    happrox (c := c₁) (by rw [hM_def]; linarith [le_max_left |c₁| |c₂|])
  obtain ⟨hc2_2, he2, hE2, hq2, hD2⟩ :=
    happrox (c := c₂) (by rw [hM_def]; linarith [le_max_right |c₁| |c₂|])
  refine ⟨r, hr_pos, by linarith only [hrR], hc1_2, hc2_2, ?_⟩
  set d₁ := weberDiskCoeff c₁ r; set d₂ := weberDiskCoeff c₂ r
  set D₁ := weberDiskCoeff c₁ (2 * r); set D₂ := weberDiskCoeff c₂ (2 * r)
  set q₁ := 1 - c₁ * r ^ 2 / 8; set q₂ := 1 - c₂ * r ^ 2 / 8
  set Q₁ := 1 - c₁ * (2 * r) ^ 2 / 8; set Q₂ := 1 - c₂ * (2 * r) ^ 2 / 8
  have herr : |(d₁ * D₂ - d₂ * D₁) - (q₁ * Q₂ - q₂ * Q₁)| ≤ M ^ 2 * r ^ 4 := by
    rw [show (d₁ * D₂ - d₂ * D₁) - (q₁ * Q₂ - q₂ * Q₁) =
        (d₁ - q₁) * D₂ + q₁ * (D₂ - Q₂) - (d₂ - q₂) * D₁ - q₂ * (D₁ - Q₁) by ring]
    calc _ ≤ |(d₁ - q₁) * D₂ + q₁ * (D₂ - Q₂) - (d₂ - q₂) * D₁| + |q₂ * (D₁ - Q₁)| := abs_sub _ _
      _ ≤ |(d₁ - q₁) * D₂ + q₁ * (D₂ - Q₂)| + |(d₂ - q₂) * D₁| + |q₂ * (D₁ - Q₁)| := by
          gcongr; exact abs_sub _ _
      _ ≤ |(d₁ - q₁) * D₂| + |q₁ * (D₂ - Q₂)| + |(d₂ - q₂) * D₁| + |q₂ * (D₁ - Q₁)| := by
          gcongr; exact abs_add_le _ _
      _ = |d₁ - q₁| * |D₂| + |q₁| * |D₂ - Q₂| + |d₂ - q₂| * |D₁| + |q₂| * |D₁ - Q₁| := by
          simp only [abs_mul]
      _ ≤ (M ^ 2 * r ^ 4 / 144) * 3 + 2 * (M ^ 2 * r ^ 4 / 9) +
            (M ^ 2 * r ^ 4 / 144) * 3 + 2 * (M ^ 2 * r ^ 4 / 9) := by gcongr
      _ ≤ M ^ 2 * r ^ 4 := by linarith only [show 0 ≤ M ^ 2 * r ^ 4 by positivity]
  have hsmall : M ^ 2 * r ^ 4 ≤ (1 / 4 : ℝ) * |c₁ - c₂| * r ^ 2 := by
    have hrD : r ≤ |c₁ - c₂| / (4 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : r ^ 2 * (4 * M ^ 2) ≤ |c₁ - c₂| :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [hr_pos, hr1]) (by positivity)).trans
        ((le_div_iff₀ (by positivity)).mp hrD)
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg r),
      show M ^ 2 * r ^ 4 = (1 / 4 : ℝ) * (r ^ 2 * (4 * M ^ 2) * r ^ 2) by ring]
  have hmain : |q₁ * Q₂ - q₂ * Q₁| = (3 / 8 : ℝ) * |c₁ - c₂| * r ^ 2 := by
    rw [show q₁ * Q₂ - q₂ * Q₁ = (3 / 8 : ℝ) * (c₁ - c₂) * r ^ 2 by
        simp only [q₁, q₂, Q₁, Q₂]; ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8), abs_of_nonneg (sq_nonneg r)]
  intro hzero; rw [hzero, zero_sub, abs_neg, hmain] at herr
  linarith only [herr, hsmall, mul_pos hdiff (pow_pos hr_pos 2)]

end WeberCoeff

/-! ### Weber and Biharmonic Mean-Value Identities -/
section WeberMeanValue

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Average of `f : ℝ² → F` over the circle of radius `s` centered at `x`. -/
noncomputable def circleAvg (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : F :=
  ⨍ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    f (x + s • (θ : EuclideanSpace ℝ (Fin 2))) ∂volume.toSphere

/-- Definitional unfolding of `circleAvg`. -/
lemma circleAvg_def (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    circleAvg f x s = ⨍ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f (x + s • (θ : EuclideanSpace ℝ (Fin 2))) ∂volume.toSphere := rfl

/-- At radius `0`, the circle average equals the center value `f x`. -/
@[simp, grind =] theorem circleAvg_zero [CompleteSpace F] (f : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) : circleAvg f x 0 = f x := by
  have : NeZero (volume : Measure E₂).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  rw [circleAvg_def]; simp only [zero_smul, add_zero]; exact average_const _ _

private lemma finrank_E₂ : Module.finrank ℝ E₂ = 2 := by simp [E₂]

private lemma volume_real_ball_E₂ (x : E₂) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E₂).real (ball x r) =
      (r ^ 2 / 2) * (volume : Measure E₂).toSphere.real univ := by
  rw [show (volume : Measure E₂).real (ball x r) = (volume : Measure E₂).real (ball (0 : E₂) r) by
      simp [measureReal_def, Measure.addHaar_ball_center],
    ← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E₂)) (R := r),
    finrank_E₂, show ∫ s in Ioo (0 : ℝ) r, s ^ (2 - 1) = r ^ 2 / 2 by
      rw [show (2 - 1 : ℕ) = 1 from rfl, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le]; simp]

/-- Express the disk average over `ball x r` in `ℝ²` as a radial integral of `circleAvg`. -/
theorem setAverage_ball_eq_integral_circleAvg {f : EuclideanSpace ℝ (Fin 2) → F}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (ball x r) volume) :
    ⨍ y in ball x r, f y ∂volume = (2 / r ^ 2) • ∫ s in (0 : ℝ)..r, s • circleAvg f x s := by
  have : NeZero (volume : Measure E₂).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  set S : ℝ := (volume : Measure E₂).toSphere.real univ with hS_def
  have hS : S ≠ 0 := measureReal_univ_ne_zero
  have hpre : (fun y : E₂ ↦ x + y) ⁻¹' ball x r = ball (0 : E₂) r := by ext y; simp [dist_eq_norm]
  have htr : ∫ y in ball x r, f y ∂volume = ∫ y in ball (0 : E₂) r, f (x + y) ∂volume := by
    simpa [hpre] using ((measurePreserving_add_left (volume : Measure E₂) x
      ).setIntegral_preimage_emb (measurableEmbedding_addLeft x) f (ball x r)).symm
  have hf0 : IntegrableOn (fun y : E₂ ↦ f (x + y)) (ball (0 : E₂) r) volume := by
    simpa only [hpre, Function.comp_def] using
      ((measurePreserving_add_left (volume : Measure E₂) x).integrableOn_comp_preimage
        (measurableEmbedding_addLeft x) (s := ball x r) (f := f)).mpr hf
  have hrad : ∫ y in ball (0 : E₂) r, f (x + y) ∂volume =
      S • ∫ s in (0 : ℝ)..r, s • circleAvg f x s := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf0, finrank_E₂]
    have hsm : ∀ s : ℝ, s ^ (2 - 1) • (∫ θ : S₁, f (x + s • (θ : E₂)) ∂volume.toSphere) =
        S • (s • circleAvg f x s) := fun s ↦ by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, circleAvg_def, average_eq, ← hS_def,
        smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hS, one_mul]
    simp_rw [hsm, integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le]
  rw [setAverage_eq, htr, hrad, volume_real_ball_E₂ x hr, ← hS_def, smul_smul]
  congr 1; field_simp [hr.ne', hS]

private lemma cont_shift_smul (x : E₂) (t : ℝ) : Continuous (fun θ : S₁ ↦ x + t • (θ : E₂)) :=
  continuous_const.add (continuous_const.smul (f := fun _ : S₁ ↦ t) continuous_subtype_val)

private lemma continuousOn_circleAvg {f : E₂ → F} {x : E₂} {r : ℝ}
    (hf : ContinuousOn f (closedBall x r)) : ContinuousOn (circleAvg f x) (Icc 0 r) := by
  have hg : ContinuousOn (fun y : E₂ ↦ f (x + y)) (closedBall (0 : E₂) r) :=
    hf.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  exact (continuousOn_const.smul (hg.integral_toSphere_smul (μ := (volume : Measure E₂)))).congr
    fun _ _ ↦ by rw [circleAvg_def, average_eq]; rfl

private lemma hasDerivAt_circleAvg {f : E₂ → F} {U : Set E₂} {x : E₂} {r : ℝ}
    (hsub : closedBall x r ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ g : ℝ → F, ContinuousOn g (Ico 0 r) ∧
      ∀ s ∈ Ico 0 r, HasDerivAt (circleAvg f x) (g s) s := by
  let invS : ℝ := ((volume : Measure E₂).toSphere.real univ)⁻¹
  let g : ℝ → F := fun s ↦ ⨍ θ : S₁, fderiv ℝ f (x + s • (θ : E₂)) (θ : E₂) ∂volume.toSphere
  have hf_b : ContDiffOn ℝ 2 f (ball x r) := hf.mono (ball_subset_closedBall.trans hsub)
  have hdf : ContinuousOn (fderiv ℝ f) (ball x r) :=
    hf_b.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hloc : ∀ s₀ ∈ Ico 0 r, ContinuousAt g s₀ ∧ HasDerivAt (circleAvg f x) (g s₀) s₀ := by
    intro s₀ hs₀; set r₁ : ℝ := (s₀ + r) / 2 with hr₁_def
    have hs₀_lt : s₀ < r₁ := by rw [hr₁_def]; linarith [hs₀.2]
    have hball_sub : closedBall x r₁ ⊆ ball x r :=
      closedBall_subset_ball (by rw [hr₁_def]; linarith [hs₀.2])
    obtain ⟨B, hB⟩ := (isCompact_closedBall x r₁).exists_bound_of_continuousOn (hdf.mono hball_sub)
    have hmem : ∀ {t : ℝ}, t ∈ Ioo (-r₁) r₁ → ∀ θ : S₁, x + t • (θ : E₂) ∈ closedBall x r₁ :=
      fun ht θ ↦ by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]; exact (abs_lt.mpr ht).le
    have hI : Ioo (-r₁) r₁ ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds ⟨by linarith [hs₀.1], hs₀_lt⟩
    have hF'_m : ∀ t ∈ Ioo (-r₁) r₁, AEStronglyMeasurable
        (fun θ : S₁ ↦ fderiv ℝ f (x + t • (θ : E₂)) (θ : E₂)) volume.toSphere := fun t ht ↦
      ((hdf.comp_continuous (cont_shift_smul x t) fun θ ↦ hball_sub (hmem ht θ)).clm_apply
        continuous_subtype_val).aestronglyMeasurable
    have hF'_bd : ∀ t ∈ Ioo (-r₁) r₁, ∀ θ : S₁, ‖fderiv ℝ f (x + t • (θ : E₂)) (θ : E₂)‖ ≤ B :=
      fun t ht θ ↦ (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [norm_eq_of_mem_sphere θ, mul_one]; exact hB _ (hmem ht θ)
    have hF_c : ∀ t ∈ Ioo (-r₁) r₁, Continuous (fun θ : S₁ ↦ f (x + t • (θ : E₂))) := fun t ht ↦
      hf_b.continuousOn.comp_continuous (cont_shift_smul x t) fun θ ↦ hball_sub (hmem ht θ)
    have hci : ContinuousOn (fun t ↦ ∫ θ : S₁, fderiv ℝ f (x + t • (θ : E₂)) (θ : E₂)
        ∂volume.toSphere) (Ioo (-r₁) r₁) :=
      continuousOn_of_dominated hF'_m (fun t ht ↦ ae_of_all _ (hF'_bd t ht)) (integrable_const B)
        (ae_of_all _ fun θ ↦ (hdf.comp (continuousOn_const.add (continuousOn_id.smul
          (continuousOn_const (c := (θ : E₂))))) fun t ht ↦ hball_sub (hmem ht θ)).clm_apply
            continuousOn_const)
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-r₁) r₁)
      (bound := fun _ ↦ B) hI
      (eventually_of_mem hI fun t ht ↦ (hF_c t ht).aestronglyMeasurable)
      ((hF_c s₀ ⟨by linarith [hs₀.1], hs₀_lt⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hF'_m s₀ ⟨by linarith [hs₀.1], hs₀_lt⟩) (ae_of_all _ fun θ t ht ↦ hF'_bd t ht θ)
      (integrable_const B) (ae_of_all _ fun θ t ht ↦
        ((hf_b.differentiableOn (by norm_num) _ (hball_sub (hmem ht θ))).differentiableAt
          (isOpen_ball.mem_nhds (hball_sub (hmem ht θ)))).hasFDerivAt.comp_hasDerivAt t <| by
          simpa using ((hasDerivAt_id t).smul_const (θ : E₂)).const_add x)).2
    exact ⟨by rw [show g = _ from funext fun _ ↦ average_eq _ _]
              exact (continuousOn_const.smul hci).continuousAt hI,
      by rw [show circleAvg f x = _ from funext fun _ ↦ average_eq _ _,
             show g = _ from funext fun _ ↦ average_eq _ _]
         exact hd_int.const_smul invS⟩
  exact ⟨g, fun s hs ↦ (hloc s hs).1.continuousWithinAt, fun s hs ↦ (hloc s hs).2⟩

private lemma hasCompactSupport_Ioo {G : Type*} [Zero G] {r : ℝ} {h : ℝ → G}
    (hs : tsupport h ⊆ Ioo 0 r) : HasCompactSupport h :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)

private lemma integrable_smul_Ioo {r : ℝ} {h : ℝ → ℝ} {g : ℝ → F} (hh : Continuous h)
    (hs : tsupport h ⊆ Ioo 0 r) (hg : ContinuousOn g (Ioo 0 r)) :
    Integrable (fun s : ℝ ↦ h s • g s) volume :=
  have hsub := (tsupport_smul_subset_left h g).trans hs
  ((hh.continuousOn.smul hg).continuous_of_tsupport_subset isOpen_Ioo
    hsub).integrable_of_hasCompactSupport (hasCompactSupport_Ioo hsub)

private lemma tsupport_dmd_subset {K η : ℝ → ℝ} :
    tsupport (deriv (fun t ↦ K t * deriv η t)) ⊆ tsupport η :=
  tsupport_deriv_subset.trans (tsupport_mul_subset_right.trans tsupport_deriv_subset)

private lemma intervalIntegral_eq_integral_of_tsupport {a b : ℝ} (hab : a ≤ b) {h : ℝ → F}
    (hs : tsupport h ⊆ Ioo a b) : ∫ s in a..b, h s = ∫ s : ℝ, h s := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hns ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hns (Ioo_subset_Ioc_self (hs hm))

private lemma integral_deriv_mul_deriv_smul_circleAvg {f : E₂ → F} {U : Set E₂}
    {x : E₂} {r : ℝ} (hsub : closedBall x r ⊆ U) (hr : 0 < r) (hf : ContDiffOn ℝ 2 f U)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo 0 r) :
    ∫ s : ℝ, deriv (fun t ↦ t * deriv ψ t) s • circleAvg f x s =
      ∫ s : ℝ, (s * ψ s) • circleAvg (Δ f) x s := by
  have : NeZero (volume : Measure E₂).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  set S : ℝ := (volume : Measure E₂).toSphere.real univ with hS_def
  have hS : S ≠ 0 := measureReal_univ_ne_zero
  set u : E₂ → F := fun y ↦ f (y + x); set Ωb : Opens E₂ := ⟨ball (0 : E₂) r, isOpen_ball⟩
  have hu : ContDiffOn ℝ 2 u (Ωb : Set E₂) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy ↦
      hsub (by simpa [mem_closedBall, dist_eq_norm, add_comm] using (mem_ball_zero_iff.mp hy).le)
  obtain ⟨ε₀, hε₀, hψ₀⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hψs h).1.ne rfl)
  obtain ⟨εr, hεr, hψr⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hψs h).2.ne rfl)
  set χf : E₂ → ℝ := fun y ↦ ψ ‖y‖
  have hχ_sm : ContDiff ℝ ∞ χf := contDiff_iff_contDiffAt.mpr fun y ↦
    if hy : y = 0 then hy ▸ contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 hε₀) fun z hz ↦
        hψ₀ (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg z)] using mem_ball_zero_iff.mp hz))
    else hψ.contDiffAt.comp y (contDiffAt_norm ℝ hy)
  set R' : ℝ := max (r - εr) 0
  have hψ_out : ∀ t, r - εr < t → ψ t = 0 := fun t ht ↦
    if hlr : t < r then hψr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    else image_eq_zero_of_notMem_tsupport fun h ↦ hlr (hψs h).2
  have hχ_supp : tsupport χf ⊆ closedBall (0 : E₂) R' := closure_minimal (fun y hy ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hlt
    exact hy (hψ_out ‖y‖ (lt_of_le_of_lt (le_max_left _ _) (not_le.mp hlt)))) isClosed_closedBall
  let χ : 𝓓(Ωb, ℝ) := ⟨χf, hχ_sm,
    (isCompact_closedBall (0 : E₂) R').of_isClosed_subset (isClosed_tsupport _) hχ_supp,
    hχ_supp.trans (closedBall_subset_ball (max_lt (by linarith) hr))⟩
  have hgreen := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) χ
  have hintL : Integrable (fun y : E₂ ↦ Δ (χ : E₂ → ℝ) y • u y) volume :=
    (((hχ_sm.of_le (by simp)).continuous_laplacian.continuousOn.smul hu.continuousOn
      ).continuous_of_tsupport_subset Ωb.isOpen ((tsupport_smul_subset_left _ _).trans
        ((TauCeti.tsupport_laplacian_subset _).trans χ.tsupport_subset))
      ).integrable_of_hasCompactSupport (HasCompactSupport.smul_right χ.hasCompactSupport.laplacian)
  have hintR : Integrable (fun y : E₂ ↦ (χ : E₂ → ℝ) y • Δ u y) volume :=
    ((hχ_sm.continuous.continuousOn.smul
      (hu.continuousOn_laplacian isOpen_ball)).continuous_of_tsupport_subset Ωb.isOpen
        ((tsupport_smul_subset_left _ _).trans χ.tsupport_subset)).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right χ.hasCompactSupport)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hintL,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hintR, finrank_E₂] at hgreen
  have hnorm : ∀ {s : ℝ}, 0 < s → ∀ θ : S₁, ‖s • (θ : E₂)‖ = s := fun hs θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
  have hL : ∀ s ∈ Ioi (0 : ℝ), s ^ (2 - 1) •
      ∫ θ : S₁, Δ (χ : E₂ → ℝ) (s • (θ : E₂)) • u (s • (θ : E₂)) ∂volume.toSphere =
      S • (deriv (fun t ↦ t * deriv ψ t) s • circleAvg f x s) := fun s hs ↦ by
    have hs0 : 0 < s := hs
    have hΔval : ∀ θ : S₁, Δ (χ : E₂ → ℝ) (s • (θ : E₂)) = deriv (fun t ↦ t * deriv ψ t) s / s :=
      fun θ ↦ by
        have hcomp := (hψ.of_le (by simp) |>.contDiffAt).laplacian_comp_norm
          (x := s • (θ : E₂)) (by rw [← norm_pos_iff, hnorm hs0]; exact hs0)
        rw [hnorm hs0 θ, finrank_E₂] at hcomp; change Δ χf (s • (θ : E₂)) = _; rw [hcomp]
        have hdψ := ((contDiff_infty_iff_deriv.1 hψ).2).differentiable (by simp) s
        rw [show deriv (fun t ↦ t * deriv ψ t) s = deriv ψ s + s * deriv (deriv ψ) s by
          simpa using ((hasDerivAt_id' s).fun_mul hdψ.hasDerivAt).deriv]; field_simp; ring
    simp_rw [hΔval, show ∀ θ : S₁, u (s • (θ : E₂)) = f (x + s • (θ : E₂)) from
      fun _ ↦ by simp [u, add_comm], integral_smul]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, circleAvg_def, average_eq, ← hS_def, smul_smul,
      smul_smul, smul_smul, mul_div_cancel₀ _ hs0.ne', mul_right_comm, mul_inv_cancel₀ hS, one_mul]
  have hR : ∀ s ∈ Ioi (0 : ℝ), s ^ (2 - 1) •
      ∫ θ : S₁, (χ : E₂ → ℝ) (s • (θ : E₂)) • Δ u (s • (θ : E₂)) ∂volume.toSphere =
      S • ((s * ψ s) • circleAvg (Δ f) x s) := fun s hs ↦ by
    simp_rw [show ∀ θ : S₁, (χ : E₂ → ℝ) (s • (θ : E₂)) = ψ s from fun θ ↦ by
        change ψ ‖s • (θ : E₂)‖ = ψ s; rw [hnorm hs θ],
      show ∀ θ : S₁, Δ u (s • (θ : E₂)) = Δ f (x + s • (θ : E₂)) from fun _ ↦ by
        rw [TauCeti.laplacian_comp_add_right f x]; simp [add_comm], integral_smul]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, circleAvg_def, average_eq, ← hS_def, smul_smul,
      smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hS, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hL, setIntegral_congr_fun measurableSet_Ioi hR,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψs (tsupport_dmd_subset h)).1],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψs h).1],
    integral_smul, integral_smul] at hgreen
  exact smul_right_injective F hS hgreen

private lemma eqOn_const_of_deriv_weight_eq_zero [CompleteSpace F] {r : ℝ} (hr : 0 < r)
    {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (hK0 : K 0 = 0) (hK_pos : ∀ s ∈ Ioo 0 r, 0 < K s)
    {q q' : ℝ → F} (hq : ContinuousOn q (Icc 0 r)) (hq' : ContinuousOn q' (Ico 0 r))
    (hdq : ∀ s ∈ Ico 0 r, HasDerivAt q (q' s) s)
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 r →
      ∫ s : ℝ, deriv (fun t ↦ K t * deriv η t) s • q s = 0) :
    ∀ s ∈ Icc 0 r, q s = q 0 := by
  have hdb : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 r →
      ∫ s : ℝ, deriv η s • (K s • q' s) = 0 := by
    intro η hη hηs; by_cases hne : (tsupport η).Nonempty
    swap; · simp [funext fun t ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hne ⟨t, h⟩]
    obtain ⟨t₂, ht₂, hmax⟩ := (hasCompactSupport_Ioo hηs).exists_isMaxOn hne continuousOn_id
    set b : ℝ := (t₂ + r) / 2 with hb_def
    have hb0 : 0 < b := by rw [hb_def]; linarith [(hηs ht₂).1, (hηs ht₂).2]
    have hη_in : tsupport η ⊆ Ioo 0 b := fun t ht ↦
      ⟨(hηs ht).1, by rw [hb_def]; linarith [(hηs ht₂).2, show t ≤ t₂ from hmax ht]⟩
    have hKη : ContDiff ℝ ∞ (fun t ↦ K t * deriv η t) := hK.mul (contDiff_infty_iff_deriv.1 hη).2
    have hd_prod : ∀ s ∈ uIcc 0 b, HasDerivAt (fun t ↦ (K t * deriv η t) • q t)
        (deriv (fun t ↦ K t * deriv η t) s • q s + (K s * deriv η s) • q' s) s := fun s hs ↦ by
      rw [uIcc_of_le hb0.le] at hs
      exact ((hKη.differentiable (by simp) s).hasDerivAt.fun_smul
        (hdq s ⟨hs.1, by rw [hb_def] at hs; linarith [hs.2, (hηs ht₂).2]⟩)).congr_deriv
        (add_comm _ _)
    have h1 := integrable_smul_Ioo (contDiff_infty_iff_deriv.1 hKη).2.continuous
      (tsupport_dmd_subset.trans hηs) (hq.mono Ioo_subset_Icc_self)
    have h2 := integrable_smul_Ioo hKη.continuous
      ((tsupport_mul_subset_right.trans tsupport_deriv_subset).trans hηs)
      (hq'.mono Ioo_subset_Ico_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
      (h1.add h2).intervalIntegrable
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ (hη_in (tsupport_deriv_subset h)).2.ne rfl,
      image_eq_zero_of_notMem_tsupport fun h ↦ (hη_in (tsupport_deriv_subset h)).1.ne rfl,
      intervalIntegral.integral_add h1.intervalIntegrable h2.intervalIntegrable,
      intervalIntegral_eq_integral_of_tsupport hb0.le
        ((tsupport_smul_subset_left _ _).trans (tsupport_dmd_subset.trans hη_in)),
      intervalIntegral_eq_integral_of_tsupport hb0.le ((tsupport_smul_subset_left _ _).trans
        ((tsupport_mul_subset_right.trans tsupport_deriv_subset).trans hη_in)),
      hweak η hη hηs, zero_add] at hftc
    simp only [mul_zero, zero_smul, sub_self] at hftc
    rw [← hftc]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; rw [smul_smul, mul_comm])
  obtain ⟨C, hC⟩ := ((hK.continuous.continuousOn.mono Ioo_subset_Ico_self).smul
    (hq'.mono Ioo_subset_Ico_self)).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hdb
  have hne : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hr.ne]; exact ⟨le_rfl, hr.le⟩
  have hC0 : C = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hC hs).symm)) <| by
    simpa [hK0] using ((hK.continuous.continuousOn.smul hq') 0 ⟨le_rfl, hr⟩).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ico_self)
  have hq'Ioo : EqOn q' (fun _ ↦ 0) (Ioo 0 r) := fun s hs ↦
    (smul_eq_zero.mp (by simpa [hC0] using hC hs)).resolve_left (hK_pos s hs).ne'
  have hq'0 : EqOn q' (fun _ ↦ 0) (Ico 0 r) := hq'Ioo.of_subset_closure hq' continuousOn_const
    Ioo_subset_Ico_self (by rw [closure_Ioo hr.ne]; exact Ico_subset_Icc_self)
  have hqIco : EqOn q (fun _ ↦ q 0) (Ico 0 r) := fun s hs ↦ by
    have hd : ∀ t ∈ uIcc 0 s, HasDerivAt q 0 t := fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht
      exact (hdq t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩).congr_deriv
        (hq'0 ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_const : IntervalIntegrable 0 _ _ _)
    simp only [intervalIntegral.integral_zero] at hftc; exact sub_eq_zero.mp hftc.symm
  exact hqIco.of_subset_closure hq continuousOn_const Ico_subset_Icc_self
    (by rw [closure_Ico hr.ne])

/-- **Weber circle mean-value identity** for `C²` solutions of `Δ f + c • f = 0` on
`U ⊇ closedBall x r` with `|c| * r ^ 2 ≤ 1`. -/
theorem circleAvg_eq_weberCircleCoeff_smul [CompleteSpace F] {c r : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    {f : EuclideanSpace ℝ (Fin 2) → F} (hsub : closedBall x r ⊆ U) (hr : 0 < r)
    (hf : ContDiffOn ℝ 2 f U) (hhelm : ∀ y ∈ U, Δ f y + c • f y = 0) (hcr : |c| * r ^ 2 ≤ 1)
    {s : ℝ} (hs : s ∈ Icc 0 r) : circleAvg f x s = weberCircleCoeff c s • f x := by
  set J := weberCircleCoeff c; have hJ_sm := contDiff_weberCircleCoeff c
  have hJ_pos : ∀ t ∈ Icc 0 r, 0 < J t := fun t ht ↦ weberCircleCoeff_pos <|
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (abs_nonneg c)).trans hcr
  set K : ℝ → ℝ := fun t ↦ t * (J t) ^ 2
  have hcavg := continuousOn_circleAvg (hf.continuousOn.mono hsub)
  obtain ⟨g, hg_cont, hdg⟩ := hasDerivAt_circleAvg hsub hf
  set q : ℝ → F := fun t ↦ (J t)⁻¹ • circleAvg f x t
  set q' : ℝ → F := fun t ↦ (-(deriv J t) / (J t) ^ 2) • circleAvg f x t + (J t)⁻¹ • g t
  have hΔ_avg : ∀ t ∈ Ioo 0 r, circleAvg (Δ f) x t = (-c) • circleAvg f x t := fun t ht ↦ by
    have hpt : ∀ θ : S₁, Δ f (x + t • (θ : E₂)) = (-c) • f (x + t • (θ : E₂)) := fun θ ↦ by
      rw [neg_smul]; refine eq_neg_of_add_eq_zero_left (hhelm _ (hsub ?_))
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg ht.1.le]; exact ht.2.le
    rw [circleAvg_def, average_eq]; simp_rw [hpt]; rw [integral_smul, smul_comm, ← average_eq]; rfl
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 r →
      ∫ t : ℝ, deriv (fun τ ↦ K τ * deriv η τ) t • q t = 0 := by
    intro η hη hηs; set ψ : ℝ → ℝ := fun t ↦ J t * η t
    have hψ_sm : ContDiff ℝ ∞ ψ := hJ_sm.mul hη
    have hψs : tsupport ψ ⊆ Ioo 0 r := (tsupport_mul_subset_right (f := J) (g := η)).trans hηs
    have hgr := integral_deriv_mul_deriv_smul_circleAvg hsub hr hf hψ_sm hψs
    have hJη_id : ∀ t : ℝ, J t * (deriv (fun τ ↦ τ * deriv ψ τ) t + c * t * ψ t) =
        deriv (fun τ ↦ K τ * deriv η τ) t := fun t ↦ by
      have hτψ' : (fun τ ↦ τ * deriv ψ τ) =
          fun τ ↦ (τ * deriv J τ) * η τ + (τ * J τ * deriv η τ) := funext fun τ ↦ by
        rw [((hJ_sm.differentiable (by simp) τ).hasDerivAt.fun_mul
          (hη.differentiable (by simp) τ).hasDerivAt).deriv]; ring
      have h1 : HasDerivAt (fun τ ↦ τ * deriv J τ) (-c * t * J t) t := by
        rw [← deriv_mul_deriv_weberCircleCoeff c t]
        exact ((contDiff_id.mul (contDiff_infty_iff_deriv.1 hJ_sm).2).differentiable
          (by simp) t).hasDerivAt
      have hd_sec : HasDerivAt (fun τ ↦ τ * J τ * deriv η τ)
          (deriv (fun τ ↦ τ * J τ * deriv η τ) t) t :=
        (((contDiff_id.mul hJ_sm).mul
          (contDiff_infty_iff_deriv.1 hη).2).differentiable (by simp) t).hasDerivAt
      have hd_sum : deriv (fun τ ↦ τ * deriv ψ τ) t = (-c * t * J t) * η t +
          (t * deriv J t) * deriv η t + deriv (fun τ ↦ τ * J τ * deriv η τ) t := by
        rw [hτψ']
        exact ((h1.fun_mul (hη.differentiable (by simp) t).hasDerivAt).fun_add hd_sec).deriv
      rw [show (fun τ ↦ K τ * deriv η τ) = fun τ ↦ J τ * (τ * J τ * deriv η τ) from
          funext fun τ ↦ by simp [K]; ring,
        (((hJ_sm.differentiable (by simp) t).hasDerivAt).fun_mul hd_sec).deriv, hd_sum]
      simp only [ψ]; ring
    have hint1 : Integrable (fun t : ℝ ↦ deriv (fun τ ↦ τ * deriv ψ τ) t • circleAvg f x t)
        volume := integrable_smul_Ioo (h := deriv fun τ ↦ τ * deriv ψ τ)
      (contDiff_infty_iff_deriv.1
        (contDiff_id.mul (contDiff_infty_iff_deriv.1 hψ_sm).2)).2.continuous
      (tsupport_dmd_subset.trans hψs) (hcavg.mono Ioo_subset_Icc_self)
    have hint2 : Integrable (fun t : ℝ ↦ (c * t * ψ t) • circleAvg f x t) volume :=
      integrable_smul_Ioo (h := fun t ↦ c * t * ψ t)
        (((continuous_const : Continuous fun _ : ℝ ↦ c).mul continuous_id).mul hψ_sm.continuous)
        (tsupport_mul_subset_right.trans hψs) (hcavg.mono Ioo_subset_Icc_self)
    have hzero : ∫ t : ℝ,
        (deriv (fun τ ↦ τ * deriv ψ τ) t + c * t * ψ t) • circleAvg f x t = 0 := by
      have hR_eq : (fun t : ℝ ↦ (t * ψ t) • circleAvg (Δ f) x t) =
          fun t : ℝ ↦ -((c * t * ψ t) • circleAvg f x t) := funext fun t ↦
        if ht : t ∈ Ioo 0 r then by rw [hΔ_avg t ht, smul_smul, ← neg_smul]; congr 1; ring
        else by simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψs h)]
      rw [hR_eq, integral_neg] at hgr; simp_rw [add_smul]
      rw [integral_add hint1 hint2, hgr, neg_add_cancel]
    rw [← hzero]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Ioo 0 r
    · have hJne := (hJ_pos t (Ioo_subset_Icc_self ht)).ne'
      simp only [q, smul_smul]; rw [← hJη_id t]; field_simp
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hηs (tsupport_dmd_subset h)),
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψs (tsupport_dmd_subset h)),
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψs h)]
  have hq'_cont : ContinuousOn q' (Ico 0 r) :=
    (((contDiff_infty_iff_deriv.1 hJ_sm).2.continuous.continuousOn.neg.div
      (hJ_sm.continuous.continuousOn.pow 2)
      fun t ht ↦ pow_ne_zero 2 (hJ_pos t (Ico_subset_Icc_self ht)).ne').smul
        (hcavg.mono Ico_subset_Icc_self)).add
      ((hJ_sm.continuous.continuousOn.inv₀ fun t ht ↦
        (hJ_pos t (Ico_subset_Icc_self ht)).ne').smul hg_cont)
  have hconst : q s = q 0 := eqOn_const_of_deriv_weight_eq_zero hr (contDiff_id.mul (hJ_sm.pow 2))
    (show (0 : ℝ) * J 0 ^ 2 = 0 by simp)
    (fun t ht ↦ mul_pos ht.1 (sq_pos_of_pos (hJ_pos t (Ioo_subset_Icc_self ht))))
    ((hJ_sm.continuous.continuousOn.inv₀ fun t ht ↦ (hJ_pos t ht).ne').smul hcavg) hq'_cont
    (fun t ht ↦ (((hJ_sm.differentiable (by simp) t).hasDerivAt.inv
      (hJ_pos t (Ico_subset_Icc_self ht)).ne').fun_smul (hdg t ht)).congr_deriv (add_comm _ _))
    hweak s hs
  simp only [q, J, weberCircleCoeff_zero_radius, inv_one, one_smul, circleAvg_zero] at hconst
  rw [← smul_inv_smul₀ (hJ_pos s hs).ne' (circleAvg f x s), hconst]

/-- **Weber disk mean-value identity** for `C²` solutions of `Δ f + c • f = 0` on
`U ⊇ closedBall x r` with `|c| * r ^ 2 ≤ 1`. -/
theorem setAverage_ball_eq_weberDiskCoeff_smul [CompleteSpace F] {c r : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    {f : EuclideanSpace ℝ (Fin 2) → F} (hsub : closedBall x r ⊆ U) (hr : 0 < r)
    (hf : ContDiffOn ℝ 2 f U) (hhelm : ∀ y ∈ U, Δ f y + c • f y = 0) (hcr : |c| * r ^ 2 ≤ 1) :
    ⨍ y in ball x r, f y ∂volume = weberDiskCoeff c r • f x := by
  have hint : IntegrableOn f (ball x r) volume := ((hf.continuousOn.mono hsub).integrableOn_compact
    (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  rw [setAverage_ball_eq_integral_circleAvg hr hint,
    intervalIntegral.integral_congr (g := fun s ↦ (s * weberCircleCoeff c s) • f x) fun s hs ↦ by
      rw [circleAvg_eq_weberCircleCoeff_smul hsub hr hf hhelm hcr (uIcc_of_le hr.le ▸ hs),
        smul_smul],
    intervalIntegral.integral_smul_const, integral_mul_weberCircleCoeff c r, smul_smul]
  congr 1; field_simp [hr.ne']

/-- **Biharmonic circle mean-value identity** in `ℝ²`: if `f` is `C⁴` on open `U ⊇ closedBall x r`
with `Δ (Δ f) = 0`, then `circleAvg f x s = f x + (s ^ 2 / 4) • Δ f x` for `s ∈ [0, r]`. -/
theorem circleAvg_biharmonic [CompleteSpace F] {r : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {f : EuclideanSpace ℝ (Fin 2) → F} (hU : IsOpen U)
    (hsub : closedBall x r ⊆ U) (hr : 0 < r) (hf : ContDiffOn ℝ 4 f U)
    (hbih : ∀ y ∈ U, Δ (Δ f) y = 0) {s : ℝ} (hs : s ∈ Icc 0 r) :
    circleAvg f x s = f x + (s ^ 2 / 4) • Δ f x := by
  have hmem : ∀ {t : ℝ}, t ∈ Icc 0 r → ∀ θ : S₁, x + t • (θ : E₂) ∈ U := fun ht θ ↦ hsub <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg ht.1]; exact ht.2
  have hΔ_cd : ContDiffOn ℝ 2 (Δ f) U := by
    rw [show Δ f = (TauCeti.traceL (E := E₂) (F := F)) ∘ fderiv ℝ (fderiv ℝ f) from
      funext (TauCeti.laplacian_eq_traceL f)]
    exact (TauCeti.traceL (E := E₂) (F := F)).contDiff.comp_contDiffOn
      ((hf.fderiv_of_isOpen hU (by norm_num : (3 : ℕ∞ω) + 1 ≤ 4)).fderiv_of_isOpen hU (by norm_num))
  have hharm : HarmonicOnNhd (Δ f) (closedBall x r) := fun y hy ↦
    ⟨hΔ_cd.contDiffAt (hU.mem_nhds (hsub hy)), eventually_of_mem (hU.mem_nhds (hsub hy)) hbih⟩
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight ((1 / 4 : ℝ) • Δ f x)
  let p : E₂ → F := fun y ↦ L (‖y + (-x)‖ ^ 2)
  have hq : ContDiff ℝ 2 (fun z : E₂ ↦ ‖z + (-x)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)
  have hp_sm : ContDiff ℝ 2 p := L.contDiff.comp hq
  have hΔp : ∀ y : E₂, Δ p y = Δ f x := fun y ↦ by
    rw [show Δ p y = Δ (L ∘ fun z : E₂ ↦ ‖z + (-x)‖ ^ 2) y from rfl,
      hq.contDiffAt.laplacian_CLM_comp_left (l := L) (x := y), Function.comp_apply,
      congrFun (TauCeti.laplacian_comp_add_right (fun z : E₂ ↦ ‖z‖ ^ 2) (-x)) y,
      TauCeti.laplacian_norm_sq, finrank_E₂]
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
    norm_num
  set g : E₂ → F := f - p
  have hg_cd : ContDiffOn ℝ 2 g U := (hf.of_le (by norm_num)).sub hp_sm.contDiffOn
  have : NeZero (volume : Measure E₂).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  have hΔg_avg : ∀ t ∈ Icc 0 r, circleAvg (Δ g) x t = 0 := fun t ht ↦ by
    have hpt : ∀ θ : S₁, Δ g (x + t • (θ : E₂)) = Δ f (x + t • (θ : E₂)) - Δ f x := fun θ ↦ by
      simpa only [g, hΔp] using ((hf.of_le (by norm_num)).contDiffAt
        (hU.mem_nhds (hmem ht θ))).laplacian_sub hp_sm.contDiffAt
    have hi : Integrable (fun θ : S₁ ↦ Δ f (x + t • (θ : E₂))) volume.toSphere :=
      (hΔ_cd.continuousOn.comp_continuous (cont_shift_smul x t)
        (hmem ht)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΔf_avg : circleAvg (Δ f) x t = Δ f x :=
      (hharm.mono (closedBall_subset_closedBall ht.2)).average_toSphere_eq (μ := volume) ht.1
    rw [circleAvg_def]; simp_rw [hpt]
    rw [show (fun θ : S₁ ↦ Δ f (x + t • (θ : E₂)) - Δ f x) =
        (fun θ : S₁ ↦ Δ f (x + t • (θ : E₂))) - fun _ ↦ Δ f x from rfl,
      average_sub hi (integrable_const _), average_const, ← circleAvg_def, hΔf_avg, sub_self]
  obtain ⟨g', hg'_cont, hdg⟩ := hasDerivAt_circleAvg hsub hg_cd
  have hconst := eqOn_const_of_deriv_weight_eq_zero (K := fun t : ℝ ↦ t) hr contDiff_id rfl
    (fun _ ht ↦ ht.1) (continuousOn_circleAvg (hg_cd.continuousOn.mono hsub)) hg'_cont hdg
    (fun η hη hηs ↦ by
      rw [integral_deriv_mul_deriv_smul_circleAvg hsub hr hg_cd hη hηs]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_); dsimp only [Pi.zero_apply]
      by_cases ht : t ∈ Ioo 0 r
      · rw [hΔg_avg t (Ioo_subset_Icc_self ht), smul_zero]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hηs h)]) s hs
  have hp_avg : ∀ θ : S₁, p (x + s • (θ : E₂)) = (s ^ 2 / 4) • Δ f x := fun θ ↦ by
    simp only [p, L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [show x + s • (θ : E₂) + (-x) = s • (θ : E₂) by abel, norm_smul, norm_eq_of_mem_sphere θ,
      mul_one, Real.norm_eq_abs, sq_abs]; congr 1; ring
  have hfi : Integrable (fun θ : S₁ ↦ f (x + s • (θ : E₂))) volume.toSphere :=
    (hf.continuousOn.comp_continuous (cont_shift_smul x s)
      (hmem hs)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [circleAvg_zero, show g x = f x by simp [g, p, L], circleAvg_def] at hconst
  simp only [g, Pi.sub_apply, hp_avg] at hconst
  rw [show (fun θ : S₁ ↦ f (x + s • (θ : E₂)) - (s ^ 2 / 4) • Δ f x) =
      (fun θ : S₁ ↦ f (x + s • (θ : E₂))) - fun _ ↦ (s ^ 2 / 4) • Δ f x from rfl,
    average_sub hfi (integrable_const _), average_const, ← circleAvg_def] at hconst
  exact eq_add_of_sub_eq hconst

/-- **Biharmonic disk mean-value identity** in `ℝ²`: if `f` is `C⁴` on open `U ⊇ closedBall x r`
with `Δ (Δ f) = 0`, then `⨍ y in ball x r, f y ∂volume = f x + (r ^ 2 / 8) • Δ f x`. -/
theorem setAverage_ball_biharmonic [CompleteSpace F] {r : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {f : EuclideanSpace ℝ (Fin 2) → F} (hU : IsOpen U)
    (hsub : closedBall x r ⊆ U) (hr : 0 < r) (hf : ContDiffOn ℝ 4 f U)
    (hbih : ∀ y ∈ U, Δ (Δ f) y = 0) :
    ⨍ y in ball x r, f y ∂volume = f x + (r ^ 2 / 8) • Δ f x := by
  have hint : IntegrableOn f (ball x r) volume := ((hf.continuousOn.mono hsub).integrableOn_compact
    (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s • f x) volume 0 r :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 r
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (s ^ 3 / 4) • Δ f x) volume 0 r :=
    (((continuous_pow 3).div_const 4).smul continuous_const).intervalIntegrable 0 r
  rw [setAverage_ball_eq_integral_circleAvg hr hint,
    intervalIntegral.integral_congr (g := fun s ↦ s • f x + (s ^ 3 / 4) • Δ f x) fun s hs ↦ by
      rw [circleAvg_biharmonic hU hsub hr hf hbih (uIcc_of_le hr.le ▸ hs), smul_add, smul_smul]
      congr 2; ring,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    show (∫ s in (0 : ℝ)..r, s) = r ^ 2 / 2 by simp,
    show (∫ s in (0 : ℝ)..r, s ^ 3 / 4) = r ^ 4 / 16 by
      rw [intervalIntegral.integral_div, integral_pow]; norm_num; ring,
    smul_add, smul_smul, smul_smul]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [show (2 / r ^ 2) * (r ^ 2 / 2) = 1 by field_simp, one_smul,
    show (2 / r ^ 2) * (r ^ 4 / 16) = r ^ 2 / 8 by field_simp; ring]

end WeberMeanValue

end Elasticity
