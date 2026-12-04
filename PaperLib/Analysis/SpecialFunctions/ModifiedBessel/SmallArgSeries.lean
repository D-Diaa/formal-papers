module

public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.KelvinBridge
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Small-Argument Series, Imaginary-Axis Identities, and Right-Half-Plane Bounds for `K_0`, `K_1`

Small-argument logarithmic-power series expansions on `Complex.slitPlane` and uniform
right-half-plane ratio bounds for Macdonald's modified Bessel functions `K_0` and `K_1`, together
with real small-argument estimates for `J_0`, `J_1`, `Y_0`, `Y_1`, `K_0`, and `K_1` and the
imaginary-axis bridge identities to `J_n` and `Y_n`:

1. **Integer-order bridge for `Real.besselY` and small-argument bounds on `(0, 1]`**:
   `Real.besselY_intCast_eq_besselYInt`, `Real.besselY_zero_eq_besselYNat`,
   `Real.besselY_one_eq_besselYNat`, `Real.exists_abs_besselJ_zero_sub_one_le`,
   `Real.exists_abs_besselJ_one_sub_half_le`, `Real.exists_abs_besselY_zero_sub_log_le`, and
   `Real.exists_abs_besselY_one_add_two_div_le`.
2. **Imaginary-axis identities**: `Complex.besselI_I_mul_ofReal`,
   `Complex.besselI_neg_I_mul_ofReal`, `Complex.besselKSlit_I_mul_ofReal`, and
   `Complex.besselKSlit_neg_I_mul_ofReal` expressing `I_n(± i x)` and `K_n(± i x)` in terms of
   `Real.besselJ` and `Real.besselY` on `(0, ∞)`.
3. **Convergent logarithmic-power series and small-argument bounds on `Complex.slitPlane` and
   `(0, 1]`**: `Complex.besselKSlit_zero_eq_series`, `Complex.besselKSlit_one_eq_series`,
   `Complex.exists_norm_besselKSlit_zero_add_log_le`,
   `Complex.exists_norm_mul_besselKSlit_one_sub_one_le`, and
   `Real.exists_abs_mul_besselK_one_sub_one_le`
   (bridging `besselKSlit` to `Complex.besselK` on `{z : ℂ | 0 < z.re}` via
   `Complex.besselKSlit_of_re_pos`).
4. **Watson integral representation and uniform right-half-plane ratio bound**:
   `Complex.besselK_zero_eq_watson_integral`, `Complex.besselK_one_eq_watson_integral`, and
   `Complex.exists_norm_besselK_zero_div_besselK_one_le` on `{z : ℂ | 0 < z.re}`.

## Main declarations

* `Real.besselY_intCast_eq_besselYInt`, `Real.besselY_zero_eq_besselYNat`,
  `Real.besselY_one_eq_besselYNat`, `Real.exists_abs_besselJ_zero_sub_one_le`,
  `Real.exists_abs_besselJ_one_sub_half_le`, `Real.exists_abs_besselY_zero_sub_log_le`,
  `Real.exists_abs_besselY_one_add_two_div_le`.
* `Complex.besselI_I_mul_ofReal`, `Complex.besselI_neg_I_mul_ofReal`,
  `Complex.besselKSlit_I_mul_ofReal`, `Complex.besselKSlit_neg_I_mul_ofReal`.
* `Complex.besselKSlit_zero_eq_series`, `Complex.besselKSlit_one_eq_series`,
  `Complex.exists_norm_besselKSlit_zero_add_log_le`,
  `Complex.exists_norm_mul_besselKSlit_one_sub_one_le`,
  `Real.exists_abs_mul_besselK_one_sub_one_le`.
* `Complex.besselK_zero_eq_watson_integral`, `Complex.besselK_one_eq_watson_integral`,
  `Complex.exists_norm_besselK_zero_div_besselK_one_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Nat Real

private lemma harmonic_le_nat_real (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

private lemma harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ]; push_cast; exact add_nonneg ih (by positivity)

private lemma norm_tsum_le_of_le_mul_quarter_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {c : ℝ} (hbd : ∀ k : ℕ, ‖f k‖ ≤ c * (1 / 4 : ℝ) ^ k) :
    ‖∑' k : ℕ, f k‖ ≤ (4 / 3 : ℝ) * c := by
  have hmaj : Summable fun k : ℕ ↦ c * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left c
  have hf_norm : Summable fun k : ℕ ↦ ‖f k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
  have hq : ∑' k : ℕ, (1 / 4 : ℝ) ^ k = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  calc ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hf_norm
    _ ≤ ∑' k : ℕ, c * (1 / 4 : ℝ) ^ k := hf_norm.tsum_le_tsum hbd hmaj
    _ = (4 / 3 : ℝ) * c := by rw [tsum_mul_left, hq]; ring

namespace Complex

private def besselK0SeriesTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((harmonic (k + 1) : ℂ) / (((k + 1).factorial : ℂ) ^ 2)) * (z / 2) ^ (2 * (k + 1))

private def besselK0Series (z : ℂ) : ℂ :=
  ∑' k : ℕ, besselK0SeriesTerm k z

private def besselK1SeriesTerm (k : ℕ) (z : ℂ) : ℂ :=
  (((harmonic k : ℂ) + (harmonic (k + 1) : ℂ)) /
    ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) * (z / 2) ^ (2 * k + 1)

private def besselK1Series (z : ℂ) : ℂ :=
  ∑' k : ℕ, besselK1SeriesTerm k z

private lemma norm_besselK0SeriesTerm_le (k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖besselK0SeriesTerm k z‖ ≤ (R / 2) ^ 2 * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
  have hharm : ‖(harmonic (k + 1) : ℂ)‖ ≤ ((k + 1).factorial : ℝ) := by
    rw [show (harmonic (k + 1) : ℂ) = ((harmonic (k + 1) : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (harmonic_nonneg_real _)]
    exact (harmonic_le_nat_real (k + 1)).trans (Nat.cast_le.mpr (Nat.self_le_factorial (k + 1)))
  have hz2 : ‖z / 2‖ ≤ R / 2 := by
    rw [norm_div, norm_ofNat]; exact div_le_div_of_nonneg_right hz zero_le_two
  have hpow : ‖(z / 2) ^ (2 * (k + 1))‖ ≤ (R / 2) ^ 2 * ((R / 2) ^ 2) ^ k := by
    rw [norm_pow, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
    exact mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hfac_pos : (0 : ℝ) < (k + 1).factorial := by positivity
  have hfac_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  dsimp only [besselK0SeriesTerm]
  rw [norm_mul, norm_div, norm_pow, norm_natCast]
  calc ‖(harmonic (k + 1) : ℂ)‖ / ((k + 1).factorial : ℝ) ^ 2 * ‖(z / 2) ^ (2 * (k + 1))‖
      ≤ ((k + 1).factorial : ℝ) / ((k + 1).factorial : ℝ) ^ 2 *
          ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ k) := by gcongr
    _ = 1 / ((k + 1).factorial : ℝ) * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ k) := by
          field_simp [hfac_pos.ne']
    _ ≤ 1 / (k.factorial : ℝ) * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ k) := by gcongr
    _ = (R / 2) ^ 2 * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by ring

private lemma norm_besselK1SeriesTerm_le (k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖besselK1SeriesTerm k z‖ ≤ 2 * (R / 2) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
  have hharm : ‖(harmonic k : ℂ) + (harmonic (k + 1) : ℂ)‖ ≤
      2 * ((k + 1).factorial : ℝ) := by
    rw [show (harmonic k : ℂ) + (harmonic (k + 1) : ℂ) =
      (((harmonic k : ℝ) + (harmonic (k + 1) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg
        (add_nonneg (harmonic_nonneg_real _) (harmonic_nonneg_real _))]
    have h1 := harmonic_le_nat_real k
    have h2 := harmonic_le_nat_real (k + 1)
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.self_le_factorial (k + 1))
    push_cast at h1 h2 h3; linarith
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hz2 : ‖z / 2‖ ≤ R / 2 := by
    rw [norm_div, norm_ofNat]; exact div_le_div_of_nonneg_right hz zero_le_two
  have hpow : ‖(z / 2) ^ (2 * k + 1)‖ ≤ (R / 2) * ((R / 2) ^ 2) ^ k := by
    rw [norm_pow, show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_one, pow_mul]
    exact mul_le_mul hz2 (by gcongr) (by positivity) (by positivity)
  have hfac_pos : (0 : ℝ) < (k + 1).factorial := by positivity
  have hk_pos : (0 : ℝ) < k.factorial := by positivity
  dsimp only [besselK1SeriesTerm]
  rw [norm_mul, norm_div, norm_mul, norm_natCast, norm_natCast]
  calc ‖(harmonic k : ℂ) + (harmonic (k + 1) : ℂ)‖ /
        ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * ‖(z / 2) ^ (2 * k + 1)‖
      ≤ (2 * ((k + 1).factorial : ℝ)) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) *
          ((R / 2) * ((R / 2) ^ 2) ^ k) := by gcongr
    _ = 2 * (R / 2) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
          field_simp [hfac_pos.ne', hk_pos.ne']

private lemma norm_besselK0Series_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselK0Series z‖ ≤ (1 / 3 : ℝ) * ‖z‖ ^ 2 := by
  have hle := norm_tsum_le_of_le_mul_quarter_pow (f := fun k ↦ besselK0SeriesTerm k z)
    (c := ‖z‖ ^ 2 / 4) fun k ↦ by
    have hsq : (‖z‖ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) :=
      Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.factorial_pos k))
    have hdiv : ((‖z‖ / 2) ^ 2) ^ k / (k.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ k :=
      (div_le_self (by positivity) hfac1).trans (by gcongr)
    calc ‖besselK0SeriesTerm k z‖
        ≤ (‖z‖ / 2) ^ 2 * (((‖z‖ / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
          norm_besselK0SeriesTerm_le k le_rfl
      _ ≤ (‖z‖ / 2) ^ 2 * (1 / 4 : ℝ) ^ k := by gcongr
      _ = (‖z‖ ^ 2 / 4) * (1 / 4 : ℝ) ^ k := by ring
  rw [besselK0Series]
  linarith

private lemma norm_besselK1Series_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselK1Series z‖ ≤ (4 / 3 : ℝ) * ‖z‖ := by
  refine norm_tsum_le_of_le_mul_quarter_pow (f := fun k ↦ besselK1SeriesTerm k z) (c := ‖z‖)
    fun k ↦ ?_
  have hsq : (‖z‖ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.factorial_pos k))
  have hdiv : ((‖z‖ / 2) ^ 2) ^ k / (k.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ k :=
    (div_le_self (by positivity) hfac1).trans (by gcongr)
  calc ‖besselK1SeriesTerm k z‖
      ≤ 2 * (‖z‖ / 2) * (((‖z‖ / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
        norm_besselK1SeriesTerm_le k le_rfl
    _ ≤ 2 * (‖z‖ / 2) * (1 / 4 : ℝ) ^ k := by gcongr
    _ = ‖z‖ * (1 / 4 : ℝ) ^ k := by ring

private lemma besselK0Series_I_mul {x : ℝ} :
    besselK0Series (I * (x : ℂ)) = ((1 / 2 * Real.besselYSeriesNat 0 x : ℝ) : ℂ) := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + 0) : ℝ)) /
    ((k.factorial : ℝ) * ((k + 0).factorial : ℝ)) * (x / 2) ^ (2 * k + 0)
  have hsum : HasSum (fun k : ℕ ↦ g (k + 1)) (Real.besselYSeriesNat 0 x) := by
    have h0 : g 0 = 0 := by simp [g]
    simpa [g, Finset.sum_range_one, h0] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_besselYSeriesNat 0 x)
  rw [← (hsum.mul_left (1 / 2)).tsum_eq, ofReal_tsum, besselK0Series]
  refine tsum_congr fun k ↦ ?_
  dsimp only [besselK0SeriesTerm, g]
  have hpow : (I * (x : ℂ) / 2) ^ (2 * (k + 1)) =
      (-1 : ℂ) ^ (k + 1) * (((x / 2) ^ (2 * (k + 1) + 0) : ℝ) : ℂ) := by
    rw [add_zero, show I * (x : ℂ) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring, mul_pow,
      pow_mul I 2 (k + 1), I_sq]; push_cast; ring
  rw [hpow, add_zero]
  push_cast
  have h2 : (harmonic (k + 1) : ℂ) + (harmonic (k + 1 + 0) : ℂ) = 2 * (harmonic (k + 1) : ℂ) := by
    rw [add_zero]; ring
  rw [add_zero, h2]; ring

private lemma besselK1Series_I_mul {x : ℝ} :
    besselK1Series (I * (x : ℂ)) = I * (Real.besselYSeriesNat 1 x : ℂ) := by
  rw [Real.besselYSeriesNat_def, ofReal_tsum, ← tsum_mul_left, besselK1Series]
  refine tsum_congr fun k ↦ ?_
  dsimp only [besselK1SeriesTerm]
  have hpow : (I * (x : ℂ) / 2) ^ (2 * k + 1) =
      I * (-1 : ℂ) ^ k * (((x / 2) ^ (2 * k + 1) : ℝ) : ℂ) := by
    rw [show I * (x : ℂ) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring, mul_pow, pow_add,
      pow_mul I 2 k, I_sq, pow_one]; push_cast; ring
  rw [hpow]; push_cast; ring

end Complex

/-! ### Real-complex integer-order bridge for `Real.besselY` and small-argument bounds -/

namespace Real

/-- Agreement `Real.besselY (n : ℝ) x = Real.besselYInt n x` for integer order `n : ℤ` and
nonnegative argument `0 ≤ x`. -/
theorem besselY_intCast_eq_besselYInt (n : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselY (n : ℝ) x = Real.besselYInt n x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [besselY_eq_re, show ((n : ℝ) : ℂ) = (n : ℂ) by push_cast; rfl,
      Complex.besselY_intCast_ofReal n hx_pos.le, Complex.ofReal_re]

/-- Agreement `Real.besselY 0 x = Real.besselYNat 0 x` for `0 ≤ x`. -/
theorem besselY_zero_eq_besselYNat {x : ℝ} (hx : 0 ≤ x) :
    Real.besselY 0 x = Real.besselYNat 0 x := by
  simpa using besselY_intCast_eq_besselYInt 0 hx

/-- Agreement `Real.besselY 1 x = Real.besselYNat 1 x` for `0 ≤ x`. -/
theorem besselY_one_eq_besselYNat {x : ℝ} (hx : 0 ≤ x) :
    Real.besselY 1 x = Real.besselYNat 1 x := by
  rw [← Int.cast_one, besselY_intCast_eq_besselYInt 1 hx, ← Nat.cast_one, besselYInt_natCast]

/-- Small-argument quadratic bound `|J_0(x) - 1| ≤ C * x^2` for `0 < x ≤ 1`. -/
theorem exists_abs_besselJ_zero_sub_one_le :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → |Real.besselJ 0 x - 1| ≤ C * x ^ 2 := by
  refine ⟨1, one_pos, fun x hx0 hx1 ↦ ?_⟩
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 0) / (j ! * (j + 0)!)
  have hsum : HasSum (fun k : ℕ ↦ f (k + 1)) (Real.besselJ 0 x - 1) := by
    have h0 : f 0 = 1 := by simp [f]
    simpa [f, Finset.sum_range_one, h0] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_besselJ_natCast 0 x)
  have hle := norm_tsum_le_of_le_mul_quarter_pow (f := fun k ↦ f (k + 1)) (c := x ^ 2 / 4)
    fun k ↦ by
    have hpow : (x / 2) ^ (2 * (k + 1) + 0) = (x ^ 2 / 4) * ((x / 2) ^ 2) ^ k := by
      rw [add_zero, mul_add, pow_add, pow_mul]; ring
    have hsq : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hfac : (1 : ℝ) ≤ ((k + 1)! * (k + 1 + 0)! : ℝ) := by
      have h1 : 1 ≤ (k + 1)! := Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
      exact_mod_cast Nat.mul_le_mul h1 h1
    dsimp only [f]
    rw [norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (by positivity) _),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1)! * (k + 1 + 0)! : ℝ)), hpow]
    exact (div_le_self (by positivity) hfac).trans (by gcongr)
  rw [hsum.tsum_eq, norm_eq_abs] at hle
  linarith [sq_nonneg x]

/-- Small-argument cubic bound `|J_1(x) - x / 2| ≤ C * x^3` for `0 < x ≤ 1`. -/
theorem exists_abs_besselJ_one_sub_half_le :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → |Real.besselJ 1 x - x / 2| ≤ C * x ^ 3 := by
  refine ⟨1, one_pos, fun x hx0 hx1 ↦ ?_⟩
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 1) / (j ! * (j + 1)!)
  have hsum : HasSum (fun k : ℕ ↦ f (k + 1)) (Real.besselJ 1 x - x / 2) := by
    have h0 : f 0 = x / 2 := by simp [f]
    simpa [f, Finset.sum_range_one, h0] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_besselJ_natCast 1 x)
  have hle := norm_tsum_le_of_le_mul_quarter_pow (f := fun k ↦ f (k + 1)) (c := x ^ 3 / 8)
    fun k ↦ by
    have hpow : (x / 2) ^ (2 * (k + 1) + 1) = (x ^ 3 / 8) * ((x / 2) ^ 2) ^ k := by
      rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add, pow_mul]; ring
    have hsq : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hfac : (1 : ℝ) ≤ ((k + 1)! * (k + 1 + 1)! : ℝ) := by
      have h1 : 1 ≤ (k + 1)! := Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
      have h2 : 1 ≤ (k + 1 + 1)! := Nat.succ_le_of_lt (Nat.factorial_pos (k + 1 + 1))
      exact_mod_cast Nat.mul_le_mul h1 h2
    dsimp only [f]
    rw [norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (by positivity) _),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1)! * (k + 1 + 1)! : ℝ)), hpow]
    exact (div_le_self (by positivity) hfac).trans (by gcongr)
  rw [hsum.tsum_eq, norm_eq_abs] at hle
  linarith [pow_nonneg hx0.le 3]

private lemma abs_besselYSeriesNat_zero_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |besselYSeriesNat 0 x| ≤ x ^ 2 := by
  have hnorm : ‖Complex.I * (x : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, abs_of_pos hx0] using hx1
  have h := Complex.norm_besselK0Series_le hnorm
  rw [Complex.besselK0Series_I_mul, Complex.norm_real, norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, norm_eq_abs, abs_of_pos hx0] at h
  linarith [sq_nonneg x]

private lemma abs_besselYSeriesNat_one_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |besselYSeriesNat 1 x| ≤ (4 / 3) * x := by
  have hnorm : ‖Complex.I * (x : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, abs_of_pos hx0] using hx1
  have h := Complex.norm_besselK1Series_le hnorm
  rwa [Complex.besselK1Series_I_mul, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, norm_eq_abs, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, norm_eq_abs, abs_of_pos hx0] at h

private lemma abs_log_div_two_add_gamma_le (x : ℝ) :
    |Real.log (x / 2) + Real.eulerMascheroniConstant| ≤
      (1 + |Real.eulerMascheroniConstant|) * (1 + |Real.log (x / 2)|) := by
  have h1 := abs_add_le (Real.log (x / 2)) Real.eulerMascheroniConstant
  nlinarith [abs_nonneg (Real.log (x / 2)), abs_nonneg Real.eulerMascheroniConstant]

/-- Small-argument remainder bound for `Real.besselY 0` on `(0, 1]`:
`|Y_0(x) - (2 / π) * (log (x / 2) + γ)| ≤ C * x^2 * (1 + |log (x / 2)|)`. -/
theorem exists_abs_besselY_zero_sub_log_le :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |Real.besselY 0 x - (2 / Real.pi) * (Real.log (x / 2) + Real.eulerMascheroniConstant)| ≤
        C * x ^ 2 * (1 + |Real.log (x / 2)|) := by
  obtain ⟨CJ, hCJ, hJbd⟩ := exists_abs_besselJ_zero_sub_one_le
  refine ⟨(2 / π) * (1 + |eulerMascheroniConstant|) * CJ + 1 / π, by positivity,
    fun x hx0 hx1 ↦ ?_⟩
  rw [besselY_zero_eq_besselYNat hx0.le, besselYNat_of_pos 0 hx0, besselYSingularNat_zero,
    mul_zero, sub_zero, Nat.cast_zero]
  have hid :
      2 / π * (log (x / 2) + eulerMascheroniConstant) * besselJ 0 x -
        1 / π * besselYSeriesNat 0 x -
        2 / π * (log (x / 2) + eulerMascheroniConstant) =
      2 / π * (log (x / 2) + eulerMascheroniConstant) * (besselJ 0 x - 1) -
        1 / π * besselYSeriesNat 0 x := by ring
  rw [hid]
  have hterm1 : |2 / π * (log (x / 2) + eulerMascheroniConstant) * (besselJ 0 x - 1)| ≤
      (2 / π) * (1 + |eulerMascheroniConstant|) * CJ * x ^ 2 * (1 + |log (x / 2)|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
    calc 2 / π * |log (x / 2) + eulerMascheroniConstant| * |besselJ 0 x - 1|
        ≤ 2 / π * ((1 + |eulerMascheroniConstant|) * (1 + |log (x / 2)|)) * (CJ * x ^ 2) := by
          gcongr
          · exact abs_log_div_two_add_gamma_le x
          · exact hJbd x hx0 hx1
      _ = (2 / π) * (1 + |eulerMascheroniConstant|) * CJ * x ^ 2 * (1 + |log (x / 2)|) := by ring
  have hterm2 : |1 / π * besselYSeriesNat 0 x| ≤ 1 / π * x ^ 2 * (1 + |log (x / 2)|) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
    have h1 : 1 / π * |besselYSeriesNat 0 x| ≤ 1 / π * x ^ 2 :=
      mul_le_mul_of_nonneg_left (abs_besselYSeriesNat_zero_le hx0 hx1) (by positivity)
    exact h1.trans (le_mul_of_one_le_right (by positivity)
      (by linarith [abs_nonneg (log (x / 2))]))
  exact (abs_sub _ _).trans (by linarith [hterm1, hterm2])

/-- Small-argument remainder bound for `Real.besselY 1` on `(0, 1]`:
`|Y_1(x) + 2 / (π * x)| ≤ C * x * (1 + |log (x / 2)|)`. -/
theorem exists_abs_besselY_one_add_two_div_le :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |Real.besselY 1 x + 2 / (Real.pi * x)| ≤ C * x * (1 + |Real.log (x / 2)|) := by
  obtain ⟨CJ, hCJ, hJbd⟩ := exists_abs_besselJ_one_sub_half_le
  refine ⟨(2 / π) * (1 + |eulerMascheroniConstant|) * (CJ + 1 / 2) + 4 / (3 * π),
    by positivity, fun x hx0 hx1 ↦ ?_⟩
  rw [besselY_one_eq_besselYNat hx0.le, besselYNat_of_pos 1 hx0, Nat.cast_one]
  have hsing : besselYSingularNat 1 x = 2 / x := by
    rw [besselYSingularNat_def, Finset.sum_range_one]; simp [inv_div]
  have hid :
      2 / π * (log (x / 2) + eulerMascheroniConstant) * besselJ 1 x -
        1 / π * besselYSingularNat 1 x - 1 / π * besselYSeriesNat 1 x + 2 / (π * x) =
      2 / π * (log (x / 2) + eulerMascheroniConstant) * besselJ 1 x -
        1 / π * besselYSeriesNat 1 x := by rw [hsing]; ring
  rw [hid]
  have hJ1 : |besselJ 1 x| ≤ (CJ + 1 / 2) * x := by
    have h1 := hJbd x hx0 hx1
    have hx3 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
    have htri : |besselJ 1 x| ≤ |besselJ 1 x - x / 2| + |x / 2| := by
      calc |besselJ 1 x| = |(besselJ 1 x - x / 2) + x / 2| := by ring_nf
        _ ≤ |besselJ 1 x - x / 2| + |x / 2| := abs_add_le _ _
    rw [abs_of_pos (half_pos hx0)] at htri
    nlinarith
  have hterm1 : |2 / π * (log (x / 2) + eulerMascheroniConstant) * besselJ 1 x| ≤
      (2 / π) * (1 + |eulerMascheroniConstant|) * (CJ + 1 / 2) * x * (1 + |log (x / 2)|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
    calc 2 / π * |log (x / 2) + eulerMascheroniConstant| * |besselJ 1 x|
        ≤ 2 / π * ((1 + |eulerMascheroniConstant|) * (1 + |log (x / 2)|)) *
            ((CJ + 1 / 2) * x) := by gcongr; exact abs_log_div_two_add_gamma_le x
      _ = (2 / π) * (1 + |eulerMascheroniConstant|) * (CJ + 1 / 2) * x *
            (1 + |log (x / 2)|) := by ring
  have hterm2 : |1 / π * besselYSeriesNat 1 x| ≤ 4 / (3 * π) * x * (1 + |log (x / 2)|) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
    have h1 : 1 / π * |besselYSeriesNat 1 x| ≤ 4 / (3 * π) * x := by
      calc 1 / π * |besselYSeriesNat 1 x|
          ≤ 1 / π * ((4 / 3) * x) :=
            mul_le_mul_of_nonneg_left (abs_besselYSeriesNat_one_le hx0 hx1) (by positivity)
        _ = 4 / (3 * π) * x := by ring
    exact h1.trans (le_mul_of_one_le_right (by positivity)
      (by linarith [abs_nonneg (log (x / 2))]))
  exact (abs_sub _ _).trans (by linarith [hterm1, hterm2])

end Real

/-! ### Imaginary-axis identities (Carslaw & Jaeger) -/

namespace Complex

/-- Imaginary-axis identity `I_n(i x) = i^n J_n(x)` for `n : ℤ` and `0 < x`. -/
theorem besselI_I_mul_ofReal (n : ℤ) {x : ℝ} (hx : 0 < x) :
    Complex.besselI (n : ℂ) (Complex.I * (x : ℂ)) =
      Complex.I ^ n * (Real.besselJ (n : ℝ) x : ℂ) := by
  rw [besselI_def, Real.ofReal_besselJ_of_pos (n : ℝ) hx, show ((n : ℝ) : ℂ) = (n : ℂ) by
    push_cast; rfl, besselJ_def]
  dsimp only
  rw [cpow_intCast, cpow_intCast, show I * (x : ℂ) / 2 = I * ((x : ℂ) / 2) by ring, mul_zpow,
    show (I * ((x : ℂ) / 2)) ^ 2 = -(((x : ℂ) / 2) ^ 2) by rw [mul_pow, I_sq]; ring]
  ring

/-- Imaginary-axis identity `I_n(-i x) = (-i)^n J_n(x)` for `n : ℤ` and `0 < x`. -/
theorem besselI_neg_I_mul_ofReal (n : ℤ) {x : ℝ} (hx : 0 < x) :
    Complex.besselI (n : ℂ) (-Complex.I * (x : ℂ)) =
      (-Complex.I) ^ n * (Real.besselJ (n : ℝ) x : ℂ) := by
  rw [besselI_def, Real.ofReal_besselJ_of_pos (n : ℝ) hx, show ((n : ℝ) : ℂ) = (n : ℂ) by
    push_cast; rfl, besselJ_def]
  dsimp only
  rw [cpow_intCast, cpow_intCast, show -I * (x : ℂ) / 2 = (-I) * ((x : ℂ) / 2) by ring, mul_zpow,
    show (-I * ((x : ℂ) / 2)) ^ 2 = -(((x : ℂ) / 2) ^ 2) by rw [mul_pow, neg_sq, I_sq]; ring]
  ring

/-- Imaginary-axis identity for `K_n(i x)` on the upper imaginary ray `0 < x`. -/
theorem besselKSlit_I_mul_ofReal (n : ℤ) {x : ℝ} (hx : 0 < x) :
    Complex.besselKSlit (n : ℝ) (Complex.I * (x : ℂ)) =
      (Complex.I * Real.pi / 2) * Complex.exp (-Complex.I * Real.pi * n / 2) *
        (-(Real.besselJ (n : ℝ) x : ℂ) + Complex.I * (Real.besselY (n : ℝ) x : ℂ)) := by
  have him : 0 < (I * (x : ℂ)).im := by simp [hx]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [besselKSlit_eq_hankelH2_of_im_pos (n : ℝ) him,
    show -I * (I * (x : ℂ)) = (x : ℂ) by rw [← mul_assoc, neg_mul, I_mul_I]; ring,
    hankelH2_eq _ hx0, ← Real.ofReal_besselJ_of_pos (n : ℝ) hx,
    ← Real.ofReal_besselY_of_pos (n : ℝ) hx, show ((n : ℝ) : ℂ) = (n : ℂ) by push_cast; rfl]
  ring

/-- Imaginary-axis identity for `K_n(-i x)` on the lower imaginary ray `0 < x`. -/
theorem besselKSlit_neg_I_mul_ofReal (n : ℤ) {x : ℝ} (hx : 0 < x) :
    Complex.besselKSlit (n : ℝ) (-Complex.I * (x : ℂ)) =
      -(Complex.I * Real.pi / 2) * Complex.exp (Complex.I * Real.pi * n / 2) *
        (-(Real.besselJ (n : ℝ) x : ℂ) - Complex.I * (Real.besselY (n : ℝ) x : ℂ)) := by
  have him : (-I * (x : ℂ)).im < 0 := by simp [hx]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [besselKSlit_eq_hankelH1_of_im_neg (n : ℝ) him,
    show I * (-I * (x : ℂ)) = (x : ℂ) by rw [← mul_assoc, mul_neg, I_mul_I]; ring,
    hankelH1_eq _ hx0, ← Real.ofReal_besselJ_of_pos (n : ℝ) hx,
    ← Real.ofReal_besselY_of_pos (n : ℝ) hx, show ((n : ℝ) : ℂ) = (n : ℂ) by push_cast; rfl]
  ring

/-! ### Convergent logarithmic-power series and small-argument bounds on `slitPlane` -/

private lemma analyticOnNhd_besselK0Series : AnalyticOnNhd ℂ besselK0Series univ := by
  refine analyticOnNhd_univ_iff_differentiable.mpr fun z ↦ ?_
  have hsum : Summable fun k : ℕ ↦
      ((‖z‖ + 1) / 2) ^ 2 * ((((‖z‖ + 1) / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (((‖z‖ + 1) / 2) ^ 2)).mul_left _
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (besselK0SeriesTerm k) (ball 0 (‖z‖ + 1)) := fun k ↦ by
    change DifferentiableOn ℂ (fun w : ℂ ↦
      ((harmonic (k + 1) : ℂ) / (((k + 1).factorial : ℂ) ^ 2)) * (w / 2) ^ (2 * (k + 1))) _
    fun_prop
  exact (differentiableOn_tsum_of_summable_norm hsum hdiff isOpen_ball
    fun k _ hw ↦ norm_besselK0SeriesTerm_le k
      (by simpa using (mem_ball.mp hw).le)).differentiableAt (isOpen_ball.mem_nhds (by simp))

private lemma analyticOnNhd_besselK1Series : AnalyticOnNhd ℂ besselK1Series univ := by
  refine analyticOnNhd_univ_iff_differentiable.mpr fun z ↦ ?_
  have hsum : Summable fun k : ℕ ↦
      2 * ((‖z‖ + 1) / 2) * ((((‖z‖ + 1) / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (((‖z‖ + 1) / 2) ^ 2)).mul_left _
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (besselK1SeriesTerm k) (ball 0 (‖z‖ + 1)) := fun k ↦ by
    change DifferentiableOn ℂ (fun w : ℂ ↦
      (((harmonic k : ℂ) + (harmonic (k + 1) : ℂ)) /
        ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) * (w / 2) ^ (2 * k + 1)) _
    fun_prop
  exact (differentiableOn_tsum_of_summable_norm hsum hdiff isOpen_ball
    fun k _ hw ↦ norm_besselK1SeriesTerm_le k
      (by simpa using (mem_ball.mp hw).le)).differentiableAt (isOpen_ball.mem_nhds (by simp))

private lemma analyticOnNhd_log_div_two :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ log (z / 2)) slitPlane := fun z hz ↦
  AnalyticAt.comp (g := log) (f := fun w : ℂ ↦ w / 2)
    (analyticAt_clog (by simpa [slitPlane] using hz))
    (analyticAt_id.div analyticAt_const two_ne_zero)

private lemma eqOn_slitPlane_of_I_mul_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f slitPlane) (hg : AnalyticOnNhd ℂ g slitPlane)
    (hpos : ∀ x : ℝ, 0 < x → f (I * (x : ℂ)) = g (I * (x : ℂ))) :
    EqOn f g slitPlane := by
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected
      (by simp [mem_slitPlane_iff])).isConnected.isPreconnected
  have hI : I ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr one_ne_zero)
  have hre : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun m : ℕ ↦ I * ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] I) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul ((continuous_ofReal.tendsto 1).comp hre))
      (Eventually.of_forall fun m heq ↦ by
        have him := congrArg Complex.im heq
        simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add] at him
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hpre hI
    (htend.frequently (Frequently.of_forall fun m ↦ hpos _ (by positivity)))

/-- Convergent logarithmic-power series for `Complex.besselKSlit 0` on `Complex.slitPlane`. -/
theorem besselKSlit_zero_eq_series {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.besselKSlit 0 z =
      -(Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * Complex.besselI 0 z +
        ∑' k : ℕ, ((harmonic (k + 1) : ℂ) / (((k + 1).factorial : ℂ) ^ 2)) *
          (z / 2) ^ (2 * (k + 1)) := by
  change besselKSlit 0 z =
    -(log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 0 z + besselK0Series z
  have hanL : AnalyticOnNhd ℂ (besselKSlit 0) slitPlane := analyticOnNhd_besselKSlit 0
  have hanR : AnalyticOnNhd ℂ (fun w : ℂ ↦
      -(log (w / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 0 w +
        besselK0Series w) slitPlane := by
    have hI0 : AnalyticOnNhd ℂ (besselI (0 : ℂ)) slitPlane := by
      simpa using (analyticOnNhd_besselI_int 0).mono (subset_univ _)
    exact (((analyticOnNhd_log_div_two.add analyticOnNhd_const).neg).mul hI0).add
      (analyticOnNhd_besselK0Series.mono (subset_univ _))
  refine eqOn_slitPlane_of_I_mul_pos hanL hanR (fun x hx ↦ ?_) hz
  have hz0 : besselKSlit 0 (I * (x : ℂ)) =
      (I * Real.pi / 2) * (-(Real.besselJ 0 x : ℂ) + I * (Real.besselY 0 x : ℂ)) := by
    simpa using besselKSlit_I_mul_ofReal 0 hx
  have hI0 : besselI (0 : ℂ) (I * (x : ℂ)) = (Real.besselJ 0 x : ℂ) := by
    simpa using besselI_I_mul_ofReal 0 hx
  have hlog : log (I * (x : ℂ) / 2) = (Real.log (x / 2) : ℂ) + (Real.pi / 2 : ℂ) * I := by
    rw [show I * (x : ℂ) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      log_mul_ofReal (x / 2) (half_pos hx) I I_ne_zero, log_I]
  rw [hz0, hI0, hlog, besselK0Series_I_mul, Real.besselY_zero_eq_besselYNat hx.le,
    Real.besselYNat_of_pos 0 hx, Real.besselYSingularNat_zero]
  push_cast
  calc (I * (Real.pi : ℂ) / 2) * (-(Real.besselJ 0 x : ℂ) + I *
        ((2 : ℂ) / (Real.pi : ℂ) * ((Real.log (x / 2) : ℂ) +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.besselJ 0 x : ℂ) -
          (1 : ℂ) / (Real.pi : ℂ) * 0 -
          (1 : ℂ) / (Real.pi : ℂ) * (Real.besselYSeriesNat 0 x : ℂ)))
      = (I * I) * (Real.pi : ℂ) / 2 * ((2 : ℂ) / (Real.pi : ℂ) *
          ((Real.log (x / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ)) *
          (Real.besselJ 0 x : ℂ) -
          (1 : ℂ) / (Real.pi : ℂ) * (Real.besselYSeriesNat 0 x : ℂ)) -
        I * (Real.pi : ℂ) / 2 * (Real.besselJ 0 x : ℂ) := by ring
    _ = -((Real.log (x / 2) : ℂ) + (Real.pi / 2 : ℂ) * I +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.besselJ 0 x : ℂ) +
        (1 / 2 * (Real.besselYSeriesNat 0 x : ℂ)) := by
          rw [I_mul_I]; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-- Convergent logarithmic-power series for `Complex.besselKSlit 1` on `Complex.slitPlane`. -/
theorem besselKSlit_one_eq_series {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.besselKSlit 1 z =
      z⁻¹ + (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * Complex.besselI 1 z -
        (1 / 2 : ℂ) * ∑' k : ℕ, (((harmonic k : ℂ) + (harmonic (k + 1) : ℂ)) /
          ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) * (z / 2) ^ (2 * k + 1) := by
  change besselKSlit 1 z =
    z⁻¹ + (log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 1 z -
      (1 / 2 : ℂ) * besselK1Series z
  have hanL : AnalyticOnNhd ℂ (besselKSlit 1) slitPlane := analyticOnNhd_besselKSlit 1
  have hanR : AnalyticOnNhd ℂ (fun w : ℂ ↦
      w⁻¹ + (log (w / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 1 w -
        (1 / 2 : ℂ) * besselK1Series w) slitPlane := by
    have hinv : AnalyticOnNhd ℂ (fun w : ℂ ↦ w⁻¹) slitPlane := fun w hw ↦
      analyticAt_id.inv (slitPlane_ne_zero hw)
    have hI1 : AnalyticOnNhd ℂ (besselI (1 : ℂ)) slitPlane := by
      simpa using (analyticOnNhd_besselI_int 1).mono (subset_univ _)
    exact (hinv.add ((analyticOnNhd_log_div_two.add analyticOnNhd_const).mul hI1)).sub
      (analyticOnNhd_const.mul (analyticOnNhd_besselK1Series.mono (subset_univ _)))
  refine eqOn_slitPlane_of_I_mul_pos hanL hanR (fun x hx ↦ ?_) hz
  have hz1 : besselKSlit 1 (I * (x : ℂ)) =
      ((Real.pi : ℂ) / 2) * (-(Real.besselJ 1 x : ℂ) + I * (Real.besselY 1 x : ℂ)) := by
    have h := besselKSlit_I_mul_ofReal 1 hx
    have hexp : exp (-I * (Real.pi : ℂ) / 2) = -I := by
      rw [show -I * (Real.pi : ℂ) / 2 = -((Real.pi : ℂ) / 2 * I) by ring, exp_neg,
        exp_pi_div_two_mul_I, inv_I]
    simp only [Int.cast_one, mul_one] at h
    rw [h, hexp]
    calc (I * (Real.pi : ℂ) / 2) * (-I) *
          (-(Real.besselJ 1 x : ℂ) + I * (Real.besselY 1 x : ℂ))
        = -(I * I) * ((Real.pi : ℂ) / 2) *
            (-(Real.besselJ 1 x : ℂ) + I * (Real.besselY 1 x : ℂ)) := by ring
      _ = ((Real.pi : ℂ) / 2) * (-(Real.besselJ 1 x : ℂ) + I * (Real.besselY 1 x : ℂ)) := by
            rw [I_mul_I]; ring
  have hI1 : besselI (1 : ℂ) (I * (x : ℂ)) = I * (Real.besselJ 1 x : ℂ) := by
    simpa using besselI_I_mul_ofReal 1 hx
  have hlog : log (I * (x : ℂ) / 2) = (Real.log (x / 2) : ℂ) + (Real.pi / 2 : ℂ) * I := by
    rw [show I * (x : ℂ) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring,
      log_mul_ofReal (x / 2) (half_pos hx) I I_ne_zero, log_I]
  have hsing : Real.besselYSingularNat 1 x = 2 / x := by
    rw [Real.besselYSingularNat_def, Finset.sum_range_one]; simp [inv_div]
  have hinv : (I * (x : ℂ))⁻¹ = -I / (x : ℂ) := by rw [mul_inv, inv_I]; ring
  rw [hz1, hI1, hlog, hinv, besselK1Series_I_mul, Real.besselY_one_eq_besselYNat hx.le,
    Real.besselYNat_of_pos 1 hx, hsing]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  calc ((Real.pi : ℂ) / 2) * (-(Real.besselJ 1 x : ℂ) + I *
        ((2 : ℂ) / (Real.pi : ℂ) * ((Real.log (x / 2) : ℂ) +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.besselJ 1 x : ℂ) -
          (1 : ℂ) / (Real.pi : ℂ) * (2 / (x : ℂ)) -
          (1 : ℂ) / (Real.pi : ℂ) * (Real.besselYSeriesNat 1 x : ℂ)))
      = -(Real.pi : ℂ) / 2 * (Real.besselJ 1 x : ℂ) +
        I * ((Real.log (x / 2) : ℂ) + (Real.eulerMascheroniConstant : ℂ)) *
          (Real.besselJ 1 x : ℂ) - I / (x : ℂ) -
        (1 / 2 : ℂ) * (I * (Real.besselYSeriesNat 1 x : ℂ)) := by
          field_simp [hpi, hxC]; ring
    _ = -I / (x : ℂ) + ((Real.log (x / 2) : ℂ) + (Real.pi / 2 : ℂ) * I +
          (Real.eulerMascheroniConstant : ℂ)) * (I * (Real.besselJ 1 x : ℂ)) -
        (1 / 2 : ℂ) * (I * (Real.besselYSeriesNat 1 x : ℂ)) := by
          have hI2 : ((Real.pi / 2 : ℂ) * I) * (I * (Real.besselJ 1 x : ℂ)) =
              -(Real.pi : ℂ) / 2 * (Real.besselJ 1 x : ℂ) := by
            calc ((Real.pi / 2 : ℂ) * I) * (I * (Real.besselJ 1 x : ℂ))
                = (Real.pi : ℂ) / 2 * (I * I) * (Real.besselJ 1 x : ℂ) := by ring
              _ = -(Real.pi : ℂ) / 2 * (Real.besselJ 1 x : ℂ) := by rw [I_mul_I]; ring
          linear_combination -hI2

private lemma norm_besselI_zero_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselI 0 z - 1‖ ≤ (1 / 3 : ℝ) * ‖z‖ ^ 2 := by
  let f : ℕ → ℂ := fun j ↦ (z / 2) ^ (2 * j + 0) / (j.factorial * (j + 0).factorial)
  have hsum : HasSum (fun k : ℕ ↦ f (k + 1)) (besselI 0 z - 1) := by
    have h0 : f 0 = 1 := by simp [f]
    simpa [f, Finset.sum_range_one, h0] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_besselI_natCast 0 z)
  have hle := norm_tsum_le_of_le_mul_quarter_pow (f := fun k ↦ f (k + 1)) (c := ‖z‖ ^ 2 / 4)
    fun k ↦ by
    have hpow : ‖(z / 2) ^ (2 * (k + 1) + 0)‖ = (‖z‖ ^ 2 / 4) * ((‖z‖ / 2) ^ 2) ^ k := by
      rw [add_zero, norm_pow, norm_div, norm_ofNat, mul_add, pow_add, pow_mul]; ring
    have hsq : (‖z‖ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
    have hfac : (1 : ℝ) ≤ ((k + 1).factorial * (k + 1 + 0).factorial : ℝ) := by
      have h1 : 1 ≤ (k + 1).factorial := Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
      exact_mod_cast Nat.mul_le_mul h1 h1
    dsimp only [f]
    rw [norm_div, norm_mul, norm_natCast, hpow]
    exact (div_le_self (by positivity) hfac).trans (by gcongr)
  rw [hsum.tsum_eq] at hle
  linarith

private lemma norm_besselI_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselI 1 z‖ ≤ (2 / 3 : ℝ) * ‖z‖ := by
  let f : ℕ → ℂ := fun j ↦ (z / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial)
  have hsum : HasSum f (besselI 1 z) := by simpa [f] using hasSum_besselI_natCast 1 z
  have hle := norm_tsum_le_of_le_mul_quarter_pow (f := f) (c := ‖z‖ / 2) fun k ↦ by
    have hpow : ‖(z / 2) ^ (2 * k + 1)‖ = (‖z‖ / 2) * ((‖z‖ / 2) ^ 2) ^ k := by
      rw [norm_pow, norm_div, norm_ofNat, pow_add, pow_one, pow_mul]; ring
    have hsq : (‖z‖ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
    have hfac : (1 : ℝ) ≤ (k.factorial * (k + 1).factorial : ℝ) := by
      have h1 : 1 ≤ k.factorial := Nat.succ_le_of_lt (Nat.factorial_pos k)
      have h2 : 1 ≤ (k + 1).factorial := Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
      exact_mod_cast Nat.mul_le_mul h1 h2
    dsimp only [f]
    rw [norm_div, norm_mul, norm_natCast, norm_natCast, hpow]
    exact (div_le_self (by positivity) hfac).trans (by gcongr)
  rw [hsum.tsum_eq] at hle
  linarith

private lemma norm_log_div_two_add_gamma_le (z : ℂ) :
    ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ ≤
      (1 + |Real.eulerMascheroniConstant|) * (1 + ‖log (z / 2)‖) := by
  have h1 := norm_add_le (log (z / 2)) (Real.eulerMascheroniConstant : ℂ)
  rw [norm_real, Real.norm_eq_abs] at h1
  nlinarith [norm_nonneg (log (z / 2)), abs_nonneg Real.eulerMascheroniConstant]

/-- Small-argument remainder bound for `Complex.besselKSlit 0` on `{z ∈ slitPlane | ‖z‖ ≤ 1}`. -/
theorem exists_norm_besselKSlit_zero_add_log_le :
    ∃ C > 0, ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1 →
      ‖Complex.besselKSlit 0 z + (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ))‖ ≤
        C * ‖z‖ ^ 2 * (1 + ‖Complex.log (z / 2)‖) := by
  refine ⟨(1 + |Real.eulerMascheroniConstant|) / 3 + 1 / 3, by positivity, fun z hz hz1 ↦ ?_⟩
  have hser := besselKSlit_zero_eq_series hz
  change besselKSlit 0 z =
    -(log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 0 z + besselK0Series z at hser
  have hid : besselKSlit 0 z + (log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) =
      -(log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * (besselI 0 z - 1) +
        besselK0Series z := by rw [hser]; ring
  rw [hid]
  have hterm1 : ‖-(log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * (besselI 0 z - 1)‖ ≤
      ((1 + |Real.eulerMascheroniConstant|) / 3) * ‖z‖ ^ 2 * (1 + ‖log (z / 2)‖) := by
    rw [norm_mul, norm_neg]
    calc ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ * ‖besselI 0 z - 1‖
        ≤ ((1 + |Real.eulerMascheroniConstant|) * (1 + ‖log (z / 2)‖)) *
            ((1 / 3 : ℝ) * ‖z‖ ^ 2) :=
          mul_le_mul (norm_log_div_two_add_gamma_le z) (norm_besselI_zero_sub_one_le hz1)
            (norm_nonneg _) (by positivity)
      _ = ((1 + |Real.eulerMascheroniConstant|) / 3) * ‖z‖ ^ 2 * (1 + ‖log (z / 2)‖) := by ring
  have hterm2 : ‖besselK0Series z‖ ≤ (1 / 3 : ℝ) * ‖z‖ ^ 2 * (1 + ‖log (z / 2)‖) :=
    (norm_besselK0Series_le hz1).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (log (z / 2))]))
  exact (norm_add_le _ _).trans (by linarith)

/-- Small-argument remainder bound for `z * Complex.besselKSlit 1 z - 1` on
`{z ∈ slitPlane | ‖z‖ ≤ 1}`. -/
theorem exists_norm_mul_besselKSlit_one_sub_one_le :
    ∃ C > 0, ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1 →
      ‖z * Complex.besselKSlit 1 z - 1‖ ≤ C * ‖z‖ ^ 2 * (1 + ‖Complex.log (z / 2)‖) := by
  refine ⟨2 / 3 * (1 + |Real.eulerMascheroniConstant|) + 2 / 3, by positivity, fun z hz hz1 ↦ ?_⟩
  have hser := besselKSlit_one_eq_series hz
  change besselKSlit 1 z =
    z⁻¹ + (log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 1 z -
      (1 / 2 : ℂ) * besselK1Series z at hser
  have hid : z * besselKSlit 1 z - 1 =
      z * (log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 1 z -
        (z / 2) * besselK1Series z := by
    rw [hser, mul_sub, mul_add, mul_inv_cancel₀ (slitPlane_ne_zero hz)]; ring
  rw [hid]
  have hterm1 : ‖z * (log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) * besselI 1 z‖ ≤
      2 / 3 * (1 + |Real.eulerMascheroniConstant|) * ‖z‖ ^ 2 * (1 + ‖log (z / 2)‖) := by
    rw [norm_mul, norm_mul]
    calc ‖z‖ * ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ * ‖besselI 1 z‖
        ≤ ‖z‖ * ((1 + |Real.eulerMascheroniConstant|) * (1 + ‖log (z / 2)‖)) *
            ((2 / 3 : ℝ) * ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_log_div_two_add_gamma_le z) (norm_nonneg _))
            (norm_besselI_one_le hz1) (norm_nonneg _) (by positivity)
      _ = 2 / 3 * (1 + |Real.eulerMascheroniConstant|) * ‖z‖ ^ 2 * (1 + ‖log (z / 2)‖) := by ring
  have hterm2 : ‖(z / 2) * besselK1Series z‖ ≤
      (2 / 3 : ℝ) * ‖z‖ ^ 2 * (1 + ‖log (z / 2)‖) := by
    rw [norm_mul, norm_div, norm_ofNat]
    have h1 : (‖z‖ / 2) * ‖besselK1Series z‖ ≤ (2 / 3 : ℝ) * ‖z‖ ^ 2 := by
      calc (‖z‖ / 2) * ‖besselK1Series z‖ ≤ (‖z‖ / 2) * ((4 / 3 : ℝ) * ‖z‖) := by
            gcongr; exact norm_besselK1Series_le hz1
        _ = (2 / 3 : ℝ) * ‖z‖ ^ 2 := by ring
    exact h1.trans (le_mul_of_one_le_right (by positivity)
      (by linarith [norm_nonneg (log (z / 2))]))
  exact (norm_sub_le _ _).trans (by linarith)

end Complex

namespace Real

/-- Real small-argument singular bound for `Real.besselK 1` on `(0, 1]`:
`|x * K_1(x) - 1| ≤ C * x^2 * (1 + |log (x / 2)|)`. -/
theorem exists_abs_mul_besselK_one_sub_one_le :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |x * Real.besselK 1 x - 1| ≤ C * x ^ 2 * (1 + |Real.log (x / 2)|) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mul_besselKSlit_one_sub_one_le
  refine ⟨C, hC, fun x hx0 hx1 ↦ ?_⟩
  have h := hbd (x : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx0)
    (by simpa [Complex.norm_real, abs_of_pos hx0] using hx1)
  have hK : Complex.besselKSlit 1 (x : ℂ) = (Real.besselK 1 x : ℂ) := by
    rw [Complex.besselKSlit_of_re_pos 1 (by simpa using hx0), Complex.besselK_ofReal]
  have hlog : Complex.log ((x : ℂ) / 2) = (Real.log (x / 2) : ℂ) := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity)]
  rw [hK, hlog, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at h
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using h

end Real

/-! ### Watson integral representation and uniform right-half-plane ratio bound -/

namespace Complex

private def watsonIntegrand0 (z : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) * (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))

private def watsonIntegrand1 (z : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) * (1 + (u : ℂ) / z) *
    (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))

private lemma one_le_re_one_add_div_two_mul {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ (1 + (u : ℂ) / (2 * z)).re := by
  have h2z : 0 < (2 * z).re := by simp [hz]
  have hinv : 0 ≤ ((u : ℂ) / (2 * z)).re := by
    rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
    exact mul_nonneg hu (div_nonneg h2z.le (normSq_nonneg _))
  simpa using add_le_add_left hinv 1

private lemma one_add_div_two_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 ≤ u) :
    1 + (u : ℂ) / (2 * z) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by linarith [one_le_re_one_add_div_two_mul hz hu]))

private lemma norm_one_add_div_two_mul_cpow_le_one {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 ≤ u)
    {α : ℝ} (hα : α ≤ 0) :
    ‖(1 + (u : ℂ) / (2 * z)) ^ (α : ℂ)‖ ≤ 1 := by
  have hre := one_le_re_one_add_div_two_mul hz hu
  have hne : 1 + (u : ℂ) / (2 * z) ≠ 0 :=
    slitPlane_ne_zero (one_add_div_two_mul_mem_slitPlane hz hu)
  rw [norm_cpow_of_ne_zero hne, ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos (hre.trans (re_le_norm _)) hα

private lemma integrableOn_exp_neg_mul_rpow {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).congr_fun
    (fun u _ ↦ ?_) measurableSet_Ioi
  simp [add_sub_cancel_right]

private lemma norm_ofReal_cpow_neg_half {u : ℝ} (hu : 0 < u) :
    ‖(Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ))‖ = Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hu.le,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]

private lemma rpow_neg_half_mul_self {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * u = u ^ (1 / 2 : ℝ) := by
  calc u ^ (-(1 / 2 : ℝ)) * u = u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = u ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hu _ _).symm
    _ = u ^ (1 / 2 : ℝ) := by norm_num

private lemma rpow_neg_half_mul_sq {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * u ^ 2 = u ^ (3 / 2 : ℝ) := by
  calc u ^ (-(1 / 2 : ℝ)) * u ^ 2 = u ^ (-(1 / 2 : ℝ)) * u ^ (2 : ℝ) := by
        rw [Real.rpow_two]
    _ = u ^ (-(1 / 2 : ℝ) + 2) := (Real.rpow_add hu _ _).symm
    _ = u ^ (3 / 2 : ℝ) := by norm_num

private lemma continuousOn_ofReal_cpow_neg_half :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-(1 / 2 : ℂ))) (Ioi 0) :=
  fun u (hu : 0 < u) ↦ ContinuousAt.continuousWithinAt
    (ContinuousAt.comp (g := fun ζ : ℂ ↦ ζ ^ (-(1 / 2 : ℂ))) (f := ofReal)
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)) continuous_ofReal.continuousAt)

private lemma aesm_exp_neg_mul_cpow_neg_half :
    AEStronglyMeasurable (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  (by fun_prop : Continuous fun u : ℝ ↦ (Real.exp (-u) : ℂ)).aestronglyMeasurable.mul
    (continuousOn_ofReal_cpow_neg_half.aestronglyMeasurable measurableSet_Ioi)

private lemma continuousOn_one_add_div_two_mul_cpow {z : ℂ} (hz : 0 < z.re) (α : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (1 + (u : ℂ) / (2 * z)) ^ α) (Ioi 0) :=
  fun u (hu : 0 < u) ↦ ContinuousAt.continuousWithinAt
    (ContinuousAt.comp (g := fun ζ : ℂ ↦ ζ ^ α) (f := fun t : ℝ ↦ 1 + (t : ℂ) / (2 * z))
      (continuousAt_cpow_const (one_add_div_two_mul_mem_slitPlane hz hu.le))
      (by fun_prop))

private lemma integrableOn_watsonIntegrand0 {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (watsonIntegrand0 z) (Ioi 0) := by
  have hcont : ContinuousOn (watsonIntegrand0 z) (Ioi 0) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ (Real.exp (-u) : ℂ)).continuousOn.mul
      continuousOn_ofReal_cpow_neg_half).mul (continuousOn_one_add_div_two_mul_cpow hz _)
  refine (integrableOn_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (by norm_num)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  dsimp only [watsonIntegrand0]
  rw [norm_mul, norm_ofReal_cpow_neg_half hu]
  refine mul_le_of_le_one_right (by positivity) ?_
  simpa using norm_one_add_div_two_mul_cpow_le_one hz hu.le (α := -(1 / 2 : ℝ)) (by norm_num)

private lemma integrableOn_watsonIntegrand1 {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (watsonIntegrand1 z) (Ioi 0) := by
  have hcont : ContinuousOn (watsonIntegrand1 z) (Ioi 0) :=
    (((by fun_prop : Continuous fun u : ℝ ↦ (Real.exp (-u) : ℂ)).continuousOn.mul
      continuousOn_ofReal_cpow_neg_half).mul
      (by fun_prop : Continuous fun u : ℝ ↦ 1 + (u : ℂ) / z).continuousOn).mul
      (continuousOn_one_add_div_two_mul_cpow hz _)
  have hbound : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) +
      ‖z‖⁻¹ * (Real.exp (-u) * u ^ (1 / 2 : ℝ))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (by norm_num)).add
      ((integrableOn_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (by norm_num)).const_mul ‖z‖⁻¹)
  refine hbound.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hlin : ‖1 + (u : ℂ) / z‖ ≤ 1 + u * ‖z‖⁻¹ := by
    calc ‖1 + (u : ℂ) / z‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) / z‖ := norm_add_le _ _
      _ = 1 + u * ‖z‖⁻¹ := by
          rw [norm_one, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hu, div_eq_mul_inv]
  have hcp' : ‖(1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))‖ ≤ 1 := by
    simpa [show (-(1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring] using
      norm_one_add_div_two_mul_cpow_le_one hz hu.le (α := -(1 / 2 : ℝ)) (by norm_num)
  dsimp only [watsonIntegrand1]
  rw [norm_mul, norm_mul, norm_ofReal_cpow_neg_half hu]
  calc Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * ‖1 + (u : ℂ) / z‖ *
        ‖(1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))‖
      ≤ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (1 + u * ‖z‖⁻¹) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) hcp' (norm_nonneg _)
          (by positivity)
    _ = Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) + ‖z‖⁻¹ * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) := by
        rw [← rpow_neg_half_mul_self hu]; ring

private lemma aesm_one_add_div_two_mul_cpow (w : ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (1 + (u : ℂ) / (2 * w)) ^ (-(1 / 2 : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  by_cases hw0 : w = 0
  · suffices AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioi (0 : ℝ))) by
      simpa [hw0] using this
    exact aestronglyMeasurable_const
  · refine (Measurable.pow_const ?_ _).aemeasurable.aestronglyMeasurable
    exact (by fun_prop : Continuous fun u : ℝ ↦ 1 + (u : ℂ) / (2 * w)).measurable

private lemma hasDerivAt_one_add_div_two_mul {w : ℂ} (hw : w ≠ 0) (u : ℝ) :
    HasDerivAt (fun ζ : ℂ ↦ 1 + (u : ℂ) / (2 * ζ)) (-(u : ℂ) / (2 * w ^ 2)) w := by
  have h2 : HasDerivAt (fun ζ : ℂ ↦ 2 * ζ) 2 w :=
    (hasDerivAt_id' w).const_mul 2 |>.congr_deriv (by ring)
  have hinv : HasDerivAt (fun ζ : ℂ ↦ (2 * ζ)⁻¹) (-2 / (2 * w) ^ 2) w :=
    h2.inv (mul_ne_zero two_ne_zero hw)
  refine ((hinv.const_mul (u : ℂ)).const_add 1).congr_of_eventuallyEq
    (Eventually.of_forall fun ζ ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
  field_simp [hw]

private lemma differentiableOn_watsonIntegral0 :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ u in Ioi (0 : ℝ), watsonIntegrand0 z u)
      {z : ℂ | 0 < z.re} := by
  intro z (hz : 0 < z.re)
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
      (((u : ℂ) / (4 * w ^ 2)) * (1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ)))
  let bound : ℝ → ℝ := fun u ↦ (1 / z.re ^ 2) * (Real.exp (-u) * u ^ (1 / 2 : ℝ))
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (0 : ℝ))) :=
    (((by fun_prop : Continuous fun u : ℝ ↦ (Real.exp (-u) : ℂ)).continuousOn.mul
      continuousOn_ofReal_cpow_neg_half).mul
      ((by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) / (4 * z ^ 2)).continuousOn.mul
        (continuousOn_one_add_div_two_mul_cpow hz _))).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (by norm_num)).const_mul _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := {w : ℂ | z.re / 2 < w.re})
    (F := watsonIntegrand0) (F' := F') (bound := bound)
    ((isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz))
    (Eventually.of_forall fun w ↦
      aesm_exp_neg_mul_cpow_neg_half.mul (aesm_one_add_div_two_mul_cpow w))
    (integrableOn_watsonIntegrand0 hz) hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      intro w (hw : z.re / 2 < w.re)
      have hw0 : 0 < w.re := lt_trans (half_pos hz) hw
      have hwn : z.re / 2 ≤ ‖w‖ := hw.le.trans (re_le_norm w)
      have hcp' : ‖(1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ))‖ ≤ 1 := by
        simpa [show (-(3 / 2 : ℝ) : ℂ) = -(3 / 2 : ℂ) by push_cast; ring] using
          norm_one_add_div_two_mul_cpow_le_one hw0 hu.le (α := -(3 / 2 : ℝ)) (by norm_num)
      have hwsq : z.re ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith
      dsimp only [F', bound]
      rw [norm_mul, norm_ofReal_cpow_neg_half hu, norm_mul, norm_div, norm_mul,
        norm_ofNat, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hu]
      calc Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) *
            (u / (4 * ‖w‖ ^ 2) * ‖(1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ))‖)
          ≤ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (u / z.re ^ 2 * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_left hu.le
              (by positivity) hwsq) hcp' (norm_nonneg _) (by positivity)) (by positivity)
        _ = (1 / z.re ^ 2) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) := by
            rw [← rpow_neg_half_mul_self hu]; ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      intro w (hw : z.re / 2 < w.re)
      have hw0 : 0 < w.re := lt_trans (half_pos hz) hw
      have hne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw0
      change HasDerivAt (fun ζ : ℂ ↦
        (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
          (1 + (u : ℂ) / (2 * ζ)) ^ (-(1 / 2 : ℂ))) (F' w u) w
      have hcp := (hasDerivAt_one_add_div_two_mul hne u).cpow_const (c := -(1 / 2 : ℂ))
        (one_add_div_two_mul_mem_slitPlane hw0 hu.le)
      refine (hcp.const_mul ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)))).congr_deriv ?_
      dsimp only [F']; rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by ring]; ring)).2
  exact hd.differentiableAt.differentiableWithinAt

private lemma differentiableOn_watsonIntegral1 :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ u in Ioi (0 : ℝ), watsonIntegrand1 z u)
      {z : ℂ | 0 < z.re} := by
  intro z (hz : 0 < z.re)
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((-(u : ℂ) / w ^ 2) * (1 + (u : ℂ) / (2 * w)) ^ (-(1 / 2 : ℂ)) +
        (1 + (u : ℂ) / w) * ((u : ℂ) / (4 * w ^ 2)) *
          (1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ)))
  let bound : ℝ → ℝ := fun u ↦
    (5 / z.re ^ 2) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) +
      (2 / z.re ^ 3) * (Real.exp (-u) * u ^ (3 / 2 : ℝ))
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (0 : ℝ))) :=
    (((by fun_prop : Continuous fun u : ℝ ↦ (Real.exp (-u) : ℂ)).continuousOn.mul
      continuousOn_ofReal_cpow_neg_half).mul
      (((by fun_prop : Continuous fun u : ℝ ↦ -(u : ℂ) / z ^ 2).continuousOn.mul
        (continuousOn_one_add_div_two_mul_cpow hz _)).add
        ((by fun_prop : Continuous fun u : ℝ ↦
          (1 + (u : ℂ) / z) * ((u : ℂ) / (4 * z ^ 2))).continuousOn.mul
          (continuousOn_one_add_div_two_mul_cpow hz _)))).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    ((integrableOn_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (by norm_num)).const_mul _).add
      ((integrableOn_exp_neg_mul_rpow (s := (3 / 2 : ℝ)) (by norm_num)).const_mul _)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := {w : ℂ | z.re / 2 < w.re})
    (F := watsonIntegrand1) (F' := F') (bound := bound)
    ((isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz))
    (Eventually.of_forall fun w ↦ by
      have h3 : AEStronglyMeasurable (fun u : ℝ ↦ 1 + (u : ℂ) / w)
          (volume.restrict (Ioi (0 : ℝ))) := by
        by_cases hw0 : w = 0
        · suffices AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioi (0 : ℝ))) by
            simpa [hw0] using this
          exact aestronglyMeasurable_const
        · exact (by fun_prop : Continuous fun u : ℝ ↦ 1 + (u : ℂ) / w).aestronglyMeasurable
      exact (aesm_exp_neg_mul_cpow_neg_half.mul h3).mul (aesm_one_add_div_two_mul_cpow w))
    (integrableOn_watsonIntegrand1 hz) hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      intro w (hw : z.re / 2 < w.re)
      have hw0 : 0 < w.re := lt_trans (half_pos hz) hw
      have hwn : z.re / 2 < ‖w‖ := hw.trans_le (re_le_norm w)
      have hcp1 : ‖(1 + (u : ℂ) / (2 * w)) ^ (-(1 / 2 : ℂ))‖ ≤ 1 := by
        simpa [show (-(1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring] using
          norm_one_add_div_two_mul_cpow_le_one hw0 hu.le (α := -(1 / 2 : ℝ)) (by norm_num)
      have hcp3 : ‖(1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ))‖ ≤ 1 := by
        simpa [show (-(3 / 2 : ℝ) : ℂ) = -(3 / 2 : ℂ) by push_cast; ring] using
          norm_one_add_div_two_mul_cpow_le_one hw0 hu.le (α := -(3 / 2 : ℝ)) (by norm_num)
      have hwsq : z.re ^ 2 / 4 ≤ ‖w‖ ^ 2 := by nlinarith
      have hlin : ‖1 + (u : ℂ) / w‖ ≤ 1 + 2 * u / z.re := by
        have hdiv : u / ‖w‖ ≤ 2 * u / z.re := by
          rw [show 2 * u / z.re = u / (z.re / 2) by ring]
          exact div_le_div_of_nonneg_left hu.le (half_pos hz) hwn.le
        calc ‖1 + (u : ℂ) / w‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) / w‖ := norm_add_le _ _
          _ = 1 + u / ‖w‖ := by
              rw [norm_one, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hu]
          _ ≤ 1 + 2 * u / z.re := by linarith
      have htermA : ‖-(u : ℂ) / w ^ 2 * (1 + (u : ℂ) / (2 * w)) ^ (-(1 / 2 : ℂ))‖ ≤
          4 * u / z.re ^ 2 := by
        rw [norm_mul, norm_div, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hu]
        have hd1 : u / ‖w‖ ^ 2 ≤ 4 * u / z.re ^ 2 := by
          rw [show 4 * u / z.re ^ 2 = u / (z.re ^ 2 / 4) by ring]
          exact div_le_div_of_nonneg_left hu.le (by positivity) hwsq
        exact (mul_le_mul hd1 hcp1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have htermB : ‖(1 + (u : ℂ) / w) * ((u : ℂ) / (4 * w ^ 2)) *
          (1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ))‖ ≤ u / z.re ^ 2 + 2 * u ^ 2 / z.re ^ 3 := by
        rw [norm_mul, norm_mul, norm_div, norm_mul, norm_ofNat, norm_pow,
          norm_real, Real.norm_eq_abs, abs_of_pos hu]
        have hd2 : u / (4 * ‖w‖ ^ 2) ≤ u / z.re ^ 2 :=
          div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)
        calc ‖1 + (u : ℂ) / w‖ * (u / (4 * ‖w‖ ^ 2)) *
              ‖(1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ))‖
            ≤ (1 + 2 * u / z.re) * (u / z.re ^ 2) * 1 :=
              mul_le_mul (mul_le_mul hlin hd2 (by positivity) (by positivity)) hcp3
                (norm_nonneg _) (by positivity)
          _ = u / z.re ^ 2 + 2 * u ^ 2 / z.re ^ 3 := by ring
      dsimp only [F', bound]
      rw [norm_mul, norm_ofReal_cpow_neg_half hu]
      calc Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) *
            ‖-(u : ℂ) / w ^ 2 * (1 + (u : ℂ) / (2 * w)) ^ (-(1 / 2 : ℂ)) +
              (1 + (u : ℂ) / w) * ((u : ℂ) / (4 * w ^ 2)) *
                (1 + (u : ℂ) / (2 * w)) ^ (-(3 / 2 : ℂ))‖
          ≤ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) *
              ((4 * u / z.re ^ 2) + (u / z.re ^ 2 + 2 * u ^ 2 / z.re ^ 3)) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add htermA htermB))
              (by positivity)
        _ = (5 / z.re ^ 2) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) +
              (2 / z.re ^ 3) * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
            rw [← rpow_neg_half_mul_self hu, ← rpow_neg_half_mul_sq hu]; ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      intro w (hw : z.re / 2 < w.re)
      have hw0 : 0 < w.re := lt_trans (half_pos hz) hw
      have hne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw0
      change HasDerivAt (fun ζ : ℂ ↦
        (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) * (1 + (u : ℂ) / ζ) *
          (1 + (u : ℂ) / (2 * ζ)) ^ (-(1 / 2 : ℂ))) (F' w u) w
      have h1 : HasDerivAt (fun ζ : ℂ ↦ 1 + (u : ℂ) / ζ) (-(u : ℂ) / w ^ 2) w :=
        (((hasDerivAt_id' w).inv hne).const_mul (u : ℂ) |>.const_add 1).congr_of_eventuallyEq
          (Eventually.of_forall fun ζ ↦ by simp [div_eq_mul_inv]) |>.congr_deriv (by ring)
      have hcp := (hasDerivAt_one_add_div_two_mul hne u).cpow_const (c := -(1 / 2 : ℂ))
        (one_add_div_two_mul_mem_slitPlane hw0 hu.le)
      have hprod := (h1.mul hcp).const_mul ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)))
      refine (hprod.congr_of_eventuallyEq
        (Eventually.of_forall fun ζ ↦ by simp only [Pi.mul_apply]; ring)).congr_deriv ?_
      dsimp only [F']; rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by ring]; ring)).2
  exact hd.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_watsonPrefactor :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (Real.pi / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z))
      {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ ?_) hopen
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hre : 0 < ((Real.pi : ℂ) / (2 * z)).re := by
    rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
    exact mul_pos Real.pi_pos
      (div_pos (by simp [hz]) (normSq_pos.mpr (mul_ne_zero two_ne_zero hne)))
  have hmem : (Real.pi : ℂ) / (2 * z) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre)
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi / (2 * w)) ^ (1 / 2 : ℂ)) z :=
    (((hasDerivAt_id z).const_mul 2 |>.inv (mul_ne_zero two_ne_zero hne)).const_mul
      (Real.pi : ℂ) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv])).cpow_const hmem |>.differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ exp (-w)) z :=
    (hasDerivAt_neg z).cexp.differentiableAt
  exact (h1.mul h2).differentiableWithinAt

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hre_tend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp (by
        simpa using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat))
      (Eventually.of_forall fun n heq ↦ by
        have hre := congrArg re heq
        simp only [ofReal_re, one_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) (hre_tend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

private lemma watson_real_integral_sub {x : ℝ} (hx : 0 < x) :
    (fun t : ℝ ↦ x * (Real.cosh t - 1)) '' Ioi 0 = Ioi 0 ∧
      InjOn (fun t : ℝ ↦ x * (Real.cosh t - 1)) (Ioi 0) ∧
      ∀ t ∈ Ioi 0,
        HasDerivWithinAt (fun s : ℝ ↦ x * (Real.cosh s - 1)) (x * Real.sinh t) (Ioi 0) t := by
  refine ⟨?_, ?_, fun t _ ↦ (((Real.hasDerivAt_cosh t).sub_const 1).const_mul x).hasDerivWithinAt⟩
  · ext u
    constructor
    · rintro ⟨t, (ht : 0 < t), rfl⟩
      exact mul_pos hx (sub_pos.mpr (Real.one_lt_cosh.mpr ht.ne'))
    · intro (hu : 0 < u)
      have h1 : 1 < 1 + u / x := by linarith [div_pos hu hx]
      refine ⟨Real.arcosh (1 + u / x), Real.arcosh_pos h1, ?_⟩
      dsimp only; rw [Real.cosh_arcosh h1.le]; field_simp [hx.ne']; ring
  · intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) heq
    have hcosh : Real.cosh t₁ = Real.cosh t₂ := by
      have := mul_left_cancel₀ hx.ne' heq; linarith
    rw [← Real.arcosh_cosh ht₁.le, ← Real.arcosh_cosh ht₂.le, hcosh]

private lemma watson_integrand_identity {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    let u : ℝ := x * (Real.cosh t - 1)
    Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (1 + u / (2 * x)) ^ (-(1 / 2 : ℝ)) *
        |x * Real.sinh t| =
      Real.sqrt (2 * x) * Real.exp x * Real.exp (-x * Real.cosh t) ∧
    1 + u / x = Real.cosh t := by
  intro u
  have hu : 0 < u := mul_pos hx (sub_pos.mpr (Real.one_lt_cosh.mpr ht.ne'))
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hux : 1 + u / x = Real.cosh t := by dsimp only [u]; field_simp [hx.ne']; ring
  have hu2x : 0 < 1 + u / (2 * x) := by positivity
  have hprod : u * (1 + u / (2 * x)) = (x / 2) * Real.sinh t ^ 2 := by
    have hcs : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    dsimp only [u]
    calc x * (Real.cosh t - 1) * (1 + x * (Real.cosh t - 1) / (2 * x))
        = (x / 2) * (Real.cosh t ^ 2 - 1) := by field_simp [hx.ne']; ring
      _ = (x / 2) * Real.sinh t ^ 2 := by rw [hcs]
  have hrpow : u ^ (-(1 / 2 : ℝ)) * (1 + u / (2 * x)) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (2 / x) * (Real.sinh t)⁻¹ := by
    rw [← Real.mul_rpow hu.le hu2x.le, hprod, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hsinh.le,
      mul_inv, Real.sqrt_div hx.le, inv_div, ← Real.sqrt_div zero_le_two]
  have hsqrt : Real.sqrt (2 / x) * x = Real.sqrt (2 * x) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have hsq := Real.mul_self_sqrt hx.le
    field_simp [(Real.sqrt_pos.mpr hx).ne']; nlinarith
  have hexp : Real.exp (-u) = Real.exp x * Real.exp (-x * Real.cosh t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  refine ⟨?_, hux⟩
  rw [mul_assoc (Real.exp (-u)), mul_assoc (Real.exp (-u)), hrpow,
    abs_of_pos (mul_pos hx hsinh), hexp]
  calc Real.exp x * Real.exp (-x * Real.cosh t) *
        (Real.sqrt (2 / x) * (Real.sinh t)⁻¹ * (x * Real.sinh t))
      = (Real.sqrt (2 / x) * x) * (Real.sinh t * (Real.sinh t)⁻¹) *
          Real.exp x * Real.exp (-x * Real.cosh t) := by ring
    _ = Real.sqrt (2 * x) * Real.exp x * Real.exp (-x * Real.cosh t) := by
          rw [hsqrt, mul_inv_cancel₀ hsinh.ne', mul_one]

private lemma pi_cpow_neg_half :
    (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt Real.pi)⁻¹ : ℂ) := by
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, ofReal_inv]

private lemma watson_prefactor_real_id {x : ℝ} (hx : 0 < x) :
    ((Real.pi : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) * exp (-(x : ℂ)) *
        ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
          ((Real.sqrt (2 * x) * Real.exp x : ℝ) : ℂ)) = 1 := by
  have hpre : ((Real.pi : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / (2 * x)) : ℂ) := by
    rw [show (Real.pi : ℂ) / (2 * (x : ℂ)) = ((Real.pi / (2 * x) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity : 0 ≤ Real.pi / (2 * x)), Real.sqrt_eq_rpow]
  have hidR : Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) *
      ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * x) * Real.exp x)) = 1 := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.exp_neg]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsx : Real.sqrt (2 * x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hex : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp [hsp, hsx, hex]
  rw [hpre, pi_cpow_neg_half, ← ofReal_neg, ← ofReal_exp]
  exact_mod_cast hidR

/-- Watson integral representation for `Complex.besselK 0` on `{z : ℂ | 0 < z.re}`. -/
theorem besselK_zero_eq_watson_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.besselK 0 z =
      ((Real.pi / (2 * z)) ^ (1 / 2 : ℂ) * Complex.exp (-z)) *
        ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
              (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))) := by
  change besselK 0 z = ((Real.pi / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z)) *
    ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), watsonIntegrand0 z u)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hanR : AnalyticOnNhd ℂ (fun w : ℂ ↦
      ((Real.pi / (2 * w)) ^ (1 / 2 : ℂ) * exp (-w)) *
        ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), watsonIntegrand0 w u))
      {w : ℂ | 0 < w.re} :=
    analyticOnNhd_watsonPrefactor.mul
      (analyticOnNhd_const.mul (differentiableOn_watsonIntegral0.analyticOnNhd hopen))
  refine eqOn_rightHalfPlane_of_eqOn_pos (analyticOnNhd_besselK 0) hanR (fun x hx ↦ ?_) hz
  have himg := watson_real_integral_sub hx
  have hint_real : ∫ u in Ioi (0 : ℝ),
      Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (1 + u / (2 * x)) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (2 * x) * Real.exp x * Real.besselK 0 x := by
    rw [← himg.1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi himg.2.2 himg.2.1]
    have hcongr : ∫ t in Ioi (0 : ℝ), |x * Real.sinh t| •
          (Real.exp (-(x * (Real.cosh t - 1))) * (x * (Real.cosh t - 1)) ^ (-(1 / 2 : ℝ)) *
            (1 + x * (Real.cosh t - 1) / (2 * x)) ^ (-(1 / 2 : ℝ))) =
        ∫ t in Ioi (0 : ℝ), (Real.sqrt (2 * x) * Real.exp x) * Real.exp (-x * Real.cosh t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [smul_eq_mul, mul_comm |x * Real.sinh t|]
      exact (watson_integrand_identity hx ht).1
    rw [hcongr, integral_const_mul, Real.besselK_def]; simp
  have hlift : ∫ u in Ioi (0 : ℝ), watsonIntegrand0 (x : ℂ) u =
      ((Real.sqrt (2 * x) * Real.exp x * Real.besselK 0 x : ℝ) : ℂ) := by
    rw [← hint_real, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [watsonIntegrand0]
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hu.le,
      show 1 + (u : ℂ) / (2 * (x : ℂ)) = ((1 + u / (2 * x) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← ofReal_mul, ← ofReal_mul]
  rw [besselK_ofReal, hlift, ofReal_mul, ← mul_assoc, ← mul_assoc,
    mul_assoc (((Real.pi : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) * exp (-(x : ℂ))),
    watson_prefactor_real_id hx, one_mul]

/-- Watson integral representation for `Complex.besselK 1` on `{z : ℂ | 0 < z.re}`. -/
theorem besselK_one_eq_watson_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.besselK 1 z =
      ((Real.pi / (2 * z)) ^ (1 / 2 : ℂ) * Complex.exp (-z)) *
        ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
          ∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) * (1 + (u : ℂ) / z) *
              (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))) := by
  change besselK 1 z = ((Real.pi / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z)) *
    ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), watsonIntegrand1 z u)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hanR : AnalyticOnNhd ℂ (fun w : ℂ ↦
      ((Real.pi / (2 * w)) ^ (1 / 2 : ℂ) * exp (-w)) *
        ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), watsonIntegrand1 w u))
      {w : ℂ | 0 < w.re} :=
    analyticOnNhd_watsonPrefactor.mul
      (analyticOnNhd_const.mul (differentiableOn_watsonIntegral1.analyticOnNhd hopen))
  refine eqOn_rightHalfPlane_of_eqOn_pos (analyticOnNhd_besselK 1) hanR (fun x hx ↦ ?_) hz
  have himg := watson_real_integral_sub hx
  have hint_real : ∫ u in Ioi (0 : ℝ),
      Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (1 + u / x) * (1 + u / (2 * x)) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (2 * x) * Real.exp x * Real.besselK 1 x := by
    rw [← himg.1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi himg.2.2 himg.2.1]
    have hcongr : ∫ t in Ioi (0 : ℝ), |x * Real.sinh t| •
          (Real.exp (-(x * (Real.cosh t - 1))) * (x * (Real.cosh t - 1)) ^ (-(1 / 2 : ℝ)) *
            (1 + x * (Real.cosh t - 1) / x) *
            (1 + x * (Real.cosh t - 1) / (2 * x)) ^ (-(1 / 2 : ℝ))) =
        ∫ t in Ioi (0 : ℝ), (Real.sqrt (2 * x) * Real.exp x) *
          (Real.exp (-x * Real.cosh t) * Real.cosh (1 * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      obtain ⟨hid0, hux⟩ := watson_integrand_identity hx ht
      rw [smul_eq_mul, one_mul]
      calc |x * Real.sinh t| *
            (Real.exp (-(x * (Real.cosh t - 1))) * (x * (Real.cosh t - 1)) ^ (-(1 / 2 : ℝ)) *
              (1 + x * (Real.cosh t - 1) / x) *
              (1 + x * (Real.cosh t - 1) / (2 * x)) ^ (-(1 / 2 : ℝ)))
          = (Real.exp (-(x * (Real.cosh t - 1))) * (x * (Real.cosh t - 1)) ^ (-(1 / 2 : ℝ)) *
              (1 + x * (Real.cosh t - 1) / (2 * x)) ^ (-(1 / 2 : ℝ)) * |x * Real.sinh t|) *
              (1 + x * (Real.cosh t - 1) / x) := by ring
        _ = Real.sqrt (2 * x) * Real.exp x * (Real.exp (-x * Real.cosh t) * Real.cosh t) := by
              rw [hid0, hux]; ring
    rw [hcongr, integral_const_mul, Real.besselK_def]
  have hlift : ∫ u in Ioi (0 : ℝ), watsonIntegrand1 (x : ℂ) u =
      ((Real.sqrt (2 * x) * Real.exp x * Real.besselK 1 x : ℝ) : ℂ) := by
    rw [← hint_real, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [watsonIntegrand1]
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hu.le,
      show 1 + (u : ℂ) / (x : ℂ) = ((1 + u / x : ℝ) : ℂ) by push_cast; ring,
      show 1 + (u : ℂ) / (2 * (x : ℂ)) = ((1 + u / (2 * x) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← ofReal_mul, ← ofReal_mul, ← ofReal_mul]
  rw [besselK_ofReal, hlift, ofReal_mul, ← mul_assoc, ← mul_assoc,
    mul_assoc (((Real.pi : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) * exp (-(x : ℂ))),
    watson_prefactor_real_id hx, one_mul]

private lemma norm_cpow_neg_half_sub_one_le {w : ℂ} (hw : 1 ≤ w.re) :
    ‖w ^ (-(1 / 2 : ℂ)) - 1‖ ≤ ‖w - 1‖ / 2 := by
  let s : Set ℂ := {ζ : ℂ | 1 ≤ ζ.re}
  let f : ℂ → ℂ := fun ζ ↦ ζ ^ (-(1 / 2 : ℂ))
  let f' : ℂ → ℂ := fun ζ ↦ -(1 / 2 : ℂ) * ζ ^ (-(3 / 2 : ℂ))
  have hs : Convex ℝ s := convex_halfSpace_re_ge 1
  have hderiv : ∀ ζ ∈ s, HasDerivWithinAt f (f' ζ) s ζ := fun ζ (hζ : 1 ≤ ζ.re) ↦ by
    have hmem : ζ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have h := (hasDerivAt_id ζ).cpow_const hmem (c := -(1 / 2 : ℂ))
    rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by ring] at h
    exact (h.congr_deriv (mul_one _)).hasDerivWithinAt
  have hbound : ∀ ζ ∈ s, ‖f' ζ‖ ≤ 1 / 2 := fun ζ (hζ : 1 ≤ ζ.re) ↦ by
    have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hζ; linarith
    have hnorm1 : 1 ≤ ‖ζ‖ := hζ.trans (re_le_norm ζ)
    have hcp : ‖ζ ^ (-(3 / 2 : ℂ))‖ ≤ 1 := by
      rw [norm_cpow_of_ne_zero hne, show -(3 / 2 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by
        push_cast; ring, ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hnorm1 (by norm_num)
    dsimp only [f']
    rw [norm_mul, norm_neg, norm_div, norm_one, norm_ofNat]
    linarith
  have hmvt := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (show (1 : ℂ) ∈ s by simp [s]) hw
  simpa [f] using hmvt.trans_eq (by ring)

private lemma integral_exp_neg_mul_cpow_neg_half :
    (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
  have hint : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) = Real.sqrt Real.pi := by
    have h := (Real.Gamma_eq_integral (s := 1 / 2) (by norm_num)).symm
    rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
    simpa [mul_comm] using h
  have hlift : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) =
      (Real.sqrt Real.pi : ℂ) := by
    rw [← hint, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hu.le,
      ← ofReal_mul]
  rw [hlift, pi_cpow_neg_half,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')]

private lemma integral_exp_neg_mul_rpow_half :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h := (Real.Gamma_eq_integral (s := 3 / 2) (by norm_num)).symm
  have hG : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [hG, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
  simpa [mul_comm] using h

private lemma norm_watson_integral_sub_one_le {g : ℝ → ℂ} {c : ℝ}
    (hg_int : IntegrableOn g (Ioi 0))
    (hbd : ∀ u ∈ Ioi (0 : ℝ),
      ‖g u - (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        c * (Real.exp (-u) * u ^ (1 / 2 : ℝ))) :
    ‖((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), g u) - 1‖ ≤ c / 2 := by
  have hint_base : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)))
      (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (by norm_num)).mono'
      aesm_exp_neg_mul_cpow_neg_half (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [norm_ofReal_cpow_neg_half hu])
  have hpi_norm : ‖(Real.pi : ℂ) ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt Real.pi)⁻¹ := by
    rw [pi_cpow_neg_half, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff : ((Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), g u) - 1 =
      (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        ∫ u in Ioi (0 : ℝ), (g u - (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ))) := by
    rw [integral_sub hg_int hint_base, mul_sub, integral_exp_neg_mul_cpow_neg_half]
  have hmaj : IntegrableOn (fun u : ℝ ↦ c * (Real.exp (-u) * u ^ (1 / 2 : ℝ))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (by norm_num)).const_mul c
  have hint_le : ‖∫ u in Ioi (0 : ℝ), (g u - (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)))‖ ≤
      c * (Real.sqrt Real.pi / 2) := by
    calc ‖∫ u in Ioi (0 : ℝ), _‖ ≤ ∫ u in Ioi (0 : ℝ), ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), c * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) :=
          setIntegral_mono_on (hg_int.sub hint_base).norm hmaj measurableSet_Ioi hbd
      _ = c * (Real.sqrt Real.pi / 2) := by
          rw [integral_const_mul, integral_exp_neg_mul_rpow_half]
  rw [hdiff, norm_mul, hpi_norm]
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc (Real.sqrt Real.pi)⁻¹ * ‖∫ u in Ioi (0 : ℝ), _‖
      ≤ (Real.sqrt Real.pi)⁻¹ * (c * (Real.sqrt Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = c / 2 := by field_simp [hsp.ne']

/-- Uniform right-half-plane large-argument ratio bound for
`Complex.besselK 0 / Complex.besselK 1`: there exist `R₀ > 0` and `C > 0` such that
`besselK 1 z ≠ 0` and `‖besselK 0 z / besselK 1 z‖ ≤ C` for all `z : ℂ` with `0 < z.re` and
`R₀ ≤ ‖z‖`. -/
theorem exists_norm_besselK_zero_div_besselK_one_le :
    ∃ R₀ > 0, ∃ C > 0, ∀ z : ℂ, 0 < z.re → R₀ ≤ ‖z‖ →
      Complex.besselK 1 z ≠ 0 ∧ ‖Complex.besselK 0 z / Complex.besselK 1 z‖ ≤ C := by
  refine ⟨4, by norm_num, 2, by norm_num, fun z hz hRz ↦ ?_⟩
  let N₀ : ℂ := (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), watsonIntegrand0 z u
  let N₁ : ℂ := (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * ∫ u in Ioi (0 : ℝ), watsonIntegrand1 z u
  let P : ℂ := (Real.pi / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z)
  have hK0 : besselK 0 z = P * N₀ := besselK_zero_eq_watson_integral hz
  have hK1 : besselK 1 z = P * N₁ := besselK_one_eq_watson_integral hz
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hP0 : P ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
    (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero two_ne_zero hz0))))
    (exp_ne_zero _)
  have hN₀ : ‖N₀ - 1‖ ≤ 1 / 4 := by
    have hbd := norm_watson_integral_sub_one_le (integrableOn_watsonIntegrand0 hz)
      (c := 1 / (4 * ‖z‖)) fun u (hu : 0 < u) ↦ by
        have hmvt := norm_cpow_neg_half_sub_one_le (one_le_re_one_add_div_two_mul hz hu.le)
        have hsub : ‖(1 + (u : ℂ) / (2 * z)) - 1‖ / 2 = u / (4 * ‖z‖) := by
          rw [add_sub_cancel_left, norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
            abs_of_pos hu]; ring
        rw [show watsonIntegrand0 z u - (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) =
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ)) - 1) by
          dsimp only [watsonIntegrand0]; ring, norm_mul, norm_ofReal_cpow_neg_half hu]
        calc Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) *
              ‖(1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ)) - 1‖
            ≤ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (u / (4 * ‖z‖)) := by
              gcongr; exact hmvt.trans_eq hsub
          _ = (1 / (4 * ‖z‖)) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) := by
              rw [← rpow_neg_half_mul_self hu]; ring
    dsimp only [N₀]
    refine hbd.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hN₁ : ‖N₁ - 1‖ ≤ 1 / 4 := by
    have hbd := norm_watson_integral_sub_one_le (integrableOn_watsonIntegrand1 hz)
      (c := 5 / (4 * ‖z‖)) fun u (hu : 0 < u) ↦ by
        have hmvt := norm_cpow_neg_half_sub_one_le (one_le_re_one_add_div_two_mul hz hu.le)
        have hsub : ‖(1 + (u : ℂ) / (2 * z)) - 1‖ / 2 = u / (4 * ‖z‖) := by
          rw [add_sub_cancel_left, norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
            abs_of_pos hu]; ring
        have hcp' : ‖(1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))‖ ≤ 1 := by
          simpa [show (-(1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring] using
            norm_one_add_div_two_mul_cpow_le_one hz hu.le (α := -(1 / 2 : ℝ)) (by norm_num)
        have hterm2 : ‖((u : ℂ) / z) * (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))‖ ≤ u / ‖z‖ := by
          rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hu]
          exact mul_le_of_le_one_right (by positivity) hcp'
        rw [show watsonIntegrand1 z u - (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) =
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
            (((1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ)) - 1) +
              ((u : ℂ) / z) * (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))) by
          dsimp only [watsonIntegrand1]; ring, norm_mul, norm_ofReal_cpow_neg_half hu]
        calc Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) *
              ‖((1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ)) - 1) +
                ((u : ℂ) / z) * (1 + (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))‖
            ≤ Real.exp (-u) * u ^ (-(1 / 2 : ℝ)) * (u / (4 * ‖z‖) + u / ‖z‖) :=
              mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
                (add_le_add (hmvt.trans_eq hsub) hterm2)) (by positivity)
          _ = (5 / (4 * ‖z‖)) * (Real.exp (-u) * u ^ (1 / 2 : ℝ)) := by
              rw [← rpow_neg_half_mul_self hu]; ring
    dsimp only [N₁]
    refine hbd.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hN₀_le : ‖N₀‖ ≤ 5 / 4 := by
    have h := norm_add_le (N₀ - 1) 1
    simp only [sub_add_cancel, norm_one] at h; linarith
  have hN₁_ge : 3 / 4 ≤ ‖N₁‖ := by
    have h := norm_add_le N₁ (1 - N₁)
    have h1 : ‖1 - N₁‖ = ‖N₁ - 1‖ := norm_sub_rev 1 N₁
    simp only [add_sub_cancel, norm_one] at h; linarith
  refine ⟨hK1 ▸ mul_ne_zero hP0 (norm_pos_iff.mp (by linarith)), ?_⟩
  rw [hK0, hK1, mul_div_mul_left _ _ hP0, norm_div]
  calc ‖N₀‖ / ‖N₁‖ ≤ (5 / 4) / (3 / 4) := div_le_div₀ (by norm_num) hN₀_le (by norm_num) hN₁_ge
    _ ≤ 2 := by norm_num

end Complex

end
