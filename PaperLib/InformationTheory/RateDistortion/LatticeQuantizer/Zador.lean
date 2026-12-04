module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Ball Normalized Second Moment and Zador's Lower Bound

Establishes the exact second-moment geometry of Euclidean balls, Zador's spherical-rearrangement
(bathtub) lower bound for lattice quantizers and Voronoi cells, and the elementary Stirling
asymptotic lower bound `G(Bₙ) ≥ (n / (n + 2)) / (2π e)` on top of
`PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic`:

1. Ball normalized second moment `PaperLib.InformationTheory.ballNSM` (`G(Bₙ)`), positivity, and
   exact
   low-dimensional values `G(B₁) = 1 / 12` and `G(B₂) = 1 / (4π)`.
2. Exact radial integration of `‖x‖²` over `Metric.ball (0 : E) r`, expressed in terms of both
   `r² * vol(B(0, r))` and `ballNSM (finrank ℝ E)`.
3. The bathtub inequality comparing `∫_{B(0, r)} ‖x‖²` to `∫_S ‖x‖²` for equal-volume measurable
   sets `S`, yielding Zador's lower bounds `G(Bₙ) ≤ G(Q)`, `G(Bₙ) ≤ G(L)`, and
   `n * covol(L)^(2/n) * G(Bₙ) ≤ E(L)`.
4. An elementary Stirling lower bound for `Γ(n / 2 + 1)` using `Stirling.le_factorial_stirling`
   and log-convexity of `Γ`, giving `((n : ℝ) / (n + 2)) / (2π e) ≤ G(Bₙ) ≤ G(L)` for all
   `n ≥ 1`, together with the sharp `ℤ¹` equality witness and `ℤ²` strict separation witness.

## Main declarations

- `PaperLib.InformationTheory.ballNSM`, `PaperLib.InformationTheory.ballNSM_def`,
  `PaperLib.InformationTheory.ballNSM_pos`,
  `PaperLib.InformationTheory.ballNSM_one`, `PaperLib.InformationTheory.ballNSM_two`
- `PaperLib.InformationTheory.integral_ball_norm_sq`,
  `PaperLib.InformationTheory.integral_ball_norm_sq_eq_ballNSM`,
  `PaperLib.InformationTheory.integral_ball_norm_sq_div_volume_eq_ballNSM`
- `PaperLib.InformationTheory.integral_ball_norm_sq_le_setIntegral`,
  `PaperLib.InformationTheory.ballNSM_mul_volume_real_le_setIntegral`,
  `PaperLib.InformationTheory.ballNSM_le_quantizerNSM`,
  `PaperLib.InformationTheory.ballNSM_le_voronoiNSM`,
  `PaperLib.InformationTheory.ballNSM_mul_covolume_le_voronoiSecondMoment`,
  `PaperLib.InformationTheory.ballNSM_mul_covolume_le_voronoiSecondMoment_div`
- `PaperLib.InformationTheory.rpow_div_two_pi_exp_le_Gamma`,
  `PaperLib.InformationTheory.zador_ballNSM_lower_bound`,
  `PaperLib.InformationTheory.zador_quantizerNSM_lower_bound`,
  `PaperLib.InformationTheory.zador_voronoiNSM_lower_bound`,
  `PaperLib.InformationTheory.ballNSM_eq_voronoiNSM_stdEuclideanLattice_one`,
  `PaperLib.InformationTheory.ballNSM_lt_voronoiNSM_stdEuclideanLattice_two`
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

section BallNSM

/-- The normalized second moment of an `n`-dimensional Euclidean ball:
`G(Bₙ) = Γ(n / 2 + 1)^(2 / n) / ((n + 2) * π)`. -/
def ballNSM (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ)) / (((n : ℝ) + 2) * Real.pi)

/-- Definitional unfolding of `PaperLib.InformationTheory.ballNSM`. -/
theorem ballNSM_def (n : ℕ) :
    ballNSM n = Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ)) / (((n : ℝ) + 2) * Real.pi) := by
  rfl

/-- Strict positivity of the ball normalized second moment in every positive dimension. -/
theorem ballNSM_pos {n : ℕ} (hn : 0 < n) : 0 < ballNSM n := by
  have hΓ : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ballNSM_def]
  exact div_pos (Real.rpow_pos_of_pos hΓ _) (mul_pos (by linarith) hpi)

/-- Exact ball NSM in dimension `1`: `G(B₁) = 1 / 12`. -/
theorem ballNSM_one : ballNSM 1 = 1 / 12 := by
  have hΓ : Real.Gamma ((1 : ℝ) / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [ballNSM_def, Nat.cast_one, hΓ, div_one, Real.rpow_two, div_pow,
    Real.sq_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Exact ball NSM in dimension `2`: `G(B₂) = 1 / (4 * π)`. -/
theorem ballNSM_two : ballNSM 2 = 1 / (4 * Real.pi) := by
  rw [ballNSM_def, Nat.cast_ofNat, div_self two_ne_zero, one_add_one_eq_two,
    Real.Gamma_two, Real.one_rpow]
  ring

end BallNSM

section BallMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact second-moment integral over a Euclidean ball**: for `0 < finrank ℝ E` and `0 ≤ r`,
`∫ x in ball 0 r, ‖x‖² = (n / (n + 2)) * r² * vol(ball 0 r)`. -/
theorem integral_ball_norm_sq (hdim : 0 < Module.finrank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x : E in Metric.ball (0 : E) r, ‖x‖ ^ 2 =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r ^ 2 *
        volume.real (Metric.ball (0 : E) r) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let n : ℕ := Module.finrank ℝ E
  have hball_eq : (Metric.ball (0 : E) r).indicator (fun x : E ↦ ‖x‖ ^ 2) =
      fun x : E ↦ (Set.Iio r).indicator (fun y : ℝ ↦ y ^ 2) ‖x‖ := by
    ext x; by_cases hx : ‖x‖ < r
    · simp [Set.indicator, Metric.mem_ball, dist_zero_right, hx]
    · simp [Set.indicator, Metric.mem_ball, dist_zero_right, hx]
  have hint_rad : ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) •
      (Set.Iio r).indicator (fun y : ℝ ↦ y ^ 2) y = r ^ (n + 2) / ((n : ℝ) + 2) := by
    have hind : (fun y : ℝ ↦ y ^ (n - 1) • (Set.Iio r).indicator (fun y : ℝ ↦ y ^ 2) y) =
        (Set.Iio r).indicator (fun y : ℝ ↦ y ^ (n + 1)) := by
      ext y; by_cases hy : y ∈ Set.Iio r
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul, ← pow_add,
          show n - 1 + 2 = n + 1 by omega]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]
    rw [hind, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_pow]
    simp only [Nat.cast_add, Nat.cast_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero]
    ring_nf
  have hvol_r : volume.real (Metric.ball (0 : E) r) =
      r ^ n * volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball (volume : Measure E) 0 hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr _), ← measureReal_def]
  rw [← integral_indicator measurableSet_ball, hball_eq,
    MeasureTheory.integral_fun_norm_addHaar (volume : Measure E)
      ((Set.Iio r).indicator (fun y : ℝ ↦ y ^ 2)),
    show Module.finrank ℝ E = n from rfl, hint_rad, nsmul_eq_mul, smul_eq_mul, hvol_r,
    show r ^ (n + 2) = r ^ 2 * r ^ n by rw [pow_add, mul_comm]]
  have hn_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Ball second-moment integral expressed via `ballNSM`:
`∫ x in ball 0 r, ‖x‖² = n * vol(ball 0 r)^(1 + 2 / n) * ballNSM n` for `0 < n` and `0 < r`. -/
theorem integral_ball_norm_sq_eq_ballNSM (hdim : 0 < Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∫ x : E in Metric.ball (0 : E) r, ‖x‖ ^ 2 =
      (Module.finrank ℝ E : ℝ) *
        volume.real (Metric.ball (0 : E) r) ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        ballNSM (Module.finrank ℝ E) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let n : ℕ := Module.finrank ℝ E
  let V : ℝ := volume.real (Metric.ball (0 : E) r)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdim
  have hΓ_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hV_eq : V = r ^ n * (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) := by
    dsimp only [V]
    rw [measureReal_def, Measure.addHaar_ball (volume : Measure E) 0 hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def,
      TauCeti.volume_real_unitBall]
  have hV_pos : 0 < V := by
    rw [hV_eq]; exact mul_pos (pow_pos hr n) (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) hΓ_pos)
  have hV_rpow : V ^ ((2 : ℝ) / (n : ℝ)) =
      r ^ 2 * (Real.pi / Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [hV_eq, Real.mul_rpow (pow_nonneg hr.le n) (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        hΓ_pos.le),
      ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hn_pos.ne', Real.rpow_two,
      Real.div_rpow (Real.rpow_nonneg Real.pi_pos.le _) hΓ_pos.le,
      ← Real.rpow_mul Real.pi_pos.le,
      show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one]
  have hr2 : r ^ 2 =
      V ^ ((2 : ℝ) / (n : ℝ)) * Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ)) / Real.pi := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hV_rpow]; field_simp
  rw [integral_ball_norm_sq hdim hr.le]
  change ((n : ℝ) / ((n : ℝ) + 2)) * r ^ 2 * V =
    (n : ℝ) * V ^ (1 + (2 : ℝ) / (n : ℝ)) * ballNSM n
  rw [hr2, ballNSM_def, Real.rpow_add hV_pos, Real.rpow_one]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Ball mean-square error per unit volume expressed via `ballNSM`:
`(∫ x in ball 0 r, ‖x‖²) / vol(ball 0 r) = n * vol(ball 0 r)^(2 / n) * ballNSM n`. -/
theorem integral_ball_norm_sq_div_volume_eq_ballNSM (hdim : 0 < Module.finrank ℝ E) {r : ℝ}
    (hr : 0 < r) :
    (∫ x : E in Metric.ball (0 : E) r, ‖x‖ ^ 2) / volume.real (Metric.ball (0 : E) r) =
      (Module.finrank ℝ E : ℝ) *
        volume.real (Metric.ball (0 : E) r) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        ballNSM (Module.finrank ℝ E) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have hV_pos : 0 < volume.real (Metric.ball (0 : E) r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr hr)).ne' measure_ball_lt_top.ne
  rw [integral_ball_norm_sq_eq_ballNSM hdim hr, Real.rpow_add hV_pos, Real.rpow_one]
  field_simp [hV_pos.ne']

end BallMoments

section ZadorLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bathtub / spherical-rearrangement inequality**: among all measurable sets `S` of finite
volume equal to `vol(ball 0 r)` (`0 ≤ r`), the centered Euclidean ball minimizes `∫_S ‖x‖²`. -/
theorem integral_ball_norm_sq_le_setIntegral {S : Set E} (hS_meas : MeasurableSet S)
    (hS_top : volume S ≠ ⊤) (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) S volume)
    {r : ℝ} (hr : 0 ≤ r) (hvol : volume.real (Metric.ball (0 : E) r) = volume.real S) :
    ∫ x : E in Metric.ball (0 : E) r, ‖x‖ ^ 2 ≤ ∫ x : E in S, ‖x‖ ^ 2 := by
  let B : Set E := Metric.ball (0 : E) r
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_top : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hIntB : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) B volume :=
    integrableOn_norm_sq_of_isBounded Metric.isBounded_ball
  have hBdiff_top : volume (B \ S) ≠ ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  have hSdiff_top : volume (S \ B) ≠ ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt hS_top.lt_top |>.ne
  have hvol_B := measureReal_inter_add_sdiff hS_meas hB_top
  have hvol_S := measureReal_inter_add_sdiff hB_meas hS_top
  rw [Set.inter_comm S B] at hvol_S
  have hvol_diff : volume.real (B \ S) = volume.real (S \ B) := by linarith
  have hint_B : ∫ x : E in B, ‖x‖ ^ 2 =
      (∫ x : E in B ∩ S, ‖x‖ ^ 2) + ∫ x : E in B \ S, ‖x‖ ^ 2 := by
    rw [← setIntegral_union disjoint_inf_sdiff (hB_meas.diff hS_meas)
      (hIntB.mono_set Set.inter_subset_left) (hIntB.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  have hint_S : ∫ x : E in S, ‖x‖ ^ 2 =
      (∫ x : E in B ∩ S, ‖x‖ ^ 2) + ∫ x : E in S \ B, ‖x‖ ^ 2 := by
    rw [← setIntegral_union (Set.inter_comm S B ▸ disjoint_inf_sdiff) (hS_meas.diff hB_meas)
      (hInt.mono_set Set.inter_subset_right) (hInt.mono_set Set.sdiff_subset),
      Set.inter_comm B S, Set.inter_union_sdiff]
  have hB_le : ∫ x : E in B \ S, ‖x‖ ^ 2 ≤ volume.real (B \ S) * r ^ 2 := by
    calc ∫ x : E in B \ S, ‖x‖ ^ 2
        ≤ ∫ _x : E in B \ S, r ^ 2 := by
          refine setIntegral_mono_on (hIntB.mono_set Set.sdiff_subset)
            (integrableOn_const hBdiff_top) (hB_meas.diff hS_meas) fun x hx ↦ ?_
          have hxr : ‖x‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hx.1
          exact sq_le_sq' (by linarith [norm_nonneg x, hr]) hxr.le
      _ = volume.real (B \ S) * r ^ 2 := by rw [setIntegral_const, smul_eq_mul]
  have hS_ge : volume.real (S \ B) * r ^ 2 ≤ ∫ x : E in S \ B, ‖x‖ ^ 2 := by
    calc volume.real (S \ B) * r ^ 2
        = ∫ _x : E in S \ B, r ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x : E in S \ B, ‖x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const hSdiff_top)
            (hInt.mono_set Set.sdiff_subset) (hS_meas.diff hB_meas) fun x hx ↦ ?_
          have hxr : r ≤ ‖x‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hx.2
          exact sq_le_sq' (by linarith [norm_nonneg x, hr]) hxr
  rw [hvol_diff] at hB_le
  change ∫ x : E in B, ‖x‖ ^ 2 ≤ ∫ x : E in S, ‖x‖ ^ 2
  linarith

/-- General set form of Zador's ball inequality: for any measurable set `S` of finite positive
volume on which `‖x‖²` is integrable,
`n * vol(S)^(1 + 2 / n) * ballNSM n ≤ ∫_S ‖x‖²`. -/
theorem ballNSM_mul_volume_real_le_setIntegral (hdim : 0 < Module.finrank ℝ E) {S : Set E}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < volume.real S)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) S volume) :
    (Module.finrank ℝ E : ℝ) * volume.real S ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        ballNSM (Module.finrank ℝ E) ≤
      ∫ x : E in S, ‖x‖ ^ 2 := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have hS_top : volume S ≠ ⊤ := by
    rw [measureReal_def] at hS_pos; exact (ENNReal.toReal_pos_iff.mp hS_pos).2.ne
  have h1_pos : 0 < volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne
  let r : ℝ := (volume.real S / volume.real (Metric.ball (0 : E) 1)) ^
    ((1 : ℝ) / (Module.finrank ℝ E : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hS_pos h1_pos) _
  have hvol_r : volume.real (Metric.ball (0 : E) r) = volume.real S := by
    rw [measureReal_def, Measure.addHaar_ball (volume : Measure E) 0 hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hS_pos h1_pos).le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hdim.ne'), Real.rpow_one,
      div_mul_cancel₀ _ h1_pos.ne']
  rw [← hvol_r, ← integral_ball_norm_sq_eq_ballNSM hdim hr]
  exact integral_ball_norm_sq_le_setIntegral hS_meas hS_top hInt hr.le hvol_r

/-- **Zador's ball lower bound for arbitrary lattice quantizers**: `G(Bₙ) ≤ G(Q)`. -/
theorem ballNSM_le_quantizerNSM (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    ballNSM (Module.finrank ℝ E) ≤ quantizerNSM Q := by
  have hS_pos : 0 < volume.real (quantizerRegion Q) := hQ.volume_real_quantizerRegion_pos
  have hle := ballNSM_mul_volume_real_le_setIntegral hdim hQ.measurableSet_quantizerRegion
    hS_pos hInt
  have hdenom_pos : 0 < (Module.finrank ℝ E : ℝ) *
      volume.real (quantizerRegion Q) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr hdim) (Real.rpow_pos_of_pos hS_pos _)
  rw [quantizerNSM_def, quantizerSecondMoment_def, le_div_iff₀ hdenom_pos,
    le_div_iff₀ hS_pos]
  rw [Real.rpow_add hS_pos, Real.rpow_one] at hle
  linarith

/-- Zador's ball lower bound `G(Bₙ) ≤ G(Q)` for quantizers with bounded decision region. -/
theorem ballNSM_le_quantizerNSM_of_isBounded (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hbdd : Bornology.IsBounded (quantizerRegion Q)) :
    ballNSM (Module.finrank ℝ E) ≤ quantizerNSM Q :=
  ballNSM_le_quantizerNSM hdim hQ (integrableOn_norm_sq_of_isBounded hbdd)

/-- **Zador's ball lower bound for Voronoi quantizers**: `G(Bₙ) ≤ G(L)` in positive dimension. -/
theorem ballNSM_le_voronoiNSM (hdim : 0 < Module.finrank ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ballNSM (Module.finrank ℝ E) ≤ voronoiNSM L := by
  obtain ⟨Q, hQ⟩ := exists_isMinDistQuantizer L
  rw [← hQ.quantizerNSM_eq_voronoiNSM]
  exact ballNSM_le_quantizerNSM hdim hQ.toIsLatticeQuantizer
    ((integrableOn_norm_sq_voronoiCell L).congr_set_ae hQ.quantizerRegion_ae_eq_voronoiCell)

/-- **Zador lower bound on the Voronoi second moment**:
`n * covol(L)^(2 / n) * G(Bₙ) ≤ E(L)`. -/
theorem ballNSM_mul_covolume_le_voronoiSecondMoment (hdim : 0 < Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (Module.finrank ℝ E : ℝ) *
        ZLattice.covolume L volume ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        ballNSM (Module.finrank ℝ E) ≤
      voronoiSecondMoment L := by
  have hle := ballNSM_le_voronoiNSM hdim L
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hdenom_pos : 0 < (Module.finrank ℝ E : ℝ) *
      ZLattice.covolume L volume ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr hdim) (Real.rpow_pos_of_pos hcov_pos _)
  rw [voronoiNSM_def, ZLattice.volume_voronoiCell_eq_covolume, le_div_iff₀ hdenom_pos] at hle
  linarith

/-- Per-coordinate Zador lower bound: `G(Bₙ) * covol(L)^(2 / n) ≤ E(L) / n`. -/
theorem ballNSM_mul_covolume_le_voronoiSecondMoment_div (hdim : 0 < Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ballNSM (Module.finrank ℝ E) *
        ZLattice.covolume L volume ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      voronoiSecondMoment L / (Module.finrank ℝ E : ℝ) := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hdim
  rw [le_div_iff₀ hn_pos]
  linarith [ballNSM_mul_covolume_le_voronoiSecondMoment hdim L]

end ZadorLowerBound

section StirlingAndZadorAsymptotic

/-- **Elementary Stirling lower bound for half-integer and integer Gamma arguments**:
`(n / (2e))^(n / 2) ≤ Γ(n / 2 + 1)` for every `n ≥ 1`. -/
theorem rpow_div_two_pi_exp_le_Gamma {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≤ Real.Gamma ((n : ℝ) / 2 + 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hsqrt_ge : (1 : ℝ) ≤ √(2 * Real.pi * (m : ℝ)) :=
      Real.one_le_sqrt.mpr (by nlinarith [Real.pi_gt_three])
    have hstirl := Stirling.le_factorial_stirling m
    have h1 : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := calc
      ((m : ℝ) / Real.exp 1) ^ m = 1 * ((m : ℝ) / Real.exp 1) ^ m := (one_mul _).symm
      _ ≤ √(2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m :=
          mul_le_mul_of_nonneg_right hsqrt_ge (pow_nonneg (by positivity) m)
      _ ≤ (m.factorial : ℝ) := hstirl
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero,
      mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
    exact h1
  · rcases eq_or_ne m 0 with rfl | hm0
    · have hΓ : Real.Gamma (((2 * 0 + 1 : ℕ) : ℝ) / 2 + 1) = √Real.pi / 2 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
      have harg : (((2 * 0 + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) = 1 / (2 * Real.exp 1) := by
        norm_num
      have hexp_half : (((2 * 0 + 1 : ℕ) : ℝ) / 2) = 1 / 2 := by norm_num
      have hsq : (((1 : ℝ) / (2 * Real.exp 1)) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (√Real.pi / 2) ^ 2 := by
        have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        calc (((1 : ℝ) / (2 * Real.exp 1)) ^ ((1 : ℝ) / 2)) ^ 2
            = 1 / (2 * Real.exp 1) := by
              rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
                show ((1 : ℝ) / 2) * (2 : ℝ) = 1 by norm_num, Real.rpow_one]
          _ ≤ Real.pi / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ = (√Real.pi / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
      rw [hΓ, harg, hexp_half]
      exact le_of_sq_le_sq hsq (by positivity)
    · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hlogconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        (s := (m : ℝ) + 1 / 2) (t := (m : ℝ) + 3 / 2) (a := 1 / 2) (b := 1 / 2)
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num)
      have hmid : (1 / 2 : ℝ) * ((m : ℝ) + 1 / 2) + (1 / 2 : ℝ) * ((m : ℝ) + 3 / 2) =
          (m : ℝ) + 1 := by ring
      have hΓ_step : Real.Gamma ((m : ℝ) + 3 / 2) =
          ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
        rw [show (m : ℝ) + 3 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by positivity)]
      have hΓ_half_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hΓ_three_half_pos : 0 < Real.Gamma ((m : ℝ) + 3 / 2) :=
        Real.Gamma_pos_of_pos (by positivity)
      rw [hmid, Real.Gamma_nat_eq_factorial] at hlogconv
      have hm_sq_le : ((m : ℝ) + 1 / 2) * (m.factorial : ℝ) ^ 2 ≤
          Real.Gamma ((m : ℝ) + 3 / 2) ^ 2 := by
        have hlogsq : (m.factorial : ℝ) ^ 2 ≤
            (Real.Gamma ((m : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
              Real.Gamma ((m : ℝ) + 3 / 2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlogconv 2
        have hrpow_sq : (Real.Gamma ((m : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
              Real.Gamma ((m : ℝ) + 3 / 2) ^ (1 / 2 : ℝ)) ^ 2 =
            Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 3 / 2) := by
          rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two,
            ← Real.rpow_mul hΓ_half_pos.le, ← Real.rpow_mul hΓ_three_half_pos.le,
            show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
        rw [hrpow_sq] at hlogsq
        have hmul := mul_le_mul_of_nonneg_left hlogsq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)
        calc ((m : ℝ) + 1 / 2) * (m.factorial : ℝ) ^ 2
            ≤ ((m : ℝ) + 1 / 2) *
                (Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 3 / 2)) := hmul
          _ = (((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2)) *
                Real.Gamma ((m : ℝ) + 3 / 2) := by ring
          _ = Real.Gamma ((m : ℝ) + 3 / 2) ^ 2 := by rw [← hΓ_step, sq]
      have hstirl_sq : 2 * Real.pi * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m) ≤
          (m.factorial : ℝ) ^ 2 := by
        have hst := pow_le_pow_left₀ (by positivity) (Stirling.le_factorial_stirling m) 2
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2] at hst
        exact hst
      have hpi_ge : (1 : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by nlinarith [Real.pi_gt_three]
      have hexp_ratio : (1 + 1 / (2 * (m : ℝ))) ^ (2 * m) ≤ Real.exp 1 := by
        have hbase := Real.add_one_le_exp (1 / (2 * (m : ℝ)))
        have hpow := pow_le_pow_left₀ (by positivity) hbase (2 * m)
        rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 by field_simp] at hpow
        rwa [add_comm (1 : ℝ)]
      have hlhs_sq : ((((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^
            (((2 * m + 1 : ℕ) : ℝ) / 2)) ^ 2 =
          (((m : ℝ) + 1 / 2) / Real.exp 1) * (1 + 1 / (2 * (m : ℝ))) ^ (2 * m) *
            ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
        have harg : (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) =
            ((m : ℝ) + 1 / 2) / Real.exp 1 := by push_cast; ring
        have hexp_eq : (((2 * m + 1 : ℕ) : ℝ) / 2) * (2 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by ring
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_natCast, harg,
          pow_succ', mul_assoc, ← mul_pow]
        have hratio : ((m : ℝ) + 1 / 2) / Real.exp 1 =
            (1 + 1 / (2 * (m : ℝ))) * ((m : ℝ) / Real.exp 1) := by field_simp
        rw [← hratio]
      have hΓ_arg : (((2 * m + 1 : ℕ) : ℝ) / 2 + 1) = (m : ℝ) + 3 / 2 := by push_cast; ring
      have hsq_all : ((((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^
            (((2 * m + 1 : ℕ) : ℝ) / 2)) ^ 2 ≤
          Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) / 2 + 1)) ^ 2 := by
        rw [hΓ_arg]
        calc ((((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^
                (((2 * m + 1 : ℕ) : ℝ) / 2)) ^ 2
            = (((m : ℝ) + 1 / 2) / Real.exp 1) * (1 + 1 / (2 * (m : ℝ))) ^ (2 * m) *
                ((m : ℝ) / Real.exp 1) ^ (2 * m) := hlhs_sq
          _ ≤ (((m : ℝ) + 1 / 2) / Real.exp 1) * Real.exp 1 *
                ((m : ℝ) / Real.exp 1) ^ (2 * m) := by gcongr
          _ = ((m : ℝ) + 1 / 2) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
              rw [div_mul_cancel₀ _ hexp_pos.ne']
          _ ≤ ((m : ℝ) + 1 / 2) * (2 * Real.pi * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by
              have hle' : ((m : ℝ) / Real.exp 1) ^ (2 * m) ≤
                  2 * Real.pi * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m) :=
                le_mul_of_one_le_left (pow_nonneg (by positivity) _) hpi_ge
              exact mul_le_mul_of_nonneg_left hle' (by positivity)
          _ ≤ ((m : ℝ) + 1 / 2) * (m.factorial : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hstirl_sq (by positivity)
          _ ≤ Real.Gamma ((m : ℝ) + 3 / 2) ^ 2 := hm_sq_le
      exact le_of_sq_le_sq hsq_all (Real.Gamma_pos_of_pos (by positivity)).le

/-- **Zador–Stirling lower bound for the ball NSM**: for every `n ≥ 1`,
`(n / (n + 2)) * (1 / (2π e)) ≤ G(Bₙ)`. -/
theorem zador_ballNSM_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 2)) * (1 / (2 * Real.pi * Real.exp 1)) ≤ ballNSM n := by
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (2 * Real.exp 1)) _)
    (rpow_div_two_pi_exp_le_Gamma hn)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ))
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) / (2 * Real.exp 1)),
    show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one] at hrpow
  have hdiv := div_le_div_of_nonneg_right hrpow
    (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * Real.pi)
  rw [← ballNSM_def] at hdiv
  refine le_trans (le_of_eq ?_) hdiv
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- **Zador–Stirling lower bound for arbitrary lattice quantizers**:
`(n / (n + 2)) * (1 / (2π e)) ≤ G(Q)`. -/
theorem zador_quantizerNSM_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 0 < Module.finrank ℝ E)
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (1 / (2 * Real.pi * Real.exp 1)) ≤
      quantizerNSM Q :=
  (zador_ballNSM_lower_bound hdim).trans (ballNSM_le_quantizerNSM hdim hQ hInt)

/-- **Zador–Stirling universal lower bound for Voronoi quantizers**:
`(n / (n + 2)) * (1 / (2π e)) ≤ G(L)` for every full discrete lattice `L ⊂ E` in positive
dimension. -/
theorem zador_voronoiNSM_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (1 / (2 * Real.pi * Real.exp 1)) ≤
      voronoiNSM L :=
  (zador_ballNSM_lower_bound hdim).trans (ballNSM_le_voronoiNSM hdim L)

/-- One-dimensional equality witness: `G(B₁) = G(ℤ¹) = 1 / 12`. -/
theorem ballNSM_eq_voronoiNSM_stdEuclideanLattice_one :
    ballNSM 1 = voronoiNSM (ZLattice.stdEuclideanLattice 1) := by
  rw [ballNSM_one, voronoiNSM_stdEuclideanLattice_one]

/-- Two-dimensional strict separation witness: `G(B₂) = 1 / (4π) < 1 / 12 = G(ℤ²)`. -/
theorem ballNSM_lt_voronoiNSM_stdEuclideanLattice_two :
    ballNSM 2 < voronoiNSM (ZLattice.stdEuclideanLattice 2) := by
  rw [ballNSM_two, voronoiNSM_stdEuclideanLattice (by norm_num : 0 < 2)]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.pi_gt_three])

end StirlingAndZadorAsymptotic

end PaperLib.InformationTheory
end
