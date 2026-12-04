module

public import PaperLib.Geometry.Symmetrization.MeanWidthBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Unconditional Mean-Width Gain Inequality (under standard Lean axioms)

This module proves an unconditional, (under standard Lean axioms) mean-width gain inequality in
every
positive
dimension `d ≥ 1` and for every `ε ≥ 0`, without appealing to the Bokowski–Heil quermassintegral
inequality:

- **Explicit unconditional deficit and gain constants**: we define
  `ConvexBody.unconditionalMeanWidthDeficitConst d` (`∈ (0, 1)` for `d ≥ 2`) and
  `ConvexBody.unconditionalMeanWidthGainFactor d` (`= 0` for `d = 1`, `∈ (0, 1)` for `d ≥ 2`),
  built purely from the symmetric-Beta spherical cap mass and the unit-ball volume ratio
  `vol(B^{d-1}(0, 1)) / vol(B^d(0, 1))`.
- **Normalized deficit inequality for sub-unit bodies**: for every `d ≥ 2` and every convex body
  `M ≤ closedBall 0 zero_le_one` in `EuclideanSpace ℝ (Fin d)`,
  `unconditionalMeanWidthDeficitConst d * (vol(B(0, 1) \ M) / vol(B(0, 1))) ≤ 1 - M.meanRadius`.
  When `0 ∉ M`, strict Hahn–Banach separation yields a macroscopic spherical cap of radius `1 / 2`
  where `1 - h_M ≥ 1 / 2`. When `0 ∈ M`, each outward normal `u ∈ S^{d-1}` with
  `δ(u) := 1 - h_M(u) > 0` forces `1 - h_M ≥ δ(u) / 4` on the spherical cap of radius
  `√(δ(u)) / 2`; extracting a Vitali disjoint subcollection of such caps on `S^{d-1}` simultaneously
  lower-bounds `1 - M.meanRadius` by `∑' u_i, δ(u_i)^((d+1)/2)` and covers `B(0, 1) \ M` by
  Euclidean spherical caps of height `10 * δ(u_i)` whose combined volume is bounded by the same
  `((d + 1) / 2)`-power sum.
- **Unconditional mean-width gain and two-scale iterated Steiner gain**: rescaling any unit-volume
  convex body `K ≤ closedBall 0 (1 + ε)` by `(1 + ε)⁻¹` yields
  `K.meanRadius - 1 ≤ unconditionalMeanWidthGainFactor d * ε` for all `d ≥ 1` and `ε ≥ 0`, and
  applying this at scale `n + m` yields the unconditional two-scale iterated Steiner mean-width gain
  inequality `meanRadius_iteratedSteinerSymmetral_add_sub_one_le_unconditional` in Lean with
  standard axioms with
  zero external axioms.

## Main declarations

- `ConvexBody.sphereCapLowerConst`, `ConvexBody.sphereCapLowerConst_pos`: explicit positive
  spherical-cap probability mass lower-bound constant for `d ≥ 2`.
- `ConvexBody.unconditionalMeanWidthDeficitConst`,
  `ConvexBody.unconditionalMeanWidthDeficitConst_pos`,
  `ConvexBody.unconditionalMeanWidthDeficitConst_lt_one`: explicit positive normalized-deficit
  constant in `(0, 1)` for `d ≥ 2`.
- `ConvexBody.unconditionalMeanWidthGainFactor`,
  `ConvexBody.unconditionalMeanWidthGainFactor_one`,
  `ConvexBody.unconditionalMeanWidthGainFactor_nonneg`,
  `ConvexBody.unconditionalMeanWidthGainFactor_pos`,
  `ConvexBody.unconditionalMeanWidthGainFactor_lt_one`: explicit unconditional mean-width gain
  contraction factor in `[0, 1)`.
- `ConvexBody.one_sub_meanRadius_ge_of_le_unitBall`: normalized volume-deficit vs
  mean-radius-deficit inequality for all `M ≤ closedBall 0 zero_le_one` in dimension `d ≥ 2`.
- `ConvexBody.meanRadius_sub_one_le_unconditionalMeanWidthGainFactor_mul`: unconditional (Lean with
  standard axioms) mean-width gain inequality `K.meanRadius - 1 ≤ unconditionalMeanWidthGainFactor d
  * ε` for all
  `d ≥ 1` and `ε ≥ 0`.
- `ConvexBody.meanRadius_iteratedSteinerSymmetral_add_sub_one_le`,
  `ConvexBody.meanRadius_iteratedSteinerSymmetral_add_sub_one_le_norm`: unconditional two-scale
  iterated Steiner mean-width gain inequalities (in Hausdorff-distance and centered-support-norm
  forms) for all `d ≥ 1`.
- `ConvexBody.unconditionalMeanWidthGain_finOne_eq`,
  `ConvexBody.exists_convexBody_unconditionalMeanWidthGain_witness_finTwo`: `d = 1` equality and
  nontrivial full-dimensional `d = 2` witness.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace ConvexBody

/-! ### Explicit deficit and gain constants -/

section Constants

/-- Explicit constant `c_cap(d) > 0` appearing in the lower bound
`c_cap(d) * r ^ (d - 1) ≤ σ({θ ∈ S^{d-1} | ‖θ - θ₀‖ ≤ r})` for `d ≥ 2` and `0 < r ≤ 2`. -/
noncomputable def sphereCapLowerConst (d : ℕ) : ℝ :=
  2 / (((d : ℝ) - 1) * (4 : ℝ) ^ (d - 1) *
    ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2))

/-- Definitional unfolding of `ConvexBody.sphereCapLowerConst`. -/
theorem sphereCapLowerConst_def (d : ℕ) :
    sphereCapLowerConst d =
      2 / (((d : ℝ) - 1) * (4 : ℝ) ^ (d - 1) *
        ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) := rfl

/-- `ConvexBody.sphereCapLowerConst d` is strictly positive for every `d ≥ 2`. -/
theorem sphereCapLowerConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sphereCapLowerConst d := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hbeta := ProbabilityTheory.beta_pos ha ha
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [sphereCapLowerConst_def]
  positivity

/-- Explicit volume-deficit vs mean-radius-deficit constant `c_d ∈ (0, 1)` for `d ≥ 2` (and `1`
for `d ≤ 1`) in `ConvexBody.one_sub_meanRadius_ge_of_le_unitBall`. -/
noncomputable def unconditionalMeanWidthDeficitConst (d : ℕ) : ℝ :=
  if d ≤ 1 then 1
  else
    min (1 / 2 : ℝ) <|
      min
        ((1 / 2 : ℝ) * sphereCapLowerConst d * (1 / 2 : ℝ) ^ (d - 1))
        ((sphereCapLowerConst d * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
          (10 * (Real.sqrt 20) ^ (d - 1) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)))

/-- Definitional unfolding of `ConvexBody.unconditionalMeanWidthDeficitConst`. -/
theorem unconditionalMeanWidthDeficitConst_def (d : ℕ) :
    unconditionalMeanWidthDeficitConst d =
      if d ≤ 1 then 1
      else
        min (1 / 2 : ℝ) <|
          min
            ((1 / 2 : ℝ) * sphereCapLowerConst d * (1 / 2 : ℝ) ^ (d - 1))
            ((sphereCapLowerConst d * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
              (10 * (Real.sqrt 20) ^ (d - 1) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1))) := rfl

private lemma volume_real_closedBall_euclidean_pos (k : ℕ) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    Metric.isBounded_closedBall.measure_lt_top.ne

/-- `unconditionalMeanWidthDeficitConst d` is strictly positive for every `d : ℕ`. -/
theorem unconditionalMeanWidthDeficitConst_pos (d : ℕ) :
    0 < unconditionalMeanWidthDeficitConst d := by
  rw [unconditionalMeanWidthDeficitConst_def]
  split_ifs with hd
  · norm_num
  · have hd2 : 2 ≤ d := by omega
    have hcap := sphereCapLowerConst_pos hd2
    have hvd := volume_real_closedBall_euclidean_pos d
    have hvd1 := volume_real_closedBall_euclidean_pos (d - 1)
    have hsq20 : (0 : ℝ) < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) * sphereCapLowerConst d * (1 / 2 : ℝ) ^ (d - 1) := by
      positivity
    have h2 : (0 : ℝ) <
        (sphereCapLowerConst d * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        (10 * (Real.sqrt 20) ^ (d - 1) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)) := by
      positivity
    exact lt_min (by norm_num) (lt_min h1 h2)

/-- `unconditionalMeanWidthDeficitConst d` is strictly less than `1` for every `d ≥ 2`. -/
theorem unconditionalMeanWidthDeficitConst_lt_one {d : ℕ} (hd : 2 ≤ d) :
    unconditionalMeanWidthDeficitConst d < 1 := by
  rw [unconditionalMeanWidthDeficitConst_def, ite_eq_right (by omega)]
  exact (min_le_left _ _).trans_lt (by norm_num)

/-- `unconditionalMeanWidthDeficitConst d` is at most `1` for every `d : ℕ`. -/
theorem unconditionalMeanWidthDeficitConst_le_one (d : ℕ) :
    unconditionalMeanWidthDeficitConst d ≤ 1 := by
  by_cases hd : d ≤ 1
  · rw [unconditionalMeanWidthDeficitConst_def, ite_eq_left hd]
  · exact (unconditionalMeanWidthDeficitConst_lt_one (by omega)).le

/-- Unconditional (under standard Lean axioms) mean-width gain contraction factor
`1 - unconditionalMeanWidthDeficitConst d`, equal to `0` when `d = 1` and lying strictly inside
`(0, 1)` for every `d ≥ 2`. -/
noncomputable def unconditionalMeanWidthGainFactor (d : ℕ) : ℝ :=
  1 - unconditionalMeanWidthDeficitConst d

/-- Definitional unfolding of `ConvexBody.unconditionalMeanWidthGainFactor`. -/
theorem unconditionalMeanWidthGainFactor_def (d : ℕ) :
    unconditionalMeanWidthGainFactor d = 1 - unconditionalMeanWidthDeficitConst d := rfl

@[simp, grind =]
theorem unconditionalMeanWidthGainFactor_one : unconditionalMeanWidthGainFactor 1 = 0 := by
  rw [unconditionalMeanWidthGainFactor_def, unconditionalMeanWidthDeficitConst_def]
  norm_num

/-- `unconditionalMeanWidthGainFactor d` is nonnegative for every `d : ℕ`. -/
theorem unconditionalMeanWidthGainFactor_nonneg (d : ℕ) :
    0 ≤ unconditionalMeanWidthGainFactor d := by
  rw [unconditionalMeanWidthGainFactor_def]
  linarith [unconditionalMeanWidthDeficitConst_le_one d]

/-- `unconditionalMeanWidthGainFactor d` is strictly positive for every `d ≥ 2`. -/
theorem unconditionalMeanWidthGainFactor_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < unconditionalMeanWidthGainFactor d := by
  rw [unconditionalMeanWidthGainFactor_def]
  linarith [unconditionalMeanWidthDeficitConst_lt_one hd]

/-- `unconditionalMeanWidthGainFactor d` is strictly less than `1` for every `d : ℕ`. -/
theorem unconditionalMeanWidthGainFactor_lt_one (d : ℕ) :
    unconditionalMeanWidthGainFactor d < 1 := by
  rw [unconditionalMeanWidthGainFactor_def]
  linarith [unconditionalMeanWidthDeficitConst_pos d]

end Constants

/-! ### Private geometric and measure-theoretic helpers -/

section PrivateHelpers

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using NeZero.pos d)

/-- Lower bound on the uniform-sphere probability mass of a spherical cap
`{θ ∈ S^{d-1} | ‖θ - θ₀‖ ≤ r}` for `d ≥ 2` and `0 < r ≤ 2`. -/
private lemma uniformSphereMeasure_cap_ge {d : ℕ} (hd : 2 ≤ d)
    (θ₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    sphereCapLowerConst d * r ^ (d - 1) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖θ.1 - θ₀.1‖ ≤ r} := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hd
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; linarith
  have hbeta_pos : 0 < ProbabilityTheory.beta a a := ProbabilityTheory.beta_pos ha ha
  have hθ₀_norm : ‖θ₀.1‖ = 1 := norm_eq_of_mem_sphere θ₀
  have hθ₀_ne : θ₀.1 ≠ 0 := by intro h; simp [h] at hθ₀_norm
  set s : ℝ := 1 - r ^ 2 / 2
  set u : ℝ := (s + 1) / 2
  have hu_eq : 1 - u = r ^ 2 / 4 := by dsimp [u, s]; ring
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set proj : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun θ ↦ ⟪θ₀.1, θ.1⟫_ℝ
  have hcap_eq : {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖θ.1 - θ₀.1‖ ≤ r} =
      {θ | s ≤ proj θ} := by
    ext θ; simp only [mem_ofPred_eq, proj]
    have hnorm_sq : ‖θ.1 - θ₀.1‖ ^ 2 = 2 - 2 * ⟪θ₀.1, θ.1⟫_ℝ := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere θ, hθ₀_norm, real_inner_comm]; ring
    constructor <;> intro h
    · have hsq : ‖θ.1 - θ₀.1‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (θ.1 - θ₀.1)]
      rw [hnorm_sq] at hsq; dsimp [s]; linarith
    · have hsq : ‖θ.1 - θ₀.1‖ ^ 2 ≤ r ^ 2 := by rw [hnorm_sq]; dsimp [s] at h; linarith
      nlinarith [norm_nonneg (θ.1 - θ₀.1)]
  rw [hcap_eq]
  have hmeas_proj : Measurable proj := by fun_prop
  have htail_ge : (σ.map proj).real (Ioi s) ≤ σ.real {θ | s ≤ proj θ} := by
    rw [measureReal_def, Measure.map_apply hmeas_proj measurableSet_Ioi, ← measureReal_def]
    exact measureReal_mono fun _ h ↦ le_of_lt h
  have : IsProbabilityMeasure (σ.map proj) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_proj.aemeasurable).mpr inferInstance
  have htail_eq : (σ.map proj).real (Ioi s) = TauCeti.regularizedIncompleteBeta a a (1 - u) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_map_inner_uniformSphereMeasure hfin hθ₀_ne s]
    simp only [finrank_euclideanSpace_fin, hθ₀_norm, mul_one]
    change 1 - TauCeti.regularizedIncompleteBeta a a u =
      TauCeti.regularizedIncompleteBeta a a (1 - u)
    rw [TauCeti.regularizedIncompleteBeta_symm ha ha]; ring
  have h1u_mem : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by rw [hu_eq]; positivity, by rw [hu_eq]; nlinarith⟩
  have h1u_pos : 0 < 1 - u := by rw [hu_eq]; positivity
  refine le_trans ?_ (htail_eq ▸ htail_ge)
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha ha h1u_mem]
  set m : ℝ := (1 - u) / 2
  have hm_pos : 0 < m := by positivity
  have hm_le_1u : m ≤ 1 - u := by dsimp [m]; linarith
  have hm_le_half : m ≤ 1 / 2 := by dsimp [m]; linarith [h1u_mem.2]
  have hint_left := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha ha
    (u := 0) (v := m) ⟨le_rfl, zero_le_one⟩ ⟨hm_pos.le, hm_le_1u.trans h1u_mem.2⟩
  have hint_right := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha ha
    (u := m) (v := 1 - u) ⟨hm_pos.le, hm_le_1u.trans h1u_mem.2⟩ h1u_mem
  have hsplit : (∫ t in (0 : ℝ)..m, t ^ (a - 1) * (1 - t) ^ (a - 1)) ≤
      ∫ t in (0 : ℝ)..(1 - u), t ^ (a - 1) * (1 - t) ^ (a - 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have hnn : 0 ≤ ∫ t in m..(1 - u), t ^ (a - 1) * (1 - t) ^ (a - 1) :=
      intervalIntegral.integral_nonneg hm_le_1u fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hm_pos.le.trans ht.1) _)
          (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans h1u_mem.2)) _)
    linarith
  have hfactor : ∀ t ∈ Ioo (0 : ℝ) m,
      ((1 / 2 : ℝ) ^ a) * t ^ (a - 1) ≤ t ^ (a - 1) * (1 - t) ^ (a - 1) := fun t ht ↦ by
    have hpow : (1 / 2 : ℝ) ^ a ≤ (1 - t) ^ (a - 1) := by
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans
          (Real.rpow_le_rpow (by norm_num) (by linarith [ht.2, hm_le_half]) (by linarith))
      · exact (Real.rpow_le_one (by norm_num) (by norm_num) ha.le).trans <|
          (Real.one_rpow (a - 1)).symm.trans_le
            (Real.rpow_le_rpow_of_nonpos (by linarith [ht.2, hm_le_half]) (by linarith [ht.1])
              (by linarith))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht.1.le _)
  have hint_pow : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) ^ a * t ^ (a - 1)) volume 0 m :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).const_mul _
  have hpow_int : (∫ t in (0 : ℝ)..m, (1 / 2 : ℝ) ^ a * t ^ (a - 1)) =
      (1 / 2 : ℝ) ^ a * (m ^ a / a) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), sub_add_cancel,
      Real.zero_rpow ha.ne', sub_zero]
  have hlow_int := hpow_int ▸
    intervalIntegral.integral_mono_on_of_le_Ioo hm_pos.le hint_pow hint_left hfactor
  have hm_val : (1 / 2 : ℝ) ^ a * (m ^ a / a) = 2 * (r / 4) ^ (d - 1) / ((d : ℝ) - 1) := by
    have hcomb : (1 / 2 : ℝ) ^ a * m ^ a = (r / 4) ^ (d - 1) := by
      rw [← Real.mul_rpow (by positivity) hm_pos.le,
        show (1 / 2 : ℝ) * m = (r / 4) ^ 2 by dsimp [m]; rw [hu_eq]; ring,
        ← Real.rpow_natCast (r / 4) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * a = ((d - 1 : ℕ) : ℝ) by
          dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
        Real.rpow_natCast]
    rw [mul_div_assoc', hcomb]
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
    dsimp [a]; field_simp [hd1_ne]
  have hdiv := div_le_div_of_nonneg_right (hm_val ▸ hlow_int.trans hsplit) hbeta_pos.le
  rw [div_div] at hdiv
  refine le_trans ?_ hdiv
  rw [sphereCapLowerConst_def, div_pow]
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have h4_ne : (4 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  have heq : 2 / (((d : ℝ) - 1) * (4 : ℝ) ^ (d - 1) * ProbabilityTheory.beta a a) * r ^ (d - 1) =
      2 * (r ^ (d - 1) / (4 : ℝ) ^ (d - 1)) / (((d : ℝ) - 1) * ProbabilityTheory.beta a a) := by
    field_simp [hd1_ne, h4_ne, hbeta_pos.ne']
  exact heq.le

/-- Strict Hahn–Banach separation for a point outside a convex body in a finite-dimensional real
inner product space, producing a unit outward normal `u ∈ S^{d-1}` with
`M.innerSupportFun u < ⟪x, u⟫_ℝ`. -/
private lemma exists_unit_innerSupportFun_lt {d : ℕ}
    {M : ConvexBody (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ (M : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, M.innerSupportFun u.1 < ⟪x, u.1⟫_ℝ := by
  obtain ⟨f, s, hfM, hfx⟩ := geometric_hahn_banach_closed_point M.convex M.isClosed hx
  let v : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hfv : ∀ y, f y = ⟪y, v⟫_ℝ := fun y ↦ by
    have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v) y = ⟪v, y⟫_ℝ :=
      InnerProductSpace.toDual_apply_apply
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [real_inner_comm]; exact h1
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨y₀, hy₀⟩ := M.nonempty
    have h1 := hfM y₀ hy₀
    rw [hfv, hv0, inner_zero_right] at h1
    rw [hfv, hv0, inner_zero_right] at hfx
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])⟩
  refine ⟨u, ?_⟩
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := M.exists_mem_inner_eq_innerSupportFun u.1
  rw [← hy₀_eq]
  have h1 : ⟪y₀, v⟫_ℝ < ⟪x, v⟫_ℝ := (hfv y₀ ▸ hfM y₀ hy₀).trans (hfv x ▸ hfx)
  have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hv_pos)
  simpa [u, real_inner_smul_right] using hmul

private lemma norm_le_of_mem_closedBall_zero {d : ℕ} {r : ℝ} {hr : 0 ≤ r}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) _ hr) :
    ‖x‖ ≤ r := by
  have hx' : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) _ hr : Set _) := hx
  rw [coe_closedBall, mem_closedBall_zero_iff] at hx'
  exact hx'

/-- Support-function cap deficit lower bound when `M ≤ closedBall 0 1` and
`δ = 1 - h_M(u) ∈ (0, 1]`: every `θ ∈ S^{d-1}` within chordal distance `√δ / 2` of `u` satisfies
`1 - h_M(θ) ≥ δ / 4`. -/
private lemma one_sub_innerSupportFun_ge_of_dist_le_half_sqrt {d : ℕ}
    {M : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hM : M ≤ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one)
    {u θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {δ : ℝ} (hδ_eq : δ = 1 - M.innerSupportFun u.1) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hθ : ‖θ.1 - u.1‖ ≤ Real.sqrt δ / 2) :
    δ / 4 ≤ 1 - M.innerSupportFun θ.1 := by
  have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  have hθ_norm : ‖θ.1‖ = 1 := norm_eq_of_mem_sphere θ
  set c : ℝ := ⟪θ.1, u.1⟫_ℝ
  set v : EuclideanSpace ℝ (Fin d) := θ.1 - c • u.1
  have hv_orth : ⟪u.1, v⟫_ℝ = 0 := by
    dsimp [v, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      real_inner_comm]
    ring
  have hnorm_diff_sq : ‖θ.1 - u.1‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hθ_norm, hu_norm]; ring
  have hdiff_sq_le : ‖θ.1 - u.1‖ ^ 2 ≤ δ / 4 := by
    have hsq := sq_le_sq₀ (norm_nonneg (θ.1 - u.1)) (by positivity) |>.mpr hθ
    rwa [div_pow, Real.sq_sqrt hδ_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have hc_ge : 7 / 8 ≤ c := by linarith
  have hc_le : c ≤ 1 := by
    have hcs := real_inner_le_norm θ.1 u.1
    rwa [hθ_norm, hu_norm, mul_one] at hcs
  have hv_sq : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    dsimp [v]
    rw [norm_sub_sq_real, hθ_norm, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one,
      real_inner_smul_right]
    dsimp [c]; ring
  have hv_norm_le : ‖v‖ ≤ Real.sqrt δ / 2 := by
    refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
    rw [hv_sq, div_pow, Real.sq_sqrt hδ_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    nlinarith
  have hsup_le : M.innerSupportFun θ.1 ≤ 1 - δ / 4 := by
    refine M.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hx_norm : ‖x‖ ≤ 1 := norm_le_of_mem_closedBall_zero (hM hx)
    set t : ℝ := ⟪x, u.1⟫_ℝ
    set xperp : EuclideanSpace ℝ (Fin d) := x - t • u.1
    have hx_split : x = t • u.1 + xperp := by dsimp [xperp]; abel
    have hθ_split : θ.1 = c • u.1 + v := by dsimp [v]; abel
    have hxperp_orth : ⟪xperp, u.1⟫_ℝ = 0 := by
      dsimp [xperp, t]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; ring
    have hinner_eq : ⟪x, θ.1⟫_ℝ = t * c + ⟪xperp, v⟫_ℝ := by
      conv_lhs => rw [hx_split, hθ_split]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, real_inner_smul_left,
        hv_orth, real_inner_smul_right, hxperp_orth]
      ring
    have hxperp_sq : ‖xperp‖ ^ 2 = ‖x‖ ^ 2 - t ^ 2 := by
      dsimp [xperp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
        real_inner_smul_right]
      dsimp [t]; ring
    have ht_le : t ≤ 1 - δ := by
      have := M.inner_le_innerSupportFun u.1 hx
      linarith
    have hxperp_norm_le_one : ‖xperp‖ ≤ 1 := by
      refine (sq_le_sq₀ (norm_nonneg xperp) zero_le_one).mp ?_
      rw [hxperp_sq, one_pow]
      nlinarith [sq_nonneg t, norm_nonneg x]
    rw [hinner_eq]
    by_cases ht0 : t ≤ 0
    · have h1 : t * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 (by linarith)
      have h2 : ⟪xperp, v⟫_ℝ ≤ 1 * (Real.sqrt δ / 2) :=
        (real_inner_le_norm xperp v).trans
          (mul_le_mul hxperp_norm_le_one hv_norm_le (norm_nonneg v) zero_le_one)
      have hsqrt_le : Real.sqrt δ ≤ 1 := (Real.sqrt_le_sqrt hδ_le).trans_eq Real.sqrt_one
      linarith
    · push Not at ht0
      set b : ℝ := 1 - t
      have hb_ge : δ ≤ b := by dsimp [b]; linarith
      have hb_pos : 0 < b := hδ_pos.trans_le hb_ge
      have hxperp_le_sqrt : ‖xperp‖ ≤ Real.sqrt (2 * b) := by
        refine (sq_le_sq₀ (norm_nonneg xperp) (Real.sqrt_nonneg _)).mp ?_
        rw [hxperp_sq, Real.sq_sqrt (by positivity)]
        have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        dsimp [b]; nlinarith
      have hprod_le : ⟪xperp, v⟫_ℝ ≤ Real.sqrt (2 * b) * (Real.sqrt δ / 2) :=
        (real_inner_le_norm xperp v).trans
          (mul_le_mul hxperp_le_sqrt hv_norm_le (norm_nonneg v) (Real.sqrt_nonneg _))
      have hterm_le : Real.sqrt (2 * b) * (Real.sqrt δ / 2) ≤ (3 / 4 : ℝ) * b := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ_pos.le]
        nlinarith
      have htc_le : t * c ≤ t := by nlinarith
      dsimp [b] at hterm_le hb_ge
      linarith
  linarith

/-- Support-function cap deficit lower bound in the separated case `h_M(u) ≤ 0`: every
`θ ∈ S^{d-1}` with `‖θ - u‖ ≤ 1 / 2` satisfies `1 - h_M(θ) ≥ 1 / 2`. -/
private lemma one_sub_innerSupportFun_ge_half_of_innerSupportFun_nonpos {d : ℕ}
    {M : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hM : M ≤ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one)
    {u θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : M.innerSupportFun u.1 ≤ 0) (hθ : ‖θ.1 - u.1‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ 1 - M.innerSupportFun θ.1 := by
  have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  have hθ_norm : ‖θ.1‖ = 1 := norm_eq_of_mem_sphere θ
  set c : ℝ := ⟪θ.1, u.1⟫_ℝ
  set v : EuclideanSpace ℝ (Fin d) := θ.1 - c • u.1
  have hv_orth : ⟪u.1, v⟫_ℝ = 0 := by
    dsimp [v, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      real_inner_comm]
    ring
  have hnorm_diff_sq : ‖θ.1 - u.1‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hθ_norm, hu_norm]; ring
  have hdiff_sq_le : ‖θ.1 - u.1‖ ^ 2 ≤ 1 / 4 := by
    nlinarith [norm_nonneg (θ.1 - u.1)]
  have hc_ge : 7 / 8 ≤ c := by linarith
  have hc_le : c ≤ 1 := by
    have hcs := real_inner_le_norm θ.1 u.1
    rwa [hθ_norm, hu_norm, mul_one] at hcs
  have hv_sq : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    dsimp [v]
    rw [norm_sub_sq_real, hθ_norm, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one,
      real_inner_smul_right]
    dsimp [c]; ring
  have hv_norm_le : ‖v‖ ≤ 1 / 2 := by
    refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
    rw [hv_sq]; nlinarith
  have hsup_le : M.innerSupportFun θ.1 ≤ 1 / 2 := by
    refine M.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hx_norm : ‖x‖ ≤ 1 := norm_le_of_mem_closedBall_zero (hM hx)
    set t : ℝ := ⟪x, u.1⟫_ℝ
    set xperp : EuclideanSpace ℝ (Fin d) := x - t • u.1
    have hx_split : x = t • u.1 + xperp := by dsimp [xperp]; abel
    have hθ_split : θ.1 = c • u.1 + v := by dsimp [v]; abel
    have hxperp_orth : ⟪xperp, u.1⟫_ℝ = 0 := by
      dsimp [xperp, t]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; ring
    have hinner_eq : ⟪x, θ.1⟫_ℝ = t * c + ⟪xperp, v⟫_ℝ := by
      conv_lhs => rw [hx_split, hθ_split]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, real_inner_smul_left,
        hv_orth, real_inner_smul_right, hxperp_orth]
      ring
    have hxperp_sq : ‖xperp‖ ^ 2 = ‖x‖ ^ 2 - t ^ 2 := by
      dsimp [xperp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
        real_inner_smul_right]
      dsimp [t]; ring
    have ht_le : t ≤ 0 := (M.inner_le_innerSupportFun u.1 hx).trans hu
    have hxperp_norm_le_one : ‖xperp‖ ≤ 1 := by
      refine (sq_le_sq₀ (norm_nonneg xperp) zero_le_one).mp ?_
      rw [hxperp_sq, one_pow]
      nlinarith [sq_nonneg t, norm_nonneg x]
    rw [hinner_eq]
    have h1 : t * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht_le (by linarith)
    have h2 : ⟪xperp, v⟫_ℝ ≤ 1 * (1 / 2) :=
      (real_inner_le_norm xperp v).trans
        (mul_le_mul hxperp_norm_le_one hv_norm_le (norm_nonneg v) zero_le_one)
    linarith
  linarith

/-- Volume upper bound on a Euclidean spherical cap `{x ∈ B(0, 1) | 1 - h < ⟪x, u⟫_ℝ}` for any
unit vector `u` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) and any `h > 0`. -/
private lemma volume_euclidean_cap_le {d : ℕ} (hd : 2 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {h : ℝ} (hh : 0 < h) :
    volume {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 | 1 - h < ⟪x, u.1⟫_ℝ} ≤
      ENNReal.ofReal (h * (Real.sqrt (2 * h)) ^ (d - 1) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)) := by
  have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  let L := TauCeti.orthogonalLineEquiv u.1 hu_norm
  let cyl : Set ((ℝ ∙ u.1)ᗮ × ℝ) :=
    Metric.closedBall (0 : (ℝ ∙ u.1)ᗮ) (Real.sqrt (2 * h)) ×ˢ Ioc (1 - h) 1
  have hsub :
      {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 | 1 - h < ⟪x, u.1⟫_ℝ} ⊆
        L '' cyl := by
    intro x ⟨hx_ball, hx_gt⟩
    refine ⟨L.symm x, ⟨?_, ?_⟩, L.apply_symm_apply x⟩
    · rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      have hcoord : ‖x‖ ^ 2 = ‖(L.symm x).1‖ ^ 2 + ((L.symm x).2) ^ 2 := by
        have h := TauCeti.norm_add_smul_sq u.1 hu_norm (L.symm x).1 (L.symm x).2
        rw [← TauCeti.orthogonalLineEquiv_apply u.1 hu_norm, L.apply_symm_apply] at h
        exact h
      have ht_eq : (L.symm x).2 = ⟪x, u.1⟫_ℝ := by
        rw [TauCeti.orthogonalLineEquiv_symm_snd, real_inner_comm]
      have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx_ball
      have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have ht_le1 : (L.symm x).2 ≤ 1 := by
        rw [ht_eq]
        exact (real_inner_le_norm x u.1).trans (by rw [hu_norm, mul_one]; exact hx_le)
      have ht_gt : 1 - h < (L.symm x).2 := ht_eq ▸ hx_gt
      by_cases ht0 : 0 ≤ (L.symm x).2
      · nlinarith
      · have : 1 < h := by linarith
        nlinarith [sq_nonneg ((L.symm x).2)]
    · rw [mem_Ioc, TauCeti.orthogonalLineEquiv_symm_snd, real_inner_comm]
      refine ⟨hx_gt, (real_inner_le_norm x u.1).trans ?_⟩
      rw [hu_norm, mul_one]
      exact mem_closedBall_zero_iff.mp hx_ball
  have hdim_orth : Module.finrank ℝ (ℝ ∙ u.1)ᗮ = d - 1 := by
    have hadd := (ℝ ∙ u.1).finrank_add_finrank_orthogonal
    have hs : Module.finrank ℝ (ℝ ∙ u.1) = 1 :=
      finrank_span_singleton (by intro h0; simp [h0] at hu_norm)
    rw [finrank_euclideanSpace_fin] at hadd
    omega
  have horth_vol :
      volume.real (Metric.closedBall (0 : (ℝ ∙ u.1)ᗮ) 1) =
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) := by
    let φ : (ℝ ∙ u.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
      (stdOrthonormalBasis ℝ (ℝ ∙ u.1)ᗮ).equiv (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
        (finCongr hdim_orth)
    have hpre : φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 =
        Metric.closedBall (0 : (ℝ ∙ u.1)ᗮ) 1 := by ext y; simp
    rw [measureReal_def, measureReal_def,
      ← φ.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet, hpre]
  have hcyl_vol : volume (L '' cyl) =
      ENNReal.ofReal (h * (Real.sqrt (2 * h)) ^ (d - 1) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)) := by
    have hpre : L ⁻¹' (L '' cyl) = cyl := Set.preimage_image_eq _ L.injective
    have hmeas : NullMeasurableSet (L '' cyl) volume :=
      (L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_closedBall.prod measurableSet_Ioc)).nullMeasurableSet
    rw [← (TauCeti.measurePreserving_orthogonalLineEquiv u.1 hu_norm).measure_preimage hmeas,
      hpre, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]
    have hball_eq :
        volume (Metric.closedBall (0 : (ℝ ∙ u.1)ᗮ) (Real.sqrt (2 * h))) =
          ENNReal.ofReal ((Real.sqrt (2 * h)) ^ (d - 1) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)) := by
      have hreal := Measure.addHaar_real_closedBall' volume (0 : (ℝ ∙ u.1)ᗮ)
        (Real.sqrt_nonneg (2 * h))
      rw [hdim_orth, horth_vol] at hreal
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    rw [hball_eq, ← ENNReal.ofReal_mul (by positivity), mul_comm _ h, mul_assoc]
  exact (measure_mono hsub).trans_eq hcyl_vol

/-- Algebraic identity `(√δ) ^ (d - 1) * δ = δ ^ ((d + 1) / 2)` for `δ ≥ 0` and `1 ≤ d`. -/
private lemma sqrt_pow_mul_self_eq_rpow {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Real.sqrt δ) ^ (d - 1) * δ = δ ^ (((d : ℝ) + 1) / 2) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hexp : (((d : ℝ) + 1) / 2) ≠ 0 := by positivity
    rw [mul_zero, Real.zero_rpow hexp]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (δ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hδ_pos.le]
    calc δ ^ ((1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ)) * δ
        = δ ^ ((1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ)) * δ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = δ ^ ((1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) + 1) := (Real.rpow_add hδ_pos _ _).symm
      _ = δ ^ (((d : ℝ) + 1) / 2) := by
          congr 1
          have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            simpa using (Nat.cast_sub hd : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - (1 : ℕ))
          rw [hd1]; ring

end PrivateHelpers

/-! ### Normalized deficit inequality for convex bodies inside the unit ball -/

section NormalizedDeficit

/-- **Normalized mean-width vs volume-deficit inequality** (proved under standard Lean axioms, all
`d ≥ 2`):
for every convex body `M ≤ closedBall 0 zero_le_one` in `EuclideanSpace ℝ (Fin d)`,
`unconditionalMeanWidthDeficitConst d * (vol(B(0, 1) \ M) / vol(B(0, 1))) ≤ 1 - M.meanRadius`. -/
theorem one_sub_meanRadius_ge_of_le_unitBall {d : ℕ} (hd : 2 ≤ d)
    (M : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hM : M ≤ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one) :
    unconditionalMeanWidthDeficitConst d *
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \
            (M : Set (EuclideanSpace ℝ (Fin d)))) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
      1 - M.meanRadius := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  set E := EuclideanSpace ℝ (Fin d)
  set D : Set E := Metric.closedBall (0 : E) 1
  set σ := TauCeti.Probability.uniformSphereMeasure E
  have hD_pos : 0 < volume.real D := volume_real_closedBall_euclidean_pos d
  have hD1_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :=
    volume_real_closedBall_euclidean_pos (d - 1)
  have hc_pos : 0 < unconditionalMeanWidthDeficitConst d :=
    unconditionalMeanWidthDeficitConst_pos d
  have hdef_nonneg : ∀ θ : sphere (0 : E) 1, 0 ≤ 1 - M.innerSupportFun θ.1 := fun θ ↦ by
    have hle := M.innerSupportFun_mono hM θ.1
    rw [innerSupportFun_closedBall zero_le_one, norm_eq_of_mem_sphere θ, mul_one] at hle
    linarith
  have hdef_int : Integrable (fun θ : sphere (0 : E) 1 ↦ 1 - M.innerSupportFun θ.1) σ :=
    (integrable_const _).sub M.integrable_innerSupportFun_uniformSphereMeasure
  have hone_sub_mr :
      1 - M.meanRadius = ∫ θ : sphere (0 : E) 1, (1 - M.innerSupportFun θ.1) ∂σ := by
    rw [integral_sub (integrable_const _) M.integrable_innerSupportFun_uniformSphereMeasure,
      integral_const, probReal_univ, one_smul, ← meanRadius_def]
  have hfrac_le_one : volume.real (D \ (M : Set E)) / volume.real D ≤ 1 :=
    (div_le_one hD_pos).mpr (measureReal_mono sdiff_subset measure_closedBall_lt_top.ne)
  by_cases h0M : (0 : E) ∈ (M : Set E)
  · -- Case 2: `0 ∈ M`, so `δ(u) := 1 - h_M(u) ∈ [0, 1]`. Apply Vitali covering on `S^{d-1}`.
    set δ : sphere (0 : E) 1 → ℝ := fun u ↦ 1 - M.innerSupportFun u.1
    have hδ_le_one : ∀ u : sphere (0 : E) 1, δ u ≤ 1 := fun u ↦ by
      have h0 : (0 : ℝ) ≤ M.innerSupportFun u.1 := by
        simpa using M.inner_le_innerSupportFun u.1 h0M
      dsimp [δ]; linarith
    set t : Set (sphere (0 : E) 1) := {u | 0 < δ u}
    set r : sphere (0 : E) 1 → ℝ := fun u ↦ Real.sqrt (δ u) / 2
    have hr_nonneg : ∀ u ∈ t, 0 ≤ r u := fun _ _ ↦ by dsimp [r]; positivity
    have hr_pos : ∀ u ∈ t, 0 < r u := fun u hu ↦ by
      dsimp [r]; exact div_pos (Real.sqrt_pos.mpr hu) (by norm_num)
    have hr_le : ∀ u ∈ t, r u ≤ 1 / 2 := fun u _ ↦ by
      dsimp [r]
      have hsq : Real.sqrt (δ u) ≤ 1 := (Real.sqrt_le_sqrt (hδ_le_one u)).trans_eq Real.sqrt_one
      linarith
    obtain ⟨I, hIt, hI_disj, hI_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement
        (fun u : sphere (0 : E) 1 ↦ Metric.closedBall u (r u)) t r 2 (by norm_num)
        hr_nonneg (1 / 2) hr_le (fun u hu ↦ ⟨u, Metric.mem_closedBall_self (hr_nonneg u hu)⟩)
    -- `I` is countable because `sphere (0 : E) 1` is separable and open balls `ball u (r u)` are
    -- nonempty and pairwise disjoint.
    have hI_count : I.Countable := by
      have hopen_disj : I.PairwiseDisjoint (fun u : sphere (0 : E) 1 ↦ Metric.ball u (r u)) :=
        hI_disj.mono fun _ ↦ Metric.ball_subset_closedBall
      exact hopen_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
        (fun u hu ↦ ⟨u, Metric.mem_ball_self (hr_pos u (hIt hu))⟩)
    -- Step A: lower bound `ENNReal.ofReal (1 - M.meanRadius)` by the Vitali power sum.
    set c_low : ℝ := sphereCapLowerConst d * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (d - 1)
    have hc_low_pos : 0 < c_low := by
      have := sphereCapLowerConst_pos hd; positivity
    have hlow_sum :
        ∑' u : I, ENNReal.ofReal (c_low * (δ u.1) ^ (((d : ℝ) + 1) / 2)) ≤
          ENNReal.ofReal (1 - M.meanRadius) := by
      rw [hone_sub_mr, ofReal_integral_eq_lintegral_ofReal hdef_int
        (Eventually.of_forall hdef_nonneg)]
      calc ∑' u : I, ENNReal.ofReal (c_low * (δ u.1) ^ (((d : ℝ) + 1) / 2))
          ≤ ∑' u : I, ∫⁻ θ in Metric.closedBall u.1 (r u.1), ENNReal.ofReal (δ θ) ∂σ := by
            refine tsum_le_tsum fun u ↦ ?_
            have hu_t : u.1 ∈ t := hIt u.2
            have hδu_pos : 0 < δ u.1 := hu_t
            have hδu_le : δ u.1 ≤ 1 := hδ_le_one u.1
            have hcap_ge :
                sphereCapLowerConst d * (r u.1) ^ (d - 1) ≤
                  σ.real (Metric.closedBall u.1 (r u.1)) := by
              have hball_eq : Metric.closedBall u.1 (r u.1) =
                  {θ : sphere (0 : E) 1 | ‖θ.1 - u.1.1‖ ≤ r u.1} := by
                ext θ; simp [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
              rw [hball_eq]
              exact uniformSphereMeasure_cap_ge hd u.1 (hr_pos u.1 hu_t)
                ((hr_le u.1 hu_t).trans (by norm_num))
            have hpt : ∀ θ ∈ Metric.closedBall u.1 (r u.1),
                ENNReal.ofReal (δ u.1 / 4) ≤ ENNReal.ofReal (δ θ) := fun θ hθ ↦ by
              apply ENNReal.ofReal_le_ofReal
              have hdist : ‖θ.1 - u.1.1‖ ≤ Real.sqrt (δ u.1) / 2 := by
                simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, r] using hθ
              exact one_sub_innerSupportFun_ge_of_dist_le_half_sqrt hM rfl hδu_pos hδu_le hdist
            have hconst_le :
                ENNReal.ofReal (δ u.1 / 4) * σ (Metric.closedBall u.1 (r u.1)) ≤
                  ∫⁻ θ in Metric.closedBall u.1 (r u.1), ENNReal.ofReal (δ θ) ∂σ := by
              calc ENNReal.ofReal (δ u.1 / 4) * σ (Metric.closedBall u.1 (r u.1))
                  = ∫⁻ _ in Metric.closedBall u.1 (r u.1), ENNReal.ofReal (δ u.1 / 4) ∂σ := by
                    rw [setLIntegral_const]
                _ ≤ ∫⁻ θ in Metric.closedBall u.1 (r u.1), ENNReal.ofReal (δ θ) ∂σ :=
                    setLIntegral_mono' measurableSet_closedBall hpt
            refine le_trans ?_ hconst_le
            rw [← ENNReal.ofReal_toReal (measure_ne_top σ _), ← measureReal_def,
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hpow_id : c_low * (δ u.1) ^ (((d : ℝ) + 1) / 2) =
                (δ u.1 / 4) * (sphereCapLowerConst d * (r u.1) ^ (d - 1)) := by
              rw [← sqrt_pow_mul_self_eq_rpow (by omega : 1 ≤ d) hδu_pos.le]
              dsimp [c_low, r]; rw [div_pow, div_pow, one_pow]; ring
            rw [hpow_id]
            exact mul_le_mul_of_nonneg_left hcap_ge (by positivity)
        _ = ∫⁻ θ in ⋃ u ∈ I, Metric.closedBall u (r u), ENNReal.ofReal (δ θ) ∂σ :=
            (lintegral_biUnion hI_count (fun _ _ ↦ measurableSet_closedBall) hI_disj _).symm
        _ ≤ ∫⁻ θ, ENNReal.ofReal (δ θ) ∂σ := setLIntegral_le_lintegral _ _
    -- Step B: cover `D \ M` by Euclidean spherical caps of height `10 * δ u_i` (`u_i ∈ I`).
    have hcov_DM :
        D \ (M : Set E) ⊆
          ⋃ u ∈ I, {x ∈ D | 1 - 10 * δ u < ⟪x, u.1⟫_ℝ} := by
      intro x ⟨hxD, hxM⟩
      obtain ⟨u, hu_lt⟩ := exists_unit_innerSupportFun_lt hxM
      have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxD
      have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
      have hxu_le : ⟪x, u.1⟫_ℝ ≤ 1 :=
        (real_inner_le_norm x u.1).trans (by rw [hu_norm, mul_one]; exact hx_norm)
      have hu_t : u ∈ t := by change 0 < 1 - M.innerSupportFun u.1; linarith
      obtain ⟨v, hvI, hne, hru_le⟩ := hI_cov u hu_t
      have hv_t : v ∈ t := hIt hvI
      have hδv_pos : 0 < δ v := hv_t
      have hv_norm : ‖v.1‖ = 1 := norm_eq_of_mem_sphere v
      have hdist_uv : ‖u.1 - v.1‖ ≤ 3 * r v := by
        have h := dist_le_add_of_nonempty_closedBall_inter_closedBall hne
        rw [Subtype.dist_eq, dist_eq_norm] at h
        linarith
      have hδu_le_4 : δ u ≤ 4 * δ v := by
        have hsq : Real.sqrt (δ u) ≤ 2 * Real.sqrt (δ v) := by dsimp [r] at hru_le; linarith
        have hsq2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hsq
        rw [Real.sq_sqrt hu_t.le, mul_pow, Real.sq_sqrt hδv_pos.le] at hsq2
        linarith
      have hxu_diff_sq : ‖x - u.1‖ ^ 2 < 2 * δ u := by
        rw [norm_sub_sq_real, hu_norm]
        have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have h1 : 1 - ⟪x, u.1⟫_ℝ < δ u := by dsimp [δ]; linarith
        nlinarith
      have hxu_norm : ‖x - u.1‖ < Real.sqrt (8 * δ v) := by
        refine (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by positivity)]
        linarith
      have hdist_uv_sq : ‖u.1 - v.1‖ ^ 2 ≤ (9 / 4 : ℝ) * δ v := by
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist_uv
        dsimp [r] at hsq
        rw [mul_pow, div_pow, Real.sq_sqrt hδv_pos.le] at hsq
        linarith
      have hprod_bound : ‖x - u.1‖ * ‖u.1 - v.1‖ ≤ (9 / 2 : ℝ) * δ v := by
        have h1 : ‖x - u.1‖ * ‖u.1 - v.1‖ ≤ Real.sqrt (8 * δ v) * (3 * r v) :=
          mul_le_mul hxu_norm.le hdist_uv (norm_nonneg _) (Real.sqrt_nonneg _)
        refine h1.trans ?_
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        dsimp [r]
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt hδv_pos.le]
        nlinarith
      have hdecomp :
          1 - ⟪x, v.1⟫_ℝ =
            (1 - ⟪x, u.1⟫_ℝ) + ⟪x - u.1, u.1 - v.1⟫_ℝ + (1 / 2 : ℝ) * ‖u.1 - v.1‖ ^ 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, norm_sub_sq_real, hu_norm, hv_norm,
          real_inner_self_eq_norm_sq, hu_norm]
        ring
      have hinner_le : ⟪x - u.1, u.1 - v.1⟫_ℝ ≤ (9 / 2 : ℝ) * δ v :=
        (real_inner_le_norm (x - u.1) (u.1 - v.1)).trans hprod_bound
      have h1_sub_lt : 1 - ⟪x, v.1⟫_ℝ < 10 * δ v := by
        have hlt1 : 1 - ⟪x, u.1⟫_ℝ < δ u := by dsimp [δ]; linarith
        linarith
      exact mem_biUnion hvI ⟨hxD, by linarith⟩
    -- Step C: combine countable subadditivity with Euclidean cap volume upper bound.
    set C_up : ℝ := 10 * (Real.sqrt 20) ^ (d - 1) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)
    have hC_up_pos : 0 < C_up := by
      have hsq20 : (0 : ℝ) < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    have hvol_le :
        volume (D \ (M : Set E)) ≤
          ENNReal.ofReal (C_up / c_low) * ENNReal.ofReal (1 - M.meanRadius) := by
      calc volume (D \ (M : Set E))
          ≤ volume (⋃ u ∈ I, {x ∈ D | 1 - 10 * δ u < ⟪x, u.1⟫_ℝ}) := measure_mono hcov_DM
        _ ≤ ∑' u : I, volume {x ∈ D | 1 - 10 * δ u.1 < ⟪x, u.1.1⟫_ℝ} :=
            measure_biUnion_le volume hI_count _
        _ ≤ ∑' u : I, ENNReal.ofReal (C_up * (δ u.1) ^ (((d : ℝ) + 1) / 2)) := by
            refine tsum_le_tsum fun u ↦ ?_
            have hδu_pos : 0 < δ u.1 := hIt u.2
            have hcap_up := volume_euclidean_cap_le hd u.1 (h := 10 * δ u.1) (by positivity)
            refine hcap_up.trans_eq (congrArg ENNReal.ofReal ?_)
            have hsq : Real.sqrt (2 * (10 * δ u.1)) = Real.sqrt 20 * Real.sqrt (δ u.1) := by
              rw [show (2 : ℝ) * (10 * δ u.1) = 20 * δ u.1 by ring,
                Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)]
            rw [hsq, mul_pow, ← sqrt_pow_mul_self_eq_rpow (by omega : 1 ≤ d) hδu_pos.le]
            dsimp [C_up]; ring
        _ = ∑' u : I,
              ENNReal.ofReal (C_up / c_low) *
                ENNReal.ofReal (c_low * (δ u.1) ^ (((d : ℝ) + 1) / 2)) := by
            refine tsum_congr fun u ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hc_low_pos.ne']
        _ = ENNReal.ofReal (C_up / c_low) *
              ∑' u : I, ENNReal.ofReal (c_low * (δ u.1) ^ (((d : ℝ) + 1) / 2)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (C_up / c_low) * ENNReal.ofReal (1 - M.meanRadius) := by
            gcongr
    have hmr_nonneg : 0 ≤ 1 - M.meanRadius := by
      rw [hone_sub_mr]; exact integral_nonneg hdef_nonneg
    have hvol_real_le : volume.real (D \ (M : Set E)) ≤ (C_up / c_low) * (1 - M.meanRadius) := by
      rw [← ENNReal.ofReal_mul (by positivity)] at hvol_le
      rw [measureReal_def,
        ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (C_up / c_low) * (1 - M.meanRadius))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    have hc_le_ratio : unconditionalMeanWidthDeficitConst d ≤ c_low * volume.real D / C_up := by
      rw [unconditionalMeanWidthDeficitConst_def, ite_eq_right (by omega)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hstep1 :
        (c_low * volume.real D / C_up) * (volume.real (D \ (M : Set E)) / volume.real D) ≤
          1 - M.meanRadius := by
      have hmul := mul_le_mul_of_nonneg_left hvol_real_le (by positivity : 0 ≤ c_low / C_up)
      have hlhs : (c_low * volume.real D / C_up) * (volume.real (D \ (M : Set E)) / volume.real D) =
          (c_low / C_up) * volume.real (D \ (M : Set E)) := by
        field_simp [hD_pos.ne', hC_up_pos.ne']
      have hrhs : (c_low / C_up) * ((C_up / c_low) * (1 - M.meanRadius)) = 1 - M.meanRadius := by
        field_simp [hc_low_pos.ne', hC_up_pos.ne']
      rw [hlhs]; exact hmul.trans_eq hrhs
    exact (mul_le_mul_of_nonneg_right hc_le_ratio (by positivity)).trans hstep1
  · -- Case 1: `0 ∉ M`, so strict separation gives `u₀ ∈ S^{d-1}` with `h_M(u₀) < 0`.
    obtain ⟨u₀, hu₀⟩ := exists_unit_innerSupportFun_lt h0M
    rw [inner_zero_left] at hu₀
    set C0 : Set (sphere (0 : E) 1) := {θ | ‖θ.1 - u₀.1‖ ≤ 1 / 2}
    have hC0_meas : MeasurableSet C0 :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hC0_lower : ∀ θ ∈ C0, (1 / 2 : ℝ) ≤ 1 - M.innerSupportFun θ.1 := fun θ hθ ↦
      one_sub_innerSupportFun_ge_half_of_innerSupportFun_nonpos hM hu₀.le hθ
    have hint_ge : (1 / 2 : ℝ) * σ.real C0 ≤ 1 - M.meanRadius := by
      rw [hone_sub_mr]
      calc (1 / 2 : ℝ) * σ.real C0
          = ∫ _ in C0, (1 / 2 : ℝ) ∂σ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ θ in C0, (1 - M.innerSupportFun θ.1) ∂σ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hdef_int.integrableOn hC0_meas hC0_lower
        _ ≤ ∫ θ, (1 - M.innerSupportFun θ.1) ∂σ :=
            setIntegral_le_integral hdef_int (Eventually.of_forall hdef_nonneg)
    have hcap := uniformSphereMeasure_cap_ge hd u₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hc_le_case1 :
        unconditionalMeanWidthDeficitConst d ≤
          (1 / 2 : ℝ) * sphereCapLowerConst d * (1 / 2 : ℝ) ^ (d - 1) := by
      rw [unconditionalMeanWidthDeficitConst_def, ite_eq_right (by omega)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    calc unconditionalMeanWidthDeficitConst d * (volume.real (D \ (M : Set E)) / volume.real D)
        ≤ unconditionalMeanWidthDeficitConst d * 1 :=
          mul_le_mul_of_nonneg_left hfrac_le_one hc_pos.le
      _ = unconditionalMeanWidthDeficitConst d := mul_one _
      _ ≤ (1 / 2 : ℝ) * (sphereCapLowerConst d * (1 / 2 : ℝ) ^ (d - 1)) := by
          linarith [hc_le_case1]
      _ ≤ (1 / 2 : ℝ) * σ.real C0 :=
          mul_le_mul_of_nonneg_left hcap (by positivity)
      _ ≤ 1 - M.meanRadius := hint_ge

end NormalizedDeficit

/-! ### Unconditional mean-width gain and two-scale iterated Steiner gain -/

section UnconditionalGain

/-- **Unconditional (under standard Lean axioms) mean-width gain inequality**: for every positive
dimension `d ≥ 1`
(`[NeZero d]`), every `ε ≥ 0`, and every convex body `K : ConvexBody (EuclideanSpace ℝ (Fin d))`
having the same volume as the unit ball and contained in `closedBall 0 (1 + ε)`,
`K.meanRadius - 1 ≤ unconditionalMeanWidthGainFactor d * ε`. -/
theorem meanRadius_sub_one_le_unconditionalMeanWidthGainFactor_mul {d : ℕ} [NeZero d]
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hK : K ≤ closedBall (0 : EuclideanSpace ℝ (Fin d)) _ (by linarith : 0 ≤ 1 + ε)) :
    K.meanRadius - 1 ≤ unconditionalMeanWidthGainFactor d * ε := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  by_cases hd1 : d = 1
  · subst hd1
    have hvol1 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
      rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
      simp [Nat.doubleFactorial]
    rw [meanRadius_eq_half_volume_finOne, hvol, hvol1, unconditionalMeanWidthGainFactor_one]
    norm_num
  · have hd2 : 2 ≤ d := by have := NeZero.pos d; omega
    set r : ℝ := (1 + ε)⁻¹
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hr_pos : 0 < r := inv_pos.mpr h1ε_pos
    have hr_le_one : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    set M : ConvexBody (EuclideanSpace ℝ (Fin d)) := r • K
    have hM_le : M ≤ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one := by
      intro y hy
      rw [← SetLike.mem_coe, coe_smul, mem_smul_set] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx_norm : ‖x‖ ≤ 1 + ε := norm_le_of_mem_closedBall_zero (hK hx)
      have hnorm_le : ‖r • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        calc r * ‖x‖ ≤ r * (1 + ε) := mul_le_mul_of_nonneg_left hx_norm hr_pos.le
          _ = 1 := inv_mul_cancel₀ h1ε_pos.ne'
      change r • x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one : Set _)
      rw [coe_closedBall, mem_closedBall_zero_iff]
      exact hnorm_le
    have hdef := one_sub_meanRadius_ge_of_le_unitBall hd2 M hM_le
    set D : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    have hD_pos : 0 < volume.real D := volume_real_closedBall_euclidean_pos d
    have hM_vol : volume.real (M : Set (EuclideanSpace ℝ (Fin d))) = r ^ d * volume.real D := by
      rw [show (M : Set (EuclideanSpace ℝ (Fin d))) = r • (K : Set _) from coe_smul r K,
        measureReal_def, Measure.addHaar_smul_of_nonneg volume hr_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _), finrank_euclideanSpace_fin,
        ← measureReal_def, hvol]
    have hsdiff_vol :
        volume.real (D \ (M : Set (EuclideanSpace ℝ (Fin d)))) = (1 - r ^ d) * volume.real D := by
      have hM_sub : (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ D := fun x hx ↦
        mem_closedBall_zero_iff.mpr (norm_le_of_mem_closedBall_zero (hM_le hx))
      rw [measureReal_sdiff hM_sub M.isClosed.measurableSet measure_closedBall_lt_top.ne, hM_vol]
      ring
    have hfrac : volume.real (D \ (M : Set (EuclideanSpace ℝ (Fin d)))) / volume.real D =
        1 - r ^ d := by
      rw [hsdiff_vol, mul_div_cancel_right₀ _ hD_pos.ne']
    have hr_pow_le : r ^ d ≤ r := by
      have : r ^ d ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le_one (by omega)
      simpa using this
    have hM_mr : M.meanRadius = r * K.meanRadius := meanRadius_smul_of_nonneg hr_pos.le K
    rw [hfrac, hM_mr] at hdef
    have hc_pos := unconditionalMeanWidthDeficitConst_pos d
    have hstep : unconditionalMeanWidthDeficitConst d * (1 - r) ≤ 1 - r * K.meanRadius :=
      (mul_le_mul_of_nonneg_left (by linarith : 1 - r ≤ 1 - r ^ d) hc_pos.le).trans hdef
    have hmul := mul_le_mul_of_nonneg_left hstep h1ε_pos.le
    have hlhs : (1 + ε) * (unconditionalMeanWidthDeficitConst d * (1 - r)) =
        unconditionalMeanWidthDeficitConst d * ε := by
      have h1r : (1 + ε) * (1 - r) = ε := by dsimp [r]; field_simp [h1ε_pos.ne']; ring
      calc (1 + ε) * (unconditionalMeanWidthDeficitConst d * (1 - r))
          = unconditionalMeanWidthDeficitConst d * ((1 + ε) * (1 - r)) := by ring
        _ = unconditionalMeanWidthDeficitConst d * ε := by rw [h1r]
    have hrhs : (1 + ε) * (1 - r * K.meanRadius) = 1 + ε - K.meanRadius := by
      dsimp [r]; field_simp [h1ε_pos.ne']
    rw [hlhs, hrhs] at hmul
    rw [unconditionalMeanWidthGainFactor_def]
    linarith

/-- **Unconditional (under standard Lean axioms) two-scale iterated Steiner mean-width gain
(centered-support-norm
form)**: for every positive dimension `d ≥ 1` (`[NeZero d]`), unit-volume convex body `K`,
direction sequence `u`, and `n m : ℕ`,
`L(S_{n+m} K) - 1 ≤ unconditionalMeanWidthGainFactor d *`
`(L(S_n K) - 1 + ‖h_{B_{n, n+m}(S_n K)}‖_∞)`. -/
theorem meanRadius_iteratedSteinerSymmetral_add_sub_one_le_norm {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ) :
    (K.iteratedSteinerSymmetral u (n + m)).meanRadius - 1 ≤
      unconditionalMeanWidthGainFactor d *
        ((K.iteratedSteinerSymmetral u n).meanRadius - 1 +
          ‖((K.iteratedSteinerSymmetral u n).iteratedMinkowskiSymmetral
              (fun k ↦ u (n + k)) m).centeredSupportFunSphere‖) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  set Sn := K.iteratedSteinerSymmetral u n
  set Bm := Sn.iteratedMinkowskiSymmetral (fun k ↦ u (n + k)) m
  set ε : ℝ := Sn.meanRadius - 1 + ‖Bm.centeredSupportFunSphere‖
  have h1 : 0 ≤ Sn.meanRadius - 1 :=
    sub_nonneg.mpr (one_le_meanRadius_iteratedSteinerSymmetral hvol u n)
  have hε : 0 ≤ ε := add_nonneg h1 (norm_nonneg Bm.centeredSupportFunSphere)
  have hle_Bm : K.iteratedSteinerSymmetral u (n + m) ≤ Bm := by
    rw [iteratedSteinerSymmetral_add]
    exact Sn.iteratedSteinerSymmetral_le_iteratedMinkowskiSymmetral (fun k ↦ u (n + k)) m
  have hrad : Bm.meanRadius + ‖Bm.centeredSupportFunSphere‖ = 1 + ε := by
    dsimp [ε, Bm]; rw [Sn.meanRadius_iteratedMinkowskiSymmetral]; ring
  have hsub : K.iteratedSteinerSymmetral u (n + m) ≤
      closedBall (0 : EuclideanSpace ℝ (Fin d)) _ (by linarith : 0 ≤ 1 + ε) := by
    intro x hx
    have hnorm : ‖x‖ ≤ 1 + ε := by
      rw [← hrad]
      exact norm_le_of_mem_closedBall_zero
        ((hle_Bm.trans Bm.le_closedBall_meanRadius_add_norm_centeredSupportFunSphere) hx)
    change x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) _ (by linarith : 0 ≤ 1 + ε) : Set _)
    rwa [coe_closedBall, mem_closedBall_zero_iff]
  exact meanRadius_sub_one_le_unconditionalMeanWidthGainFactor_mul
    ((K.volume_iteratedSteinerSymmetral u (n + m)).trans hvol) hε hsub

/-- **Unconditional (under standard Lean axioms) two-scale iterated Steiner mean-width gain
(Hausdorff-distance form)**:
for every positive dimension `d ≥ 1` (`[NeZero d]`), unit-volume convex body `K`, direction sequence
`u`, and `n m : ℕ`,
`L(S_{n+m} K) - 1 ≤ unconditionalMeanWidthGainFactor d *`
`(L(S_n K) - 1 + dist (B_{n, n+m}(S_n K)) (B(0, L(S_n K))))`. -/
theorem meanRadius_iteratedSteinerSymmetral_add_sub_one_le {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ) :
    (K.iteratedSteinerSymmetral u (n + m)).meanRadius - 1 ≤
      unconditionalMeanWidthGainFactor d *
        ((K.iteratedSteinerSymmetral u n).meanRadius - 1 +
          dist ((K.iteratedSteinerSymmetral u n).iteratedMinkowskiSymmetral
              (fun k ↦ u (n + k)) m)
            (closedBall (0 : EuclideanSpace ℝ (Fin d))
              _ (K.iteratedSteinerSymmetral u n).meanRadius_nonneg)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  set Sn := K.iteratedSteinerSymmetral u n
  set Bm := Sn.iteratedMinkowskiSymmetral (fun k ↦ u (n + k)) m
  have hdist_eq :
      dist Bm (closedBall (0 : EuclideanSpace ℝ (Fin d)) _ Sn.meanRadius_nonneg) =
        ‖Bm.centeredSupportFunSphere‖ := by
    rw [dist_eq_norm_innerSupportFunSphere_sub]
    congr 1
    ext θ
    simp only [ContinuousMap.sub_apply, innerSupportFunSphere_apply, centeredSupportFunSphere_apply,
      centeredSupportFun_apply, innerSupportFun_closedBall Sn.meanRadius_nonneg,
      norm_eq_of_mem_sphere θ, mul_one, Bm, Sn.meanRadius_iteratedMinkowskiSymmetral]
  rw [hdist_eq]
  exact meanRadius_iteratedSteinerSymmetral_add_sub_one_le_norm K hvol u n m

end UnconditionalGain

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness in dimension `1`: every unit-volume convex body in
`EuclideanSpace ℝ (Fin 1)` achieves exact equality `K.meanRadius - 1 = 0` in the unconditional
mean-width gain inequality. -/
theorem unconditionalMeanWidthGain_finOne_eq
    (K : ConvexBody (EuclideanSpace ℝ (Fin 1)))
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 1))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) (ε : ℝ) :
    K.meanRadius - 1 = unconditionalMeanWidthGainFactor 1 * ε := by
  have hvol1 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
    simp [Nat.doubleFactorial]
  rw [meanRadius_eq_half_volume_finOne, hvol, hvol1, unconditionalMeanWidthGainFactor_one]
  norm_num

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exists a full-dimensional convex body
`M ≤ closedBall 0 1` (the closed disk of radius `1 / 2`) with strictly positive volume deficit
and strictly positive mean-radius deficit satisfying `one_sub_meanRadius_ge_of_le_unitBall`. -/
theorem exists_convexBody_unconditionalMeanWidthGain_witness_finTwo :
    ∃ M : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (interior (M : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      M ≤ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one ∧
      0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
            (M : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      unconditionalMeanWidthDeficitConst 2 *
          (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
              (M : Set (EuclideanSpace ℝ (Fin 2)))) /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
        1 - M.meanRadius ∧
      0 < 1 - M.meanRadius := by
  let M : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hM_int : (interior (M : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨0, by
      rw [coe_closedBall]
      exact mem_interior_iff_mem_nhds.mpr
        (closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))⟩
  have hM_le : M ≤ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one := fun x hx ↦ by
    have hnorm : ‖x‖ ≤ 1 := by
      have := norm_le_of_mem_closedBall_zero hx
      linarith
    change x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one : Set _)
    rwa [coe_closedBall, mem_closedBall_zero_iff]
  have hD_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    volume_real_closedBall_euclidean_pos 2
  have hM_vol : volume.real (M : Set (EuclideanSpace ℝ (Fin 2))) =
      (1 / 4 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [coe_closedBall, Measure.addHaar_real_closedBall' volume 0 (by norm_num : (0 : ℝ) ≤ 1 / 2),
      finrank_euclideanSpace_fin]
    norm_num
  have hM_sub : (M : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦
    mem_closedBall_zero_iff.mpr (norm_le_of_mem_closedBall_zero (hM_le hx))
  have hdiff_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      (M : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [measureReal_sdiff hM_sub M.isClosed.measurableSet measure_closedBall_lt_top.ne, hM_vol]
    linarith
  have hmr : M.meanRadius = 1 / 2 :=
    meanRadius_closedBall (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨M, hM_int, hM_le, hdiff_pos, one_sub_meanRadius_ge_of_le_unitBall le_rfl M hM_le, ?_⟩
  linarith

end Witnesses

end ConvexBody
