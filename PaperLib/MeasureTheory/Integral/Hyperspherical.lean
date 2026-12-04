/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hyperspherical and Radial Integral Formulas

This module derives explicit radial and hyperspherical integration formulas on finite-dimensional
real inner product spaces, `EuclideanSpace ℝ ι` (including `EuclideanSpace ℝ (Fin n)`), and
finite Cartesian coordinate spaces `ι → ℝ` and `Fin n → ℝ` equipped with Lebesgue measure.

## Main declarations

- `InnerProductSpace.integral_radial_eq`: radial integration over a nontrivial finite-dimensional
  real inner product space `E`, expressing `∫ x : E, f ‖x‖` in terms of the surface area
  $2 \pi^{d/2} / \Gamma(d/2)$ of $S^{d-1}$ and `∫ r in Set.Ioi 0, r ^ (d - 1) * f r`.
- `InnerProductSpace.setIntegral_ball_radial_eq`,
  `InnerProductSpace.setIntegral_closedBall_radial_eq`: radial integration over open and closed
  balls `Metric.ball (0 : E) A` and `Metric.closedBall (0 : E) A`.
- `EuclideanSpace.integral_radial`, `EuclideanSpace.setIntegral_ball_radial`,
  `EuclideanSpace.integral_radial_fin`, `EuclideanSpace.setIntegral_ball_radial_fin`:
  specializations to `EuclideanSpace ℝ ι` (`[Fintype ι] [Nonempty ι]`) and
  `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`).
- `MeasureTheory.integral_sum_sq`, `MeasureTheory.setIntegral_sum_sq_lt`,
  `MeasureTheory.integral_sum_sq_fin`, `MeasureTheory.setIntegral_sum_sq_lt_fin`:
  hyperspherical coordinate formulas for functions of $\sum_i r_i^2$ on `ι → ℝ` and
  `Fin n → ℝ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

private lemma finrank_mul_volume_real_unitBall :
    (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1) =
      2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd2_ne : (d : ℝ) / 2 ≠ 0 := div_ne_zero hd_ne two_ne_zero
  have hvol : (volume : Measure E).real (Metric.ball (0 : E) 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  rw [hvol, hpi, Real.Gamma_add_one hd2_ne]
  have hgamma_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hd_ne, hgamma_ne]

/-- Radial integration formula on a nontrivial finite-dimensional real inner product space `E`:
integrating `x ↦ f ‖x‖` over `E` with respect to canonical Lebesgue volume reduces to integrating
`r ^ (finrank ℝ E - 1) * f r` over `(0, ∞)` multiplied by the surface area
$2 \pi^{d/2} / \Gamma(d/2)$ of the unit sphere. -/
theorem integral_radial_eq (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ =
      (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * f r := by
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E) f]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [finrank_mul_volume_real_unitBall]

/-- Radial integration formula over the open ball `Metric.ball (0 : E) A` in a nontrivial
finite-dimensional real inner product space `E`. -/
theorem setIntegral_ball_radial_eq (A : ℝ) (f : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : E) A, f ‖x‖ =
      (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
      ∫ r in Set.Ioo (0 : ℝ) A, r ^ (Module.finrank ℝ E - 1) * f r := by
  rw [← MeasureTheory.integral_indicator measurableSet_ball]
  have hind : (Metric.ball (0 : E) A).indicator (fun x ↦ f ‖x‖) =
      fun x ↦ (Set.Iio A).indicator f ‖x‖ := by
    ext x
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [hind, integral_radial_eq]
  congr 1
  have hr : ∀ r : ℝ, r ^ (Module.finrank ℝ E - 1) * (Set.Iio A).indicator f r =
      (Set.Iio A).indicator (fun t ↦ t ^ (Module.finrank ℝ E - 1) * f t) r := by
    intro r
    by_cases h : r < A <;> simp [h]
  simp_rw [hr]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]

/-- Radial integration formula over the closed ball `Metric.closedBall (0 : E) A` in a nontrivial
finite-dimensional real inner product space `E`. -/
theorem setIntegral_closedBall_radial_eq (A : ℝ) (f : ℝ → ℝ) :
    ∫ x in Metric.closedBall (0 : E) A, f ‖x‖ =
      (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
      ∫ r in Set.Ioo (0 : ℝ) A, r ^ (Module.finrank ℝ E - 1) * f r := by
  rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
  have hind : (Metric.closedBall (0 : E) A).indicator (fun x ↦ f ‖x‖) =
      fun x ↦ (Set.Iic A).indicator f ‖x‖ := by
    ext x
    simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [hind, integral_radial_eq]
  congr 1
  have hr : ∀ r : ℝ, r ^ (Module.finrank ℝ E - 1) * (Set.Iic A).indicator f r =
      (Set.Iic A).indicator (fun t ↦ t ^ (Module.finrank ℝ E - 1) * f t) r := by
    intro r
    by_cases h : r ≤ A <;> simp [h]
  simp_rw [hr]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

end InnerProductSpace

namespace EuclideanSpace

/-- Radial integration formula on `EuclideanSpace ℝ ι` for a nonempty finite index type `ι`. -/
theorem integral_radial {ι : Type*} [Fintype ι] [Nonempty ι] (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ ι, f ‖x‖ =
      (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (Fintype.card ι - 1) * f r := by
  rw [InnerProductSpace.integral_radial_eq, finrank_euclideanSpace]

/-- Radial integration formula over `Metric.ball (0 : EuclideanSpace ℝ ι) A` for a nonempty
finite index type `ι`. -/
theorem setIntegral_ball_radial {ι : Type*} [Fintype ι] [Nonempty ι] (A : ℝ) (f : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ ι) A, f ‖x‖ =
      (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
      ∫ r in Set.Ioo (0 : ℝ) A, r ^ (Fintype.card ι - 1) * f r := by
  rw [InnerProductSpace.setIntegral_ball_radial_eq, finrank_euclideanSpace]

/-- Radial integration formula on `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
theorem integral_radial_fin {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * f r := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using integral_radial (ι := Fin n) f

/-- Radial integration formula over `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) A` for `1 ≤ n`. -/
theorem setIntegral_ball_radial_fin {n : ℕ} (hn : 1 ≤ n) (A : ℝ) (f : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) A, f ‖x‖ =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      ∫ r in Set.Ioo (0 : ℝ) A, r ^ (n - 1) * f r := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using setIntegral_ball_radial (ι := Fin n) A f

end EuclideanSpace

namespace MeasureTheory

private lemma norm_toLp_sq_eq_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    ‖WithLp.toLp 2 r‖ ^ 2 = ∑ a : ι, (r a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Hyperspherical integration formula for functions of `∑ a, (r a) ^ 2` over `ι → ℝ` with a
nonempty finite index type `ι`. -/
theorem integral_sum_sq {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ) :
    ∫ r : ι → ℝ, g (∑ a, (r a) ^ 2) =
      (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
      ∫ R in Set.Ioi (0 : ℝ), R ^ (Fintype.card ι - 1) * g (R ^ 2) := by
  have hmp := PiLp.volume_preserving_toLp ι
  have hemb := (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  have hcomp :
      (∫ r : ι → ℝ, g (∑ a, (r a) ^ 2)) =
        ∫ x : EuclideanSpace ℝ ι, g (‖x‖ ^ 2) := by
    rw [← hmp.integral_comp hemb (fun x : EuclideanSpace ℝ ι ↦ g (‖x‖ ^ 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    simp [norm_toLp_sq_eq_sum]
  rw [hcomp, EuclideanSpace.integral_radial (ι := ι) (fun R ↦ g (R ^ 2))]

/-- Hyperspherical integration formula for functions of `∑ a, (r a) ^ 2` over the Euclidean ball
`{r : ι → ℝ | ∑ a, (r a) ^ 2 < A ^ 2}` (`0 < A`) for a nonempty finite index type `ι`. -/
theorem setIntegral_sum_sq_lt {ι : Type*} [Fintype ι] [Nonempty ι] {A : ℝ} (hA : 0 < A)
    (g : ℝ → ℝ) :
    ∫ r in {r : ι → ℝ | ∑ a, (r a) ^ 2 < A ^ 2}, g (∑ a, (r a) ^ 2) =
      (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
      ∫ R in Set.Ioo (0 : ℝ) A, R ^ (Fintype.card ι - 1) * g (R ^ 2) := by
  have hmp := PiLp.volume_preserving_toLp ι
  have hemb := (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  have hpre :
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ ι) A =
      {r : ι → ℝ | ∑ a, (r a) ^ 2 < A ^ 2} := by
    ext r
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
      ← norm_toLp_sq_eq_sum]
    exact (sq_lt_sq₀ (norm_nonneg _) hA.le).symm
  have hcomp :
      (∫ r in {r : ι → ℝ | ∑ a, (r a) ^ 2 < A ^ 2}, g (∑ a, (r a) ^ 2)) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ ι) A, g (‖x‖ ^ 2) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb hemb (fun x : EuclideanSpace ℝ ι ↦ g (‖x‖ ^ 2))
      (Metric.ball (0 : EuclideanSpace ℝ ι) A)]
    refine setIntegral_congr_fun (hemb.measurable measurableSet_ball) fun r _ ↦ ?_
    simp [norm_toLp_sq_eq_sum]
  rw [hcomp, EuclideanSpace.setIntegral_ball_radial (ι := ι) A (fun R ↦ g (R ^ 2))]

/-- Hyperspherical integration formula for functions of `∑ a, (r a) ^ 2` over `Fin n → ℝ` for
`1 ≤ n`. -/
theorem integral_sum_sq_fin {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ r : Fin n → ℝ, g (∑ a, (r a) ^ 2) =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      ∫ R in Set.Ioi (0 : ℝ), R ^ (n - 1) * g (R ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using integral_sum_sq (ι := Fin n) g

/-- Hyperspherical integration formula for functions of `∑ a, (r a) ^ 2` over
`{r : Fin n → ℝ | ∑ a, (r a) ^ 2 < A ^ 2}` for `1 ≤ n` and `0 < A`. -/
theorem setIntegral_sum_sq_lt_fin {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    ∫ r in {r : Fin n → ℝ | ∑ a, (r a) ^ 2 < A ^ 2}, g (∑ a, (r a) ^ 2) =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      ∫ R in Set.Ioo (0 : ℝ) A, R ^ (n - 1) * g (R ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using setIntegral_sum_sq_lt (ι := Fin n) hA g

end MeasureTheory
